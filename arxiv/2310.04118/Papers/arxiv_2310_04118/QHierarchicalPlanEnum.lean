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

public import Papers.arxiv_2310_04118.QHierarchicalPlanDyn
public import Papers.arxiv_2310_04118.RAMIterators

import Mathlib.Tactic.Linarith

/-!
# Preprocessing, Enumeration Cursor & Upper Bounds for Inequality-Free q-Hierarchical CQs

This module builds on `QHierarchicalPlanDyn` and `RAMIterators` to construct:
- `QHVTree.qhPreprocProg`: `O(‖db‖)` preprocessing by iterating sparse database entries into
  `qhUpdateProg`;
- `QHVTree.qhCursorPlan`: `O(1)`-delay bucket-tree enumeration cursor over the maintained
  v-tree doubly-linked lists;
- `prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable` and
  `theo_cqNotIneq_q_hierarchical_cde_upper`.
-/

namespace Papers.arxiv_2310_04118

public section

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-! ## 3. Linear-Time Preprocessing Program (`qhPreprocProg`) -/

/-- Preprocessing step for a single relation index `ri : Fin L.rels.length`: iterates through the
sparse tuple list in bank `10 + ri.val` (length in `nMem 2 ri.val`) and calls `qhUpdateProg` for
each tuple as an `.insert` update, storing loop counters `(idx, len)` in `nMem (B0 - 1) 0..1`. -/
@[expose] public noncomputable def preprocRelProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops)
    (ri : Fin L.rels.length) : URAMStmt :=
  let B := 10 + L.rels.length
  let baseR := 2 + maxRelAr
  let ar := arity L.rels[ri]
  let loadCoords : List URAMStmt := (List.finRange ar).map fun j =>
    .seq (.instr (.nConst (baseR + 1) ar))
      (.seq (.instr (.nBin .mul (baseR + 1) baseR (baseR + 1)))
        (.seq (.instr (.nConst (baseR + 2) j.val))
          (.seq (.instr (.nBin .add (baseR + 1) (baseR + 1) (baseR + 2)))
            (.instr (.nLoad (2 + j.val) (10 + ri.val) (baseR + 1))))))
  let initLoop : URAMStmt :=
    .seq (.instr (.nConst 0 0))
      (.seq (.instr (.nStore B 0 0))
        (.seq (.instr (.nConst 1 ri.val))
          (.seq (.instr (.nLoad 2 2 1))
            (.seq (.instr (.nConst 1 1))
              (.seq (.instr (.nStore B 1 2))
                (.instr (.nCopy baseR 2)))))))
  let loopBody : URAMStmt :=
    .seq (.instr (.nConst (baseR + 1) 0))
      (.seq (.instr (.nLoad baseR B (baseR + 1)))
        (.seq (.instr (.kLoad 0 (10 + ri.val) baseR))
          (.seq (seqFold loadCoords)
            (.seq (.instr (.nConst 0 1))
              (.seq (.instr (.nConst 1 ri.val))
                (.seq (T.qhUpdateProg hno hqh L maxRelAr S)
                  (.seq (.instr (.nConst (baseR + 1) 0))
                    (.seq (.instr (.nLoad baseR B (baseR + 1)))
                      (.seq (.instr (.nConst (baseR + 2) 1))
                        (.seq (.instr (.nBin .add baseR baseR (baseR + 2)))
                          (.seq (.instr (.nStore B (baseR + 1) baseR))
                            (.seq (.instr (.nLoad (baseR + 1) B (baseR + 2)))
                              (.instr (.nBin .sub baseR (baseR + 1) baseR))))))))))))))
  .seq initLoop (.whileNz baseR loopBody)

public theorem preprocRelProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops)
    (ri : Fin L.rels.length) :
    (T.preprocRelProg hno hqh L maxRelAr S ri).Valid ops := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, seqFold_valid ops fun s hs => ?_,
      trivial, trivial, T.qhUpdateProg_valid hno hqh L maxRelAr S,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- Linear-time preprocessing program `qhPreprocProg`: runs `preprocRelProg` across all relations
`ri ∈ List.finRange L.rels.length`. -/
@[expose] public noncomputable def qhPreprocProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops) : URAMStmt :=
  seqFold ((List.finRange L.rels.length).map (T.preprocRelProg hno hqh L maxRelAr S))

public theorem qhPreprocProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops) :
    (T.qhPreprocProg hno hqh L maxRelAr S).Valid ops :=
  seqFold_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩
    exact T.preprocRelProg_valid hno hqh L maxRelAr S ri

/-- Helper: inserting a list of `(t, w)` pairs for relation `r` via `Database.applyUpdate`. -/
private noncomputable def insertList {K : Type*} [AddZeroClass K]
    (r : R) (hr : r ∈ Voc.rels) (w : (Fin (arity r) → ℕ+) → K)
    (db : Database K Voc) : List (Fin (arity r) → ℕ+) → Database K Voc
  | [] => db
  | t :: rest => insertList r hr w (db.applyUpdate (.insert r hr t (w t))) rest

private theorem insertList_constVal {K : Type*} [AddZeroClass K]
    (r : R) (hr : r ∈ Voc.rels) (w : (Fin (arity r) → ℕ+) → K)
    (db : Database K Voc) (l : List (Fin (arity r) → ℕ+)) :
    (insertList r hr w db l).constVal = db.constVal := by
  induction l generalizing db with
  | nil => rfl
  | cons t rest ih => exact ih _

private theorem insertList_relVal_ne {K : Type*} [AddZeroClass K]
    (r : R) (hr : r ∈ Voc.rels) (w : (Fin (arity r) → ℕ+) → K)
    (db : Database K Voc) (l : List (Fin (arity r) → ℕ+))
    {r' : R} (hr' : r' ∈ Voc.rels) (hne : r' ≠ r) :
    (insertList r hr w db l).relVal r' hr' = db.relVal r' hr' := by
  induction l generalizing db with
  | nil => rfl
  | cons t rest ih =>
    rw [insertList, ih]
    simp only [Database.applyUpdate_eq]
    simp only [hne, ↓reduceDIte]

private theorem insertList_relVal_eq_of_zero {K : Type*} [CommSemiring K]
    (r : R) (hr : r ∈ Voc.rels) (w : (Fin (arity r) → ℕ+) → K)
    (db : Database K Voc) (l : List (Fin (arity r) → ℕ+)) (hnd : l.Nodup)
    (h0 : db.relVal r hr = 0) :
    ∀ t : Fin (arity r) → ℕ+,
      (insertList r hr w db l).relVal r hr t = if t ∈ l then w t else 0 := by
  have aux : ∀ (m : List (Fin (arity r) → ℕ+)) (db' : Database K Voc),
      m.Nodup → (∀ t ∈ m, db'.relVal r hr t = 0) →
      ∀ t, (insertList r hr w db' m).relVal r hr t =
        if t ∈ m then w t else db'.relVal r hr t := by
    intro m; induction m with
    | nil => intro db' _ _ t; simp [insertList]
    | cons x xs ih =>
      intro db' hnd' hz t
      rw [List.nodup_cons] at hnd'
      have hz' : ∀ y ∈ xs, (db'.applyUpdate (.insert r hr x (w x))).relVal r hr y = 0 := by
        intro y hy
        simp only [Database.applyUpdate_eq]
        simp only [↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
        have hne : x ≠ y := fun h => hnd'.1 (h ▸ hy)
        rw [hz y (List.mem_cons_of_mem _ hy), zero_add]
        simp only [hne, ↓reduceIte]
      rw [insertList, ih _ hnd'.2 hz' t]
      by_cases ht : t ∈ xs
      · simp only [ht, ↓reduceIte, List.mem_cons, or_true]
      · simp only [ht, ↓reduceIte, List.mem_cons, or_false]
        simp only [Database.applyUpdate_eq]
        simp only [↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
        by_cases htx : t = x
        · subst htx; simp only [↓reduceIte, hz t List.mem_cons_self, zero_add]
        · have hxt : x ≠ t := Ne.symm htx
          simp only [htx, hxt, ↓reduceIte, add_zero]
  intro t
  rw [aux l db hnd (fun _ _ => by simp [h0]) t, h0]
  simp

private theorem preprocRelProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (S : SumMaintainable ops) (db : Database K Voc) (ri : Fin L.rels.length)
    (ts : List (Fin (arity L.rels[ri]) → ℕ+)) (db_cur : Database K Voc) (τ : URAMState K)
    (hlen : τ.nMem 2 ri.val = ts.length)
    (htups : ∀ t : Fin ts.length, let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem ri.isLt)
      τ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
      ∀ j : Fin (arity r), τ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val)
    (hinv_cur : T.VTreeMemInv hno hqh S (10 + L.rels.length + 1)
      (T.stateOfDb hno hqh db_cur) τ) :
    let B := 10 + L.rels.length
    let B0 := B + 1
    let r := L.rels[ri]
    let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem ri.isLt)
    ∃ τ' t_r, URAMExec ops (T.preprocRelProg hno hqh L maxRelAr S ri) τ τ' t_r ∧
      t_r ≤ (5 * maxRelAr + T.qhUpdateBound S + 15) * ts.length + 10 ∧
      T.VTreeMemInv hno hqh S B0
        (T.stateOfDb hno hqh (insertList r hr (db.relVal r hr) db_cur ts)) τ' ∧
      (∀ b < B, τ'.nMem b = τ.nMem b ∧ τ'.kMem b = τ.kMem b) := by
    classical
    intro B B0 r hr
    let baseR := 2 + maxRelAr
    let ar := arity r
    have har_le : ar ≤ maxRelAr := hmax r hr
    -- Init loop
    let τ1 := (URAMInstr.nConst 0 0).step ops τ
    let τ2 := (URAMInstr.nStore B 0 0).step ops τ1
    let τ3 := (URAMInstr.nConst 1 ri.val).step ops τ2
    let τ4 := (URAMInstr.nLoad 2 2 1).step ops τ3
    let τ5 := (URAMInstr.nConst 1 1).step ops τ4
    let τ6 := (URAMInstr.nStore B 1 2).step ops τ5
    let τ7 := (URAMInstr.nCopy baseR 2).step ops τ6
    have hex_init : URAMExec ops
        (.seq (.instr (.nConst 0 0))
          (.seq (.instr (.nStore B 0 0))
            (.seq (.instr (.nConst 1 ri.val))
              (.seq (.instr (.nLoad 2 2 1))
                (.seq (.instr (.nConst 1 1))
                  (.seq (.instr (.nStore B 1 2))
                    (.instr (.nCopy baseR 2)))))))) τ τ7 7 :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
    have h7_nm_other : ∀ b ≠ B, τ7.nMem b = τ.nMem b := fun b hb => by
      change Function.update τ5.nMem B _ b = τ.nMem b
      rw [Function.update_of_ne hb]
      change Function.update τ1.nMem B _ b = τ.nMem b
      rw [Function.update_of_ne hb]; rfl
    have h7_km : τ7.kMem = τ.kMem := rfl
    have h7_nB0 : τ7.nMem B 0 = 0 := by
      change Function.update τ5.nMem B _ B 0 = 0
      rw [Function.update_self]
      have h51 : τ5.nReg 1 = 1 := by simp [τ5, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h51, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
      change Function.update τ1.nMem B _ B 0 = 0
      rw [Function.update_self]
      have h10 : τ1.nReg 0 = 0 := by simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h10, Function.update_self]
    have h7_n2 : τ4.nReg 2 = ts.length := by
      simp only [τ4, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self]
      have h31 : τ3.nReg 1 = ri.val := by simp [τ3, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h31]
      have h3m : τ3.nMem 2 = τ.nMem 2 := by
        change Function.update τ1.nMem B _ 2 = τ.nMem 2
        rw [Function.update_of_ne (by dsimp [B]; omega)]; rfl
      rw [h3m, hlen]
    have h7_nB1 : τ7.nMem B 1 = ts.length := by
      change Function.update τ5.nMem B _ B 1 = _
      rw [Function.update_self]
      have h51 : τ5.nReg 1 = 1 := by simp [τ5, URAMInstr.step_eq, URAMState.setNReg_eq]
      have h52 : τ5.nReg 2 = ts.length := by
        change Function.update τ4.nReg 1 1 2 = _
        rw [Function.update_of_ne (by omega : (2 : ℕ) ≠ 1), h7_n2]
      rw [h51, Function.update_self, h52]
    have h7_cond : τ7.nReg baseR = ts.length := by
      change Function.update τ6.nReg baseR (τ6.nReg 2) baseR = _
      rw [Function.update_self]
      change Function.update τ4.nReg 1 1 2 = _
      rw [Function.update_of_ne (by omega : (2 : ℕ) ≠ 1), h7_n2]
    have hinv7 : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db_cur) τ7 := by
      have hge : ∀ b ≥ B0, τ7.nMem b = τ.nMem b ∧ τ7.kMem b = τ.kMem b := fun b hb =>
        ⟨h7_nm_other b (by dsimp [B0, B] at *; omega), congrFun h7_km b⟩
      rcases hinv_cur with ⟨hat, hbd, hfr, hrt⟩
      exact ⟨fun a κ => by rw [h7_km]; exact hat a κ,
        fun i hb => ⟨fun κ => by rw [h7_km]; exact (hbd i hb).1 κ,
          sumShiftedInv_frame S _ _ (σ₁ := τ) (fun b hb1 _ =>
            let ⟨hn, hk⟩ := hge b (by simp only [sumBase_eq] at hb1; omega)
            ⟨hn.symm, hk.symm⟩) (hbd i hb).2⟩,
        fun idx => ⟨fun κ => by
          rw [(hge _ (by simp only [actBank_eq]; omega)).1]; exact (hfr idx).1 κ,
          fun pκ => by rw [(hge _ (by simp only [cntBank_eq]; omega)).1]; exact (hfr idx).2.1 pκ,
          let ⟨rep⟩ := (hfr idx).2.2
          ⟨rep.frame fun b hb1 _ =>
            let ⟨hn, hk⟩ := hge b (by simp only [freeDLBase_eq, rootDLBase_eq] at hb1; omega)
            ⟨hn.symm, hk.symm⟩⟩⟩, let ⟨rep⟩ := hrt
        ⟨rep.frame fun b hb1 _ =>
          let ⟨hn, hk⟩ := hge b (by simp only [rootDLBase_eq] at hb1; omega)
          ⟨hn.symm, hk.symm⟩⟩⟩
    -- While loop over `rem = ts.length - idx`
    let loadCoords : List URAMStmt := (List.finRange ar).map fun j =>
      .seq (.instr (.nConst (baseR + 1) ar))
        (.seq (.instr (.nBin .mul (baseR + 1) baseR (baseR + 1)))
          (.seq (.instr (.nConst (baseR + 2) j.val))
            (.seq (.instr (.nBin .add (baseR + 1) (baseR + 1) (baseR + 2)))
              (.instr (.nLoad (2 + j.val) (10 + ri.val) (baseR + 1))))))
    let loopBody : URAMStmt :=
      .seq (.instr (.nConst (baseR + 1) 0))
        (.seq (.instr (.nLoad baseR B (baseR + 1)))
          (.seq (.instr (.kLoad 0 (10 + ri.val) baseR))
            (.seq (seqFold loadCoords)
              (.seq (.instr (.nConst 0 1))
                (.seq (.instr (.nConst 1 ri.val))
                  (.seq (T.qhUpdateProg hno hqh L maxRelAr S)
                    (.seq (.instr (.nConst (baseR + 1) 0))
                      (.seq (.instr (.nLoad baseR B (baseR + 1)))
                        (.seq (.instr (.nConst (baseR + 2) 1))
                          (.seq (.instr (.nBin .add baseR baseR (baseR + 2)))
                            (.seq (.instr (.nStore B (baseR + 1) baseR))
                              (.seq (.instr (.nLoad (baseR + 1) B (baseR + 2)))
                                (.instr (.nBin .sub baseR (baseR + 1) baseR))))))))))))))
    have hwhile : ∀ (rem idx : ℕ), idx + rem = ts.length →
        ∀ (db_s : Database K Voc) (s : URAMState K),
          s.nMem B 0 = idx → s.nMem B 1 = ts.length → s.nReg baseR = rem →
          (∀ b < B, s.nMem b = τ.nMem b ∧ s.kMem b = τ.kMem b) →
          T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db_s) s →
          ∃ s' tw, URAMExec ops (.whileNz baseR loopBody) s s' tw ∧
            tw ≤ (5 * maxRelAr + T.qhUpdateBound S + 15) * rem + 1 ∧
            T.VTreeMemInv hno hqh S B0
              (T.stateOfDb hno hqh (insertList r hr (db.relVal r hr) db_s (ts.drop idx))) s' ∧
            (∀ b < B, s'.nMem b = τ.nMem b ∧ s'.kMem b = τ.kMem b) := by
      intro rem
      induction rem with
      | zero =>
        intro idx hsum db_s s _ _ hcond hlo hinvs
        have hdrop : ts.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, insertList]
        exact ⟨s, 1, .while_false hcond, by omega, hinvs, hlo⟩
      | succ rem' ih =>
        intro idx hsum db_s s hnB0 hnB1 hcond hlo hinvs
        have hidx_lt : idx < ts.length := by omega
        have hcond_ne : s.nReg baseR ≠ 0 := by omega
        let s1 := (URAMInstr.nConst (baseR + 1) 0).step ops s
        let s2 := (URAMInstr.nLoad baseR B (baseR + 1)).step ops s1
        let s3 := (URAMInstr.kLoad 0 (10 + ri.val) baseR).step ops s2
        have h2_idx : s2.nReg baseR = idx := by
          change Function.update s1.nReg baseR (s1.nMem B (s1.nReg (baseR + 1))) baseR = _
          rw [Function.update_self]
          have h10 : s1.nReg (baseR + 1) = 0 := by simp [s1, URAMInstr.step_eq,
            URAMState.setNReg_eq]
          rw [h10]; exact hnB0
        have h3_idx : s3.nReg baseR = idx := h2_idx
        have h3_k0 : s3.kReg 0 = db.relVal r hr ts[idx] := by
          change Function.update s2.kReg 0 (s2.kMem (10 + ri.val) (s2.nReg baseR)) 0 = _
          rw [Function.update_self, h2_idx]
          have hkm : s2.kMem (10 + ri.val) = τ.kMem (10 + ri.val) :=
            (hlo (10 + ri.val) (by dsimp [B]; omega)).2
          rw [hkm]
          exact (htups ⟨idx, hidx_lt⟩).1
        -- Load tuple coordinates into `nReg (2 + j.val)`
        have hload : ∀ (js : List (Fin ar)), js.Nodup →
            ∀ (st : URAMState K), st.nReg baseR = idx → st.kReg 0 = db.relVal r hr ts[idx] →
              st.nMem = s.nMem → st.kMem = s.kMem →
              ∃ st', URAMExec ops (seqFold (js.map fun j =>
                  .seq (.instr (.nConst (baseR + 1) ar))
                    (.seq (.instr (.nBin .mul (baseR + 1) baseR (baseR + 1)))
                      (.seq (.instr (.nConst (baseR + 2) j.val))
                        (.seq (.instr (.nBin .add (baseR + 1) (baseR + 1) (baseR + 2)))
                          (.instr (.nLoad (2 + j.val) (10 + ri.val) (baseR + 1))))))))
                  st st' (5 * js.length) ∧
                (∀ j ∈ js, st'.nReg (2 + j.val) = (ts[idx] j).val) ∧
                (∀ q, (∀ j ∈ js, q ≠ 2 + j.val) → q ≠ baseR + 1 → q ≠ baseR + 2 →
                  st'.nReg q = st.nReg q) ∧
                st'.kReg 0 = db.relVal r hr ts[idx] ∧
                st'.nMem = s.nMem ∧ st'.kMem = s.kMem := by
          intro js; induction js with
          | nil =>
            intro _ st _ hk hnm hkm
            exact ⟨st, .skip st, (fun _ h => nomatch h), fun _ _ _ _ => rfl, hk, hnm, hkm⟩
          | cons j rest ihj =>
            intro hnd st hidx hk hnm hkm
            rw [List.nodup_cons] at hnd
            let a1 := (URAMInstr.nConst (baseR + 1) ar).step ops st
            let a2 := (URAMInstr.nBin .mul (baseR + 1) baseR (baseR + 1)).step ops a1
            let a3 := (URAMInstr.nConst (baseR + 2) j.val).step ops a2
            let a4 := (URAMInstr.nBin .add (baseR + 1) (baseR + 1) (baseR + 2)).step ops a3
            let a5 := (URAMInstr.nLoad (2 + j.val) (10 + ri.val) (baseR + 1)).step ops a4
            have h4_addr : a4.nReg (baseR + 1) = idx * ar + j.val := by
              simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hidx]
            have h5_j : a5.nReg (2 + j.val) = (ts[idx] j).val := by
              simp only [a5, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, h4_addr]
              change st.nMem (10 + ri.val) (idx * ar + j.val) = _
              rw [hnm, (hlo (10 + ri.val) (by dsimp [B]; omega)).1]
              exact (htups ⟨idx, hidx_lt⟩).2 j
            have h5_idx : a5.nReg baseR = idx := by
              have hne : baseR ≠ 2 + j.val := by have := j.isLt; dsimp [baseR]; omega
              simp [a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne hne, hidx]
            rcases ihj hnd.2 a5 h5_idx hk hnm hkm with ⟨st', hex', hrest', hpres', hk', hnm', hkm'⟩
            have hlen5 : 5 + 5 * rest.length = 5 * (j :: rest).length := by simp; omega
            refine ⟨st', hlen5 ▸ .seq (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                (.seq (.instr _ _) (.instr _ _))))) hex', ?_, ?_, hk', hnm', hkm'⟩
            · intro j' hj'
              rcases List.mem_cons.mp hj' with rfl | hjr
              · rw [hpres' (2 + j'.val) (fun k hk' heq => hnd.1 (by
                    have : j' = k := Fin.ext (by omega); exact this ▸ hk'))
                  (by have := j'.isLt; dsimp [baseR]; omega)
                  (by have := j'.isLt; dsimp [baseR]; omega)]
                exact h5_j
              · exact hrest' j' hjr
            · intro q hq hq1 hq2
              rw [hpres' q (fun k hk' => hq k (List.mem_cons_of_mem _ hk')) hq1 hq2]
              simp [a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (hq j List.mem_cons_self),
                Function.update_of_ne hq1, Function.update_of_ne hq2]
        rcases hload (List.finRange ar) (List.nodup_finRange _) s3 h3_idx h3_k0 rfl rfl with
          ⟨s4, hex4, h4_tups, _, h4_k0, h4_nm, h4_km⟩
        let s5 := (URAMInstr.nConst 0 1).step ops s4
        let s6 := (URAMInstr.nConst 1 ri.val).step ops s5
        have h6_upd : s6.nReg 0 = 1 ∧ s6.nReg 1 = L.rels.idxOf r ∧
            (∀ j : Fin (arity r), s6.nReg (2 + j.val) = (ts[idx] j).val) ∧
            s6.kReg 0 = db.relVal r hr ts[idx] := by
          refine ⟨by simp [s6, s5, URAMInstr.step_eq, URAMState.setNReg_eq], ?_, ?_, h4_k0⟩
          · simp only [s6, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self]
            have hmem_r : r ∈ L.rels := List.getElem_mem ri.isLt
            exact ((List.Nodup.getElem_inj_iff L.rels_nodup).mp
              (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_r))).symm
          · intro j
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : 2 + j.val ≠ 1),
              Function.update_of_ne (by omega : 2 + j.val ≠ 0)]
            exact h4_tups j (List.mem_finRange j)
        have h6_nm : s6.nMem = s.nMem := h4_nm
        have h6_km : s6.kMem = s.kMem := h4_km
        have hinv6 : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db_s) s6 := by
          rcases hinvs with ⟨hat, hbd, hfr, hrt⟩
          exact ⟨by simpa [h6_km] using hat, fun i hb => ⟨by simpa [h6_km] using (hbd i hb).1,
              sumShiftedInv_frame S _ _ (σ₁ := s) (fun b _ _ =>
                ⟨congrFun h6_nm.symm b, congrFun h6_km.symm b⟩) (hbd i hb).2⟩,
            fun j' => ⟨by simpa [h6_nm] using (hfr j').1, by simpa [h6_nm] using (hfr j').2.1,
              let ⟨rep⟩ := (hfr j').2.2
              ⟨rep.frame fun b _ _ => ⟨congrFun h6_nm.symm b, congrFun h6_km.symm b⟩⟩⟩,
            let ⟨rep⟩ := hrt
            ⟨rep.frame fun b _ _ => ⟨congrFun h6_nm.symm b, congrFun h6_km.symm b⟩⟩⟩
        rcases T.qhUpdateProg_exec hno hqh L hmax S db_s
            (.insert r hr ts[idx] (db.relVal r hr ts[idx])) hinv6 h6_upd with
          ⟨s7, t7, hex7, ht7, hinv7', h7_nm_lo, h7_km_lo⟩
        -- Increment `idx` in `nMem B 0` and recompute `baseR := len - (idx + 1)`
        let s8 := (URAMInstr.nConst (baseR + 1) 0).step ops s7
        let s9 := (URAMInstr.nLoad baseR B (baseR + 1)).step ops s8
        let s10 := (URAMInstr.nConst (baseR + 2) 1).step ops s9
        let s11 := (URAMInstr.nBin .add baseR baseR (baseR + 2)).step ops s10
        let s12 := (URAMInstr.nStore B (baseR + 1) baseR).step ops s11
        let s13 := (URAMInstr.nLoad (baseR + 1) B (baseR + 2)).step ops s12
        let s14 := (URAMInstr.nBin .sub baseR (baseR + 1) baseR).step ops s13
        have h7_nB : s7.nMem B = s.nMem B :=
          (h7_nm_lo B (by dsimp [B0, B]; omega)).trans (congrFun h4_nm B)
        have h11_idx : s11.nReg baseR = idx + 1 := by
          simp [s11, s10, s9, s8, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h7_nB,
            hnB0]
        have h14_nB0 : s14.nMem B 0 = idx + 1 := by
          change Function.update s11.nMem B _ B 0 = _
          rw [Function.update_self]
          have h11_p1 : s11.nReg (baseR + 1) = 0 := by
            simp [s11, s10, s9, s8, URAMInstr.step_eq, URAMState.setNReg_eq]
          rw [h11_p1, Function.update_self, h11_idx]
        have h14_nB1 : s14.nMem B 1 = ts.length := by
          change Function.update s11.nMem B _ B 1 = _
          rw [Function.update_self]
          have h11_p1 : s11.nReg (baseR + 1) = 0 := by
            simp [s11, s10, s9, s8, URAMInstr.step_eq, URAMState.setNReg_eq]
          rw [h11_p1, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)]
          change s7.nMem B 1 = _; rw [h7_nB, hnB1]
        have h14_cond : s14.nReg baseR = rem' := by
          have h12_p2 : s12.nReg (baseR + 2) = 1 := by
            simp [s12, s11, s10, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
          have h13_p1 : s13.nReg (baseR + 1) = ts.length := by
            change Function.update s12.nReg (baseR + 1) (s12.nMem B (s12.nReg (baseR + 2)))
              (baseR + 1) = _
            rw [Function.update_self, h12_p2]
            exact h14_nB1
          have h13_b : s13.nReg baseR = idx + 1 := by
            simp only [s13, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : baseR ≠ baseR + 1)]
            exact h11_idx
          simp only [s14, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
            Function.update_self, h13_p1, h13_b]
          omega
        have h14_lo : ∀ b < B, s14.nMem b = τ.nMem b ∧ s14.kMem b = τ.kMem b := fun b hb => by
          refine ⟨?_, ?_⟩
          · change Function.update s11.nMem B _ b = τ.nMem b
            rw [Function.update_of_ne (by omega : b ≠ B)]
            exact (h7_nm_lo b (by dsimp [B0, B] at *; omega)).trans
              ((congrFun h4_nm b).trans (hlo b hb).1)
          · exact (h7_km_lo b hb).trans ((congrFun h4_km b).trans (hlo b hb).2)
        have hinv14 : T.VTreeMemInv hno hqh S B0
            (T.stateOfDb hno hqh (db_s.applyUpdate (.insert r hr ts[idx] (db.relVal r hr ts[idx]))))
            s14 := by
          have hge : ∀ b ≥ B0, s14.nMem b = s7.nMem b ∧ s14.kMem b = s7.kMem b := fun b hb =>
            ⟨by change Function.update s11.nMem B _ b = s7.nMem b
                rw [Function.update_of_ne (by dsimp [B0, B] at *; omega)]; rfl, rfl⟩
          rcases hinv7' with ⟨hat, hbd, hfr, hrt⟩
          exact ⟨hat, fun i hb => ⟨(hbd i hb).1,
              sumShiftedInv_frame S _ _ (σ₁ := s7) (fun b hb1 _ =>
                let ⟨hn, hk⟩ := hge b (by simp only [sumBase_eq] at hb1; omega)
                ⟨hn.symm, hk.symm⟩) (hbd i hb).2⟩,
            fun j' => ⟨fun κ => by
              rw [(hge _ (by simp only [actBank_eq]; omega)).1]; exact (hfr j').1 κ,
              fun pκ => by rw [(hge _ (by simp only [cntBank_eq]; omega)).1]; exact (hfr j').2.1 pκ,
              let ⟨rep⟩ := (hfr j').2.2
              ⟨rep.frame fun b hb1 _ =>
                let ⟨hn, hk⟩ := hge b (by simp only [freeDLBase_eq, rootDLBase_eq] at hb1; omega)
                ⟨hn.symm, hk.symm⟩⟩⟩, let ⟨rep⟩ := hrt
            ⟨rep.frame fun b hb1 _ =>
              let ⟨hn, hk⟩ := hge b (by simp only [rootDLBase_eq] at hb1; omega)
              ⟨hn.symm, hk.symm⟩⟩⟩
        rcases ih (idx + 1) (by omega) _ s14 h14_nB0 h14_nB1 h14_cond h14_lo hinv14 with
          ⟨s', tw', hexw', htw', hinv', hlo'⟩
        have hex4' : URAMExec ops (seqFold loadCoords) s3 s4 (5 * ar) := by
          simpa only [List.length_finRange] using hex4
        have hbody_ex : URAMExec ops loopBody s s14
            (1 + (1 + (1 + (5 * ar + (1 + (1 + (t7 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex4'
            (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex7
              (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))))))))
        have hdrop_eq : ts.drop idx = ts[idx] :: ts.drop (idx + 1) :=
          List.drop_eq_getElem_cons hidx_lt
        rw [hdrop_eq, insertList]
        refine ⟨s', _, .while_true hcond_ne hbody_ex hexw', ?_, hinv', hlo'⟩
        have hle1 : 5 * ar ≤ 5 * maxRelAr := by omega
        have hle2 : t7 ≤ T.qhUpdateBound S := ht7
        nlinarith
    rcases hwhile ts.length 0 (by omega) db_cur τ7 h7_nB0 h7_nB1 h7_cond
        (fun b hb => ⟨h7_nm_other b (by omega), congrFun h7_km b⟩) hinv7 with
      ⟨τ', tw, hexw, htw, hinv', hlo'⟩
    rw [List.drop_zero] at hinv'
    exact ⟨τ', 7 + tw, .seq hex_init hexw, by omega, hinv', hlo'⟩

/-- Full linear-time preprocessing specification for `qhPreprocProg`. -/
public theorem qhPreprocProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (S : SumMaintainable ops) (db : Database K Voc) {σ_in : URAMState K}
    (henc : (Database.sparseEncoding L).Encodes db σ_in) :
    let B0 := 10 + L.rels.length + 1
    let C_p := (5 * maxRelAr + T.qhUpdateBound S + 15) + 10 * L.rels.length + 1
    ∃ σ₀ t_p, URAMExec ops (T.qhPreprocProg hno hqh L maxRelAr S) σ_in σ₀ t_p ∧
      t_p ≤ C_p * (db.size + 1) ∧
      T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db) σ₀ := by
  classical
  intro B0 C_p
  rcases henc with ⟨_, _, hzero_hi, _, hrels⟩
  let B := 10 + L.rels.length
  let db0 : Database K Voc := ⟨db.constVal, db.constVal_one, fun _ _ => 0⟩
  have hst0 : T.stateOfDb hno hqh db0 = 0 := by
    funext a_idx; ext κ
    cases ha : Q.atoms[a_idx] with
    | le _ _ =>
      have hrel : (Q.atoms[a_idx]).isRel = true := hno _ (List.getElem_mem a_idx.isLt)
      rw [ha] at hrel; exact absurd hrel (by simp [CQAtom.isRel_eq])
    | rel r args =>
      have hv := T.stateOfDb_apply hno hqh db0 a_idx (fun x =>
        if hx : ∃ idx : Fin (T.anc (T.owner a_idx)).length,
            T.vars[(T.anc (T.owner a_idx))[idx]] = x then
          κ (Classical.choose hx)
        else 1)
      have hproj : T.projVal (T.owner a_idx) (fun x =>
          if hx : ∃ idx : Fin (T.anc (T.owner a_idx)).length,
              T.vars[(T.anc (T.owner a_idx))[idx]] = x then
            κ (Classical.choose hx)
          else 1) = κ := by
        funext idx; simp only [projVal_apply]
        have hex : ∃ idx' : Fin (T.anc (T.owner a_idx)).length,
            T.vars[(T.anc (T.owner a_idx))[idx']] = T.vars[(T.anc (T.owner a_idx))[idx]] :=
          ⟨idx, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heq := (List.Nodup.getElem_inj_iff T.vars_nodup).mp (Classical.choose_spec hex)
        have hidx : Classical.choose hex = idx :=
          Fin.ext ((List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext heq))
        rw [hidx]
      rw [hproj] at hv; rw [hv, ha]; dsimp only [CQAtom.eval_eq, db0]; split_ifs <;> rfl
  have hinv0 : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db0) σ_in := by
    rw [hst0]
    exact T.vtreeMemInv_zero hno hqh S B0 fun b hb a => hzero_hi b (by dsimp [B0] at hb; omega) a
  have hfold : ∀ (ris : List (Fin L.rels.length)), ris.Nodup →
      ∀ (db_cur : Database K Voc) (τ : URAMState K), db_cur.constVal = db.constVal →
        (∀ ri ∈ ris, db_cur.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt)) = 0) →
        (∀ b < B, τ.nMem b = σ_in.nMem b ∧ τ.kMem b = σ_in.kMem b) →
        T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db_cur) τ →
        ∃ (db_fin : Database K Voc) (τ' : URAMState K) (t_f : ℕ),
          URAMExec ops (seqFold (ris.map (T.preprocRelProg hno hqh L maxRelAr S))) τ τ' t_f ∧
          t_f ≤ (5 * maxRelAr + T.qhUpdateBound S + 15) *
              (ris.map fun ri : Fin L.rels.length => (db.relVal L.rels[ri]
                ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card).sum +
              10 * ris.length ∧
          db_fin.constVal = db.constVal ∧
          (∀ ri ∈ ris, db_fin.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt)) =
            db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt))) ∧
          (∀ r hr, (∀ ri ∈ ris, L.rels[ri] ≠ r) → db_fin.relVal r hr = db_cur.relVal r hr) ∧
          T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db_fin) τ' := by
    intro ris; induction ris with
    | nil =>
      intro _ db_cur τ hcv _ _ hinv_c
      exact ⟨db_cur, τ, 0, .skip τ, by simp, hcv, (fun _ h => nomatch h), fun _ _ _ => rfl, hinv_c⟩
    | cons ri rest ih =>
      intro hnd db_cur τ hcv h0 hlo hinv_c
      rw [List.nodup_cons] at hnd
      rcases hrels ri with ⟨ts, hts_nd, hts_mem, hts_len, hts_tups⟩
      let r := L.rels[ri]
      have hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem ri.isLt)
      have hlenτ : τ.nMem 2 ri.val = ts.length := by
        rw [(hlo 2 (by dsimp [B]; omega)).1]; exact hts_len
      have htupsτ : ∀ t : Fin ts.length, τ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r), τ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val := by
        intro t
        have hlo_r := hlo (10 + ri.val) (by dsimp [B]; omega)
        rw [hlo_r.1, hlo_r.2]; exact hts_tups t
      rcases T.preprocRelProg_exec hno hqh L hmax S db ri ts db_cur τ hlenτ htupsτ hinv_c with
        ⟨τ1, t1, hex1, ht1, hinv1, hlo1⟩
      let db1 := insertList r hr (db.relVal r hr) db_cur ts
      have hdb1_cv : db1.constVal = db.constVal := (insertList_constVal r hr _ db_cur ts).trans hcv
      have hdb1_r : db1.relVal r hr = db.relVal r hr := by
        ext t
        rw [insertList_relVal_eq_of_zero r hr _ db_cur ts hts_nd (h0 ri List.mem_cons_self) t]
        by_cases hnz : db.relVal r hr t = 0
        · have hnm : t ∉ ts := fun h => ((hts_mem t).mp h) hnz
          simp [hnm, hnz]
        · have hm : t ∈ ts := (hts_mem t).mpr hnz
          simp [hm]
      have hdb1_other : ∀ r' hr', r' ≠ r → db1.relVal r' hr' = db_cur.relVal r' hr' :=
        fun r' hr' hne => insertList_relVal_ne r hr _ db_cur ts hr' hne
      have h0_rest : ∀ ri' ∈ rest,
          db1.relVal L.rels[ri'] ((L.rels_mem _).mp (List.getElem_mem ri'.isLt)) = 0 := by
        intro ri' hri'
        have hne_idx : ri' ≠ ri := fun h => hnd.1 (h ▸ hri')
        have hne_r : L.rels[ri'] ≠ r := fun h => hne_idx (Fin.ext
          ((List.Nodup.getElem_inj_iff L.rels_nodup).mp h))
        rw [hdb1_other _ _ hne_r]
        exact h0 ri' (List.mem_cons_of_mem _ hri')
      rcases ih hnd.2 db1 τ1 hdb1_cv h0_rest
          (fun b hb => ⟨(hlo1 b hb).1.trans (hlo b hb).1, (hlo1 b hb).2.trans (hlo b hb).2⟩)
          hinv1 with
        ⟨db_fin, τ', tr, hexr, htr, hfin_cv, hfin_rest, hfin_other, hinv'⟩
      have hts_card : ts.length = (db.relVal r hr).support.card := by
        rw [← List.toFinset_card_of_nodup hts_nd]
        congr 1; ext t; rw [List.mem_toFinset, Finsupp.mem_support_iff]; exact hts_mem t
      refine ⟨db_fin, τ', t1 + tr, .seq hex1 hexr, ?_, hfin_cv, ?_, ?_, hinv'⟩
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hts_card] at ht1
        have hmul : (5 * maxRelAr + T.qhUpdateBound S + 15) *
            ((db.relVal r hr).support.card +
              (rest.map fun ri : Fin L.rels.length => (db.relVal L.rels[ri]
                ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card).sum) =
            (5 * maxRelAr + T.qhUpdateBound S + 15) * (db.relVal r hr).support.card +
            (5 * maxRelAr + T.qhUpdateBound S + 15) *
              (rest.map fun ri : Fin L.rels.length => (db.relVal L.rels[ri]
                ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card).sum :=
          Nat.mul_add _ _ _
        change t1 + tr ≤ _
        rw [hmul]; omega
      · intro ri' hri'
        rcases List.mem_cons.mp hri' with rfl | hri'_r
        · have hne_rest : ∀ rj ∈ rest, L.rels[rj] ≠ r := fun rj hrj h =>
            hnd.1 ((Fin.ext ((List.Nodup.getElem_inj_iff L.rels_nodup).mp h)) ▸ hrj)
          rw [hfin_other r hr hne_rest, hdb1_r]
        · exact hfin_rest ri' hri'_r
      · intro r' hr' hne
        rw [hfin_other r' hr' (fun rj hrj => hne rj (List.mem_cons_of_mem _ hrj)),
          hdb1_other r' hr' (Ne.symm (hne ri List.mem_cons_self))]
  rcases hfold (List.finRange L.rels.length) (List.nodup_finRange _) db0 σ_in rfl
      (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) hinv0 with
    ⟨db_fin, σ₀, t_p, hex_p, ht_p, hcv_fin, hrel_fin, _, hinv_fin⟩
  have hdb_eq : db_fin = db := by
    have hrel_all : ∀ r hr, db_fin.relVal r hr = db.relVal r hr := by
      intro r hr
      rcases List.getElem_of_mem ((L.rels_mem r).mpr hr) with ⟨k, hk, hget⟩
      have h1 := hrel_fin ⟨k, hk⟩ (List.mem_finRange _)
      have haux : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
          db_fin.relVal r' hr' = db.relVal r' hr' → db_fin.relVal r hr = db.relVal r hr := by
        rintro _ _ rfl h; exact h
      exact haux L.rels[k] _ hget h1
    cases db_fin; cases db; simp only at hcv_fin hrel_all
    subst hcv_fin
    congr 1; funext r hr; exact hrel_all r hr
  rw [hdb_eq] at hinv_fin
  -- Bound the sum of support cards by `db.size`
  have hsum_le : ((List.finRange L.rels.length).map fun ri : Fin L.rels.length =>
      (db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card).sum ≤
      db.size := by
    let f : { r // r ∈ Voc.rels } → ℕ := fun r => (db.relVal r.1 r.2).support.card
    have hmap_eq : ((List.finRange L.rels.length).map fun ri : Fin L.rels.length =>
        (db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card).sum =
        Voc.rels.attach.sum f := by
      let g : Fin L.rels.length → { r // r ∈ Voc.rels } :=
        fun ri => ⟨L.rels[ri], (L.rels_mem _).mp (List.getElem_mem ri.isLt)⟩
      have hnd_g : ((List.finRange L.rels.length).map g).Nodup :=
        (List.nodup_finRange _).map fun a b h =>
          Fin.ext ((List.Nodup.getElem_inj_iff L.rels_nodup).mp (congrArg Subtype.val h))
      have htoFin : ((List.finRange L.rels.length).map g).toFinset = Voc.rels.attach := by
        ext ⟨r, hr⟩
        simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_attach,
          iff_true]
        rcases List.getElem_of_mem ((L.rels_mem r).mpr hr) with ⟨k, hk, hget⟩
        exact ⟨⟨k, hk⟩, Subtype.ext hget⟩
      have hsum_eq := List.sum_toFinset f hnd_g
      rw [htoFin] at hsum_eq
      rw [hsum_eq, List.map_map]; rfl
    rw [hmap_eq]
    refine le_trans (Finset.sum_le_sum fun r _ => ?_) (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨σ₀, t_p, hex_p, ?_, hinv_fin⟩
  have hlen_fr : (List.finRange L.rels.length).length = L.rels.length := List.length_finRange
  rw [hlen_fr] at ht_p
  dsimp only [C_p]
  nlinarith

/-! ## 4. Bucket-Tree Enumeration Cursor (`qhCursorPlan`) & Headline Upper Bounds -/

/-- Helper: every ancestor of a free variable node is a free variable node. -/
public theorem mem_anc_parent_freeVarNodes (hqh : Q.IsQHierarchical)
    (idx : Fin T.freeVarNodes.length) {x : Fin T.vars.length}
    (hmem : x ∈ T.anc (T.parent T.freeVarNodes[idx])) :
    x ∈ T.freeVarNodes := by
  have hi_free : T.isFreeNode (some T.freeVarNodes[idx]) = true :=
    T.mem_freeVarNodes_iff.mp (List.getElem_mem idx.isLt)
  rw [T.mem_freeVarNodes_iff]
  have aux : ∀ n (m : Fin T.vars.length), m.val = n →
      ∀ k ∈ T.ancIdx m, T.isFreeNode (some m) = true → T.isFreeNode (some k) = true := by
    intro n; refine Nat.strongRecOn n fun k ih m hm j hjm hmf => ?_
    rw [T.ancIdx_eq] at hjm
    rcases List.mem_append.mp hjm with h1 | h2
    · cases hp : T.parent m with
      | none => rw [hp] at h1; exact absurd h1 List.not_mem_nil
      | some p =>
        rw [hp] at h1
        have hpf : T.isFreeNode (some p) = true := by
          simp only [isFreeNode_some, decide_eq_true_eq] at hmf ⊢
          exact T.free_upward_closed hqh hp hmf
        exact ih p.val (hm ▸ T.parent_lt m p hp) p rfl j h1 hpf
    · rw [List.mem_singleton.mp h2]; exact hmf
  cases hp : T.parent T.freeVarNodes[idx] with
  | none => rw [hp] at hmem; exact absurd hmem List.not_mem_nil
  | some p =>
    rw [hp] at hmem
    have hpf : T.isFreeNode (some p) = true := by
      simp only [isFreeNode_some, decide_eq_true_eq] at hi_free ⊢
      exact T.free_upward_closed hqh hp hi_free
    exact aux p.val p rfl _ hmem hpf

/-- Helper: every element of `T.anc (T.parent v)` has strictly smaller `.val` than `v`. -/
private theorem mem_anc_parent_lt (v x : Fin T.vars.length) (hmem : x ∈ T.anc (T.parent v)) :
    x.val < v.val := by
  cases hp : T.parent v with
  | none => rw [hp] at hmem; exact absurd hmem List.not_mem_nil
  | some p =>
    rw [hp] at hmem
    have h1 := T.mem_ancIdx_le hmem
    have h2 := T.parent_lt v p hp
    omega

/-- Helper: `T.freeVarNodes` is strictly increasing in `.val`. -/
private theorem freeVarNodes_pairwise_lt :
    T.freeVarNodes.Pairwise (fun a b => a.val < b.val) := by
  simp only [freeVarNodes_eq]
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private noncomputable def qhRootLevel (B0 sumW : ℕ) : CursorLevel T.freeVarNodes.length where
  bank := T.rootDLBase B0 sumW
  keyAr := 0
  valAr := 0
  keyVars := Fin.elim0
  valVars := Fin.elim0
  valVars_inj := fun a => nomatch a

private noncomputable def qhFreeLevel (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (idx : Fin T.freeVarNodes.length) : CursorLevel T.freeVarNodes.length where
  bank := T.freeDLBase B0 sumW idx
  keyAr := (T.anc (T.parent T.freeVarNodes[idx])).length
  valAr := 1
  keyVars := fun r =>
    ⟨T.freeVarNodes.idxOf (T.anc (T.parent T.freeVarNodes[idx]))[r], List.idxOf_lt_length_of_mem
        (T.mem_anc_parent_freeVarNodes hqh idx (List.getElem_mem r.isLt))⟩
  valVars := fun _ => idx
  valVars_inj := fun a b _ => Subsingleton.elim a b

private noncomputable def qhLevel (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (i : Fin (1 + T.freeVarNodes.length)) : CursorLevel T.freeVarNodes.length :=
  if h0 : i.val = 0 then T.qhRootLevel B0 sumW
  else T.qhFreeLevel hqh B0 sumW ⟨i.val - 1, by omega⟩

private theorem qhLevel_zero (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (i : Fin (1 + T.freeVarNodes.length)) (h0 : i.val = 0) :
    T.qhLevel hqh B0 sumW i = T.qhRootLevel B0 sumW := by
  unfold qhLevel; exact dite_eq_left h0

private theorem qhLevel_pos (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (i : Fin (1 + T.freeVarNodes.length)) (h0 : i.val ≠ 0) :
    T.qhLevel hqh B0 sumW i = T.qhFreeLevel hqh B0 sumW ⟨i.val - 1, by omega⟩ := by
  unfold qhLevel; exact dite_eq_right h0

private noncomputable def qhHeadVarIdx (j : Fin (arity Q.head)) : Fin T.freeVarNodes.length :=
  have hv_free : Q.headVars j ∈ Q.freeVars := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hv_body : Q.headVars j ∈ Q.bodyVars := by
    have h := Q.headVars_eq_free
    have hsub : Q.freeVars ⊆ Q.bodyVars := by
      change Finset.univ.image Q.headVars ⊆ _; rw [h]; exact Finset.sdiff_subset
    exact hsub hv_free
  let k : Fin T.vars.length :=
    ⟨T.vars.idxOf (Q.headVars j), List.idxOf_lt_length_of_mem ((T.mem_vars _).mpr hv_body)⟩
  have hk_free : k ∈ T.freeVarNodes := by
    rw [T.mem_freeVarNodes_iff]
    have hk_get : T.vars[k] = Q.headVars j := List.getElem_idxOf _
    simp only [isFreeNode_some, decide_eq_true_eq, hk_get]; exact hv_free
  ⟨T.freeVarNodes.idxOf k, List.idxOf_lt_length_of_mem hk_free⟩

private theorem qhHeadVarIdx_spec (j : Fin (arity Q.head)) :
    T.vars[T.freeVarNodes[T.qhHeadVarIdx j]] = Q.headVars j := by
  have hv_free : Q.headVars j ∈ Q.freeVars := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hv_body : Q.headVars j ∈ Q.bodyVars := by
    have h := Q.headVars_eq_free
    have hsub : Q.freeVars ⊆ Q.bodyVars := by
      change Finset.univ.image Q.headVars ⊆ _; rw [h]; exact Finset.sdiff_subset
    exact hsub hv_free
  let k : Fin T.vars.length :=
    ⟨T.vars.idxOf (Q.headVars j), List.idxOf_lt_length_of_mem ((T.mem_vars _).mpr hv_body)⟩
  have h1 : T.freeVarNodes[T.qhHeadVarIdx j] = k := List.getElem_idxOf _
  exact (congrArg (fun u : Fin T.vars.length => T.vars[u]) h1).trans (List.getElem_idxOf _)

/-- The `(1 + T.freeVarNodes.length)`-level `CursorPlan` over `rootDLBase` and `freeDLBase`. -/
public noncomputable def qhCursorPlan (hqh : Q.IsQHierarchical) (B0 sumW : ℕ) :
    CursorPlan T.freeVarNodes.length (1 + T.freeVarNodes.length) (arity Q.head) where
  level := T.qhLevel hqh B0 sumW
  headVars := T.qhHeadVarIdx
  key_earlier i r := by
    by_cases h0 : i.val = 0
    · have hL := T.qhLevel_zero hqh B0 sumW i h0
      exact False.elim (nomatch (Fin.cast (congrArg CursorLevel.keyAr hL) r))
    · let idx : Fin T.freeVarNodes.length := ⟨i.val - 1, by omega⟩
      have hLi := T.qhLevel_pos hqh B0 sumW i h0
      let r' : Fin (T.anc (T.parent T.freeVarNodes[idx])).length :=
        Fin.cast (congrArg CursorLevel.keyAr hLi) r
      let ancNode := (T.anc (T.parent T.freeVarNodes[idx]))[r']
      have hmem := T.mem_anc_parent_freeVarNodes hqh idx (List.getElem_mem r'.isLt)
      let pIdx : Fin T.freeVarNodes.length :=
        ⟨T.freeVarNodes.idxOf ancNode, List.idxOf_lt_length_of_mem hmem⟩
      have hp_lt_v : ancNode.val < T.freeVarNodes[idx].val :=
        T.mem_anc_parent_lt T.freeVarNodes[idx] ancNode (List.getElem_mem r'.isLt)
      have hpIdx_lt : pIdx.val < idx.val := by
        by_contra hge; push Not at hge
        have hget : T.freeVarNodes[pIdx] = ancNode := List.getElem_idxOf _
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hveq : T.freeVarNodes[pIdx] = T.freeVarNodes[idx] := congrArg _ (Fin.ext heq.symm)
          rw [hget] at hveq; rw [hveq] at hp_lt_v; omega
        · have hpw := List.pairwise_iff_getElem.mp T.freeVarNodes_pairwise_lt idx.val pIdx.val
            idx.isLt pIdx.isLt hlt
          change T.freeVarNodes[idx].val < T.freeVarNodes[pIdx].val at hpw
          rw [hget] at hpw; omega
      let j : Fin (1 + T.freeVarNodes.length) := ⟨pIdx.val + 1, by omega⟩
      have hj0 : j.val ≠ 0 := Nat.succ_ne_zero pIdx.val
      have hLj : T.qhLevel hqh B0 sumW j = T.qhFreeLevel hqh B0 sumW pIdx :=
        T.qhLevel_pos hqh B0 sumW j hj0
      have haux : ∀ (Li Lj : CursorLevel T.freeVarNodes.length)
          (hi : Li = T.qhFreeLevel hqh B0 sumW idx)
          (hj : Lj = T.qhFreeLevel hqh B0 sumW pIdx) (r0 : Fin Li.keyAr),
          Fin.cast (congrArg CursorLevel.keyAr hi) r0 = r' →
          ∃ q : Fin Lj.valAr, Lj.valVars q = Li.keyVars r0 := by
        rintro _ _ rfl rfl r0 hr0
        refine ⟨⟨0, by dsimp [qhFreeLevel]; omega⟩, ?_⟩
        apply Fin.ext
        dsimp only [qhFreeLevel, pIdx, ancNode]
        have hr_eq : (r0 : ℕ) = (r' : ℕ) := by
          simpa [Fin.val_cast] using congrArg Fin.val hr0
        congr 2; exact Fin.ext hr_eq.symm
      rcases haux _ _ hLi hLj r rfl with ⟨q, hq⟩
      exact ⟨j, Nat.lt_of_lt_of_le (Nat.succ_lt_succ hpIdx_lt) (by dsimp [idx]; omega), q, hq⟩
  val_disjoint i j p q hEq := by
    by_cases hi0 : i.val = 0
    · exact False.elim (nomatch (Fin.cast (congrArg CursorLevel.valAr
        (T.qhLevel_zero hqh B0 sumW i hi0)) p))
    · by_cases hj0 : j.val = 0
      · exact False.elim (nomatch (Fin.cast (congrArg CursorLevel.valAr
          (T.qhLevel_zero hqh B0 sumW j hj0)) q))
      · have haux : ∀ (L1 L2 : CursorLevel T.freeVarNodes.length)
            (idx1 idx2 : Fin T.freeVarNodes.length),
            L1 = T.qhFreeLevel hqh B0 sumW idx1 → L2 = T.qhFreeLevel hqh B0 sumW idx2 →
            ∀ (p1 : Fin L1.valAr) (q1 : Fin L2.valAr), L1.valVars p1 = L2.valVars q1 →
              idx1 = idx2 := by
          rintro _ _ _ _ rfl rfl _ _ h; exact h
        have hidx := haux _ _ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
          (T.qhLevel_pos hqh B0 sumW i hi0) (T.qhLevel_pos hqh B0 sumW j hj0) p q hEq
        have hval := congrArg Fin.val hidx
        exact Fin.ext (by dsimp only at hval; omega)
  val_cover x := by
    let i : Fin (1 + T.freeVarNodes.length) := ⟨x.val + 1, by omega⟩
    have hi0 : i.val ≠ 0 := Nat.succ_ne_zero x.val
    have hLi : T.qhLevel hqh B0 sumW i = T.qhFreeLevel hqh B0 sumW x :=
      T.qhLevel_pos hqh B0 sumW i hi0
    have haux : ∀ (L1 : CursorLevel T.freeVarNodes.length),
        L1 = T.qhFreeLevel hqh B0 sumW x → ∃ q : Fin L1.valAr, L1.valVars q = x := by
      rintro _ rfl; exact ⟨⟨0, by dsimp [qhFreeLevel]; omega⟩, rfl⟩
    rcases haux _ hLi with ⟨q, hq⟩
    exact ⟨i, q, hq⟩

private theorem qhCursorPlan_level_zero (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (i : Fin (1 + T.freeVarNodes.length)) (h0 : i.val = 0) :
    (T.qhCursorPlan hqh B0 sumW).level i = T.qhRootLevel B0 sumW :=
  T.qhLevel_zero hqh B0 sumW i h0

private theorem qhCursorPlan_level_pos (hqh : Q.IsQHierarchical) (B0 sumW : ℕ)
    (i : Fin (1 + T.freeVarNodes.length)) (h0 : i.val ≠ 0) :
    (T.qhCursorPlan hqh B0 sumW).level i =
      T.qhFreeLevel hqh B0 sumW ⟨i.val - 1, by omega⟩ :=
  T.qhLevel_pos hqh B0 sumW i h0

private theorem vtreeMemInv_frame {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) {σ σ' : URAMState K}
    (hn : σ'.nMem = σ.nMem) (hk : σ'.kMem = σ.kMem)
    (hinv : T.VTreeMemInv hno hqh S B0 A σ) :
    T.VTreeMemInv hno hqh S B0 A σ' := by
  rcases hinv with ⟨hat, hbd, hfr, hrt⟩
  exact ⟨by simpa [hk] using hat, fun i hb => ⟨by simpa [hk] using (hbd i hb).1,
      sumShiftedInv_frame S _ _ (σ₁ := σ) (fun b _ _ =>
        ⟨congrFun hn.symm b, congrFun hk.symm b⟩) (hbd i hb).2⟩,
    fun idx => ⟨by simpa [hn] using (hfr idx).1, by simpa [hn] using (hfr idx).2.1,
      let ⟨rep⟩ := (hfr idx).2.2
      ⟨rep.frame fun b _ _ => ⟨congrFun hn.symm b, congrFun hk.symm b⟩⟩⟩, let ⟨rep⟩ := hrt
    ⟨rep.frame fun b _ _ => ⟨congrFun hn.symm b, congrFun hk.symm b⟩⟩⟩

private theorem cursorPlan_writes_empty {nv m outAr : ℕ} (P : CursorPlan nv m outAr) :
    P.initProg.writesNBank = ∅ ∧ P.initProg.writesKBank = ∅ ∧
    P.nextProg.writesNBank = ∅ ∧ P.nextProg.writesKBank = ∅ := by
  have hseq : ∀ ls : List URAMStmt, (∀ s ∈ ls, s.writesNBank = ∅ ∧ s.writesKBank = ∅) →
      (URAMStmt.seqList ls).writesNBank = ∅ ∧ (URAMStmt.seqList ls).writesKBank = ∅ := by
    intro ls; induction ls with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons s r ih =>
      intro h; cases r with
      | nil => exact h s List.mem_cons_self
      | cons _ _ =>
        have h1 := h s List.mem_cons_self
        have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        simp [h1.1, h1.2, h2.1, h2.2]
  have hreset : ∀ idx, (P.resetFrom idx).writesNBank = ∅ ∧ (P.resetFrom idx).writesKBank = ∅ := by
    intro idx
    refine Nat.strongRecOn (motive := fun d => ∀ i, m - i = d →
      (P.resetFrom i).writesNBank = ∅ ∧ (P.resetFrom i).writesKBank = ∅) (m - idx)
      (fun _ ih i _ => ?_) idx rfl
    rw [CursorPlan.resetFrom_eq]; split_ifs with h
    · have hn := ih (m - (i + 1)) (by omega) (i + 1) rfl
      refine hseq _ fun s hs => ?_
      rcases (by simpa using hs : s = _ ∨ s = _) with rfl | rfl
      · exact ⟨dlHeadProg_writesNBank .., dlHeadProg_writesKBank ..⟩
      · simp [URAMInstr.writesNBank_eq,
          URAMInstr.writesKBank_eq, dlReadNodeProg_writesNBank, dlReadNodeProg_writesKBank, hn.1,
            hn.2]
    · simp [URAMInstr.writesNBank_eq, URAMInstr.writesKBank_eq]
  have hadv : ∀ idx, (P.advanceFrom idx).writesNBank = ∅ ∧ (P.advanceFrom idx).writesKBank = ∅ := by
    intro idx; induction idx with
    | zero =>
      rw [CursorPlan.advanceFrom_zero]; split_ifs
      · simp [URAMInstr.writesNBank_eq,
          URAMInstr.writesKBank_eq, dlReadNodeProg_writesNBank, dlReadNodeProg_writesKBank,
          (hreset 1).1, (hreset 1).2]
      · simp [URAMInstr.writesNBank_eq, URAMInstr.writesKBank_eq]
    | succ k ih =>
      rw [CursorPlan.advanceFrom_succ]; split_ifs
      · simp [URAMInstr.writesNBank_eq,
          URAMInstr.writesKBank_eq, dlReadNodeProg_writesNBank, dlReadNodeProg_writesKBank,
          (hreset (k + 2)).1, (hreset (k + 2)).2, ih.1, ih.2]
      · exact ih
  have hemit : P.emitCurrent.writesNBank = ∅ ∧ P.emitCurrent.writesKBank = ∅ :=
    hseq _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact hseq _ fun t ht => by rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact hseq _ fun t ht => by rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
  refine ⟨(hreset 0).1, (hreset 0).2, ?_, ?_⟩
  · simp only [CursorPlan.nextProg_eq]
    simp only [URAMStmt.writesNBank_ifnz, URAMStmt.writesNBank_seq, URAMStmt.writesNBank_instr,
      URAMInstr.writesNBank_eq, hemit.1, Finset.empty_union, Finset.union_empty]
    split_ifs; · rfl
    · exact (hadv (m - 1)).1
  · simp only [CursorPlan.nextProg_eq]
    simp only [URAMStmt.writesKBank_ifnz, URAMStmt.writesKBank_seq, URAMStmt.writesKBank_instr,
      URAMInstr.writesKBank_eq, hemit.2, Finset.empty_union, Finset.union_empty]
    split_ifs; · rfl
    · exact (hadv (m - 1)).2

private noncomputable def qhExtVal (ν : Fin T.freeVarNodes.length → ℕ+) (x : Var) : ℕ+ :=
  @dite _ (∃ idx : Fin T.freeVarNodes.length, T.vars[T.freeVarNodes[idx]] = x)
    (Classical.propDecidable _) (fun hx => ν (Classical.choose hx)) (fun _ => 1)

private theorem qhExtVal_at (ν : Fin T.freeVarNodes.length → ℕ+) (idx : Fin T.freeVarNodes.length) :
    T.qhExtVal ν T.vars[T.freeVarNodes[idx]] = ν idx := by
  classical
  have hex : ∃ idx' : Fin T.freeVarNodes.length,
      T.vars[T.freeVarNodes[idx']] = T.vars[T.freeVarNodes[idx]] := ⟨idx, rfl⟩
  dsimp only [qhExtVal]; simp only [hex, ↓reduceDIte]
  have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp (Classical.choose_spec hex)
  have hidx := (List.Nodup.getElem_inj_iff T.freeVarNodes_nodup).mp (Fin.ext hnod)
  exact congrArg ν (Fin.ext hidx)

private noncomputable def qhCursorM {K : Type*} [CommSemiring K]
    (hqh : Q.IsQHierarchical) (B0 sumW : ℕ) (A : T.VTreeState K)
    (i : Fin (1 + T.freeVarNodes.length)) :
    (Fin ((T.qhCursorPlan hqh B0 sumW).level i).keyAr → ℕ+) →
    (Fin ((T.qhCursorPlan hqh B0 sumW).level i).valAr → ℕ+) → K :=
  if h0 : i.val = 0 then
    fun k v => T.rootDLMap A
      (fun r => k (Fin.cast (congrArg CursorLevel.keyAr
        (T.qhCursorPlan_level_zero hqh B0 sumW i h0)).symm r))
      (fun q => v (Fin.cast (congrArg CursorLevel.valAr
        (T.qhCursorPlan_level_zero hqh B0 sumW i h0)).symm q))
  else
    let idx : Fin T.freeVarNodes.length := ⟨i.val - 1, by omega⟩
    fun k v => T.freeDLMap A T.freeVarNodes[idx]
      (fun r => k (Fin.cast (congrArg CursorLevel.keyAr
        (T.qhCursorPlan_level_pos hqh B0 sumW i h0)).symm r))
      (fun q => v (Fin.cast (congrArg CursorLevel.valAr
        (T.qhCursorPlan_level_pos hqh B0 sumW i h0)).symm q))

private theorem qhCursorM_eval_zero {K : Type*} [CommSemiring K]
    (hqh : Q.IsQHierarchical) (B0 sumW : ℕ) (A : T.VTreeState K)
    (ν : Fin T.freeVarNodes.length → ℕ+) :
    T.qhCursorM hqh B0 sumW A ⟨0, by omega⟩
      (fun r => ν (((T.qhCursorPlan hqh B0 sumW).level ⟨0, by omega⟩).keyVars r))
      (fun q => ν (((T.qhCursorPlan hqh B0 sumW).level ⟨0, by omega⟩).valVars q)) =
    T.activeWeight A none Fin.elim0 := by
  dsimp only [qhCursorM]; rw [dite_eq_left rfl, rootDLMap_eq]

private theorem qhCursorM_eval_succ {K : Type*} [CommSemiring K]
    (hqh : Q.IsQHierarchical) (B0 sumW : ℕ) (A : T.VTreeState K)
    (idx : Fin T.freeVarNodes.length) (ν : Fin T.freeVarNodes.length → ℕ+) :
    T.qhCursorM hqh B0 sumW A ⟨idx.val + 1, by omega⟩
      (fun r => ν (((T.qhCursorPlan hqh B0 sumW).level ⟨idx.val + 1, by omega⟩).keyVars r))
      (fun q => ν (((T.qhCursorPlan hqh B0 sumW).level ⟨idx.val + 1, by omega⟩).valVars q)) =
    T.activeWeight A (some T.freeVarNodes[idx])
      (T.projVal (some T.freeVarNodes[idx]) (T.qhExtVal ν)) := by
  have hnz : (⟨idx.val + 1, by omega⟩ : Fin (1 + T.freeVarNodes.length)).val ≠ 0 :=
    Nat.succ_ne_zero idx.val
  have hlev : (T.qhCursorPlan hqh B0 sumW).level ⟨idx.val + 1, by omega⟩ =
      T.qhFreeLevel hqh B0 sumW idx :=
    T.qhCursorPlan_level_pos hqh B0 sumW _ hnz
  simp only [qhCursorM]; rw [dite_eq_right hnz]; simp only [freeDLMap_eq]
  have hps : ∀ (c : Fin T.vars.length) (μ : Var → ℕ+),
      T.projVal (some c) μ = T.snocTuple c (T.projVal (T.parent c) μ) (μ T.vars[c]) :=
    fun c μ => by
      simpa [Function.update_eq_self,
        childTuple_eq] using T.projVal_childTuple c rfl μ (μ T.vars[c])
  have hgen : ∀ (L0 : CursorLevel T.freeVarNodes.length)
      (hEq : L0 = T.qhFreeLevel hqh B0 sumW idx)
      (hk : (T.anc (T.parent T.freeVarNodes[idx])).length = L0.keyAr) (hv : 1 = L0.valAr),
      T.activeWeight A (some T.freeVarNodes[idx])
        (T.snocTuple T.freeVarNodes[idx]
          (fun r => ν (L0.keyVars (Fin.cast hk r)))
          (ν (L0.valVars (Fin.cast hv ⟨0, by omega⟩)))) =
      T.activeWeight A (some T.freeVarNodes[idx])
        (T.projVal (some T.freeVarNodes[idx]) (T.qhExtVal ν)) := by
    rintro _ rfl hk hv
    congr 1
    have hp : (fun r : Fin (T.anc (T.parent T.freeVarNodes[idx])).length =>
        ν ((T.qhFreeLevel hqh B0 sumW idx).keyVars (Fin.cast hk r))) =
        T.projVal (T.parent T.freeVarNodes[idx]) (T.qhExtVal ν) := by
      funext r
      let ancNode := (T.anc (T.parent T.freeVarNodes[idx]))[r]
      let pIdx : Fin T.freeVarNodes.length :=
        ⟨T.freeVarNodes.idxOf ancNode, List.idxOf_lt_length_of_mem
          (T.mem_anc_parent_freeVarNodes hqh idx (List.getElem_mem r.isLt))⟩
      have hget : T.freeVarNodes[pIdx] = ancNode := List.getElem_idxOf _
      have hvars : T.vars[T.freeVarNodes[pIdx]] = T.vars[ancNode] :=
        congrArg (fun u : Fin T.vars.length => T.vars[u]) hget
      change ν pIdx = T.qhExtVal ν T.vars[ancNode]
      rw [← hvars, T.qhExtVal_at ν pIdx]
    rw [hp]
    have hval_eq : ν ((T.qhFreeLevel hqh B0 sumW idx).valVars (Fin.cast hv ⟨0, by omega⟩)) =
        T.qhExtVal ν T.vars[T.freeVarNodes[idx]] := by
      dsimp only [qhFreeLevel]; exact (T.qhExtVal_at ν idx).symm
    rw [hval_eq]
    exact (hps T.freeVarNodes[idx] (T.qhExtVal ν)).symm
  exact hgen ((T.qhCursorPlan hqh B0 sumW).level ⟨idx.val + 1, by omega⟩) hlev _ _

private theorem qhCursorPlan_fullReduced {K : Type*} [CommSemiring K]
    (hqh : Q.IsQHierarchical) (B0 sumW : ℕ) (A : T.VTreeState K) :
    (T.qhCursorPlan hqh B0 sumW).FullReduced (T.qhCursorM hqh B0 sumW A) := by
  classical
  let P := T.qhCursorPlan hqh B0 sumW
  let m := 1 + T.freeVarNodes.length
  let M := T.qhCursorM hqh B0 sumW A
  intro i ν hprev hi_pos
  let idx : Fin T.freeVarNodes.length := ⟨i.val - 1, by omega⟩
  have hi_eq : i = ⟨idx.val + 1, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
  let v := T.freeVarNodes[idx]
  have hv_free : T.isFreeNode (some v) = true :=
    T.mem_freeVarNodes_iff.mp (List.getElem_mem idx.isLt)
  have hex_x : ∃ x : ℕ+, T.activeWeight A (some v)
      (T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x) ≠ 0 := by
    have haux : ∀ pv : Option (Fin T.vars.length), T.parent v = pv →
        ∃ x : ℕ+, T.activeWeight A (some v)
          (T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x) ≠ 0 := by
      intro pv hp; cases pv with
      | none =>
        have h0_nz := hprev ⟨0, by omega⟩ hi_pos
        rw [T.qhCursorM_eval_zero hqh B0 sumW A ν] at h0_nz
        have hact_r : T.isActiveRoot A := by
          by_contra hna; apply h0_nz
          rw [T.activeWeight_eq A none Fin.elim0, T.isActive_none A Fin.elim0, ite_eq_right hna]
        rcases hact_r.2 v (T.mem_freeChildren_iff.mpr ⟨hp, hv_free⟩) with ⟨x, hx_act⟩
        refine ⟨x, ?_⟩
        have hch : T.childTuple v hp Fin.elim0 x =
            T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x := by
          have aux : ∀ (u : Option (Fin T.vars.length)) (hu : T.parent v = u)
              (κ : Fin (T.anc u).length → ℕ+),
              (∀ h : u = none, ∀ r, κ r = Fin.elim0 (Fin.cast (by rw [h]; rfl) r)) →
              T.childTuple v hu κ x =
                T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x := by
            rintro _ rfl κ _; simp only [childTuple_eq]; congr 1; funext r
            have hlen : (T.anc (T.parent v)).length = 0 := by rw [hp]; rfl
            exact absurd r.isLt (by omega)
          exact aux none hp Fin.elim0 (fun _ r => nomatch r)
        rw [← hch]
        have hlw_nz := (T.isActiveIdx_iff A v _).mp hx_act |>.1
        simp [activeWeight_eq, isActive_some, hx_act, hlw_nz]
      | some p =>
        have hp_free : T.isFreeNode (some p) = true := by
          simp only [isFreeNode_some, decide_eq_true_eq] at hv_free ⊢
          exact T.free_upward_closed hqh hp hv_free
        let pIdx : Fin T.freeVarNodes.length :=
          ⟨T.freeVarNodes.idxOf p, List.idxOf_lt_length_of_mem (T.mem_freeVarNodes_iff.mpr hp_free)⟩
        have hp_get : T.freeVarNodes[pIdx] = p := List.getElem_idxOf _
        have hp_lt_idx : pIdx.val < idx.val := by
          by_contra hge; push Not at hge
          have hlt_v := T.parent_lt v p hp
          rcases eq_or_lt_of_le hge with heq | hlt
          · have : p = v := hp_get.symm.trans (congrArg
              (fun k : Fin T.freeVarNodes.length => T.freeVarNodes[k]) (Fin.ext heq.symm))
            omega
          · have hpw := List.pairwise_iff_getElem.mp T.freeVarNodes_pairwise_lt idx.val pIdx.val
              idx.isLt pIdx.isLt hlt
            change v.val < T.freeVarNodes[pIdx].val at hpw; rw [hp_get] at hpw; omega
        have hp_lt_i : (⟨pIdx.val + 1, by omega⟩ : Fin m) < i :=
          Nat.lt_of_lt_of_le (Nat.succ_lt_succ hp_lt_idx) (by dsimp [idx]; omega)
        have hp_nz := hprev ⟨pIdx.val + 1, by omega⟩ hp_lt_i
        rw [T.qhCursorM_eval_succ hqh B0 sumW A pIdx ν] at hp_nz
        have hact_p : T.isActiveIdx A p (T.projVal (some p) (T.qhExtVal ν)) := by
          by_contra hna; apply hp_nz; rw [hp_get]; simp [activeWeight_eq,
            isActive_some, hna]
        rcases ((T.isActiveIdx_iff A p _).mp hact_p).2 v
            (T.mem_freeChildren_iff.mpr ⟨hp, hv_free⟩) with ⟨x, hx_act⟩
        refine ⟨x, ?_⟩
        have hch : T.childTuple v hp (T.projVal (some p) (T.qhExtVal ν)) x =
            T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x := by
          have aux : ∀ (u : Option (Fin T.vars.length)) (hu : T.parent v = u),
              T.childTuple v hu (T.projVal u (T.qhExtVal ν)) x =
                T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x := by rintro _ rfl; rfl
          exact aux (some p) hp
        rw [← hch]
        have hlw_nz := (T.isActiveIdx_iff A v _).mp hx_act |>.1
        simp [activeWeight_eq, isActive_some, hx_act, hlw_nz]
    exact haux (T.parent v) rfl
  rcases hex_x with ⟨x, hx⟩
  refine ⟨fun _ => x, ?_⟩
  let i1 : Fin m := ⟨idx.val + 1, by omega⟩
  have hν' : M i1 (fun r => ν ((P.level i1).keyVars r)) (fun _ => x) =
      T.activeWeight A (some v) (T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal ν)) x) := by
    let νx := Function.update ν idx x
    have hsame_key : (fun r : Fin (P.level i1).keyAr => ν ((P.level i1).keyVars r)) =
        (fun r : Fin (P.level i1).keyAr => νx ((P.level i1).keyVars r)) := by
      funext r
      rcases P.key_earlier i1 r with ⟨j, hjlt, q, hq⟩
      have hne : (P.level i1).keyVars r ≠ idx := by
        rw [← hq]
        by_cases hj0 : j.val = 0
        · exact False.elim (nomatch (Fin.cast (congrArg CursorLevel.valAr
            (T.qhCursorPlan_level_zero hqh B0 sumW j hj0)) q))
        · have haux : ∀ (Lj : CursorLevel T.freeVarNodes.length),
              Lj = T.qhFreeLevel hqh B0 sumW ⟨j.val - 1, by omega⟩ →
              ∀ q0 : Fin Lj.valAr, Lj.valVars q0 = ⟨j.val - 1, by omega⟩ := by
            rintro _ rfl _; rfl
          rw [haux _ (T.qhCursorPlan_level_pos hqh B0 sumW j hj0) q]
          intro h; have := congrArg Fin.val h; dsimp only [i1] at hjlt; dsimp only at this; omega
      simp [νx, Function.update_of_ne hne]
    have hsame_val : (fun _ : Fin (P.level i1).valAr => x) =
        (fun q => νx ((P.level i1).valVars q)) := by
      funext q
      have hLi1 : P.level i1 = T.qhFreeLevel hqh B0 sumW idx :=
        T.qhCursorPlan_level_pos hqh B0 sumW i1 (Nat.succ_ne_zero idx.val)
      have haux : ∀ (L1 : CursorLevel T.freeVarNodes.length),
          L1 = T.qhFreeLevel hqh B0 sumW idx → ∀ q0 : Fin L1.valAr, L1.valVars q0 = idx :=
        by rintro _ rfl _; rfl
      rw [haux _ hLi1 q]; simp [νx]
    rw [hsame_key, hsame_val]; dsimp only [M, P, i1]
    rw [T.qhCursorM_eval_succ hqh B0 sumW A idx νx]
    congr 1
    have hps : T.projVal (some v) (T.qhExtVal νx) =
        T.snocTuple v (T.projVal (T.parent v) (T.qhExtVal νx)) (T.qhExtVal νx T.vars[v]) := by
      simpa [Function.update_eq_self, childTuple_eq] using
        T.projVal_childTuple v rfl (T.qhExtVal νx) (T.qhExtVal νx T.vars[v])
    rw [hps, T.qhExtVal_at νx idx]
    simp only [νx, Function.update_self]; congr 1; funext r; simp only [projVal_apply]
    let pIdx : Fin T.freeVarNodes.length :=
      ⟨T.freeVarNodes.idxOf (T.anc (T.parent v))[r], List.idxOf_lt_length_of_mem
        (T.mem_anc_parent_freeVarNodes hqh idx (List.getElem_mem r.isLt))⟩
    have hget : T.freeVarNodes[pIdx] = (T.anc (T.parent v))[r] := List.getElem_idxOf _
    have hne : pIdx ≠ idx := by
      intro heq
      have hv_eq : v = (T.anc (T.parent v))[r] :=
        (congrArg (fun k : Fin T.freeVarNodes.length => T.freeVarNodes[k]) heq.symm).trans hget
      have hlt := T.mem_anc_parent_lt v (T.anc (T.parent v))[r] (List.getElem_mem r.isLt)
      rw [← hv_eq] at hlt; omega
    have hvars : T.vars[T.freeVarNodes[pIdx]] = T.vars[(T.anc (T.parent v))[r]] :=
      congrArg (fun u : Fin T.vars.length => T.vars[u]) hget
    rw [← hvars, T.qhExtVal_at νx pIdx, T.qhExtVal_at ν pIdx]; simp [νx, Function.update_of_ne hne]
  have hcast_M : ∀ (i' : Fin m), i' = i1 →
      M i' (fun r => ν ((P.level i').keyVars r)) (fun _ => x) =
        M i1 (fun r => ν ((P.level i1).keyVars r)) (fun _ => x) := by rintro _ rfl; rfl
  change M i _ _ ≠ 0; rw [hcast_M i hi_eq, hν']; exact hx

private theorem qhCursorPlan_enum_spec {K : Type*} [CommSemiring K] [NoZeroDivisors K]
    {ops : URAMOps K} (S : SumMaintainable ops) (B0 : ℕ)
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (db : Database K Voc) (σ : URAMState K)
    (hinv : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db) σ) :
    let P := T.qhCursorPlan hqh B0 S.bankWidth
    let m := 1 + T.freeVarNodes.length
    let C_d := arity Q.head + m + 5 + (m + 1) * ((m + 3) * P.levelStepBound)
    ∃ σ_e t_i outs, URAMExec ops P.initProg σ σ_e t_i ∧ t_i ≤ C_d * (1 + 1) ∧
      EnumTrace ops P.nextProg P.doneReg P.outReg P.outKReg (C_d * (1 + 1)) σ_e outs ∧
      outs.Nodup ∧ ∀ p, p ∈ outs ↔ p ∈ Q.ansEnum db := by
  classical
  intro P m C_d
  let A := T.stateOfDb hno hqh db
  let M := T.qhCursorM hqh B0 S.bankWidth A
  have hdl : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ := by
    intro i; by_cases h0 : i.val = 0
    · have rep := Classical.choice hinv.2.2.2
      have hL := T.qhCursorPlan_level_zero hqh B0 S.bankWidth i h0
      have aux : ∀ (bk ka va : ℕ) (h1 : bk = T.rootDLBase B0 S.bankWidth)
          (h2 : ka = 0) (h3 : va = 0),
          DLRep bk ka va (fun k v => T.rootDLMap A (fun r => k (Fin.cast h2.symm r))
            (fun q => v (Fin.cast h3.symm q))) σ := by rintro _ _ _ rfl rfl rfl; exact rep
      have hM : M i = fun k v => T.rootDLMap A
          (fun r => k (Fin.cast (congrArg CursorLevel.keyAr hL).symm r))
          (fun q => v (Fin.cast (congrArg CursorLevel.valAr hL).symm q)) := by
        funext k v; dsimp only [M, qhCursorM]; rw [dite_eq_left h0]
      rw [hM]; exact aux _ _ _ (congrArg CursorLevel.bank hL)
        (congrArg CursorLevel.keyAr hL) (congrArg CursorLevel.valAr hL)
    · let idx : Fin T.freeVarNodes.length := ⟨i.val - 1, by omega⟩
      have rep := Classical.choice (hinv.2.2.1 idx).2.2
      have hL := T.qhCursorPlan_level_pos hqh B0 S.bankWidth i h0
      have aux : ∀ (bk ka va : ℕ) (h1 : bk = T.freeDLBase B0 S.bankWidth idx)
          (h2 : ka = (T.anc (T.parent T.freeVarNodes[idx])).length) (h3 : va = 1),
          DLRep bk ka va (fun k v => T.freeDLMap A T.freeVarNodes[idx]
            (fun r => k (Fin.cast h2.symm r)) (fun q => v (Fin.cast h3.symm q))) σ := by
        rintro _ _ _ rfl rfl rfl; exact rep
      have hM : M i = fun k v => T.freeDLMap A T.freeVarNodes[idx]
          (fun r => k (Fin.cast (congrArg CursorLevel.keyAr hL).symm r))
          (fun q => v (Fin.cast (congrArg CursorLevel.valAr hL).symm q)) := by
        funext k v; dsimp only [M, qhCursorM]; rw [dite_eq_right h0]
      rw [hM]; exact aux _ _ _ (congrArg CursorLevel.bank hL)
        (congrArg CursorLevel.keyAr hL) (congrArg CursorLevel.valAr hL)
  have hhead_surj : ∀ x : Fin T.freeVarNodes.length,
      ∃ j : Fin (arity Q.head), P.headVars j = x := by
    intro x
    have hx_free : T.vars[T.freeVarNodes[x]] ∈ Q.freeVars := by
      simpa [isFreeNode_none,
        isFreeNode_some] using T.mem_freeVarNodes_iff.mp (List.getElem_mem x.isLt)
    rcases Finset.mem_image.mp hx_free with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    have hspec : T.vars[T.freeVarNodes[P.headVars j]] = T.vars[T.freeVarNodes[x]] :=
      (T.qhHeadVarIdx_spec j).trans hj
    have hv_eq : T.freeVarNodes[P.headVars j] = T.freeVarNodes[x] :=
      Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp hspec)
    exact Fin.ext ((List.Nodup.getElem_inj_iff T.freeVarNodes_nodup).mp hv_eq)
  rcases P.cursor_spec ops hdl (T.qhCursorPlan_fullReduced hqh B0 S.bankWidth A) hhead_surj with
    ⟨σ_e, t_i, outs, hex_i, ht_i, _, _, htr, hnd, hiff⟩
  have hC_d_le : (m + 1) * P.levelStepBound ≤ C_d * (1 + 1) := by
    have h1 : (m + 1) * P.levelStepBound ≤ (m + 1) * ((m + 3) * P.levelStepBound) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    dsimp only [C_d]; omega
  have htr_mono : ∀ {τ' l d₁ d₂}, d₁ ≤ d₂ →
      EnumTrace ops P.nextProg P.doneReg P.outReg P.outKReg d₁ τ' l →
      EnumTrace ops P.nextProg P.doneReg P.outReg P.outKReg d₂ τ' l := by
    intro τ' l d₁ d₂ hd h; induction h with
    | stop hx ht' hdn => exact .stop hx (le_trans ht' hd) hdn
    | emit hx ht' hdn hpos _ ih => exact .emit hx (le_trans ht' hd) hdn hpos ih
  refine ⟨σ_e, t_i, outs, hex_i, le_trans ht_i hC_d_le,
    htr_mono (by dsimp only [C_d, m]; omega) htr, hnd, ?_⟩
  have hfold_prod : ∀ (l : List (Fin m)) (f : Fin m → K) (a : K),
      l.foldl (fun acc i => acc * f i) a = a * (l.map f).prod := by
    intro l f; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [List.foldl_cons, ih, mul_assoc]
  have hfoldl_eq : ∀ (ν : Fin T.freeVarNodes.length → ℕ+), (List.finRange m).foldl
        (fun acc i => acc * M i (fun r => ν ((P.level i).keyVars r))
          (fun q => ν ((P.level i).valVars q))) 1 =
      Q.bodyFormula.eval db (T.qhExtVal ν) := by
    intro ν
    rw [hfold_prod, one_mul, T.eval_bodyFormula_eq_prod_activeWeight hno hqh db (T.qhExtVal ν)]
    have hfr_succ : List.finRange m =
        ⟨0, by omega⟩ :: (List.finRange T.freeVarNodes.length).map
          (fun idx => ⟨idx.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp only [List.length_finRange, List.length_cons, List.length_map, m]; omega
      · intro k _ _; cases k <;> simp
    rw [hfr_succ, List.map_cons, List.prod_cons, List.map_map]
    dsimp only [M, P]
    rw [T.qhCursorM_eval_zero hqh B0 S.bankWidth A ν]
    congr 1
    have hmap_idx : T.freeVarNodes =
        (List.finRange T.freeVarNodes.length).map (fun idx => T.freeVarNodes[idx]) :=
      (List.ext_getElem (by simp) (fun _ _ _ => by simp)).symm
    conv_rhs => rw [hmap_idx, List.map_map]
    congr 1; exact List.map_congr_left fun idx _ => T.qhCursorM_eval_succ hqh B0 S.bankWidth A idx ν
  have hhead_var_val : ∀ (ν : Fin T.freeVarNodes.length → ℕ+) (j : Fin (arity Q.head)),
      ν (P.headVars j) = T.qhExtVal ν (Q.headVars j) := fun ν j => by
    rw [← T.qhExtVal_at ν (P.headVars j)]
    exact congrArg (T.qhExtVal ν) (T.qhHeadVarIdx_spec j)
  intro ⟨d, w⟩
  rw [hiff]
  change _ ↔ Q.toFOQuery.evalHead db d = w ∧ w ≠ 0
  have hev_app : Q.toFOQuery.evalHead db d =
      if TupleMatchesVars d Q.headVars then
        Q.bodyFormula.eval db (valuationOfTuple Q.headVars d)
      else 0 := FOQuery.evalHead_apply Q.toFOQuery db d
  rw [hev_app]
  constructor
  · rintro ⟨ν, hdj, hnz, hw⟩
    dsimp only at hdj hw; rw [hfoldl_eq] at hw
    have htm : TupleMatchesVars d Q.headVars := fun j₁ j₂ heq => by
      rw [hdj j₁, hdj j₂, hhead_var_val ν j₁, hhead_var_val ν j₂, heq]
    have hagree : ∀ x ∈ Q.bodyFormula.freeVars,
        valuationOfTuple Q.headVars d x = T.qhExtVal ν x := by
      intro x hx
      have hx_head : x ∈ Finset.univ.image Q.headVars := by
        change x ∈ Q.toFOQuery.body.freeVars at hx
        rw [← Q.toFOQuery.headVars_eq_freeVars] at hx; exact hx
      rcases Finset.mem_image.mp hx_head with ⟨j, _, rfl⟩
      rw [valuationOfTuple_apply htm j, hdj j, hhead_var_val ν j]
    have hev_eq := FOFormula.eval_congr db hagree
    have h10 : (1 : K) ≠ 0 := fun h =>
      hnz ⟨0, by omega⟩ (by rw [← mul_one (M ⟨0, by omega⟩ _ _), h, mul_zero])
    have : Nontrivial K := ⟨⟨1, 0, h10⟩⟩
    have hw_nz : w ≠ 0 := by
      rw [hw, ← hfoldl_eq, hfold_prod, one_mul]
      exact List.prod_ne_zero (fun h0 => by
        rcases List.mem_map.mp h0 with ⟨i, _, hi⟩; exact hnz i hi)
    exact ⟨by rw [ite_eq_left htm, hev_eq, hw], hw_nz⟩
  · rintro ⟨hev, hw_nz⟩
    by_cases htm : TupleMatchesVars d Q.headVars
    · rw [ite_eq_left htm] at hev
      let ν : Fin T.freeVarNodes.length → ℕ+ := fun idx =>
        valuationOfTuple Q.headVars d T.vars[T.freeVarNodes[idx]]
      have hagree : ∀ x ∈ Q.bodyFormula.freeVars,
          T.qhExtVal ν x = valuationOfTuple Q.headVars d x := by
        intro x hx
        have hx_free : x ∈ Q.freeVars := by
          change x ∈ Q.toFOQuery.body.freeVars at hx
          rw [← Q.toFOQuery.headVars_eq_freeVars] at hx; exact hx
        have hx_body : x ∈ Q.bodyVars := by
          have h := Q.headVars_eq_free
          have hsub : Q.freeVars ⊆ Q.bodyVars := by
            change Finset.univ.image Q.headVars ⊆ _; rw [h]; exact Finset.sdiff_subset
          exact hsub hx_free
        rcases List.getElem_of_mem ((T.mem_vars x).mpr hx_body) with ⟨k, hk, hvk⟩
        have hvk' : T.vars[(⟨k, hk⟩ : Fin T.vars.length)] = x := hvk
        have hk_free : (⟨k, hk⟩ : Fin T.vars.length) ∈ T.freeVarNodes := by
          rw [T.mem_freeVarNodes_iff]; simp only [isFreeNode_some,
            decide_eq_true_eq, hvk']
          exact hx_free
        rcases List.getElem_of_mem hk_free with ⟨r, hr, hget⟩
        let r' : Fin T.freeVarNodes.length := ⟨r, hr⟩
        have hvar : T.vars[T.freeVarNodes[r']] = x :=
          (congrArg (fun u : Fin T.vars.length => T.vars[u]) hget).trans hvk'
        rw [← hvar, T.qhExtVal_at ν r']
      have hev_ν : Q.bodyFormula.eval db (T.qhExtVal ν) = w :=
        (FOFormula.eval_congr db hagree).trans hev
      refine ⟨ν, fun j => ?_, fun i h0 => ?_, (hfoldl_eq ν).trans hev_ν |>.symm⟩
      · dsimp only
        rw [hhead_var_val ν j, hagree (Q.headVars j) (by
          change Q.headVars j ∈ Q.toFOQuery.body.freeVars
          rw [← Q.toFOQuery.headVars_eq_freeVars]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩), valuationOfTuple_apply htm j]
      · have hfold0 : (List.finRange m).foldl
            (fun acc j => acc * M j (fun r => ν ((P.level j).keyVars r))
              (fun q => ν ((P.level j).valVars q))) 1 = 0 := by
          rw [hfold_prod, one_mul,
            List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, h0⟩)]
        rw [hfoldl_eq ν, hev_ν] at hfold0; exact hw_nz hfold0
    · rw [ite_eq_right htm] at hev; exact absurd hev.symm hw_nz

end QHVTree

section HeadlineUpper

open QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc}

/-- **Proposition (`sections-evaluation.tex`)**: Every inequality-free q-hierarchical CQ over any
sum-maintainable zero-divisor-free commutative semiring `K` is `CQMaintainable` (`O(‖db‖)`
preprocessing, `O(1)` updates, `O(1)` enumeration delay). -/
public theorem prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable
    {K : Type*} [CommSemiring K] [NoZeroDivisors K] {ops : URAMOps K}
    (S : SumMaintainable ops) (L : VocLayout Voc)
    {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) :
    CQMaintainable ops L maxRelAr hmax Q := by
  classical
  let T := QHVTree.build Q
  let B0 := 10 + L.rels.length + 1
  let P := T.qhCursorPlan hqh B0 S.bankWidth
  let A_alg : URAMDynAlg ops (arity Q.head) maxRelAr :=
    { preproc := T.qhPreprocProg hno hqh L maxRelAr S
      update := T.qhUpdateProg hno hqh L maxRelAr S
      enumInit := P.initProg
      enumNext := P.nextProg
      preproc_valid := T.qhPreprocProg_valid hno hqh L maxRelAr S
      update_valid := T.qhUpdateProg_valid hno hqh L maxRelAr S
      enumInit_valid := P.initProg_valid ops
      enumNext_valid := P.nextProg_valid ops
      updKindReg := 0
      updRelReg := 1
      updArgRegs := fun j => 2 + j.val
      updKReg := 0
      doneReg := P.doneReg
      outRegs := P.outReg
      outKReg := P.outKReg }
  let C_p := (5 * maxRelAr + T.qhUpdateBound S + 15) + 10 * L.rels.length + 1
  let C_u := T.qhUpdateBound S
  let m := 1 + T.freeVarNodes.length
  let C_d := arity Q.head + m + 5 + (m + 1) * ((m + 3) * P.levelStepBound)
  let Inv : Database K Voc → URAMState K → Prop :=
    fun db σ => T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db) σ
  refine ⟨A_alg, C_p, C_u, C_d, Inv, ?_, ?_, ?_, ?_⟩
  · intro db σ_in _ henc
    exact T.qhPreprocProg_exec hno hqh L hmax S db henc
  · intro db σ u _ _ hinv
    let σ_u := loadDbUpdate L hmax A_alg.updKindReg A_alg.updRelReg
      A_alg.updArgRegs A_alg.updKReg u σ
    have hinv_u : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db) σ_u :=
      T.vtreeMemInv_frame hno hqh S B0 _ (by cases u <;> rfl) (by cases u <;> rfl) hinv
    have hupd_u : match u with
        | .insert r₀ _ t₀ k =>
          σ_u.nReg 0 = 1 ∧ σ_u.nReg 1 = L.rels.idxOf r₀ ∧
          (∀ j : Fin (arity r₀), σ_u.nReg (2 + j.val) = (t₀ j).val) ∧ σ_u.kReg 0 = k
        | .delete r₀ _ t₀ =>
          σ_u.nReg 0 = 0 ∧ σ_u.nReg 1 = L.rels.idxOf r₀ ∧
          (∀ j : Fin (arity r₀), σ_u.nReg (2 + j.val) = (t₀ j).val) := by
      cases u with
      | insert r₀ hr₀ t₀ k =>
        refine ⟨by simp [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq],
            fun j => ?_,
          by simp [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq]⟩
        simp only [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne (by omega : 2 + j.val ≠ 1),
          Function.update_of_ne (by omega : 2 + j.val ≠ 0)]
        have hex : ∃ j' : Fin (arity r₀), 2 + j'.val = 2 + j.val := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        rw [show Classical.choose hex = j from
          Fin.ext (by have := Classical.choose_spec hex; omega)]
      | delete r₀ hr₀ t₀ =>
        refine ⟨by simp [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq],
            fun j => ?_⟩
        simp only [σ_u, loadDbUpdate_eq, A_alg, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne (by omega : 2 + j.val ≠ 1),
          Function.update_of_ne (by omega : 2 + j.val ≠ 0)]
        have hex : ∃ j' : Fin (arity r₀), 2 + j'.val = 2 + j.val := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        rw [show Classical.choose hex = j from
          Fin.ext (by have := Classical.choose_spec hex; omega)]
    cases u with
    | insert r₀ hr₀ t₀ k =>
      rcases T.qhUpdateProg_exec hno hqh L hmax S db (.insert r₀ hr₀ t₀ k) hinv_u hupd_u with
        ⟨σ', t_u, hex_u, ht_u, hinv', _, _⟩
      exact ⟨σ', t_u, hex_u, by dsimp [C_u]; omega, hinv'⟩
    | delete r₀ hr₀ t₀ =>
      rcases T.qhUpdateProg_exec hno hqh L hmax S db (.delete r₀ hr₀ t₀) hinv_u hupd_u with
        ⟨σ', t_u, hex_u, ht_u, hinv', _, _⟩
      exact ⟨σ', t_u, hex_u, by dsimp [C_u]; omega, hinv'⟩
  · intro db σ _ hinv
    exact T.qhCursorPlan_enum_spec S B0 hno hqh db σ hinv
  · intro db σ σ' t _ hinv hex
    rcases cursorPlan_writes_empty P with ⟨hiN, hiK, hnN, hnK⟩
    have hmem : σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem := by
      rcases hex with hex_i | hex_n
      · exact ⟨funext fun b => hex_i.nMem_preserved (by rw [hiN]; simp),
          funext fun b => hex_i.kMem_preserved (by rw [hiK]; simp)⟩
      · exact ⟨funext fun b => hex_n.nMem_preserved (by rw [hnN]; simp),
          funext fun b => hex_n.kMem_preserved (by rw [hnK]; simp)⟩
    exact T.vtreeMemInv_frame hno hqh S B0 _ hmem.1 hmem.2 hinv

/-- **Theorem (`sections-evaluation.tex`, upper bound)**: Every inequality-free q-hierarchical
Boolean conjunctive query is `CQMaintainable` over `BoolSemiring` under `URAMOps.standard`. -/
public theorem theo_cqNotIneq_q_hierarchical_cde_upper
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) :
    CQMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q :=
  prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable
    sumMaintainable_boolSemiring L hmax hno hqh

end HeadlineUpper

end

end Papers.arxiv_2310_04118
