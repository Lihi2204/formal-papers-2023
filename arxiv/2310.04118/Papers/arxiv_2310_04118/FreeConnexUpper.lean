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

public import Papers.arxiv_2310_04118.FreeConnexCombine

import Mathlib.Tactic.Linarith

/-!
# Free-Connex CQ and `fc-MATLANG` `CDoLin` Upper Bounds (Section 6.1 & Appendix B)

This module completes the `CDoLin` enumeration upper bounds of Section 6.1 and Appendix B of
`arXiv:2310.04118`:

1. **Splitting Transfer (`prop_relational_enum_implies_withIneq_enum`,
   `prop_relational_enum_implies_withIneq_enum_bool`)**:
   `prop:relational-enum-implies-withIneq-enum` for self-join-free CQs.
2. **Unconditional Free-Connex CQ Upper Bound (`theo_free_connex_upper_bound`,
   `theo_free_connex_upper_bound_bool`)**: every free-connex CQ (with arbitrary inequalities and
   self-joins) is in `CDoLin` over any commutative semiring `K` with `[NoZeroDivisors K]` and
   `ops.allowNatCast = true` (and over `BoolSemiring` under any `URAMOps BoolSemiring`).
3. **`fc-MATLANG` Upper Bound (`theo_free_connex_matlang_upper_bound`,
   `theo_free_connex_upper_bound_body`)**: every `fc-MATLANG` query is in `CDoLin` via
   `cor_fcLang_equiv_free_connex_cq` and the zero-overhead binary schema encoding.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Splitting Transfer (`prop:relational-enum-implies-withIneq-enum`) -/

section SplitTransfer

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

/-- Build the `URAM` program implementing `Q.atomicReduce` on self-join-free `Q`, writing the
reduced database into banks `≥ shiftB := 10 + L.rels.length + 1`. -/
@[expose] public def atomicReduceProg (L : VocLayout Voc) (Q : CQ arity C Voc) : URAMStmt :=
  let shiftB := 10 + L.rels.length + 1
  .seq (copyConstsProg L.consts.length (1 + shiftB))
    (URAMStmt.seqList ((List.finRange L.rels.length).map fun ri =>
      let r := L.rels[ri]
      let ar := arity r
      let matching : List (Fin ar → Var) := Q.atoms.filterMap fun a =>
        match a with
        | CQAtom.rel s args =>
          if h : s = r then some (finCast (congrArg arity h.symm) args) else none
        | CQAtom.le _ _ => none
      let eqPairs : List (Fin ar × Fin ar) :=
        match matching with
        | [] => []
        | args :: _ =>
          ((List.finRange ar).flatMap fun j₁ =>
            (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
              decide (args p.1 = args p.2)
      let ineqChecks : List (Fin ar × ℕ) :=
        match matching with
        | [] => []
        | args :: _ =>
          (List.finRange ar).flatMap fun j =>
            Q.atoms.filterMap fun a =>
              match a with
              | CQAtom.le x c => if x = args j then some (j, L.consts.idxOf c) else none
              | CQAtom.rel _ _ => none
      filterRelProg (10 + ri.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB) ri.val ri.val ar
        false eqPairs ineqChecks))

private theorem prop_relational_enum_implies_withIneq_enum_aux [NoZeroDivisors K]
    (ops : URAMOps K) (L : VocLayout Voc) (Q Qrel Qineq : CQ arity C Voc)
    (hsjf : Q.IsSelfJoinFree) (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_cdolin : CQEvalInCDOLIN ops L Qrel)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false →
      ∀ db : Database K Voc, Qineq.ineqWeight (Q.atomicReduce db) = 1) :
    CQEvalInCDOLIN ops L Q := by
  classical
  have huniq : ∀ r (args₁ args₂ : Fin (arity r) → Var),
      CQAtom.rel r args₁ ∈ Q.atoms → CQAtom.rel r args₂ ∈ Q.atoms → args₁ = args₂ := by
    intro r args₁ args₂ h1 h2
    have haux : ∀ (as : List (CQAtom arity C)),
        (as.filterMap fun a => match a with | .rel s _ => some s | .le _ _ => none).Nodup →
        CQAtom.rel r args₁ ∈ as → CQAtom.rel r args₂ ∈ as → args₁ = args₂ := by
      intro as; induction as with
      | nil => intro _ h; cases h
      | cons a rest ih =>
        intro hnd h1' h2'
        cases a with
        | le _ _ =>
          simp only [List.filterMap_cons] at hnd
          rcases List.mem_cons.mp h1' with h | h1''; · cases h
          rcases List.mem_cons.mp h2' with h | h2''; · cases h
          exact ih hnd h1'' h2''
        | rel s sargs =>
          simp only [List.filterMap_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp h1' with h1eq | h1'' <;>
          rcases List.mem_cons.mp h2' with h2eq | h2''
          · cases h1eq; cases h2eq; rfl
          · cases h1eq; exfalso; exact hnd.1 (List.mem_filterMap.mpr ⟨.rel r args₂, h2'', rfl⟩)
          · cases h2eq; exfalso; exact hnd.1 (List.mem_filterMap.mpr ⟨.rel r args₁, h1'', rfl⟩)
          · exact ih hnd.2 h1'' h2''
    exact haux Q.atoms hsjf h1 h2
  let shiftB := 10 + L.rels.length + 1
  have hred_valid : (atomicReduceProg L Q).Valid ops :=
    ⟨copyConstsProg_valid ops _ _, URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩
      exact filterRelProg_valid ops _ _ _ _ _ _ _ _ _ _⟩
  let maxAr : ℕ := L.rels.foldl (fun acc r => max acc (arity r)) 0
  have har_le : ∀ ri : Fin L.rels.length, arity L.rels[ri] ≤ maxAr := by
    have hge : ∀ (m : List R) (b : ℕ), b ≤ m.foldl (fun acc s => max acc (arity s)) b := by
      intro m; induction m with
      | nil => exact fun _ => le_rfl
      | cons _ _ ih => exact fun b => le_trans (le_max_left b _) (ih _)
    have hmem : ∀ (l : List R) (a : ℕ) (r : R), r ∈ l →
        arity r ≤ l.foldl (fun acc s => max acc (arity s)) a := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro a r hr; rcases List.mem_cons.mp hr with rfl | hxs
        · exact le_trans (le_max_right a _) (hge xs _)
        · exact ih _ r hxs
    exact fun ri => hmem L.rels 0 L.rels[ri] (List.getElem_mem ri.isLt)
  let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
  let C_red := 3 * L.consts.length + L.rels.length * (C_step + 12) + 5
  have hcomb := prodBox_combine_spec ops L L rfl Q Qrel Qineq hrel hineq hrel_cdolin
    Q.atomicReduce (fun _ _ _ _ => rfl) (atomicReduce_isAtomConsistent Q)
    (M_sz := 1) (C_red := C_red)
    (fun db => by have := atomicReduce_size_le Q db; omega)
    (atomicReduceProg L Q) hred_valid
    (fun db σ hconsts hrels hhi hrg hkrg => by
      rcases copyConstsProg_exec ops L.consts.length (1 + shiftB) (by omega) σ with
        ⟨σ₁, t_c, hex_c, ht_c, hkm₁, hkr₁, hrg₁, hne₁, hci₁, _⟩
      let filterOf : Fin L.rels.length → URAMStmt := fun ri =>
        let r := L.rels[ri]
        let ar := arity r
        let matching : List (Fin ar → Var) := Q.atoms.filterMap fun a =>
          match a with
          | CQAtom.rel s args =>
            if h : s = r then some (finCast (congrArg arity h.symm) args) else none
          | CQAtom.le _ _ => none
        let eqPairs : List (Fin ar × Fin ar) :=
          match matching with
          | [] => []
          | args :: _ =>
            ((List.finRange ar).flatMap fun j₁ =>
              (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
                decide (args p.1 = args p.2)
        let ineqChecks : List (Fin ar × ℕ) :=
          match matching with
          | [] => []
          | args :: _ =>
            (List.finRange ar).flatMap fun j =>
              Q.atoms.filterMap fun a =>
                match a with
                | CQAtom.le x c => if x = args j then some (j, L.consts.idxOf c) else none
                | CQAtom.rel _ _ => none
        filterRelProg (10 + ri.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB) ri.val ri.val ar
          false eqPairs ineqChecks
      have hloop : ∀ (ris : List (Fin L.rels.length)), ris.Nodup → ∀ τ : URAMState K,
          (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
          (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
          (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
          (∀ r > 6, τ.nReg r = 0) → (∀ r > 1, τ.kReg r = 0) →
          ∃ τ' t, URAMExec ops (URAMStmt.seqList (ris.map filterOf)) τ τ' t ∧
            t ≤ ris.length * (C_step * db.size + 12) ∧
            (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ 10 + L.rels.length, ∀ a,
              τ'.nMem (b + shiftB) a = 0 ∧ τ'.kMem (b + shiftB) a = 0) ∧
            (∀ ci : Fin L.consts.length, τ'.nMem (1 + shiftB) ci.val =
              (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
            (∀ r > 6, τ'.nReg r = 0) ∧ (∀ r > 1, τ'.kReg r = 0) ∧
            (∀ ri, ri ∉ ris →
              τ'.nMem (2 + shiftB) ri.val = τ.nMem (2 + shiftB) ri.val ∧
              τ'.nMem ((10 + ri.val) + shiftB) = τ.nMem ((10 + ri.val) + shiftB) ∧
              τ'.kMem ((10 + ri.val) + shiftB) = τ.kMem ((10 + ri.val) + shiftB)) ∧
            (∀ ri ∈ ris, let r := L.rels[ri]
              let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
              ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
                (∀ d, d ∈ ts ↔ (Q.atomicReduce db).relVal r hr d ≠ 0) ∧
                τ'.nMem (2 + shiftB) ri.val = ts.length ∧
                ∀ t : Fin ts.length, τ'.kMem ((10 + ri.val) + shiftB) t.val =
                    (Q.atomicReduce db).relVal r hr ts[t] ∧
                  ∀ j : Fin (arity r), τ'.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) =
                      (ts[t] j).val) := by
        intro ris
        induction ris with
        | nil =>
          intro _ τ hlt hhi_τ hc_τ hrg_τ hkr_τ
          exact ⟨τ, 0, .skip τ, by simp, hlt, hhi_τ, hc_τ, hrg_τ, hkr_τ,
            fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩
        | cons ri rest ih =>
          intro hnd τ hlt hhi_τ hc_τ hrg_τ hkr_τ
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
          let r := L.rels[ri]
          let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
          let ar := arity r
          let matching : List (Fin ar → Var) := Q.atoms.filterMap fun a =>
            match a with
            | .rel s args =>
              if h : s = r then some (finCast (congrArg arity h.symm) args) else none
            | .le _ _ => none
          let eqPairs : List (Fin ar × Fin ar) :=
            match matching with
            | [] => []
            | args :: _ =>
              ((List.finRange ar).flatMap fun j₁ =>
                (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
                  decide (args p.1 = args p.2)
          let ineqChecks : List (Fin ar × ℕ) :=
            match matching with
            | [] => []
            | args :: _ =>
              (List.finRange ar).flatMap fun j =>
                Q.atoms.filterMap fun a =>
                  match a with
                  | .le x c => if x = args j then some (j, L.consts.idxOf c) else none
                  | .rel _ _ => none
          rcases hrels ri with ⟨ts, hts_nd, hts_mem, hts_len, hts_tups⟩
          have hcnt_τ : τ.nMem 2 ri.val = ts.length := by
            rw [(hlt 2 (by omega)).1]; exact hts_len
          have htups_τ : ∀ t : Fin ts.length, τ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
              ∀ j : Fin ar, τ.nMem (10 + ri.val) (t.val * ar + j.val) = (ts[t] j).val := fun t => by
            rw [(hlt (10 + ri.val) (by omega)).1, (hlt (10 + ri.val) (by omega)).2]
            exact hts_tups t
          rcases filterRelProg_exec ops (10 + ri.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB)
              ri.val ri.val ar (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              false eqPairs ineqChecks hcnt_τ htups_τ with
            ⟨τ₁, t₁, hex₁, ht₁, hrg₁', hkr₁', hne_n₁, hne_k₁, hcd_o₁, hcd_ri₁, hdst₁⟩
          let pred : (Fin ar → ℕ+) → Bool := fun d =>
            (!decide (∀ p ∈ eqPairs, d p.1 = d p.2)) ||
              decide (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2)
          have h1_const : ∀ c (hc : c ∈ Voc.consts),
              τ.nMem 1 (L.consts.idxOf c) = (db.constVal c hc).val := fun c hc => by
            rw [(hlt 1 (by omega)).1]
            have hlt_c : L.consts.idxOf c < L.consts.length :=
              List.idxOf_lt_length_of_mem ((L.consts_mem c).mpr hc)
            have hget_c : L.consts[L.consts.idxOf c]'hlt_c = c := List.getElem_idxOf hlt_c
            have := hconsts ⟨L.consts.idxOf c, hlt_c⟩
            simpa [hget_c] using this
          have hpred_iff : ∀ d : Fin (arity r) → ℕ+, pred d = true ↔
                ∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
                  TupleMatchesVars d args →
                  ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args i) c ∈ Q.atoms → d i ≤ db.constVal c hc := by
            intro d
            cases hm : matching with
            | nil =>
              have hno : ∀ args, CQAtom.rel r args ∉ Q.atoms := fun args ha => by
                have hmem_m : args ∈ matching := List.mem_filterMap.mpr
                  ⟨.rel r args, ha, by simp only [↓reduceDIte, Option.some.injEq]; rfl⟩
                rw [hm] at hmem_m; cases hmem_m
              simp [pred, eqPairs, ineqChecks, hm, hno]
            | cons args rest_m =>
              have hargs_mem : CQAtom.rel r args ∈ Q.atoms := by
                have hmem_m : args ∈ matching := by rw [hm]; exact List.mem_cons_self
                rcases List.mem_filterMap.mp hmem_m with ⟨a, ha, hsome⟩
                cases a with
                | le _ _ => simp at hsome
                | rel s sargs =>
                  by_cases hsr : s = r
                  · subst hsr; simp only [↓reduceDIte, Option.some.injEq] at hsome
                    have harg_eq : sargs = args := hsome
                    subst harg_eq; exact ha
                  · simp [hsr] at hsome
              have heq_iff : (∀ p ∈ eqPairs, d p.1 = d p.2) ↔ TupleMatchesVars d args := by
                simp only [eqPairs, hm, List.mem_filter, List.mem_flatMap, List.mem_map,
                  List.mem_finRange, true_and, decide_eq_true_eq]
                constructor
                · intro h i₁ i₂ hi; exact h (i₁, i₂) ⟨⟨i₁, i₂, rfl⟩, hi⟩
                · rintro h ⟨i₁, i₂⟩ ⟨_, hi⟩; exact h i₁ i₂ hi
              have hineq_iff : (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2) ↔
                  ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args i) c ∈ Q.atoms → d i ≤ db.constVal c hc := by
                simp only [ineqChecks, hm, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_filterMap]
                constructor
                · intro h i c hc hle
                  have h1 := h (i, L.consts.idxOf c) ⟨i, .le (args i) c, hle, by simp⟩
                  rw [h1_const c hc] at h1; exact h1
                · rintro h ⟨i, ci⟩ ⟨i', a, ha, hsome⟩
                  cases a with
                  | rel _ _ => simp at hsome
                  | le x c =>
                    by_cases hx : x = args i'
                    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl⟩
                      have hc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
                      rw [h1_const c hc]; exact h i' c hc (hx ▸ ha)
                    · simp [hx] at hsome
              simp only [pred, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                decide_eq_true_eq, heq_iff, hineq_iff]
              constructor
              · intro h args' hmem' htm
                have := huniq r args args' hargs_mem hmem'; subst this
                exact h.resolve_left (not_not.mpr htm)
              · intro h
                by_cases htm : TupleMatchesVars d args
                · exact Or.inr (h args hargs_mem htm)
                · exact Or.inl htm
          have hts_len_le : ts.length ≤ db.size := by
            have hcard : ts.length = (db.relVal r hr).support.card := by
              rw [← List.toFinset_card_of_nodup hts_nd]; congr 1; ext d
              simp only [List.mem_toFinset, Finsupp.mem_support_iff]
              exact hts_mem d
            rw [hcard]
            exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
              (le_trans (Finset.single_le_sum (f := fun s : {s // s ∈ Voc.rels} =>
                (arity s.1 + 1) * (db.relVal s.1 s.2).support.card)
                (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)) (Nat.le_add_right _ _))
          have hstep_le : 12 * eqPairs.length + 9 * ineqChecks.length + 10 * ar + 20 ≤ C_step := by
            have har_m : ar ≤ maxAr := har_le ri
            have heq_len : eqPairs.length ≤ maxAr * maxAr := by
              cases hm : matching with
              | nil => simp [eqPairs, hm]
              | cons args _ =>
                simp only [eqPairs, hm]
                have h1 := List.length_filter_le
                  (fun p : Fin ar × Fin ar => decide (args p.1 = args p.2))
                  ((List.finRange ar).flatMap fun j₁ =>
                    (List.finRange ar).map fun j₂ => (j₁, j₂))
                have h2 : ((List.finRange ar).flatMap fun j₁ =>
                    (List.finRange ar).map fun j₂ => (j₁, j₂)).length = ar * ar := by
                  simp [List.length_flatMap]
                rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul har_m har_m)
            have hineq_len : ineqChecks.length ≤ maxAr * Q.atoms.length := by
              cases hm : matching with
              | nil => simp [ineqChecks, hm]
              | cons args _ =>
                simp only [ineqChecks, hm, List.length_flatMap]
                calc ((List.finRange ar).map _).sum
                    ≤ ((List.finRange ar).map fun _ => Q.atoms.length).sum :=
                      List.sum_le_sum fun _ _ => List.length_filterMap_le _ _
                  _ = ar * Q.atoms.length := by simp
                  _ ≤ maxAr * Q.atoms.length := Nat.mul_le_mul_right _ har_m
            dsimp only [C_step]; omega
          have ht₁_le : t₁ ≤ C_step * db.size + 12 := by
            have := Nat.mul_le_mul hstep_le hts_len_le; omega
          have hri_spec : ∃ ts' : List (Fin ar → ℕ+), ts'.Nodup ∧
              (∀ d, d ∈ ts' ↔ (Q.atomicReduce db).relVal r hr d ≠ 0) ∧
              τ₁.nMem (2 + shiftB) ri.val = ts'.length ∧
              ∀ t : Fin ts'.length,
                τ₁.kMem ((10 + ri.val) + shiftB) t.val = (Q.atomicReduce db).relVal r hr ts'[t] ∧
                ∀ j : Fin ar,
                  τ₁.nMem ((10 + ri.val) + shiftB) (t.val * ar + j.val) = (ts'[t] j).val := by
            refine ⟨ts.filter pred, hts_nd.filter pred, fun d => ?_, hcd_ri₁,
              fun t => ⟨?_, (hdst₁ t).2⟩⟩
            · simp only [List.mem_filter, hts_mem, hpred_iff, CQ.atomicReduce_eq]
              split_ifs with hc
              · exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
              · exact ⟨fun h => absurd h.2 hc, fun h => absurd rfl h⟩
            · rw [(hdst₁ t).1]
              have hmem_f := List.mem_filter.mp (List.getElem_mem t.isLt)
              have hcond : ∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
                  TupleMatchesVars (ts.filter pred)[t] args →
                  ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args i) c ∈ Q.atoms →
                    (ts.filter pred)[t] i ≤ db.constVal c hc := (hpred_iff _).mp hmem_f.2
              rw [CQ.atomicReduce_eq, ite_eq_left hcond]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rfl
          have hlt₁ : ∀ b < shiftB, τ₁.nMem b = σ.nMem b ∧ τ₁.kMem b = σ.kMem b := fun b hb =>
            ⟨(hne_n₁ b (by omega) (by omega)).trans (hlt b hb).1,
             (hne_k₁ b (by omega)).trans (hlt b hb).2⟩
          have hhi₁' : ∀ b ≥ 10 + L.rels.length, ∀ a,
              τ₁.nMem (b + shiftB) a = 0 ∧ τ₁.kMem (b + shiftB) a = 0 := fun b hb a =>
            ⟨by rw [hne_n₁ (b + shiftB) (by omega) (by omega)]; exact (hhi_τ b hb a).1,
             by rw [hne_k₁ (b + shiftB) (by omega)]; exact (hhi_τ b hb a).2⟩
          have hc₁' : ∀ ci : Fin L.consts.length, τ₁.nMem (1 + shiftB) ci.val =
              (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val :=
            fun ci => by rw [hne_n₁ (1 + shiftB) (by omega) (by omega)]; exact hc_τ ci
          have hrg₁'' : ∀ r > 6, τ₁.nReg r = 0 := fun r hr => (hrg₁' r hr).trans (hrg_τ r hr)
          have hkr₁'' : ∀ r > 1, τ₁.kReg r = 0 := fun r hr =>
            (hkr₁' r (by omega)).trans (hkr_τ r hr)
          have hother₁ : ∀ ri' : Fin L.rels.length, ri' ≠ ri →
              τ₁.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
              τ₁.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
              τ₁.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB) := by
            intro ri' hne
            have hv : ri'.val ≠ ri.val := fun h => hne (Fin.ext h)
            exact ⟨hcd_o₁ ri'.val hv, hne_n₁ _ (by omega) (by omega), hne_k₁ _ (by omega)⟩
          cases rest with
          | nil =>
            refine ⟨τ₁, t₁, hex₁, by
              simp only [List.length_cons, List.length_nil, zero_add, one_mul]; exact ht₁_le,
              hlt₁, hhi₁', hc₁', hrg₁'', hkr₁'',
              fun ri' hnm => hother₁ ri' (fun h => hnm (h ▸ List.mem_singleton_self _)),
              fun ri' hmem => by
                simp only [List.mem_singleton] at hmem; subst hmem; exact hri_spec⟩
          | cons ri₂ rs =>
            rcases ih hnd' τ₁ hlt₁ hhi₁' hc₁' hrg₁'' hkr₁'' with
              ⟨τ', t₂, hex₂, ht₂, hlt', hhi', hc', hrg', hkr', hoth', hspec'⟩
            refine ⟨τ', t₁ + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; nlinarith,
              hlt', hhi', hc', hrg', hkr', ?_, ?_⟩
            · change URAMExec ops (.seq (filterOf ri) (URAMStmt.seqList _)) τ τ' _
              exact .seq hex₁ hex₂
            · intro ri' hnm
              have hne1 : ri' ≠ ri := fun h => hnm (h ▸ List.mem_cons_self)
              have hnm' : ri' ∉ ri₂ :: rs := fun h => hnm (List.mem_cons_of_mem _ h)
              rcases hoth' ri' hnm' with ⟨ha, hb, hc⟩
              rcases hother₁ ri' hne1 with ⟨ha1, hb1, hc1⟩
              exact ⟨ha.trans ha1, hb.trans hb1, hc.trans hc1⟩
            · intro ri' hmem
              rcases List.mem_cons.mp hmem with rfl | hrest
              · rcases hoth' ri' hnot with ⟨ha, hb, hc⟩
                rcases hri_spec with ⟨ts', hnd_s, hmem_s, hlen_s, htups_s⟩
                exact ⟨ts', hnd_s, hmem_s, ha.trans hlen_s,
                  fun t => ⟨by rw [hc]; exact (htups_s t).1,
                    fun j => by rw [hb]; exact (htups_s t).2 j⟩⟩
              · exact hspec' ri' hrest
      have hlt₁ : ∀ b < shiftB, σ₁.nMem b = σ.nMem b ∧ σ₁.kMem b = σ.kMem b := fun b hb =>
        ⟨hne₁ b (by omega), by rw [hkm₁]⟩
      have hhi₁ : ∀ b ≥ 10 + L.rels.length, ∀ a,
          σ₁.nMem (b + shiftB) a = 0 ∧ σ₁.kMem (b + shiftB) a = 0 := fun b hb a =>
        ⟨by rw [hne₁ (b + shiftB) (by omega)]; exact (hhi (b + shiftB) (by omega) a).1,
         by rw [hkm₁]; exact (hhi (b + shiftB) (by omega) a).2⟩
      have hc₁ : ∀ ci : Fin L.consts.length, σ₁.nMem (1 + shiftB) ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val := fun ci =>
        (hci₁ ci.val ci.isLt).trans (hconsts ci)
      rcases hloop (List.finRange L.rels.length) (List.nodup_finRange _) σ₁ hlt₁ hhi₁ hc₁
          (fun r hr => (hrg₁ r hr).trans (hrg r hr))
          (fun r hr => by rw [hkr₁]; exact hkrg r hr) with
        ⟨σ', t_l, hex_l, ht_l, hlt', hhi', hc', hrg', hkr', _, hspec'⟩
      rw [List.length_finRange] at ht_l
      refine ⟨σ', t_c + t_l, .seq hex_c hex_l, by dsimp only [C_red]; nlinarith, hlt', hrg', hkr',
        hhi', hc', fun ri => hspec' ri (List.mem_finRange ri)⟩)
    useNatCast hnc hbool
  rcases hcomb with ⟨A, C_p, C_d, hA⟩
  refine ⟨A, C_p, C_d, fun db σ_in henc => ?_⟩
  rcases hA db σ_in henc with ⟨σ₀, t_p, outs, hex, ht, htr, hnd, hmem⟩
  exact ⟨σ₀, t_p, outs, hex, ht, htr, hnd, fun p =>
    (hmem p).trans (by rw [claim_equal_after_reduction Q hsjf db])⟩

/-- **Proposition (`prop:relational-enum-implies-withIneq-enum`, Appendix B)**: For any
self-join-free CQ `Q` with split `(Qrel, Qineq)` over any `[NoZeroDivisors K]` with
`ops.allowNatCast = true`, if `Qrel ∈ CDoLin` then `Q ∈ CDoLin`. -/
public theorem prop_relational_enum_implies_withIneq_enum [NoZeroDivisors K]
    (ops : URAMOps K) (hnc : ops.allowNatCast = true) (L : VocLayout Voc)
    (Q Qrel Qineq : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_cdolin : CQEvalInCDOLIN ops L Qrel) :
    CQEvalInCDOLIN ops L Q :=
  prop_relational_enum_implies_withIneq_enum_aux ops L Q Qrel Qineq hsjf hrel hineq hrel_cdolin
    true (fun _ => hnc) (fun h => nomatch h)

/-- **Proposition (`prop:relational-enum-implies-withIneq-enum`, `BoolSemiring` variant)**: Over
`BoolSemiring`, `Qrel ∈ CDoLin → Q ∈ CDoLin` holds under ANY `URAMOps BoolSemiring` (without
requiring `allowNatCast = true`). -/
public theorem prop_relational_enum_implies_withIneq_enum_bool
    (ops : URAMOps BoolSemiring) (L : VocLayout Voc)
    (Q Qrel Qineq : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_cdolin : CQEvalInCDOLIN ops L Qrel) :
    CQEvalInCDOLIN ops L Q :=
  prop_relational_enum_implies_withIneq_enum_aux ops L Q Qrel Qineq hsjf hrel hineq hrel_cdolin
    false (fun h => nomatch h) (fun _ db => Qineq.ineqWeight_bool (Q.atomicReduce db))

end SplitTransfer

/-! ## 2. Unconditional Free-Connex CQ `CDoLin` Upper Bound (All CQs, Including Self-Joins) -/

section UnconditionalCQ

/-- Extended relation symbol type adding fresh head symbols `relHead` and `ineqHead` for the
canonical split `(Qrel, Qineq)` of any CQ `Q` with `¬ Q.HasOnlyIneq`. -/
public inductive SplitHeadSym (R : Type*) where
  | orig (r : R)
  | relHead
  | ineqHead
deriving DecidableEq

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

/-- Arity function on `SplitHeadSym R` given the lengths of covered and uncovered free-var lists. -/
@[expose] public def splitHeadArity (arity : R → ℕ) (nRel nIneq : ℕ) : SplitHeadSym R → ℕ
  | .orig r => arity r
  | .relHead => nRel
  | .ineqHead => nIneq

/-- Vocabulary on `SplitHeadSym R` with the exact same relations (wrapped in `.orig`) and
constants as `Voc`. -/
@[expose] public def Vocab.liftSplitHead (Voc : Vocab arity C) (nRel nIneq : ℕ) :
    Vocab (splitHeadArity arity nRel nIneq) C where
  rels := Voc.rels.image .orig
  consts := Voc.consts
  one_mem := Voc.one_mem

/-- Lift a `CQAtom` along `SplitHeadSym.orig`. -/
@[expose] public def CQAtom.liftSplitHead (nRel nIneq : ℕ) :
    CQAtom arity C → CQAtom (splitHeadArity arity nRel nIneq) C
  | .rel r args => .rel (.orig r) args
  | .le x c => .le x c

omit [DecidableEq R] in
public theorem splitHeadArity_orig (arity : R → ℕ) (nRel nIneq : ℕ) (r : R) :
    splitHeadArity arity nRel nIneq (.orig r) = arity r := rfl
omit [DecidableEq R] in
public theorem splitHeadArity_relHead (arity : R → ℕ) (nRel nIneq : ℕ) :
    splitHeadArity arity nRel nIneq .relHead = nRel := rfl
omit [DecidableEq R] in
public theorem splitHeadArity_ineqHead (arity : R → ℕ) (nRel nIneq : ℕ) :
    splitHeadArity arity nRel nIneq .ineqHead = nIneq := rfl
public theorem Vocab.liftSplitHead_rels (Voc : Vocab arity C) (nRel nIneq : ℕ) :
    (Voc.liftSplitHead nRel nIneq).rels = Voc.rels.image .orig := rfl
public theorem Vocab.liftSplitHead_consts (Voc : Vocab arity C) (nRel nIneq : ℕ) :
    (Voc.liftSplitHead nRel nIneq).consts = Voc.consts := rfl
omit [DecidableEq R] [DecidableEq C] in
public theorem CQAtom.liftSplitHead_rel (nRel nIneq : ℕ) (r : R) (args : Fin (arity r) → Var) :
    CQAtom.liftSplitHead (arity := arity) (C := C) nRel nIneq (.rel r args) =
      .rel (.orig r) args := rfl
omit [DecidableEq R] [DecidableEq C] in
public theorem CQAtom.liftSplitHead_le (nRel nIneq : ℕ) (x : Var) (c : ConstSym C) :
    CQAtom.liftSplitHead (arity := arity) (C := C) nRel nIneq (.le x c) = .le x c := rfl

/-- Lift a `CQ` along `SplitHeadSym.orig`. -/
@[expose] public def CQ.liftSplitHead (Q : CQ arity C Voc) (nRel nIneq : ℕ) :
    CQ (splitHeadArity arity nRel nIneq) C (Voc.liftSplitHead nRel nIneq) where
  head := .orig Q.head
  head_not_mem := by
    simp only [Vocab.liftSplitHead, Finset.mem_image]
    rintro ⟨r, hr, heq⟩; cases heq; exact Q.head_not_mem hr
  headVars := Q.headVars
  boundVars := Q.boundVars
  atoms := Q.atoms.map (CQAtom.liftSplitHead nRel nIneq)
  atoms_nonempty := by simp [Q.atoms_nonempty]
  atoms_overVoc := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    have hov := Q.atoms_overVoc b hb
    cases b with
    | rel r args => exact Finset.mem_image.mpr ⟨r, hov, rfl⟩
    | le x c => exact hov
  headVars_eq_free := by
    have hfold : (Q.atoms.map (CQAtom.liftSplitHead nRel nIneq)).foldr
        (fun a s => a.vars ∪ s) ∅ = Q.atoms.foldr (fun a s => a.vars ∪ s) ∅ := by
      induction Q.atoms with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.foldr_cons, ih]; cases a <;> rfl
    rw [hfold]; exact Q.headVars_eq_free

/-- Lift a `Database` along `SplitHeadSym.orig`. -/
@[expose] public def Database.liftSplitHead (db : Database K Voc) (nRel nIneq : ℕ) :
    Database K (Voc.liftSplitHead nRel nIneq) where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal s hs :=
    match s with
    | .orig r =>
      db.relVal r (by
        simp only [Vocab.liftSplitHead, Finset.mem_image] at hs
        rcases hs with ⟨r', hr', heq⟩; cases heq; exact hr')
    | .relHead => False.elim (by simp [Vocab.liftSplitHead] at hs)
    | .ineqHead => False.elim (by simp [Vocab.liftSplitHead] at hs)

public theorem CQ.liftSplitHead_eval_eq (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (db : Database K Voc) (ν : Var → ℕ+) :
    (Q.liftSplitHead nRel nIneq).bodyFormula.eval (db.liftSplitHead nRel nIneq) ν =
      Q.bodyFormula.eval db ν := by
  have hatoms : ∀ μ, (CQ.atomsFormula (Q.liftSplitHead nRel nIneq).atoms).eval
      (db.liftSplitHead nRel nIneq) μ = (CQ.atomsFormula Q.atoms).eval db μ := by
    intro μ
    rw [CQ.eval_atomsFormula_eq_prod _ (Q.liftSplitHead nRel nIneq).atoms_nonempty,
        CQ.eval_atomsFormula_eq_prod _ Q.atoms_nonempty]
    change ((Q.atoms.map (CQAtom.liftSplitHead nRel nIneq)).map _).prod = _
    rw [List.map_map]; congr 1
    refine List.map_congr_left fun a ha => ?_
    cases a with
    | le x c => rfl
    | rel r args =>
      have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha
      have hr' : SplitHeadSym.orig r ∈ (Voc.liftSplitHead nRel nIneq).rels :=
        Finset.mem_image.mpr ⟨r, hr, rfl⟩
      simp only [Function.comp_apply, CQAtom.liftSplitHead, CQAtom.eval_eq, hr, hr', ↓reduceDIte]
      rfl
  have hfv : (CQ.atomsFormula (Q.liftSplitHead nRel nIneq).atoms).freeVars =
      (CQ.atomsFormula Q.atoms).freeVars := by
    rw [CQ.atomsFormula_freeVars (Q.liftSplitHead nRel nIneq).atoms_nonempty,
        CQ.atomsFormula_freeVars Q.atoms_nonempty]
    change (Q.atoms.map (CQAtom.liftSplitHead nRel nIneq)).foldr (fun a s => a.vars ∪ s) ∅ = _
    induction Q.atoms with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons, List.foldr_cons, ih]; cases a <;> rfl
  have hlift : ∀ ys μ,
      (FOFormula.exList ys (CQ.atomsFormula (Q.liftSplitHead nRel nIneq).atoms)).eval
        (db.liftSplitHead nRel nIneq) μ =
        (FOFormula.exList ys (CQ.atomsFormula Q.atoms)).eval db μ := by
    intro ys; induction ys with
    | nil => exact hatoms
    | cons y rest ih =>
      intro μ
      have hfv' :
          (FOFormula.exList rest (CQ.atomsFormula (Q.liftSplitHead nRel nIneq).atoms)).freeVars =
          (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).freeVars := by
        simp only [FOFormula.exList_freeVars, hfv]
      simp only [FOFormula.exList_cons]; rw [FOFormula.eval_ex, FOFormula.eval_ex,
        hfv']
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
  exact hlift Q.boundVars ν

public theorem CQ.liftSplitHead_ansEnum_eq (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (db : Database K Voc) :
    (Q.liftSplitHead nRel nIneq).ansEnum (db.liftSplitHead nRel nIneq) = Q.ansEnum db := by
  classical
  ext ⟨d, v⟩
  have hhead : (Q.liftSplitHead nRel nIneq).toFOQuery.evalHead (db.liftSplitHead nRel nIneq) d =
      Q.toFOQuery.evalHead db d := by
    have h1 := FOQuery.evalHead_apply (Q.liftSplitHead nRel nIneq).toFOQuery
      (db.liftSplitHead nRel nIneq) d
    have h2 := FOQuery.evalHead_apply Q.toFOQuery db d
    rw [h1, h2]
    split_ifs with h₁ h₂ h₂
    · exact Q.liftSplitHead_eval_eq nRel nIneq db (valuationOfTuple Q.headVars d)
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  change (Q.liftSplitHead nRel nIneq).toFOQuery.evalHead (db.liftSplitHead nRel nIneq) d = v ∧
    v ≠ 0 ↔ Q.toFOQuery.evalHead db d = v ∧ v ≠ 0
  rw [hhead]

public theorem CQ.liftSplitHead_isFreeConnex (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (hfc : Q.IsFreeConnex) : (Q.liftSplitHead nRel nIneq).IsFreeConnex := by
  have hlen : (Q.liftSplitHead nRel nIneq).atoms.length = Q.atoms.length := List.length_map ..
  let e : Fin (Q.liftSplitHead nRel nIneq).atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  let e1 : Fin ((Q.liftSplitHead nRel nIneq).atoms.length + 1) ≃ Fin (Q.atoms.length + 1) :=
    finCongr (by omega)
  have hbags : ∀ i,
      ((Q.liftSplitHead nRel nIneq).atoms[i]).vars = (Q.atoms[e i]).vars := fun i => by
    have hlt : i.val < Q.atoms.length := hlen ▸ i.isLt
    have hmap : (Q.atoms.map (CQAtom.liftSplitHead nRel nIneq))[i.val]'i.isLt =
        (Q.atoms[i.val]'hlt).liftSplitHead nRel nIneq := List.getElem_map ..
    change ((Q.atoms.map (CQAtom.liftSplitHead nRel nIneq))[i.val]'i.isLt).vars =
      (Q.atoms[i.val]'hlt).vars
    rw [hmap]; cases Q.atoms[i.val]'hlt <;> rfl
  have hhbags : ∀ i,
      (Q.liftSplitHead nRel nIneq).headExtBags i = Q.headExtBags (e1 i) := fun i => by
    cases i using Fin.lastCases with
    | last =>
      have hl : e1 (Fin.last _) = Fin.last _ := Fin.ext (by simp [e1])
      rw [hl]; simp only [CQ.headExtBags_eq, Fin.snoc_last]; rfl
    | cast j =>
      have hc : e1 j.castSucc = (e j).castSucc := Fin.ext (by simp [e1, e])
      rw [hc]; simpa [CQ.headExtBags_eq] using hbags j
  rcases hfc with ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
  refine ⟨⟨T.map e.symm.toEmbedding, ?_⟩, ⟨T'.map e1.symm.toEmbedding, ?_⟩⟩
  · rw [← isJoinTreeOn_iff_cq]
    have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv e.symm
    convert h using 1; funext j; exact hbags j
  · rw [← isJoinTreeOn_iff_cq]
    have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv e1.symm
    convert h using 1; funext j; exact hhbags j

public theorem CQ.liftSplitHead_isAtomConsistent (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    {db : Database K Voc} (hcons : Q.IsAtomConsistent db) :
    (Q.liftSplitHead nRel nIneq).IsAtomConsistent (db.liftSplitHead nRel nIneq) := by
  intro s sargs hs hmem d hne hmatch i c hc hle
  cases s with
  | relHead => simp [Vocab.liftSplitHead] at hs
  | ineqHead => simp [Vocab.liftSplitHead] at hs
  | orig r =>
    have hr : r ∈ Voc.rels := by
      simp only [Vocab.liftSplitHead, Finset.mem_image] at hs
      rcases hs with ⟨r', hr', heq⟩; cases heq; exact hr'
    have hmem' : CQAtom.rel r sargs ∈ Q.atoms := by
      rcases List.mem_map.mp hmem with ⟨a, ha, haeq⟩
      cases a with
      | le _ _ => cases haeq
      | rel r' a' =>
        simp only [CQAtom.liftSplitHead] at haeq
        cases haeq; exact ha
    have hle' : CQAtom.le (sargs i) c ∈ Q.atoms := by
      rcases List.mem_map.mp hle with ⟨a, ha, haeq⟩
      cases a with
      | rel _ _ => cases haeq
      | le x c' => simp only [CQAtom.liftSplitHead] at haeq; cases haeq; exact ha
    exact hcons r sargs hr hmem' d hne hmatch i c hc hle'

/-- Single-atom filtering step used by `atomSplitReduceProg`. -/
@[expose] public def atomSplitStepOf (L : VocLayout Voc) (Q : CQ arity C Voc)
    (relIdxs : List (Fin Q.atoms.length)) (ri : Fin relIdxs.length) : URAMStmt :=
  let shiftB := 10 + L.rels.length + 1
  let idx := relIdxs[ri]
  match Q.atoms[idx] with
  | .le _ _ => .skip
  | .rel r args =>
    let srcRi := L.rels.idxOf r
    let ar := arity r
    let eqPairs : List (Fin ar × Fin ar) :=
      ((List.finRange ar).flatMap fun j₁ =>
        (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
          decide (args p.1 = args p.2)
    let ineqChecks : List (Fin ar × ℕ) :=
      (List.finRange ar).flatMap fun j =>
        Q.atoms.filterMap fun a =>
          match a with
          | .le x c => if x = args j then some (j, L.consts.idxOf c) else none
          | .rel _ _ => none
    filterRelProg (10 + srcRi) ((10 + ri.val) + shiftB) 2 (2 + shiftB) srcRi ri.val ar
      true eqPairs ineqChecks

public theorem atomSplitStepOf_valid (ops : URAMOps K)
    (L : VocLayout Voc) (Q : CQ arity C Voc) (relIdxs : List (Fin Q.atoms.length))
    (ri : Fin relIdxs.length) : (atomSplitStepOf L Q relIdxs ri).Valid ops := by
  dsimp only [atomSplitStepOf]
  cases Q.atoms[relIdxs[ri]] with
  | le _ _ => trivial
  | rel _ _ => exact filterRelProg_valid ops _ _ _ _ _ _ _ _ _ _

/-- `URAM` program implementing `Q.atomSplitReduce` (followed by `.liftSplitHead`), writing the
split-reduced database into banks `≥ shiftB := 10 + L.rels.length + 1`. -/
@[expose] public def atomSplitReduceProg (L : VocLayout Voc) (Q : CQ arity C Voc)
    (relIdxs : List (Fin Q.atoms.length)) : URAMStmt :=
  let shiftB := 10 + L.rels.length + 1
  .seq (copyConstsProg L.consts.length (1 + shiftB))
    (URAMStmt.seqList ((List.finRange relIdxs.length).map (atomSplitStepOf L Q relIdxs)))

private theorem atomSplitReduceStep_exec
    (ops : URAMOps K) (L : VocLayout Voc) (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (L' : VocLayout (Q.atomSplitVoc.liftSplitHead nRel nIneq))
    (hL'_rels : L'.rels =
      ((List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel).map
        fun i => SplitHeadSym.orig (.atom i))
    (db : Database K Voc) (σ τ : URAMState K)
    (hconsts : ∀ ci : Fin L.consts.length, σ.nMem 1 ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val)
    (hrels : ∀ ri : Fin L.rels.length, let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
        σ.nMem 2 ri.val = ts.length ∧
        ∀ t : Fin ts.length, σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r), σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val)
    (har_le_r : ∀ r ∈ Voc.rels, arity r ≤ L.rels.foldl (fun acc r => max acc (arity r)) 0)
    (hlt : ∀ b < 10 + L.rels.length + 1, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b)
    (hhi_τ : ∀ b ≥ 10 + ((List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel).length,
      ∀ a, τ.nMem (b + (10 + L.rels.length + 1)) a = 0 ∧
        τ.kMem (b + (10 + L.rels.length + 1)) a = 0)
    (hc_τ : ∀ ci : Fin L.consts.length, τ.nMem (1 + (10 + L.rels.length + 1)) ci.val =
      (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val)
    (hrg_τ : ∀ r > 6, τ.nReg r = 0) (hkr_τ : ∀ r > 1, τ.kReg r = 0)
    (ri : Fin ((List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel).length) :
    let relIdxs := (List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel
    let shiftB := 10 + L.rels.length + 1
    let maxAr := L.rels.foldl (fun acc r => max acc (arity r)) 0
    let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
    let redDb := (Q.atomSplitReduce db).liftSplitHead nRel nIneq
    have hlen_L' : L'.rels.length = relIdxs.length := by rw [hL'_rels, List.length_map]
    ∃ τ₁ t₁, URAMExec ops (atomSplitStepOf L Q relIdxs ri) τ τ₁ t₁ ∧
      t₁ ≤ C_step * db.size + 12 ∧
      (∀ b < shiftB, τ₁.nMem b = σ.nMem b ∧ τ₁.kMem b = σ.kMem b) ∧
      (∀ b ≥ 10 + relIdxs.length, ∀ a, τ₁.nMem (b + shiftB) a = 0 ∧ τ₁.kMem (b + shiftB) a = 0) ∧
      (∀ ci : Fin L.consts.length, τ₁.nMem (1 + shiftB) ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
      (∀ r > 6, τ₁.nReg r = 0) ∧ (∀ r > 1, τ₁.kReg r = 0) ∧
      (∀ ri' : Fin relIdxs.length, ri' ≠ ri →
        τ₁.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
        τ₁.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
        τ₁.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
      (let s := L'.rels[ri.val]'(by rw [hlen_L']; exact ri.isLt)
       let hs : s ∈ (Q.atomSplitVoc.liftSplitHead nRel nIneq).rels :=
         (L'.rels_mem s).mp (List.getElem_mem _)
       ∃ ts : List (Fin (splitHeadArity Q.atomSplitArity nRel nIneq s) → ℕ+),
         ts.Nodup ∧ (∀ d, d ∈ ts ↔ redDb.relVal s hs d ≠ 0) ∧
         τ₁.nMem (2 + shiftB) ri.val = ts.length ∧
         ∀ t : Fin ts.length, τ₁.kMem ((10 + ri.val) + shiftB) t.val = redDb.relVal s hs ts[t] ∧
           ∀ j : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s),
             τ₁.nMem ((10 + ri.val) + shiftB)
               (t.val * splitHeadArity Q.atomSplitArity nRel nIneq s + j.val) =
               (ts[t] j).val) := by
  classical
  intro relIdxs shiftB maxAr C_step redDb hlen_L'
  have hri_lt : ri.val < relIdxs.length := ri.isLt
  let idx := relIdxs[ri]
  have hidx_isrel : (Q.atoms[idx]).isRel = true :=
    (List.mem_filter.mp (List.getElem_mem ri.isLt)).2
  cases heq : Q.atoms[idx] with
  | le _ _ => simp [heq, CQAtom.isRel_eq] at hidx_isrel
  | rel r args =>
    have hr : r ∈ Voc.rels := by
      have := Q.atoms_overVoc Q.atoms[idx] (List.getElem_mem idx.isLt)
      rwa [heq] at this
    have hsrc_lt : L.rels.idxOf r < L.rels.length :=
      List.idxOf_lt_length_of_mem ((L.rels_mem r).mpr hr)
    let srcRi : Fin L.rels.length := ⟨L.rels.idxOf r, hsrc_lt⟩
    have hsrc_get : L.rels[srcRi] = r := List.getElem_idxOf hsrc_lt
    let ar := arity r
    let eqPairs : List (Fin ar × Fin ar) :=
      ((List.finRange ar).flatMap fun j₁ =>
        (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
          decide (args p.1 = args p.2)
    let ineqChecks : List (Fin ar × ℕ) :=
      (List.finRange ar).flatMap fun j =>
        Q.atoms.filterMap fun a =>
          match a with
          | .le x c => if x = args j then some (j, L.consts.idxOf c) else none
          | .rel _ _ => none
    have hstep_eq : atomSplitStepOf L Q relIdxs ri =
        filterRelProg (10 + srcRi.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB)
          srcRi.val ri.val ar true eqPairs ineqChecks := by
      simp only [atomSplitStepOf, idx, heq, srcRi, ar, eqPairs, ineqChecks, shiftB]
    rcases hrels srcRi with ⟨ts0, hts0_nd, hts0_mem, hts0_len, hts0_tups⟩
    have hts_cast : ∃ ts : List (Fin ar → ℕ+), ts.Nodup ∧
        (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
        τ.nMem 2 srcRi.val = ts.length ∧
        ∀ t : Fin ts.length, τ.kMem (10 + srcRi.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin ar, τ.nMem (10 + srcRi.val) (t.val * ar + j.val) = (ts[t] j).val := by
      have haux : ∀ (r' : R) (hr' : r' ∈ Voc.rels) (hrr : r' = r)
          (ts' : List (Fin (arity r') → ℕ+)), ts'.Nodup → (∀ d, d ∈ ts' ↔ db.relVal r' hr' d ≠ 0) →
          σ.nMem 2 srcRi.val = ts'.length →
          (∀ t : Fin ts'.length, σ.kMem (10 + srcRi.val) t.val = db.relVal r' hr' ts'[t] ∧
            ∀ j : Fin (arity r'),
              σ.nMem (10 + srcRi.val) (t.val * arity r' + j.val) = (ts'[t] j).val) →
          ∃ ts : List (Fin ar → ℕ+), ts.Nodup ∧
            (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧ τ.nMem 2 srcRi.val = ts.length ∧
            ∀ t : Fin ts.length, τ.kMem (10 + srcRi.val) t.val = db.relVal r hr ts[t] ∧
              ∀ j : Fin ar, τ.nMem (10 + srcRi.val) (t.val * ar + j.val) = (ts[t] j).val := by
        rintro _ _ rfl ts' hnd' hmem' hlen' htups'
        refine ⟨ts', hnd', hmem', (congrFun (hlt 2 (by omega)).1 srcRi.val).trans hlen',
          fun t => ⟨(congrFun (hlt (10 + srcRi.val) (by omega)).2 t.val).trans (htups' t).1,
           fun j => (congrFun (hlt (10 + srcRi.val) (by omega)).1 _).trans ((htups' t).2 j)⟩⟩
      exact haux L.rels[srcRi] ((L.rels_mem _).mp (List.getElem_mem _)) hsrc_get
        ts0 hts0_nd hts0_mem hts0_len hts0_tups
    rcases hts_cast with ⟨ts, hts_nd, hts_mem, hcnt_τ, htups_τ⟩
    rcases filterRelProg_exec ops (10 + srcRi.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB)
        srcRi.val ri.val ar (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) true eqPairs ineqChecks hcnt_τ htups_τ with
      ⟨τ₁, t₁, hex₁, ht₁, hrg₁', hkr₁', hne_n₁, hne_k₁, hcd_o₁, hcd_ri₁, hdst₁⟩
    let pred : (Fin ar → ℕ+) → Bool := fun d =>
      if true = true then
        decide (∀ p ∈ eqPairs, d p.1 = d p.2) &&
          decide (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2)
      else
        !decide (∀ p ∈ eqPairs, d p.1 = d p.2) ||
          decide (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2)
    have h1_const : ∀ c (hc : c ∈ Voc.consts),
        τ.nMem 1 (L.consts.idxOf c) = (db.constVal c hc).val := fun c hc => by
      rw [(hlt 1 (by omega)).1]
      have hlt_c : L.consts.idxOf c < L.consts.length :=
        List.idxOf_lt_length_of_mem ((L.consts_mem c).mpr hc)
      have hget_c : L.consts[L.consts.idxOf c]'hlt_c = c := List.getElem_idxOf hlt_c
      have := hconsts ⟨L.consts.idxOf c, hlt_c⟩
      simpa [hget_c] using this
    have hpred_iff : ∀ d : Fin ar → ℕ+, pred d = true ↔ TupleMatchesVars d args ∧
          ∀ (j : Fin ar) (c : ConstSym C) (hc : c ∈ Voc.consts),
            CQAtom.le (args j) c ∈ Q.atoms → d j ≤ db.constVal c hc := by
      intro d
      simp only [pred, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨heq_p, hineq_p⟩
        refine ⟨fun j₁ j₂ hj => heq_p (j₁, j₂) (List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
            List.mem_map.mpr ⟨j₂, List.mem_finRange _, rfl⟩⟩, decide_eq_true hj⟩),
          fun j c hc hle => ?_⟩
        have h1 := hineq_p (j, L.consts.idxOf c) (List.mem_flatMap.mpr
          ⟨j, List.mem_finRange _, List.mem_filterMap.mpr ⟨.le (args j) c, hle, by simp⟩⟩)
        rwa [h1_const c hc] at h1
      · rintro ⟨htm, hle⟩
        refine ⟨fun ⟨a, b⟩ hp => ?_, fun ⟨a, b⟩ hp => ?_⟩
        · rcases List.mem_filter.mp hp with ⟨_, hdec⟩
          exact htm a b (of_decide_eq_true hdec)
        · rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
          rcases List.mem_filterMap.mp ha with ⟨at', haQ, hsome⟩
          cases at' with
          | rel _ _ => simp at hsome
          | le x c =>
            by_cases hx : x = args j
            · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
              rcases hsome with ⟨rfl, rfl⟩
              have hc : c ∈ Voc.consts := Q.atoms_overVoc _ haQ
              rw [h1_const c hc]; exact hle j c hc (hx ▸ haQ)
            · simp [hx] at hsome
    have hts_len_le : ts.length ≤ db.size := by
      have hcard : ts.length = (db.relVal r hr).support.card := by
        rw [← List.toFinset_card_of_nodup hts_nd]; congr 1; ext d; simp [hts_mem]
      rw [hcard]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        (le_trans (Finset.single_le_sum (f := fun s : {s // s ∈ Voc.rels} =>
          (arity s.1 + 1) * (db.relVal s.1 s.2).support.card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩))
          (Nat.le_add_right _ _))
    have hstep_le :
        12 * eqPairs.length + 9 * ineqChecks.length + 10 * ar + 20 ≤ C_step := by
      have har_m : ar ≤ maxAr := har_le_r r hr
      have heq_len : eqPairs.length ≤ maxAr * maxAr := by
        have h1 := List.length_filter_le
          (fun p : Fin ar × Fin ar => decide (args p.1 = args p.2))
          ((List.finRange ar).flatMap fun j₁ =>
            (List.finRange ar).map fun j₂ => (j₁, j₂))
        have h2 : ((List.finRange ar).flatMap fun j₁ =>
            (List.finRange ar).map fun j₂ => (j₁, j₂)).length = ar * ar := by
          simp [List.length_flatMap]
        rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul har_m har_m)
      have hineq_len : ineqChecks.length ≤ maxAr * Q.atoms.length := by
        simp only [ineqChecks, List.length_flatMap]
        calc ((List.finRange ar).map _).sum
            ≤ ((List.finRange ar).map fun _ => Q.atoms.length).sum :=
              List.sum_le_sum fun _ _ => List.length_filterMap_le _ _
          _ = ar * Q.atoms.length := by simp
          _ ≤ maxAr * Q.atoms.length := Nat.mul_le_mul_right _ har_m
      dsimp only [C_step]; omega
    have ht₁_le : t₁ ≤ C_step * db.size + 12 := by
      have := Nat.mul_le_mul hstep_le hts_len_le; omega
    let s := L'.rels[ri.val]'(hlen_L'.symm ▸ ri.isLt)
    have hs_eq : s = SplitHeadSym.orig (.atom idx) := by
      dsimp only [s]
      have h1 : L'.rels[ri.val]'(hlen_L'.symm ▸ ri.isLt) =
          (relIdxs.map fun i => SplitHeadSym.orig (.atom i))[ri.val]'(by
            rw [List.length_map]; exact hri_lt) := by
        congr 1
      rw [h1, List.getElem_map]; rfl
    have hs : s ∈ (Q.atomSplitVoc.liftSplitHead nRel nIneq).rels :=
      (L'.rels_mem s).mp (List.getElem_mem _)
    have har_s : splitHeadArity Q.atomSplitArity nRel nIneq s = ar := by
      rw [hs_eq]; simp [splitHeadArity, CQ.atomSplitArity_atom, heq, ar]
    have hrelVal_s : ∀ d : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s) → ℕ+,
        redDb.relVal s hs d =
          if pred (finCast har_s.symm d) then db.relVal r hr (finCast har_s.symm d)
          else 0 := by
      intro d
      have hhs0 : AtomSplitRel.atom idx ∈ Q.atomSplitVoc.rels := by
        simp only [CQ.atomSplitVoc_rels, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ,
          true_and]; exact ⟨idx, hidx_isrel, rfl⟩
      have haux : ∀ (s' : SplitHeadSym (AtomSplitRel Q.atoms.length))
          (hs' : s' ∈ (Q.atomSplitVoc.liftSplitHead nRel nIneq).rels)
          (hss : s' = .orig (.atom idx))
          (har' : splitHeadArity Q.atomSplitArity nRel nIneq s' = ar)
          (d' : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s') → ℕ+), redDb.relVal s' hs' d' =
            if pred (finCast har'.symm d') then db.relVal r hr (finCast har'.symm d')
            else 0 := by
        rintro _ hs' rfl har' d'
        let d₀ : Fin (Q.atomSplitArity (.atom idx)) → ℕ+ := d'
        have har₀ : Q.atomSplitArity (.atom idx) = ar := har'
        change (Q.atomSplitReduce db).relVal (.atom idx) hhs0 d₀ =
          if pred (finCast har₀.symm d₀) then db.relVal r hr (finCast har₀.symm d₀) else 0
        rw [Q.atomSplitReduce_relVal_rel db idx heq hr hhs0 har₀ d₀]
        simp only [hpred_iff]; split_ifs <;> rfl
      exact haux s hs hs_eq har_s d
    have hri_spec :
        ∃ ts'' : List (Fin (splitHeadArity Q.atomSplitArity nRel nIneq s) → ℕ+),
          ts''.Nodup ∧ (∀ d, d ∈ ts'' ↔ redDb.relVal s hs d ≠ 0) ∧
          τ₁.nMem (2 + shiftB) ri.val = ts''.length ∧
          ∀ t : Fin ts''.length,
            τ₁.kMem ((10 + ri.val) + shiftB) t.val = redDb.relVal s hs ts''[t] ∧
            ∀ j : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s),
              τ₁.nMem ((10 + ri.val) + shiftB)
                (t.val * splitHeadArity Q.atomSplitArity nRel nIneq s + j.val) =
                (ts''[t] j).val := by
      let tsf := ts.filter pred
      let ts' := tsf.map (fun d => finCast har_s d)
      have hts'_len : ts'.length = tsf.length := List.length_map ..
      refine ⟨ts', (hts_nd.filter pred).map (fun d₁ d₂ h => funext fun j => by
          have := congrFun h ⟨j.val, har_s.symm ▸ j.isLt⟩; simpa [finCast_apply] using this),
        fun d => ?_, hcd_ri₁.trans hts'_len.symm, fun t => ⟨?_, fun j => ?_⟩⟩
      · rw [hrelVal_s d]
        simp only [ts', tsf, List.mem_map, List.mem_filter, hts_mem]
        constructor
        · rintro ⟨d₀, ⟨hd₀, hpd₀⟩, rfl⟩
          have hc : finCast har_s.symm (finCast har_s d₀) = d₀ := funext fun j => rfl
          simp [hc, hpd₀, hd₀]
        · intro hne
          split_ifs at hne with hpd
          · exact ⟨finCast har_s.symm d, ⟨hne, hpd⟩, funext fun j => rfl⟩
          · exact absurd rfl hne
      · have ht_lt' : t.val < tsf.length := hts'_len ▸ t.isLt
        have hget : ts'[t] = finCast har_s (tsf[t.val]'ht_lt') := List.getElem_map _
        rw [hget, hrelVal_s]
        have hc : finCast har_s.symm (finCast har_s (tsf[t.val]'ht_lt')) =
            tsf[t.val]'ht_lt' := funext fun j => rfl
        have hpd_t : pred (tsf[t.val]'ht_lt') = true :=
          (List.mem_filter.mp (List.getElem_mem ht_lt')).2
        rw [hc, ite_eq_left (by simp [hpd_t])]
        exact (hdst₁ ⟨t.val, ht_lt'⟩).1
      · have ht_lt' : t.val < tsf.length := hts'_len ▸ t.isLt
        have hget : ts'[t] = finCast har_s (tsf[t.val]'ht_lt') := List.getElem_map _
        have hidx_eq : t.val * splitHeadArity Q.atomSplitArity nRel nIneq s + j.val =
            t.val * ar + j.val := congrArg (fun x => t.val * x + j.val) har_s
        rw [hidx_eq, hget]
        exact (hdst₁ ⟨t.val, ht_lt'⟩).2 ⟨j.val, har_s ▸ j.isLt⟩
    refine ⟨τ₁, t₁, by rw [hstep_eq]; exact hex₁, ht₁_le,
      fun b hb => ⟨(hne_n₁ b (by omega) (by omega)).trans (hlt b hb).1,
        (hne_k₁ b (by omega)).trans (hlt b hb).2⟩,
      fun b hb a => ⟨by rw [hne_n₁ (b + shiftB) (by omega) (by omega)]; exact (hhi_τ b hb a).1,
        by rw [hne_k₁ (b + shiftB) (by omega)]; exact (hhi_τ b hb a).2⟩,
      fun ci => by rw [hne_n₁ (1 + shiftB) (by omega) (by omega)]; exact hc_τ ci,
      fun r hr => (hrg₁' r hr).trans (hrg_τ r hr),
      fun r hr => (hkr₁' r (by omega)).trans (hkr_τ r hr),
      fun ri' hne => ⟨hcd_o₁ ri'.val (fun h => hne (Fin.ext h)),
        hne_n₁ _ (by omega) (by omega), hne_k₁ _ (by omega)⟩, hri_spec⟩

public theorem atomSplitReduceProg_exec
    (ops : URAMOps K) (L : VocLayout Voc) (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (L' : VocLayout (Q.atomSplitVoc.liftSplitHead nRel nIneq))
    (hL'_rels : L'.rels =
      ((List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel).map
        fun i => SplitHeadSym.orig (.atom i))
    (hL'_consts : L'.consts = L.consts)
    (db : Database K Voc) (σ : URAMState K)
    (hconsts : ∀ ci : Fin L.consts.length, σ.nMem 1 ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val)
    (hrels : ∀ ri : Fin L.rels.length, let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
        σ.nMem 2 ri.val = ts.length ∧
        ∀ t : Fin ts.length, σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r), σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val)
    (hhi : ∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0)
    (hrg : ∀ r > 6, σ.nReg r = 0) (hkrg : ∀ r > 1, σ.kReg r = 0) :
    let relIdxs := (List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel
    let shiftB := 10 + L.rels.length + 1
    let maxAr := L.rels.foldl (fun acc r => max acc (arity r)) 0
    let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
    let C_red := 3 * L.consts.length + relIdxs.length * (C_step + 12) + 5
    let redDb := (Q.atomSplitReduce db).liftSplitHead nRel nIneq
    ∃ σ' t, URAMExec ops (atomSplitReduceProg L Q relIdxs) σ σ' t ∧
      t ≤ C_red * (db.size + 1) ∧
      (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      (∀ r > 6, σ'.nReg r = 0) ∧ (∀ r > 1, σ'.kReg r = 0) ∧
      (∀ b ≥ 10 + L'.rels.length, ∀ a, σ'.nMem (b + shiftB) a = 0 ∧ σ'.kMem (b + shiftB) a = 0) ∧
      (∀ ci : Fin L'.consts.length, σ'.nMem (1 + shiftB) ci.val =
          (redDb.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val) ∧
      (∀ ri : Fin L'.rels.length, let s := L'.rels[ri]
        let hs : s ∈ (Q.atomSplitVoc.liftSplitHead nRel nIneq).rels :=
          (L'.rels_mem s).mp (List.getElem_mem _)
        ∃ ts : List (Fin (splitHeadArity Q.atomSplitArity nRel nIneq s) → ℕ+),
          ts.Nodup ∧ (∀ d, d ∈ ts ↔ redDb.relVal s hs d ≠ 0) ∧
          σ'.nMem (2 + shiftB) ri.val = ts.length ∧
          ∀ t : Fin ts.length, σ'.kMem ((10 + ri.val) + shiftB) t.val = redDb.relVal s hs ts[t] ∧
            ∀ j : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s),
              σ'.nMem ((10 + ri.val) + shiftB)
                (t.val * splitHeadArity Q.atomSplitArity nRel nIneq s + j.val) =
                (ts[t] j).val) := by
  classical
  intro relIdxs shiftB maxAr C_step C_red redDb
  have har_le_r : ∀ r ∈ Voc.rels, arity r ≤ maxAr := by
    have hge : ∀ (m : List R) (b : ℕ), b ≤ m.foldl (fun acc s => max acc (arity s)) b := by
      intro m; induction m with
      | nil => exact fun _ => le_rfl
      | cons _ _ ih => exact fun b => le_trans (le_max_left b _) (ih _)
    have hmem : ∀ (l : List R) (a : ℕ) (r : R), r ∈ l →
        arity r ≤ l.foldl (fun acc s => max acc (arity s)) a := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro a r hr; rcases List.mem_cons.mp hr with rfl | hxs
        · exact le_trans (le_max_right a _) (hge xs _)
        · exact ih _ r hxs
    exact fun r hr => hmem L.rels 0 r ((L.rels_mem r).mpr hr)
  rcases copyConstsProg_exec ops L.consts.length (1 + shiftB) (by omega) σ with
    ⟨σ₁, t_c, hex_c, ht_c, hkm₁, hkr₁, hrg₁, hne₁, hci₁, _⟩
  have hlen_L' : L'.rels.length = relIdxs.length := by rw [hL'_rels, List.length_map]
  have hloop : ∀ (ris : List (Fin relIdxs.length)), ris.Nodup → ∀ τ : URAMState K,
      (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
      (∀ b ≥ 10 + relIdxs.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
      (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
      (∀ r > 6, τ.nReg r = 0) → (∀ r > 1, τ.kReg r = 0) →
      ∃ τ' t, URAMExec ops (URAMStmt.seqList (ris.map (atomSplitStepOf L Q relIdxs))) τ τ' t ∧
        t ≤ ris.length * (C_step * db.size + 12) ∧
        (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
        (∀ b ≥ 10 + relIdxs.length, ∀ a, τ'.nMem (b + shiftB) a = 0 ∧ τ'.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ'.nMem (1 + shiftB) ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
        (∀ r > 6, τ'.nReg r = 0) ∧ (∀ r > 1, τ'.kReg r = 0) ∧
        (∀ ri, ri ∉ ris →
          τ'.nMem (2 + shiftB) ri.val = τ.nMem (2 + shiftB) ri.val ∧
          τ'.nMem ((10 + ri.val) + shiftB) = τ.nMem ((10 + ri.val) + shiftB) ∧
          τ'.kMem ((10 + ri.val) + shiftB) = τ.kMem ((10 + ri.val) + shiftB)) ∧
        (∀ ri ∈ ris, let s := L'.rels[ri.val]'(by omega)
          let hs : s ∈ (Q.atomSplitVoc.liftSplitHead nRel nIneq).rels :=
            (L'.rels_mem s).mp (List.getElem_mem _)
          ∃ ts : List (Fin (splitHeadArity Q.atomSplitArity nRel nIneq s) → ℕ+),
            ts.Nodup ∧ (∀ d, d ∈ ts ↔ redDb.relVal s hs d ≠ 0) ∧
            τ'.nMem (2 + shiftB) ri.val = ts.length ∧
            ∀ t : Fin ts.length, τ'.kMem ((10 + ri.val) + shiftB) t.val = redDb.relVal s hs ts[t] ∧
              ∀ j : Fin (splitHeadArity Q.atomSplitArity nRel nIneq s),
                τ'.nMem ((10 + ri.val) + shiftB)
                  (t.val * splitHeadArity Q.atomSplitArity nRel nIneq s + j.val) =
                  (ts[t] j).val) := by
    intro ris
    induction ris with
    | nil =>
      intro _ τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      exact ⟨τ, 0, .skip τ, by simp, hlt, hhi_τ, hc_τ, hrg_τ, hkr_τ,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩
    | cons ri rest ih =>
      intro hnd τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      rcases atomSplitReduceStep_exec ops L Q nRel nIneq L' hL'_rels db σ τ hconsts hrels
          har_le_r hlt hhi_τ hc_τ hrg_τ hkr_τ ri with
        ⟨τ₁, t₁, hex₁_step, ht₁_le, hlt₁, hhi₁', hc₁', hrg₁'', hkr₁'', hother₁, hri_spec⟩
      cases rest with
      | nil =>
        refine ⟨τ₁, t₁, hex₁_step, by
          simp only [List.length_cons, List.length_nil, zero_add, one_mul]; exact ht₁_le,
          hlt₁, hhi₁', hc₁', hrg₁'', hkr₁'',
          fun ri' hnm => hother₁ ri' (fun h => hnm (h ▸ List.mem_singleton_self _)),
          fun ri' hmem => by
            simp only [List.mem_singleton] at hmem; subst hmem; exact hri_spec⟩
      | cons ri₂ rs =>
        rcases ih hnd' τ₁ hlt₁ hhi₁' hc₁' hrg₁'' hkr₁'' with
          ⟨τ', t₂, hex₂, ht₂, hlt', hhi', hc', hrg', hkr', hoth', hspec'⟩
        refine ⟨τ', t₁ + t₂, ?_, by
            change t₁ ≤ C_step * db.size + 12 at ht₁_le
            simp only [List.length_cons] at ht₂ ⊢; nlinarith, hlt', hhi', hc', hrg', hkr', ?_, ?_⟩
        · change URAMExec ops (.seq (atomSplitStepOf L Q relIdxs ri) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex₁_step hex₂
        · intro ri' hnm
          have hne1 : ri' ≠ ri := fun h => hnm (h ▸ List.mem_cons_self)
          have hnm' : ri' ∉ ri₂ :: rs := fun h => hnm (List.mem_cons_of_mem _ h)
          rcases hoth' ri' hnm' with ⟨ha, hb, hc⟩
          rcases hother₁ ri' hne1 with ⟨ha1, hb1, hc1⟩
          exact ⟨ha.trans ha1, hb.trans hb1, hc.trans hc1⟩
        · intro ri' hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rcases hoth' ri' hnot with ⟨ha, hb, hc⟩
            rcases hri_spec with ⟨ts'', hnd_s, hmem_s, hlen_s, htups_s⟩
            exact ⟨ts'', hnd_s, hmem_s, ha.trans hlen_s, fun t => ⟨by rw [hc]; exact (htups_s t).1,
                fun j => by rw [hb]; exact (htups_s t).2 j⟩⟩
          · exact hspec' ri' hrest
  have hlt₁ : ∀ b < shiftB, σ₁.nMem b = σ.nMem b ∧ σ₁.kMem b = σ.kMem b := fun b hb =>
    ⟨hne₁ b (by omega), by rw [hkm₁]⟩
  have hhi₁ : ∀ b ≥ 10 + relIdxs.length, ∀ a,
      σ₁.nMem (b + shiftB) a = 0 ∧ σ₁.kMem (b + shiftB) a = 0 := fun b hb a =>
    ⟨by rw [hne₁ (b + shiftB) (by omega)]; exact (hhi (b + shiftB) (by omega) a).1,
     by rw [hkm₁]; exact (hhi (b + shiftB) (by omega) a).2⟩
  have hc₁ : ∀ ci : Fin L.consts.length, σ₁.nMem (1 + shiftB) ci.val =
      (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val := fun ci =>
    (hci₁ ci.val ci.isLt).trans (hconsts ci)
  rcases hloop (List.finRange relIdxs.length) (List.nodup_finRange _) σ₁ hlt₁ hhi₁ hc₁
      (fun r hr => (hrg₁ r hr).trans (hrg r hr))
      (fun r hr => by rw [hkr₁]; exact hkrg r hr) with
    ⟨σ', t_l, hex_l, ht_l, hlt', hhi', hc', hrg', hkr', _, hspec'⟩
  rw [List.length_finRange] at ht_l
  refine ⟨σ', t_c + t_l, .seq hex_c hex_l, by dsimp only [C_red]; nlinarith, hlt', hrg',
    hkr', fun b hb a => hhi' b (by omega) a, fun ci => ?_,
    fun ri => hspec' ⟨ri.val, by omega⟩ (List.mem_finRange _)⟩
  have hci_lt : ci.val < L.consts.length := by rw [← hL'_consts]; exact ci.isLt
  have hci_get : L'.consts[ci] = L.consts[ci.val]'hci_lt := by
    have : L'.consts[ci.val]'ci.isLt = L.consts[ci.val]'hci_lt := by simp [hL'_consts]
    exact this
  have h1 := hc' ⟨ci.val, hci_lt⟩
  simp only [redDb, Database.liftSplitHead, hci_get]
  exact h1.trans (congrArg PNat.val (Q.atomSplitReduce_constVal db _ _).symm)

private theorem theo_free_connex_upper_bound_aux [NoZeroDivisors K]
    (ops : URAMOps K) (L : VocLayout Voc) (Q : CQ arity C Voc) (hfc : Q.IsFreeConnex)
    (honly_cdolin : Q.HasOnlyIneq → CQEvalInCDOLIN ops L Q)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false →
      ∀ (nRel nIneq : ℕ) (Q' : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C
        (Q.atomSplitVoc.liftSplitHead nRel nIneq)) (db' : Database K _), Q'.ineqWeight db' = 1) :
    CQEvalInCDOLIN ops L Q := by
  classical
  by_cases honly : Q.HasOnlyIneq
  · exact honly_cdolin honly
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
      intro hnil
      apply hnot_only0; intro a ha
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
        intro l; induction l with
        | nil => simp
        | cons a rest ih => simp [ih]
      rw [hmf]
      constructor
      · rintro ⟨a, ha, hxa⟩; rcases List.mem_filter.mp ha with ⟨haQ, har⟩; exact ⟨a, haQ, har, hxa⟩
      · rintro ⟨a, haQ, har, hxa⟩; exact ⟨a, List.mem_filter.mpr ⟨haQ, har⟩, hxa⟩
    have hcov_eq : ∀ x, Q_s.IsCoveredVar x ↔ Qs0.IsCoveredVar x := fun x => by
      constructor
      · rintro ⟨a, ha, har, hxa⟩
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        cases b with
        | le _ _ => simp [CQAtom.liftSplitHead, CQAtom.isRel_eq] at har
        | rel r args => exact ⟨.rel r args, hb, rfl, hxa⟩
      · rintro ⟨b, hb, hbr, hxb⟩
        cases b with
        | le _ _ => simp [CQAtom.isRel_eq] at hbr
        | rel r args =>
          exact ⟨.rel (.orig r) args, List.mem_map.mpr ⟨.rel r args, hb, rfl⟩, rfl, hxb⟩
    have hQs_fv : Q_s.freeVars = Qs0.freeVars := rfl
    let Qrel : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C Voc' :=
      { head := .relHead
        head_not_mem := by simp [Voc', Vocab.liftSplitHead]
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
            have hfv : x ∈ Qs0.freeVars := by
              by_contra hnf
              exact hnot ⟨hcov, fun h => hnf h.1⟩
            have hmem : x ∈ relFvs := mem_varList.mpr (Finset.mem_filter.mpr ⟨hfv, hcov⟩)
            exact ⟨⟨relFvs.idxOf x, List.idxOf_lt_length_of_mem hmem⟩,
              Finset.mem_univ _, List.getElem_idxOf _⟩ }
    let ineqAtoms : List (CQAtom (splitHeadArity Q.atomSplitArity nRel nIneq) C) :=
      if Q_s.uncoveredIneqs = [] then [.le 0 .one] else Q_s.uncoveredIneqs
    let ineqBodyVars : Finset Var := ineqAtoms.foldr (fun a s => a.vars ∪ s) ∅
    have hineq_ne : ineqAtoms ≠ [] := by
      dsimp only [ineqAtoms]; split_ifs with h
      · exact List.cons_ne_nil _ _
      · exact h
    have hineq_sub : ∀ x, x ∈ Qs0.freeVars → ¬ Qs0.IsCoveredVar x → x ∈ ineqBodyVars := by
      intro x hxfv hxnc
      have hxb : x ∈ Q_s.bodyVars := by
        have hx' : x ∈ Q_s.freeVars := hQs_fv ▸ hxfv
        rw [CQ.freeVars_eq, Q_s.headVars_eq_free] at hx'
        exact (Finset.mem_sdiff.mp hx').1
      have hmf : ∀ (l : List (CQAtom (splitHeadArity Q.atomSplitArity nRel nIneq) C)),
          x ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, x ∈ a.vars := by
        intro l; induction l with | nil => simp | cons a r ih => simp [ih]
      rcases (hmf Q_s.atoms).mp hxb with ⟨a, ha, hxa⟩
      cases a with
      | rel r args =>
        exact absurd ((hcov_eq x).mp ⟨.rel r args, ha, rfl, hxa⟩) hxnc
      | le y c =>
        have hxy : x = y := Finset.mem_singleton.mp hxa; subst hxy
        have hmem_u : CQAtom.le x c ∈ Q_s.uncoveredIneqs :=
          List.mem_filter.mpr ⟨ha, by simp [(hcov_eq x).not.mpr hxnc]⟩
        have hne_u : Q_s.uncoveredIneqs ≠ [] := fun h => by rw [h] at hmem_u; cases hmem_u
        simp only [ineqBodyVars, ineqAtoms, hne_u, ↓reduceIte]
        exact (hmf _).mpr ⟨.le x c, hmem_u, Finset.mem_singleton_self x⟩
    let Qineq : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C Voc' :=
      { head := .ineqHead
        head_not_mem := by simp [Voc', Vocab.liftSplitHead]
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
        refine ⟨?_, hcov⟩
        by_contra hnf; exact hnot ⟨hcov, fun h => hnf h.1⟩
      · rintro ⟨hfv, hcov⟩
        exact ⟨hcov, fun h => h.2 ⟨hfv, hcov⟩⟩⟩
    have hineq_part : IsIneqPart Q_s Qineq := by
      refine ⟨fun a ha => ?_, fun x => ?_, ?_⟩
      · dsimp only [Qineq, ineqAtoms] at ha; split_ifs at ha with h
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · have hf := (List.mem_filter.mp ha).2
          cases a with
          | le _ _ => rfl
          | rel _ _ => simp at hf
      · rw [CQ.freeVars_eq, Qineq.headVars_eq_free]
        change x ∈ ineqBodyVars \ (ineqBodyVars \ (Qs0.freeVars.filter fun y =>
          ¬ Qs0.IsCoveredVar y)).toList.toFinset ↔ _
        simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList, Finset.mem_filter,
          hcov_eq, hQs_fv]
        constructor
        · rintro ⟨hxb, hnot⟩
          by_contra hnf; exact hnot ⟨hxb, hnf⟩
        · rintro ⟨hfv, hnc⟩
          exact ⟨hineq_sub x hfv hnc, fun h => h.2 ⟨hfv, hnc⟩⟩
      · by_cases hu : Q_s.uncoveredIneqs = []
        · right; refine ⟨hu, fun a ha => ?_⟩
          simp only [Qineq, ineqAtoms, hu, ↓reduceIte, List.mem_singleton] at ha
          exact ⟨0, ha⟩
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
            Vocab.liftSplitHead, CQ.atomSplitVoc_rels, Finset.mem_image,
              Finset.mem_filter,
            Finset.mem_univ]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨.atom i, ⟨i, hi, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
        consts := L.consts
        consts_nodup := L.consts_nodup
        consts_mem := L.consts_mem }
    have hQrel_noIneq : Qrel.HasNoIneq := fun a ha => (List.mem_filter.mp ha).2
    have hQrel_fc : Qrel.IsFreeConnex :=
      (prop_free_connex_equivalence Q_s Qrel hrel_part).mp
        (Qs0.liftSplitHead_isFreeConnex nRel nIneq (Q.atomSplit_isFreeConnex_iff.mpr hfc))
    have hrel_cdolin : CQEvalInCDOLIN ops L' Qrel :=
      prop_upper_bound_notIneq_for_semi_integral ops L' Qrel hQrel_noIneq hQrel_fc
    let redDb : Database K Voc → Database K Voc' :=
      fun db => (Q.atomSplitReduce db).liftSplitHead nRel nIneq
    have hred_size : ∀ db, (redDb db).size ≤ (Q.atoms.length + 1) * (db.size + 1) := by
      intro db
      have hcard_c : Voc'.consts.card = Voc.consts.card := rfl
      have hsum_le : (Voc'.rels.attach.sum fun s =>
          (splitHeadArity Q.atomSplitArity nRel nIneq s.1 + 1) *
            ((redDb db).relVal s.1 s.2).support.card) ≤
          Q.atoms.length * db.size := by
        have heach : ∀ s ∈ Voc'.rels.attach, (splitHeadArity Q.atomSplitArity nRel nIneq s.1 + 1) *
              ((redDb db).relVal s.1 s.2).support.card ≤ db.size := by
          intro ⟨s, hs⟩ _
          have hs_mem := (L'.rels_mem s).mpr hs
          rcases List.mem_map.mp hs_mem with ⟨i, hi, rfl⟩
          have hisrel : (Q.atoms[i]).isRel = true := (List.mem_filter.mp hi).2
          cases heq : Q.atoms[i] with
          | le _ _ => simp [heq, CQAtom.isRel_eq] at hisrel
          | rel r args =>
            have hr : r ∈ Voc.rels := by
              have := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt); rwa [heq] at this
            have har : splitHeadArity Q.atomSplitArity nRel nIneq (.orig (.atom i)) = arity r := by
              simp [splitHeadArity, CQ.atomSplitArity_atom, heq]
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
                rw [hval] at hd
                split_ifs at hd with hcond
                · exact hd
                · exact absurd rfl hd
              · intro d₁ _ d₂ _ hdeq
                funext j
                have := congrFun hdeq ⟨j.val, har ▸ j.isLt⟩
                simpa [finCast_apply] using this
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
                rw [← List.toFinset_card_of_nodup L'.rels_nodup]; congr 1; ext s
                simp [L'.rels_mem]
              rw [h1]; change (relIdxs.map _).length ≤ Q.atoms.length
              rw [List.length_map]
              exact le_trans (List.length_filter_le _ _) (by simp))
      have hcc : Voc.consts.card ≤ db.size := Nat.le_add_left _ _
      change (Voc'.rels.attach.sum fun s =>
        (splitHeadArity Q.atomSplitArity nRel nIneq s.1 + 1) *
          ((redDb db).relVal s.1 s.2).support.card) + Voc'.consts.card ≤
        (Q.atoms.length + 1) * (db.size + 1)
      rw [hcard_c]; nlinarith
    let maxAr : ℕ := L.rels.foldl (fun acc r => max acc (arity r)) 0
    let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
    let C_red := 3 * L.consts.length + relIdxs.length * (C_step + 12) + 5
    have hred_valid : (atomSplitReduceProg L Q relIdxs).Valid ops :=
      ⟨copyConstsProg_valid ops _ _, URAMStmt.seqList_valid ops fun s hs => by
        rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩
        dsimp only [atomSplitStepOf]
        cases Q.atoms[relIdxs[ri]] with
        | le _ _ => trivial
        | rel _ _ => exact filterRelProg_valid ops _ _ _ _ _ _ _ _ _ _⟩
    have hcomb := prodBox_combine_spec ops L L' rfl Q_s Qrel Qineq hrel_part hineq_part
      hrel_cdolin redDb (fun _ _ _ _ => rfl)
      (fun db => Qs0.liftSplitHead_isAtomConsistent nRel nIneq
        (Q.atomSplitReduce_isAtomConsistent db))
      (M_sz := Q.atoms.length + 1) (C_red := C_red) hred_size
      (atomSplitReduceProg L Q relIdxs) hred_valid
      (fun db σ hconsts hrels hhi hrg hkrg =>
        atomSplitReduceProg_exec ops L Q nRel nIneq L' rfl rfl db σ hconsts hrels hhi hrg hkrg)
      useNatCast hnc (fun h db => hbool h nRel nIneq Qineq (redDb db))
    rcases hcomb with ⟨A, C_p, C_d, hA⟩
    refine ⟨A, C_p, C_d, fun db σ_in henc => ?_⟩
    rcases hA db σ_in henc with ⟨σ₀, t_p, outs, hex, ht, htr, hnd, hmem⟩
    refine ⟨σ₀, t_p, outs, hex, ht, htr, hnd, fun p => (hmem p).trans ?_⟩
    have heq_set : (Qs0.liftSplitHead nRel nIneq).ansEnum
        ((Q.atomSplitReduce db).liftSplitHead nRel nIneq) = Q.ansEnum db := by
      rw [Qs0.liftSplitHead_ansEnum_eq, ← Q.atomSplit_ansEnum_eq]
    change p ∈ (Qs0.liftSplitHead nRel nIneq).ansEnum
      ((Q.atomSplitReduce db).liftSplitHead nRel nIneq) ↔ p ∈ Q.ansEnum db
    rw [heq_set]
    exact Iff.rfl

/-- **Theorem (`theo:free-connex-upper-bound`, Section 6.1 & Appendix B)**: Every free-connex CQ
`Q` (with arbitrary inequalities and self-joins) is in `CDoLin` over any commutative semiring `K`
with `[NoZeroDivisors K]` and `ops.allowNatCast = true` (in particular `URAMOps.standard K`). -/
public theorem theo_free_connex_upper_bound [NoZeroDivisors K]
    (ops : URAMOps K) (hnc : ops.allowNatCast = true) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (hfc : Q.IsFreeConnex) : CQEvalInCDOLIN ops L Q :=
  theo_free_connex_upper_bound_aux ops L Q hfc
    (fun honly => lem_ineq_part_in_cdolin ops hnc L Q honly)
    true (fun _ => hnc) (fun h => nomatch h)

/-- **Theorem (`theo:free-connex-upper-bound`, `BoolSemiring` variant)**: Every free-connex CQ `Q`
is in `CDoLin` over `BoolSemiring` under ANY `URAMOps BoolSemiring` (without `allowNatCast`). -/
public theorem theo_free_connex_upper_bound_bool
    (ops : URAMOps BoolSemiring) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (hfc : Q.IsFreeConnex) : CQEvalInCDOLIN ops L Q :=
  theo_free_connex_upper_bound_aux ops L Q hfc
    (fun honly => lem_ineq_part_in_cdolin_bool ops L Q honly)
    false (fun h => nomatch h) (fun _ _ _ Q' db' => Q'.ineqWeight_bool db')

end UnconditionalCQ
end
end Papers.arxiv_2310_04118
