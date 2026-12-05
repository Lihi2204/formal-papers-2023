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

public import Papers.arxiv_2310_04118.QHierarchicalUpper

import Mathlib.Tactic.Linarith

/-!
# Lifting Dynamic Maintainability from Relational Parts to CQs with Inequalities

Proves `prop_relational_maintain_implies_withIneq_maintain` (+ `_bool` variant):
self-join-free CQ maintainability lifts from `Qrel` to `Q`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## Lifting Maintainability from `Qrel` to `Q` -/

section RelToIneqMaintain

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

private theorem atomicReduceProg_exec
    (ops : URAMOps K) (L : VocLayout Voc) (Q : CQ arity C Voc)
    (huniq : ∀ r (args₁ args₂ : Fin (arity r) → Var),
      CQAtom.rel r args₁ ∈ Q.atoms → CQAtom.rel r args₂ ∈ Q.atoms → args₁ = args₂) :
    let shiftB := 10 + L.rels.length + 1
    let maxAr : ℕ := L.rels.foldl (fun acc r => max acc (arity r)) 0
    let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
    let C_red := 3 * L.consts.length + L.rels.length * (C_step + 12) + 5
    ∀ (db : Database K Voc) (σ : URAMState K),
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
      ∃ σ' t,
        URAMExec ops (atomicReduceProg L Q) σ σ' t ∧
        t ≤ C_red * (db.size + 1) ∧
        (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
        (∀ r > 6, σ'.nReg r = 0) ∧ (∀ r > 1, σ'.kReg r = 0) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a,
          σ'.nMem (b + shiftB) a = 0 ∧ σ'.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L.consts.length, σ'.nMem (1 + shiftB) ci.val =
          ((Q.atomicReduce db).constVal L.consts[ci]
            ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
        (∀ ri : Fin L.rels.length,
          let s := L.rels[ri]
          let hs : s ∈ Voc.rels := (L.rels_mem s).mp (List.getElem_mem _)
          ∃ ts : List (Fin (arity s) → ℕ+), ts.Nodup ∧
            (∀ d, d ∈ ts ↔ (Q.atomicReduce db).relVal s hs d ≠ 0) ∧
            σ'.nMem (2 + shiftB) ri.val = ts.length ∧
            ∀ t : Fin ts.length,
              σ'.kMem ((10 + ri.val) + shiftB) t.val = (Q.atomicReduce db).relVal s hs ts[t] ∧
              ∀ j : Fin (arity s),
                σ'.nMem ((10 + ri.val) + shiftB) (t.val * arity s + j.val) = (ts[t] j).val) := by
  classical
  intro shiftB maxAr C_step C_red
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
  intro db σ hconsts hrels hhi hrg hkrg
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
  have hloop : ∀ (ls : List (Fin L.rels.length)), ls.Nodup →
      ∀ τ : URAMState K,
        (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
        (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
        (∀ r > 6, τ.nReg r = 0) → (∀ r > 1, τ.kReg r = 0) →
        ∃ τ' t,
          URAMExec ops (URAMStmt.seqList (ls.map filterOf)) τ τ' t ∧
          t ≤ ls.length * ((C_step + 12) * (db.size + 1)) ∧
          (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
          (∀ b ≥ 10 + L.rels.length, ∀ a,
            τ'.nMem (b + shiftB) a = 0 ∧ τ'.kMem (b + shiftB) a = 0) ∧
          (∀ ci : Fin L.consts.length, τ'.nMem (1 + shiftB) ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
          (∀ r > 6, τ'.nReg r = 0) ∧ (∀ r > 1, τ'.kReg r = 0) ∧
          (∀ ri' : Fin L.rels.length, ri' ∉ ls →
            τ'.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
            τ'.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
            τ'.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
          (∀ ri' ∈ ls,
            let r := L.rels[ri']
            let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
            ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
              (∀ d, d ∈ ts ↔ (Q.atomicReduce db).relVal r hr d ≠ 0) ∧
              τ'.nMem (2 + shiftB) ri'.val = ts.length ∧
              ∀ t : Fin ts.length,
                τ'.kMem ((10 + ri'.val) + shiftB) t.val = (Q.atomicReduce db).relVal r hr ts[t] ∧
                ∀ j : Fin (arity r),
                  τ'.nMem ((10 + ri'.val) + shiftB) (t.val * arity r + j.val) =
                    (ts[t] j).val) := by
    intro ls; induction ls with
    | nil =>
      intro _ τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      exact ⟨τ, 0, .skip τ, by simp, hlt, hhi_τ, hc_τ, hrg_τ, hkr_τ,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩
    | cons ri rest ih =>
      intro hnd τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      rcases hrels ri with ⟨ts, hts_nd, hts_mem, hts_len, hts_tups⟩
      have hcnt_τ : τ.nMem 2 ri.val = ts.length := by rw [(hlt 2 (by omega)).1]; exact hts_len
      have htups_τ : ∀ t : Fin ts.length,
          τ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r),
            τ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val := fun t => by
        rw [(hlt (10 + ri.val) (by omega)).2, (hlt (10 + ri.val) (by omega)).1]
        exact hts_tups t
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
      rcases filterRelProg_exec ops (10 + ri.val) ((10 + ri.val) + shiftB) 2 (2 + shiftB)
          ri.val ri.val ar (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          false eqPairs ineqChecks hcnt_τ htups_τ with
        ⟨τ₁, t₁, hex₁, ht₁, hrg₁', hkr₁', hne_n₁, hne_k₁, hcd_o₁, hlen₁, htups₁⟩
      have hts_le_db : ts.length ≤ db.size := by
        have hcard : ts.length = (db.relVal r hr).support.card := by
          rw [← List.toFinset_card_of_nodup hts_nd]; congr 1; ext d
          simp only [List.mem_toFinset, Finsupp.mem_support_iff, hts_mem]; exact Iff.rfl
        have hterm : (arity r + 1) * (db.relVal r hr).support.card ≤ db.size := by
          rw [Database.size_eq]
          exact le_trans (Finset.single_le_sum (f := fun t : {t // t ∈ Voc.rels} =>
            (arity t.1 + 1) * (db.relVal t.1 t.2).support.card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)) (Nat.le_add_right _ _)
        have h1 : (db.relVal r hr).support.card ≤ (arity r + 1) * (db.relVal r hr).support.card :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      have heq_len : eqPairs.length ≤ maxAr * maxAr := by
        dsimp only [eqPairs]
        cases matching with
        | nil => exact Nat.zero_le _
        | cons args _ =>
          have h1 := List.length_filter_le
            (p := fun p : Fin ar × Fin ar => decide (args p.1 = args p.2))
            ((List.finRange ar).flatMap fun j₁ => (List.finRange ar).map fun j₂ => (j₁, j₂))
          have h2 : ((List.finRange ar).flatMap fun j₁ =>
              (List.finRange ar).map fun j₂ => (j₁, j₂)).length = ar * ar := by
            simp [List.length_flatMap, List.map_const']
          have h3 : ar ≤ maxAr := har_le ri
          exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul h3 h3)
      have hineq_len : ineqChecks.length ≤ maxAr * Q.atoms.length := by
        dsimp only [ineqChecks]
        cases matching with
        | nil => exact Nat.zero_le _
        | cons args _ =>
          have h1 : ((List.finRange ar).flatMap fun j => Q.atoms.filterMap fun a =>
              match a with
              | CQAtom.le x c => if x = args j then some (j, L.consts.idxOf c) else none
              | CQAtom.rel _ _ => none).length ≤ ar * Q.atoms.length := by
            rw [List.length_flatMap]
            have hle : ∀ j : Fin ar, (Q.atoms.filterMap fun a => match a with
                | CQAtom.le x c => if x = args j then some (j, L.consts.idxOf c) else none
                | CQAtom.rel _ _ => none).length ≤ Q.atoms.length := fun _ =>
              List.length_filterMap_le ..
            calc ((List.finRange ar).map _).sum
                ≤ ((List.finRange ar).map (fun _ => Q.atoms.length)).sum :=
                  List.sum_le_sum fun j _ => hle j
              _ = ar * Q.atoms.length := by simp [List.map_const']
          exact le_trans h1 (Nat.mul_le_mul_right _ (har_le ri))
      have ht₁_le : t₁ ≤ (C_step + 12) * (db.size + 1) := by
        have har_ri : ar ≤ maxAr := har_le ri
        have hc_le : 12 * eqPairs.length + 9 * ineqChecks.length + 10 * ar + 20 ≤ C_step := by
          dsimp only [C_step]; omega
        nlinarith
      have hpred_iff : ∀ d : Fin ar → ℕ+,
          ((!decide (∀ p ∈ eqPairs, d p.1 = d p.2)) ||
            decide (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2)) = true ↔
          (∀ (args : Fin ar → Var), CQAtom.rel r args ∈ Q.atoms → TupleMatchesVars d args →
            ∀ (j : Fin ar) (c : ConstSym C) (hc : c ∈ Voc.consts),
              CQAtom.le (args j) c ∈ Q.atoms → d j ≤ db.constVal c hc) := by
        intro d
        have hmem1 : ∀ c (hc : c ∈ Voc.consts),
            τ.nMem 1 (L.consts.idxOf c) = (db.constVal c hc).val := fun c hc => by
          have hcL : c ∈ L.consts := (L.consts_mem c).mpr hc
          have hlt_c : L.consts.idxOf c < L.consts.length := List.idxOf_lt_length_of_mem hcL
          rw [(hlt 1 (by omega)).1]
          have hget := hconsts ⟨L.consts.idxOf c, hlt_c⟩
          have hc_eq : L.consts[L.consts.idxOf c]'hlt_c = c := List.getElem_idxOf hlt_c
          have hconv : ∀ (c' : ConstSym C) (hc' : c' ∈ Voc.consts), c' = c →
              (db.constVal c' hc').val = (db.constVal c hc).val := by rintro _ _ rfl; rfl
          exact hget.trans (hconv _ _ hc_eq)
        cases hm : matching with
        | nil =>
          simp only [eqPairs, ineqChecks, hm, List.not_mem_nil, IsEmpty.forall_iff,
            implies_true, decide_true, Bool.not_true, Bool.false_or, true_iff]
          intro args hargs
          exfalso
          have hmem : args ∈ matching := List.mem_filterMap.mpr
            ⟨CQAtom.rel r args, hargs, by simp only [↓reduceDIte, Option.some.injEq]; funext j; rfl⟩
          rw [hm] at hmem; cases hmem
        | cons args₀ rest =>
          have hargs₀_in : CQAtom.rel r args₀ ∈ Q.atoms := by
            have hm0 : args₀ ∈ matching := hm ▸ List.mem_cons_self
            rcases List.mem_filterMap.mp hm0 with ⟨a, haQ, hsome⟩
            cases a with
            | le _ _ => simp at hsome
            | rel s sargs =>
              by_cases hsr : s = r
              · subst hsr; simp only [↓reduceDIte, Option.some.injEq] at hsome
                have : sargs = args₀ := by funext j; simpa [finCast_apply] using congrFun hsome j
                rwa [← this]
              · simp [hsr] at hsome
          simp only [eqPairs, ineqChecks, hm, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq]
          rw [← imp_iff_not_or]
          constructor
          · intro himp args hargs htm j c hc hle
            have heq_a : args = args₀ := huniq r args args₀ hargs hargs₀_in
            subst heq_a
            have heq_ok : ∀ p ∈ (((List.finRange ar).flatMap fun j₁ =>
                (List.finRange ar).map fun j₂ => (j₁, j₂)).filter fun p =>
                  decide (args p.1 = args p.2)), d p.1 = d p.2 := fun ⟨a, b⟩ hp =>
              htm a b (of_decide_eq_true (List.mem_filter.mp hp).2)
            have hval := himp heq_ok (j, L.consts.idxOf c) (List.mem_flatMap.mpr
              ⟨j, List.mem_finRange _, List.mem_filterMap.mpr ⟨.le (args j) c, hle, by simp⟩⟩)
            rw [hmem1 c hc] at hval; exact hval
          · intro hall heq_ok ⟨a, ci⟩ hp
            have htm : TupleMatchesVars d args₀ := fun j₁ j₂ hj =>
              heq_ok (j₁, j₂) (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
                List.mem_map.mpr ⟨j₂, List.mem_finRange _, rfl⟩⟩, decide_eq_true hj⟩)
            rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
            rcases List.mem_filterMap.mp ha with ⟨at', haQ, hsome⟩
            cases at' with
            | rel _ _ => simp at hsome
            | le x c =>
              by_cases hx : x = args₀ j
              · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                rcases hsome with ⟨rfl, rfl⟩
                have hc : c ∈ Voc.consts := Q.atoms_overVoc _ haQ
                rw [hmem1 c hc]; exact hall args₀ hargs₀_in htm j c hc (hx ▸ haQ)
              · simp [hx] at hsome
      let pred : (Fin ar → ℕ+) → Bool := fun d =>
        (!decide (∀ p ∈ eqPairs, d p.1 = d p.2)) ||
          decide (∀ p ∈ ineqChecks, (d p.1).val ≤ τ.nMem 1 p.2)
      let ts' := ts.filter pred
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen₁ htups₁
      have hri_spec : ∃ ts' : List (Fin ar → ℕ+), ts'.Nodup ∧
          (∀ d, d ∈ ts' ↔ (Q.atomicReduce db).relVal r hr d ≠ 0) ∧
          τ₁.nMem (2 + shiftB) ri.val = ts'.length ∧
          ∀ t : Fin ts'.length,
            τ₁.kMem ((10 + ri.val) + shiftB) t.val = (Q.atomicReduce db).relVal r hr ts'[t] ∧
            ∀ j : Fin ar,
              τ₁.nMem ((10 + ri.val) + shiftB) (t.val * ar + j.val) = (ts'[t] j).val := by
        refine ⟨ts', hts_nd.filter _, fun d => ?_, hlen₁, fun t => ⟨?_, (htups₁ t).2⟩⟩
        · dsimp only [ts']
          rw [List.mem_filter, hts_mem, hpred_iff]
          simp only [CQ.atomicReduce_eq]
          split_ifs with hcond
          · exact ⟨fun h => h.1, fun h => ⟨h, hcond⟩⟩
          · exact ⟨fun h => absurd h.2 hcond, fun h => absurd rfl h⟩
        · have hcond : ∀ (args : Fin ar → Var), CQAtom.rel r args ∈ Q.atoms →
              TupleMatchesVars ts'[t] args →
              ∀ (j : Fin ar) (c : ConstSym C) (hc : c ∈ Voc.consts),
                CQAtom.le (args j) c ∈ Q.atoms → ts'[t] j ≤ db.constVal c hc :=
            (hpred_iff ts'[t]).mp (List.mem_filter.mp (List.getElem_mem t.isLt)).2
          rw [(htups₁ t).1, CQ.atomicReduce_eq, ite_eq_left hcond]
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
    hhi', hc', fun ri => hspec' ri (List.mem_finRange ri)⟩

private theorem prop_relational_maintain_implies_withIneq_maintain_aux [NoZeroDivisors K]
    (ops : URAMOps K) (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q Qrel Qineq : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_maint : CQMaintainable ops L maxRelAr hmax Qrel)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false →
      ∀ db : Database K Voc, Qineq.ineqWeight (Q.atomicReduce db) = 1) :
    CQMaintainable ops L maxRelAr hmax Q := by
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
  let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
  let C_red := 3 * L.consts.length + L.rels.length * (C_step + 12) + 5
  -- Forwarding rule for each relation `r ∈ L.rels`
  let mkRule : Fin L.rels.length → UpdFwdRule Voc Voc := fun ri =>
    let r := L.rels[ri]
    let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem ri.isLt)
    let matching : List (Fin (arity r) → Var) := Q.atoms.filterMap fun a =>
      match a with
      | .rel s args =>
        if h : s = r then some (finCast (congrArg arity h.symm) args) else none
      | .le _ _ => none
    let eqPairs : List (Fin (arity r) × Fin (arity r)) :=
      match matching with
      | [] => []
      | args :: _ =>
        ((List.finRange (arity r)).flatMap fun j₁ =>
          (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter fun p =>
            decide (args p.1 = args p.2)
    let ineqChecks : List (Fin (arity r) × ConstSym C) :=
      match matching with
      | [] => []
      | args :: _ =>
        (List.finRange (arity r)).flatMap fun j =>
          Q.atoms.filterMap fun a =>
            match a with
            | .le x c => if x = args j then some (j, c) else none
            | .rel _ _ => none
    { srcRel := r, srcMem := hr, dstRel := r, dstMem := hr, arityEq := rfl, mode := false,
      eqPairs := eqPairs, ineqChecks := ineqChecks,
      ineqConstsMem := by
        intro p hp; dsimp only [ineqChecks] at hp
        cases hm : matching with
        | nil => simp [hm] at hp
        | cons args rest =>
          rw [hm] at hp
          rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
          rcases List.mem_filterMap.mp ha with ⟨a, haQ, hsome⟩
          cases a with
          | rel _ _ => simp at hsome
          | le x c =>
            by_cases hx : x = args j
            · simp only [hx, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
              exact Q.atoms_overVoc _ haQ
            · simp [hx] at hsome }
  let rules : List (UpdFwdRule Voc Voc) := (List.finRange L.rels.length).map mkRule
  have hrules_nd : (rules.map UpdFwdRule.dstRel).Nodup := by
    have heq : rules.map UpdFwdRule.dstRel = L.rels := by
      dsimp only [rules]; rw [List.map_map]
      exact List.ext_getElem (by simp) fun i h1 h2 => by simp [mkRule]
    rw [heq]; exact L.rels_nodup
  have hrules_eq : ∀ (db : Database K Voc) (u : Database.Update K Voc),
      rules.foldl (fun acc rule => rule.applyTo db acc u) (Q.atomicReduce db) =
        Q.atomicReduce (db.applyUpdate u) := by
    intro db u
    rcases foldl_applyTo_spec rules hrules_nd db (Q.atomicReduce db) u with ⟨hc_f, _, hmem_f⟩
    apply Database.ext
    · funext c hc; rw [hc_f c hc]; cases u <;> rfl
    · funext r hr
      have hr_mem : r ∈ L.rels := (L.rels_mem r).mpr hr
      let ri : Fin L.rels.length := ⟨L.rels.idxOf r, List.idxOf_lt_length_of_mem hr_mem⟩
      have hri_eq : L.rels[ri] = r := List.getElem_idxOf ri.isLt
      let rule := mkRule ri
      have hrule_in : rule ∈ rules := List.mem_map.mpr ⟨ri, List.mem_finRange ri, rfl⟩
      have hdst_eq : rule.dstRel = r := hri_eq
      have hf_at : (rules.foldl (fun acc s => s.applyTo db acc u) (Q.atomicReduce db)).relVal r hr =
          (rule.applyTo db (Q.atomicReduce db) u).relVal r hr := by
        have hgen : ∀ (s : R) (hs : s ∈ Voc.rels), rule.dstRel = s →
            (rules.foldl (fun acc rl => rl.applyTo db acc u) (Q.atomicReduce db)).relVal s hs =
              (rule.applyTo db (Q.atomicReduce db) u).relVal s hs := by
          rintro _ hs rfl; exact hmem_f rule hrule_in hs
        exact hgen r hr hdst_eq
      rw [hf_at]
      -- Characterize `rule.evalPred db₀`
      have hpred_iff : ∀ (db₀ : Database K Voc) (d : Fin (arity r) → ℕ+),
          rule.evalPred db₀ (finCast (congrArg arity hri_eq) d) = true ↔
            (∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
              TupleMatchesVars d args →
              ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                CQAtom.le (args j) c ∈ Q.atoms → d j ≤ db₀.constVal c hc) := by
        intro db₀ d
        have hgen : ∀ (r' : R) (hr' : r' ∈ Voc.rels) (heq : r' = r)
            (d' : Fin (arity r') → ℕ+) (_ : d' = finCast (congrArg arity heq) d)
            (matching : List (Fin (arity r') → Var)),
            matching = (Q.atoms.filterMap fun a => match a with
              | .rel s args =>
                if h : s = r' then some (finCast (congrArg arity h.symm) args) else none
              | .le _ _ => none) →
            let eqP : List (Fin (arity r') × Fin (arity r')) := match matching with
              | [] => []
              | args :: _ => ((List.finRange (arity r')).flatMap fun j₁ =>
                  (List.finRange (arity r')).map fun j₂ => (j₁, j₂)).filter fun p =>
                    decide (args p.1 = args p.2)
            let ineqC : List (Fin (arity r') × ConstSym C) := match matching with
              | [] => []
              | args :: _ => (List.finRange (arity r')).flatMap fun j =>
                  Q.atoms.filterMap fun a => match a with
                    | CQAtom.le x c => if x = args j then some (j, c) else none
                    | CQAtom.rel _ _ => none
            ((!decide (∀ p ∈ eqP, d' p.1 = d' p.2)) ||
              decide (∀ p ∈ ineqC, ∀ hc : p.2 ∈ Voc.consts, d' p.1 ≤ db₀.constVal p.2 hc)) = true ↔
            (∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
              TupleMatchesVars d args →
              ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                CQAtom.le (args j) c ∈ Q.atoms → d j ≤ db₀.constVal c hc) := by
          rintro r' hr' heq d' hd' matching hm
          subst r'
          have hd_eq : d' = d := hd'.trans (funext fun _ => rfl)
          subst hd_eq
          cases hm' : matching with
          | nil =>
            simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, decide_true,
              Bool.not_true, Bool.false_or, true_iff]
            intro args hargs
            exfalso
            have hmem : args ∈ matching := by
              rw [hm]; exact List.mem_filterMap.mpr
                ⟨.rel r args, hargs, by simp only [↓reduceDIte, Option.some.injEq]; funext j; rfl⟩
            rw [hm'] at hmem; cases hmem
          | cons args₀ rest =>
            have hargs₀_in : CQAtom.rel r args₀ ∈ Q.atoms := by
              have hm0 : args₀ ∈ matching := hm' ▸ List.mem_cons_self
              rw [hm] at hm0
              rcases List.mem_filterMap.mp hm0 with ⟨a, haQ, hsome⟩
              cases a with
              | le _ _ => simp at hsome
              | rel s sargs =>
                by_cases hsr : s = r
                · subst hsr; simp only [↓reduceDIte, Option.some.injEq] at hsome
                  have : sargs = args₀ := by funext j; simpa [finCast_apply] using congrFun hsome j
                  rwa [← this]
                · simp [hsr] at hsome
            dsimp only
            rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
              ← imp_iff_not_or]
            constructor
            · intro himp args hargs htm j c hc hle
              have heq_a : args = args₀ := huniq r args args₀ hargs hargs₀_in
              subst heq_a
              have heq_ok : ∀ p ∈ (((List.finRange (arity r)).flatMap fun j₁ =>
                  (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter fun p =>
                    decide (args p.1 = args p.2)), d' p.1 = d' p.2 := fun ⟨a, b⟩ hp =>
                htm a b (of_decide_eq_true (List.mem_filter.mp hp).2)
              exact himp heq_ok (j, c) (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
                List.mem_filterMap.mpr ⟨.le (args j) c, hle, by simp⟩⟩) hc
            · intro hall heq_ok ⟨a, c⟩ hp hc
              have htm : TupleMatchesVars d' args₀ := fun j₁ j₂ hj =>
                heq_ok (j₁, j₂) (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
                  List.mem_map.mpr ⟨j₂, List.mem_finRange _, rfl⟩⟩, decide_eq_true hj⟩)
              rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
              rcases List.mem_filterMap.mp ha with ⟨at', haQ, hsome⟩
              cases at' with
              | rel _ _ => simp at hsome
              | le x c' =>
                by_cases hx : x = args₀ j
                · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                  rcases hsome with ⟨rfl, rfl⟩
                  exact hall args₀ hargs₀_in htm j c' hc (hx ▸ haQ)
                · simp [hx] at hsome
        rw [UpdFwdRule.evalPred_eq]
        dsimp only [rule, mkRule]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        have h := hgen L.rels[ri] (hri_eq ▸ hr) hri_eq _ rfl _ rfl
        simp only [Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at h
        exact h
      ext d
      cases u with
      | insert r₀ hr₀ t₀ k =>
        have happly_at : ∀ (rl : UpdFwdRule Voc Voc) (hsr : rl.srcRel = r), rl.dstRel = r →
            (∀ t, rl.evalPred db (finCast (congrArg arity hsr) t) = true ↔
              (∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
                TupleMatchesVars t args →
                ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                  CQAtom.le (args j) c ∈ Q.atoms → t j ≤ db.constVal c hc)) →
            (rl.applyTo db (Q.atomicReduce db) (.insert r₀ hr₀ t₀ k)).relVal r hr d =
              (Q.atomicReduce (db.applyUpdate (.insert r₀ hr₀ t₀ k))).relVal r hr d := by
          intro rl hsr hdr hpr
          rcases rl with ⟨sr, hsm, dr, hdm, hae, md, eqP, ineqC, hic⟩
          dsimp only at hsr hdr hpr
          subst sr; subst dr
          simp only [UpdFwdRule.applyTo_insert]
          by_cases hrr : r₀ = r
          · subst hrr
            simp only [↓reduceDIte]
            by_cases hcond : ∀ (args : Fin (arity r₀) → Var), CQAtom.rel r₀ args ∈ Q.atoms →
                TupleMatchesVars t₀ args →
                ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                  CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc
            · simp only [(hpr t₀).mpr hcond, ↓reduceIte, Database.applyUpdate_eq, ↓reduceDIte,
                Finsupp.add_apply, Finsupp.single_apply, CQ.atomicReduce_eq]
              have hfc : ∀ (h₁ h₂ : arity r₀ = arity r₀),
                  finCast h₁ (finCast h₂ t₀) = t₀ := fun _ _ => by funext j; rfl
              rw [hfc]
              by_cases hdt : t₀ = d
              · subst hdt; rw [ite_eq_left rfl, ite_eq_left hcond, ite_eq_left hcond]
              · simp [hdt]
            · rw [ite_eq_right (fun h => absurd ((hpr t₀).mp h) hcond)]
              simp only [CQ.atomicReduce_eq, Database.applyUpdate_eq,
                ↓reduceDIte,
                Finsupp.add_apply, Finsupp.single_apply]
              split_ifs with hcd htd
              · exact absurd (htd ▸ hcd) hcond
              · simp
              · rfl
          · rw [dite_eq_right hrr]
            simp only [CQ.atomicReduce_eq, Database.applyUpdate_eq,
              Ne.symm hrr, ↓reduceDIte]
        exact happly_at rule hri_eq hri_eq (fun t => hpred_iff db t)
      | delete r₀ hr₀ t₀ =>
        have happly_at : ∀ (rl : UpdFwdRule Voc Voc) (hsr : rl.srcRel = r), rl.dstRel = r →
            (∀ t, rl.evalPred db (finCast (congrArg arity hsr) t) = true ↔
              (∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
                TupleMatchesVars t args →
                ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                  CQAtom.le (args j) c ∈ Q.atoms → t j ≤ db.constVal c hc)) →
            (rl.applyTo db (Q.atomicReduce db) (.delete r₀ hr₀ t₀)).relVal r hr d =
              (Q.atomicReduce (db.applyUpdate (.delete r₀ hr₀ t₀))).relVal r hr d := by
          intro rl hsr hdr hpr
          rcases rl with ⟨sr, hsm, dr, hdm, hae, md, eqP, ineqC, hic⟩
          dsimp only at hsr hdr hpr
          subst sr; subst dr
          simp only [UpdFwdRule.applyTo_delete]
          by_cases hrr : r₀ = r
          · subst hrr
            simp only [↓reduceDIte]
            by_cases hcond : ∀ (args : Fin (arity r₀) → Var), CQAtom.rel r₀ args ∈ Q.atoms →
                TupleMatchesVars t₀ args →
                ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                  CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc
            · simp only [(hpr t₀).mpr hcond, ↓reduceIte, Database.applyUpdate_eq, ↓reduceDIte,
                Finsupp.erase_apply, CQ.atomicReduce_eq]
              have hfc : ∀ (h₁ h₂ : arity r₀ = arity r₀),
                  finCast h₁ (finCast h₂ t₀) = t₀ := fun _ _ => by funext j; rfl
              rw [hfc]
              by_cases hdt : d = t₀
              · subst hdt; simp
              · simp [hdt]
            · rw [ite_eq_right (fun h => absurd ((hpr t₀).mp h) hcond)]
              simp only [CQ.atomicReduce_eq, Database.applyUpdate_eq,
                ↓reduceDIte,
                Finsupp.erase_apply]
              split_ifs with hcd htd
              · exact absurd (htd ▸ hcd) hcond
              · rfl
              · rfl
          · rw [dite_eq_right hrr]
            simp only [CQ.atomicReduce_eq, Database.applyUpdate_eq,
              Ne.symm hrr, ↓reduceDIte]
        exact happly_at rule hri_eq hri_eq (fun t => hpred_iff db t)
  have hred_exec := atomicReduceProg_exec ops L Q huniq
  have hcomb := prodBox_dyn_combine_spec ops L L rfl hmax hmax Q Qrel Qineq
    hrel hineq hrel_maint Q.atomicReduce (fun _ _ _ _ => rfl) (atomicReduce_isAtomConsistent Q)
    (M_sz := 1) (C_red := C_red) (fun db => by have := atomicReduce_size_le Q db; omega)
    (atomicReduceProg L Q) hred_valid hred_exec rules hrules_eq useNatCast hnc hbool
  rcases hcomb with ⟨A, C_p, C_u, C_d, Inv, hp, hu, he, hpres⟩
  refine ⟨A, C_p, C_u, C_d, Inv, hp, hu, fun db σ hvd hinv => ?_, hpres⟩
  rcases he db σ hvd hinv with ⟨σ_e, t_i, outs, hex, ht, htr, hnd, hmem⟩
  exact ⟨σ_e, t_i, outs, hex, ht, htr, hnd, fun p =>
    (hmem p).trans (by rw [claim_equal_after_reduction Q hsjf db])⟩

/-- **Proposition (`prop:relational-maintain-implies-withIneq-maintain`, Sec. 6.2 & App. C)**:
For any self-join-free CQ `Q` with relational/inequality split `(Qrel, Qineq)` over any
`[NoZeroDivisors K]` with `ops.allowNatCast = true`, if `Qrel` is `CQMaintainable` then `Q` is
`CQMaintainable`. -/
public theorem prop_relational_maintain_implies_withIneq_maintain [NoZeroDivisors K]
    (ops : URAMOps K) (hnc : ops.allowNatCast = true) (L : VocLayout Voc)
    {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q Qrel Qineq : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_maint : CQMaintainable ops L maxRelAr hmax Qrel) :
    CQMaintainable ops L maxRelAr hmax Q :=
  prop_relational_maintain_implies_withIneq_maintain_aux ops L hmax Q Qrel Qineq hsjf hrel hineq
    hrel_maint true (fun _ => hnc) (fun h => nomatch h)

/-- **Proposition (`prop:relational-maintain-implies-withIneq-maintain`, `BoolSemiring` variant)**:
For any self-join-free CQ `Q` with split `(Qrel, Qineq)` over `BoolSemiring` (under ANY `ops`),
if `Qrel` is `CQMaintainable` then `Q` is `CQMaintainable`. -/
public theorem prop_relational_maintain_implies_withIneq_maintain_bool
    (ops : URAMOps BoolSemiring) (L : VocLayout Voc)
    {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q Qrel Qineq : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (hrel_maint : CQMaintainable ops L maxRelAr hmax Qrel) :
    CQMaintainable ops L maxRelAr hmax Q :=
  prop_relational_maintain_implies_withIneq_maintain_aux ops L hmax Q Qrel Qineq hsjf hrel hineq
    hrel_maint false (fun h => nomatch h) (fun _ db => Qineq.ineqWeight_bool (Q.atomicReduce db))

end RelToIneqMaintain

end

end Papers.arxiv_2310_04118
