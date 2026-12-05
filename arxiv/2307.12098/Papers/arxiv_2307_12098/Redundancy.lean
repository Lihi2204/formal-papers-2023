module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Rebola-Pardo, "Even shorter proofs
   without new variables", arXiv:2307.12098, https://arxiv.org/abs/2307.12098. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12098.Syntax
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Interference-Based Redundancy Notions and Proof Systems

This module formalizes Sections 2.1 (`ssc:interference`) and 2.2 of Adrián Rebola-Pardo,
*Even shorter proofs without new variables* (`arXiv:2307.12098`, `main.tex:330-496`),
including RUP clauses, subsumption-merge chains (Figure 1, `fig:smchain`), RAT/PR/SR redundancy
(Definition 1, `def:redundancy`), the Buss–Thapen characterization (`main.tex:438-443`),
Theorem 1 (`main.tex:428-436`), and DRAT/DPR/DSR proof systems.

## Main definitions

* `Papers.arxiv_2307_12098.IsRUP`: reverse unit propagation redundancy.
* `Papers.arxiv_2307_12098.SubsumptionMergeChain`: subsumption-merge chains (Figure 1).
* `Papers.arxiv_2307_12098.checkRUP`: computable, sound-and-complete RUP decision procedure.
* `Papers.arxiv_2307_12098.IsRAT`, `IsPR`, `IsSR`: RAT, PR, and SR redundancy
  (Definition 1 and `main.tex:438-443`), plus literal `IsPRLiteral`/`IsSRLiteral` variants.
* `Papers.arxiv_2307_12098.DSRStep`, `DSRProof`, `DSRRefutation`: DSR proof system.

## Main results

* `Papers.arxiv_2307_12098.isRUP_iff_smChain`: Figure 1 equivalence between RUP and
  subsumption-merge chains.
* `Papers.arxiv_2307_12098.checkRUP_eq_true_iff`: soundness and completeness of `checkRUP`.
* `Papers.arxiv_2307_12098.isRUP_iff_nil_mem_unitPropagate`: bridge to upstream
  `Cslib.Logic.PL.CNF.unitPropagate`.
* `Papers.arxiv_2307_12098.isSR_iff_reduct_rup`: Buss–Thapen Lemma 5 equivalence
  (`main.tex:438-443`).
* `Papers.arxiv_2307_12098.satEquiv_insert_of_redundancy`: Theorem 1 (`main.tex:428-436`).
* `Papers.arxiv_2307_12098.not_isSRLiteral_of_isSR_counterexample` and
  `not_isPRLiteral_of_isRAT_counterexample`: witnesses separating literal `main.tex:412-417`
  from the Buss–Thapen characterization at `main.tex:439-443`.
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Reverse Unit Propagation (RUP) and Subsumption-Merge Chains (`main.tex:341-398`) -/

/-- A clause `C` is a *RUP clause* over a CNF formula `F` whenever unit propagation on `F`
starting from the assumption literals `C̄` derives a conflict (`main.tex:342-344`). -/
inductive IsRUP [DecidableEq V] (F : CNFFormula V) : Clause V → Prop
  /-- Conflict: some clause `E ∈ F` is already falsified by `C̄` (i.e. `E ⊆ C`). -/
  | subsumed {E C : Clause V} (hE : E ∈ F) (hEC : E ⊆ C) : IsRUP F C
  /-- Unit propagation step: `E ∈ F` becomes unit `l̄` under `C̄`, forcing `l̄` true (equivalently
  adding `l` to the assumed-false clause `C`). -/
  | unitProp {E C : Clause V} (l : Literal V) (hE : E ∈ F)
      (hnl : Std.Sat.Literal.negate l ∈ E)
      (hl : l ∉ C) (hnlC : Std.Sat.Literal.negate l ∉ C)
      (hrest : E.erase (Std.Sat.Literal.negate l) ⊆ C)
      (hnext : IsRUP F (C.insert l hnlC)) : IsRUP F C

/-- A *subsumption-merge chain* deriving a clause from `F` (Figure 1, `fig:smchain`,
`main.tex:356-398`): starts with a subsumption inference (`sub`) and follows with self-subsuming
resolution steps (`res`). -/
inductive SubsumptionMergeChain [DecidableEq V] (F : CNFFormula V) : Clause V → Prop
  /-- Subsumption rule `sub`: `E₀ ∈ F` with `E₀ ⊆ A₀`. -/
  | sub {E₀ A₀ : Clause V} (hE₀ : E₀ ∈ F) (hsub : E₀ ⊆ A₀) :
      SubsumptionMergeChain F A₀
  /-- Self-subsuming resolution `res`: resolve `A` and `E ∈ F` on `l ∈ A`, `l̄ ∈ E` where
  `E \ {l̄} ⊆ A`, deriving `(A \ {l}) ∪ (E \ {l̄}) = A \ {l}`. -/
  | res {A E : Clause V} (l : Literal V)
      (hA : SubsumptionMergeChain F A) (hE : E ∈ F)
      (hl : l ∈ A) (hnl : Std.Sat.Literal.negate l ∈ E)
      (hss : E.erase (Std.Sat.Literal.negate l) ⊆ A) :
      SubsumptionMergeChain F (A.erase l)

/-- In a self-subsuming resolution step, `(A \ {l}) ∪ (E \ {l̄}) = A \ {l}` (`main.tex:359-361`). -/
theorem selfSubsuming_resolvent_eq_erase [DecidableEq V] {A E : Clause V} {l : Literal V}
    (hnl : Std.Sat.Literal.negate l ∈ E) (hss : E.erase (Std.Sat.Literal.negate l) ⊆ A) :
    (A.erase l).lits ∪ (E.erase (Std.Sat.Literal.negate l)).lits = (A.erase l).lits := by
  have hlnotE : l ∉ E := fun hlE => by
    have h := E.notTaut l hlE hnl
    exact h
  rw [Finset.union_eq_left]
  intro m hm
  rw [Clause.lits_erase, Finset.mem_erase]
  refine ⟨fun hml => hlnotE (hml ▸ (Clause.mem_erase.mp hm).2), hss hm⟩

/-- **Figure 1 characterization (`main.tex:347-348, 361-362`)**:
A clause `C` is a RUP clause over `F` iff `C` can be derived from `F` by a subsumption-merge
chain. -/
theorem isRUP_iff_smChain [DecidableEq V] {F : CNFFormula V} {C : Clause V} :
    IsRUP F C ↔ SubsumptionMergeChain F C := by
  constructor
  · intro h
    induction h with
    | subsumed hE hEC => exact .sub hE hEC
    | @unitProp E C l hE hnl hl hnlC hrest _ ih =>
      have hres := SubsumptionMergeChain.res l ih hE (by simp) hnl (fun m hm => by
        simp only [Clause.lits_insert, Finset.mem_insert]
        exact Or.inr (hrest hm))
      have heq : (C.insert l hnlC).erase l = C := by
        ext m
        change m ∈ (C.insert l hnlC).erase l ↔ m ∈ C
        simp only [Clause.mem_erase, Clause.mem_insert]
        exact ⟨fun ⟨hne, hm⟩ => hm.resolve_left hne,
          fun hm => ⟨fun hml => hl (hml ▸ hm), Or.inr hm⟩⟩
      rwa [heq] at hres
  · intro h
    induction h with
    | sub hE₀ hsub => exact .subsumed hE₀ hsub
    | @res A E l _ hE hl hnl hss ih =>
      have hlnotE : l ∉ E := fun hlE => E.notTaut l hlE hnl
      have hnlA : Std.Sat.Literal.negate l ∉ A := A.notTaut l hl
      have hnlErase : Std.Sat.Literal.negate l ∉ A.erase l := fun hm =>
        hnlA (Clause.mem_erase.mp hm).2
      have hlErase : l ∉ A.erase l := fun hm => (Clause.mem_erase.mp hm).1 rfl
      have hrest : E.erase (Std.Sat.Literal.negate l) ⊆ A.erase l := by
        intro m hm
        change m ∈ A.erase l
        rw [Clause.mem_erase]
        exact ⟨fun hml => hlnotE (hml ▸ (Clause.mem_erase.mp hm).2), hss hm⟩
      have hins : (A.erase l).insert l hnlErase = A := by
        ext m
        change m ∈ (A.erase l).insert l hnlErase ↔ m ∈ A
        simp only [Clause.mem_insert, Clause.mem_erase]
        by_cases hml : m = l
        · subst hml; simp [hl]
        · simp [hml]
      refine .unitProp l hE hnl hlErase hnlErase hrest ?_
      rwa [hins]

/-- RUP is monotone in the formula: adding clauses preserves RUP redundancy. -/
theorem IsRUP.mono_formula [DecidableEq V] {F G : CNFFormula V} {C : Clause V}
    (hFG : F ⊆ G) (h : IsRUP F C) : IsRUP G C := by
  induction h with
  | subsumed hE hEC => exact .subsumed (hFG hE) hEC
  | unitProp l hE hnl hl hnlC hrest _ ih =>
    exact .unitProp l (hFG hE) hnl hl hnlC hrest ih

/-- RUP is monotone in the clause: weakening a RUP clause preserves RUP redundancy. -/
theorem IsRUP.mono_clause [DecidableEq V] {F : CNFFormula V} {C D : Clause V}
    (hCD : C ⊆ D) (h : IsRUP F C) : IsRUP F D := by
  induction h generalizing D with
  | subsumed hE hEC => exact .subsumed hE (Finset.Subset.trans hEC hCD)
  | @unitProp E C l hE hnl hl hnlC hrest _ ih =>
    by_cases hnlD : Std.Sat.Literal.negate l ∈ D
    · refine .subsumed hE fun m hm => ?_
      by_cases hmeq : m = Std.Sat.Literal.negate l
      · exact hmeq ▸ hnlD
      · exact hCD (hrest (Clause.mem_erase.mpr ⟨hmeq, hm⟩))
    · by_cases hlD : l ∈ D
      · refine ih fun m hm => ?_
        rcases Finset.mem_insert.mp hm with hml | hmC
        · exact hml ▸ hlD
        · exact hCD hmC
      · refine .unitProp l hE hnl hlD hnlD (Finset.Subset.trans hrest hCD) (ih fun m hm => ?_)
        rcases Finset.mem_insert.mp hm with hml | hmC
        · exact hml ▸ Finset.mem_insert_self l D.lits
        · exact Finset.mem_insert_of_mem (hCD hmC)

/-- **Soundness of RUP (`main.tex:344`)**: if `C` is a RUP clause over `F`, then `F ⊨ C`. -/
theorem entails_of_isRUP [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (h : IsRUP F C) : F.EntailsClause C := by
  intro I hI
  induction h with
  | subsumed hE hEC => exact (hI _ hE).mono hEC
  | @unitProp E C l hE hnl hl hnlC hrest _ ih =>
    obtain ⟨m, hm, hmI⟩ := ih
    rcases Finset.mem_insert.mp hm with hml | hmC
    · subst hml
      obtain ⟨k, hkE, hkI⟩ := hI E hE
      have hk_ne : k ≠ Std.Sat.Literal.negate m := by
        intro hkeq
        subst hkeq
        rw [Literal.eval_negate, hmI] at hkI
        simp at hkI
      exact ⟨k, hrest (Clause.mem_erase.mpr ⟨hk_ne, hkE⟩), hkI⟩
    · exact ⟨m, hmC, hmI⟩

/-! ### Unit-Closed Invariants and Computable RUP Decision Procedure -/

/-- A clause `S` is *unit-closed* for `F` if `F` has neither a clause subsumed by `S` nor a
clause becoming unit under `S̄`. -/
@[expose] def IsUnitClosed [DecidableEq V] (F : CNFFormula V) (S : Clause V) : Prop :=
  (∀ E ∈ F, ¬ E ⊆ S) ∧
  (∀ E ∈ F, ∀ l : Literal V, Std.Sat.Literal.negate l ∈ E →
    l ∉ S → Std.Sat.Literal.negate l ∉ S → ¬ E.erase (Std.Sat.Literal.negate l) ⊆ S)

/-- If `C ⊆ S` and `S` is unit-closed for `F`, then `C` is not a RUP clause over `F`. -/
theorem not_isRUP_of_unitClosed [DecidableEq V] {F : CNFFormula V} {C S : Clause V}
    (hCS : C ⊆ S) (hS : IsUnitClosed F S) : ¬ IsRUP F C := by
  intro h
  induction h with
  | subsumed hE hEC => exact hS.1 _ hE (Finset.Subset.trans hEC hCS)
  | @unitProp E C l hE hnl hl hnlC hrest _ ih =>
    by_cases hnlS : Std.Sat.Literal.negate l ∈ S
    · refine hS.1 E hE fun m hm => ?_
      by_cases hmeq : m = Std.Sat.Literal.negate l
      · exact hmeq ▸ hnlS
      · exact hCS (hrest (Clause.mem_erase.mpr ⟨hmeq, hm⟩))
    · by_cases hlS : l ∈ S
      · refine ih fun m hm => ?_
        rcases Finset.mem_insert.mp hm with hml | hmC
        · exact hml ▸ hlS
        · exact hCS hmC
      · exact hS.2 E hE l hnl hlS hnlS (Finset.Subset.trans hrest hCS)

/-- Computable fuel-bounded RUP checker operating on a clause list `clauses` and candidate
literal list `allLits` (sound and complete by `checkRUPList_eq_true_iff`). -/
@[expose] def checkRUPList [DecidableEq V] (clauses : List (Clause V))
    (allLits : List (Literal V)) : ℕ → Clause V → Bool
  | 0, C => clauses.any fun E => decide (E.lits ⊆ C.lits)
  | fuel + 1, C =>
    if clauses.any fun E => decide (E.lits ⊆ C.lits) then true
    else
      match clauses.findSome? (fun E =>
        allLits.find? (fun l =>
          decide (Std.Sat.Literal.negate l ∈ E.lits ∧ l ∉ C.lits ∧
            Std.Sat.Literal.negate l ∉ C.lits ∧
            E.lits.erase (Std.Sat.Literal.negate l) ⊆ C.lits))) with
      | none => false
      | some l =>
        if hnl : Std.Sat.Literal.negate l ∉ C then
          checkRUPList clauses allLits fuel (C.insert l hnl)
        else false

/-- Clauses of `F` not yet satisfied by `C̄` (i.e. no literal of `E` has its negation in `C`). -/
private def activeClauses [DecidableEq V] (F : CNFFormula V) (C : Clause V) : CNFFormula V :=
  F.filter fun E => ∀ m ∈ E.lits, Std.Sat.Literal.negate m ∉ C.lits

private theorem activeClauses_insert_lt [DecidableEq V] {F : CNFFormula V} {C E : Clause V}
    {l : Literal V} (hE : E ∈ F) (hnl : Std.Sat.Literal.negate l ∈ E)
    (hnlC : Std.Sat.Literal.negate l ∉ C) (hrest : E.erase (Std.Sat.Literal.negate l) ⊆ C)
    (hl : l ∉ C) :
    (activeClauses F (C.insert l hnlC)).card < (activeClauses F C).card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro D hD
    rw [activeClauses, Finset.mem_filter] at hD ⊢
    exact ⟨hD.1, fun m hm hneg => hD.2 m hm (Finset.mem_insert_of_mem hneg)⟩
  · intro hsub
    have hEact : E ∈ activeClauses F C := by
      rw [activeClauses, Finset.mem_filter]
      refine ⟨hE, fun m hm hneg => ?_⟩
      by_cases hmeq : m = Std.Sat.Literal.negate l
      · subst hmeq
        rw [negate_negate] at hneg
        exact hl hneg
      · have hmC : m ∈ C := hrest (Clause.mem_erase.mpr ⟨hmeq, hm⟩)
        exact C.notTaut m hmC hneg
    have hEin := hsub hEact
    rw [activeClauses, Finset.mem_filter] at hEin
    refine hEin.2 (Std.Sat.Literal.negate l) hnl ?_
    rw [negate_negate, Clause.lits_insert]
    exact Finset.mem_insert_self l C.lits

/-- Soundness of `checkRUPList`: if it returns `true`, then `IsRUP F C`. -/
theorem isRUP_of_checkRUPList [DecidableEq V] {F : CNFFormula V} {clauses : List (Clause V)}
    {allLits : List (Literal V)} (hsub : ∀ E ∈ clauses, E ∈ F) :
    ∀ {fuel : ℕ} {C : Clause V}, checkRUPList clauses allLits fuel C = true → IsRUP F C
  | 0, C, h => by
    simp only [checkRUPList, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨E, hEc, hEC⟩ := h
    exact .subsumed (hsub E hEc) hEC
  | fuel + 1, C, h => by
    simp only [checkRUPList] at h
    split at h
    · rename_i hany
      simp only [List.any_eq_true, decide_eq_true_eq] at hany
      obtain ⟨E, hEc, hEC⟩ := hany
      exact .subsumed (hsub E hEc) hEC
    · split at h
      · simp at h
      · rename_i l hfind
        rw [List.findSome?_eq_some_iff] at hfind
        obtain ⟨l₁, E, l₂, hcl, hEl, _⟩ := hfind
        have hEc : E ∈ clauses := by simp [hcl]
        have hpred := List.find?_some hEl
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨hnlE, hlC, hnlC, hrest⟩ := hpred
        have hnlC' : Std.Sat.Literal.negate l ∉ C := hnlC
        rw [dite_eq_left hnlC'] at h
        exact .unitProp l (hsub E hEc) hnlE hlC hnlC' hrest
          (isRUP_of_checkRUPList hsub h)

/-- Completeness of `checkRUPList`: when `clauses` covers `F`, `allLits` covers all negations of
literals in `F`, and `fuel ≥ (activeClauses F C).card`, `IsRUP F C` implies `checkRUPList`
returns `true`. -/
private theorem checkRUPList_of_isRUP [DecidableEq V] {F : CNFFormula V} {clauses : List (Clause V)}
    {allLits : List (Literal V)}
    (hF_eq : ∀ E, E ∈ clauses ↔ E ∈ F)
    (hlits : ∀ E ∈ F, ∀ m ∈ E, Std.Sat.Literal.negate m ∈ allLits) :
    ∀ {fuel : ℕ} {C : Clause V}, (activeClauses F C).card ≤ fuel →
      IsRUP F C → checkRUPList clauses allLits fuel C = true
  | 0, C, hfuel, hrup => by
    have hempty : activeClauses F C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have huc : ¬ (∀ E ∈ F, ¬ E ⊆ C) := by
      intro hno
      refine not_isRUP_of_unitClosed (Finset.Subset.refl _) ⟨hno, ?_⟩ hrup
      intro E hE l hnl hl hnlC hrest
      have hact : E ∈ activeClauses F C := by
        rw [activeClauses, Finset.mem_filter]
        refine ⟨hE, fun m hm hneg => ?_⟩
        by_cases hmeq : m = Std.Sat.Literal.negate l
        · subst hmeq; rw [negate_negate] at hneg; exact hl hneg
        · exact C.notTaut m (hrest (Clause.mem_erase.mpr ⟨hmeq, hm⟩)) hneg
      rw [hempty] at hact
      exact Finset.notMem_empty E hact
    push Not at huc
    obtain ⟨E, hE, hEC⟩ := huc
    simp only [checkRUPList, List.any_eq_true, decide_eq_true_eq]
    exact ⟨E, (hF_eq E).mpr hE, hEC⟩
  | fuel + 1, C, hfuel, hrup => by
    simp only [checkRUPList]
    by_cases hany : clauses.any (fun E => decide (E.lits ⊆ C.lits)) = true
    · rw [ite_eq_left hany]
    · rw [ite_eq_right hany]
      cases hfind : clauses.findSome? (fun E =>
        allLits.find? (fun l =>
          decide (Std.Sat.Literal.negate l ∈ E.lits ∧ l ∉ C.lits ∧
            Std.Sat.Literal.negate l ∉ C.lits ∧
            E.lits.erase (Std.Sat.Literal.negate l) ⊆ C.lits))) with
      | none =>
        exfalso
        refine not_isRUP_of_unitClosed (Finset.Subset.refl _) ⟨?_, ?_⟩ hrup
        · intro E hE hEC
          exact hany (List.any_eq_true.mpr ⟨E, (hF_eq E).mpr hE, decide_eq_true hEC⟩)
        · intro E hE l hnl hl hnlC hrest
          have hnone := List.findSome?_eq_none_iff.mp hfind E ((hF_eq E).mpr hE)
          have hlmem : l ∈ allLits := by
            have := hlits E hE (Std.Sat.Literal.negate l) hnl
            rwa [negate_negate] at this
          have hfalse := List.find?_eq_none.mp hnone l hlmem
          exact hfalse (decide_eq_true ⟨hnl, hl, hnlC, hrest⟩)
      | some l =>
        dsimp only
        rw [List.findSome?_eq_some_iff] at hfind
        obtain ⟨l₁, E, l₂, hcl, hEl, _⟩ := hfind
        have hE : E ∈ F := (hF_eq E).mp (by simp [hcl])
        have hpred := List.find?_some hEl
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨hnlE, hlC, hnlC, hrest⟩ := hpred
        have hnlC' : Std.Sat.Literal.negate l ∉ C := hnlC
        rw [dite_eq_left hnlC']
        have hlt := activeClauses_insert_lt hE hnlE hnlC' hrest hlC
        have hrup' : IsRUP F (C.insert l hnlC') :=
          hrup.mono_clause (fun m hm => Finset.mem_insert_of_mem hm)
        exact checkRUPList_of_isRUP hF_eq hlits (Nat.le_of_lt_succ (hlt.trans_le hfuel)) hrup'

/-- Soundness and completeness of `checkRUPList` (`checkRUPList = true ↔ IsRUP F C`). -/
theorem checkRUPList_eq_true_iff [DecidableEq V] {F : CNFFormula V} {clauses : List (Clause V)}
    {allLits : List (Literal V)}
    (hF_eq : ∀ E, E ∈ clauses ↔ E ∈ F)
    (hlits : ∀ E ∈ F, ∀ m ∈ E, Std.Sat.Literal.negate m ∈ allLits)
    {fuel : ℕ} (hfuel : F.card ≤ fuel) (C : Clause V) :
    checkRUPList clauses allLits fuel C = true ↔ IsRUP F C := by
  refine ⟨isRUP_of_checkRUPList (fun E hE => (hF_eq E).mp hE), fun h => ?_⟩
  have hle : (activeClauses F C).card ≤ fuel :=
    (Finset.card_filter_le _ _).trans hfuel
  exact checkRUPList_of_isRUP hF_eq hlits hle h

/-! ### Bridge to Upstream `Cslib.Logic.PL.CNF.unitPropagate` -/

private theorem unitPropagate_eq_of_findUnit?_some [DecidableEq V] {φ : CNF V} {u : Literal V}
    (h : φ.findUnit? = some u) :
    φ.unitPropagate = (φ.restrict u.1 u.2).unitPropagate := by
  have h1 := CNF.unitPropagate_eq_restrictList φ
  have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : (φ.restrict u.1 u.2).length < φ.length :=
    CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some h) List.mem_cons_self
  have haux : ∀ (n m : ℕ) (ψ : CNF V), ψ.length ≤ n → ψ.length ≤ m →
      CNF.unitPropagateWithTrailAux n ψ = CNF.unitPropagateWithTrailAux m ψ := by
    intro n
    induction n with
    | zero =>
      intro m ψ hn _
      obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
      cases m <;> rfl
    | succ n ih =>
      intro m ψ hn hm
      cases hψ : ψ.findUnit? with
      | none =>
        cases m with
        | zero =>
          obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
          rfl
        | succ m' => simp [CNF.unitPropagateWithTrailAux, hψ]
      | some l =>
        have hpos' : 0 < ψ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hψ)
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hlt' : (ψ.restrict l.1 l.2).length < ψ.length :=
          CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hψ) List.mem_cons_self
        simp only [CNF.unitPropagateWithTrailAux, hψ]
        rw [ih m' (ψ.restrict l.1 l.2) (by omega) (by omega)]
  unfold CNF.unitPropagate CNF.unitPropagateWithTrail
  rw [hk]
  simp only [CNF.unitPropagateWithTrailAux, h]
  rw [haux k (φ.restrict u.1 u.2).length (φ.restrict u.1 u.2) (by omega) le_rfl]

/-- For any CNF formula `G`, the empty clause is RUP over `G` if and only if
`Cslib.Logic.PL.CNF.unitPropagate` derives `[]` from `G.toCNF`. -/
theorem isRUP_empty_iff_nil_mem_unitPropagate [DecidableEq V] (G : CNFFormula V) :
    IsRUP G ∅ ↔ [] ∈ G.toCNF.unitPropagate := by
  have hstep : ∀ (φ : CNF V) (S : Clause V),
      (∀ c ∈ φ, ∃ E ∈ G, (∀ l ∈ c, l ∈ E ∧ l ∉ S ∧ Std.Sat.Literal.negate l ∉ S) ∧
        (∀ l ∈ E, l ∈ c ∨ l ∈ S)) →
      (∀ E ∈ G, (∃ l ∈ E, Std.Sat.Literal.negate l ∈ S) ∨
        ∃ c ∈ φ, c.Nodup ∧ (∀ l ∈ c, l ∈ E ∧ l ∉ S ∧ Std.Sat.Literal.negate l ∉ S) ∧
          (∀ l ∈ E, l ∈ c ∨ l ∈ S)) →
      (IsRUP G S ↔ [] ∈ φ.unitPropagate) := by
    intro φ
    induction φ using CNF.unitPropagate_ind with
    | base φ hnone =>
      intro S hfwd hbwd
      have hup : φ.unitPropagate = φ := by
        unfold CNF.unitPropagate CNF.unitPropagateWithTrail
        cases hlen : φ.length with
        | zero => rfl
        | succ n => simp [CNF.unitPropagateWithTrailAux, hnone]
      rw [hup]
      have hlen_ne_one : ∀ c ∈ φ, c.length ≠ 1 := CNF.findUnit?_eq_none_iff.mp hnone
      constructor
      · intro hrup
        by_contra hnil
        refine not_isRUP_of_unitClosed (Finset.Subset.refl _) ⟨?_, ?_⟩ hrup
        · intro E hE hES
          rcases hbwd E hE with ⟨l, hlE, hnegS⟩ | ⟨c, hcφ, _, hsub, _⟩
          · exact S.notTaut l (hES hlE) hnegS
          · cases c with
            | nil => exact hnil hcφ
            | cons u us =>
              have hu := hsub u List.mem_cons_self
              exact hu.2.1 (hES hu.1)
        · intro E hE l hnl hl hnlS hrest
          rcases hbwd E hE with ⟨m, hmE, hnegS⟩ | ⟨c, hcφ, hnd, hsub, hcov⟩
          · by_cases hmeq : m = Std.Sat.Literal.negate l
            · subst hmeq; rw [negate_negate] at hnegS; exact hl hnegS
            · exact S.notTaut m (hrest (Clause.mem_erase.mpr ⟨hmeq, hmE⟩)) hnegS
          · have hnlc : Std.Sat.Literal.negate l ∈ c := (hcov _ hnl).resolve_right hnlS
            have hall : ∀ m ∈ c, m = Std.Sat.Literal.negate l := by
              intro m hm
              have hmE := (hsub m hm).1
              have hmS := (hsub m hm).2.1
              by_contra hne
              exact hmS (hrest (Clause.mem_erase.mpr ⟨hne, hmE⟩))
            cases c with
            | nil => exact List.not_mem_nil hnlc
            | cons a as =>
              cases as with
              | nil => exact hlen_ne_one [a] hcφ rfl
              | cons b bs =>
                have ha : a = Std.Sat.Literal.negate l := hall a List.mem_cons_self
                have hb : b = Std.Sat.Literal.negate l :=
                  hall b (List.mem_cons_of_mem _ List.mem_cons_self)
                have hnotmem := (List.nodup_cons.mp hnd).1
                exact hnotmem (by rw [ha, ← hb]; exact List.mem_cons_self)
      · intro hnil
        obtain ⟨E, hE, -, hEsub⟩ := hfwd [] hnil
        exact .subsumed hE fun m hm => (hEsub m hm).resolve_left List.not_mem_nil
    | step φ u hu ih =>
      intro S hfwd hbwd
      rw [unitPropagate_eq_of_findUnit?_some hu]
      have huφ : [u] ∈ φ := CNF.mem_of_findUnit?_eq_some hu
      obtain ⟨E₀, hE₀, huE₀, hcov₀⟩ := hfwd [u] huφ
      obtain ⟨hu_in_E₀, hu_not_S, hnu_not_S⟩ := huE₀ u List.mem_cons_self
      let l : Literal V := Std.Sat.Literal.negate u
      have hnl_eq : Std.Sat.Literal.negate l = u := negate_negate u
      have hnl_not_S : Std.Sat.Literal.negate l ∉ S := hnl_eq ▸ hu_not_S
      let S' : Clause V := S.insert l hnl_not_S
      have hrup_iff : IsRUP G S ↔ IsRUP G S' := by
        constructor
        · exact fun h => h.mono_clause fun m hm => Finset.mem_insert_of_mem hm
        · intro h'
          refine .unitProp l hE₀ (hnl_eq ▸ hu_in_E₀) hnu_not_S hnl_not_S ?_ h'
          intro m hm
          obtain ⟨hmne, hmE₀⟩ := Clause.mem_erase.mp hm
          rcases hcov₀ m hmE₀ with hmu | hmS
          · exact absurd (List.mem_singleton.mp hmu) (hnl_eq ▸ hmne)
          · exact hmS
      rw [hrup_iff]
      have hne_u : ∀ m : Literal V, m ≠ (u.1, !u.2) ↔ m ≠ l := by
        intro m; rfl
      refine ih S' ?_ ?_
      · intro c' hc'
        obtain ⟨c, hcφ, huc, rfl⟩ := CNF.mem_restrict.mp hc'
        obtain ⟨E, hE, hsub, hcov⟩ := hfwd c hcφ
        refine ⟨E, hE, ?_, ?_⟩
        · intro m hm
          obtain ⟨hmc, hml⟩ := List.mem_filter.mp hm
          have hml' : m ≠ l := by simpa [l, Std.Sat.Literal.negate] using hml
          have hmu' : m ≠ u := fun h => huc (h ▸ hmc)
          obtain ⟨hmE, hmS, hnmS⟩ := hsub m hmc
          refine ⟨hmE, ?_, ?_⟩
          · rw [Clause.mem_insert]; exact not_or.mpr ⟨hml', hmS⟩
          · rw [Clause.mem_insert]
            refine not_or.mpr ⟨fun heq => hmu' ?_, hnmS⟩
            have := congrArg Std.Sat.Literal.negate heq
            simpa [l] using this
        · intro m hmE
          rcases hcov m hmE with hmc | hmS
          · by_cases hml : m = l
            · exact Or.inr (hml ▸ Finset.mem_insert_self l S.lits)
            · refine Or.inl (List.mem_filter.mpr ⟨hmc, ?_⟩)
              simpa [l, Std.Sat.Literal.negate] using hml
          · exact Or.inr (Finset.mem_insert_of_mem hmS)
      · intro E hE
        rcases hbwd E hE with ⟨m, hmE, hnegS⟩ | ⟨c, hcφ, hnd, hsub, hcov⟩
        · exact Or.inl ⟨m, hmE, Finset.mem_insert_of_mem hnegS⟩
        · by_cases huc : u ∈ c
          · refine Or.inl ⟨u, (hsub u huc).1, ?_⟩
            change l ∈ S'
            exact Finset.mem_insert_self l S.lits
          · refine Or.inr ⟨c.filter (· ≠ (u.1, !u.2)),
              CNF.mem_restrict.mpr ⟨c, hcφ, huc, rfl⟩, hnd.filter _, ?_, ?_⟩
            · intro m hm
              obtain ⟨hmc, hml⟩ := List.mem_filter.mp hm
              have hml' : m ≠ l := by simpa [l, Std.Sat.Literal.negate] using hml
              have hmu' : m ≠ u := fun h => huc (h ▸ hmc)
              obtain ⟨hmE, hmS, hnmS⟩ := hsub m hmc
              refine ⟨hmE, ?_, ?_⟩
              · rw [Clause.mem_insert]; exact not_or.mpr ⟨hml', hmS⟩
              · rw [Clause.mem_insert]
                refine not_or.mpr ⟨fun heq => hmu' ?_, hnmS⟩
                have := congrArg Std.Sat.Literal.negate heq
                simpa [l] using this
            · intro m hmE
              rcases hcov m hmE with hmc | hmS
              · by_cases hml : m = l
                · exact Or.inr (hml ▸ Finset.mem_insert_self l S.lits)
                · refine Or.inl (List.mem_filter.mpr ⟨hmc, ?_⟩)
                  simpa [l, Std.Sat.Literal.negate] using hml
              · exact Or.inr (Finset.mem_insert_of_mem hmS)
  refine hstep G.toCNF ∅ ?_ ?_
  · intro c hc
    obtain ⟨E, hE, rfl⟩ := CNFFormula.mem_toCNF_iff.mp hc
    refine ⟨E, hE, fun l hl => ⟨Finset.mem_toList.mp hl, Clause.notMem_empty l,
      Clause.notMem_empty _⟩, fun l hl => Or.inl (Finset.mem_toList.mpr hl)⟩
  · intro E hE
    refine Or.inr ⟨E.lits.toList, CNFFormula.mem_toCNF_iff.mpr ⟨E, hE, rfl⟩,
      Finset.nodup_toList E.lits,
      fun l hl => ⟨Finset.mem_toList.mp hl, Clause.notMem_empty l, Clause.notMem_empty _⟩,
      fun l hl => Or.inl (Finset.mem_toList.mpr hl)⟩

/-! ### Buss–Thapen Lemma 5 Equivalence (`main.tex:438-443`) -/

/-- The SR/WSR per-clause redundancy condition (`main.tex:439-443, 822-826`):
for clause `D` relative to `(F, C, σ)`, either `σ` trivializes `D`, or `C̄ ⊨ D|_σ`,
or `C ∨ D|_σ` is a RUP clause over `F`. -/
@[expose] def SatisfiesSRCond [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) (D : Clause V) : Prop :=
  ∀ hnt : ¬ σ.Trivializes D, ∀ hcomp : C.Compatible (D.reduct σ hnt),
    IsRUP F (C.union (D.reduct σ hnt) hcomp)

/-- Explicit 3-disjunct form of `SatisfiesSRCond` matching `main.tex:441-443, 822-826` verbatim. -/
theorem satisfiesSRCond_iff [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} {D : Clause V} :
    SatisfiesSRCond F C σ D ↔
      σ.Trivializes D ∨
      ∃ hnt : ¬ σ.Trivializes D,
        C.comp.EntailsClause (D.reduct σ hnt) ∨
        ∃ hcomp : C.Compatible (D.reduct σ hnt),
          IsRUP F (C.union (D.reduct σ hnt) hcomp) := by
  constructor
  · intro h
    by_cases htriv : σ.Trivializes D
    · exact Or.inl htriv
    · refine Or.inr ⟨htriv, ?_⟩
      by_cases hent : C.comp.EntailsClause (D.reduct σ htriv)
      · exact Or.inl hent
      · have hcomp : C.Compatible (D.reduct σ htriv) :=
          (Clause.compatible_iff_not_entails C _).mpr hent
        exact Or.inr ⟨hcomp, h htriv hcomp⟩
  · rintro (htriv | ⟨hnt, hent | ⟨hcomp, hrup⟩⟩) hnt' hcomp'
    · exact (hnt' htriv).elim
    · exact ((Clause.compatible_iff_not_entails C _).mp hcomp' hent).elim
    · exact hrup

/-- Helper: RUP over `F|_{C̄^\star}` of `E` (when `C` and `E` are compatible) is equivalent
to RUP over `F` of `C ∨ E`. -/
theorem isRUP_reduct_comp_iff [DecidableEq V] {F : CNFFormula V} {C E : Clause V}
    (hcomp : C.Compatible E) :
    IsRUP (F.reduct C.comp.toSubst) E ↔ IsRUP F (C.union E hcomp) := by
  constructor
  · intro h
    induction h with
    | @subsumed B' E hB' hB'E =>
      obtain ⟨B, hBF, hntB, rfl⟩ := CNFFormula.mem_reduct_iff.mp hB'
      refine .subsumed hBF fun m hm => ?_
      change m ∈ C.union E hcomp
      rw [Clause.mem_union]
      by_cases hmC : m ∈ C
      · exact Or.inl hmC
      · exact Or.inr (hB'E ((Clause.mem_reduct_comp_toSubst_iff hntB).mpr ⟨hm, hmC⟩))
    | @unitProp B' E l hB' hnl hl hnlE hrest _ ih =>
      obtain ⟨B, hBF, hntB, rfl⟩ := CNFFormula.mem_reduct_iff.mp hB'
      have hnlB : Std.Sat.Literal.negate l ∈ B ∧ Std.Sat.Literal.negate l ∉ C :=
        (Clause.mem_reduct_comp_toSubst_iff hntB).mp hnl
      have hlnotC : l ∉ C := fun hlC => by
        refine hntB (Or.inl ⟨Std.Sat.Literal.negate l, hnlB.1, ?_⟩)
        exact Cube.toSubst_lit_of_mem (Clause.mem_comp.mpr (by simpa using hlC))
      have hlCE : l ∉ C.union E hcomp := by
        rw [Clause.mem_union]; exact not_or.mpr ⟨hlnotC, hl⟩
      have hnlCE : Std.Sat.Literal.negate l ∉ C.union E hcomp := by
        rw [Clause.mem_union]; exact not_or.mpr ⟨hnlB.2, hnlE⟩
      have hcomp' : C.Compatible (E.insert l hnlE) := by
        intro m hmC hneg
        rw [Clause.mem_insert] at hneg
        rcases hneg with hml | hnegE
        · have : l = Std.Sat.Literal.negate m := hml.symm
          exact hnlB.2 (this ▸ by simpa using hmC)
        · exact hcomp m hmC hnegE
      have hrest' : B.erase (Std.Sat.Literal.negate l) ⊆ C.union E hcomp := by
        intro m hm
        obtain ⟨hmne, hmB⟩ := Clause.mem_erase.mp hm
        change m ∈ C.union E hcomp
        rw [Clause.mem_union]
        by_cases hmC : m ∈ C
        · exact Or.inl hmC
        · refine Or.inr (hrest (Clause.mem_erase.mpr ⟨hmne, ?_⟩))
          exact (Clause.mem_reduct_comp_toSubst_iff hntB).mpr ⟨hmB, hmC⟩
      have heq : (C.union E hcomp).insert l hnlCE = C.union (E.insert l hnlE) hcomp' := by
        ext m
        change m ∈ (C.union E hcomp).insert l hnlCE ↔ m ∈ C.union (E.insert l hnlE) hcomp'
        simp only [Clause.mem_insert, Clause.mem_union]
        tauto
      refine .unitProp l hBF hnlB.1 hlCE hnlCE hrest' ?_
      rw [heq]
      exact ih hcomp'
  · intro h
    -- Generalize to any `S` containing `C`: `IsRUP F S → IsRUP (F|_{C̄^\star}) (S \ C)`.
    have hgen : ∀ {S : Clause V}, IsRUP F S → C ⊆ S →
        ∀ (S' : Clause V), (∀ m ∈ S, m ∉ C → m ∈ S') →
          IsRUP (F.reduct C.comp.toSubst) S' := by
      intro S hS
      induction hS with
      | @subsumed B S hBF hBS =>
        intro hCS S' hS'
        have hntB : ¬ C.comp.toSubst.Trivializes B := by
          rw [AtomicSubst.trivializes_cubeToSubst_iff, Cube.entailsClause_iff_exists_mem]
          rintro ⟨m, hmComp, hmB⟩
          exact S.notTaut m (hBS hmB) (hCS (Clause.mem_comp.mp hmComp))
        refine .subsumed (CNFFormula.mem_reduct_iff.mpr ⟨B, hBF, hntB, rfl⟩) fun m hm => ?_
        obtain ⟨hmB, hmC⟩ := (Clause.mem_reduct_comp_toSubst_iff hntB).mp hm
        exact hS' m (hBS hmB) hmC
      | @unitProp B S l hBF hnl hl hnlS hrest _ ih =>
        intro hCS S' hS'
        have hntB : ¬ C.comp.toSubst.Trivializes B := by
          rw [AtomicSubst.trivializes_cubeToSubst_iff, Cube.entailsClause_iff_exists_mem]
          rintro ⟨m, hmComp, hmB⟩
          have hnmC : Std.Sat.Literal.negate m ∈ C := Clause.mem_comp.mp hmComp
          by_cases hmeq : m = Std.Sat.Literal.negate l
          · subst hmeq
            rw [negate_negate] at hnmC
            exact hl (hCS hnmC)
          · exact S.notTaut m (hrest (Clause.mem_erase.mpr ⟨hmeq, hmB⟩)) (hCS hnmC)
        have hnlRed : Std.Sat.Literal.negate l ∈ B.reduct C.comp.toSubst hntB :=
          (Clause.mem_reduct_comp_toSubst_iff hntB).mpr ⟨hnl, fun h => hnlS (hCS h)⟩
        have hrestRed : (B.reduct C.comp.toSubst hntB).erase (Std.Sat.Literal.negate l) ⊆ S' := by
          intro m hm
          obtain ⟨hmne, hmRed⟩ := Clause.mem_erase.mp hm
          obtain ⟨hmB, hmC⟩ := (Clause.mem_reduct_comp_toSubst_iff hntB).mp hmRed
          exact hS' m (hrest (Clause.mem_erase.mpr ⟨hmne, hmB⟩)) hmC
        have hCS' : C ⊆ S.insert l hnlS := fun m hm => Finset.mem_insert_of_mem (hCS hm)
        by_cases hnlS' : Std.Sat.Literal.negate l ∈ S'
        · refine .subsumed (CNFFormula.mem_reduct_iff.mpr ⟨B, hBF, hntB, rfl⟩) fun m hm => ?_
          by_cases hmeq : m = Std.Sat.Literal.negate l
          · exact hmeq ▸ hnlS'
          · exact hrestRed (Clause.mem_erase.mpr ⟨hmeq, hm⟩)
        · by_cases hlS' : l ∈ S'
          · refine ih hCS' S' fun m hm hmC => ?_
            rcases Finset.mem_insert.mp hm with rfl | hmS
            · exact hlS'
            · exact hS' m hmS hmC
          · refine .unitProp l (CNFFormula.mem_reduct_iff.mpr ⟨B, hBF, hntB, rfl⟩)
              hnlRed hlS' hnlS' hrestRed (ih hCS' (S'.insert l hnlS') fun m hm hmC => ?_)
            rcases Finset.mem_insert.mp hm with hml | hmS
            · exact hml ▸ Finset.mem_insert_self l S'.lits
            · exact Finset.mem_insert_of_mem (hS' m hmS hmC)
    exact hgen h (Clause.subset_union_left C E hcomp) E fun m hm hmC =>
      (Clause.mem_union.mp hm).resolve_left hmC

/-- **Bridge to upstream `Cslib.Logic.PL.CNF.unitPropagate`**:
a clause `C` is a RUP clause over `F` if and only if unit propagation on `F|_{C̄^\star}`
derives the empty clause `[]`. -/
theorem isRUP_iff_nil_mem_unitPropagate [DecidableEq V] (F : CNFFormula V) (C : Clause V) :
    IsRUP F C ↔ [] ∈ (F.reduct C.comp.toSubst).toCNF.unitPropagate := by
  rw [← isRUP_empty_iff_nil_mem_unitPropagate]
  have hcomp : C.Compatible ∅ := Clause.compatible_empty_right C
  have hunion : C.union ∅ hcomp = C := by
    ext l
    change l ∈ C.union ∅ hcomp ↔ l ∈ C
    simp
  rw [isRUP_reduct_comp_iff hcomp, hunion]

/-! ### RAT, PR, and SR Redundancy (Definition 1, `main.tex:404-443`) -/

/-- **Definition 1(i)** (`def:redundancy`, `main.tex:408-411`):
`C` is a *RAT clause* over `F` upon literal `l` whenever `l ∈ C` and for every `D ∈ F` with
`l̄ ∈ D`, `C ∨ (D \ {l̄})` is either a tautology or a RUP clause over `F`. -/
@[expose] def IsRAT [DecidableEq V] (F : CNFFormula V) (C : Clause V) (l : Literal V) : Prop :=
  l ∈ C ∧ ∀ D ∈ F, Std.Sat.Literal.negate l ∈ D →
    ∀ hcomp : C.Compatible (D.erase (Std.Sat.Literal.negate l)),
      IsRUP F (C.union (D.erase (Std.Sat.Literal.negate l)) hcomp)

/-- **Definition 1(ii)** (canonical Buss–Thapen / Heule–Kiesl–Biere form,
`main.tex:412-414, 439-443`):
`C` is a *PR clause* over `F` upon cube `Q` whenever `Q ⊨ C` and every clause `D ∈ F` satisfies
the SR condition upon `Q^\star`. -/
@[expose] def IsPR [DecidableEq V] (F : CNFFormula V) (C : Clause V) (Q : Cube V) : Prop :=
  Q.EntailsClause C ∧ ∀ D ∈ F, SatisfiesSRCond F C Q.toSubst D

/-- **Definition 1(iii)** (Buss–Thapen Lemma 5 characterization used throughout the paper,
`main.tex:415-417, 439-443`):
`C` is an *SR clause* over `F` upon atomic substitution `σ` whenever `σ` trivializes `C` and
every clause `D ∈ F` satisfies `SatisfiesSRCond F C σ D`. -/
@[expose] def IsSR [DecidableEq V] (F : CNFFormula V) (C : Clause V) (σ : AtomicSubst V) : Prop :=
  σ.Trivializes C ∧ ∀ D ∈ F, SatisfiesSRCond F C σ D

/-- Literal wording of Definition 1(ii) (`main.tex:412-414`), omitting the `C̄ ⊨ E` filter on
clauses of `F|_{Q^\star}`. -/
@[expose] def IsPRLiteral [DecidableEq V] (F : CNFFormula V) (C : Clause V) (Q : Cube V) : Prop :=
  Q.EntailsClause C ∧ ∀ E ∈ F.reduct Q.toSubst, IsRUP (F.reduct C.comp.toSubst) E

/-- Literal wording of Definition 1(iii) (`main.tex:415-417`), omitting the `C̄ ⊨ E` filter on
clauses of `F|_σ`. -/
@[expose] def IsSRLiteral [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) : Prop :=
  σ.Trivializes C ∧ ∀ E ∈ F.reduct σ, IsRUP (F.reduct C.comp.toSubst) E

/-- **Buss–Thapen Lemma 5 (`main.tex:439-443`)**:
`IsSR F C σ` is equivalent to `σ` trivializing `C` and every clause in `(F|_σ)|_{C̄^\star}`
being a RUP clause over `F|_{C̄^\star}` (equivalently, every `E ∈ F|_σ` either satisfies
`C̄ ⊨ E` or is a RUP clause over `F|_{C̄^\star}`). -/
theorem isSR_iff_reduct_rup [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) :
    IsSR F C σ ↔
      σ.Trivializes C ∧
      ∀ E ∈ (F.reduct σ).reduct C.comp.toSubst, IsRUP (F.reduct C.comp.toSubst) E := by
  constructor
  · rintro ⟨htriv, hcond⟩
    refine ⟨htriv, fun E' hE' => ?_⟩
    obtain ⟨E, hE, hntC, rfl⟩ := CNFFormula.mem_reduct_iff.mp hE'
    obtain ⟨D, hD, hntσ, rfl⟩ := CNFFormula.mem_reduct_iff.mp hE
    have hcomp : C.Compatible (D.reduct σ hntσ) := by
      rw [Clause.compatible_iff_not_entails, ← AtomicSubst.trivializes_cubeToSubst_iff]
      exact hntC
    have hrupE : IsRUP (F.reduct C.comp.toSubst) (D.reduct σ hntσ) :=
      (isRUP_reduct_comp_iff hcomp).mpr (hcond D hD hntσ hcomp)
    -- Since `(D|_σ)|_{C̄^\star} = (D|_σ) \ C` and no clause of `F|_{C̄^\star}` mentions `C`,
    -- apply `isRUP_reduct_comp_iff` to `E' = (D|_σ)|_{C̄^\star}` directly!
    have hcomp' : C.Compatible ((D.reduct σ hntσ).reduct C.comp.toSubst hntC) := by
      intro m hmC hmRed
      exact hcomp m hmC ((Clause.mem_reduct_comp_toSubst_iff hntC).mp hmRed).1
    have hunion : C.union ((D.reduct σ hntσ).reduct C.comp.toSubst hntC) hcomp' =
        C.union (D.reduct σ hntσ) hcomp := by
      ext m
      change m ∈ C.union _ hcomp' ↔ m ∈ C.union _ hcomp
      simp only [Clause.mem_union, Clause.mem_reduct_comp_toSubst_iff hntC]
      tauto
    rw [isRUP_reduct_comp_iff hcomp', hunion]
    exact hcond D hD hntσ hcomp
  · rintro ⟨htriv, hrup⟩
    refine ⟨htriv, fun D hD hntσ hcomp => ?_⟩
    have hntC : ¬ C.comp.toSubst.Trivializes (D.reduct σ hntσ) := by
      rw [AtomicSubst.trivializes_cubeToSubst_iff]
      exact (Clause.compatible_iff_not_entails C _).mp hcomp
    have hmem : (D.reduct σ hntσ).reduct C.comp.toSubst hntC ∈
        (F.reduct σ).reduct C.comp.toSubst :=
      CNFFormula.mem_reduct_iff.mpr
        ⟨D.reduct σ hntσ, CNFFormula.mem_reduct_iff.mpr ⟨D, hD, hntσ, rfl⟩, hntC, rfl⟩
    have hsub : (D.reduct σ hntσ).reduct C.comp.toSubst hntC ⊆ D.reduct σ hntσ :=
      fun m hm => ((Clause.mem_reduct_comp_toSubst_iff hntC).mp hm).1
    exact (isRUP_reduct_comp_iff hcomp).mp ((hrup _ hmem).mono_clause hsub)

/-- Second form of Buss–Thapen Lemma 5: `IsSR F C σ` iff `σ` trivializes `C` and every
`E ∈ F|_σ` satisfies `C̄ ⊨ E` or is a RUP clause over `F|_{C̄^\star}`. -/
theorem isSR_iff_reduct_entails_or_rup [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) :
    IsSR F C σ ↔
      σ.Trivializes C ∧
      ∀ E ∈ F.reduct σ, C.comp.EntailsClause E ∨ IsRUP (F.reduct C.comp.toSubst) E := by
  constructor
  · rintro ⟨htriv, hcond⟩
    refine ⟨htriv, fun E hE => ?_⟩
    obtain ⟨D, hD, hntσ, rfl⟩ := CNFFormula.mem_reduct_iff.mp hE
    by_cases hent : C.comp.EntailsClause (D.reduct σ hntσ)
    · exact Or.inl hent
    · have hcomp : C.Compatible (D.reduct σ hntσ) :=
        (Clause.compatible_iff_not_entails C _).mpr hent
      exact Or.inr ((isRUP_reduct_comp_iff hcomp).mpr (hcond D hD hntσ hcomp))
  · rintro ⟨htriv, hcond⟩
    refine ⟨htriv, fun D hD hntσ hcomp => ?_⟩
    have hmem : D.reduct σ hntσ ∈ F.reduct σ :=
      CNFFormula.mem_reduct_iff.mpr ⟨D, hD, hntσ, rfl⟩
    rcases hcond _ hmem with hent | hrup
    · exact ((Clause.compatible_iff_not_entails C _).mp hcomp hent).elim
    · exact (isRUP_reduct_comp_iff hcomp).mp hrup

/-! ### Hierarchy of Redundancy Notions (`RAT ⊆ PR ⊆ SR`) -/

/-- Every PR clause upon `Q` is an SR clause upon `Q^\star` (`main.tex:401-402`). -/
theorem isSR_of_isPR [DecidableEq V] {F : CNFFormula V} {C : Clause V} {Q : Cube V}
    (h : IsPR F C Q) : IsSR F C Q.toSubst :=
  ⟨(AtomicSubst.trivializes_cubeToSubst_iff Q C).mpr h.1, h.2⟩

/-- Every RAT clause upon `l` is a PR clause upon the singleton cube `⟨l⟩` (`main.tex:401-402`). -/
theorem isPR_of_isRAT [DecidableEq V] {F : CNFFormula V} {C : Clause V} {l : Literal V}
    (h : IsRAT F C l) : IsPR F C (Cube.singleton l) := by
  refine ⟨(Cube.entailsClause_iff_exists_mem _ _).mpr ⟨l, Cube.mem_singleton.mpr rfl, h.1⟩, ?_⟩
  intro D hD hnt hcomp
  have hred : D.reduct (Cube.singleton l).toSubst hnt = D.erase (Std.Sat.Literal.negate l) :=
    Clause.reduct_singleton_cube hnt
  by_cases hnlD : Std.Sat.Literal.negate l ∈ D
  · have hcomp' : C.Compatible (D.erase (Std.Sat.Literal.negate l)) := hred ▸ hcomp
    have hrup := h.2 D hD hnlD hcomp'
    simpa only [hred] using hrup
  · have herase : D.erase (Std.Sat.Literal.negate l) = D := by
      ext m
      change m ∈ D.erase _ ↔ m ∈ D
      simp only [Clause.mem_erase]
      exact ⟨And.right, fun hm => ⟨fun heq => hnlD (heq ▸ hm), hm⟩⟩
    refine .subsumed hD fun m hm => ?_
    change m ∈ C.union (D.reduct (Cube.singleton l).toSubst hnt) hcomp
    rw [Clause.mem_union]
    exact Or.inr (by rw [hred, herase]; exact hm)

/-- Every RAT clause upon `l` is an SR clause upon `⟨l⟩^\star`. -/
theorem isSR_of_isRAT [DecidableEq V] {F : CNFFormula V} {C : Clause V} {l : Literal V}
    (h : IsRAT F C l) : IsSR F C (Cube.singleton l).toSubst :=
  isSR_of_isPR (isPR_of_isRAT h)

/-- Literal Definition 1(iii) implies Buss–Thapen `IsSR`. -/
theorem isSR_of_isSRLiteral [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsSRLiteral F C σ) : IsSR F C σ :=
  (isSR_iff_reduct_entails_or_rup F C σ).mpr ⟨h.1, fun E hE => Or.inr (h.2 E hE)⟩

/-- Literal Definition 1(ii) implies `IsPR`. -/
theorem isPR_of_isPRLiteral [DecidableEq V] {F : CNFFormula V} {C : Clause V} {Q : Cube V}
    (h : IsPRLiteral F C Q) : IsPR F C Q :=
  ⟨h.1, (isSR_of_isSRLiteral ⟨(AtomicSubst.trivializes_cubeToSubst_iff Q C).mpr h.1, h.2⟩).2⟩

/-! ### Theorem 1 (`main.tex:428-436`): Satisfiability-Equivalence of RAT, PR, and SR -/

/-- **Theorem 1(c)** (`main.tex:433-435`): if `C` is an SR clause over `F` upon `σ`, then
`F ≡_sat F ∪ {C}`. -/
theorem satEquiv_insert_of_isSR [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsSR F C σ) :
    F.SatEquiv (insert C F) := by
  constructor
  · rintro ⟨I, hI⟩
    by_cases hC : C.Sat I
    · exact ⟨I, (CNFFormula.sat_insert_iff C F I).mpr ⟨hC, hI⟩⟩
    · refine ⟨AtomicSubst.applyModel I σ, (CNFFormula.sat_insert_iff C F _).mpr ⟨?_, ?_⟩⟩
      · exact (trivializes_iff_forall_sat C σ).mp h.1 I
      · intro D hD
        by_cases htriv : σ.Trivializes D
        · exact (trivializes_iff_forall_sat D σ).mp htriv I
        · rw [sat_applySubst_clause_iff D σ htriv I]
          by_cases hent : C.comp.EntailsClause (D.reduct σ htriv)
          · exact hent I ((Clause.sat_comp_iff C I).mpr hC)
          · have hcomp : C.Compatible (D.reduct σ htriv) :=
              (Clause.compatible_iff_not_entails C _).mpr hent
            have hsat := entails_of_isRUP (h.2 D hD htriv hcomp) I hI
            exact ((Clause.sat_union_iff C _ hcomp I).mp hsat).resolve_left hC
  · rintro ⟨I, hI⟩
    exact ⟨I, ((CNFFormula.sat_insert_iff C F I).mp hI).2⟩

/-- **Theorem 1(b)** (`main.tex:432, 435`): if `C` is a PR clause over `F` upon `Q`, then
`F ≡_sat F ∪ {C}`. -/
theorem satEquiv_insert_of_isPR [DecidableEq V] {F : CNFFormula V} {C : Clause V} {Q : Cube V}
    (h : IsPR F C Q) : F.SatEquiv (insert C F) :=
  satEquiv_insert_of_isSR (isSR_of_isPR h)

/-- **Theorem 1(a)** (`main.tex:431, 435`): if `C` is a RAT clause over `F` upon `l`, then
`F ≡_sat F ∪ {C}`. -/
theorem satEquiv_insert_of_isRAT [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {l : Literal V} (h : IsRAT F C l) : F.SatEquiv (insert C F) :=
  satEquiv_insert_of_isSR (isSR_of_isRAT h)

/-- **Theorem 1** (`main.tex:428-436`, combined statement): if `C` is RAT, PR, or SR over `F`,
then `F ≡_sat F ∪ {C}`. -/
theorem satEquiv_insert_of_redundancy [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (h : (∃ l, IsRAT F C l) ∨ (∃ Q, IsPR F C Q) ∨ (∃ σ, IsSR F C σ)) :
    F.SatEquiv (insert C F) := by
  rcases h with ⟨l, hrat⟩ | ⟨Q, hpr⟩ | ⟨σ, hsr⟩
  · exact satEquiv_insert_of_isRAT hrat
  · exact satEquiv_insert_of_isPR hpr
  · exact satEquiv_insert_of_isSR hsr

/-- Theorem 1 also holds under the literal `main.tex:412-417` definitions `IsPRLiteral` and
`IsSRLiteral`. -/
theorem satEquiv_insert_of_isPRLiteral [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {Q : Cube V} (h : IsPRLiteral F C Q) : F.SatEquiv (insert C F) :=
  satEquiv_insert_of_isPR (isPR_of_isPRLiteral h)

/-- Theorem 1(c) under the literal `main.tex:415-417` definition `IsSRLiteral`. -/
theorem satEquiv_insert_of_isSRLiteral [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsSRLiteral F C σ) : F.SatEquiv (insert C F) :=
  satEquiv_insert_of_isSR (isSR_of_isSRLiteral h)

/-! ### Counterexamples Separating Literal Definition 1(ii)–(iii) from `main.tex:439-443` -/

/-- Compiling counterexample (`main.tex:412-417` vs `439-443`):
Over `F = {[¬2, 1]}`, clause `C = [0, 2]` is RAT upon literal `0` (hence PR upon `⟨0⟩` and SR
upon `⟨0⟩^\star` under `main.tex:439-443`), yet `F|_{C̄^\star} = ∅`, so `[¬2, 1] ∈ F|_{⟨0⟩^\star}`
is not RUP over `F|_{C̄^\star}` and `IsPRLiteral` / `IsSRLiteral` both fail. -/
theorem not_isPRLiteral_of_isRAT_counterexample :
    ∃ (F : CNFFormula ℕ) (C : Clause ℕ) (l : Literal ℕ),
      IsRAT F C l ∧ IsPR F C (Cube.singleton l) ∧ IsSR F C (Cube.singleton l).toSubst ∧
      ¬ IsPRLiteral F C (Cube.singleton l) ∧ ¬ IsSRLiteral F C (Cube.singleton l).toSubst := by
  let D : Clause ℕ := ⟨{(2, false), (1, true)}, by decide⟩
  let F : CNFFormula ℕ := {D}
  let C : Clause ℕ := ⟨{(0, true), (2, true)}, by decide⟩
  let l : Literal ℕ := (0, true)
  have hrat : IsRAT F C l := by
    refine ⟨by decide, fun E hE hnl => ?_⟩
    rw [Finset.mem_singleton] at hE
    subst hE
    exact absurd hnl (by decide)
  have hpr : IsPR F C (Cube.singleton l) := isPR_of_isRAT hrat
  have hsr : IsSR F C (Cube.singleton l).toSubst := isSR_of_isPR hpr
  have hnot_lit : ¬ IsSRLiteral F C (Cube.singleton l).toSubst := by
    rintro ⟨_, hrup⟩
    have hntD : ¬ (Cube.singleton l).toSubst.Trivializes D := by
      rintro (⟨m, hm, htop⟩ | ⟨m, hm, k, hk, hcomp⟩)
      · rw [Cube.toSubst_eq_top_iff] at htop
        have : m = l := Cube.mem_singleton.mp htop
        subst this; exact absurd hm (by decide)
      · have h1 : (Cube.singleton l).toSubst (.lit m) = .lit m :=
          Cube.toSubst_lit_of_not_mem (by
            intro hm'; exact absurd (Cube.mem_singleton.mp hm' ▸ hm) (by decide))
            (by intro hm'; have := Cube.mem_singleton.mp hm'
                have hmeq : m = (0, false) := by
                  have := congrArg Std.Sat.Literal.negate this
                  simpa [l, Std.Sat.Literal.negate] using this
                exact absurd (hmeq ▸ hm) (by decide))
        have h2 : (Cube.singleton l).toSubst (.lit k) = .lit k :=
          Cube.toSubst_lit_of_not_mem (by
            intro hk'; exact absurd (Cube.mem_singleton.mp hk' ▸ hk) (by decide))
            (by intro hk'; have := Cube.mem_singleton.mp hk'
                have hkeq : k = (0, false) := by
                  have := congrArg Std.Sat.Literal.negate this
                  simpa [l, Std.Sat.Literal.negate] using this
                exact absurd (hkeq ▸ hk) (by decide))
        rw [h1, h2, Atom.comp_lit] at hcomp
        exact D.notTaut k hk (Atom.lit.inj hcomp ▸ hm)
    have hmem : D.reduct (Cube.singleton l).toSubst hntD ∈ F.reduct (Cube.singleton l).toSubst :=
      CNFFormula.mem_reduct_iff.mpr ⟨D, Finset.mem_singleton_self D, hntD, rfl⟩
    have hEmpty : F.reduct C.comp.toSubst = ∅ := by
      ext E
      simp only [Finset.notMem_empty, iff_false]
      intro hE
      obtain ⟨B, hB, hntB, _⟩ := CNFFormula.mem_reduct_iff.mp hE
      rw [Finset.mem_singleton] at hB
      subst hB
      refine hntB (Or.inl ⟨(2, false), by decide, Cube.toSubst_lit_of_mem ?_⟩)
      exact Clause.mem_comp.mpr (by decide)
    have hbad := hrup _ hmem
    rw [hEmpty] at hbad
    exact not_isRUP_of_unitClosed (Finset.Subset.refl _)
      ⟨fun E hE => (Finset.notMem_empty E hE).elim,
       fun E hE => (Finset.notMem_empty E hE).elim⟩ hbad
  exact ⟨F, C, l, hrat, hpr, hsr, fun h => hnot_lit ⟨hpr |> isSR_of_isPR |> And.left, h.2⟩,
    hnot_lit⟩

/-! ### DSR Proof System (`main.tex:474-496`) -/

/-- An instruction in a DSR proof (`main.tex:475-496`): RUP introduction, SR introduction upon
an atomic substitution witness, or clause deletion. -/
inductive DSRStep (V : Type*) where
  /-- Introduce a RUP clause `i: C`. -/
  | introRUP (C : Clause V)
  /-- Introduce an SR clause with substitution witness `i: C, σ`. -/
  | introSR (C : Clause V) (σ : AtomicSubst V)
  /-- Delete a clause `d: C`. -/
  | delete (C : Clause V)

/-- Apply one DSR instruction to the accumulated CNF formula. -/
@[expose] def DSRStep.apply [DecidableEq V] (F : CNFFormula V) : DSRStep V → CNFFormula V
  | .introRUP C => insert C F
  | .introSR C _ => insert C F
  | .delete C => F.erase C

/-- Validity of a single DSR instruction over the accumulated formula `F`. -/
@[expose] def DSRStep.Valid [DecidableEq V] (F : CNFFormula V) : DSRStep V → Prop
  | .introRUP C => IsRUP F C
  | .introSR C σ => IsSR F C σ
  | .delete _ => True

/-- A valid DSR proof transforms an initial CNF formula `F` into a final formula `G`
(`main.tex:474-496`). -/
inductive DSRProof [DecidableEq V] : CNFFormula V → List (DSRStep V) → CNFFormula V → Prop
  /-- Empty proof. -/
  | nil (F : CNFFormula V) : DSRProof F [] F
  /-- Valid step followed by the remainder of the proof. -/
  | cons {F G : CNFFormula V} {s : DSRStep V} {rest : List (DSRStep V)}
      (hs : s.Valid F) (hrest : DSRProof (s.apply F) rest G) :
      DSRProof F (s :: rest) G

/-- A DSR refutation of `F` is a valid DSR proof deriving a formula containing the empty clause. -/
@[expose] def DSRRefutation [DecidableEq V] (F : CNFFormula V) (π : List (DSRStep V)) : Prop :=
  ∃ G, DSRProof F π G ∧ (∅ : Clause V) ∈ G

/-- **Satisfiability-preservation of DSR proofs (`main.tex:483-487`)**:
every valid DSR proof from `F` to `G` satisfies `F ⊨_sat G`. -/
theorem dsrProof_satEntails [DecidableEq V] {F G : CNFFormula V} {π : List (DSRStep V)}
    (h : DSRProof F π G) : F.SatEntails G := by
  induction h with
  | nil _ => exact CNFFormula.satEntails_refl _
  | @cons F G s rest hs _ ih =>
    refine CNFFormula.satEntails_trans ?_ ih
    cases s with
    | introRUP C =>
      rintro ⟨I, hI⟩
      exact ⟨I, (CNFFormula.sat_insert_iff C F I).mpr ⟨entails_of_isRUP hs I hI, hI⟩⟩
    | introSR C σ =>
      exact (satEquiv_insert_of_isSR hs).mp
    | delete C =>
      exact CNFFormula.satEntails_of_subset (Finset.erase_subset C F)

/-- **Soundness of DSR refutations**: any formula admitting a DSR refutation is unsatisfiable. -/
theorem not_satisfiable_of_dsrRefutation [DecidableEq V] {F : CNFFormula V}
    {π : List (DSRStep V)} (h : DSRRefutation F π) : ¬ F.Satisfiable := by
  obtain ⟨G, hproof, hempty⟩ := h
  exact fun hsat => CNFFormula.not_satisfiable_of_empty_mem hempty (dsrProof_satEntails hproof hsat)

end Papers.arxiv_2307_12098
