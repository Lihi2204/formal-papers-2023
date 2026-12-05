module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.LRAT
import Mathlib.Data.List.Basic

/-!
# Extended Clausal Proof System with RUP Hints and BDD Extension Variables

This module formalizes the extended-resolution / hinted-DRAT / FRAT-style clausal proof checker
underlying the `tbuddy` integration in Mate Soos and Randal E. Bryant, *Proof Generation for CDCL
Solvers Using Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`, Sections 1.2, 1.3, 2.1,
and 2.4, lines 325–335, 376–390, 445–476, and 617–626).

RUP steps and empty-clause derivations are verified directly by `Cslib.Logic.PL.CNF.propagateHints`
from `CslibFrontier.Logics.Propositional.CNF.LRAT`, while BDD extension variables are introduced via
Tseitin / ITE defining clauses verified to be blocked (hence valid RAT) steps.

## Main definitions

- `Papers.arxiv_2304_04292.iteDefHH`, `iteDefLH`, `iteDefHL`, `iteDefLL`: the four Tseitin/ITE
  defining clauses encoding `z ↔ ITE(x, h, ℓ)` for a BDD node.
- `Papers.arxiv_2304_04292.ExtStep`: proof steps (`addSinkDef`, `addIteDef`, `addRup`, `del`,
  `addEmpty`).
- `Papers.arxiv_2304_04292.checkExtSteps`, `checkExtRefutation`: executable checkers layered on
  `Cslib.Logic.PL.CNF.propagateHints`.
- `Papers.arxiv_2304_04292.IsBlockedClause`: syntactic blocked-clause (RAT) property.
- `Papers.arxiv_2304_04292.ProofState`: stateful proof builder maintaining a verified `ExtStep`
  log, active clause database, fresh clause-ID counter, and fresh variable counter.

## Main results

- `Papers.arxiv_2304_04292.eval_iteDef_iff`: an assignment satisfies the four ITE defining
  clauses if and only if `σ z = if σ x then σ h else σ ℓ`.
- `Papers.arxiv_2304_04292.iteDef_isBlocked_sequence`: introducing the four ITE defining clauses
  for a fresh variable `z` is a sequence of blocked (hence RAT) clause additions.
- `Papers.arxiv_2304_04292.not_satisfiable_of_checkExtRefutation`: soundness of the extended
  clausal proof checker (`¬ φ.Satisfiable`).
- `Papers.arxiv_2304_04292.checkLRAT_of_rupRefutation`: compatibility with
  `Cslib.Logic.PL.CNF.checkLRAT` on extension-free RUP/deletion proofs.
-/

public section

namespace Papers.arxiv_2304_04292

open Std.Tactic.BVDecide (LRAT.IntAction)
open Cslib.Logic.PL (Literal Clause CNF)

/-! ### BDD Node Extension Defining Clauses and Blocked/RAT Property -/

section ExtensionClauses

/-- Unit defining clause `[(z, b)]` fixing a constant extension variable `z ↔ b`. -/
def sinkDefClause (z : ℕ) (b : Bool) : Clause ℕ :=
  [(z, b)]

/-- Defining clause `¬x ∨ ¬h ∨ z` (`x ∧ h → z`) for `z ↔ ITE(x, h, ℓ)`. -/
def iteDefHH (x h z : ℕ) : Clause ℕ :=
  [(x, false), (h, false), (z, true)]

/-- Defining clause `x ∨ ¬ℓ ∨ z` (`¬x ∧ ℓ → z`) for `z ↔ ITE(x, h, ℓ)`. -/
def iteDefLH (x ℓ z : ℕ) : Clause ℕ :=
  [(x, true), (ℓ, false), (z, true)]

/-- Defining clause `¬x ∨ h ∨ ¬z` (`x ∧ ¬h → ¬z`) for `z ↔ ITE(x, h, ℓ)`. -/
def iteDefHL (x h z : ℕ) : Clause ℕ :=
  [(x, false), (h, true), (z, false)]

/-- Defining clause `x ∨ ℓ ∨ ¬z` (`¬x ∧ ¬ℓ → ¬z`) for `z ↔ ITE(x, h, ℓ)`. -/
def iteDefLL (x ℓ z : ℕ) : Clause ℕ :=
  [(x, true), (ℓ, true), (z, false)]

theorem mem_iteDefHH_iff {x h z : ℕ} {l : Literal ℕ} :
    l ∈ iteDefHH x h z ↔ l = (x, false) ∨ l = (h, false) ∨ l = (z, true) := by
  simp [iteDefHH]

theorem mem_iteDefLH_iff {x ℓ z : ℕ} {l : Literal ℕ} :
    l ∈ iteDefLH x ℓ z ↔ l = (x, true) ∨ l = (ℓ, false) ∨ l = (z, true) := by
  simp [iteDefLH]

theorem mem_iteDefHL_iff {x h z : ℕ} {l : Literal ℕ} :
    l ∈ iteDefHL x h z ↔ l = (x, false) ∨ l = (h, true) ∨ l = (z, false) := by
  simp [iteDefHL]

theorem mem_iteDefLL_iff {x ℓ z : ℕ} {l : Literal ℕ} :
    l ∈ iteDefLL x ℓ z ↔ l = (x, true) ∨ l = (ℓ, true) ∨ l = (z, false) := by
  simp [iteDefLL]

/-- Exact semantic characterization of `sinkDefClause`. -/
theorem eval_sinkDefClause_iff (σ : ℕ → Bool) (z : ℕ) (b : Bool) :
    (sinkDefClause z b).eval σ = true ↔ σ z = b := by
  simp [sinkDefClause]

/-- Exact semantic characterization of the four ITE defining clauses (`main.tex:328-331`):
`σ` satisfies all four clauses if and only if `σ z = if σ x then σ h else σ ℓ`. -/
theorem eval_iteDef_iff (σ : ℕ → Bool) (x h ℓ z : ℕ) :
    ((iteDefHH x h z).eval σ = true ∧
     (iteDefLH x ℓ z).eval σ = true ∧
     (iteDefHL x h z).eval σ = true ∧
     (iteDefLL x ℓ z).eval σ = true) ↔
    σ z = if σ x then σ h else σ ℓ := by
  simp only [iteDefHH, iteDefLH, iteDefHL, iteDefLL, Clause.eval_cons, Clause.eval_nil,
    Cslib.Logic.PL.Literal.eval_mk, Bool.or_false]
  cases σ x <;> cases σ h <;> cases σ ℓ <;> cases σ z <;> decide

/-- A clause `c` is a syntactic tautology when it contains a complementary pair `l` and
`l.negate`. -/
def ClauseTautology (c : Clause ℕ) : Prop :=
  ∃ l ∈ c, Std.Sat.Literal.negate l ∈ c

/-- A clause `c` is **blocked** on pivot literal `p ∈ c` with respect to a clause set `db` when
every clause `d ∈ db` containing `p.negate` produces a tautological resolvent with `c` on `p`
(i.e. contains some `q ≠ p.negate` whose complement lies in `c`). Every blocked clause is a valid
RAT addition in DRAT/LRAT. -/
def IsBlockedClause (db : List (ℕ × Clause ℕ)) (c : Clause ℕ) (p : Literal ℕ) : Prop :=
  p ∈ c ∧ ∀ e ∈ db, Std.Sat.Literal.negate p ∈ e.2 →
    ∃ l ∈ c, l ≠ p ∧ Std.Sat.Literal.negate l ∈ e.2

/-- Whether variable `z` does not appear in any clause of `db`. -/
def varFreshInDB (db : List (ℕ × Clause ℕ)) (z : ℕ) : Bool :=
  db.all fun e => e.2.all fun l => l.1 != z

theorem varFreshInDB_eq_true_iff (db : List (ℕ × Clause ℕ)) (z : ℕ) :
    varFreshInDB db z = true ↔ ∀ e ∈ db, ∀ l ∈ e.2, l.1 ≠ z := by
  simp [varFreshInDB, List.all_eq_true]

/-- A fresh sink defining clause `[(z, b)]` is blocked on `(z, b)`. -/
theorem sinkDef_isBlocked {db : List (ℕ × Clause ℕ)} {z : ℕ} (hfresh : varFreshInDB db z = true)
    (b : Bool) : IsBlockedClause db (sinkDefClause z b) (z, b) := by
  refine ⟨List.mem_cons_self, fun e he hmem => ?_⟩
  have hne := (varFreshInDB_eq_true_iff db z).mp hfresh e he _ hmem
  exact (hne rfl).elim

/-- **DRAT/RAT validity of BDD extension definitions** (`main.tex:325-331, 642`): when `z` is
fresh in `db` and distinct from `x, h, ℓ`, adding `iteDefHH`, `iteDefLH`, `iteDefHL`, `iteDefLL`
in order is a sequence of four blocked (hence RAT) clause additions. -/
theorem iteDef_isBlocked_sequence {db : List (ℕ × Clause ℕ)} {id₁ id₂ id₃ : ℕ}
    {z x h ℓ : ℕ} (hfresh : varFreshInDB db z = true)
    (hzx : z ≠ x) (hzh : z ≠ h) (hzℓ : z ≠ ℓ) :
    let db₁ := (id₁, iteDefHH x h z) :: db
    let db₂ := (id₂, iteDefLH x ℓ z) :: db₁
    let db₃ := (id₃, iteDefHL x h z) :: db₂
    IsBlockedClause db (iteDefHH x h z) (z, true) ∧
    IsBlockedClause db₁ (iteDefLH x ℓ z) (z, true) ∧
    IsBlockedClause db₂ (iteDefHL x h z) (z, false) ∧
    IsBlockedClause db₃ (iteDefLL x ℓ z) (z, false) := by
  have hfr := (varFreshInDB_eq_true_iff db z).mp hfresh
  have hnot_neg_db : ∀ e ∈ db, (z, false) ∉ e.2 := fun e he hm => hfr e he _ hm rfl
  have hnot_pos_db : ∀ e ∈ db, (z, true) ∉ e.2 := fun e he hm => hfr e he _ hm rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [iteDefHH], fun e he hm => (hnot_neg_db e he hm).elim⟩
  · refine ⟨by simp [iteDefLH], fun e he hm => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · simp only [iteDefHH, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2 | h3
      · exact (hzx (congrArg Prod.fst h1)).elim
      · exact (hzh (congrArg Prod.fst h2)).elim
      · exact (Bool.false_ne_true (congrArg Prod.snd h3)).elim
    · exact (hnot_neg_db e he' hm).elim
  · refine ⟨by simp [iteDefHL], fun e he hm => ?_⟩
    rcases List.mem_cons.mp he with rfl | he₁
    · exact ⟨(x, false), by simp [iteDefHL], fun heq => hzx (congrArg Prod.fst heq).symm,
        by simp [iteDefLH, Std.Sat.Literal.negate]⟩
    · rcases List.mem_cons.mp he₁ with rfl | he'
      · exact ⟨(h, true), by simp [iteDefHL], fun heq => hzh (congrArg Prod.fst heq).symm,
          by simp [iteDefHH, Std.Sat.Literal.negate]⟩
      · exact (hnot_pos_db e he' hm).elim
  · refine ⟨by simp [iteDefLL], fun e he hm => ?_⟩
    rcases List.mem_cons.mp he with rfl | he₂
    · simp only [iteDefHL, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2 | h3
      · exact (hzx (congrArg Prod.fst h1)).elim
      · exact (hzh (congrArg Prod.fst h2)).elim
      · exact (Bool.false_ne_true (congrArg Prod.snd h3).symm).elim
    · rcases List.mem_cons.mp he₂ with rfl | he₁
      · exact ⟨(ℓ, true), by simp [iteDefLL], fun heq => hzℓ (congrArg Prod.fst heq).symm,
          by simp [iteDefLH, Std.Sat.Literal.negate]⟩
      · rcases List.mem_cons.mp he₁ with rfl | he'
        · exact ⟨(x, true), by simp [iteDefLL], fun heq => hzx (congrArg Prod.fst heq).symm,
            by simp [iteDefHH, Std.Sat.Literal.negate]⟩
        · exact (hnot_pos_db e he' hm).elim

end ExtensionClauses

/-! ### Extended Clausal Proof Checker (`ExtStep`, `checkExtRefutation`) -/

section Checker

/-- A step in an extended clausal proof (combining hinted RUP steps, deletions, empty-clause
termination, and fresh BDD extension definitions) (`main.tex:325-335, 376-390, 617-626`). -/
inductive ExtStep where
  /-- Introduce fresh constant extension variable `z ↔ b` with clause ID `id`. -/
  | addSinkDef (id : ℕ) (z : ℕ) (b : Bool)
  /-- Introduce fresh BDD node extension variable `z ↔ ITE(x, h, ℓ)` with 4 clause IDs
  (`idHH`, `idLH`, `idHL`, `idLL`). -/
  | addIteDef (idHH idLH idHL idLL : ℕ) (z x h ℓ : ℕ)
  /-- Add a clause `c` with clause ID `id` justified by unit propagation along `hints`. -/
  | addRup (id : ℕ) (c : Clause ℕ) (hints : List ℕ)
  /-- Delete clauses with IDs in `ids` (garbage collection / clause reclamation). -/
  | del (ids : List ℕ)
  /-- Derive the empty clause with ID `id` justified by unit propagation along `hints`. -/
  | addEmpty (id : ℕ) (hints : List ℕ)

/-- Execute and check one non-terminal proof step against clause database `db`. -/
def stepDB (db : List (ℕ × Clause ℕ)) : ExtStep → Option (List (ℕ × Clause ℕ))
  | .addSinkDef id z b =>
    if varFreshInDB db z then some ((id, sinkDefClause z b) :: db) else none
  | .addIteDef idHH idLH idHL idLL z x h ℓ =>
    if varFreshInDB db z && (z != x) && (z != h) && (z != ℓ) then
      some ((idLL, iteDefLL x ℓ z) :: (idHL, iteDefHL x h z) ::
        (idLH, iteDefLH x ℓ z) :: (idHH, iteDefHH x h z) :: db)
    else none
  | .addRup id c hints =>
    if CNF.propagateHints db (c.map Std.Sat.Literal.negate) hints then some ((id, c) :: db)
    else none
  | .del ids =>
    some (db.filter fun e => !ids.contains e.1)
  | .addEmpty _ _ => none

/-- Execute and check a sequence of non-terminal proof steps starting from `db`. -/
def checkExtSteps : List (ℕ × Clause ℕ) → List ExtStep → Option (List (ℕ × Clause ℕ))
  | db, [] => some db
  | db, s :: rest =>
    match stepDB db s with
    | none => none
    | some db' => checkExtSteps db' rest

theorem checkExtSteps_nil (db : List (ℕ × Clause ℕ)) :
    checkExtSteps db [] = some db := by rfl

theorem checkExtSteps_append (db : List (ℕ × Clause ℕ)) (s₁ s₂ : List ExtStep) :
    checkExtSteps db (s₁ ++ s₂) =
      match checkExtSteps db s₁ with
      | none => none
      | some db' => checkExtSteps db' s₂ := by
  induction s₁ generalizing db with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, checkExtSteps]
    cases stepDB db s with
    | none => rfl
    | some db' => exact ih db'

/-- Execute and check an extended clausal refutation terminating at an `addEmpty` step. -/
def checkExtRefutationAux : List (ℕ × Clause ℕ) → List ExtStep → Bool
  | _, [] => false
  | db, .addEmpty _ hints :: _ => CNF.propagateHints db [] hints
  | db, s :: rest =>
    match stepDB db s with
    | none => false
    | some db' => checkExtRefutationAux db' rest

/-- **The extended clausal refutation checker** starting from `φ.lratDB`. -/
def checkExtRefutation (φ : CNF ℕ) (steps : List ExtStep) : Bool :=
  checkExtRefutationAux φ.lratDB steps

theorem checkExtRefutationAux_append_empty {db db' : List (ℕ × Clause ℕ)} {steps : List ExtStep}
    (hsteps : checkExtSteps db steps = some db') {id : ℕ} {hints : List ℕ}
    (hempty : CNF.propagateHints db' [] hints = true) :
    checkExtRefutationAux db (steps ++ [.addEmpty id hints]) = true := by
  induction steps generalizing db with
  | nil =>
    simp only [checkExtSteps] at hsteps
    cases hsteps
    simpa [checkExtRefutationAux] using hempty
  | cons s rest ih =>
    simp only [checkExtSteps] at hsteps
    cases hs : stepDB db s with
    | none =>
      rw [hs] at hsteps
      cases hsteps
    | some db₁ =>
      rw [hs] at hsteps
      cases s with
      | addEmpty _ _ => simp [stepDB] at hs
      | addSinkDef _ _ _ | addIteDef _ _ _ _ _ _ _ _ | addRup _ _ _ | del _ =>
        simp only [List.cons_append, checkExtRefutationAux, hs]
        exact ih hsteps

/-- Updating a variable absent from a clause preserves the clause's evaluation. -/
private theorem clause_eval_update_of_not_mem {c : Clause ℕ} {z : ℕ} (hz : ∀ l ∈ c, l.1 ≠ z)
    (σ : ℕ → Bool) (b : Bool) : c.eval (Function.update σ z b) = c.eval σ := by
  have hiff : c.eval (Function.update σ z b) = true ↔ c.eval σ = true := by
    simp only [Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hσ⟩ <;> refine ⟨l, hl, ?_⟩
    · rwa [Function.update_of_ne (hz l hl)] at hσ
    · rwa [Function.update_of_ne (hz l hl)]
  cases h1 : c.eval (Function.update σ z b) <;> cases h2 : c.eval σ <;> simp_all

/-- **Single-step soundness**: every accepted `stepDB` step extends any model `σ` of `db` to a
model `σ'` of `db'` agreeing with `σ` on all variables already present in `db`. -/
theorem stepDB_preserves_sat {db db' : List (ℕ × Clause ℕ)} {s : ExtStep}
    (hstep : stepDB db s = some db') {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) :
    ∃ σ' : ℕ → Bool,
      (∀ e ∈ db', e.2.eval σ' = true) ∧
      (∀ v, (∃ e ∈ db, ∃ l ∈ e.2, l.1 = v) → σ' v = σ v) := by
  cases s with
  | addSinkDef id z b =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hfresh
    cases hstep
    have hfr := (varFreshInDB_eq_true_iff db z).mp hfresh
    refine ⟨Function.update σ z b, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact (eval_sinkDefClause_iff _ z b).mpr (Function.update_self z b σ)
      · rw [clause_eval_update_of_not_mem (hfr e he') σ b]
        exact hdb e he'
    · rintro v ⟨e, he, l, hl, rfl⟩
      exact Function.update_of_ne (hfr e he l hl) b σ
  | addIteDef idHH idLH idHL idLL z x h ℓ =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hcond
    cases hstep
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    obtain ⟨⟨⟨hfresh, hzx⟩, hzh⟩, hzℓ⟩ := hcond
    have hfr := (varFreshInDB_eq_true_iff db z).mp hfresh
    let val : Bool := if σ x then σ h else σ ℓ
    let σ' : ℕ → Bool := Function.update σ z val
    have hσ'x : σ' x = σ x := Function.update_of_ne (Ne.symm hzx) val σ
    have hσ'h : σ' h = σ h := Function.update_of_ne (Ne.symm hzh) val σ
    have hσ'ℓ : σ' ℓ = σ ℓ := Function.update_of_ne (Ne.symm hzℓ) val σ
    have hite : σ' z = if σ' x then σ' h else σ' ℓ := by
      simp only [σ', val, Function.update_self, hσ'x, hσ'h, hσ'ℓ]
    have ⟨hHH, hLH, hHL, hLL⟩ := (eval_iteDef_iff σ' x h ℓ z).mpr hite
    refine ⟨σ', ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he₁
      · exact hLL
      · rcases List.mem_cons.mp he₁ with rfl | he₂
        · exact hHL
        · rcases List.mem_cons.mp he₂ with rfl | he₃
          · exact hLH
          · rcases List.mem_cons.mp he₃ with rfl | he'
            · exact hHH
            · rw [clause_eval_update_of_not_mem (hfr e he') σ val]
              exact hdb e he'
    · rintro v ⟨e, he, l, hl, rfl⟩
      exact Function.update_of_ne (hfr e he l hl) val σ
  | addRup id c hints =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hprop
    cases hstep
    refine ⟨σ, ?_, fun _ _ => rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact CNF.eval_of_propagateHints hdb hprop
    · exact hdb e he'
  | del ids =>
    simp only [stepDB, Option.some.injEq] at hstep
    subst hstep
    exact ⟨σ, fun e he => hdb e (List.mem_filter.mp he).1, fun _ _ => rfl⟩
  | addEmpty _ _ =>
    simp [stepDB] at hstep

/-- Every newly introduced extension variable in step `s` is at least `N`. -/
def ExtStep.extVarGe (N : ℕ) : ExtStep → Prop
  | .addSinkDef _ z _ => N ≤ z
  | .addIteDef _ _ _ _ z _ _ _ => N ≤ z
  | .addRup _ _ _ => True
  | .del _ => True
  | .addEmpty _ _ => True

/-- Single-step soundness preserving all variables strictly below `N`. -/
theorem stepDB_preserves_sat_below {db db' : List (ℕ × Clause ℕ)} {s : ExtStep} {N : ℕ}
    (hstep : stepDB db s = some db') (hge : s.extVarGe N) {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) :
    ∃ σ' : ℕ → Bool,
      (∀ e ∈ db', e.2.eval σ' = true) ∧
      (∀ v < N, σ' v = σ v) := by
  cases s with
  | addSinkDef id z b =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hfresh
    cases hstep
    have hfr := (varFreshInDB_eq_true_iff db z).mp hfresh
    have hNz : N ≤ z := hge
    refine ⟨Function.update σ z b, ?_, fun v hv => Function.update_of_ne (by omega) b σ⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact (eval_sinkDefClause_iff _ z b).mpr (Function.update_self z b σ)
    · rw [clause_eval_update_of_not_mem (hfr e he') σ b]
      exact hdb e he'
  | addIteDef idHH idLH idHL idLL z x h ℓ =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hcond
    cases hstep
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    obtain ⟨⟨⟨hfresh, hzx⟩, hzh⟩, hzℓ⟩ := hcond
    have hfr := (varFreshInDB_eq_true_iff db z).mp hfresh
    have hNz : N ≤ z := hge
    let val : Bool := if σ x then σ h else σ ℓ
    let σ' : ℕ → Bool := Function.update σ z val
    have hσ'x : σ' x = σ x := Function.update_of_ne (Ne.symm hzx) val σ
    have hσ'h : σ' h = σ h := Function.update_of_ne (Ne.symm hzh) val σ
    have hσ'ℓ : σ' ℓ = σ ℓ := Function.update_of_ne (Ne.symm hzℓ) val σ
    have hite : σ' z = if σ' x then σ' h else σ' ℓ := by
      simp only [σ', val, Function.update_self, hσ'x, hσ'h, hσ'ℓ]
    have ⟨hHH, hLH, hHL, hLL⟩ := (eval_iteDef_iff σ' x h ℓ z).mpr hite
    refine ⟨σ', ?_, fun v hv => Function.update_of_ne (by omega) val σ⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he₁
    · exact hLL
    · rcases List.mem_cons.mp he₁ with rfl | he₂
      · exact hHL
      · rcases List.mem_cons.mp he₂ with rfl | he₃
        · exact hLH
        · rcases List.mem_cons.mp he₃ with rfl | he'
          · exact hHH
          · rw [clause_eval_update_of_not_mem (hfr e he') σ val]
            exact hdb e he'
  | addRup id c hints =>
    simp only [stepDB] at hstep
    split_ifs at hstep with hprop
    cases hstep
    refine ⟨σ, ?_, fun _ _ => rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact CNF.eval_of_propagateHints hdb hprop
    · exact hdb e he'
  | del ids =>
    simp only [stepDB, Option.some.injEq] at hstep
    subst hstep
    exact ⟨σ, fun e he => hdb e (List.mem_filter.mp he).1, fun _ _ => rfl⟩
  | addEmpty _ _ =>
    simp [stepDB] at hstep

/-- Multi-step soundness preserving all variables strictly below `N`. -/
theorem checkExtSteps_preserves_sat_below {db db' : List (ℕ × Clause ℕ)} {steps : List ExtStep}
    {N : ℕ} (hsteps : checkExtSteps db steps = some db')
    (hge : ∀ s ∈ steps, s.extVarGe N) {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) :
    ∃ σ' : ℕ → Bool, (∀ e ∈ db', e.2.eval σ' = true) ∧ (∀ v < N, σ' v = σ v) := by
  induction steps generalizing db σ with
  | nil =>
    simp only [checkExtSteps, Option.some.injEq] at hsteps
    subst hsteps
    exact ⟨σ, hdb, fun _ _ => rfl⟩
  | cons s rest ih =>
    simp only [checkExtSteps] at hsteps
    cases hs : stepDB db s with
    | none =>
      rw [hs] at hsteps
      cases hsteps
    | some db₁ =>
      rw [hs] at hsteps
      obtain ⟨σ₁, hdb₁, hagree₁⟩ :=
        stepDB_preserves_sat_below hs (hge s List.mem_cons_self) hdb
      obtain ⟨σ₂, hdb₂, hagree₂⟩ :=
        ih hsteps (fun t ht => hge t (List.mem_cons_of_mem s ht)) hdb₁
      exact ⟨σ₂, hdb₂, fun v hv => (hagree₂ v hv).trans (hagree₁ v hv)⟩

/-- Multi-step soundness: any accepted prefix of steps extends any model of `db` to a model of
`db'`. -/
theorem checkExtSteps_preserves_sat {db db' : List (ℕ × Clause ℕ)} {steps : List ExtStep}
    (hsteps : checkExtSteps db steps = some db') {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) :
    ∃ σ' : ℕ → Bool, ∀ e ∈ db', e.2.eval σ' = true := by
  obtain ⟨σ', hdb', _⟩ := checkExtSteps_preserves_sat_below (N := 0) hsteps
    (fun s _ => by cases s <;> simp [ExtStep.extVarGe]) hdb
  exact ⟨σ', hdb'⟩

/-- **Refutation soundness of `checkExtRefutationAux`**: no model satisfies a database with an
accepted extended refutation. -/
theorem false_of_checkExtRefutationAux {db : List (ℕ × Clause ℕ)} {steps : List ExtStep}
    (href : checkExtRefutationAux db steps = true) {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) : False := by
  induction steps generalizing db σ with
  | nil =>
    simp [checkExtRefutationAux] at href
  | cons s rest ih =>
    cases s with
    | addEmpty id hints =>
      simp only [checkExtRefutationAux] at href
      exact CNF.false_of_propagateHints hdb (trail := []) (by simp) href
    | addSinkDef _ _ _ | addIteDef _ _ _ _ _ _ _ _ | addRup _ _ _ | del _ =>
      simp only [checkExtRefutationAux] at href
      cases hs : stepDB db _ with
      | none =>
        rw [hs] at href
        cases href
      | some db₁ =>
        rw [hs] at href
        obtain ⟨σ₁, hdb₁, _⟩ := stepDB_preserves_sat hs hdb
        exact ih href hdb₁

/-- **Soundness of the extended clausal proof checker** (`main.tex:325-335, 455-458`): any CNF
formula `φ` with an accepted extended clausal refutation is unsatisfiable. -/
theorem not_satisfiable_of_checkExtRefutation {φ : CNF ℕ} {steps : List ExtStep}
    (href : checkExtRefutation φ steps = true) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine false_of_checkExtRefutationAux href (σ := σ) ?_
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show e ∈ φ.zipIdx.map fun e => (e.2 + 1, e.1) from he)
  exact (CNF.eval_eq_true_iff σ φ).mp hσ _
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))

/-- Every step in `steps` is an extension-free LRAT action (`addRup`, `del`, or `addEmpty`). -/
def ExtStep.isPureLRAT : ExtStep → Bool
  | .addRup _ _ _ => true
  | .del _ => true
  | .addEmpty _ _ => true
  | .addSinkDef _ _ _ => false
  | .addIteDef _ _ _ _ _ _ _ _ => false

/-- Translate an extension-free `ExtStep` to a Lean core `Std.Tactic.BVDecide.LRAT.IntAction`. -/
def ExtStep.toLRATAction : ExtStep → LRAT.IntAction
  | .addRup id c hints =>
    .addRup id (Cslib.Logic.PL.Clause.toDIMACS c) hints.toArray
  | .del ids => .del ids.toArray
  | .addEmpty id hints => .addEmpty id hints.toArray
  | .addSinkDef id _ _ => .del #[id]
  | .addIteDef idHH _ _ _ _ _ _ _ => .del #[idHH]

/-- **Compatibility with `Cslib.Logic.PL.CNF.checkLRAT`** (`main.tex:384-390`): an extension-free
refutation accepted by `checkExtRefutation` translates directly into an `Array LRAT.IntAction`
accepted by `CslibFrontier`'s kernel-reducible `checkLRAT`. -/
theorem checkLRAT_of_rupRefutation {φ : CNF ℕ} {steps : List ExtStep}
    (hpure : ∀ s ∈ steps, s.isPureLRAT = true)
    (href : checkExtRefutation φ steps = true) :
    φ.checkLRAT (steps.map ExtStep.toLRATAction).toArray = true := by
  suffices ∀ (db : List (ℕ × Clause ℕ)) (ss : List ExtStep),
      (∀ s ∈ ss, s.isPureLRAT = true) →
      checkExtRefutationAux db ss = true →
      CNF.checkLRATAux db (ss.map ExtStep.toLRATAction) = true by
    exact this φ.lratDB steps hpure href
  intro db ss
  induction ss generalizing db with
  | nil =>
    intro _ h
    simp [checkExtRefutationAux] at h
  | cons s rest ih =>
    intro hp h
    have hs := hp s List.mem_cons_self
    have hrest : ∀ t ∈ rest, t.isPureLRAT = true :=
      fun t ht => hp t (List.mem_cons_of_mem s ht)
    cases s with
    | addSinkDef _ _ _ | addIteDef _ _ _ _ _ _ _ _ =>
      simp [ExtStep.isPureLRAT] at hs
    | addEmpty id hints =>
      simp only [List.map_cons, ExtStep.toLRATAction, CNF.checkLRATAux]
      simp only [checkExtRefutationAux] at h
      simpa using h
    | addRup id c hints =>
      simp only [checkExtRefutationAux, stepDB] at h
      split_ifs at h with hprop
      simp only [List.map_cons, ExtStep.toLRATAction, CNF.checkLRATAux,
        Cslib.Logic.PL.Clause.ofDIMACS_toDIMACS, Bool.and_eq_true]
      exact ⟨by simpa using hprop, ih _ hrest h⟩
    | del ids =>
      simp only [checkExtRefutationAux, stepDB] at h
      simp only [List.map_cons, ExtStep.toLRATAction, CNF.checkLRATAux]
      exact ih _ hrest h

end Checker

/-! ### Stateful Proof Builder (`ProofState`) -/

section ProofStateAPI

/-- A verified clausal proof state extending `φ : CNF ℕ` with fresh ID and variable bounds. -/
structure ProofState (φ : CNF ℕ) where
  /-- Emitted sequence of extended clausal proof steps. -/
  steps : List ExtStep
  /-- Resulting active numbered clause database. -/
  db : List (ℕ × Clause ℕ)
  /-- Strictly fresh clause-ID counter (every ID in `db` is `< nextId`). -/
  nextId : ℕ
  /-- Strictly fresh variable counter (every variable in `φ` and `db` is `< nextVar`). -/
  nextVar : ℕ
  /-- Initial variable reserve bound: all newly added extension variables are `≥ initBound`. -/
  initBound : ℕ
  /-- `initBound ≤ nextVar`. -/
  initBound_le : initBound ≤ nextVar
  /-- The emitted steps check cleanly from `φ.lratDB` and produce `db`. -/
  valid : checkExtSteps φ.lratDB steps = some db
  /-- Every emitted extension step introduces variables `≥ initBound`. -/
  extVarGe : ∀ s ∈ steps, s.extVarGe initBound
  /-- Every clause ID in `db` is strictly less than `nextId`. -/
  id_lt : ∀ e ∈ db, e.1 < nextId
  /-- Every variable appearing in `db` is strictly less than `nextVar`. -/
  var_lt : ∀ e ∈ db, ∀ l ∈ e.2, l.1 < nextVar
  /-- Every original input variable of `φ` is strictly less than `nextVar`. -/
  origVar_lt : ∀ v ∈ φ.vars, v < nextVar

/-- Compute an upper bound strictly greater than every variable in `φ`. -/
def maxVarBound (φ : CNF ℕ) : ℕ :=
  φ.vars.foldl max 0 + 1

private theorem lt_foldl_max_succ (xs : List ℕ) (a : ℕ) :
    (∀ x ∈ xs, x < xs.foldl max a + 1) ∧ a < xs.foldl max a + 1 := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ h => by simp at h, Nat.lt_succ_self a⟩
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact lt_of_le_of_lt (le_max_right a x) h2
      · exact h1 x hys
    · exact lt_of_le_of_lt (le_max_left a y) h2

/-- Initial proof state for an input CNF `φ` reserving all variables `< bound` (with
`maxVarBound φ ≤ bound`) as problem variables before extension variables begin. -/
def ProofState.initWithBound (φ : CNF ℕ) (bound : ℕ) : ProofState φ where
  steps := []
  db := φ.lratDB
  nextId := φ.length + 1
  nextVar := max (maxVarBound φ) bound
  initBound := max (maxVarBound φ) bound
  initBound_le := le_rfl
  valid := rfl
  extVarGe := fun _ h => by simp at h
  id_lt := fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlen : p.2 < φ.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    exact Nat.add_lt_add_right hlen 1
  var_lt := fun e he l hl => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hp_mem : p.1 ∈ φ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    have hlv : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨p.1, hp_mem, l.2, hl⟩
    exact lt_of_lt_of_le ((lt_foldl_max_succ φ.vars 0).1 l.1 hlv) (le_max_left _ _)
  origVar_lt := fun v hv => lt_of_lt_of_le ((lt_foldl_max_succ φ.vars 0).1 v hv) (le_max_left _ _)

/-- Initial proof state for an input CNF `φ`. -/
def ProofState.init (φ : CNF ℕ) : ProofState φ :=
  ProofState.initWithBound φ 0

/-- Every satisfying assignment `σ₀` of `φ` extends to a model `σ` of `st.db` agreeing with `σ₀`
on all variables strictly below `st.initBound`. -/
theorem ProofState.model_extends {φ : CNF ℕ} (st : ProofState φ) {σ₀ : ℕ → Bool}
    (hσ₀ : φ.eval σ₀ = true) :
    ∃ σ : ℕ → Bool, (∀ e ∈ st.db, e.2.eval σ = true) ∧ (∀ v < st.initBound, σ v = σ₀ v) := by
  refine checkExtSteps_preserves_sat_below st.valid st.extVarGe ?_
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show e ∈ φ.zipIdx.map fun e => (e.2 + 1, e.1) from he)
  exact (CNF.eval_eq_true_iff σ₀ φ).mp hσ₀ _
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))

/-- Monotonicity relation: `st₂` extends `st₁` without overwriting any active clause lookups. -/
structure ProofState.Extends {φ : CNF ℕ} (st₁ st₂ : ProofState φ) : Prop where
  /-- Fresh clause-ID counter is nondecreasing. -/
  nextId_le : st₁.nextId ≤ st₂.nextId
  /-- Fresh variable counter is nondecreasing. -/
  nextVar_le : st₁.nextVar ≤ st₂.nextVar
  /-- Reserved initial variable bound is preserved. -/
  initBound_eq : st₁.initBound = st₂.initBound
  /-- Every active clause lookup in `st₁` persists in `st₂`. -/
  lookup_mono : ∀ id c, st₁.db.lookup id = some c → st₂.db.lookup id = some c

theorem ProofState.Extends.refl {φ : CNF ℕ} (st : ProofState φ) : st.Extends st :=
  ⟨le_rfl, le_rfl, rfl, fun _ _ h => h⟩

theorem ProofState.Extends.trans {φ : CNF ℕ} {st₁ st₂ st₃ : ProofState φ}
    (h₁₂ : st₁.Extends st₂) (h₂₃ : st₂.Extends st₃) : st₁.Extends st₃ :=
  ⟨le_trans h₁₂.nextId_le h₂₃.nextId_le, le_trans h₁₂.nextVar_le h₂₃.nextVar_le,
    h₁₂.initBound_eq.trans h₂₃.initBound_eq,
    fun id c h => h₂₃.lookup_mono id c (h₁₂.lookup_mono id c h)⟩

private theorem mem_of_lookup_eq_some {db : List (ℕ × Clause ℕ)} {k : ℕ} {d : Clause ℕ}
    (h : db.lookup k = some d) : (k, d) ∈ db := by
  obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp h
  simp [hl]

/-- Helper: prepending a clause with ID `≥ st.nextId` preserves all existing `db.lookup` hits. -/
private theorem lookup_cons_of_lt {db : List (ℕ × Clause ℕ)} {id₀ : ℕ}
    (hids : ∀ e ∈ db, e.1 < id₀) {id : ℕ} (hid : id₀ ≤ id) (c : Clause ℕ) :
    ∀ k d, db.lookup k = some d → ((id, c) :: db).lookup k = some d := by
  intro k d hkd
  have hmem : (k, d) ∈ db := mem_of_lookup_eq_some hkd
  have hklt : k < id₀ := hids (k, d) hmem
  have hne : (k == id) = false := beq_false_of_ne (by omega)
  simp [List.lookup, hne, hkd]

/-- Append a verified `addSinkDef` step introducing fresh extension variable `z = st.nextVar`. -/
def ProofState.addSinkDef {φ : CNF ℕ} (st : ProofState φ) (b : Bool) : ProofState φ :=
  let id := st.nextId
  let z := st.nextVar
  let s := ExtStep.addSinkDef id z b
  have hfresh : varFreshInDB st.db z = true :=
    (varFreshInDB_eq_true_iff st.db z).mpr fun e he l hl => Nat.ne_of_lt (st.var_lt e he l hl)
  { steps := st.steps ++ [s]
    db := (id, sinkDefClause z b) :: st.db
    nextId := id + 1
    nextVar := z + 1
    initBound := st.initBound
    initBound_le := Nat.le_succ_of_le st.initBound_le
    valid := by
      rw [checkExtSteps_append, st.valid]
      simp [checkExtSteps, stepDB, s, hfresh]
    extVarGe := fun t ht => by
      rcases List.mem_append.mp ht with h1 | h2
      · exact st.extVarGe t h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact st.initBound_le
    id_lt := fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact Nat.lt_succ_self id
      · exact Nat.lt_succ_of_lt (st.id_lt e he')
    var_lt := fun e he l hl => by
      rcases List.mem_cons.mp he with rfl | he'
      · simp only [sinkDefClause, List.mem_singleton] at hl
        subst hl
        exact Nat.lt_succ_self z
      · exact Nat.lt_succ_of_lt (st.var_lt e he' l hl)
    origVar_lt := fun v hv => Nat.lt_succ_of_lt (st.origVar_lt v hv) }

theorem ProofState.extends_addSinkDef {φ : CNF ℕ} (st : ProofState φ) (b : Bool) :
    st.Extends (st.addSinkDef b) :=
  ⟨Nat.le_succ _, Nat.le_succ _, rfl, lookup_cons_of_lt st.id_lt le_rfl _⟩

@[simp] theorem ProofState.nextVar_addSinkDef {φ : CNF ℕ} (st : ProofState φ) (b : Bool) :
    (st.addSinkDef b).nextVar = st.nextVar + 1 := by rfl

@[simp] theorem ProofState.nextId_addSinkDef {φ : CNF ℕ} (st : ProofState φ) (b : Bool) :
    (st.addSinkDef b).nextId = st.nextId + 1 := by rfl

theorem ProofState.lookup_addSinkDef {φ : CNF ℕ} (st : ProofState φ) (b : Bool) :
    (st.addSinkDef b).db.lookup st.nextId = some [(st.nextVar, b)] := by
  simp [ProofState.addSinkDef, sinkDefClause]

/-- Append a verified `addIteDef` step introducing fresh extension variable `z = st.nextVar`
representing `ITE(x, h, ℓ)`. Clause IDs are `st.nextId`, `+1`, `+2`, `+3` for `HH`, `LH`, `HL`,
`LL`. -/
def ProofState.addIteDef {φ : CNF ℕ} (st : ProofState φ) (x h ℓ : ℕ)
    (hx : x < st.nextVar) (hh : h < st.nextVar) (hℓ : ℓ < st.nextVar) : ProofState φ :=
  let id := st.nextId
  let z := st.nextVar
  let s := ExtStep.addIteDef id (id + 1) (id + 2) (id + 3) z x h ℓ
  have hfresh : varFreshInDB st.db z = true :=
    (varFreshInDB_eq_true_iff st.db z).mpr fun e he l hl => Nat.ne_of_lt (st.var_lt e he l hl)
  have hzx : (z != x) = true := bne_iff_ne.mpr (Nat.ne_of_gt hx)
  have hzh : (z != h) = true := bne_iff_ne.mpr (Nat.ne_of_gt hh)
  have hzℓ : (z != ℓ) = true := bne_iff_ne.mpr (Nat.ne_of_gt hℓ)
  { steps := st.steps ++ [s]
    db := (id + 3, iteDefLL x ℓ z) :: (id + 2, iteDefHL x h z) ::
          (id + 1, iteDefLH x ℓ z) :: (id, iteDefHH x h z) :: st.db
    nextId := id + 4
    nextVar := z + 1
    initBound := st.initBound
    initBound_le := Nat.le_succ_of_le st.initBound_le
    valid := by
      rw [checkExtSteps_append, st.valid]
      simp [checkExtSteps, stepDB, s, hfresh, hzx, hzh, hzℓ]
    extVarGe := fun t ht => by
      rcases List.mem_append.mp ht with h1 | h2
      · exact st.extVarGe t h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact st.initBound_le
    id_lt := fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · omega
          · rcases List.mem_cons.mp h3 with rfl | h4
            · omega
            · have := st.id_lt e h4; omega
    var_lt := fun e he l hl => by
      rcases List.mem_cons.mp he with rfl | h1
      · simp only [iteDefLL, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp only [iteDefHL, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · simp only [iteDefLH, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> omega
          · rcases List.mem_cons.mp h3 with rfl | h4
            · simp only [iteDefHH, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · exact Nat.lt_succ_of_lt (st.var_lt e h4 l hl)
    origVar_lt := fun v hv => Nat.lt_succ_of_lt (st.origVar_lt v hv) }

theorem ProofState.extends_addIteDef {φ : CNF ℕ} (st : ProofState φ) (x h ℓ : ℕ)
    (hx : x < st.nextVar) (hh : h < st.nextVar) (hℓ : ℓ < st.nextVar) :
    st.Extends (st.addIteDef x h ℓ hx hh hℓ) := by
  refine ⟨by simp [ProofState.addIteDef], by simp [ProofState.addIteDef], rfl, fun k d hkd => ?_⟩
  have hmem : (k, d) ∈ st.db := mem_of_lookup_eq_some hkd
  have hklt : k < st.nextId := st.id_lt (k, d) hmem
  have h3 : (k == st.nextId + 3) = false := beq_false_of_ne (by omega)
  have h2 : (k == st.nextId + 2) = false := beq_false_of_ne (by omega)
  have h1 : (k == st.nextId + 1) = false := beq_false_of_ne (by omega)
  have h0 : (k == st.nextId) = false := beq_false_of_ne (by omega)
  simp [ProofState.addIteDef, List.lookup, h3, h2, h1, h0, hkd]

@[simp] theorem ProofState.nextVar_addIteDef {φ : CNF ℕ} (st : ProofState φ) (x h ℓ : ℕ)
    (hx : x < st.nextVar) (hh : h < st.nextVar) (hℓ : ℓ < st.nextVar) :
    (st.addIteDef x h ℓ hx hh hℓ).nextVar = st.nextVar + 1 := by rfl

@[simp] theorem ProofState.nextId_addIteDef {φ : CNF ℕ} (st : ProofState φ) (x h ℓ : ℕ)
    (hx : x < st.nextVar) (hh : h < st.nextVar) (hℓ : ℓ < st.nextVar) :
    (st.addIteDef x h ℓ hx hh hℓ).nextId = st.nextId + 4 := by rfl

theorem ProofState.lookup_addIteDef {φ : CNF ℕ} (st : ProofState φ) (x h ℓ : ℕ)
    (hx : x < st.nextVar) (hh : h < st.nextVar) (hℓ : ℓ < st.nextVar) :
    let st' := st.addIteDef x h ℓ hx hh hℓ
    st'.db.lookup st.nextId = some (iteDefHH x h st.nextVar) ∧
    st'.db.lookup (st.nextId + 1) = some (iteDefLH x ℓ st.nextVar) ∧
    st'.db.lookup (st.nextId + 2) = some (iteDefHL x h st.nextVar) ∧
    st'.db.lookup (st.nextId + 3) = some (iteDefLL x ℓ st.nextVar) := by
  have hne01 : (st.nextId == st.nextId + 1) = false := beq_false_of_ne (by omega)
  have hne02 : (st.nextId == st.nextId + 2) = false := beq_false_of_ne (by omega)
  have hne03 : (st.nextId == st.nextId + 3) = false := beq_false_of_ne (by omega)
  have hne12 : (st.nextId + 1 == st.nextId + 2) = false := beq_false_of_ne (by omega)
  have hne13 : (st.nextId + 1 == st.nextId + 3) = false := beq_false_of_ne (by omega)
  have hne23 : (st.nextId + 2 == st.nextId + 3) = false := beq_false_of_ne (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ProofState.addIteDef, List.lookup, hne01, hne02, hne03, hne12, hne13, hne23]

/-- Append a verified `addRup` step deriving clause `c` by unit propagation along `hints`. -/
def ProofState.addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ) (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) : ProofState φ :=
  let id := st.nextId
  { steps := st.steps ++ [.addRup id c hints]
    db := (id, c) :: st.db
    nextId := id + 1
    nextVar := st.nextVar
    initBound := st.initBound
    initBound_le := st.initBound_le
    valid := by
      rw [checkExtSteps_append, st.valid]
      simp [checkExtSteps, stepDB, hprop]
    extVarGe := fun t ht => by
      rcases List.mem_append.mp ht with h1 | h2
      · exact st.extVarGe t h1
      · simp only [List.mem_singleton] at h2
        subst h2
        trivial
    id_lt := fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact Nat.lt_succ_self id
      · exact Nat.lt_succ_of_lt (st.id_lt e he')
    var_lt := fun e he l hl => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact hvars l hl
      · exact st.var_lt e he' l hl
    origVar_lt := st.origVar_lt }

theorem ProofState.extends_addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ) (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) :
    st.Extends (st.addRup c hints hprop hvars) :=
  ⟨Nat.le_succ _, le_rfl, rfl, lookup_cons_of_lt st.id_lt le_rfl c⟩

@[simp] theorem ProofState.nextVar_addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ)
    (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) :
    (st.addRup c hints hprop hvars).nextVar = st.nextVar := by rfl

@[simp] theorem ProofState.nextId_addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ)
    (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) :
    (st.addRup c hints hprop hvars).nextId = st.nextId + 1 := by rfl

theorem ProofState.lookup_addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ) (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) :
    (st.addRup c hints hprop hvars).db.lookup st.nextId = some c := by
  simp [ProofState.addRup]

theorem ProofState.steps_addRup {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ) (hints : List ℕ)
    (hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) hints = true)
    (hvars : ∀ l ∈ c, l.1 < st.nextVar) :
    (st.addRup c hints hprop hvars).steps = st.steps ++ [.addRup st.nextId c hints] := by
  rfl

/-- Delete clauses with IDs in `ids` (`main.tex:621-626`), preserving all surviving lookups and
proof validity. -/
def ProofState.delete {φ : CNF ℕ} (st : ProofState φ) (ids : List ℕ) : ProofState φ where
  steps := st.steps ++ [.del ids]
  db := st.db.filter fun e => !ids.contains e.1
  nextId := st.nextId
  nextVar := st.nextVar
  initBound := st.initBound
  initBound_le := st.initBound_le
  valid := by
    rw [checkExtSteps_append, st.valid]
    simp [checkExtSteps, stepDB]
  extVarGe := fun t ht => by
    rcases List.mem_append.mp ht with h1 | h2
    · exact st.extVarGe t h1
    · simp only [List.mem_singleton] at h2
      subst h2
      trivial
  id_lt := fun e he => st.id_lt e (List.mem_filter.mp he).1
  var_lt := fun e he => st.var_lt e (List.mem_filter.mp he).1
  origVar_lt := st.origVar_lt

/-- Close a `ProofState` with an `addEmpty` step, yielding a verified refutation and proving
`¬ φ.Satisfiable`. -/
theorem ProofState.closeEmpty {φ : CNF ℕ} (st : ProofState φ) (hints : List ℕ)
    (hempty : CNF.propagateHints st.db [] hints = true) :
    checkExtRefutation φ (st.steps ++ [.addEmpty st.nextId hints]) = true ∧ ¬ φ.Satisfiable := by
  have href : checkExtRefutation φ (st.steps ++ [.addEmpty st.nextId hints]) = true :=
    checkExtRefutationAux_append_empty st.valid hempty
  exact ⟨href, not_satisfiable_of_checkExtRefutation href⟩

/-- Monotonicity of `CNF.propagateHints` under database lookup inclusion. -/
theorem propagateHints_of_lookup_mono {db₁ db₂ : List (ℕ × Clause ℕ)}
    (hmono : ∀ id c, db₁.lookup id = some c → db₂.lookup id = some c)
    {t : List (Literal ℕ)} {hs : List ℕ}
    (h : CNF.propagateHints db₁ t hs = true) :
    CNF.propagateHints db₂ t hs = true := by
  induction hs generalizing t with
  | nil => simp [CNF.propagateHints_nil] at h
  | cons k rest ih =>
    simp only [CNF.propagateHints, CNF.propagateWith] at h ⊢
    cases hk : db₁.lookup k with
    | none =>
      rw [hk] at h
      cases h
    | some c =>
      rw [hk] at h
      rw [hmono k c hk]
      dsimp only at h ⊢
      cases hr : c.residual t with
      | empty => rfl
      | unit l =>
        rw [hr] at h
        exact ih h
      | other =>
        rw [hr] at h
        cases h

end ProofStateAPI

end Papers.arxiv_2304_04292
