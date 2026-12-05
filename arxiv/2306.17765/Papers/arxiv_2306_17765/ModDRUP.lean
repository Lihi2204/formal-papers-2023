module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.IntervalCases

/-!
# Reverse Unit Propagation and Modular DRUP Proofs

This module formalizes Reverse Unit Propagation (RUP), monolithic DRUP proofs, and modular DRUP
proofs from Section 4.1 (`sec:proofs`) of *Speculative SAT Modulo SAT* (`arXiv:2306.17765`),
built on `Cslib.Logic.PL.{Literal, Clause, CNF}` from `CslibFrontier.Logics.Propositional.CNF`.

## Main definitions

* `RUPDerives`, `IsRUP`: inductive unit-propagation conflict derivation and RUP entailment
  `Γ ⊢_UP cls`.
* `chkRup`: computable MiniSAT-style unit-propagation checker returning a core subset of clauses
  justifying an RUP step, proved both sound and complete with respect to `IsRUP`.
* `DRUPStep`, `drupActive`, `drupAsserted`, `ValidDRUP`: monolithic DRUP clausal refutations.
* `ModuleIdx`, `ModDRUPStep`, `modActiveClauses`, `modAsserted`: modular DRUP steps and active
  clause sets (`act_clauses`, `asserted`).
* `ValidModDRUP`: literal Section 4.1 validity (copy condition `act_clauses(π^i, src) ⊢_UP cls`).
* `ValidModDRUPStrict`: membership-checked modular DRUP validity matching Section 4.1's lock-step
  validator (`cls ∈ act_clauses(π^i, src)`).
* `modDRUP2DRUP`: conversion of a modular DRUP proof to a monolithic DRUP proof.

## Main results

* `modDRUP_unsat` (Theorem 2, `main.tex:629-631`): soundness of valid modular DRUP proofs under
  standard Lean axioms (proved for literal `ValidModDRUP`, hence also `ValidModDRUPStrict`).
* `modDRUP2DRUP_literal_counterexample_rup`, `modDRUP2DRUP_literal_counterexample_bot`: compiling
  counterexamples showing that Lemma 1 (`main.tex:643-646`) fails under the literal RUP-only copy
  condition (`main.tex:624`).
* `modDRUP2DRUP_valid` (repaired Lemma 1, `main.tex:643-646`): under the membership copy condition
  (`main.tex:648`), `modDRUP2DRUP` produces a valid monolithic DRUP refutation.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section RUP

variable {V : Type*}

/-- Unit propagation from clause database `db` and literal trail `T` derives a conflict. -/
inductive RUPDerives (db : CNF V) : List (Literal V) → Prop where
  /-- Some clause in `db` has all its literals falsified by `T`. -/
  | conflict {T : List (Literal V)} {c : Clause V} (hc : c ∈ db)
      (hf : ∀ l ∈ c, l.negate ∈ T) : RUPDerives db T
  /-- The trail `T` contains complementary literals. -/
  | contra {T : List (Literal V)} {l : Literal V} (h1 : l ∈ T) (h2 : l.negate ∈ T) :
      RUPDerives db T
  /-- A clause `c ∈ db` is unit for `l` under `T`, propagating `l` onto `T`. -/
  | unit {T : List (Literal V)} {c : Clause V} {l : Literal V} (hc : c ∈ db) (hl : l ∈ c)
      (hf : ∀ l' ∈ c, l' ≠ l → l'.negate ∈ T) (hnext : RUPDerives db (l :: T)) :
      RUPDerives db T

/-- Clause `c` is a Reverse Unit Propagation (RUP) clause of `db` (`db ⊢_UP c`): asserting the
negation of every literal of `c` derives a conflict by unit propagation from `db`. -/
@[expose] def IsRUP (db : CNF V) (c : Clause V) : Prop :=
  RUPDerives db (c.map Std.Sat.Literal.negate)

/-- `RUPDerives` is monotone in the clause database. -/
theorem RUPDerives.mono_db {db₁ db₂ : CNF V} {T : List (Literal V)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) (h : RUPDerives db₁ T) : RUPDerives db₂ T := by
  induction h with
  | conflict hc hf => exact .conflict (hsub _ hc) hf
  | contra h1 h2 => exact .contra h1 h2
  | unit hc hl hf _ ih => exact .unit (hsub _ hc) hl hf ih

/-- `RUPDerives` is monotone in the literal trail. -/
theorem RUPDerives.mono_trail {db : CNF V} {T₁ T₂ : List (Literal V)}
    (hsub : ∀ l ∈ T₁, l ∈ T₂) (h : RUPDerives db T₁) : RUPDerives db T₂ := by
  induction h generalizing T₂ with
  | conflict hc hf => exact .conflict hc fun l hl => hsub _ (hf l hl)
  | contra h1 h2 => exact .contra (hsub _ h1) (hsub _ h2)
  | unit hc hl hf _ ih =>
    refine .unit hc hl (fun l' hl' hne => hsub _ (hf l' hl' hne)) (ih ?_)
    intro x hx
    cases hx with
    | head => exact List.mem_cons_self
    | tail _ hxt => exact List.mem_cons_of_mem _ (hsub _ hxt)

/-- `IsRUP` is monotone in the clause database. -/
theorem IsRUP.mono {db₁ db₂ : CNF V} {c : Clause V}
    (hsub : ∀ d ∈ db₁, d ∈ db₂) (h : IsRUP db₁ c) : IsRUP db₂ c :=
  RUPDerives.mono_db hsub h

/-- Any clause already present in `db` is trivially an RUP clause of `db`. -/
theorem isRUP_of_mem {db : CNF V} {c : Clause V} (hc : c ∈ db) : IsRUP db c :=
  .conflict hc fun _ hl => List.mem_map_of_mem hl

/-- Any superclause of an RUP clause is also an RUP clause. -/
theorem IsRUP.of_subset {db : CNF V} {c₁ c₂ : Clause V}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (h : IsRUP db c₁) : IsRUP db c₂ :=
  RUPDerives.mono_trail (fun _ hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map_of_mem (hsub l hl)) h

/-- Soundness of unit-propagation conflict derivation. -/
theorem RUPDerives.false_of_eval {db : CNF V} {T : List (Literal V)} (h : RUPDerives db T)
    {σ : V → Bool} (hdb : db.eval σ = true) (hT : ∀ l ∈ T, Literal.eval σ l = true) : False := by
  induction h with
  | conflict hc hf =>
    have hcσ := (CNF.eval_eq_true_iff σ db).1 hdb _ hc
    obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).1 hcσ
    have hneg := hT l.negate (hf l hl)
    have hval : Literal.eval σ l = true := (Literal.eval_eq_true_iff σ l).2 hlσ
    rw [Literal.eval_negate, hval] at hneg
    exact Bool.noConfusion hneg
  | contra h1 h2 =>
    have hv1 := hT _ h1
    have hv2 := hT _ h2
    rw [Literal.eval_negate, hv1] at hv2
    exact Bool.noConfusion hv2
  | @unit _ c₀ l₀ hc hl hf _ ih =>
    have hcσ := (CNF.eval_eq_true_iff σ db).1 hdb c₀ hc
    obtain ⟨l', hl', hl'σ⟩ := (Clause.eval_eq_true_iff σ c₀).1 hcσ
    have hlσ : Literal.eval σ l₀ = true := by
      by_cases heq : l' = l₀
      · subst heq; exact (Literal.eval_eq_true_iff σ l').2 hl'σ
      · have hneg := hT l'.negate (hf l' hl' heq)
        have hval : Literal.eval σ l' = true := (Literal.eval_eq_true_iff σ l').2 hl'σ
        rw [Literal.eval_negate, hval] at hneg
        exact Bool.noConfusion hneg
    apply ih
    intro x hx
    cases hx with
    | head => exact hlσ
    | tail _ hxt => exact hT x hxt

/-- Soundness of RUP: every truth assignment satisfying `db` satisfies every RUP clause of `db`. -/
theorem eval_of_isRUP {db : CNF V} {c : Clause V} (h : IsRUP db c)
    {σ : V → Bool} (hdb : db.eval σ = true) : c.eval σ = true := by
  cases hce : c.eval σ with
  | true => rfl
  | false =>
    exfalso
    apply h.false_of_eval hdb
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    have hfalse := (Clause.eval_eq_false_iff σ c).1 hce l₀ hl₀
    rcases l₀ with ⟨v, b⟩
    cases b <;> simp [Literal.eval, Std.Sat.Literal.negate, hfalse]

/-- Resolvent of `c` with reason clause `r` on pivot literal `l` (removing `l.negate` from `c`
and `l` from `r`). -/
@[expose] def resolveClause [DecidableEq V] (c r : Clause V) (l : Literal V) : Clause V :=
  c.filter (· != l.negate) ++ r.filter (· != l)

/-- Resolving an RUP clause `c` with any clause `r ∈ db` containing `l` preserves `IsRUP db`. -/
theorem isRUP_resolve [DecidableEq V] {db : CNF V} {c r : Clause V} {l : Literal V}
    (hc : IsRUP db c) (hr : r ∈ db) (hl : l ∈ r) :
    IsRUP db (resolveClause c r l) := by
  refine .unit hr hl ?_ ?_
  · intro l' hl' hne
    refine List.mem_map.2 ⟨l', ?_, rfl⟩
    simp only [resolveClause, List.mem_append, List.mem_filter, bne_iff_ne]
    exact Or.inr ⟨hl', hne⟩
  · refine RUPDerives.mono_trail ?_ hc
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    by_cases hEq : u = l.negate
    · subst hEq
      rw [negate_negate]
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, ?_, rfl⟩)
      simp only [resolveClause, List.mem_append, List.mem_filter, bne_iff_ne]
      exact Or.inl ⟨hu, hEq⟩

/-- Every `RUPDerives` derivation is witnessed by a finite subset of clauses of `db`. -/
theorem RUPDerives.exists_core {db : CNF V} {T : List (Literal V)} (h : RUPDerives db T) :
    ∃ K : CNF V, (∀ c ∈ K, c ∈ db) ∧ RUPDerives K T := by
  induction h with
  | conflict hc hf =>
    exact ⟨[_], fun d hd => by simp only [List.mem_singleton] at hd; exact hd ▸ hc,
      .conflict List.mem_cons_self hf⟩
  | contra h1 h2 =>
    exact ⟨[], fun _ h => by simp at h, .contra h1 h2⟩
  | unit hc hl hf _ ih =>
    obtain ⟨K, hKsub, hKder⟩ := ih
    refine ⟨_ :: K, fun d hd => ?_,
      .unit List.mem_cons_self hl hf
        (RUPDerives.mono_db (fun d hd => List.mem_cons_of_mem _ hd) hKder)⟩
    cases hd with
    | head => exact hc
    | tail _ hdt => exact hKsub d hdt

/-- Any trail closed under unit propagation from `db` exhibits a conflict whenever `RUPDerives db T`
holds on a sub-trail `T`. -/
theorem RUPDerives.conflict_of_closed {db : CNF V} {T T' : List (Literal V)}
    (hder : RUPDerives db T) (hsub : ∀ l ∈ T, l ∈ T')
    (hclosed : ∀ c ∈ db, ∀ l ∈ c, (∀ l' ∈ c, l' ≠ l → l'.negate ∈ T') → l ∈ T') :
    (∃ l ∈ T', l.negate ∈ T') ∨ (∃ c ∈ db, ∀ l ∈ c, l.negate ∈ T') := by
  induction hder with
  | conflict hc hf => exact Or.inr ⟨_, hc, fun l hl => hsub _ (hf l hl)⟩
  | contra h1 h2 => exact Or.inl ⟨_, hsub _ h1, hsub _ h2⟩
  | unit hc hl hf _ ih =>
    apply ih
    intro x hx
    cases hx with
    | head => exact hclosed _ hc _ hl (fun l' hl' hne => hsub _ (hf l' hl' hne))
    | tail _ hxt => exact hsub _ hxt

end RUP

section CheckRUP

variable {V : Type*} [DecidableEq V]

/-- Search for a unit literal `(c, l)` in `db` under trail `T` such that `l ∉ T`, `l.negate ∉ T`,
and all other literals of `c` are falsified by `T`. -/
@[expose] def findUnitWithClause (db : CNF V) (T : List (Literal V)) :
    Option (Clause V × Literal V) :=
  db.findSome? fun c =>
    c.findSome? fun l =>
      if l ∉ T ∧ l.negate ∉ T ∧ ∀ l' ∈ c, l' ≠ l → l'.negate ∈ T then some (c, l) else none

private theorem findUnitWithClause_some_spec {db : CNF V} {T : List (Literal V)}
    {c : Clause V} {l : Literal V} (h : findUnitWithClause db T = some (c, l)) :
    c ∈ db ∧ l ∈ c ∧ l ∉ T ∧ l.negate ∉ T ∧ ∀ l' ∈ c, l' ≠ l → l'.negate ∈ T := by
  unfold findUnitWithClause at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, c', l₂, hdb, hres, _⟩ := h
  have hc' : c' ∈ db := by rw [hdb]; simp
  rw [List.findSome?_eq_some_iff] at hres
  obtain ⟨m₁, l', m₂, hc'eq, hif, _⟩ := hres
  have hl' : l' ∈ c' := by rw [hc'eq]; simp
  split at hif
  · rename_i hcond
    cases hif
    exact ⟨hc', hl', hcond.1, hcond.2.1, hcond.2.2⟩
  · cases hif

private theorem findUnitWithClause_none_spec {db : CNF V} {T : List (Literal V)}
    (h : findUnitWithClause db T = none) :
    ∀ c ∈ db, ∀ l ∈ c, l ∉ T → l.negate ∉ T → ∃ l' ∈ c, l' ≠ l ∧ l'.negate ∉ T := by
  intro c hc l hl h1 h2
  unfold findUnitWithClause at h
  rw [List.findSome?_eq_none_iff] at h
  have hcnone := h c hc
  rw [List.findSome?_eq_none_iff] at hcnone
  have hlnone := hcnone l hl
  by_contra hall
  push Not at hall
  have hpos : (if l ∉ T ∧ l.negate ∉ T ∧ ∀ l' ∈ c, l' ≠ l → l'.negate ∈ T
      then some (c, l) else none) = some (c, l) := ite_eq_left_iff.2 fun hnot =>
    absurd ⟨h1, h2, hall⟩ hnot
  rw [hpos] at hlnone
  cases hlnone

/-- Fuel-bounded unit-propagation core finder. Returns `some K` where `K ⊆ db` suffices to derive
a conflict from `T`, or `none` if no conflict is derived within `fuel` propagation steps. -/
@[expose] def chkRupAux (db : CNF V) : ℕ → List (Literal V) → Option (CNF V)
  | fuel, T =>
    if T.any (fun l => decide (l.negate ∈ T)) then
      some []
    else
      match db.find? (fun c => c.all (fun l => decide (l.negate ∈ T))) with
      | some c => some [c]
      | none =>
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match findUnitWithClause db T with
          | some (c, l) =>
            match chkRupAux db fuel (l :: T) with
            | some K => some (c :: K)
            | none => none
          | none => none

/-- Computable MiniSAT-style RUP checker returning a core subset `K ⊆ db` witnessing `IsRUP K c`
when `IsRUP db c` holds, or `none` otherwise. -/
@[expose] def chkRup (db : CNF V) (c : Clause V) : Option (CNF V) :=
  chkRupAux db (db.vars.dedup.length + 1) (c.map Std.Sat.Literal.negate)

private theorem chkRupAux_sound {db : CNF V} :
    ∀ {fuel : ℕ} {T : List (Literal V)} {K : CNF V},
      chkRupAux db fuel T = some K → (∀ d ∈ K, d ∈ db) ∧ RUPDerives K T := by
  intro fuel
  induction fuel with
  | zero =>
    intro T K h
    rw [chkRupAux] at h
    split at h
    · rename_i hcontra
      cases h
      simp only [List.any_eq_true, decide_eq_true_eq] at hcontra
      obtain ⟨l, hl1, hl2⟩ := hcontra
      exact ⟨fun _ hx => by simp at hx, .contra hl1 hl2⟩
    · cases hfind : db.find? (fun c => c.all (fun l => decide (l.negate ∈ T))) with
      | some c =>
        simp only [hfind] at h
        cases h
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [List.all_eq_true, decide_eq_true_eq] at hpred
        exact ⟨fun d hd => by simp only [List.mem_singleton] at hd; exact hd ▸ hmem,
          .conflict List.mem_cons_self hpred⟩
      | none =>
        simp only [hfind] at h
        cases h
  | succ fuel ih =>
    intro T K h
    rw [chkRupAux] at h
    split at h
    · rename_i hcontra
      cases h
      simp only [List.any_eq_true, decide_eq_true_eq] at hcontra
      obtain ⟨l, hl1, hl2⟩ := hcontra
      exact ⟨fun _ hx => by simp at hx, .contra hl1 hl2⟩
    · cases hfind : db.find? (fun c => c.all (fun l => decide (l.negate ∈ T))) with
      | some c =>
        simp only [hfind] at h
        cases h
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [List.all_eq_true, decide_eq_true_eq] at hpred
        exact ⟨fun d hd => by simp only [List.mem_singleton] at hd; exact hd ▸ hmem,
          .conflict List.mem_cons_self hpred⟩
      | none =>
        simp only [hfind] at h
        cases hunit : findUnitWithClause db T with
        | none => simp only [hunit] at h; cases h
        | some cl =>
          rcases cl with ⟨c, l⟩
          simp only [hunit] at h
          cases hrec : chkRupAux db fuel (l :: T) with
          | none => simp only [hrec] at h; cases h
          | some K' =>
            simp only [hrec] at h
            cases h
            obtain ⟨hc, hl, _, _, hfalse⟩ := findUnitWithClause_some_spec hunit
            obtain ⟨hKsub, hKder⟩ := ih hrec
            refine ⟨fun d hd => ?_,
              .unit List.mem_cons_self hl hfalse
                (RUPDerives.mono_db (fun d hd => List.mem_cons_of_mem _ hd) hKder)⟩
            cases hd with
            | head => exact hc
            | tail _ hdt => exact hKsub d hdt

/-- Soundness of `chkRup`: if `chkRup db c = some K`, then `K ⊆ db` and `IsRUP K c`. -/
theorem chkRup_sound {db : CNF V} {c : Clause V} {K : CNF V}
    (h : chkRup db c = some K) : (∀ d ∈ K, d ∈ db) ∧ IsRUP K c :=
  chkRupAux_sound h

private def unassignedVars (db : CNF V) (T : List (Literal V)) : List V :=
  db.vars.dedup.filter (fun v => decide ((v, true) ∉ T ∧ (v, false) ∉ T))

private theorem nodup_length_le_of_subset {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    classical
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub List.mem_cons_self
    have hsub' : as ⊆ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun hEq => hnd.1 (hEq ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem unassignedVars_length_lt {db : CNF V} {T : List (Literal V)} {l : Literal V}
    (hv : l.1 ∈ db.vars) (h1 : l ∉ T) (h2 : l.negate ∉ T) :
    (unassignedVars db (l :: T)).length < (unassignedVars db T).length := by
  rcases l with ⟨v, b⟩
  have hmem : v ∈ unassignedVars db T := by
    simp only [unassignedVars, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    cases b with
    | false => exact ⟨hv, by simpa [Std.Sat.Literal.negate] using h2, h1⟩
    | true => exact ⟨hv, h1, by simpa [Std.Sat.Literal.negate] using h2⟩
  have hnotmem : v ∉ unassignedVars db ((v, b) :: T) := by
    intro h
    simp only [unassignedVars, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
      List.mem_cons, not_or] at h
    cases b with
    | false => exact h.2.2.1 rfl
    | true => exact h.2.1.1 rfl
  have hsub : unassignedVars db ((v, b) :: T) ⊆ unassignedVars db T := by
    intro u hu
    simp only [unassignedVars, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
      List.mem_cons, not_or] at hu ⊢
    exact ⟨hu.1, hu.2.1.2, hu.2.2.2⟩
  have hnodup : (unassignedVars db ((v, b) :: T)).Nodup :=
    (List.nodup_dedup db.vars).filter _
  have hsub_erase : unassignedVars db ((v, b) :: T) ⊆ (unassignedVars db T).erase v := by
    intro u hu
    have hne : u ≠ v := fun hEq => hnotmem (hEq ▸ hu)
    exact (List.mem_erase_of_ne hne).2 (hsub hu)
  have hle : (unassignedVars db ((v, b) :: T)).length ≤ ((unassignedVars db T).erase v).length :=
    nodup_length_le_of_subset hnodup hsub_erase
  have herase : ((unassignedVars db T).erase v).length + 1 = (unassignedVars db T).length := by
    rw [List.length_erase_of_mem hmem]
    have hpos : 0 < (unassignedVars db T).length := List.length_pos_of_mem hmem
    omega
  omega

private theorem chkRupAux_complete {db : CNF V} :
    ∀ {fuel : ℕ} {T : List (Literal V)},
      (unassignedVars db T).length ≤ fuel → RUPDerives db T → (chkRupAux db fuel T).isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro T hfuel hder
    have hzero : unassignedVars db T = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hfuel)
    rw [chkRupAux]
    split
    · rfl
    · rename_i hnoContra
      cases hfind : db.find? (fun c => c.all (fun l => decide (l.negate ∈ T))) with
      | some c => simp
      | none =>
        exfalso
        have hclosed : ∀ c ∈ db, ∀ l ∈ c, (∀ l' ∈ c, l' ≠ l → l'.negate ∈ T) → l ∈ T := by
          intro c hc l hl hf
          rcases l with ⟨v, b⟩
          have hvin : v ∈ db.vars := CNF.mem_vars.2 ⟨c, hc, b, hl⟩
          have hnotun : v ∉ unassignedVars db T := by rw [hzero]; simp
          simp only [unassignedVars, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
            not_and] at hnotun
          by_cases hlT : (v, b) ∈ T
          · exact hlT
          · exfalso
            have hlneg : Std.Sat.Literal.negate (v, b) ∈ T := by
              have hpair : (v, true) ∈ T ∨ (v, false) ∈ T := by
                by_contra hnone
                push Not at hnone
                exact hnotun hvin hnone.1 hnone.2
              cases b with
              | false =>
                rcases hpair with ht | hf'
                · simpa [Std.Sat.Literal.negate] using ht
                · exact absurd hf' hlT
              | true =>
                rcases hpair with ht | hf'
                · exact absurd ht hlT
                · simpa [Std.Sat.Literal.negate] using hf'
            have hall : c.all (fun l' => decide (l'.negate ∈ T)) = true := by
              rw [List.all_eq_true]
              intro l' hl'
              rw [decide_eq_true_eq]
              by_cases hEq : l' = (v, b)
              · exact hEq ▸ hlneg
              · exact hf l' hl' hEq
            have hnone := List.find?_eq_none.1 hfind c hc
            exact hnone hall
        rcases hder.conflict_of_closed (fun _ hx => hx) hclosed with ⟨l, h1, h2⟩ | ⟨c, hc, hf⟩
        · exact hnoContra (List.any_eq_true.2 ⟨l, h1, decide_eq_true h2⟩)
        · have hall : c.all (fun l => decide (l.negate ∈ T)) = true :=
            List.all_eq_true.2 fun l hl => decide_eq_true (hf l hl)
          exact List.find?_eq_none.1 hfind c hc hall
  | succ fuel ih =>
    intro T hfuel hder
    rw [chkRupAux]
    split
    · rfl
    · rename_i hnoContra
      cases hfind : db.find? (fun c => c.all (fun l => decide (l.negate ∈ T))) with
      | some c => simp
      | none =>
        cases hunit : findUnitWithClause db T with
        | some cl =>
          rcases cl with ⟨c, l⟩
          obtain ⟨hc, hl, h1, h2, _⟩ := findUnitWithClause_some_spec hunit
          have hv : l.1 ∈ db.vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
          have hlt := unassignedVars_length_lt hv h1 h2
          have hle : (unassignedVars db (l :: T)).length ≤ fuel := by omega
          have hder' : RUPDerives db (l :: T) :=
            RUPDerives.mono_trail (fun _ hx => List.mem_cons_of_mem _ hx) hder
          have hrec := ih hle hder'
          cases hval : chkRupAux db fuel (l :: T) with
          | some K' => simp [hval]
          | none => rw [hval] at hrec; cases hrec
        | none =>
          exfalso
          have hclosed : ∀ c ∈ db, ∀ l ∈ c, (∀ l' ∈ c, l' ≠ l → l'.negate ∈ T) → l ∈ T := by
            intro c hc l hl hf
            by_cases hlT : l ∈ T
            · exact hlT
            · by_cases hlneg : l.negate ∈ T
              · exfalso
                have hall : c.all (fun l' => decide (l'.negate ∈ T)) = true := by
                  rw [List.all_eq_true]
                  intro l' hl'
                  rw [decide_eq_true_eq]
                  by_cases hEq : l' = l
                  · exact hEq ▸ hlneg
                  · exact hf l' hl' hEq
                exact List.find?_eq_none.1 hfind c hc hall
              · exfalso
                obtain ⟨l', hl', hne, hnot⟩ :=
                  findUnitWithClause_none_spec hunit c hc l hl hlT hlneg
                exact hnot (hf l' hl' hne)
          rcases hder.conflict_of_closed (fun _ hx => hx) hclosed with ⟨l, h1, h2⟩ | ⟨c, hc, hf⟩
          · exact hnoContra (List.any_eq_true.2 ⟨l, h1, decide_eq_true h2⟩)
          · have hall : c.all (fun l => decide (l.negate ∈ T)) = true :=
              List.all_eq_true.2 fun l hl => decide_eq_true (hf l hl)
            exact List.find?_eq_none.1 hfind c hc hall

/-- Completeness of `chkRup`: whenever `IsRUP db c` holds, `chkRup db c` succeeds and returns a
core clause subset `K ⊆ db` with `IsRUP K c`. -/
theorem chkRup_complete {db : CNF V} {c : Clause V} (h : IsRUP db c) :
    ∃ K, chkRup db c = some K ∧ (∀ d ∈ K, d ∈ db) ∧ IsRUP K c := by
  have hle : (unassignedVars db (c.map Std.Sat.Literal.negate)).length ≤ db.vars.dedup.length + 1 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_succ _)
  have hsome := chkRupAux_complete hle h
  cases hval : chkRup db c with
  | none =>
    unfold chkRup at hval
    rw [hval] at hsome
    cases hsome
  | some K =>
    exact ⟨K, rfl, chkRup_sound hval⟩

/-- `chkRup db c` succeeds if and only if `IsRUP db c`. -/
theorem chkRup_isSome_iff {db : CNF V} {c : Clause V} :
    (chkRup db c).isSome = true ↔ IsRUP db c := by
  constructor
  · intro h
    cases hval : chkRup db c with
    | none => rw [hval] at h; cases h
    | some K =>
      obtain ⟨hsub, hrup⟩ := chkRup_sound hval
      exact hrup.mono hsub
  · intro h
    obtain ⟨K, hval, _⟩ := chkRup_complete h
    simp [hval]

end CheckRUP

section DRUP

variable {V : Type*}

/-- A step in a monolithic DRUP proof (Section 4.1, `main.tex:593-600`). -/
inductive DRUPStep (V : Type*) where
  /-- Assert an input clause. -/
  | asserted (cls : Clause V)
  /-- Add a clause justified by Reverse Unit Propagation. -/
  | rup (cls : Clause V)
  /-- Delete a clause from the active database. -/
  | del (cls : Clause V)
  deriving DecidableEq

/-- The clause carried by a monolithic DRUP step. -/
@[expose] def DRUPStep.clause : DRUPStep V → Clause V
  | .asserted c | .rup c | .del c => c

/-- Active clauses of a monolithic DRUP proof processed in chronological (left-to-right) order. -/
@[expose] def drupActive [DecidableEq V] (π : List (DRUPStep V)) : CNF V :=
  π.foldl (fun acc s =>
    match s with
    | .asserted c => c :: acc
    | .rup c => c :: acc
    | .del c => acc.filter (· != c)) []

/-- All asserted clauses in a monolithic DRUP proof (`asserted(π)`). -/
@[expose] def drupAsserted (π : List (DRUPStep V)) : CNF V :=
  π.filterMap fun s =>
    match s with
    | .asserted c => some c
    | _ => none

/-- A monolithic DRUP proof `π` is valid (`main.tex:593-600`) if every `rup` step is an RUP clause
of the active clauses strictly preceding it, and `π` contains an asserted or RUP empty clause `[]`.
-/
structure ValidDRUP [DecidableEq V] (π : List (DRUPStep V)) : Prop where
  /-- Every `rup` step at index `i` is RUP from the active clauses of `π.take i`. -/
  rup_valid : ∀ (i : ℕ) (hi : i < π.length) (c : Clause V),
    π[i] = .rup c → IsRUP (drupActive (π.take i)) c
  /-- `π` contains the empty clause `⊥` (via `asserted` or `rup`). -/
  has_empty : (.asserted [] ∈ π) ∨ (.rup [] ∈ π)

/-- Soundness of monolithic DRUP proofs. -/
theorem drup_unsat [DecidableEq V] {π : List (DRUPStep V)} (hvalid : ValidDRUP π) :
    ¬ (drupAsserted π).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hinv : ∀ k ≤ π.length, (drupActive (π.take k)).eval σ = true := by
    intro k
    induction k with
    | zero => intro _; simp [drupActive]
    | succ k ih =>
      intro hk
      have hlt : k < π.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hlt, drupActive, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change CNF.eval σ (match π[k] with
        | .asserted c => c :: drupActive (π.take k)
        | .rup c => c :: drupActive (π.take k)
        | .del c => (drupActive (π.take k)).filter (· != c)) = true
      have hprev := ih (Nat.le_of_lt hlt)
      cases hstep : π[k] with
      | asserted c =>
        rw [CNF.eval_cons, Bool.and_eq_true]
        refine ⟨(CNF.eval_eq_true_iff σ _).1 hσ c ?_, hprev⟩
        exact List.mem_filterMap.2 ⟨.asserted c, hstep ▸ List.getElem_mem hlt, rfl⟩
      | rup c =>
        rw [CNF.eval_cons, Bool.and_eq_true]
        exact ⟨eval_of_isRUP (hvalid.rup_valid k hlt c hstep) hprev, hprev⟩
      | del c =>
        rw [CNF.eval_eq_true_iff]
        intro d hd
        exact (CNF.eval_eq_true_iff σ _).1 hprev d (List.mem_filter.1 hd).1
  rcases hvalid.has_empty with hass | hrup
  · have hmem : [] ∈ drupAsserted π := List.mem_filterMap.2 ⟨.asserted [], hass, rfl⟩
    have := (CNF.eval_eq_true_iff σ _).1 hσ [] hmem
    simp at this
  · obtain ⟨i, hi, hstep⟩ := List.mem_iff_getElem.1 hrup
    have hprev := hinv i (Nat.le_of_lt hi)
    have := eval_of_isRUP (hvalid.rup_valid i hi [] hstep) hprev
    simp at this

end DRUP

section ModDRUP

variable {V : Type*}

/-- Module index: main solver `m` (`\mains`) or secondary solver `s` (`\secs`). -/
inductive ModuleIdx where
  /-- Main solver module (`m`). -/
  | m
  /-- Secondary solver module (`s`). -/
  | s
  deriving DecidableEq, Repr

/-- The opposite module index. -/
@[expose] def ModuleIdx.other : ModuleIdx → ModuleIdx
  | .m => .s
  | .s => .m

@[simp] theorem ModuleIdx.other_m : ModuleIdx.other .m = .s := rfl
@[simp] theorem ModuleIdx.other_s : ModuleIdx.other .s = .m := rfl
@[simp] theorem ModuleIdx.other_other (idx : ModuleIdx) : idx.other.other = idx := by
  cases idx <;> rfl

/-- A step in a modular DRUP proof (`main.tex:606-610`). -/
inductive ModDRUPStep (V : Type*) where
  /-- `(asserted, idx, cls)`: assert input clause `cls` in module `idx`. -/
  | asserted (idx : ModuleIdx) (cls : Clause V)
  /-- `(rup, idx, cls)`: add RUP clause `cls` to module `idx`. -/
  | rup (idx : ModuleIdx) (cls : Clause V)
  /-- `(cp(src), dst, cls)`: copy clause `cls` from module `src` to module `dst`. -/
  | cp (src dst : ModuleIdx) (cls : Clause V)
  /-- `(del, idx, cls)`: delete clause `cls` from module `idx`. -/
  | del (idx : ModuleIdx) (cls : Clause V)
  deriving DecidableEq

/-- The destination module index of a modular DRUP step. -/
@[expose] def ModDRUPStep.dstIdx : ModDRUPStep V → ModuleIdx
  | .asserted idx _ => idx
  | .rup idx _ => idx
  | .cp _ dst _ => dst
  | .del idx _ => idx

/-- The clause carried by a modular DRUP step. -/
@[expose] def ModDRUPStep.clause : ModDRUPStep V → Clause V
  | .asserted _ c | .rup _ c | .cp _ _ c | .del _ c => c

/-- Whether a modular DRUP step is a deletion step. -/
@[expose] def ModDRUPStep.isDel : ModDRUPStep V → Bool
  | .del _ _ => true
  | _ => false

/-- Update the active clause list of module `idx` by a single modular DRUP step. -/
@[expose] def modActiveStep [DecidableEq V] (idx : ModuleIdx) (acc : CNF V)
    (s : ModDRUPStep V) : CNF V :=
  match s with
  | .asserted i c => if i = idx then c :: acc else acc
  | .rup i c => if i = idx then c :: acc else acc
  | .cp _ dst c => if dst = idx then c :: acc else acc
  | .del i c => if i = idx then acc.filter (· != c) else acc

/-- Active clauses `act_clauses(π, idx)` in module `idx` after executing prefix `π`
(`main.tex:613-619`). -/
@[expose] def modActiveClauses [DecidableEq V] (π : List (ModDRUPStep V))
    (idx : ModuleIdx) : CNF V :=
  π.foldl (modActiveStep idx) []

@[simp] theorem modActiveClauses_nil [DecidableEq V] (idx : ModuleIdx) :
    modActiveClauses ([] : List (ModDRUPStep V)) idx = [] := rfl

theorem modActiveClauses_append_singleton [DecidableEq V] (π : List (ModDRUPStep V))
    (s : ModDRUPStep V) (idx : ModuleIdx) :
    modActiveClauses (π ++ [s]) idx = modActiveStep idx (modActiveClauses π idx) s := by
  simp [modActiveClauses]

private theorem mem_modActiveStep_iff [DecidableEq V] (idx : ModuleIdx) (acc : CNF V)
    (s : ModDRUPStep V) (c : Clause V) :
    c ∈ modActiveStep idx acc s ↔
      (s = .asserted idx c ∨ s = .rup idx c ∨ ∃ src, s = .cp src idx c) ∨
        (c ∈ acc ∧ s ≠ .del idx c) := by
  cases s with
  | asserted i d =>
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep, ↓reduceIte, List.mem_cons, ModDRUPStep.asserted.injEq,
        true_and, reduceCtorEq, exists_false, or_false, ne_eq, not_false_eq_true, and_true]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
    · simp [modActiveStep, hi]
  | rup i d =>
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep, ↓reduceIte, List.mem_cons, ModDRUPStep.rup.injEq,
        true_and, reduceCtorEq, exists_false, or_false, false_or, ne_eq, not_false_eq_true,
        and_true]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
    · simp [modActiveStep, hi]
  | cp src dst d =>
    by_cases hi : dst = idx
    · subst hi
      simp only [modActiveStep, ↓reduceIte, List.mem_cons, ModDRUPStep.cp.injEq,
        reduceCtorEq, false_or, ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨src, rfl, trivial, rfl⟩
        · exact Or.inr h
      · rintro (⟨_, _, _, rfl⟩ | h)
        · exact Or.inl rfl
        · exact Or.inr h
    · simp [modActiveStep, hi]
  | del i d =>
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep, ↓reduceIte, List.mem_filter, bne_iff_ne, reduceCtorEq,
        exists_false, or_false, false_or, ne_eq, ModDRUPStep.del.injEq, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩⟩
    · simp [modActiveStep, hi]

/-- Characterization of `modActiveClauses` matching the explicit formula of `main.tex:615-619`:
a clause `c` is active in module `idx` after `π` iff some step `j` adds `c` to `idx` and no later
step `k > j` deletes `c` from `idx`. -/
theorem mem_modActiveClauses_iff [DecidableEq V] (π : List (ModDRUPStep V)) (idx : ModuleIdx)
    (c : Clause V) :
    c ∈ modActiveClauses π idx ↔
      ∃ (j : ℕ) (hj : j < π.length),
        (π[j] = .asserted idx c ∨ π[j] = .rup idx c ∨ ∃ src, π[j] = .cp src idx c) ∧
        ∀ (k : ℕ) (hk : k < π.length), j < k → π[k] ≠ .del idx c := by
  induction π using List.reverseRecOn with
  | nil => simp [modActiveClauses]
  | append_singleton π s ih =>
    rw [modActiveClauses_append_singleton, mem_modActiveStep_iff, ih]
    constructor
    · rintro (hs | ⟨⟨j, hj, hadd, hnodel⟩, hsne⟩)
      · refine ⟨π.length, by simp, ?_, fun k hk hlt => by simp at hk; omega⟩
        simpa using hs
      · refine ⟨j, by simp; omega, ?_, fun k hk hlt => ?_⟩
        · rw [List.getElem_append_left hj]; exact hadd
        · by_cases hk' : k < π.length
          · rw [List.getElem_append_left hk']; exact hnodel k hk' hlt
          · have hEq : k = π.length := by simp at hk; omega
            subst hEq
            simpa using hsne
    · rintro ⟨j, hj, hadd, hnodel⟩
      by_cases hj' : j < π.length
      · right
        refine ⟨⟨j, hj', ?_, fun k hk hlt => ?_⟩, ?_⟩
        · simpa [List.getElem_append_left hj'] using hadd
        · have hk' : k < (π ++ [s]).length := by simp; omega
          have h := hnodel k hk' hlt
          rwa [List.getElem_append_left hk] at h
        · have h := hnodel π.length (by simp) hj'
          simpa using h
      · left
        have hEq : j = π.length := by simp at hj; omega
        subst hEq
        simpa using hadd

/-- All asserted clauses in module `idx` of modular DRUP proof `π` (`asserted(π, idx)`,
`main.tex:628`). -/
@[expose] def modAsserted (π : List (ModDRUPStep V)) (idx : ModuleIdx) : CNF V :=
  π.filterMap fun s =>
    match s with
    | .asserted i c => if i = idx then some c else none
    | _ => none

theorem mem_modAsserted_iff {π : List (ModDRUPStep V)} {idx : ModuleIdx} {c : Clause V} :
    c ∈ modAsserted π idx ↔ ModDRUPStep.asserted idx c ∈ π := by
  simp only [modAsserted, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hEq⟩
    cases s with
    | asserted i d =>
      by_cases hi : i = idx
      · subst hi
        simp only [↓reduceIte, Option.some.injEq] at hEq
        subst hEq
        exact hs
      · simp [hi] at hEq
    | rup _ _ => cases hEq
    | cp _ _ _ => cases hEq
    | del _ _ => cases hEq
  · intro h
    exact ⟨.asserted idx c, h, by simp⟩

/-- Literal modular DRUP validity from `main.tex:621-626`:
1. Every `(rup, idx, cls)` at index `i` satisfies `act_clauses(π^i, idx) ⊢_UP cls`.
2. Every `(cp(src), dst, cls)` at index `i` satisfies `act_clauses(π^i, src) ⊢_UP cls`.
3. The proof is non-empty and its last step is `(rup, m, [])` or `(cp(s), m, [])`. -/
structure ValidModDRUP [DecidableEq V] (π : List (ModDRUPStep V)) : Prop where
  /-- Every `rup` step is RUP from preceding active clauses in its module. -/
  rup_valid : ∀ (i : ℕ) (hi : i < π.length) (idx : ModuleIdx) (c : Clause V),
    π[i] = .rup idx c → IsRUP (modActiveClauses (π.take i) idx) c
  /-- Every `cp(src)` step is RUP from preceding active clauses in `src`. -/
  cp_valid : ∀ (i : ℕ) (hi : i < π.length) (src dst : ModuleIdx) (c : Clause V),
    π[i] = .cp src dst c → IsRUP (modActiveClauses (π.take i) src) c
  /-- The proof is non-empty. -/
  nonempty : π ≠ []
  /-- The final step is `(rup, m, ⊥)` or `(cp(s), m, ⊥)`. -/
  last_empty :
    π.getLast nonempty = .rup .m [] ∨ π.getLast nonempty = .cp .s .m []

/-- Strict (membership-checked) modular DRUP validity matching the lock-step validator described at
`main.tex:648`, trimming (`alg:smstrim`), and interpolation (`alg:smsitp`):
every `(cp(src), dst, cls)` copies a clause that is already active in `src`. -/
structure ValidModDRUPStrict [DecidableEq V] (π : List (ModDRUPStep V)) : Prop where
  /-- Every `rup` step is RUP from preceding active clauses in its module. -/
  rup_valid : ∀ (i : ℕ) (hi : i < π.length) (idx : ModuleIdx) (c : Clause V),
    π[i] = .rup idx c → IsRUP (modActiveClauses (π.take i) idx) c
  /-- Every `cp(src)` step copies an active clause of `src`. -/
  cp_mem : ∀ (i : ℕ) (hi : i < π.length) (src dst : ModuleIdx) (c : Clause V),
    π[i] = .cp src dst c → c ∈ modActiveClauses (π.take i) src
  /-- The proof is non-empty. -/
  nonempty : π ≠ []
  /-- The final step is `(rup, m, ⊥)` or `(cp(s), m, ⊥)`. -/
  last_empty :
    π.getLast nonempty = .rup .m [] ∨ π.getLast nonempty = .cp .s .m []

/-- Strict modular DRUP validity implies literal modular DRUP validity. -/
theorem ValidModDRUPStrict.toValidModDRUP [DecidableEq V] {π : List (ModDRUPStep V)}
    (h : ValidModDRUPStrict π) : ValidModDRUP π where
  rup_valid := h.rup_valid
  cp_valid i hi src dst c hstep := isRUP_of_mem (h.cp_mem i hi src dst c hstep)
  nonempty := h.nonempty
  last_empty := h.last_empty

/-- A modular DRUP proof `π` is a proof of unsatisfiability of `Φ_s ∧ Φ_m` (`main.tex:651`) when
its asserted clauses are subsets of `Φ_s` and `Φ_m`, respectively. -/
structure IsModDRUPProofOf [DecidableEq V] (Φs Φm : CNF V) (π : List (ModDRUPStep V)) : Prop where
  /-- `π` is a valid modular DRUP proof. -/
  valid : ValidModDRUP π
  /-- Every clause asserted in `s` belongs to `Φs`. -/
  asserted_s : ∀ c ∈ modAsserted π .s, c ∈ Φs
  /-- Every clause asserted in `m` belongs to `Φm`. -/
  asserted_m : ∀ c ∈ modAsserted π .m, c ∈ Φm

/-- Strict modular DRUP proof of unsatisfiability of `Φ_s ∧ Φ_m`. -/
structure IsStrictModDRUPProofOf [DecidableEq V] (Φs Φm : CNF V)
    (π : List (ModDRUPStep V)) : Prop where
  /-- `π` is a strict valid modular DRUP proof. -/
  valid : ValidModDRUPStrict π
  /-- Every clause asserted in `s` belongs to `Φs`. -/
  asserted_s : ∀ c ∈ modAsserted π .s, c ∈ Φs
  /-- Every clause asserted in `m` belongs to `Φm`. -/
  asserted_m : ∀ c ∈ modAsserted π .m, c ∈ Φm

/-- Every strict modular DRUP proof of `Φs ∧ Φm` is a literal modular DRUP proof of `Φs ∧ Φm`. -/
theorem IsStrictModDRUPProofOf.toModDRUP [DecidableEq V] {Φs Φm : CNF V}
    {π : List (ModDRUPStep V)} (h : IsStrictModDRUPProofOf Φs Φm π) :
    IsModDRUPProofOf Φs Φm π where
  valid := h.valid.toValidModDRUP
  asserted_s := h.asserted_s
  asserted_m := h.asserted_m

/-- All copied clauses in `π` use only interface variables satisfying `I`. -/
@[expose] def CopyOverInterface (I : V → Prop) (π : List (ModDRUPStep V)) : Prop :=
  ∀ src dst c, ModDRUPStep.cp src dst c ∈ π → ∀ l ∈ c, I l.1

/-- `CopyOverInterface` is preserved under step subsets. -/
theorem CopyOverInterface.of_subset {I : V → Prop} {π₁ π₂ : List (ModDRUPStep V)}
    (hsub : ∀ s ∈ π₁, s ∈ π₂) (h : CopyOverInterface I π₂) : CopyOverInterface I π₁ :=
  fun src dst c hc => h src dst c (hsub _ hc)

/-- **Theorem 2** (`main.tex:629-631`): If `π` is a valid modular DRUP proof, then
`asserted(π, s) ∧ asserted(π, m)` is unsatisfiable. -/
theorem modDRUP_unsat [DecidableEq V] {π : List (ModDRUPStep V)} (hvalid : ValidModDRUP π) :
    ¬ (modAsserted π .s ++ modAsserted π .m).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  obtain ⟨hσs, hσm⟩ := hσ
  have hinv : ∀ k ≤ π.length, ∀ idx, (modActiveClauses (π.take k) idx).eval σ = true := by
    intro k
    induction k with
    | zero => intro _ idx; simp [modActiveClauses]
    | succ k ih =>
      intro hk idx
      have hlt : k < π.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hlt, modActiveClauses_append_singleton]
      have hprev := ih (Nat.le_of_lt hlt)
      cases hstep : π[k] with
      | asserted i c =>
        by_cases hi : i = idx
        · subst hi
          simp only [modActiveStep, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          refine ⟨?_, hprev i⟩
          have hmem : c ∈ modAsserted π i :=
            mem_modAsserted_iff.2 (hstep ▸ List.getElem_mem hlt)
          cases i
          · exact (CNF.eval_eq_true_iff σ _).1 hσm c hmem
          · exact (CNF.eval_eq_true_iff σ _).1 hσs c hmem
        · simp only [modActiveStep, hi, ↓reduceIte]; exact hprev idx
      | rup i c =>
        by_cases hi : i = idx
        · subst hi
          simp only [modActiveStep, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          exact ⟨eval_of_isRUP (hvalid.rup_valid k hlt i c hstep) (hprev i), hprev i⟩
        · simp only [modActiveStep, hi, ↓reduceIte]; exact hprev idx
      | cp src dst c =>
        by_cases hi : dst = idx
        · subst hi
          simp only [modActiveStep, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          exact ⟨eval_of_isRUP (hvalid.cp_valid k hlt src dst c hstep) (hprev src), hprev dst⟩
        · simp only [modActiveStep, hi, ↓reduceIte]; exact hprev idx
      | del i c =>
        by_cases hi : i = idx
        · subst hi
          simp only [modActiveStep, ↓reduceIte]
          rw [CNF.eval_eq_true_iff]
          intro d hd
          exact (CNF.eval_eq_true_iff σ _).1 (hprev i) d (List.mem_filter.1 hd).1
        · simp only [modActiveStep, hi, ↓reduceIte]; exact hprev idx
  have hpos : 0 < π.length := List.length_pos_iff.2 hvalid.nonempty
  have hlast_idx : π.length - 1 < π.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_eq : π[π.length - 1] = π.getLast hvalid.nonempty :=
    (List.getLast_eq_getElem hvalid.nonempty).symm
  have hprev := hinv (π.length - 1) (Nat.le_of_lt hlast_idx)
  rcases hvalid.last_empty with hrup | hcp
  · have hbot :=
      eval_of_isRUP (hvalid.rup_valid _ hlast_idx .m [] (hlast_eq.trans hrup)) (hprev .m)
    simp at hbot
  · have hbot :=
      eval_of_isRUP (hvalid.cp_valid _ hlast_idx .s .m [] (hlast_eq.trans hcp)) (hprev .s)
    simp at hbot

/-- Corollary: if `π` is a valid modular DRUP proof of `Φs ∧ Φm`, then `Φs ∧ Φm` is unsatisfiable.
-/
theorem unsat_of_isModDRUPProofOf [DecidableEq V] {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (h : IsModDRUPProofOf Φs Φm π) : ¬ (Φs ++ Φm).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  apply modDRUP_unsat h.valid
  refine ⟨σ, ?_⟩
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  exact ⟨fun c hc => (CNF.eval_eq_true_iff σ _).1 hσ.1 c (h.asserted_s c hc),
    fun c hc => (CNF.eval_eq_true_iff σ _).1 hσ.2 c (h.asserted_m c hc)⟩

/-- Convert a modular DRUP proof to a monolithic DRUP proof by stripping module indices and
dropping all `cp` and `del` steps (`modDRUP2DRUP`, `main.tex:636-640`). -/
@[expose] def modDRUP2DRUP (π : List (ModDRUPStep V)) : List (DRUPStep V) :=
  π.filterMap fun s =>
    match s with
    | .asserted _ c => some (.asserted c)
    | .rup _ c => some (.rup c)
    | .cp _ _ _ => none
    | .del _ _ => none

private theorem modDRUP2DRUP_append_singleton (π : List (ModDRUPStep V)) (s : ModDRUPStep V) :
    modDRUP2DRUP (π ++ [s]) = modDRUP2DRUP π ++ modDRUP2DRUP [s] := by
  simp [modDRUP2DRUP]

private theorem modActive_subset_drupActive [DecidableEq V] {π : List (ModDRUPStep V)}
    (hcp : ∀ (i : ℕ) (hi : i < π.length) (src dst : ModuleIdx) (c : Clause V),
      π[i] = .cp src dst c → c ∈ modActiveClauses (π.take i) src) :
    ∀ k ≤ π.length, ∀ idx, ∀ c ∈ modActiveClauses (π.take k) idx,
      c ∈ drupActive (modDRUP2DRUP (π.take k)) := by
  intro k
  induction k with
  | zero => intro _ idx c hc; simp [modActiveClauses] at hc
  | succ k ih =>
    intro hk idx c hc
    have hlt : k < π.length := Nat.lt_of_succ_le hk
    rw [List.take_succ_eq_append_getElem hlt] at hc ⊢
    rw [modActiveClauses_append_singleton] at hc
    rw [modDRUP2DRUP_append_singleton]
    have hih := ih (Nat.le_of_lt hlt)
    cases hstep : π[k] with
    | asserted i d =>
      have hact : drupActive (modDRUP2DRUP (π.take k) ++ modDRUP2DRUP [.asserted i d]) =
          d :: drupActive (modDRUP2DRUP (π.take k)) := by
        simp [modDRUP2DRUP, drupActive]
      rw [hact]
      rw [hstep] at hc
      by_cases hi : i = idx
      · subst hi
        simp only [modActiveStep, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hct
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hih i c hct)
      · simp only [modActiveStep, hi, ↓reduceIte] at hc
        exact List.mem_cons_of_mem _ (hih idx c hc)
    | rup i d =>
      have hact : drupActive (modDRUP2DRUP (π.take k) ++ modDRUP2DRUP [.rup i d]) =
          d :: drupActive (modDRUP2DRUP (π.take k)) := by
        simp [modDRUP2DRUP, drupActive]
      rw [hact]
      rw [hstep] at hc
      by_cases hi : i = idx
      · subst hi
        simp only [modActiveStep, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hct
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hih i c hct)
      · simp only [modActiveStep, hi, ↓reduceIte] at hc
        exact List.mem_cons_of_mem _ (hih idx c hc)
    | cp src dst d =>
      have hact : drupActive (modDRUP2DRUP (π.take k) ++ modDRUP2DRUP [.cp src dst d]) =
          drupActive (modDRUP2DRUP (π.take k)) := by
        simp [modDRUP2DRUP]
      rw [hact]
      rw [hstep] at hc
      by_cases hi : dst = idx
      · subst hi
        simp only [modActiveStep, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hct
        · exact hih src c (hcp k hlt src dst c hstep)
        · exact hih dst c hct
      · simp only [modActiveStep, hi, ↓reduceIte] at hc
        exact hih idx c hc
    | del i d =>
      have hact : drupActive (modDRUP2DRUP (π.take k) ++ modDRUP2DRUP [.del i d]) =
          drupActive (modDRUP2DRUP (π.take k)) := by
        simp [modDRUP2DRUP]
      rw [hact]
      rw [hstep] at hc
      by_cases hi : i = idx
      · subst hi
        simp only [modActiveStep, ↓reduceIte] at hc
        exact hih i c (List.mem_filter.1 hc).1
      · simp only [modActiveStep, hi, ↓reduceIte] at hc
        exact hih idx c hc

private theorem mem_drupActive_modDRUP2DRUP_iff [DecidableEq V] (π : List (ModDRUPStep V))
    (c : Clause V) :
    c ∈ drupActive (modDRUP2DRUP π) ↔
      (.asserted c ∈ modDRUP2DRUP π) ∨ (.rup c ∈ modDRUP2DRUP π) := by
  induction π using List.reverseRecOn with
  | nil => simp [modDRUP2DRUP, drupActive]
  | append_singleton π s ih =>
    rw [modDRUP2DRUP_append_singleton]
    cases s with
    | asserted i d =>
      have hact : drupActive (modDRUP2DRUP π ++ modDRUP2DRUP [.asserted i d]) =
          d :: drupActive (modDRUP2DRUP π) := by
        simp [modDRUP2DRUP, drupActive]
      have hsing : modDRUP2DRUP [.asserted i d] = [.asserted d] := rfl
      rw [hact, List.mem_cons, ih, hsing, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton]
      simp only [DRUPStep.asserted.injEq, reduceCtorEq, or_false]
      tauto
    | rup i d =>
      have hact : drupActive (modDRUP2DRUP π ++ modDRUP2DRUP [.rup i d]) =
          d :: drupActive (modDRUP2DRUP π) := by
        simp [modDRUP2DRUP, drupActive]
      have hsing : modDRUP2DRUP [.rup i d] = [.rup d] := rfl
      rw [hact, List.mem_cons, ih, hsing, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton]
      simp only [DRUPStep.rup.injEq, reduceCtorEq, or_false]
      tauto
    | cp src dst d =>
      have hnil : modDRUP2DRUP [.cp src dst d] = [] := rfl
      rw [hnil, List.append_nil]; exact ih
    | del i d =>
      have hnil : modDRUP2DRUP [.del i d] = [] := rfl
      rw [hnil, List.append_nil]; exact ih

private theorem modDRUP2DRUP_getElem_rup (π : List (ModDRUPStep V))
    (j : ℕ) (hj : j < (modDRUP2DRUP π).length) (c : Clause V)
    (hstep : (modDRUP2DRUP π)[j] = .rup c) :
    ∃ (i : ℕ) (hi : i < π.length) (idx : ModuleIdx),
      π[i] = .rup idx c ∧ (modDRUP2DRUP π).take j = modDRUP2DRUP (π.take i) := by
  induction π using List.reverseRecOn generalizing j with
  | nil => simp [modDRUP2DRUP] at hj
  | append_singleton π s ih =>
    have hsplit : modDRUP2DRUP (π ++ [s]) = modDRUP2DRUP π ++ modDRUP2DRUP [s] :=
      modDRUP2DRUP_append_singleton π s
    have hstep' : (modDRUP2DRUP π ++ modDRUP2DRUP [s])[j]'(hsplit ▸ hj) = .rup c := by
      simpa [hsplit] using hstep
    cases s with
    | asserted i d =>
      by_cases hj' : j < (modDRUP2DRUP π).length
      · rw [List.getElem_append_left hj'] at hstep'
        obtain ⟨k, hk, idx, hkstep, htake⟩ := ih j hj' hstep'
        refine ⟨k, by simp; omega, idx, ?_, ?_⟩
        · rw [List.getElem_append_left hk]; exact hkstep
        · rw [hsplit, List.take_append_of_le_length (Nat.le_of_lt hj'), htake,
            List.take_append_of_le_length (Nat.le_of_lt hk)]
      · exfalso
        have hEq : j = (modDRUP2DRUP π).length := by
          have hlen : (modDRUP2DRUP π ++ modDRUP2DRUP [.asserted i d]).length =
              (modDRUP2DRUP π).length + 1 := by simp [modDRUP2DRUP]
          have hj1 : j < (modDRUP2DRUP π ++ modDRUP2DRUP [.asserted i d]).length := hsplit ▸ hj
          omega
        subst hEq
        simp [modDRUP2DRUP] at hstep'
    | rup i d =>
      by_cases hj' : j < (modDRUP2DRUP π).length
      · rw [List.getElem_append_left hj'] at hstep'
        obtain ⟨k, hk, idx, hkstep, htake⟩ := ih j hj' hstep'
        refine ⟨k, by simp; omega, idx, ?_, ?_⟩
        · rw [List.getElem_append_left hk]; exact hkstep
        · rw [hsplit, List.take_append_of_le_length (Nat.le_of_lt hj'), htake,
            List.take_append_of_le_length (Nat.le_of_lt hk)]
      · have hEq : j = (modDRUP2DRUP π).length := by
          have hlen : (modDRUP2DRUP π ++ modDRUP2DRUP [.rup i d]).length =
              (modDRUP2DRUP π).length + 1 := by simp [modDRUP2DRUP]
          have hj1 : j < (modDRUP2DRUP π ++ modDRUP2DRUP [.rup i d]).length := hsplit ▸ hj
          omega
        subst hEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, modDRUP2DRUP,
          List.filterMap_cons, List.filterMap_nil, List.getElem_singleton,
          DRUPStep.rup.injEq] at hstep'
        subst hstep'
        refine ⟨π.length, by simp, i, by simp, ?_⟩
        rw [hsplit, List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    | cp src dst d =>
      have hnil : modDRUP2DRUP (π ++ [.cp src dst d]) = modDRUP2DRUP π := by
        simp [modDRUP2DRUP]
      have hj' : j < (modDRUP2DRUP π).length := hnil ▸ hj
      have hstep0 : (modDRUP2DRUP π)[j]'hj' = .rup c := by simpa [hnil] using hstep
      obtain ⟨k, hk, idx, hkstep, htake⟩ := ih j hj' hstep0
      refine ⟨k, by simp; omega, idx, ?_, ?_⟩
      · rw [List.getElem_append_left hk]; exact hkstep
      · rw [hnil, htake, List.take_append_of_le_length (Nat.le_of_lt hk)]
    | del i d =>
      have hnil : modDRUP2DRUP (π ++ [.del i d]) = modDRUP2DRUP π := by
        simp [modDRUP2DRUP]
      have hj' : j < (modDRUP2DRUP π).length := hnil ▸ hj
      have hstep0 : (modDRUP2DRUP π)[j]'hj' = .rup c := by simpa [hnil] using hstep
      obtain ⟨k, hk, idx, hkstep, htake⟩ := ih j hj' hstep0
      refine ⟨k, by simp; omega, idx, ?_, ?_⟩
      · rw [List.getElem_append_left hk]; exact hkstep
      · rw [hnil, htake, List.take_append_of_le_length (Nat.le_of_lt hk)]

/-- **Repaired Lemma 1** (`main.tex:643-646`): under the membership copy condition of
`main.tex:648` (`ValidModDRUPStrict`), `modDRUP2DRUP π` is a valid monolithic DRUP proof. -/
theorem modDRUP2DRUP_valid [DecidableEq V] {π : List (ModDRUPStep V)}
    (hvalid : ValidModDRUPStrict π) : ValidDRUP (modDRUP2DRUP π) where
  rup_valid j hj c hstep := by
    obtain ⟨i, hi, idx, histep, htake⟩ := modDRUP2DRUP_getElem_rup π j hj c hstep
    rw [htake]
    exact (hvalid.rup_valid i hi idx c histep).mono
      (modActive_subset_drupActive hvalid.cp_mem i (Nat.le_of_lt hi) idx)
  has_empty := by
    have hpos : 0 < π.length := List.length_pos_iff.2 hvalid.nonempty
    have hlast_idx : π.length - 1 < π.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hlast_eq : π[π.length - 1] = π.getLast hvalid.nonempty :=
      (List.getLast_eq_getElem hvalid.nonempty).symm
    rcases hvalid.last_empty with hrup | hcp
    · right
      exact List.mem_filterMap.2 ⟨.rup .m [], hrup ▸ List.getLast_mem hvalid.nonempty, rfl⟩
    · have hmem_src : [] ∈ modActiveClauses (π.take (π.length - 1)) .s :=
        hvalid.cp_mem _ hlast_idx .s .m [] (hlast_eq.trans hcp)
      have hmem_drup : [] ∈ drupActive (modDRUP2DRUP (π.take (π.length - 1))) :=
        modActive_subset_drupActive hvalid.cp_mem _ (Nat.le_of_lt hlast_idx) .s [] hmem_src
      have hsub : ∀ s ∈ modDRUP2DRUP (π.take (π.length - 1)), s ∈ modDRUP2DRUP π := by
        intro s hs
        obtain ⟨t, ht, hEq⟩ := List.mem_filterMap.1 hs
        exact List.mem_filterMap.2 ⟨t, List.mem_of_mem_take ht, hEq⟩
      rcases (mem_drupActive_modDRUP2DRUP_iff _ _).1 hmem_drup with h1 | h2
      · exact Or.inl (hsub _ h1)
      · exact Or.inr (hsub _ h2)

/-- `modDRUP2DRUP` preserves all asserted clauses across both modules. -/
theorem mem_drupAsserted_modDRUP2DRUP_iff {π : List (ModDRUPStep V)} {c : Clause V} :
    c ∈ drupAsserted (modDRUP2DRUP π) ↔ c ∈ modAsserted π .s ∨ c ∈ modAsserted π .m := by
  simp only [drupAsserted, modDRUP2DRUP, List.mem_filterMap, mem_modAsserted_iff]
  constructor
  · rintro ⟨s, ⟨t, ht, hst⟩, hsc⟩
    cases t with
    | asserted i d =>
      cases hst; cases hsc
      cases i
      · exact Or.inr ht
      · exact Or.inl ht
    | rup _ _ => cases hst; cases hsc
    | cp _ _ _ => cases hst
    | del _ _ => cases hst
  · rintro (hs | hm)
    · exact ⟨.asserted c, ⟨.asserted .s c, hs, rfl⟩, rfl⟩
    · exact ⟨.asserted c, ⟨.asserted .m c, hm, rfl⟩, rfl⟩

/-! ### Case-1 Counterexamples for Literal Lemma 1 (`main.tex:624, 643-646`) -/

/-- Counterexample 1 to literal Lemma 1 under the RUP-only copy condition (`main.tex:624`):
copying a unit clause `[0]` that is RUP-derivable from `{[0, 1], [0, ¬1]}` in `s` without first
deriving `[0]` by `rup` yields a `ValidModDRUP` proof ending in `(rup, m, [])`, yet
`modDRUP2DRUP` strips the `cp` step and leaves only binary clauses, failing RUP validation on `[]`.
-/
theorem modDRUP2DRUP_literal_counterexample_rup :
    ∃ π : List (ModDRUPStep ℕ), ValidModDRUP π ∧ ¬ ValidDRUP (modDRUP2DRUP π) := by
  let π : List (ModDRUPStep ℕ) :=
    [ .asserted .s [(0, true), (1, true)],
      .asserted .s [(0, true), (1, false)],
      .cp .s .m [(0, true)],
      .asserted .m [(0, false), (2, true)],
      .asserted .m [(0, false), (2, false)],
      .rup .m [] ]
  refine ⟨π, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, Or.inl rfl⟩
    · intro i hi idx c hstep
      have hi' : i < 6 := hi
      interval_cases i
      · simp [π] at hstep
      · simp [π] at hstep
      · simp [π] at hstep
      · simp [π] at hstep
      · simp [π] at hstep
      · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
          ModDRUPStep.rup.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        change IsRUP (modActiveClauses (π.take 5) .m) []
        refine .unit (c := [(0, true)]) (l := (0, true)) (by decide) (by decide) (by decide) ?_
        refine .unit (c := [(0, false), (2, true)]) (l := (2, true)) (by decide) (by decide) ?_ ?_
        · intro l' hl' hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · simp [Std.Sat.Literal.negate]
          · exact absurd rfl hne
        · exact .conflict (c := [(0, false), (2, false)]) (by decide) (by
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [Std.Sat.Literal.negate])
    · intro i hi src dst c hstep
      have hi' : i < 6 := hi
      interval_cases i
      · simp [π] at hstep
      · simp [π] at hstep
      · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
          ModDRUPStep.cp.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        change IsRUP (modActiveClauses (π.take 2) .s) [(0, true)]
        refine .unit (c := [(0, true), (1, true)]) (l := (1, true)) (by decide) (by decide) ?_ ?_
        · intro l' hl' hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · simp [Std.Sat.Literal.negate]
          · exact absurd rfl hne
        · exact .conflict (c := [(0, true), (1, false)]) (by decide) (by
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [Std.Sat.Literal.negate])
      · simp [π] at hstep
      · simp [π] at hstep
      · simp [π] at hstep
  · intro hvalid
    have hrup : IsRUP (drupActive ((modDRUP2DRUP π).take 4)) [] :=
      hvalid.rup_valid 4 (by decide) [] rfl
    have hclosed : ∀ c ∈ drupActive ((modDRUP2DRUP π).take 4),
        ∀ l ∈ c, (∀ l' ∈ c, l' ≠ l → l'.negate ∈ ([] : List (Literal ℕ))) →
        l ∈ ([] : List (Literal ℕ)) := by
      intro c hc l hl hf
      have hc' : c = [(0, false), (2, false)] ∨ c = [(0, false), (2, true)] ∨
          c = [(0, true), (1, false)] ∨ c = [(0, true), (1, true)] := by
        simpa [π, modDRUP2DRUP, drupActive] using hc
      rcases hc' with rfl | rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact absurd (hf (2, false) (by simp) (by decide)) (by simp)
        · exact absurd (hf (0, false) (by simp) (by decide)) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact absurd (hf (2, true) (by simp) (by decide)) (by simp)
        · exact absurd (hf (0, false) (by simp) (by decide)) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact absurd (hf (1, false) (by simp) (by decide)) (by simp)
        · exact absurd (hf (0, true) (by simp) (by decide)) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact absurd (hf (1, true) (by simp) (by decide)) (by simp)
        · exact absurd (hf (0, true) (by simp) (by decide)) (by simp)
    rcases hrup.conflict_of_closed (fun _ hx => hx) hclosed with ⟨_, h1, _⟩ | ⟨c, hc, hf⟩
    · simp at h1
    · have hc' : c = [(0, false), (2, false)] ∨ c = [(0, false), (2, true)] ∨
          c = [(0, true), (1, false)] ∨ c = [(0, true), (1, true)] := by
        simpa [π, modDRUP2DRUP, drupActive] using hc
      rcases hc' with rfl | rfl | rfl | rfl
      · exact absurd (hf (0, false) (by simp)) (by simp)
      · exact absurd (hf (0, false) (by simp)) (by simp)
      · exact absurd (hf (0, true) (by simp)) (by simp)
      · exact absurd (hf (0, true) (by simp)) (by simp)

/-- Counterexample 2 to literal Lemma 1 under `main.tex:624-625`: when the empty clause `[]` is
introduced solely by the final copy step `(cp(s), m, [])`, `modDRUP2DRUP` strips the `cp` step and
leaves a sequence with no empty clause at all. -/
theorem modDRUP2DRUP_literal_counterexample_bot :
    ∃ π : List (ModDRUPStep ℕ), ValidModDRUP π ∧ ¬ ValidDRUP (modDRUP2DRUP π) := by
  let π : List (ModDRUPStep ℕ) :=
    [ .asserted .s [(0, true)],
      .asserted .s [(0, false)],
      .cp .s .m [] ]
  refine ⟨π, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, Or.inr rfl⟩
    · intro i hi idx c hstep
      have hi' : i < 3 := hi
      interval_cases i <;> simp [π] at hstep
    · intro i hi src dst c hstep
      have hi' : i < 3 := hi
      interval_cases i
      · simp [π] at hstep
      · simp [π] at hstep
      · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
          ModDRUPStep.cp.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        change IsRUP (modActiveClauses (π.take 2) .s) []
        refine .unit (c := [(0, true)]) (l := (0, true)) (by decide) (by decide) (by decide) ?_
        exact .conflict (c := [(0, false)]) (by decide)
          (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              subst hl; simp [Std.Sat.Literal.negate])
  · intro hvalid
    have hempty := hvalid.has_empty
    simp [π, modDRUP2DRUP] at hempty

end ModDRUP

section SemanticAPI

variable {V : Type*}

/-- Membership characterization for `resolveClause`. -/
theorem mem_resolveClause_iff [DecidableEq V] {c r : Clause V} {l x : Literal V} :
    x ∈ resolveClause c r l ↔ (x ∈ c ∧ x ≠ l.negate) ∨ (x ∈ r ∧ x ≠ l) := by
  simp [resolveClause]

@[simp] theorem ModDRUPStep.isDel_asserted (idx : ModuleIdx) (c : Clause V) :
    (ModDRUPStep.asserted idx c).isDel = false := rfl

@[simp] theorem ModDRUPStep.isDel_rup (idx : ModuleIdx) (c : Clause V) :
    (ModDRUPStep.rup idx c).isDel = false := rfl

@[simp] theorem ModDRUPStep.isDel_cp (src dst : ModuleIdx) (c : Clause V) :
    (ModDRUPStep.cp src dst c).isDel = false := rfl

@[simp] theorem ModDRUPStep.isDel_del (idx : ModuleIdx) (c : Clause V) :
    (ModDRUPStep.del idx c).isDel = true := rfl

@[simp] theorem modActiveStep_asserted [DecidableEq V] (idx i : ModuleIdx) (c : Clause V)
    (acc : CNF V) :
    modActiveStep idx acc (.asserted i c) = if i = idx then c :: acc else acc := rfl

@[simp] theorem modActiveStep_rup [DecidableEq V] (idx i : ModuleIdx) (c : Clause V)
    (acc : CNF V) :
    modActiveStep idx acc (.rup i c) = if i = idx then c :: acc else acc := rfl

@[simp] theorem modActiveStep_cp [DecidableEq V] (idx src dst : ModuleIdx) (c : Clause V)
    (acc : CNF V) :
    modActiveStep idx acc (.cp src dst c) = if dst = idx then c :: acc else acc := rfl

@[simp] theorem modActiveStep_del [DecidableEq V] (idx i : ModuleIdx) (c : Clause V)
    (acc : CNF V) :
    modActiveStep idx acc (.del i c) = if i = idx then acc.filter (· != c) else acc := rfl

end SemanticAPI

end Papers.arxiv_2306_17765
