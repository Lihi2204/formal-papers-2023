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

public import Papers.arxiv_2307_12098.Redundancy
public import CslibFrontier.Logics.Propositional.LineProof

/-!
# Overwrite Logic, Mutation Logic, and DSR-to-Mutation-Logic Translation

This module formalizes Sections 2.3 (`ssc:overwrite`), 3 (`sec:mutation`), and 3.1
(`ssc:entailment`) of Adrián Rebola-Pardo, *Even shorter proofs without new variables*
(`arXiv:2307.12098`, `main.tex:497-770`), using `Cslib.Logic.PL.LineRule` and
`Cslib.Logic.PL.LineProof` for DAG-shaped derivations over mutation clauses.

## Main definitions

* `Papers.arxiv_2307_12098.OverwriteRule`, `OverwriteClause`, `OverwriteUMCNF`: overwrite
  logic (`main.tex:510-527`).
* `Papers.arxiv_2307_12098.MutationFormula`: general recursive mutation formulas
  (`main.tex:560-569`).
* `Papers.arxiv_2307_12098.CubicMutationRule`, `MutationClause`, `MCNF`, `UMCNF`: cubic
  mutation rules, mutation clauses, MCNF, and UMCNF formulas (`main.tex:571-589`).
* `Papers.arxiv_2307_12098.mutationRules`: the five-rule inference system over mutation
  clauses from Figure 2 (`fig:inferences`, `main.tex:635-692`).

## Main results

* `Papers.arxiv_2307_12098.pr_overwrite_semantics`: Theorem 2 (`main.tex:524-527`).
* `Papers.arxiv_2307_12098.sr_mutation_semantics`: Theorem 3 (`thm:srsemantics`,
  `main.tex:595-618`).
* `Papers.arxiv_2307_12098.mutationRules_sound` and `mutationProof_sound`: Theorem 4
  (`main.tex:694-717`).
* `Papers.arxiv_2307_12098.translate_dsrProof` and `translate_dsrRefutation`: translation
  of DSR proofs and refutations into model-preserving DAG proofs over mutation clauses
  (`main.tex:734-769`).
* `Papers.arxiv_2307_12098.not_valid_nabla_taut_different_clause`: counterexample showing
  `∇(σ := C̄). D` is not a zero-premise axiom when `D ≠ C` (`main.tex:750-752`).
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Overwrite Logic (`main.tex:497-533`) -/

/-- An *overwrite rule* `(Q := T)` where `Q` (effect) and `T` (trigger) are cubes
(`main.tex:511-515`). -/
@[ext]
structure OverwriteRule (V : Type*) where
  /-- The effect cube `Q` overwritten when the trigger holds. -/
  effect : Cube V
  /-- The trigger cube `T`. -/
  trigger : Cube V

/-- Apply an overwrite rule `(Q := T)` to a model `I`: returns `I ∘ Q^\star` if `I ⊨ T`,
and `I` otherwise (`main.tex:513-515`). -/
@[expose] def OverwriteRule.applyModel [DecidableEq V] (I : V → Bool)
    (ε : OverwriteRule V) : V → Bool :=
  if ε.trigger.Sat I then AtomicSubst.applyModel I ε.effect.toSubst else I

/-- An *overwrite clause* `∇ ε₁ … εₙ. C` (`main.tex:517-520`). -/
@[ext]
structure OverwriteClause (V : Type*) where
  /-- The sequence of overwrite rules `ε₁, …, εₙ`. -/
  rules : List (OverwriteRule V)
  /-- The underlying propositional clause `C`. -/
  clause : Clause V

/-- Semantics of an overwrite clause: `I ⊨ ∇ ε₁ … εₙ. C` iff `I ∘ ε₁ ∘ … ∘ εₙ ⊨ C`
(`main.tex:519-520`). -/
@[expose] def OverwriteClause.Sat [DecidableEq V] (oc : OverwriteClause V)
    (I : V → Bool) : Prop :=
  oc.clause.Sat (oc.rules.foldl OverwriteRule.applyModel I)

/-- A uniformly overwritten CNF formula `∇ ε₁ … εₙ. F` (`main.tex:526`). -/
@[ext]
structure OverwriteUMCNF (V : Type*) where
  /-- The sequence of overwrite rules. -/
  rules : List (OverwriteRule V)
  /-- The underlying CNF formula `F`. -/
  formula : CNFFormula V

/-- Semantics of a uniformly overwritten CNF formula. -/
@[expose] def OverwriteUMCNF.Sat [DecidableEq V] (of : OverwriteUMCNF V)
    (I : V → Bool) : Prop :=
  of.formula.Sat (of.rules.foldl OverwriteRule.applyModel I)

/-! ### General Mutation Logic and Cubic Fragment (`main.tex:534-590`) -/

/-- General *mutation formulas* extending propositional logic with the mutation operator
`∇(σ := τ). φ` (`main.tex:560-569`). -/
inductive MutationFormula (V : Type*) where
  /-- An atomic formula (literal, `⊤`, or `⊥`). -/
  | atom (a : Atom V)
  /-- Negation `¬φ`. -/
  | not (φ : MutationFormula V)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : MutationFormula V)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : MutationFormula V)
  /-- Conditional mutation `∇(σ := τ). φ`. -/
  | mutate (σ : AtomicSubst V) (τ φ : MutationFormula V)

/-- Recursive satisfaction semantics for general mutation formulas (`main.tex:553-566`). -/
@[expose] def MutationFormula.Sat (I : V → Bool) : MutationFormula V → Prop
  | .atom a => a.Sat I
  | .not φ => ¬ φ.Sat I
  | .and φ ψ => φ.Sat I ∧ ψ.Sat I
  | .or φ ψ => φ.Sat I ∨ ψ.Sat I
  | .mutate σ τ φ =>
    let _ : Decidable (τ.Sat I) := Classical.propDecidable _
    φ.Sat (if τ.Sat I then AtomicSubst.applyModel I σ else I)

/-- Distributivity of `∇` over conjunction (`main.tex:584-586`). -/
theorem MutationFormula.sat_mutate_and (I : V → Bool) (σ : AtomicSubst V)
    (τ φ ψ : MutationFormula V) :
    (MutationFormula.mutate σ τ (.and φ ψ)).Sat I ↔
      (MutationFormula.mutate σ τ φ).Sat I ∧ (MutationFormula.mutate σ τ ψ).Sat I := Iff.rfl

/-- Distributivity of `∇` over disjunction (`main.tex:584-586`). -/
theorem MutationFormula.sat_mutate_or (I : V → Bool) (σ : AtomicSubst V)
    (τ φ ψ : MutationFormula V) :
    (MutationFormula.mutate σ τ (.or φ ψ)).Sat I ↔
      (MutationFormula.mutate σ τ φ).Sat I ∨ (MutationFormula.mutate σ τ ψ).Sat I := Iff.rfl

/-- Distributivity of `∇` over negation (`main.tex:584-586`). -/
theorem MutationFormula.sat_mutate_not (I : V → Bool) (σ : AtomicSubst V)
    (τ φ : MutationFormula V) :
    (MutationFormula.mutate σ τ (.not φ)).Sat I ↔
      ¬ (MutationFormula.mutate σ τ φ).Sat I := Iff.rfl

/-- A *cubic mutation rule* `(σ := Q)` where `σ` is an atomic substitution and `Q` is a
propositional cube (`main.tex:573-574`). -/
@[ext]
structure CubicMutationRule (V : Type*) where
  /-- The effect atomic substitution `σ`. -/
  effect : AtomicSubst V
  /-- The trigger cube `Q`. -/
  trigger : Cube V

/-- Embed an overwrite rule `(Q := T)` as the cubic mutation rule `(Q^\star := T)`. -/
@[expose] def OverwriteRule.toCubicMutationRule [DecidableEq V]
    (ε : OverwriteRule V) : CubicMutationRule V :=
  ⟨ε.effect.toSubst, ε.trigger⟩

/-- Application of a cubic mutation rule `(σ := Q)` to a model `I`:
returns `I ∘ σ` if `I ⊨ Q`, and `I` otherwise (`main.tex:550-558`). -/
@[expose] def CubicMutationRule.applyModel (I : V → Bool)
    (ε : CubicMutationRule V) : V → Bool :=
  if ε.trigger.Sat I then AtomicSubst.applyModel I ε.effect else I

theorem CubicMutationRule.applyModel_of_sat {I : V → Bool} {ε : CubicMutationRule V}
    (h : ε.trigger.Sat I) :
    ε.applyModel I = AtomicSubst.applyModel I ε.effect :=
  ite_eq_left h

theorem CubicMutationRule.applyModel_of_not_sat {I : V → Bool} {ε : CubicMutationRule V}
    (h : ¬ ε.trigger.Sat I) :
    ε.applyModel I = I :=
  ite_eq_right h

/-- Apply a list of cubic mutation rules `ε₁, …, εₙ` sequentially to a model `I`, computing
`I ∘ ε₁ ∘ … ∘ εₙ`. -/
@[expose] def applyMutationPrefix (I : V → Bool) (εs : List (CubicMutationRule V)) : V → Bool :=
  εs.foldl CubicMutationRule.applyModel I

@[simp] theorem applyMutationPrefix_nil (I : V → Bool) :
    applyMutationPrefix I [] = I := rfl

@[simp] theorem applyMutationPrefix_cons (I : V → Bool) (ε : CubicMutationRule V)
    (εs : List (CubicMutationRule V)) :
    applyMutationPrefix I (ε :: εs) = applyMutationPrefix (ε.applyModel I) εs := rfl

@[simp] theorem applyMutationPrefix_append (I : V → Bool)
    (εs₁ εs₂ : List (CubicMutationRule V)) :
    applyMutationPrefix I (εs₁ ++ εs₂) =
      applyMutationPrefix (applyMutationPrefix I εs₁) εs₂ :=
  List.foldl_append

theorem applyMutationPrefix_singleton (I : V → Bool) (ε : CubicMutationRule V) :
    applyMutationPrefix I [ε] = ε.applyModel I := rfl

/-- A *mutation clause* `∇ ε⃗. C` (`main.tex:578-579`). -/
@[ext]
structure MutationClause (V : Type*) where
  /-- The mutation prefix `ε⃗`. -/
  rules : List (CubicMutationRule V)
  /-- The underlying propositional clause `C`. -/
  clause : Clause V

/-- Semantics of a mutation clause: `I ⊨ ∇ ε⃗. C` iff `I ∘ ε⃗ ⊨ C`. -/
@[expose] def MutationClause.Sat (mc : MutationClause V) (I : V → Bool) : Prop :=
  mc.clause.Sat (applyMutationPrefix I mc.rules)

/-- A *mutation CNF formula* (MCNF) is a finite set of mutation clauses (`main.tex:580-582`). -/
abbrev MCNF (V : Type*) : Type _ := Finset (MutationClause V)

/-- Conjunctive semantics of an MCNF formula (`main.tex:581-582`). -/
@[expose] def MCNF.Sat (M : MCNF V) (I : V → Bool) : Prop :=
  ∀ mc ∈ M, mc.Sat I

/-- A *uniformly mutation CNF formula* (UMCNF) `∇ ε⃗. F` (`main.tex:583-588`). -/
@[ext]
structure UMCNF (V : Type*) where
  /-- The uniform mutation prefix `ε⃗`. -/
  rules : List (CubicMutationRule V)
  /-- The underlying CNF formula `F`. -/
  formula : CNFFormula V

/-- Semantics of a UMCNF formula: `I ⊨ ∇ ε⃗. F` iff `I ∘ ε⃗ ⊨ F`. -/
@[expose] def UMCNF.Sat (U : UMCNF V) (I : V → Bool) : Prop :=
  U.formula.Sat (applyMutationPrefix I U.rules)

/-- Embed a UMCNF formula `∇ ε⃗. F` into MCNF as `{ ∇ ε⃗. C | C ∈ F }` (`main.tex:587-588`). -/
noncomputable def UMCNF.toMCNF (U : UMCNF V) : MCNF V := by
  classical
  exact U.formula.image (fun C => ⟨U.rules, C⟩)

/-- Distributivity of `∇` over conjunction: embedding UMCNF into MCNF preserves satisfaction
(`main.tex:584-588`). -/
theorem UMCNF.sat_toMCNF_iff (U : UMCNF V) (I : V → Bool) :
    U.toMCNF.Sat I ↔ U.Sat I := by
  classical
  constructor
  · intro h C hC
    exact h ⟨U.rules, C⟩ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  · intro h φ hφ
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hφ
    exact h C hC

/-! ### Theorem 3 (`thm:srsemantics`, `main.tex:595-618`) and Theorem 2 (`main.tex:524-527`) -/

/-- **Theorem 3** (`thm:srsemantics`, `main.tex:595-618`):
Let `F` be a CNF formula and `C` be an SR clause over `F` upon an atomic substitution `σ`.
Then `F ⊨ ∇(σ := C̄). (F ∪ {C})`. -/
theorem sr_mutation_semantics [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsSR F C σ) (I : V → Bool) (hI : F.Sat I) :
    (UMCNF.mk [⟨σ, C.comp⟩] (insert C F)).Sat I := by
  change (insert C F).Sat (CubicMutationRule.applyModel I ⟨σ, C.comp⟩)
  by_cases hC : C.Sat I
  · have hnot : ¬ C.comp.Sat I := by rwa [Clause.sat_comp_iff, Classical.not_not]
    rw [CubicMutationRule.applyModel_of_not_sat hnot]
    exact (CNFFormula.sat_insert_iff C F I).mpr ⟨hC, hI⟩
  · have htrig : C.comp.Sat I := (Clause.sat_comp_iff C I).mpr hC
    rw [CubicMutationRule.applyModel_of_sat htrig]
    refine (CNFFormula.sat_insert_iff C F _).mpr ⟨?_, ?_⟩
    · exact (trivializes_iff_forall_sat C σ).mp h.1 I
    · intro D hD
      by_cases htriv : σ.Trivializes D
      · exact (trivializes_iff_forall_sat D σ).mp htriv I
      · rw [sat_applySubst_clause_iff D σ htriv I]
        by_cases hent : C.comp.EntailsClause (D.reduct σ htriv)
        · exact hent I htrig
        · have hcomp : C.Compatible (D.reduct σ htriv) :=
            (Clause.compatible_iff_not_entails C _).mpr hent
          have hsat := entails_of_isRUP (h.2 D hD htriv hcomp) I hI
          exact ((Clause.sat_union_iff C _ hcomp I).mp hsat).resolve_left hC

/-- **Theorem 2** (`main.tex:524-527`):
Let `C` be a PR clause over a CNF formula `F` upon a cube `Q`.
Then `F ⊨ ∇(Q := C̄). (F ∪ {C})` in overwrite logic. -/
theorem pr_overwrite_semantics [DecidableEq V] {F : CNFFormula V} {C : Clause V} {Q : Cube V}
    (h : IsPR F C Q) (I : V → Bool) (hI : F.Sat I) :
    (OverwriteUMCNF.mk [⟨Q, C.comp⟩] (insert C F)).Sat I :=
  sr_mutation_semantics (isSR_of_isPR h) I hI

/-- Theorem 2 also holds for the literal `main.tex:412-414` definition `IsPRLiteral`. -/
theorem prLiteral_overwrite_semantics [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {Q : Cube V} (h : IsPRLiteral F C Q) (I : V → Bool) (hI : F.Sat I) :
    (OverwriteUMCNF.mk [⟨Q, C.comp⟩] (insert C F)).Sat I :=
  pr_overwrite_semantics (isPR_of_isPRLiteral h) I hI

/-! ### Proof System over Mutation Clauses (Figure 2, Theorem 4, `main.tex:635-717`) -/

/-- The inference rules of the proof system over mutation clauses from Figure 2 (`fig:inferences`,
`main.tex:635-692`), expressed as `Cslib.Logic.PL.LineRule (MutationClause V)`:
* `res`: resolution under a shared mutation prefix `ε⃗`.
* `sub`: subsumption (`C ⊆ D`) under `ε⃗`.
* `∇taut`: zero-premise axiom `∇ ε⃗. ∇(σ := C̄). C` whenever `σ` trivializes `C`.
* `∇intro`: introducing a mutation `(σ := Q)` onto `∇ ε⃗. C` (with side premise
  `∇ ε⃗. (Q̄ ∨ C|_σ)` only when `σ` does not trivialize `C` and `Q ⊭ C|_σ`).
* `∇elim`: eliminating a mutation `(σ := Q)` from `∇ ε⃗. ∇(σ := Q). C` and
  `∇ ε⃗. ∇(σ := Q). C|_σ` to derive `∇ ε⃗. C|_σ` when `σ` does not trivialize `C`. -/
inductive MutationRule [DecidableEq V] : LineRule (MutationClause V) → Prop
  /-- `res` (`main.tex:641-648`): resolution under prefix `εs`. -/
  | res (εs : List (CubicMutationRule V)) (C D : Clause V) (l : Literal V)
      (hlC : l ∈ C) (hnlD : Std.Sat.Literal.negate l ∈ D)
      (hcomp : (C.erase l).Compatible (D.erase (Std.Sat.Literal.negate l))) :
      MutationRule ⟨[⟨εs, C⟩, ⟨εs, D⟩],
        ⟨εs, (C.erase l).union (D.erase (Std.Sat.Literal.negate l)) hcomp⟩⟩
  /-- `sub` (`main.tex:650-659`): subsumption `C ⊆ D` under prefix `εs`. -/
  | sub (εs : List (CubicMutationRule V)) (C D : Clause V) (hCD : C ⊆ D) :
      MutationRule ⟨[⟨εs, C⟩], ⟨εs, D⟩⟩
  /-- `∇taut` (`main.tex:660-668`): zero-premise axiom when `σ` trivializes `C`. -/
  | nablaTaut (εs : List (CubicMutationRule V)) (σ : AtomicSubst V) (C : Clause V)
      (htriv : σ.Trivializes C) :
      MutationRule ⟨[], ⟨εs ++ [⟨σ, C.comp⟩], C⟩⟩
  /-- `∇intro` (trivialized reduct case): when `σ` trivializes `C`, no `⋆` premise is needed. -/
  | nablaIntroTriv (εs : List (CubicMutationRule V)) (σ : AtomicSubst V) (Q : Cube V)
      (C : Clause V) (htriv : σ.Trivializes C) :
      MutationRule ⟨[⟨εs, C⟩], ⟨εs ++ [⟨σ, Q⟩], C⟩⟩
  /-- `∇intro` (entailed reduct case, `main.tex:670-678`): when `Q ⊨ C|_σ`, no `⋆` premise is
  needed. -/
  | nablaIntroEntails (εs : List (CubicMutationRule V)) (σ : AtomicSubst V) (Q : Cube V)
      (C : Clause V) (hnt : ¬ σ.Trivializes C) (hent : Q.EntailsClause (C.reduct σ hnt)) :
      MutationRule ⟨[⟨εs, C⟩], ⟨εs ++ [⟨σ, Q⟩], C⟩⟩
  /-- `∇intro` (general case with `⋆` premise, `main.tex:670-678`): when `Q ⊭ C|_σ`, requires
  the side premise `∇ ε⃗. (Q̄ ∨ C|_σ)`. -/
  | nablaIntroSide (εs : List (CubicMutationRule V)) (σ : AtomicSubst V) (Q : Cube V)
      (C : Clause V) (hnt : ¬ σ.Trivializes C) (hcomp : Q.comp.Compatible (C.reduct σ hnt)) :
      MutationRule ⟨[⟨εs, C⟩, ⟨εs, Q.comp.union (C.reduct σ hnt) hcomp⟩],
        ⟨εs ++ [⟨σ, Q⟩], C⟩⟩
  /-- `∇elim` (`main.tex:680-690`): eliminate `(σ := Q)` when `σ` does not trivialize `C`. -/
  | nablaElim (εs : List (CubicMutationRule V)) (σ : AtomicSubst V) (Q : Cube V)
      (C : Clause V) (hnt : ¬ σ.Trivializes C) :
      MutationRule ⟨[⟨εs ++ [⟨σ, Q⟩], C⟩, ⟨εs ++ [⟨σ, Q⟩], C.reduct σ hnt⟩],
        ⟨εs, C.reduct σ hnt⟩⟩

/-- The set of inference rules of the Figure 2 proof system over mutation clauses. -/
@[expose] def mutationRules (V : Type*) [DecidableEq V] : Set (LineRule (MutationClause V)) :=
  { r | MutationRule r }

/-- Initial hypotheses in a mutation-logic derivation from a CNF formula `F`: the unmutated
clauses `∇ []. C` for `C ∈ F`. -/
@[expose] def baseMutationHyps (F : CNFFormula V) : Set (MutationClause V) :=
  { mc | ∃ C ∈ F, mc = ⟨[], C⟩ }

/-- **Theorem 4** (`main.tex:694-717`):
Every inference rule in Figure 2 (`fig:inferences`) is sound: any model satisfying all premises
of a rule satisfies its conclusion as well. -/
theorem mutationRules_sound [DecidableEq V] {r : LineRule (MutationClause V)}
    (hr : r ∈ mutationRules V) {I : V → Bool}
    (hp : ∀ p ∈ r.premises, p.Sat I) : r.concl.Sat I := by
  change MutationRule r at hr
  cases hr with
  | res εs C D l _ _ hcomp =>
    have hC : C.Sat (applyMutationPrefix I εs) := hp ⟨εs, C⟩ List.mem_cons_self
    have hD : D.Sat (applyMutationPrefix I εs) :=
      hp ⟨εs, D⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    change ((C.erase l).union (D.erase (Std.Sat.Literal.negate l)) hcomp).Sat
      (applyMutationPrefix I εs)
    rw [Clause.sat_union_iff]
    obtain ⟨m, hmC, hmI⟩ := hC
    by_cases hml : m = l
    · subst hml
      obtain ⟨k, hkD, hkI⟩ := hD
      have hkne : k ≠ Std.Sat.Literal.negate m := by
        intro hkeq; subst hkeq; rw [Literal.eval_negate, hmI] at hkI; simp at hkI
      exact Or.inr ⟨k, Clause.mem_erase.mpr ⟨hkne, hkD⟩, hkI⟩
    · exact Or.inl ⟨m, Clause.mem_erase.mpr ⟨hml, hmC⟩, hmI⟩
  | sub εs C D hCD =>
    have hC : C.Sat (applyMutationPrefix I εs) := hp ⟨εs, C⟩ List.mem_cons_self
    exact hC.mono hCD
  | nablaTaut εs σ C htriv =>
    change C.Sat (applyMutationPrefix I (εs ++ [⟨σ, C.comp⟩]))
    rw [applyMutationPrefix_append, applyMutationPrefix_singleton]
    set J := applyMutationPrefix I εs
    by_cases hC : C.Sat J
    · have hnot : ¬ C.comp.Sat J := by rwa [Clause.sat_comp_iff, Classical.not_not]
      rwa [CubicMutationRule.applyModel_of_not_sat hnot]
    · have htrig : C.comp.Sat J := (Clause.sat_comp_iff C J).mpr hC
      rw [CubicMutationRule.applyModel_of_sat htrig]
      exact (trivializes_iff_forall_sat C σ).mp htriv J
  | nablaIntroTriv εs σ Q C htriv =>
    have hC : C.Sat (applyMutationPrefix I εs) := hp ⟨εs, C⟩ List.mem_cons_self
    change C.Sat (applyMutationPrefix I (εs ++ [⟨σ, Q⟩]))
    rw [applyMutationPrefix_append, applyMutationPrefix_singleton]
    set J := applyMutationPrefix I εs
    by_cases hQ : Q.Sat J
    · rw [CubicMutationRule.applyModel_of_sat hQ]
      exact (trivializes_iff_forall_sat C σ).mp htriv J
    · rwa [CubicMutationRule.applyModel_of_not_sat hQ]
  | nablaIntroEntails εs σ Q C hnt hent =>
    have hC : C.Sat (applyMutationPrefix I εs) := hp ⟨εs, C⟩ List.mem_cons_self
    change C.Sat (applyMutationPrefix I (εs ++ [⟨σ, Q⟩]))
    rw [applyMutationPrefix_append, applyMutationPrefix_singleton]
    set J := applyMutationPrefix I εs
    by_cases hQ : Q.Sat J
    · rw [CubicMutationRule.applyModel_of_sat hQ, sat_applySubst_clause_iff C σ hnt J]
      exact hent J hQ
    · rwa [CubicMutationRule.applyModel_of_not_sat hQ]
  | nablaIntroSide εs σ Q C hnt hcomp =>
    have hC : C.Sat (applyMutationPrefix I εs) := hp ⟨εs, C⟩ List.mem_cons_self
    have hside : (Q.comp.union (C.reduct σ hnt) hcomp).Sat (applyMutationPrefix I εs) :=
      hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
    change C.Sat (applyMutationPrefix I (εs ++ [⟨σ, Q⟩]))
    rw [applyMutationPrefix_append, applyMutationPrefix_singleton]
    set J := applyMutationPrefix I εs
    by_cases hQ : Q.Sat J
    · rw [CubicMutationRule.applyModel_of_sat hQ, sat_applySubst_clause_iff C σ hnt J]
      have hnotQcomp : ¬ Q.comp.Sat J := by rwa [Cube.sat_comp_iff, Classical.not_not]
      exact ((Clause.sat_union_iff Q.comp _ hcomp J).mp hside).resolve_left hnotQcomp
    · rwa [CubicMutationRule.applyModel_of_not_sat hQ]
  | nablaElim εs σ Q C hnt =>
    have h1 : C.Sat (applyMutationPrefix I (εs ++ [⟨σ, Q⟩])) := hp _ List.mem_cons_self
    have h2 : (C.reduct σ hnt).Sat (applyMutationPrefix I (εs ++ [⟨σ, Q⟩])) :=
      hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [applyMutationPrefix_append, applyMutationPrefix_singleton] at h1 h2
    set J := applyMutationPrefix I εs
    by_cases hQ : Q.Sat J
    · rw [CubicMutationRule.applyModel_of_sat hQ] at h1
      exact (sat_applySubst_clause_iff C σ hnt J).mp h1
    · rwa [CubicMutationRule.applyModel_of_not_sat hQ] at h2

/-- **Model-preserving soundness of DAG proofs in mutation logic**:
every line derived from `F` in `LineProof (mutationRules V) (baseMutationHyps F)` holds under
every model of `F`. -/
theorem mutationProof_sound [DecidableEq V] {F : CNFFormula V}
    {ls : List (MutationClause V)}
    (hproof : LineProof (mutationRules V) (baseMutationHyps F) ls)
    {I : V → Bool} (hI : F.Sat I) :
    ∀ mc ∈ ls, mc.Sat I := by
  induction hproof with
  | nil => intro _ hm; exact (List.not_mem_nil hm).elim
  | hyp _ hx ih =>
    intro mc hmc
    rcases List.mem_cons.mp hmc with rfl | htail
    · obtain ⟨C, hCF, rfl⟩ := hx
      exact hI C hCF
    · exact ih mc htail
  | step _ hr hp ih =>
    intro mc hmc
    rcases List.mem_cons.mp hmc with rfl | htail
    · exact mutationRules_sound hr fun p hp' => ih p (hp p hp')
    · exact ih mc htail

/-- If a mutation-logic DAG proof from `F` derives the unmutated empty clause `⟨[], ∅⟩`,
then `F` is unsatisfiable. -/
theorem not_satisfiable_of_mutationRefutation [DecidableEq V] {F : CNFFormula V}
    {ls : List (MutationClause V)}
    (hproof : LineProof (mutationRules V) (baseMutationHyps F) ls)
    (hempty : (⟨[], ∅⟩ : MutationClause V) ∈ ls) : ¬ F.Satisfiable :=
  fun ⟨I, hI⟩ => Clause.not_sat_empty I (mutationProof_sound hproof hI ⟨[], ∅⟩ hempty)

/-! ### Translation of DSR Proofs to Mutation-Logic DAG Proofs (`main.tex:734-769`) -/

/-- Lift a RUP clause `C` over `G` to a mutation-logic DAG extension under prefix `εs`:
if every `⟨εs, D⟩` for `D ∈ G` already appears in a derivation `ls`, then `⟨εs, C⟩` can be
derived on top of `ls` using only `sub` and `res` (Step 2 & 3(c), `main.tex:744-745, 756-762`). -/
theorem mutationProof_extend_of_isRUP [DecidableEq V] {Γ : Set (MutationClause V)}
    {εs : List (CubicMutationRule V)} {G : CNFFormula V} {C : Clause V}
    (hrup : IsRUP G C) {ls : List (MutationClause V)}
    (hls : LineProof (mutationRules V) Γ ls)
    (hcov : ∀ D ∈ G, (⟨εs, D⟩ : MutationClause V) ∈ ls) :
    ∃ ls', LineProof (mutationRules V) Γ (ls' ++ ls) ∧
      (⟨εs, C⟩ : MutationClause V) ∈ ls' ++ ls := by
  have hsm : SubsumptionMergeChain G C := isRUP_iff_smChain.mp hrup
  clear hrup
  induction hsm with
  | @sub E₀ A₀ hE₀ hsub =>
    have hrule : (⟨[⟨εs, E₀⟩], ⟨εs, A₀⟩⟩ : LineRule (MutationClause V)) ∈ mutationRules V :=
      MutationRule.sub εs E₀ A₀ hsub
    refine ⟨[⟨εs, A₀⟩], hls.step hrule ?_, List.mem_cons_self⟩
    intro p hp
    rw [List.mem_singleton] at hp
    exact hp ▸ hcov E₀ hE₀
  | @res A E l _ hE hl hnl hss ih =>
    obtain ⟨ls₁, hproof₁, hAin⟩ := ih
    have hlnotE : l ∉ E := fun hlE => E.notTaut l hlE hnl
    have hcomp : (A.erase l).Compatible (E.erase (Std.Sat.Literal.negate l)) := by
      intro m hmA hmE
      have hmA' : m ∈ A := (Clause.mem_erase.mp hmA).2
      have hnegA : Std.Sat.Literal.negate m ∈ A := hss hmE
      exact A.notTaut m hmA' hnegA
    have hunion : (A.erase l).union (E.erase (Std.Sat.Literal.negate l)) hcomp = A.erase l := by
      apply Clause.ext
      exact selfSubsuming_resolvent_eq_erase hnl hss
    have hrule : (⟨[⟨εs, A⟩, ⟨εs, E⟩], ⟨εs, A.erase l⟩⟩ : LineRule (MutationClause V)) ∈
        mutationRules V := by
      rw [← hunion]
      exact MutationRule.res εs A E l hl hnl hcomp
    refine ⟨⟨εs, A.erase l⟩ :: ls₁, hproof₁.step hrule ?_, List.mem_cons_self⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hAin
    · rw [List.mem_singleton] at hp'
      exact hp' ▸ List.mem_append_right ls₁ (hcov E hE)

/-- Derive a mutated clause `⟨εs ++ [⟨σ, C.comp⟩], D⟩` from `ls` whenever `D ∈ G` satisfies
`SatisfiesSRCond G C σ D` and every `⟨εs, B⟩` (`B ∈ G`) is already in `ls`. -/
theorem mutationProof_extend_of_satisfiesSRCond [DecidableEq V] {Γ : Set (MutationClause V)}
    {εs : List (CubicMutationRule V)} {G : CNFFormula V} {C D : Clause V} {σ : AtomicSubst V}
    (hcond : SatisfiesSRCond G C σ D)
    {ls : List (MutationClause V)} (hls : LineProof (mutationRules V) Γ ls)
    (hcov : ∀ B ∈ G, (⟨εs, B⟩ : MutationClause V) ∈ ls) (hDin : (⟨εs, D⟩ : MutationClause V) ∈ ls) :
    ∃ ls', LineProof (mutationRules V) Γ (ls' ++ ls) ∧
      (⟨εs ++ [⟨σ, C.comp⟩], D⟩ : MutationClause V) ∈ ls' ++ ls := by
  by_cases htriv : σ.Trivializes D
  · have hrule : (⟨[⟨εs, D⟩], ⟨εs ++ [⟨σ, C.comp⟩], D⟩⟩ : LineRule (MutationClause V)) ∈
        mutationRules V :=
      MutationRule.nablaIntroTriv εs σ C.comp D htriv
    refine ⟨[⟨εs ++ [CubicMutationRule.mk σ C.comp], D⟩], hls.step hrule ?_, List.mem_cons_self⟩
    intro p hp; rw [List.mem_singleton] at hp; exact hp ▸ hDin
  · by_cases hent : C.comp.EntailsClause (D.reduct σ htriv)
    · have hrule : (⟨[⟨εs, D⟩], ⟨εs ++ [⟨σ, C.comp⟩], D⟩⟩ : LineRule (MutationClause V)) ∈
          mutationRules V :=
        MutationRule.nablaIntroEntails εs σ C.comp D htriv hent
      refine ⟨[⟨εs ++ [CubicMutationRule.mk σ C.comp], D⟩], hls.step hrule ?_, List.mem_cons_self⟩
      intro p hp; rw [List.mem_singleton] at hp; exact hp ▸ hDin
    · have hcomp : C.Compatible (D.reduct σ htriv) :=
        (Clause.compatible_iff_not_entails C _).mpr hent
      have hrup : IsRUP G (C.union (D.reduct σ htriv) hcomp) := hcond htriv hcomp
      obtain ⟨ls₁, hproof₁, hsideIn⟩ := mutationProof_extend_of_isRUP hrup hls hcov
      have hcompQ : C.comp.comp.Compatible (D.reduct σ htriv) := by
        rwa [Clause.comp_comp]
      have hunionEq : C.comp.comp.union (D.reduct σ htriv) hcompQ =
          C.union (D.reduct σ htriv) hcomp := by
        ext m
        change m ∈ C.comp.comp.union _ _ ↔ m ∈ C.union _ _
        simp only [Clause.mem_union, Clause.comp_comp]
      have hrule : (⟨[⟨εs, D⟩, ⟨εs, C.union (D.reduct σ htriv) hcomp⟩],
          ⟨εs ++ [⟨σ, C.comp⟩], D⟩⟩ : LineRule (MutationClause V)) ∈ mutationRules V := by
        rw [← hunionEq]
        exact MutationRule.nablaIntroSide εs σ C.comp D htriv hcompQ
      refine ⟨⟨εs ++ [CubicMutationRule.mk σ C.comp], D⟩ :: ls₁, hproof₁.step hrule ?_,
        List.mem_cons_self⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_append_right ls₁ hDin
      · rw [List.mem_singleton] at hp'
        exact hp' ▸ hsideIn

/-- Step 4 (`main.tex:764-768`): iteratively eliminate all mutation rules from `∇ ε⃗. []` using
`∇elim` and the identity `[]|_σ = []`, yielding the unmutated empty clause `[]`. -/
theorem mutationProof_elim_empty [DecidableEq V] {Γ : Set (MutationClause V)} :
    ∀ (εs : List (CubicMutationRule V)) {ls : List (MutationClause V)},
      LineProof (mutationRules V) Γ ls →
      (⟨εs, ∅⟩ : MutationClause V) ∈ ls →
      ∃ ls', LineProof (mutationRules V) Γ (ls' ++ ls) ∧
        (⟨[], ∅⟩ : MutationClause V) ∈ ls' ++ ls
  | [], ls, hls, hin => ⟨[], hls, hin⟩
  | ε :: εs, ls, hls, hin => by
    -- Peel from the right by reverse induction on `ε :: εs`.
    have haux : ∀ (n : ℕ) (ρ : List (CubicMutationRule V)), ρ.length = n →
        ∀ {ls : List (MutationClause V)}, LineProof (mutationRules V) Γ ls →
          (⟨ρ, ∅⟩ : MutationClause V) ∈ ls →
          ∃ ls', LineProof (mutationRules V) Γ (ls' ++ ls) ∧
            (⟨[], ∅⟩ : MutationClause V) ∈ ls' ++ ls := by
      intro n
      induction n with
      | zero =>
        intro ρ hlen ls hls hin
        obtain rfl : ρ = [] := List.eq_nil_of_length_eq_zero hlen
        exact ⟨[], hls, hin⟩
      | succ k ih =>
        intro ρ hlen ls hls hin
        have hne : ρ ≠ [] := fun h => by simp [h] at hlen
        have hsplit : ρ = ρ.dropLast ++ [ρ.getLast hne] := (List.dropLast_append_getLast hne).symm
        let pre := ρ.dropLast
        let last := ρ.getLast hne
        have hpreLen : pre.length = k := by
          simp [pre, List.length_dropLast, hlen]
        have hnt : ¬ last.effect.Trivializes (∅ : Clause V) := last.effect.not_trivializes_empty
        have hred : (∅ : Clause V).reduct last.effect hnt = ∅ := Clause.reduct_empty last.effect
        have hrule : (⟨[⟨pre ++ [last], ∅⟩, ⟨pre ++ [last], ∅⟩], ⟨pre, ∅⟩⟩ :
            LineRule (MutationClause V)) ∈ mutationRules V := by
          have h := MutationRule.nablaElim pre last.effect last.trigger ∅ hnt
          rwa [hred] at h
        have hin' : (⟨pre ++ [last], ∅⟩ : MutationClause V) ∈ ls := by
          rwa [← hsplit]
        have hstep : LineProof (mutationRules V) Γ (⟨pre, ∅⟩ :: ls) :=
          hls.step hrule fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hin'
            · rw [List.mem_singleton] at hp'; exact hp' ▸ hin'
        obtain ⟨ls', hproof', hempty⟩ := ih pre hpreLen hstep List.mem_cons_self
        refine ⟨ls' ++ [⟨pre, ∅⟩], ?_, ?_⟩
        · simpa [List.append_assoc] using hproof'
        · simpa [List.append_assoc] using hempty
    exact haux (ε :: εs).length (ε :: εs) rfl hls hin

/-- **DSR-to-mutation-logic translation (`main.tex:734-763`)**:
Every valid DSR proof from `F` to `G` translates to a model-preserving DAG derivation in
`LineProof (mutationRules V) (baseMutationHyps F)` deriving `∇ ε⃗. D` for every `D ∈ G`
under a single uniform mutation prefix `ε⃗`. -/
theorem translate_dsrProof [DecidableEq V] {F G : CNFFormula V} {π : List (DSRStep V)}
    (h : DSRProof F π G) :
    ∃ (εs : List (CubicMutationRule V)) (ls : List (MutationClause V)),
      LineProof (mutationRules V) (baseMutationHyps F) ls ∧
      ∀ D ∈ G, (⟨εs, D⟩ : MutationClause V) ∈ ls := by
  -- Prove a stronger incremental form starting from any already-derived prefix `εs` and `ls`.
  have hgen : ∀ {H G : CNFFormula V} {π : List (DSRStep V)}, DSRProof H π G →
      ∀ (εs : List (CubicMutationRule V)) (ls : List (MutationClause V)),
        LineProof (mutationRules V) (baseMutationHyps F) ls →
        (∀ D ∈ H, (⟨εs, D⟩ : MutationClause V) ∈ ls) →
        ∃ (εs' : List (CubicMutationRule V)) (ls' : List (MutationClause V)),
          LineProof (mutationRules V) (baseMutationHyps F) ls' ∧
          ∀ D ∈ G, (⟨εs', D⟩ : MutationClause V) ∈ ls' := by
    intro H G π hproof
    induction hproof with
    | nil H =>
      intro εs ls hls hcov
      exact ⟨εs, ls, hls, hcov⟩
    | @cons H G s rest hs _ ih =>
      intro εs ls hls hcov
      cases s with
      | delete C =>
        exact ih εs ls hls fun D hD => hcov D (Finset.mem_of_mem_erase hD)
      | introRUP C =>
        obtain ⟨ls₁, hproof₁, hCin⟩ := mutationProof_extend_of_isRUP hs hls hcov
        refine ih εs (ls₁ ++ ls) hproof₁ fun D hD => ?_
        rcases Finset.mem_insert.mp hD with rfl | hDH
        · exact hCin
        · exact List.mem_append_right ls₁ (hcov D hDH)
      | introSR C σ =>
        let εs₁ := εs ++ [⟨σ, C.comp⟩]
        -- Step 3(a) for `C`: derive `⟨εs₁, C⟩` via `∇taut`
        have htautRule : (⟨[], ⟨εs₁, C⟩⟩ : LineRule (MutationClause V)) ∈ mutationRules V :=
          MutationRule.nablaTaut εs σ C hs.1
        have hlsC : LineProof (mutationRules V) (baseMutationHyps F) (⟨εs₁, C⟩ :: ls) :=
          hls.step htautRule fun _ hp => (List.not_mem_nil hp).elim
        -- Derive `⟨εs₁, D⟩` for every `D ∈ H` by Finset induction on `S ⊆ H`
        have hbatch : ∀ (S : Finset (Clause V)), S ⊆ H →
            ∃ lsS, LineProof (mutationRules V) (baseMutationHyps F) (lsS ++ (⟨εs₁, C⟩ :: ls)) ∧
              ∀ D ∈ S, (⟨εs₁, D⟩ : MutationClause V) ∈ lsS ++ (⟨εs₁, C⟩ :: ls) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨[], hlsC, fun _ h => (Finset.notMem_empty _ h).elim⟩
          | @insert D S hDnotS ihS =>
            intro hsub
            have hDH : D ∈ H := hsub (Finset.mem_insert_self D S)
            have hSH : S ⊆ H := fun B hB => hsub (Finset.mem_insert_of_mem hB)
            obtain ⟨lsS, hproofS, hcovS⟩ := ihS hSH
            have hcov_ext : ∀ B ∈ H, (⟨εs, B⟩ : MutationClause V) ∈
                lsS ++ (⟨εs₁, C⟩ :: ls) := fun B hB =>
              List.mem_append_right lsS (List.mem_cons_of_mem _ (hcov B hB))
            obtain ⟨lsD, hproofD, hDin⟩ :=
              mutationProof_extend_of_satisfiesSRCond (hs.2 D hDH) hproofS hcov_ext
                (hcov_ext D hDH)
            refine ⟨lsD ++ lsS, ?_, fun B hB => ?_⟩
            · simpa [List.append_assoc] using hproofD
            · rcases Finset.mem_insert.mp hB with rfl | hBS
              · simpa [List.append_assoc, εs₁] using hDin
              · have := List.mem_append_right lsD (hcovS B hBS)
                simpa [List.append_assoc] using this
        obtain ⟨lsH, hproofH, hcovH⟩ := hbatch H (Finset.Subset.refl H)
        refine ih εs₁ (lsH ++ (⟨εs₁, C⟩ :: ls)) hproofH fun D hD => ?_
        rcases Finset.mem_insert.mp hD with rfl | hDH
        · exact List.mem_append_right lsH List.mem_cons_self
        · exact hcovH D hDH
  -- Build initial lines covering all clauses `C ∈ F` as unmutated hypotheses `⟨[], C⟩`
  have hinit : ∀ (S : Finset (Clause V)), S ⊆ F →
      ∃ ls, LineProof (mutationRules V) (baseMutationHyps F) ls ∧
        ∀ D ∈ S, (⟨[], D⟩ : MutationClause V) ∈ ls := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], .nil, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert D S _ ihS =>
      intro hsub
      have hDF : D ∈ F := hsub (Finset.mem_insert_self D S)
      obtain ⟨ls, hls, hcov⟩ := ihS fun B hB => hsub (Finset.mem_insert_of_mem hB)
      refine ⟨⟨[], D⟩ :: ls, hls.hyp ⟨D, hDF, rfl⟩, fun B hB => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hBS
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hcov B hBS)
  obtain ⟨ls₀, hls₀, hcov₀⟩ := hinit F (Finset.Subset.refl F)
  exact hgen h [] ls₀ hls₀ hcov₀

/-- **DSR-refutation-to-mutation-logic translation (`main.tex:764-769`)**:
Every DSR refutation of `F` translates to a model-preserving DAG derivation in
`LineProof (mutationRules V) (baseMutationHyps F)` deriving the unmutated empty clause `⟨[], ∅⟩`. -/
theorem translate_dsrRefutation [DecidableEq V] {F : CNFFormula V} {π : List (DSRStep V)}
    (h : DSRRefutation F π) :
    ∃ ls : List (MutationClause V),
      LineProof (mutationRules V) (baseMutationHyps F) ls ∧
      (⟨[], ∅⟩ : MutationClause V) ∈ ls := by
  obtain ⟨G, hproof, hempty⟩ := h
  obtain ⟨εs, ls, hls, hcov⟩ := translate_dsrProof hproof
  obtain ⟨ls', hproof', hempty'⟩ := mutationProof_elim_empty εs hls (hcov ∅ hempty)
  exact ⟨ls' ++ ls, hproof', hempty'⟩

/-! ### Counterexample for the Prose Slip in Step 3(a) (`main.tex:750-752`) -/

/-- Compiling counterexample (`main.tex:750-752`):
When `σ` trivializes `D` with `D ≠ C`, the mutation clause `∇(σ := C̄). D` is not a valid
zero-premise tautology (unlike `∇taut` for `D = C`): take `C = [0]`, `D = [1]`,
`σ = {0 ↦ ⊤, 1 ↦ ⊤}`, and model `I(0) = true`, `I(1) = false`. Thus Step 3(a) for `D ∈ F`
requires premise `∇ ε⃗. D` via `∇intro` (`MutationRule.nablaIntroTriv`) rather than `∇taut`. -/
theorem not_valid_nabla_taut_different_clause :
    ∃ (C D : Clause ℕ) (σ : AtomicSubst ℕ) (I : ℕ → Bool),
      σ.Trivializes C ∧ σ.Trivializes D ∧ ¬ (MutationClause.mk [⟨σ, C.comp⟩] D).Sat I := by
  let C : Clause ℕ := Clause.singleton (0, true)
  let D : Clause ℕ := Clause.singleton (1, true)
  let σ : AtomicSubst ℕ := AtomicSubst.ofList [(0, .top), (1, .top)]
  let I : ℕ → Bool := fun v => decide (v = 0)
  have htrivC : σ.Trivializes C :=
    Or.inl ⟨(0, true), Clause.mem_singleton.mpr rfl, by rfl⟩
  have htrivD : σ.Trivializes D :=
    Or.inl ⟨(1, true), Clause.mem_singleton.mpr rfl, by rfl⟩
  have hnotSat : ¬ (MutationClause.mk [⟨σ, C.comp⟩] D).Sat I := by
    change ¬ D.Sat (CubicMutationRule.applyModel I ⟨σ, C.comp⟩)
    have hnotTrig : ¬ C.comp.Sat I := by
      intro htrig
      have h0 : Literal.eval I (0, false) = true :=
        htrig (0, false) (Clause.mem_comp.mpr (Clause.mem_singleton.mpr rfl))
      simp [I, Literal.eval] at h0
    rw [CubicMutationRule.applyModel_of_not_sat hnotTrig, Clause.sat_singleton_iff]
    simp [I, Literal.eval]
  exact ⟨C, D, σ, I, htrivC, htrivD, hnotSat⟩

end Papers.arxiv_2307_12098
