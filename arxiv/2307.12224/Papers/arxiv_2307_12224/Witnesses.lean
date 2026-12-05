module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew T. Walter, Ankit Kumar, Panagiotis
   Manolios, "Calculational Proofs in ACL2s", arXiv:2307.12224v1,
   https://arxiv.org/abs/2307.12224v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12224.Mediant
public import Papers.arxiv_2307_12224.ProofBuilder
public import Papers.arxiv_2307_12224.Sorting

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# End-to-End CPC Instantiations for EWD-1297-5 and `qsort = isort`

This module provides concrete, non-degenerate, joint non-vacuity witnesses connecting
Phase I (`CheckNonInductiveProof`, `CheckInductiveProof`) and Phase II (`ProofBuilderRun`,
`nonInductiveGenerate`) to the two main worked examples from Section 2 of
Walter, Kumar, and Manolios, *Calculational Proofs in ACL2s* (`arXiv:2307.12224`):

1. `ewd1297_5_end_to_end`: instantiates `Conjecture EWD-1297-5` (`lst:ewd-1297-gen`,
   `main.tex:673-701`) with all 5 context items `C1..C5` and all 3 calculational steps,
   proving all axioms of its `TheoryEnv` hold over `ℚ` via `Mediant.lean`.
2. `qsort_inductive_end_to_end`: instantiates `qsort = isort` (`lst:isortqsortconjecture`,
   `lst:isortqsortproof`, `main.tex:347-492`) with base case `[]` and the complete
   6-step, 7-derived-item induction step, proving all axioms of its `TheoryEnv` hold over
   `List ℕ` via `Sorting.lean`.

## Main results

* `Papers.«arxiv-2307.12224».ewdValuation_satisfies_full`: soundness of `ewdTheoryEnv.full`
  for all `a b c d : ℚ`.
* `Papers.«arxiv-2307.12224».ewd1297_5_end_to_end`: joint Phase I + Phase II + semantic
  witness for `Conjecture EWD-1297-5`.
* `Papers.«arxiv-2307.12224».sortValuation_satisfies_full`: soundness of `sortTheoryEnv.full`
  for all `x : List ℕ`.
* `Papers.«arxiv-2307.12224».qsort_inductive_end_to_end`: joint inductive Phase I +
  Phase II + semantic witness for `qsort = isort`.
-/

public section

namespace Papers.arxiv_2307_12224

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

section StepHelpers

variable {Atom Name FnName AxName Subst : Type*} [DecidableEq Atom]

/-- Helper: derive `propIff A ⊤` in any context `Γ` from a derivation of `A`. -/
private theorem derivableIn_propIff_top_of {T : Set (Proposition Atom)} {Γ : Ctx Atom}
    {A : Proposition Atom} (hA : DerivableIn (ND T) (Γ, A)) :
    DerivableIn (ND T) (Γ, propIff A ⊤) := by
  rw [propIff_eq]
  refine derivableIn_andI ?_ ?_
  · apply derivableIn_impI
    exact derivableIn_weaken_ctx
      (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
      (Finset.empty_subset _)
  · apply derivableIn_impI
    exact derivableIn_weaken_ctx hA (Finset.subset_insert _ _)

/-- Helper: prove `CheckProofStep` when guards are empty and `step` is directly an axiom of
`env.stepTheory`. -/
private theorem checkProofStep_of_stepAx
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {step : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (hax : step ∈ env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances) :
    CheckProofStep env lk gcfg ctx hints step := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    exact derivableIn_ax hax
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

/-- Helper: extract the `hyps` conjunction from the Algorithm 1 antecedent in context `{prem}`. -/
private theorem derivableIn_step_hyps
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom))
    (hints : List (Hint Name FnName AxName Subst)) (step : Proposition Atom) :
    DerivableIn (ND (env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances))
      (({Proposition.and (finiteAnd (stepGuards lk gcfg ctx hints step))
          (Proposition.and (finiteAnd (evalHints lk hints).rules)
            (Proposition.and (finiteAnd (evalHints lk hints).hyps)
              (finiteAnd (typePredicates gcfg ctx))))} : Ctx Atom),
        finiteAnd (evalHints lk hints).hyps) := by
  let prem : Proposition Atom :=
    Proposition.and (finiteAnd (stepGuards lk gcfg ctx hints step))
      (Proposition.and (finiteAnd (evalHints lk hints).rules)
        (Proposition.and (finiteAnd (evalHints lk hints).hyps)
          (finiteAnd (typePredicates gcfg ctx))))
  have hprem : DerivableIn
      (ND (env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances))
      (({prem} : Ctx Atom), prem) :=
    derivableIn_ass (Finset.mem_singleton_self prem)
  exact derivableIn_andE₁ (derivableIn_andE₂ (derivableIn_andE₂ hprem))

/-- Helper: prove `CheckProofStep` when guards are empty and `h → step` is in `stepTheory`
while `h ∈ (evalHints lk hints).hyps`. -/
private theorem checkProofStep_of_imp_hyp
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {h step : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (hax : Proposition.imp h step ∈
      env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances)
    (hhyp : h ∈ (evalHints lk hints).hyps) :
    CheckProofStep env lk gcfg ctx hints step := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    have hhyps := derivableIn_step_hyps env lk gcfg ctx hints step
    exact derivableIn_impE (derivableIn_ax hax) (derivableIn_mem_of_finiteAnd hhyps hhyp)
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

/-- Helper: prove `CheckProofStep` when guards are empty and `(h₁ ∧ h₂) → step` is in
`stepTheory` while `h₁, h₂ ∈ (evalHints lk hints).hyps`. -/
private theorem checkProofStep_of_imp_two_hyps
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {h₁ h₂ step : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (hax : Proposition.imp (Proposition.and h₁ h₂) step ∈
      env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances)
    (hh₁ : h₁ ∈ (evalHints lk hints).hyps) (hh₂ : h₂ ∈ (evalHints lk hints).hyps) :
    CheckProofStep env lk gcfg ctx hints step := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    have hhyps := derivableIn_step_hyps env lk gcfg ctx hints step
    exact derivableIn_impE (derivableIn_ax hax)
      (derivableIn_andI (derivableIn_mem_of_finiteAnd hhyps hh₁)
        (derivableIn_mem_of_finiteAnd hhyps hh₂))
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

/-- Helper: prove `CheckProofStep` for a derived item `propIff d ⊤` by Modus Ponens from
two hypotheses `(h → d)` and `h` in `(evalHints lk hints).hyps`. -/
private theorem checkProofStep_dtx_mp
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {h d : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (himp : Proposition.imp h d ∈ (evalHints lk hints).hyps)
    (hh : h ∈ (evalHints lk hints).hyps) :
    CheckProofStep env lk gcfg ctx hints (propIff d ⊤) := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    have hhyps := derivableIn_step_hyps env lk gcfg ctx hints (propIff d ⊤)
    exact derivableIn_propIff_top_of
      (derivableIn_impE (derivableIn_mem_of_finiteAnd hhyps himp)
        (derivableIn_mem_of_finiteAnd hhyps hh))
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

/-- Helper: prove `CheckProofStep` for a derived item `propIff d ⊤` directly from an axiom
`d ∈ env.stepTheory`. -/
private theorem checkProofStep_dtx_of_ax
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {d : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (hax : d ∈ env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances) :
    CheckProofStep env lk gcfg ctx hints (propIff d ⊤) := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    exact derivableIn_propIff_top_of (derivableIn_ax hax)
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

/-- Helper: prove `CheckProofStep` for a derived item `propIff d ⊤` from an axiom `h → d`
and a hypothesis `h ∈ (evalHints lk hints).hyps`. -/
private theorem checkProofStep_dtx_of_imp_hyp
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {h d : Proposition Atom}
    (hvalid : lk.ValidFor env ctx) (hg : ∀ f, gcfg.guards f = [])
    (hax : Proposition.imp h d ∈
      env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances)
    (hh : h ∈ (evalHints lk hints).hyps) :
    CheckProofStep env lk gcfg ctx hints (propIff d ⊤) := by
  refine ⟨hvalid, ?_, ?_⟩
  · apply derivableIn₁_imp_of_singleton
    have hhyps := derivableIn_step_hyps env lk gcfg ctx hints (propIff d ⊤)
    exact derivableIn_propIff_top_of
      (derivableIn_impE (derivableIn_ax hax) (derivableIn_mem_of_finiteAnd hhyps hh))
  · rw [stepGuards_eq_nil_of_empty hg]
    exact derivableIn₁_finiteAnd_mono (by simp)

end StepHelpers

section EwdWitness

/-- Atomic predicates for `Conjecture EWD-1297-5` (`main.tex:673-701`). -/
inductive EwdPred where
  /-- `(rationalp a)` -/
  | ratA
  /-- `(rationalp b)` -/
  | ratB
  /-- `(rationalp c)` -/
  | ratC
  /-- `(rationalp d)` -/
  | ratD
  /-- `(< 0 (* b d))` -/
  | posBD
  /-- `(< (/ a b) (/ (+ a c) (+ b d)))` -/
  | ltMediant
  /-- `(< (* a (+ b d)) (* (+ a c) b))` -/
  | ltCrossMediant
  /-- `(< (* a d) (* c b))` -/
  | ltCross
  /-- `(< (/ a b) (/ c d))` -/
  | ltOrig
deriving DecidableEq

/-- Concrete rational interpretation of `EwdPred` for any `a b c d : ℚ`. -/
def ewdValuation (a b c d : ℚ) : CalcAtom EwdPred Unit Unit → Bool
  | .pred .ratA => true
  | .pred .ratB => true
  | .pred .ratC => true
  | .pred .ratD => true
  | .pred .posBD => decide (0 < b * d)
  | .pred .ltMediant => decide (a / b < (a + c) / (b + d))
  | .pred .ltCrossMediant => decide (a * (b + d) < (a + c) * b)
  | .pred .ltCross => decide (a * d < c * b)
  | .pred .ltOrig => decide (a / b < c / d)
  | .rel _ _ _ => false

/-- Shorthand for an `EwdPred` atomic formula. -/
private abbrev ewdAt (p : EwdPred) : Proposition (CalcAtom EwdPred Unit Unit) :=
  Proposition.atom (.pred p)

/-- Step 1 axiom (`multiply-<-fractions ((c (+ a c)) (d (+ b d)))`):
`0 < b * d → (a / b < (a + c) / (b + d) ↔ a * (b + d) < (a + c) * b)`. -/
def ewdStep1Axiom : Proposition (CalcAtom EwdPred Unit Unit) :=
  Proposition.imp (ewdAt .posBD) (propIff (ewdAt .ltMediant) (ewdAt .ltCrossMediant))

/-- Step 2 axiom (`algebra`):
`a * (b + d) < (a + c) * b ↔ a * d < c * b`. -/
def ewdStep2Axiom : Proposition (CalcAtom EwdPred Unit Unit) :=
  propIff (ewdAt .ltCrossMediant) (ewdAt .ltCross)

/-- Step 3 axiom (`multiply-<-fractions`):
`0 < b * d → (a * d < c * b ↔ a / b < c / d)`. -/
def ewdStep3Axiom : Proposition (CalcAtom EwdPred Unit Unit) :=
  Proposition.imp (ewdAt .posBD) (propIff (ewdAt .ltCross) (ewdAt .ltOrig))

/-- Concrete `TheoryEnv` for `Conjecture EWD-1297-5` (`main.tex:673-701`). -/
def ewdTheoryEnv : TheoryEnv (CalcAtom EwdPred Unit Unit) where
  minRules := CPL _
  cpl_subset_min := Set.Subset.rfl
  arithRules := {ewdStep2Axiom}
  arith5Rules := ∅
  typePrescriptionRules := ∅
  executableRules := ∅
  contractNamedRules := ∅
  extraRules := {ewdStep1Axiom, ewdStep3Axiom}

/-- Every axiom in `ewdTheoryEnv.full` is semantically true for ALL `a b c d : ℚ`,
proved directly from `Mediant.lean` (`multiply_lt_fractions`, `pos_mul_imp_left_mul_pos`). -/
theorem ewdValuation_satisfies_full (a b c d : ℚ) :
    SatisfiesTheory (ewdValuation a b c d) ewdTheoryEnv.full := by
  refine satisfiesTheory_full_of (evalProp_cpl _) ?_ (satisfiesTheory_empty _)
    (satisfiesTheory_empty _) (satisfiesTheory_empty _) (satisfiesTheory_empty _) ?_
  · apply satisfiesTheory_singleton
    simp only [ewdStep2Axiom, evalProp_propIff, evalProp_atom, ewdValuation, beq_iff_eq,
      decide_eq_decide]
    constructor <;> intro h <;> linarith
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases hφ with rfl | hφ
    · simp only [ewdStep1Axiom, evalProp_imp, evalProp_propIff, evalProp_atom, ewdValuation]
      by_cases hbd : 0 < b * d
      · have hleft := pos_mul_imp_left_mul_pos hbd
        have hiff := multiply_lt_fractions a b (a + c) (b + d) hleft
        simp [hbd, hiff]
      · simp [hbd]
    · rw [Set.mem_singleton_iff.mp hφ]
      simp only [ewdStep3Axiom, evalProp_imp, evalProp_propIff, evalProp_atom, ewdValuation]
      by_cases hbd : 0 < b * d
      · have hiff := (multiply_lt_fractions a b c d hbd).symm
        simp [hbd, hiff]
      · simp [hbd]

/-- Concrete `SimpleProof` encoding `Conjecture EWD-1297-5` (`lst:ewd-1297-gen`,
`main.tex:673-701`) with all 5 context items `C1..C5` and all 3 calculational steps. -/
def ewd1297_5Proof : SimpleProof EwdPred Unit Unit Bool Unit Unit Bool where
  statement :=
    Proposition.imp
      (finiteAnd [ewdAt .ratA, ewdAt .ratB, ewdAt .ratC, ewdAt .ratD, ewdAt .posBD])
      (propIff (ewdAt .ltMediant) (ewdAt .ltOrig))
  exportation := none
  contractCompletion := none
  context :=
    [⟨1, ewdAt .ratA⟩, ⟨2, ewdAt .ratB⟩, ⟨3, ewdAt .ratC⟩, ⟨4, ewdAt .ratD⟩,
      ⟨5, ewdAt .posBD⟩]
  derivedContext := []
  goal := some (propIff (ewdAt .ltMediant) (ewdAt .ltOrig))
  steps :=
    [ .prop (ewdAt .ltMediant) .iff
        [.ctxRef 5, .lemmaRef .lemma true (some true), .algebra]
        (ewdAt .ltCrossMediant),
      .prop (ewdAt .ltCrossMediant) .iff [.algebra] (ewdAt .ltCross),
      .prop (ewdAt .ltCross) .iff
        [.ctxRef 5, .lemmaRef .lemma true none, .algebra]
        (ewdAt .ltOrig) ]

/-- Hint lookup table for `ewd1297_5Proof`. -/
def ewdHintLookup : HintLookup (CalcAtom EwdPred Unit Unit) Bool Unit Unit Bool where
  lookupCtx := fun i ↦ if i = 5 then [ewdAt .posBD] else []
  lookupDtx := fun _ ↦ []
  defRules := fun _ ↦ []
  axiomRules := fun _ ↦ []
  consRules := []
  arithRules := [ewdStep2Axiom]
  evalRules := []
  lemmaInst := fun _ _ s ↦
    match s with
    | some true => [ewdStep1Axiom]
    | _ => [ewdStep3Axiom]

/-- Guard configuration for `ewd1297_5Proof` recognizing type predicates `ratA..ratD`. -/
def ewdGuardSpec : GuardSpec (CalcAtom EwdPred Unit Unit) where
  guards := fun _ ↦ []
  typePredicatep := fun f ↦
    decide (f = ewdAt .ratA ∨ f = ewdAt .ratB ∨ f = ewdAt .ratC ∨ f = ewdAt .ratD)

/-- Helper proving transitivity of a 3-step `propIff` chain in `ND₁ T`. -/
private theorem propIff_chain3 {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    (a b c d : Proposition Atom) :
    DerivableIn (ND₁ T)
      (Proposition.imp (finiteAnd [propIff a b, propIff b c, propIff c d]) (propIff a d)) := by
  let Γ₀ : Ctx Atom := {finiteAnd [propIff a b, propIff b c, propIff c d]}
  apply derivableIn₁_imp_of_singleton
  have h1 : DerivableIn (ND T) (Γ₀, propIff a b) :=
    derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
  have h23 : DerivableIn (ND T) (Γ₀, finiteAnd [propIff b c, propIff c d]) :=
    derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
  have h2 : DerivableIn (ND T) (Γ₀, propIff b c) := derivableIn_andE₁ h23
  have h3 : DerivableIn (ND T) (Γ₀, propIff c d) := derivableIn_andE₁ (derivableIn_andE₂ h23)
  have hAC : DerivableIn (ND T) (Γ₀, propIff a c) :=
    derivableIn_impE
      (derivableIn_weaken_ctx
        (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_propIff_trans a b c))
        (Finset.empty_subset _))
      (derivableIn_andI h1 h2)
  exact derivableIn_impE
    (derivableIn_weaken_ctx
      (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_propIff_trans a c d))
      (Finset.empty_subset _))
    (derivableIn_andI hAC h3)

/-- Joint non-vacuity and end-to-end CPC witness for `Conjecture EWD-1297-5`
(`lst:ewd-1297-gen`, `main.tex:673-701`):
1. `ewd1297_5Proof` passes Phase I (`CheckNonInductiveProof`).
2. `nonInductiveGenerate ewd1297_5Proof` executes cleanly in the Phase II proof-builder.
3. All axioms in `ewdTheoryEnv.full` are satisfied by `ewdValuation a b c d` for every
   `a b c d : ℚ`. -/
theorem ewd1297_5_end_to_end :
    CheckNonInductiveProof ewdTheoryEnv ewdHintLookup ewdGuardSpec ewd1297_5Proof ∧
      ProofBuilderRun ewdTheoryEnv [(∅, ewd1297_5Proof.statement)]
        (nonInductiveGenerate ewd1297_5Proof) [] ∧
      (∀ a b c d : ℚ, SatisfiesTheory (ewdValuation a b c d) ewdTheoryEnv.full) := by
  have hctx : ctxFormulas ewd1297_5Proof =
      [ewdAt .ratA, ewdAt .ratB, ewdAt .ratC, ewdAt .ratD, ewdAt .posBD] := by
    rw [ctxFormulas_eq_map]; rfl
  have hlkValid : ewdHintLookup.ValidFor ewdTheoryEnv (ctxFormulas ewd1297_5Proof) := by
    refine ⟨?_, by simp [ewdHintLookup], by simp [ewdHintLookup], by simp [ewdHintLookup],
      by simp [ewdHintLookup], ?_, by simp [ewdHintLookup], ?_⟩
    · intro i p hp
      by_cases hi : i = 5
      · simp only [ewdHintLookup, hi, ↓reduceIte, List.mem_singleton] at hp
        subst hp; rw [hctx]; simp
      · simp [ewdHintLookup, hi] at hp
    · intro p hp
      simp only [ewdHintLookup, List.mem_singleton] at hp
      subst hp
      exact ewdTheoryEnv.arith_subset_full (Set.mem_singleton _)
    · intro _ _ s p hp
      cases s with
      | none =>
        simp only [ewdHintLookup, List.mem_singleton] at hp
        subst hp
        exact ewdTheoryEnv.extra_subset_full (Or.inr (Set.mem_singleton _))
      | some b =>
        cases b with
        | false =>
          simp only [ewdHintLookup, List.mem_singleton] at hp
          subst hp
          exact ewdTheoryEnv.extra_subset_full (Or.inr (Set.mem_singleton _))
        | true =>
          simp only [ewdHintLookup, List.mem_singleton] at hp
          subst hp
          exact ewdTheoryEnv.extra_subset_full (Or.inl rfl)
  have hchk : CheckNonInductiveProof ewdTheoryEnv ewdHintLookup ewdGuardSpec ewd1297_5Proof := by
    refine ⟨(fun _ h ↦ nomatch h),
      equiv_weaken_ax (Set.empty_subset _) (exportation_equiv_ipl _),
      (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
      isContractCompleted_of_guards_nil rfl, ?_, ?_,
      checkDerivedContext_nil_intro _ _ _ _, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
    · intro G hG
      injection hG with hG; subst hG
      rw [effectiveCompleted_none ewd1297_5Proof rfl,
        effectiveExportation_none ewd1297_5Proof rfl]
      have hsp : (splitImp ewd1297_5Proof.statement).2 =
          propIff (ewdAt .ltMediant) (ewdAt .ltOrig) := by
        change (splitImp (Proposition.imp
          (finiteAnd [ewdAt .ratA, ewdAt .ratB, ewdAt .ratC, ewdAt .ratD, ewdAt .posBD])
          (propIff (ewdAt .ltMediant) (ewdAt .ltOrig)))).2 = _
        have hne : ¬(finiteAnd [ewdAt .ratA, ewdAt .ratB, ewdAt .ratC, ewdAt .ratD,
            ewdAt .posBD] = .falsum ∧
            propIff (ewdAt .ltMediant) (ewdAt .ltOrig) = .falsum) := by
          intro h
          rw [finiteAnd_cons] at h
          cases h.1
        rw [splitImp_imp_of_ne_verum hne, propIff_eq, splitImp_and]
      rw [hsp]
    · rw [effectiveCompleted_none ewd1297_5Proof rfl,
        effectiveExportation_none ewd1297_5Proof rfl,
        effectiveGoal_some ewd1297_5Proof rfl, hctx]
      exact NaturalDeduction.Equiv.refl _
    · intro s hs
      have hdlk : applyDtxLookup ewdHintLookup ewd1297_5Proof.derivedContext = ewdHintLookup :=
        applyDtxLookup_nil _
      have hdctx : applyDtxCtx (ctxFormulas ewd1297_5Proof) ewd1297_5Proof.derivedContext =
          ctxFormulas ewd1297_5Proof := applyDtxCtx_nil _
      rw [hdlk, hdctx]
      simp only [ewd1297_5Proof, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rw [CalcStep.hints_prop, CalcStep.toFormula_prop, PropRel.apply_iff]
        refine checkProofStep_of_imp_hyp (h := ewdAt .posBD) hlkValid (fun _ ↦ rfl) ?_ ?_
        · exact ewdTheoryEnv.mem_stepTheory_of_instance (by simp [ewdHintLookup, ewdStep1Axiom])
        · simp [ewdHintLookup]
      · rw [CalcStep.hints_prop, CalcStep.toFormula_prop, PropRel.apply_iff]
        refine checkProofStep_of_stepAx hlkValid (fun _ ↦ rfl) ?_
        exact ewdTheoryEnv.mem_stepTheory_of_rule (by simp [ewdHintLookup, ewdStep2Axiom])
      · rw [CalcStep.hints_prop, CalcStep.toFormula_prop, PropRel.apply_iff]
        refine checkProofStep_of_imp_hyp (h := ewdAt .posBD) hlkValid (fun _ ↦ rfl) ?_ ?_
        · exact ewdTheoryEnv.mem_stepTheory_of_instance (by simp [ewdHintLookup, ewdStep3Axiom])
        · simp [ewdHintLookup]
    · rw [effectiveGoal_some ewd1297_5Proof rfl]
      simp only [ewd1297_5Proof, List.map_cons, List.map_nil, CalcStep.toFormula_prop,
        PropRel.apply_iff]
      exact propIff_chain3 (ewdAt .ltMediant) (ewdAt .ltCrossMediant)
        (ewdAt .ltCross) (ewdAt .ltOrig)
  have htriv : NaturalDeduction.Equiv ewdTheoryEnv.minRules
      (effectiveCompleted ewd1297_5Proof) (effectiveExportation ewd1297_5Proof) := by
    rw [effectiveCompleted_none ewd1297_5Proof rfl]
  exact ⟨hchk, nonInductiveGenerate_succeeds hchk htriv, ewdValuation_satisfies_full⟩

end EwdWitness

section QsortWitness

/-- Atomic predicates for the `qsort = isort` inductive proof (`main.tex:347-492`). -/
inductive SortPred where
  /-- `(tlp x)` (`C1`) -/
  | tlpX
  /-- `(not (eq x nil))` (`C2`) -/
  | neNilX
  /-- `(consp x)` (`C3`) -/
  | conspX
  /-- `(tlp (R x))` (`D1`) -/
  | tlpRx
  /-- `(tlp (L (F x) (R x)))` (`D2`) -/
  | tlpLess
  /-- `(tlp (N (F x) (R x)))` (`D3`) -/
  | tlpNotless
  /-- `(tlp (I (R x)))` (`D6`) -/
  | tlpIsortRx
  /-- `(orderedp (I (R x)))` (`D7`) -/
  | ordIsortRx
  /-- `(eq x nil)` (base case hypothesis) -/
  | eqNilX
deriving DecidableEq

/-- Term expressions appearing in the 6-step chain of Listing `lst:isortqsortproof`
(`main.tex:469-490`) plus base case `[]`. -/
inductive SortTerm where
  /-- `(Q x)` -/
  | qx
  /-- `(A (Q (L (F x) (R x))) (list (F x)) (Q (N (F x) (R x))))` -/
  | qExpand
  /-- `(A (I (L (F x) (R x))) (list (F x)) (I (N (F x) (R x))))` -/
  | ihApplied
  /-- `(A (L (F x) (I (R x))) (list (F x)) (N (F x) (I (R x))))` -/
  | isortCommuted
  /-- `(A (L (F x) (I (R x))) (cons (F x) (N (F x) (I (R x)))))` -/
  | consApp
  /-- `(S (F x) (I (R x)))` -/
  | insertStep
  /-- `(I x)` -/
  | ix
  /-- `(Q (L (F x) (R x)))` -/
  | qLess
  /-- `(I (L (F x) (R x)))` -/
  | iLess
  /-- `(Q (N (F x) (R x)))` -/
  | qNotless
  /-- `(I (N (F x) (R x)))` -/
  | iNotless
  /-- `()` (empty list) -/
  | nilTerm
deriving DecidableEq

/-- Function names cited in `Def` hints of Listing `lst:isortqsortproof`. -/
inductive SortFn where
  /-- `less` -/
  | less
  /-- `notless` -/
  | notless
  /-- `isort` -/
  | isort
  /-- `qsort` -/
  | qsort
deriving DecidableEq

/-- Lemma names cited in Listing `lst:isortqsortproof`. -/
inductive SortLemma where
  /-- `isort-ordered` -/
  | isortOrdered
  /-- `isort-less` -/
  | isortLess
  /-- `isort-notless` -/
  | isortNotless
  /-- `app-less-not-less` -/
  | appLessNotless
deriving DecidableEq

/-- Shorthand for an atomic `SortPred` formula. -/
private abbrev sPred (p : SortPred) : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.atom (.pred p)

/-- Shorthand for a term equality `t₁ == t₂` in `SortTerm`. -/
private abbrev sEq (t₁ t₂ : SortTerm) : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.atom (.rel () t₁ t₂)

/-- Concrete evaluation of `SortTerm` on any list `x : List ℕ`. -/
def evalSortTerm (x : List ℕ) : SortTerm → List ℕ
  | .qx => qsort x
  | .qExpand => match x with
      | [] => []
      | e :: es => qsort (less e es) ++ [e] ++ qsort (notless e es)
  | .ihApplied => match x with
      | [] => []
      | e :: es =>
          (less e es).insertionSort (· ≤ ·) ++ [e] ++ (notless e es).insertionSort (· ≤ ·)
  | .isortCommuted => match x with
      | [] => []
      | e :: es =>
          less e (es.insertionSort (· ≤ ·)) ++ [e] ++ notless e (es.insertionSort (· ≤ ·))
  | .consApp => match x with
      | [] => []
      | e :: es =>
          less e (es.insertionSort (· ≤ ·)) ++ e :: notless e (es.insertionSort (· ≤ ·))
  | .insertStep => match x with
      | [] => []
      | e :: es => (es.insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) e
  | .ix => x.insertionSort (· ≤ ·)
  | .qLess => match x with | [] => [] | e :: es => qsort (less e es)
  | .iLess => match x with | [] => [] | e :: es => (less e es).insertionSort (· ≤ ·)
  | .qNotless => match x with | [] => [] | e :: es => qsort (notless e es)
  | .iNotless => match x with | [] => [] | e :: es => (notless e es).insertionSort (· ≤ ·)
  | .nilTerm => []

/-- Concrete Boolean valuation of `CalcAtom SortPred Unit SortTerm` on any `x : List ℕ`. -/
def sortValuation (x : List ℕ) : CalcAtom SortPred Unit SortTerm → Bool
  | .pred .tlpX => true
  | .pred .neNilX => !x.isEmpty
  | .pred .conspX => !x.isEmpty
  | .pred .tlpRx => true
  | .pred .tlpLess => true
  | .pred .tlpNotless => true
  | .pred .tlpIsortRx => true
  | .pred .ordIsortRx => match x with
      | [] => true
      | _ :: es => decide (List.Pairwise (· ≤ ·) (es.insertionSort (· ≤ ·)))
  | .pred .eqNilX => x.isEmpty
  | .rel _ t₁ t₂ => decide (evalSortTerm x t₁ = evalSortTerm x t₂)

/-- Transitivity axiom for the 6-step equality chain in Listing `lst:isortqsortproof`. -/
def sortChainTransAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp
    (finiteAnd
      [sEq .qx .qExpand, sEq .qExpand .ihApplied, sEq .ihApplied .isortCommuted,
        sEq .isortCommuted .consApp, sEq .consApp .insertStep, sEq .insertStep .ix])
    (sEq .qx .ix)

/-- Base-case transitivity axiom `(Q x == () ∧ () == I x) → (Q x == I x)`. -/
def sortBaseTransAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp
    (finiteAnd [sEq .qx .nilTerm, sEq .nilTerm .ix])
    (sEq .qx .ix)

/-- `Def qsort` induction-step equation (`main.tex:469-473`). -/
def sortDefQsortStep : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (sPred .neNilX) (sEq .qx .qExpand)

/-- `Def qsort` base-case equation: `x = [] → qsort x = []`. -/
def sortDefQsortBase : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (sPred .eqNilX) (sEq .qx .nilTerm)

/-- `Def isort` base-case equation: `x = [] → [] = isort x`. -/
def sortDefIsortBase : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (sPred .eqNilX) (sEq .nilTerm .ix)

/-- `Def isort` step equation (`main.tex:489-490`). -/
def sortDefIsortStep : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (sPred .neNilX) (sEq .insertStep .ix)

/-- Congruence axiom justifying step 2 from `D4` and `D5` (`main.tex:474-477`). -/
def sortCongrIH : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (Proposition.and (sEq .qLess .iLess) (sEq .qNotless .iNotless))
    (sEq .qExpand .ihApplied)

/-- `Lemma isort-less` + `Lemma isort-notless` step 3 (`main.tex:478-482`). -/
def sortIsortCommuteAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  sEq .ihApplied .isortCommuted

/-- `cons axioms, Def append` step 4 (`main.tex:483-485`). -/
def sortConsAppAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  sEq .isortCommuted .consApp

/-- `Prop app-less-not-less` step 5 (`main.tex:486-488`). -/
def sortAppLessNotlessAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (Proposition.and (sPred .tlpIsortRx) (sPred .ordIsortRx))
    (sEq .consApp .insertStep)

/-- `Lemma isort-ordered` justifying `D7` (`main.tex:463-464`). -/
def sortIsortOrderedAxiom : Proposition (CalcAtom SortPred Unit SortTerm) :=
  Proposition.imp (sPred .tlpIsortRx) (sPred .ordIsortRx)

/-- Concrete `TheoryEnv` for the `qsort = isort` inductive proof. -/
def sortTheoryEnv : TheoryEnv (CalcAtom SortPred Unit SortTerm) where
  minRules := CPL _ ∪ {sortChainTransAxiom, sortBaseTransAxiom, sortCongrIH}
  cpl_subset_min := Set.subset_union_left
  arithRules := ∅
  arith5Rules := ∅
  typePrescriptionRules := {sPred .tlpRx, sPred .tlpLess, sPred .tlpNotless, sPred .tlpIsortRx}
  executableRules := ∅
  contractNamedRules := ∅
  extraRules :=
    {sortDefQsortStep, sortDefQsortBase, sortDefIsortBase, sortDefIsortStep,
      sortIsortCommuteAxiom, sortConsAppAxiom, sortAppLessNotlessAxiom, sortIsortOrderedAxiom}

/-- Every axiom in `sortTheoryEnv.full` is semantically true for ALL `x : List ℕ`,
proved directly from `Sorting.lean` (`qsort_nil`, `qsort_cons`, `isort_ordered`,
`isort_less`, `isort_notless`, `app_less_notless`). -/
theorem sortValuation_satisfies_full (x : List ℕ) :
    SatisfiesTheory (sortValuation x) sortTheoryEnv.full := by
  refine satisfiesTheory_full_of ?_ (satisfiesTheory_empty _) (satisfiesTheory_empty _)
    ?_ (satisfiesTheory_empty _) (satisfiesTheory_empty _) ?_
  · refine satisfiesTheory_union (evalProp_cpl _) ?_
    rw [satisfiesTheory_iff]
    intro φ hφ
    rcases hφ with rfl | rfl | hφ
    · simp only [sortChainTransAxiom, evalProp_imp, sEq, evalProp_atom,
        sortValuation, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hall : evalProp (sortValuation x)
          (finiteAnd [sEq .qx .qExpand, sEq .qExpand .ihApplied, sEq .ihApplied .isortCommuted,
            sEq .isortCommuted .consApp, sEq .consApp .insertStep, sEq .insertStep .ix]) = true
      · right
        rw [evalProp_finiteAnd_eq_true] at hall
        have h1 : evalSortTerm x .qx = evalSortTerm x .qExpand := by
          have h := hall (sEq .qx .qExpand) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h2 : evalSortTerm x .qExpand = evalSortTerm x .ihApplied := by
          have h := hall (sEq .qExpand .ihApplied) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h3 : evalSortTerm x .ihApplied = evalSortTerm x .isortCommuted := by
          have h := hall (sEq .ihApplied .isortCommuted) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h4 : evalSortTerm x .isortCommuted = evalSortTerm x .consApp := by
          have h := hall (sEq .isortCommuted .consApp) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h5 : evalSortTerm x .consApp = evalSortTerm x .insertStep := by
          have h := hall (sEq .consApp .insertStep) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h6 : evalSortTerm x .insertStep = evalSortTerm x .ix := by
          have h := hall (sEq .insertStep .ix) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        exact decide_eq_true (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
      · left
        exact Bool.eq_false_iff.mpr hall
    · simp only [sortBaseTransAxiom, evalProp_imp, sEq, evalProp_atom, sortValuation,
        Bool.or_eq_true, Bool.not_eq_true']
      by_cases hall : evalProp (sortValuation x)
          (finiteAnd [sEq .qx .nilTerm, sEq .nilTerm .ix]) = true
      · right
        rw [evalProp_finiteAnd_eq_true] at hall
        have h1 : evalSortTerm x .qx = evalSortTerm x .nilTerm := by
          have h := hall (sEq .qx .nilTerm) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        have h2 : evalSortTerm x .nilTerm = evalSortTerm x .ix := by
          have h := hall (sEq .nilTerm .ix) (by simp)
          simpa only [sEq, evalProp_atom, sortValuation, decide_eq_true_eq] using h
        exact decide_eq_true (h1.trans h2)
      · left
        exact Bool.eq_false_iff.mpr hall
    · rw [Set.mem_singleton_iff.mp hφ]
      cases x with
      | nil => simp [sortCongrIH, evalSortTerm, sortValuation]
      | cons e es =>
        simp only [sortCongrIH, evalProp_imp, evalProp_and, sEq, evalProp_atom, sortValuation,
          evalSortTerm]
        by_cases h1 : qsort (less e es) = (less e es).insertionSort (· ≤ ·)
        · by_cases h2 : qsort (notless e es) = (notless e es).insertionSort (· ≤ ·)
          · simp [h1, h2]
          · simp [h2]
        · simp [h1]
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases hφ with rfl | rfl | rfl | hφ
    · simp [sortValuation]
    · simp [sortValuation]
    · simp [sortValuation]
    · rw [Set.mem_singleton_iff.mp hφ]; simp [sortValuation]
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hφ
    · cases x with
      | nil => simp [sortDefQsortStep, sPred, sortValuation]
      | cons e es => simp [sortDefQsortStep, sEq, sortValuation, evalSortTerm, qsort_cons]
    · cases x with
      | nil => simp [sortDefQsortBase, sEq, sortValuation, evalSortTerm, qsort_nil]
      | cons e es => simp [sortDefQsortBase, sPred, sortValuation]
    · cases x with
      | nil => simp [sortDefIsortBase, sEq, sortValuation, evalSortTerm]
      | cons e es => simp [sortDefIsortBase, sPred, sortValuation]
    · cases x with
      | nil => simp [sortDefIsortStep, sPred, sortValuation]
      | cons e es =>
        simp [sortDefIsortStep, sEq, sortValuation, evalSortTerm, List.insertionSort_cons]
    · cases x with
      | nil => simp [sortIsortCommuteAxiom, sEq, sortValuation, evalSortTerm]
      | cons e es =>
        simp [sortIsortCommuteAxiom, sEq, sortValuation, evalSortTerm, isort_less, isort_notless]
    · cases x with
      | nil => simp [sortConsAppAxiom, sEq, sortValuation, evalSortTerm]
      | cons e es =>
        simp [sortConsAppAxiom, sEq, sortValuation, evalSortTerm, List.append_assoc]
    · cases x with
      | nil => simp [sortAppLessNotlessAxiom, sEq, sortValuation, evalSortTerm]
      | cons e es =>
        simp [sortAppLessNotlessAxiom, sEq, sortValuation, evalSortTerm,
          app_less_notless e (es.insertionSort (· ≤ ·)) (isort_ordered es)]
    · rw [Set.mem_singleton_iff.mp hφ]
      cases x with
      | nil => simp [sortIsortOrderedAxiom, sPred, sortValuation]
      | cons e es =>
        simp [sortIsortOrderedAxiom, sPred, sortValuation, isort_ordered]

/-- Context items `C1..C5` of the `qsort=isort` induction step (`lst:isortqsortproof`,
`main.tex:442-451`). -/
def qsortStepContext : List (CtxItem (CalcAtom SortPred Unit SortTerm)) :=
  [ ⟨1, sPred .tlpX⟩,
    ⟨2, sPred .neNilX⟩,
    ⟨3, sPred .conspX⟩,
    ⟨4, Proposition.imp (sPred .tlpLess) (sEq .qLess .iLess)⟩,
    ⟨5, Proposition.imp (sPred .tlpNotless) (sEq .qNotless .iNotless)⟩ ]

/-- Derived context items `D1..D7` of the `qsort=isort` induction step (`lst:isortqsortproof`,
`main.tex:454-464`). -/
def qsortStepDerived :
    List (DtxItem (CalcAtom SortPred Unit SortTerm) SortLemma SortFn Unit Unit) :=
  [ ⟨1, sPred .tlpRx, [.ctxRef 2]⟩,
    ⟨2, sPred .tlpLess, [.defFn .less]⟩,
    ⟨3, sPred .tlpNotless, [.defFn .notless]⟩,
    ⟨4, sEq .qLess .iLess, [.mp, .ctxRef 4, .dtxRef 2]⟩,
    ⟨5, sEq .qNotless .iNotless, [.mp, .ctxRef 5, .dtxRef 3]⟩,
    ⟨6, sPred .tlpIsortRx, [.dtxRef 1, .defFn .isort]⟩,
    ⟨7, sPred .ordIsortRx, [.lemmaRef .lemma .isortOrdered none, .dtxRef 6]⟩ ]

/-- Full 6-step calculational induction step proof from Listing `lst:isortqsortproof`
(`main.tex:425-492`). -/
def qsortStepProof : SimpleProof SortPred Unit SortTerm SortLemma SortFn Unit Unit where
  statement :=
    Proposition.imp (finiteAnd (qsortStepContext.map CtxItem.formula)) (sEq .qx .ix)
  exportation := none
  contractCompletion := none
  context := qsortStepContext
  derivedContext := qsortStepDerived
  goal := some (sEq .qx .ix)
  steps :=
    [ .term .qx () [.ctxRef 2, .defFn .qsort] .qExpand,
      .term .qExpand () [.dtxRef 4, .dtxRef 5] .ihApplied,
      .term .ihApplied ()
        [.lemmaRef .lemma .isortLess none, .lemmaRef .lemma .isortNotless none] .isortCommuted,
      .term .isortCommuted () [.consAxioms] .consApp,
      .term .consApp ()
        [.lemmaRef .property .appLessNotless none, .dtxRef 6, .dtxRef 7] .insertStep,
      .term .insertStep () [.ctxRef 2, .defFn .isort] .ix ]

/-- Base case proof (`x = []`) of `qsort=isort`. -/
def qsortBaseProof : SimpleProof SortPred Unit SortTerm SortLemma SortFn Unit Unit where
  statement := Proposition.imp (finiteAnd [sPred .tlpX, sPred .eqNilX]) (sEq .qx .ix)
  exportation := none
  contractCompletion := none
  context := [⟨1, sPred .tlpX⟩, ⟨2, sPred .eqNilX⟩]
  derivedContext := []
  goal := some (sEq .qx .ix)
  steps :=
    [ .term .qx () [.ctxRef 2, .defFn .qsort] .nilTerm,
      .term .nilTerm () [.ctxRef 2, .defFn .isort] .ix ]

/-- Complete `InductiveProof` object for `qsort=isort` combining the base case and the
Listing `lst:isortqsortproof` induction step. -/
def qsortInductiveProof : InductiveProof SortPred Unit SortTerm SortLemma SortFn Unit Unit where
  statement := Proposition.imp (sPred .tlpX) (sEq .qx .ix)
  exportation := none
  contractCompletion := none
  proofBy := .qx
  contractCases := []
  baseCases := [(1, qsortBaseProof)]
  inductionCases := [(1, qsortStepProof)]

/-- Base hint lookup for `qsortStepProof`. -/
def qsortStepHintLookup :
    HintLookup (CalcAtom SortPred Unit SortTerm) SortLemma SortFn Unit Unit where
  lookupCtx := fun i ↦
    match i with
    | 2 => [sPred .neNilX]
    | 4 => [Proposition.imp (sPred .tlpLess) (sEq .qLess .iLess)]
    | 5 => [Proposition.imp (sPred .tlpNotless) (sEq .qNotless .iNotless)]
    | _ => []
  lookupDtx := fun _ ↦ []
  defRules := fun f ↦
    match f with
    | .less => [sPred .tlpLess]
    | .notless => [sPred .tlpNotless]
    | .isort => [sPred .tlpIsortRx, sortDefIsortStep]
    | .qsort => [sortDefQsortStep]
  axiomRules := fun _ ↦ []
  consRules := [sortConsAppAxiom]
  arithRules := []
  evalRules := []
  lemmaInst := fun _ nm _ ↦
    match nm with
    | .isortOrdered => [sortIsortOrderedAxiom]
    | .isortLess => [sortIsortCommuteAxiom]
    | .isortNotless => [sortIsortCommuteAxiom]
    | .appLessNotless => [sortAppLessNotlessAxiom]

/-- Hint lookup for `qsortBaseProof`. -/
def qsortBaseHintLookup :
    HintLookup (CalcAtom SortPred Unit SortTerm) SortLemma SortFn Unit Unit where
  lookupCtx := fun i ↦ if i = 2 then [sPred .eqNilX] else []
  lookupDtx := fun _ ↦ []
  defRules := fun f ↦
    match f with
    | .qsort => [sortDefQsortBase]
    | .isort => [sortDefIsortBase]
    | _ => []
  axiomRules := fun _ ↦ []
  consRules := []
  arithRules := []
  evalRules := []
  lemmaInst := fun _ _ _ ↦ []

/-- Empty guard specification for the `qsort=isort` concrete witness. -/
def sortGuardSpec : GuardSpec (CalcAtom SortPred Unit SortTerm) where
  guards := fun _ ↦ []
  typePredicatep := fun _ ↦ false

/-- Helper: `qsortBaseProof` passes `CheckNonInductiveProof`. -/
private theorem qsortBaseProof_checked :
    CheckNonInductiveProof sortTheoryEnv qsortBaseHintLookup sortGuardSpec qsortBaseProof := by
  have hctx : ctxFormulas qsortBaseProof = [sPred .tlpX, sPred .eqNilX] := by
    rw [ctxFormulas_eq_map]; rfl
  have hlkValid : qsortBaseHintLookup.ValidFor sortTheoryEnv (ctxFormulas qsortBaseProof) := by
    refine ⟨?_, by simp [qsortBaseHintLookup], ?_, by simp [qsortBaseHintLookup],
      by simp [qsortBaseHintLookup], by simp [qsortBaseHintLookup], by simp [qsortBaseHintLookup],
      by simp [qsortBaseHintLookup]⟩
    · intro i p hp
      by_cases hi : i = 2
      · simp only [qsortBaseHintLookup, hi, ↓reduceIte, List.mem_singleton] at hp
        subst hp; rw [hctx]; simp
      · simp [qsortBaseHintLookup, hi] at hp
    · intro f p hp
      cases f with
      | qsort =>
        simp only [qsortBaseHintLookup, List.mem_singleton] at hp
        subst hp; exact sortTheoryEnv.extra_subset_full (Or.inr (Or.inl rfl))
      | isort =>
        simp only [qsortBaseHintLookup, List.mem_singleton] at hp
        subst hp; exact sortTheoryEnv.extra_subset_full (Or.inr (Or.inr (Or.inl rfl)))
      | less | notless => simp [qsortBaseHintLookup] at hp
  refine ⟨(fun _ h ↦ nomatch h),
    equiv_weaken_ax (Set.empty_subset _) (exportation_equiv_ipl _),
    (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
    isContractCompleted_of_guards_nil rfl, ?_, ?_,
    checkDerivedContext_nil_intro _ _ _ _, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
  · intro G hG
    injection hG with hG; subst hG
    rw [effectiveCompleted_none qsortBaseProof rfl,
      effectiveExportation_none qsortBaseProof rfl]
    have hsp : (splitImp qsortBaseProof.statement).2 = sEq .qx .ix := by
      change (splitImp (Proposition.imp (finiteAnd [sPred .tlpX, sPred .eqNilX])
        (sEq .qx .ix))).2 = _
      have hne : ¬(finiteAnd [sPred .tlpX, sPred .eqNilX] = .falsum ∧ sEq .qx .ix = .falsum) := by
        intro h; rw [finiteAnd_cons] at h; cases h.1
      rw [splitImp_imp_of_ne_verum hne, sEq, splitImp_atom]
    rw [hsp]
  · rw [effectiveCompleted_none qsortBaseProof rfl,
      effectiveExportation_none qsortBaseProof rfl,
      effectiveGoal_some qsortBaseProof rfl, hctx]
    exact NaturalDeduction.Equiv.refl _
  · intro s hs
    have hdlk : applyDtxLookup qsortBaseHintLookup qsortBaseProof.derivedContext =
        qsortBaseHintLookup := applyDtxLookup_nil _
    have hdctx : applyDtxCtx (ctxFormulas qsortBaseProof) qsortBaseProof.derivedContext =
        ctxFormulas qsortBaseProof := applyDtxCtx_nil _
    rw [hdlk, hdctx]
    simp only [qsortBaseProof, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      refine checkProofStep_of_imp_hyp (h := sPred .eqNilX) hlkValid (fun _ ↦ rfl) ?_ ?_
      · exact sortTheoryEnv.mem_stepTheory_of_rule
          (by simp [qsortBaseHintLookup, sortDefQsortBase])
      · simp [qsortBaseHintLookup]
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      refine checkProofStep_of_imp_hyp (h := sPred .eqNilX) hlkValid (fun _ ↦ rfl) ?_ ?_
      · exact sortTheoryEnv.mem_stepTheory_of_rule
          (by simp [qsortBaseHintLookup, sortDefIsortBase])
      · simp [qsortBaseHintLookup]
  · rw [effectiveGoal_some qsortBaseProof rfl]
    simp only [qsortBaseProof, List.map_cons, List.map_nil, CalcStep.toFormula_term]
    exact derivableIn_ax (Or.inr (Or.inr (Or.inl rfl)))

/-- Helper: `qsortStepProof` (the full 6-step, 7-derived-item proof of Listing
`lst:isortqsortproof`) passes `CheckNonInductiveProof`. -/
private theorem qsortStepProof_checked :
    CheckNonInductiveProof sortTheoryEnv qsortStepHintLookup sortGuardSpec qsortStepProof := by
  have hctx : ctxFormulas qsortStepProof = qsortStepContext.map CtxItem.formula :=
    ctxFormulas_eq_map qsortStepProof
  have hlk0 : qsortStepHintLookup.ValidFor sortTheoryEnv (ctxFormulas qsortStepProof) := by
    refine ⟨?_, by simp [qsortStepHintLookup], ?_, by simp [qsortStepHintLookup], ?_,
      by simp [qsortStepHintLookup], by simp [qsortStepHintLookup], ?_⟩
    · intro i p hp
      match i with
      | 2 =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        rw [hctx]; simp [qsortStepContext]
      | 4 =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        rw [hctx]; simp [qsortStepContext]
      | 5 =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        rw [hctx]; simp [qsortStepContext]
      | 0 | 1 | 3 | _ + 6 => simp [qsortStepHintLookup] at hp
    · intro f p hp
      cases f with
      | less =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.typePrescription_subset_full (Or.inr (Or.inl rfl))
      | notless =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.typePrescription_subset_full (Or.inr (Or.inr (Or.inl rfl)))
      | isort =>
        simp only [qsortStepHintLookup, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact sortTheoryEnv.typePrescription_subset_full
            (Or.inr (Or.inr (Or.inr (Set.mem_singleton _))))
        · exact sortTheoryEnv.extra_subset_full (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | qsort =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.extra_subset_full (Or.inl rfl)
    · intro p hp
      simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
      exact sortTheoryEnv.extra_subset_full
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · intro _ nm _ p hp
      cases nm with
      | isortOrdered =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.extra_subset_full
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton _))))))))
      | isortLess | isortNotless =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.extra_subset_full
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | appLessNotless =>
        simp only [qsortStepHintLookup, List.mem_singleton] at hp; subst hp
        exact sortTheoryEnv.extra_subset_full
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hlk1 := hlk0.addDtx 1 (sPred .tlpRx)
  have hlk2 := hlk1.addDtx 2 (sPred .tlpLess)
  have hlk3 := hlk2.addDtx 3 (sPred .tlpNotless)
  have hlk4 := hlk3.addDtx 4 (sEq .qLess .iLess)
  have hlk5 := hlk4.addDtx 5 (sEq .qNotless .iNotless)
  have hlk6 := hlk5.addDtx 6 (sPred .tlpIsortRx)
  have hlk7 := hlk6.addDtx 7 (sPred .ordIsortRx)
  have hdlk7 : applyDtxLookup qsortStepHintLookup qsortStepProof.derivedContext =
      (((((((qsortStepHintLookup.addDtx 1 (sPred .tlpRx)).addDtx 2 (sPred .tlpLess)).addDtx 3
        (sPred .tlpNotless)).addDtx 4 (sEq .qLess .iLess)).addDtx 5
        (sEq .qNotless .iNotless)).addDtx 6 (sPred .tlpIsortRx)).addDtx 7 (sPred .ordIsortRx)) := by
    simp only [qsortStepProof, qsortStepDerived, applyDtxLookup_cons, applyDtxLookup_nil]
  have hdctx7 : applyDtxCtx (ctxFormulas qsortStepProof) qsortStepProof.derivedContext =
      sPred .ordIsortRx :: sPred .tlpIsortRx :: sEq .qNotless .iNotless ::
      sEq .qLess .iLess :: sPred .tlpNotless :: sPred .tlpLess :: sPred .tlpRx ::
      ctxFormulas qsortStepProof := by
    simp only [qsortStepProof, qsortStepDerived, applyDtxCtx_cons, applyDtxCtx_nil]
  refine ⟨(fun _ h ↦ nomatch h),
    equiv_weaken_ax (Set.empty_subset _) (exportation_equiv_ipl _),
    (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
    isContractCompleted_of_guards_nil rfl, ?_, ?_, ?_, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
  · intro G hG
    injection hG with hG; subst hG
    rw [effectiveCompleted_none qsortStepProof rfl,
      effectiveExportation_none qsortStepProof rfl]
    have hsp : (splitImp qsortStepProof.statement).2 = sEq .qx .ix := by
      change (splitImp (Proposition.imp (finiteAnd (qsortStepContext.map CtxItem.formula))
        (sEq .qx .ix))).2 = _
      have hne : ¬(finiteAnd (qsortStepContext.map CtxItem.formula) = .falsum ∧
          sEq .qx .ix = .falsum) := by
        intro h
        simp only [qsortStepContext, List.map_cons, finiteAnd_cons] at h
        cases h.1
      rw [splitImp_imp_of_ne_verum hne, sEq, splitImp_atom]
    rw [hsp]
  · rw [effectiveCompleted_none qsortStepProof rfl,
      effectiveExportation_none qsortStepProof rfl,
      effectiveGoal_some qsortStepProof rfl, hctx]
    exact NaturalDeduction.Equiv.refl _
  · change CheckDerivedContext sortTheoryEnv qsortStepHintLookup sortGuardSpec
      (ctxFormulas qsortStepProof) qsortStepDerived
    simp only [qsortStepDerived, checkDerivedContext_cons_iff, checkDerivedContext_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact checkProofStep_dtx_of_ax hlk0 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_typePrescription (Or.inl rfl))
    · exact checkProofStep_dtx_of_ax hlk1 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_typePrescription (Or.inr (Or.inl rfl)))
    · exact checkProofStep_dtx_of_ax hlk2 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_typePrescription (Or.inr (Or.inr (Or.inl rfl))))
    · exact checkProofStep_dtx_mp (h := sPred .tlpLess) hlk3 (fun _ ↦ rfl)
        (by simp [qsortStepHintLookup]) (by simp [qsortStepHintLookup])
    · exact checkProofStep_dtx_mp (h := sPred .tlpNotless) hlk4 (fun _ ↦ rfl)
        (by simp [qsortStepHintLookup]) (by simp [qsortStepHintLookup])
    · exact checkProofStep_dtx_of_ax hlk5 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_typePrescription
          (Or.inr (Or.inr (Or.inr (Set.mem_singleton _)))))
    · exact checkProofStep_dtx_of_imp_hyp (h := sPred .tlpIsortRx) hlk6 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_instance
          (by simp [qsortStepHintLookup, sortIsortOrderedAxiom]))
        (by simp [qsortStepHintLookup])
  · intro s hs
    rw [hdlk7, hdctx7]
    simp only [qsortStepProof, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_imp_hyp (h := sPred .neNilX) hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_rule
          (by simp [qsortStepHintLookup, sortDefQsortStep]))
        (by simp [qsortStepHintLookup])
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_imp_two_hyps (h₁ := sEq .qLess .iLess)
        (h₂ := sEq .qNotless .iNotless) hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_min
          (Or.inr (Or.inr (Or.inr (Set.mem_singleton _)))))
        (by simp [qsortStepHintLookup]) (by simp [qsortStepHintLookup])
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_stepAx hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_instance
          (by simp [qsortStepHintLookup, sortIsortCommuteAxiom]))
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_stepAx hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_rule
          (by simp [qsortStepHintLookup, sortConsAppAxiom]))
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_imp_two_hyps (h₁ := sPred .tlpIsortRx) (h₂ := sPred .ordIsortRx)
        hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_instance
          (by simp [qsortStepHintLookup, sortAppLessNotlessAxiom]))
        (by simp [qsortStepHintLookup]) (by simp [qsortStepHintLookup])
    · rw [CalcStep.hints_term, CalcStep.toFormula_term]
      exact checkProofStep_of_imp_hyp (h := sPred .neNilX) hlk7 (fun _ ↦ rfl)
        (sortTheoryEnv.mem_stepTheory_of_rule
          (by simp [qsortStepHintLookup, sortDefIsortStep]))
        (by simp [qsortStepHintLookup])
  · rw [effectiveGoal_some qsortStepProof rfl]
    simp only [qsortStepProof, List.map_cons, List.map_nil, CalcStep.toFormula_term]
    exact derivableIn_ax (Or.inr (Or.inl rfl))

/-- Joint non-vacuity and end-to-end inductive CPC witness for `qsort = isort`
(`lst:isortqsortconjecture`, `lst:isortqsortproof`, `main.tex:347-492`):
1. The complete inductive proof (base case + 6-step, 7-derived-item induction step) passes
   `CheckInductiveProof` with bijection `Fin 2 ≃ Fin 2`.
2. `nonInductiveGenerate qsortStepProof` executes cleanly in the Phase II proof-builder.
3. All axioms in `sortTheoryEnv.full` are satisfied by `sortValuation x` for every
   `x : List ℕ`. -/
theorem qsort_inductive_end_to_end :
    CheckInductiveProof sortTheoryEnv sortGuardSpec
        [qsortBaseProof.statement, qsortStepProof.statement]
        qsortInductiveProof
        (fun j ↦ if j.1 = 0 then qsortBaseHintLookup else qsortStepHintLookup) ∧
      ProofBuilderRun sortTheoryEnv [(∅, qsortStepProof.statement)]
        (nonInductiveGenerate qsortStepProof) [] ∧
      (∀ x : List ℕ, SatisfiesTheory (sortValuation x) sortTheoryEnv.full) := by
  have hallSub : qsortInductiveProof.allSubProofs = [qsortBaseProof, qsortStepProof] := by
    rw [InductiveProof.allSubProofs_eq]; rfl
  have hind : CheckInductiveProof sortTheoryEnv sortGuardSpec
      [qsortBaseProof.statement, qsortStepProof.statement]
      qsortInductiveProof
      (fun j ↦ if j.1 = 0 then qsortBaseHintLookup else qsortStepHintLookup) := by
    refine ⟨⟨finCongr (by rw [hallSub]; rfl), ?_⟩, ?_, ?_⟩
    · intro i
      fin_cases i
      · change NaturalDeduction.Equiv sortTheoryEnv.minRules qsortBaseProof.statement
          (qsortInductiveProof.allSubProofs.get ⟨0, by rw [hallSub]; decide⟩).statement
        have h0 : qsortInductiveProof.allSubProofs.get ⟨0, by rw [hallSub]; decide⟩ =
            qsortBaseProof := by
          simp [hallSub]
        rw [h0]
      · change NaturalDeduction.Equiv sortTheoryEnv.minRules qsortStepProof.statement
          (qsortInductiveProof.allSubProofs.get ⟨1, by rw [hallSub]; decide⟩).statement
        have h1 : qsortInductiveProof.allSubProofs.get ⟨1, by rw [hallSub]; decide⟩ =
            qsortStepProof := by
          simp [hallSub]
        rw [h1]
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by rw [hallSub] at hk; exact hk
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · have h0 : qsortInductiveProof.allSubProofs.get ⟨0, hk⟩ = qsortBaseProof := by
          simp [hallSub]
        rw [h0, effectiveCompleted_none qsortBaseProof rfl]
      · have h1 : qsortInductiveProof.allSubProofs.get ⟨1, hk⟩ = qsortStepProof := by
          simp [hallSub]
        rw [h1, effectiveCompleted_none qsortStepProof rfl]
    · intro j
      rcases j with ⟨k, hk⟩
      have hk2 : k < 2 := by rw [hallSub] at hk; exact hk
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · have h0 : qsortInductiveProof.allSubProofs.get ⟨0, hk⟩ = qsortBaseProof := by
          simp [hallSub]
        change CheckNonInductiveProof sortTheoryEnv qsortBaseHintLookup sortGuardSpec
          (qsortInductiveProof.allSubProofs.get ⟨0, hk⟩)
        rw [h0]
        exact qsortBaseProof_checked
      · have h1 : qsortInductiveProof.allSubProofs.get ⟨1, hk⟩ = qsortStepProof := by
          simp [hallSub]
        change CheckNonInductiveProof sortTheoryEnv qsortStepHintLookup sortGuardSpec
          (qsortInductiveProof.allSubProofs.get ⟨1, hk⟩)
        rw [h1]
        exact qsortStepProof_checked
  have htriv : NaturalDeduction.Equiv sortTheoryEnv.minRules
      (effectiveCompleted qsortStepProof) (effectiveExportation qsortStepProof) := by
    rw [effectiveCompleted_none qsortStepProof rfl]
  exact ⟨hind, nonInductiveGenerate_succeeds qsortStepProof_checked htriv,
    sortValuation_satisfies_full⟩

end QsortWitness

end Papers.arxiv_2307_12224
