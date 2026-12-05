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

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2307_12224.Semantics

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas

/-!
# Phase I Checker: Algorithms 1 and 2, Inductive Bijection, and Formalization Notes

This module formalizes Phase I of the Calculational Proof Checker (CPC) from Section 4 of
Walter, Kumar, and Manolios, *Calculational Proofs in ACL2s* (`arXiv:2307.12224`,
`main.tex:963-1206`):

* Guard obligations (`guards`), type recognizers (`type-predicatep`), and contract completion
  (`contract-completed`, `main.tex:963-1022`).
* Algorithm 1 (`CheckProofStep`, `alg:proof-step`, `main.tex:1090-1107`) and its soundness.
* Algorithm 2 (`CheckNonInductiveProof`, `alg:semantics-simple-phase1`, `main.tex:1128-1187`),
  with the two sharp repairs documented in `README.md` (`## Formalization Notes`), and its
  soundness both for the contract-completed statement `C` and (in the absence of non-trivial
  contract completion) for the original statement `S` (`main.tex:909-912`).
* Inductive proof checking via a bijection modulo `min`-equivalence between ACL2's generated
  induction-machine obligations and user-supplied sub-proof obligations (`main.tex:1199-1205`).
* Compiling counterexample theorems for:
  1. Unsoundness of non-trivial contract completions for the original statement `S`
     (`main.tex:992, 1011-1015`).
  2. Literal Algorithm 2 line `main.tex:1155` (`Hyp_C ⊆ Hyp_E` vs. `Hyp_E ⊆ Hyp_C`).
  3. Literal Algorithm 2 line `main.tex:1184` (`⋀ lhs ⇒ G` vs. `⋀ (lhs r rhs) ⇒ G`).

## Main definitions

* `Papers.«arxiv-2307.12224».GuardSpec`, `isContractCompleted`, `typePredicates`, `stepGuards`.
* `Papers.«arxiv-2307.12224».CheckProofStep`: Algorithm 1 (`alg:proof-step`).
* `Papers.«arxiv-2307.12224».CheckDerivedContext`: derived-context loop (`main.tex:1170-1174`).
* `Papers.«arxiv-2307.12224».CheckNonInductiveProof`: Algorithm 2 (`alg:semantics-simple-phase1`).
* `Papers.«arxiv-2307.12224».CheckInductiveProof`: inductive bijection check (`main.tex:1199-1205`).

## Main results

* `Papers.«arxiv-2307.12224».checkProofStep_sound`: soundness of Algorithm 1.
* `Papers.«arxiv-2307.12224».checkNonInductiveProof_sound_completed`: soundness of Algorithm 2
  for the contract-completed statement `C`.
* `Papers.«arxiv-2307.12224».checkNonInductiveProof_sound`: soundness of Algorithm 2 for the
  original statement `S` in the absence of non-trivial contract completion.
* `Papers.«arxiv-2307.12224».checkInductiveProof_sound`: soundness of inductive proof checking.
* `Papers.«arxiv-2307.12224».nontrivial_contract_completion_not_sound`,
  `literal_contract_subset_forces_completed`, `literal_contract_subset_rejects_nontrivial`,
  `literal_final_check_unsound`, `literal_final_check_incomplete`.
-/

public section

namespace Papers.arxiv_2307_12224

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

section GuardsAndStep

variable {Atom Name FnName AxName Subst : Type*}

/-- Guard-obligation and type-recognizer interface (`guards(e)` and `type-predicatep`,
`main.tex:977-983, 1077-1080`). -/
structure GuardSpec (Atom : Type*) where
  /-- Built-in `guards(e)` returning the finite list of guard obligations for `e`. -/
  guards : Proposition Atom → List (Proposition Atom)
  /-- Recognizer `type-predicatep(c)` testing whether `c` is a type-recognizer application. -/
  typePredicatep : Proposition Atom → Bool

/-- `contract-completed(C)` (`main.tex:985-997, 1082-1083`): all guard obligations of `C`
are derivable in `min` from the exported hypotheses of `C`. -/
def isContractCompleted [DecidableEq Atom] (env : TheoryEnv Atom) (gcfg : GuardSpec Atom)
    (c : Proposition Atom) : Prop :=
  DerivableIn (ND₁ env.minRules)
    (Proposition.imp (finiteAnd (splitImp c).1) (finiteAnd (gcfg.guards c)))

/-- Any formula with no guard obligations is automatically contract completed. -/
theorem isContractCompleted_of_guards_nil [DecidableEq Atom]
    {env : TheoryEnv Atom} {gcfg : GuardSpec Atom} {c : Proposition Atom}
    (h : gcfg.guards c = []) : isContractCompleted env gcfg c := by
  unfold isContractCompleted
  rw [h]
  exact derivableIn₁_finiteAnd_mono (by simp)

/-- The subset `R = {c ∈ ctx | type-predicatep(c)}` extracted in Algorithm 1
(`main.tex:1099`). -/
def typePredicates (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom)) :
    List (Proposition Atom) :=
  ctx.filter gcfg.typePredicatep

/-- Every type predicate in `typePredicates gcfg ctx` belongs to `ctx`. -/
theorem mem_of_mem_typePredicates {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {p : Proposition Atom} (hp : p ∈ typePredicates gcfg ctx) : p ∈ ctx := by
  exact (List.mem_filter.mp hp).1

/-- Guard obligations `G = guards(Hyps ∧ R ⇒ step)` calculated in Algorithm 1
(`main.tex:1100`). -/
def stepGuards (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom))
    (hints : List (Hint Name FnName AxName Subst))
    (step : Proposition Atom) : List (Proposition Atom) :=
  gcfg.guards
    (Proposition.imp
      (Proposition.and (finiteAnd (evalHints lk hints).hyps)
        (finiteAnd (typePredicates gcfg ctx)))
      step)

/-- If `gcfg.guards` returns `[]` for all formulas, then `stepGuards` is empty. -/
theorem stepGuards_eq_nil_of_empty {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {step : Proposition Atom}
    (h : ∀ f, gcfg.guards f = []) :
    stepGuards lk gcfg ctx hints step = [] :=
  h _

/-- Algorithm 1 (`CheckProofStep`, `alg:proof-step`, `main.tex:1090-1107`): semantic checks
for a single proof step or derived context item asserting `step` under context `ctx` and
justification hints `hints`. -/
structure CheckProofStep [DecidableEq Atom]
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom))
    (hints : List (Hint Name FnName AxName Subst))
    (step : Proposition Atom) : Prop where
  /-- Context/derived-context references resolve in `ctx`, and enabled rules/lemmas lie
  in `env.full`. -/
  lookup_valid : lk.ValidFor env ctx
  /-- Check 1 (`main.tex:1101-1102`):
  `⊢_{min+contract+Rules+Uinst} G ∧ Rules ∧ Hyps ∧ R ⇒ step`. -/
  step_derivable :
    DerivableIn (ND₁ (env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances))
      (Proposition.imp
        (Proposition.and (finiteAnd (stepGuards lk gcfg ctx hints step))
          (Proposition.and (finiteAnd (evalHints lk hints).rules)
            (Proposition.and (finiteAnd (evalHints lk hints).hyps)
              (finiteAnd (typePredicates gcfg ctx)))))
        step)
  /-- Check 2 (`main.tex:1105`): `⊢_{full} (⋀ ctx) ⇒ (⋀ G)`. -/
  guards_derivable :
    DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd ctx) (finiteAnd (stepGuards lk gcfg ctx hints step)))

/-- Soundness of Algorithm 1 (`CheckProofStep`, `alg:proof-step`): if a step passes
Algorithm 1, then `(⋀ ctx) ⇒ step` is syntactically derivable in `env.full`. -/
theorem checkProofStep_sound [DecidableEq Atom]
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {step : Proposition Atom}
    (hchk : CheckProofStep env lk gcfg ctx hints step) :
    DerivableIn (ND₁ env.full) (Proposition.imp (finiteAnd ctx) step) := by
  have hmem := evalHints_mem_of_valid hchk.lookup_valid hints
  have hsub : env.stepTheory (evalHints lk hints).rules (evalHints lk hints).instances ⊆
      env.full :=
    env.stepTheory_subset_full hmem.2.1 hmem.2.2
  have hstepFull :
      DerivableIn (ND₁ env.full)
        (Proposition.imp
          (Proposition.and (finiteAnd (stepGuards lk gcfg ctx hints step))
            (Proposition.and (finiteAnd (evalHints lk hints).rules)
              (Proposition.and (finiteAnd (evalHints lk hints).hyps)
                (finiteAnd (typePredicates gcfg ctx)))))
          step) := by
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    exact derivableIn_weaken_ax
      (derivableIn_nd₁_iff_derivableIn_nd_empty.mp hchk.step_derivable) hsub
  have hRules : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd ctx) (finiteAnd (evalHints lk hints).rules)) := by
    apply derivableIn₁_imp_of_singleton
    exact derivableIn_weaken_ctx
      (derivableIn_nd₁_iff_derivableIn_nd_empty.mp
        (derivableIn₁_finiteAnd_of_subset hmem.2.1))
      (Finset.empty_subset _)
  have hHyps : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd ctx) (finiteAnd (evalHints lk hints).hyps)) :=
    derivableIn₁_finiteAnd_mono hmem.1
  have hTypePreds : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd ctx) (finiteAnd (typePredicates gcfg ctx))) :=
    derivableIn₁_finiteAnd_mono (fun _ hp ↦ mem_of_mem_typePredicates hp)
  have hPrem :=
    derivableIn₁_imp_and hchk.guards_derivable
      (derivableIn₁_imp_and hRules (derivableIn₁_imp_and hHyps hTypePreds))
  exact derivableIn₁_imp_trans hPrem hstepFull

/-- Semantic corollary of Algorithm 1 soundness: under any valuation `v` satisfying
`env.full`, if every formula in `ctx` holds then `step` holds. -/
theorem checkProofStep_valid [DecidableEq Atom]
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {ctx : List (Proposition Atom)}
    {hints : List (Hint Name FnName AxName Subst)} {step : Proposition Atom}
    (hchk : CheckProofStep env lk gcfg ctx hints step)
    {v : Atom → Bool} (hfull : SatisfiesTheory v env.full)
    (hctx : ∀ p ∈ ctx, evalProp v p = true) :
    evalProp v step = true := by
  have himp := evalProp_of_derivableIn₁ (checkProofStep_sound hchk) hfull
  have hconj : evalProp v (finiteAnd ctx) = true :=
    (evalProp_finiteAnd_eq_true v ctx).mpr hctx
  simp only [evalProp_imp, hconj, Bool.not_true, Bool.false_or] at himp
  exact himp

end GuardsAndStep

section DerivedContextLoop

variable {Atom Name FnName AxName Subst : Type*}

/-- Register a newly derived context item `(idx, formula)` in a `HintLookup` so that later
derived items and proof steps may cite `D_idx`. -/
def HintLookup.addDtx (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : HintLookup Atom Name FnName AxName Subst where
  lookupCtx := lk.lookupCtx
  lookupDtx := fun j ↦ if j = idx then f :: lk.lookupDtx j else lk.lookupDtx j
  defRules := lk.defRules
  axiomRules := lk.axiomRules
  consRules := lk.consRules
  arithRules := lk.arithRules
  evalRules := lk.evalRules
  lemmaInst := lk.lemmaInst

@[simp]
theorem HintLookup.addDtx_lookupCtx (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).lookupCtx = lk.lookupCtx := by rfl

@[simp]
theorem HintLookup.addDtx_lookupDtx (lk : HintLookup Atom Name FnName AxName Subst)
    (idx j : ℕ) (f : Proposition Atom) :
    (lk.addDtx idx f).lookupDtx j = if j = idx then f :: lk.lookupDtx j else lk.lookupDtx j := by
  rfl

@[simp]
theorem HintLookup.addDtx_defRules (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).defRules = lk.defRules := by rfl

@[simp]
theorem HintLookup.addDtx_axiomRules (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).axiomRules = lk.axiomRules := by rfl

@[simp]
theorem HintLookup.addDtx_consRules (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).consRules = lk.consRules := by rfl

@[simp]
theorem HintLookup.addDtx_arithRules (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).arithRules = lk.arithRules := by rfl

@[simp]
theorem HintLookup.addDtx_evalRules (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).evalRules = lk.evalRules := by rfl

@[simp]
theorem HintLookup.addDtx_lemmaInst (lk : HintLookup Atom Name FnName AxName Subst)
    (idx : ℕ) (f : Proposition Atom) : (lk.addDtx idx f).lemmaInst = lk.lemmaInst := by rfl

/-- Adding derived item `(idx, f)` preserves `HintLookup.ValidFor` on `f :: ctx`. -/
theorem HintLookup.ValidFor.addDtx {lk : HintLookup Atom Name FnName AxName Subst}
    {env : TheoryEnv Atom} {ctx : List (Proposition Atom)}
    (h : lk.ValidFor env ctx) (idx : ℕ) (f : Proposition Atom) :
    (lk.addDtx idx f).ValidFor env (f :: ctx) where
  ctx_mem := fun i p hp ↦ List.mem_cons_of_mem f (h.ctx_mem i p hp)
  dtx_mem := fun j p hp ↦ by
    change p ∈ (if j = idx then f :: lk.lookupDtx j else lk.lookupDtx j) at hp
    by_cases hji : j = idx
    · subst hji
      simp only [↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem f (h.dtx_mem j p hp')
    · simp only [hji, ↓reduceIte] at hp
      exact List.mem_cons_of_mem f (h.dtx_mem j p hp)
  def_mem := h.def_mem
  ax_mem := h.ax_mem
  cons_mem := h.cons_mem
  arith_mem := h.arith_mem
  eval_mem := h.eval_mem
  lemma_mem := h.lemma_mem

/-- Deterministic lookup state produced after processing derived context items `dtxs`. -/
def applyDtxLookup (lk : HintLookup Atom Name FnName AxName Subst) :
    List (DtxItem Atom Name FnName AxName Subst) → HintLookup Atom Name FnName AxName Subst
  | [] => lk
  | item :: rest => applyDtxLookup (lk.addDtx item.idx item.formula) rest

/-- Deterministic context list produced after processing derived context items `dtxs`. -/
def applyDtxCtx (ctx : List (Proposition Atom)) :
    List (DtxItem Atom Name FnName AxName Subst) → List (Proposition Atom)
  | [] => ctx
  | item :: rest => applyDtxCtx (item.formula :: ctx) rest

@[simp]
theorem applyDtxLookup_nil (lk : HintLookup Atom Name FnName AxName Subst) :
    applyDtxLookup lk [] = lk := by rfl

@[simp]
theorem applyDtxLookup_cons (lk : HintLookup Atom Name FnName AxName Subst)
    (item : DtxItem Atom Name FnName AxName Subst)
    (rest : List (DtxItem Atom Name FnName AxName Subst)) :
    applyDtxLookup lk (item :: rest) =
      applyDtxLookup (lk.addDtx item.idx item.formula) rest := by rfl

@[simp]
theorem applyDtxCtx_nil (ctx : List (Proposition Atom)) :
    applyDtxCtx (Name := Name) (FnName := FnName) (AxName := AxName) (Subst := Subst)
      ctx [] = ctx := by rfl

@[simp]
theorem applyDtxCtx_cons (ctx : List (Proposition Atom))
    (item : DtxItem Atom Name FnName AxName Subst)
    (rest : List (DtxItem Atom Name FnName AxName Subst)) :
    applyDtxCtx ctx (item :: rest) = applyDtxCtx (item.formula :: ctx) rest := by rfl

/-- Every formula in `ctx` remains in `applyDtxCtx ctx dtxs`. -/
theorem mem_applyDtxCtx_of_mem_ctx {ctx : List (Proposition Atom)}
    {dtxs : List (DtxItem Atom Name FnName AxName Subst)} {p : Proposition Atom}
    (hp : p ∈ ctx) : p ∈ applyDtxCtx ctx dtxs := by
  induction dtxs generalizing ctx with
  | nil => exact hp
  | cons item rest ih => exact ih (List.mem_cons_of_mem item.formula hp)

/-- Every derived context item's formula belongs to `applyDtxCtx ctx dtxs`. -/
theorem mem_applyDtxCtx_of_mem_dtxs {ctx : List (Proposition Atom)}
    {dtxs : List (DtxItem Atom Name FnName AxName Subst)}
    {item : DtxItem Atom Name FnName AxName Subst}
    (hitem : item ∈ dtxs) : item.formula ∈ applyDtxCtx ctx dtxs := by
  induction dtxs generalizing ctx with
  | nil => exact nomatch hitem
  | cons hd rest ih =>
    rw [applyDtxCtx_cons]
    rcases List.mem_cons.mp hitem with rfl | hrest
    · exact mem_applyDtxCtx_of_mem_ctx (List.mem_cons_self ..)
    · exact ih hrest

/-- Derived-context checking loop from Algorithm 2 (`main.tex:1170-1174`): each item
`(d, H)` is checked via `CheckProofStep(ctx, H, d, true, equal)` and appended to `ctx`. -/
def CheckDerivedContext [DecidableEq Atom]
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom)) :
    List (DtxItem Atom Name FnName AxName Subst) → Prop
  | [] => True
  | item :: rest =>
      CheckProofStep env lk gcfg ctx item.hints (propIff item.formula ⊤) ∧
        CheckDerivedContext env (lk.addDtx item.idx item.formula) gcfg
          (item.formula :: ctx) rest

@[simp]
theorem checkDerivedContext_nil [DecidableEq Atom]
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom)) :
    CheckDerivedContext env lk gcfg ctx [] ↔ True := by rfl

/-- Introduction rule for `CheckDerivedContext` on an empty derived context. -/
theorem checkDerivedContext_nil_intro [DecidableEq Atom]
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom)) :
    CheckDerivedContext env lk gcfg ctx [] :=
  (checkDerivedContext_nil env lk gcfg ctx).mpr trivial

/-- Step characterization of `CheckDerivedContext` on a non-empty derived context. -/
theorem checkDerivedContext_cons_iff [DecidableEq Atom]
    (env : TheoryEnv Atom) (lk : HintLookup Atom Name FnName AxName Subst)
    (gcfg : GuardSpec Atom) (ctx : List (Proposition Atom))
    (item : DtxItem Atom Name FnName AxName Subst)
    (rest : List (DtxItem Atom Name FnName AxName Subst)) :
    CheckDerivedContext env lk gcfg ctx (item :: rest) ↔
      CheckProofStep env lk gcfg ctx item.hints (propIff item.formula ⊤) ∧
        CheckDerivedContext env (lk.addDtx item.idx item.formula) gcfg
          (item.formula :: ctx) rest := by rfl

/-- Soundness of the derived-context loop (`main.tex:1170-1174`): if all derived items
pass `CheckDerivedContext`, then `(⋀ initCtx) ⇒ (⋀ applyDtxCtx initCtx dtxs)` is derivable
in `env.full`. -/
theorem checkDerivedContext_sound [DecidableEq Atom]
    {env : TheoryEnv Atom} {lk : HintLookup Atom Name FnName AxName Subst}
    {gcfg : GuardSpec Atom} {initCtx : List (Proposition Atom)}
    {dtxs : List (DtxItem Atom Name FnName AxName Subst)}
    (hdtx : CheckDerivedContext env lk gcfg initCtx dtxs) :
    DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd initCtx) (finiteAnd (applyDtxCtx initCtx dtxs))) := by
  induction dtxs generalizing lk initCtx with
  | nil =>
    exact derivableIn₁_finiteAnd_mono (fun _ hp ↦ hp)
  | cons item rest ih =>
    rcases hdtx with ⟨hstep, hrest⟩
    have hd : DerivableIn (ND₁ env.full)
        (Proposition.imp (finiteAnd initCtx) item.formula) :=
      derivableIn₁_imp_of_propIff_top (checkProofStep_sound hstep)
    have hcons : DerivableIn (ND₁ env.full)
        (Proposition.imp (finiteAnd initCtx) (finiteAnd (item.formula :: initCtx))) :=
      derivableIn₁_imp_and hd (derivableIn₁_finiteAnd_mono (fun _ hp ↦ hp))
    exact derivableIn₁_imp_trans hcons (ih hrest)

end DerivedContextLoop

section SimpleAndInductiveChecker

variable {Pred Rel Term Name FnName AxName Subst : Type*}

/-- Effective exported statement `E` in Algorithm 2 (`main.tex:1144-1147`):
uses `p.exportation` if given, otherwise `p.statement`. -/
def effectiveExportation
    (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    Proposition (CalcAtom Pred Rel Term) :=
  p.exportation.getD p.statement

/-- Effective contract-completed statement `C` in Algorithm 2 (`main.tex:1150-1162`):
uses `p.contractCompletion` if given, otherwise `effectiveExportation p`. -/
def effectiveCompleted
    (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    Proposition (CalcAtom Pred Rel Term) :=
  p.contractCompletion.getD (effectiveExportation p)

/-- Effective goal `G` in Algorithm 2 (`main.tex:1164-1168`): uses `p.goal` if given,
otherwise the conclusion `Conc_C` of `effectiveCompleted p`. -/
def effectiveGoal
    (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    Proposition (CalcAtom Pred Rel Term) :=
  p.goal.getD (splitImp (effectiveCompleted p)).2

/-- Context formula list extracted from `p.context`. -/
def ctxFormulas (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    List (Proposition (CalcAtom Pred Rel Term)) :=
  p.context.map CtxItem.formula

/-- Expansion of `ctxFormulas` as `p.context.map CtxItem.formula`. -/
theorem ctxFormulas_eq_map (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    ctxFormulas p = p.context.map CtxItem.formula := by rfl

@[simp]
theorem effectiveExportation_none (p : SimpleProof Pred Rel Term Name FnName AxName Subst)
    (h : p.exportation = none) :
    effectiveExportation p = p.statement := by
  simp [effectiveExportation, h]

@[simp]
theorem effectiveExportation_some (p : SimpleProof Pred Rel Term Name FnName AxName Subst)
    {E : Proposition (CalcAtom Pred Rel Term)} (h : p.exportation = some E) :
    effectiveExportation p = E := by
  simp [effectiveExportation, h]

@[simp]
theorem effectiveCompleted_none (p : SimpleProof Pred Rel Term Name FnName AxName Subst)
    (h : p.contractCompletion = none) :
    effectiveCompleted p = effectiveExportation p := by
  simp [effectiveCompleted, h]

@[simp]
theorem effectiveCompleted_some (p : SimpleProof Pred Rel Term Name FnName AxName Subst)
    {C : Proposition (CalcAtom Pred Rel Term)} (h : p.contractCompletion = some C) :
    effectiveCompleted p = C := by
  simp [effectiveCompleted, h]

@[simp]
theorem effectiveGoal_some (p : SimpleProof Pred Rel Term Name FnName AxName Subst)
    {G : Proposition (CalcAtom Pred Rel Term)} (h : p.goal = some G) :
    effectiveGoal p = G := by
  simp [effectiveGoal, h]

/-- Algorithm 2 (`CheckNonInductiveProof`, `alg:semantics-simple-phase1`,
`main.tex:1128-1187`), incorporating the two sharp repairs documented in
`README.md` (`## Formalization Notes`):
1. `Hyp_E ⊆ Hyp_C` at line `main.tex:1155` (instead of `Hyp_C ⊆ Hyp_E`).
2. `⋀_{(lhs, r, H, rhs) ∈ P} (lhs r rhs) ⇒ G` at line `main.tex:1184`
   (instead of `⋀ lhs ⇒ G`). -/
structure CheckNonInductiveProof [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    (env : TheoryEnv (CalcAtom Pred Rel Term))
    (lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst)
    (gcfg : GuardSpec (CalcAtom Pred Rel Term))
    (p : SimpleProof Pred Rel Term Name FnName AxName Subst) : Prop where
  /-- Exportation equivalence (`main.tex:1145-1146`): if `E` is given, `⊢_min E ≡ S`. -/
  export_equiv : ∀ E, p.exportation = some E →
    NaturalDeduction.Equiv env.minRules E p.statement
  /-- Exportation normal form (`main.tex:1148`): `export(E) ≡ E`. -/
  export_fixed : NaturalDeduction.Equiv env.minRules
    (exportation (effectiveExportation p)) (effectiveExportation p)
  /-- Contract completion conclusion check (`main.tex:1154`): `Conc_C ≡ Conc_E`. -/
  contract_conc : ∀ C, p.contractCompletion = some C →
    NaturalDeduction.Equiv env.minRules (splitImp C).2 (splitImp (effectiveExportation p)).2
  /-- Repaired contract completion hypothesis inclusion (`main.tex:1155`): `Hyp_E ⊆ Hyp_C`. -/
  contract_hyps_subset : ∀ C, p.contractCompletion = some C →
    ∀ h ∈ (splitImp (effectiveExportation p)).1, h ∈ (splitImp C).1
  /-- Contract completion hypothesis equivalence (`main.tex:1156`):
  `⊢_min (⋀ Hyp_C) ≡ (⋀ Hyp_E ∧ ⋀ guards(E))`. -/
  contract_hyps_equiv : ∀ C, p.contractCompletion = some C →
    NaturalDeduction.Equiv env.minRules (finiteAnd (splitImp C).1)
      (Proposition.and (finiteAnd (splitImp (effectiveExportation p)).1)
        (finiteAnd (gcfg.guards (effectiveExportation p))))
  /-- Contract completion guard check (`main.tex:1163`): `contract-completed(C)`. -/
  contract_completed : isContractCompleted env gcfg (effectiveCompleted p)
  /-- Goal check (`main.tex:1164-1166`): if `G` is given, `⊢_min Conc_C ≡ G`. -/
  goal_equiv : ∀ G, p.goal = some G →
    NaturalDeduction.Equiv env.minRules (splitImp (effectiveCompleted p)).2 G
  /-- Context check (`main.tex:1168`): `⊢_min (⋀ ℂ ⇒ G) ≡ C`. -/
  context_equiv : NaturalDeduction.Equiv env.minRules
    (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p)) (effectiveCompleted p)
  /-- Derived context loop (`main.tex:1170-1174`). -/
  derived_ok : CheckDerivedContext env lk gcfg (ctxFormulas p) p.derivedContext
  /-- Early exit (`main.tex:1175-1177`) or proof-step validation + repaired final check
  (`main.tex:1178-1184`). -/
  body_ok :
    (∃ item ∈ p.derivedContext, item.formula = ⊥) ∨
    (∃ item ∈ p.derivedContext, item.formula = effectiveGoal p) ∨
    (p.goal.isSome ∧
      (∀ s ∈ p.steps,
        CheckProofStep env (applyDtxLookup lk p.derivedContext) gcfg
          (applyDtxCtx (ctxFormulas p) p.derivedContext) s.hints s.toFormula) ∧
      DerivableIn (ND₁ env.minRules)
        (Proposition.imp (finiteAnd (p.steps.map CalcStep.toFormula)) (effectiveGoal p)))

/-- Soundness of Algorithm 2 (`CheckNonInductiveProof`) for the contract-completed statement
`C`: every proof passing Algorithm 2 yields a `ND₁ env.full` derivation of
`effectiveCompleted p`. -/
theorem checkNonInductiveProof_sound_completed
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {p : SimpleProof Pred Rel Term Name FnName AxName Subst}
    (hchk : CheckNonInductiveProof env lk gcfg p) :
    DerivableIn (ND₁ env.full) (effectiveCompleted p) := by
  have hdtx : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd (ctxFormulas p))
        (finiteAnd (applyDtxCtx (ctxFormulas p) p.derivedContext))) :=
    checkDerivedContext_sound hchk.derived_ok
  have hctxGoal : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p)) := by
    rcases hchk.body_ok with ⟨item, hmem, hbot⟩ | ⟨item, hmem, hgoal⟩ | ⟨_, hsteps, hfinal⟩
    · have hmemCtx : (⊥ : Proposition (CalcAtom Pred Rel Term)) ∈
          applyDtxCtx (ctxFormulas p) p.derivedContext := by
        rw [← hbot]
        exact mem_applyDtxCtx_of_mem_dtxs hmem
      apply derivableIn₁_imp_of_singleton
      have hfinalCtx := derivableIn_singleton_of_imp₁ hdtx
      exact derivableIn_efq (effectiveGoal p)
        (derivableIn_mem_of_finiteAnd hfinalCtx hmemCtx)
    · have hmemCtx : effectiveGoal p ∈ applyDtxCtx (ctxFormulas p) p.derivedContext := by
        rw [← hgoal]
        exact mem_applyDtxCtx_of_mem_dtxs hmem
      apply derivableIn₁_imp_of_singleton
      exact derivableIn_mem_of_finiteAnd (derivableIn_singleton_of_imp₁ hdtx) hmemCtx
    · have hallSteps : DerivableIn (ND₁ env.full)
          (Proposition.imp (finiteAnd (applyDtxCtx (ctxFormulas p) p.derivedContext))
            (finiteAnd (p.steps.map CalcStep.toFormula))) := by
        apply derivableIn₁_imp_finiteAnd_of_forall
        intro f hf
        rcases List.mem_map.mp hf with ⟨s, hs, rfl⟩
        exact checkProofStep_sound (hsteps s hs)
      have hfinalFull : DerivableIn (ND₁ env.full)
          (Proposition.imp (finiteAnd (p.steps.map CalcStep.toFormula)) (effectiveGoal p)) := by
        rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
        exact derivableIn_weaken_ax
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp hfinal) env.min_subset_full
      exact derivableIn₁_imp_trans hdtx (derivableIn₁_imp_trans hallSteps hfinalFull)
  have hctxEquivFull :
      NaturalDeduction.Equiv env.full
        (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p))
        (effectiveCompleted p) :=
    equiv_weaken_ax env.min_subset_full hchk.context_equiv
  exact derivableIn₁_of_equiv hctxEquivFull hctxGoal

/-- Soundness of Algorithm 2 for the original statement `S` in the absence of a non-trivial
contract completion (`main.tex:909-912`): when `C ≡[min] E`, passing Algorithm 2 implies
`DerivableIn (ND₁ env.full) p.statement`. -/
theorem checkNonInductiveProof_sound
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {p : SimpleProof Pred Rel Term Name FnName AxName Subst}
    (hchk : CheckNonInductiveProof env lk gcfg p)
    (htrivial : NaturalDeduction.Equiv env.minRules
      (effectiveCompleted p) (effectiveExportation p)) :
    DerivableIn (ND₁ env.full) p.statement := by
  have hC := checkNonInductiveProof_sound_completed hchk
  have hE : DerivableIn (ND₁ env.full) (effectiveExportation p) :=
    derivableIn₁_of_equiv (equiv_weaken_ax env.min_subset_full htrivial) hC
  cases hexp : p.exportation with
  | none =>
    rwa [effectiveExportation_none p hexp] at hE
  | some E =>
    rw [effectiveExportation_some p hexp] at hE
    exact derivableIn₁_of_equiv
      (equiv_weaken_ax env.min_subset_full (hchk.export_equiv E hexp)) hE

/-- Corollary (`main.tex:909-912`): when no contract completion is supplied
(`p.contractCompletion = none`), every proof passing Algorithm 2 proves `p.statement`
both syntactically in `env.full` and semantically in every Boolean model of `env.full`. -/
theorem checkNonInductiveProof_sound_no_cc
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {p : SimpleProof Pred Rel Term Name FnName AxName Subst}
    (hchk : CheckNonInductiveProof env lk gcfg p)
    (hnoCC : p.contractCompletion = none) :
    DerivableIn (ND₁ env.full) p.statement ∧
      ∀ v : CalcAtom Pred Rel Term → Bool,
        SatisfiesTheory v env.full → evalProp v p.statement = true := by
  have htriv : NaturalDeduction.Equiv env.minRules
      (effectiveCompleted p) (effectiveExportation p) := by
    rw [effectiveCompleted_none p hnoCC]
  have hder := checkNonInductiveProof_sound hchk htriv
  exact ⟨hder, fun v hv ↦ evalProp_of_derivableIn₁ hder hv⟩

/-- Inductive proof checker (`main.tex:1199-1205`): checks that there exists a bijection
modulo `min`-equivalence between ACL2's generated induction-machine proof obligations
`machineObs` and the user-supplied sub-proof obligations `p.allSubProofs`, and that each
user sub-proof passes `CheckNonInductiveProof` with trivial contract completion. -/
structure CheckInductiveProof [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    (env : TheoryEnv (CalcAtom Pred Rel Term))
    (gcfg : GuardSpec (CalcAtom Pred Rel Term))
    (machineObs : List (Proposition (CalcAtom Pred Rel Term)))
    (p : InductiveProof Pred Rel Term Name FnName AxName Subst)
    (lks : Fin p.allSubProofs.length →
      HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst) : Prop where
  /-- Existence of a bijection between generated induction-machine obligations and user
  sub-proofs matching each pair modulo `min`-equivalence. -/
  has_bijection :
    ∃ e : Fin machineObs.length ≃ Fin p.allSubProofs.length,
      ∀ i : Fin machineObs.length,
        NaturalDeduction.Equiv env.minRules (machineObs.get i)
          (p.allSubProofs.get (e i)).statement
  /-- Each sub-proof has trivial contract completion. -/
  subproofs_trivial_cc : ∀ j : Fin p.allSubProofs.length,
    NaturalDeduction.Equiv env.minRules
      (effectiveCompleted (p.allSubProofs.get j))
      (effectiveExportation (p.allSubProofs.get j))
  /-- Each user sub-proof passes Algorithm 2 (`CheckNonInductiveProof`). -/
  subproofs_ok : ∀ j : Fin p.allSubProofs.length,
    CheckNonInductiveProof env (lks j) gcfg (p.allSubProofs.get j)

/-- Soundness of inductive proof checking (`main.tex:1199-1205`): every generated
induction-machine proof obligation is derivable in `env.full`. -/
theorem checkInductiveProof_sound
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {machineObs : List (Proposition (CalcAtom Pred Rel Term))}
    {p : InductiveProof Pred Rel Term Name FnName AxName Subst}
    {lks : Fin p.allSubProofs.length →
      HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    (hchk : CheckInductiveProof env gcfg machineObs p lks) :
    ∀ o ∈ machineObs, DerivableIn (ND₁ env.full) o := by
  intro o ho
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ho
  rcases hchk.has_bijection with ⟨e, he⟩
  have hsub := checkNonInductiveProof_sound
    (hchk.subproofs_ok (e i))
    (hchk.subproofs_trivial_cc (e i))
  exact derivableIn₁_of_equiv
    (equiv_weaken_ax env.min_subset_full (NaturalDeduction.Equiv.symm (he i)))
    hsub

/-- End-to-end soundness of an inductive proof under a sound induction scheme rule
`(⋀ machineObs) ⇒ S` in `env.full`. -/
theorem checkInductiveProof_sound_of_scheme
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {machineObs : List (Proposition (CalcAtom Pred Rel Term))}
    {p : InductiveProof Pred Rel Term Name FnName AxName Subst}
    {lks : Fin p.allSubProofs.length →
      HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    (hchk : CheckInductiveProof env gcfg machineObs p lks)
    (hscheme : DerivableIn (ND₁ env.full)
      (Proposition.imp (finiteAnd machineObs) p.statement)) :
    DerivableIn (ND₁ env.full) p.statement := by
  have hall : DerivableIn (ND₁ env.full) (finiteAnd machineObs) := by
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    apply derivableIn_finiteAnd_of_forall
    intro o ho
    exact derivableIn_nd₁_iff_derivableIn_nd_empty.mp (checkInductiveProof_sound hchk o ho)
  exact derivableIn₁_impE hscheme hall

end SimpleAndInductiveChecker

section FormalizationNotesCounterexamples

/-- Minimal classical `TheoryEnv` with no extra axioms beyond `CPL Atom`. -/
def minimalTheoryEnv (Atom : Type*) : TheoryEnv Atom where
  minRules := CPL Atom
  cpl_subset_min := Set.Subset.rfl
  arithRules := ∅
  arith5Rules := ∅
  typePrescriptionRules := ∅
  executableRules := ∅
  contractNamedRules := ∅
  extraRules := ∅

/-- Empty `HintLookup` returning `[]` for all hint queries. -/
def emptyHintLookup (Atom Name FnName AxName Subst : Type*) :
    HintLookup Atom Name FnName AxName Subst where
  lookupCtx := fun _ ↦ []
  lookupDtx := fun _ ↦ []
  defRules := fun _ ↦ []
  axiomRules := fun _ ↦ []
  consRules := []
  arithRules := []
  evalRules := []
  lemmaInst := fun _ _ _ ↦ []

/-- `emptyHintLookup` is valid for any theory environment and context. -/
theorem emptyHintLookup_valid (Atom Name FnName AxName Subst : Type*)
    (env : TheoryEnv Atom) (ctx : List (Proposition Atom)) :
    (emptyHintLookup Atom Name FnName AxName Subst).ValidFor env ctx where
  ctx_mem := by simp [emptyHintLookup]
  dtx_mem := by simp [emptyHintLookup]
  def_mem := by simp [emptyHintLookup]
  ax_mem := by simp [emptyHintLookup]
  cons_mem := by simp [emptyHintLookup]
  arith_mem := by simp [emptyHintLookup]
  eval_mem := by simp [emptyHintLookup]
  lemma_mem := by simp [emptyHintLookup]

/-- Counterexample confirming the paper's warning (`main.tex:992, 1011-1015`):
a proof with a non-trivial contract completion (adding a missing guard hypothesis `g` to
an unguarded statement `p`) can pass `CheckNonInductiveProof` while the original statement
`p` is false in a Boolean model of `env.full`. -/
theorem nontrivial_contract_completion_not_sound :
    ∃ (env : TheoryEnv (CalcAtom Bool Unit Unit))
      (lk : HintLookup (CalcAtom Bool Unit Unit) Unit Unit Unit Unit)
      (gcfg : GuardSpec (CalcAtom Bool Unit Unit))
      (p : SimpleProof Bool Unit Unit Unit Unit Unit Unit)
      (v : CalcAtom Bool Unit Unit → Bool),
      CheckNonInductiveProof env lk gcfg p ∧
      SatisfiesTheory v env.full ∧
      evalProp v (effectiveCompleted p) = true ∧
      evalProp v p.statement = false := by
  let atomG : Proposition (CalcAtom Bool Unit Unit) := Proposition.atom (.pred false)
  let atomP : Proposition (CalcAtom Bool Unit Unit) := Proposition.atom (.pred true)
  have hspGP : splitImp (Proposition.imp atomG atomP) = ([atomG], atomP) := by
    rw [splitImp_imp_of_ne_verum (a := atomG) (b := atomP) (fun h ↦ nomatch h.1),
      splitImp_atom, flattenAnd_atom, List.append_nil]
  let env : TheoryEnv (CalcAtom Bool Unit Unit) := {
    minRules := CPL _
    cpl_subset_min := Set.Subset.rfl
    arithRules := ∅
    arith5Rules := ∅
    typePrescriptionRules := ∅
    executableRules := ∅
    contractNamedRules := ∅
    extraRules := {Proposition.imp atomG atomP}
  }
  let lk : HintLookup (CalcAtom Bool Unit Unit) Unit Unit Unit Unit := {
    lookupCtx := fun i ↦ if i = 1 then [atomG] else []
    lookupDtx := fun _ ↦ []
    defRules := fun _ ↦ []
    axiomRules := fun _ ↦ [Proposition.imp atomG atomP]
    consRules := []
    arithRules := []
    evalRules := []
    lemmaInst := fun _ _ _ ↦ []
  }
  let gcfg : GuardSpec (CalcAtom Bool Unit Unit) := {
    guards := fun f ↦ if f = atomP ∨ f = Proposition.imp atomG atomP then [atomG] else []
    typePredicatep := fun _ ↦ false
  }
  let prf : SimpleProof Bool Unit Unit Unit Unit Unit Unit := {
    statement := atomP
    exportation := none
    contractCompletion := some (Proposition.imp atomG atomP)
    context := [⟨1, atomG⟩]
    derivedContext := [⟨1, atomP, [.ctxRef 1, .axiomRef ()]⟩]
    goal := some atomP
    steps := []
  }
  let v : CalcAtom Bool Unit Unit → Bool
    | .pred false => false
    | .pred true => false
    | .rel _ _ _ => false
  refine ⟨env, lk, gcfg, prf, v, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · exact equiv_weaken_ax (Set.empty_subset _) (exportation_equiv_ipl atomP)
    · intro C hC
      injection hC with hC; subst hC
      rw [effectiveExportation_none prf rfl, hspGP, splitImp_atom]
    · intro C hC h hh
      rw [effectiveExportation_none prf rfl, splitImp_atom] at hh
      exact nomatch hh
    · intro C hC
      injection hC with hC; subst hC
      rw [effectiveExportation_none prf rfl, hspGP, splitImp_atom]
      have hguardP : gcfg.guards atomP = [atomG] := by simp [gcfg]
      rw [hguardP, finiteAnd_cons, finiteAnd_nil]
      refine equiv_weaken_ax (Set.empty_subset _) ?_
      rw [equiv_iff]
      refine ⟨?_, ?_⟩
      · have hG : DerivableIn (ND (IPL _))
            (({Proposition.and atomG ⊤} : Ctx _), atomG) :=
          derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
        have hT : DerivableIn (ND (IPL _))
            (({Proposition.and atomG ⊤} : Ctx _), (⊤ : Proposition _)) :=
          derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
        exact derivableIn_andI hT (derivableIn_andI hG hT)
      · exact derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
    · simp only [isContractCompleted, effectiveCompleted_some prf rfl, hspGP]
      have hguardGP : gcfg.guards (Proposition.imp atomG atomP) = [atomG] := by simp [gcfg]
      rw [hguardGP]
      exact derivableIn₁_finiteAnd_mono (fun _ hp ↦ hp)
    · intro G hG
      injection hG with hG; subst hG
      rw [effectiveCompleted_some prf rfl, hspGP]
    · rw [effectiveGoal_some prf rfl, effectiveCompleted_some prf rfl]
      have hctx : ctxFormulas prf = [atomG] := rfl
      rw [hctx]
      exact equiv_weaken_ax (Set.empty_subset _)
        (imp_equiv_congr (finiteAnd_singleton_equiv atomG)
          (NaturalDeduction.Equiv.refl atomP))
    · refine ⟨?_, trivial⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, by simp [lk], by simp [lk], ?_, by simp [lk], by simp [lk], by simp [lk],
          by simp [lk]⟩
        · intro i q hq
          by_cases hi : i = 1
          · simp only [lk, hi, ↓reduceIte, List.mem_singleton] at hq
            subst hq; exact List.mem_cons_self ..
          · simp [lk, hi] at hq
        · intro _ q hq
          simp only [lk, List.mem_singleton] at hq
          subst hq
          exact env.extra_subset_full (Set.mem_singleton _)
      · have heff : evalHints lk [.ctxRef 1, .axiomRef ()] =
            ⟨[atomG], [Proposition.imp atomG atomP], []⟩ := by
          ext <;> simp [lk]
        have hguards : stepGuards lk gcfg (ctxFormulas prf) [.ctxRef 1, .axiomRef ()]
            (propIff atomP ⊤) = [] := by
          simp [stepGuards, gcfg, propIff_eq, atomP, atomG]
        have htp : typePredicates gcfg (ctxFormulas prf) = [] := by
          simp [typePredicates, gcfg, ctxFormulas, prf]
        rw [heff, hguards, htp]
        apply derivableIn₁_imp_of_singleton
        let prem : Proposition (CalcAtom Bool Unit Unit) :=
          Proposition.and (finiteAnd [])
            (Proposition.and (finiteAnd [Proposition.imp atomG atomP])
              (Proposition.and (finiteAnd [atomG]) (finiteAnd [])))
        have hprem : DerivableIn (ND (env.stepTheory [Proposition.imp atomG atomP] []))
            (({prem} : Ctx _), prem) :=
          derivableIn_ass (Finset.mem_singleton_self prem)
        have hrule : DerivableIn (ND (env.stepTheory [Proposition.imp atomG atomP] []))
            (({prem} : Ctx _), Proposition.imp atomG atomP) :=
          derivableIn_andE₁ (derivableIn_andE₁ (derivableIn_andE₂ hprem))
        have hhyp : DerivableIn (ND (env.stepTheory [Proposition.imp atomG atomP] []))
            (({prem} : Ctx _), atomG) :=
          derivableIn_andE₁ (derivableIn_andE₁ (derivableIn_andE₂ (derivableIn_andE₂ hprem)))
        have hP := derivableIn_impE hrule hhyp
        rw [propIff_eq]
        refine derivableIn_andI ?_ ?_
        · apply derivableIn_impI
          exact derivableIn_weaken_ctx
            (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
            (Finset.empty_subset _)
        · apply derivableIn_impI
          exact derivableIn_weaken_ctx hP (Finset.subset_insert _ _)
      · have hguards : stepGuards lk gcfg (ctxFormulas prf) [.ctxRef 1, .axiomRef ()]
            (propIff atomP ⊤) = [] := by
          simp [stepGuards, gcfg, propIff_eq, atomP, atomG]
        rw [hguards]
        exact derivableIn₁_finiteAnd_mono (by simp)
    · exact Or.inr (Or.inl ⟨⟨1, atomP, [.ctxRef 1, .axiomRef ()]⟩, List.mem_cons_self .., rfl⟩)
  · exact satisfiesTheory_full_of (evalProp_cpl v) (satisfiesTheory_empty v)
      (satisfiesTheory_empty v) (satisfiesTheory_empty v) (satisfiesTheory_empty v)
      (satisfiesTheory_empty v)
      (satisfiesTheory_singleton (by simp [atomG, atomP, v]))
  · rw [effectiveCompleted_some prf rfl]
    simp [atomG, atomP, v]
  · simp [prf, atomP, v]

/-- Formalization Note 1 (`main.tex:1155`): the literal subset condition `Hyp_C ⊆ Hyp_E`
together with `⋀ Hyp_C ≡[min] (⋀ Hyp_E ∧ ⋀ guards(E))` forces `E` to already be contract
completed (`⊢_min ⋀ Hyp_E ⇒ ⋀ guards(E)`), making every non-trivial contract completion
impossible under literal line `main.tex:1155`. -/
theorem literal_contract_subset_forces_completed {Atom : Type*} [DecidableEq Atom]
    (env : TheoryEnv Atom) (gcfg : GuardSpec Atom) (E C : Proposition Atom)
    (hliteralSub : ∀ h ∈ (splitImp C).1, h ∈ (splitImp E).1)
    (hequiv : NaturalDeduction.Equiv env.minRules (finiteAnd (splitImp C).1)
      (Proposition.and (finiteAnd (splitImp E).1) (finiteAnd (gcfg.guards E)))) :
    isContractCompleted env gcfg E := by
  have hEC : DerivableIn (ND₁ env.minRules)
      (Proposition.imp (finiteAnd (splitImp E).1) (finiteAnd (splitImp C).1)) :=
    derivableIn₁_finiteAnd_mono hliteralSub
  have hCG : DerivableIn (ND₁ env.minRules)
      (Proposition.imp (finiteAnd (splitImp C).1) (finiteAnd (gcfg.guards E))) := by
    apply derivableIn₁_imp_of_singleton
    exact derivableIn_andE₂ hequiv.mp
  exact derivableIn₁_imp_trans hEC hCG

/-- Concrete counterexample to literal line `main.tex:1155` (`Hyp_C ⊆ Hyp_E`):
completing `E := (rat_a ∧ rat_b) → (a/b = a/b)` with guard `b ≠ 0` satisfies the repaired
check `Hyp_E ⊆ Hyp_C` and `⋀ Hyp_C ≡ ⋀ Hyp_E ∧ ⋀ guards(E)`, yet violates literal
`Hyp_C ⊆ Hyp_E`. -/
theorem literal_contract_subset_rejects_nontrivial :
    ∃ (env : TheoryEnv ℕ) (gcfg : GuardSpec ℕ) (E C : Proposition ℕ),
      (∀ h ∈ (splitImp E).1, h ∈ (splitImp C).1) ∧
      NaturalDeduction.Equiv env.minRules (finiteAnd (splitImp C).1)
        (Proposition.and (finiteAnd (splitImp E).1) (finiteAnd (gcfg.guards E))) ∧
      ¬(∀ h ∈ (splitImp C).1, h ∈ (splitImp E).1) := by
  let pRat : Proposition ℕ := Proposition.atom 0
  let pGuard : Proposition ℕ := Proposition.atom 1
  let pConc : Proposition ℕ := Proposition.atom 2
  let E : Proposition ℕ := Proposition.imp pRat pConc
  let C : Proposition ℕ := Proposition.imp (Proposition.and pRat pGuard) pConc
  have hspE : splitImp E = ([pRat], pConc) := by
    rw [splitImp_imp_of_ne_verum (a := pRat) (b := pConc) (fun h ↦ nomatch h.1),
      splitImp_atom, flattenAnd_atom, List.append_nil]
  have hspC : splitImp C = ([pRat, pGuard], pConc) := by
    rw [splitImp_imp_of_ne_verum (a := Proposition.and pRat pGuard) (b := pConc)
      (fun h ↦ nomatch h.1), splitImp_atom, flattenAnd_and, flattenAnd_atom, flattenAnd_atom,
      List.append_nil, List.singleton_append]
  let env : TheoryEnv ℕ := minimalTheoryEnv ℕ
  let gcfg : GuardSpec ℕ := {
    guards := fun f ↦ if f = E then [pGuard] else []
    typePredicatep := fun _ ↦ false
  }
  refine ⟨env, gcfg, E, C, ?_, ?_, ?_⟩
  · intro h hh
    rw [hspE] at hh
    rw [hspC]
    rw [List.mem_singleton.mp hh]
    exact List.mem_cons_self ..
  · rw [hspC, hspE]
    have hgE : gcfg.guards E = [pGuard] := by simp [gcfg]
    rw [hgE, finiteAnd_cons, finiteAnd_cons, finiteAnd_nil]
    refine equiv_weaken_ax (Set.empty_subset _) ?_
    rw [equiv_iff]
    refine ⟨?_, ?_⟩
    · have h1 : DerivableIn (ND (IPL ℕ))
          (({Proposition.and pRat (Proposition.and pGuard ⊤)} : Ctx ℕ), pRat) :=
        derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
      have h23 : DerivableIn (ND (IPL ℕ))
          (({Proposition.and pRat (Proposition.and pGuard ⊤)} : Ctx ℕ),
            Proposition.and pGuard ⊤) :=
        derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
      have hT : DerivableIn (ND (IPL ℕ))
          (({Proposition.and pRat (Proposition.and pGuard ⊤)} : Ctx ℕ), (⊤ : Proposition ℕ)) :=
        derivableIn_andE₂ h23
      exact derivableIn_andI (derivableIn_andI h1 hT) h23
    · have h1 : DerivableIn (ND (IPL ℕ))
          (({Proposition.and (Proposition.and pRat ⊤) (Proposition.and pGuard ⊤)} : Ctx ℕ),
            pRat) :=
        derivableIn_andE₁ (derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _)))
      have h23 : DerivableIn (ND (IPL ℕ))
          (({Proposition.and (Proposition.and pRat ⊤) (Proposition.and pGuard ⊤)} : Ctx ℕ),
            Proposition.and pGuard ⊤) :=
        derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
      exact derivableIn_andI h1 h23
  · intro hsub
    have hmem : pGuard ∈ (splitImp C).1 := by
      rw [hspC]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hE := hsub pGuard hmem
    rw [hspE] at hE
    simp [pGuard, pRat] at hE

/-- Formalization Note 2 (`main.tex:1184`, unsoundness): the literal final check
`⊢_min (⋀_{(lhs, r, H, rhs) ∈ P} lhs) ⇒ G` accepts a 1-step tautological proof
`p == p` for an unprovable atomic goal `G = p`, falsified by `v p = false`. -/
theorem literal_final_check_unsound :
    ∃ (env : TheoryEnv (CalcAtom Bool Unit Unit))
      (lk : HintLookup (CalcAtom Bool Unit Unit) Unit Unit Unit Unit)
      (gcfg : GuardSpec (CalcAtom Bool Unit Unit))
      (pGoal : Proposition (CalcAtom Bool Unit Unit))
      (v : CalcAtom Bool Unit Unit → Bool),
      CheckProofStep env lk gcfg [] [] (PropRel.iff.apply pGoal pGoal) ∧
      DerivableIn (ND₁ env.minRules) (Proposition.imp (finiteAnd [pGoal]) pGoal) ∧
      SatisfiesTheory v env.full ∧
      evalProp v pGoal = false := by
  let env := minimalTheoryEnv (CalcAtom Bool Unit Unit)
  let lk := emptyHintLookup (CalcAtom Bool Unit Unit) Unit Unit Unit Unit
  let gcfg : GuardSpec (CalcAtom Bool Unit Unit) := ⟨fun _ ↦ [], fun _ ↦ false⟩
  let pGoal : Proposition (CalcAtom Bool Unit Unit) := Proposition.atom (.pred true)
  let v : CalcAtom Bool Unit Unit → Bool := fun _ ↦ false
  refine ⟨env, lk, gcfg, pGoal, v, ?_, ?_, ?_, ?_⟩
  · refine ⟨emptyHintLookup_valid _ _ _ _ _ env [], ?_, ?_⟩
    · apply derivableIn₁_imp_of_singleton
      simp only [PropRel.apply_iff, propIff_eq]
      exact derivableIn_andI
        (derivableIn_impI (derivableIn_ass (Finset.mem_insert_self _ _)))
        (derivableIn_impI (derivableIn_ass (Finset.mem_insert_self _ _)))
    · simp only [stepGuards, gcfg]
      exact derivableIn₁_finiteAnd_mono (by simp)
  · exact derivableIn₁_imp_of_singleton
      (derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _)))
  · exact satisfiesTheory_full_of (evalProp_cpl v) (satisfiesTheory_empty v)
      (satisfiesTheory_empty v) (satisfiesTheory_empty v) (satisfiesTheory_empty v)
      (satisfiesTheory_empty v) (satisfiesTheory_empty v)
  · simp [pGoal, v]

/-- Formalization Note 2 (`main.tex:1184`, incompleteness): for a valid 1-step proof of
`p ↔ q` from the step `(lhs := p, rel := iff, rhs := q)`, the literal check
`⊢_min (p ∧ ⊤) ⇒ (p ↔ q)` is unprovable in `min` (refuted by `v p = true, v q = false`). -/
theorem literal_final_check_incomplete :
    ∃ (env : TheoryEnv ℕ) (p q : Proposition ℕ),
      DerivableIn (ND₁ env.minRules)
        (Proposition.imp (finiteAnd [PropRel.iff.apply p q]) (propIff p q)) ∧
      ¬DerivableIn (ND₁ env.minRules)
        (Proposition.imp (finiteAnd [p]) (propIff p q)) := by
  let env := minimalTheoryEnv ℕ
  let p : Proposition ℕ := Proposition.atom 0
  let q : Proposition ℕ := Proposition.atom 1
  refine ⟨env, p, q, ?_, ?_⟩
  · rw [PropRel.apply_iff]
    exact derivableIn₁_imp_of_singleton
      (derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _)))
  · intro hder
    let v : ℕ → Bool := fun n ↦ n == 0
    have hev := evalProp_of_derivableIn₁ hder (evalProp_cpl v)
    simp [p, q, v, finiteAnd_cons, finiteAnd_nil, HasAnd.and] at hev

end FormalizationNotesCounterexamples

end Papers.arxiv_2307_12224
