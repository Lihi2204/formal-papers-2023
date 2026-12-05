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

public import Papers.arxiv_2307_12224.Checker

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas

/-!
# Phase II Proof-Builder Soundness and Instruction Generation

This module formalizes Phase II of CPC from Section 4 of Walter, Kumar, and Manolios,
*Calculational Proofs in ACL2s* (`arXiv:2307.12224`, `main.tex:1207-1267`):

* The ACL2 proof-builder goal-stack machine (`GoalState`, `ProofState`, `ProofBuilderInstr`,
  `ProofBuilderStep`, `ProofBuilderRun`), including the custom `:retain-or-skip` instruction
  (`main.tex:1240-1243`).
* Soundness of the proof-builder machine (`proofBuilderRun_empty_sound`): any instruction
  sequence reducing `[(∅, S)]` to `[]` witnesses `DerivableIn (ND₁ env.full) S` and semantic
  validity in every Boolean model of `env.full` (`main.tex:1251-1253, 1262-1266`).
* The Phase II instruction generator `nonInductiveGenerate` (`\NonInductiveTranslate`,
  `main.tex:144, 1248-1266`) and its completeness theorem `nonInductiveGenerate_succeeds`
  for every Phase-I-checked simple proof with trivial contract completion.

## Main definitions

* `Papers.«arxiv-2307.12224».GoalState`, `ProofState`, `ProofBuilderInstr`.
* `Papers.«arxiv-2307.12224».ProofBuilderStep`, `ProofBuilderRun`.
* `Papers.«arxiv-2307.12224».nonInductiveGenerate`.

## Main results

* `Papers.«arxiv-2307.12224».retainOrSkip_idempotent`: `:retain-or-skip` succeeds with no
  state change when all existing hypotheses are retained (`main.tex:1240-1243`).
* `Papers.«arxiv-2307.12224».proofBuilderStep_sound`, `proofBuilderRun_sound`,
  `proofBuilderRun_empty_sound`: soundness of proof-builder instruction sequences
  (`main.tex:1251-1253, 1262-1266`).
* `Papers.«arxiv-2307.12224».nonInductiveGenerate_succeeds`: every Phase-I-validated simple
  proof compiles to a closing proof-builder run.
-/

public section

namespace Papers.arxiv_2307_12224

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

section ProofBuilderMachine

variable {Atom : Type*} [DecidableEq Atom]

/-- A single proof-builder goal: a finite set of hypotheses and a conclusion
(`main.tex:1228-1229`), reusing `Cslib.Logic.PL.NaturalDeduction.Sequent`. -/
abbrev GoalState (Atom : Type*) := Sequent (Atom := Atom)

/-- Proof-builder state: a stack of open goals (`main.tex:1228-1230`). -/
abbrev ProofState (Atom : Type*) := List (GoalState Atom)

/-- Proof-builder instructions operating on the goal stack (`main.tex:1230-1266`). -/
inductive ProofBuilderInstr (Atom : Type*) where
  /-- `prove`: prove the top goal automatically in theory `T` (`main.tex:1232`). -/
  | prove (T : Set (Proposition Atom))
  /-- `:retain-or-skip`: keep only hypotheses in `keep`, succeeding even when all existing
  hypotheses are retained (`main.tex:1240-1243`). -/
  | retainOrSkip (keep : Ctx Atom)
  /-- Replace the top goal with a `min`-equivalent formula (exportation / context rewrite). -/
  | rewriteEquiv (target : Proposition Atom)
  /-- Promote exported hypotheses `hs` from `finiteAnd hs → G` into the top goal's context. -/
  | introHyps (hs : List (Proposition Atom))
  /-- Establish a derived context formula `d` under the current hypotheses and add it. -/
  | claim (d : Proposition Atom)
  /-- Close the top goal by ex falso when `⊥` is in the hypothesis context. -/
  | exFalso
  /-- Close the top goal directly when the conclusion already belongs to the context. -/
  | byAssumption
  /-- Prove each calculational step `s ∈ steps` under the current context and close the goal
  via `finiteAnd steps → G` in `min`. -/
  | applyStepChain (steps : List (Proposition Atom))

/-- Single-step operational semantics of the proof-builder goal-stack machine relative to
theory environment `env`. -/
inductive ProofBuilderStep (env : TheoryEnv Atom) :
    ProofState Atom → ProofBuilderInstr Atom → ProofState Atom → Prop where
  /-- Close top goal via `prove T` when `T ⊆ env.full`. -/
  | prove {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
      {rest : ProofState Atom}
      (hsub : T ⊆ env.full) (hder : DerivableIn (ND T) (Γ, A)) :
      ProofBuilderStep env ((Γ, A) :: rest) (.prove T) rest
  /-- `:retain-or-skip` intersects the top goal's hypotheses with `keep` (`main.tex:1240-1243`). -/
  | retainOrSkip {keep Γ : Ctx Atom} {A : Proposition Atom} {rest : ProofState Atom} :
      ProofBuilderStep env ((Γ, A) :: rest) (.retainOrSkip keep) ((Γ ∩ keep, A) :: rest)
  /-- Rewrite top goal to a `min`-equivalent target formula. -/
  | rewriteEquiv {Γ : Ctx Atom} {A target : Proposition Atom} {rest : ProofState Atom}
      (heqv : NaturalDeduction.Equiv env.minRules target A) :
      ProofBuilderStep env ((Γ, A) :: rest) (.rewriteEquiv target) ((Γ, target) :: rest)
  /-- Introduce hypotheses from `finiteAnd hs → G` into the top goal's context. -/
  | introHyps {Γ : Ctx Atom} {hs : List (Proposition Atom)} {G : Proposition Atom}
      {rest : ProofState Atom} :
      ProofBuilderStep env ((Γ, Proposition.imp (finiteAnd hs) G) :: rest)
        (.introHyps hs) ((Γ ∪ hs.toFinset, G) :: rest)
  /-- Claim derived context item `d` provable from `Γ` in `env.full` and insert into `Γ`. -/
  | claim {Γ : Ctx Atom} {d G : Proposition Atom} {rest : ProofState Atom}
      (hd : DerivableIn (ND env.full) (Γ, d)) :
      ProofBuilderStep env ((Γ, G) :: rest) (.claim d) ((insert d Γ, G) :: rest)
  /-- Close top goal from `⊥ ∈ Γ`. -/
  | exFalso {Γ : Ctx Atom} {G : Proposition Atom} {rest : ProofState Atom}
      (hbot : (⊥ : Proposition Atom) ∈ Γ) :
      ProofBuilderStep env ((Γ, G) :: rest) .exFalso rest
  /-- Close top goal from `G ∈ Γ`. -/
  | byAssumption {Γ : Ctx Atom} {G : Proposition Atom} {rest : ProofState Atom}
      (hmem : G ∈ Γ) :
      ProofBuilderStep env ((Γ, G) :: rest) .byAssumption rest
  /-- Close top goal by proving each step in `steps` from `Γ` in `env.full` and applying
  `finiteAnd steps → G` in `env.minRules`. -/
  | applyStepChain {Γ : Ctx Atom} {steps : List (Proposition Atom)} {G : Proposition Atom}
      {rest : ProofState Atom}
      (hsteps : ∀ s ∈ steps, DerivableIn (ND env.full) (Γ, s))
      (hfinal : DerivableIn (ND₁ env.minRules) (Proposition.imp (finiteAnd steps) G)) :
      ProofBuilderStep env ((Γ, G) :: rest) (.applyStepChain steps) rest

/-- Multi-step execution of a list of proof-builder instructions. -/
inductive ProofBuilderRun (env : TheoryEnv Atom) :
    ProofState Atom → List (ProofBuilderInstr Atom) → ProofState Atom → Prop where
  /-- Zero instructions leave the goal stack unchanged. -/
  | nil (s : ProofState Atom) : ProofBuilderRun env s [] s
  /-- Execute one instruction followed by the remaining instruction sequence. -/
  | cons {s₁ s₂ s₃ : ProofState Atom} {instr : ProofBuilderInstr Atom}
      {rest : List (ProofBuilderInstr Atom)}
      (hstep : ProofBuilderStep env s₁ instr s₂)
      (hrun : ProofBuilderRun env s₂ rest s₃) :
      ProofBuilderRun env s₁ (instr :: rest) s₃

/-- Composition of two consecutive proof-builder runs. -/
theorem ProofBuilderRun.append {env : TheoryEnv Atom}
    {s₁ s₂ s₃ : ProofState Atom} {i₁ i₂ : List (ProofBuilderInstr Atom)}
    (h₁ : ProofBuilderRun env s₁ i₁ s₂) (h₂ : ProofBuilderRun env s₂ i₂ s₃) :
    ProofBuilderRun env s₁ (i₁ ++ i₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact ProofBuilderRun.cons hstep (ih h₂)

/-- Specification of `:retain-or-skip` (`main.tex:1240-1243`): when all existing hypotheses
are retained (`Γ ⊆ keep`), the instruction succeeds while leaving the goal stack unchanged. -/
theorem retainOrSkip_idempotent (env : TheoryEnv Atom) {Γ keep : Ctx Atom}
    {A : Proposition Atom} {rest : ProofState Atom} (hsub : Γ ⊆ keep) :
    ProofBuilderStep env ((Γ, A) :: rest) (.retainOrSkip keep) ((Γ, A) :: rest) := by
  have hEq : Γ ∩ keep = Γ := Finset.inter_eq_left.mpr hsub
  have hstep : ProofBuilderStep env ((Γ, A) :: rest) (.retainOrSkip keep)
      ((Γ ∩ keep, A) :: rest) := ProofBuilderStep.retainOrSkip
  rwa [hEq] at hstep

/-- Convert a list-conjunction implication in `ND₁ T` into a context sequent on `hs.toFinset`. -/
theorem derivableIn_toFinset_of_imp_finiteAnd {T : Set (Proposition Atom)}
    {hs : List (Proposition Atom)} {A : Proposition Atom}
    (h : DerivableIn (ND₁ T) (Proposition.imp (finiteAnd hs) A)) :
    DerivableIn (ND T) (hs.toFinset, A) := by
  have hconj : DerivableIn (ND T) (hs.toFinset, finiteAnd hs) := by
    apply derivableIn_finiteAnd_of_forall
    intro p hp
    exact derivableIn_ass (List.mem_toFinset.mpr hp)
  have himp : DerivableIn (ND T) (hs.toFinset, Proposition.imp (finiteAnd hs) A) :=
    derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp h)
      (Finset.empty_subset _)
  exact derivableIn_impE himp hconj

/-- Convert a context sequent on `Γ ∪ hs.toFinset` back into `Γ ⊢ finiteAnd hs → G`. -/
theorem derivableIn_imp_finiteAnd_of_union_toFinset {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {hs : List (Proposition Atom)} {G : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ∪ hs.toFinset, G)) :
    DerivableIn (ND T) (Γ, Proposition.imp (finiteAnd hs) G) := by
  apply derivableIn_impI
  have hsub : ∀ p ∈ hs.toFinset, DerivableIn (ND T) (insert (finiteAnd hs) Γ, p) := by
    intro p hp
    exact derivableIn_mem_of_finiteAnd
      (derivableIn_ass (Finset.mem_insert_self _ _)) (List.mem_toFinset.mp hp)
  have hweak : DerivableIn (ND T) ((insert (finiteAnd hs) Γ) ∪ hs.toFinset, G) := by
    refine derivableIn_weaken_ctx h ?_
    intro x hx
    rcases Finset.mem_union.mp hx with hxΓ | hxhs
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxΓ)
    · exact Finset.mem_union_right _ hxhs
  exact derivableIn_cut_away hsub hweak

/-- Single-step soundness of the proof-builder: if `s₁ ⟶ s₂` and every goal in `s₂` is
derivable in `env.full`, then every goal in `s₁` is derivable in `env.full`. -/
theorem proofBuilderStep_sound {env : TheoryEnv Atom} {s₁ s₂ : ProofState Atom}
    {instr : ProofBuilderInstr Atom}
    (hstep : ProofBuilderStep env s₁ instr s₂)
    (hs₂ : ∀ g ∈ s₂, DerivableIn (ND env.full) g) :
    ∀ g ∈ s₁, DerivableIn (ND env.full) g := by
  cases hstep with
  | prove hsub hder =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · exact derivableIn_weaken_ax hder hsub
    · exact hs₂ g hrest
  | retainOrSkip =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · exact derivableIn_weaken_ctx (hs₂ _ (List.mem_cons_self ..)) Finset.inter_subset_left
    · exact hs₂ g (List.mem_cons_of_mem _ hrest)
  | @rewriteEquiv Γ A target rest heqv =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · have ht : DerivableIn (ND env.full) (Γ, target) := hs₂ _ (List.mem_cons_self ..)
      have heqvFull := equiv_weaken_ax env.min_subset_full heqv
      have himp : DerivableIn (ND env.full) (Γ, Proposition.imp target A) :=
        derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp
            (derivableIn₁_imp_of_singleton heqvFull.mp))
          (Finset.empty_subset Γ)
      exact derivableIn_impE himp ht
    · exact hs₂ g (List.mem_cons_of_mem _ hrest)
  | introHyps =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · exact derivableIn_imp_finiteAnd_of_union_toFinset (hs₂ _ (List.mem_cons_self ..))
    · exact hs₂ g (List.mem_cons_of_mem _ hrest)
  | claim hd =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · have htop := hs₂ _ (List.mem_cons_self ..)
      have hcut := derivableIn_cut hd htop
      rwa [Finset.union_idempotent] at hcut
    · exact hs₂ g (List.mem_cons_of_mem _ hrest)
  | exFalso hbot =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · exact derivableIn_efq _ (derivableIn_ass hbot)
    · exact hs₂ g hrest
  | byAssumption hmem =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · exact derivableIn_ass hmem
    · exact hs₂ g hrest
  | @applyStepChain Γ steps G rest hsteps hfinal =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · have hconj : DerivableIn (ND env.full) (Γ, finiteAnd steps) :=
        derivableIn_finiteAnd_of_forall hsteps
      have hfinalFull : DerivableIn (ND env.full) (Γ, Proposition.imp (finiteAnd steps) G) :=
        derivableIn_weaken_ctx
          (derivableIn_weaken_ax
            (derivableIn_nd₁_iff_derivableIn_nd_empty.mp hfinal) env.min_subset_full)
          (Finset.empty_subset Γ)
      exact derivableIn_impE hfinalFull hconj
    · exact hs₂ g hrest

/-- Multi-step soundness of proof-builder execution. -/
theorem proofBuilderRun_sound {env : TheoryEnv Atom} {s₁ s₂ : ProofState Atom}
    {instrs : List (ProofBuilderInstr Atom)}
    (hrun : ProofBuilderRun env s₁ instrs s₂)
    (hs₂ : ∀ g ∈ s₂, DerivableIn (ND env.full) g) :
    ∀ g ∈ s₁, DerivableIn (ND env.full) g := by
  induction hrun with
  | nil _ => exact hs₂
  | cons hstep _ ih => exact proofBuilderStep_sound hstep (ih hs₂)

/-- Main Phase II soundness theorem (`main.tex:1251-1253, 1262-1266`):
any proof-builder instruction sequence reducing `[(∅, S)]` to the empty goal stack `[]`
acts as a sound witness for `DerivableIn (ND₁ env.full) S` and semantic validity in every
Boolean model of `env.full`. -/
theorem proofBuilderRun_empty_sound {env : TheoryEnv Atom} {S : Proposition Atom}
    {instrs : List (ProofBuilderInstr Atom)}
    (hrun : ProofBuilderRun env [(∅, S)] instrs []) :
    DerivableIn (ND₁ env.full) S ∧
      ∀ v : Atom → Bool, SatisfiesTheory v env.full → evalProp v S = true := by
  have hEmpty : DerivableIn (ND env.full) ((∅ : Ctx Atom), S) :=
    proofBuilderRun_sound hrun (fun _ h ↦ nomatch h) (∅, S) (List.mem_cons_self ..)
  have hder : DerivableIn (ND₁ env.full) S :=
    derivableIn_nd₁_iff_derivableIn_nd_empty.mpr hEmpty
  exact ⟨hder, fun v hv ↦ evalProp_of_derivableIn₁ hder hv⟩

end ProofBuilderMachine

section PhaseIIGeneration

variable {Pred Rel Term Name FnName AxName Subst : Type*}

/-- Phase II instruction generator `NonInductiveGenerate` (`main.tex:144, 1248-1266`):
translates a simple calculational proof into a sequence of ACL2 proof-builder instructions
mirroring exportation, context introduction, derived context claims, and closing step. -/
def nonInductiveGenerate [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    (p : SimpleProof Pred Rel Term Name FnName AxName Subst) :
    List (ProofBuilderInstr (CalcAtom Pred Rel Term)) :=
  [ .rewriteEquiv (effectiveExportation p),
    .rewriteEquiv (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p)),
    .introHyps (ctxFormulas p) ] ++
  (p.derivedContext.map (fun item ↦ ProofBuilderInstr.claim item.formula)) ++
  (if p.derivedContext.any (fun item ↦ decide (item.formula = ⊥)) then
    [.exFalso]
   else if p.derivedContext.any (fun item ↦ decide (item.formula = effectiveGoal p)) then
    [.byAssumption]
   else
    [.applyStepChain (p.steps.map CalcStep.toFormula)])

/-- Helper: executing the `claim` instructions generated from a Phase-I-checked derived
context transitions `[(ctx.toFinset, G)]` to `[((applyDtxCtx ctx dtxs).toFinset, G)]`. -/
private theorem derivedContext_claims_run
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {ctx : List (Proposition (CalcAtom Pred Rel Term))}
    {dtxs : List (DtxItem (CalcAtom Pred Rel Term) Name FnName AxName Subst)}
    {G : Proposition (CalcAtom Pred Rel Term)}
    (hdtx : CheckDerivedContext env lk gcfg ctx dtxs) :
    ProofBuilderRun env [(ctx.toFinset, G)]
      (dtxs.map (fun item ↦ ProofBuilderInstr.claim item.formula))
      [((applyDtxCtx ctx dtxs).toFinset, G)] := by
  induction dtxs generalizing lk ctx with
  | nil =>
    rw [applyDtxCtx_nil]
    exact ProofBuilderRun.nil [(ctx.toFinset, G)]
  | cons item rest ih =>
    rw [checkDerivedContext_cons_iff] at hdtx
    rcases hdtx with ⟨hstep, hrest⟩
    have hd : DerivableIn (ND env.full) (ctx.toFinset, item.formula) :=
      derivableIn_toFinset_of_imp_finiteAnd
        (derivableIn₁_imp_of_propIff_top (checkProofStep_sound hstep))
    have hcons : (item.formula :: ctx).toFinset = insert item.formula ctx.toFinset :=
      List.toFinset_cons
    have hrunRest := ih hrest
    rw [hcons] at hrunRest
    rw [applyDtxCtx_cons]
    exact ProofBuilderRun.cons (ProofBuilderStep.claim hd) hrunRest

/-- Completeness of Phase II instruction generation (`main.tex:1248-1266`): every simple
proof passing Phase I (`CheckNonInductiveProof`) with trivial contract completion compiles
via `nonInductiveGenerate` to a proof-builder instruction sequence reducing `[(∅, S)]`
to `[]`. -/
theorem nonInductiveGenerate_succeeds
    [DecidableEq Pred] [DecidableEq Rel] [DecidableEq Term]
    {env : TheoryEnv (CalcAtom Pred Rel Term)}
    {lk : HintLookup (CalcAtom Pred Rel Term) Name FnName AxName Subst}
    {gcfg : GuardSpec (CalcAtom Pred Rel Term)}
    {p : SimpleProof Pred Rel Term Name FnName AxName Subst}
    (hchk : CheckNonInductiveProof env lk gcfg p)
    (htrivial : NaturalDeduction.Equiv env.minRules
      (effectiveCompleted p) (effectiveExportation p)) :
    ProofBuilderRun env [(∅, p.statement)] (nonInductiveGenerate p) [] := by
  have hexpEquiv : NaturalDeduction.Equiv env.minRules (effectiveExportation p) p.statement := by
    cases hE : p.exportation with
    | none =>
      rw [effectiveExportation_none p hE]
    | some E =>
      rw [effectiveExportation_some p hE]
      exact hchk.export_equiv E hE
  have hctxEquiv : NaturalDeduction.Equiv env.minRules
      (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p))
      (effectiveExportation p) :=
    NaturalDeduction.Equiv.trans hchk.context_equiv htrivial
  have hprefix : ProofBuilderRun env [(∅, p.statement)]
      [ .rewriteEquiv (effectiveExportation p),
        .rewriteEquiv (Proposition.imp (finiteAnd (ctxFormulas p)) (effectiveGoal p)),
        .introHyps (ctxFormulas p) ]
      [((ctxFormulas p).toFinset, effectiveGoal p)] := by
    refine ProofBuilderRun.cons (ProofBuilderStep.rewriteEquiv hexpEquiv) ?_
    refine ProofBuilderRun.cons (ProofBuilderStep.rewriteEquiv hctxEquiv) ?_
    have hunion : (∅ : Ctx (CalcAtom Pred Rel Term)) ∪ (ctxFormulas p).toFinset =
        (ctxFormulas p).toFinset := Finset.empty_union _
    rw [← hunion]
    exact ProofBuilderRun.cons ProofBuilderStep.introHyps (ProofBuilderRun.nil _)
  have hclaims := derivedContext_claims_run (G := effectiveGoal p) hchk.derived_ok
  have hclose :
      ProofBuilderRun env
        [((applyDtxCtx (ctxFormulas p) p.derivedContext).toFinset, effectiveGoal p)]
        (if p.derivedContext.any (fun item ↦ decide (item.formula = ⊥)) then
          [.exFalso]
         else if p.derivedContext.any (fun item ↦ decide (item.formula = effectiveGoal p)) then
          [.byAssumption]
         else
          [.applyStepChain (p.steps.map CalcStep.toFormula)])
        [] := by
    by_cases hbot : p.derivedContext.any (fun item ↦ decide (item.formula = ⊥)) = true
    · simp only [hbot, ↓reduceIte]
      rw [List.any_eq_true] at hbot
      rcases hbot with ⟨item, hmem, hdec⟩
      have heq : item.formula = ⊥ := of_decide_eq_true hdec
      have hmemFin : (⊥ : Proposition (CalcAtom Pred Rel Term)) ∈
          (applyDtxCtx (ctxFormulas p) p.derivedContext).toFinset := by
        rw [List.mem_toFinset, ← heq]
        exact mem_applyDtxCtx_of_mem_dtxs hmem
      exact ProofBuilderRun.cons (ProofBuilderStep.exFalso hmemFin) (ProofBuilderRun.nil _)
    · by_cases hgoal :
        p.derivedContext.any (fun item ↦ decide (item.formula = effectiveGoal p)) = true
      · simp only [hbot, hgoal, ↓reduceIte]
        rw [List.any_eq_true] at hgoal
        rcases hgoal with ⟨item, hmem, hdec⟩
        have heq : item.formula = effectiveGoal p := of_decide_eq_true hdec
        have hmemFin : effectiveGoal p ∈
            (applyDtxCtx (ctxFormulas p) p.derivedContext).toFinset := by
          rw [List.mem_toFinset, ← heq]
          exact mem_applyDtxCtx_of_mem_dtxs hmem
        exact ProofBuilderRun.cons (ProofBuilderStep.byAssumption hmemFin) (ProofBuilderRun.nil _)
      · simp only [hbot, hgoal, Bool.false_eq_true, ↓reduceIte]
        rcases hchk.body_ok with ⟨item, hmem, heq⟩ | ⟨item, hmem, heq⟩ | ⟨_, hsteps, hfinal⟩
        · exact False.elim (hbot (List.any_eq_true.mpr ⟨item, hmem, decide_eq_true heq⟩))
        · exact False.elim (hgoal (List.any_eq_true.mpr ⟨item, hmem, decide_eq_true heq⟩))
        · have hall : ∀ s ∈ p.steps.map CalcStep.toFormula,
              DerivableIn (ND env.full)
                ((applyDtxCtx (ctxFormulas p) p.derivedContext).toFinset, s) := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨st, hst, rfl⟩
            exact derivableIn_toFinset_of_imp_finiteAnd (checkProofStep_sound (hsteps st hst))
          exact ProofBuilderRun.cons (ProofBuilderStep.applyStepChain hall hfinal)
            (ProofBuilderRun.nil _)
  unfold nonInductiveGenerate
  exact (hprefix.append hclaims).append hclose

end PhaseIIGeneration

end Papers.arxiv_2307_12224
