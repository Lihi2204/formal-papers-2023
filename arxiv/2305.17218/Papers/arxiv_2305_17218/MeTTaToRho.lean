module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.CommitProtocolBisim
public import Papers.arxiv_2305_17218.MeTTaSemantics
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Compilation from MeTTa to the ρ-Calculus and Theorem 1

This module instantiates the generic commit-protocol bisimulation machinery of
`CommitProtocol.lean` and `CommitProtocolBisim.lean` for MeTTa (§7.1–§7.2 of `arXiv:2305.17218`),
yielding **Theorem 1 (`MeTTa2rho correctness`, `main.tex:884-888`)**:
`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`.

We also include three concrete counterexample theorems proving that the literal unpatched §7.1.2
formulas (omitting `o!(⟦()⟧)` in `AddAtom1`, omitting the `Output` rule, and passing the stale
state `S` in `Query`'s recursive call) each violate Theorem 1's equivalence, documenting the
exact repairs recorded in `README.md` (`## Formalization Notes`).

## Main definitions

- `MeTTaChan`: the five ρ-calculus channels `i`, `k`, `w`, `o`, and private `s`.
- `mettaProtocolSpec`: instantiation of `ProtocolSpec` for MeTTa.
- `compileMeTTaConfig`, `compileMeTTaEval`, `compileMeTTa`: `⟦S⟧_C`, `⟦S⟧_E`, and
  `⟦S⟧_M = ⟦S⟧_C | call S`.
- `mettaRhoBarbedSystem`: target ρ-calculus barbed system observing `i`, `w`, `o` barbs.

## Main results

- `metta_weakBarbedBisimilar_compile`: `S ≈̇ ⟦S⟧_M` for every MeTTa state `S`.
- `metta2rho_correctness`: Theorem 1 (`main.tex:884-888`),
  `S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`.
- `literal_addAtom1_omits_output_refutes_thm1`, `literal_no_output_rule_refutes_thm1`, and
  `literal_stale_query_state_refutes_thm1`: refutations of Theorem 1 under literal unpatched
  §7.1.2 clauses.
-/

public section

namespace Papers.arxiv_2305_17218

/-- ρ-calculus channel names used by the MeTTa compiler (§7.1): the four register channels
`i`, `k`, `w`, `o`, plus the private synchronization channel `s` used inside `new s`. -/
inductive MeTTaChan : Type where
  | inReg : MeTTaChan
  | kbReg : MeTTaChan
  | workReg : MeTTaChan
  | outReg : MeTTaChan
  | sync : MeTTaChan
  deriving DecidableEq

/-- Public register channels of a compiled MeTTa space (all channels except `sync`). -/
@[expose]
def mettaNonSyncChans : Finset MeTTaChan :=
  {.inReg, .kbReg, .workReg, .outReg}

/-- Multiset of `(channel, term)` output messages representing the compiled space configuration
`⟦⟨i, k, w, o⟩⟧_C` (§7.1.1, `main.tex:836-839`). -/
@[expose]
def mettaConfigMset (S : MeTTaState) : Multiset (MeTTaChan × Term) :=
  S.i.map (.inReg, ·) + S.k.map (.kbReg, ·) + S.w.map (.workReg, ·) + S.o.map (.outReg, ·)

/-- Embedding of MeTTa observable barbs (§5, §7.2 `main.tex:892`) into `(channel, term)` pairs. -/
@[expose]
def mettaBarbToSend : MeTTaBarb → MeTTaChan × Term
  | .inReg t => (.inReg, t)
  | .workReg t => (.workReg, t)
  | .outReg t => (.outReg, t)

/-- Translation of a `MeTTaAction` into a `ProtocolAction` (`useIte := false`). -/
@[expose]
def mettaActionToProtocol (act : MeTTaAction) : ProtocolAction MeTTaChan Term MeTTaState where
  guard := [(match act.trigReg with | .inReg => .inReg | .workReg => .workReg, act.trigTerm)]
  useIte := false
  iteSends := []
  iteElse := .nil
  kbReads := act.kbReads
  kbDels := act.kbDels
  finalSends := act.kbAdds.map (.kbReg, ·) ++ act.outAdds.map (.outReg, ·)
  target := act.target

/-- `ProtocolSpec` instance for MeTTa (§7.1–§7.2). -/
noncomputable def mettaProtocolSpec :
    ProtocolSpec MeTTaChan Term MeTTaState MeTTaBarb where
  srcSys := mettaBarbedSystem
  kbReg := .kbReg
  workReg := .workReg
  sync := .sync
  nonSyncChans := mettaNonSyncChans
  kbReg_mem := by simp [mettaNonSyncChans]
  workReg_mem := by simp [mettaNonSyncChans]
  sync_not_mem := by simp [mettaNonSyncChans]
  configMset := mettaConfigMset
  config_mem_nonSync := by
    intro S e he
    simp only [mettaConfigMset, Multiset.mem_add, Multiset.mem_map] at he
    rcases he with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      simp [mettaNonSyncChans]
  barbToSend := mettaBarbToSend
  barb_ne_kbReg := by
    intro μ; cases μ <;> simp [mettaBarbToSend]
  barb_mem_nonSync := by
    intro μ; cases μ <;> simp [mettaBarbToSend, mettaNonSyncChans]
  barb_iff_mem_config := by
    intro S μ
    cases μ with
    | inReg t =>
        simp [mettaBarbToSend, mettaConfigMset]
    | workReg t =>
        simp [mettaBarbToSend, mettaConfigMset]
    | outReg t =>
        simp [mettaBarbToSend, mettaConfigMset]
  actions := fun S ↦ (enabledActionsList S).map mettaActionToProtocol
  step_iff_exists_action := by
    intro S S'
    rw [show mettaBarbedSystem.Step S S' ↔ MeTTaStep S S' from Iff.rfl,
      mettaStep_iff_exists_enabledAction]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mettaActionToProtocol a,
        List.mem_map.mpr ⟨a, mem_enabledActionsList_iff.mpr ha, rfl⟩, rfl⟩
    · rintro ⟨act, hmem, htar⟩
      rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
      exact ⟨a, mem_enabledActionsList_iff.mp ha, htar⟩
  action_spec := by
    intro S act hmem
    rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
    have hen : EnabledAction S a := mem_enabledActionsList_iff.mp ha
    have hacc := hen.accounting
    refine ⟨?_, fun _ ↦ rfl, by simp [mettaActionToProtocol], trivial,
      by simp [mettaActionToProtocol], ?_, ?_⟩
    · intro e he
      simp only [mettaActionToProtocol, List.mem_singleton] at he
      subst he
      cases a.trigReg <;> simp [mettaNonSyncChans]
    · intro e he
      simp only [mettaActionToProtocol, List.mem_append, List.mem_map] at he
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [mettaNonSyncChans]
    · rcases hacc with ⟨hiw, ho, kRem, hkS, hkT⟩
      cases hreg : a.trigReg with
      | inReg =>
          rw [hreg] at hiw
          rcases hiw with ⟨hiS, hwT⟩
          refine ⟨a.target.i.map (.inReg, ·) + kRem.map (.kbReg, ·) +
              S.w.map (.workReg, ·) + S.o.map (.outReg, ·), ?_, ?_⟩
          · simp only [mettaConfigMset, mettaActionToProtocol, hreg, hiS, hkS, Multiset.map_add,
              Multiset.map_singleton, Multiset.map_coe, List.map_map, Function.comp_def,
              Multiset.coe_singleton]
            ac_rfl
          · simp only [mettaConfigMset, mettaActionToProtocol, hkT, hwT, ho, Multiset.map_add,
              Multiset.map_coe, List.map_map, Function.comp_def, Multiset.coe_nil, zero_add,
              ← Multiset.coe_add]
            ac_rfl
      | workReg =>
          rw [hreg] at hiw
          rcases hiw with ⟨hiT, wRem, hwS, hwT⟩
          refine ⟨S.i.map (.inReg, ·) + kRem.map (.kbReg, ·) +
              wRem.map (.workReg, ·) + S.o.map (.outReg, ·), ?_, ?_⟩
          · simp only [mettaConfigMset, mettaActionToProtocol, hreg, hwS, hkS, Multiset.map_add,
              Multiset.map_singleton, Multiset.map_coe, List.map_map, Function.comp_def,
              Multiset.coe_singleton]
            ac_rfl
          · simp only [mettaConfigMset, mettaActionToProtocol, hiT, hkT, hwT, ho, Multiset.map_add,
              Multiset.map_coe, List.map_map, Function.comp_def, Multiset.coe_nil, zero_add,
              ← Multiset.coe_add]
            ac_rfl

/-- Compiled MeTTa space configuration `⟦S⟧_C` (§7.1.1). -/
@[expose]
noncomputable def compileMeTTaConfig (S : MeTTaState) :
    RhoProc MeTTaChan Term MeTTaState :=
  mettaProtocolSpec.compileConfig S

/-- Compiled MeTTa space evaluator `⟦S⟧_E = Σ_r ⟦S⟧_r` (§7.1.2, repaired). -/
@[expose]
noncomputable def compileMeTTaEval (S : MeTTaState) :
    RhoProc MeTTaChan Term MeTTaState :=
  mettaProtocolSpec.compileDefs S

/-- Full MeTTa-to-ρ-calculus compilation `⟦S⟧_M = ⟦S⟧_C | call S` (§7.1, `main.tex:827`). -/
@[expose]
noncomputable def compileMeTTa (S : MeTTaState) :
    RhoProc MeTTaChan Term MeTTaState :=
  mettaProtocolSpec.compileState S

/-- Target ρ-calculus barbed reduction system for compiled MeTTa states, observing barbs on
`i`, `w`, `o` (§7.2, `main.tex:892`). -/
@[expose]
noncomputable def mettaRhoBarbedSystem :
    BarbedSystem (RhoProc MeTTaChan Term MeTTaState) MeTTaBarb :=
  mettaProtocolSpec.targetSys

/-- Bridging weak barbed bisimulation: every MeTTa state `S` is weakly barbed bisimilar to its
compiled ρ-calculus process `⟦S⟧_M`. -/
theorem metta_weakBarbedBisimilar_compile (S : MeTTaState) :
    WeakBarbedBisimilar mettaBarbedSystem mettaRhoBarbedSystem S (compileMeTTa S) :=
  mettaProtocolSpec.weakBarbedBisimilar_compile S

/-- **Theorem 1 (`MeTTa2rho correctness`, `main.tex:884-888`)**: two MeTTa states `S₁` and `S₂`
are weakly barbed bisimilar if and only if their ρ-calculus compilations `⟦S₁⟧_M` and `⟦S₂⟧_M`
are weakly barbed bisimilar. -/
theorem metta2rho_correctness (S₁ S₂ : MeTTaState) :
    HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ↔
      HomWeakBarbedBisimilar mettaRhoBarbedSystem (compileMeTTa S₁) (compileMeTTa S₂) :=
  mettaProtocolSpec.correctness S₁ S₂

/-!
## Refutations of Theorem 1 under Literal Unpatched §7.1.2 Clauses

Below we establish that three concrete omissions/slips in the literal LaTeX formulas of §7.1.2
(`main.tex:844-881`) each falsify Theorem 1 (`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`):
1. `AddAtom1` (`main.tex:866-867`) omits `o!(⟦()⟧)`.
2. The `Output` rule (`main.tex:682`) has no branch in §7.1.2 (`main.tex:844-881`).
3. `Query` (`main.tex:850`) calls `⟦⟨i, k, w, o⟩⟧_E` with the stale state `S` instead of `S'`.
-/

section LiteralCounterexamples

/-- Channel monotonicity along multi-step ρ-calculus reductions: if `ClosedDefs defs callFree`
holds and `c ∉ freeChans callFree P`, then `P` cannot exhibit a weak barb on channel `c`. -/
theorem not_weakBarb_of_not_mem_freeChans {Chan Z ProcId Barb : Type*} [DecidableEq Chan]
    {defs : ProcId → RhoProc Chan Z ProcId} {callFree : ProcId → Finset Chan}
    {barbChan : Barb → Chan × RhoProc Chan Z ProcId}
    (hclosed : RhoProc.ClosedDefs defs callFree)
    {P : RhoProc Chan Z ProcId} {μ : Barb}
    (hnot : (barbChan μ).1 ∉ RhoProc.freeChans callFree P) :
    ¬ (RhoProc.rhoBarbedSystem defs callFree barbChan).WeakBarb P μ := by
  rintro ⟨Q, hws, hbarb⟩
  have hsub : RhoProc.freeChans callFree Q ⊆ RhoProc.freeChans callFree P := by
    clear hbarb
    induction hws with
    | refl => exact Finset.Subset.refl _
    | tail _ hstep ih =>
        exact Finset.Subset.trans (RhoProc.freeChans_subset_of_step hclosed hstep) ih
  have hexp : ((barbChan μ).1, (barbChan μ).2) ∈ RhoProc.exposedSends callFree Q :=
    RhoProc.rhoBarb_iff_mem_exposedSends.mp hbarb
  have hmemQ : (barbChan μ).1 ∈ RhoProc.freeChans callFree Q :=
    RhoProc.freeChans_subset_of_mem_exposedSends hexp (by simp)
  exact hnot (hsub hmemQ)

private theorem not_mettaStep_of_empty_iw {S S' : MeTTaState}
    (hi : S.i = 0) (hw : S.w = 0) (hst : MeTTaStep S S') : False := by
  rcases (mettaStep_iff_exists_enabledAction S S').mp hst with ⟨act, hact, _⟩
  have hacc := hact.accounting.1
  cases hreg : act.trigReg with
  | inReg =>
      rw [hreg, hi] at hacc
      have hc := congrArg Multiset.card hacc.1
      simp at hc
  | workReg =>
      rw [hreg, hw] at hacc
      rcases hacc.2 with ⟨wRem, hwEq, _⟩
      have hc := congrArg Multiset.card hwEq
      simp at hc

private theorem exposedSends_compileMeTTaConfig (callFree : MeTTaState → Finset MeTTaChan)
    (S : MeTTaState) :
    RhoProc.exposedSends callFree (compileMeTTaConfig S) =
      (mettaConfigMset S).map fun e ↦ (e.1, .ground e.2) := by
  have hno1 : RhoProc.NoDeepOtherNew callFree .sync (compileMeTTaConfig S) := by
    refine (RhoProc.noOtherNew_parOfMultiset _ fun a ha ↦ ?_).toNoDeepOtherNew
    rcases Protocol.mem_sendsMset_iff.mp ha with ⟨e, _, rfl⟩
    trivial
  have hno2 : RhoProc.NoDeepOtherNew callFree .sync
      (Protocol.groundParSends (mettaConfigMset S).toList) :=
    (Protocol.noOtherNew_groundParSends MeTTaChan.sync _).toNoDeepOtherNew
  have hv1 : RhoProc.scopeView callFree .sync (compileMeTTaConfig S) =
      (Protocol.sendsMset (mettaConfigMset S), 0) :=
    RhoProc.scopeView_parOfMultiset_atomic callFree .sync _ fun a ha ↦ by
      rcases Protocol.mem_sendsMset_iff.mp ha with ⟨e, _, rfl⟩
      trivial
  have hv2 : RhoProc.scopeView callFree .sync
      (Protocol.groundParSends (mettaConfigMset S).toList) =
      (Protocol.sendsMset (mettaConfigMset S), 0) := by
    rw [Protocol.scopeView_groundParSends, Multiset.coe_toList]
  have hcong : RhoProc.RhoCong callFree (compileMeTTaConfig S)
      (Protocol.groundParSends (mettaConfigMset S).toList) :=
    RhoProc.cong_of_scopeView_eq hno1 hno2 (hv1.trans hv2.symm)
  rw [RhoProc.exposedSends_of_cong hcong, Protocol.exposedSends_groundParSends,
    ← Multiset.map_coe, Multiset.coe_toList]

private theorem freeChans_compileMeTTaConfig_subset (callFree : MeTTaState → Finset MeTTaChan)
    (S : MeTTaState) {c : MeTTaChan}
    (hc : c ∈ RhoProc.freeChans callFree (compileMeTTaConfig S)) :
    ∃ e ∈ mettaConfigMset S, c = e.1 := by
  have hno : RhoProc.NoDeepOtherNew callFree c (compileMeTTaConfig S) := by
    refine (RhoProc.noOtherNew_parOfMultiset _ fun a ha ↦ ?_).toNoDeepOtherNew
    rcases Protocol.mem_sendsMset_iff.mp ha with ⟨e, _, rfl⟩
    trivial
  have hv : RhoProc.scopeView callFree c (compileMeTTaConfig S) =
      (Protocol.sendsMset (mettaConfigMset S), 0) :=
    RhoProc.scopeView_parOfMultiset_atomic callFree c _ fun a ha ↦ by
      rcases Protocol.mem_sendsMset_iff.mp ha with ⟨e, _, rfl⟩
      trivial
  rcases (RhoProc.mem_freeChans_sync_iff_scopeView hno).mp hc with ⟨a, ha, hca⟩
  rw [hv] at ha
  rcases Protocol.mem_sendsMset_iff.mp ha with ⟨e, he, rfl⟩
  simp only [Protocol.freeChans_sendGround, Finset.mem_singleton] at hca
  exact ⟨e, he, hca⟩

private theorem metta_weakBisim_one_step_out {S₁ S₂ S₁' S₂' : MeTTaState} {u : Term}
    (hstep1 : mettaBarbedSystem.Step S₁ S₁') (hstep2 : mettaBarbedSystem.Step S₂ S₂')
    (hdet1 : ∀ T, MeTTaStep S₁ T → T = S₁') (hdet2 : ∀ T, MeTTaStep S₂ T → T = S₂')
    (hstuck1 : S₁'.i = 0 ∧ S₁'.w = 0) (hstuck2 : S₂'.i = 0 ∧ S₂'.w = 0)
    (hi : S₂.i = S₁.i) (hw : S₂.w = S₁.w) (ho1 : S₁.o = 0) (ho2 : S₂.o = {u})
    (ho1' : S₁'.o = {u}) (ho2' : S₂'.o = {u} + {u}) :
    HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ := by
  refine ⟨fun x y ↦ (x = S₁ ∧ y = S₂) ∨ (x = S₁' ∧ y = S₂'), Or.inl ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y hR μ hμ
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_inReg] at hμ
          exact ⟨S₂, mettaBarbedSystem.weakStep_refl _, by simp [hi, hμ]⟩
      | workReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_workReg] at hμ
          exact ⟨S₂, mettaBarbedSystem.weakStep_refl _, by simp [hw, hμ]⟩
      | outReg t => simp [ho1] at hμ
    · rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg t => simp [hstuck1.1] at hμ
      | workReg t => simp [hstuck1.2] at hμ
      | outReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, ho1',
            Multiset.mem_singleton] at hμ
          subst hμ
          exact ⟨S₂', mettaBarbedSystem.weakStep_refl _, by simp [ho2']⟩
  · intro x y hR μ hμ
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_inReg, hi] at hμ
          exact ⟨S₁, mettaBarbedSystem.weakStep_refl _, by simp [hμ]⟩
      | workReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_workReg, hw] at hμ
          exact ⟨S₁, mettaBarbedSystem.weakStep_refl _, by simp [hμ]⟩
      | outReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, ho2,
            Multiset.mem_singleton] at hμ
          subst hμ
          exact ⟨S₁', BarbedSystem.weakStep_single hstep1, by simp [ho1']⟩
    · rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg t => simp [hstuck2.1] at hμ
      | workReg t => simp [hstuck2.2] at hμ
      | outReg t =>
          simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, ho2', Multiset.mem_add,
            Multiset.mem_singleton, or_self] at hμ
          subst hμ
          exact ⟨S₁', mettaBarbedSystem.weakStep_refl _, by simp [ho1']⟩
  · intro x y hR x' hst
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx] at hst; rw [hy]
      rw [hdet1 x' hst]
      exact ⟨S₂', BarbedSystem.weakStep_single hstep2, Or.inr ⟨rfl, rfl⟩⟩
    · rw [hx] at hst
      exact False.elim (not_mettaStep_of_empty_iw hstuck1.1 hstuck1.2 hst)
  · intro x y hR y' hst
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy] at hst; rw [hx]
      rw [hdet2 y' hst]
      exact ⟨S₁', BarbedSystem.weakStep_single hstep1, Or.inr ⟨rfl, rfl⟩⟩
    · rw [hy] at hst
      exact False.elim (not_mettaStep_of_empty_iw hstuck2.1 hstuck2.2 hst)

private theorem mettaStep_singleton_addAtom {t : Term} {oM : Multiset Term} {T : MeTTaState}
    (hst : MeTTaStep ⟨{Term.addAtomTerm t}, 0, 0, oM⟩ T) :
    T = ⟨0, {t}, 0, {Term.unit} + oM⟩ := by
  generalize hS : (⟨{Term.addAtomTerm t}, 0, 0, oM⟩ : MeTTaState) = S₀ at hst
  cases hst with
  | query K t' iRem ms kRem w o hne _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_map, Multiset.card_zero] at hc
      exact False.elim (hne (List.eq_nil_of_length_eq_zero (by omega)))
  | chain _ _ _ _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq
      simp at hc
  | transform _ _ _ ms kRem _ _ hne _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_map, Multiset.card_zero] at hc
      exact False.elim (hne (List.eq_nil_of_length_eq_zero (by omega)))
  | addAtom1 t' iRem k w o =>
      have ⟨hiEq, hkEq, hwEq, hoEq⟩ := MeTTaState.mk.inj hS
      have hcard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0 hkEq hwEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hiEq
      have htEq : t = t' := Term.addAtomTerm_inj.mp hiEq
      subst htEq
      simp
  | addAtom2 _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp at hc
  | remAtom1 _ _ _ _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp at hc
  | remAtom2 _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp at hc
  | output _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq
      simp at hc
  | builtinIn expr res iRem _ _ _ heval =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hcard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0
      rw [add_zero, Multiset.singleton_inj] at hiEq
      rw [← hiEq] at heval
      simp at heval
  | builtinWork _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq
      simp at hc

/-- Literal unpatched §7.1.2 `AddAtom1` evaluator (`main.tex:866-867`), which omits `o!(⟦()⟧)`
when translating `(add-atom &self t)` from `i`. -/
@[expose]
def literalAddAtom1Defs (t : Term) (S : MeTTaState) : RhoProc MeTTaChan Term MeTTaState :=
  RhoProc.forOne .inReg (some (.ground (Term.addAtomTerm t)))
    (.par (.send .kbReg (.ground t)) (.call S))

/-- Channel interface for `literalAddAtom1Defs`: excludes `.outReg`. -/
@[expose]
def literalNoOutCallFree (_ : MeTTaState) : Finset MeTTaChan :=
  {.inReg, .kbReg, .workReg}

/-- Target ρ-calculus system using the literal unpatched §7.1.2 `AddAtom1` clause. -/
@[expose]
def literalAddAtom1Sys (t : Term) :
    BarbedSystem (RhoProc MeTTaChan Term MeTTaState) MeTTaBarb :=
  RhoProc.rhoBarbedSystem (literalAddAtom1Defs t) literalNoOutCallFree
    (fun μ ↦ ((mettaBarbToSend μ).1, .ground (mettaBarbToSend μ).2))

private theorem not_bisim_literal_noOut
    {defs : MeTTaState → RhoProc MeTTaChan Term MeTTaState}
    (hclosed : RhoProc.ClosedDefs defs literalNoOutCallFree)
    {S₁ S₂ : MeTTaState} {u : Term} (ho1 : S₁.o = 0) (hu2 : u ∈ S₂.o) :
    ¬ HomWeakBarbedBisimilar
        (RhoProc.rhoBarbedSystem defs literalNoOutCallFree
          (fun μ ↦ ((mettaBarbToSend μ).1, .ground (mettaBarbToSend μ).2)))
        (.par (compileMeTTaConfig S₁) (.call S₁))
        (.par (compileMeTTaConfig S₂) (.call S₂)) := by
  rintro ⟨R, hR12, hbisim⟩
  have hnotFree : MeTTaChan.outReg ∉ RhoProc.freeChans literalNoOutCallFree
      (.par (compileMeTTaConfig S₁) (.call S₁)) := by
    intro hmem
    simp only [RhoProc.freeChans_par, RhoProc.freeChans_call, Finset.mem_union,
      literalNoOutCallFree, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hcall
    · rcases freeChans_compileMeTTaConfig_subset literalNoOutCallFree S₁ hc with ⟨e, he, hEq⟩
      simp only [mettaConfigMset, ho1, Multiset.map_zero, add_zero, Multiset.mem_add,
        Multiset.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hEq
    · rcases hcall with h | h | h <;> cases h
  have hbarb2 :
      (RhoProc.rhoBarbedSystem defs literalNoOutCallFree
        (fun μ ↦ ((mettaBarbToSend μ).1, .ground (mettaBarbToSend μ).2))).barb
        (.par (compileMeTTaConfig S₂) (.call S₂)) (.outReg u) := by
    rw [RhoProc.rhoBarbedSystem_barb_iff, RhoProc.rhoBarb_iff_mem_exposedSends]
    simp [exposedSends_compileMeTTaConfig, mettaConfigMset, mettaBarbToSend, hu2]
  exact not_weakBarb_of_not_mem_freeChans hclosed hnotFree
    (hbisim.barb_bwd hR12 (.outReg u) hbarb2)

/-- **Counterexample 1 (§7.1.2 `AddAtom1`, `main.tex:866-867`)**: omitting `o!(⟦()⟧)` in the
literal §7.1.2 `AddAtom1` clause falsifies Theorem 1 (`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`).
Specifically, `S₁ = ⟨{(add-atom &self "a")}, ∅, ∅, ∅⟩` and
`S₂ = ⟨{(add-atom &self "a")}, ∅, ∅, {()}⟩` are weakly barbed bisimilar in MeTTa, yet their literal
compilations are not. -/
theorem literal_addAtom1_omits_output_refutes_thm1 :
    let a := Term.str "a"
    let S₁ : MeTTaState := ⟨{Term.addAtomTerm a}, 0, 0, 0⟩
    let S₂ : MeTTaState := ⟨{Term.addAtomTerm a}, 0, 0, {Term.unit}⟩
    HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar (literalAddAtom1Sys a)
          (.par (compileMeTTaConfig S₁) (.call S₁))
          (.par (compileMeTTaConfig S₂) (.call S₂)) := by
  intro a S₁ S₂
  let S₁' : MeTTaState := ⟨0, {a}, 0, {Term.unit}⟩
  let S₂' : MeTTaState := ⟨0, {a}, 0, {Term.unit} + {Term.unit}⟩
  have hstep1 : MeTTaStep S₁ S₁' := by
    simpa [S₁, S₁'] using MeTTaStep.addAtom1 a 0 0 0 0
  have hstep2 : MeTTaStep S₂ S₂' := by
    simpa [S₂, S₂'] using MeTTaStep.addAtom1 a 0 0 0 {Term.unit}
  constructor
  · exact metta_weakBisim_one_step_out hstep1 hstep2
      (fun _ hst ↦ by simpa [S₁'] using mettaStep_singleton_addAtom hst)
      (fun _ hst ↦ by simpa [S₂'] using mettaStep_singleton_addAtom hst)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
  · refine not_bisim_literal_noOut (u := Term.unit) ?_ rfl (by simp [S₂])
    intro S x hx
    cases x <;> simp [literalAddAtom1Defs, literalNoOutCallFree] at hx ⊢

private theorem mettaStep_singleton_work_str {s : String} {oM : Multiset Term} {T : MeTTaState}
    (hst : MeTTaStep ⟨0, 0, {.str s}, oM⟩ T) :
    T = ⟨0, 0, 0, {.str s} + oM⟩ := by
  generalize hS : (⟨0, 0, {.str s}, oM⟩ : MeTTaState) = S₀ at hst
  cases hst with
  | query _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | chain _ _ _ ms kRem _ _ hne _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_map, Multiset.card_zero] at hc
      exact False.elim (hne (List.eq_nil_of_length_eq_zero (by omega)))
  | transform _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom1 _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom2 _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq; simp at hc
  | remAtom1 _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | remAtom2 _ _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hkEq; simp at hc
  | output u _ _ wRem _ _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq⟩ := MeTTaState.mk.inj hS
      have hcard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0 hiEq hkEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hwEq
      subst hwEq
      rfl
  | builtinIn _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | builtinWork expr res _ _ wRem _ heval =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hcard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0
      rw [add_zero, Multiset.singleton_inj] at hwEq
      rw [← hwEq] at heval
      simp at heval

/-- Literal §7.1.2 evaluator with no `Output` branch (`main.tex:844-881`): on states with empty
`i` and `k`, none of the seven clauses in §7.1.2 (`Query`, `Chain`, `Transform`, `AddAtom1/2`,
`RemAtom1/2`) apply, so the evaluator is `.choice []`. -/
@[expose]
def literalNoOutputDefs (_ : MeTTaState) : RhoProc MeTTaChan Term MeTTaState :=
  .choice []

/-- Target ρ-calculus system with no `Output` branch on states with empty `i` and `k`. -/
@[expose]
def literalNoOutputSys :
    BarbedSystem (RhoProc MeTTaChan Term MeTTaState) MeTTaBarb :=
  RhoProc.rhoBarbedSystem literalNoOutputDefs literalNoOutCallFree
    (fun μ ↦ ((mettaBarbToSend μ).1, .ground (mettaBarbToSend μ).2))

/-- **Counterexample 2 (§7.1.2 omits `Output`, `main.tex:844-881`)**: omitting the `Output` rule
from the §7.1.2 evaluator falsifies Theorem 1 (`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`). Specifically,
`S₁ = ⟨∅, ∅, {"a"}, ∅⟩` and `S₂ = ⟨∅, ∅, {"a"}, {"a"}⟩` are weakly barbed bisimilar in MeTTa, yet
their literal §7.1.2 compilations are not. -/
theorem literal_no_output_rule_refutes_thm1 :
    let a := Term.str "a"
    let S₁ : MeTTaState := ⟨0, 0, {a}, 0⟩
    let S₂ : MeTTaState := ⟨0, 0, {a}, {a}⟩
    HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar literalNoOutputSys
          (.par (compileMeTTaConfig S₁) (.call S₁))
          (.par (compileMeTTaConfig S₂) (.call S₂)) := by
  intro a S₁ S₂
  let S₁' : MeTTaState := ⟨0, 0, 0, {a}⟩
  let S₂' : MeTTaState := ⟨0, 0, 0, {a} + {a}⟩
  have hstep1 : MeTTaStep S₁ S₁' := by
    simpa [S₁, S₁'] using MeTTaStep.output a 0 0 0 0 (insensitive_zero a)
  have hstep2 : MeTTaStep S₂ S₂' := by
    simpa [S₂, S₂'] using MeTTaStep.output a 0 0 0 {a} (insensitive_zero a)
  constructor
  · exact metta_weakBisim_one_step_out hstep1 hstep2
      (fun _ hst ↦ by simpa [S₁'] using mettaStep_singleton_work_str hst)
      (fun _ hst ↦ by simpa [S₂'] using mettaStep_singleton_work_str hst)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
  · refine not_bisim_literal_noOut (u := a) ?_ rfl (by simp [S₂])
    intro _ x hx
    simp [literalNoOutputDefs] at hx

private theorem termContext_fill_eq_atom {K : TermContext} {t : Term} {a : Atom}
    (h : K.fill t = .atom a) : K = .hole ∧ t = .atom a := by
  cases K with
  | hole => exact ⟨rfl, h⟩
  | list _ _ _ => simp at h
  | mset _ _ _ => simp at h

private theorem mettaStep_query_ab {oM : Multiset Term} {T : MeTTaState}
    (hst : MeTTaStep ⟨{.str "a"}, {Term.eqTerm (.str "a") (.str "b")}, 0, oM⟩ T) :
    T = ⟨0, {Term.eqTerm (.str "a") (.str "b")}, {.str "b"}, oM⟩ := by
  generalize hS : (⟨{.str "a"}, {Term.eqTerm (.str "a") (.str "b")}, 0, oM⟩ : MeTTaState) = S₀
    at hst
  cases hst with
  | query K t' iRem ms kRem w o hne hunify _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq⟩ := MeTTaState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0 hwEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hiEq
      obtain ⟨rfl, rfl⟩ := termContext_fill_eq_atom hiEq.symm
      have hkCard := congrArg Multiset.card hkEq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_map,
        Multiset.card_singleton] at hkCard
      cases ms with
      | nil => exact False.elim (hne rfl)
      | cons m rest =>
          simp only [List.length_cons] at hkCard
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hk0 : kRem = 0 := Multiset.card_eq_zero.mp (by omega)
          subst hrest hk0
          simp only [List.map_cons, List.map_nil, Multiset.coe_singleton, add_zero,
            Multiset.singleton_inj, Term.eqTerm_inj] at hkEq
          rcases m with ⟨t₁, u₁, σ⟩
          dsimp only at hkEq
          rcases hkEq with ⟨rfl, rfl⟩
          have hu := hunify (Term.str "a", Term.str "b", σ) (by simp)
          dsimp only at hu
          rw [show Term.str "a" = Term.atom (.ground (.str "a")) from rfl, unify_self] at hu
          simp only [Option.some.injEq] at hu
          subst hu
          simp
  | chain _ _ _ _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc
  | transform _ _ iRem _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0
      rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | addAtom1 _ iRem _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0
      rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | addAtom2 t _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hmem : Term.addAtomTerm t ∈ ({Term.eqTerm (.str "a") (.str "b")} : Multiset Term) := by
        rw [hkEq]; simp
      simp at hmem
  | remAtom1 _ iRem _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0
      rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | remAtom2 t _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hmem : Term.remAtomTerm t ∈ ({Term.eqTerm (.str "a") (.str "b")} : Multiset Term) := by
        rw [hkEq]; simp
      simp at hmem
  | output _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc
  | builtinIn expr _ iRem _ _ _ heval =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0
      rw [add_zero, Multiset.singleton_inj] at hiEq
      rw [← hiEq] at heval
      simp at heval
  | builtinWork _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc

private theorem mettaStep_output_b_with_eqab {oM : Multiset Term} {T : MeTTaState}
    (hst : MeTTaStep ⟨0, {Term.eqTerm (.str "a") (.str "b")}, {.str "b"}, oM⟩ T) :
    T = ⟨0, {Term.eqTerm (.str "a") (.str "b")}, 0, {.str "b"} + oM⟩ := by
  generalize hS : (⟨0, {Term.eqTerm (.str "a") (.str "b")}, {.str "b"}, oM⟩ : MeTTaState) = S₀
    at hst
  cases hst with
  | query _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | chain K u _ ms kRem wRem _ hne hunify _ =>
      have ⟨_, hkEq, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0
      rw [add_zero, Multiset.singleton_inj] at hwEq
      obtain ⟨rfl, rfl⟩ := termContext_fill_eq_atom hwEq.symm
      have hkCard := congrArg Multiset.card hkEq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_map,
        Multiset.card_singleton] at hkCard
      cases ms with
      | nil => exact False.elim (hne rfl)
      | cons m rest =>
          simp only [List.length_cons] at hkCard
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hk0 : kRem = 0 := Multiset.card_eq_zero.mp (by omega)
          subst hrest hk0
          simp only [List.map_cons, List.map_nil, Multiset.coe_singleton, add_zero,
            Multiset.singleton_inj, Term.eqTerm_inj] at hkEq
          rcases m with ⟨t₁, u₁, σ⟩
          dsimp only at hkEq
          rcases hkEq with ⟨rfl, rfl⟩
          have hu := hunify (Term.str "a", Term.str "b", σ) (by simp)
          dsimp only at hu
          have hne_ba : Ground.str "b" ≠ Ground.str "a" := fun h ↦ by
            injection h with h'; exact (by decide : "b" ≠ "a") h'
          rw [show Term.str "a" = Term.atom (.ground (.str "a")) from rfl,
            unify_ground_ne hne_ba] at hu
          cases hu
  | transform _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom1 _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom2 t _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hmem : Term.addAtomTerm t ∈ ({Term.eqTerm (.str "a") (.str "b")} : Multiset Term) := by
        rw [hkEq]; simp
      simp at hmem
  | remAtom1 _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | remAtom2 t _ =>
      have ⟨_, hkEq, _, _⟩ := MeTTaState.mk.inj hS
      have hmem : Term.remAtomTerm t ∈ ({Term.eqTerm (.str "a") (.str "b")} : Multiset Term) := by
        rw [hkEq]; simp
      simp at hmem
  | output u _ _ wRem _ _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq⟩ := MeTTaState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0 hiEq hkEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hwEq
      subst hwEq
      rfl
  | builtinIn _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _⟩ := MeTTaState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | builtinWork expr _ _ _ wRem _ heval =>
      have ⟨_, _, hwEq, _⟩ := MeTTaState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0
      rw [add_zero, Multiset.singleton_inj] at hwEq
      rw [← hwEq] at heval
      simp at heval

/-- Literal unpatched §7.1.2 `Query` evaluator (`main.tex:844-850`), which calls the stale state
`call S` after emitting `w!("b")` rather than advancing to `call S'`. Even if `Output` were added
to states with nonempty `w`, calling `call S` where `S.w = ∅` never exposes any `.outReg` branch. -/
@[expose]
def literalStaleQueryDefs (S : MeTTaState) : RhoProc MeTTaChan Term MeTTaState :=
  let a := Term.str "a"
  let b := Term.str "b"
  let eqAB := Term.eqTerm a b
  RhoProc.forOne .inReg (some (.ground a))
    (.new .sync
      (.par (Protocol.readWorker .kbReg .workReg .sync (eqAB, b))
        (Protocol.readJoin .kbReg .sync 1 (.call S))))

/-- Target ρ-calculus system for the literal §7.1.2 stale-state `Query` recursive call. -/
@[expose]
def literalStaleQuerySys :
    BarbedSystem (RhoProc MeTTaChan Term MeTTaState) MeTTaBarb :=
  RhoProc.rhoBarbedSystem literalStaleQueryDefs literalNoOutCallFree
    (fun μ ↦ ((mettaBarbToSend μ).1, .ground (mettaBarbToSend μ).2))

/-- **Counterexample 3 (§7.1.2 stale recursive state `⟦S⟧_E`, `main.tex:850`)**: calling `⟦S⟧_E`
with the pre-transition state `S` in `Query` falsifies Theorem 1 (`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`).
Specifically, `S₁ = ⟨{"a"}, {(= "a" "b")}, ∅, ∅⟩` and `S₂ = ⟨{"a"}, {(= "a" "b")}, ∅, {"b"}⟩` are
weakly barbed bisimilar in MeTTa, yet their literal compilations with stale recursive calls are
not. -/
theorem literal_stale_query_state_refutes_thm1 :
    let a := Term.str "a"
    let b := Term.str "b"
    let eqAB := Term.eqTerm a b
    let S₁ : MeTTaState := ⟨{a}, {eqAB}, 0, 0⟩
    let S₂ : MeTTaState := ⟨{a}, {eqAB}, 0, {b}⟩
    HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar literalStaleQuerySys
          (.par (compileMeTTaConfig S₁) (.call S₁))
          (.par (compileMeTTaConfig S₂) (.call S₂)) := by
  intro a b eqAB S₁ S₂
  let S₁' : MeTTaState := ⟨0, {eqAB}, {b}, 0⟩
  let S₂' : MeTTaState := ⟨0, {eqAB}, {b}, {b}⟩
  let S₁'' : MeTTaState := ⟨0, {eqAB}, 0, {b}⟩
  let S₂'' : MeTTaState := ⟨0, {eqAB}, 0, {b} + {b}⟩
  have hq1 : mettaBarbedSystem.Step S₁ S₁' := by
    change MeTTaStep S₁ S₁'
    have hst := MeTTaStep.query .hole a 0 [(a, b, [])] 0 0 0 (by simp)
      (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact unify_self a)
      (insensitive_zero a)
    simpa [S₁, S₁', eqAB] using hst
  have hq2 : mettaBarbedSystem.Step S₂ S₂' := by
    change MeTTaStep S₂ S₂'
    have hst := MeTTaStep.query .hole a 0 [(a, b, [])] 0 0 {b} (by simp)
      (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact unify_self a)
      (insensitive_zero a)
    simpa [S₂, S₂', eqAB] using hst
  have hinsB : insensitive b ({eqAB} : Multiset Term) := by
    intro t₁ u₁ hmem
    simp only [Multiset.mem_singleton, eqAB, Term.eqTerm_inj] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact unify_str_ne (by decide)
  have ho1 : mettaBarbedSystem.Step S₁' S₁'' := by
    change MeTTaStep S₁' S₁''
    simpa [S₁', S₁''] using MeTTaStep.output b 0 {eqAB} 0 0 hinsB
  have ho2 : mettaBarbedSystem.Step S₂' S₂'' := by
    change MeTTaStep S₂' S₂''
    simpa [S₂', S₂''] using MeTTaStep.output b 0 {eqAB} 0 {b} hinsB
  constructor
  · refine ⟨fun x y ↦ (x = S₁ ∧ y = S₂) ∨ (x = S₁' ∧ y = S₂') ∨ (x = S₁'' ∧ y = S₂''),
      Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro x y hR μ hμ
      rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases μ with
        | inReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_inReg, S₁] at hμ
            exact ⟨S₂, mettaBarbedSystem.weakStep_refl _, by simpa [S₂] using hμ⟩
        | workReg _ => simp [S₁] at hμ
        | outReg _ => simp [S₁] at hμ
      · cases μ with
        | inReg _ => simp [S₁'] at hμ
        | workReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_workReg, S₁'] at hμ
            exact ⟨S₂', mettaBarbedSystem.weakStep_refl _, by simpa [S₂'] using hμ⟩
        | outReg _ => simp [S₁'] at hμ
      · cases μ with
        | inReg _ => simp [S₁''] at hμ
        | workReg _ => simp [S₁''] at hμ
        | outReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, S₁'',
              Multiset.mem_singleton] at hμ
            subst hμ
            exact ⟨S₂'', mettaBarbedSystem.weakStep_refl _, by simp [S₂'']⟩
    · intro x y hR μ hμ
      rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases μ with
        | inReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_inReg, S₂] at hμ
            exact ⟨S₁, mettaBarbedSystem.weakStep_refl _, by simpa [S₁] using hμ⟩
        | workReg _ => simp [S₂] at hμ
        | outReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, S₂,
              Multiset.mem_singleton] at hμ
            subst hμ
            exact ⟨S₁'',
              mettaBarbedSystem.weakStep_trans (BarbedSystem.weakStep_single hq1)
                (BarbedSystem.weakStep_single ho1),
              by simp [S₁'']⟩
      · cases μ with
        | inReg _ => simp [S₂'] at hμ
        | workReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_workReg, S₂'] at hμ
            exact ⟨S₁', mettaBarbedSystem.weakStep_refl _, by simpa [S₁'] using hμ⟩
        | outReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, S₂',
              Multiset.mem_singleton] at hμ
            subst hμ
            exact ⟨S₁'', BarbedSystem.weakStep_single ho1, by simp [S₁'']⟩
      · cases μ with
        | inReg _ => simp [S₂''] at hμ
        | workReg _ => simp [S₂''] at hμ
        | outReg t =>
            simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, S₂'', Multiset.mem_add,
              Multiset.mem_singleton, or_self] at hμ
            subst hμ
            exact ⟨S₁'', mettaBarbedSystem.weakStep_refl _, by simp [S₁'']⟩
    · intro x y hR x' hst
      rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hEq : x' = S₁' := by simpa [S₁'] using mettaStep_query_ab hst
        subst hEq
        exact ⟨S₂', BarbedSystem.weakStep_single hq2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hEq : x' = S₁'' := by simpa [S₁''] using mettaStep_output_b_with_eqab hst
        subst hEq
        exact ⟨S₂'', BarbedSystem.weakStep_single ho2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact False.elim (not_mettaStep_of_empty_iw rfl rfl hst)
    · intro x y hR y' hst
      rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hEq : y' = S₂' := by simpa [S₂'] using mettaStep_query_ab hst
        subst hEq
        exact ⟨S₁', BarbedSystem.weakStep_single hq1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hEq : y' = S₂'' := by simpa [S₂''] using mettaStep_output_b_with_eqab hst
        subst hEq
        exact ⟨S₁'', BarbedSystem.weakStep_single ho1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact False.elim (not_mettaStep_of_empty_iw rfl rfl hst)
  · refine not_bisim_literal_noOut (u := b) ?_ rfl (by simp [S₂])
    intro S x hx
    cases x <;> simp [literalStaleQueryDefs, Protocol.readWorker_eq_choice,
      Protocol.readJoin_eq_choice, literalNoOutCallFree] at hx ⊢

end LiteralCounterexamples

end Papers.arxiv_2305_17218
