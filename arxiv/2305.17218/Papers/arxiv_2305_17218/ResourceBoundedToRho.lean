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
public import Papers.arxiv_2305_17218.ResourceBoundedFinite
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Compilation from Resource-Bounded MeTTa to Rholang and Theorem 2

This module instantiates the generic commit-protocol bisimulation machinery of
`CommitProtocol.lean` and `CommitProtocolBisim.lean` for resource-bounded MeTTa (§7.3–§7.4 of
`arXiv:2305.17218`), yielding **Theorem 2 (`Resource-bounded MeTTa2rho correctness`,
`main.tex:972-976`)**:
`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`.

Because §7.3.1 (`main.tex:903`) introduces the ledger channel `c` alongside `i, k, w, o`, we prove
Theorem 2 on the exact same compiler `compileRBMeTTa` under both barb interfaces:
- `resource_bounded_metta2rho_correctness`: observing `i, w, o` barbs (`RBBarb`, matching §5 and
  §7.2 `main.tex:892`).
- `resource_bounded_metta2rho_correctness_with_eos`: observing `i, w, o, c` barbs (`RBFullBarb`).

Concrete counterexample refutations of Theorem 2 under literal unpatched §7.3.2 clauses live in
`ResourceBoundedCounterexamples.lean`.

## Main definitions

- `RBChan`: the six rholang channels `i`, `k`, `w`, `o`, `c` (`eosReg`), and private `s`.
- `rbProtocolSpec`, `rbFullProtocolSpec`: `ProtocolSpec` instances for resource-bounded MeTTa.
- `compileRBConfig`, `compileRBEval`, `compileRBMeTTa`: `⟦S⟧_C`, `⟦S⟧_E`, and
  `⟦S⟧_M = ⟦S⟧_C | call S`.
- `rbRhoBarbedSystem`, `rbFullRhoBarbedSystem`: target rholang barbed systems.

## Main results

- `rbMeTTa_weakBarbedBisimilar_compile`, `rbMeTTa_weakBarbedBisimilar_compile_with_eos`:
  `S ≈̇ ⟦S⟧_M`.
- `resource_bounded_metta2rho_correctness`: Theorem 2 (`main.tex:972-976`, `i, w, o` barbs).
- `resource_bounded_metta2rho_correctness_with_eos`: Theorem 2 (`i, w, o, c` barbs).
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

/-- Rholang channel names used by the resource-bounded MeTTa compiler (§7.3): the five register
channels `i`, `k`, `w`, `o`, `c` (`eosReg`), plus the private synchronization channel `s`. -/
inductive RBChan : Type where
  | inReg : RBChan
  | kbReg : RBChan
  | workReg : RBChan
  | outReg : RBChan
  | eosReg : RBChan
  | sync : RBChan
  deriving DecidableEq

/-- Public register channels of a compiled resource-bounded MeTTa space (all channels except
`sync`). -/
@[expose]
def rbNonSyncChans : Finset RBChan :=
  {.inReg, .kbReg, .workReg, .outReg, .eosReg}

/-- Ground payload type carried by rholang messages in §7.3: either a signed/unsigned term item
(`i, k, w, o`) or a `(h(p), eo)` effort-object ledger pair (`c`). -/
abbrev RBGround (Key : Type u) (KeyHash : Type v) (EO : Type w) : Type (max u v w) :=
  RBItem Key EO ⊕ (KeyHash × EO)

/-- Multiset of `(channel, ground value)` messages representing the compiled five-register space
configuration `⟦⟨i, k, w, o; eos⟩⟧_C` (§7.3.1, `main.tex:899-903`). -/
@[expose]
def rbConfigMset {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) : Multiset (RBChan × RBGround Key KeyHash EO) :=
  S.i.map (fun x ↦ (.inReg, .inl x)) +
    S.k.map (fun x ↦ (.kbReg, .inl x)) +
    S.w.map (fun x ↦ (.workReg, .inl x)) +
    S.o.map (fun x ↦ (.outReg, .inl x)) +
    S.eos.map (fun e ↦ (.eosReg, .inr e))

/-- Embedding of `i, w, o` resource-bounded barbs into `(channel, ground value)` pairs. -/
@[expose]
def rbBarbToSend {Key : Type u} {KeyHash : Type v} {EO : Type w} :
    RBBarb Key EO → RBChan × RBGround Key KeyHash EO
  | .inReg item => (.inReg, .inl item)
  | .workReg item => (.workReg, .inl item)
  | .outReg item => (.outReg, .inl item)

/-- Embedding of `i, w, o, c` resource-bounded barbs into `(channel, ground value)` pairs. -/
@[expose]
def rbFullBarbToSend {Key : Type u} {KeyHash : Type v} {EO : Type w} :
    RBFullBarb Key KeyHash EO → RBChan × RBGround Key KeyHash EO
  | .inReg item => (.inReg, .inl item)
  | .workReg item => (.workReg, .inl item)
  | .outReg item => (.outReg, .inl item)
  | .eosReg entry => (.eosReg, .inr entry)

/-- Translation of an `RBAction` into a `ProtocolAction` with `useIte := true` (§7.3.2):
the linear join guard consumes the trigger item and effort-object balance(s), the `if` branch
writes back the updated effort-object balance(s) before the `new s` read-restore / delete /
commit steps, and the `else` branch restores the consumed guard messages. -/
@[expose]
def rbActionToProtocol {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (act : RBAction Key KeyHash EO) :
    ProtocolAction RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO) :=
  let guardList : List (RBChan × RBGround Key KeyHash EO) :=
    (match act.trigReg with | .inReg => .inReg | .workReg => .workReg, .inl act.trigItem) ::
      act.eosUpdates.map (fun u ↦ (.eosReg, .inr (u.1, u.2.1)))
  { guard := guardList
    useIte := true
    iteSends := act.eosUpdates.map (fun u ↦ (.eosReg, .inr (u.1, u.2.2)))
    iteElse := Protocol.groundParSends guardList
    kbReads := act.kbReads.map fun rw ↦ (.inl rw.1, .inl rw.2)
    kbDels := act.kbDels.map .inl
    finalSends :=
      act.kbAdds.map (fun x ↦ (.kbReg, .inl x)) ++ act.outAdds.map (fun x ↦ (.outReg, .inl x))
    target := act.target }

private theorem rbConfig_mem_nonSync {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (e : RBChan × RBGround Key KeyHash EO)
    (he : e ∈ rbConfigMset S) : e.1 ∈ rbNonSyncChans := by
  simp only [rbConfigMset, Multiset.mem_add, Multiset.mem_map] at he
  rcases he with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
    simp [rbNonSyncChans]

private theorem rbAction_spec {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO)
    (act : ProtocolAction RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO))
    (hmem : act ∈ (enabledRBActionsList cs S).map rbActionToProtocol) :
    (∀ e ∈ act.guard, e.1 ∈ rbNonSyncChans) ∧
    (act.useIte = false → act.iteSends = []) ∧
    (∀ e ∈ act.iteSends, e.1 ∈ rbNonSyncChans) ∧
    RhoProc.NoOtherNew RBChan.sync act.iteElse ∧
    RhoProc.freeChans (fun _ ↦ rbNonSyncChans) act.iteElse ⊆ rbNonSyncChans ∧
    (∀ e ∈ act.finalSends, e.1 ∈ rbNonSyncChans) ∧
    ∃ rem : Multiset (RBChan × RBGround Key KeyHash EO),
      rbConfigMset S =
        (act.guard : Multiset _) +
        ((act.kbReads.map fun rw ↦ (RBChan.kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbDels.map fun d ↦ (RBChan.kbReg, d) : List _) : Multiset _) + rem ∧
      rbConfigMset act.target =
        (act.iteSends : Multiset _) +
        ((act.kbReads.map fun rw ↦ (RBChan.kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbReads.map fun rw ↦ (RBChan.workReg, rw.2) : List _) : Multiset _) +
        (act.finalSends : Multiset _) + rem := by
  rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
  have hen : EnabledRBAction cs S a := mem_enabledRBActionsList_iff.mp ha
  have hacc := hen.accounting
  have hguardNonSync : ∀ e ∈ (rbActionToProtocol a).guard, e.1 ∈ rbNonSyncChans := by
    intro e he
    simp only [rbActionToProtocol, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨_, _, rfl⟩
    · cases a.trigReg <;> simp [rbNonSyncChans]
    · simp [rbNonSyncChans]
  refine ⟨hguardNonSync, by simp [rbActionToProtocol], ?_,
    Protocol.noOtherNew_groundParSends RBChan.sync _, ?_, ?_, ?_⟩
  · intro e he
    simp only [rbActionToProtocol, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    simp [rbNonSyncChans]
  · intro x hx
    rcases (Protocol.freeChans_groundParSends (fun _ ↦ rbNonSyncChans) _).mp hx with
      ⟨e, he, rfl⟩
    exact hguardNonSync e he
  · intro e he
    simp only [rbActionToProtocol, List.mem_append, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [rbNonSyncChans]
  · rcases hacc with ⟨hiw, ho, ⟨kRem, hkS, hkT⟩, ⟨eosRem, heosS, heosT⟩⟩
    cases hreg : a.trigReg with
    | inReg =>
        rw [hreg] at hiw
        rcases hiw with ⟨hiS, hwT⟩
        refine ⟨a.target.i.map (fun x ↦ (.inReg, .inl x)) +
            kRem.map (fun x ↦ (.kbReg, .inl x)) +
            S.w.map (fun x ↦ (.workReg, .inl x)) +
            S.o.map (fun x ↦ (.outReg, .inl x)) +
            eosRem.map (fun e ↦ (.eosReg, .inr e)), ?_, ?_⟩
        · simp only [rbConfigMset, rbActionToProtocol, hreg, hiS, hkS, heosS,
            Multiset.map_add, Multiset.map_singleton, Multiset.map_coe, List.map_map,
            Function.comp_def, ← Multiset.cons_coe, ← Multiset.singleton_add]
          ac_rfl
        · simp only [rbConfigMset, rbActionToProtocol, hkT, hwT, ho, heosT,
            Multiset.map_add, Multiset.map_coe, List.map_map, Function.comp_def,
            ← Multiset.coe_add]
          ac_rfl
    | workReg =>
        rw [hreg] at hiw
        rcases hiw with ⟨hiT, wRem, hwS, hwT⟩
        refine ⟨S.i.map (fun x ↦ (.inReg, .inl x)) +
            kRem.map (fun x ↦ (.kbReg, .inl x)) +
            wRem.map (fun x ↦ (.workReg, .inl x)) +
            S.o.map (fun x ↦ (.outReg, .inl x)) +
            eosRem.map (fun e ↦ (.eosReg, .inr e)), ?_, ?_⟩
        · simp only [rbConfigMset, rbActionToProtocol, hreg, hwS, hkS, heosS,
            Multiset.map_add, Multiset.map_singleton, Multiset.map_coe, List.map_map,
            Function.comp_def, ← Multiset.cons_coe, ← Multiset.singleton_add]
          ac_rfl
        · simp only [rbConfigMset, rbActionToProtocol, hiT, hkT, hwT, ho, heosT,
            Multiset.map_add, Multiset.map_coe, List.map_map, Function.comp_def,
            ← Multiset.coe_add]
          ac_rfl

private theorem rbStep_iff_exists_protocolAction {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO) (S S' : RBState Key KeyHash EO) :
    RBStepAny cs S S' ↔
      ∃ act ∈ (enabledRBActionsList cs S).map rbActionToProtocol, act.target = S' := by
  rw [rbStep_iff_exists_enabledRBAction]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rbActionToProtocol a,
      List.mem_map.mpr ⟨a, mem_enabledRBActionsList_iff.mpr ha, rfl⟩, rfl⟩
  · rintro ⟨act, hmem, htar⟩
    rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
    exact ⟨a, mem_enabledRBActionsList_iff.mp ha, htar⟩

/-- `ProtocolSpec` instance for resource-bounded MeTTa observing `i, w, o` barbs (§7.3–§7.4). -/
noncomputable def rbProtocolSpec {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) :
    ProtocolSpec RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO) (RBBarb Key EO) where
  srcSys := rbBarbedSystem cs
  kbReg := .kbReg
  workReg := .workReg
  sync := .sync
  nonSyncChans := rbNonSyncChans
  kbReg_mem := by simp [rbNonSyncChans]
  workReg_mem := by simp [rbNonSyncChans]
  sync_not_mem := by simp [rbNonSyncChans]
  configMset := rbConfigMset
  config_mem_nonSync := rbConfig_mem_nonSync
  barbToSend := rbBarbToSend
  barb_ne_kbReg := by intro μ; cases μ <;> simp [rbBarbToSend]
  barb_mem_nonSync := by intro μ; cases μ <;> simp [rbBarbToSend, rbNonSyncChans]
  barb_iff_mem_config := by
    intro S μ
    cases μ with
    | inReg x => simp [rbBarbToSend, rbConfigMset]
    | workReg x => simp [rbBarbToSend, rbConfigMset]
    | outReg x => simp [rbBarbToSend, rbConfigMset]
  actions := fun S ↦ (enabledRBActionsList cs S).map rbActionToProtocol
  step_iff_exists_action := rbStep_iff_exists_protocolAction cs
  action_spec := rbAction_spec cs

/-- `ProtocolSpec` instance for resource-bounded MeTTa observing all four observable register
channels `i, w, o, c` (`eosReg`). -/
noncomputable def rbFullProtocolSpec {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) :
    ProtocolSpec RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO)
      (RBFullBarb Key KeyHash EO) where
  srcSys := rbFullBarbedSystem cs
  kbReg := .kbReg
  workReg := .workReg
  sync := .sync
  nonSyncChans := rbNonSyncChans
  kbReg_mem := by simp [rbNonSyncChans]
  workReg_mem := by simp [rbNonSyncChans]
  sync_not_mem := by simp [rbNonSyncChans]
  configMset := rbConfigMset
  config_mem_nonSync := rbConfig_mem_nonSync
  barbToSend := rbFullBarbToSend
  barb_ne_kbReg := by intro μ; cases μ <;> simp [rbFullBarbToSend]
  barb_mem_nonSync := by intro μ; cases μ <;> simp [rbFullBarbToSend, rbNonSyncChans]
  barb_iff_mem_config := by
    intro S μ
    cases μ with
    | inReg x => simp [rbFullBarbToSend, rbConfigMset]
    | workReg x => simp [rbFullBarbToSend, rbConfigMset]
    | outReg x => simp [rbFullBarbToSend, rbConfigMset]
    | eosReg e => simp [rbFullBarbToSend, rbConfigMset]
  actions := fun S ↦ (enabledRBActionsList cs S).map rbActionToProtocol
  step_iff_exists_action := rbStep_iff_exists_protocolAction cs
  action_spec := rbAction_spec cs

/-- Compiled resource-bounded MeTTa space configuration `⟦S⟧_C` (§7.3.1, `main.tex:899-903`). -/
@[expose]
noncomputable def compileRBConfig {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) :
    RhoProc RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO) :=
  RhoProc.parOfMultiset (Protocol.sendsMset (rbConfigMset S))

/-- Compiled resource-bounded MeTTa space evaluator `⟦S⟧_E = Σ_r ⟦S⟧_r` (§7.3.2, repaired). -/
@[expose]
noncomputable def compileRBEval {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    RhoProc RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO) :=
  (rbProtocolSpec cs).compileDefs S

/-- Full resource-bounded MeTTa-to-rholang compilation `⟦S⟧_M = ⟦S⟧_C | call S` (§7.3). -/
@[expose]
noncomputable def compileRBMeTTa {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) :
    RhoProc RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO) :=
  .par (compileRBConfig S) (.call S)

/-- Target rholang barbed reduction system for compiled resource-bounded MeTTa states, observing
barbs on `i`, `w`, `o` (§7.4). -/
@[expose]
noncomputable def rbRhoBarbedSystem {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) :
    BarbedSystem (RhoProc RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO))
      (RBBarb Key EO) :=
  (rbProtocolSpec cs).targetSys

/-- Target rholang barbed reduction system for compiled resource-bounded MeTTa states, observing
barbs on all four observable channels `i`, `w`, `o`, and `c` (`eosReg`). -/
@[expose]
noncomputable def rbFullRhoBarbedSystem {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) :
    BarbedSystem (RhoProc RBChan (RBGround Key KeyHash EO) (RBState Key KeyHash EO))
      (RBFullBarb Key KeyHash EO) :=
  (rbFullProtocolSpec cs).targetSys

/-- Bridging weak barbed bisimulation (`i, w, o` barbs): every resource-bounded MeTTa state `S`
is weakly barbed bisimilar to its rholang compilation `⟦S⟧_M`. -/
theorem rbMeTTa_weakBarbedBisimilar_compile {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    WeakBarbedBisimilar (rbBarbedSystem cs) (rbRhoBarbedSystem cs) S (compileRBMeTTa S) :=
  (rbProtocolSpec cs).weakBarbedBisimilar_compile S

/-- Bridging weak barbed bisimulation (`i, w, o, c` barbs): every resource-bounded MeTTa state `S`
is weakly barbed bisimilar to the same rholang compilation `⟦S⟧_M` even when observing the
effort-object ledger channel `c`. -/
theorem rbMeTTa_weakBarbedBisimilar_compile_with_eos {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    WeakBarbedBisimilar (rbFullBarbedSystem cs) (rbFullRhoBarbedSystem cs) S (compileRBMeTTa S) :=
  (rbFullProtocolSpec cs).weakBarbedBisimilar_compile S

/-- **Theorem 2 (`Resource-bounded MeTTa2rho correctness`, `main.tex:972-976`)**: two
resource-bounded MeTTa states `S₁` and `S₂` are weakly barbed bisimilar (`i, w, o` barbs) if and
only if their rholang compilations `⟦S₁⟧_M` and `⟦S₂⟧_M` are weakly barbed bisimilar. -/
theorem resource_bounded_metta2rho_correctness {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S₁ S₂ : RBState Key KeyHash EO) :
    HomWeakBarbedBisimilar (rbBarbedSystem cs) S₁ S₂ ↔
      HomWeakBarbedBisimilar (rbRhoBarbedSystem cs) (compileRBMeTTa S₁) (compileRBMeTTa S₂) :=
  (rbProtocolSpec cs).correctness S₁ S₂

/-- Strengthening of Theorem 2 (`main.tex:972-976`) showing that the exact same rholang compiler
`compileRBMeTTa` also preserves and reflects weak barbed bisimulation when the effort-object ledger
channel `c` (`eosReg`) is observed alongside `i`, `w`, `o`. -/
theorem resource_bounded_metta2rho_correctness_with_eos {Key : Type u} {KeyHash : Type v}
    {EO : Type w} [DecidableEq Key] [DecidableEq KeyHash] [DecidableEq EO] [AddCommGroup EO]
    [LT EO] (cs : CostSpec Key KeyHash EO) (S₁ S₂ : RBState Key KeyHash EO) :
    HomWeakBarbedBisimilar (rbFullBarbedSystem cs) S₁ S₂ ↔
      HomWeakBarbedBisimilar (rbFullRhoBarbedSystem cs) (compileRBMeTTa S₁) (compileRBMeTTa S₂) :=
  (rbFullProtocolSpec cs).correctness S₁ S₂

section RBCompilerAPI

@[simp] theorem mem_rbNonSyncChans_iff (c : RBChan) : c ∈ rbNonSyncChans ↔ c ≠ .sync := by
  cases c <;> simp [rbNonSyncChans]

theorem rbConfigMset_eq {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) :
    rbConfigMset S =
      S.i.map (fun x ↦ (.inReg, .inl x)) +
      S.k.map (fun x ↦ (.kbReg, .inl x)) +
      S.w.map (fun x ↦ (.workReg, .inl x)) +
      S.o.map (fun x ↦ (.outReg, .inl x)) +
      S.eos.map (fun e ↦ (.eosReg, .inr e)) := rfl

@[simp] theorem scopeView_compileRBConfig {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (callFree : RBState Key KeyHash EO → Finset RBChan) (s : RBChan)
    (S : RBState Key KeyHash EO) :
    RhoProc.scopeView callFree s (compileRBConfig S) =
      (Protocol.sendsMset (rbConfigMset S), 0) :=
  RhoProc.scopeView_parOfMultiset_atomic callFree s _ fun _ ha ↦ by
    rcases Protocol.mem_sendsMset_iff.mp ha with ⟨_, _, rfl⟩
    rfl

@[simp] theorem scopeView_compileRBMeTTa {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (callFree : RBState Key KeyHash EO → Finset RBChan) (s : RBChan)
    (S : RBState Key KeyHash EO) :
    RhoProc.scopeView callFree s (compileRBMeTTa S) =
      (Protocol.sendsMset (rbConfigMset S) + {.call S}, 0) := by
  simp [compileRBMeTTa]

@[simp] theorem exposedSends_compileRBConfig {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (callFree : RBState Key KeyHash EO → Finset RBChan) (S : RBState Key KeyHash EO) :
    RhoProc.exposedSends callFree (compileRBConfig S) =
      (rbConfigMset S).map fun e ↦ (e.1, .ground e.2) := by
  have hno1 : RhoProc.NoDeepOtherNew callFree .sync (compileRBConfig S) := by
    refine (RhoProc.noOtherNew_parOfMultiset _ fun _ ha ↦ ?_).toNoDeepOtherNew
    rcases Protocol.mem_sendsMset_iff.mp ha with ⟨_, _, rfl⟩
    trivial
  have hno2 : RhoProc.NoDeepOtherNew callFree .sync
      (Protocol.groundParSends (rbConfigMset S).toList) :=
    (Protocol.noOtherNew_groundParSends RBChan.sync _).toNoDeepOtherNew
  have hv2 : RhoProc.scopeView callFree .sync
      (Protocol.groundParSends (rbConfigMset S).toList) =
      (Protocol.sendsMset (rbConfigMset S), 0) := by
    rw [Protocol.scopeView_groundParSends, Multiset.coe_toList]
  have hcong : RhoProc.RhoCong callFree (compileRBConfig S)
      (Protocol.groundParSends (rbConfigMset S).toList) :=
    RhoProc.cong_of_scopeView_eq hno1 hno2
      ((scopeView_compileRBConfig callFree .sync S).trans hv2.symm)
  rw [RhoProc.exposedSends_of_cong hcong, Protocol.exposedSends_groundParSends,
    ← Multiset.map_coe, Multiset.coe_toList]

@[simp] theorem exposedSends_compileRBMeTTa {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (callFree : RBState Key KeyHash EO → Finset RBChan) (S : RBState Key KeyHash EO) :
    RhoProc.exposedSends callFree (compileRBMeTTa S) =
      (rbConfigMset S).map fun e ↦ (e.1, .ground e.2) := by
  simp [compileRBMeTTa]

end RBCompilerAPI

end Papers.arxiv_2305_17218
