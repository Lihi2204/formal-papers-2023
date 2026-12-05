module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2310_12615.NetworkAbstractions

/-!
# Asynchronous Byzantine Distributed System Model

Formalization of the asynchronous fully-Byzantine distributed execution model from Section 2
(`sec:prelim`, `main.tex:175-235`) and the Firing Rebels task specification from Section 3
(`def:firing`, `main.tex:342-350`) of `arXiv:2310.12615`.

## Main definitions

- `AsyncProtocol`: deterministic state-machine protocol executed by correct processes.
- `CommEnv` and `RunConfig`: communication/event environment (discrete message fragment,
  `START` event schedule, asynchronous `WAKE` times) and Byzantine fault configuration (static
  Byzantine set `byz` with arbitrary unforgeable-sender-ID behavior `byzSend`).
- `runState`, `sentAt`, `deliveredAt`, `fired`: well-founded tick-indexed execution semantics
  over `ℕ` (`main.tex:184`).
- `SatisfiesCorrectness`, `SatisfiesUnforgeability`, `SatisfiesRelay` (`def:firing`,
  `main.tex:342-350`), `UniformByzantineSystem`, `SolvesFiringRebels`, and
  `SolvesFiringRebelsWithRelay`.

## Main results

- `runState_eq_on_subset`: local-history indistinguishability lemma for asynchronous runs.
- `fired_iff_of_indistinguishable`: firing invariance under indistinguishable local histories.
-/

public section

namespace Papers.arxiv_2310_12615

open Finset

universe u v w

/-- External event type for the Firing Rebels task (`START` event, `main.tex:340`). -/
inductive SystemEvent
  | start
  deriving DecidableEq

/-- An asynchronous message-passing protocol (`main.tex:181`) with process type `P`, local state
type `S`, and message type `Msg`. -/
structure AsyncProtocol (P : Type u) (S : Type v) (Msg : Type w) where
  /-- Initial local state of each process upon waking. -/
  init : P → S
  /-- Local state transition taking process ID, current state, whether `START` finished at this
  tick, and the set of `(sender, message)` pairs delivered at this tick. -/
  step : P → S → Bool → Set (P × Msg) → S
  /-- Outgoing message (if any) sent by process `p` in local state `s` to recipient `q`. -/
  send : P → S → P → Option Msg
  /-- Whether a local state indicates that the `FIRE` action has been executed. -/
  hasFired : S → Bool

/-- Communication and event environment of an asynchronous run over `ℕ`: a discrete message
fragment, a `START` event schedule, and asynchronous `WAKE` times (`main.tex:186, 224-230`). -/
@[ext]
structure CommEnv (P : Type u) where
  /-- Message schedule and countable message-opportunity domain `ℳ`. -/
  messages : DiscreteFragment P ℕ
  /-- `START` event schedule `σ_START`. -/
  startSched : EventSchedule P ℕ
  /-- Asynchronous start time `WAKE` at each process; messages delivered before `wakeTime p`
  are lost without a trace (`main.tex:186`). -/
  wakeTime : P → ℕ

namespace CommEnv

variable {P : Type u}

/-- The run fragment `F_r` induced by a `CommEnv` (`def:runfrag`, `main.tex:224-230`). -/
def toRunFragment (env : CommEnv P) : RunFragment P SystemEvent ℕ where
  messages := env.messages
  events := fun _ ↦ env.startSched

/-- Replace the `START` event schedule of an environment while preserving message opportunities
and `WAKE` times. -/
def withStart (env : CommEnv P) (st : EventSchedule P ℕ) : CommEnv P where
  messages := env.messages
  startSched := st
  wakeTime := env.wakeTime

/-- Environment identical to `env` except that no `START` event occurs. -/
def noStart (env : CommEnv P) : CommEnv P :=
  env.withStart EventSchedule.empty

@[simp]
theorem toRunFragment_messages (env : CommEnv P) :
    env.toRunFragment.messages = env.messages := by
  rfl

@[simp]
theorem toRunFragment_events (env : CommEnv P) (e : SystemEvent) :
    env.toRunFragment.events e = env.startSched := by
  rfl

@[simp]
theorem withStart_messages (env : CommEnv P) (st : EventSchedule P ℕ) :
    (env.withStart st).messages = env.messages := by
  rfl

@[simp]
theorem withStart_startSched (env : CommEnv P) (st : EventSchedule P ℕ) :
    (env.withStart st).startSched = st := by
  rfl

@[simp]
theorem withStart_wakeTime (env : CommEnv P) (st : EventSchedule P ℕ) :
    (env.withStart st).wakeTime = env.wakeTime := by
  rfl

@[simp]
theorem noStart_messages (env : CommEnv P) : env.noStart.messages = env.messages := by
  rfl

@[simp]
theorem noStart_startSched (env : CommEnv P) : env.noStart.startSched = EventSchedule.empty := by
  rfl

@[simp]
theorem noStart_wakeTime (env : CommEnv P) : env.noStart.wakeTime = env.wakeTime := by
  rfl

/-- Whether the `START` event finishes at process `p` at global tick `t`. -/
noncomputable def witnessStartAt (env : CommEnv P) (t : ℕ) (p : P) : Bool :=
  have := Classical.propDecidable (∃ t₁, env.startSched.timing p = some (t₁, t))
  decide (∃ t₁, env.startSched.timing p = some (t₁, t))

theorem witnessStartAt_eq_true_iff (env : CommEnv P) (t : ℕ) (p : P) :
    env.witnessStartAt t p = true ↔ ∃ t₁, env.startSched.timing p = some (t₁, t) := by
  unfold witnessStartAt
  simp

end CommEnv

/-- Full execution configuration of a run: communication/event environment, static Byzantine
faulty set `byz`, and arbitrary Byzantine message function `byzSend` (channel-authenticated
sender IDs, `main.tex:177-179`). -/
@[ext]
structure RunConfig (P : Type u) (Msg : Type w) where
  /-- Communication and event environment. -/
  env : CommEnv P
  /-- Static set `B ⊆ P` of Byzantine processes. -/
  byz : Finset P
  /-- Arbitrary message sent by Byzantine process `b ∈ byz` to `q` at tick `t` (or `none` if
  omitting). -/
  byzSend : P → P → ℕ → Option Msg

section Execution

variable {P : Type u} {S : Type v} {Msg : Type w}

/-- Local state of every process at global tick `t : ℕ` in a run of `proto` under `cfg`.
Defined by well-founded strong recursion on `t`, since every message delivered at tick `t` was
sent at a strictly earlier tick `t_s < t` (`MessageSchedule.lt_deliver`). -/
noncomputable def runState (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) :
    ℕ → P → S
  | 0, p => proto.init p
  | t + 1, p =>
      if t < cfg.env.wakeTime p then
        proto.init p
      else
        let inbox : Set (P × Msg) :=
          {sm | ∃ (t_s : ℕ) (_ : t_s < t),
            (sm.1, p, t_s) ∈ cfg.env.messages.domain ∧
            cfg.env.messages.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
            (have := Classical.propDecidable (sm.1 ∈ cfg.byz)
             if sm.1 ∈ cfg.byz then cfg.byzSend sm.1 p t_s
             else if t_s < cfg.env.wakeTime sm.1 then none
             else proto.send sm.1 (runState proto cfg t_s sm.1) p) = some sm.2}
        proto.step p (runState proto cfg t p) (cfg.env.witnessStartAt t p) inbox
termination_by t => t

/-- The message (if any) emitted by sender `s` to recipient `q` at send tick `t_s`. -/
noncomputable def sentAt (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    (t_s : ℕ) (s q : P) : Option Msg :=
  have := Classical.propDecidable (s ∈ cfg.byz)
  if s ∈ cfg.byz then cfg.byzSend s q t_s
  else if t_s < cfg.env.wakeTime s then none
  else proto.send s (runState proto cfg t_s s) q

/-- Value of `sentAt` when the sender is Byzantine. -/
theorem sentAt_of_mem_byz (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    {t_s : ℕ} {s q : P} (hs : s ∈ cfg.byz) :
    sentAt proto cfg t_s s q = cfg.byzSend s q t_s := by
  simp only [sentAt, hs, ↓reduceIte]

/-- Value of `sentAt` when a correct sender has not yet woken up (`t_s < wakeTime s`). -/
theorem sentAt_of_not_mem_byz_of_lt (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    {t_s : ℕ} {s q : P} (hs : s ∉ cfg.byz) (hw : t_s < cfg.env.wakeTime s) :
    sentAt proto cfg t_s s q = none := by
  simp only [sentAt, hs, hw, ↓reduceIte]

/-- Value of `sentAt` when a correct sender is already awake (`wakeTime s ≤ t_s`). -/
theorem sentAt_of_not_mem_byz_of_le (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    {t_s : ℕ} {s q : P} (hs : s ∉ cfg.byz) (hw : cfg.env.wakeTime s ≤ t_s) :
    sentAt proto cfg t_s s q = proto.send s (runState proto cfg t_s s) q := by
  have hnw : ¬ (t_s < cfg.env.wakeTime s) := not_lt.mpr hw
  simp only [sentAt, hs, hnw, ↓reduceIte]

/-- Value of `sentAt` for a correct sender (splitting on wake time). -/
theorem sentAt_of_not_mem_byz (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    {t_s : ℕ} {s q : P} (hs : s ∉ cfg.byz) :
    sentAt proto cfg t_s s q =
      if t_s < cfg.env.wakeTime s then none
      else proto.send s (runState proto cfg t_s s) q := by
  simp only [sentAt, hs, ↓reduceIte]

/-- The set of `(sender, message)` pairs delivered to process `p` at global tick `t`. -/
def deliveredAt (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    (t : ℕ) (p : P) : Set (P × Msg) :=
  {sm | ∃ t_s : ℕ, t_s < t ∧
    (sm.1, p, t_s) ∈ cfg.env.messages.domain ∧
    cfg.env.messages.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
    sentAt proto cfg t_s sm.1 p = some sm.2}

@[simp]
theorem runState_zero (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (p : P) :
    runState proto cfg 0 p = proto.init p := by
  rw [runState]

theorem runState_succ (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (t : ℕ) (p : P) :
    runState proto cfg (t + 1) p =
      if t < cfg.env.wakeTime p then proto.init p
      else proto.step p (runState proto cfg t p) (cfg.env.witnessStartAt t p)
        (deliveredAt proto cfg t p) := by
  rw [runState]
  split_ifs with hlt
  · rfl
  · dsimp only
    congr 1
    ext ⟨s, m⟩
    simp only [Set.mem_ofPred_eq, deliveredAt, sentAt]
    constructor
    · rintro ⟨t_s, hts, hdom, hdel, hsent⟩
      exact ⟨t_s, hts, hdom, hdel, hsent⟩
    · rintro ⟨t_s, hts, hdom, hdel, hsent⟩
      exact ⟨t_s, hts, hdom, hdel, hsent⟩

theorem mem_deliveredAt_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg)
    (t : ℕ) (p : P) (s : P) (m : Msg) :
    (s, m) ∈ deliveredAt proto cfg t p ↔
      ∃ t_s : ℕ, t_s < t ∧
        (s, p, t_s) ∈ cfg.env.messages.domain ∧
        cfg.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ) ∧
        sentAt proto cfg t_s s p = some m :=
  Iff.rfl

/-- If `(s, p, t_s) ∈ M`, `σ(s, p, t_s) = t`, and `s` sends `some m` at `t_s`, then `(s, m)` is
delivered to `p` at tick `t`. -/
theorem mem_deliveredAt_of_sentAt {proto : AsyncProtocol P S Msg} {cfg : RunConfig P Msg}
    {s p : P} {t_s t : ℕ} {m : Msg}
    (hmem : (s, p, t_s) ∈ cfg.env.messages.domain)
    (hdel : cfg.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ))
    (hsent : sentAt proto cfg t_s s p = some m) :
    (s, m) ∈ deliveredAt proto cfg t p := by
  have hlt : t_s < t := by
    have := cfg.env.messages.schedule.lt_deliver s p t_s
    rw [hdel] at this
    exact WithTop.coe_lt_coe.mp this
  exact ⟨t_s, hlt, hmem, hdel, hsent⟩

/-- Process `p` has executed `FIRE` by tick `t`. -/
def firedAt (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (t : ℕ) (p : P) : Prop :=
  proto.hasFired (runState proto cfg t p) = true

theorem firedAt_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (t : ℕ) (p : P) :
    firedAt proto cfg t p ↔ proto.hasFired (runState proto cfg t p) = true :=
  Iff.rfl

/-- Process `p` eventually executes `FIRE` in the run. -/
def fired (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (p : P) : Prop :=
  ∃ t : ℕ, firedAt proto cfg t p

theorem fired_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (p : P) :
    fired proto cfg p ↔ ∃ t : ℕ, firedAt proto cfg t p :=
  Iff.rfl

/-! ### Firing Rebels specification (`def:firing`, `main.tex:342-350`) -/

/-- **Correctness** (`def:firing` C, `main.tex:345`): if at least `2f + 1` processes witness
`START`, then every correct process eventually executes `FIRE`. -/
def SatisfiesCorrectness (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (f : ℕ) : Prop :=
  2 * f + 1 ≤ cfg.env.startSched.participating.ncard → ∀ p, p ∉ cfg.byz → fired proto cfg p

theorem satisfiesCorrectness_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) (f : ℕ) :
    SatisfiesCorrectness proto cfg f ↔
      (2 * f + 1 ≤ cfg.env.startSched.participating.ncard →
        ∀ p, p ∉ cfg.byz → fired proto cfg p) :=
  Iff.rfl

/-- **Unforgeability** (`def:firing` U, `main.tex:346`): if any correct process executes `FIRE`,
then `START` occurred at some correct process. -/
def SatisfiesUnforgeability (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) : Prop :=
  (∃ p, p ∉ cfg.byz ∧ fired proto cfg p) →
    ∃ q, q ∉ cfg.byz ∧ q ∈ cfg.env.startSched.participating

theorem satisfiesUnforgeability_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) :
    SatisfiesUnforgeability proto cfg ↔
      ((∃ p, p ∉ cfg.byz ∧ fired proto cfg p) →
        ∃ q, q ∉ cfg.byz ∧ q ∈ cfg.env.startSched.participating) :=
  Iff.rfl

/-- **Relay** (`def:firing` R, `main.tex:347`): if any correct process executes `FIRE`, then
every correct process eventually executes `FIRE`. -/
def SatisfiesRelay (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) : Prop :=
  (∃ p, p ∉ cfg.byz ∧ fired proto cfg p) → ∀ q, q ∉ cfg.byz → fired proto cfg q

theorem satisfiesRelay_iff (proto : AsyncProtocol P S Msg) (cfg : RunConfig P Msg) :
    SatisfiesRelay proto cfg ↔
      ((∃ p, p ∉ cfg.byz ∧ fired proto cfg p) → ∀ q, q ∉ cfg.byz → fired proto cfg q) :=
  Iff.rfl

/-- A uniform asynchronous Byzantine system (`main.tex:177-212, 459, 606`): specified by the
fault resilience threshold `f` and the set `envs` of admissible communication/event environments,
quantifying over all static Byzantine subsets `B` of size `≤ f` and all Byzantine behaviors. -/
structure UniformByzantineSystem (P : Type u) where
  /-- Maximum number of Byzantine processes `f`. -/
  f : ℕ
  /-- Set of admissible communication and `START`/wake environments. -/
  envs : Set (CommEnv P)

/-- A protocol solves **Firing Rebels** (without relay) in `sys` (`def:firing`, `main.tex:349`)
iff every admissible run satisfies Correctness and Unforgeability. -/
def SolvesFiringRebels (sys : UniformByzantineSystem P) (proto : AsyncProtocol P S Msg) : Prop :=
  ∀ cfg : RunConfig P Msg, cfg.env ∈ sys.envs → #cfg.byz ≤ sys.f →
    SatisfiesCorrectness proto cfg sys.f ∧ SatisfiesUnforgeability proto cfg

theorem solvesFiringRebels_iff (sys : UniformByzantineSystem P) (proto : AsyncProtocol P S Msg) :
    SolvesFiringRebels sys proto ↔
      ∀ cfg : RunConfig P Msg, cfg.env ∈ sys.envs → #cfg.byz ≤ sys.f →
        SatisfiesCorrectness proto cfg sys.f ∧ SatisfiesUnforgeability proto cfg :=
  Iff.rfl

/-- A protocol solves **Firing Rebels with Relay** in `sys` (`def:firing`, `main.tex:349`) iff
every admissible run satisfies Correctness, Unforgeability, and Relay. -/
def SolvesFiringRebelsWithRelay (sys : UniformByzantineSystem P)
    (proto : AsyncProtocol P S Msg) : Prop :=
  ∀ cfg : RunConfig P Msg, cfg.env ∈ sys.envs → #cfg.byz ≤ sys.f →
    SatisfiesCorrectness proto cfg sys.f ∧
    SatisfiesUnforgeability proto cfg ∧
    SatisfiesRelay proto cfg

theorem solvesFiringRebelsWithRelay_iff (sys : UniformByzantineSystem P)
    (proto : AsyncProtocol P S Msg) :
    SolvesFiringRebelsWithRelay sys proto ↔
      ∀ cfg : RunConfig P Msg, cfg.env ∈ sys.envs → #cfg.byz ≤ sys.f →
        SatisfiesCorrectness proto cfg sys.f ∧
        SatisfiesUnforgeability proto cfg ∧
        SatisfiesRelay proto cfg :=
  Iff.rfl

/-- Firing Rebels is solvable in `sys` iff some protocol solves it. -/
def IsFiringRebelsSolvable (sys : UniformByzantineSystem P) : Prop :=
  ∃ (S : Type u) (Msg : Type u) (proto : AsyncProtocol P S Msg), SolvesFiringRebels sys proto

theorem isFiringRebelsSolvable_iff (sys : UniformByzantineSystem P) :
    IsFiringRebelsSolvable sys ↔
      ∃ (S : Type u) (Msg : Type u) (proto : AsyncProtocol P S Msg),
        SolvesFiringRebels sys proto :=
  Iff.rfl

/-- Firing Rebels with Relay is solvable in `sys` iff some protocol solves it. -/
def IsFiringRebelsWithRelaySolvable (sys : UniformByzantineSystem P) : Prop :=
  ∃ (S : Type u) (Msg : Type u) (proto : AsyncProtocol P S Msg),
    SolvesFiringRebelsWithRelay sys proto

theorem isFiringRebelsWithRelaySolvable_iff (sys : UniformByzantineSystem P) :
    IsFiringRebelsWithRelaySolvable sys ↔
      ∃ (S : Type u) (Msg : Type u) (proto : AsyncProtocol P S Msg),
        SolvesFiringRebelsWithRelay sys proto :=
  Iff.rfl

/-! ### Local-history indistinguishability -/

/-- **Indistinguishability lemma on a closed set of correct processes**:
If two runs `cfg₁`, `cfg₂` of `proto` agree on a set `A ⊆ P` of processes (correct in both runs)
in wake times, `START` events before tick `N`, internal delivery opportunities among `A`, and
external delivered messages from outside `A` before tick `N`, then every `p ∈ A` has identical
local states in both runs at every tick `t ≤ N`. -/
theorem runState_eq_on_subset (proto : AsyncProtocol P S Msg) (cfg₁ cfg₂ : RunConfig P Msg)
    (A : Set P) (N : ℕ)
    (hcorr₁ : ∀ p ∈ A, p ∉ cfg₁.byz)
    (hcorr₂ : ∀ p ∈ A, p ∉ cfg₂.byz)
    (hwake : ∀ p ∈ A, cfg₁.env.wakeTime p = cfg₂.env.wakeTime p)
    (hstart : ∀ p ∈ A, ∀ t < N, cfg₁.env.witnessStartAt t p = cfg₂.env.witnessStartAt t p)
    (hint : ∀ s ∈ A, ∀ p ∈ A, ∀ t < N, ∀ t_s < t,
      ((s, p, t_s) ∈ cfg₁.env.messages.domain ∧
        cfg₁.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ)) ↔
      ((s, p, t_s) ∈ cfg₂.env.messages.domain ∧
        cfg₂.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ)))
    (hext : ∀ p ∈ A, ∀ t < N, ∀ s ∉ A, ∀ m : Msg,
      (∃ t_s < t, (s, p, t_s) ∈ cfg₁.env.messages.domain ∧
        cfg₁.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ) ∧
        sentAt proto cfg₁ t_s s p = some m) ↔
      (∃ t_s < t, (s, p, t_s) ∈ cfg₂.env.messages.domain ∧
        cfg₂.env.messages.schedule.deliver s p t_s = (t : WithTop ℕ) ∧
        sentAt proto cfg₂ t_s s p = some m)) :
    ∀ t ≤ N, ∀ p ∈ A, runState proto cfg₁ t p = runState proto cfg₂ t p := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htN p hpA
    cases t with
    | zero => simp [runState_zero]
    | succ t =>
      rw [runState_succ, runState_succ, hwake p hpA]
      split_ifs with hlt
      · rfl
      · have htlt : t < N := by omega
        have hst : runState proto cfg₁ t p = runState proto cfg₂ t p :=
          ih t (Nat.lt_succ_self t) (by omega) p hpA
        have hdel : deliveredAt proto cfg₁ t p = deliveredAt proto cfg₂ t p := by
          ext ⟨s, m⟩
          simp only [mem_deliveredAt_iff]
          by_cases hsA : s ∈ A
          · constructor <;> rintro ⟨t_s, hts, hdom, hdl, hsent⟩
            · have h2 := (hint s hsA p hpA t htlt t_s hts).mp ⟨hdom, hdl⟩
              refine ⟨t_s, hts, h2.1, h2.2, ?_⟩
              have hst_s : runState proto cfg₁ t_s s = runState proto cfg₂ t_s s :=
                ih t_s (by omega) (by omega) s hsA
              simpa [sentAt, hcorr₁ s hsA, hcorr₂ s hsA, hwake s hsA, hst_s] using hsent
            · have h1 := (hint s hsA p hpA t htlt t_s hts).mpr ⟨hdom, hdl⟩
              refine ⟨t_s, hts, h1.1, h1.2, ?_⟩
              have hst_s : runState proto cfg₁ t_s s = runState proto cfg₂ t_s s :=
                ih t_s (by omega) (by omega) s hsA
              simpa [sentAt, hcorr₁ s hsA, hcorr₂ s hsA, hwake s hsA, hst_s] using hsent
          · exact hext p hpA t htlt s hsA m
        rw [hst, hstart p hpA t htlt, hdel]

/-- If two runs have identical local states for process `p` at all ticks `t : ℕ`, then `p` fires
in one iff it fires in the other. -/
theorem fired_iff_of_forall_runState_eq (proto : AsyncProtocol P S Msg)
    {cfg₁ cfg₂ : RunConfig P Msg} {p : P}
    (h : ∀ t, runState proto cfg₁ t p = runState proto cfg₂ t p) :
    fired proto cfg₁ p ↔ fired proto cfg₂ p := by
  simp only [fired, firedAt, h]

/-- Non-vacuity witness: a non-degenerate uniform Byzantine system on `Fin 4` (`f = 1`,
`n = 4 ≥ 2f + 1`) with periodic complete communication `⊤^ω` and arbitrary `START` schedules is
inhabited and contains runs with both empty and full `START` sets. -/
theorem uniformByzantineSystem_nonvacuous :
    ∃ sys : UniformByzantineSystem (Fin 4),
      sys.f = 1 ∧
      2 * sys.f + 1 < Fintype.card (Fin 4) ∧
      ∃ e₁ e₂ : CommEnv (Fin 4),
        e₁ ∈ sys.envs ∧ e₂ ∈ sys.envs ∧
        e₁.startSched.participating = ∅ ∧
        2 * sys.f + 1 ≤ e₂.startSched.participating.ncard := by
  let e₁ : CommEnv (Fin 4) :=
    ⟨periodicFragment (⊤ : Digraph (Fin 4)), EventSchedule.empty, fun _ ↦ 0⟩
  let e₂ : CommEnv (Fin 4) :=
    ⟨periodicFragment (⊤ : Digraph (Fin 4)), EventSchedule.constAt Finset.univ 0, fun _ ↦ 0⟩
  refine ⟨⟨1, {e₁, e₂}⟩, rfl, by decide, e₁, e₂, by simp, by simp, ?_, ?_⟩
  · simp [e₁]
  · simp [e₂]

end Execution

end Papers.arxiv_2310_12615
