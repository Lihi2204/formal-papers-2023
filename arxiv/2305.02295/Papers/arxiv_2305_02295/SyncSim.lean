module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.Models
public import CslibFrontier.Computability.Distributed.ABD.Protocol

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Synchronizer (`fail-to-receive ≤ FLP`) and ABD Atomic Register Bridge

Formalizes Section 3.2.1 (`fail-to-receive ≤ FLP`, `main.tex:336-353`) and the `t = 1`
specialization of the ABD atomic-register protocol (`main.tex:149`,
`Cslib.Distributed.ABD.implementsAtomicRegister_abd`) from Eli Gafni and Giuliano Losa,
*"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`).

## Main definitions

- `SyncSimState`, `syncBroadcast`, `syncBufferUpdate`, `syncCompile`: the FLP synchronizer
  simulating any synchronous fail-to-receive algorithm (`main.tex:336-348`).

## Main results

- `ftr_simulates_by_flp` (`main.tex:336-353`): for `n ≥ 2`, `Simulates P .ftr .flp`.
- `abd_oneResilient_atomicRegister` (`main.tex:149`): for `n > 2`, the upstream ABD protocol
  implements a 1-resilient MWMR atomic register.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Part 1: Synchronizer (`fail-to-receive ≤ FLP`, `main.tex:336-353`) -/

/-- Local state of the FLP synchronizer simulating a synchronous fail-to-receive algorithm
(`main.tex:338`). -/
@[ext] structure SyncSimState (P : Type u) (S M : Type*) where
  /-- Current simulated round (0-indexed; corresponds to round `round + 1` in prose). -/
  round : ℕ
  /-- Whether the process has entered round `0` and broadcast its initial round message. -/
  entered : Bool
  /-- Simulated internal state at the start of `round`. -/
  sim : S
  /-- Message buffer mapping `(round, sender)` to received payload. -/
  buf : ℕ → P → Option M

/-- Broadcast a message to every process other than `p`. -/
noncomputable def syncBroadcast {P : Type u} {M : Type*} [Fintype P] [DecidableEq P]
    (p : P) (r : ℕ) (m : M) : List (P × (ℕ × M)) :=
  (Finset.univ.erase p).toList.map fun q => (q, (r, m))

/-- Every other process `q ≠ p` receives `⟨p, q, (r, m)⟩` in
`flpOutMsgs p (syncBroadcast p r m)`. -/
theorem mem_flpOutMsgs_syncBroadcast {P : Type u} {M : Type*} [Fintype P] [DecidableEq P]
    {p q : P} (hq : q ≠ p) (r : ℕ) (m : M) :
    (⟨p, q, (r, m)⟩ : FlpMsg P (ℕ × M)) ∈ flpOutMsgs p (syncBroadcast p r m) := by
  rw [mem_flpOutMsgs_iff]
  refine ⟨rfl, hq, ?_⟩
  simp only [syncBroadcast, List.mem_map]
  exact ⟨q, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩), rfl⟩

/-- Every message in `flpOutMsgs p (syncBroadcast p r m)` has sender `p`, receiver `≠ p`, and
payload `(r, m)`. -/
theorem mem_flpOutMsgs_syncBroadcast_iff {P : Type u} {M : Type*} [Fintype P] [DecidableEq P]
    {p : P} {r : ℕ} {m : M} {msg : FlpMsg P (ℕ × M)} :
    msg ∈ flpOutMsgs p (syncBroadcast p r m) ↔
      msg.src = p ∧ msg.dest ≠ p ∧ msg.body = (r, m) := by
  constructor
  · intro hm
    rcases mem_flpOutMsgs_iff.mp hm with ⟨hsrc, hne, hmem⟩
    simp only [syncBroadcast, List.mem_map] at hmem
    rcases hmem with ⟨q, _, hEq⟩
    exact ⟨hsrc, hne, (Prod.mk.inj hEq).2.symm⟩
  · rcases msg with ⟨src, dest, body⟩
    rintro ⟨rfl, hne, rfl⟩
    exact mem_flpOutMsgs_syncBroadcast hne r m

/-- Update a synchronizer buffer with an optionally received message: discard messages from past
rounds (`r' < st.round`) or from self, otherwise store in the buffer (`main.tex:343`). -/
@[expose] def syncBufferUpdate {P : Type u} {S M : Type*} [DecidableEq P]
    (p : P) (st : SyncSimState P S M) (recv : Option (FlpMsg P (ℕ × M))) :
    ℕ → P → Option M :=
  match recv with
  | none => st.buf
  | some msg =>
    if st.round ≤ msg.body.1 ∧ msg.src ≠ p then
      fun r' s => if r' = msg.body.1 ∧ s = msg.src then some msg.body.2 else st.buf r' s
    else
      st.buf

/-- The synchronizer FLP algorithm compiling any synchronous fail-to-receive algorithm `A`
(`main.tex:336-348`). -/
noncomputable def syncCompile {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : SyncAlg P V S M) :
    FlpAlg P V (SyncSimState P S M) (ℕ × M) where
  init p v := ⟨0, false, A.init p v, fun _ _ => none⟩
  step p v st recv :=
    let buf₁ := syncBufferUpdate p st recv
    if st.entered = false then
      ⟨⟨st.round, true, st.sim, buf₁⟩, none, syncBroadcast p st.round (A.send p v st.sim)⟩
    else
      let ready := Finset.univ.filter fun s => s ≠ p ∧ (buf₁ st.round s).isSome
      if Fintype.card P - 2 ≤ ready.card then
        let simRecv := fun s => if s = p then none else buf₁ st.round s
        let sim' := A.update p v st.sim simRecv
        let out' := A.output p v st.sim simRecv
        ⟨⟨st.round + 1, true, sim', buf₁⟩, out',
          syncBroadcast p (st.round + 1) (A.send p v sim')⟩
      else
        ⟨⟨st.round, true, st.sim, buf₁⟩, none, []⟩

/-- Predicate asserting that process `p` advances from simulated round `r` to `r + 1` at FLP
step `k`. -/
private def SyncAdvancesAt {P : Type u} {V : Type v} {S M : Type*}
    (cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M)))
    (k : ℕ) (p : P) (r : ℕ) : Prop :=
  ((cs k).proc p).internal.round = r ∧ ((cs (k + 1)).proc p).internal.round = r + 1

private theorem syncStep_round_mono {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P V S M} {act : FlpAction P (ℕ × M)}
    {c c' : FlpConfig P V (SyncSimState P S M) (ℕ × M)}
    (hstep : (syncCompile A).Step act c c') (q : P) :
    ((c.proc q).internal.round ≤ (c'.proc q).internal.round) ∧
    ((c'.proc q).internal.round ≤ (c.proc q).internal.round + 1) ∧
    ((c.proc q).internal.entered = true → (c'.proc q).internal.entered = true) := by
  by_cases hq : q = act.1
  · subst hq
    rcases hstep with ⟨hproc, _⟩
    rw [hproc, Function.update_self]
    dsimp only [syncCompile]
    split_ifs <;> simp_all
  · rw [hstep.proc_of_ne hq]
    exact ⟨le_rfl, Nat.le_succ _, id⟩

private theorem syncExec_round_mono {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P V S M} {inp : P → V}
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) (q : P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ((cs k₁).proc q).internal.round ≤ ((cs k₂).proc q).internal.round := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (syncStep_round_mono (adm.step _) q).1

private theorem syncExec_entered_mono {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P V S M} {inp : P → V}
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) (q : P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (he : ((cs k₁).proc q).internal.entered = true) :
    ((cs k₂).proc q).internal.entered = true := by
  induction hk with
  | refl => exact he
  | step _ ih => exact (syncStep_round_mono (adm.step _) q).2.2 ih

private theorem syncAdvancesAt_unique {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P V S M} {inp : P → V}
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) {p : P} {r k₁ k₂ : ℕ}
    (h₁ : SyncAdvancesAt cs k₁ p r) (h₂ : SyncAdvancesAt cs k₂ p r) : k₁ = k₂ := by
  rcases h₁ with ⟨h1a, h1b⟩
  rcases h₂ with ⟨h2a, h2b⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := syncExec_round_mono adm p (Nat.succ_le_of_lt hlt)
    change ((cs (k₁ + 1)).proc p).internal.round ≤ ((cs k₂).proc p).internal.round at hle
    omega
  · have hle := syncExec_round_mono adm p (Nat.succ_le_of_lt hgt)
    change ((cs (k₂ + 1)).proc p).internal.round ≤ ((cs k₁).proc p).internal.round at hle
    omega

/-- Extract the induced fail-to-receive adversary schedule from an admissible FLP execution of
`syncCompile A`. -/
private noncomputable def syncInducedFtrAdv {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P]
    (cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M)))
    (acts : Cslib.ωSequence (FlpAction P (ℕ × M))) : FtrAdv P := by
  classical
  exact fun r p =>
    if h : ∃ k, SyncAdvancesAt cs k p r then
      let k := Classical.choose h
      let buf₁ := syncBufferUpdate p ((cs k).proc p).internal (acts k).2
      if hm : ∃ s, s ≠ p ∧ buf₁ r s = none then
        some (Classical.choose hm)
      else
        none
    else
      none

private theorem syncUniqueMissing {P : Type u} {M : Type*} [Fintype P] [DecidableEq P]
    {p : P} {f : P → Option M}
    (hcard : Fintype.card P - 2 ≤ (Finset.univ.filter fun s => s ≠ p ∧ (f s).isSome).card)
    {s₁ s₂ : P} (h₁ne : s₁ ≠ p) (h₁ : f s₁ = none) (h₂ne : s₂ ≠ p) (h₂ : f s₂ = none) :
    s₁ = s₂ := by
  by_contra hne
  let ready := Finset.univ.filter fun s => s ≠ p ∧ (f s).isSome
  have hCardReady : Fintype.card P - 2 ≤ ready.card := hcard
  have hSub : ready ⊆ ((Finset.univ.erase p).erase s₁).erase s₂ := by
    intro s hs
    simp only [ready, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
      ⟨hs.1, Finset.mem_univ s⟩⟩⟩
    · intro hEq; subst hEq; simp [h₂] at hs
    · intro hEq; subst hEq; simp [h₁] at hs
  have hLe := Finset.card_le_card hSub
  have hs₁Mem : s₁ ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨h₁ne, Finset.mem_univ _⟩
  have hs₂Mem : s₂ ∈ (Finset.univ.erase p).erase s₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_erase.mpr ⟨h₂ne, Finset.mem_univ _⟩⟩
  rw [Finset.card_erase_of_mem hs₂Mem, Finset.card_erase_of_mem hs₁Mem,
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hLe
  have h3 : 3 ≤ Fintype.card P := by
    have hSub3 : ({p, s₁, s₂} : Finset P).card ≤ Fintype.card P := Finset.card_le_univ _
    have hEq3 : ({p, s₁, s₂} : Finset P).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [h₁ne.symm, h₂ne.symm]
    omega
  omega

/-- Core safety invariant of `syncCompile`: every process's simulated state and output match
`A.ftrExec inp (syncInducedFtrAdv cs acts)` at its current round, and all buffered and in-flight
messages carry exact `A.send` payloads of that execution. -/
private theorem syncCompile_safety {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : SyncAlg P V S M) (inp : P → V)
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) :
    let adv := syncInducedFtrAdv cs acts
    ∀ k : ℕ,
      (∀ q : P,
        let st := (cs k).proc q
        let cSim := A.ftrExec inp adv st.internal.round q
        st.input = cSim.input ∧ st.internal.sim = cSim.internal ∧ st.out = cSim.out) ∧
      (∀ q r' s payload, ((cs k).proc q).internal.buf r' s = some payload →
        s ≠ q ∧ payload = A.send s (A.ftrExec inp adv r' s).input
          (A.ftrExec inp adv r' s).internal) ∧
      (∀ m ∈ (cs k).pool,
        m.src ≠ m.dest ∧ m.body.2 = A.send m.src (A.ftrExec inp adv m.body.1 m.src).input
          (A.ftrExec inp adv m.body.1 m.src).internal) := by
  intro adv k
  induction k with
  | zero =>
    rw [adm.init]
    refine ⟨fun q => ?_, fun q r' s payload h => ?_, fun m hm => ?_⟩
    · simp [syncCompile]
    · simp [syncCompile] at h
    · simp at hm
  | succ k ih =>
    rcases ih with ⟨ihProc, ihBuf, ihPool⟩
    have hStep := adm.step k
    set p := (acts k).1
    set recv := (acts k).2
    set st := (cs k).proc p
    set buf₁ := syncBufferUpdate p st.internal recv
    -- Step 1: `buf₁` preserves buffer payload correctness.
    have hBuf₁ : ∀ r' s payload, buf₁ r' s = some payload →
        s ≠ p ∧ payload = A.send s (A.ftrExec inp adv r' s).input
          (A.ftrExec inp adv r' s).internal := by
      intro r' s payload hEq
      cases hrecv : recv with
      | none =>
        simp only [buf₁, hrecv, syncBufferUpdate] at hEq
        exact ihBuf p r' s payload hEq
      | some msg =>
        have hmsgPool : msg ∈ (cs k).pool := by
          rcases hStep with ⟨_, hpool⟩
          simp only [recv, hrecv] at hpool
          rcases hpool with ⟨_, rest, hEqP, _⟩
          rw [hEqP]; exact Multiset.mem_cons_self _ _
        have hmsgOk := ihPool msg hmsgPool
        simp only [buf₁, hrecv, syncBufferUpdate] at hEq
        by_cases hcond : st.internal.round ≤ msg.body.1 ∧ msg.src ≠ p
        · rw [ite_eq_left hcond] at hEq
          by_cases hmatch : r' = msg.body.1 ∧ s = msg.src
          · rw [ite_eq_left hmatch] at hEq
            rcases hmatch with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hEq
            subst hEq
            exact ⟨hcond.2, hmsgOk.2⟩
          · rw [ite_eq_right hmatch] at hEq
            exact ihBuf p r' s payload hEq
        · rw [ite_eq_right hcond] at hEq
          exact ihBuf p r' s payload hEq
    -- Step 2: check the three branches of `syncCompile`.
    rcases hStep with ⟨hprocEq, hpoolEq⟩
    have hPoolOfOut : ∀ (outgoing : List (P × (ℕ × M))),
        (∀ m ∈ flpOutMsgs p outgoing,
          m.src ≠ m.dest ∧ m.body.2 = A.send m.src (A.ftrExec inp adv m.body.1 m.src).input
            (A.ftrExec inp adv m.body.1 m.src).internal) →
        ((cs (k + 1)).pool = (cs k).pool + flpOutMsgs p outgoing ∨
          ∃ rest, (cs k).pool =
              (recv.getD ⟨p, p, (0, A.send p st.input st.internal.sim)⟩) ::ₘ rest ∧
            (cs (k + 1)).pool = rest + flpOutMsgs p outgoing) →
        ∀ m ∈ (cs (k + 1)).pool,
          m.src ≠ m.dest ∧ m.body.2 = A.send m.src (A.ftrExec inp adv m.body.1 m.src).input
            (A.ftrExec inp adv m.body.1 m.src).internal := by
      intro outgoing hOut hPl m hm
      rcases hPl with hPl | ⟨rest, hCons, hPl⟩
      · rw [hPl, Multiset.mem_add] at hm
        rcases hm with hm | hm
        · exact ihPool m hm
        · exact hOut m hm
      · rw [hPl, Multiset.mem_add] at hm
        rcases hm with hm | hm
        · exact ihPool m (by rw [hCons]; exact Multiset.mem_cons_of_mem hm)
        · exact hOut m hm
    have hPoolRel : ∀ outgoing,
        outgoing = ((syncCompile A).step p st.input st.internal recv).outgoing →
        ((cs (k + 1)).pool = (cs k).pool + flpOutMsgs p outgoing ∨
          ∃ rest, (cs k).pool =
              (recv.getD ⟨p, p, (0, A.send p st.input st.internal.sim)⟩) ::ₘ rest ∧
            (cs (k + 1)).pool = rest + flpOutMsgs p outgoing) := by
      intro outgoing hOutEq
      rw [hOutEq]
      cases hrecv : recv with
      | none =>
        simp only [recv, hrecv] at hpoolEq
        exact Or.inl hpoolEq
      | some msg =>
        simp only [recv, hrecv] at hpoolEq
        rcases hpoolEq with ⟨_, rest, h1, h2⟩
        exact Or.inr ⟨rest, h1, h2⟩
    have hp0 : st.input = (A.ftrExec inp adv st.internal.round p).input ∧
        st.internal.sim = (A.ftrExec inp adv st.internal.round p).internal ∧
        st.out = (A.ftrExec inp adv st.internal.round p).out := ihProc p
    by_cases hEnt : st.internal.entered = false
    · -- Branch 1: `entered = false`, process enters its current round and broadcasts.
      have hRes : (syncCompile A).step p st.input st.internal recv =
          ⟨⟨st.internal.round, true, st.internal.sim, buf₁⟩, none,
            syncBroadcast p st.internal.round (A.send p st.input st.internal.sim)⟩ := by
        simp [syncCompile, buf₁, hEnt]
      refine ⟨fun q => ?_, fun q r' s payload hEq => ?_, ?_⟩
      · by_cases hqp : q = p
        · rw [hqp, hprocEq]
          have hUpd : Function.update (cs k).proc p
              ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                writeOnce st.out ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p =
              ⟨st.input, ⟨st.internal.round, true, st.internal.sim, buf₁⟩, st.out⟩ := by
            rw [Function.update_self, hRes]; simp
          change (Function.update (cs k).proc p
              ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                writeOnce st.out
                  ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).input = _ ∧ _
          rw [hUpd]
          exact hp0
        · rw [hprocEq, Function.update_of_ne hqp]
          exact ihProc q
      · by_cases hqp : q = p
        · rw [hqp, hprocEq] at hEq
          change (Function.update (cs k).proc p
              ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                writeOnce st.out
                  ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).internal.buf
              r' s = some payload at hEq
          rw [Function.update_self, hRes] at hEq
          rw [hqp]
          exact hBuf₁ r' s payload hEq
        · rw [hprocEq, Function.update_of_ne hqp] at hEq
          exact ihBuf q r' s payload hEq
      · apply hPoolOfOut (syncBroadcast p st.internal.round (A.send p st.input st.internal.sim))
        · intro m hm
          rw [mem_flpOutMsgs_syncBroadcast_iff] at hm
          rcases hm with ⟨hsrc, hdest, hbody⟩
          refine ⟨by rw [hsrc]; exact hdest.symm, ?_⟩
          rw [hbody, hsrc, hp0.1, hp0.2.1]
        · exact hPoolRel _ (by simp [hRes])
    · -- Branch 2 & 3: `st.internal.entered = true`.
      let ready := Finset.univ.filter fun s => s ≠ p ∧ (buf₁ st.internal.round s).isSome
      by_cases hReady : Fintype.card P - 2 ≤ ready.card
      · -- Branch 2: advances from `r := st.internal.round` to `r + 1`.
        set r := st.internal.round
        let simRecv := fun s => if s = p then none else buf₁ r s
        let sim' := A.update p st.input st.internal.sim simRecv
        let out' := A.output p st.input st.internal.sim simRecv
        have hRes : (syncCompile A).step p st.input st.internal recv =
            ⟨⟨r + 1, true, sim', buf₁⟩, out',
              syncBroadcast p (r + 1) (A.send p st.input sim')⟩ := by
          simp only [syncCompile, hEnt]
          change (if Fintype.card P - 2 ≤ ready.card then _ else _) = _
          rw [ite_eq_left hReady]
        have hAdvAt : SyncAdvancesAt cs k p r := by
          refine ⟨rfl, ?_⟩
          rw [hprocEq]
          change (Function.update (cs k).proc p _ p).internal.round = r + 1
          rw [Function.update_self, hRes]
        -- Show `simRecv = A.ftrRecv (adv r) (A.ftrExec inp adv r) p`.
        have hSimRecv : simRecv = A.ftrRecv (adv r) (A.ftrExec inp adv r) p := by
          funext s
          by_cases hsp : s = p
          · subst hsp; simp [simRecv]
          · have hEx : ∃ k', SyncAdvancesAt cs k' p r := ⟨k, hAdvAt⟩
            have hChooseK : Classical.choose hEx = k :=
              syncAdvancesAt_unique adm (Classical.choose_spec hEx) hAdvAt
            have hAdvEq : adv r p =
                if hm : ∃ s', s' ≠ p ∧ buf₁ r s' = none then some (Classical.choose hm)
                else none := by
              classical
              change (if h : ∃ k', SyncAdvancesAt cs k' p r then _ else none) = _
              rw [dite_eq_left hEx]
              simp only [hChooseK, buf₁, st, p, recv]
            cases hBufS : buf₁ r s with
            | none =>
              have hMissing : ∃ s', s' ≠ p ∧ buf₁ r s' = none := ⟨s, hsp, hBufS⟩
              have hChooseS : Classical.choose hMissing = s := by
                have hSpec := Classical.choose_spec hMissing
                exact syncUniqueMissing hReady hSpec.1 hSpec.2 hsp hBufS
              have hAdvS : adv r p = some s := by
                rw [hAdvEq, dite_eq_left hMissing, hChooseS]
              rw [SyncAlg.ftrRecv_of_miss _ _ hAdvS]; simp [simRecv, hsp, hBufS]
            | some payload =>
              have hPayload := hBuf₁ r s payload hBufS
              have hAdvNe : adv r p ≠ some s := by
                rw [hAdvEq]
                split_ifs with hm
                · intro hEq
                  have hChooseEq : Classical.choose hm = s := Option.some.inj hEq
                  have hSpec := Classical.choose_spec hm
                  rw [hChooseEq] at hSpec
                  simp [hBufS] at hSpec
                · simp
              rw [SyncAlg.ftrRecv_of_ne_of_ne_miss _ _ hsp hAdvNe]
              simp only [simRecv, hsp, ↓reduceIte, hBufS, Option.some.injEq]
              exact hPayload.2
        have hSimNext : A.ftrExec inp adv (r + 1) p = A.ftrStep (adv r) (A.ftrExec inp adv r) p :=
          rfl
        have hp1 : st.input = (A.ftrExec inp adv (r + 1) p).input ∧
            sim' = (A.ftrExec inp adv (r + 1) p).internal ∧
            writeOnce st.out out' = (A.ftrExec inp adv (r + 1) p).out := by
          rw [hSimNext, SyncAlg.ftrStep_input, SyncAlg.ftrStep_internal, SyncAlg.ftrStep_out]
          simp only [sim', out', hSimRecv]
          exact ⟨hp0.1, by rw [hp0.1, hp0.2.1], by rw [hp0.1, hp0.2.1, hp0.2.2]⟩
        refine ⟨fun q => ?_, fun q r' s payload hEq => ?_, ?_⟩
        · by_cases hqp : q = p
          · rw [hqp, hprocEq]
            change (Function.update (cs k).proc p
                ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                  writeOnce st.out
                    ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).input = _ ∧ _
            rw [Function.update_self, hRes]
            exact hp1
          · rw [hprocEq, Function.update_of_ne hqp]
            exact ihProc q
        · by_cases hqp : q = p
          · rw [hqp, hprocEq] at hEq
            change (Function.update (cs k).proc p
                ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                  writeOnce st.out
                    ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).internal.buf
                r' s = some payload at hEq
            rw [Function.update_self, hRes] at hEq
            rw [hqp]
            exact hBuf₁ r' s payload hEq
          · rw [hprocEq, Function.update_of_ne hqp] at hEq
            exact ihBuf q r' s payload hEq
        · apply hPoolOfOut (syncBroadcast p (r + 1) (A.send p st.input sim'))
          · intro m hm
            rw [mem_flpOutMsgs_syncBroadcast_iff] at hm
            rcases hm with ⟨hsrc, hdest, hbody⟩
            refine ⟨by rw [hsrc]; exact hdest.symm, ?_⟩
            rw [hbody, hsrc, hp1.1, hp1.2.1]
          · exact hPoolRel _ (by simp [hRes])
      · -- Branch 3: waits in `st.internal.round`, no outgoing messages.
        have hRes : (syncCompile A).step p st.input st.internal recv =
            ⟨⟨st.internal.round, true, st.internal.sim, buf₁⟩, none, []⟩ := by
          simp only [syncCompile, hEnt]
          change (if Fintype.card P - 2 ≤ ready.card then _ else _) = _
          rw [ite_eq_right hReady]
        refine ⟨fun q => ?_, fun q r' s payload hEq => ?_, ?_⟩
        · by_cases hqp : q = p
          · rw [hqp, hprocEq]
            have hUpd : Function.update (cs k).proc p
                ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                  writeOnce st.out ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p =
                ⟨st.input, ⟨st.internal.round, true, st.internal.sim, buf₁⟩, st.out⟩ := by
              rw [Function.update_self, hRes]; simp
            change (Function.update (cs k).proc p
                ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                  writeOnce st.out
                    ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).input = _ ∧ _
            rw [hUpd]
            exact hp0
          · rw [hprocEq, Function.update_of_ne hqp]
            exact ihProc q
        · by_cases hqp : q = p
          · rw [hqp, hprocEq] at hEq
            change (Function.update (cs k).proc p
                ⟨st.input, ((syncCompile A).step p st.input st.internal recv).nextInternal,
                  writeOnce st.out
                    ((syncCompile A).step p st.input st.internal recv).nextOut⟩ p).internal.buf
                r' s = some payload at hEq
            rw [Function.update_self, hRes] at hEq
            rw [hqp]
            exact hBuf₁ r' s payload hEq
          · rw [hprocEq, Function.update_of_ne hqp] at hEq
            exact ihBuf q r' s payload hEq
        · apply hPoolOfOut []
          · intro m hm; simp at hm
          · exact hPoolRel _ (by simp [hRes])

/-- Buffer entries for round `r` persist once populated. -/
private theorem syncExec_buf_mono {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P V S M} {inp : P → V}
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) (q s : P) (r : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hIs : (((cs k₁).proc q).internal.buf r s).isSome = true) :
    (((cs k₂).proc q).internal.buf r s).isSome = true := by
  induction hk with
  | refl => exact hIs
  | step _ ih =>
    rename_i k _
    by_cases hq : q = (acts k).1
    · rcases adm.step k with ⟨hproc, _⟩
      rw [hproc, hq, Function.update_self]
      have hBufStep : ∀ st recv,
          ((syncCompile A).step (acts k).1
            ((cs k).proc (acts k).1).input st recv).nextInternal.buf =
            syncBufferUpdate (acts k).1 st recv := by
        intro st recv
        dsimp only [syncCompile]
        split_ifs <;> rfl
      rw [hBufStep]
      subst hq
      cases hrecv : (acts k).2 with
      | none => simpa [syncBufferUpdate] using ih
      | some msg =>
        dsimp only [syncBufferUpdate]
        by_cases hcond : ((cs k).proc (acts k).1).internal.round ≤ msg.body.1 ∧
            msg.src ≠ (acts k).1
        · rw [ite_eq_left hcond]
          by_cases hm : r = msg.body.1 ∧ s = msg.src
          · rw [ite_eq_left hm]; rfl
          · rw [ite_eq_right hm]; exact ih
        · rw [ite_eq_right hcond]; exact ih
    · rw [(adm.step k).proc_of_ne hq]
      exact ih

/-- Liveness of the synchronizer (`main.tex:345-352`): every non-faulty process enters every
simulated round `r` and broadcasts its round-`r` message to all other processes. -/
private theorem syncCompile_liveness {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : SyncAlg P V S M) (inp : P → V)
    {cs : Cslib.ωSequence (FlpConfig P V (SyncSimState P S M) (ℕ × M))}
    {acts : Cslib.ωSequence (FlpAction P (ℕ × M))}
    (adm : FlpAdmissible (syncCompile A) inp cs acts) :
    ∀ r : ℕ, ∀ p : P, FlpLive p acts →
      ∃ k, r ≤ ((cs k).proc p).internal.round ∧ ((cs k).proc p).internal.entered = true ∧
        ∀ q ≠ p, ∃ kq m, ⟨p, q, (r, m)⟩ ∈ (cs kq).pool := by
  intro r
  induction r with
  | zero =>
    intro p hLive
    rcases hLive 0 with ⟨k, _, hpk⟩
    classical
    let k₀ := Nat.find (⟨k, hpk⟩ : ∃ j, (acts j).1 = p)
    have hk₀ : (acts k₀).1 = p := Nat.find_spec (⟨k, hpk⟩ : ∃ j, (acts j).1 = p)
    have hBefore : ∀ j ≤ k₀,
        ((cs j).proc p).internal.entered = false ∧ ((cs j).proc p).internal.round = 0 := by
      intro j hj
      induction j with
      | zero => rw [adm.init]; simp [syncCompile]
      | succ j ihj =>
        have hlt : j < k₀ := Nat.lt_of_succ_le hj
        have hne : (acts j).1 ≠ p := Nat.find_min (⟨k, hpk⟩ : ∃ j, (acts j).1 = p) hlt
        rw [(adm.step j).proc_of_ne (Ne.symm hne)]
        exact ihj (Nat.le_of_lt hlt)
    have hEntF : ((cs k₀).proc p).internal.entered = false := (hBefore k₀ le_rfl).1
    have hRnd0 : ((cs k₀).proc p).internal.round = 0 := (hBefore k₀ le_rfl).2
    rcases adm.step k₀ with ⟨hproc, hpool⟩
    refine ⟨k₀ + 1, Nat.zero_le _, ?_, ?_⟩
    · rw [hproc, ← hk₀, Function.update_self]
      simp [syncCompile, hk₀, hEntF]
    · intro q hqp
      refine ⟨k₀ + 1, A.send p ((cs k₀).proc p).input ((cs k₀).proc p).internal.sim, ?_⟩
      have hOut : ((syncCompile A).step p ((cs k₀).proc p).input ((cs k₀).proc p).internal
          (acts k₀).2).outgoing =
          syncBroadcast p 0 (A.send p ((cs k₀).proc p).input ((cs k₀).proc p).internal.sim) := by
        simp [syncCompile, hEntF, hRnd0]
      have hMemOut : (⟨p, q, (0, A.send p ((cs k₀).proc p).input
          ((cs k₀).proc p).internal.sim)⟩ : FlpMsg P (ℕ × M)) ∈
          flpOutMsgs p ((syncCompile A).step p ((cs k₀).proc p).input
            ((cs k₀).proc p).internal (acts k₀).2).outgoing := by
        rw [hOut]
        exact mem_flpOutMsgs_syncBroadcast hqp 0 _
      cases hrecv : (acts k₀).2 with
      | none =>
        simp only [hk₀, hrecv] at hpool
        rw [hpool, Multiset.mem_add]
        exact Or.inr (by simpa [hrecv] using hMemOut)
      | some msg =>
        simp only [hk₀, hrecv] at hpool
        rcases hpool with ⟨_, rest, _, hpl⟩
        rw [hpl, Multiset.mem_add]
        exact Or.inr (by simpa [hrecv] using hMemOut)
  | succ r ih =>
    intro q hLiveQ
    have hqR : ∃ kq, r ≤ ((cs kq).proc q).internal.round ∧
        ((cs kq).proc q).internal.entered = true := by
      rcases ih q hLiveQ with ⟨kq, hr, he, _⟩
      exact ⟨kq, hr, he⟩
    have hRecvLive : ∀ p : P, p ≠ q → FlpLive p acts →
        ∃ kp, r + 1 ≤ ((cs kp).proc q).internal.round ∨
          (((cs kp).proc q).internal.buf r p).isSome = true := by
      intro p hpq hLiveP
      rcases ih p hLiveP with ⟨_, _, _, hBcast⟩
      rcases hBcast q (Ne.symm hpq) with ⟨km, m, hmPool⟩
      rcases adm.fairDelivery q hLiveQ ⟨p, q, (r, m)⟩ km rfl hmPool with ⟨j, _, hjAct⟩
      refine ⟨j + 1, ?_⟩
      by_cases hgt : r < ((cs j).proc q).internal.round
      · left
        exact Nat.succ_le_of_lt (hgt.trans_le (syncStep_round_mono (adm.step j) q).1)
      · right
        have hle : ((cs j).proc q).internal.round ≤ r := Nat.le_of_not_lt hgt
        rcases adm.step j with ⟨hproc, _⟩
        have hj1 : (acts j).1 = q := by rw [hjAct]
        have hj2 : (acts j).2 = some ⟨p, q, (r, m)⟩ := by rw [hjAct]
        rw [hproc, ← hj1, Function.update_self]
        have hBufStep : ∀ st recv,
            ((syncCompile A).step q ((cs j).proc q).input st recv).nextInternal.buf =
              syncBufferUpdate q st recv := by
          intro st recv; dsimp only [syncCompile]; split_ifs <;> rfl
        rw [hj1, hBufStep, hj2]
        simp [syncBufferUpdate, hle, hpq]
    classical
    let liveOthers : Finset P := Finset.univ.filter fun p => p ≠ q ∧ FlpLive p acts
    have hCardLive : Fintype.card P - 2 ≤ liveOthers.card := by
      by_cases hCrash : ∃ f, f ≠ q ∧ ¬ FlpLive f acts
      · rcases hCrash with ⟨f, hfq, hfCrash⟩
        have hSub : (Finset.univ.erase q).erase f ⊆ liveOthers := by
          intro p hp
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
          simp only [liveOthers, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hp.2, ?_⟩
          by_contra hpCrash
          exact hp.1 (adm.atMostOneCrash p f hpCrash hfCrash)
        have hLe := Finset.card_le_card hSub
        have hfMem : f ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hfq, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hfMem, Finset.card_erase_of_mem (Finset.mem_univ q),
          Finset.card_univ] at hLe
        omega
      · push Not at hCrash
        have hSub : Finset.univ.erase q ⊆ liveOthers := by
          intro p hp
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hCrash p hp⟩
        have hLe := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ] at hLe
        omega
    have hBound : ∃ K, r ≤ ((cs K).proc q).internal.round ∧
        ((cs K).proc q).internal.entered = true ∧
        (r + 1 ≤ ((cs K).proc q).internal.round ∨
          ∀ p ∈ liveOthers, (((cs K).proc q).internal.buf r p).isSome = true) := by
      rcases hqR with ⟨kq, hqRound, hqEnt⟩
      let kpOf : P → ℕ := fun p =>
        if h : p ≠ q ∧ FlpLive p acts then Classical.choose (hRecvLive p h.1 h.2) else 0
      let K := max kq (liveOthers.sup kpOf)
      have hkqK : kq ≤ K := le_max_left _ _
      refine ⟨K, hqRound.trans (syncExec_round_mono adm q hkqK),
        syncExec_entered_mono adm q hkqK hqEnt, ?_⟩
      by_cases hAlready : r + 1 ≤ ((cs K).proc q).internal.round
      · exact Or.inl hAlready
      · right
        intro p hp
        have hp' : p ≠ q ∧ FlpLive p acts := (Finset.mem_filter.mp hp).2
        have hkpLe : kpOf p ≤ K := (Finset.le_sup hp).trans (le_max_right _ _)
        have hSpec := Classical.choose_spec (hRecvLive p hp'.1 hp'.2)
        have hkpEq : kpOf p = Classical.choose (hRecvLive p hp'.1 hp'.2) := dite_eq_left hp'
        rw [← hkpEq] at hSpec
        rcases hSpec with hgt | hbuf
        · exact absurd (hgt.trans (syncExec_round_mono adm q hkpLe)) hAlready
        · exact syncExec_buf_mono adm q p r hkpLe hbuf
    rcases hBound with ⟨K, hKRound, hKEnt, hKReady⟩
    have hReachSucc : ∃ k₁, r + 1 ≤ ((cs k₁).proc q).internal.round := by
      rcases hKReady with hAlready | hAllBuf
      · exact ⟨K, hAlready⟩
      · rcases hLiveQ K with ⟨j, hKj, hjq⟩
        by_cases hgt : r + 1 ≤ ((cs j).proc q).internal.round
        · exact ⟨j, hgt⟩
        · refine ⟨j + 1, ?_⟩
          have hjRound : ((cs j).proc q).internal.round = r := by
            have h1 := hKRound.trans (syncExec_round_mono adm q hKj)
            omega
          have hjEnt : ((cs j).proc q).internal.entered = true :=
            syncExec_entered_mono adm q hKj hKEnt
          let buf₁ := syncBufferUpdate q ((cs j).proc q).internal (acts j).2
          have hSubReady :
              liveOthers ⊆ Finset.univ.filter (fun s => s ≠ q ∧ (buf₁ r s).isSome) := by
            intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            have hIs : (((cs j).proc q).internal.buf r p).isSome = true :=
              syncExec_buf_mono adm q p r hKj (hAllBuf p hp)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hp'.1, ?_⟩
            cases hrecv : (acts j).2 with
            | none => simpa [buf₁, hrecv, syncBufferUpdate] using hIs
            | some msg =>
              simp only [buf₁, hrecv, syncBufferUpdate]
              by_cases hcond : ((cs j).proc q).internal.round ≤ msg.body.1 ∧ msg.src ≠ q
              · rw [ite_eq_left hcond]
                by_cases hm : r = msg.body.1 ∧ p = msg.src
                · rw [ite_eq_left hm]; rfl
                · rw [ite_eq_right hm]; exact hIs
              · rw [ite_eq_right hcond]; exact hIs
          have hReadyCard : Fintype.card P - 2 ≤
              (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card :=
            hCardLive.trans (Finset.card_le_card hSubReady)
          rcases adm.step j with ⟨hproc, _⟩
          rw [hproc, ← hjq, Function.update_self]
          simp only [syncCompile, hjq, hjEnt, hjRound, Bool.true_eq_false, ↓reduceIte]
          let simRecvJ := fun s => if s = q then none else buf₁ r s
          let simNextJ := A.update q ((cs j).proc q).input ((cs j).proc q).internal.sim simRecvJ
          let stepTrue : FlpStepResult P V (SyncSimState P S M) (ℕ × M) :=
            ⟨⟨r + 1, true, simNextJ, buf₁⟩,
              A.output q ((cs j).proc q).input ((cs j).proc q).internal.sim simRecvJ,
              syncBroadcast q (r + 1) (A.send q ((cs j).proc q).input simNextJ)⟩
          let stepFalse : FlpStepResult P V (SyncSimState P S M) (ℕ × M) :=
            ⟨⟨r, true, ((cs j).proc q).internal.sim, buf₁⟩, none, []⟩
          have hResEq :
              (if Fintype.card P - 2 ≤
                  (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card then
                stepTrue else stepFalse) = stepTrue :=
            ite_eq_left hReadyCard
          change r + 1 ≤ ((if Fintype.card P - 2 ≤
              (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card then
              stepTrue else stepFalse).nextInternal).round
          rw [hResEq]
    let k₁ := Nat.find hReachSucc
    have hk₁Ge : r + 1 ≤ ((cs k₁).proc q).internal.round := Nat.find_spec hReachSucc
    have hk₁Pos : 0 < k₁ := by
      by_contra h0
      have hk0 : k₁ = 0 := by omega
      rw [hk0, adm.init] at hk₁Ge
      simp [syncCompile] at hk₁Ge
    have hPrevLt : ((cs (k₁ - 1)).proc q).internal.round < r + 1 :=
      Nat.lt_of_not_ge (Nat.find_min hReachSucc (Nat.sub_lt hk₁Pos Nat.zero_lt_one))
    have hk₁Step := adm.step (k₁ - 1)
    have hSuccEq : k₁ - 1 + 1 = k₁ := Nat.sub_add_cancel hk₁Pos
    rw [hSuccEq] at hk₁Step
    have hStepBounds := syncStep_round_mono hk₁Step q
    have hPrevEq : ((cs (k₁ - 1)).proc q).internal.round = r := by omega
    have hCurEq : ((cs k₁).proc q).internal.round = r + 1 := by omega
    have hActorQ : (acts (k₁ - 1)).1 = q := by
      by_contra hne
      have hEq := hk₁Step.proc_of_ne (Ne.symm hne)
      rw [hEq] at hCurEq
      omega
    have hPrevEnt : ((cs (k₁ - 1)).proc q).internal.entered = true := by
      by_contra hF
      have hEntF : ((cs (k₁ - 1)).proc q).internal.entered = false := by
        cases h : ((cs (k₁ - 1)).proc q).internal.entered <;> simp_all
      rcases hk₁Step with ⟨hproc, _⟩
      rw [hproc, ← hActorQ, Function.update_self] at hCurEq
      simp [syncCompile, hActorQ, hEntF, hPrevEq] at hCurEq
    have hCurEnt : ((cs k₁).proc q).internal.entered = true :=
      (syncStep_round_mono hk₁Step q).2.2 hPrevEnt
    refine ⟨k₁, by omega, hCurEnt, fun d hdq => ?_⟩
    let buf₁ := syncBufferUpdate q ((cs (k₁ - 1)).proc q).internal (acts (k₁ - 1)).2
    let simRecv := fun s => if s = q then none else buf₁ r s
    let sim' := A.update q ((cs (k₁ - 1)).proc q).input ((cs (k₁ - 1)).proc q).internal.sim simRecv
    let stepTrue : FlpStepResult P V (SyncSimState P S M) (ℕ × M) :=
      ⟨⟨r + 1, true, sim', buf₁⟩,
        A.output q ((cs (k₁ - 1)).proc q).input ((cs (k₁ - 1)).proc q).internal.sim simRecv,
        syncBroadcast q (r + 1) (A.send q ((cs (k₁ - 1)).proc q).input sim')⟩
    let stepFalse : FlpStepResult P V (SyncSimState P S M) (ℕ × M) :=
      ⟨⟨r, true, ((cs (k₁ - 1)).proc q).internal.sim, buf₁⟩, none, []⟩
    have hReady : Fintype.card P - 2 ≤
        (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card := by
      by_contra hNot
      rcases hk₁Step with ⟨hproc, _⟩
      rw [hproc, ← hActorQ, Function.update_self] at hCurEq
      simp only [syncCompile, hActorQ, hPrevEnt, hPrevEq, Bool.true_eq_false, ↓reduceIte] at hCurEq
      have hResEq : (if Fintype.card P - 2 ≤
          (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card then
            stepTrue else stepFalse) = stepFalse :=
        ite_eq_right hNot
      change ((if Fintype.card P - 2 ≤
          (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card then
            stepTrue else stepFalse).nextInternal).round = r + 1 at hCurEq
      rw [hResEq] at hCurEq
      dsimp only [stepFalse] at hCurEq
      omega
    refine ⟨k₁, A.send q ((cs (k₁ - 1)).proc q).input sim', ?_⟩
    have hOut : ((syncCompile A).step q ((cs (k₁ - 1)).proc q).input
        ((cs (k₁ - 1)).proc q).internal (acts (k₁ - 1)).2).outgoing =
        syncBroadcast q (r + 1) (A.send q ((cs (k₁ - 1)).proc q).input sim') := by
      simp only [syncCompile, hPrevEnt, hPrevEq, Bool.true_eq_false, ↓reduceIte]
      have hResEq : (if Fintype.card P - 2 ≤
          (Finset.univ.filter fun s => s ≠ q ∧ (buf₁ r s).isSome).card then
            stepTrue else stepFalse) = stepTrue :=
        ite_eq_left hReady
      exact congrArg FlpStepResult.outgoing hResEq
    have hMemOut : (⟨q, d, (r + 1, A.send q ((cs (k₁ - 1)).proc q).input sim')⟩ :
        FlpMsg P (ℕ × M)) ∈
        flpOutMsgs q ((syncCompile A).step q ((cs (k₁ - 1)).proc q).input
          ((cs (k₁ - 1)).proc q).internal (acts (k₁ - 1)).2).outgoing := by
      rw [hOut]
      exact mem_flpOutMsgs_syncBroadcast hdq (r + 1) _
    rcases hk₁Step with ⟨_, hpool⟩
    cases hrecv : (acts (k₁ - 1)).2 with
    | none =>
      simp only [hActorQ, hrecv] at hpool
      rw [hpool, Multiset.mem_add]
      exact Or.inr (by simpa [hrecv] using hMemOut)
    | some msg =>
      simp only [hActorQ, hrecv] at hpool
      rcases hpool with ⟨_, rest, _, hpl⟩
      rw [hpl, Multiset.mem_add]
      exact Or.inr (by simpa [hrecv] using hMemOut)

/-- **Section 3.2.1 (`main.tex:336-353`)**: The FLP model simulates the 1-resilient fail-to-receive
model (`fail-to-receive ≤ FLP`) via the synchronizer algorithm when `2 ≤ Fintype.card P`. -/
theorem ftr_simulates_by_flp {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) : Simulates.{u, v} P .ftr .flp := by
  refine ⟨fun ⟨S, M, A⟩ hTerm => ?_⟩
  let algA : ModelAlg P _ .flp := ⟨SyncSimState P S M, ℕ × M, syncCompile A⟩
  refine ⟨algA, ?_, ?_⟩
  · intro inp eA p hLive
    let adv := syncInducedFtrAdv eA.cs eA.acts
    rcases hTerm inp (ULift.up adv) p with ⟨r, v, hv⟩
    rcases syncCompile_liveness A inp eA.admissible r p hLive with ⟨k, hkr, _, _⟩
    have hSafe := (syncCompile_safety A inp eA.admissible k).1 p
    have hOutMono : (A.ftrExec inp adv ((eA.cs k).proc p).internal.round p).out = some v :=
      A.ftrExecFrom_out_mono (A.initConfig inp) adv hkr hv
    exact ⟨k, v, hSafe.2.2.trans hOutMono⟩
  · intro inp eA
    let adv := syncInducedFtrAdv eA.cs eA.acts
    refine ⟨ULift.up adv, ?_, ?_⟩
    · have hlive : eA.allLiveOutput := by
        intro p hLive
        rcases hTerm inp (ULift.up adv) p with ⟨r, v, hv⟩
        rcases syncCompile_liveness A inp eA.admissible r p hLive with ⟨k, hkr, _, _⟩
        have hSafe := (syncCompile_safety A inp eA.admissible k).1 p
        have hOutMono : (A.ftrExec inp adv ((eA.cs k).proc p).internal.round p).out = some v :=
          A.ftrExecFrom_out_mono (A.initConfig inp) adv hkr hv
        exact ⟨k, v, hSafe.2.2.trans hOutMono⟩
      exact ModelExec.outputs_nonempty hcard eA hlive
    · intro w hw
      rcases hw with ⟨k, p, hp⟩
      have hSafe := (syncCompile_safety A inp eA.admissible k).1 p
      exact ⟨((eA.cs k).proc p).internal.round, p, hSafe.2.2.symm.trans hp⟩

/-! ### Part 2: ABD 1-Resilient Atomic Register Bridge (`main.tex:149`) -/

/-- **Section 1 (`main.tex:149`)**: When `n > 2`, the upstream ABD protocol
(`Cslib.Distributed.ABD.abdProtocol`) implements a 1-resilient multi-writer multi-reader atomic
register in asynchronous message-passing (`Cslib.Distributed.ABD.implementsAtomicRegister_abd`). -/
theorem abd_oneResilient_atomicRegister {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder P] [DecidableEq V] (hcard : 3 ≤ Fintype.card P) (v₀ : V) :
    (Cslib.Distributed.ABD.abdProtocol P V v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  Cslib.Distributed.ABD.implementsAtomicRegister_abd (by omega) v₀

end

end Papers.arxiv_2305_02295
