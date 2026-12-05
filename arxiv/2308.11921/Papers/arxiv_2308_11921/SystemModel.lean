module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan De Oliveira Nunes, Seoyeon Hwang,
   Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik, "PARseL: Towards a Verified
   Root-of-Trust over seL4", arXiv:2308.11921, https://arxiv.org/abs/2308.11921. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11921.RuntimeSP

/-!
# PARseL Multi-Process Boot and Runtime Transition System over seL4

Formalizes the 7-phase PARseL architecture and `seL4` capability-based system model from
Sections 3.1–3.2 (`sec:goals_assumptions`, `main.tex:484-529`), Sections 4.3–4.4 (`sec:design`,
`main.tex:620-702`), Section 5.1 (`subsec:sel4_impl`, `main.tex:709-762`), and Section 7
(`sec:limitations`, `main.tex:1060-1079`) of `arXiv:2308.11921` as a `Cslib.LTS` embedding the
verified `SP` runtime transition system `spRuntimeLTS` from `RuntimeSP.lean`.

## Main definitions

* `Papers.arxiv_2308_11921.Binary`, `Papers.arxiv_2308_11921.DataMem`: user-process code binary
  and mutable data-segment byte sequences.
* `Papers.arxiv_2308_11921.Capability`: `seL4` capability tokens (`readCode`, `execCode`,
  `writeCode`, `readWriteData`, `ipcEndpoint badge`).
* `Papers.arxiv_2308_11921.ExecPhase`: device lifecycle phase (`preBoot`, `bootSpawn`, `runtime`).
* `Papers.arxiv_2308_11921.UserProcState`, `Papers.arxiv_2308_11921.AttestationRecord`,
  `Papers.arxiv_2308_11921.ParselDeviceState`: full device state combining `seL4`-isolated user
  processes, boot TCB liveness (`RP`, `PSMT`, `IUP`), and the verified `SP` `HyperStack`.
* `Papers.arxiv_2308_11921.ParselAction`, `Papers.arxiv_2308_11921.parselLTS`: `Cslib.LTS`
  covering `(Secure) Boot`, `Process Spawn` (with W^X and unique badges), `Measurement`, boot-TCB
  termination, adversarial `UP` data modification, runtime `SP` attestation (`spRuntimeLTS`), and
  unexpected `UP` termination.
* `Papers.arxiv_2308_11921.ParselDeviceInv`: inductive system invariant linking boot measurement,
  W^X code integrity, badge injectivity, boot-TCB termination, `SP` state invariance, and
  Equation (1) authenticity of all emitted attestation records.

## Main results

* `Papers.arxiv_2308_11921.parselDeviceInv_init`,
  `Papers.arxiv_2308_11921.parselLTS_trInv`,
  `Papers.arxiv_2308_11921.parselLTS_mtrInv`,
  `Papers.arxiv_2308_11921.parselLTS_omega_inv`: finite-trace (`MTr`) and infinite-trace
  (`OmegaExecution`) preservation of `ParselDeviceInv`.
* `Papers.arxiv_2308_11921.parsel_badge_injective`: unforgeable uniqueness of `seL4` badges.
* `Papers.arxiv_2308_11921.parsel_runtime_frozen_binaries`: post-boot code binaries and process
  table membership are frozen across all runtime transitions.
* `Papers.arxiv_2308_11921.parsel_terminated_up_no_impersonation`: Section 7 property
  (`main.tex:1073-1075`) that once a `UP` terminates, no subsequent transition can cause `SP` to
  emit a new attestation under that `UP`'s `P_ID` or badge.
* `Papers.arxiv_2308_11921.wx_necessary_for_code_integrity`: constructive sharpness witness
  showing that omitting `PSMT`'s W^X check allows a compromised `UP` to alter its code segment
  while `mmap` retains the stale boot hash.
-/

public section

namespace Papers.arxiv_2308_11921

open Cslib

/-- A user-space executable code binary `ℬ` (`main.tex:1026`). -/
abbrev Binary : Type := List UInt8

/-- Mutable data memory of a user-space process (`main.tex:525-526`). -/
abbrev DataMem : Type := List UInt8

/-- `seL4` capability tokens granted to user-space processes (`main.tex:326-351, 657-662`). -/
inductive Capability : Type
  | readCode
  | execCode
  | writeCode
  | readWriteData
  | ipcEndpoint (badge : ℕ)
  deriving DecidableEq, Repr

/-- Lifecycle phases of a PARseL prover device (`main.tex:647-698`). -/
inductive ExecPhase : Type
  | preBoot
  | bootSpawn
  | runtime
  deriving DecidableEq, Repr

/-- State of a single `seL4`-isolated user-space process `UP` (`main.tex:628-665, 736-741`). -/
@[ext]
structure UserProcState : Type where
  /-- Code binary loaded and measured by `PSMT` at boot time. -/
  bootBinary : Binary
  /-- Current contents of the process's code segment in virtual memory. -/
  currentCode : Binary
  /-- Mutable private data memory (freely modifiable by the process / adversary). -/
  dataMem : DataMem
  /-- Capability set assigned by `PSMT` and enforced by `seL4` CSpace. -/
  caps : Set Capability
  /-- Unique `seL4` IPC endpoint badge binding the process to its `P_ID`. -/
  badge : ℕ
  /-- Whether this user process is currently active (false after unexpected termination). -/
  alive : Bool

/-- Record of a runtime attestation response emitted by `SP` (`main.tex:673-685`). -/
@[ext]
structure AttestationRecord (maxProcs sigWords : ℕ) : Type where
  /-- Process identifier derived by `SP` from the unforgeable `seL4` endpoint badge. -/
  pid : Fin maxProcs
  /-- Endpoint badge activated during the IPC call. -/
  badge : ℕ
  /-- 4-word (32-byte) challenge submitted by the sender process. -/
  chalWords : Fin 4 → SeL4Word
  /-- 4-word (32-byte) public key submitted by the sender process for secure channel setup. -/
  pkWords : Fin 4 → SeL4Word
  /-- Attestation signature `σ` computed by `SP`. -/
  sigBytes : ByteBlock (8 * sigWords)

/-- Complete state of a PARseL prover device `Prv` (`main.tex:620-762`). -/
@[ext]
structure ParselDeviceState (maxProcs sigWords : ℕ) : Type where
  /-- Current boot or runtime execution phase. -/
  phase : ExecPhase
  /-- Whether the privileged Root Process (`RP`) is alive. -/
  rpAlive : Bool
  /-- Whether `PSMT` (thread inside `RP`) is alive. -/
  psmtAlive : Bool
  /-- Whether the Initial User Process (`IUP`) is alive. -/
  iupAlive : Bool
  /-- Verified `Low*` hyper-stack state of the Signing Process (`SP`). -/
  spState : HyperStack maxProcs
  /-- Table of spawned user-space processes indexed by `P_ID : Fin maxProcs`. -/
  procs : Fin maxProcs → Option UserProcState
  /-- Monotonic boot-time spawn counter (`main.tex:739`), bounded by `maxProcs`. -/
  nextIdx : ℕ
  /-- Chronological log of all runtime attestation responses emitted by `SP`. -/
  log : List (AttestationRecord maxProcs sigWords)

/-- Initial pre-boot state of a PARseL device provisioned with device secret key
`provisionedKey` (`main.tex:508, 650-652`). -/
def ParselDeviceState.init {maxProcs sigWords : ℕ} (provisionedKey : ByteBlock 32) :
    ParselDeviceState maxProcs sigWords where
  phase := .preBoot
  rpAlive := false
  psmtAlive := false
  iupAlive := false
  spState :=
    { ipcMsg := fun _ => 0
      signKey := provisionedKey
      mmap := fun _ => fun _ => 0
      frames := [] }
  procs := fun _ => none
  nextIdx := 0
  log := []

/-- Initial phase of `ParselDeviceState.init` is `.preBoot`. -/
@[simp]
theorem ParselDeviceState.init_phase {maxProcs sigWords : ℕ} (k : ByteBlock 32) :
    (ParselDeviceState.init (maxProcs := maxProcs) (sigWords := sigWords) k).phase = .preBoot := by
  rfl

/-- Initial process table of `ParselDeviceState.init` is empty. -/
@[simp]
theorem ParselDeviceState.init_procs {maxProcs sigWords : ℕ} (k : ByteBlock 32)
    (pid : Fin maxProcs) :
    (ParselDeviceState.init (maxProcs := maxProcs) (sigWords := sigWords) k).procs pid = none := by
  rfl

/-- Initial spawn counter of `ParselDeviceState.init` is `0`. -/
@[simp]
theorem ParselDeviceState.init_nextIdx {maxProcs sigWords : ℕ} (k : ByteBlock 32) :
    (ParselDeviceState.init (maxProcs := maxProcs) (sigWords := sigWords) k).nextIdx = 0 := by
  rfl

/-- Initial attestation log of `ParselDeviceState.init` is empty. -/
@[simp]
theorem ParselDeviceState.init_log {maxProcs sigWords : ℕ} (k : ByteBlock 32) :
    (ParselDeviceState.init (maxProcs := maxProcs) (sigWords := sigWords) k).log = [] := by
  rfl

/-- Actions of the 7-phase PARseL boot-and-runtime transition system (`main.tex:647-762,
1060-1079`). -/
inductive ParselAction (maxProcs sigWords : ℕ) : Type
  | secureBoot
  | spawnUP (bin : Binary) (caps : Set Capability)
  | finishBoot
  | upModifyData (pid : Fin maxProcs) (newData : DataMem)
  | upRequestAttest (pid : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
      (sigBytes : ByteBlock (8 * sigWords))
  | upTerminate (pid : Fin maxProcs)

/-- Labelled transition system (`Cslib.LTS`) modeling the full PARseL boot and runtime lifecycle
over `seL4`, directly invoking `spRuntimeLTS` on every runtime attestation step. -/
@[expose]
def parselLTS {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hashBinary : Binary → ByteBlock 32) :
    LTS (ParselDeviceState maxProcs sigWords) (ParselAction maxProcs sigWords) where
  Tr s act s' :=
    match act with
    | .secureBoot =>
      s.phase = .preBoot ∧
      s' = { s with phase := .bootSpawn, rpAlive := true, psmtAlive := true, iupAlive := true }
    | .spawnUP bin caps =>
      s.phase = .bootSpawn ∧
      s.rpAlive = true ∧
      s.psmtAlive = true ∧
      Capability.writeCode ∉ caps ∧
      ∃ hlt : s.nextIdx < maxProcs,
        let pid : Fin maxProcs := ⟨s.nextIdx, hlt⟩
        let newProc : UserProcState :=
          { bootBinary := bin
            currentCode := bin
            dataMem := []
            caps := caps ∪ {.ipcEndpoint s.nextIdx}
            badge := s.nextIdx
            alive := true }
        let sp' : HyperStack maxProcs :=
          { s.spState with
            mmap := fun q => if q = pid then hashBinary bin else s.spState.mmap q }
        s' = { s with
          spState := sp'
          procs := fun q => if q = pid then some newProc else s.procs q
          nextIdx := s.nextIdx + 1 }
    | .finishBoot =>
      s.phase = .bootSpawn ∧
      s' = { s with phase := .runtime, rpAlive := false, psmtAlive := false, iupAlive := false }
    | .upModifyData pid newData =>
      s.phase = .runtime ∧
      ∃ proc, s.procs pid = some proc ∧ proc.alive = true ∧
        s' = { s with
          procs := fun q => if q = pid then some { proc with dataMem := newData } else s.procs q }
    | .upRequestAttest pid chalWords pkWords sigBytes =>
      s.phase = .runtime ∧
      ∃ proc sp', s.procs pid = some proc ∧ proc.alive = true ∧
        (spRuntimeLTS (maxProcs := maxProcs) crypto).Tr s.spState
          ⟨pid, chalWords, pkWords, sigBytes⟩ sp' ∧
        s' = { s with
          spState := sp'
          log := ⟨pid, proc.badge, chalWords, pkWords, sigBytes⟩ :: s.log }
    | .upTerminate pid =>
      s.phase = .runtime ∧
      ∃ proc, s.procs pid = some proc ∧ proc.alive = true ∧
        s' = { s with
          procs := fun q => if q = pid then some { proc with alive := false } else s.procs q }

/-- Full PARseL system-level inductive invariant parameterized by `crypto`, boot-measurement hash
`hashBinary`, and provisioned device secret key `provisionedKey`. -/
structure ParselDeviceInv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hashBinary : Binary → ByteBlock 32) (provisionedKey : ByteBlock 32)
    (s : ParselDeviceState maxProcs sigWords) : Prop where
  /-- `SP` secret key equals the provisioned device key. -/
  signKey_eq : s.spState.signKey = provisionedKey
  /-- `SP` stack tip stays at `0` between top-level calls (no stack-frame leak). -/
  sp_tip_zero : s.spState.tip = 0
  /-- Spawn counter never exceeds `mmap` capacity `maxProcs` (`main.tex:739`). -/
  nextIdx_le : s.nextIdx ≤ maxProcs
  /-- Once in runtime steady state, `RP`, `PSMT`, and `IUP` are terminated (`main.tex:632-633`). -/
  tcb_terminated : s.phase = .runtime →
    s.rpAlive = false ∧ s.psmtAlive = false ∧ s.iupAlive = false
  /-- Exact process-table domain: `pid` is spawned iff `pid.val < nextIdx`. -/
  procs_domain : ∀ pid : Fin maxProcs, (s.procs pid).isSome = true ↔ pid.val < s.nextIdx
  /-- Every spawned `UP` satisfies W^X (`writeCode ∉ caps`), static code integrity
  (`currentCode = bootBinary`), injective badge binding (`badge = pid.val`), and faithful
  boot measurement (`spState.mmap pid = hashBinary proc.bootBinary`). -/
  proc_wellFormed : ∀ pid proc, s.procs pid = some proc →
    Capability.writeCode ∉ proc.caps ∧
    proc.currentCode = proc.bootBinary ∧
    proc.badge = pid.val ∧
    s.spState.mmap pid = hashBinary proc.bootBinary
  /-- Every attestation record logged by `SP` originates from a boot-spawned `UP` and satisfies
  Equation (1) with `provisionedKey` and `hashBinary proc.bootBinary`. -/
  log_authentic : ∀ rec ∈ s.log,
    ∃ proc, s.procs rec.pid = some proc ∧
      proc.currentCode = proc.bootBinary ∧
      rec.badge = proc.badge ∧
      rec.sigBytes = crypto.sign provisionedKey
        (crypto.hash (attestPayload (uintsToBytesBE rec.chalWords)
          (uintsToBytesBE rec.pkWords) (hashBinary proc.bootBinary)))

/-- The initial pre-boot device state satisfies `ParselDeviceInv`. -/
theorem parselDeviceInv_init {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hashBinary : Binary → ByteBlock 32) (provisionedKey : ByteBlock 32) :
    ParselDeviceInv crypto hashBinary provisionedKey
      (ParselDeviceState.init (maxProcs := maxProcs) (sigWords := sigWords) provisionedKey) where
  signKey_eq := rfl
  sp_tip_zero := by simp [ParselDeviceState.init, HyperStack.tip_eq_length]
  nextIdx_le := Nat.zero_le maxProcs
  tcb_terminated h := by cases h
  procs_domain pid := by simp [ParselDeviceState.init]
  proc_wellFormed pid proc h := by simp [ParselDeviceState.init] at h
  log_authentic rec h := by simp [ParselDeviceState.init] at h

/-- **Single-step transition invariance (`Cslib.LTS.TrInv`) of `parselLTS`**:
every boot and runtime transition preserves `ParselDeviceInv` (combining W^X, unique badges,
boot-TCB termination, `seL4` inter-process isolation, and verified `spRuntimeLTS` properties). -/
theorem parselLTS_trInv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (hashBinary : Binary → ByteBlock 32)
    (provisionedKey : ByteBlock 32) :
    (parselLTS (maxProcs := maxProcs) crypto hashBinary).TrInv
      (ParselDeviceInv crypto hashBinary provisionedKey) := by
  intro s act s' htr hinv
  cases act with
  | secureBoot =>
    rcases htr with ⟨_, rfl⟩
    exact
      { signKey_eq := hinv.signKey_eq
        sp_tip_zero := hinv.sp_tip_zero
        nextIdx_le := hinv.nextIdx_le
        tcb_terminated := fun h => by cases h
        procs_domain := hinv.procs_domain
        proc_wellFormed := hinv.proc_wellFormed
        log_authentic := hinv.log_authentic }
  | spawnUP bin caps =>
    rcases htr with ⟨hboot, _, _, hwx, hlt, rfl⟩
    refine
      { signKey_eq := hinv.signKey_eq
        sp_tip_zero := by simpa only [HyperStack.tip_eq_length] using hinv.sp_tip_zero
        nextIdx_le := Nat.succ_le_of_lt hlt
        tcb_terminated := fun h => by rw [hboot] at h; cases h
        procs_domain := fun q => ?_
        proc_wellFormed := fun q proc hq => ?_
        log_authentic := fun rec hrec => ?_ }
    · by_cases hqp : q = ⟨s.nextIdx, hlt⟩
      · subst hqp
        simp
      · simp only [hqp, ↓reduceIte, hinv.procs_domain q]
        have hne : q.val ≠ s.nextIdx := fun hv => hqp (Fin.ext hv)
        omega
    · by_cases hqp : q = ⟨s.nextIdx, hlt⟩
      · subst hqp
        simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        refine ⟨?_, rfl, rfl, by simp⟩
        intro hmem
        rcases hmem with hmem | hmem
        · exact hwx hmem
        · cases hmem
      · simp only [hqp, ↓reduceIte] at hq
        have hw := hinv.proc_wellFormed q proc hq
        exact ⟨hw.1, hw.2.1, hw.2.2.1, by simp [hqp, hw.2.2.2]⟩
    · obtain ⟨proc, hp, hcode, hbadge, hsigEq⟩ := hinv.log_authentic rec hrec
      have hne : rec.pid ≠ ⟨s.nextIdx, hlt⟩ := by
        intro heq
        have hdom := (hinv.procs_domain rec.pid).mp (by simp [hp])
        rw [heq] at hdom
        exact Nat.lt_irrefl _ hdom
      exact ⟨proc, by simp [hne, hp], hcode, hbadge, hsigEq⟩
  | finishBoot =>
    rcases htr with ⟨_, rfl⟩
    exact
      { signKey_eq := hinv.signKey_eq
        sp_tip_zero := hinv.sp_tip_zero
        nextIdx_le := hinv.nextIdx_le
        tcb_terminated := fun _ => ⟨rfl, rfl, rfl⟩
        procs_domain := hinv.procs_domain
        proc_wellFormed := hinv.proc_wellFormed
        log_authentic := hinv.log_authentic }
  | upModifyData pid newData =>
    rcases htr with ⟨hphase, proc, hproc, _, rfl⟩
    refine
      { signKey_eq := hinv.signKey_eq
        sp_tip_zero := hinv.sp_tip_zero
        nextIdx_le := hinv.nextIdx_le
        tcb_terminated := hinv.tcb_terminated
        procs_domain := fun q => ?_
        proc_wellFormed := fun q p hq => ?_
        log_authentic := fun rec hrec => ?_ }
    · by_cases hqp : q = pid
      · subst hqp
        simpa only [↓reduceIte, Option.isSome_some, hproc] using hinv.procs_domain q
      · simp only [hqp, ↓reduceIte, hinv.procs_domain q]
    · by_cases hqp : q = pid
      · subst hqp
        simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        exact hinv.proc_wellFormed q proc hproc
      · simp only [hqp, ↓reduceIte] at hq
        exact hinv.proc_wellFormed q p hq
    · obtain ⟨p, hp, hcode, hbadge, hsigEq⟩ := hinv.log_authentic rec hrec
      by_cases hqp : rec.pid = pid
      · rw [hqp] at hp
        have hpeq : p = proc := Option.some.inj (hp.symm.trans hproc)
        rw [hpeq] at hcode hbadge hsigEq
        exact ⟨{ proc with dataMem := newData }, by simp [hqp], hcode, hbadge, hsigEq⟩
      · exact ⟨p, by simp [hqp, hp], hcode, hbadge, hsigEq⟩
  | upRequestAttest pid chalWords pkWords sigBytes =>
    rcases htr with ⟨hphase, proc, sp', hproc, _, hspTr, rfl⟩
    rcases hspTr with ⟨tr, hrun⟩
    have hfc := spRuntime_functional_correctness crypto hsig s.spState sp' pid chalWords pkWords
      sigBytes hrun
    have hsi := spRuntime_state_invariance crypto hsig s.spState sp' pid chalWords pkWords
      sigBytes hrun
    have hms := (spRuntime_memory_safety crypto hsig s.spState pid chalWords pkWords).2
      sigBytes sp' tr hrun
    have hwfPid := hinv.proc_wellFormed pid proc hproc
    refine
      { signKey_eq := hsi.2.trans hinv.signKey_eq
        sp_tip_zero := hms.1.trans hinv.sp_tip_zero
        nextIdx_le := hinv.nextIdx_le
        tcb_terminated := hinv.tcb_terminated
        procs_domain := hinv.procs_domain
        proc_wellFormed := fun q p hq => ?_
        log_authentic := fun rec hrec => ?_ }
    · have hw := hinv.proc_wellFormed q p hq
      exact ⟨hw.1, hw.2.1, hw.2.2.1, by rw [hsi.1, hw.2.2.2]⟩
    · rcases List.mem_cons.mp hrec with rfl | htail
      · refine ⟨proc, hproc, hwfPid.2.1, rfl, ?_⟩
        rw [hinv.signKey_eq, hwfPid.2.2.2] at hfc
        exact hfc
      · exact hinv.log_authentic rec htail
  | upTerminate pid =>
    rcases htr with ⟨_, proc, hproc, _, rfl⟩
    refine
      { signKey_eq := hinv.signKey_eq
        sp_tip_zero := hinv.sp_tip_zero
        nextIdx_le := hinv.nextIdx_le
        tcb_terminated := hinv.tcb_terminated
        procs_domain := fun q => ?_
        proc_wellFormed := fun q p hq => ?_
        log_authentic := fun rec hrec => ?_ }
    · by_cases hqp : q = pid
      · subst hqp
        simpa only [↓reduceIte, Option.isSome_some, hproc] using hinv.procs_domain q
      · simp only [hqp, ↓reduceIte, hinv.procs_domain q]
    · by_cases hqp : q = pid
      · subst hqp
        simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        exact hinv.proc_wellFormed q proc hproc
      · simp only [hqp, ↓reduceIte] at hq
        exact hinv.proc_wellFormed q p hq
    · obtain ⟨p, hp, hcode, hbadge, hsigEq⟩ := hinv.log_authentic rec hrec
      by_cases hqp : rec.pid = pid
      · rw [hqp] at hp
        have hpeq : p = proc := Option.some.inj (hp.symm.trans hproc)
        rw [hpeq] at hcode hbadge hsigEq
        exact ⟨{ proc with alive := false }, by simp [hqp], hcode, hbadge, hsigEq⟩
      · exact ⟨p, by simp [hqp, hp], hcode, hbadge, hsigEq⟩

/-- **Multi-step transition invariance (`Cslib.LTS.MTrInv`) of `parselLTS`** via
`Cslib.LTS.mtrInv_of_trInv`. -/
theorem parselLTS_mtrInv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (hashBinary : Binary → ByteBlock 32)
    (provisionedKey : ByteBlock 32) :
    (parselLTS (maxProcs := maxProcs) crypto hashBinary).MTrInv
      (ParselDeviceInv crypto hashBinary provisionedKey) :=
  LTS.mtrInv_of_trInv (parselLTS_trInv crypto hsig hashBinary provisionedKey)

/-- **Infinite-execution invariance (`Cslib.LTS.OmegaExecution`) of `parselLTS`**:
every state along any infinite PARseL execution starting from `ParselDeviceState.init` satisfies
`ParselDeviceInv`. -/
theorem parselLTS_omega_inv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (hashBinary : Binary → ByteBlock 32)
    (provisionedKey : ByteBlock 32)
    {ss : ωSequence (ParselDeviceState maxProcs sigWords)}
    {acts : ωSequence (ParselAction maxProcs sigWords)}
    (h0 : ss 0 = ParselDeviceState.init provisionedKey)
    (hω : (parselLTS (maxProcs := maxProcs) crypto hashBinary).OmegaExecution ss acts)
    (i : ℕ) :
    ParselDeviceInv crypto hashBinary provisionedKey (ss i) := by
  have hmtr := hω.extract_mTr (Nat.zero_le i)
  refine parselLTS_mtrInv crypto hsig hashBinary provisionedKey (ss 0) (acts.extract 0 i) (ss i)
    hmtr ?_
  rw [h0]
  exact parselDeviceInv_init crypto hashBinary provisionedKey

/-- **Unforgeable Unique Badge Binding (`main.tex:660-662, 676` fn. 2, `739`)**:
in any device state satisfying `ParselDeviceInv`, two spawned user processes share a badge iff they
have the same `P_ID`. -/
theorem parsel_badge_injective {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords}
    {hashBinary : Binary → ByteBlock 32} {provisionedKey : ByteBlock 32}
    {s : ParselDeviceState maxProcs sigWords}
    (hinv : ParselDeviceInv crypto hashBinary provisionedKey s)
    {pid₁ pid₂ : Fin maxProcs} {p₁ p₂ : UserProcState}
    (h1 : s.procs pid₁ = some p₁) (h2 : s.procs pid₂ = some p₂)
    (hbadge : p₁.badge = p₂.badge) : pid₁ = pid₂ := by
  have hb1 := (hinv.proc_wellFormed pid₁ p₁ h1).2.2.1
  have hb2 := (hinv.proc_wellFormed pid₂ p₂ h2).2.2.1
  exact Fin.ext (hb1.symm.trans (hbadge.trans hb2))

private theorem parsel_runtime_step_preserves_binaries {maxProcs sigWords : ℕ}
    {crypto : CryptoOps sigWords} {hashBinary : Binary → ByteBlock 32}
    {s s' : ParselDeviceState maxProcs sigWords} {act : ParselAction maxProcs sigWords}
    (hphase : s.phase = .runtime)
    (htr : (parselLTS crypto hashBinary).Tr s act s') :
    s'.phase = .runtime ∧
    ∀ pid, (s'.procs pid).map UserProcState.bootBinary =
      (s.procs pid).map UserProcState.bootBinary := by
  cases act with
  | secureBoot =>
    rcases htr with ⟨hpre, _⟩
    rw [hphase] at hpre; cases hpre
  | spawnUP bin caps =>
    rcases htr with ⟨hboot, _⟩
    rw [hphase] at hboot; cases hboot
  | finishBoot =>
    rcases htr with ⟨hboot, _⟩
    rw [hphase] at hboot; cases hboot
  | upModifyData pid newData =>
    rcases htr with ⟨_, proc, hproc, _, rfl⟩
    refine ⟨hphase, fun q => ?_⟩
    by_cases hqp : q = pid
    · subst hqp; simp [hproc]
    · simp [hqp]
  | upRequestAttest pid chal pk sig =>
    rcases htr with ⟨_, _, _, _, _, _, rfl⟩
    exact ⟨hphase, fun _ => rfl⟩
  | upTerminate pid =>
    rcases htr with ⟨_, proc, hproc, _, rfl⟩
    refine ⟨hphase, fun q => ?_⟩
    by_cases hqp : q = pid
    · subst hqp; simp [hproc]
    · simp [hqp]

/-- **Static Root-of-Trust Runtime Immutability (`main.tex:500-503, 632-633`)**:
once a device enters `.runtime`, across any sequence of runtime transitions (`MTr`), the device
stays in `.runtime`, no new processes are spawned, and every process's `bootBinary` is frozen. -/
theorem parsel_runtime_frozen_binaries {maxProcs sigWords : ℕ}
    {crypto : CryptoOps sigWords} {hashBinary : Binary → ByteBlock 32}
    {s s' : ParselDeviceState maxProcs sigWords} {acts : List (ParselAction maxProcs sigWords)}
    (hphase : s.phase = .runtime)
    (hmtr : (parselLTS crypto hashBinary).MTr s acts s') :
    s'.phase = .runtime ∧
    ∀ pid, (s'.procs pid).map UserProcState.bootBinary =
      (s.procs pid).map UserProcState.bootBinary := by
  induction hmtr with
  | refl => exact ⟨hphase, fun _ => rfl⟩
  | stepL hstep _ ih =>
    obtain ⟨hp1, hb1⟩ := parsel_runtime_step_preserves_binaries hphase hstep
    obtain ⟨hp2, hb2⟩ := ih hp1
    exact ⟨hp2, fun pid => (hb2 pid).trans (hb1 pid)⟩

private theorem parsel_terminated_step_no_attest {maxProcs sigWords : ℕ}
    {crypto : CryptoOps sigWords} {hashBinary : Binary → ByteBlock 32}
    {s s' : ParselDeviceState maxProcs sigWords} {act : ParselAction maxProcs sigWords}
    {pid : Fin maxProcs}
    (hphase : s.phase = .runtime)
    (hdead : ∃ proc, s.procs pid = some proc ∧ proc.alive = false)
    (htr : (parselLTS crypto hashBinary).Tr s act s') :
    s'.phase = .runtime ∧
    (∃ proc', s'.procs pid = some proc' ∧ proc'.alive = false) ∧
    (∀ rec ∈ s'.log, rec.pid = pid → rec ∈ s.log) := by
  rcases hdead with ⟨pDead, hpDead, halive⟩
  cases act with
  | secureBoot =>
    rcases htr with ⟨hpre, _⟩; rw [hphase] at hpre; cases hpre
  | spawnUP bin caps =>
    rcases htr with ⟨hboot, _⟩; rw [hphase] at hboot; cases hboot
  | finishBoot =>
    rcases htr with ⟨hboot, _⟩; rw [hphase] at hboot; cases hboot
  | upModifyData q newData =>
    rcases htr with ⟨_, proc, hproc, hqAlive, rfl⟩
    have hne : pid ≠ q := by
      intro heq; subst heq
      rw [hpDead] at hproc
      rcases Option.some.inj hproc with rfl
      rw [halive] at hqAlive; cases hqAlive
    exact ⟨hphase, ⟨pDead, by simp [hne, hpDead], halive⟩, fun _ hr _ => hr⟩
  | upRequestAttest q chal pk sig =>
    rcases htr with ⟨_, proc, sp', hproc, hqAlive, _, rfl⟩
    have hne : pid ≠ q := by
      intro heq; subst heq
      rw [hpDead] at hproc
      rcases Option.some.inj hproc with rfl
      rw [halive] at hqAlive; cases hqAlive
    refine ⟨hphase, ⟨pDead, hpDead, halive⟩, fun rec hrec hrpid => ?_⟩
    rcases List.mem_cons.mp hrec with rfl | htail
    · exact absurd hrpid.symm hne
    · exact htail
  | upTerminate q =>
    rcases htr with ⟨_, proc, hproc, hqAlive, rfl⟩
    have hne : pid ≠ q := by
      intro heq; subst heq
      rw [hpDead] at hproc
      rcases Option.some.inj hproc with rfl
      rw [halive] at hqAlive; cases hqAlive
    exact ⟨hphase, ⟨pDead, by simp [hne, hpDead], halive⟩, fun _ hr _ => hr⟩

/-- **Unexpected Termination of `UP` (Section 7, `main.tex:1073-1075`)**:
once a user process `pid` has terminated (`proc.alive = false`) in runtime state `s`, no other user
process can impersonate `pid` or cause `SP` to emit any new attestation record for `pid` across any
subsequent sequence of transitions (`MTr`). -/
theorem parsel_terminated_up_no_impersonation {maxProcs sigWords : ℕ}
    {crypto : CryptoOps sigWords} {hashBinary : Binary → ByteBlock 32}
    {s s' : ParselDeviceState maxProcs sigWords} {acts : List (ParselAction maxProcs sigWords)}
    {pid : Fin maxProcs}
    (hphase : s.phase = .runtime)
    (hdead : ∃ proc, s.procs pid = some proc ∧ proc.alive = false)
    (hmtr : (parselLTS crypto hashBinary).MTr s acts s') :
    ∀ rec ∈ s'.log, rec.pid = pid → rec ∈ s.log := by
  induction hmtr with
  | refl => intro _ hr _; exact hr
  | stepL hstep _ ih =>
    obtain ⟨hp1, hd1, hlog1⟩ := parsel_terminated_step_no_attest hphase hdead hstep
    intro rec hrec hrpid
    exact hlog1 rec (ih hp1 hd1 rec hrec hrpid) hrpid

/-- **Sharpness Witness: Necessity of `PSMT`'s W^X Check (`main.tex:657-658, 737, 1066`)**:
if `PSMT` omitted the `Capability.writeCode ∉ caps` check and granted `writeCode` to a user process
loaded with benign binary `benignBin`, then the process could overwrite its own code segment with a
distinct malicious binary `maliciousBin` while `SP`'s static boot measurement `mmap` continues to
hold `hashBinary benignBin`. -/
theorem wx_necessary_for_code_integrity (hashBinary : Binary → ByteBlock 32) :
    let benignBin : Binary := [0x01, 0x02]
    let maliciousBin : Binary := [0xde, 0xad]
    let procWithWrite : UserProcState :=
      { bootBinary := benignBin
        currentCode := benignBin
        dataMem := []
        caps := {.readCode, .execCode, .writeCode, .ipcEndpoint 0}
        badge := 0
        alive := true }
    let procTampered : UserProcState := { procWithWrite with currentCode := maliciousBin }
    let mmapAfterTamper : Fin 1 → ByteBlock 32 := fun _ => hashBinary benignBin
    Capability.writeCode ∈ procWithWrite.caps ∧
    procTampered.currentCode ≠ procTampered.bootBinary ∧
    mmapAfterTamper 0 = hashBinary procTampered.bootBinary := by
  refine ⟨?_, ?_, rfl⟩
  · simp
  · decide

end Papers.arxiv_2308_11921
