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

public import Papers.arxiv_2308_11921.HyperStack
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Formal Verification of the PARseL Runtime Signing Process (`SP`)

Formalizes the runtime Signing Process (`SP`) infinite loop `(Listen, Request, Sign, Response)`
from Section 4.4 (`subsec:execution_phases`, `main.tex:668-698`, Equation (1) `eq:sign`) and
Section 5.2 (`subsec:fstar_impl`, `main.tex:764-952`, Fig. 6
`fig:functional_correctness_sign_assertion`, Fig. 7 `fig:invariance`) of `arXiv:2308.11921`.

## Main definitions

* `Papers.arxiv_2308_11921.spRuntimeClient`: concrete `Cslib.DataStructure.StateTransitionSpec`
  client implementing one full runtime iteration `(Listen, Request, Sign, Response)` of `SP` using
  `seL4_Recv`, `pushFrame`, `seL4_GetMR`, `uintsToBytesBE`, `allocStack`, `readMmap`,
  `attestPayload`, `hashPayload`, `signDigest`, `uintsFromBytesBE`, `seL4_SetMR`, `popFrame`, and
  `seL4_Reply`.
* `Papers.arxiv_2308_11921.runSPClient`, `Papers.arxiv_2308_11921.clientObsTrace`:
  deterministic execution evaluator returning `(postState, result, observableTrace)`.
* `Papers.arxiv_2308_11921.SPRuntimeLabel`, `Papers.arxiv_2308_11921.spRuntimeLTS`:
  `Cslib.LTS` modeling repeated runtime iterations of `SP`.

## Main results

* `Papers.arxiv_2308_11921.spRuntime_hoare`: unified `StateTransitionSpec.Hoare` verification
  establishing demonic admissibility (memory safety), `StackEffect` (`tip` and buffer-liveness
  preservation), Equation (1) / Fig. 6 functional correctness, Fig. 7 `signKey`/`mmap` invariance,
  and `Modifies {MemLoc.ipcBuffer}`.
* `Papers.arxiv_2308_11921.spRuntime_functional_correctness`,
  `Papers.arxiv_2308_11921.spRuntime_state_invariance`,
  `Papers.arxiv_2308_11921.spRuntime_memory_safety`,
  `Papers.arxiv_2308_11921.spRuntime_buffers_disjoint`: standalone theorems for each verified
  property in Section 5.2, plus Ed25519 (`sigWords = 8`) and HMAC-SHA256 (`sigWords = 4`)
  instantiations.
* `Papers.arxiv_2308_11921.spRuntime_secret_independence`: constant-time trace non-interference
  showing that `clientObsTrace` and step count are completely independent of `signKey` across
  `HyperStack.LowEquiv` initial states.
* `Papers.arxiv_2308_11921.spRuntimeLTS_mtrInv` and
  `Papers.arxiv_2308_11921.spRuntimeLTS_omega_invariant`: multi-step and infinite-loop
  (`Cslib.LTS.OmegaExecution`) preservation of `signKey`, `mmap`, stack discipline, and Eq. (1).
-/

public section

namespace Papers.arxiv_2308_11921

open Cslib Cslib.DataStructure

/-- Write `k` words `ws : Fin k → SeL4Word` sequentially into `seL4_IPCBuffer.msg[0..k-1]` via
`seL4_SetMR` calls (`main.tex:794, 880-882`). -/
def writeIPCWords {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords} :
    ∀ k : ℕ, (Fin k → SeL4Word) → (spMachineSpec maxProcs sigWords crypto).Client PUnit
  | 0, _ => .pure PUnit.unit
  | k + 1, ws =>
    (writeIPCWords k (fun j => ws j.castSucc)).bind fun _ =>
      StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
        (.seL4SetMR k (ws ⟨k, Nat.lt_succ_self k⟩))

/-- Read 4 consecutive `SeL4Word`s from `seL4_IPCBuffer.msg[offset..offset+3]` via `seL4_GetMR`
(`fig:sel4_GetMR`, `main.tex:839-843`). -/
def read4IPCWords {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords} (offset : ℕ) :
    (spMachineSpec maxProcs sigWords crypto).Client (Fin 4 → SeL4Word) :=
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) (.seL4GetMR offset)).bind
    fun w0 =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.seL4GetMR (offset + 1))).bind fun w1 =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.seL4GetMR (offset + 2))).bind fun w2 =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.seL4GetMR (offset + 3))).bind fun w3 =>
    .pure fun j : Fin 4 =>
      match j with
      | ⟨0, _⟩ => w0
      | ⟨1, _⟩ => w1
      | ⟨2, _⟩ => w2
      | ⟨3, _⟩ => w3

/-- One complete runtime iteration `(Listen, Request, Sign, Response)` of the PARseL Signing
Process `SP` (`main.tex:668-698, 867-951`), executing over `spMachineSpec`:
1. `seL4_Recv` receives `(badge, chalWords, pkWords)` into `seL4_IPCBuffer`;
2. `pushFrame` opens a fresh `Low*` stack frame;
3. `seL4_GetMR` reads `chal` (`0..3`) and `pk` (`4..7`), converts via `uintsToBytesBE`, and
   stack-allocates `chal_u8` and `pk_u8`;
4. `readMmap` looks up `m_UP` from `mmap[badge]` and stack-allocates `measurement_process`;
5. `attestPayload` concatenates `chal ‖ pk ‖ m_UP` (96 bytes), hashes it (`Hash`), and signs the
   digest with `signKey` (`Sign`, Equation (1) / Fig. 6), storing intermediate stack buffers;
6. `uintsFromBytesBE` + `seL4_SetMR` marshals the signature back into `seL4_IPCBuffer`;
7. `popFrame` releases the stack frame;
8. `seL4_Reply` returns the marshaled signature words (decoded back to bytes for verification). -/
def spRuntimeClient {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords}
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs sigWords crypto).Client (ByteBlock (8 * sigWords)) :=
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.seL4Recv badge chalWords pkWords)).bind fun pid =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) .pushFrame).bind fun _ =>
  (read4IPCWords (crypto := crypto) 0).bind fun cWords =>
  (read4IPCWords (crypto := crypto) 4).bind fun pWords =>
    let chalBytes : ByteBlock 32 := uintsToBytesBE cWords
    let pkBytes : ByteBlock 32 := uintsToBytesBE pWords
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn chalBytes))).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn pkBytes))).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.readMmap pid)).bind fun measBytes =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn measBytes))).bind fun _ =>
    let payload : ByteBlock 96 := attestPayload chalBytes pkBytes measBytes
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn payload))).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.hashPayload payload)).bind fun digest =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn digest))).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.signDigest digest)).bind fun sigBytes =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.allocStack (List.ofFn sigBytes))).bind fun _ =>
  (writeIPCWords (crypto := crypto) sigWords (uintsFromBytesBE sigBytes)).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) .popFrame).bind fun _ =>
  (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
      (.seL4Reply sigWords)).bind fun replyWords =>
    .pure (uintsToBytesBE replyWords)

/-- Deterministic evaluator for an arbitrary `spMachineSpec` client returning `(postState, result,
observableTrace)`. -/
def runSPClient {maxProcs sigWords : ℕ} {α : Type} (crypto : CryptoOps sigWords) :
    HyperStack maxProcs → (spMachineSpec maxProcs sigWords crypto).Client α →
      HyperStack maxProcs × α × List ObsEvent
  | h, .pure a => (h, a, [])
  | h, .liftBind op k =>
    let ev := spStepObs h op
    let stepRes := spStepFn crypto h op
    let rest := runSPClient crypto stepRes.1 (k stepRes.2)
    (rest.1, rest.2.1, ev :: rest.2.2)

/-- Observable low-level leakage trace emitted when executing `p` from initial hyper-stack `h`. -/
def clientObsTrace {maxProcs sigWords : ℕ} {α : Type} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (p : (spMachineSpec maxProcs sigWords crypto).Client α) :
    List ObsEvent :=
  (runSPClient crypto h p).2.2

/-- Running a sequenced client appends its observable traces. -/
theorem runSPClient_bind {maxProcs sigWords : ℕ} {α β : Type} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs)
    (p : (spMachineSpec maxProcs sigWords crypto).Client α)
    (k : α → (spMachineSpec maxProcs sigWords crypto).Client β) :
    let r1 := runSPClient crypto h p
    let r2 := runSPClient crypto r1.1 (k r1.2.1)
    runSPClient crypto h (p.bind k) = (r2.1, r2.2.1, r1.2.2 ++ r2.2.2) := by
  induction p generalizing h with
  | pure a => rfl
  | liftBind op cont ih =>
    dsimp only [PFunctor.FreeM.bind, runSPClient]
    have hih := ih (spStepFn crypto h op).2 (spStepFn crypto h op).1
    dsimp only at hih
    rw [hih]
    rfl

private theorem hoare_of_prop {D : StateTransitionSpec} {α : Type*} {P : Prop}
    {pre : D.State → Prop} {post : α → D.State → Prop} {p : D.Client α}
    (h : P → D.Hoare pre p post) : D.Hoare (fun s => pre s ∧ P) p post := by
  intro s ⟨hs, hp⟩
  exact h hp s hs

private theorem hoare_spCall {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (op : SPOp maxProcs sigWords)
    (hv : spOpValid h0 op) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) op)
      (fun a h1 => h1 = (spStepFn crypto h0 op).1 ∧ a = (spStepFn crypto h0 op).2) := by
  refine StateTransitionSpec.Hoare.call _ _ _ fun h hh => ?_
  subst hh
  refine ⟨hv, fun h1 a hstep => ?_⟩
  change spStepFn crypto h op = (h1, a) at hstep
  rw [hstep]
  exact ⟨rfl, rfl⟩

private theorem hoare_read4IPCWords {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (offset : ℕ) (hoff : offset + 4 ≤ seL4MsgMaxLength) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (read4IPCWords (crypto := crypto) offset)
      (fun ws h1 => h1 = h0 ∧ ∀ j : Fin 4, ws j = h0.ipcMsg ⟨offset + j.val, by omega⟩) := by
  have hi0 : offset < seL4MsgMaxLength := by omega
  have hi1 : offset + 1 < seL4MsgMaxLength := by omega
  have hi2 : offset + 2 < seL4MsgMaxLength := by omega
  have hi3 : offset + 3 < seL4MsgMaxLength := by omega
  unfold read4IPCWords
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto h0 (.seL4GetMR offset) hi0) fun w0 => ?_
  refine hoare_of_prop fun hw0 => ?_
  simp only [spStepFn_seL4GetMR_of_lt _ _ hi0] at hw0 ⊢
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto h0 (.seL4GetMR (offset + 1)) hi1) fun w1 => ?_
  refine hoare_of_prop fun hw1 => ?_
  simp only [spStepFn_seL4GetMR_of_lt _ _ hi1] at hw1 ⊢
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto h0 (.seL4GetMR (offset + 2)) hi2) fun w2 => ?_
  refine hoare_of_prop fun hw2 => ?_
  simp only [spStepFn_seL4GetMR_of_lt _ _ hi2] at hw2 ⊢
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto h0 (.seL4GetMR (offset + 3)) hi3) fun w3 => ?_
  refine hoare_of_prop fun hw3 => ?_
  simp only [spStepFn_seL4GetMR_of_lt _ _ hi3] at hw3 ⊢
  refine StateTransitionSpec.Hoare.pure _ _ _ fun h hh => ?_
  subst hh
  refine ⟨rfl, fun j => ?_⟩
  rcases j with ⟨jv, hjv⟩
  have hc : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3

private theorem hoare_writeIPCWords {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords) :
    ∀ (k : ℕ) (hk : k ≤ seL4MsgMaxLength) (ws : Fin k → SeL4Word) (h0 : HyperStack maxProcs),
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (writeIPCWords (crypto := crypto) k ws)
      (fun _ h1 =>
        h1.signKey = h0.signKey ∧
        h1.mmap = h0.mmap ∧
        h1.frames = h0.frames ∧
        ∀ j : Fin k, h1.ipcMsg ⟨j.val, by omega⟩ = ws j)
  | 0, _, _, h0 =>
    StateTransitionSpec.Hoare.pure _ _ _ fun h hh => by
      subst hh
      exact ⟨rfl, rfl, rfl, fun j => Fin.elim0 j⟩
  | k + 1, hk, ws, h0 => by
    unfold writeIPCWords
    have hklt : k < seL4MsgMaxLength := by omega
    refine StateTransitionSpec.Hoare.bind
      (hoare_writeIPCWords crypto k (by omega) (fun j => ws j.castSucc) h0) fun _ => ?_
    refine StateTransitionSpec.Hoare.call _ _ _ fun (h : HyperStack maxProcs) hh => ?_
    rcases hh with ⟨hkey, hmmap, hframes, hprev⟩
    refine ⟨hklt, fun h1 _ hstep => ?_⟩
    change spStepFn crypto h (.seL4SetMR k (ws ⟨k, Nat.lt_succ_self k⟩)) = (h1, _) at hstep
    rw [spStepFn_seL4SetMR_of_lt _ _ hklt] at hstep
    rcases Prod.mk.inj hstep with ⟨h1eq, _⟩
    have h1eq' : h1 = HyperStack.setIPCWord h ⟨k, hklt⟩ (ws ⟨k, Nat.lt_succ_self k⟩) := h1eq.symm
    rw [h1eq']
    refine ⟨?_, ?_, ?_, fun j => ?_⟩
    · rw [HyperStack.setIPCWord_signKey]; exact hkey
    · rw [HyperStack.setIPCWord_mmap]; exact hmmap
    · rw [HyperStack.setIPCWord_frames]; exact hframes
    · by_cases hj : j.val = k
      · have hjfin : j = ⟨k, Nat.lt_succ_self k⟩ := by ext; exact hj
        rw [hjfin]
        exact HyperStack.setIPCWord_ipcMsg_self h ⟨k, hklt⟩ (ws ⟨k, Nat.lt_succ_self k⟩)
      · have hjlt : j.val < k := by omega
        have hne : (⟨j.val, by omega⟩ : Fin seL4MsgMaxLength) ≠ ⟨k, hklt⟩ := by
          intro heq
          exact hj (congrArg Fin.val heq)
        rw [HyperStack.setIPCWord_ipcMsg_ne h ⟨k, hklt⟩ ⟨j.val, by omega⟩ _ hne]
        have hcast := hprev ⟨j.val, hjlt⟩
        simpa only [Fin.castSucc_mk, Fin.eta] using hcast

private theorem hoare_allocOnTop {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hBase : HyperStack maxProcs) (top : List (List UInt8)) (bytes : List UInt8) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = { hBase with frames := hBase.frames ++ [top] })
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) (.allocStack bytes))
      (fun loc h1 =>
        h1 = { hBase with frames := hBase.frames ++ [top ++ [bytes]] } ∧
        loc = MemLoc.stack hBase.frames.length top.length) := by
  have hvalid : spOpValid (sigWords := sigWords)
      ({ hBase with frames := hBase.frames ++ [top] } : HyperStack maxProcs)
      (.allocStack bytes) := by
    change 0 < ({ hBase with frames := hBase.frames ++ [top] } : HyperStack maxProcs).tip
    rw [HyperStack.tip_eq_length]
    simp
  refine StateTransitionSpec.Hoare.consequence
    (hoare_spCall crypto { hBase with frames := hBase.frames ++ [top] } (.allocStack bytes) hvalid)
    (fun _ hh => hh)
    (fun loc h1 hpost => ?_)
  simpa only [spStepFn_allocStack, HyperStack.allocStack_on_top] using hpost

/-- **Unified Formal Verification Theorem for Runtime `SP`** (Section 5.2, `main.tex:768-952`,
Equation (1) `eq:sign`, Fig. 6 `fig:functional_correctness_sign_assertion`, Fig. 7
`fig:invariance`):
Provided the signature fits in the 120-word `seL4_IPCBuffer` (`sigWords ≤ 120`, satisfied by both
Ed25519 with `sigWords = 8` and HMAC-SHA256 with `sigWords = 4`), executing `spRuntimeClient` from
any initial hyper-stack `h0` is demonically admissible (memory-safe) and establishes:
1. **Functional correctness (Equation (1) & Fig. 6)**: the returned signature equals
   `crypto.sign h0.signKey (crypto.hash (attestPayload chal pk (h0.mmap badge)))`;
2. **State invariance (Fig. 7)**: `h1.mmap = h0.mmap` and `h1.signKey = h0.signKey`;
3. **Memory safety (`Stack` effect & `modifies`)**: `h1.tip = h0.tip`,
   `∀ l, h1.live l ↔ h0.live l`, and `HyperStack.Modifies {MemLoc.ipcBuffer} h0 h1`. -/
theorem spRuntime_hoare {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (h0 : HyperStack maxProcs)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords)
      (fun sig h1 =>
        StackEffect
          (fun hInit res hFinal =>
            res = crypto.sign hInit.signKey
              (crypto.hash (attestPayload (uintsToBytesBE chalWords)
                (uintsToBytesBE pkWords) (hInit.mmap badge))) ∧
            hFinal.mmap = hInit.mmap ∧
            hFinal.signKey = hInit.signKey ∧
            HyperStack.Modifies {MemLoc.ipcBuffer} hInit hFinal)
          h0 sig h1) := by
  let hA : HyperStack maxProcs := h0.loadRequestIPC chalWords pkWords
  let hB : HyperStack maxProcs := { hA with frames := hA.frames ++ [[]] }
  have hPushEq : hA.pushFrame = hB := by
    ext <;> simp [hB]
  unfold spRuntimeClient
  -- Step 1: seL4_Recv
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto h0 (.seL4Recv badge chalWords pkWords) trivial) fun pid => ?_
  refine hoare_of_prop fun hpid => ?_
  simp only [spStepFn_seL4Recv] at hpid ⊢
  rw [show pid = badge from hpid]
  -- Step 2: pushFrame
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_spCall crypto hA .pushFrame trivial)
      (fun _ hh => hh)
      (fun _ h1 hp => by simpa only [spStepFn_pushFrame, hPushEq] using hp.1)) fun _ => ?_
  -- Step 3: read4IPCWords 0 (chalWords)
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_read4IPCWords crypto hB 0 (by decide))
      (fun _ hh => hh)
      (fun cWords h1 hc => (⟨hc.1, funext fun j => by
        have hj := hc.2 j
        simpa only [hB, hA, Nat.zero_add, HyperStack.loadRequestIPC_chal] using hj⟩ :
          h1 = hB ∧ cWords = chalWords))) fun cWords => ?_
  refine hoare_of_prop fun hcWords => ?_
  rw [hcWords]
  -- Step 4: read4IPCWords 4 (pkWords)
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_read4IPCWords crypto hB 4 (by decide))
      (fun _ hh => hh)
      (fun pWords h1 hp => (⟨hp.1, funext fun j => by
        have hj := hp.2 j
        simpa only [hB, hA, HyperStack.loadRequestIPC_pk] using hj⟩ :
          h1 = hB ∧ pWords = pkWords))) fun pWords => ?_
  refine hoare_of_prop fun hpWords => ?_
  rw [hpWords]
  -- Steps 5–6: allocStack chalBytes and pkBytes
  set chalBytes : ByteBlock 32 := uintsToBytesBE chalWords
  set pkBytes : ByteBlock 32 := uintsToBytesBE pkWords
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA [] (List.ofFn chalBytes))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA [List.ofFn chalBytes] (List.ofFn pkBytes))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  -- Step 7: readMmap badge
  let hS2 : HyperStack maxProcs :=
    { hA with frames := hA.frames ++ [[List.ofFn chalBytes, List.ofFn pkBytes]] }
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto hS2 (.readMmap badge) trivial) fun measBytes => ?_
  refine hoare_of_prop fun hmeas => ?_
  simp only [spStepFn_readMmap] at ⊢
  simp only [spStepFn_readMmap, hS2, hA, HyperStack.loadRequestIPC_mmap] at hmeas
  rw [show measBytes = h0.mmap badge from hmeas]
  -- Steps 8–9: allocStack measBytes and payload
  set payload : ByteBlock 96 := attestPayload chalBytes pkBytes (h0.mmap badge)
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA [List.ofFn chalBytes, List.ofFn pkBytes]
        (List.ofFn (h0.mmap badge)))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA
        [List.ofFn chalBytes, List.ofFn pkBytes, List.ofFn (h0.mmap badge)]
        (List.ofFn payload))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  -- Step 10: hashPayload payload
  let hS4 : HyperStack maxProcs :=
    { hA with frames := hA.frames ++ [[List.ofFn chalBytes, List.ofFn pkBytes,
        List.ofFn (h0.mmap badge), List.ofFn payload]] }
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto hS4 (.hashPayload payload) trivial) fun digest => ?_
  refine hoare_of_prop fun hdig => ?_
  simp only [spStepFn_hashPayload] at hdig ⊢
  rw [show digest = crypto.hash payload from hdig]
  -- Step 11: allocStack digest
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA
        [List.ofFn chalBytes, List.ofFn pkBytes, List.ofFn (h0.mmap badge), List.ofFn payload]
        (List.ofFn (crypto.hash payload)))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  -- Step 12: signDigest
  let hS5 : HyperStack maxProcs :=
    { hA with frames := hA.frames ++ [[List.ofFn chalBytes, List.ofFn pkBytes,
        List.ofFn (h0.mmap badge), List.ofFn payload, List.ofFn (crypto.hash payload)]] }
  refine StateTransitionSpec.Hoare.bind
    (hoare_spCall crypto hS5 (.signDigest (crypto.hash payload)) trivial) fun sigBytes => ?_
  refine hoare_of_prop fun hsigEq => ?_
  simp only [spStepFn_signDigest] at ⊢
  simp only [spStepFn_signDigest, hS5, hA, HyperStack.loadRequestIPC_signKey] at hsigEq
  rw [show sigBytes = crypto.sign h0.signKey (crypto.hash payload) from hsigEq]
  -- Step 13: allocStack sigBytes
  set top6 : List (List UInt8) :=
    [List.ofFn chalBytes, List.ofFn pkBytes, List.ofFn (h0.mmap badge), List.ofFn payload,
     List.ofFn (crypto.hash payload),
     List.ofFn (crypto.sign h0.signKey (crypto.hash payload))]
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.consequence
      (hoare_allocOnTop crypto hA
        [List.ofFn chalBytes, List.ofFn pkBytes, List.ofFn (h0.mmap badge), List.ofFn payload,
         List.ofFn (crypto.hash payload)]
        (List.ofFn (crypto.sign h0.signKey (crypto.hash payload))))
      (fun _ hh => hh) (fun _ _ h => h.1)) fun _ => ?_
  -- Step 14: writeIPCWords
  let hPreWrite : HyperStack maxProcs := { hA with frames := hA.frames ++ [top6] }
  refine StateTransitionSpec.Hoare.bind
    (hoare_writeIPCWords crypto sigWords hsig
      (uintsFromBytesBE (crypto.sign h0.signKey (crypto.hash payload))) hPreWrite)
    fun _ => ?_
  -- Step 15: popFrame
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.call (D := spMachineSpec maxProcs sigWords crypto) _ .popFrame
      (fun _ (h1 : HyperStack maxProcs) =>
        h1.signKey = h0.signKey ∧
        h1.mmap = h0.mmap ∧
        h1.frames = h0.frames ∧
        ∀ j : Fin sigWords, h1.ipcMsg ⟨j.val, by omega⟩ =
          uintsFromBytesBE (crypto.sign h0.signKey (crypto.hash payload)) j)
      fun (h : HyperStack maxProcs) hh => ?_) fun _ => ?_
  · rcases hh with ⟨hkey, hmmap, hframes, hipc⟩
    have htip : 0 < h.tip := by
      rw [HyperStack.tip_eq_length, hframes]
      simp [hPreWrite]
    refine ⟨htip, fun h1 _ hstep => ?_⟩
    change spStepFn crypto h .popFrame = (h1, _) at hstep
    rw [spStepFn_popFrame] at hstep
    rcases Prod.mk.inj hstep with ⟨h1eq, _⟩
    have h1eq' : h1 = h.popFrame := h1eq.symm
    rw [h1eq']
    have hframes' : h.popFrame.frames = h0.frames := by
      rw [HyperStack.popFrame_frames, hframes]
      simp [hPreWrite, hA]
    refine ⟨?_, ?_, hframes', fun j => ?_⟩
    · rw [HyperStack.popFrame_signKey, hkey]
      exact HyperStack.loadRequestIPC_signKey h0 chalWords pkWords
    · rw [HyperStack.popFrame_mmap, hmmap]
      exact HyperStack.loadRequestIPC_mmap h0 chalWords pkWords
    · rw [HyperStack.popFrame_ipcMsg]
      exact hipc j
  -- Step 16: seL4_Reply
  refine StateTransitionSpec.Hoare.bind
    (StateTransitionSpec.Hoare.call (D := spMachineSpec maxProcs sigWords crypto) _
      (.seL4Reply sigWords)
      (fun (replyWords : Fin sigWords → SeL4Word) (h1 : HyperStack maxProcs) =>
        h1.signKey = h0.signKey ∧
        h1.mmap = h0.mmap ∧
        h1.frames = h0.frames ∧
        replyWords = uintsFromBytesBE (crypto.sign h0.signKey (crypto.hash payload)))
      fun (h : HyperStack maxProcs) hh => ?_) fun replyWords => ?_
  · rcases hh with ⟨hkey, hmmap, hframes, hipc⟩
    refine ⟨hsig, fun h1 out hstep => ?_⟩
    change spStepFn crypto h (.seL4Reply sigWords) = (h1, out) at hstep
    rw [spStepFn_seL4Reply] at hstep
    rcases Prod.mk.inj hstep with ⟨h1eq, houteq⟩
    have h1eq' : h1 = h := h1eq.symm
    have houteq' : out = fun j : Fin sigWords =>
        if hj : j.val < seL4MsgMaxLength then h.ipcMsg ⟨j.val, hj⟩ else (0 : SeL4Word) :=
      houteq.symm
    rw [h1eq', houteq']
    refine ⟨hkey, hmmap, hframes, funext fun j => ?_⟩
    simp only [show j.val < seL4MsgMaxLength by omega, dite_true]
    exact hipc j
  -- Step 17: pure (uintsToBytesBE replyWords)
  refine StateTransitionSpec.Hoare.pure _ _ _ fun h hh => ?_
  rcases hh with ⟨hkey, hmmap, hframes, hreply⟩
  refine StackEffect.mk ?_ (HyperStack.tip_eq_of_frames_eq hframes)
    (HyperStack.live_iff_of_frames_eq hframes)
  refine ⟨?_, hmmap, hkey, HyperStack.modifies_ipcBuffer_of_eq hkey hmmap hframes⟩
  rw [hreply, uintsToBytesBE_fromBytesBE]

/-- **Functional Correctness of Runtime `SP` (Equation (1) & Fig. 6, `main.tex:679-681, 892-910`)**:
Every valid execution of `spRuntimeClient` returns the exact signature
`Sign(K, Hash(Chal ‖ pk ‖ mmap[badge]))`. -/
theorem spRuntime_functional_correctness {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (h0 h1 : HyperStack maxProcs)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
    (sig : ByteBlock (8 * sigWords)) {tr : (spMachineSpec maxProcs sigWords crypto).Transcript}
    (hrun : (spMachineSpec maxProcs sigWords crypto).ClientRun h0
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords) sig h1 tr) :
    sig = crypto.sign h0.signKey
      (crypto.hash (attestPayload (uintsToBytesBE chalWords)
        (uintsToBytesBE pkWords) (h0.mmap badge))) :=
  ((spRuntime_hoare crypto hsig h0 badge chalWords pkWords h0 rfl).2 sig h1 tr hrun).post.1

/-- **State Invariance of Runtime `SP` (Fig. 7 `fig:invariance`, `main.tex:912-927`)**:
Every valid execution of `spRuntimeClient` preserves both `mmap` and `signKey` identically. -/
theorem spRuntime_state_invariance {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (h0 h1 : HyperStack maxProcs)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
    (sig : ByteBlock (8 * sigWords)) {tr : (spMachineSpec maxProcs sigWords crypto).Transcript}
    (hrun : (spMachineSpec maxProcs sigWords crypto).ClientRun h0
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords) sig h1 tr) :
    h1.mmap = h0.mmap ∧ h1.signKey = h0.signKey := by
  have h := ((spRuntime_hoare crypto hsig h0 badge chalWords pkWords h0 rfl).2 sig h1 tr hrun).post
  exact ⟨h.2.1, h.2.2.1⟩

/-- **Memory Safety of Runtime `SP` (Section 5.2, `main.tex:930-946`)**:
`spRuntimeClient` is demonically admissible (all buffer accesses live and in-bounds), preserves
stack tip and buffer liveness (`StackEffect`), and modifies at most `{MemLoc.ipcBuffer}`. -/
theorem spRuntime_memory_safety {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (h0 : HyperStack maxProcs)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs sigWords crypto).DemonicValid h0
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords) ∧
    ∀ sig h1 tr,
      (spMachineSpec maxProcs sigWords crypto).ClientRun h0
        (spRuntimeClient (crypto := crypto) badge chalWords pkWords) sig h1 tr →
      h1.tip = h0.tip ∧ (∀ l, h1.live l ↔ h0.live l) ∧
        HyperStack.Modifies {MemLoc.ipcBuffer} h0 h1 := by
  have h := spRuntime_hoare crypto hsig h0 badge chalWords pkWords h0 rfl
  refine ⟨h.1, fun sig h1 tr hrun => ?_⟩
  have hp := h.2 sig h1 tr hrun
  exact ⟨hp.tip_eq, hp.live_iff, hp.post.2.2.2⟩

/-- **Pairwise Disjointness of All `SP` Global and Stack Buffers (Section 5.2,
`main.tex:931-932`)**: The 3 root-region buffers (`ipcBuffer`, `signKey`, `mmap`) and the 6 stack
buffers allocated during an iteration of `spRuntimeClient` at frame depth `tip` are pairwise
disjoint. -/
theorem spRuntime_buffers_disjoint (tip : ℕ) :
    ([MemLoc.ipcBuffer, MemLoc.signKey, MemLoc.mmap,
      MemLoc.stack tip 0, MemLoc.stack tip 1, MemLoc.stack tip 2,
      MemLoc.stack tip 3, MemLoc.stack tip 4, MemLoc.stack tip 5] : List MemLoc).Nodup := by
  simp [List.nodup_cons]

/-- Concrete instantiation of `spRuntime_hoare` for **Ed25519** (`sigWords = 8`, 64-byte signature,
`main.tex:870, 898`). -/
theorem spRuntime_hoare_ed25519 {maxProcs : ℕ} (crypto : CryptoOps 8)
    (h0 : HyperStack maxProcs) (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs 8 crypto).Hoare
      (fun h => h = h0)
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords)
      (fun sig h1 =>
        StackEffect
          (fun hInit res hFinal =>
            res = crypto.sign hInit.signKey
              (crypto.hash (attestPayload (uintsToBytesBE chalWords)
                (uintsToBytesBE pkWords) (hInit.mmap badge))) ∧
            hFinal.mmap = hInit.mmap ∧
            hFinal.signKey = hInit.signKey ∧
            HyperStack.Modifies {MemLoc.ipcBuffer} hInit hFinal)
          h0 sig h1) :=
  spRuntime_hoare crypto (by decide) h0 badge chalWords pkWords

/-- Concrete instantiation of `spRuntime_hoare` for **HMAC-SHA256** (`sigWords = 4`, 32-byte tag,
`main.tex:870`). -/
theorem spRuntime_hoare_hmac_sha256 {maxProcs : ℕ} (crypto : CryptoOps 4)
    (h0 : HyperStack maxProcs) (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs 4 crypto).Hoare
      (fun h => h = h0)
      (spRuntimeClient (crypto := crypto) badge chalWords pkWords)
      (fun sig h1 =>
        StackEffect
          (fun hInit res hFinal =>
            res = crypto.sign hInit.signKey
              (crypto.hash (attestPayload (uintsToBytesBE chalWords)
                (uintsToBytesBE pkWords) (hInit.mmap badge))) ∧
            hFinal.mmap = hInit.mmap ∧
            hFinal.signKey = hInit.signKey ∧
            HyperStack.Modifies {MemLoc.ipcBuffer} hInit hFinal)
          h0 sig h1) :=
  spRuntime_hoare crypto (by decide) h0 badge chalWords pkWords

private theorem runSPClient_call {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (op : SPOp maxProcs sigWords) :
    runSPClient crypto h
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) op) =
      ((spStepFn crypto h op).1, (spStepFn crypto h op).2, [spStepObs h op]) := rfl

private theorem runSPClient_read4IPCWords {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (offset : ℕ) (hoff : offset + 4 ≤ seL4MsgMaxLength) :
    (runSPClient crypto h (read4IPCWords (crypto := crypto) offset)).1 = h ∧
    (∀ j : Fin 4,
      (runSPClient crypto h (read4IPCWords (crypto := crypto) offset)).2.1 j =
        h.ipcMsg ⟨offset + j.val, by omega⟩) ∧
    (runSPClient crypto h (read4IPCWords (crypto := crypto) offset)).2.2 =
      [.getMR offset, .getMR (offset + 1), .getMR (offset + 2), .getMR (offset + 3)] := by
  have h0 : offset < seL4MsgMaxLength := by omega
  have h1 : offset + 1 < seL4MsgMaxLength := by omega
  have h2 : offset + 2 < seL4MsgMaxLength := by omega
  have h3 : offset + 3 < seL4MsgMaxLength := by omega
  have hrun : runSPClient crypto h (read4IPCWords (crypto := crypto) offset) =
      (h, (fun j : Fin 4 =>
        match j with
        | ⟨0, _⟩ => h.ipcMsg ⟨offset, h0⟩
        | ⟨1, _⟩ => h.ipcMsg ⟨offset + 1, h1⟩
        | ⟨2, _⟩ => h.ipcMsg ⟨offset + 2, h2⟩
        | ⟨3, _⟩ => h.ipcMsg ⟨offset + 3, h3⟩),
       [.getMR offset, .getMR (offset + 1), .getMR (offset + 2), .getMR (offset + 3)]) := by
    unfold read4IPCWords
    rw [runSPClient_bind, runSPClient_call]
    simp only [spStepFn_seL4GetMR_of_lt _ _ h0, spStepObs_seL4GetMR]
    rw [runSPClient_bind, runSPClient_call]
    simp only [spStepFn_seL4GetMR_of_lt _ _ h1, spStepObs_seL4GetMR]
    rw [runSPClient_bind, runSPClient_call]
    simp only [spStepFn_seL4GetMR_of_lt _ _ h2, spStepObs_seL4GetMR]
    rw [runSPClient_bind, runSPClient_call]
    simp only [spStepFn_seL4GetMR_of_lt _ _ h3, spStepObs_seL4GetMR, runSPClient,
      List.cons_append, List.nil_append]
  rw [hrun]
  refine ⟨rfl, fun j => ?_, rfl⟩
  rcases j with ⟨jv, hjv⟩
  have hc : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

private theorem runSPClient_writeIPCWords_trace {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) :
    ∀ (k : ℕ) (ws : Fin k → SeL4Word) (h : HyperStack maxProcs),
      (runSPClient crypto h (writeIPCWords (crypto := crypto) k ws)).1.frames = h.frames ∧
      (runSPClient crypto h (writeIPCWords (crypto := crypto) k ws)).2.2 =
        (List.range k).map ObsEvent.setMR
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, ws, h => by
    have ih := runSPClient_writeIPCWords_trace crypto k (fun j => ws j.castSucc) h
    have hstep :
        runSPClient crypto h (writeIPCWords (crypto := crypto) (k + 1) ws) =
          let r1 := runSPClient crypto h
            (writeIPCWords (crypto := crypto) k (fun j => ws j.castSucc))
          let r2 := spStepFn crypto r1.1 (.seL4SetMR k (ws ⟨k, Nat.lt_succ_self k⟩))
          (r2.1, r2.2, r1.2.2 ++ [.setMR k]) := by
      change runSPClient crypto h
        ((writeIPCWords (crypto := crypto) k (fun j => ws j.castSucc)).bind fun _ =>
          StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
            (.seL4SetMR k (ws ⟨k, Nat.lt_succ_self k⟩))) = _
      rw [runSPClient_bind, runSPClient_call]
      simp only [spStepObs_seL4SetMR]
      rfl
    rw [hstep]
    dsimp only
    constructor
    · rw [spStepFn_seL4SetMR_frames]
      exact ih.1
    · rw [ih.2, List.range_succ, List.map_append]
      rfl

/-- Closed-form observable trace of one runtime iteration of `spRuntimeClient`: depends ONLY on
`h.tip`, `badge.val`, and `sigWords` — never on `h.signKey` or any secret intermediate bytes. -/
theorem clientObsTrace_spRuntime {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    clientObsTrace crypto h (spRuntimeClient (crypto := crypto) badge chalWords pkWords) =
      [.recvIPC 8, .pushFrame,
       .getMR 0, .getMR 1, .getMR 2, .getMR 3,
       .getMR 4, .getMR 5, .getMR 6, .getMR 7,
       .allocStack h.tip 0 32, .allocStack h.tip 1 32,
       .readMmap badge.val, .allocStack h.tip 2 32,
       .allocStack h.tip 3 96, .hashOp 96, .allocStack h.tip 4 32,
       .signOp 32 (8 * sigWords), .allocStack h.tip 5 (8 * sigWords)] ++
      (List.range sigWords).map ObsEvent.setMR ++
      [.popFrame, .replyIPC sigWords] := by
  let hA : HyperStack maxProcs := h.loadRequestIPC chalWords pkWords
  have hPushEq : hA.pushFrame = { hA with frames := hA.frames ++ [[]] } := by
    ext <;> simp
  unfold clientObsTrace spRuntimeClient
  rw [runSPClient_bind, runSPClient_call, spStepFn_seL4Recv, spStepObs_seL4Recv]
  rw [runSPClient_bind, runSPClient_call, spStepFn_pushFrame, spStepObs_pushFrame]
  simp only [show h.loadRequestIPC chalWords pkWords = hA from rfl, hPushEq]
  rw [runSPClient_bind]
  have hr0 := runSPClient_read4IPCWords crypto { hA with frames := hA.frames ++ [[]] } 0 (by decide)
  rw [hr0.1, hr0.2.2]
  rw [runSPClient_bind]
  have hr4 := runSPClient_read4IPCWords crypto { hA with frames := hA.frames ++ [[]] } 4 (by decide)
  rw [hr4.1, hr4.2.2]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_nil, List.length_ofFn, List.nil_append]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_cons, List.length_nil, List.length_ofFn,
    List.cons_append, List.nil_append]
  rw [runSPClient_bind, runSPClient_call, spStepFn_readMmap, spStepObs_readMmap]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_cons, List.length_nil, List.length_ofFn,
    List.cons_append, List.nil_append]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_cons, List.length_nil, List.length_ofFn,
    List.cons_append, List.nil_append]
  rw [runSPClient_bind, runSPClient_call, spStepFn_hashPayload, spStepObs_hashPayload]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_cons, List.length_nil, List.length_ofFn,
    List.cons_append, List.nil_append]
  rw [runSPClient_bind, runSPClient_call, spStepFn_signDigest, spStepObs_signDigest]
  rw [runSPClient_bind, runSPClient_call, spStepFn_allocStack, spStepObs_allocStack_on_top]
  simp only [HyperStack.allocStack_on_top, List.length_cons, List.length_nil, List.length_ofFn,
    List.cons_append, List.nil_append]
  rw [runSPClient_bind]
  have hw := runSPClient_writeIPCWords_trace (maxProcs := maxProcs) crypto sigWords
  rw [(hw _ _).2]
  rw [runSPClient_bind, runSPClient_call, spStepFn_popFrame, spStepObs_popFrame]
  rw [runSPClient_bind, runSPClient_call, spStepFn_seL4Reply, spStepObs_seL4Reply]
  simp only [runSPClient, hA, HyperStack.loadRequestIPC_frames, HyperStack.tip_eq_length,
    List.cons_append, List.nil_append]

/-- **Secret Independence (Constant-Time Trace Non-Interference) of Runtime `SP`
(Sections 2.4 & 5.2, `main.tex:479-480, 948-951`)**:
For any two `HyperStack.LowEquiv` initial states `h₁, h₂` (identical public state, completely
arbitrary secret keys `h₁.signKey` and `h₂.signKey`), executing `spRuntimeClient` emits the exact
same low-level observable memory-access and control-flow trace (and identical execution length). -/
theorem spRuntime_secret_independence {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    {h₁ h₂ : HyperStack maxProcs} (heq : HyperStack.LowEquiv h₁ h₂)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    clientObsTrace crypto h₁ (spRuntimeClient (crypto := crypto) badge chalWords pkWords) =
      clientObsTrace crypto h₂ (spRuntimeClient (crypto := crypto) badge chalWords pkWords) := by
  rw [clientObsTrace_spRuntime, clientObsTrace_spRuntime, heq.tip_eq]

/-- Timing (step-count) independence corollary of `spRuntime_secret_independence`. -/
theorem spRuntime_timing_independence {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    {h₁ h₂ : HyperStack maxProcs} (heq : HyperStack.LowEquiv h₁ h₂)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (clientObsTrace crypto h₁
        (spRuntimeClient (crypto := crypto) badge chalWords pkWords)).length =
      (clientObsTrace crypto h₂
        (spRuntimeClient (crypto := crypto) badge chalWords pkWords)).length :=
  congrArg List.length (spRuntime_secret_independence crypto heq badge chalWords pkWords)

/-- Transition label for one complete `(Listen, Request, Sign, Response)` runtime iteration of `SP`
in `spRuntimeLTS`. -/
@[ext]
structure SPRuntimeLabel (maxProcs sigWords : ℕ) : Type where
  /-- Unforgeable sender endpoint badge mapped to `P_ID`. -/
  badge : Fin maxProcs
  /-- 4-word (32-byte) challenge received via `seL4` IPC. -/
  chalWords : Fin 4 → SeL4Word
  /-- 4-word (32-byte) user-process public key received via `seL4` IPC. -/
  pkWords : Fin 4 → SeL4Word
  /-- Signature bytes returned by `SP` in the `Response` phase. -/
  sigBytes : ByteBlock (8 * sigWords)

/-- Labelled transition system (`Cslib.LTS`) of `SP`'s infinite runtime loop
`(Listen, Request, Sign, Response)^ω` (`main.tex:770-775`). Each step executes a valid `ClientRun`
of `spRuntimeClient`. -/
@[expose]
def spRuntimeLTS {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords) :
    LTS (HyperStack maxProcs) (SPRuntimeLabel maxProcs sigWords) where
  Tr h0 lbl h1 :=
    ∃ tr, (spMachineSpec maxProcs sigWords crypto).ClientRun h0
      (spRuntimeClient (crypto := crypto) lbl.badge lbl.chalWords lbl.pkWords)
      lbl.sigBytes h1 tr

/-- **Progress / Liveness of Runtime `SP`**: From any hyper-stack `h0`, provided
`sigWords ≤ 120`, there exists a valid `spRuntimeLTS` transition executing `spRuntimeClient` on
`(badge, chalWords, pkWords)` and outputting the exact Equation (1) signature. -/
theorem spRuntimeLTS_exists_step {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (h0 : HyperStack maxProcs)
    (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    ∃ (sig : ByteBlock (8 * sigWords)) (h1 : HyperStack maxProcs),
      (spRuntimeLTS (maxProcs := maxProcs) crypto).Tr h0
        ⟨badge, chalWords, pkWords, sig⟩ h1 ∧
      sig = crypto.sign h0.signKey
        (crypto.hash (attestPayload (uintsToBytesBE chalWords)
          (uintsToBytesBE pkWords) (h0.mmap badge))) := by
  have hhoare := spRuntime_hoare crypto hsig h0 badge chalWords pkWords h0 rfl
  obtain ⟨sig, h1, tr, hrun⟩ := hhoare.1.exists_clientRun
  exact ⟨sig, h1, ⟨tr, hrun⟩, (hhoare.2 sig h1 tr hrun).post.1⟩

/-- Single-step transition invariant (`Cslib.LTS.TrInv`) of `spRuntimeLTS`: `signKey`, `mmap`,
`tip`, and buffer liveness are preserved by every runtime iteration. -/
theorem spRuntimeLTS_trInv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (hInit : HyperStack maxProcs) :
    (spRuntimeLTS (maxProcs := maxProcs) crypto).TrInv
      (fun h => h.signKey = hInit.signKey ∧ h.mmap = hInit.mmap ∧
        h.tip = hInit.tip ∧ ∀ l, h.live l ↔ hInit.live l) := by
  intro h0 lbl h1 htr hinv
  rcases htr with ⟨tr, hrun⟩
  have hsf := spRuntime_state_invariance crypto hsig h0 h1 lbl.badge lbl.chalWords lbl.pkWords
    lbl.sigBytes hrun
  have hms := (spRuntime_memory_safety crypto hsig h0 lbl.badge lbl.chalWords lbl.pkWords).2
    lbl.sigBytes h1 tr hrun
  exact ⟨hsf.2.trans hinv.1, hsf.1.trans hinv.2.1, hms.1.trans hinv.2.2.1,
    fun l => (hms.2.1 l).trans (hinv.2.2.2 l)⟩

/-- Multi-step transition invariant (`Cslib.LTS.MTrInv`) of `spRuntimeLTS` via
`Cslib.LTS.mtrInv_of_trInv`. -/
theorem spRuntimeLTS_mtrInv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength) (hInit : HyperStack maxProcs) :
    (spRuntimeLTS (maxProcs := maxProcs) crypto).MTrInv
      (fun h => h.signKey = hInit.signKey ∧ h.mmap = hInit.mmap ∧
        h.tip = hInit.tip ∧ ∀ l, h.live l ↔ hInit.live l) :=
  LTS.mtrInv_of_trInv (spRuntimeLTS_trInv crypto hsig hInit)

/-- **Infinite Runtime Loop Invariant (`Cslib.LTS.OmegaExecution`, Section 5.2
`main.tex:770-775`)**: Along every infinite execution `(ss, μs)` of `SP`'s infinite
`(Listen, Request, Sign, Response)` loop, at every iteration `i : ℕ`:
1. `signKey` and `mmap` equal their boot-initialized values in `ss 0` (Fig. 7);
2. Stack tip and buffer liveness match `ss 0` (memory safety);
3. The emitted signature `(μs i).sigBytes` satisfies Equation (1) (`eq:sign` / Fig. 6) with the
   initial `(ss 0).signKey` and `(ss 0).mmap`. -/
theorem spRuntimeLTS_omega_invariant {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hsig : sigWords ≤ seL4MsgMaxLength)
    {ss : ωSequence (HyperStack maxProcs)}
    {μs : ωSequence (SPRuntimeLabel maxProcs sigWords)}
    (hω : (spRuntimeLTS (maxProcs := maxProcs) crypto).OmegaExecution ss μs) (i : ℕ) :
    (ss i).signKey = (ss 0).signKey ∧
    (ss i).mmap = (ss 0).mmap ∧
    (ss i).tip = (ss 0).tip ∧
    (∀ l, (ss i).live l ↔ (ss 0).live l) ∧
    (μs i).sigBytes = crypto.sign (ss 0).signKey
      (crypto.hash (attestPayload (uintsToBytesBE (μs i).chalWords)
        (uintsToBytesBE (μs i).pkWords) ((ss 0).mmap (μs i).badge))) := by
  have hmtr := hω.extract_mTr (Nat.zero_le i)
  have hinv := spRuntimeLTS_mtrInv crypto hsig (ss 0) (ss 0) (μs.extract 0 i) (ss i)
    hmtr ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  rcases hω i with ⟨tr, hrun⟩
  have hfc := spRuntime_functional_correctness crypto hsig (ss i) (ss (i + 1))
    (μs i).badge (μs i).chalWords (μs i).pkWords (μs i).sigBytes hrun
  rw [hinv.1, hinv.2.1] at hfc
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, hfc⟩

end Papers.arxiv_2308_11921
