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

public import Papers.arxiv_2308_11921.ByteEncoding
public import CslibFrontier.DataStructure.StateTransition.Hoare
public import Mathlib.Data.Set.Basic

/-!
# Low* Hyper-Stack Memory Model, seL4 API Specifications, and Hoare Triples

Formalizes the `Low*` hyper-stack memory model (`tip`, `pushFrame`, `popFrame`, `live`, `disjoint`,
`modifies`, and the `Stack` effect) from Section 2.3 (`subsec:bg_fstar`, `main.tex:417-454`) and
Section 5.2 (`subsec:fstar_impl`, `main.tex:780-951`, Fig. 5 `fig:sel4_GetMR`) of
`arXiv:2308.11921`, instantiated as a deterministic `Cslib.DataStructure.StateTransitionSpec`
carrying `Hoare` logic specifications for the `seL4` IPC system calls (`seL4_GetMR`, `seL4_SetMR`,
`seL4_Recv`, `seL4_Reply`) and constant-time observable traces.

## Main definitions

* `Papers.arxiv_2308_11921.Secrecy`: `PUB` / `SEC` secrecy classification (`main.tex:432-436`).
* `Papers.arxiv_2308_11921.MemLoc`: disjoint root-region (`ipcBuffer`, `signKey`, `mmap`) and
  stack-frame (`stack depth slot`) memory locations.
* `Papers.arxiv_2308_11921.HyperStack`: concrete hyper-stack state of the Signing Process (`SP`),
  including `seL4_IPCBuffer.msg` (120 `UInt64` words), `sign_key` (32 bytes), `mmap`
  (`maxProcs × 32` bytes), and dynamic stack frames (`frames`).
* `Papers.arxiv_2308_11921.HyperStack.Modifies`, `Papers.arxiv_2308_11921.StackEffect`:
  `Low*` frame-modification clause (`modifies s h0 h1`) and `Stack` effect (`tip h0 = tip h1` and
  `∀ x, live h1 x ↔ live h0 x`).
* `Papers.arxiv_2308_11921.CryptoOps`: concrete hash and signing primitive interface supporting
  both Ed25519 (`sigWords = 8`, 64 bytes) and HMAC-SHA256 (`sigWords = 4`, 32 bytes).
* `Papers.arxiv_2308_11921.spMachineSpec`: `Cslib.DataStructure.StateTransitionSpec` for the
  `SP` hyper-stack machine with `seL4` API operations and observable memory/control-flow events.

## Main results

* `Papers.arxiv_2308_11921.HyperStack.modifies_refl`,
  `Papers.arxiv_2308_11921.HyperStack.modifies_trans`,
  `Papers.arxiv_2308_11921.HyperStack.modifies_mono`: framing laws for `Low*` `modifies`.
* `Papers.arxiv_2308_11921.hoare_seL4_GetMR`: exact Hoare-logic specification of `seL4_GetMR`
  from Fig. 5 (`fig:sel4_GetMR`, `main.tex:839-843`): requires `i < 120`, ensures `StackEffect`,
  `Modifies ∅`, and returns `ipcMsg ⟨i, hi⟩`.
* `Papers.arxiv_2308_11921.hoare_seL4_SetMR`, `Papers.arxiv_2308_11921.hoare_seL4_Recv`,
  `Papers.arxiv_2308_11921.hoare_seL4_Reply`: Hoare specifications for the remaining `seL4`
  system calls (`main.tex:756-760, 794`), preserving `signKey` and `mmap`.
* `Papers.arxiv_2308_11921.spStep_obs_lowEquiv`: every primitive operation of `spMachineSpec`
  emits an observable trace independent of `signKey`.
-/

public section

namespace Papers.arxiv_2308_11921

open Cslib.DataStructure

/-- Secrecy classification of `F*`/`Low*` data (`PUB` vs `SEC`, Section 2.3 `main.tex:432-436`). -/
inductive Secrecy : Type
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Memory buffer locations in the `SP` hyper-stack: the three root-region (`HS.root`) global
buffers (`ipcBuffer`, `signKey`, `mmap`) and stack-allocated buffers indexed by frame depth and
slot (`main.tex:823-838, 930-946`). -/
inductive MemLoc : Type
  | ipcBuffer
  | signKey
  | mmap
  | stack (depth slot : ℕ)
  deriving DecidableEq, Repr

/-- Frame depth of a memory location (`0` for root-region globals, `depth + 1` for stack slots). -/
def MemLoc.frameOf : MemLoc → ℕ
  | .ipcBuffer => 0
  | .signKey => 0
  | .mmap => 0
  | .stack depth _ => depth + 1

/-- Secrecy level of a root or stack location (`signKey` is `SEC`, `ipcBuffer`/`mmap` are `PUB`). -/
def MemLoc.secrecyOf : MemLoc → Secrecy
  | .signKey => .sec
  | _ => .pub

/-- Concrete cryptographic operations invoked by `SP` during the `Sign` phase (`main.tex:679-681,
868-870`): a 96-byte-to-32-byte hash function (e.g., SHA2-256) and a signing/MAC function taking a
32-byte secret key and 32-byte digest to an `8 * sigWords`-byte signature (64 bytes / `sigWords = 8`
for Ed25519; 32 bytes / `sigWords = 4` for HMAC-SHA256). -/
@[ext]
structure CryptoOps (sigWords : ℕ) : Type where
  /-- Cryptographic hash function `Hash : ByteBlock 96 → ByteBlock 32` (SHA2-256 in PARseL). -/
  hash : ByteBlock 96 → ByteBlock 32
  /-- Cryptographic signing/MAC function `Sign(K, digest)` producing `8 * sigWords` bytes. -/
  sign : ByteBlock 32 → ByteBlock 32 → ByteBlock (8 * sigWords)

/-- Concrete `Low*` hyper-stack memory state of the PARseL Signing Process (`SP`) with capacity
for `maxProcs` measured user processes (`main.tex:441-454, 823-838, 912-946`). -/
@[ext]
structure HyperStack (maxProcs : ℕ) : Type where
  /-- Global `seL4_IPCBuffer.msg` array of length `120` in `HS.root` (Fig. 5). -/
  ipcMsg : Fin seL4MsgMaxLength → SeL4Word
  /-- Global `SP` secret key `s.sign_key` (32 bytes) in `HS.root` (Figs. 6–7). -/
  signKey : ByteBlock 32
  /-- Global `SP` measurement map `s.mmap` mapping each `P_ID` to a 32-byte digest (Fig. 7). -/
  mmap : Fin maxProcs → ByteBlock 32
  /-- Active stack frames above `HS.root`, stored bottom-up (`frames[d]` is stack frame `d + 1`),
  each containing its stack-allocated byte buffers. -/
  frames : List (List (List UInt8))

namespace HyperStack

variable {maxProcs : ℕ}

/-- Active stack-frame tip depth (`tip h` in `Low*`, Section 2.3 `main.tex:444-453`). -/
def tip (h : HyperStack maxProcs) : ℕ :=
  h.frames.length

/-- Look up the contents of stack buffer `(depth, slot)` if it is currently allocated. -/
def readStack? (h : HyperStack maxProcs) (depth slot : ℕ) : Option (List UInt8) :=
  (h.frames[depth]?).bind (fun fr => fr[slot]?)

/-- Buffer liveness predicate (`live h b` in `Low*`, Section 5.2 `main.tex:931-932`): global root
buffers are always live, while a stack buffer `(depth, slot)` is live iff frame `depth` is active
and contains slot `slot`. -/
def live (h : HyperStack maxProcs) : MemLoc → Prop
  | .ipcBuffer => True
  | .signKey => True
  | .mmap => True
  | .stack depth slot => (h.readStack? depth slot).isSome = true

/-- Liveness of root buffers holds in every hyper-stack state. -/
@[simp]
theorem live_ipcBuffer (h : HyperStack maxProcs) : h.live .ipcBuffer := trivial

/-- Liveness of `signKey` holds in every hyper-stack state. -/
@[simp]
theorem live_signKey (h : HyperStack maxProcs) : h.live .signKey := trivial

/-- Liveness of `mmap` holds in every hyper-stack state. -/
@[simp]
theorem live_mmap (h : HyperStack maxProcs) : h.live .mmap := trivial

/-- `Low*` frame-modification predicate `modifies S h0 h1` (`main.tex:934-935`): every root buffer
and every previously live stack buffer outside `S` preserves its exact contents from `h0` to `h1`.
-/
def Modifies (S : Set MemLoc) (h0 h1 : HyperStack maxProcs) : Prop :=
  (MemLoc.ipcBuffer ∉ S → h1.ipcMsg = h0.ipcMsg) ∧
  (MemLoc.signKey ∉ S → h1.signKey = h0.signKey) ∧
  (MemLoc.mmap ∉ S → h1.mmap = h0.mmap) ∧
  (∀ d s, MemLoc.stack d s ∉ S → h0.live (.stack d s) →
    h1.readStack? d s = h0.readStack? d s)

/-- Reflexivity of `Modifies`. -/
theorem modifies_refl (S : Set MemLoc) (h : HyperStack maxProcs) : Modifies S h h :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- Transitivity of `Modifies` across sequential operations. -/
theorem modifies_trans {S₁ S₂ : Set MemLoc} {h0 h1 h2 : HyperStack maxProcs}
    (h01 : Modifies S₁ h0 h1) (h12 : Modifies S₂ h1 h2) :
    Modifies (S₁ ∪ S₂) h0 h2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnot
    rw [h12.1 (fun h => hnot (Or.inr h)), h01.1 (fun h => hnot (Or.inl h))]
  · intro hnot
    rw [h12.2.1 (fun h => hnot (Or.inr h)), h01.2.1 (fun h => hnot (Or.inl h))]
  · intro hnot
    rw [h12.2.2.1 (fun h => hnot (Or.inr h)), h01.2.2.1 (fun h => hnot (Or.inl h))]
  · intro d s hnot hlive0
    have heq01 := h01.2.2.2 d s (fun h => hnot (Or.inl h)) hlive0
    have hlive1 : h1.live (.stack d s) := by
      simp only [live] at hlive0 ⊢
      rw [heq01]
      exact hlive0
    rw [h12.2.2.2 d s (fun h => hnot (Or.inr h)) hlive1, heq01]

/-- Monotonicity of `Modifies` under footprint inclusion. -/
theorem modifies_mono {S₁ S₂ : Set MemLoc} {h0 h1 : HyperStack maxProcs}
    (hsub : S₁ ⊆ S₂) (h : Modifies S₁ h0 h1) : Modifies S₂ h0 h1 :=
  ⟨fun hn => h.1 (fun hm => hn (hsub hm)),
   fun hn => h.2.1 (fun hm => hn (hsub hm)),
   fun hn => h.2.2.1 (fun hm => hn (hsub hm)),
   fun d s hn hl => h.2.2.2 d s (fun hm => hn (hsub hm)) hl⟩

/-- Any transition whose modified footprint excludes `signKey` preserves `signKey` (Fig. 7). -/
theorem signKey_eq_of_modifies {S : Set MemLoc} {h0 h1 : HyperStack maxProcs}
    (h : Modifies S h0 h1) (hn : MemLoc.signKey ∉ S) : h1.signKey = h0.signKey :=
  h.2.1 hn

/-- Any transition whose modified footprint excludes `mmap` preserves `mmap` (Fig. 7). -/
theorem mmap_eq_of_modifies {S : Set MemLoc} {h0 h1 : HyperStack maxProcs}
    (h : Modifies S h0 h1) (hn : MemLoc.mmap ∉ S) : h1.mmap = h0.mmap :=
  h.2.2.1 hn

/-- Push a fresh empty stack frame onto the hyper-stack (`push_frame`, Section 2.3). -/
def pushFrame (h : HyperStack maxProcs) : HyperStack maxProcs :=
  { h with frames := h.frames ++ [[]] }

/-- Pop the active top stack frame from the hyper-stack (`pop_frame`, Section 2.3). -/
def popFrame (h : HyperStack maxProcs) : HyperStack maxProcs :=
  { h with frames := h.frames.dropLast }

/-- Allocate a new byte buffer `bytes` in the currently active top stack frame (`alloca`/`create`,
Section 5.2 `main.tex:877-878`). Returns the updated hyper-stack and the newly allocated location
`(depth, slot)` (or `(0, 0)` if no stack frame is open). -/
def allocStack (h : HyperStack maxProcs) (bytes : List UInt8) :
    HyperStack maxProcs × MemLoc :=
  match h.frames.reverse with
  | [] => (h, .stack 0 0)
  | top :: rest =>
    let depth := rest.length
    let slot := top.length
    let frames' := rest.reverse ++ [top ++ [bytes]]
    ({ h with frames := frames' }, .stack depth slot)

/-- Update a single word in `seL4_IPCBuffer.msg` (`seL4_SetMR`, Section 5.2). -/
def setIPCWord (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength) (w : SeL4Word) :
    HyperStack maxProcs :=
  { h with ipcMsg := fun j => if j = i then w else h.ipcMsg j }

/-- Replace the first `8` words of `seL4_IPCBuffer.msg` upon receiving a `Request` IPC message
containing a 4-word challenge and 4-word public key (`seL4_Recv`, Section 4.4 & 5.2). -/
def loadRequestIPC (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    HyperStack maxProcs :=
  { h with
    ipcMsg := fun j =>
      if h1 : j.val < 4 then chalWords ⟨j.val, h1⟩
      else if h2 : j.val < 8 then pkWords ⟨j.val - 4, by omega⟩
      else h.ipcMsg j }

/-- Pushing a frame increases `tip` by `1`. -/
@[simp]
theorem tip_pushFrame (h : HyperStack maxProcs) : h.pushFrame.tip = h.tip + 1 := by
  simp [tip, pushFrame]

/-- Popping after pushing restores the exact hyper-stack state. -/
@[simp]
theorem popFrame_pushFrame (h : HyperStack maxProcs) : h.pushFrame.popFrame = h := by
  cases h
  simp [pushFrame, popFrame]

/-- Pushing a frame preserves `signKey`, `mmap`, `ipcMsg`, and all previously live stack slots
(`Modifies ∅`). -/
theorem modifies_pushFrame (h : HyperStack maxProcs) : Modifies ∅ h h.pushFrame := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro d s _ hlive
  simp only [live] at hlive
  unfold readStack? at hlive ⊢
  simp only [pushFrame]
  cases hget : h.frames[d]? with
  | none => simp [hget] at hlive
  | some fr =>
    have hd : d < h.frames.length := by
      by_contra hge
      have hge' : h.frames.length ≤ d := Nat.le_of_not_lt hge
      rw [List.getElem?_eq_none hge'] at hget
      cases hget
    rw [List.getElem?_append_left hd, hget]

private theorem allocStack_frames_eq (h : HyperStack maxProcs) (top : List (List UInt8))
    (bytes : List UInt8) :
    (allocStack { h with frames := h.frames ++ [top] } bytes) =
      ({ h with frames := h.frames ++ [top ++ [bytes]] }, .stack h.frames.length top.length) := by
  unfold allocStack
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.length_reverse, List.reverse_reverse]

/-- Allocating inside a newly pushed top frame keeps the prefix frames intact and returns a fresh
slot in frame `h.tip`. -/
theorem allocStack_on_top (h : HyperStack maxProcs) (top : List (List UInt8))
    (bytes : List UInt8) :
    let h' : HyperStack maxProcs := { h with frames := h.frames ++ [top] }
    allocStack h' bytes =
      ({ h with frames := h.frames ++ [top ++ [bytes]] }, .stack h.frames.length top.length) :=
  allocStack_frames_eq h top bytes

/-- Reading a slot allocated in the pushed top frame returns the stored bytes. -/
theorem readStack?_on_top (h : HyperStack maxProcs) (top : List (List UInt8))
    (slot : ℕ) (hslot : slot < top.length) :
    ({ h with frames := h.frames ++ [top] } : HyperStack maxProcs).readStack?
      h.frames.length slot = some (top[slot]) := by
  unfold readStack?
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp [hslot]

/-- Popping the pushed top frame restores the exact original `HyperStack` regardless of what
buffers were allocated inside that top frame. -/
theorem popFrame_on_top (h : HyperStack maxProcs) (top : List (List UInt8)) :
    ({ h with frames := h.frames ++ [top] } : HyperStack maxProcs).popFrame = h := by
  cases h
  simp [popFrame]

/-- `tip` equals the number of active stack frames. -/
theorem tip_eq_length (h : HyperStack maxProcs) : h.tip = h.frames.length := by rfl

/-- `tip` of a frame-updated hyper-stack. -/
@[simp]
theorem tip_mk (ipc : Fin seL4MsgMaxLength → SeL4Word) (sk : ByteBlock 32)
    (mm : Fin maxProcs → ByteBlock 32) (fs : List (List (List UInt8))) :
    (HyperStack.mk ipc sk mm fs).tip = fs.length := by rfl

/-- `pushFrame` preserves `ipcMsg`. -/
@[simp]
theorem pushFrame_ipcMsg (h : HyperStack maxProcs) : h.pushFrame.ipcMsg = h.ipcMsg := by rfl

/-- `pushFrame` preserves `signKey`. -/
@[simp]
theorem pushFrame_signKey (h : HyperStack maxProcs) : h.pushFrame.signKey = h.signKey := by rfl

/-- `pushFrame` preserves `mmap`. -/
@[simp]
theorem pushFrame_mmap (h : HyperStack maxProcs) : h.pushFrame.mmap = h.mmap := by rfl

/-- `pushFrame` appends one empty frame. -/
@[simp]
theorem pushFrame_frames (h : HyperStack maxProcs) : h.pushFrame.frames = h.frames ++ [[]] := by rfl

/-- `popFrame` preserves `ipcMsg`. -/
@[simp]
theorem popFrame_ipcMsg (h : HyperStack maxProcs) : h.popFrame.ipcMsg = h.ipcMsg := by rfl

/-- `popFrame` preserves `signKey`. -/
@[simp]
theorem popFrame_signKey (h : HyperStack maxProcs) : h.popFrame.signKey = h.signKey := by rfl

/-- `popFrame` preserves `mmap`. -/
@[simp]
theorem popFrame_mmap (h : HyperStack maxProcs) : h.popFrame.mmap = h.mmap := by rfl

/-- `popFrame` drops the last frame. -/
@[simp]
theorem popFrame_frames (h : HyperStack maxProcs) : h.popFrame.frames = h.frames.dropLast := by rfl

/-- Reading a word written by `setIPCWord` at index `i`. -/
@[simp]
theorem setIPCWord_ipcMsg_self (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength)
    (w : SeL4Word) : (h.setIPCWord i w).ipcMsg i = w := by
  simp [setIPCWord]

/-- Reading a word written by `setIPCWord` at any index `j ≠ i`. -/
theorem setIPCWord_ipcMsg_ne (h : HyperStack maxProcs) (i j : Fin seL4MsgMaxLength)
    (w : SeL4Word) (hne : j ≠ i) : (h.setIPCWord i w).ipcMsg j = h.ipcMsg j := by
  simp [setIPCWord, hne]

/-- `setIPCWord` preserves `signKey`. -/
@[simp]
theorem setIPCWord_signKey (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength) (w : SeL4Word) :
    (h.setIPCWord i w).signKey = h.signKey := by rfl

/-- `setIPCWord` preserves `mmap`. -/
@[simp]
theorem setIPCWord_mmap (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength) (w : SeL4Word) :
    (h.setIPCWord i w).mmap = h.mmap := by rfl

/-- `setIPCWord` preserves `frames`. -/
@[simp]
theorem setIPCWord_frames (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength) (w : SeL4Word) :
    (h.setIPCWord i w).frames = h.frames := by rfl

/-- `loadRequestIPC` places `chalWords` into message registers `0..3`. -/
@[simp]
theorem loadRequestIPC_chal (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
    (j : Fin 4) :
    (h.loadRequestIPC chalWords pkWords).ipcMsg ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ =
      chalWords j := by
  simp [loadRequestIPC, j.isLt]

/-- `loadRequestIPC` places `pkWords` into message registers `4..7`. -/
@[simp]
theorem loadRequestIPC_pk (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
    (j : Fin 4) :
    (h.loadRequestIPC chalWords pkWords).ipcMsg ⟨4 + j.val, by change 4 + j.val < 120; omega⟩ =
      pkWords j := by
  have h1 : ¬ (4 + j.val < 4) := by omega
  have h2 : 4 + j.val < 8 := by omega
  simp [loadRequestIPC, h1, h2]

/-- `loadRequestIPC` preserves `signKey`. -/
@[simp]
theorem loadRequestIPC_signKey (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (h.loadRequestIPC chalWords pkWords).signKey = h.signKey := by rfl

/-- `loadRequestIPC` preserves `mmap`. -/
@[simp]
theorem loadRequestIPC_mmap (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (h.loadRequestIPC chalWords pkWords).mmap = h.mmap := by rfl

/-- `loadRequestIPC` preserves `frames`. -/
@[simp]
theorem loadRequestIPC_frames (h : HyperStack maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    (h.loadRequestIPC chalWords pkWords).frames = h.frames := by rfl

/-- Two hyper-stacks with identical `frames` have identical `readStack?`, `tip`, and `live`. -/
theorem readStack?_eq_of_frames_eq {h₁ h₂ : HyperStack maxProcs}
    (hf : h₁.frames = h₂.frames) (d s : ℕ) : h₁.readStack? d s = h₂.readStack? d s := by
  simp [readStack?, hf]

/-- Two hyper-stacks with identical `frames` have identical `tip`. -/
theorem tip_eq_of_frames_eq {h₁ h₂ : HyperStack maxProcs}
    (hf : h₁.frames = h₂.frames) : h₁.tip = h₂.tip :=
  congrArg List.length hf

/-- Two hyper-stacks with identical `frames` have identical buffer liveness. -/
theorem live_iff_of_frames_eq {h₁ h₂ : HyperStack maxProcs}
    (hf : h₁.frames = h₂.frames) (l : MemLoc) : h₁.live l ↔ h₂.live l := by
  cases l <;> simp [live, readStack?, hf]

/-- Construct `Modifies {MemLoc.ipcBuffer}` from `signKey`, `mmap`, and `frames` equality. -/
theorem modifies_ipcBuffer_of_eq {h0 h1 : HyperStack maxProcs}
    (hkey : h1.signKey = h0.signKey) (hmmap : h1.mmap = h0.mmap)
    (hframes : h1.frames = h0.frames) : Modifies {MemLoc.ipcBuffer} h0 h1 :=
  ⟨fun hn => absurd (Set.mem_singleton MemLoc.ipcBuffer) hn,
   fun _ => hkey, fun _ => hmmap,
   fun d s _ _ => readStack?_eq_of_frames_eq hframes d s⟩

/-- `setIPCWord` modifies at most `{MemLoc.ipcBuffer}`. -/
theorem modifies_setIPCWord (h : HyperStack maxProcs) (i : Fin seL4MsgMaxLength) (w : SeL4Word) :
    Modifies {MemLoc.ipcBuffer} h (h.setIPCWord i w) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  intro hnot
  exact absurd (Set.mem_singleton MemLoc.ipcBuffer) hnot

/-- `loadRequestIPC` modifies at most `{MemLoc.ipcBuffer}`. -/
theorem modifies_loadRequestIPC (h : HyperStack maxProcs)
    (chalWords pkWords : Fin 4 → SeL4Word) :
    Modifies {MemLoc.ipcBuffer} h (h.loadRequestIPC chalWords pkWords) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  intro hnot
  exact absurd (Set.mem_singleton MemLoc.ipcBuffer) hnot

/-- Low-equivalence of two `HyperStack` states: all public state (`ipcMsg`, `mmap`, `frames`) is
identical, while the secret signing key `signKey` may vary arbitrarily (`main.tex:479-480,
948-951`). -/
def LowEquiv (h₁ h₂ : HyperStack maxProcs) : Prop :=
  h₁.ipcMsg = h₂.ipcMsg ∧ h₁.mmap = h₂.mmap ∧ h₁.frames = h₂.frames

/-- Constructor for `LowEquiv`: two hyper-stacks with identical public state (`ipcMsg`, `mmap`,
`frames`) are low-equivalent regardless of their secret `signKey`. -/
theorem LowEquiv.mk {h₁ h₂ : HyperStack maxProcs}
    (hipc : h₁.ipcMsg = h₂.ipcMsg) (hmmap : h₁.mmap = h₂.mmap)
    (hframes : h₁.frames = h₂.frames) : LowEquiv h₁ h₂ :=
  ⟨hipc, hmmap, hframes⟩

/-- `LowEquiv` is reflexive. -/
theorem lowEquiv_refl (h : HyperStack maxProcs) : LowEquiv h h :=
  ⟨rfl, rfl, rfl⟩

/-- `LowEquiv` is symmetric. -/
theorem lowEquiv_symm {h₁ h₂ : HyperStack maxProcs} (h : LowEquiv h₁ h₂) : LowEquiv h₂ h₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- `LowEquiv` is transitive. -/
theorem lowEquiv_trans {h₁ h₂ h₃ : HyperStack maxProcs}
    (h12 : LowEquiv h₁ h₂) (h23 : LowEquiv h₂ h₃) : LowEquiv h₁ h₃ :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.trans h23.2.2⟩

/-- `LowEquiv` implies equal `ipcMsg`. -/
theorem LowEquiv.ipcMsg_eq {h₁ h₂ : HyperStack maxProcs} (h : LowEquiv h₁ h₂) :
    h₁.ipcMsg = h₂.ipcMsg := h.1

/-- `LowEquiv` implies equal `mmap`. -/
theorem LowEquiv.mmap_eq {h₁ h₂ : HyperStack maxProcs} (h : LowEquiv h₁ h₂) :
    h₁.mmap = h₂.mmap := h.2.1

/-- `LowEquiv` implies equal `frames`. -/
theorem LowEquiv.frames_eq {h₁ h₂ : HyperStack maxProcs} (h : LowEquiv h₁ h₂) :
    h₁.frames = h₂.frames := h.2.2

/-- `LowEquiv` implies equal stack `tip`. -/
theorem LowEquiv.tip_eq {h₁ h₂ : HyperStack maxProcs} (h : LowEquiv h₁ h₂) :
    h₁.tip = h₂.tip := tip_eq_of_frames_eq h.2.2

end HyperStack

/-- The `Low*` `Stack` effect postcondition from Section 2.3 (`main.tex:450-453`):
`Stack a pre post = ST a (requires pre) (ensures (λ h0 r h1 → post h0 r h1 ∧ tip h0 = tip h1 ∧
∀ x, x ∈ h1 ↔ x ∈ h0))`. -/
def StackEffect {maxProcs : ℕ} {α : Type*}
    (post : HyperStack maxProcs → α → HyperStack maxProcs → Prop)
    (h0 : HyperStack maxProcs) (r : α) (h1 : HyperStack maxProcs) : Prop :=
  post h0 r h1 ∧ h1.tip = h0.tip ∧ ∀ l, h1.live l ↔ h0.live l

/-- Construct a `StackEffect` proof from `post`, `tip` equality, and `live` equivalence. -/
theorem StackEffect.mk {maxProcs : ℕ} {α : Type*}
    {post : HyperStack maxProcs → α → HyperStack maxProcs → Prop}
    {h0 h1 : HyperStack maxProcs} {r : α}
    (hp : post h0 r h1) (htip : h1.tip = h0.tip) (hlive : ∀ l, h1.live l ↔ h0.live l) :
    StackEffect post h0 r h1 :=
  ⟨hp, htip, hlive⟩

/-- Extract the underlying postcondition from `StackEffect`. -/
theorem StackEffect.post {maxProcs : ℕ} {α : Type*}
    {post : HyperStack maxProcs → α → HyperStack maxProcs → Prop}
    {h0 h1 : HyperStack maxProcs} {r : α} (h : StackEffect post h0 r h1) :
    post h0 r h1 := h.1

/-- Extract stack `tip` invariance from `StackEffect`. -/
theorem StackEffect.tip_eq {maxProcs : ℕ} {α : Type*}
    {post : HyperStack maxProcs → α → HyperStack maxProcs → Prop}
    {h0 h1 : HyperStack maxProcs} {r : α} (h : StackEffect post h0 r h1) :
    h1.tip = h0.tip := h.2.1

/-- Extract buffer-liveness equivalence from `StackEffect`. -/
theorem StackEffect.live_iff {maxProcs : ℕ} {α : Type*}
    {post : HyperStack maxProcs → α → HyperStack maxProcs → Prop}
    {h0 h1 : HyperStack maxProcs} {r : α} (h : StackEffect post h0 r h1) (l : MemLoc) :
    h1.live l ↔ h0.live l := h.2.2 l

/-- Low-level observable side-channel events emitted during `SP` execution (memory access locations,
indices, stack frame events, and fixed-length cryptographic step markers — modeling timing and
memory-access observations for secret independence in Sections 2.4 and 5.2, `main.tex:479-480,
948-951`). -/
inductive ObsEvent : Type
  | pushFrame
  | popFrame
  | allocStack (depth slot len : ℕ)
  | readStack (depth slot : ℕ)
  | getMR (idx : ℕ)
  | setMR (idx : ℕ)
  | recvIPC (wordCount : ℕ)
  | replyIPC (wordCount : ℕ)
  | readMmap (pidIdx : ℕ)
  | hashOp (inputLen : ℕ)
  | signOp (digestLen sigLen : ℕ)
  deriving DecidableEq, Repr

/-- Primitive operations of the `SP` hyper-stack machine (`seL4` IPC system calls, `Low*` stack
frame primitives, measurement lookup, and `HACL*` hash/sign primitives). -/
inductive SPOp (maxProcs sigWords : ℕ) : Type
  | pushFrame
  | popFrame
  | allocStack (bytes : List UInt8)
  | readStack (depth slot : ℕ)
  | seL4GetMR (i : ℕ)
  | seL4SetMR (i : ℕ) (w : SeL4Word)
  | seL4Recv (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word)
  | seL4Reply (wordCount : ℕ)
  | readMmap (pid : Fin maxProcs)
  | hashPayload (payload : ByteBlock 96)
  | signDigest (digest : ByteBlock 32)

/-- Result type of each `SPOp` operation. -/
@[expose]
def SPResult (maxProcs sigWords : ℕ) : SPOp maxProcs sigWords → Type
  | .pushFrame => PUnit
  | .popFrame => PUnit
  | .allocStack _ => MemLoc
  | .readStack _ _ => List UInt8
  | .seL4GetMR _ => SeL4Word
  | .seL4SetMR _ _ => PUnit
  | .seL4Recv _ _ _ => Fin maxProcs
  | .seL4Reply wordCount => Fin wordCount → SeL4Word
  | .readMmap _ => ByteBlock 32
  | .hashPayload _ => ByteBlock 32
  | .signDigest _ => ByteBlock (8 * sigWords)

/-- Deterministic state-transition function of the `SP` hyper-stack machine. -/
@[expose]
def spStepFn {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (op : SPOp maxProcs sigWords) :
    HyperStack maxProcs × SPResult maxProcs sigWords op :=
  match op with
  | .pushFrame => (h.pushFrame, PUnit.unit)
  | .popFrame => (h.popFrame, PUnit.unit)
  | .allocStack bytes => h.allocStack bytes
  | .readStack d s => (h, (h.readStack? d s).getD [])
  | .seL4GetMR i =>
    if hi : i < seL4MsgMaxLength then (h, h.ipcMsg ⟨i, hi⟩) else (h, (0 : SeL4Word))
  | .seL4SetMR i w =>
    if hi : i < seL4MsgMaxLength then (h.setIPCWord ⟨i, hi⟩ w, PUnit.unit) else (h, PUnit.unit)
  | .seL4Recv badge chalWords pkWords =>
    (h.loadRequestIPC chalWords pkWords, badge)
  | .seL4Reply _ =>
    (h, fun j => if hj : j.val < seL4MsgMaxLength then h.ipcMsg ⟨j.val, hj⟩ else (0 : SeL4Word))
  | .readMmap pid => (h, h.mmap pid)
  | .hashPayload payload => (h, crypto.hash payload)
  | .signDigest digest => (h, crypto.sign h.signKey digest)

/-- Step semantics for `pushFrame`. -/
@[simp] theorem spStepFn_pushFrame {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) :
    spStepFn crypto h .pushFrame = (h.pushFrame, PUnit.unit) := by rfl

/-- Step semantics for `popFrame`. -/
@[simp] theorem spStepFn_popFrame {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) :
    spStepFn crypto h .popFrame = (h.popFrame, PUnit.unit) := by rfl

/-- Step semantics for `allocStack`. -/
@[simp] theorem spStepFn_allocStack {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (bytes : List UInt8) :
    spStepFn crypto h (.allocStack bytes) = h.allocStack bytes := by rfl

/-- Step semantics for in-bounds `seL4GetMR`. -/
theorem spStepFn_seL4GetMR_of_lt {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) {i : ℕ} (hi : i < seL4MsgMaxLength) :
    spStepFn crypto h (.seL4GetMR i) = (h, h.ipcMsg ⟨i, hi⟩) := by
  simp only [spStepFn, hi, dite_true]
  rfl

/-- Step semantics for in-bounds `seL4SetMR`. -/
theorem spStepFn_seL4SetMR_of_lt {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) {i : ℕ} (hi : i < seL4MsgMaxLength) (w : SeL4Word) :
    spStepFn crypto h (.seL4SetMR i w) = (h.setIPCWord ⟨i, hi⟩ w, PUnit.unit) := by
  simp only [spStepFn, hi, dite_true]
  rfl

/-- `seL4SetMR` never alters the call stack frames. -/
theorem spStepFn_seL4SetMR_frames {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (i : ℕ) (w : SeL4Word) :
    (spStepFn crypto h (.seL4SetMR i w)).1.frames = h.frames := by
  dsimp only [spStepFn]
  split_ifs
  · exact HyperStack.setIPCWord_frames h _ w
  · rfl

/-- Step semantics for `seL4Recv`. -/
@[simp] theorem spStepFn_seL4Recv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (badge : Fin maxProcs) (chalWords pkWords : Fin 4 → SeL4Word) :
    spStepFn crypto h (.seL4Recv badge chalWords pkWords) =
      (h.loadRequestIPC chalWords pkWords, badge) := by rfl

/-- Step semantics for `seL4Reply`. -/
@[simp] theorem spStepFn_seL4Reply {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (wordCount : ℕ) :
    spStepFn crypto h (.seL4Reply wordCount) =
      (h, fun j : Fin wordCount =>
        if hj : j.val < seL4MsgMaxLength then h.ipcMsg ⟨j.val, hj⟩ else (0 : SeL4Word)) := by
  rfl

/-- Step semantics for `readMmap`. -/
@[simp] theorem spStepFn_readMmap {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (pid : Fin maxProcs) :
    spStepFn crypto h (.readMmap pid) = (h, h.mmap pid) := by rfl

/-- Step semantics for `hashPayload`. -/
@[simp] theorem spStepFn_hashPayload {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (payload : ByteBlock 96) :
    spStepFn crypto h (.hashPayload payload) = (h, crypto.hash payload) := by rfl

/-- Step semantics for `signDigest`. -/
@[simp] theorem spStepFn_signDigest {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h : HyperStack maxProcs) (digest : ByteBlock 32) :
    spStepFn crypto h (.signDigest digest) = (h, crypto.sign h.signKey digest) := by rfl

/-- Precondition (memory-safety and bounds admissibility) for each `SPOp` operation (`main.tex:842,
930-935`). -/
@[expose]
def spOpValid {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) :
    SPOp maxProcs sigWords → Prop
  | .pushFrame => True
  | .popFrame => 0 < h.tip
  | .allocStack _ => 0 < h.tip
  | .readStack d s => h.live (.stack d s)
  | .seL4GetMR i => i < seL4MsgMaxLength
  | .seL4SetMR i _ => i < seL4MsgMaxLength
  | .seL4Recv _ _ _ => True
  | .seL4Reply wordCount => wordCount ≤ seL4MsgMaxLength
  | .readMmap _ => True
  | .hashPayload _ => True
  | .signDigest _ => True

/-- Observable low-level leakage event emitted by a single `SPOp` execution (memory locations,
indices, and lengths only; zero dependence on `h.signKey`). -/
def spStepObs {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) :
    SPOp maxProcs sigWords → ObsEvent
  | .pushFrame => .pushFrame
  | .popFrame => .popFrame
  | .allocStack bytes =>
    match h.frames.reverse with
    | [] => .allocStack 0 0 bytes.length
    | top :: rest => .allocStack rest.length top.length bytes.length
  | .readStack d s => .readStack d s
  | .seL4GetMR i => .getMR i
  | .seL4SetMR i _ => .setMR i
  | .seL4Recv _ _ _ => .recvIPC 8
  | .seL4Reply wordCount => .replyIPC wordCount
  | .readMmap pid => .readMmap pid.val
  | .hashPayload _ => .hashOp 96
  | .signDigest _ => .signOp 32 (8 * sigWords)

/-- Every primitive operation's observable leakage event depends only on public state
(`HyperStack.LowEquiv`), never on `signKey` (`main.tex:948-951`). -/
theorem spStepObs_lowEquiv {maxProcs sigWords : ℕ} {h₁ h₂ : HyperStack maxProcs}
    (heq : HyperStack.LowEquiv h₁ h₂) (op : SPOp maxProcs sigWords) :
    spStepObs h₁ op = spStepObs h₂ op := by
  cases op <;> simp only [spStepObs, heq.2.2]

/-- Observable event for `pushFrame`. -/
@[simp] theorem spStepObs_pushFrame {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) :
    spStepObs (sigWords := sigWords) h .pushFrame = .pushFrame := by rfl

/-- Observable event for `popFrame`. -/
@[simp] theorem spStepObs_popFrame {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) :
    spStepObs (sigWords := sigWords) h .popFrame = .popFrame := by rfl

/-- Observable event for `allocStack` on a pushed top frame. -/
@[simp] theorem spStepObs_allocStack_on_top {maxProcs sigWords : ℕ}
    (h : HyperStack maxProcs) (top : List (List UInt8)) (bytes : List UInt8) :
    spStepObs (sigWords := sigWords) { h with frames := h.frames ++ [top] } (.allocStack bytes) =
      .allocStack h.frames.length top.length bytes.length := by
  simp [spStepObs]

/-- Observable event for `seL4GetMR`. -/
@[simp] theorem spStepObs_seL4GetMR {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) (i : ℕ) :
    spStepObs (sigWords := sigWords) h (.seL4GetMR i) = .getMR i := by rfl

/-- Observable event for `seL4SetMR`. -/
@[simp] theorem spStepObs_seL4SetMR {maxProcs sigWords : ℕ} (h : HyperStack maxProcs)
    (i : ℕ) (w : SeL4Word) :
    spStepObs (sigWords := sigWords) h (.seL4SetMR i w) = .setMR i := by rfl

/-- Observable event for `seL4Recv`. -/
@[simp] theorem spStepObs_seL4Recv {maxProcs sigWords : ℕ} (h : HyperStack maxProcs)
    (badge : Fin maxProcs) (c p : Fin 4 → SeL4Word) :
    spStepObs (sigWords := sigWords) h (.seL4Recv badge c p) = .recvIPC 8 := by rfl

/-- Observable event for `seL4Reply`. -/
@[simp] theorem spStepObs_seL4Reply {maxProcs sigWords : ℕ} (h : HyperStack maxProcs) (k : ℕ) :
    spStepObs (sigWords := sigWords) h (.seL4Reply k) = .replyIPC k := by rfl

/-- Observable event for `readMmap`. -/
@[simp] theorem spStepObs_readMmap {maxProcs sigWords : ℕ} (h : HyperStack maxProcs)
    (pid : Fin maxProcs) :
    spStepObs (sigWords := sigWords) h (.readMmap pid) = .readMmap pid.val := by rfl

/-- Observable event for `hashPayload`. -/
@[simp] theorem spStepObs_hashPayload {maxProcs sigWords : ℕ} (h : HyperStack maxProcs)
    (payload : ByteBlock 96) :
    spStepObs (sigWords := sigWords) h (.hashPayload payload) = .hashOp 96 := by rfl

/-- Observable event for `signDigest`. -/
@[simp] theorem spStepObs_signDigest {maxProcs sigWords : ℕ} (h : HyperStack maxProcs)
    (digest : ByteBlock 32) :
    spStepObs (sigWords := sigWords) h (.signDigest digest) = .signOp 32 (8 * sigWords) := by rfl

/-- The PARseL `SP` hyper-stack machine packaged as a `Cslib.DataStructure.StateTransitionSpec`,
enabling compositional `Hoare` proofs and `LTS` lifting (`main.tex:417-454, 780-951`). -/
@[expose]
def spMachineSpec (maxProcs sigWords : ℕ) (crypto : CryptoOps sigWords) :
    StateTransitionSpec.{0, 0, 0} where
  State := HyperStack maxProcs
  Op := SPOp maxProcs sigWords
  Result := SPResult maxProcs sigWords
  step h op h' res := spStepFn crypto h op = (h', res)
  valid := spOpValid

/-- `spMachineSpec` is implemented by the deterministic step function `spStepFn`. -/
instance instHasStepFnSpMachineSpec {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords} :
    (spMachineSpec maxProcs sigWords crypto).HasStepFn (spStepFn crypto) where
  step_iff _ _ _ _ := eq_comm

/-- `spMachineSpec` is total on all admissible operations. -/
instance instTotalSpMachineSpec {maxProcs sigWords : ℕ} {crypto : CryptoOps sigWords} :
    (spMachineSpec maxProcs sigWords crypto).Total where
  step_total s o _ := ⟨(spStepFn crypto s o).1, (spStepFn crypto s o).2, rfl⟩

/-- **Fig. 5 (`fig:sel4_GetMR`, `main.tex:839-843`)**: Hoare-logic specification of `seL4_GetMR`:
given `i < 120`, calling `seL4_GetMR i` is memory-safe (`valid`), satisfies the `Stack` effect
(`tip` and buffer-liveness invariant), modifies `loc_none` (`∅`), and returns `ipcMsg ⟨i, hi⟩`. -/
theorem hoare_seL4_GetMR {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (i : ℕ) (hi : i < seL4MsgMaxLength) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) (.seL4GetMR i))
      (fun a h1 => StackEffect
        (fun hInit res hFinal =>
          HyperStack.Modifies ∅ hInit hFinal ∧ res = hFinal.ipcMsg ⟨i, hi⟩) h0 a h1) := by
  refine StateTransitionSpec.Hoare.call _ _ _ fun h hh => ?_
  subst hh
  refine ⟨hi, fun h1 a hstep => ?_⟩
  simp only [spMachineSpec, spStepFn, hi, dite_true] at hstep
  rcases hstep with ⟨rfl, rfl⟩
  exact ⟨⟨HyperStack.modifies_refl ∅ h, rfl⟩, rfl, fun _ => Iff.rfl⟩

/-- Hoare-logic specification of `seL4_SetMR` (`main.tex:794`): given `i < 120`, calling
`seL4_SetMR i w` satisfies the `Stack` effect, modifies at most `{MemLoc.ipcBuffer}`, updates
`ipcMsg[i] := w` without altering other registers, and preserves `signKey` and `mmap`. -/
theorem hoare_seL4_SetMR {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (i : ℕ) (hi : i < seL4MsgMaxLength) (w : SeL4Word) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto) (.seL4SetMR i w))
      (fun u h1 => StackEffect
        (fun hInit _ hFinal =>
          HyperStack.Modifies {MemLoc.ipcBuffer} hInit hFinal ∧
          hFinal.ipcMsg ⟨i, hi⟩ = w ∧
          (∀ j : Fin seL4MsgMaxLength, j ≠ ⟨i, hi⟩ → hFinal.ipcMsg j = hInit.ipcMsg j))
        h0 u h1) := by
  refine StateTransitionSpec.Hoare.call _ _ _ fun h hh => ?_
  subst hh
  refine ⟨hi, fun h1 u hstep => ?_⟩
  simp only [spMachineSpec, spStepFn, hi, dite_true] at hstep
  rcases hstep with ⟨rfl, rfl⟩
  refine ⟨⟨HyperStack.modifies_setIPCWord h ⟨i, hi⟩ w, ?_, ?_⟩, rfl, fun l => ?_⟩
  · simp [HyperStack.setIPCWord]
  · intro j hj
    simp [HyperStack.setIPCWord, hj]
  · cases l <;> rfl

/-- Hoare-logic specification of `seL4_Recv` (`main.tex:757, 794`): receiving an IPC attestation
request `(badge, chalWords, pkWords)` satisfies the `Stack` effect, modifies at most
`{MemLoc.ipcBuffer}`, returns `badge`, loads `chalWords` into `msg[0..3]` and `pkWords` into
`msg[4..7]`, and leaves `signKey` and `mmap` invariant. -/
theorem hoare_seL4_Recv {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (badge : Fin maxProcs)
    (chalWords pkWords : Fin 4 → SeL4Word) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
        (.seL4Recv badge chalWords pkWords))
      (fun b h1 => StackEffect
        (fun hInit res hFinal =>
          HyperStack.Modifies {MemLoc.ipcBuffer} hInit hFinal ∧
          res = badge ∧
          (∀ j : Fin 4, hFinal.ipcMsg ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ = chalWords j) ∧
          (∀ j : Fin 4, hFinal.ipcMsg ⟨4 + j.val, by change 4 + j.val < 120; omega⟩ = pkWords j))
        h0 b h1) := by
  refine StateTransitionSpec.Hoare.call _ _ _ fun h hh => ?_
  subst hh
  refine ⟨trivial, fun h1 b hstep => ?_⟩
  simp only [spMachineSpec, spStepFn] at hstep
  rcases hstep with ⟨rfl, rfl⟩
  refine ⟨⟨HyperStack.modifies_loadRequestIPC h chalWords pkWords, rfl, ?_, ?_⟩, rfl, fun l => ?_⟩
  · intro j
    simp [HyperStack.loadRequestIPC, j.isLt]
  · intro j
    have h1 : ¬ (4 + j.val < 4) := by omega
    have h2 : 4 + j.val < 8 := by omega
    simp [HyperStack.loadRequestIPC, h1, h2]
  · cases l <;> rfl

/-- Hoare-logic specification of `seL4_Reply` (`main.tex:759, 794`): replying with `wordCount` words
(`wordCount ≤ 120`) satisfies the `Stack` effect, modifies `∅`, and returns `msg[0..wordCount-1]`.
-/
theorem hoare_seL4_Reply {maxProcs sigWords : ℕ} (crypto : CryptoOps sigWords)
    (h0 : HyperStack maxProcs) (wordCount : ℕ) (hw : wordCount ≤ seL4MsgMaxLength) :
    (spMachineSpec maxProcs sigWords crypto).Hoare
      (fun h => h = h0)
      (StateTransitionSpec.call (D := spMachineSpec maxProcs sigWords crypto)
        (.seL4Reply wordCount))
      (fun out h1 => StackEffect
        (fun hInit res hFinal =>
          HyperStack.Modifies ∅ hInit hFinal ∧
          ∀ j : Fin wordCount, res j = hFinal.ipcMsg ⟨j.val, by omega⟩)
        h0 out h1) := by
  refine StateTransitionSpec.Hoare.call _ _ _ fun h hh => ?_
  subst hh
  refine ⟨hw, fun h1 out hstep => ?_⟩
  simp only [spMachineSpec, spStepFn] at hstep
  rcases hstep with ⟨rfl, rfl⟩
  refine ⟨⟨HyperStack.modifies_refl ∅ h, ?_⟩, rfl, fun _ => Iff.rfl⟩
  intro j
  simp [show j.val < seL4MsgMaxLength by omega]

end Papers.arxiv_2308_11921
