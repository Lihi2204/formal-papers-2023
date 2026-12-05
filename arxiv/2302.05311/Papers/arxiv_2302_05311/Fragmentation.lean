module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Aguilar-Melchor, Thomas Bailleux,
   Jason Goertzen, Adrien Guinet, David Joseph, Douglas Stebila, "TurboTLS: TLS connection
   establishment with 1 less round trip", arXiv:2302.05311, https://arxiv.org/abs/2302.05311.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TurboTLS Fragmentation, Out-of-Order Reassembly, and Request-Based Anti-Amplification

Formalizes the UDP fragmentation, 12-byte connection-identifier linking, out-of-order buffer
reassembly, request-based fragmentation (at most one UDP response packet per UDP request packet),
and DDoS amplification bounds from Section 3 (`sec:design`, `main.tex:687-695`), Figure 1b
(`fig:turbotls`, `main.tex:522-532`), Table 1 (`tab:comparison`, `main.tex:579`), and
Section 5.2 (`sec:discussion:DoS`, `main.tex:847-850`) of `arXiv:2302.05311`.

## Main definitions

* `Papers.arxiv_2302_05311.ConnectionId`: 12-byte connection identifier (`FixedBytes 12`).
* `Papers.arxiv_2302_05311.UdpFragment`: UDP fragment carrying connection ID, total message
  length, byte offset, and payload slice.
* `Papers.arxiv_2302_05311.fragmentMessage`: splits a byte-stream TLS flight into bounded-MTU
  contiguous `UdpFragment`s.
* `Papers.arxiv_2302_05311.requestBasedFlight`: appends nearly-empty UDP padding requests so
  the client sends at least as many UDP requests as predicted server response fragments.
* `Papers.arxiv_2302_05311.ReassemblyBuffer`: indexed byte buffer supporting out-of-order
  fragment insertion, connection-ID filtering, completeness check, and byte-stream reassembly.

## Main results

* `Papers.arxiv_2302_05311.length_fragmentMessage`: exact fragment count
  `(msg.length + mtu - 1) / mtu` for `0 < mtu`.
* `Papers.arxiv_2302_05311.reassemble_of_consistent_and_complete`: byte-exact reassembly from
  any reordered, duplicated, padding-extended, or foreign-packet-interleaved fragment stream.
* `Papers.arxiv_2302_05311.reassemble_of_perm_fragmentMessage`: out-of-order reassembly
  correctness for every permutation of `fragmentMessage cid mtu msg`.
* `Papers.arxiv_2302_05311.exists_response_injection_of_requestBasedFlight`: injective pairing
  ensuring at most one UDP response packet per UDP request packet.
* `Papers.arxiv_2302_05311.not_isComplete_of_uncovered_byte`: incomplete `ClientHello` fragments
  never trigger buffer completion.
* `Papers.arxiv_2302_05311.packetAmplification_le_one`,
  `Papers.arxiv_2302_05311.byteAmplification_le`: packet and byte amplification bounds.
-/

public section

namespace Papers.arxiv_2302_05311

open Cslib.Crypto

/-- A 12-byte client-selected connection identifier linking UDP handshake fragments and the
subsequent TCP connection (`main.tex:690`). -/
abbrev ConnectionId := FixedBytes 12

/-- A TurboTLS UDP handshake fragment containing the 12-byte connection identifier, the total
length of the original message, the byte offset of this fragment, and its payload bytes
(`main.tex:690`). -/
@[ext]
structure UdpFragment where
  /-- 12-byte connection identifier (`id`). -/
  connId : ConnectionId
  /-- Total length in bytes of the original unfragmented TLS flight. -/
  totalLength : ℕ
  /-- Starting byte offset of `payload` within the original TLS flight. -/
  offset : ℕ
  /-- Byte slice carried by this UDP fragment. -/
  payload : List Byte

instance instDecidableEqUdpFragment : DecidableEq UdpFragment := fun a b =>
  decidable_of_iff
    ((∀ i : Fin 12, a.connId i = b.connId i) ∧ a.totalLength = b.totalLength ∧
      a.offset = b.offset ∧ a.payload = b.payload)
    (by
      cases a; cases b
      simp [funext_iff])

/-- Helper splitting a remaining byte suffix `rem` at byte position `offset` into contiguous
fragments of payload length at most `mtu`. -/
def fragmentSlices (cid : ConnectionId) (totalLen mtu offset : ℕ)
    (rem : List Byte) : List UdpFragment :=
  if mtu = 0 then
    []
  else
    match rem with
    | [] => []
    | b :: bs =>
      let chunk := (b :: bs).take mtu
      { connId := cid
        totalLength := totalLen
        offset := offset
        payload := chunk } ::
      fragmentSlices cid totalLen mtu (offset + chunk.length) ((b :: bs).drop mtu)
termination_by rem.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Fragment a TLS handshake flight `msg` into contiguous `UdpFragment`s of payload length at
most `mtu`, tagged with connection identifier `cid` and total length `msg.length`
(`main.tex:688-694`). -/
def fragmentMessage (cid : ConnectionId) (mtu : ℕ) (msg : List Byte) : List UdpFragment :=
  fragmentSlices cid msg.length mtu 0 msg

/-- Empty padding UDP requests sent in parallel with the client's first flight to implement
request-based fragmentation (`main.tex:524-525, 694`). -/
def emptyPaddingFragments (cid : ConnectionId) (totalLen count : ℕ) : List UdpFragment :=
  List.replicate count
    { connId := cid
      totalLength := totalLen
      offset := 0
      payload := [] }

/-- Full first C→S UDP flight under request-based fragmentation: the client's fragmented
`ClientHello` followed by enough empty UDP requests to reach `predictedRespFrags` total UDP
requests (`main.tex:694`). -/
def requestBasedFlight (cid : ConnectionId) (mtu : ℕ) (clientMsg : List Byte)
    (predictedRespFrags : ℕ) : List UdpFragment :=
  let dataFrags := fragmentMessage cid mtu clientMsg
  dataFrags ++ emptyPaddingFragments cid clientMsg.length (predictedRespFrags - dataFrags.length)

/-- Predicate stating that fragment `f` covers byte index `pos` for connection `cid` and message
length `totalLen`. -/
@[expose] def UdpFragment.Covers (f : UdpFragment) (cid : ConnectionId) (totalLen pos : ℕ) : Prop :=
  f.connId = cid ∧ f.totalLength = totalLen ∧ f.offset ≤ pos ∧ pos - f.offset < f.payload.length

instance instDecidableUdpFragmentCovers (f : UdpFragment) (cid : ConnectionId)
    (totalLen pos : ℕ) : Decidable (f.Covers cid totalLen pos) :=
  decidable_of_iff
    ((∀ i : Fin 12, f.connId i = cid i) ∧ f.totalLength = totalLen ∧
      f.offset ≤ pos ∧ pos - f.offset < f.payload.length)
    (by simp [UdpFragment.Covers, funext_iff])

/-- Consistency predicate: whenever `f` targets `(cid, msg.length)`, every byte in `f.payload`
lies in bounds and agrees with `msg` at `f.offset + k`. Foreign fragments (`f.connId ≠ cid`),
length-mismatched fragments, and empty padding fragments are vacuously consistent. -/
def UdpFragment.ConsistentWith (f : UdpFragment) (cid : ConnectionId) (msg : List Byte) : Prop :=
  f.connId = cid → f.totalLength = msg.length →
    ∀ (k : ℕ) (hk : k < f.payload.length),
      ∃ h : f.offset + k < msg.length, f.payload[k] = msg[f.offset + k]

/-- Byte-indexed reassembly buffer for a single TurboTLS handshake identified by `cid` and
expected message length `totalLength` (`main.tex:690`). -/
@[ext]
structure ReassemblyBuffer (cid : ConnectionId) (totalLength : ℕ) where
  /-- Current optional byte stored at each message offset. -/
  slots : Fin totalLength → Option Byte

/-- Empty reassembly buffer with no bytes received yet. -/
def ReassemblyBuffer.empty (cid : ConnectionId) (totalLength : ℕ) :
    ReassemblyBuffer cid totalLength :=
  @ReassemblyBuffer.mk cid totalLength (fun _ : Fin totalLength => none)

/-- Copy a received UDP fragment into its offset position in `buf` if its connection ID and total
length match; otherwise leave `buf` unchanged (`main.tex:690`). -/
def ReassemblyBuffer.insertFragment {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) (f : UdpFragment) :
    ReassemblyBuffer cid totalLength where
  slots := fun i =>
    if h : f.Covers cid totalLength i.val then
      some (f.payload[i.val - f.offset]'(h.2.2.2))
    else
      buf.slots i

/-- Sequentially insert a list of received UDP fragments into `buf`. -/
def ReassemblyBuffer.insertAll {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) (frags : List UdpFragment) :
    ReassemblyBuffer cid totalLength :=
  frags.foldl ReassemblyBuffer.insertFragment buf

/-- A reassembly buffer is complete once every byte offset in `[0, totalLength)` has been
populated (`main.tex:690, 850`). -/
def ReassemblyBuffer.IsComplete {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) : Prop :=
  ∀ i : Fin totalLength, (buf.slots i).isSome

/-- Extract the reassembled byte-stream message from a complete reassembly buffer. -/
def ReassemblyBuffer.reassemble {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) (h : buf.IsComplete) : List Byte :=
  List.ofFn fun i : Fin totalLength => (buf.slots i).get (h i)

/-- Every slot already populated in `buf` agrees with `msg`. -/
private def ReassemblyBuffer.MatchesMsg {cid : ConnectionId} {msg : List Byte}
    (buf : ReassemblyBuffer cid msg.length) : Prop :=
  ∀ (i : Fin msg.length) (b : Byte), buf.slots i = some b → b = msg[i.val]

/-! ### Basic fragmentation properties -/

/-- When `mtu = 0`, `fragmentMessage` emits no fragments (guarding totalization on `0 < mtu`). -/
theorem fragmentMessage_zero_mtu (cid : ConnectionId) (msg : List Byte) :
    fragmentMessage cid 0 msg = [] := by
  unfold fragmentMessage fragmentSlices
  simp

private lemma fragmentSlices_nil (cid : ConnectionId) (totalLen mtu offset : ℕ) :
    fragmentSlices cid totalLen mtu offset [] = [] := by
  unfold fragmentSlices
  split_ifs <;> rfl

private lemma fragmentSlices_cons (cid : ConnectionId) (totalLen mtu offset : ℕ)
    (hmtu : 0 < mtu) (b : Byte) (bs : List Byte) :
    fragmentSlices cid totalLen mtu offset (b :: bs) =
      { connId := cid
        totalLength := totalLen
        offset := offset
        payload := (b :: bs).take mtu } ::
      fragmentSlices cid totalLen mtu (offset + ((b :: bs).take mtu).length)
        ((b :: bs).drop mtu) := by
  conv_lhs => unfold fragmentSlices
  have hne : mtu ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

private lemma length_fragmentSlices (cid : ConnectionId) (totalLen mtu : ℕ)
    (hmtu : 0 < mtu) (rem : List Byte) (offset : ℕ) :
    (fragmentSlices cid totalLen mtu offset rem).length = (rem.length + mtu - 1) / mtu := by
  suffices h : ∀ n (r : List Byte) (off : ℕ), r.length = n →
      (fragmentSlices cid totalLen mtu off r).length = (r.length + mtu - 1) / mtu from
    h rem.length rem offset rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r off hr
    cases r with
    | nil =>
      rw [fragmentSlices_nil]
      simp only [List.length_nil, zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    | cons b bs =>
      rw [fragmentSlices_cons cid totalLen mtu off hmtu b bs, List.length_cons]
      have hdrop_lt : ((b :: bs).drop mtu).length < n := by
        simp only [List.length_drop, List.length_cons] at hr ⊢
        omega
      have hih := ih _ hdrop_lt ((b :: bs).drop mtu)
        (off + ((b :: bs).take mtu).length) rfl
      rw [hih]
      simp only [List.length_drop, List.length_cons]
      by_cases hle : bs.length + 1 ≤ mtu
      · have hsub : bs.length + 1 - mtu = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub, zero_add]
        have h0 : (mtu - 1) / mtu = 0 := Nat.div_eq_of_lt (by omega)
        have h1 : (bs.length + 1 + mtu - 1) / mtu = 1 := by
          have hge : mtu ≤ bs.length + 1 + mtu - 1 := by omega
          have hlt : bs.length + 1 + mtu - 1 < 2 * mtu := by omega
          have hdiv := Nat.div_eq_of_lt (a := bs.length + 1 + mtu - 1 - mtu) (b := mtu) (by omega)
          have heq : bs.length + 1 + mtu - 1 = (bs.length + 1 + mtu - 1 - mtu) + mtu := by omega
          rw [heq, Nat.add_div_right _ hmtu, hdiv]
        omega
      · have heq1 : bs.length + 1 - mtu + mtu - 1 = bs.length := by omega
        have heq2 : bs.length + 1 + mtu - 1 = bs.length + mtu := by omega
        rw [heq1, heq2, Nat.add_div_right _ hmtu]

/-- Exact number of UDP fragments generated by `fragmentMessage` for any positive MTU
(`main.tex:688-694`). -/
theorem length_fragmentMessage (cid : ConnectionId) (mtu : ℕ) (hmtu : 0 < mtu) (msg : List Byte) :
    (fragmentMessage cid mtu msg).length = (msg.length + mtu - 1) / mtu :=
  length_fragmentSlices cid msg.length mtu hmtu msg 0

/-- Every fragment generated by `fragmentMessage` carries connection ID `cid`, total length
`msg.length`, and a nonempty payload of length at most `mtu`. -/
theorem mem_fragmentMessage_bounds {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu)
    {msg : List Byte} {f : UdpFragment} (hf : f ∈ fragmentMessage cid mtu msg) :
    f.connId = cid ∧ f.totalLength = msg.length ∧
      0 < f.payload.length ∧ f.payload.length ≤ mtu ∧
      f.offset + f.payload.length ≤ msg.length := by
  suffices h : ∀ n (r : List Byte) (off : ℕ), r.length = n →
      ∀ g ∈ fragmentSlices cid msg.length mtu off r,
        g.connId = cid ∧ g.totalLength = msg.length ∧
          0 < g.payload.length ∧ g.payload.length ≤ mtu ∧
          off ≤ g.offset ∧ g.offset + g.payload.length ≤ off + r.length by
    have h0 := h msg.length msg 0 rfl f hf
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, by simpa only [zero_add] using h0.2.2.2.2.2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r off hr g hg
    cases r with
    | nil =>
      rw [fragmentSlices_nil] at hg
      cases hg
    | cons b bs =>
      rw [fragmentSlices_cons cid msg.length mtu off hmtu b bs, List.mem_cons] at hg
      rcases hg with rfl | htail
      · refine ⟨rfl, rfl, ?_, ?_, le_refl _, ?_⟩
        · simp only [List.length_take, List.length_cons]
          omega
        · exact List.length_take_le _ _
        · simp only [List.length_take, List.length_cons]
          omega
      · have hdrop_lt : ((b :: bs).drop mtu).length < n := by
          simp only [List.length_drop, List.length_cons] at hr ⊢
          omega
        have hrec := ih _ hdrop_lt ((b :: bs).drop mtu)
          (off + ((b :: bs).take mtu).length) rfl g htail
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
        · omega
        · have hlen : ((b :: bs).take mtu).length + ((b :: bs).drop mtu).length =
              (b :: bs).length := by
            simp only [List.length_take, List.length_drop, List.length_cons]
            omega
          omega

private lemma mem_fragmentSlices_consistent {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu)
    {msg : List Byte} :
    ∀ n (r : List Byte) (off : ℕ), r.length = n →
      (∀ (j : ℕ) (hj : j < r.length), ∃ hm : off + j < msg.length, r[j] = msg[off + j]) →
      ∀ f ∈ fragmentSlices cid msg.length mtu off r, f.ConsistentWith cid msg := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r off hr hmatch f hf
    cases r with
    | nil =>
      rw [fragmentSlices_nil] at hf
      cases hf
    | cons b bs =>
      rw [fragmentSlices_cons cid msg.length mtu off hmtu b bs, List.mem_cons] at hf
      rcases hf with rfl | htail
      · intro _ _ k hk
        have hlt_r : k < (b :: bs).length := by
          simp only [List.length_take, List.length_cons] at hk ⊢
          omega
        obtain ⟨hm, heq⟩ := hmatch k hlt_r
        refine ⟨hm, ?_⟩
        simpa [List.getElem_take] using heq
      · have hdrop_lt : ((b :: bs).drop mtu).length < n := by
          simp only [List.length_drop, List.length_cons] at hr ⊢
          omega
        apply ih _ hdrop_lt ((b :: bs).drop mtu) (off + ((b :: bs).take mtu).length) rfl
        · intro j hj
          have htake_eq : ((b :: bs).take mtu).length = mtu := by
            simp only [List.length_take, List.length_drop, List.length_cons] at hj ⊢
            omega
          have hlt_r : mtu + j < (b :: bs).length := by
            simp only [List.length_drop, List.length_cons] at hj ⊢
            omega
          obtain ⟨hm, heq⟩ := hmatch (mtu + j) hlt_r
          refine ⟨by omega, ?_⟩
          have hidx : off + ((b :: bs).take mtu).length + j = off + (mtu + j) := by omega
          simp only [List.getElem_drop, hidx]
          exact heq
        · exact htail

/-- Every fragment produced by `fragmentMessage` is byte-consistent with the original message. -/
theorem mem_fragmentMessage_consistentWith {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu)
    {msg : List Byte} {f : UdpFragment} (hf : f ∈ fragmentMessage cid mtu msg) :
    f.ConsistentWith cid msg := by
  apply mem_fragmentSlices_consistent hmtu msg.length msg 0 rfl _ f hf
  intro j hj
  exact ⟨by omega, by simp⟩

/-- Every empty padding fragment is consistent with `msg`. -/
theorem mem_emptyPaddingFragments_consistentWith {cid : ConnectionId} {msg : List Byte}
    {count : ℕ} {f : UdpFragment} (hf : f ∈ emptyPaddingFragments cid msg.length count) :
    f.ConsistentWith cid msg := by
  rw [emptyPaddingFragments, List.mem_replicate] at hf
  rcases hf with ⟨_, rfl⟩
  intro _ _ k hk
  simp at hk

/-- Any foreign fragment carrying a different connection ID is vacuously consistent with `msg`
and ignored by `cid`'s reassembly buffer (`main.tex:690`). -/
theorem consistentWith_of_ne_connId {cid : ConnectionId} {msg : List Byte} {f : UdpFragment}
    (hne : f.connId ≠ cid) : f.ConsistentWith cid msg :=
  fun hcid => absurd hcid hne

private lemma exists_mem_fragmentSlices_covers {cid : ConnectionId} {totalLen mtu : ℕ}
    (hmtu : 0 < mtu) :
    ∀ n (r : List Byte) (off pos : ℕ), r.length = n → off ≤ pos → pos < off + r.length →
      ∃ f ∈ fragmentSlices cid totalLen mtu off r, f.Covers cid totalLen pos := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r off pos hr hoff hpos
    cases r with
    | nil =>
      simp at hpos
      omega
    | cons b bs =>
      rw [fragmentSlices_cons cid totalLen mtu off hmtu b bs]
      by_cases hhead : pos < off + ((b :: bs).take mtu).length
      · refine ⟨_, List.mem_cons_self, rfl, rfl, hoff, ?_⟩
        dsimp only
        omega
      · have hdrop_lt : ((b :: bs).drop mtu).length < n := by
          simp only [List.length_drop, List.length_cons] at hr ⊢
          omega
        have hlen : ((b :: bs).take mtu).length + ((b :: bs).drop mtu).length =
            (b :: bs).length := by
          simp only [List.length_take, List.length_drop, List.length_cons]
          omega
        obtain ⟨f, hf, hcov⟩ := ih _ hdrop_lt ((b :: bs).drop mtu)
          (off + ((b :: bs).take mtu).length) pos rfl (by omega) (by omega)
        exact ⟨f, List.mem_cons_of_mem _ hf, hcov⟩

/-- Every byte index in `[0, msg.length)` is covered by at least one fragment of
`fragmentMessage cid mtu msg` whenever `0 < mtu`. -/
theorem exists_mem_fragmentMessage_covers {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu)
    (msg : List Byte) {pos : ℕ} (hpos : pos < msg.length) :
    ∃ f ∈ fragmentMessage cid mtu msg, f.Covers cid msg.length pos :=
  exists_mem_fragmentSlices_covers hmtu msg.length msg 0 pos rfl (Nat.zero_le _) (by simpa)

/-! ### Reassembly buffer semantics and out-of-order correctness -/

/-- A foreign fragment with a different 12-byte connection ID leaves the reassembly buffer
completely unchanged (`main.tex:690`). -/
theorem ReassemblyBuffer.insertFragment_of_ne_connId {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) {f : UdpFragment} (hne : f.connId ≠ cid) :
    buf.insertFragment f = buf := by
  ext i
  simp [ReassemblyBuffer.insertFragment, UdpFragment.Covers, hne]

/-- An empty padding UDP fragment leaves the reassembly buffer completely unchanged
(`main.tex:524-525, 694`). -/
theorem ReassemblyBuffer.insertFragment_of_empty_payload {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) {f : UdpFragment} (hemp : f.payload = []) :
    buf.insertFragment f = buf := by
  ext i
  simp [ReassemblyBuffer.insertFragment, UdpFragment.Covers, hemp]

/-- The empty reassembly buffer trivially matches `msg`. -/
private theorem ReassemblyBuffer.empty_matchesMsg (cid : ConnectionId) (msg : List Byte) :
    (ReassemblyBuffer.empty cid msg.length).MatchesMsg (msg := msg) := by
  intro i b h
  simp [ReassemblyBuffer.empty] at h

/-- Inserting a fragment consistent with `msg` preserves `MatchesMsg`. -/
private theorem ReassemblyBuffer.insertFragment_matchesMsg {cid : ConnectionId} {msg : List Byte}
    {buf : ReassemblyBuffer cid msg.length} (hbuf : buf.MatchesMsg (msg := msg))
    {f : UdpFragment} (hf : f.ConsistentWith cid msg) :
    (buf.insertFragment f).MatchesMsg (msg := msg) := by
  intro i b hslot
  simp only [ReassemblyBuffer.insertFragment] at hslot
  split_ifs at hslot with hcond
  · injection hslot with hb
    obtain ⟨_, hbyte⟩ := hf hcond.1 hcond.2.1 (i.val - f.offset) hcond.2.2.2
    have hoff : f.offset ≤ i.val := hcond.2.2.1
    have hidx : f.offset + (i.val - f.offset) = i.val := by omega
    rw [← hb, hbyte]
    simp [hidx]
  · exact hbuf i b hslot

/-- Inserting any list of consistent fragments preserves `MatchesMsg`. -/
private theorem ReassemblyBuffer.insertAll_matchesMsg {cid : ConnectionId} {msg : List Byte}
    {buf : ReassemblyBuffer cid msg.length} (hbuf : buf.MatchesMsg (msg := msg))
    {frags : List UdpFragment} (hfrags : ∀ f ∈ frags, f.ConsistentWith cid msg) :
    (buf.insertAll frags).MatchesMsg (msg := msg) := by
  induction frags generalizing buf with
  | nil => exact hbuf
  | cons f rest ih =>
    apply ih
    · exact buf.insertFragment_matchesMsg hbuf (hfrags f List.mem_cons_self)
    · intro g hg
      exact hfrags g (List.mem_cons_of_mem _ hg)

/-- Exact coverage characterization of populated byte slots after inserting any list of
fragments (in arbitrary arrival order). -/
theorem ReassemblyBuffer.insertAll_slot_isSome_iff {cid : ConnectionId} {totalLength : ℕ}
    (buf : ReassemblyBuffer cid totalLength) (frags : List UdpFragment) (i : Fin totalLength) :
    ((buf.insertAll frags).slots i).isSome ↔
      (buf.slots i).isSome ∨ ∃ f ∈ frags, f.Covers cid totalLength i.val := by
  induction frags generalizing buf with
  | nil =>
    simp [ReassemblyBuffer.insertAll]
  | cons f rest ih =>
    change ((ReassemblyBuffer.insertAll (buf.insertFragment f) rest).slots i).isSome ↔ _
    rw [ih (buf.insertFragment f)]
    have hstep : ((buf.insertFragment f).slots i).isSome ↔
        (buf.slots i).isSome ∨ f.Covers cid totalLength i.val := by
      simp only [ReassemblyBuffer.insertFragment, UdpFragment.Covers]
      split_ifs with hcond
      · simp [hcond]
      · simp [hcond]
    rw [hstep]
    constructor
    · rintro ((hb | hf) | ⟨g, hg, hcov⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨f, List.mem_cons_self, hf⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hcov⟩
    · rintro (hb | ⟨g, hg, hcov⟩)
      · exact Or.inl (Or.inl hb)
      · rw [List.mem_cons] at hg
        rcases hg with rfl | hrest
        · exact Or.inl (Or.inr hcov)
        · exact Or.inr ⟨g, hrest, hcov⟩

/-- General out-of-order reassembly theorem: any list of received fragments that are consistent
with `msg` (including arbitrary reorderings, duplicates, empty padding requests, and interleaved
foreign-`ConnectionId` packets) and cover every byte position of `msg` completes the buffer and
reassembles `msg` byte-for-byte (`main.tex:690`). -/
theorem reassemble_of_consistent_and_complete {cid : ConnectionId} {msg : List Byte}
    {frags : List UdpFragment}
    (hcons : ∀ f ∈ frags, f.ConsistentWith cid msg)
    (hcov : ∀ pos < msg.length, ∃ f ∈ frags, f.Covers cid msg.length pos) :
    ∃ hcomp : ((ReassemblyBuffer.empty cid msg.length).insertAll frags).IsComplete,
      ((ReassemblyBuffer.empty cid msg.length).insertAll frags).reassemble hcomp = msg := by
  set buf := (ReassemblyBuffer.empty cid msg.length).insertAll frags
  have hcomp : buf.IsComplete := by
    intro i
    rw [ReassemblyBuffer.insertAll_slot_isSome_iff]
    exact Or.inr (hcov i.val i.isLt)
  refine ⟨hcomp, ?_⟩
  have hmatch : buf.MatchesMsg (msg := msg) :=
    ReassemblyBuffer.insertAll_matchesMsg (ReassemblyBuffer.empty_matchesMsg cid msg) hcons
  apply List.ext_getElem
  · simp [ReassemblyBuffer.reassemble]
  · intro i hi1 hi2
    simp only [ReassemblyBuffer.reassemble, List.getElem_ofFn]
    have hsome : buf.slots ⟨i, hi2⟩ = some ((buf.slots ⟨i, hi2⟩).get (hcomp ⟨i, hi2⟩)) :=
      (Option.some_get (hcomp ⟨i, hi2⟩)).symm
    exact hmatch ⟨i, hi2⟩ _ hsome

/-- Out-of-order reassembly correctness for every permutation of `fragmentMessage cid mtu msg`
(`main.tex:690`). -/
theorem reassemble_of_perm_fragmentMessage {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu)
    {msg : List Byte} {received : List UdpFragment}
    (hperm : received.Perm (fragmentMessage cid mtu msg)) :
    ∃ hcomp : ((ReassemblyBuffer.empty cid msg.length).insertAll received).IsComplete,
      ((ReassemblyBuffer.empty cid msg.length).insertAll received).reassemble hcomp = msg := by
  apply reassemble_of_consistent_and_complete
  · intro f hf
    exact mem_fragmentMessage_consistentWith hmtu (hperm.subset hf)
  · intro pos hpos
    obtain ⟨f, hf, hcov⟩ := exists_mem_fragmentMessage_covers hmtu msg hpos
    exact ⟨f, hperm.symm.subset hf, hcov⟩

/-- Out-of-order reassembly correctness for the full request-based flight (including empty
padding requests and arbitrary foreign-connection packets interleaved in any order)
(`main.tex:690, 694`). -/
theorem reassemble_of_perm_requestBasedFlight_with_foreign {cid : ConnectionId} {mtu : ℕ}
    (hmtu : 0 < mtu) {msg : List Byte} {predictedRespFrags : ℕ}
    {foreign received : List UdpFragment}
    (hforeign : ∀ f ∈ foreign, f.connId ≠ cid)
    (hperm : received.Perm (requestBasedFlight cid mtu msg predictedRespFrags ++ foreign)) :
    ∃ hcomp : ((ReassemblyBuffer.empty cid msg.length).insertAll received).IsComplete,
      ((ReassemblyBuffer.empty cid msg.length).insertAll received).reassemble hcomp = msg := by
  apply reassemble_of_consistent_and_complete
  · intro f hf
    have hmem := hperm.subset hf
    rw [List.mem_append, requestBasedFlight, List.mem_append] at hmem
    rcases hmem with (hdata | hpad) | hfor
    · exact mem_fragmentMessage_consistentWith hmtu hdata
    · exact mem_emptyPaddingFragments_consistentWith hpad
    · exact consistentWith_of_ne_connId (hforeign f hfor)
  · intro pos hpos
    obtain ⟨f, hf, hcov⟩ := exists_mem_fragmentMessage_covers hmtu msg hpos
    have hmem : f ∈ requestBasedFlight cid mtu msg predictedRespFrags ++ foreign := by
      rw [List.mem_append, requestBasedFlight, List.mem_append]
      exact Or.inl (Or.inl hf)
    exact ⟨f, hperm.symm.subset hmem, hcov⟩

/-- Anti-amplification completeness gate (`main.tex:850`): if even a single byte position of
`ClientHello` is not covered by any received UDP fragment, the server's reassembly buffer is not
complete, so no server response is generated. -/
theorem not_isComplete_of_uncovered_byte {cid : ConnectionId} {totalLength : ℕ}
    {frags : List UdpFragment} {pos : ℕ} (hpos : pos < totalLength)
    (hmiss : ∀ f ∈ frags, ¬ f.Covers cid totalLength pos) :
    ¬ ((ReassemblyBuffer.empty cid totalLength).insertAll frags).IsComplete := by
  intro hcomp
  have hslot := hcomp ⟨pos, hpos⟩
  rw [ReassemblyBuffer.insertAll_slot_isSome_iff] at hslot
  rcases hslot with hemp | ⟨f, hf, hcov⟩
  · simp [ReassemblyBuffer.empty] at hemp
  · exact hmiss f hf hcov

/-! ### Request-based fragmentation: 1-to-1 request/response and amplification bounds -/

/-- Total number of UDP request packets sent in `requestBasedFlight`: equals
`max (fragmentMessage cid mtu clientMsg).length predictedRespFrags` (`main.tex:694`). -/
theorem length_requestBasedFlight (cid : ConnectionId) (mtu : ℕ) (clientMsg : List Byte)
    (predictedRespFrags : ℕ) :
    (requestBasedFlight cid mtu clientMsg predictedRespFrags).length =
      max (fragmentMessage cid mtu clientMsg).length predictedRespFrags := by
  simp only [requestBasedFlight, emptyPaddingFragments, List.length_append, List.length_replicate]
  omega

private lemma slot_eq_of_reassemble {cid : ConnectionId} {msg : List Byte}
    {frags : List UdpFragment}
    (hcomp : ((ReassemblyBuffer.empty cid msg.length).insertAll frags).IsComplete)
    (hreasm : ((ReassemblyBuffer.empty cid msg.length).insertAll frags).reassemble hcomp = msg)
    (i : ℕ) (hi : i < msg.length) :
    ((ReassemblyBuffer.empty cid msg.length).insertAll frags).slots ⟨i, hi⟩ = some msg[i] := by
  have hg := congrArg (fun l => l[i]?) hreasm
  simp only [ReassemblyBuffer.reassemble, List.getElem?_ofFn, hi, ↓reduceDIte] at hg
  rw [List.getElem?_eq_getElem hi] at hg
  injection hg with hget
  rw [← hget, Option.some_get]

/-- `fragmentMessage cid mtu` is injective on byte-stream messages whenever `0 < mtu`. -/
theorem fragmentMessage_injective {cid : ConnectionId} {mtu : ℕ} (hmtu : 0 < mtu) :
    Function.Injective (fragmentMessage cid mtu) := by
  intro m₁ m₂ heq
  by_cases hnil : m₁ = []
  · cases hm₂ : m₂ with
    | nil => exact hnil
    | cons b bs =>
      have h1 : (fragmentMessage cid mtu m₁).length = 0 := by
        rw [hnil, length_fragmentMessage cid mtu hmtu [], List.length_nil]
        exact Nat.div_eq_of_lt (by omega)
      have h2 : 0 < (fragmentMessage cid mtu (b :: bs)).length := by
        rw [length_fragmentMessage cid mtu hmtu (b :: bs), List.length_cons]
        exact Nat.div_pos (by omega) hmtu
      rw [← hm₂, ← heq] at h2
      omega
  · have hlen_eq : m₁.length = m₂.length := by
      have hpos : 0 < m₁.length := List.length_pos_of_ne_nil hnil
      obtain ⟨f, hf, _⟩ := exists_mem_fragmentMessage_covers hmtu m₁ hpos
      have hb1 := mem_fragmentMessage_bounds hmtu hf
      have hb2 := mem_fragmentMessage_bounds hmtu (heq ▸ hf)
      omega
    obtain ⟨h1, heq1⟩ := reassemble_of_perm_fragmentMessage hmtu (cid := cid)
      (msg := m₁) (List.Perm.refl _)
    obtain ⟨h2, heq2⟩ := reassemble_of_perm_fragmentMessage hmtu (cid := cid)
      (msg := m₂) (List.Perm.refl _)
    apply List.ext_getElem hlen_eq
    intro i hi1 hi2
    have hs1 := slot_eq_of_reassemble h1 heq1 i hi1
    have hs2 := slot_eq_of_reassemble h2 heq2 i hi2
    have hbuf_gen : ∀ (n₁ n₂ : ℕ) (_ : n₁ = n₂) (fs₁ fs₂ : List UdpFragment) (_ : fs₁ = fs₂)
        (j : ℕ) (hj1 : j < n₁) (hj2 : j < n₂),
        ((ReassemblyBuffer.empty cid n₁).insertAll fs₁).slots ⟨j, hj1⟩ =
        ((ReassemblyBuffer.empty cid n₂).insertAll fs₂).slots ⟨j, hj2⟩ := by
      rintro _ _ rfl _ _ rfl _ _ _
      rfl
    have hbuf := hbuf_gen m₁.length m₂.length hlen_eq
      (fragmentMessage cid mtu m₁) (fragmentMessage cid mtu m₂) heq i hi1 hi2
    rw [hbuf, hs2] at hs1
    exact Option.some.inj hs1.symm

/-- `requestBasedFlight cid mtu · predictedRespFrags` is injective on byte-stream messages
whenever `0 < mtu`. -/
theorem requestBasedFlight_injective {cid : ConnectionId} {mtu predictedRespFrags : ℕ}
    (hmtu : 0 < mtu) :
    Function.Injective (fun msg => requestBasedFlight cid mtu msg predictedRespFrags) := by
  intro m₁ m₂ heq
  have hdata_eq : fragmentMessage cid mtu m₁ = fragmentMessage cid mtu m₂ := by
    have hfilter := congrArg (List.filter (fun f => !f.payload.isEmpty)) heq
    have hf_data : ∀ msg : List Byte,
        (fragmentMessage cid mtu msg).filter (fun f => !f.payload.isEmpty) =
          fragmentMessage cid mtu msg := by
      intro msg
      rw [List.filter_eq_self]
      intro f hf
      have hpos := (mem_fragmentMessage_bounds hmtu hf).2.2.1
      cases hp : f.payload with
      | nil => simp [hp] at hpos
      | cons _ _ => rfl
    have hf_pad : ∀ len cnt : ℕ,
        (emptyPaddingFragments cid len cnt).filter (fun f => !f.payload.isEmpty) = [] := by
      intro len cnt
      simp [emptyPaddingFragments]
    simp only [requestBasedFlight, List.filter_append, hf_data, hf_pad, List.append_nil] at hfilter
    exact hfilter
  exact fragmentMessage_injective hmtu hdata_eq

/-- Request-based fragmentation 1-to-1 invariant (`main.tex:579, 694, 850`): whenever the
client's predicted upper bound `predictedRespFrags` is at least the number of server response
fragments, there is an injective assignment pairing each server UDP response packet to a distinct
client UDP request packet (`UDP 1 req ⇒ ≤ 1 resp`). -/
theorem exists_response_injection_of_requestBasedFlight {cid : ConnectionId} {mtu : ℕ}
    {clientMsg serverMsg : List Byte} {predictedRespFrags : ℕ}
    (hpred : (fragmentMessage cid mtu serverMsg).length ≤ predictedRespFrags) :
    ∃ pair : Fin (fragmentMessage cid mtu serverMsg).length →
        Fin (requestBasedFlight cid mtu clientMsg predictedRespFrags).length,
      Function.Injective pair := by
  have hle : (fragmentMessage cid mtu serverMsg).length ≤
      (requestBasedFlight cid mtu clientMsg predictedRespFrags).length := by
    rw [length_requestBasedFlight]
    exact le_trans hpred (le_max_right _ _)
  refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩, ?_⟩
  intro i j hij
  ext
  simpa using congrArg Fin.val hij

/-- Total wire bytes of a single UDP fragment with `hdrBytes` bytes of IP/UDP/TurboTLS header
overhead (`main.tex:690, 850`). -/
def UdpFragment.wireBytes (hdrBytes : ℕ) (f : UdpFragment) : ℕ :=
  hdrBytes + f.payload.length

/-- Total wire bytes transmitted across a list of UDP fragments. -/
def flightWireBytes (hdrBytes : ℕ) (frags : List UdpFragment) : ℕ :=
  (frags.map (UdpFragment.wireBytes hdrBytes)).sum

private lemma flightWireBytes_ge_length_mul (hdrBytes : ℕ) (frags : List UdpFragment) :
    frags.length * hdrBytes ≤ flightWireBytes hdrBytes frags := by
  induction frags with
  | nil => simp [flightWireBytes]
  | cons f rest ih =>
    simp only [flightWireBytes, List.map_cons, List.sum_cons, List.length_cons,
      UdpFragment.wireBytes] at ih ⊢
    nlinarith

private lemma flightWireBytes_le_length_mul (hdrBytes mtu : ℕ) (frags : List UdpFragment)
    (hbound : ∀ f ∈ frags, f.payload.length ≤ mtu) :
    flightWireBytes hdrBytes frags ≤ frags.length * (hdrBytes + mtu) := by
  induction frags with
  | nil => simp [flightWireBytes]
  | cons f rest ih =>
    simp only [flightWireBytes, List.map_cons, List.sum_cons, List.length_cons,
      UdpFragment.wireBytes]
    have hf : f.payload.length ≤ mtu := hbound f List.mem_cons_self
    have hrest := ih (fun g hg => hbound g (List.mem_cons_of_mem _ hg))
    simp only [flightWireBytes] at hrest
    nlinarith

/-- Packet amplification factor of `requestBasedFlight` is at most `1` (`main.tex:694, 850`):
when the predicted response fragment count `predictedRespFrags > 0` upper-bounds the server
response fragment count, the server sends at most one UDP response packet per client UDP
request packet. -/
theorem packetAmplification_le_one {cid : ConnectionId} {mtu predictedRespFrags : ℕ}
    {clientMsg serverMsg : List Byte} (hpredPos : 0 < predictedRespFrags)
    (hpred : (fragmentMessage cid mtu serverMsg).length ≤ predictedRespFrags) :
    ((fragmentMessage cid mtu serverMsg).length : ℝ) /
      ((requestBasedFlight cid mtu clientMsg predictedRespFrags).length : ℝ) ≤ 1 := by
  have hlen : (requestBasedFlight cid mtu clientMsg predictedRespFrags).length =
      max (fragmentMessage cid mtu clientMsg).length predictedRespFrags :=
    length_requestBasedFlight cid mtu clientMsg predictedRespFrags
  have hreqPos : 0 < (requestBasedFlight cid mtu clientMsg predictedRespFrags).length := by
    rw [hlen]
    exact lt_of_lt_of_le hpredPos (le_max_right _ _)
  have hle : (fragmentMessage cid mtu serverMsg).length ≤
      (requestBasedFlight cid mtu clientMsg predictedRespFrags).length := by
    rw [hlen]
    exact le_trans hpred (le_max_right _ _)
  rw [div_le_one (Nat.cast_pos.mpr hreqPos)]
  exact Nat.cast_le.mpr hle

/-- Byte amplification bound directly on `fragmentMessage` and `requestBasedFlight`
(`main.tex:850`): with positive MTU `mtu`, positive per-packet header size `hdrBytes`, and
predicted response fragment bound `0 < predictedRespFrags` covering `serverMsg`, the server-to-
client wire-byte amplification ratio is bounded by `(hdrBytes + mtu) / hdrBytes`. -/
theorem byteAmplification_le {cid : ConnectionId} {mtu hdrBytes predictedRespFrags : ℕ}
    {clientMsg serverMsg : List Byte} (hmtu : 0 < mtu) (hhdr : 0 < hdrBytes)
    (hpredPos : 0 < predictedRespFrags)
    (hpred : (fragmentMessage cid mtu serverMsg).length ≤ predictedRespFrags) :
    (flightWireBytes hdrBytes (fragmentMessage cid mtu serverMsg) : ℝ) /
      (flightWireBytes hdrBytes
        (requestBasedFlight cid mtu clientMsg predictedRespFrags) : ℝ) ≤
      ((hdrBytes + mtu : ℕ) : ℝ) / (hdrBytes : ℝ) := by
  set req := requestBasedFlight cid mtu clientMsg predictedRespFrags
  set resp := fragmentMessage cid mtu serverMsg
  have hreq_ge_pred : predictedRespFrags ≤ req.length := by
    simp only [req, length_requestBasedFlight]
    exact le_max_right _ _
  have hresp_le_req : resp.length ≤ req.length := le_trans hpred hreq_ge_pred
  have hreq_pos : 0 < req.length := lt_of_lt_of_le hpredPos hreq_ge_pred
  have hresp_bytes : flightWireBytes hdrBytes resp ≤ resp.length * (hdrBytes + mtu) :=
    flightWireBytes_le_length_mul hdrBytes mtu resp
      (fun f hf => (mem_fragmentMessage_bounds hmtu hf).2.2.2.1)
  have hreq_bytes : req.length * hdrBytes ≤ flightWireBytes hdrBytes req :=
    flightWireBytes_ge_length_mul hdrBytes req
  have hreq_bytes_pos : (0 : ℝ) < (flightWireBytes hdrBytes req : ℝ) := by
    have hpos_nat : 0 < flightWireBytes hdrBytes req :=
      lt_of_lt_of_le (Nat.mul_pos hreq_pos hhdr) hreq_bytes
    exact Nat.cast_pos.mpr hpos_nat
  have hhdr_pos : (0 : ℝ) < (hdrBytes : ℝ) := Nat.cast_pos.mpr hhdr
  rw [div_le_div_iff₀ hreq_bytes_pos hhdr_pos]
  have hnat : flightWireBytes hdrBytes resp * hdrBytes ≤
      (hdrBytes + mtu) * flightWireBytes hdrBytes req := by
    calc
      flightWireBytes hdrBytes resp * hdrBytes
          ≤ resp.length * (hdrBytes + mtu) * hdrBytes := Nat.mul_le_mul_right _ hresp_bytes
      _ ≤ req.length * (hdrBytes + mtu) * hdrBytes :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hresp_le_req)
      _ = (hdrBytes + mtu) * (req.length * hdrBytes) := by ring
      _ ≤ (hdrBytes + mtu) * flightWireBytes hdrBytes req := Nat.mul_le_mul_left _ hreq_bytes
  exact_mod_cast hnat

/-! ### Concrete non-degenerate Figure 1b witness -/

/-- Concrete Figure 1b (`main.tex:522-532`) instantiation: a 12-byte connection ID, a 2-fragment
`ClientHello` (10 bytes at MTU 6), 2 empty padding requests (`predictedRespFrags = 4`), a
3-fragment server response (15 bytes at MTU 6), and an interleaved foreign connection packet
delivered in reversed/permuted order reassemble `ClientHello` byte-for-byte while pairing all 3
server response fragments injectively into the 4 client UDP requests. -/
theorem fig1b_turbotls_fragmentation_witness :
    let cid : ConnectionId := natToFixedBytesBE 12 0x0102030405060708090a0b0c
    let foreignCid : ConnectionId := natToFixedBytesBE 12 0xdeadbeef0000000000000001
    let ch : List Byte := [0x16, 0x03, 0x03, 0x00, 0x0a, 0x01, 0xaa, 0xbb, 0xcc, 0xdd]
    let sh : List Byte :=
      [0x16, 0x03, 0x03, 0x00, 0x0f, 0x02, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99]
    let foreignPkt : UdpFragment := ⟨foreignCid, ch.length, 0, [0xff, 0xff]⟩
    let flight := requestBasedFlight cid 6 ch 4
    let resp := fragmentMessage cid 6 sh
    (fragmentMessage cid 6 ch).length = 2 ∧
      flight.length = 4 ∧
      resp.length = 3 ∧
      (∃ pair : Fin resp.length → Fin flight.length, Function.Injective pair) ∧
      (∃ hcomp : ((ReassemblyBuffer.empty cid ch.length).insertAll
          (flight.reverse ++ [foreignPkt])).IsComplete,
        ((ReassemblyBuffer.empty cid ch.length).insertAll
          (flight.reverse ++ [foreignPkt])).reassemble hcomp = ch) := by
  intro cid foreignCid ch sh foreignPkt flight resp
  have hch_len : (fragmentMessage cid 6 ch).length = 2 := by
    rw [length_fragmentMessage cid 6 (by omega)]
    decide
  have hflight_len : flight.length = 4 := by
    simp only [flight, length_requestBasedFlight, hch_len]
    decide
  have hresp_len : resp.length = 3 := by
    simp only [resp, length_fragmentMessage cid 6 (by omega)]
    decide
  have hpair : ∃ pair : Fin resp.length → Fin flight.length, Function.Injective pair :=
    exists_response_injection_of_requestBasedFlight (by change resp.length ≤ 4; omega)
  have hne : foreignCid ≠ cid := by
    intro heq
    have hbits := congrArg (fun x => bytesToBitsBE x.toList) heq
    simp only [foreignCid, cid, bytesToBitsBE_natToFixedBytesBE] at hbits
    revert hbits
    decide
  have hperm : (flight.reverse ++ [foreignPkt]).Perm (flight ++ [foreignPkt]) :=
    (List.reverse_perm flight).append_right [foreignPkt]
  have hreasm := reassemble_of_perm_requestBasedFlight_with_foreign (cid := cid) (mtu := 6)
    (by omega) (msg := ch) (predictedRespFrags := 4) (foreign := [foreignPkt])
    (received := flight.reverse ++ [foreignPkt])
    (fun f hf => by
      simp only [List.mem_singleton] at hf
      subst hf
      exact hne)
    hperm
  exact ⟨hch_len, hflight_len, hresp_len, hpair, hreasm⟩

end Papers.arxiv_2302_05311
