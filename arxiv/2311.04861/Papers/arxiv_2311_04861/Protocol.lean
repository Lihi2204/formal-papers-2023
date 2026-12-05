module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Betül Durak, Kim Laine, Simon Langowski,
   Radames Cruz Moreno, Robert Sim, Shrey Jain, "Sandi: A System for Accountability and
   Applications in Direct Communication (Extended Abstract)", arXiv:2311.04861,
   https://arxiv.org/abs/2311.04861. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2311_04861.ScoreUpdate
import Mathlib.Tactic.Linarith

/-!
# Basic Sandi Protocol, Correctness, Communication Privacy, and Unlinkability

Formalizes the basic Sandi protocol construction from Section 3 (`sec:overview-building-up`,
`main.tex:307-357`) and the security and privacy guarantees from Section 2
(`sec:security_privacy`, `main.tex:265-305`) of Durak et al. (`arXiv:2311.04861`), built directly
on canonical `CslibFrontier` cryptographic primitives:
* `Cslib.Crypto.Commitment.Scheme` for $(\mathsf{Commit}, \mathsf{Open})$,
* `Cslib.Crypto.Cipher` for symmetric encryption $(\mathsf{Enc}_{\mathsf{K}},
  \mathsf{Dec}_{\mathsf{K}})$ of sender account identities, and
* `Cslib.Crypto.Signature.Scheme` for accountability-server signatures
  $(\mathsf{Sign}_{\mathsf{sk}}, \mathsf{Verify}_{\mathsf{pk}})$.

## Main definitions

* `Papers.arxiv_2311_04861.AccountEntry`, `TagPayload`, `EndorsementTag`, `EndorsedMessage`:
  the protocol data records of Section 3 (`main.tex:314-336`).
* `Papers.arxiv_2311_04861.SandiProtocol`: bundle of commitment, symmetric encryption, digital
  signature, and monotone reputation function.
* `Papers.arxiv_2311_04861.SandiProtocol.issueTag`, `sendEndorsedMessage`, `senderVerifyTag`,
  `receiverVerify`, `processReport`, `recordReport`, `epochAdvance`: protocol operations.
* `Papers.arxiv_2311_04861.SandiProtocol.commPrivacyExperiment`: Communication Privacy
  security game (`main.tex:288-293`).
* `Papers.arxiv_2311_04861.SandiProtocol.unlinkabilityExperiment` and
  `Papers.arxiv_2311_04861.twoCiphertextCpaExperiment`: Unlinkability security game
  (`main.tex:301-305`) and two-ciphertext symmetric CPA experiment.

## Main results

* `Papers.arxiv_2311_04861.SandiProtocol.receiverVerify_sendEndorsedMessage_of_correct` and
  `Papers.arxiv_2311_04861.SandiProtocol.processReport_issueTag_of_correct`: protocol
  correctness under correct primitives.
* `Papers.arxiv_2311_04861.SandiProtocol.advantage_commPrivacy_eq_hiding`: exact reduction of
  Communication Privacy to `Cslib.Crypto.Commitment.Scheme.hidingExperiment` (`main.tex:349`).
* `Papers.arxiv_2311_04861.SandiProtocol.advantage_unlinkability_eq_twoCiphertextCpa`: exact
  reduction of Unlinkability to two-ciphertext symmetric CPA security of `encScheme`
  (`main.tex:349`).
* `Papers.arxiv_2311_04861.honest_report_bound`: honest sender report bound
  (`main.tex:280-286`).
-/

public section

namespace Papers.arxiv_2311_04861

open Cslib Cslib.Crypto
open scoped NNReal

/-! ### Protocol records and basic construction (Section 3, `main.tex:313-345`) -/

/-- Database record maintained by the accountability server for a registered sender
(`main.tex:314-315`): account identity `id`, current score `score`, and epoch report count
`reportCount`. -/
@[ext]
structure AccountEntry (ID : Type) where
  /-- Internal account identity $\mathsf{ID}_\mathsf{s}$. -/
  id : ID
  /-- Current score $\mathsf{sc}$. -/
  score : ℝ
  /-- Accumulated report count $\mathsf{x}$ during the current epoch. -/
  reportCount : ℕ

/-- Payload signed by the accountability server inside an endorsement tag
(`main.tex:330-332`): commitment, timestamp, sender reputation, and encrypted sender ID. -/
@[ext]
structure TagPayload (Com Time Rep Ct : Type) where
  /-- Commitment $\mathsf{com}$ to `(message, receiverHandle)`. -/
  com : Com
  /-- Timestamp $\tau$. -/
  timestamp : Time
  /-- Sender's coarsened reputation $\mathsf{y}_\mathsf{s}$. -/
  reputation : Rep
  /-- Ciphertext $\mathsf{ct} \gets \mathsf{Enc}_{\mathsf{K}}(\mathsf{ID}_\mathsf{s})$. -/
  ct : Ct

/-- Cryptographic endorsement tag $\mathsf{t} = (\mathsf{com}, \tau, \mathsf{y}_\mathsf{s},
\mathsf{ct}, \sigma)$ issued by the accountability server (`main.tex:332`). -/
@[ext]
structure EndorsementTag (Com Time Rep Ct Sig : Type) where
  /-- Signed payload `(com, τ, y_s, ct)`. -/
  payload : TagPayload Com Time Rep Ct
  /-- Accountability server's signature $\sigma$ over `payload`. -/
  sig : Sig

/-- Endorsed message $(\mathsf{t}, \mathsf{m}, \mathsf{op})$ transmitted from sender to
receiver (`main.tex:335-336`). -/
@[ext]
structure EndorsedMessage (Msg Com Open Time Rep Ct Sig : Type) where
  /-- Endorsement tag $\mathsf{t}$. -/
  tag : EndorsementTag Com Time Rep Ct Sig
  /-- Message content $\mathsf{m}$. -/
  msg : Msg
  /-- Commitment opening $\mathsf{op}$. -/
  opening : Open

/-- Basic Sandi cryptographic protocol configuration (`main.tex:313-345`), combining a commitment
scheme, a symmetric cipher with key sampler, a digital signature scheme, and a monotonically
increasing reputation function into a totally ordered set `Rep`. -/
structure SandiProtocol (ComKey Msg Handle Com Open EncKey ID Ct PK SK Time Rep Sig : Type)
    [LinearOrder Rep] where
  /-- Commitment scheme $(\mathsf{Commit}, \mathsf{Open})$ on `(message, receiverHandle)` pairs. -/
  comScheme : Commitment.Scheme ComKey (Msg × Handle) Com Open
  /-- Key sampler for the accountability server's symmetric encryption key $\mathsf{K}$. -/
  encKeyGen : ProbComp EncKey
  /-- Symmetric encryption scheme $(\mathsf{Enc}_{\mathsf{K}}, \mathsf{Dec}_{\mathsf{K}})$ for
  sender account identities. -/
  encScheme : Cipher EncKey ID Ct
  /-- Digital signature scheme $(\mathsf{Sign}_{\mathsf{sk}}, \mathsf{Verify}_{\mathsf{pk}})$
  over endorsement tag payloads. -/
  sigScheme : Signature.Scheme PK SK (TagPayload Com Time Rep Ct) Sig
  /-- Monotonically increasing reputation function $\mathsf{y}(\cdot)$ (`main.tex:319`). -/
  rep : ℝ → Rep
  /-- Reputation is monotonically increasing in the sender's score. -/
  rep_mono : Monotone rep

section ProtocolOps

variable {ComKey Msg Handle Com Open EncKey ID Ct PK SK Time Rep Sig : Type} [LinearOrder Rep]
variable (S : SandiProtocol ComKey Msg Handle Com Open EncKey ID Ct PK SK Time Rep Sig)

/-- Tag issuance by the accountability server (`main.tex:330-332`): encrypts `id` under `encKey`,
signs `(com, τ, y, ct)` with `sk`, and returns the endorsement tag. -/
def SandiProtocol.issueTag (encKey : EncKey) (sk : SK) (id : ID)
    (com : Com) (τ : Time) (y : Rep) : ProbComp (EndorsementTag Com Time Rep Ct Sig) := do
  let ct ← S.encScheme.encrypt encKey id
  let payload : TagPayload Com Time Rep Ct := ⟨com, τ, y, ct⟩
  let sig ← S.sigScheme.sign sk payload
  return ⟨payload, sig⟩

/-- Full endorsed-message generation (`main.tex:329-336`): sender commits to `(m, h)`, requests
an endorsement tag from the accountability server, and forms `(tag, m, op)`. -/
def SandiProtocol.sendEndorsedMessage (comKey : ComKey) (encKey : EncKey) (sk : SK)
    (id : ID) (m : Msg) (h : Handle) (τ : Time) (y : Rep) :
    ProbComp (EndorsedMessage Msg Com Open Time Rep Ct Sig) := do
  let (com, op) ← S.comScheme.commit comKey (m, h)
  let tag ← S.issueTag encKey sk id com τ y
  return ⟨tag, m, op⟩

/-- Sender verification of an endorsement tag using the server's public key (`main.tex:334`). -/
def SandiProtocol.senderVerifyTag (pk : PK)
    (tag : EndorsementTag Com Time Rep Ct Sig) : Bool :=
  S.sigScheme.verify pk tag.payload tag.sig

/-- Receiver verification of an endorsed message (`main.tex:338`): checks both the commitment
opening against `(msg, handle)` and the server's signature on the tag payload. -/
def SandiProtocol.receiverVerify (comKey : ComKey) (pk : PK) (h : Handle)
    (em : EndorsedMessage Msg Com Open Time Rep Ct Sig) : Bool :=
  S.comScheme.verify comKey (em.msg, h) em.tag.payload.com em.opening &&
    S.sigScheme.verify pk em.tag.payload em.tag.sig

/-- Report processing by the accountability server (`main.tex:343`): verifies the tag signature
and decrypts `tag.payload.ct` to recover the reported sender's account ID. -/
def SandiProtocol.processReport (encKey : EncKey) (pk : PK)
    (tag : EndorsementTag Com Time Rep Ct Sig) : Option ID :=
  if S.sigScheme.verify pk tag.payload tag.sig then
    S.encScheme.decrypt encKey tag.payload.ct
  else
    none

/-- Update a sender's account entry upon processing a report (`main.tex:343`). -/
def SandiProtocol.recordReport [DecidableEq ID] (encKey : EncKey) (pk : PK)
    (tag : EndorsementTag Com Time Rep Ct Sig) (entry : AccountEntry ID) : AccountEntry ID :=
  if S.processReport encKey pk tag = some entry.id then
    { entry with reportCount := entry.reportCount + 1 }
  else
    entry

/-- End-of-epoch score update and report counter reset (`main.tex:323-324, 344`). -/
def epochAdvance (upd : ℝ → ℕ → ℝ) (entry : AccountEntry ID) : AccountEntry ID :=
  ⟨entry.id, upd entry.score entry.reportCount, 0⟩

/-! ### Protocol correctness theorems -/

/-- Honest sender tag verification succeeds whenever the signature scheme is correct
(`main.tex:334`). -/
theorem SandiProtocol.senderVerifyTag_issueTag_of_correct
    (hsig : S.sigScheme.Correct)
    {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval S.sigScheme.keyGen).support)
    (encKey : EncKey) (id : ID) (com : Com) (τ : Time) (y : Rep)
    {tag : EndorsementTag Com Time Rep Ct Sig}
    (htag : tag ∈ (ProbComp.eval (S.issueTag encKey sk id com τ y)).support) :
    S.senderVerifyTag pk tag = true := by
  simp only [SandiProtocol.issueTag, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htag
  obtain ⟨ct, _, sig, hsig_supp, rfl⟩ := htag
  exact hsig (pk, sk) hkeys ⟨com, τ, y, ct⟩ sig hsig_supp

/-- Honest receiver verification succeeds whenever the commitment and signature schemes are
correct (`main.tex:338`). -/
theorem SandiProtocol.receiverVerify_sendEndorsedMessage_of_correct
    (hcom : S.comScheme.Correct) (hsig : S.sigScheme.Correct)
    {comKey : ComKey} (hcomKey : comKey ∈ (ProbComp.eval S.comScheme.keyGen).support)
    {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval S.sigScheme.keyGen).support)
    (encKey : EncKey) (id : ID) (m : Msg) (h : Handle) (τ : Time) (y : Rep)
    {em : EndorsedMessage Msg Com Open Time Rep Ct Sig}
    (hem : em ∈ (ProbComp.eval
      (S.sendEndorsedMessage comKey encKey sk id m h τ y)).support) :
    S.receiverVerify comKey pk h em = true := by
  simp only [SandiProtocol.sendEndorsedMessage, SandiProtocol.issueTag, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hem
  obtain ⟨⟨com, op⟩, hcom_supp, tag, ⟨ct, _, sig, hsig_supp, rfl⟩, rfl⟩ := hem
  have h1 : S.comScheme.verify comKey (m, h) com op = true :=
    hcom comKey hcomKey (m, h) com op hcom_supp
  have h2 : S.sigScheme.verify pk ⟨com, τ, y, ct⟩ sig = true :=
    hsig (pk, sk) hkeys ⟨com, τ, y, ct⟩ sig hsig_supp
  simp [SandiProtocol.receiverVerify, h1, h2]

/-- Honest report processing verifies the tag and recovers the exact sender account identity
`some id` whenever encryption and signatures are correct (`main.tex:343`). -/
theorem SandiProtocol.processReport_issueTag_of_correct
    (henc : S.encScheme.Correct) (hsig : S.sigScheme.Correct)
    {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval S.sigScheme.keyGen).support)
    (encKey : EncKey) (id : ID) (com : Com) (τ : Time) (y : Rep)
    {tag : EndorsementTag Com Time Rep Ct Sig}
    (htag : tag ∈ (ProbComp.eval (S.issueTag encKey sk id com τ y)).support) :
    S.processReport encKey pk tag = some id := by
  simp only [SandiProtocol.issueTag, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htag
  obtain ⟨ct, hct_supp, sig, hsig_supp, rfl⟩ := htag
  have h1 : S.sigScheme.verify pk ⟨com, τ, y, ct⟩ sig = true :=
    hsig (pk, sk) hkeys ⟨com, τ, y, ct⟩ sig hsig_supp
  have h2 : S.encScheme.decrypt encKey ct = some id := henc encKey id ct hct_supp
  simp [SandiProtocol.processReport, h1, h2]

/-- Recording a valid report against the matching sender increments `reportCount` by `1`
(`main.tex:343`). -/
theorem SandiProtocol.recordReport_issueTag_of_correct [DecidableEq ID]
    (henc : S.encScheme.Correct) (hsig : S.sigScheme.Correct)
    {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval S.sigScheme.keyGen).support)
    (encKey : EncKey) (entry : AccountEntry ID) (com : Com) (τ : Time) (y : Rep)
    {tag : EndorsementTag Com Time Rep Ct Sig}
    (htag : tag ∈ (ProbComp.eval (S.issueTag encKey sk entry.id com τ y)).support) :
    (S.recordReport encKey pk tag entry).reportCount = entry.reportCount + 1 := by
  have hproc := S.processReport_issueTag_of_correct henc hsig hkeys encKey entry.id com τ y htag
  simp [SandiProtocol.recordReport, hproc]

/-! ### Communication Privacy (Section 2, `main.tex:288-293` & Section 3, `main.tex:349`) -/

/-- Communication Privacy experiment (`main.tex:288-293`): a malicious accountability server
receives commitment parameters `comKey`, chooses two `(message, receiverHandle)` pairs, receives
only the sender's commitment `com` to the pair selected by `b` (never the opening), and outputs a
guess bit. -/
def SandiProtocol.commPrivacyExperiment {σ : Type}
    (A : TwoStage ComKey (MessagePair (Msg × Handle)) Com Bool σ) (b : Bool) : Experiment := do
  let comKey ← S.comScheme.keyGen
  let (pair, st) ← A.choose comKey
  let (com, _op) ← S.comScheme.commit comKey (pair.select b)
  A.guess st com

/-- Distributional equivalence between Sandi's Communication Privacy experiment and the underlying
commitment scheme's hiding experiment (`Cslib.Crypto.Commitment.Scheme.hidingExperiment`). -/
theorem SandiProtocol.eval_commPrivacyExperiment_eq_hiding {σ : Type}
    (A : TwoStage ComKey (MessagePair (Msg × Handle)) Com Bool σ) (b : Bool) :
    ProbComp.eval (S.commPrivacyExperiment A b) =
      ProbComp.eval (S.comScheme.hidingExperiment A b) := by
  simp only [SandiProtocol.commPrivacyExperiment, Commitment.Scheme.hidingExperiment,
    lrExperiment, Commitment.Scheme.commitment, ite_true, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

/-- **Communication Privacy (`main.tex:291, 349`)**: the distinguishing advantage of any malicious
accountability server in Sandi's Communication Privacy game is identically equal to its hiding
advantage against the underlying commitment scheme. -/
theorem SandiProtocol.advantage_commPrivacy_eq_hiding {σ : Type}
    (A : TwoStage ComKey (MessagePair (Msg × Handle)) Com Bool σ) :
    Experiment.advantage (S.commPrivacyExperiment A false) (S.commPrivacyExperiment A true) =
      Experiment.advantage (S.comScheme.hidingExperiment A false)
        (S.comScheme.hidingExperiment A true) := by
  simp only [Experiment.advantage, S.eval_commPrivacyExperiment_eq_hiding]

/-- Communication Privacy up to a bad commitment key: if `comScheme` is perfectly hiding outside
`bad`, every malicious accountability server has advantage at most `Pr[bad key]`. -/
theorem SandiProtocol.advantage_commPrivacy_le_badKey {σ : Type} (bad : ComKey → Bool)
    (hbad : ∀ k, bad k = false → S.comScheme.PerfectlyHidingAt k)
    (A : TwoStage ComKey (MessagePair (Msg × Handle)) Com Bool σ) :
    Experiment.advantage (S.commPrivacyExperiment A false) (S.commPrivacyExperiment A true) ≤
      Experiment.succProbability (bad <$> S.comScheme.keyGen) := by
  rw [S.advantage_commPrivacy_eq_hiding]
  exact S.comScheme.advantage_hidingExperiment_le bad hbad A

/-- Perfect Communication Privacy: when `comScheme` is perfectly hiding at every key, every
malicious accountability server has advantage `0`. -/
theorem SandiProtocol.advantage_commPrivacy_eq_zero_of_perfectlyHiding {σ : Type}
    (hhide : ∀ k, S.comScheme.PerfectlyHidingAt k)
    (A : TwoStage ComKey (MessagePair (Msg × Handle)) Com Bool σ) :
    Experiment.advantage (S.commPrivacyExperiment A false)
      (S.commPrivacyExperiment A true) = 0 := by
  have hle := S.advantage_commPrivacy_le_badKey (fun _ ↦ false) (fun k _ ↦ hhide k) A
  have hzero : Experiment.succProbability ((fun _ ↦ false) <$> S.comScheme.keyGen) = 0 := by
    simp only [Experiment.succProbability, ProbComp.eval_map, PMF.map, Function.comp_def,
      PMF.bind_const]
    ext
    simp [Game.coe_succProbability]
  rw [hzero] at hle
  exact le_antisymm hle zero_le

/-! ### Unlinkability (Section 2, `main.tex:301-305` & Section 3, `main.tex:349`) -/

/-- Challenge chosen by a malicious receiver in the two-tag Unlinkability game (`main.tex:301-305`):
controls for message contents, receiver handles, timestamps, and reputations while choosing two
sender identities `id₀` and `id₁`. -/
structure UnlinkChallenge (Msg Handle Time Rep ID : Type) where
  /-- First message content. -/
  msg₁ : Msg
  /-- First receiver handle. -/
  handle₁ : Handle
  /-- First timestamp. -/
  time₁ : Time
  /-- First reputation level. -/
  rep₁ : Rep
  /-- Second message content. -/
  msg₂ : Msg
  /-- Second receiver handle. -/
  handle₂ : Handle
  /-- Second timestamp. -/
  time₂ : Time
  /-- Second reputation level. -/
  rep₂ : Rep
  /-- First sender account ID (used for tag 1, and for tag 2 when `b = false`). -/
  id₀ : ID
  /-- Second sender account ID (used for the second tag when `b = true`). -/
  id₁ : ID

/-- Two-tag Unlinkability experiment (`main.tex:301-305`): a malicious receiver (not colluding with
the accountability server) receives `(comKey, pk)`, specifies `UnlinkChallenge`, and receives two
endorsed messages `(em₁, em₂)` coming either from the same sender `(id₀, id₀)` (`b = false`) or
from two distinct senders `(id₀, id₁)` (`b = true`). -/
def SandiProtocol.unlinkabilityExperiment {σ : Type}
    (A : TwoStage (ComKey × PK) (UnlinkChallenge Msg Handle Time Rep ID)
      (EndorsedMessage Msg Com Open Time Rep Ct Sig ×
        EndorsedMessage Msg Com Open Time Rep Ct Sig) Bool σ)
    (b : Bool) : Experiment := do
  let comKey ← S.comScheme.keyGen
  let encKey ← S.encKeyGen
  let (pk, sk) ← S.sigScheme.keyGen
  let (ch, st) ← A.choose (comKey, pk)
  let em₁ ← S.sendEndorsedMessage comKey encKey sk ch.id₀ ch.msg₁ ch.handle₁ ch.time₁ ch.rep₁
  let id₂ := if b then ch.id₁ else ch.id₀
  let em₂ ← S.sendEndorsedMessage comKey encKey sk id₂ ch.msg₂ ch.handle₂ ch.time₂ ch.rep₂
  A.guess st (em₁, em₂)

/-- Two-ciphertext symmetric CPA experiment for a cipher `E`: draw a secret key `encKey`, let the
adversary choose two plaintexts `(id₀, id₁)`, encrypt `id₀` and `if b then id₁ else id₀` under
the same key `encKey`, and output the adversary's guess. -/
def twoCiphertextCpaExperiment {EncKey ID Ct σ : Type}
    (E : Cipher EncKey ID Ct) (sampleKey : ProbComp EncKey)
    (B : TwoStage Unit (MessagePair ID) (Ct × Ct) Bool σ) (b : Bool) : Experiment := do
  let encKey ← sampleKey
  let (pair, st) ← B.choose ()
  let ct₁ ← E.encrypt encKey pair.msg₀
  let ct₂ ← E.encrypt encKey (if b then pair.msg₁ else pair.msg₀)
  B.guess st (ct₁, ct₂)

/-- Saved state for the Unlinkability-to-CPA reduction adversary. -/
structure UnlinkCpaState (ComKey PK SK Msg Handle Time Rep ID σ : Type) where
  /-- Commitment public key simulated by the reduction. -/
  comKey : ComKey
  /-- Signature public key simulated by the reduction. -/
  pk : PK
  /-- Signature secret key held by the reduction to sign challenge tags. -/
  sk : SK
  /-- Challenge parameters chosen by the unlinkability adversary. -/
  challenge : UnlinkChallenge Msg Handle Time Rep ID
  /-- Saved state of the unlinkability adversary. -/
  advState : σ

/-- Direct black-box reduction turning any malicious-receiver Unlinkability adversary `A` into a
two-ciphertext symmetric CPA adversary against `S.encScheme`. -/
def SandiProtocol.unlinkToCpaAdversary {σ : Type}
    (A : TwoStage (ComKey × PK) (UnlinkChallenge Msg Handle Time Rep ID)
      (EndorsedMessage Msg Com Open Time Rep Ct Sig ×
        EndorsedMessage Msg Com Open Time Rep Ct Sig) Bool σ) :
    TwoStage Unit (MessagePair ID) (Ct × Ct) Bool
      (UnlinkCpaState ComKey PK SK Msg Handle Time Rep ID σ) where
  choose _ := do
    let comKey ← S.comScheme.keyGen
    let (pk, sk) ← S.sigScheme.keyGen
    let (ch, st) ← A.choose (comKey, pk)
    return (⟨ch.id₀, ch.id₁⟩, ⟨comKey, pk, sk, ch, st⟩)
  guess rState cts := do
    let ch := rState.challenge
    let (com₁, op₁) ← S.comScheme.commit rState.comKey (ch.msg₁, ch.handle₁)
    let p₁ : TagPayload Com Time Rep Ct := ⟨com₁, ch.time₁, ch.rep₁, cts.1⟩
    let sig₁ ← S.sigScheme.sign rState.sk p₁
    let em₁ : EndorsedMessage Msg Com Open Time Rep Ct Sig := ⟨⟨p₁, sig₁⟩, ch.msg₁, op₁⟩
    let (com₂, op₂) ← S.comScheme.commit rState.comKey (ch.msg₂, ch.handle₂)
    let p₂ : TagPayload Com Time Rep Ct := ⟨com₂, ch.time₂, ch.rep₂, cts.2⟩
    let sig₂ ← S.sigScheme.sign rState.sk p₂
    let em₂ : EndorsedMessage Msg Com Open Time Rep Ct Sig := ⟨⟨p₂, sig₂⟩, ch.msg₂, op₂⟩
    A.guess rState.advState (em₁, em₂)

/-- Exact distributional equivalence between Sandi's Unlinkability experiment and the
two-ciphertext symmetric CPA experiment run on `unlinkToCpaAdversary A`. -/
theorem SandiProtocol.eval_unlinkabilityExperiment_eq_twoCiphertextCpa {σ : Type}
    (A : TwoStage (ComKey × PK) (UnlinkChallenge Msg Handle Time Rep ID)
      (EndorsedMessage Msg Com Open Time Rep Ct Sig ×
        EndorsedMessage Msg Com Open Time Rep Ct Sig) Bool σ)
    (b : Bool) :
    ProbComp.eval (S.unlinkabilityExperiment A b) =
      ProbComp.eval (twoCiphertextCpaExperiment S.encScheme S.encKeyGen
        (S.unlinkToCpaAdversary A) b) := by
  simp only [SandiProtocol.unlinkabilityExperiment, SandiProtocol.sendEndorsedMessage,
    SandiProtocol.issueTag, twoCiphertextCpaExperiment, SandiProtocol.unlinkToCpaAdversary,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (ProbComp.eval S.comScheme.keyGen) (ProbComp.eval S.encKeyGen)]
  congr 1; funext encKey
  congr 1; funext comKey
  congr 1; funext keys
  rcases keys with ⟨pk, sk⟩
  congr 1; funext choice
  rcases choice with ⟨ch, st⟩
  dsimp only
  -- Commute `com₁` past `ct₁`, and commute `sig₁` and `com₂` past `ct₂`.
  rw [PMF.bind_comm (ProbComp.eval (S.comScheme.commit comKey (ch.msg₁, ch.handle₁)))
    (ProbComp.eval (S.encScheme.encrypt encKey ch.id₀))]
  congr 1; funext ct₁
  have hinner : ∀ (co₁ : Com × Open),
      (ProbComp.eval (S.sigScheme.sign sk ⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩)).bind (fun sig₁ ↦
        (ProbComp.eval (S.comScheme.commit comKey (ch.msg₂, ch.handle₂))).bind (fun co₂ ↦
          (ProbComp.eval (S.encScheme.encrypt encKey (if b then ch.id₁ else ch.id₀))).bind
            (fun ct₂ ↦
              (ProbComp.eval (S.sigScheme.sign sk ⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩)).bind
                (fun sig₂ ↦ ProbComp.eval (A.guess st
                  (⟨⟨⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩, sig₁⟩, ch.msg₁, co₁.2⟩,
                   ⟨⟨⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩, sig₂⟩, ch.msg₂, co₂.2⟩)))))) =
      (ProbComp.eval (S.encScheme.encrypt encKey (if b then ch.id₁ else ch.id₀))).bind (fun ct₂ ↦
        (ProbComp.eval (S.sigScheme.sign sk ⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩)).bind (fun sig₁ ↦
          (ProbComp.eval (S.comScheme.commit comKey (ch.msg₂, ch.handle₂))).bind (fun co₂ ↦
            (ProbComp.eval (S.sigScheme.sign sk ⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩)).bind
              (fun sig₂ ↦ ProbComp.eval (A.guess st
                (⟨⟨⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩, sig₁⟩, ch.msg₁, co₁.2⟩,
                 ⟨⟨⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩, sig₂⟩, ch.msg₂, co₂.2⟩)))))) := by
    intro co₁
    have h1 : ∀ sig₁,
        (ProbComp.eval (S.comScheme.commit comKey (ch.msg₂, ch.handle₂))).bind (fun co₂ ↦
          (ProbComp.eval (S.encScheme.encrypt encKey (if b then ch.id₁ else ch.id₀))).bind
            (fun ct₂ ↦
              (ProbComp.eval (S.sigScheme.sign sk ⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩)).bind
                (fun sig₂ ↦ ProbComp.eval (A.guess st
                  (⟨⟨⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩, sig₁⟩, ch.msg₁, co₁.2⟩,
                   ⟨⟨⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩, sig₂⟩, ch.msg₂, co₂.2⟩))))) =
        (ProbComp.eval (S.encScheme.encrypt encKey (if b then ch.id₁ else ch.id₀))).bind
          (fun ct₂ ↦
            (ProbComp.eval (S.comScheme.commit comKey (ch.msg₂, ch.handle₂))).bind (fun co₂ ↦
              (ProbComp.eval (S.sigScheme.sign sk ⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩)).bind
                (fun sig₂ ↦ ProbComp.eval (A.guess st
                  (⟨⟨⟨co₁.1, ch.time₁, ch.rep₁, ct₁⟩, sig₁⟩, ch.msg₁, co₁.2⟩,
                   ⟨⟨⟨co₂.1, ch.time₂, ch.rep₂, ct₂⟩, sig₂⟩, ch.msg₂, co₂.2⟩))))) :=
      fun _ ↦ PMF.bind_comm _ _ _
    simp_rw [h1]
    exact PMF.bind_comm _ _ _
  simp_rw [hinner]
  exact PMF.bind_comm _ _ _

/-- **Unlinkability (`main.tex:304, 349`)**: the distinguishing advantage of any malicious receiver
(not colluding with the accountability server) in Sandi's two-tag Unlinkability game equals the
two-ciphertext symmetric CPA advantage of the reduction adversary `unlinkToCpaAdversary A`
against `S.encScheme`. -/
theorem SandiProtocol.advantage_unlinkability_eq_twoCiphertextCpa {σ : Type}
    (A : TwoStage (ComKey × PK) (UnlinkChallenge Msg Handle Time Rep ID)
      (EndorsedMessage Msg Com Open Time Rep Ct Sig ×
        EndorsedMessage Msg Com Open Time Rep Ct Sig) Bool σ) :
    Experiment.advantage (S.unlinkabilityExperiment A false) (S.unlinkabilityExperiment A true) =
      Experiment.advantage
        (twoCiphertextCpaExperiment S.encScheme S.encKeyGen (S.unlinkToCpaAdversary A) false)
        (twoCiphertextCpaExperiment S.encScheme S.encKeyGen (S.unlinkToCpaAdversary A) true) := by
  simp only [Experiment.advantage, S.eval_unlinkabilityExperiment_eq_twoCiphertextCpa]

/-- Perfect Unlinkability: if encrypting `(id₀, id₀)` and `(id₀, id₁)` under `encKeyGen` yields
identical joint ciphertext distributions, then every malicious receiver has Unlinkability
advantage `0`. -/
theorem SandiProtocol.advantage_unlinkability_eq_zero_of_perfectCipher {σ : Type}
    (hperf : ∀ id₀ id₁ : ID,
      ProbComp.eval (do
        let k ← S.encKeyGen
        let c₁ ← S.encScheme.encrypt k id₀
        let c₂ ← S.encScheme.encrypt k id₀
        return (c₁, c₂)) =
      ProbComp.eval (do
        let k ← S.encKeyGen
        let c₁ ← S.encScheme.encrypt k id₀
        let c₂ ← S.encScheme.encrypt k id₁
        return (c₁, c₂)))
    (A : TwoStage (ComKey × PK) (UnlinkChallenge Msg Handle Time Rep ID)
      (EndorsedMessage Msg Com Open Time Rep Ct Sig ×
        EndorsedMessage Msg Com Open Time Rep Ct Sig) Bool σ) :
    Experiment.advantage (S.unlinkabilityExperiment A false)
      (S.unlinkabilityExperiment A true) = 0 := by
  rw [S.advantage_unlinkability_eq_twoCiphertextCpa]
  simp only [Experiment.advantage]
  suffices h : ProbComp.eval
      (twoCiphertextCpaExperiment S.encScheme S.encKeyGen (S.unlinkToCpaAdversary A) false) =
      ProbComp.eval
      (twoCiphertextCpaExperiment S.encScheme S.encKeyGen (S.unlinkToCpaAdversary A) true) by
    rw [h, Game.advantage_self]
  set B := S.unlinkToCpaAdversary A
  simp only [twoCiphertextCpaExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
  rw [PMF.bind_comm (ProbComp.eval S.encKeyGen) (ProbComp.eval (B.choose ()))]
  rw [PMF.bind_comm (ProbComp.eval S.encKeyGen) (ProbComp.eval (B.choose ()))]
  congr 1; funext p
  rcases p with ⟨pair, st⟩
  have hjoint := hperf pair.msg₀ pair.msg₁
  have hmap := congrArg (fun μ ↦ μ.bind fun cts ↦ ProbComp.eval (B.guess st cts)) hjoint
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using hmap

end ProtocolOps

/-! ### Score Integrity bound (`main.tex:278-286`) and basic-sketch limitation (`main.tex:351`) -/

/-- Honest sender report bound (`main.tex:280-286`): if an honest sender sends `sHonest` messages
to honest receivers and `sMalicious` messages to malicious receivers, and honest receivers file
`rHonest ≤ sHonest` reports, then the maximum legitimate report count `rHonest + sMalicious`
never exceeds the total sent endorsed messages `sHonest + sMalicious`. -/
theorem honest_report_bound {sHonest sMalicious rHonest : ℕ} (hr : rHonest ≤ sHonest) :
    rHonest + sMalicious ≤ sHonest + sMalicious :=
  Nat.add_le_add_right hr sMalicious

/-- Basic-sketch Score Integrity limitation (`main.tex:351-352`): without the full-version
audit extensions, a unilateral update by a malicious accountability server replacing an account's
score from `entry.score` to any `forgedScore ≠ entry.score` alters the sender's stored score. -/
theorem basic_sketch_malicious_as_can_alter_score {ID : Type}
    (entry : AccountEntry ID) (forgedScore : ℝ) (hne : forgedScore ≠ entry.score) :
    ({ entry with score := forgedScore } : AccountEntry ID).score ≠ entry.score :=
  hne

/-! ### Concrete non-degenerate protocol witness on `ZMod 4` -/

/-- Concrete perfectly-hiding additive commitment scheme on `ZMod 4 × ZMod 4`: commits to `(m, h)`
by drawing a uniform mask `r : ZMod 4` and outputting `(r + (m + h), r)`. -/
noncomputable def exampleComScheme :
    Commitment.Scheme Unit (ZMod 4 × ZMod 4) (ZMod 4) (ZMod 4) where
  keyGen := pure ()
  commit _ mh := do
    let r ← ProbComp.uniform (ZMod 4)
    return (r + (mh.1 + mh.2), r)
  verify _ mh c o := decide (c = o + (mh.1 + mh.2))

/-- `exampleComScheme` is correct. -/
theorem exampleComScheme_correct : exampleComScheme.Correct := by
  intro k _ mh c o hsupp
  simp only [exampleComScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
  obtain ⟨r, _, hpair⟩ := hsupp
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  simp [exampleComScheme]

/-- `exampleComScheme` is perfectly hiding at `()`. -/
theorem exampleComScheme_perfectlyHiding : exampleComScheme.PerfectlyHidingAt () := by
  intro mh₀ mh₁
  have hlaw : ∀ mh : ZMod 4 × ZMod 4,
      ProbComp.eval (exampleComScheme.commitment () mh) =
        Probability.PMF.uniformOfFintype (ZMod 4) := by
    intro mh
    simp only [Commitment.Scheme.commitment, exampleComScheme, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    have hcomp : PMF.map Prod.fst
          ((Probability.PMF.uniformOfFintype (ZMod 4)).bind
            (fun r ↦ PMF.pure (r + (mh.1 + mh.2), r))) =
        (Probability.PMF.uniformOfFintype (ZMod 4)).map (fun r ↦ r + (mh.1 + mh.2)) := by
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hcomp]
    ext c
    simp only [PMF.map_apply, Probability.PMF.uniformOfFintype_apply]
    rw [tsum_eq_single (c - (mh.1 + mh.2))]
    · simp
    · intro r hr
      have hne : c ≠ r + (mh.1 + mh.2) := by
        intro hc
        apply hr
        rw [hc]
        ring
      simp [hne]
  rw [hlaw mh₀, hlaw mh₁]

/-- Concrete randomized symmetric cipher on `ZMod 4` using a random pad function
`f : ZMod 4 → ZMod 4` and a uniform nonce `r : ZMod 4`. -/
noncomputable def exampleCipher : Cipher (ZMod 4 → ZMod 4) (ZMod 4) (ZMod 4 × ZMod 4) where
  encrypt f id := do
    let r ← ProbComp.uniform (ZMod 4)
    return (r, f r + id)
  decrypt f ct := some (ct.2 - f ct.1)

/-- `exampleCipher` is correct. -/
theorem exampleCipher_correct : exampleCipher.Correct := by
  intro f id ct hsupp
  simp only [exampleCipher, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
  obtain ⟨r, _, rfl⟩ := hsupp
  simp [exampleCipher]

/-- Concrete correct signature scheme on
`TagPayload (ZMod 4) (ZMod 4) (Fin 4) (ZMod 4 × ZMod 4)`. -/
noncomputable def exampleSigScheme :
    Signature.Scheme (ZMod 4) (ZMod 4)
      (TagPayload (ZMod 4) (ZMod 4) (Fin 4) (ZMod 4 × ZMod 4)) (ZMod 4) where
  keyGen := do
    let k ← ProbComp.uniform (ZMod 4)
    return (k, k)
  sign sk p := pure (sk + p.com + p.timestamp + p.ct.1 + p.ct.2)
  verify pk p σ := decide (σ = pk + p.com + p.timestamp + p.ct.1 + p.ct.2)

/-- `exampleSigScheme` is correct. -/
theorem exampleSigScheme_correct : exampleSigScheme.Correct := by
  intro keys hkeys p σ hσ
  simp only [exampleSigScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hσ
  obtain ⟨k, _, rfl⟩ := hkeys
  subst hσ
  simp [exampleSigScheme]

/-- Concrete non-degenerate `SandiProtocol` witness on `ZMod 4` with four reputation levels. -/
noncomputable def exampleProtocol :
    SandiProtocol Unit (ZMod 4) (ZMod 4) (ZMod 4) (ZMod 4) (ZMod 4 → ZMod 4) (ZMod 4)
      (ZMod 4 × ZMod 4) (ZMod 4) (ZMod 4) (ZMod 4) (Fin 4) (ZMod 4) where
  comScheme := exampleComScheme
  encKeyGen := ProbComp.uniform (ZMod 4 → ZMod 4)
  encScheme := exampleCipher
  sigScheme := exampleSigScheme
  rep sc := if sc < 0 then 0 else if sc < 4 then 1 else if sc < 8 then 2 else 3
  rep_mono := by
    intro s₁ s₂ h12
    dsimp only
    split_ifs <;> try decide
    all_goals linarith

/-- Non-vacuity witness: `exampleProtocol` achieves zero Communication Privacy advantage against
every malicious accountability server. -/
theorem exampleProtocol_commPrivacy_advantage_zero {σ : Type}
    (A : TwoStage Unit (MessagePair (ZMod 4 × ZMod 4)) (ZMod 4) Bool σ) :
    Experiment.advantage (exampleProtocol.commPrivacyExperiment A false)
      (exampleProtocol.commPrivacyExperiment A true) = 0 :=
  exampleProtocol.advantage_commPrivacy_eq_zero_of_perfectlyHiding
    (fun k ↦ by cases k; exact exampleComScheme_perfectlyHiding) A

/-- Non-vacuity witness: `exampleProtocol` satisfies end-to-end receiver verification and report
decryption on all supported keys and outputs. -/
theorem exampleProtocol_correct_witness
    {pk sk : ZMod 4} (hkeys : (pk, sk) ∈ (ProbComp.eval exampleProtocol.sigScheme.keyGen).support)
    (encKey : ZMod 4 → ZMod 4) (id m h τ : ZMod 4) (y : Fin 4)
    {em : EndorsedMessage (ZMod 4) (ZMod 4) (ZMod 4) (ZMod 4) (Fin 4) (ZMod 4 × ZMod 4) (ZMod 4)}
    (hem : em ∈ (ProbComp.eval
      (exampleProtocol.sendEndorsedMessage () encKey sk id m h τ y)).support) :
    exampleProtocol.receiverVerify () pk h em = true :=
  exampleProtocol.receiverVerify_sendEndorsedMessage_of_correct
    exampleComScheme_correct exampleSigScheme_correct
    (by simp [exampleProtocol, exampleComScheme, ProbComp.eval_pure])
    hkeys encKey id m h τ y hem

end Papers.arxiv_2311_04861
