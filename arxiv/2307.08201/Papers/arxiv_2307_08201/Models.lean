module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Newman, "Reducing Trust in
   Automated Certificate Authorities via Proofs-of-Authentication", arXiv:2307.08201,
   https://arxiv.org/abs/2307.08201. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# OIDC, Automated CA Security Models, Strawman Analysis, and JWK Ledger

This module formalizes the abstract security definitions from Appendix A (`main.tex:667-766`),
the insecure strawman analysis (`main.tex:396-400, 495`), the self-signed certificate transplant
attack (`main.tex:424-427`), and the JWK Ledger adjacent-entry timestamp resolution properties
(`main.tex:451-469`) of Zachary Newman, *Reducing Trust in Automated Certificate Authorities via
Proofs-of-Authentication* (`arXiv:2307.08201`).

## Main definitions

* `Papers.arxiv_2307_08201.OIDCScheme`: Appendix A model of OpenID Connect (`OIDC.Generate`,
  `OIDC.Issue`, `OIDC.Verify`), correctness, and unforgeability games (`main.tex:673-698`).
* `Papers.arxiv_2307_08201.CAScheme`: Appendix A model of an automated OIDC certificate
  authority (`CA.Generate`, `CA.Issue`, `CA.Verify`), completeness, unforgeability, and
  replay-protection games (`main.tex:700-766`).
* `Papers.arxiv_2307_08201.BaseCertSig`, `Papers.arxiv_2307_08201.strawmanCA`: the strawman
  CA that embeds signed OIDC tokens directly in certificates (`main.tex:396-400, 495`).
* `Papers.arxiv_2307_08201.JWKLedgerEntry`, `Papers.arxiv_2307_08201.JWKLedger`,
  `Papers.arxiv_2307_08201.JWKLedger.StrictlyIncreasing`,
  `Papers.arxiv_2307_08201.JWKLedger.AdjacentBracket`: historical JWK verification-key log and
  adjacent-entry timestamp bracketing (`main.tex:451-469`).

## Main results

* `Papers.arxiv_2307_08201.strawmanCA_complete`: the strawman CA is complete.
* `Papers.arxiv_2307_08201.strawmanCA_unforgeability_le_oidcForge`: strawman unforgeability
  reduces directly to OIDC unforgeability.
* `Papers.arxiv_2307_08201.strawmanCA_replay_succProbability_eq_one` and
  `Papers.arxiv_2307_08201.strawmanCA_not_replayProtected`: the strawman CA fails replay
  protection with probability `1`.
* `Papers.arxiv_2307_08201.selfSignedTransplant_succProbability_eq_one`: without a trusted CA
  signature, any valid proof-of-authentication can be transplanted into an attacker's self-signed
  certificate (`main.tex:424-427`).
* `Papers.arxiv_2307_08201.jwkLedger_adjacentBracket_unique`,
  `Papers.arxiv_2307_08201.jwkLedger_adjacentBracket_is_latest`,
  `Papers.arxiv_2307_08201.jwkLedger_closedBracket_cases`,
  `Papers.arxiv_2307_08201.jwkLedger_prefix_preserves_bracket`: soundness and prefix
  consistency of adjacent-entry JWK Ledger resolution.
-/

public section

namespace Papers.arxiv_2307_08201

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Helper lemma for probability-1 Boolean games -/

/-- A Boolean `Game` has success probability `1` iff every outcome in its support is `true`. -/
theorem game_succProbability_eq_one_iff (g : Game) :
    Game.succProbability g = 1 ↔ ∀ b ∈ g.support, b = true := by
  constructor
  · intro h b hb
    cases b with
    | true => rfl
    | false =>
      have hfail : Game.failProbability g = 0 := by
        have hsum := Game.succProbability_add_failProbability g
        rw [h] at hsum
        simpa using hsum
      have h0 : g false = 0 := by
        have hnt : g false ≠ ⊤ := g.apply_ne_top false
        rw [← ENNReal.coe_toNNReal hnt]
        change ((Game.failProbability g : ℝ≥0) : ℝ≥0∞) = 0
        rw [hfail, ENNReal.coe_zero]
      exact absurd h0 hb
  · intro h
    have hfalse : g false = 0 := by
      by_contra hne
      exact Bool.false_ne_true (h false hne)
    have htrue : g true = 1 := by
      have hsum := g.tsum_coe
      rw [tsum_bool, hfalse, zero_add] at hsum
      exact hsum
    simp [Game.succProbability, htrue]

/-! ### Appendix A: OpenID Connect Model (`main.tex:673-698`) -/

/-- Abstract model of the OpenID Connect protocol from Appendix A (`main.tex:673-698`), indexed
by the security parameter `lam : ℕ`. -/
@[ext] structure OIDCScheme (SkIdP PkIdP Id Tok : Type) where
  /-- `OIDC.Generate(λ) → (sk_idp, pk_idp)`: generate IdP signing and verification keys. -/
  generate : ℕ → PMF (SkIdP × PkIdP)
  /-- `OIDC.Issue(sk_idp, id) → tok`: issue a signed authentication token for `id`. -/
  issue : ℕ → SkIdP → Id → PMF Tok
  /-- `OIDC.Verify(pk_idp, tok, id) → yes/no`: validate `tok` for `id` against `pk_idp`. -/
  verify : ℕ → PkIdP → Tok → Id → Bool

namespace OIDCScheme

variable {SkIdP PkIdP Id Tok : Type}

/-- The OIDC correctness experiment for identity `id` at security parameter `lam`. -/
noncomputable def correctnessGame (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (id : Id) (lam : ℕ) : Game := do
  let keys ← oidc.generate lam
  let tok ← oidc.issue lam keys.1 id
  return oidc.verify lam keys.2 tok id

/-- OIDC correctness (`main.tex:698`): verifying an honestly-issued token succeeds with
probability `1` for every security parameter `lam` and identity `id`. -/
def Correct (oidc : OIDCScheme SkIdP PkIdP Id Tok) : Prop :=
  ∀ lam id, Game.succProbability (oidc.correctnessGame id lam) = 1

/-- Support characterization of `OIDCScheme.Correct`. -/
theorem correct_iff_support (oidc : OIDCScheme SkIdP PkIdP Id Tok) :
    oidc.Correct ↔
      ∀ lam id, ∀ keys ∈ (oidc.generate lam).support,
        ∀ tok ∈ (oidc.issue lam keys.1 id).support,
          oidc.verify lam keys.2 tok id = true := by
  constructor
  · intro h lam id keys hkeys tok htok
    have hall := (game_succProbability_eq_one_iff _).mp (h lam id)
    refine hall (oidc.verify lam keys.2 tok id) ?_
    simp only [correctnessGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨keys, hkeys, tok, htok, rfl⟩
  · intro h lam id
    rw [game_succProbability_eq_one_iff]
    intro b hb
    simp only [correctnessGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
    obtain ⟨keys, hkeys, tok, htok, rfl⟩ := hb
    exact h lam id keys hkeys tok htok

/-- OIDC unforgeability game (`main.tex:698`): an adversary given `pk_idp` outputs `(id, tok)`
and wins if `OIDC.Verify(pk_idp, tok, id) = yes`. -/
noncomputable def forgeGame (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (A : ℕ → PkIdP → PMF (Id × Tok)) (lam : ℕ) : Game := do
  let keys ← oidc.generate lam
  let out ← A lam keys.2
  return oidc.verify lam keys.2 out.2 out.1

/-- Targeted OIDC unforgeability game for a fixed identity `id`: given `pk_idp`, the adversary
outputs `tok` and wins if `OIDC.Verify(pk_idp, tok, id) = yes`. -/
noncomputable def targetForgeGame (oidc : OIDCScheme SkIdP PkIdP Id Tok) (id : Id)
    (A : ℕ → PkIdP → PMF Tok) (lam : ℕ) : Game := do
  let keys ← oidc.generate lam
  let tok ← A lam keys.2
  return oidc.verify lam keys.2 tok id

/-- Targeted OIDC forgery for a fixed identity `id` equals existential OIDC forgery for the
adversary that pairs its output token with `id`. -/
theorem targetForgeGame_eq_forgeGame (oidc : OIDCScheme SkIdP PkIdP Id Tok) (id : Id)
    (A : ℕ → PkIdP → PMF Tok) (lam : ℕ) :
    oidc.targetForgeGame id A lam =
      oidc.forgeGame (fun n pk => (A n pk).map fun tok => (id, tok)) lam := by
  simp only [targetForgeGame, forgeGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_map]
  rfl

/-- OIDC unforgeability (`main.tex:698`): every admissible adversary wins `forgeGame` with
negligible probability. -/
def Unforgeable (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (Admissible : (ℕ → PkIdP → PMF (Id × Tok)) → Prop) : Prop :=
  Game.Indistinguishable oidc.forgeGame (fun _ _ => PMF.pure false) Admissible

end OIDCScheme

/-! ### Appendix A: Automated OIDC Certificate Authority Model (`main.tex:700-766`) -/

/-- Abstract model of an automated OIDC certificate authority supporting proofs-of-authentication
from Appendix A (`main.tex:700-708`). -/
@[ext] structure CAScheme (SkCA PkCA PkIdP Id Tok Cert : Type) where
  /-- `CA.Generate(λ) → (sk_ca, pk_ca)`: generate CA signing and verification keys. -/
  generate : ℕ → PMF (SkCA × PkCA)
  /-- `CA.Issue(sk_ca, pk_idp, tok) → cert`: issue a certificate for the identity in `tok`. -/
  issue : ℕ → SkCA → PkIdP → Tok → PMF Cert
  /-- `CA.Verify(pk_ca, pk_idp, cert, id) → yes/no`: verify `cert` against `pk_ca`, `pk_idp`,
  and `id`. -/
  verify : ℕ → PkCA → PkIdP → Cert → Id → Bool

namespace CAScheme

variable {SkIdP PkIdP SkCA PkCA Id Tok Cert : Type}

/-- Completeness game for an automated OIDC CA (`main.tex:713-726`). -/
noncomputable def completenessGame (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert) (id : Id) (lam : ℕ) : Game := do
  let idpKeys ← oidc.generate lam
  let caKeys ← ca.generate lam
  let tok ← oidc.issue lam idpKeys.1 id
  let cert ← ca.issue lam caKeys.1 idpKeys.2 tok
  return ca.verify lam caKeys.2 idpKeys.2 cert id

/-- Completeness (`main.tex:711-726`): for every security parameter `lam` and every identity `id`,
an honestly issued certificate verifies with probability `1`. -/
def Complete (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert) : Prop :=
  ∀ lam id, Game.succProbability (completenessGame oidc ca id lam) = 1

/-- Unforgeability game (`main.tex:729-747`): the adversary receives `sk_ca` (controlling the CA)
and `pk_idp`, outputs `(id, cert)`, and wins if `CA.Verify(pk_ca, pk_idp, cert, id) = yes`. -/
noncomputable def unforgeabilityGame (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert)
    (A : ℕ → SkCA → PkIdP → PMF (Id × Cert)) (lam : ℕ) : Game := do
  let idpKeys ← oidc.generate lam
  let caKeys ← ca.generate lam
  let out ← A lam caKeys.1 idpKeys.2
  return ca.verify lam caKeys.2 idpKeys.2 out.2 out.1

/-- Unforgeability (`main.tex:729-747`): every admissible adversary controlling the CA wins
`unforgeabilityGame` with negligible probability. -/
def Unforgeable (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert)
    (Admissible : (ℕ → SkCA → PkIdP → PMF (Id × Cert)) → Prop) : Prop :=
  Game.Indistinguishable (unforgeabilityGame oidc ca) (fun _ _ => PMF.pure false) Admissible

/-- Replay-protection game (`main.tex:749-766`): given `(pk_ca, pk_idp, id, cert)` from an honest
issuance, the adversary outputs `tok'` and wins if `OIDC.Verify(pk_idp, tok', id) = yes`. -/
noncomputable def replayGame (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert) (id : Id)
    (A : ℕ → PkCA → PkIdP → Id → Cert → PMF Tok) (lam : ℕ) : Game := do
  let idpKeys ← oidc.generate lam
  let caKeys ← ca.generate lam
  let tok ← oidc.issue lam idpKeys.1 id
  let cert ← ca.issue lam caKeys.1 idpKeys.2 tok
  let tok' ← A lam caKeys.2 idpKeys.2 id cert
  return oidc.verify lam idpKeys.2 tok' id

/-- Replay protection (`main.tex:749-766`): for every identity `id`, every admissible adversary
wins `replayGame` with negligible probability. -/
def ReplayProtected (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (ca : CAScheme SkCA PkCA PkIdP Id Tok Cert)
    (Admissible : (ℕ → PkCA → PkIdP → Id → Cert → PMF Tok) → Prop) : Prop :=
  ∀ id, Game.Indistinguishable (replayGame oidc ca id) (fun _ _ => PMF.pure false) Admissible

end CAScheme

/-! ### Insecure Strawman CA (`main.tex:396-400, 495`) -/

/-- A base CA certificate signing scheme used to sign certificate payloads `(SkCA, PkCA, Msg, Sig)`.
-/
@[ext] structure BaseCertSig (SkCA PkCA Msg Sig : Type) where
  /-- Generate a CA signing/verification keypair. -/
  keyGen : ℕ → PMF (SkCA × PkCA)
  /-- Sign a certificate payload with `sk_ca`. -/
  sign : ℕ → SkCA → Msg → PMF Sig
  /-- Verify a CA signature on a payload with `pk_ca`. -/
  verify : ℕ → PkCA → Msg → Sig → Bool

namespace BaseCertSig

variable {SkCA PkCA Msg Sig : Type}

/-- Correctness of the base CA signature scheme: honestly signed payloads always verify. -/
def Correct (S : BaseCertSig SkCA PkCA Msg Sig) : Prop :=
  ∀ lam, ∀ keys ∈ (S.keyGen lam).support, ∀ msg,
    ∀ sig ∈ (S.sign lam keys.1 msg).support, S.verify lam keys.2 msg sig = true

/-- Support characterization of `BaseCertSig.Correct`. -/
theorem correct_iff (S : BaseCertSig SkCA PkCA Msg Sig) :
    S.Correct ↔
      ∀ lam, ∀ keys ∈ (S.keyGen lam).support, ∀ msg,
        ∀ sig ∈ (S.sign lam keys.1 msg).support, S.verify lam keys.2 msg sig = true :=
  Iff.rfl

end BaseCertSig

/-- The insecure strawman CA (`main.tex:396-400, 495`): embeds the full signed OIDC token `tok`
directly in the issued certificate `(tok, caSig)`, and verifies both the CA signature and the
embedded OIDC token signature. -/
noncomputable def strawmanCA {SkIdP PkIdP SkCA PkCA Id Tok Sig : Type}
    (oidc : OIDCScheme SkIdP PkIdP Id Tok)
    (baseSig : BaseCertSig SkCA PkCA Tok Sig) :
    CAScheme SkCA PkCA PkIdP Id Tok (Tok × Sig) where
  generate := baseSig.keyGen
  issue lam sk _pkIdP tok := (baseSig.sign lam sk tok).map fun sig => (tok, sig)
  verify lam pkCA pkIdP cert id :=
    baseSig.verify lam pkCA cert.1 cert.2 && oidc.verify lam pkIdP cert.1 id

/-- The strawman CA satisfies **Completeness** whenever the underlying OIDC and CA signature
schemes are correct. -/
theorem strawmanCA_complete {SkIdP PkIdP SkCA PkCA Id Tok Sig : Type}
    {oidc : OIDCScheme SkIdP PkIdP Id Tok} {baseSig : BaseCertSig SkCA PkCA Tok Sig}
    (hOIDC : oidc.Correct) (hSig : baseSig.Correct) :
    CAScheme.Complete oidc (strawmanCA oidc baseSig) := by
  intro lam id
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [CAScheme.completenessGame, strawmanCA, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨idpKeys, hidp, caKeys, hca, tok, htok, _, ⟨sig, hsig, rfl⟩, rfl⟩ := hb
  rw [Bool.and_eq_true]
  exact ⟨hSig lam caKeys hca tok sig hsig,
    (oidc.correct_iff_support.mp hOIDC) lam id idpKeys hidp tok htok⟩

/-- Explicit OIDC forgery reduction from a strawman CA forger `A`: generate a fresh CA keypair,
run `A(sk_ca, pk_idp)`, and extract the embedded OIDC token from the forged certificate. -/
noncomputable def strawmanForgeReduction {PkIdP SkCA PkCA Id Tok Sig : Type}
    (baseSig : BaseCertSig SkCA PkCA Tok Sig)
    (A : ℕ → SkCA → PkIdP → PMF (Id × (Tok × Sig))) :
    ℕ → PkIdP → PMF (Id × Tok) :=
  fun lam pkIdP => do
    let caKeys ← baseSig.keyGen lam
    let out ← A lam caKeys.1 pkIdP
    return (out.1, out.2.1)

/-- The strawman CA satisfies **Unforgeability** by direct reduction to OIDC unforgeability
(`main.tex:495`): any strawman CA forger yields an OIDC forger with at least the same success
probability. -/
theorem strawmanCA_unforgeability_le_oidcForge {SkIdP PkIdP SkCA PkCA Id Tok Sig : Type}
    (oidc : OIDCScheme SkIdP PkIdP Id Tok) (baseSig : BaseCertSig SkCA PkCA Tok Sig)
    (A : ℕ → SkCA → PkIdP → PMF (Id × (Tok × Sig))) (lam : ℕ) :
    Game.succProbability (CAScheme.unforgeabilityGame oidc (strawmanCA oidc baseSig) A lam) ≤
      Game.succProbability (oidc.forgeGame (strawmanForgeReduction baseSig A) lam) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [CAScheme.unforgeabilityGame, OIDCScheme.forgeGame, strawmanCA, strawmanForgeReduction,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun idpKeys _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun caKeys _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hca : baseSig.verify lam caKeys.2 out.2.1 out.2.2 <;>
    cases hoidc : oidc.verify lam idpKeys.2 out.2.1 out.1 <;> simp

/-- Explicit replay attacker against `strawmanCA`: simply extract the embedded bearer OIDC token
from the certificate (`main.tex:397-399, 495`). -/
noncomputable def strawmanReplayAdversary {PkCA PkIdP Id Tok Sig : Type} :
    ℕ → PkCA → PkIdP → Id → (Tok × Sig) → PMF Tok :=
  fun _ _ _ _ cert => PMF.pure cert.1

/-- `strawmanReplayAdversary` breaks replay protection of `strawmanCA` with probability `1`
for every security parameter `lam` and identity `id`. -/
theorem strawmanCA_replay_succProbability_eq_one {SkIdP PkIdP SkCA PkCA Id Tok Sig : Type}
    {oidc : OIDCScheme SkIdP PkIdP Id Tok} (baseSig : BaseCertSig SkCA PkCA Tok Sig)
    (hOIDC : oidc.Correct) (id : Id) (lam : ℕ) :
    Game.succProbability
      (CAScheme.replayGame oidc (strawmanCA oidc baseSig) id strawmanReplayAdversary lam) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [CAScheme.replayGame, strawmanCA, strawmanReplayAdversary, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨idpKeys, hidp, _, -, tok, htok, _, ⟨_, _, rfl⟩, tok', htok', rfl⟩ := hb
  rw [htok']
  exact (oidc.correct_iff_support.mp hOIDC) lam id idpKeys hidp tok htok

/-- **Failure of replay protection for the insecure strawman** (`main.tex:396-400, 495`):
embedding the signed OIDC token directly cannot be replay-protected for any nonempty identity
space and any adversary class containing `strawmanReplayAdversary`. -/
theorem strawmanCA_not_replayProtected {SkIdP PkIdP SkCA PkCA Id Tok Sig : Type}
    [Nonempty Id] {oidc : OIDCScheme SkIdP PkIdP Id Tok}
    (baseSig : BaseCertSig SkCA PkCA Tok Sig)
    {Admissible : (ℕ → PkCA → PkIdP → Id → (Tok × Sig) → PMF Tok) → Prop}
    (hOIDC : oidc.Correct) (hAdm : Admissible strawmanReplayAdversary) :
    ¬ CAScheme.ReplayProtected oidc (strawmanCA oidc baseSig) Admissible := by
  intro hRP
  obtain ⟨id⟩ := ‹Nonempty Id›
  have hnegl := (hRP id).negligible_succProbability strawmanReplayAdversary hAdm
  have heq : (fun lam => Game.succProbability
      (CAScheme.replayGame oidc (strawmanCA oidc baseSig) id strawmanReplayAdversary lam)) =
      fun _ => (1 : ℝ≥0) :=
    funext fun lam => strawmanCA_replay_succProbability_eq_one baseSig hOIDC id lam
  rw [heq] at hnegl
  exact not_negligible_const one_ne_zero hnegl

/-! ### Self-Signed Certificate Transplant Attack (`main.tex:424-427`) -/

/-- Self-signed certificate verification game without a trusted CA (`main.tex:424-427`):
given an honest certificate `(poa, pk_req, sig_req)` whose proof-of-authentication `poa` validates
for `(pk_idp, id)`, an attacker generates its own keypair `(sk_adv, pk_adv)`, transplants `poa`
into `(poa, pk_adv, sign sk_adv poa)`, and checks self-signed verification under `pk_adv`. -/
noncomputable def selfSignedTransplantGame {PkIdP Id PoA SkU PkU Sig : Type}
    (userSig : BaseCertSig SkU PkU PoA Sig)
    (verifyPoA : PkIdP → PoA → Id → Bool)
    (pkIdP : PkIdP) (id : Id) (honestCert : PoA × PkU × Sig) (lam : ℕ) : Game := do
  let advKeys ← userSig.keyGen lam
  let advSig ← userSig.sign lam advKeys.1 honestCert.1
  return verifyPoA pkIdP honestCert.1 id && userSig.verify lam advKeys.2 honestCert.1 advSig

/-- **Self-signed certificate transplant attack** (`main.tex:424-427`): if verification trusts an
embedded self-signed key rather than a trusted CA, any valid proof-of-authentication extracted
from an honest certificate can be re-embedded into an attacker's self-signed certificate and
accepted with probability `1`. -/
theorem selfSignedTransplant_succProbability_eq_one {PkIdP Id PoA SkU PkU Sig : Type}
    {userSig : BaseCertSig SkU PkU PoA Sig} {verifyPoA : PkIdP → PoA → Id → Bool}
    (hSig : userSig.Correct) {pkIdP : PkIdP} {id : Id} {honestCert : PoA × PkU × Sig}
    (hPoA : verifyPoA pkIdP honestCert.1 id = true) (lam : ℕ) :
    Game.succProbability
      (selfSignedTransplantGame userSig verifyPoA pkIdP id honestCert lam) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [selfSignedTransplantGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨advKeys, hadv, advSig, hsig, rfl⟩ := hb
  rw [Bool.and_eq_true]
  exact ⟨hPoA, hSig lam advKeys hadv honestCert.1 advSig hsig⟩

/-! ### JWK Ledger Adjacent-Entry Timestamp Verification (`main.tex:451-469`) -/

/-- A single entry in the JWK Ledger recording the IdP verification key set valid starting at
`timestamp` (`main.tex:458-468`). -/
@[ext] structure JWKLedgerEntry (Time KeySet : Type) where
  /-- Timestamp when the key-set update was recorded. -/
  timestamp : Time
  /-- The IdP's JWK verification key set active from `timestamp` onward. -/
  keySet : KeySet

/-- A JWK Ledger is an append-only log of timestamped IdP key-set updates (`main.tex:451-468`). -/
@[ext] structure JWKLedger (Time KeySet : Type) where
  /-- Chronological sequence of logged key-set updates. -/
  entries : List (JWKLedgerEntry Time KeySet)

namespace JWKLedger

variable {Time KeySet : Type}

/-- The ledger entries have strictly increasing timestamps (`t₀ < t₁ < ...`). -/
def StrictlyIncreasing [LinearOrder Time] (L : JWKLedger Time KeySet) : Prop :=
  L.entries.Pairwise (fun a b => a.timestamp < b.timestamp)

/-- Index-level characterization of `StrictlyIncreasing`. -/
theorem strictlyIncreasing_iff_getElem [LinearOrder Time] (L : JWKLedger Time KeySet) :
    L.StrictlyIncreasing ↔
      ∀ (i j : ℕ) (hi : i < L.entries.length) (hj : j < L.entries.length),
        i < j → L.entries[i].timestamp < L.entries[j].timestamp :=
  List.pairwise_iff_getElem

/-- Monotonicity of timestamps along a strictly increasing ledger. -/
theorem timestamp_le_of_le [LinearOrder Time] {L : JWKLedger Time KeySet}
    (hinc : L.StrictlyIncreasing) {i j : ℕ} (hi : i < L.entries.length)
    (hj : j < L.entries.length) (hij : i ≤ j) :
    L.entries[i].timestamp ≤ L.entries[j].timestamp := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt ((strictlyIncreasing_iff_getElem L).mp hinc i j hi hj hlt)

/-- Half-open adjacent-entry timestamp bracketing (`main.tex:466-468`): entries at adjacent indices
`i` and `i + 1` satisfy `t_i ≤ t < t_{i+1}`, naming entry `i` as the active key set at `t`. -/
def AdjacentBracket [LinearOrder Time] (L : JWKLedger Time KeySet) (i : ℕ) (t : Time) : Prop :=
  ∃ h : i + 1 < L.entries.length,
    L.entries[i].timestamp ≤ t ∧ t < L.entries[i + 1].timestamp

/-- Characterization of `AdjacentBracket`. -/
theorem adjacentBracket_iff [LinearOrder Time] (L : JWKLedger Time KeySet) (i : ℕ) (t : Time) :
    L.AdjacentBracket i t ↔
      ∃ h : i + 1 < L.entries.length,
        L.entries[i].timestamp ≤ t ∧ t < L.entries[i + 1].timestamp :=
  Iff.rfl

/-- Closed adjacent-entry timestamp bracketing (`t_i ≤ t ≤ t_{i+1}`), directly modeling
non-strict "precedes / follows" comparison (`main.tex:467`). -/
def ClosedAdjacentBracket [LinearOrder Time] (L : JWKLedger Time KeySet) (i : ℕ) (t : Time) :
    Prop :=
  ∃ h : i + 1 < L.entries.length,
    L.entries[i].timestamp ≤ t ∧ t ≤ L.entries[i + 1].timestamp

/-- **Uniqueness of JWK Ledger adjacent-entry resolution** (`main.tex:466-468`): on a strictly
increasing ledger, at most one adjacent pair `(i, i + 1)` brackets a query timestamp `t` via
`t_i ≤ t < t_{i+1}`, so the resolved key set is uniquely determined. -/
theorem jwkLedger_adjacentBracket_unique [LinearOrder Time] {L : JWKLedger Time KeySet}
    (hinc : L.StrictlyIncreasing) {i j : ℕ} {t : Time}
    (hi : L.AdjacentBracket i t) (hj : L.AdjacentBracket j t) :
    i = j := by
  obtain ⟨hiLen, hiLo, hiHi⟩ := hi
  obtain ⟨hjLen, hjLo, hjHi⟩ := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : L.entries[i + 1].timestamp ≤ L.entries[j].timestamp :=
      timestamp_le_of_le hinc hiLen (by omega) (by omega)
    exact not_lt_of_ge (hstep.trans hjLo) hiHi
  · have hstep : L.entries[j + 1].timestamp ≤ L.entries[i].timestamp :=
      timestamp_le_of_le hinc hjLen (by omega) (by omega)
    exact not_lt_of_ge (hstep.trans hiLo) hjHi

/-- **Exact latest-entry characterization**: if `(i, i + 1)` brackets `t` (`t_i ≤ t < t_{i+1}`)
in a strictly increasing ledger, then `i` is the exact latest entry with timestamp `≤ t`: for
every index `k < L.entries.length`, `entries[k].timestamp ≤ t ↔ k ≤ i`. -/
theorem jwkLedger_adjacentBracket_is_latest [LinearOrder Time] {L : JWKLedger Time KeySet}
    (hinc : L.StrictlyIncreasing) {i : ℕ} {t : Time} (hi : L.AdjacentBracket i t)
    {k : ℕ} (hk : k < L.entries.length) :
    L.entries[k].timestamp ≤ t ↔ k ≤ i := by
  obtain ⟨hiLen, hiLo, hiHi⟩ := hi
  constructor
  · intro hkt
    by_contra hgt
    have hstep : L.entries[i + 1].timestamp ≤ L.entries[k].timestamp :=
      timestamp_le_of_le hinc hiLen hk (by omega)
    exact not_lt_of_ge (hstep.trans hkt) hiHi
  · intro hki
    exact (timestamp_le_of_le hinc hk (by omega) hki).trans hiLo

/-- **Closed-bracket boundary characterization** (`main.tex:467`): under non-strict inequalities
`t_i ≤ t ≤ t_{i+1}`, any two bracketing indices `i, j` on a strictly increasing ledger either
coincide or meet at an exact key-rotation boundary timestamp (`j = i + 1` with `t = t_{i+1}`, or
`i = j + 1` with `t = t_i`). -/
theorem jwkLedger_closedBracket_cases [LinearOrder Time] {L : JWKLedger Time KeySet}
    (hinc : L.StrictlyIncreasing) {i j : ℕ} {t : Time}
    (hi : L.ClosedAdjacentBracket i t) (hj : L.ClosedAdjacentBracket j t) :
    i = j ∨ (∃ h : i + 1 < L.entries.length, j = i + 1 ∧ t = L.entries[i + 1].timestamp) ∨
      (∃ h : j + 1 < L.entries.length, i = j + 1 ∧ t = L.entries[j + 1].timestamp) := by
  obtain ⟨hiLen, hiLo, hiHi⟩ := hi
  obtain ⟨hjLen, hjLo, hjHi⟩ := hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_cases hsucc : j = i + 1
    · right; left
      refine ⟨hiLen, hsucc, le_antisymm hiHi ?_⟩
      simpa [hsucc] using hjLo
    · exfalso
      have hstrict : L.entries[i + 1].timestamp < L.entries[j].timestamp :=
        (strictlyIncreasing_iff_getElem L).mp hinc (i + 1) j hiLen (by omega) (by omega)
      exact not_lt_of_ge (hiHi.trans' hjLo) hstrict
  · left; rfl
  · by_cases hsucc : i = j + 1
    · right; right
      refine ⟨hjLen, hsucc, le_antisymm hjHi ?_⟩
      simpa [hsucc] using hiLo
    · exfalso
      have hstrict : L.entries[j + 1].timestamp < L.entries[i].timestamp :=
        (strictlyIncreasing_iff_getElem L).mp hinc (j + 1) i hjLen (by omega) (by omega)
      exact not_lt_of_ge (hjHi.trans' hiLo) hstrict

/-- **Transparency-log prefix consistency** (`main.tex:295, 462-468`): if `L₁.entries` is a prefix
of `L₂.entries`, any valid adjacent bracket `(i, i + 1)` in `L₁` remains a valid adjacent
bracket in `L₂` and resolves to the exact same key set. -/
theorem jwkLedger_prefix_preserves_bracket [LinearOrder Time] {L₁ L₂ : JWKLedger Time KeySet}
    (hpre : L₁.entries <+: L₂.entries) {i : ℕ} {t : Time} (hbr : L₁.AdjacentBracket i t) :
    L₂.AdjacentBracket i t ∧
      ∀ (h₁ : i < L₁.entries.length) (h₂ : i < L₂.entries.length),
        L₂.entries[i].keySet = L₁.entries[i].keySet := by
  obtain ⟨tail, htail⟩ := hpre
  obtain ⟨hiLen, hiLo, hiHi⟩ := hbr
  have hiLen2 : i + 1 < L₂.entries.length := by
    rw [← htail, List.length_append]
    omega
  have hget (k : ℕ) (hk₁ : k < L₁.entries.length) (hk₂ : k < L₂.entries.length) :
      L₂.entries[k] = L₁.entries[k] := by
    simp only [← htail, List.getElem_append_left hk₁]
  refine ⟨⟨hiLen2, ?_, ?_⟩,
    fun h₁ h₂ => congrArg JWKLedgerEntry.keySet (hget i h₁ h₂)⟩
  · rw [hget i (by omega) (by omega)]
    exact hiLo
  · rw [hget (i + 1) hiLen hiLen2]
    exact hiHi

end JWKLedger

end Papers.arxiv_2307_08201
