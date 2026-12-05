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

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Papers.arxiv_2307_08201.GuillouQuisquater
public import Papers.arxiv_2307_08201.Models
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.Sum
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Guillou–Quisquater Proof-of-Authentication CA Construction and Security Proofs

This module formalizes the core cryptographic construction and security theorems of Zachary
Newman, *Reducing Trust in Automated Certificate Authorities via Proofs-of-Authentication*
(`arXiv:2307.08201`, Section 4 `main.tex:362-482` and Appendix A `main.tex:667-788`).

An OIDC identity provider signs JWT header+body payloads with RSA keys (`RSADesc`). The
automated CA embeds the unsigned JWT header+body together with a `k`-fold parallel
Fiat–Shamir Guillou–Quisquater (GQ) proof of knowledge of the RSA signature in the X.509
certificate extensions (`1.3.9901` and `1.3.9902`).

## Main definitions

* `Papers.arxiv_2307_08201.OIDCRSAInstance`, `Papers.arxiv_2307_08201.oidcRSAIssue`,
  `Papers.arxiv_2307_08201.oidcRSAVerify`, `Papers.arxiv_2307_08201.oidcRSAForgeGame`,
  `Papers.arxiv_2307_08201.oidcRSATargetForgeGame`: RSA-signed OIDC token model.
* `Papers.arxiv_2307_08201.GQProof`, `Papers.arxiv_2307_08201.gqProofVerifyNat`,
  `Papers.arxiv_2307_08201.gqParallelExtractNat`: natural-number carrier for `k`-fold parallel
  GQ proofs and Bézout extraction across randomized RSA moduli.
* `Papers.arxiv_2307_08201.GQCAInstance`, `Papers.arxiv_2307_08201.gqCAIssue`,
  `Papers.arxiv_2307_08201.gqCAVerify`: the Fiat–Shamir GQ proof-of-authentication CA in the
  random-oracle model.
* `Papers.arxiv_2307_08201.gqCompletenessGame`,
  `Papers.arxiv_2307_08201.gqUnforgeabilityGame`,
  `Papers.arxiv_2307_08201.gqReplayGame`, `Papers.arxiv_2307_08201.gqAdaptiveReplayGame`:
  random-oracle counterparts of the Appendix A security games (`main.tex:711-766`).
* `Papers.arxiv_2307_08201.gqUnforgeExtractor`, `Papers.arxiv_2307_08201.gqReplaySimulator`,
  `Papers.arxiv_2307_08201.gqAdaptiveReplaySimulator`: explicit security reductions.

## Main results

* `Papers.arxiv_2307_08201.oidcRSAIssue_correct`: honestly issued RSA OIDC tokens always verify.
* `Papers.arxiv_2307_08201.gqCA_complete`: **Completeness** (`main.tex:711-726, 770`).
* `Papers.arxiv_2307_08201.gqCA_unforgeability_le` and
  `Papers.arxiv_2307_08201.gqCA_unforgeable_asymptotic`: **Unforgeability** via the
  Bellare–Neven forking lemma and GQ special soundness (`main.tex:729-747, 772-776`).
* `Papers.arxiv_2307_08201.gqCA_replay_eq_oidcTargetForge`,
  `Papers.arxiv_2307_08201.gqCA_adaptiveReplay_le`, and
  `Papers.arxiv_2307_08201.gqCA_replayProtected_asymptotic`: **Replay protection** via GQ
  perfect special HVZK (`main.tex:749-766, 778-787`).
-/

public section

namespace Papers.arxiv_2307_08201

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Crypto.Protocols.ROMSignature Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### RSA-based OIDC token scheme (`main.tex:413-419, 673-698`) -/

/-- A single-parameter RSA-based OpenID Connect (OIDC) token scheme with fixed prime RSA exponent
`e` and randomized `RSADesc` key generation (`main.tex:413-419, 673-698`). -/
structure OIDCRSAInstance (Id Body : Type) (e : ℕ) where
  /-- Primality of the public RSA exponent `e` (e.g. `e = 65537`). -/
  ePrime : e.Prime
  /-- Randomized RSA key generator for the identity provider. -/
  keyGen : PMF RSADesc
  /-- Every generated RSA key uses public exponent `e`. -/
  keyGen_e : ∀ desc ∈ keyGen.support, desc.e = e
  /-- Distribution of unsigned JWT headers+bodies issued for an identity `id`. -/
  issueBody : Id → PMF Body
  /-- Deterministic OIDC token-body validation predicate (checking claims such as `sub`, `aud`,
  validity window, etc., without checking the signature; `main.tex:439, 477`). -/
  validBody : Body → Id → Bool
  /-- Every honestly generated unsigned JWT body passes `validBody`. -/
  issueBody_valid : ∀ id, ∀ body ∈ (issueBody id).support, validBody body id = true
  /-- Deterministic RSA message digest mapping a public key and JWT header+body into
  `(ZMod pk.N)ˣ` (representing the padded RSA-SHA256 hash). -/
  msgDigest : (pk : RSAPublicKey) → Body → (ZMod pk.N)ˣ

/-- An RSA-signed OIDC token consists of an unsigned JWT header+body and a canonical RSA
signature residue `σ : ℕ` (`main.tex:413-415`). -/
abbrev OIDCRSAToken (Body : Type) : Type := Body × ℕ

/-- Honest OIDC token issuance (`OIDC.Issue`): draw an unsigned JWT body for `id` and sign its
RSA digest using the trapdoor exponent `desc.d`. -/
noncomputable def oidcRSAIssue {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (desc : RSADesc) (id : Id) :
    PMF (OIDCRSAToken Body) :=
  (oidc.issueBody id).map fun body =>
    let y : (ZMod desc.modulus)ˣ := oidc.msgDigest desc.publicKey body
    let σ : (ZMod desc.modulus)ˣ := y ^ desc.d
    (body, (σ : ZMod desc.modulus).val)

/-- Deterministic OIDC token verification (`OIDC.Verify`): verify the JWT body for `id`, check
that `σ` is a canonical unit modulo `pk.N`, and check `σ ^ pk.e = msgDigest pk body`. -/
def oidcRSAVerify {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (pk : RSAPublicKey)
    (tok : OIDCRSAToken Body) (id : Id) : Bool :=
  oidc.validBody tok.1 id &&
    decide (tok.2 < pk.N) &&
    decide (Nat.Coprime tok.2 pk.N) &&
    decide (((tok.2 : ZMod pk.N) ^ pk.e) = (oidc.msgDigest pk tok.1 : ZMod pk.N))

/-- **Correctness of RSA-signed OIDC tokens**: every honestly issued OIDC token passes
`oidcRSAVerify`. -/
theorem oidcRSAIssue_correct {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) {desc : RSADesc} {id : Id} {tok : OIDCRSAToken Body}
    (htok : tok ∈ (oidcRSAIssue oidc desc id).support) :
    oidcRSAVerify oidc desc.publicKey tok id = true := by
  simp only [oidcRSAIssue, PMF.mem_support_map_iff] at htok
  obtain ⟨body, hbody, rfl⟩ := htok
  set y : (ZMod desc.modulus)ˣ := oidc.msgDigest desc.publicKey body
  set σ : (ZMod desc.modulus)ˣ := y ^ desc.d
  have hvalid : oidc.validBody body id = true := oidc.issueBody_valid id body hbody
  have hlt : (σ : ZMod desc.modulus).val < desc.modulus := ZMod.val_lt _
  have hcop : Nat.Coprime (σ : ZMod desc.modulus).val desc.modulus := by
    have hu : IsUnit (((σ : ZMod desc.modulus).val : ZMod desc.modulus)) := by
      simpa only [ZMod.natCast_zmod_val] using σ.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hpow : (((σ : ZMod desc.modulus).val : ZMod desc.modulus) ^ desc.e) =
      (y : ZMod desc.modulus) := by
    rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val ((gqRelation_iff _ _ _ _).mp (gqRelation_rsaTrapdoor desc y))
  rw [oidcRSAVerify, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨⟨hvalid, decide_eq_true hlt⟩, decide_eq_true hcop⟩, decide_eq_true hpow⟩

/-- `oidcRSAVerify` rejects any token whose signature residue is not coprime to `pk.N`. -/
theorem oidcRSAVerify_eq_false_of_not_coprime {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (pk : RSAPublicKey)
    (tok : OIDCRSAToken Body) (id : Id) (hncop : ¬ Nat.Coprime tok.2 pk.N) :
    oidcRSAVerify oidc pk tok id = false := by
  simp only [oidcRSAVerify, decide_eq_false hncop, Bool.and_false, Bool.false_and]

/-- Existential OIDC forgery game for an `OIDCRSAInstance`: given `pk_idp`, the adversary outputs
`(id, tok)` and wins if `oidcRSAVerify pk_idp tok id = true`. -/
noncomputable def oidcRSAForgeGame {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e)
    (B : RSAPublicKey → PMF (Id × OIDCRSAToken Body)) : Game := do
  let desc ← oidc.keyGen
  let out ← B desc.publicKey
  return oidcRSAVerify oidc desc.publicKey out.2 out.1

/-- If every output of `B` on keys in `oidc.keyGen.support` fails `oidcRSAVerify`, then
`oidcRSAForgeGame` has success probability `0`. -/
theorem oidcRSAForgeGame_succProbability_eq_zero {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e)
    (B : RSAPublicKey → PMF (Id × OIDCRSAToken Body))
    (hfail : ∀ desc ∈ oidc.keyGen.support, ∀ out ∈ (B desc.publicKey).support,
      oidcRSAVerify oidc desc.publicKey out.2 out.1 = false) :
    Game.succProbability (oidcRSAForgeGame oidc B) = 0 := by
  have h0 : oidcRSAForgeGame oidc B true = 0 := by
    by_contra hne
    change true ∈ (oidcRSAForgeGame oidc B).support at hne
    simp only [oidcRSAForgeGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hne
    obtain ⟨desc, hdesc, out, hout, htrue⟩ := hne
    exact Bool.noConfusion ((hfail desc hdesc out hout).symm.trans htrue.symm)
  simp [Game.succProbability, h0]

/-- Targeted OIDC forgery game for a fixed identity `id`: given `pk_idp`, the adversary outputs
`tok` and wins if `oidcRSAVerify pk_idp tok id = true`. -/
noncomputable def oidcRSATargetForgeGame {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (id : Id)
    (B : RSAPublicKey → PMF (OIDCRSAToken Body)) : Game := do
  let desc ← oidc.keyGen
  let tok ← B desc.publicKey
  return oidcRSAVerify oidc desc.publicKey tok id

/-- If every output of `B` on keys in `oidc.keyGen.support` fails `oidcRSAVerify` for `id`, then
`oidcRSATargetForgeGame` has success probability `0`. -/
theorem oidcRSATargetForgeGame_succProbability_eq_zero {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (id : Id)
    (B : RSAPublicKey → PMF (OIDCRSAToken Body))
    (hfail : ∀ desc ∈ oidc.keyGen.support, ∀ tok ∈ (B desc.publicKey).support,
      oidcRSAVerify oidc desc.publicKey tok id = false) :
    Game.succProbability (oidcRSATargetForgeGame oidc id B) = 0 := by
  have h0 : oidcRSATargetForgeGame oidc id B true = 0 := by
    by_contra hne
    change true ∈ (oidcRSATargetForgeGame oidc id B).support at hne
    simp only [oidcRSATargetForgeGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hne
    obtain ⟨desc, hdesc, tok, htok, htrue⟩ := hne
    exact Bool.noConfusion ((hfail desc hdesc tok htok).symm.trans htrue.symm)
  simp [Game.succProbability, h0]

/-- Targeted RSA OIDC forgery reduces directly to existential RSA OIDC forgery with identical
game distribution. -/
theorem oidcRSATargetForgeGame_eq_forgeGame {Id Body : Type} {e : ℕ}
    (oidc : OIDCRSAInstance Id Body e) (id : Id)
    (B : RSAPublicKey → PMF (OIDCRSAToken Body)) :
    oidcRSATargetForgeGame oidc id B =
      oidcRSAForgeGame oidc (fun pk => (B pk).map fun tok => (id, tok)) := by
  simp only [oidcRSATargetForgeGame, oidcRSAForgeGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map]
  rfl

/-! ### Natural-number `k`-fold parallel GQ proof carrier and extraction -/

/-- A `k`-fold parallel GQ proof `(t, z)` encoded as tuples of canonical residues modulo `N`,
independent of the RSA modulus `N` as a type (`main.tex:419-422, 443`). -/
abbrev GQProof (k : ℕ) : Type := (Fin k → ℕ) × (Fin k → ℕ)

/-- Deterministic verification of a `k`-fold parallel GQ proof `(t, z)` against RSA modulus `N`,
exponent `e`, target digest `y : (ZMod N)ˣ`, and challenge tuple `c : Fin k → Fin e`. -/
def gqProofVerifyNat (N e k : ℕ) (y : (ZMod N)ˣ) (t : Fin k → ℕ)
    (c : Fin k → Fin e) (z : Fin k → ℕ) : Bool :=
  (List.finRange k).all fun j =>
    decide (t j < N) && decide (Nat.Coprime (t j) N) &&
    decide (z j < N) && decide (Nat.Coprime (z j) N) &&
    decide (((z j : ZMod N) ^ e) = (t j : ZMod N) * (y : ZMod N) ^ (c j : ℕ))

/-- Canonical extraction of an RSA signature residue from two accepting `k`-fold parallel GQ
proofs sharing commitment tuple `t` with distinct challenge tuples `c ≠ c'`. -/
def gqParallelExtractNat (N e k : ℕ) (y : (ZMod N)ˣ)
    (c : Fin k → Fin e) (z : Fin k → ℕ) (c' : Fin k → Fin e) (z' : Fin k → ℕ) : ℕ :=
  match (List.finRange k).find? (fun j => c j != c' j) with
  | some j => gqExtractNat N e (y : ZMod N).val (c j).val (z j) (c' j).val (z' j)
  | none => 0

/-- Helper lifting a canonical residue `u < N` coprime to `N` to `(ZMod N)ˣ`. -/
private theorem val_unitOfCoprime_eq {N u : ℕ} (hlt : u < N) (hcop : Nat.Coprime u N) :
    ((ZMod.unitOfCoprime u hcop : (ZMod N)ˣ) : ZMod N).val = u := by
  have _ : NeZero N := ⟨by omega⟩
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Lifting the canonical residue `(u : ZMod N).val` of a unit `u : (ZMod N)ˣ` recovers `u`. -/
private theorem unitOfCoprime_val_eq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    (if h : Nat.Coprime (u : ZMod N).val N then
      ZMod.unitOfCoprime (u : ZMod N).val h else 1) = u := by
  have hcop : Nat.Coprime (u : ZMod N).val N := by
    have hu : IsUnit (((u : ZMod N).val : ZMod N)) := by
      simpa only [ZMod.natCast_zmod_val] using u.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  rw [dite_eq_left_of_eq_true (eq_true hcop)]
  apply Units.ext
  simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Soundness of `gqParallelExtractNat`: given two accepting `k`-fold parallel GQ transcripts
sharing commitment `t` with distinct challenges `c ≠ c'` for prime `e`, the extracted integer
`σ = gqParallelExtractNat N e k y c z c' z'` is a canonical unit modulo `N` satisfying
`(σ : ZMod N) ^ e = y`. -/
theorem gqParallelExtractNat_sound {N e k : ℕ} [NeZero N] (he : e.Prime)
    {y : (ZMod N)ˣ} {t : Fin k → ℕ} {c c' : Fin k → Fin e} {z z' : Fin k → ℕ}
    (hne : c ≠ c')
    (h1 : gqProofVerifyNat N e k y t c z = true)
    (h2 : gqProofVerifyNat N e k y t c' z' = true) :
    let σ := gqParallelExtractNat N e k y c z c' z'
    σ < N ∧ Nat.Coprime σ N ∧ ((σ : ZMod N) ^ e) = (y : ZMod N) := by
  unfold gqParallelExtractNat
  cases hfind : (List.finRange k).find? (fun j => c j != c' j) with
  | none =>
    exact absurd
      (funext fun j => by simpa using List.find?_eq_none.mp hfind j (List.mem_finRange j)) hne
  | some j =>
    have hcj : c j ≠ c' j := by simpa using List.find?_some hfind
    simp only [gqProofVerifyNat, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
      decide_eq_true_eq, forall_const] at h1 h2
    obtain ⟨⟨⟨⟨htlt, htcop⟩, hzlt⟩, hzcop⟩, hzeq⟩ := h1 j
    obtain ⟨⟨⟨⟨_, _⟩, hz'lt⟩, hz'cop⟩, hz'eq⟩ := h2 j
    let tU : (ZMod N)ˣ := ZMod.unitOfCoprime (t j) htcop
    let zU : (ZMod N)ˣ := ZMod.unitOfCoprime (z j) hzcop
    let zU' : (ZMod N)ˣ := ZMod.unitOfCoprime (z' j) hz'cop
    have hacc1 : (gqSigma N e).Accepts y tU (c j) zU := by
      rw [gqSigma_accepts_iff]
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_mul, tU, zU, ZMod.coe_unitOfCoprime]
        using hzeq
    have hacc2 : (gqSigma N e).Accepts y tU (c' j) zU' := by
      rw [gqSigma_accepts_iff]
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_mul, tU, zU', ZMod.coe_unitOfCoprime]
        using hz'eq
    have hrel := gqSigma_specialSoundness he y tU (c j) zU (c' j) zU' hcj hacc1 hacc2
    rw [gqRelation_iff] at hrel
    set σU : (ZMod N)ˣ := gqExtract N e y tU (c j) zU (c' j) zU'
    have heqNat : gqExtractNat N e (y : ZMod N).val (c j).val (z j) (c' j).val (z' j) =
        (σU : ZMod N).val := by
      have hzval : (zU : ZMod N).val = z j := val_unitOfCoprime_eq hzlt hzcop
      have hz'val : (zU' : ZMod N).val = z' j := val_unitOfCoprime_eq hz'lt hz'cop
      rw [← hzval, ← hz'val]
      exact gqExtractNat_eq_gqExtract_val y tU (c j) zU (c' j) zU'
    dsimp only
    rw [heqNat]
    refine ⟨ZMod.val_lt _, ?_, ?_⟩
    · have hu : IsUnit (((σU : ZMod N).val : ZMod N)) := by
        simpa only [ZMod.natCast_zmod_val] using σU.isUnit
      exact (ZMod.isUnit_iff_coprime _ _).mp hu
    · rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val]
      exact congrArg Units.val hrel

/-- Honest `gqParallel` transcripts encoded as canonical residues pass `gqProofVerifyNat`. -/
theorem gqProofVerifyNat_of_accepts {N e k : ℕ} [NeZero N] {y : (ZMod N)ˣ}
    {t : Fin k → (ZMod N)ˣ} {c : Fin k → Fin e} {z : Fin k → (ZMod N)ˣ}
    (hacc : (gqParallel N e k).Accepts y t c z) :
    gqProofVerifyNat N e k y (fun j => (t j : ZMod N).val) c (fun j => (z j : ZMod N).val) =
      true := by
  rw [parallelRepetition_accepts_iff] at hacc
  simp only [gqProofVerifyNat, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, forall_const]
  intro j
  have hj := (gqSigma_accepts_iff.mp (hacc j))
  have htcop : Nat.Coprime (t j : ZMod N).val N := by
    have hu : IsUnit (((t j : ZMod N).val : ZMod N)) := by
      simpa only [ZMod.natCast_zmod_val] using (t j).isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hzcop : Nat.Coprime (z j : ZMod N).val N := by
    have hu : IsUnit (((z j : ZMod N).val : ZMod N)) := by
      simpa only [ZMod.natCast_zmod_val] using (z j).isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  refine ⟨⟨⟨⟨ZMod.val_lt _, htcop⟩, ZMod.val_lt _⟩, hzcop⟩, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  exact congrArg Units.val hj

/-! ### Automated OIDC CA with `k`-fold Parallel Fiat–Shamir GQ Proofs (`main.tex:429-482`) -/

/-- Certificate emitted by the GQ Proof-of-Authentication CA (`main.tex:441-445`):
the unsigned JWT header+body (extension `1.3.9901`), the `k`-fold parallel GQ proof of knowledge
of the RSA signature (extension `1.3.9902`), and the CA's own certificate signature/SCT. -/
abbrev GQCACert (Body CASig : Type) (k : ℕ) : Type := Body × GQProof k × CASig

/-- A complete single-parameter instantiation of the automated OIDC CA with `k`-fold parallel
Fiat–Shamir Guillou–Quisquater proofs-of-authentication (`main.tex:419-482`). -/
structure GQCAInstance (Id Body SkCA PkCA CASig Query : Type) (e k : ℕ) where
  /-- Underlying RSA-signed OIDC token scheme. -/
  oidc : OIDCRSAInstance Id Body e
  /-- Randomized CA key generator `CA.Generate`. -/
  caKeyGen : PMF (SkCA × PkCA)
  /-- Randomized CA certificate signing algorithm (signing `(body, π)`). -/
  caSign : SkCA → (Body × GQProof k) → PMF CASig
  /-- Deterministic CA certificate signature verification algorithm. -/
  caVerify : PkCA → (Body × GQProof k) → CASig → Bool
  /-- Correctness of the CA's certificate signing algorithm. -/
  caSig_correct : ∀ keys ∈ caKeyGen.support, ∀ msg, ∀ sig ∈ (caSign keys.1 msg).support,
    caVerify keys.2 msg sig = true
  /-- Injective Fiat–Shamir hash domain embedding `(body, t) ↪ Query`, binding the JWT
  header+body and the GQ commitment tuple `t` into the random-oracle query. -/
  hashPoint : (Body × (Fin k → ℕ)) ↪ Query

section Protocol

variable {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query] {e k : ℕ}
variable (inst : GQCAInstance Id Body SkCA PkCA CASig Query e k)

/-- Challenge space `Fin k → Fin e` for `k`-fold parallel GQ proofs. -/
abbrev GQChallenge (e k : ℕ) : Type := Fin k → Fin e

/-- Nonemptiness of the challenge space `Fin k → Fin e` from primality of `e`. -/
theorem nonempty_gqChallenge (he : e.Prime) : Nonempty (GQChallenge e k) :=
  ⟨fun _ => ⟨0, he.pos⟩⟩

/-- Random-oracle CA certificate issuance (`CA.Issue`, `main.tex:436-446`):
given `(sk_ca, pk_idp, (body, σ))` with `σ` a unit residue modulo `pk_idp.N`, commit `k` times
in `(ZMod pk_idp.N)ˣ`, query the lazy random oracle at `hashPoint (body, t)` for the challenge
tuple `c`, compute the GQ response `z`, and sign `(body, (t, z))` with `sk_ca`. -/
noncomputable def gqCAIssue (skCA : SkCA) (desc : RSADesc) (tok : OIDCRSAToken Body)
    (cache : List (Query × GQChallenge e k)) :
    PMF (GQCACert Body CASig k × List (Query × GQChallenge e k)) :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  let y : (ZMod desc.modulus)ˣ := inst.oidc.msgDigest desc.publicKey tok.1
  let σU : (ZMod desc.modulus)ˣ :=
    if hcop : Nat.Coprime tok.2 desc.modulus then ZMod.unitOfCoprime tok.2 hcop else 1
  do
    let ts ← (gqParallel desc.modulus e k).commit σU y
    let tNat : Fin k → ℕ := fun j => (ts.1 j : ZMod desc.modulus).val
    let roRes ← oracle (GQChallenge e k) (inst.hashPoint (tok.1, tNat)) cache
    let zU := (gqParallel desc.modulus e k).respond σU y ts.2 roRes.1
    let zNat : Fin k → ℕ := fun j => (zU j : ZMod desc.modulus).val
    let caSig ← inst.caSign skCA (tok.1, (tNat, zNat))
    return ((tok.1, (tNat, zNat), caSig), roRes.2)

/-- Random-oracle CA certificate verification (`CA.Verify`, `main.tex:470-481`):
check the CA signature, validate the embedded JWT header+body for subject `id`, verify the IdP
public exponent matches `e`, query the random oracle at `hashPoint (body, t)`, and check the
`k`-fold parallel GQ verification equation. -/
noncomputable def gqCAVerify (pkCA : PkCA) (pkIdP : RSAPublicKey)
    (cert : GQCACert Body CASig k) (id : Id)
    (cache : List (Query × GQChallenge e k)) :
    PMF (Bool × List (Query × GQChallenge e k)) :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  let (body, (tNat, zNat), caSig) := cert
  (oracle (GQChallenge e k) (inst.hashPoint (body, tNat)) cache).map fun roRes =>
    let ok :=
      inst.caVerify pkCA (body, (tNat, zNat)) caSig &&
      inst.oidc.validBody body id &&
      decide (pkIdP.e = e) &&
      gqProofVerifyNat pkIdP.N e k (inst.oidc.msgDigest pkIdP body) tNat roRes.1 zNat
    (ok, roRes.2)

/-! ### Theorem 1: Completeness (`main.tex:711-726, 770`) -/

/-- Any certificate issued by `gqCAIssue` using a CA keypair from `inst.caKeyGen.support` carries
a CA signature accepted by `inst.caVerify`. -/
theorem gqCAIssue_caVerify_eq_true {caKeys : SkCA × PkCA} (hca : caKeys ∈ inst.caKeyGen.support)
    {desc : RSADesc} {tok : OIDCRSAToken Body} {cache : List (Query × GQChallenge e k)}
    {issued : GQCACert Body CASig k × List (Query × GQChallenge e k)}
    (hissued : issued ∈ (gqCAIssue inst caKeys.1 desc tok cache).support) :
    inst.caVerify caKeys.2 (issued.1.1, issued.1.2.1) issued.1.2.2 = true := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  simp only [gqCAIssue, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hissued
  obtain ⟨_, _, _, _, caSig, hcaSig, hEq⟩ := hissued
  subst hEq
  exact inst.caSig_correct caKeys hca _ caSig hcaSig

/-- Any certificate issued from an honest `oidcRSAIssue` token embeds a JWT body drawn from
`inst.oidc.issueBody id`. -/
theorem gqCAIssue_body_mem_issueBody {desc : RSADesc} {skCA : SkCA} {id : Id}
    {tok : OIDCRSAToken Body} {cache : List (Query × GQChallenge e k)}
    {issued : GQCACert Body CASig k × List (Query × GQChallenge e k)}
    (htok : tok ∈ (oidcRSAIssue inst.oidc desc id).support)
    (hissued : issued ∈ (gqCAIssue inst skCA desc tok cache).support) :
    issued.1.1 ∈ (inst.oidc.issueBody id).support := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  simp only [oidcRSAIssue, PMF.mem_support_map_iff] at htok
  obtain ⟨body, hbody, rfl⟩ := htok
  simp only [gqCAIssue, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hissued
  obtain ⟨_, _, _, _, _, _, hEq⟩ := hissued
  have hBodyEq : issued.1.1 = body := congrArg (fun p => p.1.1) hEq
  exact hBodyEq ▸ hbody

/-- If `inst.oidc.validBody cert.1 id = false`, then `gqCAVerify` rejects `cert` with probability
`0`. -/
theorem gqCAVerify_eq_false_of_validBody_false (pkCA : PkCA) (pkIdP : RSAPublicKey)
    (cert : GQCACert Body CASig k) (id : Id) (cache : List (Query × GQChallenge e k))
    (hInvalid : inst.oidc.validBody cert.1 id = false) :
    Game.succProbability ((gqCAVerify inst pkCA pkIdP cert id cache).map Prod.fst) = 0 := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  have hfalse : ∀ b ∈ ((gqCAVerify inst pkCA pkIdP cert id cache).map Prod.fst).support,
      b = false := by
    intro b hb
    simp only [gqCAVerify, hInvalid, Bool.and_false, Bool.false_and,
      PMF.mem_support_map_iff] at hb
    obtain ⟨w, ⟨_, _, hw⟩, rfl⟩ := hb
    exact (Prod.mk.inj hw).1.symm
  have h0 : ((gqCAVerify inst pkCA pkIdP cert id cache).map Prod.fst) true = 0 := by
    by_contra hne0
    exact Bool.noConfusion (hfalse true hne0)
  simp [Game.succProbability, h0]

/-- Pointwise soundness of `gqCAVerify` on a certificate whose `(body, π)` was produced by
`gqCAIssue` from an honest RSA OIDC token for any verifier CA `ca₂` sharing `oidc` and
`hashPoint`, provided the CA signature `sig` passes `ca₂.caVerify`. -/
theorem gqCAVerify_eq_true_of_mem_support_issue
    {ca₂ : GQCAInstance Id Body SkCA PkCA CASig Query e k}
    (hSameOidc : ca₂.oidc = inst.oidc) (hSameHash : ca₂.hashPoint = inst.hashPoint)
    {desc : RSADesc} (heEq : desc.e = e) {sk₁ : SkCA} {pk₂ : PkCA} {id : Id}
    {tok : OIDCRSAToken Body} (htok : tok ∈ (oidcRSAIssue inst.oidc desc id).support)
    {issued : GQCACert Body CASig k × List (Query × GQChallenge e k)}
    (hissued : issued ∈ (gqCAIssue inst sk₁ desc tok []).support)
    {sig : CASig} (hsigOk : ca₂.caVerify pk₂ (issued.1.1, issued.1.2.1) sig = true)
    {ver : Bool × List (Query × GQChallenge e k)}
    (hver : ver ∈ (gqCAVerify ca₂ pk₂ desc.publicKey
      (issued.1.1, issued.1.2.1, sig) id issued.2).support) :
    ver.1 = true := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  simp only [oidcRSAIssue, PMF.mem_support_map_iff] at htok
  obtain ⟨body, hbody, rfl⟩ := htok
  simp only [gqCAIssue, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hissued
  obtain ⟨ts, hts, roRes, hro, _, _, hcert⟩ := hissued
  subst hcert
  dsimp only at hts hro hsigOk hver ⊢
  simp only [gqCAVerify, PMF.mem_support_map_iff] at hver
  obtain ⟨roRes₂, hro₂, hok⟩ := hver
  subst hok
  have hvalid : ca₂.oidc.validBody body id = true := by
    rw [hSameOidc]
    exact inst.oidc.issueBody_valid id body hbody
  have hlookup := lookup_of_mem_support_oracle hro
  rw [hSameHash] at hro₂
  change roRes₂ ∈ ((oracle (GQChallenge e k)
    (inst.hashPoint (body, fun j => (ts.1 j : ZMod desc.modulus).val))).run roRes.2).support
    at hro₂
  rw [run_oracle_of_lookup_eq_some hlookup, PMF.mem_support_pure_iff] at hro₂
  have hch : roRes₂.1 = roRes.1 := congrArg Prod.fst hro₂
  set y : (ZMod desc.modulus)ˣ := inst.oidc.msgDigest desc.publicKey body
  set σU : (ZMod desc.modulus)ˣ := y ^ desc.d
  have hσEq := unitOfCoprime_val_eq σU
  have hrel : gqRelation desc.modulus e σU y := by
    rw [← heEq]
    exact gqRelation_rsaTrapdoor desc y
  have hacc : (gqParallel desc.modulus e k).Accepts y ts.1 roRes.1
      ((gqParallel desc.modulus e k).respond σU y ts.2 roRes.1) :=
    (gqParallel_complete desc.modulus e k).accepts_of_mem_support_commit hrel
      (by simpa only [hσEq] using hts) roRes.1
  have hgq : gqProofVerifyNat desc.modulus e k (ca₂.oidc.msgDigest desc.publicKey body)
      (fun j => (ts.1 j : ZMod desc.modulus).val) roRes₂.1
      (fun j => ((gqParallel desc.modulus e k).respond
        (if h : Nat.Coprime (σU : ZMod desc.modulus).val desc.modulus
         then ZMod.unitOfCoprime _ h else 1) y ts.2 roRes.1 j : ZMod desc.modulus).val) = true := by
    rw [hSameOidc, hch, hσEq]
    exact gqProofVerifyNat_of_accepts hacc
  simp only [hsigOk, hvalid, heEq, decide_true, hgq, Bool.and_self]

/-- Random-oracle completeness game (`main.tex:713-726`) for `gqCAIssue` and `gqCAVerify`. -/
noncomputable def gqCompletenessGame (id : Id) : Game := do
  let desc ← inst.oidc.keyGen
  let caKeys ← inst.caKeyGen
  let tok ← oidcRSAIssue inst.oidc desc id
  let issued ← gqCAIssue inst caKeys.1 desc tok []
  let verified ← gqCAVerify inst caKeys.2 desc.publicKey issued.1 id issued.2
  return verified.1

/-- **Completeness of the Guillou–Quisquater Proof-of-Authentication CA**
(`main.tex:711-726, 770`): for every identity `id`, an honestly issued certificate verifies with
probability `1`. -/
theorem gqCA_complete (id : Id) :
    Game.succProbability (gqCompletenessGame inst id) = 1 := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [gqCompletenessGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨desc, hdesc, caKeys, hca, tok, htok, issued, hissued, ver, hver, rfl⟩ := hb
  have hsigOk := gqCAIssue_caVerify_eq_true inst hca hissued
  exact gqCAVerify_eq_true_of_mem_support_issue inst rfl rfl (inst.oidc.keyGen_e desc hdesc)
    htok hissued hsigOk hver

/-! ### Theorem 2: Unforgeability via Forking Lemma (`main.tex:729-747, 772-776`) -/

/-- A random-oracle unforgeability adversary controlling the CA (`main.tex:729-747`):
with explicit coins `Coins`, given `(sk_ca, pk_idp)` and access to the Fiat–Shamir random oracle
`Query → Fin k → Fin e`, it outputs a forged pair `(id, cert)`. -/
structure GQCAUnforgeAdversary (Id Body SkCA CASig Query : Type) (e k : ℕ) where
  /-- Type of the adversary's explicit random coins. -/
  Coins : Type
  /-- Distribution of the adversary's random coins. -/
  coins : PMF Coins
  /-- Oracle program receiving `(sk_ca, pk_idp, coins)` and returning `(id, cert)`. -/
  forge : SkCA → RSAPublicKey → Coins →
    OracleComp (fun _ : Query => GQChallenge e k) (Id × GQCACert Body CASig k)

/-- A `GQCAUnforgeAdversary` is `Qro`-query-bounded when every run makes at most `Qro` random-oracle
queries. -/
def GQCAUnforgeAdversary.QueryBounded
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k) (Qro : ℕ) : Prop :=
  ∀ skCA pkIdP c, IsQueryBounded (A.forge skCA pkIdP c) Qro

omit [DecidableEq Query] in
/-- Characterization of `GQCAUnforgeAdversary.QueryBounded`. -/
theorem GQCAUnforgeAdversary.queryBounded_iff
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k) (Qro : ℕ) :
    A.QueryBounded Qro ↔ ∀ skCA pkIdP c, IsQueryBounded (A.forge skCA pkIdP c) Qro :=
  Iff.rfl

/-- Random-oracle CA unforgeability game (`main.tex:729-747`): sample IdP and CA keys, run `A`
with `sk_ca` and `pk_idp` against the lazy random oracle, and verify the returned `(id, cert)`. -/
noncomputable def gqUnforgeabilityGame
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k) : Game :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  do
    let desc ← inst.oidc.keyGen
    let caKeys ← inst.caKeyGen
    let aCoins ← A.coins
    let runRes ← (interpret (oracle (GQChallenge e k))
      (A.forge caKeys.1 desc.publicKey aCoins)).run []
    let verRes ← gqCAVerify inst caKeys.2 desc.publicKey runRes.1.2 runRes.1.1 runRes.2
    return verRes.1

/-! #### Wiring to `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction` -/

/-- Dummy zero-signing-query signer for `ForkingReduction` (`Req := Empty`). -/
private def zeroQuerySigner :
    ForkingReduction.Signer Empty Empty Query (GQChallenge e k) Empty Unit where
  fallback := ()
  step _ q := Empty.elim q

/-- Candidate message type `(id, body, caSig)` for `ForkingReduction`. -/
private abbrev UnforgeCand (Id Body CASig : Type) : Type := Id × Body × CASig

/-- Reorder `(id, (body, (t, z), caSig))` into `((id, body, caSig), (t, z))` for
`ForkingReduction`. -/
private def reorderCand {Id Body CASig : Type} {k : ℕ}
    (x : Id × GQCACert Body CASig k) : UnforgeCand Id Body CASig × GQProof k :=
  ((x.1, x.2.1, x.2.2.2), x.2.2.1)

/-- Lift a pure random-oracle program into `ForgerSpec Empty Query Empty C`. -/
private def liftRO {α : Type} (prog : OracleComp (fun _ : Query => GQChallenge e k) α) :
    OracleComp (ForgerSpec Empty Query Empty (GQChallenge e k)) α :=
  OracleComp.liftRight (spec₁ := fun _ : Empty => Empty) prog

omit [DecidableEq Query] in
/-- Lifting preserves query bounds under `hashCost`. -/
private theorem isCostBounded_liftRO {α : Type}
    {prog : OracleComp (fun _ : Query => GQChallenge e k) α} {Qro : ℕ}
    (h : IsQueryBounded prog Qro) :
    IsCostBounded (hashCost (M := Empty) (Query := Query)) (liftRO prog) Qro := by
  induction h with
  | pure a n => exact IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    exact IsCostBounded.liftBind (.inr q) (fun a => liftRO (cont a)) n ih

/-- Running `liftRO prog` under `ForkingReduction.gameHandler zeroQuerySigner ()` agrees with
running `prog` under `ROMSignature.oracle`. -/
private theorem run_gameHandler_liftRO {α : Type} [Nonempty (GQChallenge e k)]
    (prog : OracleComp (fun _ : Query => GQChallenge e k) α)
    (cache : List (Query × GQChallenge e k)) :
    (interpret (ForkingReduction.gameHandler
        (zeroQuerySigner (Query := Query) (e := e) (k := k)) ())
      (liftRO prog)).run (cache, []) =
      ((interpret (oracle (GQChallenge e k)) prog).run cache).map
        fun r => (r.1, (r.2, ([] : List Empty))) := by
  have heq : ForkingReduction.gameHandler
        (zeroQuerySigner (Query := Query) (e := e) (k := k)) () =
      OracleComp.sumHandler
        (fun q => ForkingReduction.gameHandler
          (zeroQuerySigner (Query := Query) (e := e) (k := k)) () (.inl q))
        (fun q => ForkingReduction.gameHandler
          (zeroQuerySigner (Query := Query) (e := e) (k := k)) () (.inr q)) := by
    funext q; cases q <;> rfl
  rw [liftRO, heq, OracleComp.interpret_sumHandler_liftRight]
  exact (OracleComp.run_interpret_map_state
    (oracle := oracle (GQChallenge e k))
    (oracle' := fun q => ForkingReduction.gameHandler
      (zeroQuerySigner (Query := Query) (e := e) (k := k)) () (.inr q))
    (represent := fun c => (c, ([] : List Empty)))
    (fun _ _ => rfl) prog cache).symm

/-- The `ForkingReduction.Check` corresponding to `gqCAVerify` for `(pkCA, pkIdP)`. -/
private def unforgeCheck (pkCA : PkCA) (pkIdP : RSAPublicKey) :
    ForkingReduction.Check (UnforgeCand Id Body CASig) (Fin k → ℕ) (GQChallenge e k)
      (Fin k → ℕ) Query Empty where
  point m t := inst.hashPoint (m.2.1, t)
  accepts m t c z :=
    inst.caVerify pkCA (m.2.1, (t, z)) m.2.2 &&
    inst.oidc.validBody m.2.1 m.1 &&
    decide (pkIdP.e = e) &&
    gqProofVerifyNat pkIdP.N e k (inst.oidc.msgDigest pkIdP m.2.1) t c z
  fresh _ _ _ := true

omit [DecidableEq Query] in
/-- `RejectsProgrammed` holds vacuously because there are no signing queries (`Req := Empty`). -/
private theorem unforgeCheck_rejectsProgrammed (pkCA : PkCA) (pkIdP : RSAPublicKey) :
    ForkingReduction.RejectsProgrammed (zeroQuerySigner (Query := Query) (e := e) (k := k))
      (unforgeCheck inst pkCA pkIdP) := by
  intro _ q
  exact Empty.elim q

/-- The explicit forking program for `A` on coins `(pkIdP, (skCA, pkCA), aCoins)`. -/
private def gqUnforgeForkingProgram
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k)
    (s : RSAPublicKey × (SkCA × PkCA) × A.Coins) :
    OracleComp (fun _ : Query => GQChallenge e k)
      (Option ℕ × ForkingReduction.Outcome (UnforgeCand Id Body CASig)
        (Fin k → ℕ) (GQChallenge e k) (Fin k → ℕ)) :=
  let (pkIdP, (skCA, pkCA), aCoins) := s
  ForkingReduction.program (zeroQuerySigner (Query := Query) (e := e) (k := k))
    (unforgeCheck inst pkCA pkIdP)
    (liftRO (reorderCand <$> A.forge skCA pkIdP aCoins)) []

/-- **Explicit OIDC forgery extractor from a CA unforgeability adversary `A`**
(`main.tex:772-776`): given only `pk_idp` (no `sk_idp`!), generate a fresh CA keypair
`(sk_ca, pk_ca) ← caKeyGen`, fork `A` via `Forking.fork`, and extract an RSA signature on the
forged JWT body via `gqParallelExtractNat`. On a failed fork, return `fallback`. -/
noncomputable def gqUnforgeExtractor
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k) (Qro : ℕ)
    (fallback : Id × OIDCRSAToken Body) (pkIdP : RSAPublicKey) :
    PMF (Id × OIDCRSAToken Body) :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  let first : PMF (RSAPublicKey × (SkCA × PkCA) × A.Coins) := do
    let caKeys ← inst.caKeyGen
    let aCoins ← A.coins
    return (pkIdP, caKeys, aCoins)
  (Forking.fork first
    (forkingAlgorithm (Classical.arbitrary (GQChallenge e k)) (Qro + 1)
      (gqUnforgeForkingProgram inst A))).map fun result =>
    match result with
    | none => fallback
    | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
      let id := outcome.message.1
      let body := outcome.message.2.1
      let y := inst.oidc.msgDigest pkIdP body
      let σ := gqParallelExtractNat pkIdP.N e k y
        outcome.challenge outcome.response outcome'.challenge outcome'.response
      (id, (body, σ))

/-- If an unforgeability adversary always returns a fixed certificate `out` whose JWT body fails
`validBody`, then the forking extractor never forks and returns `PMF.pure fallback`. -/
theorem gqUnforgeExtractor_eq_pure_fallback_of_pure_invalid
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k) (Qro : ℕ)
    (fallback : Id × OIDCRSAToken Body) (out : Id × GQCACert Body CASig k)
    (hforge : ∀ sk pk c, A.forge sk pk c = pure out)
    (hinvalid : inst.oidc.validBody out.2.1 out.1 = false)
    (pkIdP : RSAPublicKey) :
    gqUnforgeExtractor inst A Qro fallback pkIdP = PMF.pure fallback := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  have hsupp : ∀ x ∈ (gqUnforgeExtractor inst A Qro fallback pkIdP).support, x = fallback := by
    intro x hx
    simp only [gqUnforgeExtractor, PMF.mem_support_map_iff] at hx
    obtain ⟨res, hres, rfl⟩ := hx
    rcases res with _ | ⟨j, ⟨⟨pos, outcome⟩, qs⟩, ⟨⟨pos', outcome'⟩, qs'⟩⟩
    · rfl
    · exfalso
      obtain ⟨s, -, h, -, -, -, hout, -, hj, -, -, -, -, -⟩ := mem_support_fork hres
      have hprog : gqUnforgeForkingProgram inst A s =
          (fun c => ForkingReduction.verdict (unforgeCheck inst s.2.1.2 s.1)
            (reorderCand out, ⟨[], [], 0, ([] : List Unit)⟩) c (some 0)) <$>
            OracleComp.query (inst.hashPoint (out.2.1, out.2.2.1.1)) := by
        rcases s with ⟨pk, ⟨skCA, pkCA⟩, aCoins⟩
        simp only [gqUnforgeForkingProgram, hforge, map_pure, liftRO, liftRight_pure,
          ForkingReduction.program, interpret_pure, StateT.run_pure, pure_bind,
          ForkingReduction.finish, reorderCand, unforgeCheck, List.lookup_nil]
      rw [hprog, runWithAnswers_map_query] at hout
      have hpos : pos = none := by
        have h1 : pos = (ForkingReduction.verdict (unforgeCheck inst s.2.1.2 s.1)
            (reorderCand out, ⟨[], [], 0, ([] : List Unit)⟩)
            ((List.ofFn h).headD (Classical.arbitrary _)) (some 0)).1 :=
          congrArg (fun p => p.1.1) hout
        simpa only [ForkingReduction.verdict, unforgeCheck, reorderCand, hinvalid,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using h1
      rw [hpos] at hj
      simp [forkNamedPosition] at hj
  ext x
  by_cases hx : x = fallback
  · rw [hx]
    have hsum := (gqUnforgeExtractor inst A Qro fallback pkIdP).tsum_coe
    rw [tsum_eq_single fallback] at hsum
    · simpa only [PMF.pure_apply_self] using hsum
    · intro y hy
      by_contra hne
      exact hy (hsupp y hne)
  · rw [PMF.pure_apply_of_ne _ _ hx]
    by_contra hne
    exact hx (hsupp x hne)

/-- **Concrete Unforgeability Security Bound for the GQ Proof-of-Authentication CA**
(`main.tex:729-747, 772-776`):
for any CA-controlling adversary `A` making at most `Qro` random-oracle queries,
`Pr[CA-Unforge(A)] ≤ (Qro + 1) / e ^ k + √((Qro + 1) * Pr[OIDC-Forge(extractor)])`. -/
theorem gqCA_unforgeability_le
    (A : GQCAUnforgeAdversary Id Body SkCA CASig Query e k)
    {Qro : ℕ} (hA : A.QueryBounded Qro) (fallback : Id × OIDCRSAToken Body) :
    (Game.succProbability (gqUnforgeabilityGame inst A) : ℝ) ≤
      (Qro + 1 : ℕ) / ((e ^ k : ℕ) : ℝ) +
        √((Qro + 1 : ℕ) *
          Game.succProbability
            (oidcRSAForgeGame inst.oidc (gqUnforgeExtractor inst A Qro fallback))) := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  let firstPer (pkIdP : RSAPublicKey) : PMF (RSAPublicKey × (SkCA × PkCA) × A.Coins) := do
    let caKeys ← inst.caKeyGen
    let aCoins ← A.coins
    return (pkIdP, caKeys, aCoins)
  let first : PMF (RSAPublicKey × (SkCA × PkCA) × A.Coins) :=
    inst.oidc.keyGen.bind fun desc => firstPer desc.publicKey
  -- Step 1: Identify `gqUnforgeabilityGame` with the winning probability of the forking program.
  have hgame : gqUnforgeabilityGame inst A true ≤
      first.bind (fun s =>
        ((interpret countingUniform (gqUnforgeForkingProgram inst A s)).run 0).map
          fun ((_, outcome), _) => outcome.won) true + (0 : ℝ≥0∞) := by
    rw [add_zero]
    refine le_of_eq ?_
    refine congrArg (fun p : PMF Bool => p true) ?_
    simp only [gqUnforgeabilityGame, first, firstPer, gqCAVerify, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg inst.oidc.keyGen.bind (funext fun desc =>
      congrArg inst.caKeyGen.bind (funext fun caKeys =>
        congrArg A.coins.bind (funext fun aCoins => ?_)))
    have hmap := ForkingReduction.map_run_program
      (zeroQuerySigner (Query := Query) (e := e) (k := k))
      (unforgeCheck inst caKeys.2 desc.publicKey)
      (liftRO (reorderCand <$> A.forge caKeys.1 desc.publicKey aCoins)) []
    rw [gqUnforgeForkingProgram, hmap]
    have hrun := run_gameHandler_liftRO (Query := Query) (e := e) (k := k)
      (reorderCand <$> A.forge caKeys.1 desc.publicKey aCoins) []
    have hpres :
        (interpret (withSampleList ()
          (ForkingReduction.gameHandler (zeroQuerySigner (Query := Query) (e := e) (k := k))))
          (liftRO (reorderCand <$> A.forge caKeys.1 desc.publicKey aCoins))).run (([], []), []) =
        ((interpret (ForkingReduction.gameHandler
          (zeroQuerySigner (Query := Query) (e := e) (k := k)) ())
          (liftRO (reorderCand <$> A.forge caKeys.1 desc.publicKey aCoins))).run ([], [])).map
          fun r => (r.1, (r.2, [])) := by
      exact (OracleComp.run_interpret_map_state
        (oracle := ForkingReduction.gameHandler
          (zeroQuerySigner (Query := Query) (e := e) (k := k)) ())
        (oracle' := withSampleList ()
          (ForkingReduction.gameHandler (zeroQuerySigner (Query := Query) (e := e) (k := k))))
        (represent := fun st => (st, ([] : List Unit)))
        (fun q st => by
          cases q with
          | inl e0 => exact Empty.elim e0
          | inr q =>
            simp only [withSampleList, ForkingReduction.gameHandler, List.tail_nil,
              PMF.monad_map_eq_map, PMF.map_comp])
        _ ([], [])).symm
    rw [hpres, hrun, PMF.map_comp]
    simp only [OracleComp.run_interpret_map, PMF.monad_map_eq_map, PMF.bind_map,
      PMF.map_comp, ForkingReduction.finishGame, unforgeCheck, Bool.and_true]
    rfl
  -- Step 2: A successful fork extracts a valid OIDC RSA forgery.
  have hfork : (Forking.fork first
      (forkingAlgorithm (Classical.arbitrary (GQChallenge e k)) (Qro + 1)
        (gqUnforgeForkingProgram inst A))).map Option.isSome true ≤
      oidcRSAForgeGame inst.oidc (gqUnforgeExtractor inst A Qro fallback) true := by
    have hsplit : Forking.fork first
        (forkingAlgorithm (Classical.arbitrary (GQChallenge e k)) (Qro + 1)
          (gqUnforgeForkingProgram inst A)) =
        inst.oidc.keyGen.bind fun desc =>
          Forking.fork (firstPer desc.publicKey)
            (forkingAlgorithm (Classical.arbitrary (GQChallenge e k)) (Qro + 1)
              (gqUnforgeForkingProgram inst A)) := by
      simp only [Forking.fork, first, PMF.monad_bind_eq_bind, PMF.bind_bind]
    rw [hsplit, PMF.map_bind]
    simp only [oidcRSAForgeGame, gqUnforgeExtractor, firstPer, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map]
    refine PMF.bind_apply_mono_on_support _ _ fun desc hdesc => ?_
    change ((Forking.fork (firstPer desc.publicKey) _).bind (fun r => PMF.pure r.isSome)) true ≤ _
    refine PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
    rcases result with _ | ⟨j, ⟨⟨_, outcome⟩, _⟩, ⟨⟨_, outcome'⟩, _⟩⟩
    · simp
    · obtain ⟨s, hs, hpt, hne, hv, hv'⟩ := ForkingReduction.exists_of_mem_support_fork
        (first := firstPer desc.publicKey)
        (zeroQuerySigner (Query := Query) (e := e) (k := k))
        (fun s => unforgeCheck inst s.2.1.2 s.1)
        (fun s => unforgeCheck_rejectsProgrammed inst s.2.1.2 s.1)
        (fun s => liftRO (reorderCand <$> A.forge s.2.1.1 s.1 s.2.2))
        (fun _ => []) hresult
      simp only [firstPer, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, _, -, rfl⟩ := hs
      simp only [unforgeCheck, Bool.and_eq_true] at hpt hv hv'
      have hpairs := inst.hashPoint.injective hpt
      have hbodyEq : outcome.message.2.1 = outcome'.message.2.1 := (Prod.mk.inj hpairs).1
      have htEq : outcome.commitment = outcome'.commitment := (Prod.mk.inj hpairs).2
      have heEq : desc.e = e := inst.oidc.keyGen_e desc hdesc
      have hacc1 : gqProofVerifyNat desc.modulus e k
          (inst.oidc.msgDigest desc.publicKey outcome.message.2.1)
          outcome.commitment outcome.challenge outcome.response = true := hv.2
      have hacc2 : gqProofVerifyNat desc.modulus e k
          (inst.oidc.msgDigest desc.publicKey outcome.message.2.1)
          outcome.commitment outcome'.challenge outcome'.response = true := by
        simpa only [hbodyEq, htEq] using hv'.2
      have ⟨hlt, hcop, hpow⟩ :=
        gqParallelExtractNat_sound (N := desc.modulus) inst.oidc.ePrime hne hacc1 hacc2
      have hverify : oidcRSAVerify inst.oidc desc.publicKey
          (outcome.message.2.1, gqParallelExtractNat desc.modulus e k
            (inst.oidc.msgDigest desc.publicKey outcome.message.2.1)
            outcome.challenge outcome.response outcome'.challenge outcome'.response)
          outcome.message.1 = true := by
        rw [oidcRSAVerify, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨⟨hv.1.1.2, decide_eq_true hlt⟩, decide_eq_true hcop⟩,
          decide_eq_true (by simpa only [heEq] using hpow)⟩
      simp [hverify]
  -- Step 3: Apply the Bellare–Neven forking lemma via `ForkingReduction`.
  have hbound := ForkingReduction.toReal_le_add_sqrt_fork_of_le
    first (zeroQuerySigner (Query := Query) (e := e) (k := k))
    (fun s => unforgeCheck inst s.2.1.2 s.1)
    (fun s => unforgeCheck_rejectsProgrammed inst s.2.1.2 s.1)
    (fun s => liftRO (reorderCand <$> A.forge s.2.1.1 s.1 s.2.2))
    (fun _ => [])
    (fun s => isCostBounded_liftRO ((isCostBounded_map_iff _ _ _).mpr (hA s.2.1.1 s.1 s.2.2)))
    (by simp : (0 : ℝ≥0∞) ≠ ⊤) hgame hfork (PMF.apply_ne_top _ _)
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_zero, add_zero,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hbound ⊢
  exact hbound

/-! ### Theorem 3: Replay Protection via GQ Perfect Special HVZK (`main.tex:749-766, 778-787`) -/

/-- A random-oracle replay-protection adversary (`main.tex:749-766`): given `(pk_ca, pk_idp, id,
cert)` and access to the Fiat–Shamir random oracle `Query → Fin k → Fin e`, it outputs a
candidate OIDC token `tok'`. -/
abbrev GQCAReplayAdversary (Id Body PkCA CASig Query : Type) (e k : ℕ) : Type :=
  PkCA → RSAPublicKey → Id → GQCACert Body CASig k →
    OracleComp (fun _ : Query => GQChallenge e k) (OIDCRSAToken Body)

/-- Random-oracle replay-protection game (`main.tex:749-766`): sample IdP and CA keys, issue an
honest OIDC token and CA certificate for `id` in the random oracle, then give `(pk_ca, pk_idp, id,
cert)` to `A` with access to the same random oracle; `A` wins if `OIDC.Verify(pk_idp, tok', id)`. -/
noncomputable def gqReplayGame (id : Id)
    (A : GQCAReplayAdversary Id Body PkCA CASig Query e k) : Game :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  do
    let desc ← inst.oidc.keyGen
    let caKeys ← inst.caKeyGen
    let tok ← oidcRSAIssue inst.oidc desc id
    let issued ← gqCAIssue inst caKeys.1 desc tok []
    let forged ← (interpret (oracle (GQChallenge e k))
      (A caKeys.2 desc.publicKey id issued.1)).run issued.2
    return oidcRSAVerify inst.oidc desc.publicKey forged.1 id

/-- **Explicit OIDC forgery simulator from a replay-protection adversary `A`**
(`main.tex:778-787`): given ONLY `pk_idp` (zero knowledge of `sk_idp` / `desc.d`!), sample
`(sk_ca, pk_ca) ← caKeyGen`, draw an unsigned JWT `body ← issueBody id`, run the `k`-fold
parallel GQ HVZK simulator on `y = msgDigest pk_idp body` with a uniform challenge `c`, sign the
simulated certificate with `sk_ca`, program the random oracle at `hashPoint (body, t) ↦ c`, and
run `A`. -/
noncomputable def gqReplaySimulator (id : Id)
    (A : GQCAReplayAdversary Id Body PkCA CASig Query e k)
    (pkIdP : RSAPublicKey) : PMF (OIDCRSAToken Body) :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  if hN : pkIdP.N = 0 then
    (inst.oidc.issueBody id).map fun body => (body, 0)
  else
    let _ : NeZero pkIdP.N := ⟨hN⟩
    do
      let caKeys ← inst.caKeyGen
      let body ← inst.oidc.issueBody id
      let y : (ZMod pkIdP.N)ˣ := inst.oidc.msgDigest pkIdP body
      let c ← PMF.uniformOfFintype (GQChallenge e k)
      let tz ← parallelSimulate (gqSimulate pkIdP.N e) k y c
      let tNat : Fin k → ℕ := fun j => (tz.1 j : ZMod pkIdP.N).val
      let zNat : Fin k → ℕ := fun j => (tz.2 j : ZMod pkIdP.N).val
      let caSig ← inst.caSign caKeys.1 (body, (tNat, zNat))
      let cert : GQCACert Body CASig k := (body, (tNat, zNat), caSig)
      let forged ← (interpret (oracle (GQChallenge e k))
        (A caKeys.2 pkIdP id cert)).run [(inst.hashPoint (body, tNat), c)]
      return forged.1

/-- If a replay adversary `A` returns a token whose RSA signature coordinate is `0` on a single
random-oracle query `(fun _ => (cert.1, 0)) <$> OracleComp.query (q cert)`, then every token
produced by `gqReplaySimulator` has signature coordinate `0`. -/
theorem gqReplaySimulator_snd_eq_zero_of_query_const (id : Id)
    (q : GQCACert Body CASig k → Query)
    (A : GQCAReplayAdversary Id Body PkCA CASig Query e k)
    (hA : ∀ pkCA pkIdP cert, A pkCA pkIdP id cert =
      (fun _ => (cert.1, 0)) <$> OracleComp.query (q cert))
    (pkIdP : RSAPublicKey) {tok : OIDCRSAToken Body}
    (htok : tok ∈ (gqReplaySimulator inst id A pkIdP).support) :
    tok.2 = 0 := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  by_cases hN : pkIdP.N = 0
  · simp only [gqReplaySimulator, hN, ↓reduceDIte, PMF.mem_support_map_iff] at htok
    obtain ⟨_, -, rfl⟩ := htok
    rfl
  · simp only [gqReplaySimulator, hN, ↓reduceDIte, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htok
    obtain ⟨_, -, _, -, _, -, _, -, _, -, forged, hforged, rfl⟩ := htok
    simp only [hA, OracleComp.run_interpret_map, OracleComp.run_interpret_query,
      PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hforged
    obtain ⟨_, -, rfl⟩ := hforged
    rfl

/-- **Exact Replay-Protection Reduction (`main.tex:749-766, 778-787`)**:
because `gqParallel` satisfies perfect special HVZK (`gqParallel_specialHVZK`), the real
replay-protection game is **identically distributed** (`=`) to the targeted OIDC forgery game
against `gqReplaySimulator` (zero simulation error, for every adversary `A` and identity `id`). -/
theorem gqCA_replay_eq_oidcTargetForge (id : Id)
    (A : GQCAReplayAdversary Id Body PkCA CASig Query e k) :
    gqReplayGame inst id A =
      oidcRSATargetForgeGame inst.oidc id (gqReplaySimulator inst id A) := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  simp only [gqReplayGame, oidcRSATargetForgeGame, gqCAIssue, gqReplaySimulator, oidcRSAIssue,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
  have hNne : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  simp only [hNne, ↓reduceDIte, PMF.bind_bind, PMF.pure_bind]
  refine congrArg inst.caKeyGen.bind (funext fun caKeys =>
    congrArg (inst.oidc.issueBody id).bind (funext fun body => ?_))
  set y : (ZMod desc.modulus)ˣ := inst.oidc.msgDigest desc.publicKey body
  set σU : (ZMod desc.modulus)ˣ := y ^ desc.d
  have heEq : desc.e = e := inst.oidc.keyGen_e desc hdesc
  have hrel : gqRelation desc.modulus e σU y := by
    rw [← heEq]
    exact gqRelation_rsaTrapdoor desc y
  -- Rewrite empty-cache oracle query into uniform challenge + single-entry cache.
  have horacle (tNat : Fin k → ℕ) :
      oracle (GQChallenge e k) (inst.hashPoint (body, tNat)) [] =
        (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
          PMF.pure (c, [(inst.hashPoint (body, tNat), c)]) :=
    run_oracle_of_lookup_eq_none (cache := []) rfl
  dsimp only [Function.comp_def]
  simp only [unitOfCoprime_val_eq, horacle, PMF.bind_bind, PMF.pure_bind]
  -- Recognize `(gqParallel desc.modulus e k).conversation σU y` on the LHS and apply Special HVZK.
  let cont : ((Fin k → (ZMod desc.modulus)ˣ) × GQChallenge e k ×
      (Fin k → (ZMod desc.modulus)ˣ)) → PMF Bool :=
    fun tcz =>
      let tNat : Fin k → ℕ := fun j => (tcz.1 j : ZMod desc.modulus).val
      let zNat : Fin k → ℕ := fun j => (tcz.2.2 j : ZMod desc.modulus).val
      (inst.caSign caKeys.1 (body, (tNat, zNat))).bind fun caSig =>
        ((interpret (oracle (GQChallenge e k))
          (A caKeys.2 desc.publicKey id (body, (tNat, zNat), caSig))).run
            [(inst.hashPoint (body, tNat), tcz.2.1)]).bind fun forged =>
          PMF.pure (oidcRSAVerify inst.oidc desc.publicKey forged.1 id)
  have hconv := (gqParallel_specialHVZK desc.modulus e k).conversation_eq hrel
  have hlhs :
      ((gqParallel desc.modulus e k).commit σU y).bind (fun ts =>
        (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
          cont (ts.1, c, (gqParallel desc.modulus e k).respond σU y ts.2 c)) =
      ((gqParallel desc.modulus e k).conversation σU y).bind cont := by
    simp only [SigmaProtocol.conversation, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
  have hrhs :
      ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
        (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
          cont (tz.1, c, tz.2)) =
      ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
        (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
          PMF.pure (tz.1, c, tz.2)).bind cont := by
    simp only [PMF.bind_bind, PMF.pure_bind]
  change ((gqParallel desc.modulus e k).commit σU y).bind (fun ts =>
      (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
        cont (ts.1, c, (gqParallel desc.modulus e k).respond σU y ts.2 c)) =
    (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
      (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
        cont (tz.1, c, tz.2)
  rw [hlhs, hrhs]
  exact congrArg (·.bind cont) hconv

/-! ### Strengthened Adaptive Pre-Query ROM Replay Protection -/

/-- A two-stage adaptive random-oracle replay adversary: Stage 1 may make up to `Q₁` queries to
the random oracle *before* `CA.Issue` runs, passing state to Stage 2 after receiving `cert`. -/
structure GQCAAdaptiveReplayAdversary (Id Body PkCA CASig Query : Type) (e k : ℕ) where
  /-- State carried from Stage 1 (pre-issuance) to Stage 2 (post-issuance). -/
  State : Type
  /-- Stage 1: runs on `(pk_ca, pk_idp, id)` with RO access before `CA.Issue`. -/
  stage1 : PkCA → RSAPublicKey → Id →
    OracleComp (fun _ : Query => GQChallenge e k) State
  /-- Stage 2: runs on `(state, cert)` with RO access after `CA.Issue`, returning `tok'`. -/
  stage2 : State → GQCACert Body CASig k →
    OracleComp (fun _ : Query => GQChallenge e k) (OIDCRSAToken Body)

/-- Strengthened adaptive replay-protection game in which the adversary queries the random oracle
before `CA.Issue` runs. -/
noncomputable def gqAdaptiveReplayGame (id : Id)
    (A : GQCAAdaptiveReplayAdversary Id Body PkCA CASig Query e k) : Game :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  do
    let desc ← inst.oidc.keyGen
    let caKeys ← inst.caKeyGen
    let s1 ← (interpret (oracle (GQChallenge e k))
      (A.stage1 caKeys.2 desc.publicKey id)).run []
    let tok ← oidcRSAIssue inst.oidc desc id
    let issued ← gqCAIssue inst caKeys.1 desc tok s1.2
    let forged ← (interpret (oracle (GQChallenge e k))
      (A.stage2 s1.1 issued.1)).run issued.2
    return oidcRSAVerify inst.oidc desc.publicKey forged.1 id

/-- Adaptive OIDC forgery simulator corresponding to `GQCAAdaptiveReplayAdversary`: runs Stage 1,
simulates the GQ proof without `sk_idp`, overwrites `(hashPoint (body, t), c)` in the cache, and
runs Stage 2. -/
noncomputable def gqAdaptiveReplaySimulator (id : Id)
    (A : GQCAAdaptiveReplayAdversary Id Body PkCA CASig Query e k)
    (pkIdP : RSAPublicKey) : PMF (OIDCRSAToken Body) :=
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  if hN : pkIdP.N = 0 then
    (inst.oidc.issueBody id).map fun body => (body, 0)
  else
    let _ : NeZero pkIdP.N := ⟨hN⟩
    do
      let caKeys ← inst.caKeyGen
      let s1 ← (interpret (oracle (GQChallenge e k)) (A.stage1 caKeys.2 pkIdP id)).run []
      let body ← inst.oidc.issueBody id
      let y : (ZMod pkIdP.N)ˣ := inst.oidc.msgDigest pkIdP body
      let c ← PMF.uniformOfFintype (GQChallenge e k)
      let tz ← parallelSimulate (gqSimulate pkIdP.N e) k y c
      let tNat : Fin k → ℕ := fun j => (tz.1 j : ZMod pkIdP.N).val
      let zNat : Fin k → ℕ := fun j => (tz.2 j : ZMod pkIdP.N).val
      let caSig ← inst.caSign caKeys.1 (body, (tNat, zNat))
      let cert : GQCACert Body CASig k := (body, (tNat, zNat), caSig)
      let forged ← (interpret (oracle (GQChallenge e k))
        (A.stage2 s1.1 cert)).run ((inst.hashPoint (body, tNat), c) :: s1.2)
      return forged.1

/-- If an adaptive replay adversary's Stage 2 returns `pure (cert.1, 0)`, then every token
produced by `gqAdaptiveReplaySimulator` has signature coordinate `0`. -/
theorem gqAdaptiveReplaySimulator_snd_eq_zero_of_stage2_pure (id : Id)
    (A : GQCAAdaptiveReplayAdversary Id Body PkCA CASig Query e k)
    (hA : ∀ st cert, A.stage2 st cert = pure (cert.1, 0))
    (pkIdP : RSAPublicKey) {tok : OIDCRSAToken Body}
    (htok : tok ∈ (gqAdaptiveReplaySimulator inst id A pkIdP).support) :
    tok.2 = 0 := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  by_cases hN : pkIdP.N = 0
  · simp only [gqAdaptiveReplaySimulator, hN, ↓reduceDIte, PMF.mem_support_map_iff] at htok
    obtain ⟨_, -, rfl⟩ := htok
    rfl
  · simp only [gqAdaptiveReplaySimulator, hN, ↓reduceDIte, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htok
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, forged, hforged, rfl⟩ := htok
    simp only [hA, OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hforged
    subst hforged
    rfl

/-- Helper bounding the lazy-vs-programmed single-step collision loss on a pre-existing cache. -/
private theorem lazy_vs_overwrite_single_le {α : Type} [Nonempty (GQChallenge e k)]
    (μ : PMF α) (point : α → Query) {δ : ℝ≥0∞}
    (hμ : ∀ q, (μ.map point) q ≤ δ)
    (cache : List (Query × GQChallenge e k))
    (cont : α → GQChallenge e k → List (Query × GQChallenge e k) → Game) :
    (μ.bind fun a => (oracle (GQChallenge e k) (point a) cache).bind fun r =>
      cont a r.1 r.2) true ≤
    (μ.bind fun a => (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
      cont a c ((point a, c) :: cache)) true + cache.length * δ := by
  classical
  have hstep : ∀ a,
      ((oracle (GQChallenge e k) (point a) cache).bind fun r => cont a r.1 r.2) true ≤
      ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
        cont a c ((point a, c) :: cache)) true +
      (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0) := by
    intro a
    cases hlu : cache.lookup (point a) with
    | none =>
      change (((oracle (GQChallenge e k) (point a)).run cache).bind fun r =>
        cont a r.1 r.2) true ≤ _
      rw [run_oracle_of_lookup_eq_none hlu]
      simp [PMF.bind_bind, PMF.pure_bind]
    | some c =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact (PMF.coe_le_one _ _).trans le_add_self
  have hsum :
      (μ.bind fun a => (oracle (GQChallenge e k) (point a) cache).bind fun r =>
        cont a r.1 r.2) true ≤
      (μ.bind fun a => (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
        cont a c ((point a, c) :: cache)) true +
      ∑' a, μ a * (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0) := by
    simp only [PMF.bind_apply]
    calc
      ∑' a, μ a * ((oracle (GQChallenge e k) (point a) cache).bind fun r => cont a r.1 r.2) true
          ≤ ∑' a, μ a * (((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
              cont a c ((point a, c) :: cache)) true +
              (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0)) :=
            tsum_le_tsum (fun a => mul_le_mul_right (hstep a) _)
      _ = ∑' a, (μ a * ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
              cont a c ((point a, c) :: cache)) true +
              μ a * (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0)) := by
            congr 1; funext a; exact mul_add _ _ _
      _ = _ := tsum_add
  have hbad :
      ∑' a, μ a * (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0) ≤
        cache.length * δ := by
    have hset :
        ∑' a, μ a * (if (cache.lookup (point a)).isSome then (1 : ℝ≥0∞) else 0) =
          μ.toOuterMeasure {a | (cache.lookup (point a)).isSome} := by
      rw [PMF.toOuterMeasure_apply]
      congr 1
      funext a
      rw [Set.indicator_apply]
      by_cases h : (cache.lookup (point a)).isSome
      · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_one]
      · simp only [Set.mem_ofPred_eq, h, Bool.false_eq_true, ↓reduceIte, mul_zero]
    rw [hset]
    refine (μ.toOuterMeasure.mono fun a ha => ?_).trans
      (toOuterMeasure_exists_mem_fst_eq_le hμ cache)
    obtain ⟨entry, hmem, hbeq⟩ := List.lookup_isSome_iff.mp ha
    exact ⟨entry, hmem, (eq_of_beq hbeq).symm⟩
  exact hsum.trans (add_le_add le_rfl hbad)

/-- **Adaptive Pre-Query ROM Replay-Protection Bound**:
even if the adversary makes up to `Q₁` random-oracle queries *before* `CA.Issue` runs, its replay
success probability exceeds that of `gqAdaptiveReplaySimulator` by at most `Q₁ / totMin ^ k`,
where `totMin ≤ φ(N)` on the RSA key generator's support. -/
theorem gqCA_adaptiveReplay_le (id : Id)
    (A : GQCAAdaptiveReplayAdversary Id Body PkCA CASig Query e k)
    {Q₁ totMin : ℕ}
    (hQ₁ : ∀ pkCA pkIdP, IsQueryBounded (A.stage1 pkCA pkIdP id) Q₁)
    (htotPos : 0 < totMin)
    (htot : ∀ desc ∈ inst.oidc.keyGen.support, totMin ≤ Nat.totient desc.modulus) :
    (Game.succProbability (gqAdaptiveReplayGame inst id A) : ℝ) ≤
      Game.succProbability
        (oidcRSATargetForgeGame inst.oidc id (gqAdaptiveReplaySimulator inst id A)) +
      (Q₁ : ℝ) / ((totMin ^ k : ℕ) : ℝ) := by
  let _ : Nonempty (GQChallenge e k) := nonempty_gqChallenge inst.oidc.ePrime
  set err : ℝ≥0∞ := (Q₁ : ℝ≥0∞) * (((totMin : ℝ≥0∞) ^ k)⁻¹)
  have hmain : gqAdaptiveReplayGame inst id A true ≤
      oidcRSATargetForgeGame inst.oidc id (gqAdaptiveReplaySimulator inst id A) true + err := by
    simp only [gqAdaptiveReplayGame, oidcRSATargetForgeGame, gqCAIssue, gqAdaptiveReplaySimulator,
      oidcRSAIssue, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map]
    refine PMF.bind_apply_le_add_const_on_support _ _ fun desc hdesc => ?_
    have hNne : desc.modulus ≠ 0 := desc.modulus_pos.ne'
    simp only [hNne, ↓reduceDIte, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_apply_le_add_const_on_support _ _ fun caKeys _ => ?_
    refine PMF.bind_apply_le_add_const_on_support _ _ fun s1 hs1 => ?_
    have hlen : s1.2.length ≤ Q₁ := by
      have hmeas := (hQ₁ caKeys.2 desc.publicKey).measure_le (oracle (GQChallenge e k))
        List.length (fun q cache res cache' hmem => length_le_of_mem_support_oracle hmem) hs1
      simpa only [List.length_nil, zero_add] using hmeas
    refine PMF.bind_apply_le_add_const_on_support _ _ fun body _ => ?_
    set y : (ZMod desc.modulus)ˣ := inst.oidc.msgDigest desc.publicKey body
    set σU : (ZMod desc.modulus)ˣ := y ^ desc.d
    have heEq : desc.e = e := inst.oidc.keyGen_e desc hdesc
    have hrel : gqRelation desc.modulus e σU y := by
      rw [← heEq]
      exact gqRelation_rsaTrapdoor desc y
    dsimp only [Function.comp_def]
    simp only [unitOfCoprime_val_eq]
    -- Commitment min-entropy bound for `ts ↦ hashPoint (body, val ∘ ts.1)`
    let pointFn :
        (Fin k → (ZMod desc.modulus)ˣ) × (gqParallel desc.modulus e k).State → Query :=
      fun ts => inst.hashPoint (body, fun j => (ts.1 j : ZMod desc.modulus).val)
    have hpointInj : Function.Injective
        (fun t : Fin k → (ZMod desc.modulus)ˣ =>
          inst.hashPoint (body, fun j => (t j : ZMod desc.modulus).val)) := by
      intro t₁ t₂ h
      have hp := congrArg Prod.snd (inst.hashPoint.injective h)
      funext j
      apply Units.ext
      exact ZMod.val_injective desc.modulus (congrFun hp j)
    have hminEnt : ∀ q,
        (((gqParallel desc.modulus e k).commit σU y).map pointFn) q ≤
          ((totMin : ℝ≥0∞) ^ k)⁻¹ := by
      intro q
      have hcomp : pointFn =
          (fun t : Fin k → (ZMod desc.modulus)ˣ =>
            inst.hashPoint (body, fun j => (t j : ZMod desc.modulus).val)) ∘ Prod.fst := rfl
      rw [hcomp]
      have hcommit : ∀ t, ((gqParallel desc.modulus e k).commit σU y).map Prod.fst t ≤
          ((Nat.totient desc.modulus : ℝ≥0∞) ^ k)⁻¹ := by
        intro t
        rw [gqParallel_commit_congr_e heEq.symm σU y]
        exact gqParallel_commit_map_fst_le desc k σU y t
      have hle := map_comp_apply_le_of_injective hpointInj hcommit q
      refine hle.trans ?_
      have htotle : (totMin : ℝ≥0∞) ^ k ≤ (Nat.totient desc.modulus : ℝ≥0∞) ^ k :=
        pow_le_pow_left' (by exact_mod_cast htot desc hdesc) k
      exact ENNReal.inv_le_inv.mpr htotle
    let cont : ((Fin k → (ZMod desc.modulus)ˣ) × (gqParallel desc.modulus e k).State) →
        GQChallenge e k → List (Query × GQChallenge e k) → Game :=
      fun ts c cache =>
        let tNat : Fin k → ℕ := fun j => (ts.1 j : ZMod desc.modulus).val
        let zNat : Fin k → ℕ :=
          fun j => ((gqParallel desc.modulus e k).respond σU y ts.2 c j : ZMod desc.modulus).val
        (inst.caSign caKeys.1 (body, (tNat, zNat))).bind fun caSig =>
          ((interpret (oracle (GQChallenge e k))
            (A.stage2 s1.1 (body, (tNat, zNat), caSig))).run cache).bind fun forged =>
            PMF.pure (oidcRSAVerify inst.oidc desc.publicKey forged.1 id)
    have hhop := lazy_vs_overwrite_single_le
      ((gqParallel desc.modulus e k).commit σU y) pointFn hminEnt s1.2 cont
    -- Replace the programmed real conversation with the HVZK simulated conversation
    have hconv := (gqParallel_specialHVZK desc.modulus e k).conversation_eq hrel
    let contConv : ((Fin k → (ZMod desc.modulus)ˣ) × GQChallenge e k ×
        (Fin k → (ZMod desc.modulus)ˣ)) → PMF Bool :=
      fun tcz =>
        let tNat : Fin k → ℕ := fun j => (tcz.1 j : ZMod desc.modulus).val
        let zNat : Fin k → ℕ := fun j => (tcz.2.2 j : ZMod desc.modulus).val
        (inst.caSign caKeys.1 (body, (tNat, zNat))).bind fun caSig =>
          ((interpret (oracle (GQChallenge e k))
            (A.stage2 s1.1 (body, (tNat, zNat), caSig))).run
              ((inst.hashPoint (body, tNat), tcz.2.1) :: s1.2)).bind fun forged =>
            PMF.pure (oidcRSAVerify inst.oidc desc.publicKey forged.1 id)
    have hprogEq :
        (((gqParallel desc.modulus e k).commit σU y).bind fun ts =>
          (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
            cont ts c ((pointFn ts, c) :: s1.2)) =
        (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
          (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
            contConv (tz.1, c, tz.2) := by
      have hl :
          (((gqParallel desc.modulus e k).commit σU y).bind fun ts =>
            (PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
              cont ts c ((pointFn ts, c) :: s1.2)) =
          ((gqParallel desc.modulus e k).conversation σU y).bind contConv := by
        simp only [SigmaProtocol.conversation, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, cont, contConv, pointFn]
      have hr :
          ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
            (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
              contConv (tz.1, c, tz.2)) =
          ((PMF.uniformOfFintype (GQChallenge e k)).bind fun c =>
            (parallelSimulate (gqSimulate desc.modulus e) k y c).bind fun tz =>
              PMF.pure (tz.1, c, tz.2)).bind contConv := by
        simp only [PMF.bind_bind, PMF.pure_bind]
      rw [hl, hr]
      exact congrArg (·.bind contConv) hconv
    refine hhop.trans ?_
    rw [hprogEq]
    refine add_le_add le_rfl ?_
    exact mul_le_mul_left (by exact_mod_cast hlen) _
  -- Convert ENNReal inequality to ℝ
  have herr_ne_top : err ≠ ⊤ := by
    have hpow_ne : ((totMin : ℝ≥0∞) ^ k) ≠ 0 := by
      have : (totMin : ℝ≥0∞) ≠ 0 := by exact_mod_cast htotPos.ne'
      exact pow_ne_zero k this
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q₁) (ENNReal.inv_ne_top.mpr hpow_ne)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, herr_ne_top⟩) hmain
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) herr_ne_top] at hreal
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, err, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, div_eq_mul_inv,
    Nat.cast_pow] at hreal ⊢
  exact hreal

end Protocol

/-! ### Asymptotic `Negligible` Security Theorems (`main.tex:729-766`) -/

/-- A security-parameterized family of GQ Proof-of-Authentication CA instances (`lam : ℕ`). -/
structure GQCAFamily (Id Body SkCA PkCA CASig Query : Type) [DecidableEq Query] where
  /-- Public RSA exponent `e(λ)` at each security parameter. -/
  e : ℕ → ℕ
  /-- Number of parallel GQ repetitions `k(λ)` at each security parameter. -/
  k : ℕ → ℕ
  /-- Concrete GQ CA instance at security parameter `λ`. -/
  inst : ∀ lam, GQCAInstance Id Body SkCA PkCA CASig Query (e lam) (k lam)

/-- **Asymptotic Unforgeability** (`main.tex:729-747, 772-776`):
if `2 ^ λ ≤ (e λ) ^ (k λ)` (i.e. `k(λ) ≥ λ / log₂(e(λ))`), the adversary family's
random-oracle query bound `Qro` is polynomially bounded, and the extracted OIDC forgery family has
negligible success probability, then the CA-controlling adversary wins `gqUnforgeabilityGame` with
negligible probability. -/
theorem gqCA_unforgeable_asymptotic {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query]
    (F : GQCAFamily Id Body SkCA PkCA CASig Query)
    (A : ∀ lam, GQCAUnforgeAdversary Id Body SkCA CASig Query (F.e lam) (F.k lam))
    (Qro : ℕ → ℕ) (fallback : Id × OIDCRSAToken Body)
    (hQroPoly : PolynomiallyBounded Qro)
    (hQro : ∀ lam, (A lam).QueryBounded (Qro lam))
    (hpow : ∀ lam, 2 ^ lam ≤ (F.e lam) ^ (F.k lam))
    (hOIDC : Negligible fun lam =>
      Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
        (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback))) :
    Negligible fun lam => Game.succProbability (gqUnforgeabilityGame (F.inst lam) (A lam)) := by
  have hQ1Poly : PolynomiallyBounded (fun lam => Qro lam + 1) := by
    fun_prop
  have hterm1 : Negligible (fun lam =>
      ((Qro lam + 1 : ℕ) : ℝ≥0) * (((F.e lam ^ F.k lam : ℕ) : ℝ≥0)⁻¹)) :=
    (negligible_gqParallel_soundness_error hpow).polynomiallyBounded_mul hQ1Poly
  have hterm2 : Negligible (fun lam =>
      NNReal.sqrt (((Qro lam + 1 : ℕ) : ℝ≥0) *
        Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
          (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback)))) :=
    (hOIDC.polynomiallyBounded_mul hQ1Poly).sqrt
  refine negligible_of_le (hterm1.add hterm2) fun lam => ?_
  rw [← NNReal.coe_le_coe]
  have hconcrete := gqCA_unforgeability_le (F.inst lam) (A lam) (hQro lam) fallback
  have hsqrt : (NNReal.sqrt (((Qro lam + 1 : ℕ) : ℝ≥0) *
        Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
          (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback))) : ℝ) =
      √(((Qro lam + 1 : ℕ) : ℝ) *
        Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
          (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback))) := by
    set x : ℝ≥0 := ((Qro lam + 1 : ℕ) : ℝ≥0) *
      Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
        (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback))
    have hsq : (NNReal.sqrt x : ℝ) ^ 2 = (x : ℝ) := by exact_mod_cast NNReal.sq_sqrt x
    have hx : (x : ℝ) = ((Qro lam + 1 : ℕ) : ℝ) *
        Game.succProbability (oidcRSAForgeGame (F.inst lam).oidc
          (gqUnforgeExtractor (F.inst lam) (A lam) (Qro lam) fallback)) := by
      simp only [x, NNReal.coe_mul, NNReal.coe_natCast]
    rw [← hx, ← hsq, Real.sqrt_sq (NNReal.coe_nonneg _)]
  simpa only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    hsqrt, div_eq_mul_inv] using hconcrete

/-- **Asymptotic Replay Protection** (`main.tex:749-766, 778-787`):
if the simulated OIDC target forger has negligible success probability, then the replay-protection
adversary family wins `gqReplayGame` with negligible probability. -/
theorem gqCA_replayProtected_asymptotic {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query]
    (F : GQCAFamily Id Body SkCA PkCA CASig Query) (id : Id)
    (A : ∀ lam, GQCAReplayAdversary Id Body PkCA CASig Query (F.e lam) (F.k lam))
    (hOIDC : Negligible fun lam =>
      Game.succProbability (oidcRSATargetForgeGame (F.inst lam).oidc id
        (gqReplaySimulator (F.inst lam) id (A lam)))) :
    Negligible fun lam => Game.succProbability (gqReplayGame (F.inst lam) id (A lam)) := by
  refine negligible_of_le hOIDC fun lam => le_of_eq ?_
  rw [gqCA_replay_eq_oidcTargetForge]

/-- **Asymptotic Adaptive Pre-Query Replay Protection**:
under polynomially bounded Stage-1 queries `Q₁`, exponential lower bound
`2 ^ λ ≤ totMin(λ) ^ k(λ)` on commitment entropy, and negligible simulated OIDC forgery
probability, the adaptive replay adversary wins with negligible probability. -/
theorem gqCA_adaptiveReplayProtected_asymptotic {Id Body SkCA PkCA CASig Query : Type}
    [DecidableEq Query] (F : GQCAFamily Id Body SkCA PkCA CASig Query) (id : Id)
    (A : ∀ lam, GQCAAdaptiveReplayAdversary Id Body PkCA CASig Query (F.e lam) (F.k lam))
    (Q₁ totMin : ℕ → ℕ)
    (hQ₁Poly : PolynomiallyBounded Q₁)
    (hQ₁ : ∀ lam pkCA pkIdP, IsQueryBounded ((A lam).stage1 pkCA pkIdP id) (Q₁ lam))
    (htotPos : ∀ lam, 0 < totMin lam)
    (htot : ∀ lam, ∀ desc ∈ (F.inst lam).oidc.keyGen.support,
      totMin lam ≤ Nat.totient desc.modulus)
    (hpow : ∀ lam, 2 ^ lam ≤ (totMin lam) ^ (F.k lam))
    (hOIDC : Negligible fun lam =>
      Game.succProbability (oidcRSATargetForgeGame (F.inst lam).oidc id
        (gqAdaptiveReplaySimulator (F.inst lam) id (A lam)))) :
    Negligible fun lam => Game.succProbability (gqAdaptiveReplayGame (F.inst lam) id (A lam)) := by
  have herr : Negligible (fun lam =>
      ((Q₁ lam : ℕ) : ℝ≥0) * (((totMin lam ^ F.k lam : ℕ) : ℝ≥0)⁻¹)) :=
    (negligible_gqParallel_soundness_error hpow).polynomiallyBounded_mul hQ₁Poly
  refine negligible_of_le (hOIDC.add herr) fun lam => ?_
  rw [← NNReal.coe_le_coe]
  have hconcrete := gqCA_adaptiveReplay_le (F.inst lam) id (A lam) (hQ₁ lam)
    (htotPos lam) (htot lam)
  simpa only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    div_eq_mul_inv] using hconcrete

end Papers.arxiv_2307_08201
