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
public import Papers.arxiv_2307_08201.GQProofOfAuth
public import Papers.arxiv_2307_08201.GuillouQuisquater
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# Section 5 Security Analysis: Multi-CA Replay and Party-Compromise Matrix

This module formalizes the Section 5 security-analysis claims of Zachary Newman, *Reducing Trust
in Automated Certificate Authorities via Proofs-of-Authentication* (`arXiv:2307.08201`, Section 5
`main.tex:483-569`), including multi-CA proof-of-authentication replay separation via JWT `aud`
claims (`main.tex:564-568`) and the party-compromise matrix (Table 1, `main.tex:506-544`).

## Main results

* `Papers.arxiv_2307_08201.gqCA_crossCAReplay_rejected_with_aud`: when distinct CAs enforce
  disjoint JWT audience (`aud`) values, copying `(body, π)` from `CA₁` to `CA₂` fails
  `CA₂.Verify` with probability `0` (`main.tex:564-568`).
* `Papers.arxiv_2307_08201.gqCA_crossCAReplay_succeeds_without_aud`: without `aud` binding, a
  malicious `CA₂` sharing the IdP and hash domain can replay `CA₁`'s `(body, π)` and pass
  `CA₂.Verify` with probability `1` (`main.tex:564-567`).
* `Papers.arxiv_2307_08201.compromisedIdP_forges_caCert_prob_one`: a compromised OIDC IdP can
  forge both OIDC tokens and valid CA certificates with probability `1` (`main.tex:515, 538`).
* `Papers.arxiv_2307_08201.compromisedCA_replays_oidcToken_prob_one`: a compromised CA can
  replay received OIDC tokens with probability `1` (`main.tex:516, 539`).
* `Papers.arxiv_2307_08201.compromisedCAAndLedger_forges_prob_one`: a compromised CA colluding
  with the JWK Ledger can forge valid CA certificates under a rogue RSA keypair with probability
  `1` (`main.tex:520, 542`).
-/

public section

namespace Papers.arxiv_2307_08201

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Multi-CA Proof-of-Auth Replay & Audience Binding (`main.tex:564-568`) -/

/-- **Audience-checked cross-CA proof-of-authentication replay is rejected** (`main.tex:564-568`):
if every JWT body issued for `CA₁` carries `audience body = aud₁`, `CA₂`'s validator requires
`audience body = aud₂`, and `aud₁ ≠ aud₂`, then re-signing `CA₁`'s embedded `(body, π)` under
`CA₂` fails `CA₂.Verify` with probability `0`. -/
theorem gqCA_crossCAReplay_rejected_with_aud
    {Id Body SkCA PkCA CASig Query Aud : Type} [DecidableEq Query] {e k : ℕ}
    (ca₁ ca₂ : GQCAInstance Id Body SkCA PkCA CASig Query e k)
    (audience : Body → Aud) {aud₁ aud₂ : Aud} (hne : aud₁ ≠ aud₂)
    (hAud₁ : ∀ id, ∀ body ∈ (ca₁.oidc.issueBody id).support, audience body = aud₁)
    (hAud₂ : ∀ body id, ca₂.oidc.validBody body id = true → audience body = aud₂)
    (id : Id) (desc : RSADesc) (sk₁ : SkCA) (pk₂ : PkCA)
    {tok : OIDCRSAToken Body} (htok : tok ∈ (oidcRSAIssue ca₁.oidc desc id).support)
    {issued : GQCACert Body CASig k × List (Query × GQChallenge e k)}
    (hissued : issued ∈ (gqCAIssue ca₁ sk₁ desc tok []).support)
    (reSigned : CASig) :
    Game.succProbability
      ((gqCAVerify ca₂ pk₂ desc.publicKey (issued.1.1, issued.1.2.1, reSigned) id
        issued.2).map Prod.fst) = 0 := by
  have hbody : issued.1.1 ∈ (ca₁.oidc.issueBody id).support :=
    gqCAIssue_body_mem_issueBody ca₁ htok hissued
  have hValidFalse : ca₂.oidc.validBody issued.1.1 id = false := by
    cases hv : ca₂.oidc.validBody issued.1.1 id with
    | false => rfl
    | true => exact absurd ((hAud₁ id _ hbody).symm.trans (hAud₂ _ id hv)) hne
  exact gqCAVerify_eq_false_of_validBody_false ca₂ pk₂ desc.publicKey
    (issued.1.1, issued.1.2.1, reSigned) id issued.2 hValidFalse

/-- **Unchecked cross-CA proof-of-authentication replay succeeds** (`main.tex:564-567`):
if `CA₂` shares the same IdP (`oidc`), hash domain, and `validBody` predicate without checking
`aud`, then a malicious `CA₂` controlling `sk_ca₂` can copy `(body, π)` from an honest `CA₁`
certificate, re-sign it with `sk_ca₂`, and pass `CA₂.Verify` with probability `1`. -/
theorem gqCA_crossCAReplay_succeeds_without_aud
    {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query] {e k : ℕ}
    (ca₁ ca₂ : GQCAInstance Id Body SkCA PkCA CASig Query e k)
    (hSameOidc : ca₂.oidc = ca₁.oidc) (hSameHash : ca₂.hashPoint = ca₁.hashPoint)
    (id : Id) :
    Game.succProbability (do
      let desc ← ca₁.oidc.keyGen
      let ca1Keys ← ca₁.caKeyGen
      let ca2Keys ← ca₂.caKeyGen
      let tok ← oidcRSAIssue ca₁.oidc desc id
      let issued ← gqCAIssue ca₁ ca1Keys.1 desc tok []
      let reSig ← ca₂.caSign ca2Keys.1 (issued.1.1, issued.1.2.1)
      let ver ← gqCAVerify ca₂ ca2Keys.2 desc.publicKey
        (issued.1.1, issued.1.2.1, reSig) id issued.2
      return ver.1) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨desc, hdesc, _, -, ca2Keys, hca2, tok, htok, issued, hissued,
    reSig, hreSig, ver, hver, rfl⟩ := hb
  have hsigOk := ca₂.caSig_correct ca2Keys hca2 _ reSig hreSig
  exact gqCAVerify_eq_true_of_mem_support_issue ca₁ hSameOidc hSameHash
    (ca₁.oidc.keyGen_e desc hdesc) htok hissued hsigOk hver

/-! ### Section 5 Table 1: Party Compromise Theorems (`main.tex:506-544`) -/

/-- **Compromised OIDC IdP** (`main.tex:515, 538`): an attacker controlling the IdP's signing key
`desc.d` can both forge valid OIDC tokens and obtain valid CA certificates for any identity `id`
with probability `1`. -/
theorem compromisedIdP_forges_caCert_prob_one
    {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query] {e k : ℕ}
    (inst : GQCAInstance Id Body SkCA PkCA CASig Query e k) (id : Id) :
    Game.succProbability (do
      let desc ← inst.oidc.keyGen
      let caKeys ← inst.caKeyGen
      let tok ← oidcRSAIssue inst.oidc desc id
      let issued ← gqCAIssue inst caKeys.1 desc tok []
      let ver ← gqCAVerify inst caKeys.2 desc.publicKey issued.1 id issued.2
      return (oidcRSAVerify inst.oidc desc.publicKey tok id && ver.1)) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨desc, hdesc, caKeys, hca, tok, htok, issued, hissued, ver, hver, rfl⟩ := hb
  rw [Bool.and_eq_true]
  refine ⟨oidcRSAIssue_correct inst.oidc htok, ?_⟩
  have hsigOk := gqCAIssue_caVerify_eq_true inst hca hissued
  exact gqCAVerify_eq_true_of_mem_support_issue inst rfl rfl (inst.oidc.keyGen_e desc hdesc)
    htok hissued hsigOk hver

/-- **Compromised CA can replay received OIDC tokens** (`main.tex:516, 539`): while a compromised
CA cannot forge certificates without a token (`gqCA_unforgeability_le`), it receives the
requester's signed OIDC token during issuance and can replay it against `OIDC.Verify` with
probability `1`. -/
theorem compromisedCA_replays_oidcToken_prob_one
    {Id Body SkCA PkCA CASig Query : Type} {e k : ℕ}
    (inst : GQCAInstance Id Body SkCA PkCA CASig Query e k) (id : Id) :
    Game.succProbability (do
      let desc ← inst.oidc.keyGen
      let tok ← oidcRSAIssue inst.oidc desc id
      return oidcRSAVerify inst.oidc desc.publicKey tok id) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨_, _, tok, htok, rfl⟩ := hb
  exact oidcRSAIssue_correct inst.oidc htok

/-- **Compromised CA + JWK Ledger + Witnesses** (`main.tex:520, 542`): an attacker controlling both
the CA (`sk_ca`) and the JWK Ledger can substitute a rogue RSA keypair `rogueDesc` (with
`rogueDesc.e = e` and known trapdoor `rogueDesc.d`) into the ledger and forge certificates accepted
by `gqCAVerify` against `rogueDesc.publicKey` with probability `1`. -/
theorem compromisedCAAndLedger_forges_prob_one
    {Id Body SkCA PkCA CASig Query : Type} [DecidableEq Query] {e k : ℕ}
    (inst : GQCAInstance Id Body SkCA PkCA CASig Query e k)
    (rogueDesc : RSADesc) (hRogueE : rogueDesc.e = e) (id : Id) :
    Game.succProbability (do
      let caKeys ← inst.caKeyGen
      let forgedTok ← oidcRSAIssue inst.oidc rogueDesc id
      let forgedCert ← gqCAIssue inst caKeys.1 rogueDesc forgedTok []
      let ver ← gqCAVerify inst caKeys.2 rogueDesc.publicKey forgedCert.1 id forgedCert.2
      return ver.1) = 1 := by
  rw [game_succProbability_eq_one_iff]
  intro b hb
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨caKeys, hca, tok, htok, issued, hissued, ver, hver, rfl⟩ := hb
  have hsigOk := gqCAIssue_caVerify_eq_true inst hca hissued
  exact gqCAVerify_eq_true_of_mem_support_issue inst rfl rfl hRogueE htok hissued hsigOk hver

end Papers.arxiv_2307_08201
