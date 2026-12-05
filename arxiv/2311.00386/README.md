# On the Integration of Self-Sovereign Identity with TLS 1.3 Handshake to Build Trust in IoT Systems

Lean 4 (`v4.36.0`) formalization of **arXiv:2311.00386** (*On the Integration of Self-Sovereign
Identity with TLS 1.3 Handshake to Build Trust in IoT Systems*, Leonardo Perugini and Andrea
Vesco, published in *Internet of Things*, DOI: `10.1016/j.iot.2024.101103`).

## Source & Attribution

- **Title**: *On the Integration of Self-Sovereign Identity with TLS 1.3 Handshake to Build Trust in IoT Systems*
- **Author(s)**: Leonardo Perugini, Andrea Vesco
- **Copyright**: Copyright © 2023 Leonardo Perugini, Andrea Vesco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00386 (`arXiv:2311.00386`); DOI: https://doi.org/10.1016/j.iot.2024.101103
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the protocol wire formats, handshake state machine, Dolev-Yao symbolic
security analysis, analytical latency model, and public-key-object wire-size structure of
`arXiv:2311.00386` inside `namespace Papers.arxiv_2311_00386`, proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Protocol & symbolic security scope (Sections 2–6)**: Because Sections 2–6 of the manuscript
  specify the SSI-TLS 1.3 extensions, message flows, and Dolev-Yao security properties in prose
  and RFC 8446 presentation syntax rather than formal theorem environments, the Lean 4 modules
  translate those specifications directly onto canonical upstream carriers:
  `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `LTS.MTr`, `LTS.Deterministic`,
  `LTS.mtrInv_of_trInv`), `CslibFrontier.Crypto.Primitives.ByteString` (`Cslib.Crypto.Byte`), and
  `Mathlib.Basic.Real.Basic` (`ℝ`).
- **Analytical performance scope (Sections 8.1 and 8.3)**: Equations (1)–(8), hybrid symmetry
  ($H_{VO}'' = H_{OV}''$, $H_{DO}'' = H_{OD}''$), comparative latency orderings, and the fixed
  public-key-object byte-size formulas of Table 2 are derived from their underlying compositional
  decompositions.
- **Out-of-scope empirical/engineering sections**: Section 7 (C OpenSSL provider implementation)
  and the empirical Raspberry Pi benchmark measurements in Sections 8.2–8.3 (Tables 3–5 and
  Figures 4–5) are experimental/software-engineering artifacts and are not formalized.

## Modules & Source Correspondence

| Source Reference (`main.tex`) | Module | Lean Declaration(s) | Summary |
| :--- | :--- | :--- | :--- |
| §4.1.1 (`L226-245`) | `WireFormat.lean` | `AuthenticationMode`, `DIDMethod`, `SSIParameters`, `AuthenticationMode.toByte_injective`, `SSIParameters.hybridClientTrigger_wellFormed`, `SSIParameters.hybridClientTrigger_not_strictlyNonemptyList` | RFC 8446 `ssi_parameters` extension, byte encodings, and hybrid trigger `(0, [])` |
| §4.1.2 Table 1 (`L248-266`) | `WireFormat.lean` | `RFC8446SigScheme`, `W3CSigSuite`, `cipherSuiteEquiv` | Exact 1-to-1 bijection between RFC 8446 and W3C signature suites |
| §4.2.1–4.2.3, §5 (`L270-315`) | `WireFormat.lean` | `DIDUri`, `SSIRequest`, `VCMessage`, `DIDMessage`, `DIDVerifyMessage`, `didVerifyContent`, `didVerifyContent_injective`, `serverDIDVerify_ne_clientDIDVerify`, `didVerify_ne_certVerify_server`, `didVerify_ne_certVerify_client` | Wire message structures and injectivity / domain separation of `0x20^64 \|\| ctx \|\| 0x00 \|\| transcriptHash` |
| §5 (`L307`) | `WireFormat.lean` | `signatureVerificationsPerPeer`, `did_reduces_verifications_by_one`, `vc_reduces_verifications_by_one_vs_x509` | Per-peer signature verification counts (`DID = 1`, `VC = 2`, 3-link `X.509 = 3`) |
| §3.1–3.4, §4.2.1, §5 (`L146-218, 270-318`) | `HandshakeLTS.lean` | `handshakeLTS`, `handshakeLTS_deterministic`, `original_unilateral_handshake_completes`, `original_mutual_handshake_completes`, `ssi_vc_unilateral_handshake_completes`, `ssi_vc_mutual_handshake_completes`, `ssi_did_unilateral_handshake_completes`, `ssi_did_mutual_handshake_completes`, `hybrid_clientX509_serverSSI_completes`, `hybrid_clientSSI_serverX509_completes`, `fallback_legacy_server_unilateral_completes`, `fallback_legacy_server_mutual_completes`, `fallback_disjoint_didMethods_completes`, `client_aborts_incompatible_ssiRequest`, `completed_implies_negotiated`, `handshake_modes_nonvacuous_witness` | Deterministic `Cslib.LTS` handshake state machine covering original, VC, DID, both hybrid handshakes (Fig. 2(a)/(b)), legacy and disjoint-ledger fallbacks, `SSIRequest` abort soundness, and reachability invariant |
| §6 (`L322-324`) | `DolevYao.lean` | `DYTerm`, `DYKnows`, `dolevYaoLTS`, `perfect_forward_secrecy` | Dolev-Yao symbolic calculus, network LTS, and Perfect Forward Secrecy under arbitrary long-term signing-key compromise |
| §6 (`L325-328, 331`) | `DolevYao.lean` | `server_authentication_authenticated_dlt`, `server_authentication_vc_authenticated_dlt`, `server_authentication_did_authenticated_dlt`, `client_authentication_authenticated_dlt`, `ssi_parameters_integrity_of_finished` | Server & client entity authentication (VC and DID modes), cross-role reflection immunity, and `Finished`-MAC integrity of `ssi_parameters` |
| §6 (`L330-332`) | `DolevYao.lean` | `mitm_attack_inclear_did_resolution`, `authenticated_dlt_blocks_mitm`, `dolevYao_security_nonvacuous_witness` | Constructive MITM impersonation attack trace when DID resolution runs in clear (`dltAuth = false`) and proof that authenticating the DLT channel (`dltAuth = true`) blocks the attack |
| §8.1 Eqs. (1)–(8) & symmetry (`L356-408`) | `PerformanceModel.lean` | `HandshakeLatency`, `eq_hv_1`, `eq_hd_1`, `eq_delta_v`, `eq_delta_d`, `eq_hv_2`, `eq_hd_2`, `eq_hybrid_v`, `eq_hybrid_d`, `hybrid_symmetry_vc`, `hybrid_symmetry_did`, `hybrid_eq_midpoint_vc`, `hybrid_eq_midpoint_did`, `vc_sub_did_latency`, `did_faster_than_vc_of_vcVerify_pos`, `x509_fastest_of_didResolve_gt_certVerify`, `performance_model_nonvacuous_witness` | Compositional derivation of Equations (1)–(8), hybrid symmetry, midpoint identities, and comparative latency bounds |
| §8.3 Table 2 (`L432-458`) | `PerformanceModel.lean` | `CipherObjectSizes`, `pkoBytes_did_half_vc`, `pkoBytes_strict_order`, `table2_pkoBytes_exact` | Public-key-object wire-size identities (`2 * DID = VC`), strict ordering (`DID < VC < X.509`), and exact verification of all nine Table 2 totals |

## Formalization Notes

1. **`SSIParameters` vector length lower bound in hybrid mode (`main.tex:237` vs. `main.tex:245`)**:
   Section 4.1.1 writes the RFC 8446 syntax `DIDMethod did_methods<1..2^8-1>;` (`main.tex:237`),
   which requires at least one DID method, while the prose immediately below (`main.tex:245`)
   specifies that the hybrid handshake of Section 3.3 / Figure 2(b) sets `AuthenticationMode = 0`
   and leaves `did_methods` empty. In `WireFormat.lean`, `SSIParameters.StrictlyNonemptyList`
   captures the literal `<1..2^8-1>` grammar, `SSIParameters.WellFormed` captures the reconciled
   specification (allowing an empty list precisely when `authn = .x509OrHybrid`), and
   `SSIParameters.hybridClientTrigger_not_strictlyNonemptyList` formally witnesses that the hybrid
   trigger `(0, [])` requires `<0..2^8-1>` on the wire when `authn = 0`.
2. **Unique DID-to-key binding in symbolic authentication (`main.tex:45, 88, 325-326`)**:
   In `DolevYao.lean`, the non-impersonation theorems (`server_authentication_authenticated_dlt`,
   `client_authentication_authenticated_dlt`, and `authenticated_dlt_blocks_mitm`) explicitly carry
   the standing SSI assumption `LedgerRegistry.UniqueKeyBinding` — that distinct DIDs registered on
   the ledger have distinct identity key pairs `(sk_id, pk_id)` as described in Sections 1–2
   (`main.tex:45, 88`). The joint witness `dolevYao_security_nonvacuous_witness` explicitly
   inhabits this predicate alongside both the PFS trace and the in-clear MITM attack trace.

## Verification

Build and audit the umbrella target:

```bash
lake build
lake exe module-system 'Papers.arxiv_2311_00386'
lake exe axioms --module 'Papers.arxiv_2311_00386'
lake exe runLinter --no-build
```
