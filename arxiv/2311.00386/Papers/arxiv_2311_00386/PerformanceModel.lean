module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Perugini, Andrea Vesco, "On the
   Integration of Self-Sovereign Identity with TLS 1.3 Handshake to Build Trust in IoT Systems",
   arXiv:2311.00386, https://arxiv.org/abs/2311.00386, DOI:
   https://doi.org/10.1016/j.iot.2024.101103. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_00386.WireFormat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Latency Model and Public-Key-Object Wire Size Analysis

Formalizes the compositional analytical handshake latency model of Section 8.1
(`main.tex:353-409`, Equations (1)–(8) and hybrid symmetry) and
the fixed public-key-object wire-size structure of Section 8.3 (`main.tex:432-458`, Table 2) of
`arXiv:2311.00386`.

## Main definitions

- `Papers.arxiv_2311_00386.HandshakeLatency`: additive decomposition of unilateral and mutual
  TLS 1.3 handshake latencies into common protocol overhead (`baseUnilateral`, `baseMutual`) and
  per-peer authentication times `certVerify` ($T_C$), `vcVerify` ($T_V$), and `didResolve` ($T_D$).
- `Papers.arxiv_2311_00386.HandshakeLatency.unilateralLatency`,
  `Papers.arxiv_2311_00386.HandshakeLatency.mutualLatency`,
  `Papers.arxiv_2311_00386.HandshakeLatency.deltaVC`, and
  `Papers.arxiv_2311_00386.HandshakeLatency.deltaDID`: formal counterparts of
  $H_O', H_V', H_D', H_O'', H_V'', H_D'', H_{OV}'', H_{VO}'', H_{OD}'', H_{DO}''$, $\Delta_V$,
  and $\Delta_D$.
- `Papers.arxiv_2311_00386.CipherObjectSizes` and
  `Papers.arxiv_2311_00386.CipherObjectSizes.pkoBytes`: public-key-object byte counts sent by an
  authenticating peer under 3-link X.509, VC, and DID modes (`main.tex:432-458`).

## Main results

- `Papers.arxiv_2311_00386.eq_hv_1` through `Papers.arxiv_2311_00386.eq_hybrid_d`: exact
  derivations of Equations (1)–(8) (`eq:hv-1` through `eq:hybrid-d`) from the compositional model.
- `Papers.arxiv_2311_00386.hybrid_symmetry_vc` and
  `Papers.arxiv_2311_00386.hybrid_symmetry_did`: symmetry identities $H_{VO}'' = H_{OV}''$ and
  $H_{DO}'' = H_{OD}''$ (`main.tex:408`).
- `Papers.arxiv_2311_00386.did_faster_than_vc_of_vcVerify_pos` and
  `Papers.arxiv_2311_00386.x509_fastest_of_didResolve_gt_certVerify`: comparative latency
  orderings explaining Section 8.3 (`main.tex:512-513, 546, 555`).
- `Papers.arxiv_2311_00386.pkoBytes_did_half_vc`,
  `Papers.arxiv_2311_00386.pkoBytes_strict_order`, and
  `Papers.arxiv_2311_00386.table2_pkoBytes_exact`: public-key-object wire-size inequalities and
  exact Table 2 verification (`main.tex:433, 443-453`).
-/

public section

namespace Papers.arxiv_2311_00386

/-- Compositional analytical latency decomposition for TLS 1.3 original, SSI, and hybrid
handshakes (`main.tex:356-409`). -/
@[ext]
structure HandshakeLatency where
  /-- Common protocol latency of a unilateral handshake excluding server identity processing. -/
  baseUnilateral : ℝ
  /-- Common protocol latency of a mutual handshake excluding both peers' identity processing. -/
  baseMutual : ℝ
  /-- Average time `T_C` to verify an X.509 certificate chain (`main.tex:357`). -/
  certVerify : ℝ
  /-- Average time `T_V` to verify a Verifiable Credential (`main.tex:357`). -/
  vcVerify : ℝ
  /-- Average time `T_D` to resolve a DID from the distributed ledger (`main.tex:357`). -/
  didResolve : ℝ

namespace HandshakeLatency

/-- Per-peer identity processing latency for authentication mode `kind` (`main.tex:357-371`):
- X.509: `T_C`;
- VC: `T_V + T_D`;
- DID: `T_D`. -/
def peerAuthTime (L : HandshakeLatency) : IdentityAuthKind → ℝ
  | .x509ThreeLink => L.certVerify
  | .vc => L.vcVerify + L.didResolve
  | .did => L.didResolve

/-- Average latency of a unilaterally authenticated handshake with server authentication mode
`srv` (`H_O'`, `H_V'`, `H_D'`, `main.tex:357-371`). -/
def unilateralLatency (L : HandshakeLatency) (srv : IdentityAuthKind) : ℝ :=
  L.baseUnilateral + L.peerAuthTime srv

/-- Average latency of a mutually authenticated handshake where the client authenticates with
`cli` and the server authenticates with `srv` (`H_O''`, `H_V''`, `H_D''`, `H_OV''`, `H_VO''`,
`H_OD''`, `H_DO''`, `main.tex:385-408`). -/
def mutualLatency (L : HandshakeLatency) (cli srv : IdentityAuthKind) : ℝ :=
  L.baseMutual + L.peerAuthTime cli + L.peerAuthTime srv

/-- Distinguishing latency factor `Δ_V = T_V + T_D - T_C` (Equation (3), `eq:delta_v`,
`main.tex:377`). -/
def deltaVC (L : HandshakeLatency) : ℝ :=
  L.vcVerify + L.didResolve - L.certVerify

/-- Distinguishing latency factor `Δ_D = T_D - T_C` (Equation (4), `eq:delta_d`,
`main.tex:382`). -/
def deltaDID (L : HandshakeLatency) : ℝ :=
  L.didResolve - L.certVerify

end HandshakeLatency

/-- **Equation (1) (`eq:hv-1`, `main.tex:361`)**: `H_V' = H_O' - T_C + (T_V + T_D)`. -/
theorem eq_hv_1 (L : HandshakeLatency) :
    L.unilateralLatency .vc =
      L.unilateralLatency .x509ThreeLink - L.certVerify + (L.vcVerify + L.didResolve) := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.peerAuthTime]
  ring

/-- **Equation (2) (`eq:hd-1`, `main.tex:370`)**: `H_D' = H_O' - T_C + T_D`. -/
theorem eq_hd_1 (L : HandshakeLatency) :
    L.unilateralLatency .did =
      L.unilateralLatency .x509ThreeLink - L.certVerify + L.didResolve := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.peerAuthTime]
  ring

/-- **Equation (3) (`eq:delta_v`, `main.tex:377`)**: `H_V' - H_O' = Δ_V = T_V + T_D - T_C`. -/
theorem eq_delta_v (L : HandshakeLatency) :
    L.unilateralLatency .vc - L.unilateralLatency .x509ThreeLink = L.deltaVC := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaVC]
  ring

/-- **Equation (4) (`eq:delta_d`, `main.tex:382`)**: `H_D' - H_O' = Δ_D = T_D - T_C`. -/
theorem eq_delta_d (L : HandshakeLatency) :
    L.unilateralLatency .did - L.unilateralLatency .x509ThreeLink = L.deltaDID := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaDID]
  ring

/-- **Equation (5) (`eq:hv-2`, `main.tex:389`)**: `H_V'' = H_O'' + 2 Δ_V`. -/
theorem eq_hv_2 (L : HandshakeLatency) :
    L.mutualLatency .vc .vc =
      L.mutualLatency .x509ThreeLink .x509ThreeLink + 2 * L.deltaVC := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaVC]
  ring

/-- **Equation (6) (`eq:hd-2`, `main.tex:394`)**: `H_D'' = H_O'' + 2 Δ_D`. -/
theorem eq_hd_2 (L : HandshakeLatency) :
    L.mutualLatency .did .did =
      L.mutualLatency .x509ThreeLink .x509ThreeLink + 2 * L.deltaDID := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaDID]
  ring

/-- **Equation (7) (`eq:hybrid-v`, `main.tex:401`)**:
`H_OV'' = H_O'' + (H_V'' - H_O'') / 2 = H_O'' + Δ_V`. -/
theorem eq_hybrid_v (L : HandshakeLatency) :
    L.mutualLatency .x509ThreeLink .vc =
      L.mutualLatency .x509ThreeLink .x509ThreeLink +
        (L.mutualLatency .vc .vc - L.mutualLatency .x509ThreeLink .x509ThreeLink) / 2 ∧
    L.mutualLatency .x509ThreeLink .vc =
      L.mutualLatency .x509ThreeLink .x509ThreeLink + L.deltaVC := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaVC]
  constructor <;> ring

/-- **Equation (8) (`eq:hybrid-d`, `main.tex:406`)**:
`H_OD'' = H_O'' + (H_D'' - H_O'') / 2 = H_O'' + Δ_D`. -/
theorem eq_hybrid_d (L : HandshakeLatency) :
    L.mutualLatency .x509ThreeLink .did =
      L.mutualLatency .x509ThreeLink .x509ThreeLink +
        (L.mutualLatency .did .did - L.mutualLatency .x509ThreeLink .x509ThreeLink) / 2 ∧
    L.mutualLatency .x509ThreeLink .did =
      L.mutualLatency .x509ThreeLink .x509ThreeLink + L.deltaDID := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime,
    HandshakeLatency.deltaDID]
  constructor <;> ring

/-- General symmetry of mutual/hybrid handshake latency under exchanging client and server
authentication modes (`main.tex:408`). -/
theorem mutualLatency_symmetry (L : HandshakeLatency) (cli srv : IdentityAuthKind) :
    L.mutualLatency cli srv = L.mutualLatency srv cli := by
  simp only [HandshakeLatency.mutualLatency]
  ring

/-- **Section 8.1 (`main.tex:408`)**: Hybrid VC symmetry `H_VO'' = H_OV''`. -/
theorem hybrid_symmetry_vc (L : HandshakeLatency) :
    L.mutualLatency .vc .x509ThreeLink = L.mutualLatency .x509ThreeLink .vc :=
  mutualLatency_symmetry L .vc .x509ThreeLink

/-- **Section 8.1 (`main.tex:408`)**: Hybrid DID symmetry `H_DO'' = H_OD''`. -/
theorem hybrid_symmetry_did (L : HandshakeLatency) :
    L.mutualLatency .did .x509ThreeLink = L.mutualLatency .x509ThreeLink .did :=
  mutualLatency_symmetry L .did .x509ThreeLink

/-- Hybrid VC latency is the exact arithmetic mean of mutual X.509 and mutual VC latencies. -/
theorem hybrid_eq_midpoint_vc (L : HandshakeLatency) :
    L.mutualLatency .x509ThreeLink .vc =
      (L.mutualLatency .x509ThreeLink .x509ThreeLink + L.mutualLatency .vc .vc) / 2 := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime]
  ring

/-- Hybrid DID latency is the exact arithmetic mean of mutual X.509 and mutual DID latencies. -/
theorem hybrid_eq_midpoint_did (L : HandshakeLatency) :
    L.mutualLatency .x509ThreeLink .did =
      (L.mutualLatency .x509ThreeLink .x509ThreeLink + L.mutualLatency .did .did) / 2 := by
  simp only [HandshakeLatency.mutualLatency, HandshakeLatency.peerAuthTime]
  ring

/-- Exact latency advantage of DID over VC authentication: `T_V` in unilateral handshakes and
`2 T_V` in mutual handshakes (`main.tex:513, 546, 563`). -/
theorem vc_sub_did_latency (L : HandshakeLatency) :
    L.unilateralLatency .vc - L.unilateralLatency .did = L.vcVerify ∧
    L.mutualLatency .vc .vc - L.mutualLatency .did .did = 2 * L.vcVerify := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.mutualLatency,
    HandshakeLatency.peerAuthTime]
  constructor <;> ring

/-- Whenever VC signature/metadata verification time `T_V > 0`, DID authentication is strictly
faster than VC authentication across unilateral, mutual, and hybrid handshakes
(`main.tex:513, 546, 563`). -/
theorem did_faster_than_vc_of_vcVerify_pos (L : HandshakeLatency) (hV : 0 < L.vcVerify) :
    L.unilateralLatency .did < L.unilateralLatency .vc ∧
    L.mutualLatency .did .did < L.mutualLatency .vc .vc ∧
    L.mutualLatency .x509ThreeLink .did < L.mutualLatency .x509ThreeLink .vc := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.mutualLatency,
    HandshakeLatency.peerAuthTime]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Whenever DID resolution takes longer than X.509 certificate verification (`T_C < T_D`) and
`0 ≤ T_V`, X.509 achieves the lowest latency, followed by DID and then VC
(`main.tex:512, 546, 555`). -/
theorem x509_fastest_of_didResolve_gt_certVerify (L : HandshakeLatency)
    (hV : 0 ≤ L.vcVerify) (hCD : L.certVerify < L.didResolve) :
    L.unilateralLatency .x509ThreeLink < L.unilateralLatency .did ∧
    L.unilateralLatency .did ≤ L.unilateralLatency .vc ∧
    L.mutualLatency .x509ThreeLink .x509ThreeLink < L.mutualLatency .did .did ∧
    L.mutualLatency .did .did ≤ L.mutualLatency .vc .vc := by
  simp only [HandshakeLatency.unilateralLatency, HandshakeLatency.mutualLatency,
    HandshakeLatency.peerAuthTime]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Public-Key-Object Byte Size Model (Section 8.3, Table 2) -/

/-- Fixed public-key and signature byte sizes for a cryptographic signature algorithm
(`main.tex:432-458`, Table 2). -/
@[ext]
structure CipherObjectSizes where
  /-- Public key length in bytes (`pk`). -/
  pkBytes : ℕ
  /-- Digital signature length in bytes (`signature`). -/
  sigBytes : ℕ
  deriving DecidableEq, Repr

/-- Number of public keys transmitted in the server identity flight (`main.tex:154, 443-453`):
`2` for a three-link X.509 chain (leaf + intermediate CA, Root CA excluded), `0` for VC and DID
(public keys are resolved from the distributed ledger). -/
def transmittedPublicKeys : IdentityAuthKind → ℕ
  | .x509ThreeLink => 2
  | .vc => 0
  | .did => 0

/-- Total bytes of fixed public-key objects (public keys + signatures) transmitted by the server
in a unilaterally authenticated handshake (`main.tex:433, 440-455`, Table 2). -/
def CipherObjectSizes.pkoBytes (sz : CipherObjectSizes) (kind : IdentityAuthKind) : ℕ :=
  transmittedPublicKeys kind * sz.pkBytes + signatureVerificationsPerPeer kind * sz.sigBytes

/-- **Section 8.3 (`main.tex:433`)**: DID authentication mode sends exactly half the bytes of
public-key objects compared to VC authentication mode. -/
theorem pkoBytes_did_half_vc (sz : CipherObjectSizes) :
    2 * sz.pkoBytes .did = sz.pkoBytes .vc := by
  simp only [CipherObjectSizes.pkoBytes, transmittedPublicKeys,
    signatureVerificationsPerPeer_did, signatureVerificationsPerPeer_vc]
  omega

/-- **Section 8.3 (`main.tex:433`)**: For every signature algorithm with positive signature size,
public-key-object wire size obeys the strict ordering `DID < VC < X.509`. -/
theorem pkoBytes_strict_order (sz : CipherObjectSizes) (hsig : 0 < sz.sigBytes) :
    sz.pkoBytes .did < sz.pkoBytes .vc ∧ sz.pkoBytes .vc < sz.pkoBytes .x509ThreeLink := by
  simp only [CipherObjectSizes.pkoBytes, transmittedPublicKeys,
    signatureVerificationsPerPeer_did, signatureVerificationsPerPeer_vc,
    signatureVerificationsPerPeer_x509]
  omega

/-- Public-key and signature byte sizes for the three algorithms evaluated in Table 2
(`main.tex:443-453`). -/
def table2CipherSizes : RFC8446SigScheme → CipherObjectSizes
  | .rsaPssRsaeSha256 => ⟨272, 256⟩
  | .ecdsaSecp256r1Sha256 => ⟨33, 70⟩
  | .ed25519 => ⟨32, 64⟩

/-- Exact verification of all nine public-key-object totals in Table 2 (`tab:hs-size`,
`main.tex:443-453`): RSA-2048 (`1312, 512, 256`), ECDSA (`276, 140, 70`), and EdDSA
(`256, 128, 64`). -/
theorem table2_pkoBytes_exact :
    (table2CipherSizes .rsaPssRsaeSha256).pkoBytes .x509ThreeLink = 1312 ∧
    (table2CipherSizes .rsaPssRsaeSha256).pkoBytes .vc = 512 ∧
    (table2CipherSizes .rsaPssRsaeSha256).pkoBytes .did = 256 ∧
    (table2CipherSizes .ecdsaSecp256r1Sha256).pkoBytes .x509ThreeLink = 276 ∧
    (table2CipherSizes .ecdsaSecp256r1Sha256).pkoBytes .vc = 140 ∧
    (table2CipherSizes .ecdsaSecp256r1Sha256).pkoBytes .did = 70 ∧
    (table2CipherSizes .ed25519).pkoBytes .x509ThreeLink = 256 ∧
    (table2CipherSizes .ed25519).pkoBytes .vc = 128 ∧
    (table2CipherSizes .ed25519).pkoBytes .did = 64 := by
  simp only [table2CipherSizes, CipherObjectSizes.pkoBytes, transmittedPublicKeys,
    signatureVerificationsPerPeer_x509, signatureVerificationsPerPeer_vc,
    signatureVerificationsPerPeer_did]
  decide

/-- Non-degenerate intended-domain witness inhabiting `HandshakeLatency` (calibrated to the
EdDSA experimental regime: `B' = 44 ms`, `B'' = 50 ms`, `T_C = 27 ms`, `T_V = 12 ms`,
`T_D = 45 ms`) and verifying strict positivity, Equations (1)–(8), and strict latency orderings. -/
theorem performance_model_nonvacuous_witness :
    ∃ L : HandshakeLatency,
      0 < L.certVerify ∧ 0 < L.vcVerify ∧ L.certVerify < L.didResolve ∧
      L.unilateralLatency .x509ThreeLink < L.unilateralLatency .did ∧
      L.unilateralLatency .did < L.unilateralLatency .vc ∧
      L.mutualLatency .x509ThreeLink .x509ThreeLink < L.mutualLatency .did .did ∧
      L.mutualLatency .did .did < L.mutualLatency .vc .vc ∧
      L.mutualLatency .vc .x509ThreeLink = L.mutualLatency .x509ThreeLink .vc := by
  let L : HandshakeLatency := ⟨44, 50, 27, 12, 45⟩
  have hord1 := did_faster_than_vc_of_vcVerify_pos L (by norm_num [L])
  have hord2 := x509_fastest_of_didResolve_gt_certVerify L (by norm_num [L]) (by norm_num [L])
  exact ⟨L, by norm_num [L], by norm_num [L], by norm_num [L],
    hord2.1, hord1.1, hord2.2.2.1, hord1.2.1, hybrid_symmetry_vc L⟩

end Papers.arxiv_2311_00386
