module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Junquera-Sánchez, Carlos
   Hernando-Ramiro, Óscar Gamallo-Palomares, José-Antonio Gómez-Sánchez, "Assessment of
   cryptographic approaches for a quantum-resistant Galileo OSNMA", arXiv:2312.11080,
   https://arxiv.org/abs/2312.11080, DOI: https://doi.org/10.33012/navi.648. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
public import CslibFrontier.Crypto.Primitives.SLHDSA.Parameters
public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2312_11080.Framing
import Mathlib.Tactic.NormNum

/-!
# Post-Quantum Signature Feasibility, BID-Extension Optimality, and Arithmetic Notes

This module formalizes the cryptographic size characterization, over-the-air feasibility analysis,
BID-extension optimality result, and compiled arithmetic discrepancies from Sections 4.2, 5, 6.2,
6.3, and Appendix A (Tables 3–6) of `arXiv:2312.11080`.

Wherever upstream cryptographic standards are already formalized in `CslibFrontier`, parameter
bit-lengths are derived directly from the canonical upstream definitions:

* **CRYSTALS-Dilithium2 / ML-DSA-44** (`Cslib.Crypto.MLDSA.FIPS204`): public-key bit length
  `10496` (`1312` bytes) is derived directly from `MLDSA.FIPS204.length_encodePublic .mlDSA44`,
  and signature bit length `19360` (`2420` bytes) from `MLDSA.Params.mldsa44` and
  `MLDSA.FIPS204.digestBytes .mlDSA44`.
* **SPHINCS+-SHAKE-128s / SLH-DSA-128s** (`Cslib.Crypto.SLHDSA`): public-key bit length `256`
  (`32` bytes) and signature bit length `62848` (`7856` bytes) are derived directly from
  `SLHDSA.SecurityBytes.bytes16`, `SLHDSA.ParameterShape.small`, and `SLHDSA.WOTS.len`.
* **Falcon-512** (`Cslib.Crypto.Falcon.VerificationParams.falcon512`): public-key bit length
  `7176` (`897` bytes) is derived from `n = 512` and `Nat.clog 2 q = 14` (`q = 12289`).

## Main definitions

* `Papers.arxiv_2312_11080.SignatureSizeSpec`: public-key and signature bit-length profile with
  current-OSNMA DSM-PKR and DSM-KROOT feasibility predicates.
* `Papers.arxiv_2312_11080.extendedOsnmaFraming`: 120-bit HKROOT framing parameterized by an
  extended `BID` bit width `b < 108` subtracting `b - 4` bits from the DSM block payload.

## Main results

* `Papers.arxiv_2312_11080.mldsa44_publicKey_bits`, `slhdsa128s_publicKey_bits`,
  `slhdsa128s_signature_bits`, `falcon512_publicKey_bits`: upstream-verified Table 4 sizes.
* `Papers.arxiv_2312_11080.ecdsaP256_fitsCurrentOsnma`, `ecdsaP521_fitsCurrentOsnma`: classical
  ECDSA schemes fit within current OSNMA (non-degenerate positive witnesses).
* `Papers.arxiv_2312_11080.no_nist_pqc_fits_current_osnma`: none of the NIST PQC DSA finalists
  (Dilithium2, Falcon-512, SPHINCS+-SHAKE-128s) nor stateful XMSS/LMS fits in current OSNMA
  for any TESLA key length `lK` (answering RQ1, §6.3).
* `Papers.arxiv_2312_11080.falcon512_min_bid_bits`: `b = 7` is the exact minimum BID bit-width
  in a fixed 120-bit HKROOT frame capable of carrying both Falcon-512 public keys and signatures
  (answering RQ2, §6.3).
* `Papers.arxiv_2312_11080.note_*`: compiling standard-Lean-axioms witnesses for the arithmetic
  and specification discrepancies in §5, §6.3, Table 3, and Appendix A Table 6.
-/

public section

namespace Papers.arxiv_2312_11080

open Cslib.Crypto

/-! ### Upstream-Derived PQC Key and Signature Bit Lengths (Table 4, `main.tex:L501–512`) -/

/-- Every ML-DSA-44 (CRYSTALS-Dilithium2) public key encoded from a 32-byte matrix seed has
length `1312` bytes (`10496` bits), matching Table 4 (`main.tex:L506`). -/
theorem mldsa44_publicKey_bits (rho : List Byte) (hrho : rho.length = 32)
    (t : Fin (MLDSA.FIPS204.Level.mlDSA44.params.k) → MLDSA.FIPS204.Poly) :
    (MLDSA.FIPS204.encodePublic .mlDSA44 rho t).length = 1312 ∧
      8 * (MLDSA.FIPS204.encodePublic .mlDSA44 rho t).length = 10496 := by
  rw [MLDSA.FIPS204.length_encodePublic, hrho]
  have hk : MLDSA.FIPS204.Level.mlDSA44.params.k = 4 := rfl
  rw [hk]
  omega

/-- FIPS 204 Table 2 signature byte-length expression evaluated on `MLDSA.Params.mldsa44`
(`hintLimit = 80`) equals `2420` bytes (`19360` bits), matching Table 4 (`main.tex:L506`). -/
theorem mldsa44_signature_bits_formula :
    let p := MLDSA.FIPS204.Level.mlDSA44.params
    let bytes := MLDSA.FIPS204.digestBytes .mlDSA44 + 32 * (p.γ₁.log2 + 1) * p.ℓ + 80 + p.k
    bytes = 2420 ∧ 8 * bytes = 19360 := by
  decide

/-- The SLH-DSA-128s (`bytes16`, `small`) hypertree has exactly `7` layers, derived directly
from `SLHDSA.ParameterShape.totalHeight_eq_layers_mul_xmssHeight`. -/
theorem slhdsa128s_layers_eq :
    SLHDSA.ParameterShape.layers .bytes16 .small = 7 := by
  have h := SLHDSA.ParameterShape.totalHeight_eq_layers_mul_xmssHeight .bytes16 .small
  have htot : SLHDSA.ParameterShape.totalHeight .bytes16 .small = 63 := rfl
  have hxmss : SLHDSA.ParameterShape.xmssHeight .bytes16 .small = 9 := rfl
  rw [htot, hxmss] at h
  omega

/-- SPHINCS+-SHAKE-128s / SLH-DSA-128s public key `(PK.seed, PK.root)` has size
`2 * n = 32` bytes (`256` bits), matching Table 4 (`main.tex:L508`). -/
theorem slhdsa128s_publicKey_bits :
    let bytes := 2 * SLHDSA.SecurityBytes.bytes16.count
    bytes = 32 ∧ 8 * bytes = 256 := by
  decide

/-- SPHINCS+-SHAKE-128s / SLH-DSA-128s signature size
`(1 + k (a + 1) + h + d · len) · n` evaluated on upstream `SLHDSA` parameters equals `7856` bytes
(`62848` bits), matching Table 4 (`main.tex:L508`). -/
theorem slhdsa128s_signature_bits :
    let p := SLHDSA.SecurityBytes.bytes16
    let sh := SLHDSA.ParameterShape.small
    let bytes :=
      (1 + SLHDSA.ParameterShape.forsTrees p sh * (1 + SLHDSA.ParameterShape.forsHeight p sh) +
        SLHDSA.ParameterShape.totalHeight p sh +
        SLHDSA.ParameterShape.layers p sh * SLHDSA.WOTS.len p) * p.count
    bytes = 7856 ∧ 8 * bytes = 62848 := by
  dsimp only
  rw [slhdsa128s_layers_eq]
  decide

/-- Falcon-512 coefficient bit-width `Nat.clog 2 q` for `q = 12289` is `14`, so its packed public
key (`1` header byte + `n * 14 / 8` polynomial bytes) equals `897` bytes (`7176` bits), matching
Table 4 (`main.tex:L507`). -/
theorem falcon512_publicKey_bits :
    let P := Falcon.VerificationParams.falcon512
    Nat.clog 2 P.q = 14 ∧
      (1 + P.n * Nat.clog 2 P.q / 8) = 897 ∧
      8 * (1 + P.n * Nat.clog 2 P.q / 8) = 7176 := by
  have hclog : Nat.clog 2 Falcon.VerificationParams.falcon512.q = 14 := by
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
    · by_contra hlt
      have hle : Nat.clog 2 Falcon.VerificationParams.falcon512.q ≤ 13 := by omega
      have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
      have hq : Falcon.VerificationParams.falcon512.q = 12289 := rfl
      omega
  refine ⟨hclog, ?_, ?_⟩ <;> rw [hclog] <;> decide

/-! ### Signature Size Profiles and Current-OSNMA Feasibility (RQ1, §4.2, §6.2, §6.3) -/

/-- Public-key and signature bit-length specification for a digital signature scheme. -/
@[ext]
structure SignatureSizeSpec where
  /-- Public key length $l_{NPK}$ in bits. -/
  pkBits : ℕ
  /-- Digital signature length $l_{DS}$ in bits. -/
  sigBits : ℕ

namespace SignatureSizeSpec

/-- Total combined cryptographic material (`pkBits + sigBits`). -/
def totalBits (s : SignatureSizeSpec) : ℕ :=
  s.pkBits + s.sigBits

/-- Public key fits in current OSNMA DSM-PKR (with 16-bit metadata + 1024-bit Merkle path). -/
def fitsPkr (s : SignatureSizeSpec) : Prop :=
  osnmaFraming.fits 1040 s.pkBits

/-- Public key fits in current OSNMA DSM-PKR even if the 1024-bit Merkle signature is omitted. -/
def fitsPkrNoMerkle (s : SignatureSizeSpec) : Prop :=
  osnmaFraming.fits 16 s.pkBits

/-- Signature fits in current OSNMA DSM-KROOT for a TESLA root key of `lK` bits. -/
def fitsKroot (s : SignatureSizeSpec) (lK : ℕ) : Prop :=
  osnmaFraming.fits (104 + lK) s.sigBits

/-- Both public key (with Merkle authentication) and root-key signature fit in current OSNMA. -/
def fitsCurrentOsnma (s : SignatureSizeSpec) (lK : ℕ) : Prop :=
  s.fitsPkr ∧ s.fitsKroot lK

/-- General DSM-PKR impossibility criterion: any public key exceeding 624 bits cannot be broadcast
over the air in current 16-block OSNMA DSM-PKR (`main.tex:L618`, RQ1(a)). -/
theorem not_fitsPkr_of_gt {s : SignatureSizeSpec} (h : 624 < s.pkBits) : ¬ s.fitsPkr := by
  unfold fitsPkr
  rw [dsmPkr_fits_iff]
  omega

/-- General DSM-PKR impossibility even without Merkle authentication: any public key exceeding
1648 bits cannot fit in 16 DSM blocks (`main.tex:L618`). -/
theorem not_fitsPkrNoMerkle_of_gt {s : SignatureSizeSpec} (h : 1648 < s.pkBits) :
    ¬ s.fitsPkrNoMerkle := by
  unfold fitsPkrNoMerkle
  rw [dsmPkr_fits_without_merkle_iff]
  omega

/-- General DSM-KROOT impossibility criterion: any signature exceeding `1560 - lK` bits (in
particular, any signature exceeding `1560` bits regardless of `lK`) cannot fit in current OSNMA
DSM-KROOT (`main.tex:L622`, RQ1(b)). -/
theorem not_fitsKroot_of_gt {s : SignatureSizeSpec} {lK : ℕ} (h : 1560 < lK + s.sigBits) :
    ¬ s.fitsKroot lK := by
  unfold fitsKroot
  rw [dsmKroot_fits_iff]
  omega

/-- Any signature exceeding 1560 bits fails DSM-KROOT for every TESLA key length `lK`. -/
theorem not_fitsCurrentOsnma_of_sig_gt {s : SignatureSizeSpec} (h : 1560 < s.sigBits) (lK : ℕ) :
    ¬ s.fitsCurrentOsnma lK := fun hfit =>
  s.not_fitsKroot_of_gt (by omega) hfit.2

end SignatureSizeSpec

/-- Classical ECDSA P-256/SHA-256 profile (`main.tex:L497, L668, L673`). -/
def ecdsaP256Spec : SignatureSizeSpec := ⟨264, 512⟩

/-- Classical ECDSA P-521/SHA-512 profile (`main.tex:L485, L497, L668, L673`). -/
def ecdsaP521Spec : SignatureSizeSpec := ⟨536, 1056⟩

/-- CRYSTALS-Dilithium2 / ML-DSA-44 profile (Table 4, `main.tex:L506`). -/
def dilithium2Spec : SignatureSizeSpec := ⟨10496, 19360⟩

/-- Falcon-512 profile (Table 4, `main.tex:L507`). -/
def falcon512Spec : SignatureSizeSpec := ⟨7176, 5328⟩

/-- SPHINCS+-SHAKE-128s / SLH-DSA-128s profile (Table 4, `main.tex:L508`). -/
def sphincs128sSpec : SignatureSizeSpec := ⟨256, 62848⟩

/-- Stateful XMSS (`w = 32, h = 8`) profile (Table 5, `main.tex:L603`). -/
def xmssSpec : SignatureSizeSpec := ⟨256 * 10 ^ 9, 2560⟩

/-- Stateful LMS (`h = 512`) profile (Table 5, `main.tex:L604`). -/
def lmsSpec : SignatureSizeSpec := ⟨2 ^ 12, 131072⟩

/-- Non-degenerate positive witness: ECDSA P-256 fits in current OSNMA for all standard TESLA
key lengths up to 256 bits (`main.tex:L497, L667–673`). -/
theorem ecdsaP256_fitsCurrentOsnma {lK : ℕ} (hK : lK ≤ 256) :
    ecdsaP256Spec.fitsCurrentOsnma lK := by
  refine ⟨?_, ?_⟩
  · unfold SignatureSizeSpec.fitsPkr ecdsaP256Spec
    rw [dsmPkr_fits_iff]
    decide
  · unfold SignatureSizeSpec.fitsKroot ecdsaP256Spec
    rw [dsmKroot_fits_iff]
    dsimp only
    omega

/-- Non-degenerate positive witness: ECDSA P-521 fits in current OSNMA for all standard TESLA
key lengths up to 256 bits (`main.tex:L497, L667–673`). -/
theorem ecdsaP521_fitsCurrentOsnma {lK : ℕ} (hK : lK ≤ 256) :
    ecdsaP521Spec.fitsCurrentOsnma lK := by
  refine ⟨?_, ?_⟩
  · unfold SignatureSizeSpec.fitsPkr ecdsaP521Spec
    rw [dsmPkr_fits_iff]
    decide
  · unfold SignatureSizeSpec.fitsKroot ecdsaP521Spec
    rw [dsmKroot_fits_iff]
    dsimp only
    omega

/-- SPHINCS+-SHAKE-128s has a 256-bit public key that fits in current OSNMA DSM-PKR
(`main.tex:L556`). -/
theorem sphincs128s_fitsPkr : sphincs128sSpec.fitsPkr := by
  unfold SignatureSizeSpec.fitsPkr sphincs128sSpec
  rw [dsmPkr_fits_iff]
  decide

/-- Falcon-512 public keys (7176 bits) fail current OSNMA DSM-PKR even if the 1024-bit Merkle
signature is omitted (`main.tex:L618`). -/
theorem falcon512_not_fitsPkrNoMerkle : ¬ falcon512Spec.fitsPkrNoMerkle :=
  falcon512Spec.not_fitsPkrNoMerkle_of_gt (by decide)

/-- **Main RQ1 Impossibility Theorem (§6.2, §6.3, Tables 4–5)**: None of the NIST PQC DSA
finalists (Dilithium2, Falcon-512, SPHINCS+-SHAKE-128s) nor the stateful hash-based schemes
(XMSS, LMS) fits within current 4-bit-BID OSNMA for any TESLA key length `lK`. -/
theorem no_nist_pqc_fits_current_osnma (lK : ℕ) :
    ¬ dilithium2Spec.fitsCurrentOsnma lK ∧
      ¬ falcon512Spec.fitsCurrentOsnma lK ∧
      ¬ sphincs128sSpec.fitsCurrentOsnma lK ∧
      ¬ xmssSpec.fitsCurrentOsnma lK ∧
      ¬ lmsSpec.fitsCurrentOsnma lK :=
  ⟨dilithium2Spec.not_fitsCurrentOsnma_of_sig_gt (by decide) lK,
    falcon512Spec.not_fitsCurrentOsnma_of_sig_gt (by decide) lK,
    sphincs128sSpec.not_fitsCurrentOsnma_of_sig_gt (by decide) lK,
    xmssSpec.not_fitsCurrentOsnma_of_sig_gt (by decide) lK,
    lmsSpec.not_fitsCurrentOsnma_of_sig_gt (by decide) lK⟩

/-- Among the three NIST PQC DSA finalists in Table 4, Falcon-512 strictly minimizes both signature
size and total `pk + sig` size (`main.tex:L556, L564, L612`). -/
theorem falcon512_minimizes_pqc_sizes :
    falcon512Spec.sigBits < dilithium2Spec.sigBits ∧
      falcon512Spec.sigBits < sphincs128sSpec.sigBits ∧
      falcon512Spec.totalBits < dilithium2Spec.totalBits ∧
      falcon512Spec.totalBits < sphincs128sSpec.totalBits := by
  decide

/-! ### RQ2 BID-Extension Optimality Under Fixed 120-Bit HKROOT Framing (§6.3, `main.tex:L626`) -/

/-- Extended OSNMA HKROOT framing keeping the total HKROOT width fixed at `120` bits
(`8 + 4 + b + (108 - b) = 120`) while widening the `BID` field to `b < 108` bits and subtracting
the extra `b - 4` bits from the DSM block payload (`main.tex:L626`). -/
def extendedOsnmaFraming (b : ℕ) (hb : b < 108) : DsmFraming where
  nmaHeaderBits := 8
  dsmIdBits := 4
  bidBits := b
  blockPayloadBits := 108 - b
  blockPayloadBits_pos := by omega

/-- Every `extendedOsnmaFraming b hb` preserves the 120-bit HKROOT message width. -/
theorem extendedOsnmaFraming_hkrootWidth (b : ℕ) (hb : b < 108) :
    (extendedOsnmaFraming b hb).hkrootWidth = 120 := by
  rw [DsmFraming.hkrootWidth_eq]
  change 8 + 4 + b + (108 - b) = 120
  omega

/-- At `b = 4`, `extendedOsnmaFraming` recovers `osnmaFraming` identically. -/
theorem extendedOsnmaFraming_four :
    extendedOsnmaFraming 4 (by decide) = osnmaFraming := by
  ext
  · simp [extendedOsnmaFraming]
  · simp [extendedOsnmaFraming]
  · simp [extendedOsnmaFraming]
  · simp [extendedOsnmaFraming]

/-- Maximum capacity of `extendedOsnmaFraming b hb` equals `2 ^ b * (108 - b)`. -/
theorem extendedOsnmaFraming_maxCapacity (b : ℕ) (hb : b < 108) :
    (extendedOsnmaFraming b hb).maxCapacity = 2 ^ b * (108 - b) := by
  rw [DsmFraming.maxCapacity_eq]
  rfl

private theorem capacity_le_of_le_six {b : ℕ} (hb : b ≤ 6) :
    2 ^ b * (108 - b) ≤ 6528 := by
  interval_cases b <;> decide

private theorem capacity_le_of_le_five {b : ℕ} (hb : b ≤ 5) :
    2 ^ b * (108 - b) ≤ 3296 := by
  interval_cases b <;> decide

private theorem capacity_le_of_le_seven {b : ℕ} (hb : b ≤ 7) :
    2 ^ b * (108 - b) ≤ 12928 := by
  interval_cases b <;> decide

private theorem capacity_le_of_le_nine {b : ℕ} (hb : b ≤ 9) :
    2 ^ b * (108 - b) ≤ 50688 := by
  interval_cases b <;> decide

/-- **Main RQ2 BID-Extension Optimality Theorem (`main.tex:L626`)**: Under a fixed 120-bit HKROOT
frame, `b = 7` is the **exact minimum** BID bit-width capable of transmitting both Falcon-512
public keys (with 1040-bit DSM-PKR overhead) and Falcon-512 signatures (with 360-bit DSM-KROOT
overhead at `lK = 256`). Every `b < 7` fails DSM-PKR, while `b = 7` provides `12928` bits of
capacity (accommodating both `8216`-bit PKR and `5688`-bit KROOT payloads). -/
theorem falcon512_min_bid_bits :
    (extendedOsnmaFraming 7 (by decide)).fits 1040 falcon512Spec.pkBits ∧
      (extendedOsnmaFraming 7 (by decide)).fits (104 + 256) falcon512Spec.sigBits ∧
      ∀ b (hb : b < 108), b < 7 → ¬ (extendedOsnmaFraming b hb).fits 1040 falcon512Spec.pkBits := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity]
    decide
  · rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity]
    decide
  · intro b hb hlt hfit
    rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity] at hfit
    have hcap := capacity_le_of_le_six (b := b) (by omega)
    have hpk : falcon512Spec.pkBits = 7176 := rfl
    omega

/-- If public keys are distributed out-of-band (§6.3, `main.tex:L628`) so only Falcon-512
signatures (`5328` bits + `360` bits overhead = `5688` bits) need over-the-air DSM-KROOT
delivery, `b = 6` (`6528` bits) is the exact minimum BID bit-width. -/
theorem falcon512_sig_only_min_bid_bits :
    (extendedOsnmaFraming 6 (by decide)).fits (104 + 256) falcon512Spec.sigBits ∧
      ∀ b (hb : b < 108), b < 6 →
        ¬ (extendedOsnmaFraming b hb).fits (104 + 256) falcon512Spec.sigBits := by
  refine ⟨?_, ?_⟩
  · rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity]
    decide
  · intro b hb hlt hfit
    rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity] at hfit
    have hcap := capacity_le_of_le_five (b := b) (by omega)
    have hsig : falcon512Spec.sigBits = 5328 := rfl
    omega

/-- Minimum BID bit-width for Dilithium2 (`b = 8`, `25600` bits) and SPHINCS+-SHAKE-128s
(`b = 10`, `100352` bits) under a fixed 120-bit HKROOT frame (`lK = 256`). -/
theorem dilithium2_and_sphincs_min_bid_bits :
    ((extendedOsnmaFraming 8 (by decide)).fits (104 + 256) dilithium2Spec.sigBits ∧
      ∀ b (hb : b < 108), b < 8 →
        ¬ (extendedOsnmaFraming b hb).fits (104 + 256) dilithium2Spec.sigBits) ∧
    ((extendedOsnmaFraming 10 (by decide)).fits (104 + 256) sphincs128sSpec.sigBits ∧
      ∀ b (hb : b < 108), b < 10 →
        ¬ (extendedOsnmaFraming b hb).fits (104 + 256) sphincs128sSpec.sigBits) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity]; decide
  · intro b hb hlt hfit
    rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity] at hfit
    have hcap := capacity_le_of_le_seven (b := b) (by omega)
    have hsig : dilithium2Spec.sigBits = 19360 := rfl
    omega
  · rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity]; decide
  · intro b hb hlt hfit
    rw [DsmFraming.fits_iff, extendedOsnmaFraming_maxCapacity] at hfit
    have hcap := capacity_le_of_le_nine (b := b) (by omega)
    have hsig : sphincs128sSpec.sigBits = 62848 := rfl
    omega

/-! ### Formalization Note Witnesses for Compiled Source Arithmetic Discrepancies -/

/-- Formalization note witness for §6.3 Use Case 1 (`main.tex:L618`): subtracting 16 bits of
metadata from `1664` gives `1648` (not `1632`), subtracting the 1024-bit Merkle signature leaves
`624` bits (`39` bits/block, not `608` or `32` bits/block; note `608 / 16 = 38`), and transmitting
a 7176-bit Falcon-512 public key with 1040-bit overhead in 104-bit blocks requires `79` blocks
(not `71`). -/
theorem note_dsmPkr_arithmetic_discrepancy :
    osnmaFraming.maxCapacity - 16 = 1648 ∧
      osnmaFraming.maxCapacity - 1040 = 624 ∧
      624 / osnmaFraming.maxBlocks = 39 ∧
      608 / osnmaFraming.maxBlocks = 38 ∧
      osnmaFraming.blocksNeeded (1040 + falcon512Spec.pkBits) = 79 ∧
      osnmaFraming.blocksNeeded falcon512Spec.pkBits = 69 := by
  simp only [osnmaFraming_maxCapacity, osnmaFraming_maxBlocks, DsmFraming.blocksNeeded_eq,
    osnmaFraming_blockPayloadBits]
  decide

/-- Formalization note witness for §6.3 Use Case 2 (`main.tex:L622`): subtracting 104 bits of
metadata and 256 bits of `KROOT` from `1664` leaves `1304` bits for `DS` (whereas `1727` exceeds
the entire `1664`-bit 16-block capacity), and transmitting a 5328-bit Falcon-512 signature with
`360` bits of metadata + `KROOT` in 104-bit blocks requires `55` blocks (not `67`). -/
theorem note_dsmKroot_arithmetic_discrepancy :
    osnmaFraming.maxCapacity - (104 + 256) = 1304 ∧
      osnmaFraming.maxCapacity < 1727 ∧
      osnmaFraming.blocksNeeded (104 + 256 + falcon512Spec.sigBits) = 55 := by
  simp only [osnmaFraming_maxCapacity, DsmFraming.blocksNeeded_eq, osnmaFraming_blockPayloadBits]
  decide

/-- Formalization note witness for §6.3 BID extension (`main.tex:L626`): widening `BID` from `4`
to `7` bits consumes `3` extra bits (not `4`), reducing block payload from `104` to `101` bits
and yielding `128 * 101 = 12928` bits (whereas `13312 = 128 * 104` assumes unreduced blocks);
moreover, at one HKROOT block per 30s subframe, `79` blocks take `2370` seconds (`71 * 2 = 142`
uses the 2s page period instead of the 30s subframe period). -/
theorem note_bid_extension_discrepancy :
    7 - 4 = 3 ∧
      (extendedOsnmaFraming 7 (by decide)).maxCapacity = 12928 ∧
      2 ^ 7 * 104 = 13312 ∧
      osnmaFraming.transmissionSeconds (1040 + falcon512Spec.pkBits) = 2370 ∧
      71 * secondsPerPage = 142 := by
  simp only [extendedOsnmaFraming_maxCapacity, DsmFraming.transmissionSeconds_eq,
    DsmFraming.blocksNeeded_eq, osnmaFraming_blockPayloadBits]
  decide

/-- Formalization note witness for Appendix A Table 6 (`main.tex:L675`): at `lK = 96, lT = 20`,
the exact quotient `(480 - 96) / (20 + 16) = 32 / 3` has floor `10` (matching `4 ≤ n_t ≤ 10`),
whereas nearest-integer rounding (`\lfloor ... \rceil` as printed in Table 6) evaluates to
`11 > 10`. -/
theorem note_table6_rounding_counterexample :
    ((480 - 96 : ℚ) / (20 + 16 : ℚ)) = 32 / 3 ∧
      mackTagCount 96 20 = 10 ∧
      round ((480 - 96 : ℚ) / (20 + 16 : ℚ)) = 11 := by
  refine ⟨by norm_num, mackTagCount_endpoints.2, ?_⟩
  have hq : ((480 - 96 : ℚ) / (20 + 16 : ℚ)) = 32 / 3 := by norm_num
  rw [hq, round_eq]
  norm_num

/-- Formalization note witness for Table 3 vs. Table 6 (`main.tex:L486, L671`) and §5
(`main.tex:L564`): (a) Table 3's upper bound `l_K ≤ 512` exceeds the 480-bit MACK length;
(b) SPHINCS+ signature size `62848` divided by ECDSA P-256 signature size `512` equals
`491 / 4 = 122.75` (not `238`, whereas `62848 / 264 = 238` divides by the 264-bit P-256
public key length). -/
theorem note_table3_and_ratio_discrepancies :
    mackBits < 512 ∧
      ((sphincs128sSpec.sigBits : ℚ) / (ecdsaP256Spec.sigBits : ℚ)) = 491 / 4 ∧
      sphincs128sSpec.sigBits / ecdsaP256Spec.pkBits = 238 := by
  refine ⟨by decide, ?_, by decide⟩
  change (62848 : ℚ) / (512 : ℚ) = 491 / 4
  norm_num

end Papers.arxiv_2312_11080
