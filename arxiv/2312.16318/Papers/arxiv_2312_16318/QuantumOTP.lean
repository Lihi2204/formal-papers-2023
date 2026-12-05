module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapaswini Mohanty, Vikas Srivastava, Sumit
   Kumar Debnath, Pantelimon Stanica, "Quantum Secure Protocols for Multiparty Computations",
   arXiv:2312.16318, https://arxiv.org/abs/2312.16318. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum One-Time Pad, Binary Encodings, and BB84 Decoy Photons

This module formalizes the quantum cryptographic primitives from Section 2.1 (`main.tex:103-121`)
and Section 3 (`main.tex:134-152`) of *Quantum Secure Protocols for Multiparty Computations*
(`arXiv:2312.16318`):

- **Quantum One-Time Pad (`qOTP`)**: encryption by `Z^b X^a` and decryption by `X^a Z^b`, proved
  exact on both pure `n`-qubit states and density matrices, and information-theoretically secure
  (including against an adversary holding an arbitrary entangled reference system) by reduction to
  `Cslib.Crypto.Protocols.Quantum.OneTimePad` and `Cslib.Quantum.sum_pauliTwirl_kronecker_one`.
- **MSB-first binary encoding of `ZMod p`**: encoding and decoding elements of `ZMod p` as `k`-bit
  strings for `p ≤ 2 ^ k`, matching the binary conventions of Section 3.1 (`main.tex:169-199`),
  together with deterministic computational-basis measurement recovery.
- **BB84 decoy states and photon streams**: the four non-orthogonal states `{|0⟩, |1⟩, |+⟩, |-⟩}`,
  single-qubit tensor product states, and lossless decoy insertion and removal.

## Main definitions

- `Papers.arxiv_2312_16318.qotpMatrix`, `qotpEncState`, `qotpDecState`, `qotpEnc`, `qotpDec`,
  `qotpAverageCiphertext`, `qotpAverageCiphertextWith`: the `Z^b X^a` quantum one-time pad.
- `Papers.arxiv_2312_16318.bitsEquivFinMSB`, `encodeZMod`, `decodeZMod`: MSB-first binary
  encoding of `ZMod p`.
- `Papers.arxiv_2312_16318.BB84State`, `bb84Ket`, `DecoyFrame`, `insertDecoys`,
  `discardDecoys`, `extractDecoys`: BB84 decoy states and photon stream interleaving.

## Main results

- `Papers.arxiv_2312_16318.qotpDecState_qotpEncState`, `qotpDec_qotpEnc`: exact `qOTP`
  decryption correctness on pure states and density matrices.
- `Papers.arxiv_2312_16318.qotp_perfect_secrecy`, `qotp_perfect_secrecy_with_ref`: perfect
  secrecy of `qOTP` (Boykin–Roychowdhury 2003 / Ambainis–Mosca–Tapp–de Wolf 2000).
- `Papers.arxiv_2312_16318.decodeZMod_encodeZMod`, `measure_ket_encodeZMod`: lossless binary
  encoding and computational-basis measurement recovery for `ZMod p`.
- `Papers.arxiv_2312_16318.discardDecoys_insertDecoys`, `extractDecoys_insertDecoys`: exact
  payload and decoy recovery for interleaved photon streams.
-/

public section

namespace Papers.arxiv_2312_16318

open Matrix Finset Cslib.Quantum Cslib.BitString
open Cslib.Crypto.Protocols.Quantum
open scoped Kronecker

/-! ### Section 2.1: Quantum One-Time Pad (`Z^b X^a`) -/

section QOTP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The paper's `qOTP` encryption unitary `Z^b X^a` on `|ι|` qubits (`main.tex:111-115`), where
`b i` is the `(2i - 1)`-th key bit controlling `Z` and `a i` is the `(2i)`-th key bit
controlling `X`. -/
noncomputable def qotpMatrix (b a : ι → Bool) : OneTimePad.Op ι :=
  pauliZPow b * pauliXPow a

/-- `Z^b X^a` equals `X^a Z^b` up to the real sign `(-1)^(a · b)`. -/
theorem qotpMatrix_eq_smul_pauliString (b a : ι → Bool) :
    qotpMatrix b a = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b :=
  pauliZPow_mul_pauliXPow a b

/-- Every `qOTP` encryption matrix `Z^b X^a` is unitary. -/
theorem qotpMatrix_mem_unitaryGroup (b a : ι → Bool) :
    qotpMatrix b a ∈ unitaryGroup (ι → Bool) ℂ :=
  (unitaryGroup (ι → Bool) ℂ).mul_mem (pauliZPow_mem_unitaryGroup b) (pauliXPow_mem_unitaryGroup a)

/-- The adjoint of `Z^b X^a` is the decryption matrix `X^a Z^b` (`main.tex:116-120`). -/
theorem conjTranspose_qotpMatrix (b a : ι → Bool) :
    (qotpMatrix b a)ᴴ = pauliString a b := by
  rw [qotpMatrix, Matrix.conjTranspose_mul, (pauliXPow_isHermitian a).eq,
    (pauliZPow_isHermitian b).eq]
  rfl

/-- Left inverse law `(Z^b X^a)ᴴ (Z^b X^a) = 1`. -/
theorem conjTranspose_qotpMatrix_mul_self (b a : ι → Bool) :
    (qotpMatrix b a)ᴴ * qotpMatrix b a = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.mp (qotpMatrix_mem_unitaryGroup b a)

/-- Right inverse law `(Z^b X^a) (Z^b X^a)ᴴ = 1`. -/
theorem qotpMatrix_mul_conjTranspose_self (b a : ι → Bool) :
    qotpMatrix b a * (qotpMatrix b a)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp (qotpMatrix_mem_unitaryGroup b a)

/-- `qOTP` encryption on a pure state `|P⟩ ↦ Z^b X^a |P⟩` (`main.tex:114`). -/
noncomputable def qotpEncState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) : EuclideanSpace ℂ (ι → Bool) :=
  unitaryEquiv ⟨qotpMatrix k.1 k.2, qotpMatrix_mem_unitaryGroup k.1 k.2⟩ ψ

/-- `qOTP` decryption on a pure state `|C⟩ ↦ X^a Z^b |C⟩` (`main.tex:118-120`). -/
noncomputable def qotpDecState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) : EuclideanSpace ℂ (ι → Bool) :=
  unitaryEquiv ⟨pauliString k.2 k.1, pauliString_mem_unitaryGroup k.2 k.1⟩ ψ

/-- Pure-state `qOTP` encryption preserves norms. -/
theorem norm_qotpEncState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    ‖qotpEncState k ψ‖ = ‖ψ‖ :=
  (unitaryEquiv ⟨qotpMatrix k.1 k.2, qotpMatrix_mem_unitaryGroup k.1 k.2⟩).norm_map ψ

/-- Pure-state `qOTP` decryption preserves norms. -/
theorem norm_qotpDecState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    ‖qotpDecState k ψ‖ = ‖ψ‖ :=
  (unitaryEquiv ⟨pauliString k.2 k.1, pauliString_mem_unitaryGroup k.2 k.1⟩).norm_map ψ

/-- **Pure-state `qOTP` correctness** (`main.tex:116-120`): decrypting an encrypted pure state
with the same key recovers the original state identically. -/
theorem qotpDecState_qotpEncState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    qotpDecState k (qotpEncState k ψ) = ψ := by
  ext y
  change (pauliString k.2 k.1 *ᵥ (qotpMatrix k.1 k.2 *ᵥ ψ.ofLp)) y = ψ.ofLp y
  rw [mulVec_mulVec, ← conjTranspose_qotpMatrix, conjTranspose_qotpMatrix_mul_self, one_mulVec]

/-- Explicit action of `qOTP` encryption on a computational basis state:
`Z^b X^a |x⟩ = (-1)^(b · (x + a)) |x + a⟩`. -/
theorem qotpEncState_ket (b a x : ι → Bool) :
    qotpEncState (b, a) (ket x) = (signVal (b ⬝ᵥ (x + a)) : ℂ) • ket (x + a) := by
  ext y
  change (qotpMatrix b a *ᵥ (ket x).ofLp) y =
    ((signVal (b ⬝ᵥ (x + a)) : ℂ) • ket (x + a)).ofLp y
  rw [qotpMatrix, ← mulVec_mulVec]
  have h1 : (pauliXPow a *ᵥ (ket x).ofLp) = (ket (x + a)).ofLp := by
    ext w
    simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true, pauliXPow_apply]
    have heq : (x = w + a) ↔ (w = x + a) := by
      constructor <;> rintro rfl <;> simp
    exact if_congr heq rfl rfl
  rw [h1]
  simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, pauliZPow_apply, PiLp.smul_apply, smul_eq_mul]

/-- Explicit action of `qOTP` decryption on a computational basis state:
`X^a Z^b |y⟩ = (-1)^(b · y) |y + a⟩`. -/
theorem qotpDecState_ket (b a y : ι → Bool) :
    qotpDecState (b, a) (ket y) = (signVal (b ⬝ᵥ y) : ℂ) • ket (y + a) := by
  ext z
  change (pauliString a b *ᵥ (ket y).ofLp) z =
    ((signVal (b ⬝ᵥ y) : ℂ) • ket (y + a)).ofLp z
  simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, pauliString_apply, PiLp.smul_apply, smul_eq_mul]
  have heq : (y = z + a) ↔ (z = y + a) := by
    constructor <;> rintro rfl <;> simp
  by_cases hz : z = y + a
  · subst hz
    simp
  · have hy : y ≠ z + a := fun h => hz (heq.mp h)
    simp [hz, hy]

/-- `qOTP` encryption on density matrices: `ρ ↦ (Z^b X^a) ρ (Z^b X^a)ᴴ`. -/
noncomputable def qotpEnc (k : (ι → Bool) × (ι → Bool)) (ρ : OneTimePad.Op ι) :
    OneTimePad.Op ι :=
  qotpMatrix k.1 k.2 * ρ * (qotpMatrix k.1 k.2)ᴴ

/-- `qOTP` decryption on density matrices: `σ ↦ (Z^b X^a)ᴴ σ (Z^b X^a)`. -/
noncomputable def qotpDec (k : (ι → Bool) × (ι → Bool)) (σ : OneTimePad.Op ι) :
    OneTimePad.Op ι :=
  (qotpMatrix k.1 k.2)ᴴ * σ * qotpMatrix k.1 k.2

/-- Because `Z^b X^a = ± X^a Z^b` with real sign `±1`, density-matrix conjugation under the paper's
`Z^b X^a` convention coincides identically with `Cslib.Crypto.Protocols.Quantum.OneTimePad.encrypt`
on swapped key `(a, b)`. -/
theorem qotpEnc_eq_oneTimePad_encrypt (b a : ι → Bool) (ρ : OneTimePad.Op ι) :
    qotpEnc (b, a) ρ = OneTimePad.encrypt (a, b) ρ := by
  simp only [qotpEnc, qotpMatrix_eq_smul_pauliString, OneTimePad.encrypt_def,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [hsq, one_smul]

/-- Density-matrix decryption under `Z^b X^a` coincides with `OneTimePad.decrypt (a, b)`. -/
theorem qotpDec_eq_oneTimePad_decrypt (b a : ι → Bool) (σ : OneTimePad.Op ι) :
    qotpDec (b, a) σ = OneTimePad.decrypt (a, b) σ := by
  simp only [qotpDec, qotpMatrix_eq_smul_pauliString, OneTimePad.decrypt_def,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [hsq, one_smul]

/-- **Density-matrix `qOTP` correctness**: decrypting an encrypted density matrix recovers `ρ`. -/
theorem qotpDec_qotpEnc (k : (ι → Bool) × (ι → Bool)) (ρ : OneTimePad.Op ι) :
    qotpDec k (qotpEnc k ρ) = ρ := by
  rcases k with ⟨b, a⟩
  rw [qotpEnc_eq_oneTimePad_encrypt, qotpDec_eq_oneTimePad_decrypt]
  exact OneTimePad.decrypt_encrypt (a, b) ρ

/-- `qOTP` encryption preserves density matrices. -/
theorem isDensityMatrix_qotpEnc {ρ : OneTimePad.Op ι} (hρ : IsDensityMatrix ρ)
    (k : (ι → Bool) × (ι → Bool)) : IsDensityMatrix (qotpEnc k ρ) := by
  rcases k with ⟨b, a⟩
  rw [qotpEnc_eq_oneTimePad_encrypt]
  exact OneTimePad.isDensityMatrix_encrypt hρ (a, b)

/-- `qOTP` encryption of a pure-state density matrix `|ψ⟩⟨ψ|` equals `|qotpEncState k ψ⟩⟨...|`. -/
theorem qotpEnc_pureState (k : (ι → Bool) × (ι → Bool))
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    qotpEnc k (pureState ψ) = pureState (qotpEncState k ψ) := by
  ext y z
  simp only [qotpEnc, pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change ∑ w, (∑ u, qotpMatrix k.1 k.2 y u * (ψ.ofLp u * star (ψ.ofLp w))) *
      star (qotpMatrix k.1 k.2 z w) =
    (qotpMatrix k.1 k.2 *ᵥ ψ.ofLp) y * star ((qotpMatrix k.1 k.2 *ᵥ ψ.ofLp) z)
  simp only [mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The key-averaged ciphertext state of `qOTP` over all uniformly random `2|ι|`-bit keys. -/
noncomputable def qotpAverageCiphertext (ρ : OneTimePad.Op ι) : OneTimePad.Op ι :=
  (Fintype.card ((ι → Bool) × (ι → Bool)) : ℂ)⁻¹ • ∑ k, qotpEnc k ρ

/-- The key-averaged ciphertext state of `Z^b X^a` equals `OneTimePad.averageCiphertext`. -/
theorem qotpAverageCiphertext_eq_oneTimePad (ρ : OneTimePad.Op ι) :
    qotpAverageCiphertext ρ = OneTimePad.averageCiphertext ρ := by
  rw [qotpAverageCiphertext, OneTimePad.averageCiphertext_def]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm (ι → Bool) (ι → Bool)) _ _ fun ⟨b, a⟩ =>
    qotpEnc_eq_oneTimePad_encrypt b a ρ

/-- **Information-theoretic secrecy of `qOTP`** (Boykin–Roychowdhury 2003, cited
`main.tex:104,240`): for every density matrix `ρ`, the key-averaged ciphertext is the maximally
mixed state `I / 2ⁿ`. -/
theorem qotp_averageCiphertext_eq {ρ : OneTimePad.Op ι} (hρ : IsDensityMatrix ρ) :
    qotpAverageCiphertext ρ = (2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι) := by
  rw [qotpAverageCiphertext_eq_oneTimePad]
  exact OneTimePad.averageCiphertext_eq hρ

/-- **Perfect secrecy of `qOTP`**: any two plaintext states yield identical key-averaged
ciphertexts. -/
theorem qotp_perfect_secrecy {ρ ρ' : OneTimePad.Op ι}
    (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ') :
    qotpAverageCiphertext ρ = qotpAverageCiphertext ρ' := by
  rw [qotp_averageCiphertext_eq hρ, qotp_averageCiphertext_eq hρ']

/-- `qOTP` encryption on the first register of a joint state with an arbitrary reference system
`κ`. -/
noncomputable def qotpEncWith [Fintype κ] [DecidableEq κ]
    (k : (ι → Bool) × (ι → Bool))
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ :=
  (qotpMatrix k.1 k.2 ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (qotpMatrix k.1 k.2 ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ

/-- `qotpEncWith` coincides with `OneTimePad.encryptWith` on swapped key `(a, b)`. -/
theorem qotpEncWith_eq_oneTimePad [Fintype κ] [DecidableEq κ] (b a : ι → Bool)
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    qotpEncWith (b, a) ρ = OneTimePad.encryptWith (a, b) ρ := by
  simp only [qotpEncWith, qotpMatrix_eq_smul_pauliString, OneTimePad.encryptWith_def,
    Matrix.smul_kronecker, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [hsq, one_smul]

/-- Key-averaged joint ciphertext state of `qOTP` with an arbitrary reference system `κ`. -/
noncomputable def qotpAverageCiphertextWith [Fintype κ] [DecidableEq κ]
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ :=
  (Fintype.card ((ι → Bool) × (ι → Bool)) : ℂ)⁻¹ • ∑ k, qotpEncWith k ρ

/-- **Entanglement-resistant secrecy of `qOTP`**: averaging over a uniform key decouples the
ciphertext register as `I / 2ⁿ ⊗ Tr_A ρ`. -/
theorem qotp_averageCiphertextWith_eq [Fintype κ] [DecidableEq κ]
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    qotpAverageCiphertextWith ρ =
      ((2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι)) ⊗ₖ partialTraceLeft ρ := by
  rw [qotpAverageCiphertextWith, OneTimePad.card_key]
  have hsum : ∑ k : (ι → Bool) × (ι → Bool), qotpEncWith k ρ =
      ∑ a : ι → Bool, ∑ b : ι → Bool,
        (pauliString a b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
          (pauliString a b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
    calc ∑ k : (ι → Bool) × (ι → Bool), qotpEncWith k ρ
        = ∑ k : (ι → Bool) × (ι → Bool), OneTimePad.encryptWith k ρ :=
          Fintype.sum_equiv (Equiv.prodComm (ι → Bool) (ι → Bool)) _ _ fun ⟨b, a⟩ =>
            qotpEncWith_eq_oneTimePad b a ρ
      _ = ∑ a : ι → Bool, ∑ b : ι → Bool, OneTimePad.encryptWith (a, b) ρ :=
          Fintype.sum_prod_type _
      _ = _ := by simp only [OneTimePad.encryptWith_def]
  rw [hsum, sum_pauliTwirl_kronecker_one, smul_smul, smul_kronecker]
  congr 1
  push_cast
  rw [show (4 : ℂ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι by
    rw [← mul_pow]; norm_num]
  field_simp

/-- Any two joint states with the same reduced state on the reference system yield identical
key-averaged joint `qOTP` ciphertexts. -/
theorem qotp_perfect_secrecy_with_ref [Fintype κ] [DecidableEq κ]
    {ρ ρ' : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ}
    (h : partialTraceLeft ρ = partialTraceLeft ρ') :
    qotpAverageCiphertextWith ρ = qotpAverageCiphertextWith ρ' := by
  rw [qotp_averageCiphertextWith_eq, qotp_averageCiphertextWith_eq, h]

/-- **Two-message independent `qOTP` secrecy**: encrypting a two-register state on `ι₁ ⊕ ι₂`
(such as `|l⟩` and `|V(x)⟩` in `qOLE`) with independent uniform keys produces the maximally mixed
state on the combined register, even in the presence of an arbitrary reference system `κ`. -/
theorem qotp_two_register_perfect_secrecy {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ] [DecidableEq κ]
    {ρ ρ' : Matrix (((ι₁ ⊕ ι₂) → Bool) × κ) (((ι₁ ⊕ ι₂) → Bool) × κ) ℂ}
    (h : partialTraceLeft ρ = partialTraceLeft ρ') :
    qotpAverageCiphertextWith ρ = qotpAverageCiphertextWith ρ' :=
  qotp_perfect_secrecy_with_ref h

end QOTP

/-! ### MSB-first Binary Encoding of `ZMod p` -/

section BinaryEncoding

/-- MSB-first bijection between `k`-bit strings and `Fin (2 ^ k)`, matching the bit-string
ordering of the toy example (`main.tex:173-198`, e.g., `3 ↦ 011`, `2 ↦ 010`, `5 ↦ 101`). -/
def bitsEquivFinMSB (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.piCongrLeft' (fun _ => Bool) Fin.revPerm).trans (equivFin k)

/-- The unsigned MSB-first value of `x : Fin k → Bool` equals the LSB-first value of
`x ∘ Fin.rev`. -/
theorem bitsEquivFinMSB_val (k : ℕ) (x : Fin k → Bool) :
    (bitsEquivFinMSB k x : ℕ) = (equivFin k (x ∘ Fin.rev) : ℕ) := by
  rfl

/-- Encode an element `x : ZMod p` as a `k`-bit string (MSB-first) whenever `p ≤ 2 ^ k`. -/
def encodeZMod {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (x : ZMod p) : Fin k → Bool :=
  (bitsEquivFinMSB k).symm ⟨x.val, lt_of_lt_of_le x.val_lt hp⟩

/-- The MSB-first unsigned value of `encodeZMod hp x` equals `x.val`. -/
theorem bitsEquivFinMSB_encodeZMod {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (x : ZMod p) :
    (bitsEquivFinMSB k (encodeZMod hp x) : ℕ) = x.val := by
  simp only [encodeZMod, Equiv.apply_symm_apply]

/-- Decode a `k`-bit string (MSB-first) back into `ZMod p`. -/
def decodeZMod (p : ℕ) {k : ℕ} (bs : Fin k → Bool) : ZMod p :=
  ((bitsEquivFinMSB k bs : ℕ) : ZMod p)

/-- Encoding followed by decoding is the identity on `ZMod p`. -/
theorem decodeZMod_encodeZMod {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (x : ZMod p) :
    decodeZMod p (encodeZMod hp x) = x := by
  simp only [decodeZMod, bitsEquivFinMSB_encodeZMod, ZMod.natCast_zmod_val]

/-- `encodeZMod` is injective whenever `p ≤ 2 ^ k`. -/
theorem encodeZMod_injective {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) :
    Function.Injective (encodeZMod hp) :=
  Function.LeftInverse.injective (decodeZMod_encodeZMod hp)

/-- Encode a pair of `ZMod p` elements `(a, b)` (e.g. coefficients of a linear function `ax + b`,
or `(d, g)`) as a `(k + k)`-bit string. -/
def encodeZModPair {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (ab : ZMod p × ZMod p) :
    Fin (k + k) → Bool :=
  Fin.append (encodeZMod hp ab.1) (encodeZMod hp ab.2)

/-- `encodeZModPair` concatenates the MSB-first encodings of `ab.1` and `ab.2`. -/
theorem encodeZModPair_eq_append {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (ab : ZMod p × ZMod p) :
    encodeZModPair hp ab = Fin.append (encodeZMod hp ab.1) (encodeZMod hp ab.2) := by
  rfl

/-- Decode a `(k + k)`-bit string back into a pair of `ZMod p` elements. -/
def decodeZModPair (p : ℕ) {k : ℕ} (bs : Fin (k + k) → Bool) : ZMod p × ZMod p :=
  (decodeZMod p (fstBits bs), decodeZMod p (sndBits bs))

/-- Pair encoding followed by decoding is the identity on `ZMod p × ZMod p`. -/
theorem decodeZModPair_encodeZModPair {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k)
    (ab : ZMod p × ZMod p) :
    decodeZModPair p (encodeZModPair hp ab) = ab := by
  rcases ab with ⟨a, b⟩
  simp only [decodeZModPair, encodeZModPair, fstBits_append, sndBits_append,
    decodeZMod_encodeZMod]

/-- Measuring a computational basis state `|x⟩` returns `x` with probability `1`. -/
theorem measure_ket_eq_pure {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    Cslib.Quantum.measure (ket x) (norm_ket x) = PMF.pure x := by
  ext y
  rw [Cslib.Quantum.measure_apply, PMF.pure_apply, ket_apply]
  split_ifs with h <;> simp

/-- Computational-basis measurement of the encoded quantum state `|encodeZMod hp x⟩` recovers
`encodeZMod hp x` with probability `1`. -/
theorem measure_ket_encodeZMod {p k : ℕ} [NeZero p] (hp : p ≤ 2 ^ k) (x : ZMod p) :
    Cslib.Quantum.measure (ket (encodeZMod hp x)) (norm_ket _) = PMF.pure (encodeZMod hp x) :=
  measure_ket_eq_pure (encodeZMod hp x)

end BinaryEncoding

/-! ### BB84 Decoy Photons, Product States, and Decoy Interleaving -/

section BB84

/-- The four BB84 decoy photon states `{|0⟩, |1⟩, |+⟩, |-⟩}` (`main.tex:136,208,234`). -/
inductive BB84State : Type
  /-- Computational basis state `|0⟩`. -/
  | zero
  /-- Computational basis state `|1⟩`. -/
  | one
  /-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
  | plus
  /-- Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
  | minus
  deriving DecidableEq, Repr

instance : Fintype BB84State where
  elems := {.zero, .one, .plus, .minus}
  complete := fun s => by cases s <;> simp

/-- Cardinality of the four-element BB84 decoy alphabet. -/
theorem card_bb84State : Fintype.card BB84State = 4 := rfl

/-- Single-qubit state vector `Qubits 1` for each BB84 state `{|0⟩, |1⟩, |+⟩, |-⟩}`. -/
noncomputable def bb84Ket : BB84State → Qubits 1
  | .zero => ket (fun _ : Fin 1 => false)
  | .one => ket (fun _ : Fin 1 => true)
  | .plus =>
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 1 => false) + ket (fun _ : Fin 1 => true))
  | .minus =>
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 1 => false) - ket (fun _ : Fin 1 => true))

/-- Coordinate amplitude of `|0⟩`. -/
@[simp]
theorem bb84Ket_zero_apply (x : Fin 1 → Bool) :
    (bb84Ket .zero).ofLp x = if x 0 = false then 1 else 0 := by
  simp only [bb84Ket, ket_apply]
  have heq : (x = fun _ => false) ↔ x 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  exact if_congr heq rfl rfl

/-- Coordinate amplitude of `|1⟩`. -/
@[simp]
theorem bb84Ket_one_apply (x : Fin 1 → Bool) :
    (bb84Ket .one).ofLp x = if x 0 = true then 1 else 0 := by
  simp only [bb84Ket, ket_apply]
  have heq : (x = fun _ => true) ↔ x 0 = true :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  exact if_congr heq rfl rfl

/-- Coordinate amplitude of `|+⟩`. -/
@[simp]
theorem bb84Ket_plus_apply (x : Fin 1 → Bool) :
    (bb84Ket .plus).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp only [bb84Ket, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  have h0 : (x = fun _ => false) ↔ x 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  have h1 : (x = fun _ => true) ↔ x 0 = true :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
  cases x 0 <;> simp

/-- Coordinate amplitude of `|-⟩`. -/
@[simp]
theorem bb84Ket_minus_apply (x : Fin 1 → Bool) :
    (bb84Ket .minus).ofLp x =
      if x 0 = true then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp only [bb84Ket, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ket_apply]
  have h0 : (x = fun _ => false) ↔ x 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  have h1 : (x = fun _ => true) ↔ x 0 = true :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
  cases x 0 <;> simp

/-- Every BB84 state has unit norm. -/
theorem norm_bb84Ket (s : BB84State) : ‖bb84Ket s‖ = 1 := by
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
    Bool.false_ne_true (congrFun h 0)
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have huf : e.symm false = fun _ : Fin 1 => false := funext fun i => by fin_cases i; rfl
  have hut : e.symm true = fun _ : Fin 1 => true := funext fun i => by fin_cases i; rfl
  cases s with
  | zero => exact norm_ket (fun _ : Fin 1 => false)
  | one => exact norm_ket (fun _ : Fin 1 => true)
  | plus =>
    have hsq : ‖bb84Ket .plus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← Fintype.sum_equiv e.symm (fun b => ‖(bb84Ket .plus).ofLp (e.symm b)‖ ^ 2) _
        (fun _ => rfl), Fintype.sum_bool, huf, hut]
      have h0 : (bb84Ket .plus).ofLp (fun _ : Fin 1 => false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [bb84Ket, ket_apply, hne]
      have h1 : (bb84Ket .plus).ofLp (fun _ : Fin 1 => true) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [bb84Ket, ket_apply, hne.symm]
      rw [h0, h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (bb84Ket .plus)]
  | minus =>
    have hsq : ‖bb84Ket .minus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← Fintype.sum_equiv e.symm (fun b => ‖(bb84Ket .minus).ofLp (e.symm b)‖ ^ 2) _
        (fun _ => rfl), Fintype.sum_bool, huf, hut]
      have h0 : (bb84Ket .minus).ofLp (fun _ : Fin 1 => false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [bb84Ket, ket_apply, hne]
      have h1 : (bb84Ket .minus).ofLp (fun _ : Fin 1 => true) = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [bb84Ket, ket_apply, hne.symm]
      rw [h0, h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (bb84Ket .minus)]

/-- Inner product between computational and Hadamard BB84 states: `⟨0|+⟩ = 1 / √2`. -/
theorem inner_bb84_zero_plus :
    @inner ℂ (Qubits 1) _ (bb84Ket .zero) (bb84Ket .plus) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
    Bool.false_ne_true (congrFun h 0)
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have huf : e.symm false = fun _ : Fin 1 => false := funext fun i => by fin_cases i; rfl
  have hut : e.symm true = fun _ : Fin 1 => true := funext fun i => by fin_cases i; rfl
  rw [PiLp.inner_apply]
  rw [← Fintype.sum_equiv e.symm
    (fun b => @inner ℂ ℂ _ ((bb84Ket .zero).ofLp (e.symm b)) ((bb84Ket .plus).ofLp (e.symm b))) _
    (fun _ => rfl), Fintype.sum_bool, huf, hut]
  simp [bb84Ket, ket_apply, hne, hne.symm]

/-- Non-orthogonality of BB84 states (`main.tex:231`): `⟨0|+⟩ ≠ 0`. -/
theorem inner_bb84_zero_plus_ne_zero :
    @inner ℂ (Qubits 1) _ (bb84Ket .zero) (bb84Ket .plus) ≠ 0 := by
  rw [inner_bb84_zero_plus]
  exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- The tensor product `⨂_{i : Fin m} φ i` of `m` single-qubit states in `Qubits m`. -/
noncomputable def tensorProductQubits {m : ℕ} (φ : Fin m → Qubits 1) : Qubits m :=
  WithLp.toLp 2 (fun x : Fin m → Bool => ∏ i : Fin m, (φ i).ofLp (fun _ => x i))

/-- Amplitude of `tensorProductQubits φ` on basis string `x`. -/
theorem tensorProductQubits_apply {m : ℕ} (φ : Fin m → Qubits 1) (x : Fin m → Bool) :
    (tensorProductQubits φ).ofLp x = ∏ i : Fin m, (φ i).ofLp (fun _ => x i) := by
  rfl

/-- Tensoring computational-basis single qubits `|x i⟩` gives the `m`-qubit basis state `|x⟩`. -/
theorem tensorProductQubits_ket {m : ℕ} (x : Fin m → Bool) :
    tensorProductQubits (fun i => ket (fun _ => x i)) = ket x := by
  ext y
  rw [tensorProductQubits_apply, ket_apply]
  by_cases h : y = x
  · subst h
    simp [ket_apply]
  · rw [ite_eq_right (fun h' => False.elim (h h'))]
    have hex : ∃ i, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ket_apply, ite_eq_right]
    intro heq
    exact False.elim (hi (congrFun heq 0))

/-- Single-qubit `qOTP` encryption `Z^b X^a` on `Qubits 1`. -/
noncomputable def qotpEncSingle (b a : Bool) (ψ : Qubits 1) : Qubits 1 :=
  qotpEncState (fun _ => b, fun _ => a) ψ

/-- Single-qubit `qOTP` decryption `X^a Z^b` on `Qubits 1`. -/
noncomputable def qotpDecSingle (b a : Bool) (ψ : Qubits 1) : Qubits 1 :=
  qotpDecState (fun _ => b, fun _ => a) ψ

/-- Single-qubit `qOTP` decryption inverts encryption. -/
theorem qotpDecSingle_qotpEncSingle (b a : Bool) (ψ : Qubits 1) :
    qotpDecSingle b a (qotpEncSingle b a ψ) = ψ :=
  qotpDecState_qotpEncState (fun _ => b, fun _ => a) ψ

/-- Single-qubit `qOTP` action on a basis state `|x⟩`:
`Z^b X^a |x⟩ = (-1)^(b ∧ (x ⊕ a)) |x ⊕ a⟩`. -/
theorem qotpEncSingle_ket (b a x : Bool) :
    qotpEncSingle b a (ket (fun _ => x)) =
      (signVal (b && (x ^^ a)) : ℂ) • ket (fun _ => x ^^ a) := by
  unfold qotpEncSingle
  rw [qotpEncState_ket]
  have hsum : (fun _ : Fin 1 => x) + (fun _ : Fin 1 => a) = fun _ => x ^^ a := rfl
  have hdot : (fun _ : Fin 1 => b) ⬝ᵥ (fun _ : Fin 1 => x ^^ a) = (b && (x ^^ a)) := by
    simp only [dotProduct, Fin.sum_univ_one]
    rfl
  rw [hsum, hdot]

/-- Applying `qotpEncState (b, a)` to a product of `m` single-qubit basis states equals the
tensor product of qubitwise `qotpEncSingle (b i) (a i)` encryptions (`main.tex:114`). -/
theorem tensorProductQubits_qotpEncSingle_ket {m : ℕ} (b a x : Fin m → Bool) :
    tensorProductQubits (fun i => qotpEncSingle (b i) (a i) (ket (fun _ => x i))) =
      qotpEncState (b, a) (ket x) := by
  ext y
  rw [tensorProductQubits_apply, qotpEncState_ket, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hprod : (∏ i : Fin m, (qotpEncSingle (b i) (a i) (ket (fun _ => x i))).ofLp
      (fun _ => y i)) =
      (∏ i : Fin m, (signVal (b i && (x i ^^ a i)) : ℂ)) *
        (∏ i : Fin m, if (fun _ : Fin 1 => y i) = (fun _ : Fin 1 => x i ^^ a i) then (1 : ℂ)
          else 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [qotpEncSingle_ket, PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [hprod]
  have hsign : (∏ i : Fin m, (signVal (b i && (x i ^^ a i)) : ℂ)) =
      (signVal (b ⬝ᵥ (x + a)) : ℂ) := by
    have hreal : (∏ i : Fin m, signVal (b i && (x i ^^ a i))) = signVal (b ⬝ᵥ (x + a)) := by
      have haux : ∀ (s : Finset (Fin m)) (f : Fin m → Bool),
          (∏ i ∈ s, signVal (f i)) = signVal (∑ i ∈ s, f i) := by
        intro s f
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact signVal_false.symm
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
          exact (signVal_xor _ _).symm
      exact haux Finset.univ (fun i => b i && (x i ^^ a i))
    exact_mod_cast hreal
  rw [hsign]
  by_cases hy : y = x + a
  · subst hy
    have hone : (∏ i : Fin m,
        if (fun _ : Fin 1 => (x + a) i) = (fun _ : Fin 1 => x i ^^ a i) then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by
        have hi : (fun _ : Fin 1 => (x + a) i) = (fun _ : Fin 1 => x i ^^ a i) := rfl
        simp only [hi, ↓reduceIte]
    simp only [hone, ↓reduceIte, mul_one]
  · rw [ite_eq_right (fun h' => False.elim (hy h')), mul_zero]
    have hex : ∃ i, y i ≠ (x i ^^ a i) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hex with ⟨i, hi⟩
    have hzero : (∏ j : Fin m,
        if (fun _ : Fin 1 => y j) = (fun _ : Fin 1 => x j ^^ a j) then (1 : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_right]
      intro h
      exact False.elim (hi (congrFun h 0))
    rw [hzero, mul_zero]

/-- A decoy-insertion layout partitioning `m + δ` photon positions into `m` payload positions and
`δ` decoy positions (`main.tex:136,139,147,150`). -/
@[ext]
structure DecoyFrame (m δ : ℕ) where
  /-- Bijection splitting the `m + δ` positions into `m` payload and `δ` decoy slots. -/
  equiv : Fin m ⊕ Fin δ ≃ Fin (m + δ)

/-- Insert `δ` BB84 decoy photons into an `m`-qubit payload stream according to `frame`. -/
noncomputable def insertDecoys {m δ : ℕ} (frame : DecoyFrame m δ)
    (payload : Fin m → Qubits 1) (decoys : Fin δ → BB84State) : Fin (m + δ) → Qubits 1 :=
  fun j =>
    match frame.equiv.symm j with
    | .inl i => payload i
    | .inr d => bb84Ket (decoys d)

/-- Discard all decoy photons from an `(m + δ)`-photon stream, recovering the `m` payload qubits. -/
noncomputable def discardDecoys {m δ : ℕ} (frame : DecoyFrame m δ)
    (stream : Fin (m + δ) → Qubits 1) : Fin m → Qubits 1 :=
  fun i => stream (frame.equiv (.inl i))

/-- Extract the `δ` decoy photons from an `(m + δ)`-photon stream for eavesdropping checks. -/
noncomputable def extractDecoys {m δ : ℕ} (frame : DecoyFrame m δ)
    (stream : Fin (m + δ) → Qubits 1) : Fin δ → Qubits 1 :=
  fun d => stream (frame.equiv (.inr d))

/-- Discarding decoy photons after insertion recovers the exact payload sequence. -/
@[simp]
theorem discardDecoys_insertDecoys {m δ : ℕ} (frame : DecoyFrame m δ)
    (payload : Fin m → Qubits 1) (decoys : Fin δ → BB84State) :
    discardDecoys frame (insertDecoys frame payload decoys) = payload := by
  ext i
  simp [discardDecoys, insertDecoys]

/-- Extracting decoy photons after insertion recovers the exact decoy states. -/
@[simp]
theorem extractDecoys_insertDecoys {m δ : ℕ} (frame : DecoyFrame m δ)
    (payload : Fin m → Qubits 1) (decoys : Fin δ → BB84State) :
    extractDecoys frame (insertDecoys frame payload decoys) = fun d => bb84Ket (decoys d) := by
  ext d
  simp [extractDecoys, insertDecoys]

end BB84

end Papers.arxiv_2312_16318
