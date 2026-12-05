module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Kazemian, Markus Helfert, "A
   lightweight Encryption Method For Privacy-Preserving in Process Mining", arXiv:2304.03579,
   https://arxiv.org/abs/2304.03579, DOI:
   https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03579.Haar
public import Papers.arxiv_2304_03579.WalshHadamard

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Transform Encryption (HTE), Algorithm 2, and Multi-Organization System Model

This module formalizes Section 3 (System Model, `main.tex:207-213`), Section 4 (Proposed Method,
Equations and, zero padding, timestamp/character encodings, and
Algorithm 2, `main.tex:214-327`), and Section 5.1 (healthcare event-log examples in Tables 1–2,
`main.tex:250-302`, `main.tex:350-357`) of Kazemian and Helfert (`arXiv:2304.03579`), alongside
the Walsh-Hadamard Encryption (WHE) baseline.

## Main definitions

* `Papers.arxiv_2304_03579.zeroPad` and `Papers.arxiv_2304_03579.unpad`: zero-padding of a
  vector of length `m ≤ 2 ^ l` to length `2 ^ l` and its left inverse (`main.tex:234, 319-321`).
* `Papers.arxiv_2304_03579.hteEncrypt` and `Papers.arxiv_2304_03579.hteDecrypt`: HTE
  encryption `y = (ζ / √(2^l)) H̃_{2^l} x` and decryption `x = (1 / (ζ √(2^l))) H̃_{2^l}ᵀ y`
  (Equations and, `main.tex:217-249`).
* `Papers.arxiv_2304_03579.algorithm2Encrypt` and `Papers.arxiv_2304_03579.algorithm2Decrypt`:
  end-to-end Algorithm 2 with zero-padding (`main.tex:310-327`).
* `Papers.arxiv_2304_03579.timestampMinutes` and `Papers.arxiv_2304_03579.alphabeticalCode`:
  timestamp-offset and alphabetical-order numerical encodings (`main.tex:303-307`).
* `Papers.arxiv_2304_03579.orgColumnEncrypt` and `Papers.arxiv_2304_03579.orgColumnDecrypt`:
  multi-organization event-log column encryption (`main.tex:207-213`).
* `Papers.arxiv_2304_03579.wheEncrypt` and `Papers.arxiv_2304_03579.wheDecrypt`:
  Walsh-Hadamard encryption and decryption.

## Main results

* `Papers.arxiv_2304_03579.hteDecrypt_hteEncrypt` and
  `Papers.arxiv_2304_03579.hteEncrypt_hteDecrypt`: exact invertibility of HTE for any nonzero
  private key `ζ ≠ 0`.
* `Papers.arxiv_2304_03579.algorithm2Decrypt_algorithm2Encrypt`: exact round-trip recovery for
  Algorithm 2 with zero padding.
* `Papers.arxiv_2304_03579.hteEncrypt_zero_not_injective`,
  `Papers.arxiv_2304_03579.hteDoubleNorm_fails_recovery`, and
  `Papers.arxiv_2304_03579.hteUnnorm_fails_recovery`: counterexamples establishing the necessity
  of `ζ ≠ 0` and of the `√N`-scaled matrix convention `scaledHaarMatrix`.
* `Papers.arxiv_2304_03579.table1_caseID_encrypt`,
  `Papers.arxiv_2304_03579.table1_activity_encrypt`,
  `Papers.arxiv_2304_03579.table1_heartRate_encrypt`,
  `Papers.arxiv_2304_03579.table1_tom_encrypt`,
  `Papers.arxiv_2304_03579.table2_cost_encrypt`, and
  `Papers.arxiv_2304_03579.table1_john_entry1_eq_three`: exact symbolic verification of the
  worked healthcare event log in Tables 1 and 2 (`main.tex:250-302`).
-/

public section

namespace Papers.arxiv_2304_03579

open Matrix

/-! ### Zero padding and encodings (Section 4, `main.tex:234, 303-321`) -/

/-- Zero-pad a vector of length `m ≤ 2 ^ l` with `2 ^ l - m` trailing zeros
(`main.tex:234, 319-321`). -/
def zeroPad {m l : ℕ} (_ : m ≤ 2 ^ l) (x : Fin m → ℝ) : Fin (2 ^ l) → ℝ :=
  fun i ↦ if h : i.val < m then x ⟨i.val, h⟩ else 0

/-- Truncate a padded vector of length `2 ^ l` back to its leading `m ≤ 2 ^ l` entries. -/
def unpad {m l : ℕ} (hml : m ≤ 2 ^ l) (x : Fin (2 ^ l) → ℝ) : Fin m → ℝ :=
  fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hml⟩

/-- On indices `< m`, `zeroPad` reproduces the original entry. -/
theorem zeroPad_apply_lt {m l : ℕ} (hml : m ≤ 2 ^ l) (x : Fin m → ℝ) (i : Fin (2 ^ l))
    (hi : i.val < m) : zeroPad hml x i = x ⟨i.val, hi⟩ := by
  simp [zeroPad, hi]

/-- On indices `≥ m`, `zeroPad` produces `0`. -/
theorem zeroPad_apply_ge {m l : ℕ} (hml : m ≤ 2 ^ l) (x : Fin m → ℝ) (i : Fin (2 ^ l))
    (hi : m ≤ i.val) : zeroPad hml x i = 0 := by
  simp [zeroPad, not_lt.mpr hi]

/-- Truncating a zero-padded vector recovers the original vector identically. -/
@[simp]
theorem unpad_zeroPad {m l : ℕ} (hml : m ≤ 2 ^ l) (x : Fin m → ℝ) :
    unpad hml (zeroPad hml x) = x := by
  ext i
  simp [unpad, zeroPad, i.isLt]

/-- Timestamp encoding in minutes from the `00:00` time origin (`main.tex:305, 356`). -/
def timestampMinutes (hours minutes : ℕ) : ℝ :=
  ((60 * hours + minutes : ℕ) : ℝ)

/-- Verification of the worked timestamp example `10:20 - 00:00 = 620` minutes (`main.tex:356`). -/
theorem timestampMinutes_ten_twenty : timestampMinutes 10 20 = 620 := by
  norm_num [timestampMinutes]

/-- Alphabetical order encoding mapping ASCII Latin letters `'A'..'Z'` and `'a'..'z'` to `1..26`
and non-letters to `0` (`main.tex:307, 357`). -/
def alphabeticalCode (c : Char) : ℕ :=
  if 'A' ≤ c ∧ c ≤ 'Z' then c.toNat - 'A'.toNat + 1
  else if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 1
  else 0

/-- Verification of the worked word encoding `"Tom" ↦ [20, 15, 13]` (`main.tex:357`). -/
theorem alphabeticalCode_tom :
    [alphabeticalCode 'T', alphabeticalCode 'o', alphabeticalCode 'm'] = [20, 15, 13] := by
  decide

/-! ### HTE encryption, decryption, and invertibility -/

/-- **HTE Encryption** (Equation, `main.tex:217-231`):
`y = ζ * (1 / √(2 ^ l)) • (H̃_{2^l} *ᵥ x)`. -/
noncomputable def hteEncrypt (l : ℕ) (ζ : ℝ) (x : Fin (2 ^ l) → ℝ) : Fin (2 ^ l) → ℝ :=
  (ζ / Real.sqrt (2 ^ l : ℝ)) • (scaledHaarMatrix l *ᵥ x)

/-- **HTE Decryption** (Equation, `main.tex:235-249`):
`x = (1 / ζ) * (1 / √(2 ^ l)) • (H̃_{2^l}ᵀ *ᵥ y)`. -/
noncomputable def hteDecrypt (l : ℕ) (ζ : ℝ) (y : Fin (2 ^ l) → ℝ) : Fin (2 ^ l) → ℝ :=
  (ζ⁻¹ / Real.sqrt (2 ^ l : ℝ)) • ((scaledHaarMatrix l)ᵀ *ᵥ y)

/-- **Exact HTE decryption correctness** (Equations and,
`main.tex:217-249`): for any nonzero key `ζ ≠ 0`, `hteDecrypt l ζ (hteEncrypt l ζ x) = x`. -/
theorem hteDecrypt_hteEncrypt {l : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) (x : Fin (2 ^ l) → ℝ) :
    hteDecrypt l ζ (hteEncrypt l ζ x) = x := by
  unfold hteDecrypt hteEncrypt
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, scaledHaarMatrix_transpose_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hc : ζ⁻¹ / Real.sqrt (2 ^ l : ℝ) * (ζ / Real.sqrt (2 ^ l : ℝ)) * (2 ^ l : ℝ) = 1 := by
    have hsqrt_ne : Real.sqrt (2 ^ l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hζ, hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
  rw [hc, one_smul]

/-- **Right-invertibility of HTE**: for any nonzero private key `ζ ≠ 0`,
`hteEncrypt l ζ (hteDecrypt l ζ y) = y`. -/
theorem hteEncrypt_hteDecrypt {l : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) (y : Fin (2 ^ l) → ℝ) :
    hteEncrypt l ζ (hteDecrypt l ζ y) = y := by
  unfold hteEncrypt hteDecrypt
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, scaledHaarMatrix_mul_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hc : ζ / Real.sqrt (2 ^ l : ℝ) * (ζ⁻¹ / Real.sqrt (2 ^ l : ℝ)) * (2 ^ l : ℝ) = 1 := by
    have hsqrt_ne : Real.sqrt (2 ^ l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hζ, hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
  rw [hc, one_smul]

/-- HTE encryption with a nonzero private key is injective. -/
theorem hteEncrypt_injective {l : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) :
    Function.Injective (hteEncrypt l ζ) :=
  Function.LeftInverse.injective (hteDecrypt_hteEncrypt hζ)

/-- Decrypting with a mismatched nonzero key `ζ'` scales the plaintext by `ζ / ζ'`. -/
theorem hteDecrypt_wrong_key {l : ℕ} {ζ ζ' : ℝ} (hζ' : ζ' ≠ 0) (x : Fin (2 ^ l) → ℝ) :
    hteDecrypt l ζ' (hteEncrypt l ζ x) = (ζ / ζ') • x := by
  unfold hteDecrypt hteEncrypt
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, scaledHaarMatrix_transpose_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hsqrt_ne : Real.sqrt (2 ^ l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hc : ζ'⁻¹ / Real.sqrt (2 ^ l : ℝ) * (ζ / Real.sqrt (2 ^ l : ℝ)) * (2 ^ l : ℝ) =
      ζ / ζ' := by
    field_simp [hζ', hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
  rw [hc]

/-! ### Algorithm 2 and multi-organization system model (`main.tex:207-213, 310-327`) -/

/-- **Algorithm 2 encryption** (`main.tex:310-327`): zero-pad a length-`m ≤ 2 ^ l` numerical vector
to length `2 ^ l` and apply HTE encryption with private key `ζ`. -/
noncomputable def algorithm2Encrypt {m l : ℕ} (hml : m ≤ 2 ^ l) (ζ : ℝ) (x : Fin m → ℝ) :
    Fin (2 ^ l) → ℝ :=
  hteEncrypt l ζ (zeroPad hml x)

/-- **Algorithm 2 decryption**: apply HTE decryption with private key `ζ` and strip the trailing
`2 ^ l - m` padding entries. -/
noncomputable def algorithm2Decrypt {m l : ℕ} (hml : m ≤ 2 ^ l) (ζ : ℝ) (y : Fin (2 ^ l) → ℝ) :
    Fin m → ℝ :=
  unpad hml (hteDecrypt l ζ y)

/-- **End-to-end correctness of Algorithm 2**: for any `ζ ≠ 0` and `m ≤ 2 ^ l`, Algorithm 2
decryption recovers the original length-`m` plaintext vector exactly. -/
theorem algorithm2Decrypt_algorithm2Encrypt {m l : ℕ} (hml : m ≤ 2 ^ l) {ζ : ℝ} (hζ : ζ ≠ 0)
    (x : Fin m → ℝ) :
    algorithm2Decrypt hml ζ (algorithm2Encrypt hml ζ x) = x := by
  rw [algorithm2Decrypt, algorithm2Encrypt, hteDecrypt_hteEncrypt hζ, unpad_zeroPad]

/-- **Multi-organization event-log encryption** (Section 3, `main.tex:207-213`): each organization
`m : Fin M` encrypts its column vector with its own key `keys m`. -/
noncomputable def orgColumnEncrypt {M : ℕ} (l : ℕ) (keys : Fin M → ℝ)
    (cols : Fin M → Fin (2 ^ l) → ℝ) (m : Fin M) : Fin (2 ^ l) → ℝ :=
  hteEncrypt l (keys m) (cols m)

/-- **Multi-organization event-log decryption** at the trusted Process Mining point. -/
noncomputable def orgColumnDecrypt {M : ℕ} (l : ℕ) (keys : Fin M → ℝ)
    (ctCols : Fin M → Fin (2 ^ l) → ℝ) (m : Fin M) : Fin (2 ^ l) → ℝ :=
  hteDecrypt l (keys m) (ctCols m)

/-- **Multi-organization round-trip correctness**: when every organization holds a nonzero key,
the trusted PM point recovers all `M` columns identically. -/
theorem orgColumnDecrypt_orgColumnEncrypt {M : ℕ} (l : ℕ) {keys : Fin M → ℝ}
    (hkeys : ∀ m, keys m ≠ 0) (cols : Fin M → Fin (2 ^ l) → ℝ) :
    orgColumnDecrypt l keys (orgColumnEncrypt l keys cols) = cols := by
  funext m
  exact hteDecrypt_hteEncrypt (hkeys m) (cols m)

/-! ### Walsh-Hadamard Encryption (WHE) baseline -/

/-- **Walsh-Hadamard Encryption (WHE)**: `y = (ζ / √(2 ^ l)) • (H̄_{2^l} *ᵥ x)`. -/
noncomputable def wheEncrypt (l : ℕ) (ζ : ℝ) (x : Fin (2 ^ l) → ℝ) : Fin (2 ^ l) → ℝ :=
  (ζ / Real.sqrt (2 ^ l : ℝ)) • (walshHadamardMatrix l *ᵥ x)

/-- **Walsh-Hadamard Decryption**: `x = (1 / (ζ √(2 ^ l))) • (H̄_{2^l}ᵀ *ᵥ y)`. -/
noncomputable def wheDecrypt (l : ℕ) (ζ : ℝ) (y : Fin (2 ^ l) → ℝ) : Fin (2 ^ l) → ℝ :=
  (ζ⁻¹ / Real.sqrt (2 ^ l : ℝ)) • ((walshHadamardMatrix l)ᵀ *ᵥ y)

/-- **Exact WHE decryption correctness**: for any `ζ ≠ 0`,
`wheDecrypt l ζ (wheEncrypt l ζ x) = x`. -/
theorem wheDecrypt_wheEncrypt {l : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) (x : Fin (2 ^ l) → ℝ) :
    wheDecrypt l ζ (wheEncrypt l ζ x) = x := by
  unfold wheDecrypt wheEncrypt
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, walshHadamardMatrix_transpose,
    walshHadamardMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hsqrt_ne : Real.sqrt (2 ^ l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hc : ζ⁻¹ / Real.sqrt (2 ^ l : ℝ) * (ζ / Real.sqrt (2 ^ l : ℝ)) * (2 ^ l : ℝ) = 1 := by
    field_simp [hζ, hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
  rw [hc, one_smul]

/-! ### Sharpness and normalization counterexamples (`main.tex:217-249`) -/

/-- **Counterexample for `ζ = 0`** (`main.tex:232`): when the private key `ζ = 0`, HTE maps every
plaintext vector to `0` and is not injective. -/
theorem hteEncrypt_zero_not_injective (l : ℕ) : ¬Function.Injective (hteEncrypt l 0) := by
  intro hinj
  have h0 : hteEncrypt l 0 0 = hteEncrypt l 0 (fun _ ↦ 1) := by
    simp [hteEncrypt]
  have heq := hinj h0
  have h1 := congrFun heq ⟨0, Nat.two_pow_pos l⟩
  norm_num at h1

/-- **Counterexample to double normalization**: if the already-normalized matrix `normHaarMatrix`
(Equations (2)–(3)) is substituted into Equations (7)–(8) with the extra `1 / √N` factors,
round-trip decryption returns `(2 ^ l)⁻¹ • x`, which differs from `x` for all `l ≥ 1`, `x ≠ 0`. -/
theorem hteDoubleNorm_fails_recovery {l : ℕ} (hl : 1 ≤ l) {ζ : ℝ} (hζ : ζ ≠ 0)
    {x : Fin (2 ^ l) → ℝ} (hx : x ≠ 0) :
    (ζ⁻¹ / Real.sqrt (2 ^ l : ℝ)) •
      ((normHaarMatrix l)ᵀ *ᵥ ((ζ / Real.sqrt (2 ^ l : ℝ)) • (normHaarMatrix l *ᵥ x))) ≠ x := by
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, normHaarMatrix_transpose_mul,
    Matrix.one_mulVec]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hsqrt_ne : Real.sqrt (2 ^ l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hc : ζ⁻¹ / Real.sqrt (2 ^ l : ℝ) * (ζ / Real.sqrt (2 ^ l : ℝ)) = (2 ^ l : ℝ)⁻¹ := by
    field_simp [hζ, hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
  rw [hc]
  intro heq
  have hne : (2 ^ l : ℝ)⁻¹ ≠ 1 := by
    have h2 : (2 : ℝ) ≤ (2 ^ l : ℝ) := by
      have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hl
      exact_mod_cast this
    intro h1
    have : (2 ^ l : ℝ) = 1 := by
      have := congrArg Inv.inv h1
      simpa using this
    linarith
  have hsub : ((2 ^ l : ℝ)⁻¹ - 1) • x = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hzero
  · exact hne (sub_eq_zero.mp hzero)
  · exact hx hzero

/-- **Counterexample to un-normalized Equation (5) matrix in Equations (7)–(8)**:
substituting `unnormHaarMatrix 2` into Equations (7)–(8) on `x = ![1, 0, 0, 0]` with `ζ = 1`
returns entry `0` equal to `3 / 4 ≠ 1`. -/
theorem hteUnnorm_fails_recovery :
    let x : Fin (2 ^ 2) → ℝ := ![1, 0, 0, 0]
    let y := (1 / Real.sqrt (2 ^ 2 : ℝ)) • (unnormHaarMatrix 2 *ᵥ x)
    let x' := ((1 : ℝ)⁻¹ / Real.sqrt (2 ^ 2 : ℝ)) • ((unnormHaarMatrix 2)ᵀ *ᵥ y)
    x' ⟨0, by decide⟩ = 3 / 4 ∧ x' ≠ x := by
  intro x y x'
  have h00 : unnormHaarMatrix 2 0 0 = 1 :=
    unnormHaarMatrix_top_row 2 0
  have h10 : unnormHaarMatrix 2 1 0 = 1 := by
    rw [unnormHaarMatrix_succ_of_lt (by decide), unnormHaarMatrix_succ_of_ge (by decide)]
    norm_num
  have h20 : unnormHaarMatrix 2 2 0 = 1 := by
    rw [unnormHaarMatrix_succ_of_ge (by decide)]
    norm_num
  have h30 : unnormHaarMatrix 2 3 0 = 0 := by
    rw [unnormHaarMatrix_succ_of_ge (by decide)]
    norm_num
  have hmul : (unnormHaarMatrix 2 *ᵥ x) = ![1, 1, 1, 0] := by
    ext i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr (by decide : 4 = 2 ^ 2)),
      Fin.sum_univ_four]
    fin_cases i <;> simp [x, h00, h10, h20, h30]
  have hx0 : x' ⟨0, by decide⟩ = 3 / 4 := by
    have hx'_eq : x' = ((1 : ℝ)⁻¹ / Real.sqrt (2 ^ 2 : ℝ) * (1 / Real.sqrt (2 ^ 2 : ℝ))) •
        ((unnormHaarMatrix 2)ᵀ *ᵥ ![1, 1, 1, 0]) := by
      dsimp only [x', y]
      rw [Matrix.mulVec_smul, smul_smul, hmul]
    rw [hx'_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp (finCongr (by decide : 4 = 2 ^ 2)), Fin.sum_univ_four]
    have hsq : Real.sqrt (2 ^ 2 : ℝ) = 2 := Real.sqrt_sq (by norm_num)
    rw [hsq]
    change (1⁻¹ / 2) * (1 / 2) *
      (unnormHaarMatrix 2 0 0 * 1 + unnormHaarMatrix 2 1 0 * 1 +
       unnormHaarMatrix 2 2 0 * 1 + unnormHaarMatrix 2 3 0 * 0) = 3 / 4
    rw [h00, h10, h20, h30]
    norm_num
  refine ⟨hx0, ?_⟩
  intro heq
  have h := congrFun heq ⟨0, by decide⟩
  rw [hx0] at h
  norm_num [x] at h

/-! ### Exact verification of Tables 1 and 2 (`main.tex:250-302, 351-357`) -/

/-- Closed-form action of `scaledHaarMatrix 2` on a `4`-vector. -/
theorem scaledHaarMatrix_two_mulVec (x : Fin (2 ^ 2) → ℝ) :
    scaledHaarMatrix 2 *ᵥ x =
      ![x 0 + x 1 + x 2 + x 3,
        x 0 + x 1 - x 2 - x 3,
        Real.sqrt 2 * (x 0 - x 1),
        Real.sqrt 2 * (x 2 - x 3)] := by
  have h0 : ∀ j : Fin (2 ^ 2), scaledHaarMatrix 2 0 j = 1 :=
    scaledHaarMatrix_top_row 2
  have h1 : ∀ j : Fin (2 ^ 2),
      scaledHaarMatrix 2 1 j = if j.val / 2 = 0 then 1 else -1 := fun j ↦ by
    rw [scaledHaarMatrix_succ_of_lt (by decide), scaledHaarMatrix_succ_of_ge (by decide)]
    have hj : j.val < 4 := j.isLt
    have hdiv : (j.val / 2) / 2 = 0 := by omega
    have h1val : (1 : Fin (2 ^ 2)).val = 1 := rfl
    have hmod : (j.val / 2) % 2 = 0 ↔ j.val / 2 = 0 := by omega
    simp only [hdiv, h1val, pow_zero, Nat.sub_self, ↓reduceIte, Real.sqrt_one, one_mul, hmod]
  have h2 : ∀ j : Fin (2 ^ 2),
      scaledHaarMatrix 2 2 j = if j.val / 2 = 0 then Real.sqrt 2 * (if j.val % 2 = 0 then 1 else -1)
        else 0 := fun j ↦ by
    rw [scaledHaarMatrix_succ_of_ge (by decide)]
    norm_num
  have h3 : ∀ j : Fin (2 ^ 2),
      scaledHaarMatrix 2 3 j = if j.val / 2 = 1 then Real.sqrt 2 * (if j.val % 2 = 0 then 1 else -1)
        else 0 := fun j ↦ by
    rw [scaledHaarMatrix_succ_of_ge (by decide)]
    norm_num
  ext i
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr (by decide : 4 = 2 ^ 2)),
    Fin.sum_univ_four]
  fin_cases i
  · dsimp only
    change scaledHaarMatrix 2 0 0 * x 0 + scaledHaarMatrix 2 0 1 * x 1 +
        scaledHaarMatrix 2 0 2 * x 2 + scaledHaarMatrix 2 0 3 * x 3 =
      x 0 + x 1 + x 2 + x 3
    simp only [h0, one_mul]
  · dsimp only
    change scaledHaarMatrix 2 1 0 * x 0 + scaledHaarMatrix 2 1 1 * x 1 +
        scaledHaarMatrix 2 1 2 * x 2 + scaledHaarMatrix 2 1 3 * x 3 =
      x 0 + x 1 - x 2 - x 3
    simp only [h1]
    norm_num; ring
  · dsimp only
    change scaledHaarMatrix 2 2 0 * x 0 + scaledHaarMatrix 2 2 1 * x 1 +
        scaledHaarMatrix 2 2 2 * x 2 + scaledHaarMatrix 2 2 3 * x 3 =
      Real.sqrt 2 * (x 0 - x 1)
    simp only [h2]
    norm_num; ring
  · dsimp only
    change scaledHaarMatrix 2 3 0 * x 0 + scaledHaarMatrix 2 3 1 * x 1 +
        scaledHaarMatrix 2 3 2 * x 2 + scaledHaarMatrix 2 3 3 * x 3 =
      Real.sqrt 2 * (x 2 - x 3)
    simp only [h3]
    norm_num; ring

/-- Closed-form action of `scaledHaarMatrix 3` on an `8`-vector. -/
theorem scaledHaarMatrix_three_mulVec (x : Fin (2 ^ 3) → ℝ) :
    scaledHaarMatrix 3 *ᵥ x =
      ![x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7,
        x 0 + x 1 + x 2 + x 3 - x 4 - x 5 - x 6 - x 7,
        Real.sqrt 2 * (x 0 + x 1 - x 2 - x 3),
        Real.sqrt 2 * (x 4 + x 5 - x 6 - x 7),
        2 * (x 0 - x 1),
        2 * (x 2 - x 3),
        2 * (x 4 - x 5),
        2 * (x 6 - x 7)] := by
  let xpair : Fin (2 ^ 2) → ℝ := fun k ↦
    x ⟨2 * k.val, by omega⟩ + x ⟨2 * k.val + 1, by omega⟩
  have htop : ∀ i : Fin (2 ^ 2),
      (scaledHaarMatrix 3 *ᵥ x) ⟨i.val, by omega⟩ = (scaledHaarMatrix 2 *ᵥ xpair) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finPowTwoProdEquiv 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [finPowTwoProdEquiv_apply, Fin.val_zero, add_zero, Fin.val_one]
    rw [scaledHaarMatrix_succ_of_lt i.isLt ⟨2 * k.val, by omega⟩,
      scaledHaarMatrix_succ_of_lt i.isLt ⟨2 * k.val + 1, by omega⟩]
    have hk0 : (⟨2 * k.val / 2, by omega⟩ : Fin (2 ^ 2)) = k := by ext; dsimp; omega
    have hk1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (2 ^ 2)) = k := by ext; dsimp; omega
    rw [hk0, hk1]
    dsimp [xpair]
    ring
  have hbot : ∀ r : Fin (2 ^ 2),
      (scaledHaarMatrix 3 *ᵥ x) ⟨4 + r.val, by omega⟩ =
        2 * (x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩) := fun r ↦ by
    rw [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finPowTwoProdEquiv 2), Fintype.sum_prod_type]
    have hterm : ∀ k : Fin (2 ^ 2),
        ∑ b : Fin 2,
          scaledHaarMatrix 3 ⟨4 + r.val, by omega⟩ (finPowTwoProdEquiv 2 (k, b)) *
            x (finPowTwoProdEquiv 2 (k, b)) =
        if k = r then 2 * (x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩) else 0 :=
      fun k ↦ by
        rw [Fin.sum_univ_two]
        simp only [finPowTwoProdEquiv_apply, Fin.val_zero, add_zero, Fin.val_one]
        rw [scaledHaarMatrix_succ_of_ge (by dsimp; omega) ⟨2 * k.val, by omega⟩,
          scaledHaarMatrix_succ_of_ge (by dsimp; omega) ⟨2 * k.val + 1, by omega⟩]
        have hd0 : 2 * k.val / 2 = k.val := by omega
        have hd1 : (2 * k.val + 1) / 2 = k.val := by omega
        have hm0 : 2 * k.val % 2 = 0 := by omega
        have hm1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
        have hsub : 4 + r.val - 2 ^ 2 = r.val := by omega
        have hsqrt4 : Real.sqrt (2 ^ 2 : ℝ) = 2 := Real.sqrt_sq (by norm_num)
        simp only [hd0, hd1, hm0, hm1, hsub, hsqrt4, ↓reduceIte]
        by_cases hkr : k = r
        · subst hkr; simp; ring
        · have hv : k.val ≠ r.val := fun hv ↦ hkr (Fin.ext hv)
          simp [hkr, hv]
    simp_rw [hterm]
    simp
  have h2 := scaledHaarMatrix_two_mulVec xpair
  have hx0 : xpair 0 = x 0 + x 1 := rfl
  have hx1 : xpair 1 = x 2 + x 3 := rfl
  have hx2 : xpair 2 = x 4 + x 5 := rfl
  have hx3 : xpair 3 = x 6 + x 7 := rfl
  ext i
  fin_cases i <;> dsimp only
  · change (scaledHaarMatrix 3 *ᵥ x) ⟨(0 : Fin (2 ^ 2)).val, by omega⟩ =
      x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7
    rw [htop 0, h2]; simp only [Matrix.cons_val_zero, hx0, hx1, hx2, hx3]; ring
  · change (scaledHaarMatrix 3 *ᵥ x) ⟨(1 : Fin (2 ^ 2)).val, by omega⟩ =
      x 0 + x 1 + x 2 + x 3 - x 4 - x 5 - x 6 - x 7
    rw [htop 1, h2]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hx0, hx1, hx2, hx3]; ring
  · change (scaledHaarMatrix 3 *ᵥ x) ⟨(2 : Fin (2 ^ 2)).val, by omega⟩ =
      Real.sqrt 2 * (x 0 + x 1 - x 2 - x 3)
    rw [htop 2, h2]; simp only [Matrix.cons_val, hx0, hx1]; ring
  · change (scaledHaarMatrix 3 *ᵥ x) ⟨(3 : Fin (2 ^ 2)).val, by omega⟩ =
      Real.sqrt 2 * (x 4 + x 5 - x 6 - x 7)
    rw [htop 3, h2]; simp only [Matrix.cons_val, hx2, hx3]; ring
  · simpa using hbot 0
  · simpa using hbot 1
  · simpa using hbot 2
  · simpa using hbot 3

/-- **Table 1 (`Case ID` column, `main.tex:261-269`)**: encrypting `[1, 2, 1, 2, 1, 1, 2, 2]` with
`ζ_s = √8` produces exact ciphertext `[12, 0, 0, -2√2, -2, -2, 0, 0]`. -/
theorem table1_caseID_encrypt :
    hteEncrypt 3 (Real.sqrt 8) ![1, 2, 1, 2, 1, 1, 2, 2] =
      ![12, 0, 0, -2 * Real.sqrt 2, -2, -2, 0, 0] := by
  unfold hteEncrypt
  have hscale : Real.sqrt 8 / Real.sqrt (2 ^ 3 : ℝ) = 1 := by
    rw [show (2 ^ 3 : ℝ) = 8 by norm_num, div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
  rw [hscale, one_smul, scaledHaarMatrix_three_mulVec]
  ext i
  fin_cases i <;> first | (norm_num; done) | (norm_num; ring)

/-- **Table 1 (`Activity` column, `main.tex:261-269`)**: encrypting `[1, 1, 2, 2, 3, 5, 4, 5]` with
`ζ_s = √8` produces exact ciphertext `[23, -11, -2√2, -√2, 0, 0, -4, -2]`. -/
theorem table1_activity_encrypt :
    hteEncrypt 3 (Real.sqrt 8) ![1, 1, 2, 2, 3, 5, 4, 5] =
      ![23, -11, -2 * Real.sqrt 2, -Real.sqrt 2, 0, 0, -4, -2] := by
  unfold hteEncrypt
  have hscale : Real.sqrt 8 / Real.sqrt (2 ^ 3 : ℝ) = 1 := by
    rw [show (2 ^ 3 : ℝ) = 8 by norm_num, div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
  rw [hscale, one_smul, scaledHaarMatrix_three_mulVec]
  ext i
  fin_cases i <;> first | (norm_num; done) | (norm_num; ring)

/-- **Table 1 (`Heart rate` column, `main.tex:261-269`)**: encrypting
`[72, 78, 60, 75, 58, 60, 90, 93]` with `ζ_2 = √2` produces
`[293, -8, (15 / 2)√2, -(65 / 2)√2, -6, -15, -2, -3]`. -/
theorem table1_heartRate_encrypt :
    hteEncrypt 3 (Real.sqrt 2) ![72, 78, 60, 75, 58, 60, 90, 93] =
      ![293, -8, 15 / 2 * Real.sqrt 2, -(65 / 2) * Real.sqrt 2, -6, -15, -2, -3] := by
  unfold hteEncrypt
  have hscale : Real.sqrt 2 / Real.sqrt (2 ^ 3 : ℝ) = 1 / 2 := by
    have h8 : Real.sqrt (2 ^ 3 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (2 ^ 3 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2]
  rw [hscale, scaledHaarMatrix_three_mulVec]
  ext i
  fin_cases i <;> first | (norm_num; done) | (norm_num; ring)

/-- **Table 1 (`Resource = Tom`, `main.tex:261, 357`)**: encrypting `[20, 15, 13, 0]` with
`ζ_1 = 2` produces exact ciphertext `[48, 22, 5√2, 13√2]`. -/
theorem table1_tom_encrypt :
    hteEncrypt 2 2 ![20, 15, 13, 0] = ![48, 22, 5 * Real.sqrt 2, 13 * Real.sqrt 2] := by
  unfold hteEncrypt
  have hscale : (2 : ℝ) / Real.sqrt (2 ^ 2 : ℝ) = 1 := by
    rw [Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hscale, one_smul, scaledHaarMatrix_two_mulVec]
  ext i
  fin_cases i <;> first | (norm_num; done) | (norm_num; ring)

/-- **Table 1 (`Resource = John`, `main.tex:266-267`)**: exact encryption of `[10, 15, 8, 14]` with
`ζ_1 = 2` has second coordinate `3` (whereas Table 1 prints `2`). -/
theorem table1_john_entry1_eq_three :
    hteEncrypt 2 2 ![10, 15, 8, 14] = ![47, 3, -5 * Real.sqrt 2, -6 * Real.sqrt 2] ∧
      hteEncrypt 2 2 ![10, 15, 8, 14] 1 ≠ 2 := by
  have h : hteEncrypt 2 2 ![10, 15, 8, 14] = ![47, 3, -5 * Real.sqrt 2, -6 * Real.sqrt 2] := by
    unfold hteEncrypt
    have hscale : (2 : ℝ) / Real.sqrt (2 ^ 2 : ℝ) = 1 := by
      rw [Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hscale, one_smul, scaledHaarMatrix_two_mulVec]
    ext i
    fin_cases i <;> first | (norm_num; done) | (norm_num; ring)
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

/-- **Table 2 (`Cost` column, `main.tex:288-296`)**: encrypting `[3, 3, 3, 3, 5, 5, 10, 10]` with
`ζ_3 = 3√8` produces exact ciphertext `[126, -54, 0, -30√2, 0, 0, 0, 0]`. -/
theorem table2_cost_encrypt :
    hteEncrypt 3 (3 * Real.sqrt 8) ![3, 3, 3, 3, 5, 5, 10, 10] =
      ![126, -54, 0, -30 * Real.sqrt 2, 0, 0, 0, 0] := by
  unfold hteEncrypt
  have hscale : 3 * Real.sqrt 8 / Real.sqrt (2 ^ 3 : ℝ) = 3 := by
    rw [show (2 ^ 3 : ℝ) = 8 by norm_num]
    have h8 : Real.sqrt 8 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h8]
  rw [hscale, scaledHaarMatrix_three_mulVec]
  ext i
  fin_cases i <;> first | (norm_num; done) | (norm_num; ring)

end Papers.arxiv_2304_03579
