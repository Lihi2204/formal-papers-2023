module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan De Oliveira Nunes, Seoyeon Hwang,
   Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik, "PARseL: Towards a Verified
   Root-of-Trust over seL4", arXiv:2308.11921, https://arxiv.org/abs/2308.11921. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# PARseL Word-Byte Big-Endian Serialization and Attestation Payload Encoding

Formalizes the low-level word/byte data types and serialization layer used by the PARseL Signing
Process (`SP`) in Section 5.2 (`subsec:fstar_impl`, `main.tex:790-883`, Fig. 5 `fig:sel4_GetMR`,
and Fig. 6 `fig:functional_correctness_sign_assertion`, `main.tex:892-910`) of `arXiv:2308.11921`.

## Main definitions

* `Papers.arxiv_2308_11921.SeL4Word`: 64-bit seL4 IPC message word (`UInt64`, Fig. 5).
* `Papers.arxiv_2308_11921.seL4MsgMaxLength`: IPC buffer length `120` (Fig. 5).
* `Papers.arxiv_2308_11921.ByteBlock`: fixed-length byte sequence `Fin n → UInt8`.
* `Papers.arxiv_2308_11921.uint64ToBytesBE`, `Papers.arxiv_2308_11921.uint64FromBytesBE`:
  big-endian conversion between `SeL4Word` and 8 bytes (`uints_to_bytes_be` /
  `uints_from_bytes_be`, Section 5.2).
* `Papers.arxiv_2308_11921.uintsToBytesBE`, `Papers.arxiv_2308_11921.uintsFromBytesBE`:
  multi-word big-endian array serialization between `Fin k → SeL4Word` and `ByteBlock (8 * k)`.
* `Papers.arxiv_2308_11921.concatBytes`, `Papers.arxiv_2308_11921.attestPayload`:
  fixed-length byte concatenation and the 96-byte attestation payload `chal ‖ pk ‖ m_UP`
  (`32 + 32 + 32` bytes, Fig. 6).

## Main results

* `Papers.arxiv_2308_11921.uint64FromBytesBE_toBytesBE`,
  `Papers.arxiv_2308_11921.uint64ToBytesBE_fromBytesBE`: exact big-endian round-trip for a single
  64-bit word.
* `Papers.arxiv_2308_11921.uintsFromBytesBE_toBytesBE`,
  `Papers.arxiv_2308_11921.uintsToBytesBE_fromBytesBE`: exact multi-word round-trip.
* `Papers.arxiv_2308_11921.concatBytes_injective`,
  `Papers.arxiv_2308_11921.attestPayload_injective`: injectivity of fixed-length concatenation and
  the 96-byte attestation payload.
-/

public section

namespace Papers.arxiv_2308_11921

/-- The 64-bit seL4 message-register word type (`type seL4_Word = uint64`, Fig. 5). -/
abbrev SeL4Word : Type := UInt64

/-- Maximum number of words in `seL4_IPCBuffer.msg` (`seL4_MsgMaxLength = 120`, Fig. 5). -/
abbrev seL4MsgMaxLength : ℕ := 120

/-- Fixed-length byte array of length `n` (modeling `Low*` / `HACL*` `lseq uint8 n`). -/
abbrev ByteBlock (n : ℕ) : Type := Fin n → UInt8

/-- Big-endian decomposition of a 64-bit `SeL4Word` into 8 bytes (`uints_to_bytes_be` for one
word, Section 5.2). Byte `0` is the most significant byte and byte `7` is the least significant. -/
def uint64ToBytesBE (w : SeL4Word) : ByteBlock 8 :=
  fun j => ((w >>> UInt64.ofNat (8 * (7 - j.val))) &&& 0xff).toUInt8

/-- Big-endian reassembly of 8 bytes into a 64-bit `SeL4Word` (`uints_from_bytes_be` for one
word, Section 5.2). -/
def uint64FromBytesBE (bs : ByteBlock 8) : SeL4Word :=
  (bs 0).toUInt64 <<< 56 |||
  (bs 1).toUInt64 <<< 48 |||
  (bs 2).toUInt64 <<< 40 |||
  (bs 3).toUInt64 <<< 32 |||
  (bs 4).toUInt64 <<< 24 |||
  (bs 5).toUInt64 <<< 16 |||
  (bs 6).toUInt64 <<< 8  |||
  (bs 7).toUInt64

private theorem mask255_fin8 : ∀ k : Fin 8, (255#64)[k.val]'(by omega) = true := by
  decide

private theorem mask255_8_fin8 : ∀ k : Fin 8, (255#8)[k.val]'(by omega) = true := by
  decide

private theorem mask255_getElem (m : ℕ) (hm : m < 8) : (255#64)[m]'(by omega) = true :=
  mask255_fin8 ⟨m, hm⟩

private theorem mask255_8_getElem (m : ℕ) (hm : m < 8) : (255#8)[m]'(by omega) = true :=
  mask255_8_fin8 ⟨m, hm⟩

private theorem getElem_byte_slice (w : BitVec 64) (s : ℕ) (i : ℕ) (hi : i < 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> s &&& 255#64)) <<< s)[i] =
      if s ≤ i ∧ i < s + 8 then w[i] else false := by
  by_cases h1 : s ≤ i
  · by_cases h2 : i < s + 8
    · have hsub : i - s < 8 := by omega
      have hmask := mask255_getElem (i - s) hsub
      have hadd : s + (i - s) = i := by omega
      simp [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getElem_and,
        BitVec.getLsbD_eq_getElem, h1, h2, hsub, hmask, hadd, hi, show ¬ i < s by omega]
    · simp [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, h1, h2,
        show ¬ (i - s < 8) by omega, show ¬ i < s by omega]
  · simp [BitVec.getElem_shiftLeft, h1, show i < s by omega]

private theorem getElem_byte_place (b : BitVec 8) (s : ℕ) (i : ℕ) (hi : i < 64) :
    (BitVec.setWidth 64 b <<< s)[i] =
      if h : s ≤ i ∧ i < s + 8 then b[i - s]'(by omega) else false := by
  by_cases h1 : s ≤ i
  · by_cases h2 : i < s + 8
    · simp [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem,
        h1, h2, show i - s < 8 by omega, show ¬ i < s by omega]
    · simp only [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
        show ¬ i < s by omega, h1, h2, and_false, ↓reduceDIte]
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp [BitVec.getElem_shiftLeft, h1, show i < s by omega]

private theorem bitvec64_from_to_be (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 56 &&& 255#64)) <<< 56 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 48 &&& 255#64)) <<< 48 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 40 &&& 255#64)) <<< 40 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 32 &&& 255#64)) <<< 32 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 24 &&& 255#64)) <<< 24 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 16 &&& 255#64)) <<< 16 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 8 &&& 255#64)) <<< 8 |||
     BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 0 &&& 255#64))) = w := by
  ext i hi
  simp only [BitVec.getElem_or]
  have h56 := getElem_byte_slice w 56 i hi
  have h48 := getElem_byte_slice w 48 i hi
  have h40 := getElem_byte_slice w 40 i hi
  have h32 := getElem_byte_slice w 32 i hi
  have h24 := getElem_byte_slice w 24 i hi
  have h16 := getElem_byte_slice w 16 i hi
  have h8 := getElem_byte_slice w 8 i hi
  have h0 : (BitVec.setWidth 64 (BitVec.setWidth 8 (w >>> 0 &&& 255#64)))[i] =
      if 0 ≤ i ∧ i < 8 then w[i] else false := by
    simpa only [BitVec.shiftLeft_zero, Nat.zero_add] using getElem_byte_slice w 0 i hi
  rw [h56, h48, h40, h32, h24, h16, h8, h0]
  by_cases c0 : i < 8
  · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 40 ≤ i by omega,
      show ¬ 32 ≤ i by omega, show ¬ 24 ≤ i by omega, show ¬ 16 ≤ i by omega,
      show ¬ 8 ≤ i by omega, c0]
  · by_cases c1 : i < 16
    · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 40 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 24 ≤ i by omega, show ¬ 16 ≤ i by omega,
        show 8 ≤ i by omega, c1, c0]
    · by_cases c2 : i < 24
      · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 40 ≤ i by omega,
          show ¬ 32 ≤ i by omega, show ¬ 24 ≤ i by omega, show 16 ≤ i by omega, c2, c1, c0]
      · by_cases c3 : i < 32
        · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 40 ≤ i by omega,
            show ¬ 32 ≤ i by omega, show 24 ≤ i by omega, c3, c2, c1, c0]
        · by_cases c4 : i < 40
          · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 40 ≤ i by omega,
              show 32 ≤ i by omega, c4, c3, c2, c1, c0]
          · by_cases c5 : i < 48
            · simp [show ¬ 56 ≤ i by omega, show ¬ 48 ≤ i by omega,
                show 40 ≤ i by omega, c5, c4, c3, c2, c1, c0]
            · by_cases c6 : i < 56
              · simp [show ¬ 56 ≤ i by omega, show 48 ≤ i by omega, c6, c5, c4, c3, c2, c1, c0]
              · simp [show 56 ≤ i by omega, hi, c6, c5, c4, c3, c2, c1, c0]

private theorem bitvec8_extract_at (bs : Fin 8 → BitVec 8) (j : Fin 8) :
    let w : BitVec 64 :=
      BitVec.setWidth 64 (bs 0) <<< 56 |||
      BitVec.setWidth 64 (bs 1) <<< 48 |||
      BitVec.setWidth 64 (bs 2) <<< 40 |||
      BitVec.setWidth 64 (bs 3) <<< 32 |||
      BitVec.setWidth 64 (bs 4) <<< 24 |||
      BitVec.setWidth 64 (bs 5) <<< 16 |||
      BitVec.setWidth 64 (bs 6) <<< 8  |||
      BitVec.setWidth 64 (bs 7)
    BitVec.setWidth 8 (w >>> (8 * (7 - j.val)) &&& 255#64) = bs j := by
  intro w
  rcases j with ⟨jv, hjv⟩
  ext i hi
  have hmask := mask255_8_getElem i hi
  set idx := 8 * (7 - jv) + i
  have hidx : idx < 64 := by omega
  have hstep :
      (BitVec.setWidth 8 (w >>> (8 * (7 - jv)) &&& 255#64))[i] = w[idx] := by
    simp [BitVec.getElem_setWidth, BitVec.getElem_and, BitVec.getLsbD_eq_getElem,
      hmask, idx, hidx]
  rw [hstep]
  dsimp only [w]
  simp only [BitVec.getElem_or]
  have p0 := getElem_byte_place (bs 0) 56 idx hidx
  have p1 := getElem_byte_place (bs 1) 48 idx hidx
  have p2 := getElem_byte_place (bs 2) 40 idx hidx
  have p3 := getElem_byte_place (bs 3) 32 idx hidx
  have p4 := getElem_byte_place (bs 4) 24 idx hidx
  have p5 := getElem_byte_place (bs 5) 16 idx hidx
  have p6 := getElem_byte_place (bs 6) 8 idx hidx
  have p7 : (BitVec.setWidth 64 (bs 7))[idx] =
      if h : 0 ≤ idx ∧ idx < 8 then (bs 7)[idx - 0]'(by omega) else false := by
    simpa only [BitVec.shiftLeft_zero, Nat.zero_add] using
      getElem_byte_place (bs 7) 0 idx hidx
  rw [p0, p1, p2, p3, p4, p5, p6, p7]
  dsimp only [idx]
  have hcases : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [show 56 + i < 64 by omega, show ¬ (56 + i < 8) by omega,
      show ¬ (56 + i < 16) by omega, show ¬ (56 + i < 24) by omega,
      show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 40) by omega,
      show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega]
  · simp [show 48 + i < 56 by omega, show ¬ (56 ≤ 48 + i) by omega,
      show ¬ (48 + i < 8) by omega, show ¬ (48 + i < 16) by omega,
      show ¬ (48 + i < 24) by omega, show ¬ (48 + i < 32) by omega,
      show ¬ (48 + i < 40) by omega, show ¬ (48 + i < 48) by omega]
  · simp [show 40 + i < 48 by omega, show ¬ (56 ≤ 40 + i) by omega,
      show ¬ (48 ≤ 40 + i) by omega, show ¬ (40 + i < 8) by omega,
      show ¬ (40 + i < 16) by omega, show ¬ (40 + i < 24) by omega,
      show ¬ (40 + i < 32) by omega, show ¬ (40 + i < 40) by omega]
  · simp [show 32 + i < 40 by omega, show ¬ (56 ≤ 32 + i) by omega,
      show ¬ (48 ≤ 32 + i) by omega, show ¬ (40 ≤ 32 + i) by omega,
      show ¬ (32 + i < 8) by omega, show ¬ (32 + i < 16) by omega,
      show ¬ (32 + i < 24) by omega, show ¬ (32 + i < 32) by omega]
  · simp [show 24 + i < 32 by omega, show ¬ (56 ≤ 24 + i) by omega,
      show ¬ (48 ≤ 24 + i) by omega, show ¬ (40 ≤ 24 + i) by omega,
      show ¬ (32 ≤ 24 + i) by omega, show ¬ (24 + i < 8) by omega,
      show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]
  · simp [show 16 + i < 24 by omega, show ¬ (56 ≤ 16 + i) by omega,
      show ¬ (48 ≤ 16 + i) by omega, show ¬ (40 ≤ 16 + i) by omega,
      show ¬ (32 ≤ 16 + i) by omega, show ¬ (24 ≤ 16 + i) by omega,
      show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega]
  · simp [show 8 + i < 16 by omega, show ¬ (56 ≤ 8 + i) by omega,
      show ¬ (48 ≤ 8 + i) by omega, show ¬ (40 ≤ 8 + i) by omega,
      show ¬ (32 ≤ 8 + i) by omega, show ¬ (24 ≤ 8 + i) by omega,
      show ¬ (16 ≤ 8 + i) by omega, show ¬ (8 + i < 8) by omega]
  · simp [hi, show ¬ (56 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (24 ≤ i) by omega, show ¬ (16 ≤ i) by omega,
      show ¬ (8 ≤ i) by omega]

private theorem uint64_shr_ofNat_toBitVec (w : UInt64) (s : ℕ) (hs : s < 64) :
    (w >>> UInt64.ofNat s).toBitVec = w.toBitVec >>> s := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  have h1 : (UInt64.ofNat s).toBitVec.toNat = s := by
    rw [UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((UInt64.ofNat s).toBitVec % 64).toNat = s := by
    rw [BitVec.toNat_umod, h1]
    exact Nat.mod_eq_of_lt hs
  rw [h2]

private theorem toBitVec_uint64ToBytesBE (w : SeL4Word) (j : Fin 8) :
    (uint64ToBytesBE w j).toBitVec =
      BitVec.setWidth 8 (w.toBitVec >>> (8 * (7 - j.val)) &&& 255#64) := by
  unfold uint64ToBytesBE
  rw [UInt64.toBitVec_toUInt8, UInt64.toBitVec_and,
    uint64_shr_ofNat_toBitVec w (8 * (7 - j.val)) (by omega)]
  rfl

private theorem toBitVec_uint64FromBytesBE (bs : ByteBlock 8) :
    (uint64FromBytesBE bs).toBitVec =
      BitVec.setWidth 64 (bs 0).toBitVec <<< 56 |||
      BitVec.setWidth 64 (bs 1).toBitVec <<< 48 |||
      BitVec.setWidth 64 (bs 2).toBitVec <<< 40 |||
      BitVec.setWidth 64 (bs 3).toBitVec <<< 32 |||
      BitVec.setWidth 64 (bs 4).toBitVec <<< 24 |||
      BitVec.setWidth 64 (bs 5).toBitVec <<< 16 |||
      BitVec.setWidth 64 (bs 6).toBitVec <<< 8  |||
      BitVec.setWidth 64 (bs 7).toBitVec := by
  unfold uint64FromBytesBE
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.shiftLeft_eq']
  rfl

/-- Reassembling big-endian bytes of a 64-bit word recovers the original word. -/
@[simp]
theorem uint64FromBytesBE_toBytesBE (w : SeL4Word) :
    uint64FromBytesBE (uint64ToBytesBE w) = w := by
  apply UInt64.eq_of_toBitVec_eq
  rw [toBitVec_uint64FromBytesBE]
  simp only [toBitVec_uint64ToBytesBE]
  exact bitvec64_from_to_be w.toBitVec

/-- Decomposing a reassembled 64-bit word into big-endian bytes recovers the original 8 bytes. -/
@[simp]
theorem uint64ToBytesBE_fromBytesBE (bs : ByteBlock 8) :
    uint64ToBytesBE (uint64FromBytesBE bs) = bs := by
  funext j
  apply UInt8.eq_of_toBitVec_eq
  rw [toBitVec_uint64ToBytesBE, toBitVec_uint64FromBytesBE]
  exact bitvec8_extract_at (fun k => (bs k).toBitVec) j

/-- Convert `k` 64-bit `SeL4Word`s to `8 * k` bytes in big-endian order (`uints_to_bytes_be` from
`HACL*` `Lib.ByteBuffer`, Section 5.2). -/
def uintsToBytesBE {k : ℕ} (ws : Fin k → SeL4Word) : ByteBlock (8 * k) :=
  fun i => uint64ToBytesBE (ws ⟨i.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩)
    ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Convert `8 * k` bytes to `k` 64-bit `SeL4Word`s in big-endian order (`uints_from_bytes_be`
from `HACL*` `Lib.ByteBuffer`, Section 5.2). -/
def uintsFromBytesBE {k : ℕ} (bs : ByteBlock (8 * k)) : Fin k → SeL4Word :=
  fun w => uint64FromBytesBE (fun j => bs ⟨8 * w.val + j.val, by omega⟩)

/-- Multi-word big-endian serialization round-trip from words to bytes and back. -/
@[simp]
theorem uintsFromBytesBE_toBytesBE {k : ℕ} (ws : Fin k → SeL4Word) :
    uintsFromBytesBE (uintsToBytesBE ws) = ws := by
  funext w
  simp only [uintsFromBytesBE, uintsToBytesBE]
  have h : (fun j : Fin 8 =>
      uint64ToBytesBE (ws ⟨(8 * w.val + j.val) / 8, by omega⟩)
        ⟨(8 * w.val + j.val) % 8, Nat.mod_lt _ (by decide)⟩) =
      uint64ToBytesBE (ws w) := by
    funext j
    have hdiv : (8 * w.val + j.val) / 8 = w.val := by omega
    have hmod : (8 * w.val + j.val) % 8 = j.val := by omega
    simp only [hdiv, hmod, Fin.eta]
  rw [h, uint64FromBytesBE_toBytesBE]

/-- Multi-word big-endian serialization round-trip from bytes to words and back. -/
@[simp]
theorem uintsToBytesBE_fromBytesBE {k : ℕ} (bs : ByteBlock (8 * k)) :
    uintsToBytesBE (uintsFromBytesBE bs) = bs := by
  funext i
  simp only [uintsToBytesBE, uintsFromBytesBE]
  have h := congrFun (uint64ToBytesBE_fromBytesBE
    (fun j : Fin 8 => bs ⟨8 * (i.val / 8) + j.val, by omega⟩))
    ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hidx : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  simpa only [hidx, Fin.eta] using h

/-- Big-endian serialization `uintsToBytesBE` is injective. -/
theorem uintsToBytesBE_injective {k : ℕ} :
    Function.Injective (uintsToBytesBE (k := k)) :=
  Function.LeftInverse.injective uintsFromBytesBE_toBytesBE

/-- Big-endian deserialization `uintsFromBytesBE` is injective. -/
theorem uintsFromBytesBE_injective {k : ℕ} :
    Function.Injective (uintsFromBytesBE (k := k)) :=
  Function.LeftInverse.injective uintsToBytesBE_fromBytesBE

/-- Fixed-length concatenation of two byte blocks (`Lib.Sequence.concat #uint8 #m #n`, Fig. 6). -/
def concatBytes {m n : ℕ} (a : ByteBlock m) (b : ByteBlock n) : ByteBlock (m + n) :=
  Fin.append a b

/-- First component projection of `concatBytes`. -/
@[simp]
theorem concatBytes_castAdd {m n : ℕ} (a : ByteBlock m) (b : ByteBlock n) (i : Fin m) :
    concatBytes a b (Fin.castAdd n i) = a i := by
  simp [concatBytes, Fin.append_left]

/-- Second component projection of `concatBytes`. -/
@[simp]
theorem concatBytes_natAdd {m n : ℕ} (a : ByteBlock m) (b : ByteBlock n) (j : Fin n) :
    concatBytes a b (Fin.natAdd m j) = b j := by
  simp [concatBytes, Fin.append_right]

/-- Fixed-length byte concatenation is injective on pairs of blocks. -/
theorem concatBytes_injective {m n : ℕ} {a₁ a₂ : ByteBlock m} {b₁ b₂ : ByteBlock n}
    (h : concatBytes a₁ b₁ = concatBytes a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · funext i
    have hi := congrFun h (Fin.castAdd n i)
    simpa only [concatBytes_castAdd] using hi
  · funext j
    have hj := congrFun h (Fin.natAdd m j)
    simpa only [concatBytes_natAdd] using hj

/-- The 96-byte PARseL attestation payload `Chal ‖ pk ‖ m_UP` formed by concatenating the 32-byte
challenge, 32-byte process public key, and 32-byte process measurement (Equation (1) and Fig. 6,
`main.tex:679-681, 900-903`). -/
def attestPayload (chal pk meas : ByteBlock 32) : ByteBlock 96 :=
  concatBytes (concatBytes chal pk) meas

/-- The 96-byte fixed-length PARseL attestation payload uniquely determines `(chal, pk, meas)`. -/
theorem attestPayload_injective {c₁ c₂ p₁ p₂ m₁ m₂ : ByteBlock 32}
    (h : attestPayload c₁ p₁ m₁ = attestPayload c₂ p₂ m₂) :
    c₁ = c₂ ∧ p₁ = p₂ ∧ m₁ = m₂ := by
  unfold attestPayload at h
  obtain ⟨hcp, hm⟩ := concatBytes_injective h
  obtain ⟨hc, hp⟩ := concatBytes_injective hcp
  exact ⟨hc, hp, hm⟩

/-- Equivalence characterizing equality of two 96-byte PARseL attestation payloads. -/
theorem attestPayload_eq_iff {c₁ c₂ p₁ p₂ m₁ m₂ : ByteBlock 32} :
    attestPayload c₁ p₁ m₁ = attestPayload c₂ p₂ m₂ ↔ c₁ = c₂ ∧ p₁ = p₂ ∧ m₁ = m₂ :=
  ⟨attestPayload_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- Extracting the measurement slice (bytes `64..95`) from `attestPayload`. -/
@[simp]
theorem attestPayload_meas (chal pk meas : ByteBlock 32) (j : Fin 32) :
    attestPayload chal pk meas ⟨64 + j.val, by omega⟩ = meas j := by
  simpa only [attestPayload, Fin.natAdd] using
    concatBytes_natAdd (concatBytes chal pk) meas j

end Papers.arxiv_2308_11921
