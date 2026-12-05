module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic

/-!
# Core Definitions for the Linux PRNG Entropy Mixing Function

Formalizes the architecture and mixing function `mix_pool_bytes` of the Linux PRNG
(kernel versions 5.3+) as described in Sections 2 and 3 of:

* Ayush Bansal, Pramod Subramanyan, Satyadev Nandakumar,
  *Analysis of Linux-PRNG (Pseudo Random Number Generator)*, `arXiv:2312.03369`
  (`main.tex`, §§2–3, lines 179–300; §4.2, lines 350–353).

## Main definitions

* `Papers.arxiv_2312_03369.RotationMode`: selects either Linux kernel `rol32` (left rotation,
  `main.tex:275`) or the literal display formula `(word >> shift) | (word << (32 - shift))`
  (right rotation, `main.tex:276`).
* `Papers.arxiv_2312_03369.PoolParams`, `inputPoolParams`, `outputPoolParams`: LFSR pool word
  counts and tap offsets for the 128-word input pool and 32-word output pools (`main.tex:186,271`).
* `Papers.arxiv_2312_03369.EntropySample`, `EntropyStore`: the 3-word event sample
  (`num`, `jiffies`, `cycles`) and pool state (`pool`, `addPtr`, `inputRotate`, `entropyCount`).
* `Papers.arxiv_2312_03369.twistTable`, `twistStep1`, `twistStep`, `twistStepInv`: the
  `GF(2)`-linear CRC-32 twist map and its explicit inverse (`main.tex:293–295`).
* `Papers.arxiv_2312_03369.mixPoolByte`, `mixPoolBytes`, `unmixPoolByte`, `unmixPoolBytes`:
  single-byte and multi-byte mixing functions and their explicit pool inverses (`main.tex:275–300`).
* `Papers.arxiv_2312_03369.Formula1Sat`, `Formula2Sat`: semantic satisfiability predicates for
  Formula-1 (`eq:1`, `main.tex:350`) and Formula-2 (`eq:2`, `main.tex:352`).

## Main results

* `Papers.arxiv_2312_03369.rol32_ne_ror32`: concrete witness that Linux `rol32` differs from the
  literal right-rotation display formula at `main.tex:276`.
* `Papers.arxiv_2312_03369.twistStep_eq_iter_twistStep1`, `twistStepInv_twistStep`,
  `twistStep_twistStepInv`, `twistStep_xor`: exact 3-step CRC reduction, invertibility, and
  `GF(2)`-linearity of the twist map.
* `Papers.arxiv_2312_03369.mixPoolBytesVec_decompose`: affine/linear decomposition
  `f(x, b) = f(x, 0) ⊕ f(0, b)` separating initial pool dependence from input-byte dependence.
-/

public section

namespace Papers.arxiv_2312_03369

/-! ### Bit-rotation modes (`main.tex:275–276`) -/

/-- Selects whether byte-word rotation uses Linux kernel `rol32` (left rotation, `main.tex:275`)
or the literal equation `(word >> shift) | (word << (32 - shift))` (right rotation,
`main.tex:276`). -/
inductive RotationMode where
  /-- Left rotation `BitVec.rotateLeft`, matching `rol32` in Linux `include/linux/bitops.h`. -/
  | left
  /-- Right rotation `BitVec.rotateRight`, matching the literal formula in `main.tex:276`. -/
  | right
  deriving DecidableEq, Repr

/-- 32-bit left rotation `rol32(word, shift)` from Linux `include/linux/bitops.h`
(`main.tex:275`). -/
@[expose] def rol32 (word : BitVec 32) (shift : Nat) : BitVec 32 :=
  word.rotateLeft shift

/-- 32-bit right rotation matching the literal display equation at `main.tex:276`,
`(word >> shift) | (word << (32 - shift))` (modulo 32). -/
@[expose] def ror32 (word : BitVec 32) (shift : Nat) : BitVec 32 :=
  word.rotateRight shift

/-- Rotate a 32-bit word by `shift` bits according to `mode`. -/
@[expose] def rotateWord (mode : RotationMode) (word : BitVec 32) (shift : Nat) : BitVec 32 :=
  match mode with
  | .left => rol32 word shift
  | .right => ror32 word shift

/-- Inverse rotation of `rotateWord mode · shift`. -/
@[expose] def rotateWordInv (mode : RotationMode) (word : BitVec 32) (shift : Nat) : BitVec 32 :=
  match mode with
  | .left => ror32 word shift
  | .right => rol32 word shift

/-- Witness to the formula discrepancy at `main.tex:275–276`: Linux kernel `rol32` (left rotation)
differs from the literal equation `(word >> shift) | (word << (32 - shift))` (right rotation). -/
theorem rol32_ne_ror32 : rol32 1#32 7 ≠ ror32 1#32 7 := by
  decide

/-- Rotating zero gives zero in either mode. -/
@[simp] theorem rotateWord_zero (mode : RotationMode) (shift : Nat) :
    rotateWord mode 0#32 shift = 0#32 := by
  cases mode <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [rotateWord, rol32, ror32, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]

/-- `rotateWord` is `GF(2)`-linear (distributes over bitwise XOR). -/
theorem rotateWord_xor (mode : RotationMode) (x y : BitVec 32) (shift : Nat) :
    rotateWord mode (x ^^^ y) shift = rotateWord mode x shift ^^^ rotateWord mode y shift := by
  cases mode with
  | left =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [rotateWord, rol32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft, hi,
      decide_true, Bool.true_and]
    split <;> rfl
  | right =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [rotateWord, ror32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi,
      decide_true, Bool.true_and]
    split <;> rfl

/-- `rotateWordInv` is a left inverse to `rotateWord`. -/
@[simp] theorem rotateWordInv_rotateWord (mode : RotationMode) (w : BitVec 32) (shift : Nat) :
    rotateWordInv mode (rotateWord mode w shift) shift = w := by
  have hs : shift % 32 < 32 := Nat.mod_lt shift (by omega)
  cases mode with
  | left =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [rotateWord, rotateWordInv, rol32, ror32, BitVec.getLsbD_rotateRight,
      BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
    by_cases h1 : i < 32 - shift % 32
    · have h2 : ¬ shift % 32 + i < shift % 32 := by omega
      have hlt : shift % 32 + i < 32 := by omega
      simp only [h1, ↓reduceIte, h2, hlt, decide_true, Bool.true_and]
      congr 1
      omega
    · have h2 : i - (32 - shift % 32) < shift % 32 := by omega
      simp only [h1, ↓reduceIte, h2]
      congr 1
      omega
  | right =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [rotateWord, rotateWordInv, rol32, ror32, BitVec.getLsbD_rotateLeft,
      BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
    by_cases h1 : i < shift % 32
    · have h2 : ¬ 32 - shift % 32 + i < 32 - shift % 32 := by omega
      have hlt : 32 - shift % 32 + i < 32 := by omega
      simp only [h1, ↓reduceIte, h2, hlt, decide_true, Bool.true_and]
      congr 1
      omega
    · have h2 : i - shift % 32 < 32 - shift % 32 := by omega
      simp only [h1, ↓reduceIte, h2]
      congr 1
      omega

/-- `rotateWord` is injective for every fixed rotation mode and shift amount. -/
theorem rotateWord_injective (mode : RotationMode) (shift : Nat) :
    Function.Injective (fun w ↦ rotateWord mode w shift) :=
  Function.LeftInverse.injective (g := fun w ↦ rotateWordInv mode w shift)
    (fun w ↦ rotateWordInv_rotateWord mode w shift)

/-- Zero-extending a byte from 8 bits to 32 bits is injective. -/
theorem setWidth_byte_injective :
    Function.Injective (BitVec.setWidth 32 : BitVec 8 → BitVec 32) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi32 : i < 32 := by omega
  have hbit := congrArg (fun v : BitVec 32 ↦ v.getLsbD i) h
  simpa [hi, hi32] using hbit

/-- Zero-extending a byte from 8 bits to 32 bits preserves bitwise XOR. -/
theorem setWidth_byte_xor (a b : BitVec 8) :
    BitVec.setWidth 32 (a ^^^ b) = BitVec.setWidth 32 a ^^^ BitVec.setWidth 32 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8 <;> simp [hi, h8]

/-! ### Pool parameters & entropy store (`main.tex:186, 205–220, 264, 271`) -/

/-- Configuration of a Linux PRNG LFSR entropy pool (`main.tex:186, 264, 271`). -/
@[ext] structure PoolParams where
  /-- Number of 32-bit words in the pool (`128` for input pool, `32` for output pools). -/
  poolWords : Nat
  /-- Positivity witness ensuring `Fin poolWords` is nonempty. -/
  hPoolPos : 0 < poolWords
  /-- First LFSR tap offset. -/
  tap1 : Nat
  /-- Second LFSR tap offset. -/
  tap2 : Nat
  /-- Third LFSR tap offset. -/
  tap3 : Nat
  /-- Fourth LFSR tap offset. -/
  tap4 : Nat
  /-- Fifth LFSR tap offset. -/
  tap5 : Nat
  deriving DecidableEq

/-- A pool configuration is tap-valid when every tap offset is nonzero modulo `poolWords`,
so the tap positions are all distinct from the updated slot `i`. -/
def PoolParams.ValidTaps (p : PoolParams) : Prop :=
  p.tap1 % p.poolWords ≠ 0 ∧
  p.tap2 % p.poolWords ≠ 0 ∧
  p.tap3 % p.poolWords ≠ 0 ∧
  p.tap4 % p.poolWords ≠ 0 ∧
  p.tap5 % p.poolWords ≠ 0

/-- Characterization of `PoolParams.ValidTaps` by its five nonzero tap conditions. -/
theorem PoolParams.validTaps_iff (p : PoolParams) :
    p.ValidTaps ↔
      p.tap1 % p.poolWords ≠ 0 ∧ p.tap2 % p.poolWords ≠ 0 ∧ p.tap3 % p.poolWords ≠ 0 ∧
        p.tap4 % p.poolWords ≠ 0 ∧ p.tap5 % p.poolWords ≠ 0 :=
  Iff.rfl

/-- The bitmask `wordmask = poolWords - 1` (`127` for input pool, `31` for output pools;
`main.tex:271`). -/
@[expose] def PoolParams.wordMask (p : PoolParams) : Nat := p.poolWords - 1

/-- Input pool parameters: 128 32-bit words (4096 bits), taps `(104, 76, 51, 25, 1)`,
`wordmask = 127` (`main.tex:186, 264, 271`). -/
@[expose] def inputPoolParams : PoolParams where
  poolWords := 128
  hPoolPos := by omega
  tap1 := 104
  tap2 := 76
  tap3 := 51
  tap4 := 25
  tap5 := 1

/-- Output pool (blocking and non-blocking) parameters: 32 32-bit words (1024 bits),
taps `(26, 19, 14, 7, 1)`, `wordmask = 31` (`main.tex:186, 264, 271`). -/
@[expose] def outputPoolParams : PoolParams where
  poolWords := 32
  hPoolPos := by omega
  tap1 := 26
  tap2 := 19
  tap3 := 14
  tap4 := 7
  tap5 := 1

/-- The input pool has valid (nonzero mod 128) tap offsets. -/
theorem inputPoolParams_validTaps : inputPoolParams.ValidTaps :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The output pool has valid (nonzero mod 32) tap offsets. -/
theorem outputPoolParams_validTaps : outputPoolParams.ValidTaps :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- For the input pool (`wordmask = 127`), bitwise AND with `wordMask` agrees with `mod 128`. -/
theorem inputPoolParams_land_wordMask (n : Nat) :
    n &&& inputPoolParams.wordMask = n % inputPoolParams.poolWords := by
  simpa [inputPoolParams, PoolParams.wordMask] using Nat.and_two_pow_sub_one_eq_mod n 7

/-- For the output pool (`wordmask = 31`), bitwise AND with `wordMask` agrees with `mod 32`. -/
theorem outputPoolParams_land_wordMask (n : Nat) :
    n &&& outputPoolParams.wordMask = n % outputPoolParams.poolWords := by
  simpa [outputPoolParams, PoolParams.wordMask] using Nat.and_two_pow_sub_one_eq_mod n 5

/-- An entropy input sample (`main.tex:205–220`, Figure `fig:ent-input`). -/
@[ext] structure EntropySample where
  /-- Specific event type (32-bit word). -/
  num : BitVec 32
  /-- System timer jiffy count (modeled at 32-bit word granularity). -/
  jiffies : BitVec 32
  /-- CPU cycle count (32-bit word). -/
  cycles : BitVec 32
  deriving DecidableEq

/-- A pool word array of `p.poolWords` 32-bit words. -/
abbrev PoolState (p : PoolParams) : Type := Fin p.poolWords → BitVec 32

/-- The all-zero pool state. -/
@[expose] def zeroPool (p : PoolParams) : PoolState p := fun _ ↦ 0#32

/-- Bitwise XOR of two pool states. -/
@[expose] def xorPool {p : PoolParams} (x y : PoolState p) : PoolState p :=
  fun j ↦ x j ^^^ y j

/-- `xorPool` with `zeroPool` on the left is the identity. -/
@[simp] theorem zeroPool_xorPool {p : PoolParams} (x : PoolState p) :
    xorPool (zeroPool p) x = x := by
  funext j
  simp [xorPool, zeroPool]

/-- `xorPool` with `zeroPool` on the right is the identity. -/
@[simp] theorem xorPool_zeroPool {p : PoolParams} (x : PoolState p) :
    xorPool x (zeroPool p) = x := by
  funext j
  simp [xorPool, zeroPool]

/-- `xorPool` is involutive: `x ⊕ x = 0`. -/
@[simp] theorem xorPool_self {p : PoolParams} (x : PoolState p) :
    xorPool x x = zeroPool p := by
  funext j
  simp [xorPool, zeroPool]

/-- `xorPool` is associative. -/
theorem xorPool_assoc {p : PoolParams} (x y z : PoolState p) :
    xorPool (xorPool x y) z = xorPool x (xorPool y z) := by
  funext j
  simp [xorPool, BitVec.xor_assoc]

/-- `xorPool` is commutative. -/
theorem xorPool_comm {p : PoolParams} (x y : PoolState p) :
    xorPool x y = xorPool y x := by
  funext j
  simp [xorPool, BitVec.xor_comm]

/-- Left cancellation for `xorPool`. -/
theorem xorPool_left_cancel {p : PoolParams} {x y z : PoolState p}
    (h : xorPool x y = xorPool x z) : y = z := by
  have h' := congrArg (xorPool x) h
  simpa [← xorPool_assoc] using h'

/-- The `entropy_store` structure of `drivers/char/random.c` (`main.tex:264, 278, 300`). -/
@[ext] structure EntropyStore (p : PoolParams) where
  /-- Pool buffer of `p.poolWords` 32-bit words. -/
  pool : PoolState p
  /-- Current pool pointer `add_ptr` modulo `p.poolWords`. -/
  addPtr : Fin p.poolWords
  /-- Current bit-rotation offset `input_rotate` modulo 32. -/
  inputRotate : Fin 32
  /-- Estimated available entropy count in bits. -/
  entropyCount : Nat

/-- Canonical initial store with pool state `pool`, `addPtr = 0`, `inputRotate = 0`, and
`entropyCount = 0` (`main.tex:278`). -/
@[expose] def initStore (p : PoolParams) (pool : PoolState p) : EntropyStore p where
  pool := pool
  addPtr := ⟨0, p.hPoolPos⟩
  inputRotate := ⟨0, by omega⟩
  entropyCount := 0

/-! ### Twist table and CRC-32 twist step (`main.tex:293–295`) -/

/-- Reflected Ethernet CRC-32 feedback constant `0xedb88320`, obtained by bit-reversing the low 32
coefficients of `Q(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5
+ x^4 + x^2 + x + 1` (`main.tex:295`). -/
@[expose] def crc32ReflectedPoly : BitVec 32 := 0xedb88320#32

/-- The 8-entry `twist_table` from Linux `drivers/char/random.c` (`main.tex:293–295`). -/
@[expose] def twistTable : Fin 8 → BitVec 32
  | ⟨0, _⟩ => 0x00000000#32
  | ⟨1, _⟩ => 0x3b6e20c8#32
  | ⟨2, _⟩ => 0x76dc4190#32
  | ⟨3, _⟩ => 0x4db26158#32
  | ⟨4, _⟩ => 0xedb88320#32
  | ⟨5, _⟩ => 0xd6d6a3e8#32
  | ⟨6, _⟩ => 0x9b64c2b0#32
  | ⟨7, _⟩ => 0xa00ae278#32

/-- Single-bit reflected CRC-32 reduction step: shift right by 1 and XOR with `0xedb88320` if the
shifted-out LSB was `1`. -/
@[expose] def twistStep1 (w : BitVec 32) : BitVec 32 :=
  (w >>> 1) ^^^ (if w.getLsbD 0 then crc32ReflectedPoly else 0#32)

/-- Explicit inverse of `twistStep1`: the MSB of `twistStep1 w` equals `w.getLsbD 0` because bit 31
of `0xedb88320` is `1` while bit 31 of `w >>> 1` is `0`. -/
@[expose] def twistStep1Inv (y : BitVec 32) : BitVec 32 :=
  if y.getLsbD 31 then ((y ^^^ crc32ReflectedPoly) <<< 1) ||| 1#32 else y <<< 1

/-- The Linux PRNG twist step `(w >>> 3) ⊕ twist_table[w & 7]` (`main.tex:293`). -/
@[expose] def twistStep (w : BitVec 32) : BitVec 32 :=
  (w >>> 3) ^^^ twistTable ⟨w.toNat % 8, Nat.mod_lt _ (by omega)⟩

/-- Explicit inverse of `twistStep`, applying `twistStep1Inv` three times. -/
@[expose] def twistStepInv (y : BitVec 32) : BitVec 32 :=
  twistStep1Inv (twistStep1Inv (twistStep1Inv y))

private lemma toNat_and_seven (w : BitVec 32) : (w &&& 7#32).toNat = w.toNat % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod w.toNat 3

/-- Each `twistTable` entry equals three iterations of `twistStep1` on the 3-bit index. -/
theorem twistTable_eq_iter_twistStep1 (k : Fin 8) :
    twistTable k = twistStep1 (twistStep1 (twistStep1 (BitVec.ofNat 32 k.val))) := by
  have hall : ∀ j : Fin 8,
      twistTable j = twistStep1 (twistStep1 (twistStep1 (BitVec.ofNat 32 j.val))) := by
    decide
  exact hall k

private theorem getLsbD_ge_32 (w : BitVec 32) {i : Nat} (hi : 32 ≤ i) : w.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) hi))

/-- `twistStep1` maps `0` to `0`. -/
@[simp] theorem twistStep1_zero : twistStep1 0#32 = 0#32 := by
  decide

private theorem ushiftRight_xor_32 (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight]

/-- `twistStep1` is `GF(2)`-linear. -/
theorem twistStep1_xor (x y : BitVec 32) :
    twistStep1 (x ^^^ y) = twistStep1 x ^^^ twistStep1 y := by
  simp only [twistStep1, BitVec.getLsbD_xor, ushiftRight_xor_32]
  cases x.getLsbD 0 <;> cases y.getLsbD 0
  · simp
  · simp [BitVec.xor_assoc]
  · simp only [Bool.true_xor, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    ac_rfl
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (x >>> 1).getLsbD i <;> cases (y >>> 1).getLsbD i <;>
      cases crc32ReflectedPoly.getLsbD i <;> rfl

/-- `twistStep1Inv` is a left inverse to `twistStep1`. -/
@[simp] theorem twistStep1Inv_twistStep1 (w : BitVec 32) :
    twistStep1Inv (twistStep1 w) = w := by
  have hpoly31 : crc32ReflectedPoly.getLsbD 31 = true := by decide
  have hw31 : (w >>> 1).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ushiftRight]
    exact getLsbD_ge_32 w (by omega)
  by_cases hw : w.getLsbD 0 = true
  · have hstep : twistStep1 w = (w >>> 1) ^^^ crc32ReflectedPoly := by
      rw [twistStep1, ite_eq_left hw]
    have hmsb : (twistStep1 w).getLsbD 31 = true := by
      rw [hstep, BitVec.getLsbD_xor, hw31, hpoly31]; rfl
    rw [twistStep1Inv, ite_eq_left hmsb, hstep]
    have hcancel : ((w >>> 1) ^^^ crc32ReflectedPoly) ^^^ crc32ReflectedPoly = w >>> 1 := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hcancel]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0; simpa using hw.symm
    · have h1 : decide (i < 1) = false := decide_eq_false (by omega)
      have h1bit : (1#32 : BitVec 32).getLsbD i = false := by
        simp [hi, hi0]
      rw [h1, h1bit, show 1 + (i - 1) = i by omega]
      simp
  · have hwf : w.getLsbD 0 = false := Bool.eq_false_iff.mpr hw
    have hstep : twistStep1 w = w >>> 1 := by
      rw [twistStep1, ite_eq_right hw, BitVec.xor_zero]
    have hmsb : ¬ (twistStep1 w).getLsbD 31 = true := by
      rw [hstep, hw31]; decide
    rw [twistStep1Inv, ite_eq_right hmsb, hstep]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0; simpa using hwf.symm
    · have h1 : decide (i < 1) = false := decide_eq_false (by omega)
      rw [h1, show 1 + (i - 1) = i by omega]
      simp

/-- `twistStep1Inv` is a right inverse to `twistStep1`. -/
@[simp] theorem twistStep1_twistStep1Inv (y : BitVec 32) :
    twistStep1 (twistStep1Inv y) = y := by
  have hpoly31 : crc32ReflectedPoly.getLsbD 31 = true := by decide
  by_cases hy : y.getLsbD 31 = true
  · have hinv : twistStep1Inv y = ((y ^^^ crc32ReflectedPoly) <<< 1) ||| 1#32 := by
      rw [twistStep1Inv, ite_eq_left hy]
    have h0 : (twistStep1Inv y).getLsbD 0 = true := by
      rw [hinv, BitVec.getLsbD_or]; simp
    rw [twistStep1, ite_eq_left h0, hinv]
    have hshift : (((y ^^^ crc32ReflectedPoly) <<< 1) ||| 1#32) >>> 1 =
        y ^^^ crc32ReflectedPoly := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_xor]
      by_cases h31 : i = 31
      · subst h31
        rw [show decide (1 + 31 < 32) = false by decide,
          show (1#32 : BitVec 32).getLsbD (1 + 31) = false from getLsbD_ge_32 1#32 (by omega),
          hy, hpoly31]
        rfl
      · have hlt : decide (1 + i < 32) = true := decide_eq_true (by omega)
        have hge : decide (1 + i < 1) = false := decide_eq_false (by omega)
        have h1bit : (1#32 : BitVec 32).getLsbD (1 + i) = false := by
          simp [show 1 + i < 32 by omega]
        rw [hlt, hge, h1bit, show 1 + i - 1 = i by omega]
        simp
    rw [hshift, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · have hyf : y.getLsbD 31 = false := Bool.eq_false_iff.mpr hy
    have hinv : twistStep1Inv y = y <<< 1 := by
      rw [twistStep1Inv, ite_eq_right hy]
    have h0 : ¬ (twistStep1Inv y).getLsbD 0 = true := by
      rw [hinv]; simp
    rw [twistStep1, ite_eq_right h0, BitVec.xor_zero, hinv]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h31 : i = 31
    · subst h31; simpa using hyf.symm
    · have hlt : decide (1 + i < 32) = true := decide_eq_true (by omega)
      have hge : decide (1 + i < 1) = false := decide_eq_false (by omega)
      rw [hlt, hge, show 1 + i - 1 = i by omega]
      simp

/-- `twistStep` equals three iterations of `twistStep1`. -/
theorem twistStep_eq_iter_twistStep1 (w : BitVec 32) :
    twistStep w = twistStep1 (twistStep1 (twistStep1 w)) := by
  let hi : BitVec 32 := (w >>> 3) <<< 3
  let lo : BitVec 32 := BitVec.ofNat 32 (w.toNat % 8)
  have hw : w = hi ^^^ lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hilt
    simp only [hi, lo, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat, hilt, decide_true, Bool.true_and]
    rw [show (8 : Nat) = 2 ^ 3 by rfl, Nat.testBit_mod_two_pow]
    by_cases h3 : i < 3
    · have h3' : decide (i < 3) = true := decide_eq_true h3
      simp [h3', BitVec.getLsbD]
    · have h3' : decide (i < 3) = false := decide_eq_false h3
      simp [h3', show 3 + (i - 3) = i by omega]
  have hhi_shift : twistStep1 (twistStep1 (twistStep1 hi)) = w >>> 3 := by
    have h0 : hi.getLsbD 0 = false := by simp [hi]
    have h1 : (hi >>> 1).getLsbD 0 = false := by simp [hi]
    have h2 : ((hi >>> 1) >>> 1).getLsbD 0 = false := by simp [hi]
    simp only [twistStep1, h0, h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hilt
    simp only [hi, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i + 3 < 32
    · have ha : decide (1 + (1 + (1 + i)) < 32) = true := decide_eq_true (by omega)
      have hb : decide (1 + (1 + (1 + i)) < 3) = false := decide_eq_false (by omega)
      simp [ha, hb, show 3 + (1 + (1 + (1 + i)) - 3) = 3 + i by omega]
    · have ha : decide (1 + (1 + (1 + i)) < 32) = false := decide_eq_false (by omega)
      have hc : w.getLsbD (3 + i) = false := getLsbD_ge_32 w (by omega)
      simp [ha, hc]
  calc
    twistStep w = (w >>> 3) ^^^ twistTable ⟨w.toNat % 8, Nat.mod_lt _ (by omega)⟩ := rfl
    _ = twistStep1 (twistStep1 (twistStep1 hi)) ^^^
          twistStep1 (twistStep1 (twistStep1 lo)) := by
      rw [hhi_shift, twistTable_eq_iter_twistStep1 ⟨w.toNat % 8, Nat.mod_lt _ (by omega)⟩]
    _ = twistStep1 (twistStep1 (twistStep1 (hi ^^^ lo))) := by
      simp only [twistStep1_xor]
    _ = twistStep1 (twistStep1 (twistStep1 w)) := by rw [← hw]

/-- `twistStep` maps `0` to `0`. -/
@[simp] theorem twistStep_zero : twistStep 0#32 = 0#32 := by
  decide

/-- `twistStep` is `GF(2)`-linear. -/
theorem twistStep_xor (x y : BitVec 32) :
    twistStep (x ^^^ y) = twistStep x ^^^ twistStep y := by
  simp only [twistStep_eq_iter_twistStep1, twistStep1_xor]

/-- `twistStepInv` is a left inverse to `twistStep`. -/
@[simp] theorem twistStepInv_twistStep (w : BitVec 32) :
    twistStepInv (twistStep w) = w := by
  simp only [twistStepInv, twistStep_eq_iter_twistStep1, twistStep1Inv_twistStep1]

/-- `twistStepInv` is a right inverse to `twistStep`. -/
@[simp] theorem twistStep_twistStepInv (y : BitVec 32) :
    twistStep (twistStepInv y) = y := by
  simp only [twistStepInv, twistStep_eq_iter_twistStep1, twistStep1_twistStep1Inv]

/-- `twistStepInv` maps `0` to `0`. -/
@[simp] theorem twistStepInv_zero : twistStepInv 0#32 = 0#32 := by
  have := twistStepInv_twistStep 0#32
  simpa using this

/-- `twistStepInv` is `GF(2)`-linear. -/
theorem twistStepInv_xor (x y : BitVec 32) :
    twistStepInv (x ^^^ y) = twistStepInv x ^^^ twistStepInv y := by
  have h := congrArg twistStepInv (twistStep_xor (twistStepInv x) (twistStepInv y))
  simpa only [twistStep_twistStepInv, twistStepInv_twistStep] using h.symm

/-- `twistStep` is a bijection on `BitVec 32`. -/
theorem twistStep_bijective : Function.Bijective twistStep :=
  Function.bijective_iff_has_inverse.mpr
    ⟨twistStepInv, twistStepInv_twistStep, twistStep_twistStepInv⟩

/-! ### Pool indexing, `mix_pool_bytes`, and its explicit inverse (`main.tex:275–300`) -/

/-- Decrement `add_ptr` modulo `p.poolWords` (`(i - 1) & wordmask`, `main.tex:282`). -/
@[expose] def prevPtr (p : PoolParams) (i : Fin p.poolWords) : Fin p.poolWords :=
  ⟨(i.val + p.poolWords - 1) % p.poolWords, Nat.mod_lt _ p.hPoolPos⟩

/-- Increment `add_ptr` modulo `p.poolWords`, inverse to `prevPtr`. -/
@[expose] def nextPtr (p : PoolParams) (i : Fin p.poolWords) : Fin p.poolWords :=
  ⟨(i.val + 1) % p.poolWords, Nat.mod_lt _ p.hPoolPos⟩

/-- Add a tap offset modulo `p.poolWords` (`(i + tap) & wordmask`, `main.tex:286–290`). -/
@[expose] def tapIndex (p : PoolParams) (i : Fin p.poolWords) (tap : Nat) : Fin p.poolWords :=
  ⟨(i.val + tap) % p.poolWords, Nat.mod_lt _ p.hPoolPos⟩

/-- Update `input_rotate` after mixing at index `i'`: `+7` if `i' ≠ 0`, else `+14` (mod 32)
(`main.tex:297`). -/
@[expose] def nextRotate (p : PoolParams) (i' : Fin p.poolWords) (rot : Fin 32) : Fin 32 :=
  ⟨(rot.val + if i'.val = 0 then 14 else 7) % 32, Nat.mod_lt _ (by omega)⟩

/-- Inverse of `nextRotate`: subtract `7` if `i' ≠ 0`, else `14` (mod 32). -/
@[expose] def prevRotate (p : PoolParams) (i' : Fin p.poolWords) (rot : Fin 32) : Fin 32 :=
  ⟨(rot.val + if i'.val = 0 then 18 else 25) % 32, Nat.mod_lt _ (by omega)⟩

/-- `nextPtr` is a left inverse to `prevPtr`. -/
@[simp] theorem nextPtr_prevPtr (p : PoolParams) (i : Fin p.poolWords) :
    nextPtr p (prevPtr p i) = i := by
  ext
  simp only [nextPtr, prevPtr]
  have hi := i.isLt
  have hp := p.hPoolPos
  by_cases h0 : i.val = 0
  · rw [h0]
    have h1 : (0 + p.poolWords - 1) % p.poolWords = p.poolWords - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : (i.val + p.poolWords - 1) % p.poolWords = i.val - 1 := by
      have : i.val + p.poolWords - 1 = (i.val - 1) + p.poolWords := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

/-- `prevPtr` is a left inverse to `nextPtr`. -/
@[simp] theorem prevPtr_nextPtr (p : PoolParams) (i : Fin p.poolWords) :
    prevPtr p (nextPtr p i) = i := by
  ext
  simp only [nextPtr, prevPtr]
  have hi := i.isLt
  have hp := p.hPoolPos
  by_cases hlast : i.val + 1 = p.poolWords
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (i.val + 1) % p.poolWords = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : i.val + 1 + p.poolWords - 1 = i.val + p.poolWords := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `prevRotate` is a left inverse to `nextRotate`. -/
@[simp] theorem prevRotate_nextRotate (p : PoolParams) (i' : Fin p.poolWords) (rot : Fin 32) :
    prevRotate p i' (nextRotate p i' rot) = rot := by
  ext
  simp only [prevRotate, nextRotate]
  split_ifs <;> omega

/-- `nextRotate` is a left inverse to `prevRotate`. -/
@[simp] theorem nextRotate_prevRotate (p : PoolParams) (i' : Fin p.poolWords) (rot : Fin 32) :
    nextRotate p i' (prevRotate p i' rot) = rot := by
  ext
  simp only [prevRotate, nextRotate]
  split_ifs <;> omega

/-- If `tap % p.poolWords ≠ 0`, then `tapIndex p i tap ≠ i`. -/
theorem tapIndex_ne_self {p : PoolParams} (i : Fin p.poolWords) {tap : Nat}
    (htap : tap % p.poolWords ≠ 0) : tapIndex p i tap ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [tapIndex] at hval
  have hlt := i.isLt
  have htr := Nat.mod_lt tap p.hPoolPos
  rw [Nat.add_mod] at hval
  rw [Nat.mod_eq_of_lt hlt] at hval
  by_cases hsum : i.val + tap % p.poolWords < p.poolWords
  · rw [Nat.mod_eq_of_lt hsum] at hval; omega
  · have hmod : (i.val + tap % p.poolWords) % p.poolWords =
        i.val + tap % p.poolWords - p.poolWords := by
      have hge : p.poolWords ≤ i.val + tap % p.poolWords := by omega
      calc
        (i.val + tap % p.poolWords) % p.poolWords =
            (i.val + tap % p.poolWords - p.poolWords + p.poolWords) % p.poolWords := by
          rw [Nat.sub_add_cancel hge]
        _ = (i.val + tap % p.poolWords - p.poolWords) % p.poolWords := Nat.add_mod_right _ _
        _ = i.val + tap % p.poolWords - p.poolWords := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hval
    omega

/-- Sum (XOR) of the 5 tap words around index `i'` in `pool` (`main.tex:286–290`). -/
@[expose] def tapXor {p : PoolParams} (pool : PoolState p) (i' : Fin p.poolWords) : BitVec 32 :=
  pool (tapIndex p i' p.tap1) ^^^
  pool (tapIndex p i' p.tap2) ^^^
  pool (tapIndex p i' p.tap3) ^^^
  pool (tapIndex p i' p.tap4) ^^^
  pool (tapIndex p i' p.tap5)

/-- `tapXor` vanishes on the zero pool. -/
@[simp] theorem tapXor_zeroPool (p : PoolParams) (i' : Fin p.poolWords) :
    tapXor (zeroPool p) i' = 0#32 := by
  simp [tapXor, zeroPool]

/-- `tapXor` is `GF(2)`-linear in the pool state. -/
theorem tapXor_xorPool {p : PoolParams} (x y : PoolState p) (i' : Fin p.poolWords) :
    tapXor (xorPool x y) i' = tapXor x i' ^^^ tapXor y i' := by
  simp only [tapXor, xorPool]
  ac_rfl

/-- Updating slot `i'` does not affect `tapXor` at `i'` when taps are valid. -/
theorem tapXor_update_self {p : PoolParams} (hp : p.ValidTaps) (pool : PoolState p)
    (i' : Fin p.poolWords) (v : BitVec 32) :
    tapXor (fun j ↦ if j = i' then v else pool j) i' = tapXor pool i' := by
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  simp only [tapXor, tapIndex_ne_self i' h1, tapIndex_ne_self i' h2, tapIndex_ne_self i' h3,
    tapIndex_ne_self i' h4, tapIndex_ne_self i' h5, ↓reduceIte]

/-- Single-byte pool mixing step (`main.tex:275–298`). -/
@[expose] def mixPoolByte {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) : EntropyStore p :=
  let i' := prevPtr p s.addPtr
  let w0 := rotateWord mode (BitVec.setWidth 32 byte) s.inputRotate.val
  let w := w0 ^^^ s.pool i' ^^^ tapXor s.pool i'
  let newWord := twistStep w
  { pool := fun j ↦ if j = i' then newWord else s.pool j
    addPtr := i'
    inputRotate := nextRotate p i' s.inputRotate
    entropyCount := s.entropyCount }

/-- Explicit single-byte unmixing step inverting `mixPoolByte` when `p.ValidTaps`. -/
@[expose] def unmixPoolByte {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) : EntropyStore p :=
  let i' := s.addPtr
  let rot0 := prevRotate p i' s.inputRotate
  let w0 := rotateWord mode (BitVec.setWidth 32 byte) rot0.val
  let oldWord := twistStepInv (s.pool i') ^^^ w0 ^^^ tapXor s.pool i'
  { pool := fun j ↦ if j = i' then oldWord else s.pool j
    addPtr := nextPtr p i'
    inputRotate := rot0
    entropyCount := s.entropyCount }

/-- Multi-byte mixing function `mix_pool_bytes` over a list of input bytes (`main.tex:259–300`). -/
@[expose] def mixPoolBytes {p : PoolParams} (mode : RotationMode) (s : EntropyStore p) :
    List (BitVec 8) → EntropyStore p
  | [] => s
  | b :: bs => mixPoolBytes mode (mixPoolByte mode s b) bs

/-- Explicit multi-byte inverse of `mixPoolBytes`. -/
@[expose] def unmixPoolBytes {p : PoolParams} (mode : RotationMode) (s : EntropyStore p) :
    List (BitVec 8) → EntropyStore p
  | [] => s
  | b :: bs => unmixPoolByte mode (unmixPoolBytes mode s bs) b

/-- Fixed-length `k`-byte mixing map returning the final pool words, given an initial `addPtr`
and `inputRotate`. -/
@[expose] def mixPoolBytesVec {p : PoolParams} (mode : RotationMode)
    (initPtr : Fin p.poolWords) (initRot : Fin 32) {k : Nat}
    (pool : PoolState p) (bytes : Fin k → BitVec 8) : PoolState p :=
  (mixPoolBytes mode ⟨pool, initPtr, initRot, 0⟩ (List.ofFn bytes)).pool

/-- Fixed-length `k`-byte mixing map from canonical initial pointer `0` and rotation `0`
(`main.tex:278`). -/
@[expose] def mixPool {p : PoolParams} (mode : RotationMode) {k : Nat}
    (pool : PoolState p) (bytes : Fin k → BitVec 8) : PoolState p :=
  mixPoolBytesVec mode ⟨0, p.hPoolPos⟩ ⟨0, by omega⟩ pool bytes

/-! ### Basic semantic API for `mixPoolByte` and `mixPoolBytes` -/

/-- Mixing the empty byte list leaves the store unchanged. -/
@[simp] theorem mixPoolBytes_nil {p : PoolParams} (mode : RotationMode) (s : EntropyStore p) :
    mixPoolBytes mode s [] = s := rfl

/-- Mixing `b :: bs` mixes `b` first and then `bs`. -/
@[simp] theorem mixPoolBytes_cons {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (b : BitVec 8) (bs : List (BitVec 8)) :
    mixPoolBytes mode s (b :: bs) = mixPoolBytes mode (mixPoolByte mode s b) bs := rfl

/-- Mixing concatenated byte lists composes sequentially. -/
theorem mixPoolBytes_append {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (bs₁ bs₂ : List (BitVec 8)) :
    mixPoolBytes mode s (bs₁ ++ bs₂) = mixPoolBytes mode (mixPoolBytes mode s bs₁) bs₂ := by
  induction bs₁ generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih (mixPoolByte mode s b)

/-- `unmixPoolByte` is a left inverse to `mixPoolByte` whenever `p.ValidTaps`. -/
theorem unmixPoolByte_mixPoolByte {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (s : EntropyStore p) (b : BitVec 8) :
    unmixPoolByte mode (mixPoolByte mode s b) b = s := by
  refine EntropyStore.ext ?_ ?_ ?_ ?_
  · funext j
    simp only [unmixPoolByte, mixPoolByte, prevRotate_nextRotate]
    by_cases hj : j = prevPtr p s.addPtr
    · subst hj
      simp only [↓reduceIte, twistStepInv_twistStep]
      rw [tapXor_update_self hp]
      have h1 :
          (rotateWord mode (BitVec.setWidth 32 b) s.inputRotate.val ^^^
            s.pool (prevPtr p s.addPtr) ^^^ tapXor s.pool (prevPtr p s.addPtr)) ^^^
          rotateWord mode (BitVec.setWidth 32 b) s.inputRotate.val ^^^
          tapXor s.pool (prevPtr p s.addPtr) =
          (rotateWord mode (BitVec.setWidth 32 b) s.inputRotate.val ^^^
            rotateWord mode (BitVec.setWidth 32 b) s.inputRotate.val) ^^^
          (tapXor s.pool (prevPtr p s.addPtr) ^^^ tapXor s.pool (prevPtr p s.addPtr)) ^^^
          s.pool (prevPtr p s.addPtr) := by ac_rfl
      rw [h1, BitVec.xor_self, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor]
    · simp [hj]
  · simp [unmixPoolByte, mixPoolByte]
  · simp [unmixPoolByte, mixPoolByte]
  · rfl

/-- `unmixPoolByte` is a right inverse to `mixPoolByte` whenever `p.ValidTaps`. -/
theorem mixPoolByte_unmixPoolByte {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (s : EntropyStore p) (b : BitVec 8) :
    mixPoolByte mode (unmixPoolByte mode s b) b = s := by
  refine EntropyStore.ext ?_ ?_ ?_ ?_
  · funext j
    simp only [mixPoolByte, unmixPoolByte, prevPtr_nextPtr]
    by_cases hj : j = s.addPtr
    · subst hj
      simp only [↓reduceIte]
      rw [tapXor_update_self hp]
      have harg :
          rotateWord mode (BitVec.setWidth 32 b) (prevRotate p s.addPtr s.inputRotate).val ^^^
            (twistStepInv (s.pool s.addPtr) ^^^
              rotateWord mode (BitVec.setWidth 32 b) (prevRotate p s.addPtr s.inputRotate).val ^^^
              tapXor s.pool s.addPtr) ^^^
            tapXor s.pool s.addPtr =
          (rotateWord mode (BitVec.setWidth 32 b) (prevRotate p s.addPtr s.inputRotate).val ^^^
            rotateWord mode (BitVec.setWidth 32 b) (prevRotate p s.addPtr s.inputRotate).val) ^^^
          (tapXor s.pool s.addPtr ^^^ tapXor s.pool s.addPtr) ^^^
          twistStepInv (s.pool s.addPtr) := by ac_rfl
      rw [harg, BitVec.xor_self, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor,
        twistStep_twistStepInv]
    · simp [hj]
  · simp [mixPoolByte, unmixPoolByte]
  · simp [mixPoolByte, unmixPoolByte]
  · rfl

/-- `unmixPoolBytes` is a left inverse to `mixPoolBytes` whenever `p.ValidTaps`. -/
theorem unmixPoolBytes_mixPoolBytes {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (s : EntropyStore p) (bs : List (BitVec 8)) :
    unmixPoolBytes mode (mixPoolBytes mode s bs) bs = s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [mixPoolBytes, unmixPoolBytes, ih, unmixPoolByte_mixPoolByte hp]

/-- `unmixPoolBytes` is a right inverse to `mixPoolBytes` whenever `p.ValidTaps`. -/
theorem mixPoolBytes_unmixPoolBytes {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (s : EntropyStore p) (bs : List (BitVec 8)) :
    mixPoolBytes mode (unmixPoolBytes mode s bs) bs = s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [mixPoolBytes, unmixPoolBytes, mixPoolByte_unmixPoolByte hp, ih]

/-- `addPtr` and `inputRotate` after `mixPoolBytes` depend only on the initial pointer,
initial rotation, and byte count — never on pool contents or byte values. -/
theorem mixPoolBytes_meta_indep {p : PoolParams} (mode : RotationMode)
    (pool₁ pool₂ : PoolState p) (ptr : Fin p.poolWords) (rot : Fin 32) (c₁ c₂ : Nat)
    (bs₁ bs₂ : List (BitVec 8)) (hlen : bs₁.length = bs₂.length) :
    (mixPoolBytes mode ⟨pool₁, ptr, rot, c₁⟩ bs₁).addPtr =
      (mixPoolBytes mode ⟨pool₂, ptr, rot, c₂⟩ bs₂).addPtr ∧
    (mixPoolBytes mode ⟨pool₁, ptr, rot, c₁⟩ bs₁).inputRotate =
      (mixPoolBytes mode ⟨pool₂, ptr, rot, c₂⟩ bs₂).inputRotate := by
  induction bs₁ generalizing bs₂ pool₁ pool₂ ptr rot with
  | nil =>
    cases bs₂ with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact ih _ _ (prevPtr p ptr) (nextRotate p (prevPtr p ptr) rot) bs₂ hlen

/-- Single-byte `GF(2)`-linearity of `mixPoolByte` in `(pool, byte)`. -/
theorem mixPoolByte_xor {p : PoolParams} (mode : RotationMode)
    (pool₁ pool₂ : PoolState p) (ptr : Fin p.poolWords) (rot : Fin 32)
    (b₁ b₂ : BitVec 8) :
    (mixPoolByte mode ⟨xorPool pool₁ pool₂, ptr, rot, 0⟩ (b₁ ^^^ b₂)).pool =
      xorPool (mixPoolByte mode ⟨pool₁, ptr, rot, 0⟩ b₁).pool
        (mixPoolByte mode ⟨pool₂, ptr, rot, 0⟩ b₂).pool := by
  funext j
  simp only [mixPoolByte, xorPool]
  by_cases hj : j = prevPtr p ptr
  · subst hj
    simp only [↓reduceIte, setWidth_byte_xor, rotateWord_xor, tapXor_xorPool, ← twistStep_xor]
    congr 1
    ac_rfl
  · simp [hj]

private theorem mixPoolByte_mk_eta {p : PoolParams} (mode : RotationMode)
    (pool : PoolState p) (ptr : Fin p.poolWords) (rot : Fin 32) (b : BitVec 8) :
    mixPoolByte mode ⟨pool, ptr, rot, 0⟩ b =
      ⟨(mixPoolByte mode ⟨pool, ptr, rot, 0⟩ b).pool,
        prevPtr p ptr, nextRotate p (prevPtr p ptr) rot, 0⟩ := rfl

/-- Multi-byte `GF(2)`-linearity of `mixPoolBytes` in `(pool, bytes)` of equal length. -/
theorem mixPoolBytes_xor {p : PoolParams} (mode : RotationMode)
    (pool₁ pool₂ : PoolState p) (ptr : Fin p.poolWords) (rot : Fin 32)
    (bs₁ bs₂ : List (BitVec 8)) (hlen : bs₁.length = bs₂.length) :
    (mixPoolBytes mode ⟨xorPool pool₁ pool₂, ptr, rot, 0⟩ (List.zipWith (· ^^^ ·) bs₁ bs₂)).pool =
      xorPool (mixPoolBytes mode ⟨pool₁, ptr, rot, 0⟩ bs₁).pool
        (mixPoolBytes mode ⟨pool₂, ptr, rot, 0⟩ bs₂).pool := by
  induction bs₁ generalizing bs₂ pool₁ pool₂ ptr rot with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, mixPoolBytes_cons]
      rw [mixPoolByte_mk_eta mode (xorPool pool₁ pool₂),
        mixPoolByte_mk_eta mode pool₁, mixPoolByte_mk_eta mode pool₂,
        mixPoolByte_xor mode pool₁ pool₂ ptr rot b₁ b₂]
      exact ih (mixPoolByte mode ⟨pool₁, ptr, rot, 0⟩ b₁).pool
        (mixPoolByte mode ⟨pool₂, ptr, rot, 0⟩ b₂).pool
        (prevPtr p ptr) (nextRotate p (prevPtr p ptr) rot) bs₂ hlen

/-- Mixing zero bytes into the zero pool leaves the pool all-zero. -/
theorem mixPoolBytes_zero {p : PoolParams} (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.replicate k 0#8)).pool = zeroPool p := by
  induction k generalizing ptr rot with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, mixPoolBytes_cons]
    have hstep : (mixPoolByte mode ⟨zeroPool p, ptr, rot, 0⟩ 0#8).pool = zeroPool p := by
      funext j
      simp [mixPoolByte, zeroPool]
    rw [mixPoolByte_mk_eta mode (zeroPool p), hstep]
    exact ih (prevPtr p ptr) (nextRotate p (prevPtr p ptr) rot)

/-- **Affine / linear decomposition of `mix_pool_bytes`**:
for any initial pool `x` and `k`-byte input `bs`,
`f(x, bs) = f(x, 0) ⊕ f(0, bs)`. -/
theorem mixPoolBytesVec_decompose {p : PoolParams} (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (x : PoolState p) (bs : Fin k → BitVec 8) :
    mixPoolBytesVec mode ptr rot x bs =
      xorPool (mixPoolBytesVec mode ptr rot x (fun _ : Fin k ↦ 0#8))
        (mixPoolBytesVec mode ptr rot (zeroPool p) bs) := by
  have h := mixPoolBytes_xor mode x (zeroPool p) ptr rot
    (List.ofFn (fun _ : Fin k ↦ 0#8)) (List.ofFn bs) (by simp)
  have hzip : List.zipWith (· ^^^ ·) (List.ofFn (fun _ : Fin k ↦ 0#8)) (List.ofFn bs) =
      List.ofFn bs := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [xorPool_zeroPool, hzip] at h
  exact h

/-- `GF(2)`-linearity of `mixPoolBytesVec` in the input byte vector when starting from
`zeroPool`. -/
theorem mixPoolBytesVec_zero_xor {p : PoolParams} (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (bs₁ bs₂ : Fin k → BitVec 8) :
    mixPoolBytesVec mode ptr rot (zeroPool p) (fun j ↦ bs₁ j ^^^ bs₂ j) =
      xorPool (mixPoolBytesVec mode ptr rot (zeroPool p) bs₁)
        (mixPoolBytesVec mode ptr rot (zeroPool p) bs₂) := by
  have h := mixPoolBytes_xor mode (zeroPool p) (zeroPool p) ptr rot
    (List.ofFn bs₁) (List.ofFn bs₂) (by simp)
  have hzip : List.zipWith (· ^^^ ·) (List.ofFn bs₁) (List.ofFn bs₂) =
      List.ofFn (fun j ↦ bs₁ j ^^^ bs₂ j) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [zeroPool_xorPool, hzip] at h
  exact h

/-! ### Semantic SAT predicates for Formula-1 and Formula-2 (`main.tex:350–353`) -/

/-- **Formula-1** (`eq:1`, `main.tex:350`):
`(i₁ ≠ i₂) ∧ (f(x, i₁) = f(x, i₂))` for `k` input bytes and initial state `(ptr, rot)`. -/
def Formula1Sat (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : Prop :=
  ∃ (x : PoolState p) (i₁ i₂ : Fin k → BitVec 8),
    i₁ ≠ i₂ ∧ mixPoolBytesVec mode ptr rot x i₁ = mixPoolBytesVec mode ptr rot x i₂

/-- Characterization of `Formula1Sat`. -/
theorem formula1Sat_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    Formula1Sat p mode ptr rot k ↔
      ∃ (x : PoolState p) (i₁ i₂ : Fin k → BitVec 8),
        i₁ ≠ i₂ ∧ mixPoolBytesVec mode ptr rot x i₁ = mixPoolBytesVec mode ptr rot x i₂ :=
  Iff.rfl

/-- **Formula-2** (`eq:2`, `main.tex:352`):
`((x₁ ≠ x₂) ∨ (i₁ ≠ i₂)) ∧ (f(x₁, i₁) = f(x₂, i₂))` for `k` input bytes and initial
state `(ptr, rot)`. -/
def Formula2Sat (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : Prop :=
  ∃ (x₁ x₂ : PoolState p) (i₁ i₂ : Fin k → BitVec 8),
    (x₁ ≠ x₂ ∨ i₁ ≠ i₂) ∧
      mixPoolBytesVec mode ptr rot x₁ i₁ = mixPoolBytesVec mode ptr rot x₂ i₂

/-- Characterization of `Formula2Sat`. -/
theorem formula2Sat_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    Formula2Sat p mode ptr rot k ↔
      ∃ (x₁ x₂ : PoolState p) (i₁ i₂ : Fin k → BitVec 8),
        (x₁ ≠ x₂ ∨ i₁ ≠ i₂) ∧
          mixPoolBytesVec mode ptr rot x₁ i₁ = mixPoolBytesVec mode ptr rot x₂ i₂ :=
  Iff.rfl

/-! ### Semantic projection and step equations -/

/-- Semantic evaluation of `rol32`. -/
theorem rol32_eq (w : BitVec 32) (shift : Nat) : rol32 w shift = w.rotateLeft shift := rfl

/-- Semantic evaluation of `ror32`. -/
theorem ror32_eq (w : BitVec 32) (shift : Nat) : ror32 w shift = w.rotateRight shift := rfl

/-- Left-rotation branch of `rotateWord`. -/
theorem rotateWord_left (w : BitVec 32) (shift : Nat) :
    rotateWord .left w shift = rol32 w shift := rfl

/-- Right-rotation branch of `rotateWord`. -/
theorem rotateWord_right (w : BitVec 32) (shift : Nat) :
    rotateWord .right w shift = ror32 w shift := rfl

/-- Left-rotation branch of `rotateWordInv`. -/
theorem rotateWordInv_left (w : BitVec 32) (shift : Nat) :
    rotateWordInv .left w shift = ror32 w shift := rfl

/-- Right-rotation branch of `rotateWordInv`. -/
theorem rotateWordInv_right (w : BitVec 32) (shift : Nat) :
    rotateWordInv .right w shift = rol32 w shift := rfl

/-- Word count of `outputPoolParams`. -/
theorem outputPoolParams_poolWords : outputPoolParams.poolWords = 32 := rfl

/-- First tap offset of `outputPoolParams`. -/
theorem outputPoolParams_tap1 : outputPoolParams.tap1 = 26 := rfl

/-- Second tap offset of `outputPoolParams`. -/
theorem outputPoolParams_tap2 : outputPoolParams.tap2 = 19 := rfl

/-- Third tap offset of `outputPoolParams`. -/
theorem outputPoolParams_tap3 : outputPoolParams.tap3 = 14 := rfl

/-- Fourth tap offset of `outputPoolParams`. -/
theorem outputPoolParams_tap4 : outputPoolParams.tap4 = 7 := rfl

/-- Fifth tap offset of `outputPoolParams`. -/
theorem outputPoolParams_tap5 : outputPoolParams.tap5 = 1 := rfl

/-- Entrywise evaluation of `zeroPool`. -/
theorem zeroPool_apply (p : PoolParams) (j : Fin p.poolWords) : zeroPool p j = 0#32 := rfl

/-- Entrywise evaluation of `xorPool`. -/
theorem xorPool_apply {p : PoolParams} (x y : PoolState p) (j : Fin p.poolWords) :
    xorPool x y j = x j ^^^ y j := rfl

/-- Pool projection of `initStore`. -/
theorem initStore_pool (p : PoolParams) (pool : PoolState p) :
    (initStore p pool).pool = pool := rfl

/-- Pointer projection of `initStore`. -/
theorem initStore_addPtr (p : PoolParams) (pool : PoolState p) :
    (initStore p pool).addPtr = ⟨0, p.hPoolPos⟩ := rfl

/-- Rotation projection of `initStore`. -/
theorem initStore_inputRotate (p : PoolParams) (pool : PoolState p) :
    (initStore p pool).inputRotate = ⟨0, by omega⟩ := rfl

/-- Entropy-count projection of `initStore`. -/
theorem initStore_entropyCount (p : PoolParams) (pool : PoolState p) :
    (initStore p pool).entropyCount = 0 := rfl

/-- Bitwise formula for `twistStep1`. -/
theorem twistStep1_eq (w : BitVec 32) :
    twistStep1 w = (w >>> 1) ^^^ (if w.getLsbD 0 then crc32ReflectedPoly else 0#32) := rfl

/-- Bitwise formula for `twistStep1Inv`. -/
theorem twistStep1Inv_eq (y : BitVec 32) :
    twistStep1Inv y =
      if y.getLsbD 31 then ((y ^^^ crc32ReflectedPoly) <<< 1) ||| 1#32 else y <<< 1 := rfl

/-- Bitwise formula for `twistStep`. -/
theorem twistStep_eq (w : BitVec 32) :
    twistStep w = (w >>> 3) ^^^ twistTable ⟨w.toNat % 8, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Three-step expansion of `twistStepInv`. -/
theorem twistStepInv_eq (y : BitVec 32) :
    twistStepInv y = twistStep1Inv (twistStep1Inv (twistStep1Inv y)) := rfl

/-- Numeric value of `prevPtr`. -/
theorem prevPtr_val (p : PoolParams) (i : Fin p.poolWords) :
    (prevPtr p i).val = (i.val + p.poolWords - 1) % p.poolWords := rfl

/-- Numeric value of `nextRotate`. -/
theorem nextRotate_val (p : PoolParams) (i' : Fin p.poolWords) (rot : Fin 32) :
    (nextRotate p i' rot).val = (rot.val + if i'.val = 0 then 14 else 7) % 32 := rfl

/-- Five-tap expansion of `tapXor`. -/
theorem tapXor_eq {p : PoolParams} (pool : PoolState p) (i' : Fin p.poolWords) :
    tapXor pool i' =
      pool (tapIndex p i' p.tap1) ^^^ pool (tapIndex p i' p.tap2) ^^^
      pool (tapIndex p i' p.tap3) ^^^ pool (tapIndex p i' p.tap4) ^^^
      pool (tapIndex p i' p.tap5) := rfl

/-- Pool-word projection of `mixPoolByte`. -/
theorem mixPoolByte_pool {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) (j : Fin p.poolWords) :
    (mixPoolByte mode s byte).pool j =
      if j = prevPtr p s.addPtr then
        twistStep (rotateWord mode (BitVec.setWidth 32 byte) s.inputRotate.val ^^^
          s.pool (prevPtr p s.addPtr) ^^^ tapXor s.pool (prevPtr p s.addPtr))
      else s.pool j := rfl

/-- Pointer projection of `mixPoolByte`. -/
theorem mixPoolByte_addPtr {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) : (mixPoolByte mode s byte).addPtr = prevPtr p s.addPtr := rfl

/-- Rotation projection of `mixPoolByte`. -/
theorem mixPoolByte_inputRotate {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) :
    (mixPoolByte mode s byte).inputRotate = nextRotate p (prevPtr p s.addPtr) s.inputRotate := rfl

/-- Entropy-count projection of `mixPoolByte`. -/
theorem mixPoolByte_entropyCount {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) : (mixPoolByte mode s byte).entropyCount = s.entropyCount := rfl

/-- Pointer projection of `unmixPoolByte`. -/
theorem unmixPoolByte_addPtr {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) : (unmixPoolByte mode s byte).addPtr = nextPtr p s.addPtr := rfl

/-- Rotation projection of `unmixPoolByte`. -/
theorem unmixPoolByte_inputRotate {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (byte : BitVec 8) :
    (unmixPoolByte mode s byte).inputRotate = prevRotate p s.addPtr s.inputRotate := rfl

/-- Empty-list step for `unmixPoolBytes`. -/
theorem unmixPoolBytes_nil {p : PoolParams} (mode : RotationMode) (s : EntropyStore p) :
    unmixPoolBytes mode s [] = s := rfl

/-- Cons step for `unmixPoolBytes`. -/
theorem unmixPoolBytes_cons {p : PoolParams} (mode : RotationMode) (s : EntropyStore p)
    (b : BitVec 8) (bs : List (BitVec 8)) :
    unmixPoolBytes mode s (b :: bs) = unmixPoolByte mode (unmixPoolBytes mode s bs) b := rfl

/-- Evaluation equation for `mixPoolBytesVec`. -/
theorem mixPoolBytesVec_eq {p : PoolParams} (mode : RotationMode)
    (initPtr : Fin p.poolWords) (initRot : Fin 32) {k : Nat}
    (pool : PoolState p) (bytes : Fin k → BitVec 8) :
    mixPoolBytesVec mode initPtr initRot pool bytes =
      (mixPoolBytes mode ⟨pool, initPtr, initRot, 0⟩ (List.ofFn bytes)).pool := rfl

end Papers.arxiv_2312_03369
