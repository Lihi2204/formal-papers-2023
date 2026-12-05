module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby Kumari, Jai Gopal Pandey, Abhijit
   Karmakar, "An RTL Implementation of the Data Encryption Standard (DES)", arXiv:2301.05530,
   https://arxiv.org/abs/2301.05530. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05530.Cipher

/-!
# Worked DES Test Vector Verification (§5–§6 of `arXiv:2301.05530`)

This module builds a concrete `BitVec`-level DES evaluator (`desEncryptBV`, `desDecryptBV`),
proves exact equivalence with the canonical `Cslib.BitString` DES specification in `Cipher.lean`
(`desEncrypt_bitStringOfBE`, `desDecrypt_bitStringOfBE`), and kernel-verifies every intermediate
and final value of the worked DES example in §5–§6 (`main.tex:745–1014`):

- Plaintext `M = 0x0123456789ABCDEF` and key `K = 0x133457799BBCDFF1` (`main.tex:747–756`).
- Permuted key `K_+ = 0xF0CCAAF556678F` (`main.tex:781–782`).
- All 17 half-key pairs `(C_0, D_0), …, (C_16, D_16)` (`main.tex:786–819`).
- All 16 round subkeys `K_1, …, K_16` (`main.tex:879–894`).
- Initial permutation `IP(M)`, halves `(L_0, R_0)`, Round 1 trace (`E(R_0)`, `K_1 ⊕ E(R_0)`,
  `S_1(B_1)…S_8(B_8)`, `f(R_0, K_1)`, `L_1`, `R_1`, `main.tex:900–992`).
- Round 16 halves `(L_16, R_16)`, pre-output `R_16 L_16`, final ciphertext
  `C = 0x85E813540F0AB405`, and round-trip decryption back to `M` (`main.tex:1005–1014`).
- Non-degeneracy witnesses showing DES encryption is non-identity and key-sensitive
  (`example_desEncrypt_ne_plaintext`, `desEncrypt_distinct_keys_witness`).

All computations are checked directly in the Lean kernel (`decide`/`rfl`) strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_05530

open Cslib
open Cslib.Crypto.LubyRackoff

/-! ### Concrete `BitVec` DES Evaluator and Equivalence to `Cslib.BitString` DES -/

/-- Index map for circular left shift by `s` on `Fin 28`. -/
@[expose] def rotLeft28Table (s : ℕ) (i : Fin 28) : Fin 28 :=
  ⟨(i.val + s) % 28, Nat.mod_lt _ (by omega)⟩

/-- `BitVec 28` circular left shift by `s` positions. -/
@[expose] def rotLeft28BV (s : ℕ) (v : BitVec 28) : BitVec 28 :=
  applyBitTableBV (rotLeft28Table s) v

/-- `bitStringOfBE` intertwines `rotLeft28BV` with `rotLeft28`. -/
theorem bitStringOfBE_rotLeft28BV (s : ℕ) (v : BitVec 28) :
    bitStringOfBE (rotLeft28BV s v) = rotLeft28 s (bitStringOfBE v) := by
  rw [rotLeft28BV, bitStringOfBE_applyBitTableBV]
  funext i
  rw [applyBitTable_apply, rotLeft28_apply]
  rfl

/-- Concrete `BitVec 56` evaluation of `PC-1`. -/
@[expose] def desPermutedKeyBV (k : BitVec 64) : BitVec 56 :=
  applyBitTableBV pc1Table k

/-- Concrete `BitVec 28 × BitVec 28` key-schedule halves `(C_r, D_r)`. -/
@[expose] def desKeyCDBV (k : BitVec 64) : ℕ → BitVec 28 × BitVec 28
  | 0 =>
    let kp := desPermutedKeyBV k
    (kp.extractLsb' 28 28, kp.extractLsb' 0 28)
  | r + 1 =>
    if h : r < 16 then
      let cd := desKeyCDBV k r
      (rotLeft28BV (shiftSchedule ⟨r, h⟩) cd.1, rotLeft28BV (shiftSchedule ⟨r, h⟩) cd.2)
    else
      desKeyCDBV k r

private theorem halfSplitEquiv_56_bitStringOfBE (v : BitVec 56) :
    BitString.halfSplitEquiv 56 (bitStringOfBE v) =
      (bitStringOfBE (v.extractLsb' 28 28), bitStringOfBE (v.extractLsb' 0 28)) := by
  simpa using halfSplitEquiv_bitStringOfBE (m := 28) v

private theorem halfSplitEquiv_64_bitStringOfBE (v : BitVec 64) :
    BitString.halfSplitEquiv 64 (bitStringOfBE v) =
      (bitStringOfBE (v.extractLsb' 32 32), bitStringOfBE (v.extractLsb' 0 32)) := by
  simpa using halfSplitEquiv_bitStringOfBE (m := 32) v

private theorem desKeyCDBV_zero (k : BitVec 64) :
    desKeyCDBV k 0 =
      ((desPermutedKeyBV k).extractLsb' 28 28, (desPermutedKeyBV k).extractLsb' 0 28) :=
  rfl

private theorem desKeyCDBV_succ (k : BitVec 64) (r : ℕ) (h : r < 16) :
    desKeyCDBV k (r + 1) =
      (rotLeft28BV (shiftSchedule ⟨r, h⟩) (desKeyCDBV k r).1,
       rotLeft28BV (shiftSchedule ⟨r, h⟩) (desKeyCDBV k r).2) := by
  simp only [desKeyCDBV, h, ↓reduceDIte]

/-- `desKeyCDBV` agrees with `desKeyCD` under `bitStringOfBE` for every round `r`. -/
theorem desKeyCD_bitStringOfBE (k : BitVec 64) (r : ℕ) :
    desKeyCD (bitStringOfBE k) r =
      (bitStringOfBE (desKeyCDBV k r).1, bitStringOfBE (desKeyCDBV k r).2) := by
  induction r with
  | zero =>
    rw [desKeyCD_zero, desPermutedKey_eq, ← bitStringOfBE_applyBitTableBV,
      ← desPermutedKeyBV, desKeyCDBV_zero, halfSplitEquiv_56_bitStringOfBE]
  | succ r ih =>
    by_cases h : r < 16
    · rw [desKeyCD_succ, desKeyCDBV_succ k r h]
      simp only [h, ↓reduceDIte, ih, bitStringOfBE_rotLeft28BV]
    · simp only [desKeyCD_succ, desKeyCDBV, h, ↓reduceDIte, ih]

/-- Concrete `BitVec 48` evaluation of round subkey `K_{r+1}` (`r : Fin 16`). -/
@[expose] def desSubkeyBV (k : BitVec 64) (r : Fin 16) : BitVec 48 :=
  let cd := desKeyCDBV k (r.val + 1)
  applyBitTableBV pc2Table (cd.1 ++ cd.2)

private theorem halfSplitEquiv_symm_bitStringOfBE {m : ℕ} (u v : BitVec m) :
    (BitString.halfSplitEquiv (m + m)).symm
      (bitStringOfBE (u.cast (by omega)), bitStringOfBE (v.cast (by omega))) =
      bitStringOfBE (u ++ v) := by
  apply (BitString.halfSplitEquiv (m + m)).injective
  rw [Equiv.apply_symm_apply, halfSplitEquiv_bitStringOfBE]
  ext i
  · simp only [bitStringOfBE_apply, BitVec.getMsbD, BitVec.getLsbD_cast,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, i.isLt, decide_true, Bool.true_and,
      show (m + m) / 2 - 1 - i.val < m by omega,
      show ¬ m + ((m + m) / 2 - 1 - i.val) < m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [bitStringOfBE_apply, BitVec.getMsbD, BitVec.getLsbD_cast,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, i.isLt, decide_true, Bool.true_and,
      Nat.zero_add, show m + m - (m + m) / 2 - 1 - i.val < m by omega, ↓reduceIte]

private theorem halfSplitEquiv_56_symm_bitStringOfBE (u v : BitVec 28) :
    (BitString.halfSplitEquiv 56).symm (bitStringOfBE u, bitStringOfBE v) =
      bitStringOfBE (u ++ v) := by
  simpa using halfSplitEquiv_symm_bitStringOfBE (m := 28) u v

private theorem halfSplitEquiv_64_symm_bitStringOfBE (u v : BitVec 32) :
    (BitString.halfSplitEquiv 64).symm (bitStringOfBE u, bitStringOfBE v) =
      bitStringOfBE (u ++ v) := by
  simpa using halfSplitEquiv_symm_bitStringOfBE (m := 32) u v

/-- `desSubkeyBV` agrees with `desSubkey` under `bitStringOfBE`. -/
theorem desSubkey_bitStringOfBE (k : BitVec 64) (r : Fin 16) :
    desSubkey (bitStringOfBE k) r = bitStringOfBE (desSubkeyBV k r) := by
  rw [desSubkey_eq, desSubkeyBV, desKeyCD_bitStringOfBE, halfSplitEquiv_56_symm_bitStringOfBE,
    bitStringOfBE_applyBitTableBV]

/-- Ordered list of 16 concrete `BitVec 48` DES round subkeys. -/
@[expose] def desRoundKeysBV (k : BitVec 64) : List (BitVec 48) :=
  List.ofFn (desSubkeyBV k)

/-- `desRoundKeysBV` agrees with `desRoundKeys` under `bitStringOfBE`. -/
theorem desRoundKeys_bitStringOfBE (k : BitVec 64) :
    desRoundKeys (bitStringOfBE k) = (desRoundKeysBV k).map bitStringOfBE := by
  simp only [desRoundKeys_eq, desRoundKeysBV, List.map_ofFn]
  congr 1
  funext r
  exact desSubkey_bitStringOfBE k r

/-- Evaluate S-box `b : Fin 8` on the `b`-th 6-bit chunk of `x : BitVec 48`, returning a
4-bit value in `Fin 16`. -/
@[expose] def desSBoxValBV (x : BitVec 48) (b : Fin 8) : Fin 16 :=
  let base := 6 * b.val
  let row : Fin 4 :=
    ⟨(getMsbFast x base).toNat * 2 + (getMsbFast x (base + 5)).toNat, by
      cases getMsbFast x base <;> cases getMsbFast x (base + 5) <;> decide⟩
  let col : Fin 16 :=
    ⟨(getMsbFast x (base + 1)).toNat * 8 + (getMsbFast x (base + 2)).toNat * 4 +
      (getMsbFast x (base + 3)).toNat * 2 + (getMsbFast x (base + 4)).toNat, by
      cases getMsbFast x (base + 1) <;> cases getMsbFast x (base + 2) <;>
        cases getMsbFast x (base + 3) <;> cases getMsbFast x (base + 4) <;> decide⟩
  sBoxLookup b row col

/-- Tail-recursive big-endian nibble accumulator for the eight DES S-boxes. -/
@[expose] def desSBoxLayerBVLoop (x : BitVec 48) : (k : ℕ) → k ≤ 8 → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    let b : Fin 8 := ⟨7 - k, by omega⟩
    desSBoxLayerBVLoop x k (by omega) (16 * acc + (desSBoxValBV x b).val)

private theorem testBit_16_mul_add (acc v j : ℕ) (hv : v < 16) :
    (16 * acc + v).testBit j = if j < 4 then v.testBit j else acc.testBit (j - 4) := by
  rcases j with _ | _ | _ | _ | j
  · simp only [Nat.testBit_zero, show (0 : ℕ) < 4 by omega, ↓reduceIte]
    rw [show (16 * acc + v) % 2 = v % 2 by omega]
  · simp only [Nat.testBit_succ, Nat.testBit_zero, show (1 : ℕ) < 4 by omega, ↓reduceIte]
    rw [show (16 * acc + v) / 2 % 2 = v / 2 % 2 by omega]
  · simp only [Nat.testBit_succ, Nat.testBit_zero, show (2 : ℕ) < 4 by omega, ↓reduceIte]
    rw [show (16 * acc + v) / 2 / 2 % 2 = v / 2 / 2 % 2 by omega]
  · simp only [Nat.testBit_succ, Nat.testBit_zero, show (3 : ℕ) < 4 by omega, ↓reduceIte]
    rw [show (16 * acc + v) / 2 / 2 / 2 % 2 = v / 2 / 2 / 2 % 2 by omega]
  · simp only [Nat.testBit_succ, show ¬ j + 4 < 4 by omega, ↓reduceIte]
    rw [show (16 * acc + v) / 2 / 2 / 2 / 2 = acc by omega, show j + 1 + 1 + 1 + 1 - 4 = j by omega]

private theorem testBit_desSBoxLayerBVLoop (x : BitVec 48) :
    ∀ (k : ℕ) (hk : k ≤ 8) (acc j : ℕ),
      (desSBoxLayerBVLoop x k hk acc).testBit j =
        if hj : j < 4 * k then
          (desSBoxValBV x ⟨7 - j / 4, by omega⟩).val.testBit (j % 4)
        else
          acc.testBit (j - 4 * k)
  | 0, _, acc, j => by simp [desSBoxLayerBVLoop]
  | k + 1, hk, acc, j => by
    rw [desSBoxLayerBVLoop, testBit_desSBoxLayerBVLoop]
    by_cases hjk : j < 4 * k
    · have hjk1 : j < 4 * (k + 1) := by omega
      simp only [hjk, hjk1, ↓reduceDIte]
    · by_cases hjk1 : j < 4 * (k + 1)
      · have hdiv : j / 4 = k := by omega
        have hmod : j - 4 * k = j % 4 := by omega
        have hmod4 : j % 4 < 4 := by omega
        simp only [hjk, hjk1, ↓reduceDIte,
          testBit_16_mul_add _ _ _ (desSBoxValBV x ⟨7 - k, by omega⟩).isLt, hdiv, hmod, hmod4,
          ↓reduceIte]
      · have hge4 : ¬ j - 4 * k < 4 := by omega
        have hsub : j - 4 * k - 4 = j - 4 * (k + 1) := by omega
        simp only [hjk, hjk1, ↓reduceDIte,
          testBit_16_mul_add _ _ _ (desSBoxValBV x ⟨7 - k, by omega⟩).isLt, hge4, ↓reduceIte,
          hsub]

/-- Concrete `BitVec 32` evaluation of the eight parallel DES S-boxes. -/
@[expose] def desSBoxLayerBV (x : BitVec 48) : BitVec 32 :=
  BitVec.ofNat 32 (desSBoxLayerBVLoop x 8 le_rfl 0)

/-- `desSBoxLayerBV` agrees with `desSBoxLayer` under `bitStringOfBE`. -/
theorem bitStringOfBE_desSBoxLayerBV (x : BitVec 48) :
    bitStringOfBE (desSBoxLayerBV x) = desSBoxLayer (bitStringOfBE x) := by
  funext i
  have hlt : 31 - i.val < 32 := by omega
  have hdiv : 7 - (31 - i.val) / 4 = i.val / 4 := by omega
  have hmod : (31 - i.val) % 4 = 3 - i.val % 4 := by omega
  have hmod4 : i.val % 4 < 4 := by omega
  have hrem4 : 3 - i.val % 4 < 4 := by omega
  rw [bitStringOfBE_apply, desSBoxLayerBV, desSBoxLayer_apply]
  simp only [BitVec.getMsbD, i.isLt, hmod4, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
    hlt, hrem4, testBit_desSBoxLayerBVLoop, ↓reduceDIte]
  have hb : (⟨7 - (31 - i.val) / 4, by omega⟩ : Fin 8) = ⟨i.val / 4, by omega⟩ :=
    Fin.ext hdiv
  rw [hb, hmod]
  set b : Fin 8 := ⟨i.val / 4, by omega⟩
  have h0 : getMsbFast x (6 * b.val) = x.getMsbD (6 * b.val) :=
    getMsbFast_eq_getMsbD x (by omega)
  have h1 : getMsbFast x (6 * b.val + 1) = x.getMsbD (6 * b.val + 1) :=
    getMsbFast_eq_getMsbD x (by omega)
  have h2 : getMsbFast x (6 * b.val + 2) = x.getMsbD (6 * b.val + 2) :=
    getMsbFast_eq_getMsbD x (by omega)
  have h3 : getMsbFast x (6 * b.val + 3) = x.getMsbD (6 * b.val + 3) :=
    getMsbFast_eq_getMsbD x (by omega)
  have h4 : getMsbFast x (6 * b.val + 4) = x.getMsbD (6 * b.val + 4) :=
    getMsbFast_eq_getMsbD x (by omega)
  have h5 : getMsbFast x (6 * b.val + 5) = x.getMsbD (6 * b.val + 5) :=
    getMsbFast_eq_getMsbD x (by omega)
  have hsub4 : 4 - 1 - i.val % 4 = 3 - i.val % 4 := by omega
  simp only [desSBoxValBV, h0, h1, h2, h3, h4, h5, bitStringOfBE_apply, hsub4]
  rfl

/-- Concrete `BitVec 32` evaluation of the DES round function `f(R, K)`. -/
@[expose] def desRoundFnBV (r : BitVec 32) (subkey : BitVec 48) : BitVec 32 :=
  applyBitTableBV pBoxTable (desSBoxLayerBV (applyBitTableBV expandTable r ^^^ subkey))

/-- `desRoundFnBV` agrees with `desRoundFn` under `bitStringOfBE`. -/
theorem bitStringOfBE_desRoundFnBV (r : BitVec 32) (subkey : BitVec 48) :
    bitStringOfBE (desRoundFnBV r subkey) =
      desRoundFn (bitStringOfBE r) (bitStringOfBE subkey) := by
  rw [desRoundFnBV, desRoundFn_eq, desExpand_eq, bitStringOfBE_applyBitTableBV,
    bitStringOfBE_desSBoxLayerBV, bitStringOfBE_xor, bitStringOfBE_applyBitTableBV]
  funext i
  rw [applyBitTable_apply, desPBox_apply]

/-- Single concrete `BitVec 32 × BitVec 32` Feistel round `(L, R) ↦ (R, L ⊕ f(R, K))`. -/
@[expose] def desFeistelStepBV (lr : BitVec 32 × BitVec 32) (subkey : BitVec 48) :
    BitVec 32 × BitVec 32 :=
  (lr.2, lr.1 ^^^ desRoundFnBV lr.2 subkey)

private theorem feistelNetwork_bitStringOfBE (ks : List (BitVec 48))
    (lr : BitVec 32 × BitVec 32) :
    feistelNetwork ((ks.map bitStringOfBE).map fun k r => desRoundFn r k)
      (bitStringOfBE lr.1, bitStringOfBE lr.2) =
      let q := ks.foldl desFeistelStepBV lr
      (bitStringOfBE q.1, bitStringOfBE q.2) := by
  induction ks generalizing lr with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, feistelNetwork_cons, Equiv.trans_apply, feistelRoundEquiv_apply,
      feistelRound, List.foldl_cons, desFeistelStepBV]
    rw [← bitStringOfBE_desRoundFnBV, ← bitStringOfBE_xor]
    exact ih (lr.2, lr.1 ^^^ desRoundFnBV lr.2 k)

/-- Concrete `BitVec 64` evaluation of `desFeistelEquiv` for any list of round subkeys `ks`. -/
@[expose] def desFeistelBV (ks : List (BitVec 48)) (block : BitVec 64) : BitVec 64 :=
  let ip := applyBitTableBV ipTable block
  let lr0 : BitVec 32 × BitVec 32 := (ip.extractLsb' 32 32, ip.extractLsb' 0 32)
  let lr16 := ks.foldl desFeistelStepBV lr0
  applyBitTableBV fpTable (lr16.2 ++ lr16.1)

/-- `desFeistelBV` agrees identically with `desFeistelEquiv` under `bitStringOfBE`. -/
theorem desFeistelEquiv_bitStringOfBE (ks : List (BitVec 48)) (block : BitVec 64) :
    desFeistelEquiv (ks.map bitStringOfBE) (bitStringOfBE block) =
      bitStringOfBE (desFeistelBV ks block) := by
  have hip : desInitialPerm (bitStringOfBE block) =
      bitStringOfBE (applyBitTableBV ipTable block) := by
    rw [bitStringOfBE_applyBitTableBV]
    funext i
    rw [desInitialPerm_apply, applyBitTable_apply]
  rw [desFeistelEquiv_apply, hip, halfSplitEquiv_64_bitStringOfBE]
  rw [feistelNetwork_bitStringOfBE ks
    ((applyBitTableBV ipTable block).extractLsb' 32 32,
     (applyBitTableBV ipTable block).extractLsb' 0 32)]
  simp only [Prod.swap_prod_mk]
  rw [halfSplitEquiv_64_symm_bitStringOfBE, desFeistelBV, bitStringOfBE_applyBitTableBV]
  funext i
  rw [desFinalPerm_apply, applyBitTable_apply]

/-- Concrete `BitVec 64` DES encryption. -/
@[expose] def desEncryptBV (k m : BitVec 64) : BitVec 64 :=
  desFeistelBV (desRoundKeysBV k) m

/-- Concrete `BitVec 64` DES decryption (same Feistel pipeline with reversed round subkeys). -/
@[expose] def desDecryptBV (k c : BitVec 64) : BitVec 64 :=
  desFeistelBV (desRoundKeysBV k).reverse c

/-- `desEncrypt` on `bitStringOfBE` inputs equals `bitStringOfBE` of `desEncryptBV`. -/
theorem desEncrypt_bitStringOfBE (k m : BitVec 64) :
    desEncrypt (bitStringOfBE k) (bitStringOfBE m) = bitStringOfBE (desEncryptBV k m) := by
  rw [desEncrypt_eq_feistel, desEncryptBV, desRoundKeys_bitStringOfBE]
  exact desFeistelEquiv_bitStringOfBE (desRoundKeysBV k) m

/-- `desDecrypt` on `bitStringOfBE` inputs equals `bitStringOfBE` of `desDecryptBV`. -/
theorem desDecrypt_bitStringOfBE (k c : BitVec 64) :
    desDecrypt (bitStringOfBE k) (bitStringOfBE c) = bitStringOfBE (desDecryptBV k c) := by
  rw [desDecrypt_eq_feistel, desDecryptBV, desRoundKeys_bitStringOfBE, ← List.map_reverse]
  exact desFeistelEquiv_bitStringOfBE (desRoundKeysBV k).reverse c

/-! ### Worked DES Test Vector from §5–§6 (`main.tex:745–1014`) -/

/-- Worked plaintext `M = 0123456789ABCDEF` (§5, `main.tex:747`). -/
@[expose] def examplePlaintextBV : BitVec 64 := 0x0123456789ABCDEF#64

/-- Worked key `K = 133457799BBCDFF1` (§5, `main.tex:754`). -/
@[expose] def exampleKeyBV : BitVec 64 := 0x133457799BBCDFF1#64

/-- Expected ciphertext `C = 85E813540F0AB405` (§6, `main.tex:1012–1014`). -/
@[expose] def exampleCiphertextBV : BitVec 64 := 0x85E813540F0AB405#64

/-- Worked plaintext `M` as a `Cslib.BitString 64`. -/
def examplePlaintext : BitString 64 := bitStringOfBE examplePlaintextBV

/-- Worked key `K` as a `Cslib.BitString 64`. -/
def exampleKey : BitString 64 := bitStringOfBE exampleKeyBV

/-- Expected ciphertext `C` as a `Cslib.BitString 64`. -/
def exampleCiphertext : BitString 64 := bitStringOfBE exampleCiphertextBV

/-- Expected 17 half-key pairs `(C_0, D_0), …, (C_16, D_16)` listed in §6 (`main.tex:786–819`). -/
@[expose] def expectedKeyCD : List (BitVec 28 × BitVec 28) :=
  [(0xF0CCAAF#28, 0x556678F#28),
   (0xE19955F#28, 0xAACCF1E#28),
   (0xC332ABF#28, 0x5599E3D#28),
   (0x0CCAAFF#28, 0x56678F5#28),
   (0x332ABFC#28, 0x599E3D5#28),
   (0xCCAAFF0#28, 0x6678F55#28),
   (0x32ABFC3#28, 0x99E3D55#28),
   (0xCAAFF0C#28, 0x678F556#28),
   (0x2ABFC33#28, 0x9E3D559#28),
   (0x557F866#28, 0x3C7AAB3#28),
   (0x55FE199#28, 0xF1EAACC#28),
   (0x57F8665#28, 0xC7AAB33#28),
   (0x5FE1995#28, 0x1EAACCF#28),
   (0x7F86655#28, 0x7AAB33C#28),
   (0xFE19955#28, 0xEAACCF1#28),
   (0xF866557#28, 0xAAB33C7#28),
   (0xF0CCAAF#28, 0x556678F#28)]

/-- Expected 16 round subkeys `K_1, …, K_16` listed in §6 (`main.tex:879–894`). -/
@[expose] def expectedRoundKeys : List (BitVec 48) :=
  [0x1B02EFFC7072#48,
   0x79AED9DBC9E5#48,
   0x55FC8A42CF99#48,
   0x72ADD6DB351D#48,
   0x7CEC07EB53A8#48,
   0x63A53E507B2F#48,
   0xEC84B7F618BC#48,
   0xF78A3AC13BFB#48,
   0xE0DBEBEDE781#48,
   0xB1F347BA464F#48,
   0x215FD3DED386#48,
   0x7571F59467E9#48,
   0x97C5D1FABA41#48,
   0x5F43B7F2E73A#48,
   0xBF918D3D3F0A#48,
   0xCB3D8B0E17F5#48]

/-- Verification of `K_+ = PC-1(K)` (§6, `main.tex:781–782`). -/
theorem example_pc1_eq :
    desPermutedKeyBV exampleKeyBV = 0xF0CCAAF556678F#56 := by
  decide

private theorem example_keyCD_step :
    desKeyCDBV exampleKeyBV 0 = (0xF0CCAAF#28, 0x556678F#28) ∧
    desKeyCDBV exampleKeyBV 1 = (0xE19955F#28, 0xAACCF1E#28) ∧
    desKeyCDBV exampleKeyBV 2 = (0xC332ABF#28, 0x5599E3D#28) ∧
    desKeyCDBV exampleKeyBV 3 = (0x0CCAAFF#28, 0x56678F5#28) ∧
    desKeyCDBV exampleKeyBV 4 = (0x332ABFC#28, 0x599E3D5#28) ∧
    desKeyCDBV exampleKeyBV 5 = (0xCCAAFF0#28, 0x6678F55#28) ∧
    desKeyCDBV exampleKeyBV 6 = (0x32ABFC3#28, 0x99E3D55#28) ∧
    desKeyCDBV exampleKeyBV 7 = (0xCAAFF0C#28, 0x678F556#28) ∧
    desKeyCDBV exampleKeyBV 8 = (0x2ABFC33#28, 0x9E3D559#28) ∧
    desKeyCDBV exampleKeyBV 9 = (0x557F866#28, 0x3C7AAB3#28) ∧
    desKeyCDBV exampleKeyBV 10 = (0x55FE199#28, 0xF1EAACC#28) ∧
    desKeyCDBV exampleKeyBV 11 = (0x57F8665#28, 0xC7AAB33#28) ∧
    desKeyCDBV exampleKeyBV 12 = (0x5FE1995#28, 0x1EAACCF#28) ∧
    desKeyCDBV exampleKeyBV 13 = (0x7F86655#28, 0x7AAB33C#28) ∧
    desKeyCDBV exampleKeyBV 14 = (0xFE19955#28, 0xEAACCF1#28) ∧
    desKeyCDBV exampleKeyBV 15 = (0xF866557#28, 0xAAB33C7#28) ∧
    desKeyCDBV exampleKeyBV 16 = (0xF0CCAAF#28, 0x556678F#28) := by
  have h0 : desKeyCDBV exampleKeyBV 0 = (0xF0CCAAF#28, 0x556678F#28) := by
    rw [desKeyCDBV_zero, example_pc1_eq]; decide
  have h1 : desKeyCDBV exampleKeyBV 1 = (0xE19955F#28, 0xAACCF1E#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 0 (by omega), h0]; decide
  have h2 : desKeyCDBV exampleKeyBV 2 = (0xC332ABF#28, 0x5599E3D#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 1 (by omega), h1]; decide
  have h3 : desKeyCDBV exampleKeyBV 3 = (0x0CCAAFF#28, 0x56678F5#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 2 (by omega), h2]; decide
  have h4 : desKeyCDBV exampleKeyBV 4 = (0x332ABFC#28, 0x599E3D5#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 3 (by omega), h3]; decide
  have h5 : desKeyCDBV exampleKeyBV 5 = (0xCCAAFF0#28, 0x6678F55#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 4 (by omega), h4]; decide
  have h6 : desKeyCDBV exampleKeyBV 6 = (0x32ABFC3#28, 0x99E3D55#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 5 (by omega), h5]; decide
  have h7 : desKeyCDBV exampleKeyBV 7 = (0xCAAFF0C#28, 0x678F556#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 6 (by omega), h6]; decide
  have h8 : desKeyCDBV exampleKeyBV 8 = (0x2ABFC33#28, 0x9E3D559#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 7 (by omega), h7]; decide
  have h9 : desKeyCDBV exampleKeyBV 9 = (0x557F866#28, 0x3C7AAB3#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 8 (by omega), h8]; decide
  have h10 : desKeyCDBV exampleKeyBV 10 = (0x55FE199#28, 0xF1EAACC#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 9 (by omega), h9]; decide
  have h11 : desKeyCDBV exampleKeyBV 11 = (0x57F8665#28, 0xC7AAB33#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 10 (by omega), h10]; decide
  have h12 : desKeyCDBV exampleKeyBV 12 = (0x5FE1995#28, 0x1EAACCF#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 11 (by omega), h11]; decide
  have h13 : desKeyCDBV exampleKeyBV 13 = (0x7F86655#28, 0x7AAB33C#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 12 (by omega), h12]; decide
  have h14 : desKeyCDBV exampleKeyBV 14 = (0xFE19955#28, 0xEAACCF1#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 13 (by omega), h13]; decide
  have h15 : desKeyCDBV exampleKeyBV 15 = (0xF866557#28, 0xAAB33C7#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 14 (by omega), h14]; decide
  have h16 : desKeyCDBV exampleKeyBV 16 = (0xF0CCAAF#28, 0x556678F#28) := by
    rw [desKeyCDBV_succ exampleKeyBV 15 (by omega), h15]; decide
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- Verification of all 17 half-key pairs `(C_0, D_0), …, (C_16, D_16)` (§6, `main.tex:786–819`). -/
theorem example_keyCD_eq :
    (List.range 17).map (desKeyCDBV exampleKeyBV) = expectedKeyCD := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    example_keyCD_step
  have hrange : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
    decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, expectedKeyCD]

/-- Verification of all 16 round subkeys `K_1, …, K_16` (§6, `main.tex:879–894`). -/
theorem example_roundKeys_eq :
    desRoundKeysBV exampleKeyBV = expectedRoundKeys := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    example_keyCD_step
  have hk1 : desSubkeyBV exampleKeyBV ⟨0, by omega⟩ = 0x1B02EFFC7072#48 := by
    rw [desSubkeyBV, h1]; decide
  have hk2 : desSubkeyBV exampleKeyBV ⟨1, by omega⟩ = 0x79AED9DBC9E5#48 := by
    rw [desSubkeyBV, h2]; decide
  have hk3 : desSubkeyBV exampleKeyBV ⟨2, by omega⟩ = 0x55FC8A42CF99#48 := by
    rw [desSubkeyBV, h3]; decide
  have hk4 : desSubkeyBV exampleKeyBV ⟨3, by omega⟩ = 0x72ADD6DB351D#48 := by
    rw [desSubkeyBV, h4]; decide
  have hk5 : desSubkeyBV exampleKeyBV ⟨4, by omega⟩ = 0x7CEC07EB53A8#48 := by
    rw [desSubkeyBV, h5]; decide
  have hk6 : desSubkeyBV exampleKeyBV ⟨5, by omega⟩ = 0x63A53E507B2F#48 := by
    rw [desSubkeyBV, h6]; decide
  have hk7 : desSubkeyBV exampleKeyBV ⟨6, by omega⟩ = 0xEC84B7F618BC#48 := by
    rw [desSubkeyBV, h7]; decide
  have hk8 : desSubkeyBV exampleKeyBV ⟨7, by omega⟩ = 0xF78A3AC13BFB#48 := by
    rw [desSubkeyBV, h8]; decide
  have hk9 : desSubkeyBV exampleKeyBV ⟨8, by omega⟩ = 0xE0DBEBEDE781#48 := by
    rw [desSubkeyBV, h9]; decide
  have hk10 : desSubkeyBV exampleKeyBV ⟨9, by omega⟩ = 0xB1F347BA464F#48 := by
    rw [desSubkeyBV, h10]; decide
  have hk11 : desSubkeyBV exampleKeyBV ⟨10, by omega⟩ = 0x215FD3DED386#48 := by
    rw [desSubkeyBV, h11]; decide
  have hk12 : desSubkeyBV exampleKeyBV ⟨11, by omega⟩ = 0x7571F59467E9#48 := by
    rw [desSubkeyBV, h12]; decide
  have hk13 : desSubkeyBV exampleKeyBV ⟨12, by omega⟩ = 0x97C5D1FABA41#48 := by
    rw [desSubkeyBV, h13]; decide
  have hk14 : desSubkeyBV exampleKeyBV ⟨13, by omega⟩ = 0x5F43B7F2E73A#48 := by
    rw [desSubkeyBV, h14]; decide
  have hk15 : desSubkeyBV exampleKeyBV ⟨14, by omega⟩ = 0xBF918D3D3F0A#48 := by
    rw [desSubkeyBV, h15]; decide
  have hk16 : desSubkeyBV exampleKeyBV ⟨15, by omega⟩ = 0xCB3D8B0E17F5#48 := by
    rw [desSubkeyBV, h16]; decide
  have hof : ∀ f : Fin 16 → BitVec 48, List.ofFn f =
      [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩,
       f ⟨4, by omega⟩, f ⟨5, by omega⟩, f ⟨6, by omega⟩, f ⟨7, by omega⟩,
       f ⟨8, by omega⟩, f ⟨9, by omega⟩, f ⟨10, by omega⟩, f ⟨11, by omega⟩,
       f ⟨12, by omega⟩, f ⟨13, by omega⟩, f ⟨14, by omega⟩, f ⟨15, by omega⟩] :=
    fun _ => rfl
  rw [desRoundKeysBV, hof, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13,
    hk14, hk15, hk16]
  rfl

/-- Verification of `IP(M)`, `L_0`, and `R_0` (§6, `main.tex:900, 908, 910`). -/
theorem example_initialPerm_eq :
    let ip := applyBitTableBV ipTable examplePlaintextBV
    ip = 0xCC00CCFFF0AAF0AA#64 ∧
    ip.extractLsb' 32 32 = 0xCC00CCFF#32 ∧
    ip.extractLsb' 0 32 = 0xF0AAF0AA#32 := by
  have hip : applyBitTableBV ipTable examplePlaintextBV = 0xCC00CCFFF0AAF0AA#64 := by decide
  refine ⟨hip, ?_, ?_⟩
  · rw [hip]; decide
  · rw [hip]; decide

/-- Verification of the entire Round 1 trace (§6, `main.tex:929–992`): `E(R_0)`, `K_1 ⊕ E(R_0)`,
`S_1(B_1)…S_8(B_8)`, `f(R_0, K_1)`, `L_1`, and `R_1`. -/
theorem example_round1_trace :
    let l0 := 0xCC00CCFF#32
    let r0 := 0xF0AAF0AA#32
    let k1 := desSubkeyBV exampleKeyBV ⟨0, by omega⟩
    let er0 := applyBitTableBV expandTable r0
    let x1 := er0 ^^^ k1
    let s1 := desSBoxLayerBV x1
    let f1 := desRoundFnBV r0 k1
    let lr1 := desFeistelStepBV (l0, r0) k1
    er0 = 0x7A15557A1555#48 ∧
    x1 = 0x6117BA866527#48 ∧
    s1 = 0x5C82B597#32 ∧
    f1 = 0x234AA9BB#32 ∧
    lr1 = (0xF0AAF0AA#32, 0xEF4A6544#32) := by
  have hk1 : desSubkeyBV exampleKeyBV ⟨0, by omega⟩ = 0x1B02EFFC7072#48 := by
    have h := congrArg (fun l => l.getD 0 0#48) example_roundKeys_eq
    simpa [desRoundKeysBV, expectedRoundKeys] using h
  have her : applyBitTableBV expandTable 0xF0AAF0AA#32 = 0x7A15557A1555#48 := by decide
  have hx1 : (0x7A15557A1555#48 : BitVec 48) ^^^ 0x1B02EFFC7072#48 = 0x6117BA866527#48 := by decide
  have hs1 : desSBoxLayerBV 0x6117BA866527#48 = 0x5C82B597#32 := by decide
  have hf1 : applyBitTableBV pBoxTable 0x5C82B597#32 = 0x234AA9BB#32 := by decide
  have hxor : (0xCC00CCFF#32 : BitVec 32) ^^^ 0x234AA9BB#32 = 0xEF4A6544#32 := by decide
  refine ⟨her, ?_, ?_, ?_, ?_⟩
  · rw [her, hk1, hx1]
  · rw [her, hk1, hx1, hs1]
  · rw [desRoundFnBV, her, hk1, hx1, hs1, hf1]
  · rw [desFeistelStepBV, desRoundFnBV, her, hk1, hx1, hs1, hf1, hxor]

private theorem example_rounds_fold :
    expectedRoundKeys.foldl desFeistelStepBV (0xCC00CCFF#32, 0xF0AAF0AA#32) =
      (0x43423234#32, 0x0A4CD995#32) := by
  have r1 : desFeistelStepBV (0xCC00CCFF#32, 0xF0AAF0AA#32) 0x1B02EFFC7072#48 =
      (0xF0AAF0AA#32, 0xEF4A6544#32) := by decide
  have r2 : desFeistelStepBV (0xF0AAF0AA#32, 0xEF4A6544#32) 0x79AED9DBC9E5#48 =
      (0xEF4A6544#32, 0xCC017709#32) := by decide
  have r3 : desFeistelStepBV (0xEF4A6544#32, 0xCC017709#32) 0x55FC8A42CF99#48 =
      (0xCC017709#32, 0xA25C0BF4#32) := by decide
  have r4 : desFeistelStepBV (0xCC017709#32, 0xA25C0BF4#32) 0x72ADD6DB351D#48 =
      (0xA25C0BF4#32, 0x77220045#32) := by decide
  have r5 : desFeistelStepBV (0xA25C0BF4#32, 0x77220045#32) 0x7CEC07EB53A8#48 =
      (0x77220045#32, 0x8A4FA637#32) := by decide
  have r6 : desFeistelStepBV (0x77220045#32, 0x8A4FA637#32) 0x63A53E507B2F#48 =
      (0x8A4FA637#32, 0xE967CD69#32) := by decide
  have r7 : desFeistelStepBV (0x8A4FA637#32, 0xE967CD69#32) 0xEC84B7F618BC#48 =
      (0xE967CD69#32, 0x064ABA10#32) := by decide
  have r8 : desFeistelStepBV (0xE967CD69#32, 0x064ABA10#32) 0xF78A3AC13BFB#48 =
      (0x064ABA10#32, 0xD5694B90#32) := by decide
  have r9 : desFeistelStepBV (0x064ABA10#32, 0xD5694B90#32) 0xE0DBEBEDE781#48 =
      (0xD5694B90#32, 0x247CC67A#32) := by decide
  have r10 : desFeistelStepBV (0xD5694B90#32, 0x247CC67A#32) 0xB1F347BA464F#48 =
      (0x247CC67A#32, 0xB7D5D7B2#32) := by decide
  have r11 : desFeistelStepBV (0x247CC67A#32, 0xB7D5D7B2#32) 0x215FD3DED386#48 =
      (0xB7D5D7B2#32, 0xC5783C78#32) := by decide
  have r12 : desFeistelStepBV (0xB7D5D7B2#32, 0xC5783C78#32) 0x7571F59467E9#48 =
      (0xC5783C78#32, 0x75BD1858#32) := by decide
  have r13 : desFeistelStepBV (0xC5783C78#32, 0x75BD1858#32) 0x97C5D1FABA41#48 =
      (0x75BD1858#32, 0x18C3155A#32) := by decide
  have r14 : desFeistelStepBV (0x75BD1858#32, 0x18C3155A#32) 0x5F43B7F2E73A#48 =
      (0x18C3155A#32, 0xC28C960D#32) := by decide
  have r15 : desFeistelStepBV (0x18C3155A#32, 0xC28C960D#32) 0xBF918D3D3F0A#48 =
      (0xC28C960D#32, 0x43423234#32) := by decide
  have r16 : desFeistelStepBV (0xC28C960D#32, 0x43423234#32) 0xCB3D8B0E17F5#48 =
      (0x43423234#32, 0x0A4CD995#32) := by decide
  simp only [expectedRoundKeys, List.foldl_cons, List.foldl_nil, r1, r2, r3, r4, r5, r6, r7, r8,
    r9, r10, r11, r12, r13, r14, r15, r16]

/-- Verification of Round 16 halves `(L_16, R_16)` and swapped pre-output `R_16 L_16`
(§6, `main.tex:1005–1010`). -/
theorem example_round16_trace :
    let ip := applyBitTableBV ipTable examplePlaintextBV
    let lr0 : BitVec 32 × BitVec 32 := (ip.extractLsb' 32 32, ip.extractLsb' 0 32)
    let lr16 := (desRoundKeysBV exampleKeyBV).foldl desFeistelStepBV lr0
    lr16 = (0x43423234#32, 0x0A4CD995#32) ∧
    lr16.2 ++ lr16.1 = 0x0A4CD99543423234#64 := by
  obtain ⟨_, hl0, hr0⟩ := example_initialPerm_eq
  have hfold : (desRoundKeysBV exampleKeyBV).foldl desFeistelStepBV
      ((applyBitTableBV ipTable examplePlaintextBV).extractLsb' 32 32,
       (applyBitTableBV ipTable examplePlaintextBV).extractLsb' 0 32) =
      (0x43423234#32, 0x0A4CD995#32) := by
    rw [hl0, hr0, example_roundKeys_eq, example_rounds_fold]
  refine ⟨hfold, ?_⟩
  rw [hfold]
  decide

/-- Concrete `BitVec 64` verification of the full DES encryption output
`C = 85E813540F0AB405` (§6, `main.tex:1011–1014`). -/
theorem example_desEncryptBV_eq :
    desEncryptBV exampleKeyBV examplePlaintextBV = exampleCiphertextBV := by
  obtain ⟨_, hpre⟩ := example_round16_trace
  have hfp : applyBitTableBV fpTable 0x0A4CD99543423234#64 = exampleCiphertextBV := by decide
  rw [desEncryptBV, desFeistelBV, hpre, hfp]

/-- **Canonical `Cslib.BitString` verification of the §5–§6 worked DES encryption test vector**:
`E(0x133457799BBCDFF1, 0x0123456789ABCDEF) = 0x85E813540F0AB405` (`main.tex:1011–1014`). -/
theorem example_desEncrypt_eq :
    desEncrypt exampleKey examplePlaintext = exampleCiphertext := by
  simp only [exampleKey, examplePlaintext, exampleCiphertext, desEncrypt_bitStringOfBE,
    example_desEncryptBV_eq]

/-- **Canonical `Cslib.BitString` verification of DES decryption on the §5–§6 worked test vector**:
`D(0x133457799BBCDFF1, 0x85E813540F0AB405) = 0x0123456789ABCDEF` (`main.tex:1014`). -/
theorem example_desDecrypt_eq :
    desDecrypt exampleKey exampleCiphertext = examplePlaintext := by
  rw [← example_desEncrypt_eq, desDecrypt_desEncrypt]

/-- Non-degeneracy witness: DES encryption of `examplePlaintext` differs from the plaintext. -/
theorem example_desEncrypt_ne_plaintext :
    desEncrypt exampleKey examplePlaintext ≠ examplePlaintext := by
  rw [example_desEncrypt_eq]
  intro h
  have hbv : exampleCiphertextBV = examplePlaintextBV := bitStringOfBE_injective h
  revert hbv; decide

private theorem zeroKey_desEncryptBV_eq :
    desEncryptBV 0x0000000000000000#64 examplePlaintextBV = 0x617B3A0CE8F07100#64 := by
  have hcd : ∀ r, desKeyCDBV 0x0000000000000000#64 r = (0#28, 0#28) := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      by_cases h : r < 16
      · simp only [desKeyCDBV, h, ↓reduceDIte, ih]
        have hrot : ∀ s : ℕ, rotLeft28BV s 0#28 = 0#28 := fun s => by
          apply bitStringOfBE_injective
          rw [bitStringOfBE_rotLeft28BV, bitStringOfBE_zero]
          funext i
          rw [rotLeft28_apply]
          rfl
        rw [hrot]
      · simp only [desKeyCDBV, h, ↓reduceDIte, ih]
  have hsub : ∀ r : Fin 16, desSubkeyBV 0x0000000000000000#64 r = 0#48 := fun r => by
    simp only [desSubkeyBV, hcd]
    decide
  have hks : desRoundKeysBV 0x0000000000000000#64 = List.replicate 16 0#48 := by
    rw [desRoundKeysBV, show desSubkeyBV 0x0000000000000000#64 = fun _ => 0#48 from funext hsub,
      List.ofFn_const]
  obtain ⟨_, hl0, hr0⟩ := example_initialPerm_eq
  have r1 : desFeistelStepBV (0xCC00CCFF#32, 0xF0AAF0AA#32) 0#48 =
      (0xF0AAF0AA#32, 0xEB5B0EC5#32) := by decide
  have r2 : desFeistelStepBV (0xF0AAF0AA#32, 0xEB5B0EC5#32) 0#48 =
      (0xEB5B0EC5#32, 0xD7D00B7A#32) := by decide
  have r3 : desFeistelStepBV (0xEB5B0EC5#32, 0xD7D00B7A#32) 0#48 =
      (0xD7D00B7A#32, 0xA08F030B#32) := by decide
  have r4 : desFeistelStepBV (0xD7D00B7A#32, 0xA08F030B#32) 0#48 =
      (0xA08F030B#32, 0x0F267734#32) := by decide
  have r5 : desFeistelStepBV (0xA08F030B#32, 0x0F267734#32) 0#48 =
      (0x0F267734#32, 0x6AB22BCA#32) := by decide
  have r6 : desFeistelStepBV (0x0F267734#32, 0x6AB22BCA#32) 0#48 =
      (0x6AB22BCA#32, 0x9B95BBFB#32) := by decide
  have r7 : desFeistelStepBV (0x6AB22BCA#32, 0x9B95BBFB#32) 0#48 =
      (0x9B95BBFB#32, 0xCF0A09D1#32) := by decide
  have r8 : desFeistelStepBV (0x9B95BBFB#32, 0xCF0A09D1#32) 0#48 =
      (0xCF0A09D1#32, 0xDC09913B#32) := by decide
  have r9 : desFeistelStepBV (0xCF0A09D1#32, 0xDC09913B#32) 0#48 =
      (0xDC09913B#32, 0x7A6358D8#32) := by decide
  have r10 : desFeistelStepBV (0xDC09913B#32, 0x7A6358D8#32) 0#48 =
      (0x7A6358D8#32, 0x4B74B4AC#32) := by decide
  have r11 : desFeistelStepBV (0x7A6358D8#32, 0x4B74B4AC#32) 0#48 =
      (0x4B74B4AC#32, 0x49BFB228#32) := by decide
  have r12 : desFeistelStepBV (0x4B74B4AC#32, 0x49BFB228#32) 0#48 =
      (0x49BFB228#32, 0x759202E1#32) := by decide
  have r13 : desFeistelStepBV (0x49BFB228#32, 0x759202E1#32) 0#48 =
      (0x759202E1#32, 0x8D25F4F2#32) := by decide
  have r14 : desFeistelStepBV (0x759202E1#32, 0x8D25F4F2#32) 0#48 =
      (0x8D25F4F2#32, 0xEE553001#32) := by decide
  have r15 : desFeistelStepBV (0x8D25F4F2#32, 0xEE553001#32) 0#48 =
      (0xEE553001#32, 0x30771E06#32) := by decide
  have r16 : desFeistelStepBV (0xEE553001#32, 0x30771E06#32) 0#48 =
      (0x30771E06#32, 0x73660843#32) := by decide
  have hfp : applyBitTableBV fpTable (0x73660843#32 ++ 0x30771E06#32) = 0x617B3A0CE8F07100#64 := by
    decide
  rw [desEncryptBV, desFeistelBV, hks, hl0, hr0]
  simp only [List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
  exact hfp

/-- Key-sensitivity witness (§1.2, `main.tex:532`): two distinct keys produce distinct DES
ciphertexts on the same plaintext `examplePlaintext`. -/
theorem desEncrypt_distinct_keys_witness :
    ∃ k₁ k₂ : BitString 64,
      k₁ ≠ k₂ ∧ desEncrypt k₁ examplePlaintext ≠ desEncrypt k₂ examplePlaintext := by
  refine ⟨exampleKey, bitStringOfBE 0x0000000000000000#64, ?_, ?_⟩
  · intro h
    have hbv : exampleKeyBV = 0x0000000000000000#64 := bitStringOfBE_injective h
    revert hbv; decide
  · rw [example_desEncrypt_eq]
    intro h
    rw [examplePlaintext, desEncrypt_bitStringOfBE, zeroKey_desEncryptBV_eq] at h
    have hbv : exampleCiphertextBV = 0x617B3A0CE8F07100#64 := bitStringOfBE_injective h
    revert hbv; decide

end Papers.arxiv_2301_05530
