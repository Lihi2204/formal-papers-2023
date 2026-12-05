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

public import CslibFrontier.Crypto.Primitives.BlockCipher.ECB
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2301_05530.Cipher
import Mathlib.Data.Nat.Choose.Basic

/-!
# DES Modes of Operation, Stream-Cipher Error Locality, Padding, and Key-Scaling Laws

This module formalizes the cryptographic properties and block-cipher modes presented in
`arXiv:2301.05530` (§1.2, §7, §8, §8.1), reusing canonical `CslibFrontier` carriers:

- **NIST Modes of Operation instantiated with DES** (§8.1, `main.tex:1035–1065`):
  - **ECB** (`desECB`, built via `Cslib.Crypto.Cipher.ecb`): correctness (`desECB_correct`),
    identical-block deterministic leakage (`desECB_identical_blocks`), and advantage-`1` two-block
    distinguisher (`desECB_twoBlockAdversary_advantage`, via
    `Cslib.Crypto.ECB.advantage_twoBlockAdversary`).
  - **CBC** (`desCBCEncrypt`, `desCBCDecrypt`, via `Cslib.Crypto.cbcEncryptBlocks` /
    `cbcDecryptBlocks`): round-trip invertibility and single-bit error propagation
    (`desCBC_flipBit`).
  - **CFB** (`desCFBEncrypt`, `desCFBDecrypt`, via `Cslib.Crypto.cfbEncryptBlocks` /
    `cfbDecryptBlocks`): round-trip invertibility and single-bit error propagation
    (`desCFB_flipBit`).
  - **OFB** (`desOFBEncrypt`, `desOFBDecrypt`, via `Cslib.Crypto.ofbEncryptBlocks` /
    `ofbDecryptBlocks`): round-trip invertibility and zero cross-bit error propagation
    (`desOFB_flipBit`).
  - **CTR** (`desCTREncrypt`, `desCTRDecrypt`, via `Cslib.Crypto.ctrEncryptBlocks` /
    `ctrDecryptBlocks`): round-trip invertibility and zero cross-bit error propagation
    (`desCTR_flipBit`).
- **Stream-cipher zero error propagation** (§7, `main.tex:1020`): XOR stream encryption/decryption
  and proof that a single ciphertext bit error affects only the corresponding plaintext bit
  (`streamDecrypt_flipBit`).
- **Block-cipher `10*` bit padding** (§7, `main.tex:1024`): `padOneZero` and `unpadOneZero`,
  proving block-size divisibility (`padOneZero_length_dvd`), exact inversion
  (`unpadOneZero_padOneZero`), and injectivity (`padOneZero_injective`).
- **Symmetric vs. asymmetric key-distribution scaling** (§8, `main.tex:1031`): in an `n`-user
  network, pairwise symmetric communication requires `n * (n - 1) / 2` keys
  (`card_symmetricNetworkKeys`) with `n - 1` keys per user (`card_userSymmetricKeys`), strictly
  exceeding the `n` asymmetric key pairs required whenever `n ≥ 4`
  (`asymmetric_fewer_keys_than_symmetric`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_05530

open Cslib

/-! ### DES Modes of Operation (§8.1, `main.tex:1035–1065`) -/

/-- DES in Electronic Codebook (ECB) mode, instantiated via `Cslib.Crypto.Cipher.ecb`
(§8.1, `main.tex:1039, 1048`). -/
def desECB : Cslib.Crypto.Cipher (BitString 64) (List (BitString 64)) (List (BitString 64)) :=
  Cslib.Crypto.Cipher.ecb desEncryptEquiv

/-- DES-ECB satisfies `Cslib.Crypto.Cipher.Correct`. -/
theorem desECB_correct : desECB.Correct :=
  Cslib.Crypto.Cipher.ecb_correct desEncryptEquiv

/-- Identical plaintext blocks encrypt to identical ciphertext blocks under DES-ECB
(§7 `main.tex:1024`, §8.1 `main.tex:1048`). -/
theorem desECB_identical_blocks (k : BitString 64) (ms : List (BitString 64))
    {i j : ℕ} (hi : i < ms.length) (hj : j < ms.length) (heq : ms[i] = ms[j]) :
    (ms.map (desEncrypt k))[i]'(by simpa using hi) =
      (ms.map (desEncrypt k))[j]'(by simpa using hj) := by
  simp only [List.getElem_map, heq]

/-- **Two-block ECB distinguishing attack on DES** (§7 `main.tex:1024`, §8.1 `main.tex:1048`): for
any key distribution `sampleKey`, block bound `ℓ ≥ 2`, and distinct 64-bit blocks `x ≠ y`, the
standard two-block adversary achieves distinguishing advantage `1` against DES-ECB. -/
theorem desECB_twoBlockAdversary_advantage (sampleKey : ProbComp (BitString 64)) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {x y : BitString 64} (hxy : x ≠ y) :
    Cslib.Crypto.Experiment.advantage
      (desECB.oneTimeExperiment sampleKey (Cslib.Crypto.ECB.admissible ℓ)
        (Cslib.Crypto.ECB.twoBlockAdversary x y) false)
      (desECB.oneTimeExperiment sampleKey (Cslib.Crypto.ECB.admissible ℓ)
        (Cslib.Crypto.ECB.twoBlockAdversary x y) true) = 1 :=
  Cslib.Crypto.ECB.advantage_twoBlockAdversary desEncryptEquiv sampleKey hℓ hxy

/-- DES in Cipher Block Chaining (CBC) encryption mode (§8.1, `main.tex:1040, 1050`). -/
def desCBCEncrypt (k iv : BitString 64) (ms : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.cbcEncryptBlocks (desEncrypt k) iv ms

/-- DES in Cipher Block Chaining (CBC) decryption mode (§8.1, `main.tex:1040, 1050`). -/
def desCBCDecrypt (k iv : BitString 64) (cs : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.cbcDecryptBlocks (desDecrypt k) iv cs

/-- DES-CBC decryption inverts DES-CBC encryption for every key `k`, IV `iv`, and block list. -/
@[simp] theorem desCBCDecrypt_desCBCEncrypt (k iv : BitString 64) (ms : List (BitString 64)) :
    desCBCDecrypt k iv (desCBCEncrypt k iv ms) = ms :=
  Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks (desDecrypt_desEncrypt k) iv ms

/-- DES-CBC encryption inverts DES-CBC decryption for every key `k`, IV `iv`, and block list. -/
@[simp] theorem desCBCEncrypt_desCBCDecrypt (k iv : BitString 64) (cs : List (BitString 64)) :
    desCBCEncrypt k iv (desCBCDecrypt k iv cs) = cs :=
  Cslib.Crypto.cbcEncryptBlocks_cbcDecryptBlocks (desEncrypt_desDecrypt k) iv cs

/-- Single-bit ciphertext error propagation for DES-CBC (instantiating
`Cslib.Crypto.cbcBlockDecrypt_flipBit`): flipping bit `i` of block `b ≥ 1` affects blocks `b`
and `b + 1` (flipping only bit `i` in block `b + 1`) and leaves all other blocks unchanged. -/
theorem desCBC_flipBit (k : BitString 64) (c : ℕ → BitString 64) (b : ℕ) (hb : 1 ≤ b)
    (i : Fin 64) :
    Cslib.Crypto.cbcBlockDecrypt (desDecrypt k) (Cslib.Crypto.flipCipherBlockBit c b i) b =
        c (b - 1) + desDecrypt k (Cslib.Crypto.flipCipherBlockBit c b i b) ∧
      Cslib.Crypto.cbcBlockDecrypt (desDecrypt k)
        (Cslib.Crypto.flipCipherBlockBit c b i) (b + 1) i =
        !(Cslib.Crypto.cbcBlockDecrypt (desDecrypt k) c (b + 1) i) ∧
      (∀ t : Fin 64, t ≠ i →
        Cslib.Crypto.cbcBlockDecrypt (desDecrypt k)
          (Cslib.Crypto.flipCipherBlockBit c b i) (b + 1) t =
          Cslib.Crypto.cbcBlockDecrypt (desDecrypt k) c (b + 1) t) ∧
      (∀ j : ℕ, 1 ≤ j → j ≠ b → j ≠ b + 1 →
        Cslib.Crypto.cbcBlockDecrypt (desDecrypt k) (Cslib.Crypto.flipCipherBlockBit c b i) j =
          Cslib.Crypto.cbcBlockDecrypt (desDecrypt k) c j) :=
  Cslib.Crypto.cbcBlockDecrypt_flipBit (desDecrypt k) c b hb i

/-- DES in Cipher Feedback (CFB) encryption mode (§8.1, `main.tex:1041, 1051`). -/
def desCFBEncrypt (k iv : BitString 64) (ms : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.cfbEncryptBlocks (desEncrypt k) iv ms

/-- DES in Cipher Feedback (CFB) decryption mode (§8.1, `main.tex:1041, 1051`). -/
def desCFBDecrypt (k iv : BitString 64) (cs : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.cfbDecryptBlocks (desEncrypt k) iv cs

/-- DES-CFB decryption inverts DES-CFB encryption (using only forward DES evaluations). -/
@[simp] theorem desCFBDecrypt_desCFBEncrypt (k iv : BitString 64) (ms : List (BitString 64)) :
    desCFBDecrypt k iv (desCFBEncrypt k iv ms) = ms :=
  Cslib.Crypto.cfbDecryptBlocks_cfbEncryptBlocks (desEncrypt k) iv ms

/-- DES-CFB encryption inverts DES-CFB decryption. -/
@[simp] theorem desCFBEncrypt_desCFBDecrypt (k iv : BitString 64) (cs : List (BitString 64)) :
    desCFBEncrypt k iv (desCFBDecrypt k iv cs) = cs :=
  Cslib.Crypto.cfbEncryptBlocks_cfbDecryptBlocks (desEncrypt k) iv cs

/-- Single-bit ciphertext error propagation for DES-CFB (instantiating
`Cslib.Crypto.cfbBlockDecrypt_flipBit`). -/
theorem desCFB_flipBit (k : BitString 64) (c : ℕ → BitString 64) (b : ℕ) (hb : 1 ≤ b)
    (i : Fin 64) :
    Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) (Cslib.Crypto.flipCipherBlockBit c b i) b i =
        !(Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) c b i) ∧
      (∀ t : Fin 64, t ≠ i →
        Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) (Cslib.Crypto.flipCipherBlockBit c b i) b t =
          Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) c b t) ∧
      Cslib.Crypto.cfbBlockDecrypt (desEncrypt k)
        (Cslib.Crypto.flipCipherBlockBit c b i) (b + 1) =
        desEncrypt k (Cslib.Crypto.flipCipherBlockBit c b i b) + c (b + 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≠ b → j ≠ b + 1 →
        Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) (Cslib.Crypto.flipCipherBlockBit c b i) j =
          Cslib.Crypto.cfbBlockDecrypt (desEncrypt k) c j) :=
  Cslib.Crypto.cfbBlockDecrypt_flipBit (desEncrypt k) c b hb i

/-- DES in Output Feedback (OFB) encryption mode (§8.1, `main.tex:1042, 1053`). -/
def desOFBEncrypt (k iv : BitString 64) (ms : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.ofbEncryptBlocks (desEncrypt k) iv ms

/-- DES in Output Feedback (OFB) decryption mode (§8.1, `main.tex:1042, 1053`). -/
def desOFBDecrypt (k iv : BitString 64) (cs : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.ofbDecryptBlocks (desEncrypt k) iv cs

/-- DES-OFB decryption inverts DES-OFB encryption. -/
@[simp] theorem desOFBDecrypt_desOFBEncrypt (k iv : BitString 64) (ms : List (BitString 64)) :
    desOFBDecrypt k iv (desOFBEncrypt k iv ms) = ms :=
  Cslib.Crypto.ofbDecryptBlocks_ofbEncryptBlocks (desEncrypt k) iv ms

/-- Zero cross-bit error propagation for DES-OFB: flipping bit `i` of ciphertext block `b` flips
only bit `i` of plaintext block `b` and leaves every other bit and block untouched. -/
theorem desOFB_flipBit (k iv : BitString 64) (c : ℕ → BitString 64) (b : ℕ) (i : Fin 64) :
    Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv
        (Cslib.Crypto.flipCipherBlockBit c b i) b i =
        !(Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv c b i) ∧
      (∀ t : Fin 64, t ≠ i →
        Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv
          (Cslib.Crypto.flipCipherBlockBit c b i) b t =
          Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv c b t) ∧
      (∀ j : ℕ, j ≠ b →
        Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv
          (Cslib.Crypto.flipCipherBlockBit c b i) j =
          Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv c j) :=
  Cslib.Crypto.maskBlockDecrypt_flipBit (Cslib.Crypto.ofbBlockMask (desEncrypt k)) iv c b i

/-- DES in Counter (CTR) encryption mode (§8.1, `main.tex:1043, 1055`). -/
def desCTREncrypt (k : BitString 64) (counter : BitString 64 → ℕ → BitString 64)
    (iv : BitString 64) (ms : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.ctrEncryptBlocks (desEncrypt k) counter iv ms

/-- DES in Counter (CTR) decryption mode (§8.1, `main.tex:1043, 1055`). -/
def desCTRDecrypt (k : BitString 64) (counter : BitString 64 → ℕ → BitString 64)
    (iv : BitString 64) (cs : List (BitString 64)) : List (BitString 64) :=
  Cslib.Crypto.ctrDecryptBlocks (desEncrypt k) counter iv cs

/-- DES-CTR decryption inverts DES-CTR encryption for every counter schedule. -/
@[simp] theorem desCTRDecrypt_desCTREncrypt (k : BitString 64)
    (counter : BitString 64 → ℕ → BitString 64) (iv : BitString 64) (ms : List (BitString 64)) :
    desCTRDecrypt k counter iv (desCTREncrypt k counter iv ms) = ms :=
  Cslib.Crypto.ctrDecryptBlocks_ctrEncryptBlocks (desEncrypt k) counter iv ms

/-- Zero cross-bit error propagation for DES-CTR: flipping bit `i` of ciphertext block `b` flips
only bit `i` of plaintext block `b` and leaves every other bit and block untouched. -/
theorem desCTR_flipBit (k : BitString 64) (counter : BitString 64 → ℕ → BitString 64)
    (iv : BitString 64) (c : ℕ → BitString 64) (b : ℕ) (i : Fin 64) :
    Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter) iv
        (Cslib.Crypto.flipCipherBlockBit c b i) b i =
        !(Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter)
          iv c b i) ∧
      (∀ t : Fin 64, t ≠ i →
        Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter) iv
          (Cslib.Crypto.flipCipherBlockBit c b i) b t =
          Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter)
            iv c b t) ∧
      (∀ j : ℕ, j ≠ b →
        Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter) iv
          (Cslib.Crypto.flipCipherBlockBit c b i) j =
          Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter)
            iv c j) :=
  Cslib.Crypto.maskBlockDecrypt_flipBit (Cslib.Crypto.ctrBlockMask (desEncrypt k) counter) iv c b i

/-! ### Stream Cipher Zero-Error-Propagation (§7, `main.tex:1020`) -/

/-- Additive XOR stream-cipher encryption on `n`-bit messages (§7, `main.tex:1020`). -/
def streamEncrypt {n : ℕ} (keystream plaintext : BitString n) : BitString n :=
  keystream + plaintext

/-- Additive XOR stream-cipher decryption on `n`-bit ciphertexts (§7, `main.tex:1020`). -/
def streamDecrypt {n : ℕ} (keystream ciphertext : BitString n) : BitString n :=
  keystream + ciphertext

/-- Flip a single bit at coordinate `i` of an `n`-bit string. -/
def flipBit {n : ℕ} (x : BitString n) (i : Fin n) : BitString n :=
  fun k => if k = i then !x k else x k

/-- Stream decryption inverts stream encryption. -/
@[simp] theorem streamDecrypt_streamEncrypt {n : ℕ} (keystream plaintext : BitString n) :
    streamDecrypt keystream (streamEncrypt keystream plaintext) = plaintext :=
  BitString.add_cancel_left keystream plaintext

/-- **Stream-cipher zero error propagation** (§7, `main.tex:1020`): flipping bit `i` of a stream
ciphertext flips bit `i` of the decrypted plaintext and leaves every other bit `k ≠ i`
unchanged. -/
theorem streamDecrypt_flipBit {n : ℕ} (keystream ciphertext : BitString n) (i : Fin n) :
    streamDecrypt keystream (flipBit ciphertext i) i =
      !(streamDecrypt keystream ciphertext i) ∧
    ∀ k : Fin n, k ≠ i →
      streamDecrypt keystream (flipBit ciphertext i) k =
        streamDecrypt keystream ciphertext k := by
  refine ⟨?_, fun k hk => ?_⟩
  · change (keystream i ^^ flipBit ciphertext i i) = !(keystream i ^^ ciphertext i)
    simp only [flipBit, ↓reduceIte]
    cases keystream i <;> cases ciphertext i <;> rfl
  · change (keystream k ^^ flipBit ciphertext i k) = (keystream k ^^ ciphertext k)
    simp [flipBit, hk]

/-! ### Block-Cipher `10*` Padding (§7, `main.tex:1024`) -/

/-- Standard `10*` bit padding (`main.tex:1024`): appends a single `true` (`1`) bit followed by
the minimal number of `false` (`0`) bits needed to reach a multiple of `blockSize`. -/
def padOneZero (blockSize : ℕ) (msg : List Bool) : List Bool :=
  msg ++ true :: List.replicate ((blockSize - (msg.length + 1) % blockSize) % blockSize) false

/-- Inverse of `padOneZero`: strips trailing `false` (`0`) bits and the terminating `true` (`1`)
delimiter. -/
def unpadOneZero (padded : List Bool) : Option (List Bool) :=
  match padded.reverse.dropWhile (· == false) with
  | true :: rest => some rest.reverse
  | _ => none

/-- When `0 < blockSize`, `padOneZero blockSize msg` has length divisible by `blockSize`. -/
theorem padOneZero_length_dvd {blockSize : ℕ} (hb : 0 < blockSize) (msg : List Bool) :
    blockSize ∣ (padOneZero blockSize msg).length := by
  simp only [padOneZero, List.length_append, List.length_cons, List.length_replicate]
  have hmod : (msg.length + 1) % blockSize < blockSize := Nat.mod_lt _ hb
  have hlen :
      msg.length + ((blockSize - (msg.length + 1) % blockSize) % blockSize + 1) =
        (msg.length + 1) + (blockSize - (msg.length + 1) % blockSize) % blockSize := by
    omega
  rw [hlen, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases h0 : (msg.length + 1) % blockSize = 0
  · simp [h0]
  · have h1 : (blockSize - (msg.length + 1) % blockSize) % blockSize =
        blockSize - (msg.length + 1) % blockSize :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h1]
    have hsum : (msg.length + 1) % blockSize + (blockSize - (msg.length + 1) % blockSize) =
        blockSize := by
      omega
    rw [hsum, Nat.mod_self]

private theorem dropWhile_false_replicate_append (k : ℕ) (rest : List Bool) :
    (List.replicate k false ++ true :: rest).dropWhile (· == false) = true :: rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ]

/-- `unpadOneZero` recovers every message from its `10*`-padded bit list. -/
@[simp] theorem unpadOneZero_padOneZero (blockSize : ℕ) (msg : List Bool) :
    unpadOneZero (padOneZero blockSize msg) = some msg := by
  simp only [unpadOneZero, padOneZero, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.singleton_append,
    dropWhile_false_replicate_append, List.reverse_reverse]

/-- `padOneZero blockSize` is injective for every block size `blockSize`. -/
theorem padOneZero_injective (blockSize : ℕ) : Function.Injective (padOneZero blockSize) := by
  intro m₁ m₂ h
  have h' := congrArg unpadOneZero h
  simp only [unpadOneZero_padOneZero] at h'
  exact Option.some.inj h'

/-! ### Symmetric vs. Asymmetric Network Key Scaling (§8, `main.tex:1031`) -/

/-- Set of unordered pairwise symmetric keys needed for all pairs of distinct users in an
`n`-user network (§8, `main.tex:1031`). -/
def symmetricNetworkKeys (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard 2 (Finset.univ : Finset (Fin n))

/-- Set of pairwise symmetric keys held by a specific user `u : Fin n` (§8, `main.tex:1031`). -/
def userSymmetricKeys (n : ℕ) (u : Fin n) : Finset (Finset (Fin n)) :=
  (symmetricNetworkKeys n).filter (u ∈ ·)

/-- **Symmetric network key count** (§8, `main.tex:1031`): pairwise secret communication among
`n` users requires `n * (n - 1) / 2` symmetric keys. -/
theorem card_symmetricNetworkKeys (n : ℕ) :
    (symmetricNetworkKeys n).card = n * (n - 1) / 2 := by
  simp only [symmetricNetworkKeys, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_two_right]

/-- **Per-user symmetric key count** (§8, `main.tex:1031`): each user `u` in an `n`-user network
must store `n - 1` pairwise symmetric keys. -/
theorem card_userSymmetricKeys (n : ℕ) (u : Fin n) :
    (userSymmetricKeys n u).card = n - 1 := by
  have hbij : (Finset.univ.erase u).card = (userSymmetricKeys n u).card := by
    refine Finset.card_bij (fun v _ => ({u, v} : Finset (Fin n))) ?_ ?_ ?_
    · intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      simp only [userSymmetricKeys, symmetricNetworkKeys, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_insert, true_or,
        and_true]
      exact Finset.card_pair hvu.symm
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ≠ u := (Finset.mem_erase.mp hv₁).1
      have h2 : v₂ ≠ u := (Finset.mem_erase.mp hv₂).1
      have hmem : v₁ ∈ ({u, v₂} : Finset (Fin n)) := by
        rw [← heq]
        simp
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact absurd rfl h1
      · exact Finset.mem_singleton.mp hmem'
    · intro s hs
      simp only [userSymmetricKeys, symmetricNetworkKeys, Finset.mem_filter,
        Finset.mem_powersetCard] at hs
      obtain ⟨⟨_, hcard⟩, hus⟩ := hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases Finset.mem_insert.mp hus with rfl | hmem
      · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
      · have hbu : u = b := Finset.mem_singleton.mp hmem
        subst hbu
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, Finset.pair_comm u a⟩
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- **Asymmetric vs. symmetric key-count separation** (§8, `main.tex:1031`): for every network of
at least `4` users, the `n` asymmetric key pairs are strictly fewer than the `n * (n - 1) / 2`
pairwise symmetric keys (with equality at `n = 3`). -/
theorem asymmetric_fewer_keys_than_symmetric {n : ℕ} (hn : 4 ≤ n) :
    n < (symmetricNetworkKeys n).card := by
  rw [card_symmetricNetworkKeys]
  have h1 : 3 ≤ n - 1 := by omega
  have h2 : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
  have h3 : 2 * (n + 1) ≤ n * (n - 1) := by omega
  have h4 : n + 1 ≤ n * (n - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

end Papers.arxiv_2301_05530
