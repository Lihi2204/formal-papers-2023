module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubham Gandhi, Om Khare, Mihika Dravid,
   Mihika Sanghvi, Sunil Mane, Aadesh Gajaralwar, Saloni Gandhi, "Leveraging a Randomized Key
   Matrix to Enhance the Security of Symmetric Substitution Ciphers", arXiv:2311.18085,
   https://arxiv.org/abs/2311.18085. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import Papers.arxiv_2311_18085.Defs

import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Randomized Key Matrix Cipher — Correctness, `Cslib` Bridges, and Secrecy Dichotomy

This module proves encryption/decryption correctness (§3.2–§3.4, `main.tex:172-205`) for any
`KeyMatrix r c α`, bridges the scheme into `Cslib.Crypto.Cipher` and
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, and establishes an exact information-theoretic
perfect-secrecy dichotomy.

## Main results

- `Papers.arxiv_2311_18085.KeyMatrix.keyIdentifier_injective` and `recoverRowKey_keyIdentifier`:
  unique recovery of the selected row indices from the transmitted initial-character key (§3.4).
- `Papers.arxiv_2311_18085.KeyMatrix.substBlock_injective`, `decryptBlocksOption_encryptBlocks`,
  `decryptList_encryptList`, `decryptListFromKeyId_encryptList`, and
  `decryptAlphabet_encryptAlphabet`: exact invertibility of block, list, and alphabet encryption
  whenever the key length is positive (`0 < k`), together with sharpness at `k = 0`.
- `Papers.arxiv_2311_18085.KeyMatrix.toCslibCipher_correct`: correctness of the
  `Cslib.Crypto.Cipher` instantiation.
- `Papers.arxiv_2311_18085.KeyMatrix.not_perfectlySecret_toEncScheme` and
  `not_perfectlySecret_of_shannon_bound`: equality-pattern leakage precludes perfect secrecy for
  every message length `L ≥ 2`, and Shannon's keyspace lower bound (`Cslib`) independently rules
  out perfect secrecy at the paper's `95 × 94` parameters (`k ≤ 16`) for all `L ≥ 17`.
- `Papers.arxiv_2311_18085.cyclicKeyMatrix_perfectlySecret_iff`: exact characterization proving
  that for the cyclic key matrix (`2 ≤ c ≤ r`, `0 < k`), the scheme is perfectly secret if and
  only if `L ≤ 1` (with uniform ciphertext law for single-character messages `L = 1`).
- `Papers.arxiv_2311_18085.asciiKeyMatrix_nonvacuity_witness`: unconditional non-degenerate
  witness at the paper's `95 × 94` printable ASCII parameters.
-/

public section

namespace Papers.arxiv_2311_18085

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

namespace KeyMatrix

variable {r c k L : ℕ} {α : Type*}

/-- Because each row has a unique initial character (§3.1), distinct row keys induce distinct
transmitted key identifier strings (§3.3–§3.4). -/
theorem keyIdentifier_injective (M : KeyMatrix r c α) (hc : 0 < c) :
    Function.Injective (M.keyIdentifier hc (k := k)) := by
  intro key₁ key₂ h
  funext t
  have ht : M.entries (key₁ t) ⟨0, hc⟩ = M.entries (key₂ t) ⟨0, hc⟩ := by
    have h0 := congrFun h t
    simpa only [keyIdentifier_apply, rowId_eq] using h0
  exact M.rowId_injective hc ht

/-- Pigeonhole lower bound: an `r × c` key matrix (`0 < c`) with unique row identifiers requires
an alphabet of cardinality at least `r` (§3.1, `main.tex:169`). -/
theorem rows_le_card_alphabet [Fintype α] (M : KeyMatrix r c α) (hc : 0 < c) :
    r ≤ Fintype.card α := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (M.rowId_injective hc)

/-- For every positive key length `0 < k`, the single-character substitution block map
`j ↦ M.substBlock key j` is injective (§3.2–§3.4). -/
theorem substBlock_injective (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) :
    Function.Injective (M.substBlock key) := by
  intro j₁ j₂ h
  have h0 : M.entries (key ⟨0, hk⟩) j₁ = M.entries (key ⟨0, hk⟩) j₂ := by
    have := congrFun h ⟨0, hk⟩
    simpa [substBlock_apply] using this
  exact M.row_injective (key ⟨0, hk⟩) h0

/-- Sharpness at `k = 0`: when `2 ≤ c`, an empty key (`k = 0`) cannot distinguish distinct
plaintext symbols. -/
theorem substBlock_not_injective_of_zero (M : KeyMatrix r c α) (hc : 2 ≤ c) (key : RowKey r 0) :
    ¬ Function.Injective (M.substBlock key) := by
  intro hinj
  have h01 : M.substBlock key ⟨0, by omega⟩ = M.substBlock key ⟨1, by omega⟩ := by
    funext t
    exact Fin.elim0 t
  have hfin : (⟨0, by omega⟩ : Fin c) = ⟨1, by omega⟩ := hinj h01
  have hval : (0 : ℕ) = 1 := congrArg Fin.val hfin
  omega

/-- Equality of substitution blocks coincides with equality of plaintext column indices whenever
`0 < k`. -/
theorem substBlock_eq_iff (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) (j₁ j₂ : Fin c) :
    M.substBlock key j₁ = M.substBlock key j₂ ↔ j₁ = j₂ :=
  (M.substBlock_injective hk key).eq_iff

/-- Fixed-length block encryption is injective on messages whenever `0 < k`. -/
theorem encryptBlocks_injective (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) :
    Function.Injective (M.encryptBlocks key (L := L)) := by
  intro m₁ m₂ h
  funext p
  have hp : M.substBlock key (m₁ p) = M.substBlock key (m₂ p) := by
    have h0 := congrFun h p
    simpa only [encryptBlocks_apply] using h0
  exact M.substBlock_injective hk key hp

/-- Fixed-key block encryption preserves and reflects symbol equalities across message positions
(the deterministic monoalphabetic block property behind frequency analysis). -/
theorem encryptBlocks_eq_iff (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k)
    (m : Fin L → Fin c) (i j : Fin L) :
    M.encryptBlocks key m i = M.encryptBlocks key m j ↔ m i = m j := by
  rw [encryptBlocks_apply, encryptBlocks_apply]
  exact M.substBlock_eq_iff hk key (m i) (m j)

section Decidable

variable [DecidableEq α]

/-- Decryption key recovery (§3.4, `main.tex:197`): `recoverRowKey` exactly inverts
`keyIdentifier`. -/
@[simp]
theorem recoverRowKey_keyIdentifier (M : KeyMatrix r c α) (hc : 0 < c) (key : RowKey r k) :
    M.recoverRowKey hc (M.keyIdentifier hc key) = some key := by
  refine M.recoverRowKey_eq_some_of_forall hc _ key fun t ↦ ?_
  rw [keyIdentifier_apply, decodeRowId_rowId]

/-- Single-block decryption inverts `substBlock` whenever `0 < k` (§3.4, `main.tex:197`). -/
@[simp]
theorem decodeBlock_substBlock (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) (j : Fin c) :
    M.decodeBlock key (M.substBlock key j) = some j :=
  (M.decodeBlock_eq_some_iff_of_injective key (M.substBlock_injective hk key) _ j).mpr rfl

/-- Fallible fixed-length decryption inverts `encryptBlocks` whenever `0 < k`. -/
@[simp]
theorem decryptBlocksOption_encryptBlocks (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k)
    (m : Fin L → Fin c) :
    M.decryptBlocksOption key (M.encryptBlocks key m) = some m := by
  refine M.decryptBlocksOption_eq_some_of_forall key _ m fun p ↦ ?_
  rw [encryptBlocks_apply, decodeBlock_substBlock M hk]

/-- Total fixed-length decryption inverts `encryptBlocks` whenever `0 < c` and `0 < k`. -/
@[simp]
theorem decryptBlocksTotal_encryptBlocks (M : KeyMatrix r c α) (hc : 0 < c) (hk : 0 < k)
    (key : RowKey r k) (m : Fin L → Fin c) :
    M.decryptBlocksTotal hc key (M.encryptBlocks key m) = m := by
  funext p
  rw [decryptBlocksTotal_apply, encryptBlocks_apply, decodeBlock_substBlock M hk]
  rfl

/-- List-level decryption inverts flattened list encryption whenever `0 < k` (§3.3–§3.4). -/
@[simp]
theorem decryptList_encryptList (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k)
    (m : List (Fin c)) :
    M.decryptList hk key (M.encryptList key m) = some m := by
  rw [decryptList_eq, chunksOf_encryptList]
  change (m.map (M.substBlock key)).mapM (M.decodeBlock key) = some m
  induction m with
  | nil => rfl
  | cons j m ih =>
    simp only [List.map_cons, List.mapM_cons, decodeBlock_substBlock M hk, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    rw [ih]
    rfl

/-- End-to-end list decryption from the transmitted key identifier string and flattened ciphertext
recovers the plaintext index list (§3.4, `main.tex:197-199`). -/
@[simp]
theorem decryptListFromKeyId_encryptList (M : KeyMatrix r c α) (hc : 0 < c) (hk : 0 < k)
    (key : RowKey r k) (m : List (Fin c)) :
    M.decryptListFromKeyId hc hk (M.keyIdentifier hc key) (M.encryptList key m) = some m := by
  rw [decryptListFromKeyId_eq, recoverRowKey_keyIdentifier]
  exact M.decryptList_encryptList hk key m

private theorem mapM_lookupRefRow_of_mem_range (M : KeyMatrix r c α) (hr : 0 < r)
    (msg : List α) (hmsg : ∀ a ∈ msg, ∃ j : Fin c, M.refRow hr j = a) :
    ∃ idxs : List (Fin c), msg.mapM (M.lookupRefRow hr) = some idxs ∧
      idxs.map (M.refRow hr) = msg := by
  induction msg with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a rest ih =>
    obtain ⟨j, hj⟩ := hmsg a (List.mem_cons_self ..)
    obtain ⟨idxs, hidxs, hmap⟩ := ih fun b hb ↦ hmsg b (List.mem_cons_of_mem a hb)
    refine ⟨j :: idxs, ?_, ?_⟩
    · simp only [List.mapM_cons, (M.lookupRefRow_eq_some_iff hr a j).mpr hj, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, hidxs]
    · simp [hj, hmap]

/-- Full alphabet-level round-trip theorem (§3.3–§3.4, `main.tex:184-205`): every message whose
characters belong to the constant reference first row encrypts to a ciphertext of length
`k * msg.length` and decrypts back to `msg` using only the transmitted key identifier string. -/
theorem decryptAlphabet_encryptAlphabet (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c)
    (hk : 0 < k) (key : RowKey r k) (msg : List α)
    (hmsg : ∀ a ∈ msg, ∃ j : Fin c, M.refRow hr j = a) :
    ∃ ct : List α,
      M.encryptAlphabet hr key msg = some ct ∧
      M.decryptAlphabet hr hc hk (M.keyIdentifier hc key) ct = some msg ∧
      ct.length = k * msg.length := by
  obtain ⟨idxs, hidxs, hmap⟩ := M.mapM_lookupRefRow_of_mem_range hr msg hmsg
  refine ⟨M.encryptList key idxs, ?_, ?_, ?_⟩
  · rw [encryptAlphabet_eq, hidxs]
    rfl
  · rw [decryptAlphabet_eq, decryptListFromKeyId_encryptList, Option.map_some, hmap]
  · rw [encryptList_length, ← hmap, List.length_map]

end Decidable

section CslibBridges

variable {α : Type} [DecidableEq α]

/-- Canonical `Cslib.Crypto.Cipher` instantiation for fixed-length messages `Fin L → Fin c` and
key length `k`. -/
def toCslibCipher (M : KeyMatrix r c α) (k L : ℕ) :
    Cipher (RowKey r k) (Fin L → Fin c) (Fin L → Fin k → α) where
  encrypt key m := pure (M.encryptBlocks key m)
  decrypt key ct := M.decryptBlocksOption key ct

/-- The `Cslib.Crypto.Cipher` instantiation of the Randomized Key Matrix cipher is correct
whenever `0 < k`. -/
theorem toCslibCipher_correct (M : KeyMatrix r c α) (hk : 0 < k) (L : ℕ) :
    (M.toCslibCipher k L).Correct := by
  intro key m ct hct
  change ct ∈ (Cslib.ProbComp.eval (pure (M.encryptBlocks key m))).support at hct
  rw [Cslib.ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact M.decryptBlocksOption_encryptBlocks hk key m

/-- Canonical `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiation drawing the row key
uniformly at random from `RowKey r k = Fin k → Fin r` (§3.2, `main.tex:177`). -/
noncomputable def toEncScheme (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c) (hk : 0 < k)
    (L : ℕ) : EncScheme (Fin L → Fin c) (RowKey r k) (Fin L → Fin k → α) :=
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  EncScheme.ofPure (uniformOfFintype (RowKey r k))
    (M.encryptBlocks (k := k) (L := L))
    (M.decryptBlocksTotal hc (k := k) (L := L))
    fun key m ↦ M.decryptBlocksTotal_encryptBlocks hc hk key m

/-- Ciphertext distribution of `toEncScheme` pushes the uniform key distribution forward through
`encryptBlocks`. -/
theorem toEncScheme_ciphertextDist (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c) (hk : 0 < k)
    (L : ℕ) (m : Fin L → Fin c) :
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    (M.toEncScheme hr hc hk L).ciphertextDist m =
      (uniformOfFintype (RowKey r k)).map fun key ↦ M.encryptBlocks key m := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  unfold toEncScheme
  exact EncScheme.ciphertextDist_ofPure _ _ _ _ m

/-- Every supported ciphertext block vector of `toEncScheme` repeats a `k`-character block at
positions `i, j` if and only if the plaintext repeats a character at `i, j`. -/
theorem toEncScheme_block_eq_iff (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c) (hk : 0 < k)
    (L : ℕ) {m : Fin L → Fin c} {ct : Fin L → Fin k → α}
    (hct : ct ∈ ((M.toEncScheme hr hc hk L).ciphertextDist m).support) (i j : Fin L) :
    ct i = ct j ↔ m i = m j := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [M.toEncScheme_ciphertextDist hr hc hk L m, PMF.mem_support_map_iff] at hct
  obtain ⟨key, -, rfl⟩ := hct
  exact M.encryptBlocks_eq_iff hk key m i j

/-- For every key matrix with `0 < r`, `2 ≤ c`, `0 < k`, and message length `2 ≤ L`, the RKM
scheme is not ciphertext-indistinguishable: a message with equal first two symbols and one with
distinct first two symbols have disjoint block-equality patterns. -/
theorem not_ciphertextIndist_toEncScheme (M : KeyMatrix r c α) (hr : 0 < r) (hc : 2 ≤ c)
    (hk : 0 < k) (hL : 2 ≤ L) :
    ¬ (M.toEncScheme hr (by omega) hk L).CiphertextIndist := by
  intro hind
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let a : Fin c := ⟨0, by omega⟩
  let b : Fin c := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let p₀ : Fin L := ⟨0, by omega⟩
  let p₁ : Fin L := ⟨1, by omega⟩
  have hp : p₁ ≠ p₀ := by
    intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let m₀ : Fin L → Fin c := fun _ ↦ a
  let m₁ : Fin L → Fin c := fun p ↦ if p = p₀ then a else b
  let key₀ : RowKey r k := fun _ ↦ ⟨0, hr⟩
  let ct₀ : Fin L → Fin k → α := M.encryptBlocks key₀ m₀
  have hct₀ : ct₀ ∈ ((M.toEncScheme hr (by omega) hk L).ciphertextDist m₀).support := by
    rw [M.toEncScheme_ciphertextDist hr (by omega) hk L m₀, PMF.mem_support_map_iff]
    exact ⟨key₀, by simp [uniformOfFintype_apply], rfl⟩
  rw [hind m₀ m₁] at hct₀
  have hblk : ct₀ p₀ = ct₀ p₁ := by
    simp only [ct₀, m₀, encryptBlocks_apply]
  have hm₁ : m₁ p₀ = m₁ p₁ :=
    (M.toEncScheme_block_eq_iff hr (by omega) hk L hct₀ p₀ p₁).mp hblk
  simp only [m₁, ↓reduceIte, hp] at hm₁
  exact hab hm₁

/-- Consequently, for every message length `L ≥ 2` and alphabet of size `c ≥ 2`, the RKM scheme
does not satisfy Shannon perfect secrecy. -/
theorem not_perfectlySecret_toEncScheme (M : KeyMatrix r c α) (hr : 0 < r) (hc : 2 ≤ c)
    (hk : 0 < k) (hL : 2 ≤ L) :
    ¬ (M.toEncScheme hr (by omega) hk L).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact M.not_ciphertextIndist_toEncScheme hr hc hk hL

/-- Direct application of Shannon's keyspace lower bound (`Cslib`): whenever the message space
cardinality `c ^ L` strictly exceeds the keyspace cardinality `r ^ k`, perfect secrecy is
impossible regardless of the matrix entries. -/
theorem not_perfectlySecret_of_shannon_bound (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c)
    (hk : 0 < k) (hcard : r ^ k < c ^ L) :
    ¬ (M.toEncScheme hr hc hk L).PerfectlySecret := by
  intro hps
  have hle := EncScheme.perfectlySecret_keySpace_ge (M.toEncScheme hr hc hk L) hps
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ] at hle
  omega

end CslibBridges

end KeyMatrix

/-- At the paper's `95 × 94` ASCII parameters and any permitted key length `1 ≤ k ≤ 16`, Shannon's
keyspace bound alone rules out perfect secrecy for every plaintext of length `L ≥ 17`, since
`95 ^ 16 < 94 ^ 17`. -/
theorem asciiKeyMatrix_not_perfectlySecret_of_length_ge_17 (k L : ℕ) (hk0 : 0 < k)
    (hk16 : k ≤ maxKeyLength) (hL : 17 ≤ L) :
    ¬ (asciiKeyMatrix.toEncScheme (by decide) (by decide) hk0 L).PerfectlySecret := by
  apply asciiKeyMatrix.not_perfectlySecret_of_shannon_bound (by decide) (by decide) hk0
  change 95 ^ k < 94 ^ L
  have h1 : 95 ^ k ≤ 95 ^ 16 := Nat.pow_le_pow_right (by omega) hk16
  have h2 : 95 ^ 16 < 94 ^ 17 := by decide
  have h3 : 94 ^ 17 ≤ 94 ^ L := Nat.pow_le_pow_right (by omega) hL
  omega

/-- For `cyclicKeyMatrix r c hcr` (`c ≤ r`), every single-character plaintext column `j` and every
`k`-character ciphertext block `blk` determine a unique `RowKey r k` mapping `j` to `blk`. -/
theorem cyclicKeyMatrix_existsUnique_key (r c k : ℕ) (hcr : c ≤ r) (j : Fin c)
    (blk : Fin k → Fin r) :
    ∃! key : RowKey r k, (cyclicKeyMatrix r c hcr).substBlock key j = blk := by
  have hbij := cyclicKeyMatrix_col_bijective r c hcr j
  choose inv hinv_eq hinv_uniq using fun y : Fin r ↦ hbij.existsUnique y
  refine ⟨fun t ↦ inv (blk t), ?_, ?_⟩
  · funext t
    rw [KeyMatrix.substBlock_apply]
    exact hinv_eq (blk t)
  · intro key hkey
    funext t
    apply hinv_uniq (blk t) (key t)
    have ht := congrFun hkey t
    simpa [KeyMatrix.substBlock_apply] using ht

/-- For single-character messages (`L = 1`), the cyclic key matrix scheme with uniform random keys
is perfectly secret, and for `L = 0` the message space is a subsingleton. -/
theorem cyclicKeyMatrix_perfectlySecret_of_length_le_one (r c k L : ℕ) (hcr : c ≤ r)
    (hr : 0 < r) (hc : 0 < c) (hk : 0 < k) (hL : L ≤ 1) :
    ((cyclicKeyMatrix r c hcr).toEncScheme hr hc hk L).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL with rfl | rfl
  · intro m₀ m₁
    have hm : m₀ = m₁ := by funext p; exact Fin.elim0 p
    rw [hm]
  · unfold KeyMatrix.toEncScheme
    refine EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique
      (K := RowKey r k) (M := Fin 1 → Fin c) (C := Fin 1 → Fin k → Fin r) _ _ _ ?_
    intro m ct
    obtain ⟨key, hkey, huniq⟩ := cyclicKeyMatrix_existsUnique_key r c k hcr (m 0) (ct 0)
    refine ⟨key, ?_, ?_⟩
    · funext p
      have hp : p = 0 := Subsingleton.elim p 0
      subst hp
      simpa only [KeyMatrix.encryptBlocks_apply] using hkey
    · intro key' hkey'
      apply huniq key'
      have h0 := congrFun hkey' 0
      simpa only [KeyMatrix.encryptBlocks_apply] using h0

/-- Exact perfect-secrecy dichotomy for the cyclic key matrix scheme (`2 ≤ c ≤ r`, `0 < k`):
the scheme achieves Shannon perfect secrecy if and only if the message has length `L ≤ 1`. -/
theorem cyclicKeyMatrix_perfectlySecret_iff (r c k L : ℕ) (hcr : c ≤ r) (hc : 2 ≤ c)
    (hk : 0 < k) :
    ((cyclicKeyMatrix r c hcr).toEncScheme (by omega) (by omega) hk L).PerfectlySecret ↔
      L ≤ 1 := by
  constructor
  · intro hps
    by_contra hgt
    exact (cyclicKeyMatrix r c hcr).not_perfectlySecret_toEncScheme (by omega) hc hk
      (by omega) hps
  · exact cyclicKeyMatrix_perfectlySecret_of_length_le_one r c k L hcr (by omega) (by omega) hk

/-- For single-character messages (`L = 1`), the ciphertext distribution of `cyclicKeyMatrix` under
a uniform random key is exactly uniform over `Fin k → Fin r` (each coordinate takes all `r`
alphabet symbols with equal probability `1 / r`). -/
theorem cyclicKeyMatrix_substBlock_uniform (r c k : ℕ) (hcr : c ≤ r) (hr : 0 < r) (j : Fin c) :
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    (uniformOfFintype (RowKey r k)).map (fun key ↦ (cyclicKeyMatrix r c hcr).substBlock key j) =
      uniformOfFintype (Fin k → Fin r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hbij : Function.Bijective fun key : RowKey r k ↦
      (cyclicKeyMatrix r c hcr).substBlock key j := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      obtain ⟨_, _, huniq⟩ := cyclicKeyMatrix_existsUnique_key r c k hcr j
        ((cyclicKeyMatrix r c hcr).substBlock k₁ j)
      have h1 := huniq k₁ rfl
      have h2 := huniq k₂ h.symm
      exact h1.trans h2.symm
    · intro blk
      obtain ⟨key, hkey, _⟩ := cyclicKeyMatrix_existsUnique_key r c k hcr j blk
      exact ⟨key, hkey⟩
  ext blk
  rw [PMF.map_apply, uniformOfFintype_apply]
  obtain ⟨key, hkey⟩ := hbij.2 blk
  rw [tsum_eq_single key]
  · simp [hkey, uniformOfFintype_apply]
  · intro key' hne
    have : blk ≠ (cyclicKeyMatrix r c hcr).substBlock key' j := by
      intro heq
      exact hne (hbij.1 (heq.symm.trans hkey.symm))
    simp [this]

/-- Unconditional non-degenerate intended-domain witness at the paper's `95 × 94` ASCII parameters
with key length `8` (§4.2) and a 4-character non-constant plaintext: simultaneously establishes
`Cslib.Crypto.Cipher.Correct`, end-to-end key-ID decryption round-trip, ciphertext length `32`,
single-symbol perfect secrecy (`L = 1`), and multi-symbol non-perfect-secrecy (`L = 2`). -/
theorem asciiKeyMatrix_nonvacuity_witness :
    let key : RowKey asciiRows implKeyLength :=
      fun t ↦ ⟨(7 * t.val + 3) % 95, Nat.mod_lt _ (by decide)⟩
    let msg : List (Fin asciiCols) := [⟨0, by decide⟩, ⟨15, by decide⟩, ⟨42, by decide⟩,
      ⟨93, by decide⟩]
    (asciiKeyMatrix.toCslibCipher implKeyLength 4).Correct ∧
    asciiKeyMatrix.decryptListFromKeyId (k := implKeyLength) (hc := by decide) (hk := by decide)
      (asciiKeyMatrix.keyIdentifier (by decide) key)
      (asciiKeyMatrix.encryptList key msg) = some msg ∧
    (asciiKeyMatrix.encryptList key msg).length = 32 ∧
    (asciiKeyMatrix.toEncScheme (k := implKeyLength) (by decide) (by decide) (by decide)
      1).PerfectlySecret ∧
    ¬ (asciiKeyMatrix.toEncScheme (k := implKeyLength) (by decide) (by decide) (by decide)
      2).PerfectlySecret := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact asciiKeyMatrix.toCslibCipher_correct (by decide) 4
  · exact asciiKeyMatrix.decryptListFromKeyId_encryptList (k := implKeyLength)
      (hc := by decide) (hk := by decide) _ _
  · simp
  · rw [asciiKeyMatrix_eq_cyclic]
    exact cyclicKeyMatrix_perfectlySecret_of_length_le_one 95 94 8 1 (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact asciiKeyMatrix.not_perfectlySecret_toEncScheme (by decide) (by decide) (by decide)
      (by decide)

end Papers.arxiv_2311_18085
