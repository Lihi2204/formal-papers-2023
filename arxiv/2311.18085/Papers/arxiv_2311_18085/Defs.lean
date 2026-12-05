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

public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Randomized Key Matrix Symmetric Substitution Cipher — Core Definitions

This module formalizes the core mathematical structures of the Randomized Key Matrix (RKM)
symmetric substitution cipher described in Section III (`main.tex:166-205`) of Gandhi et al.,
*Leveraging a Randomized Key Matrix to Enhance the Security of Symmetric Substitution Ciphers*
(`arXiv:2311.18085`).

Because the staged TeX source omits the illustration figures (`Images/table.png`, `Images/key.png`,
`Images/finalenc2.png`, `Images/decrypt.png`), we formalize the key matrix abstractly over any
dimensions `r × c` and alphabet `α` satisfying the exact structural invariants stated in §3.1:
each row's initial character uniquely identifies that row, and each row has pairwise distinct
entries (in particular the constant reference first row and every chosen encryption row). We also
construct the canonical `95 × 94` cyclic ASCII key matrix (`asciiKeyMatrix`) as an explicit
non-degenerate intended-domain witness.

## Main definitions

- `Papers.arxiv_2311_18085.KeyMatrix`: an `r × c` key matrix with unique row identifiers and
  injective rows.
- `Papers.arxiv_2311_18085.RowKey`: a key of length `k` selecting `k` rows from `Fin r`.
- `Papers.arxiv_2311_18085.KeyMatrix.keyIdentifier`: the transmitted key string consisting of
  the initial characters of the selected rows (§3.3).
- `Papers.arxiv_2311_18085.KeyMatrix.substBlock`, `encryptBlocks`, `encryptList`,
  `encryptAlphabet`: single-character block substitution, fixed-length block encryption, flattened
  list encryption, and alphabet-level encryption (§3.2–§3.3).
- `Papers.arxiv_2311_18085.KeyMatrix.recoverRowKey`, `decodeBlock`, `decryptBlocksOption`,
  `decryptBlocksTotal`, `decryptList`, `decryptListFromKeyId`, `decryptAlphabet`: key recovery and
  decryption operations (§3.4).
- `Papers.arxiv_2311_18085.cyclicKeyMatrix`, `asciiKeyMatrix`: explicit cyclic key matrices for
  all `c ≤ r`, instantiated at the paper's `95 × 94` printable ASCII parameters.
-/

public section

namespace Papers.arxiv_2311_18085

/-- Number of rows in the paper's ASCII key matrix (§3.1, `main.tex:169`). -/
abbrev asciiRows : ℕ := 95

/-- Number of columns in the paper's ASCII key matrix (§3.1, `main.tex:169`). -/
abbrev asciiCols : ℕ := 94

/-- Maximum key length permitted by the paper's algorithm (§3, `main.tex:167,173`). -/
abbrev maxKeyLength : ℕ := 16

/-- Key length selected in the paper's implementation evaluation (§4.2, `main.tex:213`). -/
abbrev implKeyLength : ℕ := 8

/-- Key length used in the paper's Kasiski and entropy examples (§4.6–§4.7, `main.tex:271,301`). -/
abbrev kasiskiKeyLength : ℕ := 6

/-- A key of length `k` selects an ordered `k`-tuple of row indices from an `r`-row key matrix
(§3.2 Step 1, `main.tex:177`). -/
abbrev RowKey (r k : ℕ) : Type := Fin k → Fin r

/-- An `r × c` key matrix over an alphabet `α` satisfying the structural invariants of §3.1
(`main.tex:169`):
1. The initial character of each row uniquely identifies that row (`rowId_injective`).
2. Each row contains pairwise distinct characters (`row_injective`), ensuring that the constant
   first row uniquely indexes plaintext characters and that every selected row induces an injective
   substitution. -/
@[ext]
structure KeyMatrix (r c : ℕ) (α : Type*) where
  /-- The underlying `r × c` matrix of alphabet symbols. -/
  entries : Matrix (Fin r) (Fin c) α
  /-- When `0 < c`, the initial character `entries i 0` uniquely identifies row `i`. -/
  rowId_injective : ∀ hc : 0 < c, Function.Injective fun i : Fin r ↦ entries i ⟨0, hc⟩
  /-- Every row of the key matrix has pairwise distinct entries. -/
  row_injective : ∀ i : Fin r, Function.Injective fun j : Fin c ↦ entries i j

namespace KeyMatrix

variable {r c k L : ℕ} {α : Type*}

/-- The unique identifying initial character of row `i` (§3.1, `main.tex:169`). -/
def rowId (M : KeyMatrix r c α) (hc : 0 < c) (i : Fin r) : α :=
  M.entries i ⟨0, hc⟩

/-- Characterization of `rowId` in terms of `entries`. -/
theorem rowId_eq (M : KeyMatrix r c α) (hc : 0 < c) (i : Fin r) :
    M.rowId hc i = M.entries i ⟨0, hc⟩ := by
  rfl

/-- The constant first (reference) row indexing plaintext symbols (§3.1, `main.tex:169`). -/
def refRow (M : KeyMatrix r c α) (hr : 0 < r) (j : Fin c) : α :=
  M.entries ⟨0, hr⟩ j

/-- Characterization of `refRow` in terms of `entries`. -/
theorem refRow_eq (M : KeyMatrix r c α) (hr : 0 < r) (j : Fin c) :
    M.refRow hr j = M.entries ⟨0, hr⟩ j := by
  rfl

/-- The transmitted encryption key: the initial characters of the `k` selected rows
(§3.3, `main.tex:186`). -/
def keyIdentifier (M : KeyMatrix r c α) (hc : 0 < c) (key : RowKey r k) : Fin k → α :=
  fun t ↦ M.rowId hc (key t)

/-- Coordinate evaluation of `keyIdentifier`. -/
theorem keyIdentifier_apply (M : KeyMatrix r c α) (hc : 0 < c) (key : RowKey r k) (t : Fin k) :
    M.keyIdentifier hc key t = M.rowId hc (key t) := by
  rfl

/-- The `k`-character substitution block assigned to column index `j` under `key`
(§3.2 Step 2 & §3.3, `main.tex:179,186`). -/
def substBlock (M : KeyMatrix r c α) (key : RowKey r k) (j : Fin c) : Fin k → α :=
  fun t ↦ M.entries (key t) j

/-- Coordinate evaluation of `substBlock`. -/
theorem substBlock_apply (M : KeyMatrix r c α) (key : RowKey r k) (j : Fin c) (t : Fin k) :
    M.substBlock key j t = M.entries (key t) j := by
  rfl

/-- Fixed-length block-structured encryption of a length-`L` plaintext index vector
(§3.3, `main.tex:186-188`). -/
def encryptBlocks (M : KeyMatrix r c α) (key : RowKey r k) (m : Fin L → Fin c) :
    Fin L → Fin k → α :=
  fun p ↦ M.substBlock key (m p)

/-- Block-level evaluation of `encryptBlocks`. -/
theorem encryptBlocks_apply (M : KeyMatrix r c α) (key : RowKey r k) (m : Fin L → Fin c)
    (p : Fin L) :
    M.encryptBlocks key m p = M.substBlock key (m p) := by
  rfl

/-- Flattened list encryption concatenating the `k`-character substitution blocks of each plaintext
index (§3.3, `main.tex:186-188`). -/
def encryptList (M : KeyMatrix r c α) (key : RowKey r k) (m : List (Fin c)) : List α :=
  m.flatMap fun j ↦ List.ofFn (M.substBlock key j)

/-- Empty plaintext encrypts to empty ciphertext. -/
@[simp]
theorem encryptList_nil (M : KeyMatrix r c α) (key : RowKey r k) :
    M.encryptList key [] = [] := by
  rfl

/-- Cons decomposition of flattened list encryption. -/
@[simp]
theorem encryptList_cons (M : KeyMatrix r c α) (key : RowKey r k) (j : Fin c) (m : List (Fin c)) :
    M.encryptList key (j :: m) = List.ofFn (M.substBlock key j) ++ M.encryptList key m := by
  rfl

/-- Append homomorphism of flattened list encryption. -/
@[simp]
theorem encryptList_append (M : KeyMatrix r c α) (key : RowKey r k) (m₁ m₂ : List (Fin c)) :
    M.encryptList key (m₁ ++ m₂) = M.encryptList key m₁ ++ M.encryptList key m₂ := by
  induction m₁ with
  | nil => simp
  | cons j m₁ ih => simp [ih, List.append_assoc]

/-- Ciphertext length is exactly `k * m.length` (§3.3, `main.tex:186`; §6, `main.tex:326`). -/
@[simp]
theorem encryptList_length (M : KeyMatrix r c α) (key : RowKey r k) (m : List (Fin c)) :
    (M.encryptList key m).length = k * m.length := by
  induction m with
  | nil => simp
  | cons j m ih =>
    simp [ih, List.length_ofFn, Nat.mul_succ, Nat.add_comm]

/-- Split a flattened list of characters into consecutive length-`k` blocks; returns `none` if the
list length is not a multiple of `k`. -/
def chunksOf (k : ℕ) (hk : 0 < k) : List α → Option (List (Fin k → α))
  | [] => some []
  | a :: as =>
    if hlen : k ≤ (a :: as).length then
      let blk : Fin k → α := fun t ↦ (a :: as)[t.val]'(Nat.lt_of_lt_of_le t.isLt hlen)
      (chunksOf k hk ((a :: as).drop k)).map (blk :: ·)
    else
      none
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Chunking the empty list yields `some []`. -/
@[simp]
theorem chunksOf_nil (k : ℕ) (hk : 0 < k) :
    chunksOf (α := α) k hk [] = some [] := by
  rw [chunksOf]

/-- Chunking `List.ofFn blk ++ rest` strips off `blk` and recurses on `rest`. -/
theorem chunksOf_ofFn_append (k : ℕ) (hk : 0 < k) (blk : Fin k → α) (rest : List α) :
    chunksOf k hk (List.ofFn blk ++ rest) = (chunksOf k hk rest).map (blk :: ·) := by
  have hne : List.ofFn blk ++ rest ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_ofFn, List.length_nil] at hlen
    omega
  cases hxs : List.ofFn blk ++ rest with
  | nil => exact absurd hxs hne
  | cons a as =>
    rw [chunksOf]
    have hlen : k ≤ (a :: as).length := by
      rw [← hxs, List.length_append, List.length_ofFn]
      exact Nat.le_add_right k rest.length
    rw [dite_eq_left hlen]
    have hdrop : (a :: as).drop k = rest := by
      rw [← hxs, List.drop_append_of_le_length (by simp [List.length_ofFn])]
      simp [List.length_ofFn]
    have hblk : (fun t : Fin k ↦ (a :: as)[t.val]'(Nat.lt_of_lt_of_le t.isLt hlen)) = blk := by
      funext t
      have hidx : (a :: as)[t.val]'(Nat.lt_of_lt_of_le t.isLt hlen) =
          (List.ofFn blk ++ rest)[t.val]'(by
            rw [List.length_append, List.length_ofFn]; omega) := by
        simp [hxs]
      rw [hidx, List.getElem_append_left (by simp [List.length_ofFn])]
      simp
    rw [hdrop, hblk]

/-- Chunking `M.encryptList key m` recovers the exact list of substitution blocks. -/
theorem chunksOf_encryptList (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k)
    (m : List (Fin c)) :
    chunksOf k hk (M.encryptList key m) = some (m.map (M.substBlock key)) := by
  induction m with
  | nil => simp
  | cons j m ih =>
    rw [encryptList_cons, chunksOf_ofFn_append, ih]
    rfl

section Decidable

variable [DecidableEq α]

/-- Look up the column index of a plaintext character `a` in the constant first row
(§3.3, `main.tex:186`). -/
def lookupRefRow (M : KeyMatrix r c α) (hr : 0 < r) (a : α) : Option (Fin c) :=
  (List.finRange c).find? fun j ↦ decide (M.refRow hr j = a)

/-- Recover the unique row index whose initial character equals `a` (§3.4, `main.tex:197`). -/
def decodeRowId (M : KeyMatrix r c α) (hc : 0 < c) (a : α) : Option (Fin r) :=
  (List.finRange r).find? fun i ↦ decide (M.rowId hc i = a)

/-- Recover the selected row tuple `RowKey r k` from the transmitted `k`-character key identifier
string (§3.4, `main.tex:197`). -/
def recoverRowKey (M : KeyMatrix r c α) (hc : 0 < c) (keyId : Fin k → α) : Option (RowKey r k) :=
  if h : ∀ t : Fin k, (M.decodeRowId hc (keyId t)).isSome then
    some fun t ↦ (M.decodeRowId hc (keyId t)).get (h t)
  else
    none

/-- Recover the unique plaintext column index whose substitution block equals `blk`
(§3.4, `main.tex:197`). -/
def decodeBlock (M : KeyMatrix r c α) (key : RowKey r k) (blk : Fin k → α) : Option (Fin c) :=
  (List.finRange c).find? fun j ↦ decide (M.substBlock key j = blk)

/-- Fallible decryption of a fixed-length block ciphertext (`Option` codomain for
`Cslib.Crypto.Cipher`). -/
def decryptBlocksOption (M : KeyMatrix r c α) (key : RowKey r k) (ct : Fin L → Fin k → α) :
    Option (Fin L → Fin c) :=
  if h : ∀ p : Fin L, (M.decodeBlock key (ct p)).isSome then
    some fun p ↦ (M.decodeBlock key (ct p)).get (h p)
  else
    none

/-- Total decryption of a fixed-length block ciphertext (defaulting to column `0` on invalid
ciphertexts, for `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`). -/
def decryptBlocksTotal (M : KeyMatrix r c α) (hc : 0 < c) (key : RowKey r k)
    (ct : Fin L → Fin k → α) : Fin L → Fin c :=
  fun p ↦ (M.decodeBlock key (ct p)).getD ⟨0, hc⟩

/-- Decrypt a flattened ciphertext list using a known `RowKey`. -/
def decryptList (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) (ct : List α) :
    Option (List (Fin c)) :=
  (chunksOf k hk ct).bind fun blocks ↦ blocks.mapM (M.decodeBlock key)

/-- End-to-end decryption of a flattened ciphertext list directly from the transmitted key
identifier string (§3.4, `main.tex:197-199`). -/
def decryptListFromKeyId (M : KeyMatrix r c α) (hc : 0 < c) (hk : 0 < k)
    (keyId : Fin k → α) (ct : List α) : Option (List (Fin c)) :=
  (M.recoverRowKey hc keyId).bind fun key ↦ M.decryptList hk key ct

/-- Alphabet-level encryption of a plaintext list over `α`: maps each character through the
constant reference row `refRow` and returns `none` if any character lies outside the reference
row (§3.3, `main.tex:186`). -/
def encryptAlphabet (M : KeyMatrix r c α) (hr : 0 < r) (key : RowKey r k) (msg : List α) :
    Option (List α) :=
  (msg.mapM (M.lookupRefRow hr)).map (M.encryptList key)

/-- Alphabet-level decryption from the transmitted key identifier string and flattened ciphertext,
recovering symbols in the reference row `refRow` (§3.4, `main.tex:197-199`). -/
def decryptAlphabet (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c) (hk : 0 < k)
    (keyId : Fin k → α) (ct : List α) : Option (List α) :=
  (M.decryptListFromKeyId hc hk keyId ct).map (List.map (M.refRow hr))

/-- Characterization of `lookupRefRow`: succeeds with `j` iff `M.refRow hr j = a`. -/
theorem lookupRefRow_eq_some_iff (M : KeyMatrix r c α) (hr : 0 < r) (a : α) (j : Fin c) :
    M.lookupRefRow hr a = some j ↔ M.refRow hr j = a := by
  unfold lookupRefRow
  constructor
  · intro h
    simpa using List.find?_some h
  · intro hj
    have hex : ∃ j' ∈ List.finRange c, decide (M.refRow hr j' = a) = true :=
      ⟨j, List.mem_finRange j, by simp [hj]⟩
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpred : M.refRow hr j' = a := by simpa using List.find?_some hj'
    have heq : j' = j := M.row_injective ⟨0, hr⟩ (hpred.trans hj.symm)
    simpa [heq] using hj'

/-- `lookupRefRow` inverts `refRow`. -/
@[simp]
theorem lookupRefRow_refRow (M : KeyMatrix r c α) (hr : 0 < r) (j : Fin c) :
    M.lookupRefRow hr (M.refRow hr j) = some j :=
  (M.lookupRefRow_eq_some_iff hr (M.refRow hr j) j).mpr rfl

/-- Characterization of `decodeRowId`: succeeds with `i` iff `M.rowId hc i = a`. -/
theorem decodeRowId_eq_some_iff (M : KeyMatrix r c α) (hc : 0 < c) (a : α) (i : Fin r) :
    M.decodeRowId hc a = some i ↔ M.rowId hc i = a := by
  unfold decodeRowId
  constructor
  · intro h
    simpa using List.find?_some h
  · intro hi
    have hex : ∃ i' ∈ List.finRange r, decide (M.rowId hc i' = a) = true :=
      ⟨i, List.mem_finRange i, by simp [hi]⟩
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpred : M.rowId hc i' = a := by simpa using List.find?_some hi'
    have heq : i' = i := M.rowId_injective hc (hpred.trans hi.symm)
    simpa [heq] using hi'

/-- `decodeRowId` inverts `rowId`. -/
@[simp]
theorem decodeRowId_rowId (M : KeyMatrix r c α) (hc : 0 < c) (i : Fin r) :
    M.decodeRowId hc (M.rowId hc i) = some i :=
  (M.decodeRowId_eq_some_iff hc (M.rowId hc i) i).mpr rfl

/-- Coordinate evaluation of `decryptBlocksTotal`. -/
theorem decryptBlocksTotal_apply (M : KeyMatrix r c α) (hc : 0 < c) (key : RowKey r k)
    (ct : Fin L → Fin k → α) (p : Fin L) :
    M.decryptBlocksTotal hc key ct p = (M.decodeBlock key (ct p)).getD ⟨0, hc⟩ := by
  rfl

/-- Expansion of `decryptList`. -/
theorem decryptList_eq (M : KeyMatrix r c α) (hk : 0 < k) (key : RowKey r k) (ct : List α) :
    M.decryptList hk key ct =
      (chunksOf k hk ct).bind fun blocks ↦ blocks.mapM (M.decodeBlock key) := by
  rfl

/-- Expansion of `decryptListFromKeyId`. -/
theorem decryptListFromKeyId_eq (M : KeyMatrix r c α) (hc : 0 < c) (hk : 0 < k)
    (keyId : Fin k → α) (ct : List α) :
    M.decryptListFromKeyId hc hk keyId ct =
      (M.recoverRowKey hc keyId).bind fun key ↦ M.decryptList hk key ct := by
  rfl

/-- Expansion of `encryptAlphabet`. -/
theorem encryptAlphabet_eq (M : KeyMatrix r c α) (hr : 0 < r) (key : RowKey r k) (msg : List α) :
    M.encryptAlphabet hr key msg = (msg.mapM (M.lookupRefRow hr)).map (M.encryptList key) := by
  rfl

/-- Expansion of `decryptAlphabet`. -/
theorem decryptAlphabet_eq (M : KeyMatrix r c α) (hr : 0 < r) (hc : 0 < c) (hk : 0 < k)
    (keyId : Fin k → α) (ct : List α) :
    M.decryptAlphabet hr hc hk keyId ct =
      (M.decryptListFromKeyId hc hk keyId ct).map (List.map (M.refRow hr)) := by
  rfl

/-- `recoverRowKey` succeeds with `key` when every coordinate decodes to `key t`. -/
theorem recoverRowKey_eq_some_of_forall (M : KeyMatrix r c α) (hc : 0 < c)
    (keyId : Fin k → α) (key : RowKey r k)
    (h : ∀ t : Fin k, M.decodeRowId hc (keyId t) = some (key t)) :
    M.recoverRowKey hc keyId = some key := by
  unfold recoverRowKey
  have hsome : ∀ t : Fin k, (M.decodeRowId hc (keyId t)).isSome := fun t ↦ by simp [h t]
  rw [dite_eq_left hsome]
  congr 1
  funext t
  simp [h t]

/-- `decryptBlocksOption` succeeds with `m` when every block decodes to `m p`. -/
theorem decryptBlocksOption_eq_some_of_forall (M : KeyMatrix r c α) (key : RowKey r k)
    (ct : Fin L → Fin k → α) (m : Fin L → Fin c)
    (h : ∀ p : Fin L, M.decodeBlock key (ct p) = some (m p)) :
    M.decryptBlocksOption key ct = some m := by
  unfold decryptBlocksOption
  have hsome : ∀ p : Fin L, (M.decodeBlock key (ct p)).isSome := fun p ↦ by simp [h p]
  rw [dite_eq_left hsome]
  congr 1
  funext p
  simp [h p]

/-- Characterization of `decodeBlock` when `substBlock key` is injective. -/
theorem decodeBlock_eq_some_iff_of_injective (M : KeyMatrix r c α) (key : RowKey r k)
    (hinj : Function.Injective (M.substBlock key)) (blk : Fin k → α) (j : Fin c) :
    M.decodeBlock key blk = some j ↔ M.substBlock key j = blk := by
  unfold decodeBlock
  constructor
  · intro h
    simpa using List.find?_some h
  · intro hj
    have hex : ∃ j' ∈ List.finRange c, decide (M.substBlock key j' = blk) = true :=
      ⟨j, List.mem_finRange j, by simp [hj]⟩
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpred : M.substBlock key j' = blk := by simpa using List.find?_some hj'
    have heq : j' = j := hinj (hpred.trans hj.symm)
    simpa [heq] using hj'

end Decidable

end KeyMatrix

/-- Canonical cyclic `r × c` key matrix over `Fin r` whenever `c ≤ r`: entry `(i, j)` is
`(i + j) mod r`. Its initial column is the identity map `i ↦ i` (providing unique row identifiers)
and every row is a cyclic shift of `c` consecutive alphabet elements. -/
def cyclicKeyMatrix (r c : ℕ) (hcr : c ≤ r) : KeyMatrix r c (Fin r) where
  entries := Matrix.of fun i j ↦ ⟨(i.val + j.val) % r, Nat.mod_lt _ i.pos⟩
  rowId_injective hc := by
    intro i₁ i₂ h
    have hval : (i₁.val + 0) % r = (i₂.val + 0) % r := congrArg Fin.val h
    simp only [Nat.add_zero, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hval
    exact Fin.ext hval
  row_injective i := by
    intro j₁ j₂ h
    have hval : (i.val + j₁.val) % r = (i.val + j₂.val) % r := congrArg Fin.val h
    have hj₁ : j₁.val < r := Nat.lt_of_lt_of_le j₁.isLt hcr
    have hj₂ : j₂.val < r := Nat.lt_of_lt_of_le j₂.isLt hcr
    have hi : i.val < r := i.isLt
    apply Fin.ext
    by_cases h1 : i.val + j₁.val < r <;> by_cases h2 : i.val + j₂.val < r
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      omega
    · have hlt2 : i.val + j₂.val - r < r := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hval
      omega
    · have hlt1 : i.val + j₁.val - r < r := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt h2] at hval
      omega
    · have hlt1 : i.val + j₁.val - r < r := by omega
      have hlt2 : i.val + j₂.val - r < r := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hval
      omega

/-- Entry formula for `cyclicKeyMatrix`. -/
theorem cyclicKeyMatrix_entries (r c : ℕ) (hcr : c ≤ r) (i : Fin r) (j : Fin c) :
    (cyclicKeyMatrix r c hcr).entries i j = ⟨(i.val + j.val) % r, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Every column of `cyclicKeyMatrix` is bijective (`i ↦ (i + j) mod r`). -/
theorem cyclicKeyMatrix_col_bijective (r c : ℕ) (hcr : c ≤ r) (j : Fin c) :
    Function.Bijective fun i : Fin r ↦ (cyclicKeyMatrix r c hcr).entries i j := by
  have hj : j.val < r := Nat.lt_of_lt_of_le j.isLt hcr
  refine ⟨?_, ?_⟩
  · intro i₁ i₂ h
    have hval : (i₁.val + j.val) % r = (i₂.val + j.val) % r := congrArg Fin.val h
    have hi₁ : i₁.val < r := i₁.isLt
    have hi₂ : i₂.val < r := i₂.isLt
    apply Fin.ext
    by_cases h1 : i₁.val + j.val < r <;> by_cases h2 : i₂.val + j.val < r
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · have hlt2 : i₂.val + j.val - r < r := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hval
      omega
    · have hlt1 : i₁.val + j.val - r < r := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt h2] at hval
      omega
    · have hlt1 : i₁.val + j.val - r < r := by omega
      have hlt2 : i₂.val + j.val - r < r := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hval
      omega
  · intro y
    have hy : y.val < r := y.isLt
    refine ⟨⟨(y.val + r - j.val) % r, Nat.mod_lt _ y.pos⟩, Fin.ext ?_⟩
    simp only [cyclicKeyMatrix_entries]
    by_cases hge : j.val ≤ y.val
    · have hsub : (y.val + r - j.val) % r = y.val - j.val := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        have : y.val + r - j.val - r = y.val - j.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : y.val - j.val + j.val = y.val := by omega
      rw [this, Nat.mod_eq_of_lt hy]
    · have hlt : y.val + r - j.val < r := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : y.val + r - j.val + j.val = y.val + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Explicit `95 × 94` cyclic ASCII key matrix over the 95 printable ASCII characters (`Fin 95`),
instantiating the paper's §3.1 matrix dimensions (`main.tex:169`). -/
def asciiKeyMatrix : KeyMatrix asciiRows asciiCols (Fin asciiRows) :=
  cyclicKeyMatrix asciiRows asciiCols (by decide)

/-- Equality identifying `asciiKeyMatrix` as the `95 × 94` instantiation of `cyclicKeyMatrix`. -/
theorem asciiKeyMatrix_eq_cyclic :
    asciiKeyMatrix = cyclicKeyMatrix asciiRows asciiCols (by decide) := by
  rfl

/-- Entry formula for `asciiKeyMatrix`. -/
theorem asciiKeyMatrix_entries (i : Fin asciiRows) (j : Fin asciiCols) :
    asciiKeyMatrix.entries i j = ⟨(i.val + j.val) % 95, Nat.mod_lt _ i.pos⟩ := by
  rfl

end Papers.arxiv_2311_18085
