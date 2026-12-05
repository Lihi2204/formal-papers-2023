module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Irene García Cid, Laura Ortiz Martín,
   David Domingo Martín, Rodrigo Martín Sánchez-Ledesma, Juan Pedro Brito Méndez, Vicente Martín
   Ayuso, "A Feasible Hybrid Quantum-Assisted Digital Signature for Arbitrary Message Length",
   arXiv:2303.00767, https://arxiv.org/abs/2303.00767. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Quantum-Assisted Digital Signature Protocol (Distribution and Messaging Phases)

This module formalizes the three-party hybrid Quantum-Assisted Digital Signature (Q-DS) protocol
from Sections I.B–I.C (`\label{QDS Protocol}`, Distribution Phase, Messaging Phase, Eq. (1)) and
honest-execution completeness from Section II.A of `arXiv:2303.00767` (García Cid et al., 2023).

## Main definitions

- `exchangedIndices`: the `n / 2` block indices exchanged via a permutation `γ ∈ S_n` (Eq. (1)).
- `bobKnownBlocks`, `charlieKnownBlocks`: the `3n / 2` block positions known to Bob and Charlie.
- `combinedKey`, `splitBlocks`, `otpEncrypt`: key concatenation `k_a = k_1 || k_2`, splitting into
  `2n` blocks of length `b`, and One-Time Pad encryption `c_a = ENC_{k_a}(h(m))`.
- `sign`, `bobExpectedSig`, `charlieExpectedSig`: Alice's signature generation `S_a = h_p(c_a)`
  and Bob/Charlie's partial verification digests `S_b`, `S_c`.
- `mismatchCount`, `matchCount`, `bobAccepts`, `charlieAccepts`: error/coincidence counting and
  threshold verification.

## Main results

- `card_perm_blocks`: `|S_n| = n!` (Distribution Phase, `main.tex:143`).
- `card_exchangedIndices`, `card_bobKnownBlocks`, `card_charlieKnownBlocks`: exact block counts.
- `equivBitVec_otpEncrypt`, `qds_otp_perfectlySecret`: isomorphism with `Cslib`'s One-Time Pad and
  Shannon perfect secrecy (`main.tex:173,278`).
- `matchCount_add_mismatchCount_bob`, `matchCount_add_mismatchCount_charlie`: equivalence between
  coincidence thresholds and permissible-error thresholds (`main.tex:175,273`).
- `honest_execution_accepted`: honest execution produces zero mismatches and is accepted by both
  Bob and Charlie for all thresholds (`main.tex:175-188,213`).
- `signatureBitLength_eq`: total signature length `2n · 2l = 4nl` when block digests have length
  `2l` (`main.tex:174`).
-/

public section

namespace Papers.arxiv_2303_00767

open Cslib Cslib.BitString

/-! ### Distribution Phase (Section I.B, Eq. (1)) -/

/-- The cardinality of the permutation group `S_n` on `n` blocks is `n!`
(`main.tex:143`). -/
theorem card_perm_blocks (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  simpa using Fintype.card_perm (α := Fin n)

/-- The set of `n / 2` block indices exchanged under permutation `γ ∈ S_n`, corresponding to the
first `n / 2` positions after applying `γ` (`main.tex:144-152`, Eq. (1)). -/
def exchangedIndices {n : ℕ} (γ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).map γ.toEmbedding

/-- Characterization of membership in `exchangedIndices γ`. -/
theorem mem_exchangedIndices_iff {n : ℕ} (γ : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ exchangedIndices γ ↔ (γ.symm j).val < n / 2 := by
  simp only [exchangedIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨γ.symm j, h, γ.apply_symm_apply j⟩

/-- The set of first `n / 2` indices in `Fin n` has cardinality `n / 2`. -/
private lemma card_firstHalf (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card = n / 2 := by
  have hsub : n / 2 ≤ n := Nat.div_le_self n 2
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card =
      (Finset.univ : Finset (Fin (n / 2))).card := by
    refine Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _
      exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hsub⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  simpa using hbij

/-- Under any permutation `γ ∈ S_n`, exactly `n / 2` block indices are exchanged
(`main.tex:152`). -/
@[simp]
theorem card_exchangedIndices {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    (exchangedIndices γ).card = n / 2 := by
  rw [exchangedIndices, Finset.card_map, card_firstHalf]

/-- The number of unexchanged blocks in a key of `n` blocks is `n - n / 2`. -/
@[simp]
theorem card_compl_exchangedIndices {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    (exchangedIndices γ)ᶜ.card = n - n / 2 := by
  rw [Finset.card_compl, Fintype.card_fin, card_exchangedIndices]

/-- When `n` is even, exchanged and unexchanged halves each contain `n / 2` blocks. -/
theorem card_compl_exchangedIndices_even {n : ℕ} (hn : Even n) (γ : Equiv.Perm (Fin n)) :
    (exchangedIndices γ)ᶜ.card = n / 2 := by
  rw [card_compl_exchangedIndices]
  rcases hn with ⟨m, rfl⟩
  omega

/-- The set of block positions in `k_a = k_1 || k_2` known to Bob: all `n` blocks of `k_1` and
the `n / 2` blocks of `k_2` received from Charlie via `γ_c` (`main.tex:152,175`). -/
def bobKnownBlocks {n : ℕ} (γc : Equiv.Perm (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  (Finset.univ : Finset (Fin n)).map Function.Embedding.inl ∪
    (exchangedIndices γc).map Function.Embedding.inr

/-- The set of block positions in `k_a = k_1 || k_2` known to Charlie: the `n / 2` blocks of `k_1`
received from Bob via `γ_b` and all `n` blocks of `k_2` (`main.tex:152,179`). -/
def charlieKnownBlocks {n : ℕ} (γb : Equiv.Perm (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  (exchangedIndices γb).map Function.Embedding.inl ∪
    (Finset.univ : Finset (Fin n)).map Function.Embedding.inr

@[simp]
theorem mem_bobKnownBlocks_inl {n : ℕ} (γc : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inl i ∈ bobKnownBlocks γc := by
  simp [bobKnownBlocks]

@[simp]
theorem mem_bobKnownBlocks_inr_iff {n : ℕ} (γc : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inr i ∈ bobKnownBlocks γc ↔ i ∈ exchangedIndices γc := by
  simp [bobKnownBlocks]

@[simp]
theorem mem_charlieKnownBlocks_inl_iff {n : ℕ} (γb : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inl i ∈ charlieKnownBlocks γb ↔ i ∈ exchangedIndices γb := by
  simp [charlieKnownBlocks]

@[simp]
theorem mem_charlieKnownBlocks_inr {n : ℕ} (γb : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inr i ∈ charlieKnownBlocks γb := by
  simp [charlieKnownBlocks]

/-- Bob knows `n + n / 2` blocks of `k_a = k_1 || k_2`. -/
@[simp]
theorem card_bobKnownBlocks {n : ℕ} (γc : Equiv.Perm (Fin n)) :
    (bobKnownBlocks γc).card = n + n / 2 := by
  rw [bobKnownBlocks, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    cases h

/-- Charlie knows `n / 2 + n` blocks of `k_a = k_1 || k_2`. -/
@[simp]
theorem card_charlieKnownBlocks {n : ℕ} (γb : Equiv.Perm (Fin n)) :
    (charlieKnownBlocks γb).card = n / 2 + n := by
  rw [charlieKnownBlocks, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    cases h

/-! ### Messaging Phase: Concatenation, Block Splitting, OTP, and Signing (Section I.C) -/

/-- Alice's combined key `k_a = k_1 || k_2` of length `2l = n*b + n*b` (`main.tex:162`). -/
def combinedKey {n b : ℕ} (k₁ k₂ : BitString (n * b)) : BitString (n * b + n * b) :=
  Fin.append k₁ k₂

@[simp]
theorem fstBits_combinedKey {n b : ℕ} (k₁ k₂ : BitString (n * b)) :
    fstBits (combinedKey k₁ k₂) = k₁ :=
  fstBits_append k₁ k₂

@[simp]
theorem sndBits_combinedKey {n b : ℕ} (k₁ k₂ : BitString (n * b)) :
    sndBits (combinedKey k₁ k₂) = k₂ :=
  sndBits_append k₁ k₂

/-- Splitting a `(2l)`-bit string (`2l = n*b + n*b`) into `2n` blocks of length `b`
(`main.tex:174`). -/
def splitBlocks {n b : ℕ} (x : BitString (n * b + n * b)) : Fin n ⊕ Fin n → BitString b
  | Sum.inl i => block (fstBits x) i
  | Sum.inr i => block (sndBits x) i

@[simp]
theorem splitBlocks_inl {n b : ℕ} (x : BitString (n * b + n * b)) (i : Fin n) :
    splitBlocks x (Sum.inl i) = block (fstBits x) i := by
  rfl

@[simp]
theorem splitBlocks_inr {n b : ℕ} (x : BitString (n * b + n * b)) (i : Fin n) :
    splitBlocks x (Sum.inr i) = block (sndBits x) i := by
  rfl

theorem splitBlocks_combinedKey_inl {n b : ℕ} (k₁ k₂ : BitString (n * b)) (i : Fin n) :
    splitBlocks (combinedKey k₁ k₂) (Sum.inl i) = block k₁ i := by
  simp [splitBlocks]

theorem splitBlocks_combinedKey_inr {n b : ℕ} (k₁ k₂ : BitString (n * b)) (i : Fin n) :
    splitBlocks (combinedKey k₁ k₂) (Sum.inr i) = block k₂ i := by
  simp [splitBlocks]

/-- Block splitting preserves bitwise XOR (`+` in `BooleanRing`). -/
@[simp]
theorem splitBlocks_add {n b : ℕ} (x y : BitString (n * b + n * b)) (j : Fin n ⊕ Fin n) :
    splitBlocks (x + y) j = splitBlocks x j + splitBlocks y j := by
  cases j with
  | inl i =>
    ext r
    rfl
  | inr i =>
    ext r
    rfl

/-- Splitting into `2n` blocks is injective: two `(2l)`-bit strings agree iff all their blocks
agree. -/
theorem splitBlocks_injective {n b : ℕ} :
    Function.Injective (splitBlocks (n := n) (b := b)) := by
  intro x y hxy
  have hfst : fstBits x = fstBits y := by
    have hb : block (fstBits x) = block (fstBits y) := by
      funext i
      exact congrFun hxy (Sum.inl i)
    simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb
  have hsnd : sndBits x = sndBits y := by
    have hb : block (sndBits x) = block (sndBits y) := by
      funext i
      exact congrFun hxy (Sum.inr i)
    simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb
  rw [← append_fstBits_sndBits x, ← append_fstBits_sndBits y, hfst, hsnd]

/-- One-Time Pad (OTP) encryption `ENC_k(h) = h ⊕ k` by elementwise XOR (`main.tex:173`).
Uses the `BooleanRing` addition on `BitString w = Fin w → Bool`, which is pointwise `Bool.xor`. -/
def otpEncrypt {w : ℕ} (k h : BitString w) : BitString w :=
  h + k

theorem otpEncrypt_apply {w : ℕ} (k h : BitString w) (i : Fin w) :
    otpEncrypt k h i = xor (h i) (k i) := by
  rfl

theorem otpEncrypt_comm {w : ℕ} (k h : BitString w) : otpEncrypt k h = otpEncrypt h k :=
  add_comm h k

/-- OTP encryption is its own inverse: `ENC_k(ENC_k(h)) = h`. -/
@[simp]
theorem otpEncrypt_involutive {w : ℕ} (k h : BitString w) :
    otpEncrypt k (otpEncrypt k h) = h :=
  BitString.add_cancel_right h k

/-- Applying OTP with the plaintext recovers the key: `ENC_h(ENC_k(h)) = k`. -/
@[simp]
theorem otpEncrypt_recover_key {w : ℕ} (k h : BitString w) :
    otpEncrypt h (otpEncrypt k h) = k := by
  rw [otpEncrypt_comm k h, otpEncrypt_involutive]

@[simp]
theorem fstBits_otpEncrypt {a b : ℕ} (k h : BitString (a + b)) :
    fstBits (otpEncrypt k h) = fstBits h + fstBits k := by
  ext i
  rfl

@[simp]
theorem sndBits_otpEncrypt {a b : ℕ} (k h : BitString (a + b)) :
    sndBits (otpEncrypt k h) = sndBits h + sndBits k := by
  ext i
  rfl

@[simp]
theorem block_add {m k : ℕ} (x y : BitString (m * k)) (i : Fin m) :
    block (x + y) i = block x i + block y i := by
  ext r
  rfl

@[simp]
theorem otpEncrypt_right_inj {w : ℕ} (k h₁ h₂ : BitString w) :
    otpEncrypt k h₁ = otpEncrypt k h₂ ↔ h₁ = h₂ := by
  constructor
  · intro h
    simpa [otpEncrypt_involutive] using congrArg (otpEncrypt k) h
  · intro h
    rw [h]

@[simp]
theorem otpEncrypt_left_inj {w : ℕ} (k₁ k₂ h : BitString w) :
    otpEncrypt k₁ h = otpEncrypt k₂ h ↔ k₁ = k₂ := by
  rw [otpEncrypt_comm k₁ h, otpEncrypt_comm k₂ h, otpEncrypt_right_inj]

@[simp]
theorem splitBlocks_otpEncrypt {n b : ℕ} (k h : BitString (n * b + n * b)) (j : Fin n ⊕ Fin n) :
    splitBlocks (otpEncrypt k h) j = splitBlocks h j + splitBlocks k j :=
  splitBlocks_add h k j

/-- Via `BitString.equivBitVec`, `otpEncrypt` coincides with `BitVec.xor` used by
`Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
theorem equivBitVec_otpEncrypt {w : ℕ} (k h : BitString w) :
    equivBitVec (otpEncrypt k h) = equivBitVec h ^^^ equivBitVec k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_equivBitVec (i := ⟨i, hi⟩),
    getLsbD_equivBitVec (i := ⟨i, hi⟩), getLsbD_equivBitVec (i := ⟨i, hi⟩)]
  rfl

/-- Shannon's perfect secrecy for the protocol's `(2l)`-bit One-Time Pad, recalled directly from
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret` (`main.tex:278`). -/
theorem qds_otp_perfectlySecret (n b : ℕ) :
    (Cslib.Crypto.Protocols.PerfectSecrecy.otp (n * b + n * b)).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret (n * b + n * b)

/-- Alice's signature `S_a = h_p(ENC_{k_1 || k_2}(h(m)))` computed blockwise over all `2n` blocks
(`main.tex:172-174`). Works for arbitrary message space `Msg` (independent of message length). -/
def sign {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b))
    (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b))
    (m : Msg) : Fin n ⊕ Fin n → Digest :=
  fun j ↦ hp (splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h m)) j)

/-- Blockwise evaluation of Alice's signature `S_a` at any block index `j`. -/
theorem sign_apply {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (m : Msg) (j : Fin n ⊕ Fin n) :
    sign h hp k₁ k₂ m j = hp (splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h m)) j) := by
  rfl

theorem sign_inl {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (m : Msg) (i : Fin n) :
    sign h hp k₁ k₂ m (Sum.inl i) = hp (block (fstBits (h m)) i + block k₁ i) := by
  simp [sign]

theorem sign_inr {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (m : Msg) (i : Fin n) :
    sign h hp k₁ k₂ m (Sum.inr i) = hp (block (sndBits (h m)) i + block k₂ i) := by
  simp [sign]

/-- Total bit length of the `2n`-block signature when each block hash outputs `d_p` bits. When
`d_p = 2l` (`l = n * b`), this equals `2l · 2n = 4nl` (`main.tex:174`). -/
theorem signatureBitLength_eq (n l : ℕ) : (2 * n) * (2 * l) = 4 * n * l := by
  ring

/-- Bob's partial key blocks `k_b = k_1 || k'_2`, returning `none` on the `n / 2` blocks of `k_2`
unknown to Bob (`main.tex:175`). -/
def bobKeyBlock {n b : ℕ} (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) :
    Fin n ⊕ Fin n → Option (BitString b)
  | Sum.inl i => some (block k₁ i)
  | Sum.inr i => if i ∈ exchangedIndices γc then some (block k₂ i) else none

/-- Charlie's partial key blocks `k_c = k'_1 || k_2`, returning `none` on the `n / 2` blocks of
`k_1` unknown to Charlie (`main.tex:179`). -/
def charlieKeyBlock {n b : ℕ} (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) :
    Fin n ⊕ Fin n → Option (BitString b)
  | Sum.inl i => if i ∈ exchangedIndices γb then some (block k₁ i) else none
  | Sum.inr i => some (block k₂ i)

/-- Bob's locally recomputed signature blocks `S_b = h_p(ENC_{k_b}(h(m)))` (`main.tex:175`). -/
def bobExpectedSig {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg) :
    Fin n ⊕ Fin n → Option Digest :=
  fun j ↦ (bobKeyBlock k₁ k₂ γc j).map fun kb ↦ hp (splitBlocks (h m) j + kb)

/-- Charlie's locally recomputed signature blocks `S_c = h_p(ENC_{k_c}(h(m)))`
(`main.tex:179-182`). -/
def charlieExpectedSig {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg) :
    Fin n ⊕ Fin n → Option Digest :=
  fun j ↦ (charlieKeyBlock k₁ k₂ γb j).map fun kc ↦ hp (splitBlocks (h m) j + kc)

@[simp]
theorem bobExpectedSig_inl {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg) (i : Fin n) :
    bobExpectedSig h hp k₁ k₂ γc m (Sum.inl i) =
      some (hp (block (fstBits (h m)) i + block k₁ i)) := by
  rfl

theorem bobExpectedSig_inr_of_mem {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg) {i : Fin n}
    (hi : i ∈ exchangedIndices γc) :
    bobExpectedSig h hp k₁ k₂ γc m (Sum.inr i) =
      some (hp (block (sndBits (h m)) i + block k₂ i)) := by
  simp [bobExpectedSig, bobKeyBlock, hi]

theorem bobExpectedSig_inr_of_not_mem {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg) {i : Fin n}
    (hi : i ∉ exchangedIndices γc) :
    bobExpectedSig h hp k₁ k₂ γc m (Sum.inr i) = none := by
  simp [bobExpectedSig, bobKeyBlock, hi]

theorem bobExpectedSig_eq_some_iff {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg)
    (j : Fin n ⊕ Fin n) (d : Digest) :
    bobExpectedSig h hp k₁ k₂ γc m j = some d ↔
      j ∈ bobKnownBlocks γc ∧ d = sign h hp k₁ k₂ m j := by
  cases j with
  | inl i =>
    simp [bobExpectedSig, bobKeyBlock, sign, eq_comm]
  | inr i =>
    by_cases hi : i ∈ exchangedIndices γc
    · simp [bobExpectedSig, bobKeyBlock, sign, hi, eq_comm]
    · simp [bobExpectedSig, bobKeyBlock, hi]

theorem charlieExpectedSig_inl_of_mem {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg) {i : Fin n}
    (hi : i ∈ exchangedIndices γb) :
    charlieExpectedSig h hp k₁ k₂ γb m (Sum.inl i) =
      some (hp (block (fstBits (h m)) i + block k₁ i)) := by
  simp [charlieExpectedSig, charlieKeyBlock, hi]

theorem charlieExpectedSig_inl_of_not_mem {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg) {i : Fin n}
    (hi : i ∉ exchangedIndices γb) :
    charlieExpectedSig h hp k₁ k₂ γb m (Sum.inl i) = none := by
  simp [charlieExpectedSig, charlieKeyBlock, hi]

@[simp]
theorem charlieExpectedSig_inr {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg) (i : Fin n) :
    charlieExpectedSig h hp k₁ k₂ γb m (Sum.inr i) =
      some (hp (block (sndBits (h m)) i + block k₂ i)) := by
  rfl

theorem charlieExpectedSig_eq_some_iff {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg)
    (j : Fin n ⊕ Fin n) (d : Digest) :
    charlieExpectedSig h hp k₁ k₂ γb m j = some d ↔
      j ∈ charlieKnownBlocks γb ∧ d = sign h hp k₁ k₂ m j := by
  cases j with
  | inl i =>
    by_cases hi : i ∈ exchangedIndices γb
    · simp [charlieExpectedSig, charlieKeyBlock, sign, hi, eq_comm]
    · simp [charlieExpectedSig, charlieKeyBlock, hi]
  | inr i =>
    simp [charlieExpectedSig, charlieKeyBlock, sign, eq_comm]

/-! ### Mismatch Counting, Coincidence Counting, and Threshold Verification -/

/-- Number of known block positions where the expected partial signature disagrees with the
received signature `sig`. -/
def mismatchCount {Digest : Type*} [DecidableEq Digest] {n : ℕ}
    (expected : Fin n ⊕ Fin n → Option Digest) (sig : Fin n ⊕ Fin n → Digest) : ℕ :=
  (Finset.univ.filter fun j ↦ (expected j).any fun d ↦ decide (d ≠ sig j)).card

/-- Number of known block positions where the expected partial signature matches `sig`. -/
def matchCount {Digest : Type*} [DecidableEq Digest] {n : ℕ}
    (expected : Fin n ⊕ Fin n → Option Digest) (sig : Fin n ⊕ Fin n → Digest) : ℕ :=
  (Finset.univ.filter fun j ↦ (expected j).any fun d ↦ decide (d = sig j)).card

/-- Bob's mismatch count expressed directly over `bobKnownBlocks γc`. -/
theorem mismatchCount_bobExpectedSig {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) sig =
      ((bobKnownBlocks γc).filter fun j ↦ sign h hp k₁ k₂ m j ≠ sig j).card := by
  unfold mismatchCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hval : bobExpectedSig h hp k₁ k₂ γc m j with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_and]
    intro hj
    have hsome : bobExpectedSig h hp k₁ k₂ γc m j = some (sign h hp k₁ k₂ m j) :=
      (bobExpectedSig_eq_some_iff h hp k₁ k₂ γc m j _).mpr ⟨hj, rfl⟩
    rw [hval] at hsome
    cases hsome
  | some d =>
    have ⟨hj, hd⟩ := (bobExpectedSig_eq_some_iff h hp k₁ k₂ γc m j d).mp hval
    simp [hj, hd]

/-- Charlie's mismatch count expressed directly over `charlieKnownBlocks γb`. -/
theorem mismatchCount_charlieExpectedSig {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig =
      ((charlieKnownBlocks γb).filter fun j ↦ sign h hp k₁ k₂ m j ≠ sig j).card := by
  unfold mismatchCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hval : charlieExpectedSig h hp k₁ k₂ γb m j with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_and]
    intro hj
    have hsome : charlieExpectedSig h hp k₁ k₂ γb m j = some (sign h hp k₁ k₂ m j) :=
      (charlieExpectedSig_eq_some_iff h hp k₁ k₂ γb m j _).mpr ⟨hj, rfl⟩
    rw [hval] at hsome
    cases hsome
  | some d =>
    have ⟨hj, hd⟩ := (charlieExpectedSig_eq_some_iff h hp k₁ k₂ γb m j d).mp hval
    simp [hj, hd]

/-- Bob's match count expressed directly over `bobKnownBlocks γc`. -/
theorem matchCount_bobExpectedSig {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    matchCount (bobExpectedSig h hp k₁ k₂ γc m) sig =
      ((bobKnownBlocks γc).filter fun j ↦ sign h hp k₁ k₂ m j = sig j).card := by
  unfold matchCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hval : bobExpectedSig h hp k₁ k₂ γc m j with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_and]
    intro hj
    have hsome : bobExpectedSig h hp k₁ k₂ γc m j = some (sign h hp k₁ k₂ m j) :=
      (bobExpectedSig_eq_some_iff h hp k₁ k₂ γc m j _).mpr ⟨hj, rfl⟩
    rw [hval] at hsome
    cases hsome
  | some d =>
    have ⟨hj, hd⟩ := (bobExpectedSig_eq_some_iff h hp k₁ k₂ γc m j d).mp hval
    simp [hj, hd]

/-- Charlie's match count expressed directly over `charlieKnownBlocks γb`. -/
theorem matchCount_charlieExpectedSig {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    matchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig =
      ((charlieKnownBlocks γb).filter fun j ↦ sign h hp k₁ k₂ m j = sig j).card := by
  unfold matchCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hval : charlieExpectedSig h hp k₁ k₂ γb m j with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_and]
    intro hj
    have hsome : charlieExpectedSig h hp k₁ k₂ γb m j = some (sign h hp k₁ k₂ m j) :=
      (charlieExpectedSig_eq_some_iff h hp k₁ k₂ γb m j _).mpr ⟨hj, rfl⟩
    rw [hval] at hsome
    cases hsome
  | some d =>
    have ⟨hj, hd⟩ := (charlieExpectedSig_eq_some_iff h hp k₁ k₂ γb m j d).mp hval
    simp [hj, hd]

/-- Coincidences plus mismatches for Bob always equal his total number of known blocks `n + n / 2`
(reconciling coincidence thresholds in `main.tex:175` and error thresholds in `main.tex:273`). -/
theorem matchCount_add_mismatchCount_bob {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    matchCount (bobExpectedSig h hp k₁ k₂ γc m) sig +
      mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) sig = n + n / 2 := by
  rw [matchCount_bobExpectedSig, mismatchCount_bobExpectedSig,
    Finset.card_filter_add_card_filter_not, card_bobKnownBlocks]

/-- Coincidences plus mismatches for Charlie always equal his total number of known blocks
`n / 2 + n` (`main.tex:183,273`). -/
theorem matchCount_add_mismatchCount_charlie {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg)
    (sig : Fin n ⊕ Fin n → Digest) :
    matchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig +
      mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig = n / 2 + n := by
  rw [matchCount_charlieExpectedSig, mismatchCount_charlieExpectedSig,
    Finset.card_filter_add_card_filter_not, card_charlieKnownBlocks]

/-- Bob accepts `(m, sig)` with permissible-error threshold `maxErr` iff the number of mismatches
among Bob's known blocks is at most `maxErr` (`main.tex:175,273`). -/
def bobAccepts {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) : Prop :=
  mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) sig ≤ maxErr

/-- Charlie accepts `(m, sig)` with permissible-error threshold `maxErr` iff the number of
mismatches among Charlie's known blocks is at most `maxErr` (`main.tex:183-188,273`). -/
def charlieAccepts {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) : Prop :=
  mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig ≤ maxErr

/-- Characterization of Bob's acceptance in terms of `mismatchCount`. -/
theorem bobAccepts_iff_mismatchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    bobAccepts h hp k₁ k₂ γc maxErr m sig ↔
      mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) sig ≤ maxErr := by
  rfl

/-- Characterization of Charlie's acceptance in terms of `mismatchCount`. -/
theorem charlieAccepts_iff_mismatchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    charlieAccepts h hp k₁ k₂ γb maxErr m sig ↔
      mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig ≤ maxErr := by
  rfl

theorem bobAccepts_iff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    bobAccepts h hp k₁ k₂ γc maxErr m sig ↔
      ((bobKnownBlocks γc).filter fun j ↦ sign h hp k₁ k₂ m j ≠ sig j).card ≤ maxErr := by
  rw [bobAccepts, mismatchCount_bobExpectedSig]

theorem charlieAccepts_iff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (maxErr : ℕ) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    charlieAccepts h hp k₁ k₂ γb maxErr m sig ↔
      ((charlieKnownBlocks γb).filter fun j ↦ sign h hp k₁ k₂ m j ≠ sig j).card ≤ maxErr := by
  rw [charlieAccepts, mismatchCount_charlieExpectedSig]

/-- Equivalence between error-threshold acceptance (`mismatchCount ≤ maxErr`) and
coincidence-threshold acceptance (`n + n / 2 - maxErr ≤ matchCount`) for Bob (`main.tex:175,273`).
-/
theorem bobAccepts_iff_matchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    {maxErr : ℕ} (hmax : maxErr ≤ n + n / 2) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    bobAccepts h hp k₁ k₂ γc maxErr m sig ↔
      n + n / 2 - maxErr ≤ matchCount (bobExpectedSig h hp k₁ k₂ γc m) sig := by
  have hsum := matchCount_add_mismatchCount_bob h hp k₁ k₂ γc m sig
  rw [bobAccepts]
  omega

/-- Equivalence between error-threshold acceptance (`mismatchCount ≤ maxErr`) and
coincidence-threshold acceptance (`n / 2 + n - maxErr ≤ matchCount`) for Charlie
(`main.tex:183,273`). -/
theorem charlieAccepts_iff_matchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    {maxErr : ℕ} (hmax : maxErr ≤ n / 2 + n) (m : Msg) (sig : Fin n ⊕ Fin n → Digest) :
    charlieAccepts h hp k₁ k₂ γb maxErr m sig ↔
      n / 2 + n - maxErr ≤ matchCount (charlieExpectedSig h hp k₁ k₂ γb m) sig := by
  have hsum := matchCount_add_mismatchCount_charlie h hp k₁ k₂ γb m sig
  rw [charlieAccepts]
  omega

/-! ### Honest-Execution Completeness (Section I.C & Section II.A, `main.tex:175-188,213`) -/

/-- Under honest signing, Bob observes zero mismatches on his `n + n / 2` known blocks. -/
@[simp]
theorem honest_bob_mismatchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γc : Equiv.Perm (Fin n)) (m : Msg) :
    mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) (sign h hp k₁ k₂ m) = 0 := by
  rw [mismatchCount_bobExpectedSig]
  simp

/-- Under honest signing, Charlie observes zero mismatches on his `n / 2 + n` known blocks. -/
@[simp]
theorem honest_charlie_mismatchCount {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n)) (m : Msg) :
    mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) (sign h hp k₁ k₂ m) = 0 := by
  rw [mismatchCount_charlieExpectedSig]
  simp

/-- Completeness of the Q-DS protocol: when Alice, Bob, and Charlie follow the protocol honestly
on an arbitrary message `m`, both Bob and Charlie accept `(m, S_a)` for every permissible-error
threshold `tB, tC ≥ 0` (`main.tex:175-188,213`). -/
theorem honest_execution_accepted {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb γc : Equiv.Perm (Fin n))
    (tB tC : ℕ) (m : Msg) :
    bobAccepts h hp k₁ k₂ γc tB m (sign h hp k₁ k₂ m) ∧
      charlieAccepts h hp k₁ k₂ γb tC m (sign h hp k₁ k₂ m) := by
  exact ⟨by rw [bobAccepts, honest_bob_mismatchCount]; exact Nat.zero_le tB,
    by rw [charlieAccepts, honest_charlie_mismatchCount]; exact Nat.zero_le tC⟩

/-- Unconditional non-degenerate witness instantiating the Q-DS protocol on arbitrary-length
messages (`List Bool`), `n = 4` blocks of `b = 2` bits (`l = 8`, `2l = 16`), distinct non-zero
keys `k₁ ≠ k₂`, non-identity permutations `γb, γc ∈ S_4`, and an injective block hash. -/
theorem protocol_nondegenerate_witness :
    ∃ (h : List Bool → BitString (4 * 2 + 4 * 2))
      (hp : BitString 2 → BitString 2)
      (k₁ k₂ : BitString (4 * 2))
      (γb γc : Equiv.Perm (Fin 4))
      (m : List Bool),
      Function.Injective hp ∧ k₁ ≠ k₂ ∧ γb ≠ 1 ∧ γc ≠ 1 ∧ m.length = 5 ∧
      (bobKnownBlocks γc).card = 6 ∧ (charlieKnownBlocks γb).card = 6 ∧
      bobAccepts h hp k₁ k₂ γc 0 m (sign h hp k₁ k₂ m) ∧
      charlieAccepts h hp k₁ k₂ γb 0 m (sign h hp k₁ k₂ m) := by
  refine ⟨fun msg i ↦ msg.getD i.val false, id,
    fun i ↦ decide (i.val % 2 = 0), fun i ↦ decide (i.val % 2 = 1),
    Equiv.swap 0 2, Equiv.swap 1 3, [true, false, true, true, false],
    Function.injective_id, ?_, ?_, ?_, rfl, by simp, by simp, ?_⟩
  · intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    simp at h0
  · intro h1
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) h1
    simp at h0
  · intro h1
    have h1' := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 1) h1
    simp at h1'
  · exact honest_execution_accepted _ _ _ _ _ _ 0 0 _

end Papers.arxiv_2303_00767

end
