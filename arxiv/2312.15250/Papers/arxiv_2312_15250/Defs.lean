module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sreekar Vankayalapati, Srijanee
   Mookherji, Vanga Odelu, "A Security Enhanced Authentication Protocol", arXiv:2312.15250,
   https://arxiv.org/abs/2312.15250. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
public import Mathlib.Data.FinEnum
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.OfFn

/-!
# Core Primitives for "A Security Enhanced Authentication Protocol" (`arXiv:2312.15250`)

This module defines the shared cryptographic carriers, bitwise XOR algebraic laws, nonce and
timestamp freshness predicates, and a concrete Dodis-style code-offset fuzzy extractor used across
the formalization of Sai Sreekar Vankayalapati, Srijanee Mookherji, and Vanga Odelu,
*"A Security Enhanced Authentication Protocol"* (`arXiv:2312.15250`, Table 1 and Sections 2–6).

## Main definitions

* `Papers.arxiv_2312_15250.ProtocolPrimitives`: device PUF functions `pufUD`, `pufSN` and hash
  function `hash : List Bool → BitVec ℓ` (Table 1, `main.tex:70-90`).
* `Papers.arxiv_2312_15250.wordToBits`, `concat2`, `concat3`, `concat4`, `bioToBits`: fixed-width
  injective bitstring encodings and concatenation operators for hashing (`∥`).
* `Papers.arxiv_2312_15250.isFreshNonce`, `randomNonceFreshGame`: unseen-nonce freshness check
  and uniform random nonce replay experiment (Sections 3.4 and 5.2, `main.tex:226-228,282-283`).
* `Papers.arxiv_2312_15250.isFreshTimestamp`: timestamp freshness window check
  (Section 6.3, `main.tex:320-323`).
* `Papers.arxiv_2312_15250.repetitionSecureSketch`, `repetitionFuzzyExtractor`: concrete
  3-repetition code-offset `Cslib.Crypto.SecureSketch` and `Cslib.Crypto.FuzzyExtractor`
  (Dodis et al. 2004, Section 6.1, `main.tex:292-311`).

## Main results

* `Papers.arxiv_2312_15250.xor_recover_iff_eq`, `xor_mask_collapse`: `(c ^^^ r) ^^^ k = c ↔ r = k`
  and `(r ^^^ k) ^^^ sk = sk` when `r ^^^ k = 0#ℓ`, the exact algebraic laws behind Section 3.2
  (`main.tex:185-192`).
* `Papers.arxiv_2312_15250.protocolOtpPerfectSecrecy`: direct bridge to
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`.
* `Papers.arxiv_2312_15250.succProbability_randomNonceFreshGame_eq_one_sub`: a uniformly chosen
  random nonce passes unseen-nonce validation against a cache `seen` with exact probability
  `1 - seen.card / 2 ^ ℓ`.
* `Papers.arxiv_2312_15250.repetitionFuzzyExtractor_correctHamming`: zero-error Hamming
  correctness (`t = 1`) for `repetitionFuzzyExtractor`.
-/

public section

namespace Papers.arxiv_2312_15250

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Cryptographic primitives and bitstring concatenation (Table 1, `main.tex:70-90`) -/

/-- The cryptographic primitives of Table 1 (`main.tex:70-90`) at word width `ℓ`: a User Device
Physically Unclonable Function `pufUD`, a Sensor Node Physically Unclonable Function `pufSN`,
and a deterministic hash function `hash : List Bool → BitVec ℓ`. -/
@[ext]
structure ProtocolPrimitives (ℓ : ℕ) where
  /-- Physically Unclonable Function `P(·)` of the User Device (UD). -/
  pufUD : BitVec ℓ → BitVec ℓ
  /-- Physically Unclonable Function `P(·)` of the Sensor Node (SN). -/
  pufSN : BitVec ℓ → BitVec ℓ
  /-- Cryptographic hash function `h(·)` mapping bitstrings to `ℓ`-bit digests. -/
  hash : List Bool → BitVec ℓ

/-- Canonical `ℓ`-bit list representation of a `BitVec ℓ` word. -/
@[expose]
def wordToBits {ℓ : ℕ} (x : BitVec ℓ) : List Bool :=
  List.ofFn fun i : Fin ℓ ↦ x.getLsbD i.val

/-- Length of `wordToBits x` is always `ℓ`. -/
@[simp]
theorem wordToBits_length {ℓ : ℕ} (x : BitVec ℓ) : (wordToBits x).length = ℓ := by
  simp [wordToBits]

/-- `wordToBits` is injective on `BitVec ℓ`. -/
theorem wordToBits_injective {ℓ : ℕ} : Function.Injective (wordToBits (ℓ := ℓ)) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hfn : (fun j : Fin ℓ ↦ x.getLsbD j.val) = (fun j : Fin ℓ ↦ y.getLsbD j.val) :=
    List.ofFn_injective h
  exact congrFun hfn ⟨i, hi⟩

/-- Concatenation `a ∥ b` of two `ℓ`-bit words as a `2ℓ`-bit list. -/
@[expose]
def concat2 {ℓ : ℕ} (a b : BitVec ℓ) : List Bool :=
  wordToBits a ++ wordToBits b

/-- Concatenation `a ∥ b ∥ c` of three `ℓ`-bit words as a `3ℓ`-bit list. -/
@[expose]
def concat3 {ℓ : ℕ} (a b c : BitVec ℓ) : List Bool :=
  wordToBits a ++ wordToBits b ++ wordToBits c

/-- Concatenation `a ∥ b ∥ c ∥ d` of four `ℓ`-bit words as a `4ℓ`-bit list. -/
@[expose]
def concat4 {ℓ : ℕ} (a b c d : BitVec ℓ) : List Bool :=
  wordToBits a ++ wordToBits b ++ wordToBits c ++ wordToBits d

/-- Canonical bitstring encoding of a biometric vector `w : Fin m → BitVec ℓ`. -/
@[expose]
def bioToBits {m ℓ : ℕ} (w : Fin m → BitVec ℓ) : List Bool :=
  (List.ofFn fun i : Fin m ↦ wordToBits (w i)).flatten

/-- Two-word concatenation `concat2` is jointly injective. -/
theorem concat2_injective {ℓ : ℕ} {a₁ b₁ a₂ b₂ : BitVec ℓ}
    (h : concat2 a₁ b₁ = concat2 a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold concat2 at h
  have hlen : (wordToBits a₁).length = (wordToBits a₂).length := by simp
  obtain ⟨ha, hb⟩ := List.append_inj h hlen
  exact ⟨wordToBits_injective ha, wordToBits_injective hb⟩

/-- Three-word concatenation `concat3` is jointly injective. -/
theorem concat3_injective {ℓ : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : BitVec ℓ}
    (h : concat3 a₁ b₁ c₁ = concat3 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  unfold concat3 at h
  have hlen12 : (wordToBits a₁ ++ wordToBits b₁).length =
      (wordToBits a₂ ++ wordToBits b₂).length := by simp
  obtain ⟨hab, hc⟩ := List.append_inj h hlen12
  obtain ⟨ha, hb⟩ := concat2_injective hab
  exact ⟨ha, hb, wordToBits_injective hc⟩

/-- Four-word concatenation `concat4` is jointly injective. -/
theorem concat4_injective {ℓ : ℕ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : BitVec ℓ}
    (h : concat4 a₁ b₁ c₁ d₁ = concat4 a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  unfold concat4 at h
  have hlen123 : (wordToBits a₁ ++ wordToBits b₁ ++ wordToBits c₁).length =
      (wordToBits a₂ ++ wordToBits b₂ ++ wordToBits c₂).length := by simp
  obtain ⟨habc, hd⟩ := List.append_inj h hlen123
  obtain ⟨ha, hb, hc⟩ := concat3_injective habc
  exact ⟨ha, hb, hc, wordToBits_injective hd⟩

/-- Length of `bioToBits w` is `m * ℓ`. -/
theorem bioToBits_length {m ℓ : ℕ} (w : Fin m → BitVec ℓ) :
    (bioToBits w).length = m * ℓ := by
  unfold bioToBits
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, wordToBits_length, List.ofFn_const, List.sum_replicate,
    smul_eq_mul]

private theorem list_flatten_eq_of_const_len {α : Type*} {k : ℕ} :
    ∀ {xs ys : List (List α)},
      (∀ x ∈ xs, x.length = k) →
      (∀ y ∈ ys, y.length = k) →
      xs.length = ys.length →
      xs.flatten = ys.flatten →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hx, hy, hlen, hflat => by
    simp only [List.flatten_cons] at hflat
    have hxy : x.length = y.length := by
      rw [hx x List.mem_cons_self, hy y List.mem_cons_self]
    obtain ⟨h1, h2⟩ := List.append_inj hflat hxy
    have htail := list_flatten_eq_of_const_len
      (fun a ha ↦ hx a (List.mem_cons_of_mem x ha))
      (fun b hb ↦ hy b (List.mem_cons_of_mem y hb))
      (Nat.succ.inj hlen) h2
    rw [h1, htail]

/-- `bioToBits` is injective on `Fin m → BitVec ℓ`. -/
theorem bioToBits_injective {m ℓ : ℕ} : Function.Injective (bioToBits (m := m) (ℓ := ℓ)) := by
  intro w₁ w₂ h
  have hlist :
      (List.ofFn fun i : Fin m ↦ wordToBits (w₁ i)) =
        (List.ofFn fun i : Fin m ↦ wordToBits (w₂ i)) := by
    apply list_flatten_eq_of_const_len (k := ℓ)
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact wordToBits_length (w₁ i)
    · intro y hy
      rw [List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      exact wordToBits_length (w₂ i)
    · simp
    · exact h
  have hfn := List.ofFn_injective hlist
  funext i
  exact wordToBits_injective (congrFun hfn i)

/-- Two-input hash `h(a ∥ b)`. -/
@[expose]
def ProtocolPrimitives.hash2 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (a b : BitVec ℓ) : BitVec ℓ :=
  p.hash (concat2 a b)

/-- Three-input hash `h(a ∥ b ∥ c)`. -/
@[expose]
def ProtocolPrimitives.hash3 {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (a b c : BitVec ℓ) : BitVec ℓ :=
  p.hash (concat3 a b c)

/-- Four-input hash `h(a ∥ b ∥ c ∥ d)`. -/
@[expose]
def ProtocolPrimitives.hash4 {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (a b c d : BitVec ℓ) : BitVec ℓ :=
  p.hash (concat4 a b c d)

/-- Biometric-plus-token hash `h(B_m ∥ H_t)` (`main.tex:99,183`). -/
@[expose]
def ProtocolPrimitives.hashBio {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (bio : Fin m → BitVec ℓ) (token : BitVec ℓ) : BitVec ℓ :=
  p.hash (bioToBits bio ++ wordToBits token)

/-- Concatenation of a biometric vector and hard token is jointly injective. -/
theorem bioToken_concat_injective {m ℓ : ℕ}
    {b₁ b₂ : Fin m → BitVec ℓ} {t₁ t₂ : BitVec ℓ}
    (h : bioToBits b₁ ++ wordToBits t₁ = bioToBits b₂ ++ wordToBits t₂) :
    b₁ = b₂ ∧ t₁ = t₂ := by
  have hlen : (bioToBits b₁).length = (bioToBits b₂).length := by
    rw [bioToBits_length, bioToBits_length]
  obtain ⟨hb, ht⟩ := List.append_inj h hlen
  exact ⟨bioToBits_injective hb, wordToBits_injective ht⟩

/-! ### Bitwise XOR algebra and One-Time Pad secrecy (`main.tex:115,185-192`) -/

/-- In `BitVec ℓ`, `b ^^^ c = 0#ℓ` holds if and only if `b = c`. -/
theorem xor_eq_zero_iff {ℓ : ℕ} (b c : BitVec ℓ) : b ^^^ c = 0#ℓ ↔ b = c := by
  constructor
  · intro h
    have h1 := congrArg (· ^^^ c) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using h1
  · rintro rfl
    exact BitVec.xor_self

/-- Algebraic equivalence behind Section 3.2 (`main.tex:188`):
`(c ^^^ r) ^^^ k = c` holds if and only if `r ^^^ k = 0#ℓ`. -/
theorem xor_cancel_right_iff {ℓ : ℕ} (c r k : BitVec ℓ) :
    (c ^^^ r) ^^^ k = c ↔ r ^^^ k = 0#ℓ := by
  constructor
  · intro h
    have h1 : c ^^^ ((c ^^^ r) ^^^ k) = c ^^^ c := congrArg (c ^^^ ·) h
    have h2 : c ^^^ ((c ^^^ r) ^^^ k) = r ^^^ k := by
      rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [h2, BitVec.xor_self] at h1
    exact h1
  · intro h
    rw [BitVec.xor_assoc, h, BitVec.xor_zero]

/-- Equivalent form of Section 3.2 (`main.tex:188`): `(c ^^^ r) ^^^ k = c ↔ r = k`. -/
theorem xor_recover_iff_eq {ℓ : ℕ} (c r k : BitVec ℓ) : (c ^^^ r) ^^^ k = c ↔ r = k :=
  (xor_cancel_right_iff c r k).trans (xor_eq_zero_iff r k)

/-- When `r ^^^ k = 0#ℓ`, masking `sk` with `r ^^^ k` leaves `sk` completely unmasked
(`main.tex:190`). -/
theorem xor_mask_collapse {ℓ : ℕ} {r k sk : BitVec ℓ} (h : r ^^^ k = 0#ℓ) :
    (r ^^^ k) ^^^ sk = sk := by
  rw [h, BitVec.zero_xor]

/-- When `r ≠ k`, the mask `r ^^^ k` is nonzero and `r ^^^ k ^^^ sk ≠ sk`. -/
theorem xor_mask_ne_of_ne {ℓ : ℕ} {r k sk : BitVec ℓ} (h : r ≠ k) :
    (r ^^^ k) ^^^ sk ≠ sk := by
  intro heq
  have h1 : ((r ^^^ k) ^^^ sk) ^^^ sk = sk ^^^ sk := congrArg (· ^^^ sk) heq
  rw [xor_cancel_right, BitVec.xor_self] at h1
  exact h ((xor_eq_zero_iff r k).mp h1)

/-- Direct bridge to `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`:
the One-Time Pad over `BitVec ℓ` used in Section 2.3 (`main.tex:115`) is perfectly secret. -/
theorem protocolOtpPerfectSecrecy (ℓ : ℕ) : (otp ℓ).PerfectlySecret :=
  otp_perfectlySecret ℓ

/-- Direct bridge to `Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform`:
masking any `ℓ`-bit value with a uniform key produces the uniform distribution over `BitVec ℓ`. -/
theorem protocolOtpCiphertextUniform (ℓ : ℕ) (m : BitVec ℓ) :
    (otp ℓ).ciphertextDist m = uniformOfFintype (BitVec ℓ) :=
  otp_ciphertextDist_eq_uniform ℓ m

/-! ### Nonce freshness and uniform replay probability (Sections 3.4 and 5.2) -/

/-- Unseen-nonce freshness predicate: accepts `n` iff `n` is not in the cache `seen` of previously
observed nonces (`main.tex:226-228,282-283`). -/
@[expose]
def isFreshNonce {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ) : Bool :=
  decide (n ∉ seen)

/-- Characterization of `isFreshNonce seen n = true`. -/
@[simp]
theorem isFreshNonce_eq_true_iff {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ) :
    isFreshNonce seen n = true ↔ n ∉ seen := by
  simp [isFreshNonce]

/-- Characterization of `isFreshNonce seen n = false`. -/
@[simp]
theorem isFreshNonce_eq_false_iff {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ) :
    isFreshNonce seen n = false ↔ n ∈ seen := by
  simp [isFreshNonce]

/-- Cardinality of `BitVec ℓ` as a `Fintype`: `Fintype.card (BitVec ℓ) = 2 ^ ℓ`. -/
theorem fintypeCard_bitVec (ℓ : ℕ) : Fintype.card (BitVec ℓ) = 2 ^ ℓ :=
  (FinEnum.card_eq_fintypeCard (α := BitVec ℓ)).symm.trans (FinEnum.card_bitVec ℓ)

/-- Whenever strictly fewer than `2 ^ ℓ` nonces have been recorded, there exists a fresh nonce
passing `isFreshNonce`. -/
theorem exists_fresh_nonce_of_card_lt {ℓ : ℕ} (seen : Finset (BitVec ℓ))
    (h : seen.card < 2 ^ ℓ) : ∃ n : BitVec ℓ, isFreshNonce seen n = true := by
  have hcard : seen.card < (Finset.univ : Finset (BitVec ℓ)).card := by
    simpa [fintypeCard_bitVec] using h
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨n, (isFreshNonce_eq_true_iff seen n).mpr hn⟩

/-- Boolean game modeling an adversary sampling a uniformly random `ℓ`-bit nonce and testing
whether it passes `isFreshNonce seen` (`main.tex:227,283`). -/
noncomputable def randomNonceFreshGame (ℓ : ℕ) (seen : Finset (BitVec ℓ)) : Game :=
  (uniformOfFintype (BitVec ℓ)).map (isFreshNonce seen)

/-- Any uniform-nonce Boolean game whose predicate agrees pointwise with `isFreshNonce seen`
equals `randomNonceFreshGame ℓ seen`. -/
theorem randomNonceFreshGame_eq_of_map {ℓ : ℕ} (seen : Finset (BitVec ℓ))
    {f : BitVec ℓ → Bool} (hf : ∀ n, f n = isFreshNonce seen n) :
    (uniformOfFintype (BitVec ℓ)).map f = randomNonceFreshGame ℓ seen := by
  unfold randomNonceFreshGame
  congr 1
  exact funext hf

/-- Exact `ℝ≥0∞` probability that a uniformly sampled `ℓ`-bit nonce is unseen relative to `seen`. -/
theorem randomNonceFreshGame_true (ℓ : ℕ) (seen : Finset (BitVec ℓ)) :
    randomNonceFreshGame ℓ seen true =
      ((2 ^ ℓ - seen.card : ℕ) : ℝ≥0∞) / (2 ^ ℓ : ℝ≥0∞) := by
  unfold randomNonceFreshGame
  rw [PMF.map_apply, tsum_fintype]
  trans (∑ a : BitVec ℓ, if a ∉ seen then (Fintype.card (BitVec ℓ) : ℝ≥0∞)⁻¹ else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ seen
    · simp [ha, isFreshNonce]
    · simp [ha, isFreshNonce, uniformOfFintype_apply]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fintypeCard_bitVec]
    have hfilt : (Finset.univ.filter (fun a : BitVec ℓ ↦ a ∉ seen)).card = 2 ^ ℓ - seen.card := by
      have hcompl : Finset.univ.filter (fun a : BitVec ℓ ↦ a ∉ seen) = seenᶜ := by
        ext a
        simp
      rw [hcompl, Finset.card_compl, fintypeCard_bitVec]
    rw [hfilt, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact real-valued success probability of uniformly random nonce selection in Sections 3.4 and
5.2 (`main.tex:227,283`): `(2 ^ ℓ - seen.card) / 2 ^ ℓ`. -/
theorem succProbability_randomNonceFreshGame (ℓ : ℕ) (seen : Finset (BitVec ℓ)) :
    (Game.succProbability (randomNonceFreshGame ℓ seen) : ℝ) =
      ((2 ^ ℓ - seen.card : ℕ) : ℝ) / (2 ^ ℓ : ℝ) := by
  rw [Game.coe_succProbability, randomNonceFreshGame_true, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  simp

/-- Equivalent form `1 - seen.card / 2 ^ ℓ` of the uniform random nonce replay success
probability (`main.tex:227,283`). -/
theorem succProbability_randomNonceFreshGame_eq_one_sub (ℓ : ℕ) (seen : Finset (BitVec ℓ)) :
    (Game.succProbability (randomNonceFreshGame ℓ seen) : ℝ) =
      1 - (seen.card : ℝ) / (2 ^ ℓ : ℝ) := by
  rw [succProbability_randomNonceFreshGame]
  have hle : seen.card ≤ 2 ^ ℓ := by
    calc seen.card ≤ Fintype.card (BitVec ℓ) := Finset.card_le_univ seen
      _ = 2 ^ ℓ := fintypeCard_bitVec ℓ
  have hpos : ((2 : ℝ) ^ ℓ) ≠ 0 := by positivity
  rw [Nat.cast_sub hle, sub_div, Nat.cast_pow, Nat.cast_ofNat, div_self hpos]

/-! ### Timestamp freshness window (Section 6.3, `main.tex:320-323`) -/

/-- Timestamp freshness window predicate: accepts message timestamp `tMsg` at receiver clock
`tCurr` with maximum allowed transmission delay `maxDelay` iff `tMsg ≤ tCurr` and
`tCurr - tMsg ≤ maxDelay` (`main.tex:320-323`). -/
@[expose]
def isFreshTimestamp (tMsg tCurr maxDelay : ℕ) : Bool :=
  decide (tMsg ≤ tCurr ∧ tCurr - tMsg ≤ maxDelay)

/-- Characterization of `isFreshTimestamp tMsg tCurr maxDelay = true`. -/
@[simp]
theorem isFreshTimestamp_eq_true_iff (tMsg tCurr maxDelay : ℕ) :
    isFreshTimestamp tMsg tCurr maxDelay = true ↔
      tMsg ≤ tCurr ∧ tCurr - tMsg ≤ maxDelay := by
  simp [isFreshTimestamp]

/-- Characterization of `isFreshTimestamp tMsg tCurr maxDelay = false`. -/
@[simp]
theorem isFreshTimestamp_eq_false_iff (tMsg tCurr maxDelay : ℕ) :
    isFreshTimestamp tMsg tCurr maxDelay = false ↔
      tCurr < tMsg ∨ tMsg + maxDelay < tCurr := by
  simp only [isFreshTimestamp, decide_eq_false_iff_not]
  omega

/-- Honest delivery within delay `maxDelay` passes timestamp freshness validation. -/
theorem isFreshTimestamp_of_delay_le {tMsg tCurr maxDelay : ℕ}
    (hle : tMsg ≤ tCurr) (hdelay : tCurr - tMsg ≤ maxDelay) :
    isFreshTimestamp tMsg tCurr maxDelay = true :=
  (isFreshTimestamp_eq_true_iff tMsg tCurr maxDelay).mpr ⟨hle, hdelay⟩

/-- Any stale replay arriving strictly after `tMsg + maxDelay` is rejected. -/
theorem isFreshTimestamp_eq_false_of_stale {tMsg tCurr maxDelay : ℕ}
    (hstale : tMsg + maxDelay < tCurr) :
    isFreshTimestamp tMsg tCurr maxDelay = false :=
  (isFreshTimestamp_eq_false_iff tMsg tCurr maxDelay).mpr (Or.inr hstale)

/-! ### Concrete 3-repetition code-offset fuzzy extractor (Dodis et al. 2004, Section 6.1) -/

/-- Three-way majority selector: returns `a` if `a = b` or `a = c`, otherwise `b`. -/
@[expose]
def maj3 {α : Type*} [DecidableEq α] (a b c : α) : α :=
  if a = b then a else if a = c then a else b

/-- If at least two of `(a, b, c)` equal `r`, then `maj3 a b c = r`. -/
theorem maj3_eq_of_two_eq {α : Type*} [DecidableEq α] {a b c r : α}
    (h : (a = r ∧ b = r) ∨ (a = r ∧ c = r) ∨ (b = r ∧ c = r)) :
    maj3 a b c = r := by
  unfold maj3
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> simp_all

/-- Concrete 3-repetition code-offset `Cslib.Crypto.SecureSketch` over `Fin 3 → BitVec ℓ`
(Dodis et al. 2004): `sketch w` samples a uniform `r : BitVec ℓ` and publishes `s i = w i ^^^ r`,
while `recover w' s` decodes `r` by 3-way majority vote on `w' i ^^^ s i` and outputs
`s i ^^^ r`. -/
noncomputable def repetitionSecureSketch (ℓ : ℕ) :
    SecureSketch (Fin 3 → BitVec ℓ) (Fin 3 → BitVec ℓ) where
  sketch w := do
    let r ← ProbComp.uniform (BitVec ℓ)
    return fun i ↦ w i ^^^ r
  recover w' s := do
    let r := maj3 (w' 0 ^^^ s 0) (w' 1 ^^^ s 1) (w' 2 ^^^ s 2)
    return fun i ↦ s i ^^^ r

/-- Zero-error recovery correctness (`t = 1` in Hamming distance) of `repetitionSecureSketch ℓ`. -/
theorem repetitionSecureSketch_correct (ℓ : ℕ) :
    (repetitionSecureSketch ℓ).Correct hammingDist 1 := by
  intro w w' hdis s hs wHat hwHat
  change s ∈ (ProbComp.eval (do
    let r ← ProbComp.uniform (BitVec ℓ)
    return fun i ↦ w i ^^^ r)).support at hs
  change wHat ∈ (ProbComp.eval (do
    let r := maj3 (w' 0 ^^^ s 0) (w' 1 ^^^ s 1) (w' 2 ^^^ s 2)
    return fun i ↦ s i ^^^ r)).support at hwHat
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, mem_support_uniformOfFintype,
    true_and] at hs hwHat
  obtain ⟨r, rfl⟩ := hs
  subst hwHat
  have htwo :
      (w' 0 = w 0 ∧ w' 1 = w 1) ∨ (w' 0 = w 0 ∧ w' 2 = w 2) ∨ (w' 1 = w 1 ∧ w' 2 = w 2) := by
    by_contra hnot
    push Not at hnot
    have hcard : 2 ≤ hammingDist w w' := by
      unfold hammingDist
      by_cases h0 : w 0 = w' 0
      · have h1 : w 1 ≠ w' 1 := fun heq ↦ hnot.1 h0.symm heq.symm
        have h2 : w 2 ≠ w' 2 := fun heq ↦ hnot.2.1 h0.symm heq.symm
        have hsub : ({(1 : Fin 3), 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ w i ≠ w' i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h1, h2]
        exact le_trans (by decide : 2 ≤ ({(1 : Fin 3), 2} : Finset (Fin 3)).card)
          (Finset.card_le_card hsub)
      · by_cases h1 : w 1 = w' 1
        · have h2 : w 2 ≠ w' 2 := fun heq ↦ hnot.2.2 h1.symm heq.symm
          have hsub : ({(0 : Fin 3), 2} : Finset (Fin 3)) ⊆
              Finset.univ.filter (fun i : Fin 3 ↦ w i ≠ w' i) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp [h0, h2]
          exact le_trans (by decide : 2 ≤ ({(0 : Fin 3), 2} : Finset (Fin 3)).card)
            (Finset.card_le_card hsub)
        · have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
              Finset.univ.filter (fun i : Fin 3 ↦ w i ≠ w' i) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp [h0, h1]
          exact le_trans (by decide : 2 ≤ ({(0 : Fin 3), 1} : Finset (Fin 3)).card)
            (Finset.card_le_card hsub)
    omega
  have hmaj :
      maj3 (w' 0 ^^^ (w 0 ^^^ r)) (w' 1 ^^^ (w 1 ^^^ r)) (w' 2 ^^^ (w 2 ^^^ r)) = r := by
    apply maj3_eq_of_two_eq
    rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · left
      simp [h0, h1]
    · right; left
      simp [h0, h2]
    · right; right
      simp [h1, h2]
  funext i
  rw [hmaj, xor_cancel_right]

/-- Concrete Dodis-style fuzzy extractor constructed from `repetitionSecureSketch ℓ` via
`Cslib.Crypto.SecureSketch.sketchAndExtract`, extracting `w 0 ^^^ w 1 ^^^ w 2 ^^^ seed`. -/
noncomputable def repetitionFuzzyExtractor (ℓ : ℕ) :
    FuzzyExtractor (Fin 3 → BitVec ℓ) (BitVec ℓ)
      (SketchHelper (Fin 3 → BitVec ℓ) (BitVec ℓ)) :=
  (repetitionSecureSketch ℓ).sketchAndExtract fun w seed ↦ w 0 ^^^ w 1 ^^^ w 2 ^^^ seed

/-- Zero-error Hamming correctness (`t = 1`) of `repetitionFuzzyExtractor ℓ`, derived directly
from `Cslib.Crypto.SecureSketch.Correct.sketchAndExtract`. -/
theorem repetitionFuzzyExtractor_correctHamming (ℓ : ℕ) :
    (repetitionFuzzyExtractor ℓ).CorrectHamming 1 :=
  (repetitionSecureSketch_correct ℓ).sketchAndExtract _

end Papers.arxiv_2312_15250
