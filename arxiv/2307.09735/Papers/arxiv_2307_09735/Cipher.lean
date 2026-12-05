module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Ryabko, "Reduction of the secret key length in the perfect cipher by data compression and
randomisation", arXiv:2307.09735 (v1), https://arxiv.org/abs/2307.09735v1. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2307_09735.TrimmedCode

import Papers.arxiv_2307_09735.EntropyBounds

/-!
# The Compression-and-Randomisation ($C\&R$) Cipher: Encryption and Decryption

Formalization of the encryption map (Equation `(\ref{sw})`), secret-key consumption, Bob's
sequential prefix-stopping decryption algorithm (Section 3, lines 154–164), and the Section 1
unpadded compression-before-OTP counterexample (line 79) of Boris Ryabko, *"Reduction of the
secret key length in the perfect cipher by data compression and randomisation"*,
`arXiv:2307.09735v1`.

Given a message source $M$, a lossless prefix-free binary compressor $\phi : M \to \{0,1\}^*$, and
a block length $l \ge \max_{m \in M} |\phi(m)|$:
1. **Encryption (`encryptWord`, Equation `(\ref{sw})`)**: Alice computes the compressed codeword
   $x = \phi(m) = x_1 \dots x_s$ of length $s = |\phi(m)|$, encrypts its $s$ bits via one-time pad
   with the first $s$ bits of the secret key $k$ ($y_i = x_i \oplus k_i$ for $1 \le i \le s$), and
   pads the remaining $l - s$ positions with independent random bits $r$ to form the $l$-bit
   encrypted word $E(m, k, r) = y_1 \dots y_s r_{s+1} \dots r_l$.
2. **Range of ciphertexts (`range_encryptWord_eq_univ`)**: The set $E$ of all possible encrypted
   words is the entire set $\{0,1\}^l$.
3. **Secret-key length reduction (`secretKeyBitsUsed`)**: On message $m$, only $s = |\phi(m)|$
   bits of the secret key are consumed for both encryption (`encryptWord_congr`) and decryption
   (`decryptWord_encryptWord_of_eq_on_prefix`), so the expected secret-key length equals the
   expected codeword length $L(p, |\phi|)$ (`expected_secretKeyBitsUsed_eq_expectedCodeLength`),
   bounded below by $H_2(p)$ (`pmfEntropyBase_le_expected_secretKeyBitsUsed`).
4. **Bob's sequential prefix-stopping decryption (`xorStream`, `decryptWord`)**: Bob computes the
   XOR bit stream $x_i = e_i \oplus k_i$ and stops at the unique prefix length $t = |\phi(m)|$
   where the prefix lies in $\{\phi(m') : m' \in M\}$
   (`take_xorStream_encryptWord_mem_range_iff`, `decryptWord_encryptWord`,
   `decryptWord_encryptWord_of_eq_on_prefix`, `decryptWord_encryptWord_maxCodeLength`).
5. **Length leakage without randomisation (`unpaddedOTPEncrypt`,
   `unpaddedOTP_not_perfect_secrecy`)**: Formalization of the Section 1 toy example showing that
   variable-length compression followed by one-time pad without randomisation padding fails
   perfect secrecy whenever two positive-probability messages have distinct codeword lengths.

## Main declarations

- `Papers.arxiv_2307_09735.encryptWord`
- `Papers.arxiv_2307_09735.range_encryptWord_message_eq_univ`
- `Papers.arxiv_2307_09735.range_encryptWord_eq_univ`
- `Papers.arxiv_2307_09735.secretKeyBitsUsed`
- `Papers.arxiv_2307_09735.expected_secretKeyBitsUsed_eq_expectedCodeLength`
- `Papers.arxiv_2307_09735.pmfEntropyBase_le_expected_secretKeyBitsUsed`
- `Papers.arxiv_2307_09735.encryptWord_congr`
- `Papers.arxiv_2307_09735.encryptWord_eq_iff`
- `Papers.arxiv_2307_09735.xorStream`
- `Papers.arxiv_2307_09735.codeword_prefix_xorStream_encryptWord`
- `Papers.arxiv_2307_09735.prefix_xorStream_encryptWord_iff`
- `Papers.arxiv_2307_09735.take_xorStream_encryptWord_mem_range_iff`
- `Papers.arxiv_2307_09735.decryptWord`
- `Papers.arxiv_2307_09735.decryptWord_encryptWord_of_eq_on_prefix`
- `Papers.arxiv_2307_09735.decryptWord_encryptWord`
- `Papers.arxiv_2307_09735.decryptWord_encryptWord_maxCodeLength`
- `Papers.arxiv_2307_09735.unpaddedOTPEncrypt`
- `Papers.arxiv_2307_09735.unpaddedOTPCondPMF`
- `Papers.arxiv_2307_09735.unpaddedOTP_not_perfect_secrecy`

## Source correspondence

In `main.tex` (`arXiv:2307.09735v1`):
- Section 1, line 79 (unpadded compression + OTP length-leakage toy example):
  `unpaddedOTPEncrypt`, `unpaddedOTPEncrypt_def`, `unpaddedOTPEncrypt_length`,
  `unpaddedOTPCondPMF`, `unpaddedOTPCondPMF_def`, `unpaddedOTP_not_perfect_secrecy`.
- Section 1 lines 81–92, Section 2.2 lines 128–129, and Section 3 Equation `(\ref{sw})` & lines
  154–164: `encryptWord`, `encryptWord_def`, `encryptWord_apply`, `encryptWord_apply_of_lt`,
  `encryptWord_apply_of_le`, `range_encryptWord_message_eq_univ`, `range_encryptWord_eq_univ`,
  `secretKeyBitsUsed`, `secretKeyBitsUsed_def`, `secretKeyBitsUsed_apply`,
  `expected_secretKeyBitsUsed_eq_expectedCodeLength`,
  `pmfEntropyBase_le_expected_secretKeyBitsUsed`, `encryptWord_congr`, `encryptWord_eq_iff`,
  `xorStream`, `xorStream_def`, `xorStream_length`, `xorStream_getElem`,
  `codeword_prefix_xorStream_encryptWord`, `prefix_xorStream_encryptWord_iff`,
  `take_xorStream_encryptWord_mem_range_iff`, `decryptWord`, `decryptWord_def`,
  `decryptWord_encryptWord_of_eq_on_prefix`, `decryptWord_encryptWord`,
  `decryptWord_encryptWord_maxCodeLength`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_09735

open InformationTheory
open scoped BigOperators ENNReal

/-! ### 1. The $C\&R$ Encryption Map $E(m, k, r)$ and Secret-Key Consumption -/

section Encryption

variable {M : Type*}

/-- The $C\&R$ encryption map $E(m, k, r)$: given a data compressor `φ : M → List Bool`, block
length `l : ℕ`, message `m : M`, secret key `k : Fin l → Bool`, and random bit vector
`r : Fin l → Bool`, the `i`-th bit of the encrypted word is `(φ m)[i] ^^ k i` for
`i < (φ m).length` and `r i` for `(φ m).length ≤ i < l`. -/
def encryptWord (φ : M → List Bool) (l : ℕ) (m : M) (k r : Fin l → Bool) : Fin l → Bool :=
  fun i ↦ if h : i.1 < (φ m).length then (φ m)[i.1] ^^ k i else r i

/-- Definitional unfolding of `encryptWord`. -/
lemma encryptWord_def (φ : M → List Bool) (l : ℕ) (m : M) (k r : Fin l → Bool) :
    encryptWord φ l m k r =
      fun i ↦ if h : i.1 < (φ m).length then (φ m)[i.1] ^^ k i else r i := by
  funext i; rw [encryptWord]

/-- Coordinatewise evaluation of `encryptWord`. -/
@[simp, grind =]
lemma encryptWord_apply (φ : M → List Bool) (l : ℕ) (m : M) (k r : Fin l → Bool) (i : Fin l) :
    encryptWord φ l m k r i =
      if h : i.1 < (φ m).length then (φ m)[i.1] ^^ k i else r i := by
  rw [encryptWord_def]

/-- On coordinates `i < (φ m).length`, `encryptWord` encrypts `(φ m)[i]` with key bit `k i`. -/
lemma encryptWord_apply_of_lt (φ : M → List Bool) {l : ℕ} (m : M) (k r : Fin l → Bool)
    {i : Fin l} (hi : i.1 < (φ m).length) :
    encryptWord φ l m k r i = ((φ m)[i.1] ^^ k i) := by
  simp [encryptWord_apply, hi]

/-- On padding coordinates `(φ m).length ≤ i`, `encryptWord` outputs the random bit `r i`. -/
lemma encryptWord_apply_of_le (φ : M → List Bool) {l : ℕ} (m : M) (k r : Fin l → Bool)
    {i : Fin l} (hi : (φ m).length ≤ i.1) :
    encryptWord φ l m k r i = r i := by
  have hnot : ¬ i.1 < (φ m).length := not_lt.mpr hi
  simp [encryptWord_apply, hnot]

/-- Number of secret-key bits consumed when encrypting message `m` under compressor `φ`, equal to
the codeword length $s = |\phi(m)|$. -/
def secretKeyBitsUsed (φ : M → List Bool) (m : M) : ℕ :=
  (φ m).length

/-- Definitional unfolding of `secretKeyBitsUsed`. -/
lemma secretKeyBitsUsed_def (φ : M → List Bool) :
    secretKeyBitsUsed φ = fun m ↦ (φ m).length := by
  funext m; rw [secretKeyBitsUsed]

/-- Pointwise evaluation of `secretKeyBitsUsed`. -/
@[simp, grind =]
lemma secretKeyBitsUsed_apply (φ : M → List Bool) (m : M) :
    secretKeyBitsUsed φ m = (φ m).length := by
  rw [secretKeyBitsUsed]

/-- The expected length of the secret key consumed by the $C\&R$ cipher equals the expected
codeword length of the compressor `φ`. -/
theorem expected_secretKeyBitsUsed_eq_expectedCodeLength [Fintype M] (p : PMF M)
    (φ : M → List Bool) :
    expectedCodeLength p (secretKeyBitsUsed φ) = expectedCodeLength p (fun m ↦ (φ m).length) := by
  rw [secretKeyBitsUsed_def]

/-- For any injective prefix-free binary compressor `φ`, the binary Shannon entropy $H_2(p)$ is a
lower bound on the expected secret-key length consumed by the $C\&R$ cipher. -/
theorem pmfEntropyBase_le_expected_secretKeyBitsUsed [Fintype M] (p : PMF M)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (secretKeyBitsUsed φ) := by
  rw [expected_secretKeyBitsUsed_eq_expectedCodeLength]
  exact pmfEntropyBase_two_le_expectedCodeLength p hφ

/-- `encryptWord φ l m k r` depends only on the first `(φ m).length` secret-key bits of `k` and the
remaining `l - (φ m).length` random bits of `r`. -/
theorem encryptWord_congr (φ : M → List Bool) (l : ℕ) (m : M) {k₁ k₂ r₁ r₂ : Fin l → Bool}
    (hk : ∀ i : Fin l, i.1 < (φ m).length → k₁ i = k₂ i)
    (hr : ∀ i : Fin l, (φ m).length ≤ i.1 → r₁ i = r₂ i) :
    encryptWord φ l m k₁ r₁ = encryptWord φ l m k₂ r₂ := by
  ext i
  by_cases hi : i.1 < (φ m).length
  · rw [encryptWord_apply_of_lt φ m k₁ r₁ hi, encryptWord_apply_of_lt φ m k₂ r₂ hi, hk i hi]
  · have hle : (φ m).length ≤ i.1 := not_lt.mp hi
    rw [encryptWord_apply_of_le φ m k₁ r₁ hle, encryptWord_apply_of_le φ m k₂ r₂ hle, hr i hle]

/-- Coordinatewise inversion of `encryptWord`: $E(m, k, r) = e$ holds if and only if
$k_i = x_i \oplus e_i$ for all $i < |\phi(m)|$ and $r_j = e_j$ for all $j \ge |\phi(m)|$. -/
theorem encryptWord_eq_iff (φ : M → List Bool) (l : ℕ) (m : M) (k r e : Fin l → Bool) :
    encryptWord φ l m k r = e ↔
      (∀ i : Fin l, (hi : i.1 < (φ m).length) → k i = ((φ m)[i.1] ^^ e i)) ∧
        (∀ j : Fin l, (φ m).length ≤ j.1 → r j = e j) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hi_eq := congrFun h i
      rw [encryptWord_apply_of_lt φ m k r hi] at hi_eq
      rw [← hi_eq]
      cases (φ m)[i.1] <;> cases k i <;> rfl
    · have hj_eq := congrFun h j
      rwa [encryptWord_apply_of_le φ m k r hj] at hj_eq
  · rintro ⟨hk, hr⟩
    ext i
    by_cases hi : i.1 < (φ m).length
    · rw [encryptWord_apply_of_lt φ m k r hi, hk i hi]
      cases (φ m)[i.1] <;> cases e i <;> rfl
    · rw [encryptWord_apply_of_le φ m k r (not_lt.mp hi), hr i (not_lt.mp hi)]

/-- For any fixed message `m : M`, every $l$-bit word `e : Fin l → Bool` arises as
`encryptWord φ l m k r` for suitable `k, r : Fin l → Bool`. -/
theorem range_encryptWord_message_eq_univ (φ : M → List Bool) (l : ℕ) (m : M) :
    Set.range (fun kr : (Fin l → Bool) × (Fin l → Bool) ↦ encryptWord φ l m kr.1 kr.2) =
      Set.univ := by
  ext e
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨(fun i ↦ if hi : i.1 < (φ m).length then (φ m)[i.1] ^^ e i else false, e), ?_⟩
  rw [encryptWord_eq_iff]
  exact ⟨fun i hi ↦ by simp [hi], fun _ _ ↦ rfl⟩

/-- On any nonempty message space `M`, the set $E$ of all possible encrypted words produced by
Equation `(\ref{sw})` is the entire $l$-bit space `Set.univ : Set (Fin l → Bool)`. -/
theorem range_encryptWord_eq_univ [Nonempty M] (φ : M → List Bool) (l : ℕ) :
    Set.range (fun mkr : M × (Fin l → Bool) × (Fin l → Bool) ↦
      encryptWord φ l mkr.1 mkr.2.1 mkr.2.2) = Set.univ := by
  ext e
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨m⟩ := ‹Nonempty M›
  have he : e ∈ Set.range (fun kr : (Fin l → Bool) × (Fin l → Bool) ↦
      encryptWord φ l m kr.1 kr.2) := by
    rw [range_encryptWord_message_eq_univ]
    trivial
  obtain ⟨⟨k, r⟩, hkr⟩ := he
  exact ⟨(m, k, r), hkr⟩

end Encryption

/-! ### 2. Bob's Prefix-Stopping Decryption Algorithm -/

section Decryption

variable {M : Type*}

/-- The candidate bit stream $x_1 \dots x_l$ computed by Bob by XORing the received $l$-bit word
$e$ with the secret key $k$: $x_i = e_i \oplus k_i$. -/
def xorStream {l : ℕ} (e k : Fin l → Bool) : List Bool :=
  List.ofFn fun i : Fin l ↦ e i ^^ k i

/-- Definitional unfolding of `xorStream`. -/
lemma xorStream_def {l : ℕ} (e k : Fin l → Bool) :
    xorStream e k = List.ofFn fun i : Fin l ↦ e i ^^ k i := by
  rw [xorStream]

/-- The length of `xorStream e k` is `l`. -/
@[simp, grind =]
lemma xorStream_length {l : ℕ} (e k : Fin l → Bool) :
    (xorStream e k).length = l := by
  simp [xorStream_def]

/-- Indexing into `xorStream e k` at position `i < l` yields `e i ^^ k i`. -/
@[simp, grind =]
lemma xorStream_getElem {l : ℕ} (e k : Fin l → Bool) (i : ℕ) (hi : i < (xorStream e k).length) :
    (xorStream e k)[i] =
      (e ⟨i, by simpa [xorStream_length] using hi⟩ ^^
        k ⟨i, by simpa [xorStream_length] using hi⟩) := by
  simp [xorStream_def]

/-- Whenever `(φ m).length ≤ l` and `k₂` agrees with `k₁` on the first `(φ m).length` secret-key
bits, the compressed codeword `φ m` is a prefix of Bob's decrypted bit stream
`xorStream (encryptWord φ l m k₁ r) k₂`. -/
theorem codeword_prefix_xorStream_encryptWord_of_eq_on_prefix (φ : M → List Bool) {l : ℕ} {m : M}
    (hlen : (φ m).length ≤ l) {k₁ k₂ : Fin l → Bool}
    (hk : ∀ i : Fin l, i.1 < (φ m).length → k₁ i = k₂ i) (r : Fin l → Bool) :
    φ m <+: xorStream (encryptWord φ l m k₁ r) k₂ := by
  have htake : φ m = (xorStream (encryptWord φ l m k₁ r) k₂).take (φ m).length := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hil : i < l := hi₁.trans_le hlen
    rw [List.getElem_take, xorStream_getElem]
    have hlt : (⟨i, hil⟩ : Fin l).1 < (φ m).length := hi₁
    rw [encryptWord_apply_of_lt φ m k₁ r hlt, hk ⟨i, hil⟩ hlt]
    cases (φ m)[i] <;> cases k₂ ⟨i, hil⟩ <;> rfl
  rw [htake]
  exact List.take_prefix (φ m).length (xorStream (encryptWord φ l m k₁ r) k₂)

/-- Whenever `(φ m).length ≤ l`, the compressed codeword `φ m` is a prefix of Bob's decrypted
bit stream `xorStream (encryptWord φ l m k r) k`. -/
theorem codeword_prefix_xorStream_encryptWord (φ : M → List Bool) {l : ℕ} {m : M}
    (hlen : (φ m).length ≤ l) (k r : Fin l → Bool) :
    φ m <+: xorStream (encryptWord φ l m k r) k :=
  codeword_prefix_xorStream_encryptWord_of_eq_on_prefix φ hlen (fun _ _ ↦ rfl) r

/-- Uniqueness of the prefix codeword during Bob's decoding: if `IsPrefixFreeCode φ`,
`(φ m).length ≤ l`, and `k₂` agrees with `k₁` on the first `(φ m).length` bits, then `φ m'` is
a prefix of `xorStream (encryptWord φ l m k₁ r) k₂` if and only if `m' = m`. -/
theorem prefix_xorStream_encryptWord_of_eq_on_prefix_iff {φ : M → List Bool}
    (hφ : IsPrefixFreeCode φ) {l : ℕ} {m m' : M} (hlen : (φ m).length ≤ l) {k₁ k₂ : Fin l → Bool}
    (hk : ∀ i : Fin l, i.1 < (φ m).length → k₁ i = k₂ i) (r : Fin l → Bool) :
    φ m' <+: xorStream (encryptWord φ l m k₁ r) k₂ ↔ m' = m := by
  refine ⟨fun hpref ↦ ?_,
    fun h ↦ h ▸ codeword_prefix_xorStream_encryptWord_of_eq_on_prefix φ hlen hk r⟩
  have hm : φ m <+: xorStream (encryptWord φ l m k₁ r) k₂ :=
    codeword_prefix_xorStream_encryptWord_of_eq_on_prefix φ hlen hk r
  rcases le_total (φ m').length (φ m).length with hle | hle
  · exact isPrefixFreeCode_iff_forall_prefix.mp hφ m' m
      (List.prefix_of_prefix_length_le hpref hm hle)
  · exact (isPrefixFreeCode_iff_forall_prefix.mp hφ m m'
      (List.prefix_of_prefix_length_le hm hpref hle)).symm

/-- Uniqueness of the prefix codeword during Bob's decoding: if `IsPrefixFreeCode φ` and
`(φ m).length ≤ l`, then `φ m'` is a prefix of `xorStream (encryptWord φ l m k r) k` if and only
if `m' = m`. -/
theorem prefix_xorStream_encryptWord_iff {φ : M → List Bool} (hφ : IsPrefixFreeCode φ)
    {l : ℕ} {m m' : M} (hlen : (φ m).length ≤ l) (k r : Fin l → Bool) :
    φ m' <+: xorStream (encryptWord φ l m k r) k ↔ m' = m :=
  prefix_xorStream_encryptWord_of_eq_on_prefix_iff hφ hlen (fun _ _ ↦ rfl) r

/-- Bob's exact sequential stopping condition: as Bob XORs bits $1, \dots, t$ ($t \le l$) of the
received ciphertext with $k$, the $t$-bit prefix lies in the codeword set $\{\phi(m') : m' \in M\}$
if and only if $t = |\phi(m)|$ (at which step the prefix equals $\phi(m)$). -/
theorem take_xorStream_encryptWord_mem_range_iff {φ : M → List Bool} (hφ : IsPrefixFreeCode φ)
    {l : ℕ} {m : M} (hlen : (φ m).length ≤ l) (k r : Fin l → Bool) {t : ℕ} (ht : t ≤ l) :
    (xorStream (encryptWord φ l m k r) k).take t ∈ Set.range φ ↔ t = (φ m).length := by
  constructor
  · rintro ⟨m', hm'⟩
    have hpref : φ m' <+: xorStream (encryptWord φ l m k r) k :=
      hm' ▸ List.take_prefix t (xorStream (encryptWord φ l m k r) k)
    have hm'eq : m' = m := (prefix_xorStream_encryptWord_iff hφ hlen k r).mp hpref
    subst hm'eq
    have hlen_eq := congrArg List.length hm'
    simp [ht] at hlen_eq
    exact hlen_eq.symm
  · rintro rfl
    refine ⟨m, ?_⟩
    have hpref := codeword_prefix_xorStream_encryptWord φ hlen k r
    rcases hpref with ⟨tail, htail⟩
    rw [← htail, List.take_left]

/-- Bob's prefix-stopping decryption function: given received word `e` and secret key `k`, returns
`some m` for the unique message `m` whose codeword `φ m` is a prefix of `xorStream e k` (or `none`
if no such codeword exists). -/
def decryptWord (φ : M → List Bool) {l : ℕ} (e k : Fin l → Bool) : Option M := by
  classical
  exact if h : ∃ m : M, φ m <+: xorStream e k then some h.choose else none

/-- Definitional unfolding of `decryptWord`. -/
lemma decryptWord_def (φ : M → List Bool) {l : ℕ} (e k : Fin l → Bool) :
    decryptWord φ e k =
      by classical exact if h : ∃ m : M, φ m <+: xorStream e k then some h.choose else none := by
  rw [decryptWord]

/-- Decryption correctness using only the first `(φ m).length` secret-key bits: Bob recovers
`some m` from `encryptWord φ l m k₁ r` using any key `k₂` that agrees with `k₁` on indices
`i < (φ m).length`, confirming that bits `(φ m).length ≤ i < l` of the secret key are never
consumed by either Alice or Bob. -/
theorem decryptWord_encryptWord_of_eq_on_prefix {φ : M → List Bool} (hφ : IsPrefixFreeCode φ)
    {l : ℕ} {m : M} (hlen : (φ m).length ≤ l) {k₁ k₂ : Fin l → Bool}
    (hk : ∀ i : Fin l, i.1 < (φ m).length → k₁ i = k₂ i) (r : Fin l → Bool) :
    decryptWord φ (encryptWord φ l m k₁ r) k₂ = some m := by
  classical
  have hex : ∃ m' : M, φ m' <+: xorStream (encryptWord φ l m k₁ r) k₂ :=
    ⟨m, codeword_prefix_xorStream_encryptWord_of_eq_on_prefix φ hlen hk r⟩
  rw [decryptWord_def, dite_eq_left hex, Option.some.injEq]
  exact (prefix_xorStream_encryptWord_of_eq_on_prefix_iff hφ hlen hk r).mp hex.choose_spec

/-- Deterministic decryption correctness of the $C\&R$ cipher: for any injective prefix-free code
`φ` and any message `m` with `(φ m).length ≤ l`, Bob's prefix-stopping decoder recovers `some m`
for all secret keys `k` and random padding vectors `r`. -/
theorem decryptWord_encryptWord {φ : M → List Bool} (hφ : IsPrefixFreeCode φ)
    {l : ℕ} {m : M} (hlen : (φ m).length ≤ l) (k r : Fin l → Bool) :
    decryptWord φ (encryptWord φ l m k r) k = some m :=
  decryptWord_encryptWord_of_eq_on_prefix hφ hlen (fun _ _ ↦ rfl) r

/-- At the canonical block length $l = \max_{u \in M} |\phi(u)|$ (`maxCodeLength φ`), Bob's
prefix-stopping decoder recovers `some m` for every message `m : M`, secret key `k`, and random
padding vector `r`. -/
theorem decryptWord_encryptWord_maxCodeLength [Fintype M] {φ : M → List Bool}
    (hφ : IsPrefixFreeCode φ) (m : M) (k r : Fin (maxCodeLength φ) → Bool) :
    decryptWord φ (encryptWord φ (maxCodeLength φ) m k r) k = some m :=
  decryptWord_encryptWord hφ (length_le_maxCodeLength φ m) k r

end Decryption

/-! ### 3. Section 1 Toy Example: Compression Before OTP Without Randomisation Leaks Information -/

section UnpaddedOTPLeakage

variable {M : Type*}

/-- Naive compression-before-OTP encryption without randomisation padding (Section 1, line 79):
encrypts `φ m` with a variable-length one-time pad `k : Fin (φ m).length → Bool`, outputting a
ciphertext word of length `(φ m).length`. -/
def unpaddedOTPEncrypt (φ : M → List Bool) (m : M) (k : Fin (φ m).length → Bool) : List Bool :=
  List.ofFn fun i : Fin (φ m).length ↦ (φ m)[i.1] ^^ k i

/-- Definitional unfolding of `unpaddedOTPEncrypt`. -/
lemma unpaddedOTPEncrypt_def (φ : M → List Bool) (m : M) (k : Fin (φ m).length → Bool) :
    unpaddedOTPEncrypt φ m k = List.ofFn fun i : Fin (φ m).length ↦ (φ m)[i.1] ^^ k i := by
  rw [unpaddedOTPEncrypt]

/-- The unpadded ciphertext `unpaddedOTPEncrypt φ m k` always has length `(φ m).length`. -/
@[simp, grind =]
lemma unpaddedOTPEncrypt_length (φ : M → List Bool) (m : M) (k : Fin (φ m).length → Bool) :
    (unpaddedOTPEncrypt φ m k).length = (φ m).length := by
  simp [unpaddedOTPEncrypt_def]

/-- Conditional ciphertext distribution of the naive unpadded compression-then-OTP cipher given
message `m`, under a uniformly random key of length `(φ m).length`. -/
def unpaddedOTPCondPMF (φ : M → List Bool) (m : M) : PMF (List Bool) :=
  (PMF.uniformFintype (Fin (φ m).length → Bool)).map (unpaddedOTPEncrypt φ m)

/-- Definitional unfolding of `unpaddedOTPCondPMF`. -/
lemma unpaddedOTPCondPMF_def (φ : M → List Bool) (m : M) :
    unpaddedOTPCondPMF φ m =
      (PMF.uniformFintype (Fin (φ m).length → Bool)).map (unpaddedOTPEncrypt φ m) := by
  rw [unpaddedOTPCondPMF]

/-- **Failure of perfect secrecy without randomisation padding** (Section 1, line 79): if two
positive-probability messages `m₁, m₂` have distinct compressed codeword lengths
`(φ m₁).length ≠ (φ m₂).length`, then observing `y = φ m₁` (which has positive marginal
probability) rules out `m₂` completely (`P(m₂ | y) = 0 ≠ P(m₂)`), violating perfect secrecy. -/
theorem unpaddedOTP_not_perfect_secrecy (p : PMF M) (φ : M → List Bool) {m₁ m₂ : M}
    (hm₁ : p m₁ ≠ 0) (hm₂ : p m₂ ≠ 0) (hlen : (φ m₁).length ≠ (φ m₂).length) :
    let joint : PMF (M × List Bool) := channelJointPMF p (unpaddedOTPCondPMF φ)
    ∃ (y : List Bool) (hy : joint.map Prod.snd y ≠ 0),
      ((joint.fiberCond Prod.snd y hy).map Prod.fst) m₂ = 0 ∧
        ((joint.fiberCond Prod.snd y hy).map Prod.fst) m₂ ≠ p m₂ := by
  classical
  intro joint
  have hzero_k : unpaddedOTPEncrypt φ m₁ (fun _ ↦ false) = φ m₁ := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [unpaddedOTPEncrypt]
  have hcond_pos : unpaddedOTPCondPMF φ m₁ (φ m₁) ≠ 0 := by
    rw [unpaddedOTPCondPMF_def, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    refine ⟨fun _ ↦ false, ?_, hzero_k⟩
    rw [PMF.support_uniformFintype]
    trivial
  have hy : joint.map Prod.snd (φ m₁) ≠ 0 := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
    refine ⟨(m₁, φ m₁), ?_, rfl⟩
    rw [PMF.mem_support_iff]
    change channelJointPMF p (unpaddedOTPCondPMF φ) (m₁, φ m₁) ≠ 0
    rw [channelJointPMF_apply]
    exact mul_ne_zero hm₁ hcond_pos
  have hcond_zero : unpaddedOTPCondPMF φ m₂ (φ m₁) = 0 := by
    rw [unpaddedOTPCondPMF_def, PMF.map_apply]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    have hne : φ m₁ ≠ unpaddedOTPEncrypt φ m₂ k := fun heq ↦
      hlen (by simpa using congrArg List.length heq)
    exact ite_eq_right hne
  have hjoint_zero : joint (m₂, φ m₁) = 0 := by
    change channelJointPMF p (unpaddedOTPCondPMF φ) (m₂, φ m₁) = 0
    rw [channelJointPMF_apply, hcond_zero, mul_zero]
  have hpost_zero : ((joint.fiberCond Prod.snd (φ m₁) hy).map Prod.fst) m₂ = 0 := by
    rw [PMF.map_apply, tsum_eq_single (m₂, φ m₁)]
    · rw [ite_eq_left rfl, PMF.fiberCond_apply, Set.indicator_of_mem (by simp), hjoint_zero,
        zero_mul]
    · intro x hx
      by_cases hm : m₂ = x.1
      · have he : x.2 ≠ φ m₁ := fun he ↦ hx (Prod.ext hm.symm he)
        rw [ite_eq_left hm, PMF.fiberCond_apply,
          Set.indicator_of_notMem (by simp [Set.mem_preimage, he]), zero_mul]
      · exact ite_eq_right hm
  exact ⟨φ m₁, hy, hpost_zero, by rw [hpost_zero]; exact hm₂.symm⟩

end UnpaddedOTPLeakage

end Papers.arxiv_2307_09735

end
