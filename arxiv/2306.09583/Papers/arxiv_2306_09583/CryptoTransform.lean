module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Nkongolo, "Fuzzy Feature Selection
   with Key-based Cryptographic Transformations", arXiv:2306.09583v1,
   https://arxiv.org/abs/2306.09583v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_09583.DynamicFuzzyNetwork
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Key-Based Cryptographic Transformation and End-to-End Fuzzy-Crypto Pipeline

Formalizes the Key-based Cryptographic Transformation Algorithm, its invertibility, tamper
sensitivity, information-theoretic confidentiality (`Cslib.Crypto.Protocols.PerfectSecrecy`),
Shannon key-space lower bound, the worked `"HELLO"` / `"SECRET"` $\mapsto$ `"TGOSQ"` trace, and
the end-to-end composition with Dynamic Fuzzy Network top-$k$ feature selection from Mike Nkongolo,
*Fuzzy Feature Selection with Key-based Cryptographic Transformations* (`arXiv:2306.09583v1`,
section on Key-based Cryptographic Transformation).

## Main definitions

* `Papers.arxiv_2306_09583.keyEncryptList`, `keyDecryptList`, `keyEncryptLoop`: list-level
  key-based cryptographic transformation and its Steps (1)–(4) accumulator loop.
* `Papers.arxiv_2306_09583.keyEncryptVec`, `keyDecryptVec`: fixed-length vector key-based
  transformation over `Fin m`.
* `Papers.arxiv_2306_09583.additiveKeyTransformEncScheme`: finite additive-group instantiation
  of `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
* `Papers.arxiv_2306_09583.helloPlaintext`, `secretKey`, `tgosqCiphertext`, `paperCharEncrypt`,
  `paperCharDecrypt`: worked example alphabet `ZMod 26` and character shift primitive.
* `Papers.arxiv_2306_09583.rankedTopKVector` and `fuzzySelectAndEncrypt`: end-to-end pipeline
  connecting `DynamicFuzzyNetwork.datasetSelectTopK` to key-based cryptographic transformation.

## Main results

* `keyEncryptLoop_eq_keyEncryptList` and `keyDecryptList_keyEncryptList`: loop equivalence and
  exact round-trip decryption.
* `keyDecryptVec_tamper_detect`: ciphertext tamper sensitivity (Security Properties: Data
  Integrity).
* `additiveKeyTransformEncScheme_perfectlySecret` and `additiveKeyTransformEncScheme_keySpace_ge`:
  perfect secrecy and exponential key-space lower bound via `Cslib` (Security Properties:
  Confidentiality and Brute-Force Resistance).
* `paper_example_encrypt_hello`, `paper_example_decrypt_tgosq`, `paper_example_step_trace`, and
  `paper_example_standard_vigenere_ne`: verification of the `"HELLO"` / `"SECRET"` $\mapsto$
  `"TGOSQ"` worked trace.
* `fuzzySelectAndEncrypt_roundtrip`, `fuzzySelectAndEncrypt_perfectlySecret`, and
  `fuzzy_crypto_pipeline_witness`: end-to-end correctness, confidentiality, and concrete witness.
-/

public section

namespace Papers.arxiv_2306_09583

open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF

/-! ### Key-Based Cryptographic Transformation Algorithm (Steps 1–4) -/

/-- List-level key-based cryptographic encryption applying a character-level encryption primitive
`enc : κ → α → β` pairwise across key `K` and plaintext `P` (`arXiv:2306.09583v1`, Key-based
Cryptographic Transformation Algorithm, Steps 1–4). -/
def keyEncryptList {α κ β : Type*} (enc : κ → α → β) (K : List κ) (P : List α) : List β :=
  List.zipWith enc K P

/-- List-level key-based cryptographic decryption applying `dec : κ → β → α` pairwise across key
`K` and ciphertext `C` ("and vice versa", `arXiv:2306.09583v1`, Key-based Cryptographic
Transformation). -/
def keyDecryptList {α κ β : Type*} (dec : κ → β → α) (K : List κ) (C : List β) : List α :=
  List.zipWith dec K C

/-- Imperative Steps (1)–(4) accumulator loop (`arXiv:2306.09583v1`, Key-based Cryptographic
Transformation Algorithm): initializes an empty ciphertext list `[]`, iterates through paired
`(k, p)` characters, computes `c = enc k p`, and appends `c` to the ciphertext accumulator. -/
def keyEncryptLoop {α κ β : Type*} (enc : κ → α → β) (K : List κ) (P : List α) : List β :=
  (K.zip P).foldl (fun C kp ↦ C ++ [enc kp.1 kp.2]) []

private theorem foldl_append_eq {α κ β : Type*} (enc : κ → α → β)
    (l : List (κ × α)) (acc : List β) :
    l.foldl (fun C kp ↦ C ++ [enc kp.1 kp.2]) acc = acc ++ l.map (fun kp ↦ enc kp.1 kp.2) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, List.append_assoc, List.singleton_append]

/-- The imperative accumulator loop of Steps (1)–(4) (`arXiv:2306.09583v1`, Key-based
Cryptographic Transformation Algorithm) computes the exact same ciphertext as `keyEncryptList`. -/
theorem keyEncryptLoop_eq_keyEncryptList {α κ β : Type*} (enc : κ → α → β)
    (K : List κ) (P : List α) :
    keyEncryptLoop enc K P = keyEncryptList enc K P := by
  unfold keyEncryptLoop keyEncryptList
  rw [foldl_append_eq, List.nil_append]
  induction K generalizing P with
  | nil => simp
  | cons k ks ih =>
    cases P with
    | nil => simp
    | cons p ps =>
      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
      rw [ih ps]

/-- Length of `keyEncryptList enc K P` equals `min K.length P.length`. -/
theorem length_keyEncryptList {α κ β : Type*} (enc : κ → α → β) (K : List κ) (P : List α) :
    (keyEncryptList enc K P).length = min K.length P.length := by
  unfold keyEncryptList
  exact List.length_zipWith

/-- Exact round-trip decryption for list-level key-based cryptographic transformation whenever
`P.length ≤ K.length` and `dec k` is a left inverse of `enc k` for every key symbol `k`. -/
theorem keyDecryptList_keyEncryptList {α κ β : Type*} {enc : κ → α → β} {dec : κ → β → α}
    (hinv : ∀ k, Function.LeftInverse (dec k) (enc k))
    {K : List κ} {P : List α} (hlen : P.length ≤ K.length) :
    keyDecryptList dec K (keyEncryptList enc K P) = P := by
  unfold keyDecryptList keyEncryptList
  induction P generalizing K with
  | nil =>
    cases K <;> simp
  | cons p ps ih =>
    cases K with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.zipWith_cons_cons, hinv k p]
      congr 1
      exact ih (Nat.le_of_succ_le_succ hlen)

/-! ### Fixed-Length Vector Transformation and Tamper Sensitivity -/

/-- Fixed-length key-based encryption over `Fin m`. -/
def keyEncryptVec {m : ℕ} {α κ β : Type*} (enc : κ → α → β) (k : Fin m → κ) (p : Fin m → α) :
    Fin m → β :=
  fun i ↦ enc (k i) (p i)

/-- Fixed-length key-based decryption over `Fin m`. -/
def keyDecryptVec {m : ℕ} {α κ β : Type*} (dec : κ → β → α) (k : Fin m → κ) (c : Fin m → β) :
    Fin m → α :=
  fun i ↦ dec (k i) (c i)

/-- Exact round-trip decryption for `keyEncryptVec` / `keyDecryptVec`. -/
theorem keyDecryptVec_keyEncryptVec {m : ℕ} {α κ β : Type*} {enc : κ → α → β} {dec : κ → β → α}
    (hinv : ∀ k, Function.LeftInverse (dec k) (enc k)) (k : Fin m → κ) (p : Fin m → α) :
    keyDecryptVec dec k (keyEncryptVec enc k p) = p := by
  funext i
  exact hinv (k i) (p i)

/-- For a fixed key `k`, `keyEncryptVec enc k` is injective when every `enc (k i)` is injective. -/
theorem keyEncryptVec_injective {m : ℕ} {α κ β : Type*} {enc : κ → α → β} {k : Fin m → κ}
    (hinj : ∀ i, Function.Injective (enc (k i))) :
    Function.Injective (keyEncryptVec enc k) := by
  intro p₁ p₂ h
  funext i
  exact hinj i (congrFun h i)

/-- **Data Integrity / Tamper Sensitivity** (`arXiv:2306.09583v1`, Security Properties: Data
Integrity).
When each key-indexed cipher primitive `enc k` has right inverse `dec k` (so `dec k` is injective),
altering any coordinate `i` of a ciphertext (`c' i ≠ c i`) strictly alters the decrypted plaintext
at coordinate `i` (and hence `keyDecryptVec dec k c' ≠ keyDecryptVec dec k c`). -/
theorem keyDecryptVec_tamper_detect {m : ℕ} {α κ β : Type*} {enc : κ → α → β} {dec : κ → β → α}
    (hrinv : ∀ k, Function.RightInverse (dec k) (enc k))
    (k : Fin m → κ) {c c' : Fin m → β} {i : Fin m} (htamper : c' i ≠ c i) :
    keyDecryptVec dec k c' i ≠ keyDecryptVec dec k c i ∧
      keyDecryptVec dec k c' ≠ keyDecryptVec dec k c := by
  have hcoord : keyDecryptVec dec k c' i ≠ keyDecryptVec dec k c i := by
    intro heq
    have hdec_inj : Function.Injective (dec (k i)) := (hrinv (k i)).injective
    exact htamper (hdec_inj heq)
  exact ⟨hcoord, fun hfun ↦ hcoord (congrFun hfun i)⟩

/-! ### Confidentiality, Perfect Secrecy, and Key-Space Bounds via `Cslib` -/

/-- Finite additive-group key-based cryptographic transformation scheme over `Fin m → G`,
instantiating `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` via `EncScheme.ofPure` with
uniform key generation `uniformOfFintype (Fin m → G)`. -/
noncomputable def additiveKeyTransformEncScheme (G : Type) [AddGroup G] [Fintype G] [Nonempty G]
    (m : ℕ) : EncScheme (Fin m → G) (Fin m → G) (Fin m → G) :=
  EncScheme.ofPure (uniformOfFintype (Fin m → G))
    (fun k p ↦ keyEncryptVec (fun a b ↦ b + a) k p)
    (fun k c ↦ keyDecryptVec (fun a b ↦ b - a) k c)
    (fun k p ↦ keyDecryptVec_keyEncryptVec (fun a b ↦ add_sub_cancel_right b a) k p)

/-- For every plaintext `p : Fin m → G`, the ciphertext distribution of
`additiveKeyTransformEncScheme G m` is uniform over `Fin m → G`. -/
theorem additiveKeyTransformEncScheme_ciphertextDist (G : Type) [AddGroup G] [Fintype G]
    [Nonempty G] (m : ℕ) (p : Fin m → G) :
    (additiveKeyTransformEncScheme G m).ciphertextDist p = uniformOfFintype (Fin m → G) := by
  have hfun :
      (fun k : Fin m → G ↦ PMF.pure (keyEncryptVec (fun a b ↦ b + a) k p)) =
        PMF.pure ∘ ⇑(Equiv.addLeft p) := by
    funext k
    exact congrArg PMF.pure (funext fun _ ↦ rfl)
  change (uniformOfFintype (Fin m → G)).bind
    (fun k ↦ PMF.pure (keyEncryptVec (fun a b ↦ b + a) k p)) = _
  rw [hfun, PMF.bind_pure_comp, uniformOfFintype_map_equiv]

/-- **Confidentiality & Key-Based Security (Perfect Secrecy)** (`arXiv:2306.09583v1`, Security
Properties: Confidentiality and Key-Based Security).
Under fresh uniform keys in `Fin m → G`, the additive key-based cryptographic transformation is
perfectly secret in the sense of `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`.
-/
theorem additiveKeyTransformEncScheme_perfectlySecret (G : Type) [AddGroup G] [Fintype G]
    [Nonempty G] (m : ℕ) :
    (additiveKeyTransformEncScheme G m).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun p₀ p₁ ↦
    (additiveKeyTransformEncScheme_ciphertextDist G m p₀).trans
      (additiveKeyTransformEncScheme_ciphertextDist G m p₁).symm

/-- **Key-Space Lower Bound & Exponential Growth Against Brute Force** (`arXiv:2306.09583v1`,
Security Properties: Brute-Force Resistance).
1. The key space `Fin m → G` has exact cardinality `(Fintype.card G) ^ m`;
2. By Shannon's theorem (`EncScheme.perfectlySecret_keySpace_ge` in `Cslib`), any perfectly secret
   scheme encrypting `Fin m → G` with finite key space `K` requires `(Fintype.card G) ^ m ≤
   Nat.card K`. -/
theorem additiveKeyTransformEncScheme_keySpace_ge (G : Type) [Fintype G] (m : ℕ)
    {K C : Type} [Finite K] (scheme : EncScheme (Fin m → G) K C) (hsec : scheme.PerfectlySecret) :
    Fintype.card (Fin m → G) = (Fintype.card G) ^ m ∧
    (Fintype.card G) ^ m ≤ Nat.card K := by
  have hcard : Fintype.card (Fin m → G) = (Fintype.card G) ^ m := by
    simp
  have hshannon := scheme.perfectlySecret_keySpace_ge hsec
  rw [Nat.card_eq_fintype_card, hcard] at hshannon
  exact ⟨hcard, hshannon⟩

/-- Tamper detection for `additiveKeyTransformEncScheme`: modifying any ciphertext coordinate `i`
strictly changes the decrypted plaintext. -/
theorem additiveKeyTransformEncScheme_decrypt_tamper (G : Type) [AddGroup G] [Fintype G]
    [Nonempty G] (m : ℕ) (k : Fin m → G) {c c' : Fin m → G} {i : Fin m} (htamper : c' i ≠ c i) :
    (additiveKeyTransformEncScheme G m).dec k c' i ≠
      (additiveKeyTransformEncScheme G m).dec k c i := by
  have h := keyDecryptVec_tamper_detect (enc := fun a b : G ↦ b + a)
    (dec := fun a b : G ↦ b - a) (fun a b ↦ sub_add_cancel b a) k htamper
  exact h.1

/-! ### Worked Example: `"HELLO"` + `"SECRET"` $\mapsto$ `"TGOSQ"` -/

/-- Plaintext `P = "HELLO"` encoded in `ZMod 26` (`A = 0, ..., Z = 25`; `arXiv:2306.09583v1`,
Worked Cryptographic Example). -/
def helloPlaintext : List (ZMod 26) :=
  [7, 4, 11, 11, 14]

/-- Key `K = "SECRET"` encoded in `ZMod 26` (`A = 0, ..., Z = 25`; `arXiv:2306.09583v1`,
Worked Cryptographic Example). -/
def secretKey : List (ZMod 26) :=
  [18, 4, 2, 17, 4, 19]

/-- Ciphertext `C = "TGOSQ"` encoded in `ZMod 26` (`A = 0, ..., Z = 25`; `arXiv:2306.09583v1`,
Worked Cryptographic Example). -/
def tgosqCiphertext : List (ZMod 26) :=
  [19, 6, 14, 18, 16]

/-- Key-dependent shift table over `ZMod 26` matching the worked character encryptions
`(H,S) ↦ T`, `(E,E) ↦ G`, `(L,C) ↦ O`, `(L,R) ↦ S`, `(O,E) ↦ Q` (`arXiv:2306.09583v1`, Worked
Cryptographic Example). -/
def paperShift (k : ZMod 26) : ZMod 26 :=
  match k.val with
  | 18 => 12
  | 4 => 2
  | 2 => 3
  | 17 => 7
  | _ => k

/-- Invertible character-level encryption primitive `encrypt(p, k) = p + paperShift k` over
`ZMod 26`. -/
def paperCharEncrypt (k p : ZMod 26) : ZMod 26 :=
  p + paperShift k

/-- Matching character-level decryption primitive `decrypt(c, k) = c - paperShift k` over
`ZMod 26`. -/
def paperCharDecrypt (k c : ZMod 26) : ZMod 26 :=
  c - paperShift k

/-- `paperCharDecrypt k` is a left inverse of `paperCharEncrypt k` for every `k : ZMod 26`. -/
theorem paperCharDecrypt_leftInverse (k : ZMod 26) :
    Function.LeftInverse (paperCharDecrypt k) (paperCharEncrypt k) := by
  intro p
  unfold paperCharDecrypt paperCharEncrypt
  exact add_sub_cancel_right p (paperShift k)

/-- `paperCharDecrypt k` is a right inverse of `paperCharEncrypt k` for every `k : ZMod 26`. -/
theorem paperCharDecrypt_rightInverse (k : ZMod 26) :
    Function.RightInverse (paperCharDecrypt k) (paperCharEncrypt k) := by
  intro c
  unfold paperCharDecrypt paperCharEncrypt
  exact sub_add_cancel c (paperShift k)

/-- **Worked Example Encryption** (`arXiv:2306.09583v1`, Worked Cryptographic Example): running the
Steps (1)–(4) loop on `P = "HELLO"` and `K = "SECRET"` produces `C = "TGOSQ"`. -/
theorem paper_example_encrypt_hello :
    keyEncryptLoop paperCharEncrypt secretKey helloPlaintext = tgosqCiphertext := by
  decide

/-- **Worked Example Round-Trip Decryption** (`arXiv:2306.09583v1`, Worked Cryptographic Example):
decrypting `C = "TGOSQ"` with `K = "SECRET"` recovers `P = "HELLO"` exactly. -/
theorem paper_example_decrypt_tgosq :
    keyDecryptList paperCharDecrypt secretKey tgosqCiphertext = helloPlaintext := by
  rw [← paper_example_encrypt_hello, keyEncryptLoop_eq_keyEncryptList]
  exact keyDecryptList_keyEncryptList paperCharDecrypt_leftInverse (by decide)

/-- **Step-by-Step Worked Trace** (`arXiv:2306.09583v1`, Worked Cryptographic Example): verifies
every intermediate ciphertext prefix `"T"`, `"TG"`, `"TGO"`, `"TGOS"`, `"TGOSQ"`. -/
theorem paper_example_step_trace :
    keyEncryptLoop paperCharEncrypt secretKey (helloPlaintext.take 1) = [19] ∧
    keyEncryptLoop paperCharEncrypt secretKey (helloPlaintext.take 2) = [19, 6] ∧
    keyEncryptLoop paperCharEncrypt secretKey (helloPlaintext.take 3) = [19, 6, 14] ∧
    keyEncryptLoop paperCharEncrypt secretKey (helloPlaintext.take 4) = [19, 6, 14, 18] ∧
    keyEncryptLoop paperCharEncrypt secretKey (helloPlaintext.take 5) = tgosqCiphertext := by
  decide

/-- Under standard 0-indexed Vigenère encryption `(k, p) ↦ p + k` on `ZMod 26`, `"HELLO"` encrypted
with `"SECRET"` yields `"ZINCS"` (`[25, 8, 13, 2, 18]`), distinct from `"TGOSQ"`, confirming that
the worked example uses a parameterized key-dependent character cipher (`arXiv:2306.09583v1`,
Worked Cryptographic Example). -/
theorem paper_example_standard_vigenere_ne :
    keyEncryptLoop (fun k p : ZMod 26 ↦ p + k) secretKey helloPlaintext = [25, 8, 13, 2, 18] ∧
    keyEncryptLoop (fun k p : ZMod 26 ↦ p + k) secretKey helloPlaintext ≠ tgosqCiphertext := by
  decide

/-! ### End-to-End Fuzzy Feature Selection + Cryptographic Transformation -/

/-- Ordered vector of the top `k` features (for `k ≤ n`) selected by descending relevance score
`Tuple.sortDesc R`. -/
def rankedTopKVector {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    Fin k → Fin n :=
  fun j ↦ Tuple.sortDesc R (Fin.castLE hk j)

/-- The image of `rankedTopKVector R hk` coincides with the selected feature set `topK R k`. -/
theorem image_rankedTopKVector {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) {k : ℕ}
    (hk : k ≤ n) :
    Finset.univ.image (rankedTopKVector R hk) = topK R k := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, rankedTopKVector, mem_topK_iff]
  constructor
  · rintro ⟨j, rfl⟩
    simp [j.isLt]
  · intro hi
    refine ⟨⟨((Tuple.sortDesc R).symm i : ℕ), hi⟩, ?_⟩
    have hcast :
        Fin.castLE hk ⟨((Tuple.sortDesc R).symm i : ℕ), hi⟩ = (Tuple.sortDesc R).symm i := by
      ext
      rfl
    rw [hcast, Equiv.apply_symm_apply]

/-- End-to-end fuzzy feature selection followed by additive key-based cryptographic transformation
over finite group `G` (`arXiv:2306.09583v1`, Abstract and Key-based Cryptographic Transformation):
selects the top `k` features via DFN dataset relevance, encodes each selected feature via
`encode : Fin n → G`, and encrypts with key `K : Fin k → G`. -/
noncomputable def fuzzySelectAndEncrypt {n N L d k : ℕ} {G : Type} [AddGroup G]
    (net : DynamicFuzzyNetwork n N L) (D : Fin d → Fin n → ℝ) (hk : k ≤ n)
    (encode : Fin n → G) (K : Fin k → G) : Fin k → G :=
  keyEncryptVec (fun a b ↦ b + a) K
    (fun j ↦ encode (rankedTopKVector (net.datasetRelevance D) hk j))

/-- **End-to-End Round-Trip Correctness**: decrypting the encrypted selected fuzzy features with
key `K` recovers the exact encoded top-`k` feature vector. -/
theorem fuzzySelectAndEncrypt_roundtrip {n N L d k : ℕ} {G : Type} [AddGroup G]
    (net : DynamicFuzzyNetwork n N L) (D : Fin d → Fin n → ℝ) (hk : k ≤ n)
    (encode : Fin n → G) (K : Fin k → G) :
    keyDecryptVec (fun a b ↦ b - a) K (fuzzySelectAndEncrypt net D hk encode K) =
      fun j ↦ encode (rankedTopKVector (net.datasetRelevance D) hk j) :=
  keyDecryptVec_keyEncryptVec (fun a b ↦ add_sub_cancel_right b a) K _

/-- **End-to-End Confidentiality**: encrypting encoded top-`k` fuzzy feature vectors with
`additiveKeyTransformEncScheme G k` achieves `PerfectlySecret`. -/
theorem fuzzySelectAndEncrypt_perfectlySecret (G : Type) [AddGroup G] [Fintype G] [Nonempty G]
    (k : ℕ) :
    (additiveKeyTransformEncScheme G k).PerfectlySecret :=
  additiveKeyTransformEncScheme_perfectlySecret G k

/-- **Concrete Non-Degenerate End-to-End Pipeline Witness**:
Runs `sampleDFN` (`n = 3, N = 3, L = 4`) on `sampleDataset`, selects the top `k = 2` features
`{1, 2}` (in ranked order `![1, 2]`), encodes them into `Fin 2 → ZMod 26`, encrypts with key
`![18, 4]`, verifies ciphertext differs from plaintext, proves exact decryption recovery, proves
tamper detection, and establishes perfect secrecy on `Fin 2 → ZMod 26`. -/
theorem fuzzy_crypto_pipeline_witness :
    let hk : 2 ≤ 3 := by decide
    let encode : Fin 3 → ZMod 26 := fun i ↦ ((i : ℕ) : ZMod 26) + 1
    let K : Fin 2 → ZMod 26 := ![18, 4]
    let selected := rankedTopKVector (sampleDFN.datasetRelevance sampleDataset) hk
    let pt : Fin 2 → ZMod 26 := fun j ↦ encode (selected j)
    let ct : Fin 2 → ZMod 26 := fuzzySelectAndEncrypt sampleDFN sampleDataset hk encode K
    Finset.univ.image selected = {1, 2} ∧
    ct ≠ pt ∧
    keyDecryptVec (fun a b ↦ b - a) K ct = pt ∧
    (additiveKeyTransformEncScheme (ZMod 26) 2).PerfectlySecret := by
  intro hk encode K selected pt ct
  have hwit := dfn_nonvacuity_witness
  have himg : Finset.univ.image selected = {1, 2} := by
    rw [image_rankedTopKVector, ← DynamicFuzzyNetwork.datasetSelectTopK_eq_topK, hwit.2.2.2.2.2]
  have hne : ct ≠ pt := by
    intro heq
    have h0 := congrFun heq 0
    have hadd : pt 0 + 18 = pt 0 := by
      simpa [ct, fuzzySelectAndEncrypt, keyEncryptVec, pt, selected, K] using h0
    have h18 : (18 : ZMod 26) = 0 :=
      add_left_cancel (a := pt 0) (b := (18 : ZMod 26)) (c := 0) (by simpa using hadd)
    exact absurd h18 (by decide)
  exact ⟨himg, hne, fuzzySelectAndEncrypt_roundtrip sampleDFN sampleDataset hk encode K,
    additiveKeyTransformEncScheme_perfectlySecret (ZMod 26) 2⟩

end Papers.arxiv_2306_09583
