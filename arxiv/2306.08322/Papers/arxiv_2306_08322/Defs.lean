module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Gupta, Deepika Saxena, Ashutosh
   Kumar Singh, "Cryptography approach for Secure Outsourced Data Storage in Cloud Environment",
   arXiv:2306.08322, https://arxiv.org/abs/2306.08322. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.IID

/-!
# Cryptographic Models for Secure Outsourced Cloud Data Storage (`arXiv:2306.08322`)

Core definitions for the three-entity outsourced cloud storage architecture (Data Owners, Users,
and an honest-but-curious Cloud Service Provider) and the symmetric and asymmetric cryptographic
schemes of Rishabh Gupta, Deepika Saxena, and Ashutosh Kumar Singh,
*Cryptography approach for Secure Outsourced Data Storage in Cloud Environment* (`arXiv:2306.08322`,
Sections 1, 3, and 4; `main.tex`).

## Main definitions

- `Papers.arxiv_2306_08322.SymmetricCloudScheme`: symmetric encryption scheme
  `(Ω_E, Λ_D, D_i, D_i^E, S_K)` with probabilistic key generation `K_G^{SY}` (Section 4,
  `main.tex:238-261`, Eqs. (1)–(3)), bridged to canonical `Cslib.Crypto.Protocols.PerfectSecrecy`
  (`EncScheme`) and `Cslib.Crypto.Cipher`.
- `Papers.arxiv_2306_08322.SymmetricCloudScheme.multiOwnerScheme`: `n`-owner outsourced cloud
  storage lift with independent non-communicating secret keys (`main.tex:73, 235`).
- `Papers.arxiv_2306_08322.SymmetricCloudScheme.sharedKeyScheme`: shared-key multi-owner variant
  used to prove necessity of independent per-owner keys.
- `Papers.arxiv_2306_08322.DeterministicAsymmetricCloudScheme`: deterministic asymmetric scheme
  `(Ω_E, Λ_D, D_i, D_i^E, P_B, P_V)` with key-pair generation `K_G^{AS}` (Section 4,
  `main.tex:238, 263-281`, Eqs. (4)–(6)), bridged to canonical `Cslib.Crypto.PKE`.
- `Papers.arxiv_2306_08322.multiOwnerPKE`: general probabilistic `n`-owner / `m`-user asymmetric
  outsourced cloud storage scheme over `Cslib.Crypto.PKE` with explicit owner-to-recipient key
  routing `target : Fin n → Fin m` (`main.tex:235`).
-/

public section

namespace Papers.arxiv_2306_08322

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability

universe u

/-! ## Section 4 (Symmetric): Single-Owner and Multi-Owner Outsourced Cloud Storage -/

/-- Honest-but-curious CSP forwarding (`main.tex:73, 235`): the non-colluding cloud server stores
and relays ciphertexts without modification. -/
def cspStoreAndForward {C : Type u} {n : ℕ} (stored : Fin n → C) : Fin n → C :=
  stored

/-- `cspStoreAndForward` relays stored ciphertexts identically. -/
theorem cspStoreAndForward_eq {C : Type u} {n : ℕ} (stored : Fin n → C) :
    cspStoreAndForward stored = stored := by
  rfl

/-- A deterministic symmetric cryptography scheme `(Ω_E, Λ_D, D, C, K)` with probabilistic key
generation `K_G^{SY}` modeling Section 4 (`main.tex:238-261`, Eqs. (1)–(3)) of `arXiv:2306.08322`.
The plaintext argument precedes the key argument to match `Ω_E(D_i, S_k)` and `Λ_D(D_i^E, S_k)`. -/
@[ext]
structure SymmetricCloudScheme (D K C : Type u) where
  /-- Key generation `K_G^{SY}(CG)` producing secret keys in `K` (Eq. (1), `main.tex:246-248`). -/
  keyGen : PMF K
  /-- Encryption `Ω_E : D × K → C` (Eq. (2), `main.tex:252-254`). -/
  encrypt : D → K → C
  /-- Decryption `Λ_D : C × K → D` (Eq. (3), `main.tex:258-260`). -/
  decrypt : C → K → D
  /-- Round-trip correctness `Λ_D(Ω_E(d, k), k) = d` (`main.tex:238`). -/
  decrypt_encrypt : ∀ (d : D) (k : K), decrypt (encrypt d k) k = d

namespace SymmetricCloudScheme

variable {D K C : Type u}

/-- Decryption inverts encryption for every plaintext and secret key (`main.tex:238`). -/
@[simp]
theorem decrypt_encrypt_eq (S : SymmetricCloudScheme D K C) (d : D) (k : K) :
    S.decrypt (S.encrypt d k) k = d :=
  S.decrypt_encrypt d k

/-- Encryption under any fixed secret key is injective. -/
theorem encrypt_injective (S : SymmetricCloudScheme D K C) (k : K) :
    Function.Injective (fun d ↦ S.encrypt d k) :=
  Function.LeftInverse.injective (g := fun c ↦ S.decrypt c k) (fun d ↦ S.decrypt_encrypt d k)

/-- Decryption under any fixed secret key is surjective onto the plaintext space. -/
theorem decrypt_surjective (S : SymmetricCloudScheme D K C) (k : K) :
    Function.Surjective (fun c ↦ S.decrypt c k) :=
  fun d ↦ ⟨S.encrypt d k, S.decrypt_encrypt d k⟩

/-- Canonical conversion to an information-theoretic `Cslib` private-key encryption scheme
`EncScheme D K C`. -/
noncomputable def toEncScheme (S : SymmetricCloudScheme D K C) : EncScheme D K C :=
  EncScheme.ofPure S.keyGen (fun k d ↦ S.encrypt d k) (fun k c ↦ S.decrypt c k)
    (fun k d ↦ S.decrypt_encrypt d k)

/-- Characterization of `S.toEncScheme` via `EncScheme.ofPure`. -/
theorem toEncScheme_eq_ofPure (S : SymmetricCloudScheme D K C) :
    S.toEncScheme =
      EncScheme.ofPure S.keyGen (fun k d ↦ S.encrypt d k) (fun k c ↦ S.decrypt c k)
        (fun k d ↦ S.decrypt_encrypt d k) := by
  rfl

/-- The key-generation distribution of `S.toEncScheme` is `S.keyGen`. -/
@[simp]
theorem toEncScheme_gen (S : SymmetricCloudScheme D K C) : S.toEncScheme.gen = S.keyGen := by
  rfl

/-- Encryption in `S.toEncScheme` is point-mass encryption at `S.encrypt d k`. -/
@[simp]
theorem toEncScheme_enc (S : SymmetricCloudScheme D K C) (k : K) (d : D) :
    S.toEncScheme.enc k d = PMF.pure (S.encrypt d k) := by
  rfl

/-- Decryption in `S.toEncScheme` agrees with `S.decrypt`. -/
@[simp]
theorem toEncScheme_dec (S : SymmetricCloudScheme D K C) (k : K) (c : C) :
    S.toEncScheme.dec k c = S.decrypt c k := by
  rfl

/-- Key-averaged ciphertext distribution seen by the honest-but-curious CSP for plaintext `d`. -/
theorem toEncScheme_ciphertextDist (S : SymmetricCloudScheme D K C) (d : D) :
    S.toEncScheme.ciphertextDist d = S.keyGen.map (fun k ↦ S.encrypt d k) := by
  rfl

/-- Canonical conversion to a computational symmetric `Cslib.Crypto.Cipher`. -/
def toCipher {D K C : Type} (S : SymmetricCloudScheme D K C) : Cipher K D C :=
  Cipher.ofPure (fun k d ↦ S.encrypt d k) (fun k c ↦ S.decrypt c k)

/-- Encryption in `S.toCipher` returns `pure (S.encrypt d k)`. -/
@[simp]
theorem toCipher_encrypt {D K C : Type} (S : SymmetricCloudScheme D K C) (k : K) (d : D) :
    S.toCipher.encrypt k d = pure (S.encrypt d k) := by
  rfl

/-- Decryption in `S.toCipher` returns `some (S.decrypt c k)`. -/
@[simp]
theorem toCipher_decrypt {D K C : Type} (S : SymmetricCloudScheme D K C) (k : K) (c : C) :
    S.toCipher.decrypt k c = some (S.decrypt c k) := by
  rfl

/-- `S.toCipher` satisfies canonical `Cslib.Crypto.Cipher.Correct`. -/
theorem toCipher_correct {D K C : Type} (S : SymmetricCloudScheme D K C) :
    S.toCipher.Correct := by
  exact Cipher.ofPure_correct (fun k d ↦ S.encrypt d k) (fun k c ↦ S.decrypt c k)
    (fun k d ↦ S.decrypt_encrypt d k)

/-- Multi-owner outsourced encryption (`main.tex:235`): `n` data owners `DO_1, ..., DO_n` encrypt
their respective records `D_1, ..., D_n` with secret keys `S_{K1}, ..., S_{Kn}` and upload the
resulting ciphertext tuple `D_1^E, ..., D_n^E` to the honest-but-curious CSP. -/
def cloudEncrypt {n : ℕ} (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (keys : Fin n → K) : Fin n → C :=
  fun i ↦ S.encrypt (data i) (keys i)

/-- Coordinate evaluation of `cloudEncrypt`. -/
theorem cloudEncrypt_apply {n : ℕ} (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (keys : Fin n → K) (i : Fin n) :
    S.cloudEncrypt data keys i = S.encrypt (data i) (keys i) := by
  rfl

/-- Multi-owner outsourced decryption (`main.tex:235`): a user holding the secret keys
`S_{K1}, ..., S_{Kn}` decrypts the ciphertexts `D_1^E, ..., D_n^E` retrieved from the CSP. -/
def cloudDecrypt {n : ℕ} (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (keys : Fin n → K) : Fin n → D :=
  fun i ↦ S.decrypt (stored i) (keys i)

/-- Coordinate evaluation of `cloudDecrypt`. -/
theorem cloudDecrypt_apply {n : ℕ} (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (keys : Fin n → K) (i : Fin n) :
    S.cloudDecrypt stored keys i = S.decrypt (stored i) (keys i) := by
  rfl

/-- User-level retrieval and decryption (`main.tex:235`): user `u : Fin m` decrypts owner `i`'s
record from the CSP's stored ciphertexts using `userKeys u i`. -/
def userRetrieveAndDecrypt {n m : ℕ} (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (userKeys : Fin m → Fin n → K) (u : Fin m) (i : Fin n) : D :=
  S.decrypt (cspStoreAndForward stored i) (userKeys u i)

/-- Evaluation lemma for `userRetrieveAndDecrypt`. -/
theorem userRetrieveAndDecrypt_eq {n m : ℕ} (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (userKeys : Fin m → Fin n → K) (u : Fin m) (i : Fin n) :
    S.userRetrieveAndDecrypt stored userKeys u i = S.decrypt (stored i) (userKeys u i) := by
  rfl

/-- The `n`-owner symmetric outsourced cloud storage scheme (`main.tex:73, 235`) in which `n`
non-communicating data owners sample independent secret keys via `PMF.piFin`. -/
noncomputable def multiOwnerScheme (n : ℕ) (S : SymmetricCloudScheme D K C) :
    SymmetricCloudScheme (Fin n → D) (Fin n → K) (Fin n → C) where
  keyGen := Cslib.Probability.PMF.piFin (fun _ : Fin n ↦ S.keyGen)
  encrypt := S.cloudEncrypt
  decrypt := S.cloudDecrypt
  decrypt_encrypt data keys := by
    funext i
    exact S.decrypt_encrypt (data i) (keys i)

/-- Key generation of `multiOwnerScheme` is the independent product `PMF.piFin`. -/
@[simp]
theorem multiOwnerScheme_keyGen (n : ℕ) (S : SymmetricCloudScheme D K C) :
    (S.multiOwnerScheme n).keyGen = Cslib.Probability.PMF.piFin (fun _ : Fin n ↦ S.keyGen) := by
  rfl

/-- Encryption in `multiOwnerScheme` is coordinatewise `cloudEncrypt`. -/
@[simp]
theorem multiOwnerScheme_encrypt (n : ℕ) (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (keys : Fin n → K) :
    (S.multiOwnerScheme n).encrypt data keys = S.cloudEncrypt data keys := by
  rfl

/-- Decryption in `multiOwnerScheme` is coordinatewise `cloudDecrypt`. -/
@[simp]
theorem multiOwnerScheme_decrypt (n : ℕ) (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (keys : Fin n → K) :
    (S.multiOwnerScheme n).decrypt stored keys = S.cloudDecrypt stored keys := by
  rfl

/-- Multi-owner symmetric cloud scheme in which all `n` owners reuse a single shared secret key
`k : K`, used to contrast with independent per-owner keys `S_{K1}, ..., S_{Kn}`. -/
def sharedKeyScheme (n : ℕ) (S : SymmetricCloudScheme D K C) :
    SymmetricCloudScheme (Fin n → D) K (Fin n → C) where
  keyGen := S.keyGen
  encrypt data k i := S.encrypt (data i) k
  decrypt stored k i := S.decrypt (stored i) k
  decrypt_encrypt data k := by
    funext i
    exact S.decrypt_encrypt (data i) k

/-- Key generation of `sharedKeyScheme` is `S.keyGen`. -/
@[simp]
theorem sharedKeyScheme_keyGen (n : ℕ) (S : SymmetricCloudScheme D K C) :
    (S.sharedKeyScheme n).keyGen = S.keyGen := by
  rfl

/-- Coordinate evaluation of `sharedKeyScheme` encryption. -/
@[simp]
theorem sharedKeyScheme_encrypt_apply (n : ℕ) (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (k : K) (i : Fin n) :
    (S.sharedKeyScheme n).encrypt data k i = S.encrypt (data i) k := by
  rfl

/-- Coordinate evaluation of `sharedKeyScheme` decryption. -/
@[simp]
theorem sharedKeyScheme_decrypt_apply (n : ℕ) (S : SymmetricCloudScheme D K C)
    (stored : Fin n → C) (k : K) (i : Fin n) :
    (S.sharedKeyScheme n).decrypt stored k i = S.decrypt (stored i) k := by
  rfl

end SymmetricCloudScheme

/-! ## Section 4 (Asymmetric): Deterministic and General Probabilistic Cloud PKE -/

/-- A deterministic asymmetric cryptography scheme `(Ω_E, Λ_D, D, C, PK, SK)` with key-pair
generation `K_G^{AS}` modeling Section 4 (`main.tex:238, 263-281`, Eqs. (4)–(6)) of
`arXiv:2306.08322`, with correctness quantified over matched generated key pairs. -/
@[ext]
structure DeterministicAsymmetricCloudScheme (D PK SK C : Type) where
  /-- Key-pair generation `K_G^{AS}(CG)` producing matched `(P_b, P_v)` (Eq. (4),
  `main.tex:267-269`). -/
  keyGen : ProbComp (PK × SK)
  /-- Deterministic encryption `Ω_E : D × PK → C` (Eq. (5), `main.tex:273-275`). -/
  encrypt : D → PK → C
  /-- Deterministic decryption `Λ_D : C × SK → D` (Eq. (6), `main.tex:278-280`). -/
  decrypt : C → SK → D
  /-- Matched-keypair correctness `Λ_D(Ω_E(d, pk), sk) = d` for every `(pk, sk)` in the support
  of `keyGen` (`main.tex:238`, repaired to matched pairs). -/
  decrypt_encrypt : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval keyGen).support →
    ∀ d : D, decrypt (encrypt d pk) sk = d

namespace DeterministicAsymmetricCloudScheme

variable {D PK SK C : Type}

/-- Canonical conversion to a `Cslib.Crypto.PKE` public-key encryption scheme. -/
def toPKE (A : DeterministicAsymmetricCloudScheme D PK SK C) : PKE PK SK D C where
  keyGen := A.keyGen
  encrypt pk d := pure (A.encrypt d pk)
  decrypt sk c := some (A.decrypt c sk)

/-- Key generation of `A.toPKE` is `A.keyGen`. -/
@[simp]
theorem toPKE_keyGen (A : DeterministicAsymmetricCloudScheme D PK SK C) :
    A.toPKE.keyGen = A.keyGen := by
  rfl

/-- Encryption in `A.toPKE` is deterministic `pure (A.encrypt d pk)`. -/
@[simp]
theorem toPKE_encrypt (A : DeterministicAsymmetricCloudScheme D PK SK C) (pk : PK) (d : D) :
    A.toPKE.encrypt pk d = pure (A.encrypt d pk) := by
  rfl

/-- Decryption in `A.toPKE` returns `some (A.decrypt c sk)`. -/
@[simp]
theorem toPKE_decrypt (A : DeterministicAsymmetricCloudScheme D PK SK C) (sk : SK) (c : C) :
    A.toPKE.decrypt sk c = some (A.decrypt c sk) := by
  rfl

/-- `A.toPKE` satisfies canonical `Cslib.Crypto.PKE.Correct`. -/
theorem toPKE_correct (A : DeterministicAsymmetricCloudScheme D PK SK C) :
    A.toPKE.Correct := by
  intro keys hkeys d c hc
  simp only [toPKE_encrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  exact congrArg some (A.decrypt_encrypt keys.1 keys.2 hkeys d)

/-- Encryption under any supported public key is injective. -/
theorem encrypt_injective_of_mem_support (A : DeterministicAsymmetricCloudScheme D PK SK C)
    {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval A.keyGen).support) :
    Function.Injective (fun d ↦ A.encrypt d pk) :=
  Function.LeftInverse.injective (g := fun c ↦ A.decrypt c sk) (A.decrypt_encrypt pk sk hkeys)

end DeterministicAsymmetricCloudScheme

/-! ## Section 3 (Asymmetric): Multi-Owner / Multi-User Probabilistic Cloud Storage -/

/-- Coordinatewise recipient decryption in the `n`-owner / `m`-user asymmetric outsourced cloud
storage model (`main.tex:235`): for each owner `i : Fin n`, target user `target i : Fin m`
decrypts stored ciphertext `stored i` using private key `sks (target i)`. -/
def multiOwnerAsymDecrypt {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) (sks : Fin m → SK) (stored : Fin n → C) (i : Fin n) : Option D :=
  E.decrypt (sks (target i)) (stored i)

/-- Evaluation lemma for `multiOwnerAsymDecrypt`. -/
theorem multiOwnerAsymDecrypt_eq {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) (sks : Fin m → SK) (stored : Fin n → C) (i : Fin n) :
    multiOwnerAsymDecrypt E target sks stored i = E.decrypt (sks (target i)) (stored i) := by
  rfl

/-- The `n`-owner / `m`-user outsourced cloud storage scheme built from any canonical
`Cslib.Crypto.PKE` scheme `E` and owner-to-user routing map `target : Fin n → Fin m`
(`main.tex:73, 235`):
1. Each user `j : Fin m` independently generates a matched key pair `(P_{Bj}, P_{Vj}) ← E.keyGen`.
2. Each non-communicating owner `i : Fin n` independently encrypts `D_i` under `P_{B, target i}`
   and uploads `D_i^E` to the honest-but-curious CSP.
3. Users retrieve stored ciphertexts from the CSP and decrypt with their matched private keys. -/
def multiOwnerPKE {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) : PKE (Fin m → PK) (Fin m → SK) (Fin n → D) (Fin n → C) where
  keyGen := do
    let pairs ← OracleComp.pi (fun _ : Fin m ↦ E.keyGen)
    return (fun j ↦ (pairs j).1, fun j ↦ (pairs j).2)
  encrypt pks data :=
    OracleComp.pi (fun i : Fin n ↦ E.encrypt (pks (target i)) (data i))
  decrypt sks stored :=
    if h : ∀ i : Fin n, (E.decrypt (sks (target i)) (stored i)).isSome then
      some (fun i ↦ (E.decrypt (sks (target i)) (stored i)).get (h i))
    else
      none

/-- Key generation in `multiOwnerPKE` draws independent key pairs via `OracleComp.pi` and splits
them into public-key and private-key tuples. -/
@[simp]
theorem multiOwnerPKE_keyGen {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) :
    (multiOwnerPKE E target).keyGen =
      (do
        let pairs ← OracleComp.pi (fun _ : Fin m ↦ E.keyGen)
        return (fun j ↦ (pairs j).1, fun j ↦ (pairs j).2)) := by
  rfl

/-- Encryption in `multiOwnerPKE` is independent per-owner `OracleComp.pi` encryption. -/
@[simp]
theorem multiOwnerPKE_encrypt {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) (pks : Fin m → PK) (data : Fin n → D) :
    (multiOwnerPKE E target).encrypt pks data =
      OracleComp.pi (fun i : Fin n ↦ E.encrypt (pks (target i)) (data i)) := by
  rfl

/-- If every target user's decryption succeeds with `some (data i)`, then
`(multiOwnerPKE E target).decrypt sks stored = some data`. -/
theorem multiOwnerPKE_decrypt_eq_some {D PK SK C : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) (sks : Fin m → SK) (stored : Fin n → C) (data : Fin n → D)
    (h : ∀ i : Fin n, E.decrypt (sks (target i)) (stored i) = some (data i)) :
    (multiOwnerPKE E target).decrypt sks stored = some data := by
  have hsome : ∀ i : Fin n, (E.decrypt (sks (target i)) (stored i)).isSome := fun i ↦ by
    simp [h i]
  change (if h' : ∀ i : Fin n, (E.decrypt (sks (target i)) (stored i)).isSome then
      some (fun i ↦ (E.decrypt (sks (target i)) (stored i)).get (h' i))
    else none) = some data
  split
  · congr 1
    funext i
    simp [h i]
  · rename_i hneg
    exact absurd hsome hneg

end Papers.arxiv_2306_08322

end
