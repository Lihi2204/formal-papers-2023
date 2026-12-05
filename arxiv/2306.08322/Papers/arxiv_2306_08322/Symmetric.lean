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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
public import Papers.arxiv_2306_08322.Defs

/-!
# Symmetric Outsourced Cloud Data Storage (`arXiv:2306.08322`, Sections 1, 3, and 4)

Correctness, multi-owner honest-but-curious CSP confidentiality, Shannon key-space bounds,
necessity of distinct per-owner keys, and concrete non-degenerate instantiations for the symmetric
outsourced cloud data storage model of Gupta, Saxena, and Singh (`arXiv:2306.08322`,
`main.tex`, Sections 1, 3, and 4, Eqs. (1)–(3)).

## Main results

- `Papers.arxiv_2306_08322.cloudDecrypt_cloudEncrypt` and
  `Papers.arxiv_2306_08322.userRetrieveAndDecrypt_cloudEncrypt`: end-to-end correctness of
  multi-owner encryption, honest-but-curious CSP storage/forwarding, and authorized user
  decryption (`main.tex:73, 235, 238`, Eqs. (2)–(3)).
- `Papers.arxiv_2306_08322.multiOwner_ciphertextDist_eq_piFin`,
  `Papers.arxiv_2306_08322.multiOwner_ciphertextIndist`,
  `Papers.arxiv_2306_08322.multiOwner_perfectlySecret`, and
  `Papers.arxiv_2306_08322.multiOwner_csp_advantage_zero`: independent per-owner keys lift
  single-owner perfect secrecy to `n`-owner outsourced cloud storage against an honest-but-curious
  CSP (`main.tex:67, 73-74, 235`), yielding zero distinguishing advantage against every two-stage
  adversary.
- `Papers.arxiv_2306_08322.multiOwner_keySpace_ge`: Shannon key-space lower bound
  `Nat.card (Fin n → D) ≤ Nat.card (Fin n → K)` via `EncScheme.perfectlySecret_keySpace_ge`.
- `Papers.arxiv_2306_08322.sharedKey_not_perfectlySecret`: reusing one deterministic symmetric
  key across `n ≥ 2` owners leaks plaintext equality to the honest-but-curious CSP.
- `Papers.arxiv_2306_08322.otpCloudScheme`, `Papers.arxiv_2306_08322.additiveOTPCloudScheme`,
  and `Papers.arxiv_2306_08322.symmetricCloud_nonvacuity_witness`: concrete non-degenerate
  instantiations reusing `Cslib.Crypto.Protocols.PerfectSecrecy.otp` and `additiveOTP`.
-/

public section

namespace Papers.arxiv_2306_08322

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability

universe u

section GeneralSymmetric

variable {D K C : Type u}

/-! ## Multi-Owner & Multi-User Round-Trip Correctness (`main.tex:235, 238`) -/

/-- Multi-owner symmetric cloud storage round-trip correctness (`main.tex:235, 238`, Eqs. (2)–(3)):
decrypting the ciphertext tuple stored on the honest-but-curious CSP with the owners' secret keys
recovers all `n` plaintexts identically. -/
theorem cloudDecrypt_cloudEncrypt {n : ℕ} (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (keys : Fin n → K) :
    S.cloudDecrypt (cspStoreAndForward (S.cloudEncrypt data keys)) keys = data := by
  funext i
  rw [SymmetricCloudScheme.cloudDecrypt_apply, cspStoreAndForward_eq,
    SymmetricCloudScheme.cloudEncrypt_apply]
  exact S.decrypt_encrypt (data i) (keys i)

/-- Three-entity protocol correctness (`main.tex:73, 235`): when owner `i` encrypts `data i` with
secret key `keys i`, uploads `D_i^E` to the honest-but-curious CSP, and an authorized user `u`
holding `userKeys u i = keys i` retrieves and decrypts `D_i^E`, user `u` recovers `data i`. -/
theorem userRetrieveAndDecrypt_cloudEncrypt {n m : ℕ} (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (keys : Fin n → K) (userKeys : Fin m → Fin n → K)
    (u : Fin m) (i : Fin n) (hauth : userKeys u i = keys i) :
    S.userRetrieveAndDecrypt (S.cloudEncrypt data keys) userKeys u i = data i := by
  simp only [SymmetricCloudScheme.userRetrieveAndDecrypt_eq,
    SymmetricCloudScheme.cloudEncrypt_apply, hauth, SymmetricCloudScheme.decrypt_encrypt_eq]

/-! ## Honest-but-Curious CSP Confidentiality (`main.tex:67, 73-74, 235`) -/

/-- The honest-but-curious CSP's joint ciphertext distribution over `n` non-communicating data
owners equals the independent product `PMF.piFin` of the individual owners' ciphertext
distributions. -/
theorem multiOwner_ciphertextDist_eq_piFin (n : ℕ) (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) :
    (S.multiOwnerScheme n).toEncScheme.ciphertextDist data =
      Cslib.Probability.PMF.piFin (fun i : Fin n ↦ S.toEncScheme.ciphertextDist (data i)) := by
  rw [SymmetricCloudScheme.toEncScheme_ciphertextDist, SymmetricCloudScheme.multiOwnerScheme_keyGen]
  have hfun : (fun k ↦ (S.multiOwnerScheme n).encrypt data k) =
      (fun v i ↦ S.encrypt (data i) (v i)) := by
    funext k i
    rw [SymmetricCloudScheme.multiOwnerScheme_encrypt, SymmetricCloudScheme.cloudEncrypt_apply]
  rw [hfun]
  simpa only [SymmetricCloudScheme.toEncScheme_ciphertextDist] using
    (Cslib.Probability.PMF.piFin_map (fun _ : Fin n ↦ S.keyGen)
      (fun i k ↦ S.encrypt (data i) k)).symm

/-- Independent per-owner keys lift single-owner ciphertext indistinguishability to `n`-owner
outsourced cloud storage. -/
theorem multiOwner_ciphertextIndist (n : ℕ) (S : SymmetricCloudScheme D K C)
    (hS : S.toEncScheme.CiphertextIndist) :
    (S.multiOwnerScheme n).toEncScheme.CiphertextIndist := by
  intro d₀ d₁
  rw [multiOwner_ciphertextDist_eq_piFin, multiOwner_ciphertextDist_eq_piFin]
  congr 1
  funext i
  exact hS (d₀ i) (d₁ i)

/-- Independent per-owner keys lift single-owner perfect secrecy to `n`-owner outsourced cloud
storage against an honest-but-curious CSP (`main.tex:67, 73-74`). -/
theorem multiOwner_perfectlySecret (n : ℕ) (S : SymmetricCloudScheme D K C)
    (hS : S.toEncScheme.PerfectlySecret) :
    (S.multiOwnerScheme n).toEncScheme.PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist] at hS ⊢
  exact multiOwner_ciphertextIndist n S hS

/-- Under a perfectly secret per-owner symmetric scheme with independent keys, for every prior
joint distribution `msgDist` on the `n` owners' datasets and every observable ciphertext tuple
stored on the honest-but-curious CSP, the CSP's posterior distribution equals the prior. -/
theorem multiOwner_posteriorMsgDist_eq_prior (n : ℕ) (S : SymmetricCloudScheme D K C)
    (hS : S.toEncScheme.PerfectlySecret) (msgDist : PMF (Fin n → D)) (stored : Fin n → C)
    (hstored : stored ∈ ((S.multiOwnerScheme n).toEncScheme.marginalCiphertextDist
      msgDist).support) :
    (S.multiOwnerScheme n).toEncScheme.posteriorMsgDist msgDist stored hstored = msgDist :=
  multiOwner_perfectlySecret n S hS msgDist stored hstored

/-- Shannon's key-space bound for symmetric outsourced cloud storage (`EncScheme`):
information-theoretic confidentiality requires at least as many key tuples as dataset tuples. -/
theorem multiOwner_keySpace_ge (n : ℕ) [Finite K] (S : SymmetricCloudScheme D K C)
    (hS : (S.multiOwnerScheme n).toEncScheme.PerfectlySecret) :
    Nat.card (Fin n → D) ≤ Nat.card (Fin n → K) :=
  EncScheme.perfectlySecret_keySpace_ge (S.multiOwnerScheme n).toEncScheme hS

/-- Single-owner Shannon key-space bound (`Nat.card D ≤ Nat.card K`). -/
theorem singleOwner_keySpace_ge [Finite K] (S : SymmetricCloudScheme D K C)
    (hS : S.toEncScheme.PerfectlySecret) :
    Nat.card D ≤ Nat.card K :=
  EncScheme.perfectlySecret_keySpace_ge S.toEncScheme hS

/-! ## Necessity of Independent Per-Owner Keys (`main.tex:73, 235`) -/

/-- If `n` owners reuse one shared secret key under deterministic symmetric encryption, every
stored ciphertext tuple reveals exact plaintext equality between any two owners `i` and `j`. -/
theorem sharedKey_ciphertext_eq_iff (n : ℕ) (S : SymmetricCloudScheme D K C)
    (data : Fin n → D) (stored : Fin n → C)
    (hstored : stored ∈ ((S.sharedKeyScheme n).toEncScheme.ciphertextDist data).support)
    (i j : Fin n) :
    stored i = stored j ↔ data i = data j := by
  rw [SymmetricCloudScheme.toEncScheme_ciphertextDist, PMF.mem_support_map_iff] at hstored
  obtain ⟨k, _, rfl⟩ := hstored
  simp only [SymmetricCloudScheme.sharedKeyScheme_encrypt_apply]
  exact (S.encrypt_injective k).eq_iff

/-- Reusing a single secret key across `n ≥ 2` data owners over a nontrivial plaintext space breaks
ciphertext indistinguishability against the honest-but-curious CSP. -/
theorem sharedKey_not_ciphertextIndist {n : ℕ} [Nontrivial D] (hn : 2 ≤ n)
    (S : SymmetricCloudScheme D K C) :
    ¬ (S.sharedKeyScheme n).toEncScheme.CiphertextIndist := by
  classical
  intro hind
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let d₀ : Fin n → D := fun _ ↦ a
  let d₁ : Fin n → D := fun i ↦ if i = i₀ then a else b
  obtain ⟨stored, hstored⟩ := ((S.sharedKeyScheme n).toEncScheme.ciphertextDist d₀).support_nonempty
  have heq : stored i₀ = stored i₁ :=
    (sharedKey_ciphertext_eq_iff n S d₀ stored hstored i₀ i₁).mpr rfl
  rw [hind d₀ d₁] at hstored
  have hne : i₁ ≠ i₀ := by
    simp [i₀, i₁, Fin.ext_iff]
  have hd : d₁ i₀ = d₁ i₁ := (sharedKey_ciphertext_eq_iff n S d₁ stored hstored i₀ i₁).mp heq
  simp only [d₁, ↓reduceIte, hne] at hd
  exact hab hd

/-- Reusing a single secret key across `n ≥ 2` owners breaks perfect secrecy against the
honest-but-curious CSP, mathematically justifying distinct per-owner secret keys
`S_{K1}, ..., S_{Kn}` (`main.tex:73, 235`). -/
theorem sharedKey_not_perfectlySecret {n : ℕ} [Nontrivial D] (hn : 2 ≤ n)
    (S : SymmetricCloudScheme D K C) :
    ¬ (S.sharedKeyScheme n).toEncScheme.PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact sharedKey_not_ciphertextIndist hn S

end GeneralSymmetric

/-! ## Computational One-Time Advantage against an Honest-but-Curious CSP -/

/-- Any two-stage honest-but-curious CSP adversary has exact distinguishing advantage `0` against
the `n`-owner outsourced cloud storage cipher whenever the per-owner symmetric scheme is
perfectly secret and keys are sampled independently via `OracleComp.pi`. -/
theorem multiOwner_csp_advantage_zero {D K C σ : Type} (n : ℕ)
    (S : SymmetricCloudScheme D K C) (sampleKey : ProbComp K)
    (hgen : S.keyGen = ProbComp.eval sampleKey) (hS : S.toEncScheme.PerfectlySecret)
    (valid : (Fin n → D) → (Fin n → D) → Bool)
    (A : TwoStage Unit (MessagePair (Fin n → D)) (Fin n → C) Bool σ) :
    Experiment.advantage
      ((S.multiOwnerScheme n).toCipher.oneTimeExperiment
        (OracleComp.pi (fun _ : Fin n ↦ sampleKey)) valid A false)
      ((S.multiOwnerScheme n).toCipher.oneTimeExperiment
        (OracleComp.pi (fun _ : Fin n ↦ sampleKey)) valid A true) = 0 := by
  refine Cipher.advantage_oneTimeExperiment_eq_zero_of_perfectlySecret
    (S.multiOwnerScheme n).toCipher (OracleComp.pi (fun _ : Fin n ↦ sampleKey))
    (S.multiOwnerScheme n).toEncScheme ?_ ?_
    (multiOwner_perfectlySecret n S hS) valid A
  · rw [ProbComp.eval_pi_eq_piFin]
    simp only [SymmetricCloudScheme.toEncScheme_gen, SymmetricCloudScheme.multiOwnerScheme_keyGen,
      hgen]
  · intro k d
    simp only [SymmetricCloudScheme.toCipher_encrypt, SymmetricCloudScheme.toEncScheme_enc,
      ProbComp.eval_pure]

/-! ## Concrete Non-Degenerate Instantiations (`Cslib` OTP & Additive OTP) -/

/-- Bit-vector XOR symmetric cloud storage scheme over `BitVec l`, matching
`Cslib.Crypto.Protocols.PerfectSecrecy.otp l`. -/
noncomputable def otpCloudScheme (l : ℕ) :
    SymmetricCloudScheme (BitVec l) (BitVec l) (BitVec l) where
  keyGen := Cslib.Probability.PMF.uniformOfFintype (BitVec l)
  encrypt d k := k ^^^ d
  decrypt c k := k ^^^ c
  decrypt_encrypt d k := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `otpCloudScheme l` induces the canonical `Cslib` one-time pad `otp l`. -/
theorem otpCloudScheme_toEncScheme_eq_otp (l : ℕ) :
    (otpCloudScheme l).toEncScheme = otp l := by
  rw [SymmetricCloudScheme.toEncScheme_eq_ofPure]
  rfl

/-- `otpCloudScheme l` is perfectly secret (by `Cslib.Crypto.Protocols.PerfectSecrecy.otp`). -/
theorem otpCloudScheme_perfectlySecret (l : ℕ) :
    (otpCloudScheme l).toEncScheme.PerfectlySecret := by
  rw [otpCloudScheme_toEncScheme_eq_otp]
  exact otp_perfectlySecret l

/-- The `n`-owner outsourced XOR cloud storage scheme over `BitVec l` is perfectly secret against
an honest-but-curious CSP. -/
theorem otpCloudScheme_multiOwner_perfectlySecret (n l : ℕ) :
    ((otpCloudScheme l).multiOwnerScheme n).toEncScheme.PerfectlySecret :=
  multiOwner_perfectlySecret n (otpCloudScheme l) (otpCloudScheme_perfectlySecret l)

/-- Any two-stage honest-but-curious CSP adversary has distinguishing advantage `0` against
`n`-owner `l`-bit XOR outsourced cloud storage with independent uniform keys. -/
theorem otpCloudScheme_multiOwner_csp_advantage_zero {σ : Type} (n l : ℕ)
    (valid : (Fin n → BitVec l) → (Fin n → BitVec l) → Bool)
    (A : TwoStage Unit (MessagePair (Fin n → BitVec l)) (Fin n → BitVec l) Bool σ) :
    Experiment.advantage
      (((otpCloudScheme l).multiOwnerScheme n).toCipher.oneTimeExperiment
        (OracleComp.pi (fun _ : Fin n ↦ ProbComp.uniform (BitVec l))) valid A false)
      (((otpCloudScheme l).multiOwnerScheme n).toCipher.oneTimeExperiment
        (OracleComp.pi (fun _ : Fin n ↦ ProbComp.uniform (BitVec l))) valid A true) = 0 :=
  multiOwner_csp_advantage_zero n (otpCloudScheme l) (ProbComp.uniform (BitVec l))
    (ProbComp.eval_uniform (BitVec l)).symm (otpCloudScheme_perfectlySecret l) valid A

/-- Additive-group symmetric cloud storage scheme over any finite additive group `G`, matching
`Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP G`. -/
noncomputable def additiveOTPCloudScheme (G : Type u) [AddGroup G] [Fintype G] :
    SymmetricCloudScheme G G G where
  keyGen := Cslib.Probability.PMF.uniformOfFintype G
  encrypt d k := d + k
  decrypt c k := c - k
  decrypt_encrypt d k := by
    simp

/-- `additiveOTPCloudScheme G` induces `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP G`. -/
theorem additiveOTPCloudScheme_toEncScheme_eq (G : Type u) [AddGroup G] [Fintype G] :
    (additiveOTPCloudScheme G).toEncScheme = additiveOTP G := by
  rw [SymmetricCloudScheme.toEncScheme_eq_ofPure]
  rfl

/-- `n`-owner additive-group outsourced cloud storage is perfectly secret against an
honest-but-curious CSP. -/
theorem additiveOTPCloudScheme_multiOwner_perfectlySecret (G : Type u) [AddGroup G] [Fintype G]
    (n : ℕ) :
    ((additiveOTPCloudScheme G).multiOwnerScheme n).toEncScheme.PerfectlySecret := by
  refine multiOwner_perfectlySecret n (additiveOTPCloudScheme G) ?_
  rw [additiveOTPCloudScheme_toEncScheme_eq]
  exact additiveOTP_perfectlySecret G

/-- Concrete non-degenerate witness for the symmetric outsourced cloud storage model
(`3` owners, `2` users, `8`-bit data records in `BitVec 8` with `256` distinct messages and keys):
simultaneously establishes round-trip user decryption, multi-owner perfect secrecy against the
honest-but-curious CSP, and insecurity of single-key reuse across owners. -/
theorem symmetricCloud_nonvacuity_witness :
    (∀ (u : Fin 2) (i : Fin 3),
      (otpCloudScheme 8).userRetrieveAndDecrypt
        ((otpCloudScheme 8).cloudEncrypt ![42#8, 137#8, 255#8] ![19#8, 200#8, 77#8])
        (fun _ ↦ ![19#8, 200#8, 77#8]) u i =
      (![42#8, 137#8, 255#8] : Fin 3 → BitVec 8) i) ∧
    ((otpCloudScheme 8).multiOwnerScheme 3).toEncScheme.PerfectlySecret ∧
    ¬ ((otpCloudScheme 8).sharedKeyScheme 3).toEncScheme.PerfectlySecret := by
  refine ⟨?_, otpCloudScheme_multiOwner_perfectlySecret 3 8, ?_⟩
  · intro u i
    exact userRetrieveAndDecrypt_cloudEncrypt (otpCloudScheme 8)
      ![42#8, 137#8, 255#8] ![19#8, 200#8, 77#8] (fun _ ↦ ![19#8, 200#8, 77#8]) u i rfl
  · have : Nontrivial (BitVec 8) := ⟨⟨0#8, 1#8, by decide⟩⟩
    exact sharedKey_not_perfectlySecret (by omega) (otpCloudScheme 8)

end Papers.arxiv_2306_08322

end
