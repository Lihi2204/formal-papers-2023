module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Yan, George Shao, Dennis Song, Mason
   Song, Yaochu Jin, "HE-DKSAP: Privacy-Preserving Stealth Address Protocol via Additively
   Homomorphic Encryption", arXiv:2312.10698, https://arxiv.org/abs/2312.10698. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier
public import Papers.arxiv_2312_10698.BFV
public import Papers.arxiv_2312_10698.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HE-DKSAP Protocol, Paillier and BFV Instantiations (`arXiv:2312.10698`, §§IV.B, V)

This module formalizes Section IV.B (Algorithm 1 `\label{HE-dksap alg}` and Protocol 3
`\label{he-dksap}`, `main.tex` lines 481–560), Section V.A
(HE-DKSAP with Paillier, Equations (11)–(14), lines 573–599), and Section V.B (FHE-DKSAP with
BFV, Equations (15)–(18), lines 600–632):

* **Section IV.B (HE-DKSAP scheme)**: `secp256k1Prime`, the abstract additively homomorphic
  interface `AdditiveHEScheme`, Alice's and Bob's stealth public-key / stealth-address
  computations, and generic protocol correctness (`heDKSAP_correctness`,
  `heDKSAP_ellipticCurve_correctness`).
* **Section V.A (HE-DKSAP with Paillier)**: concrete instantiation on `PaillierKeyParams`,
  on `Cslib.Crypto.paillierEncrypt`/`paillierDecrypt` (fixed modulus), and on `CslibFrontier`'s
  word-level `Cslib.Crypto.Paillier` (`keyGen`, `encrypt`, `addCiphertexts`, `decrypt`); plus
  concrete counterexamples for the literal additive notation in Equations (12)–(13) and for
  plaintext wraparound when `sk₁ + sk₂ ≥ n`.
* **Section V.B (FHE-DKSAP with BFV)**: both constant-coefficient and multi-limb base-`B`
  polynomial encodings of secret keys over `Negacyclic ℤ n`, proving end-to-end stealth key and
  stealth address recovery under the Section VI.A BFV noise bound, plus concrete non-degenerate
  witnesses for both Paillier and BFV instantiations.
-/

public section

namespace Papers.arxiv_2312_10698

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability
open Turing.MultiTapeTM

/-! ### Section IV.B: Abstract HE-DKSAP Scheme (Algorithm 1 & Protocol 3) -/

/-- The `secp256k1` base-field prime `p = 2^256 - 2^32 - 977`
(`main.tex`, Section IV.B, line 485). -/
@[expose] def secp256k1Prime : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- An additively homomorphic encryption scheme over plaintext type `Msg` with addition
(`main.tex`, Section IV.B, Algorithm 1, lines 488–520). -/
@[ext] structure AdditiveHEScheme (PK SK Msg Rand CT : Type*) [Add Msg] where
  /-- Set of valid `(pk, sk)` key pairs. -/
  validPairs : Set (PK × SK)
  /-- Encryption of `m : Msg` under `pk` using randomness `r : Rand`. -/
  encrypt : PK → Msg → Rand → CT
  /-- Decryption of `ct : CT` under secret key `sk`. -/
  decrypt : SK → CT → Msg
  /-- Homomorphic ciphertext combination corresponding to plaintext addition. -/
  addCT : PK → CT → CT → CT
  /-- Fresh ciphertexts decrypt to their plaintexts. -/
  decrypt_encrypt : ∀ {pk sk}, (pk, sk) ∈ validPairs → ∀ m r, decrypt sk (encrypt pk m r) = m
  /-- Combining ciphertexts of `m₁` and `m₂` decrypts to `m₁ + m₂`. -/
  decrypt_addCT : ∀ {pk sk}, (pk, sk) ∈ validPairs → ∀ m₁ m₂ r₁ r₂,
    decrypt sk (addCT pk (encrypt pk m₁ r₁) (encrypt pk m₂ r₂)) = m₁ + m₂

/-- Alice's stealth public key `PK_z = PK₁ + PK₂ = sk₁ • G + sk₂ • G`
(`main.tex`, Algorithm 1, line 504). -/
@[expose] def heDKSAPAlicePublicKey {E : Type*} [AddCommMonoid E]
    (G : E) (sk₁ : ℕ) (pk₂ : E) : E :=
  sk₁ • G + pk₂

/-- Alice's stealth address `SA = pktoaddress(PK_z)` (`main.tex`, Algorithm 1, lines 505–506). -/
@[expose] def heDKSAPAliceAddress {E Addr : Type*} [AddCommMonoid E]
    (pkToAddress : E → Addr) (G : E) (sk₁ : ℕ) (pk₂ : E) : Addr :=
  pkToAddress (heDKSAPAlicePublicKey G sk₁ pk₂)

/-- Bob's stealth public key `PK_z = sk_z • G` recovered from the decrypted stealth private key
`sk_z` (`main.tex`, Algorithm 1, line 513). -/
@[expose] def heDKSAPBobPublicKey {E : Type*} [AddCommMonoid E]
    (G : E) (skZ : ℕ) : E :=
  skZ • G

/-- Bob's stealth address `SA = pktoaddress(sk_z • G)` (`main.tex`, Algorithm 1, lines 514–515). -/
@[expose] def heDKSAPBobAddress {E Addr : Type*} [AddCommMonoid E]
    (pkToAddress : E → Addr) (G : E) (skZ : ℕ) : Addr :=
  pkToAddress (heDKSAPBobPublicKey G skZ)

/-- **Algorithm 1 & Protocol 3 (HE-DKSAP generic correctness)** (`main.tex`, lines 488–560):
for any `AdditiveHEScheme` over a plaintext space `Msg` with an additive decoding map
`toNat : Msg → ℕ` that preserves the sum `sk₁ + sk₂` (no wraparound), Bob decrypts
`C = addCT pk_b C₁ C₂` to `sk_z = sk₁ + sk₂` and recovers Alice's exact stealth public key
`PK_z = PK₁ + PK₂` and stealth address `SA = pkToAddress PK_z`. -/
theorem heDKSAP_correctness {PK SK Msg Rand CT E Addr : Type*}
    [Add Msg] [AddCommMonoid E]
    (he : AdditiveHEScheme PK SK Msg Rand CT)
    {pk : PK} {sk : SK} (hvalid : (pk, sk) ∈ he.validPairs)
    (encode : ℕ → Msg) (decode : Msg → ℕ)
    (G : E) (pkToAddress : E → Addr)
    (sk₁ sk₂ : ℕ) (r₁ r₂ : Rand)
    (hsum : decode (encode sk₁ + encode sk₂) = sk₁ + sk₂) :
    let pk₂ := sk₂ • G
    let c₂ := he.encrypt pk (encode sk₂) r₂
    let c₁ := he.encrypt pk (encode sk₁) r₁
    let c := he.addCT pk c₁ c₂
    let skZ := decode (he.decrypt sk c)
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ pk₂ := by
  intro pk₂ c₂ c₁ c skZ
  have hskZ : skZ = sk₁ + sk₂ := by
    simp only [skZ, c, c₁, c₂, he.decrypt_addCT hvalid, hsum]
  have hpk : heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ := by
    rw [heDKSAPBobPublicKey, hskZ, add_smul, heDKSAPAlicePublicKey]
  exact ⟨hskZ, hpk, congrArg pkToAddress hpk⟩

/-- **Algorithm 1 & Protocol 3 instantiated on a Weierstrass elliptic curve `E(K)`**
(`main.tex`, lines 485–560). -/
theorem heDKSAP_ellipticCurve_correctness {K PK SK Msg Rand CT Addr : Type*}
    [Field K] [DecidableEq K] [Add Msg]
    (W : WeierstrassCurve K) (G : W.toAffine.Point)
    (he : AdditiveHEScheme PK SK Msg Rand CT)
    {pk : PK} {sk : SK} (hvalid : (pk, sk) ∈ he.validPairs)
    (encode : ℕ → Msg) (decode : Msg → ℕ)
    (pkToAddress : W.toAffine.Point → Addr)
    (sk₁ sk₂ : ℕ) (r₁ r₂ : Rand)
    (hsum : decode (encode sk₁ + encode sk₂) = sk₁ + sk₂) :
    let pk₂ := sk₂ • G
    let c₂ := he.encrypt pk (encode sk₂) r₂
    let c₁ := he.encrypt pk (encode sk₁) r₁
    let c := he.addCT pk c₁ c₂
    let skZ := decode (he.decrypt sk c)
    heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ pk₂ :=
  let h := heDKSAP_correctness he hvalid encode decode G pkToAddress sk₁ sk₂ r₁ r₂ hsum
  ⟨h.2.1, h.2.2⟩

/-! ### Section V.A: HE-DKSAP with Paillier -/

/-- The general Carmichael Paillier scheme (`Preliminaries.lean`, `PaillierKeyParams`) packaged
as a genuine `AdditiveHEScheme` over `ZMod k.modulus`. -/
@[expose] noncomputable def paillierAdditiveHEScheme (k : PaillierKeyParams) :
    AdditiveHEScheme Unit Unit (ZMod k.modulus) (ZMod k.modulus)ˣ (ZMod (k.modulus ^ 2))ˣ where
  validPairs := Set.univ
  encrypt _ m r := k.encrypt m r
  decrypt _ c := k.decrypt c
  addCT _ c₁ c₂ := c₁ * c₂
  decrypt_encrypt _ m r := k.decrypt_encrypt m r
  decrypt_addCT _ m₁ m₂ r₁ r₂ := k.decrypt_mul_encrypt m₁ m₂ r₁ r₂

/-- **Section V.A (HE-DKSAP with general Paillier, Equations (11)–(14))** (`main.tex`,
lines 573–598): when `sk₁ + sk₂ < n = p * q` (no plaintext wraparound), Bob's Paillier
decryption of `C = C₁ * C₂ mod n ^ 2` recovers `sk_z = sk₁ + sk₂`, the exact stealth public
key `PK_z = PK₁ + PK₂`, and the exact stealth address `SA`. -/
theorem heDKSAP_paillier_correctness {E Addr : Type*} [AddCommMonoid E]
    (k : PaillierKeyParams) (G : E) (pkToAddress : E → Addr)
    (sk₁ sk₂ : ℕ) (hsum : sk₁ + sk₂ < k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    let pk₂ := sk₂ • G
    let c₂ := k.encrypt (sk₂ : ZMod k.modulus) r₂
    let c₁ := k.encrypt (sk₁ : ZMod k.modulus) r₁
    let c := c₁ * c₂
    let skZ := (k.decrypt c).val
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ pk₂ := by
  have hdec : (((sk₁ : ZMod k.modulus) + (sk₂ : ZMod k.modulus)).val) = sk₁ + sk₂ := by
    rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  exact heDKSAP_correctness (paillierAdditiveHEScheme k) (pk := ()) (sk := ()) (Set.mem_univ _)
    (Nat.cast : ℕ → ZMod k.modulus) ZMod.val G pkToAddress sk₁ sk₂ r₁ r₂ hdec

/-- **Section V.A (HE-DKSAP with `CslibFrontier` fixed-modulus Paillier)** (`main.tex`,
lines 573–598): for any `BalancedModulus.Desc` `d`, ciphertexts `C₁, C₂` in the supports of
`paillierEncrypt d.modulus sk₁` and `paillierEncrypt d.modulus sk₂`, and `sk₁ + sk₂ < d.modulus`,
`paillierDecrypt d.modulus d.modulus.totient (C₁ * C₂)` recovers `sk₁ + sk₂` and the stealth
public key and address. -/
theorem heDKSAP_paillier_finite_correctness {E Addr : Type*} [AddCommMonoid E]
    (d : BalancedModulus.Desc) (G : E) (pkToAddress : E → Addr)
    (sk₁ sk₂ : ℕ) (hsum : sk₁ + sk₂ < d.modulus)
    {c₁ c₂ : (ZMod (d.modulus ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt d.modulus (sk₁ : ZMod d.modulus))).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt d.modulus (sk₂ : ZMod d.modulus))).support) :
    let pk₂ := sk₂ • G
    let skZ := (paillierDecrypt d.modulus d.modulus.totient (c₁ * c₂)).val
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ pk₂ := by
  intro pk₂ skZ
  have hskZ : skZ = sk₁ + sk₂ := by
    simp only [skZ, paillierDecrypt_mul d.coprime_totient hc₁ hc₂, ← Nat.cast_add,
      ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  have hpk : heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ := by
    rw [heDKSAPBobPublicKey, hskZ, add_smul, heDKSAPAlicePublicKey]
  exact ⟨hskZ, hpk, congrArg pkToAddress hpk⟩

/-- **Section V.A (HE-DKSAP with `CslibFrontier` word-level Paillier)** (`main.tex`,
lines 573–598): for every key pair `(pk, sk)` in the support of `Paillier.keyGen gen n`,
ciphertexts `ct₁, ct₂` in the supports of `Paillier.encrypt n pk sk₁` and
`Paillier.encrypt n pk sk₂`, and `sk₁ + sk₂ < ofBits pk`, `Paillier.decrypt sk
(Paillier.addCiphertexts pk ct₁ ct₂)` recovers `sk₁ + sk₂`, the stealth public key, and the
stealth address. -/
theorem heDKSAP_paillier_word_correctness {E Addr : Type*} [AddCommMonoid E]
    {gen : ℕ → ProbComp BalancedModulus.Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support)
    (G : E) (pkToAddress : E → Addr)
    (sk₁ sk₂ : ℕ) (hsum : sk₁ + sk₂ < ofBits keys.1)
    {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (Paillier.encrypt n keys.1 sk₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (Paillier.encrypt n keys.1 sk₂)).support) :
    let pk₂ := sk₂ • G
    let ct := Paillier.addCiphertexts keys.1 ct₁ ct₂
    let skZ := ofBits (Paillier.decrypt keys.2 ct)
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ pk₂ := by
  intro pk₂ ct skZ
  have hskZ : skZ = sk₁ + sk₂ := by
    simp only [skZ, ct, Paillier.decrypt_addCiphertexts hkeys hct₁ hct₂, ofBits_encNat,
      Nat.mod_eq_of_lt hsum]
  have hpk : heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ pk₂ := by
    rw [heDKSAPBobPublicKey, hskZ, add_smul, heDKSAPAlicePublicKey]
  exact ⟨hskZ, hpk, congrArg pkToAddress hpk⟩

/-- **Counterexample to the literal Equations (12)–(13) in Section V.A** (`main.tex`,
lines 586–593): for `n = 15` (`p = 3, q = 5`), `g = 16 = 1 + n`, `r = 2`, `sk₁ = 1`, `sk₂ = 1`,
neither literal modular addition `(C₁ + C₂) mod n²` nor multiplying two ciphertexts with the
same `r` equals `g ^ (sk₁ + sk₂) * r ^ n mod n²` (the true product carries `(r * r) ^ n`, while
still decrypting to `sk₁ + sk₂`). -/
theorem paillier_eq13_literal_counterexample :
    let n := 15
    let g := 16
    let r := 2
    let sk₁ := 1
    let sk₂ := 1
    let c₁ : ZMod (n ^ 2) := (g : ZMod (n ^ 2)) ^ sk₁ * (r : ZMod (n ^ 2)) ^ n
    let c₂ : ZMod (n ^ 2) := (g : ZMod (n ^ 2)) ^ sk₂ * (r : ZMod (n ^ 2)) ^ n
    let rhs : ZMod (n ^ 2) := (g : ZMod (n ^ 2)) ^ (sk₁ + sk₂) * (r : ZMod (n ^ 2)) ^ n
    c₁ + c₂ ≠ rhs ∧ c₁ * c₂ ≠ rhs := by
  decide

/-- **Sharpness counterexample for no-wraparound (`sk₁ + sk₂ < n`) in HE-DKSAP-Paillier**:
when `n = 15`, group `ZMod 11` with generator `G = 1` (order `11 ∤ 15`), and `sk₁ = sk₂ = 10`
(`sk₁ + sk₂ = 20 ≥ 15`), reducing `sk₁ + sk₂` modulo `n = 15` gives `sk_z = 5`, so
`sk_z • G ≠ sk₁ • G + sk₂ • G`. -/
theorem heDKSAP_paillier_wraparound_counterexample :
    ∃ (sk₁ sk₂ : ℕ),
      let G : ZMod 11 := 1
      let skZ := ((sk₁ + sk₂ : ℕ) : ZMod 15).val
      heDKSAPBobPublicKey G skZ ≠ heDKSAPAlicePublicKey G sk₁ (sk₂ • G) := by
  refine ⟨10, 10, ?_⟩
  decide

/-- Non-degenerate witness for `heDKSAP_paillier_correctness` on the elliptic curve
`y^2 = x^3 + 7` over `ZMod 11` paired with Paillier modulus `n = 15` and non-standard base
`g = 2`. -/
theorem heDKSAP_paillier_nonvacuity :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (k : PaillierKeyParams) (G : (secp256k1Curve (ZMod 11)).toAffine.Point)
      (sk₁ sk₂ : ℕ) (r₁ r₂ : (ZMod k.modulus)ˣ),
      G ≠ 0 ∧ k.modulus = 15 ∧ sk₁ ≠ 0 ∧ sk₂ ≠ 0 ∧ sk₁ + sk₂ < k.modulus ∧
      let c := k.encrypt (sk₁ : ZMod k.modulus) r₁ * k.encrypt (sk₂ : ZMod k.modulus) r₂
      heDKSAPBobPublicKey G (k.decrypt c).val = heDKSAPAlicePublicKey G sk₁ (sk₂ • G) := by
  have hns : (secp256k1Curve (ZMod 11)).toAffine.Nonsingular 2 2 :=
    secp256k1Curve_point_2_2_nonsingular
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨k, _, _, r₁, r₂, hk15, _, _, _, _, _⟩ := paillierKeyParams_nonvacuity
  let G : (secp256k1Curve (ZMod 11)).toAffine.Point := .some 2 2 hns
  have hlt : 4 + 9 < k.modulus := by omega
  refine ⟨k, G, 4, 9, r₁, r₂, WeierstrassCurve.Affine.Point.some_ne_zero hns, hk15,
    by decide, by decide, hlt, ?_⟩
  exact (heDKSAP_paillier_correctness k G id 4 9 hlt r₁ r₂).2.1

/-! ### Section V.B: FHE-DKSAP with BFV -/

/-- Encode an integer scalar `m` as the constant polynomial `m ∈ Negacyclic ℤ n`. -/
@[expose] def encodeConstPoly (n : ℕ) (m : ℤ) : Negacyclic ℤ n :=
  Negacyclic.ofCoeffs fun i => if (i : ℕ) = 0 then m else 0

/-- Evaluate a polynomial `p ∈ Negacyclic ℤ n` at base `B : ℕ`, mapping limb vectors back to
an integer `∑ i : Fin n, p.coeffs i * B ^ i`. -/
@[expose] def evalRadixPoly {n : ℕ} (B : ℕ) (p : Negacyclic ℤ n) : ℤ :=
  ∑ i : Fin n, p.coeffs i * (B : ℤ) ^ (i : ℕ)

/-- `evalRadixPoly` is additive on `Negacyclic ℤ n`. -/
theorem evalRadixPoly_add {n : ℕ} (B : ℕ) (p₁ p₂ : Negacyclic ℤ n) :
    evalRadixPoly B (p₁ + p₂) = evalRadixPoly B p₁ + evalRadixPoly B p₂ := by
  simp only [evalRadixPoly, Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- **Section V.B & VI.A (FHE-DKSAP with BFV, constant-coefficient encoding)** (`main.tex`,
lines 600–648):
encoding `sk₁, sk₂ : ℕ` in the constant term of `Negacyclic ℤ n` (`n > 0`) with
`sk₁ + sk₂ ≤ t`, noise bound `‖e'‖_∞ < q / (2 * t) - t`, and no mod-`q` wraparound yields
exact recovery of `sk_z = sk₁ + sk₂`, the stealth public key `PK_z = sk₁ • G + sk₂ • G`, and
the stealth address `SA = pkToAddress PK_z`. -/
theorem fheDKSAP_bfv_const_correctness {E Addr : Type*} [AddCommMonoid E]
    {n q t : ℕ} (hn : 0 < n) (ht : 0 < t) (hq : 0 < q)
    (G : E) (pkToAddress : E → Addr)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ : Negacyclic ℤ n)
    (sk₁ sk₂ : ℕ) (hsum : sk₁ + sk₂ ≤ t)
    (hnoise : ∀ i : Fin n,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ))
    (hnowrap : ∀ i : Fin n,
      let m := encodeConstPoly n (sk₁ : ℤ) + encodeConstPoly n (sk₂ : ℤ)
      0 ≤ (bfvDelta q t : ℤ) * m.coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i ∧
      (bfvDelta q t : ℤ) * m.coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i < (q : ℤ)) :
    let cast := negacyclicIntCast n q
    let pk := bfvKeyGen (cast a) (cast s) (cast e)
    let c₁ := bfvEncrypt t pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast (encodeConstPoly n sk₁))
    let c₂ := bfvEncrypt t pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast (encodeConstPoly n sk₂))
    let decPoly := bfvDecryptPoly t (fun z => (z.val : ℤ)) (cast s) (bfvAdd c₁ c₂)
    let skZ := (decPoly.coeffs ⟨0, hn⟩).toNat
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ (sk₂ • G) ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ (sk₂ • G) := by
  intro cast pk c₁ c₂ decPoly skZ
  have hmsg : ∀ i : Fin n,
      |(encodeConstPoly n (sk₁ : ℤ) + encodeConstPoly n (sk₂ : ℤ)).coeffs i| ≤ (t : ℤ) := by
    intro i
    simp only [encodeConstPoly, Negacyclic.coeffs_add, Pi.add_apply]
    split_ifs
    · have : (0 : ℤ) ≤ (sk₁ : ℤ) + (sk₂ : ℤ) := by positivity
      rw [abs_of_nonneg this]
      exact_mod_cast hsum
    · simp
  have hpoly : decPoly = encodeConstPoly n (sk₁ : ℤ) + encodeConstPoly n (sk₂ : ℤ) :=
    bfv_homomorphic_add_exact ht hq a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁
      (encodeConstPoly n sk₁) (encodeConstPoly n sk₂) hmsg hnoise hnowrap
  have hskZ : skZ = sk₁ + sk₂ := by
    simp only [skZ, hpoly, encodeConstPoly, Negacyclic.coeffs_add, Pi.add_apply, ↓reduceIte]
    omega
  have hpk : heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ (sk₂ • G) := by
    rw [heDKSAPBobPublicKey, hskZ, add_smul, heDKSAPAlicePublicKey]
  exact ⟨hskZ, hpk, congrArg pkToAddress hpk⟩

/-- **Section V.B & VI.A (FHE-DKSAP with BFV, multi-limb base-`B` polynomial encoding)**
(`main.tex`, lines 600–648):
representing large secret keys `sk₁, sk₂ : ℕ` via limb polynomials `p₁, p₂ ∈ Negacyclic ℤ n`
with `evalRadixPoly B p₁ = sk₁`, `evalRadixPoly B p₂ = sk₂`, coefficient sum bounded by `t`,
BFV noise bound `‖e'‖_∞ < q / (2 * t) - t`, and no mod-`q` wraparound recovers
`sk_z = sk₁ + sk₂`, the stealth public key `PK_z = sk₁ • G + sk₂ • G`, and the stealth
address `SA`. -/
theorem fheDKSAP_bfv_radix_correctness {E Addr : Type*} [AddCommMonoid E]
    {n q t B : ℕ} (ht : 0 < t) (hq : 0 < q)
    (G : E) (pkToAddress : E → Addr)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ p₁ p₂ : Negacyclic ℤ n)
    (sk₁ sk₂ : ℕ)
    (hp₁ : evalRadixPoly B p₁ = (sk₁ : ℤ))
    (hp₂ : evalRadixPoly B p₂ = (sk₂ : ℤ))
    (hmsg : ∀ i : Fin n, |(p₁ + p₂).coeffs i| ≤ (t : ℤ))
    (hnoise : ∀ i : Fin n,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ))
    (hnowrap : ∀ i : Fin n,
      0 ≤ (bfvDelta q t : ℤ) * (p₁ + p₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i ∧
      (bfvDelta q t : ℤ) * (p₁ + p₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i < (q : ℤ)) :
    let cast := negacyclicIntCast n q
    let pk := bfvKeyGen (cast a) (cast s) (cast e)
    let c₁ := bfvEncrypt t pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast p₁)
    let c₂ := bfvEncrypt t pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast p₂)
    let decPoly := bfvDecryptPoly t (fun z => (z.val : ℤ)) (cast s) (bfvAdd c₁ c₂)
    let skZ := (evalRadixPoly B decPoly).toNat
    skZ = sk₁ + sk₂ ∧
      heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ (sk₂ • G) ∧
      heDKSAPBobAddress pkToAddress G skZ = heDKSAPAliceAddress pkToAddress G sk₁ (sk₂ • G) := by
  intro cast pk c₁ c₂ decPoly skZ
  have hpoly : decPoly = p₁ + p₂ :=
    bfv_homomorphic_add_exact ht hq a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ p₁ p₂ hmsg hnoise hnowrap
  have hskZ : skZ = sk₁ + sk₂ := by
    simp only [skZ, hpoly, evalRadixPoly_add, hp₁, hp₂]
    omega
  have hpk : heDKSAPBobPublicKey G skZ = heDKSAPAlicePublicKey G sk₁ (sk₂ • G) := by
    rw [heDKSAPBobPublicKey, hskZ, add_smul, heDKSAPAlicePublicKey]
  exact ⟨hskZ, hpk, congrArg pkToAddress hpk⟩

/-- Non-degenerate witness for `fheDKSAP_bfv_radix_correctness` on the elliptic curve
`y^2 = x^3 + 7` over `ZMod 11` with base `B = 2`, `n = 2`, `t = 3`, `q = 100`, and nonzero
limb-encoded keys `sk₁ = 1`, `sk₂ = 3`. -/
theorem fheDKSAP_bfv_nonvacuity :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (G : (secp256k1Curve (ZMod 11)).toAffine.Point)
      (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ p₁ p₂ : Negacyclic ℤ 2),
      G ≠ 0 ∧ a ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
      evalRadixPoly 2 p₁ = 1 ∧ evalRadixPoly 2 p₂ = 3 ∧
      let cast := negacyclicIntCast 2 100
      let pk := bfvKeyGen (cast a) (cast s) (cast e)
      let c₁ := bfvEncrypt 3 pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast p₁)
      let c₂ := bfvEncrypt 3 pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast p₂)
      let decPoly := bfvDecryptPoly 3 (fun z => (z.val : ℤ)) (cast s) (bfvAdd c₁ c₂)
      heDKSAPBobPublicKey G (evalRadixPoly 2 decPoly).toNat =
        heDKSAPAlicePublicKey G 1 (3 • G) := by
  have hns : (secp256k1Curve (ZMod 11)).toAffine.Nonsingular 2 2 :=
    secp256k1Curve_point_2_2_nonsingular
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let G : (secp256k1Curve (ZMod 11)).toAffine.Point := .some 2 2 hns
  let a : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![17, 23]
  let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let u₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let u₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e₁₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e₁₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
  let e₂₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
  let e₂₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let p₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let p₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
  have hp₁ : evalRadixPoly 2 p₁ = 1 := by decide
  have hp₂ : evalRadixPoly 2 p₂ = 3 := by decide
  have hmsg : ∀ i : Fin 2, |(p₁ + p₂).coeffs i| ≤ (3 : ℤ) := by
    intro i; fin_cases i <;> decide
  have hnoiseZ : ∀ i : Fin 2, |(bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i| ≤ 2 := by
    intro i; fin_cases i <;> decide
  have hnoise : ∀ i : Fin 2,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (100 : ℝ) / (2 * (3 : ℝ)) - (3 : ℝ) := by
    intro i
    have hi : |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| ≤ 2 := by
      exact_mod_cast hnoiseZ i
    linarith
  have hnowrap : ∀ i : Fin 2,
      0 ≤ (bfvDelta 100 3 : ℤ) * (p₁ + p₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i ∧
      (bfvDelta 100 3 : ℤ) * (p₁ + p₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i < (100 : ℤ) := by
    intro i; fin_cases i <;> decide
  refine ⟨G, a, s, e, u₁, u₂, e₁₀, e₁₁, e₂₀, e₂₁, p₁, p₂,
    WeierstrassCurve.Affine.Point.some_ne_zero hns, by decide, by decide, by decide,
    hp₁, hp₂, ?_⟩
  exact (fheDKSAP_bfv_radix_correctness (by decide) (by decide) G id
    a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ p₁ p₂ 1 3 hp₁ hp₂ hmsg hnoise hnowrap).2.1

end Papers.arxiv_2312_10698
