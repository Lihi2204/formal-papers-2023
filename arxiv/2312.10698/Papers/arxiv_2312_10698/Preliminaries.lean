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

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for HE-DKSAP (`arXiv:2312.10698`, Section III)

This module formalizes Sections III.A–III.C of Yuping Yan, George Shao, Dennis Song, Mason Song,
and Yaochu Jin, *"HE-DKSAP: Privacy-Preserving Stealth Address Protocol via Additively Homomorphic
Encryption"* (`arXiv:2312.10698`, `main.tex` lines 293–394):

* **Section III.A (Diffie–Hellman key exchange, Protocol 1 `\label{he}`, lines 296–309)**:
  cyclicity of `(ZMod p)ˣ` for prime `p` (`isCyclic_zmod_units_prime`), key-exchange agreement
  `(g ^ b) ^ a = (g ^ a) ^ b`, and a concrete witness for the typographical slip `Y_A^a` vs `Y_A^b`
  at line 306.
* **Section III.B (Dual-Key Stealth Address Protocol — DKSAP, Definitions 1–3 and Protocol 2,
  lines 312–334)**: stealth meta-address, spending key, viewing/scanning key, ECDH shared-secret
  agreement, stealth address correctness over any additive commutative group and over Mathlib's
  `WeierstrassCurve.Affine.Point`, plus a non-degenerate elliptic-curve witness.
* **Section III.C (Homomorphic encryption and Paillier cryptosystem, Definition 4 and
  Equations (1)–(4), lines 343–394)**: additive/multiplicative homomorphisms, the general-base
  Carmichael Paillier scheme `(p, q, g, λ, μ)`, its exact decryption correctness and additive
  homomorphism, its bridge to `CslibFrontier`'s canonical `Cslib.Crypto.Paillier`, and concrete
  non-degenerate witnesses (including a non-standard base `g = 2` for `n = 15`).
-/

public section

namespace Papers.arxiv_2312_10698

open Cslib.Crypto Cslib.Crypto.Paillier

/-! ### Section III.A: Diffie–Hellman Key Exchange Protocol -/

/-- For every prime `p`, the multiplicative unit group `(ZMod p)ˣ` is cyclic
(`main.tex`, Section III.A, line 297). -/
theorem isCyclic_zmod_units_prime {p : ℕ} (hp : p.Prime) : IsCyclic (ZMod p)ˣ :=
  ZMod.isCyclic_units_prime hp

/-- For every prime `p`, there exists a generator `g ∈ (ZMod p)ˣ` whose powers
`1, g, g ^ 2, ..., g ^ (p - 2)` enumerate all of `(ZMod p)ˣ`
(`main.tex`, Section III.A, line 297). -/
theorem exists_generator_zmod_units_prime {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, ∃ k < p - 1, g ^ k = x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := isCyclic_zmod_units_prime hp
  refine ⟨g, fun x => ?_⟩
  obtain ⟨k, hk⟩ := hg x
  let m : ℕ := p - 1
  have hord_pos : 0 < m := Nat.sub_pos_of_lt hp.one_lt
  have hgp : g ^ m = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = m := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    simpa only [hcard] using pow_card_eq_one (x := g)
  refine ⟨(k % (m : ℤ)).toNat, ?_, ?_⟩
  · have hmod := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < (m : ℤ))
    omega
  · have hnonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
    have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) :=
      (Int.mul_ediv_add_emod k (m : ℤ)).symm
    have hgk : g ^ k = x := hk
    rw [← hgk]
    conv_rhs => rw [hdiv, zpow_add, zpow_mul]
    rw [zpow_natCast, hgp, one_zpow, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]

/-- Diffie–Hellman public key `g ^ sk` in a monoid `G` (`main.tex`, Protocol 1, steps b–c). -/
@[expose] def dhPublicKey {G : Type*} [Monoid G] (g : G) (sk : ℕ) : G :=
  g ^ sk

/-- Diffie–Hellman shared-key derivation `peerPub ^ sk` (`main.tex`, Protocol 1, step d). -/
@[expose] def dhSharedSecret {G : Type*} [Monoid G] (peerPub : G) (sk : ℕ) : G :=
  peerPub ^ sk

/-- **Protocol 1 (Diffie–Hellman key agreement)** (`main.tex`, lines 299–309):
Alice's `(g ^ b) ^ a` and Bob's `(g ^ a) ^ b` both equal `g ^ (a * b)`. -/
theorem dh_key_agreement {G : Type*} [Monoid G] (g : G) (a b : ℕ) :
    dhSharedSecret (dhPublicKey g b) a = g ^ (a * b) ∧
      dhSharedSecret (dhPublicKey g a) b = g ^ (a * b) ∧
      dhSharedSecret (dhPublicKey g b) a = dhSharedSecret (dhPublicKey g a) b := by
  have hA : dhSharedSecret (dhPublicKey g b) a = g ^ (a * b) := by
    simp only [dhSharedSecret, dhPublicKey, ← pow_mul, mul_comm]
  have hB : dhSharedSecret (dhPublicKey g a) b = g ^ (a * b) := by
    simp only [dhSharedSecret, dhPublicKey, ← pow_mul]
  exact ⟨hA, hB, hA.trans hB.symm⟩

/-- **Protocol 1 specialization to `(ZMod p)ˣ`** (`main.tex`, lines 299–309). -/
theorem dh_key_agreement_zmod {p : ℕ} (g : (ZMod p)ˣ) (a b : ℕ) :
    dhSharedSecret (dhPublicKey g b) a = dhSharedSecret (dhPublicKey g a) b :=
  (dh_key_agreement g a b).2.2

/-- Counterexample witnessing the typographical slip in Protocol 1 step d (`main.tex`, line 306),
which prints `Y_B^a` and `Y_A^a` instead of `Y_B^a` and `Y_A^b`: in `(ZMod 5)ˣ` with generator
`g = 2`, `a = 1`, `b = 2`, we have `Y_B^a ≠ Y_A^a`. -/
theorem dh_literal_step_d_counterexample :
    ∃ (g : (ZMod 5)ˣ) (a b : ℕ),
      dhSharedSecret (dhPublicKey g b) a ≠ dhSharedSecret (dhPublicKey g a) a := by
  refine ⟨ZMod.unitOfCoprime 2 (by decide), 1, 2, ?_⟩
  decide

/-! ### Section III.B: Dual-Key Stealth Address Protocol (DKSAP) -/

/-- **Definition 1 (Stealth meta-address)** (`main.tex`, lines 315–317):
a pair `(V_b, S_b)` of scan and spend public keys in an additive group `E`. -/
@[ext] structure StealthMetaAddress (E : Type*) where
  /-- The recipient's public scan/viewing key `V_b = v_b • G`. -/
  scanPublicKey : E
  /-- The recipient's public spending key `S_b = s_b • G`. -/
  spendPublicKey : E

/-- **Definitions 2 and 3 (Spending key and Viewing/Scanning key)** (`main.tex`, lines 318–323):
a recipient's private dual-key pair `(v_b, s_b)`. -/
@[ext] structure DKSAPReceiverKeys where
  /-- Viewing / scan private key `v_b` used to identify incoming stealth payments. -/
  scanPrivateKey : ℕ
  /-- Spending private key `s_b` used to derive the ephemeral stealth spending key. -/
  spendPrivateKey : ℕ

/-- Derive the recipient's stealth meta-address `(v_b • G, s_b • G)` from its dual private keys
(`main.tex`, Protocol 2, step 1, line 327). -/
@[expose] def DKSAPReceiverKeys.metaAddress {E : Type*} [AddCommMonoid E]
    (keys : DKSAPReceiverKeys) (G : E) : StealthMetaAddress E where
  scanPublicKey := keys.scanPrivateKey • G
  spendPublicKey := keys.spendPrivateKey • G

/-- Sender's ephemeral public key `R_a = r_a • G` (`main.tex`, Protocol 2, step 2, line 328). -/
@[expose] def dksapEphemeralPublicKey {E : Type*} [AddCommMonoid E] (G : E) (rA : ℕ) : E :=
  rA • G

/-- Sender's ECDH shared point `r_a • V_b` (`main.tex`, Protocol 2, step 3, line 329). -/
@[expose] def dksapSenderSharedPoint {E : Type*} [AddCommMonoid E]
    (metaAddr : StealthMetaAddress E) (rA : ℕ) : E :=
  rA • metaAddr.scanPublicKey

/-- Receiver's ECDH shared point `v_b • R_a` (`main.tex`, Protocol 2, step 3, line 329). -/
@[expose] def dksapReceiverSharedPoint {E : Type*} [AddCommMonoid E]
    (keys : DKSAPReceiverKeys) (ephemeralPub : E) : E :=
  keys.scanPrivateKey • ephemeralPub

/-- Sender's one-time destination stealth public key `T_a = c_{AB} • G + S_b`
(`main.tex`, Protocol 2, step 4, line 330). -/
@[expose] def dksapSenderStealthPublicKey {E : Type*} [AddCommMonoid E]
    (G : E) (metaAddr : StealthMetaAddress E) (cAB : ℕ) : E :=
  cAB • G + metaAddr.spendPublicKey

/-- Receiver's ephemeral stealth private key `t_a = c_{AB} + s_b`
(`main.tex`, Protocol 2, step 5, line 331). -/
@[expose] def dksapReceiverStealthPrivateKey (keys : DKSAPReceiverKeys) (cAB : ℕ) : ℕ :=
  cAB + keys.spendPrivateKey

/-- **Protocol 2, Step 3 (DKSAP ECDH shared-point agreement)** (`main.tex`, line 329):
`r_a • V_b = v_b • R_a = (r_a * v_b) • G`. -/
theorem dksap_sharedPoint_eq {E : Type*} [AddCommMonoid E]
    (G : E) (keys : DKSAPReceiverKeys) (rA : ℕ) :
    dksapSenderSharedPoint (keys.metaAddress G) rA = (rA * keys.scanPrivateKey) • G ∧
      dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA) =
        (rA * keys.scanPrivateKey) • G ∧
      dksapSenderSharedPoint (keys.metaAddress G) rA =
        dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA) := by
  have hA : dksapSenderSharedPoint (keys.metaAddress G) rA = (rA * keys.scanPrivateKey) • G := by
    simp only [dksapSenderSharedPoint, DKSAPReceiverKeys.metaAddress, smul_smul]
  have hB : dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA) =
      (rA * keys.scanPrivateKey) • G := by
    simp only [dksapReceiverSharedPoint, dksapEphemeralPublicKey, smul_smul, mul_comm]
  exact ⟨hA, hB, hA.trans hB.symm⟩

/-- **Protocol 2, Step 3 (DKSAP hashed shared secret)** (`main.tex`, line 329):
for any hash function `H : E → ℕ`, sender and receiver derive the same shared secret `c_{AB}`. -/
theorem dksap_sharedSecret_eq {E : Type*} [AddCommMonoid E]
    (G : E) (keys : DKSAPReceiverKeys) (H : E → ℕ) (rA : ℕ) :
    H (dksapSenderSharedPoint (keys.metaAddress G) rA) =
      H (dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA)) :=
  congrArg H (dksap_sharedPoint_eq G keys rA).2.2

/-- **Protocol 2, Steps 4–5 (DKSAP stealth address correctness)** (`main.tex`, lines 330–331):
the destination stealth public key `T_a = c_{AB} • G + S_b` computed by the sender equals
`(c_{AB} + s_b) • G`, the public key corresponding to the receiver's stealth private key
`t_a = c_{AB} + s_b`. -/
theorem dksap_correctness {E : Type*} [AddCommMonoid E]
    (G : E) (keys : DKSAPReceiverKeys) (H : E → ℕ) (rA : ℕ) :
    let cA := H (dksapSenderSharedPoint (keys.metaAddress G) rA)
    let cB := H (dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA))
    dksapSenderStealthPublicKey G (keys.metaAddress G) cA =
      dksapReceiverStealthPrivateKey keys cB • G := by
  dsimp only
  rw [dksap_sharedSecret_eq G keys H rA, dksapSenderStealthPublicKey,
    DKSAPReceiverKeys.metaAddress, dksapReceiverStealthPrivateKey, add_smul]

/-- **Protocol 2 instantiated on an elliptic curve `E(K)`** (`main.tex`, lines 314, 324–334):
DKSAP correctness holds directly on Mathlib's affine elliptic-curve group `W.toAffine.Point`. -/
theorem dksap_ellipticCurve_correctness {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (G : W.toAffine.Point)
    (keys : DKSAPReceiverKeys) (H : W.toAffine.Point → ℕ) (rA : ℕ) :
    let cA := H (dksapSenderSharedPoint (keys.metaAddress G) rA)
    let cB := H (dksapReceiverSharedPoint keys (dksapEphemeralPublicKey G rA))
    dksapSenderStealthPublicKey G (keys.metaAddress G) cA =
      dksapReceiverStealthPrivateKey keys cB • G :=
  dksap_correctness G keys H rA

/-- The short Weierstrass curve `y^2 = x^3 + 7` over any commutative ring `R`
(the defining equation of `secp256k1`, `main.tex`, Section IV.B, line 485). -/
@[expose] def secp256k1Curve (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := 7

/-- Point negation `y`-coordinate on `secp256k1Curve R` is `-y`. -/
theorem secp256k1Curve_negY {R : Type*} [CommRing R] (x y : R) :
    (secp256k1Curve R).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, secp256k1Curve]

/-- The affine point `(2, 2)` is nonsingular on `secp256k1Curve (ZMod 11)`. -/
theorem secp256k1Curve_point_2_2_nonsingular :
    (secp256k1Curve (ZMod 11)).toAffine.Nonsingular 2 2 := by
  have heq : (secp256k1Curve (ZMod 11)).toAffine.Equation 2 2 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (2 : ZMod 11) ^ 2 + 0 * 2 * 2 + 0 * 2 = 2 ^ 3 + 0 * 2 ^ 2 + 0 * 2 + 7
    decide
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, Or.inr ?_⟩
  simp only [secp256k1Curve]
  decide

/-- Non-degenerate witness on the elliptic curve `y^2 = x^3 + 7` over `ZMod 11`: the affine point
`(2, 2)` is a nonzero nonsingular point, and DKSAP recovers the same stealth public key. -/
theorem dksap_ellipticCurve_nonvacuity :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (G : (secp256k1Curve (ZMod 11)).toAffine.Point) (keys : DKSAPReceiverKeys)
      (rA : ℕ), G ≠ 0 ∧ keys.scanPrivateKey ≠ 0 ∧ keys.spendPrivateKey ≠ 0 ∧ rA ≠ 0 ∧
      dksapSenderStealthPublicKey G (keys.metaAddress G) 3 =
        dksapReceiverStealthPrivateKey keys 3 • G := by
  have heq : (secp256k1Curve (ZMod 11)).toAffine.Equation 2 2 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (2 : ZMod 11) ^ 2 + 0 * 2 * 2 + 0 * 2 = 2 ^ 3 + 0 * 2 ^ 2 + 0 * 2 + 7
    decide
  have hns : (secp256k1Curve (ZMod 11)).toAffine.Nonsingular 2 2 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨heq, Or.inr ?_⟩
    simp only [secp256k1Curve]
    decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let G : (secp256k1Curve (ZMod 11)).toAffine.Point := .some 2 2 hns
  refine ⟨G, ⟨3, 5⟩, 7, WeierstrassCurve.Affine.Point.some_ne_zero hns, by decide, by decide,
    by decide, ?_⟩
  simpa [dksapSenderStealthPublicKey, DKSAPReceiverKeys.metaAddress,
    dksapReceiverStealthPrivateKey] using (add_smul 3 5 G).symm

/-! ### Section III.C: Homomorphic Encryption and General Paillier Cryptosystem -/

/-- **Definition 4 (Homomorphic function)** (`main.tex`, lines 346–349):
`f : A → B` preserves binary operations `opA` and `opB` if `f (opA x y) = opB (f x) (f y)`. -/
def IsOperationHom {A B : Type*} (opA : A → A → A) (opB : B → B → B) (f : A → B) : Prop :=
  ∀ x y : A, f (opA x y) = opB (f x) (f y)

/-- Additive homomorphism specialization of Definition 4 (`main.tex`, line 348). -/
def IsAdditiveHom {A B : Type*} [Add A] [Add B] (f : A → B) : Prop :=
  IsOperationHom (· + ·) (· + ·) f

/-- Multiplicative homomorphism specialization of Definition 4 (`main.tex`, line 348). -/
def IsMultiplicativeHom {A B : Type*} [Mul A] [Mul B] (f : A → B) : Prop :=
  IsOperationHom (· * ·) (· * ·) f

/-- `IsAdditiveHom` agrees with Mathlib's `AddHom` preservation law. -/
theorem isAdditiveHom_iff {A B : Type*} [Add A] [Add B] (f : A → B) :
    IsAdditiveHom f ↔ ∀ x y : A, f (x + y) = f x + f y :=
  Iff.rfl

/-- `IsMultiplicativeHom` agrees with Mathlib's `MulHom` preservation law. -/
theorem isMultiplicativeHom_iff {A B : Type*} [Mul A] [Mul B] (f : A → B) :
    IsMultiplicativeHom f ↔ ∀ x y : A, f (x * y) = f x * f y :=
  Iff.rfl

/-- **General Paillier key parameters** (`main.tex`, Section III.C, Key generation steps 1–6,
lines 357–364): two distinct primes `p, q` with `gcd(p * q, (p - 1) * (q - 1)) = 1`,
`n = p * q`, Carmichael exponent `λ = lcm(p - 1, q - 1)`, and a base `g ∈ (ZMod (n ^ 2))ˣ`
such that `L(g ^ λ mod n ^ 2)` is invertible modulo `n`. -/
@[ext] structure PaillierKeyParams where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness `p ≠ q` (required so `p` and `q` are coprime and `λ(n) = lcm(p-1, q-1)`). -/
  hne : p ≠ q
  /-- Paillier coprimality condition `gcd(p * q, (p - 1) * (q - 1)) = 1` (`main.tex`, line 358). -/
  hcop : (p * q).Coprime ((p - 1) * (q - 1))
  /-- Public base `g ∈ (ZMod (n ^ 2))ˣ` (`main.tex`, line 360). -/
  g : (ZMod ((p * q) ^ 2))ˣ
  /-- Existence of modular inverse `μ = L(g ^ λ mod n ^ 2)⁻¹ mod n` (`main.tex`, line 361). -/
  hgUnit : IsUnit (logOneAdd (p * q) ((g ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) :
    ZMod ((p * q) ^ 2)))

namespace PaillierKeyParams

/-- The Paillier RSA modulus `n = p * q` (`main.tex`, line 359). -/
abbrev modulus (k : PaillierKeyParams) : ℕ := k.p * k.q

/-- The Carmichael exponent `λ = lcm(p - 1, q - 1)` (`main.tex`, line 359). -/
abbrev lambda (k : PaillierKeyParams) : ℕ := Nat.lcm (k.p - 1) (k.q - 1)

/-- The Paillier modulus `n = p * q` is strictly greater than `1`. -/
theorem one_lt_modulus (k : PaillierKeyParams) : 1 < k.modulus := by
  have hp2 : 2 ≤ k.p := k.hp.two_le
  have hq2 : 2 ≤ k.q := k.hq.two_le
  change 1 < k.p * k.q
  nlinarith

instance instNeZeroModulus (k : PaillierKeyParams) : NeZero k.modulus :=
  ⟨by have := k.one_lt_modulus; omega⟩

instance instNeZeroModulusSq (k : PaillierKeyParams) : NeZero (k.modulus ^ 2) :=
  ⟨pow_ne_zero 2 (NeZero.ne k.modulus)⟩

/-- The Carmichael function of `n = p * q` for distinct primes equals `lcm(p - 1, q - 1)`. -/
theorem carmichael_modulus_eq_lambda (k : PaillierKeyParams) :
    ArithmeticFunction.carmichael k.modulus = k.lambda := by
  have hpq : k.p.Coprime k.q := (Nat.coprime_primes k.hp k.hq).mpr k.hne
  rw [modulus, ArithmeticFunction.carmichael_mul hpq,
    ArithmeticFunction.carmichael_of_prime k.hp,
    ArithmeticFunction.carmichael_of_prime k.hq]

/-- The public base logarithm `L(g ^ λ mod n ^ 2) ∈ ZMod n`. -/
@[expose] def baseLog (k : PaillierKeyParams) : ZMod k.modulus :=
  logOneAdd k.modulus ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))

/-- The secret decryption multiplier `μ = L(g ^ λ mod n ^ 2)⁻¹ ∈ ZMod n`
(`main.tex`, line 361). -/
@[expose] noncomputable def mu (k : PaillierKeyParams) : ZMod k.modulus :=
  ((k.hgUnit.unit⁻¹ : (ZMod k.modulus)ˣ) : ZMod k.modulus)

/-- `baseLog * mu = 1` in `ZMod n`. -/
theorem baseLog_mul_mu (k : PaillierKeyParams) : k.baseLog * k.mu = 1 := by
  change (k.hgUnit.unit : ZMod k.modulus) * ((k.hgUnit.unit⁻¹ : (ZMod k.modulus)ˣ) : _) = 1
  exact_mod_cast Units.mul_inv k.hgUnit.unit

/-- Any residue `x ∈ ZMod (n ^ 2)` reducing to `1` modulo `n` lies in the subgroup
`⟨1 + n⟩` and equals `1 + L(x) * n`. -/
private theorem eq_one_add_logOneAdd_mul {N : ℕ} [NeZero N] (hN : 1 < N)
    {x : ZMod (N ^ 2)} (hx : ZMod.castHom (dvd_pow_self N two_ne_zero) (ZMod N) x = 1) :
    x = 1 + ((logOneAdd N x).val : ZMod (N ^ 2)) * N := by
  have hmod1 : x.val % N = 1 := by
    have hcast : ((x.val : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      have hx' := hx
      rw [← ZMod.natCast_zmod_val x, map_natCast] at hx'
      simpa only [Nat.cast_one] using hx'
    have hmeq : x.val ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff x.val 1 N).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt hN] at hmeq
    exact hmeq
  have hdiv_lt : x.val / N < N := by
    have hxlt : x.val < N * N := by simpa only [sq] using ZMod.val_lt x
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hsub_div : (x.val - 1) / N = x.val / N := by
    have hdecomp : x.val = N * (x.val / N) + 1 := by
      have hdm := Nat.div_add_mod x.val N
      omega
    have hpos : 0 < N := by omega
    conv_lhs => rw [hdecomp]
    rw [Nat.add_sub_cancel, Nat.mul_div_right _ hpos]
  have hlog : (logOneAdd N x).val = x.val / N := by
    rw [logOneAdd, hsub_div, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  rw [hlog]
  have hdecomp : x.val = 1 + x.val / N * N := by
    have hdm := Nat.div_add_mod x.val N
    nlinarith
  conv_lhs => rw [← ZMod.natCast_zmod_val x, hdecomp]
  push_cast
  rfl

/-- Raising any unit `u ∈ (ZMod (n ^ 2))ˣ` to `λ = lcm(p - 1, q - 1)` lands in the subgroup
generated by `1 + n`: `u ^ λ = (1 + n) ^ L(u ^ λ)`. -/
theorem pow_lambda_eq_oneAddPowHom (k : PaillierKeyParams) (u : (ZMod (k.modulus ^ 2))ˣ) :
    u ^ k.lambda = oneAddPowHom k.modulus
      (Multiplicative.ofAdd (logOneAdd k.modulus ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) :
        ZMod (k.modulus ^ 2)))) := by
  have hred : ZMod.castHom (dvd_pow_self k.modulus two_ne_zero) (ZMod k.modulus)
      ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) = 1 := by
    let uBar : (ZMod k.modulus)ˣ := ZMod.unitsMap (dvd_pow_self k.modulus two_ne_zero) u
    have hpow1 : uBar ^ k.lambda = 1 := by
      rw [← k.carmichael_modulus_eq_lambda]
      exact ArithmeticFunction.pow_carmichael uBar
    have hval := congrArg Units.val hpow1
    simp only [uBar, Units.val_pow_eq_pow_val, Units.val_one, ZMod.unitsMap_val] at hval
    rw [Units.val_pow_eq_pow_val, map_pow, ZMod.castHom_apply]
    exact hval
  ext
  rw [oneAddPowHom_apply, toAdd_ofAdd]
  conv_rhs => rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
  exact eq_one_add_logOneAdd_mul k.one_lt_modulus hred

/-- Raising any `n`-th power `r ^ n` (`r ∈ (ZMod n)ˣ`) to `λ = lcm(p - 1, q - 1)` gives `1`
in `(ZMod (n ^ 2))ˣ`. -/
theorem powSelfHom_pow_lambda (k : PaillierKeyParams) (r : (ZMod k.modulus)ˣ) :
    powSelfHom k.modulus r ^ k.lambda = 1 := by
  rw [← map_pow, ← k.carmichael_modulus_eq_lambda, ArithmeticFunction.pow_carmichael, map_one]

/-- **Equation (1) (General Paillier encryption)** (`main.tex`, line 372):
`c = g ^ m * r ^ n mod n ^ 2` for `m ∈ ZMod n` and `r ∈ (ZMod n)ˣ`. -/
@[expose] def encrypt (k : PaillierKeyParams) (m : ZMod k.modulus)
    (r : (ZMod k.modulus)ˣ) : (ZMod (k.modulus ^ 2))ˣ :=
  k.g ^ m.val * powSelfHom k.modulus r

/-- **Equations (2)–(3) (General Paillier decryption)** (`main.tex`, lines 381–385):
`m = L(c ^ λ mod n ^ 2) * μ mod n`. -/
@[expose] noncomputable def decrypt (k : PaillierKeyParams)
    (c : (ZMod (k.modulus ^ 2))ˣ) : ZMod k.modulus :=
  logOneAdd k.modulus ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) * k.mu

/-- **Exact decryption correctness of general Paillier** (`main.tex`, Section III.C, Eqs. (1)–(3),
lines 366–387): for every plaintext `m ∈ ZMod n` and randomizer `r ∈ (ZMod n)ˣ`,
`decrypt (encrypt m r) = m`. -/
theorem decrypt_encrypt (k : PaillierKeyParams) (m : ZMod k.modulus)
    (r : (ZMod k.modulus)ˣ) :
    k.decrypt (k.encrypt m r) = m := by
  have hc : (k.encrypt m r) ^ k.lambda =
      oneAddPowHom k.modulus (Multiplicative.ofAdd (m * k.baseLog)) := by
    rw [encrypt, mul_pow (k.g ^ m.val) (powSelfHom k.modulus r) k.lambda,
      k.powSelfHom_pow_lambda, mul_one,
      ← pow_mul k.g m.val k.lambda, mul_comm m.val k.lambda, pow_mul k.g k.lambda m.val,
      k.pow_lambda_eq_oneAddPowHom k.g, ← map_pow]
    congr 1
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rfl
  rw [decrypt, hc, logOneAdd_oneAddPowHom k.one_lt_modulus, toAdd_ofAdd,
    mul_assoc, k.baseLog_mul_mu, mul_one]

/-- **Equation (4) (Additive homomorphism of general Paillier)** (`main.tex`, line 392):
multiplying encryptions of `m₁` and `m₂` modulo `n ^ 2` yields an encryption of `m₁ + m₂`
modulo `n` (with combined unit randomizer), and decrypts to `m₁ + m₂`. -/
theorem encrypt_mul_eq (k : PaillierKeyParams) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.encrypt m₁ r₁ * k.encrypt m₂ r₂ =
      k.encrypt (m₁ + m₂)
        (r₁ * r₂ * (ZMod.unitsMap (dvd_pow_self k.modulus two_ne_zero) k.g) ^
          ((m₁.val + m₂.val) / k.modulus)) := by
  have hdecomp : m₁.val + m₂.val = (m₁ + m₂).val + k.modulus * ((m₁.val + m₂.val) / k.modulus) := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (m₁.val + m₂.val) k.modulus).symm
  simp only [encrypt, map_mul, map_pow, powSelfHom_unitsMap]
  calc k.g ^ m₁.val * powSelfHom k.modulus r₁ * (k.g ^ m₂.val * powSelfHom k.modulus r₂)
      = k.g ^ (m₁.val + m₂.val) * (powSelfHom k.modulus r₁ * powSelfHom k.modulus r₂) := by
        rw [pow_add, mul_mul_mul_comm]
    _ = k.g ^ (m₁ + m₂).val * (powSelfHom k.modulus r₁ * powSelfHom k.modulus r₂ *
          (k.g ^ k.modulus) ^ ((m₁.val + m₂.val) / k.modulus)) := by
        conv_lhs => rw [hdecomp]
        rw [pow_add, pow_mul, mul_assoc, mul_comm ((k.g ^ k.modulus) ^ _)]

/-- **Equation (4) decryption form** (`main.tex`, line 392): the product of general Paillier
ciphertexts of `m₁` and `m₂` decrypts to `m₁ + m₂` in `ZMod n`. -/
theorem decrypt_mul_encrypt (k : PaillierKeyParams) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.decrypt (k.encrypt m₁ r₁ * k.encrypt m₂ r₂) = m₁ + m₂ := by
  rw [k.encrypt_mul_eq, k.decrypt_encrypt]

/-- Construct canonical `PaillierKeyParams` with base `g = 1 + N` from any `CslibFrontier`
balanced modulus description `d : BalancedModulus.Desc`. -/
@[expose] def ofBalancedDesc (d : BalancedModulus.Desc) : PaillierKeyParams where
  p := d.p
  q := d.q
  hp := d.2.prime_fst
  hq := d.2.prime_snd
  hne := d.2.fst_ne_snd
  hcop := by simpa only [← d.totient_eq] using d.coprime_totient
  g := oneAddUnit d.modulus
  hgUnit := by
    have hlog : logOneAdd d.modulus
        ((oneAddUnit d.modulus ^ Nat.lcm (d.p - 1) (d.q - 1) : (ZMod (d.modulus ^ 2))ˣ) :
          ZMod (d.modulus ^ 2)) = (Nat.lcm (d.p - 1) (d.q - 1) : ZMod d.modulus) := by
      rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow,
        logOneAdd_one_add_natCast_mul d.one_lt_modulus]
    rw [hlog]
    have hlcm_dvd : Nat.lcm (d.p - 1) (d.q - 1) ∣ d.modulus.totient := by
      rw [← d.totient_eq]
      exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hcop_lcm : d.modulus.Coprime (Nat.lcm (d.p - 1) (d.q - 1)) :=
      d.coprime_totient.coprime_dvd_right hlcm_dvd
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_lcm.symm

/-- On every ciphertext in the support of `Cslib.Crypto.paillierEncrypt`, general Carmichael
decryption for `ofBalancedDesc d` agrees with `CslibFrontier`'s totient decryption
`Cslib.Crypto.paillierDecrypt`. -/
theorem decrypt_ofBalancedDesc_eq (d : BalancedModulus.Desc) {m : ZMod d.modulus}
    {c : (ZMod (d.modulus ^ 2))ˣ}
    (hc : c ∈ (Cslib.ProbComp.eval (paillierEncrypt d.modulus m)).support) :
    (ofBalancedDesc d).decrypt c = paillierDecrypt d.modulus d.modulus.totient c := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.mp hc
  rw [paillierDecrypt_oneAddPowHom_mul d.coprime_totient]
  exact (ofBalancedDesc d).decrypt_encrypt m r

end PaillierKeyParams

private theorem unit_ne_oneAddUnit {N : ℕ} [NeZero N] (hN : 1 < N)
    (u : (ZMod (N ^ 2))ˣ) (a : ℕ) (hlt : a < N + 1)
    (hu : (u : ZMod (N ^ 2)) = (a : ZMod (N ^ 2))) :
    u ≠ oneAddUnit N := by
  intro h
  have hv := congrArg (fun v : (ZMod (N ^ 2))ˣ => (v : ZMod (N ^ 2)).val) h
  rw [hu, coe_oneAddUnit, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by nlinarith : a < N ^ 2),
    show (1 + (N : ZMod (N ^ 2))) = 1 + ((1 : ℕ) : ZMod (N ^ 2)) * N by simp,
    ZMod.val_one_add_natCast_mul hN 1, Nat.mod_eq_of_lt hN, one_mul] at hv
  omega

/-- Non-degenerate witness for general Paillier with `p = 3, q = 5, n = 15, λ = 4` and
non-standard generator `g = 2 ≠ 1 + n`, verifying both decryption and additive homomorphism. -/
theorem paillierKeyParams_nonvacuity :
    ∃ (k : PaillierKeyParams) (m₁ m₂ : ZMod k.modulus) (r₁ r₂ : (ZMod k.modulus)ˣ),
      k.modulus = 15 ∧ k.g ≠ oneAddUnit k.modulus ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      k.decrypt (k.encrypt m₁ r₁) = m₁ ∧
      k.decrypt (k.encrypt m₁ r₁ * k.encrypt m₂ r₂) = m₁ + m₂ := by
  let g0 : (ZMod ((3 * 5) ^ 2))ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hg0Val : (g0 : ZMod ((3 * 5) ^ 2)) = (2 : ℕ) := ZMod.coe_unitOfCoprime 2 _
  have hgUnit : IsUnit (logOneAdd (3 * 5)
      (((g0 ^ Nat.lcm (3 - 1) (5 - 1) : (ZMod ((3 * 5) ^ 2))ˣ) : ZMod ((3 * 5) ^ 2)))) := by
    unfold logOneAdd
    rw [ZMod.isUnit_iff_coprime]
    decide
  let k : PaillierKeyParams :=
    { p := 3
      q := 5
      hp := by decide
      hq := by decide
      hne := by decide
      hcop := by decide
      g := g0
      hgUnit := hgUnit }
  have h2 : Nat.Coprime 2 k.modulus := by change Nat.Coprime 2 (3 * 5); decide
  have h7 : Nat.Coprime 7 k.modulus := by change Nat.Coprime 7 (3 * 5); decide
  have hgne : k.g ≠ oneAddUnit k.modulus :=
    unit_ne_oneAddUnit k.one_lt_modulus k.g 2 (by change 2 < 3 * 5 + 1; omega) hg0Val
  have hm1 : (4 : ZMod k.modulus) ≠ 0 := by change (4 : ZMod (3 * 5)) ≠ 0; decide
  have hm2 : (9 : ZMod k.modulus) ≠ 0 := by change (9 : ZMod (3 * 5)) ≠ 0; decide
  refine ⟨k, 4, 9, ZMod.unitOfCoprime 2 h2, ZMod.unitOfCoprime 7 h7,
    rfl, hgne, hm1, hm2, k.decrypt_encrypt _ _, k.decrypt_mul_encrypt _ _ _ _⟩

/-- Witness showing that `gcd(p * q, (p - 1) * (q - 1)) = 1` alone does not imply `p ≠ q`
(`main.tex`, Section III.C, Key generation step 1, line 358): `p = q = 3` satisfies primality
and `gcd(9, 4) = 1`. -/
theorem paillier_coprime_not_implies_distinct_primes :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p * q).Coprime ((p - 1) * (q - 1)) ∧ p = q :=
  ⟨3, 3, by decide, by decide, by decide, rfl⟩

end Papers.arxiv_2312_10698
