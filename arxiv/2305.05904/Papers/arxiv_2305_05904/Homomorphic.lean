module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimish Jain, Aswani Kumar Cherukuri,
   "Revisiting Fully Homomorphic Encryption Schemes", arXiv:2305.05904,
   https://arxiv.org/abs/2305.05904. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units

/-!
# Algebraic Homomorphic Encryption and Multiplicative Homomorphism of RSA

Formalizes the algebraic framework of Section 2.1 (`paper.md:34-87`) and the client-server
homomorphic evaluation identity of Section 2.3.2 (`paper.md:118-122`) of *Revisiting Fully
Homomorphic Encryption Schemes* (`arXiv:2305.05904`), reusing the canonical RSA definitions
`Cslib.Crypto.rsaEval`, `Cslib.Crypto.RSAPublicKey`, `Cslib.Crypto.RSADesc`, and
`Cslib.Crypto.rsaEval_bijective_units` from `CslibFrontier.Crypto.Computational.RSATrapdoor`.

## Main definitions

* `Papers.arxiv_2305_05904.EncryptionScheme`: a deterministic encryption/decryption pair
  `(P, C, K, E, D)` over plaintext space `P`, ciphertext space `C`, and key space `K`.
* `Papers.arxiv_2305_05904.EncryptionScheme.IsCorrect`: decryption inverts encryption.
* `Papers.arxiv_2305_05904.EncryptionScheme.IsHomomorphic` / `IsAddHomomorphic`:
  homomorphic encryption property `E_k(a) ★ E_k(b) = E_k(a ★ b)`.
* `Papers.arxiv_2305_05904.rsaZModScheme` and `Papers.arxiv_2305_05904.rsaUnitsScheme`:
  textbook RSA instantiated as an `EncryptionScheme` over `ZMod desc.modulus` and
  `(ZMod desc.modulus)ˣ`.

## Main results

* `Papers.arxiv_2305_05904.EncryptionScheme.isHomomorphic_iff_exists_monoidHom`:
  equivalence between the paper's group-homomorphic encryption condition and `MonoidHom`.
* `Papers.arxiv_2305_05904.EncryptionScheme.delegatedEval_correct`:
  client-server homomorphic computation correctness `Hd (eval (He m)) = f m` (§2.3.2).
* `Papers.arxiv_2305_05904.rsaEval_mul_modEq` and `rsaPublicKey_mul_mod`:
  modular multiplicative homomorphism `p₁^e * p₂^e ≡ (p₁ * p₂)^e [MOD n]` (§2.1).
* `Papers.arxiv_2305_05904.rsaUnitsScheme_isHomomorphic`, `rsaUnitsScheme_isCorrect`,
  `rsaUnitsScheme_decrypt_mul`, and `rsaUnitsMulEquiv`:
  RSA forms a correct multiplicatively homomorphic encryption scheme and group automorphism on
  `(ZMod desc.modulus)ˣ`.
* `Papers.arxiv_2305_05904.rsa_nonvacuity_witness`:
  concrete non-degenerate `RSADesc` witness (`p = 5, q = 11, e = 3, d = 27`).
-/

public section

namespace Papers.arxiv_2305_05904

universe u v w

/-- An encryption scheme `(P, C, K, E, D)` consisting of plaintext space `P`, ciphertext space `C`,
key space `K`, encryption map `encrypt : K → P → C`, and decryption map `decrypt : K → C → P`
(`paper.md:66-78`). -/
@[ext]
structure EncryptionScheme (P : Type u) (C : Type v) (K : Type w) where
  /-- The encryption algorithm `E_k : P → C`. -/
  encrypt : K → P → C
  /-- The decryption algorithm `D_k : C → P`. -/
  decrypt : K → C → P

namespace EncryptionScheme

variable {P : Type u} {C : Type v} {K : Type w}

/-- Correctness of an encryption scheme: decryption inverts encryption for every key and
plaintext (`paper.md:120`). -/
def IsCorrect (S : EncryptionScheme P C K) : Prop :=
  ∀ (k : K) (m : P), S.decrypt k (S.encrypt k m) = m

/-- An encryption scheme is multiplicatively homomorphic if `E_k(a) * E_k(b) = E_k(a * b)` for
all keys `k` and plaintexts `a, b` (`paper.md:74-77`). -/
@[to_additive IsAddHomomorphic
  /-- An encryption scheme is additively homomorphic if `E_k(a) + E_k(b) = E_k(a + b)` for
  all keys `k` and plaintexts `a, b` (`paper.md:38-43`). -/]
def IsHomomorphic [Mul P] [Mul C] (S : EncryptionScheme P C K) : Prop :=
  ∀ (k : K) (a b : P), S.encrypt k a * S.encrypt k b = S.encrypt k (a * b)

/-- A multiplicatively homomorphic encryption scheme induces a `MulHom P C` for each key `k`. -/
@[to_additive
  /-- An additively homomorphic encryption scheme induces an `AddHom P C` for each key `k`. -/]
def IsHomomorphic.toMulHom [Mul P] [Mul C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) : P →ₙ* C where
  toFun := S.encrypt k
  map_mul' a b := (hS k a b).symm

/-- Applying `hS.toMulHom k` agrees with `S.encrypt k`. -/
@[to_additive (attr := simp)
  /-- Applying `hS.toAddHom k` agrees with `S.encrypt k`. -/, simp]
theorem IsHomomorphic.toMulHom_apply [Mul P] [Mul C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) (m : P) : hS.toMulHom k m = S.encrypt k m := by
  rfl

/-- Between groups `(P, *)` and `(C, *)`, a multiplicatively homomorphic encryption map is a
`MonoidHom P C` for each key `k` (`paper.md:62-77`). -/
@[to_additive
  /-- Between additive groups `(P, +)` and `(C, +)`, an additively homomorphic encryption map
  is an `AddMonoidHom P C` for each key `k`. -/]
def IsHomomorphic.toMonoidHom [Group P] [Group C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) : P →* C :=
  MonoidHom.mk' (S.encrypt k) (fun a b ↦ (hS k a b).symm)

/-- Applying `hS.toMonoidHom k` agrees with `S.encrypt k`. -/
@[to_additive (attr := simp)
  /-- Applying `hS.toAddMonoidHom k` agrees with `S.encrypt k`. -/, simp]
theorem IsHomomorphic.toMonoidHom_apply [Group P] [Group C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) (m : P) : hS.toMonoidHom k m = S.encrypt k m := by
  rfl

/-- Between groups, the paper's homomorphic encryption condition `E_k(a) * E_k(b) = E_k(a * b)`
holds if and only if each `E_k` is realized by a group homomorphism `P →* C`. -/
@[to_additive isAddHomomorphic_iff_exists_addMonoidHom
  /-- Between additive groups, the additive homomorphic encryption condition
  `E_k(a) + E_k(b) = E_k(a + b)` holds if and only if each `E_k` is realized by an
  `AddMonoidHom`. -/]
theorem isHomomorphic_iff_exists_monoidHom [Group P] [Group C] (S : EncryptionScheme P C K) :
    S.IsHomomorphic ↔ ∀ k : K, ∃ φ : P →* C, ∀ m : P, S.encrypt k m = φ m := by
  constructor
  · intro hS k
    exact ⟨hS.toMonoidHom k, fun _ ↦ rfl⟩
  · intro h k a b
    rcases h k with ⟨φ, hφ⟩
    rw [hφ a, hφ b, hφ (a * b), map_mul]

/-- A group-homomorphic encryption scheme maps products of lists of plaintexts to products of
their ciphertexts. -/
@[to_additive
  /-- An additive-group homomorphic encryption scheme maps sums of lists of plaintexts to sums
  of their ciphertexts. -/]
theorem IsHomomorphic.encrypt_list_prod [Group P] [Group C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) (ms : List P) :
    (ms.map (S.encrypt k)).prod = S.encrypt k ms.prod := by
  have hfn : (⇑(hS.toMonoidHom k) : P → C) = S.encrypt k := funext (hS.toMonoidHom_apply k)
  rw [← hfn]
  exact (map_list_prod (hS.toMonoidHom k) ms).symm

/-- A group-homomorphic encryption scheme commutes with natural powers. -/
@[to_additive
  /-- An additive-group homomorphic encryption scheme commutes with natural scalar multiples. -/]
theorem IsHomomorphic.encrypt_pow [Group P] [Group C] {S : EncryptionScheme P C K}
    (hS : S.IsHomomorphic) (k : K) (a : P) (n : ℕ) :
    S.encrypt k a ^ n = S.encrypt k (a ^ n) := by
  have h := (map_pow (hS.toMonoidHom k) a n).symm
  simpa only [IsHomomorphic.toMonoidHom_apply] using h

/-- Decryption of the product of two ciphertexts recovers the product of the plaintexts whenever
the scheme is correct and multiplicatively homomorphic (`paper.md:36-43, 74-77`). -/
@[to_additive
  /-- Decryption of the sum of two ciphertexts recovers the sum of the plaintexts whenever the
  scheme is correct and additively homomorphic (`paper.md:36-43`). -/]
theorem decrypt_mul_encrypt [Mul P] [Mul C] {S : EncryptionScheme P C K}
    (hCorr : S.IsCorrect) (hHom : S.IsHomomorphic) (k : K) (a b : P) :
    S.decrypt k (S.encrypt k a * S.encrypt k b) = a * b := by
  rw [hHom k a b, hCorr k (a * b)]

/-- Client-server homomorphic evaluation correctness (`paper.md:118-122`, §2.3.2):
if a server evaluates `evalF` homomorphically on `He(m)` to produce `He(f(m))`, then decrypting
with `Hd` yields `f(m)`. -/
theorem delegatedEval_correct {S : EncryptionScheme P C K} (hCorr : S.IsCorrect) (k : K)
    (f : P → P) (evalF : C → C) (hEval : ∀ m : P, evalF (S.encrypt k m) = S.encrypt k (f m))
    (m : P) : S.decrypt k (evalF (S.encrypt k m)) = f m := by
  rw [hEval m, hCorr k (f m)]

end EncryptionScheme

/-! ### Multiplicative Homomorphism of RSA (§2.1, `paper.md:79-87`) -/

/-- Textbook RSA encryption `E(p, (n, e)) = p ^ e mod n` (using `Cslib.Crypto.rsaEval`) is
homomorphic for modular multiplication:
`E(p₁, k) * E(p₂, k) ≡ E(p₁ * p₂, k) [MOD n]` (`paper.md:79-87`). -/
theorem rsaEval_mul_modEq (n e p₁ p₂ : ℕ) :
    Cslib.Crypto.rsaEval n e p₁ * Cslib.Crypto.rsaEval n e p₂ ≡
      Cslib.Crypto.rsaEval n e (p₁ * p₂) [MOD n] := by
  change (p₁ ^ e % n * (p₂ ^ e % n)) % n = (p₁ * p₂) ^ e % n % n
  rw [Nat.mod_mod, mul_pow, ← Nat.mul_mod]

/-- Modular equality form of RSA multiplicative homomorphism for `Cslib.Crypto.RSAPublicKey`:
`(E(p₁, pk) * E(p₂, pk)) % pk.N = E(p₁ * p₂, pk)` (`paper.md:82-86`). -/
theorem rsaPublicKey_mul_mod (pk : Cslib.Crypto.RSAPublicKey) (p₁ p₂ : ℕ) :
    (Cslib.Crypto.rsaEval pk.N pk.e p₁ * Cslib.Crypto.rsaEval pk.N pk.e p₂) % pk.N =
      Cslib.Crypto.rsaEval pk.N pk.e (p₁ * p₂) := by
  have h := rsaEval_mul_modEq pk.N pk.e p₁ p₂
  simpa only [Nat.ModEq, Cslib.Crypto.rsaEval, Nat.mod_mod] using h

/-- Full RSA encryption and decryption on the residue ring `ZMod desc.modulus` for a valid
`Cslib.Crypto.RSADesc` parameter tuple (`paper.md:79-87`). -/
def rsaZModScheme (desc : Cslib.Crypto.RSADesc) :
    EncryptionScheme (ZMod desc.modulus) (ZMod desc.modulus) Unit where
  encrypt _ x := x ^ desc.e
  decrypt _ y := y ^ desc.d

/-- Encryption under `rsaZModScheme desc` raises the plaintext to `desc.e` in
`ZMod desc.modulus`. -/
@[simp]
theorem rsaZModScheme_encrypt (desc : Cslib.Crypto.RSADesc) (u : Unit)
    (x : ZMod desc.modulus) : (rsaZModScheme desc).encrypt u x = x ^ desc.e := by
  rfl

/-- Decryption under `rsaZModScheme desc` raises the ciphertext to `desc.d` in
`ZMod desc.modulus`. -/
@[simp]
theorem rsaZModScheme_decrypt (desc : Cslib.Crypto.RSADesc) (u : Unit)
    (y : ZMod desc.modulus) : (rsaZModScheme desc).decrypt u y = y ^ desc.d := by
  rfl

/-- RSA encryption on `ZMod desc.modulus` is multiplicatively homomorphic (`paper.md:79-87`). -/
theorem rsaZModScheme_isHomomorphic (desc : Cslib.Crypto.RSADesc) :
    (rsaZModScheme desc).IsHomomorphic := by
  intro _ a b
  exact (mul_pow a b desc.e).symm

/-- RSA decryption on `ZMod desc.modulus` inverts encryption for all residues (not only units),
proved directly from `Cslib.Crypto.rsa_pow_mul_modEq`. -/
theorem rsaZModScheme_isCorrect (desc : Cslib.Crypto.RSADesc) :
    (rsaZModScheme desc).IsCorrect := by
  intro _ x
  change (x ^ desc.e) ^ desc.d = x
  rw [← pow_mul]
  have hmod := Cslib.Crypto.rsa_pow_mul_modEq desc x.val
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod

/-- Decrypting the product of two RSA ciphertexts in `ZMod desc.modulus` recovers the product
of the plaintexts (`paper.md:79-87`). -/
theorem rsaZModScheme_decrypt_mul (desc : Cslib.Crypto.RSADesc)
    (p₁ p₂ : ZMod desc.modulus) :
    (rsaZModScheme desc).decrypt ()
      ((rsaZModScheme desc).encrypt () p₁ * (rsaZModScheme desc).encrypt () p₂) = p₁ * p₂ :=
  EncryptionScheme.decrypt_mul_encrypt (rsaZModScheme_isCorrect desc)
    (rsaZModScheme_isHomomorphic desc) () p₁ p₂

/-- Full RSA encryption and decryption on the multiplicative unit group `(ZMod desc.modulus)ˣ`
for a valid `Cslib.Crypto.RSADesc` parameter tuple (`paper.md:79-87`). -/
def rsaUnitsScheme (desc : Cslib.Crypto.RSADesc) :
    EncryptionScheme (ZMod desc.modulus)ˣ (ZMod desc.modulus)ˣ Unit where
  encrypt _ x := x ^ desc.e
  decrypt _ y := y ^ desc.d

/-- Encryption under `rsaUnitsScheme desc` raises a unit to the public exponent `desc.e`. -/
@[simp]
theorem rsaUnitsScheme_encrypt (desc : Cslib.Crypto.RSADesc) (u : Unit)
    (x : (ZMod desc.modulus)ˣ) : (rsaUnitsScheme desc).encrypt u x = x ^ desc.e := by
  rfl

/-- Decryption under `rsaUnitsScheme desc` raises a ciphertext unit to the private exponent
`desc.d`. -/
@[simp]
theorem rsaUnitsScheme_decrypt (desc : Cslib.Crypto.RSADesc) (u : Unit)
    (y : (ZMod desc.modulus)ˣ) : (rsaUnitsScheme desc).decrypt u y = y ^ desc.d := by
  rfl

/-- RSA on `(ZMod desc.modulus)ˣ` is multiplicatively homomorphic (`paper.md:79-87`). -/
theorem rsaUnitsScheme_isHomomorphic (desc : Cslib.Crypto.RSADesc) :
    (rsaUnitsScheme desc).IsHomomorphic := by
  intro _ a b
  exact (mul_pow a b desc.e).symm

/-- RSA decryption on `(ZMod desc.modulus)ˣ` inverts encryption, proved directly from
`Cslib.Crypto.rsa_pow_mul_modEq`. -/
theorem rsaUnitsScheme_isCorrect (desc : Cslib.Crypto.RSADesc) :
    (rsaUnitsScheme desc).IsCorrect := by
  intro _ x
  apply Units.ext
  change ((x : ZMod desc.modulus) ^ desc.e) ^ desc.d = (x : ZMod desc.modulus)
  rw [← pow_mul]
  have hmod := Cslib.Crypto.rsa_pow_mul_modEq desc (x : ZMod desc.modulus).val
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod

/-- Decrypting the product of two RSA ciphertexts in `(ZMod desc.modulus)ˣ` recovers the product
of the plaintexts (`paper.md:79-87`). -/
theorem rsaUnitsScheme_decrypt_mul (desc : Cslib.Crypto.RSADesc)
    (p₁ p₂ : (ZMod desc.modulus)ˣ) :
    (rsaUnitsScheme desc).decrypt ()
      ((rsaUnitsScheme desc).encrypt () p₁ * (rsaUnitsScheme desc).encrypt () p₂) = p₁ * p₂ :=
  EncryptionScheme.decrypt_mul_encrypt (rsaUnitsScheme_isCorrect desc)
    (rsaUnitsScheme_isHomomorphic desc) () p₁ p₂

/-- Bundled multiplicative group automorphism of `(ZMod desc.modulus)ˣ` induced by RSA encryption,
combining `rsaUnitsScheme_isHomomorphic` with `Cslib.Crypto.rsaEval_bijective_units`. -/
noncomputable def rsaUnitsMulEquiv (desc : Cslib.Crypto.RSADesc) :
    (ZMod desc.modulus)ˣ ≃* (ZMod desc.modulus)ˣ :=
  MulEquiv.ofBijective ((rsaUnitsScheme_isHomomorphic desc).toMonoidHom ())
    (Cslib.Crypto.rsaEval_bijective_units desc)

/-- Applying `rsaUnitsMulEquiv desc` equals raising to the public exponent `desc.e`. -/
@[simp]
theorem rsaUnitsMulEquiv_apply (desc : Cslib.Crypto.RSADesc) (x : (ZMod desc.modulus)ˣ) :
    rsaUnitsMulEquiv desc x = x ^ desc.e := by
  rfl

/-- Concrete non-degenerate RSA witness (`p = 5`, `q = 11`, `N = 55`, `e = 3`, `d = 27`)
inhabiting `Cslib.Crypto.RSADesc` and demonstrating nontrivial multiplicative homomorphism
`2^3 * 3^3 ≡ 6^3 [MOD 55]` with decryption recovering `6`. -/
theorem rsa_nonvacuity_witness :
    ∃ (desc : Cslib.Crypto.RSADesc) (p₁ p₂ : (ZMod desc.modulus)ˣ),
      desc.modulus = 55 ∧ p₁ ≠ 1 ∧ p₂ ≠ 1 ∧
      (rsaUnitsScheme desc).encrypt () p₁ * (rsaUnitsScheme desc).encrypt () p₂ =
        (rsaUnitsScheme desc).encrypt () (p₁ * p₂) ∧
      (rsaUnitsScheme desc).decrypt ()
        ((rsaUnitsScheme desc).encrypt () p₁ * (rsaUnitsScheme desc).encrypt () p₂) =
        p₁ * p₂ := by
  let desc : Cslib.Crypto.RSADesc :=
    { p := 5
      q := 11
      e := 3
      d := 27
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  let p₁ : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let p₂ : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime 3 (by decide)
  refine ⟨desc, p₁, p₂, by decide, ?_, ?_,
    rsaUnitsScheme_isHomomorphic desc () p₁ p₂,
    rsaUnitsScheme_decrypt_mul desc p₁ p₂⟩
  · intro h
    have hv := congrArg (fun u : (ZMod desc.modulus)ˣ ↦ (u : ZMod desc.modulus).val) h
    revert hv
    decide
  · intro h
    have hv := congrArg (fun u : (ZMod desc.modulus)ˣ ↦ (u : ZMod desc.modulus).val) h
    revert hv
    decide

end Papers.arxiv_2305_05904
