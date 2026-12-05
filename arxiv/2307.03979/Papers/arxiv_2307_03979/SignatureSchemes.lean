module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# The DSA and ECDSA Signature Schemes

This module formalizes Section 1.1 (*The (EC)DSA Signature Scheme*, `main.tex:100-142`) and the
signing congruence (3.1) (`main.tex:314`) of Adamoudis, Draziotis, and Poulakis
(`arXiv:2307.03979`), using canonical `Mathlib` carriers (`ZMod p`, `ZMod q`,
`WeierstrassCurve (ZMod p)`, `WeierstrassCurve.Affine.Point`, `orderOf`, `addOrderOf`).

## Main definitions

* `Papers.arxiv_2307_03979.Signature`: an (EC)DSA signature `(r, s)` with nonzero components
  in `ZMod q`.
* `Papers.arxiv_2307_03979.DSAParams`: DSA domain parameters `(p, q, g, h)` with primes
  `p, q`, `q ∣ p - 1`, and a generator `g : ZMod p` of multiplicative order `q`.
* `Papers.arxiv_2307_03979.ECDSAParams`: ECDSA domain parameters `(E, p, q, P, h)` over
  `ZMod p` using `WeierstrassCurve.Affine.Point` with a base point `P` of prime additive
  order `q`.
* `Papers.arxiv_2307_03979.dsaVerifyKeyBool`: executable public-key verification
  `g ^ a % p == R % p`.

## Main results

* `Papers.arxiv_2307_03979.DSAParams.verify_of_isSignedBy`,
  `Papers.arxiv_2307_03979.ECDSAParams.verify_of_isSignedBy`: soundness of DSA and ECDSA
  signature verification (`main.tex:117-120, 138-141`).
* `Papers.arxiv_2307_03979.DSAParams.signing_congruence`,
  `Papers.arxiv_2307_03979.ECDSAParams.signing_congruence`: the linear congruence (3.1)
  `k + A * a + B = 0` in `ZMod q` (`main.tex:314`).
* `Papers.arxiv_2307_03979.DSAParams.secretKey_unique`,
  `Papers.arxiv_2307_03979.ECDSAParams.secretKey_unique`: uniqueness of the private key
  `a ∈ {1, …, q - 1}` matching the public key.
* `Papers.arxiv_2307_03979.dsaVerifyKeyBool_computableInPolyTime`: polynomial-time
  binary multi-tape Turing machine verification of DSA candidate private keys.
* `Papers.arxiv_2307_03979.dsa_nonvacuity`,
  `Papers.arxiv_2307_03979.ecdsa_nonvacuity`: unconditional concrete witnesses.
-/

public section

namespace Papers.arxiv_2307_03979

/-- An (EC)DSA signature `(r, s)` in `(ZMod q) × (ZMod q)` with nonzero coordinates. -/
@[ext]
structure Signature (q : ℕ) where
  /-- The first signature component `r ∈ ZMod q`. -/
  r : ZMod q
  /-- The second signature component `s ∈ ZMod q`. -/
  s : ZMod q
  /-- Nonzero condition on `r`. -/
  hr : r ≠ 0
  /-- Nonzero condition on `s`. -/
  hs : s ≠ 0

/-- The coefficient `A = -r * s⁻¹` in `ZMod q` (`main.tex:203, 311`). -/
@[expose] def sigCoeffA {q : ℕ} (sig : Signature q) : ZMod q :=
  -(sig.r * sig.s⁻¹)

/-- In `ZMod 2`, every valid signature has `sigCoeffA sig = 1`. -/
theorem sigCoeffA_eq_one_of_zmod2 (sig : Signature 2) : sigCoeffA sig = 1 := by
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hr : sig.r = 1 := hz _ sig.hr
  have hs : sig.s = 1 := hz _ sig.hs
  simp [sigCoeffA, hr, hs]

/-- The coefficient `B = -h(m) * s⁻¹` in `ZMod q` (`main.tex:311`). -/
@[expose] def sigCoeffB {q : ℕ} (hm : ZMod q) (sig : Signature q) : ZMod q :=
  -(hm * sig.s⁻¹)

/-- DSA domain parameters `(p, q, g, h)` (`main.tex:101-111`). -/
@[ext]
structure DSAParams (M : Type*) where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Prime subgroup order `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Subgroup divisibility `q ∣ p - 1`. -/
  hq_dvd : q ∣ p - 1
  /-- Generator `g` of the unique order-`q` subgroup of `(ZMod p)ˣ`. -/
  g : ZMod p
  /-- Multiplicative order `orderOf g = q`. -/
  hg_order : orderOf g = q
  /-- Hash function `h : M → ZMod q`. -/
  h : M → ZMod q

namespace DSAParams

variable {M : Type*} (D : DSAParams M)

/-- The public key `R = g ^ a` in `ZMod p` associated with private key `a` (`main.tex:108`). -/
@[expose] def publicKey (a : ℕ) : ZMod D.p :=
  D.g ^ a

/-- `D.IsSignedBy a m k sig` asserts that `sig` is a valid DSA signature on message `m` produced
with private key `a ∈ {1, …, q - 1}` and ephemeral key `k ∈ {1, …, q - 1}` (`main.tex:112-116`). -/
structure IsSignedBy (a : ℕ) (m : M) (k : ℕ) (sig : Signature D.q) : Prop where
  /-- Private key lower bound `0 < a`. -/
  ha_pos : 0 < a
  /-- Private key upper bound `a < q`. -/
  ha_lt : a < D.q
  /-- Ephemeral key lower bound `0 < k`. -/
  hk_pos : 0 < k
  /-- Ephemeral key upper bound `k < q`. -/
  hk_lt : k < D.q
  /-- Signature component `r = (g ^ k mod p) mod q`. -/
  hr_eq : sig.r = (((D.g ^ k : ZMod D.p).val : ℕ) : ZMod D.q)
  /-- Signature component `s = k⁻¹ * (h(m) + a * r) mod q`. -/
  hs_eq : sig.s = (k : ZMod D.q)⁻¹ * (D.h m + (a : ZMod D.q) * sig.r)

/-- DSA verification predicate (`main.tex:117-120`). -/
def verify (R : ZMod D.p) (m : M) (sig : Signature D.q) : Prop :=
  let u₁ : ZMod D.q := sig.s⁻¹ * D.h m
  let u₂ : ZMod D.q := sig.s⁻¹ * sig.r
  sig.r = (((D.g ^ u₁.val * R ^ u₂.val : ZMod D.p).val : ℕ) : ZMod D.q)

/-- Every DSA signature produced by `IsSignedBy` passes `verify` (`main.tex:117-120`). -/
theorem verify_of_isSignedBy {a : ℕ} {m : M} {k : ℕ} {sig : Signature D.q}
    (hsig : D.IsSignedBy a m k sig) :
    D.verify (D.publicKey a) m sig := by
  have : Fact D.q.Prime := ⟨D.hq⟩
  have hk_ne : (k : ZMod D.q) ≠ 0 := by
    intro h0
    have hdvd : D.q ∣ k := (ZMod.natCast_eq_zero_iff k D.q).mp h0
    exact absurd (Nat.le_of_dvd hsig.hk_pos hdvd) (not_le.mpr hsig.hk_lt)
  have hu : sig.s⁻¹ * D.h m + (a : ZMod D.q) * (sig.s⁻¹ * sig.r) = (k : ZMod D.q) := by
    have hmul : (k : ZMod D.q) * sig.s = D.h m + (a : ZMod D.q) * sig.r := by
      rw [hsig.hs_eq, mul_inv_cancel_left₀ hk_ne]
    calc sig.s⁻¹ * D.h m + (a : ZMod D.q) * (sig.s⁻¹ * sig.r)
        = sig.s⁻¹ * (D.h m + (a : ZMod D.q) * sig.r) := by ring
      _ = sig.s⁻¹ * ((k : ZMod D.q) * sig.s) := by rw [hmul]
      _ = (k : ZMod D.q) := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ sig.hs, mul_one]
  set u₁ : ZMod D.q := sig.s⁻¹ * D.h m
  set u₂ : ZMod D.q := sig.s⁻¹ * sig.r
  have hmod : (u₁.val + a * u₂.val) % D.q = k % D.q := by
    have hcast : ((u₁.val + a * u₂.val : ℕ) : ZMod D.q) = (k : ZMod D.q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hu
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  have hpow : D.g ^ u₁.val * (D.publicKey a) ^ u₂.val = D.g ^ k := by
    rw [publicKey, ← pow_mul, ← pow_add]
    calc D.g ^ (u₁.val + a * u₂.val)
        = D.g ^ ((u₁.val + a * u₂.val) % orderOf D.g) := (pow_mod_orderOf D.g _).symm
      _ = D.g ^ (k % orderOf D.g) := by rw [D.hg_order, hmod]
      _ = D.g ^ k := pow_mod_orderOf D.g k
  change sig.r = (((D.g ^ u₁.val * (D.publicKey a) ^ u₂.val : ZMod D.p).val : ℕ) : ZMod D.q)
  rw [hpow]
  exact hsig.hr_eq

/-- Equation (3.1) (`main.tex:314`): `k + A * a + B = 0` in `ZMod q` for DSA signatures. -/
theorem signing_congruence {a : ℕ} {m : M} {k : ℕ} {sig : Signature D.q}
    (hsig : D.IsSignedBy a m k sig) :
    (k : ZMod D.q) + sigCoeffA sig * (a : ZMod D.q) + sigCoeffB (D.h m) sig = 0 := by
  have : Fact D.q.Prime := ⟨D.hq⟩
  have hk_ne : (k : ZMod D.q) ≠ 0 := by
    intro h0
    have hdvd : D.q ∣ k := (ZMod.natCast_eq_zero_iff k D.q).mp h0
    exact absurd (Nat.le_of_dvd hsig.hk_pos hdvd) (not_le.mpr hsig.hk_lt)
  have hmul : (k : ZMod D.q) * sig.s = D.h m + (a : ZMod D.q) * sig.r := by
    rw [hsig.hs_eq, mul_inv_cancel_left₀ hk_ne]
  have hks : (k : ZMod D.q) = (D.h m + (a : ZMod D.q) * sig.r) * sig.s⁻¹ := by
    calc (k : ZMod D.q) = ((k : ZMod D.q) * sig.s) * sig.s⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ sig.hs, mul_one]
      _ = (D.h m + (a : ZMod D.q) * sig.r) * sig.s⁻¹ := by rw [hmul]
  rw [hks, sigCoeffA, sigCoeffB]
  ring

/-- The DSA public key `R = g ^ a` uniquely determines `a ∈ {0, …, q - 1}`. -/
theorem secretKey_unique {a a' : ℕ} (ha : a < D.q) (ha' : a' < D.q)
    (heq : D.publicKey a = D.publicKey a') : a = a' := by
  have : Fact D.p.Prime := ⟨D.hp⟩
  rw [publicKey, publicKey] at heq
  have hg_ne : D.g ≠ 0 := by
    intro h0
    have hq_pos : 0 < D.q := D.hq.pos
    have hpow := pow_orderOf_eq_one D.g
    rw [D.hg_order, h0, zero_pow hq_pos.ne'] at hpow
    exact zero_ne_one hpow
  have hle_eq : ∀ {x y : ℕ}, x ≤ y → y < D.q → D.g ^ x = D.g ^ y → x = y := by
    intro x y hxy hy hpow
    have hdiff : D.g ^ (y - x) = 1 := by
      have hmul : D.g ^ x * D.g ^ (y - x) = D.g ^ x * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, hpow]
      exact mul_left_cancel₀ (pow_ne_zero x hg_ne) hmul
    have hdvd : D.q ∣ y - x := by
      rw [← D.hg_order]
      exact orderOf_dvd_of_pow_eq_one hdiff
    by_cases h0 : y - x = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      omega
  rcases le_total a a' with hle | hle
  · exact hle_eq hle ha' heq
  · exact (hle_eq hle ha heq.symm).symm

end DSAParams

/-- ECDSA domain parameters `(E, p, q, P, h)` over `ZMod p` using `WeierstrassCurve.Affine.Point`
(`main.tex:121-130`). -/
structure ECDSAParams (M : Type*) where
  /-- Prime base field characteristic `p`. -/
  p : ℕ
  /-- Prime subgroup order `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Elliptic curve `E` over `ZMod p`. -/
  E : WeierstrassCurve (ZMod p)
  /-- Base point `P ∈ E(𝔽_p)`. -/
  P : E.toAffine.Point
  /-- Additive order `addOrderOf P = q`. -/
  hP_order : have : Fact p.Prime := ⟨hp⟩; addOrderOf P = q
  /-- Hash function `h : M → ZMod q`. -/
  h : M → ZMod q

namespace ECDSAParams

variable {M : Type*} (C : ECDSAParams M)

/-- The ECDSA public key `Q = a • P` (`main.tex:126`). -/
@[expose] def publicKey (a : ℕ) : C.E.toAffine.Point :=
  have : Fact C.p.Prime := ⟨C.hp⟩
  a • C.P

/-- `C.IsSignedBy a m k sig` asserts that `sig` is a valid ECDSA signature on message `m` produced
with private key `a ∈ {1, …, q - 1}` and ephemeral key `k ∈ {1, …, q - 1}` (`main.tex:131-137`). -/
structure IsSignedBy (a : ℕ) (m : M) (k : ℕ) (sig : Signature C.q) : Prop where
  /-- Private key lower bound `0 < a`. -/
  ha_pos : 0 < a
  /-- Private key upper bound `a < q`. -/
  ha_lt : a < C.q
  /-- Ephemeral key lower bound `0 < k`. -/
  hk_pos : 0 < k
  /-- Ephemeral key upper bound `k < q`. -/
  hk_lt : k < C.q
  /-- Affine point `k • P = (x, y)` with `r = x mod q`. -/
  hr_eq : have : Fact C.p.Prime := ⟨C.hp⟩
    ∃ (x y : ZMod C.p) (hns : C.E.toAffine.Nonsingular x y),
      k • C.P = WeierstrassCurve.Affine.Point.some x y hns ∧ sig.r = (x.val : ZMod C.q)
  /-- Signature component `s = k⁻¹ * (h(m) + a * r) mod q`. -/
  hs_eq : sig.s = (k : ZMod C.q)⁻¹ * (C.h m + (a : ZMod C.q) * sig.r)

/-- ECDSA verification predicate (`main.tex:138-141`). -/
def verify (Q : C.E.toAffine.Point) (m : M) (sig : Signature C.q) : Prop :=
  have : Fact C.p.Prime := ⟨C.hp⟩
  let u₁ : ZMod C.q := sig.s⁻¹ * C.h m
  let u₂ : ZMod C.q := sig.s⁻¹ * sig.r
  ∃ (x₀ y₀ : ZMod C.p) (hns : C.E.toAffine.Nonsingular x₀ y₀),
    u₁.val • C.P + u₂.val • Q = WeierstrassCurve.Affine.Point.some x₀ y₀ hns ∧
      sig.r = (x₀.val : ZMod C.q)

private lemma nsmul_mod_order (t : ℕ) :
    have : Fact C.p.Prime := ⟨C.hp⟩
    (t % C.q) • C.P = t • C.P := by
  have : Fact C.p.Prime := ⟨C.hp⟩
  change (t % C.q) • C.P = t • C.P
  have hqP : C.q • C.P = 0 := by
    rw [← C.hP_order]
    exact addOrderOf_nsmul_eq_zero C.P
  conv_rhs => rw [← Nat.mod_add_div t C.q]
  rw [add_smul, mul_comm, mul_smul, hqP, smul_zero, add_zero]

/-- Every ECDSA signature produced by `IsSignedBy` passes `verify` (`main.tex:138-141`). -/
theorem verify_of_isSignedBy {a : ℕ} {m : M} {k : ℕ} {sig : Signature C.q}
    (hsig : C.IsSignedBy a m k sig) :
    C.verify (C.publicKey a) m sig := by
  have : Fact C.p.Prime := ⟨C.hp⟩
  have : Fact C.q.Prime := ⟨C.hq⟩
  have hk_ne : (k : ZMod C.q) ≠ 0 := by
    intro h0
    have hdvd : C.q ∣ k := (ZMod.natCast_eq_zero_iff k C.q).mp h0
    exact absurd (Nat.le_of_dvd hsig.hk_pos hdvd) (not_le.mpr hsig.hk_lt)
  have hu : sig.s⁻¹ * C.h m + (a : ZMod C.q) * (sig.s⁻¹ * sig.r) = (k : ZMod C.q) := by
    have hmul : (k : ZMod C.q) * sig.s = C.h m + (a : ZMod C.q) * sig.r := by
      rw [hsig.hs_eq, mul_inv_cancel_left₀ hk_ne]
    calc sig.s⁻¹ * C.h m + (a : ZMod C.q) * (sig.s⁻¹ * sig.r)
        = sig.s⁻¹ * (C.h m + (a : ZMod C.q) * sig.r) := by ring
      _ = sig.s⁻¹ * ((k : ZMod C.q) * sig.s) := by rw [hmul]
      _ = (k : ZMod C.q) := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ sig.hs, mul_one]
  set u₁ : ZMod C.q := sig.s⁻¹ * C.h m
  set u₂ : ZMod C.q := sig.s⁻¹ * sig.r
  have hmod : (u₁.val + u₂.val * a) % C.q = k % C.q := by
    have hcast : ((u₁.val + u₂.val * a : ℕ) : ZMod C.q) = (k : ZMod C.q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
      exact hu
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  have hpt : u₁.val • C.P + u₂.val • C.publicKey a = k • C.P := by
    rw [publicKey, smul_smul, ← add_smul]
    calc (u₁.val + u₂.val * a) • C.P
        = ((u₁.val + u₂.val * a) % C.q) • C.P := (C.nsmul_mod_order _).symm
      _ = (k % C.q) • C.P := by rw [hmod]
      _ = k • C.P := C.nsmul_mod_order k
  obtain ⟨x, y, hns, hkp, hr⟩ := hsig.hr_eq
  exact ⟨x, y, hns, hpt.trans hkp, hr⟩

/-- Equation (3.1) (`main.tex:314`): `k + A * a + B = 0` in `ZMod q` for ECDSA signatures. -/
theorem signing_congruence {a : ℕ} {m : M} {k : ℕ} {sig : Signature C.q}
    (hsig : C.IsSignedBy a m k sig) :
    (k : ZMod C.q) + sigCoeffA sig * (a : ZMod C.q) + sigCoeffB (C.h m) sig = 0 := by
  have : Fact C.q.Prime := ⟨C.hq⟩
  have hk_ne : (k : ZMod C.q) ≠ 0 := by
    intro h0
    have hdvd : C.q ∣ k := (ZMod.natCast_eq_zero_iff k C.q).mp h0
    exact absurd (Nat.le_of_dvd hsig.hk_pos hdvd) (not_le.mpr hsig.hk_lt)
  have hmul : (k : ZMod C.q) * sig.s = C.h m + (a : ZMod C.q) * sig.r := by
    rw [hsig.hs_eq, mul_inv_cancel_left₀ hk_ne]
  have hks : (k : ZMod C.q) = (C.h m + (a : ZMod C.q) * sig.r) * sig.s⁻¹ := by
    calc (k : ZMod C.q) = ((k : ZMod C.q) * sig.s) * sig.s⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ sig.hs, mul_one]
      _ = (C.h m + (a : ZMod C.q) * sig.r) * sig.s⁻¹ := by rw [hmul]
  rw [hks, sigCoeffA, sigCoeffB]
  ring

/-- The ECDSA public key `Q = a • P` uniquely determines `a ∈ {0, …, q - 1}`. -/
theorem secretKey_unique {a a' : ℕ} (ha : a < C.q) (ha' : a' < C.q)
    (heq : C.publicKey a = C.publicKey a') : a = a' := by
  have : Fact C.p.Prime := ⟨C.hp⟩
  rw [publicKey, publicKey] at heq
  have hmod : a % addOrderOf C.P = a' % addOrderOf C.P :=
    nsmul_eq_nsmul_iff_modEq.mp heq
  rw [C.hP_order, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hmod
  exact hmod

end ECDSAParams

/-! ### Polynomial-time DSA candidate key verification on binary multi-tape Turing machines -/

/-- Executable Boolean test for the DSA key equation `g ^ a ≡ R (mod p)` (with `0 < p`). -/
@[expose] def dsaVerifyKeyBool (inp : ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let p := inp.1.1
  let g := inp.1.2
  let R := inp.2.1
  let a := inp.2.2
  if p = 0 then false else decide (g ^ a % p = R % p)

/-- Equivalence between `dsaVerifyKeyBool` and `D.publicKey a = R` in `ZMod D.p`. -/
theorem dsaVerifyKeyBool_eq_true_iff {M : Type*} (D : DSAParams M) (R : ZMod D.p) (a : ℕ) :
    dsaVerifyKeyBool ((D.p, D.g.val), (R.val, a)) = true ↔ D.publicKey a = R := by
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  simp only [dsaVerifyKeyBool, D.hp.ne_zero, ↓reduceIte, decide_eq_true_eq]
  rw [DSAParams.publicKey]
  constructor
  · intro h
    have hcast : ((D.g.val ^ a % D.p : ℕ) : ZMod D.p) = ((R.val % D.p : ℕ) : ZMod D.p) := by
      rw [h]
    simp only [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val] at hcast
    exact hcast
  · intro h
    have hval := congrArg ZMod.val h
    rw [← ZMod.natCast_zmod_val D.g] at hval
    have hpow : (((D.g.val : ZMod D.p) ^ a)).val = D.g.val ^ a % D.p := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [hpow] at hval
    rw [Nat.mod_eq_of_lt (ZMod.val_lt R)]
    exact hval

/-- DSA candidate-key verification `(p, g, R, a) ↦ decide (g ^ a % p = R % p)` is computable in
polynomial time on a deterministic binary multi-tape Turing machine (`main.tex:391-392`). -/
theorem dsaVerifyKeyBool_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime dsaVerifyKeyBool
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encBool := by
  let encP := Turing.MultiTapeTM.encPair
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1) encP
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have h2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2) encP
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) encP Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp h1
  have hg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) encP Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp h1
  have hR : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1) encP Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp h2
  have ha : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) encP Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp h2
  have hpow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => Turing.MultiTapeTM.powMod x.1.1 x.1.2 x.2.2)
      encP Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.computableInPolyTime_powMod hp hg ha
  have hRmod : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 % x.1.1) encP Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hR hp
  have heq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (Turing.MultiTapeTM.powMod x.1.1 x.1.2 x.2.2 = x.2.1 % x.1.1))
      encP Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hpow hRmod
  have hcomb : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        if x.1.1 = 0 then false
        else decide (Turing.MultiTapeTM.powMod x.1.1 x.1.2 x.2.2 = x.2.1 % x.1.1))
      encP Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.ite_decide
      (condition := fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 = 0)
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hp (.const 0))
      (.const false) heq
  have hfun : (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      if x.1.1 = 0 then false
      else decide (Turing.MultiTapeTM.powMod x.1.1 x.1.2 x.2.2 = x.2.1 % x.1.1)) =
      dsaVerifyKeyBool := by
    funext x
    by_cases hx : x.1.1 = 0
    · simp only [dsaVerifyKeyBool, hx, ↓reduceIte]
    · simp only [dsaVerifyKeyBool, hx, ↓reduceIte, Turing.MultiTapeTM.powMod_of_ne_zero hx]
  rw [← hfun]
  exact hcomb

/-! ### Unconditional non-degenerate witnesses -/

/-- Concrete DSA parameters `(p = 149, q = 37, g = 5)` used in non-vacuity witnesses. -/
@[expose] def sampleDSAParams : DSAParams (Fin 3) where
  p := 149
  q := 37
  hp := by decide
  hq := by decide
  hq_dvd := by decide
  g := (5 : ZMod 149)
  hg_order := by
    have hpow : (5 : ZMod 149) ^ 37 = 1 := by decide
    have hne : (5 : ZMod 149) ≠ 1 := by decide
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact orderOf_eq_prime hpow hne
  h := ![7, 20, 1]

/-- Unconditional non-vacuity of DSA signing and verification on `(p = 149, q = 37, g = 5)`. -/
theorem dsa_nonvacuity :
    ∃ (D : DSAParams (Fin 3)) (a k : ℕ) (sig : Signature D.q),
      D.IsSignedBy a 0 k sig ∧ D.verify (D.publicKey a) 0 sig := by
  have hr_eq : (14 : ZMod 37) = (((5 : ZMod 149) ^ 3).val : ZMod 37) := by decide
  have h3 : (3 : ZMod 37) ≠ 0 := by decide
  have h3mul : (3 : ZMod 37) * 1 = 7 + 5 * 14 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hs_eq : (1 : ZMod 37) = (3 : ZMod 37)⁻¹ * (7 + 5 * 14) := by
    apply mul_left_cancel₀ h3
    rw [mul_inv_cancel_left₀ h3]
    exact h3mul
  have hsig : sampleDSAParams.IsSignedBy 5 0 3 ⟨14, 1, by decide, by decide⟩ :=
    ⟨by decide, by decide, by decide, by decide, hr_eq, hs_eq⟩
  exact ⟨sampleDSAParams, 5, 3, ⟨14, 1, by decide, by decide⟩, hsig,
    sampleDSAParams.verify_of_isSignedBy hsig⟩

/-- Concrete elliptic curve `y² = x³ + x + 19` over `𝔽_31` (`p = 31, q = 37`). -/
@[expose] def sampleEllipticCurve : WeierstrassCurve (ZMod 31) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 1
  a₆ := 19

private lemma sampleCurve_ns (x y : ZMod 31)
    (heq : y ^ 2 = x ^ 3 + x + 19) (hy : 2 * y ≠ 0) :
    sampleEllipticCurve.toAffine.Nonsingular x y := by
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simpa [sampleEllipticCurve] using heq
  · right
    rw [WeierstrassCurve.Affine.evalEval_polynomialY]
    simpa [sampleEllipticCurve] using hy

private lemma sampleCurve_add_ne (x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 31)
    (h₁ : sampleEllipticCurve.toAffine.Nonsingular x₁ y₁)
    (h₂ : sampleEllipticCurve.toAffine.Nonsingular x₂ y₂)
    (h₃ : sampleEllipticCurve.toAffine.Nonsingular x₃ y₃)
    (hx : x₁ ≠ x₂) (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂)
    (hx₃ : ℓ ^ 2 - x₁ - x₂ = x₃) (hy₃ : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  change WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hslope : sampleEllipticCurve.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    exact hℓ.symm
  have haddX : sampleEllipticCurve.toAffine.addX x₁ x₂ ℓ = x₃ := by
    rw [WeierstrassCurve.Affine.addX]
    change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = x₃
    linear_combination hx₃
  have haddY : sampleEllipticCurve.toAffine.addY x₁ x₂ y₁ ℓ = y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX]
    change -(ℓ * (x₃ - x₁) + y₁) - 0 * x₃ - 0 = y₃
    linear_combination hy₃
  congr 1 <;> simp only [hslope, haddX, haddY]

private lemma sampleCurve_double (x y x₃ y₃ ℓ : ZMod 31)
    (h₁ : sampleEllipticCurve.toAffine.Nonsingular x y)
    (h₃ : sampleEllipticCurve.toAffine.Nonsingular x₃ y₃)
    (hy : y ≠ -y) (hℓ : ℓ * (2 * y) = 3 * x ^ 2 + 1)
    (hx₃ : ℓ ^ 2 - 2 * x = x₃) (hy₃ : -(ℓ * (x₃ - x) + y) = y₃) :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some x y h₁ +
      WeierstrassCurve.Affine.Point.some x y h₁ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  change WeierstrassCurve.Affine.Point.some x y h₁ +
      WeierstrassCurve.Affine.Point.some x y h₁ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃
  have hy' : y ≠ sampleEllipticCurve.toAffine.negY x y := by
    simpa [WeierstrassCurve.Affine.negY, sampleEllipticCurve] using hy
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
  have h2y : (2 : ZMod 31) * y ≠ 0 := by
    intro h0
    apply hy
    linear_combination h0
  have hslope : sampleEllipticCurve.toAffine.slope x x y y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
    have hnum : 3 * x ^ 2 + 2 * sampleEllipticCurve.toAffine.a₂ * x +
        sampleEllipticCurve.toAffine.a₄ - sampleEllipticCurve.toAffine.a₁ * y =
        3 * x ^ 2 + 1 := by
      change 3 * x ^ 2 + 2 * 0 * x + 1 - 0 * y = 3 * x ^ 2 + 1
      ring
    have hden : y - sampleEllipticCurve.toAffine.negY x y = 2 * y := by
      rw [WeierstrassCurve.Affine.negY]
      change y - (-y - 0 * x - 0) = 2 * y
      ring
    rw [hnum, hden, div_eq_iff h2y]
    exact hℓ.symm
  have haddX : sampleEllipticCurve.toAffine.addX x x ℓ = x₃ := by
    rw [WeierstrassCurve.Affine.addX]
    change ℓ ^ 2 + 0 * ℓ - 0 - x - x = x₃
    linear_combination hx₃
  have haddY : sampleEllipticCurve.toAffine.addY x x y ℓ = y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX]
    change -(ℓ * (x₃ - x) + y) - 0 * x₃ - 0 = y₃
    linear_combination hy₃
  congr 1 <;> simp only [hslope, haddX, haddY]

/-- Nonsingularity of `(0, 9)` on `sampleEllipticCurve`. -/
theorem sampleCurve_nonsingular :
    sampleEllipticCurve.toAffine.Nonsingular (0 : ZMod 31) (9 : ZMod 31) :=
  sampleCurve_ns 0 9 (by decide) (by decide)

private theorem sampleCurve_ns_2 :
    sampleEllipticCurve.toAffine.Nonsingular (20 : ZMod 31) (14 : ZMod 31) :=
  sampleCurve_ns 20 14 (by decide) (by decide)

private theorem sampleCurve_ns_3 :
    sampleEllipticCurve.toAffine.Nonsingular (13 : ZMod 31) (11 : ZMod 31) :=
  sampleCurve_ns 13 11 (by decide) (by decide)

private theorem sampleCurve_ns_4 :
    sampleEllipticCurve.toAffine.Nonsingular (5 : ZMod 31) (26 : ZMod 31) :=
  sampleCurve_ns 5 26 (by decide) (by decide)

private theorem sampleCurve_ns_5 :
    sampleEllipticCurve.toAffine.Nonsingular (14 : ZMod 31) (24 : ZMod 31) :=
  sampleCurve_ns 14 24 (by decide) (by decide)

private theorem sampleCurve_ns_8 :
    sampleEllipticCurve.toAffine.Nonsingular (18 : ZMod 31) (17 : ZMod 31) :=
  sampleCurve_ns 18 17 (by decide) (by decide)

private theorem sampleCurve_ns_9 :
    sampleEllipticCurve.toAffine.Nonsingular (22 : ZMod 31) (26 : ZMod 31) :=
  sampleCurve_ns 22 26 (by decide) (by decide)

private theorem sampleCurve_ns_16 :
    sampleEllipticCurve.toAffine.Nonsingular (11 : ZMod 31) (11 : ZMod 31) :=
  sampleCurve_ns 11 11 (by decide) (by decide)

private theorem sampleCurve_ns_32 :
    sampleEllipticCurve.toAffine.Nonsingular (14 : ZMod 31) (7 : ZMod 31) :=
  sampleCurve_ns 14 7 (by decide) (by decide)

private theorem sampleCurve_ns_36 :
    sampleEllipticCurve.toAffine.Nonsingular (0 : ZMod 31) (22 : ZMod 31) :=
  sampleCurve_ns 0 22 (by decide) (by decide)

/-- Concrete base point `P = (0, 9)` of prime order `37` on `y² = x³ + x + 19` over `𝔽_31`. -/
@[expose] def sampleECPoint : sampleEllipticCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 9 sampleCurve_nonsingular

private theorem sampleP2_eq :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    sampleECPoint + sampleECPoint =
      WeierstrassCurve.Affine.Point.some 20 14 sampleCurve_ns_2 :=
  sampleCurve_double 0 9 20 14 19 sampleCurve_nonsingular sampleCurve_ns_2
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP4_eq :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 20 14 sampleCurve_ns_2 +
      WeierstrassCurve.Affine.Point.some 20 14 sampleCurve_ns_2 =
      WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 :=
  sampleCurve_double 20 14 5 26 13 sampleCurve_ns_2 sampleCurve_ns_4
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP8_eq :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 +
      WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 =
      WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 :=
  sampleCurve_double 5 26 18 17 11 sampleCurve_ns_4 sampleCurve_ns_8
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP16_eq :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 +
      WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 =
      WeierstrassCurve.Affine.Point.some 11 11 sampleCurve_ns_16 :=
  sampleCurve_double 18 17 11 11 4 sampleCurve_ns_8 sampleCurve_ns_16
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP32_eq :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 11 11 sampleCurve_ns_16 +
      WeierstrassCurve.Affine.Point.some 11 11 sampleCurve_ns_16 =
      WeierstrassCurve.Affine.Point.some 14 7 sampleCurve_ns_32 :=
  sampleCurve_double 11 11 14 7 25 sampleCurve_ns_16 sampleCurve_ns_32
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP3_add :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 20 14 sampleCurve_ns_2 + sampleECPoint =
      WeierstrassCurve.Affine.Point.some 13 11 sampleCurve_ns_3 :=
  sampleCurve_add_ne 20 14 0 9 13 11 8 sampleCurve_ns_2 sampleCurve_nonsingular sampleCurve_ns_3
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP5_add :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 + sampleECPoint =
      WeierstrassCurve.Affine.Point.some 14 24 sampleCurve_ns_5 :=
  sampleCurve_add_ne 5 26 0 9 14 24 22 sampleCurve_ns_4 sampleCurve_nonsingular sampleCurve_ns_5
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP9_add :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 + sampleECPoint =
      WeierstrassCurve.Affine.Point.some 22 26 sampleCurve_ns_9 :=
  sampleCurve_add_ne 18 17 0 9 22 26 28 sampleCurve_ns_8 sampleCurve_nonsingular sampleCurve_ns_9
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleP36_add :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    WeierstrassCurve.Affine.Point.some 14 7 sampleCurve_ns_32 +
      WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 =
      WeierstrassCurve.Affine.Point.some 0 22 sampleCurve_ns_36 :=
  sampleCurve_add_ne 14 7 5 26 0 22 22 sampleCurve_ns_32 sampleCurve_ns_4 sampleCurve_ns_36
    (by decide) (by decide) (by decide) (by decide)

private theorem sampleECPoint_smul_four :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    (4 : ℕ) • sampleECPoint = WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  calc (4 : ℕ) • sampleECPoint
      = (sampleECPoint + sampleECPoint) + (sampleECPoint + sampleECPoint) := by module
    _ = WeierstrassCurve.Affine.Point.some 5 26 sampleCurve_ns_4 := by
        rw [sampleP2_eq, sampleP4_eq]

private theorem sampleECPoint_smul_eight :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    (8 : ℕ) • sampleECPoint = WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  calc (8 : ℕ) • sampleECPoint
      = (4 : ℕ) • sampleECPoint + (4 : ℕ) • sampleECPoint := by module
    _ = WeierstrassCurve.Affine.Point.some 18 17 sampleCurve_ns_8 := by
        rw [sampleECPoint_smul_four, sampleP8_eq]

/-- Explicit scalar multiple `3 • P = (13, 11)` on `sampleEllipticCurve`. -/
theorem sampleECPoint_smul_three :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    ∃ hns : sampleEllipticCurve.toAffine.Nonsingular 13 11,
      (3 : ℕ) • sampleECPoint = WeierstrassCurve.Affine.Point.some 13 11 hns := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨sampleCurve_ns_3, ?_⟩
  calc (3 : ℕ) • sampleECPoint
      = (sampleECPoint + sampleECPoint) + sampleECPoint := by module
    _ = WeierstrassCurve.Affine.Point.some 13 11 sampleCurve_ns_3 := by
        rw [sampleP2_eq, sampleP3_add]

/-- Explicit scalar multiple `5 • P = (14, 24)` on `sampleEllipticCurve`. -/
theorem sampleECPoint_smul_five :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    ∃ hns : sampleEllipticCurve.toAffine.Nonsingular 14 24,
      (5 : ℕ) • sampleECPoint = WeierstrassCurve.Affine.Point.some 14 24 hns := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨sampleCurve_ns_5, ?_⟩
  calc (5 : ℕ) • sampleECPoint
      = (4 : ℕ) • sampleECPoint + sampleECPoint := by module
    _ = WeierstrassCurve.Affine.Point.some 14 24 sampleCurve_ns_5 := by
        rw [sampleECPoint_smul_four, sampleP5_add]

/-- Explicit scalar multiple `9 • P = (22, 26)` on `sampleEllipticCurve`. -/
theorem sampleECPoint_smul_nine :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    ∃ hns : sampleEllipticCurve.toAffine.Nonsingular 22 26,
      (9 : ℕ) • sampleECPoint = WeierstrassCurve.Affine.Point.some 22 26 hns := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨sampleCurve_ns_9, ?_⟩
  calc (9 : ℕ) • sampleECPoint
      = (8 : ℕ) • sampleECPoint + sampleECPoint := by module
    _ = WeierstrassCurve.Affine.Point.some 22 26 sampleCurve_ns_9 := by
        rw [sampleECPoint_smul_eight, sampleP9_add]

/-- Additive order of `sampleECPoint = (0, 9)` on `y² = x³ + x + 19` over `𝔽_31` is `37`. -/
theorem sampleECPoint_addOrderOf :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    addOrderOf sampleECPoint = 37 := by
  have hneg : (22 : ZMod 31) = -(9 : ZMod 31) := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hP37 : WeierstrassCurve.Affine.Point.some 0 22 sampleCurve_ns_36 + sampleECPoint = 0 := by
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
    rw [WeierstrassCurve.Affine.negY]
    change (22 : ZMod 31) = -9 - 0 * 0 - 0
    linear_combination hneg
  have h16eq : (16 : ℕ) • sampleECPoint =
      WeierstrassCurve.Affine.Point.some 11 11 sampleCurve_ns_16 := by
    calc (16 : ℕ) • sampleECPoint
        = (8 : ℕ) • sampleECPoint + (8 : ℕ) • sampleECPoint := by module
      _ = WeierstrassCurve.Affine.Point.some 11 11 sampleCurve_ns_16 := by
          rw [sampleECPoint_smul_eight, sampleP16_eq]
  have h32eq : (32 : ℕ) • sampleECPoint =
      WeierstrassCurve.Affine.Point.some 14 7 sampleCurve_ns_32 := by
    calc (32 : ℕ) • sampleECPoint
        = (16 : ℕ) • sampleECPoint + (16 : ℕ) • sampleECPoint := by module
      _ = WeierstrassCurve.Affine.Point.some 14 7 sampleCurve_ns_32 := by
          rw [h16eq, sampleP32_eq]
  have h37 : (37 : ℕ) • sampleECPoint = 0 := by
    calc (37 : ℕ) • sampleECPoint
        = ((32 : ℕ) • sampleECPoint + (4 : ℕ) • sampleECPoint) + sampleECPoint := by module
      _ = 0 := by rw [h32eq, sampleECPoint_smul_four, sampleP36_add, hP37]
  have hne : sampleECPoint ≠ 0 := by
    intro h
    cases h
  exact addOrderOf_eq_prime h37 hne

/-- Concrete ECDSA parameters `(p = 31, q = 37, E : y² = x³ + x + 19, P = (0, 9))`. -/
@[expose] def sampleECDSAParams : ECDSAParams (Fin 3) where
  p := 31
  q := 37
  hp := by decide
  hq := by decide
  E := sampleEllipticCurve
  P := sampleECPoint
  hP_order := sampleECPoint_addOrderOf
  h := ![12, 9, 10]

/-- Unconditional non-vacuity of ECDSA signing and verification on
`E : y² = x³ + x + 19` over `𝔽_31` with base point `P = (0, 9)` of order `37`. -/
theorem ecdsa_nonvacuity :
    ∃ (C : ECDSAParams (Fin 3)) (a k : ℕ) (sig : Signature C.q),
      C.IsSignedBy a 0 k sig ∧ C.verify (C.publicKey a) 0 sig := by
  have h3 : (3 : ZMod 37) ≠ 0 := by decide
  have h3mul : (3 : ZMod 37) * 1 = 12 + 5 * 13 := by decide
  have hr_eq : (13 : ZMod 37) = ((13 : ZMod 31).val : ZMod 37) := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨h3P_ns, h3P⟩ := sampleECPoint_smul_three
  have hs_eq : (1 : ZMod 37) = (3 : ZMod 37)⁻¹ * (12 + 5 * 13) := by
    apply mul_left_cancel₀ h3
    rw [mul_inv_cancel_left₀ h3]
    exact h3mul
  have hsig : sampleECDSAParams.IsSignedBy 5 0 3 ⟨13, 1, by decide, by decide⟩ :=
    ⟨by decide, by decide, by decide, by decide,
      ⟨13, 11, h3P_ns, h3P, hr_eq⟩, hs_eq⟩
  exact ⟨sampleECDSAParams, 5, 3, ⟨13, 1, by decide, by decide⟩, hsig,
    sampleECDSAParams.verify_of_isSignedBy hsig⟩

end Papers.arxiv_2307_03979
