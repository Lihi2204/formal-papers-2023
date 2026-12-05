module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Citadel: Self-Sovereign
   Identities on Dusk Network", arXiv:2301.09378, https://arxiv.org/abs/2301.09378. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries for Citadel (`arXiv:2301.09378`)

This module formalizes the cryptographic primitives and algebraic structures introduced in
Section 2 (, `main.tex:206-338`) of Xavier Salleras,
*Citadel: Self-Sovereign Identities on Dusk Network* (`arXiv:2301.09378`), reusing canonical
`Mathlib` and `CslibFrontier` carriers directly.

## Main definitions

* `shortWeierstrass`, `bls12381Curve`, `BilinearPairing`, `TwistedEdwardsCurve`, `jubjubCurve`,
  `TwistedEdwardsCurve.pointEquivEdwards`: short Weierstrass curves, bilinear pairings,
  BLS12-381, and Jubjub with an explicit isomorphism to `CslibFrontier`'s untwisted
  `EdwardsCurve` whenever `-1` is a square.
* `KaryMerkleTree`, `KaryMerkleProof`, `karyMerkleRoot`, `karyMerkleProve`, `karyMerkleVerify`:
  $k$-ary Merkle trees of height $h$ with position-indexed membership proofs (`main.tex:259-272`).
* `singleSchnorrSigma`, `singleSchnorrROM`, `doubleSchnorrSigma`, `doubleSchnorrROM`,
  `doubleKeyGen`: single-key and double-key Schnorr signatures matching the exact sign convention
  `u = r - c * sk` and verification equations `R = u • G + c • pk` (and `R' = u • G' + c • pk'`)
  from Section 2.4 (, `main.tex:274-306`).

## Main results

* `shortWeierstrass_Δ`, `shortWeierstrass_isElliptic_iff`: exact discriminant characterization
  `Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2)` for short Weierstrass curves, together with compiling
  counterexamples (`ellipticCurve_discriminant_counterexample` and
  `ellipticCurve_discriminant_false_negative`) documenting the sign discrepancy `4a³ - 27b² ≠ 0`
  in Definition 2.1 (`main.tex:217`).
* `bls12381Curve_isElliptic`: smoothness of `Y² = X³ + 4` over any field of characteristic
  not `2` or `3`.
* `pedersen_perfectlyHiding`, `pedersen_statisticalHiding`, `pedersen_binding_of_discreteLog`,
  `pedersen_binding_prob_of_discreteLog`, `pedersen_opening_okamoto_security`: perfect and
  statistical hiding, computational binding under discrete logarithm, and Okamoto zero-knowledge
  opening proof recalled from `CslibFrontier`.
* `karyMerkleVerify_prove`, `karyMerkleProof_totalNodes_le`,
  `karyMerkle_exists_collision_of_two_openings`, `binaryMerkle_positionBinding`:
  completeness, $O(kh)$ communication complexity, deterministic collision extraction for general
  $k$-ary trees, and PPT computational position binding for binary trees from `CslibFrontier`.
* `singleSchnorrROM_correct`, `singleSchnorrROM_eufCma_bound`,
  `singleSchnorrNative_eufCma_of_discreteLog`: completeness and ROM EUF-CMA security of single-key
  Schnorr signatures under discrete logarithm.
* `doubleSchnorr_complete`, `doubleSchnorr_specialSoundness`, `doubleSchnorr_specialHVZK`,
  `doubleSchnorrROM_correct`, `doubleSchnorrROM_eufCma_bound`,
  `doubleKeyOneWayGame_eq_singleOneWayGame`, `doubleKeyRel_unique_snd`:
  full Sigma-protocol security, exact ROM EUF-CMA reduction via Fiat–Shamir, zero-loss reduction
  of double-key one-wayness to single-generator discrete logarithm, and uniqueness of the
  nullification public key `pk' = sk • G'`.
-/

public section

namespace Papers.arxiv_2301_09378

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 2.1: Elliptic curves, bilinear pairings, BLS12-381, and Jubjub -/

/-- Short Weierstrass curve `Y² = X³ + aX + b` over a ring `R` (`main.tex:214-218`),
reusing Mathlib's canonical `WeierstrassCurve`. -/
@[expose] def shortWeierstrass {R : Type*} [Zero R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- The discriminant of the short Weierstrass curve `Y² = X³ + aX + b` is
`-16 * (4 * a ^ 3 + 27 * b ^ 2)`. -/
theorem shortWeierstrass_Δ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Over a field `F` of characteristic `≠ 2`, `Y² = X³ + aX + b` defines a smooth elliptic curve
(`IsUnit W.Δ`) if and only if `4 * a ^ 3 + 27 * b ^ 2 ≠ 0` (repaired sign for Definition 2.1,
`main.tex:217`). -/
theorem shortWeierstrass_isElliptic_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F) :
    IsUnit (shortWeierstrass a b).Δ ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [shortWeierstrass_Δ, isUnit_iff_ne_zero, mul_ne_zero_iff]
  have h16 : (-16 : F) ≠ 0 := by
    have hpow : (2 : F) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have h16eq : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [h16eq]
    exact neg_ne_zero.mpr hpow
  exact ⟨fun h => h.2, fun h => ⟨h16, h⟩⟩

/-- **Formalization note witness (Definition 2.1, `main.tex:217`)**: over `ZMod 7` (a prime field
of characteristic `7 ∉ {2, 3}`), the coefficients `a = -3`, `b = 2` satisfy the paper's literal
condition `4 * a ^ 3 - 27 * b ^ 2 ≠ 0`, yet `Δ = 0` and `(1, 0)` is a singular affine point on
`Y² = X³ - 3X + 2 = (X - 1)² (X + 2)`. -/
theorem ellipticCurve_discriminant_counterexample :
    let a : ZMod 7 := -3
    let b : ZMod 7 := 2
    4 * a ^ 3 - 27 * b ^ 2 ≠ 0 ∧
      (shortWeierstrass a b).Δ = 0 ∧
      (shortWeierstrass a b).toAffine.Equation 1 0 ∧
      ¬ (shortWeierstrass a b).toAffine.Nonsingular 1 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [shortWeierstrass_Δ]
    decide
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [shortWeierstrass, WeierstrassCurve.toAffine]
    decide
  · rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp only [shortWeierstrass, WeierstrassCurve.toAffine]
    rintro ⟨_, h | h⟩ <;> revert h <;> decide

/-- **Formalization note converse witness (Definition 2.1, `main.tex:217`)**: over `ZMod 7`,
the coefficients `a = 3`, `b = 2` violate the literal condition `4 * a ^ 3 - 27 * b ^ 2 ≠ 0`,
yet `Y² = X³ + 3X + 2` is a smooth elliptic curve (`IsUnit Δ`). -/
theorem ellipticCurve_discriminant_false_negative :
    let a : ZMod 7 := 3
    let b : ZMod 7 := 2
    4 * a ^ 3 - 27 * b ^ 2 = 0 ∧ IsUnit (shortWeierstrass a b).Δ := by
  refine ⟨by decide, ?_⟩
  rw [shortWeierstrass_Δ]
  exact ⟨⟨2, 4, by decide, by decide⟩, by decide⟩

/-- The BLS12-381 Weierstrass curve `E : Y² = X³ + 4` over a field `F` (`main.tex:228-230`). -/
@[expose] def bls12381Curve (F : Type*) [Field F] : WeierstrassCurve F :=
  shortWeierstrass 0 4

/-- `bls12381Curve F` has discriminant `-6912` and is smooth whenever `char F ∉ {2, 3}`. -/
theorem bls12381Curve_isElliptic {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    IsUnit (bls12381Curve F).Δ := by
  rw [bls12381Curve, shortWeierstrass_isElliptic_iff h2]
  have h432 : (4 * (0 : F) ^ 3 + 27 * 4 ^ 2 : F) = 2 ^ 4 * 3 ^ 3 := by ring
  rw [h432]
  exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)

/-- A bilinear pairing `e : G₁ × G₂ → GT` between `ZMod p`-modules (`main.tex:221-225`),
written additively in `G₁`, `G₂`, and `GT` (corresponding to `Multiplicative GT` with
`e(aP, bQ) = e(P, Q)^(ab)`). -/
@[ext] structure BilinearPairing (p : ℕ) (G₁ G₂ GT : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup GT] [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT] where
  /-- Underlying `ZMod p`-bilinear map `G₁ →ₗ G₂ →ₗ GT`. -/
  map : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] GT

/-- Evaluation of a `BilinearPairing` satisfies `e(a • P, b • Q) = (a * b) • e(P, Q)`
(`main.tex:224`). -/
theorem BilinearPairing.map_smul_smul {p : ℕ} {G₁ G₂ GT : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup GT] [Module (ZMod p) G₁] [Module (ZMod p) G₂]
    [Module (ZMod p) GT] (e : BilinearPairing p G₁ G₂ GT) (a b : ZMod p) (P : G₁) (Q : G₂) :
    e.map (a • P) (b • Q) = (a * b) • e.map P Q := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- A twisted Edwards curve `a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2` over a commutative ring
`R`, covering Jubjub (`a = -1`, `d = -10240 / 10241`, `main.tex:231`). -/
@[ext] structure TwistedEdwardsCurve (R : Type*) [CommRing R] where
  /-- Coefficient of `x ^ 2`. -/
  a : R
  /-- Parameter `d` in `a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2`. -/
  d : R
  /-- Non-degeneracy: `a ≠ 0`. -/
  a_ne_zero : a ≠ 0
  /-- Non-degeneracy: `d ≠ 0`. -/
  d_ne_zero : d ≠ 0
  /-- Non-degeneracy: `a ≠ d`. -/
  a_ne_d : a ≠ d

/-- Affine curve equation `a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2` for a twisted Edwards
curve. -/
@[expose] def TwistedEdwardsCurve.Equation {R : Type*} [CommRing R]
    (E : TwistedEdwardsCurve R) (x y : R) : Prop :=
  E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

/-- An affine point `(x, y)` on a twisted Edwards curve. -/
@[ext] structure TwistedEdwardsCurve.Point {R : Type*} [CommRing R]
    (E : TwistedEdwardsCurve R) where
  /-- The `x`-coordinate. -/
  x : R
  /-- The `y`-coordinate. -/
  y : R
  /-- Proof that `(x, y)` satisfies the twisted Edwards equation. -/
  eq : E.Equation x y

/-- The neutral point `(0, 1)` on any twisted Edwards curve. -/
@[expose] def TwistedEdwardsCurve.zero {R : Type*} [CommRing R]
    (E : TwistedEdwardsCurve R) : E.Point where
  x := 0
  y := 1
  eq := by simp [TwistedEdwardsCurve.Equation]

/-- The Jubjub curve `-X² + Y² = 1 + (-10240 / 10241) X² Y²` over a field `F`
(`main.tex:231`), valid whenever `10240 ≠ 0` and `10241 ≠ 0` in `F`. -/
def jubjubCurve (F : Type*) [Field F] (h10240 : (10240 : F) ≠ 0)
    (h10241 : (10241 : F) ≠ 0) : TwistedEdwardsCurve F where
  a := -1
  d := -(10240 : F) / 10241
  a_ne_zero := neg_ne_zero.mpr one_ne_zero
  d_ne_zero := div_ne_zero (neg_ne_zero.mpr h10240) h10241
  a_ne_d := by
    intro h
    have hmul : (-1 : F) * 10241 = -(10240 : F) := by
      have := congrArg (· * (10241 : F)) h
      simpa [div_mul_cancel₀ _ h10241] using this
    have h1 : (1 : F) = 0 := by linear_combination -hmul
    exact one_ne_zero h1

/-- The `a`-parameter of `jubjubCurve` is `-1`. -/
@[simp] theorem jubjubCurve_a {F : Type*} [Field F] (h10240 : (10240 : F) ≠ 0)
    (h10241 : (10241 : F) ≠ 0) :
    (jubjubCurve F h10240 h10241).a = -1 := by
  unfold jubjubCurve
  rfl

/-- The `d`-parameter of `jubjubCurve` is `-10240 / 10241`. -/
@[simp] theorem jubjubCurve_d {F : Type*} [Field F] (h10240 : (10240 : F) ≠ 0)
    (h10241 : (10241 : F) ≠ 0) :
    (jubjubCurve F h10240 h10241).d = -(10240 : F) / 10241 := by
  unfold jubjubCurve
  rfl

/-- When `E.a = -1`, the untwisted `EdwardsCurve` with parameter `-E.d` corresponding to `E`. -/
@[expose] def TwistedEdwardsCurve.toEdwards {F : Type*} [Field F] (E : TwistedEdwardsCurve F)
    (ha : E.a = -1) : EdwardsCurve F where
  d := -E.d
  d_ne_zero := neg_ne_zero.mpr E.d_ne_zero
  d_ne_one := fun h => E.a_ne_d (by rw [ha]; linear_combination h)

/-- Explicit coordinate isomorphism `(x, y) ↦ (i * x, y)` between a twisted Edwards curve with
`a = -1` (such as Jubjub over a field where `-1 = i²`, e.g. `p ≡ 1 (mod 4)`) and `CslibFrontier`'s
canonical untwisted `EdwardsCurve` with parameter `-d`. -/
@[expose] def TwistedEdwardsCurve.pointEquivEdwards {F : Type*} [Field F]
    (E : TwistedEdwardsCurve F) (ha : E.a = -1) {i : F} (hi : i ^ 2 = -1) :
    E.Point ≃ (E.toEdwards ha).Point where
  toFun P :=
    ⟨i * P.x, P.y, by
      have hP := P.eq
      simp only [TwistedEdwardsCurve.Equation, ha] at hP
      simp only [EdwardsCurve.Equation, TwistedEdwardsCurve.toEdwards]
      have hix : (i * P.x) ^ 2 = -P.x ^ 2 := by
        calc (i * P.x) ^ 2 = i ^ 2 * P.x ^ 2 := mul_pow i P.x 2
          _ = -1 * P.x ^ 2 := by rw [hi]
          _ = -P.x ^ 2 := by ring
      rw [hix]
      linear_combination hP⟩
  invFun Q :=
    ⟨-i * Q.x, Q.y, by
      have hQ := Q.eq
      simp only [EdwardsCurve.Equation, TwistedEdwardsCurve.toEdwards] at hQ
      simp only [TwistedEdwardsCurve.Equation, ha]
      have hix : (-i * Q.x) ^ 2 = -Q.x ^ 2 := by
        calc (-i * Q.x) ^ 2 = (-i) ^ 2 * Q.x ^ 2 := mul_pow (-i) Q.x 2
          _ = i ^ 2 * Q.x ^ 2 := by ring
          _ = -1 * Q.x ^ 2 := by rw [hi]
          _ = -Q.x ^ 2 := by ring
      rw [hix]
      linear_combination hQ⟩
  left_inv P := by
    apply TwistedEdwardsCurve.Point.ext
    · calc -i * (i * P.x) = -(i ^ 2) * P.x := by ring
        _ = -(-1) * P.x := by rw [hi]
        _ = P.x := by ring
    · rfl
  right_inv Q := by
    apply EdwardsCurve.Point.ext
    · calc i * (-i * Q.x) = -(i ^ 2) * Q.x := by ring
        _ = -(-1) * Q.x := by rw [hi]
        _ = Q.x := by ring
    · rfl

/-- Complete addition law on a twisted Edwards curve with `a = -1`, transferred from
`CslibFrontier`'s `EdwardsCurve.add` whenever `i ^ 2 = -1` and `¬IsSquare (-E.d)`. -/
def TwistedEdwardsCurve.add {F : Type*} [Field F] (E : TwistedEdwardsCurve F)
    (ha : E.a = -1) {i : F} (hi : i ^ 2 = -1) (hd : ¬IsSquare (-E.d))
    (P Q : E.Point) : E.Point :=
  (E.pointEquivEdwards ha hi).symm
    ((E.toEdwards ha).add hd (E.pointEquivEdwards ha hi P) (E.pointEquivEdwards ha hi Q))

/-- The transferred twisted Edwards addition is commutative. -/
theorem TwistedEdwardsCurve.add_comm {F : Type*} [Field F] (E : TwistedEdwardsCurve F)
    (ha : E.a = -1) {i : F} (hi : i ^ 2 = -1) (hd : ¬IsSquare (-E.d)) (P Q : E.Point) :
    E.add ha hi hd P Q = E.add ha hi hd Q P := by
  unfold TwistedEdwardsCurve.add
  rw [EdwardsCurve.add_comm (E := E.toEdwards ha) hd]

/-- `(0, 1)` is the left identity of twisted Edwards addition. -/
theorem TwistedEdwardsCurve.zero_add {F : Type*} [Field F] (E : TwistedEdwardsCurve F)
    (ha : E.a = -1) {i : F} (hi : i ^ 2 = -1) (hd : ¬IsSquare (-E.d)) (P : E.Point) :
    E.add ha hi hd E.zero P = P := by
  have hz : E.pointEquivEdwards ha hi E.zero = (E.toEdwards ha).zero := by
    apply EdwardsCurve.Point.ext
    · simp [TwistedEdwardsCurve.pointEquivEdwards, TwistedEdwardsCurve.zero, EdwardsCurve.zero_x]
    · simp [TwistedEdwardsCurve.pointEquivEdwards, TwistedEdwardsCurve.zero, EdwardsCurve.zero_y]
  unfold TwistedEdwardsCurve.add
  rw [hz, EdwardsCurve.zero_add (E := E.toEdwards ha) hd, Equiv.symm_apply_apply]

/-! ### Section 2.2: Pedersen commitments & cryptographic hash functions -/

/-- Pedersen commitment in a prime-order group `G` (`main.tex:242-250`):
`Com_(G, G')(m; r) = m • G + r • G'`. -/
@[expose] def pedersenCom {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (m r : ZMod t) : G :=
  m • g + r • g'

/-- Commuted additive form `pedersenCom g g' m r = r • g' + m • g`. -/
theorem pedersenCom_comm_add {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (m r : ZMod t) :
    pedersenCom g g' m r = r • g' + m • g :=
  add_comm _ _

/-- **Explicit discrete-logarithm extraction from a Pedersen double opening** (`main.tex:250,
633`): in a prime-order group with `g ≠ 0` and `g' = α • g`, two openings `(m₀, r₀)` and
`(m₁, r₁)` with `m₀ ≠ m₁` to the same commitment recover `α = (r₁ - r₀)⁻¹ * (m₀ - m₁)`. -/
theorem pedersenCom_eq_extract_dlog {t : ℕ} [Fact t.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod t) G] {g : G} (hg : g ≠ 0) (α m₀ r₀ m₁ r₁ : ZMod t) (hne : m₀ ≠ m₁)
    (heq : pedersenCom g (α • g) m₀ r₀ = pedersenCom g (α • g) m₁ r₁) :
    (r₁ - r₀)⁻¹ * (m₀ - m₁) = α := by
  have hlin : ((m₀ - m₁) - (r₁ - r₀) * α) • g = 0 := by
    simp only [pedersenCom] at heq
    have hdiff : (m₀ • g + r₀ • (α • g)) - (m₁ • g + r₁ • (α • g)) = 0 := sub_eq_zero.mpr heq
    have hrearr : ((m₀ - m₁) - (r₁ - r₀) * α) • g =
        (m₀ • g + r₀ • (α • g)) - (m₁ • g + r₁ • (α • g)) := by
      simp only [sub_smul, mul_smul]
      abel
    rw [hrearr, hdiff]
  have hscal : m₀ - m₁ = (r₁ - r₀) * α :=
    sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hg)
  have hrne : r₁ - r₀ ≠ 0 := by
    intro hr
    rw [hr, zero_mul] at hscal
    exact hne (sub_eq_zero.mp hscal)
  rw [hscal, inv_mul_cancel_left₀ hrne]

/-- Pedersen commitment agrees identically with `CslibFrontier`'s
`PrimeOrderGroupFamily.pedersenCommit`. -/
theorem pedersenCom_eq_cslib {F : PrimeOrderGroupFamily} (d : F.Desc) (h : F.Carrier d)
    (m r : ZMod (F.order d)) :
    pedersenCom (F.generator d) h m r = F.pedersenCommit d h m r := rfl

/-- **Perfect hiding of Pedersen commitments** (`main.tex:250`, recalled from `CslibFrontier`):
for every non-identity second generator `h ≠ 0`, `F.pedersen d` is perfectly hiding at `h`,
giving zero distinguishing advantage to any (even computationally unbounded) adversary. -/
theorem pedersen_perfectlyHiding {F : PrimeOrderGroupFamily} (d : F.Desc) {h : F.Carrier d}
    (hh : h ≠ 0) :
    (F.pedersen d).PerfectlyHidingAt h :=
  F.pedersen_perfectlyHidingAt d hh

/-- **Statistical hiding of Pedersen commitments** (`main.tex:250`, recalled from `CslibFrontier`):
for any setup with exponentially large group order, `F.pedersenScheme` is statistically hiding. -/
theorem pedersen_statisticalHiding {F : PrimeOrderGroupFamily} (setup : ℕ → PMF F.Desc)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.pedersenScheme.StatisticalHiding (F.pedersenKeyDist setup) :=
  F.pedersenScheme_statisticalHiding_ideal setup hm0 hm hinv

/-- **Computational binding of Pedersen commitments under Discrete Log** (`main.tex:250`):
combining `CslibFrontier`'s exact reduction `succProbability_pedersenBindingGame_le_discreteLogGame`
and PPT certificate `isPPTOn_pedersenToDLAdversary`. -/
theorem pedersen_binding_of_discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup) :
    F.pedersenScheme.Binding (F.pedersenKeyDist setup) := by
  intro adversary hA
  exact negligible_of_le (hDL (F.pedersenToDLAdversary adversary)
      (F.isPPTOn_pedersenToDLAdversary hA))
    (F.succProbability_pedersenBindingGame_le_discreteLogGame setup adversary)

/-- **Computational binding of Pedersen commitments under fair-coin key generation**
(`main.tex:250`, recalled directly from `CslibFrontier`). -/
theorem pedersen_binding_prob_of_discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup) :
    F.pedersenScheme.Binding (F.pedersenKeyDistProb setup) :=
  PrimeOrderGroupFamily.DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb hDL

/-- **Zero-knowledge proof of knowledge of a Pedersen commitment opening** (`main.tex:635`):
recalled directly from `CslibFrontier`'s Okamoto Sigma protocol (`SigmaProtocol.okamoto`). -/
theorem pedersen_opening_okamoto_security {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (ι : C ↪ ZMod q) (g g' : G) :
    (SigmaProtocol.okamoto ι g g').Complete (fun w c => pedersenCom g g' w.1 w.2 = c) ∧
    (SigmaProtocol.okamoto ι g g').SpecialSoundness (fun w c => pedersenCom g g' w.1 w.2 = c)
      (SigmaProtocol.linearExtract ι) ∧
    (SigmaProtocol.okamoto ι g g').SpecialHVZK (fun w c => pedersenCom g g' w.1 w.2 = c)
      (SigmaProtocol.linearSimulate
        (fun _ => (LinearMap.toSpanSingleton (ZMod q) G g).coprod
          (LinearMap.toSpanSingleton (ZMod q) G g')) id ι) :=
  ⟨SigmaProtocol.okamoto_complete, SigmaProtocol.okamoto_specialSoundness,
    SigmaProtocol.okamoto_specialHVZK⟩

/-! ### Section 2.3: $k$-ary Merkle trees and soundness under collision resistance -/

/-- A complete $k$-ary Merkle tree of height `h` with leaves of type `α` (`main.tex:259-272`). -/
inductive KaryMerkleTree (k : ℕ) (α : Type*) : ℕ → Type _ where
  /-- A leaf at level `0` storing a value `x : α`. -/
  | leaf (x : α) : KaryMerkleTree k α 0
  /-- An internal node at height `h + 1` with `k` children subtrees of height `h`. -/
  | node {h : ℕ} (children : Fin k → KaryMerkleTree k α h) : KaryMerkleTree k α (h + 1)

/-- Compute the root hash of a $k$-ary Merkle tree using node hash `H : (Fin k → α) → α`
(`main.tex:261, 268`). -/
@[expose] def karyMerkleRoot {k : ℕ} {α : Type*} (H : (Fin k → α) → α) :
    {h : ℕ} → KaryMerkleTree k α h → α
  | 0, .leaf x => x
  | _ + 1, .node children => H fun i => karyMerkleRoot H (children i)

/-- A position in a $k$-ary Merkle tree of height `h`: branch indices from root down to leaf. -/
abbrev KaryPosition (k h : ℕ) : Type := Fin h → Fin k

/-- Extract the leaf at position `pos` (where `pos 0` selects the child of the root) in a
$k$-ary Merkle tree of height `h`. -/
@[expose] def karyMerkleLeaf {k : ℕ} {α : Type*} :
    {h : ℕ} → KaryMerkleTree k α h → KaryPosition k h → α
  | 0, .leaf x, _ => x
  | _ + 1, .node children, pos => karyMerkleLeaf (children (pos 0)) (fun i => pos i.succ)

/-- Insert a child hash `x` at index `idx : Fin k` among its `k - 1` ordered siblings
`sibs : Fin (k - 1) → α`, implementing the ordering note in `main.tex:267` (Footnote 1). -/
@[expose] def insertAtSlot {k : ℕ} {α : Type*} (hk : 0 < k) (idx : Fin k) (x : α)
    (sibs : Fin (k - 1) → α) (j : Fin k) : α :=
  if _ : j = idx then x
  else if _ : j.val < idx.val then
    sibs ⟨j.val, by omega⟩
  else
    sibs ⟨j.val - 1, by omega⟩

/-- Extract the `k - 1` siblings of index `idx : Fin k` from a full `k`-tuple `vals : Fin k → α`. -/
@[expose] def siblingsOf {k : ℕ} {α : Type*} (idx : Fin k) (vals : Fin k → α)
    (s : Fin (k - 1)) : α :=
  if _ : s.val < idx.val then
    vals ⟨s.val, by omega⟩
  else
    vals ⟨s.val + 1, by omega⟩

/-- Reinserting `vals idx` into `siblingsOf idx vals` at slot `idx` recovers `vals` identically. -/
theorem insertAtSlot_siblingsOf {k : ℕ} {α : Type*} (hk : 0 < k) (idx : Fin k)
    (vals : Fin k → α) :
    insertAtSlot hk idx (vals idx) (siblingsOf idx vals) = vals := by
  funext j
  by_cases hj : j = idx
  · simp [insertAtSlot, hj]
  · by_cases hlt : j.val < idx.val
    · simp [insertAtSlot, siblingsOf, hj, hlt]
    · have hgt : idx.val < j.val := by
        have hne : j.val ≠ idx.val := fun h => hj (Fin.ext h)
        omega
      have hnot : ¬ (j.val - 1 < idx.val) := by omega
      have hsub : j.val - 1 + 1 = j.val := by omega
      simp [insertAtSlot, siblingsOf, hj, hlt, hnot, hsub]

/-- A membership proof for a leaf in a $k$-ary Merkle tree of height `h` (`main.tex:265-270`):
for each level `ℓ : Fin h` (from root `0` down to leaf parent `h - 1`), the prover supplies the
branch index `pos ℓ : Fin k` and the `k - 1` sibling hashes `siblings ℓ : Fin (k - 1) → α`. -/
@[ext] structure KaryMerkleProof (k h : ℕ) (α : Type*) where
  /-- Branch index at each level from root (`0`) down to leaf's parent (`h - 1`). -/
  pos : KaryPosition k h
  /-- The `k - 1` sibling hashes at each level. -/
  siblings : Fin h → Fin (k - 1) → α

/-- Generate the $k$-ary Merkle membership proof for position `pos` (`main.tex:265-266`). -/
@[expose] def karyMerkleProve {k : ℕ} {α : Type*} (H : (Fin k → α) → α) :
    {h : ℕ} → KaryMerkleTree k α h → KaryPosition k h → KaryMerkleProof k h α
  | 0, .leaf _, pos => ⟨pos, fun i => Fin.elim0 i⟩
  | _ + 1, .node children, pos =>
    let sub := karyMerkleProve H (children (pos 0)) (fun i => pos i.succ)
    let topSibs := siblingsOf (pos 0) (fun j => karyMerkleRoot H (children j))
    ⟨pos, Fin.cons topSibs sub.siblings⟩

/-- The position stored in `karyMerkleProve H T pos` is `pos`. -/
theorem karyMerkleProve_pos {k : ℕ} {α : Type*} (H : (Fin k → α) → α) :
    {h : ℕ} → (T : KaryMerkleTree k α h) → (pos : KaryPosition k h) →
      (karyMerkleProve H T pos).pos = pos
  | 0, .leaf _, _ => rfl
  | _ + 1, .node _, _ => rfl

/-- Recompute the purported Merkle root from leaf `x` and a $k$-ary proof (`main.tex:267-269`). -/
@[expose] def karyMerkleEval {k : ℕ} {α : Type*} (hk : 0 < k) (H : (Fin k → α) → α) :
    {h : ℕ} → α → KaryMerkleProof k h α → α
  | 0, x, _ => x
  | _ + 1, x, proof =>
    let subProof : KaryMerkleProof k _ α :=
      ⟨fun i => proof.pos i.succ, fun i => proof.siblings i.succ⟩
    let childHash := karyMerkleEval hk H x subProof
    H (insertAtSlot hk (proof.pos 0) childHash (proof.siblings 0))

/-- Verify a $k$-ary Merkle membership proof against a root `r` (`main.tex:269`). -/
@[expose] def karyMerkleVerify {k h : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (H : (Fin k → α) → α) (root x : α) (proof : KaryMerkleProof k h α) : Bool :=
  decide (karyMerkleEval hk H x proof = root)

/-- Verification of a $k$-ary Merkle proof succeeds iff `karyMerkleEval` equals `root`. -/
@[simp] theorem karyMerkleVerify_eq_true_iff {k h : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (H : (Fin k → α) → α) (root x : α) (proof : KaryMerkleProof k h α) :
    karyMerkleVerify hk H root x proof = true ↔ karyMerkleEval hk H x proof = root := by
  simp only [karyMerkleVerify, decide_eq_true_eq]

/-- A height-`0` $k$-ary Merkle tree verifies any leaf `x` against root `x`. -/
theorem karyMerkleVerify_zero {k : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (H : (Fin k → α) → α) (x : α) :
    karyMerkleVerify hk H x x ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ = true := by
  simp only [karyMerkleVerify, karyMerkleEval, decide_true]

/-- **Completeness of $k$-ary Merkle proofs** (`main.tex:265-269`): an honest proof generated by
`karyMerkleProve` always evaluates to `karyMerkleRoot`. -/
theorem karyMerkleEval_prove {k : ℕ} {α : Type*} (hk : 0 < k) (H : (Fin k → α) → α) :
    {h : ℕ} → (T : KaryMerkleTree k α h) → (pos : KaryPosition k h) →
      karyMerkleEval hk H (karyMerkleLeaf T pos) (karyMerkleProve H T pos) = karyMerkleRoot H T
  | 0, .leaf _, _ => rfl
  | _ + 1, .node children, pos => by
    simp only [karyMerkleEval, karyMerkleProve, karyMerkleLeaf, karyMerkleRoot, Fin.cons_zero,
      Fin.cons_succ]
    have hsub :
        (⟨fun i => pos i.succ,
          fun i => (karyMerkleProve H (children (pos 0)) (fun i => pos i.succ)).siblings i⟩ :
            KaryMerkleProof k _ α) =
          karyMerkleProve H (children (pos 0)) (fun i => pos i.succ) := by
      apply KaryMerkleProof.ext
      · exact (karyMerkleProve_pos H (children (pos 0)) (fun i => pos i.succ)).symm
      · rfl
    rw [hsub, karyMerkleEval_prove hk H (children (pos 0)) (fun i => pos i.succ)]
    congr 1
    exact insertAtSlot_siblingsOf hk (pos 0) (fun j => karyMerkleRoot H (children j))

/-- Honest $k$-ary Merkle proofs pass verification. -/
theorem karyMerkleVerify_prove {k h : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (H : (Fin k → α) → α) (T : KaryMerkleTree k α h) (pos : KaryPosition k h) :
    karyMerkleVerify hk H (karyMerkleRoot H T) (karyMerkleLeaf T pos)
      (karyMerkleProve H T pos) = true := by
  simp only [karyMerkleVerify, decide_eq_true_eq]
  exact karyMerkleEval_prove hk H T pos

/-- **Communication complexity of $k$-ary Merkle proofs** (`main.tex:272`):
sending the leaf `x` and `h * (k - 1)` sibling node values requires `1 + h * (k - 1)` node values,
which is at most `k * h` whenever `1 ≤ h` (and `O(k * h)` in general). -/
theorem karyMerkleProof_totalNodes_le {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    1 + h * (k - 1) ≤ k * h := by
  have h1 : h * (k - 1) + h = k * h := by
    calc h * (k - 1) + h = h * (k - 1 + 1) := by ring
      _ = h * k := by rw [Nat.sub_add_cancel hk]
      _ = k * h := Nat.mul_comm h k
  omega

/-- **Soundness of $k$-ary Merkle proofs via deterministic collision extraction**
(`main.tex:272`): if two distinct leaves `x₁ ≠ x₂` verify against the same root `r` at the same
position `pos`, then there exist two distinct `k`-tuples `v₁ ≠ v₂` with `H v₁ = H v₂`. -/
theorem karyMerkle_exists_collision_of_two_openings {k : ℕ} {α : Type*} (hk : 0 < k)
    (H : (Fin k → α) → α) :
    {h : ℕ} → {x₁ x₂ : α} → {p₁ p₂ : KaryMerkleProof k h α} →
      p₁.pos = p₂.pos →
      x₁ ≠ x₂ →
      karyMerkleEval hk H x₁ p₁ = karyMerkleEval hk H x₂ p₂ →
      ∃ v₁ v₂ : Fin k → α, v₁ ≠ v₂ ∧ H v₁ = H v₂
  | 0, _, _, _, _, _, hne, heq => absurd heq hne
  | _ + 1, x₁, x₂, p₁, p₂, hpos, hne, heq => by
    let sub₁ : KaryMerkleProof k _ α := ⟨fun i => p₁.pos i.succ, fun i => p₁.siblings i.succ⟩
    let sub₂ : KaryMerkleProof k _ α := ⟨fun i => p₂.pos i.succ, fun i => p₂.siblings i.succ⟩
    by_cases hchild : karyMerkleEval hk H x₁ sub₁ = karyMerkleEval hk H x₂ sub₂
    · exact karyMerkle_exists_collision_of_two_openings hk H
        (funext fun i => congrFun hpos i.succ) hne hchild
    · refine ⟨insertAtSlot hk (p₁.pos 0) (karyMerkleEval hk H x₁ sub₁) (p₁.siblings 0),
        insertAtSlot hk (p₂.pos 0) (karyMerkleEval hk H x₂ sub₂) (p₂.siblings 0), ?_, heq⟩
      intro hv
      have h0 : p₁.pos 0 = p₂.pos 0 := congrFun hpos 0
      have hat := congrFun hv (p₁.pos 0)
      simp only [insertAtSlot, ↓reduceDIte, h0] at hat
      exact hchild hat

/-- Corollary: if `H` is injective (collision-free), a valid $k$-ary Merkle proof against
`karyMerkleRoot H T` at position `pos` uniquely binds the leaf to `karyMerkleLeaf T pos`. -/
theorem karyMerkle_sound_of_injective {k h : ℕ} {α : Type*} (hk : 0 < k)
    {H : (Fin k → α) → α} (hH : Function.Injective H) (T : KaryMerkleTree k α h)
    {x : α} {proof : KaryMerkleProof k h α}
    (heval : karyMerkleEval hk H x proof = karyMerkleRoot H T) :
    x = karyMerkleLeaf T proof.pos := by
  by_contra hne
  have hhonest := karyMerkleEval_prove hk H T proof.pos
  obtain ⟨v₁, v₂, hvne, hveq⟩ := karyMerkle_exists_collision_of_two_openings hk H
    (p₁ := proof) (p₂ := karyMerkleProve H T proof.pos)
    (karyMerkleProve_pos H T proof.pos).symm hne (heval.trans hhonest.symm)
  exact hvne (hH hveq)

/-- **Computational position binding of binary Merkle trees under CRHF** (`main.tex:272`),
recalled directly from `CslibFrontier.Crypto.Computational.MerkleTree.Binding`. -/
theorem binaryMerkle_positionBinding {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    MerklePositionBinding H leafSpace :=
  merklePositionBinding_of_hashFamily hH leafSpace

/-! ### Section 2.4: Single-key and double-key Schnorr signatures -/

/-- Negate a challenge embedding `ι : C ↪ ZMod q` to match the paper's exact Schnorr signing sign
`u = r - c * sk` and verification equation `R = u • G + c • pk` (`main.tex:282, 286, 298, 302`). -/
@[expose] def negChallengeEmbed {q : ℕ} {C : Type*} (ι : C ↪ ZMod q) : C ↪ ZMod q :=
  ι.trans (Equiv.neg (ZMod q)).toEmbedding

/-- Single-key Schnorr Sigma protocol with the paper's exact sign convention (`main.tex:279-289`),
instantiating `CslibFrontier`'s `SigmaProtocol.schnorr`. -/
noncomputable abbrev singleSchnorrSigma {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g : G) : SigmaProtocol (ZMod q) G G C (ZMod q) :=
  SigmaProtocol.schnorr (negChallengeEmbed ι) g

/-- Single-key Schnorr verification matches `R = u • G + ι c • pk` (`main.tex:286`). -/
theorem singleSchnorr_accepts_iff {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {ι : C ↪ ZMod q} {g pk R : G} {c : C} {u : ZMod q} :
    (singleSchnorrSigma ι g).Accepts pk R c u ↔ R = u • g + ι c • pk := by
  rw [SigmaProtocol.schnorr_accepts_iff]
  simp only [negChallengeEmbed, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.neg_apply, neg_smul]
  constructor <;> intro h
  · rw [h, neg_add_cancel_right]
  · rw [h, add_neg_cancel_right]

/-- Single-key Schnorr signing response matches `u = r - ι c * sk` (`main.tex:282`). -/
theorem singleSchnorr_respond_eq {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g pk : G) (sk r : ZMod q) (c : C) :
    (singleSchnorrSigma ι g).respond sk pk r c = r - ι c * sk := by
  simp only [singleSchnorrSigma, SigmaProtocol.schnorr, SigmaProtocol.linear,
    negChallengeEmbed, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.neg_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- Single-key Schnorr signature scheme in the random-oracle model (`main.tex:279-291`). -/
noncomputable abbrev singleSchnorrROM {q : ℕ} [Fact q.Prime] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g : G) :
    ROMSignature.Scheme G (ZMod q × G) M (G × ZMod q) (M × G) C :=
  SigmaProtocol.schnorrROMScheme (negChallengeEmbed ι) g

/-- **Completeness of single-key Schnorr signatures** (`main.tex:279-289`). -/
theorem singleSchnorrROM_correct {q : ℕ} [Fact q.Prime] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq M] (ι : C ↪ ZMod q) (g : G) :
    (singleSchnorrROM (M := M) ι g).Correct :=
  SigmaProtocol.schnorrROMScheme_correct (negChallengeEmbed ι) g

/-- **Concrete ROM EUF-CMA reduction for single-key Schnorr signatures** (`main.tex:291`),
recalled from `CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature`. -/
theorem singleSchnorrROM_eufCma_bound {q : ℕ} [Fact q.Prime] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq M] [DecidableEq C] {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    (A : ROMSignature.Forger G M (G × ZMod q) (M × G) C) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (ROMSignature.eufCmaGame (singleSchnorrROM ι g) A) : ℝ) ≤
      Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability (SigmaProtocol.oneWayGame (schnorrKeyGen g)
          (fun α u => α • g = u) (FiatShamir.reduction (Function.Embedding.refl _)
            (singleSchnorrSigma ι g)
            (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id
              (negChallengeEmbed ι))
            (linearExtract (negChallengeEmbed ι)) 0 A Qs Qro))) :=
  SigmaProtocol.schnorr_succProbability_eufCmaGame_le_ideal (ι := negChallengeEmbed ι) hg A hA

/-- **Asymptotic PPT ROM EUF-CMA security of native Schnorr signatures under Discrete Log**
(`main.tex:291`), recalled directly from `CslibFrontier`. -/
theorem singleSchnorrNative_eufCma_of_discreteLog {F : PrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) :=
  PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge

/-- The `ZMod q`-linear map `sk ↦ (sk • g, sk • g')` defining the double-key Schnorr keypair
relation (`main.tex:296`). -/
@[expose] def doubleKeyLinearMap {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g g' : G) : ZMod q →ₗ[ZMod q] G × G :=
  (LinearMap.toSpanSingleton (ZMod q) G g).prod (LinearMap.toSpanSingleton (ZMod q) G g')

/-- Double-key Schnorr keypair relation: `pk = sk • g ∧ pk' = sk • g'` (`main.tex:296`). -/
@[expose] def DoubleKeyRel {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g g' : G) (sk : ZMod q) (pkPair : G × G) : Prop :=
  sk • g = pkPair.1 ∧ sk • g' = pkPair.2

/-- Decidability of `DoubleKeyRel` when equality in `G` is decidable. -/
instance instDecidableDoubleKeyRel {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g g' : G) (sk : ZMod q) (pkPair : G × G) :
    Decidable (DoubleKeyRel g g' sk pkPair) :=
  inferInstanceAs (Decidable (sk • g = pkPair.1 ∧ sk • g' = pkPair.2))

/-- Double-key Schnorr key generation: sample uniform `sk : ZMod q` and set
`(pk, pk') = (sk • g, sk • g')` (`main.tex:296`). -/
@[expose] noncomputable def doubleKeyGen {q : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g g' : G) : PMF (ZMod q × (G × G)) :=
  (PMF.uniformOfFintype (ZMod q)).map fun sk => (sk, (sk • g, sk • g'))

/-- Every key generated by `doubleKeyGen` lies in `DoubleKeyRel`. -/
theorem mem_support_doubleKeyGen {q : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] {g g' : G} {key : ZMod q × (G × G)}
    (h : key ∈ (doubleKeyGen g g').support) :
    DoubleKeyRel g g' key.1 key.2 := by
  obtain ⟨sk, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨rfl, rfl⟩

/-- **Uniqueness of the second key `pk' = sk • g'`** (`main.tex:426, 621`): in a prime-order
group with `g ≠ 0`, `pk = sk • g` uniquely determines `sk` and therefore uniquely determines
the nullification key `pk' = sk • g'`. -/
theorem doubleKeyRel_unique_snd {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] {g g' pk pk₁' pk₂' : G} (hg : g ≠ 0)
    {sk₁ sk₂ : ZMod q}
    (h₁ : DoubleKeyRel g g' sk₁ (pk, pk₁'))
    (h₂ : DoubleKeyRel g g' sk₂ (pk, pk₂')) :
    sk₁ = sk₂ ∧ pk₁' = pk₂' := by
  have hsub : (sk₁ - sk₂) • g = 0 := by
    rw [sub_smul, h₁.1, h₂.1, sub_self]
  have hsk : sk₁ = sk₂ := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
  refine ⟨hsk, ?_⟩
  have heq₁ : sk₁ • g' = pk₁' := h₁.2
  have heq₂ : sk₂ • g' = pk₂' := h₂.2
  rw [← heq₁, ← heq₂, hsk]

/-- Double-key Schnorr Sigma protocol (`main.tex:293-306`), instantiated via `CslibFrontier`'s
`SigmaProtocol.linear` for `sk ↦ (sk • g, sk • g')` with negated challenge `u = r - c * sk`. -/
@[expose] noncomputable def doubleSchnorrSigma {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) :
    SigmaProtocol (ZMod q) (G × G) (G × G) C (ZMod q) :=
  SigmaProtocol.linear (fun _ => doubleKeyLinearMap g g') id (negChallengeEmbed ι)

/-- Double-key Schnorr verification matches `R = u • g + ι c • pk ∧ R' = u • g' + ι c • pk'`
(`main.tex:301-304`). -/
theorem doubleSchnorr_accepts_iff {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {ι : C ↪ ZMod q} {g g' : G} {pkPair RPair : G × G} {c : C} {u : ZMod q} :
    (doubleSchnorrSigma ι g g').Accepts pkPair RPair c u ↔
      RPair.1 = u • g + ι c • pkPair.1 ∧ RPair.2 = u • g' + ι c • pkPair.2 := by
  rw [doubleSchnorrSigma, SigmaProtocol.linear_accepts_iff]
  have hlhs : doubleKeyLinearMap g g' u = (u • g, u • g') := rfl
  have hrhs : RPair + negChallengeEmbed ι c • pkPair =
      (RPair.1 - ι c • pkPair.1, RPair.2 - ι c • pkPair.2) := by
    apply Prod.ext <;>
      simp [negChallengeEmbed, sub_eq_add_neg]
  rw [hlhs, id, hrhs, Prod.ext_iff]
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, sub_add_cancel], by rw [h2, sub_add_cancel]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, add_sub_cancel_right], by rw [h2, add_sub_cancel_right]⟩

/-- Double-key Schnorr signing response matches `u = r - ι c * sk` (`main.tex:298`). -/
theorem doubleSchnorr_respond_eq {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) (pkPair : G × G) (sk r : ZMod q) (c : C) :
    (doubleSchnorrSigma ι g g').respond sk pkPair r c = r - ι c * sk := by
  simp only [doubleSchnorrSigma, SigmaProtocol.linear, negChallengeEmbed,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.neg_apply,
    smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- Completeness of the double-key Schnorr Sigma protocol. -/
theorem doubleSchnorr_complete {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) :
    (doubleSchnorrSigma ι g g').Complete (DoubleKeyRel g g') :=
  (SigmaProtocol.linear_complete _ _ _).mono fun _ _ h =>
    Prod.ext h.1 h.2

/-- Special soundness of the double-key Schnorr Sigma protocol: two accepting transcripts with
distinct challenges extract `sk` satisfying BOTH `sk • g = pk` and `sk • g' = pk'`. -/
theorem doubleSchnorr_specialSoundness {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) :
    (doubleSchnorrSigma ι g g').SpecialSoundness (DoubleKeyRel g g')
      (SigmaProtocol.linearExtract (negChallengeEmbed ι)) :=
  (SigmaProtocol.linear_specialSoundness _ _ _).mono fun _ _ h =>
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Special honest-verifier zero knowledge of the double-key Schnorr Sigma protocol. -/
theorem doubleSchnorr_specialHVZK {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) :
    (doubleSchnorrSigma ι g g').SpecialHVZK (DoubleKeyRel g g')
      (SigmaProtocol.linearSimulate (fun _ => doubleKeyLinearMap g g') id
        (negChallengeEmbed ι)) :=
  (SigmaProtocol.linear_specialHVZK _ _ _).mono fun _ _ h =>
    Prod.ext h.1 h.2

/-- Unpredictability of double-key Schnorr commitments: when `g ≠ 0`, each `(R, R')` occurs with
probability at most `1 / q`. -/
theorem doubleSchnorr_commit_map_fst_le {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {ι : C ↪ ZMod q} {g g' : G} (hg : g ≠ 0) (sk : ZMod q) (pkPair t : G × G) :
    ((doubleSchnorrSigma ι g g').commit sk pkPair).map Prod.fst t ≤ (q : ℝ≥0∞)⁻¹ := by
  classical
  have hinj : Function.Injective fun r : ZMod q => (r • g, r • g') := fun r r' h => by
    have h1 : (r - r') • g = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg Prod.fst h)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hg)
  have hmap : ((doubleSchnorrSigma ι g g').commit sk pkPair).map Prod.fst =
      (PMF.uniformOfFintype (ZMod q)).map fun r => (r • g, r • g') := by
    simp only [doubleSchnorrSigma, SigmaProtocol.linear, doubleKeyLinearMap,
      LinearMap.prod_apply, PMF.map_comp]
    rfl
  rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  calc ((Finset.univ.filter (· ∈ (fun r : ZMod q => (r • g, r • g')) ⁻¹' {t})).card : ℝ≥0∞) *
        (q : ℝ≥0∞)⁻¹
      ≤ 1 * (q : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb =>
          hinj (by simp_all)
    _ = (q : ℝ≥0∞)⁻¹ := one_mul _

/-- Double-key Schnorr signature scheme in the random-oracle model (`main.tex:293-306`),
constructed via Fiat–Shamir from `doubleSchnorrSigma` and `doubleKeyGen`. -/
noncomputable abbrev doubleSchnorrROM {q : ℕ} [NeZero q] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g g' : G) :
    ROMSignature.Scheme (G × G) (ZMod q × (G × G)) M ((G × G) × ZMod q) (M × (G × G)) C :=
  SigmaProtocol.fiatShamir (Function.Embedding.refl _) (doubleSchnorrSigma ι g g')
    (doubleKeyGen g g')

/-- **Completeness of double-key Schnorr signatures** (`main.tex:295-306`). -/
theorem doubleSchnorrROM_correct {q : ℕ} [NeZero q] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq M] (ι : C ↪ ZMod q) (g g' : G) :
    (doubleSchnorrROM (M := M) ι g g').Correct :=
  SigmaProtocol.fiatShamir_correct (Function.Embedding.refl _)
    (doubleSchnorr_complete ι g g') (fun _ h => mem_support_doubleKeyGen h)

/-- **Concrete ROM EUF-CMA reduction for double-key Schnorr signatures**:
any forger making at most `Qs` signing queries and `Qro` random-oracle queries has forgery
probability bounded by `Qs*(Qs+Qro)/q + (Qro+1)/|C| + √((Qro+1)*ε')`, where `ε'` is the success
probability of the explicit Fiat–Shamir forking reduction in the double-key one-way game. -/
theorem doubleSchnorrROM_eufCma_bound {q : ℕ} [Fact q.Prime] {G C M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq M] [DecidableEq C] {ι : C ↪ ZMod q} {g g' : G} (hg : g ≠ 0)
    (A : ROMSignature.Forger (G × G) M ((G × G) × ZMod q) (M × (G × G)) C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (ROMSignature.eufCmaGame (doubleSchnorrROM ι g g') A) : ℝ) ≤
      Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability (SigmaProtocol.oneWayGame (doubleKeyGen g g')
          (DoubleKeyRel g g') (FiatShamir.reduction (Function.Embedding.refl _)
            (doubleSchnorrSigma ι g g')
            (linearSimulate (fun _ => doubleKeyLinearMap g g') id (negChallengeEmbed ι))
            (linearExtract (negChallengeEmbed ι)) 0 A Qs Qro))) := by
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have h := SigmaProtocol.succProbability_eufCmaGame_le (P := doubleSchnorrSigma ι g g')
    (δ := (q : ℝ≥0)⁻¹) (Function.Embedding.refl _)
    (fun _ h => mem_support_doubleKeyGen h)
    ((doubleSchnorr_specialSoundness ι g g').specialSoundOn (doubleKeyGen g g'))
    (doubleSchnorr_specialHVZK ι g g')
    (fun key _ t => by
      rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
      exact doubleSchnorr_commit_map_fst_le (ι := ι) hg key.1 key.2 t)
    0 A hA
  rwa [NNReal.coe_inv, NNReal.coe_natCast, ← div_eq_mul_inv] at h

/-- **Zero-loss reduction from double-key one-wayness to single-generator Discrete Logarithm**:
when `g' = α • g` (which holds for every `g'` in a cyclic group generated by `g`), the
double-key one-way game for any inverter `B` is identically equal to the single-generator
one-way discrete-logarithm game for `u ↦ B (u, α • u)`. -/
theorem doubleKeyOneWayGame_eq_singleOneWayGame {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (α : ZMod q) (B : G × G → PMF (ZMod q)) :
    SigmaProtocol.oneWayGame (doubleKeyGen g (α • g)) (DoubleKeyRel g (α • g)) B =
      SigmaProtocol.oneWayGame (schnorrKeyGen g) (fun x u => x • g = u)
        (fun u => B (u, α • u)) := by
  simp only [SigmaProtocol.oneWayGame, doubleKeyGen, schnorrKeyGen,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  congr 1 with sk : 1
  dsimp only [Function.comp_apply]
  have hpair : (sk • g, sk • (α • g)) = (sk • g, α • (sk • g)) := by
    rw [smul_comm]
  rw [hpair]
  congr 1 with x : 1
  congr 1
  apply decide_eq_decide.mpr
  simp only [DoubleKeyRel]
  constructor
  · exact And.left
  · intro hx
    exact ⟨hx, by rw [smul_comm, hx]⟩

end Papers.arxiv_2301_09378
