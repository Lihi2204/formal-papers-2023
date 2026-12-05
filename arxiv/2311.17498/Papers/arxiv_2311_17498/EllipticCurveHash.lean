module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zentai, Mihail Plesa, Robin Frot, "A
   Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem",
   arXiv:2311.17498, https://arxiv.org/abs/2311.17498. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHash
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Papers.arxiv_2311_17498.ChaumVanHeijstPfitzmann
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Elliptic-Curve Chaum–van Heijst–Pfitzmann Hash and Theorem 2 (Section 5)

Formalization of Section 5 of Zentai, Plesa, and Frot,
*A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
(`arXiv:2311.17498`, `main.tex:260-307`).

## Main definitions

* `Papers.arxiv_2311_17498.IsECDiscreteLog`: elliptic curve discrete logarithm relation
  (Definition 8, `main.tex:264-266`) over Mathlib's `WeierstrassCurve (ZMod p)`.
* `Papers.arxiv_2311_17498.ecCvhpHash`: elliptic-curve Chaum–van Heijst–Pfitzmann hash
  `h(k, l) = k • A + l • B` into the full elliptic-curve group `W.toAffine.Point`
  (Definition 9, `main.tex:270-272`).
* `Papers.arxiv_2311_17498.EllipticCurveGroup.Valid`, `EllipticCurveGroup.Desc`,
  `ellipticCurveGroups`: prime-order elliptic curves over finite prime fields `ZMod p` as a
  genuine `Cslib.Crypto.PrimeOrderGroupFamily`, with polynomial-time affine Weierstrass addition
  and double-and-add scalar multiplication.
* `Papers.arxiv_2311_17498.EllipticCurveGroup.desc5_7`: concrete non-vacuity witness on
  `y² = x³ + 2x + 1` over `GF(5)` (prime order `n = 7`, base point `(0, 1)`).
* `Papers.arxiv_2311_17498.ecPointProtocolRun`: point-message variant of the Section 5
  elliptic-curve multiparty anonymization protocol (`main.tex:285-306`).

## Main results

* `Papers.arxiv_2311_17498.ecCvhpHash_zero_zero`: concrete codomain witness `h(0, 0) = 0`
  (the point at infinity `𝒪`), showing that the image of `h` includes `𝒪` (see Formalization Notes
  for Definition 9, `main.tex:271`).
* `Papers.arxiv_2311_17498.ecCvhpHash_collision_extract`: algebraic proof of Theorem 2
  (`main.tex:274-283`) — any collision `(k, l) ≠ (k', l')` modulo prime `n` satisfies `l' ≠ l`
  and `((l' - l)⁻¹ * (k - k')) • A = B`.
* `Papers.arxiv_2311_17498.ecGroupHash_collisionResistantForOn`: full uniform strict PPT
  proof of Theorem 2 (`main.tex:274-276`), proving `CollisionResistantForOn` for
  `ellipticCurveGroups.groupHash` from `ellipticCurveGroups.DiscreteLog setup`.
* `Papers.arxiv_2311_17498.ecMultiHash_oneWayForOn`: one-wayness of the multiparty
  elliptic-curve hash `∑ j, h(kⱼ, lⱼ)` under ECDLP.
* `Papers.arxiv_2311_17498.ecPointProtocolRun_honest` and
  `ecPointProtocolRun_owner_perm_independent`: correctness and invariance of the point-message
  variant of the Section 5 protocol (`main.tex:287, 291-306`).
-/

public section

namespace Papers.arxiv_2311_17498

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM WeierstrassCurve
open scoped NNReal ENNReal BigOperators

/-! ### Definitions 8–9 and Algebraic Theorem 2 (`main.tex:264-283`) -/

/-- Elliptic-curve discrete logarithm relation (Definition 8, `main.tex:264-266`):
`k : ℤ` is a discrete logarithm of `Q` to base `P` on `W` over `GF(p)` when `k • P = Q`. -/
public def IsECDiscreteLog {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (P Q : W.toAffine.Point) (k : ℤ) : Prop :=
  k • P = Q

/-- Elliptic-curve Chaum–van Heijst–Pfitzmann hash function (Definition 9, `main.tex:270-272`):
for base points `A, B` on an elliptic curve `W` of prime order `n` over `GF(p)`,
`h(k, l) = k.val • A + l.val • B` in `W.toAffine.Point`. -/
public def ecCvhpHash {p n : ℕ} [Fact p.Prime] {W : WeierstrassCurve (ZMod p)}
    (A B : W.toAffine.Point) (k l : ZMod n) : W.toAffine.Point :=
  k.val • A + l.val • B

/-- **Codomain witness for Definition 9 (`main.tex:271`)**: `ecCvhpHash A B 0 0` equals the point
at infinity `0` (`𝒪`), so the image of `h` on `(ZMod n)²` contains `𝒪` (not `ℰ_p \ {𝒪}`). -/
public theorem ecCvhpHash_zero_zero {p n : ℕ} [Fact p.Prime] {W : WeierstrassCurve (ZMod p)}
    (A B : W.toAffine.Point) : ecCvhpHash A B (0 : ZMod n) 0 = 0 := by
  simp [ecCvhpHash]

/-- Every point on a finite elliptic curve of order `n` is annihilated by `n`. -/
private theorem nsmul_card_eq_zero {G : Type*} [AddCommGroup G] [Finite G] (P : G) :
    Nat.card G • P = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := P))

/-- **Algebraic proof of Theorem 2 (`main.tex:274-283`)**:
let `W` be an elliptic curve over `GF(p)` with prime point count `Nat.card W.toAffine.Point = n`,
and let `A ≠ 0` and `B` be points on `W`. From any collision `(k, l) ≠ (k', l')` in
`ZMod n × ZMod n` with `ecCvhpHash A B k l = ecCvhpHash A B k' l'`, we have `l' ≠ l` and
`(((l' - l)⁻¹ * (k - k') : ZMod n).val : ℤ) • A = B`, solving the ECDLP for `(A, B)`. -/
public theorem ecCvhpHash_collision_extract {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    {W : WeierstrassCurve (ZMod p)} (hcard : Nat.card W.toAffine.Point = n)
    {A B : W.toAffine.Point} (hA : A ≠ 0) {k l k' l' : ZMod n}
    (hne : (k, l) ≠ (k', l'))
    (hcoll : ecCvhpHash A B k l = ecCvhpHash A B k' l') :
    l' ≠ l ∧ IsECDiscreteLog W A B ((((l' - l)⁻¹ * (k - k') : ZMod n).val : ℕ) : ℤ) := by
  have : Finite W.toAffine.Point :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : n.Prime).ne_zero)
  have hmod : ∀ P : W.toAffine.Point, n • P = 0 := fun P ↦ by
    rw [← hcard]
    exact nsmul_card_eq_zero P
  let _ : Module (ZMod n) W.toAffine.Point := AddCommMonoid.zmodModule hmod
  have hsmul_val (c : ZMod n) (P : W.toAffine.Point) : c.val • P = c • P := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
  have hcoll' : k • A + l • B = k' • A + l' • B := by
    simpa only [ecCvhpHash, hsmul_val] using hcoll
  have hinjA : Function.Injective (fun c : ZMod n ↦ c • A) := by
    intro c₁ c₂ heq
    dsimp only at heq
    by_contra hne
    have h0 : (c₁ - c₂) • A = 0 := by
      rw [sub_smul, heq, sub_self]
    have h1 := congrArg ((c₁ - c₂)⁻¹ • ·) h0
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h1
    exact hA h1
  have hl_ne : l' ≠ l := by
    intro hl
    subst hl
    have hk_eq : k • A = k' • A := add_right_cancel hcoll'
    exact hne (Prod.ext (hinjA hk_eq) rfl)
  refine ⟨hl_ne, ?_⟩
  have hlin : (l' - l) • B = (k - k') • A := by
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    rw [add_comm (l' • B), ← hcoll']
  have hne0 : l' - l ≠ 0 := sub_ne_zero.mpr hl_ne
  have hB : ((l' - l)⁻¹ * (k - k')) • A = B := by
    calc
      ((l' - l)⁻¹ * (k - k')) • A = (l' - l)⁻¹ • ((k - k') • A) := mul_smul _ _ _
      _ = (l' - l)⁻¹ • ((l' - l) • B) := by rw [hlin]
      _ = ((l' - l)⁻¹ * (l' - l)) • B := (mul_smul _ _ _).symm
      _ = B := by rw [inv_mul_cancel₀ hne0, one_smul]
  rw [IsECDiscreteLog, natCast_zsmul, hsmul_val]
  exact hB

/-! ### Prime-order elliptic curves over `GF(p)` as a `PrimeOrderGroupFamily` -/

namespace EllipticCurveGroup

/-- Raw parameter tuple `(p, (a₁, a₂, a₃, a₄, a₆), n, (gx, gy))` describing an elliptic curve
over `GF(p)` of prime order `n` with base point `(gx, gy)`. -/
public abbrev RawDesc : Type := ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)

/-- Prime field characteristic `p`. -/
public abbrev rawP (d : RawDesc) : ℕ := d.1
/-- Coefficient `a₁`. -/
public abbrev rawA1 (d : RawDesc) : ℕ := d.2.1.1
/-- Coefficient `a₂`. -/
public abbrev rawA2 (d : RawDesc) : ℕ := d.2.1.2.1
/-- Coefficient `a₃`. -/
public abbrev rawA3 (d : RawDesc) : ℕ := d.2.1.2.2.1
/-- Coefficient `a₄`. -/
public abbrev rawA4 (d : RawDesc) : ℕ := d.2.1.2.2.2.1
/-- Coefficient `a₆`. -/
public abbrev rawA6 (d : RawDesc) : ℕ := d.2.1.2.2.2.2
/-- Prime group order `n`. -/
public abbrev rawOrder (d : RawDesc) : ℕ := d.2.2.1
/-- Base point `x`-coordinate. -/
public abbrev rawGx (d : RawDesc) : ℕ := d.2.2.2.1
/-- Base point `y`-coordinate. -/
public abbrev rawGy (d : RawDesc) : ℕ := d.2.2.2.2

/-- The `WeierstrassCurve (ZMod (rawP d))` selected by a raw parameter tuple. -/
@[expose] public def rawCurve (d : RawDesc) : WeierstrassCurve (ZMod (rawP d)) where
  a₁ := (rawA1 d : ZMod (rawP d))
  a₂ := (rawA2 d : ZMod (rawP d))
  a₃ := (rawA3 d : ZMod (rawP d))
  a₄ := (rawA4 d : ZMod (rawP d))
  a₆ := (rawA6 d : ZMod (rawP d))

/-- Validity of public prime-order elliptic-curve parameters over `GF(p)`:
`p` and `n` are prime, the Weierstrass curve `rawCurve d` is nonsingular (`IsElliptic`) with
exactly `n` affine rational points (including `𝒪`), and `(gx, gy)` is a reduced affine point on
the curve. -/
public structure Valid (d : RawDesc) : Prop where
  /-- The base field modulus `p` is prime. -/
  prime_p : (rawP d).Prime
  /-- The group order `n` is prime. -/
  prime_order : (rawOrder d).Prime
  /-- The curve is nonsingular (`IsUnit Δ`). -/
  isElliptic : (rawCurve d).IsElliptic
  /-- The curve has exactly `n` points over `ZMod p`. -/
  card_points : Nat.card (rawCurve d).toAffine.Point = rawOrder d
  /-- Base point `x`-coordinate is reduced modulo `p`. -/
  gx_lt : rawGx d < rawP d
  /-- Base point `y`-coordinate is reduced modulo `p`. -/
  gy_lt : rawGy d < rawP d
  /-- `(gx, gy)` satisfies the affine Weierstrass equation. -/
  gen_eq : (rawCurve d).toAffine.Equation (rawGx d : ZMod (rawP d)) (rawGy d : ZMod (rawP d))

/-- Valid prime-order elliptic-curve parameter bundle. -/
public abbrev Desc : Type := { d : RawDesc // Valid d }

/-- Field prime `p`. -/
public abbrev Desc.p (d : Desc) : ℕ := rawP d.1
/-- Prime group order `n`. -/
public abbrev Desc.order (d : Desc) : ℕ := rawOrder d.1
/-- The `WeierstrassCurve (ZMod d.p)`. -/
public abbrev Desc.curve (d : Desc) : WeierstrassCurve (ZMod d.p) := rawCurve d.1

local instance instFactPPrime (d : Desc) : Fact d.p.Prime := ⟨d.2.prime_p⟩

local instance instFactOrderPrime (d : Desc) : Fact d.order.Prime := ⟨d.2.prime_order⟩

local instance instIsEllipticCurve (d : Desc) : d.curve.IsElliptic := d.2.isElliptic

/-- The group of points `d.curve.toAffine.Point` over `GF(d.p)`. -/
public abbrev Carrier (d : Desc) : Type := d.curve.toAffine.Point

local instance instFiniteCarrier (d : Desc) : Finite (Carrier d) :=
  Nat.finite_of_card_ne_zero (by rw [d.2.card_points]; exact d.2.prime_order.ne_zero)

/-- `AddCommGroup` instance on `Carrier d` from Mathlib's `WeierstrassCurve.Affine.Point`. -/
public abbrev instAddCommGroup (d : Desc) : AddCommGroup (Carrier d) :=
  inferInstance

/-- `Module (ZMod d.order)` instance on `Carrier d`. -/
public abbrev instZModModule (d : Desc) : Module (ZMod d.order) (Carrier d) :=
  AddCommMonoid.zmodModule fun P ↦ by
    change rawOrder d.1 • P = 0
    rw [← d.2.card_points]
    exact nsmul_card_eq_zero P

/-- Local `Module (ZMod d.order)` instance on `Carrier d` inside `EllipticCurveGroup`. -/
local instance instZModModuleLocal (d : Desc) : Module (ZMod d.order) (Carrier d) :=
  instZModModule d

/-- Base point `A = (gx, gy)` on `d.curve`. -/
public def generator (d : Desc) : Carrier d :=
  WeierstrassCurve.Affine.Point.some
    (rawGx d.1 : ZMod d.p) (rawGy d.1 : ZMod d.p)
    (d.curve.toAffine.equation_iff_nonsingular.mp d.2.gen_eq)

/-- The base point is not the point at infinity `0`. -/
public theorem generator_ne_zero (d : Desc) : generator d ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Convert a point of `d.curve` to `Option (ℕ × ℕ)` (`none` for `𝒪`, `some (x.val, y.val)` for
affine points). -/
public def pointToOpt (d : Desc) : Carrier d → Option (ℕ × ℕ)
  | .zero => none
  | .some x y _ => some (x.val, y.val)

/-- Standard encoding of `Option (ℕ × ℕ)`. -/
public abbrev encPointOpt : Option (ℕ × ℕ) ↪ List Bool :=
  encOption (encPair encNat encNat)

/-- Total polynomial-time decoder for `encPointOpt`. -/
public def decPointOpt : Decoder encPointOpt :=
  Decoder.option (Decoder.pair Decoder.nat Decoder.nat)

/-- Encode a point of `d.curve` as a bit string via `encPointOpt`. -/
public def encode (d : Desc) (P : Carrier d) : List Bool :=
  encPointOpt (pointToOpt d P)

/-- `encode d` is injective. -/
public theorem encode_injective (d : Desc) : Function.Injective (encode d) := by
  intro P Q h
  have hopt : pointToOpt d P = pointToOpt d Q := encPointOpt.injective h
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [pointToOpt] at hopt
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [pointToOpt] at hopt
      | some x₂ y₂ h₂ =>
          simp only [pointToOpt, Option.some.injEq, Prod.mk.injEq] at hopt
          have hx : x₁ = x₂ := ZMod.val_injective d.p hopt.1
          have hy : y₁ = y₂ := ZMod.val_injective d.p hopt.2
          subst hx; subst hy; rfl

/-- Raw encoding of `RawDesc`. -/
public abbrev encRawDesc : RawDesc ↪ List Bool :=
  encPair encNat
    (encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
      (encPair encNat (encPair encNat encNat)))

/-- Encoding of `Desc` forgetting validity proofs. -/
public def encDesc : Desc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encRawDesc

/-! #### Modular Weierstrass affine arithmetic on `Option (ℕ × ℕ)` -/

/-- Modular addition modulo `p`. -/
private def mAdd (p u v : ℕ) : ℕ := (u + v) % p

/-- Modular subtraction modulo `p`. -/
private def mSub (p u v : ℕ) : ℕ := (u % p + p - v % p) % p

/-- Modular multiplication modulo `p`. -/
private def mMul (p u v : ℕ) : ℕ := (u * v) % p

/-- Modular inverse modulo prime `p` via Fermat's little theorem (`u ^ (p - 2) % p`). -/
private def mInv (p u : ℕ) : ℕ := u ^ (p - 2) % p

/-- Modular `negY` coordinate `-y - a₁ * x - a₃ (mod p)`. -/
private def mNegY (p a₁ a₃ x y : ℕ) : ℕ :=
  mSub p (mSub p (mSub p 0 y) (mMul p a₁ x)) a₃

/-- Affine Weierstrass addition on reduced coordinate pairs `Option (ℕ × ℕ)` modulo `p`. -/
public def addOpt (d : RawDesc) (P Q : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  let p := rawP d
  let a₁ := rawA1 d
  let a₂ := rawA2 d
  let a₃ := rawA3 d
  let a₄ := rawA4 d
  P.elim Q fun p₁ ↦
    Q.elim (some p₁) fun p₂ ↦
      let x₁ := p₁.1
      let y₁ := p₁.2
      let x₂ := p₂.1
      let y₂ := p₂.2
      let ny₂ := mNegY p a₁ a₃ x₂ y₂
      if decide (x₁ % p = x₂ % p) && decide (y₁ % p = ny₂) then
        none
      else
        let slope :=
          if decide (x₁ % p = x₂ % p) then
            let num := mSub p (mAdd p (mAdd p (mMul p 3 (mMul p x₁ x₁))
              (mMul p (mMul p 2 a₂) x₁)) a₄) (mMul p a₁ y₁)
            let den := mSub p y₁ (mNegY p a₁ a₃ x₁ y₁)
            mMul p num (mInv p den)
          else
            mMul p (mSub p y₁ y₂) (mInv p (mSub p x₁ x₂))
        let x₃ := mSub p (mSub p (mSub p (mAdd p (mMul p slope slope) (mMul p a₁ slope)) a₂) x₁) x₂
        let ny₃ := mAdd p (mMul p slope (mSub p x₃ x₁)) y₁
        let y₃ := mNegY p a₁ a₃ x₃ ny₃
        some (x₃, y₃)

private theorem cast_mAdd {p : ℕ} (u v : ℕ) :
    ((mAdd p u v : ℕ) : ZMod p) = (u : ZMod p) + (v : ZMod p) := by
  simp [mAdd, ZMod.natCast_mod]

private theorem cast_mSub {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    ((mSub p u v : ℕ) : ZMod p) = (u : ZMod p) - (v : ZMod p) := by
  simp only [mSub, ZMod.natCast_mod]
  rw [Nat.cast_sub ((Nat.mod_lt v hp).le.trans (Nat.le_add_left _ _)),
    Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self, add_zero]

private theorem cast_mMul {p : ℕ} (u v : ℕ) :
    ((mMul p u v : ℕ) : ZMod p) = (u : ZMod p) * (v : ZMod p) := by
  simp [mMul, ZMod.natCast_mod]

private theorem cast_mInv {p : ℕ} [Fact p.Prime] {u : ℕ} (hu : (u : ZMod p) ≠ 0) :
    ((mInv p u : ℕ) : ZMod p) = (u : ZMod p)⁻¹ := by
  simp only [mInv, ZMod.natCast_mod, Nat.cast_pow]
  exact ZMod.pow_card_sub_two_eq_inv hu

private theorem cast_mNegY (d : Desc) (x y : ℕ) :
    ((mNegY d.p (rawA1 d.1) (rawA3 d.1) x y : ℕ) : ZMod d.p) =
      d.curve.toAffine.negY (x : ZMod d.p) (y : ZMod d.p) := by
  have hp := d.2.prime_p.pos
  simp only [mNegY, cast_mSub hp, cast_mMul, Nat.cast_zero, zero_sub,
    WeierstrassCurve.Affine.negY, rawCurve]

/-- `addOpt` agrees with Mathlib's `WeierstrassCurve.Affine.Point.add` under `pointToOpt`. -/
public theorem addOpt_pointToOpt (d : Desc) (P Q : Carrier d) :
    addOpt d.1 (pointToOpt d P) (pointToOpt d Q) = pointToOpt d (P + Q) := by
  have hp := d.2.prime_p.pos
  cases P with
  | zero =>
      cases Q <;> rfl
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
          have hmod1 : x₁.val % d.p = x₁.val := Nat.mod_eq_of_lt x₁.val_lt
          have hmod2 : x₂.val % d.p = x₂.val := Nat.mod_eq_of_lt x₂.val_lt
          have hmodY1 : y₁.val % d.p = y₁.val := Nat.mod_eq_of_lt y₁.val_lt
          have hny2_lt : mNegY d.p (rawA1 d.1) (rawA3 d.1) x₂.val y₂.val < d.p :=
            Nat.mod_lt _ hp
          have hny2_val : mNegY d.p (rawA1 d.1) (rawA3 d.1) x₂.val y₂.val =
              (d.curve.toAffine.negY x₂ y₂).val := by
            have hcast := cast_mNegY d x₂.val y₂.val
            simp only [ZMod.natCast_zmod_val] at hcast
            have hv := congrArg ZMod.val hcast
            rwa [ZMod.val_natCast_of_lt hny2_lt] at hv
          have hxeq : (x₁.val % d.p = x₂.val % d.p) ↔ x₁ = x₂ := by
            rw [hmod1, hmod2]
            exact (ZMod.val_injective d.p).eq_iff
          have hyeq : (y₁.val % d.p = mNegY d.p (rawA1 d.1) (rawA3 d.1) x₂.val y₂.val) ↔
              y₁ = d.curve.toAffine.negY x₂ y₂ := by
            rw [hmodY1, hny2_val]
            exact (ZMod.val_injective d.p).eq_iff
          by_cases hxy : x₁ = x₂ ∧ y₁ = d.curve.toAffine.negY x₂ y₂
          · have hcond : (decide (x₁.val % d.p = x₂.val % d.p) &&
                decide (y₁.val % d.p = mNegY d.p (rawA1 d.1) (rawA3 d.1) x₂.val y₂.val)) =
                  true := by
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hxeq, hyeq]
              exact hxy
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
              WeierstrassCurve.Affine.Point.zero_def]
            simp only [addOpt, pointToOpt, Option.elim_some, hcond, ↓reduceIte]
          · have hcond : (decide (x₁.val % d.p = x₂.val % d.p) &&
                decide (y₁.val % d.p = mNegY d.p (rawA1 d.1) (rawA3 d.1) x₂.val y₂.val)) =
                  false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
                hxeq, hyeq]
              exact not_and_or.mp hxy
            rw [WeierstrassCurve.Affine.Point.add_some hxy]
            simp only [addOpt, pointToOpt, Option.elim_some, hcond, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq]
            -- Prove the raw slope casts to `d.curve.toAffine.slope x₁ x₂ y₁ y₂`.
            set slopeRaw :=
              if decide (x₁.val % d.p = x₂.val % d.p) then
                mMul d.p (mSub d.p (mAdd d.p (mAdd d.p (mMul d.p 3 (mMul d.p x₁.val x₁.val))
                  (mMul d.p (mMul d.p 2 (rawA2 d.1)) x₁.val)) (rawA4 d.1))
                  (mMul d.p (rawA1 d.1) y₁.val))
                  (mInv d.p (mSub d.p y₁.val (mNegY d.p (rawA1 d.1) (rawA3 d.1) x₁.val y₁.val)))
              else
                mMul d.p (mSub d.p y₁.val y₂.val) (mInv d.p (mSub d.p x₁.val x₂.val))
            have hslope : (slopeRaw : ZMod d.p) = d.curve.toAffine.slope x₁ x₂ y₁ y₂ := by
              by_cases hx : x₁ = x₂
              · have hy : y₁ ≠ d.curve.toAffine.negY x₂ y₂ := fun hy' ↦ hxy ⟨hx, hy'⟩
                have hden_ne :
                    ((mSub d.p y₁.val (mNegY d.p (rawA1 d.1) (rawA3 d.1) x₁.val y₁.val) : ℕ) :
                      ZMod d.p) ≠ 0 := by
                  rw [cast_mSub hp, cast_mNegY, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
                    sub_ne_zero]
                  have hy1 : y₁ = y₂ :=
                    WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
                  simpa only [hx, hy1] using hy
                have hdec : decide (x₁.val % d.p = x₂.val % d.p) = true :=
                  decide_eq_true (hxeq.mpr hx)
                simp only [slopeRaw, hdec, ↓reduceIte, cast_mMul, cast_mSub hp, cast_mAdd,
                  cast_mInv hden_ne, cast_mNegY, ZMod.natCast_zmod_val, Nat.cast_ofNat]
                rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy, div_eq_mul_inv]
                simp only [rawCurve, sq]
              · have hden_ne : ((mSub d.p x₁.val x₂.val : ℕ) : ZMod d.p) ≠ 0 := by
                  rw [cast_mSub hp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_ne_zero]
                  exact hx
                have hdec : decide (x₁.val % d.p = x₂.val % d.p) = false :=
                  decide_eq_false (mt hxeq.mp hx)
                simp only [slopeRaw, hdec, Bool.false_eq_true, ↓reduceIte, cast_mMul, cast_mSub hp,
                  cast_mInv hden_ne, ZMod.natCast_zmod_val]
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_mul_inv]
            set x₃Raw := mSub d.p (mSub d.p (mSub d.p
              (mAdd d.p (mMul d.p slopeRaw slopeRaw) (mMul d.p (rawA1 d.1) slopeRaw))
              (rawA2 d.1)) x₁.val) x₂.val
            set ny₃Raw := mAdd d.p (mMul d.p slopeRaw (mSub d.p x₃Raw x₁.val)) y₁.val
            set y₃Raw := mNegY d.p (rawA1 d.1) (rawA3 d.1) x₃Raw ny₃Raw
            have hx₃_lt : x₃Raw < d.p := Nat.mod_lt _ hp
            have hy₃_lt : y₃Raw < d.p := Nat.mod_lt _ hp
            have hx₃_cast : (x₃Raw : ZMod d.p) =
                d.curve.toAffine.addX x₁ x₂ (d.curve.toAffine.slope x₁ x₂ y₁ y₂) := by
              simp only [x₃Raw, cast_mSub hp, cast_mAdd, cast_mMul, hslope,
                ZMod.natCast_zmod_val, WeierstrassCurve.Affine.addX, rawCurve, sq]
            have hny₃_cast : (ny₃Raw : ZMod d.p) =
                d.curve.toAffine.negAddY x₁ x₂ y₁ (d.curve.toAffine.slope x₁ x₂ y₁ y₂) := by
              simp only [ny₃Raw, cast_mAdd, cast_mMul, cast_mSub hp, hslope, hx₃_cast,
                ZMod.natCast_zmod_val, WeierstrassCurve.Affine.negAddY]
            have hy₃_cast : (y₃Raw : ZMod d.p) =
                d.curve.toAffine.addY x₁ x₂ y₁ (d.curve.toAffine.slope x₁ x₂ y₁ y₂) := by
              simp only [y₃Raw, cast_mNegY, hx₃_cast, hny₃_cast, WeierstrassCurve.Affine.addY]
            constructor
            · have := congrArg ZMod.val hx₃_cast
              rwa [ZMod.val_natCast_of_lt hx₃_lt] at this
            · have := congrArg ZMod.val hy₃_cast
              rwa [ZMod.val_natCast_of_lt hy₃_lt] at this

/-- Double-and-add step on `Option (ℕ × ℕ)` for scalar multiplication. -/
private def smulStep (par : RawDesc × Option (ℕ × ℕ)) (acc : Option (ℕ × ℕ)) (bit : Bool) :
    Option (ℕ × ℕ) :=
  let dbl := addOpt par.1 acc acc
  if bit then addOpt par.1 dbl par.2 else dbl

/-- Double-and-add scalar multiplication on `Option (ℕ × ℕ)`. -/
public def smulOpt (d : RawDesc) (k : ℕ) (P : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  k.bits.reverse.foldl (smulStep (d, P)) none

private theorem foldl_smulStep (d : Desc) (P : Carrier d) (word : List Bool) :
    word.foldl (smulStep (d.1, pointToOpt d P)) none =
      pointToOpt d (Cslib.BitString.binaryValue word • P) := by
  induction word using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue, pointToOpt]
  | append_singleton word bit ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Cslib.BitString.binaryValue_snoc, smulStep, addOpt_pointToOpt]
      cases bit with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero, two_mul, add_nsmul]
      | true =>
          simp only [↓reduceIte, addOpt_pointToOpt, Bool.toNat_true, two_mul, add_nsmul, one_nsmul]

/-- `smulOpt` agrees with `ZMod d.order`-scalar multiplication under `pointToOpt`. -/
public theorem smulOpt_pointToOpt (d : Desc) (k : ℕ) (P : Carrier d) :
    smulOpt d.1 k (pointToOpt d P) = pointToOpt d ((k : ZMod d.order) • P) := by
  rw [smulOpt, foldl_smulStep, Cslib.BitString.binaryValue_reverse_bits, Nat.cast_smul_eq_nsmul]

/-- Encoded elliptic-curve addition `Desc × List Bool × List Bool → List Bool`. -/
public def add (input : Desc × List Bool × List Bool) : List Bool :=
  encPointOpt (addOpt input.1.1 (decPointOpt.decode input.2.1) (decPointOpt.decode input.2.2))

/-- Encoded elliptic-curve scalar multiplication `Desc × ℕ × List Bool → List Bool`. -/
public def smul (input : Desc × ℕ × List Bool) : List Bool :=
  encPointOpt (smulOpt input.1.1 input.2.1 (decPointOpt.decode input.2.2))

/-- `add` implements elliptic-curve addition on encoded points. -/
public theorem add_encode (d : Desc) (P Q : Carrier d) :
    add (d, encode d P, encode d Q) = encode d (P + Q) := by
  simp only [add, encode, decPointOpt.decode_enc, addOpt_pointToOpt]

/-- `smul` implements elliptic-curve scalar multiplication on encoded points. -/
public theorem smul_encode (d : Desc) (a : ℕ) (P : Carrier d) :
    smul (d, a, encode d P) = encode d ((a : ZMod d.order) • P) := by
  simp only [smul, encode, decPointOpt.decode_enc, smulOpt_pointToOpt]

/-! #### Polynomial-time certificates for `ellipticCurveGroups` -/

private theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : Desc → RawDesc) encDesc encRawDesc :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_mAdd {α : Type} {enc : α ↪ List Bool}
    {p u v : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a ↦ mAdd (p a) (u a) (v a)) enc encNat :=
  ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hu hv) hp

private theorem computableInPolyTime_mSub {α : Type} {enc : α ↪ List Bool}
    {p u v : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a ↦ mSub (p a) (u a) (v a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mod' hu hp) hp)
      (ComputableInPolyTime.binary_mod' hv hp))
    hp

private theorem computableInPolyTime_mMul {α : Type} {enc : α ↪ List Bool}
    {p u v : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a ↦ mMul (p a) (u a) (v a)) enc encNat :=
  ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hu hv) hp

private theorem computableInPolyTime_mInv {α : Type} {enc : α ↪ List Bool}
    {p u : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hpos : ∀ a, 0 < p a) :
    ComputableInPolyTime (fun a ↦ mInv (p a) (u a)) enc encNat :=
  ComputableInPolyTime.binary_powMod hu
    (ComputableInPolyTime.binary_sub' hp (.const 2)) hp hpos

private theorem computableInPolyTime_mNegY {α : Type} {enc : α ↪ List Bool}
    {p a₁ a₃ x y : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (ha₁ : ComputableInPolyTime a₁ enc encNat)
    (ha₃ : ComputableInPolyTime a₃ enc encNat)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a ↦ mNegY (p a) (a₁ a) (a₃ a) (x a) (y a)) enc encNat :=
  computableInPolyTime_mSub hp
    (computableInPolyTime_mSub hp
      (computableInPolyTime_mSub hp (.const 0) hy)
      (computableInPolyTime_mMul hp ha₁ hx))
    ha₃

private theorem computableInPolyTime_addOpt_desc :
    ComputableInPolyTime (fun input : Desc × Option (ℕ × ℕ) × Option (ℕ × ℕ) ↦
      addOpt input.1.1 input.2.1 input.2.2)
      (encPair encDesc (encPair encPointOpt encPointOpt)) encPointOpt := by
  let E0 := encPair encDesc (encPair encPointOpt encPointOpt)
  let E1 := encPair E0 (encPair encNat encNat)
  let E2 := encPair E1 (encPair encNat encNat)
  have hp0 := ComputableInPolyTime.id' (encIn := E0)
  have hbody1 : ComputableInPolyTime
      (fun q : (Desc × Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.1.2.2.elim (some q.2) fun p₂ ↦
          let d := q.1.1.1
          let p := rawP d
          let a₁ := rawA1 d
          let a₂ := rawA2 d
          let a₃ := rawA3 d
          let a₄ := rawA4 d
          let x₁ := q.2.1
          let y₁ := q.2.2
          let x₂ := p₂.1
          let y₂ := p₂.2
          let ny₂ := mNegY p a₁ a₃ x₂ y₂
          if decide (x₁ % p = x₂ % p) && decide (y₁ % p = ny₂) then
            none
          else
            let slope :=
              if decide (x₁ % p = x₂ % p) then
                let num := mSub p (mAdd p (mAdd p (mMul p 3 (mMul p x₁ x₁))
                  (mMul p (mMul p 2 a₂) x₁)) a₄) (mMul p a₁ y₁)
                let den := mSub p y₁ (mNegY p a₁ a₃ x₁ y₁)
                mMul p num (mInv p den)
              else
                mMul p (mSub p y₁ y₂) (mInv p (mSub p x₁ x₂))
            let x₃ := mSub p (mSub p (mSub p
              (mAdd p (mMul p slope slope) (mMul p a₁ slope)) a₂) x₁) x₂
            let ny₃ := mAdd p (mMul p slope (mSub p x₃ x₁)) y₁
            let y₃ := mNegY p a₁ a₃ x₃ ny₃
            some (x₃, y₃)) E1 encPointOpt := by
    have hp1 := ComputableInPolyTime.id' (encIn := E1)
    refine ComputableInPolyTime.optionElimWithInput hp1.fst'.snd'.snd'
      ((ComputableInPolyTime.optionSome (encPair encNat encNat)).comp hp1.snd') ?_
    have hp2 := ComputableInPolyTime.id' (encIn := E2)
    have hraw := computableInPolyTime_val.comp hp2.fst'.fst'.fst'
    have hP := hraw.fst'
    have hpos : ∀ a : ((Desc × Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ),
        0 < rawP a.1.1.1.1 := fun a ↦ a.1.1.1.2.prime_p.pos
    have hA1 := hraw.snd'.fst'.fst'
    have hA2 := hraw.snd'.fst'.snd'.fst'
    have hA3 := hraw.snd'.fst'.snd'.snd'.fst'
    have hA4 := hraw.snd'.fst'.snd'.snd'.snd'.fst'
    have hx₁ := hp2.fst'.snd'.fst'
    have hy₁ := hp2.fst'.snd'.snd'
    have hx₂ := hp2.snd'.fst'
    have hy₂ := hp2.snd'.snd'
    have hny₂ := computableInPolyTime_mNegY hP hA1 hA3 hx₂ hy₂
    have hx1m := ComputableInPolyTime.binary_mod' hx₁ hP
    have hx2m := ComputableInPolyTime.binary_mod' hx₂ hP
    have hy1m := ComputableInPolyTime.binary_mod' hy₁ hP
    have hxeq := ComputableInPolyTime.decide_eq' hx1m hx2m
    have hyeq := ComputableInPolyTime.decide_eq' hy1m hny₂
    have hcond := hxeq.ite' hyeq (.const false)
    have hnum := computableInPolyTime_mSub hP
      (computableInPolyTime_mAdd hP
        (computableInPolyTime_mAdd hP
          (computableInPolyTime_mMul hP (.const 3) (computableInPolyTime_mMul hP hx₁ hx₁))
          (computableInPolyTime_mMul hP (computableInPolyTime_mMul hP (.const 2) hA2) hx₁))
        hA4)
      (computableInPolyTime_mMul hP hA1 hy₁)
    have hden := computableInPolyTime_mSub hP hy₁
      (computableInPolyTime_mNegY hP hA1 hA3 hx₁ hy₁)
    have hslope1 := computableInPolyTime_mMul hP hnum (computableInPolyTime_mInv hP hden hpos)
    have hslope2 := computableInPolyTime_mMul hP
      (computableInPolyTime_mSub hP hy₁ hy₂)
      (computableInPolyTime_mInv hP (computableInPolyTime_mSub hP hx₁ hx₂) hpos)
    have hslope := hxeq.ite' hslope1 hslope2
    have hx₃ := computableInPolyTime_mSub hP
      (computableInPolyTime_mSub hP
        (computableInPolyTime_mSub hP
          (computableInPolyTime_mAdd hP (computableInPolyTime_mMul hP hslope hslope)
            (computableInPolyTime_mMul hP hA1 hslope)) hA2) hx₁) hx₂
    have hny₃ := computableInPolyTime_mAdd hP
      (computableInPolyTime_mMul hP hslope (computableInPolyTime_mSub hP hx₃ hx₁)) hy₁
    have hy₃ := computableInPolyTime_mNegY hP hA1 hA3 hx₃ hny₃
    have hsome := (ComputableInPolyTime.optionSome (encPair encNat encNat)).comp (hx₃.prod hy₃)
    have hite := hcond.ite' (.const none) hsome
    convert hite using 1
    funext a
    dsimp only [Function.comp_def, rawP, rawA1, rawA2, rawA3, rawA4]
    by_cases h1 : a.1.2.1 % a.1.1.1.1.1 = a.2.1 % a.1.1.1.1.1 <;>
      by_cases h2 : a.1.2.2 % a.1.1.1.1.1 =
        mNegY a.1.1.1.1.1 a.1.1.1.1.2.1.1 a.1.1.1.1.2.1.2.2.1 a.2.1 a.2.2 <;>
      simp [h1, h2]
  exact ComputableInPolyTime.optionElimWithInput hp0.snd'.fst' hp0.snd'.snd' hbody1

/-- `Desc.order` is computable in polynomial time. -/
public theorem computableInPolyTime_order :
    ComputableInPolyTime Desc.order encDesc encNat :=
  computableInPolyTime_val.snd'.snd'.fst'

/-- Encoded base point `encode d (generator d)` is computable in polynomial time. -/
public theorem computableInPolyTime_generator :
    ComputableInPolyTime (fun d ↦ encode d (generator d)) encDesc encBits := by
  have hgx := computableInPolyTime_val.snd'.snd'.snd'.fst'
  have hgy := computableInPolyTime_val.snd'.snd'.snd'.snd'
  have hopt : ComputableInPolyTime (fun d : Desc ↦ some (rawGx d.1, rawGy d.1))
      encDesc encPointOpt :=
    (ComputableInPolyTime.optionSome (encPair encNat encNat)).comp (hgx.prod hgy)
  convert hopt.encoding_comp using 1
  funext d
  simp only [encode, pointToOpt, generator,
    ZMod.val_natCast_of_lt d.2.gx_lt, ZMod.val_natCast_of_lt d.2.gy_lt]

/-- Encoded elliptic-curve addition is computable in polynomial time. -/
public theorem computableInPolyTime_add :
    ComputableInPolyTime add (encPair encDesc (encPair encBits encBits)) encBits := by
  let E := encPair encDesc (encPair encBits encBits)
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hd := hp.fst'
  have hP := decPointOpt.computableInPolyTime.comp hp.snd'.fst'
  have hQ := decPointOpt.computableInPolyTime.comp hp.snd'.snd'
  exact (computableInPolyTime_addOpt_desc.comp (hd.prod (hP.prod hQ))).encoding_comp

/-- Encoded elliptic-curve double-and-add scalar multiplication is computable in polynomial time. -/
public theorem computableInPolyTime_smul :
    ComputableInPolyTime smul (encPair encDesc (encPair encNat encBits)) encBits := by
  let E := encPair encDesc (encPair encNat encBits)
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hd := hp.fst'
  have hk := hp.snd'.fst'
  have hP := decPointOpt.computableInPolyTime.comp hp.snd'.snd'
  have hpar : ComputableInPolyTime
      (fun input : Desc × ℕ × List Bool ↦ (input.1, decPointOpt.decode input.2.2))
      E (encPair encDesc encPointOpt) := hd.prod hP
  have hlist : ComputableInPolyTime
      (fun input : Desc × ℕ × List Bool ↦ input.2.1.bits.reverse) E encBits :=
    ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.natBits.comp hk)
  have hinit : ComputableInPolyTime
      (fun _ : Desc × ℕ × List Bool ↦ (none : Option (ℕ × ℕ))) E encPointOpt :=
    ComputableInPolyTime.const none
  have hstep : ComputableInPolyTime
      (fun q : ((Desc × Option (ℕ × ℕ)) × Option (ℕ × ℕ)) × Bool ↦
        smulStep (q.1.1.1.1, q.1.1.2) q.1.2 q.2)
      (encPair (encPair (encPair encDesc encPointOpt) encPointOpt) encBool) encPointOpt := by
    let Es := encPair (encPair (encPair encDesc encPointOpt) encPointOpt) encBool
    have hq := ComputableInPolyTime.id' (encIn := Es)
    have hds := hq.fst'.fst'.fst'
    have hPs := hq.fst'.fst'.snd'
    have haccs := hq.fst'.snd'
    have hbits := hq.snd'
    have hdbl := computableInPolyTime_addOpt_desc.comp (hds.prod (haccs.prod haccs))
    have haddP := computableInPolyTime_addOpt_desc.comp (hds.prod (hdbl.prod hPs))
    exact hbits.ite' haddP hdbl
  let B (input : Desc × ℕ × List Bool) : ℕ :=
    (encPointOpt (decPointOpt.decode input.2.2)).length +
      3 * (encNat input.1.p).length + 2
  have hB : PolyBounded (fun input : Desc × ℕ × List Bool ↦ (E input).length) B := by
    have h1 := hP.polyBounded_length
    have h2 : PolyBounded (fun input : Desc × ℕ × List Bool ↦ (E input).length)
        (fun input ↦ (encNat input.1.p).length) :=
      (computableInPolyTime_val.fst'.comp hd).polyBounded_length
    exact (h1.add ((PolyBounded.const 3).mul h2)).add (PolyBounded.const 2)
  have hlen_of_lt (d : Desc) {o : Option (ℕ × ℕ)}
      (ho : ∀ x y, o = some (x, y) → x < rawP d.1 ∧ y < rawP d.1) :
      (encPointOpt o).length ≤ 3 * (encNat d.p).length + 2 := by
    cases o with
    | none => simp [encPointOpt]
    | some q =>
        obtain ⟨hx, hy⟩ := ho q.1 q.2 rfl
        have hxl : (encNat q.1).length ≤ (encNat d.p).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (le_of_lt hx)
        have hyl : (encNat q.2).length ≤ (encNat d.p).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (le_of_lt hy)
        have hpair : (encPair encNat encNat q).length =
            2 * (encNat q.1).length + 1 + (encNat q.2).length :=
          length_encPair q
        simp only [encPointOpt, encOption_some, List.length_cons, hpair]
        omega
  have hstates : ∀ input : Desc × ℕ × List Bool, ∀ i ≤ input.2.1.bits.reverse.length,
      (encPointOpt ((input.2.1.bits.reverse.take i).foldl
        (fun acc bit ↦ smulStep (input.1.1, decPointOpt.decode input.2.2) acc bit) none)).length ≤
      B input := by
    intro input i _
    set L := input.2.1.bits.reverse.take i
    set d := input.1
    set P := decPointOpt.decode input.2.2
    have hadd_some_lt (p₁ p₂ : ℕ × ℕ) :
        ∀ x y, addOpt d.1 (some p₁) (some p₂) = some (x, y) → x < rawP d.1 ∧ y < rawP d.1 := by
      intro x y h
      unfold addOpt at h
      simp only [Option.elim] at h
      split_ifs at h <;>
        (rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
         exact ⟨Nat.mod_lt _ d.2.prime_p.pos, Nat.mod_lt _ d.2.prime_p.pos⟩)
    have hinv : ∀ w : List Bool,
        let acc := w.foldl (fun acc bit ↦ smulStep (d.1, P) acc bit) none
        acc = P ∨ ∀ x y, acc = some (x, y) → x < rawP d.1 ∧ y < rawP d.1 := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
          right; intro _ _ h; cases h
      | append_singleton w' bit ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          set acc := w'.foldl (fun acc bit ↦ smulStep (d.1, P) acc bit) none
          dsimp only [smulStep]
          have hdbl_lt : ∀ x y, addOpt d.1 acc acc = some (x, y) → x < rawP d.1 ∧ y < rawP d.1 := by
            cases acc with
            | none => intro _ _ h; simp [addOpt] at h
            | some q => exact hadd_some_lt q q
          cases bit with
          | false =>
              right
              simpa only [Bool.false_eq_true, ↓reduceIte] using hdbl_lt
          | true =>
              simp only [↓reduceIte]
              generalize hdbl : addOpt d.1 acc acc = dbl
              cases dbl with
              | none =>
                  left
                  rfl
              | some q =>
                  cases hP : P with
                  | none =>
                      right
                      intro x y h
                      change some q = some (x, y) at h
                      exact hdbl_lt x y (hdbl.trans h)
                  | some p₂ =>
                      right
                      exact hadd_some_lt q p₂
    rcases hinv L with heq | hlt
    · rw [heq]
      dsimp only [B, P]
      omega
    · have hle := hlen_of_lt d hlt
      dsimp only [B, d, L, P] at hle ⊢
      omega
  have hfold := ComputableInPolyTime.foldlWith (encP := encPair encDesc encPointOpt)
    (encA := encBool) (encL := encBits) (encB := encPointOpt)
    (step := fun (par : Desc × Option (ℕ × ℕ)) acc bit ↦ smulStep (par.1.1, par.2) acc bit)
    hpar hlist hinit hstep hB hstates
  exact hfold.encoding_comp

private theorem ec5_7_delta :
    (WeierstrassCurve.mk (0 : ZMod 5) 0 0 2 1).Δ ≠ 0 := by
  decide

private theorem ec5_7_card :
    Fintype.card
      (Option { xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 + 2 * xy.1 + 1 }) = 7 := by
  decide

/-- Concrete non-vacuity witness for `EllipticCurveGroup.Desc`:
the elliptic curve `y² = x³ + 2x + 1` over `GF(5)` has prime order `n = 7` and base point
`A = (0, 1)`. -/
public def desc5_7 : Desc := by
  let raw : RawDesc := (5, (0, 0, 0, 2, 1), 7, (0, 1))
  have hp5 : (5 : ℕ).Prime := by decide
  have : Fact (5 : ℕ).Prime := ⟨hp5⟩
  have hΔ : (rawCurve raw).Δ ≠ 0 := ec5_7_delta
  have hell : (rawCurve raw).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have : (rawCurve raw).IsElliptic := hell
  have hcard : Nat.card (rawCurve raw).toAffine.Point = 7 := by
    let e1 := (rawCurve raw).toAffine.pointEquiv
    let e2 : { xy : ZMod 5 × ZMod 5 // (rawCurve raw).toAffine.Equation xy.1 xy.2 } ≃
        { xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 + 2 * xy.1 + 1 } :=
      Equiv.subtypeEquivRight fun xy ↦ by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp [rawCurve, raw, rawA1, rawA2, rawA3, rawA4, rawA6]
    have heq : (rawCurve raw).toAffine.Point ≃
        Option { xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 + 2 * xy.1 + 1 } :=
      e1.trans (Equiv.optionCongr e2)
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
    exact ec5_7_card
  refine ⟨raw, ⟨hp5, by decide, hell, hcard, by decide, by decide, ?_⟩⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [rawCurve, raw, rawA1, rawA2, rawA3, rawA4, rawA6, rawGx, rawGy]

end EllipticCurveGroup

/-- Prime-order elliptic curves over finite prime fields `GF(p)` (Mathlib's
`WeierstrassCurve (ZMod p)`) as a genuine `Cslib.Crypto.PrimeOrderGroupFamily`. -/
@[expose] public def ellipticCurveGroups : PrimeOrderGroupFamily where
  Desc := EllipticCurveGroup.Desc
  encDesc := EllipticCurveGroup.encDesc
  order := EllipticCurveGroup.Desc.order
  prime_order d := d.2.prime_order
  Carrier := EllipticCurveGroup.Carrier
  addCommGroup := EllipticCurveGroup.instAddCommGroup
  module := EllipticCurveGroup.instZModModule
  generator := EllipticCurveGroup.generator
  card_carrier d := d.2.card_points
  generator_ne_zero := EllipticCurveGroup.generator_ne_zero
  encode := EllipticCurveGroup.encode
  encode_injective := EllipticCurveGroup.encode_injective
  add := EllipticCurveGroup.add
  add_encode := EllipticCurveGroup.add_encode
  smul := EllipticCurveGroup.smul
  smul_encode := EllipticCurveGroup.smul_encode
  computableInPolyTime_order := EllipticCurveGroup.computableInPolyTime_order
  computableInPolyTime_generator := EllipticCurveGroup.computableInPolyTime_generator
  computableInPolyTime_add := EllipticCurveGroup.computableInPolyTime_add
  computableInPolyTime_smul := EllipticCurveGroup.computableInPolyTime_smul

/-! ### Theorem 2 (full PPT) and Section 5 Multiparty Protocol (`main.tex:274-306`) -/

/-- **Theorem 2 (`main.tex:274-276`, full uniform strict PPT collision resistance)**:
if the elliptic-curve discrete logarithm problem is hard (`ellipticCurveGroups.DiscreteLog setup`),
`blockLen` is computable in polynomial time in unary, and `2 ^ blockLen d ≤ d.order` on supported
curves for all sufficiently large `n`, then the elliptic-curve Chaum–van Heijst–Pfitzmann hash
`ellipticCurveGroups.groupHash blockLen` is collision-resistant (`CollisionResistantForOn`). -/
public theorem ecGroupHash_collisionResistantForOn
    {setup : ℕ → PMF ellipticCurveGroups.Desc}
    (hECDL : ellipticCurveGroups.DiscreteLog setup)
    {blockLen : ellipticCurveGroups.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen ellipticCurveGroups.encDesc encUnary)
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ ellipticCurveGroups.order d) :
    CollisionResistantForOn (Param := ellipticCurveGroups.Desc × List Bool)
      (Digest := fun _ ↦ List Bool)
      (encPair ellipticCurveGroups.encDesc encBits)
      (ellipticCurveGroups.groupHashSetup setup)
      (ellipticCurveGroups.groupHash blockLen)
      (ellipticCurveGroups.validGroupHashInput blockLen) :=
  hECDL.collisionResistantForOn_groupHash hblock hsize

/-- **One-wayness of the Section 5 multiparty elliptic-curve hash (`main.tex:285-306`)**:
under `ellipticCurveGroups.DiscreteLog setup`, the `k`-party additive elliptic-curve hash
`H(k₁, …, kᵣ, l₁, …, lᵣ) = ∑ j, h(kⱼ, lⱼ)` (`k ≥ 1`) is one-way (`OneWayForOn`). -/
public theorem ecMultiHash_oneWayForOn
    {setup : ℕ → PMF ellipticCurveGroups.Desc}
    (hECDL : ellipticCurveGroups.DiscreteLog setup) {k : ℕ} (hk : 1 ≤ k) :
    OneWayForOn (encPair ellipticCurveGroups.encDesc encBits)
      (ellipticCurveGroups.groupHashSetup setup)
      (sampleMultiInput ellipticCurveGroups k)
      (encodedPrimeOrderMultiHash ellipticCurveGroups k)
      (validMultiHashInput ellipticCurveGroups k) :=
  primeOrderMultiHash_oneWayForOn hECDL hk

/-- **Point-message variant of the Section 5 protocol (`main.tex:287, 291-306`)**:
when the plaintext `m` is an elliptic-curve point `m : W.toAffine.Point` (matching `main.tex:287`),
the data owner sends `m + h(k_owner, l_owner)` while every other participant `i ≠ owner` sends
`h(kᵢ, lᵢ)`, and the server outputs `some (∑ i, hᵢ)` if all nonces match (the scalar-message
reading `h(k_owner +
  m, l_owner)` of `main.tex:299` is `primeOrderProtocolRun ellipticCurveGroups`). -/
public def ecPointProtocolRun {Nonce : Type*} [DecidableEq Nonce]
    (d : ellipticCurveGroups.Desc) (B : ellipticCurveGroups.Carrier d) {k : ℕ}
    (owner : Fin k) (ks ls : Fin k → ZMod (ellipticCurveGroups.order d))
    (m : ellipticCurveGroups.Carrier d)
    (sentNonces recvNonces : Fin k → Nonce) : Option (ellipticCurveGroups.Carrier d) :=
  if ∀ i, recvNonces i = sentNonces i then
    some (∑ i : Fin k,
      if i = owner then m + primeOrderHash ellipticCurveGroups d B (ks i) (ls i)
      else primeOrderHash ellipticCurveGroups d B (ks i) (ls i))
  else
    none

/-- Correctness of the point-message variant of the Section 5 elliptic-curve protocol. -/
public theorem ecPointProtocolRun_honest {Nonce : Type*} [DecidableEq Nonce]
    (d : ellipticCurveGroups.Desc) (B : ellipticCurveGroups.Carrier d) {k : ℕ}
    (owner : Fin k) (ks ls : Fin k → ZMod (ellipticCurveGroups.order d))
    (m : ellipticCurveGroups.Carrier d) (nonces : Fin k → Nonce) :
    ecPointProtocolRun d B owner ks ls m nonces nonces =
      some (m + primeOrderHash ellipticCurveGroups d B (∑ i, ks i) (∑ i, ls i)) := by
  simp only [ecPointProtocolRun, implies_true, ↓reduceIte]
  congr 1
  have hfun :
      (fun i : Fin k ↦
        if i = owner then m + primeOrderHash ellipticCurveGroups d B (ks i) (ls i)
        else primeOrderHash ellipticCurveGroups d B (ks i) (ls i)) =
      fun i ↦ (if i = owner then m else 0) +
        primeOrderHash ellipticCurveGroups d B (ks i) (ls i) := by
    ext i
    by_cases hi : i = owner <;> simp [hi]
  rw [hfun, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  exact primeOrderHash_sum Finset.univ ellipticCurveGroups d B ks ls

/-- Data-owner and participant-order independence for the point-message Section 5 protocol. -/
public theorem ecPointProtocolRun_owner_perm_independent {Nonce : Type*} [DecidableEq Nonce]
    (d : ellipticCurveGroups.Desc) (B : ellipticCurveGroups.Carrier d) {k : ℕ}
    (owner₁ owner₂ : Fin k) (ks ls : Fin k → ZMod (ellipticCurveGroups.order d))
    (m : ellipticCurveGroups.Carrier d)
    (σ : Equiv.Perm (Fin k)) (nonces : Fin k → Nonce) :
    ecPointProtocolRun d B owner₁ (ks ∘ σ) (ls ∘ σ) m nonces nonces =
      ecPointProtocolRun d B owner₂ ks ls m nonces nonces := by
  rw [ecPointProtocolRun_honest, ecPointProtocolRun_honest]
  simp only [Function.comp_apply, Equiv.sum_comp σ ks, Equiv.sum_comp σ ls]

end Papers.arxiv_2311_17498
