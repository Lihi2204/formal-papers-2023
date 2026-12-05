module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, William J Buchanan, Craig
   Thomson, Baraq Ghaleb, Leandros Maglaras, Chris Eckl, "Scalable Multi-domain Trust
   Infrastructures for Segmented Networks", arXiv:2310.04898, https://arxiv.org/abs/2310.04898.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elliptic Curves, ECDSA, and EdDSA (Section 2.1 of arXiv:2310.04898)

Formalizes the elliptic curve models and digital signature schemes from Section 2.1
(`main.tex`, lines 53–97) of Grierson et al.,
*Scalable Multi-domain Trust Infrastructures for Segmented Networks* (`arXiv:2310.04898`):

1. **Short Weierstrass curves** `y² = x³ + a x + b` (`main.tex:57`) via Mathlib's
   `WeierstrassCurve` and its `AddCommGroup` of nonsingular affine points
   `WeierstrassCurve.Affine.Point`.
2. **Twisted Edwards curves** `a x² + y² = 1 + b x² y²` (`main.tex:83`), connected via the
   scaling isomorphism `(x, y) ↦ (c x, y)` (`a = c²`) to `EdwardsCurve` from
   `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards`, yielding complete unified
   addition when `IsSquare a` and `¬ IsSquare b` (covering Ed25519's `a = -1` over primes
   `p ≡ 1 (mod 4)`).
3. **ECDSA** (`main.tex:61–81`): key generation, signing, and verification with correctness
   (`ecdsa_verify_sign`) and zero-component sharpness (`ecdsa_verify_sign_eq_false_of_s_eq_zero`),
   documenting the `σ⁻¹` vs. `s⁻¹` notation slip at `main.tex:79`.
4. **EdDSA** (`main.tex:83–97`): deterministic Fiat–Shamir Schnorr signing and verification
   (`eddsa_verify_sign`), exact equivalence with `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`
   (`eddsa_verify_iff_schnorr_accepts`), nonce-reuse key extraction via
   `schnorr_specialSoundness` (`eddsa_extract_secret_of_nonce_reuse`), and recall of
   `schnorrROMScheme_correct`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_04898

open Cslib.Crypto.Protocols.SigmaProtocol

/-! ### 1. Short Weierstrass Elliptic Curves (`main.tex:57`) -/

section Weierstrass

/-- Short Weierstrass curve `E : y² = x³ + a x + b` over a commutative ring `R` (`main.tex:57`),
instantiated directly as Mathlib's `WeierstrassCurve R` with `a₁ = a₂ = a₃ = 0`. -/
def shortWeierstrass {R : Type*} [Zero R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- The affine equation of `shortWeierstrass a b` is `y² = x³ + a x + b` (`main.tex:57`). -/
theorem shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [shortWeierstrass, WeierstrassCurve.Affine.equation_iff]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant of `shortWeierstrass a b` is `-16 (4 a³ + 27 b²)`. -/
theorem shortWeierstrass_discr {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Concrete non-degenerate short Weierstrass curve `y² = x³ + x + 1` over `𝔽₅` with
nonzero discriminant and rational point `(0, 1)` in the `AddCommGroup` of curve points. -/
theorem shortWeierstrass_zmod5_witness :
    let E : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
    E.Δ ≠ 0 ∧ E.toAffine.Nonsingular 0 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [shortWeierstrass_discr]
    decide
  · rw [WeierstrassCurve.Affine.nonsingular_iff', shortWeierstrass_equation_iff]
    refine ⟨by decide, Or.inr ?_⟩
    simp only [shortWeierstrass]
    decide

end Weierstrass

/-! ### 2. Twisted Edwards Curves (`main.tex:83`) -/

/-- A twisted Edwards curve `a x² + y² = 1 + b x² y²` over a commutative ring `R` with
non-degeneracy conditions `a ≠ 0`, `b ≠ 0`, and `a ≠ b` (`main.tex:83`). -/
@[ext]
structure TwistedEdwardsCurve (R : Type*) [CommRing R] where
  /-- The twist parameter `a` in `a x² + y² = 1 + b x² y²`. -/
  a : R
  /-- The curve parameter `b` in `a x² + y² = 1 + b x² y²`. -/
  b : R
  /-- Non-degeneracy condition `a ≠ 0`. -/
  a_ne_zero : a ≠ 0
  /-- Non-degeneracy condition `b ≠ 0`. -/
  b_ne_zero : b ≠ 0
  /-- Non-degeneracy condition `a ≠ b`. -/
  a_ne_b : a ≠ b

namespace TwistedEdwardsCurve

section Ring

variable {R : Type*} [CommRing R] (E : TwistedEdwardsCurve R)

/-- The affine twisted Edwards equation `a x² + y² = 1 + b x² y²` (`main.tex:83`). -/
@[expose] def Equation (x y : R) : Prop :=
  E.a * x ^ 2 + y ^ 2 = 1 + E.b * x ^ 2 * y ^ 2

/-- Decidability of `E.Equation x y` when `R` has decidable equality. -/
instance instDecidableEquation [DecidableEq R] (x y : R) : Decidable (E.Equation x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An affine point `(x, y)` on the twisted Edwards curve `E`. -/
@[ext]
structure Point where
  /-- The `x`-coordinate of the point. -/
  x : R
  /-- The `y`-coordinate of the point. -/
  y : R
  /-- Proof that `(x, y)` lies on `E`. -/
  eq : E.Equation x y
  deriving DecidableEq

/-- The identity point `(0, 1)` on a twisted Edwards curve. -/
def zero : E.Point :=
  ⟨0, 1, by simp [Equation]⟩

/-- The `x`-coordinate of `E.zero` is `0`. -/
@[simp] theorem zero_x : E.zero.x = 0 := by rfl

/-- The `y`-coordinate of `E.zero` is `1`. -/
@[simp] theorem zero_y : E.zero.y = 1 := by rfl

/-- The negation map `(x, y) ↦ (-x, y)` on a twisted Edwards curve. -/
def neg (P : E.Point) : E.Point :=
  ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩

/-- The `x`-coordinate of `E.neg P` is `-P.x`. -/
@[simp] theorem neg_x (P : E.Point) : (E.neg P).x = -P.x := by rfl

/-- The `y`-coordinate of `E.neg P` is `P.y`. -/
@[simp] theorem neg_y (P : E.Point) : (E.neg P).y = P.y := by rfl

/-- Negation is involutive on `E.Point`. -/
@[simp] protected theorem neg_neg (P : E.Point) : E.neg (E.neg P) = P := by
  ext <;> simp

/-- Every untwisted `EdwardsCurve` from `CslibFrontier` is a twisted Edwards curve with `a = 1`. -/
def ofEdwards [Nontrivial R] (C : EdwardsCurve R) : TwistedEdwardsCurve R where
  a := 1
  b := C.d
  a_ne_zero := one_ne_zero
  b_ne_zero := C.d_ne_zero
  a_ne_b := C.d_ne_one.symm

/-- Canonical point bijection between `(ofEdwards C).Point` and `C.Point`. -/
def ofEdwardsPointEquiv [Nontrivial R] (C : EdwardsCurve R) :
    (ofEdwards C).Point ≃ C.Point where
  toFun P := ⟨P.x, P.y, by simpa [ofEdwards, Equation, EdwardsCurve.Equation] using P.eq⟩
  invFun P := ⟨P.x, P.y, by simpa [ofEdwards, Equation, EdwardsCurve.Equation] using P.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Ring

section Field

variable {F : Type*} [Field F] (E : TwistedEdwardsCurve F)

/-- The untwisted `EdwardsCurve` with parameter `d = b / a` associated to `E`. -/
def toEdwards : EdwardsCurve F where
  d := E.b / E.a
  d_ne_zero := div_ne_zero E.b_ne_zero E.a_ne_zero
  d_ne_one := by
    intro h
    exact E.a_ne_b ((div_eq_one_iff_eq E.a_ne_zero).mp h).symm

/-- When `a = c²` is a square and `b` is a non-square, `d = b / a` is also a non-square. -/
theorem toEdwards_not_isSquare {c : F} (hc : E.a = c ^ 2) (hb : ¬IsSquare E.b) :
    ¬IsSquare E.toEdwards.d := by
  rintro ⟨r, hr⟩
  refine hb ⟨r * c, ?_⟩
  have h1 : E.b / E.a = r * r := hr
  have h2 : E.b = (r * r) * E.a := (div_eq_iff E.a_ne_zero).mp h1
  rw [h2, hc]
  ring

private theorem c_ne_zero_of_sq {c : F} (hc : E.a = c ^ 2) : c ≠ 0 := by
  intro h0
  apply E.a_ne_zero
  rw [hc, h0]
  ring

/-- The scaling isomorphism `(x, y) ↦ (c * x, y)` from `E.Point` to `E.toEdwards.Point`
when `E.a = c²`. -/
def toEdwardsPointEquiv {c : F} (hc : E.a = c ^ 2) : E.Point ≃ E.toEdwards.Point where
  toFun P :=
    ⟨c * P.x, P.y, by
      have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hc
      simp only [EdwardsCurve.Equation, toEdwards]
      have heq : E.a * P.x ^ 2 + P.y ^ 2 = 1 + E.b * P.x ^ 2 * P.y ^ 2 := P.eq
      rw [hc] at heq ⊢
      field_simp [hc0]
      linear_combination heq⟩
  invFun Q :=
    ⟨Q.x / c, Q.y, by
      have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hc
      have ha : E.a ≠ 0 := E.a_ne_zero
      simp only [Equation]
      have heq : Q.x ^ 2 + Q.y ^ 2 = 1 + (E.b / E.a) * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      rw [hc] at heq ha ⊢
      field_simp [hc0] at heq ⊢
      linear_combination heq⟩
  left_inv P := by
    have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hc
    ext
    · exact mul_div_cancel_left₀ P.x hc0
    · rfl
  right_inv Q := by
    have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hc
    ext
    · exact mul_div_cancel₀ Q.x hc0
    · rfl

/-- When `E.a` is a square and `E.b` is a non-square over a field `F`, both unified twisted
Edwards addition denominators `1 ± b x₁ x₂ y₁ y₂` are nonzero for all affine points. -/
theorem denom_ne_zero (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P Q : E.Point) :
    1 + E.b * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - E.b * P.x * Q.x * P.y * Q.y ≠ 0 := by
  rcases ha with ⟨c, hc⟩
  have hcsq : E.a = c ^ 2 := by rw [sq, hc]
  have hd : ¬IsSquare E.toEdwards.d := E.toEdwards_not_isSquare hcsq hb
  have hden := E.toEdwards.denom_ne_zero hd (E.toEdwardsPointEquiv hcsq P)
    (E.toEdwardsPointEquiv hcsq Q)
  have ha0 : E.a ≠ 0 := E.a_ne_zero
  have hterm : E.toEdwards.d * (E.toEdwardsPointEquiv hcsq P).x *
      (E.toEdwardsPointEquiv hcsq Q).x * (E.toEdwardsPointEquiv hcsq P).y *
      (E.toEdwardsPointEquiv hcsq Q).y = E.b * P.x * Q.x * P.y * Q.y := by
    have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hcsq
    change (E.b / E.a) * (c * P.x) * (c * Q.x) * P.y * Q.y = E.b * P.x * Q.x * P.y * Q.y
    rw [hcsq]
    field_simp [hc0]
  simpa only [hterm] using hden

/-- The unified twisted Edwards addition law preserves `E.Equation` whenever both denominators
are nonzero, transported from `EdwardsCurve.equation_add` when `E.a` is a square. -/
theorem equation_add (ha : IsSquare E.a) {x₁ y₁ x₂ y₂ : F}
    (h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂)
    (hplus : 1 + E.b * x₁ * x₂ * y₁ * y₂ ≠ 0)
    (hminus : 1 - E.b * x₁ * x₂ * y₁ * y₂ ≠ 0) :
    E.Equation ((x₁ * y₂ + x₂ * y₁) / (1 + E.b * x₁ * x₂ * y₁ * y₂))
      ((y₁ * y₂ - E.a * x₁ * x₂) / (1 - E.b * x₁ * x₂ * y₁ * y₂)) := by
  rcases ha with ⟨c, hc⟩
  have hcsq : E.a = c ^ 2 := by rw [sq, hc]
  have hc0 : c ≠ 0 := E.c_ne_zero_of_sq hcsq
  have ha0 : E.a ≠ 0 := E.a_ne_zero
  let P : E.Point := ⟨x₁, y₁, h₁⟩
  let Q : E.Point := ⟨x₂, y₂, h₂⟩
  have hP : E.toEdwards.Equation (c * x₁) y₁ := by
    simpa only [toEdwardsPointEquiv, Equiv.coe_fn_mk] using (E.toEdwardsPointEquiv hcsq P).eq
  have hQ : E.toEdwards.Equation (c * x₂) y₂ := by
    simpa only [toEdwardsPointEquiv, Equiv.coe_fn_mk] using (E.toEdwardsPointEquiv hcsq Q).eq
  have hterm : E.toEdwards.d * (c * x₁) * (c * x₂) * y₁ * y₂ = E.b * x₁ * x₂ * y₁ * y₂ := by
    simp only [toEdwards]
    rw [hcsq] at ha0 ⊢
    field_simp [ha0]
  have hplus' : 1 + E.toEdwards.d * (c * x₁) * (c * x₂) * y₁ * y₂ ≠ 0 := by rwa [hterm]
  have hminus' : 1 - E.toEdwards.d * (c * x₁) * (c * x₂) * y₁ * y₂ ≠ 0 := by rwa [hterm]
  have heq := E.toEdwards.equation_add hP hQ hplus' hminus'
  have hx : ((c * x₁) * y₂ + (c * x₂) * y₁) / (1 + E.toEdwards.d * (c * x₁) * (c * x₂) * y₁ * y₂) =
      c * ((x₁ * y₂ + x₂ * y₁) / (1 + E.b * x₁ * x₂ * y₁ * y₂)) := by
    rw [hterm]
    ring
  have hy : (y₁ * y₂ - (c * x₁) * (c * x₂)) / (1 - E.toEdwards.d * (c * x₁) * (c * x₂) * y₁ * y₂) =
      (y₁ * y₂ - E.a * x₁ * x₂) / (1 - E.b * x₁ * x₂ * y₁ * y₂) := by
    rw [hterm, hcsq]
    ring
  rw [hx, hy] at heq
  simpa only [toEdwardsPointEquiv, Equiv.coe_fn_symm_mk, mul_div_cancel_left₀ _ hc0] using
    ((E.toEdwardsPointEquiv hcsq).symm ⟨_, _, heq⟩).eq

/-- Complete unified addition law on `E.Point` when `IsSquare E.a` and `¬ IsSquare E.b`. -/
def add (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P Q : E.Point) : E.Point where
  x := (P.x * Q.y + Q.x * P.y) / (1 + E.b * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y - E.a * P.x * Q.x) / (1 - E.b * P.x * Q.x * P.y * Q.y)
  eq := E.equation_add ha P.eq Q.eq (E.denom_ne_zero ha hb P Q).1 (E.denom_ne_zero ha hb P Q).2

/-- The `x`-coordinate of `E.add ha hb P Q`. -/
@[simp] theorem add_x (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P Q : E.Point) :
    (E.add ha hb P Q).x = (P.x * Q.y + Q.x * P.y) / (1 + E.b * P.x * Q.x * P.y * Q.y) := by rfl

/-- The `y`-coordinate of `E.add ha hb P Q`. -/
@[simp] theorem add_y (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P Q : E.Point) :
    (E.add ha hb P Q).y = (P.y * Q.y - E.a * P.x * Q.x) / (1 - E.b * P.x * Q.x * P.y * Q.y) := by
  rfl

/-- Left identity for twisted Edwards addition. -/
protected theorem zero_add (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P : E.Point) :
    E.add ha hb E.zero P = P := by
  ext <;> simp

/-- Right identity for twisted Edwards addition. -/
protected theorem add_zero (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P : E.Point) :
    E.add ha hb P E.zero = P := by
  ext <;> simp

/-- Commutativity of twisted Edwards addition. -/
protected theorem add_comm (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P Q : E.Point) :
    E.add ha hb P Q = E.add ha hb Q P := by
  ext <;> simp <;> ring

/-- Left inverse cancellation for twisted Edwards addition. -/
protected theorem neg_add_cancel (ha : IsSquare E.a) (hb : ¬IsSquare E.b) (P : E.Point) :
    E.add ha hb (E.neg P) P = E.zero := by
  have hden := (E.denom_ne_zero ha hb (E.neg P) P).2
  have heq : E.a * P.x ^ 2 + P.y ^ 2 = 1 + E.b * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [neg_x, neg_y] at hden
  ext <;> simp only [add_x, add_y, neg_x, neg_y, zero_x, zero_y]
  · ring
  · rw [div_eq_one_iff_eq hden]
    linear_combination heq

end Field

/-- Concrete non-degenerate twisted Edwards curve `-x² + y² = 1 + 2 x² y²` over `𝔽₁₃`
(analogous to Ed25519 with `a = -1` a square and `b = 2` a non-square), witnessing a
non-identity point `(2, 4)` and its inverse cancellation. -/
theorem zmod13_twisted_edwards_witness :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    ∃ (E : TwistedEdwardsCurve (ZMod 13)) (ha : IsSquare E.a) (hb : ¬IsSquare E.b)
      (P : E.Point), P ≠ E.zero ∧ E.add ha hb (E.neg P) P = E.zero := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let E : TwistedEdwardsCurve (ZMod 13) :=
    ⟨-1, 2, by decide, by decide, by decide⟩
  have ha : IsSquare E.a := ⟨5, by decide⟩
  have hb : ¬IsSquare E.b := by
    change ¬∃ r : ZMod 13, (2 : ZMod 13) = r * r
    decide
  let P : E.Point := ⟨2, 4, by decide⟩
  refine ⟨E, ha, hb, P, ?_, E.neg_add_cancel ha hb P⟩
  intro h
  have hx : P.x = E.zero.x := congrArg Point.x h
  revert hx
  decide

end TwistedEdwardsCurve

/-! ### 3. ECDSA (`main.tex:61–81`) -/

section ECDSA

variable {q : ℕ} [Fact q.Prime] {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- ECDSA public key generation: `pk := sk • g` (`main.tex:63`). -/
def ecdsaPublicKey (g : G) (sk : ZMod q) : G :=
  sk • g

/-- ECDSA signing (`main.tex:65–72`): given generator `g`, conversion function `conv : G → ZMod q`,
hash `H : M → ZMod q`, private key `sk`, message `m`, and nonce `k`, returns
`σ = (r, s)` with `r = conv (k • g)` and `s = k⁻¹ * (H m + r * sk)`. -/
def ecdsaSign (g : G) (conv : G → ZMod q) (H : M → ZMod q)
    (sk : ZMod q) (m : M) (k : ZMod q) : ZMod q × ZMod q :=
  let r := conv (k • g)
  let s := k⁻¹ * (H m + r * sk)
  (r, s)

/-- ECDSA verification (`main.tex:75–81`, with the `σ⁻¹` notation slip at `main.tex:79` corrected
to `s⁻¹` where `σ = (r, s)`): accepts `(r, s)` when `s ≠ 0`, `R := (s⁻¹ * H m) • g +
(s⁻¹ * r) • pk ≠ 0`, and `conv R = r`. -/
def ecdsaVerify (g : G) (conv : G → ZMod q) (H : M → ZMod q)
    (pk : G) (σ : ZMod q × ZMod q) (m : M) : Prop :=
  let (r, s) := σ
  let R := (s⁻¹ * H m) • g + (s⁻¹ * r) • pk
  s ≠ 0 ∧ R ≠ 0 ∧ conv R = r

/-- Correctness of ECDSA (`main.tex:61–81`): for a nonzero generator `g`, nonzero nonce `k`,
and non-degenerate signature component `s = k⁻¹ * (H m + r * sk) ≠ 0`, an honest ECDSA signature
passes verification. -/
theorem ecdsa_verify_sign (g : G) (hg : g ≠ 0) (conv : G → ZMod q) (H : M → ZMod q)
    (sk : ZMod q) (m : M) {k : ZMod q} (hk : k ≠ 0)
    (hs : H m + conv (k • g) * sk ≠ 0) :
    ecdsaVerify g conv H (ecdsaPublicKey g sk) (ecdsaSign g conv H sk m k) m := by
  dsimp only [ecdsaVerify, ecdsaSign, ecdsaPublicKey]
  have hs0 : k⁻¹ * (H m + conv (k • g) * sk) ≠ 0 := mul_ne_zero (inv_ne_zero hk) hs
  have hR : ((k⁻¹ * (H m + conv (k • g) * sk))⁻¹ * H m) • g +
      ((k⁻¹ * (H m + conv (k • g) * sk))⁻¹ * conv (k • g)) • sk • g = k • g := by
    rw [smul_smul, ← add_smul]
    congr 1
    field_simp [hk, hs]
  have hkg : k • g ≠ 0 := fun h => hk ((smul_eq_zero.mp h).resolve_right hg)
  exact ⟨hs0, hR.symm ▸ hkg, congrArg conv hR⟩

/-- Sharpness of the `s ≠ 0` guard in ECDSA: when `H m + conv (k • g) * sk = 0`, the signature
has `s = 0` and fails `ecdsaVerify` (even under Mathlib's totalized `0⁻¹ = 0`). -/
theorem ecdsa_verify_sign_fails_of_zero_s (g : G) (conv : G → ZMod q) (H : M → ZMod q)
    (sk : ZMod q) (m : M) (k : ZMod q) (hs : H m + conv (k • g) * sk = 0) :
    ¬ecdsaVerify g conv H (ecdsaPublicKey g sk) (ecdsaSign g conv H sk m k) m := by
  dsimp only [ecdsaVerify, ecdsaSign]
  intro ⟨hs0, _, _⟩
  exact hs0 (by simp [hs])

end ECDSA

/-! ### 4. EdDSA and Bridge to `CslibFrontier` Schnorr Signatures (`main.tex:83–97`) -/

section EdDSA

variable {q : ℕ} [Fact q.Prime] {G SK Salt M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- EdDSA public key generation (`main.tex:85`): derives `(k, h) = H_key sk` and sets
`pk := k • g`. -/
def eddsaPublicKey (g : G) (H_key : SK → ZMod q × Salt) (sk : SK) : G :=
  (H_key sk).1 • g

/-- EdDSA deterministic signing (`main.tex:87–94`): splits `H_key sk = (k, h)`, derives
nonce `r = H_nonce h m`, computes `R = r • g` and `s = r + H_sig R pk m * k`, and returns
`σ = (R, s)`. -/
def eddsaSign (g : G) (H_key : SK → ZMod q × Salt) (H_nonce : Salt → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (sk : SK) (m : M) : G × ZMod q :=
  let (k, h) := H_key sk
  let pk := k • g
  let r := H_nonce h m
  let R := r • g
  let s := r + H_sig R pk m * k
  (R, s)

/-- EdDSA verification (`main.tex:97`): checks `s • g = R + H_sig R pk m • pk`. -/
def eddsaVerify (g : G) (H_sig : G → G → M → ZMod q)
    (pk : G) (σ : G × ZMod q) (m : M) : Prop :=
  σ.2 • g = σ.1 + H_sig σ.1 pk m • pk

/-- Characterization of EdDSA verification (`main.tex:97`). -/
theorem eddsaVerify_iff (g : G) (H_sig : G → G → M → ZMod q)
    (pk R : G) (s : ZMod q) (m : M) :
    eddsaVerify g H_sig pk (R, s) m ↔ s • g = R + H_sig R pk m • pk := by
  rfl

/-- Correctness of EdDSA (`main.tex:85–97`): every honest signature generated by `eddsaSign`
satisfies `eddsaVerify`. -/
theorem eddsa_verify_sign (g : G) (H_key : SK → ZMod q × Salt) (H_nonce : Salt → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (sk : SK) (m : M) :
    eddsaVerify g H_sig (eddsaPublicKey g H_key sk)
      (eddsaSign g H_key H_nonce H_sig sk m) m := by
  dsimp only [eddsaVerify, eddsaSign, eddsaPublicKey]
  rw [add_smul, mul_smul]

end EdDSA

section EdDSASchnorr

variable {q : ℕ} [Fact q.Prime] {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Direct 1:1 equivalence between EdDSA verification (`main.tex:97`) and acceptance of the
upstream `CslibFrontier` Schnorr Sigma protocol (`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`)
at challenge `c = H_sig R pk m`. -/
theorem eddsa_verify_iff_schnorr_accepts [DecidableEq G] (g : G) (H_sig : G → G → M → ZMod q)
    (pk R : G) (s : ZMod q) (m : M) :
    eddsaVerify g H_sig pk (R, s) m ↔
      (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts pk R (H_sig R pk m) s := by
  simp only [eddsaVerify, schnorr_accepts_iff, Function.Embedding.refl_apply]

/-- Special soundness / nonce-reuse key extraction for EdDSA via `schnorr_specialSoundness`
(`CslibFrontier`): two accepting EdDSA signatures sharing commitment `R` with distinct
challenges `c₁ ≠ c₂` recover a discrete logarithm `k` of `pk`. -/
theorem eddsa_extract_secret_of_nonce_reuse (g : G) (H_sig : G → G → M → ZMod q) (pk R : G)
    (s₁ s₂ : ZMod q) (m₁ m₂ : M)
    (hc : H_sig R pk m₁ ≠ H_sig R pk m₂)
    (h₁ : eddsaVerify g H_sig pk (R, s₁) m₁)
    (h₂ : eddsaVerify g H_sig pk (R, s₂) m₂) :
    linearExtract (Function.Embedding.refl (ZMod q)) pk R
      (H_sig R pk m₁) s₁ (H_sig R pk m₂) s₂ • g = pk := by
  classical
  exact schnorr_specialSoundness (ι := Function.Embedding.refl (ZMod q)) (g := g)
    pk R (H_sig R pk m₁) s₁ (H_sig R pk m₂) s₂ hc
    ((eddsa_verify_iff_schnorr_accepts g H_sig pk R s₁ m₁).mp h₁)
    ((eddsa_verify_iff_schnorr_accepts g H_sig pk R s₂ m₂).mp h₂)

/-- Recall of upstream Fiat–Shamir Schnorr random-oracle signature completeness
(`main.tex:83`: "The EdDSA signature scheme then uses a Fiat-Shamir transformed Schnorr-like
identification protocol"). -/
theorem fiat_shamir_schnorr_rom_correct {C : Type} [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq M] (ι : C ↪ ZMod q) (g : G) :
    (schnorrROMScheme (M := M) ι g).Correct :=
  schnorrROMScheme_correct ι g

end EdDSASchnorr

end Papers.arxiv_2310_04898
