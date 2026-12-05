module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, Konstantinos Chalkias,
   William J Buchanan, Leandros Maglaras, "Double Public Key Signing Function Oracle Attack on
   EdDSA Software Implementations", arXiv:2308.15009, https://arxiv.org/abs/2308.15009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Edwards Curves and Complete Group Law

This module formalizes the twisted Edwards curve equation, unified addition law, completeness,
group associativity, and point decompression coordinate identity from Section 2 (`sec:eddsa`,
`main.tex:85-95`, `141`) of Grierson, Chalkias, Buchanan, and Maglaras, *Double Public Key Signing
Function Oracle Attack on EdDSA Software Implementations* (`arXiv:2308.15009`).

## Main definitions

* `TwistedEdwardsCurve`: a twisted Edwards curve `a x^2 + y^2 = 1 + d x^2 y^2` over a commutative
  ring `R` with `a ≠ 0`, `d ≠ 0`, and `a ≠ d` (`main.tex:87-89`).
* `TwistedEdwardsCurve.Point`: affine points `(x, y)` on `E` with neutral element `(0, 1)`,
  negation `(-x, y)`, and the unified addition rule (`main.tex:93-95`).
* `CompleteTwistedEdwards`: a twisted Edwards curve over a field `F` with `IsSquare a` and
  `¬ IsSquare d`, equipping `Point` with a full `AddCommGroup` instance proved via scaling to
  `EdwardsCurve` (from `CslibFrontier`) and birational group equivalence with Mathlib's
  `WeierstrassCurve.Affine.Point`.

## Main results

* `TwistedEdwardsCurve.denom_ne_zero`, `TwistedEdwardsCurve.add_assoc`: completeness and
  associativity of the unified twisted Edwards addition law under `IsSquare a` and `¬ IsSquare d`.
* `TwistedEdwardsCurve.sq_x_mul_eq`, `TwistedEdwardsCurve.sq_x_eq_of_a_eq_neg_one`,
  `TwistedEdwardsCurve.sq_x_eq_of_a_eq_one`: point decompression coordinate identities
  (`main.tex:141`).
-/

public section

namespace Papers.arxiv_2308_15009

/-- A twisted Edwards curve `a * x^2 + y^2 = 1 + d * x^2 * y^2` over a commutative ring `R`,
with `a ≠ 0`, `d ≠ 0`, and `a ≠ d` (`main.tex:87-89`). -/
@[ext]
structure TwistedEdwardsCurve (R : Type*) [CommRing R] where
  /-- The curve coefficient `a`. -/
  a : R
  /-- The curve coefficient `d`. -/
  d : R
  /-- Non-degeneracy condition `a ≠ 0`. -/
  a_ne_zero : a ≠ 0
  /-- Non-degeneracy condition `d ≠ 0`. -/
  d_ne_zero : d ≠ 0
  /-- Non-degeneracy condition `a ≠ d`. -/
  a_ne_d : a ≠ d

namespace TwistedEdwardsCurve

section Ring

variable {R : Type*} [CommRing R] (E : TwistedEdwardsCurve R)

/-- Embed an untwisted `EdwardsCurve` (`a = 1`, from `CslibFrontier`) as a
`TwistedEdwardsCurve`. -/
def ofEdwardsCurve (C : EdwardsCurve R) : TwistedEdwardsCurve R where
  a := 1
  d := C.d
  a_ne_zero := by
    intro h
    exact C.d_ne_zero (by simpa [h] using (mul_one C.d).symm)
  d_ne_zero := C.d_ne_zero
  a_ne_d := C.d_ne_one.symm

@[simp] theorem ofEdwardsCurve_a (C : EdwardsCurve R) : (ofEdwardsCurve C).a = 1 := by rfl
@[simp] theorem ofEdwardsCurve_d (C : EdwardsCurve R) : (ofEdwardsCurve C).d = C.d := by rfl

/-- The affine curve equation `a * x^2 + y^2 = 1 + d * x^2 * y^2` (`main.tex:87`). -/
@[expose] def Equation (x y : R) : Prop :=
  E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

/-- Decidability of `E.Equation x y` when `R` has decidable equality. -/
instance instDecidableEquation [DecidableEq R] (x y : R) : Decidable (E.Equation x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An affine point `(x, y)` on the twisted Edwards curve `E`. -/
@[ext]
structure Point where
  /-- The `x`-coordinate. -/
  x : R
  /-- The `y`-coordinate. -/
  y : R
  /-- Witness that `(x, y)` satisfies `E.Equation`. -/
  eq : E.Equation x y
  deriving DecidableEq

/-- The neutral element `(0, 1)` on `E` (`main.tex:95`). -/
def zero : E.Point := ⟨0, 1, by simp [Equation]⟩

@[simp] theorem zero_x : E.zero.x = 0 := by rfl
@[simp] theorem zero_y : E.zero.y = 1 := by rfl

/-- Point negation `(x, y) ↦ (-x, y)` on `E`. -/
def neg (P : E.Point) : E.Point := ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩

@[simp] theorem neg_x (P : E.Point) : (E.neg P).x = -P.x := by rfl
@[simp] theorem neg_y (P : E.Point) : (E.neg P).y = P.y := by rfl

@[simp] protected theorem neg_neg (P : E.Point) : E.neg (E.neg P) = P := by
  ext <;> simp

/-- Point decompression algebraic identity: `x^2 * (d * y^2 - a) = y^2 - 1` (`main.tex:141`). -/
theorem sq_x_mul_eq {x y : R} (h : E.Equation x y) :
    x ^ 2 * (E.d * y ^ 2 - E.a) = y ^ 2 - 1 := by
  have heq : E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2 := h
  linear_combination -heq

/-- Bijection between points of an `EdwardsCurve` and `ofEdwardsCurve C`. -/
def ofEdwardsPointEquiv (C : EdwardsCurve R) : C.Point ≃ (ofEdwardsCurve C).Point where
  toFun P := ⟨P.x, P.y, by simpa [Equation, EdwardsCurve.Equation] using P.eq⟩
  invFun P := ⟨P.x, P.y, by simpa [Equation, EdwardsCurve.Equation] using P.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Ring

section Field

variable {F : Type*} [Field F] (E : TwistedEdwardsCurve F)

/-- For Ed25519-type curves (`a = -1`), `x^2 = (y^2 - 1) / (d * y^2 + 1)` whenever
`d * y^2 + 1 ≠ 0` (`main.tex:141`). -/
theorem sq_x_eq_of_a_eq_neg_one (ha : E.a = -1) {x y : F} (h : E.Equation x y)
    (hden : E.d * y ^ 2 + 1 ≠ 0) :
    x ^ 2 = (y ^ 2 - 1) / (E.d * y ^ 2 + 1) := by
  rw [eq_div_iff hden]
  have h1 := E.sq_x_mul_eq h
  rw [ha, sub_neg_eq_add] at h1
  exact h1

/-- For untwisted Edwards curves (`a = 1`, including Ed448), `x^2 = (y^2 - 1) / (d * y^2 - 1)`
whenever `d * y^2 - 1 ≠ 0`. -/
theorem sq_x_eq_of_a_eq_one (ha : E.a = 1) {x y : F} (h : E.Equation x y)
    (hden : E.d * y ^ 2 - 1 ≠ 0) :
    x ^ 2 = (y ^ 2 - 1) / (E.d * y ^ 2 - 1) := by
  rw [eq_div_iff hden]
  have h1 := E.sq_x_mul_eq h
  rw [ha] at h1
  exact h1

/-- The untwisted `EdwardsCurve` `x'^2 + y^2 = 1 + (d/a) x'^2 y^2` obtained by scaling `x' = u x`
when `a = u^2`. -/
def toEdwardsCurve : EdwardsCurve F where
  d := E.d / E.a
  d_ne_zero := div_ne_zero E.d_ne_zero E.a_ne_zero
  d_ne_one := by
    intro h
    exact E.a_ne_d ((div_eq_one_iff_eq E.a_ne_zero).mp h).symm

@[simp] theorem toEdwardsCurve_d : E.toEdwardsCurve.d = E.d / E.a := by rfl

/-- If `a` is a square and `d` is not a square, then `d / a` is not a square. -/
theorem not_isSquare_toEdwardsCurve_d (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) :
    ¬ IsSquare E.toEdwardsCurve.d := by
  rcases ha with ⟨u, hu⟩
  rintro ⟨v, hv⟩
  refine hd ⟨u * v, ?_⟩
  have hda : E.d / E.a = v * v := hv
  have hmul : E.d = E.a * (v * v) := by
    rw [← hda, mul_div_cancel₀ _ E.a_ne_zero]
  rw [hmul, hu]
  ring

/-- Scaling equivalence `(x, y) ↦ (u x, y)` between `E.Point` and `E.toEdwardsCurve.Point`
given `E.a = u * u`. -/
def scaleEquiv {u : F} (hu : E.a = u * u) : E.Point ≃ E.toEdwardsCurve.Point where
  toFun P := ⟨u * P.x, P.y, by
    have ha0 : E.a ≠ 0 := E.a_ne_zero
    have hu2 : u ^ 2 = E.a := by rw [sq, ← hu]
    have heq : E.a * P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    simp only [EdwardsCurve.Equation, toEdwardsCurve_d]
    field_simp [ha0]
    rw [← hu2] at heq ⊢
    linear_combination u ^ 2 * heq⟩
  invFun P := ⟨P.x / u, P.y, by
    have hu0 : u ≠ 0 := fun h0 ↦ E.a_ne_zero (by rw [hu, h0, zero_mul])
    have hu2 : u ^ 2 = E.a := by rw [sq, ← hu]
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d / E.a * P.x ^ 2 * P.y ^ 2 := P.eq
    simp only [Equation]
    field_simp [hu0, E.a_ne_zero] at heq ⊢
    rw [← hu2] at heq ⊢
    linear_combination heq⟩
  left_inv P := by
    have hu0 : u ≠ 0 := fun h0 ↦ E.a_ne_zero (by rw [hu, h0, zero_mul])
    ext <;> simp [mul_div_cancel_left₀ _ hu0]
  right_inv P := by
    have hu0 : u ≠ 0 := fun h0 ↦ E.a_ne_zero (by rw [hu, h0, zero_mul])
    ext <;> simp [mul_div_cancel₀ _ hu0]

@[simp] theorem scaleEquiv_apply_x {u : F} (hu : E.a = u * u) (P : E.Point) :
    (E.scaleEquiv hu P).x = u * P.x := by rfl

@[simp] theorem scaleEquiv_apply_y {u : F} (hu : E.a = u * u) (P : E.Point) :
    (E.scaleEquiv hu P).y = P.y := by rfl

/-- Completeness of the twisted Edwards addition denominators: whenever `IsSquare E.a` and
`¬ IsSquare E.d`, both `1 ± E.d * P.x * Q.x * P.y * Q.y` are nonzero for all `P, Q : E.Point`. -/
theorem denom_ne_zero (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    1 + E.d * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - E.d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  rcases ha with ⟨u, hu⟩
  have hd' := E.not_isSquare_toEdwardsCurve_d ⟨u, hu⟩ hd
  have hden := E.toEdwardsCurve.denom_ne_zero hd' (E.scaleEquiv hu P) (E.scaleEquiv hu Q)
  simp only [toEdwardsCurve_d, scaleEquiv_apply_x, scaleEquiv_apply_y] at hden
  have hprod : E.d / E.a * (u * P.x) * (u * Q.x) * P.y * Q.y =
      E.d * P.x * Q.x * P.y * Q.y := by
    have ha0 : E.a ≠ 0 := E.a_ne_zero
    field_simp [ha0]
    rw [hu]
    ring
  rw [hprod] at hden
  exact hden

private lemma equation_add_identity {R : Type*} [CommRing R] (a d x₁ y₁ x₂ y₂ : R)
    (h₁ : a * x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2)
    (h₂ : a * x₂ ^ 2 + y₂ ^ 2 = 1 + d * x₂ ^ 2 * y₂ ^ 2) :
    a * (1 - d * x₁ * x₂ * y₁ * y₂) ^ 2 * (x₁ * y₂ + y₁ * x₂) ^ 2 +
        (1 + d * x₁ * x₂ * y₁ * y₂) ^ 2 * (y₁ * y₂ - a * x₁ * x₂) ^ 2 =
      (1 + d * x₁ * x₂ * y₁ * y₂) ^ 2 * (1 - d * x₁ * x₂ * y₁ * y₂) ^ 2 +
        d * (x₁ * y₂ + y₁ * x₂) ^ 2 * (y₁ * y₂ - a * x₁ * x₂) ^ 2 := by
  linear_combination
    ((1 + (d * x₁ * x₂ * y₁ * y₂) ^ 2) * (a * x₂ ^ 2 + y₂ ^ 2) -
      d * x₂ ^ 2 * y₂ ^ 2 * (a * x₁ ^ 2 + y₁ ^ 2 + 1 + d * x₁ ^ 2 * y₁ ^ 2)) * h₁ +
    ((1 + (d * x₁ * x₂ * y₁ * y₂) ^ 2) * (1 + d * x₁ ^ 2 * y₁ ^ 2) -
      d * x₁ ^ 2 * y₁ ^ 2 * (a * x₂ ^ 2 + y₂ ^ 2 + 1 + d * x₂ ^ 2 * y₂ ^ 2)) * h₂

/-- Closure of `E.Equation` under the unified twisted Edwards addition formula (`main.tex:93`). -/
theorem equation_add {x₁ y₁ x₂ y₂ : F} (h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂)
    (hplus : 1 + E.d * x₁ * x₂ * y₁ * y₂ ≠ 0)
    (hminus : 1 - E.d * x₁ * x₂ * y₁ * y₂ ≠ 0) :
    E.Equation ((x₁ * y₂ + y₁ * x₂) / (1 + E.d * x₁ * x₂ * y₁ * y₂))
      ((y₁ * y₂ - E.a * x₁ * x₂) / (1 - E.d * x₁ * x₂ * y₁ * y₂)) := by
  simp only [Equation] at h₁ h₂ ⊢
  set ε := E.d * x₁ * x₂ * y₁ * y₂
  have hgoal := equation_add_identity E.a E.d x₁ y₁ x₂ y₂ h₁ h₂
  change E.a * (1 - ε) ^ 2 * (x₁ * y₂ + y₁ * x₂) ^ 2 +
      (1 + ε) ^ 2 * (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 =
    (1 + ε) ^ 2 * (1 - ε) ^ 2 +
      E.d * (x₁ * y₂ + y₁ * x₂) ^ 2 * (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 at hgoal
  have hp2 : (1 + ε) ^ 2 ≠ 0 := pow_ne_zero 2 hplus
  have hm2 : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero 2 hminus
  apply mul_right_cancel₀ (mul_ne_zero hp2 hm2)
  rw [div_pow, div_pow]
  have hL : (E.a * ((x₁ * y₂ + y₁ * x₂) ^ 2 / (1 + ε) ^ 2) +
      (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 / (1 - ε) ^ 2) * ((1 + ε) ^ 2 * (1 - ε) ^ 2) =
      E.a * (1 - ε) ^ 2 * (x₁ * y₂ + y₁ * x₂) ^ 2 +
        (1 + ε) ^ 2 * (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 := by
    field_simp [hp2, hm2]
  have hR : (1 + E.d * ((x₁ * y₂ + y₁ * x₂) ^ 2 / (1 + ε) ^ 2) *
      ((y₁ * y₂ - E.a * x₁ * x₂) ^ 2 / (1 - ε) ^ 2)) * ((1 + ε) ^ 2 * (1 - ε) ^ 2) =
      (1 + ε) ^ 2 * (1 - ε) ^ 2 +
        E.d * (x₁ * y₂ + y₁ * x₂) ^ 2 * (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 := by
    field_simp [hp2, hm2]
  rw [hL, hR]
  exact hgoal

/-- The unified twisted Edwards addition law (`main.tex:93`) when `IsSquare E.a` and
`¬ IsSquare E.d`. -/
def add (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q : E.Point) : E.Point where
  x := (P.x * Q.y + P.y * Q.x) / (1 + E.d * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y - E.a * P.x * Q.x) / (1 - E.d * P.x * Q.x * P.y * Q.y)
  eq := E.equation_add P.eq Q.eq (E.denom_ne_zero ha hd P Q).1 (E.denom_ne_zero ha hd P Q).2

@[simp] theorem add_x (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    (E.add ha hd P Q).x = (P.x * Q.y + P.y * Q.x) / (1 + E.d * P.x * Q.x * P.y * Q.y) := by rfl

@[simp] theorem add_y (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    (E.add ha hd P Q).y = (P.y * Q.y - E.a * P.x * Q.x) / (1 - E.d * P.x * Q.x * P.y * Q.y) := by
  rfl

/-- The scaling map `(x, y) ↦ (u x, y)` preserves unified addition. -/
theorem scaleEquiv_add {u : F} (hu : E.a = u * u) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    E.scaleEquiv hu (E.add ⟨u, hu⟩ hd P Q) =
      E.toEdwardsCurve.add (E.not_isSquare_toEdwardsCurve_d ⟨u, hu⟩ hd)
        (E.scaleEquiv hu P) (E.scaleEquiv hu Q) := by
  have ha0 : E.a ≠ 0 := E.a_ne_zero
  have hprod : E.d / E.a * (u * P.x) * (u * Q.x) * P.y * Q.y = E.d * P.x * Q.x * P.y * Q.y := by
    field_simp [ha0]
    rw [hu]
    ring
  have hx : (E.add ⟨u, hu⟩ hd P Q).x =
      (P.x * Q.y + P.y * Q.x) / (1 + E.d * P.x * Q.x * P.y * Q.y) := rfl
  have hy : (E.add ⟨u, hu⟩ hd P Q).y =
      (P.y * Q.y - E.a * P.x * Q.x) / (1 - E.d * P.x * Q.x * P.y * Q.y) := rfl
  ext
  · simp only [scaleEquiv_apply_x, scaleEquiv_apply_y, EdwardsCurve.add_x, toEdwardsCurve_d,
      hprod, hx]
    ring
  · simp only [scaleEquiv_apply_x, scaleEquiv_apply_y, EdwardsCurve.add_y, toEdwardsCurve_d,
      hprod, hy]
    have hmul : E.a * P.x * Q.x = u * P.x * (u * Q.x) := by rw [hu]; ring
    rw [hmul]

protected theorem zero_add (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P : E.Point) :
    E.add ha hd E.zero P = P := by
  ext <;> simp

protected theorem add_zero (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P : E.Point) :
    E.add ha hd P E.zero = P := by
  ext <;> simp

protected theorem add_comm (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    E.add ha hd P Q = E.add ha hd Q P := by
  ext <;> simp <;> ring

protected theorem neg_add_cancel (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P : E.Point) :
    E.add ha hd (E.neg P) P = E.zero := by
  have hden := (E.denom_ne_zero ha hd (E.neg P) P).2
  have heq : E.a * P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [neg_x, neg_y] at hden
  ext <;> simp only [add_x, add_y, neg_x, neg_y, zero_x, zero_y]
  · ring
  · rw [div_eq_one_iff_eq hden]
    linear_combination heq

end Field

/-! ### Associativity of Complete Edwards and Twisted Edwards Addition

We prove associativity of `EdwardsCurve.add` over any field `F` with `¬ IsSquare E.d` via:
1. Direct 2-point classification in characteristic 2 (`E.mul_xy_eq_zero_of_two_eq_zero`).
2. When `(2 : F) ≠ 0`, an explicit injective homomorphism into the Weierstrass curve
   `Y^2 = X^3 + ((1 + d) / 2) X^2 + ((1 - d)^2 / 16) X` (`WeierstrassCurve.Affine.Point`),
   pulling back `add_assoc`.
Then `scaleEquiv_add` transports associativity to every complete `TwistedEdwardsCurve`. -/

section Associativity

private lemma four_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma sixteen_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) : (16 : F) ≠ 0 := by
  rw [show (16 : F) = 4 * 4 by norm_num]
  exact mul_ne_zero (four_ne_zero h2) (four_ne_zero h2)

private def edwardsWeierstrass {F : Type*} [Field F] (E : EdwardsCurve F) : WeierstrassCurve F :=
  ⟨0, (1 + E.d) / 2, 0, (1 - E.d) ^ 2 / 16, 0⟩

private lemma edwardsWeierstrass_isElliptic {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) ≠ 0) : (edwardsWeierstrass E).IsElliptic := by
  have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
  have h16 : (16 : F) ≠ 0 := sixteen_ne_zero h2
  have hΔ : (edwardsWeierstrass E).Δ = E.d * (1 - E.d) ^ 4 / 16 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, edwardsWeierstrass]
    field_simp [h2, h16]
    ring
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [hΔ]
  exact div_ne_zero (mul_ne_zero E.d_ne_zero (pow_ne_zero 4 h1d)) h16

private lemma edwards_y_eq_one_iff {F : Type*} [Field F] (E : EdwardsCurve F) (P : E.Point) :
    P.y = 1 ↔ P = E.zero := by
  constructor
  · intro hy
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hy] at heq
    have hx2 : (1 - E.d) * P.x ^ 2 = 0 := by linear_combination heq
    have hx : P.x = 0 := by
      rcases mul_eq_zero.mp hx2 with h1 | h2
      · exact absurd h1 E.one_sub_d_ne_zero
      · exact eq_zero_of_pow_eq_zero h2
    ext <;> simp [hx, hy]
  · intro hP; rw [hP, EdwardsCurve.zero_y]

private lemma edwards_y_eq_neg_one_iff {F : Type*} [Field F] (E : EdwardsCurve F) (P : E.Point) :
    P.y = -1 ↔ P.x = 0 ∧ P.y = -1 := by
  constructor
  · intro hy
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hy] at heq
    have hx2 : (1 - E.d) * P.x ^ 2 = 0 := by linear_combination heq
    have hx : P.x = 0 := by
      rcases mul_eq_zero.mp hx2 with h1 | h2
      · exact absurd h1 E.one_sub_d_ne_zero
      · exact eq_zero_of_pow_eq_zero h2
    exact ⟨hx, hy⟩
  · exact And.right

private lemma edwards_x_eq_zero_iff {F : Type*} [Field F] (E : EdwardsCurve F) (P : E.Point) :
    P.x = 0 ↔ P.y = 1 ∨ P.y = -1 := by
  constructor
  · intro hx
    have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    rw [hx] at heq
    have hy2 : (P.y - 1) * (P.y + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hy2 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (hy | hy)
    · rw [(edwards_y_eq_one_iff E P).mp hy, EdwardsCurve.zero_x]
    · exact ((edwards_y_eq_neg_one_iff E P).mp hy).1

private lemma edwards_one_sub_d_mul_sq_ne_zero {F : Type*} [Field F] (E : EdwardsCurve F)
    (hd : ¬ IsSquare E.d) (y : F) : 1 - E.d * y ^ 2 ≠ 0 := by
  intro h
  have hy0 : y ≠ 0 := by
    intro hy; simp [hy] at h
  refine hd ⟨y⁻¹, ?_⟩
  have h1 : E.d * y ^ 2 = 1 := by linear_combination -h
  field_simp [hy0]
  linear_combination h1

private lemma edwardsWeierstrass_eq_zero {F : Type*} [Field F] (E : EdwardsCurve F) :
    (edwardsWeierstrass E).toAffine.Equation 0 0 := by
  simp [WeierstrassCurve.Affine.equation_iff, edwardsWeierstrass]

private lemma edwardsWeierstrass_eq_general {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) ≠ 0) (P : E.Point) (hx : P.x ≠ 0) :
    (edwardsWeierstrass E).toAffine.Equation
      ((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y)))
      ((1 - E.d) / 4 * ((1 + P.y) / ((1 - P.y) * P.x))) := by
  have h1y : 1 - P.y ≠ 0 := by
    intro h
    exact hx ((edwards_x_eq_zero_iff E P).mpr (Or.inl (sub_eq_zero.mp h).symm))
  have h4 : (4 : F) ≠ 0 := four_ne_zero h2
  have h16 : (16 : F) ≠ 0 := sixteen_ne_zero h2
  have heq : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [WeierstrassCurve.Affine.equation_iff, edwardsWeierstrass, zero_mul, add_zero]
  have hden : 64 * (1 - P.y) ^ 3 * P.x ^ 2 ≠ 0 := by
    have h64 : (64 : F) = 4 * 16 := by norm_num
    rw [h64]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h16) (pow_ne_zero 3 h1y)) (pow_ne_zero 2 hx)
  apply mul_right_cancel₀ hden
  have hL : ((1 - E.d) / 4 * ((1 + P.y) / ((1 - P.y) * P.x))) ^ 2 *
      (64 * (1 - P.y) ^ 3 * P.x ^ 2) =
      4 * (1 - E.d) ^ 2 * (1 + P.y) ^ 2 * (1 - P.y) := by
    field_simp [h4, h1y, hx]; ring
  have hR : (((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y))) ^ 3 +
      (1 + E.d) / 2 * ((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y))) ^ 2 +
      (1 - E.d) ^ 2 / 16 * ((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y)))) *
      (64 * (1 - P.y) ^ 3 * P.x ^ 2) =
      4 * (1 - E.d) ^ 2 * (1 + P.y) * P.x ^ 2 * (1 - E.d * P.y ^ 2) := by
    field_simp [h2, h4, h16, h1y]; ring
  rw [hL, hR]
  linear_combination -4 * (1 - E.d) ^ 2 * (1 + P.y) * heq

private lemma edwardsWeierstrass_nonsingular {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) ≠ 0) {x y : F} (h : (edwardsWeierstrass E).toAffine.Equation x y) :
    (edwardsWeierstrass E).toAffine.Nonsingular x y := by
  have := edwardsWeierstrass_isElliptic E h2
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp h

private noncomputable def edwardsToW {F : Type*} [Field F]
    (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) (P : E.Point) :
    (edwardsWeierstrass E).toAffine.Point := by
  classical
  exact if h0 : P.y = 1 then 0
  else if h1 : P.y = -1 then
    .some 0 0 (edwardsWeierstrass_nonsingular E h2 (edwardsWeierstrass_eq_zero E))
  else
    have hx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim h0 h1
    .some ((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y)))
      ((1 - E.d) / 4 * ((1 + P.y) / ((1 - P.y) * P.x)))
      (edwardsWeierstrass_nonsingular E h2 (edwardsWeierstrass_eq_general E h2 P hx))

private lemma edwardsToW_zero {F : Type*} [Field F] (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) :
    edwardsToW E h2 E.zero = 0 := by
  simp [edwardsToW]

private lemma edwardsToW_negOne {F : Type*} [Field F] (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0)
    (P : E.Point) (hy : P.y = -1) :
    edwardsToW E h2 P =
      .some 0 0 (edwardsWeierstrass_nonsingular E h2 (edwardsWeierstrass_eq_zero E)) := by
  have hm1 : (-1 : F) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  simp [edwardsToW, hy, hm1]

private lemma edwardsToW_general {F : Type*} [Field F] (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0)
    (P : E.Point) (hx : P.x ≠ 0) :
    edwardsToW E h2 P =
      .some ((1 - E.d) / 4 * ((1 + P.y) / (1 - P.y)))
        ((1 - E.d) / 4 * ((1 + P.y) / ((1 - P.y) * P.x)))
        (edwardsWeierstrass_nonsingular E h2 (edwardsWeierstrass_eq_general E h2 P hx)) := by
  have hy1 : P.y ≠ 1 := fun h ↦ hx ((edwards_x_eq_zero_iff E P).mpr (Or.inl h))
  have hym1 : P.y ≠ -1 := fun h ↦ hx ((edwards_x_eq_zero_iff E P).mpr (Or.inr h))
  simp [edwardsToW, hy1, hym1]

private lemma edwardsToW_injective {F : Type*} [Field F] (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) :
    Function.Injective (edwardsToW E h2) := by
  intro P Q hPQ
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hc : (1 - E.d) / 4 ≠ 0 := div_ne_zero E.one_sub_d_ne_zero h4
  by_cases hP1 : P.y = 1
  · have hP0 : P = E.zero := (edwards_y_eq_one_iff E P).mp hP1
    rw [hP0, edwardsToW_zero] at hPQ
    by_cases hQ1 : Q.y = 1
    · rw [hP0, (edwards_y_eq_one_iff E Q).mp hQ1]
    · by_cases hQm1 : Q.y = -1
      · rw [edwardsToW_negOne E h2 Q hQm1] at hPQ
        exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · have hQx : Q.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E Q).mp hx0).elim hQ1 hQm1
        rw [edwardsToW_general E h2 Q hQx] at hPQ
        exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · by_cases hQ1 : Q.y = 1
    · rw [(edwards_y_eq_one_iff E Q).mp hQ1, edwardsToW_zero] at hPQ
      by_cases hPm1 : P.y = -1
      · rw [edwardsToW_negOne E h2 P hPm1] at hPQ
        exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · have hPx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim hP1 hPm1
        rw [edwardsToW_general E h2 P hPx] at hPQ
        exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · by_cases hPm1 : P.y = -1
      · by_cases hQm1 : Q.y = -1
        · have hPx := ((edwards_y_eq_neg_one_iff E P).mp hPm1).1
          have hQx := ((edwards_y_eq_neg_one_iff E Q).mp hQm1).1
          ext <;> simp [hPx, hQx, hPm1, hQm1]
        · have hQx : Q.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E Q).mp hx0).elim hQ1 hQm1
          rw [edwardsToW_negOne E h2 P hPm1, edwardsToW_general E h2 Q hQx] at hPQ
          have hX : (0 : F) = (1 - E.d) / 4 * ((1 + Q.y) / (1 - Q.y)) :=
            (WeierstrassCurve.Affine.Point.some.inj hPQ).1
          have h1Q : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
          have hnum : 1 + Q.y = 0 :=
            (div_eq_zero_iff.mp ((mul_eq_zero.mp hX.symm).resolve_left hc)).resolve_right h1Q
          exact absurd (eq_neg_of_add_eq_zero_right hnum) hQm1
      · by_cases hQm1 : Q.y = -1
        · have hPx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim hP1 hPm1
          rw [edwardsToW_general E h2 P hPx, edwardsToW_negOne E h2 Q hQm1] at hPQ
          have hX : (1 - E.d) / 4 * ((1 + P.y) / (1 - P.y)) = 0 :=
            (WeierstrassCurve.Affine.Point.some.inj hPQ).1
          have h1P : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
          have hnum : 1 + P.y = 0 :=
            (div_eq_zero_iff.mp ((mul_eq_zero.mp hX).resolve_left hc)).resolve_right h1P
          exact absurd (eq_neg_of_add_eq_zero_right hnum) hPm1
        · have hPx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim hP1 hPm1
          have hQx : Q.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E Q).mp hx0).elim hQ1 hQm1
          rw [edwardsToW_general E h2 P hPx, edwardsToW_general E h2 Q hQx] at hPQ
          obtain ⟨hX, hY⟩ := WeierstrassCurve.Affine.Point.some.inj hPQ
          have hu : (1 + P.y) / (1 - P.y) = (1 + Q.y) / (1 - Q.y) := mul_left_cancel₀ hc hX
          have hv : (1 + P.y) / ((1 - P.y) * P.x) = (1 + Q.y) / ((1 - Q.y) * Q.x) :=
            mul_left_cancel₀ hc hY
          have h1P : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
          have h1Q : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
          have hy : P.y = Q.y := by
            have hcross : (1 + P.y) * (1 - Q.y) = (1 + Q.y) * (1 - P.y) := by
              rwa [div_eq_div_iff h1P h1Q] at hu
            have h2y : 2 * (P.y - Q.y) = 0 := by linear_combination hcross
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2y).resolve_left h2)
          have h1pP : 1 + P.y ≠ 0 := fun h ↦ hPm1 (eq_neg_of_add_eq_zero_right h)
          have hx : P.x = Q.x := by
            rw [hy] at hv h1P h1pP
            have hdiv : (1 + Q.y) / (1 - Q.y) ≠ 0 := div_ne_zero h1pP h1Q
            have hv' : ((1 + Q.y) / (1 - Q.y)) / P.x = ((1 + Q.y) / (1 - Q.y)) / Q.x := by
              simpa [div_mul_eq_div_div] using hv
            exact inv_injective (mul_left_cancel₀ hdiv (by simpa [div_eq_mul_inv] using hv'))
          ext <;> assumption

private lemma edwardsToW_neg {F : Type*} [Field F] (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0)
    (P : E.Point) : edwardsToW E h2 (E.neg P) = -edwardsToW E h2 P := by
  by_cases hP1 : P.y = 1
  · have hP0 : P = E.zero := (edwards_y_eq_one_iff E P).mp hP1
    have hneg0 : E.neg E.zero = E.zero := by ext <;> simp
    rw [hP0, hneg0, edwardsToW_zero]
    exact (WeierstrassCurve.Affine.Point.neg_zero).symm
  · by_cases hPm1 : P.y = -1
    · rw [edwardsToW_negOne E h2 (E.neg P) (by simpa using hPm1),
        edwardsToW_negOne E h2 P hPm1, WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      simp [WeierstrassCurve.Affine.negY, edwardsWeierstrass]
    · have hPx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim hP1 hPm1
      have hnegx : (E.neg P).x ≠ 0 := by simpa using neg_ne_zero.mpr hPx
      rw [edwardsToW_general E h2 (E.neg P) hnegx, edwardsToW_general E h2 P hPx,
        WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      · simp
      · simp [WeierstrassCurve.Affine.negY, edwardsWeierstrass, div_neg, mul_neg]

private lemma edwards_add_negOne_left {F : Type*} [Field F] (E : EdwardsCurve F)
    (hd : ¬ IsSquare E.d) (P Q : E.Point) (hPy : P.y = -1) :
    (E.add hd P Q).x = -Q.x ∧ (E.add hd P Q).y = -Q.y := by
  have hPx : P.x = 0 := ((edwards_y_eq_neg_one_iff E P).mp hPy).1
  constructor <;> simp [hPx, hPy]

private lemma edwards_y_eq_or_neg_of_x_add_zero {F : Type*} [Field F] (E : EdwardsCurve F)
    (hd : ¬ IsSquare E.d) (P Q : E.Point) (hx3 : P.x * Q.y + Q.x * P.y = 0) :
    P.y = Q.y ∨ P.y = -Q.y := by
  have heqP : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
  have heqQ : Q.x ^ 2 + Q.y ^ 2 = 1 + E.d * Q.x ^ 2 * Q.y ^ 2 := Q.eq
  have h1' : P.x ^ 2 * Q.y ^ 2 = Q.x ^ 2 * P.y ^ 2 := by
    linear_combination (P.x * Q.y - Q.x * P.y) * hx3
  have hsq : (1 - E.d * (P.x * Q.y) ^ 2) * (P.y - Q.y) * (P.y + Q.y) = 0 := by
    linear_combination Q.y ^ 2 * heqP - P.y ^ 2 * heqQ - (1 - E.d * Q.y ^ 2) * h1'
  have hnz := edwards_one_sub_d_mul_sq_ne_zero E hd (P.x * Q.y)
  rcases mul_eq_zero.mp hsq with hA | hsum
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hnz))
  · exact Or.inr (eq_neg_of_add_eq_zero_left hsum)

private lemma edwards_add_eq_zero_iff {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    E.add hd P Q = E.zero ↔ Q = E.neg P := by
  constructor
  · intro h0
    by_cases hPx : P.x = 0
    · rcases (edwards_x_eq_zero_iff E P).mp hPx with hP1 | hPm1
      · have hP0 : P = E.zero := (edwards_y_eq_one_iff E P).mp hP1
        rw [hP0, E.zero_add] at h0
        rw [h0, hP0]; ext <;> simp
      · have hPQ := edwards_add_negOne_left E hd P Q hPm1
        have hQx : Q.x = 0 := neg_eq_zero.mp (by rw [← hPQ.1, h0, EdwardsCurve.zero_x])
        have hQy : Q.y = -1 := by
          have : -Q.y = 1 := by rw [← hPQ.2, h0, EdwardsCurve.zero_y]
          linear_combination -this
        ext <;> simp [hPx, hPm1, hQx, hQy]
    · have hden := E.denom_ne_zero hd P Q
      have heqP : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
      have hx3 : P.x * Q.y + Q.x * P.y = 0 := by
        have : (E.add hd P Q).x = 0 := by rw [h0, EdwardsCurve.zero_x]
        simp only [EdwardsCurve.add_x, div_eq_zero_iff] at this
        exact this.resolve_right hden.1
      have hy3 : P.y * Q.y - P.x * Q.x = 1 - E.d * P.x * Q.x * P.y * Q.y := by
        have : (E.add hd P Q).y = 1 := by rw [h0, EdwardsCurve.zero_y]
        simp only [EdwardsCurve.add_y] at this
        exact (div_eq_one_iff_eq hden.2).mp this
      rcases edwards_y_eq_or_neg_of_x_add_zero E hd P Q hx3 with hPyQy | hPyNegQy
      · have hQx : Q.x = -P.x := by
          by_cases hPy0 : P.y = 0
          · have hQy0 : Q.y = 0 := by rw [← hPyQy, hPy0]
            rw [hPy0] at heqP
            rw [hPy0, hQy0] at hy3
            have hPx2 : P.x ^ 2 = 1 := by linear_combination heqP
            have h1 : P.x * (Q.x + P.x) = 0 := by linear_combination -hy3 + hPx2
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hPx)
          · rw [← hPyQy] at hx3
            have : P.y * (P.x + Q.x) = 0 := by linear_combination hx3
            exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp this).resolve_left hPy0)
        ext <;> simp [hQx, hPyQy]
      · have hQy : Q.y = -P.y := by linear_combination hPyNegQy
        rw [hQy] at hx3 hy3
        by_cases hPy0 : P.y = 0
        · rw [hPy0] at hy3 heqP hQy
          have hPx2 : P.x ^ 2 = 1 := by linear_combination heqP
          have h1 : P.x * (Q.x + P.x) = 0 := by linear_combination -hy3 + hPx2
          have hQx : Q.x = -P.x :=
            eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hPx)
          ext <;> simp [hQx, hPy0, hQy]
        · have hQx : Q.x = P.x := by
            have : P.y * (Q.x - P.x) = 0 := by linear_combination hx3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hPy0)
          rw [hQx] at hy3
          have h2eq : 2 * (1 + E.d * P.x ^ 2 * P.y ^ 2) = 0 := by
            linear_combination -heqP - hy3
          have h1d0 : 1 + E.d * P.x ^ 2 * P.y ^ 2 = 0 := (mul_eq_zero.mp h2eq).resolve_left h2
          rw [hQy, hQx] at hden
          exact absurd (by linear_combination h1d0) hden.2
  · intro hneg
    rw [hneg, E.add_comm, E.neg_add_cancel]

private lemma edwards_add_eq_negOne_of_x_eq_zero {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) (P Q : E.Point)
    (hneg : Q ≠ E.neg P) (hx3 : (E.add hd P Q).x = 0) :
    (E.add hd P Q).y = -1 := by
  rcases (edwards_x_eq_zero_iff E (E.add hd P Q)).mp hx3 with h1 | hm1
  · exact absurd ((edwards_add_eq_zero_iff E h2 hd P Q).mp ((edwards_y_eq_one_iff E _).mp h1)) hneg
  · exact hm1

private lemma edwards_montgomery_general_poly_u {R : Type*} [CommRing R]
    (B u₁ u₂ v₁ v₂ : R)
    (h₁ : B * v₁ ^ 2 = u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁)
    (h₂ : B * v₂ ^ 2 = u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) :
    let U₃ := u₁ * u₂ * (u₁ + u₂) + 2 * (B - 2) * u₁ * u₂ + (u₁ + u₂) - 2 * B * v₁ * v₂
    let D_E := 2 * B * v₁ * v₂ * (u₁ + u₂) +
      u₁ * u₂ * (2 * B * (u₁ + u₂) + 4 * (u₁ - 1) * (u₂ - 1))
    let N_E := 2 * B * v₁ * v₂ * (u₁ * u₂ + 1) -
      u₁ * u₂ * (2 * B * (u₁ * u₂ + 1) - 4 * (u₁ - 1) * (u₂ - 1))
    U₃ * D_E = N_E * (u₁ - u₂) ^ 2 := by
  intro U₃ D_E N_E
  have h12 : (B * v₁ ^ 2) * (B * v₂ ^ 2) =
      (u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁) * (u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) := by
    rw [h₁, h₂]
  linear_combination -4 * (u₁ + u₂) * h12

private lemma edwards_montgomery_general_poly_v {R : Type*} [CommRing R]
    (B u₁ u₂ v₁ v₂ : R)
    (h₁ : B * v₁ ^ 2 = u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁)
    (h₂ : B * v₂ ^ 2 = u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) :
    let U₃ := u₁ * u₂ * (u₁ + u₂) + 2 * (B - 2) * u₁ * u₂ + (u₁ + u₂) - 2 * B * v₁ * v₂
    let V₃ := -(v₁ - v₂) * (U₃ - u₁ * (u₁ - u₂) ^ 2) - v₁ * (u₁ - u₂) ^ 3
    let num_x := B * (u₁ * v₂ * (u₁ + 1) * (u₂ - 1) + u₂ * v₁ * (u₁ - 1) * (u₂ + 1))
    let den_x := B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) + (B - 4) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)
    num_x * V₃ = U₃ * (u₁ - u₂) * den_x := by
  intro U₃ V₃ num_x den_x
  linear_combination
    (2 * B * u₁ * u₂ * v₁ * v₂ + 2 * B * u₁ * u₂ ^ 2 + 2 * B * u₁ * u₂ ^ 2 * v₁ * v₂ -
      4 * B * u₁ * u₂ ^ 2 * v₂ ^ 2 + 2 * B * u₁ * u₂ ^ 3 + 4 * B * u₁ ^ 2 * u₂ * v₂ ^ 2 -
      2 * B * u₁ ^ 2 * u₂ ^ 2 - 2 * B * u₁ ^ 2 * u₂ ^ 3 - 2 * B * u₂ * v₁ * v₂ -
      2 * B * u₂ ^ 2 * v₁ * v₂ + u₁ * u₂ - 4 * u₁ * u₂ ^ 2 - 2 * u₁ * u₂ ^ 3 +
      4 * u₁ * u₂ ^ 4 + u₁ * u₂ ^ 5 - u₁ ^ 2 * u₂ + 3 * u₁ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 3 -
      3 * u₁ ^ 2 * u₂ ^ 4 + u₂ ^ 2 + u₂ ^ 3 - u₂ ^ 4 - u₂ ^ 5) * h₁ +
    (-2 * B * u₁ * u₂ * v₁ * v₂ + 2 * B * u₁ * v₁ * v₂ - 2 * B * u₁ ^ 2 * u₂ -
      2 * B * u₁ ^ 2 * u₂ * v₁ * v₂ + 2 * B * u₁ ^ 2 * u₂ ^ 2 + 2 * B * u₁ ^ 2 * v₁ * v₂ -
      2 * B * u₁ ^ 3 * u₂ - 2 * B * u₁ ^ 3 * u₂ ^ 2 + 4 * B * u₁ ^ 4 * u₂ - u₁ * u₂ +
      u₁ * u₂ ^ 2 - u₁ ^ 2 + 4 * u₁ ^ 2 * u₂ - 7 * u₁ ^ 2 * u₂ ^ 2 - u₁ ^ 3 +
      6 * u₁ ^ 3 * u₂ + 7 * u₁ ^ 3 * u₂ ^ 2 + u₁ ^ 4 - 12 * u₁ ^ 4 * u₂ - u₁ ^ 4 * u₂ ^ 2 +
      u₁ ^ 5 + 3 * u₁ ^ 5 * u₂) * h₂

private lemma edwards_montgomery_double_poly_u {R : Type*} [CommRing R]
    (B u v : R) (h₁ : B * v ^ 2 = u ^ 3 + (B - 2) * u ^ 2 + u) :
    let U₃ := (u ^ 2 - 1) ^ 2
    let Dd := B * v ^ 2 * (4 * u) + u ^ 2 * (B * (u + 1) ^ 2 - (B - 4) * (u - 1) ^ 2)
    let Nd := B * v ^ 2 * (2 * (u ^ 2 + 1)) - u ^ 2 * (B * (u + 1) ^ 2 + (B - 4) * (u - 1) ^ 2)
    U₃ * Dd = 4 * B * v ^ 2 * Nd := by
  intro U₃ Dd Nd
  linear_combination (-8 * B * u ^ 2 * v ^ 2 - 8 * B * v ^ 2 - 4 * u + 8 * u ^ 3 - 4 * u ^ 5) * h₁

private lemma edwards_montgomery_double_poly_v {R : Type*} [CommRing R]
    (B u v : R) (h₁ : B * v ^ 2 = u ^ 3 + (B - 2) * u ^ 2 + u) :
    let U₃ := (u ^ 2 - 1) ^ 2
    let V₃ := -(3 * u ^ 2 + 2 * (B - 2) * u + 1) * (U₃ - 4 * B * v ^ 2 * u) - 8 * B ^ 2 * v ^ 4
    let num_x := 2 * B * u * v * (u ^ 2 - 1)
    let den_x := B * v ^ 2 * (u + 1) ^ 2 + (B - 4) * u ^ 2 * (u - 1) ^ 2
    num_x * V₃ = U₃ * (2 * B * v) * den_x := by
  intro U₃ V₃ num_x den_x
  linear_combination
    (-4 * B * u * v + 10 * B * u ^ 2 * v + 8 * B * u ^ 3 * v - 14 * B * u ^ 4 * v -
      4 * B * u ^ 5 * v + 6 * B * u ^ 6 * v - 2 * B * v +
      16 * B ^ 2 * u * v ^ 3 - 16 * B ^ 2 * u ^ 3 * v ^ 3) * h₁

private lemma edwards_montgomery_general_coords {F : Type*} [Field F]
    (B u₁ u₂ v₁ v₂ : F) (hB : B ≠ 0) (hu12 : u₁ ≠ u₂) (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0)
    (hu1p : u₁ + 1 ≠ 0) (hu2p : u₂ + 1 ≠ 0)
    (h₁ : B * v₁ ^ 2 = u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁)
    (h₂ : B * v₂ ^ 2 = u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) :
    let x₁ := u₁ / v₁
    let x₂ := u₂ / v₂
    let y₁ := (u₁ - 1) / (u₁ + 1)
    let y₂ := (u₂ - 1) / (u₂ + 1)
    let d := (B - 4) / B
    let lam := (v₁ - v₂) / (u₁ - u₂)
    let u₃ := B * lam ^ 2 - (B - 2) - u₁ - u₂
    let v₃ := -(lam * (u₃ - u₁) + v₁)
    let x₃ := (x₁ * y₂ + x₂ * y₁) / (1 + d * x₁ * x₂ * y₁ * y₂)
    let y₃ := (y₁ * y₂ - x₁ * x₂) / (1 - d * x₁ * x₂ * y₁ * y₂)
    (1 + d * x₁ * x₂ * y₁ * y₂ ≠ 0) → (1 - d * x₁ * x₂ * y₁ * y₂ ≠ 0) →
    (1 - y₃ ≠ 0) →
    u₃ = (1 + y₃) / (1 - y₃) ∧ x₃ * v₃ = u₃ := by
  intro x₁ x₂ y₁ y₂ d lam u₃ v₃ x₃ y₃ hden1 hden2 h1y3
  have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu12
  have hu3_eq : u₃ * (u₁ - u₂) ^ 2 =
      u₁ * u₂ * (u₁ + u₂) + 2 * (B - 2) * u₁ * u₂ + (u₁ + u₂) - 2 * B * v₁ * v₂ := by
    simp only [u₃, lam]
    field_simp [h12]
    linear_combination h₁ + h₂
  have hsc : B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hB hv1) hv2) hu1p) hu2p
  have h1 : u₃ = (1 + y₃) / (1 - y₃) := by
    rw [eq_div_iff h1y3]
    apply mul_right_cancel₀ hden2
    apply mul_right_cancel₀ hsc
    apply mul_right_cancel₀ (pow_ne_zero 2 h12)
    have hD : (1 - y₃) * (1 - d * x₁ * x₂ * y₁ * y₂) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        2 * B * v₁ * v₂ * (u₁ + u₂) +
          u₁ * u₂ * (2 * B * (u₁ + u₂) + 4 * (u₁ - 1) * (u₂ - 1)) := by
      simp only [y₃, x₁, x₂, y₁, y₂, d]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden2]
      field_simp [hB, hv1, hv2, hu1p, hu2p]
      ring
    have hN : (1 + y₃) * (1 - d * x₁ * x₂ * y₁ * y₂) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        2 * B * v₁ * v₂ * (u₁ * u₂ + 1) -
          u₁ * u₂ * (2 * B * (u₁ * u₂ + 1) - 4 * (u₁ - 1) * (u₂ - 1)) := by
      simp only [y₃, x₁, x₂, y₁, y₂, d]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hden2]
      field_simp [hB, hv1, hv2, hu1p, hu2p]
      ring
    have hL : u₃ * (1 - y₃) * (1 - d * x₁ * x₂ * y₁ * y₂) *
        (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) * (u₁ - u₂) ^ 2 =
        (u₃ * (u₁ - u₂) ^ 2) * ((1 - y₃) * (1 - d * x₁ * x₂ * y₁ * y₂) *
          (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1))) := by ring
    rw [hL, hD, hN, hu3_eq]
    exact edwards_montgomery_general_poly_u B u₁ u₂ v₁ v₂ h₁ h₂
  refine ⟨h1, ?_⟩
  have h2 : x₃ * v₃ = u₃ := by
    have hv3_eq : v₃ * (u₁ - u₂) ^ 3 =
        -(v₁ - v₂) * (u₃ * (u₁ - u₂) ^ 2 - u₁ * (u₁ - u₂) ^ 2) - v₁ * (u₁ - u₂) ^ 3 := by
      simp only [v₃, lam]
      field_simp [h12]
      ring
    have hnum_x : (x₁ * y₂ + x₂ * y₁) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        B * (u₁ * v₂ * (u₁ + 1) * (u₂ - 1) + u₂ * v₁ * (u₁ - 1) * (u₂ + 1)) := by
      simp only [x₁, x₂, y₁, y₂]; field_simp [hv1, hv2, hu1p, hu2p]
    have hden_x : (1 + d * x₁ * x₂ * y₁ * y₂) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1) + (B - 4) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1) := by
      simp only [x₁, x₂, y₁, y₂, d]; field_simp [hB, hv1, hv2, hu1p, hu2p]
    apply mul_right_cancel₀ (pow_ne_zero 3 h12)
    apply mul_right_cancel₀ hden1
    apply mul_right_cancel₀ hsc
    have hL : x₃ * v₃ * (u₁ - u₂) ^ 3 * (1 + d * x₁ * x₂ * y₁ * y₂) *
        (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        ((x₁ * y₂ + x₂ * y₁) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1))) *
          (v₃ * (u₁ - u₂) ^ 3) := by
      simp only [x₃]
      have : (x₁ * y₂ + x₂ * y₁) / (1 + d * x₁ * x₂ * y₁ * y₂) *
          (1 + d * x₁ * x₂ * y₁ * y₂) = x₁ * y₂ + x₂ * y₁ := div_mul_cancel₀ _ hden1
      calc (x₁ * y₂ + x₂ * y₁) / (1 + d * x₁ * x₂ * y₁ * y₂) * v₃ * (u₁ - u₂) ^ 3 *
            (1 + d * x₁ * x₂ * y₁ * y₂) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1))
          = ((x₁ * y₂ + x₂ * y₁) / (1 + d * x₁ * x₂ * y₁ * y₂) *
              (1 + d * x₁ * x₂ * y₁ * y₂)) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) *
              (v₃ * (u₁ - u₂) ^ 3) := by ring
        _ = _ := by rw [this]
    have hR : u₃ * (u₁ - u₂) ^ 3 * (1 + d * x₁ * x₂ * y₁ * y₂) *
        (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) =
        (u₃ * (u₁ - u₂) ^ 2) * (u₁ - u₂) *
          ((1 + d * x₁ * x₂ * y₁ * y₂) * (B * v₁ * v₂ * (u₁ + 1) * (u₂ + 1))) := by ring
    rw [hL, hR, hnum_x, hden_x, hv3_eq, hu3_eq]
    exact edwards_montgomery_general_poly_v B u₁ u₂ v₁ v₂ h₁ h₂
  exact h2

private lemma edwards_montgomery_double_coords {F : Type*} [Field F]
    (B u v : F) (hB : B ≠ 0) (h2 : (2 : F) ≠ 0) (hv : v ≠ 0) (hup : u + 1 ≠ 0)
    (h₁ : B * v ^ 2 = u ^ 3 + (B - 2) * u ^ 2 + u) :
    let x := u / v
    let y := (u - 1) / (u + 1)
    let d := (B - 4) / B
    let lam := (3 * u ^ 2 + 2 * (B - 2) * u + 1) / (2 * B * v)
    let u₃ := B * lam ^ 2 - (B - 2) - 2 * u
    let v₃ := -(lam * (u₃ - u) + v)
    let x₃ := (2 * x * y) / (1 + d * x * x * y * y)
    let y₃ := (y * y - x * x) / (1 - d * x * x * y * y)
    (1 + d * x * x * y * y ≠ 0) → (1 - d * x * x * y * y ≠ 0) →
    (1 - y₃ ≠ 0) →
    u₃ = (1 + y₃) / (1 - y₃) ∧ x₃ * v₃ = u₃ := by
  intro x y d lam u₃ v₃ x₃ y₃ hden1 hden2 h1y3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  have h2Bv : 2 * B * v ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB) hv
  have h4Bv2 : 4 * B * v ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h4 hB) (pow_ne_zero 2 hv)
  have hu3_eq : u₃ * (4 * B * v ^ 2) = (u ^ 2 - 1) ^ 2 := by
    have hlam2 : B * lam ^ 2 * (4 * B * v ^ 2) = (3 * u ^ 2 + 2 * (B - 2) * u + 1) ^ 2 := by
      simp only [lam]; field_simp [h2Bv, h4Bv2]; ring
    have hsub : u₃ * (4 * B * v ^ 2) =
        B * lam ^ 2 * (4 * B * v ^ 2) - (B - 2 + 2 * u) * (4 * B * v ^ 2) := by
      simp only [u₃]; ring
    rw [hsub, hlam2]
    linear_combination -4 * (B - 2 + 2 * u) * h₁
  have hsc : B * v ^ 2 * (u + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hv)) (pow_ne_zero 2 hup)
  have h1 : u₃ = (1 + y₃) / (1 - y₃) := by
    rw [eq_div_iff h1y3]
    apply mul_right_cancel₀ hden2
    apply mul_right_cancel₀ hsc
    apply mul_right_cancel₀ h4Bv2
    have hD : (1 - y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2) =
        B * v ^ 2 * (4 * u) + u ^ 2 * (B * (u + 1) ^ 2 - (B - 4) * (u - 1) ^ 2) := by
      simp only [y₃, x, y, d]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden2]
      field_simp [hB, hv, hup]
      ring
    have hN : (1 + y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2) =
        B * v ^ 2 * (2 * (u ^ 2 + 1)) - u ^ 2 * (B * (u + 1) ^ 2 + (B - 4) * (u - 1) ^ 2) := by
      simp only [y₃, x, y, d]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hden2]
      field_simp [hB, hv, hup]
      ring
    have hL : u₃ * (1 - y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2) *
        (4 * B * v ^ 2) =
        (u₃ * (4 * B * v ^ 2)) *
          ((1 - y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2)) := by ring
    have hR : (1 + y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2) *
        (4 * B * v ^ 2) =
        4 * B * v ^ 2 *
          ((1 + y₃) * (1 - d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2)) := by ring
    rw [hL, hR, hD, hN, hu3_eq]
    exact edwards_montgomery_double_poly_u B u v h₁
  refine ⟨h1, ?_⟩
  have h2' : x₃ * v₃ = u₃ := by
    have hv3_eq : v₃ * (8 * B ^ 2 * v ^ 3) =
        -(3 * u ^ 2 + 2 * (B - 2) * u + 1) * (u₃ * (4 * B * v ^ 2) - 4 * B * v ^ 2 * u) -
          8 * B ^ 2 * v ^ 4 := by
      simp only [v₃, lam]
      field_simp [h2Bv]
      ring
    have h8Bv3 : 8 * B ^ 2 * v ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hB)) (pow_ne_zero 3 hv)
    have hnum_x : (2 * x * y) * (B * v ^ 2 * (u + 1) ^ 2) = 2 * B * u * v * (u ^ 2 - 1) := by
      simp only [x, y]; field_simp [hv, hup]; ring
    have hden_x : (1 + d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2) =
        B * v ^ 2 * (u + 1) ^ 2 + (B - 4) * u ^ 2 * (u - 1) ^ 2 := by
      simp only [x, y, d]; field_simp [hB, hv, hup]
    apply mul_right_cancel₀ h8Bv3
    apply mul_right_cancel₀ hden1
    apply mul_right_cancel₀ hsc
    have hL : x₃ * v₃ * (8 * B ^ 2 * v ^ 3) * (1 + d * x * x * y * y) *
        (B * v ^ 2 * (u + 1) ^ 2) =
        ((2 * x * y) * (B * v ^ 2 * (u + 1) ^ 2)) * (v₃ * (8 * B ^ 2 * v ^ 3)) := by
      simp only [x₃]
      have : (2 * x * y) / (1 + d * x * x * y * y) * (1 + d * x * x * y * y) = 2 * x * y :=
        div_mul_cancel₀ _ hden1
      calc (2 * x * y) / (1 + d * x * x * y * y) * v₃ * (8 * B ^ 2 * v ^ 3) *
            (1 + d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2)
          = ((2 * x * y) / (1 + d * x * x * y * y) * (1 + d * x * x * y * y)) *
              (B * v ^ 2 * (u + 1) ^ 2) * (v₃ * (8 * B ^ 2 * v ^ 3)) := by ring
        _ = _ := by rw [this]
    have hR : u₃ * (8 * B ^ 2 * v ^ 3) * (1 + d * x * x * y * y) *
        (B * v ^ 2 * (u + 1) ^ 2) =
        (u₃ * (4 * B * v ^ 2)) * (2 * B * v) *
          ((1 + d * x * x * y * y) * (B * v ^ 2 * (u + 1) ^ 2)) := by ring
    rw [hL, hR, hnum_x, hden_x, hv3_eq, hu3_eq]
    exact edwards_montgomery_double_poly_v B u v h₁
  exact h2'

private lemma edwardsToW_add_negOne_left {F : Type*} [Field F] [DecidableEq F]
    (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) (P Q : E.Point)
    (hPm1 : P.y = -1) (hQ1 : Q.y ≠ 1) (hQm1 : Q.y ≠ -1) :
    edwardsToW E h2 (E.add hd P Q) = edwardsToW E h2 P + edwardsToW E h2 Q := by
  have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hQx : Q.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E Q).mp hx0).elim hQ1 hQm1
  have hPQ := edwards_add_negOne_left E hd P Q hPm1
  have hPQx : (E.add hd P Q).x ≠ 0 := by rw [hPQ.1]; exact neg_ne_zero.mpr hQx
  rw [edwardsToW_general E h2 (E.add hd P Q) hPQx, edwardsToW_negOne E h2 P hPm1,
    edwardsToW_general E h2 Q hQx]
  have h1Q : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
  have h1pQ : 1 + Q.y ≠ 0 := fun h ↦ hQm1 (eq_neg_of_add_eq_zero_right h)
  have hXne : (0 : F) ≠ (1 - E.d) / 4 * ((1 + Q.y) / (1 - Q.y)) :=
    Ne.symm (mul_ne_zero (div_ne_zero h1d h4) (div_ne_zero h1pQ h1Q))
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hXne]
  have heqQ : Q.x ^ 2 + Q.y ^ 2 = 1 + E.d * Q.x ^ 2 * Q.y ^ 2 := Q.eq
  have hsl : (edwardsWeierstrass E).toAffine.slope 0 ((1 - E.d) / 4 * ((1 + Q.y) / (1 - Q.y)))
      0 ((1 - E.d) / 4 * ((1 + Q.y) / ((1 - Q.y) * Q.x))) = Q.x⁻¹ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hXne]
    field_simp [h1d, h4, h1Q, h1pQ, hQx]
    ring
  have hXeq : (1 - E.d) / 4 * ((1 + -Q.y) / (1 - -Q.y)) =
      (edwardsWeierstrass E).toAffine.addX 0 ((1 - E.d) / 4 * ((1 + Q.y) / (1 - Q.y))) Q.x⁻¹ := by
    simp only [WeierstrassCurve.Affine.addX, edwardsWeierstrass]
    have hden : 4 * (1 - Q.y) * (1 + Q.y) * Q.x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h1Q) h1pQ) (pow_ne_zero 2 hQx)
    apply mul_right_cancel₀ hden
    have hL : (1 - E.d) / 4 * ((1 + -Q.y) / (1 - -Q.y)) *
        (4 * (1 - Q.y) * (1 + Q.y) * Q.x ^ 2) =
        (1 - E.d) * (1 - Q.y) ^ 2 * Q.x ^ 2 := by
      have h1pQ' : 1 - -Q.y ≠ 0 := by simpa [sub_neg_eq_add] using h1pQ
      field_simp [h4, h1pQ']; ring
    have hR : (Q.x⁻¹ ^ 2 + 0 * Q.x⁻¹ - (1 + E.d) / 2 - 0 -
        (1 - E.d) / 4 * ((1 + Q.y) / (1 - Q.y))) *
        (4 * (1 - Q.y) * (1 + Q.y) * Q.x ^ 2) =
        4 * (1 - Q.y ^ 2) - 2 * (1 + E.d) * (1 - Q.y ^ 2) * Q.x ^ 2 -
          (1 - E.d) * (1 + Q.y) ^ 2 * Q.x ^ 2 := by
      field_simp [h2, h4, h1Q, hQx]; ring
    rw [hL, hR]
    linear_combination 4 * heqQ
  congr 1
  · rw [hsl, hPQ.2]; exact hXeq
  · rw [hsl, hPQ.1, hPQ.2]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY]
    rw [← hXeq]
    simp only [edwardsWeierstrass]
    have h1pQ' : 1 - -Q.y ≠ 0 := by simpa [sub_neg_eq_add] using h1pQ
    field_simp [h4, h1pQ', hQx]
    ring

private lemma edwardsToW_add {F : Type*} [Field F] [DecidableEq F]
    (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) (P Q : E.Point) :
    edwardsToW E h2 (E.add hd P Q) = edwardsToW E h2 P + edwardsToW E h2 Q := by
  let W := (edwardsWeierstrass E).toAffine
  have h1d : 1 - E.d ≠ 0 := E.one_sub_d_ne_zero
  have h4 : (4 : F) ≠ 0 := four_ne_zero h2
  have h16 : (16 : F) ≠ 0 := sixteen_ne_zero h2
  have hnegY : ∀ x y : F, W.negY x y = -y := by
    intro x y; simp [W, WeierstrassCurve.Affine.negY, edwardsWeierstrass]
  -- Case 1: P = 0 or Q = 0
  by_cases hP1 : P.y = 1
  · have hP0 : P = E.zero := (edwards_y_eq_one_iff E P).mp hP1
    rw [hP0, E.zero_add, edwardsToW_zero, zero_add]
  by_cases hQ1 : Q.y = 1
  · have hQ0 : Q = E.zero := (edwards_y_eq_one_iff E Q).mp hQ1
    rw [hQ0, E.add_zero, edwardsToW_zero, add_zero]
  -- Case 2: Q = -P
  by_cases hneg : Q = E.neg P
  · rw [hneg, E.add_comm, E.neg_add_cancel, edwardsToW_zero, edwardsToW_neg, add_neg_cancel]
  -- Case 3: P = (0, -1)
  by_cases hPm1 : P.y = -1
  · have hQm1 : Q.y ≠ -1 := by
      intro hQm1; apply hneg
      have hPx := ((edwards_y_eq_neg_one_iff E P).mp hPm1).1
      have hQx := ((edwards_y_eq_neg_one_iff E Q).mp hQm1).1
      ext <;> simp [hPx, hQx, hPm1, hQm1]
    exact edwardsToW_add_negOne_left E h2 hd P Q hPm1 hQ1 hQm1
  -- Case 4: Q = (0, -1)
  by_cases hQm1 : Q.y = -1
  · rw [E.add_comm, add_comm]
    exact edwardsToW_add_negOne_left E h2 hd Q P hQm1 hP1 hPm1
  -- Remaining cases: P.x ≠ 0 and Q.x ≠ 0
  have hPx : P.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E P).mp hx0).elim hP1 hPm1
  have hQx : Q.x ≠ 0 := fun hx0 ↦ ((edwards_x_eq_zero_iff E Q).mp hx0).elim hQ1 hQm1
  have h1P : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
  have h1pP : 1 + P.y ≠ 0 := fun h ↦ hPm1 (eq_neg_of_add_eq_zero_right h)
  have h1Q : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
  have h1pQ : 1 + Q.y ≠ 0 := fun h ↦ hQm1 (eq_neg_of_add_eq_zero_right h)
  have hPQnotZero : (E.add hd P Q).y ≠ 1 := fun h1 ↦
    hneg ((edwards_add_eq_zero_iff E h2 hd P Q).mp ((edwards_y_eq_one_iff E _).mp h1))
  have h1PQ : 1 - (E.add hd P Q).y ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQnotZero)
  have hden := E.denom_ne_zero hd P Q
  set B : F := 4 / (1 - E.d)
  have hB : B ≠ 0 := div_ne_zero h4 h1d
  set u₁ : F := (1 + P.y) / (1 - P.y)
  set v₁ : F := (1 + P.y) / ((1 - P.y) * P.x)
  set u₂ : F := (1 + Q.y) / (1 - Q.y)
  set v₂ : F := (1 + Q.y) / ((1 - Q.y) * Q.x)
  have hv1 : v₁ ≠ 0 := div_ne_zero h1pP (mul_ne_zero h1P hPx)
  have hv2 : v₂ ≠ 0 := div_ne_zero h1pQ (mul_ne_zero h1Q hQx)
  have hu1p : u₁ + 1 ≠ 0 := by
    have : u₁ + 1 = 2 / (1 - P.y) := by simp only [u₁]; field_simp [h1P]; ring
    rw [this]; exact div_ne_zero h2 h1P
  have hu2p : u₂ + 1 ≠ 0 := by
    have : u₂ + 1 = 2 / (1 - Q.y) := by simp only [u₂]; field_simp [h1Q]; ring
    rw [this]; exact div_ne_zero h2 h1Q
  have hPx_eq : P.x = u₁ / v₁ := by simp only [u₁, v₁]; field_simp [h1P, h1pP, hPx]
  have hPy_eq : P.y = (u₁ - 1) / (u₁ + 1) := by
    have hnum : u₁ - 1 = 2 * P.y / (1 - P.y) := by simp only [u₁]; field_simp [h1P]; ring
    have hden' : u₁ + 1 = 2 / (1 - P.y) := by simp only [u₁]; field_simp [h1P]; ring
    rw [hnum, hden']; field_simp [h1P, h2]
  have hQx_eq : Q.x = u₂ / v₂ := by simp only [u₂, v₂]; field_simp [h1Q, h1pQ, hQx]
  have hQy_eq : Q.y = (u₂ - 1) / (u₂ + 1) := by
    have hnum : u₂ - 1 = 2 * Q.y / (1 - Q.y) := by simp only [u₂]; field_simp [h1Q]; ring
    have hden' : u₂ + 1 = 2 / (1 - Q.y) := by simp only [u₂]; field_simp [h1Q]; ring
    rw [hnum, hden']; field_simp [h1Q, h2]
  have hd_eq : E.d = (B - 4) / B := by simp only [B]; field_simp [h1d, h4]; ring
  have hM1 : B * v₁ ^ 2 = u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁ := by
    have heqP : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1d (pow_ne_zero 3 h1P)) (pow_ne_zero 2 hPx))
    have hL : B * v₁ ^ 2 * (1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2 =
        4 * (1 + P.y) ^ 2 * (1 - P.y) := by
      simp only [B, v₁]; field_simp [h1d, h1P, hPx]
    have hR : (u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁) * (1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2 =
        4 * (1 + P.y) * P.x ^ 2 * (1 - E.d * P.y ^ 2) := by
      simp only [B, u₁]; field_simp [h1d, h1P]; ring
    have hL' : B * v₁ ^ 2 * ((1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2) =
        B * v₁ ^ 2 * (1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2 := by ring
    have hR' : (u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁) * ((1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2) =
        (u₁ ^ 3 + (B - 2) * u₁ ^ 2 + u₁) * (1 - E.d) * (1 - P.y) ^ 3 * P.x ^ 2 := by ring
    rw [hL', hR', hL, hR]
    linear_combination -4 * (1 + P.y) * heqP
  have hM2 : B * v₂ ^ 2 = u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂ := by
    have heqQ : Q.x ^ 2 + Q.y ^ 2 = 1 + E.d * Q.x ^ 2 * Q.y ^ 2 := Q.eq
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1d (pow_ne_zero 3 h1Q)) (pow_ne_zero 2 hQx))
    have hL : B * v₂ ^ 2 * (1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2 =
        4 * (1 + Q.y) ^ 2 * (1 - Q.y) := by
      simp only [B, v₂]; field_simp [h1d, h1Q, hQx]
    have hR : (u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) * (1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2 =
        4 * (1 + Q.y) * Q.x ^ 2 * (1 - E.d * Q.y ^ 2) := by
      simp only [B, u₂]; field_simp [h1d, h1Q]; ring
    have hL' : B * v₂ ^ 2 * ((1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2) =
        B * v₂ ^ 2 * (1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2 := by ring
    have hR' : (u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) * ((1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2) =
        (u₂ ^ 3 + (B - 2) * u₂ ^ 2 + u₂) * (1 - E.d) * (1 - Q.y) ^ 3 * Q.x ^ 2 := by ring
    rw [hL', hR', hL, hR]
    linear_combination -4 * (1 + Q.y) * heqQ
  -- Case 5: P = Q (doubling)
  by_cases hPQeq : P = Q
  · subst hPQeq
    rw [edwardsToW_general E h2 P hPx]
    have hYne : (1 - E.d) / 4 * v₁ ≠ W.negY ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * v₁) := by
      rw [hnegY]
      intro h
      have h0 : 2 * ((1 - E.d) / 4 * v₁) = 0 := by linear_combination h
      exact mul_ne_zero (div_ne_zero h1d h4) hv1 ((mul_eq_zero.mp h0).resolve_left h2)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hYne]
    by_cases hPy0 : P.y = 0
    · have heqP : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
      have hPx2 : P.x ^ 2 = 1 := by rw [hPy0] at heqP; linear_combination heqP
      have h2Py : (E.add hd P P).y = -1 := by
        simp only [EdwardsCurve.add_y, hPy0]
        field_simp
        linear_combination -hPx2
      rw [edwardsToW_negOne E h2 (E.add hd P P) h2Py]
      have hu1_1 : u₁ = 1 := by simp only [u₁, hPy0]; simp
      have hv1_x : v₁ = P.x⁻¹ := by simp only [v₁, hPy0]; simp
      have hsl : W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁)
          ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₁) = P.x := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne]
        simp only [W, WeierstrassCurve.Affine.negY, edwardsWeierstrass, hu1_1, hv1_x]
        have hden0 : (1 - E.d) / (2 * P.x) ≠ 0 := div_ne_zero h1d (mul_ne_zero h2 hPx)
        rw [show (1 - E.d) / 4 * P.x⁻¹ - (-((1 - E.d) / 4 * P.x⁻¹) - 0 * ((1 - E.d) / 4 * 1) - 0) =
            (1 - E.d) / (2 * P.x) by field_simp [h2, h4, hPx]; ring]
        rw [div_eq_iff hden0]
        field_simp [h2, h4, h16, hPx]
        ring
      have hX0 : W.addX ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁) P.x = 0 := by
        simp only [WeierstrassCurve.Affine.addX, W, edwardsWeierstrass, hu1_1]
        have hlin : P.x ^ 2 + 0 * P.x - (1 + E.d) / 2 - (1 - E.d) / 4 * 1 - (1 - E.d) / 4 * 1 =
            P.x ^ 2 - 1 := by field_simp [h2, h4]; ring
        rw [hlin, hPx2, sub_self]
      congr 1
      · rw [hsl]; exact hX0.symm
      · rw [hsl]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY]
        rw [hX0, hu1_1, hv1_x]
        have hlin : -(P.x * (0 - (1 - E.d) / 4 * 1) + (1 - E.d) / 4 * P.x⁻¹) =
            (1 - E.d) / (4 * P.x) * (P.x ^ 2 - 1) := by
          field_simp [h4, hPx]; ring
        rw [hlin, hPx2, sub_self, mul_zero]
    · have h2Px : (E.add hd P P).x ≠ 0 := by
        simp only [EdwardsCurve.add_x]
        refine div_ne_zero ?_ hden.1
        rw [show P.x * P.y + P.x * P.y = 2 * P.x * P.y by ring]
        exact mul_ne_zero (mul_ne_zero h2 hPx) hPy0
      rw [edwardsToW_general E h2 (E.add hd P P) h2Px]
      have hcoords := edwards_montgomery_double_coords B u₁ v₁ hB h2 hv1 hu1p hM1
        (by rw [← hPx_eq, ← hPy_eq, ← hd_eq]; exact hden.1)
        (by rw [← hPx_eq, ← hPy_eq, ← hd_eq]; exact hden.2)
        (by
          have hy2 : (E.add hd P P).y =
              (P.y * P.y - P.x * P.x) / (1 - E.d * P.x * P.x * P.y * P.y) :=
            EdwardsCurve.add_y E hd P P
          rw [← hPx_eq, ← hPy_eq, ← hd_eq, ← hy2]
          exact h1PQ)
      have hsl : W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁)
          ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₁) =
          (3 * u₁ ^ 2 + 2 * (B - 2) * u₁ + 1) / (2 * B * v₁) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne]
        simp only [W, WeierstrassCurve.Affine.negY, edwardsWeierstrass, B]
        have hden0 : (1 - E.d) / 2 * v₁ ≠ 0 := mul_ne_zero (div_ne_zero h1d h2) hv1
        rw [show (1 - E.d) / 4 * v₁ - (-((1 - E.d) / 4 * v₁) - 0 * ((1 - E.d) / 4 * u₁) - 0) =
            (1 - E.d) / 2 * v₁ by field_simp [h2, h4]; ring]
        field_simp [h1d, h2, h4, h16, hv1, hden0]
        ring
      have hX_eq : W.addX ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁)
          (W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁)
            ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₁)) =
          (1 - E.d) / 4 * (B * ((3 * u₁ ^ 2 + 2 * (B - 2) * u₁ + 1) / (2 * B * v₁)) ^ 2 -
            (B - 2) - 2 * u₁) := by
        rw [hsl]
        simp only [WeierstrassCurve.Affine.addX, W, edwardsWeierstrass, B]
        field_simp [h1d, h2, h4, hv1]
        ring
      have hY_eq : W.addY ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * v₁)
          (W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₁)
            ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₁)) =
          (1 - E.d) / 4 * (-(((3 * u₁ ^ 2 + 2 * (B - 2) * u₁ + 1) / (2 * B * v₁)) *
            ((B * ((3 * u₁ ^ 2 + 2 * (B - 2) * u₁ + 1) / (2 * B * v₁)) ^ 2 - (B - 2) - 2 * u₁) -
              u₁) + v₁)) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY]
        rw [hX_eq, hsl]
        ring
      have h1' := hcoords.1
      have h2' := hcoords.2
      rw [← hPx_eq, ← hPy_eq, ← hd_eq] at h1' h2'
      have hy2 : (P.y * P.y - P.x * P.x) / (1 - E.d * P.x * P.x * P.y * P.y) =
          (E.add hd P P).y := (EdwardsCurve.add_y E hd P P).symm
      rw [hy2] at h1'
      congr 1
      · rw [hX_eq]; congr 1; exact h1'.symm
      · rw [hY_eq]; congr 1
        have hx3_eq : (E.add hd P P).x =
            2 * P.x * P.y / (1 + E.d * P.x * P.x * P.y * P.y) := by
          simp only [EdwardsCurve.add_x]; ring
        rw [← hx3_eq] at h2'
        rw [div_mul_eq_div_div, div_eq_iff h2Px, ← h1']
        linear_combination -h2'
  -- Case 6: P ≠ Q and Q ≠ -P, so u₁ ≠ u₂
  · have hu12 : u₁ ≠ u₂ := by
      intro hu
      have hy : P.y = Q.y := by rw [hPy_eq, hQy_eq, hu]
      have heqP : P.x ^ 2 + P.y ^ 2 = 1 + E.d * P.x ^ 2 * P.y ^ 2 := P.eq
      have heqQ : Q.x ^ 2 + Q.y ^ 2 = 1 + E.d * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      have hsq : (1 - E.d * P.y ^ 2) * (P.x - Q.x) * (P.x + Q.x) = 0 := by
        rw [← hy] at heqQ
        linear_combination heqP - heqQ
      have hnz := edwards_one_sub_d_mul_sq_ne_zero E hd P.y
      rcases mul_eq_zero.mp hsq with hA | hsum
      · exact hPQeq (by
          ext
          · exact sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hnz)
          · exact hy)
      · exact hneg (by
          ext
          · rw [EdwardsCurve.neg_x]; exact eq_neg_of_add_eq_zero_right hsum
          · rw [EdwardsCurve.neg_y]; exact hy.symm)
    have hXne : (1 - E.d) / 4 * u₁ ≠ (1 - E.d) / 4 * u₂ :=
      fun h ↦ hu12 (mul_left_cancel₀ (div_ne_zero h1d h4) h)
    rw [edwardsToW_general E h2 P hPx, edwardsToW_general E h2 Q hQx,
      WeierstrassCurve.Affine.Point.add_of_X_ne hXne]
    have hcoords := edwards_montgomery_general_coords B u₁ u₂ v₁ v₂ hB hu12 hv1 hv2 hu1p hu2p
      hM1 hM2
      (by rw [← hPx_eq, ← hPy_eq, ← hQx_eq, ← hQy_eq, ← hd_eq]; exact hden.1)
      (by rw [← hPx_eq, ← hPy_eq, ← hQx_eq, ← hQy_eq, ← hd_eq]; exact hden.2)
      (by
        have hy3 : (E.add hd P Q).y =
            (P.y * Q.y - P.x * Q.x) / (1 - E.d * P.x * Q.x * P.y * Q.y) :=
          EdwardsCurve.add_y E hd P Q
        rw [← hPx_eq, ← hPy_eq, ← hQx_eq, ← hQy_eq, ← hd_eq, ← hy3]
        exact h1PQ)
    have hsl : W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₂)
        ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₂) = (v₁ - v₂) / (u₁ - u₂) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hXne]
      have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu12
      field_simp [h1d, h4, h12]
    have hX_eq : W.addX ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₂)
        (W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₂)
          ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₂)) =
        (1 - E.d) / 4 * (B * ((v₁ - v₂) / (u₁ - u₂)) ^ 2 - (B - 2) - u₁ - u₂) := by
      rw [hsl]
      have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu12
      simp only [WeierstrassCurve.Affine.addX, W, edwardsWeierstrass, B]
      field_simp [h1d, h2, h4, h12]
      ring
    have hY_eq : W.addY ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₂) ((1 - E.d) / 4 * v₁)
        (W.slope ((1 - E.d) / 4 * u₁) ((1 - E.d) / 4 * u₂)
          ((1 - E.d) / 4 * v₁) ((1 - E.d) / 4 * v₂)) =
        (1 - E.d) / 4 * (-(((v₁ - v₂) / (u₁ - u₂)) *
          ((B * ((v₁ - v₂) / (u₁ - u₂)) ^ 2 - (B - 2) - u₁ - u₂) - u₁) + v₁)) := by
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY]
      rw [hX_eq, hsl]
      ring
    have h1' := hcoords.1
    have h2' := hcoords.2
    rw [← hPx_eq, ← hPy_eq, ← hQx_eq, ← hQy_eq, ← hd_eq] at h1' h2'
    have hy3 : (P.y * Q.y - P.x * Q.x) / (1 - E.d * P.x * Q.x * P.y * Q.y) =
        (E.add hd P Q).y := (EdwardsCurve.add_y E hd P Q).symm
    have hx3 : (P.x * Q.y + Q.x * P.y) / (1 + E.d * P.x * Q.x * P.y * Q.y) =
        (E.add hd P Q).x := (EdwardsCurve.add_x E hd P Q).symm
    rw [hy3] at h1'
    rw [hx3] at h2'
    by_cases hPQx : (E.add hd P Q).x = 0
    · have hPQy : (E.add hd P Q).y = -1 :=
        edwards_add_eq_negOne_of_x_eq_zero E h2 hd P Q hneg hPQx
      rw [edwardsToW_negOne E h2 (E.add hd P Q) hPQy]
      have hu3_0 : B * ((v₁ - v₂) / (u₁ - u₂)) ^ 2 - (B - 2) - u₁ - u₂ = 0 := by
        rw [h1', hPQy]; simp
      have hv3_0 : -(((v₁ - v₂) / (u₁ - u₂)) *
          ((B * ((v₁ - v₂) / (u₁ - u₂)) ^ 2 - (B - 2) - u₁ - u₂) - u₁) + v₁) = 0 := by
        rw [hu3_0]
        have hx3' : P.x * Q.y + Q.x * P.y = 0 := by
          simp only [EdwardsCurve.add_x, div_eq_zero_iff] at hPQx
          exact hPQx.resolve_right hden.1
        have hQy_neg : Q.y = -P.y := by
          rcases edwards_y_eq_or_neg_of_x_add_zero E hd P Q hx3' with hy | hny
          · exfalso; exact hu12 (by simp only [u₁, u₂, hy])
          · linear_combination hny
        have hQx_eq_Px : Q.x = P.x := by
          by_cases hPy0 : P.y = 0
          · exfalso
            have hQy0 : Q.y = 0 := by rw [hQy_neg, hPy0, neg_zero]
            exact hu12 (by simp only [u₁, u₂, hPy0, hQy0])
          · rw [hQy_neg] at hx3'
            have : P.y * (Q.x - P.x) = 0 := by linear_combination hx3'
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hPy0)
        have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu12
        have hmul : v₁ * u₂ = v₂ * u₁ := by
          simp only [u₁, u₂, v₁, v₂, hQx_eq_Px, hQy_neg]
          have h1pP' : 1 - -P.y ≠ 0 := by simpa [sub_neg_eq_add] using h1pP
          field_simp [h1P, h1pP', hPx]
        field_simp [h12]
        linear_combination hmul
      congr 1
      · rw [hX_eq, hu3_0, mul_zero]
      · rw [hY_eq, hv3_0, mul_zero]
    · rw [edwardsToW_general E h2 (E.add hd P Q) hPQx]
      congr 1
      · rw [hX_eq]; congr 1; exact h1'.symm
      · rw [hY_eq]; congr 1
        rw [div_mul_eq_div_div, div_eq_iff hPQx, ← h1']
        linear_combination -h2'

private lemma edwards_add_assoc_of_two_eq_zero {F : Type*} [Field F] (E : EdwardsCurve F)
    (h2 : (2 : F) = 0) (hd : ¬ IsSquare E.d) (P Q R : E.Point) :
    E.add hd (E.add hd P Q) R = E.add hd P (E.add hd Q R) := by
  have hchar : ∀ A : E.Point, A = E.zero ∨ A = E.order4Point := by
    intro A
    have hxy := E.mul_xy_eq_zero_of_two_eq_zero h2 hd A
    have heq : A.x ^ 2 + A.y ^ 2 = 1 + E.d * A.x ^ 2 * A.y ^ 2 := A.eq
    rcases mul_eq_zero.mp hxy with hx | hy
    · left
      rw [hx] at heq
      have hy1 : (A.y - 1) ^ 2 = 0 := by linear_combination heq + (1 - A.y) * h2
      ext <;> simp [hx, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy1)]
    · right
      rw [hy] at heq
      have hx1 : (A.x - 1) ^ 2 = 0 := by linear_combination heq + (1 - A.x) * h2
      ext <;> simp [hy, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx1)]
  have h44 : E.add hd E.order4Point E.order4Point = E.zero := by
    ext
    · simp only [EdwardsCurve.add_x, EdwardsCurve.order4Point_x, EdwardsCurve.order4Point_y,
        EdwardsCurve.zero_x]
      ring
    · simp only [EdwardsCurve.add_y, EdwardsCurve.order4Point_x, EdwardsCurve.order4Point_y,
        EdwardsCurve.zero_y]
      have hneg1 : (-1 : F) = 1 := by linear_combination -h2
      simp [hneg1]
  rcases hchar P with rfl | rfl <;> rcases hchar Q with rfl | rfl <;> rcases hchar R with rfl | rfl
  all_goals simp [E.zero_add, E.add_zero, h44]

private lemma edwards_add_assoc {F : Type*} [Field F] (E : EdwardsCurve F)
    (hd : ¬ IsSquare E.d) (P Q R : E.Point) :
    E.add hd (E.add hd P Q) R = E.add hd P (E.add hd Q R) := by
  classical
  by_cases h2 : (2 : F) = 0
  · exact edwards_add_assoc_of_two_eq_zero E h2 hd P Q R
  · apply edwardsToW_injective E h2
    simp only [edwardsToW_add E h2 hd, add_assoc]

/-- Associativity of the unified twisted Edwards addition law over any field `F` whenever
`IsSquare E.a` and `¬ IsSquare E.d`. -/
protected theorem add_assoc {F : Type*} [Field F] (E : TwistedEdwardsCurve F)
    (ha : IsSquare E.a) (hd : ¬ IsSquare E.d) (P Q R : E.Point) :
    E.add ha hd (E.add ha hd P Q) R = E.add ha hd P (E.add ha hd Q R) := by
  rcases ha with ⟨u, hu⟩
  apply (E.scaleEquiv hu).injective
  simp only [scaleEquiv_add E hu hd]
  exact edwards_add_assoc E.toEdwardsCurve (E.not_isSquare_toEdwardsCurve_d ⟨u, hu⟩ hd) _ _ _

end Associativity

end TwistedEdwardsCurve

/-- A complete twisted Edwards curve over a field `F`, carrying witnesses `IsSquare a` and
`¬ IsSquare d` so that its affine points form a canonical `AddCommGroup`. -/
structure CompleteTwistedEdwards (F : Type*) [Field F] extends TwistedEdwardsCurve F where
  /-- Completeness condition: `a` is a square in `F`. -/
  isSquare_a : IsSquare a
  /-- Completeness condition: `d` is not a square in `F`. -/
  not_isSquare_d : ¬ IsSquare d

namespace CompleteTwistedEdwards

variable {F : Type*} [Field F] (E : CompleteTwistedEdwards F)

/-- Affine points on a complete twisted Edwards curve `E`. -/
@[ext]
structure Point where
  /-- The underlying `TwistedEdwardsCurve.Point`. -/
  val : E.toTwistedEdwardsCurve.Point
  deriving DecidableEq

instance instZeroPoint : Zero E.Point := ⟨⟨E.toTwistedEdwardsCurve.zero⟩⟩
instance instAddPoint : Add E.Point :=
  ⟨fun P Q ↦ ⟨E.toTwistedEdwardsCurve.add E.isSquare_a E.not_isSquare_d P.val Q.val⟩⟩
instance instNegPoint : Neg E.Point := ⟨fun P ↦ ⟨E.toTwistedEdwardsCurve.neg P.val⟩⟩

/-- Full `AddCommGroup` structure on `E.Point` via the unified twisted Edwards addition law
(`main.tex:93-95`). -/
instance instAddCommGroupPoint : AddCommGroup E.Point where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  zero_add P := congrArg Point.mk
    (E.toTwistedEdwardsCurve.zero_add E.isSquare_a E.not_isSquare_d P.val)
  add_zero P := congrArg Point.mk
    (E.toTwistedEdwardsCurve.add_zero E.isSquare_a E.not_isSquare_d P.val)
  add_assoc P Q R := congrArg Point.mk
    (E.toTwistedEdwardsCurve.add_assoc E.isSquare_a E.not_isSquare_d P.val Q.val R.val)
  add_comm P Q := congrArg Point.mk
    (E.toTwistedEdwardsCurve.add_comm E.isSquare_a E.not_isSquare_d P.val Q.val)
  neg_add_cancel P := congrArg Point.mk
    (E.toTwistedEdwardsCurve.neg_add_cancel E.isSquare_a E.not_isSquare_d P.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

@[simp] theorem zero_x : (0 : E.Point).val.x = 0 := by rfl
@[simp] theorem zero_y : (0 : E.Point).val.y = 1 := by rfl
@[simp] theorem neg_x (P : E.Point) : (-P).val.x = -P.val.x := by rfl
@[simp] theorem neg_y (P : E.Point) : (-P).val.y = P.val.y := by rfl

@[simp] theorem add_x (P Q : E.Point) :
    (P + Q).val.x = (P.val.x * Q.val.y + P.val.y * Q.val.x) /
      (1 + E.d * P.val.x * Q.val.x * P.val.y * Q.val.y) := by rfl

@[simp] theorem add_y (P Q : E.Point) :
    (P + Q).val.y = (P.val.y * Q.val.y - E.a * P.val.x * Q.val.x) /
      (1 - E.d * P.val.x * Q.val.x * P.val.y * Q.val.y) := by rfl

end CompleteTwistedEdwards

end Papers.arxiv_2308_15009
