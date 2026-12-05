module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Toric.PlanarFan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for LDP Polygons and Minimal Cone Sails (`arXiv:2309.02339`)

This module defines the fundamental mathematical objects and lattice-to-Euclidean conversions used
across the formalization of Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`):

1. **Lattice, rational, and Euclidean 2-vector conversions**:
   - `intToRatVec`, `ratDot`, `ratTriangleNvol`, `ratToRealVec`, `toEuclid`, `euclidDot`.
   - Compatibility with `AlgebraicGeometry.intToEuclidean 2`, `inner ℝ`, and
     `EuclideanGeometry.stdPlaneOrientation.areaForm`.
2. **Minimal Hirzebruch--Jung cone sail (`ConeSail`)**:
   - `ConeSail u₁ u₂`: ordered boundary lattice points `pts 0 = u₂, ..., pts k = u₁` of the sail
     of a positively oriented 2-dimensional primitive cone `cone(u₁, u₂)` with unimodular
     consecutive sectors and convexity toward the origin.
3. **Log del Pezzo polygon (`LdpPoly`)**:
   - `LdpPoly`: strictly convex lattice polygon `Δ = conv(r_0, ..., r_{c-1})` in `ℝ²` containing
     `0` in its interior whose vertices `r_i ∈ ℤ²` are primitive and ordered strictly
     counterclockwise around `0` (Definition `defldp`).

## Main declarations

- `Papers.arxiv_2309_02339.intToRatVec`, `Papers.arxiv_2309_02339.ratDot`,
  `Papers.arxiv_2309_02339.ratTriangleNvol`.
- `Papers.arxiv_2309_02339.ratToRealVec`, `Papers.arxiv_2309_02339.toEuclid`,
  `Papers.arxiv_2309_02339.euclidDot`.
- `Papers.arxiv_2309_02339.ConeSail`, `Papers.arxiv_2309_02339.ConeSail.ext`,
  `Papers.arxiv_2309_02339.ConeSail.ofUnimodular`.
- `Papers.arxiv_2309_02339.LdpPoly`, `Papers.arxiv_2309_02339.LdpPoly.ext`.

## Source correspondence

- `main.tex`:
  - Section 2.1: `LdpPoly`.
  - Section 3: `ConeSail`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti.Toric
open scoped EuclideanGeometry

namespace Papers.arxiv_2309_02339

/-! ### 1. Rational and Euclidean 2-vector conversions -/

section VectorConversions

/-- Coordinatewise cast `ℤ² → ℚ²`. -/
def intToRatVec (u : Fin 2 → ℤ) : Fin 2 → ℚ := fun k ↦ (u k : ℚ)

@[simp, grind =] theorem intToRatVec_apply (u : Fin 2 → ℤ) (k : Fin 2) :
    intToRatVec u k = (u k : ℚ) := rfl

/-- Coordinatewise cast of `u + v` to `ℚ²`. -/
theorem intToRatVec_add (u v : Fin 2 → ℤ) :
    intToRatVec (u + v) = intToRatVec u + intToRatVec v := by
  ext k; simp

/-- Coordinatewise cast of scalar multiple `c • u` to `ℚ²`. -/
theorem intToRatVec_zsmul (c : ℤ) (u : Fin 2 → ℤ) :
    intToRatVec (c • u) = (c : ℚ) • intToRatVec u := by
  ext k; simp

/-- Rational pairing `⟨m, u⟩ = m 0 * u 0 + m 1 * u 1`. -/
def ratDot (m u : Fin 2 → ℚ) : ℚ := m 0 * u 0 + m 1 * u 1

@[simp, grind =] theorem ratDot_apply (m u : Fin 2 → ℚ) :
    ratDot m u = m 0 * u 0 + m 1 * u 1 := rfl

/-- Normalized volume `2! · area(conv(a, b, c)) = |det(b - a, c - a)|` of a rational triangle. -/
def ratTriangleNvol (a b c : Fin 2 → ℚ) : ℚ :=
  |finTwoDet (b - a) (c - a)|

theorem ratTriangleNvol_def (a b c : Fin 2 → ℚ) :
    ratTriangleNvol a b c = |finTwoDet (b - a) (c - a)| := rfl

/-- Canonical embedding `ℚ² → ℝ²` (to `Fin 2 → ℝ`). -/
def ratToRealVec (v : Fin 2 → ℚ) : Fin 2 → ℝ :=
  fun k ↦ (v k : ℝ)

@[simp, grind =] theorem ratToRealVec_apply (v : Fin 2 → ℚ) (k : Fin 2) :
    ratToRealVec v k = (v k : ℝ) := rfl

/-- Standard Euclidean space point `(v 0, v 1) ∈ EuclideanSpace ℝ (Fin 2)` from `Fin 2 → ℝ`. -/
noncomputable def toEuclid (v : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm v

@[simp, grind =] theorem toEuclid_apply (v : Fin 2 → ℝ) (k : Fin 2) :
    toEuclid v k = v k := rfl

@[simp] theorem toEuclid_zero : toEuclid (0 : Fin 2 → ℝ) = 0 := by
  ext k; simp

/-- Compatibility between `toEuclid ∘ intCastVec` and `AlgebraicGeometry.intToEuclidean 2`. -/
theorem toEuclid_intCastVec_eq_intToEuclidean (n : Fin 2 → ℤ) :
    toEuclid (intCastVec n) = AlgebraicGeometry.intToEuclidean 2 n := by
  ext k; simp

/-- Addition law for `toEuclid`. -/
theorem toEuclid_add (u v : Fin 2 → ℝ) :
    toEuclid (u + v) = toEuclid u + toEuclid v := by
  ext k; simp

/-- Subtraction law for `toEuclid`. -/
theorem toEuclid_sub (u v : Fin 2 → ℝ) :
    toEuclid (u - v) = toEuclid u - toEuclid v := by
  ext k; simp

/-- Scalar multiplication law for `toEuclid`. -/
theorem toEuclid_smul (a : ℝ) (v : Fin 2 → ℝ) :
    toEuclid (a • v) = a • toEuclid v := by
  ext k; simp

/-- Standard Euclidean dot product on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidDot (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 0 + u 1 * v 1

theorem euclidDot_def (u v : EuclideanSpace ℝ (Fin 2)) :
    euclidDot u v = u 0 * v 0 + u 1 * v 1 := rfl

/-- `euclidDot` coincides with `inner ℝ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidDot_eq_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    euclidDot u v = inner ℝ v u := by
  rw [euclidDot_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp

theorem euclidDot_ratToReal_intCast (q : Fin 2 → ℚ) (n : Fin 2 → ℤ) :
    euclidDot (toEuclid (ratToRealVec q)) (toEuclid (intCastVec n)) =
      (ratDot q (intToRatVec n) : ℝ) := by
  rw [euclidDot_def, ratDot_apply]
  simp only [toEuclid_apply, ratToRealVec_apply, intCastVec_apply, intToRatVec_apply]
  push_cast; ring

/-- Standard area form on `EuclideanSpace ℝ (Fin 2)` agrees with `finTwoDet`. -/
theorem areaForm_toEuclid (u v : Fin 2 → ℝ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (toEuclid u) (toEuclid v) =
      finTwoDet u v := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, finTwoDet_apply]
  simp

theorem finTwoDet_ratToReal (u v : Fin 2 → ℚ) :
    finTwoDet (ratToRealVec u) (ratToRealVec v) = ((finTwoDet u v : ℚ) : ℝ) := by
  rw [finTwoDet_apply, finTwoDet_apply]
  simp only [ratToRealVec_apply]; push_cast; ring

theorem finTwoDet_rat_intToRat (u v : Fin 2 → ℤ) :
    finTwoDet (intToRatVec u) (intToRatVec v) = ((finTwoDet u v : ℤ) : ℚ) := by
  rw [finTwoDet_apply, finTwoDet_apply]
  simp only [intToRatVec_apply]; push_cast; ring

theorem finRotate_eq_cyclicNext {c : ℕ} (hc : 3 ≤ c) (i : Fin c) :
    finRotate c i = cyclicNext i := by
  ext
  have hlt : i.1 < c := i.isLt
  rw [cyclicNext_val]
  by_cases h : i.1 + 1 < c
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · have heq : i.1 = c - 1 := by omega
    have hrot : (finRotate c i).1 = 0 := by
      cases c with
      | zero => omega
      | succ m =>
        have hi : i = Fin.last m := Fin.ext (by simp [heq])
        rw [hi, finRotate_last, Fin.val_zero]
    rw [hrot, show i.1 + 1 = c by omega, Nat.mod_self]

theorem finRotate_symm_eq_cyclicPrev {c : ℕ} (hc : 3 ≤ c) (i : Fin c) :
    (finRotate c).symm i = cyclicPrev i := by
  apply (finRotate c).injective
  rw [Equiv.apply_symm_apply, finRotate_eq_cyclicNext hc, cyclicNext_cyclicPrev]

end VectorConversions

/-! ### 2. Minimal Hirzebruch--Jung cone sail (`ConeSail`) and LDP polygon (`LdpPoly`) -/

/-- The minimal Hirzebruch--Jung sail boundary of a positively oriented 2-dimensional primitive
lattice cone `σ = cone(u₁, u₂)` (`finTwoDet u₁ u₂ > 0`).

The boundary lattice points are enumerated from `u₂` to `u₁` as `pts 0 = u₂, pts 1, ..., pts k = u₁`
(matching Definition `convmsigma` in `arXiv:2309.02339`), so that each consecutive pair
`(pts (i + 1), pts i)` forms a positively oriented unimodular cone (`det(pts (i + 1), pts i) = 1`),
every `pts i` lies in `∇_σ = conv(0, u₁, u₂)`, and the sail chain is convex toward the origin:
for every `0 ≤ i ≤ k - 2`, `pts i + pts (i + 2) = λ_i • pts (i + 1)` with `λ_i ≥ 2`. -/
structure ConeSail (u₁ u₂ : Fin 2 → ℤ) where
  /-- Number `k_σ ≥ 1` of unimodular cones (sail edges) in the minimal resolution of `σ`. -/
  k : ℕ
  /-- `k_σ ≥ 1`. -/
  hk : 1 ≤ k
  /-- Ordered boundary lattice points of `sail_σ`, from `pts 0 = u₂` to `pts k = u₁`. -/
  pts : Fin (k + 1) → (Fin 2 → ℤ)
  /-- First sail vertex is `u₂`. -/
  pts_zero : pts ⟨0, by omega⟩ = u₂
  /-- Last sail vertex is `u₁`. -/
  pts_last : pts ⟨k, by omega⟩ = u₁
  /-- Every consecutive pair `(pts (i + 1), pts i)` is positively unimodular. -/
  unimodular : ∀ i : Fin k, finTwoDet (pts i.succ) (pts i.castSucc) = 1
  /-- Convexity of the sail toward the origin: at every interior vertex `pts (i + 1)`, the
  determinant `det(pts (i + 2), pts i) ≥ 2` (equivalently `pts i + pts (i + 2) = λ • pts (i + 1)`
  with `λ ≥ 2`). -/
  convex : ∀ i : ℕ, (hi : i + 2 ≤ k) →
    2 ≤ finTwoDet (pts ⟨i + 2, by omega⟩) (pts ⟨i, by omega⟩)

/-- Extensionality for `ConeSail u₁ u₂` avoiding dependent `HEq`. -/
@[ext (iff := false)] theorem ConeSail.ext {u₁ u₂ : Fin 2 → ℤ} {S₁ S₂ : ConeSail u₁ u₂}
    (hk : S₁.k = S₂.k)
    (hpts : ∀ i : ℕ, (hi1 : i ≤ S₁.k) → (hi2 : i ≤ S₂.k) →
      S₁.pts ⟨i, by omega⟩ = S₂.pts ⟨i, by omega⟩) :
    S₁ = S₂ := by
  rcases S₁ with ⟨k₁, hk₁, pts₁, z₁, l₁, u₁', c₁⟩
  rcases S₂ with ⟨k₂, hk₂, pts₂, z₂, l₂, u₂', c₂⟩
  simp only at hk
  subst hk
  have hfun : pts₁ = pts₂ := funext fun i ↦
    hpts i.1 (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp i.2)
  subst hfun
  rfl

/-- The canonical sail of a unimodular cone (`finTwoDet u₁ u₂ = 1`): `k = 1`, `pts = ![u₂, u₁]`. -/
def ConeSail.ofUnimodular {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) : ConeSail u₁ u₂ where
  k := 1
  hk := le_rfl
  pts := ![u₂, u₁]
  pts_zero := rfl
  pts_last := rfl
  unimodular := fun i ↦ by fin_cases i; exact hdet
  convex := fun i hi ↦ by omega

@[simp] theorem ConeSail.ofUnimodular_k {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) :
    (ofUnimodular hdet).k = 1 := rfl

/-- An **LDP polygon** `Δ = conv(r 0, ..., r (c - 1)) ⊆ ℝ²` (Definition `defldp`):
a strictly convex lattice polygon containing `0` in its interior whose vertices `r i ∈ ℤ²` are
primitive and ordered strictly counterclockwise around `0`. -/
structure LdpPoly where
  /-- Number of vertices of the LDP polygon (`c ≥ 3`). -/
  c : ℕ
  /-- Every polygon has at least 3 vertices. -/
  hc : 3 ≤ c
  /-- Primitive vertices of `Δ` ordered strictly counterclockwise. -/
  verts : Fin c → (Fin 2 → ℤ)
  /-- Every vertex is a primitive lattice point in `ℤ²`. -/
  prim : ∀ i : Fin c, TauCeti.IsPrimitive (verts i)
  /-- Consecutive vertices are strictly counterclockwise around `0`: `det(r_i, r_{i+1}) > 0`. -/
  det_pos : ∀ i : Fin c, 0 < finTwoDet (verts i) (verts (cyclicNext i))
  /-- Strict convexity: every non-incident vertex lies strictly to the left of every directed edge
  `r_i → r_{i+1}`. -/
  strictConvex : ∀ i k : Fin c, k ≠ i → k ≠ cyclicNext i →
    0 < finTwoDet (verts (cyclicNext i) - verts i) (verts k - verts i)

/-- Extensionality for `LdpPoly` avoiding dependent `HEq`. -/
@[ext (iff := false)] theorem LdpPoly.ext {P₁ P₂ : LdpPoly}
    (hc : P₁.c = P₂.c)
    (hverts : ∀ i : ℕ, (hi1 : i < P₁.c) → (hi2 : i < P₂.c) →
      P₁.verts ⟨i, hi1⟩ = P₂.verts ⟨i, hi2⟩) :
    P₁ = P₂ := by
  rcases P₁ with ⟨c₁, hc₁, v₁, p₁, d₁, s₁⟩
  rcases P₂ with ⟨c₂, hc₂, v₂, p₂, d₂, s₂⟩
  simp only at hc
  subst hc
  have hfun : v₁ = v₂ := funext fun i ↦ hverts i.1 i.2 i.2
  subst hfun
  rfl

end Papers.arxiv_2309_02339
