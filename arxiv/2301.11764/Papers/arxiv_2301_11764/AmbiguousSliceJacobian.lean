module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v1), https://arxiv.org/abs/2301.11764v1, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2301_11764.AmbiguousGaugeSlice

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Non-Coplanar Witness and Mod-71 Slice Jacobian Rank Certification

This module constructs an explicit non-coincident, non-coplanar integer `12`-locus diploid
configuration `witnessConfig12` on the `66`-dimensional gauge slice and certifies that the `66 × 66`
cleared-denominator Jacobian of the `α = -2` ambiguous contact map has full rank `66` at this
witness via exact SWAR-packed arithmetic over `ZMod 71`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.witnessSliceInt`, `Papers.arxiv_2301_11764.witnessSliceCoords`,
  `Papers.arxiv_2301_11764.witnessConfig12`: explicit integer/real coordinates on the
  `66`-dimensional gauge slice and the induced `12`-locus configuration in `(ℝ³)²⁴`.
* `Papers.arxiv_2301_11764.sliceCoordPoly`, `Papers.arxiv_2301_11764.sliceDistSqPoly`,
  `Papers.arxiv_2301_11764.pairFourBeads`: polynomial bead coordinates and pairwise squared
  Euclidean distance polynomials on the `66`-dimensional gauge slice.
* `Papers.arxiv_2301_11764.upperPairLexEquiv`,
  `Papers.arxiv_2301_11764.clearedWitnessJacMatInt`,
  `Papers.arxiv_2301_11764.det_clearedWitnessJacMatInt_ne_zero`: lexicographic indexing of the
  `66` locus pairs and certification that the cleared-denominator integer Jacobian at
  `witnessSliceInt` has nonzero determinant.
* `Papers.arxiv_2301_11764.witness_distSq_ne_zero`,
  `Papers.arxiv_2301_11764.isNonCoincident12_witnessConfig12`,
  `Papers.arxiv_2301_11764.allBeads12`,
  `Papers.arxiv_2301_11764.not_coplanar_allBeads12_witnessConfig12`: inter-locus non-coincidence
  and three-dimensional affine span (non-coplanarity) of `witnessConfig12`.

## Source correspondence

* ,
  : exact rational/integer Jacobian
  rank-`66` certification on the non-coincident, non-coplanar witness `witnessConfig12`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11764

open MvPolynomial
open scoped Matrix

/-! ### Explicit Integer Witness and Polynomial Squared Distances on the Gauge Slice -/

/-- Explicit integer coordinates on the `66`-dimensional gauge slice:
* `k = 0` (`x_0`): `(0, 0, 0)`,
* `k = 1` (`y_0`): `(1, 0, 0)`,
* `k = 2` (`x_1`): `(0, 1, 0)`,
* `k ∈ 3 .. 23`: `(k, (k² + 6k) mod 17, (k³ + 2k + 6) mod 19)`. -/
def witnessSliceInt (idx : Fin 66) : ℤ :=
  if idx.1 = 0 then 1
  else if idx.1 = 1 then 0
  else if idx.1 = 2 then 1
  else
    let k : ℕ := (idx.1 - 3) / 3 + 3
    match (idx.1 - 3) % 3 with
    | 0 => (k : ℤ)
    | 1 => (((k * k + 6 * k) % 17 : ℕ) : ℤ)
    | _ => (((k * k * k + 2 * k + 6) % 19 : ℕ) : ℤ)

/-- Real coordinate vector of the explicit witness on the `66`-dimensional gauge slice. -/
def witnessSliceCoords : Fin 66 → ℝ :=
  fun idx ↦ (witnessSliceInt idx : ℝ)

/-- Definitional unfolding of `witnessSliceCoords`. -/
theorem witnessSliceCoords_def : witnessSliceCoords = fun idx ↦ (witnessSliceInt idx : ℝ) := by
  rfl

/-- Coordinate evaluation of `witnessSliceCoords`. -/
@[simp]
theorem witnessSliceCoords_apply (idx : Fin 66) :
    witnessSliceCoords idx = (witnessSliceInt idx : ℝ) := by
  rfl

/-- Explicit `12`-locus diploid configuration `sliceEmbed witnessSliceCoords` in `(ℝ³)²⁴`. -/
def witnessConfig12 : Config12 :=
  sliceEmbed witnessSliceCoords

/-- Definitional unfolding of `witnessConfig12`. -/
theorem witnessConfig12_def : witnessConfig12 = sliceEmbed witnessSliceCoords := by
  rfl

/-- Bead-level integer formula matching `sliceBeadCoord witnessSliceInt`. -/
private def witnessBeadInt (k : Fin 24) (c : Fin 3) : ℤ :=
  if k.1 = 0 then 0
  else if k.1 = 1 then if c.1 = 0 then 1 else 0
  else if k.1 = 2 then if c.1 = 1 then 1 else 0
  else
    match c.1 with
    | 0 => (k.1 : ℤ)
    | 1 => (((k.1 * k.1 + 6 * k.1) % 17 : ℕ) : ℤ)
    | _ => (((k.1 * k.1 * k.1 + 2 * k.1 + 6) % 19 : ℕ) : ℤ)

private lemma sliceBeadCoord_witnessSliceInt (k : Fin 24) (c : Fin 3) :
    sliceBeadCoord witnessSliceInt k c = witnessBeadInt k c := by
  revert c k
  decide

/-- Polynomial coordinate `X_idx` (or `0` on gauge-fixed axes) of bead `k` along axis `c` on the
`66`-dimensional slice over any commutative ring `R`. -/
noncomputable def sliceCoordPoly (R : Type*) [CommRing R] (k : Fin 24) (c : Fin 3) :
    MvPolynomial (Fin 66) R :=
  match sliceVarIdx k c with
  | none => 0
  | some idx => X idx

/-- Definitional unfolding of `sliceCoordPoly`. -/
theorem sliceCoordPoly_def (R : Type*) [CommRing R] (k : Fin 24) (c : Fin 3) :
    sliceCoordPoly R k c =
      match sliceVarIdx k c with
      | none => 0
      | some idx => X idx := by
  rfl

/-- Evaluation of `sliceCoordPoly` recovers `sliceBeadCoord`. -/
@[simp]
theorem eval_sliceCoordPoly {R : Type*} [CommRing R] (u : Fin 66 → R) (k : Fin 24)
    (c : Fin 3) :
    eval u (sliceCoordPoly R k c) = sliceBeadCoord u k c := by
  cases h : sliceVarIdx k c <;> simp [sliceCoordPoly, sliceBeadCoord_def, h]

/-- Partial derivative of `sliceCoordPoly`. -/
theorem pderiv_sliceCoordPoly (R : Type*) [CommRing R] (k : Fin 24) (c : Fin 3)
    (col : Fin 66) :
    pderiv col (sliceCoordPoly R k c) =
      if sliceVarIdx k c = some col then 1 else 0 := by
  cases h : sliceVarIdx k c with
  | none => simp [sliceCoordPoly, h]
  | some idx =>
    simp only [sliceCoordPoly, h, pderiv_X, Option.some.injEq]
    split_ifs with heq <;> simp [heq]

/-- Squared Euclidean distance polynomial `∑_{c : Fin 3} (z_{a,c} - z_{b,c})²` on the
`66`-dimensional gauge slice over a commutative ring `R`. -/
noncomputable def sliceDistSqPoly (R : Type*) [CommRing R] (a b : Fin 24) :
    MvPolynomial (Fin 66) R :=
  ∑ c : Fin 3, (sliceCoordPoly R a c - sliceCoordPoly R b c) ^ 2

/-- Definitional unfolding of `sliceDistSqPoly`. -/
theorem sliceDistSqPoly_def (R : Type*) [CommRing R] (a b : Fin 24) :
    sliceDistSqPoly R a b =
      ∑ c : Fin 3, (sliceCoordPoly R a c - sliceCoordPoly R b c) ^ 2 := by
  rfl

/-- Evaluation of `sliceDistSqPoly` at `u : Fin 66 → R`. -/
@[simp]
theorem eval_sliceDistSqPoly {R : Type*} [CommRing R] (u : Fin 66 → R) (a b : Fin 24) :
    eval u (sliceDistSqPoly R a b) =
      ∑ c : Fin 3, (sliceBeadCoord u a c - sliceBeadCoord u b c) ^ 2 := by
  simp [sliceDistSqPoly, eval_sliceCoordPoly]

/-- Evaluation of the partial derivative `pderiv col (sliceDistSqPoly R a b)`. -/
theorem eval_pderiv_sliceDistSqPoly {R : Type*} [CommRing R] (u : Fin 66 → R)
    (a b : Fin 24) (col : Fin 66) :
    eval u (pderiv col (sliceDistSqPoly R a b)) =
      ∑ c : Fin 3,
        2 * (sliceBeadCoord u a c - sliceBeadCoord u b c) *
          ((if sliceVarIdx a c = some col then (1 : R) else 0) -
           (if sliceVarIdx b c = some col then (1 : R) else 0)) := by
  simp only [sliceDistSqPoly, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show (sliceCoordPoly R a c - sliceCoordPoly R b c) ^ 2 =
    (sliceCoordPoly R a c - sliceCoordPoly R b c) *
      (sliceCoordPoly R a c - sliceCoordPoly R b c) by ring]
  simp only [Derivation.leibniz, map_sub, pderiv_sliceCoordPoly, smul_eq_mul, map_add, map_mul,
    eval_sliceCoordPoly, apply_ite (eval u), map_one, map_zero]
  ring

/-- The four bead-index pairs `(x_i, x_j)`, `(x_i, y_j)`, `(y_i, x_j)`, `(y_i, y_j)` in `Fin 24`
associated to an upper-triangular locus pair `p = (i, j)`. -/
def pairFourBeads (p : UpperPair12) : Fin 4 → Fin 24 × Fin 24
  | 0 => (⟨2 * p.1.1.1, by omega⟩, ⟨2 * p.1.2.1, by omega⟩)
  | 1 => (⟨2 * p.1.1.1, by omega⟩, ⟨2 * p.1.2.1 + 1, by omega⟩)
  | 2 => (⟨2 * p.1.1.1 + 1, by omega⟩, ⟨2 * p.1.2.1, by omega⟩)
  | 3 => (⟨2 * p.1.1.1 + 1, by omega⟩, ⟨2 * p.1.2.1 + 1, by omega⟩)

/-- First bead pair `(x_i, x_j)` of `pairFourBeads`. -/
@[simp] theorem pairFourBeads_zero (p : UpperPair12) :
    pairFourBeads p 0 = (⟨2 * p.1.1.1, by omega⟩, ⟨2 * p.1.2.1, by omega⟩) := by rfl

/-- Second bead pair `(x_i, y_j)` of `pairFourBeads`. -/
@[simp] theorem pairFourBeads_one (p : UpperPair12) :
    pairFourBeads p 1 = (⟨2 * p.1.1.1, by omega⟩, ⟨2 * p.1.2.1 + 1, by omega⟩) := by rfl

/-- Third bead pair `(y_i, x_j)` of `pairFourBeads`. -/
@[simp] theorem pairFourBeads_two (p : UpperPair12) :
    pairFourBeads p 2 = (⟨2 * p.1.1.1 + 1, by omega⟩, ⟨2 * p.1.2.1, by omega⟩) := by rfl

/-- Fourth bead pair `(y_i, y_j)` of `pairFourBeads`. -/
@[simp] theorem pairFourBeads_three (p : UpperPair12) :
    pairFourBeads p 3 = (⟨2 * p.1.1.1 + 1, by omega⟩, ⟨2 * p.1.2.1 + 1, by omega⟩) := by rfl

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 3)` equals the sum of squared coordinates. -/
private lemma euclidean_norm_sub_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = ∑ c : Fin 3, (x.ofLp c - y.ofLp c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [sq]

/-- On `sliceEmbed u`, the four squared inter-locus distances at `p` agree with
`eval u (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)`. -/
theorem norm_sub_sq_sliceEmbed_eq_eval (u : Fin 66 → ℝ) (p : UpperPair12) :
    ‖(sliceEmbed u p.1.1).1 - (sliceEmbed u p.1.2).1‖ ^ 2 =
      eval u (sliceDistSqPoly ℝ (pairFourBeads p 0).1 (pairFourBeads p 0).2) ∧
    ‖(sliceEmbed u p.1.1).1 - (sliceEmbed u p.1.2).2‖ ^ 2 =
      eval u (sliceDistSqPoly ℝ (pairFourBeads p 1).1 (pairFourBeads p 1).2) ∧
    ‖(sliceEmbed u p.1.1).2 - (sliceEmbed u p.1.2).1‖ ^ 2 =
      eval u (sliceDistSqPoly ℝ (pairFourBeads p 2).1 (pairFourBeads p 2).2) ∧
    ‖(sliceEmbed u p.1.1).2 - (sliceEmbed u p.1.2).2‖ ^ 2 =
      eval u (sliceDistSqPoly ℝ (pairFourBeads p 3).1 (pairFourBeads p 3).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [euclidean_norm_sub_sq, pairFourBeads]

/-- Characterization of `IsNonCoincident12 (sliceEmbed u)` by nonvanishing of the `264` squared
distance polynomials `sliceDistSqPoly`. -/
theorem isNonCoincident12_sliceEmbed_iff (u : Fin 66 → ℝ) :
    IsNonCoincident12 (sliceEmbed u) ↔
      ∀ (p : UpperPair12) (m : Fin 4),
        eval u (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2) ≠ 0 := by
  have hne_iff (x y : EuclideanSpace ℝ (Fin 3)) : x ≠ y ↔ ‖x - y‖ ^ 2 ≠ 0 := by
    simp [sub_eq_zero]
  rw [isNonCoincident12_def]
  refine ⟨fun h p m ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h p
    obtain ⟨e0, e1, e2, e3⟩ := norm_sub_sq_sliceEmbed_eq_eval u p
    fin_cases m
    · exact e0 ▸ (hne_iff _ _).1 h0
    · exact e1 ▸ (hne_iff _ _).1 h1
    · exact e2 ▸ (hne_iff _ _).1 h2
    · exact e3 ▸ (hne_iff _ _).1 h3
  · obtain ⟨e0, e1, e2, e3⟩ := norm_sub_sq_sliceEmbed_eq_eval u p
    exact ⟨(hne_iff _ _).2 (e0.symm ▸ h p 0),
      (hne_iff _ _).2 (e1.symm ▸ h p 1),
      (hne_iff _ _).2 (e2.symm ▸ h p 2),
      (hne_iff _ _).2 (e3.symm ▸ h p 3)⟩

/-- On the `66`-dimensional gauge slice, `ambiguousContactMap12 (sliceEmbed u) p` equals the sum of
reciprocals of the four squared-distance polynomials `sliceDistSqPoly`. -/
theorem ambiguousContactMap12_sliceEmbed_apply (u : Fin 66 → ℝ) (p : UpperPair12) :
    ambiguousContactMap12 (sliceEmbed u) p =
      ∑ m : Fin 4,
        (eval u (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2))⁻¹ := by
  obtain ⟨e0, e1, e2, e3⟩ := norm_sub_sq_sliceEmbed_eq_eval u p
  rw [ambiguousContactMap12_eq_inv_sq, e0, e1, e2, e3, Fin.sum_univ_four]

/-! ### SWAR-Packed Mod-71 Right-Inverse Certification for the Cleared Jacobian -/

private def witnessDistSqInt (p : UpperPair12) (m : Fin 4) : ℤ :=
  let ab := pairFourBeads p m
  ∑ c : Fin 3, (witnessBeadInt ab.1 c - witnessBeadInt ab.2 c) ^ 2

private def witnessCofInt (p : UpperPair12) (m : Fin 4) : ℤ :=
  match m with
  | 0 => (witnessDistSqInt p 1 * witnessDistSqInt p 2 * witnessDistSqInt p 3) ^ 2
  | 1 => (witnessDistSqInt p 0 * witnessDistSqInt p 2 * witnessDistSqInt p 3) ^ 2
  | 2 => (witnessDistSqInt p 0 * witnessDistSqInt p 1 * witnessDistSqInt p 3) ^ 2
  | 3 => (witnessDistSqInt p 0 * witnessDistSqInt p 1 * witnessDistSqInt p 2) ^ 2

/-- Integer cleared-denominator Jacobian entry at `witnessSliceInt`: row `p` equals `D_p(u₀)²`
times the Jacobian row of `∑_{m=0}^3 Q_{p,m}(u)⁻¹` at `u₀ = witnessSliceCoords`, where
`D_p = ∏_{m=0}^3 Q_{p,m}`. -/
def clearedWitnessJacInt (p : UpperPair12) (col : Fin 66) : ℤ :=
  ∑ m : Fin 4,
    (-(witnessCofInt p m)) * ∑ c : Fin 3,
      2 * (witnessBeadInt (pairFourBeads p m).1 c - witnessBeadInt (pairFourBeads p m).2 c) *
        ((if sliceVarIdx (pairFourBeads p m).1 c = some col then (1 : ℤ) else 0) -
         (if sliceVarIdx (pairFourBeads p m).2 c = some col then (1 : ℤ) else 0))

/-- All `264` inter-locus squared distances of `witnessBeadInt` are nonzero modulo `71`. -/
private lemma witness_distSq_mod71_ne_zero :
    ∀ (p : UpperPair12) (m : Fin 4),
      ((witnessDistSqInt p m : ℤ) : ZMod 71) ≠ 0 := by
  decide

/-- All `264` inter-locus squared-distance polynomials are nonzero at `witnessSliceCoords`. -/
theorem witness_distSq_ne_zero (p : UpperPair12) (m : Fin 4) :
    eval witnessSliceCoords
      (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2) ≠ 0 := by
  have hbead (k : Fin 24) (c : Fin 3) :
      sliceBeadCoord witnessSliceCoords k c = (witnessBeadInt k c : ℝ) := by
    rw [witnessSliceCoords_def, sliceBeadCoord_map Int.cast Int.cast_zero,
      sliceBeadCoord_witnessSliceInt]
  have hcast :
      eval witnessSliceCoords
        (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2) =
      (witnessDistSqInt p m : ℝ) := by
    simp only [eval_sliceDistSqPoly, witnessDistSqInt, hbead]
    push_cast
    rfl
  rw [hcast, Int.cast_ne_zero]
  intro hzero
  apply witness_distSq_mod71_ne_zero p m
  rw [hzero, Int.cast_zero]

/-- `witnessConfig12` lies in the inter-locus non-coincidence domain `IsNonCoincident12`. -/
theorem isNonCoincident12_witnessConfig12 : IsNonCoincident12 witnessConfig12 := by
  rw [witnessConfig12_def, isNonCoincident12_sliceEmbed_iff]
  exact witness_distSq_ne_zero

/-- Over `ℝ`, `clearedWitnessJacInt p col` equals `(∏_m Q_{p,m}(u₀))²` times the `col`-th partial
derivative of `∑_m Q_{p,m}(u)⁻¹` at `u₀ = witnessSliceCoords`. -/
theorem clearedWitnessJacInt_cast_real_eq (p : UpperPair12) (col : Fin 66) :
    (clearedWitnessJacInt p col : ℝ) =
      (∏ m : Fin 4, eval witnessSliceCoords
        (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)) ^ 2 *
      ∑ m : Fin 4,
        -((eval witnessSliceCoords
            (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)) ^ 2)⁻¹ *
          eval witnessSliceCoords
            (pderiv col (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)) := by
  let qR : Fin 4 → ℝ := fun m ↦
    eval witnessSliceCoords (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)
  have hqR_ne : ∀ m : Fin 4, qR m ≠ 0 := witness_distSq_ne_zero p
  have hbead (k : Fin 24) (c : Fin 3) :
      sliceBeadCoord witnessSliceCoords k c = (witnessBeadInt k c : ℝ) := by
    rw [witnessSliceCoords_def, sliceBeadCoord_map Int.cast Int.cast_zero,
      sliceBeadCoord_witnessSliceInt]
  have hqR_eq (m : Fin 4) : (witnessDistSqInt p m : ℝ) = qR m := by
    simp only [qR, eval_sliceDistSqPoly, witnessDistSqInt, hbead]
    push_cast
    rfl
  have hpderiv_eq (m : Fin 4) :
      ((∑ c : Fin 3,
        2 * (witnessBeadInt (pairFourBeads p m).1 c - witnessBeadInt (pairFourBeads p m).2 c) *
          ((if sliceVarIdx (pairFourBeads p m).1 c = some col then (1 : ℤ) else 0) -
           (if sliceVarIdx (pairFourBeads p m).2 c = some col then (1 : ℤ) else 0)) : ℤ) : ℝ) =
      eval witnessSliceCoords
        (pderiv col (sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2)) := by
    rw [eval_pderiv_sliceDistSqPoly]
    push_cast
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hbead, hbead]
  rw [clearedWitnessJacInt, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Int.cast_mul, Int.cast_neg, hpderiv_eq m]
  have hcof_eq : -(witnessCofInt p m : ℝ) = (∏ m' : Fin 4, qR m') ^ 2 * -((qR m) ^ 2)⁻¹ := by
    rw [Fin.prod_univ_four]
    have h0 := hqR_ne 0
    have h1 := hqR_ne 1
    have h2 := hqR_ne 2
    have h3 := hqR_ne 3
    fin_cases m
    · change -(witnessCofInt p 0 : ℝ) = _ * -((qR 0) ^ 2)⁻¹
      simp only [witnessCofInt, Int.cast_pow, Int.cast_mul, hqR_eq]; field_simp
    · change -(witnessCofInt p 1 : ℝ) = _ * -((qR 1) ^ 2)⁻¹
      simp only [witnessCofInt, Int.cast_pow, Int.cast_mul, hqR_eq]; field_simp
    · change -(witnessCofInt p 2 : ℝ) = _ * -((qR 2) ^ 2)⁻¹
      simp only [witnessCofInt, Int.cast_pow, Int.cast_mul, hqR_eq]; field_simp
    · change -(witnessCofInt p 3 : ℝ) = _ * -((qR 3) ^ 2)⁻¹
      simp only [witnessCofInt, Int.cast_pow, Int.cast_mul, hqR_eq]; field_simp
  rw [hcof_eq, mul_assoc]

/-- Byte-packed columns (`3` limbs of `22` columns each) of the explicit `66 × 66` modular
right-inverse matrix `B` for `clearedWitnessJacInt` over `ZMod 71`. -/
private def witnessInvBytes0 : List ℕ := [
  0x421629012d024445110c301f2b410d3f0d42113c4440, 0x2d053e291b2a290a19113b1b09151e05193640273707,
  0x190d0f0535312f01011a1a422e3f3920112b0a173505, 0x24150b33142c4418172d2433140a0001030942041e16,
  0x23332e240b0e02230b110b2419131a061b09370f1203, 0x13604290807253f2b3a3a37412d373b190d2c1202,
  0x3d1c0e3428443c0e1f192c362422080025460504143d, 0x2f2d35331220072a37440809173d20273f1e370e132a,
  0x350414431b251541423c172b2e14353e01432f1b3b2e, 0x327060707083407061d2812150c423841443d11150f,
  0x144500141d111131003d221438451543041c213d0f33, 0x41a2b35122b3a423c3e3610232209122f3c2f41311d,
  0xe2f212201340e0e1b3d3a41232e4432191929342f2b, 0x42312d2e1038181026051f0442091445272e1631272e,
  0x393a0c081d07323c41412e1803003c192a0543440e34, 0x34104290b27122a070b3e3606010019141f3800292c,
  0xf3c2f2302161c3f1c0f004418333327291031030113, 0x3b3b1a340f261b3e20221f2c0e012e3e2a0b081e091f,
  0x3737450f3e060d04200e0004061d212c133f2e464324, 0xa331033171107371a2d452f192d1128013e360e1e24,
  0x1c213b250e0d0242451a2d25011f3331201f051c2a30, 0x1a14403104283c173b24453e4530053d013232262b06,
  0x3c0716241e352928362d0d192a253a060a2123220946, 0xf2c0a2d0a05110c271727323e1f2f1d0f4036002d0d,
  0x2f170e4646220544380f423426310619281c461d0730, 0x31a2b21250b1e323f01271d453a13132e430d2d3607,
  0x440229251f06020b3e082e0302021a30301f15172311, 0x933440a0624362e4636333506310b1316050a000614,
  0x253e1026150c461e330e071c440636453907320c3c24, 0x1f301f0d383f424521431035393e1a0b07011a1b3c1f,
  0x71c1b382f130143351e241a0b0b21110a3e2b1e0a06, 0xf402819011b0f092e1e23302c44354401091a3b172c,
  0x300a03040c02053c12334215313e0e071c402a400506, 0x31237440b102b1d21180d060239202f412f002b433a,
  0x3a050d182915452f1b1b3c403d2e042a053229302937, 0x291617171a433e1c25273f32423a30322b453c121f25,
  0x280b2b293e0c1f15290811261c45163d2d353312301d, 0x12180f1b171e0c0b36410913261b0b412a3120214444,
  0x2f0b3b100a301534063c10370405400645451e353f01, 0x1a39402120310229401a172720194614151714402025,
  0x1e2d3b4408021216271d2800160f320a0a2e31442128, 0x192e0431132a43322803030a250f2c0a460e31012322,
  0xc2a2d440c3d0e352f37202a190f090e4144012d2214, 0x22460c40421f0e1544213e3f070f322a1a384022290f,
  0x263f1d340d05441426270503082e2b33200b12360001, 0x401e294640261b0d1a162f1a3337081e450b042d0823,
  0x172127062c0c3842131000183825281c41193322402f, 0x16103825191720411d454332241b042d323036153c24,
  0x291b4018352a0a3a243d182b3724412d412a250a0336, 0x421b3d350e0c46010713113a223122093930464242,
  0x242442171a041b272a314617030a1027121f01332713, 0x462f260626211d2a2c3d26424041021c301a1a2d2d1d,
  0xb0e0e1f1b33230a110b431211040e35173b02243a17, 0x3e1c2237160c353528441700333f14111d1941043414,
  0x411700240d2e2f022214311c1a052c3f37200b03421f, 0x420f451205310d283139170e1e44093a010f02122b34,
  0xd2a0f08252a41250e3b1e02323211380a21352f3513, 0x221417452e4217091a3d0c2c0741070b273c19332536,
  0x27353619284624303730292a002426392338180e0315, 0x73e191c183619244246162b17442932041505030828,
  0x2732251f01123e0a31451d05262b0903333d3f2e1913, 0x81e234313160b1114442b0c143d43291a2739191824,
  0x906463928350c1f2c3a353e3f422c4540293f361102, 0x1f2a40151b353f0204103a1a112b26281c352f263f3c,
  0x1503001c02343817083315041409282e430822253a2f, 0x94605364418272d142115321810160931200b1c081f
]

private def witnessInvBytes1 : List ℕ := [
  0x3c1a3a0a0c452a001438122c262e1b3b1e2a1a40101e, 0x90e28461d013f0d053e082f3508200c1b1c113416,
  0x1d3b3d060b3a03420a110c272b2015372d2d3301400f, 0x2e090c3a16203525452a172f2b242d073313030d1135,
  0x1f0a433e1d2b373823251c42162c331f28431d46443f, 0x3b432a3040062b1b130c24074607082d143128463326,
  0x411a2c0c1e413c263c233d1012291b200d31393f1446, 0x92d2b33272d15073b1f2b01092a21431b2a031c130c,
  0x281a0d2b2a3f3c1f17202c171e450a0a252c03301802, 0x17123b311e2f0608283d1044270d0d440314040d371c,
  0x3e241f1634450a42081a2906131d0a19362f111c2133, 0x3c0f2813150307310c2f2e1c11460c382d34210f342c,
  0x1f09212a05143d29380106132f431d410d1819322622, 0x3b463844393239363f2221250f0c2a263c1c032341,
  0x41064308193f20082c261b372642400b0e3e2b1f3c28, 0x252b1a15053b46011005412b2a1f0a41272709311231,
  0x1b261b1c0a31310544322d3b3d12353646300d410f15, 0x102a1f401f0b0b0c211f02073437183e24322d1b4302,
  0x223d092126242d3d23191a45463a10304303402c0e3a, 0x2a1102311b4417062a3817292b403d162c1813044542,
  0x152b213d2d3a0e29212f2c0a33164004390c211f0b41, 0x4611380f150b2e0820000507381145033f14192b2638,
  0x21a0a01453b2f433940392e153f2f10322c2d220705, 0x2741163e35033a4131462d1f25134232344341423423,
  0xf391c1128253d1e1d2417123d2f1d39413a04123418, 0x11281122400415183c43383312252d3c0c3914033e1d,
  0x2b3a0627303e24253740431d3a2e202c100d43061e11, 0x9161b08401b0b351d033e322a2d26090b01450b2e19,
  0x63a34242c1c1f3c33382c140318041b2d08313a2a10, 0x3151d2003102c0c110101274125061f44331b171533,
  0x452b0f0b0726181707264041383c0044262a0811283e, 0xe033119250e3538353b3213391e1307232c3b1e320f,
  0x330b411d2f3335280833282c442609023c20001c063d, 0x18452341193d06332339403d072243314620203f0923,
  0x1a3c2911433d3e2c3c44032f3a4431160a212118430d, 0x71526082f3c33223c0c18073f1913442a133111360f,
  0x1145213807352d1f0011051d322f203c0b2a3c00373e, 0x2c2824244009203b130a21003c3f2e1c394632461c2d,
  0x1b2a152227433b342b2f34373f1e0125030e1932343b, 0x161e373c3f06331133433f14011a001616391e362932,
  0x243945210b3b32282a0e083a27312d0c253e23103c09, 0x4331d44442a3e161d26203e0a27412528230b39233f,
  0x17440f440614014308220a31223b18081e161c313425, 0x1d0533381342043e231b22052c392f3a100e2b3e1934,
  0x2b3a3923093b2d434128271d2a0e3038314017391903, 0x450b12110c451014242e0b1804332c06032546172926,
  0x430272d33021b0220111f0a0d0d28160c2f2b31203f, 0x4540340330072d340f3336261d330f0f1e1e372b1c3e,
  0x4146211d01401d2b353d3b1e19450a1936433b031e20, 0x4539052e2b22331b2212410f42041d2e2b2902292538,
  0x111016301e4223441b3e103f0d401d39402d031d3d36, 0x2a0232330d0a0e3832432e241b16321930322430251a,
  0x23170733031a450703163d0a15442a23010f3d210120, 0x3c2d1a1a4516393a191e0f090b002b38143f4027021d,
  0x2f2107352409283f452a42301231151725083605420b, 0x2f3507140d3b33124308070520403c212d1a27322423,
  0x2c351743240b0315111e1b253a39410139332c0c2540, 0xf0f3332301e031501070505303e1e39222405180015,
  0x39261d331a152d2f0118341e1f420d0c00150e071a41, 0x1b3d2d423d3a151041211726082346090b3c3b221238,
  0x62d18192f181e26232e061c15423b36361d34413138, 0x13a3d303c371a2e3d351e222c451218250623140e36,
  0xc23101b293c3f2438033e413e38211c3523232a1b1e, 0x3c44463641090d1235220723001b0f1f440345071212,
  0x1d1c1c0610162410061b31311414072244333328033d, 0x3a3c1b010f040c1b2d1840400f2603363f132a313502
]

private def witnessInvBytes2 : List ℕ := [
  0xa453639221514420f043c11423c0342331a3b05202d, 0x9153f2d460e2b041d0914461503140e032d37362c07,
  0x382c272c17072b0b40222d282c322046123546231f16, 0x3e09270d3a3d3826111403132926413a28440d411f10,
  0x7383711161b0244151d31132b221c330826060e1317, 0x1203809294120162a260144300c1346191c0b2a3709,
  0x380d133f2644023e122f113f1b260d2a213401340a12, 0x1d10002e113938231b1840063c0810151424141a0711,
  0x142b092f342d24012c35053318172b2e24393d1d1444, 0x17142e143e2e4017131e000b0900190504221a16292f,
  0x2a0032283f23430f463418231d3c1b182b2c26192811, 0x3e362f0927332036181417223a14251727421f0b0b13,
  0x254401450200173a2b3d2a3505253b18141325192926, 0x2913052f321a2a0f23303a1f27052329253a022a2505,
  0x3109432a4335030f1b1d3f171c131a033b053f3b2601, 0x21410e031819373236063327113542163e162f030308,
  0xf2541052a092612423a220e3304110b0c3d2d2a232f, 0xd1503380217252c393c2a1d3a3b0844043734261734,
  0x263e17411a31400946150725373934310a0a11431232, 0x181d1b35150329431120152f1020290e432e00380d38,
  0x3a393f3e422f40013e0a0a1c3a1e211b2c2517381444, 0x80a2a0c03301a191a2b1a3911083c3b070c3c0a2842,
  0x62d19361802202c33092926130235312732040c3442, 0x143106032f05401b35313d2d250223201a171d000719,
  0x210c041e05123821073d3c0a1c043c200c00100c0143, 0x361a0503013d01140f44181917213043372a0a1d1010,
  0xe0011091f070d2d290d361e0c391f09224133102602, 0x3c340d1c10321f062f2f16310e29370115430a164527,
  0xa0c10311a2911192811240e11082540072239432217, 0x26302b41291331211c22441c0714042d240b173f2b38,
  0x36363105101907003d1a242b0f233441253d302c2706, 0x3446153d2a421d400a23240032293f240f1c330f1c41,
  0x2a400e1a323e042c172c0c0033293d06340f27462330, 0x27441a0c18311b3b003f1e4001031941321a1704152d,
  0x23043f3f1f02110d3f2b360c2636313e13091c2b1c1b, 0x251f2d4611391509200d2b01343e36121c100b222004,
  0x171e41140f0521452a410d351f381c1806110f2d1824, 0x3808320a35012a021334060e0a34202c201f41072622,
  0x200232150f391d430c3703223f1535020f0f0e25423b, 0xa23351b30350d2f0e151809360c0b36440833131421,
  0x212e14292a123a032a1b1b1e1a0642343633222a0911, 0x26133a053b0e252d3e11071a0f43161c450a3f392b21,
  0x242f011945180b40272f3d01183444063d392d160e08, 0x2832081d2340373e11152244310c1c081c1e22101e36,
  0x1e241c083b1e3a3425191e13431d370703350c1d2e2c, 0x4230070642311b2d213c2840430c13441f3f3a340609,
  0xd2e351c25361b11192f350931180c372d1c2030282f, 0x1212502182d251a0a0c0437220342172d3f232f122a,
  0xc0e3d2b033d2c243e23360d2b13371b3e171c3c4603, 0x29203b26332119160f0b3d3619251a1d1a4209310004,
  0x1b1e351f00191c08131e1f0d0945393416323d40242a, 0x2a19082f3926022c45241a010808202b10423c0e3e07,
  0x201e3e3c3d22190c1100101f0e1700002c1d303c2811, 0x132610033a2240340b3e2840052f290e433e1f051340,
  0x1b3631061e17062f41041712133106071701443f1d38, 0x310d192e1b3f2b10133e3f16263540220c0437034138,
  0x4111c400d03200a303c4603211a2e31131a08271701, 0x2a0b40003309073e360510423b08133d45302b180a39,
  0x1c3b360729020d2c2c421b193a3c41160b1c1f041027, 0x2e002b3108120e39252042162e0d10380e371c19211f,
  0x440f2846111a3a0f3b2f0145162921150126371c3307, 0x12d380f0d380313203c2c463e30450c271743111117,
  0x26054531053003170c131d0021403f392c1c462a0346, 0x2d05251703120a25362d2a0605462c0e16311a211a2f,
  0x1138060f28374202443735453a1410042117163a3c06, 0x421e0c1c392a062a3438373e2f4123172a290a2f1544
]

/-- `O(1)` 5-step SWAR unpacking of `22` packed bytes (`176` bits) into `22` zero-extended `16`-bit
SIMD lanes (`352` bits). -/
private def spread22BytesTo16 (x : ℕ) : ℕ :=
  let m128 := 0xffffffffffffffffffffffffffffffff
  let m64 := 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff
  let m32 := 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff
  let m16 := 0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff
  let m8 := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
  let x1 := (x &&& m128) ||| ((x >>> 128) <<< 256)
  let x2 := (x1 &&& m64) ||| (((x1 >>> 64) &&& m64) <<< 128)
  let x3 := (x2 &&& m32) ||| (((x2 >>> 32) &&& m32) <<< 64)
  let x4 := (x3 &&& m16) ||| (((x3 >>> 16) &&& m16) <<< 32)
  (x4 &&& m8) ||| (((x4 >>> 8) &&& m8) <<< 16)

private def limbOfFin3 : Fin 3 → List ℕ
  | 0 => witnessInvBytes0
  | 1 => witnessInvBytes1
  | 2 => witnessInvBytes2

private lemma limbOfFin3_length (limbIdx : Fin 3) : (limbOfFin3 limbIdx).length = 66 := by
  revert limbIdx
  decide

private lemma spread22BytesTo16_zero : spread22BytesTo16 0 = 0 := by
  decide

private def witnessInvEntryNat (row col : Fin 66) : ℕ :=
  if col.1 < 22 then
    ((witnessInvBytes0.getD row.1 0) >>> (8 * col.1)) % 256
  else if col.1 < 44 then
    ((witnessInvBytes1.getD row.1 0) >>> (8 * (col.1 - 22))) % 256
  else
    ((witnessInvBytes2.getD row.1 0) >>> (8 * (col.1 - 44))) % 256

private def witnessInvMat71 : Matrix (Fin 66) (Fin 66) (ZMod 71) :=
  Matrix.of fun row col ↦ (witnessInvEntryNat row col : ZMod 71)

private lemma witnessInvEntryNat_lt (row col : Fin 66) : witnessInvEntryNat row col < 71 := by
  revert col row
  decide

private lemma spread22_lane_eq (limbIdx : Fin 3) (row : Fin 66) (c : Fin 22) :
    ((spread22BytesTo16 ((limbOfFin3 limbIdx).getD row.1 0)) / 65536 ^ c.1) % 65536 =
      witnessInvEntryNat row ⟨22 * limbIdx.1 + c.1, by omega⟩ := by
  fin_cases limbIdx <;> revert c row <;> decide

private def witnessBeadMod71Nat (k c : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 1 then if c = 0 then 1 else 0
  else if k = 2 then if c = 1 then 1 else 0
  else
    match c with
    | 0 => k % 71
    | 1 => (k * k + 6 * k) % 17
    | _ => (k * k * k + 2 * k + 6) % 19

private def sliceVarIdxNat (k c : ℕ) : Option ℕ :=
  if k = 0 then none
  else if k = 1 then if c = 0 then some 0 else none
  else if k = 2 then if c < 2 then some (1 + c) else none
  else some (3 * k - 6 + c)

private lemma sliceVarIdxNat_eq (k : Fin 24) (c : Fin 3) :
    sliceVarIdxNat k.1 c.1 = (sliceVarIdx k c).map Fin.val := by
  revert c k
  decide

private def distSqMod71Nat (a b : ℕ) : ℕ :=
  let d0 := (witnessBeadMod71Nat a 0 + 71 - witnessBeadMod71Nat b 0) % 71
  let d1 := (witnessBeadMod71Nat a 1 + 71 - witnessBeadMod71Nat b 1) % 71
  let d2 := (witnessBeadMod71Nat a 2 + 71 - witnessBeadMod71Nat b 2) % 71
  (d0 * d0 + d1 * d1 + d2 * d2) % 71

private def getOptSpreadLimb (limb : List ℕ) : Option ℕ → ℕ
  | none => 0
  | some idx => spread22BytesTo16 (limb.getD idx 0)

private lemma getOptSpreadLimb_lt_pow22 (limbIdx : Fin 3) (r : Fin 66) :
    getOptSpreadLimb (limbOfFin3 limbIdx) (some r.1) < 65536 ^ 22 := by
  revert r limbIdx
  decide

private def rowTermCoeff71Nat (p : UpperPair12) (m : Fin 4) (c : Fin 3) : ℕ :=
  let i := p.1.1.1
  let j := p.1.2.1
  let a0 := 2 * i
  let a1 := 2 * i + 1
  let b0 := 2 * j
  let b1 := 2 * j + 1
  let q0 := distSqMod71Nat a0 b0
  let q1 := distSqMod71Nat a0 b1
  let q2 := distSqMod71Nat a1 b0
  let q3 := distSqMod71Nat a1 b1
  let cof := match m with
    | 0 => ((q1 * q2 % 71) * q3 % 71) ^ 2 % 71
    | 1 => ((q0 * q2 % 71) * q3 % 71) ^ 2 % 71
    | 2 => ((q0 * q1 % 71) * q3 % 71) ^ 2 % 71
    | 3 => ((q0 * q1 % 71) * q2 % 71) ^ 2 % 71
  let ab := pairFourBeads p m
  let diff := (witnessBeadMod71Nat ab.1.1 c.1 + 71 - witnessBeadMod71Nat ab.2.1 c.1) % 71
  let dq := (2 * diff) % 71
  (71 - (cof * dq) % 71) % 71

private lemma rowTermCoeff71Nat_lt (p : UpperPair12) (m : Fin 4) (c : Fin 3) :
    rowTermCoeff71Nat p m c < 71 :=
  Nat.mod_lt _ (by norm_num)

private def rowSimdComb22 (limb : List ℕ) (p : UpperPair12) : ℕ :=
  ∑ m : Fin 4, ∑ c : Fin 3,
    let ab := pairFourBeads p m
    let coeff := rowTermCoeff71Nat p m c
    let negCoeff := (71 - coeff) % 71
    coeff * getOptSpreadLimb limb (sliceVarIdxNat ab.1.1 c.1) +
      negCoeff * getOptSpreadLimb limb (sliceVarIdxNat ab.2.1 c.1)

private def check22LanesMod71 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, col, targetCol, acc =>
    let lane := acc % 65536
    let expected := if targetCol == col then 1 else 0
    if lane % 71 == expected then
      check22LanesMod71 k (col + 1) targetCol (acc / 65536)
    else false

private lemma upperPairLexIdx_lt (p : UpperPair12) :
    (23 - p.1.1.1) * p.1.1.1 / 2 + (p.1.2.1 - p.1.1.1 - 1) < 66 := by
  revert p
  decide

private def upperPairLexIdx (p : UpperPair12) : Fin 66 :=
  ⟨(23 - p.1.1.1) * p.1.1.1 / 2 + (p.1.2.1 - p.1.1.1 - 1), upperPairLexIdx_lt p⟩

private lemma upperPairLexIdx_bijective : Function.Bijective upperPairLexIdx :=
  Fintype.bijective_iff_injective_and_card _ |>.2
    ⟨by decide, by rw [card_upperPair12, Fintype.card_fin]⟩

private def checkOneRowMod71 (p : UpperPair12) : Bool :=
  let rowIdx := (upperPairLexIdx p).1
  check22LanesMod71 22 0 rowIdx (rowSimdComb22 witnessInvBytes0 p) &&
    check22LanesMod71 22 22 rowIdx (rowSimdComb22 witnessInvBytes1 p) &&
    check22LanesMod71 22 44 rowIdx (rowSimdComb22 witnessInvBytes2 p)

private theorem checkAllRowsMod71_true (p : UpperPair12) : checkOneRowMod71 p = true := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma check22LanesMod71_spec :
    ∀ (k col targetCol acc : ℕ) (i : ℕ),
      i < k →
      check22LanesMod71 k col targetCol acc = true →
      ((acc / 65536 ^ i) % 65536) % 71 = if targetCol = col + i then 1 else 0
  | 0, _, _, _, _, hi, _ => by omega
  | k + 1, col, targetCol, acc, 0, _, h => by
    dsimp only [check22LanesMod71] at h
    by_cases hok : (acc % 65536 % 71 == if targetCol == col then 1 else 0) = true
    · rw [beq_iff_eq] at hok
      rw [Nat.pow_zero, Nat.div_one, Nat.add_zero, hok]
      by_cases htc : targetCol = col <;> simp [htc]
    · rw [ite_eq_right hok] at h
      cases h
  | k + 1, col, targetCol, acc, i + 1, hi, h => by
    dsimp only [check22LanesMod71] at h
    by_cases hok : (acc % 65536 % 71 == if targetCol == col then 1 else 0) = true
    · rw [ite_eq_left hok] at h
      have hrec := check22LanesMod71_spec k (col + 1) targetCol (acc / 65536) i (by omega) h
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hrec
      simpa [Nat.add_right_comm col 1 i, Nat.add_assoc] using hrec
    · rw [ite_eq_right hok] at h
      cases h

private lemma mod_pow_lt_of_lanes_le {ι : Type*} (s : Finset ι) (w v : ι → ℕ)
    (hsum : ∀ j : ℕ, ∑ t ∈ s, w t * ((v t / 65536 ^ j) % 65536) ≤ 65535) :
    ∀ c : ℕ, ∑ t ∈ s, w t * (v t % 65536 ^ c) < 65536 ^ c
  | 0 => by simp [Nat.mod_one]
  | c + 1 => by
    have ih := mod_pow_lt_of_lanes_le s w v hsum c
    have hsplit (x : ℕ) :
        x % 65536 ^ (c + 1) = x % 65536 ^ c + 65536 ^ c * ((x / 65536 ^ c) % 65536) := by
      rw [pow_succ]
      have h1 := Nat.mod_add_div (x % (65536 ^ c * 65536)) (65536 ^ c)
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
      exact h1.symm
    have hrew : ∑ t ∈ s, w t * (v t % 65536 ^ (c + 1)) =
        (∑ t ∈ s, w t * (v t % 65536 ^ c)) +
          65536 ^ c * (∑ t ∈ s, w t * ((v t / 65536 ^ c) % 65536)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hsplit (v t)]
      ring
    rw [hrew, pow_succ]
    have hmul := Nat.mul_le_mul_left (65536 ^ c) (hsum c)
    omega

private lemma div_pow_mod_eq_lane_sum {ι : Type*} (s : Finset ι) (w v : ι → ℕ)
    (hsum : ∀ j : ℕ, ∑ t ∈ s, w t * ((v t / 65536 ^ j) % 65536) ≤ 65535) (c : ℕ) :
    ((∑ t ∈ s, w t * v t) / 65536 ^ c) % 65536 =
      ∑ t ∈ s, w t * ((v t / 65536 ^ c) % 65536) := by
  have hdecomp (x : ℕ) :
      x = x % 65536 ^ c + 65536 ^ c * (((x / 65536 ^ c) % 65536) + 65536 * (x / 65536 ^ (c + 1))) :=
    by
    have h1 := (Nat.mod_add_div x (65536 ^ c)).symm
    have h2 := (Nat.mod_add_div (x / 65536 ^ c) 65536).symm
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    rw [h2] at h1
    exact h1
  have hrew : ∑ t ∈ s, w t * v t =
      (∑ t ∈ s, w t * (v t % 65536 ^ c)) +
        65536 ^ c * ((∑ t ∈ s, w t * ((v t / 65536 ^ c) % 65536)) +
          65536 * (∑ t ∈ s, w t * (v t / 65536 ^ (c + 1)))) := by
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    conv_lhs => rw [hdecomp (v t)]
    ring
  have hlo : (∑ t ∈ s, w t * (v t % 65536 ^ c)) / 65536 ^ c = 0 :=
    Nat.div_eq_of_lt (mod_pow_lt_of_lanes_le s w v hsum c)
  have hpos : 0 < 65536 ^ c := pow_pos (by norm_num) c
  rw [hrew, Nat.add_mul_div_left _ _ hpos, hlo, zero_add, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hsum c))

private lemma spread22_lane_le_70 (limbIdx : Fin 3) (o : Option ℕ) (j : ℕ) :
    (getOptSpreadLimb (limbOfFin3 limbIdx) o / 65536 ^ j) % 65536 ≤ 70 := by
  cases o with
  | none =>
    rw [getOptSpreadLimb, Nat.zero_div, Nat.zero_mod]
    omega
  | some idx =>
    by_cases hj : j < 22
    · by_cases hidx : idx < 66
      · have heq := spread22_lane_eq limbIdx ⟨idx, hidx⟩ ⟨j, hj⟩
        have hlt := witnessInvEntryNat_lt ⟨idx, hidx⟩ ⟨22 * limbIdx.1 + j, by omega⟩
        dsimp only at heq
        rw [getOptSpreadLimb, heq]
        exact Nat.le_of_lt_succ hlt
      · have hlen := limbOfFin3_length limbIdx
        have hget : (limbOfFin3 limbIdx).getD idx 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        rw [getOptSpreadLimb, hget, spread22BytesTo16_zero, Nat.zero_div, Nat.zero_mod]
        omega
    · have hlt352 : getOptSpreadLimb (limbOfFin3 limbIdx) (some idx) < 65536 ^ 22 := by
        by_cases hidx : idx < 66
        · exact getOptSpreadLimb_lt_pow22 limbIdx ⟨idx, hidx⟩
        · have hlen := limbOfFin3_length limbIdx
          have hget : (limbOfFin3 limbIdx).getD idx 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
          rw [getOptSpreadLimb, hget, spread22BytesTo16_zero]
          norm_num
      have hdiv0 : getOptSpreadLimb (limbOfFin3 limbIdx) (some idx) / 65536 ^ j = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hlt352 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hdiv0, Nat.zero_mod]
      omega

private lemma rowSimdComb22_lane_eq (limbIdx : Fin 3) (p : UpperPair12) (c : Fin 22) :
    ((rowSimdComb22 (limbOfFin3 limbIdx) p / 65536 ^ c.1) % 65536 : ℕ) =
      ∑ m : Fin 4, ∑ ax : Fin 3,
        (rowTermCoeff71Nat p m ax *
          (match sliceVarIdx (pairFourBeads p m).1 ax with
            | none => 0
            | some r => witnessInvEntryNat r ⟨22 * limbIdx.1 + c.1, by omega⟩) +
        ((71 - rowTermCoeff71Nat p m ax) % 71) *
          (match sliceVarIdx (pairFourBeads p m).2 ax with
            | none => 0
            | some r => witnessInvEntryNat r ⟨22 * limbIdx.1 + c.1, by omega⟩)) := by
  set limb := limbOfFin3 limbIdx
  let ι := Fin 4 × Fin 3 × Bool
  let w : ι → ℕ := fun ⟨m, ax, b⟩ ↦
    if b then rowTermCoeff71Nat p m ax else (71 - rowTermCoeff71Nat p m ax) % 71
  let v : ι → ℕ := fun ⟨m, ax, b⟩ ↦
    if b then getOptSpreadLimb limb (sliceVarIdxNat (pairFourBeads p m).1.1 ax.1)
    else getOptSpreadLimb limb (sliceVarIdxNat (pairFourBeads p m).2.1 ax.1)
  have hcomb_eq : rowSimdComb22 limb p = ∑ t : ι, w t * v t := by
    simp only [rowSimdComb22, ι, Fintype.sum_prod_type, Fintype.sum_bool, w, v, Bool.false_eq_true,
      ite_true, ite_false]
  have hbound : ∀ j : ℕ, ∑ t : ι, w t * ((v t / 65536 ^ j) % 65536) ≤ 65535 := by
    intro j
    have hpair_le (m : Fin 4) (ax : Fin 3) :
        w (m, ax, true) * ((v (m, ax, true) / 65536 ^ j) % 65536) +
          w (m, ax, false) * ((v (m, ax, false) / 65536 ^ j) % 65536) ≤ 71 * 70 := by
      have hv1 := spread22_lane_le_70 limbIdx (sliceVarIdxNat (pairFourBeads p m).1.1 ax.1) j
      have hv2 := spread22_lane_le_70 limbIdx (sliceVarIdxNat (pairFourBeads p m).2.1 ax.1) j
      have hw_sum : w (m, ax, true) + w (m, ax, false) ≤ 71 := by
        dsimp [w]; have := rowTermCoeff71Nat_lt p m ax; omega
      dsimp [v, limb] at hv1 hv2 ⊢
      nlinarith
    rw [show ∑ t : ι, w t * ((v t / 65536 ^ j) % 65536) =
      ∑ m : Fin 4, ∑ ax : Fin 3,
        (w (m, ax, true) * ((v (m, ax, true) / 65536 ^ j) % 65536) +
          w (m, ax, false) * ((v (m, ax, false) / 65536 ^ j) % 65536)) by
      simp only [ι, Fintype.sum_prod_type, Fintype.sum_bool]]
    exact (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun ax _ ↦ hpair_le m ax).trans
      (by norm_num)
  rw [hcomb_eq, div_pow_mod_eq_lane_sum Finset.univ w v hbound c.1]
  simp only [ι, Fintype.sum_prod_type, Fintype.sum_bool, w, v, Bool.false_eq_true, ite_true,
    ite_false]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ax _ ↦ ?_
  have hopt_lane (k : Fin 24) :
      (getOptSpreadLimb limb (sliceVarIdxNat k.1 ax.1) / 65536 ^ c.1) % 65536 =
        match sliceVarIdx k ax with
        | none => 0
        | some r => witnessInvEntryNat r ⟨22 * limbIdx.1 + c.1, by omega⟩ := by
    rw [sliceVarIdxNat_eq]
    cases h : sliceVarIdx k ax with
    | none => simp [getOptSpreadLimb]
    | some r =>
      simp only [Option.map_some, getOptSpreadLimb]
      exact spread22_lane_eq limbIdx r c
  rw [hopt_lane (pairFourBeads p m).1, hopt_lane (pairFourBeads p m).2]

private def witnessCofMod71 (p : UpperPair12) (m : Fin 4) : ZMod 71 :=
  let qVal : Fin 4 → ZMod 71 := fun m' ↦
    let ab := pairFourBeads p m'
    ∑ c : Fin 3, ((witnessBeadInt ab.1 c - witnessBeadInt ab.2 c : ℤ) : ZMod 71) ^ 2
  match m with
  | 0 => (qVal 1 * qVal 2 * qVal 3) ^ 2
  | 1 => (qVal 0 * qVal 2 * qVal 3) ^ 2
  | 2 => (qVal 0 * qVal 1 * qVal 3) ^ 2
  | 3 => (qVal 0 * qVal 1 * qVal 2) ^ 2

private lemma witnessCofInt_cast_zmod71 (p : UpperPair12) (m : Fin 4) :
    (witnessCofInt p m : ZMod 71) = witnessCofMod71 p m := by
  fin_cases m <;>
    simp [witnessCofInt, witnessDistSqInt, witnessCofMod71]

private lemma rowTermCoeff71Nat_coe (p : UpperPair12) (m : Fin 4) (ax : Fin 3) :
    ((rowTermCoeff71Nat p m ax : ℕ) : ZMod 71) =
      -(witnessCofMod71 p m * (2 * ((witnessBeadInt (pairFourBeads p m).1 ax -
          witnessBeadInt (pairFourBeads p m).2 ax : ℤ) : ZMod 71))) := by
  revert ax m p
  decide

private lemma zmod71_cast_71 : ((71 : ℕ) : ZMod 71) = 0 := by
  decide

/-- Lexicographic bijection `UpperPair12 ≃ Fin 66`. -/
noncomputable def upperPairLexEquiv : UpperPair12 ≃ Fin 66 :=
  Equiv.ofBijective upperPairLexIdx upperPairLexIdx_bijective

/-- Square `66 × 66` cleared-denominator Jacobian matrix at `witnessSliceInt`. -/
noncomputable def clearedWitnessJacMatInt : Matrix (Fin 66) (Fin 66) ℤ :=
  Matrix.of fun row col ↦ clearedWitnessJacInt (upperPairLexEquiv.symm row) col

/-- Entrywise evaluation of `clearedWitnessJacMatInt`. -/
@[simp]
theorem clearedWitnessJacMatInt_apply (row col : Fin 66) :
    clearedWitnessJacMatInt row col = clearedWitnessJacInt (upperPairLexEquiv.symm row) col := by
  rfl

private lemma clearedWitnessJacInt_cast_zmod71 (p : UpperPair12) (col : Fin 66) :
    (clearedWitnessJacInt p col : ZMod 71) =
      ∑ m : Fin 4, ∑ ax : Fin 3,
        -(witnessCofMod71 p m *
            (2 * ((witnessBeadInt (pairFourBeads p m).1 ax -
                witnessBeadInt (pairFourBeads p m).2 ax : ℤ) : ZMod 71))) *
          ((if sliceVarIdx (pairFourBeads p m).1 ax = some col then (1 : ZMod 71) else 0) -
           (if sliceVarIdx (pairFourBeads p m).2 ax = some col then (1 : ZMod 71) else 0)) := by
  rw [clearedWitnessJacInt, Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Int.cast_mul, Int.cast_neg, witnessCofInt_cast_zmod71, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ax _ ↦ ?_
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, apply_ite (Int.cast (R := ZMod 71)),
    Int.cast_one, Int.cast_zero]
  ring

/-- Over `ZMod 71`, `clearedWitnessJacMatInt` multiplied on the right by `witnessInvMat71` equals
the `66 × 66` identity matrix. -/
private theorem clearedWitnessJacMat_mul_inv_mod71 :
    clearedWitnessJacMatInt.map (Int.cast : ℤ → ZMod 71) * witnessInvMat71 = 1 := by
  apply Matrix.ext
  intro row colB
  set p : UpperPair12 := upperPairLexEquiv.symm row
  have hp_idx : upperPairLexIdx p = row := by
    change upperPairLexEquiv p = row
    exact upperPairLexEquiv.apply_symm_apply row
  have hsum_opt (o : Option (Fin 66)) :
      (∑ col : Fin 66,
        (if o = some col then (1 : ZMod 71) else 0) * witnessInvMat71 col colB) =
      match o with
      | none => 0
      | some r => (witnessInvEntryNat r colB : ZMod 71) := by
    cases o with
    | none => simp
    | some r =>
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left rfl, one_mul]
        rfl
      · intro col _ hne
        rw [ite_eq_right (fun h ↦ hne (Option.some.inj h.symm)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hlhs :
      (clearedWitnessJacMatInt.map (Int.cast : ℤ → ZMod 71) * witnessInvMat71) row colB =
        ∑ m : Fin 4, ∑ ax : Fin 3,
          (((rowTermCoeff71Nat p m ax : ℕ) : ZMod 71) *
            (match sliceVarIdx (pairFourBeads p m).1 ax with
              | none => 0
              | some r => (witnessInvEntryNat r colB : ZMod 71)) +
          ((((71 - rowTermCoeff71Nat p m ax) % 71 : ℕ) : ZMod 71)) *
            (match sliceVarIdx (pairFourBeads p m).2 ax with
              | none => 0
              | some r => (witnessInvEntryNat r colB : ZMod 71))) := by
    have hp : upperPairLexEquiv.symm row = p := rfl
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, clearedWitnessJacMatInt_apply, hp]
    simp_rw [clearedWitnessJacInt_cast_zmod71 p _, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    have hneg_cast : ((((71 - rowTermCoeff71Nat p m ax) % 71 : ℕ) : ZMod 71)) =
        -((rowTermCoeff71Nat p m ax : ℕ) : ZMod 71) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (rowTermCoeff71Nat_lt p m ax)),
        zmod71_cast_71, zero_sub]
    rw [hneg_cast, ← rowTermCoeff71Nat_coe p m ax]
    simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, hsum_opt]
    ring
  have hrow_ok := checkAllRowsMod71_true p
  simp only [checkOneRowMod71, Bool.and_eq_true] at hrow_ok
  rcases hrow_ok with ⟨⟨hok0, hok1⟩, hok2⟩
  rw [hlhs, Matrix.one_apply]
  have hcast_lane (limbIdx : Fin 3) (c : Fin 22) (hcol : 22 * limbIdx.1 + c.1 = colB.1) :
      (∑ m : Fin 4, ∑ ax : Fin 3,
        (((rowTermCoeff71Nat p m ax : ℕ) : ZMod 71) *
          (match sliceVarIdx (pairFourBeads p m).1 ax with
            | none => 0
            | some r => (witnessInvEntryNat r colB : ZMod 71)) +
        ((((71 - rowTermCoeff71Nat p m ax) % 71 : ℕ) : ZMod 71)) *
          (match sliceVarIdx (pairFourBeads p m).2 ax with
            | none => 0
            | some r => (witnessInvEntryNat r colB : ZMod 71)))) =
      (((rowSimdComb22 (limbOfFin3 limbIdx) p / 65536 ^ c.1) % 65536 % 71 : ℕ) : ZMod 71) := by
    rw [ZMod.natCast_mod, rowSimdComb22_lane_eq limbIdx p c]
    have hcol_eq : (⟨22 * limbIdx.1 + c.1, by omega⟩ : Fin 66) = colB := Fin.ext hcol
    rw [hcol_eq]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ax _ ↦ ?_
    cases sliceVarIdx (pairFourBeads p m).1 ax <;>
      cases sliceVarIdx (pairFourBeads p m).2 ax <;> simp
  by_cases hc0 : colB.1 < 22
  · rw [hcast_lane 0 ⟨colB.1, hc0⟩ (by simp)]
    dsimp only [limbOfFin3]
    rw [check22LanesMod71_spec 22 0 (upperPairLexIdx p).1 _ colB.1 hc0 hok0]
    simp [hp_idx, Fin.ext_iff]
  · by_cases hc1 : colB.1 < 44
    · rw [hcast_lane 1 ⟨colB.1 - 22, by omega⟩ (by dsimp; omega)]
      dsimp only [limbOfFin3]
      rw [check22LanesMod71_spec 22 22 (upperPairLexIdx p).1 _ (colB.1 - 22) (by omega) hok1]
      have hadd : 22 + (colB.1 - 22) = colB.1 := by omega
      simp [hadd, hp_idx, Fin.ext_iff]
    · rw [hcast_lane 2 ⟨colB.1 - 44, by omega⟩ (by dsimp; omega)]
      dsimp only [limbOfFin3]
      rw [check22LanesMod71_spec 22 44 (upperPairLexIdx p).1 _ (colB.1 - 44) (by omega) hok2]
      have hadd : 44 + (colB.1 - 44) = colB.1 := by omega
      simp [hadd, hp_idx, Fin.ext_iff]

/-- The `66 × 66` cleared-denominator integer Jacobian at `witnessSliceInt` has nonzero determinant
over `ℤ` (certified by invertibility modulo `71`). -/
theorem det_clearedWitnessJacMatInt_ne_zero :
    clearedWitnessJacMatInt.det ≠ 0 := by
  have hz71 : (0 : ZMod 71) ≠ 1 := by decide
  intro hdet0
  have hmap : clearedWitnessJacMatInt.map (Int.cast : ℤ → ZMod 71) =
      (Int.castRingHom (ZMod 71)).mapMatrix clearedWitnessJacMatInt := by
    ext i j; rfl
  have hmod : (clearedWitnessJacMatInt.map (Int.cast : ℤ → ZMod 71)).det = 0 := by
    rw [hmap, ← RingHom.map_det, hdet0, map_zero]
  have hmul := congrArg Matrix.det clearedWitnessJacMat_mul_inv_mod71
  rw [Matrix.det_mul, hmod, zero_mul, Matrix.det_one] at hmul
  exact hz71 hmul

/-! ### Three-Dimensional Affine Span (Non-Coplanarity) of `12`-Locus Configurations -/

/-- Set of all `24` bead positions `{x_0, y_0, …, x_{11}, y_{11}} ⊆ ℝ³` of a `12`-locus diploid
configuration `q : Config12`. -/
def allBeads12 (q : Config12) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin 12, {(q i).1, (q i).2}

/-- Definitional unfolding of `allBeads12`. -/
theorem allBeads12_def (q : Config12) :
    allBeads12 q = ⋃ i : Fin 12, {(q i).1, (q i).2} := by
  rfl

/-- Signed volume (`3 × 3` determinant) of the initial four-bead tetrahedron
`[y_0 - x_0, x_1 - x_0, y_1 - x_0]`. -/
noncomputable def initialTetraDet (q : Config12) : ℝ :=
  (Matrix.of ![((q 0).2 - (q 0).1).ofLp, ((q 1).1 - (q 0).1).ofLp,
    ((q 1).2 - (q 0).1).ofLp]).det

/-- Definitional unfolding of `initialTetraDet`. -/
theorem initialTetraDet_def (q : Config12) :
    initialTetraDet q =
      (Matrix.of ![((q 0).2 - (q 0).1).ofLp, ((q 1).1 - (q 0).1).ofLp,
        ((q 1).2 - (q 0).1).ofLp]).det := by
  rfl

/-- Whenever `initialTetraDet q ≠ 0`, the `24` beads of `q` have full `3`-dimensional vector span
in `ℝ³`. -/
theorem vectorSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero {q : Config12}
    (hdet : initialTetraDet q ≠ 0) :
    vectorSpan ℝ (allBeads12 q) = ⊤ := by
  let v0 : EuclideanSpace ℝ (Fin 3) := (q 0).2 - (q 0).1
  let v1 : EuclideanSpace ℝ (Fin 3) := (q 1).1 - (q 0).1
  let v2 : EuclideanSpace ℝ (Fin 3) := (q 1).2 - (q 0).1
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v0.ofLp, v1.ofLp, v2.ofLp]
  have hM_det : IsUnit M.det := Ne.isUnit hdet
  have hmem00 : (q 0).1 ∈ allBeads12 q := Set.mem_iUnion.2 ⟨0, by simp⟩
  have hv0 : v0 ∈ vectorSpan ℝ (allBeads12 q) :=
    vsub_mem_vectorSpan ℝ (Set.mem_iUnion.2 ⟨0, by simp⟩) hmem00
  have hv1 : v1 ∈ vectorSpan ℝ (allBeads12 q) :=
    vsub_mem_vectorSpan ℝ (Set.mem_iUnion.2 ⟨1, by simp⟩) hmem00
  have hv2 : v2 ∈ vectorSpan ℝ (allBeads12 q) :=
    vsub_mem_vectorSpan ℝ (Set.mem_iUnion.2 ⟨1, by simp⟩) hmem00
  rw [eq_top_iff]
  intro w _
  let coeff : Fin 3 → ℝ := M⁻¹.vecMul w.ofLp
  have hmul : M.vecMul coeff = w.ofLp := by
    change (M⁻¹.vecMul w.ofLp) ᵥ* M = w.ofLp
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM_det, Matrix.vecMul_one]
  have hw_eq : w = coeff 0 • v0 + coeff 1 • v1 + coeff 2 • v2 := by
    apply WithLp.ofLp_injective 2
    ext c
    have hc := congrFun hmul c
    simpa [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc] using hc.symm
  rw [hw_eq]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hv0) (Submodule.smul_mem _ _ hv1))
    (Submodule.smul_mem _ _ hv2)

/-- Whenever `initialTetraDet q ≠ 0`, the `24` beads of `q` affinely span `ℝ³`. -/
theorem affineSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero {q : Config12}
    (hdet : initialTetraDet q ≠ 0) :
    affineSpan ℝ (allBeads12 q) = ⊤ := by
  have hdir : (affineSpan ℝ (allBeads12 q)).direction = ⊤ := by
    rw [direction_affineSpan, vectorSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero hdet]
  have hp0 : (q 0).1 ∈ affineSpan ℝ (allBeads12 q) :=
    subset_affineSpan ℝ _ (Set.mem_iUnion.2 ⟨0, by simp⟩)
  rw [eq_top_iff]
  intro x _
  have hx : (x -ᵥ (q 0).1) +ᵥ (q 0).1 ∈ affineSpan ℝ (allBeads12 q) :=
    AffineSubspace.vadd_mem_of_mem_direction (by rw [hdir]; trivial) hp0
  simpa [vsub_vadd] using hx

/-- Whenever `initialTetraDet q ≠ 0`, the `24` beads of `q` are not coplanar (`¬ Coplanar ℝ`). -/
theorem not_coplanar_allBeads12_of_initialTetraDet_ne_zero {q : Config12}
    (hdet : initialTetraDet q ≠ 0) :
    ¬ Coplanar ℝ (allBeads12 q) := by
  rw [coplanar_iff_finrank_le_two, vectorSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero hdet,
    finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  omega

/-- On `witnessConfig12`, the initial four-bead determinant equals `1`. -/
theorem initialTetraDet_witnessConfig12 : initialTetraDet witnessConfig12 = 1 := by
  have hbead (k : Fin 24) (c : Fin 3) :
      sliceBeadCoord witnessSliceCoords k c = (witnessBeadInt k c : ℝ) := by
    rw [witnessSliceCoords_def, sliceBeadCoord_map Int.cast Int.cast_zero,
      sliceBeadCoord_witnessSliceInt]
  rw [initialTetraDet_def, Matrix.det_fin_three]
  simp only [witnessConfig12_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead, Function.comp_apply,
    Fin.succ_zero_eq_one, PiLp.sub_apply, sliceEmbed_apply_fst,
    sliceEmbed_apply_snd, hbead]
  norm_num [witnessBeadInt]

/-- The `24` beads of `witnessConfig12` affinely span `ℝ³`. -/
theorem affineSpan_allBeads12_witnessConfig12 :
    affineSpan ℝ (allBeads12 witnessConfig12) = ⊤ :=
  affineSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero
    (by rw [initialTetraDet_witnessConfig12]; exact one_ne_zero)

/-- The `24` beads of `witnessConfig12` are non-coplanar in `ℝ³`. -/
theorem not_coplanar_allBeads12_witnessConfig12 :
    ¬ Coplanar ℝ (allBeads12 witnessConfig12) :=
  not_coplanar_allBeads12_of_initialTetraDet_ne_zero
    (by rw [initialTetraDet_witnessConfig12]; exact one_ne_zero)

end Papers.arxiv_2301_11764
