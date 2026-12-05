module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuele Santoprete, "Some Polynomial
   Conditions of Cyclic Quadrilaterals, Tilted Kites and Other Quadrilaterals",
   arXiv:2302.10071, https://arxiv.org/abs/2302.10071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import PaperLib.Geometry.Metric.MengerEmbedding.Basic
public import PaperLib.Geometry.Polygon.Quadrilateral
public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Basic

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cayley–Menger Determinants, Quadrilateral Laws, and Polynomial Identities

Foundational distance polynomials, Euclidean quadrilateral identities, Rabinowitsch radical
membership, and polynomial identities for cyclic quadrilaterals, tilted kites, and Gröbner-derived
configurations from Manuele Santoprete's preprint `arXiv:2302.10071`.

## Main declarations

* **Cayley–Menger determinant and planarity**:
  `cayleyMengerMatrix5`, `cayleyMengerPoly`, `cayleyMengerPoly_eq`, `cayleyMengerPolyPts`,
  `cayleyMengerPoly_dist_eq_abstractCayleyMengerDet`,
  `cayleyMengerPoly_dist_eq_cayleyMengerDet`,
  `cayleyMengerPoly_dist_eq_288_mul_volume_sq`,
  `cayleyMengerPoly_dist_eq_zero_of_mem_affineSubspace`,
  `cayleyMengerPoly_eq_zero_of_planar`, `cayleyMengerPoly_eq_zero_of_fin_two`.
* **Euler's quadrilateral theorem and the generalized quadrilateral theorem**:
  `euler_quadrilateral_law`, `generalized_quadrilateral_theorem`.
* **Rabinowitsch radical membership**:
  `adjoinedRabinowitschIdeal`, `mem_radical_span_iff_one_mem_rabinowitschIdeal`,
  `mem_radical_span_iff_one_mem_adjoined`.
* **Cyclic quadrilateral polynomials**:
  `pechP`, `pechQ`, `pechS`, `pechK`, `pechR`, `pechW`, point-evaluated `*Pts` wrappers,
  and identities `pech_identity1`, `pech_identity1_div_two`, `pech_identity2`, `pech_identity3`.
* **Tilted kite polynomials and Erratum 1**:
  `tiltedKT`, `tiltedPT`, `tiltedQT`, `tiltedRT`, `tiltedST`, `tiltedWT`, `tiltedWTCorr`,
  point-evaluated `*Pts` wrappers, `tilted_identityT`, `tilted_identity_S`,
  `tilted_identity_W_discrepancy`, `tilted_identity_W_counterexample`, `tilted_identity_WCorr`.
* **Symmetric and Gröbner-derived polynomials**:
  `symK1`, `symR1`, `groebnerKG`, `groebnerQG`, `groebnerRG`, point-evaluated `*Pts` wrappers,
  `sym_identity1`, `sym_identity2`, `sym_identity_add`, `sym_identity_sum_sq`, `groebnerKG_eq`,
  `groebner_identity_ring`, `groebner_identity`.
* **Algebraic Heron and Brahmagupta bridge identities**:
  `brahmaguptaFactor`, `heronPoly`, `tiltedGamma`, `pechPQ_add_pechR_mul_sq`,
  `pechPQ_add_symR1_mul_sq`, `tiltedPTQT_add_tiltedRT_mul_sq`, `heronPoly_mod_pechK_left`,
  `heronPoly_mod_pechK_right`, `heronPoly_mod_symK1_left`, `heronPoly_mod_symK1_right`,
  `heronPoly_mod_tiltedKT_left`, `heronPoly_mod_tiltedKT_right`, `f_sq_mul_pechK_pechR`,
  `heron_ABD_brah`, `heron_BCD_brah`, `e_sq_mul_tiltedKT_tiltedRT`, `heron_ABC_tiltedGamma`,
  `heron_ACD_tiltedGamma`, and `tiltedKT_bc_sub_ad_factor`.

## Source correspondence

* `cyclic-reorganized.tex`:
  - Section 2 (`Preliminaries`): Cayley–Menger determinant (`CM`), 3-simplex volume and planarity,
    Euler's quadrilateral theorem, Generalized quadrilateral theorem, and Radical Membership.
  - Section 3 (`Some Polynomial Expressions and Cyclic Quadrilaterals`): `P`, `Q`, `S`, `K`, `R`,
    `W` and the three polynomial identities relating them to `CM`.
  - Section 4 (`Polynomials Conditions for Tilted Kites`): `K_T`, `P_T`, `Q_T`, `R_T`, `S_T`,
    `W_T` and their algebraic identities.
  - Section 5 (`Finding Additional Polynomial conditions`): `K_1`, `R_1`, `K_G`, `Q_G`, `R_G` and
    their identities with `CM`.

## Formalization Notes

* **Erratum 1** (lines 613–614 and 619 of `cyclic-reorganized.tex`): the stated polynomial `W_T`
  has `-ac(-a^2+b^2-c^2+d^2+e^2+f^2)` in its first term, yielding
  `-P_T W_T + S_T^2 + CM/2 = 2 a c (-a^2+b^2-c^2+d^2+e^2+f^2) P_T` (`16 ≠ 0` on the unit square).
  Flipping the sign of the first term gives `tiltedWTCorr`, for which `-P_T W_T^{corr} + S_T^2 +
  CM/2 = 0` holds identically.
-/

@[expose] public section

namespace Papers.arxiv_2302_10071

/-! ### 1. Cayley–Menger Matrix, Determinant, Volume, and Planarity -/

section CayleyMenger

open PaperLib

/-- The bordered `5 × 5` Cayley–Menger matrix associated with six formal distances `a, b, c, d,
e, f` representing `|AB|, |BC|, |CD|, |DA|, |AC|, |BD|` respectively. -/
def cayleyMengerMatrix5 {R : Type*} [CommRing R] (a b c d e f : R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of
    ![![0, 1, 1, 1, 1],
      ![1, 0, a ^ 2, e ^ 2, d ^ 2],
      ![1, a ^ 2, 0, b ^ 2, f ^ 2],
      ![1, e ^ 2, b ^ 2, 0, c ^ 2],
      ![1, d ^ 2, f ^ 2, c ^ 2, 0]]

/-- Definitional expansion of `cayleyMengerMatrix5`. -/
theorem cayleyMengerMatrix5_def {R : Type*} [CommRing R] (a b c d e f : R) :
    cayleyMengerMatrix5 a b c d e f =
      Matrix.of
        ![![0, 1, 1, 1, 1],
          ![1, 0, a ^ 2, e ^ 2, d ^ 2],
          ![1, a ^ 2, 0, b ^ 2, f ^ 2],
          ![1, e ^ 2, b ^ 2, 0, c ^ 2],
          ![1, d ^ 2, f ^ 2, c ^ 2, 0]] := rfl

@[simp, grind =]
theorem cayleyMengerMatrix5_diag {R : Type*} [CommRing R] (a b c d e f : R) (i : Fin 5) :
    cayleyMengerMatrix5 a b c d e f i i = 0 := by
  fin_cases i <;> rfl

/-- The `5 × 5` Cayley–Menger matrix is symmetric. -/
theorem isSymm_cayleyMengerMatrix5 {R : Type*} [CommRing R] (a b c d e f : R) :
    (cayleyMengerMatrix5 a b c d e f).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Ring homomorphisms commute entrywise with `cayleyMengerMatrix5`. -/
@[simp, grind =]
theorem map_cayleyMengerMatrix5 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c d e f : R) :
    (cayleyMengerMatrix5 a b c d e f).map φ =
      cayleyMengerMatrix5 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayleyMengerMatrix5]

/-- The Cayley–Menger determinant polynomial `CM` in six distances `a, b, c, d, e, f`. -/
def cayleyMengerPoly {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (cayleyMengerMatrix5 a b c d e f).det

/-- Definitional expansion of `cayleyMengerPoly`. -/
theorem cayleyMengerPoly_def {R : Type*} [CommRing R] (a b c d e f : R) :
    cayleyMengerPoly a b c d e f = (cayleyMengerMatrix5 a b c d e f).det := rfl

/-- Ring homomorphisms preserve `cayleyMengerPoly`. -/
@[simp, grind =]
theorem map_cayleyMengerPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c d e f : R) :
    φ (cayleyMengerPoly a b c d e f) =
      cayleyMengerPoly (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  rw [cayleyMengerPoly_def, RingHom.map_det, RingHom.mapMatrix_apply, map_cayleyMengerMatrix5,
    cayleyMengerPoly_def]

/-- Explicit polynomial expansion of the `5 × 5` Cayley–Menger determinant over any commutative
ring. -/
theorem cayleyMengerPoly_eq {R : Type*} [CommRing R] (a b c d e f : R) :
    cayleyMengerPoly a b c d e f =
      2 * (a ^ 2 * c ^ 2 * (-a ^ 2 - c ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        b ^ 2 * d ^ 2 * (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) +
        e ^ 2 * f ^ 2 * (a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) -
        a ^ 2 * b ^ 2 * e ^ 2 - b ^ 2 * c ^ 2 * f ^ 2 -
        c ^ 2 * d ^ 2 * e ^ 2 - d ^ 2 * a ^ 2 * f ^ 2) := by
  rw [cayleyMengerPoly_def, cayleyMengerMatrix5_def, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp_rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

/-- The Cayley–Menger determinant evaluated on the six pairwise distances of four points `A, B,
C, D` in a pseudometric space. -/
noncomputable def cayleyMengerPolyPts {P : Type*} [PseudoMetricSpace P] (A B C D : P) : ℝ :=
  cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Definitional expansion of `cayleyMengerPolyPts`. -/
theorem cayleyMengerPolyPts_def {P : Type*} [PseudoMetricSpace P] (A B C D : P) :
    cayleyMengerPolyPts A B C D =
      cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

/-- Isometries preserve `cayleyMengerPolyPts`. -/
@[simp]
theorem cayleyMengerPolyPts_map {P P' : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P']
    {φ : P → P'} (hφ : Isometry φ) (A B C D : P) :
    cayleyMengerPolyPts (φ A) (φ B) (φ C) (φ D) = cayleyMengerPolyPts A B C D := by
  simp [cayleyMengerPolyPts_def, hφ.dist_eq]

/-- Bridge between `cayleyMengerPoly` on four points' pairwise distances and
`EuclideanGeometry.abstractCayleyMengerDet`. -/
theorem cayleyMengerPoly_dist_eq_abstractCayleyMengerDet {P : Type*} [PseudoMetricSpace P]
    (A B C D : P) :
    cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) =
      EuclideanGeometry.abstractCayleyMengerDet
        (fun i j : Fin 4 ↦ dist (![A, B, C, D] i) (![A, B, C, D] j) ^ 2) := by
  let e : Fin 5 ≃ Option (Fin 4) :=
    { toFun := ![none, some 0, some 1, some 2, some 3]
      invFun := Option.rec (0 : Fin 5) Fin.succ
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun a ↦ by
        rcases a with _ | i
        · rfl
        · fin_cases i <;> rfl }
  have hsub :
      (EuclideanGeometry.abstractCayleyMengerMatrix
        (fun i j : Fin 4 ↦ dist (![A, B, C, D] i) (![A, B, C, D] j) ^ 2)).submatrix e e =
        cayleyMengerMatrix5 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, cayleyMengerMatrix5, dist_comm]
  rw [cayleyMengerPoly_def, ← hsub, Matrix.det_submatrix_equiv_self,
    EuclideanGeometry.abstractCayleyMengerDet_def]

/-- Bridge between `cayleyMengerPoly` on the vertices of a `3`-simplex and
`Affine.Simplex.cayleyMengerDet`. -/
theorem cayleyMengerPoly_dist_eq_cayleyMengerDet {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Simplex ℝ P 3) :
    cayleyMengerPoly (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
        (dist (T.points 2) (T.points 3)) (dist (T.points 3) (T.points 0))
        (dist (T.points 0) (T.points 2)) (dist (T.points 1) (T.points 3)) =
      T.cayleyMengerDet := by
  have hpts : ![T.points 0, T.points 1, T.points 2, T.points 3] = T.points := by
    ext i
    fin_cases i <;> rfl
  rw [cayleyMengerPoly_dist_eq_abstractCayleyMengerDet, hpts]
  exact EuclideanGeometry.abstractCayleyMengerDet_dist_sq_eq_cayleyMengerDet T

/-- Three-dimensional Cayley–Menger volume formula for a `3`-simplex `T`:
`CM = 288 * T.volume ^ 2`. -/
theorem cayleyMengerPoly_dist_eq_288_mul_volume_sq {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Simplex ℝ P 3) :
    cayleyMengerPoly (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
        (dist (T.points 2) (T.points 3)) (dist (T.points 3) (T.points 0))
        (dist (T.points 0) (T.points 2)) (dist (T.points 1) (T.points 3)) =
      288 * T.volume ^ 2 := by
  rw [cayleyMengerPoly_dist_eq_cayleyMengerDet, Affine.Simplex.cayleyMengerDet_three]

/-- Nonnegativity of `cayleyMengerPoly` for any four points in a Euclidean affine space. -/
theorem cayleyMengerPoly_dist_nonneg {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C D : P) :
    0 ≤ cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := by
  let p : Fin 4 → P := ![A, B, C, D]
  rw [cayleyMengerPoly_dist_eq_abstractCayleyMengerDet]
  rw [EuclideanGeometry.abstractCayleyMengerDet_eq_centeredGramMatrix_det
    (fun i ↦ by simp) (fun i j ↦ by rw [dist_comm]) (0 : Fin 4) (k := 3) rfl]
  rw [EuclideanGeometry.centeredGramMatrix_dist_sq_eq_gram p 0]
  have hpsd := Matrix.posSemidef_gram ℝ (fun i : {i : Fin 4 // i ≠ 0} ↦ p i.1 -ᵥ p 0)
  have hdet := hpsd.det_nonneg
  norm_num at *
  positivity

/-- Euler's four-point planarity relation in any Euclidean affine space: if four points lie in a
finite-dimensional affine subspace of dimension at most `2`, their Cayley–Menger determinant
vanishes. -/
theorem cayleyMengerPoly_dist_eq_zero_of_mem_affineSubspace {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {S : AffineSubspace ℝ P} [Module.Finite ℝ S.direction]
    (hdim : Module.finrank ℝ S.direction ≤ 2) {A B C D : P}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) :
    cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) = 0 := by
  let p : Fin 4 → P := ![A, B, C, D]
  let v : {i : Fin 4 // i ≠ 0} → V := fun i ↦ p i.1 -ᵥ p 0
  rw [cayleyMengerPoly_dist_eq_abstractCayleyMengerDet]
  rw [EuclideanGeometry.abstractCayleyMengerDet_eq_centeredGramMatrix_det
    (fun i ↦ by simp) (fun i j ↦ by rw [dist_comm]) (0 : Fin 4) (k := 3) rfl]
  rw [EuclideanGeometry.centeredGramMatrix_dist_sq_eq_gram p 0]
  have hv_mem : ∀ i : {i : Fin 4 // i ≠ 0}, v i ∈ S.direction := by
    rintro ⟨i, _⟩
    apply AffineSubspace.vsub_mem_direction
    · fin_cases i <;> simp [p, hA, hB, hC, hD]
    · exact hA
  have hnot_li : ¬ LinearIndependent ℝ v := by
    intro hv_li
    let w : {i : Fin 4 // i ≠ 0} → S.direction := fun i ↦ ⟨v i, hv_mem i⟩
    have hw_li : LinearIndependent ℝ w :=
      LinearIndependent.of_comp S.direction.subtype hv_li
    have hcard_le : Fintype.card {i : Fin 4 // i ≠ 0} ≤ Module.finrank ℝ S.direction :=
      hw_li.fintype_card_le_finrank
    have hcard : Fintype.card {i : Fin 4 // i ≠ 0} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {i : Fin 4 // i = 0} = 1 := Fintype.card_unique
      omega
    omega
  have hgram_det : (Matrix.gram ℝ v).det = 0 := by
    by_contra h
    exact hnot_li (Matrix.det_gram_ne_zero_iff_linearIndependent.mp h)
  simp [v, hgram_det]

/-- Four points lying in a 2-dimensional affine subspace of `ℝ³` satisfy the Euler four-point
planarity condition `CM = 0`. -/
theorem cayleyMengerPoly_eq_zero_of_planar (A B C D : EuclideanSpace ℝ (Fin 3))
    (hplanar : ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ D ∈ S ∧ Module.finrank ℝ S.direction ≤ 2) :
    cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) = 0 := by
  obtain ⟨S, hA, hB, hC, hD, hdim⟩ := hplanar
  exact cayleyMengerPoly_dist_eq_zero_of_mem_affineSubspace hdim hA hB hC hD

/-- Any four points in the Euclidean plane `ℝ²` satisfy `CM = 0`. -/
@[simp, grind =]
theorem cayleyMengerPoly_eq_zero_of_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    cayleyMengerPoly (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) = 0 := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction ≤ 2 := by
    rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  exact cayleyMengerPoly_dist_eq_zero_of_mem_affineSubspace hdim trivial trivial trivial trivial

/-- Point-evaluated planarity identity in `ℝ²`. -/
@[simp, grind =]
theorem cayleyMengerPolyPts_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    cayleyMengerPolyPts A B C D = 0 :=
  cayleyMengerPoly_eq_zero_of_fin_two A B C D

end CayleyMenger

/-! ### 2. Euler's Quadrilateral Law and the Generalized Quadrilateral Theorem -/

section QuadrilateralLaws

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

include V in
/-- **Euler's quadrilateral law**: in any Euclidean affine space, the difference between the sum
of squared side lengths and squared diagonal lengths equals four times the squared distance between
the diagonal midpoints. -/
theorem euler_quadrilateral_law (A B C D : P) :
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 -
        dist A C ^ 2 - dist B D ^ 2 =
      4 * dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2 := by
  let poly : Polygon P 4 := ⟨![A, B, C, D]⟩
  have h := Polygon.sum_edgeLength_sq_four_eq_diag_sq_add_four_mul_dist_midpoint_sq (V := V) poly
  rw [Fin.sum_univ_four] at h
  simp only [Polygon.edgeLength_def, poly, finRotate_apply, Fin.reduceAdd, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

include V in
/-- **Generalized quadrilateral theorem**: in any Euclidean affine space, the three opposite-edge
signed distance-squared combinations equal four times the squared distances between the three
pairs of opposite-edge midpoints. -/
theorem generalized_quadrilateral_theorem (A B C D : P) :
    (dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 -
        dist A C ^ 2 - dist B D ^ 2 =
      4 * dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2) ∧
    (-dist A B ^ 2 + dist B C ^ 2 - dist C D ^ 2 + dist D A ^ 2 +
        dist A C ^ 2 + dist B D ^ 2 =
      4 * dist (midpoint ℝ A B) (midpoint ℝ C D) ^ 2) ∧
    (dist A B ^ 2 - dist B C ^ 2 + dist C D ^ 2 - dist D A ^ 2 +
        dist A C ^ 2 + dist B D ^ 2 =
      4 * dist (midpoint ℝ B C) (midpoint ℝ A D) ^ 2) := by
  refine ⟨euler_quadrilateral_law A B C D, ?_, ?_⟩
  · have h2 := euler_quadrilateral_law A C B D
    rw [dist_comm C B] at h2
    linarith
  · have h3 := euler_quadrilateral_law A B D C
    rw [dist_comm D C, dist_comm C A, dist_comm A D, dist_comm (midpoint ℝ A D) (midpoint ℝ B C)]
      at h3
    linarith

end QuadrilateralLaws

/-! ### 3. Rabinowitsch Radical Membership Criterion -/

section RadicalMembership

/-- The adjoined Rabinowitsch ideal `⟨f₁, …, fₛ, 1 - y * f⟩` in `R[x₁, …, xₙ, y]`,
represented on `Fin (n + 1)` with the auxiliary variable `y = X (Fin.last n)`. -/
noncomputable def adjoinedRabinowitschIdeal {R : Type*} [CommRing R] {n s : ℕ}
    (generators : Fin s → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span
    (insert
      (1 - MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f)
      (Set.range fun i ↦ MvPolynomial.rename Fin.castSucc (generators i)))

/-- Definitional expansion of `adjoinedRabinowitschIdeal`. -/
theorem adjoinedRabinowitschIdeal_def {R : Type*} [CommRing R] {n s : ℕ}
    (generators : Fin s → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    adjoinedRabinowitschIdeal generators f =
      Ideal.span
        (insert
          (1 - MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f)
          (Set.range fun i ↦ MvPolynomial.rename Fin.castSucc (generators i))) := rfl

/-- The adjoined Rabinowitsch ideal equals the span of `Fin.snoc` appending `1 - y f` after the
renamed generators `f₁, …, fₛ`. -/
theorem adjoinedRabinowitschIdeal_eq_span_snoc {R : Type*} [CommRing R] {n s : ℕ}
    (generators : Fin s → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    adjoinedRabinowitschIdeal generators f =
      Ideal.span (Set.range (Fin.snoc
        (fun i ↦ MvPolynomial.rename Fin.castSucc (generators i))
        (1 - MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f))) := by
  rw [adjoinedRabinowitschIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last s, Fin.snoc_last _ _⟩
    · exact ⟨i.castSucc, Fin.snoc_castSucc _ _ i⟩
  · rintro ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · left; rw [Fin.snoc_last]
    · right; refine ⟨i, ?_⟩; rw [Fin.snoc_castSucc]

/-- Radical membership in `MvPolynomial (Fin n) R` via `MvPolynomial.rabinowitschIdeal`. -/
theorem mem_radical_span_iff_one_mem_rabinowitschIdeal {R : Type*} [CommRing R] {n s : ℕ}
    (generators : Fin s → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    f ∈ (Ideal.span (Set.range generators)).radical ↔
      (1 : MvPolynomial (Option (Fin n)) R) ∈
        MvPolynomial.rabinowitschIdeal (Ideal.span (Set.range generators)) f :=
  MvPolynomial.one_mem_rabinowitschIdeal_iff_mem_radical.symm

/-- **Rabinowitsch radical membership criterion** in `R[x₁, …, xₙ, y]`: `f ∈ √⟨f₁, …, fₛ⟩` if
and only if `1 ∈ ⟨f₁, …, fₛ, 1 - y f⟩`. -/
theorem mem_radical_span_iff_one_mem_adjoined {R : Type*} [CommRing R] {n s : ℕ}
    (generators : Fin s → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    f ∈ (Ideal.span (Set.range generators)).radical ↔
      (1 : MvPolynomial (Fin (n + 1)) R) ∈ adjoinedRabinowitschIdeal generators f := by
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := Option.rec (Fin.last n) Fin.castSucc
      invFun := Fin.lastCases none some
      left_inv := fun x ↦ by
        rcases x with _ | i <;> simp
      right_inv := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
  let Φ : MvPolynomial (Option (Fin n)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
    MvPolynomial.renameEquiv R e
  have he_none : e none = Fin.last n := rfl
  have he_some : (e ∘ Option.some : Fin n → Fin (n + 1)) = Fin.castSucc := rfl
  have hΦ_some (g : MvPolynomial (Fin n) R) :
      Φ (MvPolynomial.rename Option.some g) = MvPolynomial.rename Fin.castSucc g := by
    simp only [Φ, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename, he_some]
  have hΦ_rab :
      Φ (MvPolynomial.rabinowitschPoly f) =
        1 - MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f := by
    rw [MvPolynomial.rabinowitschPoly_def, map_sub, map_one, map_mul]
    simp only [Φ, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, he_none,
      MvPolynomial.rename_rename, he_some]
  have hmap :
      (MvPolynomial.rabinowitschIdeal (Ideal.span (Set.range generators)) f).map Φ.toRingHom =
        adjoinedRabinowitschIdeal generators f := by
    rw [MvPolynomial.rabinowitschIdeal_def, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Ideal.map_span, Set.image_singleton, ← Set.range_comp, ← Set.range_comp]
    have h1 : Φ.toRingHom (MvPolynomial.rabinowitschPoly f) =
        1 - MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f := hΦ_rab
    have h2 : (fun x ↦ Φ.toRingHom (MvPolynomial.rename Option.some (generators x))) =
        (fun i ↦ MvPolynomial.rename Fin.castSucc (generators i)) :=
      funext fun i ↦ hΦ_some (generators i)
    rw [h1]
    simp only [Function.comp_def] at *
    rw [show (fun x ↦ Φ.toRingEquiv.toRingHom (MvPolynomial.rename Option.some (generators x))) =
        fun i ↦ MvPolynomial.rename Fin.castSucc (generators i) from h2]
    rw [adjoinedRabinowitschIdeal_def, ← Ideal.span_union, Set.union_singleton]
  rw [mem_radical_span_iff_one_mem_rabinowitschIdeal, ← hmap]
  constructor
  · intro h1
    simpa only [map_one] using Ideal.mem_map_of_mem Φ.toRingHom h1
  · intro h1
    obtain ⟨p, hp, hp1⟩ := (Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective).mp h1
    have hp_one : p = 1 := Φ.injective (by simpa using hp1)
    exact hp_one ▸ hp

end RadicalMembership

/-! ### 4. Pech's Cyclic Quadrilateral Polynomials and Identities -/

section PechPolynomials

section Algebraic

variable {R : Type*} [CommRing R]

/-- Pech's Ptolemy polynomial `P = a c + b d - e f`. -/
def pechP (a b c d e f : R) : R := a * c + b * d - e * f

/-- Pech's conjugate Ptolemy polynomial `Q = a c + b d + e f`. -/
def pechQ (a b c d e f : R) : R := a * c + b * d + e * f

/-- Pech's cubic polynomial `S = e (a b + c d) - f (a d + b c)`. -/
def pechS (a b c d e f : R) : R := e * (a * b + c * d) - f * (a * d + b * c)

/-- Pech's quartic cosine-law polynomial `K = e² (a b + c d) - (a² + b²) c d - (c² + d²) a b`. -/
def pechK (a b c d e : R) : R :=
  e ^ 2 * (a * b + c * d) - (a ^ 2 + b ^ 2) * (c * d) - (c ^ 2 + d ^ 2) * (a * b)

/-- Pech's supplementary-angle polynomial
`R = (b c + a d)² - e² (a² + b² + c² + d² - e² - f²)`. -/
def pechR (a b c d e f : R) : R :=
  (b * c + a * d) ^ 2 - e ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

/-- Pech's sextic cofactor polynomial `W`. -/
def pechW (a b c d e f : R) : R :=
  a * c * (-a ^ 2 - c ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
    b * d * (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) -
    e * f * (a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

theorem pechP_def (a b c d e f : R) : pechP a b c d e f = a * c + b * d - e * f := rfl
theorem pechQ_def (a b c d e f : R) : pechQ a b c d e f = a * c + b * d + e * f := rfl

theorem pechS_def (a b c d e f : R) :
    pechS a b c d e f = e * (a * b + c * d) - f * (a * d + b * c) := rfl

theorem pechK_def (a b c d e : R) :
    pechK a b c d e =
      e ^ 2 * (a * b + c * d) - (a ^ 2 + b ^ 2) * (c * d) - (c ^ 2 + d ^ 2) * (a * b) := rfl

theorem pechR_def (a b c d e f : R) :
    pechR a b c d e f =
      (b * c + a * d) ^ 2 - e ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

theorem pechW_def (a b c d e f : R) :
    pechW a b c d e f =
      a * c * (-a ^ 2 - c ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        b * d * (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) -
        e * f * (a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

@[simp, grind =]
theorem map_pechP {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (pechP a b c d e f) = pechP (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [pechP_def]

@[simp, grind =]
theorem map_pechQ {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (pechQ a b c d e f) = pechQ (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [pechQ_def]

@[simp, grind =]
theorem map_pechS {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (pechS a b c d e f) = pechS (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [pechS_def]

@[simp, grind =]
theorem map_pechK {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e : R) :
    φ (pechK a b c d e) = pechK (φ a) (φ b) (φ c) (φ d) (φ e) := by
  simp [pechK_def]

@[simp, grind =]
theorem map_pechR {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (pechR a b c d e f) = pechR (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [pechR_def]

@[simp, grind =]
theorem map_pechW {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (pechW a b c d e f) = pechW (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [pechW_def]

/-- Factored form of `pechK`: `e² (a b + c d) - (a c + b d)(b c + a d)`. -/
theorem pechK_eq_sub (a b c d e : R) :
    pechK a b c d e = e ^ 2 * (a * b + c * d) - (a * c + b * d) * (b * c + a * d) := by
  rw [pechK_def]
  ring

/-- Ring form of the first Pech identity: `2 (-P W + S²) + CM = 0`. -/
theorem pech_identity1 (a b c d e f : R) :
    2 * (-pechP a b c d e f * pechW a b c d e f + pechS a b c d e f ^ 2) +
      cayleyMengerPoly a b c d e f = 0 := by
  rw [pechP_def, pechW_def, pechS_def, cayleyMengerPoly_eq]
  ring

/-- First Pech identity over a characteristic-zero field: `-P W + S² + CM / 2 = 0`. -/
theorem pech_identity1_div_two {k : Type*} [Field k] [CharZero k] (a b c d e f : k) :
    -pechP a b c d e f * pechW a b c d e f + pechS a b c d e f ^ 2 +
      cayleyMengerPoly a b c d e f / 2 = 0 := by
  have h := pech_identity1 a b c d e f
  linear_combination h / 2

/-- Second Pech identity: `-e S + K + (b c + a d) P = 0`. -/
theorem pech_identity2 (a b c d e f : R) :
    -e * pechS a b c d e f + pechK a b c d e + (b * c + a * d) * pechP a b c d e f = 0 := by
  rw [pechS_def, pechK_def, pechP_def]
  ring

/-- Third Pech identity: `2 (K² - P Q R) + e² CM = 0`. -/
theorem pech_identity3 (a b c d e f : R) :
    2 * (pechK a b c d e ^ 2 -
        pechP a b c d e f * pechQ a b c d e f * pechR a b c d e f) +
      e ^ 2 * cayleyMengerPoly a b c d e f = 0 := by
  rw [pechK_def, pechP_def, pechQ_def, pechR_def, cayleyMengerPoly_eq]
  ring

end Algebraic

section Points

variable {P : Type*} [PseudoMetricSpace P]

/-- Point-evaluated Pech Ptolemy polynomial `pechPPts A B C D`. -/
noncomputable def pechPPts (A B C D : P) : ℝ :=
  pechP (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Pech polynomial `pechQPts A B C D`. -/
noncomputable def pechQPts (A B C D : P) : ℝ :=
  pechQ (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Pech polynomial `pechSPts A B C D`. -/
noncomputable def pechSPts (A B C D : P) : ℝ :=
  pechS (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Pech polynomial `pechKPts A B C D`. -/
noncomputable def pechKPts (A B C D : P) : ℝ :=
  pechK (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)

/-- Point-evaluated Pech polynomial `pechRPts A B C D`. -/
noncomputable def pechRPts (A B C D : P) : ℝ :=
  pechR (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Pech polynomial `pechWPts A B C D`. -/
noncomputable def pechWPts (A B C D : P) : ℝ :=
  pechW (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

theorem pechPPts_def (A B C D : P) :
    pechPPts A B C D = pechP (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

theorem pechQPts_def (A B C D : P) :
    pechQPts A B C D = pechQ (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

theorem pechSPts_def (A B C D : P) :
    pechSPts A B C D = pechS (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

theorem pechKPts_def (A B C D : P) :
    pechKPts A B C D = pechK (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) := rfl

theorem pechRPts_def (A B C D : P) :
    pechRPts A B C D = pechR (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

theorem pechWPts_def (A B C D : P) :
    pechWPts A B C D = pechW (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

@[simp]
theorem pechPPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechPPts (φ A) (φ B) (φ C) (φ D) = pechPPts A B C D := by
  simp [pechPPts_def, hφ.dist_eq]

@[simp]
theorem pechQPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechQPts (φ A) (φ B) (φ C) (φ D) = pechQPts A B C D := by
  simp [pechQPts_def, hφ.dist_eq]

@[simp]
theorem pechSPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechSPts (φ A) (φ B) (φ C) (φ D) = pechSPts A B C D := by
  simp [pechSPts_def, hφ.dist_eq]

@[simp]
theorem pechKPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechKPts (φ A) (φ B) (φ C) (φ D) = pechKPts A B C D := by
  simp [pechKPts_def, hφ.dist_eq]

@[simp]
theorem pechRPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechRPts (φ A) (φ B) (φ C) (φ D) = pechRPts A B C D := by
  simp [pechRPts_def, hφ.dist_eq]

@[simp]
theorem pechWPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : pechWPts (φ A) (φ B) (φ C) (φ D) = pechWPts A B C D := by
  simp [pechWPts_def, hφ.dist_eq]

end Points

end PechPolynomials

/-! ### 5. Tilted Kite Polynomials, Identities, and Erratum 1 -/

section TiltedKitePolynomials

section Algebraic

variable {R : Type*} [CommRing R]

/-- Tilted kite cosine-law polynomial `K_T = f² (b c - a d) - b c (a² + d²) + a d (b² + c²)`. -/
def tiltedKT (a b c d f : R) : R :=
  f ^ 2 * (b * c - a * d) - b * c * (a ^ 2 + d ^ 2) + a * d * (b ^ 2 + c ^ 2)

/-- Tilted kite Ptolemy-type polynomial `P_T = a c - b d + e f`. -/
def tiltedPT (a b c d e f : R) : R := a * c - b * d + e * f

/-- Tilted kite conjugate Ptolemy-type polynomial `Q_T = a c - b d - e f`. -/
def tiltedQT (a b c d e f : R) : R := a * c - b * d - e * f

/-- Tilted kite quartic polynomial
`R_T = (a b - c d)² - f² (a² + b² + c² + d² - e² - f²)`. -/
def tiltedRT (a b c d e f : R) : R :=
  (a * b - c * d) ^ 2 - f ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

/-- Tilted kite cubic polynomial `S_T = f (b c - a d) - e (c d - a b)`. -/
def tiltedST (a b c d e f : R) : R := f * (b * c - a * d) - e * (c * d - a * b)

/-- The polynomial `W_T` as literally stated in the source preprint (containing a sign error in
the first term; see `tiltedWTCorr`). -/
def tiltedWT (a b c d e f : R) : R :=
  -a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) -
    b * d * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) +
    e * f * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

/-- Corrected tilted kite polynomial `W_T^{corr}` obtained by flipping the sign of the first term
of `tiltedWT`. -/
def tiltedWTCorr (a b c d e f : R) : R :=
  a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) -
    b * d * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) +
    e * f * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

theorem tiltedKT_def (a b c d f : R) :
    tiltedKT a b c d f =
      f ^ 2 * (b * c - a * d) - b * c * (a ^ 2 + d ^ 2) + a * d * (b ^ 2 + c ^ 2) := rfl

theorem tiltedPT_def (a b c d e f : R) : tiltedPT a b c d e f = a * c - b * d + e * f := rfl
theorem tiltedQT_def (a b c d e f : R) : tiltedQT a b c d e f = a * c - b * d - e * f := rfl

theorem tiltedRT_def (a b c d e f : R) :
    tiltedRT a b c d e f =
      (a * b - c * d) ^ 2 - f ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

theorem tiltedST_def (a b c d e f : R) :
    tiltedST a b c d e f = f * (b * c - a * d) - e * (c * d - a * b) := rfl

theorem tiltedWT_def (a b c d e f : R) :
    tiltedWT a b c d e f =
      -a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) -
        b * d * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) +
        e * f * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

theorem tiltedWTCorr_def (a b c d e f : R) :
    tiltedWTCorr a b c d e f =
      a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) -
        b * d * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) +
        e * f * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

@[simp, grind =]
theorem map_tiltedKT {S : Type*} [CommRing S] (φ : R →+* S) (a b c d f : R) :
    φ (tiltedKT a b c d f) = tiltedKT (φ a) (φ b) (φ c) (φ d) (φ f) := by
  simp [tiltedKT_def]

@[simp, grind =]
theorem map_tiltedPT {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedPT a b c d e f) = tiltedPT (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedPT_def]

@[simp, grind =]
theorem map_tiltedQT {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedQT a b c d e f) = tiltedQT (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedQT_def]

@[simp, grind =]
theorem map_tiltedRT {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedRT a b c d e f) = tiltedRT (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedRT_def]

@[simp, grind =]
theorem map_tiltedST {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedST a b c d e f) = tiltedST (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedST_def]

@[simp, grind =]
theorem map_tiltedWT {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedWT a b c d e f) = tiltedWT (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedWT_def]

@[simp, grind =]
theorem map_tiltedWTCorr {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (tiltedWTCorr a b c d e f) = tiltedWTCorr (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [tiltedWTCorr_def]

/-- Factored form of `tiltedKT`: `f² (b c - a d) - (a c - b d)(a b - c d)`. -/
theorem tiltedKT_eq_sub (a b c d f : R) :
    tiltedKT a b c d f = f ^ 2 * (b * c - a * d) - (a * c - b * d) * (a * b - c * d) := by
  rw [tiltedKT_def]
  ring

/-- Fundamental tilted kite Cayley–Menger identity:
`f² CM = 2 (P_T Q_T R_T - K_T²)`. -/
theorem tilted_identityT (a b c d e f : R) :
    f ^ 2 * cayleyMengerPoly a b c d e f =
      2 * (tiltedPT a b c d e f * tiltedQT a b c d e f * tiltedRT a b c d e f -
        tiltedKT a b c d f ^ 2) := by
  rw [cayleyMengerPoly_eq, tiltedPT_def, tiltedQT_def, tiltedRT_def, tiltedKT_def]
  ring

/-- Linear syzygy among `S_T`, `K_T`, and `P_T`: `-f S_T + K_T - (c d - a b) P_T = 0`. -/
theorem tilted_identity_S (a b c d e f : R) :
    -f * tiltedST a b c d e f + tiltedKT a b c d f -
      (c * d - a * b) * tiltedPT a b c d e f = 0 := by
  rw [tiltedST_def, tiltedKT_def, tiltedPT_def]
  ring

/-- Exact algebraic discrepancy (ring form) for the source preprint's stated `W_T`. -/
theorem tilted_identity_W_ring (a b c d e f : R) :
    2 * (-tiltedPT a b c d e f * tiltedWT a b c d e f + tiltedST a b c d e f ^ 2) +
        cayleyMengerPoly a b c d e f =
      4 * a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) *
        tiltedPT a b c d e f := by
  rw [tiltedPT_def, tiltedWT_def, tiltedST_def, cayleyMengerPoly_eq]
  ring

/-- Exact algebraic discrepancy for the source preprint's stated `W_T` over a characteristic-zero
field. -/
theorem tilted_identity_W_discrepancy {k : Type*} [Field k] [CharZero k] (a b c d e f : k) :
    -tiltedPT a b c d e f * tiltedWT a b c d e f + tiltedST a b c d e f ^ 2 +
        cayleyMengerPoly a b c d e f / 2 =
      2 * a * c * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) *
        tiltedPT a b c d e f := by
  have h := tilted_identity_W_ring a b c d e f
  linear_combination h / 2

/-- Ring form of the corrected identity for `tiltedWTCorr`:
`2 (-P_T W_T^{corr} + S_T²) + CM = 0`. -/
theorem tilted_identity_WCorr_ring (a b c d e f : R) :
    2 * (-tiltedPT a b c d e f * tiltedWTCorr a b c d e f + tiltedST a b c d e f ^ 2) +
      cayleyMengerPoly a b c d e f = 0 := by
  rw [tiltedPT_def, tiltedWTCorr_def, tiltedST_def, cayleyMengerPoly_eq]
  ring

/-- Corrected tilted kite identity over a characteristic-zero field:
`-P_T W_T^{corr} + S_T² + CM / 2 = 0`. -/
theorem tilted_identity_WCorr {k : Type*} [Field k] [CharZero k] (a b c d e f : k) :
    -tiltedPT a b c d e f * tiltedWTCorr a b c d e f + tiltedST a b c d e f ^ 2 +
      cayleyMengerPoly a b c d e f / 2 = 0 := by
  have h := tilted_identity_WCorr_ring a b c d e f
  linear_combination h / 2

end Algebraic

section Points

variable {P : Type*} [PseudoMetricSpace P]

/-- Point-evaluated tilted kite polynomial `tiltedKTPts A B C D`. -/
noncomputable def tiltedKTPts (A B C D : P) : ℝ :=
  tiltedKT (dist A B) (dist B C) (dist C D) (dist D A) (dist B D)

/-- Point-evaluated tilted kite polynomial `tiltedPTPts A B C D`. -/
noncomputable def tiltedPTPts (A B C D : P) : ℝ :=
  tiltedPT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated tilted kite polynomial `tiltedQTPts A B C D`. -/
noncomputable def tiltedQTPts (A B C D : P) : ℝ :=
  tiltedQT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated tilted kite polynomial `tiltedRTPts A B C D`. -/
noncomputable def tiltedRTPts (A B C D : P) : ℝ :=
  tiltedRT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated tilted kite polynomial `tiltedSTPts A B C D`. -/
noncomputable def tiltedSTPts (A B C D : P) : ℝ :=
  tiltedST (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated tilted kite polynomial `tiltedWTPts A B C D`. -/
noncomputable def tiltedWTPts (A B C D : P) : ℝ :=
  tiltedWT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated corrected tilted kite polynomial `tiltedWTCorrPts A B C D`. -/
noncomputable def tiltedWTCorrPts (A B C D : P) : ℝ :=
  tiltedWTCorr (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

theorem tiltedKTPts_def (A B C D : P) :
    tiltedKTPts A B C D = tiltedKT (dist A B) (dist B C) (dist C D) (dist D A) (dist B D) := rfl

theorem tiltedPTPts_def (A B C D : P) :
    tiltedPTPts A B C D =
      tiltedPT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem tiltedQTPts_def (A B C D : P) :
    tiltedQTPts A B C D =
      tiltedQT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem tiltedRTPts_def (A B C D : P) :
    tiltedRTPts A B C D =
      tiltedRT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem tiltedSTPts_def (A B C D : P) :
    tiltedSTPts A B C D =
      tiltedST (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem tiltedWTPts_def (A B C D : P) :
    tiltedWTPts A B C D =
      tiltedWT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem tiltedWTCorrPts_def (A B C D : P) :
    tiltedWTCorrPts A B C D =
      tiltedWTCorr (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

@[simp]
theorem tiltedKTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedKTPts (φ A) (φ B) (φ C) (φ D) = tiltedKTPts A B C D := by
  simp [tiltedKTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedPTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedPTPts (φ A) (φ B) (φ C) (φ D) = tiltedPTPts A B C D := by
  simp [tiltedPTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedQTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedQTPts (φ A) (φ B) (φ C) (φ D) = tiltedQTPts A B C D := by
  simp [tiltedQTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedRTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedRTPts (φ A) (φ B) (φ C) (φ D) = tiltedRTPts A B C D := by
  simp [tiltedRTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedSTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedSTPts (φ A) (φ B) (φ C) (φ D) = tiltedSTPts A B C D := by
  simp [tiltedSTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedWTPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : tiltedWTPts (φ A) (φ B) (φ C) (φ D) = tiltedWTPts A B C D := by
  simp [tiltedWTPts_def, hφ.dist_eq]

@[simp]
theorem tiltedWTCorrPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) :
    tiltedWTCorrPts (φ A) (φ B) (φ C) (φ D) = tiltedWTCorrPts A B C D := by
  simp [tiltedWTCorrPts_def, hφ.dist_eq]

end Points

/-- Explicit planar counterexample on the unit square `A = (0, 0), B = (1, 0), C = (1, 1),
D = (0, 1)` showing that the source preprint's stated identity `-P_T W_T + S_T² + CM / 2 = 0`
evaluates to `16 ≠ 0`, while `tiltedWTCorrPts` satisfies the identity. -/
theorem tilted_identity_W_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      (-tiltedPTPts A B C D * tiltedWTPts A B C D + tiltedSTPts A B C D ^ 2 +
          cayleyMengerPolyPts A B C D / 2 = 16) ∧
      (-tiltedPTPts A B C D * tiltedWTPts A B C D + tiltedSTPts A B C D ^ 2 +
          cayleyMengerPolyPts A B C D / 2 ≠ 0) ∧
      (-tiltedPTPts A B C D * tiltedWTCorrPts A B C D + tiltedSTPts A B C D ^ 2 +
          cayleyMengerPolyPts A B C D / 2 = 0) := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hdist_sq (X Y : EuclideanSpace ℝ (Fin 2)) :
      dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have ha : dist A B = 1 := by
    have hsq : dist A B ^ 2 = 1 ^ 2 := by
      rw [hdist_sq]; simp [A, B]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
  have hb : dist B C = 1 := by
    have hsq : dist B C ^ 2 = 1 ^ 2 := by
      rw [hdist_sq]; simp [B, C]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
  have hc : dist C D = 1 := by
    have hsq : dist C D ^ 2 = 1 ^ 2 := by
      rw [hdist_sq]; simp [C, D]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
  have hd : dist D A = 1 := by
    have hsq : dist D A ^ 2 = 1 ^ 2 := by
      rw [hdist_sq]; simp [D, A]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
  have he : dist A C = Real.sqrt 2 := by
    have hsq : dist A C ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [hdist_sq, Real.sq_sqrt (by positivity)]; simp [A, C]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hf : dist B D = Real.sqrt 2 := by
    have hsq : dist B D ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [hdist_sq, Real.sq_sqrt (by positivity)]; simp [B, D]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hAB : A ≠ B := fun h ↦ by
    have h' := congrArg (dist A) h
    rw [dist_self, ha] at h'
    norm_num at h'
  have hAC : A ≠ C := fun h ↦ by
    have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [A, C] at h'
  have hAD : A ≠ D := fun h ↦ by
    have h' := congrArg (dist · A) h
    rw [dist_self, hd] at h'
    norm_num at h'
  have hBC : B ≠ C := fun h ↦ by
    have h' := congrArg (dist B) h
    rw [dist_self, hb] at h'
    norm_num at h'
  have hBD : B ≠ D := fun h ↦ by
    have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [B, D] at h'
  have hCD : C ≠ D := fun h ↦ by
    have h' := congrArg (dist C) h
    rw [dist_self, hc] at h'
    norm_num at h'
  have hPT : tiltedPTPts A B C D = 2 := by
    rw [tiltedPTPts_def, tiltedPT_def, ha, hb, hc, hd, he, hf, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hST : tiltedSTPts A B C D = 0 := by
    rw [tiltedSTPts_def, tiltedST_def, ha, hb, hc, hd, he, hf]
    ring
  have hWT : tiltedWTPts A B C D = -8 := by
    rw [tiltedWTPts_def, tiltedWT_def, ha, hb, hc, hd, he, hf, Real.sq_sqrt (by positivity)]
    norm_num
  have hCM : cayleyMengerPolyPts A B C D = 0 := cayleyMengerPolyPts_fin_two A B C D
  have hval :
      -tiltedPTPts A B C D * tiltedWTPts A B C D + tiltedSTPts A B C D ^ 2 +
        cayleyMengerPolyPts A B C D / 2 = 16 := by
    rw [hPT, hWT, hST, hCM]
    norm_num
  have hcorr :
      -tiltedPTPts A B C D * tiltedWTCorrPts A B C D + tiltedSTPts A B C D ^ 2 +
        cayleyMengerPolyPts A B C D / 2 = 0 := by
    rw [tiltedPTPts_def, tiltedWTCorrPts_def, tiltedSTPts_def, cayleyMengerPolyPts_def]
    exact tilted_identity_WCorr _ _ _ _ _ _
  refine ⟨hAB, hAC, hAD, hBC, hBD, hCD, hval, ?_, hcorr⟩
  rw [hval]
  norm_num

end TiltedKitePolynomials

/-! ### 6. Symmetric and Gröbner-Derived Polynomials -/

section AdditionalPolynomials

section Algebraic

variable {R : Type*} [CommRing R]

/-- Symmetric companion quartic `K₁ = (a d + b c) f² - (a² + d²) b c - (b² + c²) a d`. -/
def symK1 (a b c d f : R) : R :=
  (a * d + b * c) * f ^ 2 - (a ^ 2 + d ^ 2) * (b * c) - (b ^ 2 + c ^ 2) * (a * d)

/-- Symmetric companion quartic `R₁ = (a b + c d)² - f² (a² + b² + c² + d² - e² - f²)`. -/
def symR1 (a b c d e f : R) : R :=
  (a * b + c * d) ^ 2 - f ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2)

/-- Gröbner-basis polynomial
`K_G = a² c e - a c² f + a d² f - a e² f - c d² e + c e f²`. -/
def groebnerKG (a c d e f : R) : R :=
  a ^ 2 * c * e - a * c ^ 2 * f + a * d ^ 2 * f - a * e ^ 2 * f - c * d ^ 2 * e + c * e * f ^ 2

/-- Gröbner-basis companion polynomial `Q_G = -a c + b d + e f`. -/
def groebnerQG (a b c d e f : R) : R := -a * c + b * d + e * f

/-- Gröbner-basis quartic polynomial
`R_G = (a² - b² + c² - d² + e² + f²) d² - (a e - c f)²`. -/
def groebnerRG (a b c d e f : R) : R :=
  (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) * d ^ 2 - (a * e - c * f) ^ 2

theorem symK1_def (a b c d f : R) :
    symK1 a b c d f =
      (a * d + b * c) * f ^ 2 - (a ^ 2 + d ^ 2) * (b * c) - (b ^ 2 + c ^ 2) * (a * d) := rfl

theorem symR1_def (a b c d e f : R) :
    symR1 a b c d e f =
      (a * b + c * d) ^ 2 - f ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) := rfl

theorem groebnerKG_def (a c d e f : R) :
    groebnerKG a c d e f =
      a ^ 2 * c * e - a * c ^ 2 * f + a * d ^ 2 * f -
        a * e ^ 2 * f - c * d ^ 2 * e + c * e * f ^ 2 := rfl

theorem groebnerQG_def (a b c d e f : R) :
    groebnerQG a b c d e f = -a * c + b * d + e * f := rfl

theorem groebnerRG_def (a b c d e f : R) :
    groebnerRG a b c d e f =
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 + e ^ 2 + f ^ 2) * d ^ 2 - (a * e - c * f) ^ 2 := rfl

@[simp, grind =]
theorem map_symK1 {S : Type*} [CommRing S] (φ : R →+* S) (a b c d f : R) :
    φ (symK1 a b c d f) = symK1 (φ a) (φ b) (φ c) (φ d) (φ f) := by
  simp [symK1_def]

@[simp, grind =]
theorem map_symR1 {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (symR1 a b c d e f) = symR1 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [symR1_def]

@[simp, grind =]
theorem map_groebnerKG {S : Type*} [CommRing S] (φ : R →+* S) (a c d e f : R) :
    φ (groebnerKG a c d e f) = groebnerKG (φ a) (φ c) (φ d) (φ e) (φ f) := by
  simp [groebnerKG_def]

@[simp, grind =]
theorem map_groebnerQG {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (groebnerQG a b c d e f) = groebnerQG (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [groebnerQG_def]

@[simp, grind =]
theorem map_groebnerRG {S : Type*} [CommRing S] (φ : R →+* S) (a b c d e f : R) :
    φ (groebnerRG a b c d e f) = groebnerRG (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  simp [groebnerRG_def]

/-- Factored form of `symK1`: `(b c + a d) f² - (a c + b d)(a b + c d)`. -/
theorem symK1_eq_sub (a b c d f : R) :
    symK1 a b c d f = (b * c + a * d) * f ^ 2 - (a * c + b * d) * (a * b + c * d) := by
  rw [symK1_def]
  ring

/-- First identity for `K₁` and `R₁`: `2 (K₁² - P Q R₁) + f² CM = 0`. -/
theorem sym_identity1 (a b c d e f : R) :
    2 * (symK1 a b c d f ^ 2 -
        pechP a b c d e f * pechQ a b c d e f * symR1 a b c d e f) +
      f ^ 2 * cayleyMengerPoly a b c d e f = 0 := by
  rw [symK1_def, pechP_def, pechQ_def, symR1_def, cayleyMengerPoly_eq]
  ring

/-- Linear syzygy for `K₁`: `f S + K₁ + (a b + c d) P = 0`. -/
theorem sym_identity2 (a b c d e f : R) :
    f * pechS a b c d e f + symK1 a b c d f + (a * b + c * d) * pechP a b c d e f = 0 := by
  rw [pechS_def, symK1_def, pechP_def]
  ring

/-- Symmetrized linear syzygy: `(f - e) S + K + K₁ + (a b + c d + b c + a d) P = 0`. -/
theorem sym_identity_add (a b c d e f : R) :
    (f - e) * pechS a b c d e f + pechK a b c d e + symK1 a b c d f +
      (a * b + c * d + b * c + a * d) * pechP a b c d e f = 0 := by
  rw [pechS_def, pechK_def, symK1_def, pechP_def]
  ring

/-- Symmetrized Cayley–Menger identity:
`2 (K² + K₁² - P Q (R + R₁)) + (e² + f²) CM = 0`. -/
theorem sym_identity_sum_sq (a b c d e f : R) :
    2 * (pechK a b c d e ^ 2 + symK1 a b c d f ^ 2 -
        pechP a b c d e f * pechQ a b c d e f * (pechR a b c d e f + symR1 a b c d e f)) +
      (e ^ 2 + f ^ 2) * cayleyMengerPoly a b c d e f = 0 := by
  have h1 := pech_identity3 a b c d e f
  have h2 := sym_identity1 a b c d e f
  linear_combination h1 + h2

/-- Alternative grouping of `groebnerKG` isolating `d²`. -/
theorem groebnerKG_eq (a c d e f : R) :
    groebnerKG a c d e f =
      (a * f - c * e) * d ^ 2 + c * e * (a ^ 2 + f ^ 2) - (c ^ 2 + e ^ 2) * a * f := by
  rw [groebnerKG_def]
  ring

/-- Ring form of the Gröbner Cayley–Menger identity: `CM d² = 2 (P Q_G R_G - K_G²)`. -/
theorem groebner_identity_ring (a b c d e f : R) :
    cayleyMengerPoly a b c d e f * d ^ 2 =
      2 * (pechP a b c d e f * groebnerQG a b c d e f * groebnerRG a b c d e f -
        groebnerKG a c d e f ^ 2) := by
  rw [cayleyMengerPoly_eq, pechP_def, groebnerQG_def, groebnerRG_def, groebnerKG_def]
  ring

/-- Gröbner Cayley–Menger identity over a characteristic-zero field:
`CM d² / 2 = P Q_G R_G - K_G²`. -/
theorem groebner_identity {k : Type*} [Field k] [CharZero k] (a b c d e f : k) :
    cayleyMengerPoly a b c d e f * d ^ 2 / 2 =
      pechP a b c d e f * groebnerQG a b c d e f * groebnerRG a b c d e f -
        groebnerKG a c d e f ^ 2 := by
  have h := groebner_identity_ring a b c d e f
  linear_combination h / 2

end Algebraic

section Points

variable {P : Type*} [PseudoMetricSpace P]

/-- Point-evaluated symmetric polynomial `symK1Pts A B C D`. -/
noncomputable def symK1Pts (A B C D : P) : ℝ :=
  symK1 (dist A B) (dist B C) (dist C D) (dist D A) (dist B D)

/-- Point-evaluated symmetric polynomial `symR1Pts A B C D`. -/
noncomputable def symR1Pts (A B C D : P) : ℝ :=
  symR1 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Gröbner polynomial `groebnerKGPts A B C D`. -/
noncomputable def groebnerKGPts (A B C D : P) : ℝ :=
  groebnerKG (dist A B) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Gröbner polynomial `groebnerQGPts A B C D`. -/
noncomputable def groebnerQGPts (A B C D : P) : ℝ :=
  groebnerQG (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Point-evaluated Gröbner polynomial `groebnerRGPts A B C D`. -/
noncomputable def groebnerRGPts (A B C D : P) : ℝ :=
  groebnerRG (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

theorem symK1Pts_def (A B C D : P) :
    symK1Pts A B C D = symK1 (dist A B) (dist B C) (dist C D) (dist D A) (dist B D) := rfl

theorem symR1Pts_def (A B C D : P) :
    symR1Pts A B C D = symR1 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) :=
  rfl

theorem groebnerKGPts_def (A B C D : P) :
    groebnerKGPts A B C D =
      groebnerKG (dist A B) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem groebnerQGPts_def (A B C D : P) :
    groebnerQGPts A B C D =
      groebnerQG (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

theorem groebnerRGPts_def (A B C D : P) :
    groebnerRGPts A B C D =
      groebnerRG (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D) := rfl

@[simp]
theorem symK1Pts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : symK1Pts (φ A) (φ B) (φ C) (φ D) = symK1Pts A B C D := by
  simp [symK1Pts_def, hφ.dist_eq]

@[simp]
theorem symR1Pts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : symR1Pts (φ A) (φ B) (φ C) (φ D) = symR1Pts A B C D := by
  simp [symR1Pts_def, hφ.dist_eq]

@[simp]
theorem groebnerKGPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : groebnerKGPts (φ A) (φ B) (φ C) (φ D) = groebnerKGPts A B C D := by
  simp [groebnerKGPts_def, hφ.dist_eq]

@[simp]
theorem groebnerQGPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : groebnerQGPts (φ A) (φ B) (φ C) (φ D) = groebnerQGPts A B C D := by
  simp [groebnerQGPts_def, hφ.dist_eq]

@[simp]
theorem groebnerRGPts_map {P' : Type*} [PseudoMetricSpace P'] {φ : P → P'} (hφ : Isometry φ)
    (A B C D : P) : groebnerRGPts (φ A) (φ B) (φ C) (φ D) = groebnerRGPts A B C D := by
  simp [groebnerRGPts_def, hφ.dist_eq]

end Points

end AdditionalPolynomials

/-! ### 7. Algebraic Heron, Brahmagupta, and Elimination Bridges -/

section AlgebraicBridges

variable {R : Type*} [CommRing R]

/-- The four-factor Brahmagupta side-length discriminant
`(-a + b + c + d)(a - b + c + d)(a + b - c + d)(a + b + c - d)`. -/
def brahmaguptaFactor (a b c d : R) : R :=
  (-a + b + c + d) * (a - b + c + d) * (a + b - c + d) * (a + b + c - d)

/-- The Heron triangle area polynomial `4 x² y² - (x² + y² - z²)²` (equal to `16 * Area²`). -/
def heronPoly (x y z : R) : R :=
  4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2

/-- The tilted-kite side-length discriminant
`(d + a + c + b)(d + a - c - b)(-d + a + c - b)(-d + a - c + b)`. -/
def tiltedGamma (a b c d : R) : R :=
  (d + a + c + b) * (d + a - c - b) * (-d + a + c - b) * (-d + a - c + b)

theorem brahmaguptaFactor_def (a b c d : R) :
    brahmaguptaFactor a b c d =
      (-a + b + c + d) * (a - b + c + d) * (a + b - c + d) * (a + b + c - d) := rfl

theorem heronPoly_def (x y z : R) :
    heronPoly x y z = 4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 := rfl

theorem tiltedGamma_def (a b c d : R) :
    tiltedGamma a b c d =
      (d + a + c + b) * (d + a - c - b) * (-d + a + c - b) * (-d + a - c + b) := rfl

/-- Difference-of-squares expansion of `brahmaguptaFactor`. -/
theorem brahmaguptaFactor_eq (a b c d : R) :
    brahmaguptaFactor a b c d = 4 * (a * b + c * d) ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) ^ 2 := by
  rw [brahmaguptaFactor_def]
  ring

/-- Four-factor Heron product identity for `heronPoly`. -/
theorem heronPoly_eq_prod (x y z : R) :
    heronPoly x y z = (-x + y + z) * (x - y + z) * (x + y - z) * (x + y + z) := by
  rw [heronPoly_def]
  ring

/-- Difference-of-squares expansion of `tiltedGamma`. -/
theorem tiltedGamma_eq (a b c d : R) :
    tiltedGamma a b c d = (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) ^ 2 - 4 * (b * c - a * d) ^ 2 := by
  rw [tiltedGamma_def]
  ring

/-- Cyclic bridge modulo `pechK`:
`(a b + c d)² (P Q + R) - a b c d · brahmaguptaFactor a b c d` is a multiple of `pechK`. -/
theorem pechPQ_add_pechR_mul_sq (a b c d e f : R) :
    (a * b + c * d) ^ 2 * (pechP a b c d e f * pechQ a b c d e f + pechR a b c d e f) -
        a * b * c * d * brahmaguptaFactor a b c d =
      pechK a b c d e *
        (e ^ 2 * (a * b + c * d) + ((a ^ 2 + b ^ 2) * (c * d) + (c ^ 2 + d ^ 2) * (a * b)) -
          (a * b + c * d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  rw [pechP_def, pechQ_def, pechR_def, pechK_def, brahmaguptaFactor_def]
  ring

/-- Symmetric cyclic bridge modulo `symK1`:
`(b c + a d)² (P Q + R₁) - a b c d · brahmaguptaFactor a b c d` is a multiple of `symK1`. -/
theorem pechPQ_add_symR1_mul_sq (a b c d e f : R) :
    (b * c + a * d) ^ 2 * (pechP a b c d e f * pechQ a b c d e f + symR1 a b c d e f) -
        a * b * c * d * brahmaguptaFactor a b c d =
      symK1 a b c d f *
        (f ^ 2 * (b * c + a * d) + ((a ^ 2 + d ^ 2) * (b * c) + (b ^ 2 + c ^ 2) * (a * d)) -
          (b * c + a * d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  rw [pechP_def, pechQ_def, symR1_def, symK1_def, brahmaguptaFactor_def]
  ring

/-- Tilted-kite bridge modulo `tiltedKT`:
`(b c - a d)² (P_T Q_T + R_T) - a b c d · tiltedGamma a b c d` is a multiple of `tiltedKT`. -/
theorem tiltedPTQT_add_tiltedRT_mul_sq (a b c d e f : R) :
    (b * c - a * d) ^ 2 *
          (tiltedPT a b c d e f * tiltedQT a b c d e f + tiltedRT a b c d e f) -
        a * b * c * d * tiltedGamma a b c d =
      tiltedKT a b c d f *
        (f ^ 2 * (b * c - a * d) + (b * c * (a ^ 2 + d ^ 2) - a * d * (b ^ 2 + c ^ 2)) -
          (b * c - a * d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  rw [tiltedPT_def, tiltedQT_def, tiltedRT_def, tiltedKT_def, tiltedGamma_def]
  ring

/-- Heron bridge for triangle `A B C` modulo `pechK`. -/
theorem heronPoly_mod_pechK_left (a b c d e : R) :
    (a * b + c * d) ^ 2 * heronPoly a b e - (a * b) ^ 2 * brahmaguptaFactor a b c d =
      pechK a b c d e * (2 * a * b * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) - pechK a b c d e) := by
  rw [heronPoly_def, brahmaguptaFactor_def, pechK_def]
  ring

/-- Heron bridge for triangle `A C D` modulo `pechK`. -/
theorem heronPoly_mod_pechK_right (a b c d e : R) :
    (a * b + c * d) ^ 2 * heronPoly c d e - (c * d) ^ 2 * brahmaguptaFactor a b c d =
      pechK a b c d e * (-2 * c * d * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) - pechK a b c d e) := by
  rw [heronPoly_def, brahmaguptaFactor_def, pechK_def]
  ring

/-- Heron bridge for triangle `A B D` modulo `symK1`. -/
theorem heronPoly_mod_symK1_left (a b c d f : R) :
    (b * c + a * d) ^ 2 * heronPoly a d f - (a * d) ^ 2 * brahmaguptaFactor a b c d =
      symK1 a b c d f * (2 * a * d * (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) - symK1 a b c d f) := by
  rw [heronPoly_def, brahmaguptaFactor_def, symK1_def]
  ring

/-- Heron bridge for triangle `B C D` modulo `symK1`. -/
theorem heronPoly_mod_symK1_right (a b c d f : R) :
    (b * c + a * d) ^ 2 * heronPoly b c f - (b * c) ^ 2 * brahmaguptaFactor a b c d =
      symK1 a b c d f * (-2 * b * c * (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) - symK1 a b c d f) := by
  rw [heronPoly_def, brahmaguptaFactor_def, symK1_def]
  ring

/-- Heron bridge for triangle `A B D` modulo `tiltedKT`. -/
theorem heronPoly_mod_tiltedKT_left (a b c d f : R) :
    (b * c - a * d) ^ 2 * heronPoly a d f + (a * d) ^ 2 * tiltedGamma a b c d =
      tiltedKT a b c d f *
        (-2 * a * d * (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) - tiltedKT a b c d f) := by
  rw [heronPoly_def, tiltedGamma_def, tiltedKT_def]
  ring

/-- Heron bridge for triangle `B C D` modulo `tiltedKT`. -/
theorem heronPoly_mod_tiltedKT_right (a b c d f : R) :
    (b * c - a * d) ^ 2 * heronPoly b c f + (b * c) ^ 2 * tiltedGamma a b c d =
      tiltedKT a b c d f *
        (-2 * b * c * (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) - tiltedKT a b c d f) := by
  rw [heronPoly_def, tiltedGamma_def, tiltedKT_def]
  ring

/-- Elimination polynomial for `(a b + c d)(a c + b d) f²` when `pechK = pechR = 0`. -/
def pechRFactorF (a b c d : R) : R :=
  (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * b + c * d) * (a * c + b * d) -
    ((a * b + c * d) ^ 2 + (a * c + b * d) ^ 2) * (b * c + a * d)

theorem pechRFactorF_def (a b c d : R) :
    pechRFactorF a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * b + c * d) * (a * c + b * d) -
        ((a * b + c * d) ^ 2 + (a * c + b * d) ^ 2) * (b * c + a * d) := rfl

/-- Exact elimination identity for `f²` modulo `pechK` and `pechR`. -/
theorem f_sq_mul_pechK_pechR (a b c d e f : R) :
    e ^ 2 * ((a * b + c * d) * (a * c + b * d) * f ^ 2 - pechRFactorF a b c d) =
      (a * b + c * d) * (a * c + b * d) * pechR a b c d e f +
        pechK a b c d e * ((a * b + c * d) * (b * c + a * d) - (a * c + b * d) * e ^ 2) := by
  rw [pechRFactorF_def, pechR_def, pechK_def]
  ring

/-- Eliminated Heron identity for triangle `A B D` with `(a b + c d)(a c + b d) f²` replaced by
`pechRFactorF a b c d`. -/
theorem heron_ABD_brah (a b c d : R) :
    (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * (4 * a ^ 2 * d ^ 2) -
        ((a * b + c * d) * (a * c + b * d) * (a ^ 2 + d ^ 2) - pechRFactorF a b c d) ^ 2 =
      ((b ^ 2 - c ^ 2) * d * a) ^ 2 * brahmaguptaFactor a b c d := by
  rw [pechRFactorF_def, brahmaguptaFactor_def]
  ring

/-- Eliminated Heron identity for triangle `B C D` with `(a b + c d)(a c + b d) f²` replaced by
`pechRFactorF a b c d`. -/
theorem heron_BCD_brah (a b c d : R) :
    (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * (4 * b ^ 2 * c ^ 2) -
        ((a * b + c * d) * (a * c + b * d) * (b ^ 2 + c ^ 2) - pechRFactorF a b c d) ^ 2 =
      ((a ^ 2 - d ^ 2) * c * b) ^ 2 * brahmaguptaFactor a b c d := by
  rw [pechRFactorF_def, brahmaguptaFactor_def]
  ring

/-- Elimination polynomial for `(a c - b d)(b c - a d) e²` when `tiltedKT = tiltedRT = 0`. -/
def tiltedRTFactorE (a b c d : R) : R :=
  (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * c - b * d) * (b * c - a * d) -
    ((b * c - a * d) ^ 2 + (a * c - b * d) ^ 2) * (a * b - c * d)

theorem tiltedRTFactorE_def (a b c d : R) :
    tiltedRTFactorE a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * c - b * d) * (b * c - a * d) -
        ((b * c - a * d) ^ 2 + (a * c - b * d) ^ 2) * (a * b - c * d) := rfl

/-- Exact elimination identity for `e²` modulo `tiltedKT` and `tiltedRT`. -/
theorem e_sq_mul_tiltedKT_tiltedRT (a b c d e f : R) :
    f ^ 2 * ((a * c - b * d) * (b * c - a * d) * e ^ 2 - tiltedRTFactorE a b c d) =
      (a * c - b * d) * (b * c - a * d) * tiltedRT a b c d e f -
        tiltedKT a b c d f *
          (f ^ 2 * (a * c - b * d) - (b * c - a * d) * (a * b - c * d)) := by
  rw [tiltedRTFactorE_def, tiltedRT_def, tiltedKT_def]
  ring

/-- Eliminated Heron identity for triangle `A B C` with `(a c - b d)(b c - a d) e²` replaced by
`tiltedRTFactorE a b c d`. -/
theorem heron_ABC_tiltedGamma (a b c d : R) :
    (a * c - b * d) ^ 2 * (b * c - a * d) ^ 2 * (4 * a ^ 2 * b ^ 2) -
        ((a * c - b * d) * (b * c - a * d) * (a ^ 2 + b ^ 2) - tiltedRTFactorE a b c d) ^ 2 =
      -((c ^ 2 - d ^ 2) * b * a) ^ 2 * tiltedGamma a b c d := by
  rw [tiltedRTFactorE_def, tiltedGamma_def]
  ring

/-- Eliminated Heron identity for triangle `A C D` with `(a c - b d)(b c - a d) e²` replaced by
`tiltedRTFactorE a b c d`. -/
theorem heron_ACD_tiltedGamma (a b c d : R) :
    (a * c - b * d) ^ 2 * (b * c - a * d) ^ 2 * (4 * c ^ 2 * d ^ 2) -
        ((a * c - b * d) * (b * c - a * d) * (c ^ 2 + d ^ 2) - tiltedRTFactorE a b c d) ^ 2 =
      -((a ^ 2 - b ^ 2) * d * c) ^ 2 * tiltedGamma a b c d := by
  rw [tiltedRTFactorE_def, tiltedGamma_def]
  ring

/-- Branching identity for `b c - a d = 0` and `tiltedKT = 0`:
`b c² (a² - c²)(a² - b²)` lies in the ideal generated by `tiltedKT` and `b c - a d`. -/
theorem tiltedKT_bc_sub_ad_factor (a b c d f : R) :
    b * c ^ 2 * (a ^ 2 - c ^ 2) * (a ^ 2 - b ^ 2) =
      c * a ^ 2 * (f ^ 2 * (b * c - a * d) - tiltedKT a b c d f) +
        (b * c - a * d) *
          (c ^ 2 * b * (b * c - a * d) - c * a * b * (a * b - c * d) -
            c ^ 2 * a * (a * c - b * d)) := by
  rw [tiltedKT_def]
  ring

end AlgebraicBridges

end Papers.arxiv_2302_10071
