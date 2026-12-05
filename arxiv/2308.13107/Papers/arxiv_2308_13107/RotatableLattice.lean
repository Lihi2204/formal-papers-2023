module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v1),
   https://arxiv.org/abs/2308.13107v1, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13107.RotatableMinimal

/-!
# Rotatable Lattice Points and Pythagorean Bounds

Formalization of `\label{lem.rotatable-points-easy}`,
and the algebraic Pythagorean-angle characterization from Section 3 of Palsson and Yu, *On Optimal
Point Sets Determining Distinct Triangles* (`arXiv:2308.13107v1`):

1. **Algebraic rotatability and elementary bounds (`lem.rotatable-points-easy`)**:
   - Closed-form rotation `rotateOrigin_pythagoreanAngle_latticePt`, congruence characterizations
     `isPointRotatableBy_pythagoreanAngle_iff` and `isPointRotatableBy_pythagoreanAngle_iff'`,
     hypotenuse divisibility `hyp_dvd_norm_sq_of_isPointRotatableBy`, and subrow uniqueness
     `subrow_at_most_one_rotatable`.
   - Compiling counterexample `not_lem_rotatable_points_easy_literal_with_origin` (`N = 1`,
     `(3, 4, 5)`).
   - Repaired three-regime bounds `rotatable_points_easy` on `gridNonOriginPoints N` and
     `rotatable_points_easy_grid` on `gridPoints N`.
2. **Sublinear point bound for large hypotenuses (`lem.rotatable-points-hard`)**:
   - `rotatable_points_hard_grid` and `rotatable_points_hard` proving `≤ N / M` for `M > 4`,
     `N ≥ M ^ 5`, and `r ≥ 2 * M ^ 4 * N` (without requiring `M ∣ N`).

## Main declarations

* `Papers.arxiv_2308_13107.rotateOrigin_pythagoreanAngle_latticePt`
* `Papers.arxiv_2308_13107.isPointRotatableBy_pythagoreanAngle_iff`
* `Papers.arxiv_2308_13107.isPointRotatableBy_pythagoreanAngle_iff'`
* `Papers.arxiv_2308_13107.hyp_dvd_norm_sq_of_isPointRotatableBy`
* `Papers.arxiv_2308_13107.subrow_at_most_one_rotatable`
* `Papers.arxiv_2308_13107.not_lem_rotatable_points_easy_literal_with_origin`
* `Papers.arxiv_2308_13107.rotatable_points_easy_grid`
* `Papers.arxiv_2308_13107.rotatable_points_easy`
* `Papers.arxiv_2308_13107.rotatable_points_hard_grid`
* `Papers.arxiv_2308_13107.rotatable_points_hard`

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* `\label{lem.rotatable-points-easy}` (lines 505–530):
  `rotateOrigin_pythagoreanAngle_latticePt`, `isPointRotatableBy_pythagoreanAngle_iff`,
  `isPointRotatableBy_pythagoreanAngle_iff'`, `hyp_dvd_norm_sq_of_isPointRotatableBy`,
  `subrow_at_most_one_rotatable`, `not_lem_rotatable_points_easy_literal_with_origin`,
  `rotatable_points_easy_grid`, `rotatable_points_easy`.
* `\label{lem.rotatable-points-hard}` (lines 534–584):
  `rotatable_points_hard_grid`, `rotatable_points_hard`.

## Formalization Notes

* `lem.rotatable-points-easy`: the `0` bound when `2 * N ^ 2 < r` requires excluding the origin
  (`gridNonOriginPoints N`), witnessed by `not_lem_rotatable_points_easy_literal_with_origin`.
-/

public section

namespace Papers.arxiv_2308_13107

open scoped Real InnerProductSpace EuclideanGeometry

/-! ### Section 1: Algebraic Rotatability and Elementary Bounds (`lem.rotatable-points-easy`) -/

/-- Closed-form rotated coordinates of a lattice point `latticePt (a, b)` under
`pythagoreanAngle p q r` for a positive primitive Pythagorean triple `(p, q, r)`. -/
theorem rotateOrigin_pythagoreanAngle_latticePt {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) (a b : ℤ) :
    rotateOrigin (pythagoreanAngle p q r) (latticePt (a, b)) =
      pt (((a * q - b * p : ℤ) : ℝ) / (r : ℝ)) (((a * p + b * q : ℤ) : ℝ) / (r : ℝ)) := by
  rw [latticePt_def, rotateOrigin_pt, cos_pythagoreanAngle h, sin_pythagoreanAngle h]
  congr 1 <;> { push_cast; ring }

/-- Algebraic congruence characterization of rotatability by `pythagoreanAngle p q r`:
`latticePt (a, b)` rotates to a lattice point iff `r ∣ a * q - b * p`. -/
theorem isPointRotatableBy_pythagoreanAngle_iff {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) (a b : ℤ) :
    IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)) ↔ r ∣ a * q - b * p := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast h.pos_hyp
  rw [isPointRotatableBy_iff, rotateOrigin_pythagoreanAngle_latticePt h]
  refine ⟨fun hrot ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨isLatticePoint_latticePt (a, b), ?_⟩⟩
  · rcases isLatticePoint_iff.mp hrot.2 with ⟨⟨c, d⟩, hcd⟩
    rw [latticePt_def, pt_ext_iff] at hcd
    exact ⟨c, by
      exact_mod_cast (by
        have h' := congrArg (· * (r : ℝ)) hcd.1
        rw [div_mul_cancel₀ _ hr_pos.ne'] at h'
        linarith : ((a * q - b * p : ℤ) : ℝ) = (r : ℝ) * (c : ℝ))⟩
  · have hk2 : r ∣ a * p + b * q := by
      have hsq : r ^ 2 = p ^ 2 + q ^ 2 := h.sq_add_sq.symm
      have hdvd_mul : r ∣ (a * p + b * q) * q := by
        rw [show (a * p + b * q) * q = b * r ^ 2 + (a * q - b * p) * p by
          linear_combination -b * hsq]
        exact dvd_add ⟨b * r, by ring⟩ (dvd_mul_of_dvd_left ⟨k, hk⟩ p)
      exact (Int.isCoprime_iff_gcd_eq_one.mpr h.coprime_yz).symm.dvd_of_dvd_mul_right hdvd_mul
    obtain ⟨m, hm⟩ := hk2
    refine isLatticePoint_iff.mpr ⟨(k, m), ?_⟩
    rw [latticePt_def, pt_ext_iff]
    constructor
    · rw [div_eq_iff hr_pos.ne']; exact_mod_cast (show a * q - b * p = k * r by linarith)
    · rw [div_eq_iff hr_pos.ne']; exact_mod_cast (show a * p + b * q = m * r by linarith)

/-- Companion congruence characterization `IsPointRotatableBy (pythagoreanAngle p q r) (a, b) ↔
r ∣ a * p + b * q`. -/
theorem isPointRotatableBy_pythagoreanAngle_iff' {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) (a b : ℤ) :
    IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)) ↔ r ∣ a * p + b * q := by
  rw [isPointRotatableBy_pythagoreanAngle_iff h]
  have hsq : r ^ 2 = p ^ 2 + q ^ 2 := h.sq_add_sq.symm
  have hcop_q : IsCoprime r q := (Int.isCoprime_iff_gcd_eq_one.mpr h.coprime_yz).symm
  have hcop_p : IsCoprime r p := (Int.isCoprime_iff_gcd_eq_one.mpr h.coprime_xz).symm
  refine ⟨fun h1 ↦ hcop_q.dvd_of_dvd_mul_right ?_, fun h2 ↦ hcop_p.dvd_of_dvd_mul_right ?_⟩
  · rw [show (a * p + b * q) * q = b * r ^ 2 + (a * q - b * p) * p by linear_combination -b * hsq]
    exact dvd_add ⟨b * r, by ring⟩ (h1.mul_right p)
  · rw [show (a * q - b * p) * p = (a * p + b * q) * q - b * r ^ 2 by linear_combination b * hsq]
    exact dvd_sub (h2.mul_right q) ⟨b * r, by ring⟩

/-- Hypotenuse divisibility: if `latticePt (a, b)` is rotatable by `pythagoreanAngle p q r`,
then `r ∣ a ^ 2 + b ^ 2`. -/
theorem hyp_dvd_norm_sq_of_isPointRotatableBy {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) {a b : ℤ}
    (hrot : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b))) :
    r ∣ a ^ 2 + b ^ 2 := by
  obtain ⟨c, hc⟩ := (isPointRotatableBy_pythagoreanAngle_iff h a b).mp hrot
  obtain ⟨d, hd⟩ := (isPointRotatableBy_pythagoreanAngle_iff' h a b).mp hrot
  have hp : r ∣ (a ^ 2 + b ^ 2) * p := ⟨a * d - b * c, by linear_combination a * hd - b * hc⟩
  have hq : r ∣ (a ^ 2 + b ^ 2) * q := ⟨a * c + b * d, by linear_combination a * hc + b * hd⟩
  have hbe : (Int.gcd p q : ℤ) = 1 := by exact_mod_cast h.gcd_legs
  rw [← mul_one (a ^ 2 + b ^ 2), ← hbe, Int.gcd_eq_gcd_ab, mul_add]
  exact dvd_add (by rw [← mul_assoc]; exact hp.mul_right _)
    (by rw [← mul_assoc]; exact hq.mul_right _)

/-- Any horizontal subrow of length strictly less than `r` contains at most one point rotatable
by `pythagoreanAngle p q r`. -/
theorem subrow_at_most_one_rotatable {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) {a₁ a₂ b : ℤ}
    (h1 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₁, b)))
    (h2 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₂, b)))
    (hdiff : |a₂ - a₁| < r) : a₁ = a₂ := by
  obtain ⟨k₁, hk₁⟩ := (isPointRotatableBy_pythagoreanAngle_iff h a₁ b).mp h1
  obtain ⟨k₂, hk₂⟩ := (isPointRotatableBy_pythagoreanAngle_iff h a₂ b).mp h2
  have hdvd : r ∣ a₂ - a₁ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.coprime_yz).symm.dvd_of_dvd_mul_right
      ⟨k₂ - k₁, by linarith⟩
  have hz : a₂ - a₁ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hdiff
  omega

/-- Compiling counterexample to the literal `0` bound in `lem.rotatable-points-easy` when the
origin is included: for `N = 1` and `(p, q, r) = (3, 4, 5)`, `2 * N ^ 2 < r`, yet
`gridPoints 1` contains `1` rotatable point (the origin `(0, 0)`). -/
theorem not_lem_rotatable_points_easy_literal_with_origin :
    PythagoreanTriple.IsPosPrimitive 3 4 5 ∧
      2 * (1 : ℤ) ^ 2 < 5 ∧
      ((gridPoints 1).filter (IsPointRotatableBy (pythagoreanAngle 3 4 5))).card = 1 := by
  refine ⟨PythagoreanTriple.isPosPrimitive_three_four_five, by norm_num, ?_⟩
  have hgrid : gridPoints 1 = {latticePt (0, 0)} := by
    ext P; simp only [mem_gridPoints_iff, Finset.mem_singleton, latticePt_def, Int.cast_zero]
    constructor
    · rintro ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩
      rw [show a = 0 by omega, show b = 0 by omega]; simp
    · rintro rfl; exact ⟨0, 0, le_rfl, by omega, le_rfl, by omega, by simp⟩
  have hrot : IsPointRotatableBy (pythagoreanAngle 3 4 5) (latticePt (0, 0)) :=
    (isPointRotatableBy_pythagoreanAngle_iff PythagoreanTriple.isPosPrimitive_three_four_five
      0 0).mpr (by norm_num)
  rw [hgrid, Finset.filter_singleton]; simp only [hrot, ↓reduceIte, Finset.card_singleton]

private lemma rotatable_gridPoints_le_of_le {N : ℕ} {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) (hNr : (N : ℤ) ≤ r) :
    ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ N := by
  have hcard_Ico : (Finset.Ico (0 : ℤ) N).card = N := by simp
  conv_rhs => rw [← hcard_Ico]
  refine Finset.card_le_card_of_injOn (fun P ↦ ⌊P 1⌋) ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a, b, _, _, hb0, hbN, rfl⟩
    simp only [Finset.mem_coe, pt_apply_one, Int.floor_intCast]
    exact Finset.mem_Ico.mpr ⟨hb0, hbN⟩
  · intro P hP Q hQ hPQ
    rw [Finset.mem_coe, Finset.mem_filter] at hP hQ
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a₁, b₁, ha10, ha1N, _, _, rfl⟩
    rcases mem_gridPoints_iff.mp hQ.1 with ⟨a₂, b₂, ha20, ha2N, _, _, rfl⟩
    simp only [pt_apply_one, Int.floor_intCast] at hPQ
    subst hPQ
    have hrot1 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₁, b₁)) := by
      simpa [latticePt_def] using hP.2
    have hrot2 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₂, b₁)) := by
      simpa [latticePt_def] using hQ.2
    rw [subrow_at_most_one_rotatable h hrot1 hrot2 (by rw [abs_lt]; constructor <;> omega)]

private lemma rotatable_gridPoints_le_block {N : ℕ} {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) :
    ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤
      r.toNat * (Nat.ceil ((N : ℝ) / (r : ℝ))) ^ 2 := by
  let k := Nat.ceil ((N : ℝ) / (r : ℝ))
  let rn := r.toNat
  have hr_pos : 0 < r := h.pos_hyp
  have hrn_eq : (rn : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
  have hN_le : (N : ℤ) ≤ (k : ℤ) * r := by
    have hk_ge : (N : ℝ) / (r : ℝ) ≤ k := Nat.le_ceil _
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr_pos
    exact_mod_cast (div_le_iff₀ hrR).mp hk_ge
  let blocks := (Finset.range k ×ˢ Finset.range k).image fun ij : ℕ × ℕ ↦
    ((Finset.Ico (ij.1 * rn : ℤ) ((ij.1 + 1) * rn) ×ˢ
      Finset.Ico (ij.2 * rn : ℤ) ((ij.2 + 1) * rn)).image latticePt).filter
      (IsPointRotatableBy (pythagoreanAngle p q r))
  have hdiv_bounds : ∀ x : ℤ, 0 ≤ x → x < N →
      0 ≤ x / r ∧ (x / r).toNat < k ∧ (x / r) * r ≤ x ∧ x < ((x / r) + 1) * r := by
    intro x hx0 hxN
    have hqd := Int.mul_ediv_add_emod x r
    have hm0 : 0 ≤ x % r := Int.emod_nonneg x hr_pos.ne'
    have hmr : x % r < r := Int.emod_lt_of_pos x hr_pos
    have hdiv_nn : 0 ≤ x / r := Int.ediv_nonneg hx0 hr_pos.le
    have hlt : (x / r).toNat < k := by
      have : (x / r) < k := by nlinarith only [hqd, hm0, hmr, hxN, hN_le, hr_pos]
      exact_mod_cast (by rwa [Int.toNat_of_nonneg hdiv_nn] : ((x / r).toNat : ℤ) < k)
    exact ⟨hdiv_nn, hlt, by linarith, by linarith⟩
  have hsub : (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) ⊆
      blocks.biUnion id := by
    intro P hP; rw [Finset.mem_filter] at hP
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a, b, ha0, haN, hb0, hbN, rfl⟩
    obtain ⟨ha_nn, hi_lt, ha_lo, ha_hi⟩ := hdiv_bounds a ha0 haN
    obtain ⟨hb_nn, hj_lt, hb_lo, hb_hi⟩ := hdiv_bounds b hb0 hbN
    let i := (a / r).toNat; let j := (b / r).toNat
    have hi_eq : (i : ℤ) = a / r := Int.toNat_of_nonneg ha_nn
    have hj_eq : (j : ℤ) = b / r := Int.toNat_of_nonneg hb_nn
    rw [Finset.mem_biUnion]
    refine ⟨_, Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩, rfl⟩, ?_⟩
    rw [id, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩,
      Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩, by simp [latticePt_def]⟩, hP.2⟩
    · push_cast; rw [hi_eq, hrn_eq]; exact ha_lo
    · push_cast; rw [hi_eq, hrn_eq]; exact ha_hi
    · push_cast; rw [hj_eq, hrn_eq]; exact hb_lo
    · push_cast; rw [hj_eq, hrn_eq]; exact hb_hi
  have hblk_card : ∀ S ∈ blocks, S.card ≤ rn := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, _, rfl⟩
    let rowSet := Finset.Ico ((j : ℤ) * rn) (((j : ℤ) + 1) * rn)
    have hrow_card : rowSet.card = rn := by
      simp only [rowSet, Int.card_Ico]
      rw [show ((j : ℤ) + 1) * rn - (j : ℤ) * rn = rn by ring]; exact Int.toNat_natCast rn
    conv_rhs => rw [← hrow_card]
    refine Finset.card_le_card_of_injOn (fun P ↦ ⌊P 1⌋) ?_ ?_
    · intro P hP; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hP
      rcases hP.1 with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hab
      simp only [Finset.mem_coe, latticePt_apply_one, Int.floor_intCast, rowSet]
      exact Finset.mem_Ico.mpr hab.2
    · intro P hP Q hQ hPQ; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hP hQ
      rcases hP with ⟨⟨⟨a₁, b₁⟩, hab1, rfl⟩, hrot1⟩
      rcases hQ with ⟨⟨⟨a₂, b₂⟩, hab2, rfl⟩, hrot2⟩
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hab1 hab2
      simp only [latticePt_apply_one, Int.floor_intCast] at hPQ; subst hPQ
      have hdiff : |a₂ - a₁| < r := by
        rw [abs_lt]; constructor <;> linarith [hab1.1.1, hab1.1.2, hab2.1.1, hab2.1.2, hrn_eq]
      rw [subrow_at_most_one_rotatable h hrot1 hrot2 hdiff]
  calc ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card
    _ ≤ ∑ S ∈ blocks, S.card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ blocks, rn := Finset.sum_le_sum fun S hS ↦ hblk_card S hS
    _ = blocks.card * rn := Finset.sum_const_nat fun _ _ ↦ rfl
    _ ≤ (Finset.range k ×ˢ Finset.range k).card * rn :=
        Nat.mul_le_mul_right _ Finset.card_image_le
    _ = rn * k ^ 2 := by simp [Finset.card_product, sq, mul_comm]

/-- **Repaired `lem.rotatable-points-easy` on `gridPoints N`**: elementary upper bounds for the
number of points in `gridPoints N` rotatable by `pythagoreanAngle p q r` in the regimes `N ≤ r`
(`≤ N`) and `r < N` (`≤ r.toNat * ⌈N / r⌉²`), plus `≤ 1` when `2 * N ^ 2 < r`. -/
theorem rotatable_points_easy_grid (N : ℕ) {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) :
    (2 * (N : ℤ) ^ 2 < r →
      ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ 1) ∧
    ((N : ℤ) ≤ r →
      ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ N) ∧
    (r < (N : ℤ) →
      ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤
        r.toNat * (Nat.ceil ((N : ℝ) / (r : ℝ))) ^ 2) := by
  refine ⟨fun hr ↦ ?_, rotatable_gridPoints_le_of_le h, fun _ ↦ rotatable_gridPoints_le_block h⟩
  have hsub : (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) ⊆ {0} := by
    intro P hP; rw [Finset.mem_filter] at hP
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a, b, ha0, haN, hb0, hbN, rfl⟩
    have hdvd := hyp_dvd_norm_sq_of_isPointRotatableBy h
      (by simpa [latticePt_def] using hP.2 :
        IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)))
    have hbd : a ^ 2 + b ^ 2 < r := by
      rcases eq_or_lt_of_le ha0 with rfl | _ <;> rcases eq_or_lt_of_le hb0 with rfl | _
      · exact h.pos_hyp
      · have : b ≤ N - 1 := by omega
        nlinarith only [hb0, this, hr]
      · have : a ≤ N - 1 := by omega
        nlinarith only [ha0, this, hr]
      · have ha' : a ≤ N - 1 := by omega
        have hb' : b ≤ N - 1 := by omega
        nlinarith only [ha0, ha', hb0, hb', hr]
    have h0 : a ^ 2 + b ^ 2 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd
      (by rw [abs_of_nonneg (by positivity)]; exact hbd)
    have ha_zero : a = 0 := by nlinarith only [h0, sq_nonneg b]
    have hb_zero : b = 0 := by nlinarith only [h0, ha_zero]
    simp [ha_zero, hb_zero]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Repaired `lem.rotatable-points-easy`**: exact three-regime upper bound on the number of
non-origin grid points in `gridNonOriginPoints N` rotatable by `pythagoreanAngle p q r`. -/
theorem rotatable_points_easy (N : ℕ) {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) :
    (2 * (N : ℤ) ^ 2 < r →
      ((gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card = 0) ∧
    ((N : ℤ) ≤ r ∧ r ≤ 2 * (N : ℤ) ^ 2 →
      ((gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ N) ∧
    (r < (N : ℤ) →
      ((gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤
        r.toNat * (Nat.ceil ((N : ℝ) / (r : ℝ))) ^ 2) := by
  have heasy := rotatable_points_easy_grid N h
  have hsub : (gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) ⊆
      (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) := by
    rw [gridNonOriginPoints_def]
    exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  refine ⟨fun hr ↦ ?_, fun ⟨hNr, _⟩ ↦ (Finset.card_le_card hsub).trans (heasy.2.1 hNr),
    fun hrN ↦ (Finset.card_le_card hsub).trans (heasy.2.2 hrN)⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; rw [Finset.mem_filter, mem_gridNonOriginPoints_iff] at hP
  rcases mem_gridPoints_iff.mp hP.1.2 with ⟨a, b, ha0, haN, hb0, hbN, rfl⟩
  have hdvd := hyp_dvd_norm_sq_of_isPointRotatableBy h
    (by simpa [latticePt_def] using hP.2 :
      IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)))
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    have ha : a = 0 := by nlinarith only [hle, sq_nonneg b]
    have hb : b = 0 := by nlinarith only [hle, ha]
    exact hP.1.1 (by simp [ha, hb])
  have hlt : a ^ 2 + b ^ 2 < r := by
    have ha' : a ≤ N - 1 := by omega
    have hb' : b ≤ N - 1 := by omega
    nlinarith only [ha0, ha', hb0, hb', hr]
  have := Int.le_of_dvd hpos hdvd
  omega

/-! ### Section 2: Sublinear Point Bound for Large Hypotenuses (`lem.rotatable-points-hard`) -/

private lemma exists_rotatable_column_eq_emod {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) :
    ∃ c : ℤ, ∀ a b : ℤ,
      IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)) → r ∣ a - c * b := by
  have hbe : (Int.gcd q r : ℤ) = 1 := by exact_mod_cast h.coprime_yz
  refine ⟨Int.gcdA q r * p, fun a b hrot ↦ ?_⟩
  obtain ⟨k, hk⟩ := (isPointRotatableBy_pythagoreanAngle_iff h a b).mp hrot
  have hrel : (Int.gcd q r : ℤ) = q * Int.gcdA q r + r * Int.gcdB q r := Int.gcd_eq_gcd_ab q r
  rw [hbe] at hrel
  exact ⟨k * Int.gcdA q r + a * Int.gcdB q r, by
    linear_combination Int.gcdA q r * hk + a * hrel⟩

private lemma rot_row_pair_sub {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) {a₁ b₁ a₂ b₂ : ℤ}
    (h1 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₁, b₁)))
    (h2 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₂, b₂))) :
    IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₂ - a₁, b₂ - b₁)) := by
  rw [isPointRotatableBy_pythagoreanAngle_iff h] at h1 h2 ⊢
  rw [show (a₂ - a₁) * q - (b₂ - b₁) * p = (a₂ * q - b₂ * p) - (a₁ * q - b₁ * p) by ring]
  exact dvd_sub h2 h1

private lemma card_filter_gridPoints_eq_image_row {N : ℕ} {p q r : ℤ}
    (h : PythagoreanTriple.IsPosPrimitive p q r) (hNr : (N : ℤ) ≤ r) :
    ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card =
      (((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).image
        fun P ↦ ⌊P 1⌋).card := by
  refine Finset.card_bij (fun P _ ↦ ⌊P 1⌋) (fun _ hP ↦ Finset.mem_image_of_mem _ hP)
    (fun P hP Q hQ hPQ ↦ ?_) (fun b hb ↦ ?_)
  · rw [Finset.mem_filter] at hP hQ
    rcases mem_gridPoints_iff.mp hP.1 with ⟨x₁, y₁, hx₁0, hx₁N, _, _, rfl⟩
    rcases mem_gridPoints_iff.mp hQ.1 with ⟨x₂, y₂, hx₂0, hx₂N, _, _, rfl⟩
    simp only [pt_apply_one, Int.floor_intCast] at hPQ; subst hPQ
    have hr1 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (x₁, y₁)) := by
      simpa [latticePt_def] using hP.2
    have hr2 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (x₂, y₁)) := by
      simpa [latticePt_def] using hQ.2
    rw [subrow_at_most_one_rotatable h hr1 hr2 (by rw [abs_lt]; constructor <;> omega)]
  · rcases Finset.mem_image.mp hb with ⟨P, hP, rfl⟩; exact ⟨P, hP, rfl⟩

private lemma two_offset_subset_card_le {N r s L off : ℤ} (hs : 0 < s) (hLs : L * s ≤ r)
    (Tset : Finset ℤ) (w : ℤ → ℤ) (hT_rng : ∀ t ∈ Tset, 0 ≤ t ∧ t < L)
    (hw_rng : ∀ t ∈ Tset, 0 ≤ w t ∧ w t < N)
    (hw_form : ∀ t ∈ Tset, w t = off + t * s ∨ w t = off + t * s - r) :
    Tset.card ≤ (N / s + 1).toNat := by
  have hchain : ∀ (off' : ℤ) (Tsub : Finset ℤ) (hne : Tsub.Nonempty),
      (∀ t ∈ Tsub, t ∈ Tset ∧ w t = off' + t * s) →
      ((Tsub.card : ℤ) - 1) * s ≤ w (Tsub.max' hne) - w (Tsub.min' hne) := by
    intro off' Tsub hne hsub
    have hsub_Icc : Tsub ⊆ Finset.Icc (Tsub.min' hne) (Tsub.max' hne) := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
    have hc := Finset.card_le_card hsub_Icc
    rw [Int.card_Icc] at hc
    have hle_mm : Tsub.min' hne ≤ Tsub.max' hne := Finset.min'_le _ _ (Finset.max'_mem _ hne)
    have hcardZ : (Tsub.card : ℤ) - 1 ≤ Tsub.max' hne - Tsub.min' hne := by omega
    rw [(hsub _ (Finset.min'_mem _ hne)).2, (hsub _ (Finset.max'_mem _ hne)).2]
    have hmul := mul_le_mul_of_nonneg_right hcardZ hs.le
    linarith only [hmul, show (off' + Tsub.max' hne * s) - (off' + Tsub.min' hne * s) =
      (Tsub.max' hne - Tsub.min' hne) * s by ring]
  let T0 := Tset.filter fun t ↦ w t = off + t * s
  let T1 := Tset.filter fun t ↦ w t = off + t * s - r
  have hsplit : Tset ⊆ T0 ∪ T1 := fun t ht ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, T0, T1]
    rcases hw_form t ht with h | h <;> simp [ht, h]
  suffices hsum : T0.card + T1.card ≤ (N / s + 1).toNat from
    ((Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)).trans hsum
  have hsingle : ∀ (off' : ℤ) (Tsub : Finset ℤ), Tsub ⊆ Tset →
      (∀ t ∈ Tsub, w t = off' + t * s) → Tsub.Nonempty → Tsub.card ≤ (N / s + 1).toNat := by
    intro off' Tsub hsub hw_eq hne
    have hbd := hchain off' Tsub hne fun t ht ↦ ⟨hsub ht, hw_eq t ht⟩
    have hm0 := hw_rng _ (hsub (Finset.min'_mem _ hne))
    have hmM := hw_rng _ (hsub (Finset.max'_mem _ hne))
    have hdiv : (Tsub.card : ℤ) - 1 ≤ N / s := (Int.le_ediv_iff_mul_le hs).mpr (by linarith)
    have hN0 : 0 ≤ N / s := Int.ediv_nonneg (by linarith) hs.le
    omega
  by_cases h0 : T0.Nonempty <;> by_cases h1 : T1.Nonempty
  · have hc0 := hchain off T0 h0 fun t ht ↦ Finset.mem_filter.mp ht
    have hc1 := hchain (off - r) T1 h1 fun t ht ↦ by
      have hm := Finset.mem_filter.mp ht; exact ⟨hm.1, by linarith⟩
    have hm0 := Finset.mem_filter.mp (Finset.min'_mem _ h0)
    have hsM := Finset.mem_filter.mp (Finset.max'_mem _ h1)
    have htmM := hw_rng _ (Finset.mem_filter.mp (Finset.max'_mem _ h0)).1
    have hsm0 := hw_rng _ (Finset.mem_filter.mp (Finset.min'_mem _ h1)).1
    have hsmax_L := (hT_rng _ hsM.1).2
    have htmin_0 := (hT_rng _ hm0.1).1
    have h_diff_r : (T1.max' h1 - T0.min' h0 + 1) * s ≤ r :=
      (mul_le_mul_of_nonneg_right (by omega : T1.max' h1 - T0.min' h0 + 1 ≤ L) hs.le).trans hLs
    have h_cross : w (T1.max' h1) + s ≤ w (T0.min' h0) := by
      rw [hm0.2, hsM.2]
      linarith only [h_diff_r, show off + T1.max' h1 * s - r + s =
        off + T0.min' h0 * s + ((T1.max' h1 - T0.min' h0 + 1) * s - r) by ring]
    have hmul_sum : ((T0.card + T1.card : ℤ) - 1) * s ≤ N := by
      have hring : ((T0.card + T1.card : ℤ) - 1) * s =
          ((T0.card : ℤ) - 1) * s + ((T1.card : ℤ) - 1) * s + s := by ring
      linarith only [hc0, hc1, h_cross, htmM.2, hsm0.1, hring]
    have hdiv : (T0.card + T1.card : ℤ) - 1 ≤ N / s := (Int.le_ediv_iff_mul_le hs).mpr hmul_sum
    have hN0 : 0 ≤ N / s := Int.ediv_nonneg (by linarith [htmM.1, htmM.2]) hs.le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, add_zero]
    exact hsingle off T0 (Finset.filter_subset _ _) (fun t ht ↦ (Finset.mem_filter.mp ht).2) h0
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty, zero_add]
    exact hsingle (off - r) T1 (Finset.filter_subset _ _)
      (fun t ht ↦ by linarith [(Finset.mem_filter.mp ht).2]) h1
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.not_nonempty_iff_eq_empty.mp h1]; simp

private lemma prog_count_le_of_step {N r c u v L b₀ : ℤ} (hr : 0 < r) (hNr : N ≤ r)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hL_mul_u : L * |u| ≤ r) (hc_uv : r ∣ u - c * v)
    (R : Finset ℤ) (hR_sub : ∀ b ∈ R, ∃ a : ℤ, 0 ≤ a ∧ a < N ∧ a = (c * b) % r) :
    (R.filter fun b ↦ ∃ t : ℤ, 0 ≤ t ∧ t < L ∧ b = b₀ + t * v).card ≤ (N / |u| + 1).toNat := by
  have hu_abs_pos : 0 < |u| := abs_pos.mpr hu_ne
  let Tset := (Finset.Ico 0 L).filter fun t ↦ b₀ + t * v ∈ R
  have hcard_le :
      (R.filter fun b ↦ ∃ t : ℤ, 0 ≤ t ∧ t < L ∧ b = b₀ + t * v).card ≤ Tset.card := by
    refine Finset.card_le_card_of_injOn (fun b ↦ (b - b₀) / v) ?_ ?_
    · intro b hb; rw [Finset.mem_coe, Finset.mem_filter] at hb
      rcases hb.2 with ⟨t, ht0, htL, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only; rw [add_sub_cancel_left, Int.mul_ediv_cancel _ hv_ne]
      exact ⟨⟨ht0, htL⟩, hb.1⟩
    · intro b₁ hb₁ b₂ hb₂ hEq; rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁.2 with ⟨t₁, _, _, rfl⟩; rcases hb₂.2 with ⟨t₂, _, _, rfl⟩
      dsimp only at hEq
      rw [add_sub_cancel_left, Int.mul_ediv_cancel _ hv_ne,
        add_sub_cancel_left, Int.mul_ediv_cancel _ hv_ne] at hEq
      rw [hEq]
  let wMap : ℤ → ℤ := fun t ↦ (c * (b₀ + t * v)) % r
  have hmod_dvd : ∀ x : ℤ, r ∣ x % r - x := fun x ↦
    ⟨-(x / r), by linarith [Int.mul_ediv_add_emod x r]⟩
  have hcol_form : ∀ t ∈ Tset,
      0 ≤ wMap t ∧ wMap t < N ∧ r ∣ wMap t - (c * b₀ % r + t * u) := fun t ht ↦ by
    rw [Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨a, ha0, haN, ha_eq⟩ := hR_sub (b₀ + t * v) ht.2
    refine ⟨by dsimp [wMap]; rw [← ha_eq]; exact ha0,
      by dsimp [wMap]; rw [← ha_eq]; exact haN, ?_⟩
    have h2 : r ∣ c * (b₀ + t * v) - (c * b₀ + t * u) := by
      rw [show c * (b₀ + t * v) - (c * b₀ + t * u) = -t * (u - c * v) by ring]
      exact hc_uv.mul_left (-t)
    convert dvd_sub (dvd_add (hmod_dvd (c * (b₀ + t * v))) h2) (hmod_dvd (c * b₀)) using 1; ring
  let w' : ℤ → ℤ := fun t ↦ if 0 ≤ u then wMap t else N - 1 - wMap t
  let off : ℤ := if 0 ≤ u then c * b₀ % r else N - 1 - c * b₀ % r
  refine hcard_le.trans (@two_offset_subset_card_le N r |u| L off hu_abs_pos hL_mul_u Tset w'
    (fun t ht ↦ Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1) ?_ ?_)
  · intro t ht; obtain ⟨hw0, hwN, _⟩ := hcol_form t ht; dsimp [w']; split_ifs <;> omega
  · intro t ht; obtain ⟨hw0, hwN, k, hk⟩ := hcol_form t ht
    have ht_rng := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    have hcb0_nn : 0 ≤ c * b₀ % r := Int.emod_nonneg _ hr.ne'
    have hcb0_lt : c * b₀ % r < r := Int.emod_lt_of_pos _ hr
    have htu_lt_r : |t * u| < r := by
      rw [abs_mul, abs_of_nonneg ht_rng.1]
      exact (mul_lt_mul_of_pos_right ht_rng.2 hu_abs_pos).trans_le hL_mul_u
    have hw_lt_r : wMap t < r := lt_of_lt_of_le hwN hNr
    dsimp [w', off]
    split_ifs with hu0
    · have htu0 : 0 ≤ t * u := mul_nonneg ht_rng.1 hu0
      have htu_r : t * u < r := (abs_lt.mp htu_lt_r).2
      have hk_bd : -2 < k ∧ k < 1 :=
        ⟨by nlinarith only [hk, hw0, hcb0_lt, htu_r, hr],
         by nlinarith only [hk, hw_lt_r, hcb0_nn, htu0, hr]⟩
      rw [abs_of_nonneg hu0]
      rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl <;> [left; right] <;> linarith
    · push Not at hu0
      have htu0 : t * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_rng.1 hu0.le
      have htu_r : -r < t * u := (abs_lt.mp htu_lt_r).1
      have hk_bd : -1 < k ∧ k < 2 :=
        ⟨by nlinarith only [hk, hw0, hcb0_lt, htu0, hr],
         by nlinarith only [hk, hw_lt_r, hcb0_nn, htu_r, hr]⟩
      rw [abs_of_neg hu0]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;> linarith

private lemma small_gap_real_arith {M N v u L K A : ℝ}
    (hM : 5 ≤ M) (hN : M ^ 5 ≤ N) (hv0 : 0 < v) (hvM : v ≤ M - 1)
    (huM : M ^ 2 < u) (huN : u < N) (hL_pos : 0 < L) (hLu : M ^ 4 * N ≤ L * u)
    (hK : K ≤ N / (L * v) + 1) (hA : A ≤ N / u + 1) (hA0 : 0 ≤ A) :
    v * K * A ≤ N / M := by
  have hN0 : 0 < N := by nlinarith
  have hu0 : 0 < u := by nlinarith
  have hM0 : 0 < M := by linarith
  have hA2 : A ≤ 2 * (N / u) := by
    have : 1 ≤ N / u := (one_le_div hu0).mpr huN.le; linarith
  have hprod : v * (N / (L * v)) * A ≤ 2 * N / M ^ 4 := by
    rw [show v * (N / (L * v)) = N / L by field_simp [hv0.ne']]
    refine le_trans (mul_le_mul_of_nonneg_left hA2 (by positivity)) ?_
    rw [show N / L * (2 * (N / u)) = (2 * N * N) / (L * u) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hLu]
  have hKA : v * K * A ≤ v * A + 2 * N / M ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hA0) hv0.le]
  have hA_M2 : A ≤ N / M ^ 2 + 1 := by
    have := div_le_div_of_nonneg_left hN0.le (by positivity) huM.le; linarith
  have hvA : v * A ≤ (M - 1) * (N / M ^ 2 + 1) := mul_le_mul hvM hA_M2 hA0 (by linarith)
  have h_final : (M - 1) * (N / M ^ 2 + 1) + 2 * N / M ^ 4 ≤ N / M := by
    have hM4 : M ^ 4 ≠ 0 := by positivity
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < M ^ 4)
    have h_lhs : ((M - 1) * (N / M ^ 2 + 1) + 2 * N / M ^ 4) * M ^ 4 =
        (M - 1) * (N * M ^ 2 + M ^ 4) + 2 * N := by field_simp [hM4]
    have h_rhs : N / M * M ^ 4 = N * M ^ 3 := by field_simp [hM4]
    rw [h_lhs, h_rhs]
    have hM2 : (2 : ℝ) ≤ M ^ 2 - 2 := by nlinarith
    have hNM : M ^ 5 ≤ N * (M ^ 2 - 2) := by nlinarith
    nlinarith
  linarith

private lemma rotatable_points_hard_case_small_gap {M N : ℕ} (hM : 4 < M)
    {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) (hN : M ^ 5 ≤ N)
    (hr : 2 * (M : ℤ) ^ 4 * (N : ℤ) ≤ r) {a₁ b₁ a₂ b₂ : ℤ}
    (ha_gap : |a₂ - a₁| < N)
    (hrot₁ : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₁, b₁)))
    (hrot₂ : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a₂, b₂)))
    (hb_lt : b₁ < b₂) (hb_gap : b₂ - b₁ < M) :
    ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ N / M := by
  let u : ℤ := a₂ - a₁
  let v : ℤ := b₂ - b₁
  have hv_pos : 0 < v := by omega
  have hM5 : (5 : ℤ) ≤ M := by exact_mod_cast hM
  have hM4_nn : (0 : ℤ) ≤ (M : ℤ) ^ 4 := by positivity
  have hN1 : (1 : ℤ) ≤ N := by
    have : 5 ^ 5 ≤ N := le_trans (Nat.pow_le_pow_left (by omega) 5) hN; omega
  have huv_ge : r ≤ u ^ 2 + v ^ 2 := Int.le_of_dvd (by positivity)
    (hyp_dvd_norm_sq_of_isPointRotatableBy h (rot_row_pair_sub h hrot₁ hrot₂))
  have hv_sq_lt : v ^ 2 < (M : ℤ) ^ 4 := by
    have h1 : v ^ 2 < (M : ℤ) ^ 2 := by nlinarith only [hv_pos, hb_gap]
    have h2 : (M : ℤ) ^ 2 ≤ (M : ℤ) ^ 4 := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 2 ≤ 4)
    omega
  have hr_gt : 2 * (M : ℤ) ^ 4 ≤ r := by nlinarith only [hr, hN1, hM4_nn]
  have hu_abs_gt : (M : ℤ) ^ 2 < |u| := by
    have h1 : (M : ℤ) ^ 4 < |u| ^ 2 := by rw [sq_abs]; linarith only [huv_ge, hv_sq_lt, hr_gt]
    have hM2_nn : (0 : ℤ) ≤ (M : ℤ) ^ 2 := by positivity
    nlinarith only [h1, abs_nonneg u, hM2_nn]
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    rw [hu0, abs_zero] at hu_abs_gt; nlinarith only [hu_abs_gt, hM5]
  have hu_abs_pos : 0 < |u| := abs_pos.mpr hu_ne
  have hu_abs_lt : |u| < N := ha_gap
  let qU : ℤ := (N : ℤ) / |u|
  have hqU_pos : 1 ≤ qU := by
    have := Int.ediv_le_ediv hu_abs_pos (show |u| ≤ N by omega)
    rwa [Int.ediv_self hu_abs_pos.ne'] at this
  let L : ℤ := 2 * (M : ℤ) ^ 4 * qU
  have hL_pos : 0 < L := by positivity
  have hqd_N : |u| * qU + (N : ℤ) % |u| = N := Int.mul_ediv_add_emod (N : ℤ) |u|
  have hN_le_2qU : (N : ℤ) ≤ 2 * qU * |u| := by
    have hmod := Int.emod_lt_of_pos (N : ℤ) hu_abs_pos
    have h1 : |u| ≤ qU * |u| := le_mul_of_one_le_left hu_abs_pos.le hqU_pos
    linarith only [hqd_N, hmod, h1]
  have hM4N_le : (M : ℤ) ^ 4 * N ≤ L * |u| := by
    have hL_eq : L * |u| = (M : ℤ) ^ 4 * (2 * qU * |u|) := by dsimp [L]; ring
    nlinarith only [hL_eq, hN_le_2qU, hM4_nn]
  have hL_mul_u : L * |u| ≤ r := by
    have hmod := Int.emod_nonneg (N : ℤ) hu_abs_pos.ne'
    have hmul : qU * |u| ≤ N := by linarith only [hqd_N, hmod]
    have hle : L * |u| = 2 * (M : ℤ) ^ 4 * (qU * |u|) := by dsimp [L]; ring
    nlinarith only [hr, hle, hmul, hM4_nn]
  obtain ⟨c, hc⟩ := exists_rotatable_column_eq_emod h
  have hc_uv : r ∣ u - c * v := hc u v (rot_row_pair_sub h hrot₁ hrot₂)
  have hNr : (N : ℤ) ≤ r := by
    have hM4_1 : (1 : ℤ) ≤ (M : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 M (by omega)
    nlinarith only [hr, hM4_1, hN1]
  let S := (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))
  let R : Finset ℤ := S.image fun P ↦ ⌊P 1⌋
  have hSR : S.card = R.card := card_filter_gridPoints_eq_image_row h hNr
  have hR_sub : ∀ b ∈ R, 0 ≤ b ∧ b < N ∧ ∃ a : ℤ, 0 ≤ a ∧ a < N ∧ a = (c * b) % r := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨P, hP, rfl⟩; rw [Finset.mem_filter] at hP
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a, y, ha0, haN, hy0, hyN, rfl⟩
    simp only [pt_apply_one, Int.floor_intCast]
    have ha_mod : a = (c * y) % r := by
      have hmod : a % r = (c * y) % r := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
        simpa [Int.sub_emod] using Int.emod_eq_zero_of_dvd
          (hc a y (by simpa [latticePt_def] using hP.2)))
      rw [← hmod, Int.emod_eq_of_lt ha0 (by omega)]
    exact ⟨hy0, hyN, a, ha0, haN, ha_mod⟩
  let A_cnt : ℕ := ((N : ℤ) / |u| + 1).toNat
  let K_blocks : ℤ := ((N : ℤ) - 1) / (L * v) + 1
  have hK_pos : 0 < K_blocks := by
    have : 0 ≤ ((N : ℤ) - 1) / (L * v) := Int.ediv_nonneg (by omega) (by positivity)
    omega
  let progs := (Finset.Ico 0 v ×ˢ Finset.Ico 0 K_blocks).image fun rk : ℤ × ℤ ↦
    R.filter fun b ↦ ∃ t : ℤ, 0 ≤ t ∧ t < L ∧ b = (rk.1 + rk.2 * L * v) + t * v
  have hR_cover : R ⊆ progs.biUnion id := fun b hb ↦ by
    obtain ⟨hb0, hbN, _⟩ := hR_sub b hb
    have hq_nn : 0 ≤ b / v := Int.ediv_nonneg hb0 hv_pos.le
    have hq1 : L * ((b / v) / L) + (b / v) % L = b / v := Int.mul_ediv_add_emod (b / v) L
    have hb1 : v * (b / v) + b % v = b := Int.mul_ediv_add_emod b v
    have hblk_lt : (b / v) / L < K_blocks := by
      have hN1_div : (L * v) * (((N : ℤ) - 1) / (L * v)) + ((N : ℤ) - 1) % (L * v) = N - 1 :=
        Int.mul_ediv_add_emod ((N : ℤ) - 1) (L * v)
      have h1 : (b / v) / L * (L * v) ≤ b := by
        have hle1 : (b / v) / L * L ≤ b / v := by
          have := Int.emod_nonneg (b / v) hL_pos.ne'; linarith only [hq1, this]
        have hm1 := mul_le_mul_of_nonneg_right hle1 hv_pos.le
        have hmodb := Int.emod_nonneg b hv_pos.ne'
        linarith only [hm1, hb1, hmodb, show (b / v) / L * (L * v) = (b / v) / L * L * v by ring]
      have h2 : (N : ℤ) - 1 < K_blocks * (L * v) := by
        have hm := Int.emod_lt_of_pos ((N : ℤ) - 1) (by positivity : 0 < L * v)
        have hK_eq : K_blocks * (L * v) = (L * v) * (((N : ℤ) - 1) / (L * v)) + L * v := by
          dsimp [K_blocks]; ring
        linarith only [hN1_div, hm, hK_eq]
      by_contra hle; push Not at hle
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℤ) ≤ L * v)
      linarith only [h1, h2, hmul, hbN]
    have hb_eq : b = (b % v + (b / v) / L * L * v) + ((b / v) % L) * v := by
      calc b = v * (b / v) + b % v := hb1.symm
        _ = v * (L * ((b / v) / L) + (b / v) % L) + b % v := by rw [hq1]
        _ = (b % v + (b / v) / L * L * v) + ((b / v) % L) * v := by ring
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨(b % v, (b / v) / L),
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg b hv_pos.ne',
        Int.emod_lt_of_pos b hv_pos⟩,
        Finset.mem_Ico.mpr ⟨Int.ediv_nonneg hq_nn hL_pos.le, hblk_lt⟩⟩, rfl⟩,
      by rw [id, Finset.mem_filter]; exact ⟨hb, (b / v) % L,
        Int.emod_nonneg _ hL_pos.ne', Int.emod_lt_of_pos _ hL_pos, hb_eq⟩⟩
  have hR_le : R.card ≤ v.toNat * K_blocks.toNat * A_cnt := by
    have h1 := (Finset.card_le_card hR_cover).trans Finset.card_biUnion_le
    have h2 : ∑ T ∈ progs, T.card ≤ ∑ _ ∈ progs, A_cnt := Finset.sum_le_sum fun T hT ↦ by
      rcases Finset.mem_image.mp hT with ⟨⟨res, blk⟩, _, rfl⟩
      exact prog_count_le_of_step h.pos_hyp hNr hu_ne hv_pos.ne' hL_mul_u hc_uv R
        (fun b hb ↦ (hR_sub b hb).2.2)
    have h3 : progs.card ≤ v.toNat * K_blocks.toNat := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Int.card_Ico, Int.card_Ico]; simp
    exact h1.trans (h2.trans (by
      rw [Finset.sum_const_nat fun _ _ ↦ rfl]; exact Nat.mul_le_mul_right _ h3))
  have hR_le_R : (R.card : ℝ) ≤ (v : ℝ) * (K_blocks : ℝ) * (A_cnt : ℝ) := by
    exact_mod_cast (by
      calc (R.card : ℤ) ≤ (v.toNat * K_blocks.toNat * A_cnt : ℕ) := by exact_mod_cast hR_le
        _ = v * K_blocks * A_cnt := by
          push_cast; rw [Int.toNat_of_nonneg hv_pos.le, Int.toNat_of_nonneg hK_pos.le])
  have hA_R : (A_cnt : ℝ) ≤ (N : ℝ) / |(u : ℝ)| + 1 := by
    have h1 : (A_cnt : ℤ) ≤ (N : ℤ) / |u| + 1 := by dsimp [A_cnt]; omega
    have hmul_Z : ((N : ℤ) / |u|) * |u| ≤ N := by
      have := Int.emod_nonneg (N : ℤ) hu_abs_pos.ne'; linarith only [hqd_N, this]
    have h2 : (((N : ℤ) / |u| : ℤ) : ℝ) ≤ (N : ℝ) / |(u : ℝ)| := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hmul_Z
    linarith only [(by exact_mod_cast h1 : (A_cnt : ℝ) ≤ (((N : ℤ) / |u| : ℤ) : ℝ) + 1), h2]
  have hK_R : (K_blocks : ℝ) ≤ (N : ℝ) / ((L : ℝ) * (v : ℝ)) + 1 := by
    have h1 : ((K_blocks - 1 : ℤ) : ℝ) * ((L : ℝ) * (v : ℝ)) ≤ (N : ℝ) - 1 := by
      exact_mod_cast (show (K_blocks - 1) * (L * v) ≤ N - 1 by
        have hqd := Int.mul_ediv_add_emod ((N : ℤ) - 1) (L * v)
        have hm := Int.emod_nonneg ((N : ℤ) - 1) (by positivity : L * v ≠ 0)
        have hK_eq : (K_blocks - 1) * (L * v) = (L * v) * (((N : ℤ) - 1) / (L * v)) := by
          dsimp [K_blocks]; ring
        linarith only [hqd, hm, hK_eq])
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    push_cast at h1; linarith only [h1]
  have hR_real : (R.card : ℝ) ≤ (N : ℝ) / (M : ℝ) := hR_le_R.trans
    (small_gap_real_arith (by exact_mod_cast hM) (by exact_mod_cast hN)
      (by exact_mod_cast hv_pos) (by exact_mod_cast (by omega : v ≤ (M : ℤ) - 1))
      (by exact_mod_cast hu_abs_gt) (by exact_mod_cast hu_abs_lt) (by exact_mod_cast hL_pos)
      (by exact_mod_cast hM4N_le) hK_R hA_R (by positivity))
  rw [← hSR] at hR_real
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < M)] at hR_real
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by exact_mod_cast hR_real)

private lemma pigeonhole_long_constant_run {K M N : ℕ} (hM : 4 < M) (hKM : N < K * M)
    (hMN : M ^ 5 ≤ N) {r_seq : Fin K → ℤ} (hK_pos : 0 < K) (hr0 : 0 ≤ r_seq ⟨0, hK_pos⟩)
    (hrK : r_seq ⟨K - 1, Nat.sub_lt hK_pos one_pos⟩ < N)
    (hnogap : ∀ i : ℕ, (hi : i + 1 < K) →
      (M : ℤ) ≤ r_seq ⟨i + 1, hi⟩ - r_seq ⟨i, Nat.lt_of_succ_lt hi⟩) :
    ∃ (j s : ℕ) (hjs : j + s < K), (N : ℤ) ≤ (M : ℤ) ^ 2 * (s : ℤ) ∧
      ∀ k : ℕ, (hk : k < s) →
        r_seq ⟨j + k + 1, lt_of_lt_of_le (by omega) hjs⟩ -
          r_seq ⟨j + k, lt_trans (by omega) hjs⟩ = M := by
  have hK_gt : M ^ 4 < K := (Nat.mul_lt_mul_right (by omega : 0 < M)).mp
    (by rw [← pow_succ]; exact lt_of_le_of_lt hMN hKM)
  have hM4_ge : 625 ≤ M ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 5 ≤ M) 4)
  have hK_ge : M ^ 4 ≤ K - 1 := by omega
  let exc : ℕ → ℤ := fun i ↦
    if hi : i + 1 < K then r_seq ⟨i + 1, hi⟩ - r_seq ⟨i, Nat.lt_of_succ_lt hi⟩ - M else 0
  have hexc_nn : ∀ i : ℕ, 0 ≤ exc i := fun i ↦ by
    dsimp [exc]; split_ifs with hi; exacts [sub_nonneg.mpr (hnogap i hi), le_rfl]
  have hsum_exc : ∑ i ∈ Finset.range (K - 1), exc i =
      r_seq ⟨K - 1, Nat.sub_lt hK_pos one_pos⟩ - r_seq ⟨0, hK_pos⟩ -
        ((K - 1 : ℕ) : ℤ) * M := by
    have htel : ∀ n : ℕ, (hn : n ≤ K - 1) → ∑ i ∈ Finset.range n, exc i =
        r_seq ⟨n, Nat.lt_of_le_pred hK_pos hn⟩ - r_seq ⟨0, hK_pos⟩ - (n : ℤ) * M :=
      fun n hn ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
          have hni : n + 1 < K := by omega
          simp only [exc, hni, ↓reduceDIte]; push_cast; ring
    exact htel (K - 1) le_rfl
  have hK1_eq : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hsum_ub : ∑ i ∈ Finset.range (K - 1), exc i ≤ (M : ℤ) - 2 := by
    have h1 : (N : ℤ) < (K : ℤ) * M := by exact_mod_cast hKM
    have h2 : ((K - 1 : ℕ) : ℤ) * M = (K : ℤ) * M - M := by rw [hK1_eq]; ring
    rw [hsum_exc, h2]; linarith only [h1, hr0, hrK]
  let bad := (Finset.range (K - 1)).filter fun i ↦ 0 < exc i
  have hbad_card : (bad.card : ℤ) ≤ M - 2 := by
    have h1 : (bad.card : ℤ) ≤ ∑ i ∈ bad, exc i :=
      calc (bad.card : ℤ) = ∑ _ ∈ bad, (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ bad, exc i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ bad, exc i ≤ ∑ i ∈ Finset.range (K - 1), exc i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hexc_nn i
    linarith only [h1, h2, hsum_ub]
  let pts : Finset ℕ := insert 0 (insert (K - 1) (bad.image (· + 1)))
  have hbad_nat : bad.card ≤ M - 2 := by omega
  have hpts_card : pts.card ≤ M := by
    have h1 : pts.card ≤ (insert (K - 1) (bad.image (· + 1))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (insert (K - 1) (bad.image (· + 1))).card ≤ (bad.image (· + 1)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : (bad.image (· + 1)).card ≤ bad.card := Finset.card_image_le
    omega
  have h0_pts : 0 ∈ pts := Finset.mem_insert_self _ _
  have hK1_pts : K - 1 ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let L := pts.card
  let emb := pts.orderEmbOfFin (rfl : pts.card = L)
  have hL_pos : 2 ≤ L := by
    have hne : (0 : ℕ) ≠ K - 1 := by omega
    have hsub : ({0, K - 1} : Finset ℕ) ⊆ pts := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [L, Finset.card_pair hne] using Finset.card_le_card hsub
  have hemb_0 : emb ⟨0, by omega⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ 0 h0_pts) (Finset.le_min' _ _ _ fun _ _ ↦ Nat.zero_le _)
  have hemb_last : emb ⟨L - 1, Nat.sub_lt (by omega) one_pos⟩ = K - 1 := by
    rw [Finset.orderEmbOfFin_last]
    · refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ hK1_pts)
      simp only [pts, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
      · omega
      · exact le_rfl
      · rw [Finset.mem_filter, Finset.mem_range] at hy; omega
    · exact Finset.card_pos.mpr ⟨0, h0_pts⟩
  have hmax_gap : ∃ i : Fin (L - 1),
      ((K - 1 : ℕ) : ℤ) ≤
        (M - 1 : ℤ) * ((emb ⟨i.1 + 1, by omega⟩ : ℤ) - emb ⟨i.1, by omega⟩) := by
    by_contra hall; push Not at hall
    have hbound : ∀ n : ℕ, (hn : n ≤ L - 1) → 0 < n →
        (M - 1 : ℤ) * (emb ⟨n, by omega⟩ : ℤ) < (n : ℤ) * ((K - 1 : ℕ) : ℤ) := by
      intro n; induction n with
      | zero => intro _ hn0; exact absurd hn0 (lt_irrefl 0)
      | succ n ih =>
        intro hn _; have hi := hall ⟨n, by omega⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · rw [hemb_0] at hi; simpa using hi
        · have ih' := ih (Nat.le_of_succ_le hn) hn_pos; push_cast; linarith only [hi, ih']
    have hlast_lt := hbound (L - 1) le_rfl (by omega)
    rw [hemb_last] at hlast_lt
    have hL1 : ((L - 1 : ℕ) : ℤ) ≤ (M - 1 : ℤ) := by omega
    have hK1_nn : (0 : ℤ) ≤ ((K - 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hL1 hK1_nn
    linarith only [hlast_lt, hmul]
  obtain ⟨i, hi_gap⟩ := hmax_gap
  have hab_lt : emb ⟨i.1, by omega⟩ < emb ⟨i.1 + 1, by omega⟩ :=
    emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  have hb_le : emb ⟨i.1 + 1, by omega⟩ ≤ K - 1 := by
    have : emb ⟨i.1 + 1, by omega⟩ ≤ emb ⟨L - 1, by omega⟩ :=
      emb.monotone (Fin.mk_le_mk.mpr (by omega))
    rwa [hemb_last] at this
  have h_no_between :
      ∀ x : ℕ, emb ⟨i.1, by omega⟩ < x → x < emb ⟨i.1 + 1, by omega⟩ → x ∉ pts := by
    intro x hx1 hx2 hxpts
    have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxpts
    obtain ⟨j, hj⟩ := hmem
    have hj1 : i.1 < j.1 := emb.strictMono.lt_iff_lt.mp (hj ▸ hx1)
    have hj2 : j.1 < i.1 + 1 := emb.strictMono.lt_iff_lt.mp (hj ▸ hx2)
    omega
  obtain ⟨a, b, hab, hbK, h_no_btw, hgap_ab⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ K - 1 ∧ (∀ x, a < x → x < b → x ∉ pts) ∧
        ((K - 1 : ℕ) : ℤ) ≤ (M - 1 : ℤ) * ((b : ℤ) - a) :=
    ⟨emb ⟨i.1, by omega⟩, emb ⟨i.1 + 1, by omega⟩, hab_lt, hb_le, h_no_between, hi_gap⟩
  let s := b - a - 1
  have hM5 : (5 : ℤ) ≤ M := by exact_mod_cast hM
  have hs_ge_M : M ≤ s := by
    by_contra hs_lt; push Not at hs_lt
    have hba : (b : ℤ) - a ≤ M := by omega
    have hM4 : (M : ℤ) ^ 4 ≤ ((K - 1 : ℕ) : ℤ) := by exact_mod_cast hK_ge
    have h1 : (M - 1 : ℤ) * ((b : ℤ) - a) ≤ (M - 1 : ℤ) * M :=
      mul_le_mul_of_nonneg_left hba (by omega)
    have hM2_le : (M : ℤ) ^ 2 ≤ (M : ℤ) ^ 4 := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 2 ≤ 4)
    have hlt_M2 : (M - 1 : ℤ) * M < (M : ℤ) ^ 2 := by nlinarith only [hM5]
    linarith only [hgap_ab, hM4, h1, hM2_le, hlt_M2]
  have hs_ge : (N : ℤ) ≤ (M : ℤ) ^ 2 * (s : ℤ) := by
    have hK_ge_N : (N : ℤ) < (K : ℤ) * M := by exact_mod_cast hKM
    have hN_le : (N : ℤ) ≤ ((K - 1 : ℕ) : ℤ) * M + (M - 1) := by
      have hmul : ((K - 1 : ℕ) : ℤ) * M = (K : ℤ) * M - M := by rw [hK1_eq]; ring
      linarith only [hK_ge_N, hmul]
    have h_s1 : (b : ℤ) - a = (s : ℤ) + 1 := by omega
    rw [h_s1] at hgap_ab
    have h_est : (N : ℤ) ≤ (M : ℤ) * ((M - 1 : ℤ) * ((s : ℤ) + 1)) + (M - 1) := by
      have hm := mul_le_mul_of_nonneg_left hgap_ab (by omega : (0 : ℤ) ≤ M)
      have hcomm : (M : ℤ) * ((K - 1 : ℕ) : ℤ) = ((K - 1 : ℕ) : ℤ) * M := mul_comm _ _
      linarith only [hN_le, hm, hcomm]
    have hMs : (M : ℤ) ^ 2 ≤ (M : ℤ) * (s : ℤ) := by
      have hMs' : (M : ℤ) ≤ s := by exact_mod_cast hs_ge_M
      have hM0 : (0 : ℤ) ≤ M := by omega
      nlinarith only [hMs', hM0]
    have h_alg : (M : ℤ) * ((M - 1 : ℤ) * ((s : ℤ) + 1)) + (M - 1) =
        (M : ℤ) ^ 2 * s - ((M : ℤ) * s - (M : ℤ) ^ 2) - 1 := by ring
    linarith only [h_est, h_alg, hMs]
  have hjs : a + s < K := by omega
  refine ⟨a, s, hjs, hs_ge, fun k hk ↦ ?_⟩
  have hnot_pts : a + k + 1 ∉ pts := h_no_btw (a + k + 1) (by omega) (by omega)
  have hnot_bad : a + k ∉ bad := fun hmem ↦ hnot_pts (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a + k, hmem, rfl⟩)))
  have hnot_pos : ¬ 0 < exc (a + k) := fun hpos ↦
    hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩)
  have hge := hnogap (a + k) (by omega)
  have hni : a + k + 1 < K := by omega
  simp only [exc, hni, ↓reduceDIte] at hnot_pos
  omega

private lemma rotatable_points_hard_grid_nat {M N : ℕ} (hM : 4 < M)
    {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) (hN : M ^ 5 ≤ N)
    (hr : 2 * (M : ℤ) ^ 4 * (N : ℤ) ≤ r) :
    ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card ≤ N / M := by
  by_contra hgt; push Not at hgt
  have hKM : N < ((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card * M :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp hgt
  let S := (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))
  let R : Finset ℤ := S.image fun P ↦ ⌊P 1⌋
  have hM5 : (5 : ℤ) ≤ M := by exact_mod_cast hM
  have hM4_1 : (1 : ℤ) ≤ (M : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 M (by omega)
  have hM4_ge : (1 : ℤ) ≤ 2 * (M : ℤ) ^ 4 := by omega
  have hNr : (N : ℤ) ≤ r := by nlinarith only [hr, hM4_ge, show (0 : ℤ) ≤ N by positivity]
  have hSR : S.card = R.card := card_filter_gridPoints_eq_image_row h hNr
  have hR_KM : N < R.card * M := hSR ▸ hKM
  have hR_pts : ∀ b ∈ R, ∃ a : ℤ, 0 ≤ a ∧ a < N ∧ 0 ≤ b ∧ b < N ∧
      IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (a, b)) := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨P, hP, rfl⟩; rw [Finset.mem_filter] at hP
    rcases mem_gridPoints_iff.mp hP.1 with ⟨a, y, ha0, haN, hy0, hyN, rfl⟩
    simp only [pt_apply_one, Int.floor_intCast]
    exact ⟨a, ha0, haN, hy0, hyN, by simpa [latticePt_def] using hP.2⟩
  let r_seq := R.orderEmbOfFin (rfl : R.card = R.card)
  by_cases hgap : ∃ i : ℕ, ∃ hi : i + 1 < R.card,
      r_seq ⟨i + 1, hi⟩ - r_seq ⟨i, Nat.lt_of_succ_lt hi⟩ < M
  · rcases hgap with ⟨i, hi, hlt⟩
    obtain ⟨a₁, ha10, ha1N, _, _, hrot1⟩ :=
      hR_pts _ (Finset.orderEmbOfFin_mem R rfl ⟨i, Nat.lt_of_succ_lt hi⟩)
    obtain ⟨a₂, ha20, ha2N, _, _, hrot2⟩ :=
      hR_pts _ (Finset.orderEmbOfFin_mem R rfl ⟨i + 1, hi⟩)
    have hblt : r_seq ⟨i, Nat.lt_of_succ_lt hi⟩ < r_seq ⟨i + 1, hi⟩ :=
      r_seq.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have ha_gap : |a₂ - a₁| < N := by rw [abs_lt]; constructor <;> omega
    exact absurd (rotatable_points_hard_case_small_gap hM h hN hr ha_gap hrot1 hrot2 hblt hlt)
      (not_le.mpr hgt)
  · push Not at hgap
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
    have hR_pos : 0 < R.card := by nlinarith only [hN_pos, hR_KM]
    have hr0 : 0 ≤ r_seq ⟨0, hR_pos⟩ :=
      (hR_pts _ (Finset.orderEmbOfFin_mem R rfl ⟨0, hR_pos⟩)).choose_spec.2.2.1
    have hrK : r_seq ⟨R.card - 1, Nat.sub_lt hR_pos one_pos⟩ < N :=
      (hR_pts _ (Finset.orderEmbOfFin_mem R rfl
        ⟨R.card - 1, Nat.sub_lt hR_pos one_pos⟩)).choose_spec.2.2.2.1
    obtain ⟨j, s, hjs, hs_bound, hsteps⟩ := pigeonhole_long_constant_run hM hR_KM hN hR_pos
      hr0 hrK hgap
    let col : ℕ → ℤ := fun k ↦
      if hk : k ≤ s then (hR_pts _ (Finset.orderEmbOfFin_mem R rfl ⟨j + k, by omega⟩)).choose
      else 0
    have hcol_spec : ∀ (k : ℕ) (hk : k ≤ s), 0 ≤ col k ∧ col k < N ∧
        IsPointRotatableBy (pythagoreanAngle p q r)
          (latticePt (col k, r_seq ⟨j + k, by omega⟩)) := fun k hk ↦ by
      dsimp [col]; simp only [hk, ↓reduceDIte]
      have hs := (hR_pts _ (Finset.orderEmbOfFin_mem R rfl ⟨j + k, by omega⟩)).choose_spec
      exact ⟨hs.1, hs.2.1, hs.2.2.2.2⟩
    let u := col 1 - col 0
    have hs_pos : 0 < s := by
      have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
      nlinarith only [hN0, hs_bound]
    have hu_step : ∀ k < s, col (k + 1) - col k = u := fun k hk ↦ by
      have h0 := hcol_spec 0 (Nat.zero_le s)
      have h1 := hcol_spec 1 hs_pos
      have hk0 := hcol_spec k hk.le
      have hk1 := hcol_spec (k + 1) hk
      have huv0 := rot_row_pair_sub h h0.2.2 h1.2.2
      have huvk := rot_row_pair_sub h hk0.2.2 hk1.2.2
      have hstep0 : r_seq ⟨j + 1, by omega⟩ - r_seq ⟨j + 0, by omega⟩ = M := by
        simpa using hsteps 0 hs_pos
      have hstepk : r_seq ⟨j + (k + 1), by omega⟩ - r_seq ⟨j + k, by omega⟩ = M := by
        simpa [add_assoc] using hsteps k hk
      rw [hstep0] at huv0; rw [hstepk] at huvk
      have hdiff_pt := rot_row_pair_sub h huv0 huvk
      rw [sub_self] at hdiff_pt
      obtain ⟨m, hm⟩ := (isPointRotatableBy_pythagoreanAngle_iff h
        ((col (k + 1) - col k) - u) 0).mp hdiff_pt
      simp only [zero_mul, sub_zero] at hm
      have hdvd : r ∣ (col (k + 1) - col k) - u :=
        (Int.isCoprime_iff_gcd_eq_one.mpr h.coprime_yz).symm.dvd_of_dvd_mul_right ⟨m, hm⟩
      have h2N : (2 : ℤ) * (N : ℤ) ≤ r := by
        have h2M4 : (2 : ℤ) ≤ 2 * (M : ℤ) ^ 4 := by omega
        nlinarith only [hr, h2M4, show (0 : ℤ) ≤ N by positivity]
      have hlt : |(col (k + 1) - col k) - u| < r := by rw [abs_lt]; constructor <;> omega
      have hz := Int.eq_zero_of_abs_lt_dvd hdvd hlt
      omega
    have hcol_eq : ∀ k ≤ s, col k = col 0 + (k : ℤ) * u := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1 := hu_step k (by omega)
        have := ih (by omega)
        push_cast; linarith only [hk1, this]
    have hu_abs_bound : |u| < (M : ℤ) ^ 2 := by
      have hcs := hcol_eq s le_rfl
      have h0 := hcol_spec 0 (Nat.zero_le s)
      have hs := hcol_spec s le_rfl
      have hsu : (s : ℤ) * |u| < N := by
        rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ s), ← abs_mul,
          show (s : ℤ) * u = col s - col 0 by linarith only [hcs], abs_lt]
        constructor <;> omega
      nlinarith only [hsu, hs_bound, abs_nonneg u]
    have huv0 : IsPointRotatableBy (pythagoreanAngle p q r) (latticePt (u, M)) := by
      have h0 := hcol_spec 0 (Nat.zero_le s)
      have h1 := hcol_spec 1 hs_pos
      have hsub := rot_row_pair_sub h h0.2.2 h1.2.2
      have hstep0 : r_seq ⟨j + 1, by omega⟩ - r_seq ⟨j + 0, by omega⟩ = M := by
        simpa using hsteps 0 hs_pos
      rwa [hstep0] at hsub
    have hdvd := hyp_dvd_norm_sq_of_isPointRotatableBy h huv0
    have hge := Int.le_of_dvd (by positivity : 0 < u ^ 2 + (M : ℤ) ^ 2) hdvd
    have hlt : u ^ 2 + (M : ℤ) ^ 2 < r := by
      have hu_sq : u ^ 2 < (M : ℤ) ^ 4 := by
        have := sq_abs u; nlinarith only [this, hu_abs_bound, abs_nonneg u]
      have hM_sq : (M : ℤ) ^ 2 ≤ (M : ℤ) ^ 4 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 2 ≤ 4)
      have hN_ge : (5 : ℤ) * (M : ℤ) ^ 4 ≤ (M : ℤ) ^ 4 * (N : ℤ) := by
        have hN5 : (5 : ℤ) ≤ N := by
          have : 5 ^ 5 ≤ N := le_trans (Nat.pow_le_pow_left (by omega) 5) hN; omega
        nlinarith only [hN5, hM4_1]
      have h2N_ge : (10 : ℤ) * (M : ℤ) ^ 4 ≤ r := by
        linarith only [hr, hN_ge, show 2 * (M : ℤ) ^ 4 * (N : ℤ) =
          2 * ((M : ℤ) ^ 4 * (N : ℤ)) by ring]
      linarith only [h2N_ge, hu_sq, hM_sq, hM4_1]
    omega

/-- **Sublinear rotatable-point bound (`lem.rotatable-points-hard`) on `gridPoints N`**:
for `M > 4`, `N ≥ M^5`, and `r ≥ 2 M^4 N`, at most `N / M` points in `gridPoints N` are
rotatable by `pythagoreanAngle p q r` (requiring no divisibility `M ∣ N`). -/
theorem rotatable_points_hard_grid (M N : ℕ) (hM : 4 < M)
    {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r)
    (hN : M ^ 5 ≤ N) (hr : 2 * (M : ℤ) ^ 4 * (N : ℤ) ≤ r) :
    (((gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card : ℝ) ≤
      (N : ℝ) / (M : ℝ) := by
  have hnat := rotatable_points_hard_grid_nat hM h hN hr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < M)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp hnat

/-- **Sublinear rotatable-point bound (`lem.rotatable-points-hard`)**: for `M > 4`, `N ≥ M^5`,
and `r ≥ 2 M^4 N`, at most `N / M` non-origin points in `gridNonOriginPoints N` are rotatable by
`pythagoreanAngle p q r`. -/
theorem rotatable_points_hard (M N : ℕ) (hM : 4 < M)
    {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r)
    (hN : M ^ 5 ≤ N) (hr : 2 * (M : ℤ) ^ 4 * (N : ℤ) ≤ r) :
    (((gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r))).card : ℝ) ≤
      (N : ℝ) / (M : ℝ) := by
  have hsub : (gridNonOriginPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) ⊆
      (gridPoints N).filter (IsPointRotatableBy (pythagoreanAngle p q r)) := by
    rw [gridNonOriginPoints_def]
    exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
    (rotatable_points_hard_grid M N hM h hN hr)

end Papers.arxiv_2308_13107
