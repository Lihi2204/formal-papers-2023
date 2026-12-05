module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.SmallCasesTwoThree

import PaperLib.Geometry.Polygon.Quadrilateral

/-!
# Classification of `n = 4` Convex Quadrilateral Energy Maximizers

Formalization of Proposition `\label{n=4}` and its supporting unit-edge quadrilateral diagonal
characterizations from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of points on
non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies* (`arXiv:2306.10488`).
All results are proved under standard Lean axioms.

## Main declarations

* Unit-edge convex quadrilateral diagonal identities and rigidity:
  - `Papers.«arxiv-2306.10488».planar_convex_four_diag_sq_sum`,
    `Papers.«arxiv-2306.10488».planar_convex_four_diag_sq_eq_two_iff`,
    `Papers.«arxiv-2306.10488».planar_convex_four_diag_sq_endpoint_iff`,
    `Papers.«arxiv-2306.10488».space_convex_four_diag_sq_sum`,
    `Papers.«arxiv-2306.10488».space_convex_four_diag_sq_eq_two_iff`,
    `Papers.«arxiv-2306.10488».space_convex_four_diag_sq_endpoint_iff`.
* Complete `n = 4` classification across `α < 2`, `α = 2`, and `2 < α`:
  - `Papers.«arxiv-2306.10488».powerEnergyWithBot_four_le_of_lt_two`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_four_eq_regular_iff_of_lt_two`,
    `Papers.«arxiv-2306.10488».powerEnergy_four_two_eq_eight`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_four_two_eq`,
    `Papers.«arxiv-2306.10488».powerEnergy_four_le_of_two_lt`,
    `Papers.«arxiv-2306.10488».powerEnergy_four_eq_doubleArc_iff_of_two_lt`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_four_le_of_two_lt`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_four_eq_doubleArc_iff_of_two_lt`.
  - Planar counterparts `powerEnergyWithBot_planar_four_*`, `powerEnergy_planar_four_*`.

## Source correspondence

* Section 4.2 (`Cheng-Wang_4.tex`, lines 579–625): Proposition `\label{n=4}`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Real RealInnerProductSpace

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Unit-Edge Convex Quadrilateral Characterization -/

section QuadrilateralCharacterization

private lemma finRotate_iterate_val_four {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h, Fin.coe_finRotate_pow]

private lemma rotate_iterate_apply_four {P : Type*} {n : ℕ} (s : ℕ) (poly : Polygon P n)
    (i : Fin n) :
    (Polygon.rotate^[s] poly) i = poly ((finRotate n)^[s] i) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, Function.iterate_succ_apply]

private lemma unit_rhombus_midpoint_of_injective {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hinj : Function.Injective poly) (hu : IsUnitEdges poly) :
    midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
  have hu' := isUnitEdges_iff.mp hu
  have h01 : ‖poly 1 - poly 0‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; simpa [Polygon.edgeLength_def] using hu' 0
  have h12 : ‖poly 1 - poly 2‖ = 1 := by
    rw [← dist_eq_norm]; simpa [Polygon.edgeLength_def] using hu' 1
  have h32 : ‖poly 3 - poly 2‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; simpa [Polygon.edgeLength_def] using hu' 2
  have h30 : ‖poly 3 - poly 0‖ = 1 := by
    rw [← dist_eq_norm]; simpa [Polygon.edgeLength_def] using hu' 3
  set m := midpoint ℝ (poly 0) (poly 2)
  set d := poly 2 - poly 0
  have hd_sq_pos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    have hnorm_pos : 0 < ‖d‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (by decide : (2 : Fin 4) ≠ 0))))
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm_pos
  have horth_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x - poly 0‖ = 1 → ‖x - poly 2‖ = 1 →
      ⟪x - m, d⟫ = 0 ∧ ‖x - m‖ ^ 2 = 1 - (1 / 4 : ℝ) * ‖d‖ ^ 2 := fun x hx0 hx2 ↦ by
    have hxm0 : x - poly 0 = (x - m) + (1 / 2 : ℝ) • d := by
      simp only [m, d, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add, smul_sub]; module
    have hxm2 : x - poly 2 = (x - m) - (1 / 2 : ℝ) • d := by
      simp only [m, d, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add, smul_sub]; module
    have hsq0 : ‖(x - m) + (1 / 2 : ℝ) • d‖ ^ 2 = 1 := by rw [← hxm0, hx0, one_pow]
    have hsq2 : ‖(x - m) - (1 / 2 : ℝ) • d‖ ^ 2 = 1 := by rw [← hxm2, hx2, one_pow]
    rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsq0
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsq2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h1_orth, h1_sq⟩ := horth_eq (poly 1) h01 h12
  obtain ⟨h3_orth, h3_sq⟩ := horth_eq (poly 3) h30 h32
  set v₁ := poly 1 - m
  set v₃ := poly 3 - m
  have hcol : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, d⟫ = 0 →
      (d 0 ^ 2 + d 1 ^ 2) * v 0 = (v 0 * d 1 - v 1 * d 0) * d 1 ∧
      (d 0 ^ 2 + d 1 ^ 2) * v 1 = -(v 0 * d 1 - v 1 * d 0) * d 0 ∧
      (v 0 * d 1 - v 1 * d 0) ^ 2 = (d 0 ^ 2 + d 1 ^ 2) * ‖v‖ ^ 2 := fun v hv ↦ by
    have hdot : v 0 * d 0 + v 1 * d 1 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hv
      simpa [mul_comm] using hv
    refine ⟨by linear_combination d 0 * hdot, by linear_combination d 1 * hdot, ?_⟩
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linear_combination -(v 0 * d 0 + v 1 * d 1) * hdot
  obtain ⟨h10, h11, h1s⟩ := hcol v₁ h1_orth
  obtain ⟨h30', h31', h3s⟩ := hcol v₃ h3_orth
  have heq_sq : (v₁ 0 * d 1 - v₁ 1 * d 0) ^ 2 = (v₃ 0 * d 1 - v₃ 1 * d 0) ^ 2 := by
    rw [h1s, h3s, h1_sq, h3_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq_sq with hpos | hneg
  · exfalso
    have hv0 : v₁ 0 = v₃ 0 := mul_left_cancel₀ hd_sq_pos.ne' (by rw [h10, h30', hpos])
    have hv1 : v₁ 1 = v₃ 1 := mul_left_cancel₀ hd_sq_pos.ne' (by rw [h11, h31', hpos])
    have hv_eq : poly 1 - m = poly 3 - m := by
      ext j; fin_cases j
      · exact hv0
      · exact hv1
    exact hinj.ne (by decide : (1 : Fin 4) ≠ 3) (sub_left_inj.mp hv_eq)
  · have hv0 : v₁ 0 + v₃ 0 = 0 :=
      mul_left_cancel₀ hd_sq_pos.ne' (by rw [mul_add, mul_zero, h10, h30', hneg]; ring)
    have hv1 : v₁ 1 + v₃ 1 = 0 :=
      mul_left_cancel₀ hd_sq_pos.ne' (by rw [mul_add, mul_zero, h11, h31', hneg]; ring)
    have hv_neg : (poly 1 - m) + (poly 3 - m) = 0 := by
      ext j; fin_cases j
      · exact hv0
      · exact hv1
    have hsum : poly 1 + poly 3 = (2 : ℝ) • m := by linear_combination (norm := module) hv_neg
    rw [midpoint_eq_smul_add, invOf_eq_inv, hsum, smul_smul]; norm_num

private lemma unit_collinear_convex_four_midpoint {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsCollinearConvex poly) (hu : IsUnitEdges poly) :
    midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
  rw [isCollinearConvex_iff] at hc
  obtain ⟨c, u, a, L, hu_norm, hL_lt, hline, hinc, hdec⟩ := hc
  have hu' := isUnitEdges_iff.mp hu
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let t : ℕ → ℝ := fun s ↦ ⟪poly ((finRotate 4)^[s] a) - c, u⟫
  have hpoly_eq : ∀ s : ℕ, poly ((finRotate 4)^[s] a) = c + t s • u := fun s ↦ by
    obtain ⟨r, hr⟩ := hline ((finRotate 4)^[s] a)
    have htr : t s = r := by
      simp only [t, hr, add_sub_cancel_left, inner_smul_left, starRingEnd_apply, star_trivial,
        huu, mul_one]
    rw [htr, hr]
  have hstep_abs : ∀ s : ℕ, |t (s + 1) - t s| = 1 := fun s ↦ by
    have h1 := hu' ((finRotate 4)^[s] a)
    rw [Polygon.edgeLength_def, ← Function.iterate_succ_apply' (finRotate 4) s a,
      hpoly_eq s, hpoly_eq (s + 1), dist_comm, dist_eq_norm] at h1
    rw [show (c + t (s + 1) • u) - (c + t s • u) = (t (s + 1) - t s) • u by rw [sub_smul]; abel,
      norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have hstep_inc : ∀ s : ℕ, s < L → t (s + 1) - t s = 1 := fun s hs ↦ by
    have := hstep_abs s; rwa [abs_of_nonneg (sub_nonneg.mpr (hinc s (s + 1) (Nat.le_succ s) hs))]
      at this
  have hstep_dec : ∀ s : ℕ, L ≤ s → s < 4 → t (s + 1) - t s = -1 := fun s hs1 hs2 ↦ by
    have := hstep_abs s
    rw [abs_of_nonpos (sub_nonpos.mpr (hdec s (s + 1) hs1 (Nat.le_succ s) hs2))] at this; linarith
  have ht4 : t 4 = t 0 := by
    have hrot4 : (finRotate 4)^[4] a = a :=
      Fin.ext (by rw [finRotate_iterate_val_four]; simp [Nat.mod_eq_of_lt a.isLt])
    simp [t, hrot4]
  have hL2 : L = 2 := by
    rcases (by omega : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3) with rfl | rfl | rfl | rfl
    · linarith [hstep_dec 0 (by omega) (by omega), hstep_dec 1 (by omega) (by omega),
        hstep_dec 2 (by omega) (by omega), hstep_dec 3 (by omega) (by omega), ht4]
    · linarith [hstep_inc 0 (by omega), hstep_dec 1 (by omega) (by omega),
        hstep_dec 2 (by omega) (by omega), hstep_dec 3 (by omega) (by omega), ht4]
    · rfl
    · linarith [hstep_inc 0 (by omega), hstep_inc 1 (by omega),
        hstep_inc 2 (by omega), hstep_dec 3 (by omega) (by omega), ht4]
  subst hL2
  have h1 : t 1 = t 0 + 1 := by linarith [hstep_inc 0 (by omega)]
  have h2 : t 2 = t 0 + 2 := by linarith [hstep_inc 1 (by omega), h1]
  have h3 : t 3 = t 0 + 1 := by linarith [hstep_dec 2 (by omega) (by omega), h2]
  have hmid_a : midpoint ℝ (poly a) (poly ((finRotate 4)^[2] a)) =
      midpoint ℝ (poly ((finRotate 4)^[1] a)) (poly ((finRotate 4)^[3] a)) := by
    have hp0 := hpoly_eq 0; simp only [Function.iterate_zero_apply] at hp0
    rw [hp0, hpoly_eq 1, hpoly_eq 2, hpoly_eq 3, h1, h2, h3, midpoint_eq_smul_add,
      midpoint_eq_smul_add, invOf_eq_inv]
    module
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  rcases ha_cases with rfl | rfl | rfl | rfl
  · rw [show (finRotate 4)^[2] (0 : Fin 4) = 2 by decide,
      show (finRotate 4)^[1] (0 : Fin 4) = 1 by decide,
      show (finRotate 4)^[3] (0 : Fin 4) = 3 by decide] at hmid_a
    exact hmid_a
  · rw [show (finRotate 4)^[2] (1 : Fin 4) = 3 by decide,
      show (finRotate 4)^[1] (1 : Fin 4) = 2 by decide,
      show (finRotate 4)^[3] (1 : Fin 4) = 0 by decide] at hmid_a
    exact (midpoint_comm _ _).trans hmid_a.symm
  · rw [show (finRotate 4)^[2] (2 : Fin 4) = 0 by decide,
      show (finRotate 4)^[1] (2 : Fin 4) = 3 by decide,
      show (finRotate 4)^[3] (2 : Fin 4) = 1 by decide] at hmid_a
    exact (midpoint_comm _ _).trans (hmid_a.trans (midpoint_comm _ _))
  · rw [show (finRotate 4)^[2] (3 : Fin 4) = 1 by decide,
      show (finRotate 4)^[1] (3 : Fin 4) = 0 by decide,
      show (finRotate 4)^[3] (3 : Fin 4) = 2 by decide] at hmid_a
    exact hmid_a.symm.trans (midpoint_comm _ _)

/-- Every planar convex `4`-gon with unit edges satisfies the parallelogram diagonal identity
`dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4`. -/
theorem planar_convex_four_diag_sq_sum {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4 := by
  have hmid : midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
    rw [isPlanarConvexPolygon_iff] at hc
    rcases hc with ⟨_, hinj, _⟩ | hcol
    · exact unit_rhombus_midpoint_of_injective hinj hu
    · exact unit_collinear_convex_four_midpoint hcol hu
  have heuler := (Polygon.sum_edgeLength_sq_four_eq_diag_sq_iff poly).mpr hmid
  have hsum : (∑ i : Fin 4, poly.edgeLength i ^ 2) = 4 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [isUnitEdges_iff.mp hu i, one_pow],
      Finset.sum_const, Finset.card_fin]; norm_num
  linarith

/-- Every convex `4`-gon in `ℝ³` with unit edges satisfies the parallelogram diagonal identity
`dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4`. -/
theorem space_convex_four_diag_sq_sum {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4 := by
  rw [isConvexSpacePolygon_iff] at hc
  obtain ⟨ι, q, hι, hqc, rfl⟩ := hc
  have hqu : IsUnitEdges q := isUnitEdges_iff.mpr fun i ↦ by
    simpa [Polygon.edgeLength_def, hι.dist_eq] using isUnitEdges_iff.mp hu i
  simpa [hι.dist_eq] using planar_convex_four_diag_sq_sum hqc hqu

private lemma dist_unitRegular_four_diag_sq :
    dist (Polygon.unitRegular 4 0 0 0) (Polygon.unitRegular 4 0 0 2) ^ 2 = 2 ∧
      dist (Polygon.unitRegular 4 0 0 1) (Polygon.unitRegular 4 0 0 3) ^ 2 = 2 := by
  have hstep : ∀ i : Fin 4,
      dist (Polygon.unitRegular 4 0 0 i)
        (Polygon.unitRegular 4 0 0 ((finRotate 4)^[2] i)) ^ 2 = 2 := fun i ↦ by
    rw [Polygon.dist_unitRegular_step (by omega : 2 ≤ 4) 0 0 2 i,
      show ((2 : ℕ) : ℝ) * Real.pi / (4 : ℕ) = Real.pi / 2 by norm_num; ring,
      show Real.pi / (4 : ℕ) = Real.pi / 4 by norm_num, Real.sin_pi_div_two, abs_one,
      Real.sin_pi_div_four, one_div, inv_div, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  exact ⟨hstep 0, hstep 1⟩

private lemma unit_four_diag_sq_eq_two_iff_isCongruentToRegular {d : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) 4} (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4) :
    dist (poly 0) (poly 2) ^ 2 = 2 ↔ IsCongruentToRegular poly := by
  rw [isCongruentToRegular_iff]
  constructor
  · intro hd2
    have hframe : ∀ {m : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin m)) 4),
        IsUnitEdges p → dist (p 0) (p 2) ^ 2 = 2 → dist (p 1) (p 3) ^ 2 = 2 →
        ‖p 1 - p 0‖ = 1 ∧ ‖p 3 - p 0‖ = 1 ∧ ⟪p 1 - p 0, p 3 - p 0⟫ = 0 ∧
          p 2 - p 0 = (p 1 - p 0) + (p 3 - p 0) := fun {m} p hpu hp02 hp13 ↦ by
      have hpu' := isUnitEdges_iff.mp hpu
      have hsum : (∑ i : Fin 4, p.edgeLength i ^ 2) = 4 := by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hpu' i, one_pow], Finset.sum_const,
          Finset.card_fin]; norm_num
      have hmid := (Polygon.sum_edgeLength_sq_four_eq_diag_sq_iff p).mp (by linarith)
      have hp2 : p 2 - p 0 = (p 1 - p 0) + (p 3 - p 0) := by
        rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv] at hmid
        have h2 := congrArg ((2 : ℝ) • ·) hmid
        simp only [smul_smul] at h2; norm_num at h2; linear_combination (norm := module) h2
      have h01 : ‖p 1 - p 0‖ = 1 := by
        rw [← dist_eq_norm, dist_comm]; simpa [Polygon.edgeLength_def] using hpu' 0
      have h30 : ‖p 3 - p 0‖ = 1 := by
        rw [← dist_eq_norm]; simpa [Polygon.edgeLength_def] using hpu' 3
      have hin : ⟪p 1 - p 0, p 3 - p 0⟫ = 0 := by
        have hsq : ‖(p 1 - p 0) + (p 3 - p 0)‖ ^ 2 = 2 := by
          rw [← hp2, ← dist_eq_norm, dist_comm, hp02]
        rw [norm_add_sq_real, h01, h30] at hsq; linarith
      exact ⟨h01, h30, hin, hp2⟩
    let q := Polygon.unitRegular 4 0 0
    have hqu : IsUnitEdges q :=
      isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega : 2 ≤ 4) 0 0)
    obtain ⟨hu₀, hu₁, hu01, hq2⟩ :=
      hframe q hqu dist_unitRegular_four_diag_sq.1 dist_unitRegular_four_diag_sq.2
    obtain ⟨he₀, he₁, he01, hp2⟩ := hframe poly hu hd2 (by linarith)
    let τ := frameAffineMap (q 0) (q 1 - q 0) (q 3 - q 0)
      (poly 0) (poly 1 - poly 0) (poly 3 - poly 0)
    have hu00 : ⟪q 1 - q 0, q 1 - q 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
    have hu11 : ⟪q 3 - q 0, q 3 - q 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
    have hu10 : ⟪q 3 - q 0, q 1 - q 0⟫ = 0 := by rw [real_inner_comm]; exact hu01
    refine ⟨τ, isometry_frameAffineMap hu₀ hu₁ hu01 he₀ he₁ he01, Polygon.ext fun i ↦ ?_⟩
    fin_cases i
    · simp [τ, q, frameAffineMap_apply]
    · simp only [Fin.mk_one, Fin.isValue, Polygon.map_apply]
      rw [frameAffineMap_apply, hu00, hu01, one_smul, zero_smul, add_zero]; abel
    · simp only [Fin.reduceFinMk, Fin.isValue, Polygon.map_apply]
      rw [frameAffineMap_apply, hq2, inner_add_left, inner_add_left, hu00, hu10, hu01, hu11,
        add_zero, zero_add, one_smul, one_smul, ← hp2]; abel
    · simp only [Fin.reduceFinMk, Fin.isValue, Polygon.map_apply]
      rw [frameAffineMap_apply, hu10, hu11, zero_smul, one_smul, zero_add]; abel
  · rintro ⟨τ, hτ, rfl⟩
    simpa [hτ.dist_eq] using dist_unitRegular_four_diag_sq.1

private lemma unit_four_diag_sq_eq_four_imp_doubleArc {d : ℕ} (hd : 2 ≤ d)
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) 4} (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4)
    (h02 : dist (poly 0) (poly 2) ^ 2 = 4) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      Isometry τ ∧ poly = (doubleStraightArc 2).map τ := by
  have hu' := isUnitEdges_iff.mp hu
  have h13 : poly 1 = poly 3 := dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  set e₀ := poly 1 - poly 0
  set w := poly 2 - poly 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; simpa [Polygon.edgeLength_def] using hu' 0
  have hw : ‖w‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; simpa [Polygon.edgeLength_def] using hu' 1
  have hsum : ‖e₀ + w‖ ^ 2 = 4 := by
    rw [show e₀ + w = poly 2 - poly 0 by simp only [e₀, w]; abel, ← dist_eq_norm, dist_comm, h02]
  have hweq : w = e₀ := by
    have hdiff : ‖e₀ - w‖ ^ 2 = 0 := by
      have h1 := norm_add_sq_real e₀ w; have h2 := norm_sub_sq_real e₀ w
      rw [he₀, hw] at h1 h2; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm
  obtain ⟨e₁, he₁, he01⟩ := exists_unit_orth hd e₀
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let τ := frameAffineMap 0 (b 0) (b 1) (poly 0) e₀ e₁
  have hb00 : ⟪b 0, b 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  refine ⟨τ, isometry_frameAffineMap (b.orthonormal.1 0) (b.orthonormal.1 1)
    (b.orthonormal.2 (by decide)) he₀ he₁ he01, Polygon.ext fun i ↦ ?_⟩
  fin_cases i
  · simp [τ, frameAffineMap_apply, doubleStraightArc_apply]
  · simp only [Fin.mk_one, Fin.isValue, Polygon.map_apply]
    have h1 : doubleStraightArc 2 1 = (1 : ℝ) • b 0 := by simp [b, doubleStraightArc_apply]
    rw [h1, frameAffineMap_apply]; simp [hb01, e₀]
  · simp only [Fin.reduceFinMk, Fin.isValue, Polygon.map_apply]
    have h2 : doubleStraightArc 2 2 = (2 : ℝ) • b 0 := by simp [b, doubleStraightArc_apply]
    rw [h2, frameAffineMap_apply]
    simp only [sub_zero, inner_smul_left, starRingEnd_apply, star_trivial, hb00, hb01, mul_one,
      mul_zero, zero_smul, add_zero]
    have h21 : poly 2 - poly 1 = e₀ := hweq
    have h10 : poly 1 - poly 0 = e₀ := rfl
    linear_combination (norm := module) h21 + h10
  · simp only [Fin.reduceFinMk, Fin.isValue, Polygon.map_apply]
    have h3 : doubleStraightArc 2 3 = (1 : ℝ) • b 0 := by simp [b, doubleStraightArc_apply]
    rw [h3, frameAffineMap_apply]; simp [hb01, ← h13, e₀]

private lemma unit_four_diag_sq_endpoint_iff_isCongruentToDoubleArc {d : ℕ} (hd : 2 ≤ d)
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) 4} (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4) :
    (dist (poly 0) (poly 2) ^ 2 = 0 ∨ dist (poly 0) (poly 2) ^ 2 = 4) ↔
      IsCongruentToDoubleArc (m := 2) poly := by
  rw [isCongruentToDoubleArc_iff]
  constructor
  · rintro (h0 | h4)
    · have hu_rot : IsUnitEdges poly.rotate := isUnitEdges_iff.mpr fun i ↦ by
        rw [Polygon.edgeLength_rotate]; exact isUnitEdges_iff.mp hu (finRotate 4 i)
      have hdiag_rot : dist (poly.rotate 0) (poly.rotate 2) ^ 2 +
          dist (poly.rotate 1) (poly.rotate 3) ^ 2 = 4 := by
        simp only [Polygon.rotate_apply]
        rw [show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
          show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide,
          dist_comm (poly 2) (poly 0)]
        linarith
      have h02_rot : dist (poly.rotate 0) (poly.rotate 2) ^ 2 = 4 := by
        simp only [Polygon.rotate_apply]
        rw [show finRotate 4 0 = 1 by decide, show finRotate 4 2 = 3 by decide]; linarith
      obtain ⟨τ, hτ, hmap⟩ := unit_four_diag_sq_eq_four_imp_doubleArc hd hu_rot hdiag_rot h02_rot
      exact ⟨τ, 1, hτ, by simpa using hmap⟩
    · obtain ⟨τ, hτ, hmap⟩ := unit_four_diag_sq_eq_four_imp_doubleArc hd hu hdiag h4
      exact ⟨τ, 0, hτ, hmap⟩
  · rintro ⟨τ, s, hτ, hrot⟩
    have hdist_arc : dist (doubleStraightArc 2 0) (doubleStraightArc 2 2) = 2 ∧
        dist (doubleStraightArc 2 1) (doubleStraightArc 2 3) = 0 := by
      refine ⟨?_, by rw [doubleStraightArc_apply, doubleStraightArc_apply]; simp⟩
      rw [doubleStraightArc_apply, doubleStraightArc_apply, dist_comm, dist_eq_norm]
      simp [norm_smul]
    have hidx : ∀ i j : Fin 4,
        dist (poly ((finRotate 4)^[s] i)) (poly ((finRotate 4)^[s] j)) =
          dist (doubleStraightArc 2 i) (doubleStraightArc 2 j) := fun i j ↦ by
      have hi : poly ((finRotate 4)^[s] i) = τ (doubleStraightArc 2 i) := by
        rw [← rotate_iterate_apply_four]; simpa using congrArg (fun p : Polygon _ 4 ↦ p i) hrot
      have hj : poly ((finRotate 4)^[s] j) = τ (doubleStraightArc 2 j) := by
        rw [← rotate_iterate_apply_four]; simpa using congrArg (fun p : Polygon _ 4 ↦ p j) hrot
      rw [hi, hj, hτ.dist_eq]
    have hmod : s % 4 < 4 := Nat.mod_lt s (by omega)
    have hval : ∀ i : Fin 4, ((finRotate 4)^[s] i : ℕ) = (i.val + s % 4) % 4 := fun i ↦ by
      rw [finRotate_iterate_val_four, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
    rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h
    · right
      have hd02 := hidx 0 2
      rw [show (finRotate 4)^[s] 0 = 0 from Fin.ext (by rw [hval, h]; decide),
        show (finRotate 4)^[s] 2 = 2 from Fin.ext (by rw [hval, h]; decide), hdist_arc.1] at hd02
      rw [hd02]; norm_num
    · left
      have hd31 := hidx 3 1
      rw [show (finRotate 4)^[s] 3 = 0 from Fin.ext (by rw [hval, h]; decide),
        show (finRotate 4)^[s] 1 = 2 from Fin.ext (by rw [hval, h]; decide),
        dist_comm (doubleStraightArc 2 3), hdist_arc.2] at hd31
      rw [hd31]; norm_num
    · right
      have hd20 := hidx 2 0
      rw [show (finRotate 4)^[s] 2 = 0 from Fin.ext (by rw [hval, h]; decide),
        show (finRotate 4)^[s] 0 = 2 from Fin.ext (by rw [hval, h]; decide),
        dist_comm (doubleStraightArc 2 2), hdist_arc.1] at hd20
      rw [hd20]; norm_num
    · left
      have hd13 := hidx 1 3
      rw [show (finRotate 4)^[s] 1 = 0 from Fin.ext (by rw [hval, h]; decide),
        show (finRotate 4)^[s] 3 = 2 from Fin.ext (by rw [hval, h]; decide), hdist_arc.2] at hd13
      rw [hd13]; norm_num

/-- A planar convex unit-edge `4`-gon is congruent to the unit square iff its diagonal squared is
`2`. -/
theorem planar_convex_four_diag_sq_eq_two_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    dist (poly 0) (poly 2) ^ 2 = 2 ↔ IsCongruentToRegular poly :=
  unit_four_diag_sq_eq_two_iff_isCongruentToRegular hu (planar_convex_four_diag_sq_sum hc hu)

/-- A convex unit-edge `4`-gon in `ℝ³` is congruent to the unit square iff its diagonal squared is
`2`. -/
theorem space_convex_four_diag_sq_eq_two_iff {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    dist (poly 0) (poly 2) ^ 2 = 2 ↔ IsCongruentToRegular poly :=
  unit_four_diag_sq_eq_two_iff_isCongruentToRegular hu (space_convex_four_diag_sq_sum hc hu)

/-- A planar convex unit-edge `4`-gon is congruent to the double straight arc iff its diagonal
squared is `0` or `4`. -/
theorem planar_convex_four_diag_sq_endpoint_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    (dist (poly 0) (poly 2) ^ 2 = 0 ∨ dist (poly 0) (poly 2) ^ 2 = 4) ↔
      IsCongruentToDoubleArc (m := 2) poly :=
  unit_four_diag_sq_endpoint_iff_isCongruentToDoubleArc le_rfl hu
    (planar_convex_four_diag_sq_sum hc hu)

/-- A convex unit-edge `4`-gon in `ℝ³` is congruent to the double straight arc iff its diagonal
squared is `0` or `4`. -/
theorem space_convex_four_diag_sq_endpoint_iff {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    (dist (poly 0) (poly 2) ^ 2 = 0 ∨ dist (poly 0) (poly 2) ^ 2 = 4) ↔
      IsCongruentToDoubleArc (m := 2) poly :=
  unit_four_diag_sq_endpoint_iff_isCongruentToDoubleArc (by omega) hu
    (space_convex_four_diag_sq_sum hc hu)

end QuadrilateralCharacterization

/-! ### Section 2: Classification of Maximizers for `n = 4` -/

section FourGonClassification

private lemma powerEnergy_four_eq_of_unitEdges {P : Type*} [PseudoMetricSpace P]
    (α : ℝ) {poly : Polygon P 4} (hu : IsUnitEdges poly) :
    powerEnergy α poly =
      4 * powerKernel α 1 + powerKernel α (dist (poly 0) (poly 2)) +
        powerKernel α (dist (poly 1) (poly 3)) := by
  have hu' := isUnitEdges_iff.mp hu
  rw [powerEnergy_def, pairEnergy_def, Fin.sum_univ_four]
  rw [show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide,
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  have h01 : dist (poly 0) (poly 1) = 1 := by simpa [Polygon.edgeLength_def] using hu' 0
  have h12 : dist (poly 1) (poly 2) = 1 := by simpa [Polygon.edgeLength_def] using hu' 1
  have h23 : dist (poly 2) (poly 3) = 1 := by simpa [Polygon.edgeLength_def] using hu' 2
  have h03 : dist (poly 0) (poly 3) = 1 := by
    rw [dist_comm]; simpa [Polygon.edgeLength_def] using hu' 3
  rw [h01, h12, h23, h03]; ring

private lemma powerEnergyWithBot_four_eq_of_unitEdges {P : Type*} [PseudoMetricSpace P]
    (α : ℝ) {poly : Polygon P 4} (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly =
      ((4 * powerKernel α 1 : ℝ) : WithBot ℝ) +
        Polygon.evalIoiWithBot (powerKernel α) (dist (poly 0) (poly 2)) +
        Polygon.evalIoiWithBot (powerKernel α) (dist (poly 1) (poly 3)) := by
  have hu' := isUnitEdges_iff.mp hu
  rw [powerEnergyWithBot_def, pairEnergyWithBot_def, Fin.sum_univ_four]
  rw [show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide,
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  have h01 : dist (poly 0) (poly 1) = 1 := by simpa [Polygon.edgeLength_def] using hu' 0
  have h12 : dist (poly 1) (poly 2) = 1 := by simpa [Polygon.edgeLength_def] using hu' 1
  have h23 : dist (poly 2) (poly 3) = 1 := by simpa [Polygon.edgeLength_def] using hu' 2
  have h03 : dist (poly 0) (poly 3) = 1 := by
    rw [dist_comm]; simpa [Polygon.edgeLength_def] using hu' 3
  rw [h01, h12, h23, h03, Polygon.evalIoiWithBot_of_pos _ zero_lt_one]
  have h4 : ((4 * powerKernel α 1 : ℝ) : WithBot ℝ) =
      (powerKernel α 1 : WithBot ℝ) + (powerKernel α 1 : WithBot ℝ) +
        (powerKernel α 1 : WithBot ℝ) + (powerKernel α 1 : WithBot ℝ) := by
    simp only [← WithBot.coe_add, WithBot.coe_inj]; ring
  rw [h4]; ac_rfl

private lemma powerEnergyWithBot_unitRegular_four (α : ℝ) :
    powerEnergyWithBot α (Polygon.unitRegular 4 0 0) =
      ((4 * powerKernel α 1 + 2 * powerKernel α (Real.sqrt 2) : ℝ) : WithBot ℝ) := by
  have hu : IsUnitEdges (Polygon.unitRegular 4 0 0) :=
    isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega : 2 ≤ 4) 0 0)
  have hd02 : dist (Polygon.unitRegular 4 0 0 0) (Polygon.unitRegular 4 0 0 2) = Real.sqrt 2 :=
    (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp
      (by rw [dist_unitRegular_four_diag_sq.1, Real.sq_sqrt zero_le_two])
  have hd13 : dist (Polygon.unitRegular 4 0 0 1) (Polygon.unitRegular 4 0 0 3) = Real.sqrt 2 :=
    (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp
      (by rw [dist_unitRegular_four_diag_sq.2, Real.sq_sqrt zero_le_two])
  rw [powerEnergyWithBot_four_eq_of_unitEdges α hu, hd02, hd13,
    Polygon.evalIoiWithBot_of_pos _ (Real.sqrt_pos.mpr two_pos),
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj]
  ring

private lemma powerEnergy_doubleStraightArc_two {α : ℝ} (hα : 0 < α) :
    powerEnergy α (doubleStraightArc 2) =
      4 * powerKernel α 1 + powerKernel (α / 2) 4 + powerKernel (α / 2) 0 := by
  have hu : IsUnitEdges (doubleStraightArc 2) :=
    isUnitEdges_iff.mpr (edgeLength_doubleStraightArc (m := 2) (by omega))
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hd02 : dist (doubleStraightArc 2 0) (doubleStraightArc 2 2) = Real.sqrt 4 := by
    rw [doubleStraightArc_apply, doubleStraightArc_apply, dist_comm, dist_eq_norm, hrt4]
    simp [norm_smul]
  have hd13 : dist (doubleStraightArc 2 1) (doubleStraightArc 2 3) = Real.sqrt 0 := by
    rw [doubleStraightArc_apply, doubleStraightArc_apply]; simp
  rw [powerEnergy_four_eq_of_unitEdges α hu, hd02, hd13,
    powerKernel_sqrt_of_pos_alpha hα (by norm_num : (0 : ℝ) ≤ 4),
    powerKernel_sqrt_of_pos_alpha hα le_rfl]

private lemma four_lt_two_core {P : Type*} [PseudoMetricSpace P] {α : ℝ} (hα : α < 2)
    {poly : Polygon P 4} (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4) :
    powerEnergyWithBot α poly ≤
        ((4 * powerKernel α 1 + 2 * powerKernel α (Real.sqrt 2) : ℝ) : WithBot ℝ) ∧
      (powerEnergyWithBot α poly =
        ((4 * powerKernel α 1 + 2 * powerKernel α (Real.sqrt 2) : ℝ) : WithBot ℝ) ↔
        dist (poly 0) (poly 2) ^ 2 = 2) := by
  set d₁ := dist (poly 0) (poly 2)
  set d₂ := dist (poly 1) (poly 3)
  have hd₁_nn : 0 ≤ d₁ := dist_nonneg
  have hd₂_nn : 0 ≤ d₂ := dist_nonneg
  have hsum2 : (∑ i : Fin 2, (![d₁ ^ 2, d₂ ^ 2] : Fin 2 → ℝ) i) /
      ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by
    rw [Fin.sum_univ_two, Finset.card_fin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]; linarith
  have heq_iff_two : (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      (![d₁ ^ 2, d₂ ^ 2] : Fin 2 → ℝ) i = (![d₁ ^ 2, d₂ ^ 2] : Fin 2 → ℝ) j) ↔ d₁ ^ 2 = 2 := by
    constructor
    · intro hall
      have h01 := hall 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01; linarith
    · intro h2 i _ j _; fin_cases i <;> fin_cases j <;> simp <;> linarith
  rcases lt_or_ge 0 α with hα_pos | hα_nonpos
  · rw [powerEnergyWithBot_eq_coe_of_pos_alpha hα_pos, WithBot.coe_le_coe, WithBot.coe_inj,
      powerEnergy_four_eq_of_unitEdges α hu]
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        (![d₁ ^ 2, d₂ ^ 2] : Fin 2 → ℝ) i ∈ Set.Ici (0 : ℝ) := fun i _ ↦ by
      fin_cases i <;> simp [sq_nonneg]
    have hj := jensen_concaveOn_eq_iff (Finset.univ_nonempty (α := Fin 2))
      (strictConcaveOn_powerKernel_Ici (α := α / 2) (by linarith) (by linarith)) hmem
    rw [hsum2, Fin.sum_univ_two, Finset.card_fin] at hj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hj
    have hk1 : powerKernel α d₁ = powerKernel (α / 2) (d₁ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hd₁_nn]
      exact powerKernel_sqrt_of_pos_alpha hα_pos (sq_nonneg _)
    have hk2 : powerKernel α d₂ = powerKernel (α / 2) (d₂ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hd₂_nn]
      exact powerKernel_sqrt_of_pos_alpha hα_pos (sq_nonneg _)
    rw [hk1, hk2, powerKernel_sqrt_of_pos_alpha hα_pos zero_le_two]
    refine ⟨by linarith [hj.1], ?_⟩
    have hlin : (4 * powerKernel α 1 + powerKernel (α / 2) (d₁ ^ 2) +
        powerKernel (α / 2) (d₂ ^ 2) = 4 * powerKernel α 1 + 2 * powerKernel (α / 2) 2) ↔
        (powerKernel (α / 2) (d₁ ^ 2) + powerKernel (α / 2) (d₂ ^ 2)) / 2 =
          powerKernel (α / 2) 2 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact hlin.trans (hj.2.trans heq_iff_two)
  · rw [powerEnergyWithBot_four_eq_of_unitEdges α hu]
    by_cases hpos : 0 < d₁ ∧ 0 < d₂
    · rw [Polygon.evalIoiWithBot_of_pos _ hpos.1, Polygon.evalIoiWithBot_of_pos _ hpos.2,
        ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_inj]
      have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
          (![d₁ ^ 2, d₂ ^ 2] : Fin 2 → ℝ) i ∈ Set.Ioi (0 : ℝ) := fun i _ ↦ by
        fin_cases i
        · exact sq_pos_of_pos hpos.1
        · exact sq_pos_of_pos hpos.2
      have hj := jensen_concaveOn_eq_iff (Finset.univ_nonempty (α := Fin 2))
        (strictConcaveOn_powerKernel (α := α / 2) (by linarith)) hmem
      rw [hsum2, Fin.sum_univ_two, Finset.card_fin] at hj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hj
      set c : ℝ := if α = 0 then (1 / 2 : ℝ) else 1
      have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
      have hk1 : powerKernel α d₁ = c * powerKernel (α / 2) (d₁ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hd₁_nn]
        exact powerKernel_sqrt_eq α (sq_pos_of_pos hpos.1)
      have hk2 : powerKernel α d₂ = c * powerKernel (α / 2) (d₂ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hd₂_nn]
        exact powerKernel_sqrt_eq α (sq_pos_of_pos hpos.2)
      rw [hk1, hk2, powerKernel_sqrt_eq α two_pos]
      refine ⟨by nlinarith [hj.1, hc_pos], ?_⟩
      have hlin : (4 * powerKernel α 1 + c * powerKernel (α / 2) (d₁ ^ 2) +
          c * powerKernel (α / 2) (d₂ ^ 2) =
            4 * powerKernel α 1 + 2 * (c * powerKernel (α / 2) 2)) ↔
          (powerKernel (α / 2) (d₁ ^ 2) + powerKernel (α / 2) (d₂ ^ 2)) / 2 =
            powerKernel (α / 2) 2 := by
        refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩
        have hmul : c * ((powerKernel (α / 2) (d₁ ^ 2) + powerKernel (α / 2) (d₂ ^ 2)) / 2 -
            powerKernel (α / 2) 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left hc_pos.ne']
      exact hlin.trans (hj.2.trans heq_iff_two)
    · have hzero : d₁ = 0 ∨ d₂ = 0 := by
        rcases not_and_or.mp hpos with h1 | h2
        · exact Or.inl (le_antisymm (le_of_not_gt h1) hd₁_nn)
        · exact Or.inr (le_antisymm (le_of_not_gt h2) hd₂_nn)
      have hnbdd := not_bddBelow_powerKernel_Ioi_of_nonpos hα_nonpos
      have hbot : ((4 * powerKernel α 1 : ℝ) : WithBot ℝ) +
          Polygon.evalIoiWithBot (powerKernel α) d₁ +
          Polygon.evalIoiWithBot (powerKernel α) d₂ = ⊥ := by
        rcases hzero with h1 | h2
        · rw [h1, Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow _ le_rfl hnbdd,
            WithBot.add_bot, WithBot.bot_add]
        · rw [h2, Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow _ le_rfl hnbdd, WithBot.add_bot]
      rw [hbot]
      refine ⟨bot_le, ⟨fun h ↦ absurd h WithBot.bot_ne_coe, fun h2 ↦ ?_⟩⟩
      rcases hzero with h1 | h2'
      · rw [h1] at h2; norm_num at h2
      · rw [h2'] at hdiag; linarith

private lemma four_two_core {P : Type*} [PseudoMetricSpace P] {poly : Polygon P 4}
    (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4) :
    powerEnergy 2 poly = 8 := by
  rw [powerEnergy_four_eq_of_unitEdges 2 hu, powerKernel_pos 2 two_pos, powerKernel_pos 2 two_pos,
    powerKernel_pos 2 two_pos, Real.rpow_two, Real.rpow_two, Real.rpow_two]
  linarith

private lemma four_gt_two_core {P : Type*} [PseudoMetricSpace P] {α : ℝ} (hα : 2 < α)
    {poly : Polygon P 4} (hu : IsUnitEdges poly)
    (hdiag : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 = 4) :
    powerEnergy α poly ≤ powerEnergy α (doubleStraightArc 2) ∧
      (powerEnergy α poly = powerEnergy α (doubleStraightArc 2) ↔
        dist (poly 0) (poly 2) ^ 2 = 0 ∨ dist (poly 0) (poly 2) ^ 2 = 4) := by
  have hα_pos : 0 < α := by linarith
  set d₁ := dist (poly 0) (poly 2)
  set d₂ := dist (poly 1) (poly 3)
  have hd₁_nn : 0 ≤ d₁ := dist_nonneg
  have hd₂_nn : 0 ≤ d₂ := dist_nonneg
  rw [powerEnergy_four_eq_of_unitEdges α hu, powerEnergy_doubleStraightArc_two hα_pos]
  have hk1 : powerKernel α d₁ = powerKernel (α / 2) (d₁ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hd₁_nn]
    exact powerKernel_sqrt_of_pos_alpha hα_pos (sq_nonneg _)
  have hk2 : powerKernel α d₂ = powerKernel (α / 2) (d₂ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hd₂_nn]
    exact powerKernel_sqrt_of_pos_alpha hα_pos (sq_nonneg _)
  rw [hk1, hk2]
  have hsc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 4) (powerKernel (α / 2)) :=
    (strictConvexOn_powerKernel_Ici (by linarith)).subset (fun _ hx ↦ hx.1) (convex_Icc 0 4)
  let x : Fin 2 → ℝ := ![d₁ ^ 2, d₂ ^ 2]
  let y : Fin 2 → ℝ := ![4, 0]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), x i ∈ Set.Icc (0 : ℝ) 4 := fun i _ ↦ by
    fin_cases i
    · refine ⟨sq_nonneg _, ?_⟩
      simp only [x, Fin.zero_eta, Matrix.cons_val_zero]
      nlinarith [sq_nonneg d₂]
    · refine ⟨sq_nonneg _, ?_⟩
      simp only [x, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg d₁]
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin 2)), y i ∈ Set.Icc (0 : ℝ) 4 := fun i _ ↦ by
    fin_cases i <;> simp [y]
  have hsum : ∑ i : Fin 2, x i = ∑ i : Fin 2, y i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [x, y]; linarith
  have hy_end : ((Finset.univ : Finset (Fin 2)).filter fun i ↦ 0 < y i ∧ y i < 4).card ≤ 1 := by
    have hempty : ((Finset.univ : Finset (Fin 2)).filter fun i ↦ 0 < y i ∧ y i < 4) = ∅ := by
      ext i; fin_cases i <;> simp [y]
    simp [hempty]
  have hle := karamata_convexOn_sum_le Finset.univ hsc.convexOn hx hy hsum hy_end
  have heq := karamata_convexOn_sum_eq_iff Finset.univ hsc hx hy hsum hy_end
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle heq
  have hx0 : x 0 = d₁ ^ 2 := rfl
  have hx1 : x 1 = d₂ ^ 2 := rfl
  have hy0 : y 0 = 4 := rfl
  have hy1 : y 1 = 0 := rfl
  rw [hx0, hx1, hy0, hy1] at hle heq
  refine ⟨by linarith, ?_⟩
  have hlin : (4 * powerKernel α 1 + powerKernel (α / 2) (d₁ ^ 2) + powerKernel (α / 2) (d₂ ^ 2) =
      4 * powerKernel α 1 + powerKernel (α / 2) 4 + powerKernel (α / 2) 0) ↔
      powerKernel (α / 2) (d₁ ^ 2) + powerKernel (α / 2) (d₂ ^ 2) =
        powerKernel (α / 2) 4 + powerKernel (α / 2) 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine hlin.trans (heq.trans ?_)
  constructor
  · intro hcard
    by_contra hne
    push Not at hne
    have h0_lt : 0 < d₁ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne.1)
    have h4_lt : d₁ ^ 2 < 4 := lt_of_le_of_ne (by nlinarith [sq_nonneg d₂]) hne.2
    have hfull :
        ((Finset.univ : Finset (Fin 2)).filter fun i ↦ 0 < x i ∧ x i < 4) = Finset.univ := by
      ext i; fin_cases i
      · simp [x]; constructor <;> linarith
      · simp [x]; constructor <;> linarith
    rw [hfull, Finset.card_fin] at hcard; omega
  · rintro (h0 | h4)
    · have hempty : ((Finset.univ : Finset (Fin 2)).filter fun i ↦ 0 < x i ∧ x i < 4) = ∅ := by
        ext i; fin_cases i
        · simp [x, h0]
        · simp only [x, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          intro h; linarith [h.2]
      rw [hempty]; simp
    · have hempty : ((Finset.univ : Finset (Fin 2)).filter fun i ↦ 0 < x i ∧ x i < 4) = ∅ := by
        ext i; fin_cases i
        · simp [x, h4]
        · simp only [x, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          intro h; linarith [h.1]
      rw [hempty]; simp

/-- For `α < 2`, every unit-edge convex `4`-gon in `ℝ³` has power energy at most that of the unit
square `unitRegularSpace 4`. -/
theorem powerEnergyWithBot_four_le_of_lt_two {α : ℝ} (hα : α < 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace 4) := by
  rw [unitRegularSpace_def, powerEnergyWithBot_map_isometry isometry_stdEmbed23,
    powerEnergyWithBot_unitRegular_four]
  exact (four_lt_two_core hα hu (space_convex_four_diag_sq_sum hc hu)).1

/-- For `α < 2`, a unit-edge convex `4`-gon in `ℝ³` attains the energy of the unit square if and
only if it is congruent to the unit square. -/
theorem powerEnergyWithBot_four_eq_regular_iff_of_lt_two {α : ℝ} (hα : α < 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (unitRegularSpace 4) ↔
      IsCongruentToRegular poly := by
  rw [unitRegularSpace_def, powerEnergyWithBot_map_isometry isometry_stdEmbed23,
    powerEnergyWithBot_unitRegular_four]
  exact (four_lt_two_core hα hu (space_convex_four_diag_sq_sum hc hu)).2.trans
    (space_convex_four_diag_sq_eq_two_iff hc hu)

/-- For `α = 2`, every unit-edge convex `4`-gon in `ℝ³` has constant quadratic power energy `8`. -/
theorem powerEnergy_four_two_eq_eight {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy 2 poly = 8 :=
  four_two_core hu (space_convex_four_diag_sq_sum hc hu)

/-- For `α = 2`, every unit-edge convex `4`-gon in `ℝ³` has guarded power energy `(8 : ℝ)`. -/
theorem powerEnergyWithBot_four_two_eq {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot 2 poly = ((8 : ℝ) : WithBot ℝ) := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha two_pos, powerEnergy_four_two_eq_eight hc hu]

/-- For `2 < α`, every unit-edge convex `4`-gon in `ℝ³` has power energy at most that of the
double straight arc `doubleStraightArcSpace 2`. -/
theorem powerEnergy_four_le_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy α poly ≤ powerEnergy α (doubleStraightArcSpace 2) := by
  rw [doubleStraightArcSpace_def, powerEnergy_map_isometry isometry_stdEmbed23]
  exact (four_gt_two_core hα hu (space_convex_four_diag_sq_sum hc hu)).1

/-- For `2 < α`, a unit-edge convex `4`-gon in `ℝ³` attains the energy of the double straight arc
if and only if it is congruent to the double straight arc. -/
theorem powerEnergy_four_eq_doubleArc_iff_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy α poly = powerEnergy α (doubleStraightArcSpace 2) ↔
      IsCongruentToDoubleArc (m := 2) poly := by
  rw [doubleStraightArcSpace_def, powerEnergy_map_isometry isometry_stdEmbed23]
  exact (four_gt_two_core hα hu (space_convex_four_diag_sq_sum hc hu)).2.trans
    (space_convex_four_diag_sq_endpoint_iff hc hu)

/-- Guarded `WithBot ℝ` upper bound for `2 < α` on unit-edge convex `4`-gons in `ℝ³`. -/
theorem powerEnergyWithBot_four_le_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (doubleStraightArcSpace 2) := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith),
    powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith), WithBot.coe_le_coe]
  exact powerEnergy_four_le_of_two_lt hα hc hu

/-- Guarded `WithBot ℝ` maximizer characterization for `2 < α` on unit-edge convex `4`-gons in
`ℝ³`. -/
theorem powerEnergyWithBot_four_eq_doubleArc_iff_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hc : IsConvexSpacePolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (doubleStraightArcSpace 2) ↔
      IsCongruentToDoubleArc (m := 2) poly := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith),
    powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith), WithBot.coe_inj]
  exact powerEnergy_four_eq_doubleArc_iff_of_two_lt hα hc hu

/-- Planar version of the `α < 2` upper bound on unit-edge convex `4`-gons in `ℝ²`. -/
theorem powerEnergyWithBot_planar_four_le_of_lt_two {α : ℝ} (hα : α < 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (Polygon.unitRegular 4 0 0) := by
  rw [powerEnergyWithBot_unitRegular_four]
  exact (four_lt_two_core hα hu (planar_convex_four_diag_sq_sum hc hu)).1

/-- Planar version of the `α < 2` maximizer characterization on unit-edge convex `4`-gons in
`ℝ²`. -/
theorem powerEnergyWithBot_planar_four_eq_regular_iff_of_lt_two {α : ℝ} (hα : α < 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (Polygon.unitRegular 4 0 0) ↔
      IsCongruentToRegular poly := by
  rw [powerEnergyWithBot_unitRegular_four]
  exact (four_lt_two_core hα hu (planar_convex_four_diag_sq_sum hc hu)).2.trans
    (planar_convex_four_diag_sq_eq_two_iff hc hu)

/-- Planar version of the constant quadratic energy `8` on unit-edge convex `4`-gons in `ℝ²`. -/
theorem powerEnergy_planar_four_two_eq_eight {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy 2 poly = 8 :=
  four_two_core hu (planar_convex_four_diag_sq_sum hc hu)

/-- Planar guarded version of the constant quadratic energy `(8 : ℝ)` on unit-edge convex `4`-gons
in `ℝ²`. -/
theorem powerEnergyWithBot_planar_four_two_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot 2 poly = ((8 : ℝ) : WithBot ℝ) := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha two_pos, powerEnergy_planar_four_two_eq_eight hc hu]

/-- Planar version of the `2 < α` upper bound on unit-edge convex `4`-gons in `ℝ²`. -/
theorem powerEnergy_planar_four_le_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy α poly ≤ powerEnergy α (doubleStraightArc 2) :=
  (four_gt_two_core hα hu (planar_convex_four_diag_sq_sum hc hu)).1

/-- Planar version of the `2 < α` maximizer characterization on unit-edge convex `4`-gons in
`ℝ²`. -/
theorem powerEnergy_planar_four_eq_doubleArc_iff_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergy α poly = powerEnergy α (doubleStraightArc 2) ↔
      IsCongruentToDoubleArc (m := 2) poly :=
  (four_gt_two_core hα hu (planar_convex_four_diag_sq_sum hc hu)).2.trans
    (planar_convex_four_diag_sq_endpoint_iff hc hu)

/-- Planar guarded `WithBot ℝ` upper bound for `2 < α` on unit-edge convex `4`-gons in `ℝ²`. -/
theorem powerEnergyWithBot_planar_four_le_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (doubleStraightArc 2) := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith),
    powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith), WithBot.coe_le_coe]
  exact powerEnergy_planar_four_le_of_two_lt hα hc hu

/-- Planar guarded `WithBot ℝ` maximizer characterization for `2 < α` on unit-edge convex `4`-gons
in `ℝ²`. -/
theorem powerEnergyWithBot_planar_four_eq_doubleArc_iff_of_two_lt {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hc : IsPlanarConvexPolygon poly) (hu : IsUnitEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (doubleStraightArc 2) ↔
      IsCongruentToDoubleArc (m := 2) poly := by
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith),
    powerEnergyWithBot_eq_coe_of_pos_alpha (by linarith), WithBot.coe_inj]
  exact powerEnergy_planar_four_eq_doubleArc_iff_of_two_lt hα hc hu

end FourGonClassification

end Papers.arxiv_2306_10488
