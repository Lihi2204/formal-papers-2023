module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Dual Cylinder Volume Identity and Repaired Lemma 2.3 (`arXiv:2310.06943`)

This module establishes:

1. **Rotation-isometry volume equality** (`paper.tex:338-349`):
   `volume_cylinder_inter_ball_eq_dual` proves `vol(B³_r(0) ∩ C) = vol(B³_r(0) ∩ C*)` whenever
   the axis of `C` meets the `(x, y)`-plane transversely at `A` and is perpendicular to `OA`.
2. **Fubini slice representation** (`paper.tex:338`):
   `ballRatio3_eq_integral_dual` expresses `ballRatio3 P.union r` as the weighted average
   `(3 / 2) * ∫ u in 0..1, (1 - u^2) * ballRatio2 P̃.union (r * √(1 - u^2))`.
3. **Repaired Lemma 2.3** (`paper.tex:331-336`):
   `dual_density_bounds`, `hasDensity3_of_hasDensity2`, and `upperDensity3_ge_of_wide_annuli`.

## Main declarations

* `Papers.arxiv_2310_06943.volume_cylinder_inter_ball_eq_dual`
* `Papers.arxiv_2310_06943.ballRatio3_eq_integral_dual`
* `Papers.arxiv_2310_06943.dual_density_bounds`
* `Papers.arxiv_2310_06943.hasDensity3_of_hasDensity2`
* `Papers.arxiv_2310_06943.upperDensity3_ge_of_wide_annuli`
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-! ### Section 1: Rotation/Reflection Isometry Volume Equality -/

private noncomputable def householderMap (v : R3) : R3 →ₗ[ℝ] R3 where
  toFun x := x - ((2 * inner ℝ x v) / ‖v‖ ^ 2) • v
  map_add' x y := by
    rw [inner_add_left]
    rw [show (2 * (inner ℝ x v + inner ℝ y v)) / ‖v‖ ^ 2 =
        (2 * inner ℝ x v) / ‖v‖ ^ 2 + (2 * inner ℝ y v) / ‖v‖ ^ 2 by ring, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_left, conj_trivial]
    rw [show (2 * (c * inner ℝ x v)) / ‖v‖ ^ 2 = c * ((2 * inner ℝ x v) / ‖v‖ ^ 2) by ring,
      mul_smul, smul_sub]

private lemma householderMap_invol (v : R3) (hv : v ≠ 0) (x : R3) :
    householderMap v (householderMap v x) = x := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  change (x - ((2 * inner ℝ x v) / ‖v‖ ^ 2) • v) -
    ((2 * inner ℝ (x - ((2 * inner ℝ x v) / ‖v‖ ^ 2) • v) v) / ‖v‖ ^ 2) • v = x
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  rw [show (2 * (inner ℝ x v - (2 * inner ℝ x v) / ‖v‖ ^ 2 * ‖v‖ ^ 2)) / ‖v‖ ^ 2 =
      -((2 * inner ℝ x v) / ‖v‖ ^ 2) by field_simp [hv2]; ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderMap_norm (v : R3) (hv : v ≠ 0) (x : R3) :
    ‖householderMap v x‖ = ‖x‖ := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  set c : ℝ := (2 * inner ℝ x v) / ‖v‖ ^ 2
  have hsq : ‖householderMap v x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - c • v‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    have hc : c ^ 2 * ‖v‖ ^ 2 = 2 * (c * inner ℝ x v) := by simp only [c]; field_simp [hv2]
    linarith
  nlinarith only [hsq, norm_nonneg (householderMap v x), norm_nonneg x]

private noncomputable def householderEquiv (v : R3) (hv : v ≠ 0) : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (householderMap v) (householderMap v)
    (LinearMap.ext (householderMap_invol v hv)) (LinearMap.ext (householderMap_invol v hv))
  norm_map' := householderMap_norm v hv

private lemma exists_isometry_axis_to_vertical (ℓ : Line3) (A : R2) (hA : AxisPerpOA ℓ A) :
    ∃ T : R3 ≃ₗᵢ[ℝ] R3, T '' ℓ.carrier = (verticalLine A).carrier := by
  set u : R3 := ‖ℓ.dir‖⁻¹ • ℓ.dir
  set e3 : R3 := mkR3 0 0 1
  have hdir_pos : 0 < ‖ℓ.dir‖ := norm_pos_iff.mpr ℓ.dir_ne_zero
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdir_pos.le), inv_mul_cancel₀ hdir_pos.ne']
  have he3_norm : ‖e3‖ = 1 := by
    have hsq : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_mkR3]; norm_num
    nlinarith [norm_nonneg e3]
  have hu_perp : inner ℝ (embedXY A) u = 0 := by rw [inner_smul_right, hA.inner_eq_zero, mul_zero]
  have he3_perp : inner ℝ (embedXY A) e3 = 0 := by rw [inner_R3]; simp [e3]
  have hcarrier : ∀ p : R3, p ∈ ℓ.carrier ↔ ∃ s : ℝ, p = embedXY A + s • u := by
    obtain ⟨t0, ht0⟩ := (ℓ.mem_carrier_iff _).mp ((axisIntersectsXYAt_iff ℓ A).mp hA.intersects).1
    intro p; rw [ℓ.mem_carrier_iff]; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - t0) * ‖ℓ.dir‖, ?_⟩
      rw [ht0, smul_smul, show (t - t0) * ‖ℓ.dir‖ * ‖ℓ.dir‖⁻¹ = t - t0 by
        field_simp [hdir_pos.ne'], sub_smul]; abel
    · rintro ⟨s, rfl⟩
      exact ⟨t0 + s * ‖ℓ.dir‖⁻¹, by rw [ht0, add_smul, smul_smul, mul_comm s ‖ℓ.dir‖⁻¹]; abel⟩
  have hT_carrier : ∀ T : R3 ≃ₗᵢ[ℝ] R3, T (embedXY A) = embedXY A → T u = e3 →
      T '' ℓ.carrier = (verticalLine A).carrier := fun T hTA hTu => by
    ext q; simp only [Set.mem_image]
    rw [Line3.mem_carrier_iff, verticalLine_base, verticalLine_dir]; constructor
    · rintro ⟨p, hp, rfl⟩; obtain ⟨s, rfl⟩ := (hcarrier p).mp hp
      exact ⟨s, by rw [map_add, map_smul, hTA, hTu]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨embedXY A + s • u, (hcarrier _).mpr ⟨s, rfl⟩, by rw [map_add, map_smul, hTA, hTu]⟩
  by_cases hue : u = e3
  · exact ⟨LinearIsometryEquiv.refl ℝ R3, hT_carrier _ rfl hue⟩
  · set v : R3 := u - e3; have hv : v ≠ 0 := sub_ne_zero.mpr hue
    refine ⟨householderEquiv v hv, hT_carrier (householderEquiv v hv) ?_ ?_⟩
    · change embedXY A - ((2 * inner ℝ (embedXY A) v) / ‖v‖ ^ 2) • v = embedXY A
      rw [inner_sub_right, hu_perp, he3_perp, sub_self, mul_zero, zero_div, zero_smul, sub_zero]
    · change u - ((2 * inner ℝ u v) / ‖v‖ ^ 2) • v = e3
      have hv_sq : ‖v‖ ^ 2 = 2 * (1 - inner ℝ u e3) := by
        rw [norm_sub_sq_real, hu_norm, he3_norm]; ring
      have huv : inner ℝ u v = 1 - inner ℝ u e3 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_norm]; ring
      rw [show (2 * inner ℝ u v) / ‖v‖ ^ 2 = 1 by
          rw [div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), one_mul, hv_sq, huv],
        one_smul]; simp only [v]; abel

private lemma volume_cylinder_inter_ball_eq_dual_ennreal (C : Cylinder) (A : R2)
    (hA : AxisPerpOA C.axis A) (r : ℝ) :
    volume (Metric.ball (0 : R3) r ∩ C.carrier) =
      volume (Metric.ball (0 : R3) r ∩ (dualCylinder C A).carrier) := by
  obtain ⟨T, hT⟩ := exists_isometry_axis_to_vertical C.axis A hA
  have hpre : T ⁻¹' (Metric.ball (0 : R3) r ∩ (dualCylinder C A).carrier) =
      Metric.ball (0 : R3) r ∩ C.carrier := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map, Cylinder.mem_carrier_iff_exists, dualCylinder_axis,
      dualCylinder_radius]
    constructor
    · rintro ⟨hx, q, hq, hdist⟩
      rw [← hT] at hq; obtain ⟨p, hp, rfl⟩ := hq; rw [T.dist_map] at hdist
      exact ⟨hx, p, hp, hdist⟩
    · rintro ⟨hx, p, hp, hdist⟩
      exact ⟨hx, T p, by rw [← hT]; exact ⟨p, hp, rfl⟩, by rwa [T.dist_map]⟩
  rw [← hpre]
  exact T.measurePreserving.measure_preimage
    (measurableSet_ball.inter (dualCylinder C A).measurableSet_carrier).nullMeasurableSet

/-- Rotation-isometry volume equality (`paper.tex:338-349`): for a cylinder `C` whose axis meets
the `(x, y)`-plane transversely at `A` perpendicularly to `OA`, the intersection with `B³_r(0)` has
the same 3D Lebesgue measure as that of its dual vertical cylinder `C*`. -/
theorem volume_cylinder_inter_ball_eq_dual (C : Cylinder) (A : R2) (hA : AxisPerpOA C.axis A)
    (r : ℝ) :
    volume.real (Metric.ball (0 : R3) r ∩ C.carrier) =
      volume.real (Metric.ball (0 : R3) r ∩ (dualCylinder C A).carrier) := by
  simp only [Measure.real, volume_cylinder_inter_ball_eq_dual_ennreal C A hA r]

/-! ### Section 2: Fubini Slice Representation -/

private noncomputable def r3EquivProd : R3 ≃ᵐ ℝ × R2 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma measurePreserving_r3EquivProd : MeasurePreserving r3EquivProd volume volume :=
  (((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private lemma r3EquivProd_symm_apply (z : ℝ) (y : R2) :
    r3EquivProd.symm (z, y) = mkR3 (y 0) (y 1) z := by
  ext i; fin_cases i
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) z (fun j : Fin 2 => y j) 0 =
      mkR3 (y 0) (y 1) z 0
    rw [mkR3_apply_zero, Fin.insertNth_apply_below (by decide)]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) z (fun j : Fin 2 => y j) 1 =
      mkR3 (y 0) (y 1) z 1
    rw [mkR3_apply_one, Fin.insertNth_apply_below (by decide)]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (2 : Fin 3) z (fun j : Fin 2 => y j) 2 =
      mkR3 (y 0) (y 1) z 2
    rw [mkR3_apply_two, Fin.insertNth_apply_same]

private lemma projXY_mkR3 (x y z : ℝ) : projXY (mkR3 x y z) = mkR2 x y := by
  ext i; fin_cases i <;> simp

private lemma dualCylinder_union_mem_iff (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) (x : R3) :
    x ∈ (⋃ i : ℕ, (dualCylinder (P.cyl i) (A i)).carrier) ↔
      projXY x ∈ (dualCirclePacking P A (fun i => (hA i).intersects)).union := by
  rw [CirclePacking.union_def]
  simp only [Set.mem_iUnion, dualCylinder_mem_carrier_iff, Metric.mem_ball,
    dualCirclePacking_center, dualCirclePacking_radius, P.radius_eq]

private lemma pairwise_disjoint_dualCylinder (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) :
    Pairwise fun i j =>
      Disjoint (dualCylinder (P.cyl i) (A i)).carrier (dualCylinder (P.cyl j) (A j)).carrier := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  rw [dualCylinder_mem_carrier_iff, P.radius_eq i] at hxi
  rw [dualCylinder_mem_carrier_iff, P.radius_eq j] at hxj
  exact Set.disjoint_left.mp
    ((dualCirclePacking P A (fun k => (hA k).intersects)).pairwise_disjoint hij)
    (by rw [Metric.mem_ball, dualCirclePacking_center, dualCirclePacking_radius]; exact hxi)
    (by rw [Metric.mem_ball, dualCirclePacking_center, dualCirclePacking_radius]; exact hxj)

private lemma ballRatio2_monotone_numerator (S : Set R2) :
    Monotone (fun s : ℝ => volume.real (Metric.ball (0 : R2) s ∩ S)) := fun _ _ hle =>
  measureReal_mono (Set.inter_subset_inter_left S (Metric.ball_subset_ball hle))
    ((measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top).ne

/-- Interval integrability of the weighted 2D slice density integrand
`u ↦ (1 - u ^ 2) * ballRatio2 S (r * √(1 - u ^ 2))` on any subinterval `[a, b] ⊆ [-1, 1]`. -/
lemma ballRatio2_integrand_intervalIntegrable (S : Set R2) (r a b : ℝ)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable
      (fun u : ℝ => (1 - u ^ 2) * ballRatio2 S (r * Real.sqrt (1 - u ^ 2))) volume a b := by
  have hmeas_ratio : Measurable (fun s : ℝ => ballRatio2 S s) := by
    have hfun : (fun s : ℝ => ballRatio2 S s) = fun s : ℝ =>
        volume.real (Metric.ball (0 : R2) s ∩ S) / volume.real (Metric.ball (0 : R2) s) :=
      funext fun s => ballRatio2_def S s
    rw [hfun]
    exact (ballRatio2_monotone_numerator S).measurable.div
      (by simpa only [Set.inter_univ] using (ballRatio2_monotone_numerator Set.univ).measurable)
  have hmeas : Measurable
      (fun u : ℝ => (1 - u ^ 2) * ballRatio2 S (r * Real.sqrt (1 - u ^ 2))) :=
    (by fun_prop : Measurable (fun u : ℝ => 1 - u ^ 2)).mul (hmeas_ratio.comp
      (by fun_prop : Continuous (fun u : ℝ => r * Real.sqrt (1 - u ^ 2))).measurable)
  apply IntervalIntegrable.mono_fun' (g := fun _ : ℝ => (1 : ℝ)) intervalIntegrable_const
    hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [Set.uIoc_of_le hab] at hu
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ha, hb]
  rw [Real.norm_of_nonneg (mul_nonneg h1 (ballRatio2_nonneg S _))]
  exact (mul_le_mul_of_nonneg_left (ballRatio2_le_one S _) h1).trans (by nlinarith [sq_nonneg u])

/-- Fubini slice representation (`paper.tex:338`): for any cylinder packing whose axes meet the
`(x, y)`-plane transversely at `A i` perpendicularly to `O A_i`, the 3D ball density ratio at
radius `r > 0` equals the weighted integral of the 2D dual circle packing density ratios. -/
theorem ballRatio3_eq_integral_dual (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) {r : ℝ} (hr : 0 < r) :
    ballRatio3 P.union r =
      (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u ^ 2) * ballRatio2 (dualCirclePacking P A (fun i => (hA i).intersects)).union
          (r * Real.sqrt (1 - u ^ 2)) := by
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  set Ustar : Set R3 := ⋃ i : ℕ, (dualCylinder (P.cyl i) (A i)).carrier
  have hvol_eq : volume (Metric.ball (0 : R3) r ∩ P.union) =
      volume (Metric.ball (0 : R3) r ∩ Ustar) := by
    rw [show Metric.ball (0 : R3) r ∩ P.union =
          ⋃ i : ℕ, (Metric.ball (0 : R3) r ∩ (P.cyl i).carrier) by
        rw [CylinderPacking.union_def, Set.inter_iUnion],
      show Metric.ball (0 : R3) r ∩ Ustar =
          ⋃ i : ℕ, (Metric.ball (0 : R3) r ∩ (dualCylinder (P.cyl i) (A i)).carrier) by
        simp only [Ustar, Set.inter_iUnion],
      measure_iUnion (fun i j hij => (P.pairwise_disjoint hij).mono Set.inter_subset_right
          Set.inter_subset_right)
        (fun i => measurableSet_ball.inter (P.cyl i).measurableSet_carrier),
      measure_iUnion (fun i j hij =>
          (pairwise_disjoint_dualCylinder P A hA hij).mono Set.inter_subset_right
            Set.inter_subset_right)
        (fun i => measurableSet_ball.inter (dualCylinder (P.cyl i) (A i)).measurableSet_carrier)]
    congr 1; ext i; exact volume_cylinder_inter_ball_eq_dual_ennreal (P.cyl i) (A i) (hA i) r
  have hpre_meas : MeasurableSet (r3EquivProd.symm ⁻¹' (Metric.ball (0 : R3) r ∩ Ustar)) :=
    r3EquivProd.symm.measurable (measurableSet_ball.inter (MeasurableSet.iUnion fun i =>
      (dualCylinder (P.cyl i) (A i)).measurableSet_carrier))
  have hslice : ∀ z : ℝ,
      Prod.mk z ⁻¹' (r3EquivProd.symm ⁻¹' (Metric.ball (0 : R3) r ∩ Ustar)) =
        if |z| < r then Metric.ball (0 : R2) (Real.sqrt (r ^ 2 - z ^ 2)) ∩ P2.union else ∅ := by
    intro z; ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, r3EquivProd_symm_apply]
    rw [Metric.mem_ball, dist_zero_right, dualCylinder_union_mem_iff P A hA, projXY_mkR3, mkR2_eta]
    split_ifs with hz
    · rw [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      have hpos : 0 < r ^ 2 - z ^ 2 := by
        have hsq : z ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact hz); linarith
      constructor
      · rintro ⟨hnorm, hy⟩
        have hlt : ‖mkR3 (y 0) (y 1) z‖ ^ 2 < r ^ 2 := by
          nlinarith [norm_nonneg (mkR3 (y 0) (y 1) z), hr]
        rw [norm_sq_mkR3, ← norm_sq_R2] at hlt
        exact ⟨by rw [← Real.sqrt_sq (norm_nonneg y)]
                  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith), hy⟩
      · rintro ⟨hnorm, hy⟩
        have hlt : ‖y‖ ^ 2 < Real.sqrt (r ^ 2 - z ^ 2) ^ 2 := by
          nlinarith [norm_nonneg y, Real.sqrt_nonneg (r ^ 2 - z ^ 2)]
        rw [Real.sq_sqrt hpos.le] at hlt
        have hsq3 : ‖mkR3 (y 0) (y 1) z‖ ^ 2 < r ^ 2 := by rw [norm_sq_mkR3, ← norm_sq_R2]; linarith
        exact ⟨by nlinarith [norm_nonneg (mkR3 (y 0) (y 1) z), hr], hy⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnorm, _⟩; push Not at hz
      have hsq : r ^ 2 ≤ z ^ 2 := by nlinarith [sq_abs z, hr]
      have hsq3 : ‖mkR3 (y 0) (y 1) z‖ ^ 2 < r ^ 2 := by
        nlinarith [norm_nonneg (mkR3 (y 0) (y 1) z), hr]
      rw [norm_sq_mkR3] at hsq3; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hreal_eq : volume.real (Metric.ball (0 : R3) r ∩ P.union) =
      ∫ z : ℝ, volume.real
        (if |z| < r then Metric.ball (0 : R2) (Real.sqrt (r ^ 2 - z ^ 2)) ∩ P2.union else ∅) := by
    have hprod : volume (Metric.ball (0 : R3) r ∩ Ustar) =
        ∫⁻ z : ℝ, volume
          (Prod.mk z ⁻¹' (r3EquivProd.symm ⁻¹' (Metric.ball (0 : R3) r ∩ Ustar))) := by
      rw [(measurePreserving_r3EquivProd.symm.measure_preimage_equiv _).symm,
        Measure.volume_eq_prod, Measure.prod_apply hpre_meas]
    rw [Measure.real, hvol_eq, hprod]
    have hfin : ∀ᵐ z : ℝ ∂volume,
        volume (Prod.mk z ⁻¹' (r3EquivProd.symm ⁻¹' (Metric.ball (0 : R3) r ∩ Ustar))) < ⊤ :=
      Eventually.of_forall fun z => by
        rw [hslice z]; split_ifs
        · exact (measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top
        · simp
    rw [← MeasureTheory.integral_toReal
      (measurable_measure_prodMk_left hpre_meas).aemeasurable hfin]
    congr 1; ext z; rw [hslice z, Measure.real]
  have hint_eq : (∫ z : ℝ, volume.real
      (if |z| < r then Metric.ball (0 : R2) (Real.sqrt (r ^ 2 - z ^ 2)) ∩ P2.union else ∅)) =
      ∫ z in (-r)..r,
        Real.pi * (r ^ 2 - z ^ 2) * ballRatio2 P2.union (Real.sqrt (r ^ 2 - z ^ 2)) := by
    have hset : (∫ z : ℝ, volume.real
        (if |z| < r then Metric.ball (0 : R2) (Real.sqrt (r ^ 2 - z ^ 2)) ∩ P2.union else ∅)) =
        ∫ z in Set.Ioo (-r) r,
          volume.real (Metric.ball (0 : R2) (Real.sqrt (r ^ 2 - z ^ 2)) ∩ P2.union) := by
      rw [← integral_indicator measurableSet_Ioo]; congr 1; ext z
      by_cases hz : |z| < r
      · simp [hz, abs_lt.mp hz]
      · have hmem : z ∉ Set.Ioo (-r) r := fun h => hz (abs_lt.mpr h); simp [hz, hmem]
    rw [hset, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo; intro z hz; dsimp only
    have hpos : 0 < r ^ 2 - z ^ 2 := by
      have : z ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact abs_lt.mpr hz); linarith
    rw [ballRatio2_def, volume_real_ball_R2 0 (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
    field_simp [show Real.pi * (r ^ 2 - z ^ 2) ≠ 0 by positivity]
  have hsub : (∫ z in (-r)..r,
      Real.pi * (r ^ 2 - z ^ 2) * ballRatio2 P2.union (Real.sqrt (r ^ 2 - z ^ 2))) =
      Real.pi * r ^ 3 * ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) * ballRatio2 P2.union (r * Real.sqrt (1 - u ^ 2)) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (c := r) (a := -1) (b := 1)
      (f := fun z => Real.pi * (r ^ 2 - z ^ 2) * ballRatio2 P2.union (Real.sqrt (r ^ 2 - z ^ 2)))
    simp only [mul_neg, mul_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro u _; dsimp only
    have hfac : r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) := by ring
    rw [show Real.sqrt (r ^ 2 - (r * u) ^ 2) = r * Real.sqrt (1 - u ^ 2) by
      rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le], hfac]; ring
  have heven : (∫ u in (-1 : ℝ)..1,
      (1 - u ^ 2) * ballRatio2 P2.union (r * Real.sqrt (1 - u ^ 2))) =
      2 * ∫ u in (0 : ℝ)..1,
        (1 - u ^ 2) * ballRatio2 P2.union (r * Real.sqrt (1 - u ^ 2)) := by
    set g : ℝ → ℝ := fun u => (1 - u ^ 2) * ballRatio2 P2.union (r * Real.sqrt (1 - u ^ 2))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ballRatio2_integrand_intervalIntegrable P2.union r (-1) 0 le_rfl zero_le_one (by norm_num))
      (ballRatio2_integrand_intervalIntegrable P2.union r 0 1 (by norm_num) le_rfl zero_le_one)]
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := g)
    simp only [neg_zero] at hc
    have hcongr : (∫ u in (0 : ℝ)..1, g (-u)) = ∫ u in (0 : ℝ)..1, g u :=
      intervalIntegral.integral_congr fun u _ => by simp [g]
    linarith
  rw [ballRatio3_def, hreal_eq, hint_eq, hsub, heven, volume_real_ball_R3 0 hr.le]
  field_simp [Real.pi_pos.ne', pow_ne_zero 3 hr.ne']; ring

/-! ### Section 3: Repaired Lemma 2.3 (`paper.tex:331-336`) -/

private lemma integral_one_sub_sq : ∫ u in (0 : ℝ)..1, (1 - u ^ 2) = 2 / 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun u : ℝ => u ^ 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_pow]; norm_num

private lemma integral_one_sub_sq_tail {η : ℝ} (hη0 : 0 ≤ η) :
    ∫ u in (1 - η)..1, (1 - u ^ 2) ≤ η := by
  have hle : ∫ u in (1 - η)..1, (1 - u ^ 2) ≤ ∫ _ in (1 - η)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2)).intervalIntegrable _ _)
      intervalIntegrable_const (fun u _ => by nlinarith [sq_nonneg u])
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle; linarith

/-- Upper bound for the weighted integral `(3 / 2) * ∫ u in 0..1, g u` when `g` drops by at least
`δ` below `(1 - u ^ 2) * M` on a subinterval `[a, b] ⊆ [0, 1 - η]`. -/
lemma integral_drop_on_subinterval {g : ℝ → ℝ} {a b M δ η : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - η) (hη0 : 0 < η) (hη1 : η < 1)
    (hM0 : 0 ≤ M) (hδ0 : 0 ≤ δ) (hg_int : IntervalIntegrable g volume 0 1)
    (hg_top : ∀ u ∈ Set.Icc (1 - η) 1, g u ≤ 1 - u ^ 2)
    (hg_main : ∀ u ∈ Set.Icc (0 : ℝ) (1 - η), g u ≤ (1 - u ^ 2) * M)
    (hg_drop : ∀ u ∈ Set.Icc a b, g u ≤ (1 - u ^ 2) * (M - δ)) :
    (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, g u ≤
      M + (3 / 2 : ℝ) * η - (3 / 2 : ℝ) * δ * (b - a) * (1 - b ^ 2) := by
  have hsub : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable g volume x y :=
    fun x y hx hxy hy => hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx, hxy.trans hy⟩)
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx.trans hxy, hy⟩))
  have h0a := hsub 0 a le_rfl ha0 (hab.trans (hb.trans (by linarith)))
  have hab_i := hsub a b ha0 hab (hb.trans (by linarith))
  have hb1 := hsub b (1 - η) (ha0.trans hab) hb (by linarith)
  have htail := hsub (1 - η) 1 (by linarith) (by linarith) le_rfl
  have hsplit : ∫ u in (0 : ℝ)..1, g u = (∫ u in (0 : ℝ)..a, g u) + (∫ u in a..b, g u) +
      (∫ u in b..(1 - η), g u) + (∫ u in (1 - η)..1, g u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (1 - η) le_rfl (by linarith) (by linarith)) htail,
      ← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 b le_rfl (ha0.trans hab) (hb.trans (by linarith))) hb1,
      ← intervalIntegral.integral_add_adjacent_intervals h0a hab_i]
  have hc : ∀ (c x y : ℝ), IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) * c) volume x y :=
    fun c x y => (by fun_prop : Continuous (fun u : ℝ => (1 - u ^ 2) * c)).intervalIntegrable x y
  have h1 := intervalIntegral.integral_mono_on ha0 h0a (hc M 0 a)
    (fun u hu => hg_main u ⟨hu.1, hu.2.trans (hab.trans hb)⟩)
  have h2 := intervalIntegral.integral_mono_on hab hab_i (hc (M - δ) a b) hg_drop
  have h3 := intervalIntegral.integral_mono_on hb hb1 (hc M b (1 - η))
    (fun u hu => hg_main u ⟨(ha0.trans hab).trans hu.1, hu.2⟩)
  have h4 : ∫ u in (1 - η)..1, g u ≤ η :=
    (intervalIntegral.integral_mono_on (by linarith) htail
      ((by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2)).intervalIntegrable _ _) hg_top).trans
      (integral_one_sub_sq_tail hη0.le)
  have h2_eq : ∫ u in a..b, (1 - u ^ 2) * (M - δ) =
      (∫ u in a..b, (1 - u ^ 2) * M) - δ * ∫ u in a..b, (1 - u ^ 2) := by
    rw [show (fun u : ℝ => (1 - u ^ 2) * (M - δ)) =
          fun u => (1 - u ^ 2) * M - (1 - u ^ 2) * δ by ext u; ring,
      intervalIntegral.integral_sub (hc M a b) (hc δ a b),
      intervalIntegral.integral_mul_const (r := δ), mul_comm _ δ]
  have hsum_M : (∫ u in (0 : ℝ)..a, (1 - u ^ 2) * M) + (∫ u in a..b, (1 - u ^ 2) * M) +
      (∫ u in b..(1 - η), (1 - u ^ 2) * M) ≤ (2 / 3 : ℝ) * M := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc M 0 a) (hc M a b),
      intervalIntegral.integral_add_adjacent_intervals (hc M 0 b) (hc M b (1 - η))]
    have htot : (∫ u in (0 : ℝ)..(1 - η), (1 - u ^ 2) * M) +
        (∫ u in (1 - η)..1, (1 - u ^ 2) * M) = (2 / 3 : ℝ) * M := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hc M 0 (1 - η)) (hc M (1 - η) 1),
        intervalIntegral.integral_mul_const, integral_one_sub_sq]
    have hnn : 0 ≤ ∫ u in (1 - η)..1, (1 - u ^ 2) * M :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun u hu => mul_nonneg (by nlinarith [hu.1, hu.2, hη1]) hM0)
    linarith
  have hab_wt : (b - a) * (1 - b ^ 2) ≤ ∫ u in a..b, (1 - u ^ 2) := by
    have hm : ∫ _ in a..b, (1 - b ^ 2) ≤ ∫ u in a..b, (1 - u ^ 2) :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2)).intervalIntegrable a b)
        (fun u hu => by nlinarith [hu.1, hu.2, ha0])
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hδ_mul := mul_le_mul_of_nonneg_left hab_wt hδ0
  linarith

/-- Lower bound for the weighted integral `(3 / 2) * ∫ u in 0..1, g u` when `g` rises by at least
`δ` above `(1 - u ^ 2) * m` on a subinterval `[a, b] ⊆ [0, 1 - η]`. -/
lemma integral_boost_on_subinterval {g : ℝ → ℝ} {a b m δ η : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - η) (hη0 : 0 < η) (hη1 : η < 1)
    (hm1 : m ≤ 1) (hδ0 : 0 ≤ δ) (hg_int : IntervalIntegrable g volume 0 1)
    (hg_nn : ∀ u ∈ Set.Icc (1 - η) 1, 0 ≤ g u)
    (hg_main : ∀ u ∈ Set.Icc (0 : ℝ) (1 - η), (1 - u ^ 2) * m ≤ g u)
    (hg_boost : ∀ u ∈ Set.Icc a b, (1 - u ^ 2) * (m + δ) ≤ g u) :
    m - (3 / 2 : ℝ) * η + (3 / 2 : ℝ) * δ * (b - a) * (1 - b ^ 2) ≤
      (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, g u := by
  have hc : IntervalIntegrable (fun u : ℝ => 1 - u ^ 2) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2)).intervalIntegrable 0 1
  have hdrop := integral_drop_on_subinterval (g := fun u => (1 - u ^ 2) - g u)
    (M := 1 - m) (δ := δ) ha0 hab hb hη0 hη1 (by linarith) hδ0 (hc.sub hg_int)
    (fun u hu => by linarith [hg_nn u hu]) (fun u hu => by linarith [hg_main u hu])
    (fun u hu => by linarith [hg_boost u hu])
  rw [intervalIntegral.integral_sub hc hg_int, integral_one_sub_sq] at hdrop; linarith

private lemma ballRatio3_le_of_slice_le (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) {r c η : ℝ} (hr : 0 < r)
    (hη0 : 0 < η) (hη1 : η < 1) (hc0 : 0 ≤ c)
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) (1 - η),
      ballRatio2 (dualCirclePacking P A (fun i => (hA i).intersects)).union
        (r * Real.sqrt (1 - u ^ 2)) ≤ c) :
    ballRatio3 P.union r ≤ c + (3 / 2 : ℝ) * η := by
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  rw [ballRatio3_eq_integral_dual P A hA hr]
  have h := integral_drop_on_subinterval (a := 0) (b := 0) (M := c) (δ := 0) (η := η)
    le_rfl le_rfl (by linarith) hη0 hη1 hc0 le_rfl
    (ballRatio2_integrand_intervalIntegrable P2.union r 0 1 (by norm_num) le_rfl zero_le_one)
    (fun u hu => (mul_le_mul_of_nonneg_left (ballRatio2_le_one P2.union _)
      (by nlinarith [hu.1, hu.2, hη1])).trans (by linarith))
    (fun u hu => mul_le_mul_of_nonneg_left (hbound u hu) (by nlinarith [hu.1, hu.2, hη0]))
    (fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 - η) := ⟨hu.1, by linarith [hu.2, hη1]⟩
      simpa only [sub_zero] using mul_le_mul_of_nonneg_left (hbound u hu')
        (by nlinarith [hu'.1, hu'.2, hη0]))
  linarith

private lemma ballRatio3_ge_of_slice_ge (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) {r c η : ℝ} (hr : 0 < r)
    (hη0 : 0 < η) (hη1 : η < 1) (hc1 : c ≤ 1)
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) (1 - η),
      c ≤ ballRatio2 (dualCirclePacking P A (fun i => (hA i).intersects)).union
        (r * Real.sqrt (1 - u ^ 2))) :
    c - (3 / 2 : ℝ) * η ≤ ballRatio3 P.union r := by
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  rw [ballRatio3_eq_integral_dual P A hA hr]
  have h := integral_boost_on_subinterval (a := 0) (b := 0) (m := c) (δ := 0) (η := η)
    le_rfl le_rfl (by linarith) hη0 hη1 hc1 le_rfl
    (ballRatio2_integrand_intervalIntegrable P2.union r 0 1 (by norm_num) le_rfl zero_le_one)
    (fun u hu => mul_nonneg (by nlinarith [hu.1, hu.2, hη1]) (ballRatio2_nonneg P2.union _))
    (fun u hu => mul_le_mul_of_nonneg_left (hbound u hu) (by nlinarith [hu.1, hu.2, hη0]))
    (fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 - η) := ⟨hu.1, by linarith [hu.2, hη1]⟩
      simpa only [add_zero] using mul_le_mul_of_nonneg_left (hbound u hu')
        (by nlinarith [hu'.1, hu'.2, hη0]))
  linarith

private lemma slice_arg_ge_of_large {R0 η r u : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hr : max 1 (max R0 0 / Real.sqrt (1 - (1 - η) ^ 2)) ≤ r)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 - η)) : R0 ≤ r * Real.sqrt (1 - u ^ 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  have hc_pos : 0 < Real.sqrt (1 - (1 - η) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hη0, hη1])
  exact (le_max_left R0 0).trans
    (((div_le_iff₀ hc_pos).mp (le_trans (le_max_right _ _) hr)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2, hη0, hη1]))
        hr_pos.le))

/-- Repaired Lemma 2.3 (`paper.tex:331-336`): the 3D lower and upper asymptotic densities of `P`
always lie between the 2D lower and upper asymptotic densities of its dual circle packing `P̃`. -/
theorem dual_density_bounds (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) :
    lowerDensity2 (dualCirclePacking P A (fun i => (hA i).intersects)) ≤ lowerDensity3 P ∧
      lowerDensity3 P ≤ upperDensity3 P ∧
      upperDensity3 P ≤ upperDensity2 (dualCirclePacking P A (fun i => (hA i).intersects)) := by
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  refine ⟨?_, lowerDensity3_le_upperDensity3 P, ?_⟩
  · apply le_of_forall_pos_le_add; intro ε hε
    set l := lowerDensity2 P2; set η : ℝ := min (1 / 2) (ε / 3)
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_le : (3 / 2 : ℝ) * η ≤ ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 3)]
    obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf
      (by rw [← lowerDensity2_def]; linarith :
        l - ε / 2 < Filter.liminf (fun s : ℝ => ballRatio2 P2.union s) Filter.atTop)
      (isBoundedUnder_ge_ballRatio2 P2))
    have hl_le : l ≤ 1 := (lowerDensity2_le_upperDensity2 P2).trans (upperDensity2_le_one P2)
    have hev3 : ∀ᶠ r : ℝ in Filter.atTop, l - ε ≤ ballRatio3 P.union r := by
      rw [Filter.eventually_atTop]
      refine ⟨max 1 (max R0 0 / Real.sqrt (1 - (1 - η) ^ 2)), fun r hr => ?_⟩
      have hge := ballRatio3_ge_of_slice_ge P A hA
        (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)) hη0 hη1 (c := l - ε / 2)
        (by linarith) (fun u hu => (hR0 _ (slice_arg_ge_of_large hη0 hη1 hr hu)).le)
      linarith
    have hlim : l - ε ≤ lowerDensity3 P := by
      rw [lowerDensity3_def]
      exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop
        (fun r => ballRatio3_le_one P.union r)) hev3
    linarith
  · apply le_of_forall_pos_le_add; intro ε hε
    set L := upperDensity2 P2; set η : ℝ := min (1 / 2) (ε / 3)
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_le : (3 / 2 : ℝ) * η ≤ ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 3)]
    obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (by rw [← upperDensity2_def]; linarith :
        Filter.limsup (fun s : ℝ => ballRatio2 P2.union s) Filter.atTop < L + ε / 2)
      (isBoundedUnder_le_ballRatio2 P2))
    have hL0 : 0 ≤ L := (lowerDensity2_nonneg P2).trans (lowerDensity2_le_upperDensity2 P2)
    have hev3 : ∀ᶠ r : ℝ in Filter.atTop, ballRatio3 P.union r ≤ L + ε := by
      rw [Filter.eventually_atTop]
      refine ⟨max 1 (max R0 0 / Real.sqrt (1 - (1 - η) ^ 2)), fun r hr => ?_⟩
      have hle := ballRatio3_le_of_slice_le P A hA
        (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)) hη0 hη1 (c := L + ε / 2)
        (by linarith) (fun u hu => (hR0 _ (slice_arg_ge_of_large hη0 hη1 hr hu)).le)
      linarith
    rw [upperDensity3_def]
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop
      (fun r => ballRatio3_nonneg P.union r)) hev3

/-- If the dual circle packing `P̃` has asymptotic density `d`, then the cylinder packing `P` also
has asymptotic density `d`. -/
theorem hasDensity3_of_hasDensity2 (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) {d : ℝ}
    (hd : HasDensity2 (dualCirclePacking P A (fun i => (hA i).intersects)) d) :
    HasDensity3 P d := by
  have ⟨h1, h2, h3⟩ := dual_density_bounds P A hA
  rw [hd.lowerDensity2_eq] at h1; rw [hd.upperDensity2_eq] at h3
  rw [hasDensity3_iff]
  exact tendsto_of_liminf_eq_limsup
    (by rw [← lowerDensity3_def]; exact le_antisymm (h2.trans h3) h1)
    (by rw [← upperDensity3_def]; exact le_antisymm h3 (h1.trans h2))
    (isBoundedUnder_le_ballRatio3 P) (isBoundedUnder_ge_ballRatio3 P)

/-- Lower bound on `upperDensity3 P` from arbitrarily large scales where the 2D dual circle packing
maintains density `≥ d - ε` across almost the whole ball. -/
theorem upperDensity3_ge_of_wide_annuli (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)) {d : ℝ}
    (hseq : ∀ ε > 0, ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ R : ℝ,
      ∃ r ≥ R, 0 < r ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1 - η),
        d - ε ≤ ballRatio2 (dualCirclePacking P A (fun i => (hA i).intersects)).union
          (r * Real.sqrt (1 - u ^ 2))) :
    d ≤ upperDensity3 P := by
  have hd_le : d ≤ 1 := by
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨r, _, _, hbound⟩ := hseq ε hε (1 / 2) ⟨by norm_num, by norm_num⟩ 0
    linarith [hbound 0 ⟨le_rfl, by norm_num⟩,
      ballRatio2_le_one (dualCirclePacking P A (fun i => (hA i).intersects)).union
        (r * Real.sqrt (1 - 0 ^ 2))]
  apply le_of_forall_pos_le_add; intro ε hε
  set η : ℝ := min (1 / 2) (ε / 3)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le : (3 / 2 : ℝ) * η ≤ ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 3)]
  have hfreq : ∃ᶠ r : ℝ in Filter.atTop, d - ε ≤ ballRatio3 P.union r := by
    rw [Filter.frequently_atTop]; intro R
    obtain ⟨r, hrR, hr_pos, hbound⟩ := hseq (ε / 2) (by positivity) η ⟨hη0, hη1⟩ R
    have hge := ballRatio3_ge_of_slice_ge P A hA hr_pos hη0 hη1 (c := d - ε / 2) (by linarith)
      hbound
    exact ⟨r, hrR, by linarith⟩
  have hle : d - ε ≤ upperDensity3 P := by
    rw [upperDensity3_def]
    exact Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_ballRatio3 P)
  linarith


end Papers.arxiv_2310_06943
