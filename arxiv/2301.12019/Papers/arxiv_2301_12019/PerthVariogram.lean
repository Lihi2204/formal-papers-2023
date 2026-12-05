module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.PerthDomain

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Perth Basin 3D Spherical Variogram and Sensor Noise Covariance Positive Definiteness

This module formalizes the repaired 3D spherical variogram noise covariance model of Section 5.1
and the distinct-drilling-location regularity analysis of Sections 5.1--5.3 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Parameters and horizontal distance**: `perthSill`, `perthNugget`, `perthRange`, `horizDist`,
   symmetry, nonnegativity, and zero characterization `(x₁, x₂) = (y₁, y₂)`.
2. **Repaired 3D spherical kernel and variogram**: `sphericalKernel` and `perthSphericalCov`,
   symmetry, and strict monotone decay `perthSphericalCov_strictAntiOn_horizDist` within range.
3. **Positive semidefiniteness via 3D ball-intersection Lebesgue volume**:
   `sphericalKernelMatrix_posSemidef` proving that the `φ(‖pᵢ - pⱼ‖ / c)` kernel matrix is
   positive semidefinite for any finite collection of 2D horizontal drilling coordinates and any
   range `c > 0`, by equating `φ(t)` with the 3D intersection volume of Euclidean balls of diameter
   `1`.
4. **Strict positive definiteness and borehole-pairing singularity**:
   `perthPointCov`, `perthPointCov_posDef` (`Matrix.PosDef` whenever sensors occupy distinct
   horizontal locations), and `perthPointCov_det_eq_zero_of_same_horiz` (vanishing determinant when
   two sensors share a horizontal drilling location at distinct depths).

## Main declarations

* `Papers.arxiv_2301_12019.perthSill`, `Papers.arxiv_2301_12019.perthNugget`,
  `Papers.arxiv_2301_12019.perthRange`, `Papers.arxiv_2301_12019.horizDist`
* `Papers.arxiv_2301_12019.sphericalKernel`, `Papers.arxiv_2301_12019.perthSphericalCov`,
  `Papers.arxiv_2301_12019.perthSphericalCov_strictAntiOn_horizDist`
* `Papers.arxiv_2301_12019.sphericalKernelMatrix_posSemidef`
* `Papers.arxiv_2301_12019.perthPointCov`, `Papers.arxiv_2301_12019.perthPointCov_posDef`,
  `Papers.arxiv_2301_12019.perthPointCov_det_eq_zero_of_same_horiz`

## Source correspondence

* Section 5.1 (, lines 83--104) and Section 5.3.

## Formalization Notes

* In `641_model.tex` (lines 88--94), the printed covariance `a + b - y(h)` uses `max(h/c, 1)`
  instead of `min(h/c, 1)` and adds instead of subtracting from `a + b`; `perthSphericalCov`
  implements the standard 3D spherical covariance `b δ_{h=0} + (a - b) φ(h / c)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2301_12019

section SphericalVariogram

/-- Sill parameter `a` of the Perth Basin spherical variogram model. -/
noncomputable def perthSill : ℝ := 2.2054073480730403

theorem perthSill_def : perthSill = 2.2054073480730403 := rfl

/-- Nugget parameter `b` of the Perth Basin spherical variogram model. -/
noncomputable def perthNugget : ℝ := 1.6850672040263555

theorem perthNugget_def : perthNugget = 1.6850672040263555 := rfl

/-- Range parameter `c` of the Perth Basin spherical variogram model. -/
noncomputable def perthRange : ℝ := 20.606782733391228

theorem perthRange_def : perthRange = 20.606782733391228 := rfl

/-- Horizontal Euclidean distance `h(x, y) := √((x₁ - y₁)² + (x₂ - y₂)²)` between borehole
coordinates in `Ω`. -/
noncomputable def horizDist (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)

theorem horizDist_def (x y : EuclideanSpace ℝ (Fin 3)) :
    horizDist x y = Real.sqrt ((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := rfl

theorem horizDist_nonneg (x y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ horizDist x y :=
  Real.sqrt_nonneg _

theorem horizDist_symm (x y : EuclideanSpace ℝ (Fin 3)) : horizDist x y = horizDist y x := by
  simp only [horizDist]; congr 1; ring

@[simp]
theorem horizDist_self (x : EuclideanSpace ℝ (Fin 3)) : horizDist x x = 0 := by
  simp [horizDist]

theorem horizDist_eq_zero_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    horizDist x y = 0 ↔ x 1 = y 1 ∧ x 2 = y 2 := by
  rw [horizDist, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : (x 1 - y 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
    have h2 : (x 2 - y 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- Dimensionless 3D spherical ball-intersection correlation kernel
`φ(t) := 1 - (3/2) min(t, 1) + (1/2) min(t, 1)³`. -/
noncomputable def sphericalKernel (t : ℝ) : ℝ :=
  1 - (3 / 2) * min t 1 + (1 / 2) * (min t 1) ^ 3

/-- Repaired 3D spherical covariance kernel for Perth Basin borehole noise. -/
noncomputable def perthSphericalCov (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (if horizDist x y = 0 then perthNugget else 0) +
    (perthSill - perthNugget) *
      (1 - (3 / 2) * min (horizDist x y / perthRange) 1 +
        (1 / 2) * (min (horizDist x y / perthRange) 1) ^ 3)

theorem perthSphericalCov_def (x y : EuclideanSpace ℝ (Fin 3)) :
    perthSphericalCov x y =
      (if horizDist x y = 0 then perthNugget else 0) +
        (perthSill - perthNugget) *
          (1 - (3 / 2) * min (horizDist x y / perthRange) 1 +
            (1 / 2) * (min (horizDist x y / perthRange) 1) ^ 3) := rfl

theorem perthSphericalCov_symm (x y : EuclideanSpace ℝ (Fin 3)) :
    perthSphericalCov x y = perthSphericalCov y x := by
  simp [perthSphericalCov, horizDist_symm x y]

/-- Monotone decay of `perthSphericalCov` with horizontal distance within the correlation range. -/
theorem perthSphericalCov_strictAntiOn_horizDist {x y z : EuclideanSpace ℝ (Fin 3)}
    (hpos : 0 < horizDist x y) (hlt : horizDist x y < horizDist x z)
    (hle : horizDist x z ≤ perthRange) :
    perthSphericalCov x z < perthSphericalCov x y := by
  have hne1 : horizDist x y ≠ 0 := hpos.ne'
  have hne2 : horizDist x z ≠ 0 := (hpos.trans hlt).ne'
  have hc : (0 : ℝ) < perthRange := by norm_num [perthRange]
  set t₁ := horizDist x y / perthRange
  set t₂ := horizDist x z / perthRange
  have ht1_pos : 0 < t₁ := div_pos hpos hc
  have ht12 : t₁ < t₂ := div_lt_div_of_pos_right hlt hc
  have ht2_le : t₂ ≤ 1 := (div_le_one hc).mpr hle
  have hmin1 : min t₁ 1 = t₁ := min_eq_left (ht12.le.trans ht2_le)
  have hmin2 : min t₂ 1 = t₂ := min_eq_left ht2_le
  have hk : 1 - (3 / 2) * t₂ + (1 / 2) * t₂ ^ 3 < 1 - (3 / 2) * t₁ + (1 / 2) * t₁ ^ 3 := by
    have hfac : (1 - (3 / 2) * t₁ + (1 / 2) * t₁ ^ 3) - (1 - (3 / 2) * t₂ + (1 / 2) * t₂ ^ 3) =
        (t₂ - t₁) * (3 / 2 - (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) / 2) := by ring
    have hq : t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 < 3 := by nlinarith
    have hpos_prod : 0 < (t₂ - t₁) * (3 / 2 - (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) / 2) :=
      mul_pos (sub_pos.mpr ht12) (by linarith)
    linarith
  have hsill : 0 < perthSill - perthNugget := by norm_num [perthSill, perthNugget]
  rw [perthSphericalCov, perthSphericalCov]
  simp only [hne1, hne2, ↓reduceIte, zero_add]
  change (perthSill - perthNugget) * (1 - (3 / 2) * min t₂ 1 + (1 / 2) * (min t₂ 1) ^ 3) <
    (perthSill - perthNugget) * (1 - (3 / 2) * min t₁ 1 + (1 / 2) * (min t₁ 1) ^ 3)
  rw [hmin1, hmin2]
  exact mul_lt_mul_of_pos_left hk hsill

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev H3 : Type := WithLp 2 (ℝ × E2)

private noncomputable def embed2to3 (p : E2) : H3 := WithLp.toLp 2 (0, p)

private noncomputable def rotSwap (d : E2) : H3 ≃ₗᵢ[ℝ] H3 :=
  let c : ℝ := if d = 0 then 1 else d 0 / ‖d‖
  let s : ℝ := if d = 0 then 0 else d 1 / ‖d‖
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := by
    by_cases hd : d = 0
    · simp [c, s, hd]
    · have hsq : d 0 ^ 2 + d 1 ^ 2 = ‖d‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      simp only [c, s, hd, ↓reduceIte]
      rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
  { toFun := fun w ↦
      WithLp.toLp 2 (c * w.snd 0 + s * w.snd 1, WithLp.toLp 2 ![w.fst, -s * w.snd 0 + c * w.snd 1])
    invFun := fun z ↦
      WithLp.toLp 2 (z.snd 0, WithLp.toLp 2 ![c * z.fst - s * z.snd 1, s * z.fst + c * z.snd 1])
    map_add' := fun w₁ w₂ ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp; ring
      · ext i; fin_cases i <;> simp; ring
    map_smul' := fun a w ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp; ring
      · ext i; fin_cases i <;> simp; ring
    left_inv := fun w ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp
      · ext i; fin_cases i
        · simp only [WithLp.toLp_snd]
          calc c * (c * w.snd 0 + s * w.snd 1) - s * (-s * w.snd 0 + c * w.snd 1)
              = (c ^ 2 + s ^ 2) * w.snd 0 := by ring
            _ = w.snd 0 := by rw [hc2s2, one_mul]
        · simp only [WithLp.toLp_snd, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc s * (c * w.snd 0 + s * w.snd 1) + c * (-s * w.snd 0 + c * w.snd 1)
              = (c ^ 2 + s ^ 2) * w.snd 1 := by ring
            _ = w.snd 1 := by rw [hc2s2, one_mul]
    right_inv := fun z ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · dsimp only
        calc c * (c * z.fst - s * z.snd 1) + s * (s * z.fst + c * z.snd 1)
            = (c ^ 2 + s ^ 2) * z.fst := by ring
          _ = z.fst := by rw [hc2s2, one_mul]
      · ext i; fin_cases i
        · simp
        · simp only [WithLp.toLp_snd, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc -s * (c * z.fst - s * z.snd 1) + c * (s * z.fst + c * z.snd 1)
              = (c ^ 2 + s ^ 2) * z.snd 1 := by ring
            _ = z.snd 1 := by rw [hc2s2, one_mul]
    norm_map' := fun w ↦ by
      refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      calc (c * w.snd 0 + s * w.snd 1) ^ 2 + (w.fst ^ 2 + (-s * w.snd 0 + c * w.snd 1) ^ 2)
          = w.fst ^ 2 + (c ^ 2 + s ^ 2) * (w.snd 0 ^ 2 + w.snd 1 ^ 2) := by ring
        _ = w.fst ^ 2 + (w.snd 0 ^ 2 + w.snd 1 ^ 2) := by rw [hc2s2, one_mul] }

private lemma rotSwap_embed2to3 (d : E2) :
    rotSwap d (embed2to3 d) = WithLp.toLp 2 (‖d‖, 0) := by
  by_cases hd : d = 0
  · apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp [rotSwap, embed2to3, hd]
    · ext i; fin_cases i <;> simp [rotSwap, embed2to3, hd]
  · have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have hsq : d 0 ^ 2 + d 1 ^ 2 = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp [rotSwap, embed2to3, hd]
      field_simp; exact hsq
    · ext i; fin_cases i
      · simp [rotSwap, embed2to3]
      · simp [rotSwap, embed2to3, hd]; ring

private noncomputable def stdBallInter (t : ℝ) : Set (ℝ × E2) :=
  {p | (p.1 + t / 2) ^ 2 + ‖p.2‖ ^ 2 < 1 / 4 ∧ (p.1 - t / 2) ^ 2 + ‖p.2‖ ^ 2 < 1 / 4}

private lemma volume_ball_inter_eq_std (p q : E2) :
    MeasureTheory.volume
        (Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2)) =
      MeasureTheory.volume (stdBallInter ‖p - q‖) := by
  set t := ‖p - q‖
  set d := q - p
  have hd_norm : ‖d‖ = t := norm_sub_rev q p
  have htrans1 :
      (fun w : H3 ↦ embed2to3 p + w) ⁻¹'
          (Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2)) =
        Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (embed2to3 d) (1 / 2) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
    have h1 : embed2to3 p + w - embed2to3 p = w := by abel
    have h2 : embed2to3 p + w - embed2to3 q = w - embed2to3 d := by
      have hd_eq : embed2to3 q - embed2to3 p = embed2to3 d := by
        apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [embed2to3, d]
      rw [← hd_eq]; abel
    rw [h1, h2]
  have h1 :
      MeasureTheory.volume
          (Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2)) =
        MeasureTheory.volume
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (embed2to3 d) (1 / 2)) := by
    rw [← htrans1]
    exact (MeasureTheory.measure_preimage_add MeasureTheory.volume (embed2to3 p) _).symm
  have hrot_pre :
      rotSwap d ⁻¹'
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2)) =
        Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (embed2to3 d) (1 / 2) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball]
    have h0 : dist (rotSwap d w) 0 = dist w 0 := by
      simp
    have ht : dist (rotSwap d w) (WithLp.toLp 2 (t, 0)) = dist w (embed2to3 d) := by
      have heq : WithLp.toLp 2 (t, (0 : E2)) = rotSwap d (embed2to3 d) := by
        rw [rotSwap_embed2to3, hd_norm]
      rw [heq]; exact (rotSwap d).dist_map w (embed2to3 d)
    rw [h0, ht]
  have h2 :
      MeasureTheory.volume (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (embed2to3 d) (1 / 2)) =
        MeasureTheory.volume
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2)) := by
    rw [← hrot_pre]
    exact (rotSwap d).measurePreserving.measure_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet
  have htrans2 :
      (WithLp.toLp 2 : ℝ × E2 → H3) ⁻¹'
          ((fun w : H3 ↦ WithLp.toLp 2 (t / 2, 0) + w) ⁻¹'
            (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2))) =
        stdBallInter t := by
    ext ⟨u, z⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
      stdBallInter, Set.mem_ofPred_eq]
    have ha : WithLp.toLp 2 (t / 2, (0 : E2)) + WithLp.toLp 2 (u, z) =
        WithLp.toLp 2 (u + t / 2, z) :=
      WithLp.ofLp_injective 2 (Prod.ext (add_comm _ _) (zero_add z))
    have hb : WithLp.toLp 2 (t / 2, (0 : E2)) + WithLp.toLp 2 (u, z) -
        WithLp.toLp 2 (t, (0 : E2)) = WithLp.toLp 2 (u - t / 2, z) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp))
    rw [hb, ha]
    have hnorm_lt : ∀ x : H3, ‖x‖ < 1 / 2 ↔ ‖x‖ ^ 2 < 1 / 4 := fun x ↦
      ⟨fun hx ↦ by have := sq_lt_sq' (by linarith [norm_nonneg x]) hx; linarith,
       fun hx ↦ lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)⟩
    rw [hnorm_lt, hnorm_lt, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have h3 :
      MeasureTheory.volume
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2)) =
        MeasureTheory.volume (stdBallInter t) := by
    rw [← htrans2]
    have hm1 : MeasureTheory.volume
        ((fun w : H3 ↦ WithLp.toLp 2 (t / 2, 0) + w) ⁻¹'
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2))) =
        MeasureTheory.volume
          (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2)) :=
      MeasureTheory.measure_preimage_add MeasureTheory.volume (WithLp.toLp 2 (t / 2, 0)) _
    have hm2 : MeasureTheory.volume
        ((WithLp.toLp 2 : ℝ × E2 → H3) ⁻¹'
          ((fun w : H3 ↦ WithLp.toLp 2 (t / 2, 0) + w) ⁻¹'
            (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2)))) =
        MeasureTheory.volume
          ((fun w : H3 ↦ WithLp.toLp 2 (t / 2, 0) + w) ⁻¹'
            (Metric.ball (0 : H3) (1 / 2) ∩ Metric.ball (WithLp.toLp 2 (t, 0)) (1 / 2))) :=
      (WithLp.volume_preserving_toLp ℝ E2).measure_preimage
        ((measurableSet_ball.inter measurableSet_ball).preimage
          (continuous_const.add continuous_id).measurable).nullMeasurableSet
    exact (hm2.trans hm1).symm
  exact h1.trans (h2.trans h3)

private lemma max_sq_add_sub_div_two {t : ℝ} (ht : 0 ≤ t) (u s : ℝ) :
    ((u + t / 2) ^ 2 + s < 1 / 4 ∧ (u - t / 2) ^ 2 + s < 1 / 4) ↔
      (|u| + t / 2) ^ 2 + s < 1 / 4 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hle : (u - t / 2) ^ 2 ≤ (u + t / 2) ^ 2 := by nlinarith
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩
  · rw [abs_of_nonpos hu]
    have heq : (u - t / 2) ^ 2 = (-u + t / 2) ^ 2 := by ring
    have hle : (u + t / 2) ^ 2 ≤ (-u + t / 2) ^ 2 := by nlinarith
    rw [heq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩

private lemma volume_slice_stdBallInter {t : ℝ} (ht0 : 0 ≤ t) (u : ℝ) :
    MeasureTheory.volume (Prod.mk u ⁻¹' stdBallInter t) =
      ENNReal.ofReal (Set.indicator (Set.Ioo (-((1 - t) / 2)) ((1 - t) / 2))
        (fun x ↦ Real.pi * (1 / 4 - (|x| + t / 2) ^ 2)) u) := by
  set a := (1 - t) / 2
  by_cases hu : u ∈ Set.Ioo (-a) a
  · rw [Set.indicator_of_mem hu]
    have habs : |u| < (1 - t) / 2 := abs_lt.mpr hu
    have hrad_pos : 0 < 1 / 4 - (|u| + t / 2) ^ 2 := by
      have h2 : (|u| + t / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg u]) (by linarith)
      linarith
    set r := Real.sqrt (1 / 4 - (|u| + t / 2) ^ 2)
    have hpre : Prod.mk u ⁻¹' stdBallInter t = Metric.ball (0 : E2) r := by
      ext z
      simp only [Set.mem_preimage, stdBallInter, Set.mem_ofPred_eq, Metric.mem_ball,
        dist_zero_right]
      rw [max_sq_add_sub_div_two ht0 u (‖z‖ ^ 2)]
      constructor
      · intro hz
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt hrad_pos.le]; linarith)
      · intro hz
        have hlt : ‖z‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hz
        rw [Real.sq_sqrt hrad_pos.le] at hlt; linarith
    rw [hpre, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt hrad_pos.le, mul_comm]
  · rw [Set.indicator_of_notMem hu, ENNReal.ofReal_zero]
    have habs : (1 - t) / 2 ≤ |u| := by
      by_contra hlt; exact hu (abs_lt.mp (not_le.mp hlt))
    have h1 : (1 / 2 : ℝ) ≤ |u| + t / 2 := by linarith
    have h2 : (1 / 4 : ℝ) ≤ (|u| + t / 2) ^ 2 := by nlinarith
    have hempty : Prod.mk u ⁻¹' stdBallInter t = ∅ := by
      ext z
      simp only [Set.mem_preimage, stdBallInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rw [max_sq_add_sub_div_two ht0 u (‖z‖ ^ 2)]
      linarith [sq_nonneg ‖z‖]
    rw [hempty, MeasureTheory.measure_empty]

private lemma volume_real_stdBallInter {t : ℝ} (ht0 : 0 ≤ t) :
    MeasureTheory.Measure.real MeasureTheory.volume (stdBallInter t) =
      (Real.pi / 6) * sphericalKernel t := by
  by_cases ht1 : 1 ≤ t
  · have hempty : stdBallInter t = ∅ := by
      ext ⟨u, z⟩
      simp only [stdBallInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [max_sq_add_sub_div_two ht0 u (‖z‖ ^ 2)]
      have h1 : (1 / 2 : ℝ) ≤ |u| + t / 2 := by linarith [abs_nonneg u]
      have h2 : (1 / 4 : ℝ) ≤ (|u| + t / 2) ^ 2 := by nlinarith
      linarith [sq_nonneg ‖z‖]
    rw [hempty, MeasureTheory.measureReal_empty, sphericalKernel, min_eq_right ht1]; ring
  · have ht_lt : t < 1 := not_le.mp ht1
    set a := (1 - t) / 2
    have ha_pos : 0 < a := div_pos (sub_pos.mpr ht_lt) two_pos
    let h : ℝ → ℝ := fun u ↦ Real.pi * (1 / 4 - (|u| + t / 2) ^ 2)
    let g : ℝ → ℝ := Set.indicator (Set.Ioo (-a) a) h
    have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ by
      dsimp only [g]
      by_cases hu : u ∈ Set.Ioo (-a) a
      · rw [Set.indicator_of_mem hu]
        have habs : |u| < (1 - t) / 2 := abs_lt.mpr hu
        have h2 : (|u| + t / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg u]) (by linarith)
        exact mul_nonneg Real.pi_pos.le (by linarith)
      · rw [Set.indicator_of_notMem hu]
    have hcont : Continuous h := by fun_prop
    have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    have hmeas : MeasurableSet (stdBallInter t) :=
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × E2 ↦ (p.1 + t / 2) ^ 2 + ‖p.2‖ ^ 2)
        continuous_const).measurableSet.inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × E2 ↦ (p.1 - t / 2) ^ 2 + ‖p.2‖ ^ 2)
          continuous_const).measurableSet
    have hvol : MeasureTheory.volume (stdBallInter t) = ENNReal.ofReal (∫ u : ℝ, g u) := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
      simp_rw [volume_slice_stdBallInter ht0]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (MeasureTheory.ae_of_all _ hg_nonneg)).symm
    have hreal :
        MeasureTheory.Measure.real MeasureTheory.volume (stdBallInter t) = ∫ u : ℝ, g u := by
      rw [MeasureTheory.measureReal_def, hvol,
        ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg hg_nonneg)]
    have hint_eq : (∫ u : ℝ, g u) = ∫ u in (-a)..a, h u := by
      dsimp [g]
      rw [MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit : (∫ u in (-a)..a, h u) = (∫ u in (-a)..0, h u) + ∫ u in (0 : ℝ)..a, h u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-a) 0) (hcont.intervalIntegrable 0 a)).symm
    have hleft : (∫ u in (-a)..0, h u) =
        -(Real.pi * (1 / 4 - t ^ 2 / 4) * (-a) + (Real.pi * t) * ((-a) ^ 2 / 2) +
          (-Real.pi) * ((-a) ^ 3 / 3) + 0 * ((-a) ^ 4 / 4) + 0 * ((-a) ^ 5 / 5)) := by
      rw [intervalIntegral.integral_symm 0 (-a)]
      have hcongr : (∫ u in (0 : ℝ)..(-a), h u) = ∫ u in (0 : ℝ)..(-a),
          Real.pi * (1 / 4 - t ^ 2 / 4) + (Real.pi * t) * u + (-Real.pi) * u ^ 2 +
            0 * u ^ 3 + 0 * u ^ 4 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_ge (by linarith : -a ≤ 0)] at hu
          dsimp [h]; rw [abs_of_nonpos hu.2]; ring
      rw [hcongr, intervalIntegral_poly4]
    have hright : (∫ u in (0 : ℝ)..a, h u) =
        Real.pi * (1 / 4 - t ^ 2 / 4) * a + (-Real.pi * t) * (a ^ 2 / 2) +
          (-Real.pi) * (a ^ 3 / 3) + 0 * (a ^ 4 / 4) + 0 * (a ^ 5 / 5) := by
      have hcongr : (∫ u in (0 : ℝ)..a, h u) = ∫ u in (0 : ℝ)..a,
          Real.pi * (1 / 4 - t ^ 2 / 4) + (-Real.pi * t) * u + (-Real.pi) * u ^ 2 +
            0 * u ^ 3 + 0 * u ^ 4 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ a)] at hu
          dsimp [h]; rw [abs_of_nonneg hu.1]; ring
      rw [hcongr, intervalIntegral_poly4]
    rw [hreal, hint_eq, hsplit, hleft, hright, sphericalKernel, min_eq_left ht_lt.le]
    dsimp [a]; ring

private noncomputable def ballInd (p : E2) (w : H3) : ℝ :=
  Set.indicator (Metric.ball (embed2to3 p) (1 / 2)) (fun _ ↦ 1) w

private lemma ballInd_mul_eq (p q : E2) :
    (fun w : H3 ↦ ballInd p w * ballInd q w) =
      Set.indicator (Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2))
        (fun _ ↦ (1 : ℝ)) := by
  ext w
  dsimp only [ballInd]
  by_cases hp : w ∈ Metric.ball (embed2to3 p) (1 / 2) <;>
    by_cases hq : w ∈ Metric.ball (embed2to3 q) (1 / 2)
  · have hpq : w ∈ Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2) := ⟨hp, hq⟩
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq, Set.indicator_of_mem hpq, mul_one]
  · have hnpq : w ∉ Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2) :=
      fun h ↦ hq h.2
    rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hq, Set.indicator_of_notMem hnpq, mul_zero]
  · have hnpq : w ∉ Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2) :=
      fun h ↦ hp h.1
    rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hq, Set.indicator_of_notMem hnpq, zero_mul]
  · have hnpq : w ∉ Metric.ball (embed2to3 p) (1 / 2) ∩ Metric.ball (embed2to3 q) (1 / 2) :=
      fun h ↦ hp h.1
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq, Set.indicator_of_notMem hnpq,
      zero_mul]

private lemma integrable_ballInd_mul (p q : E2) :
    MeasureTheory.Integrable (fun w : H3 ↦ ballInd p w * ballInd q w) MeasureTheory.volume := by
  rw [ballInd_mul_eq, MeasureTheory.integrable_indicator_iff
    (measurableSet_ball.inter measurableSet_ball)]
  exact MeasureTheory.integrableOn_const
    (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left)
      MeasureTheory.measure_ball_lt_top).ne

private lemma integral_ballInd_mul (p q : E2) :
    (∫ w : H3, ballInd p w * ballInd q w) = (Real.pi / 6) * sphericalKernel ‖p - q‖ := by
  rw [ballInd_mul_eq, show (fun _ : H3 ↦ (1 : ℝ)) = 1 from rfl,
    MeasureTheory.integral_indicator_one (measurableSet_ball.inter measurableSet_ball),
    MeasureTheory.measureReal_def, volume_ball_inter_eq_std, ← MeasureTheory.measureReal_def,
    volume_real_stdBallInter (norm_nonneg _)]

/-- Positive semidefiniteness of the 3D spherical ball-intersection correlation matrix for any
finite collection of points in `ℝ^2` and any correlation range `c > 0`. -/
theorem sphericalKernelMatrix_posSemidef {K : ℕ} (p : Fin K → EuclideanSpace ℝ (Fin 2))
    {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun i j : Fin K ↦ sphericalKernel (‖p i - p j‖ / c)).PosSemidef := by
  let M : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun i j : Fin K ↦ sphericalKernel (‖p i - p j‖ / c)
  have hherm : M.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; simp [M, norm_sub_rev]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  let q : Fin K → E2 := fun i ↦ c⁻¹ • p i
  have hnorm : ∀ i j : Fin K, ‖q i - q j‖ = ‖p i - p j‖ / c := fun i j ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]
  have hm : ∀ (a b : ℝ) (f g : H3 → ℝ),
      (fun w : H3 ↦ (a * f w) * (b * g w)) = fun w : H3 ↦ (a * b) * (f w * g w) :=
    fun a b f g ↦ by ext w; ring
  have hquad : v ⬝ᵥ (M *ᵥ v) =
      (6 / Real.pi) * ∫ w : H3, (∑ i : Fin K, v i * ballInd (q i) w) ^ 2 := by
    have h1 : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin K, ∑ j : Fin K,
        (6 / Real.pi) * ∫ w : H3, (v i * ballInd (q i) w) * (v j * ballInd (q j) w) := by
      simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hm, MeasureTheory.integral_const_mul, integral_ballInd_mul, hnorm]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [h1]
    simp_rw [← Finset.mul_sum]
    congr 1
    have hsum1 :
        (∑ i : Fin K, ∑ j : Fin K,
          ∫ w : H3, (v i * ballInd (q i) w) * (v j * ballInd (q j) w)) =
        ∑ i : Fin K, ∫ w : H3, ∑ j : Fin K,
          (v i * ballInd (q i) w) * (v j * ballInd (q j) w) :=
      Finset.sum_congr rfl fun i _ ↦ (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ by
        rw [hm]; exact (integrable_ballInd_mul (q i) (q j)).const_mul _).symm
    have hsum2 :
        (∑ i : Fin K, ∫ w : H3, ∑ j : Fin K,
          (v i * ballInd (q i) w) * (v j * ballInd (q j) w)) =
        ∫ w : H3, ∑ i : Fin K, ∑ j : Fin K,
          (v i * ballInd (q i) w) * (v j * ballInd (q j) w) :=
      (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ by
          rw [hm]; exact (integrable_ballInd_mul (q i) (q j)).const_mul _).symm
    rw [hsum1, hsum2]
    exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun w ↦ by
      dsimp only; rw [sq, Finset.sum_mul_sum])
  rw [hquad]
  exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
    (MeasureTheory.integral_nonneg fun w ↦ sq_nonneg _)

/-- Sensor noise covariance matrix `(Σ_L)_{i,j} = perthSphericalCov(x_i, x_j)` for a finite
family of borehole sensor positions `loc : Fin K → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def perthPointCov {K : ℕ} (loc : Fin K → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ perthSphericalCov (loc i) (loc j)

theorem perthPointCov_def {K : ℕ} (loc : Fin K → EuclideanSpace ℝ (Fin 3)) :
    perthPointCov loc = Matrix.of fun i j ↦ perthSphericalCov (loc i) (loc j) :=
  rfl

@[simp, grind =]
theorem perthPointCov_apply {K : ℕ} (loc : Fin K → EuclideanSpace ℝ (Fin 3)) (i j : Fin K) :
    perthPointCov loc i j = perthSphericalCov (loc i) (loc j) :=
  rfl

private noncomputable def horizProj (x : EuclideanSpace ℝ (Fin 3)) : E2 :=
  WithLp.toLp 2 ![x 1, x 2]

private lemma norm_horizProj_sub (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖horizProj x - horizProj y‖ = horizDist x y := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, horizDist]
  simp [horizProj, Real.norm_eq_abs, sq_abs]

/-- **Strict positive definiteness** of the Perth Basin sensor noise covariance matrix for any
finite family of sensors placed at distinct horizontal drilling locations. -/
theorem perthPointCov_posDef {K : ℕ} (loc : Fin K → EuclideanSpace ℝ (Fin 3))
    (hdistinct : ∀ i j : Fin K, i ≠ j → (loc i 1, loc i 2) ≠ (loc j 1, loc j 2)) :
    (perthPointCov loc).PosDef := by
  have hherm : (perthPointCov loc).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; simp [perthSphericalCov_symm (loc j) (loc i)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  simp only [star_trivial]
  have hc : (0 : ℝ) < perthRange := by norm_num [perthRange]
  let p : Fin K → E2 := fun i ↦ horizProj (loc i)
  let Msph : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun i j : Fin K ↦ sphericalKernel (‖p i - p j‖ / perthRange)
  have hMsph : Msph.PosSemidef := sphericalKernelMatrix_posSemidef p hc
  have hdecomp : v ⬝ᵥ (perthPointCov loc *ᵥ v) =
      perthNugget * (v ⬝ᵥ v) + (perthSill - perthNugget) * (v ⬝ᵥ (Msph *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, perthPointCov_apply, Msph, Matrix.of_apply,
      Finset.mul_sum, perthSphericalCov, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)]
      · simp only [horizDist_self, ↓reduceIte]; ring
      · have hne : horizDist (loc i) (loc j) ≠ 0 := by
          rw [ne_eq, horizDist_eq_zero_iff]
          intro ⟨h1, h2⟩; exact hdistinct i j hji.symm (Prod.ext h1 h2)
        simp [hne]
    · simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hnorm : ‖p i - p j‖ = horizDist (loc i) (loc j) := norm_horizProj_sub (loc i) (loc j)
      simp [sphericalKernel, hnorm]; ring
  have hvv : 0 < v ⬝ᵥ v := by
    have hne : ∃ i : Fin K, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  have hnugget : (0 : ℝ) < perthNugget := by norm_num [perthNugget]
  have hsill : (0 : ℝ) < perthSill - perthNugget := by norm_num [perthSill, perthNugget]
  have hquad_nonneg : 0 ≤ v ⬝ᵥ (Msph *ᵥ v) := by simpa using hMsph.re_dotProduct_nonneg v
  rw [hdecomp]
  nlinarith

/-- Singularity (`det = 0`) when two sensors share the same horizontal drilling location (even at
distinct depths), explaining the combinatorial restriction of Section 5.3. -/
theorem perthPointCov_det_eq_zero_of_same_horiz {K : ℕ}
    (loc : Fin K → EuclideanSpace ℝ (Fin 3)) {i j : Fin K} (hij : i ≠ j)
    (hsame : loc i 1 = loc j 1 ∧ loc i 2 = loc j 2) :
    (perthPointCov loc).det = 0 ∧ ¬ (perthPointCov loc).PosDef := by
  have hrow : perthPointCov loc i = perthPointCov loc j := by
    ext k
    simp only [perthPointCov_apply, perthSphericalCov]
    have hdist : horizDist (loc i) (loc k) = horizDist (loc j) (loc k) := by
      simp only [horizDist, hsame.1, hsame.2]
    rw [hdist]
  have hdet : (perthPointCov loc).det = 0 := Matrix.det_zero_of_row_eq hij hrow
  refine ⟨hdet, fun hpos ↦ hpos.det_pos.ne' hdet⟩

end SphericalVariogram

end Papers.arxiv_2301_12019
