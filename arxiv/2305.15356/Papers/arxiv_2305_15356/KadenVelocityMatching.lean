module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.KadenOscillatoryIntegrand

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normal Velocity Matching at $\mu = 2/3$ for Kaden's Spirals

Formalization of Proposition 4.3 (`\eqref{velmatch}`–`\eqref{calka}`) of
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`), characterizing the normal velocity matching
condition $n \cdot (w - \mu z)|_{\Sigma_1} = 0$ at the critical self-similarity exponent
$\mu = 2/3$ in terms of a symmetric Cauchy principal value oscillatory integral:

* Existence of the symmetric Cauchy principal value
  (`exists_hasCauchyPVPos_kadenOscillatoryIntegrand`, `hasCauchyPVPos_kadenOscillatoryPVIntegral`,
  `hasCauchyPVPos_kadenNormalVelocityPV`).
* Reduction from `kadenVorticityMeasure (2 / 3) 1` via $s = t^2$
  (`kadenVorticityMeasure_normal_biotSavart_truncated`,
  `tendsto_kadenVorticityMeasure_normal_biotSavart`, `hasCauchyPVPos_kadenRadialNormalIntegrand`).
* Velocity matching equivalence `kaden_velocity_matching_iff_pv_integral`
  (`\eqref{velmatch}`–`\eqref{calka}`).

## Source correspondence

* Section 4, Proposition 4.3 (`\eqref{velmatch}`–`\eqref{calka}`):
  `exists_hasCauchyPVPos_kadenOscillatoryIntegrand`, `hasCauchyPVPos_kadenOscillatoryPVIntegral`,
  `hasCauchyPVPos_kadenNormalVelocityPV`, `kadenRadialNormalIntegrand`,
  `kadenSpiralRadiusParam_two_thirds_sq`, `t_mul_kadenRadialNormalIntegrand_sq`,
  `kadenVorticityMeasure_normal_biotSavart_truncated`,
  `tendsto_kadenVorticityMeasure_normal_biotSavart`,
  `hasCauchyPVPos_kadenRadialNormalIntegrand`, `kaden_velocity_matching_iff_pv_integral`
  (building on `KadenOscillatoryIntegrand`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Real

/-! ### Convergence of the symmetric Cauchy principal value in `\eqref{calka}` -/

private def oscNum (Γ t : ℝ) : ℝ :=
  let θ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
  2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ +
    (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ

private def oscDen (Γ t : ℝ) : ℝ :=
  let θ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
  Γ ^ 4 + t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos θ

private lemma kadenOscillatoryIntegrand_eq_div (Γ t : ℝ) :
    kadenOscillatoryIntegrand Γ t = oscNum Γ t / oscDen Γ t := by
  rw [kadenOscillatoryIntegrand_def]; rfl

private lemma oscDen_ge_sub_sq_sq (Γ t : ℝ) :
    (t ^ 2 - Γ ^ 2) ^ 2 ≤ oscDen Γ t := by
  rw [show oscDen Γ t = (t ^ 2 - Γ ^ 2) ^ 2 +
      2 * Γ ^ 2 * t ^ 2 *
        (1 - Real.cos ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ)))) by
    dsimp only [oscDen]; ring]
  have hcos : 0 ≤ 1 - Real.cos ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  linarith [show 0 ≤ 2 * Γ ^ 2 * t ^ 2 *
    (1 - Real.cos ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ)))) by positivity]

private lemma oscDen_pos_of_ne {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t) (hne : t ≠ Γ) :
    0 < oscDen Γ t := by
  have hsub : t ^ 2 - Γ ^ 2 ≠ 0 := fun h0 ↦ hne ((sq_eq_sq₀ ht hΓ.le).mp (sub_eq_zero.mp h0))
  linarith [oscDen_ge_sub_sq_sq Γ t, sq_pos_of_ne_zero hsub]

private lemma continuousAt_oscNum_zero (Γ : ℝ) : ContinuousAt (oscNum Γ) 0 := by
  let M : ℝ := 2 * |Γ| + (3 / (2 * Real.pi)) * |Γ ^ (-2 : ℝ)|
  have hbound : ∀ t : ℝ, ‖oscNum Γ t - oscNum Γ 0‖ ≤ M * t ^ 2 := by
    intro t
    rw [Real.norm_eq_abs, show oscNum Γ 0 = 2 * Γ ^ 3 by dsimp only [oscNum]; ring]
    dsimp only [oscNum]
    set θ : ℝ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
    rw [show 2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ +
          (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ - 2 * Γ ^ 3 =
        (-2 * Γ * Real.cos θ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * Real.sin θ) * t ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg t)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    calc
      |-2 * Γ * Real.cos θ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * Real.sin θ| ≤
          |-2 * Γ * Real.cos θ| + |(3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * Real.sin θ| :=
        abs_add_le _ _
      _ = 2 * |Γ| * |Real.cos θ| + (3 / (2 * Real.pi)) * |Γ ^ (-2 : ℝ)| * |Real.sin θ| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / (2 * Real.pi) by positivity)]
      _ ≤ 2 * |Γ| * 1 + (3 / (2 * Real.pi)) * |Γ ^ (-2 : ℝ)| * 1 := by gcongr
      _ = M := by dsimp only [M]; ring
  have hlim : Tendsto (fun t : ℝ ↦ M * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (continuous_pow 2).continuousAt :
      Tendsto (fun t : ℝ ↦ M * t ^ 2) (𝓝 0) (𝓝 (M * 0 ^ 2)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)

private lemma continuousAt_oscDen_zero (Γ : ℝ) : ContinuousAt (oscDen Γ) 0 := by
  let M : ℝ := 1 + 2 * Γ ^ 2
  have hbound : ∀ᶠ t : ℝ in 𝓝 0, ‖oscDen Γ t - oscDen Γ 0‖ ≤ M * t ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht_sq1 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, pow_le_pow_left₀ (abs_nonneg t) ht.le 2]
    have ht_four : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    rw [Real.norm_eq_abs, show oscDen Γ 0 = Γ ^ 4 by dsimp only [oscDen]; ring]
    dsimp only [oscDen]
    set θ : ℝ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    calc
      |Γ ^ 4 + t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos θ - Γ ^ 4| =
          |t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos θ| := by ring_nf
      _ ≤ |t ^ 4| + |2 * Γ ^ 2 * t ^ 2 * Real.cos θ| := abs_sub _ _
      _ = t ^ 4 + 2 * Γ ^ 2 * t ^ 2 * |Real.cos θ| := by
        rw [abs_of_nonneg (by positivity), abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 * Γ ^ 2 * t ^ 2 by positivity)]
      _ ≤ t ^ 2 + 2 * Γ ^ 2 * t ^ 2 * 1 := by gcongr
      _ = M * t ^ 2 := by dsimp only [M]; ring
  have hlim : Tendsto (fun t : ℝ ↦ M * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (continuous_pow 2).continuousAt :
      Tendsto (fun t : ℝ ↦ M * t ^ 2) (𝓝 0) (𝓝 (M * 0 ^ 2)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

private lemma continuousAt_kadenOscillatoryIntegrand {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hne : t ≠ Γ) : ContinuousAt (kadenOscillatoryIntegrand Γ) t := by
  have heq : kadenOscillatoryIntegrand Γ = fun s ↦ oscNum Γ s / oscDen Γ s := by
    ext s; exact kadenOscillatoryIntegrand_eq_div Γ s
  rw [heq]
  have hden_ne : oscDen Γ t ≠ 0 := (oscDen_pos_of_ne hΓ ht hne).ne'
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (continuousAt_oscNum_zero Γ).div (continuousAt_oscDen_zero Γ) hden_ne
  · have hrpow : ContinuousAt (fun s : ℝ ↦ s ^ (-3 : ℝ)) t :=
      Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')
    have hθ : ContinuousAt (fun s : ℝ ↦ (1 / (2 * Real.pi)) * (s ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))) t :=
      (hrpow.sub continuousAt_const).const_mul _
    have hnum : ContinuousAt (oscNum Γ) t :=
      ((continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        (Real.continuous_cos.continuousAt.comp hθ))).add
        ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          (Real.continuous_sin.continuousAt.comp hθ)))
    have hden : ContinuousAt (oscDen Γ) t :=
      ((continuousAt_const.add (continuousAt_id.pow 4)).sub
        ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
          (Real.continuous_cos.continuousAt.comp hθ)))
    exact hnum.div hden hden_ne

private lemma intervalIntegrable_kadenOscillatoryIntegrand_left {Γ a : ℝ} (hΓ : 0 < Γ)
    (ha0 : 0 ≤ a) (haΓ : a < Γ) :
    IntervalIntegrable (kadenOscillatoryIntegrand Γ) volume 0 a :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le ha0]; intro t ht
    exact (continuousAt_kadenOscillatoryIntegrand hΓ ht.1
      (lt_of_le_of_lt ht.2 haΓ).ne).continuousWithinAt)

private lemma intervalIntegrable_kadenOscillatoryIntegrand_right {Γ a b : ℝ} (hΓ : 0 < Γ)
    (hΓa : Γ < a) (hab : a ≤ b) :
    IntervalIntegrable (kadenOscillatoryIntegrand Γ) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]; intro t ht
    exact (continuousAt_kadenOscillatoryIntegrand hΓ (lt_trans hΓ (lt_of_lt_of_le hΓa ht.1)).le
      (lt_of_lt_of_le hΓa ht.1).ne').continuousWithinAt)

private lemma integrableOn_kadenOscillatoryIntegrand_Ioi {Γ δ : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δ) :
    IntegrableOn (kadenOscillatoryIntegrand Γ) (Ioi (Γ + δ)) := by
  let c : ℝ := δ / (Γ + δ)
  have hc : 0 < c := by positivity
  let C : ℝ := (4 * Γ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ)) / c ^ 2
  have hC : 0 ≤ C := by positivity
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by positivity)).const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_gt : Γ < t := lt_trans (lt_add_of_pos_right Γ hδ) ht
    exact (continuousAt_kadenOscillatoryIntegrand hΓ
      (lt_trans hΓ ht_gt).le ht_gt.ne').continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := by linarith [show Γ + δ < t from ht]
    have hΓ_lt : Γ < t := by linarith [show Γ + δ < t from ht]
    rw [Real.norm_eq_abs, kadenOscillatoryIntegrand_eq_div]
    have hnum : |oscNum Γ t| ≤ (4 * Γ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ)) * t ^ 2 := by
      dsimp only [oscNum]
      set θ : ℝ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
      have hΓ3 : Γ ^ 3 ≤ Γ * t ^ 2 := by
        have hsq : Γ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hΓ.le hΓ_lt.le 2
        nlinarith
      have hΓ2_pos : 0 < Γ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hΓ _
      have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      calc
        |2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ +
            (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ| ≤
            |2 * Γ ^ 3| + |2 * Γ * t ^ 2 * Real.cos θ| +
              |(3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ| := by
          linarith [abs_add_le (2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ)
            ((3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ),
            abs_sub (2 * Γ ^ 3) (2 * Γ * t ^ 2 * Real.cos θ)]
        _ = 2 * Γ ^ 3 + 2 * Γ * t ^ 2 * |Real.cos θ| +
              (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * |Real.sin θ| := by
          rw [abs_of_pos (show (0 : ℝ) < 2 * Γ ^ 3 by positivity), abs_mul,
            abs_of_pos (show (0 : ℝ) < 2 * Γ * t ^ 2 by positivity), abs_mul,
            abs_of_pos (show (0 : ℝ) < (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 by positivity)]
        _ ≤ 2 * (Γ * t ^ 2) + 2 * Γ * t ^ 2 * 1 +
              (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * 1 := by gcongr
        _ = (4 * Γ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ)) * t ^ 2 := by ring
    have hsub : c * t ≤ t - Γ := by
      dsimp only [c]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [show Γ + δ < t from ht]
    have hdiff_sq : c * t ^ 2 ≤ t ^ 2 - Γ ^ 2 := by
      nlinarith [mul_le_mul hsub (by linarith : t ≤ t + Γ) ht_pos.le (by linarith : 0 ≤ t - Γ)]
    have hden : c ^ 2 * t ^ 4 ≤ oscDen Γ t := by
      calc
        c ^ 2 * t ^ 4 = (c * t ^ 2) ^ 2 := by ring
        _ ≤ (t ^ 2 - Γ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_sq 2
        _ ≤ oscDen Γ t := oscDen_ge_sub_sq_sq Γ t
    have hden_pos : 0 < oscDen Γ t := oscDen_pos_of_ne hΓ ht_pos.le hΓ_lt.ne'
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have ht_rpow : t ^ 2 * t ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    calc
      |oscNum Γ t| ≤ (4 * Γ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ)) * t ^ 2 := hnum
      _ = C * (c ^ 2 * t ^ 4) * t ^ (-2 : ℝ) := by
        rw [show C * (c ^ 2 * t ^ 4) * t ^ (-2 : ℝ) =
            ((4 * Γ + (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ)) / c ^ 2 * c ^ 2) *
              (t ^ 2 * (t ^ 2 * t ^ (-2 : ℝ))) by dsimp only [C]; ring,
          div_mul_cancel₀ _ (sq_pos_of_pos hc).ne', ht_rpow, mul_one]
      _ ≤ C * oscDen Γ t * t ^ (-2 : ℝ) := by gcongr
      _ = C * t ^ (-2 : ℝ) * oscDen Γ t := by ring

private lemma rpow_neg_three_taylor_bound {Γ h : ℝ} (hΓ : 0 < Γ) (hh : |h| ≤ Γ / 2) :
    |(Γ + h) ^ (-3 : ℝ) - Γ ^ (-3 : ℝ) + 3 * Γ ^ (-4 : ℝ) * h| ≤ (86 / Γ ^ 5) * h ^ 2 := by
  have hh_lo : -(Γ / 2) ≤ h := (abs_le.mp hh).1
  have hh_hi : h ≤ Γ / 2 := (abs_le.mp hh).2
  have hΓh : Γ / 2 ≤ Γ + h := by linarith
  have hΓh_pos : 0 < Γ + h := by linarith
  rw [show (Γ + h) ^ (-3 : ℝ) = ((Γ + h) ^ 3)⁻¹ by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΓh_pos.le,
          Real.rpow_natCast],
      show Γ ^ (-3 : ℝ) = (Γ ^ 3)⁻¹ by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΓ.le, Real.rpow_natCast],
      show Γ ^ (-4 : ℝ) = (Γ ^ 4)⁻¹ by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΓ.le, Real.rpow_natCast],
      show ((Γ + h) ^ 3)⁻¹ - (Γ ^ 3)⁻¹ + 3 * (Γ ^ 4)⁻¹ * h =
        (h ^ 2 * (6 * Γ ^ 2 + 8 * Γ * h + 3 * h ^ 2)) / (Γ ^ 4 * (Γ + h) ^ 3) by
        field_simp [hΓ.ne', hΓh_pos.ne']; ring,
      abs_div, abs_of_pos (by positivity : 0 < Γ ^ 4 * (Γ + h) ^ 3), div_le_iff₀ (by positivity)]
  have hquad : |6 * Γ ^ 2 + 8 * Γ * h + 3 * h ^ 2| ≤ (43 / 4) * Γ ^ 2 := by
    have hsq : h ^ 2 ≤ Γ ^ 2 / 4 := by nlinarith [sq_abs h, pow_le_pow_left₀ (abs_nonneg h) hh 2]
    calc
      |6 * Γ ^ 2 + 8 * Γ * h + 3 * h ^ 2| ≤ |6 * Γ ^ 2| + |8 * Γ * h| + |3 * h ^ 2| := by
        linarith [abs_add_le (6 * Γ ^ 2 + 8 * Γ * h) (3 * h ^ 2),
          abs_add_le (6 * Γ ^ 2) (8 * Γ * h)]
      _ = 6 * Γ ^ 2 + 8 * Γ * |h| + 3 * h ^ 2 := by
        rw [abs_of_pos (show (0 : ℝ) < 6 * Γ ^ 2 by positivity),
          abs_mul, abs_of_pos (show (0 : ℝ) < 8 * Γ by positivity),
          abs_of_nonneg (show (0 : ℝ) ≤ 3 * h ^ 2 by positivity)]
      _ ≤ 6 * Γ ^ 2 + 8 * Γ * (Γ / 2) + 3 * (Γ ^ 2 / 4) := by gcongr
      _ = (43 / 4) * Γ ^ 2 := by ring
  have hden_lo : Γ ^ 7 / 8 ≤ Γ ^ 4 * (Γ + h) ^ 3 := by
    have hcube : (Γ / 2) ^ 3 ≤ (Γ + h) ^ 3 := pow_le_pow_left₀ (by positivity) hΓh 3
    nlinarith [show 0 ≤ Γ ^ 4 by positivity]
  calc
    |h ^ 2 * (6 * Γ ^ 2 + 8 * Γ * h + 3 * h ^ 2)| =
        h ^ 2 * |6 * Γ ^ 2 + 8 * Γ * h + 3 * h ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    _ ≤ h ^ 2 * ((43 / 4) * Γ ^ 2) := mul_le_mul_of_nonneg_left hquad (sq_nonneg h)
    _ = (86 / Γ ^ 5) * h ^ 2 * (Γ ^ 7 / 8) := by field_simp [hΓ.ne']; ring
    _ ≤ (86 / Γ ^ 5) * h ^ 2 * (Γ ^ 4 * (Γ + h) ^ 3) :=
      mul_le_mul_of_nonneg_left hden_lo (by positivity)

private lemma two_mul_one_sub_cos_sub_sq_le {u : ℝ} (hu : |u| ≤ 1) :
    |2 * (1 - Real.cos u) - u ^ 2| ≤ |u| ^ 3 := by
  have hub : 2 * (1 - Real.cos u) - u ^ 2 ≤ 0 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hsin : |u / 2 - Real.sin (u / 2)| ≤ |u / 2| ^ 3 / 6 := Real.abs_sub_sin_le (u / 2)
  have hsin_lo : |u| / 2 - |u| ^ 3 / 48 ≤ |Real.sin (u / 2)| := by
    have h1 : |u / 2| - |Real.sin (u / 2)| ≤ |u / 2 - Real.sin (u / 2)| :=
      abs_sub_abs_le_abs_sub _ _
    rw [show |u / 2| = |u| / 2 by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]] at h1 hsin
    linarith [show (|u| / 2) ^ 3 / 6 = |u| ^ 3 / 48 by ring]
  have hnonneg : 0 ≤ |u| / 2 - |u| ^ 3 / 48 := by
    have hu_nn : 0 ≤ |u| := abs_nonneg u
    have hu2 : |u| ^ 2 ≤ 1 := by nlinarith
    have hu3 : |u| ^ 3 ≤ |u| := by nlinarith
    linarith
  have hsin_sq : (|u| / 2 - |u| ^ 3 / 48) ^ 2 ≤ (Real.sin (u / 2)) ^ 2 :=
    (pow_le_pow_left₀ hnonneg hsin_lo 2).trans_eq (sq_abs _)
  have hcos_id : 1 - Real.cos u = 2 * (Real.sin (u / 2)) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hlb : -(u ^ 4 / 12) ≤ 2 * (1 - Real.cos u) - u ^ 2 := by
    have hexp :
        4 * (|u| / 2 - |u| ^ 3 / 48) ^ 2 = u ^ 2 - u ^ 4 / 12 + |u| ^ 6 / 576 := by
      calc
        4 * (|u| / 2 - |u| ^ 3 / 48) ^ 2 = (|u| ^ 2) - (|u| ^ 2) ^ 2 / 12 + |u| ^ 6 / 576 := by
          ring
        _ = u ^ 2 - u ^ 4 / 12 + |u| ^ 6 / 576 := by rw [sq_abs u]; ring
    have h4sin : 4 * (|u| / 2 - |u| ^ 3 / 48) ^ 2 ≤ 4 * (Real.sin (u / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (by norm_num)
    rw [show 2 * (1 - Real.cos u) - u ^ 2 = 4 * (Real.sin (u / 2)) ^ 2 - u ^ 2 by
      rw [hcos_id]; ring]
    have hnonneg6 : (0 : ℝ) ≤ |u| ^ 6 / 576 := by positivity
    linarith
  have hu4 : u ^ 4 ≤ |u| ^ 3 := by
    rw [show u ^ 4 = (|u| ^ 2) ^ 2 by rw [sq_abs u]; ring]
    nlinarith [abs_nonneg u, show 0 ≤ |u| ^ 3 by positivity]
  rw [abs_of_nonpos hub]
  linarith

private lemma local_principal_value_bound {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ Γ / 2 ∧ 0 ≤ C ∧
      ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
        |kadenOscillatoryIntegrand Γ (Γ + h) + 1 / h| ≤ C := by
  let c : ℝ := (3 / (2 * Real.pi)) * Γ ^ (-4 : ℝ)
  let Cu : ℝ := (1 / (2 * Real.pi)) * (86 / Γ ^ 5)
  let Cu' : ℝ := c + Cu * (Γ / 2)
  have hc_pos : 0 < c := by positivity
  have hCu_pos : 0 < Cu := by positivity
  have hCu'_pos : 0 < Cu' := by positivity
  let δ : ℝ := min (min (Γ / 2) 1) (1 / Cu')
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  have hδ_half : δ ≤ Γ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  let K : ℝ :=
    (5 / 2) * Γ + Γ * ((3 / 2) * Γ) ^ 2 * Cu' ^ 2 +
      Γ ^ 2 * ((3 / 2) * Γ) ^ 2 * (Cu' ^ 3 + Cu' * Cu + c * Cu' ^ 3 / 6)
  let C : ℝ := K / ((9 / 4) * Γ ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hK_def : K =
      (5 / 2) * Γ + Γ * ((3 / 2) * Γ) ^ 2 * Cu' ^ 2 +
        Γ ^ 2 * ((3 / 2) * Γ) ^ 2 * (Cu' ^ 3 + Cu' * Cu + c * Cu' ^ 3 / 6) := rfl
  have hC_def : C = K / ((9 / 4) * Γ ^ 2) := rfl
  refine ⟨δ, C, hδ_pos, hδ_half, hC_nonneg, fun h hh0 hhδ ↦ ?_⟩
  clear_value C K
  have hh_half : |h| ≤ Γ / 2 := le_trans hhδ hδ_half
  have hh_one : |h| ≤ 1 := le_trans hhδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hh_lo : -(Γ / 2) ≤ h := (abs_le.mp hh_half).1
  have hh_hi : h ≤ Γ / 2 := (abs_le.mp hh_half).2
  set t : ℝ := Γ + h
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_le : t ≤ (3 / 2) * Γ := by dsimp only [t]; linarith
  have ht_sq : t ^ 2 ≤ ((3 / 2) * Γ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
  set u : ℝ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
  have hu_lin : |u + c * h| ≤ Cu * h ^ 2 := by
    have hlin : u + c * h =
        (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ) + 3 * Γ ^ (-4 : ℝ) * h) := by
      dsimp only [u, c]; ring
    rw [hlin, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (2 * Real.pi) by positivity)]
    exact (mul_le_mul_of_nonneg_left (rpow_neg_three_taylor_bound hΓ hh_half)
      (by positivity)).trans_eq (by dsimp only [Cu]; ring)
  have hu_abs : |u| ≤ Cu' * |h| := by
    have htri : |u| - c * |h| ≤ |u + c * h| := by
      calc
        |u| - c * |h| = |u| - |-(c * h)| := by
          rw [show |-(c * h)| = c * |h| by rw [abs_neg, abs_mul, abs_of_pos hc_pos]]
        _ ≤ |u - -(c * h)| := abs_sub_abs_le_abs_sub u (-(c * h))
        _ = |u + c * h| := by rw [sub_neg_eq_add]
    have hsq : h ^ 2 ≤ (Γ / 2) * |h| := by
      nlinarith [sq_abs h, mul_le_mul_of_nonneg_right hh_half (abs_nonneg h)]
    calc
      |u| ≤ Cu * h ^ 2 + c * |h| := by linarith
      _ ≤ Cu * ((Γ / 2) * |h|) + c * |h| := by gcongr
      _ = Cu' * |h| := by dsimp only [Cu']; ring
  have hu_le_one : |u| ≤ 1 := by
    calc
      |u| ≤ Cu' * |h| := hu_abs
      _ ≤ Cu' * δ := mul_le_mul_of_nonneg_left hhδ hCu'_pos.le
      _ ≤ Cu' * (1 / Cu') := mul_le_mul_of_nonneg_left (min_le_right _ _) hCu'_pos.le
      _ = 1 := mul_one_div_cancel hCu'_pos.ne'
  have hden_lo : (9 / 4) * Γ ^ 2 * h ^ 2 ≤ oscDen Γ t := by
    have h2Γh : (3 / 2) * Γ ≤ 2 * Γ + h := by linarith
    have hsub : t ^ 2 - Γ ^ 2 = h * (2 * Γ + h) := by dsimp only [t]; ring
    have hsq : ((3 / 2) * Γ * |h|) ^ 2 ≤ (t ^ 2 - Γ ^ 2) ^ 2 := by
      rw [hsub, mul_pow, sq_abs]
      nlinarith [pow_le_pow_left₀ (by positivity) h2Γh 2, sq_nonneg h]
    calc
      (9 / 4) * Γ ^ 2 * h ^ 2 = ((3 / 2) * Γ * |h|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (t ^ 2 - Γ ^ 2) ^ 2 := hsq
      _ ≤ oscDen Γ t := oscDen_ge_sub_sq_sq Γ t
  have hden_pos : 0 < oscDen Γ t := by
    linarith [mul_pos (show (0 : ℝ) < (9 / 4) * Γ ^ 2 by positivity) (sq_pos_of_ne_zero hh0)]
  have hcancel_id :
      h * oscNum Γ t + oscDen Γ t =
        h ^ 3 * (2 * Γ + h) + 2 * Γ * t ^ 2 * h * (1 - Real.cos u) +
          Γ ^ 2 * t ^ 2 *
            ((2 * (1 - Real.cos u) - u ^ 2) + u * (u + c * h) + c * h * (Real.sin u - u)) := by
    have hc_rel : (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) = Γ ^ 2 * c := by
      dsimp only [c]
      rw [mul_left_comm, ← Real.rpow_two Γ, ← Real.rpow_add hΓ, show (2 : ℝ) + -4 = -2 by norm_num]
    dsimp only [oscNum, oscDen]
    change h * (2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos u +
        (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin u) +
      (Γ ^ 4 + t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos u) = _
    rw [hc_rel, show t = Γ + h from rfl]; ring
  clear_value t u
  have h3 : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z ↦
    (abs_add_le (x + y) z).trans (add_le_add_left (abs_add_le x y) |z|)
  have h1_cos : 0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 / 2 :=
    ⟨sub_nonneg.mpr (Real.cos_le_one u), by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]⟩
  have hp1 : |h ^ 3 * (2 * Γ + h)| ≤ (5 / 2) * Γ * |h| ^ 3 := by
    have h2Γh_abs : |2 * Γ + h| ≤ (5 / 2) * Γ := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_pow, mul_comm]
    nlinarith [mul_le_mul_of_nonneg_right h2Γh_abs (by positivity : 0 ≤ |h| ^ 3)]
  have hp2 :
      |2 * Γ * t ^ 2 * h * (1 - Real.cos u)| ≤
        Γ * ((3 / 2) * Γ) ^ 2 * Cu' ^ 2 * |h| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Γ * t ^ 2 by positivity),
      abs_of_nonneg h1_cos.1]
    have hu_sq : u ^ 2 ≤ Cu' ^ 2 * |h| ^ 2 :=
      (sq_abs u).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg u) hu_abs 2).trans_eq (by ring))
    have hprod1 : 2 * Γ * t ^ 2 * |h| ≤ 2 * Γ * ((3 / 2) * Γ) ^ 2 * |h| := by gcongr
    have hprod2 : 1 - Real.cos u ≤ Cu' ^ 2 * |h| ^ 2 / 2 := by linarith [h1_cos.2]
    calc
      2 * Γ * t ^ 2 * |h| * (1 - Real.cos u) ≤
          (2 * Γ * ((3 / 2) * Γ) ^ 2 * |h|) * (Cu' ^ 2 * |h| ^ 2 / 2) :=
        mul_le_mul hprod1 hprod2 h1_cos.1 (by positivity)
      _ = Γ * ((3 / 2) * Γ) ^ 2 * Cu' ^ 2 * |h| ^ 3 := by ring
  have hp3 :
      |Γ ^ 2 * t ^ 2 *
          ((2 * (1 - Real.cos u) - u ^ 2) + u * (u + c * h) + c * h * (Real.sin u - u))| ≤
        Γ ^ 2 * ((3 / 2) * Γ) ^ 2 * (Cu' ^ 3 + Cu' * Cu + c * Cu' ^ 3 / 6) * |h| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Γ ^ 2 * t ^ 2)]
    have hu_pow3 : |u| ^ 3 ≤ Cu' ^ 3 * |h| ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg u) hu_abs 3).trans_eq (by ring)
    have ht1 : |2 * (1 - Real.cos u) - u ^ 2| ≤ Cu' ^ 3 * |h| ^ 3 :=
      (two_mul_one_sub_cos_sub_sq_le hu_le_one).trans hu_pow3
    have ht2 : |u * (u + c * h)| ≤ Cu' * Cu * |h| ^ 3 := by
      rw [abs_mul]
      exact (mul_le_mul hu_abs hu_lin (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← sq_abs]; ring)
    have ht3 : |c * h * (Real.sin u - u)| ≤ (c * Cu' ^ 3 / 6) * |h| ^ 3 := by
      have hsin_diff : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
        rw [abs_sub_comm]; exact Real.abs_sub_sin_le u
      have hsin_ub : |Real.sin u - u| ≤ Cu' ^ 3 * |h| ^ 3 / 6 := by linarith [hsin_diff, hu_pow3]
      rw [abs_mul, abs_mul, abs_of_pos hc_pos]
      calc
        c * |h| * |Real.sin u - u| ≤ c * |h| * (Cu' ^ 3 * |h| ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hsin_ub (by positivity)
        _ = (c * Cu' ^ 3 / 6) * (|h| * |h| ^ 3) := by ring
        _ ≤ (c * Cu' ^ 3 / 6) * (1 * |h| ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hh_one (by positivity)) (by positivity)
        _ = (c * Cu' ^ 3 / 6) * |h| ^ 3 := by ring
    have hsum :
        |(2 * (1 - Real.cos u) - u ^ 2) + u * (u + c * h) + c * h * (Real.sin u - u)| ≤
          (Cu' ^ 3 + Cu' * Cu + c * Cu' ^ 3 / 6) * |h| ^ 3 :=
      (h3 _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht_sq (sq_nonneg Γ)) hsum (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hnum_bound : |h * oscNum Γ t + oscDen Γ t| ≤ K * |h| ^ 3 := by
    rw [hcancel_id]
    exact (h3 _ _ _).trans ((add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by rw [hK_def]; ring))
  rw [kadenOscillatoryIntegrand_eq_div,
    show oscNum Γ t / oscDen Γ t + 1 / h = (h * oscNum Γ t + oscDen Γ t) / (h * oscDen Γ t) by
      field_simp [hh0, hden_pos.ne'],
    abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ (mul_pos (abs_pos.mpr hh0) hden_pos)]
  calc
    |h * oscNum Γ t + oscDen Γ t| ≤ K * |h| ^ 3 := hnum_bound
    _ = C * |h| * ((9 / 4) * Γ ^ 2 * h ^ 2) := by
      rw [hC_def, show |h| ^ 3 = |h| * h ^ 2 by rw [← sq_abs]; ring]; field_simp [hΓ.ne']
    _ ≤ C * |h| * oscDen Γ t :=
      mul_le_mul_of_nonneg_left hden_lo (mul_nonneg hC_nonneg (abs_nonneg h))
    _ = C * (|h| * oscDen Γ t) := by ring

/-- Existence of the symmetric Cauchy principal value around $t = \Gamma$ for
`kadenOscillatoryIntegrand Γ` for every $\Gamma > 0$. -/
theorem exists_hasCauchyPVPos_kadenOscillatoryIntegrand {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ L : ℝ, HasCauchyPVPos (kadenOscillatoryIntegrand Γ) Γ L := by
  obtain ⟨δ, C, hδ_pos, hδ_half, hC_nonneg, hloc⟩ := local_principal_value_bound hΓ
  let f : ℝ → ℝ := kadenOscillatoryIntegrand Γ
  let g : ℝ → ℝ := fun h ↦ f (Γ - h) + f (Γ + h)
  have hg_bound : ∀ h ∈ Ioc (0 : ℝ) δ, |g h| ≤ 2 * C := by
    intro h hh
    have h1 : |f (Γ - h) - 1 / h| ≤ C := by
      have hneg := hloc (-h) (neg_ne_zero.mpr hh.1.ne')
        (by rw [abs_neg, abs_of_pos hh.1]; exact hh.2)
      rwa [← sub_eq_add_neg, show 1 / (-h) = -(1 / h) by ring, ← sub_eq_add_neg] at hneg
    have h2 : |f (Γ + h) + 1 / h| ≤ C := hloc h hh.1.ne' (by rw [abs_of_pos hh.1]; exact hh.2)
    rw [show g h = (f (Γ - h) - 1 / h) + (f (Γ + h) + 1 / h) by dsimp only [g]; ring]
    linarith [abs_add_le (f (Γ - h) - 1 / h) (f (Γ + h) + 1 / h)]
  have hg_cont : ContinuousOn g (Ioc (0 : ℝ) δ) := by
    intro h hh
    have hc1 : ContinuousAt (fun x : ℝ ↦ f (Γ - x)) h :=
      (continuousAt_kadenOscillatoryIntegrand hΓ (by linarith [hh.1, hh.2])
        (by linarith [hh.1])).comp (continuousAt_const.sub continuousAt_id)
    have hc2 : ContinuousAt (fun x : ℝ ↦ f (Γ + x)) h :=
      (continuousAt_kadenOscillatoryIntegrand hΓ (by linarith [hh.1])
        (by linarith [hh.1])).comp (continuousAt_const.add continuousAt_id)
    exact (hc1.add hc2).continuousWithinAt
  have hg_int : IntervalIntegrable g volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ 2 * C) (Ioc (0 : ℝ) δ)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    rw [Real.norm_eq_abs]; exact hg_bound h hh
  have hprim_tendsto :
      Tendsto (fun ε : ℝ ↦ ∫ h in (0 : ℝ)..ε, g h) (𝓝[Ioo 0 δ] 0) (𝓝 0) := by
    have hsub : Ioo (0 : ℝ) δ ⊆ uIcc 0 δ := by rw [uIcc_of_le hδ_pos.le]; exact Ioo_subset_Icc_self
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ h in (0 : ℝ)..ε, g h) (𝓝[Ioo 0 δ] 0)
        (𝓝 (∫ h in (0 : ℝ)..(0 : ℝ), g h)) :=
      (intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
        0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_mono 0 hsub)
    rwa [intervalIntegral.integral_same] at ht0
  have hsym_tendsto :
      Tendsto (fun ε : ℝ ↦ ∫ h in ε..δ, g h) (𝓝[Ioo 0 δ] 0) (𝓝 (∫ h in (0 : ℝ)..δ, g h)) := by
    have heq : ∀ ε ∈ Ioo (0 : ℝ) δ,
        (∫ h in ε..δ, g h) = (∫ h in (0 : ℝ)..δ, g h) - ∫ h in (0 : ℝ)..ε, g h := by
      intro ε hε
      have h1 : IntervalIntegrable g volume 0 ε := hg_int.mono_set (by
        rw [uIcc_of_le hδ_pos.le, uIcc_of_le hε.1.le]; exact Icc_subset_Icc_right hε.2.le)
      have h2 : IntervalIntegrable g volume ε δ := hg_int.mono_set (by
        rw [uIcc_of_le hδ_pos.le, uIcc_of_le hε.2.le]; exact Icc_subset_Icc_left hε.1.le)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    refine Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε hε ↦ (heq ε hε).symm) ?_
    simpa using tendsto_const_nhds.sub hprim_tendsto
  let L0 : ℝ := (∫ t in (0 : ℝ)..(Γ - δ), f t) + ∫ t in Ioi (Γ + δ), f t
  refine ⟨L0 + ∫ h in (0 : ℝ)..δ, g h, ?_⟩
  rw [hasCauchyPVPos_iff]
  have hsplit : ∀ ε ∈ Ioo (0 : ℝ) δ,
      (∫ t in (0 : ℝ)..(Γ - ε), f t) + ∫ t in Ioi (Γ + ε), f t = L0 + ∫ h in ε..δ, g h := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεδ : ε < δ := hε.2
    have hΓδ_pos : 0 < Γ - δ := by linarith
    have hi_sub_base : IntervalIntegrable f volume (Γ - δ) (Γ - ε) :=
      (intervalIntegrable_kadenOscillatoryIntegrand_left (a := Γ - ε) hΓ
        (by linarith) (by linarith)).mono_set (by
        rw [uIcc_of_le (by linarith : Γ - δ ≤ Γ - ε), uIcc_of_le (by linarith : 0 ≤ Γ - ε)]
        exact Icc_subset_Icc_left hΓδ_pos.le)
    have hi_add_base : IntervalIntegrable f volume (Γ + ε) (Γ + δ) :=
      intervalIntegrable_kadenOscillatoryIntegrand_right hΓ (by linarith) (by linarith)
    have hleft_adj :
        (∫ t in (0 : ℝ)..(Γ - ε), f t) =
          (∫ t in (0 : ℝ)..(Γ - δ), f t) + ∫ t in (Γ - δ)..(Γ - ε), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_kadenOscillatoryIntegrand_left hΓ hΓδ_pos.le (by linarith))
        hi_sub_base).symm
    have hright_union :
        (∫ t in Ioi (Γ + ε), f t) =
          (∫ t in (Γ + ε)..(Γ + δ), f t) + ∫ t in Ioi (Γ + δ), f t := by
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith : Γ + ε ≤ Γ + δ),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_add_base.1
          (integrableOn_kadenOscillatoryIntegrand_Ioi hΓ hδ_pos),
        intervalIntegral.integral_of_le (by linarith : Γ + ε ≤ Γ + δ)]
    have hsum_g : (∫ h in ε..δ, f (Γ - h)) + ∫ h in ε..δ, f (Γ + h) = ∫ h in ε..δ, g h := by
      have hi_sub : IntervalIntegrable (fun h ↦ f (Γ - h)) volume ε δ := by
        have hcomp := hi_sub_base.comp_sub_left Γ
        rw [show Γ - (Γ - ε) = ε by ring, show Γ - (Γ - δ) = δ by ring] at hcomp
        exact hcomp.symm
      have hi_add : IntervalIntegrable (fun h ↦ f (Γ + h)) volume ε δ := by
        have hcomp := hi_add_base.comp_add_left Γ
        rwa [show Γ + ε - Γ = ε by ring, show Γ + δ - Γ = δ by ring] at hcomp
      exact (intervalIntegral.integral_add hi_sub hi_add).symm
    rw [hleft_adj, hright_union, (intervalIntegral.integral_comp_sub_left f Γ).symm,
      (intervalIntegral.integral_comp_add_left f Γ).symm]
    dsimp only [L0]; linarith
  have htend_ioo :
      Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..(Γ - ε), f t) + ∫ t in Ioi (Γ + ε), f t)
        (𝓝[Ioo 0 δ] 0) (𝓝 (L0 + ∫ h in (0 : ℝ)..δ, g h)) :=
    Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε hε ↦ (hsplit ε hε).symm)
      (tendsto_const_nhds.add hsym_tendsto)
  rw [nhdsWithin_Ioo_eq_nhdsGT hδ_pos] at htend_ioo
  refine ⟨hΓ, ?_, htend_ioo⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  exact ⟨intervalIntegrable_kadenOscillatoryIntegrand_left hΓ (by linarith [hε.2])
      (by linarith [hε.1]),
    integrableOn_kadenOscillatoryIntegrand_Ioi hΓ hε.1⟩

/-- Convergence of the symmetric Cauchy principal value of `kadenOscillatoryIntegrand Γ` around
$t = \Gamma$ to `2 * Real.pi * kadenOscillatoryPVIntegral Γ` for every $\Gamma > 0$. -/
theorem hasCauchyPVPos_kadenOscillatoryPVIntegral {Γ : ℝ} (hΓ : 0 < Γ) :
    HasCauchyPVPos (kadenOscillatoryIntegrand Γ) Γ
      (2 * Real.pi * kadenOscillatoryPVIntegral Γ) := by
  obtain ⟨L, hL⟩ := exists_hasCauchyPVPos_kadenOscillatoryIntegrand hΓ
  rw [kadenOscillatoryPVIntegral_def, hL.cauchyPVPos_eq,
    show 2 * Real.pi * ((1 / (2 * Real.pi)) * L) = L by field_simp [Real.pi_ne_zero]]
  exact hL

/-- Convergence of the symmetric Cauchy principal value of `kadenNormalVelocityIntegrand Γ` around
$t = \Gamma$ to `2 * Real.pi * kadenNormalVelocityPV Γ` for every $\Gamma > 0$. -/
theorem hasCauchyPVPos_kadenNormalVelocityPV {Γ : ℝ} (hΓ : 0 < Γ) :
    HasCauchyPVPos (kadenNormalVelocityIntegrand Γ) Γ
      (2 * Real.pi * kadenNormalVelocityPV Γ) := by
  have h := hasCauchyPVPos_kadenOscillatoryPVIntegral hΓ
  rw [← kaden_normal_dot_kadenProfilePV hΓ] at h
  rwa [show kadenOscillatoryIntegrand Γ = kadenNormalVelocityIntegrand Γ by
    ext t; exact (kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand hΓ t).symm] at h

/-! ### Change-of-variables bridge ($s = t^2$) from `kadenVorticityMeasure (2 / 3) 1` -/

/-- Radial normal Biot–Savart integrand along $\Sigma_1$ at $\mu = 2/3$ in the radial
arc-length coordinate $s > 0$:
$$-\frac{\Re\bigl(i n (\overline{Z(\Gamma, 1)} - \overline{y(s)})\bigr)}
{\|Z(\Gamma, 1) - y(s)\|^2}\, s^{-1/2},$$
where $y(s) = s \exp\bigl(\frac{i}{2\pi} s^{-3/2}\bigr)$ and
$n = i \frac{d}{d\Gamma} Z(\Gamma, 1)$. -/
def kadenRadialNormalIntegrand (Γ s : ℝ) : ℝ :=
  -(Complex.I * kadenTwoThirdsNormal Γ *
    (star (kadenSpiralParam (2 / 3) Γ 1) -
      star (kadenSpiralRadiusParam (2 / 3) 1 s))).re /
    ‖kadenSpiralParam (2 / 3) Γ 1 - kadenSpiralRadiusParam (2 / 3) 1 s‖ ^ 2 *
    s ^ (-1 / 2 : ℝ)

theorem kadenRadialNormalIntegrand_def (Γ s : ℝ) :
    kadenRadialNormalIntegrand Γ s =
      -(Complex.I * kadenTwoThirdsNormal Γ *
        (star (kadenSpiralParam (2 / 3) Γ 1) -
          star (kadenSpiralRadiusParam (2 / 3) 1 s))).re /
        ‖kadenSpiralParam (2 / 3) Γ 1 - kadenSpiralRadiusParam (2 / 3) 1 s‖ ^ 2 *
        s ^ (-1 / 2 : ℝ) := by rfl

/-- Evaluation of the radial spiral parametrization at $\mu = 2/3$, $t = 1$, and $s = t^2 > 0$. -/
theorem kadenSpiralRadiusParam_two_thirds_sq {t : ℝ} (ht : 0 < t) :
    kadenSpiralRadiusParam (2 / 3) 1 (t ^ 2) =
      (t : ℂ) ^ 2 * Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ)) := by
  rw [kadenSpiralRadiusParam_def]
  have hexp : (t ^ 2) ^ (-1 / ((2 : ℝ) / 3)) = t ^ (-3 : ℝ) := by
    rw [← Real.rpow_two t, ← Real.rpow_mul ht.le]; congr 1; norm_num
  rw [hexp, Complex.ofReal_pow]

private lemma rpow_sq_neg_half {t : ℝ} (ht : 0 < t) : (t ^ 2) ^ (-1 / 2 : ℝ) = t⁻¹ := by
  rw [← Real.rpow_two t, ← Real.rpow_mul ht.le, show (2 : ℝ) * (-1 / 2) = -1 by norm_num,
    Real.rpow_neg_one]

/-- Pointwise Jacobian identity $t \cdot \Phi_{\mathrm{rad}}(\Gamma, t^2) =
\Phi_{\mathrm{nw}}(\Gamma, t)$ (`2\,dt = s^{-1/2}\,ds`) for $t > 0$. -/
theorem t_mul_kadenRadialNormalIntegrand_sq {Γ t : ℝ} (ht : 0 < t) :
    t * kadenRadialNormalIntegrand Γ (t ^ 2) = kadenNormalVelocityIntegrand Γ t := by
  rw [kadenRadialNormalIntegrand_def, kadenNormalVelocityIntegrand_def,
    kadenSpiralRadiusParam_two_thirds_sq ht, rpow_sq_neg_half ht]
  have hstar :
      star ((t : ℂ) ^ 2 * Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ))) =
        (t : ℂ) ^ 2 * Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ)) := by
    simp only [star_mul, star_pow, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul]
    ring
  rw [hstar]
  field_simp [ht.ne']

private lemma measurable_kadenDensity_two_thirds : Measurable (kadenDensity (2 / 3)) := by
  have heq : kadenDensity (2 / 3) =
      fun s : ℝ ↦ (2 - 1 / (2 / 3)) * s ^ ((1 : ℝ) - 1 / (2 / 3)) := by
    ext s; exact kadenDensity_def (2 / 3) s
  rw [heq]; fun_prop

private lemma abs_deriv_sq {t : ℝ} (ht : 0 < t) : |(2 : ℕ) * t ^ (2 - 1)| = 2 * t := by
  norm_num; exact ht.le

private lemma norm_biotSavart_ker (z u : ℂ) :
    ‖(Complex.I / (2 * Real.pi)) * (star z - star u)⁻¹‖ = (1 / (2 * Real.pi)) / ‖z - u‖ := by
  rw [norm_mul, norm_inv, ← star_sub, norm_star, norm_div, Complex.norm_I,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, ← div_eq_mul_inv]

private lemma re_normal_mul_star_biotSavart_kernel (Γ : ℝ) (y : ℂ) :
    (kadenTwoThirdsNormal Γ *
      star ((Complex.I / (2 * Real.pi)) *
        (star (kadenSpiralParam (2 / 3) Γ 1) - star y)⁻¹)).re =
      -(1 / (2 * Real.pi)) *
        ((Complex.I * kadenTwoThirdsNormal Γ *
          (star (kadenSpiralParam (2 / 3) Γ 1) - star y)).re /
          ‖kadenSpiralParam (2 / 3) Γ 1 - y‖ ^ 2) := by
  set z : ℂ := kadenSpiralParam (2 / 3) Γ 1
  by_cases hzy : z = y
  · subst hzy; simp
  · have hw : z - y ≠ 0 := sub_ne_zero.mpr hzy
    have hnorm_sq : ((‖z - y‖ : ℝ) : ℂ) ^ 2 = (z - y) * (star z - star y) := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, starRingEnd_apply, star_sub]
    have hinv : (star z - star y)⁻¹ = (z - y) / ((‖z - y‖ : ℝ) : ℂ) ^ 2 := by
      rw [hnorm_sq, div_mul_eq_div_div, div_self hw, one_div]
    have hstar_ker :
        star ((Complex.I / (2 * Real.pi)) * (star z - star y)⁻¹) =
          ((-1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((Complex.I * (star z - star y)) / ((‖z - y‖ : ℝ) : ℂ) ^ 2) := by
      rw [hinv]
      simp only [star_mul, star_div₀, star_pow, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat, star_sub]
      push_cast; ring
    rw [hstar_ker, ← mul_assoc, mul_comm (kadenTwoThirdsNormal Γ), mul_assoc,
      Complex.re_ofReal_mul, ← Complex.ofReal_pow,
      show kadenTwoThirdsNormal Γ *
          (Complex.I * (star z - star y) / ((‖z - y‖ ^ 2 : ℝ) : ℂ)) =
        (Complex.I * kadenTwoThirdsNormal Γ * (star z - star y)) /
          ((‖z - y‖ ^ 2 : ℝ) : ℂ) by ring,
      Complex.div_ofReal_re]
    ring

private lemma sq_image_Ioo {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ t ^ 2) '' Ioo 0 a = Ioo 0 (a ^ 2) := by
  ext s; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨t, ⟨ht0, hta⟩, ht_eq⟩ ↦ ht_eq ▸
      ⟨sq_pos_of_pos ht0, pow_lt_pow_left₀ hta ht0.le (by decide)⟩, fun ⟨hs0, hsa⟩ ↦ ?_⟩
  refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩
  rw [← Real.sqrt_sq ha.le]; exact Real.sqrt_lt_sqrt hs0.le hsa

private lemma sq_image_Ioi {b : ℝ} (hb : 0 ≤ b) :
    (fun t : ℝ ↦ t ^ 2) '' Ioi b = Ioi (b ^ 2) := by
  ext s; simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨t, htb, ht_eq⟩ ↦ ht_eq ▸ pow_lt_pow_left₀ htb hb (by decide), fun hsb ↦ ?_⟩
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg b) hsb
  refine ⟨Real.sqrt s, ?_, Real.sq_sqrt hs0.le⟩
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hsb

private lemma integral_kadenRadialNormalIntegrand_Ioo {Γ a : ℝ} (ha : 0 < a) :
    (∫ s in Ioo 0 (a ^ 2), (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s) =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..a, kadenNormalVelocityIntegrand Γ t := by
  rw [← sq_image_Ioo ha,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
      (fun t₁ (ht₁ : t₁ ∈ Ioo 0 a) t₂ (ht₂ : t₂ ∈ Ioo 0 a) h ↦ (sq_eq_sq₀ ht₁.1.le ht₂.1.le).mp h),
    intervalIntegral.integral_of_le ha.le, ← integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [smul_eq_mul, abs_deriv_sq ht.1,
    show 2 * t * ((1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ (t ^ 2)) =
      (1 / (2 * Real.pi)) * (t * kadenRadialNormalIntegrand Γ (t ^ 2)) by ring,
    t_mul_kadenRadialNormalIntegrand_sq ht.1]

private lemma integral_kadenRadialNormalIntegrand_Ioi {Γ b : ℝ} (hb : 0 < b) :
    (∫ s in Ioi (b ^ 2), (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s) =
      (1 / (2 * Real.pi)) * ∫ t in Ioi b, kadenNormalVelocityIntegrand Γ t := by
  rw [← sq_image_Ioi hb.le,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
      (fun t₁ (ht₁ : t₁ ∈ Ioi b) t₂ (ht₂ : t₂ ∈ Ioi b) h ↦
        (sq_eq_sq₀ (lt_trans hb ht₁).le (lt_trans hb ht₂).le).mp h),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, abs_deriv_sq (lt_trans hb ht),
    show 2 * t * ((1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ (t ^ 2)) =
      (1 / (2 * Real.pi)) * (t * kadenRadialNormalIntegrand Γ (t ^ 2)) by ring,
    t_mul_kadenRadialNormalIntegrand_sq (lt_trans hb ht)]

/-- Truncated normal Biot–Savart integral along `kadenVorticityMeasure (2 / 3) 1` at
$z = Z(\Gamma, 1)$ outside the radial annulus $\{y \in \mathbb{C} : (\Gamma - \varepsilon)^2 \le
\|y\| \le (\Gamma + \varepsilon)^2\}$, reduced via $s = t^2$ to the symmetric $t$-truncation of
`kadenNormalVelocityIntegrand Γ`. -/
theorem kadenVorticityMeasure_normal_biotSavart_truncated
    {Γ ε : ℝ} (hΓ : 0 < Γ) (hε0 : 0 < ε) (hεΓ : ε < Γ) :
    (kadenTwoThirdsNormal Γ *
      star (∫ y in Metric.ball (0 : ℂ) ((Γ - ε) ^ 2) ∪
          (Metric.closedBall (0 : ℂ) ((Γ + ε) ^ 2))ᶜ,
        (Complex.I / (2 * Real.pi)) *
          (star (kadenSpiralParam (2 / 3) Γ 1) - star y)⁻¹
        ∂kadenVorticityMeasure (2 / 3) 1)).re =
      (1 / (2 * Real.pi)) *
        ((∫ t in (0 : ℝ)..(Γ - ε), kadenNormalVelocityIntegrand Γ t) +
          ∫ t in Ioi (Γ + ε), kadenNormalVelocityIntegrand Γ t) := by
  let z : ℂ := kadenSpiralParam (2 / 3) Γ 1
  let y : ℝ → ℂ := kadenSpiralRadiusParam (2 / 3) 1
  let E : Set ℂ := Metric.ball (0 : ℂ) ((Γ - ε) ^ 2) ∪
    (Metric.closedBall (0 : ℂ) ((Γ + ε) ^ 2))ᶜ
  let ker : ℂ → ℂ := fun u ↦ (Complex.I / (2 * Real.pi)) * (star z - star u)⁻¹
  let ρ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (kadenDensity (2 / 3) s)
  let μ_rad : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity ρ
  have hE_meas : MeasurableSet E :=
    Metric.isOpen_ball.measurableSet.union Metric.isClosed_closedBall.measurableSet.compl
  have hy_meas : Measurable y := measurable_kadenSpiralRadiusParam (2 / 3) 1
  have hker_meas : Measurable ker := by dsimp only [ker]; fun_prop
  have hρ_meas : Measurable ρ := measurable_kadenDensity_two_thirds.ennreal_ofReal
  have hz_norm : ‖z‖ = Γ ^ 2 := by
    dsimp only [z]
    rw [kadenSpiralParam_two_thirds Γ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg Γ), Complex.norm_exp_I_mul_ofReal, mul_one]
  have hpre : Ioi (0 : ℝ) ∩ y ⁻¹' E = Ioo 0 ((Γ - ε) ^ 2) ∪ Ioi ((Γ + ε) ^ 2) := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_preimage, E, mem_union, Metric.mem_ball,
      Metric.mem_closedBall, mem_compl_iff, not_le, dist_zero_right, mem_Ioo]
    refine ⟨fun ⟨hs0, hm⟩ ↦ ?_, ?_⟩
    · rw [norm_kadenSpiralRadiusParam (2 / 3) 1 hs0.le] at hm
      exact hm.imp (fun hlt ↦ ⟨hs0, hlt⟩) id
    · rintro (⟨hs0, hlt⟩ | hgt)
      · exact ⟨hs0, Or.inl (by rwa [norm_kadenSpiralRadiusParam (2 / 3) 1 hs0.le])⟩
      · have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg _) hgt
        exact ⟨hs0, Or.inr (by rwa [norm_kadenSpiralRadiusParam (2 / 3) 1 hs0.le])⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) ((Γ - ε) ^ 2)) (Ioi ((Γ + ε) ^ 2)) := by
    rw [Set.disjoint_left]; intro s hs1 hs2
    have hlt : (Γ - ε) ^ 2 < (Γ + ε) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    linarith [hs1.2, show (Γ + ε) ^ 2 < s from hs2]
  have hdens_eq : ∀ {s : ℝ}, 0 < s → kadenDensity (2 / 3) s = (1 / 2) * s ^ (-1 / 2 : ℝ) := by
    intro s _; rw [kadenDensity_def]; norm_num
  have hpull_norm : ∀ {t : ℝ}, 0 < t →
      ‖|(2 : ℕ) * t ^ (2 - 1)| • (kadenDensity (2 / 3) (t ^ 2) • ker (y (t ^ 2)))‖ =
        (1 / (2 * Real.pi)) / ‖z - y (t ^ 2)‖ := by
    intro t ht0
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_abs, abs_deriv_sq ht0,
      hdens_eq (sq_pos_of_pos ht0), Real.norm_of_nonneg (by positivity),
      rpow_sq_neg_half ht0, norm_biotSavart_ker]
    field_simp [ht0.ne']
  have hint_s_pieces :
      IntegrableOn (fun s : ℝ ↦ kadenDensity (2 / 3) s • ker (y s))
        (Ioo 0 ((Γ - ε) ^ 2) ∪ Ioi ((Γ + ε) ^ 2)) := by
    have hm_pull : Measurable (fun t : ℝ ↦
        |(2 : ℕ) * t ^ (2 - 1)| • (kadenDensity (2 / 3) (t ^ 2) • ker (y (t ^ 2)))) := by
      have := measurable_kadenDensity_two_thirds; fun_prop
    refine IntegrableOn.union ?_ ?_
    · rw [← sq_image_Ioo (show 0 < Γ - ε by linarith),
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
          (fun t₁ (ht₁ : t₁ ∈ Ioo 0 (Γ - ε)) t₂ (ht₂ : t₂ ∈ Ioo 0 (Γ - ε)) h ↦
            (sq_eq_sq₀ ht₁.1.le ht₂.1.le).mp h)]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
          IntegrableOn (fun _ : ℝ ↦ (1 / (2 * Real.pi)) / (Γ ^ 2 - (Γ - ε) ^ 2))
            (Ioo 0 (Γ - ε))).mono' hm_pull.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hy_norm : ‖y (t ^ 2)‖ = t ^ 2 := norm_kadenSpiralRadiusParam (2 / 3) 1 (sq_nonneg t)
      have hgap : Γ ^ 2 - (Γ - ε) ^ 2 ≤ ‖z - y (t ^ 2)‖ := by
        have htri : ‖z‖ - ‖y (t ^ 2)‖ ≤ ‖z - y (t ^ 2)‖ := norm_sub_norm_le z (y (t ^ 2))
        have hsq_lt : t ^ 2 ≤ (Γ - ε) ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
        linarith
      have hgap_pos : 0 < Γ ^ 2 - (Γ - ε) ^ 2 := by
        have hlt : (Γ - ε) ^ 2 < Γ ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
        linarith
      rw [hpull_norm ht.1]
      exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)) hgap_pos hgap
    · rw [← sq_image_Ioi (show 0 ≤ Γ + ε by linarith),
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
          (fun t₁ (ht₁ : t₁ ∈ Ioi (Γ + ε)) t₂ (ht₂ : t₂ ∈ Ioi (Γ + ε)) h ↦
            (sq_eq_sq₀ (by linarith [show Γ + ε < t₁ from ht₁])
              (by linarith [show Γ + ε < t₂ from ht₂])).mp h)]
      let c : ℝ := ((Γ + ε) ^ 2 - Γ ^ 2) / (Γ + ε) ^ 2
      have hc : 0 < c := by
        have hsq_lt : Γ ^ 2 < (Γ + ε) ^ 2 := pow_lt_pow_left₀ (by linarith) hΓ.le (by decide)
        dsimp only [c]; positivity
      let C : ℝ := (1 / (2 * Real.pi)) / c
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by positivity)).const_mul C).mono' hm_pull.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [show Γ + ε < t from ht]
      have hy_norm : ‖y (t ^ 2)‖ = t ^ 2 := norm_kadenSpiralRadiusParam (2 / 3) 1 (sq_nonneg t)
      have hgap : c * t ^ 2 ≤ ‖z - y (t ^ 2)‖ := by
        have htri : ‖y (t ^ 2)‖ - ‖z‖ ≤ ‖z - y (t ^ 2)‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le (y (t ^ 2)) z
        have hlin : c * t ^ 2 ≤ t ^ 2 - Γ ^ 2 := by
          dsimp only [c]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hsq_le : (Γ + ε) ^ 2 ≤ t ^ 2 :=
            pow_le_pow_left₀ (by linarith) (le_of_lt ht) 2
          nlinarith [sq_nonneg Γ]
        linarith
      rw [hpull_norm ht0, div_le_iff₀ (lt_of_lt_of_le (by positivity) hgap)]
      have ht_rpow : t ^ (-2 : ℝ) * t ^ 2 = 1 := by
        rw [← Real.rpow_two t, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
      calc
        1 / (2 * Real.pi) = C * (c * t ^ 2) * t ^ (-2 : ℝ) := by
          rw [show C * (c * t ^ 2) * t ^ (-2 : ℝ) =
              ((1 / (2 * Real.pi)) / c * c) * (t ^ (-2 : ℝ) * t ^ 2) by dsimp only [C]; ring,
            div_mul_cancel₀ _ hc.ne', ht_rpow, mul_one]
        _ ≤ C * ‖z - y (t ^ 2)‖ * t ^ (-2 : ℝ) := by gcongr
        _ = C * t ^ (-2 : ℝ) * ‖z - y (t ^ 2)‖ := by ring
  have hint_E : IntegrableOn ker E (kadenVorticityMeasure (2 / 3) 1) := by
    rw [kadenVorticityMeasure_def]
    change Integrable ker ((Measure.map y μ_rad).restrict E)
    rw [Measure.restrict_map hy_meas hE_meas,
      integrable_map_measure hker_meas.aestronglyMeasurable hy_meas.aemeasurable]
    change IntegrableOn (ker ∘ y) (y ⁻¹' E) ((volume.restrict (Ioi (0 : ℝ))).withDensity ρ)
    rw [IntegrableOn, restrict_withDensity (hy_meas hE_meas),
      Measure.restrict_restrict (hy_meas hE_meas), Set.inter_comm, hpre,
      integrable_withDensity_iff_integrable_smul' hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_s_pieces.congr_fun (fun s hs ↦ ?_) (measurableSet_Ioo.union measurableSet_Ioi)
    have hs0 : 0 < s := hs.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt (sq_nonneg _) h2)
    dsimp only [Function.comp_apply, ρ]
    rw [ENNReal.toReal_ofReal (by rw [hdens_eq hs0]; positivity)]
  let L_re : ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ) (kadenTwoThirdsNormal Γ) ∘L
        Complex.conjCLE.toContinuousLinearMap)
  have hL_apply : ∀ w : ℂ, L_re w = (kadenTwoThirdsNormal Γ * star w).re := fun _ ↦ rfl
  change L_re (∫ u in E, ker u ∂kadenVorticityMeasure (2 / 3) 1) = _
  have hcomm :
      L_re (∫ u in E, ker u ∂kadenVorticityMeasure (2 / 3) 1) =
        ∫ u in E, L_re (ker u) ∂kadenVorticityMeasure (2 / 3) 1 :=
    (L_re.integral_comp_comm (μ := (kadenVorticityMeasure (2 / 3) 1).restrict E) hint_E).symm
  rw [hcomm]
  have hmap_int :
      (∫ u in E, L_re (ker u) ∂kadenVorticityMeasure (2 / 3) 1) =
        ∫ s in Ioo 0 ((Γ - ε) ^ 2) ∪ Ioi ((Γ + ε) ^ 2),
          (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s := by
    rw [kadenVorticityMeasure_def]
    change (∫ u in E, L_re (ker u) ∂Measure.map y μ_rad) = _
    rw [setIntegral_map hE_meas
      (L_re.continuous.comp_aestronglyMeasurable hker_meas.aestronglyMeasurable)
      hy_meas.aemeasurable]
    change (∫ s in y ⁻¹' E, L_re (ker (y s)) ∂(volume.restrict (Ioi (0 : ℝ))).withDensity ρ) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ (hy_meas hE_meas)]
    change (∫ s, (ρ s).toReal • L_re (ker (y s))
      ∂((volume.restrict (Ioi (0 : ℝ))).restrict (y ⁻¹' E))) = _
    rw [Measure.restrict_restrict (hy_meas hE_meas), Set.inter_comm, hpre]
    refine setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioi) fun s hs ↦ ?_
    have hs0 : 0 < s := hs.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt (sq_nonneg _) h2)
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal (by rw [hdens_eq hs0]; positivity), smul_eq_mul, hL_apply]
    dsimp only [ker]
    rw [re_normal_mul_star_biotSavart_kernel Γ (y s), hdens_eq hs0, kadenRadialNormalIntegrand_def]
    dsimp only [z, y]; ring
  rw [hmap_int]
  have hint_real :
      IntegrableOn (fun s : ℝ ↦ (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s)
        (Ioo 0 ((Γ - ε) ^ 2) ∪ Ioi ((Γ + ε) ^ 2)) := by
    have hm : Measurable
        (fun s : ℝ ↦ (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s) := by
      rw [show (fun s : ℝ ↦ (1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s) =
          fun s ↦ (1 / (4 * Real.pi)) *
            (-(Complex.I * kadenTwoThirdsNormal Γ *
              (star z - star (y s))).re / ‖z - y s‖ ^ 2 * s ^ (-1 / 2 : ℝ)) by
        ext s; rw [kadenRadialNormalIntegrand_def]]
      fun_prop
    refine Integrable.mono' (hint_s_pieces.norm.const_mul (‖kadenTwoThirdsNormal Γ‖ + 1))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioi)] with s hs
    have hs0 : 0 < s := hs.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt (sq_nonneg _) h2)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by rw [hdens_eq hs0]; positivity),
      hdens_eq hs0, kadenRadialNormalIntegrand_def, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1 / (4 * Real.pi) by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hre_le :
        |-(Complex.I * kadenTwoThirdsNormal Γ * (star z - star (y s))).re / ‖z - y s‖ ^ 2| ≤
          ‖kadenTwoThirdsNormal Γ‖ * ‖ker (y s)‖ * (2 * Real.pi) := by
      by_cases hzy : z = y s
      · rw [hzy, sub_self, mul_zero, Complex.zero_re, neg_zero, zero_div, abs_zero]
        positivity
      · have hw_ne : ‖z - y s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy)
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖z - y s‖), norm_biotSavart_ker]
        have hre_bound : |(Complex.I * kadenTwoThirdsNormal Γ * (star z - star (y s))).re| ≤
            ‖kadenTwoThirdsNormal Γ‖ * ‖z - y s‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, ← star_sub, norm_star])
        calc
          |(Complex.I * kadenTwoThirdsNormal Γ * (star z - star (y s))).re| / ‖z - y s‖ ^ 2 ≤
              (‖kadenTwoThirdsNormal Γ‖ * ‖z - y s‖) / ‖z - y s‖ ^ 2 :=
            div_le_div_of_nonneg_right hre_bound (sq_nonneg _)
          _ = ‖kadenTwoThirdsNormal Γ‖ * ((1 / (2 * Real.pi)) / ‖z - y s‖) * (2 * Real.pi) := by
            field_simp [hw_ne, Real.pi_ne_zero]
    calc
      1 / (4 * Real.pi) *
          (|-(Complex.I * kadenTwoThirdsNormal Γ * (star z - star (y s))).re / ‖z - y s‖ ^ 2| *
            s ^ (-1 / 2 : ℝ)) ≤
          1 / (4 * Real.pi) *
            (‖kadenTwoThirdsNormal Γ‖ * ‖ker (y s)‖ * (2 * Real.pi) * s ^ (-1 / 2 : ℝ)) := by
        gcongr
      _ = ‖kadenTwoThirdsNormal Γ‖ * (1 / 2 * s ^ (-1 / 2 : ℝ) * ‖ker (y s)‖) := by
        field_simp [Real.pi_ne_zero]; ring
      _ ≤ (‖kadenTwoThirdsNormal Γ‖ + 1) * (1 / 2 * s ^ (-1 / 2 : ℝ) * ‖ker (y s)‖) := by
        gcongr; linarith
  have hint_parts := integrableOn_union.mp hint_real
  rw [setIntegral_union hdisj measurableSet_Ioi hint_parts.1 hint_parts.2,
    integral_kadenRadialNormalIntegrand_Ioo (show 0 < Γ - ε by linarith),
    integral_kadenRadialNormalIntegrand_Ioi (show 0 < Γ + ε by linarith), mul_add]

/-- Convergence of the truncated normal Biot–Savart integral along `kadenVorticityMeasure (2 / 3) 1`
to `kadenNormalVelocityPV Γ` as $\varepsilon \to 0^+$. -/
theorem tendsto_kadenVorticityMeasure_normal_biotSavart {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto
      (fun ε : ℝ ↦
        (kadenTwoThirdsNormal Γ *
          star (∫ y in Metric.ball (0 : ℂ) ((Γ - ε) ^ 2) ∪
              (Metric.closedBall (0 : ℂ) ((Γ + ε) ^ 2))ᶜ,
            (Complex.I / (2 * Real.pi)) *
              (star (kadenSpiralParam (2 / 3) Γ 1) - star y)⁻¹
            ∂kadenVorticityMeasure (2 / 3) 1)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (kadenNormalVelocityPV Γ)) := by
  have hpv := (hasCauchyPVPos_kadenNormalVelocityPV hΓ).tendsto
  have h1 := hpv.const_mul (1 / (2 * Real.pi))
  rw [show (1 / (2 * Real.pi)) * (2 * Real.pi * kadenNormalVelocityPV Γ) =
    kadenNormalVelocityPV Γ by field_simp [Real.pi_ne_zero]] at h1
  refine Tendsto.congr' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT hΓ] with ε hε
  exact (kadenVorticityMeasure_normal_biotSavart_truncated hΓ hε.1 hε.2).symm

private lemma sqrt_symm_gap_bounds {Γ η : ℝ} (hΓ : 0 < Γ) (hη0 : 0 < η) (hη1 : η < Γ ^ 2) :
    let a := Real.sqrt (Γ ^ 2 - η)
    let b := Real.sqrt (Γ ^ 2 + η)
    0 < a ∧ a < Γ ∧ Γ < b ∧ a ^ 2 = Γ ^ 2 - η ∧ b ^ 2 = Γ ^ 2 + η ∧
      b < 2 * Γ - a ∧ (2 * Γ - a) - b ≤ (2 * η ^ 2) / (3 * Γ ^ 3) ∧ η / (3 * Γ) ≤ b - Γ := by
  dsimp only
  set a : ℝ := Real.sqrt (Γ ^ 2 - η)
  set b : ℝ := Real.sqrt (Γ ^ 2 + η)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha_lt : a < Γ := by
    simpa [Real.sqrt_sq hΓ.le] using
      Real.sqrt_lt_sqrt (by linarith : 0 ≤ Γ ^ 2 - η) (by linarith : Γ ^ 2 - η < Γ ^ 2)
  have hb_gt : Γ < b := by
    simpa [Real.sqrt_sq hΓ.le] using
      Real.sqrt_lt_sqrt (sq_nonneg Γ) (by linarith : Γ ^ 2 < Γ ^ 2 + η)
  have ha_sq : a ^ 2 = Γ ^ 2 - η := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = Γ ^ 2 + η := Real.sq_sqrt (by positivity)
  have hprod_sq : (a * b) ^ 2 = Γ ^ 4 - η ^ 2 := by rw [mul_pow, ha_sq, hb_sq]; ring
  have hab_lt : a * b < Γ ^ 2 := by
    nlinarith [mul_pos ha_pos (lt_trans hΓ hb_gt), sq_pos_of_pos hΓ, sq_pos_of_pos hη0]
  have hab_lt_2Γ : a + b < 2 * Γ := by
    nlinarith [ha_sq, hb_sq, mul_pos ha_pos (lt_trans hΓ hb_gt)]
  have hgap_ub : (2 * Γ - a) - b ≤ (2 * η ^ 2) / (3 * Γ ^ 3) := by
    have hnum_id : (2 * Γ - (a + b)) * (2 * Γ + a + b) * (Γ ^ 2 + a * b) = 2 * η ^ 2 := by
      nlinarith [ha_sq, hb_sq, hprod_sq]
    have hden_ge : 3 * Γ ^ 3 ≤ (2 * Γ + a + b) * (Γ ^ 2 + a * b) := by
      nlinarith [ha_pos, hb_gt, sq_pos_of_pos hΓ, mul_pos ha_pos (lt_trans hΓ hb_gt)]
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg η]
  have hb_lb : η / (3 * Γ) ≤ b - Γ := by
    have hmul : (b - Γ) * (b + Γ) = η := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨ha_pos, ha_lt, hb_gt, ha_sq, hb_sq, by linarith, hgap_ub, hb_lb⟩

/-- Agreement of the symmetric Cauchy principal value in the radial coordinate $s$ around
$s = \Gamma^2$ with `2 * Real.pi * kadenNormalVelocityPV Γ`. -/
theorem hasCauchyPVPos_kadenRadialNormalIntegrand {Γ : ℝ} (hΓ : 0 < Γ) :
    HasCauchyPVPos (fun s : ℝ ↦ (1 / 2) * kadenRadialNormalIntegrand Γ s) (Γ ^ 2)
      (2 * Real.pi * kadenNormalVelocityPV Γ) := by
  obtain ⟨δ, C, hδ_pos, hδ_half, hC_nonneg, hloc⟩ := local_principal_value_bound hΓ
  let f : ℝ → ℝ := kadenNormalVelocityIntegrand Γ
  have hf_eq : f = kadenOscillatoryIntegrand Γ := by
    ext t; exact kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand hΓ t
  have hlocal_f : ∀ h : ℝ, 0 < h → h ≤ δ → |f (Γ + h)| ≤ (1 + C * δ) / h := by
    intro h hh0 hhδ
    have hb := hloc h hh0.ne' (by rwa [abs_of_pos hh0])
    rw [← hf_eq, one_div] at hb
    have htri : |f (Γ + h)| - |1 / h| ≤ |f (Γ + h) + 1 / h| := by
      simpa using abs_sub_abs_le_abs_sub (f (Γ + h)) (-(1 / h))
    rw [one_div, abs_inv, abs_of_pos hh0] at htri
    calc
      |f (Γ + h)| ≤ h⁻¹ + C := by linarith
      _ = (1 + C * h) / h := by field_simp [hh0.ne']
      _ ≤ (1 + C * δ) / h := div_le_div_of_nonneg_right (by gcongr) hh0.le
  let η₀ : ℝ := min (Γ ^ 2) (Γ * δ)
  have hη₀_pos : 0 < η₀ := lt_min (sq_pos_of_pos hΓ) (mul_pos hΓ hδ_pos)
  rw [hasCauchyPVPos_iff]
  have hpv := (hasCauchyPVPos_kadenNormalVelocityPV hΓ).tendsto
  have hε_tend : Tendsto (fun η : ℝ ↦ Γ - Real.sqrt (Γ ^ 2 - η)) (𝓝[Ioo 0 η₀] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun η : ℝ ↦ Γ - Real.sqrt (Γ ^ 2 - η)) 0 :=
        continuousAt_const.sub ((continuous_const.sub continuous_id).sqrt.continuousAt)
      have h0 : Γ - Real.sqrt (Γ ^ 2 - 0) = 0 := by rw [sub_zero, Real.sqrt_sq hΓ.le, sub_self]
      have ht0 : Tendsto (fun η : ℝ ↦ Γ - Real.sqrt (Γ ^ 2 - η)) (𝓝[Ioo 0 η₀] 0)
          (𝓝 (Γ - Real.sqrt (Γ ^ 2 - 0))) := hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht0
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη0 : 0 < η := hη.1
      have hη_lt : η < Γ ^ 2 := lt_of_lt_of_le hη.2 (min_le_left _ _)
      have h1 : Real.sqrt (Γ ^ 2 - η) < Real.sqrt (Γ ^ 2) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [Real.sqrt_sq hΓ.le] at h1
      exact sub_pos.mpr h1
  have hmain_tend :
      Tendsto
        (fun η : ℝ ↦
          let ε := Γ - Real.sqrt (Γ ^ 2 - η)
          (∫ t in (0 : ℝ)..(Γ - ε), f t) + ∫ t in Ioi (Γ + ε), f t)
        (𝓝[Ioo 0 η₀] 0) (𝓝 (2 * Real.pi * kadenNormalVelocityPV Γ)) :=
    hpv.comp hε_tend
  let Crem : ℝ := (2 * Γ * (1 + C * δ)) / Γ ^ 3
  have hrem_bound : ∀ η ∈ Ioo (0 : ℝ) η₀,
      ‖∫ t in Real.sqrt (Γ ^ 2 + η)..(2 * Γ - Real.sqrt (Γ ^ 2 - η)), f t‖ ≤ Crem * η := by
    intro η hη
    have hη0 : 0 < η := hη.1
    have hη_le2 : η < Γ * δ := lt_of_lt_of_le hη.2 (min_le_right _ _)
    obtain ⟨ha_pos, _, hb_gt, ha_sq, _, hb_lt_end, hgap_ub, hb_lb⟩ :=
      sqrt_symm_gap_bounds hΓ hη0 (lt_of_lt_of_le hη.2 (min_le_left _ _))
    set a : ℝ := Real.sqrt (Γ ^ 2 - η)
    set b : ℝ := Real.sqrt (Γ ^ 2 + η)
    have hε_le_δ : Γ - a ≤ δ := by
      have hmul : (Γ - a) * (Γ + a) = η := by nlinarith
      rw [show Γ - a = η / (Γ + a) from (eq_div_iff (show Γ + a ≠ 0 by positivity)).mpr hmul,
        div_le_iff₀ (by positivity)]
      nlinarith
    have hf_bound : ∀ t ∈ Ioc b (2 * Γ - a), ‖f t‖ ≤ (3 * Γ * (1 + C * δ)) / η := by
      intro t ht
      rw [Real.norm_eq_abs]
      have h1 := hlocal_f (t - Γ) (sub_pos.mpr (lt_trans hb_gt ht.1)) (by linarith [ht.2])
      rw [add_sub_cancel] at h1
      calc
        |f t| ≤ (1 + C * δ) / (t - Γ) := h1
        _ ≤ (1 + C * δ) / (η / (3 * Γ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [ht.1])
        _ = (3 * Γ * (1 + C * δ)) / η := by field_simp [hη0.ne', hΓ.ne']
    calc
      ‖∫ t in b..(2 * Γ - a), f t‖ ≤ ((3 * Γ * (1 + C * δ)) / η) * |(2 * Γ - a) - b| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hb_lt_end.le] at ht; exact hf_bound t ht
      _ = ((3 * Γ * (1 + C * δ)) / η) * ((2 * Γ - a) - b) := by
        rw [abs_of_pos (sub_pos.mpr hb_lt_end)]
      _ ≤ ((3 * Γ * (1 + C * δ)) / η) * ((2 * η ^ 2) / (3 * Γ ^ 3)) :=
        mul_le_mul_of_nonneg_left hgap_ub (by positivity)
      _ = Crem * η := by dsimp only [Crem]; field_simp [hη0.ne', hΓ.ne']
  have hrem_tend :
      Tendsto
        (fun η : ℝ ↦ ∫ t in Real.sqrt (Γ ^ 2 + η)..(2 * Γ - Real.sqrt (Γ ^ 2 - η)), f t)
        (𝓝[Ioo 0 η₀] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ by
          simpa only [sub_zero] using hrem_bound η hη)
        (by simpa using (tendsto_const_nhds.mul continuousAt_id.tendsto :
          Tendsto (fun η : ℝ ↦ Crem * η) (𝓝 0) (𝓝 (Crem * 0))).mono_left nhdsWithin_le_nhds))
  have hsplit : ∀ η ∈ Ioo (0 : ℝ) η₀,
      (∫ s in (0 : ℝ)..(Γ ^ 2 - η), (1 / 2) * kadenRadialNormalIntegrand Γ s) +
          ∫ s in Ioi (Γ ^ 2 + η), (1 / 2) * kadenRadialNormalIntegrand Γ s =
        ((∫ t in (0 : ℝ)..(Γ - (Γ - Real.sqrt (Γ ^ 2 - η))), f t) +
          ∫ t in Ioi (Γ + (Γ - Real.sqrt (Γ ^ 2 - η))), f t) +
        ∫ t in Real.sqrt (Γ ^ 2 + η)..(2 * Γ - Real.sqrt (Γ ^ 2 - η)), f t := by
    intro η hη
    obtain ⟨ha_pos, ha_lt, hb_gt, ha_sq, hb_sq, hb_lt_end, _, _⟩ :=
      sqrt_symm_gap_bounds hΓ hη.1 (lt_of_lt_of_le hη.2 (min_le_left _ _))
    set a : ℝ := Real.sqrt (Γ ^ 2 - η)
    set b : ℝ := Real.sqrt (Γ ^ 2 + η)
    have hhalf_eq :
        (fun s : ℝ ↦ (1 / 2) * kadenRadialNormalIntegrand Γ s) =
          fun s ↦ (2 * Real.pi) * ((1 / (4 * Real.pi)) * kadenRadialNormalIntegrand Γ s) := by
      ext s; field_simp [Real.pi_ne_zero]; ring
    have ht_tail :
        (∫ t in Ioi b, f t) = (∫ t in b..(2 * Γ - a), f t) + ∫ t in Ioi (2 * Γ - a), f t := by
      rw [← Ioc_union_Ioi_eq_Ioi hb_lt_end.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (by rw [hf_eq]
              exact (intervalIntegrable_kadenOscillatoryIntegrand_right hΓ hb_gt hb_lt_end.le).1)
          (by rw [hf_eq, show 2 * Γ - a = Γ + (Γ - a) by ring]
              exact integrableOn_kadenOscillatoryIntegrand_Ioi hΓ (sub_pos.mpr ha_lt)),
        intervalIntegral.integral_of_le hb_lt_end.le]
    rw [← ha_sq, ← hb_sq, intervalIntegral.integral_of_le (sq_nonneg a),
      integral_Ioc_eq_integral_Ioo, hhalf_eq,
      MeasureTheory.integral_const_mul (2 * Real.pi),
      MeasureTheory.integral_const_mul (2 * Real.pi),
      integral_kadenRadialNormalIntegrand_Ioo (Γ := Γ) ha_pos,
      integral_kadenRadialNormalIntegrand_Ioi (Γ := Γ) (lt_trans hΓ hb_gt), ht_tail,
      show Γ - (Γ - a) = a by ring, show Γ + (Γ - a) = 2 * Γ - a by ring]
    field_simp [Real.pi_ne_zero]; ring
  have htend_ioo :
      Tendsto
        (fun η : ℝ ↦
          (∫ s in (0 : ℝ)..(Γ ^ 2 - η), (1 / 2) * kadenRadialNormalIntegrand Γ s) +
            ∫ s in Ioi (Γ ^ 2 + η), (1 / 2) * kadenRadialNormalIntegrand Γ s)
        (𝓝[Ioo 0 η₀] 0) (𝓝 (2 * Real.pi * kadenNormalVelocityPV Γ)) :=
    Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun η hη ↦ (hsplit η hη).symm)
      (by simpa using hmain_tend.add hrem_tend)
  rw [nhdsWithin_Ioo_eq_nhdsGT hη₀_pos] at htend_ioo
  refine ⟨sq_pos_of_pos hΓ, ?_, htend_ioo⟩
  filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η hη
  obtain ⟨ha_pos, ha_lt, hb_gt, ha_sq, hb_sq, _, _, _⟩ :=
    sqrt_symm_gap_bounds hΓ hη.1 (lt_of_lt_of_le hη.2 (min_le_left _ _))
  have hmul_eq : ∀ t : ℝ, 0 < t →
      |(2 : ℕ) * t ^ (2 - 1)| • ((1 / 2) * kadenRadialNormalIntegrand Γ (t ^ 2)) =
        kadenOscillatoryIntegrand Γ t := by
    intro t ht
    rw [smul_eq_mul, abs_deriv_sq ht,
      show 2 * t * ((1 / 2) * kadenRadialNormalIntegrand Γ (t ^ 2)) =
        t * kadenRadialNormalIntegrand Γ (t ^ 2) by ring,
      t_mul_kadenRadialNormalIntegrand_sq ht,
      kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand hΓ t]
  refine ⟨?_, ?_⟩
  · rw [← ha_sq, intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg _),
      ← sq_image_Ioo ha_pos,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
        (fun _ h₁ _ h₂ h ↦ (sq_eq_sq₀ h₁.1.le h₂.1.le).mp h)]
    exact ((intervalIntegrable_kadenOscillatoryIntegrand_left hΓ ha_pos.le ha_lt).1.mono_set
      Ioo_subset_Ioc_self).congr_fun (fun t ht ↦ (hmul_eq t ht.1).symm) measurableSet_Ioo
  · rw [← hb_sq, ← sq_image_Ioi (lt_trans hΓ hb_gt).le,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
        (fun _ h₁ _ h₂ h ↦ (sq_eq_sq₀ (lt_trans (lt_trans hΓ hb_gt) h₁).le
          (lt_trans (lt_trans hΓ hb_gt) h₂).le).mp h)]
    have hint_b :
        IntegrableOn (kadenOscillatoryIntegrand Γ) (Ioi (Real.sqrt (Γ ^ 2 + η))) := by
      rw [show Real.sqrt (Γ ^ 2 + η) = Γ + (Real.sqrt (Γ ^ 2 + η) - Γ) by ring]
      exact integrableOn_kadenOscillatoryIntegrand_Ioi hΓ (sub_pos.mpr hb_gt)
    exact hint_b.congr_fun
      (fun t ht ↦ (hmul_eq t (lt_trans (lt_trans hΓ hb_gt) ht)).symm) measurableSet_Ioi

/-- Normal velocity matching characterization at $\mu = 2/3$: for $\Gamma > 0$, the
principal-value normal velocity matching condition $n \cdot (w - \frac{2}{3} z)|_{\Sigma_1} = 0$
holds if and only if `kadenOscillatoryPVIntegral Γ = 1 / Real.pi`. -/
theorem kaden_velocity_matching_iff_pv_integral {Γ : ℝ} (hΓ : 0 < Γ) :
    kadenNormalVelocityPV Γ -
        (kadenTwoThirdsNormal Γ *
          star ((2 / 3 : ℂ) * kadenSpiralParam (2 / 3) Γ 1)).re = 0 ↔
      kadenOscillatoryPVIntegral Γ = 1 / Real.pi := by
  rw [kaden_normal_dot_kadenProfilePV hΓ, kaden_normal_dot_two_thirds_mul_self hΓ, sub_eq_zero]

end Papers.arxiv_2305_15356
