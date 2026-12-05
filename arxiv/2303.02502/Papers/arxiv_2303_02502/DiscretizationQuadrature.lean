module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTiling

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Near-Origin Quadrature Bounds and Non-Criticality Counterexample

Second part of `\label{lem:ballorig}` (`|\tilde{A}_r - \tilde{A}_r^h|`) across `p = 2`,
`3 < p`, `2 ≤ p ≤ 3`, and `1 < p < 2`, together with the `1D` subquadratic shell counterexample
`not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit` under standard Lean axioms.

## Main declarations

* `not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`: `1D` `p = 3 / 2` counterexample
  showing the `O(r^{p+d-1} h)` ball-vs-tiling error in `\label{lem:ballorig}` requires
  non-vanishing gradient when `1 < p < 2`.
* `abs_tilingBallIntegral_sub_discreteBallSum_two_le`,
  `abs_tilingBallIntegral_sub_discreteBallSum_le`: near-origin ball quadrature error bounds.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  `\label{lem:ballorig}`, `\label{difTilde}`.

## Formalization notes

* In the subquadratic range `1 < p < 2`, the `O(r^{p+d-1} h)` shell error in `\label{lem:ballorig}`
  requires non-vanishing gradient (`0 < gradInfNorm`) as formalized by
  `not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

section NearOriginQuadrature

variable {d : ℕ}

/-- Discrepancy counterexample in dimension `d = 1` at `p = 3 / 2`: for `φ(z) = sin(z_0)^2` on
`ball 0 (1 / 2)`, `φ` belongs to `C_b^4(ball 0 (1 / 2))` and is globally bounded and smooth, yet
`|symmBallIntegral (3 / 2) φ r 0 - tilingBallIntegral (3 / 2) φ h r 0|` fails `O(r^{p+d-1} h) =
O(r^{3/2} h)` along `h = r / 4` as `r → 0⁺` because `∇ φ 0 = 0` (`O(r^2) ≠ O(r^{5/2})`). -/
theorem not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let φ : E₁ → ℝ := fun z ↦ Real.sin (z 0) ^ 2
    IsBoundedContDiffOn 4 (Metric.ball (0 : E₁) (1 / 2)) φ ∧
      BddAbove ((fun z : E₁ ↦ |φ z|) '' Set.univ) ∧
      ¬ ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < (1 / 2 : ℝ) / (2 * (1 + Real.sqrt (1 : ℕ) / 8)) →
        0 < h → h ≤ r / 4 →
          |symmBallIntegral (3 / 2) φ r 0 - tilingBallIntegral (3 / 2) φ h r 0| ≤
            C * r ^ ((3 / 2 : ℝ) + (1 : ℝ) - 1) * h := by
  intro E₁ φ
  let L : E₁ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hLy_eq : ∀ y : E₁, L y = y 0 := fun _ ↦ rfl
  refine ⟨isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball
    ((Real.contDiff_sin.comp L.contDiff).pow 2),
    ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp [φ]; rw [abs_of_nonneg (sq_nonneg _)]
           nlinarith [Real.sin_sq_le_one (z 0)]⟩, ?_⟩
  rintro ⟨C, hC_pos, hbd⟩
  let r₀ : ℝ := min (1 / 16 : ℝ) ((1 / (128 * C)) ^ (2 : ℝ))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let h₀ : ℝ := r₀ / 4
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; positivity
  have hr₀_lt : r₀ < (1 / 2 : ℝ) / (2 * (1 + Real.sqrt (1 : ℕ) / 8)) := by
    rw [Nat.cast_one, Real.sqrt_one]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hspec := hbd hr₀_pos hr₀_lt hh₀_pos le_rfl
  have hnorm1 : ∀ y : E₁, ‖y‖ = |y 0| := fun y ↦ by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have htiling : tilingBall (d := 1) h₀ r₀ =
      {y : E₁ | -(7 / 8 : ℝ) * r₀ ≤ y 0 ∧ y 0 < (7 / 8 : ℝ) * r₀} := by
    ext y; rw [mem_tilingBall_iff]; constructor
    · rintro ⟨α, hαS, hyα⟩
      have hα_lt := mem_ball_zero_iff.mp ((mem_gridBallFinset_iff hh₀_pos).mp hαS)
      have hα_abs : |(α 0 : ℝ)| < 4 := by
        have h1 : |h₀ * (α 0 : ℝ)| ≤ ‖gridPoint h₀ α‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gridPoint h₀ α) 0
        rw [abs_mul, abs_of_pos hh₀_pos] at h1; dsimp [h₀] at h1; nlinarith
      have hlt4 : α 0 < 4 := by exact_mod_cast (abs_lt.mp hα_abs).2
      have hgt4 : -4 < α 0 := by exact_mod_cast (abs_lt.mp hα_abs).1
      have h1 : (α 0 : ℝ) ≤ 3 := by exact_mod_cast (by omega : α 0 ≤ 3)
      have h2 : (-3 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast (by omega : -3 ≤ α 0)
      have hy0 := hyα 0; dsimp [h₀] at hy0; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := 1) hh₀_pos).symm ▸ mem_univ y)
      refine ⟨α, (mem_gridBallFinset_iff hh₀_pos).mpr (mem_ball_zero_iff.mpr ?_), hyα⟩
      have hy0 := hyα 0; dsimp [h₀] at hy0
      have hlt4 : α 0 < 4 := by
        by_contra hge; push Not at hge
        have : (4 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast hge
        nlinarith
      have hgt4 : -4 < α 0 := by
        by_contra hle; push Not at hle
        have : (α 0 : ℝ) ≤ -4 := by exact_mod_cast hle
        nlinarith
      have habs3 : |(α 0 : ℝ)| ≤ 3 := abs_le.mpr
        ⟨by exact_mod_cast (by omega : -3 ≤ α 0), by exact_mod_cast (by omega : α 0 ≤ 3)⟩
      rw [norm_gridPoint, abs_of_pos hh₀_pos, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.sqrt_sq_eq_abs]; dsimp [h₀]; nlinarith
  have hball_eq : Metric.ball (0 : E₁) r₀ = {y : E₁ | -r₀ < y 0 ∧ y 0 < r₀} := by
    ext y; rw [mem_ball_zero_iff, hnorm1 y, mem_ofPred_eq]; exact abs_lt
  have htiling_sub : tilingBall (d := 1) h₀ r₀ ⊆ Metric.ball (0 : E₁) r₀ := fun y hy ↦ by
    rw [htiling] at hy; rw [hball_eq]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let g : E₁ → ℝ := fun y ↦ pLaplaceVec (3 / 2) (φ (0 + y) - φ 0) +
    pLaplaceVec (3 / 2) (φ (0 - y) - φ 0)
  have hg_val : ∀ y : E₁, g y = 2 * |Real.sin (L y)| := fun y ↦ by
    have hp : φ (0 + y) - φ 0 = Real.sin (L y) ^ 2 := by rw [hLy_eq, zero_add]; dsimp [φ]; simp
    have hm : φ (0 - y) - φ 0 = Real.sin (L y) ^ 2 := by
      rw [hLy_eq, zero_sub]; dsimp [φ]; rw [PiLp.neg_apply, Real.sin_neg]; simp
    dsimp [g]; rw [hp, hm, pLaplaceVec_real_of_nonneg (by norm_num) (sq_nonneg _),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]; ring
  have hg_int : IntegrableOn g (Metric.ball (0 : E₁) r₀) volume :=
    ((show Continuous g by rw [show g = fun y ↦ 2 * |Real.sin (L y)| from funext hg_val]; fun_prop)
      |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).mono_set
      Metric.ball_subset_closedBall
  have hdiff_eq : symmBallIntegral (3 / 2) φ r₀ 0 - tilingBallIntegral (3 / 2) φ h₀ r₀ 0 =
      (1 / 2) * ∫ y in Metric.ball (0 : E₁) r₀ \ tilingBall h₀ r₀, g y := by
    rw [symmBallIntegral_def, tilingBallIntegral_def, ← mul_sub]; congr 1
    have hu := setIntegral_union disjoint_sdiff_self_right
      (isOpen_ball.measurableSet.diff (measurableSet_tilingBall h₀ r₀))
      (hg_int.mono_set htiling_sub) (hg_int.mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel htiling_sub] at hu; dsimp [g] at hu ⊢; linarith
  let S_hi : Set E₁ := {y : E₁ | (7 / 8 : ℝ) * r₀ ≤ y 0 ∧ y 0 < r₀}
  have hS_meas : MeasurableSet S_hi :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hS_sub : S_hi ⊆ Metric.ball (0 : E₁) r₀ \ tilingBall h₀ r₀ := fun y hy ↦ by
    rw [Set.mem_sdiff, hball_eq, htiling]
    exact ⟨⟨by linarith [hy.1], hy.2⟩, fun h ↦ by linarith [hy.1, h.2]⟩
  have hS_vol : (volume : Measure E₁).real S_hi = r₀ / 8 := by
    have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → E₁) ⁻¹' S_hi =
        Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico ((7 / 8 : ℝ) * r₀) r₀) := by
      ext z; simp only [S_hi, mem_preimage, mem_univ_pi, Fin.forall_fin_one, Set.mem_Ico]; rfl
    rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
      hS_meas.nullMeasurableSet, hpre, Real.volume_pi_Ico]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      show r₀ - (7 / 8 : ℝ) * r₀ = r₀ / 8 by ring]
    exact ENNReal.toReal_ofReal (by positivity)
  have hg_lo : ∀ y ∈ S_hi, (3 / 4 : ℝ) * r₀ ≤ g y := fun y hy ↦ by
    rw [hg_val]; change (3 / 4 : ℝ) * r₀ ≤ 2 * |Real.sin (y 0)|
    have hy_pos : 0 < y 0 := by linarith [hy.1]
    have hy_le1 : y 0 ≤ 1 := hy.2.le.trans ((min_le_left _ _).trans (by norm_num))
    have hsin : y 0 / 2 ≤ Real.sin (y 0) := by
      have := Real.sin_gt_sub_cube hy_pos; nlinarith [sq_nonneg (y 0)]
    rw [abs_of_nonneg (by linarith)]; linarith [hy.1]
  have hint_ge : (3 / 64 : ℝ) * r₀ ^ 2 ≤
      |symmBallIntegral (3 / 2) φ r₀ 0 - tilingBallIntegral (3 / 2) φ h₀ r₀ 0| := by
    rw [hdiff_eq]
    have h1 := setIntegral_mono_on (integrableOn_const
      ((measure_mono (hS_sub.trans sdiff_subset)).trans_lt measure_ball_lt_top).ne)
      (hg_int.mono_set (hS_sub.trans sdiff_subset)) hS_meas hg_lo
    rw [setIntegral_const, smul_eq_mul, hS_vol] at h1
    have h2 := setIntegral_mono_set (hg_int.mono_set sdiff_subset)
      (ae_of_all _ fun y ↦ by rw [hg_val]; positivity) (ae_of_all _ hS_sub)
    exact (by nlinarith : (3 / 64 : ℝ) * r₀ ^ 2 ≤ _).trans (le_abs_self _)
  have hr₀_sqrt : r₀ ^ (1 / 2 : ℝ) ≤ 1 / (128 * C) :=
    (Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have hpow : r₀ ^ ((3 / 2 : ℝ) + (1 : ℝ) - 1) = r₀ ^ (1 / 2 : ℝ) * r₀ := by
    have h1 := (Real.rpow_add hr₀_pos (1 / 2) 1).symm; rw [Real.rpow_one] at h1
    exact (congrArg (r₀ ^ ·) (by ring : (3 / 2 : ℝ) + 1 - 1 = 1 / 2 + 1)).trans h1.symm
  have hrhs_le : C * r₀ ^ ((3 / 2 : ℝ) + (1 : ℝ) - 1) * h₀ ≤ r₀ ^ 2 / 512 := by
    rw [hpow]; dsimp [h₀]
    calc C * (r₀ ^ (1 / 2 : ℝ) * r₀) * (r₀ / 4) = (C / 4) * (r₀ ^ (1 / 2 : ℝ) * r₀ ^ 2) := by ring
      _ ≤ (C / 4) * ((1 / (128 * C)) * r₀ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hr₀_sqrt (sq_nonneg r₀)) (by positivity)
      _ = r₀ ^ 2 / 512 := by field_simp [hC_pos.ne']; ring
  nlinarith [sq_pos_of_pos hr₀_pos, hint_ge.trans hspec, hrhs_le]

private theorem gridCube_zero_ball_bounds {x₀ x : EuclideanSpace ℝ (Fin d)} {R r h : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hh0 : 0 < h) (hh_le : h ≤ r / 4)
    (hrR : r < R / (2 * (1 + Real.sqrt d / 8))) {α : Fin d → ℤ}
    (hα : α ∈ gridBallFinset (d := d) h r) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ gridCube (d := d) h 0) :
    r + (Real.sqrt d / 2) * h ≤ (1 + Real.sqrt d / 8) * r ∧
      |φ (x + gridPoint h α) - φ x| ≤ (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * r ∧
      |φ (x + gridPoint h α + z) - φ (x + gridPoint h α)| ≤
        (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * ((Real.sqrt d / 2) * h) ∧
      |φ (x + gridPoint h α - z) - φ (x + gridPoint h α)| ≤
        (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * ((Real.sqrt d / 2) * h) ∧
      |(φ (x + gridPoint h α + z) - φ (x + gridPoint h α)) +
        (φ (x + gridPoint h α - z) - φ (x + gridPoint h α))| ≤
        (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1) * (((d : ℝ) / 4) * h ^ 2) := by
  obtain ⟨_, _, hR₂_le, hR₂_lt, _⟩ := annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
  have hα_lt : ‖gridPoint h α‖ < r := mem_ball_zero_iff.mp ((mem_gridBallFinset_iff hh0).mp hα)
  have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
    simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
  have hz_sq : ‖z‖ ^ 2 ≤ ((d : ℝ) / 4) * h ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) hz_le 2).trans_eq
      (by rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
  have hx_lt : ‖x - x₀‖ < R / 2 := mem_ball_iff_norm.mp hx
  have hx_mem : x ∈ Metric.ball x₀ R := mem_ball_iff_norm.mpr
    (by linarith [norm_nonneg (gridPoint h α), hα_lt, hR₂_lt, hz_le, norm_nonneg z])
  have hw_mem : x + gridPoint h α ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α - x₀ = (x - x₀) + gridPoint h α by abel]
    exact (norm_add_le _ _).trans_lt (by linarith [norm_nonneg z])
  have hw_pos : x + gridPoint h α + z ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α + z - x₀ = (x - x₀) + gridPoint h α + z by abel]
    have := (norm_add_le ((x - x₀) + gridPoint h α) z).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hw_neg : x + gridPoint h α - z ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α - z - x₀ = (x - x₀) + gridPoint h α - z by abel]
    have := (norm_sub_le ((x - x₀) + gridPoint h α) z).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hM₁_nn : 0 ≤ iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1 :=
    add_nonneg (iteratedFDerivSupNorm_nonneg _ _ _) zero_le_one
  have hM₂_nn : 0 ≤ iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1 :=
    add_nonneg (iteratedFDerivSupNorm_nonneg _ _ _) zero_le_one
  have hφ1 := hφ.of_le (by norm_num : 1 ≤ 2)
  refine ⟨hR₂_le, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_mem hx_mem
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hα_lt.le (norm_nonneg _) hM₁_nn)
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_pos hw_mem
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_le (norm_nonneg _) hM₁_nn)
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_neg hw_mem
    rw [sub_sub_cancel_left, norm_neg] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_le (norm_nonneg _) hM₁_nn)
  · rw [show (φ (x + gridPoint h α + z) - φ (x + gridPoint h α)) +
        (φ (x + gridPoint h α - z) - φ (x + gridPoint h α)) =
        φ (x + gridPoint h α + z) + φ (x + gridPoint h α - z) - 2 * φ (x + gridPoint h α) by ring]
    exact (abs_symm_second_diff_le_of_mem_ball hφ hw_mem hw_pos hw_neg).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_sq (sq_nonneg _) hM₂_nn)

private theorem abs_tilingBallIntegral_sub_discreteBallSum_of_pointwise {p : ℝ}
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {r h B_err : ℝ}
    (hr0 : 0 < r) (hrR : r < R / (2 * (1 + Real.sqrt d / 8))) (hh0 : 0 < h) (hh_le : h ≤ r / 4)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ (R / 2)) (hB_nn : 0 ≤ B_err)
    (hpt : ∀ α ∈ gridBallFinset (d := d) h r, ∀ z ∈ gridCube (d := d) h 0,
      |pLaplaceVec p (φ (x + gridPoint h α + z) - φ x) +
        pLaplaceVec p (φ (x + gridPoint h α - z) - φ x) -
        2 * pLaplaceVec p (φ (x + gridPoint h α) - φ x)| ≤ B_err) :
    |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x| ≤
      ((1 / 2) * (1 + Real.sqrt d / 8) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) *
        B_err * r ^ (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let κ : ℝ := 1 + Real.sqrt d / 8
  obtain ⟨_, _, hR₂_le, hR₂_lt, _⟩ := annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
  have hint_tiling : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x + y) - φ x))
      (tilingBall h r) volume :=
    (integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ hx hR₂_lt).mono_set
      (tilingBall_subset_ball hh0 r)
  rw [tilingBallIntegral_sub_discreteBallSum_eq hh0 hint_tiling, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfin0 : (volume : Measure E) (gridCube h 0) < ⊤ := by
    rw [volume_gridCube hh0.le]; exact ENNReal.ofReal_lt_top
  have hterm_le : ∀ α ∈ gridBallFinset (d := d) h r,
      |∫ z in gridCube h 0, (pLaplaceVec p (φ (x + gridPoint h α + z) - φ x) +
          pLaplaceVec p (φ (x + gridPoint h α - z) - φ x) -
          2 * pLaplaceVec p (φ (x + gridPoint h α) - φ x))| ≤ B_err * h ^ d := fun α hα ↦ by
    have hnorm := norm_setIntegral_le_of_norm_le_const (C := B_err) hfin0 fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact hpt α hα z hz
    rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0] at hnorm
  have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hcard_le : ((gridBallFinset (d := d) h r).card : ℝ) * h ^ d ≤
      κ ^ d * (volume : Measure E).real (Metric.ball 0 1) * r ^ (d : ℝ) := by
    have h1 := (card_gridBallFinset_mul_le_volume_ball (d := d) hh0 r).trans
      (measureReal_mono (Metric.ball_subset_ball hR₂_le) measure_ball_lt_top.ne)
    have hκ_pos : 0 < 1 + Real.sqrt d / 8 := by positivity
    have hb := (volume : Measure E).addHaar_real_ball_of_pos 0 (mul_pos hκ_pos hr0)
    rw [finrank_euclideanSpace_fin, mul_pow, ← Real.rpow_natCast r d] at hb
    exact h1.trans_eq (by linear_combination hb)
  exact (mul_le_mul_of_nonneg_left
    ((hsum_le.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hcard_le hB_nn))
    (by norm_num)).trans_eq (by dsimp [κ]; ring)

/-- Exact `O(h^2 * r^d)` near-origin quadrature bound at `p = 2` (valid without `R < 1`). -/
theorem abs_tilingBallIntegral_sub_discreteBallSum_two_le (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |tilingBallIntegral 2 φ h r x - discreteBallSum 2 φ h r x| ≤
          C * h ^ 2 * r ^ (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C_pre : ℝ := (1 / 2) * (1 + Real.sqrt d / 8) ^ d *
    (volume : Measure E).real (Metric.ball 0 1)
  let M₂ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨C_pre * (M₂ * ((d : ℝ) / 4)), by dsimp [C_pre]; positivity,
    fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  refine (abs_tilingBallIntegral_sub_discreteBallSum_of_pointwise one_lt_two
    (hφ.of_le (by norm_num)) hr0 hrR hh0 hh_le hx (B_err := M₂ * ((d : ℝ) / 4) * h ^ 2)
    (by positivity) fun α hα z hz ↦ ?_).trans_eq (by dsimp [C_pre]; ring)
  obtain ⟨_, _, _, _, hb_sum⟩ := gridCube_zero_ball_bounds hφ hx hh0 hh_le hrR hα hz
  simpa [pLaplaceVec_two, M₂, mul_assoc] using (le_of_eq (congrArg abs (by ring))).trans hb_sum

/-- Second part of the near-origin ball quadrature lemma (`|tilingBallIntegral - discreteBallSum|`)
across `3 < p`, `2 ≤ p ≤ 3`, and `1 < p < 2` for `0 < R < 1`. -/
theorem abs_tilingBallIntegral_sub_discreteBallSum_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x| ≤
          C * (if 3 < p then r ^ (p - 3) * h ^ 2 * r ^ (d : ℝ)
               else if 2 ≤ p then (r ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * r ^ (d : ℝ)
               else h ^ (p - 1) * r ^ (d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let κ : ℝ := 1 + Real.sqrt d / 8
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  let M₂ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let C_pre : ℝ := (1 / 2) * κ ^ d * (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hC_pre_pos : 0 < C_pre := by dsimp [C_pre, κ]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsymm_id : ∀ a b₁ b₂ : ℝ, pLaplaceVec p (a + b₁) + pLaplaceVec p (a + b₂) -
      2 * pLaplaceVec p a = (p - 1) * |a| ^ (p - 2) * (b₁ + b₂) +
        ((pLaplaceVec p (a + b₁) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₁) +
         (pLaplaceVec p (a + b₂) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₂)) := by
    intro a b₁ b₂; ring
  by_cases hp3 : 3 < p
  · let K₃ : ℝ := (p - 1) * M₁ ^ (p - 2) * M₂ * ((d : ℝ) / 4) +
      (p - 1) * (p - 2) * (M₁ * κ) ^ (p - 3) * M₁ ^ 2 * ((d : ℝ) / 4)
    have hK₃_pos : 0 < K₃ := by
      have : 0 < p - 1 := by linarith
      have : 0 < p - 2 := by linarith
      dsimp [K₃, κ]; positivity
    refine ⟨C_pre * K₃, mul_pos hC_pre_pos hK₃_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
    simp only [hp3, ↓reduceIte]
    have hr_lt_one : r < 1 := hrR.trans_le
      ((div_le_self hR0.le (by linarith [(by positivity : 0 ≤ Real.sqrt d / 8)])).trans hR1.le)
    refine (abs_tilingBallIntegral_sub_discreteBallSum_of_pointwise hp (hφ.of_le (by norm_num))
      hr0 hrR hh0 hh_le hx (B_err := K₃ * (r ^ (p - 3) * h ^ 2)) (by positivity)
      fun α hα z hz ↦ ?_).trans_eq (by ring)
    obtain ⟨hR₂_le, ha_le, hb₁_le, hb₂_le, hb_sum⟩ :=
      gridCube_zero_ball_bounds hφ hx hh0 hh_le hrR hα hz
    set a := φ (x + gridPoint h α) - φ x
    set b₁ := φ (x + gridPoint h α + z) - φ (x + gridPoint h α)
    set b₂ := φ (x + gridPoint h α - z) - φ (x + gridPoint h α)
    have hlin_le : |(p - 1) * |a| ^ (p - 2) * (b₁ + b₂)| ≤
        (p - 1) * M₁ ^ (p - 2) * M₂ * ((d : ℝ) / 4) * (r ^ (p - 3) * h ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p - 1),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
      have ha_pow : |a| ^ (p - 2) ≤ M₁ ^ (p - 2) * r ^ (p - 3) :=
        ((Real.rpow_le_rpow (abs_nonneg a) ha_le (by linarith)).trans_eq
          (Real.mul_rpow hM₁_pos.le hr0.le)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt_one.le (by linarith)) (by positivity))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by linarith)) hb_sum (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hrem : ∀ b : ℝ, |b| ≤ M₁ * ((Real.sqrt d / 2) * h) →
        |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
          ((p - 1) * (p - 2) / 2) * (M₁ * κ) ^ (p - 3) * M₁ ^ 2 * ((d : ℝ) / 4) *
            (r ^ (p - 3) * h ^ 2) := fun b hb ↦ by
      have hab : |a| + |b| ≤ (M₁ * κ) * r :=
        ((by linarith : |a| + |b| ≤ M₁ * (r + (Real.sqrt d / 2) * h)).trans
          (mul_le_mul_of_nonneg_left hR₂_le hM₁_pos.le)).trans_eq (by ring)
      have hab_pow := (Real.rpow_le_rpow (by positivity) hab (by linarith : 0 ≤ p - 3)).trans_eq
        (Real.mul_rpow (by dsimp [κ]; positivity) hr0.le)
      have hb_sq : b ^ 2 ≤ M₁ ^ 2 * ((d : ℝ) / 4) * h ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg b) hb 2).trans_eq
          (by rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
      have hc_nn : 0 ≤ ((p - 1) * (p - 2) / 2) * ((M₁ * κ) ^ (p - 3) * r ^ (p - 3)) := by
        have : 0 ≤ p - 1 := by linarith
        have : 0 ≤ p - 2 := by linarith
        dsimp [κ]; positivity
      exact (abs_pLaplaceVec_firstTaylor_le_of_three_lt hp3 a b).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hab_pow
          (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two)) hb_sq
          (sq_nonneg b) hc_nn).trans_eq (by ring))
    rw [show φ (x + gridPoint h α + z) - φ x = a + b₁ by dsimp [a, b₁]; ring,
      show φ (x + gridPoint h α - z) - φ x = a + b₂ by dsimp [a, b₂]; ring, hsymm_id]
    exact ((abs_add_le _ _).trans (add_le_add hlin_le ((abs_add_le _ _).trans
      (add_le_add (hrem b₁ hb₁_le) (hrem b₂ hb₂_le))))).trans_eq (by dsimp [K₃]; ring)
  · by_cases hp2 : 2 ≤ p
    · obtain ⟨C_tay, hCtay_pos, htay⟩ := abs_pLaplaceVec_firstTaylor_le_of_two_le_three hp2
        (not_lt.mp hp3)
      let K₂ : ℝ := max ((p - 1) * M₁ ^ (p - 2) * M₂ * ((d : ℝ) / 4) + 1)
        (2 * C_tay * (M₁ * (Real.sqrt d / 2)) ^ (p - 1))
      have hp1 : 0 < p - 1 := by linarith
      have hK₂_pos : 0 < K₂ := lt_max_of_lt_left (by positivity)
      refine ⟨C_pre * K₂, mul_pos hC_pre_pos hK₂_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
      simp only [hp3, hp2, ↓reduceIte]
      refine (abs_tilingBallIntegral_sub_discreteBallSum_of_pointwise hp
        (hφ.of_le (by norm_num)) hr0 hrR hh0 hh_le hx
        (B_err := K₂ * (r ^ (p - 2) * h ^ 2 + h ^ (p - 1))) (by positivity)
        fun α hα z hz ↦ ?_).trans_eq (by ring)
      obtain ⟨_, ha_le, hb₁_le, hb₂_le, hb_sum⟩ :=
        gridCube_zero_ball_bounds hφ hx hh0 hh_le hrR hα hz
      set a := φ (x + gridPoint h α) - φ x
      set b₁ := φ (x + gridPoint h α + z) - φ (x + gridPoint h α)
      set b₂ := φ (x + gridPoint h α - z) - φ (x + gridPoint h α)
      have hlin_le : |(p - 1) * |a| ^ (p - 2) * (b₁ + b₂)| ≤ K₂ * (r ^ (p - 2) * h ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p - 1),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
        have ha_pow := (Real.rpow_le_rpow (abs_nonneg a) ha_le (by linarith : 0 ≤ p - 2)).trans_eq
          (Real.mul_rpow hM₁_pos.le hr0.le)
        exact ((mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by linarith)) hb_sum (abs_nonneg _)
          (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) (by positivity))
      have hrem : ∀ b : ℝ, |b| ≤ M₁ * ((Real.sqrt d / 2) * h) →
          |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
            (1 / 2) * K₂ * h ^ (p - 1) := fun b hb ↦ by
        have hb' : |b| ≤ (M₁ * (Real.sqrt d / 2)) * h := hb.trans_eq (by ring)
        have h1 := (Real.rpow_le_rpow (abs_nonneg b) hb'
          (by linarith : 0 ≤ p - 1)).trans_eq (Real.mul_rpow (by positivity) hh0.le)
        exact (htay a b).trans (((mul_le_mul_of_nonneg_left h1 hCtay_pos.le).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)))
      rw [show φ (x + gridPoint h α + z) - φ x = a + b₁ by dsimp [a, b₁]; ring,
        show φ (x + gridPoint h α - z) - φ x = a + b₂ by dsimp [a, b₂]; ring, hsymm_id]
      exact ((abs_add_le _ _).trans (add_le_add hlin_le ((abs_add_le _ _).trans
        (add_le_add (hrem b₁ hb₁_le) (hrem b₂ hb₂_le))))).trans_eq (by ring)
    · have hp_lt2 : p < 2 := not_le.mp hp2
      let K₁ : ℝ := 2 * 2 ^ (2 - p) * (M₁ * (Real.sqrt d / 2)) ^ (p - 1)
      refine ⟨C_pre * K₁, mul_pos hC_pre_pos (by dsimp [K₁]; positivity),
        fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
      simp only [hp3, hp2, ↓reduceIte]
      refine (abs_tilingBallIntegral_sub_discreteBallSum_of_pointwise hp
        (hφ.of_le (by norm_num)) hr0 hrR hh0 hh_le hx (B_err := K₁ * h ^ (p - 1))
        (by dsimp [K₁]; positivity) fun α hα z hz ↦ ?_).trans_eq (by ring)
      obtain ⟨_, _, hb₁_le, hb₂_le, _⟩ := gridCube_zero_ball_bounds hφ hx hh0 hh_le hrR hα hz
      have hstep : ∀ u v : ℝ, |u - v| ≤ M₁ * ((Real.sqrt d / 2) * h) →
          |pLaplaceVec p u - pLaplaceVec p v| ≤
            2 ^ (2 - p) * (M₁ * (Real.sqrt d / 2)) ^ (p - 1) * h ^ (p - 1) := fun u v huv ↦
        have huv' : |u - v| ≤ (M₁ * (Real.sqrt d / 2)) * h := huv.trans_eq (by ring)
        ((abs_pLaplaceVec_sub_le_of_le_two hp hp_lt2.le u v).trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (abs_nonneg _) huv' (by linarith)).trans_eq
            (Real.mul_rpow (by positivity) hh0.le)) (by positivity))).trans_eq (by ring)
      rw [show pLaplaceVec p (φ (x + gridPoint h α + z) - φ x) +
            pLaplaceVec p (φ (x + gridPoint h α - z) - φ x) -
            2 * pLaplaceVec p (φ (x + gridPoint h α) - φ x) =
          (pLaplaceVec p (φ (x + gridPoint h α + z) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α) - φ x)) +
          (pLaplaceVec p (φ (x + gridPoint h α - z) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α) - φ x)) by ring]
      exact ((abs_add_le _ _).trans (add_le_add
        (hstep _ _ (by rwa [sub_sub_sub_cancel_right]))
        (hstep _ _ (by rwa [sub_sub_sub_cancel_right])))).trans_eq (by dsimp [K₁]; ring)

end NearOriginQuadrature

end Papers.arxiv_2303_02502

end


