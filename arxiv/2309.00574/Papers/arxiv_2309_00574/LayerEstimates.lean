module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.Cutoff

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cylinder Layer Functionals and Kiguradze Tail Lower Estimates

Normalized $L^p$ and $L^1$ cylinder layer integrals, layer-step dichotomies across nested shells
$0 < R \le r_1 < r_2 \le 2 R$, and adaptive dyadic-partition lower bounds for the
Kiguradze–Kvinikadze upper tail functional $F_\varkappa$ under standard Lean axioms for
A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution
inequalities* (`sn-konkov-shishkov.tex`, arXiv:2309.00574).

## Main declarations

- **Normalized cylinder layer functionals**: `slowLayerIntegral`, `fastLayerIntegral`.
- **Slow-diffusion ($p \ge 1$) layer-step dichotomies**:
  `slow_layer_step_dichotomy_of_ballIntegral_nonneg`, `slow_layer_step_dichotomy`.
- **Fast-diffusion ($0 < p < 1$) layer-step dichotomies**:
  `fast_layer_step_dichotomy_of_ballIntegral_nonneg`, `fast_layer_step_dichotomy`.
- **Kiguradze tail linear lower bounds**:
  `kiguradzeTail_slow_ge_linear_of_ballIntegral_nonneg`, `kiguradzeTail_slow_ge_linear`,
  `kiguradzeTail_fast_ge_linear_of_ballIntegral_nonneg`, `kiguradzeTail_fast_ge_linear`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 3 (`\label{L3.2}`, `\label{L3.2.1}`–`\label{L3.2.3}`, lines 930–1326):
    `slowLayerIntegral`, `slow_layer_step_dichotomy`,
    `slow_layer_step_dichotomy_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.3}`, `\label{L3.3.1}`–`\label{L3.3.3}`, lines 1328–1551):
    `fastLayerIntegral`, `fast_layer_step_dichotomy`,
    `fast_layer_step_dichotomy_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.4}`, lines 1553–1817):
    `kiguradzeTail_slow_ge_linear`, `kiguradzeTail_slow_ge_linear_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.5}`, lines 1819–2051):
    `kiguradzeTail_fast_ge_linear`, `kiguradzeTail_fast_ge_linear_of_ballIntegral_nonneg`.
  - Remark (`\label{R3.1}`, lines 4012–4035): concentric ball-integral variants
    `*_of_ballIntegral_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_00574

/-! ### 1. Normalized Cylinder Layer Functionals and Shell Helpers -/

section LayerDefinitions

/-- Normalized $L^p$ cylinder layer integral
$I(r) = \frac{1}{|Q_{2 R}^\varkappa|} \int_{Q_r^\varkappa} |u(x, t)|^p \, dx \, dt$. -/
noncomputable def slowLayerIntegral (n : ℕ) (p κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R r : ℝ) : ℝ :=
  (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
    ∫ z in scaledCylinder n r κ, |u z| ^ p

lemma slowLayerIntegral_def (n : ℕ) (p κ : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R : ℝ) :
    slowLayerIntegral n p κ u R = fun r ↦
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r κ, |u z| ^ p := by rfl

@[simp, grind =]
lemma slowLayerIntegral_apply (n : ℕ) (p κ : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (R r : ℝ) :
    slowLayerIntegral n p κ u R r =
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r κ, |u z| ^ p := by rfl

/-- Normalized $L^1$ cylinder layer integral
$J(r) = \frac{1}{|Q_{2 R}^\varkappa|} \int_{Q_r^\varkappa} |u(x, t)| \, dx \, dt$. -/
noncomputable def fastLayerIntegral (n : ℕ) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R r : ℝ) : ℝ :=
  (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
    ∫ z in scaledCylinder n r κ, |u z|

lemma fastLayerIntegral_def (n : ℕ) (κ : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R : ℝ) :
    fastLayerIntegral n κ u R = fun r ↦
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r κ, |u z| := by rfl

@[simp, grind =]
lemma fastLayerIntegral_apply (n : ℕ) (κ : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (R r : ℝ) :
    fastLayerIntegral n κ u R r =
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r κ, |u z| := by rfl

private lemma slowLayerIntegral_nonneg (n : ℕ) (p κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R r : ℝ) : 0 ≤ slowLayerIntegral n p κ u R r :=
  mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg (measurableSet_scaledCylinder n r κ)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

private lemma fastLayerIntegral_nonneg (n : ℕ) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (R r : ℝ) : 0 ≤ fastLayerIntegral n κ u R r :=
  mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg (measurableSet_scaledCylinder n r κ) fun _ _ ↦ abs_nonneg _)

private lemma slowLayerIntegral_sub_eq {n : ℕ} {p κ R r₁ r₂ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hp : 0 < p)
    (hup : MemLocLpHalfSpace n (ENNReal.ofReal p) u) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hκ : 0 < κ) :
    slowLayerIntegral n p κ u R r₂ - slowLayerIntegral n p κ u R r₁ =
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z| ^ p := by
  rw [slowLayerIntegral_apply, slowLayerIntegral_apply, ← mul_sub,
    ← setIntegral_sdiff (measurableSet_scaledCylinder n r₁ κ)
      (hup.integrableOn_abs_rpow_scaledCylinder hp r₂ κ)
      (scaledCylinder_subset_scaledCylinder hr hr₁ hκ)]

private lemma fastLayerIntegral_sub_eq {n : ℕ} {κ R r₁ r₂ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu1 : MemLocLpHalfSpace n 1 u) (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) (hκ : 0 < κ) :
    fastLayerIntegral n κ u R r₂ - fastLayerIntegral n κ u R r₁ =
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z| := by
  rw [fastLayerIntegral_apply, fastLayerIntegral_apply, ← mul_sub,
    ← setIntegral_sdiff (measurableSet_scaledCylinder n r₁ κ)
      (hu1.integrableOn_scaledCylinder r₂ κ).abs (scaledCylinder_subset_scaledCylinder hr hr₁ hκ)]

private lemma rpow_sub_ge_slope_bound {κ R r₁ r₂ : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRr₁ : R ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R) :
    κ * min 1 ((2 : ℝ) ^ (κ - 1)) * (r₂ - r₁) * R ^ (κ - 1) ≤ r₂ ^ κ - r₁ ^ κ := by
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ κ)
    (fun t : ℝ ↦ κ * t ^ (κ - 1)) hr₁₂ (Real.continuous_rpow_const hκ.le).continuousOn
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hr₁_pos.trans ht.1).ne')
  have hξ_pos : 0 < ξ := hr₁_pos.trans hξ.1
  have hpow : min 1 ((2 : ℝ) ^ (κ - 1)) * R ^ (κ - 1) ≤ ξ ^ (κ - 1) := by
    rcases le_or_gt 1 κ with hκ1 | hκ1
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        ((one_mul _).trans_le (Real.rpow_le_rpow hR.le (hRr₁.trans hξ.1.le) (sub_nonneg.mpr hκ1)))
    · refine ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (Real.mul_rpow two_pos.le hR.le).symm).trans ?_
      rw [show κ - 1 = -(1 - κ) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hξ_pos.le (hξ.2.le.trans hr₂R)
        (sub_pos.mpr hκ1).le)
  have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  rw [eq_div_iff hsub_pos.ne'] at hξ_eq
  calc κ * min 1 ((2 : ℝ) ^ (κ - 1)) * (r₂ - r₁) * R ^ (κ - 1)
      = κ * (min 1 ((2 : ℝ) ^ (κ - 1)) * R ^ (κ - 1)) * (r₂ - r₁) := by ring
    _ ≤ κ * ξ ^ (κ - 1) * (r₂ - r₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hκ.le) hsub_pos.le
    _ = r₂ ^ κ - r₁ ^ κ := by linarith

private lemma toReal_volume_sdiff_scaledCylinder_pos_and_le {n : ℕ} {κ R r₁ r₂ : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRr₁ : R ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R) :
    0 < (volume (scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ)).toReal ∧
      (volume (scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ)).toReal ≤
        (volume (scaledCylinder n (2 * R) κ)).toReal := by
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hsub12 := scaledCylinder_subset_scaledCylinder (n := n) hr₁₂.le hr₁_pos hκ
  have hlt : (volume (scaledCylinder n r₁ κ)).toReal <
      (volume (scaledCylinder n r₂ κ)).toReal := by
    rw [toReal_volume_scaledCylinder hr₁_pos κ, toReal_volume_scaledCylinder hr₂_pos κ]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hr₁_pos.le hr₁₂ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
  rw [measure_sdiff hsub12 (measurableSet_scaledCylinder n r₁ κ).nullMeasurableSet
    (volume_scaledCylinder_ne_top n r₁ κ)]
  refine ⟨ENNReal.toReal_sub_of_le (measure_mono hsub12) (volume_scaledCylinder_ne_top n r₂ κ) ▸
    sub_pos.mpr hlt, ?_⟩
  rw [← measure_sdiff hsub12 (measurableSet_scaledCylinder n r₁ κ).nullMeasurableSet
    (volume_scaledCylinder_ne_top n r₁ κ)]
  exact ENNReal.toReal_mono (volume_scaledCylinder_ne_top n (2 * R) κ)
    (measure_mono (Set.sdiff_subset.trans (scaledCylinder_subset_scaledCylinder hr₂R hr₂_pos hκ)))

private lemma toReal_volume_scaledCylinder_ratio_ge {n : ℕ} {κ R r₁ : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRr₁ : R ≤ r₁) :
    1 / (2 : ℝ) ^ ((n : ℝ) + κ) ≤
      (volume (scaledCylinder n r₁ κ)).toReal / (volume (scaledCylinder n (2 * R) κ)).toReal := by
  have hB_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [toReal_volume_scaledCylinder (hR.trans_le hRr₁) κ,
    toReal_volume_scaledCylinder (by linarith : 0 < 2 * R) κ,
    mul_div_mul_left _ _ hB_pos.ne', Real.mul_rpow two_pos.le hR.le]
  have hR_le : R ^ ((n : ℝ) + κ) ≤ r₁ ^ ((n : ℝ) + κ) :=
    Real.rpow_le_rpow hR.le hRr₁ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) + κ) := Real.rpow_pos_of_pos two_pos _
  rw [div_le_div_iff₀ h2_pos (mul_pos h2_pos (Real.rpow_pos_of_pos hR _))]; nlinarith

private lemma shell_jensen_convex {n : ℕ} {κ R r₁ : ℝ} {g : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRr₁ : R ≤ r₁) (hr₁_le : r₁ ≤ 2 * R)
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0)) (hg_nn : ∀ {s}, 0 ≤ s → 0 ≤ g s)
    (hw_nn : ∀ z, 0 ≤ w z) (hw_int : IntegrableOn w (scaledCylinder n r₁ κ) volume)
    (hgw_int : IntegrableOn (g ∘ w) (scaledCylinder n r₁ κ) volume) :
    (1 / (2 : ℝ) ^ ((n : ℝ) + κ)) *
        g ((1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
          ∫ z in scaledCylinder n r₁ κ, w z) ≤
      (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r₁ κ, g (w z) := by
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  let Q₁ := scaledCylinder n r₁ κ
  let V₁ := (volume Q₁).toReal
  let V₂ := (volume (scaledCylinder n (2 * R) κ)).toReal
  have hV₁_pos : 0 < V₁ := toReal_volume_scaledCylinder_pos hr₁_pos κ
  have hV₂_pos : 0 < V₂ := toReal_volume_scaledCylinder_pos (by linarith) κ
  have hjens := hg_conv.map_set_average_le hg_cont isClosed_Ici
    (ENNReal.toReal_pos_iff.mp hV₁_pos).1.ne' (volume_scaledCylinder_ne_top n r₁ κ)
    (Eventually.of_forall hw_nn) hw_int hgw_int
  simp only [setAverage_eq, measureReal_def, smul_eq_mul, ← one_div] at hjens
  have hV₁₂ : V₁ ≤ V₂ := ENNReal.toReal_mono (volume_scaledCylinder_ne_top n (2 * R) κ)
    (measure_mono (scaledCylinder_subset_scaledCylinder hr₁_le hr₁_pos hκ))
  have hIw_nn : 0 ≤ ∫ z in Q₁, w z :=
    setIntegral_nonneg (measurableSet_scaledCylinder n r₁ κ) fun z _ ↦ hw_nn z
  have hg_le := hg_mono (Set.mem_Ici.mpr (mul_nonneg (one_div_nonneg.mpr hV₂_pos.le) hIw_nn))
    (Set.mem_Ici.mpr (mul_nonneg (one_div_nonneg.mpr hV₁_pos.le) hIw_nn))
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hV₁_pos hV₁₂) hIw_nn)
  calc (1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * g ((1 / V₂) * ∫ z in Q₁, w z)
      ≤ (V₁ / V₂) * g ((1 / V₁) * ∫ z in Q₁, w z) :=
        mul_le_mul (toReal_volume_scaledCylinder_ratio_ge hκ hR hRr₁) hg_le
          (hg_nn (mul_nonneg (one_div_nonneg.mpr hV₂_pos.le) hIw_nn)) (by positivity)
    _ ≤ (V₁ / V₂) * ((1 / V₁) * ∫ z in Q₁, g (w z)) :=
        mul_le_mul_of_nonneg_left hjens (by positivity)
    _ = (1 / V₂) * ∫ z in Q₁, g (w z) := by field_simp [hV₁_pos.ne', hV₂_pos.ne']

end LayerDefinitions

/-! ### 2. Cylinder Layer-Step Dichotomies -/

section LayerStepDichotomies

private lemma shell_holder_rpow_le {n : ℕ} {q κ R r₁ r₂ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hq : 1 ≤ q) (hκ : 0 < κ) (hR : 0 < R) (hRr₁ : R ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R)
    (hh_nn : ∀ z, 0 ≤ h z)
    (hh_aesm : AEStronglyMeasurable h
      (volume.restrict (scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ)))
    (hhq_int : Integrable (fun z ↦ |h z| ^ q)
      (volume.restrict (scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ))) :
    (1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        (∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, h z) ≤
      ((1 / (volume (scaledCylinder n (2 * R) κ)).toReal) *
        ∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, h z ^ q) ^ (1 / q) := by
  let S := scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ
  let V₂ := (volume (scaledCylinder n (2 * R) κ)).toReal
  have hV₂_pos : 0 < V₂ := toReal_volume_scaledCylinder_pos (by linarith) κ
  obtain ⟨hVS_pos, hVS_le⟩ :=
    toReal_volume_sdiff_scaledCylinder_pos_and_le (n := n) hκ hR hRr₁ hr₁₂ hr₂R
  have hw_int : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 : ℝ)) (volume.restrict S) :=
    integrableOn_const
      ((measure_mono Set.sdiff_subset).trans_lt (volume_scaledCylinder_lt_top n r₂ κ)).ne
  have hhold := integral_mul_abs_le_weighted_power_mean hq
    (Eventually.of_forall fun _ ↦ zero_le_one) hw_int hh_aesm
    (by simpa only [one_mul] using hhq_int)
  have habs : ∀ z, |h z| = h z := fun z ↦ abs_of_nonneg (hh_nn z)
  simp_rw [one_mul, habs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hhold
  have hIq_nn : 0 ≤ ∫ z in S, h z ^ q := setIntegral_nonneg
    ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
    fun z _ ↦ Real.rpow_nonneg (hh_nn z) q
  have hhold2 : ∫ z in S, h z ≤ V₂ ^ (1 - 1 / q) * (∫ z in S, h z ^ q) ^ (1 / q) :=
    hhold.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hVS_pos.le hVS_le
      (sub_nonneg.mpr (div_le_one_of_le₀ hq (zero_lt_one.trans_le hq).le))) (by positivity))
  calc (1 / V₂) * ∫ z in S, h z
      ≤ (1 / V₂) * (V₂ ^ (1 - 1 / q) * (∫ z in S, h z ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hhold2 (by positivity)
    _ = ((1 / V₂) * ∫ z in S, h z ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow (by positivity) hIq_nn, one_div V₂, Real.inv_rpow hV₂_pos.le,
          ← Real.rpow_neg hV₂_pos.le, ← mul_assoc]
        congr 1; rw [← Real.rpow_neg_one V₂, ← Real.rpow_add hV₂_pos]; congr 1; ring

private lemma mul_div_vol_le {C₀ D V E I : ℝ} (hD : 0 < D) (hV : 0 < V)
    (h : C₀ * E ≤ 2 * ((1 / D) * I)) : (C₀ / 2) * D * ((1 / V) * E) ≤ (1 / V) * I := by
  have hm := mul_le_mul_of_nonneg_left h (div_nonneg hD.le (mul_nonneg two_pos.le hV.le))
  exact (le_of_eq (by field_simp [hV.ne'])).trans (hm.trans_eq (by field_simp [hD.ne', hV.ne']))

/-- Cylinder layer-step dichotomy in the slow-diffusion regime $p \ge 1$ across arbitrary nested
dyadic cylinders $0 < R \le r_1 < r_2 \le 2 R$ under nonnegativity of concentric ball integrals of
the highest initial trace $u_{k - 1}$ on $(r_1, r_2)$. -/
theorem slow_layer_step_dichotomy_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ ρ ∈ Set.Ioo r₁ r₂,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C * (r₂ - r₁) ^ ((k : ℝ) * p) * R ^ ((k : ℝ) * p * (κ - 1)) *
          (f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))) ^ p ≤
        slowLayerIntegral n p κ u R r₂ - slowLayerIntegral n p κ u R r₁ ∨
       C * (r₂ - r₁) ^ m * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) ≤
        slowLayerIntegral n p κ u R r₂ - slowLayerIntegral n p κ u R r₁) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg hn hk hm hA hp_pos hκ
  let c_κ : ℝ := κ * min 1 ((2 : ℝ) ^ (κ - 1))
  have hcκ_pos : 0 < c_κ := mul_pos hκ (lt_min zero_lt_one (by positivity))
  let c_J : ℝ := (C₀ / 2) * (1 / (2 : ℝ) ^ ((n : ℝ) + κ))
  have hcJ_pos : 0 < c_J := by positivity
  let C₁ : ℝ := (c_J * c_κ ^ k) ^ p
  refine ⟨min C₁ c_J, lt_min (by positivity) hcJ_pos,
    fun {a uInit f u R r₁ r₂} ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  let S := scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ
  let V₂ := (volume (scaledCylinder n (2 * R) κ)).toReal
  have hV₂_pos : 0 < V₂ := toReal_volume_scaledCylinder_pos (by linarith) κ
  have hbase := hC₀ ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, huf, _⟩
  have hcomp : ((fun ζ : ℝ ↦ f (ζ ^ (1 / p))) ∘ fun z ↦ |u z| ^ p) = fun z ↦ f |u z| := by
    ext z; dsimp; rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hjens : (1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) ≤
      (1 / V₂) * cylinderEnergy n κ f u r₁ := by
    simpa only [slowLayerIntegral_apply, cylinderEnergy_apply, Function.comp_apply,
      show ∀ z, f ((|u z| ^ p) ^ (1 / p)) = f |u z| from congr_fun hcomp] using
      shell_jensen_convex hκ hR hRr₁ (hr₁₂.le.trans hr₂R) hf.convexOn_rpow
        (hf.continuousOn_rpow hp_pos) hf.monotoneOn_rpow
        (fun hs ↦ hf.nonneg (Real.rpow_nonneg hs _))
        (fun z ↦ Real.rpow_nonneg (abs_nonneg (u z)) p)
        (hup.integrableOn_abs_rpow_scaledCylinder hp_pos r₁ κ)
        (hcomp ▸ huf.integrableOn_scaledCylinder r₁ κ)
  have hf_nn : 0 ≤ f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) :=
    hf.nonneg (Real.rpow_nonneg (slowLayerIntegral_nonneg n p κ u R r₁) _)
  have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  rw [slowLayerIntegral_sub_eq hp_pos hup hr₁_pos hr₁₂.le hκ]
  rcases le_or_gt ((1 / (r₂ - r₁) ^ m) * ∫ z in S, |u z| ^ p)
      ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * ∫ z in S, |u z|) with hcase | hcase
  · left
    have hden_pos : 0 < (r₂ ^ κ - r₁ ^ κ) ^ k :=
      pow_pos (sub_pos.mpr (Real.rpow_lt_rpow hr₁_pos.le hr₁₂ hκ)) k
    have hmul1 := mul_div_vol_le hden_pos hV₂_pos (by linarith :
      C₀ * cylinderEnergy n κ f u r₁ ≤ 2 * ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * ∫ z in S, |u z|))
    have hpow_k : c_κ ^ k * (r₂ - r₁) ^ k * (R ^ (κ - 1)) ^ k ≤ (r₂ ^ κ - r₁ ^ κ) ^ k := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (rpow_sub_ge_slope_bound hκ hR hRr₁ hr₁₂ hr₂R) k
    have hhold : (1 / V₂) * ∫ z in S, |u z| ≤ ((1 / V₂) * ∫ z in S, |u z| ^ p) ^ (1 / p) :=
      shell_holder_rpow_le hp hκ hR hRr₁ hr₁₂ hr₂R (fun z ↦ abs_nonneg (u z))
        (hu1.integrableOn_of_subset_scaledCylinder Set.sdiff_subset).abs.aestronglyMeasurable
        (by simpa only [abs_abs] using
          (hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp_pos Set.sdiff_subset).integrable)
    have hbase_1p : (c_J * c_κ ^ k) * (r₂ - r₁) ^ k * (R ^ (κ - 1)) ^ k *
        f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) ≤
        ((1 / V₂) * ∫ z in S, |u z| ^ p) ^ (1 / p) :=
      calc (c_J * c_κ ^ k) * (r₂ - r₁) ^ k * (R ^ (κ - 1)) ^ k *
            f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))
          = (C₀ / 2) * (c_κ ^ k * (r₂ - r₁) ^ k * (R ^ (κ - 1)) ^ k) *
              ((1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))) := by
            dsimp [c_J]; ring
        _ ≤ (C₀ / 2) * (r₂ ^ κ - r₁ ^ κ) ^ k * ((1 / V₂) * cylinderEnergy n κ f u r₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_k (by positivity)) hjens
            (by positivity) (by positivity)
        _ ≤ ((1 / V₂) * ∫ z in S, |u z| ^ p) ^ (1 / p) := hmul1.trans hhold
    have hdiff_nn : 0 ≤ (1 / V₂) * ∫ z in S, |u z| ^ p := mul_nonneg (by positivity)
      (setIntegral_nonneg
        ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hrpow_p := Real.rpow_le_rpow (by positivity) hbase_1p hp_pos.le
    rw [← Real.rpow_mul hdiff_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hf_nn, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (r₂ - r₁) k,
      ← Real.rpow_mul hsub_pos.le, ← Real.rpow_natCast (R ^ (κ - 1)) k,
      ← Real.rpow_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show (κ - 1) * ((k : ℝ) * p) = (k : ℝ) * p * (κ - 1) by ring] at hrpow_p
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left C₁ c_J) (by positivity))
      (by positivity)) (by positivity)).trans hrpow_p
  · right
    have hden_pos : 0 < (r₂ - r₁) ^ m := pow_pos hsub_pos m
    have hmul1 := mul_div_vol_le hden_pos hV₂_pos (by linarith [hcase.le] :
      C₀ * cylinderEnergy n κ f u r₁ ≤ 2 * ((1 / (r₂ - r₁) ^ m) * ∫ z in S, |u z| ^ p))
    calc min C₁ c_J * (r₂ - r₁) ^ m * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))
        ≤ c_J * (r₂ - r₁) ^ m * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right C₁ c_J) hden_pos.le) hf_nn
      _ = (C₀ / 2) * (r₂ - r₁) ^ m * ((1 / (2 : ℝ) ^ ((n : ℝ) + κ)) *
            f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))) := by dsimp [c_J]; ring
      _ ≤ (C₀ / 2) * (r₂ - r₁) ^ m * ((1 / V₂) * cylinderEnergy n κ f u r₁) :=
          mul_le_mul_of_nonneg_left hjens (by positivity)
      _ ≤ (1 / V₂) * ∫ z in S, |u z| ^ p := hmul1

/-- Cylinder layer-step dichotomy in the slow-diffusion regime $p \ge 1$ across arbitrary nested
dyadic cylinders $0 < R \le r_1 < r_2 \le 2 R$ for any global weak solution with a.e. nonnegative
initial trace $u_{k - 1} \ge 0$. -/
theorem slow_layer_step_dichotomy {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C * (r₂ - r₁) ^ ((k : ℝ) * p) * R ^ ((k : ℝ) * p * (κ - 1)) *
          (f (slowLayerIntegral n p κ u R r₁ ^ (1 / p))) ^ p ≤
        slowLayerIntegral n p κ u R r₂ - slowLayerIntegral n p κ u R r₁ ∨
       C * (r₂ - r₁) ^ m * f (slowLayerIntegral n p κ u R r₁ ^ (1 / p)) ≤
        slowLayerIntegral n p κ u R r₂ - slowLayerIntegral n p κ u R r₁) := by
  obtain ⟨C, hC_pos, hC⟩ := slow_layer_step_dichotomy_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR hRr₁ hr₁₂ hr₂R huInit_nn ↦
    hC ha huInit hf hu hR hRr₁ hr₁₂ hr₂R fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

/-- Cylinder layer-step dichotomy in the fast-diffusion regime $0 < p < 1$ across arbitrary nested
dyadic cylinders $0 < R \le r_1 < r_2 \le 2 R$ under nonnegativity of concentric ball integrals of
the highest initial trace $u_{k - 1}$ on $(r_1, r_2)$. -/
theorem fast_layer_step_dichotomy_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ ρ ∈ Set.Ioo r₁ r₂,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1)) *
          f (fastLayerIntegral n κ u R r₁) ≤
        fastLayerIntegral n κ u R r₂ - fastLayerIntegral n κ u R r₁ ∨
       C * (r₂ - r₁) ^ ((m : ℝ) / p) * (f (fastLayerIntegral n κ u R r₁)) ^ (1 / p) ≤
        fastLayerIntegral n κ u R r₂ - fastLayerIntegral n κ u R r₁) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg hn hk hm hA hp0 hκ
  let c_κ : ℝ := κ * min 1 ((2 : ℝ) ^ (κ - 1))
  have hcκ_pos : 0 < c_κ := mul_pos hκ (lt_min zero_lt_one (by positivity))
  let c_J : ℝ := (C₀ / 2) * (1 / (2 : ℝ) ^ ((n : ℝ) + κ))
  have hcJ_pos : 0 < c_J := by positivity
  let C₁ : ℝ := c_J * c_κ ^ k
  let C₂ : ℝ := c_J ^ (1 / p)
  refine ⟨min C₁ C₂, lt_min (by positivity) (by positivity),
    fun {a uInit f u R r₁ r₂} ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  let S := scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ
  let V₂ := (volume (scaledCylinder n (2 * R) κ)).toReal
  have hV₂_pos : 0 < V₂ := toReal_volume_scaledCylinder_pos (by linarith) κ
  have hbase := hC₀ ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, huf, _⟩
  have hjens : (1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * f (fastLayerIntegral n κ u R r₁) ≤
      (1 / V₂) * cylinderEnergy n κ f u r₁ := by
    simpa only [fastLayerIntegral_apply, cylinderEnergy_apply] using
      shell_jensen_convex hκ hR hRr₁ (hr₁₂.le.trans hr₂R) hf.convexOn hf.continuousOn
        hf.monotoneOn (fun hs ↦ hf.nonneg hs) (fun z ↦ abs_nonneg (u z))
        (hu1.integrableOn_scaledCylinder r₁ κ).abs (huf.integrableOn_scaledCylinder r₁ κ)
  have hf_nn : 0 ≤ f (fastLayerIntegral n κ u R r₁) :=
    hf.nonneg (fastLayerIntegral_nonneg n κ u R r₁)
  have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  rw [fastLayerIntegral_sub_eq hu1 hr₁_pos hr₁₂.le hκ]
  rcases le_or_gt ((1 / (r₂ - r₁) ^ m) * ∫ z in S, |u z| ^ p)
      ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * ∫ z in S, |u z|) with hcase | hcase
  · left
    have hden_pos : 0 < (r₂ ^ κ - r₁ ^ κ) ^ k :=
      pow_pos (sub_pos.mpr (Real.rpow_lt_rpow hr₁_pos.le hr₁₂ hκ)) k
    have hmul1 := mul_div_vol_le hden_pos hV₂_pos (by linarith :
      C₀ * cylinderEnergy n κ f u r₁ ≤ 2 * ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * ∫ z in S, |u z|))
    have hpow_k : c_κ ^ k * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1)) ≤ (r₂ ^ κ - r₁ ^ κ) ^ k := by
      rw [show R ^ ((k : ℝ) * (κ - 1)) = (R ^ (κ - 1)) ^ k by
        rw [← Real.rpow_natCast (R ^ (κ - 1)) k, ← Real.rpow_mul hR.le, mul_comm],
        ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (rpow_sub_ge_slope_bound hκ hR hRr₁ hr₁₂ hr₂R) k
    calc min C₁ C₂ * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1)) * f (fastLayerIntegral n κ u R r₁)
        ≤ C₁ * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1)) * f (fastLayerIntegral n κ u R r₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) (by positivity))
            (by positivity)) hf_nn
      _ = (C₀ / 2) * (c_κ ^ k * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1))) *
            ((1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * f (fastLayerIntegral n κ u R r₁)) := by
          dsimp [C₁, c_J]; ring
      _ ≤ (C₀ / 2) * (r₂ ^ κ - r₁ ^ κ) ^ k * ((1 / V₂) * cylinderEnergy n κ f u r₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_k (by positivity)) hjens
            (by positivity) (by positivity)
      _ ≤ (1 / V₂) * ∫ z in S, |u z| := hmul1
  · right
    have hden_pos : 0 < (r₂ - r₁) ^ m := pow_pos hsub_pos m
    have hmul1 := mul_div_vol_le hden_pos hV₂_pos (by linarith [hcase.le] :
      C₀ * cylinderEnergy n κ f u r₁ ≤ 2 * ((1 / (r₂ - r₁) ^ m) * ∫ z in S, |u z| ^ p))
    have hpow_eq : ∀ z, (|u z| ^ p) ^ (1 / p) = |u z| := fun z ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hhold : (1 / V₂) * ∫ z in S, |u z| ^ p ≤ ((1 / V₂) * ∫ z in S, |u z|) ^ p := by
      simpa only [one_div_one_div, hpow_eq] using
        shell_holder_rpow_le ((one_le_div hp0).mpr hp1.le) hκ hR hRr₁ hr₁₂ hr₂R
          (fun z ↦ Real.rpow_nonneg (abs_nonneg (u z)) p)
          (hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp0
            Set.sdiff_subset).aestronglyMeasurable
          (by simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), hpow_eq] using
            (hu1.integrableOn_of_subset_scaledCylinder Set.sdiff_subset).abs)
    have hbase_p : c_J * (r₂ - r₁) ^ m * f (fastLayerIntegral n κ u R r₁) ≤
        ((1 / V₂) * ∫ z in S, |u z|) ^ p :=
      calc c_J * (r₂ - r₁) ^ m * f (fastLayerIntegral n κ u R r₁)
          = (C₀ / 2) * (r₂ - r₁) ^ m *
              ((1 / (2 : ℝ) ^ ((n : ℝ) + κ)) * f (fastLayerIntegral n κ u R r₁)) := by
            dsimp [c_J]; ring
        _ ≤ (C₀ / 2) * (r₂ - r₁) ^ m * ((1 / V₂) * cylinderEnergy n κ f u r₁) :=
          mul_le_mul_of_nonneg_left hjens (by positivity)
        _ ≤ ((1 / V₂) * ∫ z in S, |u z|) ^ p := hmul1.trans hhold
    have hdiff_nn : 0 ≤ (1 / V₂) * ∫ z in S, |u z| := mul_nonneg (by positivity)
      (setIntegral_nonneg
        ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
        fun _ _ ↦ abs_nonneg _)
    have hrpow_inv := Real.rpow_le_rpow (by positivity) hbase_p (one_div_pos.mpr hp0).le
    rw [← Real.rpow_mul hdiff_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hf_nn, Real.mul_rpow hcJ_pos.le hden_pos.le,
      ← Real.rpow_natCast (r₂ - r₁) m, ← Real.rpow_mul hsub_pos.le, mul_one_div] at hrpow_inv
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂)
      (by positivity)) (by positivity)).trans hrpow_inv

/-- Cylinder layer-step dichotomy in the fast-diffusion regime $0 < p < 1$ across arbitrary nested
dyadic cylinders $0 < R \le r_1 < r_2 \le 2 R$ for any global weak solution with a.e. nonnegative
initial trace $u_{k - 1} \ge 0$. -/
theorem fast_layer_step_dichotomy {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C * (r₂ - r₁) ^ k * R ^ ((k : ℝ) * (κ - 1)) *
          f (fastLayerIntegral n κ u R r₁) ≤
        fastLayerIntegral n κ u R r₂ - fastLayerIntegral n κ u R r₁ ∨
       C * (r₂ - r₁) ^ ((m : ℝ) / p) * (f (fastLayerIntegral n κ u R r₁)) ^ (1 / p) ≤
        fastLayerIntegral n κ u R r₂ - fastLayerIntegral n κ u R r₁) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    fast_layer_step_dichotomy_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR hRr₁ hr₁₂ hr₂R huInit_nn ↦
    hC ha huInit hf hu hR hRr₁ hr₁₂ hr₂R fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end LayerStepDichotomies

/-! ### 3. Kiguradze Tail Linear Lower Bounds -/

section KiguradzeTailEstimates

private lemma continuousOn_setIntegral_scaledCylinder {n : ℕ} {κ R : ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hw : IntegrableOn w (scaledCylinder n (2 * R) κ) volume) :
    ContinuousOn (fun r ↦ ∫ z in scaledCylinder n r κ, w z) (Set.Icc R (2 * R)) := by
  let Q₂ := scaledCylinder n (2 * R) κ
  refine ContinuousOn.congr (f := fun r ↦ ∫ z in Q₂, (scaledCylinder n r κ).indicator w z) ?_
    fun r hr ↦ by
      dsimp only
      rw [setIntegral_indicator (measurableSet_scaledCylinder n r κ),
        Set.inter_eq_right.mpr (scaledCylinder_subset_scaledCylinder hr.2 (hR.trans_le hr.1) hκ)]
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := hR.trans_le hr₀.1
  let N₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.sphere 0 r₀ ×ˢ Set.univ
  let N₂ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ×ˢ {r₀ ^ κ}
  have hN₁ : volume N₁ = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_sphere_of_ne_zero volume (0 : EuclideanSpace ℝ (Fin n)) hr₀_pos.ne', zero_mul]
  have hN₂ : volume N₂ = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖w z‖)
    (Eventually.of_forall fun r ↦
      hw.aestronglyMeasurable.indicator (measurableSet_scaledCylinder n r κ))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hw.norm ?_
  filter_upwards [ae_restrict_mem (measurableSet_scaledCylinder n (2 * R) κ),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hN₁),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hN₂)] with z hzQ₂ hzN₁ hzN₂
  have hz1_ne : ‖z.1‖ ≠ r₀ := fun heq ↦ hzN₁ ⟨mem_sphere_zero_iff_norm.mpr heq, trivial⟩
  have hz2_ne : z.2 ≠ r₀ ^ κ := fun heq ↦
    hzN₂ ⟨mem_ball_zero_iff.mpr (mem_scaledCylinder.mp hzQ₂).1, heq⟩
  have hz2_pos : 0 < z.2 := (mem_scaledCylinder.mp hzQ₂).2.1
  have hrpow_cont : ContinuousAt (fun r : ℝ ↦ r ^ κ) r₀ :=
    (Real.continuous_rpow_const hκ.le).continuousAt
  by_cases hz₀ : z ∈ scaledCylinder n r₀ κ
  · rcases mem_scaledCylinder.mp hz₀ with ⟨h1, _, h2⟩
    have hev1 : ∀ᶠ r in 𝓝 r₀, ‖z.1‖ < r := Ioi_mem_nhds h1
    have hev2 : ∀ᶠ r in 𝓝 r₀, z.2 < r ^ κ := hrpow_cont.eventually (Ioi_mem_nhds h2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hev1.and hev2)] with r ⟨hr1, hr2⟩
    rw [Set.indicator_of_mem hz₀, Set.indicator_of_mem (mem_scaledCylinder.mpr ⟨hr1, hz2_pos, hr2⟩)]
  · have hout : r₀ < ‖z.1‖ ∨ r₀ ^ κ < z.2 := by
      rcases lt_or_gt_of_ne hz1_ne with h1 | h1
      · right
        exact lt_of_le_of_ne (not_lt.mp fun h2 ↦ hz₀ (mem_scaledCylinder.mpr ⟨h1, hz2_pos, h2⟩))
          hz2_ne.symm
      · exact Or.inl h1
    refine tendsto_const_nhds.congr' ?_
    rcases hout with h1 | h2
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with r hr1
      rw [Set.indicator_of_notMem hz₀,
        Set.indicator_of_notMem fun h ↦ (mem_scaledCylinder.mp h).1.not_gt hr1]
    · filter_upwards [nhdsWithin_le_nhds (hrpow_cont.eventually (Iio_mem_nhds h2))] with r hr2
      rw [Set.indicator_of_notMem hz₀,
        Set.indicator_of_notMem fun h ↦ (mem_scaledCylinder.mp h).2.2.not_gt hr2]

private lemma setIntegral_abs_rpow_pos_of_volume_ne_zero_pos {n : ℕ} {q κ R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hint : IntegrableOn (fun z ↦ |u z| ^ q) (scaledCylinder n R κ) volume)
    (hvol : 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0}) :
    0 < ∫ z in scaledCylinder n R κ, |u z| ^ q := by
  let Q := scaledCylinder n R κ
  have hnn : 0 ≤ ∫ z in Q, |u z| ^ q := setIntegral_nonneg (measurableSet_scaledCylinder n R κ)
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  refine lt_of_le_of_ne hnn fun heq ↦ hvol.ne' ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg (u z)) q) hint).mp heq.symm
  have hu0 : ∀ᵐ z ∂(volume.restrict Q), u z = 0 := by
    filter_upwards [hae] with z hz
    by_contra hne; exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hz
  rw [ae_iff, Measure.restrict_apply' (measurableSet_scaledCylinder n R κ)] at hu0
  exact measure_mono_null (fun _ hz ↦ Set.mem_inter hz.2 hz.1) hu0

private lemma exists_dyadic_partition_one {a b : ℝ} {G : ℝ → ℝ} (hab : a < b)
    (hle : G b ≤ 2 * G a) :
    ∃ (l : ℕ) (r : ℕ → ℝ), 1 ≤ l ∧ r 0 = a ∧ r l = b ∧
      (∀ i < l, r i < r (i + 1)) ∧ (∀ i < l, G (r i) = (2 : ℝ) ^ i * G a) ∧
      (∀ i < l, G (r (i + 1)) - G (r i) ≤ G (r i)) := by
  refine ⟨1, fun i ↦ if i = 0 then a else b, le_rfl, rfl, by simp, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [Nat.lt_one_iff.mp hi]; simpa using hab
  · rw [Nat.lt_one_iff.mp hi]; simp
  · rw [Nat.lt_one_iff.mp hi]; simp only [Nat.succ_ne_zero, ite_false, ite_true]; linarith

private lemma exists_dyadic_partition_aux :
    ∀ (N : ℕ) {a b : ℝ} {G : ℝ → ℝ}, a < b → ContinuousOn G (Set.Icc a b) →
      MonotoneOn G (Set.Icc a b) → 0 < G a → G b ≤ (2 : ℝ) ^ (N + 1) * G a →
      ∃ (l : ℕ) (r : ℕ → ℝ), 1 ≤ l ∧ r 0 = a ∧ r l = b ∧
        (∀ i < l, r i < r (i + 1)) ∧ (∀ i < l, G (r i) = (2 : ℝ) ^ i * G a) ∧
        (∀ i < l, G (r (i + 1)) - G (r i) ≤ G (r i))
  | 0, _, _, _, hab, _, _, _, hbound =>
    exists_dyadic_partition_one hab (by simpa using hbound)
  | N + 1, a, b, G, hab, hcont, hmono, hGa, hbound => by
    rcases le_or_gt (G b) (2 * G a) with hle | hgt
    · exact exists_dyadic_partition_one hab hle
    · obtain ⟨c, ⟨hac, hcb⟩, hGc⟩ := intermediate_value_Icc hab.le hcont
        ⟨by linarith, hgt.le⟩
      have hac_lt : a < c := lt_of_le_of_ne hac fun heq ↦ by subst heq; linarith
      have hcb_lt : c < b := lt_of_le_of_ne hcb fun heq ↦ by subst heq; linarith
      have hbound_c : G b ≤ (2 : ℝ) ^ (N + 1) * G c := by
        rw [hGc, ← mul_assoc, ← pow_succ]; exact hbound
      obtain ⟨l', r', hl', hr'0, hr'l, hr'_lt, hGr', hstep'⟩ :=
        exists_dyadic_partition_aux N hcb_lt (hcont.mono (Set.Icc_subset_Icc_left hac))
          (hmono.mono (Set.Icc_subset_Icc_left hac)) (by linarith) hbound_c
      refine ⟨l' + 1, fun i ↦ match i with | 0 => a | j + 1 => r' j, by omega, rfl, hr'l,
        fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · cases i with
        | zero => change a < r' 0; rw [hr'0]; exact hac_lt
        | succ j => exact hr'_lt j (by omega)
      · cases i with
        | zero => simp
        | succ j =>
          change G (r' j) = (2 : ℝ) ^ (j + 1) * G a
          rw [hGr' j (by omega), hGc, pow_succ]; ring
      · cases i with
        | zero => change G (r' 0) - G a ≤ G a; rw [hr'0, hGc]; linarith
        | succ j => exact hstep' j (by omega)

private lemma exists_dyadic_partition {R : ℝ} {G : ℝ → ℝ} (hR : 0 < R)
    (hcont : ContinuousOn G (Set.Icc R (2 * R))) (hmono : MonotoneOn G (Set.Icc R (2 * R)))
    (hGR : 0 < G R) :
    ∃ (l : ℕ) (r : ℕ → ℝ), 1 ≤ l ∧ r 0 = R ∧ r l = 2 * R ∧
      (∀ i < l, R ≤ r i ∧ r i < r (i + 1) ∧ r (i + 1) ≤ 2 * R) ∧
      (∀ i < l, G (r i) = (2 : ℝ) ^ i * G R) ∧
      (∀ i < l, G (r (i + 1)) - G (r i) ≤ G (r i)) := by
  have htwo_pow : ∀ N : ℕ, (N : ℝ) ≤ (2 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (G (2 * R) / G R)
  have hbound : G (2 * R) ≤ (2 : ℝ) ^ (N + 1) * G R := by
    have h1 : G (2 * R) ≤ (N : ℝ) * G R := (div_lt_iff₀ hGR).mp hN |>.le
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((htwo_pow N).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))) hGR.le)
  obtain ⟨l, r, hl, hr0, hrl, hlt, hGr, hstep⟩ :=
    exists_dyadic_partition_aux N (by linarith : R < 2 * R) hcont hmono hGR hbound
  have hmono_le : ∀ {i j}, i ≤ j → j ≤ l → r i ≤ r j := by
    intro i j hij hjl
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt_ij
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hlt j (by omega)).le
  refine ⟨l, r, hl, hr0, hrl, fun i hi ↦ ⟨?_, hlt i hi, ?_⟩, hGr, hstep⟩
  · rw [← hr0]; exact hmono_le (Nat.zero_le i) (by omega)
  · rw [← hrl]; exact hmono_le (Nat.le_refl (i + 1) |>.trans (by omega)) le_rfl

private lemma dyadic_interval_integral_ge {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) {θ s a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : 0 < s) (hb : 0 < b) :
    ((1 - θ) * min (θ ^ (a - 1)) 1) * (s ^ a / (f s) ^ b) ≤
      ∫ ζ in Set.Ioo (θ * s) s, ζ ^ (a - 1) / (f ζ) ^ b := by
  have hθs_pos : 0 < θ * s := mul_pos hθ0 hs
  have hθs_lt : θ * s < s := by nlinarith
  let g : ℝ → ℝ := fun ζ ↦ ζ ^ (a - 1) / (f ζ) ^ b
  have hg_cont : ContinuousOn g (Set.Icc (θ * s) s) := by
    have h1 : ContinuousOn (fun ζ : ℝ ↦ ζ ^ (a - 1)) (Set.Icc (θ * s) s) :=
      continuousOn_id.rpow_const fun ζ hζ ↦ Or.inl (hθs_pos.trans_le (Set.mem_Icc.mp hζ).1).ne'
    have h2 : ContinuousOn (fun ζ : ℝ ↦ (f ζ) ^ b) (Set.Icc (θ * s) s) :=
      (hf.continuousOn.mono fun ζ hζ ↦ (hθs_pos.trans_le (Set.mem_Icc.mp hζ).1).le).rpow_const
        fun ζ hζ ↦ Or.inl (hf.pos (hθs_pos.trans_le (Set.mem_Icc.mp hζ).1)).ne'
    exact h1.div h2 fun ζ hζ ↦
      (Real.rpow_pos_of_pos (hf.pos (hθs_pos.trans_le (Set.mem_Icc.mp hζ).1)) b).ne'
  have hg_int : IntegrableOn g (Set.Ioo (θ * s) s) volume :=
    (hg_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let M : ℝ := min (θ ^ (a - 1)) 1 * (s ^ (a - 1) / (f s) ^ b)
  have hfs_pos : 0 < (f s) ^ b := Real.rpow_pos_of_pos (hf.pos hs) b
  have hpt : ∀ ζ ∈ Set.Ioo (θ * s) s, M ≤ g ζ := fun ζ hζ ↦ by
    have hζ_pos : 0 < ζ := hθs_pos.trans hζ.1
    have hpow : min (θ ^ (a - 1)) 1 * s ^ (a - 1) ≤ ζ ^ (a - 1) := by
      rcases le_or_gt 0 (a - 1) with hexp | hexp
      · calc
          min (θ ^ (a - 1)) 1 * s ^ (a - 1)
              ≤ θ ^ (a - 1) * s ^ (a - 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs.le _)
          _ = (θ * s) ^ (a - 1) := (Real.mul_rpow hθ0.le hs.le).symm
          _ ≤ ζ ^ (a - 1) := Real.rpow_le_rpow hθs_pos.le hζ.1.le hexp
      · calc
          min (θ ^ (a - 1)) 1 * s ^ (a - 1)
              ≤ 1 * s ^ (a - 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hs.le _)
          _ = s ^ (a - 1) := one_mul _
          _ ≤ ζ ^ (a - 1) := by
            rw [show a - 1 = -(1 - a) by ring, Real.rpow_neg hs.le, Real.rpow_neg hζ_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hζ_pos _)
              (Real.rpow_le_rpow hζ_pos.le hζ.2.le (by linarith))
    have hf_le : (f ζ) ^ b ≤ (f s) ^ b := Real.rpow_le_rpow (hf.pos hζ_pos).le
      (hf.monotoneOn hζ_pos.le hs.le hζ.2.le) hb.le
    calc
      M = (min (θ ^ (a - 1)) 1 * s ^ (a - 1)) / (f s) ^ b := (mul_div_assoc _ _ _).symm
      _ ≤ ζ ^ (a - 1) / (f s) ^ b := div_le_div_of_nonneg_right hpow hfs_pos.le
      _ ≤ ζ ^ (a - 1) / (f ζ) ^ b := div_le_div_of_nonneg_left (Real.rpow_nonneg hζ_pos.le _)
          (Real.rpow_pos_of_pos (hf.pos hζ_pos) b) hf_le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo (θ * s) s) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hint_le := setIntegral_mono_on hconst_int hg_int measurableSet_Ioo hpt
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal
    (sub_pos.mpr hθs_lt).le, smul_eq_mul] at hint_le
  refine (le_of_eq ?_).trans hint_le
  dsimp [M]
  have hsa : s * s ^ (a - 1) = s ^ a := by
    rw [show s * s ^ (a - 1) = s ^ (1 : ℝ) * s ^ (a - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hs, add_sub_cancel]
  calc
    (1 - θ) * min (θ ^ (a - 1)) 1 * (s ^ a / f s ^ b)
        = (1 - θ) * min (θ ^ (a - 1)) 1 * ((s * s ^ (a - 1)) / f s ^ b) := by rw [hsa]
    _ = (s - θ * s) * (min (θ ^ (a - 1)) 1 * (s ^ (a - 1) / f s ^ b)) := by ring

private lemma sum_setIntegral_Ioo_le_Ioi {θ ξ₀ : ℝ} {g : ℝ → ℝ} (S : Finset ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ₀ : 0 < ξ₀)
    (hg_int : IntegrableOn g (Set.Ioi ξ₀) volume) (hg_nn : ∀ ζ ∈ Set.Ioi ξ₀, 0 ≤ g ζ) :
    ∑ i ∈ S, (∫ ζ in Set.Ioo ((θ⁻¹) ^ i * ξ₀) ((θ⁻¹) ^ (i + 1) * ξ₀), g ζ) ≤
      ∫ ζ in Set.Ioi ξ₀, g ζ := by
  let ξ : ℕ → ℝ := fun i ↦ (θ⁻¹) ^ i * ξ₀
  have hinv_gt : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  have hmono : StrictMono ξ := fun i j hij ↦
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hinv_gt hij) hξ₀
  have hsub : ∀ i : ℕ, Set.Ioo (ξ i) (ξ (i + 1)) ⊆ Set.Ioi ξ₀ := fun i ζ hζ ↦ by
    have h0 : ξ₀ ≤ ξ i := by simpa [ξ] using hmono.monotone (Nat.zero_le i)
    exact h0.trans_lt hζ.1
  have hdisj : Set.Pairwise (↑S) (Disjoint on fun i ↦ Set.Ioo (ξ i) (ξ (i + 1))) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun ζ h1 h2 ↦ (h1.2.trans_le (hmono.monotone hlt)).not_gt h2.1
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun ζ h1 h2 ↦ (h2.2.trans_le (hmono.monotone hgt)).not_gt h1.1
  have hind : ∀ i : ℕ, ∫ ζ in Set.Ioo (ξ i) (ξ (i + 1)), g ζ =
      ∫ ζ in Set.Ioi ξ₀, (Set.Ioo (ξ i) (ξ (i + 1))).indicator g ζ := fun i ↦ by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (hsub i)]
  simp_rw [show ∀ i, (θ⁻¹) ^ i * ξ₀ = ξ i from fun _ ↦ rfl, hind]
  rw [← integral_finsetSum S fun _ _ ↦ hg_int.indicator measurableSet_Ioo]
  refine setIntegral_mono_on
    (integrable_finsetSum S fun _ _ ↦ hg_int.indicator measurableSet_Ioo)
    hg_int measurableSet_Ioi fun ζ hζ ↦ ?_
  classical
  by_cases hex : ∃ i ∈ S, ζ ∈ Set.Ioo (ξ i) (ξ (i + 1))
  · rcases hex with ⟨i₀, hi₀S, hζ0⟩
    rw [Finset.sum_eq_single i₀]
    · exact (Set.indicator_of_mem hζ0 g).le
    · intro j hjS hne
      exact Set.indicator_of_notMem
        (fun hζj ↦ Set.disjoint_left.mp (hdisj hjS hi₀S hne) hζj hζ0) g
    · intro hnot; exact absurd hi₀S hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hex i hi) g]
    exact hg_nn ζ hζ

private lemma kiguradzeTail_ge_of_dyadic_steps {k m : ℕ} {p κ θ c_t c_x : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hct : 0 < c_t) (hcx : 0 < c_x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {R ξ₀ : ℝ} {l : ℕ} {r : ℕ → ℝ},
      IsAdmissibleNonlinearity p f → HasFiniteUpperTimeIntegral k f →
      HasFiniteUpperSpaceIntegral m p f → 0 < R → 0 < ξ₀ →
      r 0 = R → r l = 2 * R → (∀ i < l, r i < r (i + 1)) →
      (∀ i < l,
        c_t * R ^ (κ - 1) * (r (i + 1) - r i) ≤
          ((θ⁻¹) ^ (i + 1) * ξ₀) ^ ((1 : ℝ) / k) /
            (f ((θ⁻¹) ^ (i + 1) * ξ₀)) ^ ((1 : ℝ) / k) ∨
        c_x * (r (i + 1) - r i) ≤
          ((θ⁻¹) ^ (i + 1) * ξ₀) ^ (p / m) /
            (f ((θ⁻¹) ^ (i + 1) * ξ₀)) ^ ((1 : ℝ) / m)) →
      C * R ≤ kiguradzeTail k m p κ f ξ₀ := by
  let d_t : ℝ := (1 - θ) * min (θ ^ ((1 : ℝ) / k - 1)) 1
  let d_x : ℝ := (1 - θ) * min (θ ^ (p / m - 1)) 1
  have hdt_pos : 0 < d_t := mul_pos (sub_pos.mpr hθ1)
    (lt_min (Real.rpow_pos_of_pos hθ0 _) zero_lt_one)
  have hdx_pos : 0 < d_x := mul_pos (sub_pos.mpr hθ1)
    (lt_min (Real.rpow_pos_of_pos hθ0 _) zero_lt_one)
  let C₁ : ℝ := (d_t * c_t / 2) ^ (1 / κ)
  let C₂ : ℝ := d_x * c_x / 2
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (half_pos (mul_pos hdt_pos hct)) (1 / κ)
  have hC₂_pos : 0 < C₂ := half_pos (mul_pos hdx_pos hcx)
  refine ⟨min C₁ C₂, lt_min hC₁_pos hC₂_pos,
    fun {f R ξ₀ l r} hf ht hsp hR hξ₀ hr0 hrl hlt hstep ↦ ?_⟩
  classical
  let ξ : ℕ → ℝ := fun i ↦ (θ⁻¹) ^ i * ξ₀
  have hξ_pos : ∀ i, 0 < ξ i := fun i ↦ mul_pos (pow_pos (inv_pos.mpr hθ0) i) hξ₀
  have hθ_ξ : ∀ i, θ * ξ (i + 1) = ξ i := fun i ↦ by
    dsimp [ξ]; rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul]
  let P : ℕ → Prop := fun i ↦ c_t * R ^ (κ - 1) * (r (i + 1) - r i) ≤
    (ξ (i + 1)) ^ ((1 : ℝ) / k) / (f (ξ (i + 1))) ^ ((1 : ℝ) / k)
  let Ξ₁ := (Finset.range l).filter P
  let Ξ₂ := (Finset.range l).filter (fun i ↦ ¬ P i)
  have htel : ∀ j : ℕ, ∑ i ∈ Finset.range j, (r (i + 1) - r i) = r j - r 0 := fun j ↦ by
    induction j with | zero => simp | succ j ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_R : (∑ i ∈ Ξ₁, (r (i + 1) - r i)) + (∑ i ∈ Ξ₂, (r (i + 1) - r i)) = R := by
    rw [Finset.sum_filter_add_sum_filter_not, htel l, hrl, hr0]; ring
  have ht_nn : 0 ≤ ∫ ζ in Set.Ioi ξ₀, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k) :=
    setIntegral_nonneg measurableSet_Ioi fun ζ hζ ↦
      div_nonneg (Real.rpow_nonneg (hξ₀.trans hζ).le _)
        (Real.rpow_nonneg (hf.pos (hξ₀.trans hζ)).le _)
  have hx_nn : 0 ≤ ∫ ζ in Set.Ioi ξ₀, ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m) :=
    setIntegral_nonneg measurableSet_Ioi fun ζ hζ ↦
      div_nonneg (Real.rpow_nonneg (hξ₀.trans hζ).le _)
        (Real.rpow_nonneg (hf.pos (hξ₀.trans hζ)).le _)
  rw [kiguradzeTail_apply]
  rcases le_or_gt (R / 2) (∑ i ∈ Ξ₁, (r (i + 1) - r i)) with hcase | hcase
  · have hk_inv : 0 < (1 : ℝ) / k := one_div_pos.mpr (Nat.cast_pos.mpr hk)
    have hterm : ∀ i ∈ Ξ₁, (d_t * (c_t * R ^ (κ - 1))) * (r (i + 1) - r i) ≤
        ∫ ζ in Set.Ioo (ξ i) (ξ (i + 1)), ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k) := by
      intro i hi
      have hPi : P i := (Finset.mem_filter.mp hi).2
      have hdy := dyadic_interval_integral_ge hf hθ0 hθ1 (hξ_pos (i + 1)) hk_inv
        (a := (1 : ℝ) / k)
      rw [hθ_ξ i] at hdy
      exact ((mul_assoc d_t (c_t * R ^ (κ - 1)) _).symm ▸
        mul_le_mul_of_nonneg_left hPi hdt_pos.le).trans hdy
    have hsum_le := ((Finset.mul_sum Ξ₁ (fun i ↦ r (i + 1) - r i)
      (d_t * (c_t * R ^ (κ - 1)))).le.trans (Finset.sum_le_sum hterm)).trans
      (sum_setIntegral_Ioo_le_Ioi Ξ₁ hθ0 hθ1 hξ₀ (integrableOn_timeUpper_of_pos hf ht hξ₀)
        fun ζ hζ ↦ div_nonneg (Real.rpow_nonneg (hξ₀.trans hζ).le _)
          (Real.rpow_nonneg (hf.pos (hξ₀.trans hζ)).le _))
    have hRκ : (d_t * c_t / 2) * R ^ κ ≤
        ∫ ζ in Set.Ioi ξ₀, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k) := by
      have hmul := mul_le_mul_of_nonneg_left hcase
        (mul_nonneg hdt_pos.le (mul_nonneg hct.le (Real.rpow_nonneg hR.le (κ - 1))))
      have heq : (d_t * (c_t * R ^ (κ - 1))) * (R / 2) = (d_t * c_t / 2) * R ^ κ := by
        have hR1 : R ^ (κ - 1) * R = R ^ κ := by
          rw [show R ^ (κ - 1) * R = R ^ (κ - 1) * R ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hR, sub_add_cancel]
        calc
          (d_t * (c_t * R ^ (κ - 1))) * (R / 2) = (d_t * c_t / 2) * (R ^ (κ - 1) * R) := by ring
          _ = (d_t * c_t / 2) * R ^ κ := by rw [hR1]
      exact (heq ▸ hmul).trans hsum_le
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (half_pos (mul_pos hdt_pos hct)).le (Real.rpow_nonneg hR.le κ)) hRκ
      (one_div_pos.mpr hκ).le
    rw [Real.mul_rpow (half_pos (mul_pos hdt_pos hct)).le (Real.rpow_nonneg hR.le κ),
      ← Real.rpow_mul hR.le, mul_one_div_cancel hκ.ne', Real.rpow_one] at hrpow
    exact (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) hR.le).trans
      (hrpow.trans (le_add_of_nonneg_right hx_nn))
  · have hcase2 : R / 2 ≤ ∑ i ∈ Ξ₂, (r (i + 1) - r i) := by linarith
    have hm_inv : 0 < (1 : ℝ) / m := one_div_pos.mpr (Nat.cast_pos.mpr hm)
    have hterm : ∀ i ∈ Ξ₂, (d_x * c_x) * (r (i + 1) - r i) ≤
        ∫ ζ in Set.Ioo (ξ i) (ξ (i + 1)), ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_mem, hnotP⟩
      have hQi := (hstep i (Finset.mem_range.mp hi_mem)).resolve_left hnotP
      have hdy := dyadic_interval_integral_ge hf hθ0 hθ1 (hξ_pos (i + 1)) hm_inv
        (a := p / m)
      rw [hθ_ξ i] at hdy
      exact ((mul_assoc d_x c_x _).symm ▸
        mul_le_mul_of_nonneg_left hQi hdx_pos.le).trans hdy
    have hsum_le := ((Finset.mul_sum Ξ₂ (fun i ↦ r (i + 1) - r i) (d_x * c_x)).le.trans
      (Finset.sum_le_sum hterm)).trans
      (sum_setIntegral_Ioo_le_Ioi Ξ₂ hθ0 hθ1 hξ₀ (integrableOn_spaceUpper_of_pos hf hsp hξ₀)
        fun ζ hζ ↦ div_nonneg (Real.rpow_nonneg (hξ₀.trans hζ).le _)
          (Real.rpow_nonneg (hf.pos (hξ₀.trans hζ)).le _))
    have hR1 : C₂ * R ≤ ∫ ζ in Set.Ioi ξ₀, ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m) :=
      ((show C₂ * R = (d_x * c_x) * (R / 2) by dsimp [C₂]; ring) ▸
        mul_le_mul_of_nonneg_left hcase2 (mul_nonneg hdx_pos.le hcx.le)).trans hsum_le
    exact (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) hR.le).trans
      (hR1.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht_nn (1 / κ))))

/-- Kiguradze–Kvinikadze tail linear lower bound $F_\varkappa(\cdot) \ge C R$ in the slow-diffusion
regime $p \ge 1$ whenever $u \ne 0$ on a positive-measure subset of $Q_R^\varkappa$ and concentric
ball integrals of $u_{k - 1}$ are nonnegative on $(R, 2 R)$. -/
theorem kiguradzeTail_slow_ge_linear_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → HasFiniteUpperTimeIntegral k f →
      HasFiniteUpperSpaceIntegral m p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0} →
      (∀ ρ ∈ Set.Ioo R (2 * R),
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * R ≤ kiguradzeTail k m p κ f
        (((σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    slow_layer_step_dichotomy_of_ballIntegral_nonneg hn hk hm hA hp hκ
  let θ : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := by
    simpa [θ] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (neg_lt_zero.mpr (one_div_pos.mpr hp_pos))
  let c_t : ℝ := C₀ ^ (1 / ((k : ℝ) * p))
  let c_x : ℝ := C₀ ^ ((1 : ℝ) / m)
  obtain ⟨C, hC_pos, htail⟩ := kiguradzeTail_ge_of_dyadic_steps (p := p) (c_t := c_t) (c_x := c_x)
    hk hm hκ hθ0 hθ1 (Real.rpow_pos_of_pos hC₀_pos _) (Real.rpow_pos_of_pos hC₀_pos _)
  let B₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hB₁_pos : 0 < B₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let σ : ℝ := 1 / (2 * B₁ * (2 : ℝ) ^ ((n : ℝ) + κ))
  have hσ_pos : 0 < σ :=
    one_div_pos.mpr (mul_pos (mul_pos two_pos hB₁_pos) (Real.rpow_pos_of_pos two_pos _))
  refine ⟨C, σ, hC_pos, hσ_pos,
    fun {a uInit f u R} ha huInit hf ht hsp hu hR hvol hball ↦ ?_⟩
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, hup, _, _⟩
  let G : ℝ → ℝ := slowLayerIntegral n p κ u R
  have hV₂_pos : 0 < (volume (scaledCylinder n (2 * R) κ)).toReal :=
    toReal_volume_scaledCylinder_pos (by linarith) κ
  have hGR_pos : 0 < G R := mul_pos (one_div_pos.mpr hV₂_pos)
    (setIntegral_abs_rpow_pos_of_volume_ne_zero_pos
      (hup.integrableOn_abs_rpow_scaledCylinder hp_pos R κ) hvol)
  have hG_cont : ContinuousOn G (Set.Icc R (2 * R)) := by
    dsimp [G]; rw [slowLayerIntegral_def]
    exact continuousOn_const.mul (continuousOn_setIntegral_scaledCylinder hκ hR
      (hup.integrableOn_abs_rpow_scaledCylinder hp_pos (2 * R) κ))
  have hG_mono : MonotoneOn G (Set.Icc R (2 * R)) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    rw [← sub_nonneg, slowLayerIntegral_sub_eq hp_pos hup (hR.trans_le hr₁.1) hr₁₂ hκ]
    exact mul_nonneg (one_div_nonneg.mpr hV₂_pos.le) (setIntegral_nonneg
      ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  obtain ⟨l, r, _, hr0, hrl, hr_bounds, hGr, hstep_le⟩ :=
    exists_dyadic_partition hR hG_cont hG_mono hGR_pos
  let ξ₀ : ℝ := (G R / 2) ^ (1 / p)
  have hξ₀_pos : 0 < ξ₀ := Real.rpow_pos_of_pos (half_pos hGR_pos) _
  have hξ₀_eq : ξ₀ =
      (((σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p) ^ (1 / p)) := by
    dsimp [ξ₀, G, σ]
    congr 1
    rw [slowLayerIntegral_apply, toReal_volume_scaledCylinder (by linarith : 0 < 2 * R) κ,
      Real.mul_rpow two_pos.le hR.le]
    have hR_ne : R ^ ((n : ℝ) + κ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have h2_ne : (2 : ℝ) ^ ((n : ℝ) + κ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    dsimp [B₁]; field_simp [hB₁_pos.ne', h2_ne, hR_ne]
  rw [← hξ₀_eq]
  refine htail hf ht hsp hR hξ₀_pos hr0 hrl (fun i hi ↦ (hr_bounds i hi).2.1) fun i hi ↦ ?_
  rcases hr_bounds i hi with ⟨hRr_i, hri_lt, hri1_le⟩
  have hball_i : ∀ ρ ∈ Set.Ioo (r i) (r (i + 1)),
      0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x :=
    fun ρ hρ ↦ hball ρ ⟨hRr_i.trans_lt hρ.1, hρ.2.trans_le hri1_le⟩
  have hθ_inv : θ⁻¹ = (2 : ℝ) ^ (1 / p) := by dsimp [θ]; rw [Real.rpow_neg two_pos.le, inv_inv]
  have hGri_pos : 0 < G (r i) := by rw [hGr i hi]; exact mul_pos (pow_pos two_pos i) hGR_pos
  have hξ_i1 : (θ⁻¹) ^ (i + 1) * ξ₀ = G (r i) ^ (1 / p) := by
    rw [hθ_inv, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)) (i + 1), ← Real.rpow_mul two_pos.le,
      mul_comm (1 / p), Real.rpow_mul two_pos.le, Real.rpow_natCast]
    dsimp [ξ₀]
    rw [← Real.mul_rpow (pow_nonneg two_pos.le _) (half_pos hGR_pos).le, hGr i hi]
    congr 1; rw [pow_succ]; ring
  have hsub_pos : 0 < r (i + 1) - r i := sub_pos.mpr hri_lt
  have hf_pos : 0 < f (G (r i) ^ (1 / p)) := hf.pos (Real.rpow_pos_of_pos hGri_pos _)
  rcases hC₀ ha huInit hf hu hR hRr_i hri_lt hri1_le hball_i with hd1 | hd2
  · left
    have h1 := hd1.trans (hstep_le i hi)
    have hkp_pos : 0 < (k : ℝ) * p := mul_pos (Nat.cast_pos.mpr hk) hp_pos
    have hrpow := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hkp_pos).le
    have hlhs : (C₀ * (r (i + 1) - r i) ^ ((k : ℝ) * p) * R ^ ((k : ℝ) * p * (κ - 1)) *
        f (G (r i) ^ (1 / p)) ^ p) ^ (1 / ((k : ℝ) * p)) =
        c_t * (r (i + 1) - r i) * R ^ (κ - 1) * (f (G (r i) ^ (1 / p))) ^ ((1 : ℝ) / k) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₀_pos.le (by positivity),
        ← Real.rpow_mul hsub_pos.le, mul_one_div_cancel hkp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hR.le,
        show (k : ℝ) * p * (κ - 1) * (1 / ((k : ℝ) * p)) = κ - 1 by field_simp [hkp_pos.ne'],
        ← Real.rpow_mul hf_pos.le,
        show p * (1 / ((k : ℝ) * p)) = (1 : ℝ) / k by
          have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'; field_simp [hk_ne, hp_pos.ne']]
    have hrhs : G (r i) ^ (1 / ((k : ℝ) * p)) = (G (r i) ^ (1 / p)) ^ ((1 : ℝ) / k) := by
      rw [← Real.rpow_mul hGri_pos.le]; congr 1; field_simp
    rw [hlhs, hrhs] at hrpow
    rw [hξ_i1, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _)]
    exact (by ring_nf :
      c_t * R ^ (κ - 1) * (r (i + 1) - r i) * f (G (r i) ^ (1 / p)) ^ ((1 : ℝ) / k) =
      c_t * (r (i + 1) - r i) * R ^ (κ - 1) * f (G (r i) ^ (1 / p)) ^ ((1 : ℝ) / k)).trans_le hrpow
  · right
    have h1 := hd2.trans (hstep_le i hi)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrpow := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hm_pos).le
    have hlhs : (C₀ * (r (i + 1) - r i) ^ m * f (G (r i) ^ (1 / p))) ^ ((1 : ℝ) / m) =
        c_x * (r (i + 1) - r i) * (f (G (r i) ^ (1 / p))) ^ ((1 : ℝ) / m) := by
      rw [Real.mul_rpow (by positivity) hf_pos.le, Real.mul_rpow hC₀_pos.le (by positivity),
        ← Real.rpow_natCast (r (i + 1) - r i) m, ← Real.rpow_mul hsub_pos.le,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    have hrhs : G (r i) ^ ((1 : ℝ) / m) = (G (r i) ^ (1 / p)) ^ (p / m) := by
      rw [← Real.rpow_mul hGri_pos.le]; congr 1; field_simp [hp_pos.ne']
    rw [hlhs, hrhs] at hrpow
    rwa [hξ_i1, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _)]

/-- Kiguradze–Kvinikadze tail linear lower bound $F_\varkappa(\cdot) \ge C R$ in the slow-diffusion
regime $p \ge 1$ for any global weak solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$
and $u \ne 0$ on a positive-measure subset of $Q_R^\varkappa$. -/
theorem kiguradzeTail_slow_ge_linear {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → HasFiniteUpperTimeIntegral k f →
      HasFiniteUpperSpaceIntegral m p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0} →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * R ≤ kiguradzeTail k m p κ f
        (((σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p) ^ (1 / p)) := by
  obtain ⟨C, σ, hC_pos, hσ_pos, h⟩ :=
    kiguradzeTail_slow_ge_linear_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, σ, hC_pos, hσ_pos, fun ha huInit hf ht hsp hu hR hvol huInit_nn ↦
    h ha huInit hf ht hsp hu hR hvol fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

/-- Kiguradze–Kvinikadze tail linear lower bound $F_\varkappa(\cdot) \ge C R$ in the fast-diffusion
regime $0 < p < 1$ whenever $u \ne 0$ on a positive-measure subset of $Q_R^\varkappa$ and concentric
ball integrals of $u_{k - 1}$ are nonnegative on $(R, 2 R)$. -/
theorem kiguradzeTail_fast_ge_linear_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → HasFiniteUpperTimeIntegral k f →
      HasFiniteUpperSpaceIntegral m p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0} →
      (∀ ρ ∈ Set.Ioo R (2 * R),
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * R ≤ kiguradzeTail k m p κ f
        ((σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    fast_layer_step_dichotomy_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  let c_t : ℝ := C₀ ^ ((1 : ℝ) / k)
  let c_x : ℝ := C₀ ^ (p / m)
  obtain ⟨C, hC_pos, htail⟩ := kiguradzeTail_ge_of_dyadic_steps (p := p) (θ := 1 / 2)
    (c_t := c_t) (c_x := c_x) hk hm hκ (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hC₀_pos _) (Real.rpow_pos_of_pos hC₀_pos _)
  let B₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hB₁_pos : 0 < B₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let σ : ℝ := 1 / (2 * B₁ * (2 : ℝ) ^ ((n : ℝ) + κ))
  have hσ_pos : 0 < σ :=
    one_div_pos.mpr (mul_pos (mul_pos two_pos hB₁_pos) (Real.rpow_pos_of_pos two_pos _))
  refine ⟨C, σ, hC_pos, hσ_pos,
    fun {a uInit f u R} ha huInit hf ht hsp hu hR hvol hball ↦ ?_⟩
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, _, _, _⟩
  let G : ℝ → ℝ := fastLayerIntegral n κ u R
  have hV₂_pos : 0 < (volume (scaledCylinder n (2 * R) κ)).toReal :=
    toReal_volume_scaledCylinder_pos (by linarith) κ
  have h1_int : IntegrableOn (fun z ↦ |u z| ^ (1 : ℝ)) (scaledCylinder n R κ) volume := by
    simpa only [IntegrableOn, Real.rpow_one] using (hu1.integrableOn_scaledCylinder R κ).abs
  have hGR_pos : 0 < G R := mul_pos (one_div_pos.mpr hV₂_pos)
    (by simpa only [Real.rpow_one] using
      setIntegral_abs_rpow_pos_of_volume_ne_zero_pos h1_int hvol)
  have hG_cont : ContinuousOn G (Set.Icc R (2 * R)) := by
    dsimp [G]; rw [fastLayerIntegral_def]
    exact continuousOn_const.mul (continuousOn_setIntegral_scaledCylinder hκ hR
      (hu1.integrableOn_scaledCylinder (2 * R) κ).abs)
  have hG_mono : MonotoneOn G (Set.Icc R (2 * R)) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    rw [← sub_nonneg, fastLayerIntegral_sub_eq hu1 (hR.trans_le hr₁.1) hr₁₂ hκ]
    exact mul_nonneg (one_div_nonneg.mpr hV₂_pos.le) (setIntegral_nonneg
      ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
      fun _ _ ↦ abs_nonneg _)
  obtain ⟨l, r, _, hr0, hrl, hr_bounds, hGr, hstep_le⟩ :=
    exists_dyadic_partition hR hG_cont hG_mono hGR_pos
  let ξ₀ : ℝ := G R / 2
  have hξ₀_pos : 0 < ξ₀ := half_pos hGR_pos
  have hξ₀_eq : ξ₀ = (σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| := by
    dsimp [ξ₀, G, σ]
    rw [fastLayerIntegral_apply, toReal_volume_scaledCylinder (by linarith : 0 < 2 * R) κ,
      Real.mul_rpow two_pos.le hR.le]
    have hR_ne : R ^ ((n : ℝ) + κ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have h2_ne : (2 : ℝ) ^ ((n : ℝ) + κ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    dsimp [B₁]; field_simp [hB₁_pos.ne', h2_ne, hR_ne]
  rw [← hξ₀_eq]
  refine htail hf ht hsp hR hξ₀_pos hr0 hrl (fun i hi ↦ (hr_bounds i hi).2.1) fun i hi ↦ ?_
  rcases hr_bounds i hi with ⟨hRr_i, hri_lt, hri1_le⟩
  have hball_i : ∀ ρ ∈ Set.Ioo (r i) (r (i + 1)),
      0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x :=
    fun ρ hρ ↦ hball ρ ⟨hRr_i.trans_lt hρ.1, hρ.2.trans_le hri1_le⟩
  have hGri_pos : 0 < G (r i) := by rw [hGr i hi]; exact mul_pos (pow_pos two_pos i) hGR_pos
  have hξ_i1 : ((1 / 2 : ℝ)⁻¹) ^ (i + 1) * ξ₀ = G (r i) := by
    rw [one_div, inv_inv, hGr i hi]; dsimp [ξ₀]; rw [pow_succ]; ring
  have hsub_pos : 0 < r (i + 1) - r i := sub_pos.mpr hri_lt
  have hf_pos : 0 < f (G (r i)) := hf.pos hGri_pos
  rcases hC₀ ha huInit hf hu hR hRr_i hri_lt hri1_le hball_i with hd1 | hd2
  · left
    have h1 := hd1.trans (hstep_le i hi)
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrpow := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hk_pos).le
    have hlhs : (C₀ * (r (i + 1) - r i) ^ k * R ^ ((k : ℝ) * (κ - 1)) *
        f (G (r i))) ^ ((1 : ℝ) / k) =
        c_t * R ^ (κ - 1) * (r (i + 1) - r i) * (f (G (r i))) ^ ((1 : ℝ) / k) := by
      rw [Real.mul_rpow (by positivity) hf_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₀_pos.le (by positivity),
        ← Real.rpow_natCast (r (i + 1) - r i) k, ← Real.rpow_mul hsub_pos.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one, ← Real.rpow_mul hR.le,
        show (k : ℝ) * (κ - 1) * ((1 : ℝ) / k) = κ - 1 by field_simp [hk_pos.ne']]
      ring
    rw [hlhs] at hrpow
    rwa [hξ_i1, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _)]
  · right
    have h1 := hd2.trans (hstep_le i hi)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpm_pos : 0 < p / m := div_pos hp0 hm_pos
    have hrpow := Real.rpow_le_rpow (by positivity) h1 hpm_pos.le
    have hlhs : (C₀ * (r (i + 1) - r i) ^ ((m : ℝ) / p) *
        f (G (r i)) ^ (1 / p)) ^ (p / m) =
        c_x * (r (i + 1) - r i) * (f (G (r i))) ^ ((1 : ℝ) / m) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₀_pos.le (by positivity),
        ← Real.rpow_mul hsub_pos.le,
        show ((m : ℝ) / p) * (p / m) = 1 by field_simp [hm_pos.ne', hp0.ne'], Real.rpow_one,
        ← Real.rpow_mul hf_pos.le,
        show (1 / p) * (p / m) = (1 : ℝ) / m by field_simp [hm_pos.ne', hp0.ne']]
    rw [hlhs] at hrpow
    rwa [hξ_i1, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _)]

/-- Kiguradze–Kvinikadze tail linear lower bound $F_\varkappa(\cdot) \ge C R$ in the fast-diffusion
regime $0 < p < 1$ for any global weak solution with a.e. nonnegative initial trace
$u_{k - 1} \ge 0$ and $u \ne 0$ on a positive-measure subset of $Q_R^\varkappa$. -/
theorem kiguradzeTail_fast_ge_linear {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → HasFiniteUpperTimeIntegral k f →
      HasFiniteUpperSpaceIntegral m p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0} →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * R ≤ kiguradzeTail k m p κ f
        ((σ / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|) := by
  obtain ⟨C, σ, hC_pos, hσ_pos, h⟩ :=
    kiguradzeTail_fast_ge_linear_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  exact ⟨C, σ, hC_pos, hσ_pos, fun ha huInit hf ht hsp hu hR hvol huInit_nn ↦
    h ha huInit hf ht hsp hu hR hvol fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end KiguradzeTailEstimates

end Papers.arxiv_2309_00574
