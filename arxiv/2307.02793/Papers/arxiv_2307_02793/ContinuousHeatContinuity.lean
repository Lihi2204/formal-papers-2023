module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeatFubini

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the Stationarity Residual on `(0, ∞)^N`

This module proves continuity of `heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB)`
on the open positive orthant `(0, ∞)^N` (`continuousOn_heatStationaryResidual_heatInvariantDensity`)
via dominated convergence on neighborhood boxes (`arXiv:2307.02793v2`, Sections 4–5).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

private lemma continuousOn_prodExponentialDensity_snd {N : ℕ} (m : Fin N → ℝ) :
    ContinuousOn (fun w : Fin N → ℝ ↦ prodExponentialDensity m w) (posDomain N) := by
  have heq : Set.EqOn (fun w : Fin N → ℝ ↦ prodExponentialDensity m w)
      (fun w : Fin N → ℝ ↦ ∏ k : Fin N, (m k)⁻¹ * Real.exp (-((m k)⁻¹ * w k)))
      (posDomain N) := by
    intro w hw; dsimp only; rw [prodExponentialDensity_def]
    exact Finset.prod_congr rfl fun k _ ↦
      exponentialDensity_of_nonneg (m k) (mem_posDomain.mp hw k).le
  refine ContinuousOn.congr ?_ heq
  exact continuousOn_finsetProd Finset.univ fun k _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_apply k)).neg))).continuousOn

private lemma continuousOn_heatInvariantDensity {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) :
    ContinuousOn (heatInvariantDensity N TA TB) (posDomain N) := by
  have heq : heatInvariantDensity N TA TB =
      fun w ↦ (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, prodExponentialDensity m w := by
    ext w; exact heatInvariantDensity_def N TA TB w
  rw [heq]
  refine continuousOn_const.mul ?_
  refine continuousOn_of_dominated (bound := fun _ : Fin N → ℝ ↦ TA⁻¹ ^ N)
    (fun w _ ↦ (integrableOn_orderSimplex_prodExponentialDensity hTA w).aestronglyMeasurable)
    (fun w _ ↦ ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) fun m hm ↦ by
      rw [Real.norm_of_nonneg (prodExponentialDensity_nonneg (fun k ↦ hTA.trans_le (hm.2 k).1) w)]
      exact prodExponentialDensity_le_pow hTA (fun k ↦ (hm.2 k).1) w)
    (integrableOn_const (C := TA⁻¹ ^ N) (isCompact_orderSimplex N TA TB).measure_lt_top.ne)
    (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) fun m _ ↦
      continuousOn_prodExponentialDensity_snd m)

private lemma continuousAt_heatInvariantDensity_of_mem {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {w : Fin N → ℝ} (hw : w ∈ posDomain N) :
    ContinuousAt (heatInvariantDensity N TA TB) w :=
  (continuousOn_heatInvariantDensity hTA w hw).continuousAt ((isOpen_posDomain N).mem_nhds hw)

private lemma box_mem_nhds_posDomain {N : ℕ} {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    {w : Fin N → ℝ | ∀ k : Fin N, z k / 2 < w k ∧ w k < 2 * z k} ∈ 𝓝 z := by
  have hopen : IsOpen {w : Fin N → ℝ | ∀ k : Fin N, z k / 2 < w k ∧ w k < 2 * z k} := by
    have heq : {w : Fin N → ℝ | ∀ k : Fin N, z k / 2 < w k ∧ w k < 2 * z k} =
        Set.univ.pi fun k : Fin N ↦ Set.Ioo (z k / 2) (2 * z k) := by ext w; simp
    rw [heq]
    exact isOpen_set_pi Set.finite_univ fun k _ ↦ isOpen_Ioo
  exact hopen.mem_nhds fun k ↦
    ⟨half_lt_self (mem_posDomain.mp hz k), lt_two_mul_self (mem_posDomain.mp hz k)⟩

private lemma mem_posDomain_of_box {N : ℕ} {z w : Fin N → ℝ} (hz : z ∈ posDomain N)
    (hw : ∀ k : Fin N, z k / 2 < w k ∧ w k < 2 * z k) : w ∈ posDomain N :=
  mem_posDomain.mpr fun k ↦ lt_trans (half_pos (mem_posDomain.mp hz k)) (hw k).1

private lemma ae_ne_singleton {s : Set ℝ} (c : ℝ) : ∀ᵐ α ∂(volume.restrict s), α ≠ c := by
  refine ae_restrict_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({c} : Set ℝ)).measure_zero volume)]
    with α hα
  simpa using hα

private lemma avg_simplex_sub_norm_le {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (w₁ w₂ : Fin N → ℝ) {B : ℝ}
    (hbd : ∀ m ∈ orderSimplex N TA TB,
      ‖prodExponentialDensity m w₁ - prodExponentialDensity m w₂‖ ≤ B) :
    ‖heatInvariantDensity N TA TB w₁ - heatInvariantDensity N TA TB w₂‖ ≤ B := by
  have hvol_pos := orderSimplex_vol_pos N hAB
  let Δ := orderSimplex N TA TB
  have h1 := integrableOn_orderSimplex_prodExponentialDensity (N := N) (TB := TB) hTA w₁
  have h2 := integrableOn_orderSimplex_prodExponentialDensity (N := N) (TB := TB) hTA w₂
  rw [heatInvariantDensity_def, heatInvariantDensity_def, ← mul_sub, ← integral_sub h1 h2,
    norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
  have hnorm : ‖∫ m in Δ, (prodExponentialDensity m w₁ - prodExponentialDensity m w₂)‖ ≤
      MeasureTheory.volume.real Δ * B := by
    calc
      ‖∫ m in Δ, (prodExponentialDensity m w₁ - prodExponentialDensity m w₂)‖
          ≤ ∫ m in Δ, ‖prodExponentialDensity m w₁ - prodExponentialDensity m w₂‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Δ, B :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrableOn_const (C := B) (isCompact_orderSimplex N TA TB).measure_lt_top.ne)
          (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) hbd)
      _ = MeasureTheory.volume.real Δ * B := by rw [setIntegral_const, smul_eq_mul]
  calc
    (MeasureTheory.volume.real Δ)⁻¹ *
        ‖∫ m in Δ, (prodExponentialDensity m w₁ - prodExponentialDensity m w₂)‖
        ≤ (MeasureTheory.volume.real Δ)⁻¹ * (MeasureTheory.volume.real Δ * B) := by gcongr
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

private lemma avg_simplex_norm_le {N : ℕ} {TA TB : ℝ} (hAB : TA < TB)
    (w : Fin N → ℝ) {B : ℝ}
    (hbd : ∀ m ∈ orderSimplex N TA TB, ‖prodExponentialDensity m w‖ ≤ B) :
    ‖heatInvariantDensity N TA TB w‖ ≤ B := by
  have hvol_pos := orderSimplex_vol_pos N hAB
  let Δ := orderSimplex N TA TB
  rw [heatInvariantDensity_def, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
  have hnorm : ‖∫ m in Δ, prodExponentialDensity m w‖ ≤ MeasureTheory.volume.real Δ * B := by
    calc
      ‖∫ m in Δ, prodExponentialDensity m w‖ ≤ ∫ m in Δ, ‖prodExponentialDensity m w‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Δ, B :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrableOn_const (C := B) (isCompact_orderSimplex N TA TB).measure_lt_top.ne)
          (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) hbd)
      _ = MeasureTheory.volume.real Δ * B := by rw [setIntegral_const, smul_eq_mul]
  calc
    (MeasureTheory.volume.real Δ)⁻¹ * ‖∫ m in Δ, prodExponentialDensity m w‖
        ≤ (MeasureTheory.volume.real Δ)⁻¹ * (MeasureTheory.volume.real Δ * B) := by gcongr
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

private lemma continuousAt_indicator_Ioo_of {N : ℕ} {z : Fin N → ℝ} (x : Fin N)
    {g : (Fin N → ℝ) → ℝ → ℝ} (α : ℝ) (hα : α ≠ z x)
    (hg : α < z x → ContinuousAt (fun w ↦ g w α) z) :
    ContinuousAt (fun w ↦ (Set.Ioo 0 (w x)).indicator (fun a ↦ g w a) α) z := by
  by_cases hα0 : 0 < α
  · rcases lt_or_gt_of_ne hα with hlt | hgt
    · have hev : ∀ᶠ w in 𝓝 z,
          (Set.Ioo 0 (w x)).indicator (fun a ↦ g w a) α = g w α := by
        filter_upwards [(isOpen_lt continuous_const (continuous_apply x)).mem_nhds hlt] with w hw
        have hmem : α ∈ Set.Ioo 0 (w x) := ⟨hα0, hw⟩
        rw [Set.indicator_of_mem hmem]
      exact (hg hlt).congr_of_eventuallyEq hev
    · have hev : ∀ᶠ w in 𝓝 z,
          (Set.Ioo 0 (w x)).indicator (fun a ↦ g w a) α = 0 := by
        filter_upwards [(isOpen_lt (continuous_apply x) continuous_const).mem_nhds hgt] with w hw
        have hnot : α ∉ Set.Ioo 0 (w x) := fun h ↦ not_lt_of_gt hw h.2
        rw [Set.indicator_of_notMem hnot]
      exact continuousAt_const.congr_of_eventuallyEq hev
  · have hev : ∀ᶠ w in 𝓝 z,
        (Set.Ioo 0 (w x)).indicator (fun a ↦ g w a) α = 0 :=
      Filter.Eventually.of_forall fun w ↦ by
        have hnot : α ∉ Set.Ioo 0 (w x) := fun h ↦ hα0 h.1
        rw [Set.indicator_of_notMem hnot]
    exact continuousAt_const.congr_of_eventuallyEq hev

private lemma continuousAt_indicator_Ioi_of {N : ℕ} {z : Fin N → ℝ} (x : Fin N)
    {g : (Fin N → ℝ) → ℝ → ℝ} (α : ℝ) (hα : α ≠ z x)
    (hg : z x < α → ContinuousAt (fun w ↦ g w α) z) :
    ContinuousAt (fun w ↦ (Set.Ioi (w x)).indicator (fun a ↦ g w a) α) z := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hev : ∀ᶠ w in 𝓝 z, (Set.Ioi (w x)).indicator (fun a ↦ g w a) α = 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply x)).mem_nhds hlt] with w hw
      exact Set.indicator_of_notMem (not_lt_of_gt hw) _
    exact continuousAt_const.congr_of_eventuallyEq hev
  · have hev : ∀ᶠ w in 𝓝 z, (Set.Ioi (w x)).indicator (fun a ↦ g w a) α = g w α := by
      filter_upwards [(isOpen_lt (continuous_apply x) continuous_const).mem_nhds hgt] with w hw
      exact Set.indicator_of_mem hw _
    exact (hg hgt).congr_of_eventuallyEq hev

private lemma continuousAt_heatInvariantDensity_shift {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {z : Fin N → ℝ} (v : Fin N → ℝ) (hpos : ∀ k : Fin N, 0 < z k + v k) :
    ContinuousAt (fun w ↦ heatInvariantDensity N TA TB (w + v)) z :=
  (continuousAt_heatInvariantDensity_of_mem hTA (mem_posDomain.mpr hpos)).comp
    (continuousAt_id.add continuousAt_const)

private lemma continuousOn_Ioo_shift_sub_avg {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (x : Fin N) (v : Fin N → ℝ) (g : ℝ → ℝ) (F : (Fin N → ℝ) → ℝ)
    (hF_eq : ∀ w ∈ posDomain N,
      F w = ∫ α in Set.Ioo 0 (w x), α⁻¹ * g α *
        (heatInvariantDensity N TA TB (w + α • v) - heatInvariantDensity N TA TB w))
    (hint : ∀ w ∈ posDomain N, IntegrableOn (fun α ↦ α⁻¹ * g α *
      (heatInvariantDensity N TA TB (w + α • v) - heatInvariantDensity N TA TB w))
      (Set.Ioo 0 (w x)) volume)
    (C : (Fin N → ℝ) → ℝ) (hC_nn : ∀ z ∈ posDomain N, 0 ≤ C z)
    (hbd : ∀ z ∈ posDomain N, ∀ w ∈ {w : Fin N → ℝ | ∀ k, z k / 2 < w k ∧ w k < 2 * z k},
      ∀ m ∈ orderSimplex N TA TB, ∀ α ∈ Set.Ioo 0 (w x),
        |g α| * (α⁻¹ * ‖prodExponentialDensity m (w + α • v) - prodExponentialDensity m w‖) ≤ C z)
    (hcont : ∀ z ∈ posDomain N, ∀ᵐ α ∂(volume.restrict (Set.Ioo 0 (2 * z x))),
      α ≠ z x → α < z x →
        ContinuousAt (fun w ↦ α⁻¹ * g α *
          (heatInvariantDensity N TA TB (w + α • v) - heatInvariantDensity N TA TB w)) z) :
    ContinuousOn F (posDomain N) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hU := box_mem_nhds_posDomain hz
  let S := Set.Ioo (0 : ℝ) (2 * z x)
  have hev_eq : ∀ᶠ w in 𝓝 z, F w = ∫ α in S, (Set.Ioo 0 (w x)).indicator (fun α ↦ α⁻¹ * g α *
      (heatInvariantDensity N TA TB (w + α • v) - heatInvariantDensity N TA TB w)) α := by
    filter_upwards [hU] with w hw
    have hw_pos := mem_posDomain_of_box hz hw
    have hsub : Set.Ioo (0 : ℝ) (w x) ⊆ S := fun α hα ↦ ⟨hα.1, hα.2.trans (hw x).2⟩
    rw [hF_eq w hw_pos, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev_eq
  refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ C z) ?_ ?_
    (integrableOn_const (C := C z) measure_Ioo_lt_top.ne) ?_
  · filter_upwards [hU] with w hw
    have hw_pos := mem_posDomain_of_box hz hw
    have hsub : Set.Ioo (0 : ℝ) (w x) ⊆ S := fun α hα ↦ ⟨hα.1, hα.2.trans (hw x).2⟩
    have hind : IntegrableOn ((Set.Ioo 0 (w x)).indicator (fun α ↦ α⁻¹ * g α *
        (heatInvariantDensity N TA TB (w + α • v) - heatInvariantDensity N TA TB w))) S volume := by
      rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
        Set.inter_eq_left.mpr hsub]
      exact hint w hw_pos
    exact hind.aestronglyMeasurable
  · filter_upwards [hU] with w hw
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun α _ ↦ ?_
    by_cases hαw : α ∈ Set.Ioo (0 : ℝ) (w x)
    · rw [Set.indicator_of_mem (s := Set.Ioo 0 (w x)) hαw, norm_mul, norm_mul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hαw.1, Real.norm_eq_abs]
      by_cases hg0 : g α = 0
      · simp [hg0, hC_nn z hz]
      · have hg_pos : 0 < |g α| := abs_pos.mpr hg0
        have havg0 : ‖heatInvariantDensity N TA TB (w + α • v) -
            heatInvariantDensity N TA TB w‖ ≤ α * (C z / |g α|) := by
          refine avg_simplex_sub_norm_le hTA hAB _ _ fun m hm ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left (hbd z hz w hw m hm α hαw) (inv_nonneg.mpr hg_pos.le)
          have h2 := mul_le_mul_of_nonneg_left h1 hαw.1.le
          have heq1 : α * (|g α|⁻¹ * (|g α| * (α⁻¹ *
              ‖prodExponentialDensity m (w + α • v) - prodExponentialDensity m w‖))) =
              ‖prodExponentialDensity m (w + α • v) - prodExponentialDensity m w‖ := by
            field_simp [hαw.1.ne', hg_pos.ne']
          have heq2 : α * (|g α|⁻¹ * C z) = α * (C z / |g α|) := by ring
          rwa [heq1, heq2] at h2
        calc
          α⁻¹ * |g α| * ‖heatInvariantDensity N TA TB (w + α • v) -
              heatInvariantDensity N TA TB w‖
              = |g α| * (α⁻¹ * ‖heatInvariantDensity N TA TB (w + α • v) -
                  heatInvariantDensity N TA TB w‖) := by ring
          _ ≤ |g α| * (α⁻¹ * (α * (C z / |g α|))) := by
            gcongr; exact inv_nonneg.mpr hαw.1.le
          _ = C z := by field_simp [hαw.1.ne', hg_pos.ne']
    · rw [Set.indicator_of_notMem (s := Set.Ioo 0 (w x)) hαw, norm_zero]
      exact hC_nn z hz
  · filter_upwards [ae_ne_singleton (z x), hcont z hz] with α hα hc
    exact continuousAt_indicator_Ioo_of x α hα (hc hα)

private lemma continuousOn_Ioi_tail_avg {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (x : Fin N) (v : Fin N → ℝ) (hvx : v x = 1) (F : (Fin N → ℝ) → ℝ)
    (hF_eq : ∀ w ∈ posDomain N,
      F w = ∫ α in Set.Ioi (w x), α⁻¹ * heatInvariantDensity N TA TB (w + α • v))
    (hint : ∀ w ∈ posDomain N,
      IntegrableOn (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (w + α • v)) (Set.Ioi (w x)) volume)
    (hcont : ∀ z ∈ posDomain N, ∀ᵐ α ∂(volume.restrict (Set.Ioi (z x / 2))),
      α ≠ z x → z x < α →
        ContinuousAt (fun w ↦ α⁻¹ * heatInvariantDensity N TA TB (w + α • v)) z) :
    ContinuousOn F (posDomain N) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hU := box_mem_nhds_posDomain hz
  let S := Set.Ioi (z x / 2)
  have hzk : 0 < z x := mem_posDomain.mp hz x
  have hev_eq : ∀ᶠ w in 𝓝 z,
      F w = ∫ α in S, (Set.Ioi (w x)).indicator
        (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (w + α • v)) α := by
    filter_upwards [hU] with w hw
    rw [hF_eq w (mem_posDomain_of_box hz hw), setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (hw x).1.le)]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev_eq
  have hTB : 0 < TB := hTA.trans hAB
  have hint_bd : IntegrableOn
      (fun α : ℝ ↦ (z x / 2)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB))) S volume := by
    have hexp : IntegrableOn (fun α : ℝ ↦ Real.exp (-TB⁻¹ * α)) S volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hTB)) (z x / 2)
    exact (hexp.const_mul ((z x / 2)⁻¹ * TA⁻¹ ^ N)).congr
      (ae_of_all _ fun α ↦ by dsimp only; ring_nf)
  refine continuousAt_of_dominated
    (bound := fun α ↦ (z x / 2)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB))) ?_ ?_ hint_bd ?_
  · filter_upwards [hU] with w hw
    have hind : IntegrableOn ((Set.Ioi (w x)).indicator
        (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (w + α • v))) S volume := by
      rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (hw x).1.le)]
      exact hint w (mem_posDomain_of_box hz hw)
    exact hind.aestronglyMeasurable
  · filter_upwards [hU] with w hw
    have hw_pos := mem_posDomain_of_box hz hw
    have hwx : 0 < w x := mem_posDomain.mp hw_pos x
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_
    by_cases hαw : w x < α
    · have hα_pos : 0 < α := lt_trans (half_pos hzk) hα
      rw [Set.indicator_of_mem (s := Set.Ioi (w x)) hαw, norm_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hα_pos]
      have havg : ‖heatInvariantDensity N TA TB (w + α • v)‖ ≤
          α * ((w x)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB))) := by
        refine avg_simplex_norm_le hAB _ fun m hm ↦ ?_
        have hbd := norm_inv_mul_prodExponentialDensity_tail_le hTA hAB.le (fun k ↦ hm.2 k)
          hw_pos x v hvx hαw
        have hle := mul_le_mul_of_nonneg_left hbd hα_pos.le
        simpa only [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] using hle
      have hinv : (w x)⁻¹ ≤ (z x / 2)⁻¹ := (inv_le_inv₀ hwx (half_pos hzk)).mpr (hw x).1.le
      calc
        α⁻¹ * ‖heatInvariantDensity N TA TB (w + α • v)‖
            ≤ α⁻¹ * (α * ((w x)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB)))) :=
          mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hα_pos.le)
        _ = (w x)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB)) := by field_simp [hα_pos.ne']
        _ ≤ (z x / 2)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
    · rw [Set.indicator_of_notMem (s := Set.Ioi (w x)) hαw, norm_zero]
      positivity
  · filter_upwards [ae_ne_singleton (z x), hcont z hz] with α hα hc
    exact continuousAt_indicator_Ioi_of x α hα (hc hα)

private lemma continuousOn_bdryGainIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (T : ℝ) (hT : 0 < T) (x : Fin N) :
    ContinuousOn (fun z ↦ bdryGainIn T x (heatInvariantDensity N TA TB) z) (posDomain N) := by
  refine continuousOn_Ioo_shift_sub_avg hTA hAB x (-energyDelta x) (fun α ↦ Real.exp (-α / T)) _
    (fun w _ ↦ by
      rw [bdryGainIn_def]; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      have heq : w + α • (-energyDelta x) = w - α • energyDelta x := by
        ext k; simp [sub_eq_add_neg]
      rw [heq])
    (fun w hw ↦ by
      have h := (fubini_bdryGainIn (TB := TB) hTA T hT x hw).1
      have heq : (fun α ↦ α⁻¹ * Real.exp (-α / T) *
          (heatInvariantDensity N TA TB (w + α • (-energyDelta x)) -
            heatInvariantDensity N TA TB w)) =
          fun α ↦ α⁻¹ * Real.exp (-α / T) *
            (heatInvariantDensity N TA TB (w - α • energyDelta x) -
              heatInvariantDensity N TA TB w) := by
        ext α; congr 3; ext k; simp [sub_eq_add_neg]
      rwa [heq])
    (fun z ↦ TA⁻¹ ^ N * TA⁻¹ * Real.exp (2 * z x / TA)) (fun _ _ ↦ by positivity) ?_ ?_
  · intro z hz w hw m hm α hα
    have hw_pos := mem_posDomain_of_box hz hw
    have heq : w + α • (-energyDelta x) = w - α • energyDelta x := by ext k; simp [sub_eq_add_neg]
    rw [heq, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-α / T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.1.le) hT.le)
    have hexp2 : Real.exp (w x / TA) ≤ Real.exp (2 * z x / TA) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hw x).2.le hTA.le)
    have hbd := norm_prodExponentialDensity_sub_site_sub_le hTA (fun k ↦ (hm.2 k).1) hw_pos x
      hα.1 hα.2.le
    calc
      Real.exp (-α / T) * (α⁻¹ * ‖prodExponentialDensity m (w - α • energyDelta x) -
          prodExponentialDensity m w‖)
          ≤ 1 * (TA⁻¹ ^ N * TA⁻¹ * Real.exp (w x / TA)) :=
        mul_le_mul hexp1 hbd (mul_nonneg (inv_nonneg.mpr hα.1.le) (norm_nonneg _)) zero_le_one
      _ ≤ TA⁻¹ ^ N * TA⁻¹ * Real.exp (2 * z x / TA) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
  · intro z hz
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun α _ _ hlt ↦ ?_
    refine continuousAt_const.mul ?_
    refine (continuousAt_heatInvariantDensity_shift hTA (α • (-energyDelta x)) fun k ↦ ?_).sub
      (continuousAt_heatInvariantDensity_of_mem hTA hz)
    by_cases hkx : k = x
    · subst hkx; simp; linarith
    · simp [hkx, mem_posDomain.mp hz k]

private lemma continuousOn_bdryGainOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (T : ℝ) (hT : 0 < T)
    (x : Fin N) :
    ContinuousOn (fun z ↦ bdryGainOut T x (heatInvariantDensity N TA TB) z) (posDomain N) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have heq : (fun w : Fin N → ℝ ↦ bdryGainOut T x (heatInvariantDensity N TA TB) w) =
      fun w ↦ heatInvariantDensity N TA TB w * ∫ α in Set.Ioi (w x), α⁻¹ * Real.exp (-α / T) := by
    ext w; exact bdryGainOut_def T x (heatInvariantDensity N TA TB) w
  rw [heq]
  refine (continuousAt_heatInvariantDensity_of_mem hTA hz).mul ?_
  have hzk : 0 < z x := mem_posDomain.mp hz x
  let S := Set.Ioi (z x / 2)
  have hU : {w : Fin N → ℝ | z x / 2 < w x} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_apply x)).mem_nhds (half_lt_self hzk)
  have hev_eq : ∀ᶠ w in 𝓝 z,
      (∫ α in Set.Ioi (w x), α⁻¹ * Real.exp (-α / T)) =
        ∫ α in S, (Set.Ioi (w x)).indicator (fun α ↦ α⁻¹ * Real.exp (-α / T)) α := by
    filter_upwards [hU] with w hw
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hw.le)]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev_eq
  have hint_bd : IntegrableOn (fun α : ℝ ↦ (z x / 2)⁻¹ * Real.exp (-α / T)) S volume := by
    have hexp : IntegrableOn (fun α : ℝ ↦ Real.exp (-T⁻¹ * α)) S volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)) (z x / 2)
    exact (hexp.const_mul (z x / 2)⁻¹).congr (ae_of_all _ fun α ↦ by dsimp only; ring_nf)
  refine continuousAt_of_dominated
    (bound := fun α ↦ (z x / 2)⁻¹ * Real.exp (-α / T)) ?_ ?_ hint_bd ?_
  · filter_upwards [hU] with w hw
    have hint : IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T)) (Set.Ioi (w x)) volume := by
      simpa only [one_mul] using
        integrableOn_inv_mul_exp_neg_Ioi (C := (1 : ℝ)) (lt_trans (half_pos hzk) hw) hT
    have hind : IntegrableOn
        ((Set.Ioi (w x)).indicator (fun α ↦ α⁻¹ * Real.exp (-α / T))) S volume := by
      rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hw.le)]
      exact hint
    exact hind.aestronglyMeasurable
  · filter_upwards [hU] with w hw
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_
    by_cases hαw : w x < α
    · rw [Set.indicator_of_mem (s := Set.Ioi (w x)) hαw, norm_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (lt_trans (half_pos hzk) hα), Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (lt_trans (half_pos hzk) hα) (half_pos hzk)).mpr hα.le) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem (s := Set.Ioi (w x)) hαw, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (half_pos hzk).le) (Real.exp_pos _).le
  · filter_upwards [ae_ne_singleton (z x)] with α hα
    exact continuousAt_indicator_Ioi_of x α hα fun _ ↦ continuousAt_const

private lemma continuousOn_bdryLossIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (x : Fin N) :
    ContinuousOn (fun z ↦ bdryLossIn x (heatInvariantDensity N TA TB) z) (posDomain N) := by
  refine continuousOn_Ioo_shift_sub_avg hTA hAB x (energyDelta x) (fun _ ↦ 1) _
    (fun w _ ↦ by
      rw [bdryLossIn_def]; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_; ring)
    (fun w hw ↦ by simpa only [mul_one] using (fubini_bdryLossIn (TB := TB) hTA x hw).1)
    (fun _ ↦ TA⁻¹ ^ N * TA⁻¹) (fun _ _ ↦ by positivity) ?_ ?_
  · intro z hz w hw m hm α hα
    rw [abs_one, one_mul]
    exact norm_prodExponentialDensity_add_site_sub_le hTA (fun k ↦ (hm.2 k).1)
      (mem_posDomain_of_box hz hw) x hα.1
  · intro z hz
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun α hα _ _ ↦ continuousAt_const.mul ?_
    refine (continuousAt_heatInvariantDensity_shift hTA (α • energyDelta x) fun k ↦ ?_).sub
      (continuousAt_heatInvariantDensity_of_mem hTA hz)
    by_cases hkx : k = x
    · subst hkx; simp; linarith [mem_posDomain.mp hz k, hα.1]
    · simp [hkx, mem_posDomain.mp hz k]

private lemma continuousOn_bdryLossOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (x : Fin N) :
    ContinuousOn (fun z ↦ bdryLossOut x (heatInvariantDensity N TA TB) z) (posDomain N) := by
  refine continuousOn_Ioi_tail_avg hTA hAB x (energyDelta x) (by simp) _
    (fun w _ ↦ bdryLossOut_def x (heatInvariantDensity N TA TB) w)
    (fun w hw ↦ (fubini_bdryLossOut hTA hAB x hw).1) ?_
  intro z hz
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun α hα _ _ ↦ continuousAt_const.mul ?_
  refine continuousAt_heatInvariantDensity_shift hTA (α • energyDelta x) fun k ↦ ?_
  have hα0 : 0 < α := lt_trans (half_pos (mem_posDomain.mp hz x)) hα
  by_cases hkx : k = x
  · subst hkx; simp; linarith [mem_posDomain.mp hz k]
  · simp [hkx, mem_posDomain.mp hz k]

private lemma continuousAt_heatInvariantDensity_add_sub_site {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) {x y : Fin N} (hxy : x ≠ y)
    {α : ℝ} (hα0 : 0 < α) (hαy : α ≠ z y) :
    ContinuousAt
      (fun w ↦ heatInvariantDensity N TA TB (w + α • (energyDelta x - energyDelta y))) z := by
  rcases lt_or_gt_of_ne hαy with hlt | hgt
  · refine continuousAt_heatInvariantDensity_shift hTA (α • (energyDelta x - energyDelta y))
      fun k ↦ ?_
    by_cases hkx : k = x
    · subst hkx; simp [hxy]; linarith [mem_posDomain.mp hz k]
    · by_cases hky : k = y
      · subst hky; simp [hxy.symm]; linarith
      · simp [hkx, hky, mem_posDomain.mp hz k]
  · have hev : ∀ᶠ w in 𝓝 z,
        heatInvariantDensity N TA TB (w + α • (energyDelta x - energyDelta y)) = 0 := by
      filter_upwards [(isOpen_lt (continuous_apply y) continuous_const).mem_nhds hgt] with w hw
      refine heatInvariantDensity_eq_zero_of_not_nonneg ⟨y, ?_⟩
      simp [hxy.symm]; linarith
    exact continuousAt_const.congr_of_eventuallyEq hev

private lemma continuousOn_bulkJumpIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {x y : Fin N} (hxy : x ≠ y) :
    ContinuousOn (fun z ↦ bulkJumpIn x y (heatInvariantDensity N TA TB) z) (posDomain N) := by
  refine continuousOn_Ioo_shift_sub_avg hTA hAB x (energyDelta x - energyDelta y) (fun _ ↦ 1) _
    (fun w _ ↦ by
      rw [bulkJumpIn_def]; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      have heq : w + α • (energyDelta x - energyDelta y) =
          w + α • energyDelta x - α • energyDelta y := by ext k; simp [smul_sub]; ring
      rw [heq, mul_one])
    (fun w hw ↦ by
      have h := (fubini_bulkJumpIn (TB := TB) hTA hxy hw).1
      have heq : (fun α ↦ α⁻¹ * 1 *
          (heatInvariantDensity N TA TB (w + α • (energyDelta x - energyDelta y)) -
            heatInvariantDensity N TA TB w)) =
          fun α ↦ α⁻¹ *
            (heatInvariantDensity N TA TB (w + α • energyDelta x - α • energyDelta y) -
              heatInvariantDensity N TA TB w) := by
        ext α; simp only [mul_one, smul_sub, add_sub_assoc]
      rwa [heq])
    (fun z ↦ max (TA⁻¹ ^ N * (TA⁻¹ * Real.exp (2 * z y / TA))) ((z y / 2)⁻¹ * TA⁻¹ ^ N))
    (fun z hz ↦ le_max_of_le_right
      (mul_nonneg (inv_nonneg.mpr (half_pos (mem_posDomain.mp hz y)).le) (by positivity))) ?_ ?_
  · intro z hz w hw m hm α hα
    have hw_pos := mem_posDomain_of_box hz hw
    have heq : w + α • (energyDelta x - energyDelta y) =
        w + α • energyDelta x - α • energyDelta y := by ext k; simp [smul_sub]; ring
    rw [heq, abs_one, one_mul]
    have hbd := norm_prodExponentialDensity_add_sub_site_sub_le hTA (fun k ↦ (hm.2 k).1)
      hw_pos hxy hα.1
    have h1 : TA⁻¹ ^ N * (TA⁻¹ * Real.exp (w y / TA)) ≤
        TA⁻¹ ^ N * (TA⁻¹ * Real.exp (2 * z y / TA)) := by gcongr; exact (hw y).2.le
    have h2 : (w y)⁻¹ * TA⁻¹ ^ N ≤ (z y / 2)⁻¹ * TA⁻¹ ^ N :=
      mul_le_mul_of_nonneg_right
        (inv_anti₀ (half_pos (mem_posDomain.mp hz y)) (hw y).1.le) (by positivity)
    exact hbd.trans (max_le_max h1 h2)
  · intro z hz
    filter_upwards [ae_ne_singleton (z y), ae_restrict_mem measurableSet_Ioo] with α hαy hαmem _ _
    exact continuousAt_const.mul
      ((continuousAt_heatInvariantDensity_add_sub_site hTA hz hxy hαmem.1 hαy).sub
        (continuousAt_heatInvariantDensity_of_mem hTA hz))

private lemma continuousOn_bulkJumpOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {x y : Fin N} (hxy : x ≠ y) :
    ContinuousOn (fun z ↦ bulkJumpOut x y (heatInvariantDensity N TA TB) z) (posDomain N) := by
  refine continuousOn_Ioi_tail_avg hTA hAB x (energyDelta x - energyDelta y) (by simp [hxy]) _
    (fun w _ ↦ by
      rw [bulkJumpOut_def]; refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
      have heq : w + α • (energyDelta x - energyDelta y) =
          w + α • energyDelta x - α • energyDelta y := by ext k; simp [smul_sub]; ring
      rw [heq])
    (fun w hw ↦ by
      have h := (fubini_bulkJumpOut hTA hAB hxy hw).1
      have heq : (fun α ↦ α⁻¹ *
          heatInvariantDensity N TA TB (w + α • (energyDelta x - energyDelta y))) =
          fun α ↦ α⁻¹ *
            heatInvariantDensity N TA TB (w + α • energyDelta x - α • energyDelta y) := by
        ext α; simp only [smul_sub, add_sub_assoc]
      rwa [heq]) ?_
  intro z hz
  filter_upwards [ae_ne_singleton (z y)] with α hαy _ hgt
  refine continuousAt_const.mul
    (continuousAt_heatInvariantDensity_add_sub_site hTA hz hxy
      ((mem_posDomain.mp hz x).trans hgt) hαy)

/-- Continuity of `heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB)` on the open
positive orthant `(0, ∞)^N`. -/
theorem continuousOn_heatStationaryResidual_heatInvariantDensity {N : ℕ} (hN : 0 < N)
    {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) :
    ContinuousOn (heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB))
      (posDomain N) := by
  have hTB : 0 < TB := hTA.trans hAB
  have heq : heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) =
      fun z ↦
        (bdryGainIn TA (leftSite hN) (heatInvariantDensity N TA TB) z -
          bdryGainOut TA (leftSite hN) (heatInvariantDensity N TA TB) z) +
        (bdryLossIn (leftSite hN) (heatInvariantDensity N TA TB) z +
          bdryLossOut (leftSite hN) (heatInvariantDensity N TA TB) z) +
        (bdryGainIn TB (rightSite hN) (heatInvariantDensity N TA TB) z -
          bdryGainOut TB (rightSite hN) (heatInvariantDensity N TA TB) z) +
        (bdryLossIn (rightSite hN) (heatInvariantDensity N TA TB) z +
          bdryLossOut (rightSite hN) (heatInvariantDensity N TA TB) z) +
        ∑ x : Fin N, ∑ y : Fin N,
          if adjacentSites x y then
            bulkJumpIn x y (heatInvariantDensity N TA TB) z +
              bulkJumpOut x y (heatInvariantDensity N TA TB) z
          else 0 := by
    ext z; exact heatStationaryResidual_def N hN TA TB (heatInvariantDensity N TA TB) z
  rw [heq]
  have hL1 := (continuousOn_bdryGainIn hTA hAB TA hTA (leftSite hN)).sub
    (continuousOn_bdryGainOut (TB := TB) hTA TA hTA (leftSite hN))
  have hL2 := (continuousOn_bdryLossIn hTA hAB (leftSite hN)).add
    (continuousOn_bdryLossOut hTA hAB (leftSite hN))
  have hR1 := (continuousOn_bdryGainIn hTA hAB TB hTB (rightSite hN)).sub
    (continuousOn_bdryGainOut (TB := TB) hTA TB hTB (rightSite hN))
  have hR2 := (continuousOn_bdryLossIn hTA hAB (rightSite hN)).add
    (continuousOn_bdryLossOut hTA hAB (rightSite hN))
  refine (((hL1.add hL2).add hR1).add hR2).add ?_
  refine continuousOn_finsetSum Finset.univ fun x _ ↦
    continuousOn_finsetSum Finset.univ fun y _ ↦ ?_
  by_cases hadj : adjacentSites x y
  · simp only [hadj, ↓reduceIte]
    have hne := adjacentSites_ne hadj
    exact (continuousOn_bulkJumpIn hTA hAB hne).add (continuousOn_bulkJumpOut hTA hAB hne)
  · simp only [hadj, ↓reduceIte]
    exact continuousOn_const

end Papers.arxiv_2307_02793
