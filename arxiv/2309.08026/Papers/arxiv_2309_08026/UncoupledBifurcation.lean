module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08026.UncoupledForest

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uncoupled Temperature-Dependent Forest ODE and Saddle-Node Bifurcations

Formalizes the saddle-node peak analysis for `phiUncoupled Tv`, global existence and invariance
of the temperature-coupled uncoupled forest dieback ODE, and the Figure 2 bifurcation regimes in
Shu and Fu (2023), `arXiv:2309.08026v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Peak and saddle-node level-set analysis: `phiUncoupled_nonpos_of_ge_38`,
  `phiUncoupled_sSup_strictAntiOn`, `existsUnique_saddleNode_Tv`,
  `phiUncoupled_two_roots_of_saddleNode_window`, `phiUncoupled_lt_of_peak_lt`.
- Uncoupled ODE and Figure 2 regimes: `uncoupledRhs_eq`, `uncoupledRhs_eq_zero_iff`,
  `hasDerivAt_uncoupledRhs`, `deriv_uncoupledRhs_zero`, `deriv_uncoupledRhs_of_phi_eq`,
  `uncoupled_ode_invariant_Icc`, `existsUnique_uncoupled_ode`, `sqrt_90_lt`,
  `uncoupled_saddleNode_Tv_bounds`, `uncoupled_bistable_interval`,
  `uncoupled_monostable_positive`, `uncoupled_extinction_regime`.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set Filter
open scoped Topology

private noncomputable def phiPeak (Tv : ℝ) : ℝ := sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1)

private theorem phiPeak_attained (Tv : ℝ) :
    ∃ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v = phiPeak Tv := by
  have hcont : ContinuousOn (phiUncoupled Tv) (Icc (0 : ℝ) 1) :=
    (continuous_phiUncoupled Tv).continuousOn
  obtain ⟨v, hv_mem, hv_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨v, hv_mem, le_antisymm ?_ ?_⟩
  · exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨v, hv_mem, rfl⟩
  · exact csSup_le ⟨phiUncoupled Tv 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      (by rintro y ⟨w, hw, rfl⟩; exact hv_max hw)

private theorem phiPeak_pos_of_lt_38 {T : ℝ} (hT_ge : 28 ≤ T) (hT_lt : T < 38) :
    0 < phiPeak T := by
  have hder1 : deriv (phiUncoupled T) 1 < 0 := by
    rw [(hasDerivAt_phiUncoupled T 1).deriv]
    have h0 : 0 ≤ T - 28 := by linarith
    have h1 : T - 28 < 10 := by linarith
    have hsq : (T - 23 - 5 * 1) ^ 2 < 100 := by nlinarith
    linarith
  have hslope : Tendsto (slope (phiUncoupled T) 1) (𝓝[<] 1) (𝓝 (deriv (phiUncoupled T) 1)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_phiUncoupled_deriv T 1)).mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
  obtain ⟨v, hv_neg, hv_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hder1)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hv_pos_val : 0 < phiUncoupled T v := by
    rw [slope_def_field, phiUncoupled_at_one, sub_zero] at hv_neg
    have hmul : 0 < (v - 1) * (phiUncoupled T v / (v - 1)) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hv_Ioo.2) hv_neg
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hv_Ioo.2.ne)] at hmul
    exact hmul
  exact hv_pos_val.trans_le (le_csSup
    (isCompact_Icc.image_of_continuousOn (continuous_phiUncoupled T).continuousOn).bddAbove
    ⟨v, ⟨hv_Ioo.1.le, hv_Ioo.2.le⟩, rfl⟩)

/-- For `38 ≤ Tv` and `v ∈ [0, 1]`, `phiUncoupled Tv v ≤ 0`. -/
theorem phiUncoupled_nonpos_of_ge_38 {Tv : ℝ} (hTv : 38 ≤ Tv) :
    ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v ≤ 0 := fun v hv ↦ by
  rw [phiUncoupled_apply]
  have hu : 10 ≤ Tv - 23 - 5 * v := by linarith [hv.2]
  have hsq : 100 ≤ (Tv - 23 - 5 * v) ^ 2 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv.2) (by linarith)

private theorem phiPeak_38 : phiPeak 38 = 0 := by
  refine le_antisymm (csSup_le ⟨0, 1, ⟨zero_le_one, le_rfl⟩, phiUncoupled_at_one 38⟩
    (by rintro y ⟨v, hv, rfl⟩; exact phiUncoupled_nonpos_of_ge_38 le_rfl v hv)) ?_
  rw [← phiUncoupled_at_one 38]
  exact le_csSup
    (isCompact_Icc.image_of_continuousOn (continuous_phiUncoupled 38).continuousOn).bddAbove
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

private theorem phiPeak_strictAntiOn : StrictAntiOn phiPeak (Icc (28 : ℝ) 38) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rcases eq_or_lt_of_le hT₂.2 with rfl | hT₂_lt
  · rw [phiPeak_38]; exact phiPeak_pos_of_lt_38 hT₁.1 hlt
  · obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ := phiPeak_attained T₂
    have hpos : 0 < phiPeak T₂ := phiPeak_pos_of_lt_38 hT₂.1 hT₂_lt
    have hv₂_ne1 : v₂ ≠ 1 := fun h ↦ by rw [h, phiUncoupled_at_one] at hv₂_eq; linarith
    have hv₂_Ico : v₂ ∈ Ico (0 : ℝ) 1 := ⟨hv₂_mem.1, lt_of_le_of_ne hv₂_mem.2 hv₂_ne1⟩
    calc phiPeak T₂ = phiUncoupled T₂ v₂ := hv₂_eq.symm
      _ < phiUncoupled T₁ v₂ := strictAntiOn_phiUncoupled_Tv hv₂_Ico hT₁.1 hT₂.1 hlt
      _ ≤ phiPeak T₁ := le_csSup (isCompact_Icc.image_of_continuousOn
          (continuous_phiUncoupled T₁).continuousOn).bddAbove ⟨v₂, hv₂_mem, rfl⟩

/-- Peak value `sSup (phiUncoupled Tv '' [0, 1])` is strictly decreasing on `[28, 38]`. -/
theorem phiUncoupled_sSup_strictAntiOn :
    StrictAntiOn (fun Tv ↦ sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1)) (Icc (28 : ℝ) 38) :=
  phiPeak_strictAntiOn

private theorem phiPeak_continuousOn : ContinuousOn phiPeak (Icc (28 : ℝ) 38) := by
  refine Metric.continuousOn_iff.mpr fun T hT ε hε ↦ ⟨ε, hε, fun T' hT' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbound : ∀ A B : ℝ, A ∈ Icc (28 : ℝ) 38 → B ∈ Icc (28 : ℝ) 38 →
      phiPeak A ≤ phiPeak B + |A - B| := fun A B hA hB ↦ by
    refine csSup_le ⟨phiUncoupled A 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro y ⟨v, hv, rfl⟩
    have hv_le : phiUncoupled B v ≤ phiPeak B := le_csSup (isCompact_Icc.image_of_continuousOn
      (continuous_phiUncoupled B).continuousOn).bddAbove ⟨v, hv, rfl⟩
    have hdiff : phiUncoupled A v - phiUncoupled B v =
        (1 - v) * (1 / 100 : ℝ) * (B - A) * (A + B - 46 - 10 * v) := by
      rw [phiUncoupled_apply, phiUncoupled_apply]; ring
    have hsum_nonneg : 0 ≤ A + B - 46 - 10 * v := by linarith [hA.1, hB.1, hv.2]
    have hsum_le : A + B - 46 - 10 * v ≤ 100 := by linarith [hA.2, hB.2, hv.1]
    have h1v_nn : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    have h1v_le : 1 - v ≤ 1 := by linarith [hv.1]
    have habs : |phiUncoupled A v - phiUncoupled B v| ≤ |A - B| := by
      rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1v_nn,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100),
        abs_of_nonneg hsum_nonneg, abs_sub_comm B A]
      have hcoef : (1 - v) * (1 / 100 : ℝ) * (A + B - 46 - 10 * v) ≤ 1 := by nlinarith
      calc (1 - v) * (1 / 100 : ℝ) * |A - B| * (A + B - 46 - 10 * v)
          = ((1 - v) * (1 / 100 : ℝ) * (A + B - 46 - 10 * v)) * |A - B| := by ring
        _ ≤ 1 * |A - B| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |A - B| := one_mul _
    linarith [(le_abs_self _).trans habs]
  have h1 := hbound T' T hT' hT
  have h2 := hbound T T' hT hT'
  rw [abs_sub_comm T T'] at h2
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- For `0 < c ≤ 1 / 2`, there exists a unique saddle-node ambient temperature
`Tv_sn ∈ (23 + √(100 (1 - c)), 38)` where the peak of `phiUncoupled Tv_sn` on `[0, 1]`
equals `c`. -/
theorem existsUnique_saddleNode_Tv {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    ∃! Tv_sn ∈ Ioo (23 + Real.sqrt (100 * (1 - c))) 38,
      sSup (phiUncoupled Tv_sn '' Icc (0 : ℝ) 1) = c := by
  let Tlow : ℝ := 23 + Real.sqrt (100 * (1 - c))
  have hsqrt_gt5 : 5 < Real.sqrt (100 * (1 - c)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hTlow_gt28 : 28 < Tlow := by dsimp [Tlow]; linarith
  have hTlow_lt38 : Tlow < 38 := by
    have : Real.sqrt (100 * (1 - c)) < 15 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    dsimp [Tlow]; linarith
  have hTlow_peak : c < phiPeak Tlow := by
    have hphi0 : phiUncoupled Tlow 0 = c := by
      rw [phiUncoupled_at_zero]; dsimp [Tlow]
      rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]; ring
    have hder0 : 0 < deriv (phiUncoupled Tlow) 0 := by
      rw [(hasDerivAt_phiUncoupled Tlow 0).deriv]
      have hsq : (Tlow - 23 - 5 * 0) ^ 2 = 100 * (1 - c) := by
        dsimp [Tlow]; rw [mul_zero, sub_zero, add_sub_cancel_left, Real.sq_sqrt (by linarith)]
      have hlin : Tlow - 23 - 5 * 0 = Real.sqrt (100 * (1 - c)) := by dsimp [Tlow]; ring
      rw [hsq, hlin]
      have hsqrt_gt_10c : 10 * c < Real.sqrt (100 * (1 - c)) := by
        rw [Real.lt_sqrt (by linarith)]; nlinarith
      linarith
    have hslope : Tendsto (slope (phiUncoupled Tlow) 0) (𝓝[>] 0)
        (𝓝 (deriv (phiUncoupled Tlow) 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_phiUncoupled_deriv Tlow 0)).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    obtain ⟨v, hv_pos, hv_Ioo⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hder0)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hgt : c < phiUncoupled Tlow v := by
      rw [slope_def_field, sub_zero, hphi0] at hv_pos
      have hmul : 0 < v * ((phiUncoupled Tlow v - c) / v) := mul_pos hv_Ioo.1 hv_pos
      rw [mul_div_cancel₀ _ hv_Ioo.1.ne'] at hmul
      linarith
    exact hgt.trans_le (le_csSup (isCompact_Icc.image_of_continuousOn
      (continuous_phiUncoupled Tlow).continuousOn).bddAbove
      ⟨v, ⟨hv_Ioo.1.le, hv_Ioo.2.le⟩, rfl⟩)
  have hsub : Icc Tlow 38 ⊆ Icc (28 : ℝ) 38 := fun x hx ↦ ⟨hTlow_gt28.le.trans hx.1, hx.2⟩
  obtain ⟨Tv_sn, hTv_mem, hTv_eq⟩ := intermediate_value_Icc' hTlow_lt38.le
    (phiPeak_continuousOn.mono hsub) ⟨by rw [phiPeak_38]; exact hc0.le, hTlow_peak.le⟩
  have hTv_Ioo : Tv_sn ∈ Ioo Tlow 38 := by
    refine ⟨lt_of_le_of_ne hTv_mem.1 (fun h ↦ ?_), lt_of_le_of_ne hTv_mem.2 (fun h ↦ ?_)⟩
    · change phiPeak Tv_sn = c at hTv_eq; linarith [h ▸ hTv_eq]
    · change phiPeak Tv_sn = c at hTv_eq; rw [h, phiPeak_38] at hTv_eq; linarith
  refine ⟨Tv_sn, ⟨hTv_Ioo, hTv_eq⟩, fun T' ⟨hT'_Ioo, hT'_eq⟩ ↦ ?_⟩
  by_contra hne
  have hTv_28 : Tv_sn ∈ Icc (28 : ℝ) 38 := hsub hTv_mem
  have hT'_28 : T' ∈ Icc (28 : ℝ) 38 := ⟨hTlow_gt28.le.trans hT'_Ioo.1.le, hT'_Ioo.2.le⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [phiPeak_strictAntiOn hT'_28 hTv_28 hlt, show phiPeak T' = c from hT'_eq,
      show phiPeak Tv_sn = c from hTv_eq]
  · linarith [phiPeak_strictAntiOn hTv_28 hT'_28 hgt, show phiPeak T' = c from hT'_eq,
      show phiPeak Tv_sn = c from hTv_eq]

private theorem chord_lt_of_strictConcaveOn {f : ℝ → ℝ}
    (hcc : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hxy : x < y) (hyz : y < z) :
    ((z - y) / (z - x)) * f x + ((y - x) / (z - x)) * f z < f y := by
  have ha : 0 < z - y := sub_pos.mpr hyz
  have hb : 0 < y - x := sub_pos.mpr hxy
  have hxz_ne : z - x ≠ 0 := (sub_pos.mpr (hxy.trans hyz)).ne'
  have hsum : (z - y) + (y - x) = z - x := by ring
  have hpt : ((z - y) / ((z - y) + (y - x))) • x + ((y - x) / ((z - y) + (y - x))) • z = y := by
    rw [hsum, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hlt := (strictConcaveOn_iff_div.mp hcc).2 hx hz (hxy.trans hyz).ne ha hb
  rwa [hpt, hsum, smul_eq_mul, smul_eq_mul] at hlt

/-- Two-root saddle-node characterization on `[0, 1]`: when `28 < Tv`,
`23 + √(100 (1 - c)) < Tv`, `0 < c`, and `c < sSup (phiUncoupled Tv '' Icc 0 1)`, there are
exact two roots `0 < v_low < v_high < 1` with explicit sign regions and derivative signs. -/
theorem phiUncoupled_two_roots_of_saddleNode_window {Tv c : ℝ}
    (hTv_low : 23 + Real.sqrt (100 * (1 - c)) < Tv) (hc0 : 0 < c)
    (hpeak : c < sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1)) (h28 : 28 < Tv) :
    ∃ v_low v_high : ℝ,
      0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
      phiUncoupled Tv v_low = c ∧ phiUncoupled Tv v_high = c ∧
      (∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v = c ↔ v = v_low ∨ v = v_high) ∧
      (∀ v ∈ Ico (0 : ℝ) v_low, phiUncoupled Tv v < c) ∧
      (∀ v ∈ Ioo v_low v_high, c < phiUncoupled Tv v) ∧
      (∀ v ∈ Ioc v_high 1, phiUncoupled Tv v < c) ∧
      0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0 := by
  obtain ⟨v_max, hv_max_mem, hv_max_eq⟩ := phiPeak_attained Tv
  have hv_max_gt : c < phiUncoupled Tv v_max := by rwa [hv_max_eq]
  have hc1 : c < 1 := by
    have hle1 : phiUncoupled Tv v_max ≤ 1 := by
      rw [phiUncoupled_apply]
      have h1 : 1 - v_max ≤ 1 := by linarith [hv_max_mem.1]
      have h2 : 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v_max) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (Tv - 23 - 5 * v_max)]
      have h3 : 0 ≤ 1 - v_max := sub_nonneg.mpr hv_max_mem.2
      rcases le_or_gt 0 (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v_max) ^ 2) with hnn | hneg
      · nlinarith
      · exact (mul_nonpos_of_nonneg_of_nonpos h3 hneg.le).trans zero_le_one
    linarith
  have hphi0_lt : phiUncoupled Tv 0 < c := by
    rw [phiUncoupled_at_zero]
    have hsqrt_nn : 0 ≤ Real.sqrt (100 * (1 - c)) := Real.sqrt_nonneg _
    have hdiff_gt : Real.sqrt (100 * (1 - c)) < Tv - 23 := by linarith
    have hsq_eq : (Real.sqrt (100 * (1 - c))) ^ 2 = 100 * (1 - c) := Real.sq_sqrt (by linarith)
    nlinarith
  have hv_max_Ioo : v_max ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hv_max_mem.1 (fun h ↦ by linarith [h ▸ hv_max_gt]),
     lt_of_le_of_ne hv_max_mem.2 (fun h ↦ by rw [h, phiUncoupled_at_one] at hv_max_gt; linarith)⟩
  have hcont : ∀ s, ContinuousOn (phiUncoupled Tv) s :=
    fun _ ↦ (continuous_phiUncoupled Tv).continuousOn
  obtain ⟨v_low, hv_low_mem, hv_low_eq⟩ :=
    intermediate_value_Icc hv_max_Ioo.1.le (hcont _) ⟨hphi0_lt.le, hv_max_gt.le⟩
  obtain ⟨v_high, hv_high_mem, hv_high_eq⟩ := intermediate_value_Icc' hv_max_Ioo.2.le (hcont _)
    ⟨by rw [phiUncoupled_at_one]; exact hc0.le, hv_max_gt.le⟩
  have hv_low_pos : 0 < v_low := lt_of_le_of_ne hv_low_mem.1 (fun h ↦ by linarith [h ▸ hv_low_eq])
  have hv_low_lt_max : v_low < v_max :=
    lt_of_le_of_ne hv_low_mem.2 (fun h ↦ by linarith [h ▸ hv_low_eq])
  have hv_max_lt_high : v_max < v_high :=
    lt_of_le_of_ne hv_high_mem.1 (fun h ↦ by linarith [h ▸ hv_high_eq])
  have hv_high_lt1 : v_high < 1 := lt_of_le_of_ne hv_high_mem.2 (fun h ↦ by
    rw [h, phiUncoupled_at_one] at hv_high_eq; linarith)
  have hlt_lh : v_low < v_high := hv_low_lt_max.trans hv_max_lt_high
  have hv_low_Icc : v_low ∈ Icc (0 : ℝ) 1 := ⟨hv_low_pos.le, hlt_lh.le.trans hv_high_lt1.le⟩
  have hv_high_Icc : v_high ∈ Icc (0 : ℝ) 1 := ⟨hv_low_pos.le.trans hlt_lh.le, hv_high_lt1.le⟩
  have hcc := strictConcaveOn_phiUncoupled h28
  have hmid : ∀ v ∈ Ioo v_low v_high, c < phiUncoupled Tv v := fun v hv ↦ by
    have hlt := chord_lt_of_strictConcaveOn hcc hv_low_Icc hv_high_Icc hv.1 hv.2
    rw [hv_low_eq, hv_high_eq] at hlt
    have hden : v_high - v_low ≠ 0 := (sub_pos.mpr hlt_lh).ne'
    have hconst : ((v_high - v) / (v_high - v_low)) * c +
        ((v - v_low) / (v_high - v_low)) * c = c := by field_simp; ring
    linarith
  have hleft : ∀ v ∈ Ico (0 : ℝ) v_low, phiUncoupled Tv v < c := fun v hv ↦ by
    have hv_Icc : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le.trans hv_low_Icc.2⟩
    have hlt := chord_lt_of_strictConcaveOn hcc hv_Icc hv_high_Icc hv.2 hlt_lh
    rw [hv_low_eq, hv_high_eq] at hlt
    have hden : v_high - v ≠ 0 := (sub_pos.mpr (hv.2.trans hlt_lh)).ne'
    have hpos_coef : 0 < (v_high - v_low) / (v_high - v) :=
      div_pos (sub_pos.mpr hlt_lh) (sub_pos.mpr (hv.2.trans hlt_lh))
    have h1 : c - ((v_low - v) / (v_high - v)) * c =
        ((v_high - v_low) / (v_high - v)) * c := by field_simp; ring
    exact lt_of_mul_lt_mul_left (by linarith) hpos_coef.le
  have hright : ∀ v ∈ Ioc v_high 1, phiUncoupled Tv v < c := fun v hv ↦ by
    have hv_Icc : v ∈ Icc (0 : ℝ) 1 := ⟨hv_high_Icc.1.trans hv.1.le, hv.2⟩
    have hlt := chord_lt_of_strictConcaveOn hcc hv_low_Icc hv_Icc hlt_lh hv.1
    rw [hv_low_eq, hv_high_eq] at hlt
    have hden : v - v_low ≠ 0 := (sub_pos.mpr (hlt_lh.trans hv.1)).ne'
    have hpos_coef : 0 < (v_high - v_low) / (v - v_low) :=
      div_pos (sub_pos.mpr hlt_lh) (sub_pos.mpr (hlt_lh.trans hv.1))
    have h1 : c - ((v - v_high) / (v - v_low)) * c =
        ((v_high - v_low) / (v - v_low)) * c := by field_simp; ring
    exact lt_of_mul_lt_mul_left (by linarith) hpos_coef.le
  have hiff : ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v = c ↔ v = v_low ∨ v = v_high := by
    intro v hv
    refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases lt_trichotomy v v_low with h1 | rfl | h1
    · exfalso; linarith [hleft v ⟨hv.1, h1⟩]
    · exact Or.inl rfl
    · rcases lt_trichotomy v v_high with h2 | rfl | h2
      · exfalso; linarith [hmid v ⟨h1, h2⟩]
      · exact Or.inr rfl
      · exfalso; linarith [hright v ⟨h2, hv.2⟩]
  have hanti_der := deriv_phiUncoupled_strictAntiOn h28
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (phiUncoupled Tv)
    (deriv (phiUncoupled Tv)) hv_low_lt_max (hcont _)
    (fun x _ ↦ hasDerivAt_phiUncoupled_deriv Tv x)
  have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := ⟨hv_low_pos.le.trans hξ_mem.1.le,
    hξ_mem.2.le.trans hv_max_Ioo.2.le⟩
  have hder_low : 0 < deriv (phiUncoupled Tv) v_low := by
    have hpos_slope : 0 < (phiUncoupled Tv v_max - phiUncoupled Tv v_low) / (v_max - v_low) :=
      div_pos (by linarith) (sub_pos.mpr hv_low_lt_max)
    linarith [hanti_der hv_low_Icc hξ_Icc hξ_mem.1]
  obtain ⟨η, hη_mem, hη_slope⟩ := exists_hasDerivAt_eq_slope (phiUncoupled Tv)
    (deriv (phiUncoupled Tv)) hv_max_lt_high (hcont _)
    (fun x _ ↦ hasDerivAt_phiUncoupled_deriv Tv x)
  have hη_Icc : η ∈ Icc (0 : ℝ) 1 := ⟨hv_max_Ioo.1.le.trans hη_mem.1.le,
    hη_mem.2.le.trans hv_high_lt1.le⟩
  have hder_high : deriv (phiUncoupled Tv) v_high < 0 := by
    have hneg_slope : (phiUncoupled Tv v_high - phiUncoupled Tv v_max) / (v_high - v_max) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hv_max_lt_high)
    linarith [hanti_der hη_Icc hv_high_Icc hη_mem.2]
  exact ⟨v_low, v_high, hv_low_pos, hlt_lh, hv_high_lt1, hv_low_eq, hv_high_eq, hiff,
    hleft, hmid, hright, hder_low, hder_high⟩

/-- If the supremum of `phiUncoupled Tv` on `[0, 1]` is strictly less than `c`, then
`phiUncoupled Tv v < c` for every `v ∈ [0, 1]`. -/
theorem phiUncoupled_lt_of_peak_lt {Tv c : ℝ}
    (hpeak : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < c) :
    ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v < c := fun v hv ↦
  (le_csSup (isCompact_Icc.image_of_continuousOn
    (continuous_phiUncoupled Tv).continuousOn).bddAbove ⟨v, hv, rfl⟩).trans_lt hpeak

/-! ### 3. Uncoupled Temperature-Dependent ODE and Figure 2 Bifurcation -/

/-- Factored form `uncoupledRhs Tv v = 2 * v * uncoupledReduced Tv v`. -/
theorem uncoupledRhs_eq (Tv v : ℝ) : uncoupledRhs Tv v = 2 * v * uncoupledReduced Tv v := by
  rw [uncoupledRhs_apply, forestRhs_apply, forestGrowth_ambientTemp, gammaParam_def,
    uncoupledReduced_apply, phiUncoupled_apply]
  ring

/-- Equilibria of `uncoupledRhs Tv`: `v = 0` or `phiUncoupled Tv v = 1 / 10`. -/
theorem uncoupledRhs_eq_zero_iff (Tv v : ℝ) :
    uncoupledRhs Tv v = 0 ↔ v = 0 ∨ phiUncoupled Tv v = 1 / 10 := by
  rw [uncoupledRhs_eq, mul_eq_zero, mul_eq_zero, uncoupledReduced_apply, sub_eq_zero]
  norm_num

/-- Derivative of `v ↦ uncoupledRhs Tv v`. -/
theorem hasDerivAt_uncoupledRhs (Tv v : ℝ) :
    HasDerivAt (uncoupledRhs Tv)
      (2 * (phiUncoupled Tv v - 1 / 10) + 2 * v * deriv (phiUncoupled Tv) v) v := by
  have hfn : uncoupledRhs Tv = fun w ↦ (2 * w) * (phiUncoupled Tv w - 1 / 10) := by
    ext w; rw [uncoupledRhs_eq, uncoupledReduced_apply]
  rw [hfn]
  have h1 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 v := by
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun w ↦ phiUncoupled Tv w - 1 / 10) (deriv (phiUncoupled Tv) v) v :=
    (hasDerivAt_phiUncoupled_deriv Tv v).sub_const (1 / 10 : ℝ)
  convert h1.fun_mul h2 using 1

/-- Derivative of `uncoupledRhs Tv` at `v = 0`. -/
theorem deriv_uncoupledRhs_zero (Tv : ℝ) :
    deriv (uncoupledRhs Tv) 0 = 2 * (phiUncoupled Tv 0 - 1 / 10) := by
  rw [(hasDerivAt_uncoupledRhs Tv 0).deriv]
  ring

/-- Derivative of `uncoupledRhs Tv` at a positive branch root `phiUncoupled Tv v = 1 / 10`. -/
theorem deriv_uncoupledRhs_of_phi_eq {Tv v : ℝ} (hv : phiUncoupled Tv v = 1 / 10) :
    deriv (uncoupledRhs Tv) v = 2 * v * deriv (phiUncoupled Tv) v := by
  rw [(hasDerivAt_uncoupledRhs Tv v).deriv, hv]
  ring

/-- Forward invariance of `[0, 1]` for any global forward solution of the uncoupled
temperature-dependent forest ODE. -/
theorem uncoupled_ode_invariant_Icc {Tv : ℝ} {v : ℝ → ℝ} {v₀ : ℝ}
    (hv0 : v₀ ∈ Icc (0 : ℝ) 1)
    (hv : ODE.IsGlobalODESolutionIci (fun _ ↦ uncoupledRhs Tv) v₀ v) :
    ∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1 := by
  have hv_rew : ODE.IsGlobalODESolutionIci
      (fun _ w ↦ w * (2 * (phiUncoupled Tv w - 1 / 10))) v₀ v := by
    refine ⟨hv.continuousOn, hv.apply_zero, fun s hs ↦ ?_⟩
    have heq : (fun w ↦ w * (2 * (phiUncoupled Tv w - 1 / 10))) = uncoupledRhs Tv := by
      ext w; rw [uncoupledRhs_eq, uncoupledReduced_apply]; ring
    rw [heq]
    exact hv.hasDerivWithinAt hs
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t :=
    nonneg_of_isGlobalODESolutionIci_mul_factor (fun w ↦ 2 * (phiUncoupled Tv w - 1 / 10))
      (continuous_const.mul ((continuous_phiUncoupled Tv).sub continuous_const)) hv0.1 hv_rew
  have hf1 : uncoupledRhs Tv 1 < 0 := by
    rw [uncoupledRhs_eq, uncoupledReduced_apply, phiUncoupled_at_one]; norm_num
  exact fun t ht ↦ ⟨hnonneg t ht,
    le_one_of_isGlobalODESolutionIci_rhs_one_neg (uncoupledRhs Tv) hf1 hv0.2 hv t ht⟩

/-- Global existence, uniqueness, and `[0, 1]` invariance of solutions to the uncoupled
temperature-dependent forest ODE on `[0, ∞)`. -/
theorem existsUnique_uncoupled_ode (Tv : ℝ) {v₀ : ℝ} (hv0 : v₀ ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ uncoupledRhs Tv) v₀ v ∧
      (∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1) ∧
      ∀ w : ℝ → ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ uncoupledRhs Tv) v₀ w →
        EqOn w v (Ici 0) := by
  let f' : ℝ → ℝ := fun v ↦
    2 * (phiUncoupled Tv v - 1 / 10) +
      2 * v * (-(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) +
        (1 / 10 : ℝ) * (1 - v) * (Tv - 23 - 5 * v))
  have hf : ∀ v, HasDerivAt (uncoupledRhs Tv) (f' v) v := fun v ↦ by
    have h := hasDerivAt_uncoupledRhs Tv v
    rwa [deriv_phiUncoupled_eq] at h
  have hf'_cont : Continuous f' := by
    dsimp [f']
    have hphi := continuous_phiUncoupled Tv
    fun_prop
  have hf0 : uncoupledRhs Tv 0 = 0 := by rw [uncoupledRhs_eq]; ring
  have hf1 : uncoupledRhs Tv 1 ≤ 0 := by
    rw [uncoupledRhs_eq, uncoupledReduced_apply, phiUncoupled_at_one]; norm_num
  exact existsUnique_ode_Icc_of_invariant (uncoupledRhs Tv) f' hf hf'_cont hf0 hf1
    (fun _ hw0 w hw ↦ uncoupled_ode_invariant_Icc hw0 hw) hv0

/-- Elementary bound `23 + √90 < 32.5` showing `32.5` lies inside the bistable window. -/
theorem sqrt_90_lt : 23 + Real.sqrt 90 < (325 / 10 : ℝ) := by
  have hsqrt : Real.sqrt 90 < (19 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Figure 2 saddle-node threshold bounds: `phiUncoupled 34.7 0.65 > 0.1`,
`phiUncoupled 34.8 v < 0.1` for all `v ∈ [0, 1]`, and the unique saddle-node temperature `Tv_sn`
at `c = 0.1` lies in `(34.7, 34.8)`. -/
theorem uncoupled_saddleNode_Tv_bounds :
    (∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled (348 / 10) v < 1 / 10) ∧
      (1 / 10 : ℝ) < phiUncoupled (347 / 10) (13 / 20) ∧
      ∃! Tv_sn ∈ Ioo (23 + Real.sqrt 90) 38,
        sSup (phiUncoupled Tv_sn '' Icc (0 : ℝ) 1) = 1 / 10 ∧
        Tv_sn ∈ Ioo (347 / 10 : ℝ) (348 / 10) := by
  have h348_le : ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled (348 / 10) v ≤ 6413 / 67500 := fun v hv ↦ by
    have htan :=
      phiUncoupled_le_tangent (Tv := 348 / 10) (v₀ := 2 / 3) (by norm_num) (by norm_num) hv
    rw [show phiUncoupled (348 / 10) (2 / 3) = 6371 / 67500 by rw [phiUncoupled_apply]; norm_num,
      show deriv (phiUncoupled (348 / 10)) (2 / 3) = -(7 / 7500) by
        rw [(hasDerivAt_phiUncoupled (348 / 10) (2 / 3)).deriv]; norm_num] at htan
    linarith [hv.1]
  have h348 : ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled (348 / 10) v < 1 / 10 := fun v hv ↦
    (h348_le v hv).trans_lt (by norm_num)
  have h347 : (1 / 10 : ℝ) < phiUncoupled (347 / 10) (13 / 20) := by
    rw [phiUncoupled_apply]; norm_num
  have h90 : (100 * (1 - (1 / 10 : ℝ))) = 90 := by norm_num
  obtain ⟨Tv_sn, ⟨hTv_mem, hTv_eq⟩, hTv_uniq⟩ :=
    existsUnique_saddleNode_Tv (c := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
  rw [h90] at hTv_mem hTv_uniq
  have hpeak_347 : (1 / 10 : ℝ) < phiPeak (347 / 10) := h347.trans_le (le_csSup
    (isCompact_Icc.image_of_continuousOn
      (continuous_phiUncoupled (347 / 10)).continuousOn).bddAbove
    ⟨13 / 20, by norm_num, rfl⟩)
  have hpeak_348 : phiPeak (348 / 10) < 1 / 10 := by
    have hne : (phiUncoupled (348 / 10) '' Icc (0 : ℝ) 1).Nonempty :=
      ⟨phiUncoupled (348 / 10) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact (csSup_le hne (by rintro y ⟨v, hv, rfl⟩; exact h348_le v hv)).trans_lt (by norm_num)
  have hTv_28 : Tv_sn ∈ Icc (28 : ℝ) 38 := by
    have hsqrt_gt5 : 5 < Real.sqrt 90 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact ⟨by linarith [hTv_mem.1], hTv_mem.2.le⟩
  have h347_lt_Tv : (347 / 10 : ℝ) < Tv_sn := by
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · linarith [phiPeak_strictAntiOn hTv_28 (by norm_num) hlt,
        show phiPeak Tv_sn = 1 / 10 from hTv_eq]
    · rw [heq] at hTv_eq; change phiPeak (347 / 10) = 1 / 10 at hTv_eq; linarith
  have hTv_lt_348 : Tv_sn < 348 / 10 := by
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · linarith [phiPeak_strictAntiOn (by norm_num) hTv_28 hlt,
        show phiPeak Tv_sn = 1 / 10 from hTv_eq]
    · rw [← heq] at hTv_eq; change phiPeak (348 / 10) = 1 / 10 at hTv_eq; linarith
  refine ⟨h348, h347, Tv_sn, ⟨hTv_mem, hTv_eq, h347_lt_Tv, hTv_lt_348⟩,
    fun T' ⟨hT'_mem, hT'_eq, _⟩ ↦ hTv_uniq T' ⟨hT'_mem, hT'_eq⟩⟩

/-- Figure 2 bistable window `[32.5, 34.7]`: for every `Tv ∈ [32.5, 34.7]`, `uncoupledRhs Tv`
has exact three equilibria `0 < v_low < v_high < 1` in `[0, 1]`, with `0` and `v_high` linearly
stable and `v_low` linearly unstable. -/
theorem uncoupled_bistable_interval {Tv : ℝ} (hTv : Tv ∈ Icc (325 / 10 : ℝ) (347 / 10)) :
    ∃ v_low v_high : ℝ,
      0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
      uncoupledRhs Tv 0 = 0 ∧ uncoupledRhs Tv v_low = 0 ∧ uncoupledRhs Tv v_high = 0 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, uncoupledRhs Tv v = 0 ↔ v = 0 ∨ v = v_low ∨ v = v_high) ∧
      (∀ v ∈ Ioo (0 : ℝ) v_low, uncoupledRhs Tv v < 0) ∧
      (∀ v ∈ Ioo v_low v_high, 0 < uncoupledRhs Tv v) ∧
      (∀ v ∈ Ioc v_high 1, uncoupledRhs Tv v < 0) ∧
      deriv (uncoupledRhs Tv) 0 < 0 ∧
      0 < deriv (uncoupledRhs Tv) v_low ∧
      deriv (uncoupledRhs Tv) v_high < 0 := by
  have hTv_low : 23 + Real.sqrt (100 * (1 - (1 / 10 : ℝ))) < Tv := by
    rw [show (100 * (1 - (1 / 10 : ℝ))) = 90 by norm_num]
    exact sqrt_90_lt.trans_le hTv.1
  have h28 : 28 < Tv := by linarith [hTv.1]
  have hpeak : (1 / 10 : ℝ) < sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) := by
    have h13 : (1 / 10 : ℝ) < phiUncoupled (347 / 10) (13 / 20) :=
      uncoupled_saddleNode_Tv_bounds.2.1
    have hTv_ge28 : (28 : ℝ) ≤ Tv := h28.le
    have hphi_le : phiUncoupled (347 / 10) (13 / 20) ≤ phiUncoupled Tv (13 / 20) :=
      (strictAntiOn_phiUncoupled_Tv (v := 13 / 20) (by norm_num)).antitoneOn
        hTv_ge28 (by norm_num) hTv.2
    exact (h13.trans_le hphi_le).trans_le (le_csSup (isCompact_Icc.image_of_continuousOn
      (continuous_phiUncoupled Tv).continuousOn).bddAbove ⟨13 / 20, by norm_num, rfl⟩)
  obtain ⟨v_low, v_high, hv_low_pos, hlt_lh, hv_high_lt1, hlow_eq, hhigh_eq, hiff,
      hleft, hmid, hright, hder_low, hder_high⟩ :=
    phiUncoupled_two_roots_of_saddleNode_window hTv_low (by norm_num) hpeak h28
  refine ⟨v_low, v_high, hv_low_pos, hlt_lh, hv_high_lt1,
    (uncoupledRhs_eq_zero_iff Tv 0).mpr (Or.inl rfl),
    (uncoupledRhs_eq_zero_iff Tv v_low).mpr (Or.inr hlow_eq),
    (uncoupledRhs_eq_zero_iff Tv v_high).mpr (Or.inr hhigh_eq),
    fun v hv ↦ by rw [uncoupledRhs_eq_zero_iff, hiff v hv],
    fun v hv ↦ by
      rw [uncoupledRhs_eq, uncoupledReduced_apply]
      nlinarith [hv.1, hleft v ⟨hv.1.le, hv.2⟩],
    fun v hv ↦ by
      rw [uncoupledRhs_eq, uncoupledReduced_apply]
      nlinarith [hv_low_pos.trans hv.1, hmid v hv],
    fun v hv ↦ by
      rw [uncoupledRhs_eq, uncoupledReduced_apply]
      nlinarith [hv_low_pos.trans (hlt_lh.trans hv.1), hright v hv],
    by rw [deriv_uncoupledRhs_zero]; linarith [hleft 0 ⟨le_rfl, hv_low_pos⟩],
    by rw [deriv_uncoupledRhs_of_phi_eq hlow_eq]; positivity,
    by rw [deriv_uncoupledRhs_of_phi_eq hhigh_eq]; nlinarith [hv_low_pos.trans hlt_lh]⟩

/-- Figure 2 monostable positive regime: for `Tv ∈ (23 - √90, 23 + √90)`, `uncoupledRhs Tv`
has a unique positive equilibrium `v_star ∈ (0, 1)` which is linearly stable, while `v = 0` is
linearly unstable. -/
theorem uncoupled_monostable_positive {Tv : ℝ}
    (hTv : Tv ∈ Ioo (23 - Real.sqrt 90) (23 + Real.sqrt 90)) :
    ∃ v_star ∈ Ioo (0 : ℝ) 1,
      uncoupledRhs Tv v_star = 0 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, uncoupledRhs Tv v = 0 ↔ v = 0 ∨ v = v_star) ∧
      (∀ v ∈ Ioo (0 : ℝ) v_star, 0 < uncoupledRhs Tv v) ∧
      (∀ v ∈ Ioc v_star 1, uncoupledRhs Tv v < 0) ∧
      0 < deriv (uncoupledRhs Tv) 0 ∧ deriv (uncoupledRhs Tv) v_star < 0 := by
  have hphi0 : (1 / 10 : ℝ) < phiUncoupled Tv 0 := by
    rw [phiUncoupled_gt_iff (by norm_num), show (100 * (1 - (1 / 10 : ℝ))) = 90 by norm_num]
    exact hTv
  obtain ⟨v_star, hv_Ioo, hv_eq, hleft, hright, hder_star⟩ :=
    phiUncoupled_sign_of_gt (by norm_num) hphi0
  refine ⟨v_star, hv_Ioo, (uncoupledRhs_eq_zero_iff Tv v_star).mpr (Or.inr hv_eq), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro v hv
    rw [uncoupledRhs_eq_zero_iff]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        rcases lt_trichotomy v v_star with hlt | rfl | hgt
        · exfalso; linarith [hleft v ⟨hv.1, hlt⟩]
        · rfl
        · exfalso; linarith [hright v ⟨hgt, hv.2⟩]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr hv_eq
  · intro v hv
    rw [uncoupledRhs_eq, uncoupledReduced_apply]
    nlinarith [hv.1, hleft v ⟨hv.1.le, hv.2⟩]
  · intro v hv
    rw [uncoupledRhs_eq, uncoupledReduced_apply]
    nlinarith [hv_Ioo.1.trans hv.1, hright v hv]
  · rw [deriv_uncoupledRhs_zero]; linarith
  · rw [deriv_uncoupledRhs_of_phi_eq hv_eq]; nlinarith [hv_Ioo.1]

/-- Figure 2 extinction regimes: when `Tv ≤ 23 - √90` or `Tv > Tv_sn`, `uncoupledRhs Tv` is
strictly negative on `(0, 1]`, so there are no positive equilibria in `(0, 1]`. -/
theorem uncoupled_extinction_regime {Tv : ℝ}
    (hTv : Tv ≤ 23 - Real.sqrt 90 ∨
      ∃ Tv_sn ∈ Ioo (23 + Real.sqrt 90) 38,
        sSup (phiUncoupled Tv_sn '' Icc (0 : ℝ) 1) = 1 / 10 ∧ Tv_sn < Tv) :
    ∀ v ∈ Ioc (0 : ℝ) 1, uncoupledRhs Tv v < 0 := by
  intro v hv
  have hphi_lt : phiUncoupled Tv v < 1 / 10 := by
    rcases hTv with hlow | ⟨Tv_sn, hTv_sn_mem, hTv_sn_eq, hTv_gt⟩
    · refine phiUncoupled_lt_of_le_low_thresh (c := (1 / 10 : ℝ)) (by norm_num) ?_ v hv
      rwa [show (100 * (1 - (1 / 10 : ℝ))) = 90 by norm_num]
    · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
      · rw [phiUncoupled_at_one]; norm_num
      · have hsqrt_gt5 : 5 < Real.sqrt 90 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hTv_sn_ge28 : (28 : ℝ) ≤ Tv_sn := by linarith [hTv_sn_mem.1]
        have hTv_ge28 : (28 : ℝ) ≤ Tv := hTv_sn_ge28.trans hTv_gt.le
        have hlt_sn := strictAntiOn_phiUncoupled_Tv ⟨hv.1.le, hv_lt1⟩ hTv_sn_ge28 hTv_ge28 hTv_gt
        have hle_sup : phiUncoupled Tv_sn v ≤ sSup (phiUncoupled Tv_sn '' Icc (0 : ℝ) 1) :=
          le_csSup (isCompact_Icc.image_of_continuousOn
            (continuous_phiUncoupled Tv_sn).continuousOn).bddAbove ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
        linarith
  rw [uncoupledRhs_eq, uncoupledReduced_apply]
  nlinarith [hv.1]

end Papers.arxiv_2309_08026

end
