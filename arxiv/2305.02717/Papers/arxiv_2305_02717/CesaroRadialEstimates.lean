module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangmei Sun, Fangqin Ye, Liuchang Zhou, "A
   Ces\`aro-like operator from Besov spaces to some spaces of analytic functions",
   arXiv:2305.02717, https://arxiv.org/abs/2305.02717v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MobiusBesov.Space
public import PaperLib.Analysis.Complex.MobiusBesov.Growth
public import PaperLib.Analysis.Complex.MeanLipschitz.Space
public import PaperLib.Analysis.Complex.CesaroOperator.Basic

import PaperLib.Analysis.Complex.AnalyticBesov.Duality

/-!
# Radial $L^s$ Derivative Estimates for $\mathcal{C}_\mu$ (`arXiv:2305.02717`, Section 3)

Develops the radial $L^s$ derivative bounds and ball-congruence identity for the Cesàro-like
operator $\mathcal{C}_\mu$ on the Besov space $B_p(\mathbb{D})$, combining Minkowski's integral
inequality for radial means, the Bloch and logarithmic growth estimates on $B_p(\mathbb{D})$, and
Forelli–Rudin circle-integral estimates.

## Main declarations

* `cesaroLikeOp_congr_ball`: congruence of `Complex.cesaroLikeOp μ` under `Set.EqOn` on the open
  unit disc.
* `radialWeight_deriv_cesaroLikeOp_le`: global weighted $L^s$ radial-mean derivative estimate for
  `Complex.cesaroLikeOp μ f` on `Complex.DiskBesovSpace p`.
* `radialWeight_deriv_cesaroLikeOp_le_of_closedBall`: weighted $L^s$ radial-mean derivative
  estimate on compact subdiscs `Metric.closedBall (0 : ℂ) δ` for locally uniformly small
  holomorphic functions.

## Source correspondence

In `main.tex` (`arXiv:2305.02717v1`):
* Section 3 (equations (3.2)–(3.5), lines 463–495, and compactness estimates, lines 554–578):
  `cesaroLikeOp_congr_ball`, `radialWeight_deriv_cesaroLikeOp_le`,
  `radialWeight_deriv_cesaroLikeOp_le_of_closedBall`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

section RadialDerivativeEstimates

private lemma conj_exponent_pos {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) : 0 < q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1q : 1 / q = (p - 1) / p := by
    have : 1 / q = 1 - 1 / p := by linarith
    rw [this]; field_simp [hp0.ne']
  have h1q_pos : 0 < 1 / q := by rw [h1q]; exact div_pos (sub_pos.mpr hp) hp0
  exact one_div_pos.mp h1q_pos

private lemma one_le_log_exp_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

private lemma radialMean_rpow_add_le {s : ℝ} (hs : 1 ≤ s) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn g₁ (ball (0 : ℂ) 1)) (hg₂ : ContinuousOn g₂ (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (Complex.DiskHardySpace.radialMean s (fun z ↦ g₁ z + g₂ z) r) ^ (1 / s) ≤
      (Complex.DiskHardySpace.radialMean s g₁ r) ^ (1 / s) +
        (Complex.DiskHardySpace.radialMean s g₂ r) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  set q : ℝ≥0∞ := ENNReal.ofReal s
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hs
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = s := ENNReal.toReal_ofReal hs0.le
  have hg₁₂ : ContinuousOn (fun z ↦ g₁ z + g₂ z) (ball (0 : ℂ) 1) := hg₁.add hg₂
  have htri := Complex.radialSliceELpNorm_add_le hq1 g₁ g₂ r
  rw [Complex.radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hg₁₂ hr0 hr1,
    Complex.radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hg₁ hr0 hr1,
    Complex.radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hg₂ hr0 hr1,
    hq_toReal, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg s g₁ r) _)
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg s g₂ r) _)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg s g₁ r) _)
    (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg s g₂ r) _))).mp htri

private lemma radialMean_rpow_le_const_mul {s : ℝ} (hs : 0 < s) {M : ℝ} (hM : 0 ≤ M)
    {g h : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    (hh : ContinuousOn h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpt : ∀ θ : ℝ, ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
      M * ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :
    (Complex.DiskHardySpace.radialMean s g r) ^ (1 / s) ≤
      M * (Complex.DiskHardySpace.radialMean s h r) ^ (1 / s) := by
  have hcircle : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hpath : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hint_g : IntervalIntegrable
      (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s)
      volume 0 (2 * Real.pi) :=
    ((hg.comp_continuous hpath hcircle).norm.rpow_const fun _ ↦ Or.inr hs.le).intervalIntegrable
      0 (2 * Real.pi)
  have hint_h : IntervalIntegrable
      (fun θ : ℝ ↦ M ^ s * ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s)
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hh.comp_continuous hpath hcircle).norm.rpow_const
      fun _ ↦ Or.inr hs.le))).intervalIntegrable 0 (2 * Real.pi)
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s ≤
      M ^ s * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_g hint_h fun θ _ ↦ ?_
    exact (Real.rpow_le_rpow (norm_nonneg _) (hpt θ) hs.le).trans
      (Real.mul_rpow hM (norm_nonneg _)).le
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
  have hmean_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s ≤
      M ^ s * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s) := by
    have h1 := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    linarith
  have hg_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)
  have hh_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)
  calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s) ^ (1 / s)
      ≤ (M ^ s * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s)) ^ (1 / s) :=
        Real.rpow_le_rpow hg_nn hmean_le (by positivity)
    _ = (M ^ s) ^ (1 / s) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s) ^ (1 / s) :=
        Real.mul_rpow (Real.rpow_nonneg hM s) hh_nn
    _ = M * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hs.ne', Real.rpow_one]

private lemma continuousOn_setIntegral_Ico_of_continuousOn_prod {K : ℝ × ℂ → ℂ}
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hK : ∀ r ∈ Ico (0 : ℝ) 1, ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r)) :
    ContinuousOn (fun z : ℂ ↦ ∫ t in Ico (0 : ℝ) 1, K (t, z) ∂μ) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r₀ : ℝ := (‖z₀‖ + 1) / 2
  have hr₀_mem : r₀ ∈ Ico (0 : ℝ) 1 := ⟨by positivity, by dsimp [r₀]; linarith⟩
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) r₀ := by
    rw [mem_ball_zero_iff]; dsimp [r₀]; linarith
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r₀)
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (hK r₀ hr₀_mem).norm
  set C : ℝ := max M 0
  let ν : Measure ℝ := μ.restrict (Ico (0 : ℝ) 1)
  have hcont_sub : Continuous (fun z : closedBall (0 : ℂ) r₀ ↦ ∫ t, K (t, z.1) ∂ν) := by
    refine continuous_of_dominated (fun z ↦ ?_) (fun z ↦ ?_) (integrable_const C) ?_
    · have hcont_t : ContinuousOn (fun t : ℝ ↦ K (t, z.1)) (Icc (0 : ℝ) 1) :=
        (hK r₀ hr₀_mem).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, z.2⟩
      exact (hcont_t.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
    · dsimp only [ν]
      rw [ae_restrict_iff' measurableSet_Ico]
      exact Eventually.of_forall fun t ht ↦
        (hM ⟨(t, z.1), ⟨Ico_subset_Icc_self ht, z.2⟩, rfl⟩).trans (le_max_left _ _)
    · rw [ae_restrict_iff' measurableSet_Ico]
      refine Eventually.of_forall fun t ht ↦ ?_
      exact ((hK r₀ hr₀_mem).comp_continuous
        (continuous_const.prodMk continuous_subtype_val)
        fun z ↦ ⟨Ico_subset_Icc_self ht, z.2⟩)
  have hcontOn : ContinuousOn (fun z : ℂ ↦ ∫ t in Ico (0 : ℝ) 1, K (t, z) ∂μ)
      (closedBall (0 : ℂ) r₀) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact (hcontOn.continuousAt (mem_nhds_iff.mpr
    ⟨ball (0 : ℂ) r₀, ball_subset_closedBall, isOpen_ball, hz₀_ball⟩)).continuousWithinAt

private lemma continuousOn_cesaroKernel_prod {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {k : ℕ} {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun p : ℝ × ℂ ↦ ((p.1 : ℂ) * g ((p.1 : ℂ) * p.2)) / (1 - (p.1 : ℂ) * p.2) ^ k)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) := by
  have hmap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r, (p.1 : ℂ) * p.2 ∈ ball (0 : ℂ) 1 := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * r := mul_le_mul ht.2 (mem_closedBall_zero_iff.mp hz) (norm_nonneg z)
          zero_le_one
      _ = r := one_mul r
      _ < 1 := hr1
  have hden : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r,
      (1 - (p.1 : ℂ) * p.2) ^ k ≠ 0 := fun p hp ↦ by
    refine pow_ne_zero k fun h0 ↦ ?_
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_one] at hnorm
    exact (mem_ball_zero_iff.mp (hmap p hp)).ne hnorm
  refine ContinuousOn.div ?_ ?_ hden
  · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hg.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn
        hmap)
  · exact ((continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)).pow k).continuousOn

private lemma continuousOn_cesaroKernel_slice {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {k : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (fun z : ℂ ↦ ((t : ℂ) * g ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ^ k)
      (ball (0 : ℂ) 1) := by
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  refine ContinuousOn.div ?_ ?_ fun z hz ↦ pow_ne_zero k fun h0 ↦ ?_
  · exact continuousOn_const.mul
      (hg.comp (continuous_const.mul continuous_id).continuousOn hmap)
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).pow k).continuousOn
  · have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_one] at hnorm
    exact (mem_ball_zero_iff.mp (hmap z hz)).ne hnorm

private lemma integrableOn_radialMean_rpow_of_continuousOn {s : ℝ} (hs : 0 < s)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {r : ℝ} (hr0 : 0 ≤ r)
    {K : ℝ × ℂ → ℂ} (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r)) :
    IntegrableOn
      (fun t : ℝ ↦ (Complex.DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s))
      (Ico (0 : ℝ) 1) μ := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r)
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hK.norm
  set C : ℝ := max M 0
  have hK_slice : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ K (p.1, (r : ℂ) * PolydiscHardyCore.circleChar p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine hK.comp (continuous_fst.prodMk (continuous_const.mul
      (PolydiscHardyCore.continuous_circleChar.comp continuous_snd))).continuousOn ?_
    rintro ⟨t, θ⟩ ⟨ht, _⟩
    refine ⟨ht, ?_⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
      PolydiscHardyCore.norm_circleChar, mul_one]
  have hmean_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r)
      (Icc (0 : ℝ) 1) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine continuous_of_dominated (fun t : Icc (0 : ℝ) 1 ↦ ?_) (fun t ↦ Eventually.of_forall
      fun θ ↦ ?_) (integrable_const (C ^ s)) (Eventually.of_forall fun θ ↦ ?_)
    · have hc : Continuous (fun θ : AddCircle (1 : ℝ) ↦
          K (t.1, (r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
        hK_slice.comp_continuous (continuous_const.prodMk continuous_id)
          fun θ ↦ ⟨t.2, mem_univ _⟩
      exact (hc.norm.rpow_const fun _ ↦ Or.inr hs.le).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
      have hbd : ‖K (t.1, (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤ C := by
        refine (hM ⟨(t.1, (r : ℂ) * PolydiscHardyCore.circleChar θ), ⟨t.2, ?_⟩, rfl⟩).trans
          (le_max_left _ _)
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
          PolydiscHardyCore.norm_circleChar, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) hbd hs.le
    · have hc : Continuous (fun t : Icc (0 : ℝ) 1 ↦
          ‖K (t.1, (r : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
        (hK_slice.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun x ↦ ⟨x.2, mem_univ _⟩).norm
      exact hc.rpow_const fun _ ↦ Or.inr hs.le
  exact ((hmean_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)).integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self

private lemma forelliRudin_radialMean_inv_one_sub {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ {t r : ℝ}, t ∈ Ico (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) 1 →
      (Complex.DiskHardySpace.radialMean s
        (fun z : ℂ ↦ (1 - (t : ℂ) * z)⁻¹) r) ^ (1 / s) ≤
        C * (1 - t * r) ^ (-(1 - 1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨C₀, hC₀, hFR⟩ := Complex.forelliRudin_circle_integral_le hs
  refine ⟨((2 * Real.pi)⁻¹ * C₀) ^ (1 / s), by positivity, fun {t r} ht hr ↦ ?_⟩
  have htr : t * r ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hr.1, by nlinarith [ht.1, ht.2, hr.2]⟩
  have h1tr : 0 < 1 - t * r := sub_pos.mpr htr.2
  have hmean : Complex.DiskHardySpace.radialMean s (fun z : ℂ ↦ (1 - (t : ℂ) * z)⁻¹) r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) := by
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
      show (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by push_cast; ring]
  rw [hmean]
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s)) ^ (1 / s)
      ≤ ((2 * Real.pi)⁻¹ * (C₀ * (1 - t * r) ^ (1 - s))) ^ (1 / s) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) hint_nn)
          (mul_le_mul_of_nonneg_left (hFR (t * r) htr) (by positivity)) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * C₀) ^ (1 / s) * ((1 - t * r) ^ (1 - s)) ^ (1 / s) := by
        rw [← mul_assoc]
        exact Real.mul_rpow (by positivity) (Real.rpow_nonneg h1tr.le _)
    _ = ((2 * Real.pi)⁻¹ * C₀) ^ (1 / s) * (1 - t * r) ^ (-(1 - 1 / s)) := by
        rw [← Real.rpow_mul h1tr.le]
        congr 2; field_simp [hs0.ne']; ring

private lemma forelliRudin_radialMean_inv_one_sub_sq {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ {t r : ℝ}, t ∈ Ico (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) 1 →
      (Complex.DiskHardySpace.radialMean s
        (fun z : ℂ ↦ ((1 - (t : ℂ) * z) ^ 2)⁻¹) r) ^ (1 / s) ≤
        C * (1 - t * r) ^ (-(2 - 1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨C₀, hC₀, hFR⟩ := Complex.forelliRudin_circle_integral_le (show 1 < 2 * s by linarith)
  refine ⟨((2 * Real.pi)⁻¹ * C₀) ^ (1 / s), by positivity, fun {t r} ht hr ↦ ?_⟩
  have htr : t * r ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hr.1, by nlinarith [ht.1, ht.2, hr.2]⟩
  have h1tr : 0 < 1 - t * r := sub_pos.mpr htr.2
  have hmean : Complex.DiskHardySpace.radialMean s (fun z : ℂ ↦ ((1 - (t : ℂ) * z) ^ 2)⁻¹) r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 * s)) := by
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_inv, norm_pow, Real.inv_rpow (pow_nonneg (norm_nonneg _) 2),
      ← Real.rpow_neg (pow_nonneg (norm_nonneg _) 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _),
      show (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by push_cast; ring]
    congr 2; push_cast; ring
  rw [hmean]
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 * s)) :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 * s))) ^ (1 / s)
      ≤ ((2 * Real.pi)⁻¹ * (C₀ * (1 - t * r) ^ (1 - 2 * s))) ^ (1 / s) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) hint_nn)
          (mul_le_mul_of_nonneg_left (hFR (t * r) htr) (by positivity)) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * C₀) ^ (1 / s) * ((1 - t * r) ^ (1 - 2 * s)) ^ (1 / s) := by
        rw [← mul_assoc]
        exact Real.mul_rpow (by positivity) (Real.rpow_nonneg h1tr.le _)
    _ = ((2 * Real.pi)⁻¹ * C₀) ^ (1 / s) * (1 - t * r) ^ (-(2 - 1 / s)) := by
        rw [← Real.rpow_mul h1tr.le]
        congr 2; field_simp [hs0.ne']; ring

/-- Congruence of `Complex.cesaroLikeOp μ` under `Set.EqOn` on `Metric.ball (0 : ℂ) 1`. -/
theorem cesaroLikeOp_congr_ball {μ : Measure ℝ} {f g : ℂ → ℂ}
    (h : EqOn f g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.cesaroLikeOp μ f z = Complex.cesaroLikeOp μ g z := by
  rw [Complex.cesaroLikeOp_apply_of_mem μ f hz, Complex.cesaroLikeOp_apply_of_mem μ g hz]
  refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
  have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  simp only [Complex.cesaroLikeKernel_def, h htz]

/-- Weighted radial $L^s$ derivative estimate for `Complex.cesaroLikeOp μ f` when
`f ∈ Complex.DiskBesovSpace p` (`1 < p < ∞`, `1 < s < ∞`, `1 / p + 1 / q = 1`). -/
theorem radialWeight_deriv_cesaroLikeOp_le {p q s : ℝ} (hs : 1 < s) (hpq : 1 / p + 1 / q = 1)
    [Fact (1 < p)] :
    ∃ C > 0, ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] (f : Complex.DiskBesovSpace p)
      {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r) ^ (1 / s) ≤
        C * ‖f‖ * ∫ t in Ico (0 : ℝ) 1,
          (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
            (1 - t * r) ^ (2 - 1 / s) ∂μ := by
  have hp : 1 < p := Fact.out
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hq0 : 0 < q := conj_exponent_pos hp hpq
  obtain ⟨C₁, hC₁, hFR₁⟩ := forelliRudin_radialMean_inv_one_sub hs
  obtain ⟨C₂, hC₂, hFR₂⟩ := forelliRudin_radialMean_inv_one_sub_sq hs
  obtain ⟨C_log, hC_log, hlog_bound⟩ :=
    Complex.DiskBesovSpace.exists_norm_apply_le_log_mul_norm hpq
  have hp1_nn : 0 ≤ (p - 1) ^ (1 / p) := Real.rpow_nonneg (sub_nonneg.mpr hp.le) _
  refine ⟨(p - 1) ^ (1 / p) * C₁ + C_log * C₂, by positivity, fun {μ} _ f {r} hr ↦ ?_⟩
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hs_exp_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  have hlog_r_ge1 : 1 ≤ Real.log (Real.exp 1 / (1 - r)) :=
    one_le_log_exp_div h1r_pos (by linarith [hr.1])
  have hlog_q_ge1 : 1 ≤ (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) :=
    Real.one_le_rpow hlog_r_ge1 (by positivity)
  let K₁ : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) * deriv f ((p.1 : ℂ) * p.2)) / (1 - (p.1 : ℂ) * p.2)
  let K₂ : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) * f ((p.1 : ℂ) * p.2)) / (1 - (p.1 : ℂ) * p.2) ^ 2
  let G₁ : ℂ → ℂ := fun z ↦ ∫ t in Ico (0 : ℝ) 1, K₁ (t, z) ∂μ
  let G₂ : ℂ → ℂ := fun z ↦ ∫ t in Ico (0 : ℝ) 1, K₂ (t, z) ∂μ
  have hK₁_prod : ∀ ρ ∈ Ico (0 : ℝ) 1,
      ContinuousOn K₁ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ) := fun ρ hρ ↦ by
    simpa [K₁, pow_one] using continuousOn_cesaroKernel_prod
      (f.differentiableOn.deriv isOpen_ball).continuousOn (k := 1) hρ.1 hρ.2
  have hK₂_prod : ∀ ρ ∈ Ico (0 : ℝ) 1,
      ContinuousOn K₂ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ) := fun ρ hρ ↦
    continuousOn_cesaroKernel_prod f.continuousOn (k := 2) hρ.1 hρ.2
  have hG₁_cont : ContinuousOn G₁ (ball (0 : ℂ) 1) :=
    continuousOn_setIntegral_Ico_of_continuousOn_prod hK₁_prod
  have hG₂_cont : ContinuousOn G₂ (ball (0 : ℂ) 1) :=
    continuousOn_setIntegral_Ico_of_continuousOn_prod hK₂_prod
  have hcongr_mean : Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r =
      Complex.DiskHardySpace.radialMean s (fun z ↦ G₁ z + G₂ z) r :=
    Complex.radialMean_congr_ball s
      (fun z hz ↦ Complex.deriv_cesaroLikeOp_eq_integral f.differentiableOn hz) hr
  have hadd := radialMean_rpow_add_le hs.le hG₁_cont hG₂_cont hr.1.le hr.2
  have hmink₁ := Complex.radialMean_integral_le_integral_radialMean (μ := μ) hs.le hr.1.le hr.2
    (hK₁_prod r ⟨hr.1.le, hr.2⟩)
  have hmink₂ := Complex.radialMean_integral_le_integral_radialMean (μ := μ) hs.le hr.1.le hr.2
    (hK₂_prod r ⟨hr.1.le, hr.2⟩)
  have hsem_le : f.seminorm ≤ ‖f‖ := by
    rw [f.norm_eq]; linarith [norm_nonneg (f 0)]
  let W : ℝ → ℝ := fun t ↦ (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
    (1 - t * r) ^ (2 - 1 / s)
  have hW_int : IntegrableOn W (Ico (0 : ℝ) 1) μ := by
    have hcont : ContinuousOn W (Icc (0 : ℝ) 1) := by
      refine continuousOn_const.div ?_ fun t ht ↦ ?_
      · exact ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
          fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2, hr.1, hr.2] : 0 < 1 - t * r).ne')
      · exact (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2, hr.1, hr.2] : 0 < 1 - t * r) _).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hslice_pt₁ : ∀ t ∈ Ico (0 : ℝ) 1,
      (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ≤
        ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * W t := fun t ht ↦ by
    have htr0 : 0 ≤ t * r := mul_nonneg ht.1 hr.1.le
    have htr1 : t * r ≤ r := mul_le_of_le_one_left hr.1.le ht.2.le
    have htr_lt : t * r < 1 := htr1.trans_lt hr.2
    have h1tr_pos : 0 < 1 - t * r := sub_pos.mpr htr_lt
    have hpt : ∀ θ : ℝ, ‖K₁ (t, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        ((p - 1) ^ (1 / p) * ‖f‖ / (1 - t * r)) *
          ‖(1 - (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹‖ := by
      intro θ
      set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_mul, Complex.norm_of_nonneg hr.1.le, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hz_norm]
        exact htr_lt
      have hbl := f.one_sub_sq_mul_norm_deriv_le htz_mem
      have htr_sq : (t * r) ^ 2 ≤ t * r := by nlinarith [htr0, htr_lt]
      have h1tz_norm : 1 - t * r ≤ 1 - ‖(t : ℂ) * z‖ ^ 2 := by
        rw [norm_mul, Complex.norm_of_nonneg ht.1, hz_norm]
        linarith
      have hd_le : ‖deriv f ((t : ℂ) * z)‖ ≤ (p - 1) ^ (1 / p) * ‖f‖ / (1 - t * r) := by
        rw [le_div_iff₀ h1tr_pos, mul_comm]
        calc (1 - t * r) * ‖deriv f ((t : ℂ) * z)‖
            ≤ (1 - ‖(t : ℂ) * z‖ ^ 2) * ‖deriv f ((t : ℂ) * z)‖ :=
              mul_le_mul_of_nonneg_right h1tz_norm (norm_nonneg _)
          _ ≤ (p - 1) ^ (1 / p) * f.seminorm := hbl
          _ ≤ (p - 1) ^ (1 / p) * ‖f‖ := mul_le_mul_of_nonneg_left hsem_le hp1_nn
      dsimp [K₁]
      rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
      calc t * ‖deriv f ((t : ℂ) * z)‖ * ‖(1 - (t : ℂ) * z)⁻¹‖
          ≤ 1 * ((p - 1) ^ (1 / p) * ‖f‖ / (1 - t * r)) * ‖(1 - (t : ℂ) * z)⁻¹‖ := by
            gcongr; exact ht.2.le
        _ = ((p - 1) ^ (1 / p) * ‖f‖ / (1 - t * r)) * ‖(1 - (t : ℂ) * z)⁻¹‖ := by rw [one_mul]
    have hK₁_slice : ContinuousOn (fun z : ℂ ↦ K₁ (t, z)) (ball (0 : ℂ) 1) := by
      simpa [K₁, pow_one] using continuousOn_cesaroKernel_slice
        (f.differentiableOn.deriv isOpen_ball).continuousOn (k := 1) ht
    have hinv_slice : ContinuousOn (fun z : ℂ ↦ (1 - (t : ℂ) * z)⁻¹) (ball (0 : ℂ) 1) := by
      refine (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀
        fun z hz h0 ↦ ?_
      change 1 - (t : ℂ) * z = 0 at h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1] at hnorm
      have hlt : t * ‖z‖ < 1 := by
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
          _ = ‖z‖ := one_mul _
          _ < 1 := mem_ball_zero_iff.mp hz
      linarith
    have hrp := radialMean_rpow_le_const_mul hs0 (by positivity) hK₁_slice hinv_slice
      hr.1.le hr.2 hpt
    have hFR := hFR₁ ht ⟨hr.1.le, hr.2⟩
    have hsplit : (1 - t * r)⁻¹ * (1 - t * r) ^ (-(1 - 1 / s)) =
        ((1 - t * r) ^ (2 - 1 / s))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1tr_pos, ← Real.rpow_neg h1tr_pos.le]
      congr 1; ring
    calc (1 - r) ^ (1 - 1 / s) *
          (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) * (((p - 1) ^ (1 / p) * ‖f‖ / (1 - t * r)) *
            (C₁ * (1 - t * r) ^ (-(1 - 1 / s)))) :=
          mul_le_mul_of_nonneg_left (hrp.trans (mul_le_mul_of_nonneg_left hFR (by positivity)))
            (Real.rpow_nonneg h1r_pos.le _)
      _ = ((p - 1) ^ (1 / p) * C₁ * ‖f‖) *
            ((1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s)) := by
          rw [div_eq_mul_inv (a := (1 - r) ^ _),
            div_eq_mul_inv (a := (p - 1) ^ (1 / p) * ‖f‖), ← hsplit]; ring
      _ ≤ ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * W t := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [W]
          rw [div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos h1tr_pos _)]
          exact le_mul_of_one_le_right (Real.rpow_nonneg h1r_pos.le _) hlog_q_ge1
  have hslice_pt₂ : ∀ t ∈ Ico (0 : ℝ) 1,
      (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ≤
        (C_log * C₂ * ‖f‖) * W t := fun t ht ↦ by
    have htr0 : 0 ≤ t * r := mul_nonneg ht.1 hr.1.le
    have htr1 : t * r ≤ r := mul_le_of_le_one_left hr.1.le ht.2.le
    have htr_lt : t * r < 1 := htr1.trans_lt hr.2
    have h1tr_pos : 0 < 1 - t * r := sub_pos.mpr htr_lt
    have hpt : ∀ θ : ℝ, ‖K₂ (t, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        (C_log * ‖f‖ * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q)) *
          ‖((1 - (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ 2)⁻¹‖ := by
      intro θ
      set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_mul, Complex.norm_of_nonneg hr.1.le, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have htz_norm : ‖(t : ℂ) * z‖ = t * r := by
        rw [norm_mul, Complex.norm_of_nonneg ht.1, hz_norm]
      have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, htz_norm]; exact htr_lt
      have hfz := hlog_bound f htz_mem
      have htr_sq_lt : (t * r) ^ 2 < 1 := by nlinarith [htr0, htr_lt]
      have htr_sq_le : (t * r) ^ 2 ≤ r := by
        have h1 : (t * r) ^ 2 ≤ t * r := by nlinarith [htr0, htr_lt.le]
        exact h1.trans htr1
      have h1tz_sq_pos : 0 < 1 - ‖(t : ℂ) * z‖ ^ 2 := by
        rw [htz_norm]; linarith
      have h1tz_ge : 1 - r ≤ 1 - ‖(t : ℂ) * z‖ ^ 2 := by
        rw [htz_norm]; linarith
      have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have harg_ge1 : 1 ≤ 2 / (1 - ‖(t : ℂ) * z‖ ^ 2) := by
        rw [one_le_div h1tz_sq_pos]; linarith [sq_nonneg ‖(t : ℂ) * z‖]
      have harg_le : 2 / (1 - ‖(t : ℂ) * z‖ ^ 2) ≤ Real.exp 1 / (1 - r) :=
        div_le_div₀ (Real.exp_pos 1).le hexp_ge2 h1r_pos h1tz_ge
      have hlog_le : (Real.log (2 / (1 - ‖(t : ℂ) * z‖ ^ 2))) ^ (1 / q) ≤
          (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.log_nonneg harg_ge1)
          (Real.log_le_log (div_pos zero_lt_two h1tz_sq_pos) harg_le) (by positivity)
      have hfz_le : ‖f ((t : ℂ) * z)‖ ≤
          C_log * ‖f‖ * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) :=
        hfz.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      dsimp [K₂]
      rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
      calc t * ‖f ((t : ℂ) * z)‖ * ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖
          ≤ 1 * (C_log * ‖f‖ * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q)) *
              ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖ := by gcongr; exact ht.2.le
        _ = (C_log * ‖f‖ * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q)) *
              ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖ := by rw [one_mul]
    have hK₂_slice : ContinuousOn (fun z : ℂ ↦ K₂ (t, z)) (ball (0 : ℂ) 1) :=
      continuousOn_cesaroKernel_slice f.continuousOn (k := 2) ht
    have hinv_slice : ContinuousOn (fun z : ℂ ↦ ((1 - (t : ℂ) * z) ^ 2)⁻¹)
        (ball (0 : ℂ) 1) := by
      refine ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousOn.inv₀
        fun z hz h0 ↦ ?_
      change (1 - (t : ℂ) * z) ^ 2 = 0 at h0
      have hnorm := congrArg norm (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)).symm
      rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1] at hnorm
      have hlt : t * ‖z‖ < 1 := by
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
          _ = ‖z‖ := one_mul _
          _ < 1 := mem_ball_zero_iff.mp hz
      linarith
    have hrp := radialMean_rpow_le_const_mul hs0 (by positivity) hK₂_slice hinv_slice
      hr.1.le hr.2 hpt
    have hFR := hFR₂ ht ⟨hr.1.le, hr.2⟩
    calc (1 - r) ^ (1 - 1 / s) *
          (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) *
            ((C_log * ‖f‖ * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q)) *
              (C₂ * (1 - t * r) ^ (-(2 - 1 / s)))) :=
          mul_le_mul_of_nonneg_left (hrp.trans (mul_le_mul_of_nonneg_left hFR (by positivity)))
            (Real.rpow_nonneg h1r_pos.le _)
      _ = (C_log * C₂ * ‖f‖) * W t := by
          dsimp [W]
          rw [div_eq_mul_inv, Real.rpow_neg h1tr_pos.le]; ring
  have hint₁ : (1 - r) ^ (1 - 1 / s) *
      (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) ≤
      ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ := by
    calc (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) * ∫ t in Ico (0 : ℝ) 1,
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ∂μ :=
          mul_le_mul_of_nonneg_left hmink₁ (Real.rpow_nonneg h1r_pos.le _)
      _ = ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ∂μ := by
          rw [← integral_const_mul]
      _ ≤ ∫ t in Ico (0 : ℝ) 1, ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * W t ∂μ :=
          setIntegral_mono_on
            ((integrableOn_radialMean_rpow_of_continuousOn hs0 hr.1.le
              (hK₁_prod r ⟨hr.1.le, hr.2⟩)).const_mul _)
            (hW_int.const_mul _) measurableSet_Ico hslice_pt₁
      _ = ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ :=
          integral_const_mul _ _
  have hint₂ : (1 - r) ^ (1 - 1 / s) *
      (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s) ≤
      (C_log * C₂ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ := by
    calc (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) * ∫ t in Ico (0 : ℝ) 1,
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ∂μ :=
          mul_le_mul_of_nonneg_left hmink₂ (Real.rpow_nonneg h1r_pos.le _)
      _ = ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ∂μ := by
          rw [← integral_const_mul]
      _ ≤ ∫ t in Ico (0 : ℝ) 1, (C_log * C₂ * ‖f‖) * W t ∂μ :=
          setIntegral_mono_on
            ((integrableOn_radialMean_rpow_of_continuousOn hs0 hr.1.le
              (hK₂_prod r ⟨hr.1.le, hr.2⟩)).const_mul _)
            (hW_int.const_mul _) measurableSet_Ico hslice_pt₂
      _ = (C_log * C₂ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ :=
          integral_const_mul _ _
  rw [hcongr_mean]
  calc (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (fun z ↦ G₁ z + G₂ z) r) ^ (1 / s)
      ≤ (1 - r) ^ (1 - 1 / s) *
          ((Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) +
            (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s)) :=
        mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg h1r_pos.le _)
    _ = (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) +
          (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s) := by ring
    _ ≤ ((p - 1) ^ (1 / p) * C₁ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ +
          (C_log * C₂ * ‖f‖) * ∫ t in Ico (0 : ℝ) 1, W t ∂μ := add_le_add hint₁ hint₂
    _ = ((p - 1) ^ (1 / p) * C₁ + C_log * C₂) * ‖f‖ * ∫ t in Ico (0 : ℝ) 1, W t ∂μ := by ring

/-- Weighted radial $L^s$ derivative estimate on compact subdiscs `Metric.closedBall (0 : ℂ) δ`
for holomorphic functions satisfying uniform `ε`-bounds on `f` and `deriv f`. -/
theorem radialWeight_deriv_cesaroLikeOp_le_of_closedBall {s δ : ℝ} (hs : 1 < s)
    (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖f w‖ ≤ ε) →
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv f w‖ ≤ ε) →
      ∀ {r : ℝ}, r ∈ Ioc (0 : ℝ) δ →
      (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r) ^ (1 / s) ≤
        C * ε * (μ.real (Ico (0 : ℝ) 1) +
          ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨C₁, hC₁, hFR₁⟩ := forelliRudin_radialMean_inv_one_sub hs
  obtain ⟨C₂, hC₂, hFR₂⟩ := forelliRudin_radialMean_inv_one_sub_sq hs
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun {μ} _ f hf {ε} hε hf_bd hdf_bd {r} hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_lt hδ1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hs_exp_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  let K₁ : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) * deriv f ((p.1 : ℂ) * p.2)) / (1 - (p.1 : ℂ) * p.2)
  let K₂ : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) * f ((p.1 : ℂ) * p.2)) / (1 - (p.1 : ℂ) * p.2) ^ 2
  let G₁ : ℂ → ℂ := fun z ↦ ∫ t in Ico (0 : ℝ) 1, K₁ (t, z) ∂μ
  let G₂ : ℂ → ℂ := fun z ↦ ∫ t in Ico (0 : ℝ) 1, K₂ (t, z) ∂μ
  have hK₁_prod : ∀ ρ ∈ Ico (0 : ℝ) 1,
      ContinuousOn K₁ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ) := fun ρ hρ ↦ by
    simpa [K₁, pow_one] using continuousOn_cesaroKernel_prod
      (hf.deriv isOpen_ball).continuousOn (k := 1) hρ.1 hρ.2
  have hK₂_prod : ∀ ρ ∈ Ico (0 : ℝ) 1,
      ContinuousOn K₂ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ) := fun ρ hρ ↦
    continuousOn_cesaroKernel_prod hf.continuousOn (k := 2) hρ.1 hρ.2
  have hG₁_cont : ContinuousOn G₁ (ball (0 : ℂ) 1) :=
    continuousOn_setIntegral_Ico_of_continuousOn_prod hK₁_prod
  have hG₂_cont : ContinuousOn G₂ (ball (0 : ℂ) 1) :=
    continuousOn_setIntegral_Ico_of_continuousOn_prod hK₂_prod
  have hcongr_mean : Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r =
      Complex.DiskHardySpace.radialMean s (fun z ↦ G₁ z + G₂ z) r :=
    Complex.radialMean_congr_ball s
      (fun z hz ↦ Complex.deriv_cesaroLikeOp_eq_integral hf hz) ⟨hr0, hr1⟩
  have hadd := radialMean_rpow_add_le hs.le hG₁_cont hG₂_cont hr0.le hr1
  have hmink₁ := Complex.radialMean_integral_le_integral_radialMean (μ := μ) hs.le hr0.le hr1
    (hK₁_prod r ⟨hr0.le, hr1⟩)
  have hmink₂ := Complex.radialMean_integral_le_integral_radialMean (μ := μ) hs.le hr0.le hr1
    (hK₂_prod r ⟨hr0.le, hr1⟩)
  have htz_closed : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ : ℝ,
      (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ closedBall (0 : ℂ) δ := by
    intro t ht θ
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1,
      Complex.norm_of_nonneg hr0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (mul_le_of_le_one_left hr0.le ht.2.le).trans hr.2
  have hint₁ : (1 - r) ^ (1 - 1 / s) *
      (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) ≤
      (max C₁ C₂ * ε) * μ.real (Ico (0 : ℝ) 1) := by
    have hpt_int : ∀ t ∈ Ico (0 : ℝ) 1,
        (1 - r) ^ (1 - 1 / s) *
          (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ≤
          C₁ * ε := fun t ht ↦ by
      have h1tr_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr0, hr1]
      have hpt : ∀ θ : ℝ, ‖K₁ (t, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          ε * ‖(1 - (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹‖ := fun θ ↦ by
        set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        dsimp [K₁]
        rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
        calc t * ‖deriv f ((t : ℂ) * z)‖ * ‖(1 - (t : ℂ) * z)⁻¹‖
            ≤ 1 * ε * ‖(1 - (t : ℂ) * z)⁻¹‖ := by
              gcongr
              · exact ht.2.le
              · exact hdf_bd _ (htz_closed t ht θ)
          _ = ε * ‖(1 - (t : ℂ) * z)⁻¹‖ := by rw [one_mul]
      have hK₁_slice : ContinuousOn (fun z : ℂ ↦ K₁ (t, z)) (ball (0 : ℂ) 1) := by
        simpa [K₁, pow_one] using continuousOn_cesaroKernel_slice
          (hf.deriv isOpen_ball).continuousOn (k := 1) ht
      have hinv_slice : ContinuousOn (fun z : ℂ ↦ (1 - (t : ℂ) * z)⁻¹) (ball (0 : ℂ) 1) := by
        refine (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀
          fun z hz h0 ↦ ?_
        change 1 - (t : ℂ) * z = 0 at h0
        have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
        rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1] at hnorm
        have hlt : t * ‖z‖ < 1 := by
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
            _ = ‖z‖ := one_mul _
            _ < 1 := mem_ball_zero_iff.mp hz
        linarith
      have hrp := radialMean_rpow_le_const_mul hs0 hε hK₁_slice hinv_slice hr0.le hr1 hpt
      have hFR := hFR₁ ht ⟨hr0.le, hr1⟩
      have hratio_le1 : (1 - r) ^ (1 - 1 / s) * (1 - t * r) ^ (-(1 - 1 / s)) ≤ 1 := by
        rw [Real.rpow_neg h1tr_pos.le, ← div_eq_mul_inv, div_le_one
          (Real.rpow_pos_of_pos h1tr_pos _)]
        exact Real.rpow_le_rpow h1r_pos.le
          (by nlinarith [ht.1, ht.2, hr0]) hs_exp_pos.le
      calc (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s)
          ≤ (1 - r) ^ (1 - 1 / s) * (ε * (C₁ * (1 - t * r) ^ (-(1 - 1 / s)))) :=
            mul_le_mul_of_nonneg_left (hrp.trans (mul_le_mul_of_nonneg_left hFR hε))
              (Real.rpow_nonneg h1r_pos.le _)
        _ = (C₁ * ε) * ((1 - r) ^ (1 - 1 / s) * (1 - t * r) ^ (-(1 - 1 / s))) := by ring
        _ ≤ (C₁ * ε) * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by positivity)
        _ = C₁ * ε := mul_one _
    calc (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) * ∫ t in Ico (0 : ℝ) 1,
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ∂μ :=
          mul_le_mul_of_nonneg_left hmink₁ (Real.rpow_nonneg h1r_pos.le _)
      _ = ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₁ (t, z)) r) ^ (1 / s) ∂μ := by
          rw [← integral_const_mul]
      _ ≤ ∫ _t in Ico (0 : ℝ) 1, (C₁ * ε) ∂μ :=
          setIntegral_mono_on
            ((integrableOn_radialMean_rpow_of_continuousOn hs0 hr0.le
              (hK₁_prod r ⟨hr0.le, hr1⟩)).const_mul _)
            (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ico hpt_int
      _ = (C₁ * ε) * μ.real (Ico (0 : ℝ) 1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (max C₁ C₂ * ε) * μ.real (Ico (0 : ℝ) 1) := by
          gcongr; exact le_max_left _ _
  let W₀ : ℝ → ℝ := fun t ↦ (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s)
  have hW₀_int : IntegrableOn W₀ (Ico (0 : ℝ) 1) μ := by
    have hcont : ContinuousOn W₀ (Icc (0 : ℝ) 1) := by
      refine continuousOn_const.div ?_ fun t ht ↦ ?_
      · exact ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
          fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2, hr0, hr1] : 0 < 1 - t * r).ne')
      · exact (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2, hr0, hr1] : 0 < 1 - t * r) _).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hint₂ : (1 - r) ^ (1 - 1 / s) *
      (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s) ≤
      (max C₁ C₂ * ε) * ∫ t in Ico (0 : ℝ) 1, W₀ t ∂μ := by
    have hpt_int : ∀ t ∈ Ico (0 : ℝ) 1,
        (1 - r) ^ (1 - 1 / s) *
          (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ≤
          (C₂ * ε) * W₀ t := fun t ht ↦ by
      have h1tr_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr0, hr1]
      have hpt : ∀ θ : ℝ, ‖K₂ (t, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          ε * ‖((1 - (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ 2)⁻¹‖ :=
        fun θ ↦ by
          set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          dsimp [K₂]
          rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
          calc t * ‖f ((t : ℂ) * z)‖ * ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖
              ≤ 1 * ε * ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖ := by
                gcongr
                · exact ht.2.le
                · exact hf_bd _ (htz_closed t ht θ)
            _ = ε * ‖((1 - (t : ℂ) * z) ^ 2)⁻¹‖ := by rw [one_mul]
      have hK₂_slice : ContinuousOn (fun z : ℂ ↦ K₂ (t, z)) (ball (0 : ℂ) 1) :=
        continuousOn_cesaroKernel_slice hf.continuousOn (k := 2) ht
      have hinv_slice : ContinuousOn (fun z : ℂ ↦ ((1 - (t : ℂ) * z) ^ 2)⁻¹)
          (ball (0 : ℂ) 1) := by
        refine ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousOn.inv₀
          fun z hz h0 ↦ ?_
        change (1 - (t : ℂ) * z) ^ 2 = 0 at h0
        have hnorm := congrArg norm (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)).symm
        rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1] at hnorm
        have hlt : t * ‖z‖ < 1 := by
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
            _ = ‖z‖ := one_mul _
            _ < 1 := mem_ball_zero_iff.mp hz
        linarith
      have hrp := radialMean_rpow_le_const_mul hs0 hε hK₂_slice hinv_slice hr0.le hr1 hpt
      have hFR := hFR₂ ht ⟨hr0.le, hr1⟩
      calc (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s)
          ≤ (1 - r) ^ (1 - 1 / s) * (ε * (C₂ * (1 - t * r) ^ (-(2 - 1 / s)))) :=
            mul_le_mul_of_nonneg_left (hrp.trans (mul_le_mul_of_nonneg_left hFR hε))
              (Real.rpow_nonneg h1r_pos.le _)
        _ = (C₂ * ε) * W₀ t := by
            dsimp [W₀]; rw [div_eq_mul_inv, Real.rpow_neg h1tr_pos.le]; ring
    calc (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s)
        ≤ (1 - r) ^ (1 - 1 / s) * ∫ t in Ico (0 : ℝ) 1,
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ∂μ :=
          mul_le_mul_of_nonneg_left hmink₂ (Real.rpow_nonneg h1r_pos.le _)
      _ = ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s (fun z ↦ K₂ (t, z)) r) ^ (1 / s) ∂μ := by
          rw [← integral_const_mul]
      _ ≤ ∫ t in Ico (0 : ℝ) 1, (C₂ * ε) * W₀ t ∂μ :=
          setIntegral_mono_on
            ((integrableOn_radialMean_rpow_of_continuousOn hs0 hr0.le
              (hK₂_prod r ⟨hr0.le, hr1⟩)).const_mul _)
            (hW₀_int.const_mul _) measurableSet_Ico hpt_int
      _ = (C₂ * ε) * ∫ t in Ico (0 : ℝ) 1, W₀ t ∂μ := integral_const_mul _ _
      _ ≤ (max C₁ C₂ * ε) * ∫ t in Ico (0 : ℝ) 1, W₀ t ∂μ := by
          gcongr
          · exact setIntegral_nonneg measurableSet_Ico fun t ht ↦
              div_nonneg (Real.rpow_nonneg h1r_pos.le _)
                (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hr0, hr1]) _)
          · exact le_max_right _ _
  rw [hcongr_mean]
  calc (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (fun z ↦ G₁ z + G₂ z) r) ^ (1 / s)
      ≤ (1 - r) ^ (1 - 1 / s) *
          ((Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) +
            (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s)) :=
        mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg h1r_pos.le _)
    _ = (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₁ r) ^ (1 / s) +
          (1 - r) ^ (1 - 1 / s) * (Complex.DiskHardySpace.radialMean s G₂ r) ^ (1 / s) := by ring
    _ ≤ (max C₁ C₂ * ε) * μ.real (Ico (0 : ℝ) 1) +
          (max C₁ C₂ * ε) * ∫ t in Ico (0 : ℝ) 1, W₀ t ∂μ := add_le_add hint₁ hint₂
    _ = max C₁ C₂ * ε * (μ.real (Ico (0 : ℝ) 1) + ∫ t in Ico (0 : ℝ) 1, W₀ t ∂μ) := by ring

end RadialDerivativeEstimates

end Papers.arxiv_2305_02717
