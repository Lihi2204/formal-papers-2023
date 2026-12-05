module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03149.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Displacement Divergence, Uniform Subluminality, and Proper-Time Worldline Lift

Formalizes Section 4.1 and
the coordinate-to-proper-time `C^1` and `C^∞` worldline lift for Section 3.1 of Frolov, Leigh,
and Tahvildar-Zadeh (arXiv:2307.03149), under standard Lean axioms.

## Source correspondence
* `FLTZ_joint_evol_final.tex`: Section 4.1 and Section 3.1.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Displacement Divergence on `IsJointIntegralSolution` -/

private lemma integral_sqrt_mul_sqrt_le {f g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hf : ContinuousOn f (Icc 0 x₀)) (hg : ContinuousOn g (Icc 0 x₀))
    (hf_nn : ∀ t ∈ Icc 0 x₀, 0 ≤ f t) (hg_nn : ∀ t ∈ Icc 0 x₀, 0 ≤ g t) :
    ∫ t in (0 : ℝ)..x₀, Real.sqrt (f t) * Real.sqrt (g t) ≤
      Real.sqrt (∫ t in (0 : ℝ)..x₀, f t) * Real.sqrt (∫ t in (0 : ℝ)..x₀, g t) := by
  set A := ∫ t in (0 : ℝ)..x₀, f t; set B := ∫ t in (0 : ℝ)..x₀, g t
  set I := ∫ t in (0 : ℝ)..x₀, Real.sqrt (f t) * Real.sqrt (g t)
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hx₀ hf_nn
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hx₀ fun _ _ ↦ by positivity
  let fi := hf.intervalIntegrable_of_Icc (μ := volume) hx₀
  let gi := hg.intervalIntegrable_of_Icc (μ := volume) hx₀
  have hfg : IntervalIntegrable (fun t ↦ Real.sqrt (f t) * Real.sqrt (g t)) volume 0 x₀ :=
    ((Real.continuous_sqrt.comp_continuousOn hf).mul
      (Real.continuous_sqrt.comp_continuousOn hg)).intervalIntegrable_of_Icc (μ := volume) hx₀
  have hq (s : ℝ) : 2 * s * I ≤ s ^ 2 * A + B := by
    simpa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (fi.const_mul _) gi,
      mul_assoc] using intervalIntegral.integral_mono_on hx₀ (hfg.const_mul (2 * s))
      ((fi.const_mul (s ^ 2)).add gi) fun t ht ↦ by
        nlinarith [two_mul_le_add_sq (s * Real.sqrt (f t)) (Real.sqrt (g t)),
          mul_pow s (Real.sqrt (f t)) 2, Real.sq_sqrt (hf_nn t ht), Real.sq_sqrt (hg_nn t ht)]
  by_contra! hlt; have hI_pos : 0 < I := lt_of_le_of_lt (by positivity) hlt
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have h := hq ((B + 1) / (2 * I))
    rw [show 2 * ((B + 1) / (2 * I)) * I = B + 1 by field_simp [hI_pos.ne'], ← hA0] at h; linarith
  · have := mul_le_mul_of_nonneg_right (hq (I / A)) hA; have := hA_pos.ne'
    have hs := Real.sqrt_le_sqrt (by linarith [show I ^ 2 =
      2 * (I / A) * I * A - (I / A) ^ 2 * A * A by field_simp; ring] : I ^ 2 ≤ A * B)
    rw [Real.sqrt_sq hI, Real.sqrt_mul hA] at hs; linarith

private lemma suppBound {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → f x = 0 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact ⟨max r 0 + 1, by positivity, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have : |x| ≤ r := by simpa [Real.dist_eq] using mem_closedBall.mp (hr hm)
    linarith [le_max_left r 0]⟩

private lemma subSqPos {v θ : ℝ} (hθ1 : θ < 1) (hv : |v| ≤ θ) :
    0 < 1 - θ ^ 2 ∧ 0 < 1 - v ^ 2 ∧ Real.sqrt (1 - θ ^ 2) ≤ Real.sqrt (1 - v ^ 2) := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hv; have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  have hsq := sq_le_sq' (by linarith [abs_nonneg v]) hv; rw [sq_abs] at hsq
  exact ⟨h1θ, by linarith, Real.sqrt_le_sqrt (by linarith)⟩

section SolutionStanding
variable {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
  (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
  (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
  (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
    (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
  (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W)
include ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol

private lemma mPos {t : ℝ} (ht : 0 ≤ t) : 0 < coordMass m_bare a V₀ V₁ t (Q t) (W t) :=
  (scaledMassLowerBound_pos ha hsmall).trans_le
    (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht).2.2.2

private lemma qDv (t : ℝ) (ht : 0 ≤ t) : derivWithin Q (Ici 0) t =
    p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2) :=
  (hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht).1.derivWithin (uniqueDiffOn_Ici _ _ ht)

private lemma qDeriv (t : ℝ) (ht : 0 < t) : deriv Q t = derivWithin Q (Ici 0) t :=
  ((hsol.hasDerivAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht).1.deriv).trans
    (qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht.le).symm

private lemma qDvCont : ContinuousOn (derivWithin Q (Ici 0)) (Ici 0) := by
  obtain ⟨hQ, hp, hW, _⟩ := (isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol
  have hpq : ContinuousOn (fun t ↦ (t, Q t)) (Ici 0) := continuousOn_id.prodMk hQ
  have hm : ContinuousOn (fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t)) (Ici 0) :=
    (((continuousOn_const.sub (continuousOn_const.mul ((exists_lipschitzWith_statWave
      a).choose_spec.continuous.comp_continuousOn hpq))).sub (continuousOn_const.mul
      ((contDiff_freeWave (contDiff_zero.mpr hV₀.continuous)
      (contDiff_zero.mpr hV₁)).continuous.comp_continuousOn hpq))).sub
      (continuousOn_const.mul hW)).congr fun t _ ↦ coordMass_def m_bare a V₀ V₁ t (Q t) (W t)
  exact (hp.div (Real.continuous_sqrt.comp_continuousOn ((hm.pow 2).add (hp.pow 2))) fun t ht ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (mPos ha hV₀ hsupp₀ hV₁ hsupp₁
      hsmall hsol ht)) (sq_nonneg _))).ne').congr (qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol)

private lemma qSubInt (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t ↦ 1 - |derivWithin Q (Ici 0) t|) volume u v :=
  (((continuousOn_const (c := (1 : ℝ))).sub (qDvCont ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol).abs
    ).mono ((Icc_subset_Icc_left hu).trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc
    (μ := volume) huv

/-- Cauchy–Schwarz bound for the retarded source potential along a joint integral solution:
`|a * W x₀| ≤ (a² / 2) * √(∫₀^{x₀} (1 - |v(t)|) dt) * √(2 * x₀)` for all `x₀ ≥ 0`. -/
theorem abs_mul_source_le_sqrt_displacement {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : |a * W x₀| ≤ (a ^ 2 / 2) *
    Real.sqrt (∫ t in (0 : ℝ)..x₀, (1 - |derivWithin Q (Set.Ici 0) t|)) * Real.sqrt (2 * x₀) := by
  let hvc := qDvCont ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  have hf_nn : ∀ t ∈ Icc 0 x₀, 0 ≤ 1 - |derivWithin Q (Ici 0) t| :=
    fun _ h ↦ sub_nonneg.mpr (hsol.abs_derivWithin_lt_one ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall h.1).le
  have haW : a * W x₀ = (a ^ 2 / 2) * ∫ t in (0 : ℝ)..x₀,
      Real.sqrt (1 - |derivWithin Q (Ici 0) t|) * Real.sqrt (1 + |derivWithin Q (Ici 0) t|) := by
    rw [((isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol).2.2.2 x₀ hx₀ |>.2.2,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hx₀] at ht
    set m := coordMass m_bare a V₀ V₁ t (Q t) (W t)
    rw [show a * ((a / 2) * (m / Real.sqrt (m ^ 2 + p t ^ 2))) = (a ^ 2 / 2) *
        (m / Real.sqrt (m ^ 2 + p t ^ 2)) by ring, div_sqrt_sq_add_sq_eq_sqrt_one_sub
      (mPos ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol ht.1) (p t), ← qDv ha hV₀ hsupp₀ hV₁ hsupp₁
      hsmall hsol t ht.1, ← sq_abs (derivWithin Q _ t), show 1 - |derivWithin Q (Ici 0) t| ^ 2 =
        (1 - |derivWithin Q (Ici 0) t|) * (1 + |derivWithin Q (Ici 0) t|) by ring,
      Real.sqrt_mul (hf_nn t ht)]
  have hg_c : ContinuousOn (fun t ↦ 1 + |derivWithin Q (Ici 0) t|) (Icc 0 x₀) :=
    ((continuousOn_const (c := (1 : ℝ))).add hvc.abs).mono Icc_subset_Ici_self
  have hB_le : ∫ t in (0 : ℝ)..x₀, (1 + |derivWithin Q (Ici 0) t|) ≤ 2 * x₀ := by
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hx₀ (hg_c.intervalIntegrable_of_Icc (μ := volume) hx₀)
        (intervalIntegrable_const (c := (2 : ℝ))) fun t ht ↦ by linarith [hf_nn t ht]
  rw [haW, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2),
    abs_of_nonneg (intervalIntegral.integral_nonneg hx₀ fun _ _ ↦ by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((integral_sqrt_mul_sqrt_le hx₀ (((continuousOn_const
    (c := (1 : ℝ))).sub hvc.abs).mono Icc_subset_Ici_self) hg_c hf_nn fun _ _ ↦ by positivity
    ).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg _)))
    (by positivity)

private lemma qDispUnb (D : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ D < ∫ t in (0 : ℝ)..T, (1 - |derivWithin Q (Ici 0) t|) := by
  by_contra! hD; have hD_nn : 0 ≤ D := by simpa using hD 0 le_rfl
  let qi := qSubInt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol; set T₀ : ℝ := max 1 (8 * D)
  have hm_V := scaledMassLowerBound_pos ha hsmall; have hT₀ : 0 < T₀ := by positivity
  set K := momentumLipBound a V₀ V₁; set R_den := Real.sqrt ((a ^ 2 / 4) ^ 2 + K ^ 2)
  set c : ℝ := 1 - K / R_den; have hK_nn : 0 ≤ K := momentumLipBound_nonneg a V₀ V₁
  have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr (by
    nth_rw 1 [← Real.sqrt_sq hK_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linarith [sq_pos_of_pos (by positivity : 0 < a ^ 2 / 4)])))
  have hv_bd (t : ℝ) (ht : T₀ ≤ t) : |derivWithin Q (Ici 0) t| ≤ K / R_den := by
    have ht0 : 0 ≤ t := hT₀.le.trans ht; set m_t := coordMass m_bare a V₀ V₁ t (Q t) (W t)
    have hm_t_pos := mPos ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol ht0
    have hm_lin : (a ^ 2 / 4) * t ≤ m_t := by
      have hW_D : a * W t ≤ (a ^ 2 / 2) * Real.sqrt D * Real.sqrt (2 * t) := (le_abs_self _).trans
        <| (abs_mul_source_le_sqrt_displacement ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol ht0).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hD t ht0))
            (by positivity)) (Real.sqrt_nonneg _))
      have hrad := Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
        Real.sq_sqrt hD_nn, Real.sq_sqrt (by positivity)]; nlinarith [le_max_right (1 : ℝ) (8 * D)]
        : (2 * Real.sqrt D * Real.sqrt (2 * t)) ^ 2 ≤ t ^ 2)
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq ht0] at hrad
      have hV_bd := (le_abs_self (a * freeWave V₀ V₁ (t, Q t))).trans <| (abs_mul a _).le.trans <|
        mul_le_mul_of_nonneg_left (abs_freeWave_le_lpNorm hV₀.continuous hsupp₀ hV₁ hsupp₁
          (t, Q t)) (abs_nonneg a)
      have hcm := (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht0).2.2.1
      rw [scaledMassLowerBound_def] at hm_V
      nlinarith [mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ a ^ 2 / 4)]
    have hp_t : |p t| ≤ K * t := by
      simpa [hsol.zero_eval.2.1, sub_zero, abs_of_nonneg ht0, K] using
        (hsol.lipschitz_bounds hV₀ hsupp₀ hV₁ hsupp₁ ht0 le_rfl).2.1
    have hp2 := sq_abs (p t) ▸ sq_le_sq' (by linarith [abs_nonneg (p t)]) hp_t
    have h1 := mul_le_mul hp2 (sq_le_sq' (by linarith [hm_lin,
      (by positivity : 0 ≤ a ^ 2 / 4 * t)]) hm_lin) (sq_nonneg _) (sq_nonneg _)
    have h2 : p t ^ 2 * (a ^ 2 / 4) ^ 2 ≤ K ^ 2 * m_t ^ 2 :=
      (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (hT₀.trans_le ht))).mp (by linarith)
    have hv_sq : (p t / Real.sqrt (m_t ^ 2 + p t ^ 2)) ^ 2 ≤ (K / R_den) ^ 2 := by
      have hR_pos : 0 < R_den := Real.sqrt_pos.mpr (by positivity)
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht0, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hv_sq).trans_eq (Real.sqrt_sq (by positivity))
  set T₁ : ℝ := T₀ + (D + 1) / c
  have hT₀₁ : T₀ ≤ T₁ := by linarith [div_pos (by linarith : 0 < D + 1) hc_pos]
  have hm := intervalIntegral.integral_mono_on hT₀₁ (intervalIntegrable_const (c := c))
    (qi T₀ T₁ hT₀.le hT₀₁) fun t ht ↦ by linarith [hv_bd t ht.1]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (T₁ - T₀) * c = D + 1 by dsimp [T₁]; field_simp [hc_pos.ne']; ring] at hm
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T₀, (1 - |derivWithin Q (Ici 0) t|) :=
    intervalIntegral.integral_nonneg hT₀.le fun _ ht ↦
      sub_nonneg.mpr (hsol.abs_derivWithin_lt_one ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht.1).le
  linarith [intervalIntegral.integral_add_adjacent_intervals (qi 0 T₀ le_rfl hT₀.le)
    (qi T₀ T₁ hT₀.le hT₀₁), hD T₁ (hT₀.le.trans hT₀₁)]

/-- Divergence of `∫₀^T (1 - |derivWithin Q [0, ∞) t|) dt → ∞` as `T → ∞`. -/
theorem tendsto_integral_one_sub_abs_derivWithin_atTop :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, (1 - |derivWithin Q (Set.Ici 0) t|)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨T₀, hT₀, _⟩ := qDispUnb ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol M
    refine ⟨T₀, fun T hT ↦ ?_⟩
    have h2 : 0 ≤ ∫ t in T₀..T, (1 - |derivWithin Q (Ici 0) t|) :=
      intervalIntegral.integral_nonneg hT fun _ ht ↦ sub_nonneg.mpr
        (hsol.abs_derivWithin_lt_one ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall (hT₀.trans ht.1)).le
    linarith [intervalIntegral.integral_add_adjacent_intervals (qSubInt ha hV₀ hsupp₀ hV₁ hsupp₁
      hsmall hsol 0 T₀ le_rfl hT₀) (qSubInt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol T₀ T hT₀ hT)]

/-- Non-integrability of `1 - |derivWithin Q [0, ∞) t|` on `[0, ∞)` along a joint integral
solution. -/
theorem not_integrableOn_one_sub_abs_derivWithin : ¬ MeasureTheory.IntegrableOn
    (fun t ↦ 1 - |derivWithin Q (Set.Ici 0) t|) (Set.Ici 0) MeasureTheory.volume := fun hint ↦ by
  set D := ∫ t in Ici (0 : ℝ), (1 - |derivWithin Q (Ici 0) t|)
  obtain ⟨T, hT, _⟩ := qDispUnb ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol D
  linarith [show ∫ t in (0 : ℝ)..T, (1 - |derivWithin Q (Ici 0) t|) ≤ D by
    rw [intervalIntegral.integral_of_le hT]; exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ sub_nonneg.mpr
        (hsol.abs_derivWithin_lt_one ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht).le)
      (Eventually.of_forall fun _ h ↦ h.1.le)]

/-- Divergence of `∫₀^T (1 - |deriv Q t|) dt → ∞` as `T → ∞`. -/
theorem tendsto_integral_one_sub_abs_deriv_atTop :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, (1 - |deriv Q t|)) atTop atTop :=
  (tendsto_integral_one_sub_abs_derivWithin_atTop ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          rw [qDeriv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht.1])

/-- Non-integrability of `1 - |deriv Q t|` on `[0, ∞)` along any joint integral solution. -/
theorem not_integrableOn_one_sub_abs_deriv :
    ¬ MeasureTheory.IntegrableOn (fun t ↦ 1 - |deriv Q t|) (Set.Ici 0) MeasureTheory.volume :=
  fun hint ↦ not_integrableOn_one_sub_abs_derivWithin ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
    (((hint.mono_set Ioi_subset_Ici_self).congr_fun (fun t ht ↦ by
      rw [qDeriv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht])
      measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm)

/-- Non-integrability of `1 - |deriv Q t|` on `(0, ∞)` along any joint integral solution. -/
theorem not_integrableOn_one_sub_abs_deriv_Ioi :
    ¬ MeasureTheory.IntegrableOn (fun t ↦ 1 - |deriv Q t|) (Set.Ioi 0) MeasureTheory.volume :=
  fun h ↦ not_integrableOn_one_sub_abs_deriv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
    (h.congr_set_ae Ioi_ae_eq_Ici.symm)

/-! ### 2. Characteristic Escape, Finite-Time Radiation Vanishing, and Uniform Subluminality -/

/-- Along any joint integral solution, both light-cone characteristics diverge:
`Q t + t → +∞` and `Q t - t → -∞` as `t → +∞`. -/
theorem tendsto_char_escape_of_jointIntegralSolution :
    Tendsto (fun t ↦ Q t + t) atTop atTop ∧ Tendsto (fun t ↦ Q t - t) atTop atBot := by
  have htend :=
    tendsto_integral_one_sub_abs_derivWithin_atTop ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  have hmono_bd (sgn : ℝ) (hsgn : |sgn| ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
      ∫ s in (0 : ℝ)..t, (1 - |derivWithin Q (Ici 0) s|) ≤ t + sgn * Q t := by
    have hv := ((qDvCont ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht
    have hm := intervalIntegral.integral_mono_on ht
      (qSubInt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol 0 t le_rfl ht)
      ((intervalIntegrable_const (c := (1 : ℝ))).add (hv.const_mul sgn)) fun s _ ↦ by
        have hna := neg_abs_le (sgn * derivWithin Q (Ici 0) s); rw [abs_mul] at hna
        nlinarith [mul_le_mul_of_nonneg_right hsgn (abs_nonneg (derivWithin Q (Ici 0) s))]
    rwa [intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
      (hv.const_mul sgn), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      sub_zero, smul_eq_mul, mul_one, ← (((isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp
        hsol |>.2.2.2 t ht).1.trans <| intervalIntegral.integral_congr fun s hs ↦
          (qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol s (uIcc_of_le ht ▸ hs).1).symm)] at hm
  have ht_sub : Tendsto (fun t ↦ t - Q t) atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by linarith [hmono_bd (-1) (by norm_num) t ht])
    htend
  exact ⟨tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      linarith [hmono_bd 1 (by norm_num) t ht]) htend,
    by simpa only [neg_sub] using tendsto_neg_atBot_iff.mpr ht_sub⟩

/-- Finite-time vanishing of the free radiation derivatives and total time derivative along the
worldline of any joint integral solution. -/
theorem exists_time_radiation_deriv_zero_of_jointIntegralSolution :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      partialSpace (freeWave V₀ V₁) (t, Q t) = 0 ∧
      partialTime (freeWave V₀ V₁) (t, Q t) = 0 ∧
      deriv (fun s ↦ freeWave V₀ V₁ (s, Q s)) t = 0 := by
  obtain ⟨R₀, _, hR₀⟩ := suppBound hsupp₀; obtain ⟨R₁, hR₁, hR₁_van⟩ := suppBound hsupp₁
  obtain ⟨R₀', _, hR₀'⟩ := suppBound (hasCompactSupport_deriv hsupp₀)
  set R : ℝ := max R₀ (max R₀' R₁)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁ (le_max_of_le_right (le_max_right _ _))
  obtain ⟨hp, hm⟩ := tendsto_char_escape_of_jointIntegralSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hp (Ioi_mem_atTop R))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hm (Iio_mem_atBot (-R)))
  set T₀ : ℝ := max 1 (max T₁ T₂)
  have hvan {f : ℝ → ℝ} {Rf : ℝ} (hRf : Rf ≤ R) (hf : ∀ x, Rf ≤ |x| → f x = 0) (s : ℝ)
      (hs : T₀ ≤ s) : R < Q s + s ∧ Q s - s < -R ∧ f (Q s + s) = 0 ∧ f (Q s - s) = 0 := by
    have h1 : R < Q s + s := hT₁ s ((le_max_of_le_right (le_max_left _ _)).trans hs)
    have h2 : Q s - s < -R := hT₂ s ((le_max_of_le_right (le_max_right _ _)).trans hs)
    exact ⟨h1, h2, hf _ (hRf.trans (by rw [abs_of_pos (hR_pos.trans h1)]; exact h1.le)),
      hf _ (hRf.trans (by rw [abs_of_neg (by linarith)]; linarith))⟩
  have hconst (s : ℝ) (hs : T₀ ≤ s) :
      freeWave V₀ V₁ (s, Q s) = (1 / 2) * ∫ r in (-R)..R, V₁ r := by
    obtain ⟨h1, h2, h0p, h0m⟩ := hvan (le_max_left _ _) hR₀ s hs
    have hi := fun x y ↦ hV₁.intervalIntegrable (μ := volume) x y
    have hzero (u v : ℝ) (huv : u ≤ v) (hr : ∀ r ∈ Icc u v, R ≤ |r|) : ∫ r in u..v, V₁ r = 0 :=
      (intervalIntegral.integral_congr fun r h ↦ hR₁_van r ((le_max_of_le_right (le_max_right
        _ _)).trans (hr r (uIcc_of_le huv ▸ h)))).trans intervalIntegral.integral_zero
    rw [freeWave_def, h0p, h0m, add_zero, mul_zero, zero_add]; congr 1
    linarith [hzero _ _ h2.le fun r hr ↦ by rw [abs_of_neg (by linarith [hr.2])]; linarith [hr.2],
      hzero _ _ h1.le fun r hr ↦ by rw [abs_of_pos (hR_pos.trans_le hr.1)]; linarith [hr.1],
      intervalIntegral.integral_add_adjacent_intervals (hi (Q s - s) (-R)) (hi (-R) R),
      intervalIntegral.integral_add_adjacent_intervals
        ((hi (Q s - s) (-R)).trans (hi (-R) R)) (hi R (Q s + s))]
  refine ⟨T₀ + 1, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨_, _, hd0p, hd0m⟩ := hvan (le_max_of_le_right (le_max_left _ _)) hR₀' t (by linarith)
  obtain ⟨_, _, h1p, h1m⟩ := hvan (le_max_of_le_right (le_max_right _ _)) hR₁_van t (by linarith)
  have hev : (fun s ↦ freeWave V₀ V₁ (s, Q s)) =ᶠ[𝓝 t] fun _ ↦ (1 / 2) * ∫ r in (-R)..R, V₁ r :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : T₀ < t)) fun s hs ↦ hconst s hs.le
  have hdp := hV₀.differentiable one_ne_zero
  exact ⟨by rw [partialSpace_freeWave hdp hV₁ (t, Q t), hd0p, hd0m, h1p, h1m]; norm_num,
    by rw [partialTime_freeWave hdp hV₁ (t, Q t), hd0p, hd0m, h1p, h1m]; norm_num,
    by rw [hev.deriv_eq, deriv_const]⟩

/-- Uniform subluminality `∃ θ ∈ [0, 1), ∀ t ≥ 0, |derivWithin Q [0, ∞) t| ≤ θ` along any joint
integral solution. -/
theorem exists_uniform_subluminal_of_jointIntegralSolution :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ t : ℝ, 0 ≤ t → |derivWithin Q (Set.Ici 0) t| ≤ θ := by
  obtain ⟨T, hT, hvan⟩ := exists_time_radiation_deriv_zero_of_jointIntegralSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  obtain ⟨_, hp_cont, _⟩ := (isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol
  let hda := fun (t : ℝ) (ht : 0 < t) ↦ hsol.hasDerivAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht
  set m_V := scaledMassLowerBound m_bare a V₀ V₁; have hm_V := scaledMassLowerBound_pos ha hsmall
  have hp2_anti : AntitoneOn (fun s ↦ p s ^ 2) (Ici T) :=
    antitoneOn_of_deriv_nonpos (convex_Ici T) ((hp_cont.mono (Ici_subset_Ici.mpr hT.le)).pow 2)
      (fun t ht ↦ ((hda t (hT.trans (by simpa [interior_Ici] using ht))).2.1.pow
        2).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have ht_ge : T ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hdp := (hda t (hT.trans_le ht_ge)).2.1; rw [(hvan t ht_ge).1, mul_zero, add_zero] at hdp
      have h := (hdp.fun_pow 2).deriv; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
      rw [show deriv (fun s ↦ p s ^ 2) t = -(a ^ 2 * p t ^ 2 /
          Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) by rw [h]; ring]
      exact neg_nonpos.mpr (by positivity)
  set θ_tail : ℝ := |p T| / Real.sqrt (m_V ^ 2 + |p T| ^ 2)
  have hθ_tail_lt : θ_tail < 1 := (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr (by
    nth_rw 1 [← Real.sqrt_sq (abs_nonneg (p T))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hm_V]))
  have htail_bd (t : ℝ) (ht : T ≤ t) : |derivWithin Q (Ici 0) t| ≤ θ_tail := by
    have ht0 : 0 ≤ t := hT.le.trans ht; set m_t := coordMass m_bare a V₀ V₁ t (Q t) (W t)
    have hm_t := (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht0).2.2.2
    have hm_t_pos : 0 < m_t := hm_V.trans_le hm_t
    have hsq : (p t / Real.sqrt (m_t ^ 2 + p t ^ 2)) ^ 2 ≤ θ_tail ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        sq_abs (p T), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul (hp2_anti self_mem_Ici ht ht)
        (sq_le_sq' (by linarith [hm_V, hm_t]) hm_t) (sq_nonneg _) (sq_nonneg _)]
    rw [qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht0, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hT.le⟩ : (Icc 0 T).Nonempty)
    ((qDvCont ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol).abs.mono Icc_subset_Ici_self)
  refine ⟨max |derivWithin Q (Ici 0) t₀| θ_tail, le_max_of_le_left (abs_nonneg _),
    max_lt (hsol.abs_derivWithin_lt_one ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall ht₀_mem.1) hθ_tail_lt,
    fun t ht ↦ (le_total t T).elim (fun h ↦ (ht₀_max ⟨ht, h⟩).trans (le_max_left _ _))
      fun h ↦ (htail_bd t h).trans (le_max_right _ _)⟩

end SolutionStanding

/-! ### 3. Proper-Time Reparameterization `worldlineOfCoord` and Smoothness Lift -/

/-- Coordinate-to-proper-time reparameterization
`τ(x⁰) = ∫₀^{x⁰} √(1 - (dQ / dx⁰(t))²) dt` for `x⁰ ≥ 0` and `x⁰` for `x⁰ ≤ 0`. -/
def properTimeMap (Q : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  if x₀ ≤ 0 then x₀ else ∫ t in (0 : ℝ)..x₀, Real.sqrt (1 - derivWithin Q (Set.Ici 0) t ^ 2)

/-- Definitional unfolding of `properTimeMap`. -/
theorem properTimeMap_def (Q : ℝ → ℝ) (x₀ : ℝ) :
    properTimeMap Q x₀ = if x₀ ≤ 0 then x₀ else
      ∫ t in (0 : ℝ)..x₀, Real.sqrt (1 - derivWithin Q (Set.Ici 0) t ^ 2) := by rfl

/-- Proper-time map vanishes at `x₀ = 0`. -/
@[simp] theorem properTimeMap_zero (Q : ℝ → ℝ) : properTimeMap Q 0 = 0 := by
  rw [properTimeMap_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

private lemma pMapNN (Q : ℝ → ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : properTimeMap Q x₀ =
    ∫ t in (0 : ℝ)..x₀, Real.sqrt (1 - derivWithin Q (Set.Ici 0) t ^ 2) := by
  rw [properTimeMap_def]; split_ifs with h
  · rw [le_antisymm h hx₀, intervalIntegral.integral_same]
  · rfl

/-- Proper-time-to-coordinate-time inverse `x⁰(τ)` of `properTimeMap Q`. -/
def coordTimeOfProper (Q : ℝ → ℝ) (τ : ℝ) : ℝ := by
  classical exact if τ ≤ 0 then τ else
    if h : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ properTimeMap Q x₀ = τ then Classical.choose h else 0

/-- Definitional unfolding of `coordTimeOfProper`. -/
theorem coordTimeOfProper_def (Q : ℝ → ℝ) (τ : ℝ) :
    coordTimeOfProper Q τ = by
      classical exact if τ ≤ 0 then τ else
        if h : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ properTimeMap Q x₀ = τ then Classical.choose h else 0 := by rfl

/-- Inverse proper-time map vanishes at `τ = 0`. -/
@[simp] theorem coordTimeOfProper_zero (Q : ℝ → ℝ) : coordTimeOfProper Q 0 = 0 := by
  rw [coordTimeOfProper_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- Proper-time worldline lift `z(τ) = (x⁰(τ), Q(x⁰(τ)))` for `τ > 0` and `(τ, 0)` for `τ ≤ 0`. -/
def worldlineOfCoord (Q : ℝ → ℝ) (τ : ℝ) : ℝ × ℝ :=
  if τ ≤ 0 then (τ, 0) else (coordTimeOfProper Q τ, Q (coordTimeOfProper Q τ))

/-- Definitional unfolding of `worldlineOfCoord`. -/
theorem worldlineOfCoord_def (Q : ℝ → ℝ) (τ : ℝ) :
    worldlineOfCoord Q τ =
      if τ ≤ 0 then (τ, 0) else (coordTimeOfProper Q τ, Q (coordTimeOfProper Q τ)) := by rfl

private lemma zNonpos (Q : ℝ → ℝ) {τ : ℝ} (hτ : τ ≤ 0) : worldlineOfCoord Q τ = (τ, 0) :=
  (worldlineOfCoord_def Q τ).trans (ite_eq_left_iff.mpr fun h ↦ absurd hτ h)

private lemma zPos (Q : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    worldlineOfCoord Q τ = (coordTimeOfProper Q τ, Q (coordTimeOfProper Q τ)) :=
  (worldlineOfCoord_def Q τ).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hτ.not_ge)

section SubluminalLift
variable {Q : ℝ → ℝ} {θ : ℝ} (hQ0 : Q 0 = 0) (hdQ0 : derivWithin Q (Set.Ici 0) 0 = 0)
  (hQ_cd : ContDiffOn ℝ 1 Q (Set.Ici 0)) (hθ1 : θ < 1)
  (hθ : ∀ t : ℝ, 0 ≤ t → |derivWithin Q (Set.Ici 0) t| ≤ θ)
include hQ_cd hθ1 hθ

private lemma sCd : DifferentiableOn ℝ Q (Ici 0) ∧ ContinuousOn (derivWithin Q (Ici 0)) (Ici 0) ∧
    0 < Real.sqrt (1 - θ ^ 2) ∧ ∀ t : ℝ, 0 ≤ t →
      Real.sqrt (1 - θ ^ 2) ≤ Real.sqrt (1 - derivWithin Q (Ici 0) t ^ 2) :=
  let ⟨hd, _, hv⟩ := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
    (by simpa using hQ_cd : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) Q (Ici 0))
  ⟨hd, contDiffOn_zero.mp hv, Real.sqrt_pos.mpr (subSqPos hθ1 (hθ 0 le_rfl)).1,
    fun t ht ↦ (subSqPos hθ1 (hθ t ht)).2.2⟩

private lemma pMapDv {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : HasDerivWithinAt (properTimeMap Q)
    (Real.sqrt (1 - derivWithin Q (Ici 0) x₀ ^ 2)) (Ici 0) x₀ := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - derivWithin Q (Ici 0) (max 0 t) ^ 2)
  have hg : Continuous g := Real.continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).sub
    (((sCd hQ_cd hθ1 hθ).2.1.comp_continuous (continuous_const.max continuous_id)
      fun _ ↦ le_max_left 0 _).pow 2))
  have heq : ∀ u ∈ Ici (0 : ℝ), properTimeMap Q u = ∫ t in (0 : ℝ)..u, g t := fun u hu ↦
    (pMapNN Q hu).trans (intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hu] at ht; simp only [g, max_eq_right ht.1])
  simpa only [g, max_eq_right hx₀] using
    (hg.integral_hasStrictDerivAt 0 x₀).hasDerivAt.hasDerivWithinAt.congr heq (heq x₀ hx₀)

private lemma pMapSub (x₁ x₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    Real.sqrt (1 - θ ^ 2) * (x₂ - x₁) ≤ properTimeMap Q x₂ - properTimeMap Q x₁ ∧
      properTimeMap Q x₂ - properTimeMap Q x₁ ≤ x₂ - x₁ := by
  obtain ⟨_, hv_cont, _, hrad⟩ := sCd hQ_cd hθ1 hθ
  have hc : ContinuousOn (fun t ↦ Real.sqrt (1 - derivWithin Q (Ici 0) t ^ 2)) (Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const (c := (1 : ℝ))).sub (hv_cont.pow 2))
  have hi2 := (hc.mono ((Icc_subset_Icc_left hx₁).trans
    Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hx₁₂
  rw [pMapNN Q hx₁, pMapNN Q (hx₁.trans hx₁₂)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hx₁) hi2
  have hlo := intervalIntegral.integral_mono_on hx₁₂ intervalIntegrable_const hi2
    fun t ht ↦ hrad t (hx₁.trans ht.1)
  have hhi := intervalIntegral.integral_mono_on hx₁₂ hi2 (intervalIntegrable_const (c := (1 : ℝ)))
    fun t _ ↦ Real.sqrt_le_iff.mpr ⟨zero_le_one,
      by linarith [sq_nonneg (derivWithin Q (Ici 0) t)]⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma pMapBij : BijOn (properTimeMap Q) (Ici 0) (Ici 0) := by
  have hc := (sCd hQ_cd hθ1 hθ).2.2.1; set c := Real.sqrt (1 - θ ^ 2)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h := (pMapSub hQ_cd hθ1 hθ 0 x le_rfl hx).1
    rw [properTimeMap_zero, sub_zero, sub_zero] at h; exact le_trans (mul_nonneg hc.le hx) h
  · rcases le_total x y with hle | hge
    · have h := (pMapSub hQ_cd hθ1 hθ x y hx hle).1; rw [hxy, sub_self] at h; nlinarith
    · have h := (pMapSub hQ_cd hθ1 hθ y x hy hge).1; rw [hxy, sub_self] at h; nlinarith
  · have htop : τ ≤ properTimeMap Q (τ / c) := by
      have h := (pMapSub hQ_cd hθ1 hθ 0 (τ / c) le_rfl (div_nonneg hτ hc.le)).1
      rwa [properTimeMap_zero, sub_zero, sub_zero, mul_div_cancel₀ _ hc.ne'] at h
    have hcont : ContinuousOn (properTimeMap Q) (Ici 0) :=
      fun x hx ↦ (pMapDv hQ_cd hθ1 hθ hx).continuousWithinAt
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc (div_nonneg hτ hc.le)
      (hcont.mono Icc_subset_Ici_self) ⟨by rw [properTimeMap_zero]; exact hτ, htop⟩
    exact ⟨x₀, hx₀.1, hx₀_eq⟩

private lemma ctSpec (τ : ℝ) (hτ : 0 ≤ τ) :
    0 ≤ coordTimeOfProper Q τ ∧ properTimeMap Q (coordTimeOfProper Q τ) = τ := by
  classical rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp [coordTimeOfProper_zero, properTimeMap_zero]
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := (pMapBij hQ_cd hθ1 hθ).surjOn hτ
    have hex : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ properTimeMap Q x₀ = τ := ⟨x₀, hx₀, hx₀_eq⟩
    simp only [coordTimeOfProper_def, hτ_pos.not_ge, ↓reduceIte, hex, ↓reduceDIte]
    exact Classical.choose_spec hex

private lemma ctInv {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : coordTimeOfProper Q (properTimeMap Q x₀) = x₀ :=
  (pMapBij hQ_cd hθ1 hθ).injOn (ctSpec hQ_cd hθ1 hθ _ ((pMapBij hQ_cd hθ1 hθ).mapsTo hx₀)).1 hx₀
    (ctSpec hQ_cd hθ1 hθ _ ((pMapBij hQ_cd hθ1 hθ).mapsTo hx₀)).2

private lemma ctCont : ContinuousOn (coordTimeOfProper Q) (Ici 0) := by
  have hc := (sCd hQ_cd hθ1 hθ).2.2.1; set c := Real.sqrt (1 - θ ^ 2)
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨c⁻¹, by positivity⟩)
    fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_).continuousOn
  wlog h12 : coordTimeOfProper Q τ₁ ≤ coordTimeOfProper Q τ₂ generalizing τ₁ τ₂
  · rw [dist_comm, dist_comm τ₁ τ₂]; exact this τ₂ hτ₂ τ₁ hτ₁ (le_of_not_ge h12)
  obtain ⟨hx₁, hx₁_eq⟩ := ctSpec hQ_cd hθ1 hθ τ₁ hτ₁
  obtain ⟨_, hx₂_eq⟩ := ctSpec hQ_cd hθ1 hθ τ₂ hτ₂
  have h := (pMapSub hQ_cd hθ1 hθ _ _ hx₁ h12).1; rw [hx₁_eq, hx₂_eq] at h
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (coordTimeOfProper Q τ₁), abs_sub_comm τ₁ τ₂,
    abs_of_nonneg (sub_nonneg.mpr h12),
    abs_of_nonneg (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h12)])]
  exact (le_inv_mul_iff₀ hc).mpr h

private lemma ctDv (τ : ℝ) (hτ : 0 ≤ τ) : HasDerivWithinAt (coordTimeOfProper Q)
    (Real.sqrt (1 - derivWithin Q (Ici 0) (coordTimeOfProper Q τ) ^ 2))⁻¹ (Ici 0) τ := by
  obtain ⟨_, _, hc, hrad⟩ := sCd hQ_cd hθ1 hθ; have hsp := ctSpec hQ_cd hθ1 hθ
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 _ (hc.trans_le (hrad _ (hsp τ hτ).1)).ne')
  have hf : HasFDerivWithinAt (properTimeMap Q) (e : ℝ →L[ℝ] ℝ)
      (Ici 0) (coordTimeOfProper Q τ) := by
    convert (pMapDv hQ_cd hθ1 hθ (hsp τ hτ).1).hasFDerivWithinAt using 1; ext; simp [e]
  have hg_tend : Tendsto (coordTimeOfProper Q) (𝓝[Ici 0] τ) (𝓝[Ici 0] (coordTimeOfProper Q τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((ctCont hQ_cd hθ1 hθ) τ hτ).tendsto,
      eventually_mem_nhdsWithin.mono fun s hs ↦ (hsp s hs).1⟩
  simpa [e] using (HasFDerivWithinAt.of_local_left_inverse hg_tend hf hτ
    (eventually_mem_nhdsWithin.mono fun s hs ↦ (hsp s hs).2)).hasDerivWithinAt

section InitialZero
include hQ0 hdQ0

private lemma zDv (τ : ℝ) : HasDerivAt (worldlineOfCoord Q) (if τ ≤ 0 then (1, 0) else
    let g := Real.sqrt (1 - derivWithin Q (Ici 0) (coordTimeOfProper Q τ) ^ 2)
    (g⁻¹, derivWithin Q (Ici 0) (coordTimeOfProper Q τ) / g)) τ := by
  have hQ_diff := (sCd hQ_cd hθ1 hθ).1; have hd := ctDv hQ_cd hθ1 hθ
  have hsp := ctSpec hQ_cd hθ1 hθ; rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ)))
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ zNonpos Q hs.le)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; have hz0 := zNonpos Q le_rfl
    have hleft : HasDerivWithinAt (worldlineOfCoord Q) (1, 0) (Iic 0) 0 := HasDerivWithinAt.congr
      ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).prodMk (hasDerivWithinAt_const (0 : ℝ) (Iic 0) 0))
      (fun s hs ↦ zNonpos Q (mem_Iic.mp hs)) hz0
    have hright : HasDerivWithinAt (worldlineOfCoord Q) (1, 0) (Ici 0) 0 := by
      have ht := hd 0 le_rfl
      rw [coordTimeOfProper_zero, hdQ0, zero_pow two_ne_zero, sub_zero, Real.sqrt_one,
        inv_one] at ht
      have hQ0' : HasDerivWithinAt Q 0 (Ici 0) (coordTimeOfProper Q 0) := by
        rw [coordTimeOfProper_zero]; simpa [hdQ0] using (hQ_diff 0 self_mem_Ici).hasDerivWithinAt
      have hsnd : HasDerivWithinAt (fun s ↦ Q (coordTimeOfProper Q s)) 0 (Ici 0) 0 := by
        simpa only [Function.comp_def, zero_mul] using
          hQ0'.comp (0 : ℝ) ht (fun s hs ↦ mem_Ici.mpr (hsp s hs).1)
      refine HasDerivWithinAt.congr (ht.prodMk hsnd) (fun s hs ↦
        (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ by rw [hz0, coordTimeOfProper_zero, hQ0]) (zPos Q))
        (by rw [hz0, coordTimeOfProper_zero, hQ0])
    rw [hasDerivAt_iff_isLittleO]
    have hsup :=
      (hasDerivWithinAt_iff_isLittleO.mp hleft).sup (hasDerivWithinAt_iff_isLittleO.mp hright)
    rwa [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ] at hsup
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]; set x₀ := coordTimeOfProper Q τ
    have ht := (hd τ hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    have hx₀_pos : 0 < x₀ := by
      have h := (pMapSub hQ_cd hθ1 hθ 0 x₀ le_rfl (hsp τ hgt.le).1).2
      rw [properTimeMap_zero, (hsp τ hgt.le).2, sub_zero, sub_zero] at h; exact hgt.trans_le h
    have hQx := (hQ_diff x₀ hx₀_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx₀_pos)
    exact HasDerivAt.congr_of_eventuallyEq
      (ht.prodMk ((hQx.comp τ ht).congr_deriv (div_eq_mul_inv _ _).symm))
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ zPos Q hs)

private lemma zDvNN {τ : ℝ} (hτ : 0 ≤ τ) :
    let g := Real.sqrt (1 - derivWithin Q (Ici 0) (coordTimeOfProper Q τ) ^ 2)
    deriv (worldlineOfCoord Q) τ = (g⁻¹, derivWithin Q (Ici 0) (coordTimeOfProper Q τ) / g) := by
  rw [(zDv hQ0 hdQ0 hQ_cd hθ1 hθ τ).deriv]; rcases eq_or_lt_of_le hτ with rfl | hgt
  · simp [coordTimeOfProper_zero, hdQ0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]

/-- Under `Q 0 = 0`, `derivWithin Q [0, ∞) 0 = 0`, `C^1` regularity on `[0, ∞)`, and uniform
subluminality `|derivWithin Q [0, ∞) t| ≤ θ < 1`, `worldlineOfCoord Q` is an
`IsProperTimeWorldline`. -/
theorem isProperTimeWorldline_worldlineOfCoord : IsProperTimeWorldline (worldlineOfCoord Q) := by
  obtain ⟨_, hv_cont, hc, hrad⟩ := sCd hQ_cd hθ1 hθ; have hsp := ctSpec hQ_cd hθ1 hθ
  have hderiv_eq : deriv (worldlineOfCoord Q) = fun τ ↦
      let r := Real.sqrt (1 - derivWithin Q (Ici 0) (coordTimeOfProper Q (max 0 τ)) ^ 2)
      (r⁻¹, derivWithin Q (Ici 0) (coordTimeOfProper Q (max 0 τ)) / r) := funext fun τ ↦ by
    rcases le_total τ 0 with hle | hge
    · rw [(zDv hQ0 hdQ0 hQ_cd hθ1 hθ τ).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      simp [max_eq_left hle, coordTimeOfProper_zero, hdQ0]
    · simpa [max_eq_right hge] using zDvNN hQ0 hdQ0 hQ_cd hθ1 hθ hge
  have hv_comp : Continuous (fun τ : ℝ ↦ derivWithin Q (Ici 0) (coordTimeOfProper Q (max 0 τ))) :=
    hv_cont.comp_continuous ((ctCont hQ_cd hθ1 hθ).comp_continuous
      (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _)
      fun τ ↦ (hsp (max 0 τ) (le_max_left 0 τ)).1
  have hr_cont :=
    Real.continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).sub (hv_comp.pow 2))
  have hr_ne : ∀ τ : ℝ,
      Real.sqrt (1 - derivWithin Q (Ici 0) (coordTimeOfProper Q (max 0 τ)) ^ 2) ≠ 0 := fun τ ↦
    (hc.trans_le (hrad _ (hsp (max 0 τ) (le_max_left 0 τ)).1)).ne'
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (zDv hQ0 hdQ0 hQ_cd hθ1 hθ τ).differentiableAt,
      hderiv_eq ▸ (hr_cont.inv₀ hr_ne).prodMk (hv_comp.div hr_cont hr_ne)⟩,
    by rw [zNonpos Q le_rfl], fun τ hτ ↦ ?_⟩
  rw [zDvNN hQ0 hdQ0 hQ_cd hθ1 hθ hτ]; set x₀ := coordTimeOfProper Q τ; have hx₀ := (hsp τ hτ).1
  have hr_pos := hc.trans_le (hrad x₀ hx₀); have h0 := (subSqPos hθ1 (hθ x₀ hx₀)).2.1
  refine ⟨inv_pos.mpr hr_pos, ?_⟩
  rw [inv_pow, inv_eq_one_div, div_pow, ← sub_div, Real.sq_sqrt h0.le]
  exact div_self (by nlinarith [sq_pos_of_pos hr_pos, Real.sq_sqrt h0.le])

/-- Initial conditions `worldlineOfCoord Q 0 = (0, 0)` and
`deriv (worldlineOfCoord Q) 0 = (1, 0)`. -/
theorem worldlineOfCoord_zero :
    worldlineOfCoord Q 0 = (0, 0) ∧ deriv (worldlineOfCoord Q) 0 = (1, 0) :=
  ⟨zNonpos Q le_rfl,
    by rw [(zDv hQ0 hdQ0 hQ_cd hθ1 hθ 0).deriv, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]⟩

/-- Uniform coordinate-velocity bound `|u¹(τ) / u⁰(τ)| ≤ θ` along `worldlineOfCoord Q`. -/
theorem abs_fourVelocity_div_le_worldlineOfCoord :
    ∀ τ : ℝ, 0 ≤ τ → |(deriv (worldlineOfCoord Q) τ).2 / (deriv (worldlineOfCoord Q) τ).1| ≤ θ :=
  fun τ hτ ↦ by
    obtain ⟨_, _, hc, hrad⟩ := sCd hQ_cd hθ1 hθ; have hx₀ := (ctSpec hQ_cd hθ1 hθ τ hτ).1
    rw [zDvNN hQ0 hdQ0 hQ_cd hθ1 hθ hτ]; dsimp only
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (hc.trans_le (hrad _ hx₀)).ne']; exact hθ _ hx₀

/-- Global Lipschitz continuity of `worldlineOfCoord Q` on `ℝ`. -/
theorem exists_lipschitzWith_worldlineOfCoord :
    ∃ K_z : ℝ≥0, LipschitzWith K_z (worldlineOfCoord Q) := by
  obtain ⟨_, _, hc, hrad⟩ := sCd hQ_cd hθ1 hθ; set c := Real.sqrt (1 - θ ^ 2)
  refine ⟨⟨c⁻¹, by positivity⟩, lipschitzWith_of_nnNorm_deriv_le
    (fun τ ↦ (zDv hQ0 hdQ0 hQ_cd hθ1 hθ τ).differentiableAt) fun τ ↦ NNReal.coe_le_coe.mp ?_⟩
  simp only [coe_nnNorm]; rcases le_total τ 0 with hle | hge
  · rw [(zDv hQ0 hdQ0 hQ_cd hθ1 hθ τ).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      (by simp [Prod.norm_def] : ‖((1 : ℝ), (0 : ℝ))‖ = 1)]
    exact (one_le_inv₀ hc).mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg θ]⟩)
  · rw [zDvNN hQ0 hdQ0 hQ_cd hθ1 hθ hge, Prod.norm_def, max_le_iff]
    set x₀ := coordTimeOfProper Q τ; have hx₀ := (ctSpec hQ_cd hθ1 hθ τ hge).1
    have hrx := hrad x₀ hx₀; have hrx_pos := hc.trans_le hrx
    refine ⟨by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrx_pos)]; exact inv_anti₀ hc hrx,
      ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hrx_pos, div_eq_mul_inv]
    exact (mul_le_mul ((hθ x₀ hx₀).trans hθ1.le) (inv_anti₀ hc hrx) (by positivity)
      zero_le_one).trans_eq (one_mul _)

/-- Compatibility of `worldlineSpace` and `properTimeOfCoord` with `Q` and `properTimeMap Q` on
`[0, ∞)`. -/
theorem worldlineSpace_worldlineOfCoord :
    ∀ x₀ : ℝ, 0 ≤ x₀ →
      worldlineSpace (worldlineOfCoord Q) x₀ = Q x₀ ∧
      properTimeOfCoord (worldlineOfCoord Q) x₀ = properTimeMap Q x₀ := by
  have hz := isProperTimeWorldline_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ; intro x₀ hx₀
  have hτ : 0 ≤ properTimeMap Q x₀ := (pMapBij hQ_cd hθ1 hθ).mapsTo hx₀
  have hx_eq := ctInv hQ_cd hθ1 hθ hx₀
  have hx0 : properTimeMap Q x₀ = 0 → x₀ = 0 := fun h ↦ by
    have := hx_eq; rw [h, coordTimeOfProper_zero] at this; exact this.symm
  have hpt : properTimeOfCoord (worldlineOfCoord Q) x₀ = properTimeMap Q x₀ :=
    ((worldline_fst_eq_iff hz hτ hx₀).mp (by
      rcases eq_or_lt_of_le hτ with h0 | hpos
      · rw [← h0, zNonpos Q le_rfl]; exact (hx0 h0.symm).symm
      · rw [zPos Q hpos]; exact hx_eq)).symm
  refine ⟨?_, hpt⟩; rw [worldlineSpace_def, hpt]; rcases eq_or_lt_of_le hτ with h0 | hpos
  · rw [← h0, zNonpos Q le_rfl, hx0 h0.symm, hQ0]
  · rw [zPos Q hpos, hx_eq]

end InitialZero

end SubluminalLift

/-- Identification of the retarded source field `sourceWave a Q`, coordinate `dynamicalMass`, and
proper-time `dynamicalMomentum` of `worldlineOfCoord Q` with `(W, coordMass, p)` along any
joint integral solution. -/
theorem sourceWave_worldlineOfCoord_eq_W {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) :
    ∀ x₀ : ℝ, 0 ≤ x₀ →
      sourceWave a Q (x₀, Q x₀) = W x₀ ∧
      dynamicalMass m_bare a (jointField a V₀ V₁ Q) Q x₀ =
        coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) ∧
      dynamicalMomentum m_bare a (jointField a V₀ V₁ Q) (worldlineOfCoord Q)
        (properTimeOfCoord (worldlineOfCoord Q) x₀) 1 = p x₀ := by
  have hQ0 := hsol.zero_eval.1; let hdv := qDv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  have hdQ0 : derivWithin Q (Ici 0) 0 = 0 := by rw [hdv 0 le_rfl, hsol.zero_eval.2.1, zero_div]
  have hQ_cd : ContDiffOn ℝ 1 Q (Ici 0) := (contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ici 0)).mpr ⟨fun t ht ↦ (hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁
      hsmall ht).1.differentiableWithinAt, fun hω ↦ absurd hω WithTop.coe_ne_top,
    contDiffOn_zero.mpr (qDvCont ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol)⟩
  obtain ⟨θ, _, hθ1, hθ⟩ := exists_uniform_subluminal_of_jointIntegralSolution
    ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  have hz := isProperTimeWorldline_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ; intro x₀ hx₀
  have hW_eq : sourceWave a Q (x₀, Q x₀) = W x₀ := by
    rw [sourceWave_worldline hx₀ (fun t ht ↦ by simpa [abs_of_nonneg (sub_nonneg.mpr ht.2)] using
        (hsol.lipschitz_bounds hV₀ hsupp₀ hV₁ hsupp₁ hx₀ ht.1).1),
      ((isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol).2.2.2 x₀ hx₀ |>.2.2,
      intervalIntegral.integral_of_le hx₀, intervalIntegral.integral_of_le hx₀]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [qDeriv ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol t ht.1, hdv t ht.1.le,
      ← div_sqrt_sq_add_sq_eq_sqrt_one_sub (mPos ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol ht.1.le)
        (p t)]
  have hm_eq : dynamicalMass m_bare a (jointField a V₀ V₁ Q) Q x₀ =
      coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) := by
    rw [dynamicalMass_def, jointField_def, hW_eq, coordMass_def]; ring
  refine ⟨hW_eq, hm_eq, ?_⟩
  obtain ⟨hws, hpt⟩ := worldlineSpace_worldlineOfCoord hQ0 hdQ0 hQ_cd hθ1 hθ x₀ hx₀; rw [hpt]
  set τ := properTimeMap Q x₀; have hτ : 0 ≤ τ := (pMapBij hQ_cd hθ1 hθ).mapsTo hx₀
  have hzτ : worldlineOfCoord Q τ = (x₀, Q x₀) := by
    rw [← hpt]; exact Prod.ext (worldline_fst_properTimeOfCoord hz hx₀)
      (by rw [← worldlineSpace_def, hws])
  have hm_t := mPos ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀
  have hden_pos : 0 < Real.sqrt (coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) ^ 2 + p x₀ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [dynamicalMomentum_def, dynamicalMassProper_def, hzτ, ← dynamicalMass_def, hm_eq,
    fourVelocity_one, zDvNN hQ0 hdQ0 hQ_cd hθ1 hθ hτ]
  dsimp only; rw [ctInv hQ_cd hθ1 hθ hx₀, hdv x₀ hx₀,
    ← div_sqrt_sq_add_sq_eq_sqrt_one_sub hm_t (p x₀)]
  field_simp [hm_t.ne', hden_pos.ne']

/-- Uniqueness of proper-time worldlines with matching `worldlineSpace` trajectories on
`[0, ∞)`. -/
theorem eqOn_of_worldlineSpace_eqOn {z₁ z₂ : ℝ → ℝ × ℝ}
    (hz₁ : IsProperTimeWorldline z₁) (hz₂ : IsProperTimeWorldline z₂)
    (heq : Set.EqOn (worldlineSpace z₁) (worldlineSpace z₂) (Set.Ici 0)) :
    Set.EqOn z₁ z₂ (Set.Ici 0) := by
  have hderiv_pt : ∀ {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z), ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (properTimeOfCoord z) ((deriv z (properTimeOfCoord z r)).1)⁻¹ (Ici 0) r :=
    fun hz r hr ↦ by simpa only [worldline_fst_properTimeOfCoord hz hr] using
      hasDerivWithinAt_properTimeOfCoord hz (properTimeOfCoord_nonneg hz hr)
  have hws_deriv : ∀ {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z), ∀ r ∈ Ici (0 : ℝ),
      ((deriv z (properTimeOfCoord z r)).1)⁻¹ =
        Real.sqrt (1 - derivWithin (worldlineSpace z) (Ici 0) r ^ 2) := fun {z} hz r hr ↦ by
    have hτ := properTimeOfCoord_nonneg hz hr; have hdw := hasDerivWithinAt_worldlineSpace hz hτ
    rw [worldline_fst_properTimeOfCoord hz hr] at hdw
    rw [hdw.derivWithin (uniqueDiffOn_Ici 0 r hr)]; obtain ⟨hu0, hnorm⟩ := hz.2.2 _ hτ
    rw [show 1 - ((deriv z (properTimeOfCoord z r)).2 / (deriv z (properTimeOfCoord z r)).1) ^ 2 =
      ((deriv z (properTimeOfCoord z r)).1)⁻¹ ^ 2 by field_simp [hu0.ne']; linarith,
      Real.sqrt_sq (inv_pos.mpr hu0).le]
  have hpt_eq : Set.EqOn (properTimeOfCoord z₁) (properTimeOfCoord z₂) (Ici 0) :=
    (convex_Ici (0 : ℝ)).eqOn_of_fderivWithin_eq
      (fun r hr ↦ (hderiv_pt hz₁ r hr).differentiableWithinAt)
      (fun r hr ↦ (hderiv_pt hz₂ r hr).differentiableWithinAt) (uniqueDiffOn_Ici 0) (fun r hr ↦ by
        rw [← toSpanSingleton_derivWithin, ← toSpanSingleton_derivWithin,
          (hderiv_pt hz₁ r hr).derivWithin (uniqueDiffOn_Ici 0 r hr),
          (hderiv_pt hz₂ r hr).derivWithin (uniqueDiffOn_Ici 0 r hr),
          hws_deriv hz₁ r hr, hws_deriv hz₂ r hr, derivWithin_congr (fun _ hs ↦ heq hs) (heq hr)])
      self_mem_Ici (by rw [(show properTimeOfCoord z₁ 0 = 0 by
          simpa [hz₁.2.1] using properTimeOfCoord_worldline_fst hz₁ (τ := 0) le_rfl),
        (show properTimeOfCoord z₂ 0 = 0 by
          simpa [hz₂.2.1] using properTimeOfCoord_worldline_fst hz₂ (τ := 0) le_rfl)])
  intro τ hτ; have hx₁ : 0 ≤ (z₁ τ).1 := hτ.trans (le_worldline_fst hz₁ hτ)
  have hfst : (z₁ τ).1 = (z₂ τ).1 := by
    have h := worldline_fst_properTimeOfCoord hz₂ hx₁
    rw [← hpt_eq hx₁, properTimeOfCoord_worldline_fst hz₁ hτ] at h; exact h.symm
  exact Prod.ext hfst (by
    rw [← worldlineSpace_worldline_fst hz₁ hτ, heq hx₁, hfst, worldlineSpace_worldline_fst hz₂ hτ])

/-- Smooth `C^∞` lift: if `Q` is `C^∞` on `[0, ∞)` in addition to `Q 0 = 0` and uniform
subluminality, then `worldlineOfCoord Q` is `C^∞` on `[0, ∞)`. -/
theorem contDiffOn_top_worldlineOfCoord {Q : ℝ → ℝ} {θ : ℝ}
    (hQ0 : Q 0 = 0) (hQ_top : ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ici 0)) (hθ1 : θ < 1)
    (hθ : ∀ t : ℝ, 0 ≤ t → |derivWithin Q (Set.Ici 0) t| ≤ θ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (worldlineOfCoord Q) (Set.Ici 0) := by
  have hQ_cd : ContDiffOn ℝ 1 Q (Ici 0) := hQ_top.of_le (by simp)
  obtain ⟨_, _, hc, hrad⟩ := sCd hQ_cd hθ1 hθ; have hsp := ctSpec hQ_cd hθ1 hθ
  have hv_top : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin Q (Ici 0)) (Ici 0) :=
    contDiffOn_infty.mpr fun n ↦
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp (hQ_top.of_le (by simp))).2.2
  have ht_top : ContDiffOn ℝ (⊤ : ℕ∞) (coordTimeOfProper Q) (Ici 0) :=
    contDiffOn_infty.mpr fun n ↦ by
      induction n with
      | zero => exact contDiffOn_zero.mpr (ctCont hQ_cd hθ1 hθ)
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
        have hd := ctDv hQ_cd hθ1 hθ
        have hv_comp := (hv_top.of_le (by simp)).comp ih fun τ hτ ↦ (hsp τ hτ).1
        exact ⟨fun τ hτ ↦ (hd τ hτ).differentiableWithinAt, fun hω ↦ absurd hω WithTop.coe_ne_top,
          (((contDiffOn_const.sub (hv_comp.pow 2)).sqrt fun τ hτ ↦
            (subSqPos hθ1 (hθ _ (hsp τ hτ).1)).2.1.ne').inv fun τ hτ ↦
            (hc.trans_le (hrad _ (hsp τ hτ).1)).ne').congr fun τ hτ ↦
            (hd τ hτ).derivWithin (uniqueDiffOn_Ici 0 τ hτ)⟩
  refine (ht_top.prodMk ((hQ_top.of_le (by simp)).comp ht_top fun τ hτ ↦
    (hsp τ hτ).1)).congr fun τ hτ ↦ ?_
  rcases eq_or_lt_of_le hτ with rfl | hgt
  · rw [zNonpos Q le_rfl, Function.comp_apply, coordTimeOfProper_zero, hQ0]
  · exact zPos Q hgt

end Papers.arxiv_2307_03149

end
