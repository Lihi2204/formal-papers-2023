module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.MultiplierDeriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated Weighted Energy Inequalities `(2.9)`, `(2.11)`, and `(3.16)`

The reduced differential inequality `(2.8)` and the unified integrated weighted
energy inequality covering `(2.9)`, `(2.11)`, and `(3.16)` for weak solutions of `(1.1)` with
compactly supported initial data.

## Main declarations

* `Papers.arxiv_2305_12666.multiplierG_eq_four_terms`: decomposition of `multiplierG` into its
  four constituent energy and inner-product integral terms.
* `Papers.arxiv_2305_12666.multiplierG_le_of_params`: integrated weighted energy inequality
  covering `(2.9)`, `(2.11)`, and `(3.16)` for
  weak solutions of `(1.1)` with initial support in `[-R, R]`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Sections 2 and 3):
  - Differential inequality `(2.8)` and integrated bounds `(2.9)`,
    `(2.11)`, and `(3.16)`: `multiplierG_le_of_params`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

private lemma classicalOrbit_multiplierG_le_of_params {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    (horb : ∀ t : ℝ≥0,
      dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (h2ToH1L (u₂ 0), h1ValueL (v₁ 0))) =
        WithLp.toLp 2 (h2ToH1L (u₂ t), h1ValueL (v₁ t)))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp0 : HasInitialSupportInBall R₀ (h2ToH1L (u₂ 0)) (h1ValueL (v₁ 0)))
    {ε₁ ε₂ ε₃ k C₃ θ : ℝ} (hk : 0 < k)
    {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T)
    (hparams : ∀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ x : ℝ, |x| ≤ R₀ + (t : ℝ) →
        0 ≤ multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, |x| ≤ R₀ + (t : ℝ) →
        -multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x ≤ C₃ * a x)) :
    multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
        (fun τ ↦ h2ToH1L (u₂ τ)) T ≤
      multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
        (fun τ ↦ h2ToH1L (u₂ τ)) t₀ +
      C₃ * ∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h2ValueL (u₂ s.toNNReal) x) ^ 2 := by
  let w : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2 := fun τ ↦ h2ToH1L (u₂ τ)
  have hw_eq : w = dampedWaveSol V a hV ha (h2ToH1L (u₂ 0)) (h1ValueL (v₁ 0)) := by
    funext τ; rw [dampedWaveSol_def]; exact congrArg WithLp.fst (horb τ).symm
  have hw_sol : IsWeakDampedWaveSol V a (h2ToH1L (u₂ 0)) (h1ValueL (v₁ 0)) w :=
    hw_eq ▸ isWeakDampedWaveSol_dampedWaveSol V a hV ha (h2ToH1L (u₂ 0)) (h1ValueL (v₁ 0))
  have hsupp_all : ∀ t : ℝ≥0,
      (∀ᵐ x ∂(volume : Measure ℝ), R₀ + (t : ℝ) < |x| → h2ValueL (u₂ t) x = 0) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), R₀ + (t : ℝ) < |x| → h2DerivL (u₂ t) x = 0) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), R₀ + (t : ℝ) < |x| → h1ValueL (v₁ t) x = 0) := fun t ↦ by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hw_sol.ae_h1ValueL_eq_zero_of_lt_abs hV ha hsupp0 t] with x hx hgt
      rw [h2ValueL_apply]; exact hx hgt
    · filter_upwards [hw_sol.ae_h1DerivL_eq_zero_of_lt_abs hV ha hsupp0 t] with x hx hgt
      rw [h2DerivL_apply]; exact hx hgt
    · simpa only [w, waveTimeDeriv_h2ToH1L_of_classical hcl t] using
        hw_sol.ae_waveTimeDeriv_eq_zero_of_lt_abs hV ha hsupp0 t
  obtain ⟨a₂, ha₂_pos, ha_bd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  have ha_le : ∀ x : ℝ, |a x| ≤ a₂ := fun x ↦ by
    rw [abs_of_nonneg (ha.nonneg x)]
    exact (ha_bd x).2.trans (div_le_self ha₂_pos.le
      (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
  have hV_le : ∀ x : ℝ, |V x| ≤ ‖potentialBCF V hV‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (potentialBCF V hV) x
  have hderiv_le : ∀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      HasDerivWithinAt (fun s : ℝ ↦
        multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) w s.toNNReal)
        (-(∫ x : ℝ,
          (multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h1ValueL (v₁ t) x) ^ 2 +
            multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2DerivL (u₂ t) x) ^ 2 +
            multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2ValueL (u₂ t) x) ^ 2 +
            2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
              h2DerivL (u₂ t) x * h1ValueL (v₁ t) x)))
        (Set.Ici 0) (t : ℝ) ∧
      -(∫ x : ℝ,
          (multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h1ValueL (v₁ t) x) ^ 2 +
            multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2DerivL (u₂ t) x) ^ 2 +
            multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2ValueL (u₂ t) x) ^ 2 +
            2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
              h2DerivL (u₂ t) x * h1ValueL (v₁ t) x)) ≤
        C₃ * ∫ x : ℝ, a x * (h2ValueL (u₂ t) x) ^ 2 := fun t ht1 ht2 ↦ by
    obtain ⟨hsu, hsux, hsv⟩ := hsupp_all t
    obtain ⟨hk1, hk2, hf3⟩ := hparams t ht1 ht2
    refine ⟨classicalOrbit_multiplierG_hasDerivWithinAt hV ha hcl (by positivity) t hsu
      ε₁ ε₂ ε₃ θ, ?_⟩
    have hint_rhs : Integrable (fun x : ℝ ↦ C₃ * (a x * (h2ValueL (u₂ t) x) ^ 2)) volume :=
      (integrable_damping_mul_sq ha (h2ValueL (u₂ t))).const_mul C₃
    have hint_lhs : Integrable (fun x : ℝ ↦
        multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
          (h1ValueL (v₁ t) x) ^ 2 +
        multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
          (h2DerivL (u₂ t) x) ^ 2 +
        multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
          (h2ValueL (u₂ t) x) ^ 2 +
        2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
          h2DerivL (u₂ t) x * h1ValueL (v₁ t) x) volume := by
      have hm_dcx : AEStronglyMeasurable (deriv cutoffXPhi) volume :=
        (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm)
      have hf1_int : Integrable (fun x : ℝ ↦
          multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
            (h1ValueL (v₁ t) x) ^ 2) volume := by
        let B1 := 2 * |thetaF ε₁ θ (t : ℝ)| * a₂ + |deriv (thetaF ε₁ θ) (t : ℝ)| +
          2 * |thetaG ε₂ θ (t : ℝ)| + |thetaG ε₃ θ (t : ℝ)|
        have hcongr_f1 : (fun x : ℝ ↦
            multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h1ValueL (v₁ t) x) ^ 2) =
            fun x : ℝ ↦
              (2 * thetaF ε₁ θ (t : ℝ) * a x - deriv (thetaF ε₁ θ) (t : ℝ) -
                2 * thetaG ε₂ θ (t : ℝ) + thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x) *
                (h1ValueL (v₁ t) x) ^ 2 := by
          funext x
          rw [multiplierF1_apply, deriv_thetaH_space ε₃ θ (t : ℝ) x, ← thetaG_apply]
        rw [hcongr_f1]
        refine ((Lp.memLp (h1ValueL (v₁ t))).integrable_sq.const_mul B1).mono'
          (((((continuous_const.mul ha.continuous).sub continuous_const).sub
            continuous_const).aestronglyMeasurable.add
            (hm_dcx.const_mul (thetaG ε₃ θ (t : ℝ)))).mul
            ((Lp.aestronglyMeasurable (h1ValueL (v₁ t))).pow 2))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : |2 * thetaF ε₁ θ (t : ℝ) * a x - deriv (thetaF ε₁ θ) (t : ℝ) -
            2 * thetaG ε₂ θ (t : ℝ) + thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x| ≤ B1 := by
          have hb1 : |2 * thetaF ε₁ θ (t : ℝ) * a x| ≤ 2 * |thetaF ε₁ θ (t : ℝ)| * a₂ := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_left (ha_le x) (by positivity)
          have hb2 : |thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x| ≤ |thetaG ε₃ θ (t : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
            exact mul_le_of_le_one_right (abs_nonneg _) (deriv_cutoffXPhi_le_one x)
          dsimp [B1]
          linarith [abs_add_le (2 * thetaF ε₁ θ (t : ℝ) * a x - deriv (thetaF ε₁ θ) (t : ℝ) -
            2 * thetaG ε₂ θ (t : ℝ)) (thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x),
            abs_sub (2 * thetaF ε₁ θ (t : ℝ) * a x - deriv (thetaF ε₁ θ) (t : ℝ))
              (2 * thetaG ε₂ θ (t : ℝ)),
            abs_sub (2 * thetaF ε₁ θ (t : ℝ) * a x) (deriv (thetaF ε₁ θ) (t : ℝ)),
            show |2 * thetaG ε₂ θ (t : ℝ)| = 2 * |thetaG ε₂ θ (t : ℝ)| by
              rw [abs_mul, abs_of_pos two_pos]]
        exact h1
      have hf2_int : Integrable (fun x : ℝ ↦
          multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
            (h2DerivL (u₂ t) x) ^ 2) volume := by
        let B2 := 2 * |thetaG ε₂ θ (t : ℝ)| + |deriv (thetaF ε₁ θ) (t : ℝ)| +
          |thetaG ε₃ θ (t : ℝ)|
        have hcongr_f2 : (fun x : ℝ ↦
            multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2DerivL (u₂ t) x) ^ 2) =
            fun x : ℝ ↦
              (2 * thetaG ε₂ θ (t : ℝ) - deriv (thetaF ε₁ θ) (t : ℝ) +
                thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x) *
                (h2DerivL (u₂ t) x) ^ 2 := by
          funext x
          rw [multiplierF2_apply, deriv_thetaH_space ε₃ θ (t : ℝ) x, ← thetaG_apply]
        rw [hcongr_f2]
        refine ((Lp.memLp (h2DerivL (u₂ t))).integrable_sq.const_mul B2).mono'
          (((continuous_const.sub continuous_const).aestronglyMeasurable.add
            (hm_dcx.const_mul (thetaG ε₃ θ (t : ℝ)))).mul
            ((Lp.aestronglyMeasurable (h2DerivL (u₂ t))).pow 2))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hb2 : |thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x| ≤ |thetaG ε₃ θ (t : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
          exact mul_le_of_le_one_right (abs_nonneg _) (deriv_cutoffXPhi_le_one x)
        dsimp [B2]
        linarith [abs_add_le (2 * thetaG ε₂ θ (t : ℝ) - deriv (thetaF ε₁ θ) (t : ℝ))
          (thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x),
          abs_sub (2 * thetaG ε₂ θ (t : ℝ)) (deriv (thetaF ε₁ θ) (t : ℝ)),
          show |2 * thetaG ε₂ θ (t : ℝ)| = 2 * |thetaG ε₂ θ (t : ℝ)| by
            rw [abs_mul, abs_of_pos two_pos]]
      have hf3_int : Integrable (fun x : ℝ ↦
          multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
            (h2ValueL (u₂ t) x) ^ 2) volume := by
        obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -(R₀ + (t : ℝ))) (b := R₀ + (t : ℝ)))
          |>.exists_bound_of_continuousOn (hV.contDiff.continuous_deriv le_rfl).continuousOn
        let B3 := |deriv (deriv (thetaG ε₂ θ)) (t : ℝ)| + |deriv (thetaG ε₂ θ) (t : ℝ)| * a₂ +
          ‖potentialBCF V hV‖ * |deriv (thetaF ε₁ θ) (t : ℝ)| +
          2 * ‖potentialBCF V hV‖ * |thetaG ε₂ θ (t : ℝ)| + C₂ * |thetaG ε₃ θ (t : ℝ)| +
          ‖potentialBCF V hV‖ * |thetaG ε₃ θ (t : ℝ)|
        have hcongr_f3 : (fun x : ℝ ↦
            multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2ValueL (u₂ t) x) ^ 2) =
            fun x : ℝ ↦
              (deriv (deriv (thetaG ε₂ θ)) (t : ℝ) - deriv (thetaG ε₂ θ) (t : ℝ) * a x -
                V x * deriv (thetaF ε₁ θ) (t : ℝ) + 2 * V x * thetaG ε₂ θ (t : ℝ) -
                deriv V x * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x) -
                V x * (thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x)) *
                (h2ValueL (u₂ t) x) ^ 2 := by
          funext x
          rw [multiplierF3_apply, thetaH_apply, deriv_thetaH_space ε₃ θ (t : ℝ) x, ← thetaG_apply]
        rw [hcongr_f3]
        refine ((Lp.memLp (h2ValueL (u₂ t))).integrable_sq.const_mul B3).mono'
          ((((((continuous_const.sub (continuous_const.mul ha.continuous)).sub
            (hV.continuous.mul continuous_const)).add
            ((continuous_const.mul hV.continuous).mul continuous_const)).sub
            ((hV.contDiff.continuous_deriv le_rfl).mul
              (continuous_const.mul continuous_cutoffXPhi))).aestronglyMeasurable.sub
            (hV.continuous.aestronglyMeasurable.mul
              (hm_dcx.const_mul (thetaG ε₃ θ (t : ℝ))))).mul
            ((Lp.aestronglyMeasurable (h2ValueL (u₂ t))).pow 2)) ?_
        filter_upwards [hsu] with x hux
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        rcases le_or_gt |x| (R₀ + (t : ℝ)) with hle | hgt
        · obtain ⟨hl, hu⟩ := abs_le.mp hle
          have hd_bd : |deriv V x| ≤ C₂ := Real.norm_eq_abs (deriv V x) ▸ hC₂ x ⟨hl, hu⟩
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hb1 : |deriv (thetaG ε₂ θ) (t : ℝ) * a x| ≤ |deriv (thetaG ε₂ θ) (t : ℝ)| * a₂ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha_le x) (abs_nonneg _)
          have hb2 : |V x * deriv (thetaF ε₁ θ) (t : ℝ)| ≤
              ‖potentialBCF V hV‖ * |deriv (thetaF ε₁ θ) (t : ℝ)| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hV_le x) (abs_nonneg _)
          have hb3 : |2 * V x * thetaG ε₂ θ (t : ℝ)| ≤
              2 * ‖potentialBCF V hV‖ * |thetaG ε₂ θ (t : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hV_le x) two_pos.le) (abs_nonneg _)
          have hb4 : |deriv V x * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x)| ≤
              C₂ * |thetaG ε₃ θ (t : ℝ)| := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul hd_bd
              (mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) hd_bd)
          have hb5 : |V x * (thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x)| ≤
              ‖potentialBCF V hV‖ * |thetaG ε₃ θ (t : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
            exact mul_le_mul (hV_le x)
              (mul_le_of_le_one_right (abs_nonneg _) (deriv_cutoffXPhi_le_one x))
              (mul_nonneg (abs_nonneg _) (deriv_cutoffXPhi_nonneg x))
              (le_trans (abs_nonneg _) (hV_le x))
          dsimp [B3]
          linarith [abs_sub (deriv (deriv (thetaG ε₂ θ)) (t : ℝ) -
            deriv (thetaG ε₂ θ) (t : ℝ) * a x - V x * deriv (thetaF ε₁ θ) (t : ℝ) +
            2 * V x * thetaG ε₂ θ (t : ℝ) - deriv V x * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x))
            (V x * (thetaG ε₃ θ (t : ℝ) * deriv cutoffXPhi x)),
            abs_sub (deriv (deriv (thetaG ε₂ θ)) (t : ℝ) - deriv (thetaG ε₂ θ) (t : ℝ) * a x -
              V x * deriv (thetaF ε₁ θ) (t : ℝ) + 2 * V x * thetaG ε₂ θ (t : ℝ))
              (deriv V x * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x)),
            abs_add_le (deriv (deriv (thetaG ε₂ θ)) (t : ℝ) - deriv (thetaG ε₂ θ) (t : ℝ) * a x -
              V x * deriv (thetaF ε₁ θ) (t : ℝ)) (2 * V x * thetaG ε₂ θ (t : ℝ)),
            abs_sub (deriv (deriv (thetaG ε₂ θ)) (t : ℝ) - deriv (thetaG ε₂ θ) (t : ℝ) * a x)
              (V x * deriv (thetaF ε₁ θ) (t : ℝ)),
            abs_sub (deriv (deriv (thetaG ε₂ θ)) (t : ℝ)) (deriv (thetaG ε₂ θ) (t : ℝ) * a x)]
        · rw [hux hgt, sq, mul_zero, mul_zero, mul_zero]
      have hf4_int : Integrable (fun x : ℝ ↦
          2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
            h2DerivL (u₂ t) x * h1ValueL (v₁ t) x) volume := by
        let B4 := 2 * (|thetaG ε₃ θ (t : ℝ)| * a₂ + |deriv (thetaG ε₃ θ) (t : ℝ)|)
        have hm_f4 : Continuous (fun x : ℝ ↦
            2 * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x * a x -
              deriv (thetaG ε₃ θ) (t : ℝ) * cutoffXPhi x)) :=
          continuous_const.mul (((continuous_const.mul continuous_cutoffXPhi).mul ha.continuous).sub
            (continuous_const.mul continuous_cutoffXPhi))
        have hcongr_f4 : (fun x : ℝ ↦
            2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
              h2DerivL (u₂ t) x * h1ValueL (v₁ t) x) =
            fun x : ℝ ↦
              (2 * (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x * a x -
                deriv (thetaG ε₃ θ) (t : ℝ) * cutoffXPhi x)) *
                h2DerivL (u₂ t) x * h1ValueL (v₁ t) x := by
          funext x
          rw [multiplierF4_apply, deriv_thetaH_time ε₃ θ x t.coe_nonneg, thetaH_apply,
            ← thetaG_apply, ← deriv_thetaG ε₃ θ t.coe_nonneg]
        rw [hcongr_f4]
        refine (((Lp.memLp (h2DerivL (u₂ t))).integrable_mul
          (Lp.memLp (h1ValueL (v₁ t)))).norm.const_mul B4).mono'
          ((hm_f4.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (h2DerivL (u₂ t)))).mul
            (Lp.aestronglyMeasurable (h1ValueL (v₁ t))))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, mul_assoc, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_mul, abs_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left ?_ two_pos.le
        have hb1 : |thetaG ε₃ θ (t : ℝ) * cutoffXPhi x * a x| ≤ |thetaG ε₃ θ (t : ℝ)| * a₂ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x))
            (ha_le x) (abs_nonneg _) (abs_nonneg _)
        have hb2 : |deriv (thetaG ε₃ θ) (t : ℝ) * cutoffXPhi x| ≤
            |deriv (thetaG ε₃ θ) (t : ℝ)| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x)
        linarith [abs_sub (thetaG ε₃ θ (t : ℝ) * cutoffXPhi x * a x)
          (deriv (thetaG ε₃ θ) (t : ℝ) * cutoffXPhi x)]
      exact ((hf1_int.add hf2_int).add hf3_int).add hf4_int
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono_ae hint_lhs.neg hint_rhs ?_
    filter_upwards [hsu, hsux, hsv] with x hux hsuxx hvx
    rcases le_or_gt |x| (R₀ + (t : ℝ)) with hle | hgt
    · have hy := pointwise_young_multiplierF4 (a := a) (h := thetaH ε₃ θ) (k := k)
        (t := (t : ℝ)) (x := x) hk (ha.nonneg x) (h2DerivL (u₂ t) x) (h1ValueL (v₁ t) x)
      have hk1_eq := multiplierK1_apply a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x
      have hk2_eq := multiplierK2_apply a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x
      have h1 : 0 ≤ multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x *
          (h1ValueL (v₁ t) x) ^ 2 := mul_nonneg (hk1 x hle) (sq_nonneg _)
      have h2 : 0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x *
          (h2DerivL (u₂ t) x) ^ 2 := mul_nonneg (hk2 x) (sq_nonneg _)
      have h3 : -(C₃ * a x * (h2ValueL (u₂ t) x) ^ 2) ≤
          multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
            (h2ValueL (u₂ t) x) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (hf3 x hle) (sq_nonneg (h2ValueL (u₂ t) x))
        linarith
      rw [hk1_eq] at h1
      rw [hk2_eq] at h2
      nlinarith [show (k / 2 * |thetaH ε₃ θ (t : ℝ) x| * a x * (h1ValueL (v₁ t) x) ^ 2 +
          1 / (2 * k) * |thetaH ε₃ θ (t : ℝ) x| * a x * (h2DerivL (u₂ t) x) ^ 2 +
          1 / 2 * |deriv (fun s ↦ thetaH ε₃ θ s x) (t : ℝ)| * (h1ValueL (v₁ t) x) ^ 2 +
          1 / 2 * |deriv (fun s ↦ thetaH ε₃ θ s x) (t : ℝ)| * (h2DerivL (u₂ t) x) ^ 2) * 2 =
        (k * |thetaH ε₃ θ (t : ℝ) x| * a x + |deriv (fun s ↦ thetaH ε₃ θ s x) (t : ℝ)|) *
          (h1ValueL (v₁ t) x) ^ 2 +
        (k⁻¹ * |thetaH ε₃ θ (t : ℝ) x| * a x + |deriv (fun s ↦ thetaH ε₃ θ s x) (t : ℝ)|) *
          (h2DerivL (u₂ t) x) ^ 2 by field_simp; ring]
    · rw [hux hgt, hsuxx hgt, hvx hgt]; ring_nf; exact le_rfl
  have hcl' := isClassicalDampedWaveOrbit_iff.mp hcl
  have hcont_damping : Continuous (fun s : ℝ ↦
      ∫ x : ℝ, a x * (h2ValueL (u₂ s.toNNReal) x) ^ 2) := by
    have hcont_u : Continuous (fun s : ℝ ↦ h2ValueL (u₂ s.toNNReal)) :=
      (h1ValueL.continuous.comp (hcl'.1.comp continuous_real_toNNReal)).congr fun s ↦
        (h2ValueL_apply (u₂ s.toNNReal)).symm
    simpa only [sq, mul_assoc] using continuous_integral_weight_mul_L2 ha.continuous.measurable
      ha₂_pos.le ha_le hcont_u hcont_u
  let Φ : ℝ → ℝ := fun s ↦
    multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) w s.toNNReal -
      C₃ * ∫ τ in (t₀ : ℝ)..s, ∫ x : ℝ, a x * (h2ValueL (u₂ τ.toNNReal) x) ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc (t₀ : ℝ) (T : ℝ)) := by
    have hG_cont : ContinuousOn
        (fun s : ℝ ↦ multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) w s.toNNReal)
        (Set.Icc (t₀ : ℝ) (T : ℝ)) := by
      intro s hs
      rw [Set.mem_Icc] at hs
      have hs_nn : 0 ≤ s := le_trans t₀.2 hs.1
      have hstep := hderiv_le s.toNNReal ((Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      rw [Real.coe_toNNReal s hs_nn] at hstep
      refine hstep.1.continuousWithinAt.mono fun r hr ↦ ?_
      rw [Set.mem_Icc] at hr
      exact le_trans t₀.2 hr.1
    exact hG_cont.sub (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont_damping.intervalIntegrable a b)
        (t₀ : ℝ))).continuousOn
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Set.Icc (t₀ : ℝ) (T : ℝ))) := by
    rw [interior_Icc]
    intro s hs
    rw [Set.mem_Ioo] at hs
    have hs_nn : 0 ≤ s := le_trans t₀.2 hs.1.le
    have hstep := hderiv_le s.toNNReal ((Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1.le)
      (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)
    rw [Real.coe_toNNReal s hs_nn] at hstep
    have hd1 := (hstep.1.mono Ioi_subset_Ici_self).hasDerivAt
      (Ioi_mem_nhds (lt_of_le_of_lt t₀.2 hs.1 : (0 : ℝ) < s))
    have hd2 := (intervalIntegral.integral_hasDerivAt_right
      (hcont_damping.intervalIntegrable (t₀ : ℝ) s)
      (hcont_damping.stronglyMeasurableAtFilter volume (𝓝 s))
      hcont_damping.continuousAt).const_mul C₃
    exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
  have hΦ_nonpos : ∀ s ∈ interior (Set.Icc (t₀ : ℝ) (T : ℝ)), deriv Φ s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [Set.mem_Ioo] at hs
    have hs_nn : 0 ≤ s := le_trans t₀.2 hs.1.le
    have hstep := hderiv_le s.toNNReal ((Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1.le)
      (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)
    rw [Real.coe_toNNReal s hs_nn] at hstep
    have hd1 := (hstep.1.mono Ioi_subset_Ici_self).hasDerivAt
      (Ioi_mem_nhds (lt_of_le_of_lt t₀.2 hs.1 : (0 : ℝ) < s))
    have hd2 := (intervalIntegral.integral_hasDerivAt_right
      (hcont_damping.intervalIntegrable (t₀ : ℝ) s)
      (hcont_damping.stronglyMeasurableAtFilter volume (𝓝 s))
      hcont_damping.continuousAt).const_mul C₃
    dsimp only [Φ]
    have hderiv_sub : deriv (fun s ↦
        multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) w s.toNNReal -
          C₃ * ∫ (τ : ℝ) in ↑t₀..s, ∫ (x : ℝ), a x * (h2ValueL (u₂ τ.toNNReal) x) ^ 2) s =
        (-∫ (x : ℝ),
            multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) s x *
              (h1ValueL (v₁ s.toNNReal) x) ^ 2 +
            multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) s x *
              (h2DerivL (u₂ s.toNNReal) x) ^ 2 +
            multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) s x *
              (h2ValueL (u₂ s.toNNReal) x) ^ 2 +
            2 * multiplierF4 a (thetaH ε₃ θ) s x *
              h2DerivL (u₂ s.toNNReal) x * h1ValueL (v₁ s.toNNReal) x) -
          C₃ * ∫ (x : ℝ), a x * (h2ValueL (u₂ s.toNNReal) x) ^ 2 :=
      (hd1.sub hd2).deriv
    rw [hderiv_sub]
    linarith [hstep.2]
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc (t₀ : ℝ) (T : ℝ)) hΦ_cont hΦ_diff hΦ_nonpos
    (Set.left_mem_Icc.mpr ht₀) (Set.right_mem_Icc.mpr ht₀) ht₀
  dsimp [Φ] at hmono
  rw [Real.toNNReal_coe, Real.toNNReal_coe, intervalIntegral.integral_same, mul_zero, sub_zero]
    at hmono
  linarith

private lemma l2_norm_sq_eq_integral (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  simpa only [RCLike.inner_apply, conj_trivial, sq] using
    (real_inner_self_eq_norm_sq g).symm.trans (L2.inner_def (𝕜 := ℝ) g g)

/-- Decomposition of `multiplierG V a f g h u t` into its constituent integral terms:
`2 f(t) E(t) + 2 g(t) ∫ u u_t + g(t) ∫ a u² - g'(t) ∫ u² + 2 ∫ h u_t u_x`. -/
theorem multiplierG_eq_four_terms {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (hh_meas : ∀ t : ℝ, Measurable (h t)) (hh_bd : ∀ t : ℝ, ∃ M : ℝ, ∀ x : ℝ, |h t x| ≤ M)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    multiplierG V a f g h u t =
      2 * f (t : ℝ) * dampedWaveEnergy V u t +
      2 * g (t : ℝ) * (∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x) +
      g (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (u t) x) ^ 2) -
      deriv g (t : ℝ) * (∫ x : ℝ, (h1ValueL (u t) x) ^ 2) +
      2 * (∫ x : ℝ, h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) := by
  obtain ⟨M, hM⟩ := hh_bd (t : ℝ)
  have hu2 := (Lp.memLp (h1ValueL (u t))).integrable_sq
  have hut2 := (Lp.memLp (waveTimeDeriv u t)).integrable_sq
  have hux2 := (Lp.memLp (h1DerivL (u t))).integrable_sq
  have hV_int := integrable_potential_mul_sq hV (h1ValueL (u t))
  have ha_int := integrable_damping_mul_sq ha (h1ValueL (u t))
  have huut := (Lp.memLp (h1ValueL (u t))).integrable_mul (Lp.memLp (waveTimeDeriv u t))
  have hutux := (Lp.memLp (waveTimeDeriv u t)).integrable_mul (Lp.memLp (h1DerivL (u t)))
  have h1_int : Integrable (fun x : ℝ ↦
      f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
        V x * (h1ValueL (u t) x) ^ 2)) volume :=
    ((hut2.add hux2).add hV_int).const_mul (f (t : ℝ))
  have h2_int : Integrable (fun x : ℝ ↦ 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x)
      volume :=
    (huut.const_mul (2 * g (t : ℝ))).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.mul_apply]; ring)
  have h3a_int := ha_int.const_mul (g (t : ℝ))
  have h3b_int := hu2.const_mul (deriv g (t : ℝ))
  have h3_int : Integrable (fun x : ℝ ↦
      (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2) volume :=
    (h3a_int.sub h3b_int).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have h4_inner : Integrable (fun x : ℝ ↦ h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x)
      volume := by
    refine (hutux.norm.const_mul (max M 0)).mono'
      (((hh_meas (t : ℝ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (abs_nonneg _)
  have h4_int : Integrable (fun x : ℝ ↦
      2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) volume :=
    (h4_inner.const_mul 2).congr (Eventually.of_forall fun x ↦ by ring)
  have h12_int : Integrable (fun x : ℝ ↦
      f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
        V x * (h1ValueL (u t) x) ^ 2) +
      2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x) volume := h1_int.add h2_int
  have h123_int : Integrable (fun x : ℝ ↦
      f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
        V x * (h1ValueL (u t) x) ^ 2) +
      2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x +
      (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2) volume := h12_int.add h3_int
  have hutux2 : Integrable (fun x : ℝ ↦
      (waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2) volume := hut2.add hux2
  have hsplit_lhs :
      (∫ x : ℝ, (f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
          V x * (h1ValueL (u t) x) ^ 2) + 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x +
        (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2 +
        2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x)) =
      (∫ x : ℝ, f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
          V x * (h1ValueL (u t) x) ^ 2)) +
        (∫ x : ℝ, 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x) +
        (∫ x : ℝ, (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2) +
        (∫ x : ℝ, 2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) := by
    rw [integral_add h123_int h4_int, integral_add h12_int h3_int, integral_add h1_int h2_int]
  rw [multiplierG_apply, hsplit_lhs,
    integral_const_mul,
    integral_add hutux2 hV_int,
    integral_add hut2 hux2,
    ← l2_norm_sq_eq_integral (waveTimeDeriv u t),
    ← l2_norm_sq_eq_integral (h1DerivL (u t)),
    dampedWaveEnergy_apply]
  have heq2 : (∫ x : ℝ, 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x) =
      2 * g (t : ℝ) * ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have heq3 : (∫ x : ℝ, (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2) =
      g (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (u t) x) ^ 2) -
        deriv g (t : ℝ) * ∫ x : ℝ, (h1ValueL (u t) x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h3a_int h3b_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have heq4 : (∫ x : ℝ, 2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) =
      2 * ∫ x : ℝ, h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [heq2, heq3, heq4]; ring

/-- Integrated weighted energy inequality covering `(2.9)`, `(2.11)`, and `(3.16)`: for any weak
solution `u` of `(1.1)` with initial
support in `[-R, R]` (`0 ≤ R`) and any polynomial multiplier parameters `(ε₁, ε₂, ε₃, k, C₃, θ)`
satisfying the nonnegativity conditions on `[t₀, T]` over the widened cone `|x| ≤ R + 1 + t`,
`G(T) ≤ G(t₀) + C₃ ∫_{t₀}^T ∫_ℝ a(x) u(s, x)² dx ds`. -/
theorem multiplierG_le_of_params {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (hR : 0 ≤ R) {ε₁ ε₂ ε₃ k C₃ θ : ℝ} (hk : 0 < k)
    {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T)
    (hparams : ∀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ x : ℝ, |x| ≤ R + 1 + (t : ℝ) →
        0 ≤ multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, |x| ≤ R + 1 + (t : ℝ) →
        -multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x ≤ C₃ * a x)) :
    multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) u T ≤
      multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) u t₀ +
      C₃ * ∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2 := by
  have hu_eq : u = dampedWaveSol V a hV ha u₀ u₁ := hu.eq_dampedWaveSol hV ha
  let zₙ : ℕ → WavePhaseSpace := fun n ↦
    WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n)
  let z : WavePhaseSpace := WithLp.toLp 2 (u₀, u₁)
  have hz_lim : Tendsto zₙ atTop (𝓝 z) := tendsto_approxInit u₀ u₁
  obtain ⟨B, hB⟩ := hz_lim.norm.bddAbove_range
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨0, rfl⟩)
  let hex_n : ∀ n : ℕ, ∃ u₂ v₁,
      IsClassicalDampedWaveOrbit V a hV ha u₂ v₁ ∧
      (∀ t : ℝ≥0, dampedWaveSemigroup V a hV ha t (zₙ n) =
        WithLp.toLp 2 (h2ToH1L (u₂ t), h1ValueL (v₁ t))) ∧
      HasInitialSupportInBall (R + 1 / ((n : ℝ) + 1)) (h2ToH1L (u₂ 0)) (h1ValueL (v₁ 0)) :=
    fun n ↦ by
      obtain ⟨u₂, v₁, hcl, horb, hsupp_n⟩ :=
        exists_classicalOrbit_approx_of_hasInitialSupportInBall hV ha hsupp n
      refine ⟨u₂, v₁, hcl, horb, hasInitialSupportInBall_iff_ae.mpr
        ⟨hsupp_n.mono fun x hx hgt ↦ by
            rw [← h2ValueL_apply]; exact (hx (by rwa [max_eq_left hR])).1,
         hsupp_n.mono fun x hx hgt ↦ (hx (by rwa [max_eq_left hR])).2.2⟩⟩
  let u₂ₙ : ℕ → ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun n ↦ (hex_n n).choose
  let v₁ₙ : ℕ → ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2 := fun n ↦ (hex_n n).choose_spec.choose
  have hspec_n : ∀ n : ℕ,
      IsClassicalDampedWaveOrbit V a hV ha (u₂ₙ n) (v₁ₙ n) ∧
      (∀ t : ℝ≥0, dampedWaveSemigroup V a hV ha t (zₙ n) =
        WithLp.toLp 2 (h2ToH1L (u₂ₙ n t), h1ValueL (v₁ₙ n t))) ∧
      HasInitialSupportInBall (R + 1 / ((n : ℝ) + 1))
        (h2ToH1L (u₂ₙ n 0)) (h1ValueL (v₁ₙ n 0)) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec
  let wₙ : ℕ → ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2 := fun n τ ↦ h2ToH1L (u₂ₙ n τ)
  have hwₙ_eq : ∀ n : ℕ, ∀ τ : ℝ≥0, wₙ n τ = (dampedWaveSemigroup V a hV ha τ (zₙ n)).fst :=
    fun n τ ↦ congrArg WithLp.fst ((hspec_n n).2.1 τ).symm
  have hvₙ_eq : ∀ n : ℕ, ∀ τ : ℝ≥0,
      waveTimeDeriv (wₙ n) τ = (dampedWaveSemigroup V a hV ha τ (zₙ n)).snd := fun n τ ↦ by
    rw [waveTimeDeriv_h2ToH1L_of_classical (hspec_n n).1 τ]
    exact congrArg WithLp.snd ((hspec_n n).2.1 τ).symm
  have hu_state : ∀ τ : ℝ≥0, u τ = (dampedWaveSemigroup V a hV ha τ z).fst := fun τ ↦ by
    rw [hu_eq, dampedWaveSol_def]
  have hv_state : ∀ τ : ℝ≥0, waveTimeDeriv u τ = (dampedWaveSemigroup V a hV ha τ z).snd :=
    fun τ ↦ by rw [hu_eq, waveTimeDeriv_dampedWaveSol]
  have happrox_bound : ∀ n : ℕ,
      multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (wₙ n) T ≤
        multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (wₙ n) t₀ +
        C₃ * ∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (wₙ n s.toNNReal) x) ^ 2 := by
    intro n
    have horb_n : ∀ t : ℝ≥0,
        dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (h2ToH1L (u₂ₙ n 0), h1ValueL (v₁ₙ n 0))) =
          WithLp.toLp 2 (h2ToH1L (u₂ₙ n t), h1ValueL (v₁ₙ n t)) := fun t ↦ by
      have h0 := (hspec_n n).2.1 0
      rw [(dampedWaveSemigroup V a hV ha).map_zero_apply] at h0
      rw [← h0]; exact (hspec_n n).2.1 t
    have hRₙ_nn : 0 ≤ R + 1 / ((n : ℝ) + 1) := by positivity
    have hRₙ_le : R + 1 / ((n : ℝ) + 1) ≤ R + 1 := by
      have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ hn1 (by positivity)]
    have hres := classicalOrbit_multiplierG_le_of_params hV ha (hspec_n n).1 horb_n hRₙ_nn
      (hspec_n n).2.2 hk ht₀ (fun t ht1 ht2 ↦ ⟨
        fun x hx ↦ (hparams t ht1 ht2).1 x (by linarith),
        (hparams t ht1 ht2).2.1,
        fun x hx ↦ (hparams t ht1 ht2).2.2 x (by linarith)⟩)
    have h_eq_int :
        (∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h2ValueL (u₂ₙ n s.toNNReal) x) ^ 2) =
          ∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (wₙ n s.toNNReal) x) ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [wₙ]; rw [h2ValueL_apply])
    rwa [h_eq_int] at hres
  obtain ⟨a₂, ha₂_pos, ha_bd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  have ha_le : ∀ x : ℝ, |a x| ≤ a₂ := fun x ↦ by
    rw [abs_of_nonneg (ha.nonneg x)]
    exact (ha_bd x).2.trans (div_le_self ha₂_pos.le
      (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
  have hV_le : ∀ x : ℝ, |V x| ≤ ‖potentialBCF V hV‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (potentialBCF V hV) x
  have hG_lim : ∀ t : ℝ≥0,
      Tendsto (fun n : ℕ ↦ multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (wₙ n) t)
        atTop (𝓝 (multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) u t)) := by
    intro t
    have hlim_u : Tendsto (fun n : ℕ ↦ h1ValueL (wₙ n t)) atTop (𝓝 (h1ValueL (u t))) := by
      simp_rw [hwₙ_eq, hu_state]
      exact (h1ValueL.continuous.comp ((WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2)
        (Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
        (dampedWaveSemigroup V a hV ha t).continuous)).tendsto z |>.comp hz_lim
    have hlim_ux : Tendsto (fun n : ℕ ↦ h1DerivL (wₙ n t)) atTop (𝓝 (h1DerivL (u t))) := by
      simp_rw [hwₙ_eq, hu_state]
      exact (h1DerivL.continuous.comp ((WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2)
        (Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
        (dampedWaveSemigroup V a hV ha t).continuous)).tendsto z |>.comp hz_lim
    have hlim_ut : Tendsto (fun n : ℕ ↦ waveTimeDeriv (wₙ n) t) atTop
        (𝓝 (waveTimeDeriv u t)) := by
      simp_rw [hvₙ_eq, hv_state]
      exact ((WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2)
        (Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
        (dampedWaveSemigroup V a hV ha t).continuous).tendsto z |>.comp hz_lim
    have hone_bd : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
    have hE_lim : Tendsto (fun n : ℕ ↦ dampedWaveEnergy V (wₙ n) t) atTop
        (𝓝 (dampedWaveEnergy V u t)) := by
      have he1 := tendsto_integral_weight_mul_L2 measurable_const zero_le_one
        hone_bd hlim_ut hlim_ut
      have he2 := tendsto_integral_weight_mul_L2 measurable_const zero_le_one
        hone_bd hlim_ux hlim_ux
      have he3 := tendsto_integral_weight_mul_L2 hV.continuous.measurable (norm_nonneg _)
        hV_le hlim_u hlim_u
      have heq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
          dampedWaveEnergy V y t =
            (1 / 2 : ℝ) * ((∫ x : ℝ, 1 * waveTimeDeriv y t x * waveTimeDeriv y t x) +
              (∫ x : ℝ, 1 * h1DerivL (y t) x * h1DerivL (y t) x) +
              (∫ x : ℝ, V x * h1ValueL (y t) x * h1ValueL (y t) x)) := fun y ↦ by
        rw [dampedWaveEnergy_apply, l2_norm_sq_eq_integral (waveTimeDeriv y t),
          l2_norm_sq_eq_integral (h1DerivL (y t))]
        congr 1; congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      simp_rw [heq]
      exact ((he1.add he2).add he3).const_mul (1 / 2 : ℝ)
    have h1 := hE_lim.const_mul (2 * thetaF ε₁ θ (t : ℝ))
    have h2 := (tendsto_integral_weight_mul_L2 measurable_const zero_le_one
      hone_bd hlim_u hlim_ut).const_mul (2 * thetaG ε₂ θ (t : ℝ))
    have h2_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
        2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, 1 * h1ValueL (y t) x * waveTimeDeriv y t x) =
          2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, h1ValueL (y t) x * waveTimeDeriv y t x) := fun y ↦ by
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    simp_rw [h2_eq] at h2
    have h3 := (tendsto_integral_weight_mul_L2 ha.continuous.measurable ha₂_pos.le
      ha_le hlim_u hlim_u).const_mul (thetaG ε₂ θ (t : ℝ))
    have h3_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
        thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, a x * h1ValueL (y t) x * h1ValueL (y t) x) =
          thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (y t) x) ^ 2) := fun y ↦ by
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    simp_rw [h3_eq] at h3
    have h4 := (tendsto_integral_weight_mul_L2 measurable_const zero_le_one
      hone_bd hlim_u hlim_u).const_mul (deriv (thetaG ε₂ θ) (t : ℝ))
    have h4_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
        deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, 1 * h1ValueL (y t) x * h1ValueL (y t) x) =
          deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, (h1ValueL (y t) x) ^ 2) := fun y ↦ by
      simp only [one_mul, sq]
    simp_rw [h4_eq] at h4
    have h5 := (tendsto_integral_weight_mul_L2 continuous_cutoffXPhi.measurable zero_le_one
      abs_cutoffXPhi_le_one hlim_ut hlim_ux).const_mul (2 * thetaG ε₃ θ (t : ℝ))
    have h5_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
        2 * thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, cutoffXPhi x * waveTimeDeriv y t x * h1DerivL (y t) x) =
          2 * (∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * waveTimeDeriv y t x * h1DerivL (y t) x) :=
      fun y ↦ by
      rw [mul_assoc (2 : ℝ) (thetaG ε₃ θ (t : ℝ))]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [thetaH_apply, thetaG_apply]; ring
    simp_rw [h5_eq] at h5
    have hG_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
        multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) y t =
          2 * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V y t +
            2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, h1ValueL (y t) x * waveTimeDeriv y t x) +
          thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (y t) x) ^ 2) -
          deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, (h1ValueL (y t) x) ^ 2) +
          2 * (∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * waveTimeDeriv y t x * h1DerivL (y t) x) := fun y ↦
      multiplierG_eq_four_terms hV ha (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
        (fun s ↦ by rw [thetaH_def]; exact (continuous_const.mul continuous_cutoffXPhi).measurable)
        (fun s ↦ ⟨|thetaG ε₃ θ s|, fun x ↦ by
          rw [thetaH_apply, thetaG_apply, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x)⟩) y t
    simp_rw [hG_eq]
    exact (((h1.add h2).add h3).sub h4).add h5
  have hint_lim : Tendsto (fun n : ℕ ↦
      ∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (wₙ n s.toNNReal) x) ^ 2)
      atTop (𝓝 (∫ s in (t₀ : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht₀)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (t₀ : ℝ) (T : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨w_rate, M_sg, hgrowth⟩ := (dampedWaveSemigroup V a hV ha).existsGrowthBound
    let C_sg : ℝ := ‖h1ValueL‖ * (M_sg * Real.exp (max w_rate 0 * (T : ℝ)) * B)
    let M₀ : ℝ := a₂ * C_sg ^ 2
    refine tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ M₀) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hcu : Continuous (fun s : ℝ ↦ h1ValueL (wₙ n s.toNNReal)) :=
        h1ValueL.continuous.comp
          ((isClassicalDampedWaveOrbit_iff.mp (hspec_n n).1).1.comp continuous_real_toNNReal)
      have hcont_n : Continuous (fun s : ℝ ↦
          ∫ x : ℝ, a x * (h1ValueL (wₙ n s.toNNReal) x) ^ 2) := by
        simpa only [sq, mul_assoc] using continuous_integral_weight_mul_L2 ha.continuous.measurable
          ha₂_pos.le ha_le hcu hcu
      exact hcont_n.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hnorm_u : ‖h1ValueL (wₙ n s.toNNReal)‖ ≤ C_sg := by
        rw [hwₙ_eq]
        refine (h1ValueL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (WithLp.norm_fst_le
          (x := ((dampedWaveSemigroup V a hV ha s.toNNReal) (zₙ n)))).trans ?_
        have hop := ((dampedWaveSemigroup V a hV ha s.toNNReal).le_opNorm (zₙ n))
        have hsg_bd : ‖dampedWaveSemigroup V a hV ha s.toNNReal‖ ≤
            M_sg * Real.exp (max w_rate 0 * (T : ℝ)) := by
          rw [← (dampedWaveSemigroup V a hV ha).realOperator_coe]
          exact hgrowth.norm_le_mul_exp_max_zero_mul_of_le s.toNNReal.coe_nonneg
            (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        exact hop.trans (mul_le_mul hsg_bd (hB ⟨n, rfl⟩) (norm_nonneg _)
          (mul_nonneg (zero_le_one.trans hgrowth.one_le) (Real.exp_nonneg _)))
      have habs := abs_integral_weight_mul_le ha.continuous.measurable ha₂_pos.le ha_le
        (h1ValueL (wₙ n s.toNNReal)) (h1ValueL (wₙ n s.toNNReal))
      have hsq_eq : (∫ x : ℝ, a x * (h1ValueL (wₙ n s.toNNReal) x) ^ 2) =
          ∫ x : ℝ, a x * h1ValueL (wₙ n s.toNNReal) x * h1ValueL (wₙ n s.toNNReal) x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [Real.norm_eq_abs, hsq_eq]
      exact habs.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg (h1ValueL (wₙ n s.toNNReal))]) ha₂_pos.le)
    · refine Eventually.of_forall fun s ↦ ?_
      have hlim_us : Tendsto (fun n : ℕ ↦ h1ValueL (wₙ n s.toNNReal)) atTop
          (𝓝 (h1ValueL (u s.toNNReal))) := by
        simp_rw [hwₙ_eq, hu_state]
        exact (h1ValueL.continuous.comp ((WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2)
          (Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
          (dampedWaveSemigroup V a hV ha s.toNNReal).continuous)).tendsto z |>.comp hz_lim
      have hlim_sq := (tendsto_integral_weight_mul_L2 ha.continuous.measurable ha₂_pos.le
        ha_le hlim_us hlim_us)
      have hsq_eq : ∀ y : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
          (∫ x : ℝ, a x * (h1ValueL (y s.toNNReal) x) ^ 2) =
            ∫ x : ℝ, a x * h1ValueL (y s.toNNReal) x * h1ValueL (y s.toNNReal) x := fun y ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      simp_rw [hsq_eq]
      exact hlim_sq
  exact le_of_tendsto_of_tendsto' (hG_lim T) ((hG_lim t₀).add (hint_lim.const_mul C₃))
    happrox_bound

end Papers.arxiv_2305_12666

end
