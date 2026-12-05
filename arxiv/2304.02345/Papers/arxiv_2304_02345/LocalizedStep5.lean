module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.ConstantOneIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Localized Step 5 (`\eqref{eq step5}`)

Proof of the localized Step 5 inequality (`\eqref{eq step5}`, Section 2, lines 149–158) of
Lars Becker, *Sharp Fourier extension for functions with localized support on the circle*
(`arXiv:2304.02345`).

## Main declarations

- `Papers.arxiv_2304_02345.localized_step5_ineq`

## Source correspondence

In `main.tex`:
- Section 2 (`\eqref{eq step5}`, lines 149–158): `localized_step5_ineq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2304_02345

/-- **Localized Step 5** (`\eqref{eq step5}`, `arXiv:2304.02345`, Section 2, lines 149–158):
for `0 ≤ ε ≤ 1 / 20`, `ε' = √(3 / 8) ε`, and every bounded measurable nonnegative antipodal
function `h : ℝ → ℝ` supported in `(-ε', ε') + π ℤ`,
`∫_{(0, 2π)³} (a(θ) - 1) ρ(‖sumThree θ‖) h(θ₀) h(θ₁) h(θ₂) dθ ≤`
`((∫_0^{2π} h) / (2π))³ ∫_{(0, 2π)³} (a(θ) - 1) ρ(‖sumThree θ‖) dθ`. -/
theorem localized_step5_ineq {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_m : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hh_anti : ∀ θ, h (θ + Real.pi) = h θ)
    (hh_bdd : ∀ θ, h θ ≤ M)
    (hh_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → h θ = 0) :
    (∫ θ in cube2Pi3,
      radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)) ≤
      ((∫ θ in Ioo 0 (2 * Real.pi), h θ) / (2 * Real.pi)) ^ 3 *
        ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖ := by
  have hh_2pi : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ ↦ by
    rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, hh_anti, hh_anti]
  have heps_lt_half : epsilonPrime ε < Real.pi / 2 := by
    have heps_le : epsilonPrime ε ≤ epsilonPrime (1 / 20) := by
      rw [epsilonPrime_def, epsilonPrime_def]
      exact mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg _)
    have hsq_le : Real.sqrt (3 / 8) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 : epsilonPrime (1 / 20) ≤ 1 / 20 := by
      rw [epsilonPrime_def]; nlinarith
    linarith [Real.pi_gt_three]
  -- 1D folding identity for `2π`-periodic `F`:
  -- `∫_{Ioo 0 (2π)} F(θ) h(θ) = ∫_{Ioo (-ε') ε'} (F(θ) + F(θ + π)) h(θ)`
  have hfold_1d : ∀ (F : ℝ → ℝ), Measurable F → (∀ θ, |F θ| ≤ 500) →
      (∀ θ, F (θ + 2 * Real.pi) = F θ) →
      (∫ θ in Ioo 0 (2 * Real.pi), F θ * h θ) =
        ∫ θ in Ioo (-epsilonPrime ε) (epsilonPrime ε), (F θ + F (θ + Real.pi)) * h θ := by
    intro F hFm hFb hF_per
    have hint_F_gen : ∀ (G : ℝ → ℝ), Measurable G → (∀ θ, |G θ| ≤ 500) →
        ∀ a b : ℝ, IntegrableOn (fun θ : ℝ ↦ G θ * h θ) (Ioo a b) volume := by
      intro G hGm hGb a b
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        ((hGm.mul hh_m).aestronglyMeasurable) (500 * M) (ae_of_all _ fun θ ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn θ)]
      exact mul_le_mul (hGb θ) (hh_bdd θ) (hh_nn θ) (by norm_num)
    have hint_F : ∀ a b : ℝ, IntegrableOn (fun θ : ℝ ↦ F θ * h θ) (Ioo a b) volume :=
      hint_F_gen F hFm hFb
    have hsplit_pi : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
        (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
      rw [ae_eq_set]; constructor
      · refine measure_mono_null (fun θ hθ ↦ ?_) (measure_singleton Real.pi)
        simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hθ ⊢
        rcases hθ with ⟨⟨h0, h2⟩, h1, h3⟩
        exact Set.mem_singleton_iff.mpr
          (le_antisymm (h3.resolve_right (not_le.mpr h2)) (h1.resolve_left (not_le.mpr h0)))
      · refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
        simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false] at hθ ⊢
        rcases hθ with ⟨⟨h0, hp⟩ | ⟨hp, h2⟩, hnot⟩
        · exact hnot ⟨h0, by linarith [Real.pi_pos]⟩
        · exact hnot ⟨by linarith [Real.pi_pos], h2⟩
    rw [setIntegral_congr_set hsplit_pi,
      setIntegral_union (Set.disjoint_left.mpr fun θ (h1 : θ ∈ Ioo 0 Real.pi)
        (h2 : θ ∈ Ioo Real.pi (2 * Real.pi)) ↦ lt_asymm h1.2 h2.1)
        measurableSet_Ioo (hint_F 0 Real.pi) (hint_F Real.pi (2 * Real.pi))]
    have himg : (· + Real.pi) '' Ioo (0 : ℝ) Real.pi = Ioo Real.pi (2 * Real.pi) := by
      ext β; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
    have hmp := measurePreserving_add_right (volume : Measure ℝ) Real.pi
    have hemb := (Homeomorph.addRight Real.pi).measurableEmbedding
    have hpre : (· + Real.pi) ⁻¹' Ioo Real.pi (2 * Real.pi) = Ioo (0 : ℝ) Real.pi := by
      rw [← himg]
      exact (Homeomorph.addRight Real.pi).injective.preimage_image _
    have hp2 : (∫ θ in Ioo Real.pi (2 * Real.pi), F θ * h θ) =
        ∫ θ in Ioo 0 Real.pi, F (θ + Real.pi) * h θ := by
      have h1 : ∫ θ in Ioo Real.pi (2 * Real.pi),
            F θ * h θ ∂(Measure.map (· + Real.pi) volume) =
          ∫ θ in (· + Real.pi) ⁻¹' Ioo Real.pi (2 * Real.pi),
            F (θ + Real.pi) * h (θ + Real.pi) :=
        hemb.setIntegral_map _ _
      rw [hmp.map_eq, hpre] at h1
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [hh_anti θ]
    have hint_Fpi : IntegrableOn (fun θ : ℝ ↦ F (θ + Real.pi) * h θ) (Ioo 0 Real.pi) volume :=
      hint_F_gen (fun θ ↦ F (θ + Real.pi)) (hFm.comp (measurable_id.add measurable_const))
        (fun θ ↦ hFb (θ + Real.pi)) 0 Real.pi
    rw [hp2, ← integral_add (hint_F 0 Real.pi) hint_Fpi]
    have hcongr_add : (∫ θ in Ioo 0 Real.pi, (F θ * h θ + F (θ + Real.pi) * h θ)) =
        ∫ θ in Ioo 0 Real.pi, (F θ + F (θ + Real.pi)) * h θ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hcongr_add]
    by_cases hε_pos : 0 < ε
    · have heps_pos : 0 < epsilonPrime ε := epsilonPrime_pos hε_pos
      have heps_lt_pi : epsilonPrime ε < Real.pi := by linarith [Real.pi_gt_three]
      have hsplit_3 : (Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume]
          (Ioo 0 (epsilonPrime ε) ∪ (Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε) ∪
            Ioo (Real.pi - epsilonPrime ε) Real.pi) : Set ℝ) := by
        rw [ae_eq_set]; constructor
        · refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union, not_or, not_and_or, not_lt,
            not_le, mem_empty_iff_false] at hθ ⊢
          rcases hθ with ⟨⟨h0, hpi⟩, h1, h2, h3⟩
          have hge1 : epsilonPrime ε ≤ θ := h1.resolve_left (not_le.mpr h0)
          have hgt2 : Real.pi - epsilonPrime ε < θ := h2.resolve_left (not_lt.mpr hge1)
          rcases h3 with h3a | h3b
          · exact not_lt.mpr h3a hgt2
          · exact not_lt.mpr h3b hpi
        · refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Icc, mem_empty_iff_false] at hθ ⊢
          rcases hθ with ⟨⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hnot⟩ <;>
            exact hnot ⟨by linarith, by linarith⟩
      have hdisj1 : Disjoint (Ioo (0 : ℝ) (epsilonPrime ε))
          (Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε) ∪
            Ioo (Real.pi - epsilonPrime ε) Real.pi) :=
        Set.disjoint_left.mpr fun θ (h1 : θ ∈ Ioo 0 (epsilonPrime ε)) h2 ↦ by
          rcases h2 with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> linarith [h1.2, heps_lt_half]
      have hdisj2 : Disjoint (Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε))
          (Ioo (Real.pi - epsilonPrime ε) Real.pi) :=
        Set.disjoint_left.mpr fun θ ⟨_, h1b⟩
          (h2 : θ ∈ Ioo (Real.pi - epsilonPrime ε) Real.pi) ↦
          not_lt_of_ge h1b h2.1
      have hint_G : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ →
          IntegrableOn (fun θ : ℝ ↦ (F θ + F (θ + Real.pi)) * h θ) s volume := by
        intro s _ hs
        have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
        have hm_Fpi : Measurable fun θ : ℝ ↦ (F θ + F (θ + Real.pi)) * h θ :=
          ((hFm.add (hFm.comp (measurable_id.add measurable_const))).mul hh_m)
        refine MemLp.integrable one_le_two
          (MemLp.of_bound hm_Fpi.aestronglyMeasurable (1000 * M) (ae_of_all _ fun θ ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn θ)]
        have hb2 : |F θ + F (θ + Real.pi)| ≤ 1000 :=
          (abs_add_le _ _).trans (by linarith [hFb θ, hFb (θ + Real.pi)])
        exact mul_le_mul hb2 (hh_bdd θ) (hh_nn θ) (by norm_num)
      have hv1 : volume (Ioo (0 : ℝ) (epsilonPrime ε)) < ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      have hv2 : volume (Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε)) < ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hv3 : volume (Ioo (Real.pi - epsilonPrime ε) Real.pi) < ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      rw [setIntegral_congr_set hsplit_3,
        setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioo)
          (hint_G _ measurableSet_Ioo hv1)
          ((hint_G _ measurableSet_Icc hv2).union (hint_G _ measurableSet_Ioo hv3)),
        setIntegral_union hdisj2 measurableSet_Ioo
          (hint_G _ measurableSet_Icc hv2) (hint_G _ measurableSet_Ioo hv3)]
      have hmid0 : (∫ θ in Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε),
          (F θ + F (θ + Real.pi)) * h θ) = 0 := by
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun θ ↦ ?_)
        by_cases hθ : θ ∈ Icc (epsilonPrime ε) (Real.pi - epsilonPrime ε)
        · have hh0 : h θ = 0 := hh_supp θ fun ⟨k, hk⟩ ↦ by
            rcases le_or_gt k 0 with hk0 | hk1
            · have hk_le : (k : ℝ) * Real.pi ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) Real.pi_pos.le
              have : epsilonPrime ε ≤ θ - (k : ℝ) * Real.pi := by linarith [hθ.1]
              rw [abs_of_nonneg (by linarith)] at hk; linarith
            · have hk_ge : Real.pi ≤ (k : ℝ) * Real.pi := by
                have : (1 : ℝ) ≤ (k : ℝ) := Int.cast_one_le_of_pos hk1
                nlinarith [Real.pi_pos]
              rw [abs_of_nonpos (by linarith [hθ.2])] at hk; linarith [hθ.2]
          simp [hθ, hh0]
        · simp [hθ]
      have himg_neg : (· + Real.pi) '' Ioo (-epsilonPrime ε) 0 =
          Ioo (Real.pi - epsilonPrime ε) Real.pi := by
        ext β; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
      have hpre_neg : (· + Real.pi) ⁻¹' Ioo (Real.pi - epsilonPrime ε) Real.pi =
          Ioo (-epsilonPrime ε) 0 := by
        rw [← himg_neg]
        exact (Homeomorph.addRight Real.pi).injective.preimage_image _
      have hright : (∫ θ in Ioo (Real.pi - epsilonPrime ε) Real.pi,
          (F θ + F (θ + Real.pi)) * h θ) =
          ∫ θ in Ioo (-epsilonPrime ε) 0, (F θ + F (θ + Real.pi)) * h θ := by
        have h1 : ∫ θ in Ioo (Real.pi - epsilonPrime ε) Real.pi,
              (F θ + F (θ + Real.pi)) * h θ ∂(Measure.map (· + Real.pi) volume) =
            ∫ θ in (· + Real.pi) ⁻¹' Ioo (Real.pi - epsilonPrime ε) Real.pi,
              (F (θ + Real.pi) + F (θ + Real.pi + Real.pi)) * h (θ + Real.pi) :=
          hemb.setIntegral_map _ _
        rw [hmp.map_eq, hpre_neg] at h1
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        rw [hh_anti θ, show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring, hF_per,
          add_comm (F _)]
      rw [hmid0, zero_add, hright, add_comm]
      have hsplit_eps : (Ioo (-epsilonPrime ε) (epsilonPrime ε) : Set ℝ) =ᵐ[volume]
          (Ioo (-epsilonPrime ε) 0 ∪ Ioo 0 (epsilonPrime ε) : Set ℝ) := by
        rw [ae_eq_set]; constructor
        · refine measure_mono_null (fun θ hθ ↦ ?_) (measure_singleton (0 : ℝ))
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hθ ⊢
          rcases hθ with ⟨⟨h0, h2⟩, h1, h3⟩
          exact Set.mem_singleton_iff.mpr
            (le_antisymm (h3.resolve_right (not_le.mpr h2)) (h1.resolve_left (not_le.mpr h0)))
        · refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false] at hθ ⊢
          rcases hθ with ⟨⟨h0, hp⟩ | ⟨hp, h2⟩, hnot⟩
          · exact hnot ⟨h0, by linarith⟩
          · exact hnot ⟨by linarith, h2⟩
      have hv_neg : volume (Ioo (-epsilonPrime ε) (0 : ℝ)) < ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      rw [setIntegral_congr_set hsplit_eps,
        setIntegral_union (Set.disjoint_left.mpr fun θ (h1 : θ ∈ Ioo (-epsilonPrime ε) 0)
          (h2 : θ ∈ Ioo 0 (epsilonPrime ε)) ↦ lt_asymm h1.2 h2.1)
          measurableSet_Ioo (hint_G _ measurableSet_Ioo hv_neg) (hint_G _ measurableSet_Ioo hv1)]
    · have hε_eq : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε0
      subst hε_eq
      have heps0 : epsilonPrime 0 = 0 := by simp [epsilonPrime_def]
      rw [heps0, neg_zero, Ioo_self, setIntegral_empty,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun θ ↦ ?_)
      by_cases hθ : θ ∈ Ioo (0 : ℝ) Real.pi
      · have hh0 : h θ = 0 := hh_supp θ fun ⟨k, hk⟩ ↦ by
          rw [heps0] at hk; exact not_lt.mpr (abs_nonneg _) hk
        simp [hθ, hh0]
      · simp [hθ]
  -- Apply `hfold_1d` to `F = 1`: `∫_{Ioo (-ε') ε'} h θ = (1 / 2) * ∫_{Ioo 0 (2π)} h θ`
  have hh_fold_1 : (∫ θ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h θ) =
      (1 / 2 : ℝ) * ∫ θ in Ioo 0 (2 * Real.pi), h θ := by
    have h1 := hfold_1d (fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num) (fun _ ↦ rfl)
    simp only [one_mul] at h1
    have h2 : (∫ θ in Ioo (-epsilonPrime ε) (epsilonPrime ε), (1 + 1 : ℝ) * h θ) =
        2 * ∫ θ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h θ := by
      have heq : (fun θ : ℝ ↦ (1 + 1 : ℝ) * h θ) = fun θ : ℝ ↦ 2 * h θ := by ext; ring
      rw [heq, integral_const_mul]
    rw [h2] at h1
    linarith
  -- Apply `hfold_1d` sequentially to the 3D integral on `cube2Pi3`
  have hsum_m : Measurable sumThree := by
    have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
      funext sumThree_def
    rw [heq]; fun_prop
  have hK_m : Measurable (fun θ : Fin 3 → ℝ ↦ radialKernelWeight ‖sumThree θ‖) :=
    measurable_radialKernelWeight.comp (continuous_norm.measurable.comp hsum_m)
  have hprod_m : Measurable (fun θ : Fin 3 → ℝ ↦
      radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)) :=
    ((hK_m.mul (hh_m.comp (measurable_pi_apply 0))).mul
      (hh_m.comp (measurable_pi_apply 1))).mul (hh_m.comp (measurable_pi_apply 2))
  have hprod_int : IntegrableOn (fun θ : Fin 3 → ℝ ↦
      radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)) cube2Pi3 volume := by
    have : IsFiniteMeasure (volume.restrict cube2Pi3) := ⟨by
      rw [Measure.restrict_apply_univ, cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound hprod_m.aestronglyMeasurable
      (500 * M ^ 3) (ae_of_all _ fun θ ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (hh_nn (θ 0)), abs_of_nonneg (hh_nn (θ 1)), abs_of_nonneg (hh_nn (θ 2))]
    calc
      |radialKernelWeight ‖sumThree θ‖| * h (θ 0) * h (θ 1) * h (θ 2)
        ≤ 500 * M * M * M :=
          mul_le_mul (mul_le_mul (mul_le_mul (abs_radialKernelWeight_le _) (hh_bdd _) (hh_nn _)
            (by norm_num)) (hh_bdd _) (hh_nn _) (by positivity))
            (hh_bdd _) (hh_nn _) (by positivity)
      _ = 500 * M ^ 3 := by ring
  -- Convert `cube2Pi3` integral to iterated integral on `Ioo 0 (2 * Real.pi)`
  have hcube_iter : (∫ θ in cube2Pi3,
      radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)) =
      ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi),
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ * h t₁ * h t₂ * h t₃ := by
    have hae_c : (cube2Pi3 : Set (Fin 3 → ℝ)) =ᵐ[volume]
        (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)) :=
      cube2Pi3_ae_eq_Ioo.symm
    rw [setIntegral_congr_set hae_c]
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
    have he3_mp : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
    have he3_eq : ∀ θ : Fin 3 → ℝ, e3 θ = (θ 0, θ 1, θ 2) := fun _ ↦ rfl
    have he3_img : e3 '' (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)) =
        Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) := by
      ext ⟨t₁, t₂, t₃⟩
      simp only [mem_image, Set.mem_pi, mem_univ, true_implies, mem_prod, mem_Ioo, he3_eq]
      constructor
      · rintro ⟨θ, hθ, h_eq⟩
        have ht1 : θ 0 = t₁ := congrArg Prod.fst h_eq
        have ht2 : θ 1 = t₂ := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h_eq
        have ht3 : θ 2 = t₃ := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h_eq
        rw [← ht1, ← ht2, ← ht3]
        exact ⟨hθ 0, hθ 1, hθ 2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨![t₁, t₂, t₃], fun i ↦ by fin_cases i <;> assumption, ?_⟩
        rfl
    have he3_pre : e3.symm ⁻¹' (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)) =
        Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) := by
      rw [← he3_img, e3.preimage_symm]
    have h_e3_int : (∫ θ in (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)),
          radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)) =
        ∫ p in Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)),
          radialKernelWeight ‖sumThree (e3.symm p)‖ * h (e3.symm p 0) *
            h (e3.symm p 1) * h (e3.symm p 2) ∂(volume.prod (volume.prod volume)) := by
      have hmp_symm := he3_mp.symm
      have h1 : ∫ θ in (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)),
            radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2)
            ∂(Measure.map e3.symm (volume.prod (volume.prod volume))) =
          ∫ p in e3.symm ⁻¹' (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)),
            radialKernelWeight ‖sumThree (e3.symm p)‖ * h (e3.symm p 0) *
              h (e3.symm p 1) * h (e3.symm p 2) ∂(volume.prod (volume.prod volume)) :=
        e3.symm.measurableEmbedding.setIntegral_map _ _
      rwa [hmp_symm.map_eq, he3_pre] at h1
    have hprod_int_oo : IntegrableOn (fun θ : Fin 3 → ℝ ↦
        radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2))
        (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set cube2Pi3_ae_eq_Ioo.symm]
      exact hprod_int
    have h_int_pre : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
        radialKernelWeight ‖sumThree (e3.symm p)‖ * h (e3.symm p 0) *
          h (e3.symm p 1) * h (e3.symm p 2))
        (Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)))
        (volume.prod (volume.prod volume)) := by
      have hmp_symm := he3_mp.symm
      have h_int_map : IntegrableOn (fun θ : Fin 3 → ℝ ↦
          radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2))
          (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi))
          (Measure.map e3.symm (volume.prod (volume.prod volume))) := by
        rwa [hmp_symm.map_eq]
      have h1 := (e3.symm.measurableEmbedding.integrableOn_map_iff (f := fun θ : Fin 3 → ℝ ↦
          radialKernelWeight ‖sumThree θ‖ * h (θ 0) * h (θ 1) * h (θ 2))).mp h_int_map
      rwa [he3_pre] at h1
    rw [h_e3_int, setIntegral_prod _ h_int_pre]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
    have h23_int : IntegrableOn (fun q : ℝ × ℝ ↦
        radialKernelWeight ‖sumThree (e3.symm (t₁, q))‖ * h (e3.symm (t₁, q) 0) *
          h (e3.symm (t₁, q) 1) * h (e3.symm (t₁, q) 2))
        (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) (volume.prod volume) := by
      have heq23 : (fun q : ℝ × ℝ ↦
          radialKernelWeight ‖sumThree (e3.symm (t₁, q))‖ * h (e3.symm (t₁, q) 0) *
            h (e3.symm (t₁, q) 1) * h (e3.symm (t₁, q) 2)) =
          fun q : ℝ × ℝ ↦
            radialKernelWeight ‖sumThree ![t₁, q.1, q.2]‖ * h t₁ * h q.1 * h q.2 := by
        ext q
        have hv : e3.symm (t₁, q) = ![t₁, q.1, q.2] := by ext i; fin_cases i <;> rfl
        rw [hv]; rfl
      rw [heq23, ← Measure.volume_eq_prod]
      have : IsFiniteMeasure
          (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo, sub_zero]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
      refine MemLp.integrable one_le_two
        (MemLp.of_bound ?_ (500 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
      · have hv : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
        exact (((hK_m.comp hv).mul measurable_const).mul
          (hh_m.comp measurable_fst)).mul (hh_m.comp measurable_snd) |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
        calc
          |radialKernelWeight ‖sumThree ![t₁, q.1, q.2]‖| * h t₁ * h q.1 * h q.2
            ≤ 500 * M * M * M :=
              mul_le_mul (mul_le_mul (mul_le_mul (abs_radialKernelWeight_le _) (hh_bdd _)
                (hh_nn _) (by norm_num)) (hh_bdd _) (hh_nn _) (by positivity))
                (hh_bdd _) (hh_nn _) (by positivity)
          _ = 500 * M ^ 3 := by ring
    rw [setIntegral_prod _ h23_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ ?_
    have hvec : e3.symm (t₁, t₂, t₃) = ![t₁, t₂, t₃] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  -- Fold `t₃`, `t₂`, `t₁` via `hfold_1d`
  have hK_1d : ∀ (a b : ℝ), Measurable (fun t : ℝ ↦ radialKernelWeight ‖sumThree ![a, b, t]‖) :=
    fun a b ↦ hK_m.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact measurable_const; exact measurable_const; exact measurable_id])
  have hK_per3 : ∀ a b t : ℝ,
      radialKernelWeight ‖sumThree ![a, b, t + 2 * Real.pi]‖ =
        radialKernelWeight ‖sumThree ![a, b, t]‖ := by
    intro a b t
    have hvec : sumThree ![a, b, t + 2 * Real.pi] = sumThree ![a, b, t] := by
      simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        circlePoint_add_two_pi]
    rw [hvec]
  rw [hcube_iter]
  -- Fold `t₃`
  have hfold_t3 : ∀ t₁ t₂ : ℝ,
      (∫ t₃ in Ioo 0 (2 * Real.pi),
        radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ * h t₁ * h t₂ * h t₃) =
      ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃ := by
    intro t₁ t₂
    have h1 : (∫ t₃ in Ioo 0 (2 * Real.pi),
        radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ * h t₁ * h t₂ * h t₃) =
        (h t₁ * h t₂) * ∫ t₃ in Ioo 0 (2 * Real.pi),
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ * h t₃ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [h1, hfold_1d _ (hK_1d t₁ t₂) (fun _ ↦ abs_radialKernelWeight_le _) (hK_per3 t₁ t₂),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  simp_rw [hfold_t3]
  -- Fold `t₂`
  have hfold_t2 : ∀ t₁ : ℝ,
      (∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃) =
      ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃ + Real.pi]‖) *
            h t₁ * h t₂ * h t₃ := by
    intro t₁
    -- Swap `t₂` and `t₃` by Fubini, fold `t₂` via `hfold_1d`, then swap back
    have hswap1 : (∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃) =
        ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), ∫ t₂ in Ioo 0 (2 * Real.pi),
          (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃ := by
      have hi_prod : Integrable (fun q : ℝ × ℝ ↦
          (radialKernelWeight ‖sumThree ![t₁, q.1, q.2]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.1, q.2 + Real.pi]‖) * h t₁ * h q.1 * h q.2)
          ((volume.restrict (Ioo 0 (2 * Real.pi))).prod
            (volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε)))) := by
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have : IsFiniteMeasure (volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        refine MemLp.integrable one_le_two
          (MemLp.of_bound ?_ (1000 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
        · have hv0 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2] :=
            measurable_pi_iff.mpr fun i ↦ by
              fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
          have hv1 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2 + Real.pi] :=
            measurable_pi_iff.mpr fun i ↦ by
              fin_cases i <;> [exact measurable_const; exact measurable_fst;
                exact measurable_snd.add measurable_const]
          exact (((((hK_m.comp hv0).add (hK_m.comp hv1)).mul measurable_const).mul
            (hh_m.comp measurable_fst)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
          have hb0 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.1, q.2]‖
          have hb1 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.1, q.2 + Real.pi]‖
          have hb : |radialKernelWeight ‖sumThree ![t₁, q.1, q.2]‖ +
              radialKernelWeight ‖sumThree ![t₁, q.1, q.2 + Real.pi]‖| ≤ 1000 :=
            (abs_add_le _ _).trans (by linarith)
          calc
            _ ≤ 1000 * M * M * M :=
              mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
                (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
            _ = 1000 * M ^ 3 := by ring
      exact integral_integral_swap hi_prod
    rw [hswap1]
    have hinner_t2 : ∀ t₃ : ℝ,
        (∫ t₂ in Ioo 0 (2 * Real.pi),
          (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃) =
        ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃ + Real.pi]‖) *
            h t₁ * h t₂ * h t₃ := by
      intro t₃
      let F2 : ℝ → ℝ := fun t₂ ↦
        (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
          radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) / 2
      have hF2_m : Measurable F2 := by
        dsimp only [F2]
        have hv0 : Measurable fun t₂ : ℝ ↦ ![t₁, t₂, t₃] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_id; exact measurable_const]
        have hv1 : Measurable fun t₂ : ℝ ↦ ![t₁, t₂, t₃ + Real.pi] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_id; exact measurable_const]
        exact ((hK_m.comp hv0).add (hK_m.comp hv1)).div_const 2
      have hF2_b : ∀ t₂, |F2 t₂| ≤ 500 := fun t₂ ↦ by
        dsimp only [F2]; rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hb0 := abs_radialKernelWeight_le ‖sumThree ![t₁, t₂, t₃]‖
        have hb1 := abs_radialKernelWeight_le ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖
        have h1 : |radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖| ≤ 1000 :=
          (abs_add_le _ _).trans (by linarith)
        exact div_le_of_le_mul₀ (by norm_num) (by norm_num) (by linarith)
      have hF2_per : ∀ t₂, F2 (t₂ + 2 * Real.pi) = F2 t₂ := fun t₂ ↦ by
        dsimp only [F2]
        have h1 : sumThree ![t₁, t₂ + 2 * Real.pi, t₃] = sumThree ![t₁, t₂, t₃] := by
          simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            circlePoint_add_two_pi]
        have h2 : sumThree ![t₁, t₂ + 2 * Real.pi, t₃ + Real.pi] =
            sumThree ![t₁, t₂, t₃ + Real.pi] := by
          simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            circlePoint_add_two_pi]
        rw [h1, h2]
      have h_eq1 : (∫ t₂ in Ioo 0 (2 * Real.pi),
          (radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
            radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖) * h t₁ * h t₂ * h t₃) =
          (2 * h t₁ * h t₃) * ∫ t₂ in Ioo 0 (2 * Real.pi), F2 t₂ * h t₂ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦ ?_
        dsimp only [F2]; ring
      rw [h_eq1, hfold_1d F2 hF2_m hF2_b hF2_per, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦ ?_
      dsimp only [F2]; ring
    simp_rw [hinner_t2]
    have hi_prod2 : Integrable (fun q : ℝ × ℝ ↦
        (radialKernelWeight ‖sumThree ![t₁, q.2, q.1]‖ +
          radialKernelWeight ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖ +
          radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1]‖ +
          radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1 + Real.pi]‖) * h t₁ * h q.2 * h q.1)
        ((volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε))).prod
          (volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε)))) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (2000 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
      · have hv0 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.2, q.1] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_snd; exact measurable_fst]
        have hv1 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.2, q.1 + Real.pi] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_snd;
              exact measurable_fst.add measurable_const]
        have hv2 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.2 + Real.pi, q.1] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_snd.add measurable_const;
              exact measurable_fst]
        have hv3 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.2 + Real.pi, q.1 + Real.pi] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_snd.add measurable_const;
              exact measurable_fst.add measurable_const]
        have hm_sum : Measurable fun q : ℝ × ℝ ↦
            radialKernelWeight ‖sumThree ![t₁, q.2, q.1]‖ +
              radialKernelWeight ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖ +
              radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1]‖ +
              radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1 + Real.pi]‖ :=
          (((hK_m.comp hv0).add (hK_m.comp hv1)).add (hK_m.comp hv2)).add (hK_m.comp hv3)
        exact (((hm_sum.mul measurable_const).mul
          (hh_m.comp measurable_snd)).mul (hh_m.comp measurable_fst)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
        have hb0 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.2, q.1]‖
        have hb1 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖
        have hb2 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.2 + Real.pi, q.1]‖
        have hb3 := abs_radialKernelWeight_le ‖sumThree ![t₁, q.2 + Real.pi, q.1 + Real.pi]‖
        have hb01 : |radialKernelWeight ‖sumThree ![t₁, q.2, q.1]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖| ≤ 1000 :=
          (abs_add_le _ _).trans (by linarith)
        have hb012 : |radialKernelWeight ‖sumThree ![t₁, q.2, q.1]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1]‖| ≤ 1500 :=
          (abs_add_le _ _).trans (by linarith)
        have hb : |radialKernelWeight ‖sumThree ![t₁, q.2, q.1]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2, q.1 + Real.pi]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1]‖ +
            radialKernelWeight ‖sumThree ![t₁, q.2 + Real.pi, q.1 + Real.pi]‖| ≤ 2000 :=
          (abs_add_le _ _).trans (by linarith)
        calc
          _ ≤ 2000 * M * M * M :=
            mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
              (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
          _ = 2000 * M ^ 3 := by ring
    exact integral_integral_swap hi_prod2
  simp_rw [hfold_t2]
  -- Fold `t₁` similarly: swap `(t₁, (t₂, t₃))` with `((t₂, t₃), t₁)`
  let μ_eps := volume.restrict (Ioo (-epsilonPrime ε) (epsilonPrime ε))
  have : IsFiniteMeasure μ_eps := ⟨by
    dsimp only [μ_eps]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let K4 : ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ t₃ ↦
    radialKernelWeight ‖sumThree ![t₁, t₂, t₃]‖ +
    radialKernelWeight ‖sumThree ![t₁, t₂, t₃ + Real.pi]‖ +
    radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃]‖ +
    radialKernelWeight ‖sumThree ![t₁, t₂ + Real.pi, t₃ + Real.pi]‖
  have hK4_m : Measurable (fun θ : Fin 3 → ℝ ↦ K4 (θ 0) (θ 1) (θ 2)) := by
    dsimp only [K4]
    have hv0 : Measurable fun θ : Fin 3 → ℝ ↦ ![θ 0, θ 1, θ 2] :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_pi_apply _
    have hv1 : Measurable fun θ : Fin 3 → ℝ ↦ ![θ 0, θ 1, θ 2 + Real.pi] :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_pi_apply 0; exact measurable_pi_apply 1;
          exact (measurable_pi_apply 2).add measurable_const]
    have hv2 : Measurable fun θ : Fin 3 → ℝ ↦ ![θ 0, θ 1 + Real.pi, θ 2] :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_pi_apply 0;
          exact (measurable_pi_apply 1).add measurable_const; exact measurable_pi_apply 2]
    have hv3 : Measurable fun θ : Fin 3 → ℝ ↦ ![θ 0, θ 1 + Real.pi, θ 2 + Real.pi] :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_pi_apply 0;
          exact (measurable_pi_apply 1).add measurable_const;
          exact (measurable_pi_apply 2).add measurable_const]
    exact (((hK_m.comp hv0).add (hK_m.comp hv1)).add (hK_m.comp hv2)).add (hK_m.comp hv3)
  have hK4_b : ∀ a b c, |K4 a b c| ≤ 2000 := fun a b c ↦ by
    dsimp only [K4]
    have hb0 := abs_radialKernelWeight_le ‖sumThree ![a, b, c]‖
    have hb1 := abs_radialKernelWeight_le ‖sumThree ![a, b, c + Real.pi]‖
    have hb2 := abs_radialKernelWeight_le ‖sumThree ![a, b + Real.pi, c]‖
    have hb3 := abs_radialKernelWeight_le ‖sumThree ![a, b + Real.pi, c + Real.pi]‖
    have hb01 : |radialKernelWeight ‖sumThree ![a, b, c]‖ +
        radialKernelWeight ‖sumThree ![a, b, c + Real.pi]‖| ≤ 1000 :=
      (abs_add_le _ _).trans (by linarith)
    have hb012 : |radialKernelWeight ‖sumThree ![a, b, c]‖ +
        radialKernelWeight ‖sumThree ![a, b, c + Real.pi]‖ +
        radialKernelWeight ‖sumThree ![a, b + Real.pi, c]‖| ≤ 1500 :=
      (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have hi_123 : Integrable (fun p : ℝ × ℝ × ℝ ↦ K4 p.1 p.2.1 p.2.2 * h p.1 * h p.2.1 * h p.2.2)
      ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (μ_eps.prod μ_eps)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (2000 * M ^ 3) (ae_of_all _ fun p ↦ ?_))
    · have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2] :=
        measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_fst; exact measurable_fst.comp measurable_snd;
            exact measurable_snd.comp measurable_snd]
      exact ((((hK4_m.comp hv).mul (hh_m.comp measurable_fst)).mul
        (hh_m.comp (measurable_fst.comp measurable_snd))).mul
        (hh_m.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
      calc
        _ ≤ 2000 * M * M * M :=
          mul_le_mul (mul_le_mul (mul_le_mul (hK4_b _ _ _) (hh_bdd _) (hh_nn _) (by norm_num))
            (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
        _ = 2000 * M ^ 3 := by ring
  have h_fold_1_full : (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        K4 t₁ t₂ t₃ * h t₁ * h t₂ * h t₃) =
      ∫ t₁ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
            (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃ := by
    have h1 : (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), K4 t₁ t₂ t₃ * h t₁ * h t₂ * h t₃) =
        ∫ q : ℝ × ℝ, (∫ t₁ in Ioo 0 (2 * Real.pi),
          K4 t₁ q.1 q.2 * h t₁ * h q.1 * h q.2) ∂(μ_eps.prod μ_eps) := by
      have hLHS : (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), K4 t₁ t₂ t₃ * h t₁ * h t₂ * h t₃) =
          ∫ t₁ in Ioo 0 (2 * Real.pi),
            ∫ q : ℝ × ℝ, K4 t₁ q.1 q.2 * h t₁ * h q.1 * h q.2 ∂(μ_eps.prod μ_eps) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
        have hi23 : Integrable (fun q : ℝ × ℝ ↦ K4 t₁ q.1 q.2 * h t₁ * h q.1 * h q.2)
            (μ_eps.prod μ_eps) := by
          refine MemLp.integrable one_le_two
            (MemLp.of_bound ?_ (2000 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
          · have hv : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2] :=
              measurable_pi_iff.mpr fun i ↦ by
                fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
            exact ((((hK4_m.comp hv).mul measurable_const).mul
              (hh_m.comp measurable_fst)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
            calc
              _ ≤ 2000 * M * M * M :=
                mul_le_mul (mul_le_mul (mul_le_mul (hK4_b _ _ _) (hh_bdd _) (hh_nn _) (by norm_num))
                  (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
              _ = 2000 * M ^ 3 := by ring
        rw [integral_prod _ hi23]
      rw [hLHS]
      exact integral_integral_swap hi_123
    have hinner1 : ∀ q : ℝ × ℝ,
        (∫ t₁ in Ioo 0 (2 * Real.pi), K4 t₁ q.1 q.2 * h t₁ * h q.1 * h q.2) =
        ∫ t₁ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          (K4 t₁ q.1 q.2 + K4 (t₁ + Real.pi) q.1 q.2) * h t₁ * h q.1 * h q.2 := by
      intro q
      let F1 : ℝ → ℝ := fun t₁ ↦ K4 t₁ q.1 q.2 / 4
      have hF1_m : Measurable F1 := by
        dsimp only [F1]
        have hv : Measurable fun t₁ : ℝ ↦ ![t₁, q.1, q.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_id; exact measurable_const; exact measurable_const]
        exact (hK4_m.comp hv).div_const 4
      have hF1_b : ∀ t₁, |F1 t₁| ≤ 500 := fun t₁ ↦ by
        dsimp only [F1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [hK4_b t₁ q.1 q.2]
      have hF1_per : ∀ t₁, F1 (t₁ + 2 * Real.pi) = F1 t₁ := fun t₁ ↦ by
        dsimp only [F1, K4]
        have hp : ∀ c d : ℝ, sumThree ![t₁ + 2 * Real.pi, c, d] = sumThree ![t₁, c, d] :=
          fun c d ↦ by
            simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              circlePoint_add_two_pi]
        rw [hp, hp, hp, hp]
      have he1 : (∫ t₁ in Ioo 0 (2 * Real.pi), K4 t₁ q.1 q.2 * h t₁ * h q.1 * h q.2) =
          (4 * h q.1 * h q.2) * ∫ t₁ in Ioo 0 (2 * Real.pi), F1 t₁ * h t₁ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
        dsimp only [F1]; ring
      rw [he1, hfold_1d F1 hF1_m hF1_b hF1_per, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      dsimp only [F1]; ring
    have hi_123' : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (K4 p.1 p.2.1 p.2.2 + K4 (p.1 + Real.pi) p.2.1 p.2.2) * h p.1 * h p.2.1 * h p.2.2)
        (μ_eps.prod (μ_eps.prod μ_eps)) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (4000 * M ^ 3) (ae_of_all _ fun p ↦ ?_))
      · have hv0 : Measurable fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_fst; exact measurable_fst.comp measurable_snd;
              exact measurable_snd.comp measurable_snd]
        have hv1 : Measurable fun p : ℝ × ℝ × ℝ ↦ ![p.1 + Real.pi, p.2.1, p.2.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_fst.add measurable_const;
              exact measurable_fst.comp measurable_snd; exact measurable_snd.comp measurable_snd]
        exact (((((hK4_m.comp hv0).add (hK4_m.comp hv1)).mul (hh_m.comp measurable_fst)).mul
          (hh_m.comp (measurable_fst.comp measurable_snd))).mul
          (hh_m.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
        have hb0 := hK4_b p.1 p.2.1 p.2.2
        have hb1 := hK4_b (p.1 + Real.pi) p.2.1 p.2.2
        have hb : |K4 p.1 p.2.1 p.2.2 + K4 (p.1 + Real.pi) p.2.1 p.2.2| ≤ 4000 :=
          (abs_add_le _ _).trans (by linarith)
        calc
          _ ≤ 4000 * M * M * M :=
            mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
              (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
          _ = 4000 * M ^ 3 := by ring
    rw [h1]
    simp_rw [hinner1]
    rw [← integral_integral_swap hi_123']
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
    have hi23' : Integrable (fun q : ℝ × ℝ ↦
        (K4 t₁ q.1 q.2 + K4 (t₁ + Real.pi) q.1 q.2) * h t₁ * h q.1 * h q.2)
        (μ_eps.prod μ_eps) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (4000 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
      · have hv0 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
        have hv1 : Measurable fun q : ℝ × ℝ ↦ ![t₁ + Real.pi, q.1, q.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
        exact (((((hK4_m.comp hv0).add (hK4_m.comp hv1)).mul measurable_const).mul
          (hh_m.comp measurable_fst)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
        have hb0 := hK4_b t₁ q.1 q.2
        have hb1 := hK4_b (t₁ + Real.pi) q.1 q.2
        have hb : |K4 t₁ q.1 q.2 + K4 (t₁ + Real.pi) q.1 q.2| ≤ 4000 :=
          (abs_add_le _ _).trans (by linarith)
        calc
          _ ≤ 4000 * M * M * M :=
            mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
              (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
          _ = 4000 * M ^ 3 := by ring
    exact integral_prod _ hi23'
  change (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), K4 t₁ t₂ t₃ * h t₁ * h t₂ * h t₃) ≤ _
  rw [h_fold_1_full]
  let C_const : ℝ := ((2 * Real.pi) ^ 3)⁻¹ * ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖
  have hC_ge : 78 / 10 ≤ C_const := integral_radialKernelWeight_ge
  have hC_nn : 0 ≤ C_const := by linarith
  have hpt_oct : ∀ t₁ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∀ t₂ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∀ t₃ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃ ≤
        (8 * C_const) * (h t₁ * h t₂ * h t₃) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have havg := radialKernelWeight_octant_avg_le hε
      (abs_le.mpr ⟨ht₁.1.le, ht₁.2.le⟩)
      (abs_le.mpr ⟨ht₂.1.le, ht₂.2.le⟩)
      (abs_le.mpr ⟨ht₃.1.le, ht₃.2.le⟩)
    have h8 : K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃ ≤ 8 * C_const := by
      dsimp only [K4]; linarith
    have hhhh : 0 ≤ h t₁ * h t₂ * h t₃ :=
      mul_nonneg (mul_nonneg (hh_nn t₁) (hh_nn t₂)) (hh_nn t₃)
    calc
      (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃
        = (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * (h t₁ * h t₂ * h t₃) := by ring
      _ ≤ (8 * C_const) * (h t₁ * h t₂ * h t₃) := mul_le_mul_of_nonneg_right h8 hhhh
  have hi_1d : IntegrableOn h (Ioo (-epsilonPrime ε) (epsilonPrime ε)) volume :=
    MemLp.integrable one_le_two (MemLp.of_bound hh_m.aestronglyMeasurable M
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn t)]; exact hh_bdd t))
  have hmono_3 : ∀ t₁ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∀ t₂ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃) ≤
      (8 * C_const) * h t₁ * h t₂ * ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃ := by
    intro t₁ ht₁ t₂ ht₂
    have hi_lhs :
        IntegrableOn (fun t₃ ↦ (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃)
          (Ioo (-epsilonPrime ε) (epsilonPrime ε)) volume := by
      have hv0 : Measurable fun t₃ : ℝ ↦ ![t₁, t₂, t₃] :=
        measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_const; exact measurable_const; exact measurable_id]
      have hv1 : Measurable fun t₃ : ℝ ↦ ![t₁ + Real.pi, t₂, t₃] :=
        measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_const; exact measurable_const; exact measurable_id]
      have hm_lhs : Measurable fun t₃ : ℝ ↦
          (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃ :=
        ((((hK4_m.comp hv0).add (hK4_m.comp hv1)).mul measurable_const).mul
          measurable_const).mul hh_m
      refine MemLp.integrable one_le_two
        (MemLp.of_bound hm_lhs.aestronglyMeasurable (4000 * M ^ 3) (ae_of_all _ fun t₃ ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
      have hb0 := hK4_b t₁ t₂ t₃
      have hb1 := hK4_b (t₁ + Real.pi) t₂ t₃
      have hb : |K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃| ≤ 4000 :=
        (abs_add_le _ _).trans (by linarith)
      calc
        _ ≤ 4000 * M * M * M :=
          mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
            (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
        _ = 4000 * M ^ 3 := by ring
    have h1 := setIntegral_mono_on hi_lhs (hi_1d.const_mul ((8 * C_const) * (h t₁ * h t₂)))
      measurableSet_Ioo fun t₃ ht₃ ↦ by
        simpa [mul_assoc] using hpt_oct t₁ ht₁ t₂ ht₂ t₃ ht₃
    rw [integral_const_mul] at h1
    linarith [show ((8 * C_const) * (h t₁ * h t₂)) *
        ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃ =
        (8 * C_const) * h t₁ * h t₂ * ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃ by ring]
  have hi23_of_t₁ : ∀ t₁ : ℝ, Integrable (fun q : ℝ × ℝ ↦
      (K4 t₁ q.1 q.2 + K4 (t₁ + Real.pi) q.1 q.2) * h t₁ * h q.1 * h q.2)
      (μ_eps.prod μ_eps) := by
    intro t₁
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (4000 * M ^ 3) (ae_of_all _ fun q ↦ ?_))
    · have hv0 : Measurable fun q : ℝ × ℝ ↦ ![t₁, q.1, q.2] :=
        measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
      have hv1 : Measurable fun q : ℝ × ℝ ↦ ![t₁ + Real.pi, q.1, q.2] :=
        measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_const; exact measurable_fst; exact measurable_snd]
      exact (((((hK4_m.comp hv0).add (hK4_m.comp hv1)).mul measurable_const).mul
        (hh_m.comp measurable_fst)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
      have hb0 := hK4_b t₁ q.1 q.2
      have hb1 := hK4_b (t₁ + Real.pi) q.1 q.2
      have hb : |K4 t₁ q.1 q.2 + K4 (t₁ + Real.pi) q.1 q.2| ≤ 4000 :=
        (abs_add_le _ _).trans (by linarith)
      calc
        _ ≤ 4000 * M * M * M :=
          mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
            (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
        _ = 4000 * M ^ 3 := by ring
  have hmono_2 : ∀ t₁ ∈ Ioo (-epsilonPrime ε) (epsilonPrime ε),
      (∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
          (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃) ≤
      (8 * C_const) * h t₁ *
        (∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₂) *
        (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃) := by
    intro t₁ ht₁
    have h2 := setIntegral_mono_on (hi23_of_t₁ t₁).integral_prod_left
      ((hi_1d.const_mul ((8 * C_const) * h t₁)).mul_const
        (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃))
      measurableSet_Ioo fun t₂ ht₂ ↦ by
        simpa [mul_assoc] using hmono_3 t₁ ht₁ t₂ ht₂
    rw [integral_mul_const, integral_const_mul] at h2
    linarith [show ((8 * C_const) * h t₁ * ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₂) *
        (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃) =
        (8 * C_const) * h t₁ * (∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₂) *
        (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃) by ring]
  have hi_lhs1 : Integrable (fun t₁ ↦ ∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
      ∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε),
        (K4 t₁ t₂ t₃ + K4 (t₁ + Real.pi) t₂ t₃) * h t₁ * h t₂ * h t₃) μ_eps := by
    have hi123 : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (K4 p.1 p.2.1 p.2.2 + K4 (p.1 + Real.pi) p.2.1 p.2.2) * h p.1 * h p.2.1 * h p.2.2)
        (μ_eps.prod (μ_eps.prod μ_eps)) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (4000 * M ^ 3) (ae_of_all _ fun p ↦ ?_))
      · have hv0 : Measurable fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_fst; exact measurable_fst.comp measurable_snd;
              exact measurable_snd.comp measurable_snd]
        have hv1 : Measurable fun p : ℝ × ℝ × ℝ ↦ ![p.1 + Real.pi, p.2.1, p.2.2] :=
          measurable_pi_iff.mpr fun i ↦ by
            fin_cases i <;> [exact measurable_fst.add measurable_const;
              exact measurable_fst.comp measurable_snd; exact measurable_snd.comp measurable_snd]
        exact (((((hK4_m.comp hv0).add (hK4_m.comp hv1)).mul (hh_m.comp measurable_fst)).mul
          (hh_m.comp (measurable_fst.comp measurable_snd))).mul
          (hh_m.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _), abs_of_nonneg (hh_nn _)]
        have hb0 := hK4_b p.1 p.2.1 p.2.2
        have hb1 := hK4_b (p.1 + Real.pi) p.2.1 p.2.2
        have hb : |K4 p.1 p.2.1 p.2.2 + K4 (p.1 + Real.pi) p.2.1 p.2.2| ≤ 4000 :=
          (abs_add_le _ _).trans (by linarith)
        calc
          _ ≤ 4000 * M * M * M :=
            mul_le_mul (mul_le_mul (mul_le_mul hb (hh_bdd _) (hh_nn _) (by norm_num))
              (hh_bdd _) (hh_nn _) (by positivity)) (hh_bdd _) (hh_nn _) (by positivity)
          _ = 4000 * M ^ 3 := by ring
    exact hi123.integral_prod_left.congr (ae_of_all _ fun t₁ ↦ by
      dsimp only
      rw [integral_prod _ (hi23_of_t₁ t₁)])
  have hmono_1 := setIntegral_mono_on hi_lhs1
    (((hi_1d.const_mul (8 * C_const)).mul_const
      (∫ t₂ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₂)).mul_const
      (∫ t₃ in Ioo (-epsilonPrime ε) (epsilonPrime ε), h t₃))
    measurableSet_Ioo fun t₁ ht₁ ↦ by
      simpa [mul_assoc] using hmono_2 t₁ ht₁
  rw [integral_mul_const, integral_mul_const, integral_const_mul, hh_fold_1] at hmono_1
  refine hmono_1.trans_eq ?_
  dsimp only [C_const]
  have h2pi_ne : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
  field_simp [h2pi_ne]
  ring

end Papers.arxiv_2304_02345
