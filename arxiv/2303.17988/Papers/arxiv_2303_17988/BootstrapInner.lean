module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.BootstrapHelpers

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Conditional Bootstrap CLT Along Deterministic Sample Sequences

This module proves the conditional bootstrap central limit theorem
(`tendstoInDistribution_bootstrap_slse_cond`) along any deterministic sample sequence
$(X_1, Y_1), (X_2, Y_2), \dots$ satisfying the almost-sure empirical and pilot-SLSE regularity
conditions established in `AsymptoticNormality`, `ResidualVariance`, `EmpiricalBounds`, and
`BootstrapHelpers`, supporting Theorem 2 (`\label{th:bootstrap_SLSE}`, `SLSE.tex` Appendix
lines 753--876).

## Main declarations

- `Papers.arxiv_2303_17988.tendstoInDistribution_bootstrap_slse_cond`: conditional bootstrap
  asymptotic normality along deterministic sample sequences satisfying the almost-sure empirical,
  pilot-slope, second-derivative, residual-variance, and kernel-moment regularity conditions.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:appendix}`, Proof of Theorem `\ref{th:bootstrap_SLSE}` (lines 753--876):
  `tendstoInDistribution_bootstrap_slse_cond`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Filter NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section Helpers

private lemma tendstoInDistribution_congr_eventually_boot {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} {X Y : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    (hX : TendstoInDistribution X l Z P P')
    (hY_meas : ∀ i, AEMeasurable (Y i) (P i))
    (hXY : ∀ᶠ i in l, X i =ᵐ[P i] Y i)
    (hW_meas : AEMeasurable W P'')
    (hZW : P''.map W = P'.map Z) :
    TendstoInDistribution Y l W P P'' where
  forall_aemeasurable := hY_meas
  aemeasurable_limit := hW_meas
  tendsto := by
    have hmap_ev : (fun i ↦ (⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ)) =ᶠ[l]
        fun i ↦ ⟨(P i).map (Y i), inferInstance⟩ :=
      hXY.mono fun i hi ↦ by simp [Measure.map_congr hi]
    have hlim_eq : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P''.map W, inferInstance⟩ := Subtype.ext hZW.symm
    exact hlim_eq ▸ hX.tendsto.congr' hmap_ev

private lemma measurable_bootstrap_integral_slse {n : ℕ} {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (x b : Fin n → ℝ) (t : ℝ) :
    Measurable (fun eStar : Fin n → ℝ ↦
      ∫ u in Set.Icc (0 : ℝ) 1,
        scaledKernel K h (t - u) * isotonicStepFun x (fun j ↦ b j + eStar j) u) := by
  have hK_meas : Measurable (fun u : ℝ ↦ scaledKernel K h (t - u)) :=
    (measurable_scaledKernel hK.continuous.measurable h).comp
      (measurable_const.sub measurable_id)
  have hjoint : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      scaledKernel K h (t - q.2) * isotonicStepFun q.1.1 q.1.2 q.2) :=
    (hK_meas.comp measurable_snd).mul measurable_isotonicStepFun_uncurry
  have hint_pair : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K h (t - u) * isotonicStepFun p.1 p.2 u) :=
    hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hshift : Measurable (fun eStar : Fin n → ℝ ↦ fun j : Fin n ↦ b j + eStar j) :=
    (continuous_pi fun j ↦ continuous_const.add (continuous_apply j)).measurable
  exact hint_pair.comp (measurable_const.prodMk hshift)

private lemma integral_scaledKernel_div_mul_sub {m : ℕ} {K g : ℝ → ℝ}
    (hK : IsSmoothSymmKernel K) {hn hh₀ t : ℝ} (hhn : 0 < hn) (hh₀_pos : 0 < hh₀)
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (x y b : Fin (m + 1) → ℝ) :
    (∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K hn (t - u) / g u) *
      (isotonicStepFun x b u - slse K hh₀ hh₀ x y u) * g u) =
    (∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * isotonicStepFun x b u) -
      ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * slse K hh₀ hh₀ x y u := by
  have hcongr : EqOn (fun u ↦ (scaledKernel K hn (t - u) / g u) *
        (isotonicStepFun x b u - slse K hh₀ hh₀ x y u) * g u)
      (fun u ↦ scaledKernel K hn (t - u) * isotonicStepFun x b u -
        scaledKernel K hn (t - u) * slse K hh₀ hh₀ x y u) (Set.Icc (0 : ℝ) 1) := fun u hu ↦ by
    dsimp only []
    have hgu : g u ≠ 0 := (hg_pos u hu).ne'
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hgu, mul_sub]
  have hK_cont : Continuous (fun u : ℝ ↦ scaledKernel K hn (t - u)) :=
    (hK.continuous.comp ((continuous_const.sub continuous_id).div_const _)).const_mul _
  have hf₀_int : IntegrableOn (fun u ↦ scaledKernel K hn (t - u) * slse K hh₀ hh₀ x y u)
      (Set.Icc (0 : ℝ) 1) volume := by
    let L : ℝ → ℝ := fun u ↦ slseInterior K hh₀ x y hh₀ + (u - hh₀) * slseDeriv K hh₀ x y hh₀ +
      (1 / 2 : ℝ) * (u - hh₀) ^ 2 * slseDeriv2 K hh₀ x y hh₀
    let R : ℝ → ℝ := fun u ↦ slseInterior K hh₀ x y (1 - hh₀) +
      (u - (1 - hh₀)) * slseDeriv K hh₀ x y (1 - hh₀) +
      (1 / 2 : ℝ) * (u - (1 - hh₀)) ^ 2 * slseDeriv2 K hh₀ x y (1 - hh₀)
    have hL : IntegrableOn (fun u ↦ scaledKernel K hn (t - u) * L u) (Set.Icc (0 : ℝ) 1) :=
      (hK_cont.mul (by fun_prop)).continuousOn.integrableOn_Icc
    have hM : IntegrableOn (fun u ↦ scaledKernel K hn (t - u) * slseInterior K hh₀ x y u)
        (Set.Icc (0 : ℝ) 1) :=
      (hK_cont.mul (continuous_slseInterior hK hh₀_pos x y)).continuousOn.integrableOn_Icc
    have hR : IntegrableOn (fun u ↦ scaledKernel K hn (t - u) * R u) (Set.Icc (0 : ℝ) 1) :=
      (hK_cont.mul (by fun_prop)).continuousOn.integrableOn_Icc
    have hMR : IntegrableOn (fun u ↦ if u ≤ 1 - hh₀ then
        scaledKernel K hn (t - u) * slseInterior K hh₀ x y u
      else scaledKernel K hn (t - u) * R u) (Set.Icc (0 : ℝ) 1) :=
      Integrable.piecewise measurableSet_Iic.nullMeasurableSet
        hM.integrable.integrableOn hR.integrable.integrableOn
    have hLMR : IntegrableOn (fun u ↦ if u < hh₀ then scaledKernel K hn (t - u) * L u else
        if u ≤ 1 - hh₀ then scaledKernel K hn (t - u) * slseInterior K hh₀ x y u
        else scaledKernel K hn (t - u) * R u) (Set.Icc (0 : ℝ) 1) :=
      Integrable.piecewise (measurableSet_Iio (a := hh₀)).nullMeasurableSet
        hL.integrable.integrableOn hMR.integrable.integrableOn
    refine hLMR.congr_fun (fun u _ ↦ ?_) measurableSet_Icc
    dsimp only []
    rw [slse_apply]
    split_ifs <;> simp only [L, R]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  exact integral_sub
    (f := fun u ↦ scaledKernel K hn (t - u) * isotonicStepFun x b u)
    (g := fun u ↦ scaledKernel K hn (t - u) * slse K hh₀ hh₀ x y u)
    ((integrable_scaledKernel_mul_isotonicStepFun hK hhn x b t).integrableOn) hf₀_int

private lemma abs_barPsi_sub_mul_diff_le {n : ℕ} (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a_win tlo thi b_win hn m_slope0 L_ψ η_boot u : ℝ}
    (ha0 : 0 ≤ a_win) (hat : a_win < tlo) (ht12 : tlo ≤ thi) (htb : thi < b_win) (hb1 : b_win ≤ 1)
    (hf₀_c_ab : ContinuousOn f₀ (Set.Icc a_win b_win))
    (hm : 0 < m_slope0 / 2)
    (hf₀_mono : ∀ v₁ v₂, a_win ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b_win →
      (m_slope0 / 2) * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ) (hη_nn : 0 ≤ η_boot)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a_win b_win, ∀ v₂ ∈ Set.Icc a_win b_win,
      |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc tlo thi → ψ w = 0)
    (hclose_str : ∀ w ∈ Set.Icc a_win b_win,
      |isotonicStepFun x y w - f₀ w| < ((m_slope0 / 2) / 2) * min (tlo - a_win) (b_win - thi))
    (hunif : ∀ w ∈ Set.Icc a_win b_win, |isotonicStepFun x y w - f₀ w| ≤ η_boot)
    (hhn : 0 < hn) :
    |(barPsi x y f₀ ψ u - ψ u) * (f₀ u - isotonicStepFun x y u)| ≤
      if a_win - hn < u ∧ u ≤ b_win then (L_ψ / (m_slope0 / 2)) * η_boot ^ 2 else 0 := by
  by_cases hi : u ∈ Set.Icc a_win b_win
  · have hmem_ioc : a_win - hn < u ∧ u ≤ b_win := ⟨by linarith [hi.1], hi.2⟩
    rw [ite_eq_left hmem_ioc]
    have hbar := abs_barPsi_sub_le x y ha0 hat ht12 htb hb1 hf₀_c_ab hm hf₀_mono
      hLψ hψ_lip hψ_supp hclose_str hi
    have hf_diff : |f₀ u - isotonicStepFun x y u| ≤ η_boot := by
      rw [abs_sub_comm]; exact hunif u hi
    rw [abs_mul]
    calc |barPsi x y f₀ ψ u - ψ u| * |f₀ u - isotonicStepFun x y u|
        ≤ ((L_ψ / (m_slope0 / 2)) * |isotonicStepFun x y u - f₀ u|) * η_boot :=
          mul_le_mul hbar hf_diff (abs_nonneg _) (by positivity)
      _ ≤ ((L_ψ / (m_slope0 / 2)) * η_boot) * η_boot := by gcongr; exact hunif u hi
      _ = (L_ψ / (m_slope0 / 2)) * η_boot ^ 2 := by ring
  · have hbar0 : barPsi x y f₀ ψ u = 0 :=
      barPsi_eq_zero_of_not_mem_Icc_of_close x y hat ht12 htb hf₀_mono hLψ hψ_lip hψ_supp
        hclose_str hi
    have hψ0 : ψ u = 0 := hψ_supp u fun hmem ↦
      hi ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [hbar0, hψ0, sub_zero, zero_mul, abs_zero]
    split_ifs <;> positivity

private lemma bootstrap_term2_bound {n : ℕ} (hn_pos_nat : 0 < n) (x_n : Fin n → ℝ)
    {f₀ fhatStar ψ g G : ℝ → ℝ}
    {a_win b_win t hn g_max M_f_win B_ψ_win L_ψ : ℝ}
    (hhab : a_win < b_win) (hab_sub_01 : Set.Icc a_win b_win ⊆ Set.Icc (0 : ℝ) 1)
    (hba4 : b_win - a_win = 4 * hn)
    (hMfw_nn : 0 ≤ M_f_win) (hBψw_nn : 0 ≤ B_ψ_win) (hLψ_nn : 0 ≤ L_ψ)
    (hg_max : 0 < g_max) (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ g_max)
    (hG_diff : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → G v - G u = ∫ z in u..v, g z)
    (hKS_n : ∀ z : ℝ,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x_n i ≤ z).card : ℝ) - G z| ≤
        (n : ℝ) ^ (-(9 / 20 : ℝ)))
    (hf0_mono_ab : MonotoneOn (fun u ↦ f₀ u - f₀ t) (Set.Icc a_win b_win))
    (hf0_sub_bd : ∀ u ∈ Set.Icc a_win b_win, |f₀ u - f₀ t| ≤ M_f_win)
    (hfhat_mono_ab : MonotoneOn (fun u ↦ fhatStar u - f₀ t) (Set.Icc a_win b_win))
    (hfhat_sub_bd : ∀ u ∈ Set.Icc a_win b_win, |fhatStar u - f₀ t| ≤ M_f_win)
    (hψn_a : ψ a_win = 0) (hψn_b : ψ b_win = 0)
    (hψn_zero : ∀ u, u ∉ Set.Icc a_win b_win → ψ u = 0)
    (hψ_bd_ab : ∀ u ∈ Set.Icc a_win b_win, |ψ u| ≤ B_ψ_win)
    (hψ_lip_ab : ∀ v₁ ∈ Set.Icc a_win b_win, ∀ v₂ ∈ Set.Icc a_win b_win,
      |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x_n i) * (f₀ (x_n i) - fhatStar (x_n i)) -
      ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f₀ u - fhatStar u) * g u| ≤
    2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
      (6 * B_ψ_win * M_f_win + M_f_win * L_ψ * (4 * hn))) := by
  have ha0 : 0 ≤ a_win := (hab_sub_01 ⟨le_rfl, hhab.le⟩).1
  have hb1 : b_win ≤ 1 := (hab_sub_01 ⟨hhab.le, le_rfl⟩).2
  have hG_eq : ∀ u v, a_win ≤ u → u ≤ v → v ≤ b_win → G v - G u = ∫ z in u..v, g z :=
    fun u v hau huv hvb ↦ hG_diff u v (ha0.trans hau) huv (hvb.trans hb1)
  have hemp_b1 := abs_emp_sub_integral_monotone_le hhab hMfw_nn hBψw_nn hLψ_nn hg_max.le
    (by positivity : 0 ≤ (n : ℝ) ^ (-(9 / 20 : ℝ))) hf0_mono_ab hf0_sub_bd hψn_a hψn_b
    hψn_zero hψ_bd_ab hψ_lip_ab (hg_cont.mono hab_sub_01)
    (fun u hu ↦ (hg_pos u (hab_sub_01 hu)).le) (fun u hu ↦ hg_bounds u (hab_sub_01 hu))
    hG_eq hn_pos_nat x_n (fun z _ ↦ hKS_n z)
  have hemp_b2 := abs_emp_sub_integral_monotone_le hhab hMfw_nn hBψw_nn hLψ_nn hg_max.le
    (by positivity : 0 ≤ (n : ℝ) ^ (-(9 / 20 : ℝ))) hfhat_mono_ab hfhat_sub_bd hψn_a
    hψn_b hψn_zero hψ_bd_ab hψ_lip_ab (hg_cont.mono hab_sub_01)
    (fun u hu ↦ (hg_pos u (hab_sub_01 hu)).le) (fun u hu ↦ hg_bounds u (hab_sub_01 hu))
    hG_eq hn_pos_nat x_n (fun z _ ↦ hKS_n z)
  have hint_01_eq_ab : ∀ F : ℝ → ℝ,
      (∫ u in Set.Icc (0 : ℝ) 1, ψ u * F u * g u) = ∫ u in a_win..b_win, ψ u * F u * g u := by
    intro F
    have hind : (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ ψ u * F u * g u) =
        (Set.Icc a_win b_win).indicator (fun u ↦ ψ u * F u * g u) := by
      ext u
      by_cases hu_ab : u ∈ Set.Icc a_win b_win
      · rw [Set.indicator_of_mem (hab_sub_01 hu_ab), Set.indicator_of_mem hu_ab]
      · rw [Set.indicator_of_notMem hu_ab]
        by_cases hu_01 : u ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu_01, hψn_zero u hu_ab, zero_mul, zero_mul]
        · rw [Set.indicator_of_notMem hu_01]
    rw [← integral_indicator measurableSet_Icc, hind, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhab.le]
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x_n i) * (f₀ (x_n i) - fhatStar (x_n i)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x_n i) * (f₀ (x_n i) - f₀ t)) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x_n i) * (fhatStar (x_n i) - f₀ t)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hψg_cont : ContinuousOn (fun u ↦ ψ u * g u) (Set.uIcc a_win b_win) := by
    rw [Set.uIcc_of_le hhab.le]
    have hψ_cont : ContinuousOn ψ (Set.Icc a_win b_win) := by
      intro z hz; rw [Metric.continuousWithinAt_iff]; intro δ hδ
      refine ⟨δ / (L_ψ + 1), div_pos hδ (by positivity), fun w hw hzw ↦ ?_⟩
      rw [Real.dist_eq] at hzw ⊢
      calc |ψ w - ψ z| ≤ L_ψ * |w - z| := hψ_lip_ab w hw z hz
        _ ≤ (L_ψ + 1) * |w - z| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L_ψ + 1) * (δ / (L_ψ + 1)) := mul_lt_mul_of_pos_left hzw (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    exact hψ_cont.mul (hg_cont.mono hab_sub_01)
  have hf1_int : IntervalIntegrable (fun u ↦ ψ u * (f₀ u - f₀ t) * g u)
      volume a_win b_win :=
    ((show MonotoneOn (fun u ↦ f₀ u - f₀ t) (Set.uIcc a_win b_win) by
        rwa [Set.uIcc_of_le hhab.le]).intervalIntegrable.mul_continuousOn hψg_cont).congr
      fun u _ ↦ by ring
  have hf2_int : IntervalIntegrable (fun u ↦ ψ u * (fhatStar u - f₀ t) * g u)
      volume a_win b_win :=
    ((show MonotoneOn (fun u ↦ fhatStar u - f₀ t) (Set.uIcc a_win b_win) by
        rwa [Set.uIcc_of_le hhab.le]).intervalIntegrable.mul_continuousOn hψg_cont).congr
      fun u _ ↦ by ring
  have hint_diff : (∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f₀ u - fhatStar u) * g u) =
      (∫ u in a_win..b_win, ψ u * (f₀ u - f₀ t) * g u) -
        (∫ u in a_win..b_win, ψ u * (fhatStar u - f₀ t) * g u) := by
    rw [hint_01_eq_ab (fun u ↦ f₀ u - fhatStar u),
      ← intervalIntegral.integral_sub hf1_int hf2_int]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hsum_eq, hint_diff,
    show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [hba4] at hemp_b1 hemp_b2
  linarith

private lemma bootstrap_term3_bound {n : ℕ} (hn_pos_nat : 0 < n)
    (x_n eStar : Fin n → ℝ) {f₀ ψ G : ℝ → ℝ}
    {t hn g_max m_slope0 L_ψ η_boot : ℝ}
    (hhn : 0 < hn) (ht_lo_pos : 0 < t - 3 * hn) (ht_hi_lt : t + 2 * hn < 1)
    (hm_slope0 : 0 < m_slope0) (hLψ_nn : 0 ≤ L_ψ) (hη_nn : 0 ≤ η_boot)
    (hf₀_c_ab : ContinuousOn f₀ (Set.Icc (t - 2 * hn) (t + 2 * hn)))
    (hf₀_mono : ∀ v₁ v₂, t - 2 * hn ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ t + 2 * hn →
      (m_slope0 / 2) * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hψ_lip : ∀ v₁ ∈ Set.Icc (t - 2 * hn) (t + 2 * hn),
      ∀ v₂ ∈ Set.Icc (t - 2 * hn) (t + 2 * hn), |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc (t - hn) (t + hn) → ψ w = 0)
    (hunif : ∀ w ∈ Set.Icc (t - 2 * hn) (t + 2 * hn),
      |isotonicStepFun x_n (fun j ↦ f₀ (x_n j) + eStar j) w - f₀ w| ≤ η_boot)
    (h2η : 2 * η_boot < (m_slope0 / 2) * hn)
    (hG_slope : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → G v - G u ≤ g_max * (v - u))
    (hKS_n : ∀ z : ℝ,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x_n i ≤ z).card : ℝ) - G z| ≤
        (n : ℝ) ^ (-(9 / 20 : ℝ))) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (barPsi x_n (fun j ↦ f₀ (x_n j) + eStar j) f₀ ψ (x_n i) - ψ (x_n i)) *
        (f₀ (x_n i) - isotonicStepFun x_n (fun j ↦ f₀ (x_n j) + eStar j) (x_n i))| ≤
    (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
      ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  let a_win : ℝ := t - 2 * hn
  let b_win : ℝ := t + 2 * hn
  let tlo : ℝ := t - hn
  let thi : ℝ := t + hn
  have hclose_str : ∀ w ∈ Set.Icc a_win b_win,
      |isotonicStepFun x_n (fun j ↦ f₀ (x_n j) + eStar j) w - f₀ w| <
        ((m_slope0 / 2) / 2) * min (tlo - a_win) (b_win - thi) := fun w hw ↦ by
    have h1 : tlo - a_win = hn := by dsimp [tlo, a_win]; ring
    have h2 : b_win - thi = hn := by dsimp [b_win, thi]; ring
    rw [h1, h2, min_self]
    exact (hunif w hw).trans_lt (by linarith)
  have hterm_i : ∀ i : Fin n,
      |(barPsi x_n (fun j ↦ f₀ (x_n j) + eStar j) f₀ ψ (x_n i) - ψ (x_n i)) *
          (f₀ (x_n i) - isotonicStepFun x_n (fun j ↦ f₀ (x_n j) + eStar j) (x_n i))| ≤
        if (a_win - hn < x_n i ∧ x_n i ≤ b_win) then
          (L_ψ / (m_slope0 / 2)) * η_boot ^ 2
        else 0 := fun i ↦
    abs_barPsi_sub_mul_diff_le (a_win := a_win) (tlo := tlo) (thi := thi) (b_win := b_win)
      x_n (fun j ↦ f₀ (x_n j) + eStar j)
      (by dsimp [a_win]; linarith) (by dsimp [a_win, tlo]; linarith)
      (by dsimp [tlo, thi]; linarith) (by dsimp [thi, b_win]; linarith)
      ht_hi_lt.le hf₀_c_ab (by positivity) hf₀_mono
      hLψ_nn hη_nn hψ_lip hψ_supp hclose_str hunif hhn
  have hcard :
      ((Finset.univ.filter (fun i : Fin n ↦ a_win - hn < x_n i ∧ x_n i ≤ b_win)).card : ℝ) ≤
      (n : ℝ) * (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) := by
    have han_h : 0 ≤ a_win - hn := by dsimp [a_win]; linarith
    have han_bn : a_win - hn ≤ b_win := by dsimp [a_win, b_win]; linarith
    have hc := card_mem_Ioc_le_of_cdf_dist (X := x_n)
      (G := G) hn_pos_nat han_bn (hKS_n (a_win - hn)) (hKS_n b_win)
    have hG := hG_slope (a_win - hn) b_win han_h han_bn ht_hi_lt.le
    have hdiff_eq : b_win - (a_win - hn) = 5 * hn := by dsimp [a_win, b_win]; ring
    rw [hdiff_eq] at hG
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if a_win - hn < x_n i ∧ x_n i ≤ b_win then
            (L_ψ / (m_slope0 / 2)) * η_boot ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * (((Finset.univ.filter (fun i : Fin n ↦
            a_win - hn < x_n i ∧ x_n i ≤ b_win)).card : ℝ) *
          ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) * (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)))) *
          ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (by positivity))
          (inv_nonneg.mpr hn_pos.le)
    _ = (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2) := by
        field_simp [hn_pos.ne']

private lemma bootstrap_not_E1_implies_E2 {n : ℕ} {K g G : ℝ → ℝ}
    (hK : IsSmoothSymmKernel K)
    {hn hh₀ t c β ε' : ℝ} (hn_pos_nat : 0 < n) (hhn : 0 < hn) (hh₀n : 0 < hh₀)
    (_hε' : 0 < ε')
    {g_min g_max B_ψ L_ψ_coef M₀ M₁ C_r : ℝ}
    (hg_min : 0 < g_min) (hg_max : 0 < g_max) (hB_pos : 0 < B_ψ) (hL_nn : 0 ≤ L_ψ_coef)
    (hCr_pos : 0 < C_r)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u ∧ g u ≤ g_max)
    (hG_zero : G 0 = 0)
    (hG_diff : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → G v - G u = ∫ z in u..v, g z)
    (hG_slope : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hψ_bd : ∀ t' h' u, 0 < h' → u ∈ Set.Icc (0 : ℝ) 1 →
      |scaledKernel K h' (t' - u) / g u| ≤ B_ψ / h')
    (hψ_lip : ∀ t' h', 0 < h' → ∀ v₁ v₂, v₁ ∈ Set.Ioo (0 : ℝ) 1 → v₂ ∈ Set.Ioo (0 : ℝ) 1 →
      |scaledKernel K h' (t' - v₁) / g v₁ - scaledKernel K h' (t' - v₂) / g v₂| ≤
        (L_ψ_coef / h' ^ 2 + L_ψ_coef / h') * |v₁ - v₂|)
    {a' a0 a1 b1 b0 b' m_slope0 L_f0 : ℝ}
    (ha'0_gt : 0 < a') (ha'a0 : a' < a0) (ha0a1 : a0 < a1) (ha1t : a1 < t)
    (htb1 : t < b1) (hb1b0 : b1 < b0) (hb0b' : b0 < b') (hb'1_lt : b' < 1)
    (hm_slope0 : 0 < m_slope0) (hLf0 : 0 ≤ L_f0)
    (hh₀_lo : hh₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - hh₀)
    (ht_lo_pos : 0 < t - 3 * hn) (ht_hi_lt : t + 2 * hn < 1)
    (ha1_lt : a1 < t - 2 * hn) (hb1_gt : t + 2 * hn < b1)
    (x_n y_n : Fin n → ℝ)
    (hIcc_n : ∀ j : Fin n, x_n j ∈ Set.Icc (0 : ℝ) 1)
    (hinj_n : Function.Injective x_n)
    (hKS_n : ∀ z : ℝ,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x_n i ≤ z).card : ℝ) - G z| ≤
        (n : ℝ) ^ (-(9 / 20 : ℝ)))
    (hsl_n :
      (∀ u ∈ Set.Icc a1 b1, ∀ v ∈ Set.Icc a1 b1,
        |slse K hh₀ hh₀ x_n y_n u - slse K hh₀ hh₀ x_n y_n v| ≤ 2 * L_f0 * |u - v|) ∧
      ∀ u v : ℝ, a1 ≤ u → u ≤ v → v ≤ b1 →
        (m_slope0 / 2) * (v - u) ≤ slse K hh₀ hh₀ x_n y_n v - slse K hh₀ hh₀ x_n y_n u)
    (hf_n : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |slse K hh₀ hh₀ x_n y_n u| ≤ (1 + 2 * M₀ + M₁) * C_r * √(Real.log ((n : ℝ) + 1)))
    (h2η :
      let L_iso := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      let δ_iso :=
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
      let η_boot :=
        (2 * L_f0) * ((((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          δ_iso
      2 * η_boot < (m_slope0 / 2) * hn)
    (hiso_margin :
      let L_iso := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      ((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) <
        g_min * min ((t - 2 * hn) - a1) (b1 - (t + 2 * hn)))
    (hstrict_den :
      0 < g_min * (min ((t - 2 * hn) - a1) (b1 - (t + 2 * hn)) / 2) -
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ)))
    (hstrict_dom :
      (g_max * hh₀ + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * ((1 + 2 * M₀ + M₁) * C_r * √(Real.log ((n : ℝ) + 1)))) ≤
        (g_min * (min ((t - 2 * hn) - a1) (b1 - (t + 2 * hn)) / 2) -
          2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          ((m_slope0 / 2) * (min ((t - 2 * hn) - a1) (b1 - (t + 2 * hn)) / 2)))
    (hbias_close :
      |(n : ℝ) ^ (2 / 5 : ℝ) *
          ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * slse K hh₀ hh₀ x_n y_n u) -
            slse K hh₀ hh₀ x_n y_n t) - β| < ε' / 2)
    (hrem_lt :
      let L_iso := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      let δ_iso :=
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
      let η_boot :=
        (2 * L_f0) * ((((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          δ_iso
      let K_blk := Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
      let M_max := Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
      let M_blk := √(6 * (M_max : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
      let L_ψ := L_ψ_coef / hn ^ 2 + L_ψ_coef / hn
      let M_f_win := 2 * (2 * L_f0) * hn + η_boot
      let B_ψ_win := B_ψ / hn
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((n : ℝ)⁻¹ * L_ψ * (2 * (4 * hn) + 3 * (K_blk : ℝ) * (η_boot / (m_slope0 / 2))) * M_blk +
          2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
            (6 * B_ψ_win * M_f_win + M_f_win * L_ψ * (4 * hn))) +
          (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
            ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2)) < ε' / 2)
    (eStar : Fin n → ℝ)
    (heStar :
      let f₀Hat := slse K hh₀ hh₀ x_n y_n
      ε' ≤ |(n : ℝ) ^ (2 / 5 : ℝ) *
        (((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K hn (t - u) / g u) *
            (isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) u - f₀Hat u) * g u) -
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            (scaledKernel K hn (t - x_n j) / g (x_n j)) * eStar j) +
        ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t)) - β|)
    (hnoise_all :
      let L_iso := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      let δ_iso :=
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
      ∀ i j : Fin n, i ≤ j → L_iso ≤ j.val - i.val + 1 →
        |blockAvg (eStar ∘ Tuple.sort x_n) i j| ≤ δ_iso) :
    let L_iso := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
    let δ_iso :=
      √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
    let η_boot :=
      (2 * L_f0) * ((((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
        δ_iso
    let K_blk := Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
    let M_max := Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
    let M_blk := √(6 * (M_max : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
    let L_ψ := L_ψ_coef / hn ^ 2 + L_ψ_coef / hn
    let f₀Hat := slse K hh₀ hh₀ x_n y_n
    let ψn : ℝ → ℝ := fun u ↦ scaledKernel K hn (t - u) / g u
    (∀ w ∈ Set.Icc (t - 2 * hn) (t + 2 * hn),
        |isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) w - f₀Hat w| ≤ η_boot) ∧
      (n : ℝ)⁻¹ * L_ψ * (2 * (4 * hn) + 3 * (K_blk : ℝ) * (η_boot / (m_slope0 / 2))) * M_blk <
        |(n : ℝ)⁻¹ * ∑ i : Fin n,
          (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) *
            eStar i| := by
  dsimp only []
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  let L_iso : ℕ := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  let δ_iso : ℝ :=
    √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
  let η_boot : ℝ :=
    (2 * L_f0) * ((((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
      δ_iso
  let K_blk : ℕ := Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let M_max : ℕ := Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let M_blk : ℝ := √(6 * (M_max : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
  let L_ψ : ℝ := L_ψ_coef / hn ^ 2 + L_ψ_coef / hn
  let M_f_win : ℝ := 2 * (2 * L_f0) * hn + η_boot
  let B_ψ_win : ℝ := B_ψ / hn
  let f₀Hat : ℝ → ℝ := slse K hh₀ hh₀ x_n y_n
  let ψn : ℝ → ℝ := fun u ↦ scaledKernel K hn (t - u) / g u
  let a_win : ℝ := t - 2 * hn
  let b_win : ℝ := t + 2 * hn
  let tlo : ℝ := t - hn
  let thi : ℝ := t + hn
  have hLiso_pos : 0 < L_iso := Nat.ceil_pos.mpr (by positivity)
  have hunif_iso : ∀ w ∈ Set.Icc a_win b_win,
      |isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) w - f₀Hat w| ≤ η_boot := by
    have hf₀_int_mono : MonotoneOn f₀Hat (Set.Icc hh₀ (1 - hh₀)) := by
      intro u hu v hv huv
      dsimp only [f₀Hat]
      rw [slse_eq_slseInterior_of_mem_Icc K x_n y_n hu,
        slse_eq_slseInterior_of_mem_Icc K x_n y_n hv]
      exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuous_slseInterior hK hh₀n x_n y_n).continuousOn
        (fun z _ ↦
          ((hasDerivAt_slseInterior hK hh₀n x_n y_n z).differentiableAt).differentiableWithinAt)
        (fun z _ ↦ by
          rw [(hasDerivAt_slseInterior hK hh₀n x_n y_n z).deriv]
          exact slseDeriv_nonneg hK hh₀n x_n y_n z)
        hu hv huv
    exact sup_isotonicStepFun_sub_le_of_interior_strict_monotone hn_pos_nat hLiso_pos
      x_n eStar (ha'0_gt.le.trans (ha'a0.le.trans ha0a1.le)) ha1_lt
      (by dsimp [a_win, b_win]; linarith)
      hb1_gt (hb1b0.le.trans (hb0b'.le.trans hb'1_lt.le)) hh₀n
      (hh₀_lo.trans (by linarith : a' / 2 ≤ a1 / 2))
      (hb1b0.le.trans (hb0b'.le.trans hh₀_hi)) hg_min
      (by positivity)
      ((abs_nonneg (slse K hh₀ hh₀ x_n y_n 0)).trans (hf_n 0 ⟨le_rfl, zero_le_one⟩))
      (by positivity) hIcc_n
      hf₀_int_mono hf_n (fun v₁ hv₁ v₂ hv₂ h12 ↦ hsl_n.2 v₁ v₂ hv₁.1 h12 hv₂.2)
      hsl_n.1 hG_zero
      (fun u v h0 huv hv1 ↦ hG_slope u v h0 huv hv1)
      (fun u _ ↦ hKS_n u) hiso_margin hstrict_den hstrict_dom hnoise_all
  refine ⟨hunif_iso, ?_⟩
  by_contra hnotE2; push Not at hnotE2
  let fhatStar : ℝ → ℝ := isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j)
  have hhab : a_win < b_win := by dsimp [a_win, b_win]; linarith
  have hab_sub_01 : Set.Icc a_win b_win ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨(by dsimp [a_win]; linarith : (0 : ℝ) ≤ a_win).trans hu.1, hu.2.trans ht_hi_lt.le⟩
  have hψn_zero : ∀ u, u ∉ Set.Icc a_win b_win → ψn u = 0 := fun u hu ↦ by
    have hnot : u ∉ Set.Icc tlo thi := fun hmem ↦
      hu ⟨by dsimp [a_win, tlo] at hmem ⊢; linarith [hmem.1],
          by dsimp [b_win, thi] at hmem ⊢; linarith [hmem.2]⟩
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hhn hnot, zero_div]
  have hψn_a : ψn a_win = 0 := by
    have hnot : a_win ∉ Set.Icc tlo thi := fun hmem ↦ by
      dsimp [a_win, tlo] at hmem; linarith [hmem.1]
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hhn hnot, zero_div]
  have hψn_b : ψn b_win = 0 := by
    have hnot : b_win ∉ Set.Icc tlo thi := fun hmem ↦ by
      dsimp [b_win, thi] at hmem; linarith [hmem.2]
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hhn hnot, zero_div]
  have hη_nn : 0 ≤ η_boot := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos_nat)
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    dsimp only [η_boot, δ_iso]; positivity
  have hMfw_nn : 0 ≤ M_f_win := by dsimp only [M_f_win]; positivity
  have hBψw_nn : 0 ≤ B_ψ_win := by dsimp only [B_ψ_win]; positivity
  have hLψ_nn : 0 ≤ L_ψ := by dsimp only [L_ψ]; positivity
  have hf0_win_bd : ∀ u ∈ Set.Icc a_win b_win,
      |f₀Hat u - f₀Hat t| ≤ 2 * (2 * L_f0) * hn := fun u hu ↦ by
    have hu_a1b1 : u ∈ Set.Icc a1 b1 := ⟨ha1_lt.le.trans hu.1, hu.2.trans hb1_gt.le⟩
    have ht_a1b1 : t ∈ Set.Icc a1 b1 := ⟨ha1t.le, htb1.le⟩
    have hlip : |f₀Hat u - f₀Hat t| ≤ 2 * L_f0 * |u - t| := hsl_n.1 u hu_a1b1 t ht_a1b1
    have hdist : |u - t| ≤ 2 * hn :=
      abs_le.mpr ⟨by dsimp [a_win] at hu; linarith [hu.1],
                  by dsimp [b_win] at hu; linarith [hu.2]⟩
    calc |f₀Hat u - f₀Hat t| ≤ (2 * L_f0) * |u - t| := hlip
      _ ≤ (2 * L_f0) * (2 * hn) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 * (2 * L_f0) * hn := by ring
  have hf0_sub_bd : ∀ u ∈ Set.Icc a_win b_win, |f₀Hat u - f₀Hat t| ≤ M_f_win := fun u hu ↦ by
    have h1 := hf0_win_bd u hu
    dsimp only [M_f_win]; linarith
  have hfhat_sub_bd : ∀ u ∈ Set.Icc a_win b_win, |fhatStar u - f₀Hat t| ≤ M_f_win := fun u hu ↦ by
    have h1 : |fhatStar u - f₀Hat u| ≤ η_boot := hunif_iso u hu
    have h2 : |f₀Hat u - f₀Hat t| ≤ 2 * (2 * L_f0) * hn := hf0_win_bd u hu
    have htri : |fhatStar u - f₀Hat t| ≤ |fhatStar u - f₀Hat u| + |f₀Hat u - f₀Hat t| := by
      rw [show fhatStar u - f₀Hat t = (fhatStar u - f₀Hat u) + (f₀Hat u - f₀Hat t) by ring]
      exact abs_add_le _ _
    dsimp only [M_f_win]; linarith
  have hψ_bd_ab : ∀ u ∈ Set.Icc a_win b_win, |ψn u| ≤ B_ψ_win := fun u hu ↦
    hψ_bd t hn u hhn (hab_sub_01 hu)
  have hψ_lip_ab : ∀ v₁ ∈ Set.Icc a_win b_win, ∀ v₂ ∈ Set.Icc a_win b_win,
      |ψn v₁ - ψn v₂| ≤ L_ψ * |v₁ - v₂| := fun v₁ hv₁ v₂ hv₂ ↦
    hψ_lip t hn hhn v₁ v₂
      ⟨lt_of_lt_of_le (by dsimp [a_win]; linarith) hv₁.1, hv₁.2.trans_lt ht_hi_lt⟩
      ⟨lt_of_lt_of_le (by dsimp [a_win]; linarith) hv₂.1, hv₂.2.trans_lt ht_hi_lt⟩
  have hf0_mono_ab : MonotoneOn (fun u ↦ f₀Hat u - f₀Hat t) (Set.Icc a_win b_win) :=
    fun u hu v hv huv ↦ by
      dsimp only []
      have hmono : (m_slope0 / 2) * (v - u) ≤ f₀Hat v - f₀Hat u :=
        hsl_n.2 u v (ha1_lt.le.trans hu.1) huv (hv.2.trans hb1_gt.le)
      have hnonneg : 0 ≤ (m_slope0 / 2) * (v - u) := by positivity
      linarith
  have hfhat_mono_ab : MonotoneOn (fun u ↦ fhatStar u - f₀Hat t) (Set.Icc a_win b_win) :=
    fun u _ v _ huv ↦ by
      dsimp only []
      have hmono : fhatStar u ≤ fhatStar v :=
        monotone_isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) huv
      linarith
  have hterm2_bd := bootstrap_term2_bound (f₀ := f₀Hat) (fhatStar := fhatStar) (ψ := ψn)
    (G := G) (a_win := a_win) (b_win := b_win) (t := t) (hn := hn)
    hn_pos_nat x_n hhab hab_sub_01 (by dsimp [a_win, b_win]; ring)
    hMfw_nn hBψw_nn hLψ_nn hg_max hg_cont hg_pos
    (fun u hu ↦ (hg_bounds u hu).2) hG_diff hKS_n hf0_mono_ab hf0_sub_bd hfhat_mono_ab
    hfhat_sub_bd hψn_a hψn_b hψn_zero hψ_bd_ab hψ_lip_ab
  have hterm3_bd :
      |(n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) *
          (f₀Hat (x_n i) - fhatStar (x_n i))| ≤
      (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
        ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2) := by
    have hf₀_c_ab : ContinuousOn f₀Hat (Set.Icc (t - 2 * hn) (t + 2 * hn)) := by
      intro u hu
      have hmem_int : u ∈ Set.Icc hh₀ (1 - hh₀) :=
        ⟨hh₀_lo.trans ((half_le_self ha'0_gt.le).trans
          (ha'a0.le.trans (ha0a1.le.trans (ha1_lt.le.trans hu.1)))),
         hu.2.trans (hb1_gt.le.trans (hb1b0.le.trans (hb0b'.le.trans hh₀_hi)))⟩
      have heq_on : EqOn f₀Hat (slseInterior K hh₀ x_n y_n)
          (Set.Icc hh₀ (1 - hh₀)) := fun w hw ↦
        slse_eq_slseInterior_of_mem_Icc K x_n y_n hw
      exact ((continuous_slseInterior hK hh₀n x_n y_n).continuousWithinAt.congr
        (fun w hw ↦ heq_on hw) (heq_on hmem_int)).mono (fun w hw ↦
          ⟨hh₀_lo.trans ((half_le_self ha'0_gt.le).trans
            (ha'a0.le.trans (ha0a1.le.trans (ha1_lt.le.trans hw.1)))),
           hw.2.trans (hb1_gt.le.trans (hb1b0.le.trans (hb0b'.le.trans hh₀_hi)))⟩)
    have hψ_supp_ab : ∀ w, w ∉ Set.Icc (t - hn) (t + hn) → ψn w = 0 := fun w hw ↦ by
      dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hhn hw, zero_div]
    exact bootstrap_term3_bound (f₀ := f₀Hat) (ψ := ψn) (G := G) hn_pos_nat x_n eStar
      hhn ht_lo_pos ht_hi_lt hm_slope0 hLψ_nn hη_nn hf₀_c_ab
      (fun v₁ v₂ h1 h12 h2 ↦ hsl_n.2 v₁ v₂ (ha1_lt.le.trans h1) h12 (h2.trans hb1_gt.le))
      hψ_lip_ab hψ_supp_ab hunif_iso h2η
      (fun u v h0 huv hv1 ↦ (hG_slope u v h0 huv hv1).2) hKS_n
  have hid := slse_decomposition_identity hinj_n f₀Hat ψn g eStar
  have hrem_abs :
      |(n : ℝ) ^ (2 / 5 : ℝ) *
          (((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K hn (t - u) / g u) *
              (isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) u - f₀Hat u) * g u) -
            (n : ℝ)⁻¹ * ∑ j : Fin n,
              (scaledKernel K hn (t - x_n j) / g (x_n j)) * eStar j) +
          ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t)) -
        (n : ℝ) ^ (2 / 5 : ℝ) *
          ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t)| ≤
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((n : ℝ)⁻¹ * L_ψ * (2 * (4 * hn) + 3 * (K_blk : ℝ) * (η_boot / (m_slope0 / 2))) * M_blk +
          2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
            (6 * B_ψ_win * M_f_win + M_f_win * L_ψ * (4 * hn))) +
          (5 * g_max * hn + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
            ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2)) := by
    have hrew : (n : ℝ) ^ (2 / 5 : ℝ) *
          (((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K hn (t - u) / g u) *
              (isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) u - f₀Hat u) * g u) -
            (n : ℝ)⁻¹ * ∑ j : Fin n,
              (scaledKernel K hn (t - x_n j) / g (x_n j)) * eStar j) +
          ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t)) -
        (n : ℝ) ^ (2 / 5 : ℝ) *
          ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t) =
        (n : ℝ) ^ (2 / 5 : ℝ) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) *
                eStar i +
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ψn (x_n i) * (f₀Hat (x_n i) - fhatStar (x_n i)) -
              ∫ u in Set.Icc (0 : ℝ) 1, ψn u * (f₀Hat u - fhatStar u) * g u) +
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) *
                (f₀Hat (x_n i) - fhatStar (x_n i))) := by
      dsimp only [fhatStar, ψn]; rw [hid]; ring
    rw [hrew, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
    have htri1 := abs_add_le
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) * eStar i +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ψn (x_n i) * (f₀Hat (x_n i) - fhatStar (x_n i)) -
          ∫ u in Set.Icc (0 : ℝ) 1, ψn u * (f₀Hat u - fhatStar u) * g u))
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) *
          (f₀Hat (x_n i) - fhatStar (x_n i)))
    have htri2 := abs_add_le
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi x_n (fun j ↦ f₀Hat (x_n j) + eStar j) f₀Hat ψn (x_n i) - ψn (x_n i)) * eStar i)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ψn (x_n i) * (f₀Hat (x_n i) - fhatStar (x_n i)) -
        ∫ u in Set.Icc (0 : ℝ) 1, ψn u * (f₀Hat u - fhatStar u) * g u)
    linarith
  have htri_tot := abs_add_le
    ((n : ℝ) ^ (2 / 5 : ℝ) *
        (((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K hn (t - u) / g u) *
            (isotonicStepFun x_n (fun j ↦ f₀Hat (x_n j) + eStar j) u - f₀Hat u) * g u) -
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            (scaledKernel K hn (t - x_n j) / g (x_n j)) * eStar j) +
        ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t)) -
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t))
    ((n : ℝ) ^ (2 / 5 : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K hn (t - u) * f₀Hat u) - f₀Hat t) - β)
  rw [sub_add_sub_cancel] at htri_tot
  dsimp only [f₀Hat] at htri_tot
  dsimp only [L_ψ, M_f_win, B_ψ_win, η_boot, δ_iso, L_iso, K_blk, M_max, M_blk] at hrem_abs hrem_lt
  linarith [heStar, hbias_close, hrem_abs, hrem_lt, htri_tot]

end Helpers

section ConditionalCLT

/-- Conditional bootstrap asymptotic normality (`\label{th:bootstrap_SLSE}`, Appendix lines
753--876) along any deterministic sample sequence $(x_n, y_n)$ satisfying the almost-sure empirical,
pilot-slope, second-derivative, residual-variance, and kernel-moment regularity conditions. -/
theorem tendstoInDistribution_bootstrap_slse_cond {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g G : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {x y : (n : ℕ) → Fin n → ℝ}
    {σ₀sq f₀''_t t c c₀ : ℝ}
    (hσ₀ : 0 < σ₀sq) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hM_g'_nn : 0 ≤ M_g')
    (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    {g_min g_max : ℝ} (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (hg_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u ∧ g u ≤ g_max)
    (hG_zero : G 0 = 0)
    (hG_diff : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → G v - G u = ∫ z in u..v, g z)
    (hG_slope : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    {B_ψ L_ψ_coef : ℝ} (hB_pos : 0 < B_ψ) (hL_nn : 0 ≤ L_ψ_coef)
    (hψ_bd : ∀ t' h' u, 0 < h' → u ∈ Set.Icc (0 : ℝ) 1 →
      |scaledKernel K h' (t' - u) / g u| ≤ B_ψ / h')
    (hψ_lip : ∀ t' h', 0 < h' → ∀ v₁ v₂, v₁ ∈ Set.Ioo (0 : ℝ) 1 → v₂ ∈ Set.Ioo (0 : ℝ) 1 →
      |scaledKernel K h' (t' - v₁) / g v₁ - scaledKernel K h' (t' - v₂) / g v₂| ≤
        (L_ψ_coef / h' ^ 2 + L_ψ_coef / h') * |v₁ - v₂|)
    {M₀ M₁ : ℝ} (_hM₀ : ∀ u, |K u| ≤ M₀) (_hM₁ : ∀ u, |deriv K u| ≤ M₁)
    {C_r : ℝ} (hCr_pos : 0 < C_r)
    {a' a0 a1 b1 b0 b' m_slope0 L_f0 : ℝ}
    (ha'0_gt : 0 < a') (ha'a0 : a' < a0) (ha0a1 : a0 < a1) (ha1t : a1 < t)
    (htb1 : t < b1) (hb1b0 : b1 < b0) (hb0b' : b0 < b') (hb'1_lt : b' < 1)
    (hm_slope0 : 0 < m_slope0) (hLf0 : 0 ≤ L_f0)
    {h h₀ : ℕ → ℝ} (hh_pos_all : ∀ n, 0 < h n) (hh₀_pos_all : ∀ n, 0 < h₀ n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    (hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n)
    (hh₀_zero : Tendsto h₀ atTop (𝓝 0))
    (_hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1))
    (hIccω : ∀ n (j : Fin n), x n j ∈ Set.Icc (0 : ℝ) 1)
    (hinjω : ∀ n, Function.Injective (x n))
    (hKSω : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x n i ≤ z).card : ℝ) - G z| ≤
        (n : ℝ) ^ (-(9 / 20 : ℝ)))
    (hslopeω : ∀ᶠ n : ℕ in atTop,
      (∀ u ∈ Set.Icc a1 b1, ∀ v ∈ Set.Icc a1 b1,
        |slse K (h₀ n) (h₀ n) (x n) (y n) u - slse K (h₀ n) (h₀ n) (x n) (y n) v| ≤
          2 * L_f0 * |u - v|) ∧
      ∀ u v : ℝ, a1 ≤ u → u ≤ v → v ≤ b1 →
        (m_slope0 / 2) * (v - u) ≤
          slse K (h₀ n) (h₀ n) (x n) (y n) v - slse K (h₀ n) (h₀ n) (x n) (y n) u)
    (hderiv2ω : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ 1 →
      |slseDeriv2 K (h₀ n) (x n) (y n) (t - h n * u) - f₀''_t| ≤ δ)
    (hvarω : Tendsto (fun n : ℕ ↦ slseResidualVar K (h₀ n) (x n) (y n)) atTop (𝓝 σ₀sq))
    (hpsi2ω : Tendsto (fun n : ℕ ↦
      h n * ((n : ℝ)⁻¹ * ∑ j : Fin n, (scaledKernel K (h n) (t - x n j) / g (x n j)) ^ 2))
      atTop (𝓝 ((g t)⁻¹ * ∫ u, K u ^ 2)))
    (hr_bd_ev : ∀ᶠ n : ℕ in atTop,
      ∀ j : Fin n, |centeredResidual K (h₀ n) (x n) (y n) j| ≤ C_r * √(Real.log ((n : ℝ) + 1)))
    (hf₀Hat_bd_ev : ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |slse K (h₀ n) (h₀ n) (x n) (y n) u| ≤
        (1 + 2 * M₀ + M₁) * C_r * √(Real.log ((n : ℝ) + 1)))
    (hsmall_t_ev : ∀ᶠ n : ℕ in atTop, h n < min t (1 - t))
    (hwin_boot_ev : ∀ᶠ n : ℕ in atTop,
      let L_iso : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      let δ_iso : ℕ → ℝ := fun n ↦
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
      let η_boot : ℕ → ℝ := fun n ↦
        (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          δ_iso n
      let K_blk : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
      let M_max : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
      0 < h n ∧ h n ≤ 1 / 2 ∧
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      0 < h₀ n ∧ h₀ n ≤ 1 / 2 ∧ h₀ n ≤ a' / 2 ∧ b' ≤ 1 - h₀ n ∧
      0 < t - 3 * h n ∧ t + 2 * h n < 1 ∧
      a1 < t - 2 * h n ∧ t + 2 * h n < b1 ∧
      2 * η_boot n < (m_slope0 / 2) * h n ∧
      ((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) <
        g_min * min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) ∧
      0 < g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) ∧
      (g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * ((1 + 2 * M₀ + M₁) * C_r * √(Real.log ((n : ℝ) + 1)))) ≤
        (g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
          2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          ((m_slope0 / 2) * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2)) ∧
      (n : ℝ) * (g_max * ((4 * h n) / (K_blk n : ℝ)) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) ≤
        (M_max n : ℝ))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal (asympBias K f₀''_t c)
        ⟨asympVar K σ₀sq (g t) c,
          (mul_pos (div_pos hσ₀ (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
            hK.integral_sq_pos).le⟩) P') :
    TendstoInDistribution
      (fun (m : ℕ) (eStar : Fin (m + 1) → ℝ) ↦
        let n := m + 1
        let f₀Hat := slse K (h₀ n) (h₀ n) (x n) (y n)
        (n : ℝ) ^ (2 / 5 : ℝ) *
          (slse K (h n) (h₀ n) (x n) (fun j ↦ f₀Hat (x n j) + eStar j) t - f₀Hat t))
      atTop Z
      (fun m : ℕ ↦
        let n := m + 1
        bootstrapSampleLaw (Fin n) (centeredResidual K (h₀ n) (x n) (y n)))
      P' := by
  have hgt_pos : 0 < g t := hg_pos t (Set.Ioo_subset_Icc_self ht)
  let v : ℝ := asympVar K σ₀sq (g t) c
  have hv_pos : 0 < v :=
    mul_pos (div_pos hσ₀ (mul_pos hc hgt_pos)) hK.integral_sq_pos
  let β : ℝ := asympBias K f₀''_t c
  let L_iso : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  let δ_iso : ℕ → ℝ := fun n ↦
    √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
  let η_boot : ℕ → ℝ := fun n ↦
    (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
      δ_iso n
  let K_blk : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let M_max : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let M_blk : ℕ → ℝ := fun n ↦
    √(6 * (M_max n : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
  let L_ψ : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  let M_f_win : ℕ → ℝ := fun n ↦ 2 * (2 * L_f0) * h n + η_boot n
  let B_ψ_win : ℕ → ℝ := fun n ↦ B_ψ / h n
  let rem_ub : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (2 / 5 : ℝ) *
      ((n : ℝ)⁻¹ * L_ψ n * (2 * (4 * h n) + 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2))) *
          M_blk n +
        2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
          (6 * B_ψ_win n * M_f_win n + M_f_win n * L_ψ n * (4 * h n))) +
        (5 * g_max * h n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          ((L_ψ n / (m_slope0 / 2)) * η_boot n ^ 2))
  have hrem_ub_zero : Tendsto rem_ub atTop (𝓝 0) :=
    tendsto_bootstrap_rem_ub_zero hB_pos hL_nn hg_min hg_max hLf0 hm_slope0 hCr_pos hc
      hh_pos hh_bounds
  let f₀Hat : (n : ℕ) → ℝ → ℝ := fun n u ↦ slse K (h₀ n) (h₀ n) (x n) (y n) u
  let r : (n : ℕ) → Fin n → ℝ := fun n j ↦ centeredResidual K (h₀ n) (x n) (y n) j
  let PBoot : (m : ℕ) → Measure (Fin (m + 1) → ℝ) := fun m ↦
    bootstrapSampleLaw (Fin (m + 1)) (r (m + 1))
  have hprob_boot : ∀ m : ℕ, IsProbabilityMeasure (PBoot m) := fun m ↦
    isProbabilityMeasure_bootstrapSampleLaw (Fin (m + 1)) (r (m + 1))
  have hprob_g0 : IsProbabilityMeasure (gaussianReal 0 ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨v, hv_pos.le⟩
  let M_r : ℕ → ℝ := fun n ↦ C_r * √(Real.log ((n : ℝ) + 1))
  let a : (n : ℕ) → Fin n → ℝ := fun n j ↦
    (n : ℝ) ^ (-(3 / 5 : ℝ)) * (scaledKernel K (h n) (t - x n j) / g (x n j))
  have hclt_boot := tendsto_bootstrap_linear_clt hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
    ht hc hσ₀ hCr_pos hh_pos hh_bounds hh_asymp hIccω
    (fun m ↦ sum_centeredResidual_eq_zero K (h₀ (m + 1)) (Nat.succ_pos m) (x (m + 1)) (y (m + 1)))
    hr_bd_ev hvarω hpsi2ω ⟨aemeasurable_id, Measure.map_id⟩
  have hbias_lim := tendsto_bootstrap_bias_term (f₀'' := fun _ ↦ f₀''_t) hK ht hc hh_pos hh_zero
    hh₀_pos hh₀_zero hh_asymp hderiv2ω
  let B_boot : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (2 / 5 : ℝ) *
      ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀Hat n u) - f₀Hat n t)
  let R_boot : (m : ℕ) → (Fin (m + 1) → ℝ) → ℝ := fun m eStar ↦
    let n := m + 1
    (n : ℝ) ^ (2 / 5 : ℝ) *
      (((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - u) / g u) *
          (isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) u - f₀Hat n u) * g u) -
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - x n j) / g (x n j)) * eStar j) +
      ((∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀Hat n u) - f₀Hat n t))
  have hR_boot_meas : ∀ m : ℕ, AEMeasurable (R_boot m) (PBoot m) := by
    intro m
    let n : ℕ := m + 1
    have hR_eq : R_boot m = fun eStar : Fin n → ℝ ↦
        (n : ℝ) ^ (2 / 5 : ℝ) *
          (((∫ u in Set.Icc (0 : ℝ) 1,
              scaledKernel K (h n) (t - u) *
                isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) u) -
            (∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀Hat n u)) -
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            (scaledKernel K (h n) (t - x n j) / g (x n j)) * eStar j) + B_boot n := by
      funext eStar
      dsimp only [R_boot, B_boot]
      rw [integral_scaledKernel_div_mul_sub hK (hh_pos_all n) (hh₀_pos_all n) hg_pos
        (x n) (y n) (fun j ↦ f₀Hat n (x n j) + eStar j)]
      ring
    rw [hR_eq]
    have h1 : Measurable (fun eStar : Fin n → ℝ ↦
        (∫ u in Set.Icc (0 : ℝ) 1,
          scaledKernel K (h n) (t - u) *
            isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) u) -
        ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀Hat n u) :=
      (measurable_bootstrap_integral_slse (h := h n) hK (x n)
        (fun j ↦ f₀Hat n (x n j)) t).sub measurable_const
    have h2 : Measurable (fun eStar : Fin n → ℝ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - x n j) / g (x n j)) * eStar j) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j))
    exact ((measurable_const.mul (h1.sub h2)).add measurable_const).aemeasurable
  have hR_boot_prob : ∀ ε' : ℝ, 0 < ε' →
      Tendsto (fun m : ℕ ↦ PBoot m {eStar | ε' < |R_boot m eStar - β|}) atTop (𝓝 0) := by
    rw [tendsto_prob_lt_iff_le]
    intro ε' hε'
    rw [tendsto_measure_zero_iff_tendsto_measureReal_zero]
    have htail_ev : ∀ᶠ m : ℕ in atTop,
        (PBoot m).real {eStar | ε' ≤ |R_boot m eStar - β|} ≤
          2 * (((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) +
            2 * (K_blk (m + 1) : ℝ) * ((M_max (m + 1) : ℝ) + 1) *
              (((m + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (7 : ℕ),
        (tendsto_add_atTop_nat 1).eventually hwin_boot_ev,
        (tendsto_add_atTop_nat 1).eventually hr_bd_ev,
        (tendsto_add_atTop_nat 1).eventually hf₀Hat_bd_ev,
        (tendsto_add_atTop_nat 1).eventually hKSω,
        (tendsto_add_atTop_nat 1).eventually hslopeω,
        (Metric.tendsto_nhds.mp (hbias_lim.comp (tendsto_add_atTop_nat 1))
          (ε' / 2) (half_pos hε')),
        (tendsto_order.mp (hrem_ub_zero.comp (tendsto_add_atTop_nat 1))).2
          (ε' / 2) (half_pos hε')] with
        m hm7 ⟨hhn, _, _, hhbd_u, hh₀n, _, hh₀_lo, hh₀_hi, ht_lo_pos, ht_hi_lt, ha1_lt, hb1_gt,
          h2η, hiso_margin, hstrict_den, hstrict_dom, hm_max_le⟩
        hr_n hf_n hKS_n hsl_n hbias_close hrem_lt
      let n : ℕ := m + 1
      have hn_pos_nat : 0 < n := Nat.succ_pos m
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      have hMr_nn : 0 ≤ M_r n := by dsimp only [M_r]; positivity
      let c_boot : ℝ≥0 := ⟨M_r n ^ 2, sq_nonneg _⟩
      have hcboot_pos : (0 : ℝ≥0) < c_boot := by
        exact_mod_cast (sq_pos_of_pos (by dsimp only [M_r]; positivity) : (0 : ℝ) < (c_boot : ℝ))
      have hboot_sub : ∀ k : Fin n,
          HasSubgaussianMGF (fun eStar : Fin n → ℝ ↦ eStar k) c_boot (PBoot m) := fun k ↦
        hasSubgaussianMGF_eval_bootstrapSampleLaw hMr_nn
          (sum_centeredResidual_eq_zero K (h₀ n) hn_pos_nat (x n) (y n)) hr_n k
      have hboot_indep : iIndepFun (fun (k : Fin n) (eStar : Fin n → ℝ) ↦ eStar k) (PBoot m) := by
        let μ0 : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype (r n) : Measure ℝ)
        have : IsProbabilityMeasure μ0 := inferInstance
        have hpi_boot : PBoot m = Measure.pi fun _ : Fin n ↦ μ0 :=
          bootstrapSampleLaw_eq_pi (Fin n) (r n)
        rw [hpi_boot]
        exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      have hLiso_pos : 0 < L_iso n := Nat.ceil_pos.mpr (by positivity)
      have hKblk_pos : 0 < K_blk n := Nat.ceil_pos.mpr (by positivity)
      have hMmax_pos : 0 < M_max n := Nat.ceil_pos.mpr (by positivity)
      have hδiso_nn : 0 ≤ δ_iso n := by dsimp only [δ_iso]; positivity
      have hη_nn : 0 ≤ η_boot n := by dsimp only [η_boot]; positivity
      have hMblk_nn : 0 ≤ M_blk n := by dsimp only [M_blk]; positivity
      let a_win : ℝ := t - 2 * h n
      let b_win : ℝ := t + 2 * h n
      let tlo : ℝ := t - h n
      let thi : ℝ := t + h n
      let ψn : ℝ → ℝ := fun u ↦ scaledKernel K (h n) (t - u) / g u
      let E₁ : Set (Fin n → ℝ) :=
        {eStar | ∃ i j : Fin n, i ≤ j ∧ L_iso n ≤ j.val - i.val + 1 ∧
          δ_iso n ≤ |(∑ k ∈ Finset.Icc i j, (eStar ∘ Tuple.sort (x n)) k) /
            ((j.val - i.val + 1 : ℕ) : ℝ)|}
      let E₂ : Set (Fin n → ℝ) :=
        {eStar | (∀ w ∈ Set.Icc a_win b_win,
            |isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) w - f₀Hat n w| ≤
              η_boot n) ∧
          (n : ℝ)⁻¹ * L_ψ n * (2 * (4 * h n) + 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2))) *
              M_blk n <
            |(n : ℝ)⁻¹ * ∑ i : Fin n,
              (barPsi (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) (f₀Hat n) ψn (x n i) -
                ψn (x n i)) * eStar i|}
      have hE1_bd : (PBoot m).real E₁ ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := by
        let σx := Tuple.sort (x n)
        have hperm_indep : iIndepFun (fun (k : Fin n) (eStar : Fin n → ℝ) ↦ eStar (σx k))
            (PBoot m) :=
          hboot_indep.precomp σx.injective
        have htail1 := measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF hLiso_pos
          hperm_indep (fun k ↦ hboot_sub (σx k)) hcboot_pos hδiso_nn
        have hexp1 : Real.exp (-(L_iso n : ℝ) * (δ_iso n) ^ 2 / (2 * (c_boot : ℝ))) ≤
            (n : ℝ) ^ (-3 : ℝ) := by
          have hL_ge : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (L_iso n : ℝ) := Nat.le_ceil _
          have hδ_sq : (δ_iso n) ^ 2 =
              6 * (M_r n) ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log (n : ℝ) := by
            dsimp only [δ_iso, M_r]
            rw [mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hlog_pos.le,
              ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
            norm_num
          have hnum_ge : 3 * Real.log (n : ℝ) ≤
              (L_iso n : ℝ) * (δ_iso n) ^ 2 / (2 * (c_boot : ℝ)) := by
            have hMr_pos : 0 < (c_boot : ℝ) := by
              change 0 < M_r n ^ 2; dsimp only [M_r]; positivity
            have hp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have h1 : (n : ℝ) ^ (2 / 3 : ℝ) * (δ_iso n) ^ 2 =
                6 * (M_r n) ^ 2 * Real.log (n : ℝ) := by
              rw [hδ_sq]
              calc (n : ℝ) ^ (2 / 3 : ℝ) *
                    (6 * (M_r n) ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log (n : ℝ))
                  = 6 * (M_r n) ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) *
                      Real.log (n : ℝ) := by ring
                _ = 6 * (M_r n) ^ 2 * Real.log (n : ℝ) := by rw [hp]; ring
            have h2 : 6 * (M_r n) ^ 2 * Real.log (n : ℝ) ≤ (L_iso n : ℝ) * (δ_iso n) ^ 2 := by
              rw [← h1]; exact mul_le_mul_of_nonneg_right hL_ge (sq_nonneg _)
            rw [le_div_iff₀ (by positivity)]
            change 3 * Real.log (n : ℝ) * (2 * M_r n ^ 2) ≤ (L_iso n : ℝ) * (δ_iso n) ^ 2
            linarith
          calc Real.exp (-(L_iso n : ℝ) * (δ_iso n) ^ 2 / (2 * (c_boot : ℝ)))
              ≤ Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by
                rw [neg_mul, neg_div]; exact neg_le_neg hnum_ge)
            _ = (n : ℝ) ^ (-3 : ℝ) := by
                rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
        have hpow_n2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        refine htail1.trans ?_
        calc 2 * (n : ℝ) ^ 2 * Real.exp (-(L_iso n : ℝ) * (δ_iso n) ^ 2 / (2 * (c_boot : ℝ)))
            ≤ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ) := by gcongr
          _ = 2 * (n : ℝ) ^ (-1 : ℝ) := by rw [mul_assoc, hpow_n2]
      have hE2_bd : (PBoot m).real E₂ ≤
          2 * (K_blk n : ℝ) * ((M_max n : ℝ) + 1) * (n : ℝ) ^ (-3 : ℝ) := by
        have hf₀_c_ab : ContinuousOn (f₀Hat n) (Set.Icc a_win b_win) := by
          intro u hu
          have hmem_int : u ∈ Set.Icc (h₀ n) (1 - h₀ n) :=
            ⟨hh₀_lo.trans ((half_le_self ha'0_gt.le).trans
              (ha'a0.le.trans (ha0a1.le.trans (ha1_lt.le.trans hu.1)))),
             hu.2.trans (hb1_gt.le.trans (hb1b0.le.trans (hb0b'.le.trans hh₀_hi)))⟩
          have heq_on : EqOn (f₀Hat n) (slseInterior K (h₀ n) (x n) (y n))
              (Set.Icc (h₀ n) (1 - h₀ n)) := fun w hw ↦
            slse_eq_slseInterior_of_mem_Icc K (x n) (y n) hw
          exact ((continuous_slseInterior hK hh₀n (x n) (y n)).continuousWithinAt.congr
            (fun w hw ↦ heq_on hw) (heq_on hmem_int)).mono (fun w hw ↦
              ⟨hh₀_lo.trans ((half_le_self ha'0_gt.le).trans
                (ha'a0.le.trans (ha0a1.le.trans (ha1_lt.le.trans hw.1)))),
               hw.2.trans (hb1_gt.le.trans (hb1b0.le.trans (hb0b'.le.trans hh₀_hi)))⟩)
        have hf₀_mono_ab : ∀ v₁ v₂, a_win ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b_win →
            (m_slope0 / 2) * (v₂ - v₁) ≤ f₀Hat n v₂ - f₀Hat n v₁ := fun v₁ v₂ h1 h12 h2 ↦
          hsl_n.2 v₁ v₂ (ha1_lt.le.trans h1) h12 (h2.trans hb1_gt.le)
        have hψ_lip_ab : ∀ v₁ ∈ Set.Icc a_win b_win, ∀ v₂ ∈ Set.Icc a_win b_win,
            |ψn v₁ - ψn v₂| ≤ L_ψ n * |v₁ - v₂| := fun v₁ hv₁ v₂ hv₂ ↦
          hψ_lip t (h n) hhn v₁ v₂
            ⟨lt_of_lt_of_le (by dsimp [a_win]; linarith) hv₁.1, hv₁.2.trans_lt ht_hi_lt⟩
            ⟨lt_of_lt_of_le (by dsimp [a_win]; linarith) hv₂.1, hv₂.2.trans_lt ht_hi_lt⟩
        have hψ_supp_ab : ∀ w, w ∉ Set.Icc tlo thi → ψn w = 0 := fun w hw ↦ by
          dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hhn hw, zero_div]
        have hη_sm : 2 * η_boot n < (m_slope0 / 2) * min (tlo - a_win) (b_win - thi) := by
          have h1 : tlo - a_win = h n := by dsimp [tlo, a_win]; ring
          have h2 : b_win - thi = h n := by dsimp [b_win, thi]; ring
          rw [h1, h2, min_self]; exact h2η
        have hblk_card : ∀ r_blk : Fin (K_blk n),
            let z : ℕ → ℝ := fun q ↦ a_win + (q : ℝ) * ((b_win - a_win) / (K_blk n : ℝ))
            (Finset.univ.filter
              (fun i : Fin n ↦ z r_blk.val < x n i ∧ x n i ≤ z (r_blk.val + 1))).card ≤
              M_max n := by
          intro r_blk z
          have hK_pos_r : (0 : ℝ) < K_blk n := Nat.cast_pos.mpr hKblk_pos
          have hz_mono : ∀ q₁ q₂ : ℕ, q₁ ≤ q₂ → z q₁ ≤ z q₂ := fun q₁ q₂ hq ↦ by
            have : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
            have hnonneg : 0 ≤ (b_win - a_win) / (K_blk n : ℝ) :=
              div_nonneg (by dsimp [a_win, b_win]; linarith) hK_pos_r.le
            exact add_le_add_right (mul_le_mul_of_nonneg_right this hnonneg) _
          have hz0 : (0 : ℝ) ≤ z 0 := by dsimp [z, a_win]; linarith
          have hzK : z (K_blk n) ≤ 1 := by
            dsimp only [z]; rw [mul_div_cancel₀ _ hK_pos_r.ne']; dsimp [a_win, b_win]; linarith
          have hr0 : (0 : ℝ) ≤ z r_blk.val := hz0.trans (hz_mono 0 r_blk.val (Nat.zero_le _))
          have hr1 : z r_blk.val ≤ z (r_blk.val + 1) :=
            hz_mono r_blk.val (r_blk.val + 1) (Nat.le_succ _)
          have hr2 : z (r_blk.val + 1) ≤ 1 :=
            (hz_mono (r_blk.val + 1) (K_blk n) (by omega)).trans hzK
          have hc := card_mem_Ioc_le_of_cdf_dist (X := x n)
            (G := G) hn_pos_nat hr1 (hKS_n (z r_blk.val))
            (hKS_n (z (r_blk.val + 1)))
          have hG := (hG_slope (z r_blk.val) (z (r_blk.val + 1)) hr0 hr1 hr2).2
          have hstep : z (r_blk.val + 1) - z r_blk.val = (4 * h n) / (K_blk n : ℝ) := by
            dsimp only [z, a_win, b_win]; push_cast; ring
          rw [hstep] at hG
          have hreal : ((Finset.univ.filter (fun i : Fin n ↦
              z r_blk.val < x n i ∧ x n i ≤ z (r_blk.val + 1))).card : ℝ) ≤ (M_max n : ℝ) := by
            calc ((Finset.univ.filter (fun i : Fin n ↦
                  z r_blk.val < x n i ∧ x n i ≤ z (r_blk.val + 1))).card : ℝ)
                ≤ (n : ℝ) * (G (z (r_blk.val + 1)) - G (z r_blk.val) +
                    2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) := hc
              _ ≤ (n : ℝ) * (g_max * ((4 * h n) / (K_blk n : ℝ)) +
                    2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
              _ ≤ (M_max n : ℝ) := hm_max_le
          exact_mod_cast hreal
        have hraw := measureReal_abs_sum_barPsi_sub_mul_gt_le hn_pos_nat hKblk_pos hMmax_pos
          (x n) (fun j (eStar : Fin n → ℝ) ↦ f₀Hat n (x n j) + eStar j)
          (fun j (eStar : Fin n → ℝ) ↦ eStar j)
          (by dsimp [a_win]; linarith) (by dsimp [a_win, tlo]; linarith)
          (by dsimp [tlo, thi]; linarith) (by dsimp [thi, b_win]; linarith) ht_hi_lt.le
          hf₀_c_ab (by positivity) hf₀_mono_ab (by dsimp [L_ψ]; positivity) hη_nn hMblk_nn
          hcboot_pos hψ_lip_ab hψ_supp_ab hη_sm hblk_card hboot_indep hboot_sub
        have hba_eq : 2 * (b_win - a_win) = 2 * (4 * h n) := by dsimp [a_win, b_win]; ring
        rw [hba_eq] at hraw
        have hexp2 : Real.exp (-(M_blk n) ^ 2 / (2 * (M_max n : ℝ) * (c_boot : ℝ))) =
            (n : ℝ) ^ (-3 : ℝ) := by
          have hMsq : (M_blk n) ^ 2 = 6 * (M_max n : ℝ) * (M_r n) ^ 2 * Real.log (n : ℝ) := by
            dsimp only [M_blk, M_r]
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_pos.le]
          have hMmax_pos_r : (0 : ℝ) < M_max n := Nat.cast_pos.mpr hMmax_pos
          have hMr_ne : M_r n ≠ 0 :=
            ne_of_gt (mul_pos hCr_pos (Real.sqrt_pos.mpr (Real.log_pos (by linarith))))
          rw [hMsq, Real.rpow_def_of_pos hn_pos]
          congr 1
          change -(6 * (M_max n : ℝ) * M_r n ^ 2 * Real.log (n : ℝ)) /
              (2 * (M_max n : ℝ) * M_r n ^ 2) = Real.log (n : ℝ) * (-3 : ℝ)
          field_simp [hMmax_pos_r.ne', hMr_ne]
          ring
        rwa [hexp2] at hraw
      have hsub_union : {eStar | ε' ≤ |R_boot m eStar - β|} ⊆ E₁ ∪ E₂ := by
        intro eStar heStar
        by_cases hE1 : eStar ∈ E₁
        · exact Or.inl hE1
        · right
          have hnoise_all : ∀ i j : Fin n, i ≤ j → L_iso n ≤ j.val - i.val + 1 →
              |blockAvg (eStar ∘ Tuple.sort (x n)) i j| ≤ δ_iso n := by
            intro i j hij hlen
            by_contra hgt; push Not at hgt
            apply hE1
            exact ⟨i, j, hij, hlen, hgt.le⟩
          have hbias_abs :
              |(n : ℝ) ^ (2 / 5 : ℝ) *
                  ((∫ u in Set.Icc (0 : ℝ) 1,
                      scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u) -
                    slse K (h₀ n) (h₀ n) (x n) (y n) t) - β| < ε' / 2 := by
            rw [Real.dist_eq] at hbias_close
            exact hbias_close
          exact bootstrap_not_E1_implies_E2 hK hn_pos_nat hhn hh₀n hε' hg_min hg_max hB_pos hL_nn
            hCr_pos hg_cont hg_pos hg_bounds hG_zero hG_diff hG_slope hψ_bd hψ_lip
            ha'0_gt ha'a0 ha0a1 ha1t htb1 hb1b0 hb0b' hb'1_lt hm_slope0 hLf0
            hh₀_lo hh₀_hi ht_lo_pos ht_hi_lt ha1_lt hb1_gt (x n) (y n)
            (hIccω n) (hinjω n) hKS_n hsl_n hf_n h2η hiso_margin hstrict_den hstrict_dom
            hbias_abs hrem_lt eStar heStar hnoise_all
      calc (PBoot m).real {eStar | ε' ≤ |R_boot m eStar - β|}
          ≤ (PBoot m).real (E₁ ∪ E₂) := measureReal_mono hsub_union (measure_ne_top _ _)
        _ ≤ (PBoot m).real E₁ + (PBoot m).real E₂ := measureReal_union_le _ _
        _ ≤ 2 * (((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) +
              2 * (K_blk (m + 1) : ℝ) * ((M_max (m + 1) : ℝ) + 1) *
                (((m + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) := add_le_add hE1_bd hE2_bd
    have hdom_zero : Tendsto (fun m : ℕ ↦
        2 * (((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) +
          2 * (K_blk (m + 1) : ℝ) * ((M_max (m + 1) : ℝ) + 1) *
            (((m + 1 : ℕ) : ℝ) ^ (-3 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 2 * (((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
        have ht1 := ((tendsto_rpow_neg_atTop zero_lt_one).comp
          tendsto_natCast_atTop_atTop).const_mul 2
        rw [mul_zero] at ht1
        exact (ht1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp [Real.rpow_neg_one]
      have h2 : Tendsto (fun m : ℕ ↦
          2 * (K_blk (m + 1) : ℝ) * ((M_max (m + 1) : ℝ) + 1) *
            (((m + 1 : ℕ) : ℝ) ^ (-3 : ℝ))) atTop (𝓝 0) := by
        let C_e2 : ℝ := 4 * (4 * (2 * c * g_max + 1) + 2)
        have ht2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 5)).comp
          tendsto_natCast_atTop_atTop).const_mul C_e2
        rw [mul_zero] at ht2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (ht2.comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun _ ↦ by positivity) ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm1
        let n : ℕ := m + 1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hK_le : (K_blk n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 15 : ℝ) := by
          have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 15 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
          linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (2 / 15 : ℝ))).le]
        have hM_le : (M_max n : ℝ) + 1 ≤ (4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
          linarith [(Nat.ceil_lt_add_one
            (by positivity : 0 ≤ 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))).le]
        have hpow : (n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-3 : ℝ) =
            (n : ℝ) ^ (-(11 / 5 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
        dsimp only [Function.comp_apply]
        calc 2 * (K_blk n : ℝ) * ((M_max n : ℝ) + 1) * (n : ℝ) ^ (-3 : ℝ)
            ≤ 2 * (2 * (n : ℝ) ^ (2 / 15 : ℝ)) *
                ((4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (-3 : ℝ) := by
              gcongr
          _ = C_e2 * ((n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-3 : ℝ)) := by
              dsimp only [C_e2]; ring
          _ = C_e2 * (n : ℝ) ^ (-(11 / 5 : ℝ)) := by rw [hpow]
      simpa only [add_zero] using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) htail_ev
  have hprob_gβ : IsProbabilityMeasure (gaussianReal β ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal β ⟨v, hv_pos.le⟩
  have hW_plus_R_id := tendstoInDistribution_add_const_of_tendsto_prob hclt_boot
    ⟨aemeasurable_id, Measure.map_id⟩ hR_boot_meas hR_boot_prob
    ⟨aemeasurable_id, Measure.map_id⟩
  have hev_boot : ∀ᶠ m : ℕ in atTop,
      (fun eStar : Fin (m + 1) → ℝ ↦
        (∑ j : Fin (m + 1), a (m + 1) j * eStar j) + R_boot m eStar) =ᵐ[PBoot m]
      fun eStar : Fin (m + 1) → ℝ ↦
        let n := m + 1
        (n : ℝ) ^ (2 / 5 : ℝ) *
          (slse K (h n) (h₀ n) (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) t - f₀Hat n t) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hh_pos,
      (tendsto_add_atTop_nat 1).eventually hsmall_t_ev] with m hhn hst
    let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have ht_Icc : t ∈ Set.Icc (h n) (1 - h n) :=
      ⟨(lt_of_lt_of_le hst (min_le_left _ _)).le,
       by linarith [lt_of_lt_of_le hst (min_le_right t (1 - t))]⟩
    have hpow_fac : (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    have h_ind_fhat : ∀ eStar : Fin n → ℝ,
        (fun u ↦ scaledKernel K (h n) (t - u) *
          isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) u) =
        (Set.Icc (0 : ℝ) 1).indicator
          (fun u ↦ scaledKernel K (h n) (t - u) *
            isotonicStepFun (x n) (fun j ↦ f₀Hat n (x n j) + eStar j) u) := fun eStar ↦ by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, scaledKernel_eq_zero_of_not_mem_window hK hhn fun hw ↦ hu
          ⟨by linarith [hw.1, min_le_left t (1 - t)], by linarith [hw.2, min_le_right t (1 - t)]⟩,
          zero_mul]
    refine ae_of_all _ fun eStar ↦ ?_
    set yStar : Fin n → ℝ := fun j ↦ f₀Hat n (x n j) + eStar j
    dsimp only [R_boot]
    rw [slse_eq_slseInterior_of_mem_Icc K (x n) yStar ht_Icc, slseInterior_apply, h_ind_fhat,
      integral_indicator measurableSet_Icc]
    have hsum_cancel : (∑ j : Fin n, a n j * eStar j) +
        (n : ℝ) ^ (2 / 5 : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - x n j) / g (x n j)) * eStar j) = 0 := by
      dsimp only [a]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← hpow_fac]
      ring
    rw [integral_scaledKernel_div_mul_sub hK hhn (hh₀_pos_all n) hg_pos (x n) (y n) yStar]
    dsimp only [f₀Hat, yStar, n] at hsum_cancel ⊢
    generalize (∫ u in Set.Icc (0 : ℝ) 1,
      scaledKernel K (h (m + 1)) (t - u) *
        isotonicStepFun (x (m + 1))
          (fun j ↦ slse K (h₀ (m + 1)) (h₀ (m + 1)) (x (m + 1)) (y (m + 1))
            (x (m + 1) j) + eStar j) u) = I1
    generalize (∫ u in Set.Icc (0 : ℝ) 1,
      scaledKernel K (h (m + 1)) (t - u) *
        slse K (h₀ (m + 1)) (h₀ (m + 1)) (x (m + 1)) (y (m + 1)) u) = I2
    have hlin : (∑ j : Fin (m + 1), a (m + 1) j * eStar j) +
          ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * ((I1 - I2) -
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
              (scaledKernel K (h (m + 1)) (t - x (m + 1) j) / g (x (m + 1) j)) * eStar j +
            (I2 - slse K (h₀ (m + 1)) (h₀ (m + 1)) (x (m + 1)) (y (m + 1)) t)) =
        ((∑ j : Fin (m + 1), a (m + 1) j * eStar j) +
          ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * (-((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
            (scaledKernel K (h (m + 1)) (t - x (m + 1) j) / g (x (m + 1) j)) * eStar j)) +
        ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * (I1 -
          slse K (h₀ (m + 1)) (h₀ (m + 1)) (x (m + 1)) (y (m + 1)) t) := by ring
    rw [hlin, hsum_cancel, zero_add]
  refine tendstoInDistribution_congr_eventually_boot (Z := id) (W := Z) hW_plus_R_id
    (fun m ↦ ?_) hev_boot hZ.aemeasurable (by simpa [β, v] using hZ.map_eq)
  let n : ℕ := m + 1
  have hshift : Measurable (fun eStar : Fin n → ℝ ↦ fun j : Fin n ↦ f₀Hat n (x n j) + eStar j) :=
    (continuous_pi fun j ↦ continuous_const.add (continuous_apply j)).measurable
  exact (((measurable_slse_eval hK (hh_pos_all n) (h₀ n) t).comp
    (measurable_const.prodMk hshift)).sub measurable_const).const_mul _ |>.aemeasurable

end ConditionalCLT

end Papers.arxiv_2303_17988
