module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution
public import Papers.arxiv_2306_07076.RadialDefs

import PaperLib.Analysis.PDE.PatlakKellerSegel.WeiDichotomy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Critical Time Upper Bounds and Wei Dichotomy Attachment

Formalizes Theorem 1.1 (`dongyiweithm`) and Theorem 1.2 (`tcalphazero`) in Section 1 of
Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`): Dongyi Wei's $8\pi$ dichotomy theorem, the heat-weight
inequality on $[0, T^*)$, finite-time blow-up bounds $T^* \le T^*_c(n_0) < \infty$, positivity of
$T^*_c(n_0)$, and center-optimality for radially non-increasing initial data.

## Main declarations

* `Papers.arxiv_2306_07076.wei_dichotomy_recalled`,
  `Papers.arxiv_2306_07076.exists_maximalTwoDPKSMildSolution_dichotomy`:
  Dongyi Wei's $8\pi$ dichotomy $T^* = \infty \iff \int n_0 \le 8\pi$.
* `Papers.arxiv_2306_07076.pksHeatWeight_lt_maximalExistenceTime_le`,
  `Papers.arxiv_2306_07076.pks_maximalExistenceTime_lt_top`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_toReal_pos`,
  `Papers.arxiv_2306_07076.pksHeatWeight_maximalExistenceTime_le`,
  `Papers.arxiv_2306_07076.pksHeatWeight_maximalExistenceTime_le_iff`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksCriticalTimeAt`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksCriticalTime`,
  `Papers.arxiv_2306_07076.pksCriticalTime_pos`,
  `Papers.arxiv_2306_07076.nonneg_of_ae_nonneg_of_isRadiallyNonincreasingAt`,
  `Papers.arxiv_2306_07076.pksCriticalTime_eq_origin_of_radiallyNonincreasing`,
  `Papers.arxiv_2306_07076.pksCriticalTime_eq_center_of_radiallyNonincreasingAt`:
  heat-weight estimates, finite-time blow-up bounds $T^* \le T^*_c(n_0) < \infty$, and
  center-optimality for radially non-increasing initial data.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Theorem 1.1 (`dongyiweithm`, `lines 297–301`): `wei_dichotomy_recalled`,
    `exists_maximalTwoDPKSMildSolution_dichotomy`.
  * Theorem 1.2 (`tcalphazero`, `lines 394–434`, `\eqref{heatcondit}`, `\eqref{heatcondit2}`,
    `\eqref{tcnormal}`): `pksHeatWeight_lt_maximalExistenceTime_le`,
    `pks_maximalExistenceTime_lt_top`, `maximalExistenceTime_toReal_pos`,
    `pksHeatWeight_maximalExistenceTime_le`, `pksHeatWeight_maximalExistenceTime_le_iff`,
    `maximalExistenceTime_le_pksCriticalTimeAt`, `maximalExistenceTime_le_pksCriticalTime`,
    `pksCriticalTime_pos`, `pksCriticalTime_eq_origin_of_radiallyNonincreasing`,
    `pksCriticalTime_eq_center_of_radiallyNonincreasingAt`
    (together with `pksCriticalTime_eq_at_of_heatWeight_le` and `pksCriticalTime_translate` in
    `Defs.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
  PaperLib.MeasureTheory PaperLib.PatlakKellerSegel
open scoped Convolution ENNReal NNReal

/-! ### 1. Dongyi Wei's Critical-Mass Dichotomy -/

section WeiDichotomy

/-- **Critical-mass dichotomy:** for any maximal nonnegative mild solution `(T_star, n)` of
the 2D Patlak–Keller–Segel system with initial datum `n₀ ∈ L¹(ℝ²)`, global existence holds if and
only if the total mass satisfies `∫ x, n₀ x ≤ 8 * π`. -/
theorem wei_dichotomy_recalled {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hn : IsMaximalTwoDPKSMildSolution n₀ T_star n) :
    T_star = ⊤ ↔ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π :=
  maximalTwoDPKSMildSolution_global_iff hn

/-- **Existence and dichotomy:** every integrable, a.e. nonnegative initial datum `n₀ : ℝ² → ℝ`
admits a maximal nonnegative mild solution `(T_star, n)` such that
`T_star = ⊤ ↔ ∫ x, n₀ x ≤ 8 * π`. -/
theorem exists_maximalTwoDPKSMildSolution_dichotomy {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) :
    ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMaximalTwoDPKSMildSolution n₀ T_star n ∧
        (T_star = ⊤ ↔ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π) := by
  obtain ⟨T_star, n, hmax, hglob, _⟩ := wei_twod_pks_dichotomy hn₀_int hn₀_nn
  exact ⟨T_star, n, hmax, hglob⟩

end WeiDichotomy

/-! ### 2. Heat-Weight Estimates and Critical-Time Upper Bounds -/

section HeatWeightBounds

/-- **Open-interval heat-weight inequality:** for every nonnegative mild solution `n` up to
`T_star` with supercritical initial mass `M := ∫ n₀ > 8 * π`, all `0 < s` with
`ENNReal.ofReal s < T_star`, and all centers `z : ℝ²`,
`pksHeatWeight n₀ z s ≤ 2 * M ^ 2 / (3 * M - 8 * π)`. -/
theorem pksHeatWeight_lt_maximalExistenceTime_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {s : ℝ} (hs : 0 < s)
    (hsT : ENNReal.ofReal s < T_star) (z : EuclideanSpace ℝ (Fin 2)) :
    pksHeatWeight n₀ z s ≤ pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set a : ℝ := 3 * M / (8 * π)
  set c : ℝ := M ^ 2 / (16 * π ^ 2 * (a - 1))
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hpi : 0 < π := pi_pos
  have ha_gt3 : 3 < a := by
    rw [show a = 3 * M / (8 * π) from rfl, lt_div_iff₀ (by positivity)]
    linarith
  have ha1 : 1 < a := by linarith
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha1
  let u : ℝ → ℝ := fun τ ↦ (heatKernel (s - τ) ⋆ n τ) z
  let φ : ℝ → ℝ := fun τ ↦ (s - τ) ^ a * u τ - c * (s - τ) ^ (a - 1)
  have hmono_phi : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ < s → φ t₁ ≤ φ t₂ := by
    intro t₁ t₂ ht₁ h₁₂ ht₂
    have hdiff_on : ∀ τ ∈ Set.Icc t₁ t₂,
        HasDerivAt φ (-a * (s - τ) ^ (a - 1) * u τ + (s - τ) ^ a * deriv u τ +
          (M ^ 2 / (16 * π ^ 2)) * (s - τ) ^ (a - 2)) τ ∧
        0 ≤ -a * (s - τ) ^ (a - 1) * u τ + (s - τ) ^ a * deriv u τ +
          (M ^ 2 / (16 * π ^ 2)) * (s - τ) ^ (a - 2) := by
      intro τ hτ
      have hτ0 : 0 < τ := ht₁.trans_le hτ.1
      have hτs : τ < s := hτ.2.trans_lt ht₂
      have hst : 0 < s - τ := sub_pos.mpr hτs
      have hτT : ENNReal.ofReal τ < T_star :=
        (ENNReal.ofReal_lt_ofReal_iff hs).mpr hτs |>.trans hsT
      obtain ⟨hu_diff, hu_ineq⟩ :=
        isNonnegTwoDPKSMildSolutionUpTo_heat_monotonicity hn hτ0 hτs hτT z
      have hlin : HasDerivAt (fun t : ℝ ↦ s - t) (-1) τ := by
        simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const τ s).sub (hasDerivAt_id' τ)
      have hp1 : HasDerivAt (fun t : ℝ ↦ (s - t) ^ a) (-a * (s - τ) ^ (a - 1)) τ := by
        convert hlin.rpow_const (Or.inl hst.ne') using 1
        ring
      have hp2 : HasDerivAt (fun t : ℝ ↦ c * (s - t) ^ (a - 1))
          (-(M ^ 2 / (16 * π ^ 2)) * (s - τ) ^ (a - 2)) τ := by
        have hp2' : HasDerivAt (fun t : ℝ ↦ (s - t) ^ (a - 1))
            (-1 * (a - 1) * (s - τ) ^ (a - 1 - 1)) τ := hlin.rpow_const (Or.inl hst.ne')
        convert hp2'.const_mul c using 1
        have ha1ne : a - 1 ≠ 0 := ha1_pos.ne'
        have hexp : a - 1 - 1 = a - 2 := by ring
        rw [hexp]
        dsimp only [c]
        field_simp
      have hphi_deriv : HasDerivAt φ
          (-a * (s - τ) ^ (a - 1) * u τ + (s - τ) ^ a * deriv u τ +
            (M ^ 2 / (16 * π ^ 2)) * (s - τ) ^ (a - 2)) τ := by
        convert (hp1.mul hu_diff.hasDerivAt).sub hp2 using 1
        ring
      refine ⟨hphi_deriv, ?_⟩
      have hr1 : (s - τ) ^ (a - 1) = (s - τ) ^ a * (s - τ)⁻¹ := by
        rw [Real.rpow_sub hst, Real.rpow_one, div_eq_mul_inv]
      have hr2 : (s - τ) ^ (a - 2) = (s - τ) ^ a * ((s - τ) ^ 2)⁻¹ := by
        rw [Real.rpow_sub hst, Real.rpow_two, div_eq_mul_inv]
      have ha_pow_pos : 0 < (s - τ) ^ a := Real.rpow_pos_of_pos hst a
      have hpi_ne : π ≠ 0 := hpi.ne'
      have hst_ne : s - τ ≠ 0 := hst.ne'
      have hfactor :
          -a * (s - τ) ^ (a - 1) * u τ + (s - τ) ^ a * deriv u τ +
            (M ^ 2 / (16 * π ^ 2)) * (s - τ) ^ (a - 2) =
            (s - τ) ^ a * (deriv u τ -
              (3 * M / (8 * π * (s - τ)) * u τ - M ^ 2 / (16 * π ^ 2 * (s - τ) ^ 2))) := by
        rw [hr1, hr2]
        dsimp only [a]
        field_simp
        ring
      rw [hfactor]
      exact mul_nonneg ha_pow_pos.le (sub_nonneg.mpr hu_ineq)
    have hcont : ContinuousOn φ (Set.Icc t₁ t₂) :=
      fun τ hτ ↦ (hdiff_on τ hτ).1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc t₁ t₂)) :=
      fun τ hτ ↦ (hdiff_on τ (interior_subset hτ)).1.differentiableAt.differentiableWithinAt
    have hderiv_nn : ∀ τ ∈ interior (Set.Icc t₁ t₂), 0 ≤ deriv φ τ := by
      intro τ hτ
      rw [(hdiff_on τ (interior_subset hτ)).1.deriv]
      exact (hdiff_on τ (interior_subset hτ)).2
    exact monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcont hdiff hderiv_nn
      (Set.left_mem_Icc.mpr h₁₂) (Set.right_mem_Icc.mpr h₁₂) h₁₂
  have hphi_nonpos : ∀ t₁ ∈ Set.Ioo (0 : ℝ) s, φ t₁ ≤ 0 := by
    intro t₁ ht₁
    have htend_u_bound : ∀ᶠ t₂ in 𝓝[<] s,
        ‖(s - t₂) ^ a * u t₂‖ ≤ (M / (4 * π)) * (s - t₂) ^ (a - 1) := by
      filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t₂ ht₂
      have ht₂_0 : 0 < t₂ := ht₁.1.trans ht₂.1
      have ht₂_s : t₂ < s := ht₂.2
      have hst₂ : 0 < s - t₂ := sub_pos.mpr ht₂_s
      have ht₂T : ENNReal.ofReal t₂ < T_star :=
        (ENNReal.ofReal_lt_ofReal_iff hs).mpr ht₂_s |>.trans hsT
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_between ht₂T
      have hr_top : r ≠ ⊤ := hr_lt.ne_top
      have hr_pos : 0 < r.toReal :=
        ENNReal.toReal_pos ((bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal t₂).trans_lt hr_gt).ne' hr_top
      have hr_ltT : ENNReal.ofReal r.toReal < T_star := by rwa [ENNReal.ofReal_toReal hr_top]
      have ht₂_r : t₂ < r.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht₂_0.le hr_top).mp hr_gt
      have hsol := hn.2 r.toReal hr_pos hr_ltT
      have hnt₂_int : Integrable (n t₂) := hsol.1.2.1.1 t₂ ⟨ht₂_0.le, ht₂_r⟩
      have hnt₂_nn : 0 ≤ᵐ[volume] n t₂ := hsol.2 t₂ ⟨ht₂_0.le, ht₂_r⟩
      have hmass_eq : ∫ y : EuclideanSpace ℝ (Fin 2), ‖n t₂ y‖ = M := by
        rw [integral_congr_ae (hnt₂_nn.mono fun y hy ↦ Real.norm_of_nonneg hy)]
        exact isNonnegTwoDPKSMildSolutionUpTo_mass_conserved hn ht₂_0.le ht₂T
      have hconv_le : ‖u t₂‖ ≤ (4 * π * (s - t₂))⁻¹ * M := by
        have h1 := norm_heatKernel_convolution_le_one (E := EuclideanSpace ℝ (Fin 2))
          hst₂ hnt₂_int z
        have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
        have hrpow : (4 * π * (s - t₂)) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
            (4 * π * (s - t₂))⁻¹ := by
          rw [hdim]
          norm_num [Real.rpow_neg_one]
        rwa [hrpow, hmass_eq] at h1
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hst₂.le a)]
      have hπ : π ≠ 0 := hpi.ne'
      have hst_ne : s - t₂ ≠ 0 := hst₂.ne'
      calc (s - t₂) ^ a * ‖u t₂‖
          ≤ (s - t₂) ^ a * ((4 * π * (s - t₂))⁻¹ * M) :=
            mul_le_mul_of_nonneg_left hconv_le (Real.rpow_nonneg hst₂.le a)
        _ = (M / (4 * π)) * ((s - t₂) ^ a * (s - t₂)⁻¹) := by field_simp
        _ = (M / (4 * π)) * (s - t₂) ^ (a - 1) := by
            rw [Real.rpow_sub hst₂, Real.rpow_one]
            ring
    have hsub_tend : Tendsto (fun t₂ : ℝ ↦ s - t₂) (𝓝[<] s) (𝓝 0) := by
      have hid : Tendsto (fun t₂ : ℝ ↦ t₂) (𝓝[<] s) (𝓝 s) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using (tendsto_const_nhds (x := s)).sub hid
    have hrpow_tend : Tendsto (fun t₂ : ℝ ↦ (s - t₂) ^ (a - 1)) (𝓝[<] s) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (a - 1) = 0 := Real.zero_rpow ha1_pos.ne'
      rw [← h0]
      exact (continuousAt_id.rpow_const (Or.inr ha1_pos.le)).tendsto.comp hsub_tend
    have hu_tend : Tendsto (fun t₂ : ℝ ↦ (s - t₂) ^ a * u t₂) (𝓝[<] s) (𝓝 0) :=
      squeeze_zero_norm' htend_u_bound
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := M / (4 * π))).mul hrpow_tend)
    have hphi_tend : Tendsto φ (𝓝[<] s) (𝓝 0) := by
      simpa only [sub_zero, mul_zero] using
        hu_tend.sub ((tendsto_const_nhds (x := c)).mul hrpow_tend)
    have hev_le : ∀ᶠ t₂ in 𝓝[<] s, φ t₁ ≤ φ t₂ := by
      filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t₂ ht₂
      exact hmono_phi t₁ t₂ ht₁.1 ht₂.1.le ht₂.2
    exact ge_of_tendsto hphi_tend hev_le
  have hphi_lim0 : Tendsto φ (𝓝[>] 0)
      (𝓝 (s ^ a * (heatKernel s ⋆ n₀) z - c * s ^ (a - 1))) := by
    have hsub0 : Tendsto (fun t₁ : ℝ ↦ s - t₁) (𝓝[>] 0) (𝓝 s) := by
      have hid : Tendsto (fun t₁ : ℝ ↦ t₁) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hid
    have ha_tend : Tendsto (fun t₁ : ℝ ↦ (s - t₁) ^ a) (𝓝[>] 0) (𝓝 (s ^ a)) :=
      (continuousAt_id.rpow_const (Or.inl hs.ne')).tendsto.comp hsub0
    have ha1_tend : Tendsto (fun t₁ : ℝ ↦ (s - t₁) ^ (a - 1)) (𝓝[>] 0) (𝓝 (s ^ (a - 1))) :=
      (continuousAt_id.rpow_const (Or.inl hs.ne')).tendsto.comp hsub0
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 ((heatKernel s ⋆ n₀) z)) :=
      hn.tendsto_heatKernel_convolution_sub_zero_right hs z
    exact (ha_tend.mul hu0).sub ((tendsto_const_nhds (x := c)).mul ha1_tend)
  have h0_le : s ^ a * (heatKernel s ⋆ n₀) z - c * s ^ (a - 1) ≤ 0 := by
    refine le_of_tendsto hphi_lim0 ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with t₁ ht₁
    exact hphi_nonpos t₁ ht₁
  have hpi_ne : π ≠ 0 := hpi.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hsa_pos : 0 < s ^ a := Real.rpow_pos_of_pos hs a
  have hdiv_rpow : s ^ (a - 1) = s ^ a * s⁻¹ := by
    rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
  have hconv_bound : (heatKernel s ⋆ n₀) z ≤ M ^ 2 / (2 * π * (3 * M - 8 * π) * s) := by
    have h1 : s ^ a * (heatKernel s ⋆ n₀) z ≤ c * (s ^ a * s⁻¹) := by
      rw [← hdiv_rpow]
      linarith
    have h2 : (heatKernel s ⋆ n₀) z ≤ c * s⁻¹ := by
      have h1' : s ^ a * (heatKernel s ⋆ n₀) z ≤ s ^ a * (c * s⁻¹) := by linarith
      exact le_of_mul_le_mul_left h1' hsa_pos
    refine h2.trans_eq ?_
    dsimp only [c, a]
    field_simp
    ring
  rw [pksHeatWeight_eq_heatKernel_convolution n₀ z hs, pksThresholdMass_def]
  calc 4 * π * s * (heatKernel s ⋆ n₀) z
      ≤ 4 * π * s * (M ^ 2 / (2 * π * (3 * M - 8 * π) * s)) :=
        mul_le_mul_of_nonneg_left hconv_bound (by positivity)
    _ = 2 * M ^ 2 / (3 * M - 8 * π) := by field_simp; ring

/-- **Finite-time blow-up:** any nonnegative mild solution with supercritical initial mass
`∫ n₀ > 8 * π` has finite maximal existence time `T_star < ⊤`. -/
theorem pks_maximalExistenceTime_lt_top {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) : T_star < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hle_all : ∀ s > 0, pksHeatWeight n₀ 0 s ≤
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := fun s hs ↦
    pksHeatWeight_lt_maximalExistenceTime_le hn hM hs (htop ▸ ENNReal.ofReal_lt_top) 0
  have hlim : Tendsto (pksHeatWeight n₀ 0) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) :=
    tendsto_pksHeatWeight_atTop hn.integrable_initial 0
  have hM_le : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioi_mem_atTop 0] with s hs
    exact hle_all s hs
  exact absurd hM_le (not_le_of_gt (pksThresholdMass_lt_self hM))

/-- Positivity of `T_star.toReal` for any nonnegative mild solution with supercritical mass
`8 * π < ∫ n₀` (combining `0 < T_star` with `T_star < ⊤`). -/
theorem maximalExistenceTime_toReal_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) : 0 < T_star.toReal :=
  ENNReal.toReal_pos hn.1.ne' (pks_maximalExistenceTime_lt_top hn hM).ne

/-- **Endpoint heat-weight inequality:** for any nonnegative mild solution up to `T_star` with
`∫ n₀ > 8 * π`, and all centers `z : ℝ²`,
`pksHeatWeight n₀ z T_star.toReal ≤ 2 * M ^ 2 / (3 * M - 8 * π)`. -/
theorem pksHeatWeight_maximalExistenceTime_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksHeatWeight n₀ z T_star.toReal ≤
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  have hT_pos : 0 < T_star.toReal := maximalExistenceTime_toReal_pos hn hM
  have hT_lt : T_star < ⊤ := pks_maximalExistenceTime_lt_top hn hM
  have hcont : ContinuousAt (pksHeatWeight n₀ z) T_star.toReal :=
    (continuousOn_pksHeatWeight hn.integrable_initial z T_star.toReal
      (Set.mem_Ioi.mpr hT_pos)).continuousAt (Ioi_mem_nhds hT_pos)
  refine le_of_tendsto
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T_star.toReal))) ?_
  filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
  have hsT : ENNReal.ofReal s < T_star :=
    (ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hT_lt.ne).mpr hs.2
  exact pksHeatWeight_lt_maximalExistenceTime_le hn hM hs.1 hsT z

/-- **Equivalence of endpoint and open-interval heat-weight bounds:** for a fixed center `z : ℝ²`
and any nonnegative mild solution up to `T_star` with `∫ n₀ > 8 * π`, the endpoint bound
`pksHeatWeight n₀ z T_star.toReal ≤ L(M)` holds iff `pksHeatWeight n₀ z s ≤ L(M)` holds for all
`0 < s` with `ENNReal.ofReal s < T_star`. -/
theorem pksHeatWeight_maximalExistenceTime_le_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksHeatWeight n₀ z T_star.toReal ≤
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ↔
      ∀ s : ℝ, 0 < s → ENNReal.ofReal s < T_star →
        pksHeatWeight n₀ z s ≤ pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  have hT_pos : 0 < T_star.toReal := maximalExistenceTime_toReal_pos hn hM
  have hT_lt : T_star < ⊤ := pks_maximalExistenceTime_lt_top hn hM
  constructor
  · intro hle s hs hsT
    have hs_lt : s < T_star.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hs.le hT_lt.ne).mp hsT
    exact (pksHeatWeight_mono hn.integrable_initial hn.nonneg_initial z hs hs_lt.le).trans hle
  · intro hforall
    have hcont : ContinuousAt (pksHeatWeight n₀ z) T_star.toReal :=
      (continuousOn_pksHeatWeight hn.integrable_initial z T_star.toReal
        (Set.mem_Ioi.mpr hT_pos)).continuousAt (Ioi_mem_nhds hT_pos)
    refine le_of_tendsto
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T_star.toReal))) ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
    exact hforall s hs.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hT_lt.ne).mpr hs.2)

/-- **Centerwise critical-time bound:** `T_star.toReal ≤ pksCriticalTimeAt n₀ z` and
`T_star ≤ ENNReal.ofReal (pksCriticalTimeAt n₀ z)` for every center `z : ℝ²`. -/
theorem maximalExistenceTime_le_pksCriticalTimeAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    T_star.toReal ≤ pksCriticalTimeAt n₀ z ∧
      T_star ≤ ENNReal.ofReal (pksCriticalTimeAt n₀ z) := by
  have hT_pos : 0 < T_star.toReal := maximalExistenceTime_toReal_pos hn hM
  have hT_lt : T_star < ⊤ := pks_maximalExistenceTime_lt_top hn hM
  have hle : T_star.toReal ≤ pksCriticalTimeAt n₀ z :=
    (le_pksCriticalTimeAt_iff hn.integrable_initial hn.nonneg_initial hM hT_pos).mpr
      (pksHeatWeight_maximalExistenceTime_le hn hM z)
  refine ⟨hle, ?_⟩
  rw [← ENNReal.ofReal_toReal hT_lt.ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- **General critical-time upper bound:** for every nonnegative mild solution with supercritical
mass `∫ n₀ > 8 * π`, `T_star.toReal ≤ pksCriticalTime n₀` and
`T_star ≤ ENNReal.ofReal (pksCriticalTime n₀)`. -/
theorem maximalExistenceTime_le_pksCriticalTime {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    T_star.toReal ≤ pksCriticalTime n₀ ∧ T_star ≤ ENNReal.ofReal (pksCriticalTime n₀) := by
  have hT_lt : T_star < ⊤ := pks_maximalExistenceTime_lt_top hn hM
  have hle : T_star.toReal ≤ pksCriticalTime n₀ :=
    le_pksCriticalTime_of_forall fun z ↦ (maximalExistenceTime_le_pksCriticalTimeAt hn hM z).1
  refine ⟨hle, ?_⟩
  rw [← ENNReal.ofReal_toReal hT_lt.ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- Strict positivity `0 < pksCriticalTime n₀` under standard Lean axioms for any a.e. nonnegative
integrable initial datum of supercritical mass `8 * π < ∫ x, n₀ x`. -/
theorem pksCriticalTime_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    0 < pksCriticalTime n₀ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ max (n₀ x - (k : ℝ)) 0
  have hg_meas (k : ℕ) : AEStronglyMeasurable (g k) volume :=
    (hn₀_int.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have hg_bound (k : ℕ) :
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖g k x‖ ≤ ‖n₀ x‖ := by
    filter_upwards [hn₀_nn] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hx]
    exact max_le (sub_le_self _ (Nat.cast_nonneg k)) hx
  have hg_lim : Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), g k x) atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (F := g) (f := fun _ ↦ (0 : ℝ))
      (bound := fun x ↦ ‖n₀ x‖) hg_meas hn₀_int.norm hg_bound ?_
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (n₀ x))] with k hk
    have hle : n₀ x ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    simp [g, sub_nonpos.mpr hle]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_lim.eventually (Iio_mem_nhds (half_pos hL_pos)))
  set K : ℕ := max N 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_tail : ∫ x : EuclideanSpace ℝ (Fin 2), g K x < L / 2 := hN K (le_max_left _ _)
  have hgK_int : Integrable (g K) := hn₀_int.norm.mono' (hg_meas K) (hg_bound K)
  set s₀ : ℝ := L / (16 * π * (K : ℝ))
  have hs₀ : 0 < s₀ := by positivity
  refine hs₀.trans_le (le_pksCriticalTime_of_forall fun z ↦ ?_)
  rw [le_pksCriticalTimeAt_iff hn₀_int hn₀_nn hM hs₀]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4πs : (4 * π * s₀) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      (4 * π * s₀)⁻¹ := by
    rw [hdim]; norm_num [rpow_neg_one]
  have hker_eq (x : EuclideanSpace ℝ (Fin 2)) :
      Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ) =
        (4 * π * s₀ * (K : ℝ)) * heatKernel s₀ (x - z) := by
    rw [heatKernel_apply, h4πs]
    have hpi : π ≠ 0 := pi_ne_zero
    have hsne : s₀ ≠ 0 := hs₀.ne'
    field_simp
  have hker_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ)) := by
    simp_rw [hker_eq]
    exact ((integrable_heatKernel hs₀).comp_sub_right z).const_mul _
  have hker_val : ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ) =
      4 * π * s₀ * (K : ℝ) := by
    simp_rw [hker_eq]
    rw [integral_const_mul, integral_sub_right_eq_self (heatKernel s₀) z,
      integral_heatKernel hs₀, mul_one]
  have hhw_le : pksHeatWeight n₀ z s₀ ≤
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ) + g K x) := by
    rw [pksHeatWeight_def]
    refine integral_mono_ae (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs₀)
      (hker_int.add hgK_int) ?_
    filter_upwards with x
    have hexp_pos : 0 ≤ Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) := (exp_pos _).le
    have hexp_le1 : Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hn_le : n₀ x ≤ (K : ℝ) + g K x := by
      dsimp only [g]
      linarith [le_max_left (n₀ x - (K : ℝ)) 0]
    calc Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * n₀ x
        ≤ Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * ((K : ℝ) + g K x) :=
          mul_le_mul_of_nonneg_left hn_le hexp_pos
      _ = Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ) +
          Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * g K x := mul_add _ _ _
      _ ≤ Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * (K : ℝ) + g K x := by
          gcongr
          exact mul_le_of_le_one_left (le_max_right _ _) hexp_le1
  have hpi : π ≠ 0 := pi_ne_zero
  have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hsum_val : 4 * π * s₀ * (K : ℝ) = L / 4 := by
    dsimp only [s₀]
    field_simp
    ring
  rw [integral_add hker_int hgK_int, hker_val, hsum_val] at hhw_le
  linarith

/-- Any a.e. nonnegative radially non-increasing function around `z₀ : ℝ²` is pointwise nonnegative
everywhere on `ℝ²`. -/
theorem nonneg_of_ae_nonneg_of_isRadiallyNonincreasingAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hrd : IsRadiallyNonincreasingAt n₀ z₀) (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ n₀ y := by
  by_contra hlt
  push Not at hlt
  set r₀ : ℝ := ‖y - z₀‖ + 1
  set c : EuclideanSpace ℝ (Fin 2) := r₀ • EuclideanSpace.single 0 (1 : ℝ) + z₀
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have hball_neg : ∀ x ∈ Metric.ball c 1, n₀ x < 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc_sub : ‖c - z₀‖ = r₀ := by
      simp only [c, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r₀),
        he0, mul_one]
    have hnorm_le : ‖y - z₀‖ ≤ ‖x - z₀‖ := by
      have h1 : ‖c - z₀‖ ≤ ‖c - x‖ + ‖x - z₀‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub c x z₀
      have h2 : ‖c - x‖ < 1 := by simpa only [norm_sub_rev] using hx
      linarith [hc_sub]
    have hnx : n₀ ((x - z₀) + z₀) ≤ n₀ ((y - z₀) + z₀) :=
      (isRadiallyNonincreasingAt_iff n₀ z₀).mp hrd hnorm_le
    simp only [sub_add_cancel] at hnx
    exact hnx.trans_lt hlt
  have hball_sub : Metric.ball c 1 ⊆ {x : EuclideanSpace ℝ (Fin 2) | ¬ 0 ≤ n₀ x} := by
    intro x hx
    exact not_le_of_gt (hball_neg x hx)
  have hvol_pos : 0 < volume (Metric.ball c 1) := Metric.measure_ball_pos volume c zero_lt_one
  have hvol_zero : volume (Metric.ball c 1) = 0 :=
    measure_mono_null hball_sub (ae_iff.mp hn₀_nn)
  exact hvol_pos.ne' hvol_zero

/-- **Radial decreasing optimality at the origin:** if `n₀ ∈ L¹(ℝ²)` is a.e. nonnegative, has mass
`M > 8 * π`, and is radially non-increasing around `0`, then
`pksCriticalTime n₀ = pksCriticalTimeAt n₀ 0`. -/
theorem pksCriticalTime_eq_origin_of_radiallyNonincreasing {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (hrd : IsRadiallyNonincreasingAt n₀ 0) :
    pksCriticalTime n₀ = pksCriticalTimeAt n₀ 0 := by
  have hnn : ∀ y, 0 ≤ n₀ y := nonneg_of_ae_nonneg_of_isRadiallyNonincreasingAt hn₀_nn hrd
  have hrd' : IsRadiallyDecreasing n₀ := by
    simpa [isRadiallyNonincreasingAt_def] using hrd
  exact pksCriticalTime_eq_at_of_heatWeight_le hn₀_int hn₀_nn hM fun z s hs ↦
    pksHeatWeight_le_origin_of_radiallyDecreasing hnn hrd' z hs

/-- **Centered radial decreasing optimality:** if `n₀ ∈ L¹(ℝ²)` is a.e. nonnegative, has mass
`M > 8 * π`, and is radially non-increasing around `z₀ : ℝ²`, then
`pksCriticalTime n₀ = pksCriticalTimeAt n₀ z₀`. -/
theorem pksCriticalTime_eq_center_of_radiallyNonincreasingAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hrd : IsRadiallyNonincreasingAt n₀ z₀) :
    pksCriticalTime n₀ = pksCriticalTimeAt n₀ z₀ := by
  let m₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ n₀ (x + z₀)
  have hm₀_int : Integrable m₀ := hn₀_int.comp_add_right z₀
  have hm₀_nn : 0 ≤ᵐ[volume] m₀ :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      z₀).quasiMeasurePreserving.ae hn₀_nn
  have hm₀_M : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), m₀ x := by
    simpa [m₀, integral_add_right_eq_self] using hM
  have hm₀_rd : IsRadiallyNonincreasingAt m₀ 0 := by
    simpa [m₀, isRadiallyNonincreasingAt_def] using hrd
  calc pksCriticalTime n₀
      = pksCriticalTime m₀ := (pksCriticalTime_translate n₀ z₀).symm
    _ = pksCriticalTimeAt m₀ 0 :=
        pksCriticalTime_eq_origin_of_radiallyNonincreasing hm₀_int hm₀_nn hm₀_M hm₀_rd
    _ = pksCriticalTimeAt n₀ z₀ := by simp [m₀, pksCriticalTimeAt_translate]

end HeatWeightBounds

end Papers.arxiv_2306_07076

end
