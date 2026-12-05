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

public import Papers.arxiv_2306_07076.CriticalTime

import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace

/-!
# Critical-Mass Asymptotics and Radial Laplace-Transform Formulas

Formalizes Remark 1.4 (`rmrm`) and Theorem 1.7 (`tclaplace`) in Section 1 of Patrick
Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel
model of chemotaxis"* (`arXiv:2306.07076`, `main.tex`): the
critical-mass blow-up limit as $M \to 8\pi^+$ and the Laplace-transform formulas and bounds for
radially symmetric and radially non-increasing initial data.

## Main declarations

* `Papers.arxiv_2306_07076.tendsto_pksThresholdRatio_eight_pi_right`,
  `Papers.arxiv_2306_07076.tendsto_pksHeatWeight_inv_at_left`,
  `Papers.arxiv_2306_07076.sup_pksHeatWeight_lt_integral`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTimeAt_smul_eight_pi_right`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_smul_eight_pi_right`:
  sharpness and critical-mass divergence of $T^*_{c, z}$ and $T^*_c$ as $M \to 8\pi^+$.
* `Papers.arxiv_2306_07076.pksHeatWeight_eq_pi_mul_laplaceTransformFun`,
  `Papers.arxiv_2306_07076.strictAntiOn_laplaceTransformFun_radialSlice`,
  `Papers.arxiv_2306_07076.pksCriticalTimeAt_eq_laplace`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_laplace_of_radiallySymmetricAt`,
  `Papers.arxiv_2306_07076.pksCriticalTime_eq_laplace_of_radiallyNonincreasingAt`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_laplace_of_radiallySymmetricAt`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_laplace_of_radiallyNonincreasingAt`:
  Laplace-transform bounds and equalities for radially symmetric and radially non-increasing
  initial data.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Remark 1.4 (`rmrm`, `lines 462–482`): `tendsto_pksThresholdRatio_eight_pi_right`,
    `tendsto_pksHeatWeight_inv_at_left`, `sup_pksHeatWeight_lt_integral`,
    `tendsto_pksCriticalTimeAt_smul_eight_pi_right`, `tendsto_pksCriticalTime_smul_eight_pi_right`
    (together with `pksThresholdMass_eight_pi` and `tendsto_pksThresholdMass_eight_pi` in
    `Defs.lean`).
  * Theorem 1.7 (`tclaplace`, `lines 724–750`, `\eqref{laplacegal2}`, `\eqref{laplacegal1}`):
    `pksHeatWeight_eq_pi_mul_laplaceTransformFun`, `strictAntiOn_laplaceTransformFun_radialSlice`,
    `pksCriticalTimeAt_eq_laplace`, `pksCriticalTime_le_laplace_of_radiallySymmetricAt`,
    `pksCriticalTime_eq_laplace_of_radiallyNonincreasingAt`,
    `maximalExistenceTime_le_laplace_of_radiallySymmetricAt`,
    `maximalExistenceTime_le_laplace_of_radiallyNonincreasingAt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped Convolution ENNReal NNReal

/-! ### 1. Critical Mass Limit `M → 8π⁺` -/

section CriticalMassLimit

/-- As `M → 8π⁺`, the normalized threshold ratio `a(M) = 2 * M / (3 * M - 8 * π)` tends to `1`. -/
theorem tendsto_pksThresholdRatio_eight_pi_right :
    Tendsto pksThresholdRatio (𝓝[>] (8 * π)) (𝓝 1) := by
  have h1 : pksThresholdRatio (8 * π) = 1 := by
    have hpi : π ≠ 0 := pi_ne_zero
    rw [pksThresholdRatio_def]; field_simp; ring
  have hcont : ContinuousAt pksThresholdRatio (8 * π) := by
    have hden : 3 * (8 * π) - 8 * π ≠ 0 := by linarith [pi_pos]
    change ContinuousAt (fun M : ℝ ↦ 2 * M / (3 * M - 8 * π)) (8 * π)
    fun_prop (disch := exact hden)
  simpa only [h1] using hcont.continuousWithinAt.tendsto

/-- For every nonnegative `n₀ ∈ L¹(ℝ²)` of positive mass `M₀ := ∫ n₀` and every `z : ℝ²`, the
inverse heat weight `m ↦ sInf {s > 0 | m ≤ H_{z, n₀}(s)}` diverges to `+∞` as `m → M₀⁻`. -/
theorem tendsto_pksHeatWeight_inv_at_left {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun m : ℝ ↦ sInf {s : ℝ | 0 < s ∧ m ≤ pksHeatWeight n₀ z s})
      (𝓝[<] (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) atTop := by
  rw [tendsto_atTop]
  intro R
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlt : pksHeatWeight n₀ z R' < M₀ :=
    pksHeatWeight_lt_integral hn₀_int hn₀_nn hM₀ z hR'_pos
  filter_upwards [Ioo_mem_nhdsLT hlt] with m hm
  have hne : {s : ℝ | 0 < s ∧ m ≤ pksHeatWeight n₀ z s}.Nonempty := by
    have hev := (tendsto_pksHeatWeight_atTop hn₀_int z).eventually (Ioi_mem_nhds hm.2)
    rw [eventually_atTop] at hev
    obtain ⟨S, hS⟩ := hev
    exact ⟨max 1 S, lt_of_lt_of_le zero_lt_one (le_max_left _ _), (hS _ (le_max_right _ _)).le⟩
  refine (le_max_left R 1).trans (le_csInf hne ?_)
  rintro s ⟨hs, hms⟩
  by_contra hlt_s
  push Not at hlt_s
  have hmono := pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM₀ z hs hR'_pos hlt_s
  linarith [hm.1]

/-- For every `s > 0`, `z ↦ pksHeatWeight n₀ z s` is continuous on `ℝ²`. -/
private lemma continuous_pksHeatWeight_center {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {s : ℝ} (hs : 0 < s) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ pksHeatWeight n₀ z s) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun z x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x)
    (f := fun x ↦ Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) * n₀ x)
    (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_).congr fun _ ↦ rfl
  · exact Eventually.of_forall fun z ↦
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖x - z‖ ^ 2 / (4 * s))).aestronglyMeasurable).mul
          hn₀_int.aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
  · filter_upwards with x
    exact (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x).continuousAt.tendsto

/-- For every fixed `s > 0` and every integrable, a.e. nonnegative `n₀` of positive mass `M₀`,
the Gaussian heat weight `z ↦ pksHeatWeight n₀ z s` is uniformly bounded strictly below `M₀`. -/
theorem sup_pksHeatWeight_lt_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, B < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), pksHeatWeight n₀ z s ≤ B := by
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  obtain ⟨K_raw, hK_raw⟩ :=
    eventually_atTop.mp ((tendsto_pksDiskMass_atTop hn₀_int 0).eventually
      (Ioi_mem_nhds (by linarith : 3 / 4 * M₀ < M₀)))
  set K : ℝ := max K_raw 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_mass : 3 / 4 * M₀ < pksDiskMass n₀ 0 K := hK_raw K (le_max_left _ _)
  have hcompl_lt : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ, n₀ x < M₀ / 4 := by
    have hsplit := integral_add_compl (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (ε := K)) hn₀_int
    have hball_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K, n₀ x =
        pksDiskMass n₀ 0 K := (pksDiskMass_def n₀ 0 K).symm
    linarith [hsplit, hball_eq, hK_mass]
  set C : ℝ := K + Real.sqrt (12 * s)
  have hC_nn : 0 ≤ C := add_nonneg hK_pos.le (Real.sqrt_nonneg _)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) C) :=
    isCompact_closedBall 0 C
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) C).Nonempty :=
    ⟨0, by simp [hC_nn]⟩
  obtain ⟨z₀, _, hz₀_max⟩ := hcomp.exists_isMaxOn hne
    (continuous_pksHeatWeight_center hn₀_int hs).continuousOn
  set B : ℝ := max (pksHeatWeight n₀ z₀ s) (M₀ / 2)
  refine ⟨B, max_lt (pksHeatWeight_lt_integral hn₀_int hn₀_nn hM₀ z₀ hs) (by linarith), fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) C
  · exact (hz₀_max hz).trans (le_max_left _ _)
  · have hC_lt : C < ‖z‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
    have hsplit : pksHeatWeight n₀ z s =
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K,
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) +
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ,
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) := by
      rw [pksHeatWeight_def]
      exact (integral_add_compl measurableSet_ball
        (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs)).symm
    have hball_part :
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K,
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) ≤ M₀ / 4 := by
      have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) h4
      have hint_w : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) (Metric.ball 0 K) :=
        (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs).integrableOn
      have hle_ball :
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K,
            Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K, (1 / 4 : ℝ) * n₀ x := by
        refine setIntegral_mono_ae_restrict hint_w (hn₀_int.integrableOn.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae hn₀_nn] with x hx hxnn
        rw [Metric.mem_ball, dist_zero_right] at hx
        have hsqrt_le : Real.sqrt (12 * s) ≤ ‖x - z‖ := by
          have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := calc
            ‖z‖ = ‖x + (z - x)‖ := by simp
            _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖x - z‖ := by rw [norm_sub_rev]
          linarith
        have h12s_le : 12 * s ≤ ‖x - z‖ ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (12 * s)]) hsqrt_le
          rwa [Real.sq_sqrt (by positivity)] at this
        have hexp_le : Real.exp (-‖x - z‖ ^ 2 / (4 * s)) ≤ 1 / 4 := by
          refine (Real.exp_le_exp.mpr ?_).trans hexp3
          rw [div_le_iff₀ (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right hexp_le hxnn
      rw [integral_const_mul] at hle_ball
      have hball_le_M : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K, n₀ x ≤ M₀ :=
        pksDiskMass_le_integral hn₀_int hn₀_nn 0 K
      exact hle_ball.trans (by linarith)
    have hcompl_part :
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ,
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) ≤ M₀ / 4 := by
      have hint_c : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ :=
        (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs).integrableOn
      have hle_c :
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ,
            Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) ≤
          ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) K)ᶜ, n₀ x := by
        refine setIntegral_mono_ae_restrict hint_c hn₀_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hn₀_nn] with x hxnn
        exact mul_le_of_le_one_left hxnn
          (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity)))
      exact hle_c.trans hcompl_lt.le
    exact (by linarith : pksHeatWeight n₀ z s ≤ M₀ / 2).trans (le_max_right _ _)

/-- Rescaling a fixed nonnegative `n₀ ∈ L¹(ℝ²)` of positive mass `M₀` to total mass `M > 8π`,
the centerwise critical time `pksCriticalTimeAt ((M / M₀) • n₀) z` diverges to `+∞` as
`M → 8π⁺`. -/
theorem tendsto_pksCriticalTimeAt_smul_eight_pi_right {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun M : ℝ ↦ pksCriticalTimeAt ((M / ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) • n₀) z)
      (𝓝[>] (8 * π)) atTop := by
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  rw [tendsto_atTop]
  intro R
  set s : ℝ := max R 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlt : pksHeatWeight n₀ z s < M₀ := pksHeatWeight_lt_integral hn₀_int hn₀_nn hM₀ z hs
  have hratio_lt : pksHeatWeight n₀ z s / M₀ < 1 := (div_lt_one hM₀).mpr hlt
  have hev_ratio := tendsto_pksThresholdRatio_eight_pi_right.eventually (Ioi_mem_nhds hratio_lt)
  filter_upwards [self_mem_nhdsWithin, hev_ratio] with M hM hratio
  rw [Set.mem_Ioi] at hM
  have hMpos : 0 < M := by linarith [pi_pos]
  have hc_pos : 0 < M / M₀ := div_pos hMpos hM₀
  have hscaled_int : Integrable ((M / M₀) • n₀) := hn₀_int.smul (M / M₀)
  have hscaled_nn : 0 ≤ᵐ[volume] ((M / M₀) • n₀) :=
    hn₀_nn.mono fun x hx ↦ mul_nonneg hc_pos.le hx
  have heq : ∫ x : EuclideanSpace ℝ (Fin 2), ((M / M₀) • n₀) x = M := by
    change ∫ x : EuclideanSpace ℝ (Fin 2), (M / M₀) • n₀ x = M
    rw [integral_smul, smul_eq_mul, div_mul_cancel₀ M hM₀.ne']
  have hscaled_M : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), ((M / M₀) • n₀) x := by rwa [heq]
  refine (le_max_left R 1).trans ?_
  rw [le_pksCriticalTimeAt_iff hscaled_int hscaled_nn hscaled_M hs, pksHeatWeight_smul, heq]
  have hprod : pksHeatWeight n₀ z s < M₀ * pksThresholdRatio M := (div_lt_iff₀' hM₀).mp hratio
  calc (M / M₀) * pksHeatWeight n₀ z s
      ≤ (M / M₀) * (M₀ * pksThresholdRatio M) :=
        mul_le_mul_of_nonneg_left hprod.le hc_pos.le
    _ = pksThresholdRatio M * M := by field_simp [hM₀.ne']
    _ = pksThresholdMass M := by
        rw [pksThresholdRatio_eq_div hMpos.ne', div_mul_cancel₀ _ hMpos.ne']

/-- Rescaling a fixed nonnegative `n₀ ∈ L¹(ℝ²)` of positive mass `M₀` to total mass `M > 8π`,
the global critical time `pksCriticalTime ((M / M₀) • n₀)` diverges to `+∞` as `M → 8π⁺`. -/
theorem tendsto_pksCriticalTime_smul_eight_pi_right {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    Tendsto
      (fun M : ℝ ↦ pksCriticalTime ((M / ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) • n₀))
      (𝓝[>] (8 * π)) atTop := by
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  rw [tendsto_atTop]
  intro R
  set s : ℝ := max R 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨B, hB_lt, hB_bound⟩ := sup_pksHeatWeight_lt_integral hn₀_int hn₀_nn hM₀ hs
  have hratio_lt : B / M₀ < 1 := (div_lt_one hM₀).mpr hB_lt
  have hev_ratio := tendsto_pksThresholdRatio_eight_pi_right.eventually (Ioi_mem_nhds hratio_lt)
  filter_upwards [self_mem_nhdsWithin, hev_ratio] with M hM hratio
  rw [Set.mem_Ioi] at hM
  have hMpos : 0 < M := by linarith [pi_pos]
  have hc_pos : 0 < M / M₀ := div_pos hMpos hM₀
  have hscaled_int : Integrable ((M / M₀) • n₀) := hn₀_int.smul (M / M₀)
  have hscaled_nn : 0 ≤ᵐ[volume] ((M / M₀) • n₀) :=
    hn₀_nn.mono fun x hx ↦ mul_nonneg hc_pos.le hx
  have heq : ∫ x : EuclideanSpace ℝ (Fin 2), ((M / M₀) • n₀) x = M := by
    change ∫ x : EuclideanSpace ℝ (Fin 2), (M / M₀) • n₀ x = M
    rw [integral_smul, smul_eq_mul, div_mul_cancel₀ M hM₀.ne']
  have hscaled_M : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), ((M / M₀) • n₀) x := by rwa [heq]
  refine (le_max_left R 1).trans (le_pksCriticalTime_of_forall fun z ↦ ?_)
  rw [le_pksCriticalTimeAt_iff hscaled_int hscaled_nn hscaled_M hs, pksHeatWeight_smul, heq]
  have hprod : B < M₀ * pksThresholdRatio M := (div_lt_iff₀' hM₀).mp hratio
  calc (M / M₀) * pksHeatWeight n₀ z s
      ≤ (M / M₀) * B := mul_le_mul_of_nonneg_left (hB_bound z) hc_pos.le
    _ ≤ (M / M₀) * (M₀ * pksThresholdRatio M) :=
        mul_le_mul_of_nonneg_left hprod.le hc_pos.le
    _ = pksThresholdRatio M * M := by field_simp [hM₀.ne']
    _ = pksThresholdMass M := by
        rw [pksThresholdRatio_eq_div hMpos.ne', div_mul_cancel₀ _ hMpos.ne']

end CriticalMassLimit

/-! ### 2. Laplace-Transform Formulas for Radial Initial Data -/

section RadialLaplace

/-- For any `z₀`-radially symmetric function `n₀ : ℝ² → ℝ` and `s : ℝ`, the heat weight at `z₀`
equals `π * laplaceTransformFun (fun u ↦ pksRadialSlice n₀ z₀ (√u)) (1 / (4 * s))`. -/
theorem pksHeatWeight_eq_pi_mul_laplaceTransformFun {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hsym : IsRadiallySymmetricAt n₀ z₀) (s : ℝ) :
    pksHeatWeight n₀ z₀ s =
      π * laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)) (1 / (4 * s)) := by
  calc pksHeatWeight n₀ z₀ s
      = pksHeatWeight (fun x ↦ n₀ (x + z₀)) 0 s := by
          simpa using (pksHeatWeight_translate n₀ 0 z₀ s).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin 2),
          Real.exp (-‖x‖ ^ 2 / (4 * s)) * pksRadialSlice n₀ z₀ ‖x‖ := by
          rw [pksHeatWeight_def]
          congr 1; ext x
          rw [sub_zero, pksRadialSlice_norm_eq hsym x]
    _ = π * ∫ ρ in Set.Ioi (0 : ℝ),
          Real.exp (-ρ / (4 * s)) * pksRadialSlice n₀ z₀ (√ρ) := by
          have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
          exact integral_exp_neg_div_mul_radial_eq hdim s (pksRadialSlice n₀ z₀)
    _ = π * laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)) (1 / (4 * s)) := by
          rw [laplaceTransformFun_def]
          refine congrArg (π * ·) (setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_)
          rw [show -ρ / (4 * s) = -(1 / (4 * s)) * ρ by ring]

/-- For any a.e. nonnegative, positive-mass `n₀ ∈ L¹(ℝ²)` that is `z₀`-radially symmetric, the
radial Laplace transform `v ↦ laplaceTransformFun (fun u ↦ pksRadialSlice n₀ z₀ (√u)) v` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_laplaceTransformFun_radialSlice {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hsym : IsRadiallySymmetricAt n₀ z₀) :
    StrictAntiOn
      (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u))) (Set.Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [Set.mem_Ioi] at hv₁ hv₂
  set s₁ : ℝ := 1 / (4 * v₁)
  set s₂ : ℝ := 1 / (4 * v₂)
  have hs₁ : 0 < s₁ := by positivity
  have hs₂ : 0 < s₂ := by positivity
  have hs₂₁ : s₂ < s₁ := div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hhw : pksHeatWeight n₀ z₀ s₂ < pksHeatWeight n₀ z₀ s₁ :=
    pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM z₀ hs₂ hs₁ hs₂₁
  have hv₁_eq : 1 / (4 * s₁) = v₁ := by
    dsimp only [s₁]; have : v₁ ≠ 0 := hv₁.ne'; field_simp
  have hv₂_eq : 1 / (4 * s₂) = v₂ := by
    dsimp only [s₂]; have : v₂ ≠ 0 := hv₂.ne'; field_simp
  rw [pksHeatWeight_eq_pi_mul_laplaceTransformFun hsym s₂,
    pksHeatWeight_eq_pi_mul_laplaceTransformFun hsym s₁, hv₁_eq, hv₂_eq] at hhw
  exact lt_of_mul_lt_mul_left hhw pi_pos.le

/-- Exact Laplace-transform formula for the centered critical time `pksCriticalTimeAt n₀ z₀` of
a `z₀`-radially symmetric datum `n₀ ∈ L¹(ℝ²)` of supercritical mass `M > 8 * π`. -/
theorem pksCriticalTimeAt_eq_laplace {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hsym : IsRadiallySymmetricAt n₀ z₀) :
    pksCriticalTimeAt n₀ z₀ =
      (4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹ := by
  have hM_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by linarith [pi_pos]
  have hT_pos : 0 < pksCriticalTimeAt n₀ z₀ := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z₀
  set v₀ : ℝ := 1 / (4 * pksCriticalTimeAt n₀ z₀)
  have hv₀ : 0 < v₀ := by positivity
  have heq_hw : pksHeatWeight n₀ z₀ (pksCriticalTimeAt n₀ z₀) =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :=
    pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z₀
  rw [pksHeatWeight_eq_pi_mul_laplaceTransformFun hsym] at heq_hw
  have heq_lap : laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)) v₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π := by
    rw [eq_div_iff pi_pos.ne']
    linarith [heq_hw]
  have hinv := strictAntiInvIoi_eq_of_eq
    (strictAntiOn_laplaceTransformFun_radialSlice hn₀_int hn₀_nn hM_pos hsym) hv₀ heq_lap
  rw [hinv]
  have hTne : pksCriticalTimeAt n₀ z₀ ≠ 0 := hT_pos.ne'
  dsimp only [v₀]
  field_simp

/-- **Laplace upper bound for radially symmetric initial data:** for any a.e. nonnegative
`z₀`-radially symmetric datum `n₀ ∈ L¹(ℝ²)` of supercritical mass `M > 8 * π`,
`pksCriticalTime n₀ ≤ (4 * strictAntiInvIoi (L f) (L(M) / π))⁻¹` where `f(u) = n₀(z₀ + √u e₀)`. -/
theorem pksCriticalTime_le_laplace_of_radiallySymmetricAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hsym : IsRadiallySymmetricAt n₀ z₀) :
    pksCriticalTime n₀ ≤
      (4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹ :=
  (pksCriticalTime_le_at hn₀_int hn₀_nn hM z₀).trans_eq
    (pksCriticalTimeAt_eq_laplace hn₀_int hn₀_nn hM hsym)

/-- **Exact Laplace formula for radially non-increasing initial data:** if `n₀ ∈ L¹(ℝ²)` is
a.e. nonnegative, has supercritical mass `M > 8 * π`, and is radially non-increasing around `z₀`,
then `pksCriticalTime n₀ = (4 * strictAntiInvIoi (L f) (L(M) / π))⁻¹`. -/
theorem pksCriticalTime_eq_laplace_of_radiallyNonincreasingAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hrd : IsRadiallyNonincreasingAt n₀ z₀) :
    pksCriticalTime n₀ =
      (4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹ :=
  (pksCriticalTime_eq_center_of_radiallyNonincreasingAt hn₀_int hn₀_nn hM hrd).trans
    (pksCriticalTimeAt_eq_laplace hn₀_int hn₀_nn hM hrd.isRadiallySymmetricAt)

/-- **Blow-up time Laplace upper bound for radially symmetric initial data:** any nonnegative mild
solution up to `T_star` starting from a `z₀`-radially symmetric datum with mass `M > 8 * π`
satisfies `T_star.toReal` and `T_star` bounded by `(4 * strictAntiInvIoi (L f) (L(M) / π))⁻¹`. -/
theorem maximalExistenceTime_le_laplace_of_radiallySymmetricAt
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hsym : IsRadiallySymmetricAt n₀ z₀) :
    T_star.toReal ≤
      (4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹ ∧
    T_star ≤ ENNReal.ofReal
      ((4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹) := by
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hlap := pksCriticalTime_le_laplace_of_radiallySymmetricAt hn.integrable_initial
    hn.nonneg_initial hM hsym
  exact ⟨htc.1.trans hlap, htc.2.trans (ENNReal.ofReal_le_ofReal hlap)⟩

/-- **Blow-up time Laplace bound for radially non-increasing initial data:** any nonnegative mild
solution up to `T_star` starting from a `z₀`-radially non-increasing datum with mass `M > 8 * π`
satisfies `T_star.toReal ≤ pksCriticalTime n₀ = (4 * strictAntiInvIoi (L f) (L(M) / π))⁻¹`. -/
theorem maximalExistenceTime_le_laplace_of_radiallyNonincreasingAt
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hrd : IsRadiallyNonincreasingAt n₀ z₀) :
    T_star.toReal ≤
      (4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹ ∧
    T_star ≤ ENNReal.ofReal
      ((4 * strictAntiInvIoi
        (laplaceTransformFun (fun u : ℝ ↦ pksRadialSlice n₀ z₀ (√u)))
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / π))⁻¹) :=
  maximalExistenceTime_le_laplace_of_radiallySymmetricAt hn hM hrd.isRadiallySymmetricAt

end RadialLaplace

end Papers.arxiv_2306_07076

end
