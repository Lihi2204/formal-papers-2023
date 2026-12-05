module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_07760.Basic
public import Papers.arxiv_2304_07760.PoissonKernel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection

/-!
# Existence and Uniqueness for the `Δ_ϑ`-Dirichlet Problem (`ϑ > -1/2`)

This module formalizes the existence, Poisson integral representation, and uniqueness half of
Lemma 2.1 of Liu and Xu (`arXiv:2304.07760v1`) for the classical Dirichlet problem `Δ_ϑ u = 0` in
`𝔹ⁿ`, `u = φ` on `𝕊ⁿ⁻¹` with continuous boundary data `φ ∈ C(𝕊ⁿ⁻¹)` when `2 ≤ n` and `ϑ > -1/2`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07760.isInvHarmonicDirichletSol_invPoissonExtension`: for `2 ≤ n`,
  `ϑ > -1/2`, and continuous `φ : Metric.sphere 0 1 → ℝ`, the invariant Poisson extension
  `invPoissonExtension ϑ φ` solves the classical `Δ_ϑ`-Dirichlet problem.
* `Papers.arxiv_2304_07760.eq_invPoissonExtension_of_isInvHarmonicDirichletSol`: uniqueness and
  Poisson representation `u = invPoissonExtension ϑ φ` on `Metric.closedBall 0 1` when `2 ≤ n`
  and `ϑ > -1/2`.

## Source correspondence

`main.tex` (Section 2, lines 271–285, Lemma 2.1):
* `isInvHarmonicDirichletSol_invPoissonExtension`,
  `eq_invPoissonExtension_of_isInvHarmonicDirichletSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07760

open Filter Finset InnerProductSpace Laplacian MeasureTheory Metric
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Boundary continuity and Poisson solution for `ϑ > -1/2` -/

private lemma one_sub_norm_sq_pos_ball {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

private lemma norm_sub_sphere_pos_ball {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hle : 1 - ‖x‖ ≤ ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
    calc 1 - ‖x‖ = ‖(ζ : EuclideanSpace ℝ (Fin n))‖ - ‖x‖ := by rw [hζ1]
      _ ≤ ‖(ζ : EuclideanSpace ℝ (Fin n)) - x‖ := norm_sub_norm_le _ _
      _ = ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := norm_sub_rev _ _
  linarith

private lemma integrable_invPoissonKernel_sphere {n : ℕ} (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      invPoissonKernel ϑ x ζ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hc : Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      invPoissonKernel ϑ x ζ) := by
    simp_rw [invPoissonKernel_apply]
    refine continuous_const.mul (Continuous.div continuous_const ?_ fun ζ ↦
      (Real.rpow_pos_of_pos (norm_sub_sphere_pos_ball hx ζ) _).ne')
    exact (continuous_const.sub continuous_subtype_val).norm.rpow continuous_const
      fun ζ ↦ Or.inl (norm_sub_sphere_pos_ball hx ζ).ne'
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma tendsto_invPoissonIntegral_one_nhdsWithin_ball {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ) (ζ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (invPoissonIntegral ϑ (fun _ ↦ 1))
      (𝓝[Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1] (ζ₀ : EuclideanSpace ℝ (Fin n)))
      (𝓝 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlim_hg := Real.tendsto_ordinaryHypergeometric_one_left
    (a := -ϑ) (b := (n : ℝ) / 2 - 1 - ϑ) (c := (n : ℝ) / 2) (fun m ↦ by positivity) (by linarith)
  rw [show (n : ℝ) / 2 - (-ϑ) - ((n : ℝ) / 2 - 1 - ϑ) = 1 + 2 * ϑ by ring,
    show (n : ℝ) / 2 - (-ϑ) = (n : ℝ) / 2 + ϑ by ring,
    show (n : ℝ) / 2 - ((n : ℝ) / 2 - 1 - ϑ) = 1 + ϑ by ring] at hlim_hg
  have hG1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 + 2 * ϑ) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma ((n : ℝ) / 2 + ϑ) := Real.Gamma_pos_of_pos (by linarith)
  have hG4 : 0 < Real.Gamma (1 + ϑ) := Real.Gamma_pos_of_pos (by linarith)
  have hconst_prod : poissonConst n ϑ *
      (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 + 2 * ϑ) /
        (Real.Gamma ((n : ℝ) / 2 + ϑ) * Real.Gamma (1 + ϑ))) = 1 := by
    rw [poissonConst_def, div_mul_div_comm, div_eq_one_iff_eq (by positivity)]; ring
  have hnorm_sq : Tendsto (fun x : E ↦ ‖x‖ ^ 2) (𝓝[Metric.ball (0 : E) 1] (ζ₀ : E)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : E ↦ ‖x‖ ^ 2) (ζ₀ : E) :=
        (continuous_norm.pow 2).continuousAt
      have hζ1 : ‖(ζ₀ : E)‖ = 1 := by simp
      simpa [hζ1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : ‖x‖ < 1 := by simpa using hx
      change ‖x‖ ^ 2 < 1; nlinarith [norm_nonneg x]
  have hlim_all := (hlim_hg.comp hnorm_sq).const_mul (poissonConst n ϑ)
  rw [hconst_prod] at hlim_all
  refine hlim_all.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, invPoissonIntegral_apply, mul_one]
  exact (integral_invPoissonKernel hn ϑ hx).symm

private lemma boundary_dist_lt_of_nhds {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_eq : ‖x₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ Metric.closedBall 0 1 → dist x x₀ < δ →
      dist (invPoissonExtension ϑ φ x) (φ ⟨x₀, by simpa using hx₀_eq⟩) < ε := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let ζ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x₀, by simpa using hx₀_eq⟩
  obtain ⟨Cφ, hCφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  let Mφ : ℝ := max Cφ 1
  have hMφ : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bound : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |φ ζ| ≤ Mφ := fun ζ ↦
    (hCφ ζ trivial).trans (le_max_left _ _)
  obtain ⟨η, hη, hφ_cont⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := ζ₀))
    (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_invPoissonIntegral_one_nhdsWithin_ball hn hϑ ζ₀)
    (min (1 / 2) (ε / (4 * Mφ))) (lt_min (by norm_num) (by positivity))
  have hbase : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) x₀ :=
      (continuous_const.sub (continuous_norm.pow 2)).continuousAt
    simpa [hx₀_eq] using hc.tendsto
  have hp_pos : 0 < 1 + 2 * ϑ := by linarith
  have hrpow :
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ)) (𝓝 x₀) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const (0 : ℝ) (1 + 2 * ϑ) (Or.inr hp_pos.le)).tendsto
    have h1 := h0.comp hbase
    simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using h1
  have h_off_lim : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) / (η / 2) ^ ((n : ℝ) + 2 * ϑ))
      (𝓝 x₀) (𝓝 0) := by
    simpa using (hrpow.const_mul (poissonConst n ϑ)).div_const ((η / 2) ^ ((n : ℝ) + 2 * ϑ))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.tendsto_nhds_nhds.mp h_off_lim (ε / (8 * Mφ)) (by positivity)
  refine ⟨min (min δ₁ (min δ₂ (η / 2))) η,
    lt_min (lt_min hδ₁ (lt_min hδ₂ (half_pos hη))) hη, fun x hx_cb hx_dist ↦ ?_⟩
  have hx_norm_le : ‖x‖ ≤ 1 := by simpa using hx_cb
  rcases eq_or_lt_of_le hx_norm_le with hx_eq1 | hx_lt1
  · let ζx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x, by simpa using hx_eq1⟩
    rw [invPoissonExtension_eq_on_sphere ϑ φ ζx]
    have hdist_sub : dist ζx ζ₀ < η := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hx_dist (min_le_right _ _)
    exact lt_trans (hφ_cont hdist_sub) (by linarith)
  · have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa using hx_lt1
    rw [invPoissonExtension_eq_of_mem_ball ϑ φ hx_ball, Real.dist_eq]
    have hx_d1 : dist x (ζ₀ : EuclideanSpace ℝ (Fin n)) < δ₁ :=
      lt_of_lt_of_le hx_dist ((min_le_left _ _).trans (min_le_left _ _))
    have hx_d2 : dist x x₀ < δ₂ :=
      lt_of_lt_of_le hx_dist
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx_eta2 : dist x x₀ < η / 2 :=
      lt_of_lt_of_le hx_dist
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hone_close := hδ₁_spec hx_ball hx_d1
    rw [Real.dist_eq, lt_min_iff] at hone_close
    have hone_le : invPoissonIntegral ϑ (fun _ ↦ 1) x ≤ 3 / 2 := by
      linarith [(abs_lt.mp hone_close.1).2]
    have hoff_small : poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
        (η / 2) ^ ((n : ℝ) + 2 * ϑ) ≤ ε / (8 * Mφ) := by
      have h := hδ₂_spec hx_d2
      rw [Real.dist_0_eq_abs] at h
      exact (le_abs_self _).trans h.le
    have hint_k := integrable_invPoissonKernel_sphere ϑ hx_ball
    have hint_diff : Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀)) μ :=
      (hint_k.bdd_mul (hφ.sub continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_eq_abs]
          calc |φ ζ - φ ζ₀| ≤ |φ ζ| + |φ ζ₀| := abs_sub _ _
            _ ≤ Mφ + Mφ := add_le_add (hφ_bound ζ) (hφ_bound ζ₀))).congr
        (Filter.Eventually.of_forall fun ζ ↦ mul_comm _ _)
    have hdecomp : invPoissonIntegral ϑ φ x - φ ζ₀ =
        (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ) +
          φ ζ₀ * (invPoissonIntegral ϑ (fun _ ↦ 1) x - 1) := by
      have h1 : invPoissonIntegral ϑ φ x =
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ) +
            φ ζ₀ * invPoissonIntegral ϑ (fun _ ↦ 1) x := by
        rw [invPoissonIntegral_apply, invPoissonIntegral_apply]
        simp only [mul_one]
        rw [← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add hint_diff (hint_k.const_mul (φ ζ₀))]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        dsimp only
        ring
      linarith
    have hpt_bound : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀)‖ ≤ invPoissonKernel ϑ x ζ * (ε / 4) + ε / 4 := by
      intro ζ
      have hK_pos : 0 < invPoissonKernel ϑ x ζ := invPoissonKernel_pos hn hϑ hx_ball ζ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hK_pos]
      by_cases hcap : dist ζ ζ₀ < η
      · calc invPoissonKernel ϑ x ζ * |φ ζ - φ ζ₀|
            ≤ invPoissonKernel ϑ x ζ * (ε / 4) :=
              mul_le_mul_of_nonneg_left (hφ_cont hcap).le hK_pos.le
          _ ≤ invPoissonKernel ϑ x ζ * (ε / 4) + ε / 4 := by linarith
      · push Not at hcap
        have hdist_sub : η / 2 ≤ ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
          have htri : dist (ζ : EuclideanSpace ℝ (Fin n)) x₀ ≤
              dist (ζ : EuclideanSpace ℝ (Fin n)) x + dist x x₀ := dist_triangle _ _ _
          have hζ_dist : η ≤ dist (ζ : EuclideanSpace ℝ (Fin n)) x₀ := hcap
          rw [dist_eq_norm, dist_comm (ζ : EuclideanSpace ℝ (Fin n)) x,
            dist_eq_norm, dist_eq_norm] at htri
          rw [dist_eq_norm] at hζ_dist hx_eta2
          linarith
        have hK_small : invPoissonKernel ϑ x ζ ≤ ε / (8 * Mφ) := by
          rw [invPoissonKernel_apply, mul_div_assoc']
          have hden_le : (η / 2) ^ ((n : ℝ) + 2 * ϑ) ≤
              ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ) :=
            Real.rpow_le_rpow (by positivity) hdist_sub (by linarith)
          have hnum_nonneg : 0 ≤ poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) :=
            mul_nonneg (poissonConst_pos hn hϑ).le
              (Real.rpow_nonneg (one_sub_norm_sq_pos_ball hx_ball).le _)
          calc poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
                ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ)
              ≤ poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
                  (η / 2) ^ ((n : ℝ) + 2 * ϑ) :=
                div_le_div_of_nonneg_left hnum_nonneg (Real.rpow_pos_of_pos (half_pos hη) _) hden_le
            _ ≤ ε / (8 * Mφ) := hoff_small
        have hφ_diff : |φ ζ - φ ζ₀| ≤ 2 * Mφ := by
          calc |φ ζ - φ ζ₀| ≤ |φ ζ| + |φ ζ₀| := abs_sub _ _
            _ ≤ Mφ + Mφ := add_le_add (hφ_bound ζ) (hφ_bound ζ₀)
            _ = 2 * Mφ := by ring
        have hprod_le : invPoissonKernel ϑ x ζ * |φ ζ - φ ζ₀| ≤ ε / 4 :=
          (mul_le_mul hK_small hφ_diff (abs_nonneg _) (by positivity)).trans_eq
            (by field_simp [hMφ.ne']; ring)
        linarith [mul_pos hK_pos (by linarith : 0 < ε / 4)]
    have hterm1 : |∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ| ≤ 5 * ε / 8 := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ‖
          ≤ ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀)‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (invPoissonKernel ϑ x ζ * (ε / 4) + ε / 4) ∂μ :=
            MeasureTheory.integral_mono hint_diff.norm
              ((hint_k.mul_const (ε / 4)).add (integrable_const (ε / 4))) hpt_bound
        _ = invPoissonIntegral ϑ (fun _ ↦ 1) x * (ε / 4) + ε / 4 := by
            rw [MeasureTheory.integral_add (hint_k.mul_const _) (integrable_const _),
              MeasureTheory.integral_mul_const, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul]
            simp [invPoissonIntegral_apply]
        _ ≤ (3 / 2) * (ε / 4) + ε / 4 := by gcongr
        _ = 5 * ε / 8 := by ring
    have hterm2 : |φ ζ₀ * (invPoissonIntegral ϑ (fun _ ↦ 1) x - 1)| ≤ ε / 4 := by
      rw [abs_mul]
      exact (mul_le_mul (hφ_bound ζ₀) hone_close.2.le (abs_nonneg _) hMφ.le).trans_eq
        (by field_simp [hMφ.ne'])
    rw [hdecomp]
    calc |(∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ) +
          φ ζ₀ * (invPoissonIntegral ϑ (fun _ ↦ 1) x - 1)|
        ≤ |∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            invPoissonKernel ϑ x ζ * (φ ζ - φ ζ₀) ∂μ| +
            |φ ζ₀ * (invPoissonIntegral ϑ (fun _ ↦ 1) x - 1)| := abs_add_le _ _
      _ ≤ 5 * ε / 8 + ε / 4 := add_le_add hterm1 hterm2
      _ < ε := by linarith

/-- **Existence and Poisson representation**: for `2 ≤ n`, `ϑ > -1/2`, and continuous boundary
data `φ : Metric.sphere 0 1 → ℝ`, `invPoissonExtension ϑ φ` solves the classical Dirichlet problem
`Δ_ϑ u = 0` in `𝔹ⁿ`, `u = φ` on `𝕊ⁿ⁻¹`. -/
theorem isInvHarmonicDirichletSol_invPoissonExtension {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ) :
    IsInvHarmonicDirichletSol ϑ φ (invPoissonExtension ϑ φ) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [isInvHarmonicDirichletSol_iff]
  refine ⟨?_, ?_, ?_, fun ζ ↦ invPoissonExtension_eq_on_sphere ϑ φ ζ⟩
  · intro x₀ hx₀
    have hx₀_norm : ‖x₀‖ ≤ 1 := by simpa using hx₀
    rcases lt_or_eq_of_le hx₀_norm with hx₀_lt | hx₀_eq
    · have hx₀_ball : x₀ ∈ Metric.ball (0 : E) 1 := by simpa using hx₀_lt
      have hev : invPoissonExtension ϑ φ =ᶠ[𝓝 x₀] invPoissonIntegral ϑ φ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
        exact invPoissonExtension_eq_of_mem_ball ϑ φ hy
      exact (((contDiffOn_invPoissonIntegral ϑ hφ (m := 0)).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hx₀_ball)).congr hev.symm).continuousWithinAt
    · set ζ₀ : Metric.sphere (0 : E) 1 := ⟨x₀, by simpa using hx₀_eq⟩
      rw [ContinuousWithinAt, invPoissonExtension_eq_on_sphere ϑ φ ζ₀,
        Metric.tendsto_nhdsWithin_nhds]
      exact fun ε hε ↦ boundary_dist_lt_of_nhds hn hϑ hφ hx₀_eq hε
  · exact (contDiffOn_invPoissonIntegral ϑ hφ).congr
      fun _ hx ↦ invPoissonExtension_eq_of_mem_ball ϑ φ hx
  · intro x hx
    rw [invLaplacian_congr_ball ϑ (fun _ hy ↦ invPoissonExtension_eq_of_mem_ball ϑ φ hy) hx]
    exact invLaplacian_invPoissonIntegral_eq_zero ϑ hφ hx

/-- **Uniqueness and Poisson representation**: for `2 ≤ n` and `ϑ > -1/2`, every classical
solution `u` of the `Δ_ϑ`-Dirichlet problem with continuous boundary data `φ` equals
`invPoissonExtension ϑ φ` on `Metric.closedBall 0 1`. -/
theorem eq_invPoissonExtension_of_isInvHarmonicDirichletSol {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 1) :
    u x = invPoissonExtension ϑ φ x := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hh_pos : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < invPoissonExtension ϑ (fun _ ↦ 1) y := by
    intro y hy
    rw [invPoissonExtension_eq_of_mem_ball ϑ (fun _ ↦ 1) hy, invPoissonIntegral_apply]
    simp only [mul_one]
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun ζ ↦ (invPoissonKernel_pos hn hϑ hy ζ).le) (integrable_invPoissonKernel_sphere ϑ hy)]
    have hsupp : Function.support
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ invPoissonKernel ϑ y ζ) =
        Set.univ := by
      ext ζ; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (invPoissonKernel_pos hn hϑ hy ζ).ne'
    rw [hsupp]; simp
  exact isInvHarmonicDirichletSol_unique_of_pos_groundState (by omega : 1 ≤ n)
    (isInvHarmonicDirichletSol_invPoissonExtension hn hϑ continuous_const) hh_pos
    hu (isInvHarmonicDirichletSol_invPoissonExtension hn hϑ hφ) x hx

end Papers.arxiv_2304_07760
