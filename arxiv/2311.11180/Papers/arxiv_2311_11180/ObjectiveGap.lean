module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/


public import Papers.arxiv_2311_11180.TrajectoryAnalysis

/-!
# Nonsmooth PF-FC: Expected Objective Gap (Theorem 1)

This module proves Theorem 1 of Kamiar Asgari and Michael J. Neely, *Nonsmooth Projection-Free
Optimization with Functional Constraints* (`arXiv:2311.11180`): the general finite-horizon
expected objective-gap bound for arbitrary positive `(η, α, β)` together with the `O(ε)` bound
under Parameter Selection 1 (`T ≥ ε⁻²`) and the exact `O(1 / √T)` bound
`(L * √(D ^ 2 + 2 * δ) + L * D + G * D) * (1 / √T)` under Parameter Selection 2.

## Main declarations

- `PFFCTrajectory.expected_objective_gap_le`
- `PFFCTrajectory.expected_objective_gap_parSel1_le`
- `PFFCTrajectory.expected_objective_gap_parSel2_le`

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{thm:First theorem}` (lines 791–841, proof lines 1058–1286):
  `PFFCTrajectory.expected_objective_gap_le`,
  `PFFCTrajectory.expected_objective_gap_parSel1_le`,
  `PFFCTrajectory.expected_objective_gap_parSel2_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

namespace PFFCTrajectory


section ObjectiveGap

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Theorem 1 (General expected objective gap)**: for any horizon `T ≥ 1` and positive
parameters `params.η, params.α, params.β > 0`,
`E[f(\bar{x}_T)] - f(x^*) ≤ L^2 / (2Tη) + η(D^2 + 2δ)/2 + L^2 / (2α) + α D^2 / (2T)
+ G^2 D^2 β / T`. -/
theorem expected_objective_gap_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ G * ‖u - v‖)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) :
    ∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar ≤
      L ^ 2 / (2 * (T : ℝ) * params.η) + params.η * ((D ^ 2 + 2 * δ) / 2) +
        L ^ 2 / (2 * params.α) + params.α * D ^ 2 / (2 * (T : ℝ)) +
        G ^ 2 * D ^ 2 * params.β / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  obtain ⟨hx_prop, hy_prop⟩ := traj.adapted_and_memLp hadapt hXY hG hL
    hxFeas.1 hdiam hf_lip hh_lip
  have hcore := traj.core_telescoping_ineq hadapt hT hXY hη hα hβ hL hG hδ
    hdiam hf_lip hh_lip hxFeas
  have hW_nonneg_int : 0 ≤ ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
      ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    have hle := norm_vecPosPart_neg_h_le_W (y := fun r ↦ traj.y r ω)
      (W := fun r ↦ traj.W r ω) (g := fun r ↦ traj.g r ω)
      (traj.W_zero ω) (fun r hr i ↦ traj.W_succ r (by omega) ω i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact sub_nonneg.mpr hsq
  have hy_step_nonneg : 0 ≤ (G ^ 2 * params.β / 2) *
      ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hxstar_y_nonneg : 0 ≤ G ^ 2 * params.β * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsaved3 : (params.η / 2) * ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P +
      (∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P) ≤
      (T : ℝ) * L ^ 2 / (2 * params.α) +
        ((params.α + 2 * G ^ 2 * params.β) / 2) * D ^ 2 +
        (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) := by
    have hneg_sum : ∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P =
        -(∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← integral_neg]; congr 1; ext ω; rw [← inner_neg_right, neg_sub]
    linarith [mul_nonneg (half_pos hβ).le hW_nonneg_int]
  have hs_sub_lower : ∑ t ∈ Finset.range T, (∫ ω, prob.f (traj.y t ω) ∂P - prob.f xStar) ≤
      ∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have hsub := integral_inner_stochSubgrad_le (xStar := xStar) (ℱ.le t) (hadapt.s_memLp t htT)
      (hy_prop t htT).1 (hy_prop t htT).2.1 (traj.s_subgrad t htT) (hy_prop t htT).2.2.2.1
    have hneg : ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P =
        -∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P := by
      rw [← integral_neg]; congr 1; ext ω; rw [← inner_neg_right, neg_sub]
    linarith
  have hxBar_mem : ∀ ω, pffcAvg (fun t ↦ traj.x t ω) T ∈ prob.Y := fun ω ↦
    pffcAvg_mem_convex traj.Y_convex hT fun t ht ↦ hXY (traj.x_mem t ht ω)
  have hyBar_mem : ∀ ω, pffcAvg (fun t ↦ traj.y t ω) T ∈ prob.Y := fun ω ↦
    pffcAvg_mem_convex traj.Y_convex hT fun t ht ↦ traj.y_mem hXY ht ω
  have hx_avg_m : AEStronglyMeasurable (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.x t ω by ext ω; rw [pffcAvg_def]]
    exact ((finset_sum_aestronglyMeasurable (Finset.range T)
      (fun t ht ↦ ((hx_prop t (Finset.mem_range.mp ht)).1.mono (ℱ.le t))))).const_smul _
  have hx_avg_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) 2 P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.x t ω by ext ω; rw [pffcAvg_def]]
    exact (finset_sum_memLp_two (Finset.range T)
      (fun t ht ↦ (hx_prop t (Finset.mem_range.mp ht)).2)).const_smul _
  have hy_avg_m : AEStronglyMeasurable (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.y t ω by ext ω; rw [pffcAvg_def]]
    exact ((finset_sum_aestronglyMeasurable (Finset.range T)
      (fun t ht ↦ ((hy_prop t (Finset.mem_range.mp ht)).1.mono (ℱ.le t))))).const_smul _
  have hy_avg_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) 2 P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.y t ω by ext ω; rw [pffcAvg_def]]
    exact (finset_sum_memLp_two (Finset.range T)
      (fun t ht ↦ (hy_prop t (Finset.mem_range.mp ht)).2.1)).const_smul _
  have havg_x_int : Integrable (fun ω ↦ prob.f (pffcAvg (fun t ↦ traj.x t ω) T)) P :=
    (aestronglyMeasurable_and_memLp_mcShane le_rfl traj.Y_nonempty hL hf_lip (hXY hxFeas.1)
      hxBar_mem hx_avg_m hx_avg_lp).2.integrable one_le_two
  have havg_y_int : Integrable (fun ω ↦ prob.f (pffcAvg (fun t ↦ traj.y t ω) T)) P :=
    (aestronglyMeasurable_and_memLp_mcShane le_rfl traj.Y_nonempty hL hf_lip (hXY hxFeas.1)
      hyBar_mem hy_avg_m hy_avg_lp).2.integrable one_le_two
  have hy_diff_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T -
      pffcAvg (fun t ↦ traj.x t ω) T) 2 P := hy_avg_lp.sub hx_avg_lp
  have hQ_norm_sq : (fun ω ↦ ‖traj.Q (T - 1) ω‖ ^ 2) =
      fun ω ↦ (T : ℝ) ^ 2 * ‖pffcAvg (fun t ↦ traj.y t ω) T -
        pffcAvg (fun t ↦ traj.x t ω) T‖ ^ 2 := by
    ext ω; rw [traj.Q_final_eq_card_smul_avg_sub hT ω, norm_smul, Real.norm_of_nonneg hTpos.le,
      mul_pow]
  have hjensen_sum : (T : ℝ) * ∫ ω, prob.f (pffcAvg (fun t ↦ traj.y t ω) T) ∂P -
      (T : ℝ) * prob.f xStar ≤
      ∑ t ∈ Finset.range T, (∫ ω, prob.f (traj.y t ω) ∂P - prob.f xStar) := by
    have hsum_int := finset_sum_integral (Finset.range T)
      (fun t ht ↦ (hy_prop t (Finset.mem_range.mp ht)).2.2.2.1)
    have hint_j := integral_mono (havg_y_int.const_mul (T : ℝ)) hsum_int.1 fun ω ↦ by
      have hj := convexOn_pffcAvg_le hf_conv hT (fun t ht ↦ traj.y_mem hXY ht ω)
      have hmul := mul_le_mul_of_nonneg_left hj hTpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at hmul
    rw [integral_const_mul, hsum_int.2] at hint_j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hlip_bar : (T : ℝ) * ∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P -
      (T : ℝ) * L * ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P ≤
      (T : ℝ) * ∫ ω, prob.f (pffcAvg (fun t ↦ traj.y t ω) T) ∂P := by
    have hint_diff := (hy_diff_lp.integrable one_le_two).norm
    have hint_l := integral_mono (havg_x_int.sub (hint_diff.const_mul L)) havg_y_int fun ω ↦ by
      simp only [Pi.sub_apply]
      have h1 := (le_abs_self _).trans (hf_lip _ (hxBar_mem ω) _ (hyBar_mem ω))
      rw [norm_sub_rev] at h1; linarith
    change (∫ ω, (prob.f (pffcAvg (fun t ↦ traj.x t ω) T) -
        L * ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖) ∂P) ≤
      ∫ ω, prob.f (pffcAvg (fun t ↦ traj.y t ω) T) ∂P at hint_l
    rw [integral_sub havg_x_int (hint_diff.const_mul L), integral_const_mul] at hint_l
    nlinarith [hTpos]
  have hcomp_sq : (T : ℝ) * L *
        ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P -
      (params.η / 2) * ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P ≤ L ^ 2 / (2 * params.η) := by
    set u : ℝ := ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P
    have hvar := sq_integral_le_integral_sq hy_diff_lp.norm
    have hQ_eq_int : ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P = (T : ℝ) ^ 2 *
        ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ^ 2 ∂P := by
      rw [hQ_norm_sq, integral_const_mul]
    have hquad_nn : 0 ≤ (Real.sqrt params.η * ((T : ℝ) * u) - L / Real.sqrt params.η) ^ 2 :=
      sq_nonneg _
    have hid : (Real.sqrt params.η * ((T : ℝ) * u) - L / Real.sqrt params.η) ^ 2 =
        params.η * (T : ℝ) ^ 2 * u ^ 2 - 2 * ((T : ℝ) * L * u) + L ^ 2 / params.η := by
      have hsq_r : Real.sqrt params.η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      field_simp; rw [Real.sq_sqrt hη.le]; ring
    have hmul_div : 0 ≤ (params.η * (T : ℝ) ^ 2 * u ^ 2 -
        2 * ((T : ℝ) * L * u) + L ^ 2 / params.η) / 2 :=
      div_nonneg (hid ▸ hquad_nn) (by norm_num)
    have hrew : (params.η * (T : ℝ) ^ 2 * u ^ 2 - 2 * ((T : ℝ) * L * u) + L ^ 2 / params.η) / 2 =
        L ^ 2 / (2 * params.η) - ((T : ℝ) * L * u - (params.η / 2) * ((T : ℝ) ^ 2 * u ^ 2)) := by
      field_simp; ring
    have hmul_eta := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar (sq_nonneg (T : ℝ)))
      (half_pos hη).le
    rw [← hQ_eq_int] at hmul_eta
    linarith
  have hT_ineq : (T : ℝ) * (∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar) ≤
      L ^ 2 / (2 * params.η) + (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) +
        (T : ℝ) * L ^ 2 / (2 * params.α) +
        ((params.α + 2 * G ^ 2 * params.β) / 2) * D ^ 2 := by linarith
  have hdiv := div_le_div_of_nonneg_right hT_ineq hTpos.le
  have hdiv_lhs : (T : ℝ) * (∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar) /
      (T : ℝ) = ∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar := by field_simp
  have hdiv_rhs : (L ^ 2 / (2 * params.η) + (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) +
      (T : ℝ) * L ^ 2 / (2 * params.α) +
      ((params.α + 2 * G ^ 2 * params.β) / 2) * D ^ 2) / (T : ℝ) =
      L ^ 2 / (2 * (T : ℝ) * params.η) + params.η * ((D ^ 2 + 2 * δ) / 2) +
        L ^ 2 / (2 * params.α) + params.α * D ^ 2 / (2 * (T : ℝ)) +
        G ^ 2 * D ^ 2 * params.β / (T : ℝ) := by field_simp; ring
  linarith

/-- **Theorem 1 (Parameter Selection 1)**: under `parSel1 ε` with `0 < ε` and `1 / ε ^ 2 ≤ T`,
`E[f(\bar{x}_T)] - f(x^*) ≤ (L ^ 2 + D ^ 2 + δ + G ^ 2 * D ^ 2) * ε`. -/
theorem expected_objective_gap_parSel1_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D ε : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel1 ε) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hε : 0 < ε) (hT : 1 ≤ T) (hT_eps : 1 / ε ^ 2 ≤ (T : ℝ))
    (hXY : prob.X ⊆ prob.Y) (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ G * ‖u - v‖)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) :
    ∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar ≤
      (L ^ 2 + D ^ 2 + δ + G ^ 2 * D ^ 2) * ε := by
  have hmain := traj.expected_objective_gap_le hadapt hT hXY
    (parSel1_η_pos hε) (parSel1_α_pos hε) (parSel1_β_pos hε) hL hG hδ
    hf_conv hdiam hf_lip hh_lip hxFeas
  simp only [parSel1_η, parSel1_α, parSel1_β] at hmain
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hinv_T : (T : ℝ)⁻¹ ≤ ε ^ 2 := by
    rw [inv_le_comm₀ hTpos (sq_pos_of_pos hε)]
    simpa only [one_div] using hT_eps
  have hinv_mul_eps : (T : ℝ)⁻¹ * ε⁻¹ ≤ ε := by
    calc (T : ℝ)⁻¹ * ε⁻¹ ≤ ε ^ 2 * ε⁻¹ := mul_le_mul_of_nonneg_right hinv_T (inv_nonneg.mpr hε.le)
      _ = ε := by field_simp
  have ht1 : L ^ 2 / (2 * (T : ℝ) * ε) ≤ (L ^ 2 / 2) * ε := by
    rw [show L ^ 2 / (2 * (T : ℝ) * ε) = (L ^ 2 / 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
  have ht2 : ε⁻¹ * D ^ 2 / (2 * (T : ℝ)) ≤ (D ^ 2 / 2) * ε := by
    rw [show ε⁻¹ * D ^ 2 / (2 * (T : ℝ)) = (D ^ 2 / 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
  have ht3 : G ^ 2 * D ^ 2 * ε⁻¹ / (T : ℝ) ≤ (G ^ 2 * D ^ 2) * ε := by
    rw [show G ^ 2 * D ^ 2 * ε⁻¹ / (T : ℝ) = (G ^ 2 * D ^ 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
  have ht4 : L ^ 2 / (2 * ε⁻¹) = (L ^ 2 / 2) * ε := by field_simp
  have ht5 : ε * ((D ^ 2 + 2 * δ) / 2) = (D ^ 2 / 2 + δ) * ε := by ring
  linarith

/-- **Theorem 1 (Parameter Selection 2)**: under `parSel2 L G D δ T` with `1 ≤ T`, `0 < L`,
`0 < G`, `0 < D`, `0 ≤ δ`,
`E[f(\bar{x}_T)] - f(x^*) ≤ (L * √(D ^ 2 + 2 * δ) + L * D + G * D) * (1 / √T)`. -/
theorem expected_objective_gap_parSel2_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel2 L G D δ T) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y)
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ G * ‖u - v‖)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) :
    ∫ ω, prob.f (pffcAvg (fun t ↦ traj.x t ω) T) ∂P - prob.f xStar ≤
      (L * Real.sqrt (D ^ 2 + 2 * δ) + L * D + G * D) * (1 / Real.sqrt (T : ℝ)) := by
  have hmain := traj.expected_objective_gap_le hadapt hT hXY
    (parSel2_η_pos hL hD hδ hT) (parSel2_α_pos hL hD hT) (parSel2_β_pos hG hD hT)
    hL.le hG.le hδ hf_conv hdiam hf_lip hh_lip hxFeas
  simp only [parSel2_η, parSel2_α, parSel2_β] at hmain
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hSpos : 0 < Real.sqrt (D ^ 2 + 2 * δ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_mul : Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)) =
      Real.sqrt (T : ℝ) * Real.sqrt (D ^ 2 + 2 * δ) := Real.sqrt_mul hTpos.le _
  have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
  have hsqS : Real.sqrt (D ^ 2 + 2 * δ) ^ 2 = D ^ 2 + 2 * δ := Real.sq_sqrt (by positivity)
  have ht1 : L ^ 2 / (2 * (T : ℝ) * (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)))) =
      (L * Real.sqrt (D ^ 2 + 2 * δ) / 2) * (1 / Real.sqrt (T : ℝ)) := by
    rw [hsqrt_mul]; field_simp; rw [hsqT]
  have ht2 : (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) * ((D ^ 2 + 2 * δ) / 2) =
      (L * Real.sqrt (D ^ 2 + 2 * δ) / 2) * (1 / Real.sqrt (T : ℝ)) := by
    rw [hsqrt_mul]; field_simp; rw [hsqS]
  have ht3 : L ^ 2 / (2 * (L * Real.sqrt (T : ℝ) / D)) =
      (L * D / 2) * (1 / Real.sqrt (T : ℝ)) := by field_simp
  have ht4 : (L * Real.sqrt (T : ℝ) / D) * D ^ 2 / (2 * (T : ℝ)) =
      (L * D / 2) * (1 / Real.sqrt (T : ℝ)) := by field_simp; rw [hsqT]
  have ht5 : G ^ 2 * D ^ 2 * (Real.sqrt (T : ℝ) / (G * D)) / (T : ℝ) =
      (G * D) * (1 / Real.sqrt (T : ℝ)) := by field_simp; rw [hsqT]
  linarith

end ObjectiveGap


end PFFCTrajectory

end Papers.arxiv_2311_11180
