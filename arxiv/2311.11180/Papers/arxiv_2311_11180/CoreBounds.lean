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
# Nonsmooth PF-FC: Three Core Intermediate Bounds

This module defines the auxiliary energy upper bound `pffcGamma` (`\Gamma_T`) and proves the three
core intermediate expectation bounds (`eq:3bounds`) for Algorithm 1 (Nonsmooth PF-FC) from Kamiar
Asgari and Michael J. Neely, *Nonsmooth Projection-Free Optimization with Functional Constraints*
(`arXiv:2311.11180`):

1. Consensus gap `E[‖\bar{y}_T - \bar{x}_T‖]`.
2. Weighted step-length sum `G * ∑_{t=0}^{T-2} E[‖y_{t+1} - y_t‖]`.
3. Terminal virtual-queue and constraint violation `E[‖W_{T-1}‖_2 + ‖[h(y_{T-1})]_+‖_2]`.

Both the multiplier-explicit version (`three_core_bounds_of_sep`, given a separated Lagrange
multiplier `lam`) and the self-contained version (`three_core_bounds`, eliminating `lam` internally
via Lemma 2) are provided as the shared engine for Theorems 2 and 3.

## Main declarations

- `pffcGamma`, `pffcGamma_def`
- `PFFCTrajectory.three_core_bounds_of_sep`
- `PFFCTrajectory.three_core_bounds`

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{eq:Gamma}`, `\label{eq:3bounds}` (lines 2025–2297): `pffcGamma`,
  `PFFCTrajectory.three_core_bounds_of_sep`, `PFFCTrajectory.three_core_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

section Constants

/-- Auxiliary energy upper bound `\Gamma_T` appearing in the constraint-violation and queue-norm
analyses. -/
noncomputable def pffcGamma (η α β L G D δ hStarNorm muNorm lamNorm : ℝ) (T : ℕ) : ℝ :=
  β * hStarNorm ^ 2 + G ^ 2 * D ^ 2 * β + ((T + 1 : ℝ) / (2 * β)) * muNorm ^ 2 +
    (T : ℝ) * L ^ 2 / (2 * α) + α * D ^ 2 / 2 +
    (T : ℝ) * η * ((D ^ 2 + 2 * δ) / 2) + lamNorm ^ 2 / (2 * η)

/-- Definitional unfolding of `pffcGamma`. -/
theorem pffcGamma_def (η α β L G D δ hStarNorm muNorm lamNorm : ℝ) (T : ℕ) :
    pffcGamma η α β L G D δ hStarNorm muNorm lamNorm T =
      β * hStarNorm ^ 2 + G ^ 2 * D ^ 2 * β + ((T + 1 : ℝ) / (2 * β)) * muNorm ^ 2 +
        (T : ℝ) * L ^ 2 / (2 * α) + α * D ^ 2 / 2 +
        (T : ℝ) * η * ((D ^ 2 + 2 * δ) / 2) + lamNorm ^ 2 / (2 * η) := by rfl

/-- Nonnegativity of `pffcGamma` under positive step-size parameters and nonnegative `δ`. -/
theorem pffcGamma_nonneg {η α β L G D δ hStarNorm muNorm lamNorm : ℝ} {T : ℕ}
    (hη : 0 < η) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    0 ≤ pffcGamma η α β L G D δ hStarNorm muNorm lamNorm T := by
  rw [pffcGamma_def]
  positivity

end Constants

namespace PFFCTrajectory

section CoreBounds

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma three_core_bounds_algebra {η β G lamN muN Γ u v w S_y R : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hη : 0 < η) (hβ : 0 < β) (hmuN : 0 ≤ muN) (hΓ_nn : 0 ≤ Γ) (hSy_nn : 0 ≤ S_y)
    (hv_zero : T = 1 → v = 0)
    (hv_lb : v ^ 2 ≤ ((T - 1 : ℕ) : ℝ) * S_y)
    (hbase : (η / 2) * ((T : ℝ) ^ 2 * u ^ 2) - (T : ℝ) * lamN * u +
        ((G ^ 2 * β / 2) * S_y - muN * G * v) + ((β / 4) * w ^ 2 - muN * w) ≤ R)
    (hΓ : Γ = R + (((T : ℝ) + 1) / (2 * β)) * muN ^ 2 + lamN ^ 2 / (2 * η)) :
    (u ≤ Real.sqrt (2 / ((T : ℝ) ^ 2 * η) * Γ) + lamN / ((T : ℝ) * η)) ∧
      (G * v ≤ Real.sqrt (2 * (T : ℝ) / β * Γ) + (T : ℝ) * muN / β) ∧
      (w ≤ Real.sqrt (4 / β * Γ) + 2 * muN / β) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hterm_u : (η / 2) * ((T : ℝ) ^ 2 * (u - lamN / ((T : ℝ) * η)) ^ 2) =
      (η / 2) * ((T : ℝ) ^ 2 * u ^ 2) - (T : ℝ) * lamN * u + lamN ^ 2 / (2 * η) := by
    field_simp; ring
  have hterm_w : (β / 4) * (w - 2 * muN / β) ^ 2 =
      (β / 4) * w ^ 2 - muN * w + (1 / β) * muN ^ 2 := by
    field_simp; ring
  have hmu_id : (1 / β) * muN ^ 2 =
      (((T : ℝ) + 1) / (2 * β)) * muN ^ 2 - ((T : ℝ) - 1) / (2 * β) * muN ^ 2 := by ring
  have h_u_part : (η / 2) * ((T : ℝ) ^ 2 * (u - lamN / ((T : ℝ) * η)) ^ 2) +
      (β / 4) * (w - 2 * muN / β) ^ 2 ≤
      Γ + ((muN * G * v - (G ^ 2 * β / 2) * S_y) - ((T : ℝ) - 1) / (2 * β) * muN ^ 2) := by
    linarith
  have hv_gap : muN * G * v - (G ^ 2 * β / 2) * S_y ≤ ((T : ℝ) - 1) / (2 * β) * muN ^ 2 := by
    rcases eq_or_lt_of_le hT with rfl | hTgt1
    · rw [hv_zero rfl]
      have hterm : 0 ≤ (G ^ 2 * β / 2) * S_y := by positivity
      simp only [mul_zero, zero_sub, Nat.cast_one, sub_self, zero_div]
      linarith
    · have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hTm1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
      have hTm1_pos' : 0 < (T : ℝ) - 1 := hTm1_cast ▸ hTm1_pos
      have hv_le' : v ^ 2 ≤ ((T : ℝ) - 1) * S_y := hTm1_cast ▸ hv_lb
      have hdiv_v : v ^ 2 / ((T : ℝ) - 1) ≤ S_y := by
        rw [div_le_iff₀ hTm1_pos', mul_comm]; exact hv_le'
      have hsq_nn : 0 ≤ (β / 2) * (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 / ((T : ℝ) - 1) := by
        positivity
      have hid : (β / 2) * (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 / ((T : ℝ) - 1) =
          (G ^ 2 * β / 2) * (v ^ 2 / ((T : ℝ) - 1)) - muN * G * v +
            ((T : ℝ) - 1) / (2 * β) * muN ^ 2 := by
        have h1 : (T : ℝ) - 1 ≠ 0 := hTm1_pos'.ne'
        field_simp; ring
      have hv_m := mul_le_mul_of_nonneg_left hdiv_v (by positivity : 0 ≤ G ^ 2 * β / 2)
      linarith
  have h1_nn : 0 ≤ (η / 2) * ((T : ℝ) ^ 2 * (u - lamN / ((T : ℝ) * η)) ^ 2) := by positivity
  have h3_nn : 0 ≤ (β / 4) * (w - 2 * muN / β) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hle : (η / 2) * ((T : ℝ) ^ 2 * (u - lamN / ((T : ℝ) * η)) ^ 2) ≤ Γ := by linarith
    have h1 : (u - lamN / ((T : ℝ) * η)) ^ 2 ≤ 2 / ((T : ℝ) ^ 2 * η) * Γ := by
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 / ((T : ℝ) ^ 2 * η))
      have hcancel : (η / 2) * ((T : ℝ) ^ 2 * (u - lamN / ((T : ℝ) * η)) ^ 2) *
          (2 / ((T : ℝ) ^ 2 * η)) = (u - lamN / ((T : ℝ) * η)) ^ 2 := by field_simp
      rw [hcancel, mul_comm Γ] at hmul; exact hmul
    linarith [Real.le_sqrt_of_sq_le h1]
  · rcases eq_or_lt_of_le hT with rfl | hTgt1
    · rw [hv_zero rfl, mul_zero]; positivity
    · have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hTm1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
      have hTm1_pos' : 0 < (T : ℝ) - 1 := hTm1_cast ▸ hTm1_pos
      have hv_le' : v ^ 2 ≤ ((T : ℝ) - 1) * S_y := hTm1_cast ▸ hv_lb
      have hdiv_v : v ^ 2 / ((T : ℝ) - 1) ≤ S_y := by
        rw [div_le_iff₀ hTm1_pos', mul_comm]; exact hv_le'
      have hid : (β / 2) * (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 / ((T : ℝ) - 1) =
          (G ^ 2 * β / 2) * (v ^ 2 / ((T : ℝ) - 1)) - muN * G * v +
            ((T : ℝ) - 1) / (2 * β) * muN ^ 2 := by
        have h1 : (T : ℝ) - 1 ≠ 0 := hTm1_pos'.ne'
        field_simp; ring
      have hv_m := mul_le_mul_of_nonneg_left hdiv_v (by positivity : 0 ≤ G ^ 2 * β / 2)
      have hle_v : (β / 2) * (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 / ((T : ℝ) - 1) ≤ Γ := by
        linarith
      have hsq_v : (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 ≤ 2 * ((T : ℝ) - 1) / β * Γ := by
        have hmul := mul_le_mul_of_nonneg_right hle_v (by positivity : 0 ≤ 2 * ((T : ℝ) - 1) / β)
        have hcancel : (β / 2) * (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 / ((T : ℝ) - 1) *
            (2 * ((T : ℝ) - 1) / β) = (G * v - ((T : ℝ) - 1) * muN / β) ^ 2 := by
          have hne : (T : ℝ) - 1 ≠ 0 := hTm1_pos'.ne'; field_simp
        rw [hcancel, mul_comm Γ] at hmul; exact hmul
      have hsqrt_v : Real.sqrt (2 * ((T : ℝ) - 1) / β * Γ) ≤ Real.sqrt (2 * (T : ℝ) / β * Γ) :=
        Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hβ.le) hΓ_nn)
      have hlin_v : ((T : ℝ) - 1) * muN / β ≤ (T : ℝ) * muN / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hmuN) hβ.le
      linarith [Real.le_sqrt_of_sq_le hsq_v]
  · have hle : (β / 4) * (w - 2 * muN / β) ^ 2 ≤ Γ := by linarith
    have h1 : (w - 2 * muN / β) ^ 2 ≤ 4 / β * Γ := by
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 4 / β)
      have hcancel : (β / 4) * (w - 2 * muN / β) ^ 2 * (4 / β) = (w - 2 * muN / β) ^ 2 := by
        field_simp
      rw [hcancel, mul_comm Γ] at hmul; exact hmul
    linarith [Real.le_sqrt_of_sq_le h1]

private lemma sep_subgrad_sum_upper {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y) (hG : 0 ≤ G)
    (hy_meas : ∀ t < T, AEStronglyMeasurable[ℱ t] (traj.y t) P)
    (hy_lp : ∀ t < T, MemLp (traj.y t) 2 P)
    (hf_int : ∀ t < T, Integrable (fun ω ↦ prob.f (traj.y t ω)) P)
    (hW_lp : MemLp (fun ω ↦ WithLp.toLp 2 (traj.W (T - 1) ω)) 2 P)
    (hpos_lp : MemLp (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) 2 P)
    (hy_diff_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T -
      pffcAvg (fun t ↦ traj.x t ω) T) 2 P)
    {xStar : V} {μ : Fin k → ℝ} {lam : V}
    (hsep : IsSeparatedLagrangeMultiplier prob.X prob.Y prob.f prob.h (prob.f xStar) μ lam) :
    ∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P ≤
      ‖WithLp.toLp 2 μ‖ *
          (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
            ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) +
        ‖WithLp.toLp 2 μ‖ * G *
          (∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) +
        (T : ℝ) * ‖lam‖ *
          (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hs_lower : ∑ t ∈ Finset.range T, (∫ ω, prob.f (traj.y t ω) ∂P - prob.f xStar) ≤
      ∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have hsub := integral_inner_stochSubgrad_le (xStar := xStar) (ℱ.le t) (hadapt.s_memLp t htT)
      (hy_meas t htT) (hy_lp t htT) (traj.s_subgrad t htT) (hf_int t htT)
    have hneg : ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P =
        -∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P := by
      rw [← integral_neg]; congr 1; ext ω; rw [← inner_neg_right, neg_sub]
    linarith
  have hfx_sub_fy_pt : ∀ ω, (T : ℝ) * prob.f xStar - ∑ t ∈ Finset.range T, prob.f (traj.y t ω) ≤
      ‖WithLp.toLp 2 μ‖ * (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) +
        ‖WithLp.toLp 2 μ‖ * G *
          ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ +
        (T : ℝ) * ‖lam‖ *
          ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ := by
    intro ω
    have hstep_sep : ∀ t ∈ Finset.range T, prob.f xStar - prob.f (traj.y t ω) ≤
        ∑ i : Fin k, μ i * prob.h i (traj.y t ω) +
          ⟪lam, traj.x t ω - traj.y t ω⟫_ℝ := fun t ht ↦ by
      have htT := Finset.mem_range.mp ht
      linarith [hsep.2 (traj.x t ω) (traj.x_mem t htT ω) (traj.y t ω) (traj.y_mem hXY htT ω)]
    have hsum_sep := Finset.sum_le_sum hstep_sep
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_comm] at hsum_sep
    have hinner_avg : ∑ t ∈ Finset.range T, ⟪lam, traj.x t ω - traj.y t ω⟫_ℝ =
        -(T : ℝ) * ⟪lam, pffcAvg (fun t ↦ traj.y t ω) T -
          pffcAvg (fun t ↦ traj.x t ω) T⟫_ℝ := by
      rw [pffcAvg_sub, inner_smul_right, ← inner_sum]
      have hsub_neg : ∑ t ∈ Finset.range T, (traj.y t ω - traj.x t ω) =
          -(∑ t ∈ Finset.range T, (traj.x t ω - traj.y t ω)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by abel
      rw [hsub_neg, inner_neg_right]
      field_simp
    have hcs_lam : -(T : ℝ) * ⟪lam, pffcAvg (fun t ↦ traj.y t ω) T -
          pffcAvg (fun t ↦ traj.x t ω) T⟫_ℝ ≤
        (T : ℝ) * ‖lam‖ * ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ := by
      have h1 := neg_le_abs (⟪lam, pffcAvg (fun t ↦ traj.y t ω) T -
        pffcAvg (fun t ↦ traj.x t ω) T⟫_ℝ)
      have h2 := abs_real_inner_le_norm lam
        (pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T)
      nlinarith [hTpos]
    have hmu_sum : ∑ i : Fin k, ∑ t ∈ Finset.range T, μ i * prob.h i (traj.y t ω) ≤
        (∑ i : Fin k, μ i * traj.W (T - 1) ω i) +
          (∑ i : Fin k, μ i * max 0 (prob.h i (traj.y (T - 1) ω))) +
          ∑ t ∈ Finset.range (T - 1),
            (∑ i : Fin k, μ i * ‖traj.g t ω i‖) * ‖traj.y (t + 1) ω - traj.y t ω‖ := by
      have h1 : ∀ i : Fin k, ∑ t ∈ Finset.range T, μ i * prob.h i (traj.y t ω) ≤
          μ i * traj.W (T - 1) ω i + μ i * max 0 (prob.h i (traj.y (T - 1) ω)) +
            ∑ t ∈ Finset.range (T - 1),
              μ i * (‖traj.g t ω i‖ * ‖traj.y (t + 1) ω - traj.y t ω‖) := by
        intro i
        have htele := sum_h_le_W_add_sum_norm (y := fun r ↦ traj.y r ω) (W := fun r ↦ traj.W r ω)
          (g := fun r ↦ traj.g r ω) (traj.W_nonneg (by omega) ω i)
          (fun t ht ↦ traj.W_succ t ht ω i)
        have hsplit : ∑ t ∈ Finset.range T, prob.h i (traj.y t ω) =
            (∑ t ∈ Finset.range (T - 1), prob.h i (traj.y t ω)) + prob.h i (traj.y (T - 1) ω) := by
          have hs := Finset.sum_range_succ (fun t ↦ prob.h i (traj.y t ω)) (T - 1)
          rwa [Nat.sub_add_cancel hT] at hs
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hle_sum : ∑ t ∈ Finset.range T, prob.h i (traj.y t ω) ≤
            traj.W (T - 1) ω i + max 0 (prob.h i (traj.y (T - 1) ω)) +
              ∑ t ∈ Finset.range (T - 1), ‖traj.g t ω i‖ * ‖traj.y (t + 1) ω - traj.y t ω‖ := by
          linarith [le_max_right (0 : ℝ) (prob.h i (traj.y (T - 1) ω))]
        have hle := mul_le_mul_of_nonneg_left hle_sum (hsep.1 i)
        linarith
      calc ∑ i : Fin k, ∑ t ∈ Finset.range T, μ i * prob.h i (traj.y t ω)
          ≤ ∑ i : Fin k, (μ i * traj.W (T - 1) ω i + μ i * max 0 (prob.h i (traj.y (T - 1) ω)) +
              ∑ t ∈ Finset.range (T - 1),
                μ i * (‖traj.g t ω i‖ * ‖traj.y (t + 1) ω - traj.y t ω‖)) :=
            Finset.sum_le_sum fun i _ ↦ h1 i
        _ = (∑ i : Fin k, μ i * traj.W (T - 1) ω i) +
              (∑ i : Fin k, μ i * max 0 (prob.h i (traj.y (T - 1) ω))) +
              ∑ t ∈ Finset.range (T - 1),
                (∑ i : Fin k, μ i * ‖traj.g t ω i‖) * ‖traj.y (t + 1) ω - traj.y t ω‖ := by
            simp only [Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs_W : ∑ i : Fin k, μ i * traj.W (T - 1) ω i ≤
        ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ := by
      have hid : ∑ i : Fin k, μ i * traj.W (T - 1) ω i =
          ⟪WithLp.toLp 2 μ, WithLp.toLp 2 (traj.W (T - 1) ω)⟫_ℝ := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hid]; exact real_inner_le_norm _ _
    have hcs_pos : ∑ i : Fin k, μ i * max 0 (prob.h i (traj.y (T - 1) ω)) ≤
        ‖WithLp.toLp 2 μ‖ * ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖ := by
      have hid : ∑ i : Fin k, μ i * max 0 (prob.h i (traj.y (T - 1) ω)) =
          ⟪WithLp.toLp 2 μ, vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [vecPosPart_apply, mul_comm]
      rw [hid]; exact real_inner_le_norm _ _
    have hcs_g : ∑ t ∈ Finset.range (T - 1),
          (∑ i : Fin k, μ i * ‖traj.g t ω i‖) * ‖traj.y (t + 1) ω - traj.y t ω‖ ≤
        ‖WithLp.toLp 2 μ‖ * G *
          ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hid : ∑ i : Fin k, μ i * ‖traj.g t ω i‖ =
          ⟪WithLp.toLp 2 μ, WithLp.toLp 2 (fun i ↦ ‖traj.g t ω i‖)⟫_ℝ := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      have hg_lp : ‖WithLp.toLp 2 (fun i : Fin k ↦ ‖traj.g t ω i‖)‖ ≤ G := by
        have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ ‖traj.g t ω i‖)‖ ^ 2 ≤ G ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin k, ‖‖traj.g t ω i‖‖ ^ 2
              = ∑ i : Fin k, ‖traj.g t ω i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp
            _ ≤ G ^ 2 := traj.g_norm_sq_le t (by have := Finset.mem_range.mp ht; omega) ω
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ ‖traj.g t ω i‖))]
      calc ∑ i : Fin k, μ i * ‖traj.g t ω i‖
          = ⟪WithLp.toLp 2 μ, WithLp.toLp 2 (fun i ↦ ‖traj.g t ω i‖)⟫_ℝ := hid
        _ ≤ ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 (fun i ↦ ‖traj.g t ω i‖)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖WithLp.toLp 2 μ‖ * G := mul_le_mul_of_nonneg_left hg_lp (norm_nonneg _)
    linarith
  have hint_W_norm : Integrable (fun ω ↦ ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖) P :=
    (hW_lp.integrable one_le_two).norm
  have hint_pos_norm : Integrable
      (fun ω ↦ ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) P :=
    (hpos_lp.integrable one_le_two).norm
  have hint_diff_norm : Integrable
      (fun ω ↦ ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖) P :=
    (hy_diff_lp.integrable one_le_two).norm
  have hint_step_norm : ∀ t ∈ Finset.range (T - 1),
      Integrable (fun ω ↦ ‖traj.y (t + 1) ω - traj.y t ω‖) P := fun t ht ↦ by
    have hlt := Finset.mem_range.mp ht
    exact (((hy_lp (t + 1) (by omega)).sub (hy_lp t (by omega))).integrable one_le_two).norm
  have hfsum := finset_sum_integral (Finset.range T)
    (fun t ht ↦ hf_int t (Finset.mem_range.mp ht))
  have hrhs_step_sum := finset_sum_integral (Finset.range (T - 1)) hint_step_norm
  let g₁ := fun ω ↦ ‖WithLp.toLp 2 μ‖ * (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
    ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖)
  let g₂ := fun ω ↦ ‖WithLp.toLp 2 μ‖ * G *
    ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖
  let g₃ := fun ω ↦ (T : ℝ) * ‖lam‖ *
    ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖
  have hg₁ : Integrable g₁ P := (hint_W_norm.add hint_pos_norm).const_mul _
  have hg₂ : Integrable g₂ P := hrhs_step_sum.1.const_mul _
  have hg₃ : Integrable g₃ P := hint_diff_norm.const_mul _
  have hint_sep := integral_mono ((integrable_const ((T : ℝ) * prob.f xStar)).sub hfsum.1)
    ((hg₁.add hg₂).add hg₃) hfx_sub_fy_pt
  have hlhs_sep : ∫ ω, ((T : ℝ) * prob.f xStar - ∑ t ∈ Finset.range T, prob.f (traj.y t ω)) ∂P =
      -(∑ t ∈ Finset.range T, (∫ ω, prob.f (traj.y t ω) ∂P - prob.f xStar)) := by
    rw [integral_sub (integrable_const _) hfsum.1, integral_const, probReal_univ, one_smul,
      hfsum.2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hrhs_sep : ∫ ω, (g₁ ω + g₂ ω + g₃ ω) ∂P =
      ‖WithLp.toLp 2 μ‖ *
          (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
            ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) +
        ‖WithLp.toLp 2 μ‖ * G *
          (∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) +
        (T : ℝ) * ‖lam‖ *
          (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P) := by
    have hadd123 : ∫ ω, (g₁ ω + g₂ ω + g₃ ω) ∂P =
        (∫ ω, (g₁ ω + g₂ ω) ∂P) + ∫ ω, g₃ ω ∂P :=
      integral_add (hg₁.add hg₂) hg₃
    have hadd12 : ∫ ω, (g₁ ω + g₂ ω) ∂P = (∫ ω, g₁ ω ∂P) + ∫ ω, g₂ ω ∂P :=
      integral_add hg₁ hg₂
    have hg1_eq : ∫ ω, g₁ ω ∂P = ‖WithLp.toLp 2 μ‖ *
        ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P := integral_const_mul _ _
    have hg2_eq : ∫ ω, g₂ ω ∂P = ‖WithLp.toLp 2 μ‖ * G *
        ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P := by
      rw [show ∫ ω, g₂ ω ∂P = ‖WithLp.toLp 2 μ‖ * G *
          ∫ ω, ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P from
        integral_const_mul _ _, hrhs_step_sum.2]
    have hg3_eq : ∫ ω, g₃ ω ∂P = (T : ℝ) * ‖lam‖ *
        ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P :=
      integral_const_mul _ _
    rw [hadd123, hadd12, hg1_eq, hg2_eq, hg3_eq]
  have hs_neg : ∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P =
      -(∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, traj.y t ω - xStar⟫_ℝ ∂P) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← integral_neg]; congr 1; ext ω; rw [← inner_neg_right, neg_sub]
  change ∫ ω, ((T : ℝ) * prob.f xStar - ∑ t ∈ Finset.range T, prob.f (traj.y t ω)) ∂P ≤
    ∫ ω, (g₁ ω + g₂ ω + g₃ ω) ∂P at hint_sep
  rw [hlhs_sep, hrhs_sep] at hint_sep
  linarith [hs_lower, hs_neg]

omit [CompleteSpace V] in
private lemma terminal_queue_pospart_sq_lb {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y) (hG : 0 ≤ G)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    (hyT_lp : MemLp (traj.y (T - 1)) 2 P)
    (hhT_prop : ∀ i, AEStronglyMeasurable[ℱ (T - 1)] (fun ω ↦ prob.h i (traj.y (T - 1) ω)) P ∧
      MemLp (fun ω ↦ prob.h i (traj.y (T - 1) ω)) 2 P)
    (hW_lp : MemLp (fun ω ↦ WithLp.toLp 2 (traj.W (T - 1) ω)) 2 P)
    (hpos_lp : MemLp (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) 2 P)
    {xStar : V} (hxMem : xStar ∈ prob.X) :
    (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) ^ 2 / 2 -
        2 * ‖vecEval prob.h xStar‖ ^ 2 -
        2 * G ^ 2 * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P ≤
      ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
        ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) ∂P := by
  have hpt_w : ∀ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 / 2 -
        2 * ‖vecEval prob.h xStar‖ ^ 2 - 2 * G ^ 2 * ‖xStar - traj.y (T - 1) ω‖ ^ 2 ≤
      ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
        ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2 := fun ω ↦ by
    have horth := norm_sq_vecPosPart_add_neg (fun i ↦ prob.h i (traj.y (T - 1) ω))
    have heq_eval : WithLp.toLp 2 (fun i ↦ prob.h i (traj.y (T - 1) ω)) =
        vecEval prob.h (traj.y (T - 1) ω) := rfl
    rw [heq_eval] at horth
    have htri_h : ‖vecEval prob.h (traj.y (T - 1) ω)‖ ≤
        ‖vecEval prob.h xStar‖ + G * ‖xStar - traj.y (T - 1) ω‖ := by
      have h1 : ‖vecEval prob.h (traj.y (T - 1) ω)‖ ≤
          ‖vecEval prob.h xStar‖ +
            ‖vecEval prob.h (traj.y (T - 1) ω) - vecEval prob.h xStar‖ := norm_le_insert' _ _
      have hy_mem : traj.y (T - 1) ω ∈ prob.Y := traj.y_mem hXY (by omega : T - 1 < T) ω
      have h2 := norm_vecEval_sub_le_of_lipschitz hG hh_lip hG_sum hy_mem (hXY hxMem)
      rw [norm_sub_rev (traj.y (T - 1) ω) xStar] at h2
      linarith
    have hsq_h : ‖vecEval prob.h (traj.y (T - 1) ω)‖ ^ 2 ≤
        2 * ‖vecEval prob.h xStar‖ ^ 2 + 2 * G ^ 2 * ‖xStar - traj.y (T - 1) ω‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri_h 2
      have h2ab : (‖vecEval prob.h xStar‖ + G * ‖xStar - traj.y (T - 1) ω‖) ^ 2 ≤
          2 * ‖vecEval prob.h xStar‖ ^ 2 + 2 * (G * ‖xStar - traj.y (T - 1) ω‖) ^ 2 := by
        nlinarith [sq_nonneg (‖vecEval prob.h xStar‖ - G * ‖xStar - traj.y (T - 1) ω‖)]
      linarith [mul_pow G ‖xStar - traj.y (T - 1) ω‖ 2]
    have hpos_le : ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖ ^ 2 ≤
        ‖vecEval prob.h (traj.y (T - 1) ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_vecPosPart_le _) 2
    have hneg_le : ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_vecPosPart_neg_h_le_W
        (y := fun r ↦ traj.y r ω) (W := fun r ↦ traj.W r ω) (g := fun r ↦ traj.g r ω)
        (traj.W_zero ω) (fun r hr i ↦ traj.W_succ r (by omega) ω i)) 2
    have h2sum : (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 ≤
        2 * ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 +
          2 * ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖ ^ 2 := by
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ -
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖)]
    linarith
  have hw_sq_le : (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) ^ 2 ≤
      ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 ∂P :=
    sq_integral_le_integral_sq (hW_lp.norm.add hpos_lp.norm)
  have hint_sum_sq : Integrable (fun ω ↦ (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
      ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2) P :=
    (hW_lp.norm.add hpos_lp.norm).integrable_norm_pow two_ne_zero |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hint_xyT : Integrable (fun ω ↦ ‖xStar - traj.y (T - 1) ω‖ ^ 2) P :=
    ((memLp_const xStar).sub hyT_lp).integrable_norm_pow two_ne_zero
  have hint_WT_sq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2) P :=
    hW_lp.integrable_norm_pow two_ne_zero
  have hint_posT_sq : Integrable
      (fun ω ↦ ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) P := by
    have hlp_neg : MemLp (fun ω ↦ vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))) 2 P := by
      have heq : (fun ω ↦ vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))) =
          fun ω ↦ WithLp.toLp 2 (fun i ↦ max 0 (-prob.h i (traj.y (T - 1) ω))) :=
        funext fun ω ↦ vecPosPart_def _
      rw [heq]
      refine memLp_toLp_two_of_coord (fun i ↦
        (continuous_const.max continuous_neg).comp_aestronglyMeasurable
          ((hhT_prop i).1.mono (ℱ.le (T - 1)))) fun i ↦ ?_
      refine MemLp.mono' (hhT_prop i).2.norm
        ((continuous_const.max continuous_neg).comp_aestronglyMeasurable
          ((hhT_prop i).1.mono (ℱ.le (T - 1))))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
    exact hlp_neg.integrable_norm_pow two_ne_zero
  have hlhs_w_int : Integrable (fun ω ↦ (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 / 2 -
        2 * ‖vecEval prob.h xStar‖ ^ 2 - 2 * G ^ 2 * ‖xStar - traj.y (T - 1) ω‖ ^ 2) P :=
    ((hint_sum_sq.div_const 2).sub (integrable_const _)).sub (hint_xyT.const_mul _)
  have hint_mono_w := integral_mono hlhs_w_int (hint_WT_sq.sub hint_posT_sq) hpt_w
  let fw1 := fun ω ↦ (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
    ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 / 2
  let fw2 := fun ω ↦ fw1 ω - 2 * ‖vecEval prob.h xStar‖ ^ 2
  have hfw1 : Integrable fw1 P := hint_sum_sq.div_const 2
  have hfw2 : Integrable fw2 P := hfw1.sub (integrable_const _)
  change ∫ ω, (fw2 ω - 2 * G ^ 2 * ‖xStar - traj.y (T - 1) ω‖ ^ 2) ∂P ≤
    ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
      ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) ∂P at hint_mono_w
  rw [integral_sub hfw2 (hint_xyT.const_mul _), integral_const_mul,
    show (∫ ω, fw2 ω ∂P) = ∫ ω, (fw1 ω - 2 * ‖vecEval prob.h xStar‖ ^ 2) ∂P from rfl,
    integral_sub hfw1 (integrable_const _), integral_const, probReal_univ, one_smul,
    show (∫ ω, fw1 ω ∂P) = (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
      ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ^ 2 ∂P) / 2 from integral_div _ _]
    at hint_mono_w
  linarith

/-- Auxiliary form of the three core intermediate bounds (`eq:3bounds`) given an explicit
separated Lagrange multiplier `lam : V`. -/
theorem three_core_bounds_of_sep {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) {μ : Fin k → ℝ} {lam : V}
    (hsep : IsSeparatedLagrangeMultiplier prob.X prob.Y prob.f prob.h (prob.f xStar) μ lam) :
    let Γ := pffcGamma params.η params.α params.β L G D δ
      ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ T
    (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P ≤
        Real.sqrt (2 / ((T : ℝ) ^ 2 * params.η) * Γ) + ‖lam‖ / ((T : ℝ) * params.η)) ∧
      (G * ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P ≤
        Real.sqrt (2 * (T : ℝ) / params.β * Γ) + (T : ℝ) * ‖WithLp.toLp 2 μ‖ / params.β) ∧
      (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P ≤
        Real.sqrt (4 / params.β * Γ) + 2 * ‖WithLp.toLp 2 μ‖ / params.β) := by
  dsimp only
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hh_lipG : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y,
      |prob.h i u - prob.h i v| ≤ G * ‖u - v‖ :=
    lipschitz_of_sq_sum_le hG hh_lip hG_sum
  obtain ⟨hx_prop, hy_prop⟩ := traj.adapted_and_memLp hadapt hXY hG hL
    hxFeas.1 hdiam hf_lip hh_lipG
  have hcore := traj.core_telescoping_ineq hadapt hT hXY hη hα hβ hL hG hδ
    hdiam hf_lip hh_lipG hxFeas
  have havg_memLp : ∀ (seq : ℕ → Ω → V),
      (∀ t < T, AEStronglyMeasurable[ℱ t] (seq t) P ∧ MemLp (seq t) 2 P) →
      MemLp (fun ω ↦ pffcAvg (fun t ↦ seq t ω) T) 2 P := fun seq hseq ↦ by
    have heq : (fun ω ↦ pffcAvg (fun t ↦ seq t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, seq t ω := funext fun ω ↦ rfl
    rw [heq]
    exact (finset_sum_memLp_two (Finset.range T)
      (fun t ht ↦ (hseq t (Finset.mem_range.mp ht)).2)).const_smul _
  have hy_diff_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T -
      pffcAvg (fun t ↦ traj.x t ω) T) 2 P :=
    (havg_memLp traj.y (fun t ht ↦ ⟨(hy_prop t ht).1, (hy_prop t ht).2.1⟩)).sub
      (havg_memLp traj.x hx_prop)
  have hW_lp : MemLp (fun ω ↦ WithLp.toLp 2 (traj.W (T - 1) ω)) 2 P :=
    memLp_toLp_two_of_coord
      (fun i ↦ ((hy_prop (T - 1) (by omega)).2.2.2.2.2.2 i).1.mono (ℱ.le (T - 1)))
      (fun i ↦ ((hy_prop (T - 1) (by omega)).2.2.2.2.2.2 i).2)
  have hpos_lp : MemLp (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) 2 P := by
    have heq : (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) =
        fun ω ↦ WithLp.toLp 2 (fun i ↦ max 0 (prob.h i (traj.y (T - 1) ω))) :=
      funext fun ω ↦ vecPosPart_def _
    rw [heq]
    refine memLp_toLp_two_of_coord
      (fun i ↦ (continuous_const.max continuous_id).comp_aestronglyMeasurable
        (((hy_prop (T - 1) (by omega)).2.2.1 i).1.mono (ℱ.le (T - 1)))) fun i ↦ ?_
    refine MemLp.mono' ((hy_prop (T - 1) (by omega)).2.2.1 i).2.norm
      ((continuous_const.max continuous_id).comp_aestronglyMeasurable
        (((hy_prop (T - 1) (by omega)).2.2.1 i).1.mono (ℱ.le (T - 1))))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hs_upper_int := sep_subgrad_sum_upper traj hadapt hT hXY hG
    (fun t ht ↦ (hy_prop t ht).1) (fun t ht ↦ (hy_prop t ht).2.1)
    (fun t ht ↦ (hy_prop t ht).2.2.2.1) hW_lp hpos_lp hy_diff_lp hsep
  have hQ_lb : (T : ℝ) ^ 2 *
        (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P) ^ 2 ≤
      ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P := by
    have hQ_norm_sq : (fun ω ↦ ‖traj.Q (T - 1) ω‖ ^ 2) =
        fun ω ↦ (T : ℝ) ^ 2 * ‖pffcAvg (fun t ↦ traj.y t ω) T -
          pffcAvg (fun t ↦ traj.x t ω) T‖ ^ 2 := by
      ext ω; rw [traj.Q_final_eq_card_smul_avg_sub hT ω, norm_smul, Real.norm_of_nonneg hTpos.le,
        mul_pow]
    rw [hQ_norm_sq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq hy_diff_lp.norm) (sq_nonneg _)
  have hv_lb : (∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) ^ 2 ≤
      ((T - 1 : ℕ) : ℝ) *
        ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P := by
    have h1 : (∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) ^ 2 ≤
        ((T - 1 : ℕ) : ℝ) *
          ∑ t ∈ Finset.range (T - 1), (∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) ^ 2 := by
      let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (T - 1)) a (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
      linarith
    have h2 : ∑ t ∈ Finset.range (T - 1), (∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) ^ 2 ≤
        ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P :=
      Finset.sum_le_sum fun t ht ↦ by
        have hlt := Finset.mem_range.mp ht
        exact sq_integral_le_integral_sq
          ((hy_prop (t + 1) (by omega)).2.1.sub (hy_prop t (by omega)).2.1).norm
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hw_lb := terminal_queue_pospart_sq_lb traj hT hXY hG hh_lip hG_sum
    (hy_prop (T - 1) (by omega)).2.1 (hy_prop (T - 1) (by omega)).2.2.1 hW_lp hpos_lp hxFeas.1
  have hbase : (params.η / 2) * ((T : ℝ) ^ 2 *
        (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P) ^ 2) -
      (T : ℝ) * ‖lam‖ *
        (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P) +
      ((G ^ 2 * params.β / 2) *
          ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P -
        ‖WithLp.toLp 2 μ‖ * G *
          (∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P)) +
      ((params.β / 4) * (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) ^ 2 -
        ‖WithLp.toLp 2 μ‖ * (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P)) ≤
      params.β * ‖vecEval prob.h xStar‖ ^ 2 + G ^ 2 * D ^ 2 * params.β +
        (T : ℝ) * L ^ 2 / (2 * params.α) + params.α * D ^ 2 / 2 +
        (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) := by
    have hQ_m := mul_le_mul_of_nonneg_left hQ_lb (half_pos hη).le
    have hw_m := mul_le_mul_of_nonneg_left hw_lb (half_pos hβ).le
    linarith only [hcore, hs_upper_int, hQ_m, hw_m]
  have hΓ_nn : 0 ≤ pffcGamma params.η params.α params.β L G D δ
      ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ T :=
    pffcGamma_nonneg hη hα hβ hδ
  have hSy_nn : 0 ≤ ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_zero : T = 1 →
      ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P = 0 :=
    fun h1 ↦ by simp [h1]
  have hΓ_eq : pffcGamma params.η params.α params.β L G D δ
        ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ T =
      (params.β * ‖vecEval prob.h xStar‖ ^ 2 + G ^ 2 * D ^ 2 * params.β +
        (T : ℝ) * L ^ 2 / (2 * params.α) + params.α * D ^ 2 / 2 +
        (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2)) +
      (((T : ℝ) + 1) / (2 * params.β)) * ‖WithLp.toLp 2 μ‖ ^ 2 + ‖lam‖ ^ 2 / (2 * params.η) := by
    rw [pffcGamma_def]; ring
  exact three_core_bounds_algebra hT hη hβ (norm_nonneg _) hΓ_nn hSy_nn hv_zero hv_lb hbase hΓ_eq

/-- **Three core intermediate bounds (`eq:3bounds`)** for `E[‖yBar_T - xBar_T‖]`,
`G * ∑_{t=0}^{T-2} E[‖y_{t+1} - y_t‖]`, and `E[‖W_{T-1}‖_2 + ‖[h(y_{T-1})]_+‖_2]`, eliminating
the separated Lagrange multiplier internally via `exists_separatedLagrangeMultiplier`. -/
theorem three_core_bounds {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    let Γ := pffcGamma params.η params.α params.β L G D δ
      ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ (L + G * ‖WithLp.toLp 2 μ‖) T
    (∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P ≤
        Real.sqrt (2 / ((T : ℝ) ^ 2 * params.η) * Γ) +
          (L + G * ‖WithLp.toLp 2 μ‖) / ((T : ℝ) * params.η)) ∧
      (G * ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P ≤
        Real.sqrt (2 * (T : ℝ) / params.β * Γ) + (T : ℝ) * ‖WithLp.toLp 2 μ‖ / params.β) ∧
      (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P ≤
        Real.sqrt (4 / params.β * Γ) + 2 * ‖WithLp.toLp 2 μ‖ / params.β) := by
  intro Γ
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  obtain ⟨lam, hsep, hlam_le⟩ := exists_separatedLagrangeMultiplier hXY hX traj.Y_convex
    hf_conv hh_conv hL hGi hG hf_lip hh_lip hG_sum hxOpt hμ
  obtain ⟨h1, h2, h3⟩ := traj.three_core_bounds_of_sep hadapt hT hXY hη hα hβ hL hG hδ
    hdiam hf_lip hh_lip hG_sum hxOpt.1 hsep
  have hΓ_le : pffcGamma params.η params.α params.β L G D δ
      ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ T ≤ Γ := by
    simp only [pffcGamma_def, Γ]
    have hsq := pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2
    linarith [div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * params.η)]
  refine ⟨?_, ?_, ?_⟩
  · have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΓ_le
      (by positivity : 0 ≤ 2 / ((T : ℝ) ^ 2 * params.η)))
    have hd := div_le_div_of_nonneg_right hlam_le (by positivity : 0 ≤ (T : ℝ) * params.η)
    linarith
  · have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΓ_le
      (by positivity : 0 ≤ 2 * (T : ℝ) / params.β))
    linarith
  · have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΓ_le
      (by positivity : 0 ≤ 4 / params.β))
    linarith


end CoreBounds

end PFFCTrajectory

end Papers.arxiv_2311_11180
