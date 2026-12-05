module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.StochasticCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Main Convergence Theorems, Corollary 3.6, Remarks 3.7–3.9, and Non-Vacuity Witnesses

Completes the formalization of Section 3.4 and Appendix B.2 of `arXiv:2308.00522v1`:

1. **Per-Round Reduction & Smooth Rollout Telescope**:
   `appendix_b2_round_reduction_le` and `fedLADARollout_smooth_telescope_le`.
2. **Repaired Stochastic Convergence Theorem 3.5 (`\label{convergence_rate}`,
   `src/convergence_analysis.tex:39-52`, `src/appendix.tex:569-609`)**:
   - `fedLADA_convergence_rate_partial`: unconditional finite-time bound directly on the canonical
     infinite trajectory probability space `(TrajSample m cfg.K Ω, trajMeasure m S cfg.K μ)` for
     all `1 ≤ S ≤ m` using `constC_eff`, `ϑ_min`, and `constPsi_partial`.
   - `fedLADA_convergence_rate`: full-participation specialization (`S = m`) concluding
     `constPsi_repaired`.
3. **Corollary 3.6 & Remarks 3.7–3.9**:
   - `constPsi_repaired_corollary_eq`: exact decomposition under `η_l = 1 / √(K * T)` and
     `η_g = √S` into `A₁ / √(S K T) + A₂ / (K T) + A₃ / T + A₄ / (T √T)`.
   - `fedLADA_convergence_rate_corollary` (`S = m`) and `fedLADA_convergence_rate_partial_corollary`
     (`1 ≤ S ≤ m`, exposing the partial-participation heterogeneity term `A_het / √T`).
   - Remark 3.7 (`src/convergence_analysis.tex:61-63`) is a qualitative prose remark noting the
     `T`-vanishing vs. constant variance/heterogeneity decomposition visible in `constPsi_repaired`
     and `constPsi_partial`.
   - `linear_speedup_round_complexity` (Remark 3.8).
   - `exists_optimal_alpha_in_Ioo` (Remark 3.9).
4. **Joint Intended-Domain Non-Vacuity Witnesses (`d = 2, m = 2` heterogeneous objectives)**:
   `joint_non_vacuity_witness`, `joint_stochastic_non_vacuity_witness` (`G_ϑ = 2`), and
   `joint_stochastic_non_vacuity_witness_small_Gvartheta` (`G_ϑ = 1/2 < 1`, instantiating
   `fedLADA_convergence_rate_partial` on `boolUniformMeasure` with `S = 1`).

## Main declarations

- `Papers.arxiv_2308_00522.appendix_b2_round_reduction_le`
- `Papers.arxiv_2308_00522.fedLADARollout_smooth_telescope_le`
- `Papers.arxiv_2308_00522.fedLADA_convergence_rate_partial`
- `Papers.arxiv_2308_00522.fedLADA_convergence_rate`
- `Papers.arxiv_2308_00522.constPsi_repaired_corollary_eq`
- `Papers.arxiv_2308_00522.fedLADA_convergence_rate_corollary`
- `Papers.arxiv_2308_00522.partialRatio_le_one`
- `Papers.arxiv_2308_00522.fedLADA_convergence_rate_partial_corollary`
- `Papers.arxiv_2308_00522.linear_speedup_round_complexity`
- `Papers.arxiv_2308_00522.exists_optimal_alpha_in_Ioo`
- `Papers.arxiv_2308_00522.hetTrigObj2D`, `Papers.arxiv_2308_00522.hetTrigGrad2D`,
  `Papers.arxiv_2308_00522.hetStochGrad2D`,
  `Papers.arxiv_2308_00522.joint_non_vacuity_witness`,
  `Papers.arxiv_2308_00522.joint_stochastic_non_vacuity_witness`,
  `Papers.arxiv_2308_00522.joint_stochastic_non_vacuity_witness_small_Gvartheta`

## Source correspondence

- `src/convergence_analysis.tex:39-71`: Theorem 3.5, Corollary 3.6,
  Remark 3.7 (prose), Remark 3.8, and Remark 3.9.
- `src/appendix.tex:562-609`: Per-round reduction, telescoping over rounds `0..T-1`, and rate
  specialization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ## Section 1: Per-Round Appendix B.2 Reduction and Smooth Rollout Telescope -/

section DeterministicTelescopes

variable {d m : ℕ}

/-- **Appendix B.2 Per-Round Step-Size and Preconditioner Reduction (`src/appendix.tex:582-595`)**:
reduces the combined `R₁ + R₂ + R₃` upper bound via `ϑ_min ≤ (ϑ_0)_j` and step-size bounds. -/
theorem appendix_b2_round_reduction_le (cfg : FedLADAParams)
    {S : ℕ} {L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ D_0 M : ℝ}
    (grad_z ϑ_0 : EuclideanSpace ℝ (Fin d))
    (v_curr v_next : Fin d → ℝ)
    (hϑ_min : 0 ≤ ϑ_min) (hϑ : ∀ j : Fin d, ϑ_min ≤ ϑ_0 j)
    (hC : 0 ≤ constC cfg.β₁ cfg.K)
    (hη_eff : 0 ≤ cfg.effLR * cfg.η_l)
    (hD0 : 0 ≤ D_0) (hM : 0 ≤ M)
    (hη_L : 2 * L * (cfg.effLR * cfg.η_l) ^ 2 ≤ (cfg.effLR * cfg.η_l) / 2)
    (hη_part :
      2 * (cfg.effLR * cfg.η_l) ^ 2 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ ^ 2 /
          ((S : ℝ) * ((m : ℝ) - 1)) ≤
        (1 + μ) * cfg.β₁ * (cfg.effLR * cfg.η_l) / (16 * G_ϑ)) :
    let C := constC cfg.β₁ cfg.K
    let C2 := constC2 cfg.α a cfg.K G_ϑ
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc_appendix d S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let η_eff := cfg.effLR * cfg.η_l
    (2 * η_eff ^ 2 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ ^ 2 / ((S : ℝ) * ((m : ℝ) - 1)) -
        (1 + μ) * cfg.β₁ * η_eff / (16 * G_ϑ)) * M +
      (2 * L * η_eff ^ 2 - η_eff / 2) * D_0 -
      (η_eff * C) * ‖hadamard grad_z (vecSqrt ϑ_0)‖ ^ 2 +
      η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
      (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
        η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
        ∑ j : Fin d, (v_next j - v_curr j) +
      (η_eff * cfg.η_l ^ 2) *
        ((1 + μ) * G_ϑ * L ^ 2 * C2 * Gc / 2 +
          (1 + μ) * G_ϑ * L ^ 2 * C3 * σ2 / 2) +
      η_eff ^ 3 *
        ((1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc / (2 * cfg.α ^ 2)) ≤
    -(η_eff * C * ϑ_min) * ‖grad_z‖ ^ 2 +
      η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
      (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
        η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
        ∑ j : Fin d, (v_next j - v_curr j) +
      (η_eff * cfg.η_l ^ 2) *
        ((1 + μ) * G_ϑ * L ^ 2 * C2 * Gc / 2 +
          (1 + μ) * G_ϑ * L ^ 2 * C3 * σ2 / 2) +
      η_eff ^ 3 *
        ((1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc / (2 * cfg.α ^ 2)) := by
  intro C C2 C3 Gc σ2 η_eff
  have hgrad_low := mul_norm_sq_le_norm_hadamard_vecSqrt_sq (x := grad_z) hϑ_min hϑ
  have hgrad_scaled :
      (η_eff * C) * (ϑ_min * ‖grad_z‖ ^ 2) ≤
        (η_eff * C) * ‖hadamard grad_z (vecSqrt ϑ_0)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hgrad_low (mul_nonneg hη_eff hC)
  have hD0_nonpos : (2 * L * η_eff ^ 2 - η_eff / 2) * D_0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη_L) hD0
  have hM_nonpos :
      (2 * η_eff ^ 2 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ ^ 2 / ((S : ℝ) * ((m : ℝ) - 1)) -
        (1 + μ) * cfg.β₁ * η_eff / (16 * G_ϑ)) * M ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη_part) hM
  linarith

/-- **Unconditional Smoothness Descent Telescope Along a FedLADA Rollout
(`src/appendix.tex:218-224, 597-601`)**:
telescopes the `L`-smooth descent inequality on `z^t = (st t).z cfg` over `t ∈ Finset.range T`. -/
theorem fedLADARollout_smooth_telescope_le (cfg : FedLADAParams)
    (hm : 0 < m)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0) (hα : cfg.α ≠ 0)
    (S_seq : ℕ → Finset (Fin m)) (hS : ∀ t, (S_seq t).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L f_star : ℝ}
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (hf_star : ∀ x, f_star ≤ globalObj F_loc x)
    (T : ℕ) :
    let st := fedLADARollout cfg S_seq x₀ g
    let η_eff := cfg.effLR * cfg.η_l
    (∑ t ∈ Finset.range T,
        η_eff * ⟪globalGrad gradF_loc ((st t).z cfg),
          roundAdaptiveDirection cfg (S_seq t) (st t) (g t)⟫) ≤
      (globalObj F_loc x₀ - f_star) +
        (L / 2) * η_eff ^ 2 *
          ∑ t ∈ Finset.range T,
            ‖roundAdaptiveDirection cfg (S_seq t) (st t) (g t)‖ ^ 2 := by
  intro st η_eff
  have hstep : ∀ t : ℕ,
      η_eff * ⟪globalGrad gradF_loc ((st t).z cfg),
          roundAdaptiveDirection cfg (S_seq t) (st t) (g t)⟫ ≤
        (globalObj F_loc ((st t).z cfg) - globalObj F_loc ((st (t + 1)).z cfg)) +
          (L / 2) * η_eff ^ 2 *
            ‖roundAdaptiveDirection cfg (S_seq t) (st t) (g t)‖ ^ 2 := by
    intro t
    have hdesc := hSmooth.global_descent_le hm ((st t).z cfg) ((st (t + 1)).z cfg)
    have hz_diff :
        (st (t + 1)).z cfg - (st t).z cfg =
          -(η_eff • roundAdaptiveDirection cfg (S_seq t) (st t) (g t)) := by
      have hz := fedLADARollout_z_succ cfg hηg hηl hK hα S_seq t (hS t) x₀ g
      change (fedLADARollout cfg S_seq x₀ g (t + 1)).z cfg -
        (fedLADARollout cfg S_seq x₀ g t).z cfg = _
      rw [hz, sub_sub_cancel_left]
    rw [hz_diff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hstep t
  have htel :
      (∑ t ∈ Finset.range T,
          (globalObj F_loc ((st t).z cfg) - globalObj F_loc ((st (t + 1)).z cfg))) =
        globalObj F_loc ((st 0).z cfg) - globalObj F_loc ((st T).z cfg) := by
    have hneg := sum_range_sub_eq (fun t ↦ -globalObj F_loc ((st t).z cfg)) T
    linarith [show (∑ t ∈ Finset.range T,
        (-globalObj F_loc ((st (t + 1)).z cfg) - -globalObj F_loc ((st t).z cfg))) =
      ∑ t ∈ Finset.range T,
        (globalObj F_loc ((st t).z cfg) - globalObj F_loc ((st (t + 1)).z cfg)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [Finset.sum_add_distrib, htel,
    ← Finset.mul_sum (s := Finset.range T) (a := L / 2 * η_eff ^ 2)] at hsum
  have hz0 : (st 0).z cfg = x₀ := fedLADAGlobalInit_z hα x₀
  rw [hz0] at hsum
  have hfT : f_star ≤ globalObj F_loc ((st T).z cfg) := hf_star _
  linarith

end DeterministicTelescopes

/-! ## Section 2: Unconditional Repaired Theorem 3.5 Over `trajMeasure` -/

section MainConvergence

/-- **Repaired Theorem 3.5 under General Partial Participation (`1 ≤ S ≤ m`)**
(`\label{convergence_rate}`, `src/convergence_analysis.tex:39-52`, `src/appendix.tex:569-609`):
directly on `(TrajSample m cfg.K Ω, trajMeasure m S cfg.K μ)`, telescoping
`traj_round_expected_descent_partial_le` across rounds `0..T-1` yields:
`(1 / T) * ∑_{t=0}^{T-1} 𝔼‖∇F(z^t)‖^2 ≤ (F(x₀) - f_*) / (η η_l C_eff ϑ_min T) + Ψ_partial`. -/
theorem fedLADA_convergence_rate_partial {d m S T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K) (hT : 0 < T)
    (hη_g : 0 < cfg.η_g) (hη_l : 0 < cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L f_star σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min : 0 < ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hf_star : ∀ x, f_star ≤ globalObj F_loc x)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1)
    (hη_part :
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ constC cfg.β₁ cfg.K)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let τM := trajMeasure m S cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
      (globalObj F_loc x₀ - f_star) /
          (cfg.effLR * cfg.η_l * C_eff * ϑ_min * (T : ℝ)) +
        constPsi_partial cfg d m S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y := by
  intro τM st C_eff a
  have hτ_prob : IsProbabilityMeasure τM := isProbabilityMeasure_trajMeasure hSm μ
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hGrad_meas := (measurable_of_assumptionSmoothness hSmooth).1
  have hC_eff_pos : 0 < C_eff := constC_eff_pos hC
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < (cfg.K : ℝ) := Nat.cast_pos.mpr hK
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hη_eff_pos : 0 < cfg.effLR * cfg.η_l := by
    rw [FedLADAParams.effLR_def]
    positivity
  let η_eff := cfg.effLR * cfg.η_l
  let pRatio := partialRatio m S
  let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  let B_coef :=
    cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 *
        (constC2_repaired cfg.α a cfg.K * Gc +
          constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u)) +
      η_eff ^ 2 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
  have hsum_round :=
    Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      traj_round_expected_descent_partial_le μ cfg hm hS hSm hK hη_g hη_l
        hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min.le hϑ_min_le hμ
        F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hη_drift hη_L hη_part x₀ t
  have htel_F :
      (∑ t ∈ Finset.range T,
          (∫ ω, globalObj F_loc ((st ω (t + 1)).z cfg) ∂τM -
            ∫ ω, globalObj F_loc ((st ω t).z cfg) ∂τM)) =
        ∫ ω, globalObj F_loc ((st ω T).z cfg) ∂τM -
          ∫ ω, globalObj F_loc ((st ω 0).z cfg) ∂τM :=
    sum_range_sub_eq (fun t ↦ ∫ ω, globalObj F_loc ((st ω t).z cfg) ∂τM) T
  have htel_v :
      (∑ t ∈ Finset.range T,
          (∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM -
            ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM)) =
        ∫ ω, ∑ j : Fin d, (st ω T).v j ∂τM -
          ∫ ω, ∑ j : Fin d, (st ω 0).v j ∂τM :=
    sum_range_sub_eq (fun t ↦ ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM) T
  dsimp only [τM, st] at htel_F htel_v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum_round
  rw [htel_F, htel_v] at hsum_round
  have hEF0 : ∫ ω, globalObj F_loc ((st ω 0).z cfg) ∂τM = globalObj F_loc x₀ := by
    have hfun : (fun ω : TrajSample m cfg.K Ω ↦ globalObj F_loc ((st ω 0).z cfg)) =
        fun _ ↦ globalObj F_loc x₀ := by
      ext ω
      dsimp only [st]
      rw [trajRollout_zero, fedLADAGlobalInit_z hα0.ne' x₀]
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hObjT_int :
      Integrable (fun ω : TrajSample m cfg.K Ω ↦ globalObj F_loc ((st ω T).z cfg)) τM :=
    integrable_trajRollout_obj μ cfg hm hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
      hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ F_loc gradF_loc g_est hSmooth h1.meas h2 x₀ T
  have hf_star_le : f_star ≤ ∫ ω, globalObj F_loc ((st ω T).z cfg) ∂τM := by
    have hmono := integral_mono (integrable_const f_star) hObjT_int fun ω ↦ hf_star ((st ω T).z cfg)
    rwa [integral_const, probReal_univ, one_smul] at hmono
  have hv_diff := trajRollout_v_sum_sub_le μ cfg hS hSm hK hβ₁0 hβ₁1.le hβ₂0 hβ₂1
    hε hεG hGϑ gradF_loc g_est hGrad_meas h1 h2 x₀ T
  have hv_coeff_nn :
      0 ≤ η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
          η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3)) := by
    have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
    positivity
  have hv_scaled := mul_le_mul_of_nonneg_left hv_diff hv_coeff_nn
  have hrhs_B :
      η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          (cfg.η_l ^ 2 *
              ((1 + μ_y) * G_ϑ * L ^ 2 *
                (constC2_repaired cfg.α a cfg.K * ((T : ℝ) * Gc) +
                  constC3 cfg.α cfg.β₁ a cfg.K G_ϑ *
                    ((T : ℝ) * constSigmaSq σ_l σ_g σ_u))) +
            η_eff ^ 2 *
              ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
                ((T : ℝ) * Gc))) =
        (T : ℝ) * (η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef) := by
    dsimp only [B_coef]
    ring
  have hrhs_noise :
      η_eff ^ 2 * ((T : ℝ) * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)))) =
        (T : ℝ) * (η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)))) := by
    ring
  have hrhs_het :
      18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * ((T : ℝ) * σ_g ^ 2) =
        (T : ℝ) * (18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2) := by
    ring
  have hmain_mul :
      (η_eff * C_eff * ϑ_min) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
        (globalObj F_loc x₀ - f_star) +
          (T : ℝ) * (η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)))) +
          (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
            η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) * ((d : ℝ) * G_g ^ 2) +
          (T : ℝ) * (η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef) +
          (T : ℝ) * (18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2) := by
    dsimp only [τM, st, C_eff, a, η_eff, pRatio, Gc, B_coef]
      at hsum_round hv_scaled hEF0 hf_star_le hrhs_B hrhs_noise hrhs_het ⊢
    linarith
  have hscale_pos : 0 ≤ 1 / (η_eff * C_eff * ϑ_min * (T : ℝ)) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmain_mul hscale_pos
  have hη_ne : η_eff ≠ 0 := hη_eff_pos.ne'
  have hCeff_ne : C_eff ≠ 0 := hC_eff_pos.ne'
  have hϑ_ne : ϑ_min ≠ 0 := hϑ_min.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have h_lhs :
      (1 / (η_eff * C_eff * ϑ_min * (T : ℝ))) *
          ((η_eff * C_eff * ϑ_min) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM) =
        (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM := by
    field_simp [hη_ne, hCeff_ne, hϑ_ne, hT_ne]
  have h_rhs :
      (1 / (η_eff * C_eff * ϑ_min * (T : ℝ))) *
          ((globalObj F_loc x₀ - f_star) +
            (T : ℝ) * (η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)))) +
            (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
              η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) * ((d : ℝ) * G_g ^ 2) +
            (T : ℝ) * (η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef) +
            (T : ℝ) * (18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2)) =
        (globalObj F_loc x₀ - f_star) / (η_eff * C_eff * ϑ_min * (T : ℝ)) +
          constPsi_partial cfg d m S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y := by
    rw [constPsi_partial_def]
    dsimp only [C_eff, a, η_eff, pRatio, Gc, B_coef]
    have hε_ne : cfg.ε_v ≠ 0 := hε.ne'
    have hα_ne : cfg.α ≠ 0 := hα0.ne'
    have hμ_ne : μ_y ≠ 0 := hμ.ne'
    have hS_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
    have hK_ne : (cfg.K : ℝ) ≠ 0 := hK_pos.ne'
    have hηg_ne : cfg.η_g ≠ 0 := hη_g.ne'
    have hηl_ne : cfg.η_l ≠ 0 := hη_l.ne'
    have heff_ne : cfg.effLR ≠ 0 := by
      rw [FedLADAParams.effLR_def]
      exact mul_ne_zero hK_ne hηg_ne
    field_simp [hη_ne, hCeff_ne, hϑ_ne, hT_ne, hε_ne, hα_ne, hμ_ne, hS_ne, hK_ne,
      hηg_ne, hηl_ne, heff_ne]
    ring
  rwa [h_lhs, h_rhs] at hscaled

/-- **Repaired Theorem 3.5 under Full Participation (`S = m`)**
(`\label{convergence_rate}`, `src/convergence_analysis.tex:39-52`, `src/appendix.tex:569-609`):
specialization of `fedLADA_convergence_rate_partial` at `S = m`, where `partialRatio m m = 0`,
`constC_eff = constC`, and `constPsi_partial = constPsi_repaired`. -/
theorem fedLADA_convergence_rate {d m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K) (hT : 0 < T)
    (hη_g : 0 < cfg.η_g) (hη_l : 0 < cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L f_star σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min : 0 < ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hf_star : ∀ x, f_star ≤ globalObj F_loc x)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let τM := trajMeasure m m cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
      (globalObj F_loc x₀ - f_star) /
          (cfg.effLR * cfg.η_l * constC cfg.β₁ cfg.K * ϑ_min * (T : ℝ)) +
        constPsi_repaired cfg d m T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y := by
  have hpart :
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m m ≤ constC cfg.β₁ cfg.K := by
    rw [partialRatio_self, mul_zero]
    exact hC.le
  have hconv := fedLADA_convergence_rate_partial μ cfg hm hm le_rfl hK hT hη_g hη_l
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min hϑ_min_le hμ
    F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hf_star hη_drift hη_L hpart x₀
  simpa only [constC_eff_self, constPsi_partial_self] using hconv

end MainConvergence

/-! ## Section 3: Corollary 3.6 and Remarks 3.8–3.9 -/

section CorollaryAndRemarks

/-- **Algebraic Decomposition for Corollary 3.6 (`src/convergence_analysis.tex:54-59`)**:
when `η_l = 1 / √(K * T)` and `η_g = √S` (`η * η_l = √(S * K / T)`), the repaired Theorem 3.5
bound `(EF₀ - f_*) / (η η_l C ϑ_min T) + Ψ_repaired` equals
`A₁ / √(S K T) + A₂ / (K T) + A₃ / T + A₄ / (T √T)`. -/
theorem constPsi_repaired_corollary_eq (cfg : FedLADAParams)
    {d S T : ℕ} (hT : 0 < T) (hK : 0 < cfg.K) (hS : 0 < S)
    {L G_g f_star G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ}
    (hC : 0 < constC cfg.β₁ cfg.K) (hϑ_min : 0 < ϑ_min)
    (hη_l_eq : cfg.η_l = 1 / √((cfg.K : ℝ) * (T : ℝ)))
    (hη_g_eq : cfg.η_g = √(S : ℝ))
    (EF₀ : ℝ) :
    let C := constC cfg.β₁ cfg.K
    let C2 := constC2_repaired cfg.α a cfg.K
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let A1 := (EF₀ - f_star) / (C * ϑ_min) +
      2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min)
    let A2 := (1 + μ) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2) / (2 * C * ϑ_min)
    let A3 := (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min) +
      (S : ℝ) * (cfg.K : ℝ) * (1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc /
        (2 * cfg.α ^ 2 * C * ϑ_min)
    let A4 := √((S : ℝ) * (cfg.K : ℝ)) * (d : ℝ) * G_g ^ 4 * L /
      (cfg.ε_v ^ 4 * C * ϑ_min)
    (EF₀ - f_star) /
        (cfg.effLR * cfg.η_l * C * ϑ_min * (T : ℝ)) +
      constPsi_repaired cfg d S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ =
    A1 / √((S : ℝ) * (cfg.K : ℝ) * (T : ℝ)) +
      A2 / ((cfg.K : ℝ) * (T : ℝ)) +
      A3 / (T : ℝ) +
      A4 / ((T : ℝ) * √(T : ℝ)) := by
  intro C C2 C3 Gc σ2 A1 A2 A3 A4
  have hK_pos : (0 : ℝ) < (cfg.K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hη_eff : cfg.effLR * cfg.η_l = √((S : ℝ) * (cfg.K : ℝ)) / √(T : ℝ) := by
    rw [FedLADAParams.effLR_def, hη_g_eq, hη_l_eq, Real.sqrt_mul hK_pos.le,
      Real.sqrt_mul hS_pos.le]
    have hK_sq : √(cfg.K : ℝ) * √(cfg.K : ℝ) = (cfg.K : ℝ) := Real.mul_self_sqrt hK_pos.le
    have hsqrtK_ne : √(cfg.K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hsqrtT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc
      (cfg.K : ℝ) * √(S : ℝ) * (1 / (√(cfg.K : ℝ) * √(T : ℝ)))
        = ((cfg.K : ℝ) / (√(cfg.K : ℝ) * √(cfg.K : ℝ))) *
            (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) := by
          field_simp [hsqrtK_ne, hsqrtT_ne]
      _ = √(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ) := by
          rw [hK_sq, div_self hK_pos.ne', one_mul]
  have hη_eff_sq : (cfg.effLR * cfg.η_l) ^ 2 = (S : ℝ) * (cfg.K : ℝ) / (T : ℝ) := by
    rw [hη_eff, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT_pos.le]
  have hη_l_sq : cfg.η_l ^ 2 = 1 / ((cfg.K : ℝ) * (T : ℝ)) := by
    rw [hη_l_eq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [constPsi_repaired_def]
  dsimp only [C, C2, C3, Gc, σ2, A1, A2, A3, A4]
  rw [hη_eff_sq, hη_l_sq, hη_eff]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (S : ℝ) * (cfg.K : ℝ)),
    Real.sqrt_mul hS_pos.le]
  have hT_sq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hS_sq : √(S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
  have hK_sq : √(cfg.K : ℝ) ^ 2 = (cfg.K : ℝ) := Real.sq_sqrt hK_pos.le
  have hsqrtS_ne : √(S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  have hsqrtK_ne : √(cfg.K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  have hsqrtT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hC_ne : C ≠ 0 := hC.ne'
  have hϑ_ne : ϑ_min ≠ 0 := hϑ_min.ne'
  have hterm_dom1 :
      (EF₀ - f_star) / ((√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) * C * ϑ_min * (T : ℝ)) =
        ((EF₀ - f_star) / (C * ϑ_min)) / (√(S : ℝ) * √(cfg.K : ℝ) * √(T : ℝ)) := by
    field_simp [hsqrtS_ne, hsqrtK_ne, hsqrtT_ne, hC_ne, hϑ_ne]
    rw [hT_sq]
  have hterm_dom2 :
      (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) *
          (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min * (S : ℝ) * (cfg.K : ℝ))) =
        (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min)) / (√(S : ℝ) * √(cfg.K : ℝ) * √(T : ℝ)) := by
    field_simp [hsqrtS_ne, hsqrtK_ne, hsqrtT_ne, hC_ne, hϑ_ne]
    rw [hS_sq, hK_sq]
    ring
  rw [mul_add (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)), hterm_dom1, hterm_dom2]
  ring

/-- **Corollary 3.6 under Full Participation (`S = m`, `src/convergence_analysis.tex:54-59`)**:
when `η_l = 1 / √(K * T)` and `η_g = √m`, the trajectory expectation on `trajMeasure m m cfg.K μ`
satisfies the `O(1 / √(m K T) + 1 / (K T) + 1 / T + 1 / T^{3/2})` rate. -/
theorem fedLADA_convergence_rate_corollary {d m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K) (hT : 0 < T)
    (hη_l_eq : cfg.η_l = 1 / √((cfg.K : ℝ) * (T : ℝ)))
    (hη_g_eq : cfg.η_g = √(m : ℝ))
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L f_star σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min : 0 < ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hf_star : ∀ x, f_star ≤ globalObj F_loc x)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let τM := trajMeasure m m cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    let C := constC cfg.β₁ cfg.K
    let C2 := constC2_repaired cfg.α a cfg.K
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc_repaired d m cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let A1 := (globalObj F_loc x₀ - f_star) / (C * ϑ_min) +
      2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min)
    let A2 := (1 + μ_y) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2) / (2 * C * ϑ_min)
    let A3 := (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min) +
      (m : ℝ) * (cfg.K : ℝ) * (1 + 1 / μ_y) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc /
        (2 * cfg.α ^ 2 * C * ϑ_min)
    let A4 := √((m : ℝ) * (cfg.K : ℝ)) * (d : ℝ) * G_g ^ 4 * L /
      (cfg.ε_v ^ 4 * C * ϑ_min)
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
      A1 / √((m : ℝ) * (cfg.K : ℝ) * (T : ℝ)) +
        A2 / ((cfg.K : ℝ) * (T : ℝ)) +
        A3 / (T : ℝ) +
        A4 / ((T : ℝ) * √(T : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < (cfg.K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη_g : 0 < cfg.η_g := by
    rw [hη_g_eq]
    exact Real.sqrt_pos.mpr hm_pos
  have hη_l : 0 < cfg.η_l := by
    rw [hη_l_eq]
    positivity
  have hconv := fedLADA_convergence_rate μ cfg hm hK hT hη_g hη_l
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min hϑ_min_le hμ
    F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hf_star hη_drift hη_L x₀
  exact hconv.trans_eq (constPsi_repaired_corollary_eq cfg (d := d) hT hK hm
    (L := L) (G_g := G_g) (f_star := f_star) (G_ϑ := G_ϑ) (σ_l := σ_l) (σ_g := σ_g)
    (σ_u := σ_u) hC hϑ_min hη_l_eq hη_g_eq (a := 1 / (2 * (cfg.K : ℝ) - 1)) (μ := μ_y)
    (globalObj F_loc x₀))

/-- Upper bound `partialRatio m S ≤ 1` for all `m, S : ℕ`. -/
theorem partialRatio_le_one (m S : ℕ) :
    partialRatio m S ≤ 1 := by
  rw [partialRatio_def]
  split_ifs with hm1
  · exact zero_le_one
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · simp
    · have hm_gt : 1 < m := Nat.lt_of_not_ge hm1
      have h1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr hm_gt
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr h1
      have hden_ge : (m : ℝ) - 1 ≤ (S : ℝ) * ((m : ℝ) - 1) := by nlinarith
      have hden_pos : 0 < (S : ℝ) * ((m : ℝ) - 1) := by positivity
      rw [div_le_one hden_pos]
      linarith [Nat.cast_nonneg (α := ℝ) S]

/-- **Corollary 3.6 under General Partial Participation (`1 ≤ S ≤ m`)**:
when `η_l = 1 / √(K * T)` and `η_g = √S`, the `trajMeasure m S cfg.K μ` convergence bound splits
into the four `O(1 / √(S K T) + 1 / (K T) + 1 / T + 1 / T^{3/2})` terms plus the explicit
partial-participation heterogeneity residual `A_het / √T` (which vanishes identically whenever
`S = m` or `σ_g = 0`). -/
theorem fedLADA_convergence_rate_partial_corollary {d m S T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K) (hT : 0 < T)
    (hη_l_eq : cfg.η_l = 1 / √((cfg.K : ℝ) * (T : ℝ)))
    (hη_g_eq : cfg.η_g = √(S : ℝ))
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L f_star σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min : 0 < ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hf_star : ∀ x, f_star ≤ globalObj F_loc x)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1)
    (hη_part :
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ constC cfg.β₁ cfg.K)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let τM := trajMeasure m S cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    let C2 := constC2_repaired cfg.α a cfg.K
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let A1 := (globalObj F_loc x₀ - f_star) / (C_eff * ϑ_min) +
      2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min)
    let A2 := 2 * (1 + μ_y) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2) / (C_eff * ϑ_min)
    let A3 := (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C_eff * ϑ_min) +
      2 * (S : ℝ) * (cfg.K : ℝ) * (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 *
        G_ϑ * L ^ 2 * Gc / (C_eff * ϑ_min)
    let A4 := √((S : ℝ) * (cfg.K : ℝ)) * (d : ℝ) * G_g ^ 4 * L /
      (cfg.ε_v ^ 4 * C_eff * ϑ_min)
    let A_het := 18 * L * G_ϑ ^ 2 * partialRatio m S * σ_g ^ 2 *
      √((S : ℝ) * (cfg.K : ℝ)) / (C_eff * ϑ_min)
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
      A1 / √((S : ℝ) * (cfg.K : ℝ) * (T : ℝ)) +
        A2 / ((cfg.K : ℝ) * (T : ℝ)) +
        A3 / (T : ℝ) +
        A4 / ((T : ℝ) * √(T : ℝ)) +
        A_het / √(T : ℝ) := by
  intro τM st C_eff a C2 C3 Gc σ2 A1 A2 A3 A4 A_het
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hK_pos : (0 : ℝ) < (cfg.K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη_g : 0 < cfg.η_g := by
    rw [hη_g_eq]
    exact Real.sqrt_pos.mpr hS_pos
  have hη_l : 0 < cfg.η_l := by
    rw [hη_l_eq]
    positivity
  have hconv := fedLADA_convergence_rate_partial μ cfg hm hS hSm hK hT hη_g hη_l
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min hϑ_min_le hμ
    F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hf_star hη_drift hη_L hη_part x₀
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hp_le : partialRatio m S ≤ 1 := partialRatio_le_one m S
  have hp_nn : 0 ≤ partialRatio m S := partialRatio_nonneg hSm
  have hη_eff_nn : 0 ≤ cfg.effLR * cfg.η_l := by
    rw [FedLADAParams.effLR_def]
    positivity
  have hcoeff_le : 1 / 2 + 6 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ 2 := by
    have hmul :
        6 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤
          6 * L * G_ϑ * (cfg.effLR * cfg.η_l) := by
      exact mul_le_of_le_one_right (by positivity) hp_le
    linarith
  have hCeff_pos : 0 < C_eff := constC_eff_pos hC
  have ha_pos : 0 < a := by
    have hK1 : (1 : ℝ) ≤ (cfg.K : ℝ) := Nat.one_le_cast.mpr hK
    exact div_pos zero_lt_one (by linarith)
  have hC2_nn : 0 ≤ C2 := by
    dsimp only [C2]
    rw [constC2_repaired_def]
    have : 0 ≤ 1 - cfg.α := sub_nonneg.mpr hα1
    positivity
  have hC3_nn : 0 ≤ C3 := by
    dsimp only [C3]
    rw [constC3_def, constC1_def]
    have h1aβ : 0 < 1 + a - cfg.β₁ := by linarith
    have h1β : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1.le
    positivity
  have hGc_nn : 0 ≤ Gc := by
    dsimp only [Gc]
    rw [constGc_repaired_def]
    positivity
  have hσ2_nn : 0 ≤ σ2 := by
    dsimp only [σ2]
    rw [constSigmaSq_def]
    positivity
  let B_coef :=
    cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2)) +
      (cfg.effLR * cfg.η_l) ^ 2 *
        ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
  have hB_nn : 0 ≤ B_coef := by
    dsimp only [B_coef]
    positivity
  have hB_le :
      (1 / 2 + 6 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S) * B_coef /
          (C_eff * ϑ_min) ≤
        2 * B_coef / (C_eff * ϑ_min) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le hB_nn) (by positivity)
  have hη_eff : cfg.effLR * cfg.η_l = √((S : ℝ) * (cfg.K : ℝ)) / √(T : ℝ) := by
    rw [FedLADAParams.effLR_def, hη_g_eq, hη_l_eq, Real.sqrt_mul hK_pos.le,
      Real.sqrt_mul hS_pos.le]
    have hK_sq : √(cfg.K : ℝ) * √(cfg.K : ℝ) = (cfg.K : ℝ) := Real.mul_self_sqrt hK_pos.le
    have hsqrtK_ne : √(cfg.K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hsqrtT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc
      (cfg.K : ℝ) * √(S : ℝ) * (1 / (√(cfg.K : ℝ) * √(T : ℝ)))
        = ((cfg.K : ℝ) / (√(cfg.K : ℝ) * √(cfg.K : ℝ))) *
            (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) := by
          field_simp [hsqrtK_ne, hsqrtT_ne]
      _ = √(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ) := by
          rw [hK_sq, div_self hK_pos.ne', one_mul]
  have hη_eff_sq : (cfg.effLR * cfg.η_l) ^ 2 = (S : ℝ) * (cfg.K : ℝ) / (T : ℝ) := by
    rw [hη_eff, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT_pos.le]
  have hη_l_sq : cfg.η_l ^ 2 = 1 / ((cfg.K : ℝ) * (T : ℝ)) := by
    rw [hη_l_eq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hrhs_eq :
      (globalObj F_loc x₀ - f_star) / (cfg.effLR * cfg.η_l * C_eff * ϑ_min * (T : ℝ)) +
          (cfg.effLR * cfg.η_l) *
              (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min * (S : ℝ) * (cfg.K : ℝ)) +
                (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C_eff * ϑ_min * (T : ℝ))) +
            (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C_eff * ϑ_min * (T : ℝ)) +
            2 * B_coef / (C_eff * ϑ_min) +
            18 * L * G_ϑ ^ 2 * (cfg.effLR * cfg.η_l) * partialRatio m S * σ_g ^ 2 /
              (C_eff * ϑ_min) =
        A1 / √((S : ℝ) * (cfg.K : ℝ) * (T : ℝ)) +
          A2 / ((cfg.K : ℝ) * (T : ℝ)) +
          A3 / (T : ℝ) +
          A4 / ((T : ℝ) * √(T : ℝ)) +
          A_het / √(T : ℝ) := by
    dsimp only [B_coef, A1, A2, A3, A4, A_het]
    rw [hη_eff_sq, hη_l_sq, hη_eff]
    rw [Real.sqrt_mul (by positivity : 0 ≤ (S : ℝ) * (cfg.K : ℝ)),
      Real.sqrt_mul hS_pos.le]
    have hT_sq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    have hS_sq : √(S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
    have hK_sq : √(cfg.K : ℝ) ^ 2 = (cfg.K : ℝ) := Real.sq_sqrt hK_pos.le
    have hsqrtS_ne : √(S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
    have hsqrtK_ne : √(cfg.K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hsqrtT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hCeff_ne : C_eff ≠ 0 := hCeff_pos.ne'
    have hϑ_ne : ϑ_min ≠ 0 := hϑ_min.ne'
    have h1 :
        (globalObj F_loc x₀ - f_star) /
            ((√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) * C_eff * ϑ_min * (T : ℝ)) =
          ((globalObj F_loc x₀ - f_star) / (C_eff * ϑ_min)) /
            (√(S : ℝ) * √(cfg.K : ℝ) * √(T : ℝ)) := by
      field_simp [hsqrtS_ne, hsqrtK_ne, hsqrtT_ne, hCeff_ne, hϑ_ne]
      rw [hT_sq]
    have h2' :
        (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)) *
            (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min * (S : ℝ) * (cfg.K : ℝ))) =
          (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min)) /
            (√(S : ℝ) * √(cfg.K : ℝ) * √(T : ℝ)) := by
      field_simp [hsqrtS_ne, hsqrtK_ne, hsqrtT_ne, hCeff_ne, hϑ_ne]
      rw [hS_sq, hK_sq]
      ring
    rw [mul_add (√(S : ℝ) * √(cfg.K : ℝ) / √(T : ℝ)), h1, h2']
    ring
  dsimp only [τM, st, C_eff, a, C2, C3, Gc, σ2, A1, A2, A3, A4, A_het] at hconv hB_le hrhs_eq ⊢
  rw [constPsi_partial_def] at hconv
  dsimp only at hconv hB_le hrhs_eq
  linarith

/-- **Remark 3.8 (`\label{111}`, `src/convergence_analysis.tex:64-67`) — Linear Speedup
Round Complexity**:
when `T ≥ max(4 * A₁^2 / (S K ε^2), 2 * B / ε)` (`S, K, T, ε > 0`),
`A₁ / √(S K T) + B / T ≤ ε`. -/
theorem linear_speedup_round_complexity {A₁ B S K T ε : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hT : 0 < T) (hε : 0 < ε)
    (hT_ge : max (4 * A₁ ^ 2 / (S * K * ε ^ 2)) (2 * B / ε) ≤ T) :
    A₁ / √(S * K * T) + B / T ≤ ε := by
  have hT1 : 4 * A₁ ^ 2 / (S * K * ε ^ 2) ≤ T := (le_max_left _ _).trans hT_ge
  have hT2 : 2 * B / ε ≤ T := (le_max_right _ _).trans hT_ge
  have hterm1 : A₁ / √(S * K * T) ≤ ε / 2 := by
    have h4 : 4 * A₁ ^ 2 ≤ S * K * T * ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hT1 (by positivity : 0 ≤ S * K * ε ^ 2)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    have hsqrt_le : 2 * A₁ ≤ √(S * K * T) * ε := by
      have h1 : √((2 * A₁) ^ 2) ≤ √(S * K * T * ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hε.le, abs_mul, abs_of_nonneg zero_le_two] at h1
      nlinarith [le_abs_self A₁]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) zero_lt_two]
    linarith
  have hterm2 : B / T ≤ ε / 2 := by
    have h2 : 2 * B ≤ T * ε := by
      have hmul := mul_le_mul_of_nonneg_right hT2 hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hmul
      linarith
    rw [div_le_div_iff₀ hT zero_lt_two]
    linarith
  linarith

/-- **Repaired Remark 3.9 (`\label{alpha}`, `src/convergence_analysis.tex:68-71`) — Existence of an
Interior Optimal Amended Weight `α* ∈ (0, 1)`**:
extracts the true `α`-dependent weights `(1 - α)`, `α`, and `((1 - α) / α)^2` of
`constPsi_repaired` (in contrast to the printed `α`, `α(1 - α)`, `((1 - α) / α)^2` in
`src/convergence_analysis.tex:70`), and imposes the sharp regime hypothesis `u < v`. Whenever
`0 ≤ u < v` and `0 < w`, `J(α) = u (1 - α) + v α + w ((1 - α) / α)^2` achieves a global minimum
on `(0, 1]` at an interior point `α* ∈ (0, 1)` strictly improving upon `α = 1`; when `v ≤ u`,
`J` is strictly decreasing on `(0, 1]` and attains no minimum in `(0, 1)` (see
`README.md#formalization-notes` #7 and
`remark_3_9_alpha_counterexample`). -/
theorem exists_optimal_alpha_in_Ioo {u v w : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hw : 0 < w) :
    let J : ℝ → ℝ := fun α ↦ u * (1 - α) + v * α + w * ((1 - α) / α) ^ 2
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1,
      J α_star < J 1 ∧ ∀ α ∈ Set.Ioc (0 : ℝ) 1, J α_star ≤ J α := by
  intro J
  have hv_pos : 0 < v := lt_of_le_of_lt hu huv
  let δ := (v - u) / (2 * (w + (v - u)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    linarith
  let α₀ := 1 / (1 + δ)
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    positivity
  have hα₀_lt_one : α₀ < 1 := by
    dsimp only [α₀]
    rw [div_lt_one (by linarith)]
    linarith
  have hJ_α₀_lt : J α₀ < J 1 := by
    have hJ1 : J 1 = v := by
      dsimp only [J]
      ring
    have h1_add_δ_ne : 1 + δ ≠ 0 := by linarith
    have hdiff : J α₀ - J 1 = δ * (w * δ - (v - u) / (1 + δ)) := by
      dsimp only [J, α₀]
      field_simp [h1_add_δ_ne]
      ring
    have hbracket_neg : w * δ - (v - u) / (1 + δ) < 0 := by
      have h1 : w * δ < (v - u) / 2 := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      have h2 : (v - u) / 2 < (v - u) / (1 + δ) :=
        div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      linarith
    have hprod_neg : δ * (w * δ - (v - u) / (1 + δ)) < 0 :=
      mul_neg_of_pos_of_neg hδ_pos hbracket_neg
    linarith
  let M := 1 + δ + √(v / w)
  have hM_gt_δ : δ < M := by
    dsimp only [M]
    have : 0 ≤ √(v / w) := Real.sqrt_nonneg _
    linarith
  have hM_pos : 0 < M := lt_trans hδ_pos hM_gt_δ
  let ε := 1 / (1 + M)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  have hε_lt_α₀ : ε < α₀ := by
    dsimp only [ε, α₀]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hε_le_one : ε ≤ 1 := le_of_lt (lt_trans hε_lt_α₀ hα₀_lt_one)
  have hJ_large_on_small : ∀ α ∈ Set.Ioc (0 : ℝ) ε, J 1 < J α := by
    intro α ⟨hα_pos, hα_le_ε⟩
    have hratio_ge : M ≤ (1 - α) / α := by
      have h1 : (1 - α) / α = 1 / α - 1 := by
        field_simp [hα_pos.ne']
      have h2 : 1 / ε - 1 = M := by
        dsimp only [ε]
        have : 1 + M ≠ 0 := by linarith
        field_simp [this]
        ring
      have h3 : 1 / ε ≤ 1 / α := one_div_le_one_div_of_le hα_pos hα_le_ε
      linarith
    have hsq_gt : v < w * ((1 - α) / α) ^ 2 := by
      have hM_gt_sqrt : √(v / w) < M := by
        dsimp only [M]
        linarith
      have hratio_gt_sqrt : √(v / w) < (1 - α) / α := lt_of_lt_of_le hM_gt_sqrt hratio_ge
      have hsq : √(v / w) ^ 2 < ((1 - α) / α) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_pos (lt_of_lt_of_le hM_pos hratio_ge)]
          exact hratio_gt_sqrt)
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul := mul_lt_mul_of_pos_left hsq hw
      rwa [mul_div_cancel₀ _ hw.ne'] at hmul
    have hα_lt_one : α < 1 := lt_of_le_of_lt hα_le_ε (lt_trans hε_lt_α₀ hα₀_lt_one)
    have hlin_pos : 0 < u * (1 - α) + v * α := by
      have : 0 ≤ u * (1 - α) := mul_nonneg hu (by linarith)
      have : 0 < v * α := mul_pos hv_pos hα_pos
      linarith
    have hJ1 : J 1 = v := by
      dsimp only [J]
      ring
    dsimp only [J] at *
    linarith
  have hJ_cont : ContinuousOn J (Set.Icc ε 1) := by
    dsimp only [J]
    have hne : ∀ α ∈ Set.Icc ε 1, α ≠ 0 := fun α hα ↦ (lt_of_lt_of_le hε_pos hα.1).ne'
    fun_prop (disch := assumption)
  obtain ⟨α_star, hα_star_mem, hα_star_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hε_le_one) hJ_cont
  have hα₀_mem : α₀ ∈ Set.Icc ε 1 := ⟨le_of_lt hε_lt_α₀, le_of_lt hα₀_lt_one⟩
  have hJ_star_le_α₀ : J α_star ≤ J α₀ := hα_star_min hα₀_mem
  have hJ_star_lt_one : J α_star < J 1 := lt_of_le_of_lt hJ_star_le_α₀ hJ_α₀_lt
  have hα_star_ne_one : α_star ≠ 1 := by
    intro h_eq
    rw [h_eq] at hJ_star_lt_one
    exact lt_irrefl _ hJ_star_lt_one
  have hα_star_Ioo : α_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hε_pos hα_star_mem.1,
      lt_of_le_of_ne hα_star_mem.2 hα_star_ne_one⟩
  refine ⟨α_star, hα_star_Ioo, hJ_star_lt_one, fun α hα ↦ ?_⟩
  rcases le_or_gt ε α with hε_le_α | hα_lt_ε
  · exact hα_star_min ⟨hε_le_α, hα.2⟩
  · have hJ_gt := hJ_large_on_small α ⟨hα.1, le_of_lt hα_lt_ε⟩
    linarith

end CorollaryAndRemarks

/-! ## Section 4: Joint Intended-Domain Non-Vacuity Witnesses
($d = 2, m = 2$ Heterogeneous Clients) -/

section NonVacuity

/-- 2D heterogeneous client objective `F_i(x) = 1 - cos(x_i)` for client `i : Fin 2` on
`EuclideanSpace ℝ (Fin 2)`, producing genuine cross-client heterogeneity (`∇F₀ ≠ ∇F₁`). -/
def hetTrigObj2D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - Real.cos (x.ofLp i)

/-- Gradient `∇F_i(x) = sin(x_i) e_i` of `hetTrigObj2D i` on `EuclideanSpace ℝ (Fin 2)`. -/
def hetTrigGrad2D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = i then Real.sin (x.ofLp i) else 0

@[simp]
theorem hetTrigGrad2D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (hetTrigGrad2D i x).ofLp j = if j = i then Real.sin (x.ofLp i) else 0 := rfl

/-- Unbiased `± e_i` stochastic gradient on `hetTrigObj2D` driven by `b : Bool`. -/
def hetStochGrad2D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  hetTrigGrad2D i x + WithLp.toLp 2 (fun j : Fin 2 ↦ if j = i then (if b then 1 else -1) else 0)

@[simp]
theorem hetStochGrad2D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) :
    (hetStochGrad2D i x b).ofLp j =
      if j = i then Real.sin (x.ofLp i) + (if b then 1 else -1) else 0 := by
  change (hetTrigGrad2D i x).ofLp j +
      (if j = i then (if b then (1 : ℝ) else -1) else 0) = _
  rw [hetTrigGrad2D_apply]
  split_ifs <;> ring

theorem hasGradientAt_hetTrigObj2D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (hetTrigObj2D i) (hetTrigGrad2D i x) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (x.ofLp i)) (x.ofLp i) := by
    convert (hasDerivAt_const (x.ofLp i) (1 : ℝ)).sub (Real.hasDerivAt_cos (x.ofLp i)) using 1
    ring
  have hcomp := hcos.comp_hasFDerivAt x hproj
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  · rfl
  · ext v
    fin_cases i <;>
      simp [PiLp.inner_apply, hetTrigGrad2D, mul_comm]

theorem norm_hetTrigGrad2D_eq_abs_sin (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖hetTrigGrad2D i x‖ = |Real.sin (x.ofLp i)| := by
  have hsq : ‖hetTrigGrad2D i x‖ ^ 2 = (Real.sin (x.ofLp i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [Real.norm_eq_abs, sq_abs]
  have habs : √(‖hetTrigGrad2D i x‖ ^ 2) = √((Real.sin (x.ofLp i)) ^ 2) :=
    congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at habs

theorem norm_hetTrigGrad2D_le_one (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖hetTrigGrad2D i x‖ ≤ 1 := by
  rw [norm_hetTrigGrad2D_eq_abs_sin]
  exact Real.abs_sin_le_one (x.ofLp i)

theorem linfNorm_hetTrigGrad2D_le_one (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    linfNorm (hetTrigGrad2D i x) ≤ 1 := by
  rw [linfNorm_le_iff zero_le_one]
  intro j
  change |if j = i then Real.sin (x.ofLp i) else 0| ≤ 1
  split_ifs
  · exact Real.abs_sin_le_one (x.ofLp i)
  · simp

theorem lipschitz_hetTrigGrad2D (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖hetTrigGrad2D i x - hetTrigGrad2D i y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  have hsq :
      ‖hetTrigGrad2D i x - hetTrigGrad2D i y‖ ^ 2 =
        (Real.sin (x.ofLp i) - Real.sin (y.ofLp i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [Real.norm_eq_abs, sq_abs]
  have hnorm_diff :
      ‖hetTrigGrad2D i x - hetTrigGrad2D i y‖ =
        |Real.sin (x.ofLp i) - Real.sin (y.ofLp i)| := by
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at habs
  rw [hnorm_diff]
  calc
    |Real.sin (x.ofLp i) - Real.sin (y.ofLp i)|
      ≤ |x.ofLp i - y.ofLp i| := Real.abs_sin_sub_sin_le (x.ofLp i) (y.ofLp i)
    _ = ‖(x - y).ofLp i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i

/-- **Deterministic Joint Intended-Domain Non-Vacuity Witness**:
the 2D heterogeneous 2-client problem (`hetTrigObj2D`, `hetTrigGrad2D`) simultaneously inhabits
Assumptions 3.1–3.4, step-size conditions, and `conditionEquation`. -/
theorem joint_non_vacuity_witness :
    let cfg := counterexampleParams
    let F_loc := hetTrigObj2D
    let gradF_loc := hetTrigGrad2D
    let L : ℝ := 1
    let G_g : ℝ := 1
    let σ_l : ℝ := 0
    let σ_u : ℝ := 1
    let σ_g : ℝ := 2
    let f_star : ℝ := 0
    let G_ϑ : ℝ := 64
    let μ : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 1
    (∃ x : EuclideanSpace ℝ (Fin 2), gradF_loc 0 x ≠ gradF_loc 1 x) ∧
      AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 (Measure.dirac ()) gradF_loc
        (fun i x (_ : Unit) ↦ gradF_loc i x) σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc
        (fun i x (_ : Unit) ↦ gradF_loc i x) G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      cfg.effLR * cfg.η_l ≤
        min (1 / (4 * L))
          (cfg.β₁ * (S : ℝ) * ((m : ℝ) - 1) * (1 + μ) /
            (32 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ)) ∧
      cfg.η_l ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      (∃ a > 0, ∃ γ > 0, conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ) := by
  dsimp only
  have hglobal_norm_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖globalGrad hetTrigGrad2D x‖ ≤ 1 := by
    intro x
    rw [globalGrad_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ j : Fin 2, hetTrigGrad2D j x‖ ≤ ∑ j : Fin 2, ‖hetTrigGrad2D j x‖ :=
      norm_sum_le _ _
    have h0 := norm_hetTrigGrad2D_le_one 0 x
    have h1 := norm_hetTrigGrad2D_le_one 1 x
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    rw [Fin.sum_univ_two]
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]
    linarith
  have hSmooth : AssumptionSmoothness hetTrigObj2D hetTrigGrad2D 1 :=
    { L_nonneg := zero_le_one
      hasGrad := hasGradientAt_hetTrigObj2D
      lipschitz := lipschitz_hetTrigGrad2D }
  refine ⟨?_, hSmooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then Real.pi / 2 else 0), fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [hetTrigGrad2D, Real.sin_pi_div_two] at h0
  · exact
      { σ_l_nonneg := le_rfl
        meas := fun i ↦ ((measurable_of_assumptionSmoothness hSmooth).1 i).comp measurable_fst
        integrable := fun _ _ ↦ integrable_const _
        integrable_sq := fun _ _ ↦ integrable_const _
        unbiased := fun _ _ ↦ by simp
        variance_le := fun _ _ ↦ by simp }
  · exact
      { G_g_nonneg := zero_le_one
        stoch_linf_le := fun i x _ ↦ linfNorm_hetTrigGrad2D_le_one i x
        local_linf_le := linfNorm_hetTrigGrad2D_le_one }
  · refine { σ_g_nonneg := by norm_num, heterogeneity_le := fun i x ↦ ?_ }
    have hglobal_le := hglobal_norm_le x
    have hi_le := norm_hetTrigGrad2D_le_one i x
    have hsub_le : ‖hetTrigGrad2D i x - globalGrad hetTrigGrad2D x‖ ≤ 2 := by
      calc
        ‖hetTrigGrad2D i x - globalGrad hetTrigGrad2D x‖
          ≤ ‖hetTrigGrad2D i x‖ + ‖globalGrad hetTrigGrad2D x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hi_le hglobal_le
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (hetTrigGrad2D i x - globalGrad hetTrigGrad2D x)]
  · intro x
    have hglobal_le := hglobal_norm_le x
    nlinarith [norm_nonneg (globalGrad hetTrigGrad2D x)]
  · intro x
    rw [globalObj_def, Fin.sum_univ_two]
    have h0 : 0 ≤ hetTrigObj2D 0 x := by
      unfold hetTrigObj2D
      linarith [Real.cos_le_one (x.ofLp 0)]
    have h1 : 0 ≤ hetTrigObj2D 1 x := by
      unfold hetTrigObj2D
      linarith [Real.cos_le_one (x.ofLp 1)]
    positivity
  · have hcfg_def : counterexampleParams =
        { η_l := 1 / (2 * (10 : ℝ) ^ 8)
          η_g := 1 / 2
          K := 2
          ε_v := 1 / 64
          α := 1 / 2
          β₁ := 1 / 2
          β₂ := 0 } := rfl
    rw [hcfg_def, le_min_iff]
    constructor <;> norm_num [FedLADAParams.effLR_def]
  · have hcfg_def : counterexampleParams =
        { η_l := 1 / (2 * (10 : ℝ) ^ 8)
          η_g := 1 / 2
          K := 2
          ε_v := 1 / 64
          α := 1 / 2
          β₁ := 1 / 2
          β₂ := 0 } := rfl
    rw [hcfg_def]
    have hsqrt : √(2 * (1 / 2 : ℝ) * (1 - 1 / 2) * ((2 : ℕ) : ℝ)) = 1 := by
      have : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [this, Real.sqrt_one]
    rw [hsqrt]
    norm_num
  · have hcfg_def : counterexampleParams =
        { η_l := 1 / (2 * (10 : ℝ) ^ 8)
          η_g := 1 / 2
          K := 2
          ε_v := 1 / 64
          α := 1 / 2
          β₁ := 1 / 2
          β₂ := 0 } := rfl
    refine ⟨1, zero_lt_one, ?_⟩
    let cfg := counterexampleParams
    let a : ℝ := 1
    let L : ℝ := 1
    let G_ϑ : ℝ := 64
    let A : ℝ := 4 * cfg.β₁ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2
    let B : ℝ := 1 + a - cfg.β₁
    let C : ℝ := cfg.α * (1 + a) * (1 + 1 / a) * cfg.η_l ^ 2
    refine ⟨(-B + √(B ^ 2 + 4 * A * C)) / (2 * A), ?_, ?_⟩
    · have hA_pos : 0 < A := by
        dsimp only [A, cfg, G_ϑ, L]; rw [hcfg_def]; norm_num
      have hB_pos : 0 < B := by
        dsimp only [B, cfg, a]; rw [hcfg_def]; norm_num
      have hC_pos : 0 < C := by
        dsimp only [C, cfg, a]; rw [hcfg_def]; norm_num
      have h4AC_pos : 0 < 4 * A * C := by positivity
      have hlt_sq : B ^ 2 < B ^ 2 + 4 * A * C := lt_add_of_pos_right (B ^ 2) h4AC_pos
      have hsqrt_gt : B < √(B ^ 2 + 4 * A * C) := by
        have h1 : √(B ^ 2) < √(B ^ 2 + 4 * A * C) :=
          Real.sqrt_lt_sqrt (sq_nonneg B) hlt_sq
        rwa [Real.sqrt_sq hB_pos.le] at h1
      exact div_pos (by linarith) (by positivity)
    · rw [conditionEquation_def]
      change A * ((-B + √(B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2 +
        B * ((-B + √(B ^ 2 + 4 * A * C)) / (2 * A)) - C = 0
      have hA_ne : A ≠ 0 := by
        dsimp only [A, cfg, G_ϑ, L]; rw [hcfg_def]; norm_num
      have hdisc_nonneg : 0 ≤ B ^ 2 + 4 * A * C := by
        dsimp only [A, B, C, cfg, a, G_ϑ, L]; rw [hcfg_def]; norm_num
      have hsq : √(B ^ 2 + 4 * A * C) ^ 2 = B ^ 2 + 4 * A * C :=
        Real.sq_sqrt hdisc_nonneg
      calc
        A * ((-B + √(B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2 +
            B * ((-B + √(B ^ 2 + 4 * A * C)) / (2 * A)) - C
          = (√(B ^ 2 + 4 * A * C) ^ 2 - (B ^ 2 + 4 * A * C)) / (4 * A) := by
            field_simp [hA_ne]
            ring
        _ = 0 := by
            rw [hsq, sub_self, zero_div]

/-- **Stochastic Partial-Participation Joint Intended-Domain Non-Vacuity Witness**:
inhabits every single hypothesis of `fedLADA_convergence_rate_partial` simultaneously on a genuine
2D heterogeneous (`hetTrigObj2D`, `hetTrigGrad2D`), stochastic (`Ω = Bool`, `boolUniformMeasure`,
`hetStochGrad2D`, `σ_l = 1`, `σ_g = 2`, `G_g = 2`), partial-participation (`m = 2, S = 1, K = 2`,
`T = 10`) instance and invokes `fedLADA_convergence_rate_partial` directly on `trajMeasure`. -/
private lemma hetTrig2D_assumptions :
    (∃ x : EuclideanSpace ℝ (Fin 2), hetTrigGrad2D 0 x ≠ hetTrigGrad2D 1 x) ∧
      AssumptionSmoothness hetTrigObj2D hetTrigGrad2D 1 ∧
      AssumptionBoundedStochGrad1 boolUniformMeasure hetTrigGrad2D hetStochGrad2D 1 ∧
      AssumptionBoundedStochGrad2 hetTrigGrad2D hetStochGrad2D 2 ∧
      AssumptionBoundedHeterogeneity hetTrigGrad2D 2 ∧
      (∀ x, ‖globalGrad hetTrigGrad2D x‖ ^ 2 ≤ (1 : ℝ) ^ 2) ∧
      (∀ x, (0 : ℝ) ≤ globalObj hetTrigObj2D x) := by
  have hglobal_norm_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖globalGrad hetTrigGrad2D x‖ ≤ 1 := by
    intro x
    rw [globalGrad_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ j : Fin 2, hetTrigGrad2D j x‖ ≤ ∑ j : Fin 2, ‖hetTrigGrad2D j x‖ :=
      norm_sum_le _ _
    have h0 := norm_hetTrigGrad2D_le_one 0 x
    have h1 := norm_hetTrigGrad2D_le_one 1 x
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    rw [Fin.sum_univ_two]
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]
    linarith
  have hSmooth : AssumptionSmoothness hetTrigObj2D hetTrigGrad2D 1 :=
    { L_nonneg := zero_le_one
      hasGrad := hasGradientAt_hetTrigObj2D
      lipschitz := lipschitz_hetTrigGrad2D }
  have h1 : AssumptionBoundedStochGrad1 boolUniformMeasure hetTrigGrad2D hetStochGrad2D 1 :=
    { σ_l_nonneg := zero_le_one
      meas := fun i ↦ by
        have h1m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ hetTrigGrad2D i p.1) :=
          ((measurable_of_assumptionSmoothness hSmooth).1 i).comp measurable_fst
        have h2m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
            WithLp.toLp 2 (fun j : Fin 2 ↦ if j = i then (if p.2 then (1 : ℝ) else -1) else 0)) :=
          (measurable_of_finite (fun b : Bool ↦
            WithLp.toLp 2 (fun j : Fin 2 ↦
              if j = i then (if b then (1 : ℝ) else -1) else 0))).comp measurable_snd
        exact h1m.add h2m
      integrable := fun _ _ ↦ Integrable.of_finite
      integrable_sq := fun _ _ ↦ Integrable.of_finite
      unbiased := fun i x ↦ by
        rw [integral_fintype Integrable.of_finite]
        have ht : boolUniformMeasure.real {true} = 1 / 2 := by
          change ((1 / 2 : ENNReal) • Measure.dirac true +
            (1 / 2 : ENNReal) • Measure.dirac false).real {true} = 1 / 2
          rw [measureReal_def]; simp [ENNReal.toReal_inv]
        have hf : boolUniformMeasure.real {false} = 1 / 2 := by
          change ((1 / 2 : ENNReal) • Measure.dirac true +
            (1 / 2 : ENNReal) • Measure.dirac false).real {false} = 1 / 2
          rw [measureReal_def]; simp [ENNReal.toReal_inv]
        rw [Fintype.sum_bool, ht, hf]
        ext j
        fin_cases i <;> fin_cases j <;> simp [hetStochGrad2D] <;> ring
      variance_le := fun i x ↦ by
        rw [integral_fintype Integrable.of_finite]
        have ht : boolUniformMeasure.real {true} = 1 / 2 := by
          change ((1 / 2 : ENNReal) • Measure.dirac true +
            (1 / 2 : ENNReal) • Measure.dirac false).real {true} = 1 / 2
          rw [measureReal_def]; simp [ENNReal.toReal_inv]
        have hf : boolUniformMeasure.real {false} = 1 / 2 := by
          change ((1 / 2 : ENNReal) • Measure.dirac true +
            (1 / 2 : ENNReal) • Measure.dirac false).real {false} = 1 / 2
          rw [measureReal_def]; simp [ENNReal.toReal_inv]
        rw [Fintype.sum_bool, ht, hf]
        have hsq_b : ∀ b : Bool, ‖hetStochGrad2D i x b - hetTrigGrad2D i x‖ ^ 2 = 1 := by
          intro b
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          fin_cases i <;> cases b <;> simp [hetStochGrad2D]
        rw [hsq_b true, hsq_b false]
        norm_num }
  have h2 : AssumptionBoundedStochGrad2 hetTrigGrad2D hetStochGrad2D 2 :=
    { G_g_nonneg := by norm_num
      stoch_linf_le := fun i x b ↦ by
        rw [linfNorm_le_iff (by norm_num)]
        intro j
        rw [hetStochGrad2D_apply]
        have hsin := Real.abs_sin_le_one (x.ofLp i)
        split_ifs with hji hb
        · exact (abs_add_le _ _).trans (by norm_num; linarith)
        · exact (abs_add_le _ _).trans (by norm_num; linarith)
        · norm_num
      local_linf_le := fun i x ↦ (linfNorm_hetTrigGrad2D_le_one i x).trans (by norm_num) }
  have hHet : AssumptionBoundedHeterogeneity hetTrigGrad2D 2 :=
    { σ_g_nonneg := by norm_num
      heterogeneity_le := fun i x ↦ by
        have hglobal_le := hglobal_norm_le x
        have hi_le := norm_hetTrigGrad2D_le_one i x
        have hsub_le : ‖hetTrigGrad2D i x - globalGrad hetTrigGrad2D x‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        nlinarith [norm_nonneg (hetTrigGrad2D i x - globalGrad hetTrigGrad2D x)] }
  have hGlob : ∀ x : EuclideanSpace ℝ (Fin 2), ‖globalGrad hetTrigGrad2D x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    intro x
    have hglobal_le := hglobal_norm_le x
    nlinarith [norm_nonneg (globalGrad hetTrigGrad2D x)]
  have hf_star : ∀ x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ globalObj hetTrigObj2D x := by
    intro x
    rw [globalObj_def, Fin.sum_univ_two]
    have h0 : 0 ≤ hetTrigObj2D 0 x := by unfold hetTrigObj2D; linarith [Real.cos_le_one (x.ofLp 0)]
    have h1 : 0 ≤ hetTrigObj2D 1 x := by unfold hetTrigObj2D; linarith [Real.cos_le_one (x.ofLp 1)]
    positivity
  refine ⟨?_, hSmooth, h1, h2, hHet, hGlob, hf_star⟩
  refine ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then Real.pi / 2 else 0), fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  simp [hetTrigGrad2D, Real.sin_pi_div_two] at h0

/-- **Stochastic Partial-Participation Joint Intended-Domain Non-Vacuity Witness**:
inhabits every single hypothesis of `fedLADA_convergence_rate_partial` simultaneously on a genuine
2D heterogeneous (`hetTrigObj2D`, `hetTrigGrad2D`), stochastic (`Ω = Bool`, `boolUniformMeasure`,
`hetStochGrad2D`, `σ_l = 1`, `σ_g = 2`, `G_g = 2`), partial-participation (`m = 2, S = 1, K = 2`,
`T = 10`) instance and invokes `fedLADA_convergence_rate_partial` directly on `trajMeasure`. -/
theorem joint_stochastic_non_vacuity_witness :
    let cfg : FedLADAParams :=
      { η_l := 1 / 16
        η_g := 1 / 36
        K := 2
        ε_v := 1 / 2
        α := 1 / 2
        β₁ := 1 / 2
        β₂ := 0 }
    let F_loc := hetTrigObj2D
    let gradF_loc := hetTrigGrad2D
    let g_est := hetStochGrad2D
    let μ := boolUniformMeasure
    let L : ℝ := 1
    let G_g : ℝ := 2
    let σ_l : ℝ := 1
    let σ_u : ℝ := 1
    let σ_g : ℝ := 2
    let f_star : ℝ := 0
    let G_ϑ : ℝ := 2
    let ϑ_min : ℝ := 1 / 2
    let μ_y : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 1
    let T : ℕ := 10
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
    let τM := trajMeasure m S cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    (∃ x : EuclideanSpace ℝ (Fin 2), gradF_loc 0 x ≠ gradF_loc 1 x) ∧
      AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc g_est G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
        (globalObj F_loc x₀ - f_star) /
            (cfg.effLR * cfg.η_l * C_eff * ϑ_min * (T : ℝ)) +
          constPsi_partial cfg 2 m S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y := by
  dsimp only
  obtain ⟨hneq, hSmooth, h1, h2, hHet, hGlob, hf_star⟩ := hetTrig2D_assumptions
  let cfg : FedLADAParams :=
    { η_l := 1 / 16
      η_g := 1 / 36
      K := 2
      ε_v := 1 / 2
      α := 1 / 2
      β₁ := 1 / 2
      β₂ := 0 }
  have hC : 0 < constC cfg.β₁ cfg.K := by norm_num [cfg, constC_def]
  have hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * cfg.η_l ^ 2 ≤ 1 := by
    norm_num [cfg]
  have hη_L : 4 * (1 : ℝ) * 2 * (cfg.effLR * cfg.η_l) ≤ 1 := by
    norm_num [cfg, FedLADAParams.effLR_def]
  have hη_part :
      36 * (1 : ℝ) * 2 * (cfg.effLR * cfg.η_l) * partialRatio 2 1 ≤ constC cfg.β₁ cfg.K := by
    norm_num [cfg, FedLADAParams.effLR_def, partialRatio_def, constC_def]
  have hconv := fedLADA_convergence_rate_partial (d := 2) (m := 2) (S := 1) (T := 10)
    boolUniformMeasure cfg
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg])
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) hC
    (G_g := 2) (G_ϑ := 2) (ϑ_min := 1 / 2) (L := 1) (f_star := 0) (σ_l := 1) (σ_g := 2)
    (σ_u := 1) (μ_y := 1)
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg])
    (by norm_num) (by norm_num) (by norm_num)
    hetTrigObj2D hetTrigGrad2D hetStochGrad2D hSmooth h1 h2 hHet hGlob hf_star
    hη_drift hη_L hη_part (WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2))
  exact ⟨hneq, hSmooth, h1, h2, hHet, hGlob, hf_star, hconv⟩

/-- **Stochastic Partial-Participation Non-Vacuity Witness in the `G_ϑ < 1` Regime**:
demonstrates that the repaired `fedLADA_convergence_rate_partial` (using `constC2_repaired` without
an extra `(1 ≤ G_ϑ)` hypothesis) is inhabited and invoked cleanly when `ε_v = 2`, `G_g = 2`, and
`G_ϑ = 1 / 2 < 1` on the same 2D heterogeneous stochastic problem. -/
theorem joint_stochastic_non_vacuity_witness_small_Gvartheta :
    let cfg : FedLADAParams :=
      { η_l := 1 / 4
        η_g := 1 / 36
        K := 2
        ε_v := 2
        α := 1 / 2
        β₁ := 1 / 2
        β₂ := 0 }
    let F_loc := hetTrigObj2D
    let gradF_loc := hetTrigGrad2D
    let g_est := hetStochGrad2D
    let μ := boolUniformMeasure
    let L : ℝ := 1
    let G_g : ℝ := 2
    let σ_l : ℝ := 1
    let σ_u : ℝ := 1
    let σ_g : ℝ := 2
    let f_star : ℝ := 0
    let G_ϑ : ℝ := 1 / 2
    let ϑ_min : ℝ := 1 / 2
    let μ_y : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 1
    let T : ℕ := 10
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
    let τM := trajMeasure m S cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    G_ϑ < 1 ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), gradF_loc 0 x ≠ gradF_loc 1 x) ∧
      AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc g_est G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM ≤
        (globalObj F_loc x₀ - f_star) /
            (cfg.effLR * cfg.η_l * C_eff * ϑ_min * (T : ℝ)) +
          constPsi_partial cfg 2 m S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ_y := by
  dsimp only
  obtain ⟨hneq, hSmooth, h1, h2, hHet, hGlob, hf_star⟩ := hetTrig2D_assumptions
  let cfg : FedLADAParams :=
    { η_l := 1 / 4
      η_g := 1 / 36
      K := 2
      ε_v := 2
      α := 1 / 2
      β₁ := 1 / 2
      β₂ := 0 }
  have hC : 0 < constC cfg.β₁ cfg.K := by norm_num [cfg, constC_def]
  have hη_drift :
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * cfg.η_l ^ 2 ≤ 1 := by
    norm_num [cfg]
  have hη_L : 4 * (1 : ℝ) * (1 / 2 : ℝ) * (cfg.effLR * cfg.η_l) ≤ 1 := by
    norm_num [cfg, FedLADAParams.effLR_def]
  have hη_part :
      36 * (1 : ℝ) * (1 / 2 : ℝ) * (cfg.effLR * cfg.η_l) * partialRatio 2 1 ≤
        constC cfg.β₁ cfg.K := by
    norm_num [cfg, FedLADAParams.effLR_def, partialRatio_def, constC_def]
  have hconv := fedLADA_convergence_rate_partial (d := 2) (m := 2) (S := 1) (T := 10)
    boolUniformMeasure cfg
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg])
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg]) hC
    (G_g := 2) (G_ϑ := 1 / 2) (ϑ_min := 1 / 2) (L := 1) (f_star := 0) (σ_l := 1) (σ_g := 2)
    (σ_u := 1) (μ_y := 1)
    (by norm_num [cfg]) (by norm_num [cfg]) (by norm_num [cfg])
    (by norm_num) (by norm_num) (by norm_num)
    hetTrigObj2D hetTrigGrad2D hetStochGrad2D hSmooth h1 h2 hHet hGlob hf_star
    hη_drift hη_L hη_part (WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2))
  exact ⟨by norm_num, hneq, hSmooth, h1, h2, hHet, hGlob, hf_star, hconv⟩

end NonVacuity

end

end Papers.arxiv_2308_00522
