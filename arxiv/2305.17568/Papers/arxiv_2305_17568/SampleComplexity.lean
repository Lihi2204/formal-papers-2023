module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.AlgorithmProcess

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sample Complexity of Decentralized Primal-Dual Actor-Critic (`Theorem 4.6`)

Formalization of the sample-based convergence theorem (`Theorem 4.6`) and its unconditional
$0$-hop specialization for Donghao Ying,
Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method
for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.alg1PrimalStep`,
  `Papers.arxiv_2305_17568.alg1BatchSize`,
  `Papers.arxiv_2305_17568.alg1EpisodeHorizon`: step-size, batch-size, and repaired episode
  horizon schedules for Theorem 4.6.
* `Papers.arxiv_2305_17568.thm_sample_complexity_core`,
  `Papers.arxiv_2305_17568.thm_sample_complexity`,
  `Papers.arxiv_2305_17568.thm_sample_complexity_zero_hop`: Theorem 4.6 achieving an
  $(\mathcal{O}(\epsilon) + \mathcal{O}(\phi_0^{2\kappa}))$-FOSP with probability at least
  $1 - \delta$ using $\widetilde{\mathcal{O}}(\epsilon^{-3.5})$ samples under the repaired episode
  length $H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Section 4 (`file/4_convergence.tex`, lines 64–73) and
Appendix G (`app/appendix4.tex`, lines 294–355).

## Formalization Notes

- In `file/4_convergence.tex` line 66 and `app/appendix4.tex` lines 305, 308, and 317, Theorem 4.6
  states literal episode horizon $H = \log(1 / \epsilon)$ (refuted in `PrimalDualConvergence.lean`
  by `sample_complexity_literal_H_erratum_counterexample`) and in `app/appendix4.tex` lines 520–530
  conditions $\mathcal{T}_2$ on $\mathcal{F}^{t-1}$ despite batch dependence of $\mu^{t+1}$.
  `thm_sample_complexity` and `thm_sample_complexity_zero_hop` establish the repaired theorem using
  `alg1EpisodeHorizon mdp.discount eps` ($H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$)
  and the uniform-in-dual single-batch concentration bound `prop_estimators_uniform_dual`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

/-! ### 1. Algorithm 1 Schedule Formulas and Sample-Count Asymptotic Bounds -/

section SampleComplexityHelpers

/-- Primal step size $\eta_\theta = 1 / ((1 + \overline{\mu}) L_\theta +
4 (M_r M_\pi / (1 - \gamma)^2)^2 \eta_\mu)$ in Theorem 4.6. -/
def alg1PrimalStep (γ L_θ μBar M_r M_π η_μ : ℝ) : ℝ :=
  1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - γ) ^ 2) ^ 2 * η_μ)

/-- Definitional unfolding of `alg1PrimalStep`. -/
theorem alg1PrimalStep_def (γ L_θ μBar M_r M_π η_μ : ℝ) :
    alg1PrimalStep γ L_θ μBar M_r M_π η_μ =
      1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - γ) ^ 2) ^ 2 * η_μ) := (rfl)

/-- Batch size $B = \lceil c_B (-\log(\delta / (2n(T+1)))) \epsilon^{-2} \rceil$ in Theorem 4.6. -/
def alg1BatchSize (n T : ℕ) (c_B eps δ : ℝ) : ℕ :=
  Nat.ceil (c_B * (-Real.log (δ / (2 * (n : ℝ) * ((T : ℝ) + 1)))) * eps ^ (-2 : ℝ))

/-- Definitional unfolding of `alg1BatchSize`. -/
theorem alg1BatchSize_def (n T : ℕ) (c_B eps δ : ℝ) :
    alg1BatchSize n T c_B eps δ =
      Nat.ceil (c_B * (-Real.log (δ / (2 * (n : ℝ) * ((T : ℝ) + 1)))) * eps ^ (-2 : ℝ)) :=
  (rfl)

/-- Repaired episode length $H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$
for Theorem 4.6. -/
def alg1EpisodeHorizon (γ eps : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / eps) / (1 - γ)) + 1

/-- Definitional unfolding of `alg1EpisodeHorizon`. -/
theorem alg1EpisodeHorizon_def (γ eps : ℝ) :
    alg1EpisodeHorizon γ eps = Nat.ceil (Real.log (1 / eps) / (1 - γ)) + 1 := (rfl)

private theorem one_le_rpow_neg_of_pos_of_le_one {x p : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1)
    (hp : 0 ≤ p) : 1 ≤ x ^ (-p) := by
  rw [Real.rpow_neg hx₀.le]
  exact one_le_inv₀ (Real.rpow_pos_of_pos hx₀ p) |>.mpr (Real.rpow_le_one hx₀.le hx₁ hp)

private theorem neg_log_delta0_le_const_mul {n : ℕ} {c_T eps δ : ℝ} (hn : 0 < n) (hc_T : 0 < c_T)
    (heps₀ : 0 < eps) (heps₁ : eps ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let T : ℕ := Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))
    let δ₀ : ℝ := δ / (2 * (n : ℝ) * ((T : ℝ) + 1))
    1 ≤ T ∧ (T : ℝ) ≤ (c_T + 1) * eps ^ (-(3 / 2 : ℝ)) ∧
      -Real.log δ₀ ≤
        (max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2 + 2) * Real.log (2 / (eps * δ)) := by
  intro T δ₀
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hrpow_ge1 : 1 ≤ eps ^ (-(3 / 2 : ℝ)) :=
    one_le_rpow_neg_of_pos_of_le_one heps₀ heps₁ (by norm_num)
  have hargT_pos : 0 < c_T * eps ^ (-(3 / 2 : ℝ)) := by positivity
  have hT1 : 1 ≤ T := Nat.one_le_ceil_iff.mpr hargT_pos
  have hT_lt : (T : ℝ) < c_T * eps ^ (-(3 / 2 : ℝ)) + 1 := Nat.ceil_lt_add_one hargT_pos.le
  have hT_le : (T : ℝ) ≤ (c_T + 1) * eps ^ (-(3 / 2 : ℝ)) := by linarith
  have hT1_le : (T : ℝ) + 1 ≤ (c_T + 2) * eps ^ (-(3 / 2 : ℝ)) := by linarith
  have hrpow_cmp : eps ^ (-(3 / 2 : ℝ)) ≤ eps ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge heps₀ heps₁ (by norm_num)
  have hrpow2_eq : eps ^ (-2 : ℝ) = (eps ^ 2)⁻¹ := by rw [Real.rpow_neg heps₀.le]; norm_cast
  have hinv_delta : δ⁻¹ ≤ (δ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hδ₀) (by nlinarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2_le : 2 ≤ 2 / (eps * δ) :=
    (le_div_iff₀ (mul_pos heps₀ hδ₀)).mpr (by nlinarith)
  have hlog_ge : Real.log 2 ≤ Real.log (2 / (eps * δ)) :=
    Real.log_le_log zero_lt_two h2_le
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hinv_δ₀ : 1 / δ₀ ≤ (n : ℝ) * (c_T + 2) * (2 / (eps * δ)) ^ 2 := by
    dsimp only [δ₀]; rw [one_div_div]
    calc 2 * (n : ℝ) * ((T : ℝ) + 1) / δ
        ≤ 2 * (n : ℝ) * ((c_T + 2) * eps ^ (-(3 / 2 : ℝ))) / δ := by gcongr
      _ ≤ 2 * (n : ℝ) * ((c_T + 2) * eps ^ (-2 : ℝ)) / δ := by gcongr
      _ = 2 * (n : ℝ) * (c_T + 2) * (eps ^ 2)⁻¹ * δ⁻¹ := by rw [hrpow2_eq]; ring
      _ ≤ 2 * (n : ℝ) * (c_T + 2) * (eps ^ 2)⁻¹ * (δ ^ 2)⁻¹ := by gcongr
      _ ≤ 4 * (n : ℝ) * (c_T + 2) * (eps ^ 2)⁻¹ * (δ ^ 2)⁻¹ := by
          have hpos : 0 ≤ (n : ℝ) * (c_T + 2) * (eps ^ 2)⁻¹ * (δ ^ 2)⁻¹ := by positivity
          nlinarith
      _ = (n : ℝ) * (c_T + 2) * (2 / (eps * δ)) ^ 2 := by field_simp [heps₀.ne', hδ₀.ne']; ring
  have hlog_δ₀ : -Real.log δ₀ ≤ Real.log ((n : ℝ) * (c_T + 2)) + 2 * Real.log (2 / (eps * δ)) := by
    rw [← Real.log_inv, ← one_div]
    calc Real.log (1 / δ₀) ≤ Real.log ((n : ℝ) * (c_T + 2) * (2 / (eps * δ)) ^ 2) :=
          Real.log_le_log (one_div_pos.mpr hδ₀_pos) hinv_δ₀
      _ = Real.log ((n : ℝ) * (c_T + 2)) + 2 * Real.log (2 / (eps * δ)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hconst_le : Real.log ((n : ℝ) * (c_T + 2)) ≤
      (max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2) * Real.log (2 / (eps * δ)) := by
    calc Real.log ((n : ℝ) * (c_T + 2)) ≤ max 0 (Real.log ((n : ℝ) * (c_T + 2))) := le_max_right _ _
      _ = (max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ (max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2) * Real.log (2 / (eps * δ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  refine ⟨hT1, hT_le, ?_⟩
  linarith

private theorem sample_count_le_const_mul {n : ℕ} {γ c_T c_0 c_B C_Q eps δ : ℝ}
    {B H K_eval : ℕ} (hn : 0 < n) (_hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hc_T : 0 < c_T)
    (hc_0 : 0 < c_0) (hc_B : 0 < c_B) (hCQ : 0 < C_Q) (heps₀ : 0 < eps) (heps₁ : eps ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hB_def : B = alg1BatchSize n (Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))) c_B eps δ)
    (hH_def : H = alg1EpisodeHorizon γ eps)
    (hK_le : (K_eval : ℝ) ≤ C_Q / (c_0 * Real.sqrt eps) ^ 2 + 1) :
    let T : ℕ := Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))
    let C_log : ℝ := max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2 + 2
    let C_B' : ℝ := (c_B + 1 / Real.log 2) * C_log
    let C_H : ℝ := 1 / (1 - γ) + 2 / Real.log 2
    let C_K' : ℝ := 2 * (C_Q / c_0 ^ 2 + 1) / (Real.log 2) ^ 2
    let C_S : ℝ := (c_T + 1) * (C_B' * C_H + C_K')
    0 < C_S ∧ (T : ℝ) * ((B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ)) ≤
      C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) := by
  intro T C_log C_B' C_H C_K' C_S
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hT1, hT_le, hlog_δ₀⟩ := neg_log_delta0_le_const_mul hn hc_T heps₀ heps₁ hδ₀ hδ₁
  let δ₀ : ℝ := δ / (2 * (n : ℝ) * ((T : ℝ) + 1))
  have hneg_δ₀_ge : Real.log 2 ≤ -Real.log δ₀ :=
    (neg_log_delta1_le hn hT1 hδ₀ hδ₁).2.2.2.2.1
  have hrpow2_ge1 : 1 ≤ eps ^ (-2 : ℝ) := one_le_rpow_neg_of_pos_of_le_one heps₀ heps₁ (by norm_num)
  have hC_log_pos : 0 < C_log := by dsimp only [C_log]; positivity
  have hCB'_pos : 0 < C_B' := by dsimp only [C_B']; positivity
  have hCH_pos : 0 < C_H := by dsimp only [C_H]; positivity
  have hCK'_pos : 0 < C_K' := by dsimp only [C_K']; positivity
  have hCS_pos : 0 < C_S := by dsimp only [C_S]; positivity
  have hlog_eps_ge : Real.log 2 ≤ Real.log (2 / eps) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ heps₀).mpr (by linarith))
  have hlog_ed_ge : Real.log 2 ≤ Real.log (2 / (eps * δ)) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ (mul_pos heps₀ hδ₀)).mpr (by nlinarith))
  have hlog_ed_nn : 0 ≤ Real.log (2 / (eps * δ)) := hlog2.le.trans hlog_ed_ge
  have hlog_eps_nn : 0 ≤ Real.log (2 / eps) := hlog2.le.trans hlog_eps_ge
  have hB_le : (B : ℝ) ≤ C_B' * eps ^ (-2 : ℝ) * Real.log (2 / (eps * δ)) := by
    have harg_nn : 0 ≤ c_B * (-Real.log δ₀) * eps ^ (-2 : ℝ) :=
      mul_nonneg (mul_nonneg hc_B.le (hlog2.le.trans hneg_δ₀_ge)) (by positivity)
    have hceil : (B : ℝ) < c_B * (-Real.log δ₀) * eps ^ (-2 : ℝ) + 1 := by
      rw [hB_def, alg1BatchSize_def]
      exact Nat.ceil_lt_add_one harg_nn
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * (-Real.log δ₀) * eps ^ (-2 : ℝ) := by
      have h1a : 1 ≤ (1 / Real.log 2) * (-Real.log δ₀) := by
        calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
          _ ≤ (1 / Real.log 2) * (-Real.log δ₀) :=
            mul_le_mul_of_nonneg_left hneg_δ₀_ge (by positivity)
      simpa using mul_le_mul h1a hrpow2_ge1 zero_le_one (by positivity)
    calc (B : ℝ) ≤ c_B * (-Real.log δ₀) * eps ^ (-2 : ℝ) +
          (1 / Real.log 2) * (-Real.log δ₀) * eps ^ (-2 : ℝ) := by linarith
      _ = (c_B + 1 / Real.log 2) * (-Real.log δ₀) * eps ^ (-2 : ℝ) := by ring
      _ ≤ (c_B + 1 / Real.log 2) * (C_log * Real.log (2 / (eps * δ))) * eps ^ (-2 : ℝ) := by gcongr
      _ = C_B' * eps ^ (-2 : ℝ) * Real.log (2 / (eps * δ)) := by dsimp only [C_B']; ring
  have hH_le : (H : ℝ) ≤ C_H * Real.log (2 / eps) := by
    have hargH_nn : 0 ≤ Real.log (1 / eps) / (1 - γ) :=
      div_nonneg (Real.log_nonneg ((one_le_div heps₀).mpr heps₁)) h1γ.le
    have hceil : (H : ℝ) < Real.log (1 / eps) / (1 - γ) + 2 := by
      rw [hH_def, alg1EpisodeHorizon_def]
      push_cast
      linarith [Nat.ceil_lt_add_one hargH_nn]
    have hlog_mono : Real.log (1 / eps) ≤ Real.log (2 / eps) :=
      Real.log_le_log (one_div_pos.mpr heps₀) (div_le_div_of_nonneg_right (by norm_num) heps₀.le)
    have hdiv : Real.log (1 / eps) / (1 - γ) ≤ Real.log (2 / eps) / (1 - γ) :=
      div_le_div_of_nonneg_right hlog_mono h1γ.le
    have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (2 / eps) := by
      calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (2 / Real.log 2) * Real.log (2 / eps) :=
          mul_le_mul_of_nonneg_left hlog_eps_ge (by positivity)
    calc (H : ℝ) ≤ Real.log (2 / eps) / (1 - γ) + (2 / Real.log 2) * Real.log (2 / eps) := by
          linarith
      _ = C_H * Real.log (2 / eps) := by dsimp only [C_H]; ring
  have hK_bound : 2 * (K_eval : ℝ) ≤
      C_K' * eps ^ (-2 : ℝ) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) := by
    have hrpow2_eq : eps ^ (-2 : ℝ) = (eps ^ 2)⁻¹ := by rw [Real.rpow_neg heps₀.le]; norm_cast
    have heps_inv_le : eps⁻¹ ≤ eps ^ (-2 : ℝ) := by
      rw [hrpow2_eq]; exact inv_anti₀ (sq_pos_of_pos heps₀) (by nlinarith)
    have hlog1 : 1 ≤ Real.log (2 / eps) / Real.log 2 := (one_le_div hlog2).mpr hlog_eps_ge
    have hlog2' : 1 ≤ Real.log (2 / (eps * δ)) / Real.log 2 := (one_le_div hlog2).mpr hlog_ed_ge
    have hsq_K : C_Q / (c_0 * Real.sqrt eps) ^ 2 + 1 ≤ (C_Q / c_0 ^ 2 + 1) * eps ^ (-2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt heps₀.le]
      have h1 : C_Q / (c_0 ^ 2 * eps) = (C_Q / c_0 ^ 2) * eps⁻¹ := by ring
      rw [h1]
      exact (add_le_add (mul_le_mul_of_nonneg_left heps_inv_le (by positivity))
        hrpow2_ge1).trans_eq (by ring)
    calc 2 * (K_eval : ℝ) ≤ 2 * (C_Q / c_0 ^ 2 + 1) * eps ^ (-2 : ℝ) := by linarith
      _ ≤ (2 * (C_Q / c_0 ^ 2 + 1) * eps ^ (-2 : ℝ)) *
            ((Real.log (2 / eps) / Real.log 2) * (Real.log (2 / (eps * δ)) / Real.log 2)) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact one_le_mul_of_one_le_of_one_le hlog1 hlog2'
      _ = C_K' * eps ^ (-2 : ℝ) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) := by
          dsimp only [C_K']; ring
  have hBH_le : (B : ℝ) * (H : ℝ) ≤
      (C_B' * C_H) * eps ^ (-2 : ℝ) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) := by
    have hb_nn : 0 ≤ C_B' * eps ^ (-2 : ℝ) * Real.log (2 / (eps * δ)) :=
      mul_nonneg (by positivity) hlog_ed_nn
    exact (mul_le_mul hB_le hH_le (Nat.cast_nonneg H) hb_nn).trans_eq (by ring)
  have hsum_le : (B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ) ≤
      (C_B' * C_H + C_K') * eps ^ (-2 : ℝ) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) :=
    (add_le_add hBH_le hK_bound).trans_eq (by ring)
  have hprod := mul_le_mul hT_le hsum_le (by positivity) (by positivity)
  have hrpow_add : eps ^ (-(3 / 2 : ℝ)) * eps ^ (-2 : ℝ) = eps ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add heps₀]; norm_num
  refine ⟨hCS_pos, hprod.trans_eq ?_⟩
  calc (c_T + 1) * eps ^ (-(3 / 2 : ℝ)) *
        ((C_B' * C_H + C_K') * eps ^ (-2 : ℝ) * Real.log (2 / eps) * Real.log (2 / (eps * δ)))
      = C_S * (eps ^ (-(3 / 2 : ℝ)) * eps ^ (-2 : ℝ)) * Real.log (2 / eps) *
          Real.log (2 / (eps * δ)) := by dsimp only [C_S]; ring
    _ = C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) := by
        rw [hrpow_add]

private theorem sample_complexity_gap_bound {n T : ℕ}
    {L_θθ L_θμ M_L M_θ μBar c_μ c_T C_μ C_θ K_q qErr qErrMax eps η_μ : ℝ}
    (hLθθ : 0 < L_θθ) (hLθμ : 0 < L_θμ) (hML : 0 < M_L) (hMθ : 0 < M_θ)
    (hμBar : 0 < μBar) (hc_μ : 0 < c_μ) (hc_T : 0 < c_T)
    (hCμ : 0 < C_μ) (hCθ : 0 < C_θ) (hKq : 0 < K_q)
    (heps₀ : 0 < eps) (heps₁ : eps ≤ 1) (hq_nn : 0 ≤ qErr) (hq_le : qErr ≤ qErrMax)
    (hT_pos : 0 < T) (hT_ge : c_T * eps ^ (-(3 / 2 : ℝ)) ≤ (T : ℝ))
    (hη_μ : η_μ = c_μ * eps ^ (-(1 / 2 : ℝ))) :
    let ε_θ_max : ℝ := C_θ + K_q * qErrMax ^ 2
    let G_θ_max : ℝ := M_θ + Real.sqrt ε_θ_max
    let A_pref : ℝ := (L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ) + 8 * (L_θθ + G_θ_max) +
      16 * L_θμ ^ 2 * c_μ
    let C₁ : ℝ := 2 * A_pref *
      (2 * M_L / c_T + (n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T) + C_θ / (8 * L_θμ ^ 2 * c_μ) +
        c_μ * C_μ) + 2 * C_θ + (Real.sqrt n * μBar / c_μ + Real.sqrt C_μ) ^ 2
    let C_q : ℝ := (2 * A_pref / (8 * L_θμ ^ 2 * c_μ) + 2) * K_q
    let ε_μ : ℝ := C_μ * eps ^ 2
    let ε_θ : ℝ := C_θ * eps + K_q * qErr ^ 2
    2 * ((L_θθ + (M_θ + Real.sqrt ε_θ)) ^ 2 / (L_θμ ^ 2 * η_μ) +
        8 * (L_θθ + (M_θ + Real.sqrt ε_θ)) + 16 * L_θμ ^ 2 * η_μ) *
      (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
        ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) +
      2 * ε_θ + (Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ) ^ 2 ≤
    C₁ * eps + C_q * qErr ^ 2 := by
  intro ε_θ_max G_θ_max A_pref C₁ C_q ε_μ ε_θ
  let s : ℝ := Real.sqrt eps
  have hs_pos : 0 < s := Real.sqrt_pos.mpr heps₀
  have hs_le1 : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using heps₁⟩
  have hs_sq : s ^ 2 = eps := Real.sq_sqrt heps₀.le
  have hs_inv_ge1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le1
  have hs_le_inv : s ≤ s⁻¹ := hs_le1.trans hs_inv_ge1
  have hη_μ_eq : η_μ = c_μ * s⁻¹ := by
    rw [hη_μ]; dsimp only [s]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg heps₀.le]
  have hη_μ_pos : 0 < η_μ := by rw [hη_μ_eq]; positivity
  have hrpow3 : eps ^ (-(3 / 2 : ℝ)) = s⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast s⁻¹ 3, show s⁻¹ = eps ^ (-(1 / 2 : ℝ)) by
      dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg heps₀.le],
      ← Real.rpow_mul heps₀.le]
    congr 1; norm_num
  have hcT_le_T : c_T * s⁻¹ ^ 3 ≤ (T : ℝ) := by rwa [← hrpow3]
  have hε_θ_nn : 0 ≤ ε_θ := by dsimp only [ε_θ]; positivity
  have hε_θ_le_max : ε_θ ≤ ε_θ_max :=
    add_le_add (mul_le_of_le_one_right hCθ.le heps₁)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_le 2) hKq.le)
  let G_θ : ℝ := M_θ + Real.sqrt ε_θ
  have hG_le : G_θ ≤ G_θ_max := add_le_add le_rfl (Real.sqrt_le_sqrt hε_θ_le_max)
  have hG_nn : 0 ≤ G_θ := by dsimp only [G_θ]; positivity
  have hfac1 : (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ ≤
      A_pref * s⁻¹ := by
    have h1 : (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) ≤
        ((L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ)) * s⁻¹ := by
      rw [hη_μ_eq]
      have hsq : (L_θθ + G_θ) ^ 2 ≤ (L_θθ + G_θ_max) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hG_le) 2
      calc (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * (c_μ * s⁻¹))
          = ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * c_μ)) * s := by field_simp [hs_pos.ne']
        _ ≤ ((L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ)) * s⁻¹ := by gcongr
    have h2 : 8 * (L_θθ + G_θ) ≤ 8 * (L_θθ + G_θ_max) * s⁻¹ := by
      calc 8 * (L_θθ + G_θ) ≤ 8 * (L_θθ + G_θ_max) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hG_le) (by norm_num)
        _ ≤ 8 * (L_θθ + G_θ_max) * s⁻¹ := mul_le_mul_of_nonneg_left hs_inv_ge1 (by positivity)
    have h3 : 16 * L_θμ ^ 2 * η_μ = (16 * L_θμ ^ 2 * c_μ) * s⁻¹ := by rw [hη_μ_eq]; ring
    exact (add_le_add (add_le_add h1 h2) h3.le).trans_eq (by dsimp only [A_pref]; ring)
  have hinvT : 1 / (T : ℝ) ≤ s ^ 3 / c_T := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hT_pos) hc_T, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hcT_le_T (pow_nonneg hs_pos.le 3)
    have hcan : s ^ 3 * (c_T * s⁻¹ ^ 3) = c_T := by
      rw [← mul_assoc, mul_comm (s ^ 3) c_T, mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne',
        one_pow, mul_one]
    linarith
  have hfac2 : 2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
      ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ ≤
      (2 * M_L / c_T + (n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T) + C_θ / (8 * L_θμ ^ 2 * c_μ) +
        c_μ * C_μ) * s ^ 3 + (K_q / (8 * L_θμ ^ 2 * c_μ)) * s * qErr ^ 2 := by
    have ht1 : 2 * M_L / (T : ℝ) ≤ (2 * M_L / c_T) * s ^ 3 := by
      rw [show 2 * M_L / (T : ℝ) = (2 * M_L) * (1 / (T : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hinvT (by positivity)).trans_eq (by ring)
    have ht2 : (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) ≤
        ((n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T)) * s ^ 3 := by
      rw [hη_μ_eq, show (n : ℝ) * μBar ^ 2 / (2 * (c_μ * s⁻¹) * (T : ℝ)) =
        ((n : ℝ) * μBar ^ 2 / (2 * c_μ)) * s * (1 / (T : ℝ)) by field_simp [hs_pos.ne']]
      calc ((n : ℝ) * μBar ^ 2 / (2 * c_μ)) * s * (1 / (T : ℝ))
          ≤ ((n : ℝ) * μBar ^ 2 / (2 * c_μ)) * s * (s ^ 3 / c_T) :=
            mul_le_mul_of_nonneg_left hinvT (by positivity)
        _ = ((n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T)) * s * s ^ 3 := by ring
        _ ≤ ((n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T)) * 1 * s ^ 3 := by gcongr
        _ = ((n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T)) * s ^ 3 := by ring
    have ht3 : ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) ≤
        (C_θ / (8 * L_θμ ^ 2 * c_μ)) * s ^ 3 + (K_q / (8 * L_θμ ^ 2 * c_μ)) * s * qErr ^ 2 := by
      have hden : 8 * L_θμ ^ 2 * c_μ * s⁻¹ ≤ 2 * L_θθ + 8 * L_θμ ^ 2 * η_μ := by
        rw [hη_μ_eq, ← mul_assoc]; exact le_add_of_nonneg_left (mul_nonneg zero_le_two hLθθ.le)
      refine (div_le_div_of_nonneg_left hε_θ_nn (by positivity) hden).trans_eq ?_
      dsimp only [ε_θ]; rw [← hs_sq]; field_simp [hs_pos.ne', hLθμ.ne', hc_μ.ne']
    have ht4 : η_μ * ε_μ = (c_μ * C_μ) * s ^ 3 := by
      dsimp only [ε_μ]; rw [hη_μ_eq, ← hs_sq]; field_simp [hs_pos.ne']
    exact (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4.le).trans_eq (by ring)
  have hfac2_nn : 0 ≤ 2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
      ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ := by positivity
  have hprod : 2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) +
        16 * L_θμ ^ 2 * η_μ) *
      (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
        ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) ≤
      2 * A_pref * (2 * M_L / c_T + (n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T) +
        C_θ / (8 * L_θμ ^ 2 * c_μ) + c_μ * C_μ) * eps +
        (2 * A_pref / (8 * L_θμ ^ 2 * c_μ)) * K_q * qErr ^ 2 := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hfac1 zero_le_two) hfac2 hfac2_nn
      (by positivity)
    refine hm.trans_eq ?_
    rw [← hs_sq]; field_simp [hs_pos.ne', hLθμ.ne', hc_μ.ne', hc_T.ne']
  have hdual_term : (Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ) ^ 2 ≤
      (Real.sqrt n * μBar / c_μ + Real.sqrt C_μ) ^ 2 * eps := by
    have h1 : Real.sqrt n * μBar / η_μ = (Real.sqrt n * μBar / c_μ) * s := by
      rw [hη_μ_eq]; field_simp [hs_pos.ne', hc_μ.ne']
    have h2 : Real.sqrt ε_μ ≤ Real.sqrt C_μ * s := by
      dsimp only [ε_μ]
      rw [Real.sqrt_mul hCμ.le, Real.sqrt_sq heps₀.le, ← hs_sq, sq]
      calc Real.sqrt C_μ * (s * s) = (Real.sqrt C_μ * s) * s := by ring
        _ ≤ (Real.sqrt C_μ * s) * 1 := mul_le_mul_of_nonneg_left hs_le1 (by positivity)
        _ = Real.sqrt C_μ * s := mul_one _
    have hsum : Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ ≤
        (Real.sqrt n * μBar / c_μ + Real.sqrt C_μ) * s :=
      (add_le_add h1.le h2).trans_eq (by ring)
    exact (pow_le_pow_left₀ (by positivity) hsum 2).trans_eq (by rw [mul_pow, hs_sq])
  have h2ε : 2 * ε_θ = 2 * C_θ * eps + 2 * K_q * qErr ^ 2 := by dsimp only [ε_θ]; ring
  exact (add_le_add (add_le_add hprod h2ε.le) hdual_term).trans_eq (by dsimp only [C₁, C_q]; ring)

end SampleComplexityHelpers

/-! ### 2. Repaired `Theorem 4.6` (Sample-Based Convergence and Sample Complexity) -/

section Theorem4_6

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Core sample-based convergence theorem: for a uniform shadow-reward bound `M_r` and a uniform
shadow-Q error cap `qErrMax`, produces constants `C₁, C_q > 0` independent of `(κ, evalQ, qErr,
eps, δ, θ₀, μ₀)`, and for any `(κ, evalQ)` satisfying Assumption 4.5 produces `C_S > 0`
independent of `(eps, δ, θ₀, μ₀)` such that Algorithm 1 finds a `(C₁ * eps + C_q * qErr ^ 2)`-FOSP
within `T` outer iterations with probability at least `1 - δ` using at most
`C_S * eps ^ (-7 / 2) * log(2 / eps) * log(2 / (eps * δ))` total samples. -/
theorem thm_sample_complexity_core (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r c_μ c_T c_0 c_B qErrMax : ℝ}
    (hn : 0 < n) (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    (hc_μ : 0 < c_μ) (hc_T : 0 < c_T) (hc_0 : 0 < c_0) (hc_B : 0 < c_B) :
    ∃ C₁ C_q : ℝ, 0 < C₁ ∧ 0 < C_q ∧
      ∀ (κ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P_q : Measure Ω) [IsProbabilityMeasure P_q]
        (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
          SubState S (kHopNeighbors mdp.graph κ i) ×
            SubAction A (kHopNeighbors mdp.graph κ i) → ℝ),
        HasQEstimationAccuracy P_q mdp π κ sBar aBar ThetaSet evalQ →
        ∃ C_S : ℝ, 0 < C_S ∧
          ∀ (eps δ qErr : ℝ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n)),
            0 < eps → eps ≤ 1 → 0 < δ → δ < 1 → 0 ≤ qErr → qErr ≤ qErrMax →
            θ₀ ∈ ThetaSet →
            (∀ θ' ∈ ThetaSet, ∀ j,
              HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.f j) qErr ∧
              HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.g j) qErr) →
            let T : ℕ := Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))
            let η_μ : ℝ := c_μ * eps ^ (-(1 / 2 : ℝ))
            let η_θ : ℝ := alg1PrimalStep mdp.discount L_θ μBar M_r M_π η_μ
            let B : ℕ := alg1BatchSize n T c_B eps δ
            let H : ℕ := alg1EpisodeHorizon mdp.discount eps
            ∃ K_eval : ℕ, 1 ≤ T ∧ 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ K_eval ∧
              (∀ᵐ ω ∂P_q, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
                ‖evalQ ω i θ r K_eval - fun p ↦ truncatedLocalRewardQValue mdp
                  (evalParamPolicy π θ) i κ r sBar aBar p.1 p.2‖ ≤
                  ‖r‖ * (c_0 * Real.sqrt eps)) ∧
              (T : ℝ) * ((B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ)) ≤
                C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) ∧
              ∀ᵐ ω ∂P_q, 1 - δ ≤
                (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                  (evalQ ω) T θ₀).toMeasure.real
                  { seq | ∃ tStar < T,
                    let it := alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                      (evalQ ω) T θ₀ μ₀ seq tStar
                    let itNext := alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                      (evalQ ω) T θ₀ μ₀ seq (tStar + 1)
                    IsEpsFOSP mdp prob π ThetaSet μBar it.1 itNext.2
                      (C₁ * eps + C_q * qErr ^ 2) } := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hL_pos, _⟩ := (hasUtilityLipschitzGrad_iff mdp prob L_lam).mp hutil
  obtain ⟨hM_π_pos, hL_θ_pos, _⟩ :=
    (hasBoundedScoreAndSmoothUtilities_iff mdp prob π ThetaSet M_π L_θ).mp hpol
  obtain ⟨hμBar, _⟩ := (hasDualInteriorBound_iff mdp prob π ThetaSet μBar).mp hdual
  obtain ⟨M_L, M_θ, hML_pos, hMθ_pos, hMLθ⟩ :=
    lemma_properties_lagrangian_bound mdp prob π hutil hpol hμBar
  let R_n : ℝ := 2 / Real.log 2 + 8 * (1 + Real.log (((n : ℝ) + 2) / 2) / Real.log 2)
  let C_conc1 : ℝ := 2 * (R_n / c_B + 1) / (1 - mdp.discount) ^ 2
  let C_μ : ℝ := M_r ^ 2 * C_conc1 / (n : ℝ)
  let C_conc2 : ℝ := 4 * ((1 + μBar) * M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 *
    (((1 - mdp.discount) * c_0 + L_lam * Real.sqrt C_conc1 / M_r) ^ 2 + (R_n / c_B + 1))
  let C_θ : ℝ := (n : ℝ) * C_conc2
  let K_q : ℝ := (n : ℝ) * (4 * ((1 + μBar) * M_π / (1 - mdp.discount)) ^ 2)
  have hRn_pos : 0 < R_n := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hlogn : 0 ≤ Real.log (((n : ℝ) + 2) / 2) := Real.log_nonneg (by linarith)
    dsimp only [R_n]; positivity
  have hCc1_pos : 0 < C_conc1 := by dsimp only [C_conc1]; positivity
  have hCμ_pos : 0 < C_μ := by dsimp only [C_μ]; positivity
  have hCc2_pos : 0 < C_conc2 := by dsimp only [C_conc2]; positivity
  have hCθ_pos : 0 < C_θ := by dsimp only [C_θ]; positivity
  have hKq_pos : 0 < K_q := by dsimp only [K_q]; positivity
  let L_θθ : ℝ := (1 + μBar) * L_θ
  let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
  have hLθθ_pos : 0 < L_θθ := by dsimp only [L_θθ]; positivity
  have hLθμ_pos : 0 < L_θμ := by dsimp only [L_θμ]; positivity
  let ε_θ_max : ℝ := C_θ + K_q * qErrMax ^ 2
  let G_θ_max : ℝ := M_θ + Real.sqrt ε_θ_max
  let A_pref : ℝ := (L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ) + 8 * (L_θθ + G_θ_max) +
    16 * L_θμ ^ 2 * c_μ
  have hApref_pos : 0 < A_pref := by dsimp only [A_pref]; positivity
  let C₁ : ℝ := 2 * A_pref *
    (2 * M_L / c_T + (n : ℝ) * μBar ^ 2 / (2 * c_μ * c_T) + C_θ / (8 * L_θμ ^ 2 * c_μ) +
      c_μ * C_μ) + 2 * C_θ + (Real.sqrt n * μBar / c_μ + Real.sqrt C_μ) ^ 2
  let C_q : ℝ := (2 * A_pref / (8 * L_θμ ^ 2 * c_μ) + 2) * K_q
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hCq_pos : 0 < C_q := by dsimp only [C_q]; positivity
  refine ⟨C₁, C_q, hC₁_pos, hCq_pos, fun κ Ω _ P_q _ evalQ hQacc ↦ ?_⟩
  rw [hasQEstimationAccuracy_def] at hQacc
  rcases hQacc with ⟨C_Q, hCQ_pos, hK_all⟩
  let C_log : ℝ := max 0 (Real.log ((n : ℝ) * (c_T + 2))) / Real.log 2 + 2
  let C_B' : ℝ := (c_B + 1 / Real.log 2) * C_log
  let C_H : ℝ := 1 / (1 - mdp.discount) + 2 / Real.log 2
  let C_K' : ℝ := 2 * (C_Q / c_0 ^ 2 + 1) / (Real.log 2) ^ 2
  let C_S : ℝ := (c_T + 1) * (C_B' * C_H + C_K')
  have hCS_pos : 0 < C_S := by dsimp only [C_S, C_B', C_H, C_K', C_log]; positivity
  refine ⟨C_S, hCS_pos, fun eps δ qErr θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ hq_nn hq_le hθ₀ hdecay ↦ ?_⟩
  intro T η_μ η_θ B H
  have hT_props := neg_log_delta0_le_const_mul hn hc_T heps₀ heps₁ hδ₀ hδ₁
  have hT1 : 1 ≤ T := hT_props.1
  have hT_pos : 0 < T := hT1
  let ε₀ : ℝ := c_0 * Real.sqrt eps
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  rcases hK_all ε₀ hε₀_pos with ⟨K_eval, hK1, hK_le, hae⟩
  have hsc := sample_count_le_const_mul hn mdp.discount_nonneg mdp.discount_lt_one hc_T hc_0 hc_B
    hCQ_pos heps₀ heps₁ hδ₀ hδ₁ rfl rfl hK_le
  have heb := estimatorEps_sample_bounds mdp (κ := κ) (qErr := qErr) hn hT_pos hL_pos hMr_pos
    hM_π_pos hμBar.le hc_0 hc_B hq_nn heps₀ heps₁ hδ₀ hδ₁
  obtain ⟨_, _, _, _, _, _, hB1, hH1, hδ₁_lt, _, hμ_le, _, hθ_le⟩ := heb
  let δ₁ : ℝ := δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1))
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hB_pos : 0 < B := hB1
  refine ⟨K_eval, hT1, hB1, hH1, hK1, hae, hsc.2, ?_⟩
  have hη_μ_pos : 0 < η_μ := by dsimp only [η_μ]; positivity
  let ε_μ : ℝ := C_μ * eps ^ 2
  let ε_θ : ℝ := C_θ * eps + (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr
  have hε_θ_eq : ε_θ = C_θ * eps + K_q * qErr ^ 2 := by
    dsimp only [ε_θ, K_q]; rw [estimatorEps3_def]; ring
  have hgap_bound :
      2 * ((L_θθ + (M_θ + Real.sqrt ε_θ)) ^ 2 / (L_θμ ^ 2 * η_μ) +
          8 * (L_θθ + (M_θ + Real.sqrt ε_θ)) + 16 * L_θμ ^ 2 * η_μ) *
        (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
          ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) +
        2 * ε_θ + (Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ) ^ 2 ≤
      C₁ * eps + C_q * qErr ^ 2 := by
    rw [hε_θ_eq]
    exact sample_complexity_gap_bound (n := n) (T := T) hLθθ_pos hLθμ_pos hML_pos hMθ_pos hμBar
      hc_μ hc_T hCμ_pos hCθ_pos hKq_pos heps₀ heps₁ hq_nn hq_le hT_pos (Nat.le_ceil _) rfl
  filter_upwards [hae] with ω hω
  let Good : GlobalParam Θ → (Fin B → Fin H → GlobalState S × GlobalAction A) → Prop :=
    fun θ batch ↦
      (∀ μ : EuclideanSpace ℝ (Fin n),
        ‖empiricalDualGrad prob mdp.discount batch -
          gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 ≤
          estimatorEpsMu M_r mdp.discount δ₁ n B H) ∧
      (∀ μNext ∈ dualBox n μBar,
        ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp
            (fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval)
            (fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval)
            batch -
          gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ‖ ^ 2 ≤
          estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₁ qErr B H)
  have hGood_step : ∀ θ ∈ ThetaSet,
      1 - (n : ℝ) * ((n : ℝ) + 2) * δ₁ ≤
        (Measure.pi fun _ : Fin B ↦
          (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
            (globalPolicy (evalParamPolicy π θ)) H).toMeasure).real
          { batch : Fin B → Fin H → GlobalState S × GlobalAction A | Good θ batch } :=
    fun θ hθ ↦ by
      have hconc := prop_estimators_uniform_dual mdp prob π κ sBar aBar (B := B) (H := H)
        (K_eval := K_eval) hn hB_pos hε₀_pos hδ₁_pos hδ₁_lt hq_nn hμBar.le hutil hpol hMr_pos hMr
        hθ (evalQ ω) hω (fun j ↦ (hdecay θ hθ j).1) (fun j ↦ (hdecay θ hθ j).2)
      exact hconc.trans (measureReal_mono fun batch hb ↦ ⟨hb.2.1, hb.2.2⟩)
  have hseq_prob := prob_alg1BatchSeqPMF_forall_good mdp prob π κ hclosed hconv μBar η_μ η_θ
    B H K_eval (evalQ ω) Good hGood_step T θ₀ hθ₀ μ₀
  have hδ_bound : 1 - δ ≤ 1 - (T : ℝ) * ((n : ℝ) * ((n : ℝ) + 2) * δ₁) := by
    have hmul : (T : ℝ) * ((n : ℝ) * ((n : ℝ) + 2) * δ₁) =
        ((T : ℝ) / ((T : ℝ) + 1)) * δ := by
      dsimp only [δ₁]
      have hden : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
      have hT1_ne : (T : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden, hT1_ne]
    have hfrac : (T : ℝ) / ((T : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : 0 < (T : ℝ) + 1)).mpr (le_add_of_nonneg_right zero_le_one)
    rw [hmul]
    exact sub_le_sub_left (mul_le_of_le_one_left hδ₀.le hfrac) 1
  refine (hδ_bound.trans hseq_prob).trans (measureReal_mono fun seq hseq ↦ ?_)
  rw [Set.mem_ofPred_eq] at hseq ⊢
  let θ_it : ℕ → GlobalParam Θ := fun t ↦
    (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval (evalQ ω) T θ₀ μ₀ seq t).1
  let μ_it : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval (evalQ ω) T θ₀ μ₀ seq t).2
  let g_μ : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if ht : t < T then empiricalDualGrad prob mdp.discount (seq ⟨t, ht⟩) else 0
  let g_θ : ℕ → GlobalParam Θ := fun t ↦
    if ht : t < T then
      empiricalPolicyGrad mdp π κ (θ_it t) (μ_it (t + 1)).ofLp
        (fun j ↦ evalQ ω j (θ_it t)
          (empiricalShadowReward j (prob.f j) mdp.discount (seq ⟨t, ht⟩)) K_eval)
        (fun j ↦ evalQ ω j (θ_it t)
          (empiricalShadowReward j (prob.g j) mdp.discount (seq ⟨t, ht⟩)) K_eval)
        (seq ⟨t, ht⟩)
    else 0
  have hθ₀' : θ_it 0 ∈ ThetaSet := by simpa [θ_it] using hθ₀
  have hμ_upd : ∀ t < T, μ_it (t + 1) = dualUpdateStep μBar η_μ (g_μ t) := fun t ht ↦ by
    dsimp only [μ_it, g_μ]
    rw [alg1Iterates_step_eq mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval (evalQ ω)
      T θ₀ μ₀ seq ht, alg1Step_def, dite_eq_left ht]
  have hθ_upd : ∀ t < T, θ_it (t + 1) = primalUpdateStep ThetaSet η_θ (θ_it t) (g_θ t) :=
    fun t ht ↦ by
      dsimp only [θ_it, μ_it, g_θ]
      rw [alg1Iterates_step_eq mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval (evalQ ω)
        T θ₀ μ₀ seq ht, alg1Step_def, dite_eq_left ht]
  have hμ_last : μ_it (T + 1) ∈ dualBox n μBar :=
    alg1Iterates_snd_last_mem mdp prob π κ ThetaSet hμBar.le η_μ η_θ B H K_eval (evalQ ω)
      hT1 θ₀ μ₀ seq
  have hε_μ' : ∀ t < T, ‖g_μ t - gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
      prob.lagrangian mdp (evalParamPolicy π (θ_it t)) μ''.ofLp) (μ_it t)‖ ^ 2 ≤ ε_μ :=
    fun t ht ↦ by
      have hgt := (hseq ⟨t, ht⟩).1 (μ_it t)
      have hrew : g_μ t = empiricalDualGrad prob mdp.discount (seq ⟨t, ht⟩) := dite_eq_left ht
      change ‖g_μ t - _‖ ^ 2 ≤ ε_μ
      rw [hrew]
      exact hgt.trans hμ_le
  have hε_θ' : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
      prob.lagrangian mdp (evalParamPolicy π θ'') (μ_it (t + 1)).ofLp) (θ_it t)‖ ^ 2 ≤ ε_θ :=
    fun t ht ↦ by
      have hμ_next : μ_it (t + 1) ∈ dualBox n μBar := by
        rw [hμ_upd t ht]; exact dualUpdateStep_mem hμBar.le η_μ _
      have hgt := (hseq ⟨t, ht⟩).2 (μ_it (t + 1)) hμ_next
      have hrew : g_θ t = empiricalPolicyGrad mdp π κ (θ_it t) (μ_it (t + 1)).ofLp
          (fun j ↦ evalQ ω j (θ_it t)
            (empiricalShadowReward j (prob.f j) mdp.discount (seq ⟨t, ht⟩)) K_eval)
          (fun j ↦ evalQ ω j (θ_it t)
            (empiricalShadowReward j (prob.g j) mdp.discount (seq ⟨t, ht⟩)) K_eval)
          (seq ⟨t, ht⟩) := dite_eq_left ht
      rw [hrew]
      exact hgt.trans hθ_le
  have hη_θ_eq : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 *
      η_μ) := alg1PrimalStep_def mdp.discount L_θ μBar M_r M_π η_μ
  obtain ⟨tStar, htStar_lt, htStar_θ, htStar_μ, hgap⟩ :=
    exists_time_stationarityGap_le_of_grad_bound mdp prob π hutil hpol hμBar hMr_pos
      (fun j lam hlam ↦ (hMr j lam hlam).2) hclosed hconv hη_μ_pos hη_θ_eq
      (fun θ' hθ' μ' hμ' ↦ (hMLθ θ' hθ' μ' hμ').1)
      (fun θ' hθ' μ' hμ' ↦ (hMLθ θ' hθ' μ' hμ').2)
      hT_pos hθ₀' hθ_upd hμ_upd hμ_last hε_μ' hε_θ'
  exact ⟨tStar, htStar_lt,
    (isEpsFOSP_iff _ _ _ _ _ _ _ _).mpr ⟨htStar_θ, htStar_μ, hgap.trans hgap_bound⟩⟩

/-- **Repaired Theorem 4.6 (Sample-based setting)**:
under Assumptions 4.1–4.3 and 4.5 together with explicit shadow-Q decay $c_0 \phi_0^\kappa$
($0 \le \phi_0 \le 1$), Algorithm 1 with $T = \lceil c_T \epsilon^{-3/2} \rceil$,
$\eta_\mu = c_\mu \epsilon^{-1/2}$,
$\eta_\theta = 1 / ((1 + \overline{\mu}) L_\theta + 4 L_{\theta\mu}^2 \eta_\mu)$,
$\epsilon_0 = c_0' \sqrt{\epsilon}$, $\delta_0 = \delta / (2n(T + 1))$,
$B = \lceil c_B (-\log \delta_0) \epsilon^{-2} \rceil$, and the repaired episode horizon
$H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$ finds a
$(C_1 \epsilon + C_2 \phi_0^{2\kappa})$-FOSP with probability at least $1 - \delta$ using
at most $C_S \epsilon^{-7/2} \log(2 / \epsilon) \log(2 / (\epsilon \delta))$ samples, where
$C_1, C_2 > 0$ are independent of $(\kappa, \epsilon, \delta)$ and $C_S > 0$ is independent of
$(\epsilon, \delta)$. -/
theorem thm_sample_complexity (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r c_μ c_T c_0 c_B c₀ φ₀ : ℝ}
    (hn : 0 < n) (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    (hc_μ : 0 < c_μ) (hc_T : 0 < c_T) (hc_0 : 0 < c_0) (hc_B : 0 < c_B)
    (hc₀ : 0 ≤ c₀) (hφ₀₀ : 0 ≤ φ₀) (hφ₀₁ : φ₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (κ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P_q : Measure Ω) [IsProbabilityMeasure P_q]
        (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
          SubState S (kHopNeighbors mdp.graph κ i) ×
            SubAction A (kHopNeighbors mdp.graph κ i) → ℝ),
        HasQEstimationAccuracy P_q mdp π κ sBar aBar ThetaSet evalQ →
        ∃ C_S : ℝ, 0 < C_S ∧
          ∀ (eps δ : ℝ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n)),
            0 < eps → eps ≤ 1 → 0 < δ → δ < 1 → θ₀ ∈ ThetaSet →
            (∀ θ' ∈ ThetaSet, ∀ j,
              HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.f j) (c₀ * φ₀ ^ κ) ∧
              HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.g j) (c₀ * φ₀ ^ κ)) →
            let T := Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))
            let η_μ := c_μ * eps ^ (-(1 / 2 : ℝ))
            let η_θ := alg1PrimalStep mdp.discount L_θ μBar M_r M_π η_μ
            let B := alg1BatchSize n T c_B eps δ
            let H := alg1EpisodeHorizon mdp.discount eps
            ∃ K_eval : ℕ, 1 ≤ T ∧ 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ K_eval ∧
              (∀ᵐ ω ∂P_q, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
                ‖evalQ ω i θ r K_eval - fun p ↦ truncatedLocalRewardQValue mdp
                  (evalParamPolicy π θ) i κ r sBar aBar p.1 p.2‖ ≤
                  ‖r‖ * (c_0 * Real.sqrt eps)) ∧
              (T : ℝ) * ((B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ)) ≤
                C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) ∧
              ∀ᵐ ω ∂P_q, 1 - δ ≤
                (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                  (evalQ ω) T θ₀).toMeasure.real
                  { seq | ∃ tStar < T,
                    let it := alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                      (evalQ ω) T θ₀ μ₀ seq tStar
                    let itNext := alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval
                      (evalQ ω) T θ₀ μ₀ seq (tStar + 1)
                    IsEpsFOSP mdp prob π ThetaSet μBar it.1 itNext.2
                      (C₁ * eps + C₂ * φ₀ ^ (2 * κ)) } := by
  obtain ⟨C₁, C_q, hC₁, hCq, hcore⟩ := thm_sample_complexity_core mdp prob π sBar aBar
    (qErrMax := c₀) hn hutil hpol hdual hMr_pos hMr hclosed hconv hc_μ hc_T hc_0 hc_B
  refine ⟨C₁, C_q * c₀ ^ 2 + 1, hC₁, by positivity,
    fun κ Ω _ P_q _ evalQ hQacc ↦ ?_⟩
  obtain ⟨C_S, hCS, hmain⟩ := hcore κ P_q evalQ hQacc
  refine ⟨C_S, hCS, fun eps δ θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ hθ₀ hdecay ↦ ?_⟩
  have hq_nn : 0 ≤ c₀ * φ₀ ^ κ := mul_nonneg hc₀ (pow_nonneg hφ₀₀ κ)
  have hq_le : c₀ * φ₀ ^ κ ≤ c₀ := mul_le_of_le_one_right hc₀ (pow_le_one₀ hφ₀₀ hφ₀₁)
  obtain ⟨K_eval, hT1, hB1, hH1, hK1, hae_q, hsc, hae⟩ :=
    hmain eps δ (c₀ * φ₀ ^ κ) θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ hq_nn hq_le hθ₀ hdecay
  refine ⟨K_eval, hT1, hB1, hH1, hK1, hae_q, hsc, ?_⟩
  filter_upwards [hae] with ω hω
  refine hω.trans (measureReal_mono ?_)
  rintro seq ⟨tStar, htStar, hfosp⟩
  rw [isEpsFOSP_iff] at hfosp
  refine ⟨tStar, htStar,
    (isEpsFOSP_iff _ _ _ _ _ _ _ _).mpr ⟨hfosp.1, hfosp.2.1, hfosp.2.2.trans ?_⟩⟩
  have hpow : (c₀ * φ₀ ^ κ) ^ 2 = c₀ ^ 2 * φ₀ ^ (2 * κ) := by
    rw [mul_pow, ← pow_mul, mul_comm κ 2]
  rw [hpow]
  have hle : C_q * (c₀ ^ 2 * φ₀ ^ (2 * κ)) ≤ (C_q * c₀ ^ 2 + 1) * φ₀ ^ (2 * κ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hφ₀₀ (2 * κ))
  linarith

/-- **Unconditional $0$-hop Theorem 4.6**: under Assumptions
3.2 (`HasTransitionDecay`), 3.3 at $\kappa = 0$ (`IsKHopParamPolicy mdp 0 π`), 4.1–4.3, and 4.5
(with no external `HasShadowQDecay` premise), Algorithm 1 reaches an
$(C_1 \epsilon + C_2 (2\gamma\chi M_r / (2 - \gamma\chi))^2)$-FOSP with probability at least
$1 - \delta$ using $\widetilde{\mathcal{O}}(\epsilon^{-3.5})$ samples. -/
theorem thm_sample_complexity_zero_hop (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {ω χ L_lam M_π L_θ μBar c_μ c_T c_0 c_B : ℝ}
    (hn : 0 < n) (hdec : HasTransitionDecay mdp ω χ) (hkhop : IsKHopParamPolicy mdp 0 π)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    {Ω : Type*} [MeasurableSpace Ω] (P_q : Measure Ω) [IsProbabilityMeasure P_q]
    (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph 0 i) ×
        SubAction A (kHopNeighbors mdp.graph 0 i) → ℝ)
    (hQacc : HasQEstimationAccuracy P_q mdp π 0 sBar aBar ThetaSet evalQ)
    (hc_μ : 0 < c_μ) (hc_T : 0 < c_T) (hc_0 : 0 < c_0) (hc_B : 0 < c_B) :
    ∃ M_r C₁ C₂ C_S : ℝ, 0 < M_r ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_S ∧
      ∀ (eps δ : ℝ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n)),
        0 < eps → eps ≤ 1 → 0 < δ → δ < 1 → θ₀ ∈ ThetaSet →
        let T := Nat.ceil (c_T * eps ^ (-(3 / 2 : ℝ)))
        let η_μ := c_μ * eps ^ (-(1 / 2 : ℝ))
        let η_θ := alg1PrimalStep mdp.discount L_θ μBar M_r M_π η_μ
        let B := alg1BatchSize n T c_B eps δ
        let H := alg1EpisodeHorizon mdp.discount eps
        ∃ K_eval : ℕ, 1 ≤ T ∧ 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ K_eval ∧
          (∀ᵐ ω₀ ∂P_q, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
            ‖evalQ ω₀ i θ r K_eval - fun p ↦ truncatedLocalRewardQValue mdp
              (evalParamPolicy π θ) i 0 r sBar aBar p.1 p.2‖ ≤
              ‖r‖ * (c_0 * Real.sqrt eps)) ∧
          (T : ℝ) * ((B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ)) ≤
            C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) ∧
          ∀ᵐ ω₀ ∂P_q, 1 - δ ≤
            (alg1BatchSeqPMF mdp prob π 0 ThetaSet μBar η_μ η_θ B H K_eval
              (evalQ ω₀) T θ₀).toMeasure.real
              { seq | ∃ tStar < T,
                let it := alg1Iterates mdp prob π 0 ThetaSet μBar η_μ η_θ B H K_eval
                  (evalQ ω₀) T θ₀ μ₀ seq tStar
                let itNext := alg1Iterates mdp prob π 0 ThetaSet μBar η_μ η_θ B H K_eval
                  (evalQ ω₀) T θ₀ μ₀ seq (tStar + 1)
                IsEpsFOSP mdp prob π ThetaSet μBar it.1 itNext.2
                  (C₁ * eps + C₂ * (2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)) ^ 2) } :=
  by
  obtain ⟨M_r, hMr_pos, hMr⟩ := lemma_properties_shadowReward_bound mdp prob hutil
  let q0 : ℝ := 2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)
  have hdec' := (hasTransitionDecay_def mdp ω χ).mp hdec
  have hχ : 0 ≤ χ := hdec'.2.1
  have hden : 0 < 2 - mdp.discount * χ := sub_pos.mpr hdec'.2.2.1
  have hγ : 0 ≤ mdp.discount := mdp.discount_nonneg
  have hq0_nn : 0 ≤ q0 := by dsimp only [q0]; positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hcore⟩ := thm_sample_complexity_core mdp prob π sBar aBar
    (qErrMax := q0) hn hutil hpol hdual hMr_pos hMr hclosed hconv hc_μ hc_T hc_0 hc_B
  obtain ⟨C_S, hCS, hmain⟩ := hcore 0 P_q evalQ hQacc
  refine ⟨M_r, C₁, C₂, C_S, hMr_pos, hC₁, hC₂, hCS, fun eps δ θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ hθ₀ ↦ ?_⟩
  have hdec0 : ∀ θ' ∈ ThetaSet, ∀ j,
      HasShadowQDecay mdp 0 (evalParamPolicy π θ') j (prob.f j) q0 ∧
      HasShadowQDecay mdp 0 (evalParamPolicy π θ') j (prob.g j) q0 := fun θ' _ j ↦ by
    have hloc := localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ') j
    have hf : ∀ p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ') p| ≤ M_r := fun p ↦ by
      rw [shadowReward_def]; exact (abs_apply_le_localOccL2Norm _ p).trans (hMr j _ hloc).1
    have hg : ∀ p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ') p| ≤ M_r := fun p ↦ by
      rw [shadowReward_def]; exact (abs_apply_le_localOccL2Norm _ p).trans (hMr j _ hloc).2
    have hpi0 := (isKHopParamPolicy_def mdp 0 π).mp hkhop θ'
    exact ⟨hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hpi0 j (prob.f j) hf,
      hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hpi0 j (prob.g j) hg⟩
  exact hmain eps δ q0 θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ hq0_nn le_rfl hθ₀ hdec0

end Theorem4_6

attribute [nolint defsWithUnderscore] alg1PrimalStep alg1BatchSize alg1EpisodeHorizon

end Papers.arxiv_2305_17568
