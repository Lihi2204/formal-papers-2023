module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.BootstrapInner

/-!
# Conditional Asymptotic Normality of the Smoothed Bootstrap SLSE

This module formalizes Theorem 2 (`\label{th:bootstrap_SLSE}`, `SLSE.tex` Section 3, lines
354--361, and Section `\ref{section:appendix}`, lines 753--876) of Groeneboom and Jongbloed
(`arXiv:2303.17988v1`).

## Main declarations

- `tendstoInDistribution_bootstrap_slse_ae`: Theorem 2, proving that almost surely along sequences
  $(X_1, Y_1), (X_2, Y_2), \dots$, conditionally on $(X_1, Y_1), \dots, (X_n, Y_n)$ under the
  smoothed residual bootstrap resampling law `ProbabilityTheory.bootstrapSampleLaw`,
  $$n^{2/5}\bigl(\tilde{f}_{n, h_n}^*(t) - \tilde{f}_{n, h_{0,n}}(t)\bigr)
  \xrightarrow{\mathcal{D}} \mathcal{N}(\beta, \sigma^2),$$
  where $\beta = \frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$ and
  $\sigma^2 = \frac{\sigma_0^2}{c g(t)} \int K(u)^2\,\mathrm{d}u$.
- `Papers.arxiv_2303_17988.tendstoInDistribution_bootstrapSLSELaw_ae`: equivalent formulation
  expressed directly in terms of the pushforward bootstrap measure `bootstrapSLSELaw`.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_boot}`, Theorem `\ref{th:bootstrap_SLSE}` (lines 354--361) and
  Appendix `\ref{section:appendix}`, Proof of Theorem `\ref{th:bootstrap_SLSE}` (lines 753--876):
  `tendstoInDistribution_bootstrap_slse_ae`, `tendstoInDistribution_bootstrapSLSELaw_ae`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Filter NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section BootstrapCLT

private lemma tendsto_eta_boot_div_h_zero
    {L_f0 g_min C_r c : ℝ} (hLf0 : 0 ≤ L_f0) (hg_min : 0 < g_min) (hCr_pos : 0 < C_r)
    (hc : 0 < c) {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) :
    Tendsto
      (fun n : ℕ ↦
        ((2 * L_f0) *
            ((((Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) +
              2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            √(Real.log (n : ℝ))) / h n)
      atTop (𝓝 0) := by
  let L_iso : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  let δ_iso : ℕ → ℝ := fun n ↦
    √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
  let η_boot : ℕ → ℝ := fun n ↦
    (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
      δ_iso n
  change Tendsto (fun n : ℕ ↦ η_boot n / h n) atTop (𝓝 0)
  have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 15 : ℝ)) (b := (1 : ℝ))
    (by norm_num) zero_le_one).const_mul (((2 * L_f0) * (5 / g_min) + 2 * √6 * C_r) /
      ((1 / 2 : ℝ) * c))
  rw [mul_zero] at hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
  · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast h1n
      linarith)
    dsimp only [η_boot, δ_iso]; positivity
  · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (4 : ℕ)] with n hn hhb hn4
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
          have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
          rw [mul_inv_cancel₀ hpos.ne'] at hmul
          linarith
        calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
          _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
          _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_nonneg _) zero_le_two
          _ = 4 := by norm_num
      have h4_le : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp1.trans h4_le)
    have hlog_sub_le : √(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      calc √(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ))
          ≤ √(Real.log ((n : ℝ) + 1)) * √(Real.log ((n : ℝ) + 1)) := by gcongr
        _ = Real.log ((n : ℝ) + 1) := Real.mul_self_sqrt hlog1_nn
        _ ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hL_le : (((L_iso n + 1 : ℕ) : ℝ)) / (n : ℝ) ≤ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hceil : (L_iso n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hpow : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      push_cast
      calc ((L_iso n : ℝ) + 1) / (n : ℝ)
          ≤ (3 * (n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ) := by gcongr; linarith
        _ = 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← hpow]; ring
    have hks_le : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hη_le : η_boot n ≤
        ((2 * L_f0) * (5 / g_min) + 2 * √6 * C_r) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
          Real.log (n : ℝ) := by
      dsimp only [η_boot, δ_iso]
      have h1 : (2 * L_f0) *
          ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) ≤
          (2 * L_f0) * (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have hin : (((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min ≤
            (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [mul_comm (5 / g_min), ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hg_min.le
        calc (2 * L_f0) *
                ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min)
            ≤ (2 * L_f0) * ((5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by gcongr
          _ ≤ (2 * L_f0) * ((5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * Real.log (n : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlog_ge1
          _ = (2 * L_f0) * (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
      have h2 : √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
          √(Real.log (n : ℝ)) ≤
          2 * √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
        calc √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
                √(Real.log (n : ℝ))
            = √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
                (√(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ))) := by ring
          _ ≤ √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
          _ = 2 * √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
      linarith
    have hpow_div : (n : ℝ) ^ (-(1 / 3 : ℝ)) / (n : ℝ) ^ (-(1 / 5 : ℝ)) =
        (n : ℝ) ^ (-(2 / 15 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
    calc η_boot n / h n
        ≤ η_boot n / ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr; exact hhb.1
      _ ≤ (((2 * L_f0) * (5 / g_min) + 2 * √6 * C_r) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            Real.log (n : ℝ)) / ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr
      _ = (((2 * L_f0) * (5 / g_min) + 2 * √6 * C_r) / ((1 / 2 : ℝ) * c)) *
            ((n : ℝ) ^ (-(1 / 3 : ℝ)) / (n : ℝ) ^ (-(1 / 5 : ℝ))) * Real.log (n : ℝ) := by ring
      _ = (((2 * L_f0) * (5 / g_min) + 2 * √6 * C_r) / ((1 / 2 : ℝ) * c)) *
            ((n : ℝ) ^ (-(2 / 15 : ℝ)) * (Real.log (n : ℝ)) ^ (1 : ℝ)) := by
          rw [hpow_div, Real.rpow_one]; ring

private lemma eventually_boot_window_bounds
    {t c g_min g_max a' b' a1 b1 m_slope0 L_f0 C_r C_K : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (ha'0_gt : 0 < a') (ha1t : a1 < t) (htb1 : t < b1) (hb'1_lt : b' < 1)
    (hm_slope0 : 0 < m_slope0) (hLf0 : 0 ≤ L_f0) (hCr_pos : 0 < C_r)
    {h h₀ : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_half_ev : ∀ᶠ n : ℕ in atTop, h n ≤ 1 / 2)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n)
    (hh₀_half_ev : ∀ᶠ n : ℕ in atTop, h₀ n ≤ 1 / 2)
    (hh₀_zero : Tendsto h₀ atTop (𝓝 0))
    (hdom_ev : ∀ᶠ n : ℕ in atTop,
      (g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1))))) ≤
        (g_min * (min (t - a1) (b1 - t) / 4) / 2) *
          ((m_slope0 / 2) * (min (t - a1) (b1 - t) / 4)))
    (hη_over_h_zero : Tendsto
      (fun n : ℕ ↦
        ((2 * L_f0) *
            ((((Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) +
              2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            √(Real.log (n : ℝ))) / h n)
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      0 < h n ∧ h n ≤ 1 / 2 ∧
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      0 < h₀ n ∧ h₀ n ≤ 1 / 2 ∧ h₀ n ≤ a' / 2 ∧ b' ≤ 1 - h₀ n ∧
      0 < t - 3 * h n ∧ t + 2 * h n < 1 ∧
      a1 < t - 2 * h n ∧ t + 2 * h n < b1 ∧
      2 * ((2 * L_f0) *
          ((((Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) +
            2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
          √(Real.log (n : ℝ))) < (m_slope0 / 2) * h n ∧
      ((Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) +
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) <
        g_min * min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) ∧
      0 < g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) ∧
      (g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1))))) ≤
        (g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
          2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          ((m_slope0 / 2) * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2)) ∧
      (n : ℝ) * (g_max * ((4 * h n) / (Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ)) : ℝ)) +
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) ≤
        (Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ)) : ℝ) := by
  let L_iso : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  let δ_iso : ℕ → ℝ := fun n ↦
    √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
  let η_boot : ℕ → ℝ := fun n ↦
    (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
      δ_iso n
  let K_blk : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let M_max : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let m_win : ℝ := min (t - a1) (b1 - t)
  have hm_win_pos : 0 < m_win := lt_min (sub_pos.mpr ha1t) (sub_pos.mpr htb1)
  let c_dom : ℝ := (g_min * (m_win / 4) / 2) * ((m_slope0 / 2) * (m_win / 4))
  have hc_dom_def : c_dom = (g_min * (m_win / 4) / 2) * ((m_slope0 / 2) * (m_win / 4)) := rfl
  have hc_dom_pos : 0 < c_dom := by positivity
  have hrad_h : 0 < min (min t (1 - t)) (m_win / 2) / 4 := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    positivity
  have hrad_h₀ : 0 < min (a' / 2) (1 - b') := lt_min (half_pos ha'0_gt) (sub_pos.mpr hb'1_lt)
  have hiso_margin_zero : Tendsto (fun n : ℕ ↦
      ((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul 3
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with _ _; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
      have hceil : (L_iso n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hpow : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      push_cast
      have hL_le : ((L_iso n : ℝ) + 1) / (n : ℝ) ≤ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        calc ((L_iso n : ℝ) + 1) / (n : ℝ)
            ≤ (3 * (n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ) := by gcongr; linarith
          _ = 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← hpow]; ring
      linarith
  have hks_zero : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp
      tendsto_natCast_atTop_atTop).const_mul 2
  filter_upwards [eventually_ge_atTop (8 : ℕ), hh_pos, hh_half_ev, hh_bounds,
    hh₀_pos, hh₀_half_ev, hdom_ev,
    Metric.tendsto_nhds.mp hh_zero _ hrad_h,
    Metric.tendsto_nhds.mp hh₀_zero _ hrad_h₀,
    (tendsto_order.mp hη_over_h_zero).2 ((m_slope0 / 2) / 4) (by positivity),
    (tendsto_order.mp hiso_margin_zero).2 (g_min * (m_win / 2)) (by positivity),
    (tendsto_order.mp hks_zero).2 (g_min * (m_win / 4) / 2) (by positivity)] with
    n hn8 hhn hhhalf hhbd hh₀n hh₀half hdom hsm_h hsm_h₀ hrat_lt hiso_lt hks_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh_lt : h n < min (min t (1 - t)) (m_win / 2) / 4 := by
    simpa [Real.dist_eq, abs_of_pos hhn] using hsm_h
  have hh₀_lt : h₀ n < min (a' / 2) (1 - b') := by
    simpa [Real.dist_eq, abs_of_pos hh₀n] using hsm_h₀
  have h4h_le : 4 * h n ≤ m_win / 2 := by
    have := lt_of_lt_of_le hh_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    linarith
  have hmin_ge : m_win / 2 ≤ min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) := by
    refine le_min ?_ ?_
    · have : m_win ≤ t - a1 := min_le_left _ _; linarith
    · have : m_win ≤ b1 - t := min_le_right _ _; linarith
  have hK_ge : (n : ℝ) ^ (2 / 15 : ℝ) ≤ (K_blk n : ℝ) := Nat.le_ceil _
  have hq_le : (4 * h n) / (K_blk n : ℝ) ≤ 8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc (4 * h n) / (K_blk n : ℝ)
        ≤ 4 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) / (n : ℝ) ^ (2 / 15 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith [hhbd.2]) (by positivity) hK_ge
      _ = 8 * c * ((n : ℝ) ^ (-(1 / 5 : ℝ)) * ((n : ℝ) ^ (2 / 15 : ℝ))⁻¹) := by ring
      _ = 8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
  have hks_le13 : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hm_le : (n : ℝ) * (g_max * ((4 * h n) / (K_blk n : ℝ)) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) ≤
      (M_max n : ℝ) := by
    have h1 : g_max * ((4 * h n) / (K_blk n : ℝ)) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤
        4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc g_max * ((4 * h n) / (K_blk n : ℝ)) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))
          ≤ g_max * (8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ))) + 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hq_le hg_max.le)
              (mul_le_mul_of_nonneg_left hks_le13 zero_le_two)
        _ ≤ 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
            have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hn_pos.le _
            linarith [hrpow_nn, show 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ)) =
              g_max * (8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ))) + 4 * (n : ℝ) ^ (-(1 / 3 : ℝ)) by ring]
    have h2 : (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    refine le_trans ?_ (Nat.le_ceil _)
    calc (n : ℝ) * (g_max * ((4 * h n) / (K_blk n : ℝ)) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)))
        ≤ (n : ℝ) * (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← h2]; ring
  have hden_pos : g_min * (m_win / 4) / 2 ≤
      g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) := by
    have h1 : g_min * (m_win / 4) ≤
        g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmin_ge]) hg_min.le
    linarith only [h1, hks_lt]
  have hcdom_le : c_dom ≤
      (g_min * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2) -
        2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
        ((m_slope0 / 2) * (min ((t - 2 * h n) - a1) (b1 - (t + 2 * h n)) / 2)) := by
    rw [hc_dom_def]
    have hnonneg1 : 0 ≤ g_min * (m_win / 4) / 2 :=
      div_nonneg (mul_nonneg hg_min.le (div_nonneg hm_win_pos.le (by norm_num))) (by norm_num)
    have hnonneg2 : 0 ≤ (m_slope0 / 2) * (m_win / 4) :=
      mul_nonneg (div_nonneg hm_slope0.le (by norm_num)) (div_nonneg hm_win_pos.le (by norm_num))
    refine mul_le_mul hden_pos ?_ hnonneg2 (hnonneg1.trans hden_pos)
    exact mul_le_mul_of_nonneg_left (by linarith only [hmin_ge])
      (div_nonneg hm_slope0.le (by norm_num))
  have ht_lo_pos : 0 < t - 3 * h n := by
    have h1 := lt_of_lt_of_le hh_lt
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num))
    linarith only [h1, hhn]
  have ht_hi_lt : t + 2 * h n < 1 := by
    have h1 := lt_of_lt_of_le hh_lt
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
    linarith only [h1, hhn]
  have ha1_lt : a1 < t - 2 * h n := by
    have hta1 : m_win ≤ t - a1 := min_le_left _ _
    linarith only [hta1, h4h_le, hhn]
  have hb1_gt : t + 2 * h n < b1 := by
    have hb1t : m_win ≤ b1 - t := min_le_right _ _
    linarith only [hb1t, h4h_le, hhn]
  have h2η : 2 * η_boot n < (m_slope0 / 2) * h n := by
    rw [div_lt_iff₀ hhn] at hrat_lt
    have h4 : 4 * η_boot n < (m_slope0 / 2) * h n := by
      linarith only [hrat_lt, show (m_slope0 / 2) / 4 * h n * 4 = (m_slope0 / 2) * h n by ring]
    have hη_nn : 0 ≤ η_boot n := by
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [hn1])
      dsimp only [η_boot, δ_iso]; positivity
    linarith only [h4, hη_nn]
  have hcdom_pos1 : 0 < g_min * (m_win / 4) / 2 :=
    div_pos (mul_pos hg_min (div_pos hm_win_pos (by norm_num))) (by norm_num)
  refine ⟨hhn, hhhalf, hhbd.1, hhbd.2, hh₀n, hh₀half,
    (lt_of_lt_of_le hh₀_lt (min_le_left _ _)).le,
    by linarith only [lt_of_lt_of_le hh₀_lt (min_le_right (a' / 2) (1 - b'))],
    ht_lo_pos, ht_hi_lt, ha1_lt, hb1_gt, h2η,
    hiso_lt.trans_le (mul_le_mul_of_nonneg_left hmin_ge hg_min.le),
    lt_of_lt_of_le hcdom_pos1 hden_pos, hdom.trans hcdom_le, hm_le⟩

/-- **Theorem 2** (`\label{th:bootstrap_SLSE}`, `SLSE.tex` lines 354--361, and Appendix lines
753--876): under the conditions of Theorem 1 with bandwidths $h_n \sim c n^{-1/5}$ ($c > 0$) and
$h_{0,n} \sim c_0 n^{-1/9}$ ($c_0 > 0$), almost surely along sample sequences
$(X_1, Y_1), (X_2, Y_2), \dots$, conditionally on $(X_1, Y_1), \dots, (X_n, Y_n)$ under the
smoothed residual bootstrap resampling law `ProbabilityTheory.bootstrapSampleLaw`,
$$n^{2/5}\bigl(\tilde{f}_{n, h_n}^*(t) - \tilde{f}_{n, h_{0,n}}(t)\bigr)
\xrightarrow{\mathcal{D}} \mathcal{N}(\beta, \sigma^2),$$
where $\beta = \frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$ and
$\sigma^2 = \frac{\sigma_0^2}{c g(t)} \int K(u)^2\,\mathrm{d}u$. -/
theorem tendstoInDistribution_bootstrap_slse_ae {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} {σ₀sq : ℝ} (hcσ : 0 < cσ) (hσ₀ : 0 < σ₀sq)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    (_hg_deriv_cont : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1))
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ₀sq)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    (hf₀'_pos : 0 < f₀' t)
    (_hf₀''_ne : f₀'' t ≠ 0)
    {h h₀ : ℕ → ℝ} (hh_pos_all : ∀ n, 0 < h n) (hh₀_pos_all : ∀ n, 0 < h₀ n)
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal (asympBias K (f₀'' t) c)
        ⟨asympVar K σ₀sq (g t) c,
          (mul_pos (div_pos hσ₀ (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
            hK.integral_sq_pos).le⟩) P') :
    ∀ᵐ ω ∂P,
      TendstoInDistribution
        (fun (m : ℕ) (eStar : Fin (m + 1) → ℝ) ↦
          let n := m + 1
          let x : Fin n → ℝ := fun j ↦ X j.val ω
          let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
          let f₀Hat := slse K (h₀ n) (h₀ n) x y
          (n : ℝ) ^ (2 / 5 : ℝ) *
            (slse K (h n) (h₀ n) x (fun j ↦ f₀Hat (x j) + eStar j) t - f₀Hat t))
        atTop Z
        (fun m : ℕ ↦
          let n := m + 1
          let x : Fin n → ℝ := fun j ↦ X j.val ω
          let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
          bootstrapSampleLaw (Fin n) (centeredResidual K (h₀ n) x y))
        P' := by
  have hcσ_pos : (0 : ℝ) < cσ := mod_cast hcσ
  have hM_g'_nn : 0 ≤ M_g' :=
    le_trans (abs_nonneg _) (hg_deriv_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨B_ψ, L_ψ_coef, _, hB_pos, hL_nn, _, _, hψ_bd, hψ_lip⟩ :=
    psi_props_of_density hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
  obtain ⟨g_min, g_max, hg_min, hg_max, hg_bounds, hG_diff, hG_slope, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_deriv
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (deriv K 0)) (hM₁ 0)
  let C_K : ℝ := 1 + 2 * M₀ + M₁
  have hCK_pos : 0 < C_K := by dsimp [C_K]; linarith
  obtain ⟨u_fmax, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    (continuous_abs.comp_continuousOn hf₀_cont)
  let M_f₀ : ℝ := |f₀ u_fmax|
  have hMf₀_nn : 0 ≤ M_f₀ := abs_nonneg _
  obtain ⟨r_U, hr_U, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
  have hf₀'_cont : ContinuousAt f₀' t :=
    (hf₀' t (mem_of_mem_nhds hU)).continuousAt
  obtain ⟨r_f', hr_f', hr_f'_ball⟩ :=
    Metric.continuousAt_iff.mp hf₀'_cont (f₀' t / 2) (half_pos hf₀'_pos)
  let δ₀ : ℝ := min (min t (1 - t)) (min r_U r_f') / 2
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    have h2 : 0 < min r_U r_f' := lt_min hr_U hr_f'
    positivity
  let a' : ℝ := t - δ₀
  let b' : ℝ := t + δ₀
  have ha'0_gt : 0 < a' := by
    have : δ₀ < t := by
      have h1 : min (min t (1 - t)) (min r_U r_f') ≤ t :=
        (min_le_left _ _).trans (min_le_left _ _)
      dsimp [δ₀]; linarith [h1, ht.1]
    dsimp [a']; linarith
  have hb'1_lt : b' < 1 := by
    have : δ₀ < 1 - t := by
      have h1 : min (min t (1 - t)) (min r_U r_f') ≤ 1 - t :=
        (min_le_left _ _).trans (min_le_right _ _)
      dsimp [δ₀]; linarith [h1, sub_pos.mpr ht.2]
    dsimp [b']; linarith
  have hab_sub_U : Set.Icc a' b' ⊆ U := fun x hx ↦ hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : δ₀ < r_U := by
      have h2 : min (min t (1 - t)) (min r_U r_f') ≤ r_U :=
        (min_le_right _ _).trans (min_le_left _ _)
      dsimp [δ₀]; linarith
    dsimp [a', b'] at hx; constructor <;> linarith [hx.1, hx.2]
  have hf'_bounds : ∀ x ∈ Set.Icc a' b', f₀' t / 2 ≤ f₀' x ∧ f₀' x ≤ 3 * f₀' t / 2 := by
    intro x hx
    have hdist : dist x t < r_f' := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ₀ < r_f' := by
        have h2 : min (min t (1 - t)) (min r_U r_f') ≤ r_f' :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp [δ₀]; linarith
      dsimp [a', b'] at hx; constructor <;> linarith [hx.1, hx.2]
    have hd := hr_f'_ball hdist
    rw [Real.dist_eq, abs_lt] at hd
    constructor <;> linarith [hd.1, hd.2]
  let m_slope0 : ℝ := f₀' t / 2
  let L_f0 : ℝ := 3 * f₀' t / 2
  have hm_slope0 : 0 < m_slope0 := half_pos hf₀'_pos
  have hLf0 : 0 ≤ L_f0 := by dsimp [L_f0]; linarith
  let a0 : ℝ := (a' + t) / 2
  let a1 : ℝ := (a0 + t) / 2
  let b1 : ℝ := (t + (t + b') / 2) / 2
  let b0 : ℝ := (t + b') / 2
  have ha'a0 : a' < a0 := by dsimp [a0]; linarith
  have ha0a1 : a0 < a1 := by dsimp [a1, a0]; linarith
  have ha1t : a1 < t := by dsimp [a1, a0]; linarith
  have htb1 : t < b1 := by dsimp [b1, b0]; linarith
  have hb1b0 : b1 < b0 := by dsimp [b1, b0]; linarith
  have hb0b' : b0 < b' := by dsimp [b0]; linarith
  have ha1b1 : a1 < b1 := ha1t.trans htb1
  have hslope_ae := eventually_slse_pilot_slope_and_lip hK hcσ hX_meas hε_meas hX_indep
    hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono ha'0_gt.le ha'a0 ha0a1 ha1b1
    hb1b0 hb0b' hb'1_lt.le hm_slope0 hLf0 hc₀
    (fun x hx ↦ hf₀ x (hab_sub_U hx))
    (fun x hx ↦ (hf₀' x (hab_sub_U hx)).continuousAt.continuousWithinAt)
    hf'_bounds hh₀_asymp
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) (hh_bounds.mono fun _ h ↦ h.2)
  have hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n := by
    filter_upwards [hh₀_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh₀_ub : ∀ᶠ n : ℕ in atTop, h₀ n ≤ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
    filter_upwards [hh₀_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by positivity
    rw [div_lt_iff₀ hden] at hn; linarith
  have hh₀_zero : Tendsto h₀ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh₀_pos.mono fun _ h ↦ h.le) hh₀_ub
  have hderiv2_ae := tendsto_uniform_slseDeriv2_ae hK hcσ hX_meas hε_meas hX_indep hε_indep
    hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono ht hc₀ hU hf₀ hf₀' hf₀'' hh_pos hh_zero
    hh₀_asymp
  have hvar_ae := tendsto_slseResidualVar_ae hK hcσ hX_meas hε_meas hX_indep hε_indep
    hε_ident hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_cont hc₀ hh₀_asymp
  have hpsi2_ae := tendsto_ae_inv_mul_sum_psi_sq hK hX_meas hX_indep hg_cont hg_pos hX_map
    ht hc hh_asymp
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (9 / 20 : ℝ)) (by norm_num) (by norm_num)
  have hmax_ε_ae := eventually_max_abs_subgaussian_le_ae hε_sub hcσ
  have hatom : ∀ i, NullSingletonClass (P.map (X i)) := fun i ↦ by
    rw [hX_map i]; infer_instance
  have hinj_ae :=
    ae_injective_of_nullSingletonClass hX_meas (fun i j hij ↦ hX_indep.indepFun hij) hatom
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  let C_ε : ℝ := √(6 * (cσ : ℝ))
  have hCε_nn : 0 ≤ C_ε := Real.sqrt_nonneg _
  let C_r : ℝ := 2 * (1 + C_K) * (M_f₀ + C_ε + 1)
  have hCr_pos : 0 < C_r := by dsimp [C_r]; positivity
  have hh_half_ev : ∀ᶠ n : ℕ in atTop, h n ≤ 1 / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero (1 / 2) (by norm_num), hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using (le_of_lt hn)
  have hh₀_half_ev : ∀ᶠ n : ℕ in atTop, h₀ n ≤ 1 / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hh₀_zero (1 / 2) (by norm_num), hh₀_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using (le_of_lt hn)
  have hsmall_t_ev : ∀ᶠ n : ℕ in atTop, h n < min t (1 - t) := by
    have hmar : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    filter_upwards [Metric.tendsto_nhds.mp hh_zero _ hmar, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  let m_win : ℝ := min (t - a1) (b1 - t)
  have hm_win_pos : 0 < m_win := lt_min (sub_pos.mpr ha1t) (sub_pos.mpr htb1)
  let c_dom : ℝ := (g_min * (m_win / 4) / 2) * ((m_slope0 / 2) * (m_win / 4))
  have hc_dom_def : c_dom = (g_min * (m_win / 4) / 2) * ((m_slope0 / 2) * (m_win / 4)) := rfl
  have hc_dom_pos : 0 < c_dom := by positivity
  have hdom_ev : ∀ᶠ n : ℕ in atTop,
      (g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1))))) ≤
        c_dom := by
    let C_lhs : ℝ := 2 * (2 * c₀ * g_max + 2) * (2 * C_K * C_r)
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 9 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_lhs
    rw [mul_zero] at hrate
    filter_upwards [hh₀_pos, hh₀_ub, eventually_ge_atTop (3 : ℕ),
      (tendsto_order.mp hrate).2 c_dom hc_dom_pos] with n hh₀n hh₀ub hn3 hrlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog1_le_2log : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = (2 : ℕ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 2
        _ = 2 * Real.log (n : ℝ) := by norm_num
    have hsqrt_le : √(Real.log ((n : ℝ) + 1)) ≤ 2 * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      calc √(Real.log ((n : ℝ) + 1)) ≤ √(2 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hlog1_le_2log
        _ = √2 * √(Real.log (n : ℝ)) := Real.sqrt_mul zero_le_two _
        _ = √2 * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (Real.log (n : ℝ))]
        _ ≤ 2 * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt2 (Real.rpow_nonneg hlog_nn _)
    have hks_le : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h1 : g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤
        (2 * c₀ * g_max + 2) * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
      calc g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))
          ≤ g_max * (2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))) + 2 * (n : ℝ) ^ (-(1 / 9 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hh₀ub hg_max.le)
              (mul_le_mul_of_nonneg_left hks_le zero_le_two)
        _ = (2 * c₀ * g_max + 2) * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by ring
    have h2 : 2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1)))) ≤
        2 * (2 * C_K * C_r) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      calc 2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1))))
          ≤ 2 * (C_K * (C_r * (2 * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)))) := by gcongr
        _ = 2 * (2 * C_K * C_r) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by ring
    refine le_trans ?_ hrlt.le
    calc (g_max * h₀ n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
          (2 * (C_K * (C_r * √(Real.log ((n : ℝ) + 1)))))
        ≤ ((2 * c₀ * g_max + 2) * (n : ℝ) ^ (-(1 / 9 : ℝ))) *
            (2 * (2 * C_K * C_r) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
      _ = C_lhs * ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
          dsimp only [C_lhs]; ring
  have hη_over_h_zero :=
    tendsto_eta_boot_div_h_zero hLf0 hg_min hCr_pos hc hh_pos hh_bounds
  have hwin_boot_ev := eventually_boot_window_bounds ht hc hg_min hg_max ha'0_gt ha1t htb1
    hb'1_lt hm_slope0 hLf0 hCr_pos hh_pos hh_half_ev hh_bounds hh_zero hh₀_pos
    hh₀_half_ev hh₀_zero hdom_ev hη_over_h_zero
  filter_upwards [hall_Icc, hinj_ae, hKS_ae, hmax_ε_ae, hslope_ae, hderiv2_ae, hvar_ae,
    hpsi2_ae] with ω hIccω hinjω hKSω hmaxεω hslopeω hderiv2ω hvarω hpsi2ω
  rw [hε_var, hε_mean, sq, zero_mul, sub_zero] at hvarω
  let x : (n : ℕ) → Fin n → ℝ := fun n j ↦ X j.val ω
  let y : (n : ℕ) → Fin n → ℝ := fun n j ↦ f₀ (X j.val ω) + ε j.val ω
  let f₀Hat : (n : ℕ) → ℝ → ℝ := fun n u ↦ slse K (h₀ n) (h₀ n) (x n) (y n) u
  let r : (n : ℕ) → Fin n → ℝ := fun n j ↦ centeredResidual K (h₀ n) (x n) (y n) j
  let M_r : ℕ → ℝ := fun n ↦ C_r * √(Real.log ((n : ℝ) + 1))
  have hy_bd_ev : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |y n j| ≤ (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hmaxεω] with n hn3 hmax_n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog1_ge1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
          have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
          rw [mul_inv_cancel₀ hpos.ne'] at hmul
          linarith
        calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
          _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
          _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_nonneg _) zero_le_two
          _ = 4 := by norm_num
      have h4_le : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp1.trans h4_le)
    have hsqrt_ge1 : (1 : ℝ) ≤ √(Real.log ((n : ℝ) + 1)) := by
      have hsq := Real.sqrt_le_sqrt hlog1_ge1
      rwa [Real.sqrt_one] at hsq
    have hlog_le : √(Real.log (n : ℝ)) ≤ √(Real.log ((n : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hn_pos (by linarith))
    intro j
    have hf_le : |f₀ (X j.val ω)| ≤ M_f₀ := hf_max (hIccω j.val)
    have hε_le : |ε j.val ω| ≤ C_ε * √(Real.log ((n : ℝ) + 1)) := by
      dsimp only [C_ε]
      exact (hmax_n j).trans (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _))
    dsimp only [y]
    calc |f₀ (X j.val ω) + ε j.val ω| ≤ |f₀ (X j.val ω)| + |ε j.val ω| := abs_add_le _ _
      _ ≤ M_f₀ + C_ε * √(Real.log ((n : ℝ) + 1)) := add_le_add hf_le hε_le
      _ ≤ M_f₀ * √(Real.log ((n : ℝ) + 1)) + C_ε * √(Real.log ((n : ℝ) + 1)) +
            1 * √(Real.log ((n : ℝ) + 1)) := by
          linarith [le_mul_of_one_le_right hMf₀_nn hsqrt_ge1, hsqrt_ge1]
      _ = (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := by ring
  have hf₀Hat_bd_ev : ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |f₀Hat n u| ≤ C_K * C_r * √(Real.log ((n : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hh₀_pos, hy_bd_ev] with n hn3 hh₀n hy_n
    have hlog1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith)
    intro u hu
    have hraw := abs_slse_le_of_abs_le hK hh₀n le_rfl (by positivity) hM₀ hM₁ (x n) hy_n hu
    calc |f₀Hat n u| ≤ C_K * ((M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1))) := hraw
      _ ≤ C_K * (C_r * √(Real.log ((n : ℝ) + 1))) := by
          have hle : M_f₀ + C_ε + 1 ≤ C_r := by
            have h1 : 1 ≤ 2 * (1 + C_K) := by linarith only [hCK_pos]
            exact le_mul_of_one_le_left (by positivity) h1
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)) hCK_pos.le
      _ = C_K * C_r * √(Real.log ((n : ℝ) + 1)) := by ring
  have hr_bd_ev : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, |r n j| ≤ M_r n := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hy_bd_ev, hf₀Hat_bd_ev] with n hn3 hy_n hf_n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hE_bd : ∀ k : Fin n, |slseResidual K (h₀ n) (x n) (y n) k| ≤
        (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := fun k ↦ by
      rw [slseResidual_apply]
      have hfk : |f₀Hat n (x n k)| ≤ C_K * ((M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1))) :=
        abs_slse_le_of_abs_le hK (hh₀_pos_all n) le_rfl (by positivity) hM₀ hM₁ (x n) hy_n
          (hIccω k.val)
      calc |y n k - f₀Hat n (x n k)| ≤ |y n k| + |f₀Hat n (x n k)| := abs_sub _ _
        _ ≤ (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) +
              C_K * ((M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1))) :=
            add_le_add (hy_n k) hfk
        _ = (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := by ring
    intro j
    dsimp only [r]
    rw [centeredResidual_apply]
    have hmean_bd : |(n : ℝ)⁻¹ * ∑ k : Fin n, slseResidual K (h₀ n) (x n) (y n) k| ≤
        (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ k : Fin n, slseResidual K (h₀ n) (x n) (y n) k|
          ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |slseResidual K (h₀ n) (x n) (y n) k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n,
              ((1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hE_bd k)
              (inv_nonneg.mpr hn_pos.le)
        _ = (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    calc |slseResidual K (h₀ n) (x n) (y n) j -
            (n : ℝ)⁻¹ * ∑ k : Fin n, slseResidual K (h₀ n) (x n) (y n) k|
        ≤ |slseResidual K (h₀ n) (x n) (y n) j| +
            |(n : ℝ)⁻¹ * ∑ k : Fin n, slseResidual K (h₀ n) (x n) (y n) k| := abs_sub _ _
      _ ≤ (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) +
            (1 + C_K) * (M_f₀ + C_ε + 1) * √(Real.log ((n : ℝ) + 1)) :=
          add_le_add (hE_bd j) hmean_bd
      _ = M_r n := by dsimp only [M_r, C_r]; ring
  exact tendstoInDistribution_bootstrap_slse_cond hK hσ₀ ht hc hg_cont hg_pos hg_deriv hM_g'_nn
    hg_deriv_bdd hg_min hg_max hg_bounds
    (by
      dsimp only [μX]
      rw [hX_map 0]
      simp only [Measure.real]
      have hae0 : ∀ᵐ u ∂(volume.restrict (Set.Iic (0 : ℝ))),
          ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator g u) = 0 := by
        rw [ae_restrict_iff' measurableSet_Iic]
        have hne : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne] with u hu0 hu_le
        have hnot : u ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hu0 (le_antisymm hu_le h.1)
        simp [Set.indicator_of_notMem hnot]
      rw [withDensity_apply _ measurableSet_Iic, lintegral_congr_ae hae0,
        lintegral_zero, ENNReal.toReal_zero])
    hG_diff hG_slope hB_pos hL_nn hψ_bd hψ_lip hM₀ hM₁ hCr_pos ha'0_gt ha'a0 ha0a1 ha1t
    htb1 hb1b0 hb0b' hb'1_lt hm_slope0 hLf0 hh_pos_all hh₀_pos_all hh_pos hh_bounds hh_zero
    hh_asymp hh₀_pos hh₀_zero hh₀_asymp (fun n j ↦ hIccω j.val) hinjω hKSω hslopeω
    hderiv2ω hvarω hpsi2ω hr_bd_ev hf₀Hat_bd_ev hsmall_t_ev
    (by simpa [C_K, mul_assoc] using hwin_boot_ev) hZ

/-- Equivalent formulation of **Theorem 2** expressed directly in
terms of the pushforward conditional bootstrap measure `bootstrapSLSELaw`: almost surely along
sample sequences $(X_1, Y_1), (X_2, Y_2), \dots$, rescaling `bootstrapSLSELaw` by $n^{2/5}$
converges weakly to $\mathcal{N}(\beta, \sigma^2)$. -/
theorem tendstoInDistribution_bootstrapSLSELaw_ae {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} {σ₀sq : ℝ} (hcσ : 0 < cσ) (hσ₀ : 0 < σ₀sq)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    (hg_deriv_cont : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1))
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ₀sq)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    (hf₀'_pos : 0 < f₀' t)
    (hf₀''_ne : f₀'' t ≠ 0)
    {h h₀ : ℕ → ℝ} (hh_pos_all : ∀ n, 0 < h n) (hh₀_pos_all : ∀ n, 0 < h₀ n)
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal (asympBias K (f₀'' t) c)
        ⟨asympVar K σ₀sq (g t) c,
          (mul_pos (div_pos hσ₀ (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
            hK.integral_sq_pos).le⟩) P') :
    ∀ᵐ ω ∂P,
      @TendstoInDistribution _ _ _ _ _ _ _ _ _
        (fun (m : ℕ) (z : ℝ) ↦ ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * z)
        atTop Z
        (fun m : ℕ ↦
          let n := m + 1
          let x : Fin n → ℝ := fun j ↦ X j.val ω
          let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
          bootstrapSLSELaw K (h n) (h₀ n) x y t)
        (fun m ↦
          isProbabilityMeasure_bootstrapSLSELaw hK (hh_pos_all (m + 1)) (h₀ (m + 1)) _ _ t)
        P' inferInstance := by
  have hmain := tendstoInDistribution_bootstrap_slse_ae hK hcσ hσ₀ hX_meas hε_meas hX_indep
    hε_indep hε_ident hXε_indep hg_cont hg_pos hg_deriv hg_deriv_cont hg_deriv_bdd hX_map hε_sub
    hε_mean hε_var hf₀_mono hf₀_cont ht hc hc₀ hU hf₀ hf₀' hf₀'' hf₀'_pos hf₀''_ne hh_pos_all
    hh₀_pos_all hh_asymp hh₀_asymp hZ
  have hsmall_t : ∀ᶠ n : ℕ in atTop, h n < min t (1 - t) := by
    have hmar : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    have hh_zero : Tendsto h atTop (𝓝 0) := by
      have hh_ub : ∀ᶠ n : ℕ in atTop, h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        filter_upwards [hh_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          eventually_gt_atTop 0] with n hn hn0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
        have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
        rw [div_lt_iff₀ hden] at hn; linarith
      have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          tendsto_natCast_atTop_atTop).const_mul (2 * c)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n ↦ (hh_pos_all n).le) hh_ub
    filter_upwards [Metric.tendsto_nhds.mp hh_zero _ hmar] with n hn
    simpa [Real.dist_eq, abs_of_pos (hh_pos_all n)] using hn
  filter_upwards [hmain] with ω hω
  let PBootLaw : ℕ → Measure ℝ := fun m ↦
    let n := m + 1
    let x : Fin n → ℝ := fun j ↦ X j.val ω
    let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
    bootstrapSLSELaw K (h n) (h₀ n) x y t
  have : ∀ m : ℕ, IsProbabilityMeasure (PBootLaw m) := fun m ↦
    isProbabilityMeasure_bootstrapSLSELaw hK (hh_pos_all (m + 1)) (h₀ (m + 1)) _ _ t
  change @TendstoInDistribution _ _ _ _ _ _ _ _ _
    (fun (m : ℕ) (z : ℝ) ↦ ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * z)
    atTop Z PBootLaw this P' inferInstance
  refine ⟨fun m ↦ (measurable_const.mul measurable_id).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_ev : (fun m : ℕ ↦
      (⟨(bootstrapSampleLaw (Fin (m + 1))
          (centeredResidual K (h₀ (m + 1))
            (fun j : Fin (m + 1) ↦ X j.val ω)
            (fun j : Fin (m + 1) ↦ f₀ (X j.val ω) + ε j.val ω))).map
          (fun eStar : Fin (m + 1) → ℝ ↦
            let n := m + 1
            let x : Fin n → ℝ := fun j ↦ X j.val ω
            let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
            let f₀Hat := slse K (h₀ n) (h₀ n) x y
            (n : ℝ) ^ (2 / 5 : ℝ) *
              (slse K (h n) (h₀ n) x (fun j ↦ f₀Hat (x j) + eStar j) t - f₀Hat t)),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =ᶠ[atTop]
      fun m : ℕ ↦
        (⟨(PBootLaw m).map
            (fun z : ℝ ↦ ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * z),
          inferInstance⟩ : ProbabilityMeasure ℝ) := by
    filter_upwards [tendsto_add_atTop_nat 1 hsmall_t] with m hst
    ext : 1
    let n : ℕ := m + 1
    let x : Fin n → ℝ := fun j ↦ X j.val ω
    let y : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
    let f₀Hat := slse K (h₀ n) (h₀ n) x y
    have ht_Icc : t ∈ Set.Icc (h n) (1 - h n) :=
      ⟨(lt_of_lt_of_le hst (min_le_left _ _)).le,
       by linarith [lt_of_lt_of_le hst (min_le_right t (1 - t))]⟩
    have hT_meas : Measurable (fun eStar : Fin n → ℝ ↦
        slseInterior K (h n) x (fun j ↦ f₀Hat (x j) + eStar j) t - f₀Hat t) := by
      have hshift : Measurable (fun eStar : Fin n → ℝ ↦ fun j : Fin n ↦ f₀Hat (x j) + eStar j) :=
        (continuous_pi fun j ↦ continuous_const.add (continuous_apply j)).measurable
      exact ((measurable_slseInterior_eval hK (hh_pos_all n) t).comp
        (measurable_const.prodMk hshift)).sub measurable_const
    have hscale_meas : Measurable (fun z : ℝ ↦ ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * z) :=
      measurable_const.mul measurable_id
    dsimp only [PBootLaw]
    rw [bootstrapSLSELaw_def, bootstrapLaw_def]
    have hmap_eq := Measure.map_map
      (f := fun eStar : Fin n → ℝ ↦
        slseInterior K (h n) x (fun j ↦ f₀Hat (x j) + eStar j) t - f₀Hat t)
      (g := fun z : ℝ ↦ ((m + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ) * z)
      (μ := bootstrapSampleLaw (Fin n) (centeredResidual K (h₀ n) x y))
      hscale_meas hT_meas
    dsimp only [n, x, y, f₀Hat] at hmap_eq
    refine Eq.trans ?_ hmap_eq.symm
    congr 1
    funext eStar
    dsimp only [Function.comp_apply, n, x, y, f₀Hat]
    rw [slse_eq_slseInterior_of_mem_Icc K _ _ ht_Icc]
  exact hω.tendsto.congr' hmap_ev

end BootstrapCLT

end Papers.arxiv_2303_17988
