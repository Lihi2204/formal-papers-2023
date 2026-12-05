module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.TransductiveVCEnv
public import Papers.arxiv_2306_17151.TransductiveVCShells

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Transductive Localization for Binary VC Classes with Finite Star Number (Proposition 4)

This module formalizes Proposition 4 of *"Local Risk
Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean axioms, obtaining
high-probability excess risk bounds featuring $\log(e s (\frac{n R(f^\star)}{d} + \log(e n / d)))$
for measurable $\{0, 1\}$-valued VC classes $\mathcal{F}$ satisfying finite-projection
measurability (`∀ v : Fin (2 * n) → Bool, MeasurableSet {X₂ₙ | boolVecToReal v ∈ sampleProjection
ℱ X₂ₙ}`), with binary VC dimension $d$ and star number $s$:

- `transductive_vc_star`: five-event union bound assembling the localized mistake-shell
  log-partition bound (`sum_exp_neg_localized_le`), transductive Donsker–Varadhan bound
  (`projBoolPrior_variance_dv_excess_risk_le`), two-point midpoint identity
  (`empiricalRisk_twoPoint_add_variance_eq_bool`), localized KL bound
  (`toReal_klDiv_twoPoint_localized_le`), and Hanneke–Yang logarithmic absorption
  (`hanneke_log_absorb`) with explicit constants $c = 200000$ and $c_1 = 1 / 576$.
- `transductive_vc_star_measureReal`: real-valued (`μ.real`) probability export.
- `transductive_vc_star_exists`: universe-polymorphic existential-constant formulation matching
  Proposition 4 of the source paper.
- `transductive_vc_star_exact`: exact-dimension specialization using `binaryVCDim_le_starNumber`.
- `intThresholds_transductive_vc_star`: concrete non-vacuity witness on `intThresholds` ($d = 1$,
  $s = 2$) under $P = \delta_{(0, 0)}$.

## Main declarations

- `Papers.arxiv_2306_17151.transductive_vc_star`,
  `Papers.arxiv_2306_17151.transductive_vc_star_measureReal`,
  `Papers.arxiv_2306_17151.transductive_vc_star_exists`,
  `Papers.arxiv_2306_17151.transductive_vc_star_exact`,
  `Papers.arxiv_2306_17151.intThresholds_transductive_vc_star`,
  `Papers.arxiv_2306_17151.intThresholds_transductive_vc_star_nondegenerate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1050–1067) — Proposition 4.
- Appendix A.7 (lines 2902–2952).

## Formalization Notes

See `Papers.arxiv_2306_17151.StarNumber` for the $1 \le d \le (s + 1) m$ domain condition on the
polynomial mistake-shell bound; Proposition 4 assumes $1 \le d \le n$ and $1 \le s$ (which hold
automatically for nontrivial classes with exact VC dimension $d \ge 1$) so that
$\log(e n / d) \ge 1$ and $\log(e s (\frac{n R(f^\star)}{d} + \log(e n / d))) \ge 1$ are
well-behaved without degenerate $\log 0$ or negative-argument terms, and assumes pointwise and
finite-projection measurability (`∀ v : Fin (2 * n) → Bool, MeasurableSet {X₂ₙ | boolVecToReal v ∈
sampleProjection ℱ X₂ₙ}`, matching `main.tex:480` without restricting $\mathcal{F}$ to be
countable).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

section Helpers

private lemma transductive_vc_mStar_bound {n d mStar : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {RStar δ R₁ R₂ tot₀ tot₂ : ℝ}
    (h_log_end_ge : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))
    (hL4_pos : 0 < Real.log (4 / δ))
    (hmStar_ge_raw :
      12 * (n : ℝ) * RStar + 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        9 * Real.log (4 / δ) ≤ (mStar : ℝ))
    (h3 : (n : ℝ) * (R₁ - 3 * R₂) ≤
      2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) + 2 * Real.log (4 / δ))
    (h2 : tot₀ < 3 * (n : ℝ) * RStar + 3 * (d : ℝ) + (5 / 3 : ℝ) * Real.log (4 / δ))
    (h4R2 : 4 * (n : ℝ) * R₂ ≤ 4 * tot₀)
    (h_alg : tot₂ = (n : ℝ) * (R₁ - 3 * R₂) + 4 * (n : ℝ) * R₂) :
    tot₂ ≤ (mStar : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog2 : Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤
      2 * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
    rw [show 2 * Real.exp 1 * (n : ℝ) / (d : ℝ) =
        2 * (Real.exp 1 * (n : ℝ) / (d : ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 :=
        le_trans (by norm_num) (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283)
          Real.exp_one_gt_d9).le
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2_le_e
        _ = 1 := Real.log_exp 1
    linarith
  have hd_le_term : 12 * (d : ℝ) ≤
      12 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
    le_mul_of_one_le_right (by positivity) h_log_end_ge
  have h2d_mul : 2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤
      4 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
    linarith
  linarith [hL4_pos]

private lemma transductive_vc_log_Nm_le {d s : ℕ} (hs_pos : 1 ≤ s) {M₀ δ : ℝ}
    (hM₀_ge : 1 ≤ M₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N_m : ℝ := (Real.exp 1 * (s + 1 : ℝ) * M₀) ^ d
    Real.log (N_m ^ 2 / (δ / 8)) ≤
      4 * (d : ℝ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) + 2 * Real.log (4 / δ) := by
  intro N_m
  have hs_r : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs_pos
  have h8_le : 8 / δ ≤ (4 / δ) ^ 2 := by
    rw [show 8 / δ = 2 * (4 / δ) by ring, sq]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hδ0]; linarith) (by positivity)
  have hlog8 : Real.log (8 / δ) ≤ 2 * Real.log (4 / δ) :=
    (Real.log_le_log (by positivity) h8_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hs1_le : Real.exp 1 * (s + 1 : ℝ) * M₀ ≤ (Real.exp 1 * (s : ℝ) * M₀) ^ 2 := by
    have hs1 : (s + 1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
    have h_exp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h1_le_sM : (1 : ℝ) ≤ (s : ℝ) * M₀ := one_le_mul_of_one_le_of_one_le hs_r hM₀_ge
    have h2_le : (2 : ℝ) ≤ Real.exp 1 * (s : ℝ) * M₀ := by
      calc (2 : ℝ) ≤ Real.exp 1 * 1 := by linarith
        _ ≤ Real.exp 1 * ((s : ℝ) * M₀) := mul_le_mul_of_nonneg_left h1_le_sM (Real.exp_pos 1).le
        _ = Real.exp 1 * (s : ℝ) * M₀ := by ring
    calc Real.exp 1 * (s + 1 : ℝ) * M₀ ≤ Real.exp 1 * (2 * (s : ℝ)) * M₀ := by gcongr
      _ = 2 * (Real.exp 1 * (s : ℝ) * M₀) := by ring
      _ ≤ (Real.exp 1 * (s : ℝ) * M₀) * (Real.exp 1 * (s : ℝ) * M₀) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (Real.exp 1 * (s : ℝ) * M₀) ^ 2 := (sq _).symm
  have hlog_s1 : Real.log (Real.exp 1 * (s + 1 : ℝ) * M₀) ≤
      2 * Real.log (Real.exp 1 * (s : ℝ) * M₀) :=
    (Real.log_le_log (by positivity) hs1_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hd_mul := mul_le_mul_of_nonneg_left hlog_s1 (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
  rw [show N_m ^ 2 / (δ / 8) = N_m ^ 2 * (8 / δ) by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  dsimp only [N_m]
  rw [Real.log_pow]
  linarith

private lemma transductive_vc_M₀_le {n d mStar : ℕ} (hd : 1 ≤ d) {RStar δ : ℝ}
    (hRStar_nn : 0 ≤ RStar) (hL4_pos : 0 < Real.log (4 / δ))
    (h_log_end_ge : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))
    (hmStar_lt_raw : (mStar : ℝ) <
      12 * (n : ℝ) * RStar + 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        9 * Real.log (4 / δ) + 1) :
    ((mStar : ℝ) + (d : ℝ)) / (d : ℝ) ≤
      18 * ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        Real.log (4 / δ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
    have h1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    exact h1.trans (le_mul_of_one_le_right (by positivity) h_log_end_ge)
  have hnum : (mStar : ℝ) + (d : ℝ) ≤
      12 * (n : ℝ) * RStar + 18 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        9 * Real.log (4 / δ) := by linarith
  have hnR_nn : 0 ≤ (n : ℝ) * RStar := mul_nonneg (Nat.cast_nonneg n) hRStar_nn
  rw [div_le_iff₀ hd_pos]
  have h_rhs : 18 * ((n : ℝ) * RStar / (d : ℝ) +
      Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (4 / δ) / (d : ℝ)) * (d : ℝ) =
      18 * (n : ℝ) * RStar + 18 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        18 * Real.log (4 / δ) := by
    field_simp [hd_pos.ne']
  rw [h_rhs]
  linarith [hnR_nn, hL4_pos]

private lemma transductive_vc_final_combine {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {β E_hat E₁₁ E₁₂ E₂₁ E₂₂ Δ₁ Δ₂ L_env KL log_Nm log_esM log_esA B log_4d : ℝ}
    (hβ_eq : β = (n : ℝ) / 576) (hΔ₂_nn : 0 ≤ Δ₂)
    (h_dv : E_hat ≤
      ((1 / 2 : ℝ) * (E₂₁ + E₂₂) - (1 / 16 : ℝ) * Δ₂) + (3 / β) * KL + (3 / (4 * β)) * L_env)
    (h_env : (3 / (4 * β)) * L_env ≤ 1728 * log_4d / (n : ℝ))
    (h_kl_le : KL ≤ (β / 12 : ℝ) * (E₁₂ + E₂₂ - E₁₁ - E₂₁) + 21 * (d : ℝ) * log_esM)
    (h4a : (E₂₁ - E₂₂) - (E₁₁ - E₁₂) ≤ (1 / 12 : ℝ) * (Δ₁ + Δ₂) + (12 / (n : ℝ)) * log_Nm)
    (h4b : Δ₁ ≤ (5 / 3 : ℝ) * Δ₂ + (8 / (3 * (n : ℝ))) * log_Nm)
    (h_log_Nm : log_Nm ≤ 4 * (d : ℝ) * log_esM + 2 * log_4d)
    (hlog_M₀ : log_esM ≤ 4 * log_esA + B)
    (hB_eq : B = log_4d / (d : ℝ))
    (hlogA_nn : 0 ≤ log_esA) (hL4_nn : 0 ≤ log_4d) :
    E_hat - E₂₂ ≤ 200000 * ((d : ℝ) / (n : ℝ) * log_esA + log_4d / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have h_3beta : 3 / β = 1728 / (n : ℝ) := by rw [hβ_eq]; field_simp [hn_pos.ne']; ring
  have h_env' : (3 / (4 * β)) * L_env ≤ 1728 * (log_4d / (n : ℝ)) :=
    h_env.trans_eq (mul_div_assoc 1728 log_4d (n : ℝ))
  have h_kl_scaled : (3 / β) * KL ≤
      (1 / 4 : ℝ) * (E₁₂ + E₂₂ - E₁₁ - E₂₁) +
        (1728 * 21 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) := by
    have hmul := mul_le_mul_of_nonneg_left h_kl_le (show (0 : ℝ) ≤ 3 / β by positivity)
    have h_coeff : (3 / β) * (β / 12 : ℝ) = 1 / 4 := by field_simp [hβ_pos.ne']; ring
    have h_coeff2 : (3 / β) * (21 * (d : ℝ) * log_esM) =
        (1728 * 21 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) := by
      rw [h_3beta]; ring
    rw [mul_add, ← mul_assoc, h_coeff, h_coeff2] at hmul
    exact hmul
  have h_diff_combo :
      (1 / 4 : ℝ) * ((E₂₁ - E₂₂) - (E₁₁ - E₁₂)) - (1 / 16 : ℝ) * Δ₂ ≤
        (55 / 18 : ℝ) * (log_Nm / (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left h4a (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (1 / 48 : ℝ) * (Δ₁ + Δ₂) ≤
        (1 / 18 : ℝ) * Δ₂ + (1 / 18 : ℝ) * (log_Nm / (n : ℝ)) := by
      have h4b_mul := mul_le_mul_of_nonneg_left h4b (by norm_num : (0 : ℝ) ≤ 1 / 48)
      have hrhs : (1 / 48 : ℝ) * ((5 / 3 : ℝ) * Δ₂ + (8 / (3 * (n : ℝ))) * log_Nm) +
          (1 / 48 : ℝ) * Δ₂ = (1 / 18 : ℝ) * Δ₂ + (1 / 18 : ℝ) * (log_Nm / (n : ℝ)) := by
        ring
      linarith [h4b_mul, hrhs]
    calc (1 / 4 : ℝ) * ((E₂₁ - E₂₂) - (E₁₁ - E₁₂)) - (1 / 16 : ℝ) * Δ₂
        ≤ (1 / 4 : ℝ) * ((1 / 12 : ℝ) * (Δ₁ + Δ₂) + (12 / (n : ℝ)) * log_Nm) -
            (1 / 16 : ℝ) * Δ₂ := sub_le_sub_right h1 _
      _ = (1 / 48 : ℝ) * (Δ₁ + Δ₂) + 3 * (log_Nm / (n : ℝ)) - (1 / 16 : ℝ) * Δ₂ := by ring
      _ ≤ ((1 / 18 : ℝ) * Δ₂ + (1 / 18 : ℝ) * (log_Nm / (n : ℝ))) +
            3 * (log_Nm / (n : ℝ)) - (1 / 16 : ℝ) * Δ₂ := by linarith [h2]
      _ ≤ (55 / 18 : ℝ) * (log_Nm / (n : ℝ)) := by linarith [hΔ₂_nn]
  have h_log_Nm' : (55 / 18 : ℝ) * (log_Nm / (n : ℝ)) ≤
      (55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) +
        (55 / 18 * 2 : ℝ) * (log_4d / (n : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right h_log_Nm hn_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 55 / 18)
    have hrhs : (55 / 18 : ℝ) * ((4 * (d : ℝ) * log_esM + 2 * log_4d) / (n : ℝ)) =
        (55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) +
          (55 / 18 * 2 : ℝ) * (log_4d / (n : ℝ)) := by ring
    linarith [hmul, hrhs]
  have h_mid_step : E_hat - E₂₂ ≤
      (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) +
        (1728 + 55 / 18 * 2 : ℝ) * (log_4d / (n : ℝ)) := by
    have h_diff_exact :
        E_hat - E₂₂ =
          (E_hat - (((1 / 2 : ℝ) * (E₂₁ + E₂₂) - (1 / 16 : ℝ) * Δ₂) +
            (3 / β) * KL + (3 / (4 * β)) * L_env)) +
            ((3 / β) * KL - (1 / 4 : ℝ) * (E₁₂ + E₂₂ - E₁₁ - E₂₁)) +
            (3 / (4 * β)) * L_env +
            ((1 / 4 : ℝ) * ((E₂₁ - E₂₂) - (E₁₁ - E₁₂)) - (1 / 16 : ℝ) * Δ₂) := by
      ring
    linarith [h_dv, h_env', h_kl_scaled, h_diff_combo, h_log_Nm', h_diff_exact]
  have hmul_M₀ := mul_le_mul_of_nonneg_left hlog_M₀
    (show (0 : ℝ) ≤ (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ)) by positivity)
  have hB_cancel : ((d : ℝ) / (n : ℝ)) * B = log_4d / (n : ℝ) := by
    rw [hB_eq]; field_simp [hd_pos.ne']
  have hmul_M₀' :
      (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) ≤
        (4 * (1728 * 21 + 55 / 18 * 4) : ℝ) * ((d : ℝ) / (n : ℝ) * log_esA) +
          (1728 * 21 + 55 / 18 * 4 : ℝ) * (log_4d / (n : ℝ)) := by
    have hrew1 : (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ)) * log_esM =
        (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ) * log_esM) := by ring
    have hrew2 : (1728 * 21 + 55 / 18 * 4 : ℝ) * ((d : ℝ) / (n : ℝ)) * (4 * log_esA + B) =
        (4 * (1728 * 21 + 55 / 18 * 4) : ℝ) * ((d : ℝ) / (n : ℝ) * log_esA) +
          (1728 * 21 + 55 / 18 * 4 : ℝ) * (((d : ℝ) / (n : ℝ)) * B) := by ring
    rw [hrew1, hrew2, hB_cancel] at hmul_M₀
    exact hmul_M₀
  have hterm1 : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) * log_esA :=
    mul_nonneg (div_nonneg hd_pos.le hn_pos.le) hlogA_nn
  have hterm2 : (0 : ℝ) ≤ log_4d / (n : ℝ) := div_nonneg hL4_nn hn_pos.le
  linarith [h_mid_step, hmul_M₀', hterm1, hterm2]

private lemma transductive_vc_pointwise {𝒳 : Type*} {n d s : ℕ} (hd : 1 ≤ d) (hs_pos : 1 ≤ s)
    (hdn : d ≤ n) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    {RStar δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (θ₀ : ↥ℱ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    (hp_bin : p ∈ binaryEvent n)
    (h1 : projEnvA ((n : ℝ) / 576) ℱ p ≤ Real.log (8 / δ) ∧
      projEnvB ((n : ℝ) / 576) ℱ p ≤ Real.log (8 / δ))
    (h2 : totalLossSq p θ₀.1 <
      3 * (n : ℝ) * RStar + 3 * (d : ℝ) + (5 / 3 : ℝ) * Real.log (4 / δ))
    (h3 : ∀ v ∈ projBin ℱ (splitCovariates p),
      let f_bool := projPredictor (splitCovariates p)
      (n : ℝ) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v) -
          3 * empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v)) ≤
        2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) + 2 * Real.log (4 / δ))
    (mStar : ℕ)
    (hm_ge : d ≤ mStar)
    (h_log_end_ge : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))
    (hL4_pos : 0 < Real.log (4 / δ))
    (hmStar_ge_raw :
      12 * (n : ℝ) * RStar +
        16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + 9 * Real.log (4 / δ) ≤
        (mStar : ℝ))
    (hmStar_lt_raw :
      (mStar : ℝ) <
        12 * (n : ℝ) * RStar +
          16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + 9 * Real.log (4 / δ) + 1)
    (hRStar_nn : 0 ≤ RStar)
    (h4a : ∀ v₁ ∈ localizedProjBin ℱ mStar p,
      ∀ v₂ ∈ localizedProjBin ℱ mStar p,
      let f_bool := projPredictor (splitCovariates p)
      let Δ₁ := empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
      let Δ₂ := empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
      (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v₁) -
          empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v₂)) -
        (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v₁) -
          empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v₂)) ≤
        (1 / 12 : ℝ) * (Δ₁ + Δ₂) +
          (12 / (n : ℝ)) *
            Real.log (((Real.exp 1 * (s + 1 : ℝ) *
              (((mStar : ℝ) + (d : ℝ)) / (d : ℝ))) ^ d) ^ 2 / (δ / 8)))
    (h4b : ∀ v₁ ∈ localizedProjBin ℱ mStar p,
      ∀ v₂ ∈ localizedProjBin ℱ mStar p,
      let f_bool := projPredictor (splitCovariates p)
      let Δ₁ := empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
      let Δ₂ := empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
      Δ₁ ≤ (5 / 3 : ℝ) * Δ₂ +
        (8 / (3 * (n : ℝ))) *
          Real.log (((Real.exp 1 * (s + 1 : ℝ) *
            (((mStar : ℝ) + (d : ℝ)) / (d : ℝ))) ^ d) ^ 2 / (δ / 8))) :
    let β : ℝ := (n : ℝ) / 576
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let X₂ₙ := splitCovariates p
    let π := uniformSampleProjectionPrior ℱ X₂ₙ
    let fHat := qAggEstimator β π X₁ Y₁ (sampleVecPredictor X₂ₙ)
    empiricalRisk X₂ Y₂ fHat - (⨅ f : ↥ℱ, empiricalRisk X₂ Y₂ f.1) ≤
      200000 * ((d : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (s : ℝ) *
        ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))) +
        Real.log (4 / δ) / (n : ℝ)) := by
  dsimp only
  have : Nonempty ↥ℱ := ⟨⟨hℱ_ne.some, hℱ_ne.some_mem⟩⟩
  have hn : 0 < n := Nat.lt_of_lt_of_le hd hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set β : ℝ := (n : ℝ) / 576
  have hβ : 0 < β := by positivity
  let M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
  have hM₀_ge : 1 ≤ M₀ := by
    rw [le_div_iff₀ hd_pos]; linarith [show (0 : ℝ) ≤ mStar by positivity]
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let X₂ₙ := splitCovariates p
  let f_bool := projPredictor X₂ₙ
  let B_fin := projBin ℱ X₂ₙ
  have hB_ne : B_fin.Nonempty := projBin_nonempty hℱ hℱ_ne X₂ₙ
  obtain ⟨v₂, hv₂_mem, hv₂_min⟩ :=
    Finset.exists_min_image B_fin (fun v ↦ empiricalRisk X₂ Y₂ (f_bool v)) hB_ne
  obtain ⟨v₁, hv₁_mem, hv₁_min⟩ :=
    Finset.exists_min_image B_fin (fun v ↦ totalLossSq p (f_bool v)) hB_ne
  obtain ⟨v₀_rep, hv₀_rep_mem, hv₀_rep_eq⟩ := exists_mem_projBin_eq hℱ X₂ₙ θ₀.2
  have hR2_v₀_eq : empiricalRisk X₂ Y₂ (f_bool v₀_rep) = empiricalRisk X₂ Y₂ θ₀.1 := by
    simp only [empiricalRisk_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f_bool, X₂, X₂ₙ]
    rw [projPredictor_snd_apply hv₀_rep_mem i, hv₀_rep_eq ⟨n + i.1, by omega⟩]
    dsimp only [X₂ₙ]; rw [splitCovariates_natAdd]
  have hR2_v₂_le : empiricalRisk X₂ Y₂ (f_bool v₂) ≤ empiricalRisk X₂ Y₂ θ₀.1 :=
    (hv₂_min v₀_rep hv₀_rep_mem).trans_eq hR2_v₀_eq
  have hinf_eq : (⨅ f : ↥ℱ, empiricalRisk X₂ Y₂ f.1) = empiricalRisk X₂ Y₂ (f_bool v₂) := by
    obtain ⟨f₂, hf₂, hf₂_eq⟩ := exists_mem_of_mem_sampleProjection (mem_projBin_iff.mp hv₂_mem)
    have hRf₂_eq : empiricalRisk X₂ Y₂ f₂ = empiricalRisk X₂ Y₂ (f_bool v₂) := by
      simp only [empiricalRisk_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f_bool, X₂, X₂ₙ]
      rw [projPredictor_snd_apply hv₂_mem i, ← hf₂_eq ⟨n + i.1, by omega⟩]
      dsimp only [X₂ₙ]; rw [splitCovariates_natAdd]
    refine le_antisymm
      ((ciInf_le ⟨0, by rintro _ ⟨f, rfl⟩; exact empiricalRisk_nonneg _ _ _⟩ ⟨f₂, hf₂⟩).trans_eq
        hRf₂_eq)
      (le_ciInf fun f ↦ ?_)
    obtain ⟨v, hv, hv_eq⟩ := exists_mem_projBin_eq hℱ X₂ₙ f.2
    have hRf_eq : empiricalRisk X₂ Y₂ (f_bool v) = empiricalRisk X₂ Y₂ f.1 := by
      simp only [empiricalRisk_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f_bool, X₂, X₂ₙ]
      rw [projPredictor_snd_apply hv i, hv_eq ⟨n + i.1, by omega⟩]
      dsimp only [X₂ₙ]; rw [splitCovariates_natAdd]
    exact (hv₂_min v hv).trans_eq hRf_eq
  have hv₂_loss : totalLossSq p (f_bool v₂) ≤ (mStar : ℝ) := by
    have h_alg : totalLossSq p (f_bool v₂) =
        (n : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v₂) - 3 * empiricalRisk X₂ Y₂ (f_bool v₂)) +
          4 * (n : ℝ) * empiricalRisk X₂ Y₂ (f_bool v₂) := by
      rw [totalLossSq_eq_mul_add_empiricalRisk hn p (f_bool v₂)]; ring
    have h_4R2 : 4 * (n : ℝ) * empiricalRisk X₂ Y₂ (f_bool v₂) ≤ 4 * totalLossSq p θ₀.1 := by
      rw [totalLossSq_eq_mul_add_empiricalRisk hn p θ₀.1]
      have hR1_nn : 0 ≤ empiricalRisk X₁ Y₁ θ₀.1 := empiricalRisk_nonneg _ _ _
      dsimp only [X₁, Y₁, X₂, Y₂] at hR1_nn hR2_v₂_le ⊢
      have hm1 := mul_le_mul_of_nonneg_left hR2_v₂_le (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      have hm2 := mul_nonneg (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity) hR1_nn
      linarith
    exact transductive_vc_mStar_bound hn hd h_log_end_ge hL4_pos hmStar_ge_raw
      (h3 v₂ hv₂_mem) h2 h_4R2 h_alg
  have hv₁_loss : totalLossSq p (f_bool v₁) ≤ (mStar : ℝ) :=
    (hv₁_min v₂ hv₂_mem).trans hv₂_loss
  have hv₁_bool_loss : boolTotalLossSq v₁ Y₁ Y₂ ≤ (mStar : ℝ) := by
    dsimp only [Y₁, Y₂]
    rw [← totalLossSq_projPredictor_eq hv₁_mem]
    exact hv₁_loss
  have hv₂_bool_loss : boolTotalLossSq v₂ Y₁ Y₂ ≤ (mStar : ℝ) := by
    dsimp only [Y₁, Y₂]
    rw [← totalLossSq_projPredictor_eq hv₂_mem]
    exact hv₂_loss
  have hv₁_loc : v₁ ∈ localizedProjBin ℱ mStar p :=
    (mem_localizedProjBin_iff ℱ mStar p v₁).mpr ⟨hv₁_mem, hv₁_bool_loss⟩
  have hv₂_loc : v₂ ∈ localizedProjBin ℱ mStar p :=
    (mem_localizedProjBin_iff ℱ mStar p v₂).mpr ⟨hv₂_mem, hv₂_bool_loss⟩
  let γ : Measure (Fin (2 * n) → Bool) :=
    (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
  obtain ⟨hγ_prob, hkl_ne, hkl_le⟩ :=
    toReal_klDiv_twoPoint_localized_le hℱ hℱ_ne hβ.le p hv₁_mem hv₂_mem
  have : IsProbabilityMeasure γ := hγ_prob
  have h_proj_eq := empiricalRisk_qAggEstimator_sampleProjection_eq_projBoolPrior
    hℱ hℱ_ne hβ p
  dsimp only at h_proj_eq
  have h_dv := projBoolPrior_variance_dv_excess_risk_le hn hβ hℱ hℱ_ne p hkl_ne
  dsimp only at h_dv
  have h_mid := empiricalRisk_twoPoint_add_variance_eq_bool X₂ Y₂ f_bool v₁ v₂
  dsimp only at h_mid
  rw [h_mid] at h_dv
  have hv₁_bool_min : ∀ v ∈ B_fin, boolTotalLossSq v₁ Y₁ Y₂ ≤ boolTotalLossSq v Y₁ Y₂ := by
    intro v hv
    rw [← totalLossSq_projPredictor_eq hv₁_mem, ← totalLossSq_projPredictor_eq hv]
    exact hv₁_min v hv
  have h_logZ : Real.log (∑ v ∈ B_fin, Real.exp (-(β / 6 : ℝ) *
      (empiricalRisk X₁ Y₁ (f_bool v) + empiricalRisk X₂ Y₂ (f_bool v) -
        empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)))) ≤
      21 * (d : ℝ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) := by
    have h_beta6 : β / 6 = (n : ℝ) / 3456 := by dsimp only [β]; ring
    have hshell := sum_exp_neg_localized_le hℱ hvc hs hd hs_pos hdn hm_ge hp_bin hv₁_mem
      hv₁_bool_loss hv₁_bool_min
    dsimp only at hshell
    have hsum_eq :
        (∑ v ∈ B_fin, Real.exp (-(β / 6 : ℝ) *
          (empiricalRisk X₁ Y₁ (f_bool v) + empiricalRisk X₂ Y₂ (f_bool v) -
            empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)))) =
          ∑ v ∈ B_fin, Real.exp (-((n : ℝ) / 3456) *
            (boolRisk₁ v Y₁ + boolRisk₂ v Y₂ - boolRisk₁ v₁ Y₁ - boolRisk₂ v₁ Y₂)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [h_beta6, empiricalRisk_projPredictor_fst_eq hv, empiricalRisk_projPredictor_snd_eq hv,
        empiricalRisk_projPredictor_fst_eq hv₁_mem, empiricalRisk_projPredictor_snd_eq hv₁_mem]
    rwa [hsum_eq]
  have hkl_comb :
      (klDiv γ (projLocalizedPrior β ℱ p)).toReal ≤
        (β / 12 : ℝ) *
          (empiricalRisk X₁ Y₁ (f_bool v₂) + empiricalRisk X₂ Y₂ (f_bool v₂) -
            empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)) +
        21 * (d : ℝ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) := by
    dsimp only [B_fin, X₁, Y₁, X₂, Y₂, X₂ₙ, f_bool] at h_logZ hkl_le ⊢
    exact hkl_le.trans (add_le_add le_rfl h_logZ)
  have h_env : (3 / (4 * β)) * (projEnvA β ℱ p + projEnvB β ℱ p) ≤
      1728 * Real.log (4 / δ) / (n : ℝ) := by
    have hlog8 : Real.log (8 / δ) ≤ 2 * Real.log (4 / δ) := by
      have h8_le : 8 / δ ≤ (4 / δ) ^ 2 := by
        rw [show 8 / δ = 2 * (4 / δ) by ring, sq]
        exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hδ0]; linarith) (by positivity)
      calc Real.log (8 / δ) ≤ Real.log ((4 / δ) ^ 2) := Real.log_le_log (by positivity) h8_le
        _ = 2 * Real.log (4 / δ) := by rw [Real.log_pow]; norm_num
    have h_add := mul_le_mul_of_nonneg_left (add_le_add h1.1 h1.2)
      (show 0 ≤ (3 / (4 * β)) by positivity)
    have hmul : (3 / (4 * β)) * (Real.log (8 / δ) + Real.log (8 / δ)) ≤
        (3 / (4 * β)) * (4 * Real.log (4 / δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (show 0 ≤ (3 / (4 * β)) by positivity)
    have heq : (3 / (4 * β)) * (4 * Real.log (4 / δ)) = 1728 * Real.log (4 / δ) / (n : ℝ) := by
      dsimp only [β]; field_simp [hn_pos.ne']; ring
    exact h_add.trans (hmul.trans_eq heq)
  have h4a' := h4a v₁ hv₁_loc v₂ hv₂_loc
  have h4b' := h4b v₁ hv₁_loc v₂ hv₂_loc
  dsimp only at h4a' h4b'
  have h_log_Nm := transductive_vc_log_Nm_le (d := d) hs_pos hM₀_ge hδ0 hδ1
  dsimp only at h_log_Nm
  let A : ℝ := (n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ))
  let B : ℝ := Real.log (4 / δ) / (d : ℝ)
  have hA_ge : 1 ≤ A := by linarith [show (0 : ℝ) ≤ (n : ℝ) * RStar / (d : ℝ) by positivity]
  have hB_nn : 0 ≤ B := by positivity
  have hM₀_le := transductive_vc_M₀_le hd hRStar_nn hL4_pos h_log_end_ge hmStar_lt_raw
  have hlog_M₀ : Real.log (Real.exp 1 * (s : ℝ) * M₀) ≤
      4 * Real.log (Real.exp 1 * (s : ℝ) * A) + B := by
    have h1_le : Real.log (Real.exp 1 * (s : ℝ) * M₀) ≤
        Real.log (Real.exp 1 * (s : ℝ) * (18 * (A + B))) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hM₀_le (by positivity))
    exact h1_le.trans (hanneke_log_absorb hs_pos hA_ge hB_nn)
  have hlogA_nn : 0 ≤ Real.log (Real.exp 1 * (s : ℝ) * A) := by
    refine Real.log_nonneg ?_
    have hs_r : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs_pos
    have h_sA : (1 : ℝ) ≤ (s : ℝ) * A := one_le_mul_of_one_le_of_one_le hs_r hA_ge
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le he1 h_sA
  rw [h_proj_eq, hinf_eq]
  exact transductive_vc_final_combine hn hd rfl (empiricalNormSq_nonneg _ _) h_dv h_env hkl_comb
    h4a' h4b' h_log_Nm hlog_M₀ rfl hlogA_nn hL4_pos.le

end Helpers

section MainProposition4

/-- **Proposition 4 (Transductive $Q$-aggregation for VC classes with finite star number)**: for
$1 \le d \le n$, $1 \le s$, any measurable
binary function class $\mathcal{F}$ satisfying finite-projection measurability with binary VC
dimension $d$ and star number $s$, responses $Y \in \{0, 1\}$ almost surely under $P$, and i.i.d.
split sample $(S_1, S_2)$ of size $2n$, the $Q$-aggregation estimator with uniform projection prior
$\pi = \pi(S_{2n})$ and inverse temperature $\beta = n / 576$ satisfies with probability at least
$1 - \delta$:
$R'_n(\hat{f}_Q) - \inf_{f \in \mathcal{F}} R'_n(f) \le 200000 \Big\{\frac{d}{n} \log\big[e s
\big(\frac{n R(f^\star)}{d} + \log\frac{e n}{d}\big)\big] + \frac{\log(4/\delta)}{n}\Big\}$. -/
theorem transductive_vc_star {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d s : ℕ} (hd : 1 ≤ d) (hs_pos : 1 ≤ s) (hdn : d ≤ n)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_meas : ∀ f ∈ ℱ, Measurable f)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1)
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / 576
    let RStar : ℝ := ⨅ f : ↥ℱ, populationRisk P f.1
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω
      let X₂ₙ := splitCovariates p
      let fHat := qAggEstimator β (uniformSampleProjectionPrior ℱ X₂ₙ)
        (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor X₂ₙ)
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) fHat -
          (⨅ f : ↥ℱ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
        200000 * ((d : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (s : ℝ) *
          ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))) +
          Real.log (4 / δ) / (n : ℝ))} := by
  dsimp only
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  have : Nonempty ↥ℱ := ⟨⟨hℱ_ne.some, hℱ_ne.some_mem⟩⟩
  have hn : 0 < n := Nat.lt_of_lt_of_le hd hdn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set β : ℝ := (n : ℝ) / 576
  set RStar : ℝ := ⨅ f : ↥ℱ, populationRisk P f.1
  have hRStar_nn : 0 ≤ RStar := le_ciInf fun f ↦ populationRisk_nonneg P f.1
  have h_log_end_ge : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdn) (Real.exp_pos 1).le
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := Real.log_le_log (Real.exp_pos 1) h1
  have hL4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  let mStar : ℕ :=
    Nat.ceil (12 * (n : ℝ) * RStar + 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
      9 * Real.log (4 / δ))
  have hmStar_ge_raw :
      12 * (n : ℝ) * RStar + 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        9 * Real.log (4 / δ) ≤ (mStar : ℝ) :=
    Nat.le_ceil _
  have hmStar_lt_raw :
      (mStar : ℝ) <
        12 * (n : ℝ) * RStar + 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) +
          9 * Real.log (4 / δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm_ge : d ≤ mStar := by
    have h_le : (d : ℝ) ≤ (mStar : ℝ) := by
      have h1 : 16 * (d : ℝ) ≤ 16 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
        le_mul_of_one_le_right (by positivity) h_log_end_ge
      have h2 : (0 : ℝ) ≤ 12 * (n : ℝ) * RStar := by positivity
      linarith [hL4_pos]
    exact_mod_cast h_le
  let M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
  let N_m : ℝ := (Real.exp 1 * (s + 1 : ℝ) * M₀) ^ d
  have hP_Y_abs : ∀ᵐ z ∂P, |z.2| ≤ 1 := by
    filter_upwards [hP_Y] with z hz
    rcases hz with hy | hy <;> simp [hy]
  have hG₁_tail := compl_projEnvAB_le hn hℱ hℱ_ne hf_proj_meas hP_Y_abs hZ_indep hZ_law
    (δ := 3 * δ / 8) (by positivity)
  have h_d1 : 2 * (3 * δ / 8) / 3 = δ / 4 := by ring
  have h_d2 : 3 / (3 * δ / 8) = 8 / δ := by field_simp [hδ0.ne']
  rw [h_d1, h_d2] at hG₁_tail
  obtain ⟨θ₀, _, hG₂_tail⟩ :=
    compl_bernstein_vc_le hn hd hP_Y hZ_indep hZ_law hℱ hℱ_ne hf_meas hδ0 hδ1
  have hG₃_tail := compl_swap_min_le hd hdn hP_Y hZ_indep hZ_law hℱ hf_proj_meas hvc hδ0
  obtain ⟨hG₄ₐ_tail, hG₄ᵦ_tail⟩ := compl_swap_pair_tails_le hd hs_pos hdn mStar hm_ge hP_Y
    hZ_indep hZ_law hℱ hf_proj_meas hvc hs hδ0
  have hbin_tail : μ {ω | splitSampleZ Z ω ∈ binaryEvent n}ᶜ ≤ 0 :=
    (ae_iff.mp (ae_mem_binaryEvent hP_Y hZ_law)).le
  let G_bin : Set Ω := {ω | splitSampleZ Z ω ∈ binaryEvent n}
  let G₁ : Set Ω := {ω |
    projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (8 / δ) ∧
    projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (8 / δ)}
  let G₂ : Set Ω := {ω | totalLossSq (splitSampleZ Z ω) θ₀.1 <
    3 * (n : ℝ) * RStar + 3 * (d : ℝ) + (5 / 3 : ℝ) * Real.log (4 / δ)}
  let G₃ : Set Ω := {ω | ∀ v ∈ projBin ℱ (splitCovariates (splitSampleZ Z ω)),
    let p := splitSampleZ Z ω
    let f_bool := projPredictor (splitCovariates p)
    (n : ℝ) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v) -
        3 * empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v)) ≤
      2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) + 2 * Real.log (4 / δ)}
  let G₄ₐ : Set Ω := {ω | ∀ v₁ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
    ∀ v₂ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
    let p := splitSampleZ Z ω
    let f_bool := projPredictor (splitCovariates p)
    let Δ₁ := empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
    let Δ₂ := empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
    (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v₁) -
        empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f_bool v₂)) -
      (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v₁) -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f_bool v₂)) ≤
      (1 / 12 : ℝ) * (Δ₁ + Δ₂) + (12 / (n : ℝ)) * Real.log (N_m ^ 2 / (δ / 8))}
  let G₄ᵦ : Set Ω := {ω | ∀ v₁ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
    ∀ v₂ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
    let p := splitSampleZ Z ω
    let f_bool := projPredictor (splitCovariates p)
    let Δ₁ := empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
    let Δ₂ := empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f_bool v₁ x - f_bool v₂ x)
    Δ₁ ≤ (5 / 3 : ℝ) * Δ₂ + (8 / (3 * (n : ℝ))) * Real.log (N_m ^ 2 / (δ / 8))}
  have h_ub : μ (G_binᶜ ∪ G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ ∪ G₄ₐᶜ ∪ G₄ᵦᶜ) ≤ ENNReal.ofReal δ := by
    calc μ (G_binᶜ ∪ G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ ∪ G₄ₐᶜ ∪ G₄ᵦᶜ)
        ≤ μ G_binᶜ + μ G₁ᶜ + μ G₂ᶜ + μ G₃ᶜ + μ G₄ₐᶜ + μ G₄ᵦᶜ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
                le_rfl))
              le_rfl))
            le_rfl)
      _ ≤ 0 + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) +
            ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8) :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hbin_tail hG₁_tail)
            hG₂_tail) hG₃_tail) hG₄ₐ_tail) hG₄ᵦ_tail
      _ = ENNReal.ofReal δ := by
          rw [zero_add]
          repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ofReal_one_sub_le_of_compl_le hδ0.le hδ1.le ((measure_mono fun ω hω ↦ ?_).trans h_ub)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
  exact hω (transductive_vc_pointwise hd hs_pos hdn hℱ hℱ_ne hvc hs hδ0 hδ1 θ₀
    (splitSampleZ Z ω) hnot.1.1.1.1.1 hnot.1.1.1.1.2 hnot.1.1.1.2 hnot.1.1.2 mStar hm_ge
    h_log_end_ge hL4_pos hmStar_ge_raw hmStar_lt_raw hRStar_nn hnot.1.2 hnot.2)

/-- The sample-projection $Q$-aggregation estimator $\hat{f}_Q$ with uniform prior on
$\mathcal{F}|_{S_{2n}}$ at inverse temperature $\beta$ on a split $2n$-sample $p = (S_1, S_2)$. -/
noncomputable def sampleProjectionQAgg {𝒳 : Type*} {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (β : ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : 𝒳 → ℝ :=
  let X₂ₙ := splitCovariates p
  qAggEstimator β (uniformSampleProjectionPrior ℱ X₂ₙ)
    (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor X₂ₙ)

/-- Defining formula for `sampleProjectionQAgg`. -/
theorem sampleProjectionQAgg_def {𝒳 : Type*} {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (β : ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    sampleProjectionQAgg ℱ β p =
      qAggEstimator β (uniformSampleProjectionPrior ℱ (splitCovariates p))
        (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor (splitCovariates p)) :=
  by rfl

/-- Real-valued probability (`μ.real`) form of `transductive_vc_star`. -/
theorem transductive_vc_star_measureReal {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d s : ℕ} (hd : 1 ≤ d) (hs_pos : 1 ≤ s) (hdn : d ≤ n)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_meas : ∀ f ∈ ℱ, Measurable f)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1)
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let RStar : ℝ := ⨅ f : ↥ℱ, populationRisk P f.1
    1 - δ ≤ μ.real {ω | let p := splitSampleZ Z ω
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (sampleProjectionQAgg ℱ ((n : ℝ) / 576) p) -
          (⨅ f : ↥ℱ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
        200000 * ((d : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (s : ℝ) *
          ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))) +
          Real.log (4 / δ) / (n : ℝ))} := by
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    (transductive_vc_star hd hs_pos hdn hℱ hℱ_ne hf_meas hf_proj_meas hvc hs hP_Y hZ_indep hZ_law
      hδ0 hδ1)

section ExistentialForm

universe u v

/-- Existential universal-constant formulation matching Proposition 4 of the source paper (`c =
200000`, `c₁ = 1 / 576`). -/
theorem transductive_vc_star_exists :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧
      ∀ {Ω : Type u} {𝒳 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
        {n d s : ℕ}, 1 ≤ d → 1 ≤ s → d ≤ n →
        ∀ {ℱ : Set (𝒳 → ℝ)}, IsBinaryClass ℱ → ℱ.Nonempty →
          (∀ f ∈ ℱ, Measurable f) →
          (∀ v : Fin (2 * n) → Bool,
            MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ}) →
          HasBinaryVCDimLe ℱ d → HasStarNumberLe ℱ s →
        ∀ {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P], (∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) →
        ∀ {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ},
          iIndepFun Z μ → (∀ i, HasLaw (Z i) P μ) →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let RStar : ℝ := ⨅ f : ↥ℱ, populationRisk P f.1
        ENNReal.ofReal (1 - δ) ≤ μ {ω | let p := splitSampleZ Z ω
          let X₂ₙ := splitCovariates p
          let fHat := qAggEstimator (c₁ * (n : ℝ)) (uniformSampleProjectionPrior ℱ X₂ₙ)
            (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor X₂ₙ)
          empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) fHat -
              (⨅ f : ↥ℱ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
            c * ((d : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (s : ℝ) *
              ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))) +
              Real.log (4 / δ) / (n : ℝ))} :=
  ⟨200000, 1 / 576, by norm_num, by norm_num,
    fun {_ _ _ _ n _ _} hd hs_pos hdn {_} hℱ hℱ_ne hf_meas hf_proj_meas hvc hs
        {_} _ hP_Y {_ _} hZ_indep hZ_law {_} hδ0 hδ1 ↦ by
      dsimp only
      rw [show (1 / 576 : ℝ) * (n : ℝ) = (n : ℝ) / 576 by ring]
      exact transductive_vc_star hd hs_pos hdn hℱ hℱ_ne hf_meas hf_proj_meas hvc hs hP_Y hZ_indep
        hZ_law hδ0 hδ1⟩

end ExistentialForm

/-- Exact-dimension specialization of `transductive_vc_star`: when `binaryVCDim ℱ = d` and
`starNumber ℱ = s` with $1 \le d \le n$, `binaryVCDim_le_starNumber` automatically yields
$1 \le s$. -/
theorem transductive_vc_star_exact {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d s : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_meas : ∀ f ∈ ℱ, Measurable f)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (hvc : binaryVCDim ℱ = (d : ℕ∞)) (hs : starNumber ℱ = (s : ℕ∞))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1)
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let RStar : ℝ := ⨅ f : ↥ℱ, populationRisk P f.1
    ENNReal.ofReal (1 - δ) ≤ μ {ω | let p := splitSampleZ Z ω
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (sampleProjectionQAgg ℱ ((n : ℝ) / 576) p) -
          (⨅ f : ↥ℱ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
        200000 * ((d : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (s : ℝ) *
          ((n : ℝ) * RStar / (d : ℝ) + Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)))) +
          Real.log (4 / δ) / (n : ℝ))} := by
  have hvc_le : HasBinaryVCDimLe ℱ d := binaryVCDim_le_coe_iff.mp hvc.le
  have hs_le : HasStarNumberLe ℱ s := starNumber_le_coe_iff.mp hs.le
  have hd_le_s : d ≤ s := by
    have hcoe : (d : ℕ∞) ≤ (s : ℕ∞) := by
      calc (d : ℕ∞) = binaryVCDim ℱ := hvc.symm
        _ ≤ starNumber ℱ := binaryVCDim_le_starNumber ℱ
        _ = (s : ℕ∞) := hs
    exact WithTop.coe_le_coe.mp hcoe
  exact transductive_vc_star hd (hd.trans hd_le_s) hdn hℱ hℱ_ne hf_meas hf_proj_meas hvc_le hs_le
    hP_Y hZ_indep hZ_law hδ0 hδ1

/-- **Concrete benchmark and joint non-vacuity witness for Proposition 4**: the integer threshold
class `intThresholds = {x ↦ 1(x ≥ t) : t ∈ ℤ}` (`d = 1`, `s = 2`) under the point-mass
distribution $P = \delta_{(0, 0)}$ satisfies every hypothesis of `transductive_vc_star_exact`
simultaneously, achieving $R(f^\star) = 0$ and the star-number bound with $d = 1$, $s = 2$. -/
theorem intThresholds_transductive_vc_star {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    let P : Measure (ℤ × ℝ) := Measure.dirac ((0 : ℤ), (0 : ℝ))
    let Ω := Fin (2 * n) → ℤ × ℝ
    let μ : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ P
    let Z : Fin (2 * n) → Ω → ℤ × ℝ := fun i ω ↦ ω i
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω; let X₂ₙ := splitCovariates p
      let fHat := qAggEstimator ((n : ℝ) / 576) (uniformSampleProjectionPrior intThresholds X₂ₙ)
        (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor X₂ₙ)
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) fHat -
          (⨅ f : ↥intThresholds, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
        200000 * ((1 : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) *
          Real.log (Real.exp 1 * (n : ℝ))) + Real.log (4 / δ) / (n : ℝ))} := by
  dsimp only
  let P : Measure (ℤ × ℝ) := Measure.dirac ((0 : ℤ), (0 : ℝ))
  let Ω := Fin (2 * n) → ℤ × ℝ
  let μ : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ P
  let Z : Fin (2 * n) → Ω → ℤ × ℝ := fun i ω ↦ ω i
  have hℱ_ne : intThresholds.Nonempty := ⟨intThreshold 0, intThreshold_mem_intThresholds 0⟩
  have : Nonempty ↥intThresholds := ⟨⟨intThreshold 0, intThreshold_mem_intThresholds 0⟩⟩
  have hcnt : intThresholds.Countable := by
    have h_eq : intThresholds = Set.range intThreshold := by
      ext f; constructor
      · rintro ⟨t, hf⟩; exact ⟨t, funext fun x ↦ (hf x).symm⟩
      · rintro ⟨t, rfl⟩; exact intThreshold_mem_intThresholds t
    rw [h_eq]
    exact Set.countable_range intThreshold
  have hf_meas : ∀ f ∈ intThresholds, Measurable f := fun f _ ↦ measurable_of_countable f
  have hf_proj_meas := measurableSet_sampleProjection_of_countable isBinaryClass_intThresholds
    hcnt hf_meas (n := n)
  have hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1 := by
    have h_set : MeasurableSet {a : ℤ × ℝ | ¬(a.2 = 0 ∨ a.2 = 1)} :=
      (((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).preimage
        measurable_snd).compl
    rw [ae_iff]
    dsimp only [P]
    rw [Measure.dirac_apply' _ h_set]
    simp
  have hZ_indep : iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_law (i : Fin (2 * n)) : HasLaw (Z i) P μ :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 * n) ↦ P) i).map_eq⟩
  have hRStar_zero : (⨅ f : ↥intThresholds, populationRisk P f.1) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun f ↦ populationRisk_nonneg P f.1)
    have h0 : intThreshold 1 0 = 0 := rfl
    have h1 : populationRisk P (intThreshold 1) = 0 := by
      rw [populationRisk_def, integral_dirac, h0]; norm_num
    exact (ciInf_le ⟨0, by rintro _ ⟨f, rfl⟩; exact populationRisk_nonneg P f.1⟩
      ⟨intThreshold 1, intThreshold_mem_intThresholds 1⟩).trans_eq h1
  have hmain := transductive_vc_star_exact (n := n) (d := 1) (s := 2) le_rfl hn
    isBinaryClass_intThresholds hℱ_ne hf_meas hf_proj_meas binaryVCDim_intThresholds
    starNumber_intThresholds hP_Y hZ_indep hZ_law hδ0 hδ1
  dsimp only at hmain
  simp_rw [sampleProjectionQAgg_def, hRStar_zero] at hmain
  simpa using hmain

/-- **Non-degenerate noisy joint-hypothesis witness for Proposition 4**: on the integer
threshold class `intThresholds` (`d = 1`, `s = 2`) and the 3-atom noisy distribution
$P = \frac{1}{4}\delta_{(0, 0)} + \frac{1}{4}\delta_{(0, 1)} + \frac{1}{2}\delta_{(1, 1)}$
on $\mathbb{Z} \times \{0, 1\}$, we have $R(f^\star) = \frac{1}{4} > 0$, all hypotheses of
`transductive_vc_star_exact` hold simultaneously, and the bound holds with probability $\ge 1 -
\delta$. -/
theorem intThresholds_transductive_vc_star_nondegenerate {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P : Measure (ℤ × ℝ) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (0 : ℝ)) +
        ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (1 : ℝ)) +
        ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℤ), (1 : ℝ))
    let Ω := Fin (2 * n) → ℤ × ℝ
    let μ : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ P
    let Z : Fin (2 * n) → Ω → ℤ × ℝ := fun i ω ↦ ω i
    (⨅ f : ↥intThresholds, populationRisk P f.1) = (1 / 4 : ℝ) ∧
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω; let X₂ₙ := splitCovariates p
      let fHat := qAggEstimator ((n : ℝ) / 576) (uniformSampleProjectionPrior intThresholds X₂ₙ)
        (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (sampleVecPredictor X₂ₙ)
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) fHat -
          (⨅ f : ↥intThresholds, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f.1) ≤
        200000 * ((1 : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) *
          ((n : ℝ) * (1 / 4 : ℝ) + Real.log (Real.exp 1 * (n : ℝ)))) +
          Real.log (4 / δ) / (n : ℝ))} := by
  dsimp only
  let P : Measure (ℤ × ℝ) :=
    ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (0 : ℝ)) +
      ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (1 : ℝ)) +
      ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℤ), (1 : ℝ))
  let Ω := Fin (2 * n) → ℤ × ℝ
  let μ : Measure Ω := Measure.pi fun _ : Fin (2 * n) ↦ P
  let Z : Fin (2 * n) → Ω → ℤ × ℝ := fun i ω ↦ ω i
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have h_int_P (g : ℤ × ℝ → ℝ) :
      ∫ z, g z ∂P = (1 / 4 : ℝ) * g (0, 0) + (1 / 4 : ℝ) * g (0, 1) + (1 / 2 : ℝ) * g (1, 1) := by
    have h1 : Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (0 : ℝ))) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
    have h2 : Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (1 : ℝ))) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
    have h3 : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℤ), (1 : ℝ))) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
    rw [show P = (ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (0 : ℝ)) +
        ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℤ), (1 : ℝ))) +
        ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℤ), (1 : ℝ)) from rfl,
      integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp [smul_eq_mul]
  have h_popRisk_eval (f : ℤ → ℝ) :
      populationRisk P f =
        (1 / 4 : ℝ) * (f 0 - 0) ^ 2 + (1 / 4 : ℝ) * (f 0 - 1) ^ 2 +
          (1 / 2 : ℝ) * (f 1 - 1) ^ 2 := by
    rw [populationRisk_def, h_int_P]
  have hℱ_ne : intThresholds.Nonempty := ⟨intThreshold 0, intThreshold_mem_intThresholds 0⟩
  have : Nonempty ↥intThresholds := ⟨⟨intThreshold 0, intThreshold_mem_intThresholds 0⟩⟩
  have hcnt : intThresholds.Countable := by
    have h_eq : intThresholds = Set.range intThreshold := by
      ext f; constructor
      · rintro ⟨t, hf⟩; exact ⟨t, funext fun x ↦ (hf x).symm⟩
      · rintro ⟨t, rfl⟩; exact intThreshold_mem_intThresholds t
    rw [h_eq]; exact Set.countable_range intThreshold
  have hf_meas : ∀ f ∈ intThresholds, Measurable f := fun f _ ↦ measurable_of_countable f
  have hf_proj_meas := measurableSet_sampleProjection_of_countable isBinaryClass_intThresholds
    hcnt hf_meas (n := n)
  have hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1 := by
    have h_set : MeasurableSet {a : ℤ × ℝ | ¬(a.2 = 0 ∨ a.2 = 1)} :=
      (((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).preimage
        measurable_snd).compl
    rw [ae_iff]
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ h_set]
    simp
  have hZ_indep : iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_law (i : Fin (2 * n)) : HasLaw (Z i) P μ :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 * n) ↦ P) i).map_eq⟩
  have hRStar_eq : (⨅ f : ↥intThresholds, populationRisk P f.1) = (1 / 4 : ℝ) := by
    refine le_antisymm ?_ (le_ciInf fun f ↦ ?_)
    · have h0 : intThreshold 1 0 = 0 := rfl
      have h1 : intThreshold 1 1 = 1 := rfl
      have hr : populationRisk P (intThreshold 1) = (1 / 4 : ℝ) := by
        rw [h_popRisk_eval, h0, h1]; norm_num
      exact (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact populationRisk_nonneg P g.1⟩
        ⟨intThreshold 1, intThreshold_mem_intThresholds 1⟩).trans_eq hr
    · rw [h_popRisk_eval]
      have hbin : f.1 0 = 0 ∨ f.1 0 = 1 := isBinaryClass_intThresholds f.1 f.2 0
      have hfirst : (1 / 4 : ℝ) * (f.1 0 - 0) ^ 2 + (1 / 4 : ℝ) * (f.1 0 - 1) ^ 2 = 1 / 4 := by
        rcases hbin with h0 | h0 <;> rw [h0] <;> norm_num
      linarith [sq_nonneg (f.1 1 - 1)]
  have hmain := transductive_vc_star_exact (n := n) (d := 1) (s := 2) le_rfl hn
    isBinaryClass_intThresholds hℱ_ne hf_meas hf_proj_meas binaryVCDim_intThresholds
    starNumber_intThresholds hP_Y hZ_indep hZ_law hδ0 hδ1
  dsimp only at hmain
  simp_rw [sampleProjectionQAgg_def, hRStar_eq] at hmain
  exact ⟨hRStar_eq, by simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hmain⟩

end MainProposition4

end Papers.arxiv_2306_17151
