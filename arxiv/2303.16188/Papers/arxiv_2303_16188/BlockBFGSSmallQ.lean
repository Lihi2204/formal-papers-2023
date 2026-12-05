module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSRegimeBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-`q` Polynomial Box Criterion for Randomized Block BFGS/DFP Coverage

This module provides the small-`q` (`γ ≤ √3 * √q`) polynomial box criterion establishing
`bfgsBound2` in `Papers.arxiv_2303_16188.BlockBFGSCoverage`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.bfgsBound2_small_q_of_box`: polynomial box criterion for `bfgsBound2`
  on small-`q` regimes using `γ ≤ √3 * √q` and `1 / d ≤ q`.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): quantitative small-`q` regime
  verification for the four-variable
  invariant.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_16188

private lemma small_q_Y_bound {d k_exp : ℕ} {ρ U_bar η₀ K_U sd_lo cr_lo C2 sC2_hi ek_lo : ℝ}
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hη₀ : 1 ≤ η₀) (hη₀_pos : 0 < η₀)
    (hk_exp : 1 ≤ k_exp) (hρ_pos : 0 < ρ) (h1ρ_pos : 0 < 1 - ρ) (hU_pos : 0 < U_bar)
    (hC2_pos : 0 < C2) (hsC2_pos : 0 < sC2_hi) (hsC2_sq : C2 ≤ sC2_hi ^ 2)
    (hsd_pos : 0 < sd_lo) (hsd_le : sd_lo ≤ √(d : ℝ))
    (hek_pos : 0 < ek_lo) (hek_le : ek_lo ≤ (2718 / 1000 : ℝ) ^ k_exp)
    (hr_pos : 0 < 1 - cr_lo * (1 / η₀)) (hρ_le_r : ρ ≤ 1 - cr_lo * (1 / η₀))
    (hKU_div : K_U / U_bar ≤ C2 * ((d : ℝ) * η₀ / ρ ^ 2)) :
    (ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) *
      ((if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) * (1 - ρ)) ≤
      2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
        (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) := by
  have hk1 : (0 : ℝ) ≤ (k_exp : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k_exp : ℝ) := by exact_mod_cast hk_exp
    linarith only [this]
  split_ifs with hKU
  · simp only [zero_mul, mul_zero]; positivity
  · rw [div_mul_cancel₀ _ h1ρ_pos.ne']
    have hKU_pos : 0 < K_U / U_bar := div_pos (lt_of_lt_of_le hU_pos (le_of_not_ge hKU)) hU_pos
    have hsq_eq : C2 * ((d : ℝ) * η₀ / ρ ^ 2) = (√C2 * √((d : ℝ) * η₀) / ρ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hC2_pos.le, Real.sq_sqrt (by positivity)]; ring
    have hlog1 : Real.log (K_U / U_bar) ≤ 2 * Real.log (√C2 * √((d : ℝ) * η₀) / ρ) := by
      have h := Real.log_le_log hKU_pos hKU_div
      rw [hsq_eq, Real.log_pow] at h; simpa using h
    have hlog2 : Real.log (√C2 * √((d : ℝ) * η₀) / ρ) ≤
        ((k_exp : ℝ) - 1) + sC2_hi * (√(d : ℝ) * η₀ / ρ) / ek_lo := by
      have h := log_le_nat_sub_one_add_div_exp (by positivity : 0 < √C2 * √((d : ℝ) * η₀) / ρ)
        k_exp
      have hsC2 : √C2 ≤ sC2_hi := Real.sqrt_le_iff.mpr ⟨hsC2_pos.le, hsC2_sq⟩
      have hsq_le_d : √((d : ℝ) * η₀) ≤ √(d : ℝ) * η₀ := by
        rw [Real.sqrt_mul hd_pos.le]
        have h1 : 1 ≤ √η₀ := Real.one_le_sqrt.mpr hη₀
        exact mul_le_mul_of_nonneg_left (by nlinarith only [Real.mul_self_sqrt hη₀_pos.le, h1])
          (Real.sqrt_nonneg _)
      have hnum : √C2 * √((d : ℝ) * η₀) / ρ ≤ sC2_hi * (√(d : ℝ) * η₀ / ρ) := by
        rw [show sC2_hi * (√(d : ℝ) * η₀ / ρ) = sC2_hi * (√(d : ℝ) * η₀) / ρ by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hsC2 hsq_le_d (Real.sqrt_nonneg _) hsC2_pos.le) hρ_pos.le
      have hdiv := div_le_div₀ (by positivity) hnum hek_pos (hek_le.trans (exp_nat_ge_pow k_exp))
      linarith only [h, hdiv]
    have hlog12 : Real.log (K_U / U_bar) ≤
        2 * (((k_exp : ℝ) - 1) + sC2_hi * (√(d : ℝ) * η₀ / ρ) / ek_lo) := by
      linarith only [hlog1, hlog2]
    have hprod : (ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) * Real.log (K_U / U_bar) ≤
        2 * ((k_exp : ℝ) - 1) * (ρ ^ 2 * (1 / η₀) ^ 2 / √(d : ℝ)) +
          (2 * sC2_hi / ek_lo) * ρ * (1 / η₀) := by
      refine (mul_le_mul_of_nonneg_left hlog12 (by positivity)).trans_eq ?_
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hη₀_pos.ne', hρ_pos.ne', hek_pos.ne']
    have hmon1 : 2 * ((k_exp : ℝ) - 1) * (ρ ^ 2 * (1 / η₀) ^ 2 / √(d : ℝ)) ≤
        2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo := by
      rw [show 2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo =
          2 * ((k_exp : ℝ) - 1) * ((1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ_pos.le hρ_le_r 2) (sq_nonneg _))
        hsd_pos hsd_le) (by linarith only [hk1])
    have hmon2 : (2 * sC2_hi / ek_lo) * ρ * (1 / η₀) ≤
        (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le_r (by positivity))
        (by positivity)
    linarith only [hprod, hmon1, hmon2]

private lemma small_q_gt3_bound {d d_min k_exp : ℕ}
    {q γ W_inv ρ L0 U_bar η₀ Vss Y s3_hi sd_lo g_hi w_hi cr_lo u_exp sC2_hi ek_lo : ℝ}
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_min_pos : (0 : ℝ) < (d_min : ℝ))
    (hη₀_pos : 0 < η₀) (hsq_pos : 0 < √q) (hdsq_ge : √(d : ℝ) ≤ (d : ℝ) * √q)
    (hs3_pos : 0 < s3_hi) (hsd_pos : 0 < sd_lo) (hsd_le : sd_lo ≤ √(d : ℝ))
    (h1g_pos : 0 < 1 - g_hi) (hW_nn : 0 ≤ W_inv) (hw_le : W_inv ≤ w_hi)
    (hcr_pos : 0 < cr_lo) (h1ρ_pos : 0 < 1 - ρ) (h1ρ_eta : cr_lo ≤ (1 - ρ) * η₀)
    (hρ_pos : 0 < ρ) (hL0_pos : 0 < L0) (hL0_le : L0 ≤ 1733 / (10000 * (d_min : ℝ)))
    (hu_exp_pos : 0 < u_exp) (hU_pos : 0 < U_bar)
    (hU_le : U_bar ≤ u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q))
    (hVss_nn : 0 ≤ Vss)
    (hVss_le : Vss ≤ (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * (ρ * (1 / η₀)))
    (hγ_le_s3 : γ ≤ s3_hi * √q)
    (hY_nn : 0 ≤ Y) (hr_pos : 0 < 1 - cr_lo * (1 / η₀)) (hρ_le_r : ρ ≤ 1 - cr_lo * (1 / η₀))
    (hY_bound : (ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) * (Y * (1 - ρ)) ≤
      2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
        (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀)) :
    γ * (((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀) ≤
      ((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi *
        (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * u_exp * (1733 / 10000) * s3_hi /
        cr_lo) * ((2 * (k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
          (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀)) := by
  have hstep1 : γ * (((1 + L0 / 2) * W_inv / √q) *
      (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀) ≤
      (s3_hi * √q) * (((1 + L0 / 2) * W_inv / √q) *
        ((2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * (ρ * (1 / η₀)) *
          (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q)) * (Y + 1 / (1 - ρ))) / η₀) := by
    refine mul_le_mul hγ_le_s3 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (by positivity)) hη₀_pos.le) (by positivity) (by positivity)
    rw [show Vss * (U_bar * Y + U_bar / (1 - ρ)) = Vss * U_bar * (Y + 1 / (1 - ρ)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hVss_le hU_le hU_pos.le (by positivity))
      (by positivity)
  have hstep2 : (s3_hi * √q) * (((1 + L0 / 2) * W_inv / √q) *
        ((2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * (ρ * (1 / η₀)) *
          (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q)) * (Y + 1 / (1 - ρ))) / η₀) =
      ((1 + L0 / 2) * W_inv * (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * u_exp *
        (1733 / 10000) * s3_hi / ((1 - ρ) * η₀)) * (√(d : ℝ) / ((d : ℝ) * √q)) *
        ((ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) * (Y * (1 - ρ)) + ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) := by
    field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne', hη₀_pos.ne', hsq_pos.ne', h1ρ_pos.ne']
  have hw_nn : 0 ≤ w_hi := hW_nn.trans hw_le
  have hfac12 : ((1 + L0 / 2) * W_inv * (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) *
        u_exp * (1733 / 10000) * s3_hi / ((1 - ρ) * η₀)) * (√(d : ℝ) / ((d : ℝ) * √q)) ≤
      (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi *
        (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * u_exp * (1733 / 10000) * s3_hi /
        cr_lo := by
    refine (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr hdsq_ge)).trans
      (div_le_div₀ (by positivity) ?_ hcr_pos h1ρ_eta)
    have ha : (1 + L0 / 2) * W_inv ≤ (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi :=
      mul_le_mul (by linarith only [hL0_le]) hw_le hW_nn (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (by positivity)) hu_exp_pos.le) (by norm_num)) hs3_pos.le
  have hstep3 : ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2) ≤
      (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo := by
    rw [show ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2) = ρ ^ 2 * (1 / η₀) ^ 2 / √(d : ℝ) by
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ_pos.le hρ_le_r 2) (sq_nonneg _))
      hsd_pos hsd_le
  refine hstep1.trans ?_; rw [hstep2]
  refine mul_le_mul hfac12 ?_ (by positivity) (by positivity)
  have : 2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
      (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo =
      (2 * (k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo := by ring
  linarith only [hY_bound, hstep3, this]

/-- Small-`q` polynomial box criterion establishing `bfgsBound2` for `q ≤ q_hi` using
`γ ≤ √3 * √q` and `1 / d ≤ q`. -/
theorem bfgsBound2_small_q_of_box {d k d_min k_exp : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hk_exp : 1 ≤ k_exp)
    (q_hi s3_hi sd_lo g_hi w_hi cr_lo u_exp vcap_hi C2 sC2_hi ek_lo : ℝ)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ q_hi)
    (hs3_pos : 0 < s3_hi) (hs3_sq : 3 ≤ s3_hi ^ 2)
    (hsd_pos : 0 < sd_lo) (hsd_sq : sd_lo ^ 2 ≤ (d_min : ℝ))
    (hg_nn : 0 ≤ g_hi) (hg_lt : g_hi < 1) (hg_sq : 3 * q_hi ≤ g_hi ^ 2)
    (hw_le : bfgsWInv d η₀ ≤ w_hi) (hcr_pos : 0 < cr_lo)
    (hcr_le : cr_lo / η₀ ≤ 1 - bfgsRho d η₀)
    (hbetaC : (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2 < 1)
    (hE_le : (1733 / 10000 : ℝ) / (2 * sd_lo * cr_lo) ≤ 1)
    (hu_exp : let E : ℝ := (1733 / 10000) / (2 * sd_lo * cr_lo)
      1 + E + E ^ 2 / 2 + E ^ 3 / 6 + E ^ 4 / 24 + E ^ 5 / 100 ≤ u_exp)
    (hek_pos : 0 < ek_lo) (hek_le : ek_lo ≤ (2718 / 1000 : ℝ) ^ k_exp)
    (hvcap : g_hi + (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) / (d_min : ℝ) ≤ vcap_hi)
    (hC2_1 : 1 / (d_min : ℝ) ≤ C2)
    (hC2_2 : (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * vcap_hi /
      (1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2) ≤ C2)
    (hsC2_pos : 0 < sC2_hi) (hsC2_sq : C2 ≤ sC2_hi ^ 2)
    (hpoly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * cL / 2
      let vss_c : ℝ := 2 * s3_hi * u_exp * cL / (1 - g_hi)
      let c_t1 : ℝ := s3_hi * cL / sd_lo
      let c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * cL / (1 - g_hi)
      let c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * cL * s3_hi / cr_lo
      let r : ℝ := 1 - cr_lo * x
      let base_half : ℝ := 1 / 2 - x / 2 + (cL / (d_min : ℝ)) * x ^ 2
      let gt1 : ℝ := c_t1 * r * x ^ 2
      let gt2 : ℝ := c_t2 * r * x * (1 - x + (2 * cL / (d_min : ℝ)) * x ^ 2)
      let gt3 : ℝ := c_t3 * ((2 * (k_exp : ℝ) - 1) * r ^ 2 * x ^ 2 / sd_lo +
        (2 * sC2_hi / ek_lo) * r * x)
      let g_sum : ℝ := (gt1 + gt2 + gt3) / (1 - beta_C_hi)
      let pm1 : ℝ := cL / (4 * (d_min : ℝ)) * r * x ^ 2
      let pm2 : ℝ := (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * cL /
        (4 * (1 - beta_C_hi)) * r * x
      (1 + L0_hi / 2) * w_hi * (g_hi * base_half + g_sum + (pm1 + pm2)) ≤ 1) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    let ρ := bfgsRho d η₀
    let L0 := bfgsL0 d η₀
    let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
    bfgsBound2 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) ρ L0 U_bar η₀ := by
  intro q ρ L0 U_bar
  set γ := whitenedProjL2Coeff d k L μ / √q
  set W_inv := bfgsWInv d η₀
  have hd_min_r : (2 : ℝ) ≤ (d_min : ℝ) := by exact_mod_cast hd_min
  have hd_le_r : (d_min : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hd_min_pos : (0 : ℝ) < (d_min : ℝ) := by linarith only [hd_min_r]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith only [hd_min_pos, hd_le_r]
  have hη₀_pos : 0 < η₀ := by linarith only [hη₀]
  have hq_ge_inv : 1 / (d : ℝ) ≤ q := one_div_d_le_q hd hk_lt hμ hμL
  have hdq_ge1 : 1 ≤ (d : ℝ) * q := by
    have := mul_le_mul_of_nonneg_left hq_ge_inv hd_pos.le
    rwa [mul_one_div_cancel hd_pos.ne'] at this
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge_inv
  have hq_lt1 : q < 1 := q_lt_one_cov hk_pos hk_lt hμ hμL
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  have hq_le_sq : q ≤ √q := by
    have h1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq_lt1.le
    nlinarith only [Real.mul_self_sqrt hq_pos.le, h1, hsq_pos]
  have hsd_le : sd_lo ≤ √(d : ℝ) := Real.le_sqrt_of_sq_le (hsd_sq.trans hd_le_r)
  have hdsq_ge : √(d : ℝ) ≤ (d : ℝ) * √q := by
    have h2 : √(d : ℝ) ≤ √((d : ℝ) ^ 2 * q) :=
      Real.sqrt_le_sqrt (by nlinarith only [hdq_ge1, hd_pos])
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le] at h2
  have hdsq_ge_sd : sd_lo ≤ (d : ℝ) * √q := hsd_le.trans hdsq_ge
  have hs3_ge : √3 ≤ s3_hi := Real.sqrt_le_iff.mpr ⟨hs3_pos.le, hs3_sq⟩
  have hγ_nn : 0 ≤ γ := gamma_nonneg_cov hμ hμL
  have hγ_sq : γ ≤ √3 * √q := gamma_le_sqrt_three_mul_sqrt_q hd hk_pos hk_lt hμ hμL
  have hγ_le_s3 : γ ≤ s3_hi * √q := hγ_sq.trans (mul_le_mul_of_nonneg_right hs3_ge hsq_pos.le)
  have hγ_le : γ ≤ g_hi := by
    refine hγ_sq.trans ?_
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_iff.mpr ⟨hg_nn, by linarith only [hq_le, hg_sq]⟩
  have hγ_lt : γ < 1 := hγ_le.trans_lt hg_lt
  have h1g_pos : 0 < 1 - g_hi := sub_pos.mpr hg_lt
  have h1g_le : 1 - g_hi ≤ 1 - γ := by linarith only [hγ_le]
  have hW_ge : 1 ≤ W_inv := bfgsWInv_ge_one hd hη₀
  have hW_nn : 0 ≤ W_inv := by linarith only [hW_ge]
  have hw_pos : 0 < w_hi := lt_of_lt_of_le zero_lt_one (hW_ge.trans hw_le)
  have hρ_pos : 0 < ρ := bfgsRho_pos hd hη₀
  have hρ_lt : ρ < 1 := bfgsRho_lt_one hη₀
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hL0_pos : 0 < L0 := bfgsL0_pos hd hη₀
  have hL0_deta : L0 * ((d : ℝ) * η₀) ≤ 1733 / 10000 := bfgsL0_mul_d_eta_le hd hη₀
  have hL0_le : L0 ≤ 1733 / (10000 * (d_min : ℝ)) := by
    have h1 : L0 ≤ (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) :=
      (le_div_iff₀ (by positivity)).mpr hL0_deta
    exact h1.trans ((div_le_div_of_nonneg_left (by norm_num) hd_min_pos
      (by nlinarith only [hd_le_r, hη₀, hd_pos])).trans_eq (by ring))
  have hbetaC_le : (1 + L0 / 2) * L0 / (2 * q) ≤
      (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2 := by
    rw [show (1 + L0 / 2) * L0 / (2 * q) =
        (1 + L0 / 2) * (L0 * ((d : ℝ) * η₀)) / (2 * ((d : ℝ) * q) * η₀) by
      field_simp [hd_pos.ne', hq_pos.ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity) (mul_le_mul (by linarith only [hL0_le]) hL0_deta
      (by positivity) (by positivity)) (by norm_num) (by nlinarith only [hdq_ge1, hη₀])
  have hbetaU_le : (1 + L0 / 2) * L0 / (2 * √q) ≤ (1 + L0 / 2) * L0 / (2 * q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hq_le_sq])
  refine bfgsBound2_of_no_min hd hq_pos hγ_nn hγ_lt hW_nn hρ_pos hL0_pos
    (hbetaC_le.trans_lt hbetaC) ((hbetaU_le.trans hbetaC_le).trans_lt hbetaC) ?_
  have h1bC_pos : 0 < 1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2 :=
    sub_pos.mpr hbetaC
  have h1bC_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2 ≤
      1 - (1 + L0 / 2) * L0 / (2 * q) := by linarith only [hbetaC_le]
  have h1bU_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2 ≤
      1 - (1 + L0 / 2) * L0 / (2 * √q) := by linarith only [hbetaU_le, hbetaC_le]
  have h1ρ_eta : cr_lo ≤ (1 - ρ) * η₀ := (div_le_iff₀ hη₀_pos).mp hcr_le
  have hE_bound : L0 * ρ / (2 * √q * (1 - ρ)) ≤ (1733 / 10000 : ℝ) / (2 * sd_lo * cr_lo) := by
    rw [show L0 * ρ / (2 * √q * (1 - ρ)) =
        (L0 * ((d : ℝ) * η₀)) * ρ / (2 * ((d : ℝ) * √q) * ((1 - ρ) * η₀)) by
      field_simp [hd_pos.ne', hsq_pos.ne', h1ρ_pos.ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity)
      ((mul_le_of_le_one_right (by positivity) hρ_lt.le).trans hL0_deta) (by positivity)
      (mul_le_mul (by linarith only [hdsq_ge_sd]) h1ρ_eta hcr_pos.le (by positivity))
  have hu_exp_ge : Real.exp (L0 * ρ / (2 * √q * (1 - ρ))) ≤ u_exp :=
    (Real.exp_le_exp.mpr hE_bound).trans
      ((exp_le_taylor_five_cov (by positivity) hE_le).trans hu_exp)
  have hu_exp_pos : 0 < u_exp := (Real.exp_pos _).trans_le hu_exp_ge
  have hU_ge : ρ * L0 / √q ≤ U_bar := by
    dsimp [U_bar]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : 0 ≤ L0 * ρ / (2 * √q * (1 - ρ)))) (by positivity)
  have hU_pos : 0 < U_bar := lt_of_lt_of_le (by positivity) hU_ge
  have hU_le : U_bar ≤ u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q) := by
    dsimp [U_bar]
    have h1 : ρ * L0 / √q ≤ ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q) := by
      rw [show ρ * L0 / √q = ρ * (L0 * ((d : ℝ) * η₀)) / ((d : ℝ) * η₀ * √q) by
        field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne']]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_deta hρ_pos.le)
        (by positivity)
    exact (mul_le_mul h1 hu_exp_ge (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hx_le1 : 1 / η₀ ≤ 1 := (div_le_one hη₀_pos).mpr hη₀
  have hρ_le_r : ρ ≤ 1 - cr_lo * (1 / η₀) := by
    have : cr_lo * (1 / η₀) ≤ 1 - ρ := by rwa [mul_one_div]
    linarith only [this]
  have hr_pos : 0 < 1 - cr_lo * (1 / η₀) := hρ_pos.trans_le hρ_le_r
  have h2L0_le1 : 2 * L0 ≤ 1 := by
    have : L0 ≤ (1733 / 10000 : ℝ) / 2 :=
      hL0_le.trans ((show (1733 : ℝ) / (10000 * (d_min : ℝ)) =
        (1733 / 10000) / (d_min : ℝ) by ring) ▸
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_min_r)
    linarith only [this]
  have hd_eta_sub : 0 ≤ (d : ℝ) * (η₀ - 1) := mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀)
  dsimp only
  set V1 := γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
  set Vss := 2 * (d : ℝ) * γ * U_bar / (1 - γ)
  have hV1_nn : 0 ≤ V1 := by dsimp [V1]; positivity
  have hVss_nn : 0 ≤ Vss := by dsimp [Vss]; positivity
  have hV1_le : V1 ≤ g_hi * ((d : ℝ) * η₀) := by
    dsimp [V1]; exact mul_le_mul hγ_le (by nlinarith only [h2L0_le1, hd_pos]) (by positivity) hg_nn
  have hVss_le : Vss ≤ (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * (ρ * (1 / η₀)) := by
    dsimp [Vss]
    have h1 : γ * U_bar ≤ (s3_hi * √q) * (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q)) :=
      mul_le_mul hγ_le_s3 hU_le hU_pos.le (by positivity)
    rw [show 2 * (d : ℝ) * γ * U_bar / (1 - γ) = 2 * (d : ℝ) * (γ * U_bar) / (1 - γ) by ring]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
      h1g_pos h1g_le).trans_eq ?_
    field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne', h1g_pos.ne']
  have hVcap_le : V1 + Vss ≤ vcap_hi * ((d : ℝ) * η₀) := by
    have hVss2 : Vss ≤ ((2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) / (d_min : ℝ)) *
        ((d : ℝ) * η₀) := by
      refine hVss_le.trans ?_
      rw [show (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * (ρ * (1 / η₀)) =
          ((2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * ρ / ((d : ℝ) * η₀ ^ 2)) *
            ((d : ℝ) * η₀) by field_simp [hd_pos.ne', hη₀_pos.ne']]
      have hη2 : (1 : ℝ) ≤ η₀ ^ 2 := one_le_pow₀ hη₀
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (by positivity) hρ_lt.le) hd_min_pos
        (by nlinarith only [hd_le_r, hη2, hd_pos])) (by positivity)
    have hsum : V1 + Vss ≤ (g_hi + (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) /
        (d_min : ℝ)) * ((d : ℝ) * η₀) := by linarith only [hV1_le, hVss2]
    exact hsum.trans (mul_le_mul_of_nonneg_right hvcap (by positivity))
  have hvcap_nn : 0 ≤ vcap_hi := (by positivity : 0 ≤ g_hi + _).trans hvcap
  have hKU_div := bfgsBound2_KU_div_le hd_pos hd_min_pos hd_le_r zero_lt_one hη₀ hq_pos hW_nn
    hw_le hρ_pos hρ_lt hL0_pos hL0_le hU_ge (add_nonneg hV1_nn hVss_nn) hvcap_nn hVcap_le
    h1bC_pos h1bU_le (by simpa only [mul_one] using hC2_1) hC2_2
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by positivity) hC2_1
  set K_U := max (L0 / √q) ((1 + L0 / 2) * W_inv * (V1 + Vss) * L0 /
    (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))))
  set Y := if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)
  have hY_nn : 0 ≤ Y := by
    dsimp [Y]; split_ifs with hKU
    · exact le_rfl
    · exact div_nonneg (Real.log_nonneg ((one_le_div hU_pos).mpr (le_of_not_ge hKU))) h1ρ_pos.le
  have hY_bound : (ρ ^ 2 / (√(d : ℝ) * η₀ ^ 2)) * (Y * (1 - ρ)) ≤
      2 * ((k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
        (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) :=
    small_q_Y_bound hd_pos hη₀ hη₀_pos hk_exp hρ_pos h1ρ_pos hU_pos hC2_pos hsC2_pos hsC2_sq
      hsd_pos hsd_le hek_pos hek_le hr_pos hρ_le_r hKU_div
  have hbase_half : ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) ≤
      1 / 2 - (1 / η₀) / 2 + ((1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by
    rw [show ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) =
        1 / 2 - (1 / η₀) / 2 + ((L0 * ((d : ℝ) * η₀)) / (d : ℝ)) * (1 / η₀) ^ 2 by
      field_simp [hd_pos.ne', hη₀_pos.ne']]
    have := div_le_div₀ (by positivity) hL0_deta hd_min_pos hd_le_r
    linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (1 / η₀))]
  have hgt1 : γ * ((ρ * L0 / q) / η₀) ≤
      (s3_hi * (1733 / 10000) / sd_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hγ_le_s3 (by positivity : 0 ≤ (ρ * L0 / q) / η₀)
    have h2 : (s3_hi * √q) * ((ρ * L0 / q) / η₀) =
        s3_hi * (L0 * ((d : ℝ) * η₀)) / ((d : ℝ) * √q) * ρ * (1 / η₀) ^ 2 := by
      have hsq_div : √q / q = 1 / √q := by
        rw [div_eq_div_iff hq_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hq_pos.le]
      calc (s3_hi * √q) * ((ρ * L0 / q) / η₀) =
            (√q / q) * (s3_hi * ρ * L0 / η₀) := by ring
        _ = (1 / √q) * (s3_hi * ρ * L0 / η₀) := by rw [hsq_div]
        _ = s3_hi * (L0 * ((d : ℝ) * η₀)) / ((d : ℝ) * √q) * ρ * (1 / η₀) ^ 2 := by
            field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne']
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL0_deta hs3_pos.le)
        hsd_pos hdsq_ge_sd) hρ_le_r hρ_pos.le (by positivity)) (sq_nonneg _)))
  have hgt2 : γ * (((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀) ≤
      ((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * 3 * u_exp * (1733 / 10000) /
        (1 - g_hi)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) *
        (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) := by
    have hγ2_le : γ ^ 2 / q ≤ 3 := by
      rw [div_le_iff₀ hq_pos]
      have := pow_le_pow_left₀ hγ_nn hγ_sq 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hq_pos.le] at this; exact this
    have hV1_x : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ≤
        (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀) := by
      have hm := mul_le_mul_of_nonneg_right hbase_half (by positivity : 0 ≤ 2 * (d : ℝ) * η₀)
      rw [div_mul_cancel₀ _ (by positivity)] at hm
      have hring : (1 / 2 - 1 / η₀ / 2 + (1733 / 10000) / (d_min : ℝ) * (1 / η₀) ^ 2) *
          (2 * (d : ℝ) * η₀) =
          (1 - 1 / η₀ + 2 * (1733 / 10000) / (d_min : ℝ) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀) := by
        ring
      linarith only [hm, hring]
    have hfac_nn : 0 ≤ 1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by
      have h2 : 0 ≤ (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by positivity
      linarith only [hx_le1, h2]
    have hstep1 : γ * (((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀) ≤
        ((1 + L0 / 2) * W_inv * (γ ^ 2 / q) * u_exp * (1733 / 10000) / (1 - g_hi)) * ρ *
          (1 / η₀) * (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) := by
      have hsub : γ * (((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀) ≤
          γ * (((1 + L0 / 2) * W_inv / √q) * (γ * ((1 - 1 / η₀ +
            (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀)) *
            ((u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * √q)) / (1 - g_hi))) / η₀) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (by dsimp [V1]; exact mul_le_mul_of_nonneg_left hV1_x hγ_nn)
            (div_le_div₀ (by positivity) hU_le h1g_pos h1g_le) (by positivity) (by positivity))
          (by positivity)) hη₀_pos.le) hγ_nn
      refine hsub.trans_eq ?_
      field_simp [hd_pos.ne', hη₀_pos.ne', hq_pos.ne', h1g_pos.ne', hsq_pos.ne']
      rw [show (√q) ^ 2 = q by exact Real.sq_sqrt hq_pos.le]
    refine hstep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul (by linarith only [hL0_le]) hw_le hW_nn (by positivity)) hγ2_le
          (by positivity) (by positivity)) hu_exp_pos.le) (by norm_num)) h1g_pos.le)
        hρ_le_r hρ_pos.le (by positivity)) (by positivity)) hfac_nn)
  have hgt3 : γ * (((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀) ≤
      ((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi *
        (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * u_exp * (1733 / 10000) * s3_hi /
        cr_lo) * ((2 * (k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
          (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀)) :=
    small_q_gt3_bound hd_pos hd_min_pos hη₀_pos hsq_pos hdsq_ge hs3_pos hsd_pos hsd_le h1g_pos
      hW_nn hw_le hcr_pos h1ρ_pos h1ρ_eta hρ_pos hL0_pos hL0_le hu_exp_pos hU_pos hU_le hVss_nn
      hVss_le hγ_le_s3 hY_nn hr_pos hρ_le_r hY_bound
  have hpm1 : (ρ * L0 / q) / (4 * (d : ℝ) * η₀) ≤
      (1733 / 10000) / (4 * (d_min : ℝ)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) ^ 2 := by
    rw [show (ρ * L0 / q) / (4 * (d : ℝ) * η₀) =
        (L0 * ((d : ℝ) * η₀)) / (4 * ((d : ℝ) * q) * (d : ℝ)) * ρ * (1 / η₀) ^ 2 by
      field_simp [hd_pos.ne', hq_pos.ne', hη₀_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div₀ (by positivity) hL0_deta (by positivity)
        (by nlinarith only [hdq_ge1, hd_le_r, hd_pos])) hρ_le_r hρ_pos.le (by positivity))
      (sq_nonneg _)
  have hpm2 : (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
      (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000) /
        (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2)) *
        (1 - cr_lo * (1 / η₀)) * (1 / η₀) := by
    have hp : (1 + L0 / 2) * W_inv / √q ≤
        (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi / √q :=
      div_le_div_of_nonneg_right (mul_le_mul (by linarith only [hL0_le]) hw_le hW_nn
        (by positivity)) hsq_pos.le
    have hU_r : U_bar ≤ u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / ((d : ℝ) * η₀ * √q) :=
      hU_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_le_r hu_exp_pos.le) (by norm_num)) (by positivity))
    have h1 := mul_le_mul (mul_le_mul hp hVcap_le (add_nonneg hV1_nn hVss_nn) (by positivity))
      hU_r hU_pos.le (by positivity)
    have h2 : (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
        (((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000)) /
          (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2) *
            ((d : ℝ) * q))) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) := by
      refine (div_le_div_of_nonneg_right (div_le_div₀ (by positivity) h1 h1bC_pos h1bC_le)
        (by positivity)).trans_eq ?_
      set A := (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi
      set B := u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000)
      set D := 1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2
      have hD : D ≠ 0 := h1bC_pos.ne'
      have hsq2 : (√q) ^ 2 = q := Real.sq_sqrt hq_pos.le
      calc A / √q * (vcap_hi * ((d : ℝ) * η₀)) * (B / ((d : ℝ) * η₀ * √q)) / D /
              (4 * (d : ℝ) * η₀)
          = A * vcap_hi * B / (4 * D * ((d : ℝ) * (√q) ^ 2) * η₀) := by
            field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne', hD]
        _ = (A * vcap_hi * u_exp * (1733 / 10000) / (4 * D * ((d : ℝ) * q))) *
              (1 - cr_lo * (1 / η₀)) * (1 / η₀) := by
            rw [hsq2]; dsimp [B]; field_simp [hd_pos.ne', hη₀_pos.ne', hq_pos.ne', hD]
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [hdq_ge1, h1bC_pos])) hr_pos.le) (by positivity))
  have hpm1_nn : 0 ≤ (1733 / 10000) / (4 * (d_min : ℝ)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hr_pos.le) (sq_nonneg _)
  have hpm2_nn : 0 ≤ (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * vcap_hi * u_exp *
      (1733 / 10000) / (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2)) *
      (1 - cr_lo * (1 / η₀)) * (1 / η₀) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hvcap_nn)
      hu_exp_pos.le) (by norm_num)) (mul_nonneg (by norm_num) h1bC_pos.le)) hr_pos.le)
      (by positivity)
  have hphi_max : max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
      (1733 / 10000) / (4 * (d_min : ℝ)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) ^ 2 +
        (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000) /
          (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * (1733 / 10000) / 2)) *
          (1 - cr_lo * (1 / η₀)) * (1 / η₀) := by
    rcases le_total (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) with h | h
    · rw [max_eq_right h]; exact hpm2.trans (le_add_of_nonneg_left hpm1_nn)
    · rw [max_eq_left h]; exact hpm1.trans (le_add_of_nonneg_right hpm2_nn)
  have hg_sum_eq : γ * (((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
      (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀) =
    (γ * ((ρ * L0 / q) / η₀) +
      γ * (((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀) +
      γ * (((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀)) /
      (1 - (1 + L0 / 2) * L0 / (2 * q)) := by ring
  have h1g_γ : 0 < 1 - γ := h1g_pos.trans_le h1g_le
  have hgt1_nn : 0 ≤ (s3_hi * (1733 / 10000) / sd_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) ^ 2 :=
    (mul_nonneg hγ_nn (div_nonneg (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le)
      hη₀_pos.le)).trans hgt1
  have hgt2_nn : 0 ≤ ((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi * 3 * u_exp *
      (1733 / 10000) / (1 - g_hi)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) *
      (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) :=
    (mul_nonneg hγ_nn (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn)
      hsq_pos.le) (mul_nonneg hV1_nn (div_nonneg hU_pos.le h1g_γ.le))) hη₀_pos.le)).trans hgt2
  have hgt3_nn : 0 ≤ ((1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi *
      (2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)) * u_exp * (1733 / 10000) * s3_hi /
      cr_lo) * ((2 * (k_exp : ℝ) - 1) * (1 - cr_lo * (1 / η₀)) ^ 2 * (1 / η₀) ^ 2 / sd_lo +
        (2 * sC2_hi / ek_lo) * (1 - cr_lo * (1 / η₀)) * (1 / η₀)) :=
    (mul_nonneg hγ_nn (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn)
      hsq_pos.le) (mul_nonneg hVss_nn (add_nonneg (mul_nonneg hU_pos.le hY_nn)
        (div_nonneg hU_pos.le h1ρ_pos.le)))) hη₀_pos.le)).trans hgt3
  have hg_sum := hg_sum_eq.trans_le (div_le_div₀ (add_nonneg (add_nonneg hgt1_nn hgt2_nn) hgt3_nn)
    (add_le_add (add_le_add hgt1 hgt2) hgt3) h1bC_pos h1bC_le)
  have hpref_out : (1 + ρ * L0 / 2) * W_inv ≤
      (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi :=
    mul_le_mul (by nlinarith only [hρ_lt, hL0_pos, hL0_le]) hw_le hW_nn (by positivity)
  have hdiv : ((1 + ρ * L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
        (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
        (1 - (1 + L0 / 2) * L0 / (2 * q)))) +
      max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / 2)) / (2 * (d : ℝ) * η₀) ≤ 1 := by
    have hsplit : ∀ P A B M : ℝ,
        (P * (γ * (A + 2 * (d : ℝ) * B) + M / 2)) / (2 * (d : ℝ) * η₀) =
        P * (γ * (A / (2 * (d : ℝ) * η₀)) + γ * (B / η₀) + M / (4 * (d : ℝ) * η₀)) := by
      intro P A B M; field_simp [hd_pos.ne', hη₀_pos.ne']; ring
    rw [hsplit]
    have hhp := hpoly (1 / η₀) (by positivity) hx_le1
    dsimp only at hhp
    have hL0_eq : (1733 / 10000 : ℝ) / (d_min : ℝ) = 1733 / (10000 * (d_min : ℝ)) := by ring
    rw [hL0_eq] at hhp
    have h1b_nn : 0 ≤ 1 - (1 + L0 / 2) * L0 / (2 * q) := (h1bC_pos.trans_le h1bC_le).le
    have hmax_nn : 0 ≤ max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) :=
      le_max_of_le_left (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le)
    have hbase_nn : 0 ≤ ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) :=
      div_nonneg (add_nonneg (mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀))
        (mul_nonneg (mul_nonneg zero_le_two hd_pos.le) hL0_pos.le))
        (mul_nonneg (mul_nonneg zero_le_two hd_pos.le) hη₀_pos.le)
    have hbase_g : γ * (((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀)) ≤
        g_hi * (1 / 2 - (1 / η₀) / 2 + ((1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) :=
      mul_le_mul hγ_le hbase_half hbase_nn hg_nn
    have htail_nn : 0 ≤ ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
        (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀ :=
      div_nonneg (div_nonneg (add_nonneg (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le)
        (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn) hsq_pos.le)
          (add_nonneg (mul_nonneg hV1_nn (div_nonneg hU_pos.le h1g_γ.le))
            (mul_nonneg hVss_nn (add_nonneg (mul_nonneg hU_pos.le hY_nn)
              (div_nonneg hU_pos.le h1ρ_pos.le)))))) h1b_nn) hη₀_pos.le
    have hinner_nn : 0 ≤ γ * (((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀)) +
        γ * (((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
          (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
          (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀) +
        max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
          (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) :=
      add_nonneg (add_nonneg (mul_nonneg hγ_nn hbase_nn) (mul_nonneg hγ_nn htail_nn))
        (div_nonneg hmax_nn (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hη₀_pos.le))
    have hpref_nn : 0 ≤ (1 + (1733 / (10000 * (d_min : ℝ))) / 2) * w_hi := by positivity
    refine (mul_le_mul hpref_out (add_le_add (add_le_add hbase_g hg_sum) hphi_max) hinner_nn
      hpref_nn).trans ?_
    exact le_trans (le_of_eq (by ring)) hhp
  exact (div_le_one (by positivity)).mp hdiv

end Papers.arxiv_2303_16188
