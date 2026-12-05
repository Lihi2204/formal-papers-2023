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

public import Papers.arxiv_2303_16188.BlockBFGSInvariant
public import Papers.arxiv_2303_16188.ProjectorGeometry

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regime-Box Criteria for Randomized Block BFGS/DFP Parameter Coverage

This module provides the parametric analytical box criteria used to establish complete
parameter-space coverage of the closed-form invariants `bfgsBound0`, `bfgsBound1`, and
`bfgsBound2` in `Papers.arxiv_2303_16188.BlockBFGSCoverage`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.exp_le_taylor_five_cov`, `one_div_d_le_q`, `q_lt_one_cov`,
  `gamma_nonneg_cov`, `bfgsL0_mul_d_eta_le`, `gamma_le_sqrt_three_mul_sqrt_q`: basic parameter
  and small-`q` contraction bounds.
- `Papers.arxiv_2303_16188.bfgsBound1_of_box`: rational box criterion for `bfgsBound1`.
- `Papers.arxiv_2303_16188.bfgsBound2_of_box`,
  `Papers.arxiv_2303_16188.bfgsBound2_small_q_of_box`: polynomial box criteria for
  `bfgsBound2`.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): quantitative box criteria
  verifying the four-variable invariant
  across all admissible parameter regimes.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_16188

/-! ### 1. Basic Parameter and Small-`q` Contraction Bounds -/

/-- Fifth-order Taylor upper bound for `Real.exp` on `[0, 1]`. -/
theorem exp_le_taylor_five_cov {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h; linarith

private lemma one_le_condNumber_cov {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ condNumber L μ := by
  rw [condNumber_def]; exact (one_le_div hμ).mpr hμL

/-- Lower bound `1 / d ≤ 1 - k / (d * condNumber L μ)` for `2 ≤ d`, `k < d`, `0 < μ ≤ L`. -/
theorem one_div_d_le_q {d k : ℕ} {L μ : ℝ} (hd : 2 ≤ d) (hk_lt : k < d)
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 / (d : ℝ) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) := by
  have hϰ : 1 ≤ condNumber L μ := one_le_condNumber_cov hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hkd : (k : ℝ) ≤ (d : ℝ) - 1 := by
    have : k + 1 ≤ d := hk_lt
    have h' : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hfrac : (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    refine div_le_div₀ (by linarith) hkd hd_pos ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hϰ hd_pos.le
  have hsub : 1 - ((d : ℝ) - 1) / (d : ℝ) = 1 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
  linarith

/-- Strict upper bound `1 - k / (d * condNumber L μ) < 1` for `0 < k < d`, `0 < μ ≤ L`. -/
theorem q_lt_one_cov {d k : ℕ} {L μ : ℝ} (hk_pos : 0 < k) (hk_lt : k < d)
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_trans hk_pos hk_lt)
  have hϰ_pos : 0 < condNumber L μ := zero_lt_one.trans_le (one_le_condNumber_cov hμ hμL)
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have : 0 < (k : ℝ) / ((d : ℝ) * condNumber L μ) := by positivity
  linarith

/-- Nonnegativity of `whitenedProjL2Coeff d k L μ / √q`. -/
theorem gamma_nonneg_cov {d k : ℕ} {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ whitenedProjL2Coeff d k L μ / √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) :=
  div_nonneg (whitenedProjL2Coeff_nonneg d k hμ hμL) (Real.sqrt_nonneg _)

/-- Rational upper bound `bfgsL0 d η₀ * (d * η₀) ≤ 1733 / 10000`. -/
theorem bfgsL0_mul_d_eta_le {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    bfgsL0 d η₀ * ((d : ℝ) * η₀) ≤ 1733 / 10000 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hη_pos : 0 < η₀ := by linarith
  rw [bfgsL0_def,
    show Real.log 2 / (4 * (d : ℝ) * η₀) * ((d : ℝ) * η₀) = Real.log 2 / 4 by
      field_simp [hd_pos.ne', hη_pos.ne']]
  linarith [log_two_lt_upper]

/-- Small-`q` contraction ratio bound `γ ≤ √3 * √q`. -/
theorem gamma_le_sqrt_three_mul_sqrt_q {d k : ℕ} {L μ : ℝ}
    (hd : 2 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    whitenedProjL2Coeff d k L μ / √q ≤ √3 * √q := by
  intro q
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hϰ : 1 ≤ condNumber L μ := one_le_condNumber_cov hμ hμL
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) (one_div_d_le_q hd hk_lt hμ hμL)
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  rcases le_or_gt (1 / 3 : ℝ) q with hq_ge | hq_lt
  · have h1 : whitenedProjL2Coeff d k L μ / √q ≤ 1 := by
      rw [div_le_one hsq_pos, whitenedProjL2Coeff_def]; exact min_le_left _ _
    have h2 : (1 : ℝ) ≤ √3 * √q := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h1.trans h2
  · rw [div_le_iff₀ hsq_pos,
      show √3 * √q * √q = √3 * q by rw [mul_assoc, Real.mul_self_sqrt hq_pos.le]]
    rw [whitenedProjL2Coeff_def]
    refine (min_le_right _ _).trans ?_
    set u : ℝ := ((d - k : ℕ) : ℝ) / (d : ℝ)
    have hdk_ge : (1 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - k)
    have hu_eq : u = 1 - (k : ℝ) / (d : ℝ) := by
      dsimp [u]; rw [Nat.cast_sub hk_lt.le]; field_simp [hd_pos.ne']
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    set s : ℝ := 1 / √(condNumber L μ)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_le1 : s ≤ 1 := by
      dsimp [s]; rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
      simpa using Real.sqrt_le_sqrt hϰ
    have hs_sq : s ^ 2 = 1 / condNumber L μ := by
      dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hq_eq : q = u + (1 - u) * (1 - s ^ 2) := by
      dsimp [q]; rw [hu_eq, hs_sq]; field_simp [hd_pos.ne', (by linarith : 0 < condNumber L μ).ne']
      ring
    have hu_le_q : u ≤ q := by
      have h1mu_nn : 0 ≤ 1 - u := by
        rw [hu_eq]
        have : (0 : ℝ) ≤ (k : ℝ) / (d : ℝ) := by positivity
        linarith
      have : 0 ≤ (1 - u) * (1 - s ^ 2) := mul_nonneg h1mu_nn (by nlinarith)
      linarith
    have h1mu : 2 / 3 ≤ 1 - u := by linarith
    have hA_le : ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2)) ≤
        3 * u ^ 2 := by
      rw [show 3 * u ^ 2 = (3 * ((d - k : ℕ) : ℝ) ^ 2) / (d : ℝ) ^ 2 by dsimp [u]; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) ≤ 3 * ((d - k : ℕ) : ℝ) ^ 2 := by
        nlinarith
      have h2 : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 2) := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsqrtA : √(((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))) ≤
        √3 * u := by
      calc _ ≤ √(3 * u ^ 2) := Real.sqrt_le_sqrt hA_le
        _ = √3 * u := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hu_nn]
    have hrw_eq : rhoWielandt L μ = (1 - s) / (1 + s) := by
      rw [rhoWielandt_def]; dsimp [s]
      have hsq : 0 < √(condNumber L μ) := Real.sqrt_pos.mpr (by linarith)
      field_simp [hsq.ne']
    have hrw_le : rhoWielandt L μ ≤ 1 - s ^ 2 := by
      rw [hrw_eq, div_le_iff₀ (by linarith)]
      have : (1 - s ^ 2) * (1 + s) - (1 - s) = (1 - s) * s * (2 + s) := by ring
      nlinarith
    have hsqrt3_ge : (3 / 2 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hterm2 : rhoWielandt L μ ≤ √3 * ((1 - u) * (1 - s ^ 2)) := by
      have : 1 ≤ √3 * (1 - u) := by nlinarith
      exact hrw_le.trans (by nlinarith [show 0 ≤ 1 - s ^ 2 by nlinarith])
    rw [hq_eq]; linarith

/-! ### 2. Rational Box Criterion for `bfgsBound1` -/

private lemma convex_quad_le_max {A x_lo x_hi x M : ℝ} (hA : 0 ≤ A)
    (hx_lo : x_lo ≤ x) (hx_hi : x ≤ x_hi)
    (h1 : 1 - x_lo + A * x_lo ^ 2 ≤ M) (h2 : 1 - x_hi + A * x_hi ^ 2 ≤ M) :
    1 - x + A * x ^ 2 ≤ M := by
  rcases (hx_lo.trans hx_hi).eq_or_lt with heq | hlt
  · have : x = x_lo := le_antisymm (hx_hi.trans_eq heq.symm) hx_lo
    rwa [this]
  · set t := (x - x_lo) / (x_hi - x_lo)
    have hL : 0 < x_hi - x_lo := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_lo) hL.le
    have ht1 : t ≤ 1 := (div_le_one hL).mpr (by linarith only [hx_hi, hlt])
    have hid : (1 - t) * (1 - x_lo + A * x_lo ^ 2) + t * (1 - x_hi + A * x_hi ^ 2) -
        (1 - x + A * x ^ 2) = A * (x - x_lo) * (x_hi - x) := by
      dsimp [t]; field_simp [hL.ne']; ring
    have hnn : 0 ≤ A * (x - x_lo) * (x_hi - x) :=
      mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hx_lo)) (sub_nonneg.mpr hx_hi)
    have hcomb : (1 - t) * (1 - x_lo + A * x_lo ^ 2) + t * (1 - x_hi + A * x_hi ^ 2) ≤ M := by
      nlinarith only [ht0, ht1, h1, h2]
    linarith only [hid, hnn, hcomb]

private lemma dim_eta_bounds {d d_min : ℕ} {η_lo η₀ : ℝ}
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hη_lo_ge : 1 ≤ η_lo) (hη₀ : 1 ≤ η₀) :
    (2 : ℝ) ≤ (d_min : ℝ) ∧ (d_min : ℝ) ≤ (d : ℝ) ∧ (0 : ℝ) < (d_min : ℝ) ∧
      (0 : ℝ) < (d : ℝ) ∧ 0 < η_lo ∧ 0 < η₀ := by
  have hd_min_r : (2 : ℝ) ≤ (d_min : ℝ) := by exact_mod_cast hd_min
  have hd_le_r : (d_min : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  exact ⟨hd_min_r, hd_le_r, by linarith only [hd_min_r], by linarith only [hd_min_r, hd_le_r],
    by linarith only [hη_lo_ge], by linarith only [hη₀]⟩

private lemma bfgsBound1_psi_le {d d_min T : ℕ} {q γ W_inv ρ L0 η₀ : ℝ}
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hη₀ : 1 ≤ η₀) (hT : 1 ≤ T)
    (hγ_nn : 0 ≤ γ) (hW_ge : 1 ≤ W_inv) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hL0_pos : 0 < L0) (hL0_deta : L0 * ((d : ℝ) * η₀) ≤ 1733 / 10000)
    {q_lo g_hi η_lo x_lo w_hi cr_lo rho_hi S_pre theta C_psi : ℝ}
    (hq_lo_pos : 0 < q_lo) (hq_ge : q_lo ≤ q) (hγ_le : γ ≤ g_hi)
    (hη_lo_ge : 1 ≤ η_lo) (hη_ge : η_lo ≤ η₀) (hx_lo_le : x_lo ≤ 1 / η₀)
    (hw_le : W_inv ≤ w_hi) (hcr_pos : 0 < cr_lo) (hcr_le : cr_lo / η₀ ≤ 1 - ρ)
    (hL0_le : L0 ≤ 1733 / (10000 * (d_min : ℝ) * η_lo))
    (h1b_pos : 0 < 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo))
    (h1b_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) ≤
      1 - (1 + L0 / 2) * L0 / (2 * q))
    (hρ_le : ρ ≤ rho_hi) (hrho_ne : rho_hi ≠ q_lo) (hS_pre_nn : 0 ≤ S_pre)
    (hS_pre : (rho_hi / q_lo) * (((rho_hi / q_lo) ^ (T - 1) - 1) / (rho_hi / q_lo - 1)) ≤ S_pre)
    (htheta_ge : 2 * (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi *
      (1733 / 10000) * rho_hi ^ (T - 1) /
      (q_lo * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * cr_lo) ≤ theta)
    (hC_pos : 0 < C_psi)
    (hC1 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC2 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC3 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      theta * C_psi ≤ C_psi)
    (hC4 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      theta * C_psi ≤ C_psi) :
    let pre := ∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1)
    let K2 := ((1 + L0 / 2) * W_inv * γ * (C_psi * (d : ℝ) * η₀) / q) * L0 /
      (ρ * (1 - (1 + L0 / 2) * L0 / (2 * q)))
    (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ)) ≤ C_psi * (d : ℝ) * η₀ := by
  intro pre K2
  obtain ⟨hd_min_r, hd_le_r, hd_min_pos, hd_pos, hη_lo_pos, hη₀_pos⟩ :=
    dim_eta_bounds hd_min hd_ge hη_lo_ge hη₀
  have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_ge
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have h1ρ_eta : cr_lo ≤ (1 - ρ) * η₀ := (div_le_iff₀ hη₀_pos).mp hcr_le
  have hrho_hi_pos : 0 < rho_hi := hρ_pos.trans_le hρ_le
  have h1b_act : 0 < 1 - (1 + L0 / 2) * L0 / (2 * q) := h1b_pos.trans_le h1b_le
  have hx_hi : 1 / η₀ ≤ 1 / η_lo := div_le_div_of_nonneg_left zero_le_one hη_lo_pos hη_ge
  have hpre_le : pre ≤ L0 * S_pre := by
    dsimp [pre]; rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hL0_pos.le
    refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (div_nonneg hρ_pos.le hq_pos.le)
      (div_le_div₀ hrho_hi_pos.le hρ_le hq_lo_pos hq_ge) _).trans ?_
    have hr_ne1 : rho_hi / q_lo ≠ 1 := fun h ↦ hrho_ne ((div_eq_one_iff_eq hq_lo_pos.ne').mp h)
    have hsum : ∑ j ∈ Finset.range (T - 1), (rho_hi / q_lo) ^ (j + 1) =
        (rho_hi / q_lo) * (((rho_hi / q_lo) ^ (T - 1) - 1) / (rho_hi / q_lo - 1)) := by
      simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hr_ne1]
    rw [hsum]; exact hS_pre
  have hbase_pre : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * pre ≤
      (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η₀) ^ 2) *
        ((d : ℝ) * η₀) := by
    have h1 : (d : ℝ) * (η₀ - 1) = (1 - 1 / η₀) * ((d : ℝ) * η₀) := by field_simp [hη₀_pos.ne']
    have h2 : 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * pre ≤ 2 * (d : ℝ) * L0 * (1 + S_pre) := by
      nlinarith only [hpre_le, hd_pos]
    have h3 : 2 * (d : ℝ) * L0 * (1 + S_pre) ≤
        ((2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀) := by
      have heq : 2 * (d : ℝ) * L0 * (1 + S_pre) =
          (2 * (L0 * ((d : ℝ) * η₀)) / (d : ℝ)) * (1 + S_pre) *
            ((1 / η₀) ^ 2 * ((d : ℝ) * η₀)) := by
        field_simp [hd_pos.ne', hη₀_pos.ne']
      rw [heq, show (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η₀) ^ 2 *
          ((d : ℝ) * η₀) = (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) *
          ((1 / η₀) ^ 2 * ((d : ℝ) * η₀)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div₀ (by positivity) (by linarith only [hL0_deta]) hd_min_pos hd_le_r)
        (by linarith only [hS_pre_nn])) (by positivity)
    linarith only [h1, h2, h3]
  have htail1 : 2 * (d : ℝ) * ((L0 / q) * ρ ^ T / (1 - ρ)) ≤
      (2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo)) *
        ((d : ℝ) * η₀) := by
    have heq : 2 * (d : ℝ) * ((L0 / q) * ρ ^ T / (1 - ρ)) =
        (2 * (L0 * ((d : ℝ) * η₀)) * ρ ^ T / ((d : ℝ) * q * ((1 - ρ) * η₀) * η₀)) *
          ((d : ℝ) * η₀) := by
      field_simp [hd_pos.ne', hq_pos.ne', h1ρ_pos.ne', hη₀_pos.ne']
    rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine div_le_div₀ (by positivity)
      (mul_le_mul (by linarith only [hL0_deta]) (pow_le_pow_left₀ hρ_pos.le hρ_le T)
        (pow_nonneg hρ_pos.le T) (by positivity)) (by positivity) ?_
    exact mul_le_mul (mul_le_mul (mul_le_mul hd_le_r hq_ge hq_lo_pos.le hd_pos.le)
      h1ρ_eta hcr_pos.le (by positivity)) hη_ge hη_lo_pos.le (by positivity)
  have htail2 : 2 * (d : ℝ) * (K2 * ρ ^ T / (1 - ρ)) ≤ theta * C_psi * ((d : ℝ) * η₀) := by
    have hw_nn : 0 ≤ w_hi := (zero_le_one.trans hW_ge).trans hw_le
    have hg_nn : 0 ≤ g_hi := hγ_nn.trans hγ_le
    have hT_eq : ρ ^ T = ρ * ρ ^ (T - 1) := by
      conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
    have heq : 2 * (d : ℝ) * (K2 * ρ ^ T / (1 - ρ)) =
        (2 * (1 + L0 / 2) * W_inv * γ * (L0 * ((d : ℝ) * η₀)) * ρ ^ (T - 1) /
          (q * (1 - (1 + L0 / 2) * L0 / (2 * q)) * ((1 - ρ) * η₀))) * C_psi * ((d : ℝ) * η₀) := by
      dsimp [K2]; rw [hT_eq]
      field_simp [hρ_pos.ne', hq_pos.ne', h1b_act.ne', h1ρ_pos.ne', hη₀_pos.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC_pos.le) (by positivity)
    refine le_trans ?_ htheta_ge
    refine div_le_div₀ (by positivity) ?_ (by positivity)
      (mul_le_mul (mul_le_mul hq_ge h1b_le h1b_pos.le hq_pos.le) h1ρ_eta hcr_pos.le (by positivity))
    have h1 : 2 * (1 + L0 / 2) * W_inv ≤
        2 * (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi :=
      mul_le_mul (by linarith only [hL0_le]) hw_le (by positivity) (by positivity)
    have h2 : 2 * (1 + L0 / 2) * W_inv * γ * (L0 * ((d : ℝ) * η₀)) ≤
        2 * (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi * (1733 / 10000) :=
      mul_le_mul (mul_le_mul h1 hγ_le hγ_nn (by positivity)) hL0_deta (by positivity)
        (by positivity)
    exact mul_le_mul h2 (pow_le_pow_left₀ hρ_pos.le hρ_le (T - 1))
      (pow_nonneg hρ_pos.le _) (by positivity)
  have hB1 := convex_quad_le_max (A := (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre))
    (M := C_psi - 2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo))
    (by positivity) hx_lo_le hx_hi (by linarith only [hC1]) (by linarith only [hC2])
  have hB2 := convex_quad_le_max (A := (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre))
    (M := C_psi - theta * C_psi) (by positivity) hx_lo_le hx_hi
    (by linarith only [hC3]) (by linarith only [hC4])
  have hmul1 : ((1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η₀) ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo)) *
      ((d : ℝ) * η₀) ≤ C_psi * ((d : ℝ) * η₀) :=
    mul_le_mul_of_nonneg_right (by linarith only [hB1]) (by positivity)
  have hmul2 : ((1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η₀) ^ 2) +
      theta * C_psi) * ((d : ℝ) * η₀) ≤ C_psi * ((d : ℝ) * η₀) :=
    mul_le_mul_of_nonneg_right (by linarith only [hB2]) (by positivity)
  have hsplit : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ)) =
      ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * pre) +
        2 * (d : ℝ) * (max (L0 / q) K2 * ρ ^ T / (1 - ρ)) := by ring
  rw [hsplit]
  rcases le_total (L0 / q) K2 with h | h
  · rw [max_eq_right h]; linarith only [hbase_pre, htail2, hmul2]
  · rw [max_eq_left h]; linarith only [hbase_pre, htail1, hmul1]

private lemma bfgsBound1_core {d d_min T : ℕ} {q γ W_inv ρ L0 η₀ : ℝ}
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hη₀ : 1 ≤ η₀) (hT : 1 ≤ T)
    (hγ_nn : 0 ≤ γ) (hW_ge : 1 ≤ W_inv) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hL0_pos : 0 < L0) (hL0_deta : L0 * ((d : ℝ) * η₀) ≤ 1733 / 10000)
    {q_lo g_hi η_lo x_lo w_hi cr_lo rho_hi S_pre theta C_psi : ℝ}
    (hq_lo_pos : 0 < q_lo) (hq_ge : q_lo ≤ q) (hg_nn : 0 ≤ g_hi) (hγ_le : γ ≤ g_hi)
    (hη_lo_ge : 1 ≤ η_lo) (hη_ge : η_lo ≤ η₀) (hx_lo_le : x_lo ≤ 1 / η₀)
    (hw_le : W_inv ≤ w_hi) (hcr_pos : 0 < cr_lo) (hcr_le : cr_lo / η₀ ≤ 1 - ρ)
    (hbeta_lt : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) < 1)
    (hrho_hi_ge : 1 - cr_lo * x_lo ≤ rho_hi) (hrho_ne : rho_hi ≠ q_lo)
    (hS_pre_nn : 0 ≤ S_pre)
    (hS_pre : (rho_hi / q_lo) * (((rho_hi / q_lo) ^ (T - 1) - 1) / (rho_hi / q_lo - 1)) ≤ S_pre)
    (htheta_ge : 2 * (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi *
      (1733 / 10000) * rho_hi ^ (T - 1) /
      (q_lo * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * cr_lo) ≤ theta)
    (hC_pos : 0 < C_psi)
    (hC1 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC2 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC3 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      theta * C_psi ≤ C_psi)
    (hC4 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      theta * C_psi ≤ C_psi)
    (hfin1 : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
      (g_hi * C_psi + (1733 / 10000) * rho_hi /
        (2 * q_lo * (d_min : ℝ) ^ 2 * η_lo ^ 2)) ≤ 2)
    (hfin2 : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
      (g_hi * C_psi + (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi * C_psi *
        (1733 / 10000) / (2 * q_lo *
          (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
            (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) *
          (d_min : ℝ) * η_lo)) ≤ 2) :
    bfgsBound1 d q γ W_inv ρ L0 η₀ := by
  rw [bfgsBound1_def]
  obtain ⟨hd_min_r, hd_le_r, hd_min_pos, hd_pos, hη_lo_pos, hη₀_pos⟩ :=
    dim_eta_bounds hd_min hd_ge hη_lo_ge hη₀
  have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_ge
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hL0_le : L0 ≤ 1733 / (10000 * (d_min : ℝ) * η_lo) := by
    have h1 : L0 ≤ (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) :=
      (le_div_iff₀ (by positivity)).mpr hL0_deta
    have h2 : (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) ≤ (1733 / 10000) / ((d_min : ℝ) * η_lo) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hd_le_r hη_ge hη_lo_pos.le hd_pos.le)
    exact h1.trans (h2.trans_eq (by ring))
  have hρ_le : ρ ≤ rho_hi := by
    have h1 : cr_lo * (1 / η₀) ≤ 1 - ρ := by rwa [mul_one_div]
    have h2 : cr_lo * x_lo ≤ cr_lo * (1 / η₀) := mul_le_mul_of_nonneg_left hx_lo_le hcr_pos.le
    linarith only [h1, h2, hrho_hi_ge]
  refine ⟨C_psi * (d : ℝ) * η₀, T, by positivity, hT, ?_⟩
  have hbeta_le : (1 + L0 / 2) * L0 / (2 * q) ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) :=
    div_le_div₀ (by positivity) (mul_le_mul (by linarith only [hL0_le]) hL0_le hL0_pos.le
      (by positivity)) (by positivity) (by linarith only [hq_ge])
  have hbeta_C_lt : (1 + L0 / 2) * L0 / (2 * q) < 1 := hbeta_le.trans_lt hbeta_lt
  have h1b_pos : 0 < 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) := sub_pos.mpr hbeta_lt
  have h1b_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) ≤
      1 - (1 + L0 / 2) * L0 / (2 * q) := by linarith only [hbeta_le]
  set pre := ∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1)
  set K2 := ((1 + L0 / 2) * W_inv * γ * (C_psi * (d : ℝ) * η₀) / q) * L0 /
    (ρ * (1 - (1 + L0 / 2) * L0 / (2 * q)))
  have hpre_nn : 0 ≤ pre := Finset.sum_nonneg fun j _ ↦
    mul_nonneg hL0_pos.le (pow_nonneg (div_nonneg hρ_pos.le hq_pos.le) _)
  have hpsi_le : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) *
      (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ)) ≤ C_psi * (d : ℝ) * η₀ :=
    bfgsBound1_psi_le hd_min hd_ge hη₀ hT hγ_nn hW_ge hρ_pos hρ_lt hL0_pos hL0_deta hq_lo_pos
      hq_ge hγ_le hη_lo_ge hη_ge hx_lo_le hw_le hcr_pos hcr_le hL0_le h1b_pos h1b_le hρ_le
      hrho_ne hS_pre_nn hS_pre htheta_ge hC_pos hC1 hC2 hC3 hC4
  have hKC_nn : 0 ≤ max (L0 / q) K2 := le_max_of_le_left (div_nonneg hL0_pos.le hq_pos.le)
  have htail_nn : 0 ≤ max (L0 / q) K2 * ρ ^ T / (1 - ρ) :=
    div_nonneg (mul_nonneg hKC_nn (pow_nonneg hρ_pos.le _)) h1ρ_pos.le
  have hbase_le : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ≤ C_psi * (d : ℝ) * η₀ := by
    have h2_nn : 0 ≤ 2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ)) :=
      mul_nonneg (mul_nonneg zero_le_two hd_pos.le) (add_nonneg hpre_nn htail_nn)
    linarith only [hpsi_le, h2_nn]
  refine ⟨hbase_le, hbeta_C_lt, hpsi_le, ?_⟩
  have hpref : (1 + ρ * L0 / 2) * W_inv ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi :=
    mul_le_mul (by nlinarith only [hρ_lt, hL0_pos, hL0_le]) hw_le (by positivity) (by positivity)
  have hpsi_nn : 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ)) := by
    have : 0 ≤ (d : ℝ) * (η₀ - 1) := mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀)
    positivity
  have hγpsi : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ))) ≤
      g_hi * C_psi * ((d : ℝ) * η₀) :=
    (mul_le_mul hγ_le hpsi_le hpsi_nn hg_nn).trans_eq (by ring)
  have hw_nn : 0 ≤ w_hi := (zero_le_one.trans hW_ge).trans hw_le
  have hrho_nn : 0 ≤ rho_hi := hρ_pos.le.trans hρ_le
  have hkc1 : (L0 / q) * ρ / 2 ≤
      ((1733 / 10000) * rho_hi / (2 * q_lo * (d_min : ℝ) ^ 2 * η_lo ^ 2)) * ((d : ℝ) * η₀) := by
    have heq : (L0 / q) * ρ / 2 =
        ((L0 * ((d : ℝ) * η₀)) * ρ / (2 * q * (d : ℝ) ^ 2 * η₀ ^ 2)) * ((d : ℝ) * η₀) := by
      field_simp [hd_pos.ne', hq_pos.ne', hη₀_pos.ne']
    rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul hL0_deta hρ_le hρ_pos.le (by positivity))
      (by positivity) (mul_le_mul (mul_le_mul (by linarith only [hq_ge])
        (pow_le_pow_left₀ hd_min_pos.le hd_le_r 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ hη_lo_pos.le hη_ge 2) (by positivity) (by positivity))
  have hkc2 : K2 * ρ / 2 ≤
      ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi * C_psi *
        (1733 / 10000) / (2 * q_lo *
          (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
            (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) *
          (d_min : ℝ) * η_lo)) * ((d : ℝ) * η₀) := by
    have heq : K2 * ρ / 2 = ((1 + L0 / 2) * W_inv * γ * C_psi * (L0 * ((d : ℝ) * η₀)) /
        (2 * q * (1 - (1 + L0 / 2) * L0 / (2 * q)) * (d : ℝ) * η₀)) * ((d : ℝ) * η₀) := by
      dsimp [K2]
      field_simp [hρ_pos.ne', hq_pos.ne', (sub_pos.mpr hbeta_C_lt).ne', hd_pos.ne', hη₀_pos.ne']
    rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ha : (1 + L0 / 2) * W_inv ≤
        (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi :=
      mul_le_mul (by linarith only [hL0_le]) hw_le (by positivity) (by positivity)
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul ha hγ_le hγ_nn (by positivity))
        hC_pos.le) hL0_deta (by positivity) (by positivity)) (by positivity)
      (mul_le_mul (mul_le_mul (mul_le_mul (by linarith only [hq_ge]) h1b_le h1b_pos.le
        (by positivity)) hd_le_r hd_min_pos.le (by positivity)) hη_ge hη_lo_pos.le (by positivity))
  have hinner_nn : 0 ≤ γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ))) + max (L0 / q) K2 * ρ / 2 :=
    add_nonneg (mul_nonneg hγ_nn hpsi_nn)
      (div_nonneg (mul_nonneg (le_max_of_le_left (div_nonneg hL0_pos.le hq_pos.le)) hρ_pos.le)
        zero_le_two)
  rcases le_total (L0 / q) K2 with h | h
  · have hinner : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
        2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ))) + max (L0 / q) K2 * ρ / 2 ≤
        (g_hi * C_psi + (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi * C_psi *
          (1733 / 10000) / (2 * q_lo *
            (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
              (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) *
            (d_min : ℝ) * η_lo)) * ((d : ℝ) * η₀) := by
      rw [max_eq_right h] at hγpsi ⊢; linarith only [hγpsi, hkc2]
    calc _ ≤ (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
            ((g_hi * C_psi + (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi *
              C_psi * (1733 / 10000) / (2 * q_lo *
                (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
                  (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) *
                (d_min : ℝ) * η_lo)) * ((d : ℝ) * η₀)) :=
          mul_le_mul hpref hinner hinner_nn (by positivity)
      _ ≤ 2 * ((d : ℝ) * η₀) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfin2 (by positivity)
      _ = 2 * (d : ℝ) * η₀ := by ring
  · have hinner : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
        2 * (d : ℝ) * (pre + max (L0 / q) K2 * ρ ^ T / (1 - ρ))) + max (L0 / q) K2 * ρ / 2 ≤
        (g_hi * C_psi + (1733 / 10000) * rho_hi / (2 * q_lo * (d_min : ℝ) ^ 2 * η_lo ^ 2)) *
          ((d : ℝ) * η₀) := by
      rw [max_eq_left h] at hγpsi ⊢; linarith only [hγpsi, hkc1]
    calc _ ≤ (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
            ((g_hi * C_psi + (1733 / 10000) * rho_hi / (2 * q_lo * (d_min : ℝ) ^ 2 * η_lo ^ 2)) *
              ((d : ℝ) * η₀)) :=
          mul_le_mul hpref hinner hinner_nn (by positivity)
      _ ≤ 2 * ((d : ℝ) * η₀) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfin1 (by positivity)
      _ = 2 * (d : ℝ) * η₀ := by ring

/-- Rational box criterion establishing `bfgsBound1` on a `(d ≥ d_min, q ≥ q_lo, γ ≤ g_hi,
η_lo ≤ η₀, x_lo ≤ 1 / η₀)` region with fixed split index `T ≥ 1`. -/
theorem bfgsBound1_of_box {d k d_min T : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hT : 1 ≤ T)
    (q_lo g_hi η_lo x_lo w_hi cr_lo rho_hi S_pre theta C_psi : ℝ)
    (hq_lo_pos : 0 < q_lo) (hq_ge : q_lo ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hg_nn : 0 ≤ g_hi)
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ g_hi)
    (hη_lo_ge : 1 ≤ η_lo) (hη_ge : η_lo ≤ η₀) (hx_lo_le : x_lo ≤ 1 / η₀)
    (hw_le : bfgsWInv d η₀ ≤ w_hi) (hcr_pos : 0 < cr_lo)
    (hcr_le : cr_lo / η₀ ≤ 1 - bfgsRho d η₀)
    (hbeta_lt : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) < 1)
    (hrho_hi_ge : 1 - cr_lo * x_lo ≤ rho_hi) (hrho_ne : rho_hi ≠ q_lo)
    (hS_pre_nn : 0 ≤ S_pre)
    (hS_pre : (rho_hi / q_lo) * (((rho_hi / q_lo) ^ (T - 1) - 1) / (rho_hi / q_lo - 1)) ≤ S_pre)
    (htheta_ge : 2 * (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi *
      (1733 / 10000) * rho_hi ^ (T - 1) /
      (q_lo * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * cr_lo) ≤ theta)
    (hC_pos : 0 < C_psi)
    (hC1 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC2 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      2 * (1733 / 10000) * rho_hi ^ T / ((d_min : ℝ) * q_lo * cr_lo * η_lo) ≤ C_psi)
    (hC3 : (1 - x_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * x_lo ^ 2) +
      theta * C_psi ≤ C_psi)
    (hC4 : (1 - 1 / η_lo + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 + S_pre) * (1 / η_lo) ^ 2) +
      theta * C_psi ≤ C_psi)
    (hfin1 : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
      (g_hi * C_psi + (1733 / 10000) * rho_hi /
        (2 * q_lo * (d_min : ℝ) ^ 2 * η_lo ^ 2)) ≤ 2)
    (hfin2 : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi *
      (g_hi * C_psi + (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * g_hi * C_psi *
        (1733 / 10000) / (2 * q_lo *
          (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
            (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) *
          (d_min : ℝ) * η_lo)) ≤ 2) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ :=
  bfgsBound1_core hd_min hd_ge hη₀ hT (gamma_nonneg_cov hμ hμL) (bfgsWInv_ge_one hd hη₀)
    (bfgsRho_pos hd hη₀) (bfgsRho_lt_one hη₀) (bfgsL0_pos hd hη₀) (bfgsL0_mul_d_eta_le hd hη₀)
    hq_lo_pos hq_ge hg_nn hγ_le hη_lo_ge hη_ge hx_lo_le hw_le hcr_pos hcr_le hbeta_lt hrho_hi_ge
    hrho_ne hS_pre_nn hS_pre htheta_ge hC_pos hC1 hC2 hC3 hC4 hfin1 hfin2

/-! ### 3. Polynomial Box Criteria for `bfgsBound2` -/

/-- Linearized logarithm upper bound `Real.log u ≤ (k - 1) + u / Real.exp k`. -/
theorem log_le_nat_sub_one_add_div_exp {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Real.log u ≤ ((k : ℝ) - 1) + u / Real.exp (k : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos (k : ℝ)))
  rw [Real.log_div hu.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith only [h]

/-- Rational lower bound `(2718 / 1000) ^ k ≤ Real.exp k` for `k : ℕ`. -/
theorem exp_nat_ge_pow (k : ℕ) : (2718 / 1000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (2718 / 1000 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
    _ = Real.exp (k : ℝ) := by rw [mul_one]

/-- Sufficient condition for `bfgsBound2` dropping the `ρ < √q` branch minimums. -/
theorem bfgsBound2_of_no_min {d : ℕ} {q γ W_inv ρ L0 U_bar η₀ : ℝ}
    (hd : 2 ≤ d) (hq_pos : 0 < q) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hW_nn : 0 ≤ W_inv)
    (hρ_pos : 0 < ρ) (hL0_pos : 0 < L0)
    (hbetaC : (1 + L0 / 2) * L0 / (2 * q) < 1)
    (hbetaU : (1 + L0 / 2) * L0 / (2 * √q) < 1)
    (hmain :
      let V_1 := γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
      let V_ss := 2 * (d : ℝ) * γ * U_bar / (1 - γ)
      let V_cap := V_1 + V_ss
      let K_U := max (L0 / √q) ((1 + L0 / 2) * W_inv * V_cap * L0 /
        (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))))
      let Y := if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)
      let pref := (1 + L0 / 2) * W_inv / √q
      let sum_hi := (ρ * L0 / q + pref * (V_1 * (U_bar / (1 - γ)) +
        V_ss * (U_bar * Y + U_bar / (1 - ρ)))) / (1 - (1 + L0 / 2) * L0 / (2 * q))
      let psi_hi := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * sum_hi
      let pm := max (ρ * L0 / q) (pref * V_cap * U_bar / (1 - (1 + L0 / 2) * L0 / (2 * q)))
      (1 + ρ * L0 / 2) * W_inv * (γ * psi_hi + pm / 2) ≤ 2 * (d : ℝ) * η₀) :
    bfgsBound2 d q γ W_inv ρ L0 U_bar η₀ := by
  rw [bfgsBound2_def]; refine ⟨hγ_lt, hbetaC, hbetaU, ?_⟩
  dsimp only at hmain ⊢
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1bC : 0 < 1 - (1 + L0 / 2) * L0 / (2 * q) := sub_pos.mpr hbetaC
  have hpref_nn : 0 ≤ (1 + L0 / 2) * W_inv / √q := by positivity
  have hs1 : (if ρ < √q then
      min (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) * (U_bar / (1 - γ)))
        (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) * (L0 * (ρ / √q) / (1 - γ * (ρ / √q))))
      else γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) * (U_bar / (1 - γ))) ≤
      γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) * (U_bar / (1 - γ)) := by
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hs2 : (if ρ < √q then
      min (2 * (d : ℝ) * γ * U_bar / (1 - γ) * (U_bar * (if max (L0 / √q)
          ((1 + L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
            2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
            (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) ≤ U_bar then 0
          else Real.log (max (L0 / √q) ((1 + L0 / 2) * W_inv *
            (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
              2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
              (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) / U_bar) / (1 - ρ)) +
          U_bar / (1 - ρ)))
        (2 * (d : ℝ) * γ * U_bar / (1 - γ) * (L0 * (ρ / √q) / (1 - ρ / √q)))
      else 2 * (d : ℝ) * γ * U_bar / (1 - γ) * (U_bar * (if max (L0 / √q)
          ((1 + L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
            2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
            (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) ≤ U_bar then 0
          else Real.log (max (L0 / √q) ((1 + L0 / 2) * W_inv *
            (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
              2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
              (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) / U_bar) / (1 - ρ)) +
          U_bar / (1 - ρ))) ≤
      2 * (d : ℝ) * γ * U_bar / (1 - γ) * (U_bar * (if max (L0 / √q)
          ((1 + L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
            2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
            (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) ≤ U_bar then 0
          else Real.log (max (L0 / √q) ((1 + L0 / 2) * W_inv *
            (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) +
              2 * (d : ℝ) * γ * U_bar / (1 - γ)) * L0 /
              (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) / U_bar) / (1 - ρ)) +
          U_bar / (1 - ρ)) := by
    by_cases hρq : ρ < √q
    · simp only [hρq, ↓reduceIte]; exact min_le_left _ _
    · simp only [hρq, ↓reduceIte]; exact le_rfl
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hpref_nn) _) h1bC.le)
      (by positivity)) _) hγ_nn) _) (by positivity)

/-- Upper bound on the ratio `K_U / U_bar` in `bfgsBound2`. -/
theorem bfgsBound2_KU_div_le {d : ℕ} {q W_inv ρ L0 U_bar η₀ V_cap beta_U L0_hi w_hi
    vcap_hi beta_U_hi d_min_r η_lo C2 : ℝ}
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_min_pos : 0 < d_min_r) (hd_le : d_min_r ≤ (d : ℝ))
    (hη_lo_pos : 0 < η_lo) (hη_ge : η_lo ≤ η₀) (hq_pos : 0 < q)
    (hW_nn : 0 ≤ W_inv) (hw_le : W_inv ≤ w_hi) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hL0_pos : 0 < L0) (hL0_le : L0 ≤ L0_hi)
    (hU_ge : ρ * L0 / √q ≤ U_bar) (hVcap_nn : 0 ≤ V_cap) (hvcap_nn : 0 ≤ vcap_hi)
    (hVcap_le : V_cap ≤ vcap_hi * ((d : ℝ) * η₀))
    (h1bU_pos : 0 < 1 - beta_U_hi) (h1bU_le : 1 - beta_U_hi ≤ 1 - beta_U)
    (hC2_1 : 1 / (d_min_r * η_lo) ≤ C2)
    (hC2_2 : (1 + L0_hi / 2) * w_hi * vcap_hi / (1 - beta_U_hi) ≤ C2) :
    max (L0 / √q) ((1 + L0 / 2) * W_inv * V_cap * L0 / (ρ * √q * (1 - beta_U))) / U_bar ≤
      C2 * ((d : ℝ) * η₀ / ρ ^ 2) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  have hU_pos : 0 < U_bar := lt_of_lt_of_le (by positivity) hU_ge
  have hη₀_pos : 0 < η₀ := hη_lo_pos.trans_le hη_ge
  have ht_pos : 0 < (d : ℝ) * η₀ / ρ ^ 2 := by positivity
  have hw_nn : 0 ≤ w_hi := hW_nn.trans hw_le
  have hL0_hi_nn : 0 ≤ L0_hi := hL0_pos.le.trans hL0_le
  have hC2_nn : 0 ≤ C2 := le_trans (by positivity) hC2_1
  rw [div_le_iff₀ hU_pos]
  refine max_le ?_ ?_
  · calc L0 / √q = (1 / ρ) * (ρ * L0 / √q) := by field_simp [hρ_pos.ne']
      _ ≤ (1 / ρ) * U_bar := mul_le_mul_of_nonneg_left hU_ge (by positivity)
      _ ≤ (C2 * ((d : ℝ) * η₀ / ρ ^ 2)) * U_bar := by
        refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
        have h1 : 1 / ρ ≤ (1 / (d_min_r * η_lo)) * ((d : ℝ) * η₀ / ρ ^ 2) := by
          rw [div_le_iff₀ hρ_pos,
            show 1 / (d_min_r * η_lo) * ((d : ℝ) * η₀ / ρ ^ 2) * ρ =
              ((d : ℝ) * η₀) / (d_min_r * η_lo * ρ) by
              field_simp [hd_min_pos.ne', hη_lo_pos.ne', hρ_pos.ne'],
            one_le_div (by positivity)]
          have hdm : d_min_r * η_lo ≤ (d : ℝ) * η₀ :=
            mul_le_mul hd_le hη_ge hη_lo_pos.le hd_pos.le
          exact (mul_le_of_le_one_right (by positivity) hρ_lt.le).trans hdm
        exact h1.trans (mul_le_mul_of_nonneg_right hC2_1 ht_pos.le)
  · have h1bU : 0 < 1 - beta_U := h1bU_pos.trans_le h1bU_le
    have heq : (1 + L0 / 2) * W_inv * V_cap * L0 / (ρ * √q * (1 - beta_U)) =
        ((1 + L0 / 2) * W_inv * V_cap / (ρ ^ 2 * (1 - beta_U))) * (ρ * L0 / √q) := by
      field_simp [hρ_pos.ne', hsq_pos.ne', h1bU.ne']
    rw [heq]
    refine mul_le_mul ?_ hU_ge (by positivity) (by positivity)
    have hnum : (1 + L0 / 2) * W_inv * V_cap ≤
        ((1 + L0_hi / 2) * w_hi * vcap_hi) * ((d : ℝ) * η₀) := by
      have ha : (1 + L0 / 2) * W_inv ≤ (1 + L0_hi / 2) * w_hi :=
        mul_le_mul (by linarith only [hL0_le]) hw_le hW_nn (by positivity)
      exact (mul_le_mul ha hVcap_le hVcap_nn (by positivity)).trans_eq (by ring)
    have h2 : (1 + L0 / 2) * W_inv * V_cap / (ρ ^ 2 * (1 - beta_U)) ≤
        ((1 + L0_hi / 2) * w_hi * vcap_hi / (1 - beta_U_hi)) * ((d : ℝ) * η₀ / ρ ^ 2) := by
      rw [show (1 + L0_hi / 2) * w_hi * vcap_hi / (1 - beta_U_hi) * ((d : ℝ) * η₀ / ρ ^ 2) =
          (((1 + L0_hi / 2) * w_hi * vcap_hi) * ((d : ℝ) * η₀)) / (ρ ^ 2 * (1 - beta_U_hi)) by
        field_simp [h1bU_pos.ne', hρ_pos.ne']]
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_left h1bU_le (sq_nonneg ρ))
    exact h2.trans (mul_le_mul_of_nonneg_right hC2_2 ht_pos.le)

/-- Polynomial box criterion establishing `bfgsBound2` on `(d ≥ d_min, q ≥ q_lo, γ ≤ g_hi < 1,
η₀ ≥ η_lo)`. -/
theorem bfgsBound2_of_box {d k d_min k_exp : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hd_min : 2 ≤ d_min) (hd_ge : d_min ≤ d) (hk_exp : 1 ≤ k_exp)
    (q_lo sq_lo g_hi η_lo w_hi cr_lo u_exp vcap_hi C2 ek_lo : ℝ)
    (hq_lo_pos : 0 < q_lo) (hsq_pos : 0 < sq_lo) (hsq_le : sq_lo ^ 2 ≤ q_lo)
    (hq_ge : q_lo ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hg_nn : 0 ≤ g_hi) (hg_lt : g_hi < 1)
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ g_hi)
    (hη_lo_ge : 1 ≤ η_lo) (hη_ge : η_lo ≤ η₀)
    (hw_le : bfgsWInv d η₀ ≤ w_hi) (hcr_pos : 0 < cr_lo)
    (hcr_le : cr_lo / η₀ ≤ 1 - bfgsRho d η₀)
    (hbetaC : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) < 1)
    (hbetaU : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * sq_lo) < 1)
    (hE_le : (1733 / 10000 : ℝ) / (2 * (d_min : ℝ) * sq_lo * cr_lo) ≤ 1)
    (hu_exp : let E : ℝ := (1733 / 10000) / (2 * (d_min : ℝ) * sq_lo * cr_lo)
      1 + E + E ^ 2 / 2 + E ^ 3 / 6 + E ^ 4 / 24 + E ^ 5 / 100 ≤ u_exp)
    (hek_pos : 0 < ek_lo) (hek_le : ek_lo ≤ (2718 / 1000 : ℝ) ^ k_exp)
    (hvcap : g_hi + (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) /
      ((d_min : ℝ) * η_lo ^ 2) ≤ vcap_hi)
    (hC2_1 : 1 / ((d_min : ℝ) * η_lo) ≤ C2)
    (hC2_2 : (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi * vcap_hi /
      (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * sq_lo)) ≤ C2)
    (hpoly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / η_lo →
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * L0_hi / (2 * q_lo)
      let pref_c : ℝ := (1 + L0_hi / 2) * w_hi / sq_lo
      let vss_c : ℝ := 2 * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let c_t3 : ℝ := pref_c * vss_c * (u_exp * cL / sq_lo) / cr_lo
      let r : ℝ := 1 - cr_lo * x
      let base_half : ℝ := 1 / 2 - x / 2 + (cL / (d_min : ℝ)) * x ^ 2
      let t1 : ℝ := r * (cL / ((d_min : ℝ) * q_lo)) * x ^ 2
      let t2 : ℝ := (pref_c * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)) * r * x *
        (1 - x + (2 * cL / (d_min : ℝ)) * x ^ 2)
      let t3 : ℝ := c_t3 * ((k_exp : ℝ) * x ^ 2 * r ^ 2 / (d_min : ℝ) + (C2 / ek_lo) * x)
      let sum_p : ℝ := (t1 + t2 + t3) / (1 - beta_C_hi)
      let pm1 : ℝ := r * cL * x ^ 2 / (4 * (d_min : ℝ) ^ 2 * q_lo)
      let pm2 : ℝ := pref_c * vcap_hi * (u_exp * r * cL / sq_lo) * x /
        (4 * (1 - beta_C_hi) * (d_min : ℝ))
      (1 + L0_hi / 2) * w_hi * (g_hi * (base_half + sum_p) + (pm1 + pm2)) ≤ 1) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    let ρ := bfgsRho d η₀
    let L0 := bfgsL0 d η₀
    let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
    bfgsBound2 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) ρ L0 U_bar η₀ := by
  intro q ρ L0 U_bar
  set γ := whitenedProjL2Coeff d k L μ / √q
  set W_inv := bfgsWInv d η₀
  obtain ⟨hd_min_r, hd_le_r, hd_min_pos, hd_pos, hη_lo_pos, hη₀_pos⟩ :=
    dim_eta_bounds hd_min hd_ge hη_lo_ge hη₀
  have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_ge
  have hsq_ge : sq_lo ≤ √q := Real.le_sqrt_of_sq_le (hsq_le.trans hq_ge)
  have hsq_pos' : 0 < √q := hsq_pos.trans_le hsq_ge
  have hγ_nn : 0 ≤ γ := gamma_nonneg_cov hμ hμL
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
  have hL0_le : L0 ≤ 1733 / (10000 * (d_min : ℝ) * η_lo) := by
    have h1 : L0 ≤ (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) :=
      (le_div_iff₀ (by positivity)).mpr hL0_deta
    exact h1.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul hd_le_r hη_ge hη_lo_pos.le hd_pos.le)).trans_eq (by ring))
  have hbetaC_le : (1 + L0 / 2) * L0 / (2 * q) ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) :=
    div_le_div₀ (by positivity) (mul_le_mul (by linarith only [hL0_le]) hL0_le hL0_pos.le
      (by positivity)) (by positivity) (by linarith only [hq_ge])
  have hbetaU_le : (1 + L0 / 2) * L0 / (2 * √q) ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * sq_lo) :=
    div_le_div₀ (by positivity) (mul_le_mul (by linarith only [hL0_le]) hL0_le hL0_pos.le
      (by positivity)) (by positivity) (by linarith only [hsq_ge])
  refine bfgsBound2_of_no_min hd hq_pos hγ_nn hγ_lt hW_nn hρ_pos hL0_pos
    (hbetaC_le.trans_lt hbetaC) (hbetaU_le.trans_lt hbetaU) ?_
  have h1bC_pos : 0 < 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) := sub_pos.mpr hbetaC
  have h1bC_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo) ≤
      1 - (1 + L0 / 2) * L0 / (2 * q) := by linarith only [hbetaC_le]
  have h1bU_pos : 0 < 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * sq_lo) := sub_pos.mpr hbetaU
  have h1bU_le : 1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
      (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * sq_lo) ≤
      1 - (1 + L0 / 2) * L0 / (2 * √q) := by linarith only [hbetaU_le]
  have h1ρ_eta : cr_lo ≤ (1 - ρ) * η₀ := (div_le_iff₀ hη₀_pos).mp hcr_le
  have hE_bound : L0 * ρ / (2 * √q * (1 - ρ)) ≤
      (1733 / 10000 : ℝ) / (2 * (d_min : ℝ) * sq_lo * cr_lo) := by
    rw [show L0 * ρ / (2 * √q * (1 - ρ)) =
        (L0 * ((d : ℝ) * η₀)) * ρ / (2 * (d : ℝ) * √q * ((1 - ρ) * η₀)) by
      field_simp [hd_pos.ne', hsq_pos'.ne', h1ρ_pos.ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity)
      ((mul_le_of_le_one_right (by positivity) hρ_lt.le).trans hL0_deta) (by positivity)
      (mul_le_mul (mul_le_mul (by linarith only [hd_le_r]) hsq_ge hsq_pos.le (by positivity))
        h1ρ_eta hcr_pos.le (by positivity))
  have hu_exp_ge : Real.exp (L0 * ρ / (2 * √q * (1 - ρ))) ≤ u_exp :=
    (Real.exp_le_exp.mpr hE_bound).trans
      ((exp_le_taylor_five_cov (by positivity) hE_le).trans hu_exp)
  have hu_exp_pos : 0 < u_exp := (Real.exp_pos _).trans_le hu_exp_ge
  have hU_ge : ρ * L0 / √q ≤ U_bar := by
    dsimp [U_bar]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : 0 ≤ L0 * ρ / (2 * √q * (1 - ρ)))) (by positivity)
  have hU_pos : 0 < U_bar := lt_of_lt_of_le (by positivity) hU_ge
  have hU_le : U_bar ≤ u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo) := by
    dsimp [U_bar]
    have h1 : ρ * L0 / √q ≤ ρ * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo) := by
      rw [show ρ * L0 / √q = ρ * (L0 * ((d : ℝ) * η₀)) / ((d : ℝ) * η₀ * √q) by
        field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos'.ne']]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL0_deta hρ_pos.le)
        (by positivity) (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    exact (mul_le_mul h1 hu_exp_ge (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hx_le : 1 / η₀ ≤ 1 / η_lo := div_le_div_of_nonneg_left zero_le_one hη_lo_pos hη_ge
  have hρ_le_r : ρ ≤ 1 - cr_lo * (1 / η₀) := by
    have : cr_lo * (1 / η₀) ≤ 1 - ρ := by rwa [mul_one_div]
    linarith only [this]
  have hr_pos : 0 < 1 - cr_lo * (1 / η₀) := hρ_pos.trans_le hρ_le_r
  have h2L0_le1 : 2 * L0 ≤ 1 := by
    have : L0 ≤ (1733 / 10000 : ℝ) / 2 :=
      hL0_le.trans ((show (1733 : ℝ) / (10000 * (d_min : ℝ) * η_lo) =
        (1733 / 10000) / ((d_min : ℝ) * η_lo) by ring) ▸
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith only [hd_min_r, hη_lo_ge]))
    linarith only [this]
  have hd_eta_sub : 0 ≤ (d : ℝ) * (η₀ - 1) := mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀)
  dsimp only
  set V1 := γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
  set Vss := 2 * (d : ℝ) * γ * U_bar / (1 - γ)
  have hV1_nn : 0 ≤ V1 := by dsimp [V1]; positivity
  have hVss_nn : 0 ≤ Vss := by dsimp [Vss]; positivity
  have hV1_le : V1 ≤ g_hi * ((d : ℝ) * η₀) := by
    dsimp [V1]; exact mul_le_mul hγ_le (by nlinarith only [h2L0_le1, hd_pos]) (by positivity) hg_nn
  have hVss_le : Vss ≤ (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
      (ρ * (1 / η₀)) := by
    dsimp [Vss]
    have h1 : 2 * (d : ℝ) * γ * U_bar / (1 - γ) ≤
        (2 * (d : ℝ) * g_hi * (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo))) /
          (1 - g_hi) :=
      div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hγ_le (by positivity)) hU_le hU_pos.le
          (by positivity)) h1g_pos h1g_le
    exact h1.trans_eq (by field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne', h1g_pos.ne'])
  have hVcap_le : V1 + Vss ≤ vcap_hi * ((d : ℝ) * η₀) := by
    have hVss2 : Vss ≤ ((2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) /
        ((d_min : ℝ) * η_lo ^ 2)) * ((d : ℝ) * η₀) := by
      refine hVss_le.trans ?_
      rw [show (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) * (ρ * (1 / η₀)) =
          ((2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) * ρ /
            ((d : ℝ) * η₀ ^ 2)) * ((d : ℝ) * η₀) by field_simp [hd_pos.ne', hη₀_pos.ne']]
      refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (by positivity) hρ_lt.le) (by positivity)
        (mul_le_mul hd_le_r (pow_le_pow_left₀ hη_lo_pos.le hη_ge 2) (by positivity) hd_pos.le))
        (by positivity)
    have hsum : V1 + Vss ≤ (g_hi + (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) /
        ((d_min : ℝ) * η_lo ^ 2)) * ((d : ℝ) * η₀) := by linarith only [hV1_le, hVss2]
    exact hsum.trans (mul_le_mul_of_nonneg_right hvcap (by positivity))
  have hvcap_nn : 0 ≤ vcap_hi := (by positivity : 0 ≤ g_hi + _).trans hvcap
  have hKU_div := bfgsBound2_KU_div_le hd_pos hd_min_pos hd_le_r hη_lo_pos hη_ge hq_pos hW_nn
    hw_le hρ_pos hρ_lt hL0_pos hL0_le hU_ge (add_nonneg hV1_nn hVss_nn) hvcap_nn hVcap_le
    h1bU_pos h1bU_le hC2_1 hC2_2
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by positivity) hC2_1
  set K_U := max (L0 / √q) ((1 + L0 / 2) * W_inv * (V1 + Vss) * L0 /
    (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))))
  set Y := if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)
  have hY_nn : 0 ≤ Y := by
    dsimp [Y]; split_ifs with hKU
    · exact le_rfl
    · exact div_nonneg (Real.log_nonneg ((one_le_div hU_pos).mpr (le_of_not_ge hKU))) h1ρ_pos.le
  have hY_bound : (ρ ^ 2 / ((d : ℝ) * η₀ ^ 2)) * (Y * (1 - ρ)) ≤
      ((k_exp : ℝ) - 1) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) +
        (C2 / ek_lo) * (1 / η₀) := by
    have hk1 : (0 : ℝ) ≤ (k_exp : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k_exp : ℝ) := by exact_mod_cast hk_exp
      linarith only [this]
    dsimp [Y]; split_ifs with hKU
    · simp only [zero_mul, mul_zero]; positivity
    · rw [div_mul_cancel₀ _ h1ρ_pos.ne']
      have hKU_pos : 0 < K_U / U_bar := div_pos (lt_of_lt_of_le hU_pos (le_of_not_ge hKU)) hU_pos
      have hlog1 : Real.log (K_U / U_bar) ≤ Real.log (C2 * ((d : ℝ) * η₀ / ρ ^ 2)) :=
        Real.log_le_log hKU_pos hKU_div
      have hlog2 : Real.log (C2 * ((d : ℝ) * η₀ / ρ ^ 2)) ≤
          ((k_exp : ℝ) - 1) + C2 * ((d : ℝ) * η₀ / ρ ^ 2) / ek_lo := by
        have h := log_le_nat_sub_one_add_div_exp (by positivity : 0 < C2 * ((d : ℝ) * η₀ / ρ ^ 2))
          k_exp
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ C2 * ((d : ℝ) * η₀ / ρ ^ 2))
          hek_pos (hek_le.trans (exp_nat_ge_pow k_exp))
        linarith only [h, hdiv]
      have hprod : (ρ ^ 2 / ((d : ℝ) * η₀ ^ 2)) * Real.log (K_U / U_bar) ≤
          ((k_exp : ℝ) - 1) * ((1 / η₀) ^ 2 * ρ ^ 2 / (d : ℝ)) + (C2 / ek_lo) * (1 / η₀) := by
        refine (mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by positivity)).trans_eq ?_
        field_simp [hd_pos.ne', hη₀_pos.ne', hρ_pos.ne', hek_pos.ne']
      have hmon : ((k_exp : ℝ) - 1) * ((1 / η₀) ^ 2 * ρ ^ 2 / (d : ℝ)) ≤
          ((k_exp : ℝ) - 1) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) := by
        rw [show ((k_exp : ℝ) - 1) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) =
            ((k_exp : ℝ) - 1) * ((1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_le_r 2) (sq_nonneg _))
          hd_min_pos hd_le_r) hk1
      linarith only [hprod, hmon]
  have hpref_le : (1 + L0 / 2) * W_inv / √q ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo :=
    div_le_div₀ (by positivity)
      (mul_le_mul (by linarith only [hL0_le]) hw_le hW_nn (by positivity)) hsq_pos hsq_ge
  have hbase_half : ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) ≤
      1 / 2 - (1 / η₀) / 2 + ((1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by
    rw [show ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) =
        1 / 2 - (1 / η₀) / 2 + ((L0 * ((d : ℝ) * η₀)) / (d : ℝ)) * (1 / η₀) ^ 2 by
      field_simp [hd_pos.ne', hη₀_pos.ne']]
    have := div_le_div₀ (by positivity) hL0_deta hd_min_pos hd_le_r
    linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (1 / η₀))]
  have ht1 : (ρ * L0 / q) / η₀ ≤
      (1 - cr_lo * (1 / η₀)) * ((1733 / 10000) / ((d_min : ℝ) * q_lo)) * (1 / η₀) ^ 2 := by
    rw [show (ρ * L0 / q) / η₀ = ρ * ((L0 * ((d : ℝ) * η₀)) / ((d : ℝ) * q)) * (1 / η₀) ^ 2 by
      field_simp [hd_pos.ne', hq_pos.ne', hη₀_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hρ_le_r
      (div_le_div₀ (by positivity) hL0_deta (by positivity)
        (mul_le_mul hd_le_r hq_ge hq_lo_pos.le hd_pos.le)) (by positivity) hr_pos.le) (sq_nonneg _)
  have ht2 : ((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀ ≤
      (((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) * g_hi * u_exp *
        (1733 / 10000) / ((1 - g_hi) * sq_lo)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) *
        (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) := by
    have hV1_x : V1 ≤ g_hi * (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) *
        ((d : ℝ) * η₀) := by
      have h1 : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ≤
          (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀) := by
        have hm := mul_le_mul_of_nonneg_right hbase_half (by positivity : 0 ≤ 2 * (d : ℝ) * η₀)
        rw [div_mul_cancel₀ _ (by positivity)] at hm
        have hring : (1 / 2 - 1 / η₀ / 2 + (1733 / 10000) / (d_min : ℝ) * (1 / η₀) ^ 2) *
            (2 * (d : ℝ) * η₀) =
            (1 - 1 / η₀ + 2 * (1733 / 10000) / (d_min : ℝ) * (1 / η₀) ^ 2) * ((d : ℝ) * η₀) := by
          ring
        linarith only [hm, hring]
      dsimp [V1]; exact (mul_le_mul hγ_le h1 (by positivity) hg_nn).trans_eq (by ring)
    have hU_r : U_bar ≤ u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo) :=
      hU_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_le_r hu_exp_pos.le) (by norm_num)) (by positivity))
    have hfac_nn : 0 ≤ 1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by
      have h1 : 1 / η₀ ≤ 1 := (div_le_one hη₀_pos).mpr hη₀
      have h2 : 0 ≤ (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2 := by positivity
      linarith only [h1, h2]
    refine (div_le_div_of_nonneg_right (mul_le_mul hpref_le (mul_le_mul hV1_x
      (div_le_div₀ (by positivity) hU_r h1g_pos h1g_le) (by positivity) (by positivity))
      (by positivity) (by positivity)) hη₀_pos.le).trans_eq ?_
    field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne', h1g_pos.ne']
  have ht3 : ((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀ ≤
      (((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
        (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
        (u_exp * (1733 / 10000) / sq_lo) / cr_lo) *
        ((k_exp : ℝ) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) +
          (C2 / ek_lo) * (1 / η₀)) := by
    have hstep1 : ((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀ ≤
        ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
          ((2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) * (ρ * (1 / η₀)) *
            (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo)) * (Y + 1 / (1 - ρ))) / η₀ := by
      refine div_le_div_of_nonneg_right (mul_le_mul hpref_le ?_ (by positivity) (by positivity))
        hη₀_pos.le
      rw [show Vss * (U_bar * Y + U_bar / (1 - ρ)) = Vss * U_bar * (Y + 1 / (1 - ρ)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hVss_le hU_le hU_pos.le (by positivity))
        (by positivity)
    have hstep2 : ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
          ((2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) * (ρ * (1 / η₀)) *
            (u_exp * ρ * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo)) * (Y + 1 / (1 - ρ))) / η₀ =
        (((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
          (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
          (u_exp * (1733 / 10000) / sq_lo) / ((1 - ρ) * η₀)) *
          ((ρ ^ 2 / ((d : ℝ) * η₀ ^ 2)) * (Y * (1 - ρ)) + ρ ^ 2 / ((d : ℝ) * η₀ ^ 2)) := by
      field_simp [hd_pos.ne', hη₀_pos.ne', hsq_pos.ne', h1ρ_pos.ne']
    have hstep3 : ρ ^ 2 / ((d : ℝ) * η₀ ^ 2) ≤
        (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) := by
      rw [show ρ ^ 2 / ((d : ℝ) * η₀ ^ 2) = (1 / η₀) ^ 2 * ρ ^ 2 / (d : ℝ) by
        field_simp [hd_pos.ne', hη₀_pos.ne']]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_le_r 2) (sq_nonneg _))
        hd_min_pos hd_le_r
    refine hstep1.trans ?_; rw [hstep2]
    refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) hcr_pos h1ρ_eta) ?_
      (by positivity) (by positivity)
    have : ((k_exp : ℝ) - 1) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) +
        (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) =
        (k_exp : ℝ) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) := by ring
    linarith only [hY_bound, hstep3, this]
  have hpm1 : (ρ * L0 / q) / (4 * (d : ℝ) * η₀) ≤
      (1 - cr_lo * (1 / η₀)) * (1733 / 10000) * (1 / η₀) ^ 2 / (4 * (d_min : ℝ) ^ 2 * q_lo) := by
    rw [show (ρ * L0 / q) / (4 * (d : ℝ) * η₀) =
        ρ * (L0 * ((d : ℝ) * η₀)) * (1 / η₀) ^ 2 / (4 * (d : ℝ) ^ 2 * q) by
      field_simp [hd_pos.ne', hq_pos.ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul hρ_le_r hL0_deta (by positivity) hr_pos.le)
        (sq_nonneg _)) (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_min_pos.le hd_le_r 2)
        (by norm_num)) hq_ge hq_lo_pos.le (by positivity))
  have hpm2 : (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
      ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) * vcap_hi *
        (u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / sq_lo) * (1 / η₀) /
        (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
          (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)) := by
    have hU_r : U_bar ≤ u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo) :=
      hU_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_le_r hu_exp_pos.le) (by norm_num)) (by positivity))
    have h1 := mul_le_mul (mul_le_mul hpref_le hVcap_le (add_nonneg hV1_nn hVss_nn)
      (by positivity)) hU_r hU_pos.le (by positivity)
    have h2 : (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
        ((((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
          (vcap_hi * ((d : ℝ) * η₀)) *
          (u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / ((d : ℝ) * η₀ * sq_lo))) /
          (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
            (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo))) / (4 * (d_min : ℝ) * η₀) :=
      div_le_div₀ (by positivity) (div_le_div₀ (by positivity) h1 h1bC_pos h1bC_le)
        (by positivity : 0 < 4 * (d_min : ℝ) * η₀) (by nlinarith only [hd_le_r, hη₀_pos])
    refine h2.trans_eq ?_
    field_simp [hd_pos.ne', hd_min_pos.ne', hη₀_pos.ne', hsq_pos.ne', h1bC_pos.ne']
  have hpm1_nn : 0 ≤ (1 - cr_lo * (1 / η₀)) * (1733 / 10000) * (1 / η₀) ^ 2 /
      (4 * (d_min : ℝ) ^ 2 * q_lo) :=
    div_nonneg (mul_nonneg (mul_nonneg hr_pos.le (by norm_num)) (sq_nonneg _)) (by positivity)
  have hpm2_nn : 0 ≤ ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) * vcap_hi *
      (u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / sq_lo) * (1 / η₀) /
      (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
        (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hvcap_nn)
      (div_nonneg (mul_nonneg (mul_nonneg hu_exp_pos.le hr_pos.le) (by norm_num)) hsq_pos.le))
      (by positivity)) (mul_nonneg (mul_nonneg (by norm_num) h1bC_pos.le) hd_min_pos.le)
  have hphi_max : max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀) ≤
      (1 - cr_lo * (1 / η₀)) * (1733 / 10000) * (1 / η₀) ^ 2 / (4 * (d_min : ℝ) ^ 2 * q_lo) +
        ((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) * vcap_hi *
          (u_exp * (1 - cr_lo * (1 / η₀)) * (1733 / 10000) / sq_lo) * (1 / η₀) /
          (4 * (1 - (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) *
            (1733 / (10000 * (d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)) := by
    rcases le_total (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) with h | h
    · rw [max_eq_right h]; exact hpm2.trans (le_add_of_nonneg_left hpm1_nn)
    · rw [max_eq_left h]; exact hpm1.trans (le_add_of_nonneg_right hpm2_nn)
  have hsum_eq : ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
      (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
      (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀ =
    ((ρ * L0 / q) / η₀ + ((1 + L0 / 2) * W_inv / √q) * (V1 * (U_bar / (1 - γ))) / η₀ +
      ((1 + L0 / 2) * W_inv / √q) * (Vss * (U_bar * Y + U_bar / (1 - ρ))) / η₀) /
      (1 - (1 + L0 / 2) * L0 / (2 * q)) := by ring
  have h1g_γ : 0 < 1 - γ := h1g_pos.trans_le h1g_le
  have ht1_nn : 0 ≤ (1 - cr_lo * (1 / η₀)) * ((1733 / 10000) / ((d_min : ℝ) * q_lo)) *
      (1 / η₀) ^ 2 :=
    (div_nonneg (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le) hη₀_pos.le).trans ht1
  have ht2_nn : 0 ≤ (((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) * g_hi *
      u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) * (1 - cr_lo * (1 / η₀)) * (1 / η₀) *
      (1 - 1 / η₀ + (2 * (1733 / 10000) / (d_min : ℝ)) * (1 / η₀) ^ 2) :=
    (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn) hsq_pos'.le)
      (mul_nonneg hV1_nn (div_nonneg hU_pos.le h1g_γ.le))) hη₀_pos.le).trans ht2
  have ht3_nn : 0 ≤ (((1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi / sq_lo) *
      (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
      (u_exp * (1733 / 10000) / sq_lo) / cr_lo) *
      ((k_exp : ℝ) * (1 / η₀) ^ 2 * (1 - cr_lo * (1 / η₀)) ^ 2 / (d_min : ℝ) +
        (C2 / ek_lo) * (1 / η₀)) :=
    (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn) hsq_pos'.le)
      (mul_nonneg hVss_nn (add_nonneg (mul_nonneg hU_pos.le hY_nn)
        (div_nonneg hU_pos.le h1ρ_pos.le)))) hη₀_pos.le).trans ht3
  have hsum_le := hsum_eq.trans_le (div_le_div₀ (add_nonneg (add_nonneg ht1_nn ht2_nn) ht3_nn)
    (add_le_add (add_le_add ht1 ht2) ht3) h1bC_pos h1bC_le)
  have hpref_out : (1 + ρ * L0 / 2) * W_inv ≤
      (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi :=
    mul_le_mul (by nlinarith only [hρ_lt, hL0_pos, hL0_le]) hw_le hW_nn (by positivity)
  have hdiv : ((1 + ρ * L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
        (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
        (1 - (1 + L0 / 2) * L0 / (2 * q)))) +
      max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / 2)) / (2 * (d : ℝ) * η₀) ≤ 1 := by
    rw [show ((1 + ρ * L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
        2 * (d : ℝ) * ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
          (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
          (1 - (1 + L0 / 2) * L0 / (2 * q)))) +
        max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
          (1 - (1 + L0 / 2) * L0 / (2 * q))) / 2)) / (2 * (d : ℝ) * η₀) =
      (1 + ρ * L0 / 2) * W_inv * (γ * (((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) /
          (2 * (d : ℝ) * η₀) +
        ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
          (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
          (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀) +
        max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
          (1 - (1 + L0 / 2) * L0 / (2 * q))) / (4 * (d : ℝ) * η₀)) by
      field_simp [hd_pos.ne', hη₀_pos.ne']; ring]
    have hhp := hpoly (1 / η₀) (by positivity) hx_le
    dsimp only at hhp
    have hL0_eq : (1733 / 10000 : ℝ) / ((d_min : ℝ) * η_lo) =
        1733 / (10000 * (d_min : ℝ) * η_lo) := by ring
    rw [hL0_eq] at hhp
    have h1b_nn : 0 ≤ 1 - (1 + L0 / 2) * L0 / (2 * q) := (h1bC_pos.trans_le h1bC_le).le
    have hmax_nn : 0 ≤ max (ρ * L0 / q) (((1 + L0 / 2) * W_inv / √q) * (V1 + Vss) * U_bar /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) :=
      le_max_of_le_left (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le)
    have hbase_nn : 0 ≤ ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) / (2 * (d : ℝ) * η₀) :=
      div_nonneg (add_nonneg (mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀))
        (mul_nonneg (mul_nonneg zero_le_two hd_pos.le) hL0_pos.le))
        (mul_nonneg (mul_nonneg zero_le_two hd_pos.le) hη₀_pos.le)
    have htail_nn : 0 ≤ ((ρ * L0 / q + (1 + L0 / 2) * W_inv / √q *
        (V1 * (U_bar / (1 - γ)) + Vss * (U_bar * Y + U_bar / (1 - ρ)))) /
        (1 - (1 + L0 / 2) * L0 / (2 * q))) / η₀ :=
      div_nonneg (div_nonneg (add_nonneg (div_nonneg (mul_nonneg hρ_pos.le hL0_pos.le) hq_pos.le)
        (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hW_nn) hsq_pos'.le)
          (add_nonneg (mul_nonneg hV1_nn (div_nonneg hU_pos.le h1g_γ.le))
            (mul_nonneg hVss_nn (add_nonneg (mul_nonneg hU_pos.le hY_nn)
              (div_nonneg hU_pos.le h1ρ_pos.le)))))) h1b_nn) hη₀_pos.le
    have hsum_nn := add_nonneg hbase_nn htail_nn
    have hγ_sum := mul_le_mul hγ_le (add_le_add hbase_half hsum_le) hsum_nn hg_nn
    have hpref_nn : 0 ≤ (1 + (1733 / (10000 * (d_min : ℝ) * η_lo)) / 2) * w_hi := by positivity
    refine (mul_le_mul hpref_out (add_le_add hγ_sum hphi_max)
      (add_nonneg (mul_nonneg hγ_nn hsum_nn)
        (div_nonneg hmax_nn (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hη₀_pos.le)))
      hpref_nn).trans ?_
    exact le_trans (le_of_eq (by ring)) hhp
  exact (div_le_one (by positivity)).mp hdiv

end Papers.arxiv_2303_16188
