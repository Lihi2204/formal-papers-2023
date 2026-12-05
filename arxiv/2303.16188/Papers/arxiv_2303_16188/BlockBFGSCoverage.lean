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
# Parametric Contraction and Branch-0 Coverage for Randomized Block BFGS/DFP

This module establishes universal and regime-specific upper bounds on the contraction ratio
`γ = whitenedProjL2Coeff d k L μ / √q`, parametric bounds on `(bfgsWInv d η₀, bfgsRho d η₀)`,
degree-6 Bernstein nonnegativity certification, and Branch 0 coverage
(`(1 - q) * η₀ ≤ 55 / 100`) for `bfgsBound0`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.whitenedProjL2Coeff_div_sqrt_le_one`: universal contraction
  ratio bound `whitenedProjL2Coeff d k L μ / √(1 - k / (d * condNumber L μ)) ≤ 1`.
- `Papers.arxiv_2303_16188.bfgsWInv_bfgsRho_of_ge`: parametric rational bounds on
  `bfgsWInv d η₀` and `1 - bfgsRho d η₀`.
- `Papers.arxiv_2303_16188.gamma_le_fixed_dk`, `Papers.arxiv_2303_16188.gamma_le_of_amgm`,
  `Papers.arxiv_2303_16188.bernstein6_nonneg`: sharp contraction-ratio certificates.
- `Papers.arxiv_2303_16188.bfgs_coverage_branch0`: Branch 0 coverage (`bfgsBound0`) on
  `(1 - q) * η₀ ≤ 55 / 100`.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): contraction-ratio and
  initial-condition estimates for the
  coupled four-variable invariant.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_16188

/-! ### 1. Basic Parameter Bounds and Parametric `(W_inv, ρ)` Estimates -/

private lemma exp_le_taylor_five' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h; linarith

private lemma one_le_condNumber_cov {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ condNumber L μ := by
  rw [condNumber_def]; exact (one_le_div hμ).mpr hμL

private lemma one_div_d_le_q {d k : ℕ} {L μ : ℝ} (hd : 2 ≤ d) (hk_lt : k < d)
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

private lemma q_lt_one_cov {d k : ℕ} {L μ : ℝ} (hk_pos : 0 < k) (hk_lt : k < d)
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_trans hk_pos hk_lt)
  have hϰ_pos : 0 < condNumber L μ := zero_lt_one.trans_le (one_le_condNumber_cov hμ hμL)
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have : 0 < (k : ℝ) / ((d : ℝ) * condNumber L μ) := by positivity
  linarith

/-- Universal upper bound `whitenedProjL2Coeff d k L μ / √(1 - k / (d * condNumber L μ)) ≤ 1`. -/
theorem whitenedProjL2Coeff_div_sqrt_le_one {d k : ℕ} {L μ : ℝ}
    (hd : 2 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L) :
    whitenedProjL2Coeff d k L μ / √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq_pos : 0 < 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) :=
    lt_of_lt_of_le (by positivity) (one_div_d_le_q hd hk_lt hμ hμL)
  have hsq_pos : 0 < √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) := Real.sqrt_pos.mpr hq_pos
  rw [div_le_one hsq_pos, whitenedProjL2Coeff_def]
  exact min_le_left _ _

private lemma gamma_nonneg_cov {d k : ℕ} {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ whitenedProjL2Coeff d k L μ / √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) :=
  div_nonneg (whitenedProjL2Coeff_nonneg d k hμ hμL) (Real.sqrt_nonneg _)

private lemma bfgsL0_mul_d_eta_le {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    bfgsL0 d η₀ * ((d : ℝ) * η₀) ≤ 1733 / 10000 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hη_pos : 0 < η₀ := by linarith
  rw [bfgsL0_def,
    show Real.log 2 / (4 * (d : ℝ) * η₀) * ((d : ℝ) * η₀) = Real.log 2 / 4 by
      field_simp [hd_pos.ne', hη_pos.ne']]
  linarith [log_two_lt_upper]

private lemma quad_root_le_of_nonneg' {α b L0 x_hi : ℝ} (hα : α < 1) (hL0 : 0 < L0)
    (hb : 0 ≤ b) (hx_nn : 0 ≤ x_hi) (hquad : 0 ≤ (1 - α) * x_hi ^ 2 - b * x_hi - L0) :
    (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α)) ≤ x_hi := by
  set x := (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α))
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsqrt_sq : √(b ^ 2 + 4 * (1 - α) * L0) ^ 2 = b ^ 2 + 4 * (1 - α) * L0 :=
    Real.sq_sqrt (by positivity)
  have hx_mul : 2 * (1 - α) * x = b + √(b ^ 2 + 4 * (1 - α) * L0) := by
    dsimp [x]; field_simp [h1α.ne']
  have hx_root : (1 - α) * x ^ 2 - b * x - L0 = 0 := by
    have h4 : 4 * (1 - α) * ((1 - α) * x ^ 2 - b * x - L0) =
        (2 * (1 - α) * x) ^ 2 - 2 * b * (2 * (1 - α) * x) - 4 * (1 - α) * L0 := by ring
    rw [hx_mul] at h4
    exact (mul_eq_zero.mp (by linarith : 4 * (1 - α) * _ = 0)).resolve_left (by linarith)
  by_contra! hlt
  have hgt_b : b < √(b ^ 2 + 4 * (1 - α) * L0) := by
    have : b ^ 2 < b ^ 2 + 4 * (1 - α) * L0 := by nlinarith
    calc b = √(b ^ 2) := (Real.sqrt_sq hb).symm
      _ < √(b ^ 2 + 4 * (1 - α) * L0) := Real.sqrt_lt_sqrt (sq_nonneg b) this
  have hlin : 0 < (1 - α) * (x + x_hi) - b := by nlinarith
  have hdiff : ((1 - α) * x ^ 2 - b * x - L0) - ((1 - α) * x_hi ^ 2 - b * x_hi - L0) =
      (x - x_hi) * ((1 - α) * (x + x_hi) - b) := by ring
  have hpos : 0 < (x - x_hi) * ((1 - α) * (x + x_hi) - b) := mul_pos (sub_pos.mpr hlt) hlin
  linarith

private lemma bfgsTeleQuad_le_of_quad {L0 S_L c_eta L0_hi SL_hi c_lo k_hi x_hi : ℝ}
    (hL0_pos : 0 < L0) (hL0_le : L0 ≤ L0_hi)
    (hα_hi : (1 + L0_hi / 4) * L0_hi < 1)
    (hSL_nn : 0 ≤ S_L) (hSL_le : S_L ≤ SL_hi)
    (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_eta)
    (hk_nn : 0 ≤ k_hi) (hk_sq : SL_hi / c_lo ≤ k_hi ^ 2)
    (hx_nn : 0 ≤ x_hi)
    (hx_quad : 0 ≤ (1 - (1 + L0_hi / 4) * L0_hi) * x_hi ^ 2 -
      ((1 + L0_hi / 4) * L0_hi * k_hi) * x_hi - L0_hi) :
    bfgsTeleQuad L0 S_L c_eta ≤ min SL_hi (x_hi ^ 2 + k_hi * x_hi) := by
  rw [bfgsTeleQuad_def]; dsimp only
  set α := (1 + L0 / 4) * L0; set α_hi := (1 + L0_hi / 4) * L0_hi
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_le : α ≤ α_hi := by dsimp [α, α_hi]; nlinarith
  have hα_lt : α < 1 := hα_le.trans_lt hα_hi
  have hk_le : √(S_L / c_eta) ≤ k_hi := by
    refine Real.sqrt_le_iff.mpr ⟨hk_nn, ?_⟩
    exact (div_le_div₀ (hSL_nn.trans hSL_le) hSL_le hc_lo hc_le).trans hk_sq
  have hb_nn : 0 ≤ α * √(S_L / c_eta) := mul_nonneg hα_nn (Real.sqrt_nonneg _)
  have hb_le : α * √(S_L / c_eta) ≤ α_hi * k_hi :=
    mul_le_mul hα_le hk_le (Real.sqrt_nonneg _) (hα_nn.trans hα_le)
  have hx_le : (α * √(S_L / c_eta) + √((α * √(S_L / c_eta)) ^ 2 + 4 * (1 - α) * L0)) /
      (2 * (1 - α)) ≤ x_hi := by
    refine quad_root_le_of_nonneg' hα_lt hL0_pos hb_nn hx_nn ?_
    have h1 : (1 - α_hi) * x_hi ^ 2 ≤ (1 - α) * x_hi ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x_hi)
    have h2 : α * √(S_L / c_eta) * x_hi ≤ α_hi * k_hi * x_hi :=
      mul_le_mul_of_nonneg_right hb_le hx_nn
    linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hx0_nn : 0 ≤ (α * √(S_L / c_eta) + √((α * √(S_L / c_eta)) ^ 2 + 4 * (1 - α) * L0)) /
      (2 * (1 - α)) :=
    div_nonneg (add_nonneg hb_nn (Real.sqrt_nonneg _)) (by linarith)
  refine min_le_min hSL_le (add_le_add (pow_le_pow_left₀ hx0_nn hx_le 2) ?_)
  exact mul_le_mul hk_le hx_le hx0_nn hk_nn

private lemma bfgsTeleQuad_nonneg_cov {L0 S_L c_eta : ℝ} (hL0 : 0 ≤ L0)
    (hα : (1 + L0 / 4) * L0 < 1) (hSL : 0 ≤ S_L) :
    0 ≤ bfgsTeleQuad L0 S_L c_eta := by
  rw [bfgsTeleQuad_def]; dsimp only
  have h1α : 0 < 1 - (1 + L0 / 4) * L0 := sub_pos.mpr hα
  have hb : 0 ≤ (1 + L0 / 4) * L0 * √(S_L / c_eta) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hx : 0 ≤ ((1 + L0 / 4) * L0 * √(S_L / c_eta) +
      √(((1 + L0 / 4) * L0 * √(S_L / c_eta)) ^ 2 + 4 * (1 - (1 + L0 / 4) * L0) * L0)) /
      (2 * (1 - (1 + L0 / 4) * L0)) :=
    div_nonneg (add_nonneg hb (Real.sqrt_nonneg _)) (by linarith)
  exact le_min hSL (add_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hx))

/-- Parametric rational upper bound on `bfgsWInv d η₀` and lower bound on `1 - bfgsRho d η₀`
for `d₀ ≤ d` and `η_min ≤ η₀`. -/
theorem bfgsWInv_bfgsRho_of_ge {d d₀ : ℕ} {η₀ η_min : ℝ}
    (hd₀ : 2 ≤ d₀) (hd : d₀ ≤ d) (hηm : 1 ≤ η_min) (hη : η_min ≤ η₀)
    (k0 x0 sr0 w0 cr1 k1 x1 sr1 w1 cr2 : ℝ)
    (hk0 : 0 ≤ k0) (hx0 : 0 ≤ x0) (hcr1_pos : 0 < cr1) (hw0_pos : 0 < w0)
    (hk1 : 0 ≤ k1) (hx1 : 0 ≤ x1) (hw1_pos : 0 < w1)
    (h_k0sq : (2 * (1733 / (10000 * (d₀ : ℝ)))) / (η_min / (2 * (η_min + 1))) ≤ k0 ^ 2)
    (h_x0q : 0 ≤ (1 - (1 + (1733 / (10000 * (d₀ : ℝ) * η_min)) / 4) *
        (1733 / (10000 * (d₀ : ℝ) * η_min))) * x0 ^ 2 -
      ((1 + (1733 / (10000 * (d₀ : ℝ) * η_min)) / 4) *
        (1733 / (10000 * (d₀ : ℝ) * η_min)) * k0) * x0 -
      (1733 / (10000 * (d₀ : ℝ) * η_min)))
    (h_sr0 : min (2 * (1733 / (10000 * (d₀ : ℝ)))) (x0 ^ 2 + k0 * x0) ≤ sr0)
    (h_t0 : 2 * sr0 ≤ 1)
    (h_w0 : 1 + 2 * sr0 + (2 * sr0) ^ 2 / 2 + (2 * sr0) ^ 3 / 6 + (2 * sr0) ^ 4 / 24 +
      (2 * sr0) ^ 5 / 100 ≤ w0)
    (h_cr1 : cr1 ≤ (1 - (1733 / (10000 * (d₀ : ℝ) * η_min)) ^ 2 / 4) / w0 -
      (1733 / (10000 * (d₀ : ℝ))) / 2)
    (h_k1sq : ((1733 / (10000 * (d₀ : ℝ))) / cr1) / (η_min / (2 * (η_min + 1))) ≤ k1 ^ 2)
    (h_x1q : 0 ≤ (1 - (1 + (1733 / (10000 * (d₀ : ℝ) * η_min)) / 4) *
        (1733 / (10000 * (d₀ : ℝ) * η_min))) * x1 ^ 2 -
      ((1 + (1733 / (10000 * (d₀ : ℝ) * η_min)) / 4) *
        (1733 / (10000 * (d₀ : ℝ) * η_min)) * k1) * x1 -
      (1733 / (10000 * (d₀ : ℝ) * η_min)))
    (h_sr1 : min ((1733 / (10000 * (d₀ : ℝ))) / cr1) (x1 ^ 2 + k1 * x1) ≤ sr1)
    (h_t1 : 2 * sr1 ≤ 1)
    (h_w1 : 1 + 2 * sr1 + (2 * sr1) ^ 2 / 2 + (2 * sr1) ^ 3 / 6 + (2 * sr1) ^ 4 / 24 +
      (2 * sr1) ^ 5 / 100 ≤ w1)
    (h_cr2 : cr2 ≤ (1 - (1733 / (10000 * (d₀ : ℝ) * η_min)) ^ 2 / 4) / w1 -
      (1733 / (10000 * (d₀ : ℝ))) / 2) :
    bfgsWInv d η₀ ≤ w1 ∧ cr2 / η₀ ≤ 1 - bfgsRho d η₀ := by
  have hη₀ : 1 ≤ η₀ := hηm.trans hη
  have hη₀_pos : 0 < η₀ := by linarith only [hη₀]
  have hηm_pos : 0 < η_min := by linarith only [hηm]
  have hd₀_r : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by linarith only [hd₀_r]
  suffices h0 : bfgsWInv d₀ η₀ ≤ w1 ∧ cr2 / η₀ ≤ 1 - bfgsRho d₀ η₀ by
    exact ⟨(bfgsWInv_antitone_dim hd₀ hd hη₀).trans h0.1,
      h0.2.trans (sub_le_sub_left (bfgsRho_antitone_dim hd₀ hd hη₀) 1)⟩
  set L0 := bfgsL0 d₀ η₀
  set L0_eta_hi : ℝ := 1733 / (10000 * (d₀ : ℝ))
  set L0_hi : ℝ := 1733 / (10000 * (d₀ : ℝ) * η_min)
  set c_lo : ℝ := η_min / (2 * (η_min + 1))
  set c_eta : ℝ := η₀ / (2 * (η₀ + 1))
  have hL0_pos : 0 < L0 := bfgsL0_pos hd₀ hη₀
  have hL0_eta : L0 * η₀ ≤ L0_eta_hi := by
    have h1 := bfgsL0_mul_d_eta_le hd₀ hη₀
    have h2 : L0 * η₀ = (L0 * ((d₀ : ℝ) * η₀)) / (d₀ : ℝ) := by field_simp [hd₀_pos.ne']
    rw [h2]; dsimp [L0_eta_hi]
    rw [show (1733 : ℝ) / (10000 * (d₀ : ℝ)) = (1733 / 10000) / (d₀ : ℝ) by ring]
    exact div_le_div_of_nonneg_right h1 hd₀_pos.le
  have hL0_le : L0 ≤ L0_hi := by
    have h1 : L0 ≤ L0_eta_hi / η₀ := (le_div_iff₀ hη₀_pos).mpr hL0_eta
    have h2 : L0_eta_hi / η₀ ≤ L0_eta_hi / η_min :=
      div_le_div_of_nonneg_left (by dsimp [L0_eta_hi]; positivity) hηm_pos hη
    exact h1.trans (h2.trans_eq (by dsimp [L0_eta_hi, L0_hi]; ring))
  have hL0_hi_pos : 0 < L0_hi := by dsimp [L0_hi]; positivity
  have hL0_hi_le : L0_hi ≤ 1 / 10 := by
    dsimp [L0_hi]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hd₀_r, hηm]
  have hα_hi_lt : (1 + L0_hi / 4) * L0_hi < 1 := by nlinarith only [hL0_hi_pos, hL0_hi_le]
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_le : c_lo ≤ c_eta := by
    dsimp [c_lo, c_eta]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hη, hηm_pos, hη₀_pos]
  have hSL0_eq : L0 / (1 - (1 - 1 / (2 * η₀))) = 2 * (L0 * η₀) := by
    field_simp [hη₀_pos.ne']; ring
  have hSR0_le : bfgsTeleQuad L0 (L0 / (1 - (1 - 1 / (2 * η₀)))) c_eta ≤ sr0 := by
    refine (bfgsTeleQuad_le_of_quad hL0_pos hL0_le hα_hi_lt
      (by rw [hSL0_eq]; positivity) (by rw [hSL0_eq]; linarith only [hL0_eta])
      hc_lo_pos hc_le hk0 h_k0sq hx0 h_x0q).trans h_sr0
  have hα_lt : (1 + L0 / 4) * L0 < 1 := by
    have h1 : (1 + L0 / 4) * L0 ≤ (1 + L0_hi / 4) * L0_hi :=
      mul_le_mul (by linarith only [hL0_le]) hL0_le hL0_pos.le (by linarith only [hL0_hi_pos])
    linarith only [h1, hα_hi_lt]
  have hSR0_nn : 0 ≤ bfgsTeleQuad L0 (L0 / (1 - (1 - 1 / (2 * η₀)))) c_eta :=
    bfgsTeleQuad_nonneg_cov hL0_pos.le hα_lt (by rw [hSL0_eq]; positivity)
  set W0 := Real.exp (2 * bfgsTeleQuad L0 (L0 / (1 - (1 - 1 / (2 * η₀)))) c_eta)
  have hW0_le : W0 ≤ w0 :=
    (Real.exp_le_exp.mpr (by linarith only [hSR0_le])).trans
      ((exp_le_taylor_five' (by linarith only [hSR0_nn, hSR0_le]) h_t0).trans h_w0)
  have hstep_gap : ∀ W w_hi cr : ℝ, 0 < W → W ≤ w_hi → 0 < w_hi →
      cr ≤ (1 - L0_hi ^ 2 / 4) / w_hi - L0_eta_hi / 2 →
      cr / η₀ ≤ 1 - bfgsRhoStep L0 W η₀ := fun W w_hi cr hW_pos hW_le hw_pos hcr ↦ by
    have hsub : bfgsRhoStep L0 W η₀ ≤ 1 - (1 - L0 ^ 2 / 4) / (W * η₀) + L0 / 2 := by
      rw [bfgsRhoStep_def]; exact min_le_right _ _
    have hnum_nn : 0 ≤ 1 - L0_hi ^ 2 / 4 := by nlinarith only [hL0_hi_pos, hL0_hi_le]
    have hnum_le : 1 - L0_hi ^ 2 / 4 ≤ 1 - L0 ^ 2 / 4 := by
      linarith only [pow_le_pow_left₀ hL0_pos.le hL0_le 2]
    have hdiv1 : (1 - L0_hi ^ 2 / 4) / (w_hi * η₀) ≤ (1 - L0 ^ 2 / 4) / (W * η₀) :=
      div_le_div₀ (by linarith only [hnum_nn, hnum_le]) hnum_le (mul_pos hW_pos hη₀_pos)
        (mul_le_mul_of_nonneg_right hW_le hη₀_pos.le)
    have hdiv_eq : (1 - L0_hi ^ 2 / 4) / (w_hi * η₀) = ((1 - L0_hi ^ 2 / 4) / w_hi) / η₀ := by
      field_simp [hw_pos.ne', hη₀_pos.ne']
    have hL0_div : L0 / 2 ≤ (L0_eta_hi / 2) / η₀ := by
      rw [le_div_iff₀ hη₀_pos]; linarith only [hL0_eta]
    have h1 : cr / η₀ ≤ ((1 - L0_hi ^ 2 / 4) / w_hi - L0_eta_hi / 2) / η₀ :=
      div_le_div_of_nonneg_right hcr hη₀_pos.le
    rw [sub_div, ← hdiv_eq] at h1; linarith only [h1, hdiv1, hL0_div, hsub]
  set rho1 := bfgsRhoStep L0 W0 η₀
  have hrho1_gap : cr1 / η₀ ≤ 1 - rho1 :=
    hstep_gap W0 w0 cr1 (Real.exp_pos _) hW0_le hw0_pos h_cr1
  have hr1_pos : 0 < 1 - rho1 := lt_of_lt_of_le (by positivity) hrho1_gap
  have hSL1_le : L0 / (1 - rho1) ≤ L0_eta_hi / cr1 := by
    rw [show L0 / (1 - rho1) = (L0 * η₀) / ((1 - rho1) * η₀) by
      field_simp [hr1_pos.ne', hη₀_pos.ne']]
    exact div_le_div₀ (by positivity) hL0_eta hcr1_pos ((div_le_iff₀ hη₀_pos).mp hrho1_gap)
  have hSR1_le : bfgsSR2Step d₀ η₀ ≤ sr1 := by
    rw [bfgsSR2Step_def]; dsimp only
    exact (bfgsTeleQuad_le_of_quad hL0_pos hL0_le hα_hi_lt (div_nonneg hL0_pos.le hr1_pos.le)
      hSL1_le hc_lo_pos hc_le hk1 h_k1sq hx1 h_x1q).trans h_sr1
  have hW1_le : bfgsWInv d₀ η₀ ≤ w1 := by
    rw [bfgsWInv_def]
    have hSR1_pos := bfgsSR2Step_pos hd₀ hη₀
    exact (Real.exp_le_exp.mpr (by linarith)).trans
      ((exp_le_taylor_five' (by linarith) h_t1).trans h_w1)
  refine ⟨hW1_le, ?_⟩
  rw [bfgsRho_def]
  exact hstep_gap (bfgsWInv d₀ η₀) w1 cr2 (zero_lt_one.trans_le (bfgsWInv_ge_one hd₀ hη₀))
    hW1_le hw1_pos h_cr2

/-! ### 2. Universal and Sharp `γ` Contraction Bounds -/

private lemma gamma_le_sqrt_three_mul_sqrt_q {d k : ℕ} {L μ : ℝ}
    (hd : 2 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    whitenedProjL2Coeff d k L μ / √q ≤ √3 * √q := by
  intro q
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hϰ : 1 ≤ condNumber L μ := one_le_condNumber_cov hμ hμL
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) (one_div_d_le_q hd hk_lt hμ hμL)
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  rcases le_or_gt (1 / 3 : ℝ) q with hq_ge | hq_lt
  · have h1 : whitenedProjL2Coeff d k L μ / √q ≤ 1 :=
      whitenedProjL2Coeff_div_sqrt_le_one hd hk_lt hμ hμL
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

private lemma amgm_sqrt_add {A r α : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hα : 0 < α) :
    (√A + r) ^ 2 ≤ (1 + α * r) * A + r ^ 2 + r / α := by
  have hsq : 0 ≤ (√(α * r * A) - √(r / α)) ^ 2 := sq_nonneg _
  have h1 : √(α * r * A) ^ 2 = α * r * A := Real.sq_sqrt (by positivity)
  have h2 : √(r / α) ^ 2 = r / α := Real.sq_sqrt (by positivity)
  have hprod : √(α * r * A) * √(r / α) = r * √A := by
    rw [← Real.sqrt_mul (by positivity),
      show α * r * A * (r / α) = r ^ 2 * A by field_simp [hα.ne'],
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have hA2 : √A ^ 2 = A := Real.sq_sqrt hA
  nlinarith

/-- Rational contraction-ratio upper bound `γ ≤ g` for fixed `(d, k)` with `q ≤ q_hi`. -/
theorem gamma_le_fixed_dk {d k : ℕ} {L μ u A q_hi g α r_hi : ℝ}
    (hd : 2 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ q_hi)
    (hu_eq : u = 1 - (k : ℝ) / (d : ℝ))
    (hA_eq : A = ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2)))
    (hu_lt : u < 1) (hA_nn : 0 ≤ A) (hg_pos : 0 < g) (hα_pos : 0 < α)
    (hr_hi_nn : 0 ≤ r_hi)
    (hr_bound : ((1 - r_hi) / (1 + r_hi)) ^ 2 ≤ (1 - q_hi) / (1 - u))
    (hc2_neg : g ^ 2 * u - (A + 2 * (α * A + 1 / α) + 1) -
      (α * A + 1 / α + 2) * r_hi - r_hi ^ 2 ≤ 0)
    (hQ0 : 0 ≤ g ^ 2 * u - A)
    (hQ1 : 0 ≤ (g ^ 2 * u - A) + (g ^ 2 * (4 - 2 * u) - (2 * A + α * A + 1 / α)) * r_hi +
      (g ^ 2 * u - (A + 2 * (α * A + 1 / α) + 1) - (α * A + 1 / α + 2) * r_hi - r_hi ^ 2) *
        r_hi ^ 2) :
    whitenedProjL2Coeff d k L μ / √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ g := by
  set q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hϰ : 1 ≤ condNumber L μ := one_le_condNumber_cov hμ hμL
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) (one_div_d_le_q hd hk_lt hμ hμL)
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  rw [div_le_iff₀ hsq_pos, whitenedProjL2Coeff_def]
  refine (min_le_right _ _).trans ?_
  set r := rhoWielandt L μ
  have hr_nn : 0 ≤ r := rhoWielandt_nonneg hμ hμL
  have hr_lt : r < 1 := rhoWielandt_lt_one hμ hμL
  set s := 1 / √(condNumber L μ)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_eq : s = (1 - r) / (1 + r) := by
    dsimp [s, r]; rw [rhoWielandt_def]
    have hsq : 0 < √(condNumber L μ) := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsq.ne', (by positivity : (0 : ℝ) < √(condNumber L μ) + 1).ne']; ring
  have hs_sq : s ^ 2 = 1 / condNumber L μ := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hq_eq : q = 1 - (1 - u) * s ^ 2 := by
    dsimp [q]; rw [hu_eq, hs_sq]
    field_simp [hd_pos.ne', (by linarith : 0 < condNumber L μ).ne']; ring
  have hr_le : r ≤ r_hi := by
    have hs_sq_ge : (1 - q_hi) / (1 - u) ≤ s ^ 2 := by
      rw [div_le_iff₀ (sub_pos.mpr hu_lt)]; linarith
    have hsr : ((1 - r_hi) / (1 + r_hi)) ^ 2 ≤ ((1 - r) / (1 + r)) ^ 2 := by
      rw [← hs_eq]; exact hr_bound.trans hs_sq_ge
    have hsr' : (1 - r_hi) / (1 + r_hi) ≤ (1 - r) / (1 + r) := by
      nlinarith [div_nonneg (sub_nonneg.mpr hr_lt.le) (by linarith : 0 ≤ 1 + r)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hsr'; linarith
  rw [← hA_eq]
  suffices hsq_le : (√A + r) ^ 2 ≤ (g * √q) ^ 2 by
    nlinarith [add_nonneg (Real.sqrt_nonneg A) hr_nn, mul_nonneg hg_pos.le hsq_pos.le]
  rw [mul_pow, Real.sq_sqrt hq_pos.le]
  refine (amgm_sqrt_add hA_nn hr_nn hα_pos).trans ?_
  have h1r_pos : 0 < (1 + r) ^ 2 := by positivity
  suffices hmul : 0 ≤ (1 + r) ^ 2 * (g ^ 2 * q - ((1 + α * r) * A + r ^ 2 + r / α)) by
    nlinarith
  have hpoly : (1 + r) ^ 2 * (g ^ 2 * q - ((1 + α * r) * A + r ^ 2 + r / α)) =
      (g ^ 2 * u - A) + (g ^ 2 * (4 - 2 * u) - (2 * A + α * A + 1 / α)) * r +
      (g ^ 2 * u - (A + 2 * (α * A + 1 / α) + 1)) * r ^ 2 -
      (α * A + 1 / α + 2) * r ^ 3 - r ^ 4 := by
    rw [hq_eq, hs_eq]; field_simp [(by linarith : 0 < 1 + r).ne']; ring
  rw [hpoly]
  set p0 := g ^ 2 * u - A
  set p1 := g ^ 2 * (4 - 2 * u) - (2 * A + α * A + 1 / α)
  set p2 := g ^ 2 * u - (A + 2 * (α * A + 1 / α) + 1)
  set b3 := α * A + 1 / α + 2
  set c2 := p2 - b3 * r_hi - r_hi ^ 2
  have hlb : p0 + p1 * r + c2 * r ^ 2 ≤ p0 + p1 * r + p2 * r ^ 2 - b3 * r ^ 3 - r ^ 4 := by
    have h1 : b3 * r ^ 3 ≤ b3 * r_hi * r ^ 2 := by
      have hr3 : r ^ 3 ≤ r_hi * r ^ 2 := by
        rw [show r ^ 3 = r * r ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hr_le (sq_nonneg r)
      have hb : 0 ≤ b3 := by dsimp [b3]; positivity
      exact (mul_le_mul_of_nonneg_left hr3 hb).trans_eq (by ring)
    have h2 : r ^ 4 ≤ r_hi ^ 2 * r ^ 2 := by
      rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_nn hr_le 2) (sq_nonneg r)
    have hsplit : c2 * r ^ 2 = p2 * r ^ 2 - b3 * r_hi * r ^ 2 - r_hi ^ 2 * r ^ 2 := by
      dsimp [c2]; ring
    linarith
  refine le_trans ?_ hlb
  rcases hr_hi_nn.eq_or_lt with hr0 | hr_pos
  · have : r = 0 := by linarith
    rw [this]; simpa using hQ0
  · have hconc : p0 + p1 * r + c2 * r ^ 2 =
        (1 - r / r_hi) * p0 + (r / r_hi) * (p0 + p1 * r_hi + c2 * r_hi ^ 2) +
        (-c2) * r * (r_hi - r) := by
      field_simp [hr_pos.ne']; ring
    rw [hconc]
    have h1 : 0 ≤ (1 - r / r_hi) * p0 :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hr_pos).mpr hr_le)) hQ0
    have h2 : 0 ≤ (r / r_hi) * (p0 + p1 * r_hi + c2 * r_hi ^ 2) :=
      mul_nonneg (div_nonneg hr_nn hr_pos.le) hQ1
    have h3 : 0 ≤ (-c2) * r * (r_hi - r) :=
      mul_nonneg (mul_nonneg (by linarith) hr_nn) (sub_nonneg.mpr hr_le)
    linarith

/-- Degree-6 Bernstein basis nonnegativity certificate on `[r_lo, r_hi]`. -/
theorem bernstein6_nonneg {a0 a1 a2 a3 a4 a5 a6 r_lo r_hi r : ℝ}
    (hr_lo : r_lo ≤ r) (hr_hi : r ≤ r_hi) (hL : r_lo < r_hi)
    (hc0 : 0 ≤ a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6)
    (hc1 : 0 ≤ 6 * (a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6) +
      (r_hi - r_lo) * (a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
        5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5))
    (hc2 : 0 ≤ 15 * (a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6) +
      5 * (r_hi - r_lo) * (a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
        5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5) +
      (r_hi - r_lo) ^ 2 * (a2 + 3 * a3 * r_lo + 6 * a4 * r_lo ^ 2 + 10 * a5 * r_lo ^ 3 +
        15 * a6 * r_lo ^ 4))
    (hc3 : 0 ≤ 20 * (a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6) +
      10 * (r_hi - r_lo) * (a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
        5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5) +
      4 * (r_hi - r_lo) ^ 2 * (a2 + 3 * a3 * r_lo + 6 * a4 * r_lo ^ 2 + 10 * a5 * r_lo ^ 3 +
        15 * a6 * r_lo ^ 4) +
      (r_hi - r_lo) ^ 3 * (a3 + 4 * a4 * r_lo + 10 * a5 * r_lo ^ 2 + 20 * a6 * r_lo ^ 3))
    (hc4 : 0 ≤ 15 * (a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6) +
      10 * (r_hi - r_lo) * (a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
        5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5) +
      6 * (r_hi - r_lo) ^ 2 * (a2 + 3 * a3 * r_lo + 6 * a4 * r_lo ^ 2 + 10 * a5 * r_lo ^ 3 +
        15 * a6 * r_lo ^ 4) +
      3 * (r_hi - r_lo) ^ 3 * (a3 + 4 * a4 * r_lo + 10 * a5 * r_lo ^ 2 + 20 * a6 * r_lo ^ 3) +
      (r_hi - r_lo) ^ 4 * (a4 + 5 * a5 * r_lo + 15 * a6 * r_lo ^ 2))
    (hc5 : 0 ≤ 6 * (a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
      a5 * r_lo ^ 5 + a6 * r_lo ^ 6) +
      5 * (r_hi - r_lo) * (a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
        5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5) +
      4 * (r_hi - r_lo) ^ 2 * (a2 + 3 * a3 * r_lo + 6 * a4 * r_lo ^ 2 + 10 * a5 * r_lo ^ 3 +
        15 * a6 * r_lo ^ 4) +
      3 * (r_hi - r_lo) ^ 3 * (a3 + 4 * a4 * r_lo + 10 * a5 * r_lo ^ 2 + 20 * a6 * r_lo ^ 3) +
      2 * (r_hi - r_lo) ^ 4 * (a4 + 5 * a5 * r_lo + 15 * a6 * r_lo ^ 2) +
      (r_hi - r_lo) ^ 5 * (a5 + 6 * a6 * r_lo))
    (hc6 : 0 ≤ a0 + a1 * r_hi + a2 * r_hi ^ 2 + a3 * r_hi ^ 3 + a4 * r_hi ^ 4 +
      a5 * r_hi ^ 5 + a6 * r_hi ^ 6) :
    0 ≤ a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 + a5 * r ^ 5 + a6 * r ^ 6 := by
  set x := r - r_lo; set y := r_hi - r; set L := r_hi - r_lo
  have hx : 0 ≤ x := sub_nonneg.mpr hr_lo
  have hy : 0 ≤ y := sub_nonneg.mpr hr_hi
  have hL_pos : 0 < L := sub_pos.mpr hL
  set q0 := a0 + a1 * r_lo + a2 * r_lo ^ 2 + a3 * r_lo ^ 3 + a4 * r_lo ^ 4 +
    a5 * r_lo ^ 5 + a6 * r_lo ^ 6
  set q1 := a1 + 2 * a2 * r_lo + 3 * a3 * r_lo ^ 2 + 4 * a4 * r_lo ^ 3 +
    5 * a5 * r_lo ^ 4 + 6 * a6 * r_lo ^ 5
  set q2 := a2 + 3 * a3 * r_lo + 6 * a4 * r_lo ^ 2 + 10 * a5 * r_lo ^ 3 + 15 * a6 * r_lo ^ 4
  set q3 := a3 + 4 * a4 * r_lo + 10 * a5 * r_lo ^ 2 + 20 * a6 * r_lo ^ 3
  set q4 := a4 + 5 * a5 * r_lo + 15 * a6 * r_lo ^ 2
  set q5 := a5 + 6 * a6 * r_lo
  have hkey : L ^ 6 * (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 + a5 * r ^ 5 +
      a6 * r ^ 6) =
      q0 * y ^ 6 +
      (6 * q0 + L * q1) * (x * y ^ 5) +
      (15 * q0 + 5 * L * q1 + L ^ 2 * q2) * (x ^ 2 * y ^ 4) +
      (20 * q0 + 10 * L * q1 + 4 * L ^ 2 * q2 + L ^ 3 * q3) * (x ^ 3 * y ^ 3) +
      (15 * q0 + 10 * L * q1 + 6 * L ^ 2 * q2 + 3 * L ^ 3 * q3 + L ^ 4 * q4) * (x ^ 4 * y ^ 2) +
      (6 * q0 + 5 * L * q1 + 4 * L ^ 2 * q2 + 3 * L ^ 3 * q3 + 2 * L ^ 4 * q4 + L ^ 5 * q5) *
        (x ^ 5 * y) +
      (a0 + a1 * r_hi + a2 * r_hi ^ 2 + a3 * r_hi ^ 3 + a4 * r_hi ^ 4 + a5 * r_hi ^ 5 +
        a6 * r_hi ^ 6) * x ^ 6 := by
    dsimp [x, y, L, q0, q1, q2, q3, q4, q5]; ring
  have hrhs : 0 ≤ L ^ 6 * (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 +
      a5 * r ^ 5 + a6 * r ^ 6) := by
    rw [hkey]; positivity
  exact nonneg_of_mul_nonneg_right hrhs (pow_pos hL_pos 6)

/-- AM-GM contraction-ratio upper bound `γ ≤ g` uniformly over `d ≥ d_min ≥ 3` and `q ≤ q_hi`. -/
theorem gamma_le_of_amgm {d d_min k : ℕ} {L μ q_hi g α r_hi : ℝ}
    (hd_min : 3 ≤ d_min) (hd : d_min ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ q_hi)
    (hg_pos : 0 < g) (hα_pos : 0 < α) (hr_hi_nn : 0 ≤ r_hi)
    (hr_bound : ((1 - r_hi) / (1 + r_hi)) ^ 2 ≤ 1 - q_hi)
    (hf0 : (r_hi + 1 / α) * (1 + r_hi) ^ 2 ≤ 4 * g ^ 2)
    (hfum : ∀ r : ℝ, 0 ≤ r → r ≤ r_hi →
      let c : ℝ := 2 / ((d_min : ℝ) + 2)
      let U : ℝ := (1 - r) ^ 2 - (1 - q_hi) * (1 + r) ^ 2
      0 ≤ g ^ 2 * q_hi * (1 - r) ^ 4 -
        (1 + α * r) * ((1 - c) * U ^ 2 + c * U * (1 - r) ^ 2) -
        (r ^ 2 + r / α) * (1 - r) ^ 4) :
    whitenedProjL2Coeff d k L μ / √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ g := by
  set q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hϰ : 1 ≤ condNumber L μ := one_le_condNumber_cov hμ hμL
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) (one_div_d_le_q hd2 hk_lt hμ hμL)
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  rw [div_le_iff₀ hsq_pos, whitenedProjL2Coeff_def]
  refine (min_le_right _ _).trans ?_
  set r := rhoWielandt L μ
  have hr_nn : 0 ≤ r := rhoWielandt_nonneg hμ hμL
  have hr_lt : r < 1 := rhoWielandt_lt_one hμ hμL
  set s := 1 / √(condNumber L μ)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_eq : s = (1 - r) / (1 + r) := by
    dsimp [s, r]; rw [rhoWielandt_def]
    have hsq : 0 < √(condNumber L μ) := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsq.ne', (by positivity : (0 : ℝ) < √(condNumber L μ) + 1).ne']; ring
  have hs_sq : s ^ 2 = 1 / condNumber L μ := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  set u : ℝ := 1 - (k : ℝ) / (d : ℝ)
  have hu_nn : 0 ≤ u := by
    dsimp [u]; have : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hk_lt.le)
    linarith
  have hu_le1 : u ≤ 1 := by
    dsimp [u]
    have : 0 ≤ (k : ℝ) / (d : ℝ) := by positivity
    linarith
  have hq_eq : q = 1 - (1 - u) * s ^ 2 := by
    dsimp [q, u]; rw [hs_sq]; field_simp [hd_pos.ne', (by linarith : 0 < condNumber L μ).ne']; ring
  have hr_le : r ≤ r_hi := by
    have hs_sq_ge : 1 - q_hi ≤ s ^ 2 := by
      have : (1 - u) * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg s) (by linarith)
      linarith
    have hsr : ((1 - r_hi) / (1 + r_hi)) ^ 2 ≤ ((1 - r) / (1 + r)) ^ 2 := by
      rw [← hs_eq]; exact hr_bound.trans hs_sq_ge
    have hsr' : (1 - r_hi) / (1 + r_hi) ≤ (1 - r) / (1 + r) := by
      nlinarith [div_nonneg (sub_nonneg.mpr hr_lt.le) (by linarith : 0 ≤ 1 + r)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hsr'; linarith
  set A := ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))
  set c : ℝ := 2 / ((d_min : ℝ) + 2)
  have hc_lt1 : c < 1 := by
    dsimp [c]; have : (3 : ℝ) ≤ (d_min : ℝ) := by exact_mod_cast hd_min
    rw [div_lt_one (by linarith)]; linarith
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hA_le : A ≤ (1 - c) * u ^ 2 + c * u := by
    have hA_id : A = u ^ 2 + (2 / ((d : ℝ) + 2)) * (u * (1 - u)) := by
      dsimp [A, u]; rw [Nat.cast_sub hk_lt.le]
      field_simp [hd_pos.ne', (by linarith : (0 : ℝ) < (d : ℝ) + 2).ne']
      ring
    have hc_ge : 2 / ((d : ℝ) + 2) ≤ c := by
      dsimp [c]; have hd_le : (d_min : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
    rw [hA_id, show (1 - c) * u ^ 2 + c * u = u ^ 2 + c * (u * (1 - u)) by ring]
    linarith [mul_le_mul_of_nonneg_right hc_ge (mul_nonneg hu_nn (sub_nonneg.mpr hu_le1))]
  suffices hsq_le : (√A + r) ^ 2 ≤ (g * √q) ^ 2 by
    nlinarith [add_nonneg (Real.sqrt_nonneg A) hr_nn, mul_nonneg hg_pos.le hsq_pos.le]
  rw [mul_pow, Real.sq_sqrt hq_pos.le]
  refine (amgm_sqrt_add hA_nn hr_nn hα_pos).trans ?_
  have hstep : (1 + α * r) * A + r ^ 2 + r / α ≤
      (1 + α * r) * ((1 - c) * u ^ 2 + c * u) + r ^ 2 + r / α := by
    linarith [mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 1 + α * r)]
  refine hstep.trans ?_
  set u_max := 1 - (1 - q_hi) / s ^ 2
  have hu_le_umax : u ≤ u_max := by
    dsimp [u_max]
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos hs_pos)]
    linarith
  have humax_nn : 0 ≤ u_max := hu_nn.trans hu_le_umax
  let f : ℝ → ℝ := fun v ↦
    g ^ 2 * (1 - (1 - v) * s ^ 2) - ((1 + α * r) * ((1 - c) * v ^ 2 + c * v) + r ^ 2 + r / α)
  suffices hf_u : 0 ≤ f u by dsimp [f] at hf_u; rw [hq_eq]; linarith
  have hf_zero : 0 ≤ f 0 := by
    dsimp [f]; simp only [sub_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_add]
    have h1 : (1 + r) ^ 2 * (g ^ 2 * (1 - s ^ 2) - (r ^ 2 + r / α)) =
        r * (4 * g ^ 2 - (r + 1 / α) * (1 + r) ^ 2) := by
      rw [hs_eq]; field_simp [(by linarith : 0 < 1 + r).ne']; ring
    have h2 : (r + 1 / α) * (1 + r) ^ 2 ≤ (r_hi + 1 / α) * (1 + r_hi) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
        (by positivity)
    have h3 : 0 ≤ (1 + r) ^ 2 * (g ^ 2 * (1 - s ^ 2) - (r ^ 2 + r / α)) := by
      rw [h1]; exact mul_nonneg hr_nn (by linarith)
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  have hf_umax : 0 ≤ f u_max := by
    have h1mr : 0 < (1 - r) ^ 4 := pow_pos (sub_pos.mpr hr_lt) 4
    have hU_eq : (1 - r) ^ 2 * u_max = (1 - r) ^ 2 - (1 - q_hi) * (1 + r) ^ 2 := by
      dsimp [u_max]; rw [hs_eq]; field_simp [(sub_pos.mpr hr_lt).ne', (by linarith : 0 < 1 + r).ne']
    have hq_um : 1 - (1 - u_max) * s ^ 2 = q_hi := by
      dsimp [u_max]; field_simp [(sq_pos_of_pos hs_pos).ne']; ring
    have hmul : (1 - r) ^ 4 * f u_max =
        g ^ 2 * q_hi * (1 - r) ^ 4 -
        (1 + α * r) * ((1 - c) * ((1 - r) ^ 2 - (1 - q_hi) * (1 + r) ^ 2) ^ 2 +
          c * ((1 - r) ^ 2 - (1 - q_hi) * (1 + r) ^ 2) * (1 - r) ^ 2) -
        (r ^ 2 + r / α) * (1 - r) ^ 4 := by
      dsimp [f]; rw [hq_um, ← hU_eq]; ring
    exact nonneg_of_mul_nonneg_right (hmul ▸ hfum r hr_nn hr_le) h1mr
  rcases humax_nn.eq_or_lt with hum0 | hum_pos
  · have : u = 0 := le_antisymm (hu_le_umax.trans_eq hum0.symm) hu_nn
    rwa [this]
  · have hconc : f u = (1 - u / u_max) * f 0 + (u / u_max) * f u_max +
        (1 + α * r) * (1 - c) * u * (u_max - u) := by
      dsimp [f]; field_simp [hum_pos.ne']; ring
    rw [hconc]
    have h1 : 0 ≤ (1 - u / u_max) * f 0 :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hum_pos).mpr hu_le_umax)) hf_zero
    have h2 : 0 ≤ (u / u_max) * f u_max := mul_nonneg (div_nonneg hu_nn hum_pos.le) hf_umax
    have h3 : 0 ≤ (1 + α * r) * (1 - c) * u * (u_max - u) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hu_nn)
        (sub_nonneg.mpr hu_le_umax)
    linarith

/-! ### 3. Branch 0: `(1 - q) * η₀ ≤ 0.55` -/

/-- Branch 0 coverage: establishes `bfgsBound0` whenever `(1 - q) * η₀ ≤ 55 / 100`. -/
theorem bfgs_coverage_branch0 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hbranch : (1 - (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))) * η₀ ≤ 55 / 100) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound0 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  intro q; rw [bfgsBound0_def]; dsimp only
  set γ := whitenedProjL2Coeff d k L μ / √q
  set W_inv := bfgsWInv d η₀; set ρ := bfgsRho d η₀; set L0 := bfgsL0 d η₀
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hη₀_pos : 0 < η₀ := by linarith
  have hq_ge : 1 / (d : ℝ) ≤ q := one_div_d_le_q hd hk_lt hμ hμL
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hγ_nn : 0 ≤ γ := gamma_nonneg_cov hμ hμL
  have hγ_le : γ ≤ 1 := whitenedProjL2Coeff_div_sqrt_le_one hd hk_lt hμ hμL
  have hW_ge : 1 ≤ W_inv := bfgsWInv_ge_one hd hη₀
  have hW_le : W_inv ≤ 13 / 10 :=
    (bfgsWInv_antitone_dim le_rfl hd hη₀).trans (by linarith [bfgsWInv_two_le hη₀])
  have hρ_pos : 0 < ρ := bfgsRho_pos hd hη₀
  have hρ_lt : ρ < 1 := bfgsRho_lt_one hη₀
  have h1ρ_ge : (725 / 1000 : ℝ) / η₀ ≤ 1 - ρ :=
    (by linarith [one_sub_bfgsRho_two_ge hη₀] : (725 / 1000 : ℝ) / η₀ ≤ 1 - bfgsRho 2 η₀).trans
      (sub_le_sub_left (bfgsRho_antitone_dim le_rfl hd hη₀) 1)
  have h1q_le : 1 - q ≤ (55 / 100 : ℝ) / η₀ := (le_div_iff₀ hη₀_pos).mpr hbranch
  have hqρ_ge : (175 / 1000 : ℝ) / η₀ ≤ q - ρ := by
    have : (175 / 1000 : ℝ) / η₀ = (725 / 1000) / η₀ - (55 / 100) / η₀ := by ring
    linarith
  have hqρ_pos : 0 < q - ρ := lt_of_lt_of_le (by positivity) hqρ_ge
  refine ⟨by linarith, ?_⟩
  have hL0_pos : 0 < L0 := bfgsL0_pos hd hη₀
  have hdL0 : (d : ℝ) * L0 ≤ (1733 / 10000 : ℝ) / η₀ := by
    rw [le_div_iff₀ hη₀_pos]
    linarith [bfgsL0_mul_d_eta_le hd hη₀, show (d : ℝ) * L0 * η₀ = L0 * ((d : ℝ) * η₀) by ring]
  have hL0_le : L0 ≤ 1733 / 20000 := by
    have : L0 ≤ (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) := by
      rw [le_div_iff₀ (by positivity)]; linarith [bfgsL0_mul_d_eta_le hd hη₀]
    have h2 : (1733 / 10000 : ℝ) / ((d : ℝ) * η₀) ≤ (1733 / 10000) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hterm1 : 2 * (d : ℝ) * L0 ≤ 3466 / 10000 := by
    have : (1733 / 10000 : ℝ) / η₀ ≤ 1733 / 10000 := div_le_self (by norm_num) hη₀
    linarith
  have hterm2 : 2 * (d : ℝ) * (L0 * ρ / (q - ρ)) ≤ 2 := by
    have h1 : 2 * (d : ℝ) * (L0 * ρ / (q - ρ)) = 2 * ((d : ℝ) * L0 * ρ) / (q - ρ) := by ring
    rw [h1, div_le_iff₀ hqρ_pos]
    have hnum : (d : ℝ) * L0 * ρ ≤ (1733 / 10000 : ℝ) / η₀ :=
      (mul_le_of_le_one_right (by positivity) hρ_lt.le).trans hdL0
    have hcmp : (1733 / 10000 : ℝ) / η₀ ≤ (175 / 1000) / η₀ :=
      div_le_div_of_nonneg_right (by norm_num) hη₀_pos.le
    linarith
  have hterm3 : (ρ * L0 / q) / 2 ≤ 1 / 10 := by
    have h1 : ρ * L0 / q ≤ (d : ℝ) * L0 := by
      rw [div_le_iff₀ hq_pos]
      have h2 : ρ * L0 ≤ L0 := mul_le_of_le_one_left hL0_pos.le hρ_lt.le
      have h3 : L0 ≤ (d : ℝ) * L0 * q := by
        have := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ (d : ℝ) * L0)
        rwa [show (d : ℝ) * L0 * (1 / (d : ℝ)) = L0 by field_simp [hd_pos.ne']] at this
      linarith
    have h2 : (d : ℝ) * L0 ≤ 1733 / 10000 := hdL0.trans (div_le_self (by norm_num) hη₀)
    linarith
  have hpsi0_nn : 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (L0 * ρ / (q - ρ)) := by
    have : 0 ≤ (d : ℝ) * (η₀ - 1) := mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀)
    positivity
  have hpsi0_le : (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (L0 * ρ / (q - ρ)) ≤ (d : ℝ) * (η₀ - 1) + 23466 / 10000 := by linarith
  have hinner : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (L0 * ρ / (q - ρ))) + (ρ * L0 / q) / 2 ≤
      (d : ℝ) * (η₀ - 1) + 24466 / 10000 := by
    have : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (L0 * ρ / (q - ρ))) ≤
        (d : ℝ) * (η₀ - 1) + 23466 / 10000 :=
      (mul_le_of_le_one_left hpsi0_nn hγ_le).trans hpsi0_le
    linarith
  have hpref : (1 + ρ * L0 / 2) * W_inv ≤ 136 / 100 := by
    have h1 : 1 + ρ * L0 / 2 ≤ 1044 / 1000 := by nlinarith
    nlinarith
  have hinner_nn : 0 ≤ γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
      2 * (d : ℝ) * (L0 * ρ / (q - ρ))) + (ρ * L0 / q) / 2 := by positivity
  calc (1 + ρ * L0 / 2) * W_inv * (γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 +
        2 * (d : ℝ) * (L0 * ρ / (q - ρ))) + (ρ * L0 / q) / 2)
      ≤ (136 / 100) * ((d : ℝ) * (η₀ - 1) + 24466 / 10000) :=
        mul_le_mul hpref hinner hinner_nn (by norm_num)
    _ ≤ 2 * (d : ℝ) * η₀ := by nlinarith

end Papers.arxiv_2303_16188
