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

public import Papers.arxiv_2303_16188.BlockBFGSCoverage
public import Papers.arxiv_2303_16188.BlockBFGSRegimeBounds

/-!
# Dimension-2 Parameter-Space Coverage for Randomized Block BFGS/DFP

This module provides the degree-4 polynomial coefficient-domination lemma `b2_poly_le`
and establishes complete coverage `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2` for `d = 2`,
`k = 1`, `0 < μ ≤ L`, `1 ≤ η₀`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.b2_poly_le`: symbolic degree-4 expansion and coefficient
  upper bound for `bfgsBound2_of_box`.
- `Papers.arxiv_2303_16188.bfgs_coverage_dim2`: complete coverage disjunction for `d = 2`.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): dimension-2 quantitative
  invariant verification.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_16188

/-- Symbolic degree-4 polynomial upper bound matching the `hpoly` goal of `bfgsBound2_of_box`. -/
theorem b2_poly_le {d_min k_exp : ℕ}
    {q_lo sq_lo g_hi η_lo w_hi cr_lo u_exp vcap_hi C2 ek_lo x b0 b1 b2 b3 b4 : ℝ}
    (hx0 : 0 ≤ x)
    (hb0 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      ((1 + L0_hi / 2) * w_hi) * (g_hi * (1 / 2)) ≤ b0)
    (hb1 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * L0_hi / (2 * q_lo)
      let pref_c : ℝ := (1 + L0_hi / 2) * w_hi / sq_lo
      let vss_c : ℝ := 2 * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let c_t3 : ℝ := pref_c * vss_c * (u_exp * cL / sq_lo) / cr_lo
      let A2 : ℝ := pref_c * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let B2 : ℝ := C2 / ek_lo
      let D2 : ℝ := pref_c * vcap_hi * (u_exp * cL / sq_lo) /
        (4 * (1 - beta_C_hi) * (d_min : ℝ))
      ((1 + L0_hi / 2) * w_hi) *
        (g_hi * (-(1 / 2) + (A2 + c_t3 * B2) / (1 - beta_C_hi)) + D2) ≤ b1)
    (hb2 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * L0_hi / (2 * q_lo)
      let pref_c : ℝ := (1 + L0_hi / 2) * w_hi / sq_lo
      let vss_c : ℝ := 2 * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let c_t3 : ℝ := pref_c * vss_c * (u_exp * cL / sq_lo) / cr_lo
      let A1 : ℝ := cL / ((d_min : ℝ) * q_lo)
      let A2 : ℝ := pref_c * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let B1 : ℝ := (k_exp : ℝ) / (d_min : ℝ)
      let D1 : ℝ := cL / (4 * (d_min : ℝ) ^ 2 * q_lo)
      let D2 : ℝ := pref_c * vcap_hi * (u_exp * cL / sq_lo) /
        (4 * (1 - beta_C_hi) * (d_min : ℝ))
      ((1 + L0_hi / 2) * w_hi) *
        (g_hi * (cL / (d_min : ℝ) +
          (A1 - A2 * (1 + cr_lo) + c_t3 * B1) / (1 - beta_C_hi)) + D1 - D2 * cr_lo) ≤ b2)
    (hb3 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * L0_hi / (2 * q_lo)
      let pref_c : ℝ := (1 + L0_hi / 2) * w_hi / sq_lo
      let vss_c : ℝ := 2 * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let c_t3 : ℝ := pref_c * vss_c * (u_exp * cL / sq_lo) / cr_lo
      let A1 : ℝ := cL / ((d_min : ℝ) * q_lo)
      let A2 : ℝ := pref_c * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let B1 : ℝ := (k_exp : ℝ) / (d_min : ℝ)
      let D1 : ℝ := cL / (4 * (d_min : ℝ) ^ 2 * q_lo)
      ((1 + L0_hi / 2) * w_hi) *
        (g_hi * ((-A1 * cr_lo + A2 * (cr_lo + 2 * cL / (d_min : ℝ)) -
          2 * c_t3 * B1 * cr_lo) / (1 - beta_C_hi)) - D1 * cr_lo) ≤ b3)
    (hb4 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / ((d_min : ℝ) * η_lo)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * L0_hi / (2 * q_lo)
      let pref_c : ℝ := (1 + L0_hi / 2) * w_hi / sq_lo
      let vss_c : ℝ := 2 * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let c_t3 : ℝ := pref_c * vss_c * (u_exp * cL / sq_lo) / cr_lo
      let A2 : ℝ := pref_c * g_hi * u_exp * cL / ((1 - g_hi) * sq_lo)
      let B1 : ℝ := (k_exp : ℝ) / (d_min : ℝ)
      ((1 + L0_hi / 2) * w_hi) *
        (g_hi * ((-A2 * cr_lo * (2 * cL / (d_min : ℝ)) +
          c_t3 * B1 * cr_lo ^ 2) / (1 - beta_C_hi))) ≤ b4) :
    (let cL : ℝ := 1733 / 10000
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
      (1 + L0_hi / 2) * w_hi * (g_hi * (base_half + sum_p) + (pm1 + pm2))) ≤
      b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 := by
  dsimp only at hb0 hb1 hb2 hb3 hb4 ⊢
  have hexp :
      (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi *
        (g_hi * (1 / 2 - x / 2 + 1733 / 10000 / (d_min : ℝ) * x ^ 2 +
          ((1 - cr_lo * x) * (1733 / 10000 / ((d_min : ℝ) * q_lo)) * x ^ 2 +
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * g_hi * u_exp *
              (1733 / 10000) / ((1 - g_hi) * sq_lo) * (1 - cr_lo * x) * x *
              (1 - x + 2 * (1733 / 10000) / (d_min : ℝ) * x ^ 2) +
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo *
              (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
              (u_exp * (1733 / 10000) / sq_lo) / cr_lo *
              ((k_exp : ℝ) * x ^ 2 * (1 - cr_lo * x) ^ 2 / (d_min : ℝ) + C2 / ek_lo * x)) /
            (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
              (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo))) +
          ((1 - cr_lo * x) * (1733 / 10000) * x ^ 2 / (4 * (d_min : ℝ) ^ 2 * q_lo) +
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * vcap_hi *
              (u_exp * (1 - cr_lo * x) * (1733 / 10000) / sq_lo) * x /
              (4 * (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
                (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)))) =
      ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi * (g_hi * (1 / 2))) +
      ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi *
        (g_hi * (-(1 / 2) +
          ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * g_hi * u_exp *
              (1733 / 10000) / ((1 - g_hi) * sq_lo) +
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo *
              (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
              (u_exp * (1733 / 10000) / sq_lo) / cr_lo * (C2 / ek_lo)) /
          (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
            (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo))) +
          (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * vcap_hi *
            (u_exp * (1733 / 10000) / sq_lo) /
            (4 * (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
              (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)))) * x +
      ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi *
        (g_hi * (1733 / 10000 / (d_min : ℝ) +
          (1733 / 10000 / ((d_min : ℝ) * q_lo) -
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * g_hi * u_exp *
              (1733 / 10000) / ((1 - g_hi) * sq_lo) * (1 + cr_lo) +
            (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo *
              (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
              (u_exp * (1733 / 10000) / sq_lo) / cr_lo * ((k_exp : ℝ) / (d_min : ℝ))) /
          (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
            (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo))) +
          1733 / 10000 / (4 * (d_min : ℝ) ^ 2 * q_lo) -
          (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * vcap_hi *
            (u_exp * (1733 / 10000) / sq_lo) /
            (4 * (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
              (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo)) * (d_min : ℝ)) * cr_lo)) *
        x ^ 2 +
      ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi *
        (g_hi * ((-(1733 / 10000 / ((d_min : ℝ) * q_lo)) * cr_lo +
          (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * g_hi * u_exp *
            (1733 / 10000) / ((1 - g_hi) * sq_lo) * (cr_lo + 2 * (1733 / 10000) / (d_min : ℝ)) -
          2 * ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo *
            (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
            (u_exp * (1733 / 10000) / sq_lo) / cr_lo) * ((k_exp : ℝ) / (d_min : ℝ)) * cr_lo) /
          (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
            (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo))) -
          1733 / 10000 / (4 * (d_min : ℝ) ^ 2 * q_lo) * cr_lo)) * x ^ 3 +
      ((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi *
        (g_hi * ((-((1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo * g_hi * u_exp *
          (1733 / 10000) / ((1 - g_hi) * sq_lo)) * cr_lo * (2 * (1733 / 10000) / (d_min : ℝ)) +
          (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) * w_hi / sq_lo *
            (2 * g_hi * u_exp * (1733 / 10000) / ((1 - g_hi) * sq_lo)) *
            (u_exp * (1733 / 10000) / sq_lo) / cr_lo * ((k_exp : ℝ) / (d_min : ℝ)) * cr_lo ^ 2) /
          (1 - (1 + 1733 / 10000 / ((d_min : ℝ) * η_lo) / 2) *
            (1733 / 10000 / ((d_min : ℝ) * η_lo)) / (2 * q_lo))))) * x ^ 4 := by
    ring
  rw [hexp]
  have h1 := mul_le_mul_of_nonneg_right hb1 hx0
  have h2 := mul_le_mul_of_nonneg_right hb2 (pow_nonneg hx0 2)
  have h3 := mul_le_mul_of_nonneg_right hb3 (pow_nonneg hx0 3)
  have h4 := mul_le_mul_of_nonneg_right hb4 (pow_nonneg hx0 4)
  linarith

private lemma gamma_d2_q60 {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ) ≤ (3 / 5)) :
    whitenedProjL2Coeff 2 1 L μ /
      √(1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ)) ≤ (869 / 1000) :=
  gamma_le_fixed_dk (d := 2) (k := 1) (u := 1 / 2) (A := 3 / 8) (q_hi := (3 / 5))
    (g := (869 / 1000)) (α := (11 / 10)) (r_hi := (7 / 125))
    (by omega) (by omega) hμ hμL hq_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma gamma_d2_q70 {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ) ≤ (7 / 10)) :
    whitenedProjL2Coeff 2 1 L μ /
      √(1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ)) ≤ (89 / 100) :=
  gamma_le_fixed_dk (d := 2) (k := 1) (u := 1 / 2) (A := 3 / 8) (q_hi := (7 / 10))
    (g := (89 / 100)) (α := (13 / 10)) (r_hi := (16 / 125))
    (by omega) (by omega) hμ hμL hq_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma gamma_d2_q78 {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ) ≤ (39 / 50)) :
    whitenedProjL2Coeff 2 1 L μ /
      √(1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ)) ≤ (93 / 100) :=
  gamma_le_fixed_dk (d := 2) (k := 1) (u := 1 / 2) (A := 3 / 8) (q_hi := (39 / 50))
    (g := (93 / 100)) (α := (13 / 10)) (r_hi := (203 / 1000))
    (by omega) (by omega) hμ hμL hq_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma gamma_d2_q82 {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ) ≤ (41 / 50)) :
    whitenedProjL2Coeff 2 1 L μ /
      √(1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ)) ≤ (24 / 25) :=
  gamma_le_fixed_dk (d := 2) (k := 1) (u := 1 / 2) (A := 3 / 8) (q_hi := (41 / 50))
    (g := (24 / 25)) (α := (13 / 10)) (r_hi := (1 / 4))
    (by omega) (by omega) hμ hμL hq_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (11 / 10) ≤ η₀) (hη_hi : η₀ ≤ (21 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (11 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (1627 / 2000) (413 / 1250) (1733 / 10000) (14143 / 10000) (3313 / 5000)
    (7067 / 10000) (813 / 2500) (6539 / 50000) (1299 / 1000) (7253 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (10 / 21) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 3) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (11 / 10) (10 / 21)
    (1299 / 1000) (7253 / 10000) (13747 / 21000) (15117 / 5000) (2617 / 5000) (3577 / 2500)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (21 / 10) ≤ η₀) (hη_hi : η₀ ≤ (29 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (21 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (7153 / 10000) (2237 / 10000) (1733 / 10000) (14143 / 10000) (3317 / 5000)
    (621 / 1000) (443 / 2000) (6531 / 50000) (6493 / 5000) (454 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (10 / 29) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 4) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (21 / 10) (10 / 29)
    (6493 / 5000) (454 / 625) (2717 / 3625) (71147 / 10000) (302 / 625) (8153 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_c {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (29 / 10) ≤ η₀) (hη_hi : η₀ ≤ (17 / 5)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (29 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (1707 / 2500) (373 / 2000) (16213 / 100000) (13831 / 10000) (1359 / 2000)
    (5857 / 10000) (1849 / 10000) (12753 / 100000) (6453 / 5000) (7313 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (5 / 17) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 5) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (29 / 10) (5 / 17)
    (6453 / 5000) (7313 / 10000) (26687 / 34000) (69879 / 5000) (264 / 625) (8343 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_d {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (17 / 5) ≤ η₀) (hη_hi : η₀ ≤ (37 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (17 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (3349 / 5000) (427 / 2500) (7179 / 50000) (13327 / 10000) (7069 / 10000)
    (5633 / 10000) (847 / 5000) (6129 / 50000) (12779 / 10000) (739 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (10 / 37) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 5) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (17 / 5) (10 / 37)
    (12779 / 10000) (739 / 1000) (2961 / 3700) (148249 / 10000) (2221 / 5000) (16969 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_e {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (37 / 10) ≤ η₀) (hη_hi : η₀ ≤ 4) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (37 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (1659 / 2500) (1631 / 10000) (3371 / 25000) (1637 / 1250) (7201 / 10000)
    (553 / 1000) (1617 / 10000) (11557 / 100000) (12601 / 10000) (7501 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 4) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 5) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (37 / 10) (1 / 4)
    (12601 / 10000) (7501 / 10000) (32499 / 40000) (155281 / 10000) (457 / 1000) (17293 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_f {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : 4 ≤ η₀) (hη_hi : η₀ ≤ (22 / 5)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (12421 / 10000) ∧ (476 / 625) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 4) (by omega) hd_ge
      (by norm_num) hη_lo (6583 / 10000) (391 / 2500) (6371 / 50000) (12903 / 10000) (1463 / 2000)
      (2721 / 5000) (31 / 200) (5419 / 50000) (12421 / 10000) (476 / 625) <;> norm_num
  have hx_lo : (5 / 22) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) 4 (5 / 22)
    (12421 / 10000) (476 / 625) (1137 / 1375) (71913 / 2500) (1963 / 5000) (2207 / 1250)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_g {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (22 / 5) ≤ η₀) (hη_hi : η₀ ≤ (49 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (22 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (6523 / 10000) (297 / 2000) (2973 / 25000) (6343 / 5000) (931 / 1250)
    (334 / 625) (1473 / 10000) (5021 / 50000) (489 / 400) (1549 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (10 / 49) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (22 / 5) (10 / 49)
    (489 / 400) (1549 / 2000) (8251 / 9800) (77179 / 2500) (829 / 2000) (18071 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_50_h {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : (49 / 10) ≤ η₀) (hη_hi : η₀ ≤ 5) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (49 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (6461 / 10000) (701 / 5000) (689 / 6250) (12467 / 10000) (7587 / 10000)
    (1049 / 2000) (1391 / 10000) (9231 / 100000) (3007 / 2500) (197 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 5) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 2) (869 / 1000) (49 / 10) (1 / 5)
    (3007 / 2500) (197 / 250) (1053 / 1250) (154691 / 5000) (4007 / 10000) (2141 / 1250)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_60_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (89 / 100))
    (hη_lo : (27 / 20) ≤ η₀) (hη_hi : η₀ ≤ (63 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (27 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (971 / 1250) (1453 / 5000) (1733 / 10000) (14143 / 10000) (663 / 1000)
    (3373 / 5000) (2867 / 10000) (1307 / 10000) (3247 / 2500) (3629 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 63) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 4) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (3 / 5) (89 / 100) (27 / 20) (20 / 63)
    (3247 / 2500) (3629 / 5000) (12121 / 15750) (50381 / 10000) (4581 / 10000) (769 / 500)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_60_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (89 / 100))
    (hη_lo : (63 / 20) ≤ η₀) (hη_hi : η₀ ≤ (97 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (63 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (3379 / 5000) (891 / 5000) (15219 / 100000) (6779 / 5000) (6941 / 10000)
    (717 / 1250) (883 / 5000) (3121 / 25000) (12837 / 10000) (1471 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 97) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (3 / 5) (89 / 100) (63 / 20) (20 / 97)
    (12837 / 10000) (1471 / 2000) (8229 / 9700) (79437 / 5000) (4093 / 10000) (4137 / 2500)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_60_c {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (89 / 100))
    (hη_lo : (97 / 20) ≤ η₀) (hη_hi : η₀ ≤ 6) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (97 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (3233 / 5000) (141 / 1000) (5553 / 50000) (1561 / 1250) (7573 / 10000)
    (2627 / 5000) (699 / 5000) (93 / 1000) (2409 / 2000) (1967 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 6) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 5) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (3 / 5) (89 / 100) (97 / 20) (1 / 6)
    (2409 / 2000) (1967 / 2500) (13033 / 15000) (54897 / 5000) (919 / 2000) (3297 / 2000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_70_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (7 / 10) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (93 / 100))
    (hη_lo : (9 / 5) ≤ η₀) (hη_hi : η₀ ≤ (47 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (9 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (7343 / 10000) (1223 / 5000) (1733 / 10000) (14143 / 10000) (6633 / 10000)
    (797 / 1250) (2419 / 10000) (1633 / 12500) (6493 / 5000) (3631 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (10 / 47) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 5) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (7 / 10) (93 / 100) (9 / 5) (10 / 47)
    (6493 / 5000) (3631 / 5000) (19869 / 23500) (16393 / 2500) (4467 / 10000) (15339 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_70_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (7 / 10) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (93 / 100))
    (hη_lo : (47 / 10) ≤ η₀) (hη_hi : η₀ ≤ 8) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (47 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (1621 / 2500) (717 / 5000) (2271 / 20000) (251 / 200) (3767 / 5000)
    (2641 / 5000) (711 / 5000) (4767 / 50000) (12101 / 10000) (7829 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 8) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (7 / 10) (93 / 100) (47 / 10) (1 / 8)
    (12101 / 10000) (7829 / 10000) (72171 / 80000) (57021 / 5000) (87 / 200) (8041 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_78_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (39 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (24 / 25))
    (hη_lo : (5 / 2) ≤ η₀) (hη_hi : η₀ ≤ (137 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (5 / 2))
    (by omega) hd_ge (by norm_num) hη_lo
    (3483 / 5000) (1013 / 5000) (1733 / 10000) (14143 / 10000) (1327 / 2000)
    (378 / 625) (251 / 1250) (653 / 5000) (2597 / 2000) (1453 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 137) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by
      linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 7) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (39 / 50) (24 / 25) (5 / 2) (20 / 137)
    (2597 / 2000) (1453 / 2000) (12247 / 13700) (99337 / 10000) (4051 / 10000) (7591 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_78_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (39 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (24 / 25))
    (hη_lo : (137 / 20) ≤ η₀) (hη_hi : η₀ ≤ 15) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (137 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (6303 / 10000) (587 / 5000) (4389 / 50000) (149 / 125) (1591 / 2000)
    (4997 / 10000) (233 / 2000) (7179 / 100000) (1443 / 1250) (2057 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 15) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (39 / 50) (24 / 25) (137 / 20) (1 / 15)
    (1443 / 1250) (2057 / 2500) (35443 / 37500) (46137 / 5000) (229 / 500) (8683 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_82_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (41 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : 3 ≤ η₀) (hη_hi : η₀ ≤ (83 / 10)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (12877 / 10000) ∧ (733 / 1000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 3) (by omega) hd_ge
      (by norm_num) hη_lo (6799 / 10000) (183 / 1000) (987 / 6250) (2743 / 2000) (857 / 1250)
      (2903 / 5000) (907 / 5000) (12639 / 100000) (12877 / 10000) (733 / 1000) <;> norm_num
  have hx_lo : (10 / 83) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 9) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (41 / 50) 1 3 (10 / 83)
    (12877 / 10000) (733 / 1000) (7567 / 8300) (132729 / 10000) (3661 / 10000) (14853 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_82_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (41 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (83 / 10) ≤ η₀) (hη_hi : η₀ ≤ (511 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (83 / 10))
    (by omega) hd_ge (by norm_num) hη_lo
    (779 / 1250) (1061 / 10000) (3869 / 50000) (5837 / 5000) (2033 / 2500)
    (4887 / 10000) (527 / 5000) (3131 / 50000) (2267 / 2000) (2097 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 511) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by
      linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 9) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (41 / 50) 1 (83 / 10) (20 / 511)
    (2267 / 2000) (2097 / 2500) (61778 / 63875) (18043 / 1000) (177 / 400) (8663 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_82_c {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (41 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (511 / 20) ≤ η₀) (hη_hi : η₀ ≤ (527 / 5)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (511 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (3001 / 5000) (297 / 5000) (3919 / 100000) (676 / 625) (2203 / 2500)
    (4521 / 10000) (37 / 625) (3027 / 100000) (17 / 16) (4489 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (5 / 527) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 2) (T := 9) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (41 / 50) 1 (511 / 20) (5 / 527)
    (17 / 16) (4489 / 5000) (522511 / 527000) (103161 / 5000) (4689 / 10000) (18657 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d2_82_d {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (41 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (527 / 5) ≤ η₀) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := (527 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (1479 / 2500) (29 / 1000) (9 / 500) (10367 / 10000) (2303 / 2500)
    (2179 / 5000) (289 / 10000) (1343 / 100000) (10273 / 10000) (9301 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact bfgsBound1_of_box (d_min := 2) (T := 1) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (41 / 50) 1 (527 / 5) 0
    (10273 / 10000) (9301 / 10000) 1 0 (4673 / 10000) (18773 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo (by positivity)
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private abbrev bfgsBound2At (d k : ℕ) (L μ η₀ : ℝ) : Prop :=
  let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
  let ρ := bfgsRho d η₀
  let L0 := bfgsL0 d η₀
  let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
  bfgsBound2 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) ρ L0 U_bar η₀

private lemma b2_d2_50 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 2) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (869 / 1000))
    (hη_lo : 5 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (5997 / 5000) ∧ (7903 / 10000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 5) (by omega) hd_ge
      (by norm_num) hη_lo (129 / 200) (1387 / 10000) (1087 / 10000) (12429 / 10000) (7611 / 10000)
      (1307 / 2500) (86 / 625) (284 / 3125) (5997 / 5000) (7903 / 10000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 2) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (1 / 2) (7071 / 10000) (869 / 1000)
    5 (5997 / 5000) (7903 / 10000) (10807 / 10000) (9393 / 10000)
    (5753 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (5257 / 10000)) (b1 := (72 / 25))
    (b2 := (-(1421 / 625))) (b3 := (-(10897 / 5000))) (b4 := (7897 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (4743 / 10000) + (-(72 / 25)) * x + (1421 / 625) * x ^ 2 +
      (10897 / 5000) * x ^ 3 + (-(7897 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d2_60 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (89 / 100))
    (hη_lo : 6 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (2343 / 2000) ∧ (4051 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 6) (by omega) hd_ge
      (by norm_num) hη_lo (6359 / 10000) (1259 / 10000) (1199 / 12500) (2423 / 2000) (391 / 500)
      (1017 / 2000) (1249 / 10000) (989 / 12500) (2343 / 2000) (4051 / 5000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 2) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (3 / 5) (1549 / 2000) (89 / 100)
    6 (2343 / 2000) (4051 / 5000) (2143 / 2000) (9439 / 10000)
    (2811 / 2500) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (5251 / 10000)) (b1 := (27723 / 10000))
    (b2 := (-(26739 / 10000))) (b3 := (-(982 / 625))) (b4 := (6949 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (4749 / 10000) + (-(27723 / 10000)) * x + (26739 / 10000) * x ^ 2 +
      (982 / 625) * x ^ 3 + (-(6949 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d2_70 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (7 / 10) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (93 / 100))
    (hη_lo : 8 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11371 / 10000) ∧ (209 / 250) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 8) (by omega) hd_ge
      (by norm_num) hη_lo (1249 / 2000) (541 / 5000) (991 / 12500) (11719 / 10000) (8099 / 10000)
      (4907 / 10000) (537 / 5000) (803 / 12500) (11371 / 10000) (209 / 250) <;> norm_num
  refine bfgsBound2_of_box (d_min := 2) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (7 / 10) (4183 / 5000) (93 / 100)
    8 (11371 / 10000) (209 / 250) (133 / 125) (4879 / 5000)
    (11229 / 10000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (5317 / 10000)) (b1 := (9813 / 2500))
    (b2 := (-(42741 / 10000))) (b3 := (-(14683 / 10000))) (b4 := (17491 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (4683 / 10000) + (-(9813 / 2500)) * x + (42741 / 10000) * x ^ 2 +
      (14683 / 10000) * x ^ 3 + (-(17491 / 10000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d2_78 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 2 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (39 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (24 / 25))
    (hη_lo : 15 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (10879 / 10000) ∧ (4379 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 2) (η_min := 15) (by omega) hd_ge
      (by norm_num) hη_lo (6081 / 10000) (781 / 10000) (67 / 1250) (2783 / 2500) (8549 / 10000)
      (4651 / 10000) (97 / 1250) (1053 / 25000) (10879 / 10000) (4379 / 5000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 2) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (39 / 50) (8831 / 10000) (24 / 25)
    15 (10879 / 10000) (4379 / 5000) (10577 / 10000) (4911 / 5000)
    (672 / 625) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (2619 / 5000)) (b1 := (61453 / 10000))
    (b2 := (-(918 / 125))) (b3 := (-(2771 / 2000))) (b4 := (12733 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (2381 / 5000) + (-(61453 / 10000)) * x + (918 / 125) * x ^ 2 +
      (2771 / 2000) * x ^ 3 + (-(12733 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Complete coverage `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2` for `d = 2`, `k = 1`. -/
theorem bfgs_coverage_dim2 {L μ η₀ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀) :
    let q := 1 - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * condNumber L μ)
    let γ := whitenedProjL2Coeff 2 1 L μ / √q
    let W_inv := bfgsWInv 2 η₀
    let ρ := bfgsRho 2 η₀
    let L0 := bfgsL0 2 η₀
    let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
    bfgsBound0 2 q γ W_inv ρ L0 η₀ ∨
      bfgsBound1 2 q γ W_inv ρ L0 η₀ ∨
      bfgsBound2 2 q γ W_inv ρ L0 U_bar η₀ := by
  intro q γ W_inv ρ L0 U_bar
  have hq_ge50 : (1 / 2 : ℝ) ≤ q := by
    simpa [q] using one_div_d_le_q (d := 2) (k := 1) (by omega) (by omega) hμ hμL
  rcases le_or_gt ((1 - q) * η₀) (55 / 100) with hbr0 | hbr0
  · left
    exact bfgs_coverage_branch0 (d := 2) (k := 1) (by omega) (by omega) hμ hμL hη₀ hbr0
  · right
    rcases le_or_gt q (3 / 5) with hq60 | hq60
    · have hγ := gamma_d2_q60 hμ hμL hq60
      have hη11 : (11 / 10 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (21 / 10) with h1 | h1
      · left; exact b1_d2_50_a le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ hη11 h1
      rcases le_or_gt η₀ (29 / 10) with h2 | h2
      · left; exact b1_d2_50_b le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h1.le h2
      rcases le_or_gt η₀ (17 / 5) with h3 | h3
      · left; exact b1_d2_50_c le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h2.le h3
      rcases le_or_gt η₀ (37 / 10) with h4 | h4
      · left; exact b1_d2_50_d le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h3.le h4
      rcases le_or_gt η₀ 4 with h5 | h5
      · left; exact b1_d2_50_e le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h4.le h5
      rcases le_or_gt η₀ (22 / 5) with h6 | h6
      · left; exact b1_d2_50_f le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h5.le h6
      rcases le_or_gt η₀ (49 / 10) with h7 | h7
      · left; exact b1_d2_50_g le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h6.le h7
      rcases le_or_gt η₀ 5 with h8 | h8
      · left; exact b1_d2_50_h le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h7.le h8
      · right; exact b2_d2_50 le_rfl le_rfl hμ hμL hη₀ hq_ge50 hγ h8.le
    rcases le_or_gt q (7 / 10) with hq70 | hq70
    · have hγ := gamma_d2_q70 hμ hμL hq70
      have hη_lo : (27 / 20 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (63 / 20) with h1 | h1
      · left; exact b1_d2_60_a le_rfl le_rfl hμ hμL hη₀ hq60.le hγ hη_lo h1
      rcases le_or_gt η₀ (97 / 20) with h2 | h2
      · left; exact b1_d2_60_b le_rfl le_rfl hμ hμL hη₀ hq60.le hγ h1.le h2
      rcases le_or_gt η₀ 6 with h3 | h3
      · left; exact b1_d2_60_c le_rfl le_rfl hμ hμL hη₀ hq60.le hγ h2.le h3
      · right; exact b2_d2_60 le_rfl le_rfl hμ hμL hη₀ hq60.le hγ h3.le
    rcases le_or_gt q (39 / 50) with hq78 | hq78
    · have hγ := gamma_d2_q78 hμ hμL hq78
      have hη_lo : (9 / 5 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (47 / 10) with h1 | h1
      · left; exact b1_d2_70_a le_rfl le_rfl hμ hμL hη₀ hq70.le hγ hη_lo h1
      rcases le_or_gt η₀ 8 with h2 | h2
      · left; exact b1_d2_70_b le_rfl le_rfl hμ hμL hη₀ hq70.le hγ h1.le h2
      · right; exact b2_d2_70 le_rfl le_rfl hμ hμL hη₀ hq70.le hγ h2.le
    rcases le_or_gt q (41 / 50) with hq82 | hq82
    · have hγ := gamma_d2_q82 hμ hμL hq82
      have hη_lo : (5 / 2 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (137 / 20) with h1 | h1
      · left; exact b1_d2_78_a le_rfl le_rfl hμ hμL hη₀ hq78.le hγ hη_lo h1
      rcases le_or_gt η₀ 15 with h2 | h2
      · left; exact b1_d2_78_b le_rfl le_rfl hμ hμL hη₀ hq78.le hγ h1.le h2
      · right; exact b2_d2_78 le_rfl le_rfl hμ hμL hη₀ hq78.le hγ h2.le
    · have hγ := whitenedProjL2Coeff_div_sqrt_le_one (d := 2) (k := 1) (by omega) (by omega) hμ hμL
      have hη_lo : (3 : ℝ) ≤ η₀ := by nlinarith
      left
      rcases le_or_gt η₀ (83 / 10) with h1 | h1
      · exact b1_d2_82_a le_rfl le_rfl hμ hμL hη₀ hq82.le hγ hη_lo h1
      rcases le_or_gt η₀ (511 / 20) with h2 | h2
      · exact b1_d2_82_b le_rfl le_rfl hμ hμL hη₀ hq82.le hγ h1.le h2
      rcases le_or_gt η₀ (527 / 5) with h3 | h3
      · exact b1_d2_82_c le_rfl le_rfl hμ hμL hη₀ hq82.le hγ h2.le h3
      · exact b1_d2_82_d le_rfl le_rfl hμ hμL hη₀ hq82.le hγ h3.le

end Papers.arxiv_2303_16188
