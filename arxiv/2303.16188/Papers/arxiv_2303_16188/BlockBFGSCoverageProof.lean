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

public import Papers.arxiv_2303_16188.BlockBFGSCoverageDim2
public import Papers.arxiv_2303_16188.BlockBFGSSmallQ

/-!
# Complete Parameter-Space Coverage for Randomized Block BFGS/DFP Invariants

This module establishes the complete three-regime coverage disjunction
`bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2` across the entire admissible parameter domain
`2 ≤ d`, `0 < k < d`, `0 < μ ≤ L`, and `1 ≤ η₀`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.bfgs_coverage`: complete parameter-space coverage theorem
  combining Branch 0, dimension `d = 2`, small-`q` (`q ≤ 18 / 100`), and `d ≥ 3`
  rational/Bernstein boxes.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): quantitative invariant
  coverage for Theorem 5.5.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_16188

private lemma small_q_poly_le {d_min k_exp : ℕ}
    {s3_hi sd_lo g_hi w_hi cr_lo u_exp vcap_hi sC2_hi ek_lo x b0 b1 b2 b3 b4 : ℝ}
    (hx0 : 0 ≤ x)
    (hb0 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      ((1 + L0_hi / 2) * w_hi) * (g_hi * (1 / 2)) ≤ b0)
    (hb1 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * cL / 2
      let vss_c : ℝ := 2 * s3_hi * u_exp * cL / (1 - g_hi)
      let c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * cL / (1 - g_hi)
      let c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * cL * s3_hi / cr_lo
      let B2 : ℝ := 2 * sC2_hi / ek_lo
      let D2 : ℝ := (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * cL / (4 * (1 - beta_C_hi))
      ((1 + L0_hi / 2) * w_hi) *
        (-(g_hi / 2) + (c_t2 + c_t3 * B2) / (1 - beta_C_hi) + D2) ≤ b1)
    (hb2 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * cL / 2
      let vss_c : ℝ := 2 * s3_hi * u_exp * cL / (1 - g_hi)
      let c_t1 : ℝ := s3_hi * cL / sd_lo
      let c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * cL / (1 - g_hi)
      let c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * cL * s3_hi / cr_lo
      let B1 : ℝ := (2 * (k_exp : ℝ) - 1) / sd_lo
      let B2 : ℝ := 2 * sC2_hi / ek_lo
      let D1 : ℝ := cL / (4 * (d_min : ℝ))
      let D2 : ℝ := (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * cL / (4 * (1 - beta_C_hi))
      ((1 + L0_hi / 2) * w_hi) *
        (g_hi * (cL / (d_min : ℝ)) +
          (c_t1 - c_t2 * (1 + cr_lo) + c_t3 * (B1 - B2 * cr_lo)) / (1 - beta_C_hi) +
          D1 - D2 * cr_lo) ≤ b2)
    (hb3 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * cL / 2
      let vss_c : ℝ := 2 * s3_hi * u_exp * cL / (1 - g_hi)
      let c_t1 : ℝ := s3_hi * cL / sd_lo
      let c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * cL / (1 - g_hi)
      let c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * cL * s3_hi / cr_lo
      let B1 : ℝ := (2 * (k_exp : ℝ) - 1) / sd_lo
      let D1 : ℝ := cL / (4 * (d_min : ℝ))
      ((1 + L0_hi / 2) * w_hi) *
        ((-c_t1 * cr_lo + c_t2 * (cr_lo + 2 * cL / (d_min : ℝ)) -
          2 * c_t3 * B1 * cr_lo) / (1 - beta_C_hi) - D1 * cr_lo) ≤ b3)
    (hb4 :
      let cL : ℝ := 1733 / 10000
      let L0_hi : ℝ := cL / (d_min : ℝ)
      let beta_C_hi : ℝ := (1 + L0_hi / 2) * cL / 2
      let vss_c : ℝ := 2 * s3_hi * u_exp * cL / (1 - g_hi)
      let c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * cL / (1 - g_hi)
      let c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * cL * s3_hi / cr_lo
      let B1 : ℝ := (2 * (k_exp : ℝ) - 1) / sd_lo
      ((1 + L0_hi / 2) * w_hi) *
        ((-c_t2 * cr_lo * (2 * cL / (d_min : ℝ)) +
          c_t3 * B1 * cr_lo ^ 2) / (1 - beta_C_hi)) ≤ b4) :
    (let cL : ℝ := 1733 / 10000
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
      (1 + L0_hi / 2) * w_hi * (g_hi * base_half + g_sum + (pm1 + pm2))) ≤
      b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 := by
  dsimp only at hb0 hb1 hb2 hb3 hb4 ⊢
  set L0_hi : ℝ := 1733 / 10000 / (d_min : ℝ)
  set beta_C_hi : ℝ := (1 + L0_hi / 2) * (1733 / 10000) / 2
  set vss_c : ℝ := 2 * s3_hi * u_exp * (1733 / 10000) / (1 - g_hi)
  set c_t1 : ℝ := s3_hi * (1733 / 10000) / sd_lo
  set c_t2 : ℝ := (1 + L0_hi / 2) * w_hi * 3 * u_exp * (1733 / 10000) / (1 - g_hi)
  set c_t3 : ℝ := (1 + L0_hi / 2) * w_hi * vss_c * u_exp * (1733 / 10000) * s3_hi / cr_lo
  have hexp :
      (1 + L0_hi / 2) * w_hi *
        (g_hi * (1 / 2 - x / 2 + L0_hi * x ^ 2) +
          (c_t1 * (1 - cr_lo * x) * x ^ 2 +
            c_t2 * (1 - cr_lo * x) * x * (1 - x + 2 * (1733 / 10000) / (d_min : ℝ) * x ^ 2) +
            c_t3 * ((2 * (k_exp : ℝ) - 1) * (1 - cr_lo * x) ^ 2 * x ^ 2 / sd_lo +
              2 * sC2_hi / ek_lo * (1 - cr_lo * x) * x)) / (1 - beta_C_hi) +
          (1733 / 10000 / (4 * (d_min : ℝ)) * (1 - cr_lo * x) * x ^ 2 +
            (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000) / (4 * (1 - beta_C_hi)) *
              (1 - cr_lo * x) * x)) =
      ((1 + L0_hi / 2) * w_hi * (g_hi * (1 / 2))) +
      ((1 + L0_hi / 2) * w_hi * (-(g_hi / 2) + (c_t2 + c_t3 * (2 * sC2_hi / ek_lo)) /
        (1 - beta_C_hi) +
        (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000) / (4 * (1 - beta_C_hi)))) * x +
      ((1 + L0_hi / 2) * w_hi * (g_hi * L0_hi +
        (c_t1 - c_t2 * (1 + cr_lo) +
          c_t3 * ((2 * (k_exp : ℝ) - 1) / sd_lo - 2 * sC2_hi / ek_lo * cr_lo)) /
        (1 - beta_C_hi) + 1733 / 10000 / (4 * (d_min : ℝ)) -
        (1 + L0_hi / 2) * w_hi * vcap_hi * u_exp * (1733 / 10000) /
          (4 * (1 - beta_C_hi)) * cr_lo)) * x ^ 2 +
      ((1 + L0_hi / 2) * w_hi *
        ((-c_t1 * cr_lo + c_t2 * (cr_lo + 2 * (1733 / 10000) / (d_min : ℝ)) -
          2 * c_t3 * ((2 * (k_exp : ℝ) - 1) / sd_lo) * cr_lo) / (1 - beta_C_hi) -
          1733 / 10000 / (4 * (d_min : ℝ)) * cr_lo)) * x ^ 3 +
      ((1 + L0_hi / 2) * w_hi *
        ((-c_t2 * cr_lo * (2 * (1733 / 10000) / (d_min : ℝ)) +
          c_t3 * ((2 * (k_exp : ℝ) - 1) / sd_lo) * cr_lo ^ 2) / (1 - beta_C_hi))) * x ^ 4 := by
    ring
  rw [hexp]
  have h1 := mul_le_mul_of_nonneg_right hb1 hx0
  have h2 := mul_le_mul_of_nonneg_right hb2 (pow_nonneg hx0 2)
  have h3 := mul_le_mul_of_nonneg_right hb3 (pow_nonneg hx0 3)
  have h4 := mul_le_mul_of_nonneg_right hb4 (pow_nonneg hx0 4)
  linarith

private abbrev bfgsBound2At (d k : ℕ) (L μ η₀ : ℝ) : Prop :=
  let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
  let ρ := bfgsRho d η₀
  let L0 := bfgsL0 d η₀
  let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
  bfgsBound2 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) ρ L0 U_bar η₀

private lemma b2_small_q_18 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd6 : 6 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ 9 / 50) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (5341 / 5000) ∧ (1843 / 2000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 6) (η_min := 1) (by omega) hd6
      (by norm_num) hη₀ (4807 / 10000) (1799 / 10000) (5777 / 100000) (449 / 400) (4381 / 5000)
      (227 / 625) (1781 / 10000) (3297 / 100000) (5341 / 5000) (1843 / 2000) <;> norm_num
  refine bfgsBound2_small_q_of_box (d_min := 6) (k_exp := 3) hd hk_pos hk_lt hμ hμL hη₀
    (by omega) hd6 (by omega) (9 / 50) (17321 / 10000) (12247 / 5000) (7349 / 10000)
    (5341 / 5000) (1843 / 2000) (1299 / 1250) (1409 / 1250) (837 / 625)
    (11573 / 10000) (20079 / 1000) hq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw (by norm_num) hcr (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (small_q_poly_le hx0 (b0 := (1991 / 5000)) (b1 := (6023 / 2500))
    (b2 := (-(29407 / 10000))) (b3 := (-(2861 / 2000))) (b4 := (8191 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (3009 / 5000) + (-(6023 / 2500)) * x + (29407 / 10000) * x ^ 2 +
      (2861 / 2000) * x ^ 3 + (-(8191 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
    rcases le_or_gt x (1 / 2) with hm | hm
    · exact bernstein6_nonneg hx0 hm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bernstein6_nonneg hm.le hx1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma gamma_d5_q22 {d k : ℕ} {L μ : ℝ}
    (hd : 5 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (11 / 50)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (67 / 100) := by
  refine gamma_le_of_amgm (d_min := 5) (q_hi := (11 / 50)) (g := (67 / 100))
    (α := (7 / 10)) (r_hi := (63 / 1000)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ (4653 / 3500000) + (40459 / 109375) * r + (-(7685441 / 1750000)) * r ^ 2 +
      (-(9276703 / 875000)) * r ^ 3 + (4545853 / 3500000) * r ^ 4 + (87613 / 35000) * r ^ 5 +
      (-1) * r ^ 6 := by
    exact bernstein6_nonneg hr0 hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((67 / 100)) ^ 2 * (11 / 50) * (1 - r) ^ 4 -
    (1 + (7 / 10) * r) * ((1 - 2 / ((5 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (11 / 50)) * (1 + r) ^ 2) ^ 2 +
      2 / ((5 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (11 / 50)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (7 / 10)) * (1 - r) ^ 4 =
    (4653 / 3500000) + (40459 / 109375) * r + (-(7685441 / 1750000)) * r ^ 2 +
      (-(9276703 / 875000)) * r ^ 3 + (4545853 / 3500000) * r ^ 4 + (87613 / 35000) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d4_q30 {d k : ℕ} {L μ : ℝ}
    (hd : 4 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (3 / 10)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (147 / 200) := by
  refine gamma_le_of_amgm (d_min := 4) (q_hi := (3 / 10)) (g := (147 / 200))
    (α := (3 / 5)) (r_hi := (89 / 1000)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ (827 / 400000) + (84719 / 300000) * r + (-(1222957 / 600000)) * r ^ 2 +
      (-(3039281 / 300000)) * r ^ 3 + (2741681 / 1200000) * r ^ 4 + (839 / 375) * r ^ 5 +
      (-1) * r ^ 6 := by
    exact bernstein6_nonneg hr0 hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((147 / 200)) ^ 2 * (3 / 10) * (1 - r) ^ 4 -
    (1 + (3 / 5) * r) * ((1 - 2 / ((4 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (3 / 10)) * (1 + r) ^ 2) ^ 2 +
      2 / ((4 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (3 / 10)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (3 / 5)) * (1 - r) ^ 4 =
    (827 / 400000) + (84719 / 300000) * r + (-(1222957 / 600000)) * r ^ 2 +
      (-(3039281 / 300000)) * r ^ 3 + (2741681 / 1200000) * r ^ 4 + (839 / 375) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d4_q46 {d k : ℕ} {L μ : ℝ}
    (hd : 4 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (23 / 50)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (4 / 5) := by
  refine gamma_le_of_amgm (d_min := 4) (q_hi := (23 / 50)) (g := (4 / 5))
    (α := (3 / 5)) (r_hi := (153 / 1000)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ 0 + (1889 / 9375) * r + (3751 / 9375) * r ^ 2 +
      (-(29172 / 3125)) * r ^ 3 + (24376 / 9375) * r ^ 4 + (20219 / 9375) * r ^ 5 +
      (-1) * r ^ 6 := by
    exact bernstein6_nonneg hr0 hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((4 / 5)) ^ 2 * (23 / 50) * (1 - r) ^ 4 -
    (1 + (3 / 5) * r) * ((1 - 2 / ((4 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (23 / 50)) * (1 + r) ^ 2) ^ 2 +
      2 / ((4 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (23 / 50)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (3 / 5)) * (1 - r) ^ 4 =
    0 + (1889 / 9375) * r + (3751 / 9375) * r ^ 2 +
      (-(29172 / 3125)) * r ^ 3 + (24376 / 9375) * r ^ 4 + (20219 / 9375) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d4_q60 {d k : ℕ} {L μ : ℝ}
    (hd : 4 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (3 / 5)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (43 / 50) := by
  refine gamma_le_of_amgm (d_min := 4) (q_hi := (3 / 5)) (g := (43 / 50))
    (α := (7 / 10)) (r_hi := (113 / 500)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ (47 / 12500) + (8101 / 131250) * r + (83337 / 43750) * r ^ 2 +
      (-(182754 / 21875)) * r ^ 3 + (582587 / 262500) * r ^ 4 + (3961 / 1750) * r ^ 5 +
      (-1) * r ^ 6 := by
    exact bernstein6_nonneg hr0 hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((43 / 50)) ^ 2 * (3 / 5) * (1 - r) ^ 4 -
    (1 + (7 / 10) * r) * ((1 - 2 / ((4 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (3 / 5)) * (1 + r) ^ 2) ^ 2 +
      2 / ((4 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (3 / 5)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (7 / 10)) * (1 - r) ^ 4 =
    (47 / 12500) + (8101 / 131250) * r + (83337 / 43750) * r ^ 2 +
      (-(182754 / 21875)) * r ^ 3 + (582587 / 262500) * r ^ 4 + (3961 / 1750) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d3_q72 {d k : ℕ} {L μ : ℝ}
    (hd : 3 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (18 / 25)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (23 / 25) := by
  refine gamma_le_of_amgm (d_min := 3) (q_hi := (18 / 25)) (g := (23 / 25))
    (α := (11 / 10)) (r_hi := (77 / 250)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ (162 / 15625) + (-(33314 / 171875)) * r + (568493 / 171875) * r ^ 2 +
      (-(1370944 / 171875)) * r ^ 3 + (316208 / 171875) * r ^ 4 + (417994 / 171875) * r ^ 5 +
      (-1) * r ^ 6 := by
    exact bernstein6_nonneg hr0 hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((23 / 25)) ^ 2 * (18 / 25) * (1 - r) ^ 4 -
    (1 + (11 / 10) * r) * ((1 - 2 / ((3 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (18 / 25)) * (1 + r) ^ 2) ^ 2 +
      2 / ((3 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (18 / 25)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (11 / 10)) * (1 - r) ^ 4 =
    (162 / 15625) + (-(33314 / 171875)) * r + (568493 / 171875) * r ^ 2 +
      (-(1370944 / 171875)) * r ^ 3 + (316208 / 171875) * r ^ 4 + (417994 / 171875) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d3_q80 {d k : ℕ} {L μ : ℝ}
    (hd : 3 ≤ d) (hk_lt : k < d) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) ≤ (4 / 5)) :
    whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (193 / 200) := by
  refine gamma_le_of_amgm (d_min := 3) (q_hi := (4 / 5)) (g := (193 / 200))
    (α := (6 / 5)) (r_hi := (191 / 500)) (by omega) hd hk_lt hμ hμL hq_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro r hr0 hr1; dsimp only
  have hP : 0 ≤ (2049 / 50000) + (-(28277 / 37500)) * r + (352801 / 75000) * r ^ 2 +
      (-(102709 / 12500)) * r ^ 3 + (308867 / 150000) * r ^ 4 + (8707 / 3750) * r ^ 5 +
      (-1) * r ^ 6 := by
    rcases le_or_gt r (191 / 1000) with hm | hm
    · exact bernstein6_nonneg hr0 hm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bernstein6_nonneg hm.le hr1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show ((193 / 200)) ^ 2 * (4 / 5) * (1 - r) ^ 4 -
    (1 + (6 / 5) * r) * ((1 - 2 / ((3 : ℝ) + 2)) *
      ((1 - r) ^ 2 - (1 - (4 / 5)) * (1 + r) ^ 2) ^ 2 +
      2 / ((3 : ℝ) + 2) * ((1 - r) ^ 2 - (1 - (4 / 5)) * (1 + r) ^ 2) *
        (1 - r) ^ 2) - (r ^ 2 + r / (6 / 5)) * (1 - r) ^ 4 =
    (2049 / 50000) + (-(28277 / 37500)) * r + (352801 / 75000) * r ^ 2 +
      (-(102709 / 12500)) * r ^ 3 + (308867 / 150000) * r ^ 4 + (8707 / 3750) * r ^ 5 +
      (-1) * r ^ 6 by ring]

private lemma gamma_d3k2_q60 {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hq_le : 1 - ((2 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * condNumber L μ) ≤ 3 / 5) :
    whitenedProjL2Coeff 3 2 L μ /
      √(1 - ((2 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * condNumber L μ)) ≤ 31 / 40 :=
  gamma_le_fixed_dk (d := 3) (k := 2) (u := 1 / 3) (A := 1 / 5) (q_hi := 3 / 5)
    (g := 31 / 40) (α := 11 / 10) (r_hi := 16 / 125)
    (by omega) (by omega) hμ hμL hq_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3k2_33 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 3) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (31 / 40))
    (hη_lo : 1 ≤ η₀) (hη_hi : η₀ ≤ (3 / 2)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11633 / 10000) ∧ (83 / 100) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (6799 / 10000) (1349 / 5000) (5777 / 50000) (63 / 50) (7641 / 10000)
      (11 / 20) (531 / 2000) (7561 / 100000) (11633 / 10000) (83 / 100) <;> norm_num
  have hx_lo : (2 / 3) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 2) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (1 / 3) (31 / 40) 1 (2 / 3)
    (11633 / 10000) (83 / 100) (67 / 150) (67 / 50) (5699 / 10000) (659 / 625)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d4_46 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 4 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (23 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (43 / 50))
    (hη_lo : 1 ≤ η₀) (hη_hi : η₀ ≤ 2) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11117 / 10000) ∧ (4387 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 4) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (368 / 625) (567 / 2500) (1733 / 20000) (11893 / 10000) (8187 / 10000)
      (4601 / 10000) (2237 / 10000) (1323 / 25000) (11117 / 10000) (4387 / 5000) <;> norm_num
  have hx_lo : (1 / 2) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 4) (T := 2) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (23 / 50) (43 / 50) 1 (1 / 2)
    (11117 / 10000) (4387 / 5000) (5613 / 10000) (12203 / 10000) (4947 / 10000) (10847 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_60_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (23 / 25))
    (hη_lo : (27 / 20) ≤ η₀) (hη_hi : η₀ ≤ (121 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (27 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (6343 / 10000) (283 / 1250) (5777 / 50000) (63 / 50) (1911 / 2500)
    (513 / 1000) (1117 / 5000) (3779 / 50000) (727 / 625) (519 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 121) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by
      linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 4) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (3 / 5) (23 / 25) (27 / 20) (20 / 121)
    (727 / 625) (519 / 625) (13049 / 15125) (12957 / 2000) (1267 / 2500) (4351 / 2500)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_60_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (23 / 25))
    (hη_lo : (121 / 20) ≤ η₀) (hη_hi : η₀ ≤ 7) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (121 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (519 / 1000) (63 / 625) (781 / 12500) (2833 / 2500) (1707 / 2000)
    (993 / 2500) (501 / 5000) (623 / 12500) (11049 / 10000) (8761 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 7) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 3) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (3 / 5) (23 / 25) (121 / 20) (1 / 7)
    (11049 / 10000) (8761 / 10000) (61239 / 70000) (35841 / 10000) (1299 / 2500) (4517 / 2500)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_72_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (18 / 25) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (193 / 200))
    (hη_lo : (39 / 20) ≤ η₀) (hη_hi : η₀ ≤ (56 / 5)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (39 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (5913 / 10000) (1841 / 10000) (5777 / 50000) (63 / 50) (1529 / 2000)
    (2391 / 5000) (1823 / 10000) (7557 / 100000) (727 / 625) (4153 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (5 / 56) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 6) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (18 / 25) (193 / 200) (39 / 20) (5 / 56)
    (727 / 625) (4153 / 5000) (51847 / 56000) (22631 / 2000) (4587 / 10000) (3407 / 2000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_72_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (18 / 25) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (193 / 200))
    (hη_lo : (56 / 5) ≤ η₀) (hη_hi : η₀ ≤ 15) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (56 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (5017 / 10000) (367 / 5000) (2111 / 50000) (5441 / 5000) (89 / 100)
    (3761 / 10000) (73 / 1000) (3279 / 100000) (5339 / 5000) (2269 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (1 / 15) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 3) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (18 / 25) (193 / 200) (56 / 5) (1 / 15)
    (5339 / 5000) (2269 / 2500) (35231 / 37500) (1203 / 400) (2427 / 5000) (9089 / 5000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_80_a {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (4 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (11 / 4) ≤ η₀) (hη_hi : η₀ ≤ (93 / 5)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (11 / 4))
    (by omega) hd_ge (by norm_num) hη_lo
    (2807 / 5000) (1527 / 10000) (2181 / 20000) (6219 / 5000) (31 / 40)
    (4509 / 10000) (303 / 2000) (3727 / 50000) (1451 / 1250) (2081 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (5 / 93) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 9) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (4 / 5) 1 (11 / 4) (5 / 93)
    (1451 / 1250) (2081 / 2500) (44419 / 46500) (96371 / 5000) (429 / 1000) (16691 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_80_b {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (4 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (93 / 5) ≤ η₀) (hη_hi : η₀ ≤ (1687 / 20)) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (93 / 5))
    (by omega) hd_ge (by norm_num) hη_lo
    (987 / 2000) (283 / 5000) (1557 / 50000) (10643 / 10000) (4553 / 5000)
    (3657 / 10000) (141 / 2500) (2381 / 100000) (1311 / 1250) (1849 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_lo : (20 / 1687) ≤ 1 / η₀ := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by
      linarith)
  exact bfgsBound1_of_box (d_min := 3) (T := 4) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (4 / 5) 1 (93 / 5) (20 / 1687)
    (1311 / 1250) (1849 / 2000) (166851 / 168700) (2909 / 625) (1193 / 2500) (18903 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo hx_lo
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b1_d3_80_c {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (4 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ 1)
    (hη_lo : (1687 / 20) ≤ η₀) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    bfgsBound1 d q (whitenedProjL2Coeff d k L μ / √q) (bfgsWInv d η₀) (bfgsRho d η₀)
      (bfgsL0 d η₀) η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (1687 / 20))
    (by omega) hd_ge (by norm_num) hη_lo
    (1209 / 2500) (33 / 1250) (1347 / 100000) (5137 / 5000) (2361 / 2500)
    (3519 / 10000) (263 / 10000) (199 / 20000) (10201 / 10000) (4757 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact bfgsBound1_of_box (d_min := 3) (T := 1) hd hμ hμL hη₀ (by omega) hd_ge
    (by omega) (4 / 5) 1 (1687 / 20) 0
    (10201 / 10000) (4757 / 5000) 1 0 (4649 / 10000) (18689 / 10000)
    (by norm_num) hq_ge (by norm_num) hγ_le (by norm_num) hη_lo (by positivity)
    hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma b2_d5_18 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 5 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (9 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (67 / 100))
    (hη_lo : 1 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (10847 / 10000) ∧ (9043 / 10000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 5) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (2633 / 5000) (1993 / 10000) (6933 / 100000) (718 / 625) (533 / 625)
      (4033 / 10000) (197 / 1000) (813 / 20000) (10847 / 10000) (9043 / 10000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 5) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (9 / 50) (2121 / 5000) (67 / 100)
    1 (10847 / 10000) (9043 / 10000) (10463 / 10000) (2543 / 2500)
    (732 / 625) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (3697 / 10000)) (b1 := (413 / 250))
    (b2 := (-(937 / 400))) (b3 := (-(249 / 1000))) (b4 := (464 / 625))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (6303 / 10000) + (-(413 / 250)) * x + (937 / 400) * x ^ 2 +
      (249 / 1000) * x ^ 3 + (-(464 / 625)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d4_22 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 4 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (11 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (147 / 200))
    (hη_lo : 1 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11117 / 10000) ∧ (4387 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 4) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (368 / 625) (567 / 2500) (1733 / 20000) (11893 / 10000) (8187 / 10000)
      (4601 / 10000) (2237 / 10000) (1323 / 25000) (11117 / 10000) (4387 / 5000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 4) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (11 / 50) (469 / 1000) (147 / 200)
    1 (11117 / 10000) (4387 / 5000) (10541 / 10000) (797 / 625)
    (15201 / 10000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (2087 / 5000)) (b1 := (22691 / 10000))
    (b2 := (-(13961 / 5000))) (b3 := (-(6691 / 10000))) (b4 := (5301 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (2913 / 5000) + (-(22691 / 10000)) * x + (13961 / 5000) * x ^ 2 +
      (6691 / 10000) * x ^ 3 + (-(5301 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d4_30 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 4 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 10) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (4 / 5))
    (hη_lo : 1 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11117 / 10000) ∧ (4387 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 4) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (368 / 625) (567 / 2500) (1733 / 20000) (11893 / 10000) (8187 / 10000)
      (4601 / 10000) (2237 / 10000) (1323 / 25000) (11117 / 10000) (4387 / 5000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 4) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (3 / 10) (5477 / 10000) (4 / 5)
    1 (11117 / 10000) (4387 / 5000) (5231 / 5000) (14621 / 10000)
    (8653 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (284 / 625)) (b1 := (6229 / 2500))
    (b2 := (-(34089 / 10000))) (b3 := (-(423 / 2000))) (b4 := (1211 / 1250))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (341 / 625) + (-(6229 / 2500)) * x + (34089 / 10000) * x ^ 2 +
      (423 / 2000) * x ^ 3 + (-(1211 / 1250)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
    rcases le_or_gt x (1 / 2) with hm | hm
    · exact bernstein6_nonneg hx0 hm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bernstein6_nonneg hm.le hx1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d3k2_33 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (1 / 3) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (31 / 40))
    (hη_lo : (3 / 2) ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ := bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := (3 / 2))
    (by omega) hd_ge (by norm_num) hη_lo
    (3103 / 5000) (533 / 2500) (5777 / 50000) (63 / 50) (1911 / 2500)
    (251 / 500) (1053 / 5000) (3779 / 50000) (727 / 625) (519 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine bfgsBound2_of_box (d_min := 3) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (1 / 3) (5773 / 10000) (31 / 40)
    (3 / 2) (727 / 625) (519 / 625) (5311 / 5000) (2201 / 2000)
    (13507 / 10000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (919 / 2000)) (b1 := (9661 / 5000))
    (b2 := (-(2163 / 1000))) (b3 := (-(8803 / 10000))) (b4 := (191 / 200))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (1081 / 2000) + (-(9661 / 5000)) * x + (2163 / 1000) * x ^ 2 +
      (8803 / 10000) * x ^ 3 + (-(191 / 200)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d3k2_46 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (23 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (31 / 40))
    (hη_lo : 1 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (11633 / 10000) ∧ (83 / 100) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := 1) (by omega) hd_ge
      (by norm_num) hη_lo (6799 / 10000) (1349 / 5000) (5777 / 50000) (63 / 50) (7641 / 10000)
      (11 / 20) (531 / 2000) (7561 / 100000) (11633 / 10000) (83 / 100) <;> norm_num
  refine bfgsBound2_of_box (d_min := 3) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (23 / 50) (3391 / 5000) (31 / 40)
    1 (11633 / 10000) (83 / 100) (10527 / 10000) (13927 / 10000)
    (8717 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (2319 / 5000)) (b1 := (3299 / 2500))
    (b2 := (-(8921 / 5000))) (b3 := (-(813 / 2500))) (b4 := (2843 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (2681 / 5000) + (-(3299 / 2500)) * x + (8921 / 5000) * x ^ 2 +
      (813 / 2500) * x ^ 3 + (-(2843 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d4_46 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 4 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (23 / 50) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (43 / 50))
    (hη_lo : 2 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (2779 / 2500) ∧ (4389 / 5000) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 4) (η_min := 2) (by omega) hd_ge
      (by norm_num) hη_lo (5099 / 10000) (773 / 5000) (1733 / 20000) (11893 / 10000) (819 / 1000)
      (249 / 625) (767 / 5000) (529 / 10000) (2779 / 2500) (4389 / 5000) <;> norm_num
  refine bfgsBound2_of_box (d_min := 4) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (23 / 50) (3391 / 5000) (43 / 50)
    2 (2779 / 2500) (4389 / 5000) (10371 / 10000) (2127 / 2000)
    (6073 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (302 / 625)) (b1 := (23179 / 10000))
    (b2 := (-(36921 / 10000))) (b3 := (3647 / 10000)) (b4 := (3643 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (323 / 625) + (-(23179 / 10000)) * x + (36921 / 10000) * x ^ 2 +
      (-(3647 / 10000)) * x ^ 3 + (-(3643 / 5000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d3_60 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (3 / 5) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (23 / 25))
    (hη_lo : 7 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (10941 / 10000) ∧ (177 / 200) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := 7) (by omega) hd_ge
      (by norm_num) hη_lo (5139 / 10000) (467 / 5000) (5673 / 100000) (5601 / 5000) (8637 / 10000)
      (391 / 1000) (929 / 10000) (281 / 6250) (10941 / 10000) (177 / 200) <;> norm_num
  refine bfgsBound2_of_box (d_min := 3) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (3 / 5) (1549 / 2000) (23 / 25)
    7 (10941 / 10000) (177 / 200) (10431 / 10000) (4783 / 5000)
    (5283 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (2527 / 5000)) (b1 := (4383 / 1250))
    (b2 := (-(5121 / 1000))) (b3 := (1649 / 10000)) (b4 := (12047 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (2473 / 5000) + (-(4383 / 1250)) * x + (5121 / 1000) * x ^ 2 +
      (-(1649 / 10000)) * x ^ 3 + (-(12047 / 10000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma b2_d3_72 {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hd_ge : 3 ≤ d) (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀)
    (hq_ge : (18 / 25) ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (hγ_le : whitenedProjL2Coeff d k L μ /
      √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ≤ (193 / 200))
    (hη_lo : 15 ≤ η₀) :
    bfgsBound2At d k L μ η₀ := by
  obtain ⟨hw, hcr⟩ : bfgsWInv d η₀ ≤ (132 / 125) ∧ (459 / 500) / η₀ ≤ 1 - bfgsRho d η₀ := by
    apply bfgsWInv_bfgsRho_of_ge (d₀ := 3) (η_min := 15) (by omega) hd_ge
      (by norm_num) hη_lo (993 / 2000) (79 / 1250) (1769 / 50000) (5367 / 5000) (9027 / 10000)
      (739 / 2000) (629 / 10000) (17 / 625) (132 / 125) (459 / 500) <;> norm_num
  refine bfgsBound2_of_box (d_min := 3) (k_exp := 3) hd hμ hμL hη₀
    (by omega) hd_ge (by omega) (18 / 25) (1697 / 2000) (193 / 200)
    15 (132 / 125) (459 / 500) (5189 / 5000) (614 / 625)
    (5209 / 5000) (20079 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hq_ge (by norm_num) (by norm_num) hγ_le
    (by norm_num) hη_lo hw (by norm_num) hcr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x hx0 hx1
  refine (b2_poly_le hx0 (b0 := (2553 / 5000)) (b1 := (17879 / 2500))
    (b2 := (-(53683 / 5000))) (b3 := (6517 / 5000)) (b4 := (21121 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have hP : 0 ≤ (2447 / 5000) + (-(17879 / 2500)) * x + (53683 / 5000) * x ^ 2 +
      (-(6517 / 5000)) * x ^ 3 + (-(21121 / 10000)) * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
    bernstein6_nonneg hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Complete parameter-space coverage `bfgsBound0 ∨ bfgsBound1 ∨ bfgsBound2` across all
`2 ≤ d`, `0 < k < d`, `0 < μ ≤ L`, and `1 ≤ η₀`. -/
theorem bfgs_coverage {d k : ℕ} {L μ η₀ : ℝ}
    (hd : 2 ≤ d) (hk_pos : 0 < k) (hk_lt : k < d)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη₀ : 1 ≤ η₀) :
    let q := 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)
    let γ := whitenedProjL2Coeff d k L μ / √q
    let W_inv := bfgsWInv d η₀
    let ρ := bfgsRho d η₀
    let L0 := bfgsL0 d η₀
    let U_bar := (ρ * L0 / √q) * Real.exp (L0 * ρ / (2 * √q * (1 - ρ)))
    bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
      bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
      bfgsBound2 d q γ W_inv ρ L0 U_bar η₀ := by
  intro q γ W_inv ρ L0 U_bar
  rcases eq_or_lt_of_le hd with rfl | hd3'
  · have hk1 : k = 1 := by omega
    subst hk1
    exact bfgs_coverage_dim2 hμ hμL hη₀
  have hd3 : 3 ≤ d := hd3'
  have hq_inv : 1 / (d : ℝ) ≤ q := one_div_d_le_q hd hk_lt hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rcases le_or_gt ((1 - q) * η₀) (55 / 100) with hbr0 | hbr0
  · left
    exact bfgs_coverage_branch0 hd hk_lt hμ hμL hη₀ hbr0
  · right
    rcases le_or_gt q (9 / 50) with hq18 | hq18
    · have hd6 : 6 ≤ d := by
        have h1 : (1 : ℝ) ≤ (9 / 50) * (d : ℝ) := by
          have := (div_le_iff₀ hd_pos).mp (hq_inv.trans hq18); linarith
        by_contra hlt
        have : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
        linarith
      right; exact b2_small_q_18 hd hd6 hk_pos hk_lt hμ hμL hη₀ hq18
    rcases le_or_gt q (11 / 50) with hq22 | hq22
    · have hd5 : 5 ≤ d := by
        have h1 : (1 : ℝ) ≤ (11 / 50) * (d : ℝ) := by
          have := (div_le_iff₀ hd_pos).mp (hq_inv.trans hq22); linarith
        by_contra hlt
        have : (d : ℝ) ≤ 4 := by exact_mod_cast (by omega : d ≤ 4)
        linarith
      have hγ := gamma_d5_q22 hd5 hk_lt hμ hμL hq22
      right; exact b2_d5_18 hd hd5 hμ hμL hη₀ hq18.le hγ hη₀
    rcases le_or_gt q (3 / 10) with hq30 | hq30
    · have hd4 : 4 ≤ d := by
        have h1 : (1 : ℝ) ≤ (3 / 10) * (d : ℝ) := by
          have := (div_le_iff₀ hd_pos).mp (hq_inv.trans hq30); linarith
        by_contra hlt
        have : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
        linarith
      have hγ := gamma_d4_q30 hd4 hk_lt hμ hμL hq30
      right; exact b2_d4_22 hd hd4 hμ hμL hη₀ hq22.le hγ hη₀
    rcases le_or_gt q (23 / 50) with hq46 | hq46
    · rcases eq_or_lt_of_le hd3 with rfl | hd4'
      · have hk2 : k = 2 := by
          by_contra hne
          have hk1 : k = 1 := by omega
          subst hk1
          have hϰ : 1 ≤ condNumber L μ := by rw [condNumber_def]; exact (one_le_div hμ).mpr hμL
          have hdiv : (1 : ℝ) / ((3 : ℝ) * condNumber L μ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          have hq_eq : q = 1 - (1 : ℝ) / ((3 : ℝ) * condNumber L μ) := by simp [q]
          linarith
        subst hk2
        have hq33 : (1 / 3 : ℝ) ≤ 1 - ((2 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * condNumber L μ) := by
          simpa [q] using hq_inv
        have hγ := gamma_d3k2_q60 hμ hμL (hq46.trans (by norm_num))
        rcases le_or_gt η₀ (3 / 2) with h1 | h1
        · left; exact b1_d3k2_33 hd le_rfl hμ hμL hη₀ hq33 hγ hη₀ h1
        · right; exact b2_d3k2_33 hd le_rfl hμ hμL hη₀ hq33 hγ h1.le
      · have hd4 : 4 ≤ d := hd4'
        have hγ := gamma_d4_q46 hd4 hk_lt hμ hμL hq46
        right; exact b2_d4_30 hd hd4 hμ hμL hη₀ hq30.le hγ hη₀
    rcases le_or_gt q (3 / 5) with hq60 | hq60
    · rcases eq_or_lt_of_le hd3 with rfl | hd4'
      · have hk2 : k = 2 := by
          by_contra hne
          have hk1 : k = 1 := by omega
          subst hk1
          have hϰ : 1 ≤ condNumber L μ := by rw [condNumber_def]; exact (one_le_div hμ).mpr hμL
          have hdiv : (1 : ℝ) / ((3 : ℝ) * condNumber L μ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          have hq_eq : q = 1 - (1 : ℝ) / ((3 : ℝ) * condNumber L μ) := by simp [q]
          linarith
        subst hk2
        have hγ := gamma_d3k2_q60 hμ hμL hq60
        right; exact b2_d3k2_46 hd le_rfl hμ hμL hη₀ hq46.le hγ hη₀
      · have hd4 : 4 ≤ d := hd4'
        have hγ := gamma_d4_q60 hd4 hk_lt hμ hμL hq60
        rcases le_or_gt η₀ 2 with h1 | h1
        · left; exact b1_d4_46 hd hd4 hμ hμL hη₀ hq46.le hγ hη₀ h1
        · right; exact b2_d4_46 hd hd4 hμ hμL hη₀ hq46.le hγ h1.le
    rcases le_or_gt q (18 / 25) with hq72 | hq72
    · have hγ := gamma_d3_q72 hd3 hk_lt hμ hμL hq72
      have hη_lo : (27 / 20 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (121 / 20) with h1 | h1
      · left; exact b1_d3_60_a hd hd3 hμ hμL hη₀ hq60.le hγ hη_lo h1
      rcases le_or_gt η₀ 7 with h2 | h2
      · left; exact b1_d3_60_b hd hd3 hμ hμL hη₀ hq60.le hγ h1.le h2
      · right; exact b2_d3_60 hd hd3 hμ hμL hη₀ hq60.le hγ h2.le
    rcases le_or_gt q (4 / 5) with hq80 | hq80
    · have hγ := gamma_d3_q80 hd3 hk_lt hμ hμL hq80
      have hη_lo : (39 / 20 : ℝ) ≤ η₀ := by nlinarith
      rcases le_or_gt η₀ (56 / 5) with h1 | h1
      · left; exact b1_d3_72_a hd hd3 hμ hμL hη₀ hq72.le hγ hη_lo h1
      rcases le_or_gt η₀ 15 with h2 | h2
      · left; exact b1_d3_72_b hd hd3 hμ hμL hη₀ hq72.le hγ h1.le h2
      · right; exact b2_d3_72 hd hd3 hμ hμL hη₀ hq72.le hγ h2.le
    · have hγ := whitenedProjL2Coeff_div_sqrt_le_one hd hk_lt hμ hμL
      have hη_lo : (11 / 4 : ℝ) ≤ η₀ := by nlinarith
      left
      rcases le_or_gt η₀ (93 / 5) with h1 | h1
      · exact b1_d3_80_a hd hd3 hμ hμL hη₀ hq80.le hγ hη_lo h1
      rcases le_or_gt η₀ (1687 / 20) with h2 | h2
      · exact b1_d3_80_b hd hd3 hμ hμL hη₀ hq80.le hγ h1.le h2
      · exact b1_d3_80_c hd hd3 hμ hμL hη₀ hq80.le hγ h2.le

end Papers.arxiv_2303_16188
