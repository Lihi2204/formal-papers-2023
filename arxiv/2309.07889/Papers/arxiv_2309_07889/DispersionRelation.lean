module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.OxygenPerturbation
public import Papers.arxiv_2309_07889.RadialPressure

/-!
# Linear Morphological Stability and Dispersion Relation (Section 3.2)

Formalization of the linear morphological stability analysis, explicit dispersion relation, inner
oxygen perturbation simplification and large-mode decay, and radial Wronskian conservation from
Section 3.2 of Erik Blom and Stefan Engblom, *Morphological stability for in silico models of
avascular tumors* (`arXiv:2309.07889`, `main.tex` lines 1045–1239).

## Main declarations

- **Inner region perturbation term (`eq:dispersion_relation_explicit`,
  `eq:oxygen_perturbation_simplified`)**:
  `Papers.«arxiv-2309.07889».innerPerturbationTerm`,
  `Papers.«arxiv-2309.07889».innerPerturbationSimplified`,
  `Papers.«arxiv-2309.07889».innerPerturbationTerm_eq_simplified`,
  `Papers.«arxiv-2309.07889».innerPerturbationTerm_pos`,
  `Papers.«arxiv-2309.07889».innerPerturbationTerm_nonneg`,
  `Papers.«arxiv-2309.07889».innerPerturbationTerm_le_upper`,
  `Papers.«arxiv-2309.07889».tendsto_innerPerturbationTerm_atTop`.
- **Dispersion relation & radial pressure derivatives (`eq:dispersion_relation_explicit`,
  `eq:dispersion_relation`, `eq:PDE_front_velocity`)**:
  `Papers.«arxiv-2309.07889».dispersionRelation`,
  `Papers.«arxiv-2309.07889».implicitDispersionRelation`,
  `Papers.«arxiv-2309.07889».deriv_radialPressureProlifDeriv_eq_frontVel`,
  `Papers.«arxiv-2309.07889».deriv_radialPressureOuterDeriv_eq_frontVel`.
- **Radial Wronskian conservation & linear stability theorems
  (`subsec:linear_stability_analysis`)**:
  `Papers.«arxiv-2309.07889».planarRadialAmp_wronskian`,
  `Papers.«arxiv-2309.07889».planarRadialAmp_wronskian_eq`,
  `Papers.«arxiv-2309.07889».planarRadialAmp_outer_decay_deriv`,
  `Papers.«arxiv-2309.07889».linear_stability_dispersion_solve_outer`,
  `Papers.«arxiv-2309.07889».linear_stability_dispersion_of_multipliers`,
  `Papers.«arxiv-2309.07889».linear_stability_dispersion`,
  `Papers.«arxiv-2309.07889».linear_stability_dispersion_rn_zero`,
  `Papers.«arxiv-2309.07889».linear_stability_dispersion_rn_rq_zero`.

## Source correspondence

- `main.tex` (`\label{subsec:linear_stability_analysis}`):
  - `\label{eq:dispersion_relation_explicit}`: `innerPerturbationTerm`, `dispersionRelation`,
    `linear_stability_dispersion`, `linear_stability_dispersion_rn_zero`,
    `linear_stability_dispersion_rn_rq_zero`.
  - `\label{eq:PDE_front_velocity}`: `deriv_radialPressureProlifDeriv_eq_frontVel`,
    `deriv_radialPressureOuterDeriv_eq_frontVel`.
  - `\label{eq:perturbation_continuity_relations}`,
    `\label{eq:perturbation_derivative-continuity_relations}`, `\label{eq:dispersion_relation}`:
    `implicitDispersionRelation`, `linear_stability_dispersion`.
  - `\label{eq:oxygen_perturbation_simplified}`: `innerPerturbationSimplified`,
    `innerPerturbationTerm_eq_simplified`, `innerPerturbationTerm_le_upper`,
    `tendsto_innerPerturbationTerm_atTop`.

## Formalization notes

The sign discrepancy in the printed derivative-continuity equations of
`eq:perturbation_derivative-continuity_relations` (`main.tex` lines 1179–1184) and the 2D planar /
constructive witnesses are formalized in `Papers.arxiv_2309_07889.DispersionWitnesses`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open Filter Topology

/-! ### 1. Inner Region Perturbation Term and Simplification -/

section InnerPerturbation

/-- Dimensionless inner-region oxygen-feedback perturbation term
`r_p^(-(k + 1)) (μ_death r_n^(k + 1) α_k^(n)/α_k^(p) + r_q^(k + 1) α_k^(q)/α_k^(p))`
(`eq:dispersion_relation_explicit`). -/
def innerPerturbationTerm (k : ℕ) (muDeath rn rq rp : ℝ) : ℝ :=
  rp ^ (-((k : ℤ) + 1)) *
    (muDeath * rn ^ (k + 1) * alphaNRatio k rn rp + rq ^ (k + 1) * alphaQRatio k rn rq rp)

theorem innerPerturbationTerm_def (k : ℕ) (muDeath rn rq rp : ℝ) :
    innerPerturbationTerm k muDeath rn rq rp =
      rp ^ (-((k : ℤ) + 1)) *
        (muDeath * rn ^ (k + 1) * alphaNRatio k rn rp + rq ^ (k + 1) * alphaQRatio k rn rq rp) :=
  rfl

/-- Quotient form of `innerPerturbationTerm`. -/
theorem innerPerturbationTerm_eq_div (k : ℕ) (muDeath rn rq rp : ℝ) :
    innerPerturbationTerm k muDeath rn rq rp =
      (muDeath * rn ^ (k + 1) * alphaNRatio k rn rp + rq ^ (k + 1) * alphaQRatio k rn rq rp) /
        rp ^ (k + 1) := by
  rw [innerPerturbationTerm_def, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, inv_mul_eq_div]

/-- Value of `innerPerturbationTerm` when `r_n = 0` (`1 ≤ k`, `r_q ≠ 0`, `r_p ≠ 0`). -/
theorem innerPerturbationTerm_rn_zero {k : ℕ} (hk : 1 ≤ k) (muDeath : ℝ) {rq rp : ℝ}
    (hrq : rq ≠ 0) (hrp : rp ≠ 0) :
    innerPerturbationTerm k muDeath 0 rq rp =
      ((1 - rp ^ (2 * k)) / (k : ℝ)) * (rq / rp) ^ (2 * k) := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrq_pow : rq ^ (k + 1) * rq ^ (k - 1) = rq ^ (2 * k) := by
    rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
  have hrp_pow : rp ^ (k + 1) * rp ^ (k - 1) = rp ^ (2 * k) := by
    rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
  rw [innerPerturbationTerm_eq_div k muDeath 0 rq rp, zero_pow (Nat.succ_ne_zero k), mul_zero,
    zero_mul, zero_add, alphaQRatio_rn_zero hk hrq, div_pow]
  calc (rq ^ (k + 1) * (rq ^ (k - 1) / ((k : ℝ) * rp ^ (k - 1)) * (1 - rp ^ (2 * k)))) /
        rp ^ (k + 1)
      = ((rq ^ (k + 1) * rq ^ (k - 1)) * (1 - rp ^ (2 * k))) /
          ((k : ℝ) * (rp ^ (k + 1) * rp ^ (k - 1))) := by ring
    _ = (rq ^ (2 * k) * (1 - rp ^ (2 * k))) / ((k : ℝ) * rp ^ (2 * k)) := by
          rw [hrq_pow, hrp_pow]
    _ = ((1 - rp ^ (2 * k)) / (k : ℝ)) * (rq ^ (2 * k) / rp ^ (2 * k)) := by
          field_simp [hk_ne, hrp]

@[simp]
theorem innerPerturbationTerm_rn_rq_zero (k : ℕ) (muDeath rp : ℝ) :
    innerPerturbationTerm k muDeath 0 0 rp = 0 := by
  rw [innerPerturbationTerm_def, zero_pow (Nat.succ_ne_zero k)]
  simp

/-- Explicit formula for `innerPerturbationTerm` at mode `k = 1` when `r_n² ≠ r_q²`. -/
theorem innerPerturbationTerm_one (muDeath : ℝ) {rn rq rp : ℝ} (hrnq : rn ^ 2 ≠ rq ^ 2) :
    innerPerturbationTerm 1 muDeath rn rq rp =
      ((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((1 - rp ^ 2) / (1 - rn ^ 2)) := by
  rw [innerPerturbationTerm_eq_div 1 muDeath rn rq rp, alphaNRatio_one, alphaQRatio_one hrnq]
  norm_num; ring

/-- Simplified inner-region perturbation expression (`eq:oxygen_perturbation_simplified`) in terms
of the squared radius ratios `θ_n = (r_n / r_p)²` and `θ_q = (r_q / r_p)²`. -/
def innerPerturbationSimplified (k : ℕ) (muDeath thetaN thetaQ rp : ℝ) : ℝ :=
  ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) *
    (muDeath * thetaN ^ k + ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) *
      (1 / (k : ℝ)) * thetaQ)

theorem innerPerturbationSimplified_def (k : ℕ) (muDeath thetaN thetaQ rp : ℝ) :
    innerPerturbationSimplified k muDeath thetaN thetaQ rp =
      ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) *
        (muDeath * thetaN ^ k + ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) *
          (1 / (k : ℝ)) * thetaQ) :=
  rfl

/-- Exact algebraic equivalence between `innerPerturbationTerm` and
`innerPerturbationSimplified` (`eq:oxygen_perturbation_simplified`). -/
theorem innerPerturbationTerm_eq_simplified {k : ℕ} (hk : 1 ≤ k) (muDeath : ℝ)
    {rn rq rp thetaN thetaQ : ℝ} (hrp : 0 < rp) (htn : rn ^ 2 = thetaN * rp ^ 2)
    (htq : rq ^ 2 = thetaQ * rp ^ 2) (hdiff : thetaN ≠ thetaQ) :
    innerPerturbationTerm k muDeath rn rq rp =
      innerPerturbationSimplified k muDeath thetaN thetaQ rp := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrn2k : rn ^ (2 * k) = thetaN ^ k * rp ^ (2 * k) := by
    rw [pow_mul, pow_mul, htn, mul_pow]
  have hrq2k : rq ^ (2 * k) = thetaQ ^ k * rp ^ (2 * k) := by
    rw [pow_mul, pow_mul, htq, mul_pow]
  have hrn_pow : rn ^ (k + 1) * rn ^ (k - 1) = rn ^ (2 * k) := by
    rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
  have hrp_pow : rp ^ (k + 1) * rp ^ (k - 1) = rp ^ (2 * k) := by
    rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
  have h1 : rp ^ (-((k : ℤ) + 1)) * (muDeath * rn ^ (k + 1) * alphaNRatio k rn rp) =
      ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) * (muDeath * thetaN ^ k) := by
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      alphaNRatio_def]
    calc (rp ^ (k + 1))⁻¹ *
          (muDeath * rn ^ (k + 1) * (rn ^ (k - 1) / rp ^ (k - 1) *
            ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k)))))
        = muDeath * ((rn ^ (k + 1) * rn ^ (k - 1)) / (rp ^ (k + 1) * rp ^ (k - 1))) *
            ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k))) := by ring
      _ = muDeath * ((thetaN ^ k * rp ^ (2 * k)) / rp ^ (2 * k)) *
            ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) := by
            rw [hrn_pow, hrp_pow, hrn2k]
      _ = ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) * (muDeath * thetaN ^ k) := by
            rw [mul_div_cancel_right₀ _ (pow_ne_zero (2 * k) hrp.ne')]; ring
  have h2 : rp ^ (-((k : ℤ) + 1)) * (rq ^ (k + 1) * alphaQRatio k rn rq rp) =
      ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) *
        (((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) * (1 / (k : ℝ)) * thetaQ) := by
    by_cases hrq0 : rq = 0
    · have htq0 : thetaQ = 0 := by
        rw [hrq0, zero_pow two_ne_zero] at htq
        exact (mul_eq_zero.mp htq.symm).resolve_right (pow_ne_zero 2 hrp.ne')
      rw [hrq0, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero, htq0, mul_zero, mul_zero]
    · have hrq_pow : rq ^ (k + 1) = rq ^ 2 * rq ^ (k - 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      have hdiff_ne : thetaQ - thetaN ≠ 0 := sub_ne_zero.mpr hdiff.symm
      have hsq_ne : rq ^ 2 - rn ^ 2 ≠ 0 := by
        rw [htq, htn, ← sub_mul]
        exact mul_ne_zero hdiff_ne (pow_ne_zero 2 hrp.ne')
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        alphaQRatio_def, inv_mul_eq_div]
      calc (rq ^ (k + 1) * ((1 / ((k : ℝ) * rq ^ (k - 1) * rp ^ (k - 1))) *
            ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ 2 - rn ^ 2)) *
            ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k))))) / rp ^ (k + 1)
          = ((rq ^ (k + 1) / rq ^ (k - 1)) * (1 / (k : ℝ)) *
              ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ 2 - rn ^ 2)) /
              (rp ^ (k + 1) * rp ^ (k - 1))) *
              ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k))) := by
              field_simp [hk_ne, hrq0, hrp.ne', hsq_ne]
        _ = (thetaQ * rp ^ 2 * (1 / (k : ℝ)) *
              (((thetaQ ^ k - thetaN ^ k) * rp ^ (2 * k)) / ((thetaQ - thetaN) * rp ^ 2)) /
              rp ^ (2 * k)) *
              ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) := by
              rw [hrq_pow, mul_div_cancel_right₀ _ (pow_ne_zero (k - 1) hrq0), hrp_pow, htq, htn,
                hrq2k, hrn2k, ← sub_mul, ← sub_mul]
        _ = ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) *
              (((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) * (1 / (k : ℝ)) * thetaQ) := by
              field_simp [hk_ne, hrp.ne', hdiff_ne]
  rw [innerPerturbationTerm_def, mul_add, h1, h2, innerPerturbationSimplified_def, mul_add]

private lemma alphaQRatio_nonneg {k : ℕ} {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn ≤ rq)
    (hrqp : rq ≤ rp) (hrp : rp < 1) : 0 ≤ alphaQRatio k rn rq rp := by
  rcases eq_or_lt_of_le hrnq with rfl | hlt
  · simp [alphaQRatio_def]
  · rcases eq_or_lt_of_le hrqp with rfl | hrqp_lt
    · by_cases hk0 : k = 0
      · subst hk0; simp [alphaQRatio_def]
      · have hrq_pos : 0 < rq := hrn.trans_lt hlt
        have hden : 0 ≤ (k : ℝ) * rq ^ (k - 1) * rq ^ (k - 1) := by positivity
        have hsq : 0 ≤ rq ^ 2 - rn ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hlt.le)
        have hpow : 0 ≤ rq ^ (2 * k) - rn ^ (2 * k) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hrn hlt.le _)
        have h1q : 0 ≤ 1 - rq ^ (2 * k) := sub_nonneg.mpr (pow_le_one₀ hrq_pos.le hrp.le)
        have h1n : 0 ≤ 1 - rn ^ (2 * k) :=
          sub_nonneg.mpr (pow_le_one₀ hrn (hlt.le.trans hrp.le))
        rw [alphaQRatio_def]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one hden) (div_nonneg hpow hsq))
          (div_nonneg h1q h1n)
    · by_cases hk0 : k = 0
      · subst hk0; simp [alphaQRatio_def]
      · exact (alphaQRatio_pos (Nat.one_le_iff_ne_zero.mpr hk0) hrn hlt hrqp_lt hrp).le

/-- Strict positivity of `innerPerturbationTerm` when `1 ≤ k`, `0 ≤ μ_death`, and
`0 ≤ r_n < r_q < r_p < 1`. -/
theorem innerPerturbationTerm_pos {k : ℕ} (hk : 1 ≤ k) {muDeath rn rq rp : ℝ}
    (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    0 < innerPerturbationTerm k muDeath rn rq rp := by
  have hrq_pos : 0 < rq := hrn.trans_lt hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have h1 : 0 ≤ muDeath * rn ^ (k + 1) * alphaNRatio k rn rp :=
    mul_nonneg (mul_nonneg hmu (pow_nonneg hrn _))
      (alphaNRatio_nonneg hrn (hrnq.le.trans hrqp.le) hrp.le)
  have h2 : 0 < rq ^ (k + 1) * alphaQRatio k rn rq rp :=
    mul_pos (pow_pos hrq_pos _) (alphaQRatio_pos hk hrn hrnq hrqp hrp)
  rw [innerPerturbationTerm_def]
  exact mul_pos (zpow_pos hrp_pos _) (add_pos_of_nonneg_of_pos h1 h2)

/-- Nonnegativity of `innerPerturbationTerm` when `0 ≤ μ_death` and `0 ≤ r_n ≤ r_q ≤ r_p < 1`. -/
theorem innerPerturbationTerm_nonneg (k : ℕ) {muDeath rn rq rp : ℝ} (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn ≤ rq) (hrqp : rq ≤ rp) (hrp : rp < 1) :
    0 ≤ innerPerturbationTerm k muDeath rn rq rp := by
  have hrp_nn : 0 ≤ rp := hrn.trans (hrnq.trans hrqp)
  have h1 : 0 ≤ muDeath * rn ^ (k + 1) * alphaNRatio k rn rp :=
    mul_nonneg (mul_nonneg hmu (pow_nonneg hrn _))
      (alphaNRatio_nonneg hrn (hrnq.trans hrqp) hrp.le)
  have h2 : 0 ≤ rq ^ (k + 1) * alphaQRatio k rn rq rp :=
    mul_nonneg (pow_nonneg (hrn.trans hrnq) _) (alphaQRatio_nonneg hrn hrnq hrqp hrp)
  rw [innerPerturbationTerm_def]
  exact mul_nonneg (zpow_nonneg hrp_nn _) (add_nonneg h1 h2)

private lemma sub_pow_eq_sub_mul_sum_range (x y : ℝ) :
    ∀ k : ℕ, x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
      have ih := sub_pow_eq_sub_mul_sum_range x y k
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hsum : (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - j) =
          y * ((x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
        ring
      rw [hsum, ← ih]
      ring

/-- Upper bound `innerPerturbationTerm ≤ μ_death θ_n^k + θ_q^k` for `1 ≤ k` and
`0 ≤ r_n < r_q < r_p < 1`. -/
theorem innerPerturbationTerm_le_upper {k : ℕ} (hk : 1 ≤ k) {muDeath rn rq rp thetaN thetaQ : ℝ}
    (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    (htn : rn ^ 2 = thetaN * rp ^ 2) (htq : rq ^ 2 = thetaQ * rp ^ 2) :
    innerPerturbationTerm k muDeath rn rq rp ≤ muDeath * thetaN ^ k + thetaQ ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrq_pos : 0 < rq := hrn.trans_lt hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have hrp_sq_pos : 0 < rp ^ 2 := sq_pos_of_pos hrp_pos
  have htn_nn : 0 ≤ thetaN := by
    have hmul : 0 ≤ thetaN * rp ^ 2 := htn ▸ sq_nonneg rn
    exact nonneg_of_mul_nonneg_left hmul hrp_sq_pos
  have htn_lt_tq : thetaN < thetaQ := by
    have hsq : rn ^ 2 < rq ^ 2 := sq_lt_sq' (by linarith) hrnq
    rw [htn, htq] at hsq
    exact (mul_lt_mul_iff_left₀ hrp_sq_pos).mp hsq
  have htq_pos : 0 < thetaQ := htn_nn.trans_lt htn_lt_tq
  have htq_lt1 : thetaQ < 1 := by
    have hsq : rq ^ 2 < rp ^ 2 := sq_lt_sq' (by linarith) hrqp
    rw [htq] at hsq
    nlinarith
  have htn_lt1 : thetaN < 1 := htn_lt_tq.trans htq_lt1
  have hrp2k_lt1 : rp ^ (2 * k) < 1 := pow_lt_one₀ hrp_pos.le hrp (by omega)
  have htnk_le1 : thetaN ^ k ≤ 1 := pow_le_one₀ htn_nn htn_lt1.le
  have hden_pos : 0 < 1 - thetaN ^ k * rp ^ (2 * k) := by
    nlinarith [pow_nonneg htn_nn k, pow_nonneg hrp_pos.le (2 * k)]
  have hfac_le1 : (1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k)) ≤ 1 := by
    rw [div_le_one hden_pos]
    nlinarith [pow_nonneg hrp_pos.le (2 * k)]
  have hgeom_le : (thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN) ≤ (k : ℝ) * thetaQ ^ (k - 1) := by
    have hsub_pos : 0 < thetaQ - thetaN := sub_pos.mpr htn_lt_tq
    rw [sub_pow_eq_sub_mul_sum_range, mul_div_cancel_left₀ _ hsub_pos.ne']
    have hterm : ∀ j ∈ Finset.range k, thetaQ ^ j * thetaN ^ (k - 1 - j) ≤ thetaQ ^ (k - 1) := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      calc thetaQ ^ j * thetaN ^ (k - 1 - j)
          ≤ thetaQ ^ j * thetaQ ^ (k - 1 - j) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htn_nn htn_lt_tq.le _)
              (pow_nonneg htq_pos.le _)
        _ = thetaQ ^ (k - 1) := by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
    calc ∑ j ∈ Finset.range k, thetaQ ^ j * thetaN ^ (k - 1 - j)
        ≤ ∑ _j ∈ Finset.range k, thetaQ ^ (k - 1) := Finset.sum_le_sum hterm
      _ = (k : ℝ) * thetaQ ^ (k - 1) := by simp
  have hsec_le : ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) * (1 / (k : ℝ)) * thetaQ ≤
      thetaQ ^ k := by
    calc ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) * (1 / (k : ℝ)) * thetaQ
        ≤ ((k : ℝ) * thetaQ ^ (k - 1)) * (1 / (k : ℝ)) * thetaQ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgeom_le (div_nonneg zero_le_one hk_pos.le)) htq_pos.le
      _ = thetaQ ^ (k - 1) * thetaQ := by field_simp [hk_pos.ne']
      _ = thetaQ ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hsec_nn : 0 ≤ muDeath * thetaN ^ k +
      ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) * (1 / (k : ℝ)) * thetaQ := by
    have hpow_le : thetaN ^ k ≤ thetaQ ^ k := pow_le_pow_left₀ htn_nn htn_lt_tq.le _
    exact add_nonneg (mul_nonneg hmu (pow_nonneg htn_nn _))
      (mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hpow_le) (sub_pos.mpr htn_lt_tq).le)
        (div_nonneg zero_le_one hk_pos.le)) htq_pos.le)
  rw [innerPerturbationTerm_eq_simplified hk muDeath hrp_pos htn htq htn_lt_tq.ne,
    innerPerturbationSimplified_def]
  calc ((1 - rp ^ (2 * k)) / (1 - thetaN ^ k * rp ^ (2 * k))) *
        (muDeath * thetaN ^ k + ((thetaQ ^ k - thetaN ^ k) / (thetaQ - thetaN)) *
          (1 / (k : ℝ)) * thetaQ)
      ≤ 1 * (muDeath * thetaN ^ k + thetaQ ^ k) :=
        mul_le_mul hfac_le1 (add_le_add_right hsec_le _) hsec_nn zero_le_one
    _ = muDeath * thetaN ^ k + thetaQ ^ k := one_mul _

/-- Asymptotic decay of `innerPerturbationTerm k` to `0` as `k → ∞` when `0 ≤ μ_death` and
`0 ≤ r_n < r_q < r_p < 1` (`eq:oxygen_perturbation_simplified`). -/
theorem tendsto_innerPerturbationTerm_atTop {muDeath rn rq rp : ℝ} (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    Tendsto (fun k ↦ innerPerturbationTerm k muDeath rn rq rp) atTop (𝓝 0) := by
  have hrq_pos : 0 < rq := hrn.trans_lt hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  let thetaN : ℝ := (rn / rp) ^ 2
  let thetaQ : ℝ := (rq / rp) ^ 2
  have htn : rn ^ 2 = thetaN * rp ^ 2 := by dsimp only [thetaN]; field_simp [hrp_pos.ne']
  have htq : rq ^ 2 = thetaQ * rp ^ 2 := by dsimp only [thetaQ]; field_simp [hrp_pos.ne']
  have htn_nn : 0 ≤ thetaN := sq_nonneg _
  have htn_lt1 : thetaN < 1 := by
    rw [show thetaN = (rn / rp) ^ 2 from rfl, sq_lt_one_iff₀ (div_nonneg hrn hrp_pos.le)]
    exact (div_lt_one hrp_pos).mpr (hrnq.trans hrqp)
  have htq_nn : 0 ≤ thetaQ := sq_nonneg _
  have htq_lt1 : thetaQ < 1 := by
    rw [show thetaQ = (rq / rp) ^ 2 from rfl, sq_lt_one_iff₀ (div_nonneg hrq_pos.le hrp_pos.le)]
    exact (div_lt_one hrp_pos).mpr hrqp
  have hupper : Tendsto (fun k ↦ muDeath * thetaN ^ k + thetaQ ^ k) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one htn_nn htn_lt1).const_mul muDeath
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one htq_nn htq_lt1
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun k ↦
      innerPerturbationTerm_nonneg k hmu hrn hrnq.le hrqp.le hrp) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact innerPerturbationTerm_le_upper hk hmu hrn hrnq hrqp hrp htn htq

end InnerPerturbation

/-! ### 2. Explicit and Implicit Dispersion Relations and Radial Pressure Derivatives -/

section DispersionDefinitions

/-- Explicit morphological growth rate `Λ(k)` (`eq:dispersion_relation_explicit`). -/
def dispersionRelation (k : ℕ) (dExt muDeath sigma rn rq rp : ℝ) : ℝ :=
  (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
    (dExt / (1 + dExt)) * (1 - innerPerturbationTerm k muDeath rn rq rp -
      sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3))

theorem dispersionRelation_def (k : ℕ) (dExt muDeath sigma rn rq rp : ℝ) :
    dispersionRelation k dExt muDeath sigma rn rq rp =
      (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
        (dExt / (1 + dExt)) * (1 - innerPerturbationTerm k muDeath rn rq rp -
          sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) :=
  rfl

/-- Implicit dispersion relation `-(p_p''(r_p) + γ_k^(p)'(r_p) / α_k^(p))`
(`eq:dispersion_relation`). -/
def implicitDispersionRelation (muDeath rn rq rp alphaP gammaP' : ℝ) : ℝ :=
  -(deriv (radialPressureProlifDeriv muDeath rn rq) rp + gammaP' / alphaP)

theorem implicitDispersionRelation_def (muDeath rn rq rp alphaP gammaP' : ℝ) :
    implicitDispersionRelation muDeath rn rq rp alphaP gammaP' =
      -(deriv (radialPressureProlifDeriv muDeath rn rq) rp + gammaP' / alphaP) :=
  rfl

/-- Expressing `p_p''(r_p)` in terms of `radialFrontVel` (`r_p ≠ 0`). -/
theorem deriv_radialPressureProlifDeriv_eq_frontVel (muDeath rn rq : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    deriv (radialPressureProlifDeriv muDeath rn rq) rp =
      radialFrontVel muDeath rn rq rp / rp - 1 := by
  rw [(hasDerivAt_radialPressureProlifDeriv muDeath rn rq hrp).deriv, radialFrontVel_def]
  field_simp [hrp]; ring

/-- Expressing `p_ext''(r_p)` in terms of `radialFrontVel` (`D_ext ≠ 0`, `r_p ≠ 0`). -/
theorem deriv_radialPressureOuterDeriv_eq_frontVel {dExt : ℝ} (hdExt : dExt ≠ 0)
    (muDeath rn rq : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp =
      radialFrontVel muDeath rn rq rp / (dExt * rp) := by
  rw [(hasDerivAt_radialPressureOuterDeriv dExt muDeath rn rq rp hrp).deriv, radialFrontVel_def]
  field_simp [hdExt, hrp]

end DispersionDefinitions

/-! ### 3. Radial Wronskian Conservation and Linear Stability Theorems -/

section WronskianAndDispersion

/-- Wronskian invariant `r^(k + 1) γ'(r) - k r^k γ(r) = -2 k c₂` for `planarRadialAmp k c₁ c₂`
(`r ≠ 0`). -/
theorem planarRadialAmp_wronskian (k : ℕ) (c1 c2 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ (k + 1) * deriv (planarRadialAmp k c1 c2) r -
        (k : ℝ) * r ^ k * planarRadialAmp k c1 c2 r = -2 * (k : ℝ) * c2 := by
  have h := congrArg (fun z ↦ r ^ k * z) (mul_deriv_planarRadialAmp_sub k c1 c2 hr)
  have hpow : r ^ k * r = r ^ (k + 1) := by rw [pow_succ]
  calc r ^ (k + 1) * deriv (planarRadialAmp k c1 c2) r -
        (k : ℝ) * r ^ k * planarRadialAmp k c1 c2 r
      = r ^ k * (r * deriv (planarRadialAmp k c1 c2) r - (k : ℝ) * planarRadialAmp k c1 c2 r) := by
          rw [← hpow]; ring
    _ = r ^ k * (-2 * (k : ℝ) * c2 / r ^ k) := h
    _ = -2 * (k : ℝ) * c2 := by field_simp [pow_ne_zero k hr]

/-- Invariance of the radial Wronskian `r^(k + 1) γ'(r) - k r^k γ(r)` across nonzero radii
`r₁, r₂ ≠ 0`. -/
theorem planarRadialAmp_wronskian_eq (k : ℕ) (c1 c2 : ℝ) {r1 r2 : ℝ}
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) :
    r1 ^ (k + 1) * deriv (planarRadialAmp k c1 c2) r1 -
        (k : ℝ) * r1 ^ k * planarRadialAmp k c1 c2 r1 =
      r2 ^ (k + 1) * deriv (planarRadialAmp k c1 c2) r2 -
        (k : ℝ) * r2 ^ k * planarRadialAmp k c1 c2 r2 :=
  (planarRadialAmp_wronskian k c1 c2 hr1).trans (planarRadialAmp_wronskian k c1 c2 hr2).symm

/-- Decay derivative identity `r γ'(r) = -k γ(r)` for exterior decaying modes `c₁ = 0`
(`r ≠ 0`). -/
theorem planarRadialAmp_outer_decay_deriv (k : ℕ) (c2 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (planarRadialAmp k 0 c2) r = -(k : ℝ) * planarRadialAmp k 0 c2 r := by
  have h := mul_deriv_planarRadialAmp_add k 0 c2 hr
  simp only [mul_zero, zero_mul] at h
  linarith

/-- Outer-boundary reduction expressing `implicitDispersionRelation` from the Wronskian value
`innerVal`, the Young--Laplace capillary jump, and outer normal Darcy flux continuity at `r_p`. -/
theorem linear_stability_dispersion_solve_outer {k : ℕ} {dExt muDeath sigma rn rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hrp : rp ≠ 0)
    {c2Ext c1P c2P alphaP innerVal : ℝ} (halphaP : alphaP ≠ 0)
    (hwronskian : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp = rp ^ (k + 1) * alphaP * innerVal)
    (hyl_rp : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
        radialPressureProlifDeriv muDeath rn rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hflux_rp : deriv (planarRadialAmp k c1P c2P) rp +
        deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP)) :
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
        (dExt / (1 + dExt)) * (1 - innerVal - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) := by
  have h1dExt : 1 + dExt ≠ 0 := fun h ↦ hdExt1 (by linarith)
  have hdec := planarRadialAmp_outer_decay_deriv k c2Ext hrp
  have hwr_div : rp * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * planarRadialAmp k c1P c2P rp = rp * alphaP * innerVal := by
    have hrpk : rp ^ (k + 1) = rp ^ k * rp := by rw [pow_succ]
    rw [hrpk] at hwronskian
    exact mul_left_cancel₀ (pow_ne_zero k hrp) (by linear_combination hwronskian)
  have hcomb : (1 + dExt) * rp * (deriv (planarRadialAmp k c1P c2P) rp +
      deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP) =
      dExt * rp * (alphaP * innerVal) +
        dExt * rp * deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP +
        dExt * rp * deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP +
        dExt * (k : ℝ) * (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
          radialPressureProlifDeriv muDeath rn rq rp +
          sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP := by
    linear_combination dExt * hwr_div + (dExt * (k : ℝ)) * hyl_rp + dExt * hdec + rp * hflux_rp
  have hout_eq : radialPressureOuterDeriv dExt muDeath rn rq rp rp =
      -radialFrontVel muDeath rn rq rp / dExt := by
    have h := radialPressureProlifDeriv_eq_flux_outer hdExt0 muDeath rn rq rp
    rw [radialPressureProlifDeriv_at_rp_eq] at h
    exact (eq_div_iff_mul_eq hdExt0).mpr (by linarith)
  rw [radialPressureProlifDeriv_at_rp_eq,
    deriv_radialPressureProlifDeriv_eq_frontVel muDeath rn rq hrp,
    deriv_radialPressureOuterDeriv_eq_frontVel hdExt0 muDeath rn rq hrp,
    hout_eq] at hcomb
  rw [implicitDispersionRelation_def, deriv_radialPressureProlifDeriv_eq_frontVel muDeath rn rq hrp]
  have hrp_div : -(radialFrontVel muDeath rn rq rp / rp - 1 +
      deriv (planarRadialAmp k c1P c2P) rp / alphaP) =
      -((deriv (planarRadialAmp k c1P c2P) rp +
        (radialFrontVel muDeath rn rq rp / rp - 1) * alphaP) / alphaP) := by
    field_simp [halphaP]; ring
  rw [hrp_div]
  have hmul : (1 + dExt) * rp * (deriv (planarRadialAmp k c1P c2P) rp +
      (radialFrontVel muDeath rn rq rp / rp - 1) * alphaP) =
      -((1 + dExt) * rp * alphaP * ((radialFrontVel muDeath rn rq rp / rp) *
        (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) + (dExt / (1 + dExt)) * (1 - innerVal -
          sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)))) := by
    calc (1 + dExt) * rp * (deriv (planarRadialAmp k c1P c2P) rp +
          (radialFrontVel muDeath rn rq rp / rp - 1) * alphaP)
        = dExt * rp * (alphaP * innerVal) +
            dExt * rp * (radialFrontVel muDeath rn rq rp / rp - 1) * alphaP +
            dExt * rp * (radialFrontVel muDeath rn rq rp / (dExt * rp)) * alphaP +
            dExt * (k : ℝ) * (-radialFrontVel muDeath rn rq rp / dExt -
              -radialFrontVel muDeath rn rq rp + sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP :=
          hcomb
      _ = -((1 + dExt) * rp * alphaP * ((radialFrontVel muDeath rn rq rp / rp) *
            (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) + (dExt / (1 + dExt)) * (1 - innerVal -
              sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)))) := by
          field_simp [hdExt0, h1dExt, hrp]; ring
  have hdiv : (deriv (planarRadialAmp k c1P c2P) rp +
      (radialFrontVel muDeath rn rq rp / rp - 1) * alphaP) / alphaP =
      -((radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
        (dExt / (1 + dExt)) * (1 - innerVal -
          sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3))) := by
    rw [div_eq_iff halphaP]
    apply mul_left_cancel₀ (mul_ne_zero h1dExt hrp)
    linear_combination hmul
  rw [hdiv, neg_neg]

/-- Parameterized dispersion relation identity for general inner derivative-jump multipliers
`(sQ, sN)` across `r_q` and `r_n`. -/
theorem linear_stability_dispersion_of_multipliers {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma lam rn rq rp sQ sN : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ} (halphaP : alphaP ≠ 0)
    (hc_outer : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hc_cont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hc_cont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq)
    (hc_cont_rn : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn)
    (hc_deriv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hc_deriv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q a2Q) rq = 0)
    (hc_deriv_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN)
    (hc_thresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0)
    (hc_thresh_rn : alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0)
    {c2Ext c1P c2P c1Q c2Q c1N : ℝ}
    (hp_yl_rp : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
        radialPressureProlifDeriv muDeath rn rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_cont_rq : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq)
    (hp_cont_rn : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn)
    (hp_flux_rp : deriv (planarRadialAmp k c1P c2P) rp +
        deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP))
    (hp_deriv_rq : deriv (planarRadialAmp k c1P c2P) rq -
      deriv (planarRadialAmp k c1Q c2Q) rq = sQ * alphaQ)
    (hp_deriv_rn : deriv (planarRadialAmp k c1Q c2Q) rn -
      deriv (planarRadialAmp k c1N 0) rn = sN * alphaN) :
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
        (dExt / (1 + dExt)) * (1 -
          rp ^ (-((k : ℤ) + 1)) * (sN * rn ^ (k + 1) * alphaNRatio k rn rp +
            sQ * rq ^ (k + 1) * alphaQRatio k rn rq rp) -
          sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) := by
  have hrq_pos : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  obtain ⟨halphaQ, halphaN⟩ := oxygen_perturbation_response hk hlam hrn hrnq hrqp hrp
    hc_outer hc_cont_rp hc_cont_rq hc_cont_rn hc_deriv_rp hc_deriv_rq hc_deriv_rn
    hc_thresh_rq hc_thresh_rn
  have hwn : rn ^ (k + 1) * deriv (planarRadialAmp k c1N 0) rn -
      (k : ℝ) * rn ^ k * planarRadialAmp k c1N 0 rn = 0 := by
    simpa using planarRadialAmp_wronskian k c1N 0 hrn.ne'
  have hwq_rn : rn ^ (k + 1) * deriv (planarRadialAmp k c1Q c2Q) rn -
      (k : ℝ) * rn ^ k * planarRadialAmp k c1Q c2Q rn = sN * rn ^ (k + 1) * alphaN := by
    linear_combination hwn + rn ^ (k + 1) * hp_deriv_rn - (k : ℝ) * rn ^ k * hp_cont_rn
  have hwp_rq : rq ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rq -
      (k : ℝ) * rq ^ k * planarRadialAmp k c1P c2P rq =
      sN * rn ^ (k + 1) * alphaN + sQ * rq ^ (k + 1) * alphaQ := by
    have hwq := planarRadialAmp_wronskian_eq k c1Q c2Q hrq_pos.ne' hrn.ne'
    linear_combination hwq + hwq_rn + rq ^ (k + 1) * hp_deriv_rq - (k : ℝ) * rq ^ k * hp_cont_rq
  have hwp_rp : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp =
      rp ^ (k + 1) * alphaP * (rp ^ (-((k : ℤ) + 1)) * (sN * rn ^ (k + 1) * alphaNRatio k rn rp +
        sQ * rq ^ (k + 1) * alphaQRatio k rn rq rp)) := by
    have hpow_id : rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1)) = 1 := by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero (k + 1) hrp_pos.ne')]
    have hwp := planarRadialAmp_wronskian_eq k c1P c2P hrp_pos.ne' hrq_pos.ne'
    rw [hwp, hwp_rq, halphaN, halphaQ]
    calc sN * rn ^ (k + 1) * (alphaNRatio k rn rp * alphaP) +
          sQ * rq ^ (k + 1) * (alphaQRatio k rn rq rp * alphaP)
        = (1 : ℝ) * alphaP * (sN * rn ^ (k + 1) * alphaNRatio k rn rp +
            sQ * rq ^ (k + 1) * alphaQRatio k rn rq rp) := by ring
      _ = (rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1))) * alphaP *
            (sN * rn ^ (k + 1) * alphaNRatio k rn rp +
              sQ * rq ^ (k + 1) * alphaQRatio k rn rq rp) := by rw [hpow_id]
      _ = rp ^ (k + 1) * alphaP * (rp ^ (-((k : ℤ) + 1)) *
            (sN * rn ^ (k + 1) * alphaNRatio k rn rp +
              sQ * rq ^ (k + 1) * alphaQRatio k rn rq rp)) := by ring
  exact linear_stability_dispersion_solve_outer hdExt0 hdExt1 hrp_pos.ne' halphaP hwp_rp
    hp_yl_rp hp_flux_rp

/-- **Linear morphological stability dispersion relation (`eq:dispersion_relation_explicit`)**:
combining oxygen perturbation response (`oxygen_perturbation_response`) with pressure
perturbation continuity, Young--Laplace jump, Darcy flux continuity at `r_p`, and `C¹` derivative
continuity at `r_q` and `r_n` yields `implicitDispersionRelation = dispersionRelation`. -/
theorem linear_stability_dispersion {k : ℕ} (hk : 1 ≤ k) {dExt muDeath sigma lam rn rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ} (halphaP : alphaP ≠ 0)
    (hc_outer : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hc_cont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hc_cont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq)
    (hc_cont_rn : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn)
    (hc_deriv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hc_deriv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q a2Q) rq = 0)
    (hc_deriv_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN)
    (hc_thresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0)
    (hc_thresh_rn : alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0)
    {c2Ext c1P c2P c1Q c2Q c1N : ℝ}
    (hp_yl_rp : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
        radialPressureProlifDeriv muDeath rn rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_cont_rq : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq)
    (hp_cont_rn : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn)
    (hp_flux_rp : deriv (planarRadialAmp k c1P c2P) rp +
        deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP))
    (hp_deriv_rq : deriv (planarRadialAmp k c1P c2P) rq -
      deriv (planarRadialAmp k c1Q c2Q) rq =
        (deriv (radialPressureQuiescentDeriv muDeath rn) rq -
          deriv (radialPressureProlifDeriv muDeath rn rq) rq) * alphaQ)
    (hp_deriv_rn : deriv (planarRadialAmp k c1Q c2Q) rn -
      deriv (planarRadialAmp k c1N 0) rn =
        (deriv (radialPressureNecroticDeriv muDeath) rn -
          deriv (radialPressureQuiescentDeriv muDeath rn) rn) * alphaN) :
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      dispersionRelation k dExt muDeath sigma rn rq rp := by
  have hrq_pos : 0 < rq := hrn.trans hrnq
  rw [radialPressure_secondDeriv_jump_rq muDeath rn hrq_pos.ne'] at hp_deriv_rq
  rw [radialPressure_secondDeriv_jump_rn muDeath hrn.ne'] at hp_deriv_rn
  have h := linear_stability_dispersion_of_multipliers hk hdExt0 hdExt1 hlam hrn hrnq hrqp hrp
    halphaP hc_outer hc_cont_rp hc_cont_rq hc_cont_rn hc_deriv_rp hc_deriv_rq hc_deriv_rn
    hc_thresh_rq hc_thresh_rn hp_yl_rp hp_cont_rq hp_cont_rn hp_flux_rp hp_deriv_rq hp_deriv_rn
  simpa [dispersionRelation_def, innerPerturbationTerm_def] using h

/-- Boundary case `r_n = 0 < r_q < r_p` of the linear dispersion relation (`c₂^(q) = 0`),
using `oxygen_perturbation_response_rn_zero`. -/
theorem linear_stability_dispersion_rn_zero {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma lam rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrq : 0 < rq) (hrqp : rq < rp)
    {a1Ext a2Ext a1P a2P a1Q alphaP alphaQ : ℝ} (halphaP : alphaP ≠ 0)
    (hc_outer : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hc_cont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hc_cont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q 0 rq)
    (hc_deriv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hc_deriv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q 0) rq = 0)
    (hc_thresh_rq : alphaQ * radialOxygenAnnulusDeriv lam 0 rq + planarRadialAmp k a1Q 0 rq = 0)
    {c2Ext c1P c2P c1Q : ℝ}
    (hp_yl_rp : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath 0 rq rp rp -
        radialPressureProlifDeriv muDeath 0 rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_cont_rq : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q 0 rq)
    (hp_flux_rp : deriv (planarRadialAmp k c1P c2P) rp +
        deriv (radialPressureProlifDeriv muDeath 0 rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath 0 rq rp) rp * alphaP))
    (hp_deriv_rq : deriv (planarRadialAmp k c1P c2P) rq -
      deriv (planarRadialAmp k c1Q 0) rq =
        (deriv (radialPressureQuiescentDeriv muDeath 0) rq -
          deriv (radialPressureProlifDeriv muDeath 0 rq) rq) * alphaQ) :
    implicitDispersionRelation muDeath 0 rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      dispersionRelation k dExt muDeath sigma 0 rq rp := by
  have hrp_pos : 0 < rp := hrq.trans hrqp
  have halphaQ : alphaQ = alphaQRatio k 0 rq rp * alphaP :=
    oxygen_perturbation_response_rn_zero hk hlam hrq hrqp hc_outer hc_cont_rp hc_cont_rq
      hc_deriv_rp hc_deriv_rq hc_thresh_rq
  rw [radialPressure_secondDeriv_jump_rq muDeath 0 hrq.ne', one_mul] at hp_deriv_rq
  have hwq : rq ^ (k + 1) * deriv (planarRadialAmp k c1Q 0) rq -
      (k : ℝ) * rq ^ k * planarRadialAmp k c1Q 0 rq = 0 := by
    simpa using planarRadialAmp_wronskian k c1Q 0 hrq.ne'
  have hwp_rq : rq ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rq -
      (k : ℝ) * rq ^ k * planarRadialAmp k c1P c2P rq = rq ^ (k + 1) * alphaQ := by
    linear_combination hwq + rq ^ (k + 1) * hp_deriv_rq - (k : ℝ) * rq ^ k * hp_cont_rq
  have hwp_rp : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp =
      rp ^ (k + 1) * alphaP * innerPerturbationTerm k muDeath 0 rq rp := by
    have hpow_id : rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1)) = 1 := by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero (k + 1) hrp_pos.ne')]
    have hwp := planarRadialAmp_wronskian_eq k c1P c2P hrp_pos.ne' hrq.ne'
    rw [hwp, hwp_rq, halphaQ, innerPerturbationTerm_def, zero_pow (Nat.succ_ne_zero k)]
    simp only [mul_zero, zero_mul, zero_add]
    calc rq ^ (k + 1) * (alphaQRatio k 0 rq rp * alphaP)
        = (rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1))) * alphaP *
            (rq ^ (k + 1) * alphaQRatio k 0 rq rp) := by rw [hpow_id]; ring
      _ = rp ^ (k + 1) * alphaP * (rp ^ (-((k : ℤ) + 1)) *
            (rq ^ (k + 1) * alphaQRatio k 0 rq rp)) := by ring
  simpa [dispersionRelation_def] using
    linear_stability_dispersion_solve_outer hdExt0 hdExt1 hrp_pos.ne' halphaP hwp_rp
      hp_yl_rp hp_flux_rp

/-- Boundary case `r_n = r_q = 0 < r_p < 1` of the linear dispersion relation (`c₂^(p) = 0`),
representing a purely proliferative tumor without inner interfaces. -/
theorem linear_stability_dispersion_rn_rq_zero (k : ℕ) {dExt muDeath sigma rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hrp : 0 < rp)
    {c2Ext c1P alphaP : ℝ} (halphaP : alphaP ≠ 0)
    (hp_yl_rp : planarRadialAmp k c1P 0 rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath 0 0 rp rp -
        radialPressureProlifDeriv muDeath 0 0 rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_flux_rp : deriv (planarRadialAmp k c1P 0) rp +
        deriv (radialPressureProlifDeriv muDeath 0 0) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath 0 0 rp) rp * alphaP)) :
    implicitDispersionRelation muDeath 0 0 rp alphaP (deriv (planarRadialAmp k c1P 0) rp) =
      dispersionRelation k dExt muDeath sigma 0 0 rp := by
  have hwp_rp : rp ^ (k + 1) * deriv (planarRadialAmp k c1P 0) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P 0 rp =
      rp ^ (k + 1) * alphaP * innerPerturbationTerm k muDeath 0 0 rp := by
    rw [innerPerturbationTerm_rn_rq_zero, mul_zero]
    simpa using planarRadialAmp_wronskian k c1P 0 hrp.ne'
  simpa [dispersionRelation_def] using
    linear_stability_dispersion_solve_outer hdExt0 hdExt1 hrp.ne' halphaP hwp_rp
      hp_yl_rp hp_flux_rp

end WronskianAndDispersion

end Papers.arxiv_2309_07889

end
