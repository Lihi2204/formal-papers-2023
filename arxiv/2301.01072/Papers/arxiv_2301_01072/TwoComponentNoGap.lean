module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.AprioriEstimates

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Component Splitting Problems Without Exponent Gap Restrictions

Section 1 (`Remark 1.1`) and Section 5 (`Remark 5.2`–`Remark 5.3`, `\label{proof rem 2}`–
`\label{proof rem 3}`) of Bildhauer & Fuchs (`arXiv:2301.01072v1`): for $n = 2$ symmetric power
growth with $1 < q_2 \le q_1$ and **no upper bound on $q_1$**, the two-step iteration closes with
$\tau_0 = 0$ on the first step and $\tau_1 = 2(1 + \gamma_0)$ on the second step, yielding
uniform a priori higher integrability without any exponent gap condition.

## Main declarations

* `Papers.arxiv_2301_01072.two_component_no_gap_remark`: Remarks 1.1, 5.2, and 5.3 —
  unrestricted two-step exponent admissibility for all $1 < q_2 \le q_1$.
* `Papers.arxiv_2301_01072.higher_integrability_two_component_apriori`: uniform a priori
  higher integrability for $n = 2$ symmetric growth components with $1 < q_2 \le q_1$ and zero
  exponent gap restriction.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 1 (`Remark 1.1`) and Section 5 (`Remark \ref{proof rem 2}`,
    `Remark \ref{proof rem 3}`): `two_component_no_gap_remark`,
    `higher_integrability_two_component_apriori`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section TwoComponentNoGap

private lemma continuous_piLp_apply_tc (j : Fin 2) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin 2) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous

private lemma abs_le_norm_piLp_tc (Z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

/-- **Remarks 1.1, 5.2, and 5.3 (`\label{proof rem 2}`–`\label{proof rem 3}`): Two-component
splitting without exponent gap restrictions.**
For any $1 < q_2 \le q_1$ (with no upper bound on $q_1$):
1. $q_2 < 2 q_1 + 2$ holds automatically (`Remark 5.2`);
2. whenever $q_2 > 2$, $\frac{3}{2} < \frac{q_1}{2}\frac{3}{q_2 - 2}$ (`Remark 5.3`);
3. there exist $\varepsilon_0, \gamma_0, \varepsilon_1, \gamma_1$ satisfying both steps of
   `(\ref{iter 1})` with $\tau_0 = 0$ (bounding component $0$ via the energy of component $1$)
   and $\tau_1 = 2(1 + \gamma_0)$ (bounding component $1$ via the higher integrability of
   component $0$). -/
theorem two_component_no_gap_remark {q₁ q₂ : ℝ} (hq₂ : 1 < q₂) (hle : q₂ ≤ q₁) :
    q₂ < 2 * q₁ + 2 ∧
    (2 < q₂ → (3 / 2 : ℝ) < (q₁ / 2) * (3 / (q₂ - 2))) ∧
    (∃ eps₀ gamma₀ eps₁ gamma₁ : ℝ,
      0 < eps₀ ∧ eps₀ < 1 ∧ eps₀ < q₁ / 2 ∧ -(1 / 2 : ℝ) < gamma₀ ∧
      0 < eps₁ ∧ eps₁ < 1 ∧ eps₁ < q₂ / 2 ∧ -(1 / 2 : ℝ) < gamma₁ ∧
      (2 < q₂ → 1 + gamma₀ < (q₁ / 2) * (2 / (q₂ - 2)) - eps₀ * (q₂ / (q₂ - 2))) ∧
      (2 < q₁ → 1 + gamma₁ <
        (q₂ / 2) * ((2 + 2 * (1 + gamma₀)) / (q₁ - 2)) -
          eps₁ * ((2 * (1 + gamma₀) + q₁) / (q₁ - 2)))) := by
  have hq₁ : 1 < q₁ := hq₂.trans_le hle
  refine ⟨by linarith, fun hq2_gt ↦ ?_, ?_⟩
  · have hden : 0 < q₂ - 2 := sub_pos.mpr hq2_gt
    rw [show (q₁ / 2) * (3 / (q₂ - 2)) = (3 * q₁) / (2 * (q₂ - 2)) by field_simp [hden.ne'],
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    linarith
  · by_cases hq2_gt : 2 < q₂
    · have hden2 : 0 < q₂ - 2 := sub_pos.mpr hq2_gt
      have hq1_gt : 2 < q₁ := hq2_gt.trans_le hle
      have hden1 : 0 < q₁ - 2 := sub_pos.mpr hq1_gt
      have hq2_pos : 0 < q₂ := by linarith
      have hq1_pos : 0 < q₁ := by linarith
      let gamma₀ : ℝ := q₁ / q₂ - 1
      let eps₀ : ℝ := min (1 / 2) (q₁ / q₂ ^ 2)
      let gamma₁ : ℝ := 0
      let eps₁ : ℝ := min (1 / 2) (q₂ / (4 * q₁))
      have heps0_pos : 0 < eps₀ := lt_min (by norm_num) (by positivity)
      have heps0_le_half : eps₀ ≤ 1 / 2 := min_le_left _ _
      have heps0_le_q : eps₀ ≤ q₁ / q₂ ^ 2 := min_le_right _ _
      have heps1_pos : 0 < eps₁ := lt_min (by norm_num) (by positivity)
      have heps1_le_half : eps₁ ≤ 1 / 2 := min_le_left _ _
      have heps1_le_q : eps₁ ≤ q₂ / (4 * q₁) := min_le_right _ _
      have hratio_ge1 : 1 ≤ q₁ / q₂ := (one_le_div hq2_pos).mpr hle
      refine ⟨eps₀, gamma₀, eps₁, gamma₁, heps0_pos, by linarith, by linarith,
        by dsimp [gamma₀]; linarith, heps1_pos, by linarith, by linarith,
        by dsimp [gamma₁]; norm_num, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have h1 : (q₁ / 2) * (2 / (q₂ - 2)) - (1 + gamma₀) = 2 * q₁ / (q₂ * (q₂ - 2)) := by
          dsimp [gamma₀]
          field_simp [hq2_pos.ne', hden2.ne']
          ring
        have h2 : eps₀ * (q₂ / (q₂ - 2)) ≤ q₁ / (q₂ * (q₂ - 2)) := by
          calc
            eps₀ * (q₂ / (q₂ - 2)) ≤ (q₁ / q₂ ^ 2) * (q₂ / (q₂ - 2)) :=
                mul_le_mul_of_nonneg_right heps0_le_q (div_nonneg hq2_pos.le hden2.le)
            _ = q₁ / (q₂ * (q₂ - 2)) := by field_simp [hq2_pos.ne', hden2.ne']
        have h3 : q₁ / (q₂ * (q₂ - 2)) < 2 * q₁ / (q₂ * (q₂ - 2)) :=
          div_lt_div_of_pos_right (by linarith) (mul_pos hq2_pos hden2)
        linarith
      · have h1 : (q₂ / 2) * ((2 + 2 * (1 + gamma₀)) / (q₁ - 2)) - (1 + gamma₁) =
            (q₂ + 2) / (q₁ - 2) := by
          dsimp [gamma₀, gamma₁]
          field_simp [hq2_pos.ne', hden1.ne']
          ring
        have hratio_le : q₁ / q₂ ≤ q₁ := div_le_self hq1_pos.le (by linarith)
        have hnum_le : 2 * (1 + gamma₀) + q₁ ≤ 3 * q₁ := by
          dsimp [gamma₀]; linarith
        have hnum_nn : 0 ≤ 2 * (1 + gamma₀) + q₁ := by dsimp [gamma₀]; linarith
        have h2 : eps₁ * ((2 * (1 + gamma₀) + q₁) / (q₁ - 2)) ≤ (3 / 4 * q₂) / (q₁ - 2) := by
          calc
            eps₁ * ((2 * (1 + gamma₀) + q₁) / (q₁ - 2))
              ≤ (q₂ / (4 * q₁)) * ((3 * q₁) / (q₁ - 2)) :=
                  mul_le_mul heps1_le_q (div_le_div_of_nonneg_right hnum_le hden1.le)
                    (div_nonneg hnum_nn hden1.le) (by positivity)
            _ = (3 / 4 * q₂) / (q₁ - 2) := by field_simp [hq1_pos.ne', hden1.ne']
        have h3 : (3 / 4 * q₂) / (q₁ - 2) < (q₂ + 2) / (q₁ - 2) :=
          div_lt_div_of_pos_right (by linarith) hden1
        linarith
    · push Not at hq2_gt
      have hq1_pos : 0 < q₁ := by linarith
      let gamma₀ : ℝ := q₁
      let eps₀ : ℝ := 1 / 2
      let gamma₁ : ℝ := 0
      let eps₁ : ℝ := min (1 / 2) (1 / (2 * q₁))
      have heps1_pos : 0 < eps₁ := lt_min (by norm_num) (by positivity)
      have heps1_le_half : eps₁ ≤ 1 / 2 := min_le_left _ _
      have heps1_le_q : eps₁ ≤ 1 / (2 * q₁) := min_le_right _ _
      refine ⟨eps₀, gamma₀, eps₁, gamma₁, by norm_num, by norm_num, by dsimp [eps₀]; linarith,
        by dsimp [gamma₀]; linarith, heps1_pos, by linarith, by linarith,
        by dsimp [gamma₁]; norm_num, fun h ↦ absurd h (not_lt.mpr hq2_gt), fun hq1_gt ↦ ?_⟩
      have hden1 : 0 < q₁ - 2 := sub_pos.mpr hq1_gt
      have h1 : (q₂ / 2) * ((2 + 2 * (1 + gamma₀)) / (q₁ - 2)) - (1 + gamma₁) =
          (q₂ * (2 + q₁) - (q₁ - 2)) / (q₁ - 2) := by
        dsimp [gamma₀, gamma₁]
        field_simp [hden1.ne']
        ring
      have hnum_le : 2 * (1 + gamma₀) + q₁ ≤ 4 * q₁ := by dsimp [gamma₀]; linarith
      have hnum_nn : 0 ≤ 2 * (1 + gamma₀) + q₁ := by dsimp [gamma₀]; linarith
      have h2 : eps₁ * ((2 * (1 + gamma₀) + q₁) / (q₁ - 2)) ≤ 2 / (q₁ - 2) := by
        calc
          eps₁ * ((2 * (1 + gamma₀) + q₁) / (q₁ - 2))
            ≤ (1 / (2 * q₁)) * ((4 * q₁) / (q₁ - 2)) :=
                mul_le_mul heps1_le_q (div_le_div_of_nonneg_right hnum_le hden1.le)
                  (div_nonneg hnum_nn hden1.le) (by positivity)
          _ = 2 / (q₁ - 2) := by field_simp [hq1_pos.ne', hden1.ne']; ring
      have h3 : 2 / (q₁ - 2) < (q₂ * (2 + q₁) - (q₁ - 2)) / (q₁ - 2) :=
        div_lt_div_of_pos_right (by nlinarith) hden1
      linarith

private lemma two_component_pointwise_young
    {fi fj : ℝ → ℝ} (hfj0 : ∀ t, 0 ≤ fj t)
    {qi gamma_i eps_i tau c4_i C_low_i C_j1 C6 ε_Y : ℝ}
    (heps_lo : 0 < eps_i) (heps_hi_q : eps_i < qi / 2)
    (hgamma_lo : -(1 / 2 : ℝ) < gamma_i)
    (hC_low_i : 0 < C_low_i) (hC_j1 : 0 < C_j1)
    (hε_Y : 0 < ε_Y) {k : ℕ} (hk1 : 1 ≤ k)
    (hkhat_le : (1 + (qi / 2 + gamma_i)) / ((qi / 2 + gamma_i) - (gamma_i + eps_i)) ≤ (k : ℝ) - 1)
    (hasym_inv : ∀ t_i : ℝ,
      gammaWeight |t_i| ^ (1 + (qi / 2 + gamma_i)) ≤
        c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i)) + C_low_i)
    (hfpp_bound : ∀ t_j : ℝ,
      deriv (deriv fj) t_j ≤ C_j1 * (1 + fj t_j) * gammaWeight |t_j| ^ (-1 : ℝ))
    (hmix6 : ∀ t_j : ℝ,
      let khat_i := (1 + (qi / 2 + gamma_i)) / ((qi / 2 + gamma_i) - (gamma_i + eps_i))
      (1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ (((0 : ℝ) - 1) * khat_i) ≤
        C6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)))
    {t_i t_j η_x : ℝ} (hη0 : 0 ≤ η_x) (hη1 : η_x ≤ 1) :
    let β_i := gamma_i + eps_i
    let ω_i := qi / 2 + gamma_i
    let κ_i := (1 + ω_i) / (1 + β_i)
    let khat_i := (1 + ω_i) / (ω_i - β_i)
    let C_tot6 := (ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i) * C6
    deriv (deriv fj) t_j * gammaWeight |t_i| ^ (1 + β_i) * η_x ^ (2 * k - 2) ≤
      ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
      ε_Y * C_low_i +
      C_tot6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)) := by
  intro β_i ω_i κ_i khat_i C_tot6
  have hbeta1_pos : 0 < 1 + β_i := by dsimp [β_i]; linarith
  have hdiff_gt : 0 < ω_i - β_i := by dsimp [ω_i, β_i]; linarith
  have hκ_gt1 : 1 < κ_i := (one_lt_div hbeta1_pos).mpr (by linarith)
  have hκ_pos : 0 < κ_i := zero_lt_one.trans hκ_gt1
  have hkhat_gt1 : 1 < khat_i := (one_lt_div hdiff_gt).mpr (by linarith)
  have hkhat_pos : 0 < khat_i := zero_lt_one.trans hkhat_gt1
  have hκ_ratio : κ_i / (κ_i - 1) = khat_i := by
    dsimp [κ_i, khat_i]; field_simp [hbeta1_pos.ne', hdiff_gt.ne']; ring
  have hη_rpow : η_x ^ (2 * k - 2) =
      (η_x ^ (2 * k)) ^ (1 / κ_i) * η_x ^ ((2 : ℝ) * ((k : ℝ) - khat_i) / khat_i) := by
    have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - khat_i) / khat_i := by
      have : 0 ≤ (k : ℝ) - khat_i := by linarith
      positivity
    rw [← Real.rpow_natCast η_x (2 * k - 2), ← Real.rpow_natCast η_x (2 * k),
      ← Real.rpow_mul hη0, ← Real.rpow_add_of_nonneg hη0
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one hκ_pos.le)) hpos_exp]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hinv_sum : 1 / κ_i + 1 / khat_i = 1 := by
      rw [← hκ_ratio]; field_simp [hκ_pos.ne', (sub_pos.mpr hκ_gt1).ne']; ring
    have h2k_eq : (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i) =
        (2 : ℝ) * (k : ℝ) := by
      calc
        (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i)
          = (2 : ℝ) * (k : ℝ) * (1 / κ_i + 1 / khat_i) := by ring
        _ = (2 : ℝ) * (k : ℝ) := by rw [hinv_sum, mul_one]
    calc
      (2 : ℝ) * (k : ℝ) - 2
        = ((2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i)) - 2 := by rw [h2k_eq]
      _ = (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * ((k : ℝ) - khat_i) / khat_i := by
            field_simp [hkhat_pos.ne']; ring
  have hη_rem_le1 : η_x ^ ((2 : ℝ) * ((k : ℝ) - khat_i) / khat_i) ≤ 1 := by
    have : 0 ≤ (k : ℝ) - khat_i := by linarith
    exact Real.rpow_le_one hη0 hη1 (by positivity)
  let A : ℝ := gammaWeight |t_i| ^ (1 + ω_i) * η_x ^ (2 * k)
  let B : ℝ := C_j1 * (1 + fj t_j) * gammaWeight |t_j| ^ (-1 : ℝ)
  have hA_nn : 0 ≤ A := mul_nonneg (gammaWeight_rpow_pos _ _).le (pow_nonneg hη0 _)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC_j1.le (by linarith [hfj0 t_j])) (gammaWeight_rpow_pos _ _).le
  have hA_rpow : gammaWeight |t_i| ^ (1 + β_i) * η_x ^ (2 * k - 2) ≤ A ^ (1 / κ_i) := by
    have hgam_eq : (gammaWeight |t_i| ^ (1 + ω_i)) ^ (1 / κ_i) = gammaWeight |t_i| ^ (1 + β_i) := by
      have h1ω : 0 < 1 + ω_i := by dsimp [ω_i]; linarith
      rw [← Real.rpow_mul (gammaWeight_pos |t_i|).le]
      congr 1; dsimp [κ_i]; field_simp [h1ω.ne', hbeta1_pos.ne']
    dsimp [A]
    rw [Real.mul_rpow (gammaWeight_rpow_pos _ _).le (pow_nonneg hη0 _), hgam_eq, hη_rpow,
      ← mul_assoc]
    exact mul_le_of_le_one_right
      (mul_nonneg (gammaWeight_rpow_pos _ _).le (Real.rpow_nonneg (pow_nonneg hη0 _) _)) hη_rem_le1
  have hyoung := weighted_young_rpow hκ_gt1 hA_nn hB_nn hε_Y
  have hB_rpow : ε_Y ^ (-(1 / (κ_i - 1))) * B ^ (κ_i / (κ_i - 1)) ≤
      C_tot6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)) := by
    rw [hκ_ratio]
    dsimp [B, C_tot6]
    have hC_split : (C_j1 * (1 + fj t_j) * gammaWeight |t_j| ^ (-1 : ℝ)) ^ khat_i =
        C_j1 ^ khat_i * ((1 + fj t_j) ^ khat_i *
          gammaWeight |t_j| ^ (((0 : ℝ) - 1) * khat_i)) := by
      rw [Real.mul_rpow (mul_nonneg hC_j1.le (by linarith [hfj0 t_j]))
          (gammaWeight_rpow_pos _ _).le,
        Real.mul_rpow hC_j1.le (by linarith [hfj0 t_j]),
        ← Real.rpow_mul (gammaWeight_pos |t_j|).le, mul_assoc, zero_sub]
    calc
      ε_Y ^ (-(1 / (κ_i - 1))) * (C_j1 * (1 + fj t_j) * gammaWeight |t_j| ^ (-1 : ℝ)) ^ khat_i
        = (ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i) *
            ((1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ (((0 : ℝ) - 1) * khat_i)) := by
            rw [hC_split]; ring
      _ ≤ (ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i) *
            (C6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2))) :=
          mul_le_mul_of_nonneg_left (hmix6 t_j) (by positivity)
      _ = ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i * C6 *
            ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)) := by ring
  have hA_η : ε_Y * A ≤
      ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
        ε_Y * C_low_i := by
    dsimp [A]
    calc
      ε_Y * (gammaWeight |t_i| ^ (1 + ω_i) * η_x ^ (2 * k))
        ≤ ε_Y * ((c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i)) + C_low_i) *
            η_x ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hasym_inv t_i) (pow_nonneg hη0 _)) hε_Y.le
      _ = ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
            ε_Y * C_low_i * η_x ^ (2 * k) := by ring
      _ ≤ ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
            ε_Y * C_low_i * 1 :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left (pow_le_one₀ hη0 hη1) (by positivity)) _
      _ = ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
            ε_Y * C_low_i := by ring
  calc
    deriv (deriv fj) t_j * gammaWeight |t_i| ^ (1 + β_i) * η_x ^ (2 * k - 2)
      ≤ B * gammaWeight |t_i| ^ (1 + β_i) * η_x ^ (2 * k - 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hfpp_bound t_j) (gammaWeight_rpow_pos _ _).le)
            (pow_nonneg hη0 _)
    _ = B * (gammaWeight |t_i| ^ (1 + β_i) * η_x ^ (2 * k - 2)) := by ring
    _ ≤ B * A ^ (1 / κ_i) := mul_le_mul_of_nonneg_left hA_rpow hB_nn
    _ = A ^ (1 / κ_i) * B := mul_comm _ _
    _ ≤ ε_Y * A + ε_Y ^ (-(1 / (κ_i - 1))) * B ^ (κ_i / (κ_i - 1)) := hyoung
    _ ≤ (ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
          ε_Y * C_low_i) +
          C_tot6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)) :=
        add_le_add hA_η hB_rpow
    _ = ε_Y * c4_i⁻¹ * (fi t_i * gammaWeight |t_i| ^ (1 + gamma_i) * η_x ^ (2 * k)) +
          ε_Y * C_low_i +
          C_tot6 * ((1 + fj t_j) * gammaWeight |t_j| ^ (tau / 2)) := by ring

/-- Uniform single-step higher-integrability estimate for one component `i : Fin 2` in terms of a
uniform weighted integral bound `B_j` on the other component `j ≠ i` with exponent `tau / 2`. -/
private lemma two_component_single_step_apriori
    {f : Fin 2 → ℝ → ℝ} {q : Fin 2 → ℝ}
    (hf : ∀ m : Fin 2, IsRegularGrowthComponent (f m) 0 0 (q m) (q m))
    {D W : Opens (EuclideanSpace ℝ (Fin 2))}
    (hWD : closure (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D)
    (hWfin : volume (W : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
    (i j : Fin 2) (hji : j ≠ i)
    (η : 𝓓(W, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ cη / r)
    {eps_i gamma_i tau : ℝ}
    (heps_lo : 0 < eps_i) (heps_hi : eps_i < 1) (heps_hi_q : eps_i < q i / 2)
    (hgamma_lo : -(1 / 2 : ℝ) < gamma_i) (htau : 0 ≤ tau)
    (hiter1 : 2 < q j →
      1 + gamma_i <
        (q i / 2) * ((2 + tau) / (q j - 2)) - eps_i * ((tau + q j) / (q j - 2)))
    {M0 B_j : ℝ} (hM0 : 0 ≤ M0) (hB_j : 0 ≤ B_j) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume D 1},
        IsRegularSobolevFun D u →
        IsLocalMinimizer f D u →
        (∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| ≤ M0) →
        (∫ x in (W : Set (EuclideanSpace ℝ (Fin 2))),
          (1 + f j (W1p.gradient u x j)) *
            gammaWeight |W1p.gradient u x j| ^ (tau / 2)) ≤ B_j →
        (∫ x in (W : Set (EuclideanSpace ℝ (Fin 2))),
          f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) *
            (η x) ^ (2 * k)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Ws : Set E := W
  have hW_sub_D : W ≤ D := subset_closure.trans hWD
  have hfi_spec := (isRegularGrowthComponent_def (f i) 0 0 (q i) (q i)).mp (hf i)
  obtain ⟨hfi0, hfic2, _, _, _, _, hqi_gt1, _, _, _, _, _, ⟨c4_i, hc4_i, _, _, T3_i, _, hasym_i⟩⟩ :=
    hfi_spec
  have hfj_spec := (isRegularGrowthComponent_def (f j) 0 0 (q j) (q j)).mp (hf j)
  obtain ⟨hfj0, hfjc2, hfjpos, _, _, _, _, _, _, _, _,
    ⟨c1_j, hc1_j, _, _, _, _, ⟨T1_j, _, hstr_j⟩⟩, _⟩ := hfj_spec
  let β_i : ℝ := gamma_i + eps_i
  have hbeta : -(1 / 2 : ℝ) < β_i := by dsimp [β_i]; linarith
  obtain ⟨k_42, hk_42⟩ := off_diagonal_hessian_bound (delta := 0) (theta := 0)
    (qPos := q) (qNeg := q) hf hWD hWfin i η hη0 hη1 hcη hr hgradη
    (by simpa using heps_lo) (by simpa using heps_hi) hbeta hM0
  let ω_i : ℝ := q i / 2 + gamma_i
  let κ_i : ℝ := (1 + ω_i) / (1 + β_i)
  let khat_i : ℝ := (1 + ω_i) / (ω_i - β_i)
  let C_low_i : ℝ := gammaWeight T3_i ^ (1 + ω_i)
  have hC_low_i_pos : 0 < C_low_i := gammaWeight_rpow_pos _ _
  have h_asym_i_inv : ∀ t_i : ℝ,
      gammaWeight |t_i| ^ (1 + ω_i) ≤
        c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) + C_low_i := fun t_i ↦ by
    by_cases ht : T3_i ≤ |t_i|
    · obtain ⟨h_lo, _⟩ := hasym_i t_i ht
      have hasym_eq : gammaAsymPow (q i) (q i) t_i = gammaWeight |t_i| ^ (q i / 2) := by
        rw [gammaAsymPow_def]; split_ifs <;> rfl
      rw [hasym_eq] at h_lo
      have hgam_le : gammaWeight |t_i| ^ (q i / 2) ≤ c4_i⁻¹ * f i t_i := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc4_i]; linarith
      have hmain : gammaWeight |t_i| ^ (1 + ω_i) ≤
          c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) := by
        calc
          gammaWeight |t_i| ^ (1 + ω_i)
            = gammaWeight |t_i| ^ (q i / 2) * gammaWeight |t_i| ^ (1 + gamma_i) := by
                rw [← Real.rpow_add (gammaWeight_pos |t_i|)]; dsimp [ω_i]; congr 1; ring
          _ ≤ (c4_i⁻¹ * f i t_i) * gammaWeight |t_i| ^ (1 + gamma_i) :=
              mul_le_mul_of_nonneg_right hgam_le (gammaWeight_rpow_pos _ _).le
          _ = c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) := by ring
      exact hmain.trans (le_add_of_nonneg_right hC_low_i_pos.le)
    · push Not at ht
      have hgam_le_T : gammaWeight |t_i| ≤ gammaWeight T3_i := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hsq : |t_i| ^ 2 ≤ T3_i ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
        rw [sq_abs] at hsq; linarith
      have h1 : gammaWeight |t_i| ^ (1 + ω_i) ≤ C_low_i :=
        Real.rpow_le_rpow (gammaWeight_pos _).le hgam_le_T (by dsimp [ω_i]; linarith)
      exact h1.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hc4_i.le)
        (mul_nonneg (hfi0 t_i) (gammaWeight_rpow_pos _ _).le)))
  let k : ℕ := max (max k_42 1) (Nat.ceil khat_i + 1)
  have hk_ge_42 : k_42 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk_ge1 : 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hkhat_le_km1 : khat_i ≤ (k : ℝ) - 1 := by
    have hk_gt : Nat.ceil khat_i < k := Nat.lt_of_succ_le (le_max_right _ _)
    have : Nat.ceil khat_i ≤ k - 1 := Nat.le_sub_one_of_lt hk_gt
    have hcast := Nat.cast_le (α := ℝ).mpr this
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    exact (Nat.le_ceil khat_i).trans hcast
  obtain ⟨C_42, hC_42, h42_all⟩ := hk_42 k hk_ge_42
  -- Global bound `f''_j(t_j) ≤ C_j1 * (1 + f_j(t_j)) * Γ(|t_j|)^(-1)`.
  have hfjc2_cont : Continuous (deriv (deriv (f j))) :=
    (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfjc2).2.2).continuous_deriv le_rfl
  let φ_j1 : ℝ → ℝ := fun t ↦ deriv (deriv (f j)) t * gammaWeight |t|
  have hφ_j1_cont : Continuous φ_j1 :=
    hfjc2_cont.mul ((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs)
  obtain ⟨Mj1, hMj1⟩ := (isCompact_Icc (a := -T1_j) (b := T1_j)).exists_bound_of_continuousOn
    hφ_j1_cont.continuousOn
  let C_j1 : ℝ := max (max c1_j⁻¹ Mj1) 1
  have hC_j1_pos : 0 < C_j1 := zero_lt_one.trans_le (le_max_right _ _)
  have hfpp_j_bound : ∀ t_j : ℝ,
      deriv (deriv (f j)) t_j ≤ C_j1 * (1 + f j t_j) * gammaWeight |t_j| ^ (-1 : ℝ) := fun t_j ↦ by
    have hgam_inv : gammaWeight |t_j| * gammaWeight |t_j| ^ (-1 : ℝ) = 1 := by
      conv_lhs => arg 1; rw [← Real.rpow_one (gammaWeight |t_j|)]
      rw [← Real.rpow_add (gammaWeight_pos |t_j|), add_neg_cancel, Real.rpow_zero]
    by_cases ht : T1_j ≤ |t_j|
    · obtain ⟨h_lo, _, _⟩ := hstr_j t_j ht
      rw [sub_zero, Real.rpow_one] at h_lo
      have h1 : φ_j1 t_j ≤ c1_j⁻¹ * f j t_j := by
        dsimp [φ_j1]; rw [← div_eq_inv_mul, le_div_iff₀ hc1_j]; linarith
      calc
        deriv (deriv (f j)) t_j = φ_j1 t_j * gammaWeight |t_j| ^ (-1 : ℝ) := by
            dsimp [φ_j1]; rw [mul_assoc, hgam_inv, mul_one]
        _ ≤ (c1_j⁻¹ * f j t_j) * gammaWeight |t_j| ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (gammaWeight_rpow_pos _ _).le
        _ ≤ (C_j1 * (1 + f j t_j)) * gammaWeight |t_j| ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
                (by linarith) (hfj0 t_j) hC_j1_pos.le) (gammaWeight_rpow_pos _ _).le
    · push Not at ht
      have h1 : φ_j1 t_j ≤ Mj1 := by
        have := hMj1 t_j (abs_le.mp ht.le)
        rwa [Real.norm_of_nonneg (mul_nonneg (hfjpos t_j).le (gammaWeight_pos _).le)] at this
      calc
        deriv (deriv (f j)) t_j = φ_j1 t_j * gammaWeight |t_j| ^ (-1 : ℝ) := by
            dsimp [φ_j1]; rw [mul_assoc, hgam_inv, mul_one]
        _ ≤ (Mj1 * 1) * gammaWeight |t_j| ^ (-1 : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right h1 (gammaWeight_rpow_pos _ _).le
        _ ≤ (C_j1 * (1 + f j t_j)) * gammaWeight |t_j| ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
                (by linarith [hfj0 t_j]) zero_le_one hC_j1_pos.le) (gammaWeight_rpow_pos _ _).le
  -- Mixed-term bound via Proposition 5.1 (`iteration_exponent_inequality`) +
  -- `mixed_term_pointwise_bound`.
  have hprop51 : ∀ q_i ∈ ({q i, q i} : Set ℝ), ∀ q_j ∈ ({q j, q j} : Set ℝ),
      let beta_i := gamma_i + eps_i
      let omega_i := q_i / 2 + gamma_i
      let vartheta_j := 1 - (0 : ℝ)
      q_j * ((1 + beta_i) / (omega_i - beta_i)) <
        2 * vartheta_j * ((1 + q_i / 2 + gamma_i) / (omega_i - beta_i)) + tau * vartheta_j := by
    intro q_i hqi_mem q_j hqj_mem
    have hqi_eq : q_i = q i := by simpa using hqi_mem
    have hqj_eq : q_j = q j := by simpa using hqj_mem
    refine (iteration_exponent_inequality (delta_j := 0) (theta_i := 0)
      (qPos_i := q i) (qNeg_i := q i) (qPos_j := q j) (qNeg_j := q j)
      zero_lt_one le_rfl htau heps_lo (by simp [heps_hi_q]) (by linarith) ?_
      (by simp [hqi_eq]) (by simp [hqj_eq])).2
    intro hreg
    simp only [sub_zero, div_one, mul_one, qLower_eq_min, qUpper_eq_max, min_self,
      max_self] at hreg ⊢
    exact hiter1 (by linarith)
  obtain ⟨C6, hC6_pos, hmix6⟩ :=
    mixed_term_pointwise_bound (hf j) htau (by simp [heps_hi_q]) hbeta hprop51
  let ε_Y : ℝ := 1 / (2 * C_42 * (c4_i⁻¹ + 1))
  have hε_Y_pos : 0 < ε_Y := by positivity
  let C_tot6 : ℝ := (ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i) * C6
  have hC_tot6_pos : 0 < C_tot6 := by positivity
  let C_j : ℝ := ε_Y * C_low_i * volume.real Ws + C_tot6 * B_j + 1
  have hCj_pos : 0 < C_j := by
    have h1 : 0 ≤ ε_Y * C_low_i * volume.real Ws :=
      mul_nonneg (mul_nonneg hε_Y_pos.le hC_low_i_pos.le) ENNReal.toReal_nonneg
    have h2 : 0 ≤ C_tot6 * B_j := mul_nonneg hC_tot6_pos.le hB_j
    dsimp [C_j]
    linarith only [h1, h2]
  let C : ℝ := 2 * (C_42 * (1 + C_j))
  have hC_pos : 0 < C := mul_pos zero_lt_two (mul_pos hC_42 (by linarith only [hCj_pos]))
  have habs_coeff : C_42 * (ε_Y * c4_i⁻¹) ≤ 1 / 2 := by
    have h1 : C_42 * (ε_Y * c4_i⁻¹) ≤ C_42 * (ε_Y * (c4_i⁻¹ + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε_Y_pos.le) hC_42.le
    have h2 : C_42 * (ε_Y * (c4_i⁻¹ + 1)) = 1 / 2 := by
      dsimp [ε_Y]
      have hpos : 0 < 2 * C_42 * (c4_i⁻¹ + 1) := by positivity
      field_simp [hpos.ne']
    linarith
  refine ⟨k, hk_ge1, C, hC_pos, fun {u} hreg hmin hu_linf hu_Bj ↦ ?_⟩
  obtain ⟨_, ⟨u22, hu22⟩⟩ := ((isRegularSobolevFun_def D u).mp hreg).2 W hWD
  obtain ⟨di, hdi⟩ := exists_weakLineDeriv_sobolev_of_w22 hWfin u22 i
  have herase : (Finset.univ : Finset (Fin 2)).erase i = {j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji | decide
  have h42 := h42_all hreg hmin hu_linf hu22 hdi
  rw [herase, Finset.sum_singleton] at h42
  -- Pointwise Young bound for the off-diagonal integrand.
  have hmix6' : ∀ t_j : ℝ,
      let khat_i := (1 + (q i / 2 + gamma_i)) / ((q i / 2 + gamma_i) - (gamma_i + eps_i))
      (1 + f j t_j) ^ khat_i * gammaWeight |t_j| ^ (((0 : ℝ) - 1) * khat_i) ≤
        C6 * ((1 + f j t_j) * gammaWeight |t_j| ^ (tau / 2)) := fun t_j ↦ by
    have h6 := hmix6 0 t_j
    simp only [ite_self, sub_zero, one_mul] at h6
    simpa only [zero_sub] using h6
  have hpt_j : ∀ x,
      deriv (deriv (f j)) (W1p.gradient u x j) *
        gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2) ≤
      ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
      ε_Y * C_low_i +
      C_tot6 * ((1 + f j (W1p.gradient u x j)) *
        gammaWeight |W1p.gradient u x j| ^ (tau / 2)) := fun x ↦
    two_component_pointwise_young hfj0 heps_lo heps_hi_q hgamma_lo hC_low_i_pos
      hC_j1_pos hε_Y_pos hk_ge1 hkhat_le_km1 h_asym_i_inv hfpp_j_bound hmix6'
      (hη0 x) (hη1 x)
  -- Integrability of LHS and RHS on `Ws`.
  obtain ⟨Mu, _, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hWD
  obtain ⟨Mfppj, hMfppj⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hfjc2_cont.continuousOn
  let Mfppj0 : ℝ := max Mfppj 0
  have hint_lhs_j : IntegrableOn
      (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
        gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) Ws volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2))
        (volume.restrict Ws) := by
      have h1 := hfjc2_cont.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply_tc j).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hW_sub_D le_rfl)).aemeasurable)
      have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + β_i))
          (volume.restrict Ws) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply_tc i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hW_sub_D le_rfl)).aemeasurable)
      exact (h1.mul h2).mul (η.contDiff.pow (2 * k - 2)).continuous.aestronglyMeasurable
    refine (integrableOn_const (C := Mfppj0 * gammaWeight Mu ^ max (1 + β_i) 0)
      (hs := hWfin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_tc (W1p.gradient u x) i).trans hux
    have hj_mem : W1p.gradient u x j ∈ Icc (-Mu) Mu :=
      abs_le.mp ((abs_le_norm_piLp_tc (W1p.gradient u x) j).trans hux)
    have hfppj_le : deriv (deriv (f j)) (W1p.gradient u x j) ≤ Mfppj0 :=
      (Real.norm_of_nonneg (hfjpos _).le).symm.trans_le
        ((hMfppj _ hj_mem).trans (le_max_left Mfppj 0))
    have hgam_le : gammaWeight |W1p.gradient u x i| ^ (1 + β_i) ≤
        gammaWeight Mu ^ max (1 + β_i) 0 := by
      have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left (1 + β_i) 0) |W1p.gradient u x i|
      have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hsq : |W1p.gradient u x i| ^ 2 ≤ Mu ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi_abs 2
        rw [sq_abs] at hsq
        linarith only [hsq]
      exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right _ _))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfjpos _).le
      (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))]
    refine (mul_le_of_le_one_right (mul_nonneg (hfjpos _).le (gammaWeight_rpow_pos _ _).le)
      (pow_le_one₀ (hη0 x) (hη1 x))).trans ?_
    exact mul_le_mul hfppj_le hgam_le (gammaWeight_rpow_pos _ _).le (le_max_right Mfppj 0)
  have hint_Li : IntegrableOn
      (fun x ↦ f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) Ws volume :=
    integrableOn_weighted_grad_cutoff hfi0 hfic2.continuous hWD hWfin hreg i (1 + gamma_i)
      (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k)
  have hint_j_rhs : IntegrableOn
      (fun x ↦ (1 + f j (W1p.gradient u x j)) *
        gammaWeight |W1p.gradient u x j| ^ (tau / 2)) Ws volume := by
    simpa only [one_pow, mul_one] using
      integrableOn_weighted_grad_cutoff (fi := fun t ↦ 1 + f j t) (fun t ↦ by linarith [hfj0 t])
        (continuous_const.add hfjc2.continuous) hWD hWfin hreg j (tau / 2) (fun _ ↦ 1)
        continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
  have hc_low : IntegrableOn (fun _ : E ↦ ε_Y * C_low_i) Ws volume :=
    integrableOn_const (hs := hWfin.ne) (hC := eNorm_ne_top)
  have hint_ab : IntegrableOn
      (fun x ↦ ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
        ε_Y * C_low_i) Ws volume :=
    (hint_Li.const_mul (ε_Y * c4_i⁻¹)).add hc_low
  have hint_mono := integral_mono hint_lhs_j
    (hint_ab.add (hint_j_rhs.const_mul C_tot6)) hpt_j
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hint_ab (hint_j_rhs.const_mul C_tot6),
    integral_add (hint_Li.const_mul (ε_Y * c4_i⁻¹)) hc_low,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real Ws),
    integral_const_mul, integral_const_mul] at hint_mono
  let L_i : ℝ := ∫ x in Ws, f i (W1p.gradient u x i) *
    gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)
  have hL_i_nn : 0 ≤ L_i := integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
  have hoff_le : (∫ x in Ws, deriv (deriv (f j)) (W1p.gradient u x j) *
        gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) ≤
      ε_Y * c4_i⁻¹ * L_i + C_j := by
    have hmul_Bj := mul_le_mul_of_nonneg_left hu_Bj hC_tot6_pos.le
    dsimp [C_j, L_i]
    linarith only [hint_mono, hmul_Bj]
  have hstep : L_i ≤ C_42 * (1 + C_j) + (C_42 * (ε_Y * c4_i⁻¹)) * L_i := by
    calc
      L_i ≤ C_42 * (1 + ∫ x in Ws, deriv (deriv (f j)) (W1p.gradient u x j) *
            gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) := h42
      _ ≤ C_42 * (1 + (ε_Y * c4_i⁻¹ * L_i + C_j)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hoff_le 1) hC_42.le
      _ = C_42 * (1 + C_j) + (C_42 * (ε_Y * c4_i⁻¹)) * L_i := by ring
  have hmul_L := mul_le_mul_of_nonneg_right habs_coeff hL_i_nn
  have hC_le : 2 * (C_42 * (1 + C_j)) ≤ C := le_rfl
  change L_i ≤ C
  linarith only [hstep, hmul_L, hC_le]

/-- **Uniform a priori higher integrability for 2-component splitting without any exponent gap
condition (`Remarks 1.1, 5.2, 5.3`).**
For $n = 2$ symmetric growth components $f_0, f_1$ satisfying `IsRegularGrowthComponent` with
$\delta = \theta = 0$ and arbitrary exponents $1 < q_2 \le q_1$ (with **no** upper bound on $q_1$),
every regular local minimizer $u$ with $\|u\|_{L^\infty(D)} \le M_0$ and $J[u, D] \le E_0$
satisfies the uniform higher-integrability estimate on $V \Subset D$. -/
theorem higher_integrability_two_component_apriori
    {f : Fin 2 → ℝ → ℝ} {q₁ q₂ : ℝ} (hq₂ : 1 < q₂) (hle : q₂ ≤ q₁)
    (hf0 : IsRegularGrowthComponent (f 0) 0 0 q₁ q₁)
    (hf1 : IsRegularGrowthComponent (f 1) 0 0 q₂ q₂)
    {D V : Opens (EuclideanSpace ℝ (Fin 2))}
    (hVcpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))))
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ cη / r)
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume D 1},
        IsRegularSobolevFun D u →
        IsLocalMinimizer f D u →
        (∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| ≤ M0) →
        splittingEnergy f D u ≤ E0 →
        ∀ i : Fin 2,
          (∫ x in (V : Set (EuclideanSpace ℝ (Fin 2))),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
              (η x) ^ (2 * k)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Vs : Set E := V
  let q : Fin 2 → ℝ := ![q₁, q₂]
  have hf : ∀ m : Fin 2, IsRegularGrowthComponent (f m) 0 0 (q m) (q m) := fun m ↦ by
    fin_cases m
    · simpa [q] using hf0
    · simpa [q] using hf1
  obtain ⟨_, _, eps₀, gamma₀, eps₁, gamma₁, heps0_lo, heps0_hi, heps0_q, hgamma0_lo,
    heps1_lo, heps1_hi, heps1_q, hgamma1_lo, hiter0, hiter1⟩ :=
    two_component_no_gap_remark hq₂ hle
  -- Step 1: Enlarge `V Subset W₁ Subset D` with smooth cutoff `η₁ ≡ 1` on `V`, and bound
  -- component `0` on `W₁` with `τ = 0` using `splittingEnergy f D u ≤ E0`.
  obtain ⟨W₁, η₁, M₁, hW₁_cpt, hW₁_sub_D, hM₁_pos, hη₁0, hη₁1, hη₁_grad, hη₁_one⟩ :=
    exists_enlarged_opens_with_cutoff hVcpt hVD
  have hW₁_fin : volume (W₁ : Set E) < ⊤ :=
    (measure_mono subset_closure).trans_lt hW₁_cpt.measure_lt_top
  have hV_sub_W₁ : (V : Set E) ⊆ (W₁ : Set E) := fun x hx ↦ by
    have hsupp : x ∈ Function.support (η₁ : E → ℝ) := by
      rw [Function.mem_support, hη₁_one x hx]
      exact one_ne_zero
    exact η₁.tsupport_subset (subset_tsupport _ hsupp)
  have hV_fin : volume Vs < ⊤ := (measure_mono subset_closure).trans_lt hVcpt.measure_lt_top
  let B₁ : ℝ := volume.real (W₁ : Set E) + E0
  have hB₁_nn : 0 ≤ B₁ := add_nonneg ENNReal.toReal_nonneg hE0
  obtain ⟨k₀, _, C₀, hC₀_pos, hstep0⟩ := two_component_single_step_apriori hf hW₁_sub_D hW₁_fin
    0 1 (by decide) η₁ hη₁0 hη₁1 hM₁_pos.le zero_lt_one hη₁_grad
    heps0_lo heps0_hi (by simpa [q] using heps0_q) hgamma0_lo le_rfl
    (by simpa [q] using hiter0) hM0 hB₁_nn
  -- Step 2: Deduce a uniform bound on `∫_V (1 + f_0(∂_0 u)) * Γ(|∂_0 u|)^(1 + gamma₀)` and apply
  -- the second step to component `1` on `V` with `τ = 2 * (1 + gamma₀)`.
  have hf0_spec := (isRegularGrowthComponent_def (f 0) 0 0 q₁ q₁).mp hf0
  obtain ⟨hf0_nn, hf0_c2, _, _, _, _, hq1_gt1, _, _, _, _, _,
    ⟨c4_0, hc4_0, _, _, T3_0, _, hasym_0⟩⟩ := hf0_spec
  let B₀ : ℝ := gammaWeight T3_0 ^ (1 + gamma₀) * volume.real Vs + (1 + c4_0⁻¹) * C₀
  have hB₀_nn : 0 ≤ B₀ := by
    have hvol_nn : 0 ≤ volume.real Vs := ENNReal.toReal_nonneg
    have hgam_nn := (gammaWeight_rpow_pos (1 + gamma₀) T3_0).le
    have hc4_nn : 0 ≤ c4_0⁻¹ := inv_nonneg.mpr hc4_0.le
    dsimp [B₀]
    positivity
  obtain ⟨k₁, hk₁_ge1, C₁, hC₁_pos, hstep1⟩ := two_component_single_step_apriori
    (tau := 2 * (1 + gamma₀)) hf hVD hV_fin
    1 0 (by decide) η hη0 hη1 hcη hr hgradη
    heps1_lo heps1_hi (by simpa [q] using heps1_q) hgamma1_lo (by linarith)
    (by simpa [q] using hiter1) hM0 hB₀_nn
  let γ : ℝ := min gamma₀ gamma₁
  have hγ_gt : -(1 / 2 : ℝ) < γ := lt_min hgamma0_lo hgamma1_lo
  let C : ℝ := max C₀ C₁
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨γ, hγ_gt, k₁, hk₁_ge1, C, hC_pos, fun {u} hreg hmin hu_linf hu_energy i ↦ ?_⟩
  -- Verify the energy bound for component `1` on `W₁`.
  have hW₁_sub_D_le : W₁ ≤ D := subset_closure.trans hW₁_sub_D
  have he_D : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x)) (D : Set E) volume :=
    (isInEnergyClass_def f D u).mp hmin.isInEnergyClass
  have he_W₁ : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x))
      (W₁ : Set E) volume := he_D.mono_set hW₁_sub_D_le
  have hint_f1_W₁ : IntegrableOn (fun x ↦ f 1 (W1p.gradient u x 1)) (W₁ : Set E) volume := by
    simpa only [Real.rpow_zero, one_pow, mul_one] using
      integrableOn_weighted_grad_cutoff (hf 1).nonneg (hf 1).contDiff.continuous
        hW₁_sub_D hW₁_fin hreg 1 0 (fun _ ↦ 1) continuous_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
  have hu_B₁ : (∫ x in (W₁ : Set E),
      (1 + f 1 (W1p.gradient u x 1)) * gammaWeight |W1p.gradient u x 1| ^ ((0 : ℝ) / 2)) ≤ B₁ := by
    have hc1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (W₁ : Set E) volume :=
      integrableOn_const (hs := hW₁_fin.ne) (hC := eNorm_ne_top)
    simp only [zero_div, Real.rpow_zero, mul_one]
    rw [integral_add hc1 hint_f1_W₁, setIntegral_const, smul_eq_mul, mul_one]
    have hf1_le : (∫ x in (W₁ : Set E), f 1 (W1p.gradient u x 1)) ≤ E0 := by
      calc
        (∫ x in (W₁ : Set E), f 1 (W1p.gradient u x 1))
          ≤ ∫ x in (W₁ : Set E), splittingIntegrand f (W1p.gradient u x) :=
              integral_mono hint_f1_W₁ he_W₁ fun x ↦ by
                rw [splittingIntegrand_def]
                exact Finset.single_le_sum (fun m _ ↦ (hf m).nonneg _) (Finset.mem_univ 1)
        _ ≤ ∫ x in (D : Set E), splittingIntegrand f (W1p.gradient u x) :=
              setIntegral_mono_set he_D
                (Eventually.of_forall fun x ↦
                  splittingIntegrand_nonneg (fun m ↦ (hf m).nonneg) _)
                (Eventually.of_forall fun x hx ↦ hW₁_sub_D_le hx)
        _ = splittingEnergy f D u := (splittingEnergy_def f D u).symm
        _ ≤ E0 := hu_energy
    dsimp [B₁]; linarith
  have h0_W₁ : (∫ x in (W₁ : Set E),
      f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) *
        (η₁ x) ^ (2 * k₀)) ≤ C₀ := hstep0 hreg hmin hu_linf hu_B₁
  have hint_0_W₁ : IntegrableOn
      (fun x ↦ f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) *
        (η₁ x) ^ (2 * k₀)) (W₁ : Set E) volume :=
    integrableOn_weighted_grad_cutoff hf0_nn hf0_c2.continuous hW₁_sub_D hW₁_fin hreg 0
      (1 + gamma₀) (η₁ : E → ℝ) η₁.contDiff.continuous hη₁0 hη₁1 (2 * k₀)
  have hint_0_V : IntegrableOn
      (fun x ↦ f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀))
      Vs volume := by
    simpa only [one_pow, mul_one] using
      integrableOn_weighted_grad_cutoff hf0_nn hf0_c2.continuous hVD hV_fin hreg 0
        (1 + gamma₀) (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
  have h0_V : (∫ x in Vs,
      f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀)) ≤ C₀ := by
    calc
      (∫ x in Vs, f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀))
        = ∫ x in Vs, f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) *
            (η₁ x) ^ (2 * k₀) := by
            refine setIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ ?_
            rw [hη₁_one x hx, one_pow, mul_one]
      _ ≤ ∫ x in (W₁ : Set E), f 0 (W1p.gradient u x 0) *
            gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) * (η₁ x) ^ (2 * k₀) :=
            setIntegral_mono_set hint_0_W₁
              (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg (hf0_nn _)
                (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη₁0 x) _))
              (Eventually.of_forall fun x hx ↦ hV_sub_W₁ hx)
      _ ≤ C₀ := h0_W₁
  fin_cases i
  · -- Component `0`: bounded directly by `h0_V ≤ C₀ ≤ C`.
    have hint_0_γ : IntegrableOn
        (fun x ↦ f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + γ) *
          (η x) ^ (2 * k₁)) Vs volume :=
      integrableOn_weighted_grad_cutoff hf0_nn hf0_c2.continuous hVD hV_fin hreg 0
        (1 + γ) (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k₁)
    have hpt0 : ∀ x, f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + γ) *
          (η x) ^ (2 * k₁) ≤
        f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) := fun x ↦ by
      refine (mul_le_of_le_one_right (mul_nonneg (hf0_nn _) (gammaWeight_rpow_pos _ _).le)
        (pow_le_one₀ (hη0 x) (hη1 x))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (gammaWeight_rpow_le_gammaWeight_rpow (by linarith [min_le_left gamma₀ gamma₁]) _)
          (hf0_nn _)
    exact ((integral_mono hint_0_γ hint_0_V hpt0).trans h0_V).trans (le_max_left _ _)
  · -- Component `1`: verify the `B₀` bound on `V`, apply `hstep1`, and drop `gamma₁` to `γ`.
    have hgam0_pt : ∀ t : ℝ, gammaWeight |t| ^ (1 + gamma₀) ≤
        gammaWeight T3_0 ^ (1 + gamma₀) + c4_0⁻¹ * (f 0 t * gammaWeight |t| ^ (1 + gamma₀)) := by
      intro t
      by_cases ht : T3_0 ≤ |t|
      · obtain ⟨h_lo, _⟩ := hasym_0 t ht
        have hasym_eq : gammaAsymPow q₁ q₁ t = gammaWeight |t| ^ (q₁ / 2) := by
          rw [gammaAsymPow_def]; split_ifs <;> rfl
        rw [hasym_eq] at h_lo
        have h1_le : (1 : ℝ) ≤ c4_0⁻¹ * f 0 t := by
          have hge1 : (1 : ℝ) ≤ gammaWeight |t| ^ (q₁ / 2) :=
            one_le_gammaWeight_rpow (by linarith) _
          have h2 : gammaWeight |t| ^ (q₁ / 2) ≤ c4_0⁻¹ * f 0 t := by
            rw [← div_eq_inv_mul, le_div_iff₀ hc4_0]; linarith
          exact hge1.trans h2
        have hmul : gammaWeight |t| ^ (1 + gamma₀) ≤
            c4_0⁻¹ * (f 0 t * gammaWeight |t| ^ (1 + gamma₀)) := by
          calc
            gammaWeight |t| ^ (1 + gamma₀) = 1 * gammaWeight |t| ^ (1 + gamma₀) := (one_mul _).symm
            _ ≤ (c4_0⁻¹ * f 0 t) * gammaWeight |t| ^ (1 + gamma₀) :=
                mul_le_mul_of_nonneg_right h1_le (gammaWeight_rpow_pos _ _).le
            _ = c4_0⁻¹ * (f 0 t * gammaWeight |t| ^ (1 + gamma₀)) := by ring
        exact hmul.trans (le_add_of_nonneg_left (gammaWeight_rpow_pos _ _).le)
      · push Not at ht
        have hgam_le_T : gammaWeight |t| ≤ gammaWeight T3_0 := by
          rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
          have hsq : |t| ^ 2 ≤ T3_0 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
          rw [sq_abs] at hsq; linarith
        have h1 : gammaWeight |t| ^ (1 + gamma₀) ≤ gammaWeight T3_0 ^ (1 + gamma₀) :=
          Real.rpow_le_rpow (gammaWeight_pos _).le hgam_le_T (by linarith)
        exact h1.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc4_0.le)
          (mul_nonneg (hf0_nn t) (gammaWeight_rpow_pos _ _).le)))
    have hint_gam0 : IntegrableOn
        (fun x ↦ gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀)) Vs volume := by
      simpa only [one_mul, one_pow, mul_one] using
        integrableOn_weighted_grad_cutoff (fi := fun _ ↦ 1) (fun _ ↦ zero_le_one)
          continuous_const hVD hV_fin hreg 0 (1 + gamma₀) (fun _ ↦ 1) continuous_const
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
    have hcT0 : IntegrableOn (fun _ : E ↦ gammaWeight T3_0 ^ (1 + gamma₀)) Vs volume :=
      integrableOn_const (hs := hV_fin.ne) (hC := eNorm_ne_top)
    have hgam0_int_le : (∫ x in Vs, gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀)) ≤
        gammaWeight T3_0 ^ (1 + gamma₀) * volume.real Vs + c4_0⁻¹ * C₀ := by
      have h1 := integral_mono hint_gam0 (hcT0.add (hint_0_V.const_mul c4_0⁻¹))
        (fun x ↦ hgam0_pt (W1p.gradient u x 0))
      simp only [Pi.add_apply] at h1
      rw [integral_add hcT0 (hint_0_V.const_mul c4_0⁻¹), setIntegral_const, smul_eq_mul,
        mul_comm (volume.real Vs), integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h0_V (inv_nonneg.mpr hc4_0.le)
      linarith
    have hu_B₀ : (∫ x in Vs,
        (1 + f 0 (W1p.gradient u x 0)) *
          gammaWeight |W1p.gradient u x 0| ^ (2 * (1 + gamma₀) / 2)) ≤ B₀ := by
      have hexp : 2 * (1 + gamma₀) / 2 = 1 + gamma₀ := by ring
      simp_rw [hexp]
      have hrew : (fun x ↦ (1 + f 0 (W1p.gradient u x 0)) *
            gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀)) =
          fun x ↦ gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) +
            f 0 (W1p.gradient u x 0) * gammaWeight |W1p.gradient u x 0| ^ (1 + gamma₀) := by
        ext x; ring
      rw [hrew, integral_add hint_gam0 hint_0_V]
      dsimp [B₀]
      linarith
    have h1_V := hstep1 hreg hmin hu_linf hu_B₀
    have hint_1_γ : IntegrableOn
        (fun x ↦ f 1 (W1p.gradient u x 1) * gammaWeight |W1p.gradient u x 1| ^ (1 + γ) *
          (η x) ^ (2 * k₁)) Vs volume :=
      integrableOn_weighted_grad_cutoff (hf 1).nonneg (hf 1).contDiff.continuous hVD hV_fin hreg
        1 (1 + γ) (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k₁)
    have hint_1_γ1 : IntegrableOn
        (fun x ↦ f 1 (W1p.gradient u x 1) * gammaWeight |W1p.gradient u x 1| ^ (1 + gamma₁) *
          (η x) ^ (2 * k₁)) Vs volume :=
      integrableOn_weighted_grad_cutoff (hf 1).nonneg (hf 1).contDiff.continuous hVD hV_fin hreg
        1 (1 + gamma₁) (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k₁)
    have hpt1 : ∀ x, f 1 (W1p.gradient u x 1) * gammaWeight |W1p.gradient u x 1| ^ (1 + γ) *
          (η x) ^ (2 * k₁) ≤
        f 1 (W1p.gradient u x 1) * gammaWeight |W1p.gradient u x 1| ^ (1 + gamma₁) *
          (η x) ^ (2 * k₁) := fun x ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (gammaWeight_rpow_le_gammaWeight_rpow (by linarith [min_le_right gamma₀ gamma₁]) _)
          ((hf 1).nonneg _))
        (pow_nonneg (hη0 x) _)
    exact ((integral_mono hint_1_γ hint_1_γ1 hpt1).trans h1_V).trans (le_max_right _ _)

end TwoComponentNoGap

end Papers.arxiv_2301_01072
