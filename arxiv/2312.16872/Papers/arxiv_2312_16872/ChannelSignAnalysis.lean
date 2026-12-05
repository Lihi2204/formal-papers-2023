module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.SecondOrderDefs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Diffusion-Weighted Flux Expansions and Critical-Voltage Sign Analysis

Diffusion-weighted flux and ionic-current expansions, logarithmic-mean parameter sign and comparison
bounds (`secondCoeffA1`, `secondCoeffB1`, `secondCoeffDenom`, `paramA`, `paramB`), critical-voltage
sign regimes with explicit non-vacuity witnesses, and quadratic-order flux-magnitude comparisons
from Section 4 of Hamid Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"*
(`arXiv:2312.16872v1`).

## Main declarations

* `secondCoeffA1_neg`, `secondCoeffB1_pos`, `zerothState_y_pos`, `secondCoeffDenom_neg`,
  `sub_mul_paramA_neg`, `paramB_pos`, `zerothScaleB_mul_le_paramB_of_gt`,
  `paramB_le_zerothScaleA_mul_of_gt`, `zerothScaleA_mul_le_paramB_of_lt`,
  `paramB_le_zerothScaleB_mul_of_lt`
* `hasQuadExpansion_scaledSpeciesFlux_one`, `hasQuadExpansion_scaledSpeciesFlux_two`,
  `hasQuadExpansion_scaledIonicCurrent`, `scaledIonicCurrent_eq_ionicCurrent`
* `criticalVoltage_sign_dichotomy`, `zerothState_J₁_mul_firstState_J₁`,
  `zerothState_J₂_mul_firstState_J₂`, `flux_prod_sign_case_i1`–`flux_prod_sign_case_ii3`,
  `eventually_flux_abs_case_i1`–`eventually_flux_abs_case_ii3`,
  `expHornChannel_criticalVoltage_case_i`, `expHornChannel_criticalVoltage_case_ii`
* `HasQuadExpansion.isLittleO_abs_sq_sub_linear`,
  `HasQuadExpansion.eventually_abs_lt_of_zero_first_mul_neg`,
  `HasQuadExpansion.eventually_abs_gt_of_zero_first_mul_pos`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):
* Section 3.1 (`\label{prop-zeroth}`, `\eqref{AB-LR}`) and Section 3.2:
  `secondCoeffA1_neg`, `secondCoeffB1_pos`, `zerothState_y_pos`, `secondCoeffDenom_neg`,
  `sub_mul_paramA_neg`, `paramB_pos`, and two-sided logarithmic-mean bounds on `paramB`.
* Section 4 (`\label{sec-num}`, lines 703–712; `\label{sec-num01}`,
  lines 722–748; `\label{sec-num2}`, lines 812–856): flux/current expansions, critical-voltage
  regimes `(i1)`–`(i3)` and `(ii1)`–`(ii3)`, explicit witnesses, and `Q₀^2` magnitude comparisons.

## Formalization Notes

* In `\label{thm-JLZ}` (lines 735–744, `arXiv:2312.16872v1`), strict inequalities
  $J_{k0} J_{k1} \gtrless 0$ require excluding the Nernst potential $z_k V + \ln L - \ln R = 0$
  (where $J_{k0} = J_{k1} = 0$). Non-strict bounds hold unconditionally; see
  `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Logarithmic-Mean Bounds and Parameter Sign Foundations -/

private lemma sub_div_log_sub_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < (x - y) / (Real.log x - Real.log y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log hx hlt))
  · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hy hgt))

private lemma log_sub_div_sub_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < (Real.log x - Real.log y) / (x - y) := by
  rw [← inv_div]; exact inv_pos.mpr (sub_div_log_sub_pos hx hy hxy)

private lemma mul_log_slope_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x ≤ x * y * ((Real.log y - Real.log x) / (y - x)) ∧
      x * y * ((Real.log y - Real.log x) / (y - x)) ≤ y := by
  have hy : 0 < y := hx.trans hxy; have hsub : 0 < y - x := sub_pos.mpr hxy
  have h1 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne', show (x / y - 1) * y = x - y by field_simp [hy.ne']] at h1
  have h2 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', show (y / x - 1) * x = y - x by field_simp [hx.ne']] at h2
  have hl := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hy hsub).mpr
    (show 1 * (y - x) ≤ (Real.log y - Real.log x) * y by linarith)) (mul_pos hx hy).le
  have hr := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hsub hx).mpr
    (show (Real.log y - Real.log x) * x ≤ 1 * (y - x) by linarith)) (mul_pos hx hy).le
  rw [show x * y * (1 / y) = x by field_simp [hy.ne']] at hl
  rw [show x * y * (1 / x) = y by field_simp [hx.ne']] at hr
  exact ⟨hl, hr⟩

section ChannelBath

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary} {J₁ J₂ : ℝ → ℝ} {J₁₂ J₂₂ : ℝ}

/-- Left cation concentration difference `c₁^L - c₁₀^a = α (L - R) / z₁`. -/
theorem c₁L_sub_zerothState_c₁a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    B.c₁L - (zerothState G B).c₁a = G.alpha * (B.L - B.R) / B.z₁ := by
  rw [B.c₁L_def, zerothState_c₁a, zerothScaleA_def]; ring

/-- Strict negativity `secondCoeffA1 G B < 0` for regular `G` and physical `B` with `B.L ≠ B.R`. -/
theorem secondCoeffA1_neg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    secondCoeffA1 G B < 0 := by
  have hc₁a : 0 < (zerothState G B).c₁a := by
    rw [zerothState_c₁a]; exact div_pos (zerothScaleA_pos hG hB) hB.z₁_pos
  have hne : B.c₁L ≠ (zerothState G B).c₁a := fun heq ↦
    div_ne_zero (mul_ne_zero (G.alpha_pos hG).ne' (sub_ne_zero.mpr hLR)) hB.z₁_pos.ne'
      (by have h := c₁L_sub_zerothState_c₁a G B; rw [heq, sub_self] at h; exact h.symm)
  rw [secondCoeffA1_def, mul_div_mul_comm]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hB.z₁_pos)
    (mul_pos (G.alpha_pos hG) (G.cumInvArea_one_pos hG)))
    (sub_div_log_sub_pos (B.c₁L_pos hB) hc₁a hne)

/-- Strict positivity `0 < secondCoeffB1 G B` for regular `G` and physical `B` with `B.L ≠ B.R`. -/
theorem secondCoeffB1_pos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    0 < secondCoeffB1 G B := by
  have hc₁b : 0 < (zerothState G B).c₁b := by
    rw [zerothState_c₁b]; exact div_pos (zerothScaleB_pos hG hB) hB.z₁_pos
  have hsub : (zerothState G B).c₁b - B.c₁R = (1 - G.beta) * (B.L - B.R) / B.z₁ := by
    rw [B.c₁R_def, zerothState_c₁b, zerothScaleB_def]; ring
  have hne : (zerothState G B).c₁b ≠ B.c₁R := fun heq ↦
    div_ne_zero (mul_ne_zero (G.one_sub_beta_pos hG).ne' (sub_ne_zero.mpr hLR)) hB.z₁_pos.ne'
      (by rw [heq, sub_self] at hsub; exact hsub.symm)
  rw [secondCoeffB1_def, mul_div_mul_comm]
  exact mul_pos (div_pos hB.z₁_pos (mul_pos (G.one_sub_beta_pos hG) (G.cumInvArea_one_pos hG)))
    (sub_div_log_sub_pos hc₁b (B.c₁R_pos hB) hne)

/-- Strict positivity `0 < (zerothState G B).y` when `G` is regular, `B` is physical, `L ≠ R`. -/
theorem zerothState_y_pos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    0 < (zerothState G B).y := by
  have hCa := zerothScaleA_pos hG hB; have hCb := zerothScaleB_pos hG hB
  have hdiff := zerothScaleA_sub_zerothScaleB G B; have hβα := G.beta_sub_alpha_pos hG
  have hne : zerothScaleA G B ≠ zerothScaleB G B := fun heq ↦
    mul_ne_zero hβα.ne' (sub_ne_zero.mpr hLR) (by rw [heq, sub_self] at hdiff; exact hdiff.symm)
  rw [show (zerothState G B).y = (G.cumInvArea 1 * (G.beta - G.alpha) / (B.z₁ - B.z₂)) *
    ((Real.log (zerothScaleA G B) - Real.log (zerothScaleB G B)) /
      (zerothScaleA G B - zerothScaleB G B)) by
    rw [zerothState_y, Real.log_div hCa.ne' hCb.ne', hdiff]
    field_simp [(B.z₁_sub_z₂_pos hB).ne', hβα.ne', sub_ne_zero.mpr hLR]]
  exact mul_pos (div_pos (mul_pos (G.cumInvArea_one_pos hG) hβα) (B.z₁_sub_z₂_pos hB))
    (log_sub_div_sub_pos hCa hCb hne)

/-- Strict negativity `secondCoeffDenom G B < 0` when `G` is regular, `B` is physical, `L ≠ R`. -/
theorem secondCoeffDenom_neg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    secondCoeffDenom G B < 0 := by
  rw [secondCoeffDenom_def]
  linarith [secondCoeffA1_neg hG hB hLR, secondCoeffB1_pos hG hB hLR, mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (B.z₁_sub_z₂_pos hB) (zerothState_y_pos hG hB hLR))
      (secondCoeffA1_neg hG hB hLR)) (secondCoeffB1_pos hG hB hLR)]

/-- Non-vanishing `secondCoeffDenom G B ≠ 0` for regular `G` and physical `B` with `B.L ≠ B.R`. -/
theorem secondCoeffDenom_ne_zero (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    secondCoeffDenom G B ≠ 0 := (secondCoeffDenom_neg hG hB hLR).ne

/-- Strict negativity `(B.L - B.R) * paramA G B < 0` when `G` is regular and `B.L ≠ B.R`. -/
theorem sub_mul_paramA_neg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    (B.L - B.R) * paramA G B < 0 := by
  rw [show (B.L - B.R) * paramA G B =
    (-((G.beta - G.alpha) * (B.L - B.R) ^ 2) / (zerothScaleA G B * zerothScaleB G B)) *
      ((B.L - B.R) / (Real.log B.L - Real.log B.R)) by rw [paramA_def, ← mul_div_mul_comm]; ring]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (G.beta_sub_alpha_pos hG) (sq_pos_of_ne_zero (sub_ne_zero.mpr hLR))))
    (mul_pos (zerothScaleA_pos hG hB) (zerothScaleB_pos hG hB)))
    (sub_div_log_sub_pos hB.L_pos hB.R_pos hLR)

/-- Non-vanishing `paramA G B ≠ 0` for regular `G` and physical `B` with `B.L ≠ B.R`. -/
theorem paramA_ne_zero (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    paramA G B ≠ 0 := fun h0 ↦ by
  have h := sub_mul_paramA_neg hG hB hLR; rw [h0, mul_zero] at h; exact lt_irrefl 0 h

private lemma log_L_sub_log_R_ne_zero (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    Real.log B.L - Real.log B.R ≠ 0 :=
  sub_ne_zero.mpr fun hlog ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos hlog)

/-- Product-of-logarithmic-slopes representation of `paramB G B` when `B.L ≠ B.R`. -/
theorem paramB_eq_log_ratio (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    paramB G B = zerothScaleA G B * zerothScaleB G B *
      ((Real.log (zerothScaleA G B) - Real.log (zerothScaleB G B)) /
        (zerothScaleA G B - zerothScaleB G B)) * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) := by
  have hCa := zerothScaleA_pos hG hB; have hCb := zerothScaleB_pos hG hB
  rw [paramB_def, paramA_def, Real.log_div hCb.ne' hCa.ne', zerothScaleA_sub_zerothScaleB]
  field_simp [hCa.ne', hCb.ne', (G.beta_sub_alpha_pos hG).ne', sub_ne_zero.mpr hLR,
    log_L_sub_log_R_ne_zero hB hLR]; ring

/-- Strict positivity `0 < paramB G B` for regular `G` and physical `B` with `B.L ≠ B.R`. -/
theorem paramB_pos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    0 < paramB G B := by
  have hCa := zerothScaleA_pos hG hB; have hCb := zerothScaleB_pos hG hB
  have hdiff := zerothScaleA_sub_zerothScaleB G B
  have hne : zerothScaleA G B ≠ zerothScaleB G B := fun heq ↦
    mul_ne_zero (G.beta_sub_alpha_pos hG).ne' (sub_ne_zero.mpr hLR)
      (by rw [heq, sub_self] at hdiff; exact hdiff.symm)
  rw [paramB_eq_log_ratio hG hB hLR]
  exact mul_pos (mul_pos (mul_pos hCa hCb) (log_sub_div_sub_pos hCa hCb hne))
    (log_sub_div_sub_pos hB.L_pos hB.R_pos hLR)

private lemma paramB_bounds_of_gt_aux (hG : G.IsRegular) (hB : B.IsPhysical) (hRL : B.R < B.L) :
    zerothScaleB G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) ≤ paramB G B ∧
      paramB G B ≤ zerothScaleA G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) := by
  have hlt : zerothScaleB G B < zerothScaleA G B := by
    linarith [zerothScaleA_sub_zerothScaleB G B,
      mul_pos (G.beta_sub_alpha_pos hG) (sub_pos.mpr hRL)]
  obtain ⟨hlow, hhigh⟩ := mul_log_slope_bounds (zerothScaleB_pos hG hB) hlt
  rw [mul_comm (zerothScaleB G B)] at hlow hhigh
  have hslope := (log_sub_div_sub_pos hB.L_pos hB.R_pos hRL.ne').le
  rw [paramB_eq_log_ratio hG hB hRL.ne']
  exact ⟨mul_le_mul_of_nonneg_right hlow hslope, mul_le_mul_of_nonneg_right hhigh hslope⟩

private lemma paramB_bounds_of_lt_aux (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L < B.R) :
    zerothScaleA G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) ≤ paramB G B ∧
      paramB G B ≤ zerothScaleB G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) := by
  have hlt : zerothScaleA G B < zerothScaleB G B := by
    linarith [zerothScaleA_sub_zerothScaleB G B,
      mul_neg_of_pos_of_neg (G.beta_sub_alpha_pos hG) (sub_neg.mpr hLR)]
  obtain ⟨hlow, hhigh⟩ := mul_log_slope_bounds (zerothScaleA_pos hG hB) hlt
  rw [← neg_sub (zerothScaleA G B) (zerothScaleB G B),
    ← neg_sub (Real.log (zerothScaleA G B)) (Real.log (zerothScaleB G B)),
    neg_div_neg_eq] at hlow hhigh
  have hslope := (log_sub_div_sub_pos hB.L_pos hB.R_pos hLR.ne).le
  rw [paramB_eq_log_ratio hG hB hLR.ne]
  exact ⟨mul_le_mul_of_nonneg_right hlow hslope, mul_le_mul_of_nonneg_right hhigh hslope⟩

/-- Lower bound `zerothScaleB G B * ((ln L - ln R) / (L - R)) ≤ paramB G B` when `B.R < B.L`. -/
theorem zerothScaleB_mul_le_paramB_of_gt (hG : G.IsRegular) (hB : B.IsPhysical) (hRL : B.R < B.L) :
    zerothScaleB G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) ≤ paramB G B :=
  (paramB_bounds_of_gt_aux hG hB hRL).1

/-- Upper bound `paramB G B ≤ zerothScaleA G B * ((ln L - ln R) / (L - R))` when `B.R < B.L`. -/
theorem paramB_le_zerothScaleA_mul_of_gt (hG : G.IsRegular) (hB : B.IsPhysical) (hRL : B.R < B.L) :
    paramB G B ≤ zerothScaleA G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) :=
  (paramB_bounds_of_gt_aux hG hB hRL).2

/-- Lower bound `zerothScaleA G B * ((ln L - ln R) / (L - R)) ≤ paramB G B` when `B.L < B.R`. -/
theorem zerothScaleA_mul_le_paramB_of_lt (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L < B.R) :
    zerothScaleA G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) ≤ paramB G B :=
  (paramB_bounds_of_lt_aux hG hB hLR).1

/-- Upper bound `paramB G B ≤ zerothScaleB G B * ((ln L - ln R) / (L - R))` when `B.L < B.R`. -/
theorem paramB_le_zerothScaleB_mul_of_lt (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L < B.R) :
    paramB G B ≤ zerothScaleB G B * ((Real.log B.L - Real.log B.R) / (B.L - B.R)) :=
  (paramB_bounds_of_lt_aux hG hB hLR).2

/-! ### Critical-Voltage Sign Analysis and Small-Charge Flux Magnitude Regimes -/

/-- Opposite-sign dichotomy for `criticalVoltage1` and `criticalVoltage2` when `L ≠ R` and
`paramB ≠ 1`. -/
theorem criticalVoltage_sign_dichotomy (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) :
    (criticalVoltage1 G B < 0 ∧ 0 < criticalVoltage2 G B) ∨
      (0 < criticalVoltage1 G B ∧ criticalVoltage2 G B < 0) := by
  have h1_ne : criticalVoltage1 G B ≠ 0 := by
    rw [criticalVoltage1_def]
    exact div_ne_zero (neg_ne_zero.mpr (log_L_sub_log_R_ne_zero hB hLR))
      (mul_ne_zero hB.z₂_neg.ne (sub_ne_zero.mpr hBne.symm))
  have hrel : B.z₁ * criticalVoltage2 G B = B.z₂ * criticalVoltage1 G B := by
    rw [criticalVoltage1_def, criticalVoltage2_def]
    field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, sub_ne_zero.mpr hBne.symm]
  rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos
  · exact Or.inl ⟨h1_neg, pos_of_mul_pos_right
      (by rw [hrel]; exact mul_pos_of_neg_of_neg hB.z₂_neg h1_neg) hB.z₁_pos.le⟩
  · exact Or.inr ⟨h1_pos, neg_of_mul_neg_right
      (by rw [hrel]; exact mul_neg_of_neg_of_pos hB.z₂_neg h1_pos) hB.z₁_pos.le⟩

/-- Normalized cation linear voltage factor expressed via `criticalVoltage1 G B`. -/
theorem voltage_factor_eq_criticalVoltage1 (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) :
    (B.z₂ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
        (Real.log B.L - Real.log B.R) = (criticalVoltage1 G B - B.V) / criticalVoltage1 G B := by
  rw [criticalVoltage1_def]
  field_simp [log_L_sub_log_R_ne_zero hB hLR, hB.z₂_neg.ne, sub_ne_zero.mpr hBne.symm]; ring

/-- Normalized anion linear voltage factor expressed via `criticalVoltage2 G B`. -/
theorem voltage_factor_eq_criticalVoltage2 (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) :
    (B.z₁ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
        (Real.log B.L - Real.log B.R) = (criticalVoltage2 G B - B.V) / criticalVoltage2 G B := by
  rw [criticalVoltage2_def]
  field_simp [log_L_sub_log_R_ne_zero hB hLR, hB.z₁_pos.ne', sub_ne_zero.mpr hBne.symm]; ring

/-- Factored identity for `(zerothState G B).J₁ * (firstState G B).J₁`. -/
theorem zerothState_J₁_mul_firstState_J₁ (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) :
    (zerothState G B).J₁ * (firstState G B).J₁ =
      (((B.L - B.R) * paramA G B) /
          (B.z₁ * (B.z₁ - B.z₂) * G.cumInvArea 1 ^ 2 * (Real.log B.L - Real.log B.R) ^ 2)) *
        ((criticalVoltage1 G B - B.V) / criticalVoltage1 G B) *
        (B.z₁ * B.V + Real.log B.L - Real.log B.R) ^ 2 := by
  rw [zerothState_J₁, firstState_J₁, ← voltage_factor_eq_criticalVoltage1 hB hLR hBne]
  field_simp [log_L_sub_log_R_ne_zero hB hLR, (G.cumInvArea_one_pos hG).ne', hB.z₁_pos.ne',
    (B.z₁_sub_z₂_pos hB).ne']

/-- Factored identity for `(zerothState G B).J₂ * (firstState G B).J₂`. -/
theorem zerothState_J₂_mul_firstState_J₂ (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) :
    (zerothState G B).J₂ * (firstState G B).J₂ =
      (-(B.L - B.R) * paramA G B /
          (B.z₂ * (B.z₂ - B.z₁) * G.cumInvArea 1 ^ 2 * (Real.log B.L - Real.log B.R) ^ 2)) *
        ((criticalVoltage2 G B - B.V) / criticalVoltage2 G B) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) ^ 2 := by
  have hzdiff : B.z₂ - B.z₁ ≠ 0 := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  rw [zerothState_J₂, firstState_J₂, ← voltage_factor_eq_criticalVoltage2 hB hLR hBne]
  field_simp [log_L_sub_log_R_ne_zero hB hLR, (G.cumInvArea_one_pos hG).ne', hB.z₂_neg.ne, hzdiff]

private lemma j1_prefactor_neg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    ((B.L - B.R) * paramA G B) /
      (B.z₁ * (B.z₁ - B.z₂) * G.cumInvArea 1 ^ 2 * (Real.log B.L - Real.log B.R) ^ 2) < 0 :=
  div_neg_of_neg_of_pos (sub_mul_paramA_neg hG hB hLR) (mul_pos (mul_pos
    (mul_pos hB.z₁_pos (B.z₁_sub_z₂_pos hB)) (sq_pos_of_pos (G.cumInvArea_one_pos hG)))
    (sq_pos_of_ne_zero (log_L_sub_log_R_ne_zero hB hLR)))

private lemma j2_prefactor_pos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    0 < -(B.L - B.R) * paramA G B /
      (B.z₂ * (B.z₂ - B.z₁) * G.cumInvArea 1 ^ 2 * (Real.log B.L - Real.log B.R) ^ 2) :=
  div_pos (by linarith [sub_mul_paramA_neg hG hB hLR]) (mul_pos (mul_pos
    (mul_pos_of_neg_of_neg hB.z₂_neg (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)))
    (sq_pos_of_pos (G.cumInvArea_one_pos hG))) (sq_pos_of_ne_zero (log_L_sub_log_R_ne_zero hB hLR)))

/-- Strict cation sign `J₁₀ * J₁₁ < 0` when `(Vq1 - V) / Vq1 > 0` and `z₁ V + ln L - ln R ≠ 0`. -/
theorem zerothState_J₁_mul_firstState_J₁_neg (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) (hBne : paramB G B ≠ 1)
    (hrat : 0 < (criticalVoltage1 G B - B.V) / criticalVoltage1 G B)
    (hN : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₁ * (firstState G B).J₁ < 0 :=
  (zerothState_J₁_mul_firstState_J₁ hG hB hLR hBne).trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (j1_prefactor_neg hG hB hLR) hrat) (sq_pos_of_ne_zero hN))

/-- Strict cation sign `0 < J₁₀ * J₁₁` when `(Vq1 - V) / Vq1 < 0` and `z₁ V + ln L - ln R ≠ 0`. -/
theorem zerothState_J₁_mul_firstState_J₁_pos (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) (hBne : paramB G B ≠ 1)
    (hrat : (criticalVoltage1 G B - B.V) / criticalVoltage1 G B < 0)
    (hN : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    0 < (zerothState G B).J₁ * (firstState G B).J₁ :=
  (mul_pos (mul_pos_of_neg_of_neg (j1_prefactor_neg hG hB hLR) hrat)
    (sq_pos_of_ne_zero hN)).trans_eq (zerothState_J₁_mul_firstState_J₁ hG hB hLR hBne).symm

/-- Strict anion sign `0 < J₂₀ * J₂₁` when `(Vq2 - V) / Vq2 > 0` and `z₂ V + ln L - ln R ≠ 0`. -/
theorem zerothState_J₂_mul_firstState_J₂_pos (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) (hBne : paramB G B ≠ 1)
    (hrat : 0 < (criticalVoltage2 G B - B.V) / criticalVoltage2 G B)
    (hN : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    0 < (zerothState G B).J₂ * (firstState G B).J₂ :=
  (mul_pos (mul_pos (j2_prefactor_pos hG hB hLR) hrat)
    (sq_pos_of_ne_zero hN)).trans_eq (zerothState_J₂_mul_firstState_J₂ hG hB hLR hBne).symm

/-- Strict anion sign `J₂₀ * J₂₁ < 0` when `(Vq2 - V) / Vq2 < 0` and `z₂ V + ln L - ln R ≠ 0`. -/
theorem zerothState_J₂_mul_firstState_J₂_neg (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) (hBne : paramB G B ≠ 1)
    (hrat : (criticalVoltage2 G B - B.V) / criticalVoltage2 G B < 0)
    (hN : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₂ * (firstState G B).J₂ < 0 :=
  (zerothState_J₂_mul_firstState_J₂ hG hB hLR hBne).trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (j2_prefactor_pos hG hB hLR) hrat) (sq_pos_of_ne_zero hN))

private lemma j1_mul_nonpos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hrat : 0 < (criticalVoltage1 G B - B.V) / criticalVoltage1 G B) :
    (zerothState G B).J₁ * (firstState G B).J₁ ≤ 0 :=
  (zerothState_J₁_mul_firstState_J₁ hG hB hLR hBne).trans_le (mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_neg_of_pos (j1_prefactor_neg hG hB hLR) hrat).le (sq_nonneg _))

private lemma j1_mul_nonneg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hrat : (criticalVoltage1 G B - B.V) / criticalVoltage1 G B < 0) :
    0 ≤ (zerothState G B).J₁ * (firstState G B).J₁ :=
  (mul_nonneg (mul_pos_of_neg_of_neg (j1_prefactor_neg hG hB hLR) hrat).le (sq_nonneg _)).trans_eq
    (zerothState_J₁_mul_firstState_J₁ hG hB hLR hBne).symm

private lemma j2_mul_nonneg (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hrat : 0 < (criticalVoltage2 G B - B.V) / criticalVoltage2 G B) :
    0 ≤ (zerothState G B).J₂ * (firstState G B).J₂ :=
  (mul_nonneg (mul_pos (j2_prefactor_pos hG hB hLR) hrat).le (sq_nonneg _)).trans_eq
    (zerothState_J₂_mul_firstState_J₂ hG hB hLR hBne).symm

private lemma j2_mul_nonpos (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hrat : (criticalVoltage2 G B - B.V) / criticalVoltage2 G B < 0) :
    (zerothState G B).J₂ * (firstState G B).J₂ ≤ 0 :=
  (zerothState_J₂_mul_firstState_J₂ hG hB hLR hBne).trans_le (mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_pos_of_neg (j2_prefactor_pos hG hB hLR) hrat).le (sq_nonneg _))

/-- Non-strict flux-product signs when `Vq1 < 0 < Vq2` and `Vq1 < V < Vq2`. -/
theorem flux_prod_nonpos_nonneg_case_i1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV1 : criticalVoltage1 G B < B.V) (hV2 : B.V < criticalVoltage2 G B) :
    (zerothState G B).J₁ * (firstState G B).J₁ ≤ 0 ∧
      0 ≤ (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨j1_mul_nonpos hG hB hLR hBne (div_pos_of_neg_of_neg (sub_neg.mpr hV1) hVq1),
    j2_mul_nonneg hG hB hLR hBne (div_pos (sub_pos.mpr hV2) hVq2)⟩

/-- Strict flux-product signs when `Vq1 < 0 < Vq2` and `Vq1 < V < Vq2` away from Nernst zeros. -/
theorem flux_prod_sign_case_i1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV1 : criticalVoltage1 G B < B.V) (hV2 : B.V < criticalVoltage2 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₁ * (firstState G B).J₁ < 0 ∧
      0 < (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨zerothState_J₁_mul_firstState_J₁_neg hG hB hLR hBne
      (div_pos_of_neg_of_neg (sub_neg.mpr hV1) hVq1) hN1,
    zerothState_J₂_mul_firstState_J₂_pos hG hB hLR hBne (div_pos (sub_pos.mpr hV2) hVq2) hN2⟩

/-- Non-strict flux-product signs when `Vq1 < 0 < Vq2` and `V < Vq1`. -/
theorem flux_prod_nonneg_case_i2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : B.V < criticalVoltage1 G B) :
    0 ≤ (zerothState G B).J₁ * (firstState G B).J₁ ∧
      0 ≤ (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨j1_mul_nonneg hG hB hLR hBne (div_neg_of_pos_of_neg (sub_pos.mpr hV) hVq1),
    j2_mul_nonneg hG hB hLR hBne (div_pos (sub_pos.mpr ((hV.trans hVq1).trans hVq2)) hVq2)⟩

/-- Strict flux-product signs when `Vq1 < 0 < Vq2` and `V < Vq1` away from Nernst zeros. -/
theorem flux_prod_sign_case_i2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : B.V < criticalVoltage1 G B) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    0 < (zerothState G B).J₁ * (firstState G B).J₁ ∧
      0 < (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨zerothState_J₁_mul_firstState_J₁_pos hG hB hLR hBne (div_neg_of_pos_of_neg (sub_pos.mpr hV) hVq1)
      hN1, zerothState_J₂_mul_firstState_J₂_pos hG hB hLR hBne
      (div_pos (sub_pos.mpr ((hV.trans hVq1).trans hVq2)) hVq2) hN2⟩

/-- Non-strict flux-product signs when `Vq1 < 0 < Vq2` and `Vq2 < V`. -/
theorem flux_prod_nonpos_case_i3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : criticalVoltage2 G B < B.V) :
    (zerothState G B).J₁ * (firstState G B).J₁ ≤ 0 ∧
      (zerothState G B).J₂ * (firstState G B).J₂ ≤ 0 :=
  ⟨j1_mul_nonpos hG hB hLR hBne (div_pos_of_neg_of_neg (sub_neg.mpr ((hVq1.trans hVq2).trans hV))
      hVq1), j2_mul_nonpos hG hB hLR hBne (div_neg_of_neg_of_pos (sub_neg.mpr hV) hVq2)⟩

/-- Strict flux-product signs when `Vq1 < 0 < Vq2` and `Vq2 < V` away from Nernst zeros. -/
theorem flux_prod_sign_case_i3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : criticalVoltage2 G B < B.V) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₁ * (firstState G B).J₁ < 0 ∧
      (zerothState G B).J₂ * (firstState G B).J₂ < 0 :=
  ⟨zerothState_J₁_mul_firstState_J₁_neg hG hB hLR hBne
      (div_pos_of_neg_of_neg (sub_neg.mpr ((hVq1.trans hVq2).trans hV)) hVq1) hN1,
    zerothState_J₂_mul_firstState_J₂_neg hG hB hLR hBne
      (div_neg_of_neg_of_pos (sub_neg.mpr hV) hVq2) hN2⟩

/-- Non-strict flux-product signs when `Vq2 < 0 < Vq1` and `Vq2 < V < Vq1`. -/
theorem flux_prod_nonpos_nonneg_case_ii1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV2 : criticalVoltage2 G B < B.V) (hV1 : B.V < criticalVoltage1 G B) :
    (zerothState G B).J₁ * (firstState G B).J₁ ≤ 0 ∧
      0 ≤ (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨j1_mul_nonpos hG hB hLR hBne (div_pos (sub_pos.mpr hV1) hVq1),
    j2_mul_nonneg hG hB hLR hBne (div_pos_of_neg_of_neg (sub_neg.mpr hV2) hVq2)⟩

/-- Strict flux-product signs when `Vq2 < 0 < Vq1` and `Vq2 < V < Vq1` away from Nernst zeros. -/
theorem flux_prod_sign_case_ii1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV2 : criticalVoltage2 G B < B.V) (hV1 : B.V < criticalVoltage1 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₁ * (firstState G B).J₁ < 0 ∧
      0 < (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨zerothState_J₁_mul_firstState_J₁_neg hG hB hLR hBne (div_pos (sub_pos.mpr hV1) hVq1) hN1,
    zerothState_J₂_mul_firstState_J₂_pos hG hB hLR hBne
      (div_pos_of_neg_of_neg (sub_neg.mpr hV2) hVq2) hN2⟩

/-- Non-strict flux-product signs when `Vq2 < 0 < Vq1` and `Vq1 < V`. -/
theorem flux_prod_nonneg_case_ii2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : criticalVoltage1 G B < B.V) :
    0 ≤ (zerothState G B).J₁ * (firstState G B).J₁ ∧
      0 ≤ (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨j1_mul_nonneg hG hB hLR hBne (div_neg_of_neg_of_pos (sub_neg.mpr hV) hVq1),
    j2_mul_nonneg hG hB hLR hBne
      (div_pos_of_neg_of_neg (sub_neg.mpr ((hVq2.trans hVq1).trans hV)) hVq2)⟩

/-- Strict flux-product signs when `Vq2 < 0 < Vq1` and `Vq1 < V` away from Nernst zeros. -/
theorem flux_prod_sign_case_ii2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : criticalVoltage1 G B < B.V) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    0 < (zerothState G B).J₁ * (firstState G B).J₁ ∧
      0 < (zerothState G B).J₂ * (firstState G B).J₂ :=
  ⟨zerothState_J₁_mul_firstState_J₁_pos hG hB hLR hBne (div_neg_of_neg_of_pos (sub_neg.mpr hV) hVq1)
      hN1, zerothState_J₂_mul_firstState_J₂_pos hG hB hLR hBne
      (div_pos_of_neg_of_neg (sub_neg.mpr ((hVq2.trans hVq1).trans hV)) hVq2) hN2⟩

/-- Non-strict flux-product signs when `Vq2 < 0 < Vq1` and `V < Vq2`. -/
theorem flux_prod_nonpos_case_ii3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : B.V < criticalVoltage2 G B) :
    (zerothState G B).J₁ * (firstState G B).J₁ ≤ 0 ∧
      (zerothState G B).J₂ * (firstState G B).J₂ ≤ 0 :=
  ⟨j1_mul_nonpos hG hB hLR hBne (div_pos (sub_pos.mpr ((hV.trans hVq2).trans hVq1)) hVq1),
    j2_mul_nonpos hG hB hLR hBne (div_neg_of_pos_of_neg (sub_pos.mpr hV) hVq2)⟩

/-- Strict flux-product signs when `Vq2 < 0 < Vq1` and `V < Vq2` away from Nernst zeros. -/
theorem flux_prod_sign_case_ii3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : B.V < criticalVoltage2 G B) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0) :
    (zerothState G B).J₁ * (firstState G B).J₁ < 0 ∧
      (zerothState G B).J₂ * (firstState G B).J₂ < 0 :=
  ⟨zerothState_J₁_mul_firstState_J₁_neg hG hB hLR hBne
      (div_pos (sub_pos.mpr ((hV.trans hVq2).trans hVq1)) hVq1) hN1,
    zerothState_J₂_mul_firstState_J₂_neg hG hB hLR hBne
      (div_neg_of_pos_of_neg (sub_pos.mpr hV) hVq2) hN2⟩

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq1 < 0 < Vq2` and `Vq1 < V < Vq2`. -/
theorem eventually_flux_abs_case_i1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV1 : criticalVoltage1 G B < B.V) (hV2 : B.V < criticalVoltage2 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |J₁ Q₀| < |(zerothState G B).J₁| ∧ |(zerothState G B).J₂| < |J₂ Q₀| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_i1 hG hB hLR hBne hVq1 hVq2 hV1 hV2 hN1 hN2
  (hJ₁.eventually_abs_lt_of_mul_neg h1).and (hJ₂.eventually_abs_gt_of_mul_pos h2)

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq1 < 0 < Vq2` and `V < Vq1`. -/
theorem eventually_flux_abs_case_i2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : B.V < criticalVoltage1 G B) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(zerothState G B).J₁| < |J₁ Q₀| ∧ |(zerothState G B).J₂| < |J₂ Q₀| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_i2 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2
  (hJ₁.eventually_abs_gt_of_mul_pos h1).and (hJ₂.eventually_abs_gt_of_mul_pos h2)

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq1 < 0 < Vq2` and `Vq2 < V`. -/
theorem eventually_flux_abs_case_i3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : criticalVoltage2 G B < B.V) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |J₁ Q₀| < |(zerothState G B).J₁| ∧ |J₂ Q₀| < |(zerothState G B).J₂| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_i3 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2
  (hJ₁.eventually_abs_lt_of_mul_neg h1).and (hJ₂.eventually_abs_lt_of_mul_neg h2)

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq2 < 0 < Vq1` and `Vq2 < V < Vq1`. -/
theorem eventually_flux_abs_case_ii1 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV2 : criticalVoltage2 G B < B.V) (hV1 : B.V < criticalVoltage1 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |J₁ Q₀| < |(zerothState G B).J₁| ∧ |(zerothState G B).J₂| < |J₂ Q₀| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_ii1 hG hB hLR hBne hVq1 hVq2 hV2 hV1 hN1 hN2
  (hJ₁.eventually_abs_lt_of_mul_neg h1).and (hJ₂.eventually_abs_gt_of_mul_pos h2)

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq2 < 0 < Vq1` and `Vq1 < V`. -/
theorem eventually_flux_abs_case_ii2 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : criticalVoltage1 G B < B.V) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(zerothState G B).J₁| < |J₁ Q₀| ∧ |(zerothState G B).J₂| < |J₂ Q₀| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_ii2 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2
  (hJ₁.eventually_abs_gt_of_mul_pos h1).and (hJ₂.eventually_abs_gt_of_mul_pos h2)

/-- Small-positive-`Q₀` flux magnitude comparison when `Vq2 < 0 < Vq1` and `V < Vq2`. -/
theorem eventually_flux_abs_case_ii3 (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : B.V < criticalVoltage2 G B) (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hJ₁ : HasQuadExpansion J₁ (zerothState G B).J₁ (firstState G B).J₁ J₁₂)
    (hJ₂ : HasQuadExpansion J₂ (zerothState G B).J₂ (firstState G B).J₂ J₂₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |J₁ Q₀| < |(zerothState G B).J₁| ∧ |J₂ Q₀| < |(zerothState G B).J₂| :=
  let ⟨h1, h2⟩ := flux_prod_sign_case_ii3 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2
  (hJ₁.eventually_abs_lt_of_mul_neg h1).and (hJ₂.eventually_abs_lt_of_mul_neg h2)

end ChannelBath

/-! ### Diffusion-Weighted Species Flux and Ionic Current Expansions -/

/-- Quadratic perturbation expansion of the diffusion-weighted cation flux. -/
theorem hasQuadExpansion_scaledSpeciesFlux_one {u : ℝ → GoverningState}
    {u₀ u₁ u₂ : GoverningState} (D₁ : ℝ) (hu : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (scaledSpeciesFlux D₁ (fun q ↦ (u q).J₁))
      (D₁ * u₀.J₁) (D₁ * u₁.J₁) (D₁ * u₂.J₁) :=
  (hu.J₁.const_mul D₁).congr (Filter.Eventually.of_forall fun q ↦
    (scaledSpeciesFlux_apply D₁ _ q).symm)

/-- Quadratic perturbation expansion of the diffusion-weighted anion flux. -/
theorem hasQuadExpansion_scaledSpeciesFlux_two {u : ℝ → GoverningState}
    {u₀ u₁ u₂ : GoverningState} (D₂ : ℝ) (hu : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (scaledSpeciesFlux D₂ (fun q ↦ (u q).J₂))
      (D₂ * u₀.J₂) (D₂ * u₁.J₂) (D₂ * u₂.J₂) :=
  (hu.J₂.const_mul D₂).congr (Filter.Eventually.of_forall fun q ↦
    (scaledSpeciesFlux_apply D₂ _ q).symm)

/-- Quadratic perturbation expansion of the two-species diffusion-weighted total ionic current. -/
theorem hasQuadExpansion_scaledIonicCurrent {u : ℝ → GoverningState}
    {u₀ u₁ u₂ : GoverningState} (z₁ z₂ D₁ D₂ : ℝ) (hu : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (scaledIonicCurrent z₁ z₂ D₁ D₂ u)
      (scaledCurrentCoeff z₁ z₂ D₁ D₂ u₀.J₁ u₀.J₂)
      (scaledCurrentCoeff z₁ z₂ D₁ D₂ u₁.J₁ u₁.J₂)
      (scaledCurrentCoeff z₁ z₂ D₁ D₂ u₂.J₁ u₂.J₂) := by
  simp only [scaledCurrentCoeff_apply]
  exact ((hu.J₁.const_mul (z₁ * D₁)).add (hu.J₂.const_mul (z₂ * D₂))).congr
    (Filter.Eventually.of_forall fun q ↦ (scaledIonicCurrent_apply z₁ z₂ D₁ D₂ u q).symm)

/-- Compatibility between `scaledIonicCurrent` and `ionicCurrent` on two-species flux vectors. -/
theorem scaledIonicCurrent_eq_ionicCurrent (z₁ z₂ D₁ D₂ : ℝ) (u : ℝ → GoverningState) (Q₀ : ℝ) :
    scaledIonicCurrent z₁ z₂ D₁ D₂ u Q₀ =
      ionicCurrent ![z₁, z₂]
        ![scaledSpeciesFlux D₁ (fun q ↦ (u q).J₁) Q₀,
          scaledSpeciesFlux D₂ (fun q ↦ (u q).J₂) Q₀] := by
  rw [scaledIonicCurrent_apply, ionicCurrent_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    scaledSpeciesFlux_apply]; ring

/-! ### Intended-Domain Non-Vacuity of Both Critical-Voltage Regimes -/

private lemma exp_two_witness_facts (V : ℝ) :
    let B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := V }
    B.IsPhysical ∧ (1 : ℝ) < Real.exp 2 ∧ (125 / 27 : ℝ) < Real.exp 2 ∧
      Real.log B.L - Real.log B.R = 2 := by
  dsimp only
  have h3 : (5 / 3 : ℝ) < Real.exp (2 / 3) := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hexp2 : (125 / 27 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 2 / 3 + 2 / 3 + 2 / 3 by norm_num, Real.exp_add, Real.exp_add]
    have hsq : (25 / 9 : ℝ) < Real.exp (2 / 3) * Real.exp (2 / 3) := by nlinarith
    nlinarith
  refine ⟨TwoSpeciesBoundary.isPhysical_iff.mpr
    ⟨by norm_num, by norm_num, Real.exp_pos 2, by norm_num⟩, by linarith, hexp2, ?_⟩
  rw [Real.log_exp, Real.log_one, sub_zero]

/-- Explicit regular `expHornChannel` and physical `TwoSpeciesBoundary` witness realizing
`criticalVoltage1 G B < 0 < criticalVoltage2 G B` (`paramB > 1`) for every voltage `V`. -/
theorem expHornChannel_criticalVoltage_case_i (V : ℝ) :
    let G := expHornChannel 0 (1 / 10) (2 / 10)
    let B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := V }
    G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧ paramB G B ≠ 1 ∧
      criticalVoltage1 G B < 0 ∧ 0 < criticalVoltage2 G B := by
  dsimp only; set G := expHornChannel 0 (1 / 10) (2 / 10)
  set B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := V }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hB, hexp, -, hlog⟩ := exp_two_witness_facts V
  have hβ : G.beta = 2 / 10 := by rw [ChannelGeometry.beta_def]; simp [G]
  have hlow := zerothScaleB_mul_le_paramB_of_gt hG hB hexp
  rw [show zerothScaleB G B = (4 / 5) * Real.exp 2 + 1 / 5 by
    rw [zerothScaleB_def, hβ]; dsimp [B]; ring, hlog] at hlow
  have hsub : 0 < Real.exp 2 - 1 := sub_pos.mpr hexp
  have hB_gt : 1 < paramB G B := lt_of_lt_of_le (by
    dsimp [B]; rw [show ((4 / 5 : ℝ) * Real.exp 2 + 1 / 5) * (2 / (Real.exp 2 - 1)) =
      (8 * Real.exp 2 + 2) / (5 * (Real.exp 2 - 1)) by field_simp [hsub.ne']; ring,
      one_lt_div (by positivity)]
    linarith [Real.exp_pos 2]) hlow
  refine ⟨hG, hB, hexp.ne', hB_gt.ne', ?_, ?_⟩
  · rw [criticalVoltage1_def, hlog]
    exact div_neg_of_neg_of_pos (by norm_num)
      (mul_pos_of_neg_of_neg (by dsimp [B]; norm_num) (by linarith))
  · rw [criticalVoltage2_def, hlog]
    exact div_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (by dsimp [B]; norm_num) (by linarith))

/-- Explicit regular `expHornChannel` and physical `TwoSpeciesBoundary` witness realizing
`criticalVoltage2 G B < 0 < criticalVoltage1 G B` (`paramB < 1`) for every voltage `V`. -/
theorem expHornChannel_criticalVoltage_case_ii (V : ℝ) :
    let G := expHornChannel 0 (8 / 10) (9 / 10)
    let B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := V }
    G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧ paramB G B ≠ 1 ∧
      0 < criticalVoltage1 G B ∧ criticalVoltage2 G B < 0 := by
  dsimp only; set G := expHornChannel 0 (8 / 10) (9 / 10)
  set B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := V }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hB, hexp, hexp2, hlog⟩ := exp_two_witness_facts V
  have hα : G.alpha = 8 / 10 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hhigh := paramB_le_zerothScaleA_mul_of_gt hG hB hexp
  rw [show zerothScaleA G B = (1 / 5) * Real.exp 2 + 4 / 5 by
    rw [zerothScaleA_def, hα]; dsimp [B]; ring, hlog] at hhigh
  have hsub : 0 < Real.exp 2 - 1 := sub_pos.mpr hexp
  have hB_lt : paramB G B < 1 := lt_of_le_of_lt hhigh (by
    dsimp [B]; rw [show ((1 / 5 : ℝ) * Real.exp 2 + 4 / 5) * (2 / (Real.exp 2 - 1)) =
      (2 * Real.exp 2 + 8) / (5 * (Real.exp 2 - 1)) by field_simp [hsub.ne']; ring,
      div_lt_one (by positivity)]
    linarith)
  refine ⟨hG, hB, hexp.ne', hB_lt.ne, ?_, ?_⟩
  · rw [criticalVoltage1_def, hlog]
    exact div_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (by dsimp [B]; norm_num) (by linarith))
  · rw [criticalVoltage2_def, hlog]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by dsimp [B]; norm_num) (by linarith))

/-! ### Quadratic-Order Flux Magnitude Comparison (`Q₀^2` Effects) -/

namespace HasQuadExpansion

/-- Second-order squared-magnitude comparison against the linear approximation `a₀ + a₁ * q`:
`|f q|^2 - |a₀ + a₁ * q|^2 = 2 * q^2 * ((a₀ + a₁ * q) * a₂) + o(q^2)` as `q → 0`. -/
theorem isLittleO_abs_sq_sub_linear {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) :
    (fun q ↦ |f q| ^ 2 - |a₀ + a₁ * q| ^ 2 - 2 * q ^ 2 * ((a₀ + a₁ * q) * a₂)) =o[𝓝 0]
      (fun q ↦ q ^ 2) := by
  have hsq := hasQuadExpansion_iff.mp hf.sq
  have hcub : (fun q : ℝ ↦ 2 * a₁ * a₂ * q ^ 3) =O[𝓝 0] (fun q ↦ q ^ 3) := by
    simpa [smul_eq_mul] using
      (Asymptotics.isBigO_refl (fun q : ℝ ↦ q ^ 3) (𝓝 0)).const_mul_left (2 * a₁ * a₂)
  refine ((hsq.sub hcub).congr' ?_ Filter.EventuallyEq.rfl).trans_isLittleO
    (Asymptotics.isLittleO_pow_pow (by omega))
  exact Filter.Eventually.of_forall fun q ↦ by simp only [sq_abs]; ring

/-- When `a₁ = 0` and `a₀ * a₂ < 0`, any small `q ≠ 0` strictly reduces `|f q| < |a₀|`. -/
theorem eventually_abs_lt_of_zero_first_mul_neg {f : ℝ → ℝ} {a₀ a₂ : ℝ}
    (hf : HasQuadExpansion f a₀ 0 a₂) (hneg : a₀ * a₂ < 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℝ), |f q| < |a₀| := by
  filter_upwards [(hf.isLittleO_abs_sq_sub_linear.def (neg_pos.mpr hneg)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq_ne
  simp only [Set.mem_compl_singleton_iff] at hq_ne
  simp only [zero_mul, add_zero, Real.norm_eq_abs, abs_sq] at hq
  have hup := (abs_le.mp hq).2; simp only [sq_abs] at hup
  exact sq_lt_sq.mp (by linarith [mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hq_ne)])

/-- When `a₁ = 0` and `0 < a₀ * a₂`, any small `q ≠ 0` strictly strengthens `|a₀| < |f q|`. -/
theorem eventually_abs_gt_of_zero_first_mul_pos {f : ℝ → ℝ} {a₀ a₂ : ℝ}
    (hf : HasQuadExpansion f a₀ 0 a₂) (hpos : 0 < a₀ * a₂) :
    ∀ᶠ q in 𝓝[≠] (0 : ℝ), |a₀| < |f q| := by
  filter_upwards [(hf.isLittleO_abs_sq_sub_linear.def hpos).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq_ne
  simp only [Set.mem_compl_singleton_iff] at hq_ne
  simp only [zero_mul, add_zero, Real.norm_eq_abs, abs_sq] at hq
  have hlo := (abs_le.mp hq).1; simp only [sq_abs] at hlo
  exact sq_lt_sq.mp (by linarith [mul_pos hpos (sq_pos_of_ne_zero hq_ne)])

end HasQuadExpansion

end Papers.arxiv_2312_16872

end
end
