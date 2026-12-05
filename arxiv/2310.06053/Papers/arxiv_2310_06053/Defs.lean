module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagesh Kale, "New Retarded Nonlinear
   Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications",
   arXiv:2310.06053 (v1), https://arxiv.org/abs/2310.06053. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Definitions and Calculus Helpers for `arxiv-2310.06053`

Provides the Young-type auxiliary constants `zeta1` through `zeta10` (including both the
corrected constant `zeta6` and the paper's misprinted `zeta6Paper`), the retarded delay inverse
`retardedInv` on `[0, ∞)`, elementary power inequalities (`Lemma 2.1` `\label{i2}` and Zhao's
inequality `Lemma 2.2` `\label{i3}`), and calculus / integrating-factor helpers on `[0, ∞)`.

## Main declarations
- `Papers.«arxiv-2310.06053».zeta1` .. `Papers.«arxiv-2310.06053».zeta10`,
  `Papers.«arxiv-2310.06053».zeta6Paper`: Young/Zhao linearization constants.
- `Papers.«arxiv-2310.06053».rpow_add_le_two_rpow_mul_add`: Lemma 2.1 (`\label{i2}`).
- `Papers.«arxiv-2310.06053».zhao_rpow_le`: Lemma 2.2 (`\label{i3}`, Zhao 2001).
- `Papers.«arxiv-2310.06053».retardedInv`: canonical inverse of a delay function on `[0, ∞)`.
- `Papers.«arxiv-2310.06053».le_mul_exp_add_integral_of_hasDerivAt_le`: differential
  Bellman-Grönwall bound on `[0, T]`.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2 (`\label{i2}`, `\label{i3}`, and constants in Theorems 2.3–2.7).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### 1. Young / Zhao Auxiliary Constants -/

section Constants

/-- First Young linearization constant
`\zeta_1 = \gamma_1^{-1} \kappa^{(1 - \gamma_1)/\gamma_1}`. -/
@[expose] noncomputable def zeta1 (γ₁ κ : ℝ) : ℝ := (1 / γ₁) * κ ^ ((1 - γ₁) / γ₁)

/-- Second Young linearization constant
`\zeta_2 = ((\gamma_1 - 1)/\gamma_1) \kappa^{1/\gamma_1}`. -/
@[expose] noncomputable def zeta2 (γ₁ κ : ℝ) : ℝ := ((γ₁ - 1) / γ₁) * κ ^ (1 / γ₁)

/-- Third Young linearization constant
`\zeta_3 = (\gamma_2/\gamma_1) \kappa^{(\gamma_2-\gamma_1)/\gamma_1}`. -/
@[expose] noncomputable def zeta3 (γ₁ γ₂ κ : ℝ) : ℝ := (γ₂ / γ₁) * κ ^ ((γ₂ - γ₁) / γ₁)

/-- Fourth Young linearization constant
`\zeta_4 = ((\gamma_1-\gamma_2)/\gamma_1) \kappa^{\gamma_2/\gamma_1}`. -/
@[expose] noncomputable def zeta4 (γ₁ γ₂ κ : ℝ) : ℝ := ((γ₁ - γ₂) / γ₁) * κ ^ (γ₂ / γ₁)

/-- Fifth Young linearization constant
`\zeta_5 = \gamma_3^{-1} \kappa^{(1 - \gamma_3)/\gamma_3}`. -/
@[expose] noncomputable def zeta5 (γ₃ κ : ℝ) : ℝ := (1 / γ₃) * κ ^ ((1 - γ₃) / γ₃)

/-- Corrected sixth Young linearization constant
`\zeta_6 = ((\gamma_3 - 1)/\gamma_3) \kappa^{1/\gamma_3}`. -/
@[expose] noncomputable def zeta6 (γ₃ κ : ℝ) : ℝ := ((γ₃ - 1) / γ₃) * κ ^ (1 / γ₃)

/-- Literal misprinted sixth constant
`\zeta_6^{\mathrm{paper}} = ((\gamma_3 - 1)/\gamma_1) \kappa^{1/\gamma_3}` in Theorem 2.4. -/
@[expose] noncomputable def zeta6Paper (γ₁ γ₃ κ : ℝ) : ℝ := ((γ₃ - 1) / γ₁) * κ ^ (1 / γ₃)

/-- Seventh Young linearization constant
`\zeta_7 = ((\gamma_1-\gamma_4)/\gamma_1) \kappa^{\gamma_4/\gamma_1}`. -/
@[expose] noncomputable def zeta7 (γ₁ γ₄ κ : ℝ) : ℝ := ((γ₁ - γ₄) / γ₁) * κ ^ (γ₄ / γ₁)

/-- Eighth Young linearization constant
`\zeta_8 = (\gamma_4/\gamma_1) \kappa^{(\gamma_4-\gamma_1)/\gamma_1}`. -/
@[expose] noncomputable def zeta8 (γ₁ γ₄ κ : ℝ) : ℝ := (γ₄ / γ₁) * κ ^ ((γ₄ - γ₁) / γ₁)

/-- Ninth Young linearization constant
`\zeta_9 = \gamma_2^{-1} \kappa^{(1 - \gamma_2)/\gamma_2}`. -/
@[expose] noncomputable def zeta9 (γ₂ κ : ℝ) : ℝ := (1 / γ₂) * κ ^ ((1 - γ₂) / γ₂)

/-- Tenth Young linearization constant
`\zeta_{10} = ((\gamma_2 - 1)/\gamma_2) \kappa^{1/\gamma_2}`. -/
@[expose] noncomputable def zeta10 (γ₂ κ : ℝ) : ℝ := ((γ₂ - 1) / γ₂) * κ ^ (1 / γ₂)

theorem zeta1_def (γ₁ κ : ℝ) : zeta1 γ₁ κ = (1 / γ₁) * κ ^ ((1 - γ₁) / γ₁) := rfl
theorem zeta2_def (γ₁ κ : ℝ) : zeta2 γ₁ κ = ((γ₁ - 1) / γ₁) * κ ^ (1 / γ₁) := rfl
theorem zeta3_def (γ₁ γ₂ κ : ℝ) : zeta3 γ₁ γ₂ κ = (γ₂ / γ₁) * κ ^ ((γ₂ - γ₁) / γ₁) := rfl
theorem zeta4_def (γ₁ γ₂ κ : ℝ) : zeta4 γ₁ γ₂ κ = ((γ₁ - γ₂) / γ₁) * κ ^ (γ₂ / γ₁) := rfl
theorem zeta5_def (γ₃ κ : ℝ) : zeta5 γ₃ κ = (1 / γ₃) * κ ^ ((1 - γ₃) / γ₃) := rfl
theorem zeta6_def (γ₃ κ : ℝ) : zeta6 γ₃ κ = ((γ₃ - 1) / γ₃) * κ ^ (1 / γ₃) := rfl
theorem zeta6Paper_def (γ₁ γ₃ κ : ℝ) :
    zeta6Paper γ₁ γ₃ κ = ((γ₃ - 1) / γ₁) * κ ^ (1 / γ₃) := rfl
theorem zeta7_def (γ₁ γ₄ κ : ℝ) : zeta7 γ₁ γ₄ κ = ((γ₁ - γ₄) / γ₁) * κ ^ (γ₄ / γ₁) := rfl
theorem zeta8_def (γ₁ γ₄ κ : ℝ) : zeta8 γ₁ γ₄ κ = (γ₄ / γ₁) * κ ^ ((γ₄ - γ₁) / γ₁) := rfl
theorem zeta9_def (γ₂ κ : ℝ) : zeta9 γ₂ κ = (1 / γ₂) * κ ^ ((1 - γ₂) / γ₂) := rfl
theorem zeta10_def (γ₂ κ : ℝ) : zeta10 γ₂ κ = ((γ₂ - 1) / γ₂) * κ ^ (1 / γ₂) := rfl

lemma zeta1_pos {γ₁ κ : ℝ} (hγ₁ : 0 < γ₁) (hκ : 0 < κ) : 0 < zeta1 γ₁ κ :=
  mul_pos (one_div_pos.mpr hγ₁) (Real.rpow_pos_of_pos hκ _)

lemma zeta1_nonneg {γ₁ κ : ℝ} (hγ₁ : 0 < γ₁) (hκ : 0 < κ) : 0 ≤ zeta1 γ₁ κ :=
  (zeta1_pos hγ₁ hκ).le

lemma zeta2_nonneg {γ₁ κ : ℝ} (hγ₁ : 1 ≤ γ₁) (hκ : 0 < κ) : 0 ≤ zeta2 γ₁ κ :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hγ₁) (zero_le_one.trans hγ₁))
    (Real.rpow_nonneg hκ.le _)

lemma zeta3_pos {γ₁ γ₂ κ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hκ : 0 < κ) :
    0 < zeta3 γ₁ γ₂ κ :=
  mul_pos (div_pos hγ₂ hγ₁) (Real.rpow_pos_of_pos hκ _)

lemma zeta3_nonneg {γ₁ γ₂ κ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂) (hκ : 0 < κ) :
    0 ≤ zeta3 γ₁ γ₂ κ :=
  mul_nonneg (div_nonneg hγ₂ hγ₁.le) (Real.rpow_nonneg hκ.le _)

lemma zeta4_nonneg {γ₁ γ₂ κ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₂ ≤ γ₁) (hκ : 0 < κ) :
    0 ≤ zeta4 γ₁ γ₂ κ :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hγ₁₂) hγ₁.le) (Real.rpow_nonneg hκ.le _)

lemma zeta5_pos {γ₃ κ : ℝ} (hγ₃ : 0 < γ₃) (hκ : 0 < κ) : 0 < zeta5 γ₃ κ :=
  mul_pos (one_div_pos.mpr hγ₃) (Real.rpow_pos_of_pos hκ _)

lemma zeta6_nonneg {γ₃ κ : ℝ} (hγ₃ : 1 ≤ γ₃) (hκ : 0 < κ) : 0 ≤ zeta6 γ₃ κ :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hγ₃) (zero_le_one.trans hγ₃))
    (Real.rpow_nonneg hκ.le _)

lemma zeta7_nonneg {γ₁ γ₄ κ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₄ ≤ γ₁) (hκ : 0 < κ) :
    0 ≤ zeta7 γ₁ γ₄ κ :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hγ₁₄) hγ₁.le) (Real.rpow_nonneg hκ.le _)

lemma zeta8_pos {γ₁ γ₄ κ : ℝ} (hγ₁ : 0 < γ₁) (hγ₄ : 0 < γ₄) (hκ : 0 < κ) :
    0 < zeta8 γ₁ γ₄ κ :=
  mul_pos (div_pos hγ₄ hγ₁) (Real.rpow_pos_of_pos hκ _)

lemma zeta9_pos {γ₂ κ : ℝ} (hγ₂ : 0 < γ₂) (hκ : 0 < κ) : 0 < zeta9 γ₂ κ :=
  mul_pos (one_div_pos.mpr hγ₂) (Real.rpow_pos_of_pos hκ _)

lemma zeta10_nonneg {γ₂ κ : ℝ} (hγ₂ : 1 ≤ γ₂) (hκ : 0 < κ) : 0 ≤ zeta10 γ₂ κ :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hγ₂) (zero_le_one.trans hγ₂))
    (Real.rpow_nonneg hκ.le _)

@[simp] theorem zeta1_one (γ₁ : ℝ) : zeta1 γ₁ 1 = 1 / γ₁ := by simp [zeta1_def]
@[simp] theorem zeta2_one (γ₁ : ℝ) : zeta2 γ₁ 1 = (γ₁ - 1) / γ₁ := by simp [zeta2_def]
@[simp] theorem zeta3_one (γ₁ γ₂ : ℝ) : zeta3 γ₁ γ₂ 1 = γ₂ / γ₁ := by simp [zeta3_def]
@[simp] theorem zeta4_one (γ₁ γ₂ : ℝ) : zeta4 γ₁ γ₂ 1 = (γ₁ - γ₂) / γ₁ := by simp [zeta4_def]
@[simp] theorem zeta5_one (γ₃ : ℝ) : zeta5 γ₃ 1 = 1 / γ₃ := by simp [zeta5_def]
@[simp] theorem zeta6_one (γ₃ : ℝ) : zeta6 γ₃ 1 = (γ₃ - 1) / γ₃ := by simp [zeta6_def]
@[simp] theorem zeta7_one (γ₁ γ₄ : ℝ) : zeta7 γ₁ γ₄ 1 = (γ₁ - γ₄) / γ₁ := by simp [zeta7_def]
@[simp] theorem zeta8_one (γ₁ γ₄ : ℝ) : zeta8 γ₁ γ₄ 1 = γ₄ / γ₁ := by simp [zeta8_def]
@[simp] theorem zeta9_one (γ₂ : ℝ) : zeta9 γ₂ 1 = 1 / γ₂ := by simp [zeta9_def]
@[simp] theorem zeta10_one (γ₂ : ℝ) : zeta10 γ₂ 1 = (γ₂ - 1) / γ₂ := by simp [zeta10_def]

end Constants

/-! ### 2. Elementary Power Inequalities (Lemmas 2.1 and 2.2) -/

section PowerInequalities

/-- **Lemma 2.1 (`\label{i2}`)**: For `ω₁, ω₂ ≥ 0` and `γ ≥ 1`,
`(ω₁ + ω₂) ^ γ ≤ 2 ^ (γ - 1) * (ω₁ ^ γ + ω₂ ^ γ)`. -/
theorem rpow_add_le_two_rpow_mul_add {ω₁ ω₂ γ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂) (hγ : 1 ≤ γ) :
    (ω₁ + ω₂) ^ γ ≤ 2 ^ (γ - 1) * (ω₁ ^ γ + ω₂ ^ γ) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ γ) := convexOn_rpow hγ
  have hmid := hconv.2 (mem_Ici.mpr h₁) (mem_Ici.mpr h₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have h1 : (1 / 2 : ℝ) * ω₁ + (1 / 2 : ℝ) * ω₂ = (ω₁ + ω₂) / 2 := by ring
  rw [h1, Real.div_rpow (add_nonneg h₁ h₂) (by norm_num)] at hmid
  have h2pos : (0 : ℝ) < 2 ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hmul : (ω₁ + ω₂) ^ γ ≤ 2 ^ γ * ((1 / 2 : ℝ) * ω₁ ^ γ + (1 / 2 : ℝ) * ω₂ ^ γ) := by
    rwa [div_le_iff₀' h2pos] at hmid
  have h2split : (2 : ℝ) ^ γ = 2 ^ (γ - 1) * (2 : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
  rw [h2split, Real.rpow_one] at hmul
  linarith

/-- **Lemma 2.2 (`\label{i3}`, Zhao 2001)**: For `ω ≥ 0`, `γ₁ ≥ γ₂ ≥ 0` with `γ₁ ≠ 0`, and `κ > 0`,
`ω ^ (γ₂ / γ₁) ≤ (γ₂ / γ₁) * κ ^ ((γ₂ - γ₁) / γ₁) * ω + ((γ₁ - γ₂) / γ₁) * κ ^ (γ₂ / γ₁)`. -/
theorem zhao_rpow_le {ω γ₁ γ₂ κ : ℝ} (hω : 0 ≤ ω) (hγ₂ : 0 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁)
    (hγ₁ : γ₁ ≠ 0) (hκ : 0 < κ) :
    ω ^ (γ₂ / γ₁) ≤
      (γ₂ / γ₁) * κ ^ ((γ₂ - γ₁) / γ₁) * ω + ((γ₁ - γ₂) / γ₁) * κ ^ (γ₂ / γ₁) := by
  rcases hγ₂.eq_or_lt with rfl | hγ₂_pos
  · simp [div_self hγ₁]
  rcases hγ₁₂.eq_or_lt with rfl | hγ₂_lt
  · simp [div_self hγ₁]
  have hp : 1 < γ₁ / γ₂ := (one_lt_div hγ₂_pos).mpr hγ₂_lt
  have hpq : (γ₁ / γ₂).HolderConjugate ((γ₁ / γ₂).conjExponent) :=
    Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < (γ₁ / γ₂).conjExponent := hpq.symm.pos
  have hq_eq : (γ₁ / γ₂).conjExponent = γ₁ / (γ₁ - γ₂) := by
    have hinv := hpq.inv_add_inv_eq_one
    have hdiff : γ₁ - γ₂ ≠ 0 := (sub_pos.mpr hγ₂_lt).ne'
    field_simp [hγ₁, hγ₂_pos.ne', hq_pos.ne', hdiff] at hinv ⊢
    linarith
  rw [hq_eq] at hpq
  have ha : 0 ≤ (ω / κ) ^ (γ₂ / γ₁) := Real.rpow_nonneg (div_nonneg hω hκ.le) _
  have hy := Real.young_inequality_of_nonneg ha zero_le_one hpq
  rw [mul_one, Real.one_rpow, ← Real.rpow_mul (div_nonneg hω hκ.le)] at hy
  have hexp : (γ₂ / γ₁) * (γ₁ / γ₂) = 1 := by field_simp [hγ₁, hγ₂_pos.ne']
  rw [hexp, Real.rpow_one] at hy
  have hκ_pow : 0 < κ ^ (γ₂ / γ₁) := Real.rpow_pos_of_pos hκ _
  have hy' := mul_le_mul_of_nonneg_left hy hκ_pow.le
  have hlhs : κ ^ (γ₂ / γ₁) * (ω / κ) ^ (γ₂ / γ₁) = ω ^ (γ₂ / γ₁) := by
    rw [← Real.mul_rpow hκ.le (div_nonneg hω hκ.le), mul_div_cancel₀ ω hκ.ne']
  rw [hlhs, mul_add] at hy'
  have ht1 : κ ^ (γ₂ / γ₁) * ((ω / κ) / (γ₁ / γ₂)) =
      (γ₂ / γ₁) * κ ^ ((γ₂ - γ₁) / γ₁) * ω := by
    have hsplit : κ ^ ((γ₂ - γ₁) / γ₁) = κ ^ (γ₂ / γ₁) * κ ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hκ]
      congr 1
      field_simp [hγ₁]
      ring
    rw [hsplit, Real.rpow_neg_one]
    field_simp [hγ₁, hγ₂_pos.ne', hκ.ne']
  have ht2 : κ ^ (γ₂ / γ₁) * (1 / (γ₁ / (γ₁ - γ₂))) =
      ((γ₁ - γ₂) / γ₁) * κ ^ (γ₂ / γ₁) := by
    field_simp [hγ₁, (sub_pos.mpr hγ₂_lt).ne']
  rw [ht1, ht2] at hy'
  exact hy'

lemma rpow_inv_le_zeta1_zeta2 {ω γ₁ κ : ℝ} (hω : 0 ≤ ω) (hγ₁ : 1 ≤ γ₁) (hκ : 0 < κ) :
    ω ^ (1 / γ₁) ≤ zeta1 γ₁ κ * ω + zeta2 γ₁ κ :=
  zhao_rpow_le hω zero_le_one hγ₁ (zero_lt_one.trans_le hγ₁).ne' hκ

lemma rpow_div_le_zeta3_zeta4 {ω γ₁ γ₂ κ : ℝ} (hω : 0 ≤ ω) (hγ₂ : 0 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁)
    (hγ₁ : γ₁ ≠ 0) (hκ : 0 < κ) :
    ω ^ (γ₂ / γ₁) ≤ zeta3 γ₁ γ₂ κ * ω + zeta4 γ₁ γ₂ κ :=
  zhao_rpow_le hω hγ₂ hγ₁₂ hγ₁ hκ

lemma rpow_inv_le_zeta5_zeta6 {ω γ₃ κ : ℝ} (hω : 0 ≤ ω) (hγ₃ : 1 ≤ γ₃) (hκ : 0 < κ) :
    ω ^ (1 / γ₃) ≤ zeta5 γ₃ κ * ω + zeta6 γ₃ κ :=
  zhao_rpow_le hω zero_le_one hγ₃ (zero_lt_one.trans_le hγ₃).ne' hκ

lemma rpow_div_le_zeta7_zeta8 {ω γ₁ γ₄ κ : ℝ} (hω : 0 ≤ ω) (hγ₄ : 0 ≤ γ₄) (hγ₁₄ : γ₄ ≤ γ₁)
    (hγ₁ : γ₁ ≠ 0) (hκ : 0 < κ) :
    ω ^ (γ₄ / γ₁) ≤ zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * ω := by
  have h := zhao_rpow_le hω hγ₄ hγ₁₄ hγ₁ hκ
  rw [zeta7_def, zeta8_def]
  linarith

lemma rpow_inv_le_zeta9_zeta10 {ω γ₂ κ : ℝ} (hω : 0 ≤ ω) (hγ₂ : 1 ≤ γ₂) (hκ : 0 < κ) :
    ω ^ (1 / γ₂) ≤ zeta9 γ₂ κ * ω + zeta10 γ₂ κ :=
  zhao_rpow_le hω zero_le_one hγ₂ (zero_lt_one.trans_le hγ₂).ne' hκ

lemma one_le_zeta7_add_zeta8_mul {a₀ γ₁ γ₄ κ : ℝ} (ha₀ : 1 ≤ a₀) (hγ₄ : 0 < γ₄)
    (hγ₁₄ : γ₄ ≤ γ₁) (hκ : 0 < κ) :
    1 ≤ zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a₀ := by
  have h1 : (1 : ℝ) ≤ zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * 1 := by
    simpa [Real.one_rpow] using rpow_div_le_zeta7_zeta8 zero_le_one hγ₄.le hγ₁₄
      (hγ₄.trans_le hγ₁₄).ne' hκ
  have h8 : 0 ≤ zeta8 γ₁ γ₄ κ := (zeta8_pos (hγ₄.trans_le hγ₁₄) hγ₄ hκ).le
  nlinarith

end PowerInequalities

/-! ### 3. Calculus and Differential Inequality Helpers on `[0, ∞)` -/

section CalculusHelpers

lemma hasDerivWithinAt_Ici_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt f (derivWithin f (Ici 0) x) (Ici 0) x :=
  (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt

lemma hasDerivAt_of_contDiffOn_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt f (derivWithin f (Ici 0) x) x :=
  (hasDerivWithinAt_Ici_of_contDiffOn hf hx.le).hasDerivAt (Ici_mem_nhds hx)

lemma continuousOn_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContinuousOn (derivWithin f (Ici 0)) (Ici 0) :=
  hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl

lemma derivWithin_Ici_nonneg_of_monotoneOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hmono : MonotoneOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ derivWithin f (Ici 0) x := by
  have hslope : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope f x y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hxy : x < y := hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hx (hx.trans hxy.le) hxy.le)) (sub_nonneg.mpr hxy.le)
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (derivWithin f (Ici 0) x)) := by
    have hd : HasDerivWithinAt f (derivWithin f (Ici 0) x) (Ioi x) x :=
      (hasDerivWithinAt_Ici_of_contDiffOn hf hx).mono
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))
    simpa using hasDerivWithinAt_iff_tendsto_slope.mp hd
  exact ge_of_tendsto htend hslope

lemma hasDerivWithinAt_integral_comp_Ici {h f : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ θ in (0 : ℝ)..f s, h θ)
      (h (f t) * derivWithin f (Ici 0) t) (Ici 0) t := by
  let hExt : ℝ → ℝ := fun y ↦ h (max y 0)
  have hhExt : Continuous hExt :=
    hh.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
  have hF : ∀ y : ℝ, HasDerivAt (fun z ↦ ∫ θ in (0 : ℝ)..z, hExt θ) (hExt y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hhExt.intervalIntegrable 0 y)
      (hhExt.stronglyMeasurableAtFilter volume (𝓝 y)) hhExt.continuousAt
  have hcomp : HasDerivWithinAt (fun s ↦ ∫ θ in (0 : ℝ)..f s, hExt θ)
      (hExt (f t) * derivWithin f (Ici 0) t) (Ici 0) t :=
    (hF (f t)).comp_hasDerivWithinAt t (hasDerivWithinAt_Ici_of_contDiffOn hf ht)
  have heq : EqOn (fun s ↦ ∫ θ in (0 : ℝ)..f s, hExt θ)
      (fun s ↦ ∫ θ in (0 : ℝ)..f s, h θ) (Ici 0) := fun s hs ↦ by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (hf0 s hs)] at hθ
    simp [hExt, max_eq_left hθ.1]
  have hft : hExt (f t) = h (f t) := by simp [hExt, max_eq_left (hf0 t ht)]
  rw [hft] at hcomp
  exact hcomp.congr heq.symm (heq.symm ht)

lemma hasDerivWithinAt_rpow_Ici {g : ℝ → ℝ} {g' : ℝ} {t p : ℝ}
    (hg : HasDerivWithinAt g g' (Ici 0) t) (hgpos : 0 < g t) :
    HasDerivWithinAt (fun s ↦ (g s) ^ p) (p * (g t) ^ (p - 1) * g') (Ici 0) t := by
  have hrp : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * (g t) ^ (p - 1)) (g t) :=
    Real.hasDerivAt_rpow_const (Or.inl hgpos.ne')
  exact hrp.comp_hasDerivWithinAt t hg

/-- Differential Bellman-Grönwall inequality on `[0, T]`: if `z` is continuous on `[0, T]` with
continuous derivative `z'` on `(0, T)` satisfying `z' s ≤ b s * z s + g s` for `b ≥ 0`, then
`z t ≤ z 0 * exp (∫ s in 0..t, b s) + ∫ s in 0..t, g s * exp (∫ τ in s..t, b τ)`. -/
theorem le_mul_exp_add_integral_of_hasDerivAt_le {z z' b g : ℝ → ℝ} {T : ℝ}
    (hz : ContinuousOn z (Icc 0 T)) (hz' : ContinuousOn z' (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hb₀ : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt z (z' s) s)
    (hineq : ∀ s ∈ Icc 0 T, z' s ≤ b s * z s + g s) :
    ∀ t ∈ Icc 0 T,
      z t ≤ z 0 * Real.exp (∫ s in (0 : ℝ)..t, b s) +
        ∫ s in (0 : ℝ)..t, g s * Real.exp (∫ τ in s..t, b τ) := by
  refine ODE.le_mul_exp_add_integral_of_integral_forcing hz hg hb hb₀ fun t ht ↦ ?_
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hz.mono hsub) (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hz'.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hint_le : (∫ s in (0 : ℝ)..t, z' s) ≤ ∫ s in (0 : ℝ)..t, (b s * z s + g s) :=
    intervalIntegral.integral_mono_on ht.1
      ((hz'.mono hsub).intervalIntegrable_of_Icc ht.1)
      (((hb.mono hsub).mul (hz.mono hsub)).add (hg.mono hsub) |>.intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ hineq s (hsub hs)
  have hadd := intervalIntegral.integral_add
    (((hb.mono hsub).mul (hz.mono hsub)).intervalIntegrable_of_Icc (μ := volume) ht.1)
    ((hg.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1)
  simp only [Pi.mul_apply] at hadd
  rw [hadd] at hint_le
  linarith

end CalculusHelpers

/-! ### 4. Retarded Delay Inverse and Change of Variables on `[0, ∞)` -/

section RetardedInverse

/-- Canonical inverse `f⁻¹` of a delay function `f : ℝ → ℝ` on `[0, ∞)`. -/
@[expose] noncomputable def retardedInv (f : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn f (Ici 0)

theorem retardedInv_def (f : ℝ → ℝ) : retardedInv f = Function.invFunOn f (Ici 0) := rfl

lemma retardedInv_apply_eq {f : ℝ → ℝ} (hf : StrictMonoOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    retardedInv f (f s) = s := by
  have hmem : f s ∈ f '' Ici 0 := ⟨s, hs, rfl⟩
  exact hf.injOn (Function.invFunOn_mem hmem) hs (Function.invFunOn_eq hmem)

lemma retardedInv_mem_Icc {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ θ : ℝ} (hδ : 0 ≤ δ) (hθ : θ ∈ Icc 0 (f δ)) :
    retardedInv f θ ∈ Icc 0 δ := by
  have hivt : Icc (f 0) (f δ) ⊆ f '' Icc 0 δ :=
    intermediate_value_Icc hδ (hf_cont.mono Icc_subset_Ici_self)
  rw [hf0] at hivt
  rcases hivt hθ with ⟨s, hs, rfl⟩
  rw [retardedInv_apply_eq hf_strict hs.1]
  exact hs

lemma continuousOn_retardedInv {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousOn (retardedInv f) (Icc 0 (f δ)) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro C hC
  have hK_comp : IsCompact (C ∩ Icc 0 δ) := isCompact_Icc.inter_left hC
  have himg_closed : IsClosed (f '' (C ∩ Icc 0 δ)) :=
    (hK_comp.image_of_continuousOn
      (hf_cont.mono (inter_subset_right.trans Icc_subset_Ici_self))).isClosed
  have heq : (Icc (0 : ℝ) (f δ)).domRestrict (retardedInv f) ⁻¹' C =
      Subtype.val ⁻¹' (f '' (C ∩ Icc 0 δ)) := by
    ext y
    simp only [domRestrict_apply, mem_preimage, mem_image, mem_inter_iff]
    constructor
    · intro hy
      refine ⟨retardedInv f y.1, ⟨hy, retardedInv_mem_Icc hf_cont hf_strict hf0 hδ y.2⟩, ?_⟩
      have hivt : Icc (f 0) (f δ) ⊆ f '' Icc 0 δ :=
        intermediate_value_Icc hδ (hf_cont.mono Icc_subset_Ici_self)
      rw [hf0] at hivt
      rcases hivt y.2 with ⟨s, hs, hfs⟩
      rw [← hfs, retardedInv_apply_eq hf_strict hs.1]
    · rintro ⟨s, ⟨hsC, hs⟩, hfs⟩
      rwa [← hfs, retardedInv_apply_eq hf_strict hs.1]
  rw [heq]
  exact himg_closed.preimage continuous_subtype_val

/-- Change of variables `θ = f s` on `[0, δ]` in terms of `retardedInv f`:
`∫ s in 0..δ, g s * h (f s) * derivWithin f (Ici 0) s =
  ∫ θ in 0..f δ, g (retardedInv f θ) * h θ`. -/
theorem integral_mul_comp_f_deriv_eq_integral_retardedInv {f g h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hg : ContinuousOn g (Icc 0 δ))
    (hh : ContinuousOn h (Icc 0 (f δ))) :
    (∫ s in (0 : ℝ)..δ, g s * h (f s) * derivWithin f (Ici 0) s) =
      ∫ θ in (0 : ℝ)..f δ, g (retardedInv f θ) * h θ := by
  let G : ℝ → ℝ := fun θ ↦ g (retardedInv f θ) * h θ
  have hf_cont : ContinuousOn f (Ici 0) := hf.continuousOn
  have hG_cont : ContinuousOn G (Icc 0 (f δ)) :=
    (hg.comp (continuousOn_retardedInv hf_cont hf_strict hf0 hδ)
      fun θ hθ ↦ retardedInv_mem_Icc hf_cont hf_strict hf0 hδ hθ).mul hh
  have hG_uIcc : ContinuousOn G (f '' uIcc 0 δ) := by
    refine hG_cont.mono ?_
    rw [uIcc_of_le hδ]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hf0 ▸ hf_strict.monotoneOn self_mem_Ici (Icc_subset_Ici_self hs) hs.1,
      hf_strict.monotoneOn (Icc_subset_Ici_self hs) (Icc_subset_Ici_self ⟨hδ, le_rfl⟩) hs.2⟩
  have hcomp := intervalIntegral.integral_comp_mul_deriv''
    (a := 0) (b := δ) (f := f) (f' := derivWithin f (Ici 0)) (g := G)
    (by rw [uIcc_of_le hδ]; exact hf_cont.mono Icc_subset_Ici_self)
    (fun x hx ↦ by
      rw [min_eq_left hδ, max_eq_right hδ] at hx
      exact (hasDerivAt_of_contDiffOn_Ici hf hx.1).hasDerivWithinAt)
    (by rw [uIcc_of_le hδ]; exact (continuousOn_derivWithin_Ici hf).mono Icc_subset_Ici_self)
    hG_uIcc
  rw [hf0] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hδ] at hs
  simp [G, retardedInv_apply_eq hf_strict hs.1]

end RetardedInverse

end

end Papers.arxiv_2310_06053
