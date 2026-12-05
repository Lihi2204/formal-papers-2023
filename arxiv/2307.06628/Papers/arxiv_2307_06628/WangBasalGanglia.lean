/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06628.KernelComparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cortex–Basal Ganglia Circuit Application (Section 4.1)

Formalization of Section 4.1 ("Modeling feedback projections from cortex on basal ganglia")
of Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`, `main2.tex` lines 493–652, Table 2) under
standard Lean axioms:

1. **Basal-ganglia activation function (`main2.tex` line 496)**:
   `wangSigmoid`, `wangSigmoid_zero`, `wangSigmoid_mem_Ioo`, `wangSigmoid_strictMono`,
   `wangSigmoidDeriv`, `hasDerivAt_wangSigmoid`, `wangSigmoidDeriv_pos_le_one`,
   `wangSigmoid_lipschitz`.
2. **Coupling matrix, Table 2 baseline parameters, and global equilibrium uniqueness**:
   `wangMatrix`, `wangAlpha`, `wangBeta`, `wcCharDet_wangMatrix`, `wangBaselineM`,
   `wangBaselineB`, `wangBaselineP`, `wangBaselineMatrix`, `wangBaselineTauBar`,
   `existsUnique_wangEquilibrium`, `wangBaseline_existsUnique_eq`.
3. **Quadrant, saddle-node immunity, `W_GS = 0` thresholds, and kernel comparison**:
   `wang_alpha_beta_signs`, `wang_W_GS_zero_thresholds`,
   `wang_dirac_lt_weakGamma_and_regain`, and `wangBasalGanglia_witnesses`.

## Source correspondence

- `main2.tex` lines 493–652.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter Matrix MeasureTheory Set Topology

/-! ### 1. Wang Sigmoidal Activation Function (`main2.tex` line 496) -/

/-- Sigmoidal activation function `F_j(u) = M / (1 + (M / B - 1) * exp (-4 * u / M))`
used in the cortex–basal ganglia model (`main2.tex` line 496). -/
@[expose] noncomputable def wangSigmoid (M B u : ℝ) : ℝ :=
  M / (1 + (M / B - 1) * Real.exp (-4 * u / M))

/-- Definitional unfolding of `wangSigmoid`. -/
lemma wangSigmoid_def (M B u : ℝ) :
    wangSigmoid M B u = M / (1 + (M / B - 1) * Real.exp (-4 * u / M)) := rfl

/-- Pointwise evaluation of `wangSigmoid`. -/
lemma wangSigmoid_apply (M B u : ℝ) :
    wangSigmoid M B u = M / (1 + (M / B - 1) * Real.exp (-4 * u / M)) := rfl

/-- Baseline intercept `wangSigmoid M B 0 = B` when `0 < B` and `M ≠ 0`. -/
@[simp] lemma wangSigmoid_zero {M B : ℝ} (hB : 0 < B) (hM : M ≠ 0) :
    wangSigmoid M B 0 = B := by
  rw [wangSigmoid_apply, mul_zero, zero_div, Real.exp_zero, mul_one, add_sub_cancel]
  field_simp [hB.ne', hM]

private lemma wangSigmoid_denom_gt_one {M B : ℝ} (hB : 0 < B) (hM : B < M) (u : ℝ) :
    1 < 1 + (M / B - 1) * Real.exp (-4 * u / M) := by
  have hc : 0 < M / B - 1 := sub_pos.mpr ((one_lt_div hB).mpr hM)
  linarith [mul_pos hc (Real.exp_pos (-4 * u / M))]

/-- Range containment `0 < wangSigmoid M B u < M` whenever `0 < B < M`. -/
theorem wangSigmoid_mem_Ioo {M B : ℝ} (hB : 0 < B) (hM : B < M) (u : ℝ) :
    wangSigmoid M B u ∈ Ioo 0 M := by
  have hM0 : 0 < M := hB.trans hM
  have hden := wangSigmoid_denom_gt_one hB hM u
  exact ⟨div_pos hM0 (zero_lt_one.trans hden), (div_lt_iff₀ (zero_lt_one.trans hden)).mpr
    (lt_mul_of_one_lt_right hM0 hden)⟩

/-- Strict monotonicity of `wangSigmoid M B` whenever `0 < B < M`. -/
theorem wangSigmoid_strictMono {M B : ℝ} (hB : 0 < B) (hM : B < M) :
    StrictMono (wangSigmoid M B) := by
  intro u v huv
  have hM0 : 0 < M := hB.trans hM
  have hc : 0 < M / B - 1 := sub_pos.mpr ((one_lt_div hB).mpr hM)
  have hexp : Real.exp (-4 * v / M) < Real.exp (-4 * u / M) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hM0)
  have hden_v : 0 < 1 + (M / B - 1) * Real.exp (-4 * v / M) :=
    zero_lt_one.trans (wangSigmoid_denom_gt_one hB hM v)
  have hden_lt : 1 + (M / B - 1) * Real.exp (-4 * v / M) <
      1 + (M / B - 1) * Real.exp (-4 * u / M) := by nlinarith
  exact div_lt_div_of_pos_left hM0 hden_v hden_lt

/-- Explicit derivative `4 * F(u) * (M - F(u)) / M²` of `wangSigmoid M B`. -/
@[expose] noncomputable def wangSigmoidDeriv (M B u : ℝ) : ℝ :=
  4 * wangSigmoid M B u * (M - wangSigmoid M B u) / M ^ 2

/-- Definitional unfolding of `wangSigmoidDeriv`. -/
lemma wangSigmoidDeriv_def (M B u : ℝ) :
    wangSigmoidDeriv M B u = 4 * wangSigmoid M B u * (M - wangSigmoid M B u) / M ^ 2 := rfl

/-- Pointwise evaluation of `wangSigmoidDeriv`. -/
lemma wangSigmoidDeriv_apply (M B u : ℝ) :
    wangSigmoidDeriv M B u = 4 * wangSigmoid M B u * (M - wangSigmoid M B u) / M ^ 2 := rfl

/-- Differentiability of `wangSigmoid M B` with `HasDerivAt` for `0 < B < M`. -/
theorem hasDerivAt_wangSigmoid {M B : ℝ} (hB : 0 < B) (hM : B < M) (u : ℝ) :
    HasDerivAt (wangSigmoid M B) (wangSigmoidDeriv M B u) u := by
  have hM0 : 0 < M := hB.trans hM
  have hden_pos : 0 < 1 + (M / B - 1) * Real.exp (-4 * u / M) :=
    zero_lt_one.trans (wangSigmoid_denom_gt_one hB hM u)
  have hlin : HasDerivAt (fun t : ℝ ↦ -4 * t / M) (-4 / M) u := by
    simpa [id_eq] using (((hasDerivAt_id u).const_mul (-4 : ℝ)).div_const M)
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ 1 + (M / B - 1) * Real.exp (-4 * t / M))
      ((M / B - 1) * (Real.exp (-4 * u / M) * (-4 / M))) u :=
    (hlin.exp.const_mul (M / B - 1)).const_add 1
  have hinv := (hden_deriv.inv hden_pos.ne').const_mul M
  have hfun : (fun t : ℝ ↦ M * (1 + (M / B - 1) * Real.exp (-4 * t / M))⁻¹) =
      wangSigmoid M B := by
    ext t; simp [wangSigmoid_apply, div_eq_mul_inv]
  change HasDerivAt (fun t : ℝ ↦ M * (1 + (M / B - 1) * Real.exp (-4 * t / M))⁻¹) _ u at hinv
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  rw [wangSigmoidDeriv_apply, wangSigmoid_apply]
  field_simp [hM0.ne', hden_pos.ne']; ring

/-- Continuity of `wangSigmoid M B` whenever `0 < B < M`. -/
theorem wangSigmoid_continuous {M B : ℝ} (hB : 0 < B) (hM : B < M) :
    Continuous (wangSigmoid M B) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_wangSigmoid hB hM u).continuousAt

/-- Derivative bounds `0 < wangSigmoidDeriv M B u ≤ 1` for `0 < B < M`. -/
theorem wangSigmoidDeriv_pos_le_one {M B : ℝ} (hB : 0 < B) (hM : B < M) (u : ℝ) :
    0 < wangSigmoidDeriv M B u ∧ wangSigmoidDeriv M B u ≤ 1 := by
  have hM0 : 0 < M := hB.trans hM
  obtain ⟨hpos, hlt⟩ := wangSigmoid_mem_Ioo hB hM u
  refine ⟨by rw [wangSigmoidDeriv_apply]; exact div_pos (by nlinarith) (sq_pos_of_pos hM0), ?_⟩
  rw [wangSigmoidDeriv_apply, div_le_one (sq_pos_of_pos hM0)]
  nlinarith [sq_nonneg (M - 2 * wangSigmoid M B u)]

/-- `1`-Lipschitz property `|wangSigmoid M B u - wangSigmoid M B v| ≤ |u - v|` for `0 < B < M`. -/
theorem wangSigmoid_lipschitz {M B : ℝ} (hB : 0 < B) (hM : B < M) (u v : ℝ) :
    |wangSigmoid M B u - wangSigmoid M B v| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (wangSigmoid M B u)]
    exact this v u (le_of_not_ge huv)
  have hbound : ∀ x ∈ Ico u v, ‖wangSigmoidDeriv M B x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    obtain ⟨h0, h1⟩ := wangSigmoidDeriv_pos_le_one hB hM x
    rwa [Real.norm_of_nonneg h0.le]
  have hle := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (hasDerivAt_wangSigmoid hB hM x).hasDerivWithinAt) hbound v (right_mem_Icc.mpr huv)
  rw [Real.norm_eq_abs, one_mul, abs_sub_comm (wangSigmoid M B v)] at hle
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
  exact hle

/-! ### 2. Cortex–Basal Ganglia Matrix, Table 2 Parameters, and Equilibrium Uniqueness -/

/-- Coupling matrix of the cortex–basal ganglia circuit (`main2.tex` Section 4.1, Table 2) with
`X = (S, G, E, I)` as `(E₁, I₁, E₂, I₂)`. -/
@[expose] def wangMatrix (W_GS W_SG W_CS W_SC W_CC : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  schemeAMatrix (-W_GS) W_SG (-W_CC) W_CC W_CS (-W_SC)

/-- Characteristic coefficient `α` for the cortex–basal ganglia circuit. -/
@[expose] def wangAlpha (φ1 φ2 φ3 φ4 W_GS W_SG W_CS W_SC W_CC : ℝ) : ℝ :=
  -(φ3 * φ4 * W_CC ^ 2 + φ1 * φ3 * W_CS * W_SC + φ1 * φ2 * W_GS * W_SG)

/-- Characteristic coefficient `β` for the cortex–basal ganglia circuit. -/
@[expose] def wangBeta (φ1 φ2 φ3 φ4 W_GS W_SG W_CC : ℝ) : ℝ :=
  φ1 * φ2 * φ3 * φ4 * W_GS * W_SG * W_CC ^ 2

/-- Definitional unfolding of `wangAlpha`. -/
lemma wangAlpha_def (φ1 φ2 φ3 φ4 W_GS W_SG W_CS W_SC W_CC : ℝ) :
    wangAlpha φ1 φ2 φ3 φ4 W_GS W_SG W_CS W_SC W_CC =
      -(φ3 * φ4 * W_CC ^ 2 + φ1 * φ3 * W_CS * W_SC + φ1 * φ2 * W_GS * W_SG) := rfl

/-- Definitional unfolding of `wangBeta`. -/
lemma wangBeta_def (φ1 φ2 φ3 φ4 W_GS W_SG W_CC : ℝ) :
    wangBeta φ1 φ2 φ3 φ4 W_GS W_SG W_CC = φ1 * φ2 * φ3 * φ4 * W_GS * W_SG * W_CC ^ 2 := rfl

/-- Exact characteristic determinant reduction for the Wang basal ganglia matrix. -/
theorem wcCharDet_wangMatrix (τbar : ℝ) (φ : Fin 4 → ℝ) (W_GS W_SG W_CS W_SC W_CC : ℝ)
    (H z : ℂ) :
    wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ H z =
      wcReducedCharExpr τbar
        (wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CS W_SC W_CC)
        (wangBeta (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CC) H z := by
  rw [wangMatrix, wcCharDet_schemeA]
  congr 2 <;> simp [schemeAAlpha_def, schemeABeta_def, wangAlpha_def, wangBeta_def] <;> ring

/-- Baseline maximum firing rates `M = (M_S, M_G, M_E, M_I)` from Table 2. -/
@[expose] def wangBaselineM : Fin 4 → ℝ := ![300, 400, 71.77, 277.39]

/-- Baseline intercepts `B = (B_S, B_G, B_E, B_I)` from Table 2. -/
@[expose] def wangBaselineB : Fin 4 → ℝ := ![17, 75, 3.62, 9.87]

/-- Baseline external inputs `P = (0, Str, CIN, 0)` (`Str = 40.51`, `CIN = 172.18`) from
Table 2. -/
@[expose] def wangBaselineP : Fin 4 → ℝ := ![0, 40.51, 172.18, 0]

/-- Baseline coupling matrix from Table 2 (`W_GS = 4.87`, `W_SG = 2.56`, `W_CS = 6.60`,
`W_SC = 2.58`, `W_CC = 1.56`). -/
@[expose] def wangBaselineMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  wangMatrix 4.87 2.56 6.60 2.58 1.56

/-- Baseline membrane time constant `τbar = 15` ms from Table 2. -/
@[expose] def wangBaselineTauBar : ℝ := 15

private lemma wangMatrix_mulVec_eq (W_GS W_SG W_CS W_SC W_CC : ℝ) (x : Fin 4 → ℝ) :
    (wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ x) 0 = -W_GS * x 1 + W_CS * x 2 ∧
    (wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ x) 1 = W_SG * x 0 ∧
    (wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ x) 2 = -W_SC * x 0 + (-W_CC) * x 3 ∧
    (wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ x) 3 = W_CC * x 2 := by
  simp only [wangMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 * x 0 + (-W_GS) * x 1 + W_CS * x 2 + 0 * x 3 = -W_GS * x 1 + W_CS * x 2; ring
  · change W_SG * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = W_SG * x 0; ring
  · change (-W_SC) * x 0 + 0 * x 1 + 0 * x 2 + (-W_CC) * x 3 = -W_SC * x 0 + (-W_CC) * x 3; ring
  · change 0 * x 0 + 0 * x 1 + W_CC * x 2 + 0 * x 3 = W_CC * x 2; ring

/-- **Global existence and uniqueness of equilibria** for the cortex–basal ganglia model across
all nonnegative coupling weights, all external inputs `P`, and all `0 < B_j < M_j`. -/
theorem existsUnique_wangEquilibrium {M B P : Fin 4 → ℝ}
    (hB : ∀ j : Fin 4, 0 < B j) (hM : ∀ j : Fin 4, B j < M j)
    {W_GS W_SG W_CS W_SC W_CC : ℝ}
    (hGS : 0 ≤ W_GS) (hSG : 0 ≤ W_SG) (hCS : 0 ≤ W_CS) (hSC : 0 ≤ W_SC) (hCC : 0 ≤ W_CC) :
    ∃! xStar : Fin 4 → ℝ,
      IsWcEquilibrium (fun j ↦ wangSigmoid (M j) (B j))
        (wangMatrix W_GS W_SG W_CS W_SC W_CC) P xStar := by
  let F : Fin 4 → ℝ → ℝ := fun j ↦ wangSigmoid (M j) (B j)
  let C := wangMatrix W_GS W_SG W_CS W_SC W_CC
  have hF_rng : ∀ j u, F j u ∈ Ioo 0 (M j) := fun j u ↦ wangSigmoid_mem_Ioo (hB j) (hM j) u
  have hF_mono : ∀ j, StrictMono (F j) := fun j ↦ wangSigmoid_strictMono (hB j) (hM j)
  have hF_cont : ∀ j, Continuous (F j) := fun j ↦ wangSigmoid_continuous (hB j) (hM j)
  have hF_lip : ∀ j u v, |F j u - F j v| ≤ |u - v| := fun j ↦ wangSigmoid_lipschitz (hB j) (hM j)
  have he_ex : ∀ s : ℝ, ∃! e : ℝ, e = F 2 (-W_SC * s - W_CC * F 3 (W_CC * e + P 3) + P 2) := by
    intro s
    let he : ℝ → ℝ := fun e ↦ e - F 2 (-W_SC * s - W_CC * F 3 (W_CC * e + P 3) + P 2)
    have he_cont : Continuous he :=
      continuous_id.sub ((hF_cont 2).comp ((continuous_const.sub (continuous_const.mul
        ((hF_cont 3).comp ((continuous_const.mul continuous_id).add continuous_const)))).add
        continuous_const))
    have he_mono : StrictMono he := fun e₁ e₂ h12 ↦ by
      have h3 : F 3 (W_CC * e₁ + P 3) ≤ F 3 (W_CC * e₂ + P 3) :=
        (hF_mono 3).monotone (by nlinarith)
      have h2 : F 2 (-W_SC * s - W_CC * F 3 (W_CC * e₂ + P 3) + P 2) ≤
          F 2 (-W_SC * s - W_CC * F 3 (W_CC * e₁ + P 3) + P 2) :=
        (hF_mono 2).monotone (by nlinarith)
      dsimp only [he]; linarith
    have he0 : he 0 ≤ 0 := by
      dsimp only [he]; linarith [(hF_rng 2 (-W_SC * s - W_CC * F 3 (W_CC * 0 + P 3) + P 2)).1]
    have heM : 0 ≤ he (M 2) := by
      dsimp only [he]
      linarith [(hF_rng 2 (-W_SC * s - W_CC * F 3 (W_CC * M 2 + P 3) + P 2)).2]
    have hM2_nn : 0 ≤ M 2 := (hB 2).le.trans (hM 2).le
    obtain ⟨e, _, hee⟩ := intermediate_value_Icc hM2_nn he_cont.continuousOn ⟨he0, heM⟩
    refine ⟨e, sub_eq_zero.mp hee, fun e' he' ↦ he_mono.injective ?_⟩
    rw [hee, show he e' = 0 from sub_eq_zero.mpr he']
  choose eStar heStar_eq heStar_uniq using he_ex
  have heStar_anti : ∀ s₁ s₂, s₁ ≤ s₂ → eStar s₂ ≤ eStar s₁ := fun s₁ s₂ hs ↦ by
    by_contra hlt; push Not at hlt
    have h3 : F 3 (W_CC * eStar s₁ + P 3) ≤ F 3 (W_CC * eStar s₂ + P 3) :=
      (hF_mono 3).monotone (by nlinarith)
    have h2 : F 2 (-W_SC * s₂ - W_CC * F 3 (W_CC * eStar s₂ + P 3) + P 2) ≤
        F 2 (-W_SC * s₁ - W_CC * F 3 (W_CC * eStar s₁ + P 3) + P 2) :=
      (hF_mono 2).monotone (by nlinarith)
    rw [← heStar_eq s₂, ← heStar_eq s₁] at h2; linarith
  have heStar_lip : ∀ s₁ s₂, |eStar s₁ - eStar s₂| ≤ W_SC * |s₁ - s₂| := by
    have hstep : ∀ s₁ s₂, s₁ ≤ s₂ → |eStar s₁ - eStar s₂| ≤ W_SC * |s₁ - s₂| := fun s₁ s₂ hs ↦ by
      have hge := heStar_anti s₁ s₂ hs
      have h3 : F 3 (W_CC * eStar s₂ + P 3) ≤ F 3 (W_CC * eStar s₁ + P 3) :=
        (hF_mono 3).monotone (by nlinarith)
      let u₁ : ℝ := -W_SC * s₁ - W_CC * F 3 (W_CC * eStar s₁ + P 3) + P 2
      let u₂ : ℝ := -W_SC * s₂ - W_CC * F 3 (W_CC * eStar s₂ + P 3) + P 2
      let u' : ℝ := -W_SC * s₁ - W_CC * F 3 (W_CC * eStar s₂ + P 3) + P 2
      have hu1_le : u₁ ≤ u' := by dsimp only [u₁, u']; nlinarith
      have hu2_le : u₂ ≤ u' := by dsimp only [u₂, u']; nlinarith
      have hF_le : F 2 u₁ ≤ F 2 u' := (hF_mono 2).monotone hu1_le
      have hsub : eStar s₁ - eStar s₂ ≤ F 2 u' - F 2 u₂ := by
        rw [heStar_eq s₁, heStar_eq s₂]; exact sub_le_sub_right hF_le _
      have hlip : F 2 u' - F 2 u₂ ≤ W_SC * (s₂ - s₁) := by
        have h1 := (abs_le.mp (hF_lip 2 u' u₂)).2
        rw [abs_of_nonneg (sub_nonneg.mpr hu2_le)] at h1
        have hu_eq : u' - u₂ = W_SC * (s₂ - s₁) := by dsimp only [u', u₂]; ring
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_sub_comm s₁ s₂,
        abs_of_nonneg (sub_nonneg.mpr hs)]
      exact hsub.trans hlip
    intro s₁ s₂
    rcases le_total s₁ s₂ with hs | hs
    · exact hstep s₁ s₂ hs
    · rw [abs_sub_comm (eStar s₁), abs_sub_comm s₁ s₂]; exact hstep s₂ s₁ hs
  have heStar_cont : Continuous eStar := Metric.continuous_iff.mpr fun s ε hε ↦ by
    refine ⟨ε / (W_SC + 1), div_pos hε (by linarith), fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    calc |eStar t - eStar s| ≤ W_SC * |t - s| := heStar_lip t s
      _ < (W_SC + 1) * (ε / (W_SC + 1)) := by
          rcases eq_or_lt_of_le (abs_nonneg (t - s)) with h0 | hpos
          · rw [← h0, mul_zero]; exact mul_pos (by linarith) (div_pos hε (by linarith))
          · exact mul_lt_mul' (by linarith) ht (abs_nonneg _) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : W_SC + 1 ≠ 0)
  let hs_fn : ℝ → ℝ := fun s ↦ s - F 0 (-W_GS * F 1 (W_SG * s + P 1) + W_CS * eStar s + P 0)
  have hs_cont : Continuous hs_fn :=
    continuous_id.sub ((hF_cont 0).comp (((continuous_const.mul
      ((hF_cont 1).comp ((continuous_const.mul continuous_id).add continuous_const))).add
      (continuous_const.mul heStar_cont)).add continuous_const))
  have hs_mono : StrictMono hs_fn := fun s₁ s₂ hs ↦ by
    have h1 : F 1 (W_SG * s₁ + P 1) ≤ F 1 (W_SG * s₂ + P 1) := (hF_mono 1).monotone (by nlinarith)
    have he : eStar s₂ ≤ eStar s₁ := heStar_anti s₁ s₂ hs.le
    have h0 : F 0 (-W_GS * F 1 (W_SG * s₂ + P 1) + W_CS * eStar s₂ + P 0) ≤
        F 0 (-W_GS * F 1 (W_SG * s₁ + P 1) + W_CS * eStar s₁ + P 0) :=
      (hF_mono 0).monotone (by nlinarith)
    dsimp only [hs_fn]; linarith
  have hs0 : hs_fn 0 ≤ 0 := by
    dsimp only [hs_fn]
    linarith [(hF_rng 0 (-W_GS * F 1 (W_SG * 0 + P 1) + W_CS * eStar 0 + P 0)).1]
  have hsM : 0 ≤ hs_fn (M 0) := by
    dsimp only [hs_fn]
    linarith [(hF_rng 0 (-W_GS * F 1 (W_SG * M 0 + P 1) + W_CS * eStar (M 0) + P 0)).2]
  obtain ⟨sStar, _, hs_eq⟩ :=
    intermediate_value_Icc ((hB 0).le.trans (hM 0).le) hs_cont.continuousOn ⟨hs0, hsM⟩
  have hsStar_eq : sStar = F 0 (-W_GS * F 1 (W_SG * sStar + P 1) + W_CS * eStar sStar + P 0) :=
    sub_eq_zero.mp hs_eq
  let xStar : Fin 4 → ℝ :=
    ![sStar, F 1 (W_SG * sStar + P 1), eStar sStar, F 3 (W_CC * eStar sStar + P 3)]
  have hmul := wangMatrix_mulVec_eq W_GS W_SG W_CS W_SC W_CC
  refine ⟨xStar, ?_, ?_⟩
  · dsimp only; rw [isWcEquilibrium_iff]; intro j
    obtain ⟨hm0, hm1, hm2, hm3⟩ := hmul xStar
    fin_cases j
    · change F 0 ((C *ᵥ xStar) 0 + P 0) = sStar; rw [hm0]; exact hsStar_eq.symm
    · change F 1 ((C *ᵥ xStar) 1 + P 1) = F 1 (W_SG * sStar + P 1); rw [hm1]; rfl
    · change F 2 ((C *ᵥ xStar) 2 + P 2) = eStar sStar
      rw [hm2, show -W_SC * xStar 0 + -W_CC * xStar 3 + P 2 =
          -W_SC * sStar - W_CC * F 3 (W_CC * eStar sStar + P 3) + P 2 by dsimp [xStar]; ring]
      exact (heStar_eq sStar).symm
    · change F 3 ((C *ᵥ xStar) 3 + P 3) = F 3 (W_CC * eStar sStar + P 3); rw [hm3]; rfl
  · intro y hy; rw [isWcEquilibrium_iff] at hy
    obtain ⟨hy0, hy1, hy2, hy3⟩ := hmul y
    have hy3' : y 3 = F 3 (W_CC * y 2 + P 3) := by rw [← hy3]; exact (hy 3).symm
    have hy2' : y 2 = eStar (y 0) := heStar_uniq (y 0) (y 2) (by
      dsimp only
      rw [← hy3', show -W_SC * y 0 - W_CC * y 3 + P 2 = (C *ᵥ y) 2 + P 2 by rw [hy2]; ring]
      exact (hy 2).symm)
    have hy1' : y 1 = F 1 (W_SG * y 0 + P 1) := by rw [← hy1]; exact (hy 1).symm
    have hy0_eq : y 0 = sStar := hs_mono.injective (by
      have hz : hs_fn (y 0) = 0 := sub_eq_zero.mpr (by
        rw [← hy1', ← hy2', show -W_GS * y 1 + W_CS * y 2 + P 0 = (C *ᵥ y) 0 + P 0 by rw [hy0]]
        exact (hy 0).symm)
      rw [hz, hs_eq])
    ext j; fin_cases j
    · exact hy0_eq
    · change y 1 = F 1 (W_SG * sStar + P 1); rw [hy1', hy0_eq]
    · change y 2 = eStar sStar; rw [hy2', hy0_eq]
    · change y 3 = F 3 (W_CC * eStar sStar + P 3); rw [hy3', hy2', hy0_eq]

/-- Baseline Table 2 parameters satisfy `0 < B_j < M_j`, positive time constant, and admit a
unique equilibrium. -/
theorem wangBaseline_existsUnique_eq :
    (∀ j : Fin 4, 0 < wangBaselineB j ∧ wangBaselineB j < wangBaselineM j) ∧
      0 < wangBaselineTauBar ∧
      ∃! xStar : Fin 4 → ℝ,
        IsWcEquilibrium (fun j ↦ wangSigmoid (wangBaselineM j) (wangBaselineB j))
          wangBaselineMatrix wangBaselineP xStar := by
  have hBM : ∀ j : Fin 4, 0 < wangBaselineB j ∧ wangBaselineB j < wangBaselineM j := fun j ↦ by
    fin_cases j <;> simp [wangBaselineB, wangBaselineM] <;> norm_num
  refine ⟨hBM, by rw [wangBaselineTauBar]; norm_num, ?_⟩
  exact existsUnique_wangEquilibrium (fun j ↦ (hBM j).1) (fun j ↦ (hBM j).2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Quadrant Sign Properties, `W_GS = 0` Thresholds, and Kernel Comparison -/

/-- Quadrant signs, saddle-node safety (`β > α - 1`), and simplified no-delay stability condition
for the cortex–basal ganglia network. -/
theorem wang_alpha_beta_signs {φ1 φ2 φ3 φ4 W_GS W_SG W_CS W_SC W_CC : ℝ}
    (hφ1 : 0 < φ1) (hφ2 : 0 < φ2) (hφ3 : 0 < φ3) (hφ4 : 0 < φ4)
    (hGS : 0 ≤ W_GS) (hSG : 0 ≤ W_SG) (hCS : 0 ≤ W_CS) (hSC : 0 ≤ W_SC) :
    let α := wangAlpha φ1 φ2 φ3 φ4 W_GS W_SG W_CS W_SC W_CC
    let β := wangBeta φ1 φ2 φ3 φ4 W_GS W_SG W_CC
    α ≤ 0 ∧ 0 ≤ β ∧ α - 1 < β ∧
      ((0 < W_CC ∨ (0 < W_GS ∧ 0 < W_SG) ∨ (0 < W_CS ∧ 0 < W_SC)) → α < 0) ∧
      ((0 < W_GS ∧ 0 < W_SG ∧ 0 < W_CC) → 0 < β) ∧
      (inNoDelayStabilityRegion α β ↔ β < (α - 4) ^ 2 / 4) := by
  intro α β
  have hα_val : α = -(φ3 * φ4 * W_CC ^ 2 + φ1 * φ3 * W_CS * W_SC + φ1 * φ2 * W_GS * W_SG) := rfl
  have hβ_val : β = φ1 * φ2 * φ3 * φ4 * W_GS * W_SG * W_CC ^ 2 := rfl
  have h1 : 0 ≤ φ3 * φ4 * W_CC ^ 2 := by positivity
  have h2 : 0 ≤ φ1 * φ3 * W_CS * W_SC := by positivity
  have h3 : 0 ≤ φ1 * φ2 * W_GS * W_SG := by positivity
  have hα : α ≤ 0 := by linarith
  have hβ : 0 ≤ β := by rw [hβ_val]; positivity
  refine ⟨hα, hβ, by linarith, ?_, ?_, ?_⟩
  · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have : 0 < φ3 * φ4 * W_CC ^ 2 := by positivity
      linarith
    · have : 0 < φ1 * φ2 * W_GS * W_SG := by positivity
      linarith
    · have : 0 < φ1 * φ3 * W_CS * W_SC := by positivity
      linarith
  · rintro ⟨ha, hb, hc⟩; rw [hβ_val]; positivity
  · rw [inNoDelayStabilityRegion_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by linarith, by linarith, h⟩⟩

/-- Exact stability boundary thresholds when `W_GS = 0` (`β = 0`). -/
theorem wang_W_GS_zero_thresholds (α : ℝ) :
    (inNoDelayStabilityRegion α 0 ↔ α < 1) ∧
    (inDelayIndepRegion α 0 ↔ -1 < α ∧ α < 1) ∧
    (inDiracRegion α 0 ↔ -1 ≤ α ∧ α < 1) ∧
    (inWeakGammaRegion α 0 ↔ -4 < α ∧ α < 1) := by
  have hS : inNoDelayStabilityRegion α 0 ↔ α < 1 := by
    rw [inNoDelayStabilityRegion_iff]
    exact ⟨fun ⟨_, h2, _⟩ ↦ by linarith,
      fun h ↦ ⟨by linarith, by linarith, by nlinarith⟩⟩
  have hR : inDelayIndepRegion α 0 ↔ -1 < α ∧ α < 1 := by
    rw [inDelayIndepRegion_iff, sub_lt_zero, abs_lt]; norm_num
  have hD : inDiracRegion α 0 ↔ -1 ≤ α ∧ α < 1 := by
    rw [inDiracRegion_iff, hS]
    by_cases h0 : α = 0
    · subst h0; simp
    · have hpos : 0 < α ^ 2 / 4 := div_pos (sq_pos_of_ne_zero h0) (by norm_num)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.not_ge]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨by linarith, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith, by linarith⟩
  have hG : inWeakGammaRegion α 0 ↔ -4 < α ∧ α < 1 := by
    have hnn : (0 : ℝ) ≤ α ^ 2 / 4 := by positivity
    rw [inWeakGammaRegion_iff, hS, ite_eq_left_iff.mpr fun h ↦ absurd hnn h]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith, by linarith⟩⟩
  exact ⟨hS, hR, hD, hG⟩

/-- **Wang basal ganglia kernel-comparison theorem (`main2.tex` Section 4.1)**: at any equilibrium
whose parameters `(α, β)` lie in `\mathcal{S} \setminus \mathcal{R}_Γ`, the Dirac critical delay
is strictly smaller than the Weak Gamma onset delay, Dirac delays above `τbar * diracCritDelayMin`
stay persistently unstable, and Weak Gamma stays stable on `[0, τbar * weakGammaCritDelayMin)`
and regains stability for `τ > τbar * weakGammaCritDelayMax`. -/
theorem wang_dirac_lt_weakGamma_and_regain {τbar : ℝ} (hτbar : 0 < τbar)
    {M B P xStar φ : Fin 4 → ℝ} {W_GS W_SG W_CS W_SC W_CC : ℝ}
    (hx : IsWcEquilibrium (fun j ↦ wangSigmoid (M j) (B j))
      (wangMatrix W_GS W_SG W_CS W_SC W_CC) P xStar)
    (hφ : ∀ j : Fin 4, φ j = wangSigmoidDeriv (M j) (B j)
      ((wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ xStar) j + P j))
    (hS : inNoDelayStabilityRegion (wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CS W_SC W_CC)
      (wangBeta (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CC))
    (hnot : ¬ inWeakGammaRegion (wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CS W_SC W_CC)
      (wangBeta (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CC)) :
    let α := wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CS W_SC W_CC
    let β := wangBeta (φ 0) (φ 1) (φ 2) (φ 3) W_GS W_SG W_CC
    ((∀ j : Fin 4, 0 < B j ∧ B j < M j) →
      wcNoDelayField τbar (fun j ↦ wangSigmoid (M j) (B j))
        (wangMatrix W_GS W_SG W_CS W_SC W_CC) P xStar = 0 ∧
      HasFDerivAt (wcNoDelayField τbar (fun j ↦ wangSigmoid (M j) (B j))
        (wangMatrix W_GS W_SG W_CS W_SC W_CC) P)
        (LinearMap.toContinuousLinearMap
          (wcJacobian τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ).mulVecLin) xStar ∧
      (wcJacobian τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ).IsHurwitzStable ∧
      (∀ r : ℝ, 0 < r → ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ a > (0 : ℝ),
        ∀ x : ℝ → Fin 4 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (wcNoDelayField τbar
            (fun j ↦ wangSigmoid (M j) (B j))
            (wangMatrix W_GS W_SG W_CS W_SC W_CC) P (x t)) (Set.Ici 0) t) →
          ‖x 0 - xStar‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < r ∧
            ‖x t - xStar‖ ≤ K * Real.exp (-a * t) * ‖x 0 - xStar‖)) ∧
    (τbar * diracCritDelayMin α β < τbar * weakGammaCritDelayMin α β) ∧
    (∀ τ : ℝ, τbar * diracCritDelayMin α β < τ → τ < τbar * weakGammaCritDelayMin α β →
      (∃ z : ℂ, 0 < z.re ∧ wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ
          (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
      (∀ z : ℂ, wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ
          (laplaceTransform (weakGammaMeasure τ) z) z = 0 → z.re < 0)) ∧
    (∀ τ : ℝ, τbar * weakGammaCritDelayMax α β < τ →
      (∃ z : ℂ, 0 < z.re ∧ wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ
          (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
      (∀ z : ℂ, wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ
          (laplaceTransform (weakGammaMeasure τ) z) z = 0 → z.re < 0)) := by
  intro α β
  have hc := thm_dirac_vs_weakGamma_contrast hτbar hS hnot
  have hdet : ∀ H z : ℂ, wcCharDet τbar (wangMatrix W_GS W_SG W_CS W_SC W_CC) φ H z =
      wcReducedCharExpr τbar α β H z := fun H z ↦ wcCharDet_wangMatrix τbar φ _ _ _ _ _ H z
  refine ⟨fun hBM ↦ ?_, hc.1, ?_, ?_⟩
  · have hF : ∀ j : Fin 4, HasDerivAt (fun u ↦ wangSigmoid (M j) (B j) u) (φ j)
        ((wangMatrix W_GS W_SG W_CS W_SC W_CC *ᵥ xStar) j + P j) := fun j ↦ by
      rw [hφ j]; exact hasDerivAt_wangSigmoid (hBM j).1 (hBM j).2 _
    exact ⟨wcNoDelayField_eq_zero_of_isWcEquilibrium hx, hasFDerivAt_wcNoDelayField hF,
      (isHurwitzStable_wcJacobian_iff hτbar hdet).mpr hS,
      fun r hr ↦ thm_noDelay_localExpDecay hτbar hr hx hF hdet hS⟩
  · intro τ hgt hlt
    simpa only [wcCharDet_wangMatrix] using hc.2.1 τ hgt hlt
  · intro τ hgt
    simpa only [wcCharDet_wangMatrix] using hc.2.2 τ hgt

/-- Concrete Wang basal ganglia witnesses:
1. A genuine equilibrium realizing `(α, β) = (-3 / 4, 1 / 8) ∈ \mathcal{R}` (delay-independent
   stability for all delay kernels).
2. A genuine equilibrium realizing `(α, β) = (-5, 1) ∈ \mathcal{S} \setminus \mathcal{R}_Γ`,
   exhibiting Dirac instability where Weak Gamma stays stable or regains stability. -/
theorem wangBasalGanglia_witnesses :
    (∃ (P xStar φ : Fin 4 → ℝ),
      IsWcEquilibrium (fun _ ↦ wangSigmoid 2 1) (wangMatrix (1 / 2) 1 0 0 (1 / 2)) P xStar ∧
      (∀ j : Fin 4, φ j = wangSigmoidDeriv 2 1
        ((wangMatrix (1 / 2) 1 0 0 (1 / 2) *ᵥ xStar) j + P j)) ∧
      wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) (1 / 2) 1 0 0 (1 / 2) = -3 / 4 ∧
      wangBeta (φ 0) (φ 1) (φ 2) (φ 3) (1 / 2) 1 (1 / 2) = 1 / 8 ∧
      inDelayIndepRegion (-3 / 4) (1 / 8) ∧
      ∀ (μ : Measure ℝ), IsDelayKernel μ → ∀ z : ℂ,
        wcCharDet 15 (wangMatrix (1 / 2) 1 0 0 (1 / 2)) φ (laplaceTransform μ z) z = 0 →
          z.re < 0) ∧
    (∃ (P xStar φ : Fin 4 → ℝ),
      IsWcEquilibrium (fun _ ↦ wangSigmoid 2 1) (wangMatrix 1 1 3 1 1) P xStar ∧
      (∀ j : Fin 4, φ j = wangSigmoidDeriv 2 1
        ((wangMatrix 1 1 3 1 1 *ᵥ xStar) j + P j)) ∧
      wangAlpha (φ 0) (φ 1) (φ 2) (φ 3) 1 1 3 1 1 = -5 ∧
      wangBeta (φ 0) (φ 1) (φ 2) (φ 3) 1 1 1 = 1 ∧
      inNoDelayStabilityRegion (-5) 1 ∧ ¬ inWeakGammaRegion (-5) 1 ∧
      diracCritDelayMin (-5) 1 < weakGammaCritDelayMin (-5) 1 ∧
      (∀ τ : ℝ, 15 * weakGammaCritDelayMax (-5) 1 < τ →
        (∃ z : ℂ, 0 < z.re ∧ wcCharDet 15 (wangMatrix 1 1 3 1 1) φ
            (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcCharDet 15 (wangMatrix 1 1 3 1 1) φ
            (laplaceTransform (weakGammaMeasure τ) z) z = 0 → z.re < 0))) := by
  have h10 : wangSigmoid 2 1 0 = 1 := wangSigmoid_zero one_pos (by norm_num)
  have hderiv0 : wangSigmoidDeriv 2 1 0 = 1 := by
    rw [wangSigmoidDeriv_apply, h10]; norm_num
  have mk_witness : ∀ C : Matrix (Fin 4) (Fin 4) ℝ,
      IsWcEquilibrium (fun _ ↦ wangSigmoid 2 1) C (-(C *ᵥ fun _ ↦ 1)) (fun _ ↦ 1) ∧
      (∀ j : Fin 4, (1 : ℝ) = wangSigmoidDeriv 2 1 ((C *ᵥ (fun _ ↦ 1)) j +
        (-(C *ᵥ fun _ ↦ 1)) j)) := fun C ↦ by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [isWcEquilibrium_iff]; intro j
      have harg : (C *ᵥ fun _ ↦ (1 : ℝ)) j + (-(C *ᵥ fun _ ↦ (1 : ℝ))) j = 0 := by simp
      rw [harg, h10]
    · have harg : (C *ᵥ fun _ ↦ (1 : ℝ)) j + (-(C *ᵥ fun _ ↦ (1 : ℝ))) j = 0 := by simp
      rw [harg, hderiv0]
  obtain ⟨heq1, hφ1⟩ := mk_witness (wangMatrix (1 / 2) 1 0 0 (1 / 2))
  have hR : inDelayIndepRegion (-3 / 4 : ℝ) (1 / 8) := by rw [inDelayIndepRegion_iff]; norm_num
  obtain ⟨heq2, hφ2⟩ := mk_witness (wangMatrix 1 1 3 1 1)
  have hS5 : inNoDelayStabilityRegion (-5 : ℝ) 1 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hnot5 : ¬ inWeakGammaRegion (-5 : ℝ) 1 := by
    rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  have hα5 : wangAlpha 1 1 1 1 1 1 3 1 1 = -5 := by simp [wangAlpha_def]; norm_num
  have hβ5 : wangBeta 1 1 1 1 1 1 1 = 1 := by simp [wangBeta_def]
  have hcmp := wang_dirac_lt_weakGamma_and_regain (φ := fun _ ↦ 1)
    (by norm_num : (0 : ℝ) < 15) heq2
    hφ2 (by rw [hα5, hβ5]; exact hS5) (by rw [hα5, hβ5]; exact hnot5)
  refine ⟨⟨-(wangMatrix (1 / 2) 1 0 0 (1 / 2) *ᵥ fun _ ↦ 1), fun _ ↦ 1, fun _ ↦ 1,
      heq1, hφ1, by simp [wangAlpha_def]; norm_num,
      by simp [wangBeta_def]; norm_num, hR, fun μ hμ z hz ↦ ?_⟩,
    ⟨-(wangMatrix 1 1 3 1 1 *ᵥ fun _ ↦ 1), fun _ ↦ 1, fun _ ↦ 1,
      heq2, hφ2, hα5, hβ5, hS5, hnot5, ?_, ?_⟩⟩
  · rw [wcCharDet_wangMatrix] at hz
    have hα : wangAlpha 1 1 1 1 (1 / 2) 1 0 0 (1 / 2) = -3 / 4 := by
      simp [wangAlpha_def]; norm_num
    have hβ : wangBeta 1 1 1 1 (1 / 2) 1 (1 / 2) = 1 / 8 := by simp [wangBeta_def]; norm_num
    rw [hα, hβ] at hz
    exact thm_delayIndep_stability_region hμ (by norm_num) hR z hz
  · have hlt := hcmp.2.1; change (15 : ℝ) * diracCritDelayMin _ _ < _ at hlt
    rw [hα5, hβ5] at hlt; linarith
  · have hreg := hcmp.2.2.2; change ∀ τ, 15 * weakGammaCritDelayMax _ _ < τ → _ at hreg
    rw [hα5, hβ5] at hreg; exact hreg

end Papers.arxiv_2307_06628
