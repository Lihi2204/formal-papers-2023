/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.Stabilized1D
public import Papers.arxiv_2305_12038.MultiDimStabilized
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# 1D Approximate Stabilization Timescales and Asymptotic Limits

Formalization of the approximate 1D SUPG stabilization parameter `tauApprox1D` and its convective
and diffusive asymptotic limits in Section 2.5 (`arXiv:2305.12038v4`).

## Main declarations

* Approximate stabilization timescales: `tauConvInv1D`, `tauConvInv1D_def`, `tauDiffInv1D`,
  `tauDiffInv1D_def`, `tauApprox1D`, `tauApprox1D_def`, `tauApprox1D_eq_rpow`, `tauApprox1D_pos`,
  `tauApprox1D_zero_left`, `tauApprox1D_eq_elemPeclet`, `tauApprox1D_eq_elemPeclet_of_pos`,
  `tauApprox1D_eq_tauMD_oneD`.
* Asymptotic limits: `coth_sub_inv_sub_third_isBigO`,
  `tauExactSteady_div_tauApprox1D_tendsto_atTop`, `tauExactSteady_div_tauApprox1D_tendsto_zero`,
  `tauExactSteady_div_tauApprox1D_tendsto_kappa_zero`,
  `tauExactSteady_div_tauApprox1D_tendsto_kappa_atTop`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`): Section 2.5
  (–).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1D Stabilization Timescales and Convective/Diffusive Asymptotics -/

section Timescales1D

/-- 1D inverse convective timescale `τ_conv⁻¹ = 2 a / h` (Eq. `tau_conv`). -/
def tauConvInv1D (a h : ℝ) : ℝ := 2 * a / h

/-- Definitional unfolding of `tauConvInv1D`. -/
theorem tauConvInv1D_def (a h : ℝ) : tauConvInv1D a h = 2 * a / h := rfl

/-- 1D inverse diffusive timescale `τ_diff⁻¹ = 12 κ / h²` (Eq. `tau_diff`). -/
def tauDiffInv1D (κ h : ℝ) : ℝ := 12 * κ / h ^ 2

/-- Definitional unfolding of `tauDiffInv1D`. -/
theorem tauDiffInv1D_def (κ h : ℝ) : tauDiffInv1D κ h = 12 * κ / h ^ 2 := rfl

/-- Approximate 1D SUPG stabilization parameter `τ = (τ_conv⁻² + τ_diff⁻²)⁻¹/²` (Eq. `tau_supg`). -/
def tauApprox1D (a κ h : ℝ) : ℝ := (Real.sqrt ((tauConvInv1D a h) ^ 2 + (tauDiffInv1D κ h) ^ 2))⁻¹

/-- Definitional unfolding of `tauApprox1D`. -/
theorem tauApprox1D_def (a κ h : ℝ) :
    tauApprox1D a κ h = (Real.sqrt ((tauConvInv1D a h) ^ 2 + (tauDiffInv1D κ h) ^ 2))⁻¹ := rfl

/-- Equivalence of `tauApprox1D` with the `-(1/2)` real power `(τ_conv⁻² + τ_diff⁻²) ^ (-(1/2))`. -/
theorem tauApprox1D_eq_rpow (a κ h : ℝ) :
    tauApprox1D a κ h = ((tauConvInv1D a h) ^ 2 + (tauDiffInv1D κ h) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [tauApprox1D_def, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- Strict positivity of `tauApprox1D a κ h` when `0 < κ` and `0 < h`. -/
theorem tauApprox1D_pos (a : ℝ) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) : 0 < tauApprox1D a κ h := by
  rw [tauApprox1D_def, tauDiffInv1D_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (div_pos (by positivity) (sq_pos_of_pos hh)))))

/-- At zero convective velocity (`a = 0`), `tauApprox1D 0 κ h = h² / (12 κ)` when `0 ≤ κ`. -/
@[simp]
theorem tauApprox1D_zero_left {κ : ℝ} (hκ : 0 ≤ κ) (h : ℝ) : tauApprox1D 0 κ h =
    h ^ 2 / (12 * κ) := by
  rw [tauApprox1D_def, tauConvInv1D_def, tauDiffInv1D_def, mul_zero, zero_div, zero_pow two_ne_zero,
    zero_add, Real.sqrt_sq (div_nonneg (by positivity) (sq_nonneg h)), inv_div]

/-- Dimensionless form `tauApprox1D a κ h = (h / (2 |a|)) * (1 + 9 α⁻²)⁻¹/²` for `a ≠ 0`, `0 < h`,
`0 < κ`. -/
theorem tauApprox1D_eq_elemPeclet {a h κ : ℝ} (ha : a ≠ 0) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ)
    tauApprox1D a κ h = (h / (2 * |a|)) * (1 + 9 * α ^ (-2 : ℤ)) ^ (-(1 / 2 : ℝ)) := by
  dsimp only; set α : ℝ := a * h / (2 * κ)
  have hsum : (tauConvInv1D a h) ^ 2 + (tauDiffInv1D κ h) ^ 2 = (2 * |a| / h) ^ 2 * (1 +
    9 * α ^ (-2 : ℤ)) := by
    rw [tauConvInv1D_def, tauDiffInv1D_def]; dsimp [α]; simp only [zpow_neg, zpow_two, div_pow,
      mul_pow, sq_abs]
    field_simp [ha, hh.ne', hκ.ne']; ring
  have h1 : 0 < 2 * |a| / h := div_pos (mul_pos two_pos (abs_pos.mpr ha)) hh
  rw [tauApprox1D_def, hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le, mul_inv,
    inv_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- For `0 < a`, `0 < h`, `0 < κ`, `tauApprox1D a κ h = (h / (2 * a)) * (1 + 9 α⁻²)⁻¹/²`. -/
theorem tauApprox1D_eq_elemPeclet_of_pos {a h κ : ℝ} (ha : 0 < a) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ)
    tauApprox1D a κ h = (h / (2 * a)) * (1 + 9 * α ^ (-2 : ℤ)) ^ (-(1 / 2 : ℝ)) := by
  rw [tauApprox1D_eq_elemPeclet ha.ne' hh hκ, abs_of_pos ha]

/-- Exact 1D agreement between `tauApprox1D` and `tauMD` from `MultiDim`. -/
theorem tauApprox1D_eq_tauMD_oneD (a : EuclideanSpace ℝ (Fin 1)) (κ h : ℝ) :
    tauApprox1D (a.ofLp 0) κ h = tauMD a κ (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦
      2 / h))) := by
  rw [tauApprox1D_def, tauConvInv1D_def, tauDiffInv1D_def, tauMD_oneD]

private lemma nonneg_of_deriv_on_Icc {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hcont : ContinuousOn g (Icc 0 1)) (hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g' t) : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦ by
  have hm : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun s hs ↦ (hder s (interior_Icc (a := (0 : ℝ)) (b :=
      1) ▸ hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [interior_Icc] at hs; rw [(hder s hs).deriv]; exact hpos s hs
  linarith [hg0, hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1]

private lemma sinh_cosh_poly_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.sinh x ∧ Real.sinh x ≤ x + (Real.cosh 1 / 6) * x ^ 3 ∧
      x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x ∧
      x * Real.cosh x - Real.sinh x ≤ x ^ 3 / 3 + (Real.cosh 1 / 30) * x ^ 5 := by
  have hcosh_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.cosh t ≤ Real.cosh 1 := fun t ht ↦ by
    refine (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_)
      ht.1 (mem_Ici.mpr zero_le_one) ht.2
    rw [Real.deriv_cosh, interior_Ici, mem_Ioi] at *
    exact (Real.sinh_pos_iff.mpr hs).le
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ Real.sinh t := fun t ht ↦ sub_nonneg.mp <|
    nonneg_of_deriv_on_Icc (g := fun s ↦ Real.sinh s - s) (g' := fun s ↦ Real.cosh s - 1)
      (by simp) (by fun_prop) (fun s _ ↦ (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
      (fun s _ ↦ sub_nonneg.mpr (Real.one_le_cosh s)) t ht
  have hsinh_le_C : ∀ t ∈ Icc (0 : ℝ) 1, Real.sinh t ≤ Real.cosh 1 * t := fun t ht ↦
    sub_nonneg.mp <|
    nonneg_of_deriv_on_Icc (g := fun s ↦ Real.cosh 1 * s - Real.sinh s) (g' := fun s ↦
      Real.cosh 1 - Real.cosh s)
      (by simp) (by fun_prop)
      (fun s _ ↦ by
        convert ((hasDerivAt_id s).const_mul (Real.cosh 1)).sub (Real.hasDerivAt_sinh s) using 1
        · ext r; simp
        · ring)
      (fun s hs ↦ sub_nonneg.mpr (hcosh_le s (Ioo_subset_Icc_self hs))) t ht
  have hcosh_le_sq : ∀ t ∈ Icc (0 : ℝ) 1, Real.cosh t ≤ 1 + (Real.cosh 1 / 2) * t ^ 2 :=
    fun t ht ↦ sub_nonneg.mp <| nonneg_of_deriv_on_Icc
      (g := fun s ↦ 1 + (Real.cosh 1 / 2) * s ^ 2 - Real.cosh s) (g' := fun s ↦ Real.cosh 1 * s -
        Real.sinh s)
      (by simp) (by fun_prop)
      (fun s _ ↦ by convert (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).const_mul
                      (Real.cosh 1 / 2))).sub (Real.hasDerivAt_cosh s)) using 1
                    norm_num; ring)
      (fun s hs ↦ sub_nonneg.mpr (hsinh_le_C s (Ioo_subset_Icc_self hs))) t ht
  have hsinh_le_cube : ∀ t ∈ Icc (0 : ℝ) 1, Real.sinh t ≤ t + (Real.cosh 1 / 6) * t ^ 3 :=
    fun t ht ↦ sub_nonneg.mp <| nonneg_of_deriv_on_Icc
      (g := fun s ↦ s + (Real.cosh 1 / 6) * s ^ 3 - Real.sinh s) (g' := fun s ↦ 1 +
        (Real.cosh 1 / 2) * s ^ 2 - Real.cosh s)
      (by simp) (by fun_prop)
      (fun s _ ↦ by convert (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).const_mul
                      (Real.cosh 1 / 6))).sub (Real.hasDerivAt_sinh s)) using 1
                    · ext r; simp
                    · norm_num; ring)
      (fun s hs ↦ sub_nonneg.mpr (hcosh_le_sq s (Ioo_subset_Icc_self hs))) t ht
  have hlow3 : x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x := by
    have h := nonneg_of_deriv_on_Icc (g := fun s ↦ s * Real.cosh s - Real.sinh s - s ^ 3 / 3)
      (g' := fun s ↦ s * Real.sinh s - s ^ 2) (by simp) (by fun_prop)
      (fun s _ ↦ by convert ((((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub
                      (Real.hasDerivAt_sinh s)).sub ((hasDerivAt_pow 3 s).div_const 3)) using 1
                    · ext r; simp
                    · norm_num)
      (fun s hs ↦ by nlinarith [h1 s (Ioo_subset_Icc_self hs), hs.1]) x ⟨hx0, hx1⟩; linarith
  have hup5 : x * Real.cosh x - Real.sinh x ≤ x ^ 3 / 3 + (Real.cosh 1 / 30) * x ^ 5 := by
    have h := nonneg_of_deriv_on_Icc
      (g := fun s ↦ s ^ 3 / 3 + (Real.cosh 1 / 30) * s ^ 5 - (s * Real.cosh s - Real.sinh s))
      (g' := fun s ↦ s ^ 2 + (Real.cosh 1 / 6) * s ^ 4 - s * Real.sinh s) (by simp) (by fun_prop)
      (fun s _ ↦ by convert ((((hasDerivAt_pow 3 s).div_const 3).add ((hasDerivAt_pow 5 s).const_mul
                      (Real.cosh 1 / 30))).sub (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub
                      (Real.hasDerivAt_sinh s))) using 1
                    · ext r; simp
                    · norm_num; ring)
      (fun s hs ↦ by nlinarith [hsinh_le_cube s (Ioo_subset_Icc_self hs), hs.1]) x ⟨hx0, hx1⟩
    linarith
  exact ⟨h1 x ⟨hx0, hx1⟩, hsinh_le_cube x ⟨hx0, hx1⟩, hlow3, hup5⟩

/-- Second-order Taylor remainder for `coth α - 1 / α` around `α = 0`: `coth α - 1 / α - α / 3 =
O(α³)`. -/
theorem coth_sub_inv_sub_third_isBigO :
    (fun α : ℝ ↦ Real.cosh α / Real.sinh α - 1 / α - α / 3) =O[𝓝 (0 : ℝ)] (fun α ↦ α ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.cosh 1 / 6, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with α hα
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hα; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases eq_or_ne α 0 with rfl | hne
  · simp
  · have hpos : 0 < |α| := abs_pos.mpr hne
    obtain ⟨h1, _, h3, h4⟩ := sinh_cosh_poly_bounds hpos.le hα
    have hsinh_pos : 0 < Real.sinh |α| := Real.sinh_pos_iff.mpr hpos
    have heven : |Real.cosh α / Real.sinh α - 1 / α - α / 3| = |Real.cosh |α| / Real.sinh |α| -
      1 / |α| - |α| / 3| := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · rw [show Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3 =
            -(Real.cosh α / Real.sinh α - 1 / α - α / 3) by
            rw [abs_of_neg hn, Real.cosh_neg, Real.sinh_neg]; ring, abs_neg]
      · rw [abs_of_pos hp]
    rw [heven, show Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3 =
        (3 * (|α| * Real.cosh |α| - Real.sinh |α|) - |α| ^ 2 * Real.sinh |α|) /
          (3 * |α| * Real.sinh |α|) by field_simp [hpos.ne', hsinh_pos.ne'],
      abs_div, abs_of_pos (mul_pos (mul_pos (by norm_num) hpos) hsinh_pos)]
    have hnum_abs : abs (3 * (|α| * Real.cosh |α| - Real.sinh |α|) - |α| ^ 2 * Real.sinh |α|) ≤
        (Real.cosh 1 / 6) * |α| ^ 5 := by
      rw [abs_le]; have hC_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
      constructor <;> nlinarith [sq_nonneg |α|, pow_nonneg hpos.le 5]
    have hden_ge : 3 * |α| ^ 2 ≤ 3 * |α| * Real.sinh |α| := by nlinarith [hpos]
    calc abs (3 * (|α| * Real.cosh |α| - Real.sinh |α|) -
      |α| ^ 2 * Real.sinh |α|) / (3 * |α| * Real.sinh |α|)
        ≤ ((Real.cosh 1 / 6) * |α| ^ 5) / (3 * |α| * Real.sinh |α|) :=
          div_le_div_of_nonneg_right hnum_abs (by positivity)
      _ ≤ ((Real.cosh 1 / 6) * |α| ^ 5) / (3 * |α| ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ ≤ (Real.cosh 1 / 6) * |α ^ 3| := by
          rw [abs_pow, show (Real.cosh 1 / 6) * |α| ^ 5 / (3 * |α| ^ 2) =
            (Real.cosh 1 / 18) * |α| ^ 3 by field_simp [hpos.ne']; ring]
          nlinarith [Real.cosh_pos 1, pow_nonneg hpos.le 3]

private lemma tauExactSteady_div_tauApprox1D_eq {a h κ : ℝ} (ha : a ≠ 0) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ)
    tauExactSteady a h α / tauApprox1D a κ h =
      (Real.cosh |α| / Real.sinh |α| - 1 / |α|) * Real.sqrt (1 + 9 * α ^ (-2 : ℤ)) := by
  dsimp only; set α : ℝ := a * h / (2 * κ)
  rw [tauExactSteady_def, tauApprox1D_eq_elemPeclet ha hh hκ, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]
  have hodd : (h / (2 * a)) * (Real.cosh α / Real.sinh α - 1 / α) =
      (h / (2 * |a|)) * (Real.cosh |α| / Real.sinh |α| - 1 / |α|) := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · rw [abs_of_neg hn,
      abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hh) (by positivity)),
        Real.cosh_neg, Real.sinh_neg]; ring
    · rw [abs_of_pos hp, abs_of_pos (div_pos (mul_pos hp hh) (by positivity))]
  have hfa : h / (2 * |a|) ≠ 0 := (div_pos hh (mul_pos two_pos (abs_pos.mpr ha))).ne'
  rw [hodd, mul_div_mul_left _ _ hfa, div_inv_eq_mul]

private lemma coth_sub_inv_mul_sqrt_tendsto_atTop :
    Tendsto (fun α : ℝ ↦ (Real.cosh |α| / Real.sinh |α| - 1 / |α|) * Real.sqrt (1 +
      9 * α ^ (-2 : ℤ))) atTop (𝓝 1) := by
  have hcoth : Tendsto (fun α : ℝ ↦ Real.cosh |α| / Real.sinh |α|) atTop (𝓝 1) := by
    have hev : (fun α : ℝ ↦ Real.cosh |α| / Real.sinh |α|) =ᶠ[atTop]
        fun α ↦ (1 + Real.exp (-2 * α)) / (1 - Real.exp (-2 * α)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      rw [abs_of_pos hα, Real.cosh_eq, Real.sinh_eq,
        show Real.exp (-2 * α) = Real.exp (-α) / Real.exp α by rw [← Real.exp_sub]; congr 1; ring]
      field_simp [(Real.exp_pos α).ne']
    rw [tendsto_congr' hev]
    have hexp0 : Tendsto (fun α : ℝ ↦ Real.exp (-2 * α)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa [Pi.div_def] using (((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).div
      ((tendsto_const_nhds (x :=
        (1 : ℝ))).sub hexp0) (by norm_num)).congr' (Eventually.of_forall fun _ ↦ rfl)
  have hinv : Tendsto (fun α : ℝ ↦ 1 / |α|) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
  have hsq : Tendsto (fun α : ℝ ↦ Real.sqrt (1 + 9 * α ^ (-2 : ℤ))) atTop (𝓝 1) := by
    have hpow : Tendsto (fun α : ℝ ↦ α ^ (-2 : ℤ)) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop.congr' (Eventually.of_forall fun α
        ↦ by simp [zpow_neg])
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow))
  simpa using (hcoth.sub hinv).mul hsq

private lemma coth_sub_inv_mul_sqrt_tendsto_zero :
    Tendsto (fun α : ℝ ↦ (Real.cosh |α| / Real.sinh |α| - 1 / |α|) * Real.sqrt (1 +
      9 * α ^ (-2 : ℤ))) (𝓝[≠] 0) (𝓝 1) := by
  have hev : (fun α : ℝ ↦ (Real.cosh |α| / Real.sinh |α| - 1 / |α|) * Real.sqrt (1 +
    9 * α ^ (-2 : ℤ))) =ᶠ[𝓝[≠] 0]
      fun α ↦ ((Real.cosh |α| / Real.sinh |α| - 1 / |α|) / |α|) * Real.sqrt (α ^ 2 + 9) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
    have hsq9 : 1 + 9 * α ^ (-2 : ℤ) = (α ^ 2 + 9) / |α| ^ 2 := by
      rw [zpow_neg, zpow_two, sq_abs]; field_simp [hα]
    rw [hsq9, Real.sqrt_div (by positivity), Real.sqrt_sq (abs_nonneg α)]; ring
  rw [tendsto_congr' hev]
  have hthird : Tendsto (fun α : ℝ ↦ (Real.cosh |α| / Real.sinh |α| -
    1 / |α|) / |α|) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp coth_sub_inv_sub_third_isBigO
    have hbound : ∀ᶠ α : ℝ in 𝓝[≠] 0, |(Real.cosh |α| / Real.sinh |α| - 1 / |α|) / |α| -
      1 / 3| ≤ C * α ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) hC,
        self_mem_nhdsWithin] with α hα_le (hα_ne : α ≠ 0)
      have hα_abs_ne : |α| ≠ 0 := abs_ne_zero.mpr hα_ne
      have hle_abs : |Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3| ≤ C * |α| ^ 3 := by
        rcases lt_or_gt_of_ne hα_ne with hn | hp
        · rw [show Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3 =
              -(Real.cosh α / Real.sinh α - 1 / α - α / 3) by
              rw [abs_of_neg hn, Real.cosh_neg, Real.sinh_neg]; ring, abs_neg]
          simpa [Real.norm_eq_abs, abs_pow] using hα_le
        · simpa [Real.norm_eq_abs, abs_of_pos hp, abs_pow] using hα_le
      rw [show (Real.cosh |α| / Real.sinh |α| - 1 / |α|) / |α| - 1 / 3 =
          (Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3) / |α| by field_simp [hα_abs_ne],
        abs_div, abs_of_pos (abs_pos.mpr hα_ne)]
      calc |Real.cosh |α| / Real.sinh |α| - 1 / |α| - |α| / 3| / |α|
          ≤ (C * |α| ^ 3) / |α| := div_le_div_of_nonneg_right hle_abs (abs_nonneg α)
        _ = C * α ^ 2 := by rw [← sq_abs]; field_simp [hα_abs_ne]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using hbound) (by
        simpa using ((tendsto_const_nhds (x :=
          C)).mul ((continuous_pow 2).tendsto (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))))
  have hc : Continuous (fun α : ℝ ↦ Real.sqrt (α ^ 2 + 9)) := by fun_prop
  have hsqrt : Tendsto (fun α : ℝ ↦ Real.sqrt (α ^ 2 + 9)) (𝓝[≠] 0) (𝓝 3) := by
    have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have h09 : Real.sqrt ((0 : ℝ) ^ 2 + 9) = 3 := by
      rw [show (0 : ℝ) ^ 2 + 9 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h09] at ht
  simpa using hthird.mul hsqrt

/-- Asymptotic equivalence `tauExactSteady / tauApprox1D → 1` in the convective limit `a → +∞`. -/
theorem tauExactSteady_div_tauApprox1D_tendsto_atTop {h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) :
    Tendsto (fun a : ℝ ↦ tauExactSteady a h (a * h / (2 * κ)) / tauApprox1D a κ h) atTop (𝓝 1) := by
  refine (coth_sub_inv_mul_sqrt_tendsto_atTop.comp ((tendsto_id.atTop_mul_const hh).atTop_mul_const
    (inv_pos.mpr (by positivity : 0 < 2 * κ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Function.comp_apply, id_eq, ← div_eq_mul_inv, tauExactSteady_div_tauApprox1D_eq ha.ne' hh hκ]

/-- Asymptotic equivalence `tauExactSteady / tauApprox1D → 1` in the diffusive limit `a → 0`. -/
theorem tauExactSteady_div_tauApprox1D_tendsto_zero {h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) :
    Tendsto (fun a : ℝ ↦
      tauExactSteady a h (a * h / (2 * κ)) / tauApprox1D a κ h) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun a : ℝ ↦ a * h / (2 * κ)) := by fun_prop
  have hα_zero : Tendsto (fun a : ℝ ↦ a * h / (2 * κ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact div_ne_zero (mul_ne_zero ha hh.ne') (by positivity)⟩
  refine (coth_sub_inv_mul_sqrt_tendsto_zero.comp hα_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  exact (tauExactSteady_div_tauApprox1D_eq ha hh hκ).symm

/-- Asymptotic equivalence `tauExactSteady / tauApprox1D → 1` as `κ → 0⁺` for fixed `a ≠ 0`,
`h > 0`. -/
theorem tauExactSteady_div_tauApprox1D_tendsto_kappa_zero {a h : ℝ} (ha : a ≠ 0) (hh : 0 < h) :
    Tendsto (fun κ : ℝ ↦
      tauExactSteady a h (a * h / (2 * κ)) / tauApprox1D a κ h) (𝓝[>] 0) (𝓝 1) := by
  have hκ_inv : Tendsto (fun κ : ℝ ↦ |a * h / (2 * κ)|) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos (mul_pos (abs_pos.mpr ha) hh) two_pos)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
          rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (mul_pos two_pos hκ)]; ring)
  refine (coth_sub_inv_mul_sqrt_tendsto_atTop.comp hκ_inv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  rw [Function.comp_apply, tauExactSteady_div_tauApprox1D_eq ha hh hκ, abs_abs]
  simp [zpow_neg, sq_abs]

/-- Asymptotic equivalence `tauExactSteady / tauApprox1D → 1` as `κ → +∞` for fixed `a ≠ 0`,
`h > 0`. -/
theorem tauExactSteady_div_tauApprox1D_tendsto_kappa_atTop {a h : ℝ} (ha : a ≠ 0) (hh : 0 < h) :
    Tendsto (fun κ : ℝ ↦ tauExactSteady a h (a * h / (2 * κ)) / tauApprox1D a κ h) atTop (𝓝 1) := by
  have hlim0 : Tendsto (fun κ : ℝ ↦ a * h / (2 * κ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using (tendsto_inv_atTop_zero.const_mul (a * h / 2))
  have hα_zero : Tendsto (fun κ : ℝ ↦ a * h / (2 * κ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim0, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      exact div_ne_zero (mul_ne_zero ha hh.ne') (by positivity)⟩
  refine (coth_sub_inv_mul_sqrt_tendsto_zero.comp hα_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  exact (tauExactSteady_div_tauApprox1D_eq ha hh hκ).symm

end Timescales1D

end Papers.arxiv_2305_12038

end
