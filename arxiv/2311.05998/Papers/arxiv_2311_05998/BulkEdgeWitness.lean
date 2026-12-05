module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.BulkEdgeTheorem

import Papers.arxiv_2311_05998.BulkEdgeWitnessFloquet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Joint Non-Vacuity Witnesses for the Bulk–Edge Correspondence Theorem

This module provides unconditional, zero-`sorry`, standard-Lean-axioms joint non-vacuity witness
theorems for Theorem 3.13 in `BulkEdgeTheorem.lean`, using symmetric
3-layer 1-periodic dielectric unit cells `cellA` (`ε = 1, 4, 1` on `[0, 1/4], [1/4, 3/4],
[3/4, 1]`) and `cellB` (`ε = 4, 1, 4` on the same subintervals) sharing the band gap
`(2 arccos(2/3), 2 arccos(1/3))` at `κ = π` with opposite lower band-edge bulk indices
(`𝒥_A = -1`, `𝒥_B = +1`).

## Main results

* `Papers.arxiv_2311_05998.nonvacuity_flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero`
* `Papers.arxiv_2311_05998.nonvacuity_flux_no_interface_mode_of_bulkIndex_sum_ne_zero`
* `Papers.arxiv_2311_05998.nonvacuity_no_interface_mode_of_bulkIndex_sum_ne_zero`
* `Papers.arxiv_2311_05998.nonvacuity_no_interface_gluing_of_bulkIndex_sum_ne_zero`

## References

- K. Alexopoulos and B. Davies, *Topologically protected modes in dispersive materials: the case
  of undamped systems*, `arXiv:2311.05998`, Section 3.5.3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Explicit Transfer Matrices, Eigenvalues, and Gap Analysis for `cellA` and `cellB` -/

private noncomputable def traceHalf (w : ℝ) : ℝ :=
  (9 / 2) * Real.cos (w / 2) ^ 3 - (7 / 2) * Real.cos (w / 2)

private noncomputable def bA (w : ℝ) : ℝ :=
  (1 / (2 * w)) * Real.sin (w / 2) * (3 * Real.cos (w / 2) + 2) * (3 * Real.cos (w / 2) - 1)

private noncomputable def cA (w : ℝ) : ℝ :=
  -(w / 2) * Real.sin (w / 2) * (3 * Real.cos (w / 2) - 2) * (3 * Real.cos (w / 2) + 1)

private noncomputable def βB (w : ℝ) : ℝ :=
  -(2 / w) * (1 / 2) * Real.sin (w / 2) * (3 * Real.cos (w / 2) - 2) * (3 * Real.cos (w / 2) + 2)

private noncomputable def γB (w : ℝ) : ℝ :=
  (w / 2) * (1 / 2) * Real.sin (w / 2) * (3 * Real.cos (w / 2) - 1) * (3 * Real.cos (w / 2) + 1)

private noncomputable def lamDec (w : ℝ) : ℝ :=
  traceHalf w + Real.sqrt (traceHalf w ^ 2 - 1)

private theorem traceHalf_lt_neg_one {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) : traceHalf w < -1 := by
  have hx := cos_half_mem_of_mem_gap hw
  have h1 : traceHalf w + 1 =
      (Real.cos (w / 2) + 1) * (3 * Real.cos (w / 2) - 2) * (3 * Real.cos (w / 2) - 1) / 2 := by
    unfold traceHalf; ring
  have hneg : traceHalf w + 1 < 0 := by
    rw [h1]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.1])
      (by linarith [hx.2])) (by linarith [hx.1])) (by norm_num)
  linarith

private theorem lamDec_mem_Ioo {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh)
    : lamDec w ∈ Ioo (-1 : ℝ) 0 := by
  have ha : traceHalf w < -1 := traceHalf_lt_neg_one hw
  have hsq : 0 < traceHalf w ^ 2 - 1 := by nlinarith
  set s := Real.sqrt (traceHalf w ^ 2 - 1)
  have hssq : s ^ 2 = traceHalf w ^ 2 - 1 := Real.sq_sqrt hsq.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq
  have hs_lt : s < -traceHalf w := by nlinarith
  have hprod : (traceHalf w + s) * (traceHalf w - s) = 1 := by
    calc (traceHalf w + s) * (traceHalf w - s) = traceHalf w ^ 2 - s ^ 2 := by ring
      _ = 1 := by linarith
  exact ⟨by unfold lamDec; nlinarith, by unfold lamDec; linarith⟩

private theorem bA_mul_cA (w : ℝ) (hw : w ≠ 0) : bA w * cA w = traceHalf w ^ 2 - 1 := by
  unfold bA cA traceHalf
  have hs : Real.sin (w / 2) ^ 2 = 1 - Real.cos (w / 2) ^ 2 := Real.sin_sq (w / 2)
  field_simp [hw]; rw [hs]; ring

private theorem βB_mul_γB (w : ℝ) (hw : w ≠ 0) : βB w * γB w = traceHalf w ^ 2 - 1 := by
  unfold βB γB traceHalf
  have hs : Real.sin (w / 2) ^ 2 = 1 - Real.cos (w / 2) ^ 2 := Real.sin_sq (w / 2)
  field_simp [hw]; rw [hs]; ring

private theorem cellA_step_one {w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    cellState 1 4 1 2 w p 1 =
      (traceHalf w * p.1 + bA w * p.2, cA w * p.1 + traceHalf w * p.2) := by
  rw [cellState_one]; set c := Real.cos (w / 4); set s := Real.sin (w / 4)
  have hc2 : Real.cos (w / 2) = 2 * c ^ 2 - 1 := by
    rw [show w / 2 = 2 * (w / 4) by ring, Real.cos_two_mul]
  have hs2 : Real.sin (w / 2) = 2 * s * c := by
    rw [show w / 2 = 2 * (w / 4) by ring, Real.sin_two_mul]
  have hcw : Real.cos (2 * w * (1 / 2)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show 2 * w * (1 / 2) = 2 * (w / 2) by ring, Real.cos_two_mul, hc2]
  have hsw : Real.sin (2 * w * (1 / 2)) = 2 * (2 * s * c) * (2 * c ^ 2 - 1) := by
    rw [show 2 * w * (1 / 2) = 2 * (w / 2) by ring, Real.sin_two_mul, hs2, hc2]
  have hssq : Real.sin (w * (1 / 4)) ^ 2 = 1 - Real.cos (w * (1 / 4)) ^ 2 :=
    Real.sin_sq (w * (1 / 4))
  have hs3 : Real.sin (w * (1 / 4)) ^ 3 =
      Real.sin (w * (1 / 4)) * (1 - Real.cos (w * (1 / 4)) ^ 2) := by
    rw [pow_succ, hssq]; ring
  simp only [segStep_apply, show (1 : ℝ) * w * (1 / 4) = w / 4 by ring, hcw, hsw]
  unfold traceHalf bA cA; rw [hc2, hs2]; dsimp only [c, s]; ext <;> field_simp [hw] <;>
    · ring_nf; simp only [hs3, hssq]; ring

private theorem cellB_step_one {w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    cellState 4 1 2 1 w p 1 =
      (traceHalf w * p.1 - βB w * p.2, -γB w * p.1 + traceHalf w * p.2) := by
  rw [cellState_one]
  have hs : Real.sin (w * (1 / 2)) ^ 2 = 1 - Real.cos (w * (1 / 2)) ^ 2 :=
    Real.sin_sq (w * (1 / 2))
  have hs3 : Real.sin (w * (1 / 2)) ^ 3 =
      Real.sin (w * (1 / 2)) * (1 - Real.cos (w * (1 / 2)) ^ 2) := by
    rw [pow_succ, hs]; ring
  simp only [segStep_apply, show (2 : ℝ) * w * (1 / 4) = w / 2 by ring,
    show (1 : ℝ) * w * (1 / 2) = w / 2 by ring]
  unfold traceHalf βB γB; ext <;> field_simp [hw] <;>
    · ring_nf; rw [hs3, hs]; ring

private theorem coeff_pos {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) :
    0 < bA w ∧ 0 < cA w ∧ 0 < βB w ∧ 0 < γB w := by
  have hw0 := mem_gap_pos hw; have hx := cos_half_mem_of_mem_gap hw
  have hy := sin_half_pos_of_mem_gap (Ioo_subset_Icc_self hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bA
    exact mul_pos (mul_pos (mul_pos (by positivity) hy) (by linarith [hx.1])) (by linarith [hx.1])
  · unfold cA
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hy)
      (by linarith [hx.2])) (by linarith [hx.1])
  · unfold βB
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by norm_num) hw0)) (by norm_num)) hy)
      (by linarith [hx.2])) (by linarith [hx.1])
  · unfold γB
    exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by norm_num)) hy)
      (by linarith [hx.1])) (by linarith [hx.1])

private theorem coeff_endpoints :
    (0 < bA gapLow ∧ cA gapLow = 0 ∧ bA gapHigh = 0 ∧ 0 < cA gapHigh) ∧
      (βB gapLow = 0 ∧ 0 < γB gapLow ∧ 0 < βB gapHigh ∧ γB gapHigh = 0) := by
  have hlo : Real.cos (gapLow / 2) = 2 / 3 := by
    rw [gapLow_def, mul_div_cancel_left₀ _ (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num)]
  have hhi : Real.cos (gapHigh / 2) = 1 / 3 := by
    rw [gapHigh_def, mul_div_cancel_left₀ _ (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num)]
  have hs_lo := sin_half_pos_of_mem_gap ⟨le_rfl, gapLow_lt_gapHigh.le⟩
  have hs_hi := sin_half_pos_of_mem_gap ⟨gapLow_lt_gapHigh.le, le_rfl⟩
  have hwp_lo := gapLow_pos; have hwp_hi := gapLow_pos.trans gapLow_lt_gapHigh
  refine ⟨⟨by unfold bA; rw [hlo]; positivity, by unfold cA; rw [hlo]; ring,
    by unfold bA; rw [hhi]; ring, by unfold cA; rw [hhi]; nlinarith⟩,
    ⟨by unfold βB; rw [hlo]; ring, by unfold γB; rw [hlo]; nlinarith,
    ?_, by unfold γB; rw [hhi]; ring⟩⟩
  unfold βB; rw [hhi]
  have hneg : -(2 / gapHigh) * (1 / 2) * Real.sin (gapHigh / 2) * (3 * (1 / 3) - 2) > 0 := by
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by norm_num) hwp_hi)) (by norm_num)) hs_hi)
      (by norm_num)
  linarith

private theorem coeff_diff_cont {w : ℝ} (hw : 0 < w) :
    DifferentiableAt ℝ traceHalf w ∧ DifferentiableAt ℝ bA w ∧ DifferentiableAt ℝ cA w ∧
      DifferentiableAt ℝ βB w ∧ DifferentiableAt ℝ γB w := by
  have hc : DifferentiableAt ℝ (fun y ↦ Real.cos (y / 2)) w := by fun_prop
  have hs : DifferentiableAt ℝ (fun y ↦ Real.sin (y / 2)) w := by fun_prop
  exact ⟨by unfold traceHalf; fun_prop,
    by unfold bA; fun_prop (disch := exact mul_ne_zero two_ne_zero hw.ne'),
    by unfold cA; fun_prop, by unfold βB; fun_prop (disch := exact hw.ne'), by unfold γB; fun_prop⟩

private theorem lamDec_diff {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) : DifferentiableAt ℝ lamDec w :=
  (coeff_diff_cont (mem_gap_pos hw)).1.add
    ((((coeff_diff_cont (mem_gap_pos hw)).1.pow 2).sub_const 1).sqrt
      (by simp only [Pi.pow_apply]; nlinarith [traceHalf_lt_neg_one hw]))

private noncomputable def pA_right (w : ℝ) : ℝ × ℝ := (Real.sqrt (bA w), Real.sqrt (cA w))

private noncomputable def pB_right (w : ℝ) : ℝ × ℝ := (Real.sqrt (βB w), -Real.sqrt (γB w))

private theorem p_diff {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) :
    DifferentiableAt ℝ (fun y ↦ (pA_right y).1) w ∧ DifferentiableAt ℝ (fun y ↦ (pA_right y).2) w ∧
      DifferentiableAt ℝ (fun y ↦ (pB_right y).1) w ∧
      DifferentiableAt ℝ (fun y ↦ (pB_right y).2) w := by
  obtain ⟨hb, hc, hβ, hγ⟩ := coeff_pos hw
  obtain ⟨_, hdb, hdc, hdβ, hdγ⟩ := coeff_diff_cont (mem_gap_pos hw)
  exact ⟨hdb.sqrt hb.ne', hdc.sqrt hc.ne', hdβ.sqrt hβ.ne', (hdγ.sqrt hγ.ne').neg⟩

private theorem eig_right {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) :
    cellState 1 4 1 2 w (pA_right w) 1 = (lamDec w * (pA_right w).1, lamDec w * (pA_right w).2) ∧
      cellState 4 1 2 1 w (pB_right w) 1 =
        (lamDec w * (pB_right w).1, lamDec w * (pB_right w).2) := by
  have hw0 := (mem_gap_pos hw).ne'; obtain ⟨hb, hc, hβ, hγ⟩ := coeff_pos hw
  have hAs : Real.sqrt (bA w) * Real.sqrt (cA w) = Real.sqrt (traceHalf w ^ 2 - 1) := by
    rw [← Real.sqrt_mul hb.le, bA_mul_cA w hw0]
  have hBs : Real.sqrt (βB w) * Real.sqrt (γB w) = Real.sqrt (traceHalf w ^ 2 - 1) := by
    rw [← Real.sqrt_mul hβ.le, βB_mul_γB w hw0]
  refine ⟨?_, ?_⟩
  · rw [cellA_step_one hw0]; unfold pA_right lamDec; ext <;> dsimp only
    · linear_combination Real.sqrt (bA w) * hAs - Real.sqrt (cA w) * Real.mul_self_sqrt hb.le
    · linear_combination Real.sqrt (cA w) * hAs - Real.sqrt (bA w) * Real.mul_self_sqrt hc.le
  · rw [cellB_step_one hw0]; unfold pB_right lamDec; ext <;> dsimp only
    · linear_combination Real.sqrt (βB w) * hBs - Real.sqrt (γB w) * Real.mul_self_sqrt hβ.le
    · linear_combination -Real.sqrt (γB w) * hBs + Real.sqrt (βB w) * Real.mul_self_sqrt hγ.le

/-! ### Assembled Side Witnesses and Theorem 3.13 Non-Vacuity Theorems -/

private abbrev SideBundle (ε₁ ε₂ : ℝ) (I₀ I₁ : Set ℝ) (L : Filter ℝ) (u v ϕ ψ : ℝ → ℝ → ℝ) :
    Prop :=
  ContinuousOn (fun w ↦ u 0 w) (Ioo gapLow gapHigh) ∧
    ContinuousOn (fun w ↦ v 0 w) (Ioo gapLow gapHigh) ∧
    (∀ w ∈ Ioo gapLow gapHigh, v 0 w ≠ 0) ∧
    (∀ w ∈ Ioo gapLow gapHigh, HasDerivAt (fun y ↦ u 0 y) (ϕ 0 w) w ∧
      HasDerivAt (fun y ↦ v 0 y) (ψ 0 w) w) ∧
    (∀ w ∈ Ioo gapLow gapHigh, ∀ x : ℝ, x ∉ cellS →
      HasDerivAt (fun y ↦ u y w) (layerEps ε₁ ε₂ x * v x w) x ∧
        HasDerivAt (fun y ↦ v y w) (-1 * w ^ 2 * u x w) x ∧
        HasDerivAt (fun y ↦ ϕ y w) (0 * v x w + layerEps ε₁ ε₂ x * ψ x w) x ∧
        HasDerivAt (fun y ↦ ψ y w) (-2 * 1 * w * u x w - 1 * w ^ 2 * ϕ x w) x) ∧
    (∀ w ∈ Ioo gapLow gapHigh, ContinuousOn (fluxWronskian (fun y ↦ u y w)
      (fun y ↦ v y w) (fun y ↦ ϕ y w) (fun y ↦ ψ y w)) I₀) ∧
    (∀ w ∈ Ioo gapLow gapHigh, Tendsto (fluxWronskian (fun y ↦ u y w) (fun y ↦ v y w)
      (fun y ↦ ϕ y w) (fun y ↦ ψ y w)) L (𝓝 0)) ∧
    (∀ w ∈ Ioo gapLow gapHigh, IntegrableOn (fun x ↦ u x w ^ 2) I₁ ∧
      0 < ∫ x in I₁, u x w ^ 2) ∧
    (∀ w ∈ Ioo gapLow gapHigh, ContinuousWithinAt (fun x ↦ u x w) I₀ 0 ∧
      ContinuousWithinAt (fun x ↦ v x w) I₀ 0)

private theorem right_side_bundle {ε₁ ε₂ c₁ c₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hc₁sq : c₁ ^ 2 = ε₁) (hc₂sq : c₂ ^ 2 = ε₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (p₀ : ℝ → ℝ × ℝ)
    (hp₀_diff : ∀ w ∈ Ioo gapLow gapHigh,
      DifferentiableAt ℝ (fun y ↦ (p₀ y).1) w ∧ DifferentiableAt ℝ (fun y ↦ (p₀ y).2) w)
    (hp₀_ne : ∀ w ∈ Ioo gapLow gapHigh, (p₀ w).1 ≠ 0 ∧ (p₀ w).2 ≠ 0)
    (heig : ∀ w ∈ Ioo gapLow gapHigh,
      cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (lamDec w * (p₀ w).1, lamDec w * (p₀ w).2)) :
    let u : ℝ → ℝ → ℝ := fun x w ↦ (floquetExt ε₁ ε₂ c₁ c₂ lamDec p₀ x w).1
    let v : ℝ → ℝ → ℝ := fun x w ↦ (floquetExt ε₁ ε₂ c₁ c₂ lamDec p₀ x w).2
    let dp₀ : ℝ → ℝ × ℝ := fun y ↦ (deriv (fun z ↦ (p₀ z).1) y, deriv (fun z ↦ (p₀ z).2) y)
    let ϕ : ℝ → ℝ → ℝ := fun x w ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ lamDec (deriv lamDec) p₀ dp₀ x w).1
    let ψ : ℝ → ℝ → ℝ := fun x w ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ lamDec (deriv lamDec) p₀ dp₀ x w).2
    SideBundle ε₁ ε₂ (Ici 0) (Ioi 0) atTop u v ϕ ψ := by
  intro u v dp₀ ϕ ψ
  have hlam_ioo : ∀ w ∈ Ioo gapLow gapHigh, lamDec w ∈ Ioo (-1 : ℝ) 0 :=
    fun _ hw ↦ lamDec_mem_Ioo hw
  have hlam_ne : ∀ w ∈ Ioo gapLow gapHigh, lamDec w ≠ 0 := fun w hw ↦ (hlam_ioo w hw).2.ne
  have hlam_abs : ∀ w ∈ Ioo gapLow gapHigh, |lamDec w| < 1 := fun w hw ↦
    abs_lt.mpr ⟨(hlam_ioo w hw).1, (hlam_ioo w hw).2.trans (by norm_num)⟩
  have hdeig : ∀ w ∈ Ioo gapLow gapHigh, cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) 1 =
      (deriv lamDec w * (p₀ w).1 + lamDec w * (dp₀ w).1,
        deriv lamDec w * (p₀ w).2 + lamDec w * (dp₀ w).2) := fun w hw ↦
    dfloquetExt_one_of_eig hc₁ hc₂ (mem_gap_pos hw).ne' hε₁.ne' hε₂.ne'
      (isOpen_Ioo.mem_nhds hw) heig (lamDec_diff hw).hasDerivAt
      (hp₀_diff w hw).1.hasDerivAt (hp₀_diff w hw).2.hasDerivAt
  have huc : ∀ w ∈ Ioo gapLow gapHigh, Continuous (fun x ↦ u x w) := fun w hw ↦
    continuous_fst.comp (continuous_floquetExt_x (hlam_ne w hw) (heig w hw))
  have hvc : ∀ w ∈ Ioo gapLow gapHigh, Continuous (fun x ↦ v x w) := fun w hw ↦
    continuous_snd.comp (continuous_floquetExt_x (hlam_ne w hw) (heig w hw))
  refine ⟨fun w hw ↦ ((hp₀_diff w hw).1.continuousAt.congr (Eventually.of_forall fun y ↦ by
      simp [u, floquetExt_zero])).continuousWithinAt,
    fun w hw ↦ ((hp₀_diff w hw).2.continuousAt.congr (Eventually.of_forall fun y ↦ by
      simp [v, floquetExt_zero])).continuousWithinAt,
    fun w hw ↦ by simp [v, floquetExt_zero, (hp₀_ne w hw).2],
    fun w hw ↦ (by
      have hd := hasDerivAt_floquetExt_w (x := 0) (dp₀ := dp₀) hc₁ hc₂ (mem_gap_pos hw).ne'
        hε₁.ne' hε₂.ne' (hlam_ne w hw) (lamDec_diff hw).hasDerivAt (hp₀_diff w hw).1.hasDerivAt
        (hp₀_diff w hw).2.hasDerivAt
      exact ⟨hd.1, hd.2⟩),
    fun w hw x hxS ↦
      let h1 := hasDerivAt_floquetExt_x hc₁sq hc₂sq hε₁.ne' hε₂.ne' hc₁ hc₂
        (mem_gap_pos hw).ne' hxS (hlam_ne w hw) (heig w hw)
      let h2 := hasDerivAt_dfloquetExt_x hc₁sq hc₂sq hε₁.ne' hε₂.ne' hc₁ hc₂
        (mem_gap_pos hw).ne' hxS (hlam_ne w hw) (heig w hw) (hdeig w hw)
      ⟨h1.1, h1.2.congr_deriv (by ring), h2.1.congr_deriv (by ring), h2.2.congr_deriv (by ring)⟩,
    fun w hw ↦ by
      have hc := continuous_dfloquetExt_x hc₁ hc₂ (mem_gap_pos hw).ne' (hlam_ne w hw) (heig w hw)
        (hdeig w hw)
      rw [fluxWronskian_def]
      exact (((hvc w hw).mul hc.fst).sub ((huc w hw).mul hc.snd)).continuousOn,
    fun w hw ↦ fluxWronskian_floquetExt_tendsto_right hc₁ hc₂ (mem_gap_pos hw).ne' (hlam_ne w hw)
      (hlam_abs w hw),
    fun w hw ↦ floquetExt_right_integrable_pos (hlam_ne w hw) (hlam_abs w hw) (heig w hw)
      (hp₀_ne w hw).1,
    fun w hw ↦ ⟨(huc w hw).continuousAt.continuousWithinAt,
      (hvc w hw).continuousAt.continuousWithinAt⟩⟩

private theorem reflect_right_to_left {ε₁ ε₂ : ℝ} {uR vR ϕR ψR : ℝ → ℝ → ℝ}
    (hR : SideBundle ε₁ ε₂ (Ici 0) (Ioi 0) atTop uR vR ϕR ψR) :
    let uL : ℝ → ℝ → ℝ := fun x w ↦ uR (-x) w
    let vL : ℝ → ℝ → ℝ := fun x w ↦ -vR (-x) w
    let ϕL : ℝ → ℝ → ℝ := fun x w ↦ ϕR (-x) w
    let ψL : ℝ → ℝ → ℝ := fun x w ↦ -ψR (-x) w
    SideBundle ε₁ ε₂ (Iic 0) (Iio 0) atBot uL vL ϕL ψL := by
  intro uL vL ϕL ψL
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hR
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).measurableEmbedding
  refine ⟨by simpa only [uL, neg_zero] using h1,
    h2.neg.congr fun _ _ ↦ by simp [vL],
    fun w hw ↦ by simpa only [vL, neg_zero, neg_ne_zero] using h3 w hw,
    fun w hw ↦ ⟨by simpa only [uL, ϕL, neg_zero] using (h4 w hw).1, (by
      have hneg := (h4 w hw).2.neg
      simpa only [vL, ψL, neg_zero] using hneg.congr_of_eventuallyEq
        (f₁ := fun y ↦ -vR 0 y) (Eventually.of_forall fun _ ↦ (Pi.neg_apply _ _).symm))⟩,
    fun w hw x hxS ↦ by
      have hd := h5 w hw (-x) (mt (cellS_neg x).mp hxS)
      exact ⟨((hd.1.comp x (hasDerivAt_neg x)).congr_deriv (by rw [layerEps_neg]; ring)),
        ((hd.2.1.comp x (hasDerivAt_neg x)).neg.congr_deriv (by ring)),
        ((hd.2.2.1.comp x (hasDerivAt_neg x)).congr_deriv (by rw [layerEps_neg]; ring)),
        ((hd.2.2.2.comp x (hasDerivAt_neg x)).neg.congr_deriv (by ring))⟩,
    fun w hw ↦ (((h6 w hw).comp continuousOn_neg fun y hy ↦ by
      simp [mem_Ici, mem_Iic.mp hy]).neg).congr fun y _ ↦ by
      simp [fluxWronskian_apply, uL, vL, ϕL, ψL]; ring,
    fun w hw ↦ by
      simpa only [neg_zero] using (((h7 w hw).comp tendsto_neg_atBot_atTop).neg).congr
        fun y ↦ by simp [fluxWronskian_apply, uL, vL, ϕL, ψL]; ring,
    fun w hw ↦ ⟨hpre ▸ (hmp.integrableOn_comp_preimage hemb).mpr (h8 w hw).1, (by
      rw [← hpre, hmp.setIntegral_preimage_emb hemb (fun x ↦ uR x w ^ 2) (Ioi 0)]
      exact (h8 w hw).2)⟩,
    fun w hw ↦ ⟨(by
      have hc : ContinuousWithinAt (fun x : ℝ ↦ uR (-x) w) (Iic 0) 0 :=
        (h9 w hw).1.comp_of_eq (continuous_neg.continuousWithinAt (x := (0 : ℝ)))
          (fun _ hx ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hx))) neg_zero
      exact hc),
      (by
      have hc : ContinuousWithinAt (fun x : ℝ ↦ -vR (-x) w) (Iic 0) 0 :=
        ((h9 w hw).2.comp_of_eq (continuous_neg.continuousWithinAt (x := (0 : ℝ)))
          (fun _ hx ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hx))) neg_zero).neg.congr
          (fun _ _ ↦ (Pi.neg_apply _ _).symm)
          (by simp only [Pi.neg_apply, Function.comp_apply, neg_zero])
      exact hc)⟩⟩

private theorem tendsto_signed_sqrt {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a)
    (s : ℝ) (S : Set ℝ) :
    Tendsto (fun w ↦ ((s * Real.sqrt (f w) : ℝ) : ℂ)) (𝓝[S] a)
      (𝓝 ((s * Real.sqrt (f a) : ℝ) : ℂ)) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul hf.sqrt.tendsto)).mono_left nhdsWithin_le_nhds

private theorem conv_sqrt_zero {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < f a) (hg : g a = 0)
    (hf_c : ContinuousAt f a) (hg_c : ContinuousAt g a)
    (su sv : ℝ) (hsu : su ≠ 0) (S : Set ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun w ↦ ((su * Real.sqrt (f w) : ℝ) : ℂ)) (𝓝[S] a) (𝓝 (c * (1 : ℂ))) ∧
      Tendsto (fun w ↦ ((sv * Real.sqrt (g w) : ℝ) : ℂ)) (𝓝[S] a) (𝓝 (c * (0 : ℂ))) :=
  ⟨(su * Real.sqrt (f a) : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsu)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'),
    by simpa only [mul_one, Complex.ofReal_mul] using tendsto_signed_sqrt hf_c su S,
    by simpa only [hg, Real.sqrt_zero, mul_zero,
      Complex.ofReal_zero] using tendsto_signed_sqrt hg_c sv S⟩

private theorem conv_zero_sqrt {f g : ℝ → ℝ} {a : ℝ} (hf : f a = 0) (hg : 0 < g a)
    (hf_c : ContinuousAt f a) (hg_c : ContinuousAt g a)
    (su sv : ℝ) (hsv : sv ≠ 0) (S : Set ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun w ↦ ((su * Real.sqrt (f w) : ℝ) : ℂ)) (𝓝[S] a) (𝓝 (c * (0 : ℂ))) ∧
      Tendsto (fun w ↦ ((sv * Real.sqrt (g w) : ℝ) : ℂ)) (𝓝[S] a) (𝓝 (c * (1 : ℂ))) :=
  ⟨(sv * Real.sqrt (g a) : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsv)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hg).ne'),
    by simpa only [hf, Real.sqrt_zero, mul_zero, Complex.ofReal_zero] using
      tendsto_signed_sqrt hf_c su S,
    by simpa only [mul_one, Complex.ofReal_mul] using tendsto_signed_sqrt hg_c sv S⟩

private noncomputable def dpA_right (y : ℝ) : ℝ × ℝ :=
  (deriv (fun z ↦ (pA_right z).1) y, deriv (fun z ↦ (pA_right z).2) y)

private noncomputable def dpB_right (y : ℝ) : ℝ × ℝ :=
  (deriv (fun z ↦ (pB_right z).1) y, deriv (fun z ↦ (pB_right z).2) y)

private noncomputable def uR_A (x w : ℝ) : ℝ := (floquetExt 1 4 1 2 lamDec pA_right x w).1
private noncomputable def vR_A (x w : ℝ) : ℝ := (floquetExt 1 4 1 2 lamDec pA_right x w).2
private noncomputable def ϕR_A (x w : ℝ) : ℝ :=
  (dfloquetExt 1 4 1 2 lamDec (deriv lamDec) pA_right dpA_right x w).1
private noncomputable def ψR_A (x w : ℝ) : ℝ :=
  (dfloquetExt 1 4 1 2 lamDec (deriv lamDec) pA_right dpA_right x w).2

private noncomputable def uR_B (x w : ℝ) : ℝ := (floquetExt 4 1 2 1 lamDec pB_right x w).1
private noncomputable def vR_B (x w : ℝ) : ℝ := (floquetExt 4 1 2 1 lamDec pB_right x w).2
private noncomputable def ϕR_B (x w : ℝ) : ℝ :=
  (dfloquetExt 4 1 2 1 lamDec (deriv lamDec) pB_right dpB_right x w).1
private noncomputable def ψR_B (x w : ℝ) : ℝ :=
  (dfloquetExt 4 1 2 1 lamDec (deriv lamDec) pB_right dpB_right x w).2

private noncomputable def uA_low (x : ℝ) : ℂ :=
  ((floquetExt 1 4 1 2 (fun _ ↦ -1) (fun _ ↦ (1, 0)) x gapLow).1 : ℂ)
private noncomputable def vA_low (x : ℝ) : ℂ :=
  ((floquetExt 1 4 1 2 (fun _ ↦ -1) (fun _ ↦ (1, 0)) x gapLow).2 : ℂ)
private noncomputable def uA_high (x : ℝ) : ℂ :=
  ((floquetExt 1 4 1 2 (fun _ ↦ -1) (fun _ ↦ (0, 1)) x gapHigh).1 : ℂ)
private noncomputable def vA_high (x : ℝ) : ℂ :=
  ((floquetExt 1 4 1 2 (fun _ ↦ -1) (fun _ ↦ (0, 1)) x gapHigh).2 : ℂ)

private noncomputable def uB_low (x : ℝ) : ℂ :=
  ((floquetExt 4 1 2 1 (fun _ ↦ -1) (fun _ ↦ (0, 1)) x gapLow).1 : ℂ)
private noncomputable def vB_low (x : ℝ) : ℂ :=
  ((floquetExt 4 1 2 1 (fun _ ↦ -1) (fun _ ↦ (0, 1)) x gapLow).2 : ℂ)
private noncomputable def uB_high (x : ℝ) : ℂ :=
  ((floquetExt 4 1 2 1 (fun _ ↦ -1) (fun _ ↦ (1, 0)) x gapHigh).1 : ℂ)
private noncomputable def vB_high (x : ℝ) : ℂ :=
  ((floquetExt 4 1 2 1 (fun _ ↦ -1) (fun _ ↦ (1, 0)) x gapHigh).2 : ℂ)

private theorem traceHalf_endpoints : traceHalf gapLow = -1 ∧ traceHalf gapHigh = -1 := by
  constructor <;> [rw [traceHalf, gapLow_def]; rw [traceHalf, gapHigh_def]] <;>
    · rw [mul_div_cancel_left₀ _ (by norm_num), Real.cos_arccos (by norm_num) (by norm_num)]
      norm_num

private theorem cellA_right_props :
    SideBundle 1 4 (Ici 0) (Ioi 0) atTop uR_A vR_A ϕR_A ψR_A :=
  right_side_bundle (ε₁ := 1) (ε₂ := 4) (c₁ := 1) (c₂ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_ne_zero (by norm_num) pA_right
    (fun w hw ↦ ⟨(p_diff hw).1, (p_diff hw).2.1⟩)
    (fun w hw ↦ ⟨(Real.sqrt_pos.mpr (coeff_pos hw).1).ne',
      (Real.sqrt_pos.mpr (coeff_pos hw).2.1).ne'⟩)
    (fun w hw ↦ (eig_right hw).1)

private theorem cellB_right_props :
    SideBundle 4 1 (Ici 0) (Ioi 0) atTop uR_B vR_B ϕR_B ψR_B :=
  right_side_bundle (ε₁ := 4) (ε₂ := 1) (c₁ := 2) (c₂ := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_ne_zero pB_right
    (fun w hw ↦ ⟨(p_diff hw).2.2.1, (p_diff hw).2.2.2⟩)
    (fun w hw ↦ ⟨(Real.sqrt_pos.mpr (coeff_pos hw).2.2.1).ne',
      neg_ne_zero.mpr (Real.sqrt_pos.mpr (coeff_pos hw).2.2.2).ne'⟩)
    (fun w hw ↦ (eig_right hw).2)

private theorem cellA_left_props :
    SideBundle 1 4 (Iic 0) (Iio 0) atBot (fun x w ↦ uR_A (-x) w) (fun x w ↦ -vR_A (-x) w)
      (fun x w ↦ ϕR_A (-x) w) (fun x w ↦ -ψR_A (-x) w) :=
  reflect_right_to_left cellA_right_props

private theorem cellA_modes :
    IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps 1 4 x) cellS Real.pi gapLow (gapLow ^ 2 : ℂ)
        uA_low vA_low ∧
      IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps 1 4 x) cellS Real.pi gapHigh (gapHigh ^ 2 : ℂ)
        uA_high vA_high ∧
      ((IsSymmetricCellFn uA_low ∧ IsAntisymmetricCellFn uA_high) ∨
        (IsAntisymmetricCellFn uA_low ∧ IsSymmetricCellFn uA_high)) ∧
      bulkIndex uA_low = -1 ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (uR_A 0 w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * uA_low 0)) ∧
        Tendsto (fun w ↦ (vR_A 0 w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * vA_low 0))) ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (uR_A 0 w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * uA_high 0)) ∧
        Tendsto (fun w ↦ (vR_A 0 w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * vA_high 0))) ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (uR_A (-0) w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * uA_low 0)) ∧
        Tendsto (fun w ↦ (-vR_A (-0) w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * vA_low 0))) ∧
      (∃ c : ℂ, c ≠ 0 ∧
        Tendsto (fun w ↦ (uR_A (-0) w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * uA_high 0)) ∧
        Tendsto (fun w ↦ (-vR_A (-0) w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * vA_high 0))) := by
  have heL : cellState 1 4 1 2 gapLow (1, 0) 1 = (-(1 : ℝ), -(0 : ℝ)) := by
    rw [cellA_step_one gapLow_pos.ne', traceHalf_endpoints.1, coeff_endpoints.1.2.1]
    ext <;> ring
  have heH : cellState 1 4 1 2 gapHigh (0, 1) 1 = (-(0 : ℝ), -(1 : ℝ)) := by
    rw [cellA_step_one (gapLow_pos.trans gapLow_lt_gapHigh).ne', traceHalf_endpoints.2,
      coeff_endpoints.1.2.2.1]; ext <;> ring
  have mL := edge_mode_props (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    (by norm_num) gapLow_pos (1, 0) (by norm_num) heL
  have mH := edge_mode_props (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    (by norm_num) (gapLow_pos.trans gapLow_lt_gapHigh) (0, 1) (by norm_num) heH
  obtain ⟨hanti, hbi⟩ := mL.2.1 rfl; obtain ⟨hsym, _⟩ := mH.2.2 rfl
  have hzL : uA_low 0 = 1 ∧ vA_low 0 = 0 := by simp [uA_low, vA_low, floquetExt_zero]
  have hzH : uA_high 0 = 0 ∧ vA_high 0 = 1 := by simp [uA_high, vA_high, floquetExt_zero]
  have huf : ∀ w, uR_A 0 w = 1 * Real.sqrt (bA w) := fun w ↦ by
    simp [uR_A, floquetExt_zero, pA_right]
  have hvf : ∀ w, vR_A 0 w = 1 * Real.sqrt (cA w) := fun w ↦ by
    simp [vR_A, floquetExt_zero, pA_right]
  have hL := fun (sv : ℝ) ↦ conv_sqrt_zero coeff_endpoints.1.1
    coeff_endpoints.1.2.1 (coeff_diff_cont gapLow_pos).2.1.continuousAt
    (coeff_diff_cont gapLow_pos).2.2.1.continuousAt 1 sv one_ne_zero (Ioi gapLow)
  have hH := fun (sv : ℝ) (hsv : sv ≠ 0) ↦ conv_zero_sqrt
    coeff_endpoints.1.2.2.1 coeff_endpoints.1.2.2.2
    (coeff_diff_cont (gapLow_pos.trans gapLow_lt_gapHigh)).2.1.continuousAt
    (coeff_diff_cont (gapLow_pos.trans gapLow_lt_gapHigh)).2.2.1.continuousAt
    1 sv hsv (Iio gapHigh)
  refine ⟨mL.1, mH.1, Or.inr ⟨hanti, hsym⟩, hbi, ?_, ?_, ?_, ?_⟩
  · simpa only [← huf, ← hvf, hzL.1, hzL.2] using hL 1
  · simpa only [← huf, ← hvf, hzH.1, hzH.2] using hH 1 one_ne_zero
  · simpa only [← huf, ← hvf, hzL.1, hzL.2, neg_mul, one_mul, neg_zero, Complex.ofReal_neg]
      using hL (-1)
  · simpa only [← huf, ← hvf, hzH.1, hzH.2, neg_mul, one_mul, neg_zero, Complex.ofReal_neg]
      using hH (-1) (by norm_num)

private theorem cellB_modes :
    IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps 4 1 x) cellS Real.pi gapLow (gapLow ^ 2 : ℂ)
        uB_low vB_low ∧
      IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps 4 1 x) cellS Real.pi gapHigh (gapHigh ^ 2 : ℂ)
        uB_high vB_high ∧
      ((IsSymmetricCellFn uB_low ∧ IsAntisymmetricCellFn uB_high) ∨
        (IsAntisymmetricCellFn uB_low ∧ IsSymmetricCellFn uB_high)) ∧
      bulkIndex uB_low = 1 ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (uR_B 0 w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * uB_low 0)) ∧
        Tendsto (fun w ↦ (vR_B 0 w : ℂ)) (𝓝[>] gapLow) (𝓝 (c * vB_low 0))) ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (uR_B 0 w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * uB_high 0)) ∧
        Tendsto (fun w ↦ (vR_B 0 w : ℂ)) (𝓝[<] gapHigh) (𝓝 (c * vB_high 0))) := by
  have heL : cellState 4 1 2 1 gapLow (0, 1) 1 = (-(0 : ℝ), -(1 : ℝ)) := by
    rw [cellB_step_one gapLow_pos.ne', traceHalf_endpoints.1, coeff_endpoints.2.1]; ext <;> ring
  have heH : cellState 4 1 2 1 gapHigh (1, 0) 1 = (-(1 : ℝ), -(0 : ℝ)) := by
    rw [cellB_step_one (gapLow_pos.trans gapLow_lt_gapHigh).ne', traceHalf_endpoints.2,
      coeff_endpoints.2.2.2.2]; ext <;> ring
  have mL := edge_mode_props (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_ne_zero gapLow_pos (0, 1) (by norm_num) heL
  have mH := edge_mode_props (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_ne_zero (gapLow_pos.trans gapLow_lt_gapHigh) (1, 0) (by norm_num) heH
  obtain ⟨hsym, hbi⟩ := mL.2.2 rfl; obtain ⟨hanti, _⟩ := mH.2.1 rfl
  have hzL : uB_low 0 = 0 ∧ vB_low 0 = 1 := by simp [uB_low, vB_low, floquetExt_zero]
  have hzH : uB_high 0 = 1 ∧ vB_high 0 = 0 := by simp [uB_high, vB_high, floquetExt_zero]
  have huf : ∀ w, uR_B 0 w = 1 * Real.sqrt (βB w) := fun w ↦ by
    simp [uR_B, floquetExt_zero, pB_right]
  have hvf : ∀ w, vR_B 0 w = (-1) * Real.sqrt (γB w) := fun w ↦ by
    simp [vR_B, floquetExt_zero, pB_right]
  refine ⟨mL.1, mH.1, Or.inl ⟨hsym, hanti⟩, hbi, ?_, ?_⟩
  · simpa only [← huf, ← hvf, hzL.1, hzL.2] using conv_zero_sqrt coeff_endpoints.2.1
      coeff_endpoints.2.2.1 (coeff_diff_cont gapLow_pos).2.2.2.1.continuousAt
      (coeff_diff_cont gapLow_pos).2.2.2.2.continuousAt 1 (-1) (by norm_num) (Ioi gapLow)
  · simpa only [← huf, ← hvf, hzH.1, hzH.2] using conv_sqrt_zero coeff_endpoints.2.2.2.1
      coeff_endpoints.2.2.2.2
      (coeff_diff_cont (gapLow_pos.trans gapLow_lt_gapHigh)).2.2.2.1.continuousAt
      (coeff_diff_cont (gapLow_pos.trans gapLow_lt_gapHigh)).2.2.2.2.continuousAt 1 (-1)
      one_ne_zero (Iio gapHigh)

private theorem cellA_shared_both :
    (∀ ω ∈ Ioo gapLow gapHigh,
      freqSurfaceImpedanceMinus (fun _ ↦ 1) (fun x w ↦ uR_A (-x) w)
          (fun x w ↦ layerEps 1 4 x * (-vR_A (-x) w)) 0 ω +
        freqSurfaceImpedancePlus (fun _ ↦ 1) uR_A (fun x w ↦ layerEps 1 4 x * vR_A x w) 0 ω ≠ 0 ∧
      ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧ HasInterfaceGluing (fun _ ↦ 1)
        (fun x ↦ uR_A (-x) ω) (fun x ↦ layerEps 1 4 x * (-vR_A (-x) ω))
        (fun x ↦ uR_A x ω) (fun x ↦ layerEps 1 4 x * vR_A x ω) 0 ω c_A c_B) ∧
    (∀ ω ∈ Ioo gapLow gapHigh,
      ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧ HasInterfaceGluing (fun _ ↦ 1)
        (fun x ↦ uR_A (-x) ω) (fun x ↦ layerEps 1 4 x * (-vR_A (-x) ω))
        (fun x ↦ uR_A x ω) (fun x ↦ layerEps 1 4 x * vR_A x ω) 0 ω c_A c_B) := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩ := cellA_left_props
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := cellA_right_props
  obtain ⟨mAL, mAH, hAopp, hbiA, hRcL, hRcH, hLcL, hLcH⟩ := cellA_modes
  have hsum : bulkIndex uA_low + bulkIndex uA_low ≠ 0 := by rw [hbiA]; norm_num
  have hε0 : layerEps 1 4 0 = 1 := layerEps_zero 1 4
  have hεne : ∀ x : ℝ, layerEps 1 4 x ≠ 0 := layerEps_ne_zero one_ne_zero (by norm_num)
  have hεcL : ContinuousWithinAt (layerEps 1 4) (Iic 0) 0 :=
    (layerEps_continuousAt_zero 1 4).continuousWithinAt
  have hεcR : ContinuousWithinAt (layerEps 1 4) (Ici 0) 0 :=
    (layerEps_continuousAt_zero 1 4).continuousWithinAt
  have hW_eq : ∀ u v ϕ ψ : ℝ → ℝ,
      impedanceWronskian (fun y ↦ 1 / layerEps 1 4 y) (fun y ↦ -(0 : ℝ) / layerEps 1 4 y ^ 2)
        u (fun y ↦ layerEps 1 4 y * v y) ϕ (fun y ↦ layerEps 1 4 y * ψ y) =
      fluxWronskian u v ϕ ψ := fun u v ϕ ψ ↦ funext fun y ↦ by
    simp only [impedanceWronskian_apply, fluxWronskian_apply]
    have hy := hεne y; field_simp; ring
  have h1 := no_interface_mode_of_bulkIndex_sum_ne_zero (κ_edge := Real.pi)
    (ε_A := fun x _ ↦ layerEps 1 4 x) (dε_A := fun _ _ ↦ 0)
    (u_A := fun x w ↦ uR_A (-x) w) (u_A' := fun x w ↦ layerEps 1 4 x * (-vR_A (-x) w))
    (ϕ_A := fun x w ↦ ϕR_A (-x) w) (ϕ_A' := fun x w ↦ layerEps 1 4 x * (-ψR_A (-x) w))
    (ε_B := fun x _ ↦ layerEps 1 4 x) (dε_B := fun _ _ ↦ 0) (u_B := uR_A)
    (u_B' := fun x w ↦ layerEps 1 4 x * vR_A x w) (ϕ_B := ϕR_A)
    (ϕ_B' := fun x w ↦ layerEps 1 4 x * ψR_A x w) (ε₁ := fun _ ↦ 1) (S_A := cellS) (S_B := cellS)
    (μ₀_A := 1) (μ₀_B := 1) (Or.inr rfl) gapLow_lt_gapHigh gapLow_lt_gapHigh one_pos one_pos
    (fun _ h ↦ mem_gap_pos h) (fun _ h ↦ mem_gap_pos h) cellS_sym cellS_sym cellS_fin cellS_fin
    continuousOn_const continuousOn_const (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ hε0) (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ x _ _ ↦ hεne x)
    (fun _ _ _ _ _ ↦ le_rfl) hL1 (hL2.const_mul 1 |>.congr fun _ _ ↦ by simp [hε0])
    (fun w hw ↦ by simp only [hε0]; exact mul_ne_zero one_ne_zero (hL3 w hw))
    (fun w hw ↦ (hL9 w hw).1)
    (fun w hw ↦ (hεcL.mul (hL9 w hw).2).congr
      (fun _ _ ↦ by simp only [Pi.mul_apply]) (by simp only [Pi.mul_apply, neg_zero]))
    (fun w hw ↦ (hL4 w hw).1)
    (fun w hw ↦ by simpa only [hε0, one_mul] using (hL4 w hw).2.const_mul (layerEps 1 4 0))
    (fun w hw x hx hxS ↦ (hL5 w hw x hxS).1)
    (fun w hw x hx hxS ↦ (hL5 w hw x hxS).2.2.1.congr_deriv (by ring))
    (fun w hw x _ hxS ↦
      (hL5 w hw x hxS).2.1.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; field_simp [hεne y]))
    (fun w hw x _ hxS ↦
      (hL5 w hw x hxS).2.2.2.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; field_simp [hεne y]; ring))
    (fun w hw ↦ by rw [hW_eq]; exact hL6 w hw) (fun w hw ↦ by rw [hW_eq]; exact hL7 w hw)
    (fun w hw ↦ (hL8 w hw).1) (fun w hw ↦ (hL8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 1 4) (layerEps_sym 1 4) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mAL mAH hAopp
    (by simpa only [one_div_one, one_mul, hε0, Complex.ofReal_neg] using hLcL)
    (by simpa only [one_div_one, one_mul, hε0, Complex.ofReal_neg] using hLcH)
    (fun _ _ ↦ hε0) (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ x _ _ ↦ hεne x)
    (fun _ _ _ _ _ ↦ le_rfl) hR1 (hR2.const_mul 1 |>.congr fun _ _ ↦ by simp [hε0])
    (fun w hw ↦ by simp only [hε0]; exact mul_ne_zero one_ne_zero (hR3 w hw))
    (fun w hw ↦ (hR9 w hw).1)
    (fun w hw ↦ (hεcR.mul (hR9 w hw).2).congr
      (fun _ _ ↦ by simp only [Pi.mul_apply]) (by simp only [Pi.mul_apply]))
    (fun w hw ↦ (hR4 w hw).1)
    (fun w hw ↦ by simpa only [hε0, one_mul] using (hR4 w hw).2.const_mul (layerEps 1 4 0))
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).1)
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.2.1.congr_deriv (by ring))
    (fun w hw x _ hxS ↦
      (hR5 w hw x hxS).2.1.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; field_simp [hεne y]))
    (fun w hw x _ hxS ↦
      (hR5 w hw x hxS).2.2.2.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; field_simp [hεne y]; ring))
    (fun w hw ↦ by rw [hW_eq]; exact hR6 w hw) (fun w hw ↦ by rw [hW_eq]; exact hR7 w hw)
    (fun w hw ↦ (hR8 w hw).1) (fun w hw ↦ (hR8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 1 4) (layerEps_sym 1 4) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mAL mAH hAopp
    (by simpa only [one_div_one, one_mul, hε0] using hRcL)
    (by simpa only [one_div_one, one_mul, hε0] using hRcH) hsum
  rw [max_self, min_self] at h1
  exact ⟨h1, fun ω hω ↦ (h1 ω hω).2⟩

/-- Joint non-vacuity witness for `flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero` on
the mirror-symmetric 3-layer dielectric cells `cellA` (`1, 4, 1`) and `cellB` (`4, 1, 4`) over the
shared `κ = π` band gap `(2 arccos(2/3), 2 arccos(1/3))` with `𝒥_A + 𝒥_B = 0`. -/
theorem nonvacuity_flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero :
    let ω_low : ℝ := 2 * Real.arccos (2 / 3)
    let ω_high : ℝ := 2 * Real.arccos (1 / 3)
    ω_low < ω_high ∧
      ∃ (ε_A ε_B u_A v_A u_B v_B : ℝ → ℝ → ℝ) (S : Set ℝ) (u_A_low u_B_low : ℝ → ℂ),
        bulkIndex u_A_low = -1 ∧ bulkIndex u_B_low = 1 ∧
        bulkIndex u_A_low + bulkIndex u_B_low = 0 ∧
        ∃! ω_m ∈ Ioo ω_low ω_high,
          -(ConservationLaw.leftLimit (fun x ↦ u_A x ω_m) 0 /
              ConservationLaw.leftLimit (fun x ↦ v_A x ω_m) 0) +
            ConservationLaw.rightLimit (fun x ↦ u_B x ω_m) 0 /
              ConservationLaw.rightLimit (fun x ↦ v_B x ω_m) 0 = 0 ∧
          ∃ c_A c_B : ℝ, c_A ≠ 0 ∧ c_B ≠ 0 ∧
            HasFluxInterfaceGluing (fun x ↦ u_A x ω_m) (fun x ↦ v_A x ω_m)
              (fun x ↦ u_B x ω_m) (fun x ↦ v_B x ω_m) 0 c_A c_B ∧
            let u_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * u_A x ω_m else c_B * u_B x ω_m
            let v_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * v_A x ω_m else c_B * v_B x ω_m
            ContinuousAt u_mode 0 ∧ ContinuousAt v_mode 0 ∧ (∃ x : ℝ, u_mode x ≠ 0) ∧
              Integrable (fun x : ℝ ↦ u_mode x ^ 2) ∧
              (∀ x ∈ Iio (0 : ℝ), x ∉ S →
                HasDerivAt u_mode (ε_A x ω_m * v_mode x) x ∧
                  HasDerivAt v_mode (-1 * ω_m ^ 2 * u_mode x) x) ∧
              (∀ x ∈ Ioi (0 : ℝ), x ∉ S →
                HasDerivAt u_mode (ε_B x ω_m * v_mode x) x ∧
                  HasDerivAt v_mode (-1 * ω_m ^ 2 * u_mode x) x) := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩ := cellA_left_props
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := cellB_right_props
  obtain ⟨mAL, mAH, hAopp, hbiA, _, _, hLcL, hLcH⟩ := cellA_modes
  obtain ⟨mBL, mBH, hBopp, hbiB, hBcL, hBcH⟩ := cellB_modes
  have hsum : bulkIndex uA_low + bulkIndex uB_low = 0 := by rw [hbiA, hbiB]; ring
  have hmain := flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero (κ_edge := Real.pi)
    (ε_A := fun x _ ↦ layerEps 1 4 x) (dε_A := fun _ _ ↦ 0) (u_A := fun x w ↦ uR_A (-x) w)
    (v_A := fun x w ↦ -vR_A (-x) w) (ϕ_A := fun x w ↦ ϕR_A (-x) w)
    (ψ_A := fun x w ↦ -ψR_A (-x) w) (ε_B := fun x _ ↦ layerEps 4 1 x) (dε_B := fun _ _ ↦ 0)
    (u_B := uR_B) (v_B := vR_B) (ϕ_B := ϕR_B) (ψ_B := ψR_B) (S_A := cellS) (S_B := cellS)
    (μ₀_A := 1) (μ₀_B := 1) (Or.inr rfl) gapLow_lt_gapHigh gapLow_lt_gapHigh one_pos one_pos
    (fun _ h ↦ mem_gap_pos h) (fun _ h ↦ mem_gap_pos h) cellS_sym cellS_sym cellS_fin cellS_fin
    hL1 hL2 hL3 (fun _ _ _ _ _ ↦ le_rfl) (fun w hw ↦ (hL4 w hw).1) (fun w hw ↦ (hL4 w hw).2)
    (fun w hw x _ hxS ↦ (hL5 w hw x hxS).1) (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.1)
    (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.2.1) (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.2.2)
    hL6 hL7 (fun w hw ↦ (hL8 w hw).1) (fun w hw ↦ (hL8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 1 4) (layerEps_sym 1 4) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mAL mAH hAopp
    (by simpa only [Complex.ofReal_neg] using hLcL)
    (by simpa only [Complex.ofReal_neg] using hLcH)
    hR1 hR2 hR3 (fun _ _ _ _ _ ↦ le_rfl) (fun w hw ↦ (hR4 w hw).1) (fun w hw ↦ (hR4 w hw).2)
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).1) (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.1)
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.2.1) (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.2.2)
    hR6 hR7 (fun w hw ↦ (hR8 w hw).1) (fun w hw ↦ (hR8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 4 1) (layerEps_sym 4 1) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mBL mBH hBopp hBcL hBcH
    (fun w hw ↦ (hL9 w hw).1) (fun w hw ↦ (hL9 w hw).2) (fun w hw ↦ (hR9 w hw).1)
    (fun w hw ↦ (hR9 w hw).2) (by simpa only [max_self, min_self] using gapLow_lt_gapHigh) hsum
  rw [max_self, min_self] at hmain
  rw [← gapLow_def, ← gapHigh_def]
  exact ⟨gapLow_lt_gapHigh, _, _, _, _, _, _, cellS, uA_low, uB_low, hbiA, hbiB, hsum, hmain⟩

/-- Joint non-vacuity witness for `flux_no_interface_mode_of_bulkIndex_sum_ne_zero`: placing
`cellA` on both half-lines yields `𝒥_A + 𝒥_A = -2 ≠ 0` and rules out nontrivial flux gluing. -/
theorem nonvacuity_flux_no_interface_mode_of_bulkIndex_sum_ne_zero :
    let ω_low : ℝ := 2 * Real.arccos (2 / 3)
    let ω_high : ℝ := 2 * Real.arccos (1 / 3)
    ω_low < ω_high ∧
      ∃ (u_A v_A u_B v_B : ℝ → ℝ → ℝ) (u_A_low : ℝ → ℂ),
        bulkIndex u_A_low = -1 ∧ bulkIndex u_A_low + bulkIndex u_A_low ≠ 0 ∧
        ∀ ω ∈ Ioo ω_low ω_high,
          -(ConservationLaw.leftLimit (fun x ↦ u_A x ω) 0 /
              ConservationLaw.leftLimit (fun x ↦ v_A x ω) 0) +
            ConservationLaw.rightLimit (fun x ↦ u_B x ω) 0 /
              ConservationLaw.rightLimit (fun x ↦ v_B x ω) 0 ≠ 0 ∧
          ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
            HasFluxInterfaceGluing (fun x ↦ u_A x ω) (fun x ↦ v_A x ω)
              (fun x ↦ u_B x ω) (fun x ↦ v_B x ω) 0 c_A c_B := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩ := cellA_left_props
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := cellA_right_props
  obtain ⟨mAL, mAH, hAopp, hbiA, hRcL, hRcH, hLcL, hLcH⟩ := cellA_modes
  have hsum : bulkIndex uA_low + bulkIndex uA_low ≠ 0 := by rw [hbiA]; norm_num
  have hmain := flux_no_interface_mode_of_bulkIndex_sum_ne_zero (κ_edge := Real.pi)
    (ε_A := fun x _ ↦ layerEps 1 4 x) (dε_A := fun _ _ ↦ 0) (u_A := fun x w ↦ uR_A (-x) w)
    (v_A := fun x w ↦ -vR_A (-x) w) (ϕ_A := fun x w ↦ ϕR_A (-x) w)
    (ψ_A := fun x w ↦ -ψR_A (-x) w) (ε_B := fun x _ ↦ layerEps 1 4 x) (dε_B := fun _ _ ↦ 0)
    (u_B := uR_A) (v_B := vR_A) (ϕ_B := ϕR_A) (ψ_B := ψR_A) (S_A := cellS) (S_B := cellS)
    (μ₀_A := 1) (μ₀_B := 1) (Or.inr rfl) gapLow_lt_gapHigh gapLow_lt_gapHigh one_pos one_pos
    (fun _ h ↦ mem_gap_pos h) (fun _ h ↦ mem_gap_pos h) cellS_sym cellS_sym cellS_fin cellS_fin
    hL1 hL2 hL3 (fun _ _ _ _ _ ↦ le_rfl) (fun w hw ↦ (hL4 w hw).1) (fun w hw ↦ (hL4 w hw).2)
    (fun w hw x _ hxS ↦ (hL5 w hw x hxS).1) (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.1)
    (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.2.1) (fun w hw x _ hxS ↦ (hL5 w hw x hxS).2.2.2)
    hL6 hL7 (fun w hw ↦ (hL8 w hw).1) (fun w hw ↦ (hL8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 1 4) (layerEps_sym 1 4) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mAL mAH hAopp
    (by simpa only [Complex.ofReal_neg] using hLcL)
    (by simpa only [Complex.ofReal_neg] using hLcH)
    hR1 hR2 hR3 (fun _ _ _ _ _ ↦ le_rfl) (fun w hw ↦ (hR4 w hw).1) (fun w hw ↦ (hR4 w hw).2)
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).1) (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.1)
    (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.2.1) (fun w hw x _ hxS ↦ (hR5 w hw x hxS).2.2.2)
    hR6 hR7 (fun w hw ↦ (hR8 w hw).1) (fun w hw ↦ (hR8 w hw).2) (fun _ _ ↦ by simp)
    (layerEps_sym 1 4) (layerEps_sym 1 4) ⟨_, fun x _ ↦ layerEps_abs_le x⟩
    ⟨_, fun x _ ↦ layerEps_abs_le x⟩ mAL mAH hAopp hRcL hRcH
    (fun w hw ↦ (hL9 w hw).1) (fun w hw ↦ (hL9 w hw).2) (fun w hw ↦ (hR9 w hw).1)
    (fun w hw ↦ (hR9 w hw).2) hsum
  rw [max_self, min_self] at hmain
  rw [← gapLow_def, ← gapHigh_def]
  exact ⟨gapLow_lt_gapHigh, _, _, _, _, uA_low, hbiA, hsum, hmain⟩

/-- Joint non-vacuity witness for `no_interface_mode_of_bulkIndex_sum_ne_zero` with interface
permittivity `ε₁(ω) = 1`. -/
theorem nonvacuity_no_interface_mode_of_bulkIndex_sum_ne_zero :
    let ω_low : ℝ := 2 * Real.arccos (2 / 3)
    let ω_high : ℝ := 2 * Real.arccos (1 / 3)
    let ε₁ : ℝ → ℝ := fun _ ↦ 1
    ω_low < ω_high ∧
      ∃ (u_A u_A' u_B u_B' : ℝ → ℝ → ℝ) (u_A_low : ℝ → ℂ),
        bulkIndex u_A_low = -1 ∧ bulkIndex u_A_low + bulkIndex u_A_low ≠ 0 ∧
        ∀ ω ∈ Ioo ω_low ω_high,
          freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω +
            freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω ≠ 0 ∧
          ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
            HasInterfaceGluing ε₁ (fun x ↦ u_A x ω) (fun x ↦ u_A' x ω)
              (fun x ↦ u_B x ω) (fun x ↦ u_B' x ω) 0 ω c_A c_B := by
  rw [← gapLow_def, ← gapHigh_def]
  exact ⟨gapLow_lt_gapHigh, _, _, _, _, uA_low, cellA_modes.2.2.2.1,
    by rw [cellA_modes.2.2.2.1]; norm_num, cellA_shared_both.1⟩

/-- Joint non-vacuity witness for `no_interface_gluing_of_bulkIndex_sum_ne_zero` with interface
permittivity `ε₁(ω) = 1`. -/
theorem nonvacuity_no_interface_gluing_of_bulkIndex_sum_ne_zero :
    let ω_low : ℝ := 2 * Real.arccos (2 / 3)
    let ω_high : ℝ := 2 * Real.arccos (1 / 3)
    let ε₁ : ℝ → ℝ := fun _ ↦ 1
    ω_low < ω_high ∧
      ∃ (u_A u_A' u_B u_B' : ℝ → ℝ → ℝ) (u_A_low : ℝ → ℂ),
        bulkIndex u_A_low = -1 ∧ bulkIndex u_A_low + bulkIndex u_A_low ≠ 0 ∧
        ∀ ω ∈ Ioo ω_low ω_high,
          ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
            HasInterfaceGluing ε₁ (fun x ↦ u_A x ω) (fun x ↦ u_A' x ω)
              (fun x ↦ u_B x ω) (fun x ↦ u_B' x ω) 0 ω c_A c_B := by
  rw [← gapLow_def, ← gapHigh_def]
  exact ⟨gapLow_lt_gapHigh, _, _, _, _, uA_low, cellA_modes.2.2.2.1,
    by rw [cellA_modes.2.2.2.1]; norm_num, cellA_shared_both.2⟩

end Papers.arxiv_2311_05998
