module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.NonDissipativeBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Counterexamples and Non-Vacuity Witnesses for Section 5.1

Formalizes the smooth truncated-linear + rational `FlockingParams` constructor
(`mkSmoothTruncatedLinearParams`), smooth counterexamples refuting the un-repaired Section 5.1
claims and remarks in Dykhovychnyi and Panchenko (`arXiv:2311.05181`), and a joint overdamped
vanishing-forcing witness under standard Lean axioms.

## Main declarations

- **Smooth parameter constructor**: `mkSmoothTruncatedLinearParams`,
  `hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams`,
  `posAlignmentForce_mkSmoothTruncatedLinearParams`,
  `posAlignmentForce_mkSmoothTruncatedLinearParams_of_ge`,
  `velAlignmentForce_mkSmoothTruncatedLinearParams`,
  `hasApproxLinearForces_mkSmoothTruncatedLinearParams`.
- **Counterexamples**: `counterexample_lemma3_reduced_decay`,
  `counterexample_lemma4_full_vel_bound`, `counterexample_eq_ch_conservative`,
  `counterexample_thm3_underdamped`, `counterexample_thm4_pos_repeated`,
  `counterexample_thm4_vel_and_corr1`, `counterexample_remark_random_critically_damped`, and
  `remark_gamma_near_one_blowup`.
- **Non-vacuity witness**: `exists_overdamped_and_vanishing_forcing_witness`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral Set

public section

/-! ### 1. Smooth truncated-linear + rational parameter constructor -/

private lemma strictMonoOn_smoothRational {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (fun s : ℝ ↦ s ^ 3 / (ε ^ 2 + s ^ 2)) (Ioi 0) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3 / (ε ^ 2 + x ^ 2))
      (s ^ 2 * (3 * ε ^ 2 + s ^ 2) / (ε ^ 2 + s ^ 2) ^ 2) s := fun s ↦ by
    have hden_pos : 0 < ε ^ 2 + s ^ 2 := by positivity
    refine ((hasDerivAt_pow 3 s).div ((hasDerivAt_pow 2 s).const_add (ε ^ 2))
      hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x _ ↦ (hderiv x).differentiableAt.continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  rw [(hderiv x).deriv]; positivity

private lemma hasDerivAt_of_Iic_Ici_local {f : ℝ → ℝ} {d c : ℝ}
    (hle : HasDerivWithinAt f d (Iic c) c) (hge : HasDerivWithinAt f d (Ici c) c) :
    HasDerivAt f d c := by
  have hunion := hle.union hge
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma contDiff_smoothRationalGen_local {γ ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun s : ℝ ↦ if s ≤ 0 then 0 else γ * (s ^ 3 / (ε ^ 2 + s ^ 2) / s)) := by
  let d : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2
  have hrat_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ γ * x ^ 2 / (ε ^ 2 + x ^ 2))
      (2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2) s := fun s ↦ by
    have hden_pos : 0 < ε ^ 2 + s ^ 2 := by positivity
    refine (((hasDerivAt_pow 2 s).const_mul γ).div
      ((hasDerivAt_pow 2 s).const_add (ε ^ 2)) hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hhas : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ if x ≤ 0 then 0 else γ * (x ^ 3 / (ε ^ 2 + x ^ 2) / x)) (d s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [show d s = 0 by simp [d, hs_neg.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hs_neg] with x hx; simp [hx.le]
    · rw [show d 0 = 0 by simp [d]]
      refine hasDerivAt_of_Iic_Ici_local
        ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
          (fun x hx ↦ by simp [mem_Iic.mp hx]) (by simp)) ?_
      have hr0 := ((hrat_deriv 0).congr_deriv
        (by ring : 2 * γ * ε ^ 2 * 0 / (ε ^ 2 + 0 ^ 2) ^ 2 = 0)).hasDerivWithinAt (s := Ici 0)
      refine hr0.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
      · simp
      · simp only [not_le.mpr hx_pos, ↓reduceIte]; field_simp [hx_pos.ne']
    · rw [show d s = 2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2 by simp [d, not_le.mpr hs_pos]]
      refine (hrat_deriv s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs_pos] with x hx_pos
      simp only [not_le.mpr hx_pos, ↓reduceIte]; field_simp [hx_pos.ne']
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hhas s).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ if x ≤ 0 then 0 else γ * (x ^ 3 / (ε ^ 2 + x ^ 2) / x)) = d from
    funext fun s ↦ (hhas s).deriv]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_
    (fun x hx ↦ by subst hx; simp)
  exact ((continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun x ↦ by dsimp; positivity)).continuousOn

private lemma shiftedBump_antitone {c r : ℝ} (hcr : c < r) :
    Antitone (fun s : ℝ ↦ hermiteBump (r - c) (s - c)) := fun a b hab ↦ by
  rcases le_or_gt (a - c) 0 with ha | ha
  · have hwa : hermiteBump (r - c) (a - c) = 1 := by
      rw [hermiteBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    dsimp only
    rw [hwa]
    exact hermiteBump_le_one _ _
  · exact hermiteBump_antitoneOn (sub_pos.mpr hcr) ha.le (le_trans ha.le (by linarith))
      (by linarith)

private lemma truncatedLinear_pos {rp s : ℝ} (hrp : 0 < rp) (hs : 0 < s) :
    0 < 1 - hermiteBump rp s := by
  rcases le_or_gt rp s with hrs | hrs
  · rw [hermiteBump_eq_zero_of_ge hrp hrs, sub_zero]; exact zero_lt_one
  · rw [hermiteBump_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hrs))]
    have hu0 : 0 < s / rp := div_pos hs hrp
    have hu1 : s / rp < 1 := (div_lt_one hrp).mpr hrs
    rw [show 1 - (1 - 3 * (s / rp) ^ 2 + 2 * (s / rp) ^ 3) =
      (s / rp) ^ 2 * (3 - 2 * (s / rp)) by ring]
    exact mul_pos (sq_pos_of_pos hu0) (by linarith)

private lemma truncatedLinear_strictMono {rp : ℝ} (hrp : 0 < rp) :
    StrictMonoOn (fun s : ℝ ↦ s * (1 - hermiteBump rp s)) (Ioi 0) := fun a ha b hb hab ↦ by
  have ha0 : 0 < a := mem_Ioi.mp ha
  have hb0 : 0 < b := mem_Ioi.mp hb
  have hanti := hermiteBump_antitoneOn hrp ha0.le hb0.le hab.le
  have h1 : 0 < 1 - hermiteBump rp a := truncatedLinear_pos hrp ha0
  have h2 : 1 - hermiteBump rp a ≤ 1 - hermiteBump rp b := by linarith
  calc a * (1 - hermiteBump rp a) < b * (1 - hermiteBump rp a) := mul_lt_mul_of_pos_right hab h1
    _ ≤ b * (1 - hermiteBump rp b) := mul_le_mul_of_nonneg_left h2 hb0.le

/-- Genuine `FlockingParams` constructor with flat-top Hermite cut-off weights `w_C, w_D`,
smooth truncated-linear position profile `k(s) = s(1 - hermiteBump rp s)`, and smooth rational
velocity profile `p(s) = s^3/(ε^2 + s^2)`. -/
noncomputable def mkSmoothTruncatedLinearParams
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) : FlockingParams where
  M := M; hM := hM; A := A; hA := hA; rC := rC; hrC := lt_trans hrcCut hrC
  wC := fun s ↦ hermiteBump (rC - rcCut) (s - rcCut)
  hwC_nonneg := fun _ _ ↦ hermiteBump_nonneg _ _
  hwC_le_one := fun _ _ ↦ hermiteBump_le_one _ _
  hwC_anti := (shiftedBump_antitone hrC).antitoneOn _
  hwC_c1 := (hermiteBump_contDiff (sub_pos.mpr hrC)).comp (contDiff_id.sub contDiff_const)
  hwC_supp := fun s hs ↦ hermiteBump_eq_zero_of_ge (sub_pos.mpr hrC) (by linarith)
  B := B; hB := hB; rD := rD; hrD := lt_trans hrdCut hrD
  wD := fun s ↦ hermiteBump (rD - rdCut) (s - rdCut)
  hwD_nonneg := fun _ _ ↦ hermiteBump_nonneg _ _
  hwD_le_one := fun _ _ ↦ hermiteBump_le_one _ _
  hwD_anti := (shiftedBump_antitone hrD).antitoneOn _
  hwD_c1 := (hermiteBump_contDiff (sub_pos.mpr hrD)).comp (contDiff_id.sub contDiff_const)
  hwD_supp := fun s hs ↦ hermiteBump_eq_zero_of_ge (sub_pos.mpr hrD) (by linarith)
  α := α; hα := hα.le; r0 := 0; hr0 := le_rfl
  k := fun s ↦ s * (1 - hermiteBump rp s)
  hk_pos := fun s hs ↦ mul_pos hs (truncatedLinear_pos hrp hs)
  hk_mono := truncatedLinear_strictMono hrp
  β := β; hβ := hβ.le; v0 := 0; hv0 := le_rfl
  p := fun s ↦ s ^ 3 / (ε ^ 2 + s ^ 2)
  hp_pos := fun _ hs ↦ by positivity
  hp_mono := strictMonoOn_smoothRational hε

/-- Smoothness (`C^1`) of the generating functions for `mkSmoothTruncatedLinearParams`. -/
theorem hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) :
    HasSmoothGeneratingFuncs
      (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
        hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) := by
  rw [hasSmoothGeneratingFuncs_iff]
  have hh : hGen (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
      hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) =
      fun s ↦ α * (1 - hermiteBump rp s) := by
    ext s; rw [hGen_def]
    change (if s ≤ 0 then 0 else α * (s * (1 - hermiteBump rp s) / s)) = _
    by_cases hs : s ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hermiteBump_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hs h), sub_self, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
        mul_div_cancel_left₀ _ (ne_of_gt (lt_of_not_ge hs))]
  have hg : gGen (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
      hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) =
      fun s ↦ if s ≤ 0 then 0 else β * (s ^ 3 / (ε ^ 2 + s ^ 2) / s) := by
    ext s; rw [gGen_def]; rfl
  rw [hh, hg]
  exact ⟨(contDiff_const.mul (contDiff_const.sub (hermiteBump_contDiff hrp))).contDiffOn,
    (contDiff_smoothRationalGen_local hε).contDiffOn⟩

lemma posAlignmentForce_mkSmoothTruncatedLinearParams {d : ℕ}
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) (y : AgentVec d) :
    posAlignmentForce
        (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
          hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) y =
      -(α * (1 - hermiteBump rp ‖y‖)) • y := by
  by_cases hy : y = 0
  · subst hy; simp [posAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [posAlignmentForce_def, hGen_of_gt _ hpos]
    change -(α * (‖y‖ * (1 - hermiteBump rp ‖y‖) / ‖y‖)) • y = _
    rw [mul_div_cancel_left₀ _ hpos.ne']

lemma posAlignmentForce_mkSmoothTruncatedLinearParams_of_ge {d : ℕ}
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) {y : AgentVec d} (hy : rp ≤ ‖y‖) :
    posAlignmentForce
        (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
          hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) y =
      -α • y := by
  rw [posAlignmentForce_mkSmoothTruncatedLinearParams, hermiteBump_eq_zero_of_ge hrp hy,
    sub_zero, mul_one, neg_smul]

lemma velAlignmentForce_mkSmoothTruncatedLinearParams {d : ℕ}
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) (y : AgentVec d) :
    velAlignmentForce
        (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
          hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) y =
      -(β * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
  by_cases hy : y = 0
  · subst hy; simp [velAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [velAlignmentForce_def, gGen_of_gt _ hpos]
    change -(β * (‖y‖ ^ 3 / (ε ^ 2 + ‖y‖ ^ 2) / ‖y‖)) • y = _
    congr 2; field_simp [hpos.ne']

/-- Verification of Assumption 2 (`HasApproxLinearForces`) for `mkSmoothTruncatedLinearParams`. -/
theorem hasApproxLinearForces_mkSmoothTruncatedLinearParams {d : ℕ}
    (M A rC rcCut B rD rdCut α rp β ε Cp Cv : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε)
    (hCp : 0 < Cp) (hCv : 0 < Cv) (hrp_le : α * rp ≤ Cp) (hε_le : β * ε / 2 ≤ Cv) :
    HasApproxLinearForces
      (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
        hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε)
      d α Cp β Cv := by
  rw [hasApproxLinearForces_iff]
  refine ⟨hα, hβ, ?_, ?_⟩
  · rw [isApproxLinear_iff]
    refine ⟨neg_ne_zero.mpr hα.ne', hCp, fun y ↦ ?_⟩
    rw [posAlignmentForce_mkSmoothTruncatedLinearParams]
    have hsub : -(α * (1 - hermiteBump rp ‖y‖)) • y - (-α) • y =
        (α * hermiteBump rp ‖y‖) • y := by
      rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hα.le (hermiteBump_nonneg _ _))]
    by_cases hy : ‖y‖ ≤ rp
    · calc α * hermiteBump rp ‖y‖ * ‖y‖ ≤ α * 1 * rp :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hermiteBump_le_one _ _) hα.le) hy
              (norm_nonneg _) (mul_nonneg hα.le zero_le_one)
        _ = α * rp := by ring
        _ ≤ Cp := hrp_le
    · push Not at hy
      rw [hermiteBump_eq_zero_of_ge hrp hy.le, mul_zero, zero_mul]
      exact hCp.le
  · rw [isApproxLinear_iff]
    refine ⟨neg_ne_zero.mpr hβ.ne', hCv, fun y ↦ ?_⟩
    rw [velAlignmentForce_mkSmoothTruncatedLinearParams]
    have hden_pos : 0 < ε ^ 2 + ‖y‖ ^ 2 := by positivity
    have hsub : -(β * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y - (-β) • y =
        (β * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
      have hsc : -(β * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) - (-β) = β * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2) := by
        field_simp [hden_pos.ne']; ring
      rw [← sub_smul, hsc]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : 2 * ε * ‖y‖ ≤ ε ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (ε - ‖y‖)]
    have hβε : 0 < β * ε := mul_pos hβ hε
    exact ((div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_div_iff₀ hden_pos two_pos).mpr (by nlinarith))).trans hε_le

private lemma velNonlinPart_mkSmoothTruncatedLinearParams {d : ℕ}
    (M A rC rcCut B rD rdCut α rp β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrcCut : 0 < rcCut) (hrC : rcCut < rC)
    (hB : 0 < B) (hrdCut : 0 < rdCut) (hrD : rdCut < rD)
    (hα : 0 < α) (hrp : 0 < rp) (hβ : 0 < β) (hε : 0 < ε) (y : AgentVec d) :
    velNonlinPart
        (mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
          hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε) β y =
      (β * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
  rw [velNonlinPart_apply, velAlignmentForce_mkSmoothTruncatedLinearParams]
  have hden : ε ^ 2 + ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [← add_smul]; congr 1; field_simp [hden]; ring

private lemma contDiff_smoothVelResidual {d : ℕ} {β ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun y : AgentVec d ↦ (β * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y) := by
  have hnorm_sq : ContDiff ℝ 1 (fun y : AgentVec d ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : AgentVec d ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hden : ContDiff ℝ 1 (fun y : AgentVec d ↦ ε ^ 2 + ‖y‖ ^ 2) := contDiff_const.add hnorm_sq
  have hcoeff : ContDiff ℝ 1 (fun y : AgentVec d ↦ β * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) :=
    contDiff_const.div hden (fun y ↦ by positivity)
  exact hcoeff.smul contDiff_id

private lemma exists_virtualLeader_of_contDiff {d : ℕ} {fL : ℝ → AgentVec d}
    (hfL : ContDiff ℝ 1 fL) :
    ∃ ql vl : ℝ → AgentVec d, IsVirtualLeader ql vl fL := by
  let vl : ℝ → AgentVec d := fun t ↦ ∫ τ in (0 : ℝ)..t, fL τ
  let ql : ℝ → AgentVec d := fun t ↦ ∫ τ in (0 : ℝ)..t, vl τ
  have hvl : ∀ t : ℝ, HasDerivAt vl (fL t) t := fun t ↦
    integral_hasDerivAt_right (hfL.continuous.intervalIntegrable 0 t)
      (hfL.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hfL.continuous.continuousAt
  have hvl_cont : Continuous vl := continuous_iff_continuousAt.mpr fun t ↦ (hvl t).continuousAt
  have hql : ∀ t : ℝ, HasDerivAt ql (vl t) t := fun t ↦
    integral_hasDerivAt_right (hvl_cont.intervalIntegrable 0 t)
      (hvl_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hvl_cont.continuousAt
  exact ⟨ql, vl, (isVirtualLeader_iff ql vl fL).mpr ⟨hfL, fun t _ ↦ ⟨hql t, hvl t⟩⟩⟩

private noncomputable def e1 : AgentVec 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e2 : AgentVec 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
private lemma norm_e2 : ‖e2‖ = 1 := by simp [e2, PiLp.norm_single]

private noncomputable def pairX (x : ℝ → ℝ) (t : ℝ) (i : Fin 2) : AgentVec 2 :=
  x t • e1 + (if i = 0 then (Real.sqrt 3 / 2) • e2 else -(Real.sqrt 3 / 2) • e2)

private noncomputable def pairW (w : ℝ → ℝ) (t : ℝ) (_ : Fin 2) : AgentVec 2 :=
  w t • e1

private lemma norm_pairX_ge {x : ℝ → ℝ} {t : ℝ} {i : Fin 2} :
    Real.sqrt 3 / 2 ≤ ‖pairX x t i‖ := by
  have h1 : (pairX x t i) 1 = if i = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
    fin_cases i <;> simp [pairX, e1, e2]
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ ‖pairX x t i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have hsq1 : ((pairX x t i) 1) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [h1]; split_ifs <;> ring
    nlinarith [sq_nonneg ((pairX x t i) 0)]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma abs_first_coord_le_norm (v : AgentVec 2) : |v 0| ≤ ‖v‖ := by
  have hsq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    nlinarith [sq_nonneg (v 1)]
  exact (Real.abs_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma pairX_conservativeForce {M A rC rcCut B rD rdCut α rp β ε : ℝ}
    {hM : 0 < M} {hA : 0 < A} {hrcCut : 0 < rcCut} {hrC : rcCut < rC}
    {hB : 0 < B} {hrdCut : 0 < rdCut} {hrD : rdCut < rD}
    {hα : 0 < α} {hrp : 0 < rp} {hβ : 0 < β} {hε : 0 < ε}
    (hcut : Real.sqrt 3 ≤ rcCut) (h2A : 2 * A = α) (hrp_bd : rp ≤ Real.sqrt 3 / 2)
    {x : ℝ → ℝ} {t : ℝ} (i : Fin 2) :
    let P := mkSmoothTruncatedLinearParams M A rC rcCut B rD rdCut α rp β ε
      hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε
    conservativeForce P (pairX x t) i + posAlignmentForce P (pairX x t i) = (-α * x t) • e1 ∧
      conservativeForce P (pairX x t) i - α • pairX x t i = (-α * x t) • e1 := by
  intro P
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdiff01 : pairX x t 0 - pairX x t 1 = Real.sqrt 3 • e2 := by
    simp only [pairX, ↓reduceIte, h10]; module
  have hnorm01 : ‖pairX x t 0 - pairX x t 1‖ = Real.sqrt 3 := by
    rw [hdiff01, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), e2,
      PiLp.norm_single, norm_one, mul_one]
  have hwC1 : P.wC ‖pairX x t 0 - pairX x t 1‖ = 1 := by
    change hermiteBump (rC - rcCut) (‖pairX x t 0 - pairX x t 1‖ - rcCut) = 1
    rw [hnorm01, hermiteBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]
  have hwC10 : P.wC ‖pairX x t 1 - pairX x t 0‖ = 1 := by rw [norm_sub_rev, hwC1]
  have hpos_i : posAlignmentForce P (pairX x t i) = -α • pairX x t i :=
    posAlignmentForce_mkSmoothTruncatedLinearParams_of_ge M A rC rcCut B rD rdCut α rp β ε
      hM hA hrcCut hrC hB hrdCut hrD hα hrp hβ hε (hrp_bd.trans norm_pairX_ge)
  have hcons : conservativeForce P (pairX x t) i - α • pairX x t i = (-α * x t) • e1 := by
    have hPA : P.A = A := rfl
    have hA_eq : A * Real.sqrt 3 = α * (Real.sqrt 3 / 2) := by rw [← h2A]; ring
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
      rw [conservativeForce_def, her, Finset.sum_singleton, pairConservativeForce_def,
        hwC1, mul_one, hdiff01, smul_smul, hPA, hA_eq]
      simp only [pairX, ↓reduceIte, smul_add, smul_smul]
      module
    · have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      rw [conservativeForce_def, her, Finset.sum_singleton, pairConservativeForce_def,
        hwC10, mul_one, show pairX x t 1 - pairX x t 0 = -(Real.sqrt 3 • e2) by
          rw [← hdiff01]; abel, smul_neg, smul_smul, hPA, hA_eq]
      simp only [pairX, h10, ↓reduceIte, smul_add, smul_smul]
      module
  refine ⟨?_, hcons⟩
  rw [hpos_i, neg_smul, ← sub_eq_add_neg]; exact hcons

private lemma pairW_dissipativeForce {P : FlockingParams} {x w : ℝ → ℝ} {t : ℝ} (i : Fin 2) :
    dissipativeForce P (pairX x t) (pairW w t) i = 0 := by
  rw [dissipativeForce_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pairDissipativeForce_def]; simp only [pairW, sub_self, smul_zero]

/-! ### 2. Six genuine smooth counterexamples to Section 5.1 claims -/

/-- Counterexample 1 to Lemma 3: a smooth reduced
solution with `0 < P.α`, `0 < P.β`, `W(0) = 0`, and `0 < ‖W(1)‖`. -/
theorem counterexample_lemma3_reduced_decay :
    ∃ (P : FlockingParams) (X W : ℝ → AgentConfig 2 2) (Kp Kv : ℝ),
      0 < P.α ∧ 0 < P.β ∧ 0 < Kp ∧ 0 < Kv ∧ HasSmoothGeneratingFuncs P ∧
      IsReducedMovingFrameSolution P Kp Kv X W ∧
      W 0 = 0 ∧ 0 < ‖W 1‖ ∧ 0 < Real.sqrt (∑ i : Fin 2, ‖W 1 i‖ ^ 2) := by
  have hrc : Real.sqrt 3 ≤ (19 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrp_bd : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  let P := mkSmoothTruncatedLinearParams 1 (1 / 2) 2 (19 / 10) 1 2 (19 / 10) 1 (1 / 2) 2 1
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) two_pos one_pos
  let x : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t)
  let w : ℝ → ℝ := fun t ↦ -t * Real.exp (-t)
  let X := pairX x
  let W := pairW w
  have hx_d : ∀ t, HasDerivAt x (w t) t := fun t ↦ by
    have he := ((hasDerivAt_id' t).fun_neg).exp
    refine (((hasDerivAt_id' t).const_add 1).mul he).congr_deriv ?_
    simp only [w]; ring
  have hw_d : ∀ t, HasDerivAt w ((t - 1) * Real.exp (-t)) t := fun t ↦ by
    have he := ((hasDerivAt_id' t).fun_neg).exp
    refine (((hasDerivAt_id' t).fun_neg).mul he).congr_deriv ?_
    ring
  refine ⟨P, X, W, 1, 2, one_pos, two_pos, one_pos, two_pos,
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      one_pos (by norm_num) two_pos one_pos, ?_, ?_, ?_, ?_⟩
  · rw [isReducedMovingFrameSolution_iff]
    intro t _ i
    refine ⟨((hx_d t).smul_const e1).add_const _, ?_⟩
    have hcon : conservativeForce P (X t) i - (1 : ℝ) • X t i = (-1 * x t) • e1 :=
      (pairX_conservativeForce hrc (by norm_num) hrp_bd (x := x) (t := t) i).2
    have hdis := pairW_dissipativeForce (P := P) (x := x) (w := w) (t := t) i
    have hM1 : P.M = 1 := rfl
    have hrhs : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
        (1 : ℝ) • X t i - (2 : ℝ) • W t i) = ((t - 1) * Real.exp (-t)) • e1 := by
      rw [hM1, inv_one, one_smul, hdis, add_zero]
      have h1 : conservativeForce P (X t) i - (1 : ℝ) • X t i - (2 : ℝ) • W t i =
          (-1 * x t) • e1 - (2 : ℝ) • (w t • e1) := by rw [← hcon]; rfl
      rw [h1, smul_smul, ← sub_smul]
      congr 1; dsimp [x, w]; ring
    rw [hrhs]
    exact (hw_d t).smul_const e1
  · ext i j; simp [W, pairW, w]
  · have hpos : 0 < ‖W 1 0‖ := by
      rw [show W 1 0 = (-Real.exp (-1)) • e1 by simp [W, pairW, w], norm_smul, e1,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_pos _
    exact lt_of_lt_of_le hpos (norm_le_pi_norm (W 1) 0)
  · rw [Real.sqrt_pos, Fin.sum_univ_two]
    have hpos : 0 < ‖W 1 0‖ := by
      rw [show W 1 0 = (-Real.exp (-1)) • e1 by simp [W, pairW, w], norm_smul, e1,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_pos _
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _)

/-- Counterexample 2 to Lemma 4: under Assumptions 1 and 2
with `0 < P.α`, `0 < P.β`, `M = 1, K_p = 100, K_v = 1, C_p = C_v = 1/100, C_l = 101/100`,
`‖W(t)‖_{l^2}` exceeds `C_1 / K_v + 1/100` at `t_k = (2k + 1/2)π/10` for arbitrarily large
`t_k`. -/
theorem counterexample_lemma4_full_vel_bound :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsMovingFrameSolution P fL X W ∧
      ∀ t₀ ≥ 0, ∃ t ≥ t₀,
        C1Const 2 P.M Cp Cv Cl / Kv + 1 / 100 < Real.sqrt (∑ i : Fin 2, ‖W t i‖ ^ 2) := by
  have hrc : Real.sqrt 3 ≤ (19 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrp_bd : (1 / 10000 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  let P := mkSmoothTruncatedLinearParams 1 50 2 (19 / 10) 1 2 (19 / 10)
    100 (1 / 10000) 1 (1 / 100)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num)
  let x : ℝ → ℝ := fun t ↦
    -(9 / 80) * Real.cos (10 * t) - (1 / 6409) * Real.sin (30 * t) -
      (3 / 512720) * Real.cos (30 * t)
  let w : ℝ → ℝ := fun t ↦
    (9 / 8) * Real.sin (10 * t) - (30 / 6409) * Real.cos (30 * t) +
      (9 / 51272) * Real.sin (30 * t)
  let w' : ℝ → ℝ := fun t ↦
    (45 / 4) * Real.cos (10 * t) + (900 / 6409) * Real.sin (30 * t) +
      (270 / 51272) * Real.cos (30 * t)
  let g : ℝ → ℝ := fun t ↦ (9 / 8) * Real.sin (10 * t) + (1 / 8) * Real.sin (30 * t)
  let δV : AgentVec 2 → AgentVec 2 := fun y ↦ velNonlinPart P 1 y
  let fL : ℝ → AgentVec 2 := fun t ↦ (-g t) • e1 + δV (w t • e1)
  have hx_d : ∀ t, HasDerivAt x (w t) t := fun t ↦ by
    have hc1 := ((hasDerivAt_id' t).const_mul 10).cos
    have hs3 := ((hasDerivAt_id' t).const_mul 30).sin
    have hc3 := ((hasDerivAt_id' t).const_mul 30).cos
    refine (((hc1.const_mul (-(9 / 80 : ℝ))).sub (hs3.const_mul (1 / 6409 : ℝ))).sub
      (hc3.const_mul (3 / 512720 : ℝ))).congr_deriv ?_
    simp only [w]; ring
  have hw_d : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    have hs1 := ((hasDerivAt_id' t).const_mul 10).sin
    have hc3 := ((hasDerivAt_id' t).const_mul 30).cos
    have hs3 := ((hasDerivAt_id' t).const_mul 30).sin
    refine (((hs1.const_mul (9 / 8 : ℝ)).sub (hc3.const_mul (30 / 6409 : ℝ))).add
      (hs3.const_mul (9 / 51272 : ℝ))).congr_deriv ?_
    simp only [w']; ring
  have hode_s : ∀ t, w' t + w t + 100 * x t = g t := fun t ↦ by
    simp only [w', w, x, g]; ring
  have hg_le : ∀ t, |g t| ≤ 1 := fun t ↦ by
    have htri : Real.sin (30 * t) = 3 * Real.sin (10 * t) - 4 * Real.sin (10 * t) ^ 3 := by
      have := Real.sin_three_mul (10 * t)
      rw [show 3 * (10 * t) = 30 * t by ring] at this; exact this
    have hg_eq : g t = (3 / 2) * Real.sin (10 * t) - (1 / 2) * Real.sin (10 * t) ^ 3 := by
      simp only [g, htri]; ring
    rw [hg_eq, abs_le]
    have hs1 := Real.neg_one_le_sin (10 * t)
    have hs2 := Real.sin_le_one (10 * t)
    constructor <;>
      nlinarith [sq_nonneg (1 - Real.sin (10 * t)), sq_nonneg (1 + Real.sin (10 * t))]
  have hfL_c1 : ContDiff ℝ 1 fL := by
    have hg_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ (-g t) • e1) :=
      ((((contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)).add
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).sin))).neg)).smul contDiff_const
    have hw_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ w t • e1) :=
      ((((contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)).sub
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).cos))).add
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)))).smul contDiff_const
    have hδV_eq : δV = fun y : AgentVec 2 ↦ (1 * (1 / 100) ^ 2 / ((1 / 100) ^ 2 + ‖y‖ ^ 2)) • y :=
      funext fun y ↦ velNonlinPart_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
        one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) one_pos (by norm_num) y
    have hδV_c1 : ContDiff ℝ 1 δV := hδV_eq ▸ contDiff_smoothVelResidual (by norm_num)
    exact hg_c1.add (hδV_c1.comp hw_c1)
  obtain ⟨ql, vl, hL⟩ := exists_virtualLeader_of_contDiff hfL_c1
  have hal : HasApproxLinearForces P 2 100 (1 / 100) 1 (1 / 100) :=
    hasApproxLinearForces_mkSmoothTruncatedLinearParams (d := 2)
      1 50 2 (19 / 10) 1 2 (19 / 10) 100 (1 / 10000) 1 (1 / 100) (1 / 100) (1 / 100)
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨P, 100, 1 / 100, 1, 1 / 100, 101 / 100, ql, vl, fL, pairX x, pairW w,
    (by norm_num : (0 : ℝ) < 100), one_pos,
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_pos (by norm_num),
    hL, ?_, hal, ?_, ?_⟩
  · refine (isBoundedLeaderAcc_iff fL (101 / 100)).mpr ⟨by norm_num, fun t _ ↦ ?_⟩
    have hδV_bd : ‖δV (w t • e1)‖ ≤ 1 / 100 := by
      have hlin := ((isApproxLinear_iff _ _ _).mp
        ((hasApproxLinearForces_iff _ _ _ _ _ _).mp hal).2.2.2).2.2 (w t • e1)
      rw [neg_smul, sub_neg_eq_add, ← velNonlinPart_apply] at hlin
      exact hlin
    have hg_n : ‖(-g t) • e1‖ ≤ 1 := by
      rw [norm_smul, e1, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg]
      exact hg_le t
    exact (norm_add_le _ _).trans (by linarith)
  · rw [isMovingFrameSolution_iff]
    intro t _ i
    refine ⟨((hx_d t).smul_const e1).add_const _, ?_⟩
    have hcon : conservativeForce P (pairX x t) i + posAlignmentForce P (pairX x t i) =
        (-100 * x t) • e1 :=
      (pairX_conservativeForce hrc (by norm_num) hrp_bd (x := x) (t := t) i).1
    have hdis := pairW_dissipativeForce (P := P) (x := x) (w := w) (t := t) i
    have hM1 : P.M = 1 := rfl
    have hvel : velAlignmentForce P (pairW w t i) = -((1 : ℝ) • pairW w t i) + δV (w t • e1) := by
      simp only [δV, velNonlinPart_apply, pairW, one_smul]; abel
    have hrhs : P.M⁻¹ • (conservativeForce P (pairX x t) i +
        dissipativeForce P (pairX x t) (pairW w t) i +
        posAlignmentForce P (pairX x t i) + velAlignmentForce P (pairW w t i)) - fL t =
        w' t • e1 := by
      rw [hM1, inv_one, one_smul, hdis, add_zero, hcon, hvel]
      have hsub : (-100 * x t) • e1 + (-((1 : ℝ) • pairW w t i) + δV (w t • e1)) - fL t =
          (-100 * x t - w t + g t) • e1 := by
        simp only [pairW, fL, one_smul]; module
      rw [hsub, ← hode_s t]
      congr 1; ring
    rw [hrhs]
    exact (hw_d t).smul_const e1
  · intro t₀ _
    obtain ⟨k, hk⟩ := exists_nat_ge (10 * max t₀ 0 / (2 * Real.pi))
    let t := (2 * (k : ℝ) + 1 / 2) * Real.pi / 10
    have ht_ge : t₀ ≤ t := by
      have h1 : 10 * max t₀ 0 ≤ 2 * (k : ℝ) * Real.pi := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
        linarith
      have h2 : t = (2 * (k : ℝ) * Real.pi + Real.pi / 2) / 10 := by ring
      linarith [le_max_left t₀ 0, Real.pi_pos]
    refine ⟨t, ht_ge, ?_⟩
    have h10 : 10 * t = 1 / 2 * Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
    have h30 : 30 * t = 3 / 2 * Real.pi + (3 * (k : ℝ)) * (2 * Real.pi) := by dsimp [t]; ring
    have hs1 : Real.sin (10 * t) = 1 := by
      rw [h10, Real.sin_add_nat_mul_two_pi, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
        Real.sin_pi_div_two]
    have hs3 : Real.sin (30 * t) = -1 := by
      rw [h30, show (3 * (k : ℝ)) * (2 * Real.pi) = ((3 * k : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi,
        show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hc3 : Real.cos (30 * t) = 0 := by
      rw [h30, show (3 * (k : ℝ)) * (2 * Real.pi) = ((3 * k : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi,
        show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hwt : w t = 7209 / 6409 := by
      simp only [w, hs1, hs3, hc3]; norm_num
    have hW_norm : Real.sqrt (∑ i : Fin 2, ‖pairW w t i‖ ^ 2) = Real.sqrt 2 * (7209 / 6409) := by
      rw [Fin.sum_univ_two]
      have hn : ∀ i : Fin 2, ‖pairW w t i‖ = 7209 / 6409 := fun i ↦ by
        rw [pairW, hwt, norm_smul, e1, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      rw [hn 0, hn 1, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hC1 : C1Const 2 P.M (1 / 100) (1 / 100) (101 / 100) / 1 = Real.sqrt 2 * (103 / 100) := by
      rw [C1Const_def, show P.M = 1 from rfl]; norm_num
    have hsqrt2 : (14 / 10 : ℝ) < Real.sqrt 2 :=
      Real.lt_sqrt_of_sq_lt (show (14 / 10 : ℝ) ^ 2 < 2 by norm_num)
    rw [hW_norm, hC1]
    nlinarith

/-- Counterexample 3 to Eq. `\label{non-diss:eq:c-h}`: for `N = 5` agents in `ℝ^2` with
`0 < P.α` and `0 < P.β`, `‖f_0^C‖ > (N - 1)^{1/2} A r_C`. -/
theorem counterexample_eq_ch_conservative :
    ∃ (P : FlockingParams) (X : AgentConfig 5 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧
      (∀ i j : Fin 5, i ≠ j → X i ≠ X j) ∧
      Real.sqrt ((5 - 1 : ℕ) : ℝ) * P.A * P.rC < ‖conservativeForce P X 0‖ := by
  let P := mkSmoothTruncatedLinearParams 1 1 2 (39 / 20) 1 2 (39 / 20) 1 (1 / 2) 1 1
    one_pos one_pos (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) one_pos one_pos
  let pt : ℝ → ℝ → AgentVec 2 := fun a b ↦ a • e1 + b • e2
  let X : AgentConfig 5 2 := ![pt 0 0, pt (-19 / 10) 0, pt (-19 / 10) (1 / 100),
    pt (-19 / 10) (-1 / 100), pt (-19 / 10) (1 / 50)]
  have hpt_0 : ∀ a b : ℝ, (pt a b) 0 = a := fun a b ↦ by
    simp [pt, e1, e2]
  have hpt_1 : ∀ a b : ℝ, (pt a b) 1 = b := fun a b ↦ by
    simp [pt, e1, e2]
  have hnorm_pt : ∀ a b : ℝ, ‖pt a b‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hpt_0, hpt_1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hwC_val : ∀ j ∈ (Finset.univ.erase (0 : Fin 5) : Finset (Fin 5)),
      P.wC ‖X 0 - X j‖ = 1 := fun j hj ↦ by
    have h0 : X 0 = 0 := by ext k; fin_cases k <;> simp [X, pt, e1, e2]
    have hle : ‖X 0 - X j‖ ≤ 39 / 20 := by
      rw [h0, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hj_mem : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
        have hne : j ≠ 0 := Finset.ne_of_mem_erase hj
        omega
      rcases hj_mem with rfl | rfl | rfl | rfl
      all_goals (simp [X, hnorm_pt]; norm_num)
    change hermiteBump (2 - 39 / 20) (‖X 0 - X j‖ - 39 / 20) = 1
    rw [hermiteBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]
  refine ⟨P, X, one_pos, one_pos,
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos one_pos (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      one_pos (by norm_num) one_pos one_pos, ?_, ?_⟩
  · intro i j hij heq
    have hc : ∀ a b c d : ℝ, pt a b = pt c d → a = c ∧ b = d := fun a b c d h ↦
      ⟨by simpa [hpt_0] using congrArg (fun v : AgentVec 2 ↦ v 0) h,
       by simpa [hpt_1] using congrArg (fun v : AgentVec 2 ↦ v 1) h⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hij
      | (dsimp [X] at heq; obtain ⟨h0, h1⟩ := hc _ _ _ _ heq; linarith)
  · have hcoord0 : (conservativeForce P X 0) 0 = 38 / 5 := by
      rw [conservativeForce_def, WithLp.ofLp_sum, Finset.sum_apply]
      have her : (Finset.univ.erase (0 : Fin 5) : Finset (Fin 5)) = {1, 2, 3, 4} := by decide
      have hterm : ∀ j ∈ Finset.univ.erase (0 : Fin 5),
          (pairConservativeForce P (X 0) (X j)).ofLp 0 = (X 0 - X j).ofLp 0 := fun j hj ↦ by
        rw [pairConservativeForce_def, hwC_val j hj]
        change ((1 * 1) • (X 0 - X j)) 0 = _; rw [mul_one, one_smul]
      rw [Finset.sum_congr rfl hterm, her]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      simp [X, hpt_0]
      norm_num
    have hnorm_lb : 38 / 5 ≤ ‖conservativeForce P X 0‖ := by
      have h := abs_first_coord_le_norm (conservativeForce P X 0)
      rw [hcoord0, abs_of_nonneg (by norm_num)] at h
      exact h
    have hrhs : Real.sqrt ((5 - 1 : ℕ) : ℝ) * P.A * P.rC = 4 := by
      change Real.sqrt ((4 : ℕ) : ℝ) * 1 * 2 = 4
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    linarith

/-- Counterexample 4 to Theorem 3: in the underdamped regime
`K̃_v^2 < 4 K̃_p` with `0 < P.α` and `0 < P.β`, both Theorem 3(i) and Theorem 3(ii) fail
infinitely often at `t_k = π/4 + 2 k π`. -/
theorem counterexample_thm3_underdamped :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsMovingFrameSolution P fL X W ∧ (Kv / P.M) ^ 2 - 4 * (Kp / P.M) < 0 ∧
      ∀ t₁ ≥ 0, ∃ t ≥ t₁,
        1 + (2 * (Kv / P.M)) / ((Kp / P.M) * Real.sqrt |(Kv / P.M) ^ 2 - 4 * (Kp / P.M)|) *
          C2Paper 2 P Cp Kv Cv Cl < ‖X t 0‖ ∧
        1 + 2 / Real.sqrt |(Kv / P.M) ^ 2 - 4 * (Kp / P.M)| *
          C2Paper 2 P Cp Kv Cv Cl < ‖W t 0‖ := by
  have hrc : Real.sqrt 3 ≤ (19 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrp_bd : (1 / 1000 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  let P := mkSmoothTruncatedLinearParams 1 (1 / 2) 2 (19 / 10) (1 / 1000) 2 (19 / 10) 1
    (1 / 1000) (1 / 10) (1 / 50) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
  let x : ℝ → ℝ := fun t ↦ 10 * Real.sin t
  let w : ℝ → ℝ := fun t ↦ 10 * Real.cos t
  let δV : AgentVec 2 → AgentVec 2 := fun y ↦ velNonlinPart P (1 / 10) y
  let fL : ℝ → AgentVec 2 := fun t ↦ (-Real.cos t) • e1 + δV (w t • e1)
  have hx_d : ∀ t, HasDerivAt x (w t) t := fun t ↦ by
    simpa [x, w] using (Real.hasDerivAt_sin t).const_mul 10
  have hw_d : ∀ t, HasDerivAt w (-10 * Real.sin t) t := fun t ↦ by
    refine ((Real.hasDerivAt_cos t).const_mul 10).congr_deriv ?_; ring
  have hfL_c1 : ContDiff ℝ 1 fL := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (-Real.cos t) • e1) :=
      (Real.contDiff_cos.neg).smul contDiff_const
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ w t • e1) :=
      (contDiff_const.mul Real.contDiff_cos).smul contDiff_const
    have hδV_eq : δV = fun y : AgentVec 2 ↦
        ((1 / 10) * (1 / 50) ^ 2 / ((1 / 50) ^ 2 + ‖y‖ ^ 2)) • y :=
      funext fun y ↦ velNonlinPart_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
        one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) y
    have hδV_c1 : ContDiff ℝ 1 δV := hδV_eq ▸ contDiff_smoothVelResidual (by norm_num)
    exact h1.add (hδV_c1.comp h2)
  obtain ⟨ql, vl, hL⟩ := exists_virtualLeader_of_contDiff hfL_c1
  have hal : HasApproxLinearForces P 2 1 (1 / 1000) (1 / 10) (1 / 1000) :=
    hasApproxLinearForces_mkSmoothTruncatedLinearParams (d := 2)
      1 (1 / 2) 2 (19 / 10) (1 / 1000) 2 (19 / 10) 1 (1 / 1000) (1 / 10) (1 / 50)
      (1 / 1000) (1 / 1000)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨P, 1, 1 / 1000, 1 / 10, 1 / 1000, 101 / 100, ql, vl, fL, pairX x, pairW w,
    one_pos, (by norm_num : (0 : ℝ) < 1 / 10),
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num),
    hL, ?_, hal, ?_, by change (1 / 10 / 1 : ℝ) ^ 2 - 4 * (1 / 1) < 0; norm_num, ?_⟩
  · refine (isBoundedLeaderAcc_iff fL (101 / 100)).mpr ⟨by norm_num, fun t _ ↦ ?_⟩
    have hδV_bd : ‖δV (w t • e1)‖ ≤ 1 / 1000 := by
      have hlin := ((isApproxLinear_iff _ _ _).mp
        ((hasApproxLinearForces_iff _ _ _ _ _ _).mp hal).2.2.2).2.2 (w t • e1)
      rw [neg_smul, sub_neg_eq_add, ← velNonlinPart_apply] at hlin
      exact hlin
    have hc_bd : ‖(-Real.cos t) • e1‖ ≤ 1 := by
      rw [norm_smul, e1, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg]
      exact Real.abs_cos_le_one t
    exact (norm_add_le _ _).trans (by linarith)
  · rw [isMovingFrameSolution_iff]
    intro t _ i
    refine ⟨((hx_d t).smul_const e1).add_const _, ?_⟩
    have hcon : conservativeForce P (pairX x t) i + posAlignmentForce P (pairX x t i) =
        (-1 * x t) • e1 :=
      (pairX_conservativeForce hrc (by norm_num) hrp_bd (x := x) (t := t) i).1
    have hdis := pairW_dissipativeForce (P := P) (x := x) (w := w) (t := t) i
    have hM1 : P.M = 1 := rfl
    have hvel : velAlignmentForce P (pairW w t i) =
        -((1 / 10 : ℝ) • pairW w t i) + δV (w t • e1) := by
      simp only [δV, velNonlinPart_apply, pairW]; abel
    have hrhs : P.M⁻¹ • (conservativeForce P (pairX x t) i +
        dissipativeForce P (pairX x t) (pairW w t) i +
        posAlignmentForce P (pairX x t i) + velAlignmentForce P (pairW w t i)) - fL t =
        (-10 * Real.sin t) • e1 := by
      rw [hM1, inv_one, one_smul, hdis, add_zero, hcon, hvel]
      have hsub : (-1 * x t) • e1 + (-((1 / 10 : ℝ) • pairW w t i) + δV (w t • e1)) - fL t =
          (-x t - (1 / 10) * w t + Real.cos t) • e1 := by
        simp only [pairW, fL, smul_smul]; module
      rw [hsub]
      congr 1; dsimp [x, w]; ring
    rw [hrhs]
    exact (hw_d t).smul_const e1
  · intro t₁ _
    obtain ⟨k, hk⟩ := exists_nat_ge (max t₁ 0 / (2 * Real.pi))
    let t := Real.pi / 4 + (k : ℝ) * (2 * Real.pi)
    have ht_ge : t₁ ≤ t := by
      have h1 : max t₁ 0 ≤ (k : ℝ) * (2 * Real.pi) :=
        (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
      dsimp [t]; linarith [le_max_left t₁ 0, Real.pi_pos]
    refine ⟨t, ht_ge, ?_⟩
    have hsin : Real.sin t = Real.sqrt 2 / 2 := by
      dsimp [t]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_four]
    have hcos : Real.cos t = Real.sqrt 2 / 2 := by
      dsimp [t]; rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
    have hC2_le : C2Paper 2 P (1 / 1000) (1 / 10) (1 / 1000) (101 / 100) < 21 / 10 := by
      rw [C2Paper_def, C1Const_def, show P.M = 1 from rfl, show P.A = 1 / 2 from rfl,
        show P.rC = 2 from rfl, show P.B = 1 / 1000 from rfl]
      have hsq2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
      have h2m1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
      have h2sq : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
      have hterm3 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * (101 / 100))) =
          1 / 1000 + 1 / 1000 + 101 / 100 := by
        rw [← mul_assoc, mul_comm (Real.sqrt 2)⁻¹, hsq2, one_mul, one_mul]
      have hterm2 : Real.sqrt 2 * (1 / 1000) *
          (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * (101 / 100)) / (1 / 10)) =
          2 * (1 / 1000) * (1012 / 1000 / (1 / 10)) := by
        calc Real.sqrt 2 * (1 / 1000) *
              (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * (101 / 100)) / (1 / 10))
            = (Real.sqrt 2 * Real.sqrt 2) * (1 / 1000) * ((1012 / 1000) / (1 / 10)) := by ring
          _ = 2 * (1 / 1000) * (1012 / 1000 / (1 / 10)) := by rw [Real.mul_self_sqrt two_pos.le]
      have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2cast, h2m1, h2sq, hterm3, hterm2, Real.sqrt_one, inv_one]; norm_num
    have hM1 : P.M = 1 := rfl
    have habs_val : |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)| = 399 / 100 := by
      rw [hM1]; norm_num
    have hsqrt_lb : 19 / 10 < Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)| := by
      rw [habs_val]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hC2_nn : 0 ≤ C2Paper 2 P (1 / 1000) (1 / 10) (1 / 1000) (101 / 100) := by
      rw [C2Paper_def, C1Const_def]
      have := P.hM; have := P.hA; have := P.hrC; have := P.hB; positivity
    have hb1 : 1 + (2 * (1 / 10 / P.M)) /
        ((1 / P.M) * Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)|) *
        C2Paper 2 P (1 / 1000) (1 / 10) (1 / 1000) (101 / 100) < 7 := by
      have hdiv : (2 * (1 / 10 / P.M)) /
          ((1 / P.M) * Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)|) < (1 / 5) / (19 / 10) := by
        calc (2 * (1 / 10 / P.M)) / ((1 / P.M) * Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)|)
            = (1 / 5) / Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)| := by rw [hM1]; ring
          _ < (1 / 5) / (19 / 10) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt_lb
      nlinarith
    have hb2 : 1 + 2 / Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)| *
        C2Paper 2 P (1 / 1000) (1 / 10) (1 / 1000) (101 / 100) < 7 := by
      have hdiv : 2 / Real.sqrt |(1 / 10 / P.M) ^ 2 - 4 * (1 / P.M)| < 2 / (19 / 10) :=
        div_lt_div_of_pos_left two_pos (by norm_num) hsqrt_lb
      nlinarith
    have hX_lb : 7 < ‖pairX x t 0‖ := by
      have hc0 : (pairX x t 0) 0 = 10 * (Real.sqrt 2 / 2) := by
        simp [pairX, e1, e2, x, hsin]
      have hle := abs_first_coord_le_norm (pairX x t 0)
      rw [hc0, abs_of_nonneg (by positivity)] at hle
      have h7 : 7 < 5 * Real.sqrt 2 := by
        nlinarith [Real.lt_sqrt_of_sq_lt (show (7 / 5 : ℝ) ^ 2 < 2 by norm_num)]
      linarith
    have hW_lb : 7 < ‖pairW w t 0‖ := by
      rw [pairW, show w t = 10 * (Real.sqrt 2 / 2) by simp [w, hcos], norm_smul, e1,
        PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith [Real.lt_sqrt_of_sq_lt (show (7 / 5 : ℝ) ^ 2 < 2 by norm_num)]
    exact ⟨hb1.trans hX_lb, hb2.trans hW_lb⟩

/-- Counterexample 5 to Theorem 4(i): in the
critically damped regime `K̃_v^2 = 4 K̃_p` with `0 < P.α` and `0 < P.β`, the paper's bound
`ε₁ + (4 / K̃_v) C_2` (missing the square on `K̃_v`) fails for all `t ≥ 0`. -/
theorem counterexample_thm4_pos_repeated :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsMovingFrameSolution P fL X W ∧ (Kv / P.M) ^ 2 = 4 * (Kp / P.M) ∧
      ∀ t ≥ 0, 1 + (4 / (Kv / P.M)) * C2Paper 2 P Cp Kv Cv Cl < ‖X t 0‖ := by
  have hrc : Real.sqrt 3 ≤ (19 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrp_bd : (1 / 100 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  let P := mkSmoothTruncatedLinearParams 1 (1 / 32) 2 (19 / 10) (1 / 1000) 2 (19 / 10) (1 / 16)
    (1 / 100) (1 / 2) (1 / 250) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let x : ℝ → ℝ := fun _ ↦ 16
  let w : ℝ → ℝ := fun _ ↦ 0
  let fL : ℝ → AgentVec 2 := fun _ ↦ (-1 : ℝ) • e1
  obtain ⟨ql, vl, hL⟩ := exists_virtualLeader_of_contDiff (contDiff_const : ContDiff ℝ 1 fL)
  have hal := hasApproxLinearForces_mkSmoothTruncatedLinearParams (d := 2)
    1 (1 / 32) 2 (19 / 10) (1 / 1000) 2 (19 / 10) (1 / 16) (1 / 100) (1 / 2) (1 / 250)
    (1 / 1000) (1 / 1000)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨P, 1 / 16, 1 / 1000, 1 / 2, 1 / 1000, 1, ql, vl, fL, pairX x, pairW w,
    (by norm_num : (0 : ℝ) < 1 / 16), (by norm_num : (0 : ℝ) < 1 / 2),
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hL, ?_, hal, ?_, by change (1 / 2 / 1 : ℝ) ^ 2 = 4 * (1 / 16 / 1); norm_num, ?_⟩
  · refine (isBoundedLeaderAcc_iff fL 1).mpr ⟨zero_le_one, fun _ _ ↦ ?_⟩
    simp [fL, e1, PiLp.norm_single]
  · rw [isMovingFrameSolution_iff]
    intro t _ i
    have hx_d : HasDerivAt x (w t) t := by
      simpa [x, w] using hasDerivAt_const t (16 : ℝ)
    refine ⟨((hx_d.smul_const e1).add_const _), ?_⟩
    have hcon : conservativeForce P (pairX x t) i + posAlignmentForce P (pairX x t i) =
        (-(1 / 16) * x t) • e1 :=
      (pairX_conservativeForce hrc (by norm_num) hrp_bd (x := x) (t := t) i).1
    have hdis := pairW_dissipativeForce (P := P) (x := x) (w := w) (t := t) i
    have hM1 : P.M = 1 := rfl
    have hvel : velAlignmentForce P (pairW w t i) = 0 := by
      rw [show pairW w t i = 0 by simp [pairW, w], velAlignmentForce_def, smul_zero]
    have hrhs : P.M⁻¹ • (conservativeForce P (pairX x t) i +
        dissipativeForce P (pairX x t) (pairW w t) i +
        posAlignmentForce P (pairX x t i) + velAlignmentForce P (pairW w t i)) - fL t = 0 := by
      rw [hM1, inv_one, one_smul, hdis, add_zero, hcon, hvel, add_zero]
      simp [fL, x]
    rw [hrhs]
    have hw_d : HasDerivAt w 0 t := by simpa [w] using hasDerivAt_const t (0 : ℝ)
    exact (hw_d.smul_const e1).congr_deriv (zero_smul ℝ e1)
  · intro t _
    have hC2_lt : C2Paper 2 P (1 / 1000) (1 / 2) (1 / 1000) 1 < 11 / 10 := by
      rw [C2Paper_def, C1Const_def, show P.M = 1 from rfl, show P.A = 1 / 32 from rfl,
        show P.rC = 2 from rfl, show P.B = 1 / 1000 from rfl]
      have hsq2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
      have h2m1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
      have h2sq : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
      have hterm3 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * 1)) =
          1 / 1000 + 1 / 1000 + 1 := by
        rw [← mul_assoc, mul_comm (Real.sqrt 2)⁻¹, hsq2, one_mul, one_mul]
      have hterm2 : Real.sqrt 2 * (1 / 1000) *
          (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * 1) / (1 / 2)) =
          2 * (1 / 1000) * (501 / 500 / (1 / 2)) := by
        calc Real.sqrt 2 * (1 / 1000) *
              (Real.sqrt 2 * (1 / 1000 + 1 / 1000 + 1 * 1) / (1 / 2))
            = (Real.sqrt 2 * Real.sqrt 2) * (1 / 1000) * ((501 / 500) / (1 / 2)) := by ring
          _ = 2 * (1 / 1000) * (501 / 500 / (1 / 2)) := by rw [Real.mul_self_sqrt two_pos.le]
      have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2cast, h2m1, h2sq, hterm3, hterm2, Real.sqrt_one, inv_one]; norm_num
    have hX_lb : 16 ≤ ‖pairX x t 0‖ := by
      have hc0 : (pairX x t 0) 0 = 16 := by simp [pairX, e1, e2, x]
      have h := abs_first_coord_le_norm (pairX x t 0)
      rw [hc0, abs_of_nonneg (by norm_num)] at h; exact h
    have hM1 : P.M = 1 := rfl
    rw [hM1]
    linarith

private lemma critDampOscCore :
    ∃ (P : FlockingParams) (x w : ℝ → ℝ) (g : ℝ → AgentVec 2),
      0 < P.α ∧ 0 < P.β ∧ P.M = 1 ∧ HasSmoothGeneratingFuncs P ∧
      HasApproxLinearForces P 2 1 (1 / 100) 2 (1 / 100) ∧
      (2 / P.M) ^ 2 = 4 * (1 / P.M) ∧
      ContDiff ℝ 1 g ∧ (∀ t, ‖g t‖ ≤ 101 / 100) ∧ g (Real.pi / 2) ≠ 0 ∧
      (∀ t ≥ 0, ∀ i : Fin 2,
        HasDerivAt (fun τ ↦ pairX x τ i) (pairW w t i) t ∧
        HasDerivAt (fun τ ↦ pairW w τ i)
          (P.M⁻¹ • (conservativeForce P (pairX x t) i +
            dissipativeForce P (pairX x t) (pairW w t) i +
            posAlignmentForce P (pairX x t i) + velAlignmentForce P (pairW w t i)) + g t) t) ∧
      ¬ Tendsto (fun t ↦ ‖pairW w t 0‖) atTop (𝓝 0) := by
  have hrc : Real.sqrt 3 ≤ (19 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrp_bd : (1 / 100 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  let P := mkSmoothTruncatedLinearParams 1 (1 / 2) 2 (19 / 10) 1 2 (19 / 10)
    1 (1 / 100) 2 (1 / 100)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) two_pos (by norm_num)
  let x : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.cos t
  let w : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin t
  let δV : AgentVec 2 → AgentVec 2 := fun y ↦ velNonlinPart P 2 y
  let g : ℝ → AgentVec 2 := fun t ↦ (Real.sin t) • e1 - δV (w t • e1)
  have hx_d : ∀ t, HasDerivAt x (w t) t := fun t ↦ by
    refine ((Real.hasDerivAt_cos t).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_; simp [w]
  have hw_d : ∀ t, HasDerivAt w ((1 / 2) * Real.cos t) t := fun t ↦
    (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
  have hg_c1 : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.sin t) • e1) :=
      Real.contDiff_sin.smul contDiff_const
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ w t • e1) :=
      (contDiff_const.mul Real.contDiff_sin).smul contDiff_const
    have hδV_eq : δV = fun y : AgentVec 2 ↦ (2 * (1 / 100) ^ 2 / ((1 / 100) ^ 2 + ‖y‖ ^ 2)) • y :=
      funext fun y ↦ velNonlinPart_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
        one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
        one_pos (by norm_num) two_pos (by norm_num) y
    have hδV_c1 : ContDiff ℝ 1 δV := hδV_eq ▸ contDiff_smoothVelResidual (by norm_num)
    exact h1.sub (hδV_c1.comp h2)
  have hal : HasApproxLinearForces P 2 1 (1 / 100) 2 (1 / 100) :=
    hasApproxLinearForces_mkSmoothTruncatedLinearParams (d := 2)
      1 (1 / 2) 2 (19 / 10) 1 2 (19 / 10) 1 (1 / 100) 2 (1 / 100) (1 / 100) (1 / 100)
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      one_pos (by norm_num) two_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hδV_bd : ∀ t, ‖δV (w t • e1)‖ ≤ 1 / 100 := fun t ↦ by
    have hlin := ((isApproxLinear_iff _ _ _).mp
      ((hasApproxLinearForces_iff _ _ _ _ _ _).mp hal).2.2.2).2.2 (w t • e1)
    rw [neg_smul, sub_neg_eq_add, ← velNonlinPart_apply] at hlin
    exact hlin
  have hg_bd : ∀ t, ‖g t‖ ≤ 101 / 100 := fun t ↦ by
    have hs_bd : ‖(Real.sin t) • e1‖ ≤ 1 := by
      rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs]
      exact Real.abs_sin_le_one t
    exact (norm_sub_le _ _).trans (by linarith [hδV_bd t])
  have hg_ne : g (Real.pi / 2) ≠ 0 := fun h0 ↦ by
    have hs1 : ‖(Real.sin (Real.pi / 2)) • e1‖ = 1 := by
      rw [Real.sin_pi_div_two, one_smul, norm_e1]
    have htri : ‖(Real.sin (Real.pi / 2)) • e1‖ ≤
        ‖g (Real.pi / 2)‖ + ‖δV (w (Real.pi / 2) • e1)‖ := by
      have heq : (Real.sin (Real.pi / 2)) • e1 = g (Real.pi / 2) + δV (w (Real.pi / 2) • e1) := by
        simp [g]
      rw [heq]; exact norm_add_le _ _
    rw [hs1, h0, norm_zero, zero_add] at htri
    linarith [hδV_bd (Real.pi / 2)]
  have hnot_lim : ¬ Tendsto (fun t ↦ ‖pairW w t 0‖) atTop (𝓝 0) := by
    intro hlim
    obtain ⟨T, hT⟩ :=
      eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    obtain ⟨k, hk⟩ := exists_nat_ge (max T 0 / (2 * Real.pi))
    let t := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    have ht_ge : T ≤ t := by
      have h1 : max T 0 ≤ (k : ℝ) * (2 * Real.pi) :=
        (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
      dsimp [t]; linarith [le_max_left T 0, Real.pi_pos]
    have hsin : Real.sin t = 1 := by
      dsimp [t]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hval : ‖pairW w t 0‖ = 1 / 2 := by
      rw [pairW, show w t = 1 / 2 by simp [w, hsin], norm_smul, norm_e1, mul_one,
        Real.norm_of_nonneg (by norm_num)]
    linarith [hT t ht_ge]
  refine ⟨P, x, w, g, one_pos, two_pos, rfl,
    hasSmoothGeneratingFuncs_mkSmoothTruncatedLinearParams _ _ _ _ _ _ _ _ _ _ _
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      one_pos (by norm_num) two_pos (by norm_num),
    hal, by change (2 / 1 : ℝ) ^ 2 = 4 * (1 / 1); norm_num, hg_c1, hg_bd, hg_ne, ?_, hnot_lim⟩
  intro t _ i
  refine ⟨((hx_d t).smul_const e1).add_const _, ?_⟩
  have hcon : conservativeForce P (pairX x t) i + posAlignmentForce P (pairX x t i) =
      (-1 * x t) • e1 :=
    (pairX_conservativeForce hrc (by norm_num) hrp_bd (x := x) (t := t) i).1
  have hdis := pairW_dissipativeForce (P := P) (x := x) (w := w) (t := t) i
  have hM1 : P.M = 1 := rfl
  have hvel : velAlignmentForce P (pairW w t i) = -((2 : ℝ) • pairW w t i) + δV (w t • e1) := by
    simp only [δV, velNonlinPart_apply, pairW]; abel
  have hrhs : P.M⁻¹ • (conservativeForce P (pairX x t) i +
      dissipativeForce P (pairX x t) (pairW w t) i +
      posAlignmentForce P (pairX x t i) + velAlignmentForce P (pairW w t i)) + g t =
      ((1 / 2) * Real.cos t) • e1 := by
    rw [hM1, inv_one, one_smul, hdis, add_zero, hcon, hvel]
    have hsub : (-1 * x t) • e1 + (-((2 : ℝ) • pairW w t i) + δV (w t • e1)) + g t =
        (-x t - 2 * w t + Real.sin t) • e1 := by
      simp only [pairW, g, smul_smul]; module
    rw [hsub]
    congr 1; dsimp [x, w]; ring
  rw [hrhs]
  exact (hw_d t).smul_const e1

/-- Counterexample 6 to Theorem 4(ii) and Corollary 1
(second claim): in the critically damped regime `K̃_v^2 = 4 K̃_p` with `0 < P.α` and `0 < P.β`,
velocities need not vanish and proper exact flocking fails. -/
theorem counterexample_thm4_vel_and_corr1 :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsMovingFrameSolution P fL X W ∧ (Kv / P.M) ^ 2 = 4 * (Kp / P.M) ∧
      ¬ Tendsto (fun t ↦ ‖W t 0‖) atTop (𝓝 0) ∧ ¬ MovingFrameProperExactFlocking X W := by
  obtain ⟨P, x, w, g, hα, hβ, _, hsmooth, hal, hcrit, hg_c1, hg_bd, _, hode, hnot_lim⟩ :=
    critDampOscCore
  let fL : ℝ → AgentVec 2 := fun t ↦ -g t
  obtain ⟨ql, vl, hL⟩ := exists_virtualLeader_of_contDiff hg_c1.neg
  refine ⟨P, 1, 1 / 100, 2, 1 / 100, 101 / 100, ql, vl, fL, pairX x, pairW w,
    hα, hβ, hsmooth, hL, ?_, hal, ?_, hcrit, hnot_lim, ?_⟩
  · refine (isBoundedLeaderAcc_iff fL (101 / 100)).mpr ⟨by norm_num, fun t _ ↦ ?_⟩
    simpa [fL, norm_neg] using hg_bd t
  · rw [isMovingFrameSolution_iff]; intro t ht i
    exact ⟨(hode t ht i).1, by simpa [fL, sub_neg_eq_add] using (hode t ht i).2⟩
  · intro hmf; rw [movingFrameProperExactFlocking_iff] at hmf; exact hnot_lim (hmf.2 0)

/-! ### 3. Section 5.1 Remarks and overdamped vanishing-forcing witness -/

/-- Counterexample to Remark `\label{non-diss:rmrk:random}` (`05_non-dissipative.tex:371-379`):
even when `f^L ≡ 0` and in the critically damped regime `K̃_v^2 = 4 K̃_p` with `0 < P.α` and
`0 < P.β`, a bounded `C^1` random-force realization `f^R` preserves `MovingFrameApproxFlocking`
(via `exhibitsApproxFlocking_with_randomForce`) while preventing `‖W_i(t)‖ → 0` and
`MovingFrameProperExactFlocking`. -/
theorem counterexample_remark_random_critically_damped :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl CR : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (fR X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsBoundedRandomForce fR CR ∧ (∃ t ≥ 0, fR t 0 ≠ 0) ∧
      IsMovingFrameSolutionWithRandomForce P fL fR X W ∧
      (Kv / P.M) ^ 2 = 4 * (Kp / P.M) ∧
      MovingFrameApproxFlocking X W ∧
      ¬ Tendsto (fun t ↦ ‖W t 0‖) atTop (𝓝 0) ∧ ¬ MovingFrameProperExactFlocking X W := by
  obtain ⟨P, x, w, g, hα, hβ, hM1, hsmooth, hal, hcrit, hg_c1, hg_bd, hg_ne, hode, hnot_lim⟩ :=
    critDampOscCore
  let ql : ℝ → AgentVec 2 := 0
  let vl : ℝ → AgentVec 2 := 0
  let fL : ℝ → AgentVec 2 := 0
  let fR : ℝ → AgentConfig 2 2 := fun t _ ↦ g t
  have hL : IsVirtualLeader ql vl fL :=
    (isVirtualLeader_iff ql vl fL).mpr
      ⟨contDiff_const, fun t _ ↦ ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩⟩
  have hfL : IsBoundedLeaderAcc fL 0 :=
    (isBoundedLeaderAcc_iff fL 0).mpr ⟨le_rfl, fun t _ ↦ by simp [fL]⟩
  have hfR : IsBoundedRandomForce fR (101 / 100) :=
    (isBoundedRandomForce_iff fR (101 / 100)).mpr
      ⟨by norm_num, fun _ ↦ hg_c1, fun t _ _ ↦ hg_bd t⟩
  have hsol : IsMovingFrameSolutionWithRandomForce P fL fR (pairX x) (pairW w) := by
    rw [isMovingFrameSolutionWithRandomForce_iff]
    intro t ht i
    obtain ⟨hx, hw⟩ := hode t ht i
    refine ⟨hx, hw.congr_deriv ?_⟩
    simp only [fL, fR, Pi.zero_apply, sub_zero, hM1, inv_one, one_smul]
  have happrox : MovingFrameApproxFlocking (pairX x) (pairW w) :=
    exhibitsApproxFlocking_with_randomForce hsol hfL hal hfR
  refine ⟨P, 1, 1 / 100, 2, 1 / 100, 0, 101 / 100, ql, vl, fL, fR, pairX x, pairW w,
    hα, hβ, hsmooth, hL, hfL, hal, hfR, ⟨Real.pi / 2, by positivity, hg_ne⟩,
    hsol, hcrit, happrox, hnot_lim, ?_⟩
  intro hmf; rw [movingFrameProperExactFlocking_iff] at hmf; exact hnot_lim (hmf.2 0)

/-- Refutation of the claim in Remark `\label{non-diss:eq:bdd-sols-remark-bound}`
(`05_non-dissipative.tex:309`) that the Theorem 3 bounds become small as `γ = 4 K̃_p / K̃_v^2 → 1`:
for any `K_p > 0`, `C_2 > 0`, and `ν > 0`, `(2 / (K_p √|1 - γ|)) C_2 ν → +∞` along `𝓝[≠] 1`
(and identically with `K_v > 0` in the velocity bound). -/
theorem remark_gamma_near_one_blowup {Kp C2 ν : ℝ}
    (hKp : 0 < Kp) (hC2 : 0 < C2) (hν : 0 < ν) :
    Tendsto (fun γ : ℝ ↦ 2 / (Kp * Real.sqrt |1 - γ|) * C2 * ν) (𝓝[≠] 1) atTop := by
  have hcont : Continuous (fun γ : ℝ ↦ Real.sqrt |1 - γ|) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id).abs
  have h1 : Tendsto (fun γ : ℝ ↦ Real.sqrt |1 - γ|) (𝓝[≠] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with γ hγ
          exact Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hγ)))⟩
  exact ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop
    (by positivity : 0 < 2 * C2 * ν / Kp)).congr fun γ ↦ by
      dsimp only [Function.comp_def]; ring

/-- Joint non-vacuity witness for `repaired_thm3_overdamped` and
`repaired_corollary1_proper_of_forcing_tendsto_zero`: constructs a smooth
(`HasSmoothGeneratingFuncs`) overdamped `N = 2, d = 2` system (`0 < P.α`, `0 < P.β`,
`4 (K_p / M) < (K_v / M)^2`) with a non-trivial decaying virtual leader (`f^L(0) ≠ 0`), distinct
initial agent states (`Q(0, 0) ≠ Q(0, 1)`, `V(0, 0) ≠ V(0, 1)`, `V(0, 0) ≠ v_l(0)`), vanishing
effective forcing `‖H_i(t)‖ → 0`, and `ExhibitsProperExactFlocking`. -/
theorem exists_overdamped_and_vanishing_forcing_witness :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (Q V : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧
      4 * (Kp / P.M) < (Kv / P.M) ^ 2 ∧
      IsVirtualLeader ql vl fL ∧ IsBoundedLeaderAcc fL Cl ∧
      HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsModelSolution P ql vl Q V ∧
      Q 0 0 ≠ Q 0 1 ∧ V 0 0 ≠ V 0 1 ∧ V 0 0 ≠ vl 0 ∧ fL 0 ≠ 0 ∧
      (∀ i : Fin 2, Tendsto (fun t ↦ ‖conservativeForce P (fun j ↦ Q t j - ql t) i +
        dissipativeForce P (fun j ↦ Q t j - ql t) (fun j ↦ V t j - vl t) i +
        posNonlinPart P Kp (Q t i - ql t) + velNonlinPart P Kv (V t i - vl t) -
        P.M • fL t‖) atTop (𝓝 0)) ∧
      ExhibitsProperExactFlocking ql vl Q V := by
  let wb : ℝ → ℝ := fun s ↦ hermiteBump (2 - 1) (s - 1)
  have hr1 : (0 : ℝ) < 2 - 1 := by norm_num
  have hwb_c1 : ContDiff ℝ 1 wb := (hermiteBump_contDiff hr1).comp (contDiff_id.sub contDiff_const)
  have hwb_anti : AntitoneOn wb (Ici 0) :=
    (shiftedBump_antitone (by norm_num : (1 : ℝ) < 2)).antitoneOn _
  have hwb_supp : ∀ s ≥ 2, wb s = 0 := fun s hs ↦ hermiteBump_eq_zero_of_ge hr1 (by linarith)
  let P : FlockingParams :=
    { M := 1, hM := one_pos, A := 1 / 4, hA := by norm_num, rC := 2, hrC := two_pos
      wC := wb, hwC_nonneg := fun _ _ ↦ hermiteBump_nonneg _ _,
      hwC_le_one := fun _ _ ↦ hermiteBump_le_one _ _, hwC_anti := hwb_anti, hwC_c1 := hwb_c1,
      hwC_supp := hwb_supp, B := 1 / 4, hB := by norm_num, rD := 2, hrD := two_pos,
      wD := wb, hwD_nonneg := fun _ _ ↦ hermiteBump_nonneg _ _,
      hwD_le_one := fun _ _ ↦ hermiteBump_le_one _ _, hwD_anti := hwb_anti, hwD_c1 := hwb_c1,
      hwD_supp := hwb_supp, α := 5, hα := by norm_num, r0 := 0, hr0 := le_rfl,
      k := fun s ↦ s ^ 3 / ((1 : ℝ) ^ 2 + s ^ 2), hk_pos := fun _ hs ↦ by positivity,
      hk_mono := strictMonoOn_smoothRational one_pos, β := 5, hβ := by norm_num, v0 := 0,
      hv0 := le_rfl, p := fun s ↦ s ^ 3 / ((1 : ℝ) ^ 2 + s ^ 2),
      hp_pos := fun _ hs ↦ by positivity, hp_mono := strictMonoOn_smoothRational one_pos }
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    have hh : hGen P = fun s ↦
        if s ≤ 0 then 0 else (5 : ℝ) * (s ^ 3 / ((1 : ℝ) ^ 2 + s ^ 2) / s) := by
      ext s; rw [hGen_def]
    have hg : gGen P = fun s ↦
        if s ≤ 0 then 0 else (5 : ℝ) * (s ^ 3 / ((1 : ℝ) ^ 2 + s ^ 2) / s) := by
      ext s; rw [gGen_def]
    rw [hh, hg]
    exact ⟨(contDiff_smoothRationalGen_local one_pos).contDiffOn,
      (contDiff_smoothRationalGen_local one_pos).contDiffOn⟩
  have hrat_lin : ∀ {f : ℝ → ℝ},
      (∀ s, f s = if s ≤ 0 then 0 else (5 : ℝ) * (s ^ 3 / ((1 : ℝ) ^ 2 + s ^ 2) / s)) →
      ∀ y : AgentVec 2, ‖-(f ‖y‖) • y - (-5 : ℝ) • y‖ ≤ 5 / 2 := by
    intro f hf y
    rw [hf ‖y‖]
    by_cases hy : y = 0
    · subst hy; simp only [norm_zero, le_rfl, ↓reduceIte, smul_zero, sub_self]; norm_num
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hden_pos : 0 < (1 : ℝ) ^ 2 + ‖y‖ ^ 2 := by positivity
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpos))]
      have hsc : -((5 : ℝ) * (‖y‖ ^ 3 / ((1 : ℝ) ^ 2 + ‖y‖ ^ 2) / ‖y‖)) - (-5 : ℝ) =
          5 / (1 + ‖y‖ ^ 2) := by
        field_simp [hpos.ne', hden_pos.ne']; ring
      rw [← sub_smul, hsc, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2 : 2 * ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖y‖)]
      calc 5 / (1 + ‖y‖ ^ 2) * ‖y‖ = (5 * ‖y‖) / (1 + ‖y‖ ^ 2) := by ring
        _ ≤ 5 / 2 := (div_le_div_iff₀ (by positivity : 0 < 1 + ‖y‖ ^ 2) two_pos).mpr (by linarith)
  have hal : HasApproxLinearForces P 2 5 (5 / 2) 5 (5 / 2) := by
    rw [hasApproxLinearForces_iff]
    refine ⟨by norm_num, by norm_num,
      (isApproxLinear_iff _ _ _).mpr ⟨by norm_num, by norm_num, fun y ↦ ?_⟩,
      (isApproxLinear_iff _ _ _).mpr ⟨by norm_num, by norm_num, fun y ↦ ?_⟩⟩
    · rw [posAlignmentForce_def]; exact hrat_lin (fun s ↦ by rw [hGen_def]) y
    · rw [velAlignmentForce_def]; exact hrat_lin (fun s ↦ by rw [gGen_def]) y
  let x : ℝ → ℝ := fun t ↦ (1 / 4) * Real.exp (-t)
  let w : ℝ → ℝ := fun t ↦ -(1 / 4) * Real.exp (-t)
  let sgn : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let ql : ℝ → AgentVec 2 := fun t ↦ w t • e1
  let vl : ℝ → AgentVec 2 := fun t ↦ x t • e1
  let fL : ℝ → AgentVec 2 := fun t ↦ w t • e1
  let X : ℝ → AgentConfig 2 2 := fun t i ↦ x t • e1 + (sgn i * x t) • e2
  let W : ℝ → AgentConfig 2 2 := fun t i ↦ w t • e1 + (sgn i * w t) • e2
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦ ql t + X t i
  let V : ℝ → AgentConfig 2 2 := fun t i ↦ vl t + W t i
  have hx_d : ∀ t, HasDerivAt x (w t) t := fun t ↦
    (((hasDerivAt_id' t).fun_neg.exp).const_mul (1 / 4 : ℝ)).congr_deriv (by simp only [w]; ring)
  have hw_d : ∀ t, HasDerivAt w (x t) t := fun t ↦
    (((hasDerivAt_id' t).fun_neg.exp).const_mul (-(1 / 4 : ℝ))).congr_deriv (by simp only [x]; ring)
  have hL : IsVirtualLeader ql vl fL :=
    (isVirtualLeader_iff ql vl fL).mpr
      ⟨(contDiff_const.mul (contDiff_id.neg).exp).smul contDiff_const,
       fun t _ ↦ ⟨(hw_d t).smul_const e1, (hx_d t).smul_const e1⟩⟩
  have hfL : IsBoundedLeaderAcc fL (1 / 4) :=
    (isBoundedLeaderAcc_iff fL (1 / 4)).mpr ⟨by norm_num, fun t ht ↦ by
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show fL t = (-(1 / 4 : ℝ) * Real.exp (-t)) • e1 by rfl, norm_smul, norm_e1, mul_one,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (Real.exp_pos _)]
      linarith⟩
  have hPM : P.M = 1 := rfl
  have hWX : ∀ t i, W t i = -X t i := fun t i ↦ by
    have hwx : w t = -x t := by simp only [x, w]; ring
    dsimp [X, W]; rw [hwx]; module
  have hself_zero : ∀ t : ℝ, ∀ i : Fin 2,
      posAlignmentForce P (X t i) + velAlignmentForce P (W t i) = 0 := fun t i ↦ by
    rw [posAlignmentForce_def, velAlignmentForce_def, hWX t i, norm_neg]
    have hgen : gGen P ‖X t i‖ = hGen P ‖X t i‖ := by rw [gGen_def, hGen_def]
    rw [hgen]; module
  have hnonlin_zero : ∀ t : ℝ, ∀ i : Fin 2,
      posNonlinPart P 5 (X t i) + velNonlinPart P 5 (W t i) = 0 := fun t i ↦ by
    rw [posNonlinPart_apply, velNonlinPart_apply]
    calc posAlignmentForce P (X t i) + (5 : ℝ) • X t i +
          (velAlignmentForce P (W t i) + (5 : ℝ) • W t i)
        = (posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) +
            (5 : ℝ) • (X t i + W t i) := by module
      _ = 0 := by rw [hself_zero t i, hWX t i, add_neg_cancel, smul_zero, add_zero]
  have hforces : ∀ t ≥ 0, ∀ i : Fin 2,
      conservativeForce P (X t) i = (sgn i * ((1 / 2) * x t)) • e2 ∧
      dissipativeForce P (X t) (W t) i = (sgn i * ((1 / 2) * x t)) • e2 := by
    intro t ht i
    have hdiffX : X t 0 - X t 1 = (2 * x t) • e2 := by
      simp only [X, sgn, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; module
    have hwx : w t = -x t := by simp only [x, w]; ring
    have hdiffW : W t 0 - W t 1 = (-2 * x t) • e2 := by
      simp only [W, sgn, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hwx]; module
    have hnormX : ‖X t 0 - X t 1‖ = 2 * x t := by
      rw [hdiffX, norm_smul, Real.norm_of_nonneg (by dsimp [x]; positivity), norm_e2, mul_one]
    have hnorm_le1 : ‖X t 0 - X t 1‖ ≤ 1 := by
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [hnormX]; dsimp [x]; linarith
    have hwC1 : P.wC ‖X t 0 - X t 1‖ = 1 := by
      change hermiteBump (2 - 1) (‖X t 0 - X t 1‖ - 1) = 1
      rw [hermiteBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]
    have hc0 : pairConservativeForce P (X t 0) (X t 1) = ((1 / 2) * x t) • e2 := by
      rw [pairConservativeForce_def, hwC1, show P.A = 1 / 4 from rfl, hdiffX, smul_smul]
      congr 1; ring
    have hd0 : pairDissipativeForce P (X t 0) (X t 1) (W t 0) (W t 1) =
        ((1 / 2) * x t) • e2 := by
      rw [pairDissipativeForce_def, show P.wD ‖X t 0 - X t 1‖ = 1 from hwC1,
        show P.B = 1 / 4 from rfl, hdiffW, neg_smul, smul_smul, ← neg_smul]
      congr 1; ring
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨by rw [conservativeForce_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
          Finset.sum_singleton, hc0]; simp only [sgn, ↓reduceIte, one_mul],
        by rw [dissipativeForce_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
          Finset.sum_singleton, hd0]; simp only [sgn, ↓reduceIte, one_mul]⟩
    · refine ⟨?_, ?_⟩
      · rw [conservativeForce_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
          Finset.sum_singleton, pairConservativeForce_skew, hc0]
        simp only [sgn, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; module
      · rw [dissipativeForce_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
          Finset.sum_singleton, pairDissipativeForce_skew, hd0]
        simp only [sgn, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; module
  have hmov : IsMovingFrameSolution P fL X W := by
    rw [isMovingFrameSolution_iff]
    intro t ht i
    refine ⟨((hx_d t).smul_const e1).add (((hx_d t).const_mul (sgn i)).smul_const e2), ?_⟩
    obtain ⟨hc, hd⟩ := hforces t ht i
    have hnw : -w t = x t := by simp only [x, w]; ring
    have hrhs : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t =
        x t • e1 + (sgn i * x t) • e2 := by
      rw [add_assoc (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i),
        hself_zero t i, add_zero, hc, hd, hPM, inv_one, one_smul]
      change (sgn i * ((1 / 2) * x t)) • e2 + (sgn i * ((1 / 2) * x t)) • e2 - w t • e1 = _
      rw [sub_eq_add_neg, ← neg_smul, hnw]; module
    rw [hrhs]
    exact ((hw_d t).smul_const e1).add (((hw_d t).const_mul (sgn i)).smul_const e2)
  have hQ_sub : (fun t i ↦ Q t i - ql t) = X := by ext t i; simp [Q]
  have hV_sub : (fun t i ↦ V t i - vl t) = W := by ext t i; simp [V]
  have hsol : IsModelSolution P ql vl Q V :=
    (isModelSolution_iff_isMovingFrameSolution P hL Q V).mpr
      (by simpa [hQ_sub, hV_sub] using hmov)
  have hH_lim_pert : ∀ i : Fin 2, Tendsto (fun t ↦ ‖conservativeForce P (X t) i +
      dissipativeForce P (X t) (W t) i + totalPerturbation P 5 5 fL X W t i‖) atTop (𝓝 0) := by
    intro i
    have hexp_lim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul (1 / 2 : ℝ)
    refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩) ?_ hexp_lim
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨hc, hd⟩ := hforces t ht i
    have hnw : -w t = x t := by simp only [x, w]; ring
    have heq : conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        totalPerturbation P 5 5 fL X W t i = (sgn i * x t) • e2 + x t • e1 := by
      rw [totalPerturbation_apply, hnonlin_zero t i, zero_sub, hc, hd, hPM, one_smul]
      change (sgn i * ((1 / 2) * x t)) • e2 + (sgn i * ((1 / 2) * x t)) • e2 + -(w t • e1) = _
      rw [← neg_smul, hnw]; module
    have hsgn_abs : |sgn i| = 1 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [sgn]
    have hx_nn : 0 ≤ x t := by dsimp [x]; positivity
    rw [heq]
    calc ‖(sgn i * x t) • e2 + x t • e1‖
        ≤ ‖(sgn i * x t) • e2‖ + ‖x t • e1‖ := norm_add_le _ _
      _ = |sgn i| * |x t| * ‖e2‖ + |x t| * ‖e1‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul]
      _ = (1 / 2 : ℝ) * Real.exp (-t) := by
          rw [hsgn_abs, norm_e1, norm_e2, abs_of_nonneg hx_nn]; dsimp [x]; ring
  have hflock : ExhibitsProperExactFlocking ql vl Q V := by
    rw [exhibitsProperExactFlocking_iff_movingFrame, hQ_sub, hV_sub]
    exact repaired_corollary1_proper_of_forcing_tendsto_zero
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5) hmov hH_lim_pert
  have hx0 : x 0 = 1 / 4 := by simp [x]
  have hw0 : w 0 = -(1 / 4) := by simp [w]
  have he1c : e1 0 = 1 ∧ e1 1 = 0 := by simp [e1]
  have he2c : e2 0 = 0 ∧ e2 1 = 1 := by simp [e2]
  have hsgn : sgn 0 = 1 ∧ sgn 1 = -1 := by simp [sgn]
  have hQ_ne : Q 0 0 ≠ Q 0 1 := fun h ↦ by
    have hc := congrArg (fun v : AgentVec 2 ↦ v 1) h
    dsimp only [Q, X] at hc; rw [hsgn.1, hsgn.2, hx0] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1c.2, he2c.2, mul_zero,
      zero_add] at hc
    linarith
  have hV_ne : V 0 0 ≠ V 0 1 := fun h ↦ by
    have hc := congrArg (fun v : AgentVec 2 ↦ v 1) h
    dsimp only [V, W] at hc; rw [hsgn.1, hsgn.2, hw0] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1c.2, he2c.2, mul_zero,
      zero_add] at hc
    linarith
  have hV_vl : V 0 0 ≠ vl 0 := fun h ↦ by
    have hc := congrArg (fun v : AgentVec 2 ↦ v 0) h
    dsimp only [V, W] at hc; rw [hw0] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1c.1, he2c.1, mul_one, mul_zero,
      add_zero] at hc
    linarith
  have hfL0 : fL 0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : AgentVec 2 ↦ v 0) h
    dsimp only [fL] at hc; rw [hw0] at hc
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, he1c.1, mul_one] at hc
    linarith
  refine ⟨P, 5, 5 / 2, 5, 5 / 2, 1 / 4, ql, vl, fL, Q, V,
    (by norm_num : (0 : ℝ) < 5), (by norm_num : (0 : ℝ) < 5), hsmooth,
    by rw [hPM]; norm_num, hL, hfL, hal, hsol, hQ_ne, hV_ne, hV_vl, hfL0, ?_, hflock⟩
  intro i; refine (hH_lim_pert i).congr fun t ↦ ?_; congr 1
  rw [congrFun hQ_sub t, congrFun hV_sub t, totalPerturbation_apply,
    congrFun (congrFun hQ_sub t) i, congrFun (congrFun hV_sub t) i]; abel

end

end Papers.arxiv_2311_05181
