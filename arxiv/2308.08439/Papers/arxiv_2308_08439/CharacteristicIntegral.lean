module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.Defs
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Volterra Integral Equivalence, Fundamental Solution, and BVP Eigenvalues

This module formalizes the differential-to-Volterra integral equivalence, Picard two-step
exactness, fundamental solution uniqueness, and boundary value problem eigenvalue
characterization from Section 2 of `arXiv:2308.08439v1` (under standard Lean axioms).

## Main declarations

* **ODE and Volterra integral equation equivalence**:
  `isDiracIntegralSol_eval_zero`, `isDiracDelaySol_iff_isDiracIntegralSol`.
* **Picard exactness, fundamental solution, and BVP eigenvalues**:
  `twoDelayOp_eq_zero_of_eq_zero_on`, `twoDelayOp_iter_three_eq_zero`,
  `twoDelayOp_continuousOn`, `fundamentalSol_eval_zero`,
  `isDiracIntegralSol_fundamentalSol`, `isDiracDelaySol_fundamentalSol`,
  `eq_smul_fundamentalSol_of_isDiracDelaySol`, `isDiracBVPEigenvalue_iff_charFun_eq_zero`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2308_08439

/-! ### 1. Differential Equation and Volterra Integral Equation Equivalence -/

private lemma vec_fin2_ext {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma diracMatrixB_mul_diracMatrixR_comm (x : ℝ) (lam : ℂ) :
    diracMatrixB * diracMatrixR x lam = diracMatrixR x lam * diracMatrixB := by
  rw [diracMatrixB_mul_diracMatrixR, diracMatrixR_mul_diracMatrixB]

private lemma hasDerivAt_cos_mul_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos (lam * (t : ℂ))) (-Complex.sin (lam * x) * lam) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
  exact (Complex.hasDerivAt_cos (lam * x)).comp x harg

private lemma hasDerivAt_sin_mul_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sin (lam * (t : ℂ))) (Complex.cos (lam * x) * lam) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
  exact (Complex.hasDerivAt_sin (lam * x)).comp x harg

private lemma hasDerivAt_cos_mul_neg_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos (lam * ((-t : ℝ) : ℂ)))
      (-Complex.sin (lam * ((-x : ℝ) : ℂ)) * (-lam)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ lam * ((-t : ℝ) : ℂ)) (-lam) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).neg).const_mul lam
  exact (Complex.hasDerivAt_cos (lam * ((-x : ℝ) : ℂ))).comp x harg

private lemma hasDerivAt_sin_mul_neg_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sin (lam * ((-t : ℝ) : ℂ)))
      (Complex.cos (lam * ((-x : ℝ) : ℂ)) * (-lam)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ lam * ((-t : ℝ) : ℂ)) (-lam) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).neg).const_mul lam
  exact (Complex.hasDerivAt_sin (lam * ((-x : ℝ) : ℂ))).comp x harg

private lemma hasDerivAt_diracMatrixR_mulVec (lam : ℂ) (C : Fin 2 → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ diracMatrixR t lam *ᵥ C)
      (-lam • ((diracMatrixB * diracMatrixR x lam) *ᵥ C)) x := by
  have hcos := hasDerivAt_cos_mul_ofReal lam x
  have hsin := hasDerivAt_sin_mul_ofReal lam x
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : (fun t : ℝ ↦ (diracMatrixR t lam *ᵥ C) 0) =
        fun t : ℝ ↦ Complex.cos (lam * t) * C 0 - Complex.sin (lam * t) * C 1 := by
      ext t
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp [sub_eq_add_neg]
    rw [h0]
    convert (hcos.mul_const (C 0)).sub (hsin.mul_const (C 1)) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Pi.smul_apply,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring
  · have h1 : (fun t : ℝ ↦ (diracMatrixR t lam *ᵥ C) 1) =
        fun t : ℝ ↦ Complex.sin (lam * t) * C 0 + Complex.cos (lam * t) * C 1 := by
      ext t
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp
    rw [h1]
    convert (hsin.mul_const (C 0)).add (hcos.mul_const (C 1)) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Pi.smul_apply,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring

private lemma hasDerivAt_diracMatrixB_mul_diracMatrixR_mulVec (lam : ℂ) {H H' : ℝ → Fin 2 → ℂ}
    {x : ℝ} (hH : HasDerivAt H (H' x) x) :
    HasDerivAt (fun t : ℝ ↦ (diracMatrixB * diracMatrixR t lam) *ᵥ H t)
      (lam • (diracMatrixR x lam *ᵥ H x) + (diracMatrixB * diracMatrixR x lam) *ᵥ H' x) x := by
  have hcos := hasDerivAt_cos_mul_ofReal lam x
  have hsin := hasDerivAt_sin_mul_ofReal lam x
  have hH0 : HasDerivAt (fun t ↦ H t 0) (H' x 0) x := (hasDerivAt_pi.mp hH) 0
  have hH1 : HasDerivAt (fun t ↦ H t 1) (H' x 1) x := (hasDerivAt_pi.mp hH) 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : (fun t : ℝ ↦ ((diracMatrixB * diracMatrixR t lam) *ᵥ H t) 0) =
        fun t : ℝ ↦ Complex.sin (lam * t) * H t 0 + Complex.cos (lam * t) * H t 1 := by
      ext t
      rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
      simp
    rw [h0]
    convert (hsin.mul hH0).add (hcos.mul hH1) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, diracMatrixR_def, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring
  · have h1 : (fun t : ℝ ↦ ((diracMatrixB * diracMatrixR t lam) *ᵥ H t) 1) =
        fun t : ℝ ↦ -Complex.cos (lam * t) * H t 0 + Complex.sin (lam * t) * H t 1 := by
      ext t
      rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
      simp
    rw [h1]
    convert ((hcos.neg).mul hH0).add (hsin.mul hH1) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, diracMatrixR_def, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring

private lemma hasDerivAt_diracMatrixR_neg_mulVec (lam : ℂ) {U : ℝ → Fin 2 → ℂ} {U'x : Fin 2 → ℂ}
    {x : ℝ} (hU : HasDerivAt U U'x x) :
    HasDerivAt (fun t : ℝ ↦ diracMatrixR (-t) lam *ᵥ U t)
      (lam • ((diracMatrixB * diracMatrixR (-x) lam) *ᵥ U x) +
        diracMatrixR (-x) lam *ᵥ U'x) x := by
  have hcos := hasDerivAt_cos_mul_neg_ofReal lam x
  have hsin := hasDerivAt_sin_mul_neg_ofReal lam x
  have hU0 : HasDerivAt (fun t ↦ U t 0) (U'x 0) x := (hasDerivAt_pi.mp hU) 0
  have hU1 : HasDerivAt (fun t ↦ U t 1) (U'x 1) x := (hasDerivAt_pi.mp hU) 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : (fun t : ℝ ↦ (diracMatrixR (-t) lam *ᵥ U t) 0) =
        fun t : ℝ ↦ Complex.cos (lam * ((-t : ℝ) : ℂ)) * U t 0 -
          Complex.sin (lam * ((-t : ℝ) : ℂ)) * U t 1 := by
      ext t
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp [sub_eq_add_neg]
    rw [h0]
    convert (hcos.mul hU0).sub (hsin.mul hU1) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, diracMatrixR_def, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring
  · have h1 : (fun t : ℝ ↦ (diracMatrixR (-t) lam *ᵥ U t) 1) =
        fun t : ℝ ↦ Complex.sin (lam * ((-t : ℝ) : ℂ)) * U t 0 +
          Complex.cos (lam * ((-t : ℝ) : ℂ)) * U t 1 := by
      ext t
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp
    rw [h1]
    convert (hsin.mul hU0).add (hcos.mul hU1) using 1
    rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, diracMatrixR_def, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring

private lemma continuous_diracMatrixR (lam : ℂ) : Continuous (fun t : ℝ ↦ diracMatrixR t lam) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have harg : Continuous (fun t : ℝ ↦ lam * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, diracMatrixR_zero_zero,
    diracMatrixR_zero_one, diracMatrixR_one_zero, diracMatrixR_one_one]
  · exact Complex.continuous_cos.comp harg
  · exact (Complex.continuous_sin.comp harg).neg
  · exact Complex.continuous_sin.comp harg
  · exact Complex.continuous_cos.comp harg

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using neg_le_abs z.im
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using le_abs_self z.im
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using le_abs_self z.im
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using neg_le_abs z.im
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

private lemma norm_diracMatrixR_entry_le (x : ℝ) (lam : ℂ) (i j : Fin 2) :
    ‖diracMatrixR x lam i j‖ ≤ Real.exp (‖lam‖ * |x|) := by
  have him : |(lam * (x : ℂ)).im| ≤ ‖lam‖ * |x| := by
    calc |(lam * (x : ℂ)).im| = |lam.im * x| := by simp [Complex.mul_im]
      _ = |lam.im| * |x| := abs_mul _ _
      _ ≤ ‖lam‖ * |x| := by gcongr; exact Complex.abs_im_le_norm lam
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, diracMatrixR_zero_zero,
    diracMatrixR_zero_one, diracMatrixR_one_zero, diracMatrixR_one_one, norm_neg]
  · exact (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
  · exact (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
  · exact (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
  · exact (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)

private def volterraCore (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℝ) (lam : ℂ)
    (Y : ℝ → Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  (diracMatrixR (-t) lam * P t) *ᵥ Y (t - a)

private lemma integrableOn_volterraCore {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (ha0 : 0 ≤ a) (hP : IsDiracPotential a P)
    (lam : ℂ) {Y : ℝ → Fin 2 → ℂ} (hY : ContinuousOn Y (Set.Icc 0 Real.pi)) :
    MeasureTheory.IntegrableOn (volterraCore P a lam Y) (Set.Icc 0 Real.pi) := by
  have hY_shift : ContinuousOn (fun t ↦ Y (t - a)) (Set.Icc a Real.pi) :=
    hY.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_shift
  let MR : ℝ := Real.exp (‖lam‖ * Real.pi)
  let P₀ := diracPotentialMatrix (potEntry1 P) (potEntry2 P)
  have hdom_int : MeasureTheory.IntegrableOn
      (fun t ↦ (4 * MR * max M 0) * (‖potEntry1 P t‖ + ‖potEntry2 P t‖)) (Set.Icc 0 Real.pi) :=
    (hP.integrableOn_potEntry1.norm.add hP.integrableOn_potEntry2.norm).const_mul _
  have hae_eq : volterraCore P a lam Y =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)]
      (Set.Icc a Real.pi).indicator
        (fun t ↦ (diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hnull : ({0, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by
        rw [compl_compl]
        exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with t ht hmem
    have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
    have htpi : t ≠ Real.pi := fun h ↦ ht (by simp [h])
    have ht_open : t ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 htpi⟩
    by_cases hta : t ∈ Set.Icc a Real.pi
    · rw [Set.indicator_of_mem hta]
      simp [volterraCore, P₀, hP.eq_diracPotentialMatrix ht_open]
    · rw [Set.indicator_of_notMem hta]
      have hlt : t < a := by
        by_contra hge
        exact hta ⟨not_lt.mp hge, hmem.2⟩
      simp [volterraCore, hP.eq_zero_of_mem_Ioo ⟨ht_open.1, hlt⟩]
  have hmeas_ind : MeasureTheory.AEStronglyMeasurable
      ((Set.Icc a Real.pi).indicator
        (fun t ↦ (diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)))
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Icc,
      MeasureTheory.Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_left ha0)]
    have hR_cont (j k : Fin 2) : Continuous (fun t : ℝ ↦ diracMatrixR (-t) lam j k) :=
      ((continuous_apply k).comp ((continuous_apply j).comp
        ((continuous_diracMatrixR lam).comp continuous_neg)))
    have hP_sm (j k : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ P₀ t j k) (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) := by
      refine MeasureTheory.AEStronglyMeasurable.mono_measure ?_
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left ha0) le_rfl)
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, P₀,
        diracPotentialMatrix_zero_zero, diracPotentialMatrix_zero_one,
        diracPotentialMatrix_one_zero, diracPotentialMatrix_one_one]
      · exact hP.integrableOn_potEntry1.aestronglyMeasurable
      · exact hP.integrableOn_potEntry2.aestronglyMeasurable
      · exact hP.integrableOn_potEntry2.aestronglyMeasurable
      · exact hP.integrableOn_potEntry1.neg.aestronglyMeasurable
    have hY_sm (k : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ Y (t - a) k) (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) :=
      ((continuous_apply k).comp_continuousOn hY_shift).aestronglyMeasurable measurableSet_Icc
    have hcomp_sm (i : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ ((diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) i)
        (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) := by
      have hcomp_eq : (fun t : ℝ ↦ ((diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) i) =
          fun t : ℝ ↦
            (diracMatrixR (-t) lam i 0 * P₀ t 0 0 + diracMatrixR (-t) lam i 1 * P₀ t 1 0) *
              Y (t - a) 0 +
            (diracMatrixR (-t) lam i 0 * P₀ t 0 1 + diracMatrixR (-t) lam i 1 * P₀ t 1 1) *
              Y (t - a) 1 := by
        ext t
        rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcomp_eq]
      exact (((hR_cont i 0).aestronglyMeasurable.mul (hP_sm 0 0)).add
        ((hR_cont i 1).aestronglyMeasurable.mul (hP_sm 1 0))).mul (hY_sm 0) |>.add
        ((((hR_cont i 0).aestronglyMeasurable.mul (hP_sm 0 1)).add
        ((hR_cont i 1).aestronglyMeasurable.mul (hP_sm 1 1))).mul (hY_sm 1))
    have hpair : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      · exact continuous_fst
      · exact continuous_snd
    have hvec_eq : (fun t : ℝ ↦ (diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) =
        fun t : ℝ ↦ ![((diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) 0,
          ((diracMatrixR (-t) lam * P₀ t) *ᵥ Y (t - a)) 1] := by
      ext t i; fin_cases i <;> rfl
    rw [hvec_eq]
    exact hpair.comp_aestronglyMeasurable ((hcomp_sm 0).prodMk (hcomp_sm 1))
  refine (hdom_int.mono' hmeas_ind ?_).congr hae_eq.symm
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  by_cases hta : t ∈ Set.Icc a Real.pi
  · rw [Set.indicator_of_mem hta, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hR_le (j k : Fin 2) : ‖diracMatrixR (-t) lam j k‖ ≤ MR := by
      refine (norm_diracMatrixR_entry_le (-t) lam j k).trans ?_
      dsimp only [MR]
      gcongr
      rw [abs_neg, abs_of_nonneg ht.1]
      exact ht.2
    have hP_le (j k : Fin 2) : ‖P₀ t j k‖ ≤ ‖potEntry1 P t‖ + ‖potEntry2 P t‖ := by
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, P₀,
        diracPotentialMatrix_zero_zero, diracPotentialMatrix_zero_one,
        diracPotentialMatrix_one_zero, diracPotentialMatrix_one_one, norm_neg]
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
      · exact le_add_of_nonneg_right (norm_nonneg _)
    have hY_le (k : Fin 2) : ‖Y (t - a) k‖ ≤ max M 0 :=
      (norm_le_pi_norm _ k).trans ((hM t hta).trans (le_max_left _ _))
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two]
    calc ‖(diracMatrixR (-t) lam i 0 * P₀ t 0 0 + diracMatrixR (-t) lam i 1 * P₀ t 1 0) *
            Y (t - a) 0 +
          (diracMatrixR (-t) lam i 0 * P₀ t 0 1 + diracMatrixR (-t) lam i 1 * P₀ t 1 1) *
            Y (t - a) 1‖
        ≤ ‖(diracMatrixR (-t) lam i 0 * P₀ t 0 0 + diracMatrixR (-t) lam i 1 * P₀ t 1 0) *
            Y (t - a) 0‖ +
          ‖(diracMatrixR (-t) lam i 0 * P₀ t 0 1 + diracMatrixR (-t) lam i 1 * P₀ t 1 1) *
            Y (t - a) 1‖ := norm_add_le _ _
      _ ≤ (‖diracMatrixR (-t) lam i 0‖ * ‖P₀ t 0 0‖ +
            ‖diracMatrixR (-t) lam i 1‖ * ‖P₀ t 1 0‖) * ‖Y (t - a) 0‖ +
          (‖diracMatrixR (-t) lam i 0‖ * ‖P₀ t 0 1‖ +
            ‖diracMatrixR (-t) lam i 1‖ * ‖P₀ t 1 1‖) * ‖Y (t - a) 1‖ := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
          · exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
      _ ≤ (MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) +
            MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖)) * max M 0 +
          (MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) +
            MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖)) * max M 0 := by
          gcongr <;> first | exact hR_le _ _ | exact hP_le _ _ | exact hY_le _
      _ = (4 * MR * max M 0) * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) := by ring
  · rw [Set.indicator_of_notMem hta, norm_zero]
    positivity

private lemma volterraDelayOp_eq_mulVec_integral {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hP : IsDiracPotential a P)
    (lam : ℂ) {Y : ℝ → Fin 2 → ℂ} (hY : ContinuousOn Y (Set.Icc 0 Real.pi))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    volterraDelayOp P a lam Y x =
      (diracMatrixB * diracMatrixR x lam) *ᵥ ∫ t in a..x, volterraCore P a lam Y t := by
  let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (Matrix.mulVecLin (diracMatrixB * diracMatrixR x lam)).toContinuousLinearMap
  have hL_apply (v : Fin 2 → ℂ) : L v = (diracMatrixB * diracMatrixR x lam) *ᵥ v := rfl
  rw [volterraDelayOp_apply, ← hL_apply, ← L.intervalIntegral_comp_comm]
  · refine intervalIntegral.integral_congr_ae ?_
    have hnull : ({0, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by
        rw [compl_compl]
        exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with t ht hmem
    have huIcc_sub : Set.uIcc a x ⊆ Set.Icc 0 Real.pi :=
      Set.uIcc_subset_Icc ⟨ha0, hapi⟩ hx
    have ht_Icc : t ∈ Set.Icc 0 Real.pi := huIcc_sub (Set.uIoc_subset_uIcc hmem)
    have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
    have htpi : t ≠ Real.pi := fun h ↦ ht (by simp [h])
    have ht_open : t ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne ht_Icc.1 ht0.symm, lt_of_le_of_ne ht_Icc.2 htpi⟩
    have hmat : P t * (diracMatrixS (x - t) lam)⁻¹ =
        (diracMatrixB * diracMatrixR x lam) * (diracMatrixR (-t) lam * P t) := by
      rw [hP.eq_diracPotentialMatrix ht_open, diracPotentialMatrix_mul_inv_diracMatrixS,
        ← diracMatrixB_mul_diracMatrixR, sub_eq_add_neg, diracMatrixR_add]
      noncomm_ring
    simp only [hL_apply, volterraCore, hmat, Matrix.mulVec_mulVec]
  · exact ((integrableOn_volterraCore ha0 hP lam hY).mono_set
      (Set.uIcc_subset_Icc ⟨ha0, hapi⟩ hx)).intervalIntegrable

private lemma intervalIntegrable_absolutelyContinuousOnInterval
    {g : ℝ → Fin 2 → ℂ} (hg : IntervalIntegrable g MeasureTheory.volume 0 Real.pi) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in (0 : ℝ)..x, g t) 0 Real.pi := by
  have hnorm_ac := hg.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  rw [absolutelyContinuousOnInterval_iff] at hnorm_ac ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnorm_ac ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt ?_ (hbound E hE hlen)⟩
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 : IntervalIntegrable g MeasureTheory.volume 0 (E.2 i).1 :=
    hg.mono_set (Set.uIcc_subset_uIcc_left (hE.1 i hi).1)
  have h2 : IntervalIntegrable g MeasureTheory.volume (E.2 i).1 (E.2 i).2 :=
    hg.mono_set (Set.uIcc_subset_uIcc (hE.1 i hi).1 (hE.1 i hi).2)
  have hsub : (∫ t in (0 : ℝ)..(E.2 i).1, g t) - (∫ t in (0 : ℝ)..(E.2 i).2, g t) =
      -(∫ t in (E.2 i).1..(E.2 i).2, g t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    abel
  rw [dist_eq_norm, hsub, norm_neg, dist_eq_norm]
  have h1n := h1.norm
  have h2n := h2.norm
  have hsubn : (∫ v in (0 : ℝ)..(E.2 i).1, ‖g v‖) - (∫ v in (0 : ℝ)..(E.2 i).2, ‖g v‖) =
      -(∫ v in (E.2 i).1..(E.2 i).2, ‖g v‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1n h2n]
    abel
  rw [hsubn, Real.norm_eq_abs, abs_neg]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private lemma acOnInterval_const (c : ℂ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 Real.pi := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  exact ⟨1, zero_lt_one, fun E _ _ ↦ by simpa using hε⟩

private lemma acOnInterval_pi_fin2 {F : ℝ → Fin 2 → ℂ}
    (h0 : AbsolutelyContinuousOnInterval (fun x ↦ F x 0) 0 Real.pi)
    (h1 : AbsolutelyContinuousOnInterval (fun x ↦ F x 1) 0 Real.pi) :
    AbsolutelyContinuousOnInterval F 0 Real.pi := by
  rw [absolutelyContinuousOnInterval_iff] at h0 h1 ⊢
  intro ε hε
  obtain ⟨δ₀, hδ₀, hb₀⟩ := h0 (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun E hE hlen ↦ ?_⟩
  have hle : ∀ i, dist (F (E.2 i).1) (F (E.2 i).2) ≤
      dist (F (E.2 i).1 0) (F (E.2 i).2 0) + dist (F (E.2 i).1 1) (F (E.2 i).2 1) := by
    intro i
    rw [dist_pi_le_iff (by positivity)]
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact le_add_of_nonneg_right dist_nonneg
    · exact le_add_of_nonneg_left dist_nonneg
  calc ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1,
          (dist (F (E.2 i).1 0) (F (E.2 i).2 0) + dist (F (E.2 i).1 1) (F (E.2 i).2 1)) :=
        Finset.sum_le_sum fun i _ ↦ hle i
    _ = (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1 0) (F (E.2 i).2 0)) +
          ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1 1) (F (E.2 i).2 1) :=
        Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 :=
        add_lt_add (hb₀ E hE (hlen.trans_le (min_le_left _ _)))
          (hb₁ E hE (hlen.trans_le (min_le_right _ _)))
    _ = ε := add_halves ε

private lemma acOnInterval_component {F : ℝ → Fin 2 → ℂ}
    (hF : AbsolutelyContinuousOnInterval F 0 Real.pi) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun x ↦ F x i) 0 Real.pi := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hF ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt ?_ (hb E hE hlen)⟩
  exact Finset.sum_le_sum fun k _ ↦ dist_le_pi_dist (F (E.2 k).1) (F (E.2 k).2) i

private lemma acOnInterval_sin_mul (lam : ℂ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ Complex.sin (lam * (x : ℂ))) 0 Real.pi := by
  have harg : ContDiffOn ℝ 1 (fun x : ℝ ↦ lam * (x : ℂ)) (Set.uIcc 0 Real.pi) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffOn
  exact ((Complex.contDiff_sin.restrict_scalars ℝ).contDiffOn.comp harg
    (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval

private lemma acOnInterval_cos_mul (lam : ℂ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ Complex.cos (lam * (x : ℂ))) 0 Real.pi := by
  have harg : ContDiffOn ℝ 1 (fun x : ℝ ↦ lam * (x : ℂ)) (Set.uIcc 0 Real.pi) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffOn
  exact ((Complex.contDiff_cos.restrict_scalars ℝ).contDiffOn.comp harg
    (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval

private lemma acOnInterval_sin_mul_neg (lam : ℂ) :
    AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ Complex.sin (lam * ((-x : ℝ) : ℂ))) 0 Real.pi := by
  have harg : ContDiffOn ℝ 1 (fun x : ℝ ↦ lam * ((-x : ℝ) : ℂ)) (Set.uIcc 0 Real.pi) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_neg)).contDiffOn
  exact ((Complex.contDiff_sin.restrict_scalars ℝ).contDiffOn.comp harg
    (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval

private lemma acOnInterval_cos_mul_neg (lam : ℂ) :
    AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ Complex.cos (lam * ((-x : ℝ) : ℂ))) 0 Real.pi := by
  have harg : ContDiffOn ℝ 1 (fun x : ℝ ↦ lam * ((-x : ℝ) : ℂ)) (Set.uIcc 0 Real.pi) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_neg)).contDiffOn
  exact ((Complex.contDiff_cos.restrict_scalars ℝ).contDiffOn.comp harg
    (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval

private lemma diracMatrixB_mul_diracMatrixR_mulVec_ac (lam : ℂ)
    {H : ℝ → Fin 2 → ℂ} (hH : AbsolutelyContinuousOnInterval H 0 Real.pi) :
    AbsolutelyContinuousOnInterval
      (fun x ↦ (diracMatrixB * diracMatrixR x lam) *ᵥ H x) 0 Real.pi := by
  have hsin_ac := acOnInterval_sin_mul lam
  have hcos_ac := acOnInterval_cos_mul lam
  have hH0 := acOnInterval_component hH 0
  have hH1 := acOnInterval_component hH 1
  refine acOnInterval_pi_fin2 ?_ ?_
  · have h0 : (fun x : ℝ ↦ ((diracMatrixB * diracMatrixR x lam) *ᵥ H x) 0) =
        (fun x : ℝ ↦ Complex.sin (lam * (x : ℂ)) * H x 0) +
          (fun x : ℝ ↦ Complex.cos (lam * (x : ℂ)) * H x 1) := by
      ext x
      rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
      simp
    rw [h0]
    exact (hsin_ac.smul hH0).add (hcos_ac.smul hH1)
  · have h1 : (fun x : ℝ ↦ ((diracMatrixB * diracMatrixR x lam) *ᵥ H x) 1) =
        (fun x : ℝ ↦ -(Complex.cos (lam * (x : ℂ)) * H x 0)) +
          (fun x : ℝ ↦ Complex.sin (lam * (x : ℂ)) * H x 1) := by
      ext x
      rw [diracMatrixB_mul_diracMatrixR, diracMatrixS_def, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
      simp
    rw [h1]
    exact (hcos_ac.smul hH0).neg.add (hsin_ac.smul hH1)

private lemma diracMatrixR_neg_mulVec_ac (lam : ℂ)
    {U : ℝ → Fin 2 → ℂ} (hU : AbsolutelyContinuousOnInterval U 0 Real.pi) :
    AbsolutelyContinuousOnInterval (fun x ↦ diracMatrixR (-x) lam *ᵥ U x) 0 Real.pi := by
  have hsin_ac := acOnInterval_sin_mul_neg lam
  have hcos_ac := acOnInterval_cos_mul_neg lam
  have hU0 := acOnInterval_component hU 0
  have hU1 := acOnInterval_component hU 1
  refine acOnInterval_pi_fin2 ?_ ?_
  · have h0 : (fun x : ℝ ↦ (diracMatrixR (-x) lam *ᵥ U x) 0) =
        (fun x : ℝ ↦ Complex.cos (lam * ((-x : ℝ) : ℂ)) * U x 0) -
          (fun x : ℝ ↦ Complex.sin (lam * ((-x : ℝ) : ℂ)) * U x 1) := by
      ext x
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp [sub_eq_add_neg]
    rw [h0]
    exact (hcos_ac.smul hU0).sub (hsin_ac.smul hU1)
  · have h1 : (fun x : ℝ ↦ (diracMatrixR (-x) lam *ᵥ U x) 1) =
        (fun x : ℝ ↦ Complex.sin (lam * ((-x : ℝ) : ℂ)) * U x 0) +
          (fun x : ℝ ↦ Complex.cos (lam * ((-x : ℝ) : ℂ)) * U x 1) := by
      ext x
      rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp
    rw [h1]
    exact (hsin_ac.smul hU0).add (hcos_ac.smul hU1)

private lemma exists_volterra_antideriv {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) {Y : ℝ → Fin 2 → ℂ} (hY_cont : ContinuousOn Y (Set.Icc 0 Real.pi)) :
    ∃ F : ℝ → Fin 2 → ℂ,
      AbsolutelyContinuousOnInterval F 0 Real.pi ∧
      (∀ x ∈ Set.Icc 0 Real.pi,
        F x = diracMatrixR x lam *ᵥ Y 0 + twoDelayOp P Q a₁ a₂ m lam Y x) ∧
      ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
        ∃ F'x : Fin 2 → ℂ, HasDerivAt F F'x x ∧
          diracMatrixB *ᵥ F'x + paritySign m • (P x *ᵥ Y (x - a₁)) +
            Q x *ᵥ Y (x - a₂) = lam • F x := by
  have h1 := integrableOn_volterraCore ha₁0 hP lam hY_cont
  have h2 := integrableOn_volterraCore ha₂0 hQ lam hY_cont
  let g : ℝ → Fin 2 → ℂ := fun t ↦
    paritySign m • volterraCore P a₁ lam Y t + volterraCore Q a₂ lam Y t
  have hg_int_on : MeasureTheory.IntegrableOn g (Set.Icc 0 Real.pi) :=
    (h1.smul (paritySign m)).add h2
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 Real.pi :=
    (hg_int_on.mono_set (by rw [Set.uIcc_of_le Real.pi_nonneg])).intervalIntegrable
  let H₀ : Fin 2 → ℂ :=
    paritySign m • (∫ t in a₁..0, volterraCore P a₁ lam Y t) +
      ∫ t in a₂..0, volterraCore Q a₂ lam Y t
  let H : ℝ → Fin 2 → ℂ := fun x ↦ H₀ + ∫ t in (0 : ℝ)..x, g t
  let F : ℝ → Fin 2 → ℂ := fun x ↦
    diracMatrixR x lam *ᵥ Y 0 + (diracMatrixB * diracMatrixR x lam) *ᵥ H x
  have hH_ac : AbsolutelyContinuousOnInterval H 0 Real.pi :=
    (acOnInterval_pi_fin2 (acOnInterval_const (H₀ 0)) (acOnInterval_const (H₀ 1))).add
      (intervalIntegrable_absolutelyContinuousOnInterval hg_int)
  have hR0_ac : AbsolutelyContinuousOnInterval (fun x ↦ diracMatrixR x lam *ᵥ Y 0) 0 Real.pi := by
    have hsin_ac := acOnInterval_sin_mul lam
    have hcos_ac := acOnInterval_cos_mul lam
    refine acOnInterval_pi_fin2 ?_ ?_
    · have h0 : (fun x : ℝ ↦ (diracMatrixR x lam *ᵥ Y 0) 0) =
          (fun x : ℝ ↦ Complex.cos (lam * (x : ℂ)) * Y 0 0) -
            (fun x : ℝ ↦ Complex.sin (lam * (x : ℂ)) * Y 0 1) := by
        ext x
        rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      rw [h0]
      exact (hcos_ac.smul (acOnInterval_const _)).sub (hsin_ac.smul (acOnInterval_const _))
    · have h1' : (fun x : ℝ ↦ (diracMatrixR x lam *ᵥ Y 0) 1) =
          (fun x : ℝ ↦ Complex.sin (lam * (x : ℂ)) * Y 0 0) +
            (fun x : ℝ ↦ Complex.cos (lam * (x : ℂ)) * Y 0 1) := by
        ext x
        rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp
      rw [h1']
      exact (hsin_ac.smul (acOnInterval_const _)).add (hcos_ac.smul (acOnInterval_const _))
  refine ⟨F, hR0_ac.add (diracMatrixB_mul_diracMatrixR_mulVec_ac lam hH_ac), ?_, ?_⟩
  · intro x hx
    have hH_eq : H x =
        paritySign m • (∫ t in a₁..x, volterraCore P a₁ lam Y t) +
          ∫ t in a₂..x, volterraCore Q a₂ lam Y t := by
      have h1_a10 : IntervalIntegrable (volterraCore P a₁ lam Y) MeasureTheory.volume a₁ 0 :=
        (h1.mono_set (Set.uIcc_subset_Icc ⟨ha₁0, ha₁pi⟩
          ⟨le_rfl, Real.pi_nonneg⟩)).intervalIntegrable
      have h1_0x : IntervalIntegrable (volterraCore P a₁ lam Y) MeasureTheory.volume 0 x :=
        (h1.mono_set (Set.uIcc_subset_Icc ⟨le_rfl, Real.pi_nonneg⟩ hx)).intervalIntegrable
      have h2_a20 : IntervalIntegrable (volterraCore Q a₂ lam Y) MeasureTheory.volume a₂ 0 :=
        (h2.mono_set (Set.uIcc_subset_Icc ⟨ha₂0, ha₂pi⟩
          ⟨le_rfl, Real.pi_nonneg⟩)).intervalIntegrable
      have h2_0x : IntervalIntegrable (volterraCore Q a₂ lam Y) MeasureTheory.volume 0 x :=
        (h2.mono_set (Set.uIcc_subset_Icc ⟨le_rfl, Real.pi_nonneg⟩ hx)).intervalIntegrable
      have h1_0x' : IntervalIntegrable (fun t ↦ paritySign m • volterraCore P a₁ lam Y t)
          MeasureTheory.volume 0 x := h1_0x.smul (paritySign m)
      have hg_split : ∫ t in (0 : ℝ)..x, g t =
          paritySign m • (∫ t in (0 : ℝ)..x, volterraCore P a₁ lam Y t) +
            ∫ t in (0 : ℝ)..x, volterraCore Q a₂ lam Y t := by
        dsimp only [g]
        rw [intervalIntegral.integral_add h1_0x' h2_0x, intervalIntegral.integral_smul]
      dsimp only [H, H₀]
      rw [hg_split, ← intervalIntegral.integral_add_adjacent_intervals h1_a10 h1_0x,
        ← intervalIntegral.integral_add_adjacent_intervals h2_a20 h2_0x]
      module
    dsimp only [F]
    rw [hH_eq, twoDelayOp_apply, volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hY_cont hx,
      volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hY_cont hx,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg_int.ae_hasDerivAt_integral] with x hderiv hx
    have hx_uIcc : x ∈ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le Real.pi_nonneg]
      exact Set.Ioo_subset_Icc_self hx
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 Real.pi := by simp [Real.pi_nonneg]
    have hH_deriv : HasDerivAt H (g x) x := by
      simpa [H] using (hderiv hx_uIcc 0 h0_uIcc).const_add H₀
    let F'x := -lam • ((diracMatrixB * diracMatrixR x lam) *ᵥ Y 0) +
      (lam • (diracMatrixR x lam *ᵥ H x) + (diracMatrixB * diracMatrixR x lam) *ᵥ g x)
    refine ⟨F'x, (hasDerivAt_diracMatrixR_mulVec lam (Y 0) x).add
      (hasDerivAt_diracMatrixB_mul_diracMatrixR_mulVec lam hH_deriv), ?_⟩
    have hB_F' : diracMatrixB *ᵥ F'x =
        lam • F x - (diracMatrixR x lam) *ᵥ g x := by
      dsimp only [F'x, F]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mul_assoc,
        diracMatrixB_sq, neg_one_mul, Matrix.neg_mulVec]
      module
    have hR_g : diracMatrixR x lam *ᵥ g x =
        paritySign m • (P x *ᵥ Y (x - a₁)) + Q x *ᵥ Y (x - a₂) := by
      dsimp only [g, volterraCore]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mul_assoc,
        ← diracMatrixR_add, add_neg_cancel, diracMatrixR_zero_left, one_mul]
    rw [hB_F', hR_g]
    abel

private lemma hasDerivAt_diracMatrixR_neg_sub_zero (lam : ℂ) {Y F : ℝ → Fin 2 → ℂ}
    {Y't F't : Fin 2 → ℂ} {t : ℝ}
    (hY_deriv : HasDerivAt Y Y't t) (hF_deriv : HasDerivAt F F't t)
    (hdiff : diracMatrixB *ᵥ (Y't - F't) = lam • (Y t - F t)) :
    HasDerivAt (fun s : ℝ ↦ diracMatrixR (-s) lam *ᵥ (Y s - F s)) 0 t := by
  have hsub_deriv : Y't - F't = -lam • (diracMatrixB *ᵥ (Y t - F t)) := by
    calc Y't - F't
        = -((diracMatrixB * diracMatrixB) *ᵥ (Y't - F't)) := by
            rw [diracMatrixB_sq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      _ = -(diracMatrixB *ᵥ (diracMatrixB *ᵥ (Y't - F't))) := by
            rw [Matrix.mulVec_mulVec]
      _ = -(diracMatrixB *ᵥ (lam • (Y t - F t))) := by rw [hdiff]
      _ = -lam • (diracMatrixB *ᵥ (Y t - F t)) := by rw [Matrix.mulVec_smul]; module
  have hsub_d : HasDerivAt (fun s : ℝ ↦ Y s - F s) (Y't - F't) t := hY_deriv.sub hF_deriv
  refine (hasDerivAt_diracMatrixR_neg_mulVec lam hsub_d).congr_deriv ?_
  rw [hsub_deriv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    diracMatrixB_mul_diracMatrixR_comm]
  module

private lemma acOnInterval_re {g : ℝ → ℂ} (hg : AbsolutelyContinuousOnInterval g 0 Real.pi) :
    AbsolutelyContinuousOnInterval (fun x ↦ (g x).re) 0 Real.pi := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt ?_ (hb E hE hlen)⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma acOnInterval_im {g : ℝ → ℂ} (hg : AbsolutelyContinuousOnInterval g 0 Real.pi) :
    AbsolutelyContinuousOnInterval (fun x ↦ (g x).im) 0 Real.pi := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt ?_ (hb E hE hlen)⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma ae_hasDerivAt_of_acOnInterval_complex {g : ℝ → ℂ}
    (hg : AbsolutelyContinuousOnInterval g 0 Real.pi) :
    ∀ᵐ t, t ∈ Set.uIcc 0 Real.pi → ∃ g't : ℂ, HasDerivAt g g't t := by
  filter_upwards [(acOnInterval_re hg).ae_differentiableAt,
    (acOnInterval_im hg).ae_differentiableAt] with t hre him ht
  refine ⟨((deriv (fun s ↦ (g s).re) t : ℝ) : ℂ) +
      ((deriv (fun s ↦ (g s).im) t : ℝ) : ℂ) * Complex.I, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ ((g s).re : ℂ) + ((g s).im : ℂ) * Complex.I)
      (((deriv (fun s ↦ (g s).re) t : ℝ) : ℂ) +
        ((deriv (fun s ↦ (g s).im) t : ℝ) : ℂ) * Complex.I) t :=
    (hre ht).hasDerivAt.ofReal_comp.add ((him ht).hasDerivAt.ofReal_comp.mul_const Complex.I)
  have h2 : (fun s : ℝ ↦ ((g s).re : ℂ) + ((g s).im : ℂ) * Complex.I) = g := by
    ext s; exact Complex.re_add_im (g s)
  rwa [h2] at h1

private lemma ae_hasDerivAt_diracMatrixR_neg_sub_zero
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ} (m : Fin 2) (lam : ℂ)
    {Y F : ℝ → Fin 2 → ℂ}
    (hY_ac : AbsolutelyContinuousOnInterval Y 0 Real.pi)
    (hY_ode : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      diracMatrixB *ᵥ deriv Y x + paritySign m • (P x *ᵥ Y (x - a₁)) +
        Q x *ᵥ Y (x - a₂) = lam • Y x)
    (hF_ode : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      ∃ F'x : Fin 2 → ℂ, HasDerivAt F F'x x ∧
        diracMatrixB *ᵥ F'x + paritySign m • (P x *ᵥ Y (x - a₁)) +
          Q x *ᵥ Y (x - a₂) = lam • F x) :
    ∀ᵐ t, t ∈ Set.uIcc 0 Real.pi →
      HasDerivAt (fun s : ℝ ↦ diracMatrixR (-s) lam *ᵥ (Y s - F s)) 0 t := by
  have hnull : ({0, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
    MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
  have hY0_diff := ae_hasDerivAt_of_acOnInterval_complex (acOnInterval_component hY_ac 0)
  have hY1_diff := ae_hasDerivAt_of_acOnInterval_complex (acOnInterval_component hY_ac 1)
  have hY_ode' := (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hY_ode
  have hF_ode' := (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hF_ode
  filter_upwards [hnull, hY0_diff, hY1_diff, hY_ode', hF_ode'] with
    t ht h0d h1d hY_eq' hF_ex ht_uIcc
  obtain ⟨y0', hy0'⟩ := h0d ht_uIcc
  obtain ⟨y1', hy1'⟩ := h1d ht_uIcc
  let Y't : Fin 2 → ℂ := ![y0', y1']
  have hY_deriv : HasDerivAt Y Y't t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Y't, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact hy0'
    · exact hy1'
  rw [Set.uIcc_of_le Real.pi_nonneg] at ht_uIcc
  have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
  have htpi : t ≠ Real.pi := fun h ↦ ht (by simp [h])
  have ht_open : t ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne ht_uIcc.1 ht0.symm, lt_of_le_of_ne ht_uIcc.2 htpi⟩
  obtain ⟨F't, hF_deriv, hF_ode_t⟩ := hF_ex ht_open
  have hdiff_ode : diracMatrixB *ᵥ (Y't - F't) = lam • (Y t - F t) := by
    rw [Matrix.mulVec_sub, smul_sub]
    have h1 := hY_eq' ht_open
    rw [hY_deriv.deriv] at h1
    exact sub_eq_iff_eq_add.mpr (by
      calc diracMatrixB *ᵥ Y't
          = (diracMatrixB *ᵥ Y't + paritySign m • (P t *ᵥ Y (t - a₁)) +
              Q t *ᵥ Y (t - a₂)) -
            (paritySign m • (P t *ᵥ Y (t - a₁)) + Q t *ᵥ Y (t - a₂)) := by abel
        _ = lam • Y t - (lam • F t - diracMatrixB *ᵥ F't) := by
            rw [h1, ← hF_ode_t]; abel
        _ = lam • Y t - lam • F t + diracMatrixB *ᵥ F't := by abel)
  exact hasDerivAt_diracMatrixR_neg_sub_zero lam hY_deriv hF_deriv hdiff_ode

/-- Any integral-equation solution on $[0, \pi]$ evaluates at $x = 0$ to the initial-value vector
$C \in \mathbb{C}^2$. -/
theorem isDiracIntegralSol_eval_zero {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    {m : Fin 2} {lam : ℂ} {C : Fin 2 → ℂ} {Y : ℝ → Fin 2 → ℂ}
    (hY : IsDiracIntegralSol P Q a₁ a₂ m lam C Y) :
    Y 0 = C := by
  rw [hY.eq_of_mem_Icc ⟨le_rfl, Real.pi_nonneg⟩, diracMatrixR_zero_left, Matrix.one_mulVec,
    twoDelayOp_apply, hP.volterraDelayOp_eq_zero_of_mem_Icc lam Y ⟨le_rfl, ha₁⟩,
    hQ.volterraDelayOp_eq_zero_of_mem_Icc lam Y ⟨le_rfl, ha₂⟩, smul_zero, add_zero, add_zero]

/-- Equivalence between Carathéodory solutions of the two-delay Dirac system (`IsDiracDelaySol`)
and continuous solutions of the Volterra integral equation (`IsDiracIntegralSol`) on $[0, \pi]$. -/
theorem isDiracDelaySol_iff_isDiracIntegralSol {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) (Y : ℝ → Fin 2 → ℂ) :
    IsDiracDelaySol P Q a₁ a₂ m lam Y ↔ IsDiracIntegralSol P Q a₁ a₂ m lam (Y 0) Y := by
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨F, hF_ac, hF_eq, hF_ode⟩ :=
      exists_volterra_antideriv ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hY.continuousOn
    rw [isDiracIntegralSol_iff]
    refine ⟨hY.continuousOn, fun x hx ↦ ?_⟩
    rw [← hF_eq x hx]
    let W : ℝ → Fin 2 → ℂ := fun t ↦ diracMatrixR (-t) lam *ᵥ (Y t - F t)
    have hW_ac : AbsolutelyContinuousOnInterval W 0 Real.pi :=
      diracMatrixR_neg_mulVec_ac lam (hY.absolutelyContinuousOnInterval.sub hF_ac)
    have hW_zero_deriv : ∀ᵐ t, t ∈ Set.uIcc 0 Real.pi → HasDerivAt W 0 t :=
      ae_hasDerivAt_diracMatrixR_neg_sub_zero m lam hY.absolutelyContinuousOnInterval
        hY.ae_eq hF_ode
    obtain ⟨C₀, hC₀⟩ := hW_ac.const_of_ae_hasDerivAt_zero hW_zero_deriv
    have hF0 : F 0 = Y 0 := by
      rw [hF_eq 0 ⟨le_rfl, Real.pi_nonneg⟩, diracMatrixR_zero_left, Matrix.one_mulVec,
        twoDelayOp_apply, hP.volterraDelayOp_eq_zero_of_mem_Icc lam Y ⟨le_rfl, ha₁0⟩,
        hQ.volterraDelayOp_eq_zero_of_mem_Icc lam Y ⟨le_rfl, ha₂0⟩, smul_zero, add_zero, add_zero]
    have hW0 : W 0 = 0 := by simp [W, hF0]
    have hWx : W x = 0 := by
      have hx_u : x ∈ Set.uIcc 0 Real.pi := by rwa [Set.uIcc_of_le Real.pi_nonneg]
      have h0_u : (0 : ℝ) ∈ Set.uIcc 0 Real.pi := by simp [Real.pi_nonneg]
      rw [hC₀ x hx_u, ← hC₀ 0 h0_u, hW0]
    have hsub0 : Y x - F x = 0 := by
      calc Y x - F x = (diracMatrixR x lam * diracMatrixR (-x) lam) *ᵥ (Y x - F x) := by
            rw [← diracMatrixR_add, add_neg_cancel, diracMatrixR_zero_left, Matrix.one_mulVec]
        _ = diracMatrixR x lam *ᵥ W x := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hWx, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hsub0
  · obtain ⟨F, hF_ac, hF_eq, hF_ode⟩ :=
      exists_volterra_antideriv ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hY.continuousOn
    have hFY : Set.EqOn F Y (Set.uIcc 0 Real.pi) := by
      intro x hx
      rw [Set.uIcc_of_le Real.pi_nonneg] at hx
      rw [hF_eq x hx, hY.eq_of_mem_Icc hx]
    rw [isDiracDelaySol_iff]
    refine ⟨hF_ac.congr hFY, ?_⟩
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hF_ode ⊢
    filter_upwards [hF_ode] with x hx_ex hx_open
    obtain ⟨F'x, hF_deriv, hF_eq'⟩ := hx_ex hx_open
    have hev : Y =ᶠ[nhds x] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_open] with t ht
      exact (hFY (by rw [Set.uIcc_of_le Real.pi_nonneg]; exact Set.Ioo_subset_Icc_self ht)).symm
    have hY_deriv : HasDerivAt Y F'x x := hF_deriv.congr_of_eventuallyEq hev
    rw [hY_deriv.deriv]
    conv_rhs =>
      rw [← hFY (by rw [Set.uIcc_of_le Real.pi_nonneg]; exact Set.Ioo_subset_Icc_self hx_open)]
    exact hF_eq'

/-! ### 2. Picard Two-Step Exactness, Fundamental Solution, and BVP Eigenvalues -/

private lemma volterraDelayOp_eq_zero_of_eq_zero_on {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a b : ℝ} (hP : IsDiracPotential a P) (lam : ℂ) {Z : ℝ → Fin 2 → ℂ}
    (hZ : ∀ t ∈ Set.Icc 0 b, Z t = 0) {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b + a) :
    volterraDelayOp P a lam Z x = 0 := by
  by_cases hxa : x ≤ a
  · exact hP.volterraDelayOp_eq_zero_of_mem_Icc lam Z ⟨hx0, hxa⟩
  · push Not at hxa
    rw [volterraDelayOp_apply, intervalIntegral.integral_of_le hxa.le]
    have hcongr : Set.EqOn
        (fun t ↦ (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a)) 0 (Set.Ioc a x) := by
      intro t ht
      have hta : t - a ∈ Set.Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [hZ (t - a) hta]
    simp [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]

/-- If $Z$ vanishes on $[0, b]$, then the two-delay Volterra operator $\mathcal{T} Z$ vanishes
on $[0, b + \min(a_1, a_2)]$. -/
theorem twoDelayOp_eq_zero_of_eq_zero_on {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ b : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) {Z : ℝ → Fin 2 → ℂ}
    (hZ : ∀ t ∈ Set.Icc 0 b, Z t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (b + min a₁ a₂)) :
    twoDelayOp P Q a₁ a₂ m lam Z x = 0 := by
  have hx1 : x ≤ b + a₁ := by linarith [hx.2, min_le_left a₁ a₂]
  have hx2 : x ≤ b + a₂ := by linarith [hx.2, min_le_right a₁ a₂]
  rw [twoDelayOp_apply,
    volterraDelayOp_eq_zero_of_eq_zero_on hP lam hZ hx.1 hx1,
    volterraDelayOp_eq_zero_of_eq_zero_on hQ lam hZ hx.1 hx2,
    smul_zero, add_zero]

/-- When $a_1, a_2 \ge \pi / 3$, the third Picard iterate $\mathcal{T}^3 Z$ vanishes identically
on $[0, \pi]$ for every $Z : \mathbb{R} \to \mathbb{C}^2$. -/
theorem twoDelayOp_iter_three_eq_zero {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ : ℝ} (ha₁ : Real.pi / 3 ≤ a₁) (ha₂ : Real.pi / 3 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) (Z : ℝ → Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    twoDelayOp P Q a₁ a₂ m lam
      (twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Z)) x = 0 := by
  have hpi := Real.pi_pos
  let a := min a₁ a₂
  have ha_ge : Real.pi / 3 ≤ a := le_min ha₁ ha₂
  have h1 : ∀ t ∈ Set.Icc 0 a, twoDelayOp P Q a₁ a₂ m lam Z t = 0 := by
    intro t ht
    rw [twoDelayOp_apply,
      hP.volterraDelayOp_eq_zero_of_mem_Icc lam Z ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      hQ.volterraDelayOp_eq_zero_of_mem_Icc lam Z ⟨ht.1, ht.2.trans (min_le_right _ _)⟩,
      smul_zero, add_zero]
  have h2 : ∀ t ∈ Set.Icc 0 (a + a),
      twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Z) t = 0 :=
    fun t ht ↦ twoDelayOp_eq_zero_of_eq_zero_on hP hQ m lam h1 ht
  exact twoDelayOp_eq_zero_of_eq_zero_on hP hQ m lam h2
    ⟨hx.1, hx.2.trans (by linarith)⟩

/-- Continuity of the two-delay Volterra operator $\mathcal{T} Z$ on $[0, \pi]$ whenever $Z$ is
continuous on $[0, \pi]$. -/
theorem twoDelayOp_continuousOn {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) {Z : ℝ → Fin 2 → ℂ} (hZ : ContinuousOn Z (Set.Icc 0 Real.pi)) :
    ContinuousOn (twoDelayOp P Q a₁ a₂ m lam Z) (Set.Icc 0 Real.pi) := by
  obtain ⟨F, hF_ac, hF_eq, _⟩ :=
    exists_volterra_antideriv ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hZ
  have hF_cont : ContinuousOn F (Set.Icc 0 Real.pi) := by
    simpa [Set.uIcc_of_le Real.pi_nonneg] using hF_ac.continuousOn
  have hR_cont : ContinuousOn (fun x : ℝ ↦ diracMatrixR x lam *ᵥ Z 0) (Set.Icc 0 Real.pi) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h0 : (fun x : ℝ ↦ (diracMatrixR x lam *ᵥ Z 0) 0) =
          fun x : ℝ ↦ Complex.cos (lam * (x : ℂ)) * Z 0 0 -
            Complex.sin (lam * (x : ℂ)) * Z 0 1 := by
        ext x; rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      rw [h0]
      exact (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
        |>.mul continuous_const).sub
        (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)
        |>.mul continuous_const) |>.continuousOn
    · have h1 : (fun x : ℝ ↦ (diracMatrixR x lam *ᵥ Z 0) 1) =
          fun x : ℝ ↦ Complex.sin (lam * (x : ℂ)) * Z 0 0 +
            Complex.cos (lam * (x : ℂ)) * Z 0 1 := by
        ext x; rw [diracMatrixR_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp
      rw [h1]
      exact (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)
        |>.mul continuous_const).add
        (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
        |>.mul continuous_const) |>.continuousOn
  exact (hF_cont.sub hR_cont).congr fun x hx ↦ by rw [Pi.sub_apply, hF_eq x hx]; abel

lemma continuousOn_diracFreeSol (lam : ℂ) :
    ContinuousOn (fun t : ℝ ↦ diracFreeSol t lam) (Set.Icc 0 Real.pi) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, diracFreeSol_apply_zero,
    diracFreeSol_apply_one]
  · exact (Complex.continuous_sin.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  · exact (Complex.continuous_cos.comp
      (continuous_const.mul Complex.continuous_ofReal)).neg.continuousOn

private lemma twoDelayOp_add_right {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) {Z₁ Z₂ : ℝ → Fin 2 → ℂ}
    (hZ₁ : ContinuousOn Z₁ (Set.Icc 0 Real.pi)) (hZ₂ : ContinuousOn Z₂ (Set.Icc 0 Real.pi))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    twoDelayOp P Q a₁ a₂ m lam (fun t ↦ Z₁ t + Z₂ t) x =
      twoDelayOp P Q a₁ a₂ m lam Z₁ x + twoDelayOp P Q a₁ a₂ m lam Z₂ x := by
  have hZ₁₂ : ContinuousOn (fun t ↦ Z₁ t + Z₂ t) (Set.Icc 0 Real.pi) := hZ₁.add hZ₂
  have hint1 : IntervalIntegrable (volterraCore P a₁ lam Z₁) MeasureTheory.volume a₁ x :=
    ((integrableOn_volterraCore ha₁0 hP lam hZ₁).mono_set
      (Set.uIcc_subset_Icc ⟨ha₁0, ha₁pi⟩ hx)).intervalIntegrable
  have hint2 : IntervalIntegrable (volterraCore P a₁ lam Z₂) MeasureTheory.volume a₁ x :=
    ((integrableOn_volterraCore ha₁0 hP lam hZ₂).mono_set
      (Set.uIcc_subset_Icc ⟨ha₁0, ha₁pi⟩ hx)).intervalIntegrable
  have hint3 : IntervalIntegrable (volterraCore Q a₂ lam Z₁) MeasureTheory.volume a₂ x :=
    ((integrableOn_volterraCore ha₂0 hQ lam hZ₁).mono_set
      (Set.uIcc_subset_Icc ⟨ha₂0, ha₂pi⟩ hx)).intervalIntegrable
  have hint4 : IntervalIntegrable (volterraCore Q a₂ lam Z₂) MeasureTheory.volume a₂ x :=
    ((integrableOn_volterraCore ha₂0 hQ lam hZ₂).mono_set
      (Set.uIcc_subset_Icc ⟨ha₂0, ha₂pi⟩ hx)).intervalIntegrable
  rw [twoDelayOp_apply, twoDelayOp_apply, twoDelayOp_apply,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₁₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₁ hx,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₁₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₁ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₂ hx]
  have hc1 : volterraCore P a₁ lam (fun t ↦ Z₁ t + Z₂ t) =
      fun t ↦ volterraCore P a₁ lam Z₁ t + volterraCore P a₁ lam Z₂ t := by
    ext t; simp [volterraCore, Matrix.mulVec_add]
  have hc2 : volterraCore Q a₂ lam (fun t ↦ Z₁ t + Z₂ t) =
      fun t ↦ volterraCore Q a₂ lam Z₁ t + volterraCore Q a₂ lam Z₂ t := by
    ext t; simp [volterraCore, Matrix.mulVec_add]
  rw [hc1, hc2, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_add hint3 hint4, Matrix.mulVec_add, Matrix.mulVec_add, smul_add]
  abel

private lemma twoDelayOp_sub_right {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) {Z₁ Z₂ : ℝ → Fin 2 → ℂ}
    (hZ₁ : ContinuousOn Z₁ (Set.Icc 0 Real.pi)) (hZ₂ : ContinuousOn Z₂ (Set.Icc 0 Real.pi))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    twoDelayOp P Q a₁ a₂ m lam (fun t ↦ Z₁ t - Z₂ t) x =
      twoDelayOp P Q a₁ a₂ m lam Z₁ x - twoDelayOp P Q a₁ a₂ m lam Z₂ x := by
  have hZ₁₂ : ContinuousOn (fun t ↦ Z₁ t - Z₂ t) (Set.Icc 0 Real.pi) := hZ₁.sub hZ₂
  have hint1 : IntervalIntegrable (volterraCore P a₁ lam Z₁) MeasureTheory.volume a₁ x :=
    ((integrableOn_volterraCore ha₁0 hP lam hZ₁).mono_set
      (Set.uIcc_subset_Icc ⟨ha₁0, ha₁pi⟩ hx)).intervalIntegrable
  have hint2 : IntervalIntegrable (volterraCore P a₁ lam Z₂) MeasureTheory.volume a₁ x :=
    ((integrableOn_volterraCore ha₁0 hP lam hZ₂).mono_set
      (Set.uIcc_subset_Icc ⟨ha₁0, ha₁pi⟩ hx)).intervalIntegrable
  have hint3 : IntervalIntegrable (volterraCore Q a₂ lam Z₁) MeasureTheory.volume a₂ x :=
    ((integrableOn_volterraCore ha₂0 hQ lam hZ₁).mono_set
      (Set.uIcc_subset_Icc ⟨ha₂0, ha₂pi⟩ hx)).intervalIntegrable
  have hint4 : IntervalIntegrable (volterraCore Q a₂ lam Z₂) MeasureTheory.volume a₂ x :=
    ((integrableOn_volterraCore ha₂0 hQ lam hZ₂).mono_set
      (Set.uIcc_subset_Icc ⟨ha₂0, ha₂pi⟩ hx)).intervalIntegrable
  rw [twoDelayOp_apply, twoDelayOp_apply, twoDelayOp_apply,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₁₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₁ hx,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₁₂ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₁ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ₂ hx]
  have hc1 : volterraCore P a₁ lam (fun t ↦ Z₁ t - Z₂ t) =
      fun t ↦ volterraCore P a₁ lam Z₁ t - volterraCore P a₁ lam Z₂ t := by
    ext t; simp [volterraCore, Matrix.mulVec_sub]
  have hc2 : volterraCore Q a₂ lam (fun t ↦ Z₁ t - Z₂ t) =
      fun t ↦ volterraCore Q a₂ lam Z₁ t - volterraCore Q a₂ lam Z₂ t := by
    ext t; simp [volterraCore, Matrix.mulVec_sub]
  rw [hc1, hc2, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_sub hint3 hint4, Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub]
  abel

private lemma twoDelayOp_smul_right {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi) (ha₂0 : 0 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam c : ℂ) {Z : ℝ → Fin 2 → ℂ} (hZ : ContinuousOn Z (Set.Icc 0 Real.pi))
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    twoDelayOp P Q a₁ a₂ m lam (fun t ↦ c • Z t) x =
      c • twoDelayOp P Q a₁ a₂ m lam Z x := by
  have hZc : ContinuousOn (fun t ↦ c • Z t) (Set.Icc 0 Real.pi) :=
    (continuousOn_const (c := c)).smul hZ
  rw [twoDelayOp_apply, twoDelayOp_apply,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZc hx,
    volterraDelayOp_eq_mulVec_integral ha₁0 ha₁pi hP lam hZ hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZc hx,
    volterraDelayOp_eq_mulVec_integral ha₂0 ha₂pi hQ lam hZ hx]
  have hc1 : volterraCore P a₁ lam (fun t ↦ c • Z t) =
      fun t ↦ c • volterraCore P a₁ lam Z t := by
    ext t; simp [volterraCore, Matrix.mulVec_smul]
  have hc2 : volterraCore Q a₂ lam (fun t ↦ c • Z t) =
      fun t ↦ c • volterraCore Q a₂ lam Z t := by
    ext t; simp [volterraCore, Matrix.mulVec_smul]
  rw [hc1, hc2, intervalIntegral.integral_smul, intervalIntegral.integral_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_comm]

/-- At $x = 0$, the fundamental solution `fundamentalSol` evaluates to `initialVec`. -/
theorem fundamentalSol_eval_zero {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    fundamentalSol P Q a₁ a₂ m lam 0 = initialVec := by
  rw [fundamentalSol_apply, diracFreeSol_zero,
    twoDelayOp_apply, twoDelayOp_apply,
    hP.volterraDelayOp_eq_zero_of_mem_Icc lam _ ⟨le_rfl, ha₁⟩,
    hQ.volterraDelayOp_eq_zero_of_mem_Icc lam _ ⟨le_rfl, ha₂⟩,
    hP.volterraDelayOp_eq_zero_of_mem_Icc lam _ ⟨le_rfl, ha₁⟩,
    hQ.volterraDelayOp_eq_zero_of_mem_Icc lam _ ⟨le_rfl, ha₂⟩,
    smul_zero, add_zero, add_zero, add_zero]

/-- When $\pi / 3 \le a_1, a_2 \le \pi$, `fundamentalSol P Q a₁ a₂ m lam` solves the Volterra
integral equation on $[0, \pi]$ with initial vector `initialVec`. -/
theorem isDiracIntegralSol_fundamentalSol {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi)
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    IsDiracIntegralSol P Q a₁ a₂ m lam initialVec (fundamentalSol P Q a₁ a₂ m lam) := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  let Y₀ : ℝ → Fin 2 → ℂ := fun t ↦ diracFreeSol t lam
  have hY₀ : ContinuousOn Y₀ (Set.Icc 0 Real.pi) := continuousOn_diracFreeSol lam
  have hTY₀ : ContinuousOn (twoDelayOp P Q a₁ a₂ m lam Y₀) (Set.Icc 0 Real.pi) :=
    twoDelayOp_continuousOn ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hY₀
  have hT2Y₀ : ContinuousOn (twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀))
      (Set.Icc 0 Real.pi) :=
    twoDelayOp_continuousOn ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hTY₀
  rw [isDiracIntegralSol_iff]
  refine ⟨((hY₀.add hTY₀).add hT2Y₀).congr fun x _ ↦ fundamentalSol_apply P Q a₁ a₂ m lam x,
    fun x hx ↦ ?_⟩
  let Z₁ : ℝ → Fin 2 → ℂ := fun t ↦ Y₀ t + twoDelayOp P Q a₁ a₂ m lam Y₀ t
  let Z₂ : ℝ → Fin 2 → ℂ := twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀)
  have hZ₁_cont : ContinuousOn Z₁ (Set.Icc 0 Real.pi) := hY₀.add hTY₀
  have hsum : fundamentalSol P Q a₁ a₂ m lam = fun t ↦ Z₁ t + Z₂ t := by
    ext t i; exact congr_fun (fundamentalSol_apply P Q a₁ a₂ m lam t) i
  rw [hsum, diracMatrixR_mulVec_initialVec,
    twoDelayOp_add_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hZ₁_cont hT2Y₀ hx]
  dsimp only [Z₁, Z₂]
  rw [twoDelayOp_add_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hY₀ hTY₀ hx,
    twoDelayOp_iter_three_eq_zero ha₁ ha₂ hP hQ m lam Y₀ hx, add_zero]
  dsimp only [Y₀]
  abel

/-- When $\pi / 3 \le a_1, a_2 \le \pi$, `fundamentalSol P Q a₁ a₂ m lam` is a Carathéodory
solution of the two-delay Dirac differential equation on $[0, \pi]$. -/
theorem isDiracDelaySol_fundamentalSol {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi)
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    IsDiracDelaySol P Q a₁ a₂ m lam (fundamentalSol P Q a₁ a₂ m lam) := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  rw [isDiracDelaySol_iff_isDiracIntegralSol ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam,
    fundamentalSol_eval_zero ha₁0 ha₂0 hP hQ m lam]
  exact isDiracIntegralSol_fundamentalSol ha₁ ha₁pi ha₂ ha₂pi hP hQ m lam

/-- Any Carathéodory solution $Y$ on $[0, \pi]$ with $y_1(0) = 0$ is a scalar multiple of the
fundamental solution `fundamentalSol` on $[0, \pi]$ whenever $\pi / 3 \le a_1, a_2 \le \pi$. -/
theorem eq_smul_fundamentalSol_of_isDiracDelaySol {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ : ℝ} (ha₁ : Real.pi / 3 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi)
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    {m : Fin 2} {lam : ℂ} {Y : ℝ → Fin 2 → ℂ}
    (hY : IsDiracDelaySol P Q a₁ a₂ m lam Y) (hY0 : Y 0 0 = 0) :
    ∀ x ∈ Set.Icc 0 Real.pi, Y x = (-Y 0 1) • fundamentalSol P Q a₁ a₂ m lam x := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hY_int := (isDiracDelaySol_iff_isDiracIntegralSol ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam Y).mp hY
  have hF_int := isDiracIntegralSol_fundamentalSol ha₁ ha₁pi ha₂ ha₂pi hP hQ m lam
  let c : ℂ := -Y 0 1
  have hY0_vec : Y 0 = c • initialVec := by
    refine vec_fin2_ext ?_ ?_ <;> simp [c, initialVec_zero, initialVec_one, hY0]
  have hcF_cont : ContinuousOn (fun t ↦ c • fundamentalSol P Q a₁ a₂ m lam t) (Set.Icc 0 Real.pi) :=
    (continuousOn_const (c := c)).smul hF_int.continuousOn
  let D : ℝ → Fin 2 → ℂ := fun t ↦ Y t - c • fundamentalSol P Q a₁ a₂ m lam t
  have hD_cont : ContinuousOn D (Set.Icc 0 Real.pi) :=
    hY_int.continuousOn.sub hcF_cont
  have hD_fixed : ∀ t ∈ Set.Icc 0 Real.pi, D t = twoDelayOp P Q a₁ a₂ m lam D t := by
    intro t ht
    dsimp only [D]
    rw [hY_int.eq_of_mem_Icc ht, hF_int.eq_of_mem_Icc ht, hY0_vec, Matrix.mulVec_smul,
      twoDelayOp_sub_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hY_int.continuousOn hcF_cont ht,
      twoDelayOp_smul_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam c hF_int.continuousOn ht]
    module
  have hD_cont1 : ContinuousOn (twoDelayOp P Q a₁ a₂ m lam D) (Set.Icc 0 Real.pi) :=
    twoDelayOp_continuousOn ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hD_cont
  intro x hx
  have hstep1 : D x = twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam D) x := by
    rw [hD_fixed x hx]
    have hcongr : Set.EqOn D (twoDelayOp P Q a₁ a₂ m lam D) (Set.Icc 0 Real.pi) :=
      fun t ht ↦ hD_fixed t ht
    have hdiff0 : ∀ t ∈ Set.Icc 0 Real.pi,
        (fun s ↦ D s - twoDelayOp P Q a₁ a₂ m lam D s) t = 0 :=
      fun t ht ↦ sub_eq_zero.mpr (hcongr ht)
    have hsub := twoDelayOp_sub_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hD_cont hD_cont1 hx
    have hzero := twoDelayOp_eq_zero_of_eq_zero_on hP hQ m lam hdiff0
      ⟨hx.1, hx.2.trans (le_add_of_nonneg_right (le_min ha₁0 ha₂0))⟩
    exact sub_eq_zero.mp (hsub.symm.trans hzero)
  have hstep2 : twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam D) x =
      twoDelayOp P Q a₁ a₂ m lam
        (twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam D)) x := by
    have hcongr : Set.EqOn D (twoDelayOp P Q a₁ a₂ m lam D) (Set.Icc 0 Real.pi) :=
      fun t ht ↦ hD_fixed t ht
    have hdiff0 : ∀ t ∈ Set.Icc 0 Real.pi,
        (fun s ↦ D s - twoDelayOp P Q a₁ a₂ m lam D s) t = 0 :=
      fun t ht ↦ sub_eq_zero.mpr (hcongr ht)
    have hcongr1 : Set.EqOn (twoDelayOp P Q a₁ a₂ m lam D)
        (twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam D)) (Set.Icc 0 Real.pi) := by
      intro t ht
      have hs := twoDelayOp_sub_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hD_cont hD_cont1 ht
      have hz := twoDelayOp_eq_zero_of_eq_zero_on hP hQ m lam hdiff0
        ⟨ht.1, ht.2.trans (le_add_of_nonneg_right (le_min ha₁0 ha₂0))⟩
      exact sub_eq_zero.mp (hs.symm.trans hz)
    have hdiff1 : ∀ t ∈ Set.Icc 0 Real.pi,
        (fun s ↦ twoDelayOp P Q a₁ a₂ m lam D s -
          twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam D) s) t = 0 :=
      fun t ht ↦ sub_eq_zero.mpr (hcongr1 ht)
    have hsub2 := twoDelayOp_sub_right ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hD_cont1
      (twoDelayOp_continuousOn ha₁0 ha₁pi ha₂0 ha₂pi hP hQ m lam hD_cont1) hx
    have hzero2 := twoDelayOp_eq_zero_of_eq_zero_on hP hQ m lam hdiff1
      ⟨hx.1, hx.2.trans (le_add_of_nonneg_right (le_min ha₁0 ha₂0))⟩
    exact sub_eq_zero.mp (hsub2.symm.trans hzero2)
  have hDx0 : D x = 0 := by
    rw [hstep1, hstep2, twoDelayOp_iter_three_eq_zero ha₁ ha₂ hP hQ m lam D hx]
  exact sub_eq_zero.mp hDx0

/-- Equivalence between spectral eigenvalues of the boundary value problem $D_j(P, Q, m)$ and
zeros of the characteristic function $\Delta_j^m(\lambda) = y_j^m(\pi, \lambda)$ for
$\pi / 3 \le a_1, a_2 \le \pi$. -/
theorem isDiracBVPEigenvalue_iff_charFun_eq_zero {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ : ℝ} (ha₁ : Real.pi / 3 ≤ a₁) (ha₁pi : a₁ ≤ Real.pi)
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂pi : a₂ ≤ Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) (lam : ℂ) :
    IsDiracBVPEigenvalue P Q a₁ a₂ m j lam ↔ charFun P Q a₁ a₂ m j lam = 0 := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  rw [isDiracBVPEigenvalue_iff, charFun_apply]
  refine ⟨fun ⟨Y, hBVP, x₀, hx₀, hYx₀⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hscale := eq_smul_fundamentalSol_of_isDiracDelaySol ha₁ ha₁pi ha₂ ha₂pi hP hQ
      hBVP.isDiracDelaySol hBVP.eval_zero_zero
    have hc_ne : -Y 0 1 ≠ 0 := by
      intro hc
      apply hYx₀
      rw [hscale x₀ hx₀, hc, zero_smul]
    have hpi_eq := congr_fun (hscale Real.pi ⟨Real.pi_nonneg, le_rfl⟩) j
    rw [hBVP.eval_pi, Pi.smul_apply, smul_eq_mul] at hpi_eq
    exact (mul_eq_zero.mp hpi_eq.symm).resolve_left hc_ne
  · refine ⟨fundamentalSol P Q a₁ a₂ m lam, ?_, 0, ⟨le_rfl, Real.pi_nonneg⟩, ?_⟩
    · rw [isDiracBVPSol_iff]
      refine ⟨isDiracDelaySol_fundamentalSol ha₁ ha₁pi ha₂ ha₂pi hP hQ m lam, ?_, h0⟩
      rw [fundamentalSol_eval_zero ha₁0 ha₂0 hP hQ m lam, initialVec_zero]
    · intro hzero
      have h1 := congr_fun hzero 1
      rw [fundamentalSol_eval_zero ha₁0 ha₂0 hP hQ m lam, initialVec_one, Pi.zero_apply] at h1
      norm_num at h1

end Papers.arxiv_2308_08439
