module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.ActuatorLimits

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2303_01288.Controllability

/-!
# Non-Degenerate Trajectory Witnesses for Problems 5 and 6

This module constructs non-degenerate joint trajectory witnesses (`tf = 1`, `P₀ = 1 ≠ 0`,
`(P t).PosSemidef`, `(m t).ofLp 4 > 0`, and `m 1 ∈ landingTargetSet`) establishing strict
non-vacuity of the closed-loop actuator-limit formulations in
`Papers.«arxiv-2303.01288».ActuatorLimits` under standard Lean axioms:

* `Papers.«arxiv-2303.01288».exists_saturatedFeedbackFeasible_witness`: Problem 5
  (`IsSaturatedFeedbackFeasible`) with $C^\infty$ saturation `smoothSaturation (1/5) (4/5) (1/10)`.
* `Papers.«arxiv-2303.01288».exists_chanceConstrainedFeedbackFeasible_witness`: Problem 6
  (`IsChanceConstrainedFeedbackFeasible`) at confidence `p = 99 / 100` with nonzero radial gain
  `feedbackGainNorm (ν 0) ≠ 0` and strictly positive variance `feedbackVariance (P 0) (ν 0)`.

## Source correspondence

`arXiv:2303.01288v1`, Section 4.3.2 (`Application.tex`,
Problems `\label{pb:VLscoc}` and `\label{pb:mpProba}`).

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix
open scoped NNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

private lemma poweredDescentDispersion_const_ten (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentDispersion 1 1 x u = poweredDescentDispersion (k := 10) 1 1 0 0 := by
  ext i j; simp

private lemma poweredDescentSaturatedFeedbackDrift_ref_eq (s : ℝ) :
    let sat := smoothSaturation (1 / 5) (4 / 5) (1 / 10)
    let ν₀ := mkFeedbackParam (1 / 2) (Real.pi / 2) 0 0
    ∀ y : EuclideanSpace ℝ (Fin 5),
      poweredDescentSaturatedFeedbackDrift 1 1 1 sat y ν₀ =
        poweredDescentDrift 1 1 1 y (poweredDescentRefControl s) := by
  intro sat ν₀ y
  have hsat_half : sat (1 / 2) = 1 / 2 := by norm_num [sat, smoothSaturation_apply]
  have hamp : feedbackRadialAmp y ν₀ = 1 / 2 := by simp [ν₀]
  have hang : feedbackAngleCmd y ν₀ = Real.pi / 2 := by simp [ν₀]
  have hlaw : saturatedFeedbackLaw sat y ν₀ = poweredDescentRefControl s := by
    rw [saturatedFeedbackLaw_def, hamp, hang, hsat_half, poweredDescentRefControl_apply]
    ext i; fin_cases i <;>
      simp [polarUnitVec_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [poweredDescentSaturatedFeedbackDrift_def, hlaw]

/-- **Non-degenerate Problem 5 feasibility witness**: for `T = 1`, `q = 1`, `g₀ = 1`,
`uMin = 1 / 5`, `uMax = 4 / 5`, `σy = 1`, `σz = 1`, `sat = smoothSaturation (1 / 5) (4 / 5)
(1 / 10)`, `P₀ = 1` (`P₀ ≠ 0`), and `tf = 1`, the constant midpoint feedback
`ν₀ = mkFeedbackParam (1 / 2) (π / 2) 0 0` and `(poweredDescentRefMean, P)` satisfy
`IsSaturatedFeedbackFeasible` with positive-semidefinite covariance `P t` and `m 1 ∈ S`. -/
theorem exists_saturatedFeedbackFeasible_witness :
    let sat := smoothSaturation (1 / 5) (4 / 5) (1 / 10)
    let ν₀ := mkFeedbackParam (1 / 2) (Real.pi / 2) 0 0
    ∃ P : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      IsSaturatedFeedbackFeasible 1 1 1 (1 / 5) (4 / 5) 1 1 sat
        (poweredDescentRefMean 0) 1 1 (fun _ ↦ ν₀) poweredDescentRefMean P ∧
      P 0 = 1 ∧ P 0 ≠ 0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosSemidef) := by
  intro sat ν₀
  have hdrift_eq : ∀ s y, poweredDescentSaturatedFeedbackDrift 1 1 1 sat y ν₀ =
      poweredDescentDrift 1 1 1 y (poweredDescentRefControl s) :=
    poweredDescentSaturatedFeedbackDrift_ref_eq
  have hm_det : IsDetTrajectory (poweredDescentSaturatedFeedbackDrift 1 1 1 sat) (fun _ ↦ ν₀)
      1 (poweredDescentRefMean 0) poweredDescentRefMean := by
    have hm := isDetTrajectory_poweredDescentRefMean
    refine ⟨hm.1, hm.2.1.congr_fun (fun s _ ↦ (hdrift_eq s _).symm) measurableSet_Icc,
      fun t ht ↦ ?_⟩
    rw [hm.2.2 t ht]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ (hdrift_eq s _).symm
  have hJ : IntegrableOn
      (fun s ↦ spatialJacobian (poweredDescentSaturatedFeedbackDrift 1 1 1 sat)
        (poweredDescentRefMean s) ν₀) (Set.Icc 0 1) volume := by
    have hcongr : (fun s ↦ spatialJacobian (poweredDescentSaturatedFeedbackDrift 1 1 1 sat)
          (poweredDescentRefMean s) ν₀) =
        fun s ↦ spatialJacobian (poweredDescentDrift 1 1 1)
          (poweredDescentRefMean s) (poweredDescentRefControl s) := by
      ext s i j
      have hfn : (fun y ↦ poweredDescentSaturatedFeedbackDrift 1 1 1 sat y ν₀) =
          fun y ↦ poweredDescentDrift 1 1 1 y (poweredDescentRefControl s) :=
        funext (hdrift_eq s)
      simp only [spatialJacobian_apply, hfn]
    rw [hcongr]; exact integrableOn_spatialJacobian_poweredDescentRefMean
  have hG : IntegrableOn
      (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
        (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ)
      (Set.Icc 0 1) volume := by
    have heq : (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
          (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ) =
        fun _ ↦ poweredDescentDispersion (k := 10) 1 1 0 0 *
          (poweredDescentDispersion (k := 10) 1 1 0 0)ᵀ := by
      funext s; rw [poweredDescentDispersion_const_ten]
    rw [heq]; exact continuousOn_const.integrableOn_Icc
  obtain ⟨P, hP⟩ := exists_cov_isStatLinTrajectory zero_le_one (1 : Matrix (Fin 5) (Fin 5) ℝ)
    hm_det hJ hG
  have hP0 : P 0 = 1 := by simpa using hP.cov_eq ⟨le_rfl, zero_le_one⟩
  have hν_adm : IsAdmissibleControl Set.univ 1 (fun _ : ℝ ↦ ν₀) :=
    ⟨zero_le_one, memLp_const _, .of_forall fun _ ↦ Set.mem_univ _⟩
  refine ⟨P, ?_, hP0, by rw [hP0]; exact one_ne_zero, fun t ht ↦
      hP.posSemidef_cov zero_le_one Matrix.PosSemidef.one hJ hG ht⟩
  rw [isSaturatedFeedbackFeasible_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isSaturationFunction_smoothSaturation (by norm_num) _,
    contDiff_smoothSaturation _ _ (by norm_num),
    ⟨Matrix.PosSemidef.one, hν_adm, hP, poweredDescentRefMean_one_mem_landingTargetSet, by simp⟩,
    fun t ht ↦ lt_of_lt_of_le (by norm_num) (poweredDescentRefMean_mass_ge ht)⟩

private def coordCLM5 (i : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordCLM5_apply (i : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    coordCLM5 i x = x.ofLp i := rfl

private lemma abs_ofLp_le_norm5 (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin 5 ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma abs_apply_le_l2_opNorm5 (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single j 1
  have hej : ‖ej‖ ≤ 1 := by rw [PiLp.norm_single]; norm_num
  have hmul : ‖(EuclideanSpace.equiv (Fin 5) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have hcoord : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin 5) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    have h1 := abs_ofLp_le_norm5 ((EuclideanSpace.equiv (Fin 5) ℝ).symm (M *ᵥ ej.ofLp)) i
    simpa [ej, PiLp.ofLp_single, Matrix.mulVec_single_one] using h1
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) hej))

private lemma l2_opNorm5_le_of_entry_le_one {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ i j : Fin 5, |M i j| ≤ 1) :
    ‖M‖ ≤ ∑ i : Fin 5, ∑ j : Fin 5, ‖Matrix.single i j (1 : ℝ)‖ := by
  have hdec : M = ∑ i : Fin 5, ∑ j : Fin 5, M i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext a b; simp [Matrix.single]
  rw [hdec]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hM i j)

private lemma feedbackLaw_eps_eq (ε : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    let ν₀ := mkFeedbackParam (1 / 2) (Real.pi / 2) (ε • EuclideanSpace.single 0 1) 0
    poweredDescentFeedbackDrift 1 1 1 y ν₀ =
      !₂[y.ofLp 2, y.ofLp 3, 0, (1 / y.ofLp 4) * (1 / 2 + ε * y.ofLp 0) - 1,
        -|1 / 2 + ε * y.ofLp 0|] := by
  intro ν₀
  have hamp : feedbackRadialAmp y ν₀ = 1 / 2 + ε * y.ofLp 0 := by
    simp [ν₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
      Pi.single_apply, mul_comm]
  have hang : feedbackAngleCmd y ν₀ = Real.pi / 2 := by simp [ν₀]
  have hpol : polarUnitVec (Real.pi / 2) = !₂[0, 1] := by
    ext i; fin_cases i <;> simp [polarUnitVec_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hnorm : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← hpol, norm_polarUnitVec]
  rw [poweredDescentFeedbackDrift_apply, feedbackLaw_def, hamp, hang, hpol]
  ext i; fin_cases i <;> simp [poweredDescentDrift_def, norm_smul, hnorm]

private lemma spatialJacobian_fb_ref_eq (ε s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let ν₀ := mkFeedbackParam (1 / 2) (Real.pi / 2) (ε • EuclideanSpace.single 0 1) 0
    spatialJacobian (poweredDescentFeedbackDrift 1 1 1) (poweredDescentRefMean s) ν₀ =
      Matrix.of fun i j : Fin 5 ↦
        if i = 0 ∧ j = 2 then (1 : ℝ)
        else if i = 1 ∧ j = 3 then 1
        else if i = 3 ∧ j = 0 then ε / (2 - s / 2)
        else if i = 3 ∧ j = 4 then -(1 / 2 : ℝ) / (2 - s / 2) ^ 2
        else if i = 4 ∧ j = 0 then -ε
        else 0 := by
  intro ν₀
  let x := poweredDescentRefMean s
  have hx0 : x.ofLp 0 = 0 := ofLp_poweredDescentRefMean_zero s
  have hx4 : x.ofLp 4 ≠ 0 := by
    have hge := poweredDescentRefMean_mass_ge hs; linarith
  have hcont_lin : Continuous fun y : EuclideanSpace ℝ (Fin 5) ↦ 1 / 2 + ε * y.ofLp 0 :=
    continuous_const.add (continuous_const.mul (coordCLM5 0).continuous)
  have hnhds : {y : EuclideanSpace ℝ (Fin 5) | 0 < 1 / 2 + ε * y.ofLp 0} ∈ 𝓝 x :=
    (isOpen_Ioi.preimage hcont_lin).mem_nhds (by simp [hx0])
  have hev : (fun y ↦ poweredDescentFeedbackDrift 1 1 1 y ν₀) =ᶠ[𝓝 x]
      fun y ↦
        (y.ofLp 2 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 5)) +
          y.ofLp 3 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 5))) +
        ((y.ofLp 4)⁻¹ * (1 / 2 + ε * y.ofLp 0) - 1) •
          (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 5)) +
        (-(1 / 2 + ε * y.ofLp 0)) •
          (EuclideanSpace.single 4 1 : EuclideanSpace ℝ (Fin 5)) := by
    filter_upwards [hnhds] with y hy
    rw [feedbackLaw_eps_eq ε y, abs_of_pos hy]
    ext k; fin_cases k <;> simp
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (y.ofLp 4)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(x.ofLp 4 ^ 2)⁻¹)).comp (coordCLM5 4)) x :=
    (hasFDerivAt_inv hx4).comp x (coordCLM5 4).hasFDerivAt
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) + ε * y.ofLp 0)
      (ε • coordCLM5 0) x := by
    have h0 := (hasFDerivAt_const (1 / 2 : ℝ) x).fun_add ((coordCLM5 0).hasFDerivAt.const_smul ε)
    simpa only [zero_add, Pi.smul_apply, smul_eq_mul, coordCLM5_apply] using h0
  have h3 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) ↦ (y.ofLp 4)⁻¹ * (1 / 2 + ε * y.ofLp 0) - 1)
      ((x.ofLp 4)⁻¹ • (ε • coordCLM5 0) +
        (1 / 2 + ε * x.ofLp 0) •
          ((ContinuousLinearMap.toSpanSingleton ℝ (-(x.ofLp 4 ^ 2)⁻¹)).comp (coordCLM5 4))) x :=
    (hinv.mul hlin).sub_const 1
  have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ -(1 / 2 + ε * y.ofLp 0))
      (-(ε • coordCLM5 0)) x := hlin.neg
  have hsum := (((((coordCLM5 2).hasFDerivAt (x := x)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 5))).add
    (((coordCLM5 3).hasFDerivAt (x := x)).smul_const
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))).add
    (h3.smul_const (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))).add
    (h4.smul_const (EuclideanSpace.single 4 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))
  have hfd := (hsum.congr_of_eventuallyEq hev).fderiv
  ext i j
  rw [spatialJacobian_apply, hfd]
  fin_cases i <;> fin_cases j <;>
    simp [x, coordCLM5_apply, hx0, ofLp_poweredDescentRefMean_four, div_eq_mul_inv]; ring

private lemma integrableOn_fbJacobian_refMean (ε : ℝ) :
    let ν₀ := mkFeedbackParam (1 / 2) (Real.pi / 2) (ε • EuclideanSpace.single 0 1) 0
    IntegrableOn
      (fun s ↦ spatialJacobian (poweredDescentFeedbackDrift 1 1 1) (poweredDescentRefMean s) ν₀)
      (Set.Icc 0 1) volume := by
  intro ν₀
  refine IntegrableOn.congr_fun (ContinuousOn.integrableOn_Icc ?_)
    (fun s hs ↦ (spatialJacobian_fb_ref_eq ε s hs).symm) measurableSet_Icc
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  all_goals
    first
    | exact continuousOn_const
    | exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ε) (Set.Icc 0 1)).div
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 1)).sub
          (continuousOn_id.div_const (2 : ℝ)))
        fun s hs ↦ ne_of_gt (by linarith [hs.2])
    | exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -(1 / 2 : ℝ)) (Set.Icc 0 1)).div
        (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 1)).sub
          (continuousOn_id.div_const (2 : ℝ))).pow 2)
        fun s hs ↦ pow_ne_zero 2 (ne_of_gt (by linarith [hs.2]))

/-- **Non-degenerate Problem 6 feasibility witness**: for `T = 1`, `q = 1`, `g₀ = 1`,
`uMin = 1 / 5`, `uMax = 4 / 5`, `p = 99 / 100`, `σy = 1`, `σz = 1`, `P₀ = 1` (`P₀ ≠ 0`), and
`tf = 1`, there exist a constant feedback parameter `ν` with nonzero radial gain `K_n ≠ 0` and
positive initial variance `feedbackVariance (P 0) (ν 0) > 0` and a covariance trajectory `P`
jointly satisfying `IsChanceConstrainedFeedbackFeasible`, `(P t).PosSemidef`, and `m 1 ∈ S`. -/
theorem exists_chanceConstrainedFeedbackFeasible_witness :
    ∃ (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ),
      IsChanceConstrainedFeedbackFeasible 1 1 1 (1 / 5) (4 / 5) (99 / 100) 1 1
        (poweredDescentRefMean 0) 1 1 ν poweredDescentRefMean P ∧
      P 0 = 1 ∧ P 0 ≠ 0 ∧ feedbackGainNorm (ν 0) ≠ 0 ∧ 0 < feedbackVariance (P 0) (ν 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosSemidef) := by
  let C_sing : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, ‖Matrix.single i j (1 : ℝ)‖
  let Q_G : Matrix (Fin 5) (Fin 5) ℝ :=
    poweredDescentDispersion (k := 10) 1 1 0 0 * (poweredDescentDispersion (k := 10) 1 1 0 0)ᵀ
  let M_P : ℝ := (1 + ‖Q_G‖) * Real.exp (2 * C_sing)
  let q₀ : ℝ := stdNormalQuantile (99 / 100)
  let ε : ℝ := min 1 ((3 / 10) / ((|q₀| + 1) * (Real.sqrt M_P + 1)))
  have hC_sing : 0 ≤ C_sing :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_P : 0 < M_P := mul_pos (by linarith [norm_nonneg Q_G]) (Real.exp_pos _)
  have hden : 0 < (|q₀| + 1) * (Real.sqrt M_P + 1) :=
    mul_pos (by linarith [abs_nonneg q₀]) (by linarith [Real.sqrt_nonneg M_P])
  have hε_pos : 0 < ε := lt_min one_pos (div_pos (by norm_num) hden)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_bound : ε * (|q₀| * Real.sqrt M_P) ≤ 3 / 10 := by
    have h1 : ε ≤ (3 / 10) / ((|q₀| + 1) * (Real.sqrt M_P + 1)) := min_le_right _ _
    have h2 : |q₀| * Real.sqrt M_P ≤ (|q₀| + 1) * (Real.sqrt M_P + 1) := by
      nlinarith [abs_nonneg q₀, Real.sqrt_nonneg M_P]
    calc ε * (|q₀| * Real.sqrt M_P)
        ≤ ((3 / 10) / ((|q₀| + 1) * (Real.sqrt M_P + 1))) * ((|q₀| + 1) * (Real.sqrt M_P + 1)) :=
          mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
            (div_nonneg (by norm_num) hden.le)
      _ = 3 / 10 := div_mul_cancel₀ _ hden.ne'
  let ν₀ : EuclideanSpace ℝ (Fin 10) :=
    mkFeedbackParam (1 / 2) (Real.pi / 2) (ε • EuclideanSpace.single 0 1) 0
  have hm_eq : ∀ s,
      poweredDescentFeedbackDrift 1 1 1 (poweredDescentRefMean s) ν₀ =
        poweredDescentDrift 1 1 1 (poweredDescentRefMean s) (poweredDescentRefControl s) := by
    intro s
    have h0 : (poweredDescentRefMean s).ofLp 0 = 0 := ofLp_poweredDescentRefMean_zero s
    have hamp : feedbackRadialAmp (poweredDescentRefMean s) ν₀ = 1 / 2 := by
      simp [ν₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
        Pi.single_apply, h0]
    have hang : feedbackAngleCmd (poweredDescentRefMean s) ν₀ = Real.pi / 2 := by simp [ν₀]
    have hlaw : feedbackLaw (poweredDescentRefMean s) ν₀ = poweredDescentRefControl s := by
      rw [feedbackLaw_def, hamp, hang, poweredDescentRefControl_apply]
      ext i; fin_cases i <;>
        simp [polarUnitVec_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [poweredDescentFeedbackDrift_def, hlaw]
  have hm_det : IsDetTrajectory (poweredDescentFeedbackDrift 1 1 1) (fun _ ↦ ν₀)
      1 (poweredDescentRefMean 0) poweredDescentRefMean := by
    have hm := isDetTrajectory_poweredDescentRefMean
    refine ⟨hm.1, hm.2.1.congr_fun (fun s _ ↦ (hm_eq s).symm) measurableSet_Icc,
      fun t ht ↦ ?_⟩
    rw [hm.2.2 t ht]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ (hm_eq s).symm
  let A (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
    spatialJacobian (poweredDescentFeedbackDrift 1 1 1) (poweredDescentRefMean s) ν₀
  have hJ : IntegrableOn A (Set.Icc 0 1) volume := integrableOn_fbJacobian_refMean ε
  have hG : IntegrableOn
      (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
        (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ)
      (Set.Icc 0 1) volume := by
    have heq : (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
          (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ) = fun _ ↦ Q_G := by
      funext s; rw [poweredDescentDispersion_const_ten]
    rw [heq]; exact continuousOn_const.integrableOn_Icc
  obtain ⟨P, hP⟩ := exists_cov_isStatLinTrajectory zero_le_one (1 : Matrix (Fin 5) (Fin 5) ℝ)
    hm_det hJ hG
  have hP0 : P 0 = 1 := by simpa using hP.cov_eq ⟨le_rfl, zero_le_one⟩
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ C_sing := by
    intro s hs
    refine l2_opNorm5_le_of_entry_le_one fun i j ↦ ?_
    rw [show A s = _ from spatialJacobian_fb_ref_eq ε s hs]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq,
        and_self, and_false, and_true, ↓reduceIte]
    all_goals first
      | (norm_num; done)
      | (rw [abs_of_pos (div_pos hε_pos (by linarith [hs.2]))];
          exact (div_le_one (by linarith [hs.2])).mpr (by linarith [hs.2]))
      | (rw [neg_div, abs_neg,
          abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos (by linarith [hs.2])))];
          exact (div_le_one (sq_pos_of_pos (by linarith [hs.2]))).mpr (by nlinarith [hs.2]))
      | (rw [abs_neg, abs_of_pos hε_pos]; exact hε_le_one)
  let Φ (t s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      (exists_isLinearMatrixPropagator hs.2 (hJ.mono_set (Set.Icc_subset_Icc_left hs.1))).choose t
    else 0
  have hΦ : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsLinearMatrixPropagator A s 1 (fun t ↦ Φ t s) := by
    intro s hs
    have hfun : (fun t ↦ Φ t s) =
        (exists_isLinearMatrixPropagator hs.2
          (hJ.mono_set (Set.Icc_subset_Icc_left hs.1))).choose :=
      funext fun t ↦ by dsimp only [Φ]; simp only [hs, ↓reduceDIte]
    rw [hfun]
    exact (exists_isLinearMatrixPropagator hs.2
      (hJ.mono_set (Set.Icc_subset_Icc_left hs.1))).choose_spec
  have hΦ_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc s 1, ‖Φ t s‖ ≤ Real.exp C_sing := by
    intro s hs t ht
    have hnorm := (hΦ s hs).norm_le_exp hs.2 (hJ.mono_set (Set.Icc_subset_Icc_left hs.1)) ht
    refine hnorm.trans (Real.exp_le_exp.mpr ?_)
    have hint_le : ∫ τ in s..t, ‖A τ‖ ≤ ∫ τ in s..t, C_sing := by
      refine intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hJ.mono_set (Set.Icc_subset_Icc hs.1 ht.2)).norm))
        intervalIntegrable_const fun τ hτ ↦ hA_bound τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    exact hint_le.trans (mul_le_of_le_one_left hC_sing (by linarith [hs.1, ht.2]))
  have hP_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖P t‖ ≤ M_P := by
    intro t ht
    rw [hP.cov_eq_propagator zero_le_one hJ hG hΦ ht]
    have h1 : ‖(1 : Matrix (Fin 5) (Fin 5) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
    have hΦ0 : ‖Φ t 0‖ ≤ Real.exp C_sing := hΦ_le 0 ⟨le_rfl, zero_le_one⟩ t ht
    have hΦ0T : ‖(Φ t 0)ᵀ‖ ≤ Real.exp C_sing := by
      simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.l2_opNorm_conjTranspose] using hΦ0
    have hterm1 : ‖Φ t 0 * (1 : Matrix (Fin 5) (Fin 5) ℝ) * (Φ t 0)ᵀ‖ ≤ Real.exp (2 * C_sing) := by
      calc ‖Φ t 0 * 1 * (Φ t 0)ᵀ‖
          ≤ ‖Φ t 0 * 1‖ * ‖(Φ t 0)ᵀ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Φ t 0‖ * ‖(1 : Matrix (Fin 5) (Fin 5) ℝ)‖) * ‖(Φ t 0)ᵀ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (Real.exp C_sing * 1) * Real.exp C_sing := by
            refine mul_le_mul (mul_le_mul hΦ0 h1 (norm_nonneg _) (Real.exp_pos _).le)
              hΦ0T (norm_nonneg _) (by positivity)
        _ = Real.exp (2 * C_sing) := by rw [mul_one, ← Real.exp_add, ← two_mul]
    have hterm2 : ‖∫ s in (0 : ℝ)..t,
        Φ t s * (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
          (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ) * (Φ t s)ᵀ‖ ≤
        Real.exp (2 * C_sing) * ‖Q_G‖ := by
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ‖Φ t s * Q_G * (Φ t s)ᵀ‖ ≤ Real.exp (2 * C_sing) * ‖Q_G‖ := fun s hs ↦ by
        have hΦs := hΦ_le s ⟨hs.1, hs.2.trans ht.2⟩ t ⟨hs.2, ht.2⟩
        have hΦsT : ‖(Φ t s)ᵀ‖ ≤ Real.exp C_sing := by
          simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.l2_opNorm_conjTranspose] using hΦs
        calc ‖Φ t s * Q_G * (Φ t s)ᵀ‖
            ≤ ‖Φ t s * Q_G‖ * ‖(Φ t s)ᵀ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Φ t s‖ * ‖Q_G‖) * ‖(Φ t s)ᵀ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (Real.exp C_sing * ‖Q_G‖) * Real.exp C_sing := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right hΦs (norm_nonneg _)) hΦsT
                (norm_nonneg _) (by positivity)
          _ = Real.exp (2 * C_sing) * ‖Q_G‖ := by
              rw [mul_right_comm, ← Real.exp_add, ← two_mul]
      have hint : ‖∫ s in (0 : ℝ)..t,
          Φ t s * (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀ *
            (poweredDescentDispersion 1 1 (poweredDescentRefMean s) ν₀)ᵀ) * (Φ t s)ᵀ‖ ≤
          ∫ _ in (0 : ℝ)..t, Real.exp (2 * C_sing) * ‖Q_G‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (ae_of_all _ fun s hs ↦ by
            rw [poweredDescentDispersion_const_ten]
            exact hbound s ⟨hs.1.le, hs.2⟩)
          intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
      exact hint.trans (mul_le_of_le_one_left (by positivity) ht.2)
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2 |>.trans_eq (by dsimp [M_P]; ring))
  have hP_psd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosSemidef := fun t ht ↦
    hP.posSemidef_cov zero_le_one Matrix.PosSemidef.one hJ hG ht
  have hν_adm : IsAdmissibleControl Set.univ 1 (fun _ : ℝ ↦ ν₀) :=
    ⟨zero_le_one, memLp_const _, .of_forall fun _ ↦ Set.mem_univ _⟩
  have hcs : SatisfiesFeedbackChanceStateConstraints (1 / 5) (4 / 5) (99 / 100) 1
      (fun _ ↦ ν₀) poweredDescentRefMean P := by
    rw [satisfiesFeedbackChanceStateConstraints_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    have hamp_t : feedbackRadialAmp (poweredDescentRefMean t) ν₀ = 1 / 2 := by
      simp [ν₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
        Pi.single_apply, ofLp_poweredDescentRefMean_zero]
    have hvar_t : feedbackVariance (P t) ν₀ = ε ^ 2 * P t 0 0 := by
      rw [feedbackVariance_def]
      simp [ν₀, dotProduct, Matrix.mulVec]; ring
    have hP00_le : P t 0 0 ≤ M_P :=
      (le_abs_self _).trans ((abs_apply_le_l2_opNorm5 (P t) 0 0).trans (hP_le t ht))
    have hsqrt_le : Real.sqrt (feedbackVariance (P t) ν₀) ≤ ε * Real.sqrt M_P := by
      rw [hvar_t, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP00_le) hε_pos.le
    have hprod_le : q₀ * Real.sqrt (feedbackVariance (P t) ν₀) ≤ 3 / 10 := by
      have hnn : 0 ≤ Real.sqrt (feedbackVariance (P t) ν₀) := Real.sqrt_nonneg _
      have h1 : q₀ * Real.sqrt (feedbackVariance (P t) ν₀) ≤
          |q₀| * Real.sqrt (feedbackVariance (P t) ν₀) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hnn
      have h2 : |q₀| * Real.sqrt (feedbackVariance (P t) ν₀) ≤ |q₀| * (ε * Real.sqrt M_P) :=
        mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _)
      exact h1.trans (h2.trans (by linarith [hε_bound]))
    rw [hamp_t]
    exact ⟨hP_psd t ht, by linarith, by linarith⟩
  have hKn_ne : feedbackGainNorm ν₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) h0
    simp [ν₀] at hc; linarith
  have hvar0 : 0 < feedbackVariance (P 0) ν₀ := by
    have hval : feedbackVariance (P 0) ν₀ = ε ^ 2 := by
      rw [hP0, feedbackVariance_def]
      simp [ν₀, dotProduct, Matrix.mulVec]; ring
    rw [hval]
    exact sq_pos_of_pos hε_pos
  refine ⟨fun _ ↦ ν₀, P, ?_, hP0, by rw [hP0]; exact one_ne_zero, hKn_ne, hvar0, hP_psd⟩
  rw [isChanceConstrainedFeedbackFeasible_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨Matrix.PosSemidef.one, hν_adm, hP, poweredDescentRefMean_one_mem_landingTargetSet, by simp⟩,
    fun t ht ↦ lt_of_lt_of_le (by norm_num) (poweredDescentRefMean_mass_ge ht), hcs⟩

end arxiv_2303_01288

end Papers
