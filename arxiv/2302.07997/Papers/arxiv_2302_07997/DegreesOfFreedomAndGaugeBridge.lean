module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.HamiltonJacobiEquations
public import Papers.arxiv_2302_07997.GaugeInvariance
public import Papers.arxiv_2302_07997.TimeSlice

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Pure-Gauge Hamilton-Jacobi Bridge, Action Discrepancies, and Degree-of-Freedom Counting

This module connects the Hamilton-Jacobi pure-gauge characteristic equations (`eq57`–`eq60`) on
constant-time spatial slices (`timeSlice`) with the 4D linearized Weyl-plus-diffeomorphism gauge
shift (`eq62`, `eq73`–`eq76`), establishes explicit Gaussian counterexamples documenting the `1/2`
factor discrepancy in `eq58` vs `eq62` and the overall numerical factors among `eq01`, `eq03`, and
`eq05`, and proves that linearized Weyl gravity possesses `6` physical degrees of freedom at every
nonzero spatial momentum `k ≠ 0` (together with the `18` vs `24` erratum in line 207).

## Main declarations

- `Papers.arxiv_2302_07997.extrinsicVar_hjMetricVariation`,
  `extrinsicVar_weylGaugeShift`, `hjPureGauge_eq_timeSlice_weylGaugeShift`: pure-gauge
  Hamilton-Jacobi matching for `h_{ij}`, `h_{0i}`, `h_{00}`, and `K_{ij}` (`eq57`–`eq60`,
  `eq73`–`eq76`).
- `Papers.arxiv_2302_07997.realGaussian4`, `lapsePerturbation`,
  `hjMetricVariation_zero_succ_ne_eq58`, `exists_hjMetricVariation_zero_succ_ne_eq58`,
  `linearizedWeylAction_lapsePerturbation`, `spatialLaplacian_realGaussian4_zero`,
  `linearizedWeylAction_ne_linearizedCurvatureAction_counterexample`: erratum counterexamples
  for `eq58` vs `eq62` and `eq01` / `eq03` / `eq05`.
- `Papers.arxiv_2302_07997.PhaseSpacePointwise`, `pointwiseSecondClassMap`,
  `DynamicalSpace`, `rankOneSym`, `symProd`, `fourierFirstClassMap`,
  `fourierAllConstraintsMap`, `fourierDynamicalConstraintMap`, `physicalDOF_full_phaseSpace`,
  `physicalDOF_dynamicalSpace`, `physicalDOF_eighteen_erratum`: exact constraint-rank and
  degree-of-freedom counting `DOF = 6` for all `k ≠ 0`.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
- `\label{eq57}`–`\label{eq60}`, `\label{eq73}`–`\label{eq76}`:
  `extrinsicVar_hjMetricVariation`, `extrinsicVar_weylGaugeShift`,
  `hjPureGauge_eq_timeSlice_weylGaugeShift`, `hjMetricVariation_zero_succ_ne_eq58`.
- `\label{eq01}`, `\label{eq05}`:
  `linearizedWeylAction_ne_linearizedCurvatureAction_counterexample`.
- Line 207 (`DOF = 6` vs `18` dynamical variables): `physicalDOF_full_phaseSpace`,
  `physicalDOF_dynamicalSpace`, `physicalDOF_eighteen_erratum`.

## Formalization Notes

- `\label{eq58}` writes `dh_{0i} = dξ^{(2)}_{0i}` with coefficient `1`, whereas `\label{eq62}`
  gives `δh_{0i} = (1/2) δξ^{(2)}_{0i}` (`hjMetricVariation_zero_succ_ne_eq58`).
- `\label{eq01}`, and `\label{eq05}` differ by factors of `1/2`
  (`linearizedWeylAction_ne_linearizedCurvatureAction_counterexample`).
- Line 207 states `(18 - 2 × 6) / 2 = 6`, conflating `24` dynamical variables `(K, h, Π, π)`
  with `18` (`physicalDOF_dynamicalSpace`, `physicalDOF_eighteen_erratum`).
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open InnerProductSpace MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Pure-Gauge Hamilton-Jacobi Bridge -/

/-- Extrinsic curvature-like variable `K_{ij}` evaluated on the 4D Hamilton-Jacobi metric
variation ansatz. -/
theorem extrinsicVar_hjMetricVariation (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
    (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) (i j : Fin 3) :
    extrinsicVar (hjMetricVariation ξ1 ξ2 ξ6 ξ8) i j =
      (if i = j then (1 / 2 : ℝ) • partial4 0 ξ6 else 0) -
        (1 / 4 : ℝ) •
          (partial4 i.succ (partial4 0 (ξ8 j) + ξ2 j) +
            partial4 j.succ (partial4 0 (ξ8 i) + ξ2 i)) := by
  rw [extrinsicVar_def, hjMetricVariation_entry_succ_succ, hjMetricVariation_entry_zero_succ,
    hjMetricVariation_entry_zero_succ]
  have hp0 :
      partial4 0
          ((if i = j then ξ6 else 0) -
            (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j))) =
        (if i = j then partial4 0 ξ6 else 0) -
          (1 / 2 : ℝ) •
            (partial4 j.succ (partial4 0 (ξ8 i)) + partial4 i.succ (partial4 0 (ξ8 j))) := by
    rw [partial4_sub, partial4_smul, partial4_add, partial4_comm 0 j.succ,
      partial4_comm 0 i.succ]
    by_cases hij : i = j <;> simp [hij]
  rw [hp0]
  ext x
  by_cases hij : i = j <;>
    simp only [hij, ite_true, ite_false, partial4_add, partial4_smul, sub_apply, add_apply,
      smul_apply, zero_apply, smul_eq_mul] <;>
    ring

/-- Extrinsic curvature-like variable `K_{ij}` evaluated on the Weyl-plus-diffeomorphism gauge
shift under the temporal gauge identification `∂^0 ξ_0 = -2 δξ`. -/
theorem extrinsicVar_weylGaugeShift (δξ : 𝓢(Spacetime, ℝ))
    (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) (hξ0 : partial4Up 0 (ξ 0) = -(2 : ℝ) • δξ)
    (i j : Fin 3) :
    extrinsicVar (weylGaugeShift δξ ξ) i j =
      (if i = j then (1 / 2 : ℝ) • partial4 0 δξ else 0) -
        (1 / 2 : ℝ) • partial4 i.succ (partial4 j.succ (ξ 0)) := by
  rw [← hjMetricVariation_eq_weylGaugeShift δξ ξ hξ0, extrinsicVar_hjMetricVariation]
  simp only [xi2Reparam_def, partial4_neg, neg_add_cancel_left]
  rw [partial4_comm j.succ i.succ]
  ext x
  by_cases hij : i = j <;>
    simp only [hij, ite_true, ite_false, sub_apply, add_apply, smul_apply, zero_apply,
      smul_eq_mul] <;>
    ring

/-- Pure-gauge (`dt = 0`) Hamilton-Jacobi fundamental differentials of `h_{ij}`, `h_{0i}`,
`h_{00}`, and `K_{ij}` match the constant-time spatial slices of the 4D Weyl-plus-diffeomorphism
gauge shift `weylGaugeShift` and its induced extrinsic variation `extrinsicVar`. -/
theorem hjPureGauge_eq_timeSlice_weylGaugeShift (z : PhaseSpace) (δξ : 𝓢(Spacetime, ℝ))
    (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) (hξ0 : partial4Up 0 (ξ 0) = -(2 : ℝ) • δξ) (t : ℝ)
    (φ : 𝓢(Space3, ℝ)) :
    let dξ0 : 𝓢(Space3, ℝ) := (1 / 2 : ℝ) • timeSlice t (partial4 0 δξ)
    let dξ1 : 𝓢(Space3, ℝ) := timeSlice t δξ
    let dξ2_hj : Fin 3 → 𝓢(Space3, ℝ) :=
      fun i ↦ (1 / 2 : ℝ) • timeSlice t (xi2Reparam (fun k ↦ ξ k.succ) (ξ 0) i)
    let dξ6 : 𝓢(Space3, ℝ) := timeSlice t δξ
    let dξ7 : 𝓢(Space3, ℝ) := -(1 / 2 : ℝ) • timeSlice t (ξ 0)
    let dξ8 : Fin 3 → 𝓢(Space3, ℝ) := fun i ↦ -timeSlice t (ξ i.succ)
    (∀ i j : Fin 3,
      fundamentalDiff (gradH i j φ) z 0 dξ0 dξ1 dξ2_hj dξ6 dξ7 dξ8 =
        l2Inner3 φ (timeSlice t ((weylGaugeShift δξ ξ).entry i.succ j.succ))) ∧
    (∀ i : Fin 3,
      fundamentalDiff (gradH0 i φ) z 0 dξ0 dξ1 dξ2_hj dξ6 dξ7 dξ8 =
        l2Inner3 φ (timeSlice t ((weylGaugeShift δξ ξ).entry 0 i.succ))) ∧
    (fundamentalDiff (gradH00 φ) z 0 dξ0 dξ1 dξ2_hj dξ6 dξ7 dξ8 =
      l2Inner3 φ (timeSlice t ((weylGaugeShift δξ ξ).entry 0 0))) ∧
    (∀ i j : Fin 3,
      fundamentalDiff (gradK i j φ) z 0 dξ0 dξ1 dξ2_hj dξ6 dξ7 dξ8 =
        l2Inner3 φ (timeSlice t (extrinsicVar (weylGaugeShift δξ ξ) i j))) := by
  dsimp only
  have hp0 : partial4 0 (ξ 0) = (2 : ℝ) • δξ := by
    have hneg : -partial4 0 (ξ 0) = -(2 : ℝ) • δξ := by
      rw [← hξ0, partial4Up_zero_eq]
    exact neg_inj.mp (by simpa [neg_smul] using hneg)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
  · rw [fundamentalDiff_pureGauge_h, weylGaugeShift_entry, minkowskiEta_succ_succ]
    simp only [timeSlice_add, timeSlice_smul, timeSlice_partial4_succ]
    by_cases hij : i = j <;>
      simp [hij, partial3_neg, l2Inner3_add_right, l2Inner3_smul_right,
        l2Inner3_neg_right] <;>
      ring
  · rw [fundamentalDiff_pureGauge_h0, weylGaugeShift_entry, minkowskiEta_zero_succ, zero_smul,
      zero_add, xi2Reparam_def, timeSlice_smul]
  · rw [fundamentalDiff_pureGauge_h00, weylGaugeShift_entry, minkowskiEta_zero_zero,
      neg_one_smul, hp0]
    have h00 : -δξ + (1 / 2 : ℝ) • ((2 : ℝ) • δξ + (2 : ℝ) • δξ) = δξ := by
      ext x
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      ring
    rw [h00]
  · rw [fundamentalDiff_pureGauge_K, extrinsicVar_weylGaugeShift δξ ξ hξ0, timeSlice_sub,
      timeSlice_smul, timeSlice_partial4_succ, timeSlice_partial4_succ, ← l2Inner3_add_right]
    have hk :
        (if i = j then (1 / 2 : ℝ) • timeSlice t (partial4 0 δξ) else 0) +
            partial3 i (partial3 j (-(1 / 2 : ℝ) • timeSlice t (ξ 0))) =
          timeSlice t (if i = j then (1 / 2 : ℝ) • partial4 0 δξ else 0) -
            (1 / 2 : ℝ) • partial3 i (partial3 j (timeSlice t (ξ 0))) := by
      ext x
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
    rw [hk]

/-! ### 2. Gaussian Counterexamples for Gauge and Action Discrepancies -/

private def gaussian4 : 𝓢(Spacetime, ℝ) :=
  (SchwartzMap.gaussian (V := Spacetime) (b := (1 : ℂ)) (by norm_num)).postcompCLM
    Complex.reCLM

/-- Standard 4D Gaussian Schwartz function `x ↦ exp (-‖x‖ ^ 2)`. -/
def realGaussian4 : 𝓢(Spacetime, ℝ) := gaussian4

@[simp]
theorem realGaussian4_apply (x : Spacetime) : realGaussian4 x = Real.exp (-‖x‖ ^ 2) := by
  simp only [realGaussian4, gaussian4, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    neg_mul, one_mul, Complex.reCLM_apply]
  have hof : -(‖x‖ ^ 2 : ℂ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hof, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem realGaussian4_ne_zero : realGaussian4 ≠ 0 := by
  intro h0
  have hval := congrFun (congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ ⇑f) h0) 0
  simp only [realGaussian4_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, Real.exp_zero, zero_apply] at hval
  norm_num at hval

/-- Counterexample showing `hjMetricVariation` carries factor `1/2` on `δh_{0j}` rather than
`1` whenever `ξ2 j ≠ 0`. -/
theorem hjMetricVariation_zero_succ_ne_eq58 (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
    (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) {j : Fin 3} (hj : ξ2 j ≠ 0) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry 0 j.succ ≠ ξ2 j := by
  rw [hjMetricVariation_entry_zero_succ]
  intro heq
  apply hj
  ext x
  have hx := congrFun (congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ ⇑f) heq) x
  simp only [smul_apply, smul_eq_mul] at hx
  simp only [zero_apply]
  linarith

/-- Explicit Gaussian witness demonstrating `(hjMetricVariation ...).entry 0 j.succ ≠ ξ2 j`. -/
theorem exists_hjMetricVariation_zero_succ_ne_eq58 :
    ∃ (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
      (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) (j : Fin 3),
      ξ2 j ≠ 0 ∧ (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry 0 j.succ ≠ ξ2 j :=
  ⟨0, fun _ ↦ realGaussian4, 0, 0, 0, realGaussian4_ne_zero,
    hjMetricVariation_zero_succ_ne_eq58 0 (fun _ ↦ realGaussian4) 0 0 realGaussian4_ne_zero⟩

/-- Pure-lapse 4D metric perturbation with `h_{00} = φ` and all other components zero. -/
def lapsePerturbation (φ : 𝓢(Spacetime, ℝ)) : MetricPerturbation where
  entry μ ν := if μ = 0 ∧ ν = 0 then φ else 0
  symm μ ν := by
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [hμ, hν]

lemma lapsePerturbation_def (φ : 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    (lapsePerturbation φ).entry μ ν = if μ = 0 ∧ ν = 0 then φ else 0 := by rfl

@[simp]
theorem lapsePerturbation_entry (φ : 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    (lapsePerturbation φ).entry μ ν = if μ = 0 ∧ ν = 0 then φ else 0 := by rfl

private lemma sum4_eq_zero_term {α : Type*} [AddCommMonoid α] (f : Fin 4 → α)
    (hf : ∀ μ : Fin 4, μ ≠ 0 → f μ = 0) : (∑ μ : Fin 4, f μ) = f 0 :=
  Finset.sum_eq_single 0 (fun μ _ hμ ↦ hf μ hμ) (fun h ↦ False.elim (h (Finset.mem_univ 0)))

/-- Exact evaluation of `linearizedWeylAction` on a pure-lapse perturbation `h_{00} = φ`. -/
theorem linearizedWeylAction_lapsePerturbation (φ : 𝓢(Spacetime, ℝ)) :
    linearizedWeylAction (lapsePerturbation φ) =
      (1 / 6 : ℝ) * l2Inner4 (spatialLaplacian φ) (spatialLaplacian φ) := by
  let h := lapsePerturbation φ
  have htr : h.trace = -φ := by
    rw [MetricPerturbation.trace_def, sum4_eq_zero_term _ fun μ hμ ↦ by simp [h, hμ]]
    simp [h]
  have hdiv4 : ∀ b : Fin 4, div4 h b = if b = 0 then -partial4 0 φ else 0 := by
    intro b
    rw [div4_def, sum4_eq_zero_term _ fun a ha ↦ by simp [h, ha]]
    by_cases hb : b = 0 <;> simp [h, hb, partial4Up_zero_eq]
  have hdivdiv4 : divdiv4 h = partial4 0 (partial4 0 φ) := by
    rw [divdiv4_def, sum4_eq_zero_term _ fun a ha ↦
      Finset.sum_eq_zero fun b _ ↦ by simp [h, ha]]
    rw [sum4_eq_zero_term _ fun b hb ↦ by simp [h, hb]]
    simp [h, partial4Up_zero_eq]
  have hbox : invBox h h = l2Inner4 (waveBox φ) (waveBox φ) := by
    rw [invBox_def, sum4_eq_zero_term _ fun b hb ↦
      Finset.sum_eq_zero fun g _ ↦ by simp [h, hb]]
    rw [sum4_eq_zero_term _ fun g hg ↦ by simp [h, hg]]
    simp [h, l2Inner4_waveBox_right]
  have hdivbox : invDivBox h h = -l2Inner4 (waveBox φ) (partial4 0 (partial4 0 φ)) := by
    rw [invDivBox_def, sum4_eq_zero_term _ fun b hb ↦
      Finset.sum_eq_zero fun s _ ↦ by simp [h, hb]]
    rw [sum4_eq_zero_term _ fun s hs ↦ by simp [h, hs]]
    simp [h, hdiv4, partial4Up_zero_eq, l2Inner4_waveBox_right]
  have hdivdiv :
      invDivDiv h h = l2Inner4 (partial4 0 (partial4 0 φ)) (partial4 0 (partial4 0 φ)) := by
    rw [invDivDiv_def, hdivdiv4]
  have htrbox : invTrBox h h = l2Inner4 (waveBox φ) (waveBox φ) := by
    simp only [invTrBox_def, htr, waveBox_neg, l2Inner4_neg_left, l2Inner4_neg_right, neg_neg,
      l2Inner4_waveBox_right]
  have htrdiv :
      l2Inner4 (divdiv4 h) (waveBox h.trace) =
        -l2Inner4 (waveBox φ) (partial4 0 (partial4 0 φ)) := by
    rw [hdivdiv4, htr, waveBox_neg, l2Inner4_neg_right, l2Inner4_comm]
  have hquad :
      linearizedWeylAction h =
        (1 / 6 : ℝ) *
          l2Inner4 (waveBox φ + partial4 0 (partial4 0 φ))
            (waveBox φ + partial4 0 (partial4 0 φ)) := by
    rw [linearizedWeylAction_eq_half_linearizedCurvatureAction, linearizedCurvatureAction_eq_invs,
      hbox, hdivbox, hdivdiv, htrbox, htrdiv, l2Inner4_add_left, l2Inner4_add_right,
      l2Inner4_add_right, l2Inner4_comm (partial4 0 (partial4 0 φ)) (waveBox φ)]
    ring
  have hlap : waveBox φ + partial4 0 (partial4 0 φ) = spatialLaplacian φ := by
    rw [waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian, neg_add_cancel_comm]
  rwa [hlap] at hquad

private lemma partial4_hasDerivAt_line (f : 𝓢(Spacetime, ℝ)) (μ : Fin 4) (x : Spacetime) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • spacetimeBasis μ)) (partial4 μ f x) 0 := by
  have hline : partial4 μ f x = fderiv ℝ (f : Spacetime → ℝ) x (spacetimeBasis μ) := by
    rw [partial4_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) x) (x + (0 : ℝ) • spacetimeBasis μ) := by
    rw [zero_smul, add_zero]
    exact (f.differentiableAt (x := x)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ x + t • spacetimeBasis μ) (spacetimeBasis μ) 0 := by
    have hg0 :
        HasDerivAt (fun t : ℝ ↦ x + t • spacetimeBasis μ) ((1 : ℝ) • spacetimeBasis μ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (spacetimeBasis μ)).const_add x
    rwa [one_smul] at hg0
  rw [hline]
  simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hg

private lemma spacetime_norm_sq_smul_basis (μ : Fin 4) (s : ℝ) :
    ‖s • spacetimeBasis μ‖ ^ 2 = s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul, spacetimeBasis_apply]
  fin_cases μ <;> simp

private lemma partial4_realGaussian4_on_axis (μ : Fin 4) (s : ℝ) :
    partial4 μ realGaussian4 (s • spacetimeBasis μ) = -2 * s * Real.exp (-s ^ 2) := by
  have hd1 := partial4_hasDerivAt_line realGaussian4 μ (s • spacetimeBasis μ)
  have hfun : (fun t : ℝ ↦ realGaussian4 (s • spacetimeBasis μ + t • spacetimeBasis μ)) =
      fun t : ℝ ↦ Real.exp (-(s + t) ^ 2) := by
    ext t
    rw [← add_smul, realGaussian4_apply, spacetime_norm_sq_smul_basis]
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(s + t) ^ 2))
      (-2 * s * Real.exp (-s ^ 2)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ s + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have harg : HasDerivAt (fun t : ℝ ↦ -(s + t) ^ 2) (-2 * s) 0 := by
      convert (hlin.pow 2).neg using 1
      ring
    convert harg.exp using 1
    simp only [add_zero]
    ring
  rw [hfun] at hd1
  exact hd1.unique hd2

private lemma second_partial4_realGaussian4_zero (μ : Fin 4) :
    partial4 μ (partial4 μ realGaussian4) 0 = -2 := by
  have hd1 := partial4_hasDerivAt_line (partial4 μ realGaussian4) μ 0
  have hfun : (fun s : ℝ ↦ partial4 μ realGaussian4 (0 + s • spacetimeBasis μ)) =
      fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2) := by
    ext s
    rw [zero_add, partial4_realGaussian4_on_axis]
  have hd2 : HasDerivAt (fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2)) (-2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) 0 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
        norm_num
      simpa using harg.exp
    convert hlin.mul hexp using 1
    norm_num
  rw [hfun] at hd1
  exact hd1.unique hd2

/-- Spatial Laplacian of the 4D standard Gaussian at the origin equals `-6`. -/
theorem spatialLaplacian_realGaussian4_zero :
    spatialLaplacian realGaussian4 0 = -6 := by
  simp only [spatialLaplacian_apply, second_partial4_realGaussian4_zero]
  norm_num

private lemma l2Inner4_self_eq_zero_iff (f : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [l2Inner4_def] at h
    have hnonneg : (0 : Spacetime → ℝ) ≤ᵐ[volume] fun x ↦ f x * f x :=
      Filter.Eventually.of_forall fun x ↦ mul_self_nonneg (f x)
    have hint : Integrable (fun x : Spacetime ↦ f x * f x) := by
      have hfun : (fun x : Spacetime ↦ f x * f x) = ⇑(schwartzMul f f) := by
        ext x; simp
      rw [hfun]
      exact (schwartzMul f f).integrable
    have hae : (fun x : Spacetime ↦ f x * f x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h
    have hpt : (fun x : Spacetime ↦ f x * f x) = 0 :=
      ((f.continuous.mul f.continuous).ae_eq_iff_eq volume continuous_zero).mp hae
    ext x
    exact mul_self_eq_zero.mp (congrFun hpt x)
  · rintro rfl; simp

/-- Concrete nonzero weak-field metric perturbation `h = lapsePerturbation ((1/2) • realGaussian4)`
with nondegenerate `η + h` separating the quadratic curvature action, linearized Weyl action,
and first-order 3+1 action. -/
theorem linearizedWeylAction_ne_linearizedCurvatureAction_counterexample :
    ∃ h : MetricPerturbation,
      h ≠ 0 ∧
      (∀ x : Spacetime, (perturbedBilin4 h x).Nondegenerate) ∧
      linearizedWeylAction h ≠ 0 ∧
      linearizedWeylAction h ≠ linearizedCurvatureAction h ∧
      firstOrderAction4 h (extrinsicVar h) 0 ≠ linearizedWeylAction h ∧
      firstOrderAction4 h (extrinsicVar h) 0 ≠ linearizedCurvatureAction h := by
  let φ : 𝓢(Spacetime, ℝ) := (1 / 2 : ℝ) • realGaussian4
  let h := lapsePerturbation φ
  have hh_ne : h ≠ 0 := by
    intro h0
    have h00 : h.entry 0 0 = 0 := by rw [h0, zero_entry]
    simp only [h, lapsePerturbation_entry, and_self, ↓reduceIte] at h00
    have hz := congrFun (congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ ⇑f) h00) 0
    simp [φ, realGaussian4_apply] at hz
  have hnondeg : ∀ x : Spacetime, (perturbedBilin4 h x).Nondegenerate := by
    intro x
    refine perturbedBilin4_nondegenerate_of_bound h x fun μ ↦ ?_
    have hexp : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    fin_cases μ <;> simp [h, φ, Fin.sum_univ_four, lapsePerturbation_entry, realGaussian4_apply]
    linarith
  have hlap_ne : spatialLaplacian φ ≠ 0 := by
    intro h0
    have hz := congrFun (congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ ⇑f) h0) 0
    have hlin : spatialLaplacian φ = (1 / 2 : ℝ) • spatialLaplacian realGaussian4 := by simp [φ]
    rw [hlin, smul_apply, smul_eq_mul, spatialLaplacian_realGaussian4_zero, zero_apply] at hz
    norm_num at hz
  have hl2_ne : l2Inner4 (spatialLaplacian φ) (spatialLaplacian φ) ≠ 0 :=
    mt (l2Inner4_self_eq_zero_iff _).mp hlap_ne
  have hweyl_ne : linearizedWeylAction h ≠ 0 := by
    rw [linearizedWeylAction_lapsePerturbation]
    exact mul_ne_zero (by norm_num) hl2_ne
  have hcurv := linearizedWeylAction_eq_half_linearizedCurvatureAction h
  have hfirst_weyl := firstOrderAction4_onShell_eq_half_linearizedWeylAction h 0
  have hfirst_curv := firstOrderAction4_onShell_eq_quarter_linearizedCurvatureAction h 0
  refine ⟨h, hh_ne, hnondeg, hweyl_ne, ?_, ?_, ?_⟩
  · intro heq; apply hweyl_ne; linarith
  · intro heq; apply hweyl_ne; linarith
  · intro heq; apply hweyl_ne; linarith

/-! ### 3. Pointwise Constraint Ranks and Physical Degrees of Freedom (`DOF = 6`) -/

/-- Pointwise canonical phase space `VelConfig × VelConfig` of dimension `44`. -/
public abbrev PhaseSpacePointwise := VelConfig × VelConfig

/-- Dimension of the pointwise canonical phase space is `44`. -/
theorem finrank_phaseSpacePointwise : Module.finrank ℝ PhaseSpacePointwise = 44 := by
  rw [Module.finrank_prod, finrank_velConfig]

/-- Pointwise linear map extracting the `12` second-class constraints
`(-2 π^{ab} + λ^{ab}, Υ_{ab})` on `PhaseSpacePointwise`. -/
def pointwiseSecondClassMap : PhaseSpacePointwise →ₗ[ℝ] (SymTensor3 × SymTensor3) where
  toFun z := ((-2 : ℝ) • z.2.h + z.1.lam, z.2.lam)
  map_add' z₁ z₂ := by
    refine Prod.ext (by ext i j; simp; ring) (by simp)
  map_smul' c z := by
    refine Prod.ext (by ext i j; simp; ring) (by simp)

lemma pointwiseSecondClassMap_def (z : PhaseSpacePointwise) :
    pointwiseSecondClassMap z = ((-2 : ℝ) • z.2.h + z.1.lam, z.2.lam) := by rfl

@[simp]
theorem pointwiseSecondClassMap_apply (z : PhaseSpacePointwise) :
    pointwiseSecondClassMap z = ((-2 : ℝ) • z.2.h + z.1.lam, z.2.lam) := by rfl

/-- The pointwise second-class constraint map is surjective onto `SymTensor3 × SymTensor3`. -/
theorem range_pointwiseSecondClassMap : LinearMap.range pointwiseSecondClassMap = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨A, B⟩
  refine ⟨(⟨0, 0, 0, 0, A⟩, ⟨0, 0, 0, 0, B⟩), ?_⟩
  simp

/-- Rank of the pointwise second-class constraint map is `12`. -/
theorem finrank_range_pointwiseSecondClassMap :
    Module.finrank ℝ (LinearMap.range pointwiseSecondClassMap) = 12 := by
  rw [range_pointwiseSecondClassMap, finrank_top, Module.finrank_prod, finrank_symTensor3]

/-- Nullity of the pointwise second-class constraint map is `32 = 44 - 12`. -/
theorem finrank_ker_pointwiseSecondClassMap :
    Module.finrank ℝ (LinearMap.ker pointwiseSecondClassMap) = 32 := by
  have hr := LinearMap.finrank_range_add_finrank_ker pointwiseSecondClassMap
  rw [finrank_range_pointwiseSecondClassMap, finrank_phaseSpacePointwise] at hr
  omega

/-- Pointwise dynamical phase space `(K_{ab}, h_{ab}, Π^{ab}, π^{ab})` of dimension `24`. -/
public abbrev DynamicalSpace := SymTensor3 × SymTensor3 × SymTensor3 × SymTensor3

/-- Dimension of the pointwise dynamical phase space is `24`. -/
theorem finrank_dynamicalSpace : Module.finrank ℝ DynamicalSpace = 24 := by
  simp only [Module.finrank_prod, finrank_symTensor3]

/-- Symmetric rank-one tensor `(u ⊗ u)_{ij} = u_i u_j` in `SymTensor3`. -/
def rankOneSym (u : Space3) : SymTensor3 where
  entry i j := u i * u j
  symm i j := mul_comm (u i) (u j)

lemma rankOneSym_def (u : Space3) :
    rankOneSym u = ⟨fun i j ↦ u i * u j, fun i j ↦ mul_comm (u i) (u j)⟩ := by rfl

@[simp]
theorem rankOneSym_entry (u : Space3) (i j : Fin 3) :
    (rankOneSym u).entry i j = u i * u j := by rfl

/-- Symmetrized outer product `(u ⊙ v)_{ij} = (1 / 2)(u_i v_j + u_j v_i)` in `SymTensor3`. -/
def symProd (u v : Space3) : SymTensor3 where
  entry i j := (1 / 2 : ℝ) * (u i * v j + u j * v i)
  symm i j := by ring

lemma symProd_def (u v : Space3) :
    symProd u v =
      ⟨fun i j ↦ (1 / 2 : ℝ) * (u i * v j + u j * v i), fun i j ↦ by ring⟩ := by rfl

@[simp]
theorem symProd_entry (u v : Space3) (i j : Fin 3) :
    (symProd u v).entry i j = (1 / 2 : ℝ) * (u i * v j + u j * v i) := by rfl

private lemma space3_inner_eq_sum (u v : Space3) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 3, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma space3_norm_sq_eq_sum (u : Space3) :
    ‖u‖ ^ 2 = ∑ i : Fin 3, u i * u i := by
  rw [← real_inner_self_eq_norm_sq, space3_inner_eq_sum]

/-- Trace of the rank-one symmetric tensor `u ⊗ u` equals `‖u‖ ^ 2`. -/
@[simp]
theorem trace_rankOneSym (u : Space3) : (rankOneSym u).trace = ‖u‖ ^ 2 := by
  rw [SymTensor3.trace_apply, space3_norm_sq_eq_sum]
  rfl

/-- Trace of the symmetrized product `u ⊙ v` equals `⟪u, v⟫_ℝ`. -/
@[simp]
theorem trace_symProd (u v : Space3) : (symProd u v).trace = ⟪u, v⟫_ℝ := by
  rw [SymTensor3.trace_apply, space3_inner_eq_sum]
  simp only [symProd_entry, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Double contraction `∑ i j, k_i k_j δ_{ij}` equals `‖k‖ ^ 2`. -/
theorem doubleContract_id (k : Space3) :
    (∑ i : Fin 3, ∑ j : Fin 3, k i * k j * SymTensor3.id.entry i j) = ‖k‖ ^ 2 := by
  rw [space3_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [SymTensor3.id_entry]

/-- Double contraction `∑ i j, k_i k_j (u ⊗ u)_{ij}` equals `⟪k, u⟫_ℝ ^ 2`. -/
theorem doubleContract_rankOneSym (k u : Space3) :
    (∑ i : Fin 3, ∑ j : Fin 3, k i * k j * (rankOneSym u).entry i j) = ⟪k, u⟫_ℝ ^ 2 := by
  rw [space3_inner_eq_sum, sq, Finset.sum_mul]
  simp only [Finset.mul_sum, rankOneSym_entry]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vector contraction `k · (u ⊗ u)` equals `⟪k, u⟫_ℝ • u`. -/
theorem contract_rankOneSym (k u : Space3) :
    (WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * (rankOneSym u).entry i j) =
      ⟪k, u⟫_ℝ • u := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, rankOneSym_entry, space3_inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vector contraction `k · (u ⊙ v)` equals `(1 / 2) • (⟪k, u⟫_ℝ • v + ⟪k, v⟫_ℝ • u)`. -/
theorem contract_symTensor3 (k u v : Space3) :
    (WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * (symProd u v).entry i j) =
      (1 / 2 : ℝ) • (⟪k, u⟫_ℝ • v + ⟪k, v⟫_ℝ • u) := by
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, symProd_entry, space3_inner_eq_sum]
  have hsum : (∑ j : Fin 3, k j * ((1 / 2 : ℝ) * (u i * v j + u j * v i))) =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, k j * u j) * v i + (∑ j : Fin 3, k j * v j) * u i) := by
    simp_rw [show ∀ j : Fin 3, k j * ((1 / 2 : ℝ) * (u i * v j + u j * v i)) =
        (1 / 2 : ℝ) * ((k j * u j) * v i + (k j * v j) * u i) from fun j ↦ by ring]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [hsum]

private def symDoubleContractLM (k : Space3) : SymTensor3 →ₗ[ℝ] ℝ where
  toFun A := ∑ i : Fin 3, ∑ j : Fin 3, k i * k j * A.entry i j
  map_add' A B := by
    simp only [SymTensor3.add_entry, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [SymTensor3.smul_entry, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def symContractVecLM (k : Space3) : SymTensor3 →ₗ[ℝ] Space3 where
  toFun A := WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * A.entry i j
  map_add' A B := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i
    simp only [SymTensor3.smul_entry, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_unit_orthogonal_space3 (k : Space3) (hk : k ≠ 0) :
    ∃ u : Space3, ‖u‖ = 1 ∧ ⟪k, u⟫_ℝ = 0 := by
  have hspan : Module.finrank ℝ (ℝ ∙ k) = 1 := finrank_span_singleton hk
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ k)
  have h3 : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  have hne : (ℝ ∙ k)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth
    omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hku₀ : ⟪k, u₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hu₀_mem
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  refine ⟨‖u₀‖⁻¹ • u₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · rw [real_inner_smul_right, hku₀, mul_zero]

private lemma exists_symTensor3_trace_doubleContract (k : Space3) (hk : k ≠ 0) (a b : ℝ) :
    ∃ Pk : SymTensor3,
      Pk.trace = a ∧ symDoubleContractLM k Pk = b := by
  have hn2 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  let s : ℝ := (‖k‖ ^ 2 * a - b) / (2 * ‖k‖ ^ 2)
  let t : ℝ := (3 * b - ‖k‖ ^ 2 * a) / (2 * (‖k‖ ^ 2) ^ 2)
  refine ⟨s • SymTensor3.id + t • rankOneSym k, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, SymTensor3.trace_id, trace_rankOneSym]
    simp only [smul_eq_mul, s, t]
    field_simp
    ring
  · rw [map_add, map_smul, map_smul]
    change s * (∑ i : Fin 3, ∑ j : Fin 3, k i * k j * SymTensor3.id.entry i j) +
        t * (∑ i : Fin 3, ∑ j : Fin 3, k i * k j * (rankOneSym k).entry i j) = b
    rw [doubleContract_id, doubleContract_rankOneSym, real_inner_self_eq_norm_sq]
    dsimp only [s, t]
    field_simp
    ring

private lemma exists_symTensor3_trace_contractVec (k : Space3) (hk : k ≠ 0) (c : ℝ)
    (v : Space3) :
    ∃ Ph : SymTensor3, Ph.trace = c ∧ symContractVecLM k Ph = v := by
  obtain ⟨u, hu_norm, hku⟩ := exists_unit_orthogonal_space3 k hk
  have hn2 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  let α : ℝ := ⟪k, v⟫_ℝ / ‖k‖ ^ 2
  let w : Space3 := (1 / ‖k‖ ^ 2) • (v - α • k)
  have hkw : ⟪k, w⟫_ℝ = 0 := by
    dsimp only [w, α]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine ⟨(c - α) • rankOneSym u + (α / ‖k‖ ^ 2) • rankOneSym k + (2 : ℝ) • symProd k w,
    ?_, ?_⟩
  · rw [map_add, map_add, map_smul, map_smul, map_smul, trace_rankOneSym, trace_rankOneSym,
      trace_symProd, hu_norm, hkw]
    simp only [one_pow, smul_eq_mul, mul_one, mul_zero, add_zero]
    dsimp only [α]
    field_simp
    ring
  · rw [map_add, map_add, map_smul, map_smul, map_smul]
    change (c - α) • (WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, k j * (rankOneSym u).entry i j) +
        (α / ‖k‖ ^ 2) • (WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, k j * (rankOneSym k).entry i j) +
        (2 : ℝ) • (WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, k j * (symProd k w).entry i j) = v
    rw [contract_rankOneSym, contract_rankOneSym, contract_symTensor3, hku, zero_smul,
      smul_zero, zero_add, real_inner_self_eq_norm_sq, hkw, zero_smul, add_zero]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, w]
    field_simp
    ring

/-- Fourier-space first-class constraint map at spatial momentum `k : Space3`, extracting the `10`
components `(Ω_{(0)}, Ω_{(1)}, Ω_{(2)}^{0i}, Ω_{(6)}, Ω_{(7)}, Ω_{(8)}^{0i})`. -/
def fourierFirstClassMap (k : Space3) :
    PhaseSpacePointwise →ₗ[ℝ] (ℝ × ℝ × Space3 × ℝ × ℝ × Space3) where
  toFun z :=
    (z.2.k.trace, z.2.h00, z.2.h0, z.2.h.trace, symDoubleContractLM k z.2.k,
      symContractVecLM k z.2.h)
  map_add' z₁ z₂ := by
    simp only [Prod.snd_add, VelConfig.add_k, VelConfig.add_h00, VelConfig.add_h0,
      VelConfig.add_h, map_add, Prod.mk_add_mk]
  map_smul' c z := by
    simp only [Prod.smul_snd, VelConfig.smul_k, VelConfig.smul_h00, VelConfig.smul_h0,
      VelConfig.smul_h, map_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]

lemma fourierFirstClassMap_def (k : Space3) (z : PhaseSpacePointwise) :
    fourierFirstClassMap k z =
      (z.2.k.trace, z.2.h00, z.2.h0, z.2.h.trace,
        ∑ i : Fin 3, ∑ j : Fin 3, k i * k j * z.2.k.entry i j,
        WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * z.2.h.entry i j) := by rfl

@[simp]
theorem fourierFirstClassMap_apply (k : Space3) (z : PhaseSpacePointwise) :
    fourierFirstClassMap k z =
      (z.2.k.trace, z.2.h00, z.2.h0, z.2.h.trace,
        ∑ i : Fin 3, ∑ j : Fin 3, k i * k j * z.2.k.entry i j,
        WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * z.2.h.entry i j) := by rfl

/-- For every nonzero spatial momentum `k ≠ 0`, `fourierFirstClassMap k` is surjective. -/
theorem range_fourierFirstClassMap (k : Space3) (hk : k ≠ 0) :
    LinearMap.range (fourierFirstClassMap k) = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨a, h00, h0, c, b, v⟩
  obtain ⟨Pk, hPk1, hPk2⟩ := exists_symTensor3_trace_doubleContract k hk a b
  obtain ⟨Ph, hPh1, hPh2⟩ := exists_symTensor3_trace_contractVec k hk c v
  refine ⟨(0, ⟨Pk, Ph, h0, h00, 0⟩), ?_⟩
  change (Pk.trace, h00, h0, Ph.trace, symDoubleContractLM k Pk, symContractVecLM k Ph) = _
  rw [hPk1, hPk2, hPh1, hPh2]

/-- Rank of `fourierFirstClassMap k` equals `10` for all nonzero momenta `k ≠ 0`. -/
theorem finrank_range_fourierFirstClassMap (k : Space3) (hk : k ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fourierFirstClassMap k)) = 10 := by
  rw [range_fourierFirstClassMap k hk, finrank_top]
  simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- Combined Fourier-space constraint map extracting all `10` first-class and `12` second-class
constraints on `PhaseSpacePointwise`. -/
def fourierAllConstraintsMap (k : Space3) :
    PhaseSpacePointwise →ₗ[ℝ]
      ((ℝ × ℝ × Space3 × ℝ × ℝ × Space3) × (SymTensor3 × SymTensor3)) :=
  (fourierFirstClassMap k).prod pointwiseSecondClassMap

lemma fourierAllConstraintsMap_def (k : Space3) (z : PhaseSpacePointwise) :
    fourierAllConstraintsMap k z = (fourierFirstClassMap k z, pointwiseSecondClassMap z) := by
  rfl

@[simp]
theorem fourierAllConstraintsMap_apply (k : Space3) (z : PhaseSpacePointwise) :
    fourierAllConstraintsMap k z = (fourierFirstClassMap k z, pointwiseSecondClassMap z) := by
  rfl

/-- For every nonzero spatial momentum `k ≠ 0`, `fourierAllConstraintsMap k` is surjective onto
the `22`-dimensional constraint codomain. -/
theorem range_fourierAllConstraintsMap (k : Space3) (hk : k ≠ 0) :
    LinearMap.range (fourierAllConstraintsMap k) = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨⟨a, h00, h0, c, b, v⟩, ⟨A, B⟩⟩
  obtain ⟨Pk, hPk1, hPk2⟩ := exists_symTensor3_trace_doubleContract k hk a b
  obtain ⟨Ph, hPh1, hPh2⟩ := exists_symTensor3_trace_contractVec k hk c v
  refine ⟨(⟨0, 0, 0, 0, A + (2 : ℝ) • Ph⟩, ⟨Pk, Ph, h0, h00, B⟩), ?_⟩
  rw [fourierAllConstraintsMap_apply]
  refine Prod.ext ?_ ?_
  · change (Pk.trace, h00, h0, Ph.trace, symDoubleContractLM k Pk, symContractVecLM k Ph) = _
    rw [hPk1, hPk2, hPh1, hPh2]
  · simp only [pointwiseSecondClassMap_apply]
    refine Prod.ext ?_ rfl
    ext i j
    simp

/-- Rank of the combined `10 + 12 = 22` constraint map equals `22` for all `k ≠ 0`. -/
theorem finrank_range_fourierAllConstraintsMap (k : Space3) (hk : k ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fourierAllConstraintsMap k)) = 22 := by
  rw [range_fourierAllConstraintsMap k hk, finrank_top, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, finrank_symTensor3]

/-- Fourier-space constraint map on the `24`-dimensional dynamical phase space
`(K_{ab}, h_{ab}, Π^{ab}, π^{ab})`, extracting the `6` dynamical first-class constraints
`(tr Π, k_i k_j Π^{ij}, tr π, k_j π^{ij})`. -/
def fourierDynamicalConstraintMap (k : Space3) :
    DynamicalSpace →ₗ[ℝ] (ℝ × ℝ × ℝ × Space3) where
  toFun z := (z.2.2.1.trace, symDoubleContractLM k z.2.2.1, z.2.2.2.trace,
    symContractVecLM k z.2.2.2)
  map_add' z₁ z₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' c z := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply,
      Prod.smul_mk]

lemma fourierDynamicalConstraintMap_def (k : Space3) (z : DynamicalSpace) :
    fourierDynamicalConstraintMap k z =
      (z.2.2.1.trace, ∑ i : Fin 3, ∑ j : Fin 3, k i * k j * z.2.2.1.entry i j,
        z.2.2.2.trace, WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * z.2.2.2.entry i j) := by
  rfl

@[simp]
theorem fourierDynamicalConstraintMap_apply (k : Space3) (z : DynamicalSpace) :
    fourierDynamicalConstraintMap k z =
      (z.2.2.1.trace, ∑ i : Fin 3, ∑ j : Fin 3, k i * k j * z.2.2.1.entry i j,
        z.2.2.2.trace, WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, k j * z.2.2.2.entry i j) := by
  rfl

/-- For every nonzero spatial momentum `k ≠ 0`, `fourierDynamicalConstraintMap k` is surjective
onto `ℝ × ℝ × ℝ × Space3`. -/
theorem range_fourierDynamicalConstraintMap (k : Space3) (hk : k ≠ 0) :
    LinearMap.range (fourierDynamicalConstraintMap k) = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨a, b, c, v⟩
  obtain ⟨Pk, hPk1, hPk2⟩ := exists_symTensor3_trace_doubleContract k hk a b
  obtain ⟨Ph, hPh1, hPh2⟩ := exists_symTensor3_trace_contractVec k hk c v
  refine ⟨(0, 0, Pk, Ph), ?_⟩
  change (Pk.trace, symDoubleContractLM k Pk, Ph.trace, symContractVecLM k Ph) = _
  rw [hPk1, hPk2, hPh1, hPh2]

/-- Rank of `fourierDynamicalConstraintMap k` equals `6` for all nonzero momenta `k ≠ 0`. -/
theorem finrank_range_fourierDynamicalConstraintMap (k : Space3) (hk : k ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fourierDynamicalConstraintMap k)) = 6 := by
  rw [range_fourierDynamicalConstraintMap k hk, finrank_top]
  simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- Exact Dirac physical degree-of-freedom count on the full `44`-dimensional phase space:
`44 - 2 * 10 - 12 = 12 = 2 * 6`, giving `6` physical degrees of freedom at every `k ≠ 0`. -/
theorem physicalDOF_full_phaseSpace (k : Space3) (hk : k ≠ 0) :
    (Module.finrank ℝ PhaseSpacePointwise -
        2 * Module.finrank ℝ (LinearMap.range (fourierFirstClassMap k)) -
        Module.finrank ℝ (LinearMap.range pointwiseSecondClassMap)) / 2 = 6 ∧
      Module.finrank ℝ PhaseSpacePointwise -
          2 * Module.finrank ℝ (LinearMap.range (fourierFirstClassMap k)) -
          Module.finrank ℝ (LinearMap.range pointwiseSecondClassMap) = 2 * 6 := by
  rw [finrank_phaseSpacePointwise, finrank_range_fourierFirstClassMap k hk,
    finrank_range_pointwiseSecondClassMap]
  decide

/-- Exact Dirac physical degree-of-freedom count on the `24`-dimensional reduced dynamical space
`(K_{ab}, h_{ab}, Π^{ab}, π^{ab})`: `(24 - 2 * 6) / 2 = 6` at every `k ≠ 0`. -/
theorem physicalDOF_dynamicalSpace (k : Space3) (hk : k ≠ 0) :
    Module.finrank ℝ DynamicalSpace = 24 ∧
      (Module.finrank ℝ DynamicalSpace -
        2 * Module.finrank ℝ (LinearMap.range (fourierDynamicalConstraintMap k))) / 2 = 6 := by
  rw [finrank_dynamicalSpace, finrank_range_fourierDynamicalConstraintMap k hk]
  decide

/-- Arithmetic check confirming that replacing `24` by `18` dynamical variables yields
`(18 - 12) / 2 = 3 ≠ 6`. -/
theorem physicalDOF_eighteen_erratum : (18 - 2 * 6) / 2 = 3 ∧ (18 - 2 * 6) / 2 ≠ 6 := by
  decide

end

end Papers.arxiv_2302_07997

end
