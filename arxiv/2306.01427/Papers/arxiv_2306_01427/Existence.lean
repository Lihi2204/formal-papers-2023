module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2306_01427.Model

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2306_01427.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence of Optimal Multi-Drug Therapy Controls for Type-I Lepra Reaction

Existence of optimal Multi-Drug Therapy (MDT) control regimens `(D_1^*, D_2^*, D_3^*)` and
associated nine-compartment state trajectories minimizing the Lagrange objective `costFunctional`
for the deterministic Type-I Lepra reaction model of Nayak, Sangeetha, and Vamsi,
`arXiv:2306.01427v1`, formalized under standard Lean axioms.

The controlled bacterial compartment contains quadratic drug-action terms `-D_{13}^2 B` and
`-(D_{23}^2 + D_{33}) I`, while the running cost penalizes `D_{13}^3` and `D_{23}^3`. Introducing
the reparameterized control coordinates `v_2 = D_{13}^2` and `v_5 = D_{23}^2` renders the nine
state equations control-affine in `v` and transforms the cubic dosage penalties into the convex
`3 / 2`-power functions `v_2^{3/2}` and `v_5^{3/2}` on `[0, ∞)`. Lifting the running drug penalty
to a compact convex epigraph set in `Fin 9 → ℝ` and applying control-affine Carathéodory trajectory
compactness (`Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`) yields existence of optimal
processes in both the state-constrained formulation (for arbitrary `dMax ≥ 0`) and the
unconstrained formulation (under the replication-inhibition cap `(dMax ctrlD23)^2 + dMax ctrlD33 ≤
p.alpha`).

## Main declarations

* `Papers.arxiv_2306_01427.exists_stateConstrainedOptimalProcess`,
  `Papers.arxiv_2306_01427.isLeast_costFunctional_of_isStateConstrainedOptimalProcess`,
  `Papers.arxiv_2306_01427.exists_min_costFunctional_stateConstrained`: state-constrained optimal
  control existence and attainment of the minimum cost for arbitrary nonnegative dosage bounds
  `∀ k, 0 ≤ dMax k`.
* `Papers.arxiv_2306_01427.exists_optimalProcess_of_cap`,
  `Papers.arxiv_2306_01427.exists_optimalProcess_pos_populations_of_cap`,
  `Papers.arxiv_2306_01427.isLeast_costFunctional_of_isOptimalProcess`,
  `Papers.arxiv_2306_01427.exists_min_costFunctional_of_cap`: unconstrained optimal control
  existence, forward nonnegativity, strict population positivity, and attainment of the minimum
  cost under `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`.
* `Papers.arxiv_2306_01427.exists_stateConstrainedOptimalDrugRegimen`,
  `Papers.arxiv_2306_01427.exists_optimalDrugRegimen_of_cap`,
  `Papers.arxiv_2306_01427.exists_optimalDrugRegimen_pos_populations_of_cap`: explicit three-drug
  `(D_1^*, D_2^*, D_3^*)` formulations via `rifampinControl`, `dapsoneControl`,
  `clofazimineControl`, and `controlOfDrugs`.
* `Papers.arxiv_2306_01427.exists_clinical_stateConstrainedOptimalProcess`,
  `Papers.arxiv_2306_01427.exists_clinical_stateConstrainedOptimalProcess_uncapped`,
  `Papers.arxiv_2306_01427.exists_clinical_optimalProcess_capped`,
  `Papers.arxiv_2306_01427.exists_table1_validation_optimalProcess_capped`: concrete clinical and
  model-validation instantiations on `clinicalParams`, `clinicalWeights`, `clinicalInitState`,
  `table1Params`, and `validationInitState`.

## Source correspondence

* `arXiv:2306.01427v1`, Section 4 (Theorem 1 and proof):
  `exists_stateConstrainedOptimalProcess`, `exists_optimalProcess_of_cap`,
  `exists_optimalProcess_pos_populations_of_cap`, `exists_stateConstrainedOptimalDrugRegimen`,
  `exists_optimalDrugRegimen_of_cap`, `exists_optimalDrugRegimen_pos_populations_of_cap`,
  `isLeast_costFunctional_of_isStateConstrainedOptimalProcess`,
  `isLeast_costFunctional_of_isOptimalProcess`.
* `arXiv:2306.01427v1`, Section 5.2:
  `exists_clinical_stateConstrainedOptimalProcess`,
  `exists_clinical_stateConstrainedOptimalProcess_uncapped`,
  `exists_clinical_optimalProcess_capped`,
  `exists_table1_validation_optimalProcess_capped`.

## Formalization Notes

* In `arXiv:2306.01427v1`, Section 4 verifies conditions `(F1)`–`(F4)` of Boyarsky (1976) by
  writing `g_1 = -D_{11} - D_{12} + D_{31}` (for `-D_{11} - D_{21} + D_{31}` in
  `\label{sec11equ1}`), dividing `f^1(t, x, D^{(1)}) - f^1(t, x, D^{(2)})` by
  `g_1(D^{(1)}) - g_1(D^{(2)})` without sign cases, restricting `f^3` to
  `D_{13}^{2(1)} ≥ D_{13}^{2(2)}` before writing `f^3(t, x, D^{(1)}) - f^3(t, x, D^{(2)}) = 0`
  (where control-independent equations start at `f^4`), and assuming uniform bounds on `(S, I, B)`.
  As established here via quadratic control-affine reparameterization and convex epigraph
  compactness, the optimal-control existence theorem in Section 4 holds under standard Lean axioms
  both over state-constrained nonnegative population trajectories for arbitrary `dMax ≥ 0` and
  unconditionally over all Carathéodory trajectories when `(dMax ctrlD23)^2 + dMax ctrlD33 ≤
  p.alpha`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2306_01427

/-! ### Scalar convexity of `r ↦ max r 0 * √(max r 0)` and `r ↦ r ^ 2` -/

private noncomputable def posPowThreeHalves (r : ℝ) : ℝ :=
  max r 0 * √(max r 0)

private lemma posPowThreeHalves_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    posPowThreeHalves r = r * √r := by
  rw [posPowThreeHalves, max_eq_left hr]

private lemma posPowThreeHalves_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    posPowThreeHalves r = 0 := by
  rw [posPowThreeHalves, max_eq_right hr, zero_mul]

private lemma posPowThreeHalves_nonneg (r : ℝ) : 0 ≤ posPowThreeHalves r :=
  mul_nonneg (le_max_right r 0) (Real.sqrt_nonneg _)

private lemma monotone_posPowThreeHalves : Monotone posPowThreeHalves := fun a b hab ↦ by
  have hm : max a 0 ≤ max b 0 := max_le_max_right 0 hab
  exact mul_le_mul hm (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _) (le_max_right b 0)

private lemma sqrt_max_zero_pow_three (r : ℝ) :
    (√(max r 0)) ^ 3 = posPowThreeHalves r := by
  rw [show (√(max r 0)) ^ 3 = (√(max r 0)) ^ 2 * √(max r 0) by ring,
    Real.sq_sqrt (le_max_right r 0), posPowThreeHalves]

private lemma hasDerivAt_posPowThreeHalves (r : ℝ) :
    HasDerivAt posPowThreeHalves ((3 / 2 : ℝ) * √(max r 0)) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine ((hasDerivAt_const r (0 : ℝ)).congr_deriv
      (by rw [max_eq_right hr.le, Real.sqrt_zero, mul_zero])).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact posPowThreeHalves_of_nonpos hs.le
  · rw [max_self, Real.sqrt_zero, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sq_pos_of_pos hc)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [posPowThreeHalves_of_nonpos le_rfl, smul_zero, sub_zero,
      Real.norm_of_nonneg (posPowThreeHalves_nonneg s), Real.norm_eq_abs]
    have hm_le : max s 0 ≤ |s| := max_le (le_abs_self s) (abs_nonneg s)
    have hsq_le : √(max s 0) ≤ c :=
      (Real.sqrt_le_sqrt (hm_le.trans hs.le)).trans_eq (Real.sqrt_sq hc.le)
    calc posPowThreeHalves s
      _ = √(max s 0) * max s 0 := mul_comm _ _
      _ ≤ c * |s| := mul_le_mul hsq_le hm_le (le_max_right s 0) hc.le
  · have hderiv_pos : HasDerivAt (fun s : ℝ ↦ s * √s) ((3 / 2 : ℝ) * √(max r 0)) r := by
      refine ((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')).congr_deriv ?_
      rw [max_eq_left hr.le]
      have hsq_pos : 0 < √r := Real.sqrt_pos.mpr hr
      have hr_eq : r = √r * √r := (Real.mul_self_sqrt hr.le).symm
      calc (1 : ℝ) * √r + r * (1 / (2 * √r))
        _ = √r + (√r * √r) / (2 * √r) := by rw [one_mul, ← hr_eq, mul_one_div]
        _ = (3 / 2 : ℝ) * √r := by field_simp [hsq_pos.ne']; ring
    refine hderiv_pos.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact posPowThreeHalves_of_nonneg hs.le

private lemma continuous_posPowThreeHalves : Continuous posPowThreeHalves :=
  Differentiable.continuous fun r ↦ (hasDerivAt_posPowThreeHalves r).differentiableAt

private lemma convexOn_posPowThreeHalves : ConvexOn ℝ univ posPowThreeHalves := by
  refine Monotone.convexOn_univ_of_deriv
    (fun r ↦ (hasDerivAt_posPowThreeHalves r).differentiableAt) ?_
  rw [show deriv posPowThreeHalves = fun r : ℝ ↦ (3 / 2 : ℝ) * √(max r 0) from
    funext fun r ↦ (hasDerivAt_posPowThreeHalves r).deriv]
  exact fun a b hab ↦ mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (max_le_max_right 0 hab)) (by norm_num)

attribute [irreducible] posPowThreeHalves

private lemma convexOn_sq_univ : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  refine Monotone.convexOn_univ_of_deriv (fun r ↦ (hd r).differentiableAt) ?_
  rw [show deriv (fun s : ℝ ↦ s ^ 2) = fun r : ℝ ↦ 2 * r from funext fun r ↦ (hd r).deriv]
  exact fun a b hab ↦ by linarith

/-! ### Quadratic control-affine reparameterization `(vOfU, uOfV)` and vector fields -/

private def vOfU (u : Control) : Fin 8 → ℝ :=
  ![u ctrlD11, u ctrlD12, (u ctrlD13) ^ 2,
    u ctrlD21, u ctrlD22, (u ctrlD23) ^ 2,
    u ctrlD31, u ctrlD33]

private noncomputable def uOfV (v : Fin 8 → ℝ) : Control :=
  mkControl (v 0) (v 1) (√(max (v 2) 0))
    (v 3) (v 4) (√(max (v 5) 0))
    (v 6) (v 7)

private lemma continuous_vOfU : Continuous vOfU := by
  refine continuous_pi fun k ↦ ?_
  have hc (j : Fin 8) : Continuous (fun u : Control ↦ u j) := continuous_apply j
  fin_cases k <;> dsimp only [vOfU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons] <;> fun_prop

private lemma continuous_uOfV : Continuous uOfV := by
  refine continuous_pi fun k ↦ ?_
  have hc (j : Fin 8) : Continuous (fun v : Fin 8 → ℝ ↦ v j) := continuous_apply j
  have hs (j : Fin 8) : Continuous (fun v : Fin 8 → ℝ ↦ √(max (v j) 0)) :=
    Real.continuous_sqrt.comp ((hc j).max continuous_const)
  fin_cases k <;> first | exact hc _ | exact hs _

private lemma vOfU_nonneg_of_nonneg {u : Control} (hu : ∀ k, 0 ≤ u k) (k : Fin 8) :
    0 ≤ vOfU u k := by
  fin_cases k <;> dsimp only [vOfU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons] <;> first | exact hu _ | exact sq_nonneg _

private lemma vOfU_mem_Icc_of_mem_controlBox {dMax u : Control} (hu : u ∈ controlBox dMax)
    (k : Fin 8) : vOfU u k ∈ Icc 0 (vOfU dMax k) := by
  have hsq {j : Fin 8} : (u j) ^ 2 ∈ Icc 0 ((dMax j) ^ 2) :=
    ⟨sq_nonneg _, by nlinarith [(hu j).1, (hu j).2]⟩
  fin_cases k <;> dsimp only [vOfU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons] <;> first | exact hu _ | exact hsq

private lemma uOfV_mem_controlBox {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    {v : Fin 8 → ℝ} (hv : ∀ k, v k ∈ Icc 0 (vOfU dMax k)) :
    uOfV v ∈ controlBox dMax := by
  have hsqrt2 : √(max (v 2) 0) ∈ Icc 0 (dMax ctrlD13) :=
    ⟨Real.sqrt_nonneg _, by
      rw [max_eq_left (hv 2).1]
      exact (Real.sqrt_le_sqrt (hv 2).2).trans_eq (Real.sqrt_sq (hdMax ctrlD13))⟩
  have hsqrt5 : √(max (v 5) 0) ∈ Icc 0 (dMax ctrlD23) :=
    ⟨Real.sqrt_nonneg _, by
      rw [max_eq_left (hv 5).1]
      exact (Real.sqrt_le_sqrt (hv 5).2).trans_eq (Real.sqrt_sq (hdMax ctrlD23))⟩
  intro k; fin_cases k <;> first | exact hv _ | exact hsqrt2 | exact hsqrt5

private lemma uOfV_vOfU_of_mem_controlBox {dMax u : Control} (hu : u ∈ controlBox dMax) :
    uOfV (vOfU u) = u := by
  have h13 : √(max ((u ctrlD13) ^ 2) 0) = u ctrlD13 := by
    rw [max_eq_left (sq_nonneg _), Real.sqrt_sq (hu ctrlD13).1]
  have h23 : √(max ((u ctrlD23) ^ 2) 0) = u ctrlD23 := by
    rw [max_eq_left (sq_nonneg _), Real.sqrt_sq (hu ctrlD23).1]
  refine control_ext rfl rfl ?_ rfl rfl ?_ rfl rfl
  · change √(max ((u ctrlD13) ^ 2) 0) = u ctrlD13; exact h13
  · change √(max ((u ctrlD23) ^ 2) 0) = u ctrlD23; exact h23

private def driftField (p : LepraParams) (x : State) : State := stateRHS p x 0
private def ctrlTarget : Fin 8 → Fin 9 := ![idxS, idxI, idxB, idxS, idxI, idxB, idxS, idxB]
private def ctrlSource : Fin 8 → Fin 9 := ![idxS, idxI, idxB, idxS, idxI, idxI, idxS, idxI]
private def ctrlSign : Fin 8 → ℝ := ![-1, -1, -1, -1, -1, -1, 1, -1]

private noncomputable def ctrlField (k : Fin 8) (x : State) : State :=
  (ctrlSign k * x (ctrlSource k)) • EuclideanSpace.single (ctrlTarget k) (1 : ℝ)

private lemma ctrlField_apply (k : Fin 8) (x : State) (j : Fin 9) :
    ctrlField k x j = if j = ctrlTarget k then ctrlSign k * x (ctrlSource k) else 0 := by
  simp [ctrlField, PiLp.single_apply]

private lemma continuous_driftField (p : LepraParams) : Continuous (driftField p) := by
  let f : State → State × Control := fun x ↦ (x, 0)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  exact Continuous.comp (f := f) (continuous_stateRHS p) hf

private lemma continuous_ctrlField (k : Fin 8) : Continuous (ctrlField k) :=
  (continuous_const.mul (EuclideanSpace.proj (ctrlSource k)).continuous).smul continuous_const

private lemma stateRHS_uOfV_eq_controlAffine (p : LepraParams) (x : State) {v : Fin 8 → ℝ}
    (hv : ∀ k, 0 ≤ v k) :
    stateRHS p x (uOfV v) = driftField p x + ∑ k : Fin 8, v k • ctrlField k x := by
  have hsq2 : (√(max (v 2) 0)) ^ 2 = v 2 := by
    rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hv 2)]
  have hsq5 : (√(max (v 5) 0)) ^ 2 = v 5 := by
    rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hv 5)]
  have hcoord (j : Fin 9) :
      (driftField p x + ∑ k : Fin 8, v k • ctrlField k x) j =
        driftField p x j + ∑ k : Fin 8, v k * ctrlField k x j := by
    let pr : State →L[ℝ] ℝ := EuclideanSpace.proj j
    change pr (driftField p x + ∑ k : Fin 8, v k • ctrlField k x) = _
    rw [map_add, map_sum, Finset.sum_congr rfl fun k _ ↦ pr.map_smul (v k) (ctrlField k x)]
    rfl
  have hi0 : idxS = 0 := rfl; have hi1 : idxI = 1 := rfl; have hi2 : idxB = 2 := rfl
  have hi3 : idxIgamma = 3 := rfl; have hi4 : idxTalpha = 4 := rfl; have hi5 : idxI10 = 5 := rfl
  have hi6 : idxI12 = 6 := rfl; have hi7 : idxI15 = 7 := rfl; have hi8 : idxI17 = 8 := rfl
  refine state_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hcoord idxS, Fin.sum_univ_eight]
    simp [driftField, uOfV, ctrlField_apply, ctrlTarget, ctrlSource, ctrlSign, hi0, hi1, hi2]; ring
  · rw [hcoord idxI, Fin.sum_univ_eight]
    simp [driftField, uOfV, ctrlField_apply, ctrlTarget, ctrlSource, ctrlSign, hi0, hi1, hi2]; ring
  · rw [hcoord idxB, Fin.sum_univ_eight]
    simp [driftField, uOfV, ctrlField_apply, ctrlTarget, ctrlSource, ctrlSign, hsq2, hsq5,
      hi0, hi1, hi2]; ring
  · rw [hcoord idxIgamma, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi3]
  · rw [hcoord idxTalpha, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi4]
  · rw [hcoord idxI10, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi5]
  · rw [hcoord idxI12, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi6]
  · rw [hcoord idxI15, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi7]
  · rw [hcoord idxI17, Fin.sum_univ_eight]
    simp [driftField, ctrlField_apply, ctrlTarget, hi0, hi1, hi2, hi8]

/-! ### Convex drug penalty and compact convex epigraph control set -/

private noncomputable def drugPenalty (w : CostWeights) (v : Fin 8 → ℝ) : ℝ :=
  w.pWeight * ((v 0) ^ 2 + (v 1) ^ 2 + posPowThreeHalves (v 2)) +
    w.qWeight * ((v 3) ^ 2 + (v 4) ^ 2 + posPowThreeHalves (v 5)) +
    w.rWeight * ((v 6) ^ 2 + (v 7) ^ 2)

private lemma continuous_drugPenalty (w : CostWeights) : Continuous (drugPenalty w) := by
  have hv (k : Fin 8) : Continuous (fun v : Fin 8 → ℝ ↦ v k) := continuous_apply k
  have hp2 : Continuous (fun v : Fin 8 → ℝ ↦ posPowThreeHalves (v 2)) :=
    continuous_posPowThreeHalves.comp (hv 2)
  have hp5 : Continuous (fun v : Fin 8 → ℝ ↦ posPowThreeHalves (v 5)) :=
    continuous_posPowThreeHalves.comp (hv 5)
  unfold drugPenalty
  fun_prop

private lemma drugPenalty_nonneg {w : CostWeights} (hw : w.HasNonneg) (v : Fin 8 → ℝ) :
    0 ≤ drugPenalty w v := by
  rcases hw with ⟨hP, hQ, hR⟩
  have h2 := posPowThreeHalves_nonneg (v 2)
  have h5 := posPowThreeHalves_nonneg (v 5)
  unfold drugPenalty
  positivity

private lemma drugPenalty_le_of_mem_Icc {w : CostWeights} (hw : w.HasNonneg)
    {v vHi : Fin 8 → ℝ} (hv : ∀ k, v k ∈ Icc 0 (vHi k)) :
    drugPenalty w v ≤ drugPenalty w vHi := by
  rcases hw with ⟨hP, hQ, hR⟩
  have hsq (k : Fin 8) : (v k) ^ 2 ≤ (vHi k) ^ 2 := by nlinarith [(hv k).1, (hv k).2]
  have hp2 : posPowThreeHalves (v 2) ≤ posPowThreeHalves (vHi 2) :=
    monotone_posPowThreeHalves (hv 2).2
  have hp5 : posPowThreeHalves (v 5) ≤ posPowThreeHalves (vHi 5) :=
    monotone_posPowThreeHalves (hv 5).2
  have hP_le := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 0) (hsq 1)) hp2) hP
  have hQ_le := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 3) (hsq 4)) hp5) hQ
  have hR_le := mul_le_mul_of_nonneg_left (add_le_add (hsq 6) (hsq 7)) hR
  unfold drugPenalty
  linarith

private lemma drugPenalty_combo_le {w : CostWeights} (hw : w.HasNonneg)
    (v1 v2 : Fin 8 → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    drugPenalty w (a • v1 + b • v2) ≤ a * drugPenalty w v1 + b * drugPenalty w v2 := by
  rcases hw with ⟨hP, hQ, hR⟩
  have hsq (k : Fin 8) : ((a • v1 + b • v2) k) ^ 2 ≤ a * (v1 k) ^ 2 + b * (v2 k) ^ 2 :=
    convexOn_sq_univ.2 (mem_univ _) (mem_univ _) ha hb hab
  have hp2 : posPowThreeHalves ((a • v1 + b • v2) 2) ≤
      a * posPowThreeHalves (v1 2) + b * posPowThreeHalves (v2 2) :=
    convexOn_posPowThreeHalves.2 (mem_univ _) (mem_univ _) ha hb hab
  have hp5 : posPowThreeHalves ((a • v1 + b • v2) 5) ≤
      a * posPowThreeHalves (v1 5) + b * posPowThreeHalves (v2 5) :=
    convexOn_posPowThreeHalves.2 (mem_univ _) (mem_univ _) ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 0) (hsq 1)) hp2) hP
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 3) (hsq 4)) hp5) hQ
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (hsq 6) (hsq 7)) hR
  unfold drugPenalty
  linarith

private lemma runningCost_uOfV (w : CostWeights) (x : State) (v : Fin 8 → ℝ) :
    runningCost w x (uOfV v) = x idxI + x idxB + drugPenalty w v := by
  simp only [runningCost_apply, uOfV, drugPenalty, mkControl_ctrlD11, mkControl_ctrlD12,
    mkControl_ctrlD13, mkControl_ctrlD21, mkControl_ctrlD22, mkControl_ctrlD23,
    mkControl_ctrlD31, mkControl_ctrlD33, sqrt_max_zero_pow_three]
  ring

private lemma runningCost_eq_of_mem_controlBox (w : CostWeights) (x : State)
    {dMax u : Control} (hu : u ∈ controlBox dMax) :
    runningCost w x u = x idxI + x idxB + drugPenalty w (vOfU u) := by
  conv_lhs => rw [← uOfV_vOfU_of_mem_controlBox hu]
  exact runningCost_uOfV w x (vOfU u)

private def liftedControlSet (w : CostWeights) (dMax : Control) : Set (Fin 9 → ℝ) :=
  {q : Fin 9 → ℝ |
    (∀ k : Fin 8, q k.castSucc ∈ Icc 0 (vOfU dMax k)) ∧
    drugPenalty w (fun k : Fin 8 ↦ q k.castSucc) ≤ q (Fin.last 8) ∧
    q (Fin.last 8) ≤ drugPenalty w (vOfU dMax)}

private lemma isCompact_liftedControlSet {w : CostWeights} (hw : w.HasNonneg) (dMax : Control) :
    IsCompact (liftedControlSet w dMax) := by
  let qUpper : Fin 9 → ℝ := Fin.snoc (vOfU dMax) (drugPenalty w (vOfU dMax))
  let box9 : Set (Fin 9 → ℝ) := Set.pi Set.univ fun j : Fin 9 ↦ Icc 0 (qUpper j)
  let epi9 : Set (Fin 9 → ℝ) :=
    {q : Fin 9 → ℝ | drugPenalty w (fun k : Fin 8 ↦ q k.castSucc) ≤ q (Fin.last 8)}
  have hbox_comp : IsCompact box9 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hepi_closed : IsClosed epi9 :=
    isClosed_le
      ((continuous_drugPenalty w).comp (continuous_pi fun k ↦ continuous_apply k.castSucc))
      (continuous_apply (Fin.last 8))
  have heq : liftedControlSet w dMax = box9 ∩ epi9 := by
    ext q
    constructor
    · rintro ⟨hq_box, hq_lo, hq_hi⟩
      refine ⟨fun j _ ↦ ?_, hq_lo⟩
      obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · dsimp only [qUpper]; rw [Fin.snoc_castSucc]; exact hq_box k
      · dsimp only [qUpper]; rw [Fin.snoc_last]
        exact ⟨(drugPenalty_nonneg hw _).trans hq_lo, hq_hi⟩
    · rintro ⟨hq_box, hq_lo⟩
      refine ⟨fun k ↦ ?_, hq_lo, ?_⟩
      · have hk := hq_box k.castSucc (mem_univ _)
        dsimp only [qUpper] at hk; rwa [Fin.snoc_castSucc] at hk
      · have hl := (hq_box (Fin.last 8) (mem_univ _)).2
        dsimp only [qUpper] at hl; rwa [Fin.snoc_last] at hl
  exact heq ▸ hbox_comp.inter_right hepi_closed

private lemma convex_liftedControlSet {w : CostWeights} (hw : w.HasNonneg) (dMax : Control) :
    Convex ℝ (liftedControlSet w dMax) := by
  rintro q1 ⟨hb1, hl1, hu1⟩ q2 ⟨hb2, hl2, hu2⟩ a b ha hb hab
  let v1 : Fin 8 → ℝ := fun k ↦ q1 k.castSucc
  let v2 : Fin 8 → ℝ := fun k ↦ q2 k.castSucc
  refine ⟨fun k ↦ convex_Icc 0 (vOfU dMax k) (hb1 k) (hb2 k) ha hb hab, ?_, ?_⟩
  · change drugPenalty w (a • v1 + b • v2) ≤ a * q1 (Fin.last 8) + b * q2 (Fin.last 8)
    exact (drugPenalty_combo_le hw v1 v2 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hl1 ha) (mul_le_mul_of_nonneg_left hl2 hb))
  · change a * q1 (Fin.last 8) + b * q2 (Fin.last 8) ≤ drugPenalty w (vOfU dMax)
    calc a * q1 (Fin.last 8) + b * q2 (Fin.last 8)
      _ ≤ a * drugPenalty w (vOfU dMax) + b * drugPenalty w (vOfU dMax) :=
          add_le_add (mul_le_mul_of_nonneg_left hu1 ha) (mul_le_mul_of_nonneg_left hu2 hb)
      _ = (a + b) * drugPenalty w (vOfU dMax) := by ring
      _ = drugPenalty w (vOfU dMax) := by rw [hab, one_mul]

private noncomputable def liftControl (w : CostWeights) (u : Control) : Fin 9 → ℝ :=
  Fin.snoc (vOfU u) (drugPenalty w (vOfU u))

private lemma continuous_liftControl (w : CostWeights) : Continuous (liftControl w) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · simp only [liftControl, Fin.snoc_castSucc]
    exact (continuous_apply k).comp continuous_vOfU
  · simp only [liftControl, Fin.snoc_last]
    exact (continuous_drugPenalty w).comp continuous_vOfU

private lemma liftControl_mem_liftedControlSet {w : CostWeights} (hw : w.HasNonneg)
    {dMax u : Control} (hu : u ∈ controlBox dMax) :
    liftControl w u ∈ liftedControlSet w dMax := by
  have hv_mem : ∀ k : Fin 8, vOfU u k ∈ Icc 0 (vOfU dMax k) :=
    vOfU_mem_Icc_of_mem_controlBox hu
  have hcast : (fun k : Fin 8 ↦ liftControl w u k.castSucc) = vOfU u := by
    ext k; dsimp only [liftControl]; rw [Fin.snoc_castSucc]
  have hlast : liftControl w u (Fin.last 8) = drugPenalty w (vOfU u) := by
    dsimp only [liftControl]; rw [Fin.snoc_last]
  refine ⟨fun k ↦ by rw [congrFun hcast k]; exact hv_mem k, ?_, ?_⟩
  · rw [hcast, hlast]
  · rw [hlast]; exact drugPenalty_le_of_mem_Icc hw hv_mem

private noncomputable def projLifted (w : CostWeights) (dMax : Control)
    (q : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let vClamp : Fin 8 → ℝ := fun k ↦ max 0 (min (vOfU dMax k) (q k.castSucc))
  Fin.snoc vClamp
    (max (drugPenalty w vClamp) (min (drugPenalty w (vOfU dMax)) (q (Fin.last 8))))

private lemma continuous_projLifted (w : CostWeights) (dMax : Control) :
    Continuous (projLifted w dMax) := by
  let vClampFn : (Fin 9 → ℝ) → (Fin 8 → ℝ) :=
    fun q k ↦ max 0 (min (vOfU dMax k) (q k.castSucc))
  have hv_cont : Continuous vClampFn :=
    continuous_pi fun k ↦
      continuous_const.max (continuous_const.min (continuous_apply k.castSucc))
  refine continuous_pi fun j ↦ ?_
  obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · simp only [projLifted, Fin.snoc_castSucc]
    exact (continuous_apply k).comp hv_cont
  · simp only [projLifted, Fin.snoc_last]
    exact ((continuous_drugPenalty w).comp hv_cont).max
      (continuous_const.min (continuous_apply (Fin.last 8)))

private lemma projLifted_mem_liftedControlSet {w : CostWeights} (hw : w.HasNonneg)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k) (q : Fin 9 → ℝ) :
    projLifted w dMax q ∈ liftedControlSet w dMax := by
  let vClamp : Fin 8 → ℝ := fun k ↦ max 0 (min (vOfU dMax k) (q k.castSucc))
  have hv_mem : ∀ k : Fin 8, vClamp k ∈ Icc 0 (vOfU dMax k) := fun k ↦
    ⟨le_max_left _ _, max_le (vOfU_nonneg_of_nonneg hdMax k) (min_le_left _ _)⟩
  have hpen_le : drugPenalty w vClamp ≤ drugPenalty w (vOfU dMax) :=
    drugPenalty_le_of_mem_Icc hw hv_mem
  have hcast : (fun k : Fin 8 ↦ projLifted w dMax q k.castSucc) = vClamp := by
    ext k; dsimp only [projLifted]; rw [Fin.snoc_castSucc]
  have hlast : projLifted w dMax q (Fin.last 8) =
      max (drugPenalty w vClamp) (min (drugPenalty w (vOfU dMax)) (q (Fin.last 8))) := by
    dsimp only [projLifted]; rw [Fin.snoc_last]
  refine ⟨fun k ↦ by rw [congrFun hcast k]; exact hv_mem k, ?_, ?_⟩
  · rw [hcast, hlast]; exact le_max_left _ _
  · rw [hlast]; exact max_le hpen_le (min_le_left _ _)

private lemma projLifted_eq_self_of_mem {w : CostWeights} {dMax : Control} {q : Fin 9 → ℝ}
    (hq : q ∈ liftedControlSet w dMax) :
    projLifted w dMax q = q := by
  rcases hq with ⟨hq_box, hq_lo, hq_hi⟩
  have hv_eq : (fun k : Fin 8 ↦ max 0 (min (vOfU dMax k) (q k.castSucc))) =
      fun k : Fin 8 ↦ q k.castSucc := by
    ext k
    rw [min_eq_right (hq_box k).2, max_eq_right (hq_box k).1]
  ext j
  obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · dsimp only [projLifted]; rw [Fin.snoc_castSucc]
    exact congrFun hv_eq k
  · dsimp only [projLifted]; rw [Fin.snoc_last, hv_eq]
    rw [min_eq_right hq_hi, max_eq_right hq_lo]

/-! ### Augmented state-cost control-affine system on `State × ℝ` -/

private def augDrift (p : LepraParams) (y : State × ℝ) : State × ℝ :=
  (driftField p y.1, y.1 idxI + y.1 idxB)

private noncomputable def augCtrl : Fin 9 → (State × ℝ) → (State × ℝ) :=
  Fin.snoc (fun k : Fin 8 ↦ fun y : State × ℝ ↦ (ctrlField k y.1, (0 : ℝ)))
    (fun _ : State × ℝ ↦ ((0 : State), (1 : ℝ)))

private lemma continuous_augDrift (p : LepraParams) : Continuous (augDrift p) :=
  ((continuous_driftField p).comp continuous_fst).prodMk
    (((EuclideanSpace.proj idxI).continuous.comp continuous_fst).add
      ((EuclideanSpace.proj idxB).continuous.comp continuous_fst))

private lemma continuous_augCtrl (j : Fin 9) : Continuous (augCtrl j) := by
  obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · dsimp only [augCtrl]; rw [Fin.snoc_castSucc]
    exact ((continuous_ctrlField k).comp continuous_fst).prodMk continuous_const
  · dsimp only [augCtrl]; rw [Fin.snoc_last]
    exact continuous_const

private lemma augRHS_eq_pair (p : LepraParams) (y : State × ℝ) {q : Fin 9 → ℝ}
    (hq : ∀ k : Fin 8, 0 ≤ q k.castSucc) :
    augDrift p y + ∑ j : Fin 9, q j • augCtrl j y =
      (stateRHS p y.1 (uOfV (fun k : Fin 8 ↦ q k.castSucc)),
        y.1 idxI + y.1 idxB + q (Fin.last 8)) := by
  rw [Fin.sum_univ_castSucc]
  dsimp only [augDrift, augCtrl]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
    exact (stateRHS_uOfV_eq_controlAffine p y.1 hq).symm
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one]

private lemma augRHS_liftControl_eq (p : LepraParams) (w : CostWeights) (y : State × ℝ)
    {dMax u : Control} (hu : u ∈ controlBox dMax) :
    augDrift p y + ∑ j : Fin 9, liftControl w u j • augCtrl j y =
      (stateRHS p y.1 u, runningCost w y.1 u) := by
  have hq : ∀ k : Fin 8, 0 ≤ liftControl w u k.castSucc := fun k ↦ by
    dsimp only [liftControl]; rw [Fin.snoc_castSucc]
    exact (vOfU_mem_Icc_of_mem_controlBox hu k).1
  rw [augRHS_eq_pair p y hq]
  have hv : (fun k : Fin 8 ↦ liftControl w u k.castSucc) = vOfU u := by
    ext k; dsimp only [liftControl]; rw [Fin.snoc_castSucc]
  have hlast : liftControl w u (Fin.last 8) = drugPenalty w (vOfU u) := by
    dsimp only [liftControl]; rw [Fin.snoc_last]
  rw [hv, uOfV_vOfU_of_mem_controlBox hu, hlast, runningCost_eq_of_mem_controlBox w y.1 hu]

private lemma intervalIntegral_prod_mk {f : ℝ → State} {g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, (f s, g s)) = (∫ s in a..b, f s, ∫ s in a..b, g s) := by
  let inl : State →L[ℝ] State × ℝ := ContinuousLinearMap.inl ℝ State ℝ
  let inr : ℝ →L[ℝ] State × ℝ := ContinuousLinearMap.inr ℝ State ℝ
  have hi_inl : IntervalIntegrable (fun s ↦ inl (f s)) volume a b :=
    ⟨inl.integrable_comp hf.1, inl.integrable_comp hf.2⟩
  have hi_inr : IntervalIntegrable (fun s ↦ inr (g s)) volume a b :=
    ⟨inr.integrable_comp hg.1, inr.integrable_comp hg.2⟩
  have heq : (fun s ↦ (f s, g s)) = fun s ↦ inl (f s) + inr (g s) := by
    funext s
    exact Prod.ext (add_zero (f s)).symm (zero_add (g s)).symm
  rw [heq, intervalIntegral.integral_add hi_inl hi_inr,
    inl.intervalIntegral_comp_comm hf, inr.intervalIntegral_comp_comm hg]
  exact Prod.ext (add_zero _) (zero_add _)

/-! ### Core state-constrained optimal control existence for arbitrary `dMax ≥ 0` -/

/-- **State-constrained optimal MDT control existence:** for any nonnegative population rates
`p.HasNonnegRates`, nonnegative drug penalty weights `w.HasNonneg`, horizon `0 ≤ T`, arbitrary
nonnegative dosage bounds `∀ k, 0 ≤ dMax k`, and nonnegative initial populations
`0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB`, there exists an optimal state-control pair
`(xOpt, dOpt)` minimizing `costFunctional w T` over all admissible state-constrained processes on
`[0, T]`. -/
theorem exists_stateConstrainedOptimalProcess {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      IsStateConstrainedOptimalProcess p w T dMax x0 xOpt dOpt := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨fun _ ↦ x0, 0, zero_mem_admissibleControls hdMax, ?_, fun _ _ ↦ hx0_nn, ?_⟩
    · refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
      rw [le_antisymm ht.2 ht.1, intervalIntegral.integral_same, add_zero]
    · intro _ _ _ _ _
      simp [costFunctional_def]
  · classical
    -- Step 1: Nonemptiness and lower bound of the feasible cost set.
    let costSet : Set ℝ :=
      {J : ℝ | ∃ (xTraj : ℝ → State) (dCtrl : ℝ → Control),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        IsNonnegPopTrajectory T xTraj ∧
        costFunctional w T xTraj dCtrl = J}
    obtain ⟨xZero, hxZero_cl, hxZero_pop, _⟩ :=
      exists_zeroControl_classicalTrajectory hp hT_pos hx0_nn
    have hxZero_st : IsStateTrajectory p T x0 0 xZero :=
      (isClassicalTrajectory_iff_isStateTrajectory hT_pos continuousOn_const).mp hxZero_cl
    have hcost_ne : costSet.Nonempty :=
      ⟨costFunctional w T xZero 0, xZero, 0, zero_mem_admissibleControls hdMax,
        hxZero_st, hxZero_pop, rfl⟩
    have hcost_bdd : BddBelow costSet := by
      refine ⟨0, ?_⟩
      rintro _ ⟨xTraj, dCtrl, hd, _, hpop, rfl⟩
      rw [costFunctional_def]
      exact intervalIntegral.integral_nonneg hT_pos.le fun t ht ↦
        runningCost_nonneg (hpop t ht).2.1 (hpop t ht).2.2 hw (hd.2 t ht)
    set JInf : ℝ := sInf costSet
    -- Step 2: Extract a minimizing sequence `(xSeq, dSeq)` with `cost → JInf`.
    have hmin_ex : ∀ n : ℕ, ∃ (xTraj : ℝ → State) (dCtrl : ℝ → Control),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        IsNonnegPopTrajectory T xTraj ∧
        JInf ≤ costFunctional w T xTraj dCtrl ∧
        costFunctional w T xTraj dCtrl < JInf + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hlt : JInf < JInf + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨J, ⟨xTraj, dCtrl, hd, hx, hpop, rfl⟩, hJ_lt⟩ :=
        exists_lt_of_csInf_lt hcost_ne hlt
      exact ⟨xTraj, dCtrl, hd, hx, hpop,
        csInf_le hcost_bdd ⟨xTraj, dCtrl, hd, hx, hpop, rfl⟩, hJ_lt⟩
    choose xSeq dSeq hdSeq hxSeq hpopSeq hJ_lo hJ_hi using hmin_ex
    have hJ_tend : Tendsto (fun n ↦ costFunctional w T (xSeq n) (dSeq n)) atTop (𝓝 JInf) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hhi_tend : Tendsto (fun n : ℕ ↦ JInf + 1 / ((n : ℝ) + 1)) atTop (𝓝 JInf) := by
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_tend
        hJ_lo fun n ↦ (hJ_hi n).le
    -- Step 3: Lift `(xSeq, dSeq)` to the augmented control-affine system on `State × ℝ`.
    obtain ⟨Mx, hMx_nn, hMx⟩ :=
      exists_uniform_bound_of_nonneg_populations hp hT_pos.le hdMax x0
    let qSeq : ℕ → ℝ → (Fin 9 → ℝ) := fun n t ↦ liftControl w (dSeq n t)
    let ySeq : ℕ → ℝ → (State × ℝ) := fun n t ↦
      (xSeq n t, ∫ s in (0 : ℝ)..t, runningCost w (xSeq n s) (dSeq n s))
    have hqSeq_meas : ∀ n, AEStronglyMeasurable (qSeq n) (volume.restrict (Icc 0 T)) :=
      fun n ↦ (continuous_liftControl w).comp_aestronglyMeasurable (hdSeq n).1
    have hqSeq_mem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        qSeq n t ∈ liftedControlSet w dMax := fun n ↦
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        liftControl_mem_liftedControlSet hw ((hdSeq n).2 t ht)
    let maxL : ℝ := 2 * Mx + drugPenalty w (vOfU dMax)
    have hmaxL_nn : 0 ≤ maxL := add_nonneg (by positivity) (drugPenalty_nonneg hw _)
    have hySeq_bdd : ∃ R, ∀ n, ∀ t ∈ Icc 0 T, ‖ySeq n t‖ ≤ R := by
      refine ⟨max Mx (maxL * T), fun n t ht ↦ ?_⟩
      rw [Prod.norm_mk]
      refine max_le ((hMx (dSeq n) (hdSeq n) (xSeq n) (hxSeq n) (hpopSeq n) t ht).trans
        (le_max_left _ _)) ?_
      have hint_rc := integrableOn_runningCost (w := w) (hxSeq n).1 (hdSeq n)
      have hii_rc : IntervalIntegrable (fun s ↦ runningCost w (xSeq n s) (dSeq n s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hint_rc.mono_set (Icc_subset_Icc_right ht.2))
      have hrc_nn : 0 ≤ ∫ s in (0 : ℝ)..t, runningCost w (xSeq n s) (dSeq n s) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          runningCost_nonneg ((hpopSeq n s ⟨hs.1, hs.2.trans ht.2⟩).2.1)
            ((hpopSeq n s ⟨hs.1, hs.2.trans ht.2⟩).2.2) hw
            ((hdSeq n).2 s ⟨hs.1, hs.2.trans ht.2⟩)
      have hrc_ub : ∫ s in (0 : ℝ)..t, runningCost w (xSeq n s) (dSeq n s) ≤ maxL * T := by
        have hpt : ∀ s ∈ Icc 0 t, runningCost w (xSeq n s) (dSeq n s) ≤ maxL := fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hx_norm := hMx (dSeq n) (hdSeq n) (xSeq n) (hxSeq n) (hpopSeq n) s hsT
          have hI_abs : |xSeq n s idxI| ≤ ‖xSeq n s‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (xSeq n s) idxI
          have hB_abs : |xSeq n s idxB| ≤ ‖xSeq n s‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (xSeq n s) idxB
          have hI_le : xSeq n s idxI ≤ Mx := (le_abs_self _).trans (hI_abs.trans hx_norm)
          have hB_le : xSeq n s idxB ≤ Mx := (le_abs_self _).trans (hB_abs.trans hx_norm)
          have hpen_le : drugPenalty w (vOfU (dSeq n s)) ≤ drugPenalty w (vOfU dMax) :=
            drugPenalty_le_of_mem_Icc hw (vOfU_mem_Icc_of_mem_controlBox ((hdSeq n).2 s hsT))
          rw [runningCost_eq_of_mem_controlBox w (xSeq n s) ((hdSeq n).2 s hsT)]
          dsimp only [maxL]
          linarith
        have hmono := intervalIntegral.integral_mono_on ht.1 hii_rc intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left ht.2 hmaxL_nn)
      rw [Real.norm_of_nonneg hrc_nn]
      exact hrc_ub.trans (le_max_right _ _)
    have hySeq_eq : ∀ n, ∀ t ∈ Icc 0 T,
        ySeq n t = ySeq n 0 + ∫ s in (0 : ℝ)..t,
          (augDrift p (ySeq n s) + ∑ j : Fin 9, qSeq n s j • augCtrl j (ySeq n s)) := by
      intro n t ht
      have hy0 : ySeq n 0 = (x0, 0) :=
        Prod.ext ((hxSeq n).initial hT_pos.le) (by simp [ySeq])
      have hii_st : IntervalIntegrable (fun s ↦ stateRHS p (xSeq n s) (dSeq n s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_stateRHS p (hxSeq n).1 (hdSeq n)).mono_set (Icc_subset_Icc_right ht.2))
      have hii_rc : IntervalIntegrable (fun s ↦ runningCost w (xSeq n s) (dSeq n s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_runningCost (w := w) (hxSeq n).1 (hdSeq n)).mono_set
            (Icc_subset_Icc_right ht.2))
      have hcongr : ∫ s in (0 : ℝ)..t,
            (augDrift p (ySeq n s) + ∑ j : Fin 9, qSeq n s j • augCtrl j (ySeq n s)) =
          ∫ s in (0 : ℝ)..t, (stateRHS p (xSeq n s) (dSeq n s),
            runningCost w (xSeq n s) (dSeq n s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hsT : s ∈ Icc 0 T :=
            ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
          exact augRHS_liftControl_eq p w (ySeq n s) ((hdSeq n).2 s hsT)
      rw [hy0, hcongr, intervalIntegral_prod_mk hii_st hii_rc]
      exact Prod.ext ((hxSeq n).2 t ht) (by simp [ySeq])
    -- Step 4: Extract a uniformly convergent trajectory subsequence and weak control limit.
    obtain ⟨φ, yLim, qLim, hφ_mono, hqLim_meas, hqLim_mem, hyLim_ac, hyLim_unif, hyLim_sol⟩ :=
      Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT_pos
        (isCompact_liftedControlSet hw dMax) (convex_liftedControlSet hw dMax)
        (continuous_augDrift p) continuous_augCtrl
        hqSeq_meas hqSeq_mem hySeq_bdd hySeq_eq
    -- Step 5: Project `qLim` everywhere onto `liftedControlSet w dMax` and recover `(xOpt, dOpt)`.
    let qOpt : ℝ → (Fin 9 → ℝ) := fun t ↦ projLifted w dMax (qLim t)
    have hqOpt_meas : AEStronglyMeasurable qOpt (volume.restrict (Icc 0 T)) :=
      (continuous_projLifted w dMax).comp_aestronglyMeasurable hqLim_meas
    have hqOpt_mem : ∀ t : ℝ, qOpt t ∈ liftedControlSet w dMax :=
      fun t ↦ projLifted_mem_liftedControlSet hw hdMax (qLim t)
    have hqOpt_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), qOpt t = qLim t :=
      hqLim_mem.mono fun _ ht ↦ projLifted_eq_self_of_mem ht
    let xOpt : ℝ → State := fun t ↦ (yLim t).1
    let initProj : (Fin 9 → ℝ) → (Fin 8 → ℝ) := fun q k ↦ q k.castSucc
    have hinit_cont : Continuous initProj := continuous_pi fun k ↦ continuous_apply k.castSucc
    let dOpt : ℝ → Control := fun t ↦ uOfV (initProj (qOpt t))
    have hyLim_cont : ContinuousOn yLim (Icc 0 T) := uIcc_of_le hT_pos.le ▸ hyLim_ac.continuousOn'
    have hxOpt_cont : ContinuousOn xOpt (Icc 0 T) := continuous_fst.comp_continuousOn hyLim_cont
    have hdOpt_adm : dOpt ∈ admissibleControls T dMax := by
      refine ⟨(continuous_uOfV.comp hinit_cont).comp_aestronglyMeasurable hqOpt_meas, fun t _ ↦ ?_⟩
      exact uOfV_mem_controlBox hdMax (hqOpt_mem t).1
    have hyLim_zero : yLim 0 = (x0, 0) := by
      have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_pos.le⟩
      have hseq0 : ∀ r, ySeq (φ r) 0 = (x0, 0) := fun r ↦
        Prod.ext ((hxSeq (φ r)).initial hT_pos.le) (by simp [ySeq])
      exact tendsto_nhds_unique (hyLim_unif.tendsto_at h0_mem)
        (tendsto_const_nhds.congr fun r ↦ (hseq0 r).symm)
    have hq8_int : IntegrableOn (fun s ↦ qOpt s (Fin.last 8)) (Icc 0 T) := by
      refine (integrableOn_const (C := drugPenalty w (vOfU dMax))
        (hs := measure_Icc_lt_top.ne)).mono'
        ((continuous_apply (Fin.last 8)).comp_aestronglyMeasurable hqOpt_meas) ?_
      refine Eventually.of_forall fun s ↦ ?_
      have hlo := (drugPenalty_nonneg hw _).trans (hqOpt_mem s).2.1
      rw [Real.norm_of_nonneg hlo]
      exact (hqOpt_mem s).2.2
    have haug_int2 : IntegrableOn
        (fun s ↦ xOpt s idxI + xOpt s idxB + qOpt s (Fin.last 8)) (Icc 0 T) := by
      have hIB_cont : ContinuousOn (fun s ↦ xOpt s idxI + xOpt s idxB) (Icc 0 T) :=
        ((EuclideanSpace.proj idxI).continuous.comp_continuousOn hxOpt_cont).add
          ((EuclideanSpace.proj idxB).continuous.comp_continuousOn hxOpt_cont)
      exact hIB_cont.integrableOn_Icc.add hq8_int
    have hyLim_pair_sol : ∀ t ∈ Icc 0 T,
        yLim t = (x0, 0) + (∫ s in (0 : ℝ)..t, stateRHS p (xOpt s) (dOpt s),
          ∫ s in (0 : ℝ)..t, (xOpt s idxI + xOpt s idxB + qOpt s (Fin.last 8))) := by
      intro t ht
      have hii1 : IntervalIntegrable (fun s ↦ stateRHS p (xOpt s) (dOpt s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_stateRHS p hxOpt_cont hdOpt_adm).mono_set (Icc_subset_Icc_right ht.2))
      have hii2 : IntervalIntegrable
          (fun s ↦ xOpt s idxI + xOpt s idxB + qOpt s (Fin.last 8)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (haug_int2.mono_set (Icc_subset_Icc_right ht.2))
      rw [hyLim_sol t ht, hyLim_zero, ← intervalIntegral_prod_mk hii1 hii2]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hqOpt_ae] with s hs_eq hst
      rw [← hs_eq ⟨hst.1.le, hst.2.trans ht.2⟩]
      exact augRHS_eq_pair p (yLim s) fun k ↦ ((hqOpt_mem s).1 k).1
    have hxOpt_st : IsStateTrajectory p T x0 dOpt xOpt := by
      refine ⟨hxOpt_cont, fun t ht ↦ ?_⟩
      simpa only [Prod.fst_add] using congrArg Prod.fst (hyLim_pair_sol t ht)
    have hxOpt_pop : IsNonnegPopTrajectory T xOpt := by
      intro t ht
      have hcoord_tend (j : Fin 9) :
          Tendsto (fun r ↦ xSeq (φ r) t j) atTop (𝓝 (xOpt t j)) :=
        (((EuclideanSpace.proj j).continuous.comp continuous_fst).tendsto (yLim t)).comp
          (hyLim_unif.tendsto_at ht)
      exact ⟨ge_of_tendsto' (hcoord_tend idxS) fun r ↦ (hpopSeq (φ r) t ht).1,
        ge_of_tendsto' (hcoord_tend idxI) fun r ↦ (hpopSeq (φ r) t ht).2.1,
        ge_of_tendsto' (hcoord_tend idxB) fun r ↦ (hpopSeq (φ r) t ht).2.2⟩
    -- Step 6: Lower semicontinuity / epigraph comparison at `t = T` proves optimality.
    have hyLimT_snd : (yLim T).2 = JInf := by
      have hT_mem : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
      have ht1 : Tendsto (fun r ↦ (ySeq (φ r) T).2) atTop (𝓝 (yLim T).2) :=
        (continuous_snd.tendsto (yLim T)).comp (hyLim_unif.tendsto_at hT_mem)
      have ht2 : Tendsto (fun r ↦ (ySeq (φ r) T).2) atTop (𝓝 JInf) :=
        hJ_tend.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique ht1 ht2
    have hcost_le_JInf : costFunctional w T xOpt dOpt ≤ JInf := by
      have hT_mem : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
      have hyT_eq : (yLim T).2 =
          ∫ s in (0 : ℝ)..T, (xOpt s idxI + xOpt s idxB + qOpt s (Fin.last 8)) := by
        simpa only [Prod.snd_add, zero_add] using congrArg Prod.snd (hyLim_pair_sol T hT_mem)
      rw [← hyLimT_snd, hyT_eq, costFunctional_def]
      refine intervalIntegral.integral_mono_on hT_pos.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
          (integrableOn_runningCost (w := w) hxOpt_cont hdOpt_adm))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr haug_int2)
        fun s _ ↦ ?_
      dsimp only [dOpt, initProj]
      rw [runningCost_uOfV]
      linarith [(hqOpt_mem s).2.1]
    refine ⟨xOpt, dOpt, hdOpt_adm, hxOpt_st, hxOpt_pop, fun dCtrl hd xTraj hx hpop ↦ ?_⟩
    exact hcost_le_JInf.trans (csInf_le hcost_bdd ⟨xTraj, dCtrl, hd, hx, hpop, rfl⟩)

/-- Every state-constrained optimal process attains the minimum (`IsLeast`) of `costFunctional w T`
over all admissible state-constrained trajectory-control pairs on `[0, T]`. -/
theorem isLeast_costFunctional_of_isStateConstrainedOptimalProcess
    {p : LepraParams} {w : CostWeights} {T : ℝ} {dMax : Control} {x0 : State}
    {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hOpt : IsStateConstrainedOptimalProcess p w T dMax x0 xOpt dOpt) :
    IsLeast
      {J : ℝ | ∃ (dCtrl : ℝ → Control) (xTraj : ℝ → State),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        IsNonnegPopTrajectory T xTraj ∧
        costFunctional w T xTraj dCtrl = J}
      (costFunctional w T xOpt dOpt) := by
  rcases hOpt with ⟨hdOpt, hxOpt, hpopOpt, hmin⟩
  refine ⟨⟨dOpt, xOpt, hdOpt, hxOpt, hpopOpt, rfl⟩, ?_⟩
  rintro _ ⟨dCtrl, xTraj, hd, hx, hpop, rfl⟩
  exact hmin dCtrl hd xTraj hx hpop

/-- Attainment of the minimum Lagrange cost value over all state-constrained admissible processes
for arbitrary nonnegative dosage bounds `∀ k, 0 ≤ dMax k`. -/
theorem exists_min_costFunctional_stateConstrained {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ JMin : ℝ, IsLeast
      {J : ℝ | ∃ (dCtrl : ℝ → Control) (xTraj : ℝ → State),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        IsNonnegPopTrajectory T xTraj ∧
        costFunctional w T xTraj dCtrl = J}
      JMin := by
  obtain ⟨xOpt, dOpt, hOpt⟩ := exists_stateConstrainedOptimalProcess hp hw hT hdMax hx0_nn
  exact ⟨costFunctional w T xOpt dOpt,
    isLeast_costFunctional_of_isStateConstrainedOptimalProcess hOpt⟩

/-! ### Unconstrained optimal control existence under the replication-inhibition cap -/

/-- **Unconstrained optimal MDT control existence under the replication-inhibition cap:** if
`p.HasNonnegRates`, `w.HasNonneg`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`,
`(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, and `0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB`, then
there exists an optimal state-control pair `(xOpt, dOpt)` minimizing `costFunctional w T` over all
admissible controls and Carathéodory trajectories on `[0, T]`, and `xOpt` automatically maintains
nonnegative populations `(S, I, B)`. -/
theorem exists_optimalProcess_of_cap {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      IsOptimalProcess p w T dMax x0 xOpt dOpt ∧ IsNonnegPopTrajectory T xOpt := by
  obtain ⟨xOpt, dOpt, hdOpt, hxOpt, hpopOpt, hmin⟩ :=
    exists_stateConstrainedOptimalProcess hp hw hT hdMax hx0_nn
  refine ⟨xOpt, dOpt, ⟨hdOpt, hxOpt, fun dCtrl hd xTraj hx ↦ ?_⟩, hpopOpt⟩
  exact hmin dCtrl hd xTraj hx
    (nonneg_populations_of_isStateTrajectory hp hT hdMax hcap hx0_nn hd hx)

/-- **Optimal MDT control existence with strict population positivity:** when `(S_0, I_0, B_0)` are
strictly positive and `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, there exists an optimal process
`(xOpt, dOpt)` on `[0, T]` whose population compartments `(S, I, B)` remain strictly positive
throughout `[0, T]`. -/
theorem exists_optimalProcess_pos_populations_of_cap {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_pos : 0 < x0 idxS ∧ 0 < x0 idxI ∧ 0 < x0 idxB) :
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      IsOptimalProcess p w T dMax x0 xOpt dOpt ∧
        ∀ t ∈ Icc 0 T, 0 < xOpt t idxS ∧ 0 < xOpt t idxI ∧ 0 < xOpt t idxB := by
  obtain ⟨xOpt, dOpt, hOpt, _⟩ := exists_optimalProcess_of_cap hp hw hT hdMax hcap
    ⟨hx0_pos.1.le, hx0_pos.2.1.le, hx0_pos.2.2.le⟩
  exact ⟨xOpt, dOpt, hOpt,
    pos_populations_of_isStateTrajectory hp hT hdMax hcap hx0_pos hOpt.1 hOpt.2.1⟩

/-- Every unconstrained optimal process attains the minimum (`IsLeast`) of `costFunctional w T`
over all admissible trajectory-control pairs on `[0, T]`. -/
theorem isLeast_costFunctional_of_isOptimalProcess
    {p : LepraParams} {w : CostWeights} {T : ℝ} {dMax : Control} {x0 : State}
    {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hOpt : IsOptimalProcess p w T dMax x0 xOpt dOpt) :
    IsLeast
      {J : ℝ | ∃ (dCtrl : ℝ → Control) (xTraj : ℝ → State),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        costFunctional w T xTraj dCtrl = J}
      (costFunctional w T xOpt dOpt) := by
  rcases hOpt with ⟨hdOpt, hxOpt, hmin⟩
  refine ⟨⟨dOpt, xOpt, hdOpt, hxOpt, rfl⟩, ?_⟩
  rintro _ ⟨dCtrl, xTraj, hd, hx, rfl⟩
  exact hmin dCtrl hd xTraj hx

/-- Attainment of the minimum Lagrange cost value over all admissible processes under the
replication-inhibition cap `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`. -/
theorem exists_min_costFunctional_of_cap {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ JMin : ℝ, IsLeast
      {J : ℝ | ∃ (dCtrl : ℝ → Control) (xTraj : ℝ → State),
        dCtrl ∈ admissibleControls T dMax ∧
        IsStateTrajectory p T x0 dCtrl xTraj ∧
        costFunctional w T xTraj dCtrl = J}
      JMin := by
  obtain ⟨xOpt, dOpt, hOpt, _⟩ := exists_optimalProcess_of_cap hp hw hT hdMax hcap hx0_nn
  exact ⟨costFunctional w T xOpt dOpt, isLeast_costFunctional_of_isOptimalProcess hOpt⟩

/-! ### Explicit three-drug `(D_1^*, D_2^*, D_3^*)` regimen formulations -/

/-- **State-constrained optimal three-drug regimen `(D_1^*, D_2^*, D_3^*)`:** for arbitrary
nonnegative dosage bounds `∀ k, 0 ≤ dMax k`, there exist Rifampin, Dapsone, and Clofazimine control
curves `(d1Opt, d2Opt, d3Opt)` and an optimal state trajectory `xOpt` minimizing
`costFunctional w T` across all admissible three-drug regimens with nonnegative population
trajectories on `[0, T]`. -/
theorem exists_stateConstrainedOptimalDrugRegimen {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ (d1Opt d2Opt : ℝ → Fin 3 → ℝ) (d3Opt : ℝ → Fin 2 → ℝ) (xOpt : ℝ → State),
      IsStateConstrainedOptimalProcess p w T dMax x0 xOpt
        (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ∧
      ∀ (d1 d2 : ℝ → Fin 3 → ℝ) (d3 : ℝ → Fin 2 → ℝ) (xTraj : ℝ → State),
        (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) ∈ admissibleControls T dMax →
        IsStateTrajectory p T x0 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) xTraj →
        IsNonnegPopTrajectory T xTraj →
        costFunctional w T xOpt (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ≤
          costFunctional w T xTraj (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) := by
  obtain ⟨xOpt, dOpt, hOpt⟩ := exists_stateConstrainedOptimalProcess hp hw hT hdMax hx0_nn
  refine ⟨fun t ↦ rifampinControl (dOpt t), fun t ↦ dapsoneControl (dOpt t),
    fun t ↦ clofazimineControl (dOpt t), xOpt, ?_, ?_⟩
  · simpa only [controlOfDrugs_drugs] using hOpt
  · intro d1 d2 d3 xTraj hd hx hpop
    simpa only [controlOfDrugs_drugs] using
      hOpt.2.2.2 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) hd xTraj hx hpop

/-- **Unconstrained optimal three-drug regimen `(D_1^*, D_2^*, D_3^*)` under the
replication-inhibition cap:** under `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, there exist
Rifampin, Dapsone, and Clofazimine control curves `(d1Opt, d2Opt, d3Opt)` and a nonnegative-
population optimal state trajectory `xOpt` minimizing `costFunctional w T` across all admissible
three-drug regimens `(d1, d2, d3)` on `[0, T]`, and every admissible three-drug regimen admits a
unique global Carathéodory state trajectory on `[0, T]`. -/
theorem exists_optimalDrugRegimen_of_cap {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ (d1Opt d2Opt : ℝ → Fin 3 → ℝ) (d3Opt : ℝ → Fin 2 → ℝ) (xOpt : ℝ → State),
      IsOptimalProcess p w T dMax x0 xOpt
        (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ∧
      IsNonnegPopTrajectory T xOpt ∧
      ∀ (d1 d2 : ℝ → Fin 3 → ℝ) (d3 : ℝ → Fin 2 → ℝ),
        (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) ∈ admissibleControls T dMax →
        ∃ xTraj : ℝ → State,
          IsStateTrajectory p T x0 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) xTraj ∧
          IsNonnegPopTrajectory T xTraj ∧
          costFunctional w T xOpt (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ≤
            costFunctional w T xTraj (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) := by
  obtain ⟨xOpt, dOpt, hOpt, hpopOpt⟩ :=
    exists_optimalProcess_of_cap hp hw hT hdMax hcap hx0_nn
  refine ⟨fun t ↦ rifampinControl (dOpt t), fun t ↦ dapsoneControl (dOpt t),
    fun t ↦ clofazimineControl (dOpt t), xOpt, ?_, hpopOpt, ?_⟩
  · simpa only [controlOfDrugs_drugs] using hOpt
  · intro d1 d2 d3 hd
    obtain ⟨xTraj, hx, hpop, _⟩ := existsUnique_stateTrajectory hp hT hdMax hcap hx0_nn hd
    refine ⟨xTraj, hx, hpop, ?_⟩
    simpa only [controlOfDrugs_drugs] using
      hOpt.2.2 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) hd xTraj hx

/-- **Optimal three-drug regimen `(D_1^*, D_2^*, D_3^*)` with strictly positive populations:**
when `(S_0, I_0, B_0) > 0` and `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, there exists an optimal
three-drug regimen `(d1Opt, d2Opt, d3Opt)` whose state trajectory maintains strictly positive
populations `(S, I, B)` on `[0, T]`. -/
theorem exists_optimalDrugRegimen_pos_populations_of_cap {p : LepraParams} (hp : p.HasNonnegRates)
    {w : CostWeights} (hw : w.HasNonneg) {T : ℝ} (hT : 0 ≤ T)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_pos : 0 < x0 idxS ∧ 0 < x0 idxI ∧ 0 < x0 idxB) :
    ∃ (d1Opt d2Opt : ℝ → Fin 3 → ℝ) (d3Opt : ℝ → Fin 2 → ℝ) (xOpt : ℝ → State),
      IsOptimalProcess p w T dMax x0 xOpt
        (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ∧
      (∀ t ∈ Icc 0 T, 0 < xOpt t idxS ∧ 0 < xOpt t idxI ∧ 0 < xOpt t idxB) ∧
      ∀ (d1 d2 : ℝ → Fin 3 → ℝ) (d3 : ℝ → Fin 2 → ℝ) (xTraj : ℝ → State),
        (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) ∈ admissibleControls T dMax →
        IsStateTrajectory p T x0 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) xTraj →
        costFunctional w T xOpt (fun t ↦ controlOfDrugs (d1Opt t) (d2Opt t) (d3Opt t)) ≤
          costFunctional w T xTraj (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) := by
  obtain ⟨xOpt, dOpt, hOpt, hposOpt⟩ :=
    exists_optimalProcess_pos_populations_of_cap hp hw hT hdMax hcap hx0_pos
  refine ⟨fun t ↦ rifampinControl (dOpt t), fun t ↦ dapsoneControl (dOpt t),
    fun t ↦ clofazimineControl (dOpt t), xOpt, ?_, hposOpt, ?_⟩
  · simpa only [controlOfDrugs_drugs] using hOpt
  · intro d1 d2 d3 xTraj hd hx
    simpa only [controlOfDrugs_drugs] using
      hOpt.2.2 (fun t ↦ controlOfDrugs (d1 t) (d2 t) (d3 t)) hd xTraj hx

/-! ### Concrete clinical and model-validation instantiations -/

/-- **100-day clinical state-constrained optimal MDT regimen:** for `clinicalParams`,
`clinicalWeights`, `T = 100`, `clinicalInitState`, and any nonnegative dosage bound `dMax ≥ 0`,
there exists a state-constrained optimal process `(xOpt, dOpt)`. -/
theorem exists_clinical_stateConstrainedOptimalProcess {dMax : Control}
    (hdMax : ∀ k, 0 ≤ dMax k) :
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      IsStateConstrainedOptimalProcess clinicalParams clinicalWeights 100 dMax
        clinicalInitState xOpt dOpt :=
  exists_stateConstrainedOptimalProcess hasPosParams_clinicalParams.hasNonnegRates
    hasPos_clinicalWeights.hasNonneg (by norm_num : (0 : ℝ) ≤ 100) hdMax
    ⟨(pos_clinicalInitState idxS).le, (pos_clinicalInitState idxI).le,
      (pos_clinicalInitState idxB).le⟩

/-- **Closed uncapped 100-day clinical state-constrained optimal MDT witness:** on
`clinicalParams`, `clinicalWeights`, `T = 100`, `clinicalInitState`, and the large dosage box
`dMax = fun _ ↦ 10` strictly exceeding the replication-inhibition cap
(`clinicalParams.alpha < (dMax ctrlD23)^2 + dMax ctrlD33`), a state-constrained optimal process
exists unconditionally. -/
theorem exists_clinical_stateConstrainedOptimalProcess_uncapped :
    let dMax : Control := fun _ ↦ 10
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      (∀ k, 0 < dMax k) ∧
      clinicalParams.alpha < (dMax ctrlD23) ^ 2 + dMax ctrlD33 ∧
      IsStateConstrainedOptimalProcess clinicalParams clinicalWeights 100 dMax
        clinicalInitState xOpt dOpt := by
  intro dMax
  obtain ⟨xOpt, dOpt, hOpt⟩ :=
    exists_clinical_stateConstrainedOptimalProcess (dMax := dMax) fun _ ↦ by norm_num [dMax]
  have hα : clinicalParams.alpha = 0.2 := rfl
  exact ⟨xOpt, dOpt, fun _ ↦ by norm_num [dMax], by rw [hα]; norm_num [dMax], hOpt⟩

/-- **Closed capped 100-day clinical optimal MDT witness with strict population positivity:** on
`clinicalParams`, `clinicalWeights`, `T = 100`, `clinicalInitState`, and the strictly positive
dosage bound `mkControl 1 1 1 1 1 (1 / 5) 1 (3 / 20)` satisfying
`(dMax ctrlD23)^2 + dMax ctrlD33 = 19 / 100 ≤ 1 / 5 = clinicalParams.alpha`, an unconstrained
optimal process `(xOpt, dOpt)` exists and maintains strictly positive populations `(S, I, B)` on
`[0, 100]`. -/
theorem exists_clinical_optimalProcess_capped :
    let dMax : Control := mkControl 1 1 1 1 1 (1 / 5) 1 (3 / 20)
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      (∀ k, 0 < dMax k) ∧
      (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ clinicalParams.alpha ∧
      IsOptimalProcess clinicalParams clinicalWeights 100 dMax clinicalInitState xOpt dOpt ∧
      ∀ t ∈ Icc 0 100, 0 < xOpt t idxS ∧ 0 < xOpt t idxI ∧ 0 < xOpt t idxB := by
  intro dMax
  have hdMax_pos : ∀ k, 0 < dMax k := fun k ↦ by
    dsimp only [dMax]; rw [mkControl_def]; fin_cases k <;> norm_num
  have hα : clinicalParams.alpha = 0.2 := rfl
  have hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ clinicalParams.alpha := by
    rw [hα]; dsimp only [dMax]; rw [mkControl_ctrlD23, mkControl_ctrlD33]; norm_num
  obtain ⟨xOpt, dOpt, hOpt, hpos⟩ := exists_optimalProcess_pos_populations_of_cap
    hasPosParams_clinicalParams.hasNonnegRates hasPos_clinicalWeights.hasNonneg
    (by norm_num : (0 : ℝ) ≤ 100) (fun k ↦ (hdMax_pos k).le) hcap
    ⟨pos_clinicalInitState idxS, pos_clinicalInitState idxI, pos_clinicalInitState idxB⟩
  exact ⟨xOpt, dOpt, hdMax_pos, hcap, hOpt, hpos⟩

/-- **Closed 14-day literature-parameter (`table1Params`) optimal MDT witness:** on `table1Params`,
`clinicalWeights`, `T = 14`, `validationInitState`, and the strictly positive dosage bound
`mkControl 1 1 1 1 1 (1 / 5) 1 (1 / 50)` satisfying
`(dMax ctrlD23)^2 + dMax ctrlD33 = 0.06 ≤ 0.063 = table1Params.alpha`, an unconstrained optimal
process `(xOpt, dOpt)` exists with nonnegative population trajectory on `[0, 14]`. -/
theorem exists_table1_validation_optimalProcess_capped :
    let dMax : Control := mkControl 1 1 1 1 1 (1 / 5) 1 (1 / 50)
    ∃ (xOpt : ℝ → State) (dOpt : ℝ → Control),
      (∀ k, 0 < dMax k) ∧
      (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ table1Params.alpha ∧
      IsOptimalProcess table1Params clinicalWeights 14 dMax validationInitState xOpt dOpt ∧
      IsNonnegPopTrajectory 14 xOpt := by
  intro dMax
  have hdMax_pos : ∀ k, 0 < dMax k := fun k ↦ by
    dsimp only [dMax]; rw [mkControl_def]; fin_cases k <;> norm_num
  have hα : table1Params.alpha = 0.0630 := rfl
  have hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ table1Params.alpha := by
    rw [hα]; dsimp only [dMax]; rw [mkControl_ctrlD23, mkControl_ctrlD33]; norm_num
  obtain ⟨xOpt, dOpt, hOpt, hpop⟩ := exists_optimalProcess_of_cap
    hasPosParams_table1Params.hasNonnegRates hasPos_clinicalWeights.hasNonneg
    (by norm_num : (0 : ℝ) ≤ 14) (fun k ↦ (hdMax_pos k).le) hcap
    ⟨nonneg_validationInitState idxS, nonneg_validationInitState idxI,
      nonneg_validationInitState idxB⟩
  exact ⟨xOpt, dOpt, hdMax_pos, hcap, hOpt, hpop⟩

end Papers.arxiv_2306_01427
