module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.ImplicitBiasOps
public import Papers.arxiv_2312_16143.ImplicitBias
public import Papers.arxiv_2312_16143.SpectralBias
public import Papers.arxiv_2312_16143.SaddlesAndExamples

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Practical Shallow Linear Network Setting (Section 21 / `section:setting_plots`)

This module formalizes the motivating shallow linear network setting of Section 21
(`section:setting_plots` and §4) in Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`):

- **Landscape and minima**: `plotData = {0, 1, 2}`, `plotTarget = ![1, 2, 0]`, and
  `plotLoss z θ = (θ 0 * θ 1 - plotTarget z)^2` on `EuclideanSpace ℝ (Fin 2)` give
  `batchLoss plotLoss plotData θ = (θ 0 * θ 1 - 1)^2 + 2/3`, with positive-loss global-minimum
  hyperbola `{θ | θ 0 * θ 1 = 1}` and unique lowest-norm global minima `±!₂[1, 1]`,
- **Coincident regularization properties**: along the manifold `{θ | θ 0 * θ 1 = 1}`, every point
  is stationary (`∇L = 0`), the Hessian trace `2 ‖θ‖²` and gradient variance `(8/3) ‖θ‖²` are
  minimized uniquely at `±!₂[1, 1]`, and the tangential component of `biasMainSum` vanishes
  identically at `±!₂[1, 1]` for all `(η, k)`,
- **Joint non-vacuity (`section21_joint_nonvacuity`)**: concrete `C^∞` instantiation verifying
  every hypothesis of `theo_SGD_bias_eta`, `theo_intro`, `theo_SGD_bias`, and
  `theo_SGD_bias_stationary` simultaneously on this non-quadratic loss at `θ = !₂[1, 1]`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-! ### Shallow linear network landscape and properties (`section:setting_plots`) -/

section Section21

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def p0 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def p1 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

private noncomputable def A00 : E2 →L[ℝ] E2 := p0.smulRight !₂[(1 : ℝ), 0]
private noncomputable def A01 : E2 →L[ℝ] E2 :=
  p1.smulRight !₂[(1 : ℝ), 0] + p0.smulRight !₂[(0 : ℝ), 1]
private noncomputable def A11 : E2 →L[ℝ] E2 := p1.smulRight !₂[(0 : ℝ), 1]

/-- Three-point dataset index set `D = {0, 1, 2}` for `section:setting_plots`. -/
def plotData : Finset ℕ := {0, 1, 2}

/-- Defining formula for `plotData`. -/
theorem plotData_def : plotData = {0, 1, 2} := rfl

/-- Cardinality of `plotData`. -/
theorem plotData_card : plotData.card = 3 := by decide

/-- Scalar response targets `(1, 2, 0)` on `plotData`. -/
def plotTarget (z : ℕ) : ℝ :=
  if z = 0 then 1 else if z = 1 then 2 else 0

/-- Defining formula for `plotTarget`. -/
theorem plotTarget_def (z : ℕ) :
    plotTarget z = if z = 0 then 1 else if z = 1 then 2 else 0 := rfl

/-- Per-sample MSE loss `(θ₀ θ₁ - y z)²` for the 1-hidden-neuron linear network
`f(θ, 1) = θ₀ θ₁`. -/
def plotLoss (z : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (θ 0 * θ 1 - plotTarget z) ^ 2

/-- Defining formula for `plotLoss`. -/
theorem plotLoss_def (z : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    plotLoss z θ = (θ 0 * θ 1 - plotTarget z) ^ 2 := rfl

private noncomputable def plotHop (z : ℕ) (θ : E2) : E2 →L[ℝ] E2 :=
  (2 * p1 θ ^ 2) • A00 + (2 * (2 * p0 θ * p1 θ - plotTarget z)) • A01 + (2 * p0 θ ^ 2) • A11

private theorem norm_p0_le_one : ‖p0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h0 : |v 0| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 0 : ‖v 0‖ ≤ ‖v‖)
    simpa [p0, PiLp.proj_apply, Real.norm_eq_abs] using h0

private theorem norm_p1_le_one : ‖p1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h1 : |v 1| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 1 : ‖v 1‖ ≤ ‖v‖)
    simpa [p1, PiLp.proj_apply, Real.norm_eq_abs] using h1

private theorem norm_A00_le_one : ‖A00‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h0 : |v 0| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 0 : ‖v 0‖ ≤ ‖v‖)
    have hA : ‖A00 v‖ = |v 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [A00, p0, PiLp.proj_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    exact (hA.le.trans h0).trans_eq (one_mul _).symm

private theorem norm_A11_le_one : ‖A11‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h1 : |v 1| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 1 : ‖v 1‖ ≤ ‖v‖)
    have hA : ‖A11 v‖ = |v 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [A11, p1, PiLp.proj_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    exact (hA.le.trans h1).trans_eq (one_mul _).symm

private theorem norm_A01_le_one : ‖A01‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have hA : ‖A01 v‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A01, p0, p1, PiLp.proj_apply, add_comm]
    linarith

private theorem plotHop_apply (z : ℕ) (θ v : E2) :
    plotHop z θ v =
      !₂[2 * θ 1 ^ 2 * v 0 + 2 * (2 * θ 0 * θ 1 - plotTarget z) * v 1,
        2 * (2 * θ 0 * θ 1 - plotTarget z) * v 0 + 2 * θ 0 ^ 2 * v 1] := by
  ext i
  fin_cases i <;>
    simp [plotHop, A00, A01, A11, p0, p1, PiLp.proj_apply]

/-- Exact closed form of the full-batch loss in `section:setting_plots`:
`3 * batchLoss plotLoss plotData θ = (θ₀ θ₁ - 1)^2 + (θ₀ θ₁ - 2)^2 + (θ₀ θ₁)^2` and
`batchLoss plotLoss plotData θ = (θ₀ θ₁ - 1)^2 + 2/3`. -/
theorem batchLoss_plotLoss_eq (θ : EuclideanSpace ℝ (Fin 2)) :
    batchLoss plotLoss plotData θ = (θ 0 * θ 1 - 1) ^ 2 + 2 / 3 ∧
      3 * batchLoss plotLoss plotData θ =
        (θ 0 * θ 1 - 1) ^ 2 + (θ 0 * θ 1 - 2) ^ 2 + (θ 0 * θ 1) ^ 2 := by
  have hsum : 3 * batchLoss plotLoss plotData θ =
      (θ 0 * θ 1 - 1) ^ 2 + (θ 0 * θ 1 - 2) ^ 2 + (θ 0 * θ 1) ^ 2 := by
    rw [batchLoss_def, empAvg_def, plotData_card, plotData_def]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [plotLoss_def, plotTarget_def]
    ring
  refine ⟨by linarith, hsum⟩

/-- Global-minimum manifold and positive minimum loss (`2/3 > 0`) for `section:setting_plots`. -/
theorem plotLoss_global_min_manifold (θ : EuclideanSpace ℝ (Fin 2)) :
    2 / 3 ≤ batchLoss plotLoss plotData θ ∧
      (batchLoss plotLoss plotData θ = 2 / 3 ↔ θ 0 * θ 1 = 1) := by
  rw [(batchLoss_plotLoss_eq θ).1]
  refine ⟨by linarith [sq_nonneg (θ 0 * θ 1 - 1)], ?_⟩
  constructor
  · intro h
    have hsq : (θ 0 * θ 1 - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    rw [h]
    norm_num

/-- Minimum-norm characterization on the global-minimum hyperbola `θ₀ θ₁ = 1`:
`‖θ‖² ≥ 2 = ‖±!₂[1, 1]‖²`, with equality iff `θ = !₂[1, 1]` or `θ = !₂[-1, -1]`. -/
theorem plotLoss_min_norm_global_min (θ : EuclideanSpace ℝ (Fin 2)) (hmin : θ 0 * θ 1 = 1) :
    2 ≤ ‖θ‖ ^ 2 ∧
      ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ∧
      ‖(!₂[(-1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ∧
      (‖θ‖ ^ 2 = 2 ↔ θ = !₂[1, 1] ∨ θ = !₂[-1, -1]) := by
  have hnorm_sq : ∀ x : E2, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hn1 : ‖(!₂[(1 : ℝ), 1] : E2)‖ ^ 2 = 2 := by rw [hnorm_sq]; norm_num
  have hn2 : ‖(!₂[(-1 : ℝ), -1] : E2)‖ ^ 2 = 2 := by rw [hnorm_sq]; norm_num
  have hdecomp : ‖θ‖ ^ 2 = (θ 0 - θ 1) ^ 2 + 2 := by
    rw [hnorm_sq]
    nlinarith [hmin]
  refine ⟨by linarith [sq_nonneg (θ 0 - θ 1)], hn1, hn2, ?_⟩
  constructor
  · intro h
    have hsub : θ 0 - θ 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have heq : θ 0 = θ 1 := sub_eq_zero.mp hsub
    have hsq : θ 0 ^ 2 = 1 := by nlinarith [hmin, heq]
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · left; ext i; fin_cases i
      · exact h0
      · exact heq.symm.trans h0
    · right; ext i; fin_cases i
      · exact h0
      · exact heq.symm.trans h0
  · intro h
    rcases h with rfl | rfl <;> [exact hn1; exact hn2]

/-- Smoothness of `plotLoss z` (`ContDiff ℝ 3`). -/
theorem plotLoss_contDiff (z : ℕ) : ContDiff ℝ 3 (plotLoss z) := by
  have heq : plotLoss z = fun θ => (p0 θ * p1 θ - plotTarget z) ^ 2 := funext fun θ => rfl
  rw [heq]
  exact (((p0.contDiff.mul p1.contDiff).sub contDiff_const).pow 2).of_le le_top

/-- Exact gradient of `plotLoss z` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem plotLoss_gradient (z : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (plotLoss z) θ = (2 * (θ 0 * θ 1 - plotTarget z)) • !₂[θ 1, θ 0] := by
  have hd0 := p0.hasFDerivAt (x := θ)
  have hd1 := p1.hasFDerivAt (x := θ)
  have hq : HasFDerivAt (fun x => p0 x * p1 x - plotTarget z) (p1 θ • p0 + p0 θ • p1) θ := by
    convert (hd0.fun_mul hd1).sub_const (plotTarget z) using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsq : HasFDerivAt (plotLoss z)
      ((2 * (θ 0 * θ 1 - plotTarget z)) • (p1 θ • p0 + p0 θ • p1)) θ := by
    have h := hq.fun_mul hq
    convert h using 1
    · ext x; simp [plotLoss_def, p0, p1, PiLp.proj_apply, sq]
    · ext v; simp only [add_apply, smul_apply, p0, p1, PiLp.proj_apply, smul_eq_mul]; ring
  have hgr : HasGradientAt (plotLoss z) ((2 * (θ 0 * θ 1 - plotTarget z)) • !₂[θ 1, θ 0]) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hsq using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, add_apply, smul_apply,
      p0, p1, PiLp.proj_apply]
    norm_num [Fin.isValue]
    ring
  exact hgr.gradient

/-- Exact gradient of the full-batch loss `batchLoss plotLoss plotData`. -/
theorem batchLoss_plotLoss_gradient (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (batchLoss plotLoss plotData) θ = (2 * (θ 0 * θ 1 - 1)) • !₂[θ 1, θ 0] := by
  rw [gradient_batchLoss plotLoss plotData θ fun z _ =>
    (plotLoss_contDiff z).differentiable (by norm_num) θ]
  simp_rw [plotLoss_gradient _ θ]
  rw [empAvg_def, plotData_card, plotData_def]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [plotTarget_def]
  ext i
  fin_cases i <;> simp <;> ring

private theorem plotLoss_hessian_eq (z : ℕ) (θ : E2) :
    hessianOperator (plotLoss z) θ = plotHop z θ := by
  have hd0 := p0.hasFDerivAt (x := θ)
  have hd1 := p1.hasFDerivAt (x := θ)
  have hg_eq : gradient (plotLoss z) = fun x =>
      (2 * (p0 x * p1 x - plotTarget z) * p1 x) • !₂[(1 : ℝ), 0] +
        (2 * (p0 x * p1 x - plotTarget z) * p0 x) • !₂[(0 : ℝ), 1] := by
    ext x i
    rw [plotLoss_gradient]
    fin_cases i <;> simp [p0, p1, PiLp.proj_apply]
  have hq : HasFDerivAt (fun x => p0 x * p1 x - plotTarget z) (p1 θ • p0 + p0 θ • p1) θ := by
    convert (hd0.fun_mul hd1).sub_const (plotTarget z) using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hc0 : HasFDerivAt (fun x => 2 * (p0 x * p1 x - plotTarget z) * p1 x)
      ((2 * p1 θ ^ 2) • p0 + (2 * (2 * p0 θ * p1 θ - plotTarget z)) • p1) θ := by
    have h := (hq.const_mul 2).fun_mul hd1
    convert h using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun x => 2 * (p0 x * p1 x - plotTarget z) * p0 x)
      ((2 * (2 * p0 θ * p1 θ - plotTarget z)) • p0 + (2 * p0 θ ^ 2) • p1) θ := by
    have h := (hq.const_mul 2).fun_mul hd0
    convert h using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hfd : HasFDerivAt (gradient (plotLoss z)) (plotHop z θ) θ := by
    rw [hg_eq]
    convert (hc0.smul_const (!₂[(1 : ℝ), 0] : E2)).fun_add
      (hc1.smul_const (!₂[(0 : ℝ), 1] : E2)) using 1
    ext v i
    fin_cases i <;>
      simp [plotHop, A00, A01, A11, p0, p1, PiLp.proj_apply]
  rw [← fderiv_gradient, hfd.fderiv]

/-- Pointwise evaluation of `hessianOperator (plotLoss z) θ v`. -/
theorem plotLoss_hessian_apply (z : ℕ) (θ v : EuclideanSpace ℝ (Fin 2)) :
    hessianOperator (plotLoss z) θ v =
      !₂[2 * θ 1 ^ 2 * v 0 + 2 * (2 * θ 0 * θ 1 - plotTarget z) * v 1,
        2 * (2 * θ 0 * θ 1 - plotTarget z) * v 0 + 2 * θ 0 ^ 2 * v 1] := by
  rw [plotLoss_hessian_eq, plotHop_apply]

/-- Pointwise evaluation of `hessianOperator (batchLoss plotLoss plotData) θ v`. -/
theorem batchLoss_plotLoss_hessian_apply (θ v : EuclideanSpace ℝ (Fin 2)) :
    hessianOperator (batchLoss plotLoss plotData) θ v =
      !₂[2 * θ 1 ^ 2 * v 0 + 2 * (2 * θ 0 * θ 1 - 1) * v 1,
        2 * (2 * θ 0 * θ 1 - 1) * v 0 + 2 * θ 0 ^ 2 * v 1] := by
  rw [hessian_batchLoss plotLoss plotData θ
    fun z _ => (plotLoss_contDiff z).contDiffAt.of_le (by norm_num)]
  simp only [empAvg_def, smul_apply, FunLike.coe_sum, Finset.sum_apply, plotData_def]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp_rw [plotLoss_hessian_apply, plotTarget_def]
  ext i
  fin_cases i <;> simp <;> ring

private theorem iteratedFDeriv_two_gradient_plotLoss_norm_le (z : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ 2 (gradient (plotLoss z)) x‖ ≤ 16 * ‖x‖ := by
  have hd0 := p0.hasFDerivAt (x := x)
  have hd1 := p1.hasFDerivAt (x := x)
  have hc0 : HasFDerivAt (fun y => 2 * p1 y ^ 2) ((4 * p1 x) • p1) x := by
    have h := (hd1.fun_mul hd1).const_mul 2
    convert h using 1
    · ext y; ring
    · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun y => 2 * (2 * p0 y * p1 y - plotTarget z))
      ((4 * p1 x) • p0 + (4 * p0 x) • p1) x := by
    have h := (((hd0.const_mul 2).fun_mul hd1).sub_const (plotTarget z)).const_mul 2
    convert h using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hc2 : HasFDerivAt (fun y => 2 * p0 y ^ 2) ((4 * p0 x) • p0) x := by
    have h := (hd0.fun_mul hd0).const_mul 2
    convert h using 1
    · ext y; ring
    · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  let D2 : E2 →L[ℝ] E2 →L[ℝ] E2 :=
    ((4 * p1 x) • p1).smulRight A00 +
      ((4 * p1 x) • p0 + (4 * p0 x) • p1).smulRight A01 +
      ((4 * p0 x) • p0).smulRight A11
  have hfd_H : HasFDerivAt (hessianOperator (plotLoss z)) D2 x := by
    rw [show hessianOperator (plotLoss z) = plotHop z from funext (plotLoss_hessian_eq z)]
    exact ((hc0.smul_const A00).fun_add (hc1.smul_const A01)).fun_add (hc2.smul_const A11)
  have hx0 : |p0 x| ≤ ‖x‖ := by
    simpa [p0, PiLp.proj_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := 2) x 0 : ‖x 0‖ ≤ ‖x‖)
  have hx1 : |p1 x| ≤ ‖x‖ := by
    simpa [p1, PiLp.proj_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := 2) x 1 : ‖x 1‖ ≤ ‖x‖)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_two_apply]
  have hfd_eq : fderiv ℝ (fderiv ℝ (gradient (plotLoss z))) x = D2 := by
    rw [show fderiv ℝ (gradient (plotLoss z)) = hessianOperator (plotLoss z) from
      funext (fderiv_gradient (plotLoss z)), hfd_H.fderiv]
  rw [hfd_eq, Fin.prod_univ_two]
  have hD2_bd : ∀ u : E2, ‖D2 u‖ ≤ 16 * ‖x‖ * ‖u‖ := fun u => by
    have hu0 : |p0 u| ≤ ‖u‖ := by
      rw [← Real.norm_eq_abs]
      exact (p0.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) norm_p0_le_one)
    have hu1 : |p1 u| ≤ ‖u‖ := by
      rw [← Real.norm_eq_abs]
      exact (p1.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) norm_p1_le_one)
    have ht0 : ‖(((4 * p1 x) • p1).smulRight A00) u‖ ≤ 4 * ‖x‖ * ‖u‖ := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, smul_apply, smul_eq_mul,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |p1 x| * |p1 u| * ‖A00‖
          ≤ 4 * ‖x‖ * ‖u‖ * 1 := by gcongr; exact norm_A00_le_one
        _ = 4 * ‖x‖ * ‖u‖ := by ring
    have ht1 : ‖((((4 * p1 x) • p0 + (4 * p0 x) • p1).smulRight A01) u)‖ ≤ 8 * ‖x‖ * ‖u‖ := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
      have hsc : |4 * p1 x * p0 u + 4 * p0 x * p1 u| ≤ 8 * ‖x‖ * ‖u‖ := by
        calc |4 * p1 x * p0 u + 4 * p0 x * p1 u|
            ≤ |4 * p1 x * p0 u| + |4 * p0 x * p1 u| := abs_add_le _ _
          _ = 4 * |p1 x| * |p0 u| + 4 * |p0 x| * |p1 u| := by simp [abs_mul]
          _ ≤ 4 * ‖x‖ * ‖u‖ + 4 * ‖x‖ * ‖u‖ := by gcongr
          _ = 8 * ‖x‖ * ‖u‖ := by ring
      calc |4 * p1 x * p0 u + 4 * p0 x * p1 u| * ‖A01‖
          ≤ (8 * ‖x‖ * ‖u‖) * 1 := by gcongr; exact norm_A01_le_one
        _ = 8 * ‖x‖ * ‖u‖ := by ring
    have ht2 : ‖(((4 * p0 x) • p0).smulRight A11) u‖ ≤ 4 * ‖x‖ * ‖u‖ := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, smul_apply, smul_eq_mul,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |p0 x| * |p0 u| * ‖A11‖
          ≤ 4 * ‖x‖ * ‖u‖ * 1 := by gcongr; exact norm_A11_le_one
        _ = 4 * ‖x‖ * ‖u‖ := by ring
    dsimp only [D2]
    rw [add_apply, add_apply]
    calc ‖(((4 * p1 x) • p1).smulRight A00) u +
            ((((4 * p1 x) • p0 + (4 * p0 x) • p1).smulRight A01) u) +
            (((4 * p0 x) • p0).smulRight A11) u‖
        ≤ ‖(((4 * p1 x) • p1).smulRight A00) u +
            ((((4 * p1 x) • p0 + (4 * p0 x) • p1).smulRight A01) u)‖ +
          ‖(((4 * p0 x) • p0).smulRight A11) u‖ := norm_add_le _ _
      _ ≤ ‖(((4 * p1 x) • p1).smulRight A00) u‖ +
          ‖((((4 * p1 x) • p0 + (4 * p0 x) • p1).smulRight A01) u)‖ +
          ‖(((4 * p0 x) • p0).smulRight A11) u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 4 * ‖x‖ * ‖u‖ + 8 * ‖x‖ * ‖u‖ + 4 * ‖x‖ * ‖u‖ := add_le_add (add_le_add ht0 ht1) ht2
      _ = 16 * ‖x‖ * ‖u‖ := by ring
  calc ‖(D2 (m 0)) (m 1)‖
      ≤ ‖D2 (m 0)‖ * ‖m 1‖ := (D2 (m 0)).le_opNorm (m 1)
    _ ≤ (16 * ‖x‖ * ‖m 0‖) * ‖m 1‖ := mul_le_mul_of_nonneg_right (hD2_bd (m 0)) (norm_nonneg _)
    _ = 16 * ‖x‖ * (‖m 0‖ * ‖m 1‖) := by ring

/-- Coincidence of stationarity, minimum Hessian trace (`4`), minimum gradient variance (`16/3`),
and vanishing tangential regularizer at `±!₂[1, 1]` along `{θ | θ₀ θ₁ = 1}`, together with
the initialization `!₂[1, 6]` from `section:setting_plots`. -/
theorem section21_manifold_and_init_properties (η : ℝ) (k : ℕ) :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 6]
    batchLoss plotLoss plotData θ₀ = 77 / 3 ∧
      ‖θ₀‖ ^ 2 = 37 ∧
      gradient (batchLoss plotLoss plotData) θ₀ ≠ 0 ∧
      (∀ θ : EuclideanSpace ℝ (Fin 2), θ 0 * θ 1 = 1 →
        gradient (batchLoss plotLoss plotData) θ = 0 ∧
        (⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[1, 0], !₂[1, 0]⟫ +
          ⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[0, 1], !₂[0, 1]⟫ = 2 * ‖θ‖ ^ 2 ∧
          4 ≤ 2 * ‖θ‖ ^ 2) ∧
        (empAvg plotData (fun z =>
            ‖gradient (plotLoss z) θ - gradient (batchLoss plotLoss plotData) θ‖ ^ 2) =
          (8 / 3 : ℝ) * ‖θ‖ ^ 2 ∧ 16 / 3 ≤ (8 / 3 : ℝ) * ‖θ‖ ^ 2) ∧
        biasMainSum plotLoss η plotData 2 θ = -((4 / 3 : ℝ) * η ^ 2) • θ ∧
        ⟪biasMainSum plotLoss η plotData 2 θ, !₂[θ 0, -θ 1]⟫ =
          -((4 / 3 : ℝ) * η ^ 2) * (θ 0 ^ 2 - θ 1 ^ 2)) ∧
      ⟪biasMainSum plotLoss η plotData k !₂[1, 1], !₂[1, -1]⟫ = 0 := by
  intro θ₀
  have hnorm_sq : ∀ x : E2, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hinit_loss : batchLoss plotLoss plotData θ₀ = 77 / 3 := by
    rw [(batchLoss_plotLoss_eq θ₀).1]
    simp [θ₀]; norm_num
  have hinit_norm : ‖θ₀‖ ^ 2 = 37 := by
    rw [hnorm_sq]; simp [θ₀]; norm_num
  have hinit_grad : gradient (batchLoss plotLoss plotData) θ₀ ≠ 0 := by
    rw [batchLoss_plotLoss_gradient]
    intro h
    have h0 := congrArg (fun v : E2 => v 0) h
    simp [θ₀] at h0
    norm_num at h0
  have hman : ∀ θ : E2, θ 0 * θ 1 = 1 →
      gradient (batchLoss plotLoss plotData) θ = 0 ∧
      (⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[1, 0], !₂[1, 0]⟫ +
        ⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[0, 1], !₂[0, 1]⟫ = 2 * ‖θ‖ ^ 2 ∧
        4 ≤ 2 * ‖θ‖ ^ 2) ∧
      (empAvg plotData (fun z =>
          ‖gradient (plotLoss z) θ - gradient (batchLoss plotLoss plotData) θ‖ ^ 2) =
        (8 / 3 : ℝ) * ‖θ‖ ^ 2 ∧ 16 / 3 ≤ (8 / 3 : ℝ) * ‖θ‖ ^ 2) ∧
      biasMainSum plotLoss η plotData 2 θ = -((4 / 3 : ℝ) * η ^ 2) • θ ∧
      ⟪biasMainSum plotLoss η plotData 2 θ, !₂[θ 0, -θ 1]⟫ =
        -((4 / 3 : ℝ) * η ^ 2) * (θ 0 ^ 2 - θ 1 ^ 2) := fun θ hmin => by
    have hstat : gradient (batchLoss plotLoss plotData) θ = 0 := by
      rw [batchLoss_plotLoss_gradient, hmin, sub_self, mul_zero, zero_smul]
    have hn2 : 2 ≤ ‖θ‖ ^ 2 := (plotLoss_min_norm_global_min θ hmin).1
    have htr : ⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[1, 0], !₂[1, 0]⟫ +
        ⟪hessianOperator (batchLoss plotLoss plotData) θ !₂[0, 1], !₂[0, 1]⟫ = 2 * ‖θ‖ ^ 2 := by
      rw [batchLoss_plotLoss_hessian_apply, batchLoss_plotLoss_hessian_apply,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, hnorm_sq]
      simp [RCLike.inner_apply, conj_trivial]
      ring
    have hvar : empAvg plotData (fun z =>
        ‖gradient (plotLoss z) θ - gradient (batchLoss plotLoss plotData) θ‖ ^ 2) =
        (8 / 3 : ℝ) * ‖θ‖ ^ 2 := by
      simp_rw [hstat, sub_zero, plotLoss_gradient, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hswap_norm : ‖(!₂[θ 1, θ 0] : E2)‖ ^ 2 = ‖θ‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq]; simp; ring
      simp_rw [hswap_norm, empAvg_def, plotData_card, plotData_def, smul_eq_mul]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      simp [plotTarget_def, hmin]
      ring
    have hcov_vec : empGradHessCov plotData (1 : E2 →L[ℝ] E2) plotLoss θ = (8 / 3 : ℝ) • θ := by
      rw [empGradHessCov_def, hstat]
      have hterm : ∀ z : ℕ,
          (hessianOperator (plotLoss z) θ - hessianOperator (batchLoss plotLoss plotData) θ)
            ((1 : E2 →L[ℝ] E2) (gradient (plotLoss z) θ - 0)) =
            (4 * (1 - plotTarget z) ^ 2) • θ := fun z => by
        rw [sub_zero, one_apply_eq_self, plotLoss_gradient, sub_apply, plotLoss_hessian_apply,
          batchLoss_plotLoss_hessian_apply]
        ext i
        fin_cases i <;> simp [hmin] <;> ring
      simp_rw [hterm, empAvg_def, plotData_card, plotData_def]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      simp only [plotTarget_def]
      ext i
      fin_cases i <;> simp <;> ring
    have hbias2 : biasMainSum plotLoss η plotData 2 θ = -((4 / 3 : ℝ) * η ^ 2) • θ := by
      have hS0 :
          hessWeightSum (-η • hessianOperator (batchLoss plotLoss plotData) θ) 2 0 = 1 := by
        rw [hessWeightSum_def, show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp,
          Finset.sum_singleton]
        simp
      rw [biasMainSum_def, show (2 : ℕ) - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton,
        pow_zero, one_apply_eq_self, hS0, hcov_vec, plotData_card, smul_smul, smul_smul]
      congr 1
      ring
    have htang : ⟪biasMainSum plotLoss η plotData 2 θ, !₂[θ 0, -θ 1]⟫ =
        -((4 / 3 : ℝ) * η ^ 2) * (θ 0 ^ 2 - θ 1 ^ 2) := by
      rw [hbias2, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact ⟨hstat, ⟨htr, by linarith⟩, ⟨hvar, by linarith⟩, hbias2, htang⟩
  have htang_k : ⟪biasMainSum plotLoss η plotData k !₂[1, 1], !₂[1, -1]⟫ = 0 := by
    let θ₁ : E2 := !₂[(1 : ℝ), 1]
    let v : E2 := !₂[(1 : ℝ), -1]
    let Hbar := hessianOperator (batchLoss plotLoss plotData) θ₁
    have hHv : Hbar v = 0 := by
      dsimp only [Hbar]
      rw [batchLoss_plotLoss_hessian_apply]
      ext i; fin_cases i <;> simp [θ₁, v] <;> norm_num
    have hHzv :
        ∀ z : ℕ, hessianOperator (plotLoss z) θ₁ v = (-2 * (2 - plotTarget z) + 2) • v :=
      fun z => by
      rw [plotLoss_hessian_apply]
      ext i; fin_cases i <;> simp [θ₁, v] <;> ring
    have hcomm :
        ∀ z ∈ plotData, Hbar (hessianOperator (plotLoss z) θ₁ v) = 0 := fun z _ => by
      rw [hHzv z, map_smul, hHv, smul_zero]
    have hgrad1 :
        ∀ z : ℕ, ⟪v, hessianOperator (plotLoss z) θ₁ (gradient (plotLoss z) θ₁)⟫ = 0 :=
      fun z => by
      rw [plotLoss_gradient, plotLoss_hessian_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [θ₁, v, RCLike.inner_apply, conj_trivial]
      ring
    have hstat1 : gradient (batchLoss plotLoss plotData) θ₁ = 0 := (hman θ₁ (by simp [θ₁])).1
    have hker := inner_biasMainSum_ker_repaired plotLoss η plotData k θ₁ v
      (fun z _ => (plotLoss_contDiff z).contDiffAt.of_le (by norm_num)) hstat1 hHv hcomm
    have hu0 : empAvg plotData
        (fun z => ⟪v, hessianOperator (plotLoss z) θ₁ (gradient (plotLoss z) θ₁)⟫) = 0 := by
      simp_rw [hgrad1, empAvg_def, Finset.sum_const_zero, smul_zero]
    dsimp only at hker
    rw [hu0, mul_zero] at hker
    exact hker
  exact ⟨hinit_loss, hinit_norm, hinit_grad, hman, htang_k⟩

/-- Joint non-vacuous instantiation of `theo_SGD_bias_eta`, `theo_intro`, `theo_SGD_bias`, and
`theo_SGD_bias_stationary` on the non-quadratic `C^∞` shallow linear network loss `plotLoss` at
`θ = !₂[1, 1]`, `η = 1/100`, `k = 2`, `b = 1` with `ρ = 2, M₂ = 6, M₃ = 32, G = 3`. -/
theorem section21_joint_nonvacuity :
    let θ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let η : ℝ := 1 / 100
    let k : ℕ := 2
    let b_sz : ℕ := 1
    let ρ : ℝ := 2
    let M₂ : ℝ := 6
    let M₃ : ℝ := 32
    let G : ℝ := 3
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    let hL2 : ∀ z ∈ plotData, ContDiffAt ℝ 2 (plotLoss z) θ := fun z _ =>
      (plotLoss_contDiff z).contDiffAt.of_le (by norm_num)
    let hHbar := hessian_isSymmetric (contDiffAt_batchLoss plotLoss plotData θ hL2)
    let eigb := hHbar.eigenvectorBasis hn
    let lam := hHbar.eigenvalues hn
    (1 ≤ b_sz ∧ k < plotData.card ∧ k * b_sz ≤ plotData.card) ∧
      gradient (batchLoss plotLoss plotData) θ = 0 ∧
      biasMainSum plotLoss η plotData k θ = -((4 / 30000 : ℝ)) • θ ∧
      biasMainSum plotLoss η plotData k θ ≠ 0 ∧
      ‖wrExpectation plotData k b_sz (fun B => sgdEpoch plotLoss η B θ) -
          (gdEpoch plotLoss η plotData k θ + biasMainSum plotLoss η plotData k θ)‖ ≤
        4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
          ((plotData.card : ℝ) / ((plotData.card : ℝ) - k)) ^ k *
            ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
              ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((plotData.card : ℝ) - k) ^ 2 ∧
      ∀ p : Fin 2,
        |⟪wrExpectation plotData k b_sz (fun B => sgdEpoch plotLoss η B θ) -
              gdEpoch plotLoss η plotData k θ, eigb p⟫ -
          (-((plotData.card : ℝ) - 1)⁻¹ * ∑ q : Fin 2,
            spectralWeightSum k η (lam p) (lam q) *
              ⟪gradient (fun x => empAvg plotData fun z =>
                ⟪eigb q, gradient (plotLoss z) x - gradient (batchLoss plotLoss plotData) x⟫ ^ 2)
                θ, eigb p⟫)| ≤
          4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
            ((plotData.card : ℝ) / ((plotData.card : ℝ) - k)) ^ k *
              ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
                ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((plotData.card : ℝ) - k) ^ 2 := by
  intro θ η k b_sz ρ M₂ M₃ G hn hL2 hHbar eigb lam
  have hstat : gradient (batchLoss plotLoss plotData) θ = 0 :=
    (section21_manifold_and_init_properties η k).2.2.2.1 θ (by simp [θ]) |>.1
  have hbias_val : biasMainSum plotLoss η plotData k θ = -((4 / 30000 : ℝ)) • θ := by
    have hb := (section21_manifold_and_init_properties η k).2.2.2.1 θ (by simp [θ]) |>.2.2.2.1
    rw [hb]
    norm_num [η]
  have hbias_ne : biasMainSum plotLoss η plotData k θ ≠ 0 := by
    rw [hbias_val]
    intro h
    have h0 := congrArg (fun v : E2 => v 0) h
    simp [θ] at h0
  have hL : ∀ z ∈ plotData,
      ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (plotLoss z) x := fun z _ x _ => (plotLoss_contDiff z).contDiffAt
  have hHess : ∀ z ∈ plotData, ‖hessianOperator (plotLoss z) θ‖ ≤ M₂ := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [M₂]) fun v => ?_
    rw [plotLoss_hessian_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hsq_le : ‖(!₂[2 * θ 1 ^ 2 * v 0 + 2 * (2 * θ 0 * θ 1 - plotTarget z) * v 1,
          2 * (2 * θ 0 * θ 1 - plotTarget z) * v 0 + 2 * θ 0 ^ 2 * v 1] : E2) 0‖ ^ 2 +
        ‖(!₂[2 * θ 1 ^ 2 * v 0 + 2 * (2 * θ 0 * θ 1 - plotTarget z) * v 1,
          2 * (2 * θ 0 * θ 1 - plotTarget z) * v 0 + 2 * θ 0 ^ 2 * v 1] : E2) 1‖ ^ 2 ≤
        36 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs, θ]
      dsimp only [plotData] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [plotTarget_def] <;> nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]
    calc √(_ ^ 2 + _ ^ 2)
        ≤ √(36 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := Real.sqrt_le_sqrt hsq_le
      _ = M₂ * √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq
            (by norm_num)]
  have hgrad : ∀ z ∈ plotData, ‖gradient (plotLoss z) θ‖ ≤ G := fun z hz => by
    rw [plotLoss_gradient, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, θ]
    dsimp only [plotData] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    have hsq9 :
        (2 * ((1 : ℝ) * 1 - plotTarget z) * 1) ^ 2 +
            (2 * ((1 : ℝ) * 1 - plotTarget z) * 1) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rcases hz with rfl | rfl | rfl <;> simp [plotTarget_def] <;> norm_num
    exact (Real.sqrt_le_sqrt hsq9).trans_eq (Real.sqrt_sq (by norm_num))
  have hHessB : ∀ B ∈ plotData.powersetCard b_sz,
      ‖1 - η • hessianOperator (batchLoss plotLoss B) θ‖ ≤ ρ := fun B hB => by
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    rw [show b_sz = 1 from rfl, Finset.card_eq_one] at hBcard
    obtain ⟨z, rfl⟩ := hBcard
    have hz : z ∈ plotData := hBsub (Finset.mem_singleton_self z)
    have hHz : hessianOperator (batchLoss plotLoss {z}) θ = hessianOperator (plotLoss z) θ := by
      rw [hessian_batchLoss plotLoss {z} θ
        fun w _ => (plotLoss_contDiff w).contDiffAt.of_le (by norm_num)]
      simp [empAvg_def]
    have hnm : ‖η • hessianOperator (plotLoss z) θ‖ ≤ |η| * M₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hHess z hz) (abs_nonneg _)
    rw [hHz]
    calc ‖(1 : E2 →L[ℝ] E2) - η • hessianOperator (plotLoss z) θ‖
        ≤ ‖(1 : E2 →L[ℝ] E2)‖ + ‖η • hessianOperator (plotLoss z) θ‖ := norm_sub_le _ _
      _ ≤ 1 + |η| * M₂ := add_le_add ContinuousLinearMap.norm_id_le hnm
      _ ≤ ρ := by dsimp only [η, M₂, ρ]; norm_num
  have hHessD : ‖1 - η • hessianOperator (batchLoss plotLoss plotData) θ‖ ≤ ρ := by
    have hHD : ‖hessianOperator (batchLoss plotLoss plotData) θ‖ ≤ M₂ := by
      rw [hessian_batchLoss plotLoss plotData θ
          fun z _ => (plotLoss_contDiff z).contDiffAt.of_le (by norm_num),
        empAvg_def]
      calc ‖((plotData.card : ℝ)⁻¹) • ∑ z ∈ plotData, hessianOperator (plotLoss z) θ‖
          = (plotData.card : ℝ)⁻¹ * ‖∑ z ∈ plotData, hessianOperator (plotLoss z) θ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ (plotData.card : ℝ)⁻¹ * ∑ z ∈ plotData, ‖hessianOperator (plotLoss z) θ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (plotData.card : ℝ)⁻¹ * ∑ _z ∈ plotData, M₂ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => hHess z hz) (by positivity)
        _ = M₂ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by rw [plotData_card]; norm_num), one_mul]
    have hnm : ‖η • hessianOperator (batchLoss plotLoss plotData) θ‖ ≤ |η| * M₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hHD (abs_nonneg _)
    calc ‖(1 : E2 →L[ℝ] E2) - η • hessianOperator (batchLoss plotLoss plotData) θ‖
        ≤ ‖(1 : E2 →L[ℝ] E2)‖ + ‖η • hessianOperator (batchLoss plotLoss plotData) θ‖ :=
          norm_sub_le _ _
      _ ≤ 1 + |η| * M₂ := add_le_add ContinuousLinearMap.norm_id_le hnm
      _ ≤ ρ := by dsimp only [η, M₂, ρ]; norm_num
  have hThird : ∀ z ∈ plotData,
      ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (plotLoss z)) x‖ ≤ M₃ := fun z _ x hx => by
    have hθ_lt : ‖θ‖ < 3 / 2 := by
      have hsq : ‖θ‖ ^ 2 = 2 := (plotLoss_min_norm_global_min θ (by simp [θ])).2.1
      nlinarith [norm_nonneg θ]
    have hrad : 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G = 9 / 50 := by
      rw [show k = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [η, ρ, G]
    have hx_dist : ‖x - θ‖ ≤ 9 / 50 := (mem_closedBall_iff_norm.mp hx).trans_eq hrad
    have hx_le2 : ‖x‖ ≤ 2 := by
      have htri : ‖x‖ ≤ ‖x - θ‖ + ‖θ‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - θ) θ
      linarith
    exact (iteratedFDeriv_two_gradient_plotLoss_norm_le z x).trans (by nlinarith [norm_nonneg x])
  have hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G := by
    rw [show k = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [M₃, η, ρ, G]
  have hintro := theo_intro plotLoss η plotData (k := k) (b := b_sz)
    (by decide) (by rw [plotData_card]; decide) (by rw [plotData_card]; decide) θ
    hstat (by norm_num [ρ]) (by norm_num [M₂]) (by norm_num [M₃]) (by norm_num [G])
    hL hHess hgrad hHessB hHessD hThird hsmall
  have hspec := fun p : Fin 2 => theo_SGD_bias_stationary hn plotLoss η plotData
    (k := k) (b_sz := b_sz) (by decide) (by rw [plotData_card]; decide)
    (by rw [plotData_card]; decide) θ hstat (by norm_num [ρ]) (by norm_num [M₂])
    (by norm_num [M₃]) (by norm_num [G]) hL hHess hgrad hHessB hHessD hThird hsmall p
  exact ⟨⟨by decide, by rw [plotData_card]; decide, by rw [plotData_card]; decide⟩,
    hstat, hbias_val, hbias_ne, hintro, hspec⟩

end Section21

end Papers.arxiv_2312_16143
