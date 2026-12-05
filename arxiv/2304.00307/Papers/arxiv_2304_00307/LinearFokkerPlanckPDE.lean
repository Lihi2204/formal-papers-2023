/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00307.LinearFokkerPlanck

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Fokker–Planck PDE Verification, Long-Time Equilibrium, and Lyapunov Equation

Continuation of `Papers.arxiv_2304_00307.LinearFokkerPlanck` formalizing the time and spatial
derivatives of the explicit Gaussian density, pointwise classical verification of the linear
drift–diffusion Fokker–Planck PDE (`\eqref{eq: linear diffusion}`), long-time weak and `W₂`
convergence to equilibrium, the repaired continuous Lyapunov equation, and the sign counterexample
from Section 2.2 of Colangeli, Duong, and Muntean (`error.tex`,
`arXiv:2304.00307`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace MatrixOrder Real RealInnerProductSpace

namespace Papers.arxiv_2304_00307

/-! ### 3. Time Derivatives of Mean, Covariance, Inverse Covariance, and Log-Determinant -/

section TimeDerivatives

variable {d : ℕ}

private lemma hasDerivAt_linearDiffusionMean_aux (C : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (linearDiffusionMean C μ₀) (C.toEuclideanLin (linearDiffusionMean C μ₀ t)) t := by
  open scoped Matrix.Norms.L2Operator in
  exact hasDerivAt_linearDiffusionMean_l2 C μ₀ t
where
  hasDerivAt_linearDiffusionMean_l2 (C : Matrix (Fin d) (Fin d) ℝ)
      (μ₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      HasDerivAt (linearDiffusionMean C μ₀) (C.toEuclideanLin (linearDiffusionMean C μ₀ t)) t := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
    open scoped Matrix.Norms.L2Operator in
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • C))
        (C * NormedSpace.exp (t • C)) t := hasDerivAt_exp_smul_const' C t
    open scoped Matrix.Norms.L2Operator in
    let evalCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun M ↦ M.toEuclideanLin μ₀
        map_add' := fun M N ↦ by simp
        map_smul' := fun c M ↦ by simp
        cont := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          ((continuous_id : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M).matrix_mulVec
            continuous_const) }
    refine (evalCLM.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
    change (C * NormedSpace.exp (t • C)).toEuclideanLin μ₀ =
      C.toEuclideanLin ((NormedSpace.exp (t • C)).toEuclideanLin μ₀)
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Time derivative of the linear diffusion mean:
`d/dt (exp (t • C) μ₀) = C (linearDiffusionMean C μ₀ t)`. -/
theorem hasDerivAt_linearDiffusionMean (C : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (linearDiffusionMean C μ₀) (C.toEuclideanLin (linearDiffusionMean C μ₀ t)) t :=
  hasDerivAt_linearDiffusionMean_aux C μ₀ t

section MatrixNormDerivatives

open scoped Matrix.Norms.L2Operator

private lemma continuous_exp_smul_mul_exp_smul_transpose (C D : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
    continuous_const).mul
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

/-- **Finite-horizon Lyapunov FTC identity for arbitrary `D`**:
`C * (∫₀ᵗ e^{sC} D e^{sCᵀ} ds) + (∫₀ᵗ e^{sC} D e^{sCᵀ} ds) * Cᵀ = e^{tC} D e^{tCᵀ} - D`. -/
theorem mul_integral_exp_smul_add_mul_transpose (C D : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    C * (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) +
      (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) * Cᵀ =
      NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ) - D := by
  let sylv : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun X ↦ C * X + X * Cᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
      cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }
  have hc := continuous_exp_smul_mul_exp_smul_transpose C D
  have hcomm := sylv.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose C D s)
    ((sylv.continuous.comp hc).intervalIntegrable 0 t)
  change sylv (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) = _
  rw [← hcomm]
  exact hftc.trans (by simp)

/-- Time derivative of `linearDiffusionCov` (differential Lyapunov equation):
`d/dt Σ(t) = C * Σ(t) + Σ(t) * Cᵀ + 2 • D`, holding unconditionally for all `C, D, S₀, t`. -/
theorem hasDerivAt_linearDiffusionCov (C D S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (linearDiffusionCov C D S₀)
      (C * linearDiffusionCov C D S₀ t + linearDiffusionCov C D S₀ t * Cᵀ + (2 : ℝ) • D) t := by
  have hc := continuous_exp_smul_mul_exp_smul_transpose C D
  have hsum := (Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose C S₀ t).add
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_smul (2 : ℝ))
  have heq : linearDiffusionCov C D S₀ = fun r : ℝ ↦
      NormedSpace.exp (r • C) * S₀ * NormedSpace.exp (r • Cᵀ) +
        (2 : ℝ) • ∫ s in (0 : ℝ)..r, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := rfl
  rw [heq]
  refine hsum.congr_deriv ?_
  have hftc := mul_integral_exp_smul_add_mul_transpose C D t
  have h2ftc : (2 : ℝ) • (NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ)) =
      C * ((2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) +
      ((2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) * Cᵀ +
      (2 : ℝ) • D := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hftc, smul_sub, sub_add_cancel]
  rw [h2ftc, ← heq, linearDiffusionCov_def]
  simp only [Matrix.mul_add, Matrix.add_mul]; abel

/-- Time derivative of the inverse covariance matrix `(linearDiffusionCov C D S₀ s)⁻¹` at any `t`
where `(linearDiffusionCov C D S₀ t).det ≠ 0`. -/
theorem hasDerivAt_inv_linearDiffusionCov (C D S₀ : Matrix (Fin d) (Fin d) ℝ) {t : ℝ}
    (hdet : (linearDiffusionCov C D S₀ t).det ≠ 0) :
    HasDerivAt (fun s ↦ (linearDiffusionCov C D S₀ s)⁻¹)
      (-((linearDiffusionCov C D S₀ t)⁻¹ *
        (C * linearDiffusionCov C D S₀ t + linearDiffusionCov C D S₀ t * Cᵀ + (2 : ℝ) • D) *
        (linearDiffusionCov C D S₀ t)⁻¹)) t := by
  obtain ⟨u, hu⟩ :=
    (Matrix.isUnit_iff_isUnit_det (linearDiffusionCov C D S₀ t)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t
    (hasDerivAt_linearDiffusionCov C D S₀ t) hu
  have heq : (fun s ↦ (linearDiffusionCov C D S₀ s)⁻¹) =
      Ring.inverse ∘ linearDiffusionCov C D S₀ :=
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse _
  rw [heq]
  refine hi.congr_deriv ?_
  have hinv : (↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) = (linearDiffusionCov C D S₀ t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv, Matrix.mul_assoc]

end MatrixNormDerivatives

private lemma hasDerivAt_entries_of_l2 {f : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hf : by open scoped Matrix.Norms.L2Operator in exact HasDerivAt f f' t) (i j : Fin d) :
    HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  open scoped Matrix.Norms.L2Operator in
  let e : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  open scoped Matrix.Norms.L2Operator in
  exact e.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_op_of_entries {f : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hf : ∀ i j : Fin d, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    by open scoped Matrix.Norms.Operator in exact HasDerivAt f f' t := by
  open scoped Matrix.Norms.Operator in
  let toMat : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact toMat.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hf i j)

/-- Time derivative of `s ↦ Real.log (linearDiffusionCov C D S₀ s).det` at any `t` where
`(linearDiffusionCov C D S₀ t).PosDef`:
`d/dt log det Σ(t) = 2 tr(C) + 2 tr(Σ(t)⁻¹ D)`. -/
theorem hasDerivAt_log_det_linearDiffusionCov {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) :
    HasDerivAt (fun s ↦ Real.log (linearDiffusionCov C D S₀ s).det)
      (2 * C.trace + 2 * ((linearDiffusionCov C D S₀ t)⁻¹ * D).trace) t := by
  have hderiv_op := hasDerivAt_op_of_entries
    (hasDerivAt_entries_of_l2 (hasDerivAt_linearDiffusionCov C D S₀ t))
  open scoped Matrix.Norms.Operator in
  have hcomp := (Matrix.hasFDerivAt_log_det_of_posDef hCov).comp_hasDerivAt t hderiv_op
  refine hcomp.congr_deriv ?_
  set S := linearDiffusionCov C D S₀ t
  have hdet : S.det ≠ 0 := hCov.det_pos.ne'
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet)
  have hmul' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet)
  have htr1 : (S⁻¹ * (C * S)).trace = C.trace := by
    rw [Matrix.trace_mul_comm S⁻¹ (C * S), Matrix.mul_assoc, hmul, Matrix.mul_one]
  have htr2 : (S⁻¹ * (S * Cᵀ)).trace = C.trace := by
    rw [← Matrix.mul_assoc, hmul', Matrix.one_mul, Matrix.trace_transpose]
  change (S⁻¹ * (C * S + S * Cᵀ + (2 : ℝ) • D)).trace = 2 * C.trace + 2 * (S⁻¹ * D).trace
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, htr1, htr2,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

end TimeDerivatives

/-! ### 4. Spatial Calculus and Classical Pointwise Fokker–Planck PDE -/

section SpatialAndPDE

variable {d : ℕ}

/-- Coordinate partial derivative of `f : EuclideanSpace ℝ (Fin d) → ℝ` in direction `i` at `x`. -/
def spatialPartial (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) 0

/-- Definitional expansion of `spatialPartial`. -/
theorem spatialPartial_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial f i x = deriv (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) 0 := rfl

/-- Evaluation of `spatialPartial` from an explicit `HasDerivAt` certificate along `eᵢ`. -/
theorem spatialPartial_eq_of_hasDerivAt {f : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) v 0) :
    spatialPartial f i x = v := by rw [spatialPartial_def, h.deriv]

/-- When `f` is Fréchet differentiable at `x`, `spatialPartial f i x` equals
`fderiv ℝ f x (EuclideanSpace.single i 1)`. -/
theorem spatialPartial_eq_fderiv {f : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    spatialPartial f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add x
  rw [one_smul] at hline
  exact spatialPartial_eq_of_hasDerivAt (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))

/-- Spatial divergence `∑ i, ∂ᵢ (F · i) x` of a vector field
`F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ` at `x`. -/
def spatialDiv (F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, spatialPartial (fun y ↦ F y i) i x

/-- Definitional expansion of `spatialDiv`. -/
theorem spatialDiv_def (F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x = ∑ i : Fin d, spatialPartial (fun y ↦ F y i) i x := rfl

/-- Evaluation of `spatialDiv` from coordinatewise `HasDerivAt` certificates. -/
theorem spatialDiv_eq_sum_of_hasDerivAt {F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {v : Fin d → ℝ}
    (h : ∀ i : Fin d, HasDerivAt (fun s : ℝ ↦ F (x + s • EuclideanSpace.single i 1) i) (v i) 0) :
    spatialDiv F x = ∑ i : Fin d, v i := by
  rw [spatialDiv_def]; exact Finset.sum_congr rfl fun i _ ↦ spatialPartial_eq_of_hasDerivAt (h i)

private lemma inner_single_one_left (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪EuclideanSpace.single j (1 : ℝ), w⟫ = w j := by simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma inner_single_one_right (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪w, EuclideanSpace.single j (1 : ℝ)⟫ = w j := by simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma toEuclideanLin_single_one_apply (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = M i j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma inner_toEuclideanLin_symm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, S.toEuclideanLin v⟫ = ⟪S.toEuclideanLin u, v⟫ := by
  have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) (A := S)
  rw [hS.eq] at h1
  rw [← LinearMap.adjoint_inner_left, ← h1]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma rpow_neg_half_eq_exp {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 2) = Real.exp (-1 / 2 * Real.log x) := by
  rw [Real.rpow_def_of_pos hx]; congr 1; ring

section L2DensityHelpers

open scoped Matrix.Norms.L2Operator

private lemma hasDerivAt_linearDiffusion_quadForm_time_aux {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ x : EuclideanSpace ℝ (Fin d)) :
    let V := (linearDiffusionCov C D S₀ t)⁻¹
    let y := x - linearDiffusionMean C μ₀ t
    HasDerivAt
      (fun s ↦ ⟪x - linearDiffusionMean C μ₀ s,
        (linearDiffusionCov C D S₀ s)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ s)⟫)
      (-2 * ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫ -
        2 * ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫) t := by
  intro V y
  set S := linearDiffusionCov C D S₀ t
  set m := linearDiffusionMean C μ₀ t
  have hV_herm : V.IsHermitian := hCov.isHermitian.inv
  have hy_deriv : HasDerivAt (fun s ↦ x - linearDiffusionMean C μ₀ s) (-C.toEuclideanLin m) t :=
    (hasDerivAt_linearDiffusionMean C μ₀ t).const_sub x
  let toCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
      map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c M
      cont := Matrix.continuous_toEuclideanCLM }
  have hW_deriv := toCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_inv_linearDiffusionCov C D S₀ hCov.det_pos.ne')
  have hinner := HasDerivAt.inner ℝ hy_deriv (hW_deriv.clm_apply hy_deriv)
  have heq : (fun s ↦ ⟪x - linearDiffusionMean C μ₀ s,
      (linearDiffusionCov C D S₀ s)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ s)⟫) =
      fun s ↦ ⟪x - linearDiffusionMean C μ₀ s,
        toCLM (linearDiffusionCov C D S₀ s)⁻¹ (x - linearDiffusionMean C μ₀ s)⟫ := rfl
  rw [heq]
  refine hinner.congr_deriv ?_
  have hV_deriv_apply : toCLM (-(V * (C * S + S * Cᵀ + (2 : ℝ) • D) * V)) y =
      -(V.toEuclideanLin (C.toEuclideanLin y)) - (Cᵀ * V).toEuclideanLin y -
        (2 : ℝ) • V.toEuclideanLin (D.toEuclideanLin (V.toEuclideanLin y)) := by
    change (-(V * (C * S + S * Cᵀ + (2 : ℝ) • D) * V)).toEuclideanLin y = _
    have hSV : S * V = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hCov.det_pos.ne')
    have hVS : V * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hCov.det_pos.ne')
    have hmat : -(V * (C * S + S * Cᵀ + (2 : ℝ) • D) * V) =
        -(V * C) - Cᵀ * V - (2 : ℝ) • (V * D * V) := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_assoc V (C * S) V, Matrix.mul_assoc C S V, hSV, Matrix.mul_one,
        ← Matrix.mul_assoc V S Cᵀ, hVS, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [hmat, map_sub Matrix.toEuclideanLin, map_sub Matrix.toEuclideanLin,
      map_neg Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      toEuclideanLin_mul_apply]
  have h1 : ⟪y, toCLM V (-C.toEuclideanLin m)⟫ = -⟪V.toEuclideanLin y, C.toEuclideanLin m⟫ := by
    change ⟪y, V.toEuclideanLin (-C.toEuclideanLin m)⟫ = _
    rw [map_neg, inner_neg_right, inner_toEuclideanLin_symm hV_herm]
  have h2 : ⟪-C.toEuclideanLin m, toCLM V y⟫ = -⟪V.toEuclideanLin y, C.toEuclideanLin m⟫ := by
    change ⟪-C.toEuclideanLin m, V.toEuclideanLin y⟫ = _
    rw [inner_neg_left, real_inner_comm]
  have h3 : ⟪y, V.toEuclideanLin (C.toEuclideanLin y)⟫ =
      ⟪V.toEuclideanLin y, C.toEuclideanLin y⟫ := by
    rw [← inner_toEuclideanLin_symm hV_herm, real_inner_comm]
  have h4 : ⟪y, (Cᵀ * V).toEuclideanLin y⟫ = ⟪V.toEuclideanLin y, C.toEuclideanLin y⟫ := by
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) (A := C)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [toEuclideanLin_mul_apply, hadj, LinearMap.adjoint_inner_right, real_inner_comm]
  have h5 : ⟪y, (2 : ℝ) • V.toEuclideanLin (D.toEuclideanLin (V.toEuclideanLin y))⟫ =
      (2 : ℝ) * ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫ := by
    rw [inner_smul_right, inner_toEuclideanLin_symm hV_herm]
  have hlin : ⟪V.toEuclideanLin y, C.toEuclideanLin m⟫ + ⟪V.toEuclideanLin y, C.toEuclideanLin y⟫ =
      ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫ := by
    rw [← inner_add_right, ← map_add, show m + y = x by simp [m, y]]
  change ⟪y, toCLM (-(V * (C * S + S * Cᵀ + (2 : ℝ) • D) * V)) y + toCLM V (-C.toEuclideanLin m)⟫ +
    ⟪-C.toEuclideanLin m, toCLM V y⟫ = _
  rw [hV_deriv_apply, inner_add_right, inner_sub_right, inner_sub_right, inner_neg_right,
    h1, h2, h3, h4, h5]
  linarith

private lemma continuousAt_linearDiffusionCov {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} :
    ContinuousAt (linearDiffusionCov C D S₀) t :=
  (hasDerivAt_linearDiffusionCov C D S₀ t).continuousAt

private lemma hasDerivAt_toEuclideanLin_apply {V : Matrix (Fin d) (Fin d) ℝ}
    {m y ej : EuclideanSpace ℝ (Fin d)} :
    HasDerivAt (fun u : ℝ ↦ V.toEuclideanLin ((y - m) + u • ej)) (V.toEuclideanLin ej) 0 := by
  have hz := ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (y - m)
  rw [one_smul] at hz
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) V).hasFDerivAt.comp_hasDerivAt 0 hz

end L2DensityHelpers

/-- Explicit time derivative of `linearDiffusionDensity C D μ₀ S₀ · x` at any `t` where
`(linearDiffusionCov C D S₀ t).PosDef`. -/
theorem hasDerivAt_linearDiffusionDensity_time {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ linearDiffusionDensity C D μ₀ S₀ s x)
      (linearDiffusionDensity C D μ₀ S₀ t x *
        (-C.trace - ((linearDiffusionCov C D S₀ t)⁻¹ * D).trace +
          ⟪(linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ t),
            C.toEuclideanLin x⟫ +
          ⟪(linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ t),
            D.toEuclideanLin
              ((linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin
                (x - linearDiffusionMean C μ₀ t))⟫)) t := by
  set V := (linearDiffusionCov C D S₀ t)⁻¹
  set y := x - linearDiffusionMean C μ₀ t
  have hdet_cont : ContinuousAt (fun s ↦ (linearDiffusionCov C D S₀ s).det) t :=
    (continuous_id.matrix_det.continuousAt).comp continuousAt_linearDiffusionCov
  have hev_det : ∀ᶠ s in 𝓝 t, 0 < (linearDiffusionCov C D S₀ s).det :=
    hdet_cont.eventually (Ioi_mem_nhds hCov.det_pos)
  have hexp_arg : HasDerivAt
      (fun s ↦ -1 / 2 * Real.log (linearDiffusionCov C D S₀ s).det -
        1 / 2 * ⟪x - linearDiffusionMean C μ₀ s,
          (linearDiffusionCov C D S₀ s)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ s)⟫)
      (-C.trace - (V * D).trace + ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫ +
        ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫) t :=
    (((hasDerivAt_log_det_linearDiffusionCov hCov).const_mul (-1 / 2 : ℝ)).sub
      ((hasDerivAt_linearDiffusion_quadForm_time_aux hCov μ₀ x).const_mul (1 / 2 : ℝ))).congr_deriv
      (by ring)
  have hexp := (hexp_arg.exp).const_mul ((2 * π) ^ (-(d : ℝ) / 2))
  have hexp' : HasDerivAt
      (fun s ↦ (2 * π) ^ (-(d : ℝ) / 2) *
        Real.exp (-1 / 2 * Real.log (linearDiffusionCov C D S₀ s).det -
          1 / 2 * ⟪x - linearDiffusionMean C μ₀ s,
            (linearDiffusionCov C D S₀ s)⁻¹.toEuclideanLin
              (x - linearDiffusionMean C μ₀ s)⟫))
      (linearDiffusionDensity C D μ₀ S₀ t x *
        (-C.trace - (V * D).trace + ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫ +
          ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫)) t := by
    refine hexp.congr_deriv ?_
    rw [linearDiffusionDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin]
    have hsp : -1 / 2 * Real.log (linearDiffusionCov C D S₀ t).det -
        1 / 2 * ⟪x - linearDiffusionMean C μ₀ t,
          (linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ t)⟫ =
        (-1 / 2 * Real.log (linearDiffusionCov C D S₀ t).det) +
          (-⟪x - linearDiffusionMean C μ₀ t,
            (linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin
              (x - linearDiffusionMean C μ₀ t)⟫ / 2) := by ring
    rw [hsp, Real.exp_add, ← rpow_neg_half_eq_exp hCov.det_pos]; ring
  refine hexp'.congr_of_eventuallyEq (hev_det.mono fun s hs ↦ ?_)
  dsimp only
  rw [linearDiffusionDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  rw [rpow_neg_half_eq_exp hs, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Directional spatial derivative of `linearDiffusionDensity C D μ₀ S₀ t` along coordinate unit
vector `EuclideanSpace.single j 1` at `y`. -/
theorem hasDerivAt_linearDiffusionDensity_space {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasDerivAt
      (fun u : ℝ ↦ linearDiffusionDensity C D μ₀ S₀ t (y + u • EuclideanSpace.single j 1))
      (-((linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (y - linearDiffusionMean C μ₀ t) j) *
        linearDiffusionDensity C D μ₀ S₀ t y) 0 := by
  set V := (linearDiffusionCov C D S₀ t)⁻¹
  set p := linearDiffusionDensity C D μ₀ S₀ t
  set m := linearDiffusionMean C μ₀ t
  set ej := EuclideanSpace.single j (1 : ℝ)
  have hz := ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (y - m)
  rw [one_smul] at hz
  have hinner := HasDerivAt.inner ℝ hz
    (hasDerivAt_toEuclideanLin_apply (V := V) (m := m) (y := y) (ej := ej))
  have hq : HasDerivAt
      (fun u : ℝ ↦ -⟪(y + u • ej) - m, V.toEuclideanLin ((y + u • ej) - m)⟫ / 2)
      (-(V.toEuclideanLin (y - m) j)) 0 := by
    have hshift : (fun u : ℝ ↦ -⟪(y + u • ej) - m, V.toEuclideanLin ((y + u • ej) - m)⟫ / 2) =
        fun u : ℝ ↦ -⟪(y - m) + u • ej, V.toEuclideanLin ((y - m) + u • ej)⟫ / 2 :=
      funext fun u ↦ by rw [add_sub_right_comm]
    rw [hshift]
    refine ((hinner.neg).div_const 2).congr_deriv ?_
    simp only [id_eq, zero_smul, add_zero]
    rw [inner_toEuclideanLin_symm hCov.isHermitian.inv (y - m) ej,
      inner_single_one_right, inner_single_one_left]
    ring
  have hpref := ((hq.exp).const_mul ((2 * π) ^ (-(d : ℝ) / 2) *
    (linearDiffusionCov C D S₀ t).det ^ (-(1 : ℝ) / 2)))
  have hfun : (fun u : ℝ ↦ p (y + u • ej)) =
      fun u : ℝ ↦ (2 * π) ^ (-(d : ℝ) / 2) *
        (linearDiffusionCov C D S₀ t).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪(y + u • ej) - m, V.toEuclideanLin ((y + u • ej) - m)⟫ / 2) := by
    funext u; dsimp only [p]
    rw [linearDiffusionDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp [Fintype.card_fin, V, m]
  change HasDerivAt (fun u : ℝ ↦ p (y + u • ej)) _ 0
  rw [hfun]
  refine hpref.congr_deriv ?_
  have hp_eq : p y = (2 * π) ^ (-(d : ℝ) / 2) *
      (linearDiffusionCov C D S₀ t).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪(y + (0 : ℝ) • ej) - m, V.toEuclideanLin ((y + (0 : ℝ) • ej) - m)⟫ / 2) := by
    simpa only [zero_smul, add_zero] using congrFun hfun 0
  rw [hp_eq]; ring

/-- Explicit spatial partial derivative of `linearDiffusionDensity C D μ₀ S₀ t` at `y`:
`∂ⱼ p(t, y) = -(Σ(t)⁻¹ (y - μ(t)))ⱼ p(t, y)`. -/
theorem spatialPartial_linearDiffusionDensity {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    spatialPartial (linearDiffusionDensity C D μ₀ S₀ t) j y =
      -((linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (y - linearDiffusionMean C μ₀ t) j) *
        linearDiffusionDensity C D μ₀ S₀ t y :=
  spatialPartial_eq_of_hasDerivAt (hasDerivAt_linearDiffusionDensity_space hCov μ₀ y j)

private lemma hasDerivAt_affine_coord (a c : ℝ) {f : ℝ → ℝ} (hf : ∀ s : ℝ, f s = a + c * s) :
    HasDerivAt f c 0 := by
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
  rw [mul_one] at hlin
  exact hlin.congr_of_eventuallyEq (.of_forall hf)

/-- Coordinate directional derivative of the drift flux `y ↦ (C y)ᵢ * p(t, y)` at `x` along `eᵢ`. -/
theorem hasDerivAt_driftFlux_linearDiffusionDensity {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ C.toEuclideanLin (x + s • EuclideanSpace.single i 1) i *
        linearDiffusionDensity C D μ₀ S₀ t (x + s • EuclideanSpace.single i 1))
      (C i i * linearDiffusionDensity C D μ₀ S₀ t x -
        C.toEuclideanLin x i *
          ((linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin
            (x - linearDiffusionMean C μ₀ t) i *
            linearDiffusionDensity C D μ₀ S₀ t x)) 0 := by
  have hc_lin : HasDerivAt
      (fun s : ℝ ↦ C.toEuclideanLin (x + s • EuclideanSpace.single i 1) i) (C i i) 0 := by
    refine hasDerivAt_affine_coord (C.toEuclideanLin x i) (C i i) fun s ↦ ?_
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toEuclideanLin_single_one_apply, mul_comm]
  refine (hc_lin.mul (hasDerivAt_linearDiffusionDensity_space hCov μ₀ x i)).congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

/-- Coordinate directional derivative of the diffusion flux
`y ↦ ∑ j, D i j * ∂ⱼ p(t, y)` at `x` along `eᵢ`. -/
theorem hasDerivAt_diffusionFlux_linearDiffusionDensity {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hCov : (linearDiffusionCov C D S₀ t).PosDef)
    (μ₀ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin d, D i j *
        spatialPartial (linearDiffusionDensity C D μ₀ S₀ t) j
          (x + s • EuclideanSpace.single i 1))
      (-(D * (linearDiffusionCov C D S₀ t)⁻¹) i i * linearDiffusionDensity C D μ₀ S₀ t x +
        (D * (linearDiffusionCov C D S₀ t)⁻¹).toEuclideanLin
          (x - linearDiffusionMean C μ₀ t) i *
          (linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin (x - linearDiffusionMean C μ₀ t) i *
          linearDiffusionDensity C D μ₀ S₀ t x) 0 := by
  set V := (linearDiffusionCov C D S₀ t)⁻¹
  set p := linearDiffusionDensity C D μ₀ S₀ t
  set m := linearDiffusionMean C μ₀ t
  set ei := EuclideanSpace.single i (1 : ℝ)
  have hrewrite :
      (fun s : ℝ ↦ ∑ j : Fin d, D i j * spatialPartial p j (x + s • ei)) =
      fun s : ℝ ↦ -((D * V).toEuclideanLin ((x + s • ei) - m) i) * p (x + s • ei) := by
    funext s
    have hsp : ∀ j : Fin d,
        spatialPartial p j (x + s • ei) =
          -(V.toEuclideanLin ((x + s • ei) - m) j) * p (x + s • ei) :=
      fun j ↦ spatialPartial_linearDiffusionDensity hCov μ₀ (x + s • ei) j
    simp_rw [hsp]
    have hsum : ∑ j : Fin d, D i j * (-(V.toEuclideanLin ((x + s • ei) - m) j) * p (x + s • ei)) =
        -(∑ j : Fin d, D i j * V.toEuclideanLin ((x + s • ei) - m) j) * p (x + s • ei) := by
      simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
    have hDV : ∑ j : Fin d, D i j * V.toEuclideanLin ((x + s • ei) - m) j =
        (D * V).toEuclideanLin ((x + s • ei) - m) i := by
      rw [toEuclideanLin_mul_apply]; rfl
    rw [hsum, hDV]
  change HasDerivAt (fun s : ℝ ↦ ∑ j : Fin d, D i j * spatialPartial p j (x + s • ei)) _ 0
  rw [hrewrite]
  have hDV_lin : HasDerivAt
      (fun s : ℝ ↦ -((D * V).toEuclideanLin ((x + s • ei) - m) i)) (-(D * V) i i) 0 := by
    refine hasDerivAt_affine_coord (-((D * V).toEuclideanLin (x - m) i)) (-(D * V) i i) fun s ↦ ?_
    rw [add_sub_right_comm, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toEuclideanLin_single_one_apply]
    ring
  refine (hDV_lin.mul (hasDerivAt_linearDiffusionDensity_space hCov μ₀ x i)).congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

/-- **Classical pointwise Fokker–Planck PDE (`\eqref{eq: linear diffusion}`)**: whenever
`(linearDiffusionCov C D S₀ t).PosDef`, the Gaussian density `p = linearDiffusionDensity C D μ₀ S₀`
satisfies `∂ₜ p(t, x) = -div(C x p(t, x)) + div(D ∇ p(t, x))` in `HasDerivAt` form at every
`x : EuclideanSpace ℝ (Fin d)`. -/
theorem linearDiffusionDensity_solves_fokkerPlanck {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ x : EuclideanSpace ℝ (Fin d)) :
    let p := linearDiffusionDensity C D μ₀ S₀
    HasDerivAt (fun s ↦ p s x)
      (-spatialDiv (fun y i ↦ C.toEuclideanLin y i * p t y) x +
        spatialDiv (fun y i ↦ ∑ j : Fin d, D i j * spatialPartial (p t) j y) x) t := by
  intro p
  set V := (linearDiffusionCov C D S₀ t)⁻¹
  set m := linearDiffusionMean C μ₀ t
  set y := x - m
  have hdrift := spatialDiv_eq_sum_of_hasDerivAt
    (F := fun y i ↦ C.toEuclideanLin y i * p t y)
    (hasDerivAt_driftFlux_linearDiffusionDensity hCov μ₀ x)
  have hdiff := spatialDiv_eq_sum_of_hasDerivAt
    (F := fun y i ↦ ∑ j : Fin d, D i j * spatialPartial (p t) j y)
    (hasDerivAt_diffusionFlux_linearDiffusionDensity hCov μ₀ x)
  refine (hasDerivAt_linearDiffusionDensity_time hCov μ₀ x).congr_deriv ?_
  rw [hdrift, hdiff]
  have hsum_drift :
      (∑ i : Fin d, (C i i * p t x - C.toEuclideanLin x i * (V.toEuclideanLin y i * p t x))) =
      p t x * (C.trace - ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫) := by
    simp_rw [Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
    have hinner : ∑ i : Fin d, C.toEuclideanLin x i * V.toEuclideanLin y i =
        ⟪V.toEuclideanLin y, C.toEuclideanLin x⟫ := by simp [PiLp.inner_apply]
    rw [hinner]; ring
  have hsum_diff :
      (∑ i : Fin d, (-(D * V) i i * p t x +
        (D * V).toEuclideanLin y i * V.toEuclideanLin y i * p t x)) =
      p t x * (-(V * D).trace + ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have htr : ∑ i : Fin d, (D * V) i i = (V * D).trace := by
      rw [← Matrix.trace_mul_comm D V]; rfl
    have hinner : ∑ i : Fin d, (D * V).toEuclideanLin y i * V.toEuclideanLin y i =
        ⟪V.toEuclideanLin y, D.toEuclideanLin (V.toEuclideanLin y)⟫ := by
      simp_rw [toEuclideanLin_mul_apply]; simp [PiLp.inner_apply]
    rw [htr, hinner]; ring
  rw [hsum_drift, hsum_diff]; ring

/-- `deriv`-written classical pointwise Fokker–Planck PDE equality at any `(t, x)` where
`(linearDiffusionCov C D S₀ t).PosDef`. -/
theorem deriv_linearDiffusionDensity_eq_fokkerPlanck {C D S₀ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ x : EuclideanSpace ℝ (Fin d)) :
    let p := linearDiffusionDensity C D μ₀ S₀
    deriv (fun s ↦ p s x) t =
      -spatialDiv (fun y i ↦ C.toEuclideanLin y i * p t y) x +
        spatialDiv (fun y i ↦ ∑ j : Fin d, D i j * spatialPartial (p t) j y) x :=
  (linearDiffusionDensity_solves_fokkerPlanck hCov μ₀ x).deriv

end SpatialAndPDE

/-! ### 5. Long-Time Equilibrium, Repaired Lyapunov Equation, and Sign Erratum Witness -/

section LongTimeAndLyapunov

variable {d : ℕ}

/-- Under Hurwitz stability of `C`, the linear diffusion mean `linearDiffusionMean C μ₀ t`
converges to `0` as `t → +∞`. -/
theorem tendsto_linearDiffusionMean_atTop_zero {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHurwitzStable) (μ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (linearDiffusionMean C μ₀) atTop (𝓝 0) := by
  have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.toEuclideanLin μ₀ := by
    have hmul : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ WithLp.toLp 2 (M *ᵥ μ₀.ofLp) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        ((continuous_id : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M).matrix_mulVec
          continuous_const)
    exact hmul.congr fun _ ↦ rfl
  have hlim := hcont.continuousAt.tendsto.comp hC.tendsto_exp_smul_atTop_zero
  simpa only [Function.comp_def, map_zero, LinearMap.zero_apply] using
    hlim.congr fun t ↦ (linearDiffusionMean_def C μ₀ t).symm

section L2LongTimeHelpers

open scoped Matrix.Norms.L2Operator

private lemma continuousOn_cfc_sqrt_matrix :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      {M | 0 ≤ M} := by
  let := Matrix.l2OpNormedAlgebraReal (n := Fin d) (𝕜 := ℝ)
  exact CFC.continuousOn_sqrt

private lemma tendsto_two_smul_integral_atTop {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHurwitzStable) (D : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ))
      atTop (𝓝 (linearDiffusionInfCov C D)) := by
  have hint_ioi := (integrableOn_Ici_iff_integrableOn_Ioi).mp
    (hC.integrableOn_exp_smul_mul_exp_smul_transpose D)
  rw [linearDiffusionInfCov_def, integral_Ici_eq_integral_Ioi]
  exact (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id).const_smul (2 : ℝ)

private lemma tendsto_sylv_two_smul_integral_atTop {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHurwitzStable) (D : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 : ℝ) • (NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ)) - (2 : ℝ) • D)
      atTop (𝓝 (C * linearDiffusionInfCov C D + linearDiffusionInfCov C D * Cᵀ)) := by
  have hsylv : Continuous fun X : Matrix (Fin d) (Fin d) ℝ ↦ C * X + X * Cᵀ :=
    (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)
  have hlhs := hsylv.continuousAt.tendsto.comp (tendsto_two_smul_integral_atTop hC D)
  simp only [Function.comp_def] at hlhs
  have heq :
      (fun t : ℝ ↦
        C * ((2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) +
        ((2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)) *
          Cᵀ) =
      (fun t : ℝ ↦
        (2 : ℝ) • (NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ)) - (2 : ℝ) • D) := by
    funext t
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      mul_integral_exp_smul_add_mul_transpose C D t, smul_sub]
  rwa [heq] at hlhs

end L2LongTimeHelpers

/-- Under Hurwitz stability of `C`, `linearDiffusionCov C D S₀ t` converges to
`linearDiffusionInfCov C D` as `t → +∞` (for arbitrary `D` and `S₀`). -/
theorem tendsto_linearDiffusionCov_atTop {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHurwitzStable)
    (D S₀ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (linearDiffusionCov C D S₀) atTop (𝓝 (linearDiffusionInfCov C D)) := by
  have htrans :
      Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • C) * S₀ * NormedSpace.exp (t • Cᵀ))
        atTop (𝓝 0) := by
    simpa [Matrix.zero_mul, Matrix.mul_zero] using
      ((hC.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        hC.transpose.tendsto_exp_smul_atTop_zero)
  have hsum := htrans.add (tendsto_two_smul_integral_atTop hC D)
  rw [zero_add] at hsum
  exact hsum.congr' (.of_forall fun t ↦ by rw [linearDiffusionCov_def])

/-- Weak convergence of the transient Gaussian law `linearDiffusionLaw C D μ₀ S₀ t` to
`multivariateGaussian 0 (linearDiffusionInfCov C D)` in `ProbabilityMeasure` under Hurwitz
stability of `C` and positive semidefiniteness of `S₀` and `D`. -/
theorem tendsto_linearDiffusionLaw_atTop {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHurwitzStable) (hS₀ : S₀.PosSemidef) (hD : D.PosSemidef)
    (μ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ (linearDiffusionLaw C D μ₀ S₀ t).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian 0 (linearDiffusionInfCov C D)).toProbabilityMeasure) := by
  have hlim := hC.tendsto_multivariateGaussian_ouCovariance (diffSqrt D) hS₀ μ₀
  rw [← linearDiffusionInfCov_eq_infiniteControllabilityGramian C hD] at hlim
  refine hlim.congr fun t ↦ ?_
  ext s
  simp [linearDiffusionLaw_def, linearDiffusionMean_def,
    linearDiffusionCov_eq_ouCovariance_diffSqrt C S₀ t hD]

/-- Quadratic Wasserstein convergence `W₂(linearDiffusionLaw C D μ₀ S₀ t, N(0, Σ_∞)) → 0`
in `ℝ≥0∞` as `t → +∞`, under Hurwitz stability of `C` and positive semidefiniteness of `S₀` and
`D`. -/
theorem tendsto_wassersteinEDist_linearDiffusionLaw_atTop {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHurwitzStable) (hS₀ : S₀.PosSemidef) (hD : D.PosSemidef)
    (μ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t : ℝ ↦ TauCeti.wassersteinEDist 2 (linearDiffusionLaw C D μ₀ S₀ t)
        (multivariateGaussian 0 (linearDiffusionInfCov C D)))
      atTop (𝓝 0) := by
  set S_inf := linearDiffusionInfCov C D
  set c := CFC.sqrt S_inf
  have hinf_psd : S_inf.PosSemidef := posSemidef_linearDiffusionInfCov C hD
  have hCov := tendsto_linearDiffusionCov_atTop hC D S₀
  have hconj_tend : Tendsto (fun t : ℝ ↦ c * linearDiffusionCov C D S₀ t * c)
      atTop (𝓝 (c * S_inf * c)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.comp hCov
  have hconj_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ c * linearDiffusionCov C D S₀ t * c :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      conjugate_nonneg_of_nonneg (posSemidef_linearDiffusionCov C hS₀ hD ht).nonneg
        (CFC.sqrt_nonneg _)
  have hlim_nn : 0 ≤ c * S_inf * c := conjugate_nonneg_of_nonneg hinf_psd.nonneg (CFC.sqrt_nonneg _)
  have htr_tend :
      Tendsto (fun t : ℝ ↦ Matrix.trace (CFC.sqrt (c * linearDiffusionCov C D S₀ t * c)))
        atTop (𝓝 (Matrix.trace (CFC.sqrt (c * S_inf * c)))) :=
    continuous_id.matrix_trace.continuousAt.tendsto.comp
      ((continuousOn_cfc_sqrt_matrix _ hlim_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconj_tend hconj_nn))
  have hmean_tend : Tendsto (fun t : ℝ ↦ ‖(0 : EuclideanSpace ℝ (Fin d)) -
      linearDiffusionMean C μ₀ t‖ ^ 2) atTop (𝓝 (‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ ^ 2)) :=
    ((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto.comp
      (tendsto_linearDiffusionMean_atTop_zero hC μ₀)
  have htrS_tend : Tendsto (fun t : ℝ ↦ Matrix.trace (linearDiffusionCov C D S₀ t))
      atTop (𝓝 (Matrix.trace S_inf)) :=
    continuous_id.matrix_trace.continuousAt.tendsto.comp hCov
  have hbures_tend :
      Tendsto (fun t : ℝ ↦ TauCeti.gaussianWassersteinSq 0 (linearDiffusionMean C μ₀ t)
          S_inf (linearDiffusionCov C D S₀ t))
        atTop (𝓝 (TauCeti.gaussianWassersteinSq 0 0 S_inf S_inf)) := by
    simp only [TauCeti.gaussianWassersteinSq_def]
    exact (((hmean_tend.add tendsto_const_nhds).add htrS_tend).sub (htr_tend.const_mul 2))
  rw [gaussianWassersteinSq_self hinf_psd 0] at hbures_tend
  have hofReal :
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq
          0 (linearDiffusionMean C μ₀ t) S_inf (linearDiffusionCov C D S₀ t))))
        atTop (𝓝 (ENNReal.ofReal (Real.sqrt 0))) :=
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp hbures_tend
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [TauCeti.wassersteinEDist_comm measurable_edist, linearDiffusionLaw_def,
    wassersteinEDist_two_multivariateGaussian_of_posSemidef hinf_psd
      (posSemidef_linearDiffusionCov C hS₀ hD ht)]

/-- Real-valued quadratic Wasserstein convergence
`(TauCeti.wassersteinEDist 2 (linearDiffusionLaw C D μ₀ S₀ t) N(0, Σ_∞)).toReal → 0`
as `t → +∞`, under Hurwitz stability of `C` and positive semidefiniteness of `S₀` and `D`. -/
theorem tendsto_wassersteinEDist_toReal_linearDiffusionLaw_atTop
    {C D S₀ : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHurwitzStable) (hS₀ : S₀.PosSemidef)
    (hD : D.PosSemidef) (μ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t : ℝ ↦ (TauCeti.wassersteinEDist 2 (linearDiffusionLaw C D μ₀ S₀ t)
        (multivariateGaussian 0 (linearDiffusionInfCov C D))).toReal)
      atTop (𝓝 0) := by
  have hlim := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_wassersteinEDist_linearDiffusionLaw_atTop hC hS₀ hD μ₀)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hlim

/-- **Repaired continuous Lyapunov equation**: under Hurwitz stability of `C`, the asymptotic
covariance `linearDiffusionInfCov C D` satisfies `C * Σ_∞ + Σ_∞ * Cᵀ = -((2 : ℝ) • D)`
(not `+(2 : ℝ) • D` as printed in `error.tex:180`), for arbitrary `D`. -/
theorem isHurwitzStable_lyapunov_eq {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHurwitzStable)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    C * linearDiffusionInfCov C D + linearDiffusionInfCov C D * Cᵀ = -((2 : ℝ) • D) := by
  have hrhs :
      Tendsto (fun t : ℝ ↦
          (2 : ℝ) • (NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ)) - (2 : ℝ) • D)
        atTop (𝓝 (-((2 : ℝ) • D))) := by
    have hprod : Tendsto
        (fun t : ℝ ↦ NormedSpace.exp (t • C) * D * NormedSpace.exp (t • Cᵀ))
        atTop (𝓝 (0 * D * 0)) :=
      (hC.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        hC.transpose.tendsto_exp_smul_atTop_zero
    simpa [Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_sub] using
      (hprod.const_smul (2 : ℝ)).sub tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_sylv_two_smul_integral_atTop hC D) hrhs

/-- **Erratum counterexample for `error.tex:180` (`2D = C Σ_∞ + Σ_∞ C^T`)**: at `d = 1`,
`C = -1`, `D = 1`, `C` is Hurwitz stable, `D` is positive definite, `(C, diffSqrt D)` is
controllable, `linearDiffusionInfCov C D = 1`, and
`(2 : ℝ) • D ≠ C * linearDiffusionInfCov C D + linearDiffusionInfCov C D * Cᵀ` (`2 ≠ -2`). -/
theorem not_paper_lyapunov_sign_finOne :
    let C : Matrix (Fin 1) (Fin 1) ℝ := -1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    C.IsHurwitzStable ∧ D.PosDef ∧ C.IsControllable (diffSqrt D) ∧
      linearDiffusionInfCov C D = 1 ∧
      (2 : ℝ) • D ≠ C * linearDiffusionInfCov C D + linearDiffusionInfCov C D * Cᵀ := by
  intro C D
  have hC : C.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hctrl : C.IsControllable (diffSqrt D) := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one, show diffSqrt D = √(2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      diffSqrt_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by positivity)
  have hinf : linearDiffusionInfCov C D = 1 := by
    refine hC.eq_of_mul_add_mul_transpose_eq ?_
    rw [isHurwitzStable_lyapunov_eq hC D]
    ext i j; fin_cases i; fin_cases j; simp [C, D]; norm_num
  refine ⟨hC, Matrix.PosDef.one, hctrl, hinf, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
  rw [hinf] at h00; simp [C, D] at h00; norm_num at h00

end LongTimeAndLyapunov

end Papers.arxiv_2304_00307

end
