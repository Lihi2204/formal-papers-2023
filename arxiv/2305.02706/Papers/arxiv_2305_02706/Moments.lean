module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v4), https://arxiv.org/abs/2305.02706v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2305_02706.CharacteristicFunction

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Moments, Covariance Matrix, and Uncorrelated Non-Independence of VDFAP Distributions

Formalization of Section 3.A of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v4`.
Direct PDF non-factorizability and weak stability (Section 3.B) appear in
`Papers.arxiv_2305_02706.WeakStability`.

## Main declarations

- **CF gradient and Hessian**:
  - `Papers.arxiv_2305_02706.vdfapCFGrad`, `Papers.arxiv_2305_02706.hasFDerivAt_vdfapCF`,
    `Papers.arxiv_2305_02706.hasDerivAt_vdfapCF_coord`,
    `Papers.arxiv_2305_02706.hasDerivAt_charFun_vdfapMeasure_coord`:
    exact gradient formula and coordinate partial derivatives of `vdfapCF` and `charFun`.
  - `Papers.arxiv_2305_02706.vdfapCFHessianMatrix`,
    `Papers.arxiv_2305_02706.hasDerivAt_vdfapCFGrad_coord`,
    `Papers.arxiv_2305_02706.neg_vdfapCFHessianMatrix_zero`:
    exact Hessian matrix formula and evaluation $-\nabla^2 \Phi(\boldsymbol{0}) =
    (\lambda / |u|) \mathbb{I}_d$.
- **Zero mean, correlation/covariance matrix, and non-independence**:
  - `Papers.arxiv_2305_02706.integral_coord_vdfapMeasure`,
    `Papers.arxiv_2305_02706.integral_id_vdfapMeasure`,
    `Papers.arxiv_2305_02706.integral_id_vdfapMeasure_eq_neg_vdfapCFGrad_zero`,
    `Papers.arxiv_2305_02706.coord_integral_eq_neg_I_mul_deriv_charFun_vdfapMeasure`:
    zero mean vector via $-i \nabla \Phi(\boldsymbol{0})$.
  - `Papers.arxiv_2305_02706.secondMomentMatrix_vdfapMeasure`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_vdfapMeasure_eq_neg_hessian`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_eq_neg_second_deriv_charFun_vdfapMeasure`,
    `Papers.arxiv_2305_02706.covMatrix_vdfapMeasure`:
    correlation and covariance matrix $(\lambda/|u|)\mathbb{I}_d$.
  - `Papers.arxiv_2305_02706.variance_coord_vdfapMeasure`,
    `Papers.arxiv_2305_02706.covariance_coord_vdfapMeasure_of_ne`,
    `Papers.arxiv_2305_02706.not_indepFun_coords_vdfapMeasure`,
    `Papers.arxiv_2305_02706.not_indepFun_coords_vdfapMeasure_two`:
    component variances, zero cross-covariances, and non-independence in all dimensions $d \ge 2$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2305_02706

/-! ### Section 3.A: CF Gradient & Hessian, Mean Vector, Covariance Matrix, Non-Independence -/

/-- Closed-form gradient $\nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})$ of the VDFAP
characteristic function:
$$\nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}) =
\frac{-\lambda \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})}
{\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2}}\,\boldsymbol{\omega}.$$ -/
def vdfapCFGrad (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) • ω

/-- Definitional unfolding of `vdfapCFGrad`. -/
theorem vdfapCFGrad_def (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCFGrad d u lam ω =
      (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) • ω := by
  rfl

/-- Coordinatewise evaluation of `vdfapCFGrad`. -/
@[simp, grind =]
theorem vdfapCFGrad_apply (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vdfapCFGrad d u lam ω i =
      (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) * ω i := by
  simp [vdfapCFGrad_def]

/-- At the origin $\boldsymbol{\omega} = \boldsymbol{0}$, the gradient of the VDFAP characteristic
function vanishes. -/
@[simp, grind =]
theorem vdfapCFGrad_zero (d : ℕ) (u lam : ℝ) :
    vdfapCFGrad d u lam 0 = 0 := by
  simp [vdfapCFGrad_def]

/-- Closed-form Hessian matrix $\nabla^2 \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})$ of the
VDFAP characteristic function:
$$\nabla^2 \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}) =
\frac{-\lambda \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})}
{\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2}}\,\mathbb{I}_d +
\frac{\lambda \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})}
{(\|\boldsymbol{\omega}\|^2 + |u|^2)^{3/2}}
\left(1 + \lambda\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2}\right)
\boldsymbol{\omega}\boldsymbol{\omega}^\intercal.$$ -/
def vdfapCFHessianMatrix (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) +
    (lam * vdfapCF d u lam ω / (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ) *
      (1 + lam * Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2))) • Matrix.vecMulVec ω.ofLp ω.ofLp

/-- Definitional unfolding of `vdfapCFHessianMatrix`. -/
theorem vdfapCFHessianMatrix_def (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCFHessianMatrix d u lam ω =
      (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) +
        (lam * vdfapCF d u lam ω / (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ) *
          (1 + lam * Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2))) • Matrix.vecMulVec ω.ofLp ω.ofLp := by
  rfl

/-- Entrywise evaluation of `vdfapCFHessianMatrix`. -/
@[simp, grind =]
theorem vdfapCFHessianMatrix_apply (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    vdfapCFHessianMatrix d u lam ω i j =
      (-lam * vdfapCF d u lam ω / Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        (lam * vdfapCF d u lam ω / (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ) *
          (1 + lam * Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2))) * (ω i * ω j) := by
  simp [vdfapCFHessianMatrix_def, Matrix.vecMulVec_apply]

/-- Symmetry of the VDFAP characteristic function Hessian matrix. -/
theorem vdfapCFHessianMatrix_symm (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    vdfapCFHessianMatrix d u lam ω i j = vdfapCFHessianMatrix d u lam ω j i := by
  simp only [vdfapCFHessianMatrix_apply, Matrix.one_apply, eq_comm, mul_comm (ω i) (ω j)]

/-- Evaluation of `-vdfapCFHessianMatrix d u lam 0` at $\boldsymbol{\omega} = \boldsymbol{0}$:
for $u \ne 0$,
$$-\nabla^2 \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{0}) = \frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem neg_vdfapCFHessianMatrix_zero (d : ℕ) {u : ℝ} (hu : u ≠ 0) (lam : ℝ) :
    -vdfapCFHessianMatrix d u lam 0 = (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [Matrix.neg_apply, vdfapCFHessianMatrix_apply, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (abs_pos.mpr hu).le]
  simp [neg_div]

private lemma hasFDerivAt_norm_sq_add_const (d : ℕ) (c : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + c) (innerSL ℝ ((2 : ℝ) • ω)) ω := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ :=
    funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, x⟫)
      (innerSL ℝ ((2 : ℝ) • ω)) ω := by
    refine ((hasFDerivAt_id ω).inner ℝ (hasFDerivAt_id ω)).congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  simpa [h1] using h2.add_const c

/-- Fréchet derivative of `vdfapCF d u lam`: for $u \ne 0$ and
$\boldsymbol{\omega} \in \mathbb{R}^d$, the Fréchet derivative of
$\Phi^{(d)}_{\boldsymbol{N}}(\cdot; u, \lambda)$ at $\boldsymbol{\omega}$ is the inner product
with $\nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}) = \mathrm{vdfapCFGrad}(d, u,
\lambda, \boldsymbol{\omega})$. -/
theorem hasFDerivAt_vdfapCF (d : ℕ) {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (vdfapCF d u lam) (innerSL ℝ (vdfapCFGrad d u lam ω)) ω := by
  set s : ℝ := ‖ω‖ ^ 2 + |u| ^ 2
  have hs : 0 < s := by
    have : 0 < |u| := abs_pos.mpr hu
    dsimp [s]; positivity
  have h1d : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * (Real.sqrt t - |u|)))
      (Real.exp (-lam * (Real.sqrt s - |u|)) * (-lam * (1 / (2 * Real.sqrt s)))) s := by
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt t - |u|) (1 / (2 * Real.sqrt s)) s :=
      (Real.hasDerivAt_sqrt hs.ne').sub_const |u|
    exact (hsqrt.const_mul (-lam)).exp
  have hcomp := h1d.comp_hasFDerivAt ω (hasFDerivAt_norm_sq_add_const d (|u| ^ 2) ω)
  have hfun : vdfapCF d u lam =
      (fun t : ℝ ↦ Real.exp (-lam * (Real.sqrt t - |u|))) ∘
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + |u| ^ 2) :=
    funext fun x ↦ vdfapCF_def d u lam x
  rw [hfun]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, vdfapCFGrad_def, smul_eq_mul, vdfapCF_def, s]
  ring

/-- Partial derivative of `vdfapCF d u lam` along coordinate $i$. -/
theorem hasDerivAt_vdfapCF_coord (d : ℕ) {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ vdfapCF d u lam (ω + t • EuclideanSpace.single i 1))
      (vdfapCFGrad d u lam ω i) 0 := by
  have hγ :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add ω
  have hγ0 : ω = ω + (id (0 : ℝ)) • EuclideanSpace.single i (1 : ℝ) := by simp
  have h := (hasFDerivAt_vdfapCF d hu lam ω).comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0
  refine h.congr_deriv ?_
  simp [EuclideanSpace.inner_single_right, one_smul]

/-- Coordinate partial derivative of the complex characteristic function
`charFun (vdfapMeasure d u lam)`. -/
theorem hasDerivAt_charFun_vdfapMeasure_coord (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ charFun (vdfapMeasure d u lam) (ω + t • EuclideanSpace.single i 1))
      (vdfapCFGrad d u lam ω i : ℂ) 0 := by
  have hcf :
      (fun t : ℝ ↦ charFun (vdfapMeasure d u lam) (ω + t • EuclideanSpace.single i 1)) =
        fun t : ℝ ↦ (vdfapCF d u lam (ω + t • EuclideanSpace.single i 1) : ℂ) :=
    funext fun t ↦ charFun_vdfapMeasure d hu hlam (ω + t • EuclideanSpace.single i 1)
  rw [hcf]
  exact (hasDerivAt_vdfapCF_coord d hu lam ω i).ofReal_comp

/-- Exact `deriv` of `charFun (vdfapMeasure d u lam)` along coordinate $i$. -/
theorem deriv_charFun_vdfapMeasure_coord (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam) (ω + t • EuclideanSpace.single i 1)) 0 =
      (vdfapCFGrad d u lam ω i : ℂ) :=
  (hasDerivAt_charFun_vdfapMeasure_coord d hu hlam ω i).deriv

/-- Partial derivative of `vdfapCFGrad d u lam` along coordinate $j$, proving the closed-form
Hessian matrix formula: for $u \ne 0$,
$\boldsymbol{\omega} \in \mathbb{R}^d$, and $i, j \in \{1, \dots, d\}$,
$$\frac{\partial}{\partial \omega_j}
\left(\nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})\right)_i =
\left(\nabla^2 \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})\right)_{i,j}.$$ -/
theorem hasDerivAt_vdfapCFGrad_coord (d : ℕ) {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ vdfapCFGrad d u lam (ω + t • EuclideanSpace.single j 1) i)
      (vdfapCFHessianMatrix d u lam ω i j) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ω + t • EuclideanSpace.single j (1 : ℝ)
  have hγ0 : γ 0 = ω := by simp [γ]
  have hγ :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ω
  set s : ℝ := ‖ω‖ ^ 2 + |u| ^ 2
  have hs : 0 < s := by
    have : 0 < |u| := abs_pos.mpr hu
    dsimp [s]; positivity
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hΦ : HasDerivAt (fun t : ℝ ↦ vdfapCF d u lam (γ t)) (vdfapCFGrad d u lam ω j) 0 :=
    hasDerivAt_vdfapCF_coord d hu lam ω j
  have hnorm_sq : HasDerivAt (fun t : ℝ ↦ ‖γ t‖ ^ 2 + |u| ^ 2) (2 * ω j) 0 := by
    have hcomp :=
      (hasFDerivAt_norm_sq_add_const d (|u| ^ 2) ω).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    refine hcomp.congr_deriv ?_
    simp [EuclideanSpace.inner_single_right, one_smul]
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (‖γ t‖ ^ 2 + |u| ^ 2)) (ω j / r) 0 := by
    have h := hnorm_sq.sqrt (by rw [hγ0]; exact hs.ne')
    refine h.congr_deriv ?_
    rw [hγ0]
    dsimp [r, s]
    field_simp [hr.ne']
  have hcoord : HasDerivAt (fun t : ℝ ↦ γ t i) ((1 : Matrix (Fin d) (Fin d) ℝ) i j) 0 := by
    have hcoord0 := ((hasDerivAt_id (0 : ℝ)).mul_const
      ((1 : Matrix (Fin d) (Fin d) ℝ) i j)).const_add (ω i)
    convert hcoord0 using 1
    · ext t
      simp [γ, PiLp.single_apply, Matrix.one_apply]
    · ring
  have hquot : HasDerivAt
      (fun t : ℝ ↦ -lam * vdfapCF d u lam (γ t) / Real.sqrt (‖γ t‖ ^ 2 + |u| ^ 2))
      (((-lam * vdfapCFGrad d u lam ω j) * r - (-lam * vdfapCF d u lam ω) * (ω j / r)) / r ^ 2)
      0 := by
    have h := (hΦ.const_mul (-lam)).div hsqrt (by rw [hγ0]; exact hr.ne')
    rw [hγ0] at h
    exact h
  have hprod := hquot.mul hcoord
  rw [hγ0] at hprod
  refine hprod.congr_deriv ?_
  rw [vdfapCFGrad_apply, vdfapCFHessianMatrix_apply]
  have hs32 : s ^ (3 / 2 : ℝ) = s * r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hs, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  change (((-lam * (-lam * vdfapCF d u lam ω / r * ω j) * r -
      -lam * vdfapCF d u lam ω * (ω j / r)) / r ^ 2) * ω i) +
      (-lam * vdfapCF d u lam ω / r) * (1 : Matrix (Fin d) (Fin d) ℝ) i j =
    (-lam * vdfapCF d u lam ω / r) * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
      (lam * vdfapCF d u lam ω / s ^ (3 / 2 : ℝ) * (1 + lam * r)) * (ω i * ω j)
  rw [hs32, hr2]
  field_simp [hs.ne', hr.ne']
  ring

private lemma hasDerivAt_mul_id_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ ↦ f t * t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [zero_add, mul_zero, sub_zero, smul_eq_mul]
  field_simp [ht]

private lemma charFun_map_innerSL_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charFun ((vdfapMeasure d u lam).map (innerSL ℝ w)) t =
      (Real.exp (-lam * (Real.sqrt (t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2) - |u|)) : ℂ) := by
  rw [charFun_apply_real,
    integral_map (innerSL ℝ w).continuous.aemeasurable (by fun_prop)]
  have h : (∫ x : EuclideanSpace ℝ (Fin d), Complex.exp ((t : ℂ) * (innerSL ℝ w x : ℂ) * Complex.I)
      ∂vdfapMeasure d u lam) = charFun (vdfapMeasure d u lam) (t • w) := by
    rw [charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [innerSL_apply_apply]
    rw [inner_smul_right, real_inner_comm, Complex.ofReal_mul]
  rw [h, charFun_vdfapMeasure d hu hlam (t • w), vdfapCF_def, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- First and second directional moments of `vdfapMeasure d u lam` obtained from the Taylor
derivatives of its characteristic function at `0`: for any $w \in \mathbb{R}^d$,
$\mathbb{E}[\langle w, \boldsymbol{N} \rangle] = 0$ and
$\mathbb{E}[\langle w, \boldsymbol{N} \rangle^2] = (\lambda / |u|) \|w\|^2$. -/
theorem integral_inner_and_sq_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∫ n, ⟪w, n⟫ ∂vdfapMeasure d u lam = 0) ∧
      (∫ n, ⟪w, n⟫ ^ 2 ∂vdfapMeasure d u lam = (lam / |u|) * ‖w‖ ^ 2) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  let μ_w : Measure ℝ := (vdfapMeasure d u lam).map (innerSL ℝ w)
  have : IsProbabilityMeasure μ_w :=
    (Measure.isProbabilityMeasure_map_iff (innerSL ℝ w).continuous.aemeasurable).mpr this
  have hmem2 : MemLp (id : ℝ → ℝ) 2 μ_w := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (innerSL ℝ w).continuous.aemeasurable]
    exact (innerSL ℝ w).comp_memLp' (memLp_id_vdfapMeasure d hu hlam)
  have hmem1 : MemLp (id : ℝ → ℝ) (1 : ℕ) μ_w := hmem2.mono_exponent (by norm_num)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-lam * (Real.sqrt (t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2) - |u|))
  let f : ℝ → ℝ := fun t ↦
    -lam * φ t * ‖w‖ ^ 2 / Real.sqrt (t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2)
  have hcf : charFun μ_w = fun t : ℝ ↦ (φ t : ℂ) :=
    funext fun t ↦ charFun_map_innerSL_vdfapMeasure d hu hlam w t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (f t * t) t := by
    set s : ℝ := t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2
    have hs : 0 < s := by
      have : 0 < |u| := abs_pos.mpr hu
      dsimp [s]; positivity
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 * ‖w‖ ^ 2 + |u| ^ 2) (2 * t * ‖w‖ ^ 2) t := by
      simpa using (((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2)).add_const (|u| ^ 2))
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 * ‖w‖ ^ 2 + |u| ^ 2) - |u|)
        ((2 * t * ‖w‖ ^ 2) / (2 * Real.sqrt s)) t := by
      simpa [div_eq_inv_mul] using ((Real.hasDerivAt_sqrt hs.ne').comp t hpoly).sub_const |u|
    refine ((hsqrt.const_mul (-lam)).exp).congr_deriv ?_
    dsimp [f, φ, s]
    have hr : Real.sqrt (t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hr]
  have hderiv_cf : deriv (charFun μ_w) = fun t : ℝ ↦ ((f t * t : ℝ) : ℂ) := by
    ext t
    rw [hcf]
    exact (hφ_deriv t).ofReal_comp.deriv
  have hf_cont : ContinuousAt f 0 := by
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hcont : Continuous f := by
      have hden : Continuous (fun t : ℝ ↦ Real.sqrt (t ^ 2 * ‖w‖ ^ 2 + |u| ^ 2)) :=
        Real.continuous_sqrt.comp (((continuous_pow 2).mul continuous_const).add continuous_const)
      have hφ_cont : Continuous φ :=
        Real.continuous_exp.comp (continuous_const.mul (hden.sub continuous_const))
      exact ((continuous_const.mul hφ_cont).mul continuous_const).div hden fun t ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hcont.continuousAt
  have hf0 : f 0 = -(lam / |u|) * ‖w‖ ^ 2 := by
    dsimp [f, φ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
      Real.sqrt_sq (abs_nonneg u), sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  have hmap1 : ∫ x : ℝ, x ∂μ_w = ∫ n, ⟪w, n⟫ ∂vdfapMeasure d u lam :=
    integral_map (innerSL ℝ w).continuous.aemeasurable aestronglyMeasurable_id
  have hmap2 : ∫ x : ℝ, x ^ 2 ∂μ_w = ∫ n, ⟪w, n⟫ ^ 2 ∂vdfapMeasure d u lam :=
    integral_map (innerSL ℝ w).continuous.aemeasurable (continuous_pow 2).aestronglyMeasurable
  have h1 := iteratedDeriv_charFun_zero (μ := μ_w) (n := 1) hmem1
  rw [iteratedDeriv_one, hderiv_cf] at h1
  simp only [mul_zero, Complex.ofReal_zero, pow_one, hmap1] at h1
  have hmean : ∫ n, ⟪w, n⟫ ∂vdfapMeasure d u lam = 0 := by
    have him := congrArg Complex.im h1
    simpa using him.symm
  have h2 := iteratedDeriv_charFun_zero (μ := μ_w) (n := 2) hmem2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_cf,
    (hasDerivAt_mul_id_zero hf_cont).ofReal_comp.deriv, hf0, Complex.I_sq, hmap2] at h2
  have hre := congrArg Complex.re h2
  simp only [Complex.ofReal_re, Complex.neg_re, neg_one_mul] at hre
  exact ⟨hmean, by linarith⟩

/-- Every coordinate of $\boldsymbol{N} \sim \mathrm{VDFAP}^{(d)}(u, \lambda)$ has zero mean. -/
@[simp]
theorem integral_coord_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i : Fin d) :
    ∫ n, n i ∂vdfapMeasure d u lam = 0 := by
  have h := (integral_inner_and_sq_vdfapMeasure d hu hlam (EuclideanSpace.single i 1)).1
  simpa [EuclideanSpace.inner_single_left] using h

/-- The mean vector $\mathbb{E}[\boldsymbol{N}]$ of $\boldsymbol{N} \sim
\mathrm{VDFAP}^{(d)}(u, \lambda)$ is zero. -/
@[simp]
theorem integral_id_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin d), n ∂vdfapMeasure d u lam = 0 := by
  have hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (vdfapMeasure d u lam) := by
    have := isProbabilityMeasure_vdfapMeasure d hu hlam
    exact (memLp_id_vdfapMeasure d hu hlam).integrable one_le_two
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  simpa [EuclideanSpace.coe_proj, integral_coord_vdfapMeasure d hu hlam i] using hproj.symm

/-- Mean vector identity `\label{eq:VDFAP-mean}`:
$\mathbb{E}[\boldsymbol{N}] = -i \nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{0}) =
\boldsymbol{0}$ (equivalently $-\nabla \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{0}) =
\boldsymbol{0}$). -/
theorem integral_id_vdfapMeasure_eq_neg_vdfapCFGrad_zero (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin d), n ∂vdfapMeasure d u lam = -vdfapCFGrad d u lam 0 := by
  simp [integral_id_vdfapMeasure d hu hlam]

/-- Complex characteristic-function derivative identity for the mean:
$$\mathbb{E}[N_i] = -i\,\left.\frac{\partial}{\partial \omega_i}
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})\right|_{\boldsymbol{\omega}=\boldsymbol{0}}.$$ -/
theorem coord_integral_eq_neg_I_mul_deriv_charFun_vdfapMeasure (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (i : Fin d) :
    ((∫ n, n i ∂vdfapMeasure d u lam : ℝ) : ℂ) =
      -Complex.I *
        deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam) (t • EuclideanSpace.single i 1)) 0 := by
  have hder :
      deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam) (t • EuclideanSpace.single i 1)) 0 =
        (vdfapCFGrad d u lam 0 i : ℂ) := by
    simpa only [zero_add] using
      deriv_charFun_vdfapMeasure_coord d hu hlam (0 : EuclideanSpace ℝ (Fin d)) i
  rw [integral_coord_vdfapMeasure d hu hlam i, hder, vdfapCFGrad_zero]
  simp

/-- Exact second-moment integral for coordinates $i, j$ of `vdfapMeasure d u lam`:
$$\mathbb{E}[N_i N_j] = \frac{\lambda}{|u|}\,\delta_{ij}.$$ -/
theorem integral_coord_mul_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i j : Fin d) :
    ∫ n, n i * n j ∂vdfapMeasure d u lam =
      (lam / |u|) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hadd := (integral_inner_and_sq_vdfapMeasure d hu hlam (e_i + e_j)).2
  have hsub := (integral_inner_and_sq_vdfapMeasure d hu hlam (e_i - e_j)).2
  have hint_add : Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪e_i + e_j, n⟫ ^ 2)
      (vdfapMeasure d u lam) :=
    ((innerSL ℝ (e_i + e_j)).comp_memLp' (memLp_id_vdfapMeasure d hu hlam)).integrable_sq
  have hint_sub : Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪e_i - e_j, n⟫ ^ 2)
      (vdfapMeasure d u lam) :=
    ((innerSL ℝ (e_i - e_j)).comp_memLp' (memLp_id_vdfapMeasure d hu hlam)).integrable_sq
  have hpt (n : EuclideanSpace ℝ (Fin d)) :
      n i * n j = (1 / 4 : ℝ) * (⟪e_i + e_j, n⟫ ^ 2 - ⟪e_i - e_j, n⟫ ^ 2) := by
    have hi : ⟪e_i, n⟫ = n i := by simp [e_i, EuclideanSpace.inner_single_left]
    have hj : ⟪e_j, n⟫ = n j := by simp [e_j, EuclideanSpace.inner_single_left]
    rw [inner_add_left, inner_sub_left, hi, hj]
    ring
  have hnorm_pol : (1 / 4 : ℝ) * (‖e_i + e_j‖ ^ 2 - ‖e_i - e_j‖ ^ 2) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    have hij : ⟪e_i, e_j⟫ = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      simp [e_i, e_j, EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
    rw [norm_add_sq_real, norm_sub_sq_real, hij]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hint_add hint_sub, hadd, hsub, ← hnorm_pol]
  ring

/-- The correlation / second-moment matrix $\mathbb{E}[\boldsymbol{N}\boldsymbol{N}^\intercal]$
of `vdfapMeasure d u lam` equals $(\lambda / |u|) \mathbb{I}_d$. -/
theorem secondMomentMatrix_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ProbabilityTheory.secondMomentMatrix (vdfapMeasure d u lam) id =
      (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simpa [ProbabilityTheory.secondMomentMatrix_apply] using
    integral_coord_mul_vdfapMeasure d hu hlam i j

/-- The correlation / second-moment matrix $\mathbb{E}[\boldsymbol{N}\boldsymbol{N}^\intercal]$
of `vdfapMeasure d u lam` equals $-\nabla^2 \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{0})$. -/
theorem secondMomentMatrix_vdfapMeasure_eq_neg_hessian (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ProbabilityTheory.secondMomentMatrix (vdfapMeasure d u lam) id =
      -vdfapCFHessianMatrix d u lam 0 := by
  rw [secondMomentMatrix_vdfapMeasure d hu hlam, neg_vdfapCFHessianMatrix_zero d hu lam]

/-- Second mixed coordinate derivative of `charFun (vdfapMeasure d u lam)` equals the
`(i, j)`-entry of the CF Hessian matrix. -/
theorem second_deriv_charFun_vdfapMeasure_coord (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i j : Fin d) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam)
        (s • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1)) 0) 0 =
      (vdfapCFHessianMatrix d u lam 0 i j : ℂ) := by
  have hinner :
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam)
        (s • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1)) 0) =
      fun s : ℝ ↦ (vdfapCFGrad d u lam (0 + s • EuclideanSpace.single i 1) j : ℂ) := by
    ext s
    rw [zero_add]
    exact deriv_charFun_vdfapMeasure_coord d hu hlam (s • EuclideanSpace.single i 1) j
  rw [hinner, (hasDerivAt_vdfapCFGrad_coord d hu lam 0 j i).ofReal_comp.deriv,
    vdfapCFHessianMatrix_symm]

/-- Complex characteristic-function second-derivative identity:
$$\mathbb{E}[N_i N_j] = -\left.\frac{\partial^2}{\partial \omega_i \partial \omega_j}
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})\right|_{\boldsymbol{\omega}=\boldsymbol{0}}.$$ -/
theorem secondMomentMatrix_eq_neg_second_deriv_charFun_vdfapMeasure (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (i j : Fin d) :
    ((ProbabilityTheory.secondMomentMatrix (vdfapMeasure d u lam) id i j : ℝ) : ℂ) =
      -deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ charFun (vdfapMeasure d u lam)
        (s • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1)) 0) 0 := by
  rw [second_deriv_charFun_vdfapMeasure_coord d hu hlam i j,
    secondMomentMatrix_vdfapMeasure_eq_neg_hessian d hu hlam, Matrix.neg_apply,
    Complex.ofReal_neg]

/-- The covariance matrix `TauCeti.covMatrix (vdfapMeasure d u lam)` coincides with the
correlation matrix $(\lambda / |u|) \mathbb{I}_d$. -/
theorem covMatrix_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    TauCeti.covMatrix (vdfapMeasure d u lam) =
      (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  have hsteiner := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer
    (memLp_id_vdfapMeasure d hu hlam)
  simp only [Measure.map_id, id_eq, integral_id_vdfapMeasure d hu hlam,
    secondMomentMatrix_vdfapMeasure d hu hlam] at hsteiner
  have hzero : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin d)).ofLp
      (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hzero, add_zero] at hsteiner
  exact hsteiner.symm

/-- Each component $N_i$ of $\boldsymbol{N} \sim \mathrm{VDFAP}^{(d)}(u, \lambda)$ has variance
$\lambda / |u|$ (Section 3.A). -/
theorem variance_coord_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i : Fin d) :
    Var[fun n : EuclideanSpace ℝ (Fin d) ↦ n i; vdfapMeasure d u lam] = lam / |u| := by
  have h := congrFun (congrFun (covMatrix_vdfapMeasure d hu hlam) i) i
  rw [← covariance_self (by fun_prop)]
  simpa [TauCeti.covMatrix_apply] using h

/-- Distinct components $N_i, N_j$ ($i \ne j$) of $\boldsymbol{N} \sim
\mathrm{VDFAP}^{(d)}(u, \lambda)$ are uncorrelated (Section 3.A). -/
theorem covariance_coord_vdfapMeasure_of_ne (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {i j : Fin d} (hij : i ≠ j) :
    cov[fun n : EuclideanSpace ℝ (Fin d) ↦ n i,
      fun n : EuclideanSpace ℝ (Fin d) ↦ n j; vdfapMeasure d u lam] = 0 := by
  have h := congrFun (congrFun (covMatrix_vdfapMeasure d hu hlam) i) j
  simpa [TauCeti.covMatrix_apply, Matrix.one_apply, hij] using h

/-- In every dimension $d \ge 2$, any two distinct coordinates $N_i, N_j$ ($i \ne j$) of
$\boldsymbol{N} \sim \mathrm{VDFAP}^{(d)}(u, \lambda)$ are uncorrelated yet not independent
(Section 3.A). -/
theorem not_indepFun_coords_vdfapMeasure {d : ℕ} {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {i j : Fin d} (hij : i ≠ j) :
    ¬ ProbabilityTheory.IndepFun
      (fun n : EuclideanSpace ℝ (Fin d) ↦ n i)
      (fun n : EuclideanSpace ℝ (Fin d) ↦ n j)
      (vdfapMeasure d u lam) := by
  intro hindep
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hXi : (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) = innerSL ℝ e_i := by
    ext n; simp [e_i, EuclideanSpace.inner_single_left]
  have hXj : (fun n : EuclideanSpace ℝ (Fin d) ↦ n j) = innerSL ℝ e_j := by
    ext n; simp [e_j, EuclideanSpace.inner_single_left]
  have hadd : (fun n : EuclideanSpace ℝ (Fin d) ↦ n i + n j) = innerSL ℝ (e_i + e_j) := by
    ext n; simp [e_i, e_j, EuclideanSpace.inner_single_left]
  have hcf := congrFun
    (hindep.charFun_map_fun_add_eq_mul
      (by rw [hXi]; fun_prop) (by rw [hXj]; fun_prop)) 1
  simp only [Pi.mul_apply, hadd, hXi, hXj,
    charFun_map_innerSL_vdfapMeasure d hu hlam, one_pow, one_mul,
    ← Complex.ofReal_mul, ← Real.exp_add] at hcf
  have hei : ‖e_i‖ ^ 2 = 1 := by simp [e_i]
  have hej : ‖e_j‖ ^ 2 = 1 := by simp [e_j]
  have heij : ‖e_i + e_j‖ ^ 2 = 2 := by
    have hij0 : ⟪e_i, e_j⟫ = 0 := by
      simp [e_i, e_j, EuclideanSpace.inner_single_left, hij.symm]
    rw [norm_add_sq_real, hei, hej, hij0]
    ring
  rw [hei, hej, heij] at hcf
  have hexp := Real.exp_injective (Complex.ofReal_injective hcf)
  have hlin : Real.sqrt (2 + |u| ^ 2) + |u| = 2 * Real.sqrt (1 + |u| ^ 2) := by
    have : Real.sqrt (2 + |u| ^ 2) - |u| =
        (Real.sqrt (1 + |u| ^ 2) - |u|) + (Real.sqrt (1 + |u| ^ 2) - |u|) := by
      nlinarith [hlam, hexp]
    linarith
  have hsq1 : |u| * Real.sqrt (2 + |u| ^ 2) = 1 + |u| ^ 2 := by
    have h := congrArg (· ^ 2) hlin
    have hs2 : Real.sqrt (2 + |u| ^ 2) ^ 2 = 2 + |u| ^ 2 := Real.sq_sqrt (by positivity)
    have hs1 : Real.sqrt (1 + |u| ^ 2) ^ 2 = 1 + |u| ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hsq2 := congrArg (· ^ 2) hsq1
  have hs2 : Real.sqrt (2 + |u| ^ 2) ^ 2 = 2 + |u| ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Specialization of `not_indepFun_coords_vdfapMeasure` to $d = 2$ (Section 3.A). -/
theorem not_indepFun_coords_vdfapMeasure_two {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ¬ ProbabilityTheory.IndepFun
      (fun n : EuclideanSpace ℝ (Fin 2) ↦ n 0)
      (fun n : EuclideanSpace ℝ (Fin 2) ↦ n 1)
      (vdfapMeasure 2 u lam) :=
  not_indepFun_coords_vdfapMeasure hu hlam (by decide : (0 : Fin 2) ≠ 1)

end Papers.arxiv_2305_02706

end
