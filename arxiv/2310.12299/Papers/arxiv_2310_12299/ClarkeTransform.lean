module

/- Source paper attribution (adapted work):
   Adapted from: Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano,
   "Instantaneous Frequency Estimation in Unbalanced Systems Using Affine Differential Geometry",
   arXiv:2310.12299 (v2), https://arxiv.org/abs/2310.12299.
   Copyright (c) 2023 Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.PlaneCurve
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Power-Invariant Clarke Transform and Geometric Instantaneous Frequency Estimators

This module formalizes the differential-geometric voltage representation, the power-invariant Clarke
$(\alpha, \beta)$ projection of three-phase signals, and the affine and Frenet instantaneous
frequency estimators for planar voltage trajectories:

1. **Faraday flux–voltage curve identification**: `faradayVoltage` maps a
generalized
   magnetic-flux trajectory $\varphi : \mathbb{R} \to E$ to the induced voltage
   $v(t) = -\dot{\varphi}(t)$. Under the sign convention $\varphi(t) = -x(t)$, the voltage curve
   identifies with the velocity $\dot{x}(t)$ (`faradayVoltage_neg`),
   identifying the planar
   bracket $[v(t), \dot{v}(t)]$ with the affine Wronskian $[\dot{x}(t), \ddot{x}(t)]$
   (`planarDetForm_faradayVoltage_deriv`).
2. **Power-invariant Clarke transform**: `clarkeMatrix` and
`clarkeTransform` map
   three-phase `abc` signals in `EuclideanSpace ℝ (Fin 3)` onto planar $(\alpha, \beta)$ signals in
   `EuclideanSpace ℝ (Fin 2)`. We establish adjoint representation
   (`clarkeTransform_adjoint`), coisometry
   (`clarkeMatrix_mul_transpose`,
   `clarkeTransform_comp_adjoint`), surjectivity
   (`clarkeTransform_surjective`),
   exact zero-sequence kernel (`clarkeTransform_eq_zero_iff`), the
   Pythagorean norm
   decomposition (`norm_clarkeTransform_sq_add_zeroSeq_sq`), first- and
   second-derivative
   commutation, and the Cauchy–Binet cyclic phase-pair bracket formula
   (`planarDetForm_clarkeTransform`).
3. **Affine and Frenet instantaneous frequency estimators**:
`affineInstFreq` ($\omega_a$)
   and `frenetInstFreq` ($\omega_\kappa$) define the affine
   Wronskian-ratio estimator and the
   Euclidean angular-speed estimator on planar curves. We prove full $\mathrm{GL}_2(\mathbb{R})$
   invariance of $\omega_a$ (`affineInstFreq_linear_comp`), per-unit and
   radial-modulation
   invariance of $\omega_\kappa$ (`frenetInstFreq_smul_fun`,
   `frenetInstFreq_smul`),
   $\mathrm{O}(2)$ signed covariance
   (`frenetInstFreq_linearIsometryEquiv_comp`), the planar
   Lagrange normal-acceleration identity
   (`norm_curveNormalAccel_mul_norm_deriv`), and the
   exact bridge $|\omega_\kappa(\dot{x})(t)| = \|\dot{x}(t)\|\,\kappa_x(t)$ to Euclidean Frenet
   curvature (`abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature`).

## Main declarations

- `faradayVoltage`, `faradayVoltage_neg`,
  `deriv_faradayVoltage_neg`,
  `iteratedDeriv_two_faradayVoltage_neg`,
  `planarDetForm_faradayVoltage_deriv`.
- `clarkeMatrix`, `clarkeTransform`,
  `clarkeTransform_apply_zero`,
  `clarkeTransform_apply_one`,
  `clarkeTransform_apply_one_eq_inv_sqrt_two`,
  `clarkeMatrix_mul_transpose`,
  `clarkeTransform_adjoint`,
  `clarkeTransform_comp_adjoint`,
  `clarkeTransform_surjective`,
  `clarkeTransform_eq_zero_iff`,
  `norm_clarkeTransform_sq_add_zeroSeq_sq`,
  `planarDetForm_clarkeTransform`.
- `affineInstFreq`,
  `affineInstFreq_linear_comp`,
  `affineInstFreq_smul`,
  `frenetInstFreq`, `frenetInstFreq_smul_fun`,
  `frenetInstFreq_smul`,
  `frenetInstFreq_linearIsometryEquiv_comp`,
  `norm_curveNormalAccel_mul_norm_deriv`,
  `abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature`.

## Source correspondence

- `freqaffine.tex` (`arXiv:2310.12299v2`):
  - `\label{sec.theory}`, `\label{eq:flux}`: `faradayVoltage`,
    `faradayVoltage_def`,
    `faradayVoltage_apply`,
    `faradayVoltage_const`,
    `faradayVoltage_neg`,
    `faradayVoltage_neg_eq`,
    `deriv_faradayVoltage_neg`,
    `iteratedDeriv_two_faradayVoltage_neg`,
    `planarDetForm_faradayVoltage_deriv`.
  - `\label{eq:vabc}`, `\label{eq:clarke}`:
    `clarkeMatrix`,
    `clarkeMatrix_def`, `clarkeTransform`,
    `clarkeTransform_def`,
    `clarkeTransform_apply_zero`,
    `clarkeTransform_apply_one`,
    `clarkeTransform_apply_one_eq_inv_sqrt_two`,
    `clarkeMatrix_mul_transpose`,
    `clarkeTransform_adjoint`,
    `clarkeTransform_comp_adjoint`,
    `clarkeTransform_surjective`,
    `clarkeTransform_eq_zero_iff`,
    `norm_clarkeTransform_sq_add_zeroSeq_sq`,
    `norm_clarkeTransform_le`,
    `norm_clarkeTransform_eq_norm_iff`,
    `hasDerivAt_clarkeTransform_comp`,
    `deriv_clarkeTransform_comp`,
    `deriv_deriv_clarkeTransform_comp`,
    `planarDetForm_clarkeTransform`.
  - `\label{eq:omega_o}`, `\label{eq:IF}`: `affineInstFreq`,
    `affineInstFreq_def`,
    `affineInstFreq_apply`,
    `affineInstFreq_const`,
    `affineInstFreq_nonneg`,
    `affineInstFreq_sq`,
    `affineInstFreq_eq_sqrt_affineWronskian_div`,
    `affineInstFreq_faradayVoltage_neg`,
    `affineInstFreq_linear_comp`,
    `affineInstFreq_smul`.
  - `\label{sec.case}` (Frenet estimator $\omega_\kappa$ and per-unit scaling):
    `frenetInstFreq`, `frenetInstFreq_def`,
    `frenetInstFreq_apply`,
    `frenetInstFreq_const`,
    `frenetInstFreq_smul_fun`,
    `frenetInstFreq_smul`,
    `frenetInstFreq_linearIsometryEquiv_comp`,
    `norm_curveNormalAccel_mul_norm_deriv`,
    `abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature`,
    `abs_frenetInstFreq_faradayVoltage_neg`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2310_12299

open Affine

section CalculusHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma deriv_clm_comp (T : E →L[ℝ] F) {v : ℝ → E} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (T ∘ v) t = T (deriv v t) :=
  (T.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt).deriv

private lemma deriv_deriv_clm_comp (T : E →L[ℝ] F) {v : ℝ → E} {t : ℝ} (hv : ContDiffAt ℝ 2 v t) :
    deriv (deriv (T ∘ v)) t = T (deriv (deriv v) t) := by
  have hev : deriv (T ∘ v) =ᶠ[𝓝 t] fun s ↦ T (deriv v s) := by
    filter_upwards [hv.eventually (by simp)] with s hs
    exact deriv_clm_comp T
      ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  exact hev.deriv_eq.trans
    (T.hasFDerivAt.comp_hasDerivAt t
      ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

end CalculusHelpers

section FaradayFluxVoltage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Faraday's law voltage $v(t) = -\dot{\varphi}(t)$ associated with a magnetic-flux trajectory
$\varphi : \mathbb{R} \to E$ at time $t \in \mathbb{R}$. -/
noncomputable def faradayVoltage (φ : ℝ → E) (t : ℝ) : E :=
  -deriv φ t

/-- Definitional equality for `faradayVoltage`. -/
lemma faradayVoltage_def (φ : ℝ → E) : faradayVoltage φ = fun t ↦ -deriv φ t := by
  rfl

/-- Pointwise evaluation of `faradayVoltage` at time `t`. -/
@[grind =]
lemma faradayVoltage_apply (φ : ℝ → E) (t : ℝ) : faradayVoltage φ t = -deriv φ t := by
  rfl

/-- A constant magnetic-flux curve induces zero Faraday voltage everywhere. -/
@[simp]
lemma faradayVoltage_const (c : E) (t : ℝ) : faradayVoltage (fun _ ↦ c) t = 0 := by
  rw [faradayVoltage_apply, deriv_const, neg_zero]

/-- Under the flux–position identification $\varphi(t) = -x(t)$, the Faraday voltage $v(t) =
-\dot{\varphi}(t)$ coincides pointwise with the curve velocity $\dot{x}(t)$. -/
theorem faradayVoltage_neg (x : ℝ → E) (t : ℝ) : faradayVoltage (-x) t = deriv x t := by
  rw [faradayVoltage_apply, deriv.neg, neg_neg]

/-- Functional form of `faradayVoltage_neg`: `faradayVoltage (-x) = deriv
x`. -/
theorem faradayVoltage_neg_eq (x : ℝ → E) : faradayVoltage (-x) = deriv x :=
  funext (faradayVoltage_neg x)

/-- First time derivative of the Faraday voltage associated with $\varphi = -x$:
$\dot{v}(t) = \ddot{x}(t)$. -/
theorem deriv_faradayVoltage_neg (x : ℝ → E) (t : ℝ) :
    deriv (faradayVoltage (-x)) t = deriv (deriv x) t := by
  rw [faradayVoltage_neg_eq]

/-- Second time derivative of the Faraday voltage associated with $\varphi = -x$:
$\ddot{v}(t) = \dddot{x}(t)$. -/
theorem iteratedDeriv_two_faradayVoltage_neg (x : ℝ → E) (t : ℝ) :
    deriv (deriv (faradayVoltage (-x))) t = deriv (deriv (deriv x)) t := by
  rw [faradayVoltage_neg_eq]

/-- For a planar position curve $x : \mathbb{R} \to \mathbb{R}^2$ and $\varphi = -x$, the bracket
$[v(t), \dot{v}(t)]$ of the Faraday voltage equals the affine Wronskian $[\dot{x}(t), \ddot{x}(t)]$.
-/
theorem planarDetForm_faradayVoltage_deriv (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarDetForm ![faradayVoltage (-x) t, deriv (faradayVoltage (-x)) t] =
      affineWronskian planarDetForm x t := by
  rw [faradayVoltage_neg, deriv_faradayVoltage_neg, affineWronskian_apply]

end FaradayFluxVoltage

section ClarkeTransform

/-- The $2 \times 3$ power-invariant Clarke transformation matrix mapping three-phase coordinates
$(v_{\mathrm{a}}, v_{\mathrm{b}}, v_{\mathrm{c}})$ to planar $(\alpha, \beta)$ coordinates:
$$C = \sqrt{\frac{2}{3}}
\begin{bmatrix} 1 & -\frac{1}{2} & -\frac{1}{2} \\
0 & \frac{\sqrt{3}}{2} & -\frac{\sqrt{3}}{2} \end{bmatrix}.$$ -/
noncomputable def clarkeMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Real.sqrt (2 / 3) •
    Matrix.of ![![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)]]

/-- Definitional equality for `clarkeMatrix`. -/
lemma clarkeMatrix_def :
    clarkeMatrix = Real.sqrt (2 / 3) •
      Matrix.of ![![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)]] := by
  rfl

/-- The power-invariant Clarke transform as a continuous linear map from three-phase Euclidean
space `EuclideanSpace ℝ (Fin 3)` to the $(\alpha, \beta)$ plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def clarkeTransform : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin clarkeMatrix).toContinuousLinearMap

/-- Definitional equality for `clarkeTransform`. -/
lemma clarkeTransform_def :
    clarkeTransform = (Matrix.toEuclideanLin clarkeMatrix).toContinuousLinearMap := by
  rfl

/-- Explicit $\alpha$-axis component of the power-invariant Clarke transform:
$v_\alpha = \sqrt{2 / 3}\,(v_{\mathrm{a}} - v_{\mathrm{b}} / 2 - v_{\mathrm{c}} / 2)$. -/
@[simp, grind =]
theorem clarkeTransform_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    clarkeTransform v 0 = Real.sqrt (2 / 3) * (v 0 - v 1 / 2 - v 2 / 2) := by
  rw [clarkeTransform_def, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, clarkeMatrix_def]
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  ring

/-- Explicit $\beta$-axis component of the power-invariant Clarke transform in Clarke-matrix
entries:
$v_\beta = \sqrt{2 / 3}\,((\sqrt{3} / 2)\,v_{\mathrm{b}} - (\sqrt{3} / 2)\,v_{\mathrm{c}})$. -/
@[simp, grind =]
theorem clarkeTransform_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    clarkeTransform v 1 =
      Real.sqrt (2 / 3) * (Real.sqrt 3 / 2 * v 1 - Real.sqrt 3 / 2 * v 2) := by
  rw [clarkeTransform_def, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, clarkeMatrix_def]
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  ring

private lemma sqrt_two_div_three_mul_sqrt_three_div_two :
    Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = (Real.sqrt 2)⁻¹ := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  have h3 : (0 : ℝ) < 3 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr h3
  rw [Real.sqrt_div h2 3]
  apply mul_right_cancel₀ hs2
  calc
    Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) * Real.sqrt 2
        = (Real.sqrt 3 / Real.sqrt 3) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
    _ = 1 := by rw [div_self hs3, Real.mul_self_sqrt h2]; norm_num
    _ = (Real.sqrt 2)⁻¹ * Real.sqrt 2 := (inv_mul_cancel₀ hs2).symm

/-- Simplified $\beta$-axis component of the power-invariant Clarke transform:
$v_\beta = (\sqrt{2})^{-1}(v_{\mathrm{b}} - v_{\mathrm{c}})$. -/
theorem clarkeTransform_apply_one_eq_inv_sqrt_two (v : EuclideanSpace ℝ (Fin 3)) :
    clarkeTransform v 1 = (Real.sqrt 2)⁻¹ * (v 1 - v 2) := by
  calc
    clarkeTransform v 1
        = (Real.sqrt (2 / 3) * (Real.sqrt 3 / 2)) * (v 1 - v 2) := by
          rw [clarkeTransform_apply_one]; ring
    _ = (Real.sqrt 2)⁻¹ * (v 1 - v 2) := by rw [sqrt_two_div_three_mul_sqrt_three_div_two]

/-- The rows of `clarkeMatrix` are orthonormal: $C C^\top = I_2$. -/
theorem clarkeMatrix_mul_transpose : clarkeMatrix * clarkeMatrix.transpose = 1 := by
  have hs23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
    Real.mul_self_sqrt (by positivity)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by positivity)
  ext i j
  rw [clarkeMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs23,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true] <;>
    nlinarith [hs3]

/-- The Hilbert-space adjoint of `clarkeTransform` is induced by
`clarkeMatrix.transpose`. -/
theorem clarkeTransform_adjoint :
    clarkeTransform.adjoint =
      (Matrix.toEuclideanLin clarkeMatrix.transpose).toContinuousLinearMap := by
  rw [clarkeTransform_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The power-invariant Clarke transform is a coisometry:
`clarkeTransform ∘L clarkeTransform.adjoint = id`. -/
theorem clarkeTransform_comp_adjoint :
    clarkeTransform.comp clarkeTransform.adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext u i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, clarkeTransform_adjoint,
    clarkeTransform_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    clarkeMatrix_mul_transpose, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The power-invariant Clarke transform is surjective onto `EuclideanSpace ℝ (Fin 2)`. -/
theorem clarkeTransform_surjective : Function.Surjective clarkeTransform :=
  Function.RightInverse.surjective
    (fun y ↦ DFunLike.congr_fun clarkeTransform_comp_adjoint y)

/-- Exact kernel characterization (zero-sequence annihilation): `clarkeTransform v = 0` if and only
if all three phase components coincide ($v_{\mathrm{a}} = v_{\mathrm{b}} = v_{\mathrm{c}}$). -/
@[grind =]
theorem clarkeTransform_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    clarkeTransform v = 0 ↔ v 0 = v 1 ∧ v 1 = v 2 := by
  have hs23 : Real.sqrt (2 / 3) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.zero_apply, clarkeTransform_apply_zero, clarkeTransform_apply_one_eq_inv_sqrt_two,
    mul_eq_zero, hs23, hs2, false_or]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Pythagorean zero-sequence norm decomposition for the power-invariant Clarke transform:
$\|C v\|^2 + ((v_{\mathrm{a}} + v_{\mathrm{b}} + v_{\mathrm{c}}) / \sqrt{3})^2 = \|v\|^2$. -/
theorem norm_clarkeTransform_sq_add_zeroSeq_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖clarkeTransform v‖ ^ 2 + ((v 0 + v 1 + v 2) / Real.sqrt 3) ^ 2 = ‖v‖ ^ 2 := by
  have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, clarkeTransform_apply_zero,
    clarkeTransform_apply_one_eq_inv_sqrt_two, mul_pow, inv_pow, div_pow, hs23, hs2, hs3]
  ring

/-- The power-invariant Clarke transform is norm-nonincreasing: $\|C v\| \le \|v\|$. -/
theorem norm_clarkeTransform_le (v : EuclideanSpace ℝ (Fin 3)) :
    ‖clarkeTransform v‖ ≤ ‖v‖ := by
  have hsq : ‖clarkeTransform v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [norm_clarkeTransform_sq_add_zeroSeq_sq v,
      sq_nonneg ((v 0 + v 1 + v 2) / Real.sqrt 3)]
  nlinarith [norm_nonneg (clarkeTransform v), norm_nonneg v]

/-- The power-invariant Clarke transform preserves the Euclidean norm of `v` if and only if the
zero-sequence sum vanishes ($v_{\mathrm{a}} + v_{\mathrm{b}} + v_{\mathrm{c}} = 0$). -/
theorem norm_clarkeTransform_eq_norm_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖clarkeTransform v‖ = ‖v‖ ↔ v 0 + v 1 + v 2 = 0 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hnonneg : 0 ≤ ‖clarkeTransform v‖ ∧ 0 ≤ ‖v‖ := ⟨norm_nonneg _, norm_nonneg _⟩
  rw [← sq_eq_sq₀ hnonneg.1 hnonneg.2]
  constructor
  · intro hsq
    have hzero_sq : ((v 0 + v 1 + v 2) / Real.sqrt 3) ^ 2 = 0 := by
      linarith [norm_clarkeTransform_sq_add_zeroSeq_sq v]
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hzero_sq)).resolve_right hs3
  · intro hsum
    have hpyth := norm_clarkeTransform_sq_add_zeroSeq_sq v
    rw [hsum, zero_div, zero_pow two_ne_zero, add_zero] at hpyth
    exact hpyth

/-- First derivative of a three-phase trajectory composed with
`clarkeTransform`
(`HasDerivAt` form). -/
theorem hasDerivAt_clarkeTransform_comp {v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (clarkeTransform ∘ v) (clarkeTransform v') t :=
  clarkeTransform.hasFDerivAt.comp_hasDerivAt t hv

/-- First derivative of a differentiable three-phase trajectory composed with
`clarkeTransform`. -/
theorem deriv_clarkeTransform_comp {v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hv : DifferentiableAt ℝ v t) :
    deriv (clarkeTransform ∘ v) t = clarkeTransform (deriv v t) :=
  deriv_clm_comp clarkeTransform hv

/-- Second derivative of a $C^2$ three-phase trajectory composed with
`clarkeTransform`. -/
theorem deriv_deriv_clarkeTransform_comp {v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hv : ContDiffAt ℝ 2 v t) :
    deriv (deriv (clarkeTransform ∘ v)) t = clarkeTransform (deriv (deriv v) t) :=
  deriv_deriv_clm_comp clarkeTransform hv

/-- **Cauchy–Binet planar bracket identity** for the power-invariant Clarke transform:
$$[C u, C w] = \frac{1}{\sqrt{3}}\bigl((u_0 w_1 - u_1 w_0) + (u_1 w_2 - u_2 w_1) +
(u_2 w_0 - u_0 w_2)\bigr).$$ -/
theorem planarDetForm_clarkeTransform (u w : EuclideanSpace ℝ (Fin 3)) :
    planarDetForm ![clarkeTransform u, clarkeTransform w] =
      (Real.sqrt 3)⁻¹ *
        ((u 0 * w 1 - u 1 * w 0) + (u 1 * w 2 - u 2 * w 1) + (u 2 * w 0 - u 0 * w 2)) := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hcoef : Real.sqrt (2 / 3) * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
    rw [Real.sqrt_div h2 3, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hs2, one_mul]
  rw [planarDetForm_apply, clarkeTransform_apply_zero, clarkeTransform_apply_one_eq_inv_sqrt_two,
    clarkeTransform_apply_one_eq_inv_sqrt_two, clarkeTransform_apply_zero]
  calc
    Real.sqrt (2 / 3) * (u 0 - u 1 / 2 - u 2 / 2) * ((Real.sqrt 2)⁻¹ * (w 1 - w 2)) -
          (Real.sqrt 2)⁻¹ * (u 1 - u 2) * (Real.sqrt (2 / 3) * (w 0 - w 1 / 2 - w 2 / 2))
        = (Real.sqrt (2 / 3) * (Real.sqrt 2)⁻¹) *
            ((u 0 * w 1 - u 1 * w 0) + (u 1 * w 2 - u 2 * w 1) + (u 2 * w 0 - u 0 * w 2)) := by
          ring
    _ = (Real.sqrt 3)⁻¹ *
          ((u 0 * w 1 - u 1 * w 0) + (u 1 * w 2 - u 2 * w 1) + (u 2 * w 0 - u 0 * w 2)) := by
        rw [hcoef]

end ClarkeTransform

section InstantaneousFrequencyEstimators

/-- The **affine instantaneous frequency estimator**
$$\omega_a(v)(t) := \sqrt{\frac{[\dot{v}(t), \ddot{v}(t)]}{[v(t), \dot{v}(t)]}}$$
of a planar trajectory $v : \mathbb{R} \to \mathbb{R}^2$ at time $t \in \mathbb{R}$. -/
noncomputable def affineInstFreq (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.sqrt (planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t])

/-- Definitional equality for `affineInstFreq`. -/
lemma affineInstFreq_def (v : ℝ → EuclideanSpace ℝ (Fin 2)) :
    affineInstFreq v = fun t ↦
      Real.sqrt (planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t]) :=
  by rfl

/-- Pointwise evaluation of `affineInstFreq` at time `t`. -/
@[grind =]
lemma affineInstFreq_apply (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineInstFreq v t =
      Real.sqrt (planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t]) :=
  by rfl

/-- A constant planar signal has zero affine instantaneous frequency everywhere. -/
@[simp]
lemma affineInstFreq_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineInstFreq (fun _ ↦ c) t = 0 := by
  rw [affineInstFreq_apply, deriv_const, planarDetForm_apply]
  simp

/-- The affine instantaneous frequency estimator is everywhere nonnegative. -/
theorem affineInstFreq_nonneg (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ affineInstFreq v t :=
  Real.sqrt_nonneg _

/-- Squared affine instantaneous frequency when the bracket ratio
$[\dot{v}(t), \ddot{v}(t)] / [v(t), \dot{v}(t)]$ is nonnegative. -/
theorem affineInstFreq_sq {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : 0 ≤ planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t]) :
    affineInstFreq v t ^ 2 =
      planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t] := by
  rw [affineInstFreq_apply, Real.sq_sqrt h]

/-- Expression of `affineInstFreq` via `Affine.affineWronskian` in the
numerator. -/
theorem affineInstFreq_eq_sqrt_affineWronskian_div (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineInstFreq v t =
      Real.sqrt (affineWronskian planarDetForm v t / planarDetForm ![v t, deriv v t]) := by
  rw [affineInstFreq_apply, affineWronskian_apply]

/-- For a flux trajectory $\varphi = -x$, `affineInstFreq` equals the
square root of the
ratio of the affine Wronskian of $\dot{x}$ to the affine Wronskian of $x$. -/
theorem affineInstFreq_faradayVoltage_neg (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineInstFreq (faradayVoltage (-x)) t =
      Real.sqrt
        (affineWronskian planarDetForm (deriv x) t / affineWronskian planarDetForm x t) := by
  rw [affineInstFreq_eq_sqrt_affineWronskian_div, planarDetForm_faradayVoltage_deriv,
    faradayVoltage_neg_eq]

/-- **General $\mathrm{GL}_2(\mathbb{R})$ linear invariance** of the affine instantaneous frequency
estimator: for any invertible linear transformation $L : \mathbb{R}^2 \to_L \mathbb{R}^2$ and any
$C^2$ trajectory $v$ at $t$, $\omega_a(L \circ v)(t) = \omega_a(v)(t)$. -/
theorem affineInstFreq_linear_comp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : LinearMap.det L.toLinearMap ≠ 0) {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv : ContDiffAt ℝ 2 v t) :
    affineInstFreq (L ∘ v) t = affineInstFreq v t := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hv1 : DifferentiableAt ℝ v t :=
    (hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  rw [affineInstFreq_apply, affineInstFreq_apply, deriv_clm_comp L hv1, deriv_deriv_clm_comp L hv,
    Function.comp_apply]
  change Real.sqrt
      (planarDetForm ![L.toLinearMap (deriv v t), L.toLinearMap (deriv (deriv v) t)] /
        planarDetForm ![L.toLinearMap (v t), L.toLinearMap (deriv v t)]) =
    Real.sqrt (planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t])
  rw [alternatingTwoForm_comp_linearMap hfin planarDetForm L.toLinearMap,
    alternatingTwoForm_comp_linearMap hfin planarDetForm L.toLinearMap, mul_div_mul_left _ _ hL]

/-- **Per-unit nonzero scalar rescaling invariance** of `affineInstFreq`.
-/
theorem affineInstFreq_smul {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ContDiffAt ℝ 2 v t) :
    affineInstFreq (fun s ↦ c • v s) t = affineInstFreq v t := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hL : LinearMap.det L.toLinearMap ≠ 0 := by
    change LinearMap.det (c • LinearMap.id) ≠ 0
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ hc
  exact affineInstFreq_linear_comp L hL h

/-- The **Frenet instantaneous frequency estimator**
$$\omega_\kappa(v)(t) := \frac{[v(t), \dot{v}(t)]}{\|v(t)\|^2}$$
of a planar trajectory $v : \mathbb{R} \to \mathbb{R}^2$ at time $t \in \mathbb{R}$. -/
noncomputable def frenetInstFreq (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  planarDetForm ![v t, deriv v t] / ‖v t‖ ^ 2

/-- Definitional equality for `frenetInstFreq`. -/
lemma frenetInstFreq_def (v : ℝ → EuclideanSpace ℝ (Fin 2)) :
    frenetInstFreq v = fun t ↦ planarDetForm ![v t, deriv v t] / ‖v t‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `frenetInstFreq` at time `t`. -/
@[grind =]
lemma frenetInstFreq_apply (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frenetInstFreq v t = planarDetForm ![v t, deriv v t] / ‖v t‖ ^ 2 := by
  rfl

/-- A constant planar signal has zero Frenet instantaneous frequency everywhere. -/
@[simp]
lemma frenetInstFreq_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frenetInstFreq (fun _ ↦ c) t = 0 := by
  rw [frenetInstFreq_apply, deriv_const, planarDetForm_apply]
  simp

/-- **Radial amplitude-modulation invariance** of `frenetInstFreq`:
multiplying a
differentiable planar trajectory $v$ by any differentiable scalar envelope $R : \mathbb{R} \to
\mathbb{R}$ with $R(t) \neq 0$ leaves $\omega_\kappa$ unchanged at $t$. -/
theorem frenetInstFreq_smul_fun {R : ℝ → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hRt : R t ≠ 0) (hR : DifferentiableAt ℝ R t) (hv : DifferentiableAt ℝ v t) :
    frenetInstFreq (fun s ↦ R s • v s) t = frenetInstFreq v t := by
  have hd : deriv (fun s ↦ R s • v s) t = deriv R t • v t + R t • deriv v t := by
    rw [add_comm]
    exact (hR.hasDerivAt.smul hv.hasDerivAt).deriv
  have hbr : planarDetForm ![R t • v t, deriv R t • v t + R t • deriv v t] =
      R t ^ 2 * planarDetForm ![v t, deriv v t] := by
    have hlin := alternatingTwoForm_linear_comb planarDetForm (R t) 0 (deriv R t) (R t)
      (v t) (deriv v t)
    simp only [zero_smul, add_zero] at hlin
    rw [hlin]; ring
  have hnorm : ‖R t • v t‖ ^ 2 = R t ^ 2 * ‖v t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [frenetInstFreq_apply, frenetInstFreq_apply, hd, hbr, hnorm,
    mul_div_mul_left _ _ (pow_ne_zero 2 hRt)]

/-- **Per-unit nonzero constant rescaling invariance** of
`frenetInstFreq`. -/
theorem frenetInstFreq_smul {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} {c : ℝ} (hc : c ≠ 0)
    (hv : DifferentiableAt ℝ v t) :
    frenetInstFreq (fun s ↦ c • v s) t = frenetInstFreq v t :=
  frenetInstFreq_smul_fun hc (differentiableAt_const c) hv

/-- **Orthogonal $\mathrm{O}(2)$ signed covariance** of `frenetInstFreq`:
for any linear
isometry equivalence $L : \mathbb{R}^2 \simeq_{\ell i} \mathbb{R}^2$,
$\omega_\kappa(L \circ v)(t) = (\det L)\,\omega_\kappa(v)(t)$. -/
theorem frenetInstFreq_linearIsometryEquiv_comp
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frenetInstFreq (L ∘ v) t =
      LinearMap.det L.toLinearEquiv.toLinearMap * frenetInstFreq v t := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hd : deriv (L ∘ v) t = L (deriv v t) := by
    by_cases hv : DifferentiableAt ℝ v t
    · exact (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hv.hasDerivAt).deriv
    · have hLv : ¬ DifferentiableAt ℝ (L ∘ v) t := fun h ↦ hv <| by
        have hcomp :=
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t h
        simpa [Function.comp_def] using hcomp
      rw [deriv_zero_of_not_differentiableAt hLv, deriv_zero_of_not_differentiableAt hv, map_zero]
  rw [frenetInstFreq_apply, frenetInstFreq_apply, Function.comp_apply, hd, L.norm_map]
  change planarDetForm ![L.toLinearEquiv.toLinearMap (v t),
      L.toLinearEquiv.toLinearMap (deriv v t)] / ‖v t‖ ^ 2 =
    LinearMap.det L.toLinearEquiv.toLinearMap * (planarDetForm ![v t, deriv v t] / ‖v t‖ ^ 2)
  rw [alternatingTwoForm_comp_linearMap hfin planarDetForm L.toLinearEquiv.toLinearMap,
    mul_div_assoc]

/-- **Planar Lagrange identity for normal acceleration**: for any curve
$x : \mathbb{R} \to \mathbb{R}^2$,
$\|(\ddot{x}(t))^\perp\|\,\|\dot{x}(t)\| = |[\dot{x}(t), \ddot{x}(t)]|$. -/
theorem norm_curveNormalAccel_mul_norm_deriv (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖InnerProductGeometry.curveNormalAccel x t‖ * ‖deriv x t‖ =
      |planarDetForm ![deriv x t, deriv (deriv x) t]| := by
  set u := deriv x t
  set w := deriv (deriv x) t
  set n := InnerProductGeometry.curveNormalAccel x t
  by_cases hu : u = 0
  · simp [hu]
  · have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hnw : ⟪n, n⟫ = ⟪n, w⟫ := by
      nth_rw 2 [show n = w - (‖u‖ ^ 2)⁻¹ • ⟪w, u⟫ • u from
        InnerProductGeometry.curveNormalAccel_def x t]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        show ⟪n, u⟫ = 0 from InnerProductGeometry.inner_curveNormalAccel_deriv x t]
      ring
    have hnw2 : ‖n‖ ^ 2 * ‖u‖ ^ 2 = ‖w‖ ^ 2 * ‖u‖ ^ 2 - ⟪w, u⟫ ^ 2 := by
      have hexp : ⟪n, w⟫ = ‖w‖ ^ 2 - (‖u‖ ^ 2)⁻¹ * ⟪w, u⟫ ^ 2 := by
        rw [show n = w - (‖u‖ ^ 2)⁻¹ • ⟪w, u⟫ • u from
          InnerProductGeometry.curveNormalAccel_def x t,
          inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          real_inner_comm u w]
        ring
      rw [← real_inner_self_eq_norm_sq, hnw, hexp]
      field_simp [hu_sq]
    have hlag : ‖w‖ ^ 2 * ‖u‖ ^ 2 - ⟪w, u⟫ ^ 2 = (planarDetForm ![u, w]) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, planarDetForm_apply]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    refine (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp ?_
    rw [mul_pow, hnw2, hlag, sq_abs]

/-- **Bridge between `frenetInstFreq` and
`InnerProductGeometry.frenetCurvature`**: along the
velocity curve $v = \dot{x}$ of any planar curve $x : \mathbb{R} \to \mathbb{R}^2$,
$|\omega_\kappa(\dot{x})(t)| = \|\dot{x}(t)\|\,\kappa_x(t)$. -/
theorem abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    |frenetInstFreq (deriv x) t| = ‖deriv x t‖ * InnerProductGeometry.frenetCurvature x t := by
  rw [frenetInstFreq_apply, abs_div, abs_of_nonneg (sq_nonneg ‖deriv x t‖),
    ← norm_curveNormalAccel_mul_norm_deriv x t, InnerProductGeometry.frenetCurvature_def]
  ring

/-- Faraday-voltage form of
`abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature`: for
$\varphi = -x$ and $v = -\dot{\varphi} = \dot{x}$,
$|\omega_\kappa(v)(t)| = \|\dot{x}(t)\|\,\kappa_x(t)$. -/
theorem abs_frenetInstFreq_faradayVoltage_neg
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    |frenetInstFreq (faradayVoltage (-x)) t| =
      ‖deriv x t‖ * InnerProductGeometry.frenetCurvature x t := by
  rw [faradayVoltage_neg_eq, abs_frenetInstFreq_deriv_eq_norm_mul_frenetCurvature]

end InstantaneousFrequencyEstimators

end Papers.arxiv_2310_12299
