module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.Analysis.Calculus.SecondOrderTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# External Code AD Rules, Adjoint Duality, and Finite-Difference Bounds

Formalization of Section 2.3 ("External Code") and the associated forward and central
finite-difference convergence and quantitative truncation-error bounds from Ning and McDonnell,
*Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
Differentiation* (`arXiv:2306.15243v1`, `implicitad.tex`
lines 378–412 and Sections 3.1–3.3).

## Main declarations

* **External JVP, VJP, and finite-difference operators**:
  `jvpExternal`, `vjpExternal`,
  `forwardDiffJVP`, `centralDiffJVP`,
  `forwardDiffJacobian`, `centralDiffJacobian`
  (with `_def` and `@[simp, grind =] _apply` APIs).
* **External AD chain rules & adjoint duality**:
  `coordJacobian_external_comp`,
  `coordJacobian_external_comp_apply`,
  `jvpExternal_eq_fderiv`, `jvpExternal_comp`,
  `coordJacobian_col_eq_jvpExternal`,
  `transpose_coordJacobian_external_comp`,
  `transpose_coordJacobian_external_comp_apply`,
  `vjpExternal_eq_coordGrad_dotProduct`,
  `dotProduct_jvpExternal_eq_vjpExternal_dotProduct`,
  `vjpExternal_apply_eq_dotProduct_jvpExternal_single`.
* **Finite-difference convergence & quantitative error estimates**:
  `tendsto_forwardDiffJVP`,
  `tendsto_forwardDiffJVP_eq_jvpExternal`,
  `tendsto_centralDiffJVP`,
  `tendsto_centralDiffJVP_eq_jvpExternal`,
  `norm_forwardDiffJVP_sub_fderiv_le`,
  `norm_forwardDiffJVP_sub_fderiv_le_of_contDiff`,
  `norm_centralDiffJVP_sub_fderiv_le`,
  `centralDiffJVP_eq_fderiv_of_fderiv_three_eq_zero`,
  `abs_forwardDiffJacobian_transpose_mulVec_sub_vjpExternal_le`,
  `abs_centralDiffJacobian_transpose_mulVec_sub_vjpExternal_le`.
* **Nonlinear `Fin 2 → ℝ` witnesses**:
  `externalNonlinearSample`,
  `coordJacobian_externalNonlinearSample`,
  `jvpExternal_externalNonlinearSample`,
  `vjpExternal_externalNonlinearSample`,
  `duality_externalNonlinearSample`,
  `centralDiffJVP_externalNonlinearSample_error`.

## Source correspondence

* `implicitad.tex`, Section 2.3 ("External Code", lines 378–412):
  - Line 385 (`d z_i / d η_j = (d z_i / d x_k)(d x_k / d η_j)`):
    `coordJacobian_external_comp`,
    `coordJacobian_external_comp_apply`.
  - Eq. `\label{eq:forwardexternal}` (line 389, `\dot{z} = J \dot{x}`):
    `jvpExternal`, `jvpExternal_eq_fderiv`,
    `jvpExternal_comp`, `coordJacobian_col_eq_jvpExternal`.
  - Lines 394–398 (forward finite-difference JVP and columnwise Jacobian):
    `forwardDiffJVP`, `forwardDiffJacobian`,
    `tendsto_forwardDiffJVP`,
    `tendsto_forwardDiffJVP_eq_jvpExternal`,
    `norm_forwardDiffJVP_sub_fderiv_le`.
  - Line 402 (`d ξ_j / d x_k = (d z_i / d x_k)(d ξ_j / d z_i)`):
    `transpose_coordJacobian_external_comp`,
    `transpose_coordJacobian_external_comp_apply`.
  - Eq. `\label{eq:reverseexternal}` (line 406, `\bar{x} = J^T \bar{z}`):
    `vjpExternal`,
    `dotProduct_jvpExternal_eq_vjpExternal_dotProduct`.
  - Line 411 (gradient of `h(x) = \bar{z}^T z(x)` and Jacobian column assembly for reverse mode):
    `vjpExternal_eq_coordGrad_dotProduct`,
    `vjpExternal_apply_eq_dotProduct_jvpExternal_single`,
    `abs_forwardDiffJacobian_transpose_mulVec_sub_vjpExternal_le`.
* `implicitad.tex`, Sections 3.1–3.3 (central finite differences):
  - `centralDiffJVP`, `centralDiffJacobian`,
    `tendsto_centralDiffJVP`,
    `tendsto_centralDiffJVP_eq_jvpExternal`,
    `norm_centralDiffJVP_sub_fderiv_le`,
    `centralDiffJVP_eq_fderiv_of_fderiv_three_eq_zero`,
    `abs_centralDiffJacobian_transpose_mulVec_sub_vjpExternal_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open Filter Set Topology
open scoped ContDiff Matrix NNReal

/-! ### 1. External JVP, VJP, and Finite-Difference Operators -/

section ExternalOperators

variable {XIdx ZIdx : Type*}

/-- External forward-mode Jacobian-vector product `\dot{z} = J(x) \dot{x}` of an explicit map
`z : (XIdx → ℝ) → (ZIdx → ℝ)` at `x` along tangent seed `xdot`. -/
noncomputable def jvpExternal [Fintype XIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x xdot : XIdx → ℝ) : ZIdx → ℝ :=
  AdjointSensitivity.coordJacobian z x *ᵥ xdot

/-- Definitional unfolding of `jvpExternal`. -/
lemma jvpExternal_def [Fintype XIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x xdot : XIdx → ℝ) :
    jvpExternal z x xdot = AdjointSensitivity.coordJacobian z x *ᵥ xdot := rfl

/-- Component evaluation of `jvpExternal`. -/
@[simp, grind =]
lemma jvpExternal_apply [Fintype XIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x xdot : XIdx → ℝ) (i : ZIdx) :
    jvpExternal z x xdot i =
      ∑ k : XIdx, AdjointSensitivity.coordJacobian z x i k * xdot k := rfl

/-- External reverse-mode vector-Jacobian product `\bar{x} = J(x)^T \bar{z}` of an explicit map
`z : (XIdx → ℝ) → (ZIdx → ℝ)` at `x` with adjoint seed `zbar`. -/
noncomputable def vjpExternal [Fintype ZIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (zbar : ZIdx → ℝ) : XIdx → ℝ :=
  (AdjointSensitivity.coordJacobian z x)ᵀ *ᵥ zbar

/-- Definitional unfolding of `vjpExternal`. -/
lemma vjpExternal_def [Fintype ZIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (zbar : ZIdx → ℝ) :
    vjpExternal z x zbar = (AdjointSensitivity.coordJacobian z x)ᵀ *ᵥ zbar := rfl

/-- Component evaluation of `vjpExternal`. -/
@[simp, grind =]
lemma vjpExternal_apply [Fintype ZIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (zbar : ZIdx → ℝ) (k : XIdx) :
    vjpExternal z x zbar k =
      ∑ i : ZIdx, AdjointSensitivity.coordJacobian z x i k * zbar i := rfl

/-- Forward finite-difference directional JVP `h⁻¹ • (z(x + h • dir) - z(x))` on real vector
spaces. At `h = 0`, Lean totalizes `0⁻¹ = 0` so the quotient returns `0`. -/
noncomputable def forwardDiffJVP {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) : F :=
  h⁻¹ • (z (x + h • dir) - z x)

/-- Definitional unfolding of `forwardDiffJVP`. -/
lemma forwardDiffJVP_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) :
    forwardDiffJVP z x dir h = h⁻¹ • (z (x + h • dir) - z x) := rfl

/-- Evaluation formula for `forwardDiffJVP`. -/
@[simp, grind =]
lemma forwardDiffJVP_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) :
    forwardDiffJVP z x dir h = h⁻¹ • (z (x + h • dir) - z x) := rfl

/-- Central finite-difference directional JVP `(2 * h)⁻¹ • (z(x + h • dir) - z(x - h • dir))` on
real vector spaces. At `h = 0`, Lean totalizes `0⁻¹ = 0` so the quotient returns `0`. -/
noncomputable def centralDiffJVP {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) : F :=
  (2 * h)⁻¹ • (z (x + h • dir) - z (x - h • dir))

/-- Definitional unfolding of `centralDiffJVP`. -/
lemma centralDiffJVP_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) :
    centralDiffJVP z x dir h = (2 * h)⁻¹ • (z (x + h • dir) - z (x - h • dir)) := rfl

/-- Evaluation formula for `centralDiffJVP`. -/
@[simp, grind =]
lemma centralDiffJVP_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (z : E → F) (x dir : E) (h : ℝ) :
    centralDiffJVP z x dir h = (2 * h)⁻¹ • (z (x + h • dir) - z (x - h • dir)) := rfl

/-- Forward finite-difference Jacobian matrix assembled one column at a time along coordinate unit
directions `Pi.single j 1`. -/
noncomputable def forwardDiffJacobian [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) : Matrix ZIdx XIdx ℝ :=
  Matrix.of fun i j ↦ forwardDiffJVP z x (Pi.single j 1) h i

/-- Definitional unfolding of `forwardDiffJacobian`. -/
lemma forwardDiffJacobian_def [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) :
    forwardDiffJacobian z x h =
      Matrix.of fun i j ↦ forwardDiffJVP z x (Pi.single j 1) h i := rfl

/-- Entry evaluation of `forwardDiffJacobian`. -/
@[simp, grind =]
lemma forwardDiffJacobian_apply [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) (i : ZIdx) (j : XIdx) :
    forwardDiffJacobian z x h i j = forwardDiffJVP z x (Pi.single j 1) h i := rfl

/-- Central finite-difference Jacobian matrix assembled one column at a time along coordinate unit
directions `Pi.single j 1`. -/
noncomputable def centralDiffJacobian [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) : Matrix ZIdx XIdx ℝ :=
  Matrix.of fun i j ↦ centralDiffJVP z x (Pi.single j 1) h i

/-- Definitional unfolding of `centralDiffJacobian`. -/
lemma centralDiffJacobian_def [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) :
    centralDiffJacobian z x h =
      Matrix.of fun i j ↦ centralDiffJVP z x (Pi.single j 1) h i := rfl

/-- Entry evaluation of `centralDiffJacobian`. -/
@[simp, grind =]
lemma centralDiffJacobian_apply [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (h : ℝ) (i : ZIdx) (j : XIdx) :
    centralDiffJacobian z x h i j = centralDiffJVP z x (Pi.single j 1) h i := rfl

end ExternalOperators

/-! ### 2. External AD Chain Rules and Adjoint Duality -/

section ChainRulesAndDuality

variable {EtaIdx XIdx ZIdx XiIdx : Type*}

/-- External forward-mode matrix chain rule: `d z / d η = (d z / d x) (d x / d η)`. -/
theorem coordJacobian_external_comp [Finite EtaIdx] [Fintype XIdx] [Finite ZIdx]
    [DecidableEq EtaIdx] [DecidableEq XIdx]
    {xMap : (EtaIdx → ℝ) → (XIdx → ℝ)} {z : (XIdx → ℝ) → (ZIdx → ℝ)} {eta : EtaIdx → ℝ}
    (hx : DifferentiableAt ℝ xMap eta) (hz : DifferentiableAt ℝ z (xMap eta)) :
    AdjointSensitivity.coordJacobian (z ∘ xMap) eta =
      AdjointSensitivity.coordJacobian z (xMap eta) *
        AdjointSensitivity.coordJacobian xMap eta :=
  AdjointSensitivity.coordJacobian_comp hx hz

/-- Entrywise sum form of the external forward-mode chain rule:
`d z_i / d η_j = ∑ k, (d z_i / d x_k) * (d x_k / d η_j)`. -/
theorem coordJacobian_external_comp_apply [Finite EtaIdx] [Fintype XIdx] [Finite ZIdx]
    [DecidableEq EtaIdx] [DecidableEq XIdx]
    {xMap : (EtaIdx → ℝ) → (XIdx → ℝ)} {z : (XIdx → ℝ) → (ZIdx → ℝ)} {eta : EtaIdx → ℝ}
    (hx : DifferentiableAt ℝ xMap eta) (hz : DifferentiableAt ℝ z (xMap eta))
    (i : ZIdx) (j : EtaIdx) :
    AdjointSensitivity.coordJacobian (z ∘ xMap) eta i j =
      ∑ k : XIdx,
        AdjointSensitivity.coordJacobian z (xMap eta) i k *
          AdjointSensitivity.coordJacobian xMap eta k j := by
  rw [coordJacobian_external_comp hx hz, Matrix.mul_apply]

/-- Directional Fréchet derivative representation of `jvpExternal` when `z` is differentiable. -/
theorem jvpExternal_eq_fderiv [Fintype XIdx] [Finite ZIdx] [DecidableEq XIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {x xdot : XIdx → ℝ} (hz : DifferentiableAt ℝ z x) :
    jvpExternal z x xdot = fderiv ℝ z x xdot := by
  rw [jvpExternal_def, AdjointSensitivity.coordJacobian_mulVec hz]

/-- Propagation of `jvpExternal` through a composite map `z ∘ xMap`. -/
theorem jvpExternal_comp [Fintype EtaIdx] [Fintype XIdx] [Finite ZIdx]
    [DecidableEq EtaIdx] [DecidableEq XIdx]
    {xMap : (EtaIdx → ℝ) → (XIdx → ℝ)} {z : (XIdx → ℝ) → (ZIdx → ℝ)}
    {eta etaDot : EtaIdx → ℝ}
    (hx : DifferentiableAt ℝ xMap eta) (hz : DifferentiableAt ℝ z (xMap eta)) :
    jvpExternal (z ∘ xMap) eta etaDot = jvpExternal z (xMap eta) (jvpExternal xMap eta etaDot) := by
  rw [jvpExternal_def, jvpExternal_def, jvpExternal_def,
    coordJacobian_external_comp hx hz, Matrix.mulVec_mulVec]

/-- Column `j` of `coordJacobian z x` equals `jvpExternal z x` evaluated on the unit coordinate
seed `Pi.single j 1`. -/
theorem coordJacobian_col_eq_jvpExternal [Fintype XIdx] [DecidableEq XIdx]
    (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (j : XIdx) (i : ZIdx) :
    AdjointSensitivity.coordJacobian z x i j = jvpExternal z x (Pi.single j 1) i := by
  rw [jvpExternal_def, Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

/-- External reverse-mode matrix chain rule:
`(d ξ / d x)ᵀ = (d z / d x)ᵀ (d ξ / d z)ᵀ`. -/
theorem transpose_coordJacobian_external_comp [Finite XIdx] [Fintype ZIdx] [Finite XiIdx]
    [DecidableEq XIdx] [DecidableEq ZIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {xi : (ZIdx → ℝ) → (XiIdx → ℝ)} {x : XIdx → ℝ}
    (hz : DifferentiableAt ℝ z x) (hxi : DifferentiableAt ℝ xi (z x)) :
    (AdjointSensitivity.coordJacobian (xi ∘ z) x)ᵀ =
      (AdjointSensitivity.coordJacobian z x)ᵀ *
        (AdjointSensitivity.coordJacobian xi (z x))ᵀ := by
  rw [AdjointSensitivity.coordJacobian_comp hz hxi, Matrix.transpose_mul]

/-- Entrywise sum form of the external reverse-mode chain rule:
`d ξ_j / d x_k = ∑ i, (d z_i / d x_k) * (d ξ_j / d z_i)`. -/
theorem transpose_coordJacobian_external_comp_apply [Finite XIdx] [Fintype ZIdx] [Finite XiIdx]
    [DecidableEq XIdx] [DecidableEq ZIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {xi : (ZIdx → ℝ) → (XiIdx → ℝ)} {x : XIdx → ℝ}
    (hz : DifferentiableAt ℝ z x) (hxi : DifferentiableAt ℝ xi (z x))
    (j : XiIdx) (k : XIdx) :
    AdjointSensitivity.coordJacobian (xi ∘ z) x j k =
      ∑ i : ZIdx,
        AdjointSensitivity.coordJacobian z x i k *
          AdjointSensitivity.coordJacobian xi (z x) j i := by
  have h := congr_fun (congr_fun (transpose_coordJacobian_external_comp hz hxi) k) j
  simpa [Matrix.transpose_apply, Matrix.mul_apply, mul_comm] using h

/-- External VJP representation as the coordinate gradient of the scalarized pullback
`x' ↦ z x' ⬝ᵥ zbar` (`h(x') = \bar{z}^T z(x')`). -/
theorem vjpExternal_eq_coordGrad_dotProduct [Finite XIdx] [Fintype ZIdx] [DecidableEq XIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {x : XIdx → ℝ} (hz : DifferentiableAt ℝ z x)
    (zbar : ZIdx → ℝ) :
    vjpExternal z x zbar = AdjointSensitivity.coordGrad (fun x' ↦ z x' ⬝ᵥ zbar) x := by
  rw [vjpExternal_def, AdjointSensitivity.coordGrad_dotProduct_const hz zbar]

/-- Forward/reverse duality identity: `\bar{z} \cdot \dot{z} = \bar{x} \cdot \dot{x}` where
`\dot{z} = jvpExternal z x \dot{x}` and `\bar{x} = vjpExternal z x \bar{z}`. -/
theorem dotProduct_jvpExternal_eq_vjpExternal_dotProduct [Fintype XIdx] [Fintype ZIdx]
    [DecidableEq XIdx] (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x xdot : XIdx → ℝ) (zbar : ZIdx → ℝ) :
    zbar ⬝ᵥ jvpExternal z x xdot = vjpExternal z x zbar ⬝ᵥ xdot := by
  rw [jvpExternal_def, vjpExternal_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Column-assembly identity for reverse-mode AD: each entry `k` of `vjpExternal z x zbar`
equals `zbar ⬝ᵥ jvpExternal z x (Pi.single k 1)`. -/
theorem vjpExternal_apply_eq_dotProduct_jvpExternal_single [Fintype XIdx] [Fintype ZIdx]
    [DecidableEq XIdx] (z : (XIdx → ℝ) → (ZIdx → ℝ)) (x : XIdx → ℝ) (zbar : ZIdx → ℝ)
    (k : XIdx) :
    vjpExternal z x zbar k = zbar ⬝ᵥ jvpExternal z x (Pi.single k 1) := by
  rw [dotProduct_jvpExternal_eq_vjpExternal_dotProduct]
  simp [dotProduct, Pi.single_apply]

end ChainRulesAndDuality

/-! ### 3. Finite-Difference Convergence and Quantitative Error Bounds -/

section FiniteDifferenceBounds

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x dir : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • dir) dir t := by
  simpa using ((hasDerivAt_id t).smul_const dir).const_add x

private lemma tendsto_neg_nhdsWithin_zero :
    Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_neg.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact neg_ne_zero.mpr hh

/-- Convergence of the forward finite-difference JVP `forwardDiffJVP z x dir h` to
`fderiv ℝ z x dir` as `h → 0` (`h ≠ 0`), whenever `z` is Fréchet differentiable at `x`. -/
theorem tendsto_forwardDiffJVP {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → F} {x dir : E} (hz : DifferentiableAt ℝ z x) :
    Tendsto (fun h : ℝ ↦ forwardDiffJVP z x dir h) (𝓝[≠] 0) (𝓝 (fderiv ℝ z x dir)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ z (x + s • dir)) (fderiv ℝ z x dir) 0 := by
    have hz0 : HasFDerivAt z (fderiv ℝ z x) (x + (0 : ℝ) • dir) := by
      simpa using hz.hasFDerivAt
    exact hz0.comp_hasDerivAt 0 (hasDerivAt_line x dir 0)
  refine (hasDerivAt_iff_tendsto_slope.mp hline).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [slope, forwardDiffJVP_apply]

/-- Coordinate-space convergence of `forwardDiffJVP z x xdot h` to `jvpExternal z x xdot` as
`h → 0` (`h ≠ 0`). -/
theorem tendsto_forwardDiffJVP_eq_jvpExternal {XIdx ZIdx : Type*} [Fintype XIdx] [Finite ZIdx]
    [DecidableEq XIdx] {z : (XIdx → ℝ) → (ZIdx → ℝ)} {x xdot : XIdx → ℝ}
    (hz : DifferentiableAt ℝ z x) :
    Tendsto (fun h : ℝ ↦ forwardDiffJVP z x xdot h) (𝓝[≠] 0) (𝓝 (jvpExternal z x xdot)) := by
  cases nonempty_fintype ZIdx
  rw [jvpExternal_eq_fderiv hz]
  exact tendsto_forwardDiffJVP hz

/-- Convergence of the central finite-difference JVP `centralDiffJVP z x dir h` to
`fderiv ℝ z x dir` as `h → 0` (`h ≠ 0`), whenever `z` is Fréchet differentiable at `x`. -/
theorem tendsto_centralDiffJVP {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → F} {x dir : E} (hz : DifferentiableAt ℝ z x) :
    Tendsto (fun h : ℝ ↦ centralDiffJVP z x dir h) (𝓝[≠] 0) (𝓝 (fderiv ℝ z x dir)) := by
  have hpos : Tendsto (fun h : ℝ ↦ forwardDiffJVP z x dir h) (𝓝[≠] 0) (𝓝 (fderiv ℝ z x dir)) :=
    tendsto_forwardDiffJVP hz
  have hneg :
      Tendsto (fun h : ℝ ↦ forwardDiffJVP z x dir (-h)) (𝓝[≠] 0) (𝓝 (fderiv ℝ z x dir)) :=
    hpos.comp tendsto_neg_nhdsWithin_zero
  have havg :
      Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) •
        (forwardDiffJVP z x dir h + forwardDiffJVP z x dir (-h)))
        (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • (fderiv ℝ z x dir + fderiv ℝ z x dir))) :=
    tendsto_const_nhds.smul (hpos.add hneg)
  have hlim : (1 / 2 : ℝ) • (fderiv ℝ z x dir + fderiv ℝ z x dir) = fderiv ℝ z x dir := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rw [hlim] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [centralDiffJVP_apply, forwardDiffJVP_apply]
  have hneg_t : (-h)⁻¹ • (z (x + (-h) • dir) - z x) = -(h⁻¹ • (z (x - h • dir) - z x)) := by
    rw [neg_smul, ← sub_eq_add_neg, inv_neg, neg_smul]
  rw [hneg_t, ← smul_neg, ← smul_add,
    show (z (x + h • dir) - z x) + -(z (x - h • dir) - z x) =
      z (x + h • dir) - z (x - h • dir) by abel,
    smul_smul, one_div, ← mul_inv, mul_comm 2 h]

/-- Coordinate-space convergence of `centralDiffJVP z x xdot h` to `jvpExternal z x xdot` as
`h → 0` (`h ≠ 0`). -/
theorem tendsto_centralDiffJVP_eq_jvpExternal {XIdx ZIdx : Type*} [Fintype XIdx] [Finite ZIdx]
    [DecidableEq XIdx] {z : (XIdx → ℝ) → (ZIdx → ℝ)} {x xdot : XIdx → ℝ}
    (hz : DifferentiableAt ℝ z x) :
    Tendsto (fun h : ℝ ↦ centralDiffJVP z x xdot h) (𝓝[≠] 0) (𝓝 (jvpExternal z x xdot)) := by
  cases nonempty_fintype ZIdx
  rw [jvpExternal_eq_fderiv hz]
  exact tendsto_centralDiffJVP hz

/-- **Quantitative $O(|h|)$ error bound for forward finite-difference JVP**: if `z` is
differentiable everywhere with `M`-Lipschitz Fréchet derivative `fderiv ℝ z`, then for every
`h ≠ 0`, `‖forwardDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M / 2) * |h| * ‖dir‖ ^ 2`. -/
theorem norm_forwardDiffJVP_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E → F} {M : ℝ≥0}
    (hz : Differentiable ℝ z) (hLip : LipschitzWith M (fderiv ℝ z))
    (x dir : E) {h : ℝ} (hh : h ≠ 0) :
    ‖forwardDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M / 2 : ℝ) * |h| * ‖dir‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ z (x + (t * h) • dir) - z x - (t * h) • fderiv ℝ z x dir
  let g' : ℝ → F := fun t ↦ h • (fderiv ℝ z (x + (t * h) • dir) dir - fderiv ℝ z x dir)
  let B : ℝ → ℝ := fun t ↦ (t ^ 2 / 2) * ((M : ℝ) * |h| ^ 2 * ‖dir‖ ^ 2)
  let B' : ℝ → ℝ := fun t ↦ t * ((M : ℝ) * |h| ^ 2 * ‖dir‖ ^ 2)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + (s * h) • dir) (h • dir) t := by
      simpa using (((hasDerivAt_id t).mul_const h).smul_const dir).const_add x
    have hf : HasDerivAt (fun s : ℝ ↦ z (x + (s * h) • dir))
        (fderiv ℝ z (x + (t * h) • dir) (h • dir)) t :=
      (hz (x + (t * h) • dir)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ (s * h) • fderiv ℝ z x dir) (h • fderiv ℝ z x dir) t := by
      simpa using ((hasDerivAt_id t).mul_const h).smul_const (fderiv ℝ z x dir)
    convert (hf.sub_const (z x)).sub hlin using 1
    simp [g', map_smul, smul_sub]
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    exact hsq.mul_const ((M : ℝ) * |h| ^ 2 * ‖dir‖ ^ 2)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := by
    intro t ht
    have hdist : ‖fderiv ℝ z (x + (t * h) • dir) - fderiv ℝ z x‖ ≤
        (M : ℝ) * (t * |h| * ‖dir‖) := by
      have hd := hLip.dist_le_mul (x + (t * h) • dir) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ht.1] at hd
      exact hd
    have hop :
        ‖(fderiv ℝ z (x + (t * h) • dir) - fderiv ℝ z x) dir‖ ≤
          (M : ℝ) * (t * |h| * ‖dir‖) * ‖dir‖ :=
      (ContinuousLinearMap.le_opNorm _ dir).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg dir))
    calc
      ‖g' t‖ = |h| * ‖(fderiv ℝ z (x + (t * h) • dir) - fderiv ℝ z x) dir‖ := by
        simp [g', norm_smul, Real.norm_eq_abs]
      _ ≤ |h| * ((M : ℝ) * (t * |h| * ‖dir‖) * ‖dir‖) :=
        mul_le_mul_of_nonneg_left hop (abs_nonneg h)
      _ = B' t := by dsimp [B']; ring
  have hle : ‖g 1‖ ≤ B 1 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [g, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hdiff_eq : forwardDiffJVP z x dir h - fderiv ℝ z x dir = h⁻¹ • g 1 := by
    calc
      forwardDiffJVP z x dir h - fderiv ℝ z x dir
        = h⁻¹ • (z (x + h • dir) - z x) - h⁻¹ • (h • fderiv ℝ z x dir) := by
          rw [forwardDiffJVP_apply, inv_smul_smul₀ hh]
      _ = h⁻¹ • g 1 := by simp [g, smul_sub]
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hh_pos : 0 < |h| := abs_pos.mpr hh
  calc
    |h|⁻¹ * ‖g 1‖ ≤ |h|⁻¹ * B 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg h))
    _ = |h|⁻¹ * ((1 / 2 : ℝ) * ((M : ℝ) * |h| ^ 2 * ‖dir‖ ^ 2)) := by simp [B]
    _ = (M / 2 : ℝ) * |h| * ‖dir‖ ^ 2 := by field_simp [hh_pos.ne']

/-- $C^2$ bounded-Hessian form of the forward finite-difference JVP error bound: if `z` is `C^2`
with `∀ y, ‖D²z(y)‖ ≤ M₂`, then
`‖forwardDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M₂ / 2) * |h| * ‖dir‖ ^ 2`. -/
theorem norm_forwardDiffJVP_sub_fderiv_le_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → F} {M₂ : ℝ} (hz : ContDiff ℝ 2 z)
    (hM₂ : ∀ y : E, ‖fderiv ℝ (fderiv ℝ z) y‖ ≤ M₂)
    (x dir : E) {h : ℝ} (hh : h ≠ 0) :
    ‖forwardDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M₂ / 2 : ℝ) * |h| * ‖dir‖ ^ 2 := by
  let M : ℝ≥0 := ⟨M₂, (norm_nonneg (fderiv ℝ (fderiv ℝ z) x)).trans (hM₂ x)⟩
  have hdiff1 : Differentiable ℝ (fderiv ℝ z) :=
    (hz.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hLip : LipschitzWith M (fderiv ℝ z) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff1 fun y ↦ by
      rw [← NNReal.coe_le_coe]
      exact hM₂ y
  exact norm_forwardDiffJVP_sub_fderiv_le (hz.differentiable (by norm_num)) hLip x dir hh

/-- **Quantitative $O(h^2)$ error bound for central finite-difference JVP**: if `z : E → F` is `C^3`
into a complete normed space `F` with `‖D³z(y)‖ ≤ M₃` everywhere and `h ≠ 0`, then
`‖centralDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M₃ / 6) * h ^ 2 * ‖dir‖ ^ 3`. -/
theorem norm_centralDiffJVP_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {z : E → F} {M₃ : ℝ}
    (hz : ContDiff ℝ 3 z) (hM₃ : ∀ y : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) y‖ ≤ M₃)
    (x dir : E) {h : ℝ} (hh : h ≠ 0) :
    ‖centralDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ (M₃ / 6 : ℝ) * h ^ 2 * ‖dir‖ ^ 3 := by
  have hpos := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 z x (h • dir)
  have hneg := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 z x (-(h • dir))
  rw [← sub_eq_add_neg] at hneg
  have hdiff_id : z (x + h • dir) - z (x - h • dir) =
      (2 * h) • fderiv ℝ z x dir +
        (ContDiff.taylorRemainder2 z x (h • dir) -
          ContDiff.taylorRemainder2 z x (-(h • dir))) := by
    rw [hpos, hneg]
    have h2 : fderiv ℝ (fderiv ℝ z) x (-(h • dir)) (-(h • dir)) =
        fderiv ℝ (fderiv ℝ z) x (h • dir) (h • dir) := by
      simp [map_neg, smul_neg]
    rw [h2, map_neg, map_smul]
    module
  have hrem_id : centralDiffJVP z x dir h - fderiv ℝ z x dir =
      (2 * h)⁻¹ •
        (ContDiff.taylorRemainder2 z x (h • dir) -
          ContDiff.taylorRemainder2 z x (-(h • dir))) := by
    rw [centralDiffJVP_apply, hdiff_id, smul_add, inv_smul_smul₀ (mul_ne_zero two_ne_zero hh)]
    abel
  have hr1 : ‖ContDiff.taylorRemainder2 z x (h • dir)‖ ≤
      (1 / 6 : ℝ) * M₃ * (|h| * ‖dir‖) ^ 3 := by
    simpa [norm_smul, Real.norm_eq_abs] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le hz hM₃ x (h • dir)
  have hr2 : ‖ContDiff.taylorRemainder2 z x (-(h • dir))‖ ≤
      (1 / 6 : ℝ) * M₃ * (|h| * ‖dir‖) ^ 3 := by
    simpa [norm_neg, norm_smul, Real.norm_eq_abs] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le hz hM₃ x (-(h • dir))
  have h2h_pos : 0 < 2 * |h| := mul_pos two_pos (abs_pos.mpr hh)
  rw [hrem_id, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_two, ← one_div]
  calc
    (1 / (2 * |h|)) *
        ‖ContDiff.taylorRemainder2 z x (h • dir) -
          ContDiff.taylorRemainder2 z x (-(h • dir))‖
      ≤ (1 / (2 * |h|)) *
          (‖ContDiff.taylorRemainder2 z x (h • dir)‖ +
            ‖ContDiff.taylorRemainder2 z x (-(h • dir))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / (2 * |h|)) *
          ((1 / 6 : ℝ) * M₃ * (|h| * ‖dir‖) ^ 3 + (1 / 6 : ℝ) * M₃ * (|h| * ‖dir‖) ^ 3) := by
        gcongr
    _ = (M₃ / 6 : ℝ) * h ^ 2 * ‖dir‖ ^ 3 := by
        have habs_sq : |h| ^ 2 = h ^ 2 := sq_abs h
        field_simp [abs_ne_zero.mpr hh]
        rw [← habs_sq]
        ring

/-- **Quadratic exactness of central finite differences**: if `z` is `C^3` into a complete normed
space `F` and `D³z = 0` everywhere, then `centralDiffJVP z x dir h = fderiv ℝ z x dir` for every
`h ≠ 0`. -/
theorem centralDiffJVP_eq_fderiv_of_fderiv_three_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {z : E → F} (hz : ContDiff ℝ 3 z)
    (hzero : ∀ y : E, fderiv ℝ (fderiv ℝ (fderiv ℝ z)) y = 0)
    (x dir : E) {h : ℝ} (hh : h ≠ 0) :
    centralDiffJVP z x dir h = fderiv ℝ z x dir := by
  have hle : ‖centralDiffJVP z x dir h - fderiv ℝ z x dir‖ ≤ 0 := by
    have hbound := norm_centralDiffJVP_sub_fderiv_le hz (M₃ := 0)
      (fun y ↦ by rw [hzero y, norm_zero]) x dir hh
    simpa using hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma norm_single_le_one {XIdx : Type*} [Fintype XIdx] [DecidableEq XIdx] (k : XIdx) :
    ‖Pi.single (M := fun _ : XIdx ↦ ℝ) k (1 : ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk]

private lemma abs_sum_vjp_diff_le {ZIdx : Type*} [Fintype ZIdx]
    {zbar approx exactCol : ZIdx → ℝ} {eps : ℝ}
    (hcol : ‖approx - exactCol‖ ≤ eps) :
    |∑ i : ZIdx, zbar i * (approx i - exactCol i)| ≤ eps * ∑ i : ZIdx, |zbar i| := by
  calc
    |∑ i : ZIdx, zbar i * (approx i - exactCol i)|
      ≤ ∑ i : ZIdx, |zbar i * (approx i - exactCol i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ZIdx, |zbar i| * |approx i - exactCol i| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ZIdx, |zbar i| * eps := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi : |approx i - exactCol i| ≤ ‖approx - exactCol‖ := by
          simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (approx - exactCol) i
        exact hi.trans hcol
    _ = eps * ∑ i : ZIdx, |zbar i| := by
        rw [← Finset.sum_mul, mul_comm]

/-- **Quantitative $O(|h|)$ error bound for forward-difference VJP reconstruction**:
`|(forwardDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar|_k ≤`
`(M₂ / 2) * |h| * ∑ i, |zbar i|`. -/
theorem abs_forwardDiffJacobian_transpose_mulVec_sub_vjpExternal_le {XIdx ZIdx : Type*}
    [Fintype XIdx] [Fintype ZIdx] [DecidableEq XIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {M₂ : ℝ} (hz : ContDiff ℝ 2 z)
    (hM₂ : ∀ y : XIdx → ℝ, ‖fderiv ℝ (fderiv ℝ z) y‖ ≤ M₂)
    (x : XIdx → ℝ) (zbar : ZIdx → ℝ) {h : ℝ} (hh : h ≠ 0) (k : XIdx) :
    |((forwardDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar) k| ≤
      (M₂ / 2 : ℝ) * |h| * ∑ i : ZIdx, |zbar i| := by
  have hdiff_z : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ z) x)).trans (hM₂ x)
  have hcol : ‖forwardDiffJVP z x (Pi.single k 1) h - fderiv ℝ z x (Pi.single k 1)‖ ≤
      (M₂ / 2 : ℝ) * |h| := by
    have hbd := norm_forwardDiffJVP_sub_fderiv_le_of_contDiff hz hM₂ x (Pi.single k 1) hh
    have hpow : ‖Pi.single (M := fun _ : XIdx ↦ ℝ) k (1 : ℝ)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_single_le_one k) 2
    calc
      ‖forwardDiffJVP z x (Pi.single k 1) h - fderiv ℝ z x (Pi.single k 1)‖
        ≤ (M₂ / 2 : ℝ) * |h| * ‖Pi.single (M := fun _ : XIdx ↦ ℝ) k (1 : ℝ)‖ ^ 2 := hbd
      _ ≤ (M₂ / 2 : ℝ) * |h| * 1 := by gcongr
      _ = (M₂ / 2 : ℝ) * |h| := by ring
  have hsum_eq :
      ((forwardDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar) k =
        ∑ i : ZIdx, zbar i * (forwardDiffJVP z x (Pi.single k 1) h i -
          fderiv ℝ z x (Pi.single k 1) i) := by
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, vjpExternal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, forwardDiffJacobian_apply,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv (hdiff_z x)]
    ring
  rw [hsum_eq]
  exact abs_sum_vjp_diff_le hcol

/-- **Quantitative $O(h^2)$ error bound for central-difference VJP reconstruction**:
`|(centralDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar|_k ≤`
`(M₃ / 6) * h ^ 2 * ∑ i, |zbar i|`. -/
theorem abs_centralDiffJacobian_transpose_mulVec_sub_vjpExternal_le {XIdx ZIdx : Type*}
    [Fintype XIdx] [Fintype ZIdx] [DecidableEq XIdx]
    {z : (XIdx → ℝ) → (ZIdx → ℝ)} {M₃ : ℝ} (hz : ContDiff ℝ 3 z)
    (hM₃ : ∀ y : XIdx → ℝ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) y‖ ≤ M₃)
    (x : XIdx → ℝ) (zbar : ZIdx → ℝ) {h : ℝ} (hh : h ≠ 0) (k : XIdx) :
    |((centralDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar) k| ≤
      (M₃ / 6 : ℝ) * h ^ 2 * ∑ i : ZIdx, |zbar i| := by
  have hdiff_z : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x)).trans (hM₃ x)
  have hcol : ‖centralDiffJVP z x (Pi.single k 1) h - fderiv ℝ z x (Pi.single k 1)‖ ≤
      (M₃ / 6 : ℝ) * h ^ 2 := by
    have hbd := norm_centralDiffJVP_sub_fderiv_le hz hM₃ x (Pi.single k 1) hh
    have hpow : ‖Pi.single (M := fun _ : XIdx ↦ ℝ) k (1 : ℝ)‖ ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_single_le_one k) 3
    calc
      ‖centralDiffJVP z x (Pi.single k 1) h - fderiv ℝ z x (Pi.single k 1)‖
        ≤ (M₃ / 6 : ℝ) * h ^ 2 * ‖Pi.single (M := fun _ : XIdx ↦ ℝ) k (1 : ℝ)‖ ^ 3 := hbd
      _ ≤ (M₃ / 6 : ℝ) * h ^ 2 * 1 := by gcongr
      _ = (M₃ / 6 : ℝ) * h ^ 2 := by ring
  have hsum_eq :
      ((centralDiffJacobian z x h)ᵀ *ᵥ zbar - vjpExternal z x zbar) k =
        ∑ i : ZIdx, zbar i * (centralDiffJVP z x (Pi.single k 1) h i -
          fderiv ℝ z x (Pi.single k 1) i) := by
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, vjpExternal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, centralDiffJacobian_apply,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv (hdiff_z x)]
    ring
  rw [hsum_eq]
  exact abs_sum_vjp_diff_le hcol

end FiniteDifferenceBounds

/-! ### 4. Nonlinear Finite-Dimensional Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Concrete nonlinear `Fin 2 → ℝ` external map `z(x) = ![x 0 ^ 2 + x 0 * x 1, x 1 ^ 3 - x 0]`. -/
def externalNonlinearSample (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + x 0 * x 1, x 1 ^ 3 - x 0]

/-- Definitional unfolding of `externalNonlinearSample`. -/
lemma externalNonlinearSample_def (x : Fin 2 → ℝ) :
    externalNonlinearSample x = ![x 0 ^ 2 + x 0 * x 1, x 1 ^ 3 - x 0] := rfl

/-- Component evaluation of `externalNonlinearSample`. -/
@[simp, grind =]
lemma externalNonlinearSample_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    externalNonlinearSample x i = if i = 0 then x 0 ^ 2 + x 0 * x 1 else x 1 ^ 3 - x 0 := by
  fin_cases i <;> simp [externalNonlinearSample_def]

private lemma hasFDerivAt_externalNonlinearSample_0 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun x' : Fin 2 → ℝ ↦ externalNonlinearSample x' 0)
      ((2 * x 0 + x 1) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        x 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
  have h0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hmul : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0 * x' 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) +
        x 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := h0.mul h1
  have hsq : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
    convert (h0.pow 2) using 1
    ext v; simp [mul_comm]
  have htot := hsq.add hmul
  refine htot.congr_fderiv ?_
  rw [add_smul]
  abel

private lemma hasFDerivAt_externalNonlinearSample_1 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun x' : Fin 2 → ℝ ↦ externalNonlinearSample x' 1)
      ((3 * x 1 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
        ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
  have h0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hcube : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1 ^ 3)
      ((3 * x 1 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
    convert (h1.pow 3) using 1
    ext v; simp [mul_comm]
  exact hcube.sub h0

/-- Exact Jacobian of `externalNonlinearSample` at `x : Fin 2 → ℝ`. -/
theorem coordJacobian_externalNonlinearSample (x : Fin 2 → ℝ) :
    AdjointSensitivity.coordJacobian externalNonlinearSample x =
      Matrix.of ![![2 * x 0 + x 1, x 0], ![-1, 3 * x 1 ^ 2]] := by
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply]
  fin_cases i <;> dsimp
  · rw [(hasFDerivAt_externalNonlinearSample_0 x).fderiv]
    fin_cases j <;> simp
  · rw [(hasFDerivAt_externalNonlinearSample_1 x).fderiv]
    fin_cases j <;> simp

/-- Exact external JVP formula for `externalNonlinearSample`. -/
theorem jvpExternal_externalNonlinearSample (x xdot : Fin 2 → ℝ) :
    jvpExternal externalNonlinearSample x xdot =
      ![(2 * x 0 + x 1) * xdot 0 + x 0 * xdot 1, -xdot 0 + (3 * x 1 ^ 2) * xdot 1] := by
  rw [jvpExternal_def, coordJacobian_externalNonlinearSample]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact external VJP formula for `externalNonlinearSample`. -/
theorem vjpExternal_externalNonlinearSample (x zbar : Fin 2 → ℝ) :
    vjpExternal externalNonlinearSample x zbar =
      ![(2 * x 0 + x 1) * zbar 0 - zbar 1, x 0 * zbar 0 + (3 * x 1 ^ 2) * zbar 1] := by
  rw [vjpExternal_def, coordJacobian_externalNonlinearSample]
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Concrete forward/reverse duality witness on `externalNonlinearSample`. -/
theorem duality_externalNonlinearSample (x xdot zbar : Fin 2 → ℝ) :
    zbar ⬝ᵥ jvpExternal externalNonlinearSample x xdot =
      vjpExternal externalNonlinearSample x zbar ⬝ᵥ xdot :=
  dotProduct_jvpExternal_eq_vjpExternal_dotProduct externalNonlinearSample x xdot zbar

/-- Exact central finite-difference error witness on `externalNonlinearSample`: the second
component has cubic error `(dir 1) ^ 3 * h ^ 2`, showing the $O(h^2)$ scaling is tight. -/
theorem centralDiffJVP_externalNonlinearSample_error (x dir : Fin 2 → ℝ) {h : ℝ} (hh : h ≠ 0) :
    centralDiffJVP externalNonlinearSample x dir h 1 -
      jvpExternal externalNonlinearSample x dir 1 = dir 1 ^ 3 * h ^ 2 := by
  rw [centralDiffJVP_apply, jvpExternal_externalNonlinearSample]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    externalNonlinearSample_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  change (2 * h)⁻¹ * ((x 1 + h * dir 1) ^ 3 - (x 0 + h * dir 0) -
    ((x 1 - h * dir 1) ^ 3 - (x 0 - h * dir 0))) -
      (-dir 0 + 3 * x 1 ^ 2 * dir 1) = dir 1 ^ 3 * h ^ 2
  field_simp [hh]
  ring

end Witnesses

end Papers.arxiv_2306_15243
