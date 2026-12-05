module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import Papers.arxiv_2303_02185.AlgebraicLyapunov

/-!
# Planar Linear System Example and Closed-Form Algebraic Lyapunov Function

This module formalizes Section 5 (*Example*, `main.tex` lines 141–175, eqs. `\label{identity}`
and `\label{lyap}`, Figure 1 `\label{fig:Vee}`) of Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
*"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems"*, `arXiv:2303.02185v1`:

1. **Planar linear system `\label{identity}`**:
   - `exampleSystemMatrix` defines $A = \begin{bmatrix} -1 & 0 \\ 0 & -1 \end{bmatrix}$ and
     `exampleVecField` defines $\dot{x} = A x = -x$ on `EuclideanSpace ℝ (Fin 2)`, which is
     Hurwitz stable, homogeneous of degree `0`, and solved globally by
     `exampleODESol x₀ t = Real.exp (-t) • x₀`.
2. **Invariant disk polynomial $P(x_1, x_2) = (x_1 - 1)^2 + (x_2 + 1)^2 - 4$**:
   - `examplePoly` defines $P(x_1, x_2) = (x_1 - 1)^2 + (x_2 + 1)^2 - 4$, satisfying
     $\mathcal{L}_f P(x) + P(x) = -(x_1^2 + x_2^2 + 2) \le -2 < 0$, strict boundary crossing
     (`isStrictBoundaryCrossing_examplePoly`), forward invariance of `{P ≤ 0}`, convexity and
     star-convexity about `0`, boundedness, radial transversality $\langle \nabla P(y), y \rangle
     = y_1^2 + y_2^2 + 2 \ge 2 > 0$ on `{P = 0}`, and `IsStarRadialRoot 2 examplePoly` /
     `Convex.IsStarBody (polySublevelSet examplePoly)`.
3. **Homogenization $\tilde{P}(x_1, x_2, \tau)$ and closed-form $\tau(x_1, x_2)$ `\label{lyap}`**:
   - `evalHomogenize_examplePoly_eq` proves
     $\tilde{P}(x_1, x_2, \tau) = -2\tau^2 + 2\tau(-x_1 + x_2) + (x_1^2 + x_2^2)$.
   - `exampleLyapunovClosedForm` defines
     $$\tau(x_1, x_2) = \frac{x_2 - x_1 + \sqrt{(-x_1 + x_2)^2 + 2(x_1^2 + x_2^2)}}{2},$$
     and `algebraicLyapunovFun_examplePoly_eq` proves `algebraicLyapunovFun 2 examplePoly =
     exampleLyapunovClosedForm` everywhere on $\mathbb{R}^2$, certifying Lyapunov and asymptotic
     stability (`exampleLyapunovClosedForm_isLyapunov`) and the shifted circle contours
     $(x_1 - r)^2 + (x_2 + r)^2 = (2r)^2$ for $r > 0$, specializing to $r \in \{0.25, 0.5, 1\}$
     in Figure 1 (`\label{fig:Vee}`).

## Main declarations

* `exampleSystemMatrix`, `exampleVecField`, `isHurwitzStable_exampleSystemMatrix`,
  `isHomogeneousField_zero_exampleVecField`, `exampleODESol`, `isGlobalForwardODESol_exampleODESol`.
* `examplePoly`, `eval_examplePoly`, `examplePoly_eq_expanded`, `totalDegree_examplePoly_le_two`,
  `polyLieDeriv_examplePoly`, `isStrictBoundaryCrossing_examplePoly`,
  `isForwardInvariant_polySublevelSet_examplePoly`, `convex_polySublevelSet_examplePoly`,
  `starConvex_polySublevelSet_examplePoly`, `isBounded_polySublevelSet_examplePoly`,
  `inner_euclideanGrad_self_pos_examplePoly`, `isStarRadialRoot_examplePoly`,
  `isStarBody_polySublevelSet_examplePoly`.
* `evalHomogenize_examplePoly_eq`, `exampleLyapunovClosedForm`,
  `exampleLyapunovClosedForm_pos`, `exampleLyapunovClosedForm_neg_root_lt_zero`,
  `algebraicLyapunovFun_examplePoly_eq`, `exampleLyapunovClosedForm_isLyapunov`,
  `exampleLyapunovClosedForm_eq_iff_circle`, `exampleLyapunovClosedForm_contours_figure1`.

## Source correspondence

* Section 5 (`Example`, `main.tex` lines 141–175):
  - Eq. `\label{identity}` (`main.tex` lines 143–147): `exampleSystemMatrix`, `exampleVecField`,
    `isHurwitzStable_exampleSystemMatrix`, `isHomogeneousField_zero_exampleVecField`,
    `exampleODESol`, `isGlobalForwardODESol_exampleODESol`.
  - Invariant polynomial $P(x_1, x_2) = (x_1 - 1)^2 + (x_2 + 1)^2 - 4$ (`main.tex` lines 148–151):
    `examplePoly`, `isStrictBoundaryCrossing_examplePoly`,
    `isForwardInvariant_polySublevelSet_examplePoly`, `isStarRadialRoot_examplePoly`,
    `isStarBody_polySublevelSet_examplePoly`.
  - Homogenized polynomial $\tilde{P}(x_1, x_2, \tau)$ (`main.tex` lines 152–155):
    `evalHomogenize_examplePoly_eq`.
  - Quadratic roots & Eq. `\label{lyap}` (`main.tex` lines 156–165): `exampleLyapunovClosedForm`,
    `exampleLyapunovClosedForm_pos`, `exampleLyapunovClosedForm_neg_root_lt_zero`,
    `algebraicLyapunovFun_examplePoly_eq`, `exampleLyapunovClosedForm_isLyapunov`.
  - Level-set contours $\tau \in \{0.25, 0.5, 1\}$ (`main.tex` lines 166–174, `\label{fig:Vee}`):
    `exampleLyapunovClosedForm_eq_iff_circle`, `exampleLyapunovClosedForm_contours_figure1`.
-/

public section

namespace Papers.arxiv_2303_02185

open Filter Metric MvPolynomial ODE Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Planar Linear System `\label{identity}` -/

section PlanarSystem

/-- The planar system matrix $A = \begin{bmatrix} -1 & 0 \\ 0 & -1 \end{bmatrix}$ in
eq. `\label{identity}`. -/
def exampleSystemMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), -1]

/-- `exampleSystemMatrix` equals the negative identity matrix `-1`. -/
theorem exampleSystemMatrix_eq_neg_one :
    exampleSystemMatrix = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleSystemMatrix]

/-- The planar vector field $\dot{x} = A x$ of eq. `\label{identity}`. -/
noncomputable def exampleVecField :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  linearVecField exampleSystemMatrix

/-- Action of `exampleVecField` on any planar vector `x`. -/
@[simp]
theorem exampleVecField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exampleVecField x = -x := by
  ext i
  fin_cases i <;>
    simp [exampleVecField, linearVecField_def, exampleSystemMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- `exampleSystemMatrix` is Hurwitz stable (certified by the identity Lyapunov matrix `P = 1`). -/
theorem isHurwitzStable_exampleSystemMatrix : exampleSystemMatrix.IsHurwitzStable := by
  have hlyap : -(Matrix.transpose exampleSystemMatrix * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * exampleSystemMatrix) =
      Matrix.diagonal (![2, 2] : Fin 2 → ℝ) := by
    rw [exampleSystemMatrix_eq_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one ?_
  rw [hlyap]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- `exampleVecField` is homogeneous of degree `0` across all real scalars. -/
theorem isHomogeneousField_zero_exampleVecField : IsHomogeneousField 0 exampleVecField :=
  isHomogeneousField_zero_linearVecField exampleSystemMatrix

/-- `exampleVecField` is positively homogeneous of degree `0`. -/
theorem isPosHomogeneousField_zero_exampleVecField : IsPosHomogeneousField 0 exampleVecField :=
  isPosHomogeneousField_zero_linearVecField exampleSystemMatrix

/-- `exampleVecField` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_exampleVecField : Continuous exampleVecField :=
  continuous_linearVecField exampleSystemMatrix

/-- Explicit global forward trajectory $x(t) = e^{-t} x_0$ of System `\label{identity}`. -/
noncomputable def exampleODESol (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-t) • x₀

/-- `exampleODESol x₀` is a global forward ODE solution of `exampleVecField` on `[0, ∞)` starting
at `x₀`. -/
theorem isGlobalForwardODESol_exampleODESol (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalForwardODESol exampleVecField Set.univ x₀ (exampleODESol x₀) := by
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨by simp [exampleODESol], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  refine (hderiv.smul_const x₀).hasDerivWithinAt.congr_deriv ?_
  simp [exampleODESol, neg_smul]

end PlanarSystem

/-! ### 2. Invariant Disk Polynomial $P(x_1, x_2) = (x_1 - 1)^2 + (x_2 + 1)^2 - 4$ -/

section InvariantDisk

/-- The invariant circle polynomial $P(x_1, x_2) = (x_1 - 1)^2 + (x_2 + 1)^2 - 4$ in Section 5. -/
noncomputable def examplePoly : MvPolynomial (Fin 2) ℝ :=
  (X 0 - C 1) ^ 2 + (X 1 + C 1) ^ 2 - C 4

/-- Pointwise evaluation formula for `examplePoly`. -/
@[simp]
theorem eval_examplePoly (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval x examplePoly = (x 0 - 1) ^ 2 + (x 1 + 1) ^ 2 - 4 := by
  simp [examplePoly]

/-- Expanded monomial form $P(x_1, x_2) = x_1^2 + x_2^2 - 2 x_1 + 2 x_2 - 2$. -/
theorem examplePoly_eq_expanded :
    examplePoly = X 0 ^ 2 + X 1 ^ 2 - C 2 * X 0 + C 2 * X 1 - C 2 := by
  simp only [examplePoly, map_one, map_ofNat]
  ring

/-- `examplePoly` has total degree at most `2`. -/
theorem totalDegree_examplePoly_le_two : examplePoly.totalDegree ≤ 2 := by
  rw [examplePoly_eq_expanded]
  have hx0sq : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
    rw [totalDegree_X_pow]
  have hx1sq : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
    rw [totalDegree_X_pow]
  have hc2x0 : ((C 2 : MvPolynomial (Fin 2) ℝ) * X 0).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp)
  have hc2x1 : ((C 2 : MvPolynomial (Fin 2) ℝ) * X 1).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp)
  have hc2 : (C 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by simp
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le hx0sq hx1sq)) hc2x0)) hc2x1)) hc2)

/-- At the origin, $P(0, 0) = -2 < 0$. -/
theorem eval_zero_examplePoly :
    MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 2)) examplePoly = -2 := by
  simp only [eval_examplePoly, PiLp.zero_apply]
  norm_num

/-- Partial derivative $\partial_{x_1} P = 2(x_1 - 1)$. -/
theorem pderiv_zero_examplePoly :
    pderiv 0 examplePoly = C 2 * (X 0 - C 1) := by
  rw [examplePoly_eq_expanded]
  simp only [sq, map_sub, map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply,
    smul_eq_mul]
  simp only [map_one, map_ofNat, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
  ring

/-- Partial derivative $\partial_{x_2} P = 2(x_2 + 1)$. -/
theorem pderiv_one_examplePoly :
    pderiv 1 examplePoly = C 2 * (X 1 + C 1) := by
  rw [examplePoly_eq_expanded]
  simp only [sq, map_sub, map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply,
    smul_eq_mul]
  simp only [map_one, map_ofNat, show ((0 : Fin 2) = 1) ↔ False by decide, ↓reduceIte]
  ring

/-- Lie derivative $\mathcal{L}_f P(x) = -2(x_1^2 + x_2^2 - x_1 + x_2)$ along `exampleVecField`. -/
theorem polyLieDeriv_examplePoly (x : EuclideanSpace ℝ (Fin 2)) :
    polyLieDeriv examplePoly exampleVecField x = -2 * (x 0 ^ 2 + x 1 ^ 2 - x 0 + x 1) := by
  rw [polyLieDeriv_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [MvPolynomial.euclideanGrad_apply, pderiv_zero_examplePoly, pderiv_one_examplePoly,
    exampleVecField_apply, PiLp.neg_apply, map_mul, map_sub, map_add, eval_X, eval_C, map_ofNat,
    RCLike.inner_apply, conj_trivial]
  ring

/-- S-procedure identity $\mathcal{L}_f P(x) + P(x) = -(x_1^2 + x_2^2 + 2)$ for all
$x \in \mathbb{R}^2$. -/
theorem polyLieDeriv_examplePoly_add_eval (x : EuclideanSpace ℝ (Fin 2)) :
    polyLieDeriv examplePoly exampleVecField x + MvPolynomial.eval x examplePoly =
      -(x 0 ^ 2 + x 1 ^ 2 + 2) := by
  rw [polyLieDeriv_examplePoly, eval_examplePoly]
  ring

/-- Strict boundary crossing $\mathcal{L}_f P(x) < 0$ on $\{P = 0\}$ for `examplePoly` along
`exampleVecField`. -/
theorem isStrictBoundaryCrossing_examplePoly :
    IsStrictBoundaryCrossing examplePoly exampleVecField := by
  intro x hx
  have hx0 : MvPolynomial.eval x examplePoly = 0 := mem_polyZeroSet_iff.mp hx
  have hsum := polyLieDeriv_examplePoly_add_eval x
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Forward invariance of `{x | P(x) ≤ 0}` under `exampleVecField`. -/
theorem isForwardInvariant_polySublevelSet_examplePoly :
    ODE.IsForwardInvariant exampleVecField (polySublevelSet examplePoly) :=
  isForwardInvariant_polySublevelSet isStrictBoundaryCrossing_examplePoly

/-- Convexity of the disk sublevel set `polySublevelSet examplePoly`. -/
theorem convex_polySublevelSet_examplePoly : Convex ℝ (polySublevelSet examplePoly) := by
  intro x hx y hy a b ha hb hab
  rw [mem_polySublevelSet_iff, eval_examplePoly] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hid :
      (a * x 0 + b * y 0 - 1) ^ 2 + (a * x 1 + b * y 1 + 1) ^ 2 - 4 =
        a * ((x 0 - 1) ^ 2 + (x 1 + 1) ^ 2 - 4) +
          b * ((y 0 - 1) ^ 2 + (y 1 + 1) ^ 2 - 4) -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    rw [hb_eq]; ring
  rw [hid]
  nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
    mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonpos_of_nonneg_of_nonpos hb hy]

/-- Star-convexity of `polySublevelSet examplePoly` about the origin `0`. -/
theorem starConvex_polySublevelSet_examplePoly :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) (polySublevelSet examplePoly) :=
  convex_polySublevelSet_examplePoly.starConvex
    (mem_polySublevelSet_iff.mpr (by rw [eval_zero_examplePoly]; norm_num))

/-- Boundedness of `polySublevelSet examplePoly` (contained in the closed ball of radius `4`). -/
theorem isBounded_polySublevelSet_examplePoly :
    Bornology.IsBounded (polySublevelSet examplePoly) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨4, fun x hx ↦ ?_⟩
  rw [mem_polySublevelSet_iff, eval_examplePoly] at hx
  rw [mem_closedBall_zero_iff]
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hx0_le : x 0 ≤ 3 := by nlinarith [sq_nonneg (x 0 - 3), sq_nonneg (x 1 + 1)]
  have hx1_ge : -3 ≤ x 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 + 3)]
  have hsq_le : ‖x‖ ^ 2 ≤ 4 ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

/-- Radial transversality $\langle \nabla P(y), y \rangle = y_1^2 + y_2^2 + 2 \ge 2 > 0$ on
`{P = 0}`. -/
theorem inner_euclideanGrad_self_pos_examplePoly {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ polyZeroSet examplePoly) :
    0 < ⟪examplePoly.euclideanGrad y, y⟫ := by
  have hneg : ⟪examplePoly.euclideanGrad y, y⟫ = -polyLieDeriv examplePoly exampleVecField y := by
    rw [polyLieDeriv_apply, exampleVecField_apply, inner_neg_right, neg_neg]
  rw [hneg]
  exact neg_pos.mpr (isStrictBoundaryCrossing_examplePoly y hy)

/-- `examplePoly` satisfies `IsStarRadialRoot 2 examplePoly`. -/
theorem isStarRadialRoot_examplePoly : IsStarRadialRoot 2 examplePoly :=
  isStarRadialRoot_of_starConvex totalDegree_examplePoly_le_two
    (by rw [eval_zero_examplePoly]; norm_num)
    starConvex_polySublevelSet_examplePoly
    isBounded_polySublevelSet_examplePoly
    fun y hy ↦ (inner_euclideanGrad_self_pos_examplePoly hy).ne'

/-- `polySublevelSet examplePoly` is a star body (`Convex.IsStarBody`). -/
theorem isStarBody_polySublevelSet_examplePoly :
    Convex.IsStarBody (polySublevelSet examplePoly) :=
  isStarBody_polySublevelSet totalDegree_examplePoly_le_two
    (by rw [eval_zero_examplePoly]; norm_num)
    starConvex_polySublevelSet_examplePoly
    isBounded_polySublevelSet_examplePoly
    fun y hy ↦ (inner_euclideanGrad_self_pos_examplePoly hy).ne'

end InvariantDisk

/-! ### 3. Homogenization $\tilde{P}(x_1, x_2, \tau)$ and Closed-Form $\tau(x_1, x_2)$ -/

section ClosedFormLyapunov

/-- Explicit homogenization identity in Section 5 (`main.tex` line 154):
$$\tilde{P}(x_1, x_2, \tau) = -2 \tau^2 + 2 \tau (-x_1 + x_2) + (x_1^2 + x_2^2).$$ -/
theorem evalHomogenize_examplePoly_eq (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    evalHomogenize 2 examplePoly x τ =
      -2 * τ ^ 2 + 2 * τ * (-x 0 + x 1) + (x 0 ^ 2 + x 1 ^ 2) := by
  have hne : ∀ t : ℝ, t ≠ 0 →
      evalHomogenize 2 examplePoly x t =
        -2 * t ^ 2 + 2 * t * (-x 0 + x 1) + (x 0 ^ 2 + x 1 ^ 2) := by
    intro t ht
    rw [evalHomogenize_eq_pow_mul_eval_inv_smul totalDegree_examplePoly_le_two ht, eval_examplePoly]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [ht]
    ring
  have hcont1 : Continuous (fun t : ℝ ↦ evalHomogenize 2 examplePoly x t) :=
    continuous_evalHomogenize_right 2 examplePoly x
  have hcont2 : Continuous (fun t : ℝ ↦
      -2 * t ^ 2 + 2 * t * (-x 0 + x 1) + (x 0 ^ 2 + x 1 ^ 2)) := by
    continuity
  have hdense : Dense ({t : ℝ | t ≠ 0}) := dense_compl_singleton 0
  exact congr_fun (hcont1.ext_on hdense hcont2 hne) τ

/-- Closed-form algebraic Lyapunov function `\label{lyap}` (`main.tex` line 162):
$$\tau(x_1, x_2) = \frac{x_2 - x_1 + \sqrt{(-x_1 + x_2)^2 + 2(x_1^2 + x_2^2)}}{2}.$$ -/
noncomputable def exampleLyapunovClosedForm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1 - x 0 + Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2))) / 2

/-- Definitional formula for `exampleLyapunovClosedForm`. -/
theorem exampleLyapunovClosedForm_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleLyapunovClosedForm x =
      (x 1 - x 0 + Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2))) / 2 := by
  unfold exampleLyapunovClosedForm; rfl

@[simp]
theorem exampleLyapunovClosedForm_zero :
    exampleLyapunovClosedForm (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simp [exampleLyapunovClosedForm_def]

/-- For every nonzero $x \in \mathbb{R}^2$, `exampleLyapunovClosedForm x` is strictly positive. -/
theorem exampleLyapunovClosedForm_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < exampleLyapunovClosedForm x := by
  have hxy_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext i
    fin_cases i <;> simp [hboth.1, hboth.2]
  have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hxy_ne with h0 | h1
    · positivity
    · positivity
  have hsq_lt : (x 0 - x 1) ^ 2 < (-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  have habs_lt : |x 0 - x 1| < Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hle_abs : x 0 - x 1 ≤ |x 0 - x 1| := le_abs_self _
  rw [exampleLyapunovClosedForm_def]
  linarith

/-- For every nonzero $x \in \mathbb{R}^2$, the minus branch of the quadratic formula
$(x_2 - x_1 - \sqrt{(-x_1 + x_2)^2 + 2(x_1^2 + x_2^2)}) / 2$ is strictly negative. -/
theorem exampleLyapunovClosedForm_neg_root_lt_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (x 1 - x 0 - Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2))) / 2 < 0 := by
  have hxy_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext i
    fin_cases i <;> simp [hboth.1, hboth.2]
  have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hxy_ne with h0 | h1
    · positivity
    · positivity
  have hsq_lt : (x 1 - x 0) ^ 2 < (-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (x 1 - x 0)]
  have habs_lt : |x 1 - x 0| < Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hle_abs : x 1 - x 0 ≤ |x 1 - x 0| := le_abs_self _
  linarith

/-- Quadratic root factorization (`main.tex` lines 156–164): for every $x \in \mathbb{R}^2$ and
$\tau \in \mathbb{R}$, $\tilde{P}(x_1, x_2, \tau) = 0$ holds if and only if $\tau$ equals one of
the two quadratic roots $(x_2 - x_1 \pm \sqrt{(-x_1 + x_2)^2 + 2(x_1^2 + x_2^2)}) / 2$. -/
theorem evalHomogenize_examplePoly_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    evalHomogenize 2 examplePoly x τ = 0 ↔
      τ = exampleLyapunovClosedForm x ∨
        τ = (x 1 - x 0 - Real.sqrt ((-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2))) / 2 := by
  rw [evalHomogenize_examplePoly_eq, exampleLyapunovClosedForm_def]
  set D : ℝ := (-x 0 + x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2)
  have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hfac :
      -2 * τ ^ 2 + 2 * τ * (-x 0 + x 1) + (x 0 ^ 2 + x 1 ^ 2) =
        -2 * (τ - (x 1 - x 0 + Real.sqrt D) / 2) * (τ - (x 1 - x 0 - Real.sqrt D) / 2) := by
    have h1 :
        -2 * (τ - (x 1 - x 0 + Real.sqrt D) / 2) * (τ - (x 1 - x 0 - Real.sqrt D) / 2) =
          -2 * τ ^ 2 + 2 * τ * (-x 0 + x 1) + (D - (-x 0 + x 1) ^ 2) / 2 := by
      calc
        -2 * (τ - (x 1 - x 0 + Real.sqrt D) / 2) * (τ - (x 1 - x 0 - Real.sqrt D) / 2)
          = -2 * τ ^ 2 + 2 * τ * (-x 0 + x 1) + (Real.sqrt D ^ 2 - (-x 0 + x 1) ^ 2) / 2 := by
            ring
        _ = -2 * τ ^ 2 + 2 * τ * (-x 0 + x 1) + (D - (-x 0 + x 1) ^ 2) / 2 := by rw [hsq]
    rw [h1]
    dsimp only [D]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_num

/-- **Exact closed-form identification (`\label{lyap}`)**: for every $x \in \mathbb{R}^2$,
`algebraicLyapunovFun 2 examplePoly x` equals `exampleLyapunovClosedForm x`. -/
theorem algebraicLyapunovFun_examplePoly_eq (x : EuclideanSpace ℝ (Fin 2)) :
    algebraicLyapunovFun 2 examplePoly x = exampleLyapunovClosedForm x := by
  by_cases hx : x = 0
  · subst hx; simp
  · refine isStarRadialRoot_examplePoly.eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero
      hx (exampleLyapunovClosedForm_pos hx) ?_
    exact (evalHomogenize_examplePoly_eq_zero_iff x _).mpr (Or.inl rfl)

/-- **Closed-form algebraic Lyapunov stability for System `\label{identity}`**:
`exampleLyapunovClosedForm` is positively homogeneous of degree `1`, bounded between positive
multiples of `‖x‖`, strictly decreasing along every nonzero trajectory of `exampleVecField`,
and certifies both Lyapunov and asymptotic stability of the origin. -/
theorem exampleLyapunovClosedForm_isLyapunov :
    (∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin 2),
      exampleLyapunovClosedForm (r • x) = r * exampleLyapunovClosedForm x) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      c₁ * ‖x‖ ≤ exampleLyapunovClosedForm x ∧ exampleLyapunovClosedForm x ≤ c₂ * ‖x‖) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol exampleVecField Set.univ x₀ x →
        AntitoneOn (fun s ↦ exampleLyapunovClosedForm (x s)) (Ici 0)) ∧
    ODE.IsLyapunovStableOn exampleVecField Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
    ODE.IsAsympStableOn exampleVecField Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hmain := algebraicLyapunovFun_isLyapunov_of_homogeneous
    isPosHomogeneousField_zero_exampleVecField
    continuous_exampleVecField.continuousOn
    totalDegree_examplePoly_le_two
    (by rw [eval_zero_examplePoly]; norm_num)
    starConvex_polySublevelSet_examplePoly
    isBounded_polySublevelSet_examplePoly
    (fun y hy ↦ (inner_euclideanGrad_self_pos_examplePoly hy).ne')
    isStrictBoundaryCrossing_examplePoly
  have hfun : algebraicLyapunovFun 2 examplePoly = exampleLyapunovClosedForm :=
    funext algebraicLyapunovFun_examplePoly_eq
  rw [hfun] at hmain
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-- **Contour characterization (Figure 1 `\label{fig:Vee}`, `main.tex` lines 166–174)**:
for every level $r > 0$, $\tau(x_1, x_2) = r$ if and only if $(x_1, x_2)$ lies on the shifted
circle $(x_1 - r)^2 + (x_2 + r)^2 = (2 r)^2$. -/
theorem exampleLyapunovClosedForm_eq_iff_circle {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    exampleLyapunovClosedForm x = r ↔ (x 0 - r) ^ 2 + (x 1 + r) ^ 2 = (2 * r) ^ 2 := by
  have hscale : exampleLyapunovClosedForm x = r ↔
      r⁻¹ * algebraicLyapunovFun 2 examplePoly x = 1 := by
    rw [algebraicLyapunovFun_examplePoly_eq, inv_mul_eq_one₀ hr.ne', eq_comm]
  rw [hscale,
    ← isStarRadialRoot_examplePoly.algebraicLyapunovFun_smul (inv_pos.mpr hr) x,
    isStarRadialRoot_examplePoly.algebraicLyapunovFun_eq_one_iff totalDegree_examplePoly_le_two,
    mem_polyZeroSet_iff, eval_examplePoly]
  simp only [PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro heq
    have hmul : r ^ 2 * ((r⁻¹ * x 0 - 1) ^ 2 + (r⁻¹ * x 1 + 1) ^ 2 - 4) = r ^ 2 * 0 :=
      congrArg (fun z ↦ r ^ 2 * z) heq
    have hring : r ^ 2 * ((r⁻¹ * x 0 - 1) ^ 2 + (r⁻¹ * x 1 + 1) ^ 2 - 4) =
        (x 0 - r) ^ 2 + (x 1 + r) ^ 2 - (2 * r) ^ 2 := by
      field_simp [hr.ne']; ring
    linarith
  · intro hcirc
    have hring : (r⁻¹ * x 0 - 1) ^ 2 + (r⁻¹ * x 1 + 1) ^ 2 - 4 =
        ((x 0 - r) ^ 2 + (x 1 + r) ^ 2 - (2 * r) ^ 2) / r ^ 2 := by
      field_simp [hr.ne']; ring
    rw [hring, hcirc, sub_self, zero_div]

/-- Explicit Figure 1 (`\label{fig:Vee}`) contours for $\tau \in \{0.25, 0.5, 1\}$:
- $\tau(x) = 1/4 \iff (x_1 - 1/4)^2 + (x_2 + 1/4)^2 = 1/4$,
- $\tau(x) = 1/2 \iff (x_1 - 1/2)^2 + (x_2 + 1/2)^2 = 1$,
- $\tau(x) = 1 \iff (x_1 - 1)^2 + (x_2 + 1)^2 = 4$. -/
theorem exampleLyapunovClosedForm_contours_figure1 (x : EuclideanSpace ℝ (Fin 2)) :
    (exampleLyapunovClosedForm x = 1 / 4 ↔
      (x 0 - 1 / 4) ^ 2 + (x 1 + 1 / 4) ^ 2 = 1 / 4) ∧
    (exampleLyapunovClosedForm x = 1 / 2 ↔
      (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 = 1) ∧
    (exampleLyapunovClosedForm x = 1 ↔
      (x 0 - 1) ^ 2 + (x 1 + 1) ^ 2 = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show (2 * (1 / 4 : ℝ)) ^ 2 = 1 / 4 by norm_num] using
      exampleLyapunovClosedForm_eq_iff_circle (by norm_num : (0 : ℝ) < 1 / 4) x
  · simpa only [show (2 * (1 / 2 : ℝ)) ^ 2 = 1 by norm_num] using
      exampleLyapunovClosedForm_eq_iff_circle (by norm_num : (0 : ℝ) < 1 / 2) x
  · simpa only [show (2 * (1 : ℝ)) ^ 2 = 4 by norm_num] using
      exampleLyapunovClosedForm_eq_iff_circle zero_lt_one x

end ClosedFormLyapunov

end Papers.arxiv_2303_02185
