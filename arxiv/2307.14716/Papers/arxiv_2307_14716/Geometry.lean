module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.MetricLieGroup.SemidirectProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Vertically Invariant Surfaces in Semidirect-Product Metric Lie Groups `ℝ² ⋊_A ℝ`

This module formalizes Sections 2, 3, and 4 of David Moya, *Vertically invariant minimal surfaces
in unimodular semidirect products* (`arXiv:2307.14716v1`), built directly on the canonical
semidirect-product metric Lie group `TauCeti.SemidirectR2R A` and algebraic Levi-Civita connection
`LieAlgebra.metricLeviCivita` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_14716.coordMetricInner`: the coordinate-basis Riemannian inner product
  in `{\partial_x, \partial_y, \partial_z}` along `ℝ² ⋊_A ℝ`.
* `Papers.arxiv_2307_14716.lc_e0_e0` – `Papers.arxiv_2307_14716.lc_e2_e2`: explicit Levi-Civita
  connection table `\nabla_{E_i} E_j` of the left-invariant orthonormal frame `(E_1, E_2, E_3)` of
  `TauCeti.SemidirectR2R A`.
* `Papers.arxiv_2307_14716.rightKillingCoords`: the right-invariant Killing vector fields
  `F_1, F_2, F_3` in global coordinates `(x, y, z)`.
* `Papers.arxiv_2307_14716.verticalTranslation`,
  `Papers.arxiv_2307_14716.verticallyInvariantParam`,
  `Papers.arxiv_2307_14716.verticallyInvariantSurface`: vertical left translation
  `\phi_s(p) = (0, 0, s) * p` and the vertically invariant surface `\Phi(t, s) = \phi_s(\gamma(t))`.
* `Papers.arxiv_2307_14716.firstFundFormE`, `firstFundFormF`, `firstFundFormG`,
  `unitNormalFrame`, `secondFundFormE`, `secondFundFormF`, `secondFundFormG`,
  `meanCurvatureValue`, `cmcOdeRhs`, `gaussianCurvatureValue`: first and second fundamental form
  coefficients, unit normal, constant mean curvature ODE `(21)`, and Gaussian curvature formula.
* `Papers.arxiv_2307_14716.solMatrix`, `nilMatrix`, `e2Matrix`: unimodular normal-form
  matrices and specializations of the CMC ODE to `\mathrm{Sol}_3`, `\mathrm{Nil}_3`, and
  `\widetilde{E}(2)`.

## Source correspondence

* `main.tex` (`arXiv:2307.14716v1`), Section 2 (`\label{sec2}`,
  eqs. `(6)`, `(3)`, `(3')`, `(4)`, `(5)`, `(7)`, Definition 1 at L123), Section 3 (`\label{sec3}`,
  eqs. `(8)`–`(19)`, `(sistema)`, `(21)`), Section 4 (`\label{sec4}`, eqs. `(solgeneral)`,
  `(341)`, `(nil)`, `(26)`, `(25)`), and Section 7 (`\label{sec7}`, eq. `(sistemagauss)`).

## Formalization Notes

* In Section 7, eq. `(sistemagauss)` (`main.tex:749`), the denominator of `K` in flat
  `\widetilde{E}(2)` is printed as `(1 + (x\cos\theta + y\sin\theta))^2` rather than
  `(1 + (x\cos\theta + y\sin\theta)^2)^2`; see `gaussianCurvatureValue_e2Matrix_one` and
  `gaussianCurvatureValue_e2Matrix_one_printed_ne`.
-/

public section

open Bundle Manifold Real
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2307_14716

open TauCeti

/-- Ambient model space `EuclideanSpace ℝ (Fin 3)` for `SemidirectR2R A`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Horizontal plane `EuclideanSpace ℝ (Fin 2)`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Standard smooth model with corners on `E3`. -/
abbrev J3 := 𝓘(ℝ, E3)

section MetricAndConnection

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- Coordinate representation of the left-invariant Riemannian inner product of `SemidirectR2R A`
at height `z` evaluated on coordinate tangent vectors `u, w ∈ ℝ³`: since left translation by
`(x, y, z)` has linear differential `(u_h, u_z) ↦ (exp(z A) u_h, u_z)`, pulling back the
orthonormal metric at the identity gives `⟪exp(-z A) u_h, exp(-z A) w_h⟫ + u_z * w_z`. -/
def coordMetricInner (z : ℝ) (u w : E3) : ℝ :=
  inner ℝ (SemidirectR2R.expOp A (-z) (SemidirectR2R.horizCLM u))
      (SemidirectR2R.expOp A (-z) (SemidirectR2R.horizCLM w)) +
    SemidirectR2R.vertCLM u * SemidirectR2R.vertCLM w

/-- `coordMetricInner` agrees with the Riemannian metric of `SemidirectR2R A` at `mk x y z`. -/
theorem coordMetricInner_eq_inner (x y z : ℝ) (u w : E3) :
    coordMetricInner A z u w =
      inner ℝ
        ((tangentSpaceCastModel J3 (SemidirectR2R.mk (A := A) x y z)).symm u)
        ((tangentSpaceCastModel J3 (SemidirectR2R.mk (A := A) x y z)).symm w) := by
  rw [SemidirectR2R.inner_apply]
  simp [coordMetricInner]

/-- Explicit expansion of `coordMetricInner` in terms of the matrix entries `a_{ij}(-z)` of
`exp(-z A)` (equation `(3')`). -/
theorem coordMetricInner_expand (z : ℝ) (u w : E3) :
    let a11 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 0
    let a21 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 1
    let a12 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 0
    let a22 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 1
    coordMetricInner A z u w =
      (a11 ^ 2 + a21 ^ 2) * (u 0 * w 0) +
      (a12 ^ 2 + a22 ^ 2) * (u 1 * w 1) +
      (a11 * a12 + a21 * a22) * (u 0 * w 1 + u 1 * w 0) +
      u 2 * w 2 := by
  dsimp only
  set v := SemidirectR2R.horizCLM u
  set v' := SemidirectR2R.horizCLM w
  have hv : v = u 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      u 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [v, SemidirectR2R.horizCLM_apply]
  have hv' : v' = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [v', SemidirectR2R.horizCLM_apply]
  have hev : SemidirectR2R.expOp A (-z) v =
      u 0 • SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) +
      u 1 • SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) := by
    rw [hv, map_add, map_smul, map_smul]
  have hev' : SemidirectR2R.expOp A (-z) v' =
      w 0 • SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) +
      w 1 • SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) := by
    rw [hv', map_add, map_smul, map_smul]
  unfold coordMetricInner
  rw [hev, hev']
  simp only [SemidirectR2R.vertCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, star_trivial]
  ring

/-- Canonical left-invariant orthonormal basis vector `E_i` (`i = 0, 1, 2` for `E_1, E_2, E_3`)
of `GroupLieAlgebra J3 (SemidirectR2R A)`. -/
def frameE (i : Fin 3) : GroupLieAlgebra J3 (SemidirectR2R A) :=
  SemidirectR2R.stdBasis A i

/-- Left-invariant vector field `E_i(p)` evaluated in global coordinate space `E3` (eq. `(3)`):
`E_1(x, y, z) = (a_{11}(z), a_{21}(z), 0)`, `E_2(x, y, z) = (a_{12}(z), a_{22}(z), 0)`,
`E_3(x, y, z) = (0, 0, 1)`. -/
theorem frameE_vectorField_coords (i : Fin 3) (p : SemidirectR2R A) :
    tangentSpaceCastModel J3 p (mulInvariantVectorField (frameE A i) p) =
      SemidirectR2R.horizEmbedCLM
          (SemidirectR2R.expOp A p.vert
            (SemidirectR2R.horizCLM (EuclideanSpace.single i 1))) +
        SemidirectR2R.vertEmbedCLM (SemidirectR2R.vertCLM (EuclideanSpace.single i 1)) := by
  rw [SemidirectR2R.tangentSpaceCastModel_mulInvariantVectorField]
  simp [frameE, SemidirectR2R.tangentSpaceCastModel_stdBasis]

section LeviCivitaTable

attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne

private theorem inner_stdBasis_eq (i j : Fin 3) :
    inner ℝ (SemidirectR2R.stdBasis A i) (SemidirectR2R.stdBasis A j) =
      if i = j then 1 else 0 :=
  (SemidirectR2R.stdBasis A).inner_eq_ite i j

private theorem inner_lc_stdBasis (i j k : Fin 3) :
    inner ℝ
      (LieAlgebra.metricLeviCivita (SemidirectR2R.stdBasis A i) (SemidirectR2R.stdBasis A j))
      (SemidirectR2R.stdBasis A k) =
    (1 / 2 : ℝ) *
      (inner ℝ ⁅SemidirectR2R.stdBasis A i, SemidirectR2R.stdBasis A j⁆
          (SemidirectR2R.stdBasis A k) -
       inner ℝ ⁅SemidirectR2R.stdBasis A j, SemidirectR2R.stdBasis A k⁆
          (SemidirectR2R.stdBasis A i) +
       inner ℝ ⁅SemidirectR2R.stdBasis A k, SemidirectR2R.stdBasis A i⁆
          (SemidirectR2R.stdBasis A j)) := by
  rw [LieAlgebra.inner_metricLeviCivita]
  ring

private theorem lc_eq_sum_stdBasis (i j : Fin 3) :
    LieAlgebra.metricLeviCivita (frameE A i) (frameE A j) =
      ∑ k : Fin 3,
        (inner ℝ
          (LieAlgebra.metricLeviCivita (SemidirectR2R.stdBasis A i) (SemidirectR2R.stdBasis A j))
          (SemidirectR2R.stdBasis A k)) • frameE A k := by
  let _ := LieAlgebra.finiteDimensionalTangentSpaceOne (I := J3) (G := SemidirectR2R A)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw : w = ∑ m : Fin 3,
      inner ℝ w (SemidirectR2R.stdBasis A m) • SemidirectR2R.stdBasis A m := by
    conv_lhs => rw [← (SemidirectR2R.stdBasis A).sum_repr w]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  conv_lhs => rw [hw]
  simp only [frameE, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm]
  simp only [mul_comm]

/-- Equation `(4)`, entry `(1,1)`: `\nabla_{E_1} E_1 = A_{00} E_3`. -/
theorem lc_e0_e0 :
    LieAlgebra.metricLeviCivita (frameE A 0) (frameE A 0) = A 0 0 • frameE A 2 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  have h01 : ⁅SemidirectR2R.stdBasis A 0, SemidirectR2R.stdBasis A 1⁆ = 0 :=
    SemidirectR2R.bracket_e0_e1 A
  have h02 : ⁅SemidirectR2R.stdBasis A 0, SemidirectR2R.stdBasis A 2⁆ =
      -(A 0 0 • SemidirectR2R.stdBasis A 0 + A 1 0 • SemidirectR2R.stdBasis A 1) := by
    rw [← lie_skew, SemidirectR2R.bracket_e2_e0]
  simp only [inner_lc_stdBasis, lie_self, h01, h02, SemidirectR2R.bracket_e2_e0,
    inner_zero_left, inner_neg_left, inner_add_left, inner_smul_left, starRingEnd_apply,
    star_trivial, inner_stdBasis_eq]
  norm_num
  module

/-- Equation `(4)`, entry `(1,2)`: `\nabla_{E_1} E_2 = \frac{A_{01} + A_{10}}{2} E_3`. -/
theorem lc_e0_e1 :
    LieAlgebra.metricLeviCivita (frameE A 0) (frameE A 1) =
      ((A 0 1 + A 1 0) / 2) • frameE A 2 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  simp only [inner_lc_stdBasis, lie_self, SemidirectR2R.bracket_e0_e1,
    SemidirectR2R.bracket_e1_e2, SemidirectR2R.bracket_e2_e0, inner_zero_left,
    inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply,
    star_trivial, inner_stdBasis_eq]
  norm_num
  module

/-- Equation `(4)`, entry `(1,3)`:
`\nabla_{E_1} E_3 = -A_{00} E_1 - \frac{A_{01} + A_{10}}{2} E_2`. -/
theorem lc_e0_e2 :
    LieAlgebra.metricLeviCivita (frameE A 0) (frameE A 2) =
      (-A 0 0) • frameE A 0 + (-((A 0 1 + A 1 0) / 2)) • frameE A 1 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  have h02 : ⁅SemidirectR2R.stdBasis A 0, SemidirectR2R.stdBasis A 2⁆ =
      -(A 0 0 • SemidirectR2R.stdBasis A 0 + A 1 0 • SemidirectR2R.stdBasis A 1) := by
    rw [← lie_skew, SemidirectR2R.bracket_e2_e0]
  have h10 : ⁅SemidirectR2R.stdBasis A 1, SemidirectR2R.stdBasis A 0⁆ = 0 := by
    rw [← lie_skew, SemidirectR2R.bracket_e0_e1, neg_zero]
  simp only [inner_lc_stdBasis, lie_self, h02, h10, SemidirectR2R.bracket_e2_e0,
    SemidirectR2R.bracket_e2_e1, inner_zero_left, inner_neg_left, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial, inner_stdBasis_eq]
  norm_num
  module

/-- Equation `(4)`, entry `(2,1)`: `\nabla_{E_2} E_1 = \frac{A_{01} + A_{10}}{2} E_3`. -/
theorem lc_e1_e0 :
    LieAlgebra.metricLeviCivita (frameE A 1) (frameE A 0) =
      ((A 0 1 + A 1 0) / 2) • frameE A 2 := by
  have hswap := LieAlgebra.metricLeviCivita_sub_swap (frameE A 1) (frameE A 0)
  have hbr : ⁅frameE A 1, frameE A 0⁆ = 0 := by
    change ⁅SemidirectR2R.stdBasis A 1, SemidirectR2R.stdBasis A 0⁆ = 0
    rw [← lie_skew, SemidirectR2R.bracket_e0_e1, neg_zero]
  rw [hbr, sub_eq_zero] at hswap
  rw [hswap, lc_e0_e1]

/-- Equation `(4)`, entry `(2,2)`: `\nabla_{E_2} E_2 = A_{11} E_3`. -/
theorem lc_e1_e1 :
    LieAlgebra.metricLeviCivita (frameE A 1) (frameE A 1) = A 1 1 • frameE A 2 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  have h10 : ⁅SemidirectR2R.stdBasis A 1, SemidirectR2R.stdBasis A 0⁆ = 0 := by
    rw [← lie_skew, SemidirectR2R.bracket_e0_e1, neg_zero]
  simp only [inner_lc_stdBasis, lie_self, h10, SemidirectR2R.bracket_e1_e2,
    SemidirectR2R.bracket_e2_e1, inner_zero_left, inner_sub_left, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial, inner_stdBasis_eq]
  norm_num
  module

/-- Equation `(4)`, entry `(2,3)`:
`\nabla_{E_2} E_3 = -\frac{A_{01} + A_{10}}{2} E_1 - A_{11} E_2`. -/
theorem lc_e1_e2 :
    LieAlgebra.metricLeviCivita (frameE A 1) (frameE A 2) =
      (-((A 0 1 + A 1 0) / 2)) • frameE A 0 + (-A 1 1) • frameE A 1 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  simp only [inner_lc_stdBasis, lie_self, SemidirectR2R.bracket_e1_e2,
    SemidirectR2R.bracket_e2_e0, SemidirectR2R.bracket_e2_e1, SemidirectR2R.bracket_e0_e1,
    inner_zero_left, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply,
    star_trivial, inner_stdBasis_eq]
  norm_num
  module

/-- Equation `(4)`, entry `(3,1)`: `\nabla_{E_3} E_1 = \frac{A_{10} - A_{01}}{2} E_2`. -/
theorem lc_e2_e0 :
    LieAlgebra.metricLeviCivita (frameE A 2) (frameE A 0) =
      ((A 1 0 - A 0 1) / 2) • frameE A 1 := by
  have hswap := LieAlgebra.metricLeviCivita_sub_swap (frameE A 2) (frameE A 0)
  have hbr : ⁅frameE A 2, frameE A 0⁆ = A 0 0 • frameE A 0 + A 1 0 • frameE A 1 :=
    SemidirectR2R.bracket_e2_e0 A
  rw [sub_eq_iff_eq_add] at hswap
  rw [hswap, hbr, lc_e0_e2]
  module

/-- Equation `(4)`, entry `(3,2)`: `\nabla_{E_3} E_2 = \frac{A_{01} - A_{10}}{2} E_1`. -/
theorem lc_e2_e1 :
    LieAlgebra.metricLeviCivita (frameE A 2) (frameE A 1) =
      ((A 0 1 - A 1 0) / 2) • frameE A 0 := by
  have hswap := LieAlgebra.metricLeviCivita_sub_swap (frameE A 2) (frameE A 1)
  have hbr : ⁅frameE A 2, frameE A 1⁆ = A 0 1 • frameE A 0 + A 1 1 • frameE A 1 :=
    SemidirectR2R.bracket_e2_e1 A
  rw [sub_eq_iff_eq_add] at hswap
  rw [hswap, hbr, lc_e1_e2]
  module

/-- Equation `(4)`, entry `(3,3)`: `\nabla_{E_3} E_3 = 0`. -/
theorem lc_e2_e2 :
    LieAlgebra.metricLeviCivita (frameE A 2) (frameE A 2) = 0 := by
  rw [lc_eq_sum_stdBasis, Fin.sum_univ_three]
  have h02 : ⁅SemidirectR2R.stdBasis A 0, SemidirectR2R.stdBasis A 2⁆ =
      -(A 0 0 • SemidirectR2R.stdBasis A 0 + A 1 0 • SemidirectR2R.stdBasis A 1) := by
    rw [← lie_skew, SemidirectR2R.bracket_e2_e0]
  have h12 : ⁅SemidirectR2R.stdBasis A 1, SemidirectR2R.stdBasis A 2⁆ =
      -(A 0 1 • SemidirectR2R.stdBasis A 0 + A 1 1 • SemidirectR2R.stdBasis A 1) := by
    rw [← lie_skew, SemidirectR2R.bracket_e2_e1]
  simp only [inner_lc_stdBasis, lie_self, h02, h12, SemidirectR2R.bracket_e2_e0,
    SemidirectR2R.bracket_e2_e1, inner_zero_left, inner_neg_left, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial, inner_stdBasis_eq]
  norm_num

end LeviCivitaTable

/-- Right-invariant Killing vector fields `F_1, F_2, F_3` of `SemidirectR2R A` in global
coordinates `(x, y, z)` (eq. `(5)`): `F_1 = (1, 0, 0)`, `F_2 = (0, 1, 0)`,
`F_3(x, y, z) = (A_{00} x + A_{01} y, A_{10} x + A_{11} y, 1)`. -/
def rightKillingCoords (i : Fin 3) (x y _z : ℝ) : E3 :=
  match i with
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![A 0 0 * x + A 0 1 * y, A 1 0 * x + A 1 1 * y, 1]

/-- Vertical left translation `\phi_s(p) = (0, 0, s) * p` on `SemidirectR2R A` (eq. `(7)`). -/
def verticalTranslation (s : ℝ) (p : SemidirectR2R A) : SemidirectR2R A :=
  SemidirectR2R.mk (A := A) 0 0 s * p

/-- Coordinate formula for `verticalTranslation` (eq. `(7)`):
`\phi_s(x, y, z) = (\exp(s A) (x, y)^T, s + z)`. -/
theorem verticalTranslation_mk (s x y z : ℝ) :
    verticalTranslation A s (SemidirectR2R.mk (A := A) x y z) =
      SemidirectR2R.mkHorizVert (A := A)
        (SemidirectR2R.expOp A s (WithLp.toLp 2 ![x, y])) (s + z) := by
  apply SemidirectR2R.ext_horiz_vert
  · simp [verticalTranslation, SemidirectR2R.horiz_mul, SemidirectR2R.horiz_mk,
      SemidirectR2R.vert_mk]
  · simp [verticalTranslation, SemidirectR2R.vert_mul, SemidirectR2R.vert_mk]

/-- Parametrization `\Phi(t, s) = \phi_s(\gamma(t))` of the vertically invariant surface
generated by a horizontal curve `\gamma(t) = (x(t), y(t), 0)` (Definition 1, `main.tex:123`). -/
def verticallyInvariantParam (x y : ℝ → ℝ) (t s : ℝ) : SemidirectR2R A :=
  verticalTranslation A s (SemidirectR2R.mk (A := A) (x t) (y t) 0)

/-- The image set `\Sigma = \Phi(\mathbb{R}^2)` of a vertically invariant surface generated by
`\gamma(t) = (x(t), y(t), 0)`. -/
def verticallyInvariantSurface (x y : ℝ → ℝ) : Set (SemidirectR2R A) :=
  Set.range fun q : ℝ × ℝ ↦ verticallyInvariantParam A x y q.1 q.2

end MetricAndConnection

section FundamentalFormsAndCMC

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- Horizontal drift component `\delta(x, y) = A_{00} x + A_{01} y` of `F_3` (L158). -/
def driftDelta (x y : ℝ) : ℝ := A 0 0 * x + A 0 1 * y

/-- Horizontal drift component `\varepsilon(x, y) = A_{10} x + A_{11} y` of `F_3` (L158). -/
def driftEpsilon (x y : ℝ) : ℝ := A 1 0 * x + A 1 1 * y

/-- Frame coordinates `(cos \theta, sin \theta, 0)` of `\Phi_t(t, 0)` in `{E_1, E_2, E_3}`
(eq. `(8)`–`(9)`). -/
def phiTFrame (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ, Real.sin θ, 0]

/-- Frame coordinates `(\delta(x, y), \varepsilon(x, y), 1)` of `\Phi_s(t, 0)` in
`{E_1, E_2, E_3}` (eq. `(11)`). -/
def phiSFrame (x y : ℝ) : Fin 3 → ℝ :=
  ![driftDelta A x y, driftEpsilon A x y, 1]

/-- First fundamental form coefficient `E = 1` of `\Phi` at `(t, 0)` for an arc-length curve
`(x'(t), y'(t)) = (\cos\theta(t), \sin\theta(t))` (eq. `(12)`). -/
def firstFundFormE : ℝ := 1

/-- First fundamental form coefficient `F = \delta \cos\theta + \varepsilon \sin\theta` at
`(t, 0)` (eq. `(12)`). -/
def firstFundFormF (x y θ : ℝ) : ℝ :=
  driftDelta A x y * Real.cos θ + driftEpsilon A x y * Real.sin θ

/-- First fundamental form coefficient `G = 1 + \delta^2 + \varepsilon^2` at `(t, 0)`
(eq. `(12)`). -/
def firstFundFormG (x y : ℝ) : ℝ :=
  1 + driftDelta A x y ^ 2 + driftEpsilon A x y ^ 2

/-- Verification of eq. `(12)` from the frame inner product of `\Phi_t` and `\Phi_s`. -/
theorem firstFundForm_from_frame (x y θ : ℝ) :
    (∑ i : Fin 3, phiTFrame θ i * phiTFrame θ i) = firstFundFormE ∧
    (∑ i : Fin 3, phiTFrame θ i * phiSFrame A x y i) = firstFundFormF A x y θ ∧
    (∑ i : Fin 3, phiSFrame A x y i * phiSFrame A x y i) = firstFundFormG A x y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [phiTFrame, firstFundFormE, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    have h := Real.cos_sq_add_sin_sq θ
    linarith
  · simp only [phiTFrame, phiSFrame, firstFundFormF, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  · simp only [phiSFrame, firstFundFormG, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring

/-- Area element squared `E G - F^2 = 1 + (\delta \sin\theta - \varepsilon \cos\theta)^2 > 0`. -/
theorem firstFundForm_det_eq (x y θ : ℝ) :
    firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2 =
      1 + (driftDelta A x y * Real.sin θ - driftEpsilon A x y * Real.cos θ) ^ 2 := by
  simp only [firstFundFormE, firstFundFormF, firstFundFormG]
  have h := Real.cos_sq_add_sin_sq θ
  calc
    1 * (1 + driftDelta A x y ^ 2 + driftEpsilon A x y ^ 2) -
        (driftDelta A x y * Real.cos θ + driftEpsilon A x y * Real.sin θ) ^ 2
      = 1 + (driftDelta A x y ^ 2 + driftEpsilon A x y ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          (driftDelta A x y * Real.cos θ + driftEpsilon A x y * Real.sin θ) ^ 2 := by
          linear_combination (driftDelta A x y ^ 2 + driftEpsilon A x y ^ 2) * h.symm
    _ = 1 + (driftDelta A x y * Real.sin θ - driftEpsilon A x y * Real.cos θ) ^ 2 := by ring

theorem firstFundForm_det_pos (x y θ : ℝ) :
    0 < firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2 := by
  rw [firstFundForm_det_eq]
  positivity

/-- Coordinate velocity of `s ↦ verticalTranslation A s (mk x y z)` at `s = 0` equals the
right-invariant Killing vector field `F_3(x, y, z)` (eq. `(10)`), which along `z = 0` equals
`phiSFrame A x y` (eq. `(11)`). -/
theorem hasDerivAt_verticalTranslation_zero (x y z : ℝ) :
    HasDerivAt
        (fun s ↦ SemidirectR2R.toVec A
          (verticalTranslation A s (SemidirectR2R.mk (A := A) x y z)))
        (rightKillingCoords A 2 x y z) 0 ∧
      rightKillingCoords A 2 x y 0 = WithLp.toLp 2 (phiSFrame A x y) := by
  refine ⟨?_, ?_⟩
  · have hfn : (fun s ↦ SemidirectR2R.toVec A
        (verticalTranslation A s (SemidirectR2R.mk (A := A) x y z))) =
        fun s ↦ SemidirectR2R.horizEmbedCLM
            (SemidirectR2R.expOp A s (WithLp.toLp 2 ![x, y])) +
          SemidirectR2R.vertEmbedCLM (s + z) := by
      ext s i
      rw [verticalTranslation_mk, SemidirectR2R.toVec_mkHorizVert]
    rw [hfn]
    have hexp := SemidirectR2R.hasDerivAt_expOp_apply A (WithLp.toLp 2 ![x, y]) 0
    have hh : HasDerivAt
        (fun s : ℝ ↦ SemidirectR2R.horizEmbedCLM
          (SemidirectR2R.expOp A s (WithLp.toLp 2 ![x, y])))
        (SemidirectR2R.horizEmbedCLM
          (SemidirectR2R.expOp A 0 (SemidirectR2R.Aop A (WithLp.toLp 2 ![x, y])))) 0 := by
      simpa [Function.comp_def] using SemidirectR2R.horizEmbedCLM.hasFDerivAt.comp_hasDerivAt 0 hexp
    have hv : HasDerivAt (fun s : ℝ ↦ SemidirectR2R.vertEmbedCLM (s + z))
        (SemidirectR2R.vertEmbedCLM 1) 0 := by
      have h1 := SemidirectR2R.vertEmbedCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const z)
      simpa [Function.comp_def] using h1
    convert hh.add hv using 1
    rw [SemidirectR2R.expOp_zero, one_apply_eq_self]
    ext i
    fin_cases i <;>
      simp [rightKillingCoords, SemidirectR2R.Aop_apply_zero, SemidirectR2R.Aop_apply_one]
  · ext i
    fin_cases i <;> simp [rightKillingCoords, phiSFrame, driftDelta, driftEpsilon]

/-- Coordinate velocity of `s ↦ verticalTranslation A s p` at any `s : ℝ` equals `F_3` evaluated
at `q = verticalTranslation A s p` (`\Phi_s(t, s) = (F_3)_{\Phi(t,s)}`, `main.tex:146`). -/
theorem hasDerivAt_verticalTranslation (s : ℝ) (p : SemidirectR2R A) :
    HasDerivAt (fun r ↦ SemidirectR2R.toVec A (verticalTranslation A r p))
      (rightKillingCoords A 2 (verticalTranslation A s p).x
        (verticalTranslation A s p).y (verticalTranslation A s p).z) s := by
  set q := verticalTranslation A s p
  have hshift : (fun r ↦ SemidirectR2R.toVec A (verticalTranslation A r p)) =
      fun r ↦ SemidirectR2R.toVec A
        (verticalTranslation A (r - s) (SemidirectR2R.mk (A := A) q.x q.y q.z)) := by
    ext r i
    have hmk : SemidirectR2R.mk (A := A) 0 0 r =
        SemidirectR2R.mk (A := A) 0 0 (r - s) * SemidirectR2R.mk (A := A) 0 0 s := by
      have hz : (WithLp.toLp 2 ![0, 0] : E2) = 0 := by ext j; fin_cases j <;> rfl
      apply SemidirectR2R.ext_horiz_vert
      · simp [SemidirectR2R.horiz_mul, SemidirectR2R.horiz_mk, hz]
      · simp [SemidirectR2R.vert_mul, SemidirectR2R.vert_mk]
    have hq_def : SemidirectR2R.mk (A := A) 0 0 s * p = q := rfl
    have hmul : verticalTranslation A r p =
        verticalTranslation A (r - s) (SemidirectR2R.mk (A := A) q.x q.y q.z) := by
      rw [SemidirectR2R.mk_x_y_z q]
      simp only [verticalTranslation, hmk, mul_assoc, hq_def]
    rw [hmul]
  rw [hshift]
  have h0 := (hasDerivAt_verticalTranslation_zero A q.x q.y q.z).1
  let f : ℝ → E3 := fun u ↦ SemidirectR2R.toVec A
    (verticalTranslation A u (SemidirectR2R.mk (A := A) q.x q.y q.z))
  let g : ℝ → ℝ := fun r ↦ r - s
  have hg : HasDerivAt g 1 s := by simpa [g] using (hasDerivAt_id s).sub_const s
  have hf : HasFDerivAt f
      (ContinuousLinearMap.toSpanSingleton ℝ (rightKillingCoords A 2 q.x q.y q.z)) (g s) := by
    have hs0 : g s = 0 := sub_self s
    rw [hs0]
    exact h0.hasFDerivAt
  simpa [f, g, Function.comp_def] using hf.comp_hasDerivAt s hg

/-- Equation `(5)`: `F_1 = \partial_x` and `F_2 = \partial_y` are the coordinate velocity
fields at `s = 0` of the horizontal left-translation isometry one-parameter groups
`(s, 0, 0) * ·` and `(0, s, 0) * ·`, completing the right-invariant Killing basis
`F_1, F_2, F_3`. -/
theorem hasDerivAt_leftMul_horiz (p : SemidirectR2R A) :
    HasDerivAt
        (fun s ↦ SemidirectR2R.toVec A
          (SemidirectR2R.mulLeftIsom A (SemidirectR2R.mk s 0 0) p))
        (rightKillingCoords A 0 p.x p.y p.z) 0 ∧
      HasDerivAt
        (fun s ↦ SemidirectR2R.toVec A
          (SemidirectR2R.mulLeftIsom A (SemidirectR2R.mk 0 s 0) p))
        (rightKillingCoords A 1 p.x p.y p.z) 0 := by
  have hp_vec : SemidirectR2R.toVec A p = WithLp.toLp 2 ![p.x, p.y, p.z] := by
    have h := congrArg (SemidirectR2R.toVec A) (SemidirectR2R.mk_x_y_z p)
    rw [SemidirectR2R.toVec_mk] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · have hfn :
        (fun s ↦ SemidirectR2R.toVec A
          (SemidirectR2R.mulLeftIsom A (SemidirectR2R.mk s 0 0) p)) =
          fun s ↦ SemidirectR2R.toVec A p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext s i
      simp only [SemidirectR2R.mulLeftIsom_apply]
      have hp : SemidirectR2R.mk (A := A) s 0 0 * p =
          SemidirectR2R.mk (A := A) (p.x + s) p.y p.z := by
        conv_lhs => rw [← SemidirectR2R.mk_x_y_z p]
        apply SemidirectR2R.ext
        · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mul]; simp; ring
        · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mul]; simp
        · simp
      rw [hp, SemidirectR2R.toVec_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp_vec]
      fin_cases i <;> simp
    rw [hfn]
    have hderiv :
        HasDerivAt
          (fun s : ℝ ↦ SemidirectR2R.toVec A p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add _
    convert hderiv using 1
    ext i; fin_cases i <;> simp [rightKillingCoords]
  · have hfn :
        (fun s ↦ SemidirectR2R.toVec A
          (SemidirectR2R.mulLeftIsom A (SemidirectR2R.mk 0 s 0) p)) =
          fun s ↦ SemidirectR2R.toVec A p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext s i
      simp only [SemidirectR2R.mulLeftIsom_apply]
      have hp : SemidirectR2R.mk (A := A) 0 s 0 * p =
          SemidirectR2R.mk (A := A) p.x (p.y + s) p.z := by
        conv_lhs => rw [← SemidirectR2R.mk_x_y_z p]
        apply SemidirectR2R.ext
        · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mul]; simp
        · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mul]; simp; ring
        · simp
      rw [hp, SemidirectR2R.toVec_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp_vec]
      fin_cases i <;> simp
    rw [hfn]
    have hderiv :
        HasDerivAt
          (fun s : ℝ ↦ SemidirectR2R.toVec A p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add _
    convert hderiv using 1
    ext i; fin_cases i <;> simp [rightKillingCoords]

/-- Frame expansion `(10)` of the right-invariant Killing field `F_3` at arbitrary `(x, y, z)`:
`F_3(x, y, z) = (\delta a_{11}(-z) + \varepsilon a_{12}(-z)) E_1 +
(\delta a_{21}(-z) + \varepsilon a_{22}(-z)) E_2 + E_3`. -/
theorem rightKillingCoords_two_eq_frame (x y z : ℝ) :
    let p : SemidirectR2R A := SemidirectR2R.mk x y z
    let a11 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 0
    let a21 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 1
    let a12 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 0
    let a22 := SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 1
    let δ := driftDelta A x y
    let ε := driftEpsilon A x y
    tangentSpaceCastModel J3 p
        ((δ * a11 + ε * a12) • mulInvariantVectorField (frameE A 0) p +
          (δ * a21 + ε * a22) • mulInvariantVectorField (frameE A 1) p +
          mulInvariantVectorField (frameE A 2) p) =
      rightKillingCoords A 2 x y z := by
  dsimp only
  set p : SemidirectR2R A := SemidirectR2R.mk x y z
  set v : E2 := WithLp.toLp 2 ![driftDelta A x y, driftEpsilon A x y]
  set w : E2 := SemidirectR2R.expOp A (-z) v
  have hv_eq : v = driftDelta A x y • EuclideanSpace.single (0 : Fin 2) 1 +
      driftEpsilon A x y • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [v]
  have hw_eq : w =
      driftDelta A x y • SemidirectR2R.expOp A (-z) (EuclideanSpace.single (0 : Fin 2) 1) +
        driftEpsilon A x y • SemidirectR2R.expOp A (-z) (EuclideanSpace.single (1 : Fin 2) 1) := by
    dsimp only [w]; rw [hv_eq, map_add, map_smul, map_smul]
  have hw0 : w 0 =
      driftDelta A x y * SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 0 +
        driftEpsilon A x y * SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 0 := by
    rw [hw_eq]; simp
  have hw1 : w 1 =
      driftDelta A x y * SemidirectR2R.expOp A (-z) (EuclideanSpace.single 0 1) 1 +
        driftEpsilon A x y * SemidirectR2R.expOp A (-z) (EuclideanSpace.single 1 1) 1 := by
    rw [hw_eq]; simp
  rw [← hw0, ← hw1, map_add, map_add, map_smul, map_smul,
    frameE_vectorField_coords, frameE_vectorField_coords, frameE_vectorField_coords]
  have hz : p.vert = z := SemidirectR2R.vert_mk x y z
  have hhoriz : w 0 • SemidirectR2R.horizCLM (EuclideanSpace.single (0 : Fin 3) 1) +
      w 1 • SemidirectR2R.horizCLM (EuclideanSpace.single (1 : Fin 3) 1) = w := by
    ext i; fin_cases i <;> simp [SemidirectR2R.horizCLM_apply]
  have h20 : SemidirectR2R.horizCLM (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
    ext i; fin_cases i <;> simp [SemidirectR2R.horizCLM_apply]
  have hs02 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
  have hs12 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
  have hs22 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
  simp only [hz, h20, SemidirectR2R.vertCLM_apply, hs02, hs12, hs22, map_zero, zero_add, add_zero]
  have hcomb :
      w 0 • SemidirectR2R.horizEmbedCLM
          (SemidirectR2R.expOp A z (SemidirectR2R.horizCLM (EuclideanSpace.single 0 1))) +
        w 1 • SemidirectR2R.horizEmbedCLM
          (SemidirectR2R.expOp A z (SemidirectR2R.horizCLM (EuclideanSpace.single 1 1))) =
      SemidirectR2R.horizEmbedCLM (SemidirectR2R.expOp A z w) := by
    calc
      w 0 • SemidirectR2R.horizEmbedCLM
            (SemidirectR2R.expOp A z (SemidirectR2R.horizCLM (EuclideanSpace.single 0 1))) +
          w 1 • SemidirectR2R.horizEmbedCLM
            (SemidirectR2R.expOp A z (SemidirectR2R.horizCLM (EuclideanSpace.single 1 1)))
        = SemidirectR2R.horizEmbedCLM (SemidirectR2R.expOp A z
            (w 0 • SemidirectR2R.horizCLM (EuclideanSpace.single 0 1) +
              w 1 • SemidirectR2R.horizCLM (EuclideanSpace.single 1 1))) := by
          simp only [map_add, map_smul]
      _ = SemidirectR2R.horizEmbedCLM (SemidirectR2R.expOp A z w) := by rw [hhoriz]
  rw [hcomb]
  rw [SemidirectR2R.expOp_apply_neg]
  ext i; fin_cases i <;> simp [rightKillingCoords, driftDelta, driftEpsilon, v]

/-- Coordinate velocity of `t ↦ verticallyInvariantParam A x y t 0` equals `phiTFrame (θ t)`
for an arc-length horizontal curve `(x'(t), y'(t)) = (\cos\theta(t), \sin\theta(t))`
(eqs. `(8)`–`(9)`). -/
theorem hasDerivAt_verticallyInvariantParam_t_zero {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (Real.cos (θ t)) t) (hy : HasDerivAt y (Real.sin (θ t)) t) :
    HasDerivAt (fun r ↦ SemidirectR2R.toVec A (verticallyInvariantParam A x y r 0))
      (WithLp.toLp 2 (phiTFrame (θ t))) t := by
  have hone : SemidirectR2R.mk (A := A) 0 0 0 = 1 := by
    apply SemidirectR2R.ext <;> simp
  have hfn : (fun r ↦ SemidirectR2R.toVec A (verticallyInvariantParam A x y r 0)) =
      fun r ↦ x r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        y r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext r i
    have h0 : verticallyInvariantParam A x y r 0 = SemidirectR2R.mk (A := A) (x r) (y r) 0 := by
      simp [verticallyInvariantParam, verticalTranslation, hone]
    rw [h0, SemidirectR2R.toVec_mk]
    fin_cases i <;> simp
  rw [hfn]
  convert (hx.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hy.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) using 1
  ext i
  fin_cases i <;> simp [phiTFrame]

/-- Along `z = 0`, the ambient Riemannian inner product `coordMetricInner A 0` evaluated on
`\Phi_t(t, 0)` and `\Phi_s(t, 0)` reproduces `firstFundFormE`, `firstFundFormF`, and
`firstFundFormG` (eq. `(12)`). -/
theorem coordMetricInner_zero_firstFundForm (x y θ : ℝ) :
    let uT : E3 := WithLp.toLp 2 (phiTFrame θ)
    let uS : E3 := WithLp.toLp 2 (phiSFrame A x y)
    coordMetricInner A 0 uT uT = firstFundFormE ∧
    coordMetricInner A 0 uT uS = firstFundFormF A x y θ ∧
    coordMetricInner A 0 uS uS = firstFundFormG A x y := by
  dsimp only
  have h0 : ∀ u w : E3, coordMetricInner A 0 u w = ∑ i : Fin 3, u i * w i := by
    intro u w
    unfold coordMetricInner
    simp [SemidirectR2R.horizCLM_apply, SemidirectR2R.vertCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      mul_comm]
  rw [h0, h0, h0]
  exact firstFundForm_from_frame A x y θ

/-- Frame coordinates of `\nabla_{\Phi_t}\Phi_t(t, 0)` in `{E_1, E_2, E_3}` (eq. `(14)`). -/
def nablaPhiTPhiTFrame (θ θ' : ℝ) : Fin 3 → ℝ :=
  ![-θ' * Real.sin θ, θ' * Real.cos θ,
    A 0 0 * Real.cos θ ^ 2 + A 1 1 * Real.sin θ ^ 2 +
      Real.cos θ * Real.sin θ * (A 0 1 + A 1 0)]

/-- Frame coordinates of `\nabla_{\Phi_t}\Phi_s(t, 0)` in `{E_1, E_2, E_3}` (eq. `(15)`). -/
def nablaPhiTPhiSFrame (x y θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * ((A 0 1 - A 1 0) / 2),
    Real.cos θ * ((A 1 0 - A 0 1) / 2),
    driftDelta A x y * (Real.cos θ * A 0 0 + Real.sin θ * ((A 0 1 + A 1 0) / 2)) +
      driftEpsilon A x y * (Real.cos θ * ((A 0 1 + A 1 0) / 2) + Real.sin θ * A 1 1)]

/-- Frame coordinates of `\nabla_{\Phi_s}\Phi_s(t, 0)` in `{E_1, E_2, E_3}` (eq. `(16)`). -/
def nablaPhiSPhiSFrame (x y : ℝ) : Fin 3 → ℝ :=
  ![-A 1 0 * driftEpsilon A x y - A 0 0 * driftDelta A x y,
    -A 0 1 * driftDelta A x y - A 1 1 * driftEpsilon A x y,
    driftDelta A x y * driftEpsilon A x y * (A 0 1 + A 1 0) +
      A 0 0 * driftDelta A x y ^ 2 + A 1 1 * driftEpsilon A x y ^ 2]

section CovariantDerivIdentities

attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne

/-- Derivation of eq. `(14)` for `\nabla_{\Phi_t}\Phi_t(t, 0)` from `LieAlgebra.metricLeviCivita`
and the Levi-Civita table `(4)`. -/
theorem lc_nablaPhiTPhiT (θ θ' : ℝ) :
    (-θ' * Real.sin θ) • frameE A 0 + (θ' * Real.cos θ) • frameE A 1 +
      LieAlgebra.metricLeviCivita
        (Real.cos θ • frameE A 0 + Real.sin θ • frameE A 1)
        (Real.cos θ • frameE A 0 + Real.sin θ • frameE A 1) =
      ∑ i : Fin 3, nablaPhiTPhiTFrame A θ θ' i • frameE A i := by
  simp only [LieAlgebra.metricLeviCivita_add_left, LieAlgebra.metricLeviCivita_add_right,
    LieAlgebra.metricLeviCivita_smul_left, LieAlgebra.metricLeviCivita_smul_right,
    lc_e0_e0, lc_e0_e1, lc_e1_e0, lc_e1_e1, Fin.sum_univ_three, nablaPhiTPhiTFrame,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  module

/-- Derivation of eq. `(15)` for `\nabla_{\Phi_t}\Phi_s(t, 0)` from `LieAlgebra.metricLeviCivita`,
using `\delta' = A_{00}\cos\theta + A_{01}\sin\theta` and
`\varepsilon' = A_{10}\cos\theta + A_{11}\sin\theta`. -/
theorem lc_nablaPhiTPhiS (x y θ : ℝ) :
    (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ) • frameE A 0 +
      (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ) • frameE A 1 +
      LieAlgebra.metricLeviCivita
        (Real.cos θ • frameE A 0 + Real.sin θ • frameE A 1)
        (driftDelta A x y • frameE A 0 + driftEpsilon A x y • frameE A 1 + frameE A 2) =
      ∑ i : Fin 3, nablaPhiTPhiSFrame A x y θ i • frameE A i := by
  simp only [LieAlgebra.metricLeviCivita_add_left, LieAlgebra.metricLeviCivita_add_right,
    LieAlgebra.metricLeviCivita_smul_left, LieAlgebra.metricLeviCivita_smul_right,
    lc_e0_e0, lc_e0_e1, lc_e0_e2, lc_e1_e0, lc_e1_e1, lc_e1_e2,
    Fin.sum_univ_three, nablaPhiTPhiSFrame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  module

/-- Derivation of eq. `(16)` for `\nabla_{\Phi_s}\Phi_s(t, 0)` from `LieAlgebra.metricLeviCivita`
and the Levi-Civita table `(4)`. -/
theorem lc_nablaPhiSPhiS (x y : ℝ) :
    LieAlgebra.metricLeviCivita
      (driftDelta A x y • frameE A 0 + driftEpsilon A x y • frameE A 1 + frameE A 2)
      (driftDelta A x y • frameE A 0 + driftEpsilon A x y • frameE A 1 + frameE A 2) =
      ∑ i : Fin 3, nablaPhiSPhiSFrame A x y i • frameE A i := by
  simp only [LieAlgebra.metricLeviCivita_add_left, LieAlgebra.metricLeviCivita_add_right,
    LieAlgebra.metricLeviCivita_smul_left, LieAlgebra.metricLeviCivita_smul_right,
    lc_e0_e0, lc_e0_e1, lc_e0_e2, lc_e1_e0, lc_e1_e1, lc_e1_e2, lc_e2_e0, lc_e2_e1, lc_e2_e2,
    Fin.sum_univ_three, nablaPhiSPhiSFrame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  module

end CovariantDerivIdentities

/-- Normal normalization factor `\sqrt{1 + (\varepsilon \cos\theta - \delta \sin\theta)^2}`
(eq. `(13)`). -/
def normalNormFactor (x y θ : ℝ) : ℝ :=
  Real.sqrt (1 + (driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2)

theorem normalNormFactor_pos (x y θ : ℝ) : 0 < normalNormFactor A x y θ := by
  unfold normalNormFactor
  positivity

/-- Frame coordinates of the unit normal field `N` at `(t, 0)` in `{E_1, E_2, E_3}`
(eq. `(13)`). -/
def unitNormalFrame (x y θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ / normalNormFactor A x y θ,
    -Real.cos θ / normalNormFactor A x y θ,
    (driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) /
      normalNormFactor A x y θ]

/-- `unitNormalFrame` has unit Euclidean length and is orthogonal to `\Phi_t(t, 0)` and
`\Phi_s(t, 0)`. -/
theorem unitNormalFrame_orthonormal (x y θ : ℝ) :
    (∑ i : Fin 3, unitNormalFrame A x y θ i ^ 2) = 1 ∧
    (∑ i : Fin 3, unitNormalFrame A x y θ i * phiTFrame θ i) = 0 ∧
    (∑ i : Fin 3, unitNormalFrame A x y θ i * phiSFrame A x y i) = 0 := by
  have hpos : 0 < 1 + (driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2 := by
    positivity
  have hsq : normalNormFactor A x y θ ^ 2 =
      1 + (driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : normalNormFactor A x y θ ≠ 0 := (normalNormFactor_pos A x y θ).ne'
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_⟩
  · simp only [unitNormalFrame, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    field_simp [hne]
    rw [hsq]
    linear_combination hcs
  · simp only [unitNormalFrame, phiTFrame, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  · simp only [unitNormalFrame, phiSFrame, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring

/-- Cross product formula `\Phi_t \times \Phi_s = |\Phi_t \times \Phi_s| N` in `{E_1, E_2, E_3}`
(eq. `(13)`). -/
theorem crossProduct_phiTFrame_phiSFrame (x y θ : ℝ) :
    crossProduct (phiTFrame θ) (phiSFrame A x y) =
      normalNormFactor A x y θ • unitNormalFrame A x y θ := by
  have hne : normalNormFactor A x y θ ≠ 0 := (normalNormFactor_pos A x y θ).ne'
  ext i
  fin_cases i <;>
  · simp [cross_apply, phiTFrame, phiSFrame, unitNormalFrame]
    field_simp [hne]

/-- Determinant orientation identity `\det(\Phi_t, \Phi_s, N) = |\Phi_t \times \Phi_s|`
(eq. `(13)`). -/
theorem det_phiTFrame_phiSFrame_unitNormalFrame (x y θ : ℝ) :
    Matrix.det ![phiTFrame θ, phiSFrame A x y, unitNormalFrame A x y θ] =
      normalNormFactor A x y θ := by
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
    crossProduct_phiTFrame_phiSFrame, dotProduct_smul, smul_eq_mul]
  have hunit : dotProduct (unitNormalFrame A x y θ) (unitNormalFrame A x y θ) = 1 := by
    have h1 := (unitNormalFrame_orthonormal A x y θ).1
    simpa [dotProduct, sq] using h1
  rw [hunit, mul_one]

/-- Second fundamental form coefficient `e = \langle N, \nabla_{\Phi_t}\Phi_t \rangle` at `(t, 0)`
(eq. `(17)`). -/
def secondFundFormE (x y θ θ' : ℝ) : ℝ :=
  ((driftDelta A x y * Real.sin θ - driftEpsilon A x y * Real.cos θ) *
      (-(A 0 0 - A 1 1) * Real.cos (2 * θ) - A 0 0 -
        (A 0 1 + A 1 0) * Real.sin (2 * θ) - A 1 1) - 2 * θ') /
    (2 * normalNormFactor A x y θ)

/-- Second fundamental form coefficient `f = \langle N, \nabla_{\Phi_t}\Phi_s \rangle` at `(t, 0)`
(eq. `(18)`). -/
def secondFundFormF (x y θ : ℝ) : ℝ :=
  ((driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) *
      (Real.cos θ * (2 * A 0 0 * driftDelta A x y + (A 0 1 + A 1 0) * driftEpsilon A x y) +
        Real.sin θ * ((A 0 1 + A 1 0) * driftDelta A x y + 2 * A 1 1 * driftEpsilon A x y)) +
      (A 0 1 - A 1 0)) /
    (2 * normalNormFactor A x y θ)

/-- Second fundamental form coefficient `g = \langle N, \nabla_{\Phi_s}\Phi_s \rangle` at `(t, 0)`
(eq. `(19)`). -/
def secondFundFormG (x y θ : ℝ) : ℝ :=
  (Real.cos θ *
      (A 0 0 * driftDelta A x y ^ 2 * driftEpsilon A x y +
        driftDelta A x y * ((A 0 1 + A 1 0) * driftEpsilon A x y ^ 2 + A 0 1) +
        A 1 1 * driftEpsilon A x y * (driftEpsilon A x y ^ 2 + 1)) -
    Real.sin θ *
      (driftDelta A x y *
          (A 0 0 * driftDelta A x y ^ 2 + A 0 0 +
            (A 0 1 + A 1 0) * driftDelta A x y * driftEpsilon A x y +
            A 1 1 * driftEpsilon A x y ^ 2) +
        A 1 0 * driftEpsilon A x y)) /
    normalNormFactor A x y θ

/-- Verification that `e, f, g` equal the frame inner products of `unitNormalFrame` with
`\nabla_{\Phi_t}\Phi_t`, `\nabla_{\Phi_t}\Phi_s`, and `\nabla_{\Phi_s}\Phi_s`
(eqs. `(17)`–`(19)`). -/
theorem secondFundForm_from_frame (x y θ θ' : ℝ) :
    (∑ i : Fin 3, unitNormalFrame A x y θ i * nablaPhiTPhiTFrame A θ θ' i) =
      secondFundFormE A x y θ θ' ∧
    (∑ i : Fin 3, unitNormalFrame A x y θ i * nablaPhiTPhiSFrame A x y θ i) =
      secondFundFormF A x y θ ∧
    (∑ i : Fin 3, unitNormalFrame A x y θ i * nablaPhiSPhiSFrame A x y i) =
      secondFundFormG A x y θ := by
  have hne : normalNormFactor A x y θ ≠ 0 := (normalNormFactor_pos A x y θ).ne'
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linear_combination hcs
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  refine ⟨?_, ?_, ?_⟩
  · simp only [unitNormalFrame, nablaPhiTPhiTFrame, secondFundFormE, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, hcos2, hsin2]
    field_simp [hne]
    simp only [hsin_sq]
    ring
  · simp only [unitNormalFrame, nablaPhiTPhiSFrame, secondFundFormF, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hne]
    simp only [hsin_sq]
    ring
  · simp only [unitNormalFrame, nablaPhiSPhiSFrame, secondFundFormG, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hne]
    ring

/-- Mean curvature `H = \frac{E g - 2 F f + e G}{2 (E G - F^2)}` of a vertically invariant
surface along `z = 0` (L283). -/
def meanCurvatureValue (x y θ θ' : ℝ) : ℝ :=
  (firstFundFormE * secondFundFormG A x y θ -
      2 * firstFundFormF A x y θ * secondFundFormF A x y θ +
      secondFundFormE A x y θ θ' * firstFundFormG A x y) /
    (2 * (firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2))

/-- Right-hand side of the constant mean curvature ODE `(21)` (lines 298–310). -/
def cmcOdeRhs (x y θ θ' : ℝ) : ℝ :=
  let δ := driftDelta A x y;
  let ε := driftEpsilon A x y;
  let tr := A 0 0 + A 1 1;
  -4 * θ' * (1 + δ ^ 2 + ε ^ 2) -
    Real.sin θ * (δ * (3 * tr * (δ ^ 2 + ε ^ 2) + 5 * A 0 0 + 3 * A 1 1) +
      (3 * A 0 1 - A 1 0) * ε) +
    Real.sin (3 * θ) * (δ * (tr * (δ ^ 2 - 3 * ε ^ 2) - A 0 0 + A 1 1) +
      (A 0 1 + A 1 0) * ε) +
    Real.cos θ * (ε * (3 * tr * δ ^ 2 + 3 * A 0 0 + 5 * A 1 1) -
      (A 0 1 - 3 * A 1 0) * δ + 3 * tr * ε ^ 3) +
    Real.cos (3 * θ) * (-ε * (3 * tr * δ ^ 2 - A 0 0 + A 1 1) +
      (A 0 1 + A 1 0) * δ + tr * ε ^ 3)

/-- Fundamental identity connecting `meanCurvatureValue` to the ODE `(21)`:
`8 ((\varepsilon \cos\theta - \delta \sin\theta)^2 + 1)^{3/2} H = \mathrm{cmcOdeRhs}`. -/
theorem eight_mul_rpow_mul_meanCurvatureValue (x y θ θ' : ℝ) :
    8 * ((driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2 + 1) ^
        ((3 : ℝ) / 2) * meanCurvatureValue A x y θ θ' =
      cmcOdeRhs A x y θ θ' := by
  set u := driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hnorm : normalNormFactor A x y θ = Real.sqrt (u ^ 2 + 1) := by
    unfold normalNormFactor u; ring_nf
  have hdet : firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2 = u ^ 2 + 1 := by
    rw [firstFundForm_det_eq]; dsimp only [u]; ring
  have hrpow : (u ^ 2 + 1) ^ ((3 : ℝ) / 2) = (u ^ 2 + 1) * Real.sqrt (u ^ 2 + 1) := by
    have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt (u ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hu1_ne : u ^ 2 + 1 ≠ 0 := hpos.ne'
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linear_combination hcs
  have hsin_cube : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    linear_combination Real.sin θ * hcs
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hsin3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  unfold meanCurvatureValue
  rw [hdet, hrpow]
  simp only [firstFundFormE, firstFundFormF, firstFundFormG,
    secondFundFormE, secondFundFormF, secondFundFormG, hnorm]
  field_simp [hsqrt_ne, hu1_ne]
  dsimp only [cmcOdeRhs]
  simp only [hcos2, hsin2, hcos3, hsin3]
  ring_nf
  simp only [hsin_cube, hsin_sq]
  ring

/-- Equivalence between constant mean curvature `H` and equation `(21)` (eq. `(sistema)`). -/
theorem meanCurvatureValue_eq_iff (H x y θ θ' : ℝ) :
    meanCurvatureValue A x y θ θ' = H ↔
      8 * ((driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2 + 1) ^
          ((3 : ℝ) / 2) * H =
        cmcOdeRhs A x y θ θ' := by
  rw [← eight_mul_rpow_mul_meanCurvatureValue A x y θ θ']
  have hpos : 0 < 8 * ((driftEpsilon A x y * Real.cos θ - driftDelta A x y * Real.sin θ) ^ 2 + 1) ^
      ((3 : ℝ) / 2) := by positivity
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hpos.ne' h.symm⟩

end FundamentalFormsAndCMC

section UnimodularSpecializations

/-- Unimodular normal-form matrix for `\mathrm{Sol}_3` with parameter `c > 0` (L327):
`A(c) = !![0, c; 1 / c, 0]`. -/
def solMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => c
    | 1, 0 => 1 / c
    | 1, 1 => 0

/-- Unimodular normal-form matrix for `\mathrm{Nil}_3` (L347): `A = !![0, 1; 0, 0]`. -/
def nilMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 0

/-- Unimodular normal-form matrix for `\widetilde{E}(2)` with metric parameter `c > 0` (L356):
`A(c) = !![0, -c; 1 / c, 0]`. -/
def e2Matrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -c
    | 1, 0 => 1 / c
    | 1, 1 => 0

@[simp] theorem trace_solMatrix (c : ℝ) : Matrix.trace (solMatrix c) = 0 := by
  simp [solMatrix, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem trace_nilMatrix : Matrix.trace nilMatrix = 0 := by
  simp [nilMatrix, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem trace_e2Matrix (c : ℝ) : Matrix.trace (e2Matrix c) = 0 := by
  simp [e2Matrix, Matrix.trace, Fin.sum_univ_two]

/-- Specialization of mean curvature to `\mathrm{Sol}_3` with parameter `c > 0`
(eq. `(solgeneral)`). -/
theorem meanCurvatureValue_solMatrix {c : ℝ} (hc : 0 < c) (x y θ θ' : ℝ) :
    meanCurvatureValue (solMatrix c) x y θ θ' =
      (((1 + c ^ 2) * Real.cos (2 * θ) + 1 - c ^ 2) *
          (c ^ 2 * y * Real.cos θ + x * Real.sin θ) -
        2 * θ' * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) /
      (4 * c ^ 2 * (1 + (x * Real.cos θ / c - c * y * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hc_ne : c ≠ 0 := hc.ne'
  set u := driftEpsilon (solMatrix c) x y * Real.cos θ - driftDelta (solMatrix c) x y * Real.sin θ
  set v := x * Real.cos θ / c - c * y * Real.sin θ
  have huv : u = v := by
    simp only [u, v, driftDelta, driftEpsilon, solMatrix, Matrix.of_apply]
    field_simp [hc_ne]
    ring
  have h_eq : (u ^ 2 + 1) ^ ((3 : ℝ) / 2) = (1 + v ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [huv, add_comm]
  have hid := eight_mul_rpow_mul_meanCurvatureValue (solMatrix c) x y θ θ'
  rw [h_eq] at hid
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hsin3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linear_combination hcs
  have hsin_cube : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    linear_combination Real.sin θ * hcs
  have hrhs : cmcOdeRhs (solMatrix c) x y θ θ' =
      (2 / c ^ 2) *
        (((1 + c ^ 2) * Real.cos (2 * θ) + 1 - c ^ 2) *
            (c ^ 2 * y * Real.cos θ + x * Real.sin θ) -
          2 * θ' * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) := by
    dsimp only [cmcOdeRhs]
    simp only [driftDelta, driftEpsilon, solMatrix, Matrix.of_apply, hcos2, hcos3, hsin3,
      hsin_cube, hsin_sq]
    field_simp [hc_ne]
    ring
  have hden_ne : 8 * (1 + v ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  rw [hrhs] at hid
  calc
    meanCurvatureValue (solMatrix c) x y θ θ'
      = (8 * (1 + v ^ 2) ^ ((3 : ℝ) / 2) * meanCurvatureValue (solMatrix c) x y θ θ') /
          (8 * (1 + v ^ 2) ^ ((3 : ℝ) / 2)) := by field_simp [hden_ne]
    _ = _ := by rw [hid]; field_simp [hc_ne, hden_ne]; ring

/-- Specialization of mean curvature to standard `\mathrm{Sol}_3` (`c = 1`, `main.tex:341–344`). -/
theorem meanCurvatureValue_solMatrix_one (x y θ θ' : ℝ) :
    meanCurvatureValue (solMatrix 1) x y θ θ' =
      (Real.cos (2 * θ) * (x * Real.sin θ + y * Real.cos θ) -
          (1 + x ^ 2 + y ^ 2) * θ') /
        (2 * (1 + (x * Real.cos θ - y * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [meanCurvatureValue_solMatrix zero_lt_one]
  have hden : (1 + (x * Real.cos θ - y * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  simp only [one_pow, one_mul, div_one]
  field_simp [hden]
  ring

/-- Specialization of mean curvature to `\mathrm{Nil}_3` (eq. `(nil)`). -/
theorem meanCurvatureValue_nilMatrix (x y θ θ' : ℝ) :
    meanCurvatureValue nilMatrix x y θ θ' =
      -(y * Real.cos θ * Real.sin θ ^ 2 + (1 + y ^ 2) * θ') /
        (2 * (1 + y ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2)) := by
  set u := driftEpsilon nilMatrix x y * Real.cos θ - driftDelta nilMatrix x y * Real.sin θ
  have hu : u ^ 2 + 1 = 1 + y ^ 2 * Real.sin θ ^ 2 := by
    simp only [u, driftDelta, driftEpsilon, nilMatrix, Matrix.of_apply]; ring
  have hid := eight_mul_rpow_mul_meanCurvatureValue nilMatrix x y θ θ'
  rw [hu] at hid
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hsin3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hrhs : cmcOdeRhs nilMatrix x y θ θ' =
      -4 * (y * Real.cos θ * Real.sin θ ^ 2 + (1 + y ^ 2) * θ') := by
    dsimp only [cmcOdeRhs]
    simp only [driftDelta, driftEpsilon, nilMatrix, Matrix.of_apply, hcos3, hsin3]
    linear_combination 4 * y * Real.cos θ * hcs
  have hden_ne : 8 * (1 + y ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  rw [hrhs] at hid
  calc
    meanCurvatureValue nilMatrix x y θ θ'
      = (8 * (1 + y ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
          meanCurvatureValue nilMatrix x y θ θ') /
          (8 * (1 + y ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2)) := by field_simp [hden_ne]
    _ = _ := by rw [hid]; field_simp [hden_ne]; ring

/-- Specialization of mean curvature to `\widetilde{E}(2)` with metric parameter `c > 0`
(eq. `(26)`). -/
theorem meanCurvatureValue_e2Matrix {c : ℝ} (hc : 0 < c) (x y θ θ' : ℝ) :
    meanCurvatureValue (e2Matrix c) x y θ θ' =
      (((c ^ 2 - 1) * Real.cos (2 * θ) - c ^ 2 - 1) *
          (c ^ 2 * y * Real.cos θ - x * Real.sin θ) -
        2 * θ' * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) /
      (4 * ((x * Real.cos θ + c ^ 2 * y * Real.sin θ) ^ 2 + c ^ 2) *
        Real.sqrt (1 + (x * Real.cos θ / c + c * y * Real.sin θ) ^ 2)) := by
  have hc_ne : c ≠ 0 := hc.ne'
  set u := driftEpsilon (e2Matrix c) x y * Real.cos θ - driftDelta (e2Matrix c) x y * Real.sin θ
  set v := x * Real.cos θ / c + c * y * Real.sin θ
  have huv : u = v := by
    simp only [u, v, driftDelta, driftEpsilon, e2Matrix, Matrix.of_apply]
    field_simp [hc_ne]
    ring
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have hrpow : (u ^ 2 + 1) ^ ((3 : ℝ) / 2) = (1 + v ^ 2) * Real.sqrt (1 + v ^ 2) := by
    rw [huv, add_comm]
    have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hid := eight_mul_rpow_mul_meanCurvatureValue (e2Matrix c) x y θ θ'
  rw [hrpow] at hid
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hsin3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linear_combination hcs
  have hsin_cube : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    linear_combination Real.sin θ * hcs
  have hrhs : cmcOdeRhs (e2Matrix c) x y θ θ' =
      (2 / c ^ 2) *
        (((c ^ 2 - 1) * Real.cos (2 * θ) - c ^ 2 - 1) *
            (c ^ 2 * y * Real.cos θ - x * Real.sin θ) -
          2 * θ' * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) := by
    dsimp only [cmcOdeRhs]
    simp only [driftDelta, driftEpsilon, e2Matrix, Matrix.of_apply, hcos2, hcos3, hsin3,
      hsin_cube, hsin_sq]
    field_simp [hc_ne]
    ring
  have hden_ne : 8 * ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) ≠ 0 := by positivity
  have hden2_ne : 4 * ((x * Real.cos θ + c ^ 2 * y * Real.sin θ) ^ 2 + c ^ 2) *
      Real.sqrt (1 + v ^ 2) ≠ 0 := by positivity
  rw [hrhs] at hid
  have hv_sq : 1 + v ^ 2 = ((x * Real.cos θ + c ^ 2 * y * Real.sin θ) ^ 2 + c ^ 2) / c ^ 2 := by
    unfold v; field_simp [hc_ne]; ring
  calc
    meanCurvatureValue (e2Matrix c) x y θ θ'
      = (8 * ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) *
          meanCurvatureValue (e2Matrix c) x y θ θ') /
          (8 * ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2))) := by field_simp [hden_ne]
    _ = ((2 / c ^ 2) *
          (((c ^ 2 - 1) * Real.cos (2 * θ) - c ^ 2 - 1) *
              (c ^ 2 * y * Real.cos θ - x * Real.sin θ) -
            2 * θ' * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2))) /
          (8 * ((((x * Real.cos θ + c ^ 2 * y * Real.sin θ) ^ 2 + c ^ 2) / c ^ 2) *
            Real.sqrt (1 + v ^ 2))) := by
        rw [hid, hv_sq]
    _ = _ := by
        field_simp [hc_ne, hden2_ne]
        ring

/-- Specialization of mean curvature to standard flat `\widetilde{E}(2)` (`c = 1`, eq. `(25)`). -/
theorem meanCurvatureValue_e2Matrix_one (x y θ θ' : ℝ) :
    meanCurvatureValue (e2Matrix 1) x y θ θ' =
      (x * Real.sin θ - y * Real.cos θ - (1 + x ^ 2 + y ^ 2) * θ') /
        (2 * (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [meanCurvatureValue_e2Matrix zero_lt_one]
  have hpos : 0 < 1 + (x * Real.cos θ + y * Real.sin θ) ^ 2 := by positivity
  have hrpow : (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) *
        Real.sqrt (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) := by
    have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsqrt_ne : Real.sqrt (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ≠ 0 := by positivity
  have hquad_ne : 1 + (x * Real.cos θ + y * Real.sin θ) ^ 2 ≠ 0 := hpos.ne'
  simp only [one_pow, one_mul, div_one, sub_self, zero_mul, zero_sub]
  field_simp [hsqrt_ne, hquad_ne]
  ring

/-- Specialization of mean curvature to Euclidean space `\mathbb{R}^3 = \mathbb{R}^2 \rtimes_0
\mathbb{R}` (`A = 0`, `main.tex:325`): `H = -\theta' / 2`, so the only vertically invariant
minimal surfaces (`H = 0`) are vertical planes (`\theta' = 0`). -/
theorem meanCurvatureValue_zero (x y θ θ' : ℝ) :
    meanCurvatureValue 0 x y θ θ' = -θ' / 2 := by
  simp only [meanCurvatureValue, firstFundFormE, firstFundFormF, firstFundFormG,
    secondFundFormE, secondFundFormF, secondFundFormG, normalNormFactor, driftDelta, driftEpsilon,
    Matrix.zero_apply]
  norm_num
  ring

end UnimodularSpecializations

section EvaluationAPI

@[simp] theorem verticalTranslation_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (p : SemidirectR2R A) :
    verticalTranslation A s p = SemidirectR2R.mk (A := A) 0 0 s * p := by
  unfold verticalTranslation; rfl

@[simp] theorem verticallyInvariantParam_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ → ℝ)
    (t s : ℝ) :
    verticallyInvariantParam A x y t s =
      verticalTranslation A s (SemidirectR2R.mk (A := A) (x t) (y t) 0) := by
  unfold verticallyInvariantParam; rfl

theorem mem_verticallyInvariantSurface_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ → ℝ)
    (p : SemidirectR2R A) :
    p ∈ verticallyInvariantSurface A x y ↔ ∃ t s, verticallyInvariantParam A x y t s = p := by
  simp [verticallyInvariantSurface]

@[simp] theorem firstFundFormE_eq : firstFundFormE = 1 := by
  unfold firstFundFormE; rfl

theorem firstFundFormF_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y θ : ℝ) :
    firstFundFormF A x y θ = driftDelta A x y * Real.cos θ + driftEpsilon A x y * Real.sin θ := by
  unfold firstFundFormF; rfl

theorem firstFundFormG_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    firstFundFormG A x y = 1 + driftDelta A x y ^ 2 + driftEpsilon A x y ^ 2 := by
  unfold firstFundFormG; rfl

theorem meanCurvatureValue_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y θ θ' : ℝ) :
    meanCurvatureValue A x y θ θ' =
      (firstFundFormE * secondFundFormG A x y θ -
          2 * firstFundFormF A x y θ * secondFundFormF A x y θ +
          secondFundFormE A x y θ θ' * firstFundFormG A x y) /
        (2 * (firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2)) := by
  unfold meanCurvatureValue; rfl

@[simp] theorem solMatrix_zero_zero (c : ℝ) : solMatrix c 0 0 = 0 := by simp [solMatrix]
@[simp] theorem solMatrix_zero_one (c : ℝ) : solMatrix c 0 1 = c := by simp [solMatrix]
@[simp] theorem solMatrix_one_zero (c : ℝ) : solMatrix c 1 0 = 1 / c := by simp [solMatrix]
@[simp] theorem solMatrix_one_one (c : ℝ) : solMatrix c 1 1 = 0 := by simp [solMatrix]

@[simp] theorem nilMatrix_zero_zero : nilMatrix 0 0 = 0 := by simp [nilMatrix]
@[simp] theorem nilMatrix_zero_one : nilMatrix 0 1 = 1 := by simp [nilMatrix]
@[simp] theorem nilMatrix_one_zero : nilMatrix 1 0 = 0 := by simp [nilMatrix]
@[simp] theorem nilMatrix_one_one : nilMatrix 1 1 = 0 := by simp [nilMatrix]

@[simp] theorem e2Matrix_zero_zero (c : ℝ) : e2Matrix c 0 0 = 0 := by simp [e2Matrix]
@[simp] theorem e2Matrix_zero_one (c : ℝ) : e2Matrix c 0 1 = -c := by simp [e2Matrix]
@[simp] theorem e2Matrix_one_zero (c : ℝ) : e2Matrix c 1 0 = 1 / c := by simp [e2Matrix]
@[simp] theorem e2Matrix_one_one (c : ℝ) : e2Matrix c 1 1 = 0 := by simp [e2Matrix]

/-- A curve `(x, y, θ)` solves the vertically invariant constant mean curvature `H` ODE system
`(sistema)` in `ℝ² ⋊_A ℝ` on `s : Set ℝ` if `x'(t) = cos θ(t)`, `y'(t) = sin θ(t)`, and
`meanCurvatureValue A (x t) (y t) (θ t) θ' = H` at every `t ∈ s`. -/
def IsVerticallyInvariantCmc (A : Matrix (Fin 2) (Fin 2) ℝ) (H : ℝ)
    (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
    ∃ θ', HasDerivAt θ θ' t ∧ meanCurvatureValue A (x t) (y t) (θ t) θ' = H

theorem isVerticallyInvariantCmc_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (H : ℝ)
    (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsVerticallyInvariantCmc A H x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        ∃ θ', HasDerivAt θ θ' t ∧ meanCurvatureValue A (x t) (y t) (θ t) θ' = H :=
  Iff.rfl

/-- In Euclidean space `\mathbb{R}^3 = \mathbb{R}^2 \rtimes_0 \mathbb{R}` (`A = 0`, `main.tex:325`),
vertically invariant minimal surfaces (`H = 0`) have `\theta'(t) = 0`, i.e., vertical planes. -/
theorem isVerticallyInvariantCmc_zero_iff (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsVerticallyInvariantCmc 0 0 x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        HasDerivAt θ 0 t := by
  rw [isVerticallyInvariantCmc_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨θ', hθ', hH⟩
    rw [meanCurvatureValue_zero] at hH
    have h0 : θ' = 0 := by linarith
    rwa [h0] at hθ'
  · intro h0
    refine ⟨0, h0, ?_⟩
    rw [meanCurvatureValue_zero]
    norm_num

/-- Extrinsic Gaussian curvature `K = \frac{e g - f^2}{E G - F^2}` of a vertically invariant
surface along `z = 0` (Section 7, L742). -/
def gaussianCurvatureValue (A : Matrix (Fin 2) (Fin 2) ℝ) (x y θ θ' : ℝ) : ℝ :=
  (secondFundFormE A x y θ θ' * secondFundFormG A x y θ - secondFundFormF A x y θ ^ 2) /
    (firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2)

theorem gaussianCurvatureValue_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y θ θ' : ℝ) :
    gaussianCurvatureValue A x y θ θ' =
      (secondFundFormE A x y θ θ' * secondFundFormG A x y θ - secondFundFormF A x y θ ^ 2) /
        (firstFundFormE * firstFundFormG A x y - firstFundFormF A x y θ ^ 2) := by
  unfold gaussianCurvatureValue; rfl

/-- Specialization of `gaussianCurvatureValue` to standard flat `\widetilde{E}(2)` (`c = 1`):
`K = -\frac{1 + (y \cos\theta - x \sin\theta)\theta'}{(1 + (x \cos\theta + y \sin\theta)^2)^2}`. -/
theorem gaussianCurvatureValue_e2Matrix_one (x y θ θ' : ℝ) :
    gaussianCurvatureValue (e2Matrix 1) x y θ θ' =
      -(1 + (y * Real.cos θ - x * Real.sin θ) * θ') /
        (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ^ 2 := by
  set u := x * Real.cos θ + y * Real.sin θ
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hnorm : normalNormFactor (e2Matrix 1) x y θ = Real.sqrt (1 + u ^ 2) := by
    unfold normalNormFactor u
    simp only [driftDelta, driftEpsilon, e2Matrix_zero_zero, e2Matrix_zero_one, e2Matrix_one_zero,
      e2Matrix_one_one]
    ring_nf
  have hdet : firstFundFormE * firstFundFormG (e2Matrix 1) x y -
      firstFundFormF (e2Matrix 1) x y θ ^ 2 = 1 + u ^ 2 := by
    rw [firstFundForm_det_eq]
    dsimp only [u]
    simp only [driftDelta, driftEpsilon, e2Matrix_zero_zero, e2Matrix_zero_one, e2Matrix_one_zero,
      e2Matrix_one_one]
    ring
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hu_ne : 1 + u ^ 2 ≠ 0 := hpos.ne'
  unfold gaussianCurvatureValue
  rw [hdet]
  simp only [secondFundFormE, secondFundFormF, secondFundFormG, hnorm, driftDelta, driftEpsilon,
    e2Matrix_zero_zero, e2Matrix_zero_one, e2Matrix_one_zero, e2Matrix_one_one]
  field_simp [hsqrt_ne, hu_ne]
  rw [hsq]
  ring

/-- Equivalence between `gaussianCurvatureValue (e2Matrix 1) x y θ θ' = 0` and eq.
`(sistemagauss2)`: `(y \cos\theta - x \sin\theta) \theta' = -1`. -/
theorem gaussianCurvatureValue_e2Matrix_one_eq_zero_iff (x y θ θ' : ℝ) :
    gaussianCurvatureValue (e2Matrix 1) x y θ θ' = 0 ↔
      (y * Real.cos θ - x * Real.sin θ) * θ' = -1 := by
  rw [gaussianCurvatureValue_e2Matrix_one]
  have hpos : 0 < (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ^ 2 := by positivity
  rw [div_eq_zero_iff]
  simp only [hpos.ne', or_false, neg_eq_zero]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Counterexample witnessing the missing inner exponent `2` in the denominator of eq.
`(sistemagauss)` (`main.tex:749`): at `(x, y, \theta, \theta') = (2, 0, 0, 0)`,
`gaussianCurvatureValue (e2Matrix 1) 2 0 0 0 = -1 / 25`, whereas the printed denominator
`(1 + (x\cos\theta + y\sin\theta))^2` evaluates to `-1 / 9`. -/
theorem gaussianCurvatureValue_e2Matrix_one_printed_ne :
    gaussianCurvatureValue (e2Matrix 1) 2 0 0 0 = -1 / 25 ∧
      -(1 + (0 * Real.cos 0 - 2 * Real.sin 0) * 0) /
          (1 + (2 * Real.cos 0 + 0 * Real.sin 0)) ^ 2 = -1 / 9 ∧
      gaussianCurvatureValue (e2Matrix 1) 2 0 0 0 ≠
        -(1 + (0 * Real.cos 0 - 2 * Real.sin 0) * 0) /
          (1 + (2 * Real.cos 0 + 0 * Real.sin 0)) ^ 2 := by
  rw [gaussianCurvatureValue_e2Matrix_one]
  simp only [Real.cos_zero, Real.sin_zero]
  norm_num

end EvaluationAPI

end Papers.arxiv_2307_14716
