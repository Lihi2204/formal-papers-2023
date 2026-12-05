module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jen-Chih Yao, "The
   Quasi-Newton Method for the Composite Multiobjective Optimization Problems",
   arXiv:2309.04966 (v1), https://arxiv.org/abs/2309.04966v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Preliminaries for Composite Multiobjective Quasi-Newton Methods

This module formalizes the foundational analytical, convex, and multiobjective optimization
concepts for composite multiobjective optimization problems on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin n)`:

1. **Composite multiobjective problem**: component objectives `cmopComp g h i x = g i x + h i x`
   and vector objective `cmopObj g h x`, preservation of strong convexity, strict convexity,
   convexity, and continuity, and strong monotonicity of the gradient of a strongly convex
   function.
2. **Euclidean Hessian matrix and second-order strong convexity**: coordinate Hessian matrix
   `hessianMatrix g x`, Riesz and Fréchet derivative representations, symmetry and continuity for
   `C²` functions, the exact second-order characterization of `η`-strong convexity on `ℝⁿ`, and
   positive definiteness of the Hessian under strong convexity.
3. **Right directional derivatives**: `HasDirectionalDerivAt` and `directionalDeriv`, inner-product
   gradient formula at differentiable points, universal existence and difference-quotient bounds for
   convex functions, strict secant inequality under strict convexity, and the composite sum formula.
4. **Pareto optimality, weak Pareto optimality, and Pareto stationarity**: `IsParetoOptimum`,
   `paretoFrontier`, `IsWeaklyParetoOptimum`, `IsParetoStationary`, separation between weak and
   full Pareto optimality, equivalence with smooth KKT criticality, necessity of Pareto
   stationarity for weak Pareto optima, and sufficiency under convexity and strict convexity.
5. **Convex subdifferentials and subdifferential stationarity**: `convexSubdiff` on
   `EuclideanSpace ℝ (Fin n)`, convexity, closedness, nonemptiness, directional-derivative support
   inequality, singleton gradient reduction, translation invariance, Moreau–Rockafellar binary and
   finite weighted-sum subdifferential calculus, and Pareto stationarity from zero lying in the
   convex hull of the union of component subdifferentials.

## Main declarations

- `Papers.arxiv_2309_04966.cmopComp`, `Papers.arxiv_2309_04966.cmopObj`,
  `Papers.arxiv_2309_04966.strongConvexOn_cmopComp`,
  `Papers.arxiv_2309_04966.strictConvexOn_cmopComp`,
  `Papers.arxiv_2309_04966.inner_gradient_sub_ge_of_strongConvexOn`.
- `Papers.arxiv_2309_04966.hessianMatrix`,
  `Papers.arxiv_2309_04966.toLp_hessianMatrix_mulVec`,
  `Papers.arxiv_2309_04966.dotProduct_hessianMatrix_mulVec`,
  `Papers.arxiv_2309_04966.isSymm_hessianMatrix`,
  `Papers.arxiv_2309_04966.continuous_hessianMatrix`,
  `Papers.arxiv_2309_04966.strongConvexOn_univ_iff_hessianMatrix_ge`,
  `Papers.arxiv_2309_04966.posDef_hessianMatrix_of_strongConvexOn`.
- `Papers.arxiv_2309_04966.HasDirectionalDerivAt`,
  `Papers.arxiv_2309_04966.directionalDeriv`,
  `Papers.arxiv_2309_04966.directionalDeriv_of_differentiableAt`,
  `Papers.arxiv_2309_04966.hasDirectionalDerivAt_of_convexOn`,
  `Papers.arxiv_2309_04966.directionalDeriv_le_div_of_convexOn`,
  `Papers.arxiv_2309_04966.div_le_sub_of_convexOn`,
  `Papers.arxiv_2309_04966.directionalDeriv_cmopComp`.
- `Papers.arxiv_2309_04966.IsParetoOptimum`,
  `Papers.arxiv_2309_04966.paretoFrontier`,
  `Papers.arxiv_2309_04966.IsWeaklyParetoOptimum`,
  `Papers.arxiv_2309_04966.IsParetoStationary`,
  `Papers.arxiv_2309_04966.isParetoStationary_iff_isParetoCritical`,
  `Papers.arxiv_2309_04966.IsWeaklyParetoOptimum.isParetoStationary_of_hasDirectionalDerivAt`,
  `Papers.arxiv_2309_04966.IsWeaklyParetoOptimum.isParetoStationary_cmop`,
  `Papers.arxiv_2309_04966.IsParetoStationary.isWeaklyParetoOptimum_of_convex`,
  `Papers.arxiv_2309_04966.IsParetoStationary.isParetoOptimum_of_strictConvex`.
- `Papers.arxiv_2309_04966.convexSubdiff`,
  `Papers.arxiv_2309_04966.mem_convexSubdiff_add_iff_of_convexOn`,
  `Papers.arxiv_2309_04966.mem_convexSubdiff_finset_sum_smul_of_convexOn`,
  `Papers.arxiv_2309_04966.isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff`,
  `Papers.arxiv_2309_04966.isParetoStationary_cmop_of_zero_mem_convexHull_iUnion_subdiff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04966v1`):

- Section 1, Equations (1)–(2) (`(CMOP)`): `cmopComp`, `cmopObj`, `strongConvexOn_cmopComp`,
  `strictConvexOn_cmopComp`, `convexOn_cmopComp`, `continuous_cmopComp`,
  `inner_gradient_sub_ge_of_strongConvexOn`.
- Section 2, strong convexity and Hessian characterization: `hessianMatrix`,
  `toLp_hessianMatrix_mulVec`, `dotProduct_hessianMatrix_mulVec`, `isSymm_hessianMatrix`,
  `continuous_hessianMatrix`, `strongConvexOn_univ_iff_hessianMatrix_ge`,
  `exists_pos_strongConvexOn_univ_iff_hessianMatrix_ge`, `posDef_hessianMatrix_of_strongConvexOn`.
- Section 2, directional derivatives: `HasDirectionalDerivAt`, `directionalDeriv`,
  `hasDirectionalDerivAt_iff_tendsto`, `HasDirectionalDerivAt.directionalDeriv_eq`,
  `hasDirectionalDerivAt_of_differentiableAt`, `directionalDeriv_of_differentiableAt`,
  `hasDirectionalDerivAt_of_convexOn`, `directionalDeriv_le_div_of_convexOn`,
  `div_le_sub_of_convexOn`, `hasDirectionalDerivAt_cmopComp`, `directionalDeriv_cmopComp`.
- Section 2, Definition 2.1 and following remark: `IsParetoOptimum`, `paretoFrontier`,
  `IsWeaklyParetoOptimum`, `IsParetoOptimum.isWeaklyParetoOptimum`,
  `exists_isWeaklyParetoOptimum_not_isParetoOptimum`.
- Section 2, Definition 2.2 and smooth reduction: `IsParetoStationary`,
  `isParetoStationary_iff_isParetoCritical`.
- Section 2, Lemma 2.1(1)–(3): `IsWeaklyParetoOptimum.isParetoStationary_of_hasDirectionalDerivAt`,
  `IsWeaklyParetoOptimum.isParetoStationary_of_convex`,
  `IsWeaklyParetoOptimum.isParetoStationary_cmop`,
  `IsParetoStationary.isWeaklyParetoOptimum_of_convex`,
  `IsParetoStationary.isParetoOptimum_of_strictConvex`.
- Section 3, Lemma 3.1 and convex subdifferential calculus: `convexSubdiff`,
  `convex_convexSubdiff`, `nonempty_convexSubdiff_of_convexOn`,
  `inner_le_directionalDeriv_of_mem_convexSubdiff`, `zero_mem_convexSubdiff_iff_isMinOn`,
  `convexSubdiff_eq_singleton_gradient_of_convexOn`, `mem_convexSubdiff_add_iff_of_convexOn`,
  `mem_convexSubdiff_finset_sum_smul_of_convexOn`,
  `isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff`,
  `isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff_of_convex`,
  `isParetoStationary_cmop_of_zero_mem_convexHull_iUnion_subdiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04966

open Filter Set Matrix
open scoped Topology InnerProductSpace

/-! ### Composite Multiobjective Problem and Strong Convexity -/

section CMOP

/-- Component objective `x ↦ g i x + h i x` of a composite multiobjective optimization problem. -/
def cmopComp {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g i x + h i x

/-- Function-level unfolding of `cmopComp`. -/
theorem cmopComp_def {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin m) :
    cmopComp g h i = fun x ↦ g i x + h i x := rfl

/-- Pointwise evaluation of `cmopComp`. -/
@[simp, grind =]
theorem cmopComp_apply {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    cmopComp g h i x = g i x + h i x := rfl

/-- Vector-valued objective `x ↦ (i ↦ cmopComp g h i x)` of a composite multiobjective optimization
problem. -/
def cmopObj {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun i ↦ cmopComp g h i x

/-- Definitional unfolding of `cmopObj`. -/
theorem cmopObj_def {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cmopObj g h x = fun i ↦ cmopComp g h i x := rfl

/-- Coordinate projection of `cmopObj` in terms of `cmopComp`. -/
theorem cmopObj_eq_cmopComp {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    cmopObj g h x i = cmopComp g h i x := rfl

/-- Coordinatewise evaluation of `cmopObj`. -/
@[simp, grind =]
theorem cmopObj_apply {m n : ℕ} (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    cmopObj g h x i = g i x + h i x := rfl

private lemma continuous_of_strongConvexOn {n : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ η f) :
    Continuous f := by
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ f x - η / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hf
  have hcont_sub : Continuous (fun x ↦ f x - η / 2 * ‖x‖ ^ 2) :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hcont_quad : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ η / 2 * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have heq : f = fun x ↦ (f x - η / 2 * ‖x‖ ^ 2) + η / 2 * ‖x‖ ^ 2 := by
    ext x; ring
  rw [heq]
  exact hcont_sub.add hcont_quad

/-- If `g i` is `η`-strongly convex and `h i` is convex on `ℝⁿ`, then `cmopComp g h i` is
`η`-strongly convex on `ℝⁿ`. -/
theorem strongConvexOn_cmopComp {m n : ℕ} {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin m} {η : ℝ} (hg : StrongConvexOn Set.univ η (g i))
    (hh : ConvexOn ℝ Set.univ (h i)) :
    StrongConvexOn Set.univ η (cmopComp g h i) := by
  rw [cmopComp_def, ← Pi.add_def]
  simpa only [StrongConvexOn, add_zero] using UniformConvexOn.add hg hh.uniformConvexOn_zero

/-- If `0 < η`, `g i` is `η`-strongly convex, and `h i` is convex on `ℝⁿ`, then `cmopComp g h i`
is strictly convex on `ℝⁿ`. -/
theorem strictConvexOn_cmopComp {m n : ℕ} {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin m} {η : ℝ} (hη : 0 < η) (hg : StrongConvexOn Set.univ η (g i))
    (hh : ConvexOn ℝ Set.univ (h i)) :
    StrictConvexOn ℝ Set.univ (cmopComp g h i) :=
  (strongConvexOn_cmopComp hg hh).strictConvexOn hη

/-- If `0 ≤ η`, `g i` is `η`-strongly convex, and `h i` is convex on `ℝⁿ`, then `cmopComp g h i`
is convex on `ℝⁿ`. -/
theorem convexOn_cmopComp {m n : ℕ} {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin m} {η : ℝ} (hη : 0 ≤ η) (hg : StrongConvexOn Set.univ η (g i))
    (hh : ConvexOn ℝ Set.univ (h i)) :
    ConvexOn ℝ Set.univ (cmopComp g h i) :=
  strongConvexOn_zero.mp ((strongConvexOn_cmopComp hg hh).mono hη)

/-- If `g i` is `η`-strongly convex and `h i` is convex on `ℝⁿ`, then `cmopComp g h i` is
continuous on `ℝⁿ`. -/
theorem continuous_cmopComp {m n : ℕ} {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin m} {η : ℝ} (hg : StrongConvexOn Set.univ η (g i))
    (hh : ConvexOn ℝ Set.univ (h i)) :
    Continuous (cmopComp g h i) :=
  continuous_of_strongConvexOn (strongConvexOn_cmopComp hg hh)

/-- Strong monotonicity of the gradient of an `η`-strongly convex function at two points of
differentiability: `η * ‖y - x‖ ^ 2 ≤ ⟪gradient g y - gradient g x, y - x⟫_ℝ`. -/
theorem inner_gradient_sub_ge_of_strongConvexOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hg : StrongConvexOn Set.univ η g)
    (hx : DifferentiableAt ℝ g x) (hy : DifferentiableAt ℝ g y) :
    η * ‖y - x‖ ^ 2 ≤ ⟪gradient g y - gradient g x, y - x⟫_ℝ := by
  have hxy := hg.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    hx.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hyx := hg.add_add_le_of_hasFDerivWithinAt (mem_univ y) (mem_univ x)
    hy.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at hxy hyx
  rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_right] at hyx
  rw [inner_sub_left]
  linarith

end CMOP

/-! ### Euclidean Hessian Matrix and Second-Order Strong Convexity -/

section Hessian

/-- The Euclidean Hessian matrix of `g : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, whose `(p, q)`
entry is `(fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)).ofLp p`. -/
noncomputable def hessianMatrix {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ (fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)).ofLp p

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix g x =
      Matrix.of fun p q ↦ (fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)).ofLp p := rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p q : Fin n) :
    hessianMatrix g x p q = (fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)).ofLp p := rfl

private lemma euclidean_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ q : Fin n, v.ofLp q • EuclideanSpace.single q (1 : ℝ)) = v := by
  ext p
  simp [Pi.single_apply]

/-- Matrix-vector multiplication by `hessianMatrix g x` represents `fderiv ℝ (gradient g) x`. -/
theorem toLp_hessianMatrix_mulVec {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (hessianMatrix g x *ᵥ v.ofLp) = fderiv ℝ (gradient g) x v := by
  ext p
  change (hessianMatrix g x *ᵥ v.ofLp) p = (fderiv ℝ (gradient g) x v).ofLp p
  conv_rhs => rw [← euclidean_sum_single v]
  rw [map_sum, mulVec, dotProduct]
  simp only [hessianMatrix_apply, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Quadratic/bilinear form identity relating `hessianMatrix g x` to the inner product with
`fderiv ℝ (gradient g) x v`. -/
theorem dotProduct_hessianMatrix_mulVec {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (hessianMatrix g x *ᵥ v.ofLp) = ⟪u, fderiv ℝ (gradient g) x v⟫_ℝ := by
  rw [← toLp_hessianMatrix_mulVec g x v, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- For a twice continuously differentiable function `g`, `hessianMatrix g x` is symmetric. -/
theorem isSymm_hessianMatrix {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix g x).IsSymm := by
  ext p q
  rw [transpose_apply]
  have hd_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    Eventually.of_forall fun y ↦ (hg.differentiable (by norm_num)).differentiableAt
  have hH : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) x) x :=
    ((hg.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hd_near hH
    (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
  rw [ContinuousLinearMap.coe_coe] at hsymm
  have hp : ⟪fderiv ℝ (gradient g) x (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ =
      hessianMatrix g x q p := by
    rw [EuclideanSpace.inner_single_right]
    simp [hessianMatrix_apply]
  have hq : ⟪EuclideanSpace.single p 1, fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)⟫_ℝ =
      hessianMatrix g x p q := by
    rw [EuclideanSpace.inner_single_left]
    simp [hessianMatrix_apply]
  linarith

/-- For a twice continuously differentiable function `g`, `x ↦ hessianMatrix g x` is continuous. -/
theorem continuous_hessianMatrix {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    Continuous (hessianMatrix g) := by
  refine continuous_matrix fun p q ↦ ?_
  have hcont_H : Continuous (fderiv ℝ (gradient g)) :=
    (hg.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hcont_vec : Continuous (fun x ↦ fderiv ℝ (gradient g) x (EuclideanSpace.single q 1)) :=
    hcont_H.clm_apply continuous_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp hcont_vec

/-- Second-order characterization of `η`-strong convexity on `ℝⁿ` for `C²` functions: `g` is
`η`-strongly convex on `Set.univ` if and only if `η * ‖z‖ ^ 2 ≤ zᵀ ∇²g(x) z` for all `x, z`. -/
theorem strongConvexOn_univ_iff_hessianMatrix_ge {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ} (hg : ContDiff ℝ 2 g) :
    StrongConvexOn Set.univ η g ↔
      ∀ x z : EuclideanSpace ℝ (Fin n), η * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (hessianMatrix g x *ᵥ z.ofLp) := by
  rw [strongConvexOn_iff_convex]
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x - η / 2 * ‖x‖ ^ 2
  have hg_diff : ∀ x, DifferentiableAt ℝ g x :=
    fun x ↦ (hg.differentiable (by norm_num)).differentiableAt
  have hq_grad : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ η / 2 * ‖y‖ ^ 2) (η • x) x := by
    intro x
    simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add η 0 x
  have hG_diff : ∀ x, DifferentiableAt ℝ G x :=
    fun x ↦ (hg_diff x).sub (hq_grad x).differentiableAt
  have hG_grad : gradient G = fun x ↦ gradient g x - η • x := by
    ext1 x
    change gradient (g - fun y ↦ η / 2 * ‖y‖ ^ 2) x = _
    rw [TauCeti.gradient_sub (hg_diff x) (hq_grad x).differentiableAt, (hq_grad x).gradient]
  let H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x ↦ fderiv ℝ (gradient g) x - η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hH_deriv : ∀ x, HasFDerivAt (gradient G) (H x) x := fun x ↦ by
    rw [hG_grad]
    have hg_H : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) x) x :=
      ((hg.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hid_H : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ η • y)
        (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    exact hg_H.sub hid_H
  have hquad : ∀ x z : EuclideanSpace ℝ (Fin n),
      ⟪H x z, z⟫_ℝ = z.ofLp ⬝ᵥ (hessianMatrix g x *ᵥ z.ofLp) - η * ‖z‖ ^ 2 := fun x z ↦ by
    simp only [H, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm z (fderiv ℝ (gradient g) x z), ← dotProduct_hessianMatrix_mulVec]
  constructor
  · intro hconv x z
    have hpos := (hconv.isPositive_of_hasFDerivAt_gradient univ_mem
      (Eventually.of_forall hG_diff) (hH_deriv x)).2 z
    rw [ContinuousLinearMap.coe_coe, hquad x z, RCLike.re_to_real] at hpos
    linarith
  · intro hge
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ hG_diff x) (fun x _ ↦ hH_deriv x) fun x _ z ↦ ?_
    rw [hquad x z]
    linarith [hge x z]

/-- Existential form of the second-order strong convexity characterization for `C²` functions. -/
theorem exists_pos_strongConvexOn_univ_iff_hessianMatrix_ge {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    (∃ η > 0, StrongConvexOn Set.univ η g) ↔
      ∃ η > 0, ∀ x z : EuclideanSpace ℝ (Fin n),
        η * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (hessianMatrix g x *ᵥ z.ofLp) :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ strongConvexOn_univ_iff_hessianMatrix_ge hg

/-- If `g` is `C²` and `η`-strongly convex on `ℝⁿ` with `0 < η`, then `hessianMatrix g x` is
positive definite at every `x`. -/
theorem posDef_hessianMatrix_of_strongConvexOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ} (hg : ContDiff ℝ 2 g) (hη : 0 < η) (hconv : StrongConvexOn Set.univ η g)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix g x).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hg x)) fun v hv ↦ ?_
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hz_ne : z ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hge := (strongConvexOn_univ_iff_hessianMatrix_ge hg).mp hconv x z
  have hpos : 0 < η * ‖z‖ ^ 2 := by positivity
  simpa [z] using hpos.trans_le hge

end Hessian

/-! ### Right Directional Derivatives -/

section DirectionalDerivative

/-- `f` has right directional derivative `L` at `x` in direction `d` if `α ↦ f (x + α • d)` has
right derivative `L` within `Set.Ioi 0` at `0`. -/
def HasDirectionalDerivAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasDerivWithinAt (fun α : ℝ ↦ f (x + α • d)) L (Set.Ioi 0) 0

/-- Definitional unfolding of `HasDirectionalDerivAt`. -/
theorem hasDirectionalDerivAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    HasDirectionalDerivAt f L x d =
      HasDerivWithinAt (fun α : ℝ ↦ f (x + α • d)) L (Set.Ioi 0) 0 := rfl

/-- Difference-quotient limit characterization of `HasDirectionalDerivAt`:
`lim_{α → 0⁺} (f (x + α • d) - f x) / α = L`. -/
theorem hasDirectionalDerivAt_iff_tendsto {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    HasDirectionalDerivAt f L x d ↔
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / α) (𝓝[>] 0) (𝓝 L) := by
  rw [hasDirectionalDerivAt_def, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine tendsto_congr fun α ↦ ?_
  simp [slope_def_field]

/-- The right directional derivative `f'(x; d)` of `f` at `x` in direction `d`. -/
noncomputable def directionalDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  derivWithin (fun α : ℝ ↦ f (x + α • d)) (Set.Ioi 0) 0

/-- Definitional unfolding of `directionalDeriv`. -/
theorem directionalDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    directionalDeriv f x d = derivWithin (fun α : ℝ ↦ f (x + α • d)) (Set.Ioi 0) 0 := rfl

/-- Uniqueness of the right directional derivative on `(0, ∞)`. -/
theorem HasDirectionalDerivAt.directionalDeriv_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} {x d : EuclideanSpace ℝ (Fin n)} (h : HasDirectionalDerivAt f L x d) :
    directionalDeriv f x d = L :=
  h.derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- Sum rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.add {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {L₁ L₂ : ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (h₁ : HasDirectionalDerivAt f₁ L₁ x d)
    (h₂ : HasDirectionalDerivAt f₂ L₂ x d) :
    HasDirectionalDerivAt (fun y ↦ f₁ y + f₂ y) (L₁ + L₂) x d :=
  HasDerivWithinAt.add h₁ h₂

/-- In direction `0`, every function has right directional derivative `0`. -/
theorem hasDirectionalDerivAt_zero_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDirectionalDerivAt f 0 x 0 := by
  rw [hasDirectionalDerivAt_def]
  simpa only [smul_zero, add_zero] using hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (f x)

/-- In direction `0`, `directionalDeriv f x 0 = 0`. -/
@[simp]
theorem directionalDeriv_zero_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    directionalDeriv f x 0 = 0 :=
  (hasDirectionalDerivAt_zero_right f x).directionalDeriv_eq

/-- If `f` is differentiable at `x`, then `f` has right directional derivative
`⟪gradient f x, d⟫_ℝ` in every direction `d`. -/
theorem hasDirectionalDerivAt_of_differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    HasDirectionalDerivAt f ⟪gradient f x, d⟫_ℝ x d := by
  have hline : HasDerivAt (fun α : ℝ ↦ x + α • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [hasDirectionalDerivAt_def, Function.comp_def,
    InnerProductSpace.toDual_apply_apply] using hcomp.hasDerivWithinAt

/-- Smooth directional derivative formula: if `f` is differentiable at `x`, then
`directionalDeriv f x d = ⟪gradient f x, d⟫_ℝ`. -/
theorem directionalDeriv_of_differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    directionalDeriv f x d = ⟪gradient f x, d⟫_ℝ :=
  (hasDirectionalDerivAt_of_differentiableAt hf).directionalDeriv_eq

private lemma convexOn_ray {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun α : ℝ ↦ f (x + α • d)) := by
  refine ⟨convex_univ, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hpt : x + (a • α₁ + b • α₂) • d = a • (x + α₁ • d) + b • (x + α₂ • d) := by
    rw [smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul]
    calc x + (a • α₁ • d + b • α₂ • d)
        = (a + b) • x + (a • α₁ • d + b • α₂ • d) := by rw [hab, one_smul]
      _ = (a • x + b • x) + (a • α₁ • d + b • α₂ • d) := by rw [add_smul]
      _ = (a • x + a • α₁ • d) + (b • x + b • α₂ • d) := by abel
      _ = a • (x + α₁ • d) + b • (x + α₂ • d) := by rw [← smul_add, ← smul_add]
  rw [hpt]
  exact hf.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Every convex function on `ℝⁿ` admits a finite right directional derivative at every point `x`
and in every direction `d`. -/
theorem hasDirectionalDerivAt_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    HasDirectionalDerivAt f (directionalDeriv f x d) x d :=
  (convexOn_ray hf x d).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

/-- For a convex function `f` on `ℝⁿ` and `0 < α`, the right directional derivative bounds the
difference quotient from below: `directionalDeriv f x d ≤ (f (x + α • d) - f x) / α`. -/
theorem directionalDeriv_le_div_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    directionalDeriv f x d ≤ (f (x + α • d) - f x) / α := by
  have h := (convexOn_ray hf x d).rightDeriv_le_slope_of_mem_interior
    (x := 0) (y := α) (by simp) (mem_univ α) hα
  simpa only [directionalDeriv_def, slope_def_field, zero_smul, add_zero, sub_zero] using h

/-- Unit-step secant lower bound for the directional derivative of a convex function:
`directionalDeriv f x d ≤ f (x + d) - f x`. -/
theorem directionalDeriv_le_sub_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    directionalDeriv f x d ≤ f (x + d) - f x := by
  simpa only [one_smul, div_one] using directionalDeriv_le_div_of_convexOn hf x d zero_lt_one

/-- Monotonicity of the difference quotient on `(0, 1]` for a convex function `f` on `ℝⁿ`:
`(f (x + α • d) - f x) / α ≤ f (x + d) - f x` for `α ∈ Set.Ioc 0 1`. -/
theorem div_le_sub_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (f (x + α • d) - f x) / α ≤ f (x + d) - f x := by
  have hpt : (1 - α) • x + α • (x + d) = x + α • d := by
    rw [sub_smul, one_smul, smul_add]; abel
  have hconv := hf.2 (mem_univ x) (mem_univ (x + d)) (sub_nonneg.mpr hα.2) hα.1.le
    (sub_add_cancel 1 α)
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
  rw [div_le_iff₀ hα.1]
  linarith

/-- Strict secant inequality for a strictly convex function on `ℝⁿ`: when `x ≠ y`,
`directionalDeriv f x (y - x) < f y - f x`. -/
theorem directionalDeriv_lt_sub_of_strictConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    directionalDeriv f x (y - x) < f y - f x := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hsray : StrictConvexOn ℝ Set.univ (fun α : ℝ ↦ f (x + α • (y - x))) := by
    refine ⟨convex_univ, fun α₁ _ α₂ _ hα a b ha hb hab ↦ ?_⟩
    dsimp only
    have hpt_ne : x + α₁ • (y - x) ≠ x + α₂ • (y - x) := fun heq ↦ by
      have hsmul : (α₁ - α₂) • (y - x) = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp hsmul with h0 | h0
      · exact hα (sub_eq_zero.mp h0)
      · exact hne h0
    have hpt : x + (a • α₁ + b • α₂) • (y - x) =
        a • (x + α₁ • (y - x)) + b • (x + α₂ • (y - x)) := by
      rw [smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul]
      calc x + (a • α₁ • (y - x) + b • α₂ • (y - x))
          = (a + b) • x + (a • α₁ • (y - x) + b • α₂ • (y - x)) := by rw [hab, one_smul]
        _ = (a • x + b • x) + (a • α₁ • (y - x) + b • α₂ • (y - x)) := by rw [add_smul]
        _ = (a • x + a • α₁ • (y - x)) + (b • x + b • α₂ • (y - x)) := by abel
        _ = a • (x + α₁ • (y - x)) + b • (x + α₂ • (y - x)) := by rw [← smul_add, ← smul_add]
    rw [hpt]
    exact hf.2 (mem_univ _) (mem_univ _) hpt_ne ha hb hab
  have hderiv := hasDirectionalDerivAt_of_convexOn hf.convexOn x (y - x)
  have hlt := hsray.lt_slope_of_hasDerivWithinAt_Ioi (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hderiv
  simpa only [slope_def_field, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] using hlt

/-- Right directional derivative of the composite component `cmopComp g h i = g i + h i` when `g i`
is differentiable at `x` and `h i` is convex on `ℝⁿ`. -/
theorem hasDirectionalDerivAt_cmopComp {m n : ℕ}
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin m}
    {x : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hg : DifferentiableAt ℝ (g i) x) (hh : ConvexOn ℝ Set.univ (h i)) :
    HasDirectionalDerivAt (cmopComp g h i)
      (⟪gradient (g i) x, d⟫_ℝ + directionalDeriv (h i) x d) x d :=
  (hasDirectionalDerivAt_of_differentiableAt hg).add (hasDirectionalDerivAt_of_convexOn hh x d)

/-- Formula for the right directional derivative of `cmopComp g h i`:
`directionalDeriv (cmopComp g h i) x d = ⟪gradient (g i) x, d⟫_ℝ + directionalDeriv (h i) x d`. -/
theorem directionalDeriv_cmopComp {m n : ℕ}
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin m}
    {x : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hg : DifferentiableAt ℝ (g i) x) (hh : ConvexOn ℝ Set.univ (h i)) :
    directionalDeriv (cmopComp g h i) x d =
      ⟪gradient (g i) x, d⟫_ℝ + directionalDeriv (h i) x d :=
  (hasDirectionalDerivAt_cmopComp d hg hh).directionalDeriv_eq

end DirectionalDerivative

/-! ### Pareto Optimality, Weak Pareto Optimality, and Pareto Stationarity -/

section ParetoAndStationarity

/-- `xStar` is an efficient point (Pareto optimum) of `F` on `ℝⁿ` if no `x ∈ ℝⁿ` satisfies
`F x ≤ F xStar` and `F x ≠ F xStar`. -/
def IsParetoOptimum {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsEfficient Set.univ F xStar

/-- Definitional unfolding of `IsParetoOptimum`. -/
theorem isParetoOptimum_def {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsParetoOptimum F xStar = Multiobjective.IsEfficient Set.univ F xStar := rfl

/-- Coordinatewise characterization of `IsParetoOptimum`. -/
@[simp, grind =]
theorem isParetoOptimum_iff {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsParetoOptimum F xStar ↔ ¬ ∃ x, (∀ i, F x i ≤ F xStar i) ∧ F x ≠ F xStar := by
  rw [isParetoOptimum_def, Multiobjective.isEfficient_univ_iff]
  simp only [lt_iff_le_and_ne, Pi.le_def, not_exists]

/-- The Pareto frontier of `F`: the set of all Pareto-optimal objective vectors. -/
def paretoFrontier {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Set (Fin m → ℝ) :=
  Multiobjective.paretoFront Set.univ F

/-- Definitional unfolding of `paretoFrontier`. -/
theorem paretoFrontier_def {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    paretoFrontier F = Multiobjective.paretoFront Set.univ F := rfl

/-- Membership characterization of `paretoFrontier`. -/
@[simp, grind =]
theorem mem_paretoFrontier_iff {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {y : Fin m → ℝ} :
    y ∈ paretoFrontier F ↔ ∃ x, IsParetoOptimum F x ∧ F x = y := by
  simp only [paretoFrontier_def, Multiobjective.mem_paretoFront_iff, isParetoOptimum_def]

/-- `xStar` is a weakly efficient point (weakly Pareto optimum) of `F` on `ℝⁿ` if no `x ∈ ℝⁿ`
satisfies `F x i < F xStar i` for every `i`. -/
def IsWeaklyParetoOptimum {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsWeaklyEfficient Set.univ F xStar

/-- Definitional unfolding of `IsWeaklyParetoOptimum`. -/
theorem isWeaklyParetoOptimum_def {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyParetoOptimum F xStar = Multiobjective.IsWeaklyEfficient Set.univ F xStar := rfl

/-- Coordinatewise characterization of `IsWeaklyParetoOptimum`. -/
@[simp, grind =]
theorem isWeaklyParetoOptimum_iff {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsWeaklyParetoOptimum F xStar ↔ ¬ ∃ x, ∀ i, F x i < F xStar i := by
  rw [isWeaklyParetoOptimum_def, Multiobjective.isWeaklyEfficient_univ_iff]
  simp only [Multiobjective.stronglyDominates_iff, not_exists]

/-- Every Pareto optimum of `F` (with `m ≥ 1`) is also a weakly Pareto optimum of `F`. -/
theorem IsParetoOptimum.isWeaklyParetoOptimum {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsParetoOptimum F xStar) :
    IsWeaklyParetoOptimum F xStar :=
  Multiobjective.IsEfficient.isWeaklyEfficient h

/-- Explicit witness on `n = 1, m = 2` showing that a weakly Pareto optimum need not be a Pareto
optimum. -/
theorem exists_isWeaklyParetoOptimum_not_isParetoOptimum :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ) (xStar : EuclideanSpace ℝ (Fin 1)),
      IsWeaklyParetoOptimum F xStar ∧ ¬ IsParetoOptimum F xStar := by
  let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![0, (x.ofLp 0) ^ 2]
  let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨F, xStar, ?_, ?_⟩
  · rw [isWeaklyParetoOptimum_iff]
    rintro ⟨x, hx⟩
    have h0 := hx 0
    simp [F] at h0
  · rw [isParetoOptimum_iff, not_not]
    refine ⟨0, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [F, xStar]
    · intro heq
      have h1 := congrFun heq 1
      simp [F, xStar] at h1

/-- `xBar` is Pareto stationary (critical) for `F` on `ℝⁿ` (`m ≥ 1`) if
`0 ≤ max_{i} directionalDeriv (fun x ↦ F x i) xBar d` for every direction `d ∈ ℝⁿ`. -/
def IsParetoStationary {m n : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ d : EuclideanSpace ℝ (Fin n),
    0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ directionalDeriv (fun x ↦ F x i) xBar d)

/-- Definitional unfolding of `IsParetoStationary`. -/
theorem isParetoStationary_def {m n : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsParetoStationary F xBar =
      (∀ d : EuclideanSpace ℝ (Fin n),
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ directionalDeriv (fun x ↦ F x i) xBar d)) := rfl

/-- Logical characterization of `IsParetoStationary`. -/
@[simp, grind =]
theorem isParetoStationary_iff {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsParetoStationary F xBar ↔
      ∀ d : EuclideanSpace ℝ (Fin n),
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ directionalDeriv (fun x ↦ F x i) xBar d) := Iff.rfl

/-- Existential component characterization of `IsParetoStationary`: in every direction `d`, at
least one component directional derivative is nonnegative. -/
theorem isParetoStationary_iff_exists_nonneg {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsParetoStationary F xBar ↔
      ∀ d : EuclideanSpace ℝ (Fin n),
        ∃ i : Fin m, 0 ≤ directionalDeriv (fun x ↦ F x i) xBar d := by
  simp only [isParetoStationary_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- When all component functions of `F` are differentiable at `xBar`, directional-derivative Pareto
stationarity coincides with smooth KKT Pareto criticality `Multiobjective.IsParetoCritical`. -/
theorem isParetoStationary_iff_isParetoCritical {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ F x i) xBar) :
    IsParetoStationary F xBar ↔ Multiobjective.IsParetoCritical F xBar := by
  have hdir_eq : ∀ (i : Fin m) (d : EuclideanSpace ℝ (Fin n)),
      directionalDeriv (fun x ↦ F x i) xBar d = fderiv ℝ (fun x ↦ F x i) xBar d := fun i d ↦ by
    rw [directionalDeriv_of_differentiableAt (hdiff i), ← InnerProductSpace.toDual_apply_apply,
      toDual_gradient]
  rw [isParetoStationary_iff_exists_nonneg, Multiobjective.isParetoCritical_iff]
  constructor
  · intro hstat
    have hinfeas : ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ∀ i : Fin m, fderiv ℝ (fun x ↦ F x i) xBar d < 0 := by
      rintro ⟨d, -, hlt⟩
      obtain ⟨i, hi⟩ := hstat d
      rw [hdir_eq i d] at hi
      exact (hlt i).not_ge hi
    have hconv : ∀ i : Fin m, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
        (fun d ↦ fderiv ℝ (fun x ↦ F x i) xBar d) := fun i ↦
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
    obtain ⟨w, hw_nn, hw_sum, hnonneg⟩ :=
      Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hconv hinfeas
    refine ⟨w, hw_nn, hw_sum, ?_⟩
    ext d
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul]
    have hpos := hnonneg d (mem_univ d)
    have hneg := hnonneg (-d) (mem_univ (-d))
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib] at hneg
    linarith
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩ d
    by_contra hlt
    push Not at hlt
    have hsum_neg : ∑ i : Fin m, w i * fderiv ℝ (fun x ↦ F x i) xBar d < 0 := by
      classical
      have hex_pos : ∃ i₀ : Fin m, 0 < w i₀ := by
        by_contra hall_le
        push Not at hall_le
        have hzero : ∀ i, w i = 0 := fun i ↦ le_antisymm (hall_le i) (hw_nn i)
        simp [hzero] at hw_sum
      obtain ⟨i₀, hi₀⟩ := hex_pos
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀_neg : w i₀ * fderiv ℝ (fun x ↦ F x i₀) xBar d < 0 := by
        have hi₀_lt := hlt i₀
        rw [hdir_eq i₀ d] at hi₀_lt
        exact mul_neg_of_pos_of_neg hi₀ hi₀_lt
      have hrest_le : ∑ i ∈ Finset.univ.erase i₀, w i * fderiv ℝ (fun x ↦ F x i) xBar d ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ by
          have hi := hlt i
          rw [hdir_eq i d] at hi
          exact mul_nonpos_of_nonneg_of_nonpos (hw_nn i) hi.le
      linarith
    have hsum_zero : ∑ i : Fin m, w i * fderiv ℝ (fun x ↦ F x i) xBar d = 0 := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L d) hw_eq
      simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul] using this
    linarith

/-- If `x` is a weakly Pareto optimum of `F` and every component of `F` admits right directional
derivatives at `x`, then `x` is Pareto stationary. -/
theorem IsWeaklyParetoOptimum.isParetoStationary_of_hasDirectionalDerivAt {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : IsWeaklyParetoOptimum F x)
    (hdir : ∀ (i : Fin m) (d : EuclideanSpace ℝ (Fin n)),
      HasDirectionalDerivAt (fun y ↦ F y i) (directionalDeriv (fun y ↦ F y i) x d) x d) :
    IsParetoStationary F x := by
  rw [isParetoStationary_iff_exists_nonneg]
  intro d
  by_contra hall
  push Not at hall
  have hev : ∀ i : Fin m, ∀ᶠ α : ℝ in 𝓝[>] 0, F (x + α • d) i < F x i := fun i ↦ by
    have htend := hasDirectionalDerivAt_iff_tendsto.mp (hdir i d)
    filter_upwards [htend.eventually (Iio_mem_nhds (hall i)), self_mem_nhdsWithin] with α hα_lt hα
    have hα_pos : 0 < α := hα
    have hmul := mul_lt_mul_of_pos_right hα_lt hα_pos
    rw [div_mul_cancel₀ _ hα_pos.ne', zero_mul] at hmul
    linarith
  obtain ⟨α, hα_lt⟩ := (Filter.eventually_all.mpr hev).exists
  exact isWeaklyParetoOptimum_iff.mp hw ⟨x + α • d, hα_lt⟩

/-- If `x` is a weakly Pareto optimum of `F` and every component of `F` is convex on `ℝⁿ`, then `x`
is Pareto stationary. -/
theorem IsWeaklyParetoOptimum.isParetoStationary_of_convex {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : IsWeaklyParetoOptimum F x)
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (fun y ↦ F y i)) :
    IsParetoStationary F x :=
  hw.isParetoStationary_of_hasDirectionalDerivAt fun i d ↦
    hasDirectionalDerivAt_of_convexOn (hconv i) x d

/-- If `x` is a weakly Pareto optimum of the composite problem `cmopObj g h` where each `g i` is
differentiable at `x` and each `h i` is convex on `ℝⁿ`, then `x` is Pareto stationary. -/
theorem IsWeaklyParetoOptimum.isParetoStationary_cmop {m n : ℕ} [NeZero m]
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : IsWeaklyParetoOptimum (cmopObj g h) x)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) :
    IsParetoStationary (cmopObj g h) x :=
  hw.isParetoStationary_of_hasDirectionalDerivAt fun i d ↦ by
    have h1 := hasDirectionalDerivAt_cmopComp d (hg i) (hh i)
    rwa [← h1.directionalDeriv_eq] at h1

/-- If every component of `F` is convex on `ℝⁿ`, then any Pareto stationary point `x` is a weakly
Pareto optimum of `F`. -/
theorem IsParetoStationary.isWeaklyParetoOptimum_of_convex {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hstat : IsParetoStationary F x)
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (fun y ↦ F y i)) :
    IsWeaklyParetoOptimum F x := by
  rw [isWeaklyParetoOptimum_iff]
  rintro ⟨y, hy⟩
  obtain ⟨i, hi⟩ := isParetoStationary_iff_exists_nonneg.mp hstat (y - x)
  have hle := directionalDeriv_le_sub_of_convexOn (hconv i) x (y - x)
  rw [add_sub_cancel] at hle
  linarith [hy i]

/-- If every component of `F` is strictly convex on `ℝⁿ`, then any Pareto stationary point `x` is a
Pareto optimum of `F`. -/
theorem IsParetoStationary.isParetoOptimum_of_strictConvex {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hstat : IsParetoStationary F x)
    (hsconv : ∀ i : Fin m, StrictConvexOn ℝ Set.univ (fun y ↦ F y i)) :
    IsParetoOptimum F x := by
  rw [isParetoOptimum_iff]
  rintro ⟨y, hle, hne⟩
  have hxy : x ≠ y := fun heq ↦ hne (heq ▸ rfl)
  obtain ⟨i, hi⟩ := isParetoStationary_iff_exists_nonneg.mp hstat (y - x)
  have hlt := directionalDeriv_lt_sub_of_strictConvexOn (hsconv i) hxy
  linarith [hle i]

end ParetoAndStationarity

/-! ### Convex Subdifferentials and Subdifferential Stationarity -/

section ConvexSubdiff

/-- The convex subdifferential `∂f(x)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, consisting of
all subgradients `ξ` satisfying `f x + ⟪ξ, y - x⟫_ℝ ≤ f y` for all `y`. -/
noncomputable def convexSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x

/-- Definitional unfolding of `convexSubdiff`. -/
theorem convexSubdiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x := rfl

/-- Subgradient inequality characterization of membership in `convexSubdiff f x`. -/
@[simp, grind =]
theorem mem_convexSubdiff_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ convexSubdiff f x ↔ ∀ y, f x + ⟪ξ, y - x⟫_ℝ ≤ f y := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- The convex subdifferential `convexSubdiff f x` is a convex set. -/
theorem convex_convexSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (convexSubdiff f x) :=
  TauCeti.convex_subdifferential _ _ x

/-- The convex subdifferential `convexSubdiff f x` is a closed set. -/
theorem isClosed_convexSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (convexSubdiff f x) :=
  TauCeti.isClosed_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (continuous_const.inner continuous_id).congr fun w ↦ (innerₗ_apply_apply z w).symm)
    (fun y ↦ (f y : EReal)) x

/-- Every convex function on `ℝⁿ` has a nonempty subdifferential at every point. -/
theorem nonempty_convexSubdiff_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ f) :
    (convexSubdiff f x).Nonempty := by
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  exact ⟨p, mem_convexSubdiff_iff.mpr fun y ↦
    by simpa only [real_inner_comm] using hp y (mem_univ y)⟩

/-- Any subgradient `ξ ∈ convexSubdiff f x` bounds every existing right directional derivative from
below: `⟪ξ, d⟫_ℝ ≤ L`. -/
theorem inner_le_directionalDeriv_of_mem_convexSubdiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d ξ : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hξ : ξ ∈ convexSubdiff f x) (hd : HasDirectionalDerivAt f L x d) :
    ⟪ξ, d⟫_ℝ ≤ L := by
  have htend := hasDirectionalDerivAt_iff_tendsto.mp hd
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hsub := mem_convexSubdiff_iff.mp hξ (x + α • d)
  rw [add_sub_cancel_left, inner_smul_right] at hsub
  rw [le_div_iff₀ hα]
  linarith

/-- Fermat optimality condition: `0 ∈ convexSubdiff f x` if and only if `x` is a global minimizer
of `f` on `ℝⁿ`. -/
theorem zero_mem_convexSubdiff_iff_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ convexSubdiff f x ↔ IsMinOn f Set.univ x := by
  rw [mem_convexSubdiff_iff, isMinOn_iff]
  simp

/-- Any subgradient of `g` at a point of differentiability `x` coincides with `gradient g x`. -/
theorem eq_gradient_of_mem_convexSubdiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ convexSubdiff g x)
    (hd : DifferentiableAt ℝ g x) :
    ξ = gradient g x := by
  refine ext_inner_right ℝ fun d ↦ le_antisymm ?_ ?_
  · exact inner_le_directionalDeriv_of_mem_convexSubdiff hξ
      (hasDirectionalDerivAt_of_differentiableAt hd)
  · have hneg := inner_le_directionalDeriv_of_mem_convexSubdiff hξ
      (hasDirectionalDerivAt_of_differentiableAt (d := -d) hd)
    rw [inner_neg_right, inner_neg_right] at hneg
    linarith

/-- For a convex function `g` on `ℝⁿ` differentiable at `x`,
`convexSubdiff g x = {gradient g x}`. -/
theorem convexSubdiff_eq_singleton_gradient_of_convexOn {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ConvexOn ℝ Set.univ g) (hd : DifferentiableAt ℝ g x) :
    convexSubdiff g x = {gradient g x} := by
  ext ξ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hξ ↦ eq_gradient_of_mem_convexSubdiff hξ hd, ?_⟩
  rintro rfl
  rw [mem_convexSubdiff_iff]
  intro y
  linarith [hg.inner_gradient_sub_le hd y]

/-- Adding a constant leaves `convexSubdiff` unchanged. -/
@[simp]
theorem convexSubdiff_add_const {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff (fun y ↦ f y + c) x = convexSubdiff f x := by
  ext ξ
  simp only [mem_convexSubdiff_iff]
  exact forall_congr' fun y ↦ by constructor <;> intro h <;> linarith

/-- Subtracting a constant leaves `convexSubdiff` unchanged. -/
@[simp]
theorem convexSubdiff_sub_const {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff (fun y ↦ f y - c) x = convexSubdiff f x := by
  ext ξ
  simp only [mem_convexSubdiff_iff]
  exact forall_congr' fun y ↦ by constructor <;> intro h <;> linarith

/-- Translation rule for `convexSubdiff`: the subdifferential of `d ↦ f (x₀ + d)` at `d` equals
`convexSubdiff f (x₀ + d)`. -/
@[simp]
theorem convexSubdiff_comp_add_left {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ d : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff (fun z ↦ f (x₀ + z)) d = convexSubdiff f (x₀ + d) := by
  ext ξ
  simp only [mem_convexSubdiff_iff]
  constructor
  · intro h y
    have hy := h (y - x₀)
    have hpt1 : x₀ + (y - x₀) = y := add_sub_cancel x₀ y
    have hpt2 : y - x₀ - d = y - (x₀ + d) := sub_sub y x₀ d
    rwa [hpt1, hpt2] at hy
  · intro h z
    have hz := h (x₀ + z)
    have hpt : x₀ + z - (x₀ + d) = z - d := add_sub_add_left_eq_sub z d x₀
    rwa [hpt] at hz

/-- Moreau–Rockafellar binary sum rule on `ℝⁿ`: for convex functions `f₁, f₂`,
`ξ ∈ convexSubdiff (f₁ + f₂) x` iff `ξ = ξ₁ + ξ₂` for some `ξ₁ ∈ convexSubdiff f₁ x` and
`ξ₂ ∈ convexSubdiff f₂ x`. -/
theorem mem_convexSubdiff_add_iff_of_convexOn {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x ξ : EuclideanSpace ℝ (Fin n)}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : ConvexOn ℝ Set.univ f₂) :
    ξ ∈ convexSubdiff (fun y ↦ f₁ y + f₂ y) x ↔
      ∃ ξ₁ ∈ convexSubdiff f₁ x, ∃ ξ₂ ∈ convexSubdiff f₂ x, ξ = ξ₁ + ξ₂ := by
  constructor
  · intro hξ
    have hf₁_lip : VariationalAnalysis.IsLocallyLipschitzAt f₁ x :=
      VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf₁.locallyLipschitz x
    have hf₂_lip : VariationalAnalysis.IsLocallyLipschitzAt f₂ x :=
      VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf₂.locallyLipschitz x
    have hf₁₂ : ConvexOn ℝ Set.univ (fun z ↦ f₁ z + f₂ z) := by
      simpa only [Pi.add_def] using hf₁.add hf₂
    have hcoinc₁₂ :=
      VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (xBar := x) hf₁₂
    have hcoinc₁ :=
      VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (xBar := x) hf₁
    have hcoinc₂ :=
      VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn (xBar := x) hf₂
    have hlim : ξ ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x := by
      rwa [hcoinc₁₂, ← convexSubdiff_def]
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum⟩ :=
      VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
        hf₁_lip hf₂_lip hlim
    rw [hcoinc₁, ← convexSubdiff_def] at hξ₁
    rw [hcoinc₂, ← convexSubdiff_def] at hξ₂
    exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum.symm⟩
  · rintro ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    rw [mem_convexSubdiff_iff] at hξ₁ hξ₂ ⊢
    intro y
    rw [inner_add_left]
    linarith [hξ₁ y, hξ₂ y]

/-- Nonnegative scalar multiplication rule for `convexSubdiff` of a convex function on `ℝⁿ`. -/
theorem mem_convexSubdiff_smul_iff_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c) (hf : ConvexOn ℝ Set.univ f) :
    ξ ∈ convexSubdiff (fun y ↦ c * f y) x ↔ ∃ η ∈ convexSubdiff f x, ξ = c • η := by
  constructor
  · intro hξ
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨η₀, hη₀⟩ := nonempty_convexSubdiff_of_convexOn hf (x := x)
      have h0 : ξ = 0 := by
        have h := mem_convexSubdiff_iff.mp hξ (x + ξ)
        simp only [zero_mul, zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg ‖ξ‖)))
      exact ⟨η₀, hη₀, by simp [h0]⟩
    · refine ⟨c⁻¹ • ξ, ?_, (smul_inv_smul₀ hc_pos.ne' ξ).symm⟩
      rw [mem_convexSubdiff_iff] at hξ ⊢
      intro y
      have h := mul_le_mul_of_nonneg_left (hξ y) (inv_nonneg.mpr hc_pos.le)
      rw [real_inner_smul_left]
      have heq1 : c⁻¹ * (c * f x + ⟪ξ, y - x⟫_ℝ) = f x + c⁻¹ * ⟪ξ, y - x⟫_ℝ := by
        field_simp [hc_pos.ne']
      have heq2 : c⁻¹ * (c * f y) = f y := inv_mul_cancel_left₀ hc_pos.ne' (f y)
      linarith
  · rintro ⟨η, hη, rfl⟩
    rw [mem_convexSubdiff_iff] at hη ⊢
    intro y
    have h := mul_le_mul_of_nonneg_left (hη y) hc
    rw [real_inner_smul_left]
    linarith

private lemma convexOn_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {ψ : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ∀ i ∈ s, ConvexOn ℝ Set.univ (ψ i)) :
    ConvexOn ℝ Set.univ (fun y ↦ ∑ i ∈ s, ψ i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have h₁ := hψ a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ hψ i (Finset.mem_insert_of_mem hi)
    have hadd : ConvexOn ℝ Set.univ (fun y ↦ ψ a y + ∑ i ∈ s, ψ i y) := by
      simpa only [Pi.add_def] using h₁.add h₂
    simpa only [Finset.sum_insert ha] using hadd

/-- Moreau–Rockafellar finite nonnegative weighted-sum decomposition for `convexSubdiff` on `ℝⁿ`. -/
theorem mem_convexSubdiff_finset_sum_smul_of_convexOn {n : ℕ} {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hφ : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i))
    (hξ : ξ ∈ convexSubdiff (fun y ↦ ∑ i ∈ s, w i * φ i y) x) :
    ∃ η : ι → EuclideanSpace ℝ (Fin n),
      (∀ i ∈ s, η i ∈ convexSubdiff (φ i) x) ∧ ξ = ∑ i ∈ s, w i • η i := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    have h0 : ξ = 0 := by
      have h := mem_convexSubdiff_iff.mp hξ (x + ξ)
      simp only [Finset.sum_empty, zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg ‖ξ‖)))
    exact ⟨fun _ ↦ 0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), by simp [h0]⟩
  | insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hφa : ConvexOn ℝ Set.univ (φ a) := hφ a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hφs : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i) := fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hconv_a : ConvexOn ℝ Set.univ (fun y ↦ w a * φ a y) := by
      simpa only [Pi.smul_def, smul_eq_mul] using hφa.smul hwa
    have hconv_s : ConvexOn ℝ Set.univ (fun y ↦ ∑ i ∈ s, w i * φ i y) :=
      convexOn_finset_sum s fun i hi ↦ by
        simpa only [Pi.smul_def, smul_eq_mul] using (hφs i hi).smul (hws i hi)
    have hξ' : ξ ∈ convexSubdiff (fun y ↦ w a * φ a y + ∑ i ∈ s, w i * φ i y) x := by
      simpa only [Finset.sum_insert ha] using hξ
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ :=
      (mem_convexSubdiff_add_iff_of_convexOn hconv_a hconv_s).mp hξ'
    obtain ⟨ηa, hηa, rfl⟩ := (mem_convexSubdiff_smul_iff_of_convexOn hwa hφa).mp hξ₁
    obtain ⟨ηs, hηs, rfl⟩ := ih hws hφs hξ₂
    refine ⟨Function.update ηs a ηa, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hηa
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [Function.update_of_ne hne] using hηs i his
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Function.update_of_ne hne]

/-- Two-way characterization for `convexSubdiff` of a finite nonnegative weighted sum of convex
functions on `ℝⁿ`. -/
theorem mem_convexSubdiff_finset_sum_smul_iff_of_convexOn {n : ℕ} {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hφ : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ξ ∈ convexSubdiff (fun y ↦ ∑ i ∈ s, w i * φ i y) x ↔
      ∃ η : ι → EuclideanSpace ℝ (Fin n),
        (∀ i ∈ s, η i ∈ convexSubdiff (φ i) x) ∧ ξ = ∑ i ∈ s, w i • η i := by
  refine ⟨mem_convexSubdiff_finset_sum_smul_of_convexOn hw hφ, ?_⟩
  rintro ⟨η, hη, rfl⟩
  rw [mem_convexSubdiff_iff]
  intro y
  rw [sum_inner]
  have hterm : ∀ i ∈ s, w i * φ i x + ⟪w i • η i, y - x⟫_ℝ ≤ w i * φ i y := fun i hi ↦ by
    have h := mul_le_mul_of_nonneg_left (mem_convexSubdiff_iff.mp (hη i hi) y) (hw i hi)
    rw [real_inner_smul_left]
    linarith
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hterm

/-- For convex differentiable `g i` and any `ξ ∈ convexSubdiff (h i) x`,
`gradient (g i) x + ξ` belongs to `convexSubdiff (cmopComp g h i) x`. -/
theorem gradient_add_mem_convexSubdiff_cmopComp {m n : ℕ}
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin m}
    {x ξ : EuclideanSpace ℝ (Fin n)} (hg_conv : ConvexOn ℝ Set.univ (g i))
    (hg_diff : DifferentiableAt ℝ (g i) x) (hξ : ξ ∈ convexSubdiff (h i) x) :
    gradient (g i) x + ξ ∈ convexSubdiff (cmopComp g h i) x := by
  rw [mem_convexSubdiff_iff] at hξ ⊢
  intro y
  rw [cmopComp_apply, cmopComp_apply, inner_add_left]
  linarith [hg_conv.inner_gradient_sub_le hg_diff y, hξ y]

/-- Subdifferential stationarity criterion (general directional-derivative form): if
`0 ∈ convexHull ℝ (⋃ j, convexSubdiff (fun x ↦ F x j) xStar)` and every component of `F` admits
right directional derivatives at `xStar`, then `xStar` is Pareto stationary for `F`. -/
theorem isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hdir : ∀ (j : Fin m) (d : EuclideanSpace ℝ (Fin n)),
      HasDirectionalDerivAt (fun x ↦ F x j)
        (directionalDeriv (fun x ↦ F x j) xStar d) xStar d)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (⋃ j : Fin m, convexSubdiff (fun x ↦ F x j) xStar)) :
    IsParetoStationary F xStar := by
  intro d
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ directionalDeriv (fun x ↦ F x j) xStar d)
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ⟪ξ, d⟫_ℝ ≤ M}
  have hS_conv : Convex ℝ S := fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ by
    simp only [S, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * ⟪ξ₁, d⟫_ℝ + b * ⟪ξ₂, d⟫_ℝ
        ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
          (mul_le_mul_of_nonneg_left h₂ hb)
      _ = (a + b) * M := (add_mul a b M).symm
      _ = M := by rw [hab, one_mul]
  have hsub : (⋃ j : Fin m, convexSubdiff (fun x ↦ F x j) xStar) ⊆ S := by
    rintro ξ ⟨_, ⟨j, rfl⟩, hξ⟩
    simp only [S, Set.mem_ofPred_eq]
    exact (inner_le_directionalDeriv_of_mem_convexSubdiff hξ (hdir j d)).trans
      (Finset.le_sup' (fun i ↦ directionalDeriv (fun x ↦ F x i) xStar d) (Finset.mem_univ j))
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := convexHull_min hsub hS_conv h0
  simpa only [S, Set.mem_ofPred_eq, inner_zero_left] using h0S

/-- Subdifferential stationarity criterion for componentwise convex multiobjective problems: if
each component of `F` is convex on `ℝⁿ` and
`0 ∈ convexHull ℝ (⋃ j, convexSubdiff (fun x ↦ F x j) xStar)`, then `xStar` is Pareto stationary
for `F`. -/
theorem isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff_of_convex {m n : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun x ↦ F x j))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (⋃ j : Fin m, convexSubdiff (fun x ↦ F x j) xStar)) :
    IsParetoStationary F xStar :=
  isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff
    (fun j d ↦ hasDirectionalDerivAt_of_convexOn (hconv j) xStar d) h0

/-- Subdifferential stationarity criterion for the composite problem `cmopObj g h`: if each `g j`
is differentiable at `xStar`, each `h j` is convex on `ℝⁿ`, and
`0 ∈ convexHull ℝ (⋃ j, convexSubdiff (cmopComp g h j) xStar)`, then `xStar` is Pareto stationary
for `cmopObj g h`. -/
theorem isParetoStationary_cmop_of_zero_mem_convexHull_iUnion_subdiff {m n : ℕ} [NeZero m]
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) xStar)
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (h j))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (⋃ j : Fin m, convexSubdiff (cmopComp g h j) xStar)) :
    IsParetoStationary (cmopObj g h) xStar :=
  isParetoStationary_of_zero_mem_convexHull_iUnion_subdiff
    (fun j d ↦ by
      have h1 := hasDirectionalDerivAt_cmopComp d (hg j) (hh j)
      rwa [← h1.directionalDeriv_eq] at h1)
    h0

end ConvexSubdiff

/-! ### Non-Degenerate Composite Benchmark Witness -/

section BenchmarkWitness

/-- Non-degenerate composite multiobjective witness on `n = 2, m = 2` with `C²` `1`-strongly convex
quadratic smooth parts and nonsmooth norm regularizers, jointly inhabiting the problem assumptions,
positive-definite Hessian condition, subdifferential convex-hull condition, Pareto stationarity,
and Pareto optimality. -/
theorem exists_nontrivial_cmop_witness :
    ∃ (g h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i, StrongConvexOn Set.univ 1 (g i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
      (∀ i, ¬ DifferentiableAt ℝ (h i) 0) ∧
      (∀ i, (hessianMatrix (g i) xStar).PosDef) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ (⋃ j : Fin 2, convexSubdiff (cmopComp g h j) xStar) ∧
      IsParetoStationary (cmopObj g h) xStar ∧
      IsParetoOptimum (cmopObj g h) xStar := by
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ ‖x‖
  have hg_c2 : ∀ i : Fin 2, ContDiff ℝ 2 (g i) :=
    fun _ ↦ contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg_sc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (g i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex]
    simpa [g] using convexOn_const (0 : ℝ) convex_univ
  have hh_cvx : ∀ i : Fin 2, ConvexOn ℝ Set.univ (h i) := fun _ ↦ convexOn_univ_norm
  have hh_ndiff : ∀ i : Fin 2, ¬ DifferentiableAt ℝ (h i) 0 := fun _ hdiff ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hpos := hasDirectionalDerivAt_of_differentiableAt (d := e₀) hdiff
    have hneg := hasDirectionalDerivAt_of_differentiableAt (d := -e₀) hdiff
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hlim_pos : HasDirectionalDerivAt (fun x ↦ ‖x‖) 1 0 e₀ := by
      rw [hasDirectionalDerivAt_iff_tendsto]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg hα.le, he₀, mul_one,
        div_self hα.ne']
    have hlim_neg : HasDirectionalDerivAt (fun x ↦ ‖x‖) 1 0 (-e₀) := by
      rw [hasDirectionalDerivAt_iff_tendsto]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg hα.le, norm_neg, he₀,
        mul_one, div_self hα.ne']
    have eq1 : ⟪gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0, e₀⟫_ℝ = 1 :=
      hpos.directionalDeriv_eq.symm.trans hlim_pos.directionalDeriv_eq
    have eq2 : ⟪gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0, -e₀⟫_ℝ = 1 :=
      hneg.directionalDeriv_eq.symm.trans hlim_neg.directionalDeriv_eq
    rw [inner_neg_right] at eq2
    linarith
  have h0_sub : ∀ j : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexSubdiff (cmopComp g h j) 0 :=
    fun j ↦ zero_mem_convexSubdiff_iff_isMinOn.mpr fun y _ ↦ by
      change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖
      rw [norm_zero]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖ := by positivity
      linarith
  have h0_hull : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (⋃ j : Fin 2, convexSubdiff (cmopComp g h j) 0) :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, h0_sub 0⟩)
  have hstat : IsParetoStationary (cmopObj g h) 0 :=
    isParetoStationary_cmop_of_zero_mem_convexHull_iUnion_subdiff
      (fun j ↦ ((hg_c2 j).differentiable (by norm_num)).differentiableAt) hh_cvx h0_hull
  have hopt : IsParetoOptimum (cmopObj g h) 0 :=
    hstat.isParetoOptimum_of_strictConvex fun j ↦
      strictConvexOn_cmopComp zero_lt_one (hg_sc j) (hh_cvx j)
  exact ⟨g, h, 0, hg_c2, hg_sc, hh_cvx, hh_ndiff,
    fun i ↦ posDef_hessianMatrix_of_strongConvexOn (hg_c2 i) zero_lt_one (hg_sc i) 0,
    h0_hull, hstat, hopt⟩

end BenchmarkWitness

end Papers.arxiv_2309_04966
