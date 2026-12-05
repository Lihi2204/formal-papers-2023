module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Convex Analysis, Diagonally Dominant Matrices, Open Embeddings, and ODE Equilibrium Infrastructure

This module develops the analytical and matrix-theoretic foundations supporting the rigidity and
combinatorial curvature flow theorems for generalized sphere packings on 3-dimensional manifolds
with boundary in `tangential_sphere_packing.tex`:

1. **Chow–Luo diagonal dominance and negative-definite matrix toolkit (`\label{Lem: CL}`)**:
   positive definiteness of strictly diagonally dominant real symmetric matrices via
   `Matrix.IsHermitian.posDef_of_isStrictlyRowDiagDominant`, its negative-definite dual matching
   the tetrahedron Jacobian signs (`\label{Eq: F14}`), invertibility and `mulVec` bijectivity,
   positive definiteness of the square `Λ * Λ` (for the combinatorial Calabi flow), and uniform
   Rayleigh bounds on `EuclideanSpace ℝ n`.
2. **Strict convexity, derivative monotonicity, and injectivity (`\label{Lem: analysis}`, Part 1)**:
   the coordinate linear functional `coordLinearForm`, strict monotonicity
   `(f' y - f' x) (y - x) > 0` and `Set.InjOn` for Fréchet derivatives, gradients, and coordinate
   gradients of differentiable strictly convex functions on convex sets.
3. **Counterexample to the second sentence of `\label{Lem: analysis}` and sharp repair**:
   explicit `C^∞` strictly convex quartic potential `quarticPotential x = (x 0) ^ 4` on
   `EuclideanSpace ℝ (Fin 1)` whose gradient has singular Jacobian at `0` and admits no
   differentiable inverse at `0`, together with the sharp repaired smooth open-embedding theorem
   `smooth_openEmbedding_of_injOn_bijective_fderiv`, local inverse ball control
   `exists_ball_image_preimage_lt`, Hessian strict-convexity criteria, and smooth open-embedding
   corollaries for positive-definite or nonsingular Hessians.
4. **Poincaré line-integral potential, sublevel coercivity, and ODE equilibrium convergence**:
   construction and `C^n` / `HasFDerivAt` theory of `lineIntegralPotential`, sublevel boundedness
   around a critical zero of a strictly convex potential on an open convex set, and asymptotic
   equilibrium / Lyapunov-dissipation limit lemmas for rays on `[0, ∞)`.

## Main declarations

* `Papers.arxiv_2309_01205.posDef_of_isSymm_strictDiagDominant`,
  `Papers.arxiv_2309_01205.neg_posDef_of_isSymm_strictNegDiagDominant`,
  `Papers.arxiv_2309_01205.isSymm_of_neg_posDef`,
  `Papers.arxiv_2309_01205.isUnit_of_neg_posDef`,
  `Papers.arxiv_2309_01205.bijective_mulVec_of_neg_posDef`,
  `Papers.arxiv_2309_01205.isSymm_sq_of_isSymm`,
  `Papers.arxiv_2309_01205.posDef_sq_of_isSymm_neg_posDef`,
  `Papers.arxiv_2309_01205.exists_rayleigh_pos_bound_of_posDef`,
  `Papers.arxiv_2309_01205.exists_rayleigh_neg_bound_of_neg_posDef`.
* `Papers.arxiv_2309_01205.coordLinearForm`,
  `Papers.arxiv_2309_01205.coordLinearForm_def`,
  `Papers.arxiv_2309_01205.coordLinearForm_apply`,
  `Papers.arxiv_2309_01205.coordLinearForm_zero`,
  `Papers.arxiv_2309_01205.coordLinearForm_add`,
  `Papers.arxiv_2309_01205.coordLinearForm_sub`,
  `Papers.arxiv_2309_01205.coordLinearForm_neg`,
  `Papers.arxiv_2309_01205.coordLinearForm_smul`,
  `Papers.arxiv_2309_01205.coordLinearForm_injective`,
  `Papers.arxiv_2309_01205.strictConvexOn_fderiv_injOn`,
  `Papers.arxiv_2309_01205.strictConvexOn_grad_injOn`,
  `Papers.arxiv_2309_01205.strictConvexOn_coordGrad_injOn`.
* `Papers.arxiv_2309_01205.quarticPotential`,
  `Papers.arxiv_2309_01205.quarticPotential_def`,
  `Papers.arxiv_2309_01205.quarticPotential_apply`,
  `Papers.arxiv_2309_01205.quarticPotential_zero`,
  `Papers.arxiv_2309_01205.quarticGrad`,
  `Papers.arxiv_2309_01205.quarticGrad_def`,
  `Papers.arxiv_2309_01205.quarticGrad_apply`,
  `Papers.arxiv_2309_01205.quarticGrad_zero`,
  `Papers.arxiv_2309_01205.quartic_counterexample_lem_analysis`.
* `Papers.arxiv_2309_01205.smooth_openEmbedding_of_injOn_bijective_fderiv`,
  `Papers.arxiv_2309_01205.exists_ball_image_preimage_lt`,
  `Papers.arxiv_2309_01205.strictConvexOn_of_hasFDerivAt2_pos`,
  `Papers.arxiv_2309_01205.strictConvexOn_of_hessian_posDef`,
  `Papers.arxiv_2309_01205.strictConvexOn_of_matrix_hessian_posDef`,
  `Papers.arxiv_2309_01205.strictConvexOn_of_inner_hessian_posDef`,
  `Papers.arxiv_2309_01205.smooth_openEmbedding_grad_of_nonsingular_hessian`,
  `Papers.arxiv_2309_01205.smooth_openEmbedding_grad_of_hessian_posDef`.
* `Papers.arxiv_2309_01205.lineIntegralPotential`,
  `Papers.arxiv_2309_01205.lineIntegralPotential_def`,
  `Papers.arxiv_2309_01205.lineIntegralPotential_self`,
  `Papers.arxiv_2309_01205.contDiffOn_lineIntegralPotential`,
  `Papers.arxiv_2309_01205.hasFDerivAt_lineIntegralPotential_of_symm`,
  `Papers.arxiv_2309_01205.hasFDerivAt_lineIntegralPotential`,
  `Papers.arxiv_2309_01205.bdd_sublevel_of_strictConvexOn_critical`,
  `Papers.arxiv_2309_01205.eq_zero_of_tendsto_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2309_01205.exists_seq_tendsto_zero_of_hasDerivWithinAt_nonpos`.
* `Papers.arxiv_2309_01205.neg_posDef_twoByTwo_witness`,
  `Papers.arxiv_2309_01205.lineIntegralPotential_quadratic_two_witness`.

## Source correspondence

Read against `tangential_sphere_packing.tex`:
* `\label{Lem: CL}`: `posDef_of_isSymm_strictDiagDominant`,
  `neg_posDef_of_isSymm_strictNegDiagDominant`, `posDef_sq_of_isSymm_neg_posDef`,
  `exists_rayleigh_neg_bound_of_neg_posDef`.
* `\label{Lem: analysis}`: `strictConvexOn_fderiv_injOn`, `strictConvexOn_grad_injOn`,
  `strictConvexOn_coordGrad_injOn`, `quartic_counterexample_lem_analysis`,
  `smooth_openEmbedding_of_injOn_bijective_fderiv`, `exists_ball_image_preimage_lt`,
  `smooth_openEmbedding_grad_of_nonsingular_hessian`,
  `smooth_openEmbedding_grad_of_hessian_posDef`.
* Section 4 and Section 5 variational / ODE infrastructure: `lineIntegralPotential`,
  `contDiffOn_lineIntegralPotential`, `hasFDerivAt_lineIntegralPotential`,
  `strictConvexOn_of_hessian_posDef`, `bdd_sublevel_of_strictConvexOn_critical`,
  `eq_zero_of_tendsto_of_hasDerivWithinAt_Ici`,
  `exists_seq_tendsto_zero_of_hasDerivWithinAt_nonpos`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_01205

/-! ### Chow–Luo Diagonal Dominance and Negative-Definite Matrix Utilities -/

section DiagDominant

variable {n : Type*}

/-- Any matrix `Λ : Matrix n n ℝ` with `(-Λ).PosDef` is symmetric. -/
theorem isSymm_of_neg_posDef {Λ : Matrix n n ℝ} (hΛ : (-Λ).PosDef) : Λ.IsSymm := by
  have hneg : (-Λ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hΛ.isHermitian
  ext i j
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i j) hneg.eq
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using hij

variable [Fintype n]

/-- **Chow–Luo diagonal dominance lemma**: a real symmetric matrix with strict row diagonal
dominance `∑ j ≠ i, |A i j| < A i i` at every index is positive definite. -/
theorem posDef_of_isSymm_strictDiagDominant [DecidableEq n] {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) (hdom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) :
    A.PosDef := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hdiag : ∀ i : n, 0 ≤ RCLike.re (A i i) := fun i ↦ by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simpa only [RCLike.re_to_real] using (hnn.trans_lt (hdom i)).le
  have hstrict : A.IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyRowDiagDominant_iff.mpr fun i ↦ by
      rw [Matrix.offDiagRowSum_def]
      have hnn : 0 ≤ A i i := by simpa only [RCLike.re_to_real] using hdiag i
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hdom i
  exact hHerm.posDef_of_isStrictlyRowDiagDominant hdiag hstrict

/-- Negative-definite diagonal-dominance dual: if `Λ` is real symmetric with nonpositive
off-diagonal entries, negative diagonal entries, and `(∑ j ≠ i, Λ i j) - Λ i i > 0` for all `i`,
then `-Λ` is positive definite. -/
theorem neg_posDef_of_isSymm_strictNegDiagDominant [DecidableEq n] {Λ : Matrix n n ℝ}
    (hSymm : Λ.IsSymm)
    (hdom : ∀ i : n, (∑ j ∈ Finset.univ.erase i, Λ i j) - Λ i i > 0)
    (hoff : ∀ i j : n, i ≠ j → Λ i j ≤ 0) (hdiag : ∀ i : n, Λ i i < 0) :
    (-Λ).PosDef := by
  have hHerm : (-Λ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm.neg
  have hdiag_pos : ∀ i : n, 0 ≤ RCLike.re ((-Λ) i i) := fun i ↦ by
    simpa only [RCLike.re_to_real, Matrix.neg_apply] using (neg_pos.mpr (hdiag i)).le
  have hstrict : (-Λ).IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyRowDiagDominant_iff.mpr fun i ↦ by
      rw [Matrix.offDiagRowSum_def]
      have hsum :
          ∑ j ∈ Finset.univ.erase i, ‖(-Λ) i j‖ = -∑ j ∈ Finset.univ.erase i, Λ i j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, abs_of_nonpos (hoff i j hne)]
      have hnorm_diag : ‖(-Λ) i i‖ = -Λ i i := by
        rw [Matrix.neg_apply, Real.norm_eq_abs, abs_of_pos (neg_pos.mpr (hdiag i))]
      rw [hsum, hnorm_diag]
      linarith [hdom i]
  exact hHerm.posDef_of_isStrictlyRowDiagDominant hdiag_pos hstrict

/-- A matrix `Λ : Matrix n n ℝ` with `(-Λ).PosDef` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_of_neg_posDef [DecidableEq n] {Λ : Matrix n n ℝ} (hΛ : (-Λ).PosDef) :
    IsUnit Λ :=
  neg_neg Λ ▸ hΛ.isUnit.neg

/-- If `(-Λ).PosDef`, then `Λ.mulVec : (n → ℝ) → (n → ℝ)` is bijective. -/
theorem bijective_mulVec_of_neg_posDef {Λ : Matrix n n ℝ} (hΛ : (-Λ).PosDef) :
    Function.Bijective Λ.mulVec := by
  classical
  have hu := isUnit_of_neg_posDef hΛ
  exact ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- The square `Λ * Λ` of a symmetric real matrix `Λ` is symmetric. -/
theorem isSymm_sq_of_isSymm {Λ : Matrix n n ℝ} (hSymm : Λ.IsSymm) : (Λ * Λ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]

/-- If `Λ : Matrix n n ℝ` is symmetric and `-Λ` is positive definite, then `Λ * Λ` is positive
definite (used for the linearization `-Λ²` of the combinatorial Calabi flow). -/
theorem posDef_sq_of_isSymm_neg_posDef {Λ : Matrix n n ℝ}
    (hSymm : Λ.IsSymm) (hΛ : (-Λ).PosDef) : (Λ * Λ).PosDef := by
  classical
  have hinj : Function.Injective Λ.mulVec := (bijective_mulVec_of_neg_posDef hΛ).1
  have hpos : (Λᴴ * Λ).PosDef := Matrix.PosDef.conjTranspose_mul_self Λ hinj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq] using hpos

/-- Uniform positive Rayleigh lower bound on `EuclideanSpace ℝ n` for a positive definite real
matrix `A`. -/
theorem exists_rayleigh_pos_bound_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ u : EuclideanSpace ℝ n, c * ‖u‖ ^ 2 ≤ ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [Subsingleton.elim u 0]
    simp
  have hSne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let q : EuclideanSpace ℝ n → ℝ := fun u ↦ ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ
  have hq_eq : ∀ u : EuclideanSpace ℝ n, q u = ∑ i : n, (∑ j : n, A i j * u j) * u i :=
    fun u ↦ by
      simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hq_cont : Continuous q := by
    rw [show q = fun u : EuclideanSpace ℝ n ↦ ∑ i : n, (∑ j : n, A i j * u j) * u i from
      funext hq_eq]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine Continuous.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_) ?_
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) j)
    · exact PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
    hSne hq_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hofLp_ne : u₀.ofLp ≠ 0 := fun h ↦ hu₀_ne (WithLp.ofLp_injective 2 h)
  have hc_pos : 0 < q u₀ := by
    have hdot := hA.dotProduct_mulVec_pos hofLp_ne
    have hq_dot : q u₀ = star u₀.ofLp ⬝ᵥ (A *ᵥ u₀.ofLp) := by
      rw [hq_eq u₀]
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  refine ⟨q u₀, hc_pos, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : EuclideanSpace ℝ n := ‖u‖⁻¹ • u
  have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hnu.ne']
  have hqv : q u₀ ≤ q v := hmin hv_mem
  have hqv_scale : q v = (‖u‖ ^ 2)⁻¹ * q u := by
    simp only [hq_eq, v, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hqv_scale] at hqv
  have hnu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnu
  have hres : q u₀ * ‖u‖ ^ 2 ≤ q u := by
    calc
      q u₀ * ‖u‖ ^ 2 ≤ ((‖u‖ ^ 2)⁻¹ * q u) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqv hnu2.le
      _ = q u := by field_simp [hnu2.ne']
  simpa only [q] using hres

/-- Uniform negative Rayleigh upper bound on `EuclideanSpace ℝ n` when `(-Λ).PosDef`. -/
theorem exists_rayleigh_neg_bound_of_neg_posDef {Λ : Matrix n n ℝ} (hΛ : (-Λ).PosDef) :
    ∃ c > 0, ∀ u : EuclideanSpace ℝ n, ⟪WithLp.toLp 2 (Λ *ᵥ u.ofLp), u⟫_ℝ ≤ -c * ‖u‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := exists_rayleigh_pos_bound_of_posDef hΛ
  refine ⟨c, hc, fun u ↦ ?_⟩
  have hneg :
      ⟪WithLp.toLp 2 ((-Λ) *ᵥ u.ofLp), u⟫_ℝ = -⟪WithLp.toLp 2 (Λ *ᵥ u.ofLp), u⟫_ℝ := by
    simp only [Matrix.neg_mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hbound u]

end DiagDominant

/-! ### Coordinate Linear Functional and Derivative Injectivity -/

section CoordLinearForm

variable {V : Type*} [Fintype V]

/-- The continuous linear functional `h ↦ ∑ i, w i * h i` on `V → ℝ`. -/
def coordLinearForm (w : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i : V, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i

/-- Definitional expansion of `coordLinearForm`. -/
theorem coordLinearForm_def (w : V → ℝ) :
    coordLinearForm w =
      ∑ i : V, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i :=
  rfl

/-- Coordinatewise evaluation of `coordLinearForm`. -/
@[simp, grind =]
theorem coordLinearForm_apply (w h : V → ℝ) :
    coordLinearForm w h = ∑ i : V, w i * h i := by
  simp only [coordLinearForm_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- `coordLinearForm` of the zero weight vector is `0`. -/
@[simp, grind =]
theorem coordLinearForm_zero : coordLinearForm (0 : V → ℝ) = 0 := by
  ext h; simp

/-- `coordLinearForm` is additive in the weight vector. -/
theorem coordLinearForm_add (w₁ w₂ : V → ℝ) :
    coordLinearForm (w₁ + w₂) = coordLinearForm w₁ + coordLinearForm w₂ := by
  ext h; simp [add_mul, Finset.sum_add_distrib]

/-- `coordLinearForm` respects negation of the weight vector. -/
theorem coordLinearForm_neg (w : V → ℝ) :
    coordLinearForm (-w) = -coordLinearForm w := by
  ext h; simp [Finset.sum_neg_distrib]

/-- `coordLinearForm` respects subtraction of weight vectors. -/
theorem coordLinearForm_sub (w₁ w₂ : V → ℝ) :
    coordLinearForm (w₁ - w₂) = coordLinearForm w₁ - coordLinearForm w₂ := by
  ext h; simp [sub_mul, Finset.sum_sub_distrib]

/-- `coordLinearForm` respects scalar multiplication of the weight vector. -/
theorem coordLinearForm_smul (c : ℝ) (w : V → ℝ) :
    coordLinearForm (c • w) = c • coordLinearForm w := by
  ext h; simp [mul_assoc, Finset.mul_sum]

/-- `coordLinearForm : (V → ℝ) → ((V → ℝ) →L[ℝ] ℝ)` is injective. -/
theorem coordLinearForm_injective : Function.Injective (coordLinearForm (V := V)) := by
  classical
  intro w₁ w₂ h
  ext i
  have hi := congrArg (fun L : (V → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h
  simpa [Pi.single_apply] using hi

end CoordLinearForm

section Injectivity

/-- **Strict convexity implies strict monotonicity and injectivity of Fréchet derivatives**:
if `f : E → ℝ` is strictly convex on a convex set `Ω` and Fréchet differentiable at every point of
`Ω` with derivative `f' x`, then `0 < (f' y - f' x) (y - x)` for all distinct `x, y ∈ Ω`, and `f'`
is injective on `Ω`. -/
theorem strictConvexOn_fderiv_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hconv : Convex ℝ Ω) (hf : StrictConvexOn ℝ Ω f)
    (hf' : ∀ x ∈ Ω, HasFDerivAt f (f' x) x) :
    (∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → x ≠ y → 0 < (f' y - f' x) (y - x)) ∧ Set.InjOn f' Ω := by
  have hmono : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → x ≠ y → 0 < (f' y - f' x) (y - x) := by
    intro x hx y hy hne
    let A : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
    let g : ℝ → ℝ := f ∘ A
    have hA_inj : Function.Injective A := AffineMap.lineMap_injective ℝ hne
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ A ⁻¹' Ω := fun t ht ↦ by
      simpa [A, AffineMap.lineMap_apply_module] using
        hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hgs : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
      (hf.comp_affineMap_of_injective A hA_inj).subset hIcc (convex_Icc 0 1)
    have hderiv0 : HasDerivAt g (f' x (y - x)) 0 := by
      have hfx : HasFDerivAt f (f' x) (A 0) := by
        simpa only [A, AffineMap.lineMap_apply_zero] using hf' x hx
      exact hfx.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
    have hderiv1 : HasDerivAt g (f' y (y - x)) 1 := by
      have hfy : HasFDerivAt f (f' y) (A 1) := by
        simpa only [A, AffineMap.lineMap_apply_one] using hf' y hy
      exact hfy.comp_hasDerivAt 1 AffineMap.hasDerivAt_lineMap
    have hlt0 := hgs.lt_slope_of_hasDerivAt
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv0
    have hlt1 := hgs.slope_lt_of_hasDerivAt
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv1
    have hdiff : f' x (y - x) < f' y (y - x) := hlt0.trans hlt1
    simpa only [sub_apply, sub_pos] using hdiff
  refine ⟨hmono, fun x hx y hy heq ↦ ?_⟩
  by_contra hne
  have hlt := hmono hx hy hne
  rw [heq, sub_self, zero_apply] at hlt
  exact lt_irrefl 0 hlt

/-- **Gradient injectivity (inner-product form)**: on a convex set `Ω` in a real inner product
space, the gradient of a differentiable strictly convex function is injective on `Ω`. -/
theorem strictConvexOn_grad_injOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} {f : E → ℝ} {grad : E → E}
    (hconv : Convex ℝ Ω) (hf : StrictConvexOn ℝ Ω f)
    (hgrad : ∀ x ∈ Ω, HasGradientAt f (grad x) x) :
    Set.InjOn grad Ω := by
  have hfd : ∀ x ∈ Ω, HasFDerivAt f (InnerProductSpace.toDual ℝ E (grad x)) x :=
    fun x hx ↦ (hgrad x hx).hasFDerivAt
  have hinj := (strictConvexOn_fderiv_injOn hconv hf hfd).2
  intro x hx y hy hxy
  exact hinj hx hy (congrArg (InnerProductSpace.toDual ℝ E) hxy)

/-- **Coordinate-gradient injectivity (`V → ℝ` form)**: on a convex set `Ω ⊆ (V → ℝ)`, if `f` is
strictly convex on `Ω` and has Fréchet derivative `coordLinearForm (g x)` at every `x ∈ Ω`, then
`g` is injective on `Ω`. -/
theorem strictConvexOn_coordGrad_injOn {V : Type*} [Fintype V]
    {Ω : Set (V → ℝ)} {f : (V → ℝ) → ℝ} {g : (V → ℝ) → (V → ℝ)}
    (hconv : Convex ℝ Ω) (hf : StrictConvexOn ℝ Ω f)
    (hg : ∀ x ∈ Ω, HasFDerivAt f (coordLinearForm (g x)) x) :
    Set.InjOn g Ω := by
  have hinj := (strictConvexOn_fderiv_injOn hconv hf hg).2
  intro x hx y hy hxy
  exact hinj hx hy (congrArg coordLinearForm hxy)

end Injectivity

/-! ### Quartic Counterexample to Unconditional Smooth-Embedding of Gradients -/

section Counterexample

/-- The smooth strictly convex quartic potential `x ↦ (x 0) ^ 4` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quarticPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 4

/-- Definitional expansion of `quarticPotential`. -/
theorem quarticPotential_def :
    quarticPotential = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 4 := rfl

/-- Evaluation of `quarticPotential`. -/
@[simp, grind =]
theorem quarticPotential_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quarticPotential x = (x 0) ^ 4 := rfl

/-- `quarticPotential` vanishes at the origin. -/
theorem quarticPotential_zero : quarticPotential 0 = 0 := by simp

/-- The gradient `x ↦ (4 * (x 0) ^ 3)` of `quarticPotential` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quarticGrad (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![4 * (x 0) ^ 3]

/-- Definitional expansion of `quarticGrad`. -/
theorem quarticGrad_def :
    quarticGrad = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![4 * (x 0) ^ 3] := rfl

/-- Coordinatewise evaluation of `quarticGrad`. -/
@[simp, grind =]
theorem quarticGrad_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    quarticGrad x i = 4 * (x 0) ^ 3 := by
  fin_cases i; rfl

/-- `quarticGrad` vanishes at the origin. -/
@[simp, grind =]
theorem quarticGrad_zero : quarticGrad 0 = 0 := by
  ext i; simp

private noncomputable def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma coordZeroCLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coordZeroCLM x = x 0 := rfl

/-- **Quartic counterexample to unconditional smooth gradient embeddings**: `quarticPotential` is
`C^∞` and strictly convex on `Set.univ : Set (EuclideanSpace ℝ (Fin 1))`, with everywhere-defined
gradient `quarticGrad`, yet `fderiv ℝ quarticGrad 0` is singular (hence not injective) and no left
inverse of `quarticGrad` can be differentiable at `0`. -/
theorem quartic_counterexample_lem_analysis :
    IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ContDiff ℝ (⊤ : ℕ∞) quarticPotential ∧
      StrictConvexOn ℝ Set.univ quarticPotential ∧
      (∀ x, HasGradientAt quarticPotential (quarticGrad x) x) ∧
      ¬ Function.Injective (fderiv ℝ quarticGrad 0) ∧
      (∀ inv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ x, inv (quarticGrad x) = x) → ¬ DifferentiableAt ℝ inv 0) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) quarticPotential := by
    rw [show quarticPotential = fun x ↦ (coordZeroCLM x) ^ 4 from funext fun _ ↦ rfl]
    exact coordZeroCLM.contDiff.pow 4
  have hsc_1d : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
    refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) fun a b hab ↦ ?_
    have hda : deriv (fun t : ℝ ↦ t ^ 4) a = 4 * a ^ 3 := by
      simp
    have hdb : deriv (fun t : ℝ ↦ t ^ 4) b = 4 * b ^ 3 := by
      simp
    rw [hda, hdb]
    have hpow : a ^ 3 < b ^ 3 := (show Odd 3 by decide).strictMono_pow hab
    linarith
  have hsc : StrictConvexOn ℝ Set.univ quarticPotential := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hne0 : x 0 ≠ y 0 := fun h ↦ hxy (by ext i; fin_cases i; exact h)
    simpa [quarticPotential_apply, smul_eq_mul] using
      hsc_1d.2 (mem_univ _) (mem_univ _) hne0 ha hb hab
  have hgrad : ∀ x, HasGradientAt quarticPotential (quarticGrad x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt quarticPotential ((4 * (x 0) ^ 3) • coordZeroCLM) x := by
      have hpow := (coordZeroCLM.hasFDerivAt (x := x)).pow 4
      refine hpow.congr_fderiv ?_
      ext v
      simp [coordZeroCLM_apply]
    convert hfd using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one, quarticGrad_apply, smul_apply, coordZeroCLM_apply,
      smul_eq_mul, mul_comm]
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp [e₀] at h0
  have hgrad_eq : quarticGrad = fun x ↦ (4 * (coordZeroCLM x) ^ 3) • e₀ := by
    ext x i
    fin_cases i
    simp [e₀, coordZeroCLM_apply]
  have hfderiv0 :
      HasFDerivAt quarticGrad (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hgrad_eq]
    have hscal : HasFDerivAt (fun x ↦ 4 * (coordZeroCLM x) ^ 3)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
      have hp := ((coordZeroCLM.hasFDerivAt (x := 0)).pow 3).const_mul 4
      refine hp.congr_fderiv ?_
      ext v
      simp [coordZeroCLM_apply]
    simpa using hscal.smul_const e₀
  have hfd_zero : fderiv ℝ quarticGrad 0 = 0 := hfderiv0.fderiv
  have hnot_inj : ¬ Function.Injective (fderiv ℝ quarticGrad 0) := by
    intro hinj
    have h0 : fderiv ℝ quarticGrad 0 e₀ = fderiv ℝ quarticGrad 0 0 := by simp [hfd_zero]
    exact he₀_ne (hinj h0)
  have hno_inv : ∀ inv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      (∀ x, inv (quarticGrad x) = x) → ¬ DifferentiableAt ℝ inv 0 := by
    intro inv hleft hdiff
    have hdiff_at_g0 : DifferentiableAt ℝ inv (quarticGrad 0) := by
      simpa [quarticGrad_zero] using hdiff
    have hcomp :
        HasFDerivAt (inv ∘ quarticGrad) ((fderiv ℝ inv 0).comp (fderiv ℝ quarticGrad 0)) 0 := by
      rw [hfd_zero]
      simpa [quarticGrad_zero] using hdiff_at_g0.hasFDerivAt.comp 0 hfderiv0
    have hid : (inv ∘ quarticGrad) = id := funext hleft
    rw [hid, hfd_zero, ContinuousLinearMap.comp_zero] at hcomp
    have hid_eq := hcomp.unique (hasFDerivAt_id 0)
    have h0 := congrArg
      (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦ L e₀) hid_eq
    simp only [zero_apply, ContinuousLinearMap.id_apply] at h0
    exact he₀_ne h0.symm
  exact ⟨isOpen_univ, convex_univ, hsmooth, hsc, hgrad, hnot_inj, hno_inv⟩

end Counterexample

/-! ### Sharp Repaired Open Embedding and Hessian Strict Convexity -/

section SmoothOpenEmbedding

private lemma isOpen_image_of_contDiffOn_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω U : Set E} {g : E → E} {e : E → (E ≃L[ℝ] E)}
    (hΩ : IsOpen Ω) (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g Ω)
    (he : ∀ x ∈ Ω, HasFDerivAt g (e x : E →L[ℝ] E) x)
    (hU_sub : U ⊆ Ω) (hU : IsOpen U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxU, rfl⟩
  have hxΩ : x ∈ Ω := hU_sub hxU
  have he_fd : ((e x : E ≃L[ℝ] E) : E →L[ℝ] E) = fderiv ℝ g x := (he x hxΩ).fderiv.symm
  obtain ⟨Θ, hΘ, hxΘ, _, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_smooth hΩ hxΩ (by norm_num) he_fd
  have hx_dom : x ∈ Θ.source ∩ U := ⟨hxΘ, hxU⟩
  have hopen_dom : IsOpen (Θ.source ∩ U) := Θ.open_source.inter hU
  have hopen_img : IsOpen (Θ '' (Θ.source ∩ U)) :=
    Θ.isOpen_image_of_subset_source hopen_dom Set.inter_subset_left
  refine Filter.mem_of_superset (hopen_img.mem_nhds ⟨x, hx_dom, by rw [hΘ]⟩) ?_
  rintro z ⟨w, ⟨_, hwU⟩, rfl⟩
  rw [hΘ]
  exact ⟨w, hwU, rfl⟩

/-- **Global smooth open-embedding theorem from pointwise linear-equivalence derivatives**:
if `g : E → E` is `C^∞` and injective on an open set `Ω` in a real Banach space and its Fréchet
derivative at every `x ∈ Ω` is a continuous linear equivalence, then `g '' Ω` is open,
`Ω.domRestrict g` is an open embedding, and `g` admits a `C^∞` inverse on `g '' Ω`. -/
theorem smooth_openEmbedding_of_injOn_bijective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set E} {g : E → E} {e : E → (E ≃L[ℝ] E)}
    (hΩ : IsOpen Ω) (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) (hg_inj : Set.InjOn g Ω)
    (he : ∀ x ∈ Ω, HasFDerivAt g (e x : E →L[ℝ] E) x) :
    IsOpen (g '' Ω) ∧
      Topology.IsOpenEmbedding (Ω.domRestrict g) ∧
      ∃ gInv : E → E, ContDiffOn ℝ (⊤ : ℕ∞) gInv (g '' Ω) ∧
        (∀ x ∈ Ω, gInv (g x) = x) ∧
        (∀ y ∈ g '' Ω, gInv y ∈ Ω ∧ g (gInv y) = y) := by
  have hopen_img : IsOpen (g '' Ω) :=
    isOpen_image_of_contDiffOn_equiv hΩ hg_smooth he Subset.rfl hΩ
  have hcont_res : Continuous (Ω.domRestrict g) := hg_smooth.continuousOn.domRestrict
  have hinj_res : Function.Injective (Ω.domRestrict g) := Set.injOn_iff_injective.mp hg_inj
  have hopenMap_res : IsOpenMap (Ω.domRestrict g) := by
    intro U hU
    have hU_sub : Subtype.val '' U ⊆ Ω := Subtype.coe_image_subset Ω U
    have hU_open : IsOpen (Subtype.val '' U) := hΩ.isOpenMap_subtype_val U hU
    have himg : Ω.domRestrict g '' U = g '' (Subtype.val '' U) := by
      ext y
      simp only [Set.mem_image, Set.domRestrict_apply, Subtype.exists]
      exact ⟨fun ⟨a, ha, haU, hga⟩ ↦ ⟨a, ⟨a, ha, haU, rfl⟩, hga⟩,
        fun ⟨a, ⟨b, hb, hbU, hba⟩, hga⟩ ↦ ⟨b, hb, hbU, hba ▸ hga⟩⟩
    rw [himg]
    exact isOpen_image_of_contDiffOn_equiv hΩ hg_smooth he hU_sub hU_open
  have hopenEmb : Topology.IsOpenEmbedding (Ω.domRestrict g) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont_res hinj_res hopenMap_res
  classical
  let gInv : E → E := fun y ↦ if hy : y ∈ g '' Ω then Classical.choose hy else 0
  have hgInv_mem : ∀ y ∈ g '' Ω, gInv y ∈ Ω ∧ g (gInv y) = y := fun y hy ↦ by
    simp only [gInv, hy, ↓reduceDIte]
    exact Classical.choose_spec hy
  have hgInv_left : ∀ x ∈ Ω, gInv (g x) = x := fun x hx ↦ by
    have hy : g x ∈ g '' Ω := ⟨x, hx, rfl⟩
    have hspec := hgInv_mem (g x) hy
    exact hg_inj hspec.1 hx hspec.2
  have hgInv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) gInv (g '' Ω) := by
    intro y hy
    rcases hy with ⟨x, hxΩ, rfl⟩
    have he_fd : ((e x : E ≃L[ℝ] E) : E →L[ℝ] E) = fderiv ℝ g x := (he x hxΩ).fderiv.symm
    obtain ⟨Θ, hΘ, hxΘ, hΘΩ, hΘ_symm⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_smooth hΩ hxΩ (by norm_num) he_fd
    have hgx_tgt : g x ∈ Θ.target := by
      rw [← hΘ]
      exact Θ.map_source hxΘ
    have hev : gInv =ᶠ[𝓝 (g x)] Θ.symm := by
      refine Filter.eventually_of_mem (Θ.open_target.mem_nhds hgx_tgt) fun z hz ↦ ?_
      have hzs : Θ.symm z ∈ Ω := hΘΩ (Θ.map_target hz)
      have hgz : g (Θ.symm z) = z := by
        rw [← hΘ]
        exact Θ.right_inv hz
      calc
        gInv z = gInv (g (Θ.symm z)) := by rw [hgz]
        _ = Θ.symm z := hgInv_left _ hzs
    exact ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hgx_tgt)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  exact ⟨hopen_img, hopenEmb, gInv, hgInv_smooth, hgInv_left, hgInv_mem⟩

/-- **Local inverse ball lemma**: under the hypotheses of
`smooth_openEmbedding_of_injOn_bijective_fderiv`, for any `xbar ∈ Ω` and `δ_r > 0`, there exists
`δ_g > 0` such that `x ∈ Ω` and `‖g x - g xbar‖ < δ_g` imply `‖x - xbar‖ < δ_r`. -/
theorem exists_ball_image_preimage_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} {g : E → E} {e : E → (E ≃L[ℝ] E)}
    (hΩ : IsOpen Ω) (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) (hg_inj : Set.InjOn g Ω)
    (he : ∀ x ∈ Ω, HasFDerivAt g (e x : E →L[ℝ] E) x)
    {xbar : E} (hxbar : xbar ∈ Ω) {δ_r : ℝ} (hδ_r : 0 < δ_r) :
    ∃ δ_g > 0, ∀ x ∈ Ω, ‖g x - g xbar‖ < δ_g → ‖x - xbar‖ < δ_r := by
  obtain ⟨hopen_img, _, gInv, hgInv_smooth, hgInv_left, _⟩ :=
    smooth_openEmbedding_of_injOn_bijective_fderiv hΩ hg_smooth hg_inj he
  have hcont : ContinuousAt gInv (g xbar) :=
    (hgInv_smooth.continuousOn).continuousAt (hopen_img.mem_nhds ⟨xbar, hxbar, rfl⟩)
  obtain ⟨δ_g, hδ_g, hball⟩ := Metric.continuousAt_iff.mp hcont δ_r hδ_r
  refine ⟨δ_g, hδ_g, fun x hx hlt ↦ ?_⟩
  have hdist : dist (g x) (g xbar) < δ_g := by simpa only [dist_eq_norm] using hlt
  have hres := hball hdist
  simpa only [dist_eq_norm, hgInv_left x hx, hgInv_left xbar hxbar] using hres

/-- Coordinate-free strict convexity from positive-definite second derivative on a convex set. -/
theorem strictConvexOn_of_hasFDerivAt2_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hconv : Convex ℝ Ω) (hf' : ∀ x ∈ Ω, HasFDerivAt f (f' x) x)
    (hH : ∀ x ∈ Ω, HasFDerivAt f' (H x) x)
    (hpos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < H x v v) :
    StrictConvexOn ℝ Ω f := by
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let A : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let φ : ℝ → ℝ := f ∘ A
  let v : E := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hA_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t ∈ Ω := fun t ht ↦ by
    simpa [A, AffineMap.lineMap_apply_module] using
      hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (f' (A t) v) t := fun t ht ↦
    (hf' (A t) (hA_mem t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hslope_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f' (A s) v) (H (A t) v v) t := fun t ht ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hH (A t) (hA_mem t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)
  have hslope_mono : StrictMonoOn (fun s : ℝ ↦ f' (A s) v) (Set.Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun t ht ↦ (hslope_deriv t (Ioo_subset_Icc_self ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hslope_deriv t (Ioo_subset_Icc_self ht)).deriv]
    exact hpos (A t) (hA_mem t (Ioo_subset_Icc_self ht)) v hv_ne
  have hderiv_mono : StrictMonoOn (deriv φ) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro s hs t ht hst
    rw [(hφ_deriv s (Ioo_subset_Icc_self hs)).deriv,
      (hφ_deriv t (Ioo_subset_Icc_self ht)).deriv]
    exact hslope_mono hs ht hst
  have hsc_φ : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    hderiv_mono.strictConvexOn_of_deriv (convex_Icc 0 1) hφ_cont
  simpa [φ, A, AffineMap.lineMap_apply_module, show a = 1 - b by linarith, smul_eq_mul] using
    hsc_φ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab

/-- Strict convexity on a convex set `Ω ⊆ (V → ℝ)` from coordinatewise positive-definite
Hessian of the gradient `g`. -/
theorem strictConvexOn_of_hessian_posDef {V : Type*} [Fintype V]
    {Ω : Set (V → ℝ)} {f : (V → ℝ) → ℝ} {g : (V → ℝ) → (V → ℝ)}
    {H : (V → ℝ) → (V → ℝ) →L[ℝ] (V → ℝ)}
    (hconv : Convex ℝ Ω) (hf : ∀ x ∈ Ω, HasFDerivAt f (coordLinearForm (g x)) x)
    (hg : ∀ x ∈ Ω, HasFDerivAt g (H x) x)
    (hpos : ∀ x ∈ Ω, ∀ v : V → ℝ, v ≠ 0 → 0 < ∑ i : V, v i * H x v i) :
    StrictConvexOn ℝ Ω f := by
  let Lcoord : (V → ℝ) →L[ℝ] ((V → ℝ) →L[ℝ] ℝ) :=
    ∑ i : V, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)
  have hLcoord_apply : ∀ w : V → ℝ, Lcoord w = coordLinearForm w := fun w ↦ by
    ext h
    simp [Lcoord, coordLinearForm_apply, ContinuousLinearMap.smulRight_apply]
  have hf'_deriv : ∀ x ∈ Ω, HasFDerivAt (fun z ↦ coordLinearForm (g z)) (Lcoord.comp (H x)) x :=
    fun x hx ↦ by
      have hfun : (fun z ↦ coordLinearForm (g z)) = Lcoord ∘ g :=
        funext fun z ↦ (hLcoord_apply (g z)).symm
      rw [hfun]
      exact Lcoord.hasFDerivAt.comp x (hg x hx)
  refine strictConvexOn_of_hasFDerivAt2_pos hconv hf hf'_deriv fun x hx v hv ↦ ?_
  simpa [ContinuousLinearMap.comp_apply, hLcoord_apply, coordLinearForm_apply, mul_comm] using
    hpos x hx v hv

/-- Strict convexity on a convex set `Ω ⊆ (V → ℝ)` when the gradient `g` has a positive-definite
Jacobian matrix `M x : Matrix V V ℝ` at every `x ∈ Ω`. -/
theorem strictConvexOn_of_matrix_hessian_posDef {V : Type*} [Fintype V]
    {Ω : Set (V → ℝ)} {f : (V → ℝ) → ℝ} {g : (V → ℝ) → (V → ℝ)}
    {M : (V → ℝ) → Matrix V V ℝ}
    (hconv : Convex ℝ Ω) (hf : ∀ x ∈ Ω, HasFDerivAt f (coordLinearForm (g x)) x)
    (hg : ∀ x ∈ Ω, HasFDerivAt g (M x).mulVecLin.toContinuousLinearMap x)
    (hpos : ∀ x ∈ Ω, (M x).PosDef) :
    StrictConvexOn ℝ Ω f := by
  refine strictConvexOn_of_hessian_posDef hconv hf hg fun x hx v hv ↦ ?_
  have hdot := (hpos x hx).dotProduct_mulVec_pos hv
  simpa only [dotProduct, star_trivial, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hdot

/-- Strict convexity on a convex set `Ω` in a real inner product space from positive-definite
Hessian of the gradient `grad`. -/
theorem strictConvexOn_of_inner_hessian_posDef {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {f : E → ℝ} {grad : E → E}
    {H : E → E →L[ℝ] E} (hconv : Convex ℝ Ω) (hf : ∀ x ∈ Ω, HasGradientAt f (grad x) x)
    (hgrad : ∀ x ∈ Ω, HasFDerivAt grad (H x) x)
    (hpos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪v, H x v⟫_ℝ) :
    StrictConvexOn ℝ Ω f := by
  let toDualCLM : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : ∀ x ∈ Ω, HasFDerivAt f (toDualCLM (grad x)) x := fun x hx ↦
    (hf x hx).hasFDerivAt
  have hfd2 : ∀ x ∈ Ω, HasFDerivAt (fun z ↦ toDualCLM (grad z)) (toDualCLM.comp (H x)) x :=
    fun x hx ↦ toDualCLM.hasFDerivAt.comp x (hgrad x hx)
  refine strictConvexOn_of_hasFDerivAt2_pos hconv hfd hfd2 fun x hx v hv ↦ ?_
  change 0 < (InnerProductSpace.toDual ℝ E (H x v)) v
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact hpos x hx v hv

/-- **Smooth open embedding of the gradient under nonsingular Hessian**: on an open convex set `Ω`
in a finite-dimensional real inner product space, if `f` is `C^∞` and strictly convex on `Ω`, with
gradient `grad` whose Fréchet derivative is injective at every point of `Ω`, then `grad` is an open
embedding on `Ω` with `C^∞` inverse on the open set `grad '' Ω`. -/
theorem smooth_openEmbedding_grad_of_nonsingular_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → ℝ} {grad : E → E}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hsc : StrictConvexOn ℝ Ω f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) (hgrad : ∀ x ∈ Ω, HasGradientAt f (grad x) x)
    (hinv : ∀ x ∈ Ω, Function.Injective (fderiv ℝ grad x)) :
    Set.InjOn grad Ω ∧
      IsOpen (grad '' Ω) ∧
      Topology.IsOpenEmbedding (Ω.domRestrict grad) ∧
      ∃ gradInv : E → E, ContDiffOn ℝ (⊤ : ℕ∞) gradInv (grad '' Ω) ∧
        (∀ x ∈ Ω, gradInv (grad x) = x) ∧
        (∀ y ∈ grad '' Ω, gradInv y ∈ Ω ∧ grad (gradInv y) = y) := by
  have hinj : Set.InjOn grad Ω := strictConvexOn_grad_injOn hconv hsc hgrad
  have hfd_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) Ω := fun x hx ↦
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  let dualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_smooth : ContDiffOn ℝ (⊤ : ℕ∞) grad Ω := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ dualInv (fderiv ℝ f x)) Ω :=
      dualInv.contDiff.comp_contDiffOn hfd_smooth
    refine hcomp.congr fun x hx ↦ ?_
    have hfx : fderiv ℝ f x = InnerProductSpace.toDual ℝ E (grad x) :=
      (hgrad x hx).hasFDerivAt.fderiv
    simp [dualInv, hfx]
  classical
  let e : E → (E ≃L[ℝ] E) := fun x ↦
    if hx : x ∈ Ω then
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ grad x).toLinearMap
        (hinv x hx)).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ E
  have he : ∀ x ∈ Ω, HasFDerivAt grad (e x : E →L[ℝ] E) x := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ grad x :=
      (hgrad_smooth.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hcoe : ((e x : E ≃L[ℝ] E) : E →L[ℝ] E) = fderiv ℝ grad x := by
      ext v
      simp [e, hx]
    rw [hcoe]
    exact hdiff.hasFDerivAt
  obtain ⟨hopen, hEmb, gInv, hgInv_smooth, hgInv_left, hgInv_mem⟩ :=
    smooth_openEmbedding_of_injOn_bijective_fderiv hΩ hgrad_smooth hinj he
  exact ⟨hinj, hopen, hEmb, gInv, hgInv_smooth, hgInv_left, hgInv_mem⟩

/-- **Smooth open embedding of the gradient under positive-definite Hessian**: on an open convex
set `Ω` in a finite-dimensional real inner product space, if `f` is `C^∞` on `Ω` with gradient
`grad` whose derivative `H x` satisfies `0 < ⟪v, H x v⟫_ℝ` for all `x ∈ Ω` and `v ≠ 0`, then `f` is
strictly convex on `Ω`, `grad` is injective on `Ω`, `grad '' Ω` is open, `Ω.domRestrict grad` is
an open embedding, and `grad` admits a `C^∞` inverse on `grad '' Ω`. -/
theorem smooth_openEmbedding_grad_of_hessian_posDef {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → ℝ} {grad : E → E} {H : E → E →L[ℝ] E}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    (hgrad : ∀ x ∈ Ω, HasGradientAt f (grad x) x)
    (hH : ∀ x ∈ Ω, HasFDerivAt grad (H x) x)
    (hpos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪v, H x v⟫_ℝ) :
    StrictConvexOn ℝ Ω f ∧
      Set.InjOn grad Ω ∧
      IsOpen (grad '' Ω) ∧
      Topology.IsOpenEmbedding (Ω.domRestrict grad) ∧
      ∃ gradInv : E → E, ContDiffOn ℝ (⊤ : ℕ∞) gradInv (grad '' Ω) ∧
        (∀ x ∈ Ω, gradInv (grad x) = x) ∧
        (∀ y ∈ grad '' Ω, gradInv y ∈ Ω ∧ grad (gradInv y) = y) := by
  have hsc : StrictConvexOn ℝ Ω f := strictConvexOn_of_inner_hessian_posDef hconv hgrad hH hpos
  have hinv : ∀ x ∈ Ω, Function.Injective (fderiv ℝ grad x) := fun x hx ↦ by
    rw [(hH x hx).fderiv]
    intro u w huw
    by_contra hne
    have h0 : H x (u - w) = 0 := by simp [map_sub, huw]
    have hlt := hpos x hx (u - w) (sub_ne_zero.mpr hne)
    rw [h0, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨hsc, smooth_openEmbedding_grad_of_nonsingular_hessian hΩ hconv hsc hf hgrad hinv⟩

end SmoothOpenEmbedding

/-! ### Poincaré Line-Integral Potential, Sublevel Coercivity, and ODE Equilibrium Lemmas -/

section LineIntegralPotential

variable {V : Type*} [Fintype V]

/-- **Poincaré line-integral potential**: for `F : (V → ℝ) → (V → ℝ)` and basepoint `x₀`,
`lineIntegralPotential F x₀ x` is the integral along `(1 - s) • x₀ + s • x` from `0` to `1`. -/
noncomputable def lineIntegralPotential (F : (V → ℝ) → (V → ℝ)) (x₀ x : V → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∑ i : V, F ((1 - s) • x₀ + s • x) i * (x i - x₀ i)

/-- Definitional expansion of `lineIntegralPotential`. -/
theorem lineIntegralPotential_def (F : (V → ℝ) → (V → ℝ)) (x₀ x : V → ℝ) :
    lineIntegralPotential F x₀ x =
      ∫ s in (0 : ℝ)..1, ∑ i : V, F ((1 - s) • x₀ + s • x) i * (x i - x₀ i) :=
  rfl

/-- `lineIntegralPotential F x₀` vanishes at the basepoint `x₀`. -/
@[simp, grind =]
theorem lineIntegralPotential_self (F : (V → ℝ) → (V → ℝ)) (x₀ : V → ℝ) :
    lineIntegralPotential F x₀ x₀ = 0 := by
  simp [lineIntegralPotential_def]

private noncomputable def lineIntegrand (F : (V → ℝ) → (V → ℝ)) (x₀ y : V → ℝ) (s : ℝ) : ℝ :=
  ∑ i : V, F ((1 - s) • x₀ + s • y) i * (y i - x₀ i)

private lemma contDiffOn_lineIntegrand {Ω : Set (V → ℝ)} {F : (V → ℝ) → (V → ℝ)} {x₀ : V → ℝ}
    {n : ℕ∞} (hconv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω) (hF : ContDiffOn ℝ n F Ω) :
    ContDiffOn ℝ n (lineIntegrand F x₀).uncurry (Ω ×ˢ Set.Icc (0 : ℝ) 1) := by
  let aff : (V → ℝ) × ℝ → (V → ℝ) := fun p ↦ (1 - p.2) • x₀ + p.2 • p.1
  have haff_smooth : ContDiff ℝ n aff :=
    ((contDiff_const.sub contDiff_snd).smul contDiff_const).add (contDiff_snd.smul contDiff_fst)
  have haff_maps : MapsTo aff (Ω ×ˢ Set.Icc (0 : ℝ) 1) Ω := fun p hp ↦
    hconv hx₀ hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (sub_add_cancel 1 p.2)
  have hF_comp : ContDiffOn ℝ n (fun p : (V → ℝ) × ℝ ↦ F (aff p)) (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
    hF.comp haff_smooth.contDiffOn haff_maps
  have hsum : ContDiffOn ℝ n
      (fun p : (V → ℝ) × ℝ ↦ ∑ i : V, F (aff p) i * (p.1 i - x₀ i))
      (Ω ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hFi : ContDiffOn ℝ n (fun p : (V → ℝ) × ℝ ↦ F (aff p) i) (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).contDiff.comp_contDiffOn hF_comp
    have hcoord : ContDiff ℝ n (fun p : (V → ℝ) × ℝ ↦ p.1 i - x₀ i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).contDiff.comp contDiff_fst).sub
        contDiff_const
    exact hFi.mul hcoord.contDiffOn
  exact hsum

/-- `lineIntegralPotential F x₀` is `C^n` on an open convex set `Ω ∋ x₀` whenever `F` is `C^n` on
`Ω` (for any `n : ℕ∞`). -/
theorem contDiffOn_lineIntegralPotential {Ω : Set (V → ℝ)} {F : (V → ℝ) → (V → ℝ)} {x₀ : V → ℝ}
    {n : ℕ∞} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω) (hF : ContDiffOn ℝ n F Ω) :
    ContDiffOn ℝ n (lineIntegralPotential F x₀) Ω := by
  have heq : lineIntegralPotential F x₀ =
      fun x ↦ ∫ s in Set.Ioc (0 : ℝ) 1, lineIntegrand F x₀ x s := by
    ext x
    rw [lineIntegralPotential_def, intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [heq]
  exact (contDiffOn_lineIntegrand hconv hx₀ hF).parametric_integral hΩ isCompact_Icc
    Ioc_subset_Icc_self (by simp [Real.volume_Ioc])

/-- **Poincaré potential theorem (coordinate-free symmetric Fréchet derivative form)**: on an open
convex set `Ω ∋ x₀`, if `F` is `C¹` on `Ω` and `fderiv ℝ F z` is symmetric with respect to the
Euclidean coordinate pairing at every `z ∈ Ω`, then `lineIntegralPotential F x₀` has Fréchet
derivative `coordLinearForm (F x)` at every `x ∈ Ω`. -/
theorem hasFDerivAt_lineIntegralPotential_of_symm {Ω : Set (V → ℝ)} {F : (V → ℝ) → (V → ℝ)}
    {x₀ : V → ℝ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω)
    (hsymm : ∀ z ∈ Ω, ∀ u v : V → ℝ,
      ∑ i : V, u i * fderiv ℝ F z v i = ∑ i : V, v i * fderiv ℝ F z u i)
    {x : V → ℝ} (hx : x ∈ Ω) :
    HasFDerivAt (lineIntegralPotential F x₀) (coordLinearForm (F x)) x := by
  have hf_eq : lineIntegralPotential F x₀ =
      fun y ↦ ∫ s in Set.Ioc (0 : ℝ) 1, lineIntegrand F x₀ y s := by
    ext y
    rw [lineIntegralPotential_def, intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hF_ci : ContDiffOn ℝ 1 (lineIntegrand F x₀).uncurry (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
    contDiffOn_lineIntegrand hconv hx₀ hF
  have hf_int : HasFDerivAt (fun y ↦ ∫ s in Set.Ioc (0 : ℝ) 1, lineIntegrand F x₀ y s)
      (∫ s in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x) x :=
    hasFDerivAt_integral_of_contDiffOn (hΩ.mem_nhds hx) isCompact_Icc (by simp [Real.volume_Ioc])
      Ioc_subset_Icc_self hF_ci
  rw [hf_eq]
  convert hf_int using 1
  ext h
  let γ : ℝ → (V → ℝ) := fun s ↦ (1 - s) • x₀ + s • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Ω := fun s hs ↦
    hconv hx₀ hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x - x₀) s := fun s ↦ by
    have hs1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x₀) ((-1 : ℝ) • x₀) s :=
      ((hasDerivAt_id s).const_sub 1).smul_const x₀
    have hs2 : HasDerivAt (fun t : ℝ ↦ t • x) ((1 : ℝ) • x) s := (hasDerivAt_id s).smul_const x
    refine (hs1.add hs2).congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  let L : ℝ → (V → ℝ) →L[ℝ] ℝ := fun s ↦
    ∑ i : V,
      (F (γ s) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i +
        (x i - x₀ i) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
            ((fderiv ℝ F (γ s)).comp (s • ContinuousLinearMap.id ℝ (V → ℝ)))))
  have hL_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x = L s := by
    intro s hs
    have hF_diff : DifferentiableAt ℝ F (γ s) :=
      ((hF.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hγ_mem s hs)))
    have haff_s : HasFDerivAt (fun y : V → ℝ ↦ (1 - s) • x₀ + s • y)
        (s • ContinuousLinearMap.id ℝ (V → ℝ)) x :=
      ((hasFDerivAt_id x).const_smul s).const_add ((1 - s) • x₀)
    have hcomp_s : HasFDerivAt (fun y ↦ F ((1 - s) • x₀ + s • y))
        ((fderiv ℝ F (γ s)).comp (s • ContinuousLinearMap.id ℝ (V → ℝ))) x :=
      hF_diff.hasFDerivAt.comp x haff_s
    have hterm : ∀ i : V,
        HasFDerivAt (fun y ↦ F ((1 - s) • x₀ + s • y) i * (y i - x₀ i))
          (F (γ s) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i +
            (x i - x₀ i) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
                ((fderiv ℝ F (γ s)).comp (s • ContinuousLinearMap.id ℝ (V → ℝ))))) x := by
      intro i
      have hFi :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp x hcomp_s
      have hyi :
          HasFDerivAt (fun y : V → ℝ ↦ y i - x₀ i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.sub_const _
      exact (hFi.mul hyi).congr_fderiv (by ext v; simp [γ])
    have hsum_deriv : HasFDerivAt (fun y ↦ lineIntegrand F x₀ y s) (L s) x :=
      HasFDerivAt.fun_sum fun i _ ↦ hterm i
    exact hsum_deriv.fderiv
  have hfdF_cont : ContinuousOn (fderiv ℝ F) Ω := fun z hz ↦
    ((hF.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hFγ_cont : ContinuousOn (fun s ↦ F (γ s)) (Set.Icc (0 : ℝ) 1) :=
    hF.continuousOn.comp hγ_cont.continuousOn hγ_mem
  have hfdFγ_cont : ContinuousOn (fun s ↦ fderiv ℝ F (γ s)) (Set.Icc (0 : ℝ) 1) :=
    hfdF_cont.comp hγ_cont.continuousOn hγ_mem
  have hL_cont : ContinuousOn L (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.add ?_ ?_
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
        i).continuous.comp_continuousOn hFγ_cont).smul continuousOn_const
    · have hcomp_cont : ContinuousOn
          (fun s ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
            ((fderiv ℝ F (γ s)).comp (s • ContinuousLinearMap.id ℝ (V → ℝ)))))
          (Set.Icc (0 : ℝ) 1) := by
        have hcomp_eq : ∀ s : ℝ,
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
              ((fderiv ℝ F (γ s)).comp (s • ContinuousLinearMap.id ℝ (V → ℝ)))) =
              s • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
                (fderiv ℝ F (γ s))) := fun s ↦ by
          ext v; simp
        simp_rw [hcomp_eq]
        have hproj_comp : ContinuousOn
            (fun s ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
              (fderiv ℝ F (γ s))) (Set.Icc (0 : ℝ) 1) :=
          (ContinuousLinearMap.compL ℝ (V → ℝ) (V → ℝ) ℝ
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)).continuous.comp_continuousOn
            hfdFγ_cont
        exact continuousOn_id.smul hproj_comp
      exact hcomp_cont.const_smul (x i - x₀ i)
  have hcont_fd : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x)
      (Set.Icc (0 : ℝ) 1) :=
    hL_cont.congr fun s hs ↦ hL_eq s hs
  have hInt : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x)
      MeasureTheory.volume 0 1 :=
    hcont_fd.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ContinuousLinearMap.intervalIntegral_apply hInt h]
  have hf_val : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x h =
        ∑ i : V, h i * (F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i) := by
    intro s hs
    rw [hL_eq s hs]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    rw [Finset.sum_add_distrib]
    have hsym_s :
        (∑ i : V, (x i - x₀ i) * (s * fderiv ℝ F (γ s) h i)) =
          ∑ i : V, h i * (s * fderiv ℝ F (γ s) (x - x₀) i) := by
      calc
        ∑ i : V, (x i - x₀ i) * (s * fderiv ℝ F (γ s) h i)
            = s * ∑ i : V, (x - x₀) i * fderiv ℝ F (γ s) h i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Pi.sub_apply]
                ring
        _ = s * ∑ i : V, h i * fderiv ℝ F (γ s) (x - x₀) i := by
              rw [hsymm (γ s) (hγ_mem s hs) (x - x₀) h]
        _ = ∑ i : V, h i * (s * fderiv ℝ F (γ s) (x - x₀) i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsym_s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let Φ : ℝ → ℝ := fun s ↦ ∑ i : V, h i * (s * F (γ s) i)
  have hΦ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Φ (∑ i : V, h i * (F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hF_diff : DifferentiableAt ℝ F (γ s) :=
      ((hF.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hγ_mem s hs)))
    have hFγ : HasDerivAt (fun t ↦ F (γ t)) (fderiv ℝ F (γ s) (x - x₀)) s :=
      hF_diff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hFi : HasDerivAt (fun t ↦ F (γ t) i) (fderiv ℝ F (γ s) (x - x₀) i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hFγ
    have hmul : HasDerivAt (fun t : ℝ ↦ t * F (γ t) i)
        (1 * F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i) s :=
      (hasDerivAt_id s).mul hFi
    simpa [one_mul] using hmul.const_mul (h i)
  have hcont_fd_h : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x h)
      (Set.Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn hcont_fd
  have hcont_Φ' : ContinuousOn
      (fun s ↦ ∑ i : V, h i * (F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i))
      (Set.Icc (0 : ℝ) 1) :=
    hcont_fd_h.congr fun s hs ↦ (hf_val s hs).symm
  have hΦ_int : IntervalIntegrable
      (fun s ↦ ∑ i : V, h i * (F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i))
      MeasureTheory.volume 0 1 :=
    hcont_Φ'.intervalIntegrable_of_Icc zero_le_one
  have hcongr :
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun y ↦ lineIntegrand F x₀ y s) x h =
        ∫ s in (0 : ℝ)..1, ∑ i : V, h i * (F (γ s) i + s * fderiv ℝ F (γ s) (x - x₀) i) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact hf_val s hs
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hΦ_int]
  simp only [Φ, γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero, one_mul, zero_mul,
    mul_zero, Finset.sum_const_zero, coordLinearForm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Poincaré potential theorem (symmetric matrix Jacobian form)**: on an open convex set
`Ω ∋ x₀`, if `F` is `C¹` on `Ω` and has symmetric Jacobian matrix `J z` (`(J z).IsSymm`) at every
`z ∈ Ω`, then `lineIntegralPotential F x₀` has Fréchet derivative `coordLinearForm (F x)` at every
`x ∈ Ω`. -/
theorem hasFDerivAt_lineIntegralPotential {Ω : Set (V → ℝ)} {F : (V → ℝ) → (V → ℝ)}
    {x₀ : V → ℝ} {J : (V → ℝ) → Matrix V V ℝ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hJ : ∀ z ∈ Ω, (J z).IsSymm ∧ HasFDerivAt F (J z).mulVecLin.toContinuousLinearMap z)
    {x : V → ℝ} (hx : x ∈ Ω) :
    HasFDerivAt (lineIntegralPotential F x₀) (coordLinearForm (F x)) x := by
  refine hasFDerivAt_lineIntegralPotential_of_symm hΩ hconv hx₀ hF (fun z hz u v ↦ ?_) hx
  have hfd : fderiv ℝ F z = (J z).mulVecLin.toContinuousLinearMap := (hJ z hz).2.fderiv
  rw [hfd]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := congrArg (fun M : Matrix V V ℝ ↦ M i j) (hJ z hz).1.eq
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]
  ring

end LineIntegralPotential

section CoercivityAndODE

/-- **Sublevel coercivity around a critical zero of a strictly convex function**: on a
finite-dimensional normed space, if `g` is continuous and strictly convex on an open convex set
`Ω ∋ xbar` with `g xbar = 0` and `HasFDerivAt g 0 xbar`, then `g ≥ 0` on `Ω` (vanishing iff
`x = xbar`) and every sublevel `{x ∈ Ω | g x ≤ B}` is bounded. -/
theorem bdd_sublevel_of_strictConvexOn_critical {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {g : E → ℝ} {xbar : E}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hxbar : xbar ∈ Ω)
    (hg_cont : ContinuousOn g Ω) (hg_sc : StrictConvexOn ℝ Ω g)
    (hg_zero : g xbar = 0) (hg_crit : HasFDerivAt g (0 : E →L[ℝ] ℝ) xbar) :
    (∀ x ∈ Ω, 0 ≤ g x ∧ (g x = 0 ↔ x = xbar)) ∧
      ∀ B : ℝ, Bornology.IsBounded {x ∈ Ω | g x ≤ B} ∧
        ∃ M > 0, ∀ x ∈ Ω, g x ≤ B → ‖x‖ ≤ M := by
  have hpos_ne : ∀ x ∈ Ω, x ≠ xbar → 0 < g x := fun x hx hne ↦ by
    let A : ℝ →ᵃ[ℝ] E := AffineMap.lineMap xbar x
    let φ : ℝ → ℝ := g ∘ A
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ A ⁻¹' Ω := fun t ht ↦ by
      simpa [A, AffineMap.lineMap_apply_module] using
        hconv hxbar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hφ_sc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
      (hg_sc.comp_affineMap_of_injective A (AffineMap.lineMap_injective ℝ hne.symm)).subset
        hIcc (convex_Icc 0 1)
    have hφ_deriv0 : HasDerivAt φ 0 0 := by
      have hga : HasFDerivAt g (0 : E →L[ℝ] ℝ) (A 0) := by
        simpa only [A, AffineMap.lineMap_apply_zero] using hg_crit
      exact (hga.comp_hasDerivAt 0 (AffineMap.hasDerivAt_lineMap (a := xbar) (b := x))).congr_deriv
        (by simp)
    have hlt := hφ_sc.lt_slope_of_hasDerivAt
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one hφ_deriv0
    simpa [φ, A, slope_def_field, hg_zero] using hlt
  have hnonneg : ∀ x ∈ Ω, 0 ≤ g x ∧ (g x = 0 ↔ x = xbar) := fun x hx ↦ by
    by_cases hne : x = xbar
    · subst hne; exact ⟨hg_zero.ge, by simp [hg_zero]⟩
    · have hgt := hpos_ne x hx hne
      exact ⟨hgt.le, ⟨fun h0 ↦ absurd h0 hgt.ne', fun heq ↦ absurd heq hne⟩⟩
  refine ⟨hnonneg, fun B ↦ ?_⟩
  have hbound : ∃ M > 0, ∀ x ∈ Ω, g x ≤ B → ‖x‖ ≤ M := by
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · refine ⟨1, one_pos, fun x _ _ ↦ ?_⟩
      rw [Subsingleton.elim x 0, norm_zero]
      exact zero_le_one
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ xbar hxbar
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hcb_sub : Metric.closedBall xbar ρ ⊆ Ω := fun y hy ↦
      hr_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))
    have hS_sub : Metric.sphere xbar ρ ⊆ Ω := Metric.sphere_subset_closedBall.trans hcb_sub
    have hS_ne : (Metric.sphere xbar ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere xbar ρ).exists_isMinOn hS_ne (hg_cont.mono hS_sub)
    have hy₀_ne : y₀ ≠ xbar := fun heq ↦ by
      have hd : dist y₀ xbar = ρ := Metric.mem_sphere.mp hy₀_mem
      rw [heq, dist_self] at hd
      exact hρ.ne hd
    let m : ℝ := g y₀
    have hm : 0 < m := hpos_ne y₀ (hS_sub hy₀_mem) hy₀_ne
    let M : ℝ := max 1 (ρ + ‖xbar‖ + (ρ * max B 0) / m)
    refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx hgx ↦ ?_⟩
    by_cases hx_ball : ‖x - xbar‖ ≤ ρ
    · calc
        ‖x‖ = ‖(x - xbar) + xbar‖ := by abel_nf
        _ ≤ ‖x - xbar‖ + ‖xbar‖ := norm_add_le _ _
        _ ≤ ρ + ‖xbar‖ := add_le_add hx_ball le_rfl
        _ ≤ ρ + ‖xbar‖ + (ρ * max B 0) / m := le_add_of_nonneg_right (by positivity)
        _ ≤ M := le_max_right _ _
    · have hx_gt : ρ < ‖x - xbar‖ := lt_of_not_ge hx_ball
      have hnx : 0 < ‖x - xbar‖ := hρ.trans hx_gt
      let θ : ℝ := ρ / ‖x - xbar‖
      have hθ_pos : 0 < θ := div_pos hρ hnx
      have hθ_lt : θ < 1 := (div_lt_one hnx).mpr hx_gt
      let y : E := (1 - θ) • xbar + θ • x
      have hy_sub : y - xbar = θ • (x - xbar) := by
        dsimp [y]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hy_sphere : y ∈ Metric.sphere xbar ρ := by
        rw [Metric.mem_sphere, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
        simp [θ, div_mul_cancel₀ _ hnx.ne']
      have hm_le : m ≤ g y := hy₀_min hy_sphere
      have hconv_le : g y ≤ (1 - θ) * g xbar + θ * g x :=
        hg_sc.convexOn.2 hxbar hx (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (sub_add_cancel 1 θ)
      rw [hg_zero, mul_zero, zero_add] at hconv_le
      have hθ_B : m ≤ θ * max B 0 :=
        hm_le.trans (hconv_le.trans (mul_le_mul_of_nonneg_left (hgx.trans (le_max_left _ _))
          hθ_pos.le))
      have hmul_le : ‖x - xbar‖ * m ≤ ρ * max B 0 := by
        have h1 : m * ‖x - xbar‖ ≤ (θ * max B 0) * ‖x - xbar‖ :=
          mul_le_mul_of_nonneg_right hθ_B hnx.le
        have h2 : (θ * max B 0) * ‖x - xbar‖ = ρ * max B 0 := by
          dsimp [θ]
          field_simp [hnx.ne']
        linarith
      have hnorm_sub : ‖x - xbar‖ ≤ (ρ * max B 0) / m := (le_div_iff₀ hm).mpr hmul_le
      calc
        ‖x‖ = ‖(x - xbar) + xbar‖ := by abel_nf
        _ ≤ ‖x - xbar‖ + ‖xbar‖ := norm_add_le _ _
        _ ≤ (ρ * max B 0) / m + ‖xbar‖ := add_le_add hnorm_sub le_rfl
        _ ≤ ρ + ‖xbar‖ + (ρ * max B 0) / m := by linarith
        _ ≤ M := le_max_right _ _
  obtain ⟨M, hM, hM_bound⟩ := hbound
  exact ⟨isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx ↦ hM_bound x hx.1 hx.2⟩, M, hM, hM_bound⟩

/-- **Asymptotic equilibrium derivative vanishing**: if `γ : ℝ → E` has derivative `γ' t` on
`Set.Ici 0`, `γ t → xLim`, and `γ' t → vLim` as `t → ∞`, then `vLim = 0`. -/
theorem eq_zero_of_tendsto_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ γ' : ℝ → E} {xLim vLim : E}
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (γ' t) (Set.Ici 0) t)
    (hlim : Filter.Tendsto γ Filter.atTop (nhds xLim))
    (hlim' : Filter.Tendsto γ' Filter.atTop (nhds vLim)) :
    vLim = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s ↦ φ (γ s)) (φ (γ' t)) t := fun t ht ↦
    φ.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have hmvt : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
      φ (γ' ξ) = φ (γ ((n : ℝ) + 2)) - φ (γ ((n : ℝ) + 1)) := by
    intro n
    have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    have hcont : ContinuousOn (fun s ↦ φ (γ s)) (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
      fun s hs ↦ (hφ_deriv s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt
        |>.continuousWithinAt
    have hd : ∀ s ∈ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
        HasDerivAt (fun t ↦ φ (γ t)) (φ (γ' s)) s := fun s hs ↦
      hφ_deriv s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ (γ s)) (fun s ↦ φ (γ' s))
      hlt hcont hd
    refine ⟨ξ, hξ_mem, ?_⟩
    simpa [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring] using hξ_eq
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_top : Filter.Tendsto ξ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [(hξ_mem n).1]
  have hlim_lhs : Filter.Tendsto (fun n : ℕ ↦ φ (γ' (ξ n))) Filter.atTop (nhds (φ vLim)) :=
    (φ.continuous.tendsto vLim).comp (hlim'.comp hξ_top)
  have hlim_n1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim_n2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ φ (γ ((n : ℝ) + 2)) - φ (γ ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h1 := (φ.continuous.tendsto xLim).comp (hlim.comp hlim_n1)
    have h2 := (φ.continuous.tendsto xLim).comp (hlim.comp hlim_n2)
    simpa only [Function.comp_apply, sub_self] using h2.sub h1
  have hlim_lhs' : Filter.Tendsto (fun n : ℕ ↦ φ (γ' (ξ n))) Filter.atTop (nhds 0) := by
    simpa only [← hξ_eq] using hlim_rhs
  exact tendsto_nhds_unique hlim_lhs hlim_lhs'

/-- **Lyapunov dissipation limit**: if `W ≥ 0`, `φ ≥ 0`, and
`HasDerivWithinAt W (-φ t) (Set.Ici 0) t` for all `t ≥ 0`, then there exists a sequence
`ξ n ∈ ((n + 1 : ℝ), (n + 2 : ℝ))` with `φ (ξ n) → 0`. -/
theorem exists_seq_tendsto_zero_of_hasDerivWithinAt_nonpos {W φ : ℝ → ℝ}
    (hW_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ W t)
    (hφ_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ t)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W (-φ t) (Set.Ici 0) t) :
    ∃ ξ : ℕ → ℝ, (∀ n : ℕ, ((n : ℝ) + 1) < ξ n ∧ ξ n < (n : ℝ) + 2) ∧
      Filter.Tendsto (fun n ↦ φ (ξ n)) Filter.atTop (nhds 0) := by
  have hW_cont : ContinuousOn W (Set.Ici (0 : ℝ)) := fun t ht ↦
    (hderiv t ht).continuousWithinAt
  have hW_anti : AntitoneOn W (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact ((hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact neg_nonpos.mpr (hφ_nonneg t ht.le)
  have hW_seq_anti : Antitone (fun n : ℕ ↦ W (n : ℝ)) := fun m n hmn ↦
    hW_anti (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)
  have hW_bdd : BddBelow (Set.range fun n : ℕ ↦ W (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hW_nonneg (n : ℝ) (Nat.cast_nonneg n)⟩
  let L : ℝ := ⨅ n : ℕ, W (n : ℝ)
  have hW_lim : Filter.Tendsto (fun n : ℕ ↦ W (n : ℝ)) Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf hW_seq_anti hW_bdd
  have hmvt : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
      -φ ξ = W ((n : ℝ) + 2) - W ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    have hcont : ContinuousOn W (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
      hW_cont.mono fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1, hn])
    have hd : ∀ s ∈ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2), HasDerivAt W (-φ s) s := fun s hs ↦
      (hderiv s (Set.mem_Ici.mpr (by linarith [hs.1, hn]))).hasDerivAt
        (Ici_mem_nhds (by linarith [hs.1, hn]))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope W (fun s ↦ -φ s) hlt hcont hd
    refine ⟨ξ, hξ_mem, ?_⟩
    simpa [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring] using hξ_eq
  choose ξ hξ_mem hξ_eq using hmvt
  refine ⟨ξ, hξ_mem, ?_⟩
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ W ((n : ℝ) + 1)) Filter.atTop (nhds L) := by
    refine (hW_lim.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ W ((n : ℝ) + 2)) Filter.atTop (nhds L) := by
    refine (hW_lim.comp (Filter.tendsto_add_atTop_nat 2)).congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_ofNat]
  have hlim_diff : Filter.Tendsto (fun n : ℕ ↦ -(W ((n : ℝ) + 2) - W ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self, neg_zero] using (hlim2.sub hlim1).neg
  refine hlim_diff.congr fun n ↦ ?_
  linarith [hξ_eq n]

end CoercivityAndODE

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `2 × 2` negative-definite symmetric matrix witness on `Fin 2` exercising
`neg_posDef_of_isSymm_strictNegDiagDominant`, `posDef_sq_of_isSymm_neg_posDef`, and
`exists_rayleigh_neg_bound_of_neg_posDef`. -/
theorem neg_posDef_twoByTwo_witness :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![-3, -1; -1, -3]
    (-Λ).PosDef ∧ (Λ * Λ).PosDef ∧
      ∃ c > 0, ∀ u : EuclideanSpace ℝ (Fin 2),
        ⟪WithLp.toLp 2 (Λ *ᵥ u.ofLp), u⟫_ℝ ≤ -c * ‖u‖ ^ 2 := by
  intro Λ
  have hSymm : Λ.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ]
  have hdom : ∀ i : Fin 2, (∑ j ∈ Finset.univ.erase i, Λ i j) - Λ i i > 0 := fun i ↦ by
    fin_cases i <;> simp [Λ, Finset.sum_erase_eq_sub]
  have hoff : ∀ i j : Fin 2, i ≠ j → Λ i j ≤ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Λ]
  have hdiag : ∀ i : Fin 2, Λ i i < 0 := fun i ↦ by
    fin_cases i <;> simp [Λ]
  have hneg := neg_posDef_of_isSymm_strictNegDiagDominant hSymm hdom hoff hdiag
  exact ⟨hneg, posDef_sq_of_isSymm_neg_posDef hSymm hneg,
    exists_rayleigh_neg_bound_of_neg_posDef hneg⟩

/-- Concrete `Fin 2 → ℝ` quadratic witness exercising `lineIntegralPotential`,
`hasFDerivAt_lineIntegralPotential`, `strictConvexOn_of_matrix_hessian_posDef`, and
`bdd_sublevel_of_strictConvexOn_critical`. -/
theorem lineIntegralPotential_quadratic_two_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ 2 * x i
    let Φ : (Fin 2 → ℝ) → ℝ := lineIntegralPotential F 0
    (∀ x : Fin 2 → ℝ, HasFDerivAt Φ (coordLinearForm (F x)) x) ∧
      StrictConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) Φ ∧
      Bornology.IsBounded {x : Fin 2 → ℝ | Φ x ≤ 1} := by
  intro F Φ
  let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine contDiff_pi.mpr fun i ↦ ?_
    exact contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff
  have hJ : ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)),
      (J z).IsSymm ∧ HasFDerivAt F (J z).mulVecLin.toContinuousLinearMap z := fun z _ ↦ by
    refine ⟨by simp [J, Matrix.IsSymm], ?_⟩
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (J z).mulVecLin.toContinuousLinearMap
    have hFL : F = L := by
      ext y i
      simp [F, L, J]
    rw [hFL]
    exact L.hasFDerivAt
  have hΦ_fd : ∀ x : Fin 2 → ℝ, HasFDerivAt Φ (coordLinearForm (F x)) x := fun x ↦
    hasFDerivAt_lineIntegralPotential isOpen_univ convex_univ (mem_univ 0)
      (hF_smooth.contDiffOn.of_le (by simp)) hJ (mem_univ x)
  have hJ_pos : ∀ z : Fin 2 → ℝ, (J z).PosDef := fun _ ↦
    Matrix.PosDef.smul Matrix.PosDef.one zero_lt_two
  have hΦ_sc : StrictConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) Φ :=
    strictConvexOn_of_matrix_hessian_posDef convex_univ (fun x _ ↦ hΦ_fd x)
      (fun z _ ↦ (hJ z (mem_univ z)).2) (fun z _ ↦ hJ_pos z)
  have hΦ_cont : ContinuousOn Φ Set.univ :=
    (contDiffOn_lineIntegralPotential isOpen_univ convex_univ (mem_univ 0)
      hF_smooth.contDiffOn).continuousOn
  have hΦ_crit : HasFDerivAt Φ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have h0 := hΦ_fd 0
    have hF0 : F 0 = 0 := by ext i; simp [F]
    rwa [hF0, coordLinearForm_zero] at h0
  have hbdd := (bdd_sublevel_of_strictConvexOn_critical isOpen_univ convex_univ (mem_univ 0)
    hΦ_cont hΦ_sc (lineIntegralPotential_self F 0) hΦ_crit).2 1
  refine ⟨hΦ_fd, hΦ_sc, ?_⟩
  simpa using hbdd.1

end Witnesses

end Papers.arxiv_2309_01205
