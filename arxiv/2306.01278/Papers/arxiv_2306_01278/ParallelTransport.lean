module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_01278.OriginGeodesics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Parallel Transport, Fisher Metric Compatibility, Jacobi Sensitivity, and Optimal Shooting Step

This module formalizes the differential-geometric shooting building blocks from Section 4.1 and
Supplementary Section S.4 (Algorithm S5) of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`):

1. **Parallel transport ODEs, Fisher metric conservation, and auto-parallelism**:
   - The general MVN parallel-transport vector field `mvnParallelRHS` (`parallelRHS` in
     Algorithm S5) and the origin-geodesic parallel-transport vector field
     `mvnOriginParallelRHS` (`\eqref{parallel_transport}`), together with their exact equivalence
     along any first-order origin geodesic `IsOriginFirstOrderGeodesic`.
   - Exact conservation of the Fisher inner product `mvnFisherInner` and Fisher norm
     `mvnFisherNorm` under parallel transport (`IsMVNParallelTransport` and
     `IsOriginParallelTransport`), ensuring that backward transport from `t = 1` to `t = 0` is an
     isometry.
   - Exact auto-parallelism characterization: a curve `(μ, S)` with velocity `(dμ, dS)` satisfies
     the second-order MVN geodesic equations `IsMVNGeodesic` if and only if `(dμ, dS)` is parallel
     transported along itself.
2. **Jacobi field sensitivity and optimal shooting step size**:
   - Fréchet differentiability of the origin geodesic map `(x, B) ↦ mvnOriginGeodesic t x B` at
     any symmetric `B`, definition of `mvnJacobiField`, the finite-difference directional
     derivative limit (`\eqref{jacobi_field}`, `\eqref{Jacobi1}`), vanishing at `t = 0`,
     directional scaling homogeneity, preservation of covariance symmetry, and exact identity
     `mvnJacobiField (0, 0) Δv t = (t • Δv.1, t • Δv.2)` at zero base velocity.
   - Optimal shooting step size `mvnShootingStepSize` (`\eqref{stepsize}`) and its exact
     Fisher-orthogonal projection and unique global minimization of squared Fisher residual norm.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.mvnParallelRHS`,
  `Papers.arxiv_2306_01278.mvnOriginParallelRHS`,
  `Papers.arxiv_2306_01278.mvnParallelRHS_eq_mvnOriginParallelRHS`: general and origin-geodesic
  parallel-transport right-hand sides and their exact reduction.
- `Papers.arxiv_2306_01278.IsMVNParallelTransport`,
  `Papers.arxiv_2306_01278.IsOriginParallelTransport`,
  `Papers.arxiv_2306_01278.isMVNParallelTransport_origin_iff`,
  `Papers.arxiv_2306_01278.hasDerivAt_mvnFisherInner_of_parallelTransport`,
  `Papers.arxiv_2306_01278.mvnFisherInner_eq_of_parallelTransport`,
  `Papers.arxiv_2306_01278.mvnFisherNorm_eq_of_parallelTransport`,
  `Papers.arxiv_2306_01278.isMVNParallelTransport_self_iff_isMVNGeodesic`: parallel transport
  predicates, Fisher metric compatibility, and auto-parallelism characterization of geodesics.
- `Papers.arxiv_2306_01278.differentiableAt_mvnOriginGeodesic_perturb_fst`,
  `Papers.arxiv_2306_01278.differentiableAt_mvnOriginGeodesic_perturb_snd`,
  `Papers.arxiv_2306_01278.mvnJacobiField`,
  `Papers.arxiv_2306_01278.hasDerivAt_mvnOriginGeodesic_perturb`,
  `Papers.arxiv_2306_01278.tendsto_slope_mvnOriginGeodesic_perturb`,
  `Papers.arxiv_2306_01278.mvnJacobiField_zero_base`: differentiability of the origin geodesic
  exponential map and exact Jacobi field properties.
- `Papers.arxiv_2306_01278.mvnShootingStepSize`,
  `Papers.arxiv_2306_01278.mvnFisherNormSq_sub_smul_eq`,
  `Papers.arxiv_2306_01278.mvnFisherNormSq_sub_smul_le_iff`: optimal shooting step size and
  unique global Fisher-norm residual minimization.

## Source correspondence

- `MVNgeodesics.tex`:
  - Origin-geodesic parallel transport equations: `\label{parallel_transport}` (lines 473–481,
    `arXiv:2306.01278v1`).
  - General parallel transport right-hand side `parallelRHS`: Algorithm S5
    `\label{suppalg:subfunctions2}` (lines 1003–1009, `arXiv:2306.01278v1`; note the minor
    variable-name slip `p_μ^T` for `g_μ^T = μ(t)^T` on line 1006).
  - Jacobi field sensitivity and finite-difference approximation: `\label{jacobi_field}`,
    `\label{Jacobi1}` (lines 485–500, `arXiv:2306.01278v1`).
  - Fisher-projection shooting step size: `\label{stepsize}` (lines 501–510,
    `arXiv:2306.01278v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private calculus, matrix-inverse, and trace helpers -/

section PrivateHelpers

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  classical
  constructor
  · intro hF i j
    have ht := (hasDerivAt_iff_tendsto_slope_zero (f := F) (f' := F') (x := t)).mp hF
    exact hasDerivAt_iff_tendsto_slope_zero.mpr
      (((continuous_id.matrix_elem i j).tendsto F').comp ht)
  · intro h
    have hF_eq : F = fun s ↦ ∑ i, ∑ j, F s i j • Matrix.single i j (1 : ℝ) := by
      ext s i j
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hF'_eq : F' = ∑ i, ∑ j, F' i j • Matrix.single i j (1 : ℝ) := by
      ext i j
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hF_eq, hF'_eq]
    exact HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma hasDerivAt_euclidean_iff {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {μ : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {t : ℝ} :
    HasDerivAt μ v t ↔ ∀ i, HasDerivAt (fun s ↦ μ s i) (v i) t := by
  let _ := Fintype.ofFinite ι
  classical
  constructor
  · intro hμ i
    have hp := (hasDerivAt_const t (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).clm_apply
      hμ
    simpa only [zero_apply, zero_add, EuclideanSpace.coe_proj] using hp
  · intro h
    have hμ_eq : μ = fun s ↦ ∑ i, μ s i • EuclideanSpace.single i (1 : ℝ) := by
      ext s i
      simp [Pi.single_apply]
    have hv_eq : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    rw [hμ_eq, hv_eq]
    exact HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (t₁ t₂ : ℝ) :
    f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).fun_mul (hB j k)

private lemma hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) A'ᵀ t := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  intro i j
  exact hA j i

private lemma hasDerivAt_trace {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t := by
  rw [hasDerivAt_matrix_iff] at hA
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ hA i i

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma hasDerivAt_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {v : ℝ → EuclideanSpace ℝ ι}
    {A' : Matrix ι ι ℝ} {v' : EuclideanSpace ℝ ι} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (A s).toEuclideanLin (v s))
      (A'.toEuclideanLin (v t) + (A t).toEuclideanLin v') t := by
  rw [hasDerivAt_matrix_iff] at hA
  rw [hasDerivAt_euclidean_iff] at hv ⊢
  intro i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).fun_mul (hv j)

private lemma hasDerivAt_inner_euclidean {ι : Type*} [Fintype ι]
    {u v : ℝ → EuclideanSpace ℝ ι} {u' v' : EuclideanSpace ℝ ι} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ ⟪u s, v s⟫) (⟪u', v t⟫ + ⟪u t, v'⟫) t := by
  rw [hasDerivAt_euclidean_iff] at hu hv
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hp := (hv i).fun_mul (hu i)
  convert hp using 1
  ring

private lemma differentiableAt_finset_prod {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {t : ℝ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) t) :
    DifferentiableAt ℝ (fun x ↦ ∏ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (E := ℝ) (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiableAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) t := by
  have heq : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A s (σ i) i := by
    ext s
    simp [Matrix.det_apply']
  rw [heq]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i).const_mul _

private lemma hasDerivAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) (hu : IsUnit (S t)) :
    HasDerivAt (fun s ↦ (S s)⁻¹) (-(S t)⁻¹ * S' * (S t)⁻¹) t := by
  have hS_entry : ∀ i j, DifferentiableAt ℝ (fun s ↦ S s i j) t := fun i j ↦
    ((hasDerivAt_matrix_iff.mp hS) i j).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (S s).det) t := differentiableAt_det hS_entry
  have hdet_unit : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det (S t)).mp hu
  have hdet_ne : (S t).det ≠ 0 := isUnit_iff_ne_zero.mp hdet_unit
  have hev_ne : ∀ᶠ s in 𝓝 t, (S s).det ≠ 0 :=
    hdet_diff.continuousAt.eventually (isOpen_ne.mem_nhds hdet_ne)
  have hinv_entry : ∀ i j, DifferentiableAt ℝ (fun s ↦ (S s)⁻¹ i j) t := fun i j ↦ by
    have hadj : DifferentiableAt ℝ (fun s ↦ (S s).adjugate i j) t := by
      simp_rw [Matrix.adjugate_apply]
      refine differentiableAt_det fun r c ↦ ?_
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self]
        exact differentiableAt_const (𝕜 := ℝ) (E := ℝ) _
      · simpa only [Matrix.updateRow_ne hr] using hS_entry r c
    have hrat : DifferentiableAt ℝ (fun s ↦ ((S s).det)⁻¹ * (S s).adjugate i j) t :=
      (hdet_diff.inv hdet_ne).mul hadj
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [hev_ne] with s hs
    simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hs)]
  have hW : HasDerivAt (fun s ↦ (S s)⁻¹)
      (Matrix.of fun i j ↦ deriv (fun s ↦ (S s)⁻¹ i j) t) t :=
    hasDerivAt_matrix_iff.mpr fun i j ↦ (hinv_entry i j).hasDerivAt
  set W := Matrix.of fun i j ↦ deriv (fun s ↦ (S s)⁻¹ i j) t
  have hprod1 : HasDerivAt (fun s ↦ S s * (S s)⁻¹) (S' * (S t)⁻¹ + S t * W) t :=
    hasDerivAt_matrix_mul hS hW
  have hprod0 : HasDerivAt (fun s ↦ S s * (S s)⁻¹) 0 t := by
    refine (hasDerivAt_const t (1 : Matrix ι ι ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev_ne] with s hs
    exact Matrix.mul_nonsing_inv (S s) (isUnit_iff_ne_zero.mpr hs)
  have hzero : S' * (S t)⁻¹ + S t * W = 0 := hprod1.unique hprod0
  have hW_eq : W = -(S t)⁻¹ * S' * (S t)⁻¹ := by
    have hSW : S t * W = -(S' * (S t)⁻¹) := eq_neg_of_add_eq_zero_right hzero
    calc W = ((S t)⁻¹ * S t) * W := by rw [Matrix.nonsing_inv_mul _ hdet_unit, one_mul]
      _ = (S t)⁻¹ * (S t * W) := by simp [Matrix.mul_assoc]
      _ = -(S t)⁻¹ * S' * (S t)⁻¹ := by rw [hSW]; simp [Matrix.mul_assoc]
  rwa [← hW_eq]

private lemma isUnit_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit S :=
  (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS.det_pos.ne')

private lemma isSymm_of_posDef {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.isHermitian

private lemma isSymm_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) : (S⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]

private lemma trace_inv_mul_mvnOuter_mul_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S M : Matrix ι ι ℝ} (hS : S.IsSymm) (hM : M.IsSymm) (a b : EuclideanSpace ℝ ι) :
    (S⁻¹ * mvnOuter a b * S⁻¹ * M).trace =
      ⟪b, S⁻¹.toEuclideanLin (M.toEuclideanLin (S⁻¹.toEuclideanLin a))⟫ := by
  have hsymm : (S⁻¹ * M * S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_inv hS).eq, hM.eq,
      Matrix.mul_assoc]
  have hcyc : (S⁻¹ * mvnOuter a b * S⁻¹ * M).trace =
      ((S⁻¹ * M * S⁻¹) * mvnOuter a b).trace := by
    calc (S⁻¹ * mvnOuter a b * S⁻¹ * M).trace
      _ = (S⁻¹ * (mvnOuter a b * S⁻¹ * M)).trace := by simp
      _ = ((mvnOuter a b * S⁻¹ * M) * S⁻¹).trace := Matrix.trace_mul_comm _ _
      _ = (mvnOuter a b * (S⁻¹ * M * S⁻¹)).trace := by simp
      _ = ((S⁻¹ * M * S⁻¹) * mvnOuter a b).trace := Matrix.trace_mul_comm _ _
  rw [hcyc, trace_mul_mvnOuter, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

end PrivateHelpers

/-! ### Parallel transport ODEs, metric compatibility, and auto-parallelism -/

section ParallelTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General multivariate normal parallel-transport right-hand side `parallelRHS` along a curve
with covariance `S` and velocity `(dμ, dS)`. -/
def mvnParallelRHS (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 / 2 : ℝ) • ((dS * S⁻¹).toEuclideanLin u.1 + u.2.toEuclideanLin (S⁻¹.toEuclideanLin dμ)),
    (1 / 2 : ℝ) • (dS * S⁻¹ * u.2 + u.2 * S⁻¹ * dS - mvnOuter dμ u.1 - mvnOuter u.1 dμ))

/-- Defining formula for `mvnParallelRHS`. -/
theorem mvnParallelRHS_def (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnParallelRHS S dμ dS u =
      ((1 / 2 : ℝ) • ((dS * S⁻¹).toEuclideanLin u.1 + u.2.toEuclideanLin (S⁻¹.toEuclideanLin dμ)),
        (1 / 2 : ℝ) • (dS * S⁻¹ * u.2 + u.2 * S⁻¹ * dS - mvnOuter dμ u.1 - mvnOuter u.1 dμ)) := by
  rfl

@[simp, grind =]
theorem mvnParallelRHS_fst (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnParallelRHS S dμ dS u).1 =
      (1 / 2 : ℝ) • ((dS * S⁻¹).toEuclideanLin u.1 +
        u.2.toEuclideanLin (S⁻¹.toEuclideanLin dμ)) := by rfl

@[simp, grind =]
theorem mvnParallelRHS_snd (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnParallelRHS S dμ dS u).2 =
      (1 / 2 : ℝ) • (dS * S⁻¹ * u.2 + u.2 * S⁻¹ * dS - mvnOuter dμ u.1 - mvnOuter u.1 dμ) := by
  rfl

@[simp, grind =]
theorem mvnParallelRHS_zero (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) :
    mvnParallelRHS S dμ dS 0 = 0 := by
  ext <;> simp [mvnParallelRHS_def]

/-- `mvnParallelRHS S dμ dS` preserves symmetry of the covariance tangent component whenever `S`,
`dS`, and `u.2` are symmetric. -/
theorem isSymm_mvnParallelRHS_snd {S dS : Matrix ι ι ℝ} (hS : S.IsSymm) (hdS : dS.IsSymm)
    (dμ : EuclideanSpace ℝ ι) {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    (mvnParallelRHS S dμ dS u).2.IsSymm := by
  rw [mvnParallelRHS_snd, Matrix.IsSymm, Matrix.transpose_smul]
  congr 1
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    (isSymm_inv hS).eq, hdS.eq, hu.eq, mvnOuter_transpose, Matrix.mul_assoc]
  abel

/-- Origin-geodesic parallel-transport right-hand side along a geodesic starting at `(0, 1)` with
initial velocity `(x, B)`. -/
def mvnOriginParallelRHS (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 / 2 : ℝ) • ((S * (B - mvnOuter x μ) * S⁻¹).toEuclideanLin u.1 + u.2.toEuclideanLin x),
    (1 / 2 : ℝ) • (S * (B - mvnOuter x μ) * S⁻¹ * u.2 + u.2 * (B - mvnOuter x μ) -
      mvnOuter (S.toEuclideanLin x) u.1 - mvnOuter u.1 x * S))

/-- Defining formula for `mvnOriginParallelRHS`. -/
theorem mvnOriginParallelRHS_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnOriginParallelRHS μ S x B u =
      ((1 / 2 : ℝ) • ((S * (B - mvnOuter x μ) * S⁻¹).toEuclideanLin u.1 + u.2.toEuclideanLin x),
        (1 / 2 : ℝ) • (S * (B - mvnOuter x μ) * S⁻¹ * u.2 + u.2 * (B - mvnOuter x μ) -
          mvnOuter (S.toEuclideanLin x) u.1 - mvnOuter u.1 x * S)) := by rfl

@[simp, grind =]
theorem mvnOriginParallelRHS_fst (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnOriginParallelRHS μ S x B u).1 =
      (1 / 2 : ℝ) • ((S * (B - mvnOuter x μ) * S⁻¹).toEuclideanLin u.1 +
        u.2.toEuclideanLin x) := by rfl

@[simp, grind =]
theorem mvnOriginParallelRHS_snd (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnOriginParallelRHS μ S x B u).2 =
      (1 / 2 : ℝ) • (S * (B - mvnOuter x μ) * S⁻¹ * u.2 + u.2 * (B - mvnOuter x μ) -
        mvnOuter (S.toEuclideanLin x) u.1 - mvnOuter u.1 x * S) := by rfl

@[simp, grind =]
theorem mvnOriginParallelRHS_zero (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginParallelRHS μ S x B 0 = 0 := by
  ext <;> simp [mvnOriginParallelRHS_def]

/-- Exact equivalence between the general parallel-transport vector field `mvnParallelRHS` and
the origin-geodesic parallel-transport vector field `mvnOriginParallelRHS` when
`dμ = S x` and `dS = S (B - x μᵀ)` for positive-definite `S`. -/
theorem mvnParallelRHS_eq_mvnOriginParallelRHS {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnParallelRHS S (S.toEuclideanLin x) (S * (B - mvnOuter x μ)) u =
      mvnOriginParallelRHS μ S x B u := by
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSdet
  have hSsymm : S.IsSymm := isSymm_of_posDef hS
  refine Prod.ext ?_ ?_
  · simp only [mvnParallelRHS_fst, mvnOriginParallelRHS_fst]
    have hx : S⁻¹.toEuclideanLin (S.toEuclideanLin x) = x := by
      rw [← toEuclideanLin_mul_apply, hinvS, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hx]
  · simp only [mvnParallelRHS_snd, mvnOriginParallelRHS_snd]
    have hmid : u.2 * S⁻¹ * (S * (B - mvnOuter x μ)) = u.2 * (B - mvnOuter x μ) := by
      calc u.2 * S⁻¹ * (S * (B - mvnOuter x μ))
        _ = u.2 * (S⁻¹ * S) * (B - mvnOuter x μ) := by simp [Matrix.mul_assoc]
        _ = u.2 * (B - mvnOuter x μ) := by rw [hinvS, mul_one]
    have houter : mvnOuter u.1 (S.toEuclideanLin x) = mvnOuter u.1 x * S := by
      rw [mvnOuter_mul, hSsymm.eq]
    rw [hmid, houter]

/-- Parallel transport of a tangent vector field `u(t) = (u_μ(t), u_Σ(t))` along a smooth curve
`(μ(t), S(t))` with velocity `(dμ(t), dS(t))` in MVN space. -/
def IsMVNParallelTransport (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) : Prop :=
  ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧ (u t).2.IsSymm ∧
    HasDerivAt μ (dμ t) t ∧
    HasDerivAt S (dS t) t ∧
    HasDerivAt (fun s ↦ (u s).1) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1 t ∧
    HasDerivAt (fun s ↦ (u s).2) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).2 t

/-- Defining formula for `IsMVNParallelTransport`. -/
theorem isMVNParallelTransport_def (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsMVNParallelTransport μ dμ S dS u =
      ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧ (u t).2.IsSymm ∧
        HasDerivAt μ (dμ t) t ∧
        HasDerivAt S (dS t) t ∧
        HasDerivAt (fun s ↦ (u s).1) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1 t ∧
        HasDerivAt (fun s ↦ (u s).2) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).2 t := by rfl

@[simp, grind =]
theorem isMVNParallelTransport_iff (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsMVNParallelTransport μ dμ S dS u ↔
      ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧ (u t).2.IsSymm ∧
        HasDerivAt μ (dμ t) t ∧
        HasDerivAt S (dS t) t ∧
        HasDerivAt (fun s ↦ (u s).1) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1 t ∧
        HasDerivAt (fun s ↦ (u s).2) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).2 t := by rfl

/-- Pointwise positive definiteness of `S t` along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.posDef {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) : (S t).PosDef := (hu t).1

/-- Pointwise symmetry of `dS t` along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.isSymm_dS {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) : (dS t).IsSymm := (hu t).2.1

/-- Pointwise symmetry of `(u t).2` along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.isSymm_u {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) : (u t).2.IsSymm := (hu t).2.2.1

/-- Mean curve derivative along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.hasDerivAt_mean {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) : HasDerivAt μ (dμ t) t := (hu t).2.2.2.1

/-- Covariance curve derivative along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.hasDerivAt_cov {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) : HasDerivAt S (dS t) t := (hu t).2.2.2.2.1

/-- Mean-component parallel transport ODE along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.hasDerivAt_fst {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) :
    HasDerivAt (fun s ↦ (u s).1) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1 t :=
  (hu t).2.2.2.2.2.1

/-- Covariance-component parallel transport ODE along `IsMVNParallelTransport`. -/
theorem IsMVNParallelTransport.hasDerivAt_snd {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t : ℝ) :
    HasDerivAt (fun s ↦ (u s).2) (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).2 t :=
  (hu t).2.2.2.2.2.2

/-- Parallel transport along an origin geodesic `(μ, S)` with initial velocity `(x, B)`. -/
def IsOriginParallelTransport (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) : Prop :=
  ∀ t : ℝ, (S t).PosDef ∧ (u t).2.IsSymm ∧
    HasDerivAt (fun s ↦ (u s).1) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).1 t ∧
    HasDerivAt (fun s ↦ (u s).2) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).2 t

/-- Defining formula for `IsOriginParallelTransport`. -/
theorem isOriginParallelTransport_def (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsOriginParallelTransport x B μ S u =
      ∀ t : ℝ, (S t).PosDef ∧ (u t).2.IsSymm ∧
        HasDerivAt (fun s ↦ (u s).1) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).1 t ∧
        HasDerivAt (fun s ↦ (u s).2) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).2 t := by rfl

@[simp, grind =]
theorem isOriginParallelTransport_iff (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ)
    (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsOriginParallelTransport x B μ S u ↔
      ∀ t : ℝ, (S t).PosDef ∧ (u t).2.IsSymm ∧
        HasDerivAt (fun s ↦ (u s).1) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).1 t ∧
        HasDerivAt (fun s ↦ (u s).2) (mvnOriginParallelRHS (μ t) (S t) x B (u t)).2 t := by rfl

/-- Along any first-order origin geodesic `IsOriginFirstOrderGeodesic x B μ S`, general MVN
parallel transport `IsMVNParallelTransport` is equivalent to `IsOriginParallelTransport x B μ S`.
-/
theorem isMVNParallelTransport_origin_iff {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (hg : IsOriginFirstOrderGeodesic x B μ S) (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsMVNParallelTransport μ (fun t ↦ (S t).toEuclideanLin x) S
        (fun t ↦ S t * (B - mvnOuter x (μ t))) u ↔
      IsOriginParallelTransport x B μ S u := by
  constructor
  · intro hu t
    have hrhs := mvnParallelRHS_eq_mvnOriginParallelRHS (hg.posDef t) (μ t) x B (u t)
    exact ⟨hu.posDef t, hu.isSymm_u t,
      congrArg Prod.fst hrhs ▸ hu.hasDerivAt_fst t,
      congrArg Prod.snd hrhs ▸ hu.hasDerivAt_snd t⟩
  · intro hu t
    obtain ⟨hS, hu2, hd1, hd2⟩ := hu t
    have hrhs := mvnParallelRHS_eq_mvnOriginParallelRHS hS (μ t) x B (u t)
    exact ⟨hS, hg.isSymm_cov_deriv t, hu2, hg.hasDerivAt_mean t, hg.hasDerivAt_cov t,
      congrArg Prod.fst hrhs.symm ▸ hd1, congrArg Prod.snd hrhs.symm ▸ hd2⟩

/-- Along `mvnOriginGeodesic · x B` (`hB : B.IsSymm`), `IsMVNParallelTransport` is equivalent to
`IsOriginParallelTransport x B`. -/
theorem isMVNParallelTransport_mvnOriginGeodesic_iff {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    IsMVNParallelTransport (fun t ↦ (mvnOriginGeodesic t x B).1)
        (fun t ↦ (mvnOriginGeodesic t x B).2.toEuclideanLin x)
        (fun t ↦ (mvnOriginGeodesic t x B).2)
        (fun t ↦ (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))
        u ↔
      IsOriginParallelTransport x B (fun t ↦ (mvnOriginGeodesic t x B).1)
        (fun t ↦ (mvnOriginGeodesic t x B).2) u :=
  isMVNParallelTransport_origin_iff (isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x) u

/-- **Metric compatibility of parallel transport**: along any curve `(μ, S)`, the Fisher inner
product `mvnFisherInner (S s) (u s) (w s)` of two parallel-transported tangent fields `u` and `w`
has zero time derivative everywhere. -/
theorem hasDerivAt_mvnFisherInner_of_parallelTransport {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u w : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (hw : IsMVNParallelTransport μ dμ S dS w)
    (t : ℝ) :
    HasDerivAt (fun s ↦ mvnFisherInner (S s) (u s) (w s)) 0 t := by
  have hS_pd : (S t).PosDef := hu.posDef t
  have hS_symm : (S t).IsSymm := isSymm_of_posDef hS_pd
  have hSinv_symm : ((S t)⁻¹).IsSymm := isSymm_inv hS_symm
  have hdS_symm : (dS t).IsSymm := hu.isSymm_dS t
  have hu2_symm : (u t).2.IsSymm := hu.isSymm_u t
  have hw2_symm : (w t).2.IsSymm := hw.isSymm_u t
  have hS_unit : IsUnit (S t) := isUnit_of_posDef hS_pd
  have hinv_deriv : HasDerivAt (fun s ↦ (S s)⁻¹) (-(S t)⁻¹ * dS t * (S t)⁻¹) t :=
    hasDerivAt_matrix_inv (hu.hasDerivAt_cov t) hS_unit
  have hSw1 : HasDerivAt (fun s ↦ (S s)⁻¹.toEuclideanLin (w s).1)
      ((-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1 +
        (S t)⁻¹.toEuclideanLin (mvnParallelRHS (S t) (dμ t) (dS t) (w t)).1) t :=
    hasDerivAt_toEuclideanLin hinv_deriv (hw.hasDerivAt_fst t)
  have hf1 : HasDerivAt (fun s ↦ ⟪(u s).1, (S s)⁻¹.toEuclideanLin (w s).1⟫)
      (⟪(mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1, (S t)⁻¹.toEuclideanLin (w t).1⟫ +
        ⟪(u t).1, (-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1 +
          (S t)⁻¹.toEuclideanLin (mvnParallelRHS (S t) (dμ t) (dS t) (w t)).1⟫) t :=
    hasDerivAt_inner_euclidean (hu.hasDerivAt_fst t) hSw1
  let A : ℝ → Matrix ι ι ℝ := fun s ↦ (S s)⁻¹ * (u s).2
  let B : ℝ → Matrix ι ι ℝ := fun s ↦ (S s)⁻¹ * (w s).2
  let A' : Matrix ι ι ℝ :=
    (-(S t)⁻¹ * dS t * (S t)⁻¹) * (u t).2 +
      (S t)⁻¹ * (mvnParallelRHS (S t) (dμ t) (dS t) (u t)).2
  let B' : Matrix ι ι ℝ :=
    (-(S t)⁻¹ * dS t * (S t)⁻¹) * (w t).2 +
      (S t)⁻¹ * (mvnParallelRHS (S t) (dμ t) (dS t) (w t)).2
  have hA : HasDerivAt A A' t := hasDerivAt_matrix_mul hinv_deriv (hu.hasDerivAt_snd t)
  have hB : HasDerivAt B B' t := hasDerivAt_matrix_mul hinv_deriv (hw.hasDerivAt_snd t)
  have hf2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (A s * B s).trace)
      ((1 / 2 : ℝ) * (A' * B t + A t * B').trace) t :=
    (hasDerivAt_trace (hasDerivAt_matrix_mul hA hB)).const_mul (1 / 2 : ℝ)
  have heq_fn : (fun s ↦ mvnFisherInner (S s) (u s) (w s)) =
      fun s ↦ ⟪(u s).1, (S s)⁻¹.toEuclideanLin (w s).1⟫ + (1 / 2 : ℝ) * (A s * B s).trace := by
    ext s
    simp only [mvnFisherInner_def, A, B, Matrix.mul_assoc]
  rw [heq_fn]
  have hsum := hf1.fun_add hf2
  have h1_u : ⟪(dS t * (S t)⁻¹).toEuclideanLin (u t).1, (S t)⁻¹.toEuclideanLin (w t).1⟫ =
      ⟪(u t).1, ((S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSinv_symm.eq,
      hdS_symm.eq, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have h1_w : ⟪(u t).1, (S t)⁻¹.toEuclideanLin ((dS t * (S t)⁻¹).toEuclideanLin (w t).1)⟫ =
      ⟪(u t).1, ((S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1⟫ := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have h1_neg : ⟪(u t).1, (-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1⟫ =
      -⟪(u t).1, ((S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1⟫ := by
    have hneg : -(S t)⁻¹ * dS t * (S t)⁻¹ = -((S t)⁻¹ * dS t * (S t)⁻¹) := by
      simp
    rw [hneg, map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, inner_neg_right]
  have h1_simp :
      ⟪(mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1, (S t)⁻¹.toEuclideanLin (w t).1⟫ +
        ⟪(u t).1, (-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1 +
          (S t)⁻¹.toEuclideanLin (mvnParallelRHS (S t) (dμ t) (dS t) (w t)).1⟫ =
      (1 / 2 : ℝ) * ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
        (S t)⁻¹.toEuclideanLin (w t).1⟫ +
      (1 / 2 : ℝ) * ⟪(u t).1,
        (S t)⁻¹.toEuclideanLin ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ := by
    rw [mvnParallelRHS_fst, mvnParallelRHS_fst, inner_add_right, h1_neg,
      inner_smul_left, RCLike.conj_to_real, inner_add_left, h1_u,
      map_smul (Matrix.toEuclideanLin (S t)⁻¹), inner_smul_right,
      map_add (Matrix.toEuclideanLin (S t)⁻¹), inner_add_right, h1_w]
    ring
  let X : Matrix ι ι ℝ := (S t)⁻¹ * (u t).2
  let Y : Matrix ι ι ℝ := (S t)⁻¹ * (w t).2
  let K : Matrix ι ι ℝ := (S t)⁻¹ * dS t
  let U_out : Matrix ι ι ℝ := (S t)⁻¹ * (mvnOuter (dμ t) (u t).1 + mvnOuter (u t).1 (dμ t))
  let W_out : Matrix ι ι ℝ := (S t)⁻¹ * (mvnOuter (dμ t) (w t).1 + mvnOuter (w t).1 (dμ t))
  have hA'_eq : A' = (1 / 2 : ℝ) • (X * K - K * X) - (1 / 2 : ℝ) • U_out := by
    dsimp only [A', X, K, U_out]
    rw [mvnParallelRHS_snd, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_mul,
      Matrix.neg_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hB'_eq : B' = (1 / 2 : ℝ) • (Y * K - K * Y) - (1 / 2 : ℝ) • W_out := by
    dsimp only [B', Y, K, W_out]
    rw [mvnParallelRHS_snd, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_mul,
      Matrix.neg_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hK_tr : ((X * K - K * X) * Y + X * (Y * K - K * Y)).trace = 0 := by
    have hmat : (X * K - K * X) * Y + X * (Y * K - K * Y) = (X * Y) * K - K * (X * Y) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    rw [hmat, Matrix.trace_sub, Matrix.trace_mul_comm (X * Y) K, sub_self]
  have hU_tr : (U_out * Y).trace =
      2 * ⟪(u t).1, (S t)⁻¹.toEuclideanLin
        ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ := by
    dsimp only [U_out, Y]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have ht1 : ((S t)⁻¹ * mvnOuter (dμ t) (u t).1 * ((S t)⁻¹ * (w t).2)).trace =
        ⟪(u t).1, (S t)⁻¹.toEuclideanLin
          ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ := by
      simpa only [Matrix.mul_assoc] using
        trace_inv_mul_mvnOuter_mul_inv_mul hS_symm hw2_symm (dμ t) (u t).1
    have ht2 : ((S t)⁻¹ * mvnOuter (u t).1 (dμ t) * ((S t)⁻¹ * (w t).2)).trace =
        ⟪(u t).1, (S t)⁻¹.toEuclideanLin
          ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ := by
      have hraw := trace_inv_mul_mvnOuter_mul_inv_mul hS_symm hw2_symm (u t).1 (dμ t)
      have hsym : ((S t)⁻¹ * (w t).2 * (S t)⁻¹).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_mul, hSinv_symm.eq, hw2_symm.eq, Matrix.mul_assoc]
      have hadj : ⟪dμ t, ((S t)⁻¹ * (w t).2 * (S t)⁻¹).toEuclideanLin (u t).1⟫ =
          ⟪(u t).1, ((S t)⁻¹ * (w t).2 * (S t)⁻¹).toEuclideanLin (dμ t)⟫ := by
        rw [real_inner_comm, ← LinearMap.adjoint_inner_left,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
      have hadj' : ⟪dμ t, (S t)⁻¹.toEuclideanLin
            ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (u t).1))⟫ =
          ⟪(u t).1, (S t)⁻¹.toEuclideanLin
            ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ := by
        simpa only [Matrix.mul_assoc, toEuclideanLin_mul_apply] using hadj
      simpa only [Matrix.mul_assoc] using hraw.trans hadj'
    rw [ht1, ht2]
    ring
  have hW_tr : (X * W_out).trace =
      2 * ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
        (S t)⁻¹.toEuclideanLin (w t).1⟫ := by
    rw [Matrix.trace_mul_comm X W_out]
    dsimp only [W_out, X]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have ht1 : ((S t)⁻¹ * mvnOuter (dμ t) (w t).1 * ((S t)⁻¹ * (u t).2)).trace =
        ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
          (S t)⁻¹.toEuclideanLin (w t).1⟫ := by
      have hraw := trace_inv_mul_mvnOuter_mul_inv_mul hS_symm hu2_symm (dμ t) (w t).1
      have hadj : ⟪(w t).1, (S t)⁻¹.toEuclideanLin
            ((u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ =
          ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
            (S t)⁻¹.toEuclideanLin (w t).1⟫ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm.eq, real_inner_comm]
      simpa only [Matrix.mul_assoc] using hraw.trans hadj
    have ht2 : ((S t)⁻¹ * mvnOuter (w t).1 (dμ t) * ((S t)⁻¹ * (u t).2)).trace =
        ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
          (S t)⁻¹.toEuclideanLin (w t).1⟫ := by
      have hraw := trace_inv_mul_mvnOuter_mul_inv_mul hS_symm hu2_symm (w t).1 (dμ t)
      have hsym : ((S t)⁻¹ * (u t).2 * (S t)⁻¹).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_mul, hSinv_symm.eq, hu2_symm.eq, Matrix.mul_assoc]
      have hadj1 : ⟪dμ t, ((S t)⁻¹ * (u t).2 * (S t)⁻¹).toEuclideanLin (w t).1⟫ =
          ⟪(w t).1, ((S t)⁻¹ * (u t).2 * (S t)⁻¹).toEuclideanLin (dμ t)⟫ := by
        rw [real_inner_comm, ← LinearMap.adjoint_inner_left,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
      have hadj2 : ⟪(w t).1, (S t)⁻¹.toEuclideanLin
            ((u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫ =
          ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
            (S t)⁻¹.toEuclideanLin (w t).1⟫ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm.eq, real_inner_comm]
      have hrew : ((S t)⁻¹ * mvnOuter (w t).1 (dμ t) * ((S t)⁻¹ * (u t).2)).trace =
          ⟪dμ t, ((S t)⁻¹ * (u t).2 * (S t)⁻¹).toEuclideanLin (w t).1⟫ := by
        simpa only [Matrix.mul_assoc, toEuclideanLin_mul_apply] using hraw
      rw [hrew, hadj1]
      simpa only [toEuclideanLin_mul_apply] using hadj2
    rw [ht1, ht2]
    ring
  have hf2_simp : (1 / 2 : ℝ) * (A' * B t + A t * B').trace =
      -((1 / 2 : ℝ) * ⟪(u t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)),
          (S t)⁻¹.toEuclideanLin (w t).1⟫ +
        (1 / 2 : ℝ) * ⟪(u t).1,
          (S t)⁻¹.toEuclideanLin ((w t).2.toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)))⟫) := by
    have hAB_eq : A' * B t + A t * B' =
        (1 / 2 : ℝ) • ((X * K - K * X) * Y + X * (Y * K - K * Y)) -
          (1 / 2 : ℝ) • (U_out * Y + X * W_out) := by
      change A' * Y + X * B' = _
      rw [hA'_eq, hB'_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hAB_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hK_tr, mul_zero, zero_sub, Matrix.trace_add, hU_tr, hW_tr]
    ring
  have hzero :
      (⟪(mvnParallelRHS (S t) (dμ t) (dS t) (u t)).1, (S t)⁻¹.toEuclideanLin (w t).1⟫ +
        ⟪(u t).1, (-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (w t).1 +
          (S t)⁻¹.toEuclideanLin (mvnParallelRHS (S t) (dμ t) (dS t) (w t)).1⟫) +
        (1 / 2 : ℝ) * (A' * B t + A t * B').trace = 0 := by
    rw [h1_simp, hf2_simp]
    ring
  rwa [hzero] at hsum

/-- Conservation of the Fisher inner product between any two parallel-transported tangent fields:
`mvnFisherInner (S t₁) (u t₁) (w t₁) = mvnFisherInner (S t₂) (u t₂) (w t₂)` for all `t₁, t₂`. -/
theorem mvnFisherInner_eq_of_parallelTransport {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u w : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (hw : IsMVNParallelTransport μ dμ S dS w)
    (t₁ t₂ : ℝ) :
    mvnFisherInner (S t₁) (u t₁) (w t₁) = mvnFisherInner (S t₂) (u t₂) (w t₂) :=
  eq_of_hasDerivAt_zero (hasDerivAt_mvnFisherInner_of_parallelTransport hu hw) t₁ t₂

/-- Conservation of squared Fisher norm `mvnFisherNormSq` under parallel transport. -/
theorem mvnFisherNormSq_eq_of_parallelTransport {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t₁ t₂ : ℝ) :
    mvnFisherNormSq (S t₁) (u t₁) = mvnFisherNormSq (S t₂) (u t₂) := by
  rw [mvnFisherNormSq_def, mvnFisherNormSq_def]
  exact mvnFisherInner_eq_of_parallelTransport hu hu t₁ t₂

/-- Conservation of Fisher norm `mvnFisherNorm` under parallel transport (in particular, backward
transport from `t = 1` to `t = 0` preserves tangent norms). -/
theorem mvnFisherNorm_eq_of_parallelTransport {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsMVNParallelTransport μ dμ S dS u) (t₁ t₂ : ℝ) :
    mvnFisherNorm (S t₁) (u t₁) = mvnFisherNorm (S t₂) (u t₂) := by
  rw [mvnFisherNorm_def, mvnFisherNormSq_eq_of_parallelTransport hu t₁ t₂, ← mvnFisherNorm_def]

/-- Conservation of the Fisher inner product along an origin geodesic `IsOriginFirstOrderGeodesic`
under `IsOriginParallelTransport`. -/
theorem mvnFisherInner_eq_of_originParallelTransport {x : EuclideanSpace ℝ ι}
    {B : Matrix ι ι ℝ} {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (hg : IsOriginFirstOrderGeodesic x B μ S) {u w : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsOriginParallelTransport x B μ S u) (hw : IsOriginParallelTransport x B μ S w)
    (t₁ t₂ : ℝ) :
    mvnFisherInner (S t₁) (u t₁) (w t₁) = mvnFisherInner (S t₂) (u t₂) (w t₂) :=
  mvnFisherInner_eq_of_parallelTransport
    ((isMVNParallelTransport_origin_iff hg u).mpr hu)
    ((isMVNParallelTransport_origin_iff hg w).mpr hw) t₁ t₂

/-- Conservation of the Fisher norm along an origin geodesic `IsOriginFirstOrderGeodesic` under
`IsOriginParallelTransport`. -/
theorem mvnFisherNorm_eq_of_originParallelTransport {x : EuclideanSpace ℝ ι}
    {B : Matrix ι ι ℝ} {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (hg : IsOriginFirstOrderGeodesic x B μ S) {u : ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hu : IsOriginParallelTransport x B μ S u) (t₁ t₂ : ℝ) :
    mvnFisherNorm (S t₁) (u t₁) = mvnFisherNorm (S t₂) (u t₂) :=
  mvnFisherNorm_eq_of_parallelTransport ((isMVNParallelTransport_origin_iff hg u).mpr hu) t₁ t₂

/-- **Auto-parallelism characterization of MVN geodesics**: a curve `(μ, S)` with velocity
`(dμ, dS)` satisfies the second-order geodesic equations `IsMVNGeodesic` if and only if `(dμ, dS)`
is parallel transported along itself. -/
theorem isMVNParallelTransport_self_iff_isMVNGeodesic (μ dμ : ℝ → EuclideanSpace ℝ ι)
    (S dS : ℝ → Matrix ι ι ℝ) :
    IsMVNParallelTransport μ dμ S dS (fun t ↦ (dμ t, dS t)) ↔ IsMVNGeodesic μ dμ S dS := by
  have hrhs : ∀ t : ℝ, mvnParallelRHS (S t) (dμ t) (dS t) (dμ t, dS t) =
      ((dS t * (S t)⁻¹).toEuclideanLin (dμ t),
        dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) := fun t ↦ by
    refine Prod.ext ?_ ?_
    · simp only [mvnParallelRHS_fst, ← toEuclideanLin_mul_apply]
      rw [← two_smul ℝ, smul_smul]
      norm_num
    · simp only [mvnParallelRHS_snd]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring
  rw [isMVNParallelTransport_iff, isMVNGeodesic_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hrhs t]
  constructor
  · rintro ⟨hS, hdS, _, hμ', hS', hdμ', hdS'⟩
    exact ⟨hS, hdS, hμ', hS', hdμ', hdS'⟩
  · rintro ⟨hS, hdS, hμ', hS', hdμ', hdS'⟩
    exact ⟨hS, hdS, hdS, hμ', hS', hdμ', hdS'⟩

/-- Every `IsMVNGeodesic` parallel-transports its own velocity field `(dμ, dS)`. -/
theorem IsMVNGeodesic.isMVNParallelTransport {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) :
    IsMVNParallelTransport μ dμ S dS (fun t ↦ (dμ t, dS t)) :=
  (isMVNParallelTransport_self_iff_isMVNGeodesic μ dμ S dS).mpr hg

end ParallelTransport

/-! ### Jacobi field sensitivity and optimal shooting step size -/

section JacobiAndStepSize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (r : m) (c : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      change ‖M r c‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M r c)

private lemma hasDerivAt_mvnEriksenExp_perturb_entry (t : ℝ)
    (x dx : EuclideanSpace ℝ ι) (B dB : Matrix ι ι ℝ) (τ : ℝ) (r c : ι ⊕ Unit ⊕ ι) :
    HasDerivAt (fun s : ℝ ↦ mvnEriksenExp t (x + s • dx) (B + s • dB) r c)
      (TauCeti.expFDeriv ℝ (t • mvnEriksenGenerator (x + τ • dx) (B + τ • dB))
        (t • mvnEriksenGenerator dx dB) r c) τ := by
  let A₀ : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ := t • mvnEriksenGenerator x B
  let A₁ : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ := t • mvnEriksenGenerator dx dB
  have hlin := ((hasDerivAt_id τ).smul_const A₁).const_add A₀
  have hgen : ∀ s : ℝ, t • mvnEriksenGenerator (x + s • dx) (B + s • dB) = A₀ + s • A₁ :=
    fun s ↦ by
      rw [mvnEriksenGenerator_add, mvnEriksenGenerator_smul, smul_add, smul_comm t s]
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (A₀ + τ • A₁)).comp_hasDerivAt τ hlin
  have hentry := (matrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt τ hexp
  have heq : (fun s : ℝ ↦ mvnEriksenExp t (x + s • dx) (B + s • dB) r c) =
      fun s : ℝ ↦ (matrixEntryCLM r c) (NormedSpace.exp (A₀ + id s • A₁)) := by
    ext s
    rw [mvnEriksenExp_def, hgen s]
    rfl
  rw [heq, hgen τ]
  simp only [Function.comp_def, one_smul] at hentry
  exact hentry

private lemma differentiableAt_mvnOriginCanonicalGeodesic_perturb (t : ℝ)
    (x dx : EuclideanSpace ℝ ι) (B dB : Matrix ι ι ℝ) (τ : ℝ) :
    DifferentiableAt ℝ
        (fun s : ℝ ↦ (mvnOriginCanonicalGeodesic t (x + s • dx) (B + s • dB)).1) τ ∧
      DifferentiableAt ℝ
        (fun s : ℝ ↦ (mvnOriginCanonicalGeodesic t (x + s • dx) (B + s • dB)).2) τ := by
  have hE_entry := hasDerivAt_mvnEriksenExp_perturb_entry t x dx B dB τ
  constructor
  · refine (hasDerivAt_euclidean_iff (v := WithLp.toLp 2 fun i ↦
      TauCeti.expFDeriv ℝ (t • mvnEriksenGenerator (x + τ • dx) (B + τ • dB))
        (t • mvnEriksenGenerator dx dB) (Sum.inl i) (Sum.inr (Sum.inl ()))).mpr
      fun i ↦ ?_).differentiableAt
    simpa only [mvnOriginCanonicalGeodesic_fst_apply] using
      hE_entry (Sum.inl i) (Sum.inr (Sum.inl ()))
  · refine (hasDerivAt_matrix_iff (F' := Matrix.of fun i j ↦
      TauCeti.expFDeriv ℝ (t • mvnEriksenGenerator (x + τ • dx) (B + τ • dB))
        (t • mvnEriksenGenerator dx dB) (Sum.inl i) (Sum.inl j)).mpr
      fun i j ↦ ?_).differentiableAt
    simpa only [mvnOriginCanonicalGeodesic_snd_apply, Matrix.of_apply] using
      hE_entry (Sum.inl i) (Sum.inl j)

/-- Fréchet differentiability of the mean component of
`mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)` at `τ = 0` for any symmetric `B`. -/
theorem differentiableAt_mvnOriginGeodesic_perturb_fst {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x dx : EuclideanSpace ℝ ι) (dB : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ (mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)).1) 0 := by
  obtain ⟨hδ, hΔ⟩ := differentiableAt_mvnOriginCanonicalGeodesic_perturb t x dx B dB 0
  have hΔ0_pd :
      ((mvnOriginCanonicalGeodesic t (x + (0 : ℝ) • dx) (B + (0 : ℝ) • dB)).2).PosDef := by
    simpa only [zero_smul, add_zero] using posDef_mvnOriginCanonicalGeodesic_snd hB t x
  have hinv : DifferentiableAt ℝ
      (fun τ : ℝ ↦ (mvnOriginCanonicalGeodesic t (x + τ • dx) (B + τ • dB)).2⁻¹) 0 :=
    (hasDerivAt_matrix_inv hΔ.hasDerivAt (isUnit_of_posDef hΔ0_pd)).differentiableAt
  have heq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)).1) =
      fun τ ↦ (mvnOriginCanonicalGeodesic t (x + τ • dx) (B + τ • dB)).2⁻¹.toEuclideanLin
        (mvnOriginCanonicalGeodesic t (x + τ • dx) (B + τ • dB)).1 := by
    ext τ i
    rw [mvnOriginGeodesic_fst]
  rw [heq]
  exact (hasDerivAt_toEuclideanLin hinv.hasDerivAt hδ.hasDerivAt).differentiableAt

/-- Fréchet differentiability of the covariance component of
`mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)` at `τ = 0` for any symmetric `B`. -/
theorem differentiableAt_mvnOriginGeodesic_perturb_snd {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x dx : EuclideanSpace ℝ ι) (dB : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ (mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)).2) 0 := by
  have hΔ := (differentiableAt_mvnOriginCanonicalGeodesic_perturb t x dx B dB 0).2
  have hΔ0_pd :
      ((mvnOriginCanonicalGeodesic t (x + (0 : ℝ) • dx) (B + (0 : ℝ) • dB)).2).PosDef := by
    simpa only [zero_smul, add_zero] using posDef_mvnOriginCanonicalGeodesic_snd hB t x
  have heq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)).2) =
      fun τ ↦ (mvnOriginCanonicalGeodesic t (x + τ • dx) (B + τ • dB)).2⁻¹ := by
    ext τ i j
    rw [mvnOriginGeodesic_snd]
  rw [heq]
  exact (hasDerivAt_matrix_inv hΔ.hasDerivAt (isUnit_of_posDef hΔ0_pd)).differentiableAt

/-- Joint Fréchet differentiability of `τ ↦ mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)` at
`τ = 0` for any symmetric `B`. -/
theorem differentiableAt_mvnOriginGeodesic_perturb {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x dx : EuclideanSpace ℝ ι) (dB : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ mvnOriginGeodesic t (x + τ • dx) (B + τ • dB)) 0 :=
  (differentiableAt_mvnOriginGeodesic_perturb_fst hB t x dx dB).prodMk
    (differentiableAt_mvnOriginGeodesic_perturb_snd hB t x dx dB)

/-- The Jacobi field `J(t) = (d/dτ)|_{τ=0} G(t (v + τ Δv))` along the origin geodesic with initial
velocity `v` in response to an initial velocity perturbation `Δv`. -/
def mvnJacobiField (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).1) 0,
    deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2) 0)

/-- Defining formula for `mvnJacobiField`. -/
theorem mvnJacobiField_def (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnJacobiField v Δv t =
      (deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).1) 0,
        deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2) 0) := by
  rfl

@[simp, grind =]
theorem mvnJacobiField_fst (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    (mvnJacobiField v Δv t).1 =
      deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).1) 0 := by rfl

@[simp, grind =]
theorem mvnJacobiField_snd (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    (mvnJacobiField v Δv t).2 =
      deriv (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2) 0 := by rfl

/-- Exact derivative of the mean component of `mvnOriginGeodesic` at `τ = 0` equals
`(mvnJacobiField v Δv t).1`. -/
theorem hasDerivAt_mvnOriginGeodesic_perturb_fst {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).1)
      (mvnJacobiField v Δv t).1 0 :=
  (differentiableAt_mvnOriginGeodesic_perturb_fst hv t v.1 Δv.1 Δv.2).hasDerivAt

/-- Exact derivative of the covariance component of `mvnOriginGeodesic` at `τ = 0` equals
`(mvnJacobiField v Δv t).2`. -/
theorem hasDerivAt_mvnOriginGeodesic_perturb_snd {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2)
      (mvnJacobiField v Δv t).2 0 :=
  (differentiableAt_mvnOriginGeodesic_perturb_snd hv t v.1 Δv.1 Δv.2).hasDerivAt

/-- Exact joint derivative of `τ ↦ mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)` at
`τ = 0` equals `mvnJacobiField v Δv t`. -/
theorem hasDerivAt_mvnOriginGeodesic_perturb {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2))
      (mvnJacobiField v Δv t) 0 :=
  (hasDerivAt_mvnOriginGeodesic_perturb_fst hv Δv t).prodMk
    (hasDerivAt_mvnOriginGeodesic_perturb_snd hv Δv t)

/-- Finite-difference directional derivative limit for the mean component of `mvnJacobiField`. -/
theorem tendsto_slope_mvnOriginGeodesic_perturb_fst {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • ((mvnOriginGeodesic t (v.1 + ε • Δv.1) (v.2 + ε • Δv.2)).1 -
          (mvnOriginGeodesic t v.1 v.2).1))
      (nhdsWithin 0 {0}ᶜ) (nhds (mvnJacobiField v Δv t).1) := by
  have hd :=
    hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_mvnOriginGeodesic_perturb_fst hv Δv t)
  simpa only [zero_add, zero_smul, add_zero] using hd

/-- Finite-difference directional derivative limit for the covariance component of
`mvnJacobiField`. -/
theorem tendsto_slope_mvnOriginGeodesic_perturb_snd {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • ((mvnOriginGeodesic t (v.1 + ε • Δv.1) (v.2 + ε • Δv.2)).2 -
          (mvnOriginGeodesic t v.1 v.2).2))
      (nhdsWithin 0 {0}ᶜ) (nhds (mvnJacobiField v Δv t).2) := by
  have hmat := hasDerivAt_matrix_iff.mp (hasDerivAt_mvnOriginGeodesic_perturb_snd hv Δv t)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hmat i j)
  simpa only [zero_add, zero_smul, add_zero, Matrix.smul_apply, Matrix.sub_apply] using hd

/-- Finite-difference directional derivative limit defining `mvnJacobiField v Δv t` as `ε → 0`. -/
theorem tendsto_slope_mvnOriginGeodesic_perturb {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • (mvnOriginGeodesic t (v.1 + ε • Δv.1) (v.2 + ε • Δv.2) -
          mvnOriginGeodesic t v.1 v.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (mvnJacobiField v Δv t)) :=
  (tendsto_slope_mvnOriginGeodesic_perturb_fst hv Δv t).prodMk_nhds
    (tendsto_slope_mvnOriginGeodesic_perturb_snd hv Δv t)

/-- Endpoint (`t = 1`) finite-difference Jacobi sensitivity limit for shooting updates. -/
theorem tendsto_slope_mvnOriginGeodesic_perturb_one {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • (mvnOriginGeodesic 1 (v.1 + ε • Δv.1) (v.2 + ε • Δv.2) -
          mvnOriginGeodesic 1 v.1 v.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (mvnJacobiField v Δv 1)) :=
  tendsto_slope_mvnOriginGeodesic_perturb hv Δv 1

/-- At `t = 0`, every Jacobi field vanishes (`mvnJacobiField v Δv 0 = (0, 0)`). -/
@[simp, grind =]
theorem mvnJacobiField_zero_time (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnJacobiField v Δv 0 = (0, 0) := by
  have h1 : (fun τ : ℝ ↦ (mvnOriginGeodesic 0 (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).1) =
      fun _ ↦ 0 := by
    ext τ i; simp
  have h2 : (fun τ : ℝ ↦ (mvnOriginGeodesic 0 (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2) =
      fun _ ↦ 1 := by
    ext τ i j; simp
  rw [mvnJacobiField_def, h1, h2]
  exact Prod.ext (deriv_const 0 0) (deriv_const 0 1)

/-- Scaling homogeneity of `mvnJacobiField` in the perturbation direction `Δv`:
`mvnJacobiField v (c • Δv) t = c • mvnJacobiField v Δv t`. -/
theorem mvnJacobiField_smul_dir {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hv : v.2.IsSymm)
    (c : ℝ) (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnJacobiField v (c • Δv) t = c • mvnJacobiField v Δv t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ * c) (1 * c) 0 := (hasDerivAt_id (0 : ℝ)).mul_const c
  rw [one_mul] at hlin
  have h1_eq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • (c • Δv).1)
      (v.2 + τ • (c • Δv).2)).1) =
      (fun s : ℝ ↦ (mvnOriginGeodesic t (v.1 + s • Δv.1) (v.2 + s • Δv.2)).1) ∘
        fun τ : ℝ ↦ τ * c := by
    ext τ i
    simp [smul_smul, mul_comm]
  have h2_eq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • (c • Δv).1)
      (v.2 + τ • (c • Δv).2)).2) =
      (fun s : ℝ ↦ (mvnOriginGeodesic t (v.1 + s • Δv.1) (v.2 + s • Δv.2)).2) ∘
        fun τ : ℝ ↦ τ * c := by
    ext τ i j
    simp [smul_smul, mul_comm]
  have hd1_0 := hasDerivAt_mvnOriginGeodesic_perturb_fst hv Δv t
  have hd2_0 := hasDerivAt_mvnOriginGeodesic_perturb_snd hv Δv t
  rw [← zero_mul c] at hd1_0 hd2_0
  have hd1 := hd1_0.scomp 0 hlin
  have hd2 := hd2_0.scomp 0 hlin
  rw [← h1_eq] at hd1
  rw [← h2_eq] at hd2
  exact Prod.ext hd1.deriv hd2.deriv

/-- When `v.2` and `Δv.2` are symmetric, the covariance component `(mvnJacobiField v Δv t).2` is
symmetric. -/
theorem isSymm_mvnJacobiField_snd {v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : v.2.IsSymm) (hΔv : Δv.2.IsSymm) (t : ℝ) :
    (mvnJacobiField v Δv t).2.IsSymm := by
  have hd := hasDerivAt_mvnOriginGeodesic_perturb_snd hv Δv t
  have hdt := hasDerivAt_matrix_transpose hd
  have hsymm_fn : (fun τ : ℝ ↦ ((mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2)ᵀ) =
      fun τ : ℝ ↦ (mvnOriginGeodesic t (v.1 + τ • Δv.1) (v.2 + τ • Δv.2)).2 := by
    ext τ i j
    exact (isSymm_mvnOriginGeodesic_snd (hv.add (hΔv.smul τ)) t (v.1 + τ • Δv.1)).apply i j
  rw [hsymm_fn] at hdt
  exact hdt.unique hd

/-- Exact evaluation of `mvnJacobiField` at zero base velocity `v = (0, 0)`:
`mvnJacobiField (0, 0) Δv t = (t • Δv.1, t • Δv.2)`. -/
theorem mvnJacobiField_zero_base (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnJacobiField (0, 0) Δv t = (t • Δv.1, t • Δv.2) := by
  let A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ := mvnEriksenGenerator Δv.1 Δv.2
  have hE_entry : ∀ r c : ι ⊕ Unit ⊕ ι,
      HasDerivAt (fun τ : ℝ ↦ mvnEriksenExp t (τ • Δv.1) (τ • Δv.2) r c) ((t • A) r c) 0 := by
    intro r c
    have hexp := hasDerivAt_exp_smul_const' (t • A) (0 : ℝ)
    have hentry := (matrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hexp
    have heq : (fun τ : ℝ ↦ mvnEriksenExp t (τ • Δv.1) (τ • Δv.2) r c) =
        fun τ : ℝ ↦ (matrixEntryCLM r c) (NormedSpace.exp (τ • (t • A))) := by
      ext τ
      rw [mvnEriksenExp_def, mvnEriksenGenerator_smul, smul_smul, mul_comm, smul_smul]
      rfl
    rw [heq]
    simp only [Function.comp_def, zero_smul, NormedSpace.exp_zero, mul_one] at hentry
    exact hentry
  have hδ_deriv : HasDerivAt (fun τ : ℝ ↦ (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).1)
      (t • Δv.1) 0 := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    have hi := hE_entry (Sum.inl i) (Sum.inr (Sum.inl ()))
    simpa only [mvnOriginCanonicalGeodesic_fst_apply, Matrix.smul_apply, A,
      mvnEriksenGenerator_inl_mid, PiLp.smul_apply, smul_eq_mul] using hi
  have hΔ_deriv : HasDerivAt (fun τ : ℝ ↦ (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).2)
      (-(t • Δv.2)) 0 := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hij := hE_entry (Sum.inl i) (Sum.inl j)
    simpa only [mvnOriginCanonicalGeodesic_snd_apply, Matrix.smul_apply, Matrix.neg_apply, A,
      mvnEriksenGenerator_inl_inl, smul_eq_mul, mul_neg] using hij
  have hΔ0 : (mvnOriginCanonicalGeodesic t ((0 : ℝ) • Δv.1) ((0 : ℝ) • Δv.2)).2 = 1 := by
    simp
  have hδ0 : (mvnOriginCanonicalGeodesic t ((0 : ℝ) • Δv.1) ((0 : ℝ) • Δv.2)).1 = 0 := by
    simp
  have hinv_deriv :
      HasDerivAt (fun τ : ℝ ↦ (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).2⁻¹)
        (t • Δv.2) 0 := by
    have hinv := hasDerivAt_matrix_inv hΔ_deriv (hΔ0 ▸ isUnit_one)
    rw [hΔ0, inv_one] at hinv
    have hval : -(1 : Matrix ι ι ℝ) * -(t • Δv.2) * 1 = t • Δv.2 := by simp
    rwa [hval] at hinv
  have hμ_deriv :
      HasDerivAt (fun τ : ℝ ↦ (mvnOriginGeodesic t (0 + τ • Δv.1) (0 + τ • Δv.2)).1)
        (t • Δv.1) 0 := by
    have heq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (0 + τ • Δv.1) (0 + τ • Δv.2)).1) =
        fun τ ↦ (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).2⁻¹.toEuclideanLin
          (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).1 := by
      ext τ i
      simp [mvnOriginGeodesic_fst]
    rw [heq]
    have hlin := hasDerivAt_toEuclideanLin hinv_deriv hδ_deriv
    rw [hδ0, hΔ0, inv_one] at hlin
    simpa only [map_zero, zero_add, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply] using hlin
  have hS_deriv :
      HasDerivAt (fun τ : ℝ ↦ (mvnOriginGeodesic t (0 + τ • Δv.1) (0 + τ • Δv.2)).2)
        (t • Δv.2) 0 := by
    have heq : (fun τ : ℝ ↦ (mvnOriginGeodesic t (0 + τ • Δv.1) (0 + τ • Δv.2)).2) =
        fun τ ↦ (mvnOriginCanonicalGeodesic t (τ • Δv.1) (τ • Δv.2)).2⁻¹ := by
      ext τ i j
      simp [mvnOriginGeodesic_snd]
    rwa [heq]
  exact Prod.ext hμ_deriv.deriv hS_deriv.deriv

/-- Optimal linearized shooting step size `s = ⟨θ_t - g, j⟩_g / ⟨j, j⟩_g` projecting the
endpoint residual `θ_t - g` onto the Jacobi sensitivity direction `j` in the Fisher inner product
at `g`. -/
def mvnShootingStepSize (θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : ℝ :=
  mvnFisherInner g.2 (θ_t - g) j / mvnFisherNormSq g.2 j

/-- Defining formula for `mvnShootingStepSize`. -/
theorem mvnShootingStepSize_def (θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnShootingStepSize θ_t g j =
      mvnFisherInner g.2 (θ_t - g) j / mvnFisherNormSq g.2 j := by rfl

/-- Fisher-orthogonality of the post-step linearized residual `(θ_t - g) - s* • j` to `j` at
`s* = mvnShootingStepSize θ_t g j`. -/
theorem mvnFisherInner_sub_mvnShootingStepSize_smul {θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hg : g.2.PosDef) (hj_symm : j.2.IsSymm) (hj_ne : j ≠ 0) :
    mvnFisherInner g.2 ((θ_t - g) - mvnShootingStepSize θ_t g j • j) j = 0 := by
  have hj_sq_ne : mvnFisherNormSq g.2 j ≠ 0 :=
    (mvnFisherNormSq_eq_zero_iff hg hj_symm).not.mpr hj_ne
  rw [mvnFisherInner_sub_left, mvnFisherInner_smul_left, mvnShootingStepSize_def,
    ← mvnFisherNormSq_def, div_mul_cancel₀ _ hj_sq_ne, sub_self]

/-- Exact Pythagorean identity for the squared Fisher residual norm
`mvnFisherNormSq g.2 ((θ_t - g) - s • j)` around `s* = mvnShootingStepSize θ_t g j`. -/
theorem mvnFisherNormSq_sub_smul_eq {θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hg : g.2.PosDef) (hj_symm : j.2.IsSymm) (hj_ne : j ≠ 0) (s : ℝ) :
    mvnFisherNormSq g.2 ((θ_t - g) - s • j) =
      mvnFisherNormSq g.2 ((θ_t - g) - mvnShootingStepSize θ_t g j • j) +
        (s - mvnShootingStepSize θ_t g j) ^ 2 * mvnFisherNormSq g.2 j := by
  set s₀ := mvnShootingStepSize θ_t g j
  set r₀ := (θ_t - g) - s₀ • j
  have hdecomp : (θ_t - g) - s • j = r₀ - (s - s₀) • j := by
    dsimp only [r₀]
    rw [sub_smul]
    abel
  have horth : mvnFisherInner g.2 r₀ j = 0 :=
    mvnFisherInner_sub_mvnShootingStepSize_smul hg hj_symm hj_ne
  have horth' : mvnFisherInner g.2 j r₀ = 0 := by
    rw [mvnFisherInner_comm (isSymm_of_posDef hg), horth]
  have h1 : mvnFisherInner g.2 (r₀ - (s - s₀) • j) (r₀ - (s - s₀) • j) =
      mvnFisherInner g.2 r₀ (r₀ - (s - s₀) • j) -
        (s - s₀) * mvnFisherInner g.2 j (r₀ - (s - s₀) • j) := by
    rw [mvnFisherInner_sub_left, mvnFisherInner_smul_left]
  have h2 : mvnFisherInner g.2 r₀ (r₀ - (s - s₀) • j) =
      mvnFisherInner g.2 r₀ r₀ - (s - s₀) * mvnFisherInner g.2 r₀ j := by
    rw [mvnFisherInner_sub_right, mvnFisherInner_smul_right]
  have h3 : mvnFisherInner g.2 j (r₀ - (s - s₀) • j) =
      mvnFisherInner g.2 j r₀ - (s - s₀) * mvnFisherInner g.2 j j := by
    rw [mvnFisherInner_sub_right, mvnFisherInner_smul_right]
  rw [hdecomp, mvnFisherNormSq_def, h1, h2, h3, horth, horth', ← mvnFisherNormSq_def,
    ← mvnFisherNormSq_def]
  ring

/-- Global optimality of `mvnShootingStepSize`: for all `s : ℝ`,
`s* = mvnShootingStepSize θ_t g j` minimizes `mvnFisherNormSq g.2 ((θ_t - g) - s • j)`. -/
theorem mvnFisherNormSq_mvnShootingStepSize_le {θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hg : g.2.PosDef) (hj_symm : j.2.IsSymm) (hj_ne : j ≠ 0) (s : ℝ) :
    mvnFisherNormSq g.2 ((θ_t - g) - mvnShootingStepSize θ_t g j • j) ≤
      mvnFisherNormSq g.2 ((θ_t - g) - s • j) := by
  rw [mvnFisherNormSq_sub_smul_eq hg hj_symm hj_ne s]
  have hnn : 0 ≤ (s - mvnShootingStepSize θ_t g j) ^ 2 * mvnFisherNormSq g.2 j :=
    mul_nonneg (sq_nonneg _) (mvnFisherNormSq_nonneg hg hj_symm)
  linarith

/-- Unique global minimization of `s ↦ mvnFisherNormSq g.2 ((θ_t - g) - s • j)`: the minimum is
achieved if and only if `s = mvnShootingStepSize θ_t g j`. -/
theorem mvnFisherNormSq_sub_smul_le_iff {θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hg : g.2.PosDef) (hj_symm : j.2.IsSymm) (hj_ne : j ≠ 0) (s : ℝ) :
    mvnFisherNormSq g.2 ((θ_t - g) - s • j) ≤
        mvnFisherNormSq g.2 ((θ_t - g) - mvnShootingStepSize θ_t g j • j) ↔
      s = mvnShootingStepSize θ_t g j := by
  have hj_pos : 0 < mvnFisherNormSq g.2 j :=
    lt_of_le_of_ne (mvnFisherNormSq_nonneg hg hj_symm)
      (Ne.symm ((mvnFisherNormSq_eq_zero_iff hg hj_symm).not.mpr hj_ne))
  constructor
  · intro hle
    rw [mvnFisherNormSq_sub_smul_eq hg hj_symm hj_ne s] at hle
    have hprod_le : (s - mvnShootingStepSize θ_t g j) ^ 2 * mvnFisherNormSq g.2 j ≤ 0 := by
      linarith
    have hsq_le : (s - mvnShootingStepSize θ_t g j) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left hprod_le hj_pos
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · rintro rfl
    exact le_rfl

/-- Equality characterization for `s ↦ mvnFisherNormSq g.2 ((θ_t - g) - s • j)` attaining its
global minimum. -/
theorem mvnFisherNormSq_sub_smul_eq_iff {θ_t g j : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hg : g.2.PosDef) (hj_symm : j.2.IsSymm) (hj_ne : j ≠ 0) (s : ℝ) :
    mvnFisherNormSq g.2 ((θ_t - g) - s • j) =
        mvnFisherNormSq g.2 ((θ_t - g) - mvnShootingStepSize θ_t g j • j) ↔
      s = mvnShootingStepSize θ_t g j := by
  constructor
  · intro heq
    exact (mvnFisherNormSq_sub_smul_le_iff hg hj_symm hj_ne s).mp heq.le
  · rintro rfl
    rfl

end JacobiAndStepSize

/-! ### Concrete bivariate (`Fin 2`) witness -/

/-- Concrete bivariate (`Fin 2`) witness with nonzero initial velocity, non-diagonal symmetric
covariance velocity, nontrivial Jacobi sensitivity `mvnJacobiField (0, 0) Δv 1 = Δv ≠ 0`, and
unique optimal shooting step size `mvnShootingStepSize`. -/
theorem exists_bivariate_parallelTransport_jacobi_witness :
    ∃ (θ_t Δv : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ),
      Δv ≠ 0 ∧ Δv.2.IsSymm ∧
      mvnJacobiField (0, 0) Δv 1 = Δv ∧
      (∀ s : ℝ,
        mvnFisherNormSq (mvnOriginGeodesic 1 (0 : EuclideanSpace ℝ (Fin 2)) 0).2
            ((θ_t - mvnOriginGeodesic 1 0 0) - s • mvnJacobiField (0, 0) Δv 1) ≤
          mvnFisherNormSq (mvnOriginGeodesic 1 (0 : EuclideanSpace ℝ (Fin 2)) 0).2
            ((θ_t - mvnOriginGeodesic 1 0 0) -
              mvnShootingStepSize θ_t (mvnOriginGeodesic 1 0 0) (mvnJacobiField (0, 0) Δv 1) •
                mvnJacobiField (0, 0) Δv 1) ↔
        s = mvnShootingStepSize θ_t (mvnOriginGeodesic 1 0 0) (mvnJacobiField (0, 0) Δv 1)) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, -1]]
  let Δv : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ := (x, B)
  let θ_t : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
    (WithLp.toLp 2 ![(2 : ℝ), 1], Matrix.of ![![(3 : ℝ), 1], ![1, 2]])
  have hx : x ≠ 0 := fun h ↦ by
    have h0 : x 0 = 0 := by simp [h]
    norm_num [x] at h0
  have hΔv_ne : Δv ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hJ : mvnJacobiField (0, 0) Δv 1 = Δv := by
    rw [mvnJacobiField_zero_base, one_smul, one_smul]
  have hg_pd : (mvnOriginGeodesic 1 (0 : EuclideanSpace ℝ (Fin 2)) 0).2.PosDef := by
    simpa only [mvnOriginGeodesic_zero_vel] using Matrix.PosDef.one
  refine ⟨θ_t, Δv, hΔv_ne, hB, hJ, fun s ↦ ?_⟩
  rw [hJ]
  exact mvnFisherNormSq_sub_smul_le_iff hg_pd hB hΔv_ne s

end Papers.arxiv_2306_01278

end
