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

public import Papers.arxiv_2306_01278.AffineTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Geodesic Differential Equations, Affine Equivariance, and Constant Speed for Multivariate Normals

This module formalizes the Riemannian geodesic ordinary differential equations on the multivariate
normal (MVN) statistical manifold from Section 2.2 of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`): the second-order geodesic ODE system, equivariance under affine parameter
transformations and affine time reparameterizations, conservation of precision-weighted mean
momentum and Fisher speed along geodesics, integration to the first-order origin geodesic ODE
system, and the exact two-way equivalence between second-order and first-order origin geodesics.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.IsMVNGeodesic`,
  `Papers.arxiv_2306_01278.IsMVNGeodesic.affineParam`,
  `Papers.arxiv_2306_01278.IsMVNGeodesic.comp_affine`,
  `Papers.arxiv_2306_01278.IsMVNGeodesic.mvnFisherNormSq_eq`,
  `Papers.arxiv_2306_01278.IsMVNGeodesic.mvnFisherNorm_eq`: second-order MVN geodesic ODEs,
  affine parameter and time equivariance, and conservation of Fisher speed.
- `Papers.arxiv_2306_01278.IsOriginFirstOrderGeodesic`,
  `Papers.arxiv_2306_01278.IsOriginFirstOrderGeodesic.isMVNGeodesic`,
  `Papers.arxiv_2306_01278.IsMVNGeodesic.isOriginFirstOrderGeodesic`,
  `Papers.arxiv_2306_01278.isMVNGeodesic_origin_iff`: first-order origin geodesic ODEs and exact
  two-way equivalence with second-order geodesics starting at `(0, 1)`.

## Source correspondence

- `MVNgeodesics.tex`:
  - Second-order MVN geodesic equations and affine reduction to the origin:
    `\label{MVNgeodesics_base}`, `\label{affine_target}` (lines 205–225,
    `arXiv:2306.01278v1`).
  - First-order origin geodesic ODEs: `\label{MVNgeodesic_odes}` (lines 225–232,
    `arXiv:2306.01278v1`).
  - Constant Fisher speed along geodesics: line 258 (`arXiv:2306.01278v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace MeasureTheory Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private matrix and Euclidean calculus helpers -/

section PrivateCalculus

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

private lemma hasDerivAt_mvnOuter {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {u v : ℝ → EuclideanSpace ℝ ι} {u' v' : EuclideanSpace ℝ ι} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ mvnOuter (u s) (v s))
      (mvnOuter u' (v t) + mvnOuter (u t) v') t := by
  rw [hasDerivAt_euclidean_iff] at hu hv
  rw [hasDerivAt_matrix_iff]
  intro i j
  simpa only [mvnOuter_apply, Matrix.add_apply] using (hu i).fun_mul (hv j)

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

end PrivateCalculus

/-! ### Second-order MVN geodesic ODEs, affine equivariance, and constant Fisher speed -/

section SecondOrderGeodesics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A parameterized curve `(μ, S)` with velocity `(dμ, dS)` on the multivariate normal manifold
satisfies the second-order Riemannian geodesic equations for the Fisher information metric if `S t`
is positive definite, `dS t` is symmetric, `(μ', S') = (dμ, dS)`, `dμ' = (dS S⁻¹) dμ`, and
`dS' = dS S⁻¹ dS - dμ dμᵀ` for all `t : ℝ`. -/
def IsMVNGeodesic (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧
    HasDerivAt μ (dμ t) t ∧
    HasDerivAt S (dS t) t ∧
    HasDerivAt dμ ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) t ∧
    HasDerivAt dS (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) t

/-- Defining formula for `IsMVNGeodesic`. -/
theorem isMVNGeodesic_def (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ) :
    IsMVNGeodesic μ dμ S dS =
      ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧
        HasDerivAt μ (dμ t) t ∧
        HasDerivAt S (dS t) t ∧
        HasDerivAt dμ ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) t ∧
        HasDerivAt dS (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) t := by rfl

@[simp, grind =]
theorem isMVNGeodesic_iff (μ dμ : ℝ → EuclideanSpace ℝ ι) (S dS : ℝ → Matrix ι ι ℝ) :
    IsMVNGeodesic μ dμ S dS ↔
      ∀ t : ℝ, (S t).PosDef ∧ (dS t).IsSymm ∧
        HasDerivAt μ (dμ t) t ∧
        HasDerivAt S (dS t) t ∧
        HasDerivAt dμ ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) t ∧
        HasDerivAt dS (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) t := by rfl

/-- Pointwise positive definiteness of `S t` along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.posDef {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) : (S t).PosDef :=
  (hg t).1

/-- Pointwise symmetry of `dS t` along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.isSymm_dS {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) : (dS t).IsSymm :=
  (hg t).2.1

/-- First-order derivative of the mean curve `μ` along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.hasDerivAt_mean {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) : HasDerivAt μ (dμ t) t :=
  (hg t).2.2.1

/-- First-order derivative of the covariance curve `S` along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.hasDerivAt_cov {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) : HasDerivAt S (dS t) t :=
  (hg t).2.2.2.1

/-- Second-order mean geodesic equation along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.hasDerivAt_dμ {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    HasDerivAt dμ ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) t :=
  (hg t).2.2.2.2.1

/-- Second-order covariance geodesic equation along an `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.hasDerivAt_dS {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    HasDerivAt dS (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) t :=
  (hg t).2.2.2.2.2

/-- Affine equivariance of the MVN geodesic equations: pushing `(μ t, S t)` by `mvnAffineParam P r`
and `(dμ t, dS t)` by `mvnAffineTangent P` for any invertible `P` preserves `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.affineParam {μ dμ : ℝ → EuclideanSpace ℝ ι} {S dS : ℝ → Matrix ι ι ℝ}
    (hg : IsMVNGeodesic μ dμ S dS) {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (r : EuclideanSpace ℝ ι) :
    IsMVNGeodesic (fun t ↦ (mvnAffineParam P r (μ t, S t)).1)
      (fun t ↦ (mvnAffineTangent P (dμ t, dS t)).1)
      (fun t ↦ (mvnAffineParam P r (μ t, S t)).2)
      (fun t ↦ (mvnAffineTangent P (dμ t, dS t)).2) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPtdet : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hPdet
  have hinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hPtinv : Pᵀ * (Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPtdet
  intro t
  refine ⟨posDef_mvnAffineParam_snd hP r (hg.posDef t),
    isSymm_mvnAffineTangent_snd P (hg.isSymm_dS t), ?_, ?_, ?_, ?_⟩
  · have hlin := hasDerivAt_toEuclideanLin (hasDerivAt_const t P) (hg.hasDerivAt_mean t)
    rw [map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, zero_add] at hlin
    simp_rw [mvnAffineParam_fst, mvnAffineTangent_fst]
    simpa only [add_zero] using hlin.fun_add (hasDerivAt_const t r)
  · have hm1 := hasDerivAt_matrix_mul (hasDerivAt_const t P) (hg.hasDerivAt_cov t)
    have hm2 := hasDerivAt_matrix_mul hm1 (hasDerivAt_const t Pᵀ)
    simp_rw [mvnAffineParam_snd, mvnAffineTangent_snd]
    simpa only [zero_mul, mul_zero, zero_add, add_zero] using hm2
  · have hlin := hasDerivAt_toEuclideanLin (hasDerivAt_const t P) (hg.hasDerivAt_dμ t)
    rw [map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, zero_add] at hlin
    have hPSP_inv : (P * S t * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have htarget :
        ((mvnAffineTangent P (dμ t, dS t)).2 * (mvnAffineParam P r (μ t, S t)).2⁻¹).toEuclideanLin
          (mvnAffineTangent P (dμ t, dS t)).1 =
          P.toEuclideanLin ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) := by
      simp only [mvnAffineTangent_fst, mvnAffineTangent_snd, mvnAffineParam_snd, hPSP_inv,
        Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      have hmat : P * dS t * Pᵀ * ((Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹) * P = P * (dS t * (S t)⁻¹) := by
        calc P * dS t * Pᵀ * ((Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹) * P
          _ = P * dS t * (Pᵀ * (Pᵀ)⁻¹) * (S t)⁻¹ * (P⁻¹ * P) := by simp [Matrix.mul_assoc]
          _ = P * (dS t * (S t)⁻¹) := by rw [hPtinv, hinvP]; simp [Matrix.mul_assoc]
      rw [hmat]
    rw [htarget]
    simpa only [mvnAffineTangent_fst] using hlin
  · have hm1 := hasDerivAt_matrix_mul (hasDerivAt_const t P) (hg.hasDerivAt_dS t)
    have hm2 := hasDerivAt_matrix_mul hm1 (hasDerivAt_const t Pᵀ)
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hm2
    have hPSP_inv : (P * S t * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have htarget :
        (mvnAffineTangent P (dμ t, dS t)).2 * (mvnAffineParam P r (μ t, S t)).2⁻¹ *
            (mvnAffineTangent P (dμ t, dS t)).2 -
          mvnOuter (mvnAffineTangent P (dμ t, dS t)).1 (mvnAffineTangent P (dμ t, dS t)).1 =
          P * (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) * Pᵀ := by
      simp only [mvnAffineTangent_fst, mvnAffineTangent_snd, mvnAffineParam_snd, hPSP_inv]
      have h1 : (P * dS t * Pᵀ) * ((Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹) * (P * dS t * Pᵀ) =
          P * (dS t * (S t)⁻¹ * dS t) * Pᵀ := by
        calc (P * dS t * Pᵀ) * ((Pᵀ)⁻¹ * (S t)⁻¹ * P⁻¹) * (P * dS t * Pᵀ)
          _ = P * dS t * (Pᵀ * (Pᵀ)⁻¹) * (S t)⁻¹ * (P⁻¹ * P) * dS t * Pᵀ := by
              simp [Matrix.mul_assoc]
          _ = P * (dS t * (S t)⁻¹ * dS t) * Pᵀ := by
              rw [hPtinv, hinvP]; simp [Matrix.mul_assoc]
      have h2 : mvnOuter (P.toEuclideanLin (dμ t)) (P.toEuclideanLin (dμ t)) =
          P * mvnOuter (dμ t) (dμ t) * Pᵀ := by
        rw [mul_mvnOuter, mvnOuter_mul, Matrix.transpose_transpose]
      rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    rw [htarget]
    simpa only [mvnAffineTangent_snd] using hm2

/-- Orientation-preserving (`0 < P.det`) specialization of `IsMVNGeodesic.affineParam`. -/
theorem IsMVNGeodesic.affineParam_of_det_pos {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS)
    {P : Matrix ι ι ℝ} (hP : 0 < P.det) (r : EuclideanSpace ℝ ι) :
    IsMVNGeodesic (fun t ↦ (mvnAffineParam P r (μ t, S t)).1)
      (fun t ↦ (mvnAffineTangent P (dμ t, dS t)).1)
      (fun t ↦ (mvnAffineParam P r (μ t, S t)).2)
      (fun t ↦ (mvnAffineTangent P (dμ t, dS t)).2) :=
  hg.affineParam ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP.ne')) r

/-- Along any `IsMVNGeodesic`, the precision-weighted velocity `(S t)⁻¹ dμ(t)` has zero derivative
(conservation of mean momentum). -/
theorem IsMVNGeodesic.hasDerivAt_inv_cov_dμ {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    HasDerivAt (fun s ↦ (S s)⁻¹.toEuclideanLin (dμ s)) 0 t := by
  have hSu : IsUnit (S t) :=
    (Matrix.isUnit_iff_isUnit_det (S t)).mpr (isUnit_iff_ne_zero.mpr (hg.posDef t).det_pos.ne')
  have hinv := hasDerivAt_matrix_inv (hg.hasDerivAt_cov t) hSu
  have h := hasDerivAt_toEuclideanLin hinv (hg.hasDerivAt_dμ t)
  have hzero : (-(S t)⁻¹ * dS t * (S t)⁻¹).toEuclideanLin (dμ t) +
      (S t)⁻¹.toEuclideanLin ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) = 0 := by
    have hcomp : (S t)⁻¹.toEuclideanLin ((dS t * (S t)⁻¹).toEuclideanLin (dμ t)) =
        ((S t)⁻¹ * (dS t * (S t)⁻¹)).toEuclideanLin (dμ t) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, ← LinearMap.add_apply, ← map_add Matrix.toEuclideanLin]
    have hcancel : -(S t)⁻¹ * dS t * (S t)⁻¹ + (S t)⁻¹ * (dS t * (S t)⁻¹) = 0 := by
      simp [Matrix.mul_assoc]
    rw [hcancel, map_zero Matrix.toEuclideanLin, LinearMap.zero_apply]
  rwa [hzero] at h

/-- Along any `IsMVNGeodesic`, `(S t)⁻¹ * dS t` has derivative `-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)`.
-/
theorem IsMVNGeodesic.hasDerivAt_inv_cov_mul_dS {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    HasDerivAt (fun s ↦ (S s)⁻¹ * dS s) (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) t := by
  have hSu : IsUnit (S t) :=
    (Matrix.isUnit_iff_isUnit_det (S t)).mpr (isUnit_iff_ne_zero.mpr (hg.posDef t).det_pos.ne')
  have hinv := hasDerivAt_matrix_inv (hg.hasDerivAt_cov t) hSu
  have h := hasDerivAt_matrix_mul hinv (hg.hasDerivAt_dS t)
  have hval : (-(S t)⁻¹ * dS t * (S t)⁻¹) * dS t +
      (S t)⁻¹ * (dS t * (S t)⁻¹ * dS t - mvnOuter (dμ t) (dμ t)) =
      -(S t)⁻¹ * mvnOuter (dμ t) (dμ t) := by
    rw [Matrix.mul_sub]
    abel_nf
    simp [Matrix.mul_assoc]
  rwa [hval] at h

/-- Along any `IsMVNGeodesic`, the squared Fisher speed `mvnFisherNormSq (S t) (dμ t, dS t)` has
zero time derivative everywhere. -/
theorem IsMVNGeodesic.hasDerivAt_mvnFisherNormSq {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    HasDerivAt (fun s ↦ mvnFisherNormSq (S s) (dμ s, dS s)) 0 t := by
  have hSsymm : (S t).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hg.posDef t).isHermitian
  have hSinv_t : ((S t)⁻¹)ᵀ = (S t)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSsymm.eq]
  have h1 := hasDerivAt_inner_euclidean (hg.hasDerivAt_dμ t) (hg.hasDerivAt_inv_cov_dμ t)
  rw [inner_zero_right, add_zero] at h1
  let M : ℝ → Matrix ι ι ℝ := fun s ↦ (S s)⁻¹ * dS s
  have hM : HasDerivAt M (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) t := hg.hasDerivAt_inv_cov_mul_dS t
  have hM2 : HasDerivAt (fun s ↦ M s * M s)
      ((-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) * M t + M t * (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t))) t :=
    hasDerivAt_matrix_mul hM hM
  have htr := (hasDerivAt_trace hM2).const_mul (1 / 2 : ℝ)
  have heq_fn : (fun s ↦ mvnFisherNormSq (S s) (dμ s, dS s)) =
      fun s ↦ ⟪dμ s, (S s)⁻¹.toEuclideanLin (dμ s)⟫ + (1 / 2 : ℝ) * (M s * M s).trace := by
    ext s
    simp only [mvnFisherNormSq_def, mvnFisherInner_def, M, Matrix.mul_assoc]
  rw [heq_fn]
  have hsum := h1.fun_add htr
  have hinner_tr : ⟪(dS t * (S t)⁻¹).toEuclideanLin (dμ t), (S t)⁻¹.toEuclideanLin (dμ t)⟫ =
      ((S t)⁻¹ * dS t * (S t)⁻¹ * mvnOuter (dμ t) (dμ t)).trace := by
    rw [trace_mul_mvnOuter, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_t, real_inner_comm]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc]
  have htr_eq : ((-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) * M t +
        M t * (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t))).trace =
      -2 * ((S t)⁻¹ * dS t * (S t)⁻¹ * mvnOuter (dμ t) (dμ t)).trace := by
    rw [Matrix.trace_add, Matrix.trace_mul_comm (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) (M t)]
    have hm : M t * (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) =
        -((S t)⁻¹ * dS t * (S t)⁻¹ * mvnOuter (dμ t) (dμ t)) := by
      simp [M, Matrix.mul_assoc]
    rw [hm, Matrix.trace_neg]
    ring
  have hval : ⟪(dS t * (S t)⁻¹).toEuclideanLin (dμ t), (S t)⁻¹.toEuclideanLin (dμ t)⟫ +
      (1 / 2 : ℝ) * ((-(S t)⁻¹ * mvnOuter (dμ t) (dμ t)) * M t +
        M t * (-(S t)⁻¹ * mvnOuter (dμ t) (dμ t))).trace = 0 := by
    rw [hinner_tr, htr_eq]
    ring
  rwa [hval] at hsum

/-- Conservation of squared Fisher speed along an `IsMVNGeodesic`:
`mvnFisherNormSq (S t) (dμ t, dS t) = mvnFisherNormSq (S 0) (dμ 0, dS 0)` for all `t : ℝ`. -/
theorem IsMVNGeodesic.mvnFisherNormSq_eq {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    mvnFisherNormSq (S t) (dμ t, dS t) = mvnFisherNormSq (S 0) (dμ 0, dS 0) :=
  eq_of_hasDerivAt_zero hg.hasDerivAt_mvnFisherNormSq t 0

/-- Conservation of Fisher speed `mvnFisherNorm` along an `IsMVNGeodesic`:
`mvnFisherNorm (S t) (dμ t, dS t) = mvnFisherNorm (S 0) (dμ 0, dS 0)` for all `t : ℝ`. -/
theorem IsMVNGeodesic.mvnFisherNorm_eq {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (t : ℝ) :
    mvnFisherNorm (S t) (dμ t, dS t) = mvnFisherNorm (S 0) (dμ 0, dS 0) := by
  rw [mvnFisherNorm_def, hg.mvnFisherNormSq_eq t, ← mvnFisherNorm_def]

/-- Affine time reparameterization of an `IsMVNGeodesic`: for any `a b : ℝ`, precomposing with
`t ↦ a * t + b` and scaling the velocity by `a` preserves `IsMVNGeodesic`. -/
theorem IsMVNGeodesic.comp_affine {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS) (a b : ℝ) :
    IsMVNGeodesic (fun t ↦ μ (a * t + b)) (fun t ↦ a • dμ (a * t + b))
      (fun t ↦ S (a * t + b)) (fun t ↦ a • dS (a * t + b)) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s + b) a t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) t := (hasDerivAt_id t).const_mul a
    rw [mul_one] at h1
    exact h1.add_const b
  have hcomp_eucl : ∀ {f : ℝ → EuclideanSpace ℝ ι} {f' : EuclideanSpace ℝ ι} {t : ℝ},
      HasDerivAt f f' (a * t + b) → HasDerivAt (fun s ↦ f (a * s + b)) (a • f') t :=
    fun {f f' t} hf ↦ by
      rw [hasDerivAt_euclidean_iff] at hf ⊢
      intro i
      have hc := (hf i).comp t (hlin t)
      simpa only [Function.comp_def, PiLp.smul_apply, smul_eq_mul, mul_comm] using hc
  have hcomp_mat : ∀ {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t : ℝ},
      HasDerivAt F F' (a * t + b) → HasDerivAt (fun s ↦ F (a * s + b)) (a • F') t :=
    fun {F F' t} hF ↦ by
      rw [hasDerivAt_matrix_iff] at hF ⊢
      intro i j
      have hc := (hF i j).comp t (hlin t)
      simpa only [Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm] using hc
  intro t
  refine ⟨hg.posDef (a * t + b), (hg.isSymm_dS (a * t + b)).smul a,
    hcomp_eucl (hg.hasDerivAt_mean (a * t + b)), hcomp_mat (hg.hasDerivAt_cov (a * t + b)), ?_, ?_⟩
  · have hd := (hcomp_eucl (hg.hasDerivAt_dμ (a * t + b))).const_smul a
    have hval : a • (a • ((dS (a * t + b) * (S (a * t + b))⁻¹).toEuclideanLin (dμ (a * t + b)))) =
        ((a • dS (a * t + b) * (S (a * t + b))⁻¹).toEuclideanLin (a • dμ (a * t + b))) := by
      rw [Matrix.smul_mul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, map_smul]
    exact hval ▸ hd
  · have hd := (hcomp_mat (hg.hasDerivAt_dS (a * t + b))).const_smul a
    have hval : a • (a • (dS (a * t + b) * (S (a * t + b))⁻¹ * dS (a * t + b) -
          mvnOuter (dμ (a * t + b)) (dμ (a * t + b)))) =
        (a • dS (a * t + b)) * (S (a * t + b))⁻¹ * (a • dS (a * t + b)) -
          mvnOuter (a • dμ (a * t + b)) (a • dμ (a * t + b)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mvnOuter_smul_left,
        mvnOuter_smul_right, smul_sub, smul_sub]
    exact hval ▸ hd

end SecondOrderGeodesics

/-! ### First-order origin geodesic ODEs and equivalence with second-order geodesics -/

section FirstOrderOriginGeodesics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order integrated geodesic equations starting from the MVN origin `(0, 1)` with initial
velocity `(x, B)`: `μ(0) = 0`, `S(0) = 1`, `S(t)` is positive definite, `μ'(t) = S(t) x`, and
`S'(t) = S(t) (B - x μ(t)ᵀ)` for all `t : ℝ`. -/
def IsOriginFirstOrderGeodesic (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) : Prop :=
  μ 0 = 0 ∧ S 0 = 1 ∧ (∀ t : ℝ, (S t).PosDef) ∧
    ∀ t : ℝ, HasDerivAt μ ((S t).toEuclideanLin x) t ∧
      HasDerivAt S (S t * (B - mvnOuter x (μ t))) t

/-- Defining formula for `IsOriginFirstOrderGeodesic`. -/
theorem isOriginFirstOrderGeodesic_def (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) :
    IsOriginFirstOrderGeodesic x B μ S =
      (μ 0 = 0 ∧ S 0 = 1 ∧ (∀ t : ℝ, (S t).PosDef) ∧
        ∀ t : ℝ, HasDerivAt μ ((S t).toEuclideanLin x) t ∧
          HasDerivAt S (S t * (B - mvnOuter x (μ t))) t) := by rfl

@[simp, grind =]
theorem isOriginFirstOrderGeodesic_iff (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) :
    IsOriginFirstOrderGeodesic x B μ S ↔
      μ 0 = 0 ∧ S 0 = 1 ∧ (∀ t : ℝ, (S t).PosDef) ∧
        ∀ t : ℝ, HasDerivAt μ ((S t).toEuclideanLin x) t ∧
          HasDerivAt S (S t * (B - mvnOuter x (μ t))) t := by rfl

/-- Initial mean `μ 0 = 0` for `IsOriginFirstOrderGeodesic`. -/
theorem IsOriginFirstOrderGeodesic.mean_zero {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) : μ 0 = 0 := h.1

/-- Initial covariance `S 0 = 1` for `IsOriginFirstOrderGeodesic`. -/
theorem IsOriginFirstOrderGeodesic.cov_zero {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) : S 0 = 1 := h.2.1

/-- Pointwise positive definiteness of `S t` for `IsOriginFirstOrderGeodesic`. -/
theorem IsOriginFirstOrderGeodesic.posDef {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) (t : ℝ) : (S t).PosDef := h.2.2.1 t

/-- Mean ODE `HasDerivAt μ ((S t).toEuclideanLin x) t` for `IsOriginFirstOrderGeodesic`. -/
theorem IsOriginFirstOrderGeodesic.hasDerivAt_mean {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) (t : ℝ) :
    HasDerivAt μ ((S t).toEuclideanLin x) t := (h.2.2.2 t).1

/-- Covariance ODE `HasDerivAt S (S t * (B - mvnOuter x (μ t))) t` for
`IsOriginFirstOrderGeodesic`. -/
theorem IsOriginFirstOrderGeodesic.hasDerivAt_cov {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) (t : ℝ) :
    HasDerivAt S (S t * (B - mvnOuter x (μ t))) t := (h.2.2.2 t).2

/-- Along any `IsOriginFirstOrderGeodesic`, the covariance velocity `S t * (B - mvnOuter x (μ t))`
is automatically symmetric because `S s` is symmetric (positive definite) for all `s : ℝ`. -/
theorem IsOriginFirstOrderGeodesic.isSymm_cov_deriv {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) (t : ℝ) :
    (S t * (B - mvnOuter x (μ t))).IsSymm := by
  have hSt : (fun s ↦ (S s)ᵀ) = S := by
    ext s i j
    have hs : (S s).IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (h.posDef s).isHermitian
    exact hs.apply i j
  have hd1 : HasDerivAt (fun s ↦ (S s)ᵀ) (S t * (B - mvnOuter x (μ t)))ᵀ t :=
    hasDerivAt_matrix_transpose (h.hasDerivAt_cov t)
  rw [hSt] at hd1
  exact hd1.unique (h.hasDerivAt_cov t)

/-- Any `IsOriginFirstOrderGeodesic x B μ S` forces `B` to be symmetric (evaluating
`isSymm_cov_deriv` at `t = 0`). -/
theorem IsOriginFirstOrderGeodesic.isSymm_B {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) : B.IsSymm := by
  have h0 := h.isSymm_cov_deriv 0
  simpa only [h.cov_zero, h.mean_zero, mvnOuter_zero_right, sub_zero, one_mul] using h0

/-- Every solution `(μ, S)` of the first-order origin geodesic ODEs `IsOriginFirstOrderGeodesic x B`
satisfies the second-order geodesic equations `IsMVNGeodesic` with velocity
`(dμ t, dS t) = ((S t).toEuclideanLin x, S t * (B - mvnOuter x (μ t)))`. -/
theorem IsOriginFirstOrderGeodesic.isMVNGeodesic {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    (h : IsOriginFirstOrderGeodesic x B μ S) :
    IsMVNGeodesic μ (fun t ↦ (S t).toEuclideanLin x) S
      (fun t ↦ S t * (B - mvnOuter x (μ t))) := by
  intro t
  have hSdet : IsUnit (S t).det := isUnit_iff_ne_zero.mpr (h.posDef t).det_pos.ne'
  have hinvS : (S t)⁻¹ * S t = 1 := Matrix.nonsing_inv_mul _ hSdet
  refine ⟨h.posDef t, h.isSymm_cov_deriv t, h.hasDerivAt_mean t, h.hasDerivAt_cov t, ?_, ?_⟩
  · have hdμ := hasDerivAt_toEuclideanLin (h.hasDerivAt_cov t) (hasDerivAt_const t x)
    simp only [map_zero, add_zero] at hdμ
    have hval : (S t * (B - mvnOuter x (μ t))).toEuclideanLin x =
        ((S t * (B - mvnOuter x (μ t))) * (S t)⁻¹).toEuclideanLin ((S t).toEuclideanLin x) := by
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      rw [Matrix.mul_assoc (S t * (B - mvnOuter x (μ t))) (S t)⁻¹ (S t), hinvS, mul_one]
    rwa [hval] at hdμ
  · have houter := hasDerivAt_mvnOuter (hasDerivAt_const t x) (h.hasDerivAt_mean t)
    simp only [mvnOuter_zero_left, zero_add] at houter
    have hsub := (hasDerivAt_const t B).fun_sub houter
    rw [zero_sub] at hsub
    have hdS := hasDerivAt_matrix_mul (h.hasDerivAt_cov t) hsub
    have hval : (S t * (B - mvnOuter x (μ t))) * (B - mvnOuter x (μ t)) +
        S t * (-mvnOuter x ((S t).toEuclideanLin x)) =
        (S t * (B - mvnOuter x (μ t))) * (S t)⁻¹ * (S t * (B - mvnOuter x (μ t))) -
          mvnOuter ((S t).toEuclideanLin x) ((S t).toEuclideanLin x) := by
      have h1 : (S t * (B - mvnOuter x (μ t))) * (S t)⁻¹ * (S t * (B - mvnOuter x (μ t))) =
          (S t * (B - mvnOuter x (μ t))) * (B - mvnOuter x (μ t)) := by
        calc (S t * (B - mvnOuter x (μ t))) * (S t)⁻¹ * (S t * (B - mvnOuter x (μ t)))
          _ = (S t * (B - mvnOuter x (μ t))) * ((S t)⁻¹ * S t) * (B - mvnOuter x (μ t)) := by
              simp [Matrix.mul_assoc]
          _ = (S t * (B - mvnOuter x (μ t))) * (B - mvnOuter x (μ t)) := by rw [hinvS, mul_one]
      have h2 : mvnOuter ((S t).toEuclideanLin x) ((S t).toEuclideanLin x) =
          S t * mvnOuter x ((S t).toEuclideanLin x) := (mul_mvnOuter (S t) x _).symm
      rw [h1, h2, Matrix.mul_neg]
      abel
    rwa [hval] at hdS

/-- Converse integration theorem: any `IsMVNGeodesic μ dμ S dS` starting at the origin
`(μ 0, S 0) = (0, 1)` with initial velocity `(dμ 0, dS 0) = (x, B)` integrates once to satisfy
`dμ t = (S t).toEuclideanLin x`, `dS t = S t * (B - mvnOuter x (μ t))`, and
`IsOriginFirstOrderGeodesic x B μ S`. -/
theorem IsMVNGeodesic.isOriginFirstOrderGeodesic {μ dμ : ℝ → EuclideanSpace ℝ ι}
    {S dS : ℝ → Matrix ι ι ℝ} (hg : IsMVNGeodesic μ dμ S dS)
    {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    (hμ0 : μ 0 = 0) (hS0 : S 0 = 1) (hdμ0 : dμ 0 = x) (hdS0 : dS 0 = B) :
    IsOriginFirstOrderGeodesic x B μ S ∧
      (∀ t : ℝ, dμ t = (S t).toEuclideanLin x) ∧
      (∀ t : ℝ, dS t = S t * (B - mvnOuter x (μ t))) := by
  have hdμ_eq : ∀ t : ℝ, dμ t = (S t).toEuclideanLin x := fun t ↦ by
    have hc := eq_of_hasDerivAt_zero hg.hasDerivAt_inv_cov_dμ t 0
    rw [hS0, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hdμ0] at hc
    have hSdet : IsUnit (S t).det := isUnit_iff_ne_zero.mpr (hg.posDef t).det_pos.ne'
    calc dμ t = ((S t) * (S t)⁻¹).toEuclideanLin (dμ t) := by
          rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
            LinearMap.id_apply]
      _ = (S t).toEuclideanLin ((S t)⁻¹.toEuclideanLin (dμ t)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (S t).toEuclideanLin x := by rw [hc]
  have hconst_B : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (S s)⁻¹ * dS s + mvnOuter x (μ s)) 0 t := fun t ↦ by
    have h1 := hg.hasDerivAt_inv_cov_mul_dS t
    have h2 := hasDerivAt_mvnOuter (hasDerivAt_const t x) (hg.hasDerivAt_mean t)
    simp only [mvnOuter_zero_left, zero_add] at h2
    have hsum := h1.fun_add h2
    have hSdet : IsUnit (S t).det := isUnit_iff_ne_zero.mpr (hg.posDef t).det_pos.ne'
    have hcancel : -(S t)⁻¹ * mvnOuter (dμ t) (dμ t) + mvnOuter x (dμ t) = 0 := by
      have hm : -(S t)⁻¹ * mvnOuter (dμ t) (dμ t) = -mvnOuter x (dμ t) := by
        nth_rw 1 [hdμ_eq t]
        rw [← mul_mvnOuter (S t) x (dμ t)]
        calc -(S t)⁻¹ * (S t * mvnOuter x (dμ t))
          _ = -(((S t)⁻¹ * S t) * mvnOuter x (dμ t)) := by simp [Matrix.mul_assoc]
          _ = -mvnOuter x (dμ t) := by rw [Matrix.nonsing_inv_mul _ hSdet, one_mul]
      rw [hm, neg_add_cancel]
    rwa [hcancel] at hsum
  have hdS_eq : ∀ t : ℝ, dS t = S t * (B - mvnOuter x (μ t)) := fun t ↦ by
    have hc := eq_of_hasDerivAt_zero hconst_B t 0
    rw [hS0, inv_one, one_mul, hdS0, hμ0, mvnOuter_zero_right, add_zero] at hc
    have hsub : (S t)⁻¹ * dS t = B - mvnOuter x (μ t) := eq_sub_of_add_eq hc
    have hSdet : IsUnit (S t).det := isUnit_iff_ne_zero.mpr (hg.posDef t).det_pos.ne'
    calc dS t = (S t * (S t)⁻¹) * dS t := by rw [Matrix.mul_nonsing_inv _ hSdet, one_mul]
      _ = S t * ((S t)⁻¹ * dS t) := by simp [Matrix.mul_assoc]
      _ = S t * (B - mvnOuter x (μ t)) := by rw [hsub]
  refine ⟨⟨hμ0, hS0, hg.posDef, fun t ↦ ?_⟩, hdμ_eq, hdS_eq⟩
  exact ⟨hdμ_eq t ▸ hg.hasDerivAt_mean t, hdS_eq t ▸ hg.hasDerivAt_cov t⟩

/-- Exact equivalence between second-order MVN geodesics starting at `(0, 1)` with initial velocity
`(x, B)` and solutions of `IsOriginFirstOrderGeodesic x B`. -/
theorem isMVNGeodesic_origin_iff (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) :
    (∃ dμ dS, dμ 0 = x ∧ dS 0 = B ∧ μ 0 = 0 ∧ S 0 = 1 ∧ IsMVNGeodesic μ dμ S dS) ↔
      IsOriginFirstOrderGeodesic x B μ S := by
  constructor
  · rintro ⟨dμ, dS, hdμ0, hdS0, hμ0, hS0, hg⟩
    exact (hg.isOriginFirstOrderGeodesic hμ0 hS0 hdμ0 hdS0).1
  · intro h
    refine ⟨fun t ↦ (S t).toEuclideanLin x, fun t ↦ S t * (B - mvnOuter x (μ t)), ?_, ?_,
      h.mean_zero, h.cov_zero, h.isMVNGeodesic⟩
    · simp [h.cov_zero, Matrix.toEuclideanLin]
    · simp [h.cov_zero, h.mean_zero]

end FirstOrderOriginGeodesics

end Papers.arxiv_2306_01278

end
