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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_01278.EriksenExponential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Hyperbolic Closed-Form Origin Geodesics, ODE Verification, and Fisher–Rao Arc-Length

This module completes the formalization of Section 2.2 of Lawson, Burrage, Mengersen, and dos
Santos (`arXiv:2306.01278v1`): the exact equivalence between Eriksen's `(2d + 1) × (2d + 1)`
matrix exponential `mvnEriksenExp` and the closed-form hyperbolic canonical-coordinate geodesic
solution (`\eqref{MVNgeodesic_solution}`) via the Moore–Penrose / covariance pseudoinverse, the
half-angle Gram factorization and Schur identity `E₂₂(t) = 1 + ⟪δ(t), Δ(t)⁻¹ δ(t)⟫`, ODE
verification that `mvnOriginGeodesic` and `mvnGeodesicFrom` solve both the first-order and
second-order MVN geodesic equations, and the origin Fisher–Rao geodesic distance formula
`mvnOriginGeodesicDist` (`\eqref{MVNgeodesic_distance}`) together with its unit-interval arc-length
integral.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.mvnOriginCanonicalGeodesic_fst_eq_hyperbolic`,
  `Papers.arxiv_2306_01278.mvnOriginCanonicalGeodesic_snd_eq_hyperbolic`: closed-form hyperbolic
  expressions `\eqref{MVNgeodesic_solution}` for `(δ(t), Δ(t))`.
- `Papers.arxiv_2306_01278.mvnOriginCanonicalGeodesic_halfAngle`,
  `Papers.arxiv_2306_01278.mvnEriksenExp_mid_mid_eq_one_add_inner`: half-angle Gram factorization
  and Schur identity for the center entry of `mvnEriksenExp`.
- `Papers.arxiv_2306_01278.isOriginFirstOrderGeodesic_mvnOriginGeodesic`,
  `Papers.arxiv_2306_01278.isMVNGeodesic_mvnOriginGeodesic`,
  `Papers.arxiv_2306_01278.isMVNGeodesic_mvnGeodesicFrom`: exact verification of the first-order
  and second-order MVN geodesic ODEs.
- `Papers.arxiv_2306_01278.mvnOriginGeodesicDist`,
  `Papers.arxiv_2306_01278.mvnOriginGeodesicDist_eq_sqrt_trace_mvnGeodesicG2`,
  `Papers.arxiv_2306_01278.mvnOriginGeodesicDist_eq_mvnFisherNorm`,
  `Papers.arxiv_2306_01278.integral_mvnFisherNorm_mvnOriginGeodesic`,
  `Papers.arxiv_2306_01278.exists_bivariate_mvnGeodesic_witness`: origin geodesic distance
  formulas, unit-interval Fisher–Rao arc-length integral, and non-degenerate `Fin 2` witness.

## Source correspondence

- `MVNgeodesics.tex`:
  - Closed-form canonical hyperbolic solution and equivalence with Eriksen's matrix exponential:
    `\label{MVNgeodesic_solution}`, `\label{MVNgeodesic_solution_matrix}` (lines 233–256,
    `arXiv:2306.01278v1`).
  - Constant geodesic speed and Fisher–Rao distance at `t = 1`: `\label{MVNgeodesic_distance}`
    (lines 258–265, `arXiv:2306.01278v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace MeasureTheory Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private calculus and `3 × 3` block-algebra helpers -/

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

private def eriksenBlocks {ι : Type*}
    (M₁₁ : Matrix ι ι ℝ) (v₁₂ : EuclideanSpace ℝ ι) (M₁₃ : Matrix ι ι ℝ)
    (v₂₁ : EuclideanSpace ℝ ι) (m₂₂ : ℝ) (v₂₃ : EuclideanSpace ℝ ι)
    (M₃₁ : Matrix ι ι ℝ) (v₃₂ : EuclideanSpace ℝ ι) (M₃₃ : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => M₁₁ i j
    | Sum.inl i, Sum.inr (Sum.inl ()) => v₁₂ i
    | Sum.inl i, Sum.inr (Sum.inr j) => M₁₃ i j
    | Sum.inr (Sum.inl ()), Sum.inl j => v₂₁ j
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => m₂₂
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr j) => v₂₃ j
    | Sum.inr (Sum.inr i), Sum.inl j => M₃₁ i j
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl ()) => v₃₂ i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => M₃₃ i j

private lemma eriksenBlocks_one {ι : Type*} [DecidableEq ι] :
    eriksenBlocks (1 : Matrix ι ι ℝ) 0 0 0 1 0 0 0 1 = 1 := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
    simp [eriksenBlocks, Matrix.one_apply]

private lemma eriksenBlocks_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁₁ : Matrix ι ι ℝ) (a₁₂ : EuclideanSpace ℝ ι) (A₁₃ : Matrix ι ι ℝ)
    (a₂₁ : EuclideanSpace ℝ ι) (a₂₂ : ℝ) (a₂₃ : EuclideanSpace ℝ ι)
    (A₃₁ : Matrix ι ι ℝ) (a₃₂ : EuclideanSpace ℝ ι) (A₃₃ : Matrix ι ι ℝ)
    (B₁₁ : Matrix ι ι ℝ) (b₁₂ : EuclideanSpace ℝ ι) (B₁₃ : Matrix ι ι ℝ)
    (b₂₁ : EuclideanSpace ℝ ι) (b₂₂ : ℝ) (b₂₃ : EuclideanSpace ℝ ι)
    (B₃₁ : Matrix ι ι ℝ) (b₃₂ : EuclideanSpace ℝ ι) (B₃₃ : Matrix ι ι ℝ) :
    eriksenBlocks A₁₁ a₁₂ A₁₃ a₂₁ a₂₂ a₂₃ A₃₁ a₃₂ A₃₃ *
        eriksenBlocks B₁₁ b₁₂ B₁₃ b₂₁ b₂₂ b₂₃ B₃₁ b₃₂ B₃₃ =
      eriksenBlocks
        (A₁₁ * B₁₁ + mvnOuter a₁₂ b₂₁ + A₁₃ * B₃₁)
        (A₁₁.toEuclideanLin b₁₂ + b₂₂ • a₁₂ + A₁₃.toEuclideanLin b₃₂)
        (A₁₁ * B₁₃ + mvnOuter a₁₂ b₂₃ + A₁₃ * B₃₃)
        (B₁₁ᵀ.toEuclideanLin a₂₁ + a₂₂ • b₂₁ + B₃₁ᵀ.toEuclideanLin a₂₃)
        (⟪a₂₁, b₁₂⟫ + a₂₂ * b₂₂ + ⟪a₂₃, b₃₂⟫)
        (B₁₃ᵀ.toEuclideanLin a₂₁ + a₂₂ • b₂₃ + B₃₃ᵀ.toEuclideanLin a₂₃)
        (A₃₁ * B₁₁ + mvnOuter a₃₂ b₂₁ + A₃₃ * B₃₁)
        (A₃₁.toEuclideanLin b₁₂ + b₂₂ • a₃₂ + A₃₃.toEuclideanLin b₃₂)
        (A₃₁ * B₁₃ + mvnOuter a₃₂ b₂₃ + A₃₃ * B₃₃) := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, eriksenBlocks, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm, add_assoc]

private lemma hasDerivAt_eriksenBlocks {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {M₁₁ M₁₃ M₃₁ M₃₃ : ℝ → Matrix ι ι ℝ} {M₁₁' M₁₃' M₃₁' M₃₃' : Matrix ι ι ℝ}
    {v₁₂ v₂₁ v₂₃ v₃₂ : ℝ → EuclideanSpace ℝ ι} {v₁₂' v₂₁' v₂₃' v₃₂' : EuclideanSpace ℝ ι}
    {m₂₂ : ℝ → ℝ} {m₂₂' t : ℝ}
    (h₁₁ : HasDerivAt M₁₁ M₁₁' t) (h₁₂ : HasDerivAt v₁₂ v₁₂' t) (h₁₃ : HasDerivAt M₁₃ M₁₃' t)
    (h₂₁ : HasDerivAt v₂₁ v₂₁' t) (h₂₂ : HasDerivAt m₂₂ m₂₂' t) (h₂₃ : HasDerivAt v₂₃ v₂₃' t)
    (h₃₁ : HasDerivAt M₃₁ M₃₁' t) (h₃₂ : HasDerivAt v₃₂ v₃₂' t) (h₃₃ : HasDerivAt M₃₃ M₃₃' t) :
    HasDerivAt (fun s ↦ eriksenBlocks (M₁₁ s) (v₁₂ s) (M₁₃ s) (v₂₁ s) (m₂₂ s) (v₂₃ s)
        (M₃₁ s) (v₃₂ s) (M₃₃ s))
      (eriksenBlocks M₁₁' v₁₂' M₁₃' v₂₁' m₂₂' v₂₃' M₃₁' v₃₂' M₃₃') t := by
  rw [hasDerivAt_matrix_iff] at h₁₁ h₁₃ h₃₁ h₃₃ ⊢
  rw [hasDerivAt_euclidean_iff] at h₁₂ h₂₁ h₂₃ h₃₂
  intro r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j
  · exact h₁₁ i j
  · exact h₁₂ i
  · exact h₁₃ i j
  · exact h₂₁ j
  · exact h₂₂
  · exact h₂₃ j
  · exact h₃₁ i j
  · exact h₃₂ i
  · exact h₃₃ i j

private lemma mvnEriksenGenerator_eq_blocks {ι : Type*}
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenGenerator x B = eriksenBlocks (-B) x 0 x 0 (-x) 0 (-x) B := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;> simp [eriksenBlocks]

end PrivateHelpers

/-! ### Hyperbolic closed form, half-angle Gram factorization, Schur identity, and ODE proof -/

section HyperbolicClosedForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isSymm_pseudoInverse_mvnGeodesicG (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    (mvnGeodesicG x B).covariancePseudoInverse.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (mvnGeodesicG x B).posSemidef_covariancePseudoInverse.isHermitian

private lemma hasDerivAt_mvnMatrixCosh_smul (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mvnMatrixCosh (s • M)) (M * mvnMatrixSinh (t • M)) t := by
  have h1 := hasDerivAt_exp_smul_const' M t
  have h2 := hasDerivAt_exp_smul_const' (-M) t
  have heq : (fun s ↦ mvnMatrixCosh (s • M)) =
      (2⁻¹ : ℝ) • fun s : ℝ ↦ NormedSpace.exp (s • M) + NormedSpace.exp (s • (-M)) := by
    ext s i j; rw [mvnMatrixCosh_def]; simp [smul_neg]
  have hv : (2⁻¹ : ℝ) • (M * NormedSpace.exp (t • M) + (-M) * NormedSpace.exp (t • (-M))) =
      M * mvnMatrixSinh (t • M) := by
    rw [mvnMatrixSinh_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.neg_mul, smul_neg,
      sub_eq_add_neg]
  rw [heq]
  exact hv ▸ (h1.fun_add h2).const_smul (2⁻¹ : ℝ)

private lemma hasDerivAt_mvnMatrixSinh_smul (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mvnMatrixSinh (s • M)) (M * mvnMatrixCosh (t • M)) t := by
  have h1 := hasDerivAt_exp_smul_const' M t
  have h2 := hasDerivAt_exp_smul_const' (-M) t
  have heq : (fun s ↦ mvnMatrixSinh (s • M)) =
      (2⁻¹ : ℝ) • fun s : ℝ ↦ NormedSpace.exp (s • M) - NormedSpace.exp (s • (-M)) := by
    ext s i j; rw [mvnMatrixSinh_def]; simp [smul_neg]
  have hv : (2⁻¹ : ℝ) • (M * NormedSpace.exp (t • M) - (-M) * NormedSpace.exp (t • (-M))) =
      M * mvnMatrixCosh (t • M) := by
    rw [mvnMatrixCosh_def, Matrix.mul_smul, Matrix.mul_add, Matrix.neg_mul, smul_neg,
      sub_neg_eq_add]
  rw [heq]
  exact hv ▸ (h1.fun_sub h2).const_smul (2⁻¹ : ℝ)

private lemma mvnEriksenExp_eq_conj_hyperbolic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let G := mvnGeodesicG x B
    let W := G.covariancePseudoInverse
    let C := mvnMatrixCosh (t • G) - 1
    let Sh := mvnMatrixSinh (t • G)
    let r := (Real.sqrt 2)⁻¹
    let s2 := Real.sqrt 2
    let Q : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
      eriksenBlocks (r • 1) 0 (r • 1) 0 1 0 (r • 1) 0 (-(r • 1))
    mvnEriksenExp t x B =
      Q * eriksenBlocks
        (1 + B * C * (W ^ 2) * B)
        ((-s2) • (B * C * (W ^ 2)).toEuclideanLin x)
        (-B * Sh * W)
        ((-s2) • (B * C * (W ^ 2)).toEuclideanLin x)
        (1 + 2 * ⟪x, (C * (W ^ 2)).toEuclideanLin x⟫)
        (s2 • (Sh * W).toEuclideanLin x)
        (-Sh * W * B)
        (s2 • (Sh * W).toEuclideanLin x)
        (mvnMatrixCosh (t • G)) * Q := by
  intro G W C Sh r s2 Q
  have hs2_ne : s2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrs2 : r * s2 = 1 := inv_mul_cancel₀ hs2_ne
  have hrr : r * r = 2⁻¹ := by rw [← mul_inv, hs2_sq]
  have h2rr : r * r + r * r = 1 := by rw [hrr]; norm_num
  have hr_add : r + r = s2 := by
    apply mul_right_cancel₀ hs2_ne
    rw [add_mul, hrs2, hs2_sq]
    norm_num
  have hGW_comm : G * W = W * G := G.commute_covariancePseudoInverse.eq
  have hGW2 : G * (W ^ 2) = W := by
    rw [sq, ← Matrix.mul_assoc, hGW_comm, G.covariancePseudoInverse_mul_self_mul]
  have hG2W : G * G * W = G := by
    rw [Matrix.mul_assoc, hGW_comm, ← Matrix.mul_assoc]
    exact G.mul_covariancePseudoInverse_mul (posSemidef_mvnGeodesicG x B)
  have hG2W2 : G * G * (W ^ 2) = G * W := by rw [Matrix.mul_assoc, hGW2]
  have hGWB : G * W * B = B := mvnGeodesicG_mul_pseudoInverse_mul_B hB x
  have hBGW : B * G * W = B := mul_mvnGeodesicG_mul_pseudoInverse hB x
  have hGWx : (G * W).toEuclideanLin x = x := toEuclideanLin_mvnGeodesicG_mul_pseudoInverse hB x
  have hGt : Gᵀ = G := isSymm_mvnGeodesicG x B
  have hWt : Wᵀ = W := isSymm_pseudoInverse_mvnGeodesicG x B
  have hQQ : Q * Q = 1 := by
    dsimp [Q]
    rw [eriksenBlocks_mul]
    have h11 : (r • (1 : Matrix ι ι ℝ)) * (r • 1) + mvnOuter 0 0 + (r • 1) * (r • 1) = 1 := by
      simp [smul_smul, ← add_smul, h2rr]
    have h13 : (r • (1 : Matrix ι ι ℝ)) * (r • 1) + mvnOuter 0 0 + (r • 1) * -(r • 1) = 0 := by
      simp
    have h31 : (r • (1 : Matrix ι ι ℝ)) * (r • 1) + mvnOuter 0 0 + -(r • 1) * (r • 1) = 0 := by
      simp
    have h33 : (r • (1 : Matrix ι ι ℝ)) * (r • 1) + mvnOuter 0 0 + -(r • 1) * -(r • 1) = 1 := by
      simp [smul_smul, ← add_smul, h2rr]
    rw [h11, h13, h31, h33]
    simpa using eriksenBlocks_one
  have hQu : IsUnit Q := ⟨⟨Q, Q, hQQ, hQQ⟩, rfl⟩
  have hQinv : Q⁻¹ = Q := Matrix.inv_eq_right_inv hQQ
  let Atil : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
    eriksenBlocks 0 0 (-B) 0 0 (s2 • x) (-B) (s2 • x) 0
  have hQAQ : Q * mvnEriksenGenerator x B * Q = Atil := by
    dsimp [Q, Atil]
    rw [mvnEriksenGenerator_eq_blocks, eriksenBlocks_mul, eriksenBlocks_mul]
    have hrx : r • x + r • x = s2 • x := by rw [← add_smul, hr_add]
    have hrr2 : r ^ 2 = 2⁻¹ := by rw [sq, hrr]
    congr 1
    · simp [smul_smul]
    · simp
    · simp only [mvnOuter_zero_right, mvnOuter_zero_left, add_zero, zero_add, Matrix.mul_zero,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_neg,
        smul_smul]
      rw [← neg_add, ← add_smul, h2rr, one_smul]
    · simp
    · simp
    · simp [hrx]
    · simp only [mvnOuter_zero_right, mvnOuter_zero_left, add_zero, zero_add, Matrix.mul_zero,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_neg, smul_smul]
      rw [← neg_add, ← add_smul, h2rr, one_smul]
    · simp [hrx]
    · simp [smul_smul]
  let Etil : ℝ → Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ := fun s ↦
    eriksenBlocks
      (1 + B * (mvnMatrixCosh (s • G) - 1) * (W ^ 2) * B)
      ((-s2) • (B * (mvnMatrixCosh (s • G) - 1) * (W ^ 2)).toEuclideanLin x)
      (-B * mvnMatrixSinh (s • G) * W)
      ((-s2) • (B * (mvnMatrixCosh (s • G) - 1) * (W ^ 2)).toEuclideanLin x)
      (1 + 2 * ⟪x, ((mvnMatrixCosh (s • G) - 1) * (W ^ 2)).toEuclideanLin x⟫)
      (s2 • (mvnMatrixSinh (s • G) * W).toEuclideanLin x)
      (-mvnMatrixSinh (s • G) * W * B)
      (s2 • (mvnMatrixSinh (s • G) * W).toEuclideanLin x)
      (mvnMatrixCosh (s • G))
  have hEtil_zero : Etil 0 = 1 := by
    dsimp [Etil]
    simp only [zero_smul, mvnMatrixCosh_zero, sub_self, mul_zero, zero_mul, add_zero, neg_zero,
      mvnMatrixSinh_zero, map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, smul_zero,
      inner_zero_right]
    exact eriksenBlocks_one
  have hEtil_deriv : ∀ s : ℝ, HasDerivAt Etil (Atil * Etil s) s := fun s ↦ by
    let Cs := mvnMatrixCosh (s • G) - 1
    let Shs := mvnMatrixSinh (s • G)
    have hGC : G * mvnMatrixCosh (s • G) = mvnMatrixCosh (s • G) * G :=
      (commute_mvnMatrixCosh ((Commute.refl G).smul_right s)).eq
    have hGS : G * Shs = Shs * G :=
      (commute_mvnMatrixSinh ((Commute.refl G).smul_right s)).eq
    have hWC : W * Cs = Cs * W := by
      dsimp [Cs]
      have hc := (commute_mvnMatrixCosh (G.commute_covariancePseudoInverse.symm.smul_right s)).eq
      rw [Matrix.mul_sub, Matrix.sub_mul, hc, mul_one, one_mul]
    have hWS : W * Shs = Shs * W :=
      (commute_mvnMatrixSinh (G.commute_covariancePseudoInverse.symm.smul_right s)).eq
    have hCt : Csᵀ = Cs := by
      dsimp [Cs]
      rw [Matrix.transpose_sub, (isSymm_mvnMatrixCosh ((isSymm_mvnGeodesicG x B).smul s)).eq,
        Matrix.transpose_one]
    have hSt : Shsᵀ = Shs := isSymm_mvnMatrixSinh ((isSymm_mvnGeodesicG x B).smul s)
    have hdC : HasDerivAt (fun u ↦ mvnMatrixCosh (u • G) - 1) (G * Shs) s := by
      have h := (hasDerivAt_mvnMatrixCosh_smul G s).fun_sub (hasDerivAt_const s (1 : Matrix ι ι ℝ))
      rwa [sub_zero] at h
    have hdS : HasDerivAt (fun u ↦ mvnMatrixSinh (u • G)) (G * mvnMatrixCosh (s • G)) s :=
      hasDerivAt_mvnMatrixSinh_smul G s
    have hdCW2 : HasDerivAt (fun u ↦ (mvnMatrixCosh (u • G) - 1) * (W ^ 2)) (Shs * W) s := by
      have hm := hasDerivAt_matrix_mul hdC (hasDerivAt_const s (W ^ 2))
      have hv : (G * Shs) * (W ^ 2) + Cs * 0 = Shs * W := by
        rw [mul_zero, add_zero, hGS, Matrix.mul_assoc, hGW2]
      rwa [hv] at hm
    have hdBCW2 : HasDerivAt (fun u ↦ B * (mvnMatrixCosh (u • G) - 1) * (W ^ 2))
        (B * Shs * W) s := by
      have hm := hasDerivAt_matrix_mul (hasDerivAt_const s B) hdCW2
      have heq : (fun u : ℝ ↦ B * (mvnMatrixCosh (u • G) - 1) * (W ^ 2)) =
          fun u : ℝ ↦ B * ((mvnMatrixCosh (u • G) - 1) * (W ^ 2)) := by
        funext u; rw [Matrix.mul_assoc]
      rw [heq]
      simpa only [zero_mul, zero_add, Matrix.mul_assoc] using hm
    have hd11 : HasDerivAt (fun u ↦ 1 + B * (mvnMatrixCosh (u • G) - 1) * (W ^ 2) * B)
        ((-B) * (-Shs * W * B)) s := by
      have hm := (hasDerivAt_const s (1 : Matrix ι ι ℝ)).fun_add
        (hasDerivAt_matrix_mul hdBCW2 (hasDerivAt_const s B))
      have hv : (0 : Matrix ι ι ℝ) + (B * Shs * W * B + B * Cs * (W ^ 2) * 0) =
          (-B) * (-Shs * W * B) := by simp [Matrix.mul_assoc]
      rwa [hv] at hm
    have hd12 : HasDerivAt
        (fun u ↦ (-s2) • (B * (mvnMatrixCosh (u • G) - 1) * (W ^ 2)).toEuclideanLin x)
        ((-B).toEuclideanLin (s2 • (Shs * W).toEuclideanLin x)) s := by
      have hm := (hasDerivAt_toEuclideanLin hdBCW2 (hasDerivAt_const s x)).const_smul (-s2)
      have hv : (-s2) • ((B * Shs * W).toEuclideanLin x + (B * Cs * (W ^ 2)).toEuclideanLin 0) =
          (-B).toEuclideanLin (s2 • (Shs * W).toEuclideanLin x) := by
        rw [map_zero, add_zero, Matrix.mul_assoc, toEuclideanLin_mul_apply, map_smul, map_neg,
          LinearMap.neg_apply, neg_smul, ← smul_neg]
      rwa [hv] at hm
    have hd13 : HasDerivAt (fun u ↦ -B * mvnMatrixSinh (u • G) * W)
        ((-B) * mvnMatrixCosh (s • G)) s := by
      have hm1 := hasDerivAt_matrix_mul (hasDerivAt_const s (-B)) hdS
      have hm2 := hasDerivAt_matrix_mul hm1 (hasDerivAt_const s W)
      have hv : (0 * Shs + (-B) * (G * mvnMatrixCosh (s • G))) * W + (-B * Shs) * 0 =
          (-B) * mvnMatrixCosh (s • G) := by
        rw [zero_mul, zero_add, mul_zero, add_zero, hGC]
        calc ((-B) * (mvnMatrixCosh (s • G) * G)) * W
          _ = -((B * mvnMatrixCosh (s • G)) * (G * W)) := by simp [Matrix.mul_assoc]
          _ = -((B * (G * W)) * mvnMatrixCosh (s • G)) := by
              have hc : Commute (mvnMatrixCosh (s • G)) (G * W) :=
                (commute_mvnMatrixCosh ((Commute.refl G).smul_right s)).symm.mul_right
                  (commute_mvnMatrixCosh
                    (G.commute_covariancePseudoInverse.symm.smul_right s)).symm
              rw [Matrix.mul_assoc B _ _, hc.eq, ← Matrix.mul_assoc]
          _ = (-B) * mvnMatrixCosh (s • G) := by
              rw [← Matrix.mul_assoc B G W, hBGW, Matrix.neg_mul]
      rwa [hv] at hm2
    have hd22 : HasDerivAt
        (fun u ↦ 1 + 2 * ⟪x, ((mvnMatrixCosh (u • G) - 1) * (W ^ 2)).toEuclideanLin x⟫)
        (⟪s2 • x, s2 • (Shs * W).toEuclideanLin x⟫) s := by
      have hlin := hasDerivAt_toEuclideanLin hdCW2 (hasDerivAt_const s x)
      simp only [map_zero, add_zero] at hlin
      have hinn := hasDerivAt_inner_euclidean (hasDerivAt_const s x) hlin
      rw [inner_zero_left, zero_add] at hinn
      have hm := (hasDerivAt_const s (1 : ℝ)).fun_add (hinn.const_mul 2)
      have hv : (0 : ℝ) + 2 * ⟪x, (Shs * W).toEuclideanLin x⟫ =
          ⟪s2 • x, s2 • (Shs * W).toEuclideanLin x⟫ := by
        rw [zero_add, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hs2_sq]
      rwa [hv] at hm
    have hdSW : HasDerivAt (fun u ↦ mvnMatrixSinh (u • G) * W)
        (mvnMatrixCosh (s • G) * (G * W)) s := by
      have hm := hasDerivAt_matrix_mul hdS (hasDerivAt_const s W)
      simpa only [mul_zero, add_zero, hGC, Matrix.mul_assoc] using hm
    have hd23 : HasDerivAt (fun u ↦ s2 • (mvnMatrixSinh (u • G) * W).toEuclideanLin x)
        ((mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x)) s := by
      have hm := (hasDerivAt_toEuclideanLin hdSW (hasDerivAt_const s x)).const_smul s2
      have hv : s2 • ((mvnMatrixCosh (s • G) * (G * W)).toEuclideanLin x +
          (mvnMatrixSinh (s • G) * W).toEuclideanLin 0) =
          (mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x) := by
        rw [map_zero, add_zero, toEuclideanLin_mul_apply, hGWx, map_smul]
      rwa [hv] at hm
    have hGCs1 : Commute G Cs :=
      (commute_mvnMatrixCosh ((Commute.refl G).smul_right s)).sub_right (Commute.one_right G)
    have hGC_s : G * G * Cs = Cs * (G * G) := (hGCs1.mul_left hGCs1).eq
    have hd31 : HasDerivAt (fun u ↦ -mvnMatrixSinh (u • G) * W * B)
        ((-B) * (1 + B * Cs * (W ^ 2) * B) +
          mvnOuter (s2 • x) ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x)) s := by
      have hm := hasDerivAt_matrix_mul hdSW.fun_neg (hasDerivAt_const s B)
      have heq_fn : (fun u : ℝ ↦ -mvnMatrixSinh (u • G) * W * B) =
          fun u : ℝ ↦ -(mvnMatrixSinh (u • G) * W) * B := by
        funext u; simp [Matrix.mul_assoc]
      have hBCW2_t : (B * Cs * (W ^ 2))ᵀ = Cs * (W ^ 2) * B := by
        have hW2t : (W ^ 2)ᵀ = W ^ 2 := by rw [sq, Matrix.transpose_mul, hWt]
        have hW2C : W ^ 2 * Cs = Cs * (W ^ 2) := by
          rw [sq, Matrix.mul_assoc, hWC, ← Matrix.mul_assoc, hWC, Matrix.mul_assoc]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hW2t, hCt, hB.eq, ← Matrix.mul_assoc, hW2C]
      have hout : mvnOuter (s2 • x) ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x) =
          -((2 : ℝ) • mvnOuter x x * Cs * (W ^ 2) * B) := by
        rw [mvnOuter_smul_left, mvnOuter_smul_right, smul_smul, mul_neg, hs2_sq, neg_smul]
        nth_rw 1 [← Matrix.transpose_transpose (B * Cs * (W ^ 2))]
        rw [← mvnOuter_mul x x (B * Cs * (W ^ 2))ᵀ, hBCW2_t]
        simp [Matrix.mul_assoc]
      have hg2 : B * (B * Cs * (W ^ 2) * B) + (2 : ℝ) • mvnOuter x x * Cs * (W ^ 2) * B =
          Cs * B := by
        calc B * (B * Cs * (W ^ 2) * B) + (2 : ℝ) • mvnOuter x x * Cs * (W ^ 2) * B
          _ = (B * B + (2 : ℝ) • mvnOuter x x) * Cs * (W ^ 2) * B := by
              rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]; simp [Matrix.mul_assoc]
          _ = ((G * G) * Cs) * (W ^ 2) * B := by
              rw [← mvnGeodesicG2_def, ← mvnGeodesicG_mul_self hB x]
          _ = Cs * ((G * G * (W ^ 2)) * B) := by rw [hGC_s]; simp [Matrix.mul_assoc]
          _ = Cs * B := by rw [hG2W2, hGWB]
      have h1C : mvnMatrixCosh (s • G) * B = B + Cs * B := by
        dsimp [Cs]; rw [Matrix.sub_mul, one_mul, add_sub_cancel]
      have hv : -(mvnMatrixCosh (s • G) * (G * W)) * B + -(mvnMatrixSinh (s • G) * W) * 0 =
          (-B) * (1 + B * Cs * (W ^ 2) * B) +
            mvnOuter (s2 • x) ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x) := by
        rw [mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc (mvnMatrixCosh (s • G)) (G * W) B,
          hGWB, h1C, ← hg2, hout, Matrix.neg_mul, Matrix.mul_add, mul_one]
        abel
      rw [heq_fn]
      exact hv ▸ hm
    have hd33 := hasDerivAt_mvnMatrixCosh_smul G s
    have hblk := hasDerivAt_eriksenBlocks hd11 hd12 hd13 hd12 hd22 hd23 hd31 hd23 hd33
    have h31t : ((-Shs * W * B)ᵀ).toEuclideanLin (s2 • x) =
        (-B).toEuclideanLin (s2 • (Shs * W).toEuclideanLin x) := by
      have ht : (-Shs * W * B)ᵀ = (-B) * (Shs * W) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, hB.eq, hWt, hSt,
          Matrix.mul_neg W Shs, Matrix.mul_neg B (W * Shs), hWS, ← Matrix.neg_mul]
      rw [ht, toEuclideanLin_mul_apply, map_smul, map_smul]
    have h33t : ((mvnMatrixCosh (s • G))ᵀ).toEuclideanLin (s2 • x) =
        (mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x) := by
      rw [(isSymm_mvnMatrixCosh ((isSymm_mvnGeodesicG x B).smul s)).eq]
    have hrow3_mid : (-B).toEuclideanLin ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x) +
        (1 + 2 * ⟪x, (Cs * (W ^ 2)).toEuclideanLin x⟫) • (s2 • x) + 0 =
        (mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x) := by
      have hout_x : ((2 : ℝ) • mvnOuter x x * Cs * (W ^ 2)).toEuclideanLin x =
          (2 * ⟪x, (Cs * (W ^ 2)).toEuclideanLin x⟫) • x := by
        rw [Matrix.mul_assoc ((2 : ℝ) • mvnOuter x x) Cs (W ^ 2), toEuclideanLin_mul_apply,
          map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_mvnOuter, smul_smul]
      have hg2x : (B * B * Cs * (W ^ 2)).toEuclideanLin x +
          (2 * ⟪x, (Cs * (W ^ 2)).toEuclideanLin x⟫) • x = Cs.toEuclideanLin x := by
        rw [← hout_x, ← LinearMap.add_apply, ← map_add Matrix.toEuclideanLin]
        have hmat : B * B * Cs * (W ^ 2) + (2 : ℝ) • mvnOuter x x * Cs * (W ^ 2) =
            Cs * (G * W) := by
          calc B * B * Cs * (W ^ 2) + (2 : ℝ) • mvnOuter x x * Cs * (W ^ 2)
            _ = (B * B + (2 : ℝ) • mvnOuter x x) * Cs * (W ^ 2) := by
                rw [Matrix.add_mul, Matrix.add_mul]
            _ = ((G * G) * Cs) * (W ^ 2) := by
                rw [← mvnGeodesicG2_def, ← mvnGeodesicG_mul_self hB x]
            _ = Cs * (G * G * (W ^ 2)) := by rw [hGC_s, Matrix.mul_assoc]
            _ = Cs * (G * W) := by rw [hG2W2]
        rw [hmat, toEuclideanLin_mul_apply, hGWx]
      have hbb : (-B).toEuclideanLin ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x) =
          s2 • (B * B * Cs * (W ^ 2)).toEuclideanLin x := by
        rw [map_smul, map_neg, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg,
          ← toEuclideanLin_mul_apply]
        simp [Matrix.mul_assoc]
      have hsum_x : (B * B * Cs * (W ^ 2)).toEuclideanLin x +
          (1 + 2 * ⟪x, (Cs * (W ^ 2)).toEuclideanLin x⟫) • x =
          (mvnMatrixCosh (s • G)).toEuclideanLin x := by
        rw [add_smul, one_smul, ← add_assoc, add_right_comm _ x _, hg2x]
        dsimp [Cs]
        rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply, sub_add_cancel]
      rw [add_zero, hbb, smul_comm _ s2 x, ← smul_add, hsum_x, map_smul]
    have hrow3_3 : (-B) * (-B * Shs * W) + mvnOuter (s2 • x) (s2 • (Shs * W).toEuclideanLin x) + 0 =
        G * Shs := by
      have hSWt : (Shs * W)ᵀ = Shs * W := by rw [Matrix.transpose_mul, hWt, hSt, hWS]
      have hout : mvnOuter (s2 • x) (s2 • (Shs * W).toEuclideanLin x) =
          (2 : ℝ) • mvnOuter x x * Shs * W := by
        rw [mvnOuter_smul_left, mvnOuter_smul_right, smul_smul, hs2_sq]
        nth_rw 1 [← hSWt]
        rw [← mvnOuter_mul x x (Shs * W), Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul]
      have hGS2 : G * G * Shs = Shs * (G * G) := by
        rw [Matrix.mul_assoc, hGS, ← Matrix.mul_assoc, hGS, Matrix.mul_assoc]
      rw [add_zero, hout]
      calc (-B) * (-B * Shs * W) + (2 : ℝ) • mvnOuter x x * Shs * W
        _ = (B * B + (2 : ℝ) • mvnOuter x x) * Shs * W := by
            rw [Matrix.add_mul, Matrix.add_mul]; simp [Matrix.mul_assoc]
        _ = ((G * G) * Shs) * W := by rw [← mvnGeodesicG2_def, ← mvnGeodesicG_mul_self hB x]
        _ = Shs * (G * G * W) := by rw [hGS2, Matrix.mul_assoc]
        _ = G * Shs := by rw [hG2W, hGS]
    have hAtil_eq : eriksenBlocks
        ((-B) * (-Shs * W * B))
        ((-B).toEuclideanLin (s2 • (Shs * W).toEuclideanLin x))
        ((-B) * mvnMatrixCosh (s • G))
        ((-B).toEuclideanLin (s2 • (Shs * W).toEuclideanLin x))
        (⟪s2 • x, s2 • (Shs * W).toEuclideanLin x⟫)
        ((mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x))
        ((-B) * (1 + B * Cs * (W ^ 2) * B) +
          mvnOuter (s2 • x) ((-s2) • (B * Cs * (W ^ 2)).toEuclideanLin x))
        ((mvnMatrixCosh (s • G)).toEuclideanLin (s2 • x))
        (G * mvnMatrixSinh (s • G)) = Atil * Etil s := by
      dsimp only [Atil, Etil, Cs, Shs] at *
      rw [eriksenBlocks_mul]
      congr 1
      · simp only [zero_mul, mvnOuter_zero_left, zero_add]
      · simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add]
      · simp only [zero_mul, mvnOuter_zero_left, zero_add]
      · simp only [map_zero, zero_smul, add_zero, zero_add]; exact h31t.symm
      · simp only [inner_zero_left, zero_mul, zero_add]
      · simp only [map_zero, zero_smul, add_zero, zero_add]; exact h33t.symm
      · simp only [zero_mul, add_zero]
      · simp only [map_zero, LinearMap.zero_apply]; exact hrow3_mid.symm
      · simp only [zero_mul]; exact hrow3_3.symm
    exact hAtil_eq ▸ hblk
  have hExp_til : NormedSpace.exp (t • Atil) = Etil t := by
    have hprod_zero : ∀ s : ℝ,
        HasDerivAt (fun u ↦ NormedSpace.exp (u • (-Atil)) * Etil u) 0 s := fun s ↦ by
      have hexp_d := hasDerivAt_exp_smul_const (-Atil) s
      have hm := hasDerivAt_matrix_mul hexp_d (hEtil_deriv s)
      have hv : (NormedSpace.exp (s • (-Atil)) * (-Atil)) * Etil s +
          NormedSpace.exp (s • (-Atil)) * (Atil * Etil s) = 0 := by
        simp [Matrix.mul_assoc]
      exact hv ▸ hm
    have hc := eq_of_hasDerivAt_zero hprod_zero t 0
    rw [zero_smul, NormedSpace.exp_zero, hEtil_zero, mul_one] at hc
    have hcomm : Commute (t • Atil) (t • (-Atil)) := by
      simp [Commute, SemiconjBy, smul_neg]
    have hmul1 : NormedSpace.exp (t • Atil) * NormedSpace.exp (t • (-Atil)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
    calc NormedSpace.exp (t • Atil)
      _ = NormedSpace.exp (t • Atil) * (NormedSpace.exp (t • (-Atil)) * Etil t) := by
          rw [hc, mul_one]
      _ = (NormedSpace.exp (t • Atil) * NormedSpace.exp (t • (-Atil))) * Etil t := by
          rw [Matrix.mul_assoc]
      _ = Etil t := by rw [hmul1, one_mul]
  have hconj := Matrix.exp_conj Q (t • mvnEriksenGenerator x B) hQu
  rw [hQinv, Matrix.mul_smul, Matrix.smul_mul, hQAQ, hExp_til, ← mvnEriksenExp_def] at hconj
  calc mvnEriksenExp t x B
    _ = (Q * Q) * mvnEriksenExp t x B * (Q * Q) := by rw [hQQ, one_mul, mul_one]
    _ = Q * (Q * mvnEriksenExp t x B * Q) * Q := by simp [Matrix.mul_assoc]
    _ = Q * Etil t * Q := by rw [← hconj]

/-- Closed-form hyperbolic expression `\eqref{MVNgeodesic_solution}` for the canonical mean
parameter `δ(t)` of the origin geodesic:
`δ(t) = (-B (cosh(t G) - I) (G⁻)² + sinh(t G) G⁻) x`. -/
theorem mvnOriginCanonicalGeodesic_fst_eq_hyperbolic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    (mvnOriginCanonicalGeodesic t x B).1 =
      (-B * (mvnMatrixCosh (t • mvnGeodesicG x B) - 1) *
          ((mvnGeodesicG x B).covariancePseudoInverse ^ 2) +
        mvnMatrixSinh (t • mvnGeodesicG x B) *
          (mvnGeodesicG x B).covariancePseudoInverse).toEuclideanLin x := by
  have hE := mvnEriksenExp_eq_conj_hyperbolic hB t x
  dsimp only at hE
  rw [eriksenBlocks_mul, eriksenBlocks_mul] at hE
  ext i
  rw [mvnOriginCanonicalGeodesic_fst_apply, hE]
  simp [eriksenBlocks, Matrix.toLpLin_apply, ← mul_assoc]

/-- Closed-form hyperbolic expression `\eqref{MVNgeodesic_solution}` for the canonical precision
matrix `Δ(t)` of the origin geodesic:
`Δ(t) = I + (1/2)(cosh(t G) - I) + (1/2) B (cosh(t G) - I) (G⁻)² B - (1/2) sinh(t G) G⁻ B -
  (1/2) B sinh(t G) G⁻`. -/
theorem mvnOriginCanonicalGeodesic_snd_eq_hyperbolic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    (mvnOriginCanonicalGeodesic t x B).2 =
      1 + (1 / 2 : ℝ) • (mvnMatrixCosh (t • mvnGeodesicG x B) - 1) +
        (1 / 2 : ℝ) • (B * (mvnMatrixCosh (t • mvnGeodesicG x B) - 1) *
          ((mvnGeodesicG x B).covariancePseudoInverse ^ 2) * B) -
        (1 / 2 : ℝ) • (mvnMatrixSinh (t • mvnGeodesicG x B) *
          (mvnGeodesicG x B).covariancePseudoInverse * B) -
        (1 / 2 : ℝ) • (B * mvnMatrixSinh (t • mvnGeodesicG x B) *
          (mvnGeodesicG x B).covariancePseudoInverse) := by
  have hE := mvnEriksenExp_eq_conj_hyperbolic hB t x
  dsimp only at hE
  rw [eriksenBlocks_mul, eriksenBlocks_mul] at hE
  have hrr2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinl : ∀ (M₁₁ : Matrix ι ι ℝ) v₁₂ M₁₃ v₂₁ m₂₂ v₂₃ M₃₁ v₃₂ M₃₃ (i j : ι),
      eriksenBlocks M₁₁ v₁₂ M₁₃ v₂₁ m₂₂ v₂₃ M₃₁ v₃₂ M₃₃ (Sum.inl i) (Sum.inl j) = M₁₁ i j :=
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl
  ext i j
  rw [mvnOriginCanonicalGeodesic_snd_apply, hE, hinl]
  simp only [mvnOuter_zero_left, mvnOuter_zero_right, add_zero, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring_nf
  rw [hrr2]
  ring

private lemma mvnEriksenExp_mid_mid_eq_hyperbolic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    mvnEriksenExp t x B (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ())) =
      1 + 2 * ⟪x, ((mvnMatrixCosh (t • mvnGeodesicG x B) - 1) *
        ((mvnGeodesicG x B).covariancePseudoInverse ^ 2)).toEuclideanLin x⟫ := by
  have hE := mvnEriksenExp_eq_conj_hyperbolic hB t x
  dsimp only at hE
  rw [eriksenBlocks_mul, eriksenBlocks_mul] at hE
  rw [hE]
  simp [eriksenBlocks]

/-- Half-angle Gram factorization of `(δ(t), Δ(t))` and the center entry of `mvnEriksenExp`:
setting `F(t) = cosh((t/2) G) - B sinh((t/2) G) G⁻` and `f(t) = 2 sinh((t/2) G) G⁻ x`, we have
`Δ(t) = F(t) F(t)ᵀ`, `δ(t) = F(t) f(t)`, and `E₂₂(t) = 1 + ‖f(t)‖²`. -/
theorem mvnOriginCanonicalGeodesic_halfAngle {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let G := mvnGeodesicG x B
    let W := G.covariancePseudoInverse
    let F := mvnMatrixCosh ((t / 2) • G) - B * mvnMatrixSinh ((t / 2) • G) * W
    let f := ((2 : ℝ) • (mvnMatrixSinh ((t / 2) • G) * W)).toEuclideanLin x
    (mvnOriginCanonicalGeodesic t x B).2 = F * Fᵀ ∧
      (mvnOriginCanonicalGeodesic t x B).1 = F.toEuclideanLin f ∧
      mvnEriksenExp t x B (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ())) = 1 + ‖f‖ ^ 2 := by
  intro G W F f
  let M := (t / 2) • G
  let c := mvnMatrixCosh M
  let s := mvnMatrixSinh M
  have h2M : M + M = t • G := by dsimp [M]; rw [← add_smul]; ring_nf
  have hexp_pos : NormedSpace.exp M * NormedSpace.exp M = NormedSpace.exp (t • G) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl M), h2M]
  have hexp_neg : NormedSpace.exp (-M) * NormedSpace.exp (-M) = NormedSpace.exp (-(t • G)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (-M)), ← neg_add, h2M]
  have hexp_pm : NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl M).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hexp_mp : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl M).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have hss : s * s = (1 / 2 : ℝ) • (mvnMatrixCosh (t • G) - 1) := by
    dsimp only [s]
    rw [mvnMatrixSinh_def, mvnMatrixCosh_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hexp_pos, hexp_pm, hexp_mp, hexp_neg]
    ext i j; simp [Matrix.one_apply]; ring
  have hcc : c * c = 1 + (1 / 2 : ℝ) • (mvnMatrixCosh (t • G) - 1) := by
    dsimp only [c]
    rw [mvnMatrixCosh_def, mvnMatrixCosh_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hexp_pos, hexp_pm, hexp_mp, hexp_neg]
    ext i j; simp [Matrix.one_apply]; ring
  have hcs : c * s = (1 / 2 : ℝ) • mvnMatrixSinh (t • G) := by
    dsimp only [c, s]
    rw [mvnMatrixCosh_def, mvnMatrixSinh_def, mvnMatrixSinh_def, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hexp_pos, hexp_pm, hexp_mp,
      hexp_neg]
    ext i j; simp; ring
  have hsc : s * c = (1 / 2 : ℝ) • mvnMatrixSinh (t • G) := by
    dsimp only [c, s]
    rw [mvnMatrixSinh_def, mvnMatrixCosh_def, mvnMatrixSinh_def, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hexp_pos, hexp_pm, hexp_mp,
      hexp_neg]
    ext i j; simp; ring
  have hct : cᵀ = c := isSymm_mvnMatrixCosh ((isSymm_mvnGeodesicG x B).smul (t / 2))
  have hst : sᵀ = s := isSymm_mvnMatrixSinh ((isSymm_mvnGeodesicG x B).smul (t / 2))
  have hWt : Wᵀ = W := isSymm_pseudoInverse_mvnGeodesicG x B
  have hWs : W * s = s * W :=
    (commute_mvnMatrixSinh (G.commute_covariancePseudoInverse.symm.smul_right (t / 2))).eq
  have hFt : Fᵀ = c - s * W * B := by
    dsimp [F]
    rw [Matrix.transpose_sub, hct, Matrix.transpose_mul, Matrix.transpose_mul, hWt, hst, hB.eq,
      ← Matrix.mul_assoc, hWs]
  refine ⟨?_, ?_, ?_⟩
  · rw [mvnOriginCanonicalGeodesic_snd_eq_hyperbolic hB t x, hFt]
    have h1 : c * (s * W * B) = (1 / 2 : ℝ) • (mvnMatrixSinh (t • G) * W * B) := by
      calc c * (s * W * B) = (c * s) * W * B := by simp [Matrix.mul_assoc]
        _ = (1 / 2 : ℝ) • (mvnMatrixSinh (t • G) * W * B) := by
            rw [hcs, Matrix.smul_mul, Matrix.smul_mul]
    have h2 : (B * s * W) * c = (1 / 2 : ℝ) • (B * mvnMatrixSinh (t • G) * W) := by
      have hWc : W * c = c * W :=
        (commute_mvnMatrixCosh (G.commute_covariancePseudoInverse.symm.smul_right (t / 2))).eq
      calc (B * s * W) * c = B * (s * c) * W := by
            rw [Matrix.mul_assoc _ W c, hWc]; simp [Matrix.mul_assoc]
        _ = (1 / 2 : ℝ) • (B * mvnMatrixSinh (t • G) * W) := by
            rw [hsc, Matrix.mul_smul, Matrix.smul_mul]
    have h3 : (B * s * W) * (s * W * B) =
        (1 / 2 : ℝ) • (B * (mvnMatrixCosh (t • G) - 1) * (W ^ 2) * B) := by
      calc (B * s * W) * (s * W * B)
        _ = B * (s * (W * s) * W) * B := by simp [Matrix.mul_assoc]
        _ = B * ((s * s) * (W ^ 2)) * B := by rw [hWs, sq]; simp [Matrix.mul_assoc]
        _ = (1 / 2 : ℝ) • (B * (mvnMatrixCosh (t • G) - 1) * (W ^ 2) * B) := by
            rw [hss, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
    have hrhs : F * (c - s * W * B) =
        c * c - (B * s * W) * c - (c * (s * W * B) - (B * s * W) * (s * W * B)) := by
      dsimp only [F]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    rw [hrhs, hcc, h1, h2, h3]
    ext i j; simp; ring
  · rw [mvnOriginCanonicalGeodesic_fst_eq_hyperbolic hB t x]
    change (-B * (mvnMatrixCosh (t • G) - 1) * (W ^ 2) + mvnMatrixSinh (t • G) * W).toEuclideanLin
        x = (c - B * s * W).toEuclideanLin (((2 : ℝ) • (s * W)).toEuclideanLin x)
    rw [← toEuclideanLin_mul_apply]
    congr 2
    rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul]
    have h1 : (2 : ℝ) • (c * (s * W)) = mvnMatrixSinh (t • G) * W := by
      rw [← Matrix.mul_assoc c s W, hcs, Matrix.smul_mul, smul_smul]
      norm_num
    have h2 : (2 : ℝ) • ((B * s * W) * (s * W)) =
        B * (mvnMatrixCosh (t • G) - 1) * (W ^ 2) := by
      calc (2 : ℝ) • ((B * s * W) * (s * W))
        _ = (2 : ℝ) • (B * (s * (W * s) * W)) := by simp [Matrix.mul_assoc]
        _ = (2 : ℝ) • (B * ((s * s) * (W ^ 2))) := by rw [hWs, sq]; simp [Matrix.mul_assoc]
        _ = B * (mvnMatrixCosh (t • G) - 1) * (W ^ 2) := by
            rw [hss, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            norm_num [Matrix.mul_assoc]
    rw [h1, h2, Matrix.neg_mul, Matrix.neg_mul]
    abel
  · rw [mvnEriksenExp_mid_mid_eq_hyperbolic hB t x, ← real_inner_self_eq_norm_sq]
    dsimp only [f]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply]
    have ht_f : ((2 : ℝ) • (s * W))ᵀ * ((2 : ℝ) • (s * W)) =
        (2 : ℝ) • ((mvnMatrixCosh (t • G) - 1) * (W ^ 2)) := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hWt, hst, hWs, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      calc ((2 * 2 : ℝ) • ((s * W) * (s * W)))
        _ = (4 : ℝ) • (s * (W * s) * W) := by norm_num [Matrix.mul_assoc]
        _ = (4 : ℝ) • ((s * s) * (W ^ 2)) := by rw [hWs, sq]; simp [Matrix.mul_assoc]
        _ = (2 : ℝ) • ((mvnMatrixCosh (t • G) - 1) * (W ^ 2)) := by
            rw [hss, Matrix.smul_mul, smul_smul]; norm_num
    change 1 + 2 * ⟪x, ((mvnMatrixCosh (t • G) - 1) * (W ^ 2)).toEuclideanLin x⟫ =
      1 + ⟪x, (((2 : ℝ) • (s * W))ᵀ * ((2 : ℝ) • (s * W))).toEuclideanLin x⟫
    rw [ht_f, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, real_inner_smul_right]

/-- Schur identity for the center entry of `mvnEriksenExp`:
`E₂₂(t) = 1 + ⟪δ(t), Δ(t)⁻¹ δ(t)⟫`. -/
theorem mvnEriksenExp_mid_mid_eq_one_add_inner {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    mvnEriksenExp t x B (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ())) =
      1 + ⟪(mvnOriginCanonicalGeodesic t x B).1,
        (mvnOriginCanonicalGeodesic t x B).2⁻¹.toEuclideanLin
          (mvnOriginCanonicalGeodesic t x B).1⟫ := by
  obtain ⟨hΔ_eq, hδ_eq, hE22⟩ := mvnOriginCanonicalGeodesic_halfAngle hB t x
  let G := mvnGeodesicG x B
  let W := G.covariancePseudoInverse
  let F := mvnMatrixCosh ((t / 2) • G) - B * mvnMatrixSinh ((t / 2) • G) * W
  let f := ((2 : ℝ) • (mvnMatrixSinh ((t / 2) • G) * W)).toEuclideanLin x
  have hΔ_det : (mvnOriginCanonicalGeodesic t x B).2.det ≠ 0 :=
    (posDef_mvnOriginCanonicalGeodesic_snd hB t x).det_pos.ne'
  have hF_det_mul : F.det * Fᵀ.det ≠ 0 := by
    rw [← Matrix.det_mul]; exact hΔ_eq ▸ hΔ_det
  have hF_unit : IsUnit F.det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hF_det_mul).1
  have hFt_unit : IsUnit Fᵀ.det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hF_det_mul).2
  have hquad : ⟪(mvnOriginCanonicalGeodesic t x B).1,
      (mvnOriginCanonicalGeodesic t x B).2⁻¹.toEuclideanLin
        (mvnOriginCanonicalGeodesic t x B).1⟫ = ‖f‖ ^ 2 := by
    rw [hΔ_eq, hδ_eq]
    change ⟪F.toEuclideanLin f, (F * Fᵀ)⁻¹.toEuclideanLin (F.toEuclideanLin f)⟫ = ‖f‖ ^ 2
    rw [Matrix.mul_inv_rev, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply]
    have hmat : Fᵀ * (Fᵀ⁻¹ * F⁻¹) * F = 1 := by
      calc Fᵀ * (Fᵀ⁻¹ * F⁻¹) * F = (Fᵀ * Fᵀ⁻¹) * (F⁻¹ * F) := by simp [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hFt_unit, Matrix.nonsing_inv_mul _ hF_unit, one_mul]
    rw [hmat, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  rw [hE22, hquad]

/-- Exact verification of the first-order origin geodesic ODEs `\eqref{MVNgeodesic_odes}`: for every
`x : EuclideanSpace ℝ ι` and symmetric `B : Matrix ι ι ℝ`, `mvnOriginGeodesic · x B` satisfies
`IsOriginFirstOrderGeodesic x B`. -/
theorem isOriginFirstOrderGeodesic_mvnOriginGeodesic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    IsOriginFirstOrderGeodesic x B (fun t ↦ (mvnOriginGeodesic t x B).1)
      (fun t ↦ (mvnOriginGeodesic t x B).2) := by
  rw [isOriginFirstOrderGeodesic_iff]
  refine ⟨by simp, by simp, fun t ↦ posDef_mvnOriginGeodesic_snd hB t x, fun t ↦ ?_⟩
  let A := mvnEriksenGenerator x B
  let δ := fun s ↦ (mvnOriginCanonicalGeodesic s x B).1
  let Δ := fun s ↦ (mvnOriginCanonicalGeodesic s x B).2
  have hE_deriv : HasDerivAt (fun s ↦ mvnEriksenExp s x B) (A * mvnEriksenExp t x B) t := by
    simp_rw [mvnEriksenExp_def]
    exact hasDerivAt_exp_smul_const' A t
  have hEsymm : (mvnEriksenExp t x B).IsSymm := isSymm_mvnEriksenExp hB t x
  have hΔ_deriv : HasDerivAt Δ (-B * Δ t + mvnOuter x (δ t)) t := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hij := (hasDerivAt_matrix_iff.mp hE_deriv) (Sum.inl i) (Sum.inl j)
    have hval : (A * mvnEriksenExp t x B) (Sum.inl i) (Sum.inl j) =
        (-B * Δ t + mvnOuter x (δ t)) i j := by
      dsimp only [A, Δ, δ]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
        mvnEriksenGenerator_inl_inl, mvnEriksenGenerator_inl_mid, mvnEriksenGenerator_inl_inr,
        zero_mul, Finset.sum_const_zero, add_zero, Matrix.add_apply, mvnOuter_apply,
        mvnOriginCanonicalGeodesic_fst_apply, mvnOriginCanonicalGeodesic_snd_apply,
        hEsymm.apply (Sum.inl j) (Sum.inr (Sum.inl ())), Matrix.neg_apply, neg_mul,
        Finset.sum_neg_distrib]
    simp_rw [Δ, mvnOriginCanonicalGeodesic_snd_apply]
    exact hval ▸ hij
  have hδ_deriv : HasDerivAt δ
      ((-B).toEuclideanLin (δ t) +
        (1 + ⟪δ t, (Δ t)⁻¹.toEuclideanLin (δ t)⟫) • x) t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    have hi := (hasDerivAt_matrix_iff.mp hE_deriv) (Sum.inl i) (Sum.inr (Sum.inl ()))
    have hval : (A * mvnEriksenExp t x B) (Sum.inl i) (Sum.inr (Sum.inl ())) =
        ((-B).toEuclideanLin (δ t) + (1 + ⟪δ t, (Δ t)⁻¹.toEuclideanLin (δ t)⟫) • x) i := by
      dsimp only [A, δ, Δ]
      rw [← mvnEriksenExp_mid_mid_eq_one_add_inner hB t x]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
        mvnEriksenGenerator_inl_inl, mvnEriksenGenerator_inl_mid, mvnEriksenGenerator_inl_inr,
        zero_mul, Finset.sum_const_zero, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
        mvnOriginCanonicalGeodesic_fst_apply, mul_comm]
    simp_rw [δ, mvnOriginCanonicalGeodesic_fst_apply]
    exact hval ▸ hi
  have hΔ_pd : (Δ t).PosDef := posDef_mvnOriginCanonicalGeodesic_snd hB t x
  have hΔ_det : IsUnit (Δ t).det := isUnit_iff_ne_zero.mpr hΔ_pd.det_pos.ne'
  have hΔ_unit : IsUnit (Δ t) := (Matrix.isUnit_iff_isUnit_det _).mpr hΔ_det
  have hΔ_symm : (Δ t).IsSymm := isSymm_mvnOriginCanonicalGeodesic_snd hB t x
  have hΔinv_t : ((Δ t)⁻¹)ᵀ = (Δ t)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hΔ_symm.eq]
  have hS_deriv : HasDerivAt (fun s ↦ (mvnOriginGeodesic s x B).2)
      ((mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1)) t := by
    have hinv := hasDerivAt_matrix_inv hΔ_deriv hΔ_unit
    have heq_S : (fun s ↦ (mvnOriginGeodesic s x B).2) = fun s ↦ (Δ s)⁻¹ := by
      ext s i j; simp [mvnOriginGeodesic_snd, Δ]
    rw [heq_S]
    have hval : -(Δ t)⁻¹ * (-B * Δ t + mvnOuter x (δ t)) * (Δ t)⁻¹ =
        (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1) := by
      simp only [mvnOriginGeodesic_fst, mvnOriginGeodesic_snd, Δ, δ]
      symm
      calc (Δ t)⁻¹ * (B - mvnOuter x ((Δ t)⁻¹.toEuclideanLin (δ t)))
        _ = (Δ t)⁻¹ * B - (Δ t)⁻¹ * mvnOuter x (δ t) * (Δ t)⁻¹ := by
            rw [Matrix.mul_sub]
            nth_rw 3 [← hΔinv_t]
            rw [← mvnOuter_mul, Matrix.mul_assoc]
        _ = (Δ t)⁻¹ * B * (Δ t * (Δ t)⁻¹) - (Δ t)⁻¹ * mvnOuter x (δ t) * (Δ t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hΔ_det, mul_one]
        _ = -(Δ t)⁻¹ * (-B * Δ t + mvnOuter x (δ t)) * (Δ t)⁻¹ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp [Matrix.mul_assoc, sub_eq_add_neg]
    exact hval ▸ hinv
  have hμ_deriv : HasDerivAt (fun s ↦ (mvnOriginGeodesic s x B).1)
      ((mvnOriginGeodesic t x B).2.toEuclideanLin x) t := by
    have heq_μ : (fun s ↦ (mvnOriginGeodesic s x B).1) =
        fun s ↦ (mvnOriginGeodesic s x B).2.toEuclideanLin (δ s) := by
      ext s i; simp [mvnOriginGeodesic_fst, mvnOriginGeodesic_snd, δ]
    rw [heq_μ]
    have hm := hasDerivAt_toEuclideanLin hS_deriv hδ_deriv
    let μt := (mvnOriginGeodesic t x B).1
    let St := (mvnOriginGeodesic t x B).2
    have hSt_inv : St = (Δ t)⁻¹ := by simp [St, mvnOriginGeodesic_snd, Δ]
    have hμt_eq : μt = St.toEuclideanLin (δ t) := by
      simp [μt, St, mvnOriginGeodesic_fst, mvnOriginGeodesic_snd, δ]
    have hval : (St * (B - mvnOuter x μt)).toEuclideanLin (δ t) +
        St.toEuclideanLin ((-B).toEuclideanLin (δ t) +
          (1 + ⟪δ t, (Δ t)⁻¹.toEuclideanLin (δ t)⟫) • x) =
        St.toEuclideanLin x := by
      rw [toEuclideanLin_mul_apply, ← map_add St.toEuclideanLin, map_sub Matrix.toEuclideanLin,
        LinearMap.sub_apply, toEuclideanLin_mvnOuter, map_neg Matrix.toEuclideanLin,
        LinearMap.neg_apply, ← hSt_inv, ← hμt_eq, real_inner_comm μt (δ t), add_smul, one_smul]
      congr 1
      abel
    exact hval ▸ hm
  exact ⟨hμ_deriv, hS_deriv⟩

/-- Exact verification of the second-order MVN geodesic equations `\eqref{MVNgeodesics_base}` for
`mvnOriginGeodesic · x B` (`hB : B.IsSymm`). -/
theorem isMVNGeodesic_mvnOriginGeodesic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    IsMVNGeodesic (fun t ↦ (mvnOriginGeodesic t x B).1)
      (fun t ↦ (mvnOriginGeodesic t x B).2.toEuclideanLin x)
      (fun t ↦ (mvnOriginGeodesic t x B).2)
      (fun t ↦ (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1)) :=
  (isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x).isMVNGeodesic

/-- Exact verification of the second-order MVN geodesic equations `\eqref{MVNgeodesics_base}` for
the general basepoint geodesic `mvnGeodesicFrom μ₀ S₀ R · x B`. -/
theorem isMVNGeodesic_mvnGeodesicFrom (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    IsMVNGeodesic (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).1)
      (fun t ↦ (mvnAffineTangent (mvnOriginMatrix S₀ R)
        ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
          (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))).1)
      (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).2)
      (fun t ↦ (mvnAffineTangent (mvnOriginMatrix S₀ R)
        ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
          (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))).2) := by
  have h := (isMVNGeodesic_mvnOriginGeodesic hB x).affineParam (isUnit_mvnOriginMatrix hS₀ hR) μ₀
  simpa only [Prod.mk.eta, ← mvnGeodesicFrom_def] using h

end HyperbolicClosedForm

/-! ### Origin geodesic distance formula and unit-interval Fisher–Rao arc-length -/

section GeodesicDistance

/-- The Fisher–Rao geodesic distance `\eqref{MVNgeodesic_distance}` traversed over `t ∈ [0, 1]` by
an origin geodesic with initial velocity `(x, B)`:
`d_F = √((1 / 2) tr(B²) + ⟪x, x⟫)`. -/
def mvnOriginGeodesicDist {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (B * B).trace + ⟪x, x⟫)

/-- Defining formula for `mvnOriginGeodesicDist`. -/
theorem mvnOriginGeodesicDist_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    mvnOriginGeodesicDist x B = Real.sqrt ((1 / 2 : ℝ) * (B * B).trace + ⟪x, x⟫) := by rfl

@[simp, grind =]
theorem mvnOriginGeodesicDist_zero {ι : Type*} [Fintype ι] :
    mvnOriginGeodesicDist (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ) = 0 := by
  simp [mvnOriginGeodesicDist]

/-- Nonnegativity of `mvnOriginGeodesicDist`. -/
theorem mvnOriginGeodesicDist_nonneg {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) : 0 ≤ mvnOriginGeodesicDist x B :=
  Real.sqrt_nonneg _

/-- Positive homogeneity of `mvnOriginGeodesicDist` under velocity scaling. -/
theorem mvnOriginGeodesicDist_smul {ι : Type*} [Fintype ι] (s : ℝ) (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    mvnOriginGeodesicDist (s • x) (s • B) = |s| * mvnOriginGeodesicDist x B := by
  rw [mvnOriginGeodesicDist_def, mvnOriginGeodesicDist_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  have hsq : (1 / 2 : ℝ) * (s * s * (B * B).trace) + s * (s * ⟪x, x⟫) =
      s ^ 2 * ((1 / 2 : ℝ) * (B * B).trace + ⟪x, x⟫) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]

/-- Second expression in `\eqref{MVNgeodesic_distance}`:
`mvnOriginGeodesicDist x B = √((1 / 2) tr(G²))`. -/
theorem mvnOriginGeodesicDist_eq_sqrt_trace_mvnGeodesicG2 {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesicDist x B = Real.sqrt ((1 / 2 : ℝ) * (mvnGeodesicG2 x B).trace) := by
  rw [mvnOriginGeodesicDist_def, mvnGeodesicG2_def, Matrix.trace_add, Matrix.trace_smul,
    trace_mvnOuter, smul_eq_mul]
  congr 1
  ring

/-- Identification of `mvnOriginGeodesicDist x B` with the Fisher norm `mvnFisherNorm 1 (x, B)` at
the origin `(0, 1)`. -/
theorem mvnOriginGeodesicDist_eq_mvnFisherNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesicDist x B = mvnFisherNorm 1 (x, B) := by
  rw [mvnOriginGeodesicDist_def, mvnFisherNorm_def, mvnFisherNormSq_one,
    ← real_inner_self_eq_norm_sq, add_comm]

/-- Arc-length formula (`lines 258–262`): integrating the local Fisher speed along
`mvnOriginGeodesic · x B` over `t ∈ [0, 1]` equals `mvnOriginGeodesicDist x B`. -/
theorem integral_mvnFisherNorm_mvnOriginGeodesic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    (∫ t in (0 : ℝ)..1,
        mvnFisherNorm (mvnOriginGeodesic t x B).2
          (deriv (fun s ↦ (mvnOriginGeodesic s x B).1) t,
            deriv (fun s ↦ (mvnOriginGeodesic s x B).2) t)) =
      mvnOriginGeodesicDist x B := by
  have hfo := isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x
  have hg := isMVNGeodesic_mvnOriginGeodesic hB x
  have hspeed : ∀ t : ℝ,
      mvnFisherNorm (mvnOriginGeodesic t x B).2
        (deriv (fun s ↦ (mvnOriginGeodesic s x B).1) t,
          deriv (fun s ↦ (mvnOriginGeodesic s x B).2) t) =
        mvnOriginGeodesicDist x B := fun t ↦ by
    have hd1 : deriv (fun s ↦ (mvnOriginGeodesic s x B).1) t =
        (mvnOriginGeodesic t x B).2.toEuclideanLin x := (hfo.hasDerivAt_mean t).deriv
    have hd2 : deriv (fun s ↦ (mvnOriginGeodesic s x B).2) t =
        (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1) :=
      (hfo.hasDerivAt_cov t).deriv
    rw [hd1, hd2, hg.mvnFisherNorm_eq t, mvnOriginGeodesic_zero, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, mvnOuter_zero_right, sub_zero, one_mul,
      mvnOriginGeodesicDist_eq_mvnFisherNorm]
  simp_rw [hspeed]
  simp

/-- Concrete bivariate (`Fin 2`) witness with nonzero `x` and non-diagonal symmetric `B` verifying
the origin geodesic ODEs, positive-definite covariance, non-stationarity, and positive Fisher–Rao
arc-length distance. -/
theorem exists_bivariate_mvnGeodesic_witness :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℝ),
      x ≠ 0 ∧ B.IsSymm ∧ B 0 1 ≠ 0 ∧
      IsOriginFirstOrderGeodesic x B (fun t ↦ (mvnOriginGeodesic t x B).1)
        (fun t ↦ (mvnOriginGeodesic t x B).2) ∧
      (mvnOriginGeodesic 1 x B).2.PosDef ∧
      0 < mvnOriginGeodesicDist x B := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, -1]]
  have hx : x ≠ 0 := fun h ↦ by
    have h0 : x 0 = 0 := by simp [h]
    norm_num [x] at h0
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdist : 0 < mvnOriginGeodesicDist x B := by
    rw [mvnOriginGeodesicDist_eq_mvnFisherNorm]
    have hne : ((x, B) : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
      fun h ↦ hx (congrArg Prod.fst h)
    exact lt_of_le_of_ne (mvnFisherNorm_nonneg 1 (x, B))
      (Ne.symm ((mvnFisherNorm_eq_zero_iff Matrix.PosDef.one hB).not.mpr hne))
  exact ⟨x, B, hx, hB, by norm_num [B], isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x,
    posDef_mvnOriginGeodesic_snd hB 1 x, hdist⟩

end GeodesicDistance

end Papers.arxiv_2306_01278

end
