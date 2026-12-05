module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Geometry.Manifold.Immersion
public import Papers.arxiv_2305_15490.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Manifold Cotangent Lift Embeddings, Regularity, and Symplecticity

This module formalizes the nonlinear manifold cotangent lift (MCL) framework from Section 3.3 of
Sharma, Mu, Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`, `arXiv:2305.15490v2`)
under standard Lean axioms:

1. **Immersions and Moore–Penrose pseudoinverses of Jacobians**: full-column-rank immersions
   `IsImmersion` (bridged to canonical `Manifold.IsImmersion` via `isImmersion_iff_manifold`),
   invertibility of the Jacobian Gram matrix `(D f|_x)ᵀ (D f|_x)`, the closed-form
   left-inverse formula `(D f|_x)^† = ((D f|_x)ᵀ (D f|_x))⁻¹ (D f|_x)ᵀ` via canonical
   `Matrix.pinv`, and `C¹` regularity of `x ↦ (D f|_x)^†` when `f ∈ C²` proved directly from
   Cramer's adjugate-determinant formula for nonsingular matrix inversion.
2. **Manifold cotangent lift (MCL) embeddings**: the nonlinear momentum lift `mclMomentum` and
   phase-space embedding `mclMap`, left-inverse momentum recovery, global injectivity for injective
   immersions, `C¹` regularity (`contDiff_mclMap`), and exact symplecticity
   (`isSymplecticMap_mclMap`) proved via the block Jacobian decomposition, congruence of
   `canonicalJ`, product-rule differentiation of the transposed Jacobian identity, and Schwarz
   symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`).
3. **Linear cotangent lift specialization**: recovery of the linear symplectic lift `lslMap` with
   block-diagonal `cotangentLiftBasis Vq` from `mclMap` when `γq(q̃) = q_ref + V_q q̃` for any
   column-orthonormal matrix `V_q` (`mclMap_linPosMap_eq_lslMap`).

## Main declarations

- `Papers.«arxiv-2305.15490».IsImmersion`,
  `Papers.«arxiv-2305.15490».isImmersion_iff_manifold`,
  `Papers.«arxiv-2305.15490».isUnit_gram_jacobian_of_isImmersion`,
  `Papers.«arxiv-2305.15490».pinv_jacobian_eq_of_isImmersion`,
  `Papers.«arxiv-2305.15490».contDiff_matrix_inv_of_isUnit`,
  `Papers.«arxiv-2305.15490».contDiff_pinv_jacobian_of_contDiff_two`
- `Papers.«arxiv-2305.15490».mclMomentum`, `Papers.«arxiv-2305.15490».mclMap`,
  `Papers.«arxiv-2305.15490».mclMap_injective_of_injective`,
  `Papers.«arxiv-2305.15490».contDiff_mclMap`
- `Papers.«arxiv-2305.15490».IsSymplecticMap`, `Papers.«arxiv-2305.15490».skewPart`,
  `Papers.«arxiv-2305.15490».jacobianMatrix_mclMap`,
  `Papers.«arxiv-2305.15490».fromBlocks_transpose_mul_canonicalJ_mul_fromBlocks`,
  `Papers.«arxiv-2305.15490».isSymm_transpose_jacobian_mul_dq_mclMomentum`,
  `Papers.«arxiv-2305.15490».isSymplecticMap_mclMap`
- `Papers.«arxiv-2305.15490».linPosMap`, `Papers.«arxiv-2305.15490».isImmersion_linPosMap`,
  `Papers.«arxiv-2305.15490».contDiff_linPosMap`,
  `Papers.«arxiv-2305.15490».mclMap_linPosMap_eq_lslMap`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`), Section 3.3
  (`\label{sec:symp_quad_jacobian}`, lines 667–818):
  - Definition 2 (Immersion): `IsImmersion`, `isImmersion_def`, `isImmersion_iff_manifold`,
    `IsImmersion.contDiff_one`, `IsImmersion.rank_jacobian`, `IsImmersion.mulVec_injective`,
    `IsImmersion.le_dim`.
  - Lemma 1 (`\label{lem:mpinv}`, `\label{eq:mpinv}`):
    `isUnit_gram_jacobian_of_isImmersion`, `pinv_jacobian_eq_of_isImmersion`,
    `pinv_jacobian_mul_jacobian_of_isImmersion`,
    `transpose_jacobian_mul_transpose_pinv_of_isImmersion`,
    `contDiff_matrix_inv_of_isUnit`, `contDiff_pinv_jacobian_of_contDiff_two`,
    `contDiff_pinv_jacobian_apply_of_contDiff_two`,
    `differentiable_pinv_jacobian_of_contDiff_two`.
  - Definition 3 (`\label{eq:map_mnf_co_tan}`): `mclMomentum`, `mclMap`, `mclMap_pairQP`,
    `fstQ_mclMap`, `sndP_mclMap`, `transpose_jacobian_mclMomentum_sub_pRef`,
    `mclMap_injective_of_injective`.
  - Theorem 1: `contDiff_mclMomentum`, `contDiff_mclMap`, `differentiable_mclMap`.
  - Theorem 2 (`\label{eq:sympl_map}`, `\label{eq:proof_sympl_intermed_term}`,
    `\label{eq:proof_sympl_statepRed_term}`, `\label{eq:proof_sympl_sym_term}`):
    `IsSymplecticMap`, `skewPart`, `jacobianMatrix_mclMap`,
    `fromBlocks_transpose_mul_canonicalJ_mul_fromBlocks`,
    `isSymm_transpose_jacobian_mul_dq_mclMomentum`, `isSymplecticMap_mclMap`.
  - Proposition 3: `linPosMap`, `contDiff_linPosMap`, `isImmersion_linPosMap`,
    `mclMap_linPosMap_eq_lslMap`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

/-! ### 1. Smoothness calculus for Frobenius-normed matrix families and Jacobians -/

section MatrixCalculus

private def stdMat {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (i : κ) (j : ι) :
    Matrix κ ι ℝ :=
  Matrix.of fun i' j' ↦ if i' = i then (if j' = j then 1 else 0) else 0

private lemma matrix_eq_sum_stdMat {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (A : Matrix κ ι ℝ) :
    A = ∑ i : κ, ∑ j : ι, A i j • stdMat i j := by
  ext i₀ j₀
  simp [stdMat, Matrix.sum_apply]

private lemma matCLM_sum {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : Finset α) (F : α → Matrix κ ι ℝ) :
    matCLM (∑ a ∈ s, F a) = ∑ a ∈ s, matCLM (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matCLM_add, ih]

private noncomputable def matrixEntryCLM {κ ι : Type*} [Fintype κ] [Fintype ι]
    (i : κ) (j : ι) : Matrix κ ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun A ↦ by
      simp only [LinearMap.coe_mk, one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

/-- A matrix-valued map into Frobenius-normed `Matrix κ ι ℝ` is `C^r` if and only if each scalar
entry function is `C^r`. -/
theorem contDiff_matrix_iff {E κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Fintype ι] {r : ℕ∞ω} {M : E → Matrix κ ι ℝ} :
    ContDiff ℝ r M ↔ ∀ i j, ContDiff ℝ r (fun x ↦ M x i j) := by
  classical
  refine ⟨fun hM i j ↦ (matrixEntryCLM i j).contDiff.comp hM, fun h ↦ ?_⟩
  have hEq : M = fun x ↦ ∑ i : κ, ∑ j : ι, M x i j • stdMat i j := by
    funext x
    exact matrix_eq_sum_stdMat (M x)
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (h i j).smul contDiff_const

private lemma contDiff_euclidean_iff {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] {r : ℕ∞ω} {g : E → EuclideanSpace ℝ κ} :
    ContDiff ℝ r g ↔ ∀ i, ContDiff ℝ r (fun x ↦ (g x).ofLp i) := by
  classical
  refine ⟨fun hg i ↦ ?_, fun h ↦ ?_⟩
  · have hProj : (fun x ↦ (g x).ofLp i) =
        fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), g x⟫_ℝ := by
      funext x
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hProj]
    exact contDiff_const.inner ℝ hg
  · have hSum : g = fun x ↦ ∑ i : κ, (g x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      funext x
      ext i₀
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hSum]
    exact ContDiff.sum fun i _ ↦ (h i).smul contDiff_const

private lemma contDiff_matrix_transpose {E κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Fintype ι] {r : ℕ∞ω} {M : E → Matrix κ ι ℝ} (hM : ContDiff ℝ r M) :
    ContDiff ℝ r (fun x ↦ (M x)ᵀ) :=
  contDiff_matrix_iff.mpr fun i j ↦ (contDiff_matrix_iff.mp hM) j i

private lemma contDiff_matrix_mul {E κ μ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Fintype μ] [Fintype ι] {r : ℕ∞ω}
    {M₁ : E → Matrix κ μ ℝ} {M₂ : E → Matrix μ ι ℝ}
    (h₁ : ContDiff ℝ r M₁) (h₂ : ContDiff ℝ r M₂) :
    ContDiff ℝ r (fun x ↦ M₁ x * M₂ x) :=
  contDiff_matrix_iff.mpr fun i j ↦
    ContDiff.sum fun k _ ↦ ((contDiff_matrix_iff.mp h₁) i k).mul ((contDiff_matrix_iff.mp h₂) k j)

private lemma contDiff_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r : ℕ∞ω} {G : E → Matrix ι ι ℝ} (hG : ContDiff ℝ r G) :
    ContDiff ℝ r (fun x ↦ (G x).det) := by
  have hDet : (fun x ↦ (G x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, G x (σ i) i := by
    funext x
    exact Matrix.det_apply' (G x)
  rw [hDet]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_prod fun i _ ↦ (contDiff_matrix_iff.mp hG) (σ i) i)

private lemma contDiff_matrix_adjugate {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r : ℕ∞ω} {G : E → Matrix ι ι ℝ} (hG : ContDiff ℝ r G) :
    ContDiff ℝ r (fun x ↦ (G x).adjugate) := by
  refine contDiff_matrix_iff.mpr fun i j ↦ ?_
  have hAdj : (fun x ↦ (G x).adjugate i j) =
      fun x ↦ ((G x).updateRow j (Pi.single i 1)).det := by
    funext x
    exact Matrix.adjugate_apply (G x) i j
  rw [hAdj]
  refine contDiff_matrix_det (contDiff_matrix_iff.mpr fun i' j' ↦ ?_)
  by_cases hij : i' = j
  · subst hij
    simpa [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ r fun _ : E ↦ _)
  · simpa [Matrix.updateRow_ne hij] using (contDiff_matrix_iff.mp hG) i' j'

/-- Nonsingular matrix inversion `x ↦ (G x)⁻¹` preserves `C^r` regularity whenever `G` is `C^r`
and `G x` is invertible at every point `x`. -/
theorem contDiff_matrix_inv_of_isUnit {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r : ℕ∞ω} {G : E → Matrix ι ι ℝ}
    (hG : ContDiff ℝ r G) (hUnit : ∀ x, IsUnit (G x)) :
    ContDiff ℝ r (fun x ↦ (G x)⁻¹) := by
  have hDetNe : ∀ x, (G x).det ≠ 0 := fun x ↦
    ((G x).isUnit_iff_isUnit_det.mp (hUnit x)).ne_zero
  have hEq : (fun x ↦ (G x)⁻¹) = fun x ↦ ((G x).det)⁻¹ • (G x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hEq]
  exact ((contDiff_matrix_det hG).inv hDetNe).smul (contDiff_matrix_adjugate hG)

/-- Coordinate representation of `jacobianMatrix f x` via directional Fréchet derivatives along
the standard orthonormal basis. -/
theorem jacobianMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (i : κ) (j : ι) :
    jacobianMatrix f x i j = (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  cases nonempty_fintype κ
  rw [← matCLM_jacobianMatrix f x, matCLM_apply]
  simp [EuclideanSpace.single]

/-- If `f` is `C^{r + 1}`, then its Jacobian matrix `x ↦ jacobianMatrix f x` is `C^r`. -/
theorem contDiff_jacobianMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {r : ℕ∞ω} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hf : ContDiff ℝ (r + 1) f) :
    ContDiff ℝ r (jacobianMatrix f) := by
  classical
  have hf' : ContDiff ℝ r (fderiv ℝ f) := hf.fderiv_right le_rfl
  refine contDiff_matrix_iff.mpr fun i j ↦ ?_
  let evalJ : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) →L[ℝ] EuclideanSpace ℝ κ :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ κ) (EuclideanSpace.single j (1 : ℝ))
  have hEval : ContDiff ℝ r (evalJ ∘ fderiv ℝ f) := evalJ.contDiff.comp hf'
  have hCoord := (contDiff_euclidean_iff.mp hEval) i
  simpa only [Function.comp_apply, evalJ, ContinuousLinearMap.apply_apply,
    ← jacobianMatrix_apply] using hCoord

private lemma contDiff_matCLM_of_contDiff {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {r : ℕ∞ω} {M : E → Matrix κ ι ℝ}
    (hM : ContDiff ℝ r M) :
    ContDiff ℝ r (fun x ↦ matCLM (M x)) := by
  classical
  have hEq : (fun x ↦ matCLM (M x)) =
      fun x ↦ ∑ i : κ, ∑ j : ι, M x i j • matCLM (stdMat i j) := by
    funext x
    conv_lhs => rw [matrix_eq_sum_stdMat (M x)]
    simp only [matCLM_sum, matCLM_smul]
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((contDiff_matrix_iff.mp hM) i j).smul contDiff_const

private lemma contDiff_matCLM_apply {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {r : ℕ∞ω}
    {M : E → Matrix κ ι ℝ} {u : E → EuclideanSpace ℝ ι}
    (hM : ContDiff ℝ r M) (hu : ContDiff ℝ r u) :
    ContDiff ℝ r (fun x ↦ matCLM (M x) (u x)) := by
  change ContDiff ℝ r ((fun p : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) ×
    EuclideanSpace ℝ ι ↦ p.1 p.2) ∘ fun x ↦ (matCLM (M x), u x))
  exact isBoundedBilinearMap_apply.contDiff.comp ((contDiff_matCLM_of_contDiff hM).prodMk hu)

end MatrixCalculus

/-! ### 2. Immersions and Moore–Penrose pseudoinverses of Jacobians -/

section ImmersionAndPinv

/-- A `C¹` mapping `f : ℝ^k → ℝ^m` is an *immersion* if its `m × k` Jacobian matrix has full
column rank `k` at every point `x ∈ ℝ^k`. -/
def IsImmersion {k m : ℕ}
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x, (jacobianMatrix f x).rank = k

theorem isImmersion_def {k m : ℕ}
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsImmersion f ↔ ContDiff ℝ 1 f ∧ ∀ x, (jacobianMatrix f x).rank = k := Iff.rfl

@[simp, grind =]
theorem isImmersion_iff {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsImmersion f ↔ ContDiff ℝ 1 f ∧ ∀ x, (jacobianMatrix f x).rank = k := Iff.rfl

/-- An immersion `f` is `C¹` smooth. -/
theorem IsImmersion.contDiff_one {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f) :
    ContDiff ℝ 1 f := hf.1

/-- An immersion `f` is everywhere Fréchet differentiable over `ℝ`. -/
theorem IsImmersion.differentiable {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f) :
    Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- At every point `x`, the Jacobian matrix of an immersion `f : ℝ^k → ℝ^m` has rank `k`. -/
theorem IsImmersion.rank_jacobian {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    (jacobianMatrix f x).rank = k := hf.2 x

/-- At every point `x`, matrix-vector multiplication by the Jacobian of an immersion is
injective. -/
theorem IsImmersion.mulVec_injective {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    Function.Injective (jacobianMatrix f x).mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  exact hf.rank_jacobian x

/-- Existence of an immersion `f : ℝ^k → ℝ^m` forces `k ≤ m`. -/
theorem IsImmersion.le_dim {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f) :
    k ≤ m := by
  have hle := (jacobianMatrix f 0).rank_le_height
  rwa [hf.rank_jacobian 0] at hle

/-- Equivalence between the Euclidean Jacobian-rank immersion predicate `IsImmersion f` and
Mathlib's canonical `C¹` manifold immersion predicate
`Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 f`. -/
theorem isImmersion_iff_manifold {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsImmersion f ↔
      Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 f := by
  have hInjIff : ∀ x, Function.Injective (fderiv ℝ f x) ↔ (jacobianMatrix f x).rank = k := by
    intro x
    have hRankIff :
        (jacobianMatrix f x).rank = k ↔ Function.Injective (jacobianMatrix f x).mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
    rw [← matCLM_jacobianMatrix, hRankIff]
    constructor
    · intro hInj u v huv
      have hLp : matCLM (jacobianMatrix f x) (WithLp.toLp 2 u) =
          matCLM (jacobianMatrix f x) (WithLp.toLp 2 v) :=
        WithLp.ofLp_injective 2 huv
      exact congrArg (WithLp.ofLp (p := 2)) (hInj hLp)
    · intro hMul u v huv
      exact WithLp.ofLp_injective 2 (hMul (congrArg (WithLp.ofLp (p := 2)) huv))
  rw [isImmersion_iff, TauCeti.isImmersion_iff_forall_isImmersionAt]
  constructor
  · rintro ⟨hC1, hRank⟩ x
    exact (ContDiffOn.isImmersionAt_iff_injective_fderiv hC1.contDiffOn isOpen_univ
      (Set.mem_univ x) le_rfl).mpr ((hInjIff x).mpr (hRank x))
  · intro hAt
    have hC1 : ContDiff ℝ 1 f :=
      contMDiff_iff_contDiff.mp fun x ↦ (hAt x).contMDiffAt
    refine ⟨hC1, fun x ↦ (hInjIff x).mp ?_⟩
    exact (ContDiffOn.isImmersionAt_iff_injective_fderiv hC1.contDiffOn isOpen_univ
      (Set.mem_univ x) le_rfl).mp (hAt x)

/-- For an immersion `f`, the `k × k` Gram matrix `(D f|_x)ᵀ (D f|_x)` is invertible at every
point `x`. -/
theorem isUnit_gram_jacobian_of_isImmersion {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    IsUnit ((jacobianMatrix f x)ᵀ * jacobianMatrix f x) := by
  have hConj : (jacobianMatrix f x)ᴴ = (jacobianMatrix f x)ᵀ :=
    conjTranspose_eq_transpose_of_trivial (jacobianMatrix f x)
  rw [← hConj, Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card, Fintype.card_fin]
  exact hf.rank_jacobian x

/-- Closed-form Moore–Penrose pseudoinverse formula
`(D f|_x)^† = ((D f|_x)ᵀ (D f|_x))⁻¹ (D f|_x)ᵀ` for any immersion `f`. -/
theorem pinv_jacobian_eq_of_isImmersion {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    (jacobianMatrix f x).pinv =
      ((jacobianMatrix f x)ᵀ * jacobianMatrix f x)⁻¹ * (jacobianMatrix f x)ᵀ := by
  rw [Matrix.pinv_eq_of_mulVec_injective (hf.mulVec_injective x),
    conjTranspose_eq_transpose_of_trivial]

/-- Left-inverse property `(D f|_x)^† (D f|_x) = I_k` of the Moore–Penrose pseudoinverse of an
immersion's Jacobian. -/
theorem pinv_jacobian_mul_jacobian_of_isImmersion {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    (jacobianMatrix f x).pinv * jacobianMatrix f x = 1 := by
  have hDet : IsUnit ((jacobianMatrix f x)ᵀ * jacobianMatrix f x).det :=
    ((jacobianMatrix f x)ᵀ * jacobianMatrix f x).isUnit_iff_isUnit_det.mp
      (isUnit_gram_jacobian_of_isImmersion hf x)
  rw [pinv_jacobian_eq_of_isImmersion hf x, Matrix.mul_assoc, nonsing_inv_mul _ hDet]

/-- Transposed left-inverse property `(D f|_x)ᵀ ((D f|_x)^†)ᵀ = I_k` for any immersion `f`. -/
theorem transpose_jacobian_mul_transpose_pinv_of_isImmersion {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hf : IsImmersion f)
    (x : EuclideanSpace ℝ (Fin k)) :
    (jacobianMatrix f x)ᵀ * (jacobianMatrix f x).pinvᵀ = 1 := by
  rw [← Matrix.transpose_mul, pinv_jacobian_mul_jacobian_of_isImmersion hf x, transpose_one]

/-- If an immersion `f : ℝ^k → ℝ^m` is `C²`, then the Moore–Penrose pseudoinverse of its Jacobian
`x ↦ (D f|_x)^†` is `C¹` smooth. -/
theorem contDiff_pinv_jacobian_of_contDiff_two {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hC2 : ContDiff ℝ 2 f) (hf : IsImmersion f) :
    ContDiff ℝ 1 (fun x ↦ (jacobianMatrix f x).pinv) := by
  have hEq : (fun x ↦ (jacobianMatrix f x).pinv) =
      fun x ↦ ((jacobianMatrix f x)ᵀ * jacobianMatrix f x)⁻¹ * (jacobianMatrix f x)ᵀ :=
    funext (pinv_jacobian_eq_of_isImmersion hf)
  rw [hEq]
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := by
    have h11 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
    rwa [h11]
  have hJ : ContDiff ℝ 1 (jacobianMatrix f) := contDiff_jacobianMatrix h2
  have hJT : ContDiff ℝ 1 (fun x ↦ (jacobianMatrix f x)ᵀ) :=
    contDiff_matrix_transpose hJ
  have hGram : ContDiff ℝ 1 (fun x ↦ (jacobianMatrix f x)ᵀ * jacobianMatrix f x) :=
    contDiff_matrix_mul hJT hJ
  have hGramInv : ContDiff ℝ 1 (fun x ↦ ((jacobianMatrix f x)ᵀ * jacobianMatrix f x)⁻¹) :=
    contDiff_matrix_inv_of_isUnit hGram (isUnit_gram_jacobian_of_isImmersion hf)
  exact contDiff_matrix_mul hGramInv hJT

/-- Entrywise `C¹` regularity of the Moore–Penrose pseudoinverse `(D f|_x)^†` for any `C²`
immersion `f`. -/
theorem contDiff_pinv_jacobian_apply_of_contDiff_two {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hC2 : ContDiff ℝ 2 f) (hf : IsImmersion f) (i : Fin k) (j : Fin m) :
    ContDiff ℝ 1 (fun x ↦ (jacobianMatrix f x).pinv i j) :=
  (contDiff_matrix_iff.mp (contDiff_pinv_jacobian_of_contDiff_two hC2 hf)) i j

/-- `C¹` regularity of the transposed Moore–Penrose pseudoinverse `x ↦ ((D f|_x)^†)ᵀ` for any `C²`
immersion `f`. -/
theorem contDiff_transpose_pinv_jacobian_of_contDiff_two {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hC2 : ContDiff ℝ 2 f) (hf : IsImmersion f) :
    ContDiff ℝ 1 (fun x ↦ (jacobianMatrix f x).pinvᵀ) :=
  contDiff_matrix_transpose (contDiff_pinv_jacobian_of_contDiff_two hC2 hf)

/-- Fréchet differentiability of `x ↦ (D f|_x)^†` for any `C²` immersion `f`. -/
theorem differentiable_pinv_jacobian_of_contDiff_two {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hC2 : ContDiff ℝ 2 f) (hf : IsImmersion f) :
    Differentiable ℝ (fun x ↦ (jacobianMatrix f x).pinv) :=
  (contDiff_pinv_jacobian_of_contDiff_two hC2 hf).differentiable one_ne_zero

/-- Entrywise Fréchet differentiability of `x ↦ (D f|_x)^† i j` for any `C²` immersion `f`. -/
theorem differentiable_pinv_jacobian_apply_of_contDiff_two {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hC2 : ContDiff ℝ 2 f) (hf : IsImmersion f) (i : Fin k) (j : Fin m) :
    Differentiable ℝ (fun x ↦ (jacobianMatrix f x).pinv i j) :=
  (contDiff_pinv_jacobian_apply_of_contDiff_two hC2 hf i j).differentiable one_ne_zero

end ImmersionAndPinv

/-! ### 3. Manifold cotangent lift (MCL) embedding and continuous differentiability -/

section ManifoldCotangentLift

/-- Momentum component `Γ_p(q̃, p̃) := p_ref + ((D γ_q|_{q̃})^†)ᵀ p̃` of the manifold cotangent lift
embedding. -/
noncomputable def mclMomentum {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin n) :=
  pRef + matCLM (jacobianMatrix γq qRed).pinvᵀ pRed

theorem mclMomentum_def {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    mclMomentum γq pRef qRed pRed = pRef + matCLM (jacobianMatrix γq qRed).pinvᵀ pRed := rfl

/-- Manifold cotangent lift (MCL) phase-space embedding
`Γ_MCL(q̃, p̃) := (γ_q(q̃), p_ref + ((D γ_q|_{q̃})^†)ᵀ p̃)` mapping `ℝ^{2r}` into `ℝ^{2n}`. -/
noncomputable def mclMap {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  pairQP (γq (fstQ r yRed)) (mclMomentum γq pRef (fstQ r yRed) (sndP r yRed))

theorem mclMap_def {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    mclMap γq pRef yRed =
      pairQP (γq (fstQ r yRed)) (mclMomentum γq pRef (fstQ r yRed) (sndP r yRed)) := rfl

@[simp, grind =]
theorem mclMap_pairQP {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    mclMap γq pRef (pairQP qRed pRed) =
      pairQP (γq qRed) (mclMomentum γq pRef qRed pRed) := by
  simp [mclMap]

@[simp, grind =]
theorem fstQ_mclMap {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    fstQ n (mclMap γq pRef yRed) = γq (fstQ r yRed) := by
  simp [mclMap]

@[simp, grind =]
theorem sndP_mclMap {r n : ℕ}
    (γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (pRef : EuclideanSpace ℝ (Fin n))
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    sndP n (mclMap γq pRef yRed) = mclMomentum γq pRef (fstQ r yRed) (sndP r yRed) := by
  simp [mclMap]

/-- Left-recovery identity `(D γ_q|_{q̃})ᵀ (Γ_p(q̃, p̃) - p_ref) = p̃` for any immersion `γ_q`. -/
theorem transpose_jacobian_mclMomentum_sub_pRef {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)} (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n)) (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    matCLM (jacobianMatrix γq qRed)ᵀ (mclMomentum γq pRef qRed pRed - pRef) = pRed := by
  rw [mclMomentum_def, add_sub_cancel_left, ← matCLM_mul_apply,
    transpose_jacobian_mul_transpose_pinv_of_isImmersion hImm qRed, matCLM_one,
    ContinuousLinearMap.id_apply]

/-- When `γ_q` is an injective immersion, the induced manifold cotangent lift `mclMap γ_q p_ref` is
globally injective on `ℝ^{2r}`. -/
theorem mclMap_injective_of_injective {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hImm : IsImmersion γq) (hInj : Function.Injective γq)
    (pRef : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (mclMap γq pRef) := by
  intro y₁ y₂ hEq
  have hqImg : γq (fstQ r y₁) = γq (fstQ r y₂) := by
    simpa [fstQ_mclMap] using congrArg (fstQ n) hEq
  have hq : fstQ r y₁ = fstQ r y₂ := hInj hqImg
  have hpImg : mclMomentum γq pRef (fstQ r y₁) (sndP r y₁) =
      mclMomentum γq pRef (fstQ r y₂) (sndP r y₂) := by
    simpa [sndP_mclMap] using congrArg (sndP n) hEq
  rw [hq] at hpImg
  have hp : sndP r y₁ = sndP r y₂ := by
    calc
      sndP r y₁ =
          matCLM (jacobianMatrix γq (fstQ r y₂))ᵀ
            (mclMomentum γq pRef (fstQ r y₂) (sndP r y₁) - pRef) :=
        (transpose_jacobian_mclMomentum_sub_pRef hImm pRef (fstQ r y₂) (sndP r y₁)).symm
      _ = matCLM (jacobianMatrix γq (fstQ r y₂))ᵀ
            (mclMomentum γq pRef (fstQ r y₂) (sndP r y₂) - pRef) := by rw [hpImg]
      _ = sndP r y₂ :=
        transpose_jacobian_mclMomentum_sub_pRef hImm pRef (fstQ r y₂) (sndP r y₂)
  rw [← pairQP_fstQ_sndP y₁, ← pairQP_fstQ_sndP y₂, hq, hp]

/-- Joint `C¹` smoothness of the MCL momentum lift `ỹ ↦ Γ_p(fstQ ỹ, sndP ỹ)` when `γ_q` is a `C²`
immersion. -/
theorem contDiff_mclMomentum {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun yRed ↦ mclMomentum γq pRef (fstQ r yRed) (sndP r yRed)) := by
  have hPinvT : ContDiff ℝ 1
      (fun yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
        (jacobianMatrix γq (fstQ r yRed)).pinvᵀ) :=
    (contDiff_transpose_pinv_jacobian_of_contDiff_two hC2 hImm).comp (fstQ r).contDiff
  exact contDiff_const.add (contDiff_matCLM_apply hPinvT (sndP r).contDiff)

/-- Continuous differentiability (`C¹`) of the manifold cotangent lift embedding `mclMap γ_q p_ref`
for any `C²` immersion `γ_q`. -/
theorem contDiff_mclMap {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (mclMap γq pRef) := by
  have hPos : ContDiff ℝ 1 (fun yRed ↦ γq (fstQ r yRed)) :=
    hImm.contDiff_one.comp (fstQ r).contDiff
  have hMom : ContDiff ℝ 1 (fun yRed ↦ mclMomentum γq pRef (fstQ r yRed) (sndP r yRed)) :=
    contDiff_mclMomentum hC2 hImm pRef
  exact (pairQPCLM n).contDiff.comp (hPos.prodMk hMom)

/-- Fréchet differentiability of `mclMap γ_q p_ref` for any `C²` immersion `γ_q`. -/
theorem differentiable_mclMap {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (mclMap γq pRef) :=
  (contDiff_mclMap hC2 hImm pRef).differentiable one_ne_zero

end ManifoldCotangentLift

/-! ### 4. Symplecticity of the manifold cotangent lift embedding -/

section Symplecticity

/-- A phase-space mapping `Γ : ℝ^{2r} → ℝ^{2n}` is a *symplectic map* if its `2n × 2r` Jacobian
matrix satisfies the symplectic Stiefel identity `(D Γ|_{ỹ})ᵀ J_{2n} (D Γ|_{ỹ}) = J_{2r}` at
every reduced state `ỹ`. -/
def IsSymplecticMap {r n : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  ∀ yRed, IsSymplecticMatrix (jacobianMatrix Γ yRed)

theorem isSymplecticMap_def {r n : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsSymplecticMap Γ ↔ ∀ yRed, IsSymplecticMatrix (jacobianMatrix Γ yRed) := Iff.rfl

@[simp, grind =]
theorem isSymplecticMap_iff {r n : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    IsSymplecticMap Γ ↔ ∀ yRed, IsSymplecticMatrix (jacobianMatrix Γ yRed) := Iff.rfl

/-- At every reduced state `ỹ`, the Jacobian of a symplectic map is a symplectic matrix. -/
theorem IsSymplecticMap.isSymplecticMatrix {r n : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΓ : IsSymplecticMap Γ) (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    IsSymplecticMatrix (jacobianMatrix Γ yRed) :=
  hΓ yRed

/-- At every reduced state `ỹ`, the symplectic inverse of the Jacobian of a symplectic map is a
left inverse `(D Γ|_{ỹ})⁺ (D Γ|_{ỹ}) = I_{2r}`. -/
theorem IsSymplecticMap.symplecticInv_mul_self {r n : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΓ : IsSymplecticMap Γ) (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    symplecticInv (jacobianMatrix Γ yRed) * jacobianMatrix Γ yRed = 1 :=
  Papers.arxiv_2305_15490.symplecticInv_mul_self (hΓ yRed)

/-- Skew-symmetric part `skew(A) := ½ (A - Aᵀ)` of a square real matrix `A`. -/
noncomputable def skewPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

theorem skewPart_def {ι : Type*} (A : Matrix ι ι ℝ) :
    skewPart A = (1 / 2 : ℝ) • (A - Aᵀ) := rfl

@[simp]
theorem two_smul_skewPart {ι : Type*} (A : Matrix ι ι ℝ) :
    (2 : ℝ) • skewPart A = A - Aᵀ := by
  rw [skewPart_def, smul_smul]
  norm_num

/-- The skew-symmetric part of a symmetric matrix vanishes identically. -/
theorem skewPart_eq_zero_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    skewPart A = 0 := by
  rw [skewPart_def, hA.eq, sub_self, smul_zero]

/-- Block-triangular Jacobian matrix formula for `mclMap γ_q p_ref` at any reduced state `ỹ`. -/
theorem jacobianMatrix_mclMap {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n))
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    jacobianMatrix (mclMap γq pRef) yRed =
      Matrix.fromBlocks
        (jacobianMatrix γq (fstQ r yRed))
        0
        (jacobianMatrix (fun q ↦ mclMomentum γq pRef q (sndP r yRed)) (fstQ r yRed))
        (jacobianMatrix γq (fstQ r yRed)).pinvᵀ := by
  let q₀ := fstQ r yRed
  let p₀ := sndP r yRed
  let c : EuclideanSpace ℝ (Fin r) → (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun q ↦ matCLM (jacobianMatrix γq q).pinvᵀ
  have hcCont : ContDiff ℝ 1 c :=
    contDiff_matCLM_of_contDiff (contDiff_transpose_pinv_jacobian_of_contDiff_two hC2 hImm)
  have hcDiff : DifferentiableAt ℝ c q₀ := (hcCont.differentiable one_ne_zero) q₀
  have hc : HasFDerivAt c (fderiv ℝ c q₀) q₀ := hcDiff.hasFDerivAt
  have hMomQ : HasFDerivAt (fun q ↦ mclMomentum γq pRef q p₀) ((fderiv ℝ c q₀).flip p₀) q₀ := by
    have h0 := (hc.clm_apply (hasFDerivAt_const p₀ q₀)).const_add pRef
    simpa [mclMomentum_def, c] using h0
  have hC_eq : matCLM (jacobianMatrix (fun q ↦ mclMomentum γq pRef q p₀) q₀) =
      (fderiv ℝ c q₀).flip p₀ := by
    rw [matCLM_jacobianMatrix, hMomQ.fderiv]
  have hPosY : HasFDerivAt (fun y ↦ γq (fstQ r y))
      ((matCLM (jacobianMatrix γq q₀)).comp (fstQ r)) yRed := by
    rw [matCLM_jacobianMatrix]
    exact (hImm.differentiable q₀).hasFDerivAt.comp yRed (fstQ r).hasFDerivAt
  have hMomY : HasFDerivAt (fun y ↦ mclMomentum γq pRef (fstQ r y) (sndP r y))
      ((c q₀).comp (sndP r) + ((fderiv ℝ c q₀).comp (fstQ r)).flip p₀) yRed := by
    exact ((hc.comp yRed (fstQ r).hasFDerivAt).clm_apply (sndP r).hasFDerivAt).const_add pRef
  have hPair : HasFDerivAt (mclMap γq pRef)
      ((pairQPCLM n).comp
        (((matCLM (jacobianMatrix γq q₀)).comp (fstQ r)).prod
          ((c q₀).comp (sndP r) + ((fderiv ℝ c q₀).comp (fstQ r)).flip p₀))) yRed :=
    (pairQPCLM n).hasFDerivAt.comp yRed (hPosY.prodMk hMomY)
  apply jacobianMatrix_eq_of_hasFDerivAt
  refine hPair.congr_fderiv ?_
  ext dy k
  have hdy : dy = pairQP (fstQ r dy) (sndP r dy) := (pairQP_fstQ_sndP dy).symm
  have hFlip : (((fderiv ℝ c q₀).comp (fstQ r)).flip p₀) dy =
      matCLM (jacobianMatrix (fun q ↦ mclMomentum γq pRef q p₀) q₀) (fstQ r dy) := by
    rw [hC_eq]
    rfl
  conv_rhs => rw [hdy, matCLM_fromBlocks_pairQP]
  have hPairApply : ∀ qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      pairQPCLM n qp = pairQP qp.1 qp.2 := fun _ ↦ rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply, hPairApply,
    hFlip, matCLM_zero, zero_apply, add_zero, c, q₀, p₀]
  rw [add_comm (matCLM (jacobianMatrix γq (fstQ r yRed)).pinvᵀ (sndP r dy))]

/-- Block congruence of the canonical Poisson matrix `canonicalJ n` by a block lower-triangular
`2n × 2r` matrix `[[A, 0], [C, B]]`. -/
theorem fromBlocks_transpose_mul_canonicalJ_mul_fromBlocks {r n : ℕ}
    (A C B : Matrix (Fin n) (Fin r) ℝ) :
    (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin r) ℝ) C B)ᵀ * canonicalJ n *
        Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin r) ℝ) C B =
      Matrix.fromBlocks ((2 : ℝ) • skewPart (Aᵀ * C)) (Aᵀ * B) (-(Bᵀ * A)) 0 := by
  rw [canonicalJ_def, two_smul_skewPart]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]

/-- Symmetry of `(D γ_q|_{q̃})ᵀ (D_{q̃} Γ_p|_{(q̃, p̃)})` established by differentiating the
identity `(D γ_q|_{q̃})ᵀ (Γ_p(q̃, p̃) - p_ref) = p̃` and invoking Schwarz symmetry of `D² γ_q`. -/
theorem isSymm_transpose_jacobian_mul_dq_mclMomentum {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n))
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    ((jacobianMatrix γq qRed)ᵀ *
      jacobianMatrix (fun q ↦ mclMomentum γq pRef q pRed) qRed).IsSymm := by
  let A := jacobianMatrix γq qRed
  let C := jacobianMatrix (fun q ↦ mclMomentum γq pRef q pRed) qRed
  let ψ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ mclMomentum γq pRef q pRed - pRef
  have hMomDiff : DifferentiableAt ℝ (fun q ↦ mclMomentum γq pRef q pRed) qRed := by
    have hc : ContDiff ℝ 1 (fun q ↦ mclMomentum γq pRef q pRed) :=
      contDiff_const.add
        (contDiff_matCLM_apply (contDiff_transpose_pinv_jacobian_of_contDiff_two hC2 hImm)
          contDiff_const)
    exact (hc.differentiable one_ne_zero) qRed
  have hψ : HasFDerivAt ψ (matCLM C) qRed := by
    have h0 := hMomDiff.hasFDerivAt.sub_const pRef
    rwa [← matCLM_jacobianMatrix] at h0
  have hf'Diff : DifferentiableAt ℝ (fderiv ℝ γq) qRed :=
    ((hC2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) qRed
  have hSymmSnd : IsSymmSndFDerivAt ℝ γq qRed :=
    (hC2.contDiffAt (x := qRed)).isSymmSndFDerivAt (by simp)
  have hBilin : ∀ v w : EuclideanSpace ℝ (Fin r),
      ⟪v, matCLM (Aᵀ * C) w⟫_ℝ = -⟪fderiv ℝ (fderiv ℝ γq) qRed w v, ψ qRed⟫_ℝ := by
    intro v w
    have hFv : HasFDerivAt (fun q ↦ fderiv ℝ γq q v)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).comp
          (fderiv ℝ (fderiv ℝ γq) qRed)) qRed :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt.comp qRed
        hf'Diff.hasFDerivAt
    have hProd := hFv.inner ℝ hψ
    have hConstEq : (fun q ↦ ⟪fderiv ℝ γq q v, ψ q⟫_ℝ) = fun _ ↦ ⟪v, pRed⟫_ℝ := by
      funext q
      rw [← matCLM_jacobianMatrix, inner_matCLM_left,
        transpose_jacobian_mclMomentum_sub_pRef hImm pRef q pRed]
    have hZero :
        HasFDerivAt (fun q ↦ ⟪fderiv ℝ γq q v, ψ q⟫_ℝ)
          (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) qRed := by
      rw [hConstEq]
      exact hasFDerivAt_const ⟪v, pRed⟫_ℝ qRed
    have hEqDeriv := hProd.unique hZero
    have hEval := congrArg (fun L : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ ↦ L w) hEqDeriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.apply_apply, zero_apply] at hEval
    have hAC : ⟪fderiv ℝ γq qRed v, matCLM C w⟫_ℝ = ⟪v, matCLM (Aᵀ * C) w⟫_ℝ := by
      rw [← matCLM_jacobianMatrix, inner_matCLM_left, ← matCLM_mul_apply]
    linarith
  have hInnerSymm : ∀ v w : EuclideanSpace ℝ (Fin r),
      ⟪v, matCLM (Aᵀ * C) w⟫_ℝ = ⟪v, matCLM (Aᵀ * C)ᵀ w⟫_ℝ := by
    intro v w
    calc
      ⟪v, matCLM (Aᵀ * C) w⟫_ℝ
        = -⟪fderiv ℝ (fderiv ℝ γq) qRed w v, ψ qRed⟫_ℝ := hBilin v w
      _ = -⟪fderiv ℝ (fderiv ℝ γq) qRed v w, ψ qRed⟫_ℝ := by rw [hSymmSnd.eq w v]
      _ = ⟪w, matCLM (Aᵀ * C) v⟫_ℝ := (hBilin w v).symm
      _ = ⟪matCLM (Aᵀ * C) v, w⟫_ℝ := real_inner_comm _ _
      _ = ⟪v, matCLM (Aᵀ * C)ᵀ w⟫_ℝ := inner_matCLM_left (Aᵀ * C) v w
  have hCLMEq : matCLM (Aᵀ * C)ᵀ = matCLM (Aᵀ * C) := by
    ext w i
    have hw : matCLM (Aᵀ * C)ᵀ w = matCLM (Aᵀ * C) w :=
      ext_inner_left ℝ fun v ↦ (hInnerSymm v w).symm
    exact congrArg (fun u : EuclideanSpace ℝ (Fin r) ↦ u.ofLp i) hw
  apply Matrix.toEuclideanLin.injective
  ext w i
  exact congrArg (fun L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) ↦ (L w).ofLp i)
    hCLMEq

/-- Every `C²` immersion `γ_q : ℝ^r → ℝ^n` induces a symplectic manifold cotangent lift embedding
`mclMap γ_q p_ref : ℝ^{2r} → ℝ^{2n}`. -/
theorem isSymplecticMap_mclMap {r n : ℕ}
    {γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiff ℝ 2 γq) (hImm : IsImmersion γq)
    (pRef : EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMap (mclMap γq pRef) := by
  intro yRed
  rw [isSymplecticMatrix_iff, jacobianMatrix_mclMap hC2 hImm pRef yRed,
    fromBlocks_transpose_mul_canonicalJ_mul_fromBlocks]
  have hSkewZero : skewPart
      ((jacobianMatrix γq (fstQ r yRed))ᵀ *
        jacobianMatrix (fun q ↦ mclMomentum γq pRef q (sndP r yRed)) (fstQ r yRed)) = 0 :=
    skewPart_eq_zero_of_isSymm
      (isSymm_transpose_jacobian_mul_dq_mclMomentum hC2 hImm pRef (fstQ r yRed) (sndP r yRed))
  have hTopRight :
      (jacobianMatrix γq (fstQ r yRed))ᵀ * (jacobianMatrix γq (fstQ r yRed)).pinvᵀ = 1 :=
    transpose_jacobian_mul_transpose_pinv_of_isImmersion hImm (fstQ r yRed)
  have hBotLeft :
      (jacobianMatrix γq (fstQ r yRed)).pinvᵀᵀ * jacobianMatrix γq (fstQ r yRed) = 1 := by
    rw [transpose_transpose]
    exact pinv_jacobian_mul_jacobian_of_isImmersion hImm (fstQ r yRed)
  rw [hSkewZero, smul_zero, hTopRight, hBotLeft, ← canonicalJ_def]

end Symplecticity

/-! ### 5. Linear cotangent lift as a special case of the manifold cotangent lift -/

section LinearCotangentLiftSpecialCase

/-- Affine position map `γ_q(q̃) := q_ref + V_q q̃` for the linear cotangent lift. -/
noncomputable def linPosMap {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin n) :=
  qRef + matCLM Vq qRed

theorem linPosMap_def {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    linPosMap qRef Vq qRed = qRef + matCLM Vq qRed := rfl

@[simp]
theorem jacobianMatrix_linPosMap {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    jacobianMatrix (linPosMap qRef Vq) qRed = Vq := by
  unfold linPosMap
  rw [jacobianMatrix_const_add, jacobianMatrix_matCLM]

/-- Smoothness (`ContDiff ℝ ⊤`) of the affine position map `linPosMap q_ref V_q`. -/
theorem contDiff_top_linPosMap {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    ContDiff ℝ ⊤ (linPosMap qRef Vq) :=
  contDiff_const.add (matCLM Vq).contDiff

/-- `C²` smoothness of the affine position map `linPosMap q_ref V_q`. -/
theorem contDiff_linPosMap {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    ContDiff ℝ 2 (linPosMap qRef Vq) :=
  (contDiff_top_linPosMap qRef Vq).of_le (by simp)

/-- When `V_q` has orthonormal columns (`V_qᵀ V_q = I_r`), the affine position map
`linPosMap q_ref V_q` is an immersion. -/
theorem isImmersion_linPosMap {r n : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    (hVq : Vqᵀ * Vq = 1) :
    IsImmersion (linPosMap qRef Vq) := by
  refine ⟨(contDiff_top_linPosMap qRef Vq).of_le (by simp), fun x ↦ ?_⟩
  rw [jacobianMatrix_linPosMap]
  have hUnit : IsUnit (Vqᴴ * Vq) := by
    rw [conjTranspose_eq_transpose_of_trivial, hVq]
    exact isUnit_one
  have hRank := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card Vq).mp hUnit
  simpa using hRank

/-- For a matrix `V_q` with orthonormal columns (`V_qᵀ V_q = I_r`), its Moore–Penrose
pseudoinverse equals its transpose `V_q^† = V_qᵀ`. -/
theorem pinv_eq_transpose_of_transpose_mul_self_eq_one {r n : ℕ}
    {Vq : Matrix (Fin n) (Fin r) ℝ} (hVq : Vqᵀ * Vq = 1) :
    Vq.pinv = Vqᵀ := by
  have hUnit : IsUnit (Vqᴴ * Vq) := by
    rw [conjTranspose_eq_transpose_of_trivial, hVq]
    exact isUnit_one
  have hInj : Function.Injective Vq.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Vq).mp hUnit
  rw [Matrix.pinv_eq_of_mulVec_injective hInj, conjTranspose_eq_transpose_of_trivial, hVq,
    inv_one, Matrix.one_mul]

/-- Momentum component specialization `Γ_p(q̃, p̃) = p_ref + V_q p̃` for `linPosMap q_ref V_q`
when `V_qᵀ V_q = I_r`. -/
theorem mclMomentum_linPosMap {r n : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    mclMomentum (linPosMap qRef Vq) pRef qRed pRed = pRef + matCLM Vq pRed := by
  rw [mclMomentum_def, jacobianMatrix_linPosMap,
    pinv_eq_transpose_of_transpose_mul_self_eq_one hVq, transpose_transpose]

/-- For any `V_q ∈ ℝ^{n × r}` with orthonormal columns (`V_qᵀ V_q = I_r`), the manifold cotangent
lift of the affine position map `γ_q(q̃) = q_ref + V_q q̃` coincides identically with the linear
symplectic lift `lslMap (pairQP q_ref p_ref) (cotangentLiftBasis V_q)`. -/
theorem mclMap_linPosMap_eq_lslMap {r n : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    (hVq : Vqᵀ * Vq = 1) :
    mclMap (linPosMap qRef Vq) pRef =
      lslMap (pairQP qRef pRef) (cotangentLiftBasis Vq) := by
  funext yRed
  have hy : yRed = pairQP (fstQ r yRed) (sndP r yRed) := (pairQP_fstQ_sndP yRed).symm
  rw [hy, mclMap_pairQP, linPosMap_def, mclMomentum_linPosMap qRef pRef hVq]
  change pairQP (qRef + matCLM Vq (fstQ r yRed)) (pRef + matCLM Vq (sndP r yRed)) =
    pairQP qRef pRef + matCLM (cotangentLiftBasis Vq) (pairQP (fstQ r yRed) (sndP r yRed))
  rw [cotangentLiftBasis_def, matCLM_fromBlocks_pairQP]
  simp [pairQP_add]

end LinearCotangentLiftSpecialCase

end Papers.arxiv_2305_15490
