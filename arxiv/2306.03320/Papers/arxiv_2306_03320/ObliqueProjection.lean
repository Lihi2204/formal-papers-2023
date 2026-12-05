module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2306_03320.Reducibility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Oblique Projections, Pseudoinverses, and the Homological Splitting

Formalization of the tangential and normal ansatz (`\eqref{Ansatz}`), Lemma `\ref{ansatzlemma}`
(`\eqref{newequation}`), the oblique projection decomposition (`\eqref{tworeducedequations}`,
`\eqref{tworeducedequations1}`, `\eqref{tworeducedequations2}`), and Proposition
`\ref{projectionprop}` from Section 4 (`solutionsection`) of `arXiv:2306.03320v1`, verified under
standard Lean axioms.

## Main declarations

* `clmToMatrix`, `matrixToCLM`: canonical continuous linear equivalence between
  `Vec p →L[ℝ] Vec q` and `Matrix (Fin q) (Fin p) ℝ`, with smoothness on `Torus2Pi m` and
  smoothness of pointwise matrix inversion (`contDiff_matrix_inv`, `isSmoothOnTorus_matrix_inv`).
* `clmPinv`: Moore–Penrose pseudoinverse for `Vec p →L[ℝ] Vec q`, with explicit formula
  $(A^T A)^{-1} A^T$, left-inverse identity, and smoothness on `Torus2Pi m` for injective
  families.
* `perpProj`, `obliqueProj`, `projectionprop`, `torusObliqueProj`: orthogonal complement
  projection $\pi(B)^\perp = 1 - B (B^T B)^{-1} B^T$, oblique projection
  $\pi = A (A^T \pi(B)^\perp A)^{-1} A^T \pi(B)^\perp$, existence, uniqueness, idempotence,
  image and kernel characterization, and torus smoothness.
* `tangentialHomologicalRHS`, `normalHomologicalRHS`, `ansatzlemma`,
  `ansatz_eq_iff_homological`, `linearizedConjugacyOp_eq_iff_homological`: reduction of the
  linearized conjugacy equation $\mathfrak{c}(e_j, {\bf f}_j) = {\bf G}_j$ under the splitting
  ansatz $e_j = e_0' {\bf g}_j + N {\bf h}_j$ to the tangential and normal homological equations.

## Source correspondence

* Proposition `\ref{projectionprop}`: `perpProj`, `obliqueProj`, `projectionprop`,
  `torusObliqueProj`, `isSmoothOnTorus_torusObliqueProj`.
* Equation `\eqref{Ansatz}`, Lemma `\ref{ansatzlemma}` (`\eqref{newequation}`), and equations
  `\eqref{tworeducedequations}`, `\eqref{tworeducedequations1}`, `\eqref{tworeducedequations2}`:
  `clmPinv`, `tangentialHomologicalRHS`, `normalHomologicalRHS`, `ansatzlemma`,
  `ansatz_eq_iff_homological`, `linearizedConjugacyOp_eq_iff_homological`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2306_03320

/-! ### 1. Canonical CLM ↔ Matrix bridge and smoothness of matrix operations -/

/-- The matrix representation of a continuous linear map `A : Vec p →L[ℝ] Vec q` in the
standard basis. -/
@[expose]
noncomputable def clmToMatrix {p q : ℕ} (A : Vec p →L[ℝ] Vec q) :
    Matrix (Fin q) (Fin p) ℝ :=
  LinearMap.toMatrix' A.toLinearMap

theorem clmToMatrix_def {p q : ℕ} (A : Vec p →L[ℝ] Vec q) :
    clmToMatrix A = LinearMap.toMatrix' A.toLinearMap := rfl

/-- The continuous linear map `Vec p →L[ℝ] Vec q` induced by a matrix
`M : Matrix (Fin q) (Fin p) ℝ`. -/
@[expose]
noncomputable def matrixToCLM {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    Vec p →L[ℝ] Vec q :=
  (Matrix.toLin' M).toContinuousLinearMap

theorem matrixToCLM_def {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    matrixToCLM M = (Matrix.toLin' M).toContinuousLinearMap := rfl

@[simp, grind =]
theorem clmToMatrix_matrixToCLM {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    clmToMatrix (matrixToCLM M) = M := by
  rw [clmToMatrix_def, matrixToCLM_def]
  exact LinearMap.toMatrix'_toLin' M

@[simp, grind =]
theorem matrixToCLM_clmToMatrix {p q : ℕ} (A : Vec p →L[ℝ] Vec q) :
    matrixToCLM (clmToMatrix A) = A := by
  ext x i
  simp [matrixToCLM_def, clmToMatrix_def]

@[simp, grind =]
theorem matrixToCLM_mulVec {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (x : Vec p) :
    matrixToCLM M x = M *ᵥ x := by
  simp [matrixToCLM_def]

theorem clmToMatrix_mulVec {p q : ℕ} (A : Vec p →L[ℝ] Vec q) (x : Vec p) :
    (clmToMatrix A) *ᵥ x = A x := by
  rw [← matrixToCLM_mulVec, matrixToCLM_clmToMatrix]

theorem clmToMatrix_comp {p q r : ℕ} (A : Vec q →L[ℝ] Vec r) (B : Vec p →L[ℝ] Vec q) :
    clmToMatrix (A.comp B) = clmToMatrix A * clmToMatrix B :=
  LinearMap.toMatrix'_comp A.toLinearMap B.toLinearMap

theorem matrixToCLM_mul {p q r : ℕ} (M : Matrix (Fin r) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin p) ℝ) :
    matrixToCLM (M * N) = (matrixToCLM M).comp (matrixToCLM N) := by
  ext x i
  rw [ContinuousLinearMap.comp_apply, matrixToCLM_mulVec, matrixToCLM_mulVec,
    matrixToCLM_mulVec, Matrix.mulVec_mulVec]

@[simp]
theorem clmToMatrix_id {p : ℕ} :
    clmToMatrix (ContinuousLinearMap.id ℝ (Vec p)) = 1 :=
  LinearMap.toMatrix'_id

@[simp]
theorem matrixToCLM_one {p : ℕ} :
    matrixToCLM (1 : Matrix (Fin p) (Fin p) ℝ) = ContinuousLinearMap.id ℝ (Vec p) := by
  ext x i
  rw [matrixToCLM_mulVec, Matrix.one_mulVec, ContinuousLinearMap.id_apply]

@[simp]
theorem clmToMatrix_zero {p q : ℕ} :
    clmToMatrix (0 : Vec p →L[ℝ] Vec q) = 0 := by
  ext i j; simp [clmToMatrix_def, LinearMap.toMatrix'_apply]

@[simp]
theorem matrixToCLM_zero {p q : ℕ} :
    matrixToCLM (0 : Matrix (Fin q) (Fin p) ℝ) = 0 := by
  ext x i
  rw [matrixToCLM_mulVec, Matrix.zero_mulVec, zero_apply]

theorem clmToMatrix_add {p q : ℕ} (A B : Vec p →L[ℝ] Vec q) :
    clmToMatrix (A + B) = clmToMatrix A + clmToMatrix B :=
  map_add LinearMap.toMatrix' A.toLinearMap B.toLinearMap

theorem clmToMatrix_sub {p q : ℕ} (A B : Vec p →L[ℝ] Vec q) :
    clmToMatrix (A - B) = clmToMatrix A - clmToMatrix B :=
  map_sub LinearMap.toMatrix' A.toLinearMap B.toLinearMap

theorem clmToMatrix_smul {p q : ℕ} (c : ℝ) (A : Vec p →L[ℝ] Vec q) :
    clmToMatrix (c • A) = c • clmToMatrix A :=
  map_smul LinearMap.toMatrix' c A.toLinearMap

theorem clmToMatrix_injective {p q : ℕ} :
    Function.Injective (clmToMatrix (p := p) (q := q)) := fun A B h ↦ by
  rw [← matrixToCLM_clmToMatrix A, ← matrixToCLM_clmToMatrix B, h]

theorem matrixToCLM_injective {p q : ℕ} :
    Function.Injective (matrixToCLM (p := p) (q := q)) := fun M N h ↦ by
  rw [← clmToMatrix_matrixToCLM M, ← clmToMatrix_matrixToCLM N, h]

/-- `clmToMatrix` bundled as a continuous `ℝ`-linear map. -/
noncomputable def clmToMatrixCLM (p q : ℕ) :
    (Vec p →L[ℝ] Vec q) →L[ℝ] Matrix (Fin q) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := clmToMatrix, map_add' := clmToMatrix_add, map_smul' := clmToMatrix_smul }

/-- `matrixToCLM` bundled as a continuous `ℝ`-linear map. -/
noncomputable def matrixToCLMCLM (p q : ℕ) :
    Matrix (Fin q) (Fin p) ℝ →L[ℝ] (Vec p →L[ℝ] Vec q) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixToCLM
      map_add' := fun M N ↦ by
        ext x i; simp [matrixToCLM_mulVec, Matrix.add_mulVec]
      map_smul' := fun c M ↦ by
        ext x i; simp [matrixToCLM_mulVec, Matrix.smul_mulVec] }

/-- Converting a smooth family of continuous linear maps to matrices preserves `ContDiff`. -/
theorem contDiff_clmToMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {n : WithTop ℕ∞} {f : E → (Vec p →L[ℝ] Vec q)} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ clmToMatrix (f x)) :=
  ((clmToMatrixCLM p q).contDiff.of_le le_top).comp hf

/-- Converting a smooth family of matrices to continuous linear maps preserves `ContDiff`. -/
theorem contDiff_matrixToCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin q) (Fin p) ℝ} (hM : ContDiff ℝ n M) :
    ContDiff ℝ n (fun x ↦ matrixToCLM (M x)) :=
  ((matrixToCLMCLM p q).contDiff.of_le le_top).comp hM

/-- If `A : Torus2Pi m → (Vec p →L[ℝ] Vec q)` is smooth on the torus, then
`φ ↦ clmToMatrix (A φ)` is smooth on the torus. -/
theorem isSmoothOnTorus_clmToMatrix {m p q : ℕ} {A : Torus2Pi m → (Vec p →L[ℝ] Vec q)}
    (hA : IsSmoothOnTorus A) :
    IsSmoothOnTorus (fun φ ↦ clmToMatrix (A φ)) :=
  contDiff_clmToMatrix hA

/-- If `M : Torus2Pi m → Matrix (Fin q) (Fin p) ℝ` is smooth on the torus, then
`φ ↦ matrixToCLM (M φ)` is smooth on the torus. -/
theorem isSmoothOnTorus_matrixToCLM {m p q : ℕ} {M : Torus2Pi m → Matrix (Fin q) (Fin p) ℝ}
    (hM : IsSmoothOnTorus M) :
    IsSmoothOnTorus (fun φ ↦ matrixToCLM (M φ)) :=
  contDiff_matrixToCLM hM

/-- Smoothness on `Torus2Pi m` is preserved by pointwise application of a smooth family of
continuous linear maps. -/
theorem IsSmoothOnTorus.clm_apply {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Torus2Pi m → (E →L[ℝ] F)}
    {u : Torus2Pi m → E} (hL : IsSmoothOnTorus L) (hu : IsSmoothOnTorus u) :
    IsSmoothOnTorus (fun φ ↦ L φ (u φ)) :=
  ContDiff.clm_apply hL hu

private theorem contDiff_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin q) (Fin p) ℝ}
    (hM : ContDiff ℝ n M) (i : Fin q) (j : Fin p) :
    ContDiff ℝ n (fun x ↦ M x i j) :=
  contDiff_pi.1 (contDiff_pi.1 hM i) j

/-- Matrix transposition preserves `ContDiff`. -/
theorem contDiff_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin q) (Fin p) ℝ} (hM : ContDiff ℝ n M) :
    ContDiff ℝ n (fun x ↦ (M x)ᵀ) :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_matrix_entry hM j i

/-- Matrix multiplication preserves `ContDiff`. -/
theorem contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : ℕ} {n : WithTop ℕ∞} {A : E → Matrix (Fin r) (Fin q) ℝ}
    {B : E → Matrix (Fin q) (Fin p) ℝ} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x ↦ A x * B x) := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦
    (contDiff_matrix_entry hA i k).mul (contDiff_matrix_entry hB k j)

/-- The determinant of a `ContDiff` family of square matrices is `ContDiff`. -/
theorem contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin p) (Fin p) ℝ} (hM : ContDiff ℝ n M) :
    ContDiff ℝ n (fun x ↦ (M x).det) := by
  have hdet : (fun x ↦ (M x).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin p, M x (σ i) i :=
    funext fun x ↦ by simp [Matrix.det_apply']
  rw [hdet]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦
    contDiff_matrix_entry hM (σ i) i)

/-- The adjugate of a `ContDiff` family of square matrices is `ContDiff`. -/
theorem contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin p) (Fin p) ℝ} (hM : ContDiff ℝ n M) :
    ContDiff ℝ n (fun x ↦ (M x).adjugate) := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  rw [show (fun x ↦ (M x).adjugate i j) = fun x ↦ ((M x).updateRow j (Pi.single i 1)).det from
    funext fun x ↦ Matrix.adjugate_apply (M x) i j]
  refine contDiff_matrix_det (contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ ?_)
  by_cases ha : a = j
  · subst ha
    simpa only [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ n (fun _ : E ↦ _))
  · simpa only [Matrix.updateRow_ne ha] using contDiff_matrix_entry hM a b

/-- The pointwise inverse of a `ContDiff` family of invertible square matrices is `ContDiff`. -/
theorem contDiff_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin p) (Fin p) ℝ}
    (hM : ContDiff ℝ n M) (hu : ∀ x, IsUnit (M x)) :
    ContDiff ℝ n (fun x ↦ (M x)⁻¹) := by
  have hinv : (fun x ↦ (M x)⁻¹) = fun x ↦ ((M x).det)⁻¹ • (M x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  have hdet_ne : ∀ x, (M x).det ≠ 0 := fun x ↦
    ((Matrix.isUnit_iff_isUnit_det (M x)).1 (hu x)).ne_zero
  exact ((contDiff_matrix_det hM).inv hdet_ne).smul (contDiff_matrix_adjugate hM)

/-- The pointwise inverse of a smooth family of invertible square matrices on `Torus2Pi m` is
smooth on `Torus2Pi m`. -/
theorem isSmoothOnTorus_matrix_inv {m p : ℕ} {M : Torus2Pi m → Matrix (Fin p) (Fin p) ℝ}
    (hM : IsSmoothOnTorus M) (hu : ∀ φ, IsUnit (M φ)) :
    IsSmoothOnTorus (fun φ ↦ (M φ)⁻¹) :=
  contDiff_matrix_inv hM fun x ↦ hu (torusCoe x)

/-! ### 2. Moore–Penrose pseudoinverse for injective continuous linear maps -/

/-- The Moore–Penrose pseudoinverse of `A : Vec p →L[ℝ] Vec q`, induced by `Matrix.pinv`. -/
@[expose]
noncomputable def clmPinv {p q : ℕ} (A : Vec p →L[ℝ] Vec q) : Vec q →L[ℝ] Vec p :=
  matrixToCLM (clmToMatrix A).pinv

theorem clmPinv_def {p q : ℕ} (A : Vec p →L[ℝ] Vec q) :
    clmPinv A = matrixToCLM (clmToMatrix A).pinv := rfl

private theorem mulVec_injective_clmToMatrix {p q : ℕ} {A : Vec p →L[ℝ] Vec q}
    (hA : Function.Injective A) : Function.Injective (clmToMatrix A).mulVec := by
  intro x y hxy
  apply hA
  rw [← clmToMatrix_mulVec, ← clmToMatrix_mulVec, hxy]

/-- If `A : Vec p →L[ℝ] Vec q` is injective, then its Gram matrix `(clmToMatrix A)ᵀ * clmToMatrix A`
is invertible. -/
theorem isUnit_transpose_mul_self_of_injective {p q : ℕ} {A : Vec p →L[ℝ] Vec q}
    (hA : Function.Injective A) :
    IsUnit ((clmToMatrix A)ᵀ * clmToMatrix A) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (clmToMatrix A)]
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (clmToMatrix A)).2
    (mulVec_injective_clmToMatrix hA)

/-- Explicit formula $A^+ = (A^T A)^{-1} A^T$ for an injective continuous linear map `A`. -/
theorem clmPinv_eq_of_injective {p q : ℕ} {A : Vec p →L[ℝ] Vec q}
    (hA : Function.Injective A) :
    clmPinv A = matrixToCLM (((clmToMatrix A)ᵀ * clmToMatrix A)⁻¹ * (clmToMatrix A)ᵀ) := by
  rw [clmPinv_def, Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_clmToMatrix hA),
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Left-inverse property `clmPinv A ∘ A = id` for an injective continuous linear map `A`. -/
theorem clmPinv_comp_self_of_injective {p q : ℕ} {A : Vec p →L[ℝ] Vec q}
    (hA : Function.Injective A) :
    (clmPinv A).comp A = ContinuousLinearMap.id ℝ (Vec p) := by
  have hu : IsUnit ((clmToMatrix A)ᵀ * clmToMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose_mul_self_of_injective hA)
  apply clmToMatrix_injective
  rw [clmToMatrix_comp, clmPinv_eq_of_injective hA, clmToMatrix_matrixToCLM, clmToMatrix_id,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]

@[simp]
theorem clmPinv_apply_self_of_injective {p q : ℕ} {A : Vec p →L[ℝ] Vec q}
    (hA : Function.Injective A) (u : Vec p) :
    clmPinv A (A u) = u := by
  simpa [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (clmPinv_comp_self_of_injective hA) u

/-- Smoothness of the pseudoinverse family `φ ↦ clmPinv (A φ)` when `A` is smooth on `Torus2Pi m`
and pointwise injective. -/
theorem isSmoothOnTorus_clmPinv {m p q : ℕ} {A : Torus2Pi m → (Vec p →L[ℝ] Vec q)}
    (hA : IsSmoothOnTorus A) (hinj : ∀ φ, Function.Injective (A φ)) :
    IsSmoothOnTorus (fun φ ↦ clmPinv (A φ)) := by
  have heq : (fun φ ↦ clmPinv (A φ)) =
      fun φ ↦ matrixToCLM (((clmToMatrix (A φ))ᵀ * clmToMatrix (A φ))⁻¹ * (clmToMatrix (A φ))ᵀ) :=
    funext fun φ ↦ clmPinv_eq_of_injective (hinj φ)
  rw [heq]
  have hM : IsSmoothOnTorus (fun φ ↦ clmToMatrix (A φ)) := isSmoothOnTorus_clmToMatrix hA
  have hMt : IsSmoothOnTorus (fun φ ↦ (clmToMatrix (A φ))ᵀ) :=
    contDiff_matrix_transpose hM
  have hG : IsSmoothOnTorus (fun φ ↦ (clmToMatrix (A φ))ᵀ * clmToMatrix (A φ)) :=
    contDiff_matrix_mul hMt hM
  have hGinv : IsSmoothOnTorus (fun φ ↦ ((clmToMatrix (A φ))ᵀ * clmToMatrix (A φ))⁻¹) :=
    isSmoothOnTorus_matrix_inv hG fun φ ↦ isUnit_transpose_mul_self_of_injective (hinj φ)
  exact isSmoothOnTorus_matrixToCLM (contDiff_matrix_mul hGinv hMt)

/-! ### 3. Orthogonal complement projection and oblique projection (`projectionprop`) -/

/-- The orthogonal projection $\pi(B)^\perp = I - B B^+$ onto $(\mathrm{im}\, B)^\perp = \ker B^T$
along $\mathrm{im}\, B$. -/
@[expose]
noncomputable def perpProj {k M : ℕ} (B : Vec k →L[ℝ] Vec M) : Vec M →L[ℝ] Vec M :=
  ContinuousLinearMap.id ℝ (Vec M) - B.comp (clmPinv B)

theorem perpProj_def {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    perpProj B = ContinuousLinearMap.id ℝ (Vec M) - B.comp (clmPinv B) := rfl

/-- When `B` is injective, $\pi(B)^\perp = 1 - B (B^T B)^{-1} B^T$. -/
theorem perpProj_eq_of_injective {k M : ℕ} {B : Vec k →L[ℝ] Vec M}
    (hB : Function.Injective B) :
    perpProj B = matrixToCLM
      (1 - (clmToMatrix B) * ((clmToMatrix B)ᵀ * clmToMatrix B)⁻¹ * (clmToMatrix B)ᵀ) := by
  rw [perpProj_def, clmPinv_eq_of_injective hB]
  nth_rw 1 [← matrixToCLM_one]
  nth_rw 1 [← matrixToCLM_clmToMatrix B]
  rw [← matrixToCLM_mul, Matrix.mul_assoc]
  ext x i
  simp [Matrix.sub_mulVec]

/-- $\pi(B)^\perp \circ B = 0$. -/
@[simp]
theorem perpProj_comp_self {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    (perpProj B).comp B = 0 := by
  apply clmToMatrix_injective
  rw [perpProj_def, clmToMatrix_comp, clmToMatrix_sub, clmToMatrix_id, clmToMatrix_comp,
    clmPinv_def, clmToMatrix_matrixToCLM, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_pinv_mul_self, sub_self, clmToMatrix_zero]

/-- $\pi(B)^\perp$ is idempotent: $\pi(B)^\perp \circ \pi(B)^\perp = \pi(B)^\perp$. -/
@[simp]
theorem perpProj_comp_perpProj {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    (perpProj B).comp (perpProj B) = perpProj B := by
  apply clmToMatrix_injective
  rw [perpProj_def, clmToMatrix_comp, clmToMatrix_sub, clmToMatrix_id, clmToMatrix_comp,
    clmPinv_def, clmToMatrix_matrixToCLM]
  set M_B := clmToMatrix B
  calc (1 - M_B * M_B.pinv) * (1 - M_B * M_B.pinv)
      = 1 - M_B * M_B.pinv - M_B * M_B.pinv + M_B * M_B.pinv * (M_B * M_B.pinv) := by
          noncomm_ring
    _ = 1 - M_B * M_B.pinv - M_B * M_B.pinv + M_B * (M_B.pinv * M_B * M_B.pinv) := by
          simp only [Matrix.mul_assoc]
    _ = 1 - M_B * M_B.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]; abel

/-- $\pi(B)^\perp$ is symmetric: `(clmToMatrix (perpProj B))ᵀ = clmToMatrix (perpProj B)`. -/
@[simp]
theorem clmToMatrix_perpProj_transpose {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    (clmToMatrix (perpProj B))ᵀ = clmToMatrix (perpProj B) := by
  rw [perpProj_def, clmToMatrix_sub, clmToMatrix_id, clmToMatrix_comp, clmPinv_def,
    clmToMatrix_matrixToCLM, Matrix.transpose_sub, Matrix.transpose_one]
  have hh : (clmToMatrix B * (clmToMatrix B).pinv)ᵀ = clmToMatrix B * (clmToMatrix B).pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv (clmToMatrix B)).eq
  rw [hh]

/-- $\ker \pi(B)^\perp = \mathrm{im}\, B$. -/
theorem ker_perpProj {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    LinearMap.ker (perpProj B).toLinearMap = LinearMap.range B.toLinearMap := by
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  constructor
  · intro hy
    refine ⟨clmPinv B y, ?_⟩
    have hy' : y - B (clmPinv B y) = 0 := by simpa [perpProj_def] using hy
    exact (sub_eq_zero.1 hy').symm
  · rintro ⟨v, rfl⟩
    have h := DFunLike.congr_fun (perpProj_comp_self B) v
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h
    exact h

/-- $\mathrm{im}\, \pi(B)^\perp = \ker B^T$. -/
theorem range_perpProj {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    LinearMap.range (perpProj B).toLinearMap =
      LinearMap.ker (matrixToCLM (clmToMatrix B)ᵀ).toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    matrixToCLM_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    have hmul : (clmToMatrix B)ᵀ * clmToMatrix (perpProj B) = 0 := by
      have h1 : clmToMatrix (perpProj B) * clmToMatrix B = 0 := by
        rw [← clmToMatrix_comp, perpProj_comp_self, clmToMatrix_zero]
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, clmToMatrix_perpProj_transpose, Matrix.transpose_zero] at h2
      exact h2
    rw [← clmToMatrix_mulVec (perpProj B), Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  · intro hy
    refine ⟨y, ?_⟩
    have hsym : clmToMatrix B * (clmToMatrix B).pinv =
        (clmToMatrix B).pinvᵀ * (clmToMatrix B)ᵀ := by
      have hh := (Matrix.isHermitian_mul_pinv (clmToMatrix B)).eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul] at hh
      exact hh.symm
    have hBpinv : B (clmPinv B y) = 0 := by
      rw [← clmToMatrix_mulVec, clmPinv_def, matrixToCLM_mulVec, Matrix.mulVec_mulVec, hsym,
        ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
    simp [perpProj_def, hBpinv]

/-- Orthogonal splitting $\mathbb{R}^M = \mathrm{im}\, \pi(B)^\perp \oplus \mathrm{im}\, B$. -/
theorem isCompl_range_perpProj_range {k M : ℕ} (B : Vec k →L[ℝ] Vec M) :
    IsCompl (LinearMap.range (perpProj B).toLinearMap) (LinearMap.range B.toLinearMap) := by
  rw [← ker_perpProj B]
  refine ⟨disjoint_iff.2 (eq_bot_iff.2 fun y ⟨hy_r, hy_k⟩ ↦ ?_),
    codisjoint_iff.2 (eq_top_iff.2 fun y _ ↦ ?_)⟩
  · rcases hy_r with ⟨x, rfl⟩
    have h0 : perpProj B (perpProj B x) = 0 := hy_k
    have hid := DFunLike.congr_fun (perpProj_comp_perpProj B) x
    simp only [ContinuousLinearMap.comp_apply] at hid
    rw [hid] at h0
    exact h0
  · refine Submodule.mem_sup.2 ⟨perpProj B y, ⟨y, rfl⟩, y - perpProj B y, ?_, by abel⟩
    change perpProj B (y - perpProj B y) = 0
    have hid := DFunLike.congr_fun (perpProj_comp_perpProj B) y
    simp only [ContinuousLinearMap.comp_apply] at hid
    rw [map_sub, hid, sub_self]

/-- Smoothness of `φ ↦ perpProj (B φ)` when `B` is smooth on `Torus2Pi m` and pointwise
injective. -/
theorem isSmoothOnTorus_perpProj {m k M : ℕ} {B : Torus2Pi m → (Vec k →L[ℝ] Vec M)}
    (hB : IsSmoothOnTorus B) (hinj : ∀ φ, Function.Injective (B φ)) :
    IsSmoothOnTorus (fun φ ↦ perpProj (B φ)) := by
  have hM : IsSmoothOnTorus (fun φ ↦ clmToMatrix (B φ)) := isSmoothOnTorus_clmToMatrix hB
  have hMt : IsSmoothOnTorus (fun φ ↦ (clmToMatrix (B φ))ᵀ) := contDiff_matrix_transpose hM
  have hGinv : IsSmoothOnTorus (fun φ ↦ ((clmToMatrix (B φ))ᵀ * clmToMatrix (B φ))⁻¹) :=
    isSmoothOnTorus_matrix_inv (contDiff_matrix_mul hMt hM) fun φ ↦
      isUnit_transpose_mul_self_of_injective (hinj φ)
  have heq : (fun φ ↦ perpProj (B φ)) = fun φ ↦ matrixToCLM (1 - clmToMatrix (B φ) *
      ((clmToMatrix (B φ))ᵀ * clmToMatrix (B φ))⁻¹ * (clmToMatrix (B φ))ᵀ) :=
    funext fun φ ↦ perpProj_eq_of_injective (hinj φ)
  rw [heq]
  exact isSmoothOnTorus_matrixToCLM
    ((isSmoothOnTorus_const 1).sub (contDiff_matrix_mul (contDiff_matrix_mul hM hGinv) hMt))

/-- The oblique projection $\pi = A (A^T \pi(B)^\perp A)^{-1} A^T \pi(B)^\perp$ onto
$\mathrm{im}\, A$ along $\mathrm{im}\, B$. -/
@[expose]
noncomputable def obliqueProj {m k M : ℕ} (A : Vec m →L[ℝ] Vec M)
    (B : Vec k →L[ℝ] Vec M) : Vec M →L[ℝ] Vec M :=
  let M_A := clmToMatrix A
  let M_perp := clmToMatrix (perpProj B)
  matrixToCLM (M_A * (M_Aᵀ * M_perp * M_A)⁻¹ * M_Aᵀ * M_perp)

theorem obliqueProj_def {m k M : ℕ} (A : Vec m →L[ℝ] Vec M) (B : Vec k →L[ℝ] Vec M) :
    obliqueProj A B =
      matrixToCLM (clmToMatrix A *
        ((clmToMatrix A)ᵀ * clmToMatrix (perpProj B) * clmToMatrix A)⁻¹ *
        (clmToMatrix A)ᵀ * clmToMatrix (perpProj B)) := rfl

/-- Invertibility of the Gram-type matrix $A^T \pi(B)^\perp A$ under transversality and
injectivity of `A`. -/
theorem isUnit_gram_obliqueProj {m k M : ℕ} {A : Vec m →L[ℝ] Vec M} {B : Vec k →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    (hA : Function.Injective A) :
    IsUnit ((clmToMatrix A)ᵀ * clmToMatrix (perpProj B) * clmToMatrix A) := by
  let M_A := clmToMatrix A
  let M_perp := clmToMatrix (perpProj B)
  let C : Matrix (Fin M) (Fin m) ℝ := M_perp * M_A
  have hgram : M_Aᵀ * M_perp * M_A = Cᴴ * C := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C]
    rw [Matrix.transpose_mul, clmToMatrix_perpProj_transpose]
    have hid : M_perp * M_perp = M_perp := by rw [← clmToMatrix_comp, perpProj_comp_perpProj]
    calc M_Aᵀ * M_perp * M_A = M_Aᵀ * (M_perp * M_perp) * M_A := by rw [hid]
      _ = (M_Aᵀ * M_perp) * (M_perp * M_A) := by simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
  intro u v huv
  apply hA
  have hsub : perpProj B (A (u - v)) = 0 := by
    have hmul : C *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    dsimp only [C] at hmul
    rw [← Matrix.mulVec_mulVec] at hmul
    rw [← clmToMatrix_mulVec, ← clmToMatrix_mulVec]
    exact hmul
  have hmem_ker : A (u - v) ∈ LinearMap.range B.toLinearMap := ker_perpProj B ▸ hsub
  have hmem_inf : A (u - v) ∈ LinearMap.range A.toLinearMap ⊓ LinearMap.range B.toLinearMap :=
    ⟨⟨u - v, rfl⟩, hmem_ker⟩
  rw [hcomp.disjoint.eq_bot, Submodule.mem_bot] at hmem_inf
  exact sub_eq_zero.1 (by simpa [map_sub] using hmem_inf)

private theorem obliqueProj_comp_left {m k M : ℕ} {A : Vec m →L[ℝ] Vec M}
    {B : Vec k →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    (hA : Function.Injective A) :
    (obliqueProj A B).comp A = A := by
  have hu : IsUnit ((clmToMatrix A)ᵀ * clmToMatrix (perpProj B) * clmToMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_obliqueProj hcomp hA)
  apply clmToMatrix_injective
  rw [clmToMatrix_comp, obliqueProj_def, clmToMatrix_matrixToCLM]
  set M_A := clmToMatrix A
  set M_perp := clmToMatrix (perpProj B)
  calc (M_A * (M_Aᵀ * M_perp * M_A)⁻¹ * M_Aᵀ * M_perp) * M_A
      = M_A * ((M_Aᵀ * M_perp * M_A)⁻¹ * (M_Aᵀ * M_perp * M_A)) := by simp only [Matrix.mul_assoc]
    _ = M_A * (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = M_A := Matrix.mul_one M_A

private theorem obliqueProj_comp_right {m k M : ℕ} (A : Vec m →L[ℝ] Vec M)
    (B : Vec k →L[ℝ] Vec M) :
    (obliqueProj A B).comp B = 0 := by
  apply clmToMatrix_injective
  rw [clmToMatrix_comp, obliqueProj_def, clmToMatrix_matrixToCLM, clmToMatrix_zero]
  have hperp : clmToMatrix (perpProj B) * clmToMatrix B = 0 := by
    rw [← clmToMatrix_comp, perpProj_comp_self, clmToMatrix_zero]
  simp only [Matrix.mul_assoc, hperp, Matrix.mul_zero]

private theorem obliqueProj_unique_aux {m k M : ℕ} {A : Vec m →L[ℝ] Vec M}
    {B : Vec k →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    {P₁ P₂ : Vec M →L[ℝ] Vec M} (h₁A : P₁.comp A = A) (h₁B : P₁.comp B = 0)
    (h₂A : P₂.comp A = A) (h₂B : P₂.comp B = 0) :
    P₁ = P₂ := by
  ext x
  have hx : x ∈ LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap := by
    rw [hcomp.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.1 hx with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩
  have huv' : A u + B v = x := huv
  rw [← huv', map_add, map_add,
    show P₁ (A u) = A u from DFunLike.congr_fun h₁A u,
    show P₁ (B v) = 0 from DFunLike.congr_fun h₁B v,
    show P₂ (A u) = A u from DFunLike.congr_fun h₂A u,
    show P₂ (B v) = 0 from DFunLike.congr_fun h₂B v]

private theorem range_obliqueProj_aux {m k M : ℕ} {A : Vec m →L[ℝ] Vec M}
    {B : Vec k →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    (hA : Function.Injective A) :
    LinearMap.range (obliqueProj A B).toLinearMap = LinearMap.range A.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    let M_A := clmToMatrix A
    let M_perp := clmToMatrix (perpProj B)
    let C : Vec M →L[ℝ] Vec m := matrixToCLM ((M_Aᵀ * M_perp * M_A)⁻¹ * M_Aᵀ * M_perp)
    refine ⟨C x, ?_⟩
    change (A.comp C) x = obliqueProj A B x
    congr 1
    apply clmToMatrix_injective
    rw [clmToMatrix_comp, obliqueProj_def]
    simp only [C, M_A, M_perp, clmToMatrix_matrixToCLM, Matrix.mul_assoc]
  · rintro y ⟨u, rfl⟩
    refine ⟨A u, ?_⟩
    change obliqueProj A B (A u) = A u
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (obliqueProj_comp_left hcomp hA) u

private theorem ker_obliqueProj_aux {m k M : ℕ} {A : Vec m →L[ℝ] Vec M}
    {B : Vec k →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    (hA : Function.Injective A) :
    LinearMap.ker (obliqueProj A B).toLinearMap = LinearMap.range B.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  constructor
  · intro hx
    have hxsup : x ∈ LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap := by
      rw [hcomp.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.1 hxsup with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩
    have huv' : A u + B v = x := huv
    have hAu : obliqueProj A B (A u) = A u := DFunLike.congr_fun (obliqueProj_comp_left hcomp hA) u
    have hBv : obliqueProj A B (B v) = 0 := DFunLike.congr_fun (obliqueProj_comp_right A B) v
    have hAu0 : A u = 0 := by
      calc A u = obliqueProj A B (A u) + obliqueProj A B (B v) := by rw [hAu, hBv, add_zero]
        _ = obliqueProj A B (A u + B v) := (map_add _ _ _).symm
        _ = 0 := by rw [huv', hx]
    exact ⟨v, by rw [← huv', hAu0, zero_add]⟩
  · rintro ⟨v, rfl⟩
    exact DFunLike.congr_fun (obliqueProj_comp_right A B) v

/-- Given $m \le M$ and linear maps $A \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^M)$ and
$B \in \mathcal{L}(\mathbb{R}^{M-m}, \mathbb{R}^M)$ with
$\mathbb{R}^M = \mathrm{im}\, A \oplus \mathrm{im}\, B$:
(i) both $B^T B$ and $A^T \pi(B)^\perp A$ are invertible;
(ii) $\pi A = A$ and $\pi B = 0$ for $\pi = \mathrm{obliqueProj}(A, B)$;
(iii) $\pi$ is the unique linear map satisfying $\pi A = A$ and $\pi B = 0$;
(iv) $\pi^2 = \pi$, $\mathrm{im}\, \pi = \mathrm{im}\, A$, and $\ker \pi = \mathrm{im}\, B$. -/
theorem projectionprop {m M : ℕ} (hm : m ≤ M) {A : Vec m →L[ℝ] Vec M}
    {B : Vec (M - m) →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)) :
    IsUnit ((clmToMatrix B)ᵀ * clmToMatrix B) ∧
      IsUnit ((clmToMatrix A)ᵀ * clmToMatrix (perpProj B) * clmToMatrix A) ∧
      (obliqueProj A B).comp A = A ∧
      (obliqueProj A B).comp B = 0 ∧
      (∃! P : Vec M →L[ℝ] Vec M, P.comp A = A ∧ P.comp B = 0) ∧
      (obliqueProj A B).comp (obliqueProj A B) = obliqueProj A B ∧
      LinearMap.range (obliqueProj A B).toLinearMap = LinearMap.range A.toLinearMap ∧
      LinearMap.ker (obliqueProj A B).toLinearMap = LinearMap.range B.toLinearMap := by
  obtain ⟨hA, hB⟩ := injective_of_isCompl_range hm A.toLinearMap B.toLinearMap hcomp
  have hA' : Function.Injective A := hA
  have hB' : Function.Injective B := hB
  have hleft : (obliqueProj A B).comp A = A := obliqueProj_comp_left hcomp hA'
  have hright : (obliqueProj A B).comp B = 0 := obliqueProj_comp_right A B
  have hidem : (obliqueProj A B).comp (obliqueProj A B) = obliqueProj A B := by
    refine obliqueProj_unique_aux hcomp ?_ ?_ hleft hright
    · rw [ContinuousLinearMap.comp_assoc, hleft, hleft]
    · rw [ContinuousLinearMap.comp_assoc, hright, ContinuousLinearMap.comp_zero]
  refine ⟨isUnit_transpose_mul_self_of_injective hB', isUnit_gram_obliqueProj hcomp hA',
    hleft, hright, ⟨obliqueProj A B, ⟨hleft, hright⟩, fun P ⟨hPA, hPB⟩ ↦
      obliqueProj_unique_aux hcomp hPA hPB hleft hright⟩,
    hidem, range_obliqueProj_aux hcomp hA', ker_obliqueProj_aux hcomp hA'⟩

/-- Pointwise oblique projection $\pi(\phi)$ onto $\mathrm{im}\, e_0'(\phi)$ along
$\mathrm{im}\, N(\phi)$. -/
@[expose]
noncomputable def torusObliqueProj {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (φ : Torus2Pi m) : Vec M →L[ℝ] Vec M :=
  obliqueProj (torusDeriv e₀ φ) (N φ)

theorem torusObliqueProj_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (φ : Torus2Pi m) :
    torusObliqueProj e₀ N φ = obliqueProj (torusDeriv e₀ φ) (N φ) := rfl

/-- Smoothness of `φ ↦ clmPinv (torusDeriv e₀ φ)` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_clmPinv_torusDeriv {m M : ℕ} {e₀ : Torus2Pi m → Vec M}
    (he₀ : IsSmoothOnTorus e₀) (hinj : ∀ φ, Function.Injective (torusDeriv e₀ φ)) :
    IsSmoothOnTorus (fun φ ↦ clmPinv (torusDeriv e₀ φ)) :=
  isSmoothOnTorus_clmPinv he₀.torusDeriv hinj

/-- Smoothness of `φ ↦ clmPinv (N φ)` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_clmPinv_normal {m M : ℕ}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (hN : IsSmoothOnTorus N) (hinj : ∀ φ, Function.Injective (N φ)) :
    IsSmoothOnTorus (fun φ ↦ clmPinv (N φ)) :=
  isSmoothOnTorus_clmPinv hN hinj

/-- Smoothness of the oblique projection family `torusObliqueProj e₀ N` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_torusObliqueProj {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (he₀ : IsSmoothOnTorus e₀) (hN : IsSmoothOnTorus N)
    (htrans : IsTransverseSplitting e₀ N) :
    IsSmoothOnTorus (torusObliqueProj e₀ N) := by
  have hA := isSmoothOnTorus_clmToMatrix he₀.torusDeriv
  have hAt := contDiff_matrix_transpose hA
  have hMperp :=
    isSmoothOnTorus_clmToMatrix (isSmoothOnTorus_perpProj hN (htrans.injective_normal hm))
  have hG : IsSmoothOnTorus (fun φ ↦ (clmToMatrix (torusDeriv e₀ φ))ᵀ *
      clmToMatrix (perpProj (N φ)) * clmToMatrix (torusDeriv e₀ φ)) :=
    contDiff_matrix_mul (contDiff_matrix_mul hAt hMperp) hA
  have hGinv := isSmoothOnTorus_matrix_inv hG fun φ ↦ (projectionprop hm (htrans φ)).2.1
  exact isSmoothOnTorus_matrixToCLM
    (contDiff_matrix_mul (contDiff_matrix_mul (contDiff_matrix_mul hA hGinv) hAt) hMperp)

/-! ### 4. Lemma `\ref{ansatzlemma}` and equivalence with the homological equations -/

/-- Right-hand side $U_j(\phi) = (e_0'(\phi))^+ \pi(\phi) {\bf G}_j(\phi)$ of the tangential
homological equation. -/
@[expose]
noncomputable def tangentialHomologicalRHS {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (G : Torus2Pi m → Vec M)
    (φ : Torus2Pi m) : Vec m :=
  clmPinv (torusDeriv e₀ φ) (torusObliqueProj e₀ N φ (G φ))

theorem tangentialHomologicalRHS_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (G : Torus2Pi m → Vec M) (φ : Torus2Pi m) :
    tangentialHomologicalRHS e₀ N G φ =
      clmPinv (torusDeriv e₀ φ) (torusObliqueProj e₀ N φ (G φ)) := rfl

/-- Right-hand side $V_j(\phi) = N(\phi)^+ (1 - \pi(\phi)) {\bf G}_j(\phi)$ of the normal
homological equation. -/
@[expose]
noncomputable def normalHomologicalRHS {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (G : Torus2Pi m → Vec M)
    (φ : Torus2Pi m) : Vec (M - m) :=
  clmPinv (N φ) (G φ - torusObliqueProj e₀ N φ (G φ))

theorem normalHomologicalRHS_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) (G : Torus2Pi m → Vec M) (φ : Torus2Pi m) :
    normalHomologicalRHS e₀ N G φ =
      clmPinv (N φ) (G φ - torusObliqueProj e₀ N φ (G φ)) := rfl

/-- Smoothness of the tangential homological right-hand side `U_j` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_tangentialHomologicalRHS {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {G : Torus2Pi m → Vec M} (he₀ : IsSmoothOnTorus e₀) (hN : IsSmoothOnTorus N)
    (htrans : IsTransverseSplitting e₀ N) (hG : IsSmoothOnTorus G) :
    IsSmoothOnTorus (tangentialHomologicalRHS e₀ N G) :=
  (isSmoothOnTorus_clmPinv_torusDeriv he₀ (htrans.injective_tangent hm)).clm_apply
    ((isSmoothOnTorus_torusObliqueProj hm he₀ hN htrans).clm_apply hG)

/-- Smoothness of the normal homological right-hand side `V_j` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_normalHomologicalRHS {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {G : Torus2Pi m → Vec M} (he₀ : IsSmoothOnTorus e₀) (hN : IsSmoothOnTorus N)
    (htrans : IsTransverseSplitting e₀ N) (hG : IsSmoothOnTorus G) :
    IsSmoothOnTorus (normalHomologicalRHS e₀ N G) :=
  (isSmoothOnTorus_clmPinv_normal hN (htrans.injective_normal hm)).clm_apply
    (hG.sub ((isSmoothOnTorus_torusObliqueProj hm he₀ hN htrans).clm_apply hG))

/-- Under the tangent-normal splitting ansatz
$e(\phi) = e_0'(\phi) {\bf g}(\phi) + N(\phi) {\bf h}(\phi)$, the linearized conjugacy operator
satisfies $\mathfrak{c}(e, {\bf f}) = e_0' (\partial_\omega {\bf g} + {\bf f}) +
N (\partial_\omega {\bf h} - L {\bf h})$. -/
theorem ansatzlemma {m M : ℕ} {F₀ : Vec M → Vec M} {e₀ : Torus2Pi m → Vec M}
    {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {L : Vec (M - m) →L[ℝ] Vec (M - m)} {g f : Torus2Pi m → Vec m}
    {h : Torus2Pi m → Vec (M - m)}
    (he₀ : ContDiff ℝ 2 (torusLift e₀)) (hF₀ : Differentiable ℝ F₀)
    (hconj : IsSemiConjugate e₀ ω F₀) (hN : Differentiable ℝ (torusLift N))
    (hpde : ∀ φ : Torus2Pi m,
      torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F₀ (e₀ φ)).comp (N φ))
    (hg : Differentiable ℝ (torusLift g)) (hh : Differentiable ℝ (torusLift h))
    (φ : Torus2Pi m) :
    linearizedConjugacyOp F₀ e₀ ω (fun ψ ↦ torusDeriv e₀ ψ (g ψ) + N ψ (h ψ)) f φ =
      torusDeriv e₀ φ (torusDirDeriv ω g φ + f φ) + N φ (torusDirDeriv ω h φ - L (h φ)) := by
  have hlift_e₀ : torusLift (torusDeriv e₀) = fderiv ℝ (torusLift e₀) :=
    funext fun x ↦ torusDeriv_torusCoe e₀ x
  have hder_e₀ : Differentiable ℝ (torusLift (torusDeriv e₀)) := by
    rw [hlift_e₀]
    exact ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 (he₀.of_le le_rfl)).2.2.differentiable
      one_ne_zero
  let e₁ : Torus2Pi m → Vec M := fun ψ ↦ torusDeriv e₀ ψ (g ψ)
  let e₂ : Torus2Pi m → Vec M := fun ψ ↦ N ψ (h ψ)
  have he₁ : Differentiable ℝ (torusLift e₁) := hder_e₀.clm_apply hg
  have he₂ : Differentiable ℝ (torusLift e₂) := hN.clm_apply hh
  have hdir_sum : torusDirDeriv ω (fun ψ ↦ e₁ ψ + e₂ ψ) φ =
      torusDirDeriv ω e₁ φ + torusDirDeriv ω e₂ φ :=
    congrFun (torusDirDeriv_add ω he₁ he₂) φ
  have hdir_e₁ := congrFun (torusDirDeriv_clm_apply ω hder_e₀ hg) φ
  have hdir_e₂ := congrFun (torusDirDeriv_clm_apply ω hN hh) φ
  have hsec : torusDirDeriv ω (torusDeriv e₀) φ (g φ) =
      fderiv ℝ F₀ (e₀ φ) (torusDeriv e₀ φ (g φ)) := by
    have htd : torusDirDeriv ω (torusDeriv e₀) φ = torusSecondDeriv e₀ φ ω := by
      obtain ⟨x, rfl⟩ := surjective_torusCoe φ
      rw [torusDirDeriv_torusCoe ω (hder_e₀ x), hlift_e₀, torusSecondDeriv_torusCoe]
    rw [htd]
    exact torusSecondDeriv_eq_fderiv_torusDeriv he₀ hF₀ hconj φ (g φ)
  have hsub : torusDirDeriv ω N φ (h φ) = fderiv ℝ F₀ (e₀ φ) (N φ (h φ)) - N φ (L (h φ)) :=
    eq_sub_of_add_eq
      (by simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hpde φ) (h φ))
  rw [linearizedConjugacyOp_apply]
  change torusDirDeriv ω (fun ψ ↦ e₁ ψ + e₂ ψ) φ -
      fderiv ℝ F₀ (e₀ φ) (torusDeriv e₀ φ (g φ) + N φ (h φ)) + torusDeriv e₀ φ (f φ) =
    torusDeriv e₀ φ (torusDirDeriv ω g φ + f φ) + N φ (torusDirDeriv ω h φ - L (h φ))
  rw [hdir_sum, hdir_e₁, hdir_e₂, hsec, hsub, map_add, map_add, map_sub]; abel

/-- Splitting equivalence for any transverse pair `(A, B)`: `A u + B v = G₀` holds if and only
if `u = clmPinv A (obliqueProj A B G₀)` and `v = clmPinv B (G₀ - obliqueProj A B G₀)`. -/
private theorem add_eq_iff_obliqueProj {m M : ℕ} (hm : m ≤ M)
    {A : Vec m →L[ℝ] Vec M} {B : Vec (M - m) →L[ℝ] Vec M}
    (hcomp : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap))
    (u : Vec m) (v : Vec (M - m)) (G₀ : Vec M) :
    A u + B v = G₀ ↔
      u = clmPinv A (obliqueProj A B G₀) ∧ v = clmPinv B (G₀ - obliqueProj A B G₀) := by
  obtain ⟨hA, hB⟩ := injective_of_isCompl_range hm A.toLinearMap B.toLinearMap hcomp
  obtain ⟨_, _, hleft, hright, _, hidem, hrange, hker⟩ := projectionprop hm hcomp
  constructor
  · rintro rfl
    have h1 : obliqueProj A B (A u) = A u := DFunLike.congr_fun hleft u
    have h2 : obliqueProj A B (B v) = 0 := DFunLike.congr_fun hright v
    rw [show obliqueProj A B (A u + B v) = A u by rw [map_add, h1, h2, add_zero],
      add_sub_cancel_left]
    exact ⟨(clmPinv_apply_self_of_injective hA u).symm,
      (clmPinv_apply_self_of_injective hB v).symm⟩
  · rintro ⟨hu, hv⟩
    have hmem_range : obliqueProj A B G₀ ∈ LinearMap.range A.toLinearMap :=
      hrange ▸ (⟨G₀, rfl⟩ : obliqueProj A B G₀ ∈ LinearMap.range (obliqueProj A B).toLinearMap)
    rcases hmem_range with ⟨u₀, hu₀⟩
    have hAu : A u = obliqueProj A B G₀ := by
      rw [hu, ← show A u₀ = obliqueProj A B G₀ from hu₀, clmPinv_apply_self_of_injective hA u₀]
    have hmem_ker : G₀ - obliqueProj A B G₀ ∈ LinearMap.ker (obliqueProj A B).toLinearMap := by
      change obliqueProj A B (G₀ - obliqueProj A B G₀) = 0
      simpa [map_sub, ContinuousLinearMap.comp_apply] using
        sub_eq_zero.2 (DFunLike.congr_fun hidem G₀).symm
    obtain ⟨v₀, hv₀⟩ := hker ▸ hmem_ker
    have hBv : B v = G₀ - obliqueProj A B G₀ := by
      rw [hv, ← show B v₀ = G₀ - obliqueProj A B G₀ from hv₀,
        clmPinv_apply_self_of_injective hB v₀]
    rw [hAu, hBv, add_sub_cancel]

/-- Equivalence between $e_0' (\partial_\omega {\bf g} + {\bf f}) +
N (\partial_\omega {\bf h} - L {\bf h}) = {\bf G}$ and the pair of tangential and normal
homological equations. -/
theorem ansatz_eq_iff_homological {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (htrans : IsTransverseSplitting e₀ N) (ω : Vec m) (L : Vec (M - m) →L[ℝ] Vec (M - m))
    (g f : Torus2Pi m → Vec m) (h : Torus2Pi m → Vec (M - m)) (G : Torus2Pi m → Vec M)
    (φ : Torus2Pi m) :
    torusDeriv e₀ φ (torusDirDeriv ω g φ + f φ) +
        N φ (torusDirDeriv ω h φ - L (h φ)) = G φ ↔
      torusDirDeriv ω g φ + f φ = tangentialHomologicalRHS e₀ N G φ ∧
        torusDirDeriv ω h φ - L (h φ) = normalHomologicalRHS e₀ N G φ :=
  add_eq_iff_obliqueProj hm (htrans φ)
    (torusDirDeriv ω g φ + f φ) (torusDirDeriv ω h φ - L (h φ)) (G φ)

/-- Equivalence between $\mathfrak{c}(e_0' {\bf g} + N {\bf h}, {\bf f}) = {\bf G}$ and the
simultaneous tangential and normal homological equations. -/
theorem linearizedConjugacyOp_eq_iff_homological {m M : ℕ} (hm : m ≤ M)
    {F₀ : Vec M → Vec M} {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)} {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (he₀ : ContDiff ℝ 2 (torusLift e₀)) (hF₀ : Differentiable ℝ F₀)
    (hconj : IsSemiConjugate e₀ ω F₀) (hN : Differentiable ℝ (torusLift N))
    (htrans : IsTransverseSplitting e₀ N)
    (hpde : ∀ φ : Torus2Pi m,
      torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F₀ (e₀ φ)).comp (N φ))
    {g : Torus2Pi m → Vec m} {h : Torus2Pi m → Vec (M - m)}
    (hg : Differentiable ℝ (torusLift g)) (hh : Differentiable ℝ (torusLift h))
    (f : Torus2Pi m → Vec m) (G : Torus2Pi m → Vec M) (φ : Torus2Pi m) :
    linearizedConjugacyOp F₀ e₀ ω (fun ψ ↦ torusDeriv e₀ ψ (g ψ) + N ψ (h ψ)) f φ = G φ ↔
      torusDirDeriv ω g φ + f φ = tangentialHomologicalRHS e₀ N G φ ∧
        torusDirDeriv ω h φ - L (h φ) = normalHomologicalRHS e₀ N G φ := by
  rw [ansatzlemma he₀ hF₀ hconj hN hpde hg hh φ]
  exact ansatz_eq_iff_homological hm htrans ω L g f h G φ

/-! ### 5. Non-vacuity witness on the planar Hopf limit cycle -/

private theorem circleField_differentiable : Differentiable ℝ circleField := by
  refine differentiable_pi.2 fun i ↦ ?_
  have h0 : Differentiable ℝ (fun x : Vec 2 ↦ x 0) := differentiable_apply 0
  have h1 : Differentiable ℝ (fun x : Vec 2 ↦ x 1) := differentiable_apply 1
  have hr : Differentiable ℝ (fun x : Vec 2 ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)) := by
    simpa only [sq] using
      (differentiable_const (1 : ℝ)).fun_sub ((h0.fun_mul h0).fun_add (h1.fun_mul h1))
  fin_cases i
  · exact show Differentiable ℝ (fun x : Vec 2 ↦ -x 1 + x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))) from
      h1.fun_neg.fun_add (h0.fun_mul hr)
  · exact show Differentiable ℝ (fun x : Vec 2 ↦ x 0 + x 1 * (1 - (x 0 ^ 2 + x 1 ^ 2))) from
      h0.fun_add (h1.fun_mul hr)

/-- Non-vacuity witness instantiating `projectionprop`, `isSmoothOnTorus_torusObliqueProj`,
`isSmoothOnTorus_tangentialHomologicalRHS`, `isSmoothOnTorus_normalHomologicalRHS`, and
`linearizedConjugacyOp_eq_iff_homological` on the planar Hopf limit cycle (`m = 1`, `M = 2`). -/
theorem circleOrbit_homological_witness (G : Torus2Pi 1 → Vec 2) (hG : IsSmoothOnTorus G)
    (φ : Torus2Pi 1) :
    let e₀ : Torus2Pi 1 → Vec 2 := fun ψ ↦
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      AddCircle.liftIco (2 * Real.pi) 0 circleOrbit (ψ 0)
    IsSmoothOnTorus (torusObliqueProj e₀ circleNormalFrame) ∧
      IsSmoothOnTorus (tangentialHomologicalRHS e₀ circleNormalFrame G) ∧
      IsSmoothOnTorus (normalHomologicalRHS e₀ circleNormalFrame G) ∧
      ((torusObliqueProj e₀ circleNormalFrame φ).comp (torusDeriv e₀ φ) = torusDeriv e₀ φ ∧
        (torusObliqueProj e₀ circleNormalFrame φ).comp (circleNormalFrame φ) = 0) ∧
      (∀ (g f : Torus2Pi 1 → Vec 1) (h : Torus2Pi 1 → Vec 1),
        Differentiable ℝ (torusLift g) → Differentiable ℝ (torusLift h) →
        (linearizedConjugacyOp circleField e₀ (fun _ ↦ 1)
          (fun ψ ↦ torusDeriv e₀ ψ (g ψ) + circleNormalFrame ψ (h ψ)) f φ = G φ ↔
          torusDirDeriv (fun _ ↦ 1) g φ + f φ =
            tangentialHomologicalRHS e₀ circleNormalFrame G φ ∧
          torusDirDeriv (fun _ ↦ 1) h φ - circleFloquetOp (h φ) =
            normalHomologicalRHS e₀ circleNormalFrame G φ)) := by
  intro e₀
  obtain ⟨⟨hm, hemb, hconj, hN_cd, htrans, hflow⟩, _⟩ := circleOrbit_isNormallyHyperbolicWith
  have hpde := (variationalparametrisation hemb.1 hconj hN_cd).1 hflow
  refine ⟨isSmoothOnTorus_torusObliqueProj hm hemb.1 hN_cd htrans,
    isSmoothOnTorus_tangentialHomologicalRHS hm hemb.1 hN_cd htrans hG,
    isSmoothOnTorus_normalHomologicalRHS hm hemb.1 hN_cd htrans hG,
    ⟨(projectionprop hm (htrans φ)).2.2.1, (projectionprop hm (htrans φ)).2.2.2.1⟩,
    fun g f h hg hh ↦ linearizedConjugacyOp_eq_iff_homological hm
      (hemb.1.of_le (by simp)) circleField_differentiable hconj
      (hN_cd.differentiable (by simp)) htrans hpde hg hh f G φ⟩

end Papers.arxiv_2306_03320

end
