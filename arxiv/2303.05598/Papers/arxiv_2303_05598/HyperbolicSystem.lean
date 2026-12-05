module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty and Ferdinand Thein,
   "Boundary feedback control for hyperbolic systems", arXiv:2303.05598,
   https://arxiv.org/abs/2303.05598 (published in ESAIM: COCV 30 (2024) 71,
   DOI: 10.1051/cocv/2024062). Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Hyperbolic Systems, Pencil Matrices, LMIs, and Linearization

Foundational calculus, linear-algebraic, and matrix-order infrastructure for multi-dimensional
symmetric linear hyperbolic balance laws and their linearization around steady states.

## Main declarations

* `Papers.arxiv_2303_05598.norm_toLp_sq_eq_dotProduct`: Euclidean squared-norm bridge
  `‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v`.
* `Papers.arxiv_2303_05598.coordDeriv`: coordinate partial derivative `∂_{x_k} f(x)` on
  `EuclideanSpace ℝ (Fin d)`, with linearity, product/exponential rules, and preservation of
  Hermitian symmetry (`coordDeriv_isHermitian`).
* `Papers.arxiv_2303_05598.pencilMatrix`: directional pencil matrix `A*(ν) = ∑_k ν_k A^(k)`,
  orthogonal diagonalization (`exists_orthogonal_diagonalize_pencilMatrix`), and quadratic-form
  diagonalization (`dotProduct_mulVec_eq_diagonal`, `dotProduct_mulVec_eq_sum_eigenvalues`).
* `Papers.arxiv_2303_05598.symPart`, `Papers.arxiv_2303_05598.dotProduct_mulVec_transpose`,
  `Papers.arxiv_2303_05598.coordDeriv_quadForm_mul_exp`,
  `Papers.arxiv_2303_05598.fluxField`,
  `Papers.arxiv_2303_05598.inner_fluxField_eq_pencilMatrix`,
  `Papers.arxiv_2303_05598.contDiff_fluxField`,
  `Papers.arxiv_2303_05598.trace_fderiv_fluxField_eq`:
  symmetric part of source matrices, weighted quadratic-form product rule, and the weighted flux
  vector field with its inner product, regularity, and divergence trace identity.
* `Papers.arxiv_2303_05598.lmiMatrix`, `Papers.arxiv_2303_05598.lmiMatrixNormalized`,
  `Papers.arxiv_2303_05598.IsFeasibleLyapunovPotential`,
  `Papers.arxiv_2303_05598.isFeasibleLyapunovPotential_of_normalized`,
  `Papers.arxiv_2303_05598.isFeasibleLyapunovPotential_linear`:
  control LMI, normalized reformulation, feasible Lyapunov potentials, and constant-coefficient
  linear potentials.
* `Papers.arxiv_2303_05598.remainderMatrix`, `Papers.arxiv_2303_05598.lmiMatrixWithRemainder`,
  `Papers.arxiv_2303_05598.lmiMatrixWithRemainder_le_zero_of_source_est`:
  remainder matrix `R(x) = ∑_k ∂_{x_k} A^(k)(x) - 2 B^{sym}(x)` and combined LMI.
* `Papers.arxiv_2303_05598.linearizedSource`, `Papers.arxiv_2303_05598.linearizedFluxJacobian`,
  `Papers.arxiv_2303_05598.linearizedFluxMap`,
  `Papers.arxiv_2303_05598.hasFDerivAt_nonlinearFlux_at_steadyState`,
  `Papers.arxiv_2303_05598.isLittleO_linearization_of_steadyState`:
  first-order Fréchet linearization of a general nonlinear hyperbolic PDE around a steady state.

## Source correspondence

Formalizes material from `arXiv:2303.05598` (`main.tex`):
* Pencil matrix and orthogonal diagonalization: Section 2, `\eqref{eq:diag_transform}`.
* Control LMI and feasible Lyapunov potentials: Section 2, `\eqref{ineq:control_LMI}`,
  `\eqref{ineq:control_LMI_v2}`, .
* Weighted flux field, quadratic-form product rule, and symmetric part: Sections 2–3,
  `\eqref{reminder_term}`, `\eqref{ineq:source_est}`.
* Remainder-matrix LMI: Section 3, , `\eqref{ineq:control_LMI2}`.
* General nonlinear hyperbolic system linearization: Section 4, `\eqref{eq:gen_hyp_pde}`,
  `\eqref{approx:F}`.

## Formalization Notes

None.
-/

open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace

namespace Papers.arxiv_2303_05598

@[expose] public section

/-! ### Euclidean squared-norm bridge -/

/-- The squared Euclidean norm of `WithLp.toLp 2 v` equals the dot product `v ⬝ᵥ v`. -/
theorem norm_toLp_sq_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-! ### Coordinate partial derivatives -/

/-- The `k`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin d) → E` at `x`,
defined as the Fréchet derivative evaluated on the `k`-th standard basis vector. -/
noncomputable def coordDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

lemma coordDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv f k x = fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

@[simp]
lemma coordDeriv_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv (fun _ ↦ c) k x = 0 := by
  simp [coordDeriv_def]

lemma coordDeriv_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin d) :
    coordDeriv (fun y ↦ f y + g y) k x = coordDeriv f k x + coordDeriv g k x := by
  simp only [coordDeriv_def]; rw [fderiv_fun_add hf hg, add_apply]

lemma coordDeriv_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin d) :
    coordDeriv (fun y ↦ f y - g y) k x = coordDeriv f k x - coordDeriv g k x := by
  simp only [coordDeriv_def]; rw [fderiv_fun_sub hf hg, sub_apply]

lemma coordDeriv_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) (k : Fin d) :
    coordDeriv (fun y ↦ c • f y) k x = c • coordDeriv f k x := by
  simp only [coordDeriv_def]; rw [fderiv_fun_const_smul hf c, smul_apply]

lemma coordDeriv_const_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : DifferentiableAt ℝ f x) (k : Fin d) :
    coordDeriv (fun y ↦ c * f y) k x = c * coordDeriv f k x :=
  coordDeriv_smul c hf k

lemma coordDeriv_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin d) :
    coordDeriv (fun y ↦ f y * g y) k x =
      coordDeriv f k x * g x + f x * coordDeriv g k x := by
  simp only [coordDeriv_def]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma coordDeriv_exp {d : ℕ} {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hμ : DifferentiableAt ℝ μ x) (k : Fin d) :
    coordDeriv (fun y ↦ Real.exp (μ y)) k x = coordDeriv μ k x * Real.exp (μ x) := by
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (μ y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (μ x))).comp
        (fderiv ℝ μ x)) x :=
    (Real.hasDerivAt_exp (μ x)).hasFDerivAt.comp x hμ.hasFDerivAt
  simp only [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

/-- The `k`-th partial derivative of the linear functional `x ↦ ∑ j, m j * x j` is `m k`. -/
@[simp]
theorem coordDeriv_linear_sum {d : ℕ} (m : Fin d → ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv (fun y ↦ ∑ j, m j * y j) k x = m k := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ j : Fin d, m j • EuclideanSpace.proj j
  have hL : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j, m j * y j) = L := by
    ext y; simp [L, sum_apply]
  rw [coordDeriv_def, hL, L.fderiv]
  simp [L, sum_apply, PiLp.single_apply]

lemma coordDeriv_sum {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (k : Fin d) :
    coordDeriv (fun y ↦ ∑ i ∈ s, f i y) k x = ∑ i ∈ s, coordDeriv (f i) k x := by
  simp only [coordDeriv_def]; rw [fderiv_fun_sum hf, sum_apply]

lemma coordDeriv_comp_continuousLinearMap {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (k : Fin d) :
    coordDeriv (fun y ↦ L (f y)) k x = L (coordDeriv f k x) := by
  have hcomp : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  simp only [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]

private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)

private lemma differentiableAt_matrix_entry {d n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ A y i j) x :=
  (matrixEntryCLM i j).differentiableAt.comp x hA

private lemma coordDeriv_matrix_entry {d n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (k : Fin d) (i j : Fin n) :
    coordDeriv (fun y ↦ A y i j) k x = coordDeriv A k x i j :=
  coordDeriv_comp_continuousLinearMap (matrixEntryCLM i j) hA k

/-- The coordinate partial derivative of a symmetric real matrix-valued function is symmetric. -/
theorem coordDeriv_isHermitian {d n : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ y, (M y).IsHermitian) (hdiff : DifferentiableAt ℝ M x) (k : Fin d) :
    (coordDeriv M k x).IsHermitian := by
  change (coordDeriv M k x)ᴴ = coordDeriv M k x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have hfun : (fun y ↦ M y j i) = fun y ↦ M y i j := by
    ext y; simpa using (hM y).apply i j
  calc
    (coordDeriv M k x)ᵀ i j = coordDeriv (fun y ↦ M y j i) k x :=
      (coordDeriv_matrix_entry hdiff k j i).symm
    _ = coordDeriv (fun y ↦ M y i j) k x := by rw [hfun]
    _ = coordDeriv M k x i j := coordDeriv_matrix_entry hdiff k i j

/-! ### Pencil matrix and orthogonal diagonalization -/

/-- The directional pencil matrix `A*(ν) = ∑ k, ν k • A k` associated with flux Jacobians `A`
and direction vector `ν`. -/
def pencilMatrix {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (ν : Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k, ν k • A k

lemma pencilMatrix_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (ν : Fin d → ℝ) :
    pencilMatrix A ν = ∑ k, ν k • A k := rfl

@[simp, grind =]
lemma pencilMatrix_apply {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (ν : Fin d → ℝ)
    (i j : Fin n) :
    pencilMatrix A ν i j = ∑ k, ν k * A k i j := by
  simp [pencilMatrix_def, Matrix.sum_apply]

@[simp, grind =]
lemma pencilMatrix_zero {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    pencilMatrix A 0 = 0 := by
  simp [pencilMatrix_def]

@[simp, grind =]
lemma pencilMatrix_single {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (k : Fin d) :
    pencilMatrix A (Pi.single k 1) = A k := by
  simp [pencilMatrix_def, Pi.single_apply]

@[simp, grind =]
lemma pencilMatrix_add {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (ν₁ ν₂ : Fin d → ℝ) :
    pencilMatrix A (ν₁ + ν₂) = pencilMatrix A ν₁ + pencilMatrix A ν₂ := by
  simp [pencilMatrix_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
lemma pencilMatrix_smul {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (ν : Fin d → ℝ) :
    pencilMatrix A (c • ν) = c • pencilMatrix A ν := by
  simp [pencilMatrix_def, Finset.smul_sum, mul_smul]

/-- The pencil matrix of symmetric real matrices is symmetric for every direction `ν`. -/
theorem pencilMatrix_isHermitian {d n : ℕ} {A : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (ν : Fin d → ℝ) :
    (pencilMatrix A ν).IsHermitian := by
  rw [pencilMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (hA k).eq]

/-- Every real pencil matrix built from symmetric matrices admits an orthogonal diagonalization
`Tᵀ * pencilMatrix A ν * T = Matrix.diagonal lam`. -/
theorem exists_orthogonal_diagonalize_pencilMatrix {d n : ℕ}
    {A : Fin d → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian) (ν : Fin d → ℝ) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ Tᵀ * pencilMatrix A ν * T = Matrix.diagonal lam := by
  have hP := pencilMatrix_isHermitian hA ν
  let U := hP.eigenvectorUnitary
  refine ⟨(U : Matrix (Fin n) (Fin n) ℝ), hP.eigenvalues, ?_, ?_, ?_⟩
  · have h := U.prop.1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := U.prop.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hP.conjStarAlgAut_star_eigenvectorUnitary

/-- Under an orthogonal diagonalization `Tᵀ * M * T = Matrix.diagonal lam` with `T * Tᵀ = 1`,
the quadratic form `w ⬝ᵥ (M *ᵥ w)` transforms to `q ⬝ᵥ (Matrix.diagonal lam *ᵥ q)` where
`q = Tᵀ *ᵥ w`. -/
theorem dotProduct_mulVec_eq_diagonal {n : ℕ} {M T : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hT : T * Tᵀ = 1) (hdiag : Tᵀ * M * T = Matrix.diagonal lam)
    (w : Fin n → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = (Tᵀ *ᵥ w) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Tᵀ *ᵥ w)) := by
  have hTTw : T *ᵥ (Tᵀ *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  calc
    w ⬝ᵥ (M *ᵥ w) = (T *ᵥ (Tᵀ *ᵥ w)) ⬝ᵥ (M *ᵥ (T *ᵥ (Tᵀ *ᵥ w))) := by
      conv_lhs => rw [← hTTw]
    _ = ((T *ᵥ (Tᵀ *ᵥ w)) ᵥ* M) ⬝ᵥ (T *ᵥ (Tᵀ *ᵥ w)) := Matrix.dotProduct_mulVec _ M _
    _ = (((Tᵀ *ᵥ w) ᵥ* Tᵀ) ᵥ* M) ⬝ᵥ (T *ᵥ (Tᵀ *ᵥ w)) := by
      rw [← Matrix.vecMul_transpose T (Tᵀ *ᵥ w)]
    _ = (Tᵀ *ᵥ w) ⬝ᵥ ((Tᵀ * M * T) *ᵥ (Tᵀ *ᵥ w)) := by
      rw [Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
    _ = (Tᵀ *ᵥ w) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Tᵀ *ᵥ w)) := by rw [hdiag]

/-- Under an orthogonal diagonalization `Tᵀ * M * T = Matrix.diagonal lam` with `T * Tᵀ = 1`,
the quadratic form `w ⬝ᵥ (M *ᵥ w)` equals `∑ i, lam i * ((Tᵀ *ᵥ w) i) ^ 2`. -/
theorem dotProduct_mulVec_eq_sum_eigenvalues {n : ℕ} {M T : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hT : T * Tᵀ = 1) (hdiag : Tᵀ * M * T = Matrix.diagonal lam)
    (w : Fin n → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = ∑ i, lam i * ((Tᵀ *ᵥ w) i) ^ 2 := by
  rw [dotProduct_mulVec_eq_diagonal hT hdiag w]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Symmetric part, quadratic-form product rule, and flux vector field -/

/-- The symmetric part `B^{sym} = (1 / 2) • (B + Bᵀ)` of a real square matrix `B`. -/
noncomputable def symPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ)

lemma symPart_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    symPart B = (1 / 2 : ℝ) • (B + Bᵀ) := rfl

@[simp, grind =]
lemma symPart_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symPart B i j = (1 / 2 : ℝ) * (B i j + B j i) := by
  simp [symPart_def]

/-- The symmetric part `symPart B` is Hermitian (symmetric). -/
theorem symPart_isHermitian {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (symPart B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp [symPart_apply, add_comm]

/-- For any real square matrix `B` and vector `w`, `w ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ w)`. -/
theorem dotProduct_mulVec_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

@[simp, grind =]
lemma dotProduct_mulVec_symPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (symPart B *ᵥ w) = w ⬝ᵥ (B *ᵥ w) := by
  rw [symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_mulVec_transpose]
  simp only [smul_eq_mul]; ring

lemma symPart_eq_self_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    symPart B = B := by
  ext i j
  have hji : B j i = B i j := by simpa using hB.apply i j
  simp [symPart_apply, hji]; ring

private lemma differentiableAt_pi_coord {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ w y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).differentiableAt.comp x hw

private lemma coordDeriv_pi_coord {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (k : Fin d) (i : Fin n) :
    coordDeriv (fun y ↦ w y i) k x = coordDeriv w k x i :=
  coordDeriv_comp_continuousLinearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) hw k

private lemma quadForm_eq_double_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (A *ᵥ w) = ∑ i, ∑ j, w i * (A i j * w j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma differentiableAt_quadForm {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y ↦ w y ⬝ᵥ (A y *ᵥ w y)) x := by
  have hfun : (fun y ↦ w y ⬝ᵥ (A y *ᵥ w y)) =
      fun y ↦ ∑ i, ∑ j, w y i * (A y i j * w y j) := by
    ext y; exact quadForm_eq_double_sum (A y) (w y)
  rw [hfun]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (differentiableAt_pi_coord hw i).mul
    ((differentiableAt_matrix_entry hA i j).mul (differentiableAt_pi_coord hw j))

/-- Product rule for the `k`-th coordinate partial derivative of a symmetric quadratic form
weighted by `Real.exp (μ x)`. -/
theorem coordDeriv_quadForm_mul_exp {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (hA : DifferentiableAt ℝ A x) (hμ : DifferentiableAt ℝ μ x)
    (hAsym : (A x).IsHermitian) (k : Fin d) :
    coordDeriv (fun y ↦ (w y ⬝ᵥ (A y *ᵥ w y)) * Real.exp (μ y)) k x =
      (2 * (w x ⬝ᵥ (A x *ᵥ coordDeriv w k x)) +
        (w x ⬝ᵥ (coordDeriv A k x *ᵥ w x)) +
        coordDeriv μ k x * (w x ⬝ᵥ (A x *ᵥ w x))) * Real.exp (μ x) := by
  have hqDiff := differentiableAt_quadForm hw hA
  have hexpDiff : DifferentiableAt ℝ (fun y ↦ Real.exp (μ y)) x :=
    (Real.differentiableAt_exp (x := μ x)).comp x hμ
  rw [coordDeriv_mul hqDiff hexpDiff k, coordDeriv_exp hμ k]
  have hqDeriv : coordDeriv (fun y ↦ w y ⬝ᵥ (A y *ᵥ w y)) k x =
      2 * (w x ⬝ᵥ (A x *ᵥ coordDeriv w k x)) + w x ⬝ᵥ (coordDeriv A k x *ᵥ w x) := by
    have hfun : (fun y ↦ w y ⬝ᵥ (A y *ᵥ w y)) =
        fun y ↦ ∑ i, ∑ j, w y i * (A y i j * w y j) := by
      ext y; exact quadForm_eq_double_sum (A y) (w y)
    have hsum1 := coordDeriv_sum Finset.univ
      (f := fun (i : Fin n) y ↦ ∑ j : Fin n, w y i * (A y i j * w y j))
      (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_pi_coord hw i).mul
          ((differentiableAt_matrix_entry hA i j).mul (differentiableAt_pi_coord hw j))) k
    rw [hfun, hsum1]
    have hinner : ∀ i : Fin n,
        coordDeriv (fun y ↦ ∑ j, w y i * (A y i j * w y j)) k x =
          ∑ j, (coordDeriv w k x i * (A x i j * w x j) +
            w x i * (coordDeriv A k x i j * w x j) +
            w x i * (A x i j * coordDeriv w k x j)) := by
      intro i
      have hsum2 := coordDeriv_sum Finset.univ
        (f := fun (j : Fin n) y ↦ w y i * (A y i j * w y j))
        (fun j _ ↦
          (differentiableAt_pi_coord hw i).mul
            ((differentiableAt_matrix_entry hA i j).mul (differentiableAt_pi_coord hw j))) k
      rw [hsum2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwi := differentiableAt_pi_coord hw i
      have hwj := differentiableAt_pi_coord hw j
      have hAij := differentiableAt_matrix_entry hA i j
      have hmul1 := coordDeriv_mul (f := fun y ↦ w y i) (g := fun y ↦ A y i j * w y j)
        hwi (hAij.mul hwj) k
      have hmul2 := coordDeriv_mul (f := fun y ↦ A y i j) (g := fun y ↦ w y j) hAij hwj k
      rw [hmul1, hmul2, coordDeriv_pi_coord hw k i, coordDeriv_pi_coord hw k j,
        coordDeriv_matrix_entry hA k i j]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hsym_sum :
        (∑ i : Fin n, ∑ j : Fin n, coordDeriv w k x i * (A x i j * w x j)) =
          ∑ i : Fin n, ∑ j : Fin n, w x i * (A x i j * coordDeriv w k x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : A x j i = A x i j := by simpa using hAsym.apply i j
      rw [hji]; ring
    rw [hsym_sum]
    have hdot1 : w x ⬝ᵥ (A x *ᵥ coordDeriv w k x) =
        ∑ i : Fin n, ∑ j : Fin n, w x i * (A x i j * coordDeriv w k x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hdot1, quadForm_eq_double_sum (coordDeriv A k x) (w x)]
    ring
  rw [hqDeriv]; ring

/-- The weighted flux vector field `x ↦ (w(x)ᵀ A^(k)(x) w(x) exp(μ(x)))_{k=1}^d` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fluxField {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (w x ⬝ᵥ (A k x *ᵥ w x)) * Real.exp (μ x))

lemma fluxField_def {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fluxField A μ w x = WithLp.toLp 2 (fun k ↦ (w x ⬝ᵥ (A k x *ᵥ w x)) * Real.exp (μ x)) := rfl

@[simp, grind =]
lemma fluxField_apply {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fluxField A μ w x k = (w x ⬝ᵥ (A k x *ᵥ w x)) * Real.exp (μ x) := rfl

/-- The inner product of the weighted flux vector field with a direction vector `ν` equals the
weighted pencil-matrix quadratic form. -/
theorem inner_fluxField_eq_pencilMatrix {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x ν : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (fluxField A μ w x) ν =
      (w x ⬝ᵥ (pencilMatrix (fun k ↦ A k x) (WithLp.ofLp ν) *ᵥ w x)) * Real.exp (μ x) := by
  rw [PiLp.inner_apply]
  simp only [fluxField_apply, RCLike.inner_apply, conj_trivial]
  rw [pencilMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- If the coefficient matrices `A k`, potential `μ`, and state `w` are `C¹`, then the weighted
flux vector field `fluxField A μ w` is `C¹`. -/
theorem contDiff_fluxField {d n : ℕ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hA : ∀ k, ContDiff ℝ 1 (A k)) (hμ : ContDiff ℝ 1 μ) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fluxField A μ w) := by
  have hcomp : fluxField A μ w =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun x k ↦ (w x ⬝ᵥ (A k x *ᵥ w x)) * Real.exp (μ x) := rfl
  rw [hcomp]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  have hq : ContDiff ℝ 1 (fun x ↦ w x ⬝ᵥ (A k x *ᵥ w x)) := by
    have hfun : (fun x ↦ w x ⬝ᵥ (A k x *ᵥ w x)) =
        fun x ↦ ∑ i, ∑ j, w x i * (A k x i j * w x j) := by
      ext x; exact quadForm_eq_double_sum (A k x) (w x)
    rw [hfun]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hwi : ContDiff ℝ 1 (fun x ↦ w x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hw
    have hwj : ContDiff ℝ 1 (fun x ↦ w x j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.comp hw
    exact hwi.mul (((matrixEntryCLM i j).contDiff.comp (hA k)).mul hwj)
  exact hq.mul (Real.contDiff_exp.comp hμ)

/-- The trace of the Fréchet derivative of a differentiable vector field on
`EuclideanSpace ℝ (Fin d)` equals the sum of its diagonal coordinate partial derivatives. -/
theorem trace_fderiv_eq_sum_coordDeriv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∑ k, coordDeriv (fun y ↦ F y k) k x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbk : b k = EuclideanSpace.single k (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin d), b.repr v k = v k := fun v ↦ by
    simp [b, EuclideanSpace.basisFun_repr]
  rw [hbk, hrepr]
  change (fderiv ℝ F x (EuclideanSpace.single k 1)) k = coordDeriv (fun y ↦ F y k) k x
  rw [← coordDeriv_def]
  exact (coordDeriv_comp_continuousLinearMap (EuclideanSpace.proj k) hF k).symm

/-- The divergence (trace of the Fréchet derivative) of `fluxField A μ w` equals the sum of the
coordinate partial derivatives of its components. -/
theorem trace_fderiv_fluxField_eq {d n : ℕ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ k, DifferentiableAt ℝ (A k) x) (hμ : DifferentiableAt ℝ μ x)
    (hw : DifferentiableAt ℝ w x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fluxField A μ w) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∑ k, coordDeriv (fun y ↦ (w y ⬝ᵥ (A k y *ᵥ w y)) * Real.exp (μ y)) k x := by
  have hdiff : DifferentiableAt ℝ (fluxField A μ w) x := by
    have hcomp : fluxField A μ w =
        (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
          fun y k ↦ (w y ⬝ᵥ (A k y *ᵥ w y)) * Real.exp (μ y) := rfl
    rw [hcomp]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x
      (differentiableAt_pi.mpr fun k ↦ ?_)
    exact (differentiableAt_quadForm hw (hA k)).mul
      ((Real.differentiableAt_exp (x := μ x)).comp x hμ)
  exact trace_fderiv_eq_sum_coordDeriv hdiff

/-! ### Control LMI and feasible Lyapunov potentials -/

/-- The control linear matrix inequality (LMI) expression `C • 1 + ∑ k, m k • A k`. -/
def lmiMatrix {d n : ℕ} (C : ℝ) (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (m : Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  C • (1 : Matrix (Fin n) (Fin n) ℝ) + ∑ k, m k • A k

lemma lmiMatrix_def {d n : ℕ} (C : ℝ) (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (m : Fin d → ℝ) :
    lmiMatrix C A m = C • (1 : Matrix (Fin n) (Fin n) ℝ) + ∑ k, m k • A k := rfl

/-- The normalized LMI expression `-1 + ∑ k, mbar k • A k`. -/
def lmiMatrixNormalized {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (mbar : Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(1 : Matrix (Fin n) (Fin n) ℝ) + ∑ k, mbar k • A k

lemma lmiMatrixNormalized_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (mbar : Fin d → ℝ) :
    lmiMatrixNormalized A mbar = -(1 : Matrix (Fin n) (Fin n) ℝ) + ∑ k, mbar k • A k := rfl

lemma lmiMatrix_eq_add_pencilMatrix {d n : ℕ} (C : ℝ) (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (m : Fin d → ℝ) :
    lmiMatrix C A m = C • (1 : Matrix (Fin n) (Fin n) ℝ) + pencilMatrix A m := rfl

lemma lmiMatrixNormalized_eq_neg_one_add_pencilMatrix {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (mbar : Fin d → ℝ) :
    lmiMatrixNormalized A mbar = -(1 : Matrix (Fin n) (Fin n) ℝ) + pencilMatrix A mbar := rfl

lemma lmiMatrix_isHermitian {d n : ℕ} (C : ℝ) {A : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (m : Fin d → ℝ) :
    (lmiMatrix C A m).IsHermitian := by
  rw [lmiMatrix_eq_add_pencilMatrix]
  refine Matrix.IsHermitian.add ?_ (pencilMatrix_isHermitian hA m)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

lemma lmiMatrixNormalized_isHermitian {d n : ℕ} {A : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (mbar : Fin d → ℝ) :
    (lmiMatrixNormalized A mbar).IsHermitian := by
  rw [lmiMatrixNormalized_eq_neg_one_add_pencilMatrix]
  refine Matrix.IsHermitian.add ?_ (pencilMatrix_isHermitian hA mbar)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

/-- For `C > 0`, the control LMI `lmiMatrix C A m ≤ 0` is equivalent to the normalized LMI
`0 ≤ lmiMatrixNormalized A (fun k ↦ -m k / C)`. -/
theorem lmiMatrix_le_zero_iff_normalized {d n : ℕ} {C : ℝ} (hC : 0 < C)
    (A : Fin d → Matrix (Fin n) (Fin n) ℝ) (m : Fin d → ℝ) :
    lmiMatrix C A m ≤ 0 ↔ 0 ≤ lmiMatrixNormalized A (fun k ↦ -m k / C) := by
  have hCne : C ≠ 0 := hC.ne'
  have hscale : lmiMatrixNormalized A (fun k ↦ -m k / C) = C⁻¹ • (-lmiMatrix C A m) := by
    rw [lmiMatrixNormalized_def, lmiMatrix_def, neg_add_rev, smul_add, smul_neg, smul_neg,
      smul_smul, inv_mul_cancel₀ hCne, one_smul, add_comm (-(C⁻¹ • ∑ k, m k • A k))]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_smul, smul_smul]; congr 1; field_simp [hCne]
  have hscale' : -lmiMatrix C A m = C • lmiMatrixNormalized A (fun k ↦ -m k / C) := by
    rw [hscale, smul_smul, mul_inv_cancel₀ hCne, one_smul]
  rw [Matrix.le_iff, zero_sub, Matrix.nonneg_iff_posSemidef]
  exact ⟨fun h ↦ hscale ▸ h.smul (inv_nonneg.mpr hC.le), fun h ↦ hscale' ▸ h.smul hC.le⟩

/-- If `C > 0` and `0 ≤ lmiMatrixNormalized A mbar`, then rescaling by `-C` satisfies the control
LMI `lmiMatrix C A (fun k ↦ -C * mbar k) ≤ 0`. -/
theorem lmiMatrix_le_zero_of_normalized {d n : ℕ} {C : ℝ} (hC : 0 < C)
    {A : Fin d → Matrix (Fin n) (Fin n) ℝ} {mbar : Fin d → ℝ}
    (h : 0 ≤ lmiMatrixNormalized A mbar) :
    lmiMatrix C A (fun k ↦ -C * mbar k) ≤ 0 := by
  rw [lmiMatrix_le_zero_iff_normalized hC]
  have heq : (fun k ↦ -(-C * mbar k) / C) = mbar := by
    ext k; have hCne : C ≠ 0 := hC.ne'; field_simp [hCne]
  rwa [heq]

/-- For symmetric matrices `A k`, the control LMI `lmiMatrix C A m ≤ 0` holds if and only if
`C * (v ⬝ᵥ v) + ∑ k, m k * (v ⬝ᵥ (A k *ᵥ v)) ≤ 0` for every vector `v`. -/
theorem lmiMatrix_le_zero_iff_dotProduct {d n : ℕ} {C : ℝ}
    {A : Fin d → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian) (m : Fin d → ℝ) :
    lmiMatrix C A m ≤ 0 ↔
      ∀ v : Fin n → ℝ, C * (v ⬝ᵥ v) + ∑ k, m k * (v ⬝ᵥ (A k *ᵥ v)) ≤ 0 := by
  have hH : (-lmiMatrix C A m).IsHermitian := (lmiMatrix_isHermitian C hA m).neg
  rw [Matrix.le_iff, zero_sub, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v ↦ ?_, fun hle ↦ ⟨hH, fun v ↦ ?_⟩⟩
  · have hv := hpos v
    simpa only [star_trivial, lmiMatrix_def, Matrix.neg_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_neg, dotProduct_add,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, Left.nonneg_neg_iff] using hv
  · simpa only [star_trivial, lmiMatrix_def, Matrix.neg_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_neg, dotProduct_add,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, Left.nonneg_neg_iff] using hle v

/-- A scalar potential `μ` is a feasible Lyapunov potential on `Ω` with constant `C` for flux
Jacobians `A` if `0 < C` and the control LMI holds pointwise on `Ω` with `m_k(x) = ∂_{x_k} μ(x)`.
-/
def IsFeasibleLyapunovPotential {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ Ω, lmiMatrix C (fun k ↦ A k x) (fun k ↦ coordDeriv μ k x) ≤ 0

@[simp, grind =]
lemma isFeasibleLyapunovPotential_iff {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} {μ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFeasibleLyapunovPotential Ω A C μ ↔
      0 < C ∧ ∀ x ∈ Ω, lmiMatrix C (fun k ↦ A k x) (fun k ↦ coordDeriv μ k x) ≤ 0 := Iff.rfl

/-- If `μbar` is differentiable on `Ω` and its gradient solves the normalized LMI on `Ω`, then
for any `C > 0` the rescaled function `x ↦ -C * μbar x` is a feasible Lyapunov potential on `Ω`.
-/
theorem isFeasibleLyapunovPotential_of_normalized {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} {μbar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : 0 < C) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ μbar x)
    (hLMI : ∀ x ∈ Ω,
      0 ≤ lmiMatrixNormalized (fun k ↦ A k x) (fun k ↦ coordDeriv μbar k x)) :
    IsFeasibleLyapunovPotential Ω A C (fun x ↦ -C * μbar x) := by
  refine ⟨hC, fun x hx ↦ ?_⟩
  have hgrad : (fun k ↦ coordDeriv (fun y ↦ -C * μbar y) k x) =
      fun k ↦ -C * coordDeriv μbar k x :=
    funext fun k ↦ coordDeriv_const_mul (-C) (hdiff x hx) k
  rw [hgrad]
  exact lmiMatrix_le_zero_of_normalized hC (hLMI x hx)

/-- For constant coefficient matrices `A` and a solution `(C, m)` of the control LMI with `C > 0`,
the linear function `x ↦ ∑ j, m j * x j` is a feasible Lyapunov potential on any domain `Ω`. -/
theorem isFeasibleLyapunovPotential_linear {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {A : Fin d → Matrix (Fin n) (Fin n) ℝ} {C : ℝ} {m : Fin d → ℝ}
    (hC : 0 < C) (hLMI : lmiMatrix C A m ≤ 0) :
    IsFeasibleLyapunovPotential Ω (fun k _ ↦ A k) C (fun x ↦ ∑ j, m j * x j) :=
  ⟨hC, fun _ _ ↦ by simpa only [coordDeriv_linear_sum] using hLMI⟩

/-! ### Remainder matrix and combined LMI -/

/-- The symmetric remainder matrix `R(x) = ∑ k, ∂_{x_k} A^(k)(x) - 2 B^{sym}(x)`. -/
noncomputable def remainderMatrix {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ k, coordDeriv (A k) k x) - (2 : ℝ) • symPart (B x)

lemma remainderMatrix_def {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    remainderMatrix A B x = (∑ k, coordDeriv (A k) k x) - (2 : ℝ) • symPart (B x) := rfl

/-- The combined LMI matrix incorporating the remainder matrix:
`C • 1 + remainderMatrix A B x + ∑ k, m k • A k x`. -/
noncomputable def lmiMatrixWithRemainder {d n : ℕ} (C : ℝ)
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (m : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  C • (1 : Matrix (Fin n) (Fin n) ℝ) + remainderMatrix A B x + ∑ k, m k • A k x

lemma lmiMatrixWithRemainder_def {d n : ℕ} (C : ℝ)
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (m : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lmiMatrixWithRemainder C A B m x =
      C • (1 : Matrix (Fin n) (Fin n) ℝ) + remainderMatrix A B x + ∑ k, m k • A k x := rfl

/-- The remainder matrix is symmetric when each `A k` is everywhere symmetric and differentiable
at `x`. -/
theorem remainderMatrix_isHermitian {d n : ℕ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ k y, (A k y).IsHermitian) (hdiff : ∀ k, DifferentiableAt ℝ (A k) x) :
    (remainderMatrix A B x).IsHermitian := by
  rw [remainderMatrix_def]
  refine Matrix.IsHermitian.sub ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (coordDeriv_isHermitian (hA k) (hdiff k) k).eq
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (symPart_isHermitian (B x)).eq]

/-- Quadratic-form expansion of the remainder matrix: replacing `B^{sym}` by `B` leaves the
quadratic form unchanged. -/
theorem dotProduct_mulVec_remainderMatrix {d n : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ) :
    w ⬝ᵥ (remainderMatrix A B x *ᵥ w) =
      (∑ k, w ⬝ᵥ (coordDeriv (A k) k x *ᵥ w)) - 2 * (w ⬝ᵥ (B x *ᵥ w)) := by
  rw [remainderMatrix_def, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sum, dotProduct_smul, dotProduct_mulVec_symPart, smul_eq_mul]

/-- The combined LMI `lmiMatrixWithRemainder C A B m x ≤ 0` yields the pointwise negative
quadratic-form bound needed for the volume integral estimate. -/
theorem dotProduct_mulVec_le_neg_of_lmiMatrixWithRemainder {d n : ℕ} {C : ℝ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {m : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hLMI : lmiMatrixWithRemainder C A B m x ≤ 0) (w : Fin n → ℝ) :
    (∑ k, m k * (w ⬝ᵥ (A k x *ᵥ w))) + (∑ k, w ⬝ᵥ (coordDeriv (A k) k x *ᵥ w)) -
        2 * (w ⬝ᵥ (B x *ᵥ w)) ≤ -C * (w ⬝ᵥ w) := by
  have hpos : 0 ≤ star w ⬝ᵥ ((-lmiMatrixWithRemainder C A B m x) *ᵥ w) := by
    rw [Matrix.le_iff, zero_sub] at hLMI
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hLMI).2 w
  simp only [star_trivial, lmiMatrixWithRemainder_def, Matrix.neg_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_neg, dotProduct_add,
    dotProduct_smul, dotProduct_sum, smul_eq_mul, dotProduct_mulVec_remainderMatrix,
    Left.nonneg_neg_iff] at hpos
  linarith

/-- Combining the source/remainder bound `wᵀ R(x) w ≤ C_B (wᵀ w)` with the control LMI
`lmiMatrix C_A (fun k ↦ A k x) m ≤ 0` gives `lmiMatrixWithRemainder (C_A - C_B) A B m x ≤ 0`. -/
theorem lmiMatrixWithRemainder_le_zero_of_source_est {d n : ℕ} {C_A C_B : ℝ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {m : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ k y, (A k y).IsHermitian) (hdiff : ∀ k, DifferentiableAt ℝ (A k) x)
    (hrem : ∀ w : Fin n → ℝ, w ⬝ᵥ (remainderMatrix A B x *ᵥ w) ≤ C_B * (w ⬝ᵥ w))
    (hLMI : lmiMatrix C_A (fun k ↦ A k x) m ≤ 0) :
    lmiMatrixWithRemainder (C_A - C_B) A B m x ≤ 0 := by
  have hRemLe : remainderMatrix A B x - C_B • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_sub, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · refine Matrix.IsHermitian.sub ?_ (remainderMatrix_isHermitian B hA hdiff)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hrem w
  have hdecomp : lmiMatrixWithRemainder (C_A - C_B) A B m x =
      lmiMatrix C_A (fun k ↦ A k x) m +
        (remainderMatrix A B x - C_B • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [lmiMatrixWithRemainder_def, lmiMatrix_def, sub_smul]; abel
  rw [hdecomp]
  simpa using add_le_add hLMI hRemLe

/-! ### Linearization of general nonlinear hyperbolic systems -/

/-- The linearized source Jacobian `B(x) = ∂_u F(x, Ubar(x), ∇Ubar(x))` of a nonlinear flux
`F` at a reference profile `Ubar`. -/
noncomputable def linearizedSource {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun u ↦ F x u (fun j ↦ coordDeriv Ubar j x)) (Ubar x) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

lemma linearizedSource_def {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearizedSource F Ubar x =
      LinearMap.toMatrix'
        (fderiv ℝ (fun u ↦ F x u (fun j ↦ coordDeriv Ubar j x)) (Ubar x) :
          (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl

/-- The `k`-th linearized flux Jacobian `A^(k)(x) = ∂_{p_k} F(x, Ubar(x), ∇Ubar(x))` of a
nonlinear flux `F` at a reference profile `Ubar`. -/
noncomputable def linearizedFluxJacobian {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ
      (fun pk ↦ F x (Ubar x) (Function.update (fun j ↦ coordDeriv Ubar j x) k pk))
      (coordDeriv Ubar k x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

lemma linearizedFluxJacobian_def {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    linearizedFluxJacobian F Ubar k x =
      LinearMap.toMatrix'
        (fderiv ℝ
          (fun pk ↦ F x (Ubar x) (Function.update (fun j ↦ coordDeriv Ubar j x) k pk))
          (coordDeriv Ubar k x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl

/-- The continuous linear map `(w, dw) ↦ B(x) w + ∑ k, A^(k)(x) dw_k` formed by the linearized
source and flux Jacobians of `F` at `Ubar`. -/
noncomputable def linearizedFluxMap {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((Fin n → ℝ) × (Fin d → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.toLin' (linearizedSource F Ubar x)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin d → Fin n → ℝ)) +
    ∑ k : Fin d,
      (Matrix.toLin' (linearizedFluxJacobian F Ubar k x)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin n → ℝ) k).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin d → Fin n → ℝ)))

@[simp, grind =]
lemma linearizedFluxMap_apply {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (h : (Fin n → ℝ) × (Fin d → Fin n → ℝ)) :
    linearizedFluxMap F Ubar x h =
      linearizedSource F Ubar x *ᵥ h.1 + ∑ k, linearizedFluxJacobian F Ubar k x *ᵥ h.2 k := by
  simp [linearizedFluxMap, sum_apply, Matrix.toLin'_apply]

/-- When `(u, p) ↦ F x u p` is Fréchet differentiable at `(Ubar x, ∇Ubar x)`, its Fréchet
derivative is given by `linearizedFluxMap F Ubar x`. -/
theorem hasFDerivAt_nonlinearFlux_at_steadyState {d n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ (Function.uncurry (F x))
      (Ubar x, fun j ↦ coordDeriv Ubar j x)) :
    HasFDerivAt (Function.uncurry (F x)) (linearizedFluxMap F Ubar x)
      (Ubar x, fun j ↦ coordDeriv Ubar j x) := by
  let p0 : Fin d → Fin n → ℝ := fun j ↦ coordDeriv Ubar j x
  let L : ((Fin n → ℝ) × (Fin d → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    fderiv ℝ (Function.uncurry (F x)) (Ubar x, p0)
  have hL : HasFDerivAt (Function.uncurry (F x)) L (Ubar x, p0) := hF.hasFDerivAt
  have hsrc : ∀ w : Fin n → ℝ, linearizedSource F Ubar x *ᵥ w = L (w, 0) := by
    intro w
    have hin : HasFDerivAt (fun u : Fin n → ℝ ↦ (u, p0))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin d → Fin n → ℝ)))
        (Ubar x) :=
      (hasFDerivAt_id (Ubar x)).prodMk (hasFDerivAt_const p0 (Ubar x))
    have hcomp : HasFDerivAt (Function.uncurry (F x) ∘ fun u ↦ (u, p0))
        (L.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) (Ubar x) :=
      hL.comp (Ubar x) hin
    rw [linearizedSource_def, LinearMap.toMatrix'_mulVec]
    change fderiv ℝ (Function.uncurry (F x) ∘ fun u ↦ (u, p0)) (Ubar x) w = L (w, 0)
    rw [hcomp.fderiv]; simp
  have hflux : ∀ (k : Fin d) (v : Fin n → ℝ),
      linearizedFluxJacobian F Ubar k x *ᵥ v = L (0, Pi.single k v) := by
    intro k v
    let sk : (Fin n → ℝ) →L[ℝ] (Fin d → Fin n → ℝ) :=
      (LinearMap.single ℝ (fun _ : Fin d ↦ Fin n → ℝ) k).toContinuousLinearMap
    have hupd : (fun pk : Fin n → ℝ ↦ Function.update p0 k pk) =
        fun pk ↦ (p0 - Pi.single k (p0 k)) + sk pk := by
      ext pk j i
      by_cases hjk : j = k
      · subst hjk; simp [sk, Pi.single_eq_same]
      · simp [sk, Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]
    have hupd_deriv : HasFDerivAt (fun pk : Fin n → ℝ ↦ Function.update p0 k pk) sk (p0 k) := by
      rw [hupd]
      simpa using (hasFDerivAt_const (p0 - Pi.single k (p0 k)) (p0 k)).add sk.hasFDerivAt
    have hin : HasFDerivAt (fun pk : Fin n → ℝ ↦ (Ubar x, Function.update p0 k pk))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod sk) (p0 k) :=
      (hasFDerivAt_const (Ubar x) (p0 k)).prodMk hupd_deriv
    have h0 : (Ubar x, Function.update p0 k (p0 k)) = (Ubar x, p0) := by
      simp [Function.update_eq_self]
    have hcomp : HasFDerivAt
        (Function.uncurry (F x) ∘ fun pk ↦ (Ubar x, Function.update p0 k pk))
        (L.comp ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod sk)) (p0 k) :=
      (h0.symm ▸ hL).comp (p0 k) hin
    rw [linearizedFluxJacobian_def, LinearMap.toMatrix'_mulVec]
    change fderiv ℝ (Function.uncurry (F x) ∘ fun pk ↦ (Ubar x, Function.update p0 k pk))
      (p0 k) v = L (0, Pi.single k v)
    rw [hcomp.fderiv]; simp [sk]
  have hEq : linearizedFluxMap F Ubar x = L := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    rw [linearizedFluxMap_apply, hsrc h.1]
    simp_rw [hflux]
    have hdecomp : h = (h.1, (0 : Fin d → Fin n → ℝ)) +
        ∑ k : Fin d, ((0 : Fin n → ℝ), Pi.single k (h.2 k)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      ext j i; simp [Prod.snd_sum, Pi.single_apply]
    conv_rhs => rw [hdecomp]
    rw [map_add, map_sum]
  rwa [hEq]

/-- At a steady state `F x (Ubar x) (∇Ubar x) = 0`, the nonlinear flux admits the first-order
linearization `F(x, Ubar + w, ∇Ubar + dw) - (B(x) w + ∑_k A^(k)(x) dw_k) = o(‖(w, dw)‖)` as
`(w, dw) → 0`. -/
theorem isLittleO_linearization_of_steadyState {d n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {Ubar : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ (Function.uncurry (F x))
      (Ubar x, fun j ↦ coordDeriv Ubar j x))
    (hsteady : F x (Ubar x) (fun j ↦ coordDeriv Ubar j x) = 0) :
    (fun h : (Fin n → ℝ) × (Fin d → Fin n → ℝ) ↦
      F x (Ubar x + h.1) ((fun j ↦ coordDeriv Ubar j x) + h.2) -
        (linearizedSource F Ubar x *ᵥ h.1 +
          ∑ k, linearizedFluxJacobian F Ubar k x *ᵥ h.2 k)) =o[nhds 0]
      (fun h : (Fin n → ℝ) × (Fin d → Fin n → ℝ) ↦ h) := by
  have hderiv := hasFDerivAt_nonlinearFlux_at_steadyState hF
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hderiv
  refine ho.congr_left fun h ↦ ?_
  simp [Function.uncurry, hsteady]

end

end Papers.arxiv_2303_05598
