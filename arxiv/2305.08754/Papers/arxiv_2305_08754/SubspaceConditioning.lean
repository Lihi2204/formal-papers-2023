module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2305_08754.TriangularArraySLLN
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # Matrix Subspace Projections, Multivariate Stein's Lemma, and Orthogonal-Basis Vanishing
Column-space projections, Frobenius projection onto two-sided affine constraint sets, a Rademacher
counterexample separating conditioning from affine projection, multivariate Gaussian Stein's
lemmas, and $L^2$, sample-path, and a.s. orthogonal-basis projection vanishing for Dang Qua Nguyen
and Taejoon Kim (`arXiv:2305.08754v4`), proved under standard Lean axioms.
## Main declarations
* `colProj`, `colProjPerp`, `affineConstraintSet`, `affineMatrixProj`, `frobeniusSq`,
  `eq_affineMatrixProj_of_mem_of_forall_frobeniusSq_le`, `identDistrib_affineMatrixProj`,
  `exists_rademacher_cond_ne_affineMatrixProj`, `stein_lemma_multivariateGaussian`,
  `covariance_bivariate_gaussianReal`, `stein_lemma_amp_onsager`, `orthBasisProj`,
  `vecInner_orthBasisProj_self`, `ae_tendsto_vecInner_orthBasisProj_self_zero`,
  `ae_tendsto_vecInner_orthBasisProj_self_zero_id`,
  `exists_finiteVariance_not_ae_tendsto_vecInner_orthBasisProj_self_zero`.
## Source correspondence and formalization notes
* Sec. II.B (`Prem.tex` ll. 74–105, Prop. 3 `\label{ps4}`) & App. C
  (`Appendix.tex` ll. 9–14) ↔ `colProj`–`exists_rademacher_cond_ne_affineMatrixProj` (discrepancy:
  `\eqref{eq:Adistribution}` holds for `affineMatrixProj`, not i.i.d. Rademacher conditioning).
* Sec. IV (`Proof2Steps.tex` ll. 112–113) & App. F, Lemma 2 (`Appendix.tex` ll. 44–47) ↔
  `integral_mul_comp_scale_eq_sq_mul_integral_deriv_gaussianReal`–`stein_lemma_amp_onsager`;
  App. F, Prop. 7 (ll. 62–70) ↔ `orthBasisProj`–`ae_tendsto_vecInner_orthBasisProj_self_zero_id`
  and `exists_finiteVariance_not_ae_tendsto_vecInner_orthBasisProj_self_zero` (discrepancy: literal
  a.s. convergence fails under finite variance alone without `(2+κ)`-moments). -/
@[expose] public section
namespace Papers.arxiv_2305_08754
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal Topology
/-! ### Part A: Matrix Subspace Projections, Frobenius Projection, and Counterexample -/
section ColProj
variable {n t : ℕ}
/-- Column-space projection `H * (Hᵀ * H)⁻¹ * Hᵀ`. -/
noncomputable def colProj (H : Matrix (Fin n) (Fin t) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H * (Hᵀ * H)⁻¹ * Hᵀ
/-- Defining formula for `colProj`. -/
theorem colProj_def (H : Matrix (Fin n) (Fin t) ℝ) : colProj H = H * (Hᵀ * H)⁻¹ * Hᵀ := rfl
/-- Orthogonal complement projection `1 - colProj H`. -/
noncomputable def colProjPerp (H : Matrix (Fin n) (Fin t) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - colProj H
/-- Defining formula for `colProjPerp`. -/
theorem colProjPerp_def (H : Matrix (Fin n) (Fin t) ℝ) : colProjPerp H = 1 - colProj H := rfl
/-- `colProj H` is symmetric. -/
@[simp, grind =] theorem transpose_colProj (H : Matrix (Fin n) (Fin t) ℝ) :
    (colProj H)ᵀ = colProj H := by
  have hsymm : (Hᵀ * H)ᵀ = Hᵀ * H := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [colProj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc]
/-- `colProjPerp H` is symmetric. -/
@[simp, grind =] theorem transpose_colProjPerp (H : Matrix (Fin n) (Fin t) ℝ) :
    (colProjPerp H)ᵀ = colProjPerp H := by
  rw [colProjPerp, Matrix.transpose_sub, Matrix.transpose_one, transpose_colProj]
section GramUnit
variable {H : Matrix (Fin n) (Fin t) ℝ}
/-- Right absorption `colProj H * H = H` under Gram invertibility. -/
theorem colProj_mul_self_matrix (hH : IsUnit (Hᵀ * H).det) : colProj H * H = H := by
  rw [colProj, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH, Matrix.mul_one]
/-- Left absorption `Hᵀ * colProj H = Hᵀ` under Gram invertibility. -/
theorem transpose_mul_colProj (hH : IsUnit (Hᵀ * H).det) : Hᵀ * colProj H = Hᵀ := by
  calc Hᵀ * colProj H = ((Hᵀ * H) * (Hᵀ * H)⁻¹) * Hᵀ := by simp [colProj, Matrix.mul_assoc]
    _ = Hᵀ := by rw [Matrix.mul_nonsing_inv _ hH, Matrix.one_mul]
/-- Idempotence `colProj H * colProj H = colProj H` under Gram invertibility. -/
theorem colProj_mul_colProj (hH : IsUnit (Hᵀ * H).det) : colProj H * colProj H = colProj H := by
  nth_rw 2 [colProj]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, colProj_mul_self_matrix hH, colProj]
/-- Right annihilation `colProjPerp H * H = 0` under Gram invertibility. -/
theorem colProjPerp_mul_self_matrix (hH : IsUnit (Hᵀ * H).det) : colProjPerp H * H = 0 := by
  rw [colProjPerp, Matrix.sub_mul, Matrix.one_mul, colProj_mul_self_matrix hH, sub_self]
/-- Left annihilation `Hᵀ * colProjPerp H = 0` under Gram invertibility. -/
theorem transpose_mul_colProjPerp (hH : IsUnit (Hᵀ * H).det) : Hᵀ * colProjPerp H = 0 := by
  rw [colProjPerp, Matrix.mul_sub, Matrix.mul_one, transpose_mul_colProj hH, sub_self]
/-- Idempotence `colProjPerp H * colProjPerp H = colProjPerp H` under Gram invertibility. -/
theorem colProjPerp_mul_colProjPerp (hH : IsUnit (Hᵀ * H).det) :
    colProjPerp H * colProjPerp H = colProjPerp H := by
  simp [colProjPerp, sub_mul, mul_sub, colProj_mul_colProj hH]
end GramUnit
end ColProj
/-- Two-sided matrix subspace decomposition of `A` along `M` and `Q`. -/
theorem matrix_subspace_decomposition {n N t₁ t₂ : ℕ} (M : Matrix (Fin n) (Fin t₁) ℝ)
    (Q : Matrix (Fin N) (Fin t₂) ℝ) (A : Matrix (Fin n) (Fin N) ℝ) :
    A = colProjPerp M * A * colProjPerp Q + A * colProj Q +
      colProj M * A - colProj M * A * colProj Q := by
  simp only [colProjPerp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
section ExplicitAffine
variable {n N t₁ t₂ : ℕ} (M : Matrix (Fin n) (Fin t₁) ℝ) (Q : Matrix (Fin N) (Fin t₂) ℝ)
  (X : Matrix (Fin N) (Fin t₁) ℝ) (Y : Matrix (Fin n) (Fin t₂) ℝ)
/-- Two-sided affine constraint set $\mathcal{P}_{\mathbf{X}, \mathbf{Y}}$. -/
def affineConstraintSet : Set (Matrix (Fin n) (Fin N) ℝ) := {A | Aᵀ * M = X ∧ A * Q = Y}
/-- Defining formula for `affineConstraintSet`. -/
theorem affineConstraintSet_def :
    affineConstraintSet M Q X Y = {A | Aᵀ * M = X ∧ A * Q = Y} := rfl
/-- Membership characterization for `affineConstraintSet`. -/
@[simp, grind =] theorem mem_affineConstraintSet_iff (A : Matrix (Fin n) (Fin N) ℝ) :
    A ∈ affineConstraintSet M Q X Y ↔ Aᵀ * M = X ∧ A * Q = Y := Iff.rfl
/-- Affine offset matrix $\mathbf{B}$ for projection onto `affineConstraintSet M Q X Y`. -/
noncomputable def affineMatrixOffset : Matrix (Fin n) (Fin N) ℝ :=
  Y * (Qᵀ * Q)⁻¹ * Qᵀ + M * (Mᵀ * M)⁻¹ * Xᵀ - M * (Mᵀ * M)⁻¹ * Xᵀ * Q * (Qᵀ * Q)⁻¹ * Qᵀ
/-- Defining formula for `affineMatrixOffset`. -/
theorem affineMatrixOffset_def : affineMatrixOffset M Q X Y =
    Y * (Qᵀ * Q)⁻¹ * Qᵀ + M * (Mᵀ * M)⁻¹ * Xᵀ - M * (Mᵀ * M)⁻¹ * Xᵀ * Q * (Qᵀ * Q)⁻¹ * Qᵀ := rfl
/-- Frobenius orthogonal projection onto `affineConstraintSet M Q X Y`. -/
noncomputable def affineMatrixProj (A : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  colProjPerp M * A * colProjPerp Q + affineMatrixOffset M Q X Y
/-- Defining formula for `affineMatrixProj`. -/
theorem affineMatrixProj_def (A : Matrix (Fin n) (Fin N) ℝ) : affineMatrixProj M Q X Y A =
    colProjPerp M * A * colProjPerp Q + affineMatrixOffset M Q X Y := rfl
/-- `affineMatrixProj M Q X Y` is continuous on `Matrix (Fin n) (Fin N) ℝ`. -/
theorem continuous_affineMatrixProj : Continuous (affineMatrixProj M Q X Y) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const
end ExplicitAffine
/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \mathrm{tr}(\mathbf{A}^* \mathbf{A})$. -/
def frobeniusSq {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) : ℝ := Matrix.trace (Aᵀ * A)
/-- Defining formula for `frobeniusSq`. -/
theorem frobeniusSq_def {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) :
    frobeniusSq A = Matrix.trace (Aᵀ * A) := rfl
/-- Entrywise sum-of-squares formula $\|\mathbf{A}\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
theorem frobeniusSq_eq_sum_sq {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) :
    frobeniusSq A = ∑ i : Fin n, ∑ j : Fin N, (A i j) ^ 2 := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq]; exact Finset.sum_comm
/-- `frobeniusSq A` is nonnegative. -/
@[simp] theorem frobeniusSq_nonneg {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) : 0 ≤ frobeniusSq A :=
  frobeniusSq_eq_sum_sq A ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `frobeniusSq A = 0` if and only if `A = 0`. -/
@[simp] theorem frobeniusSq_eq_zero_iff {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℝ} :
    frobeniusSq A = 0 ↔ A = 0 := by
  rw [frobeniusSq_eq_sum_sq]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)).mp h
  ext i j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (A i j)
    ).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j))
section ImplicitAffine
variable {n N t₁ t₂ : ℕ} {M : Matrix (Fin n) (Fin t₁) ℝ} {Q : Matrix (Fin N) (Fin t₂) ℝ}
  {X : Matrix (Fin N) (Fin t₁) ℝ} {Y : Matrix (Fin n) (Fin t₂) ℝ}
/-- `affineMatrixProj` fixes every matrix in `affineConstraintSet M Q X Y`. -/
theorem affineMatrixProj_eq_self_of_mem {A : Matrix (Fin n) (Fin N) ℝ}
    (hA : A ∈ affineConstraintSet M Q X Y) : affineMatrixProj M Q X Y A = A := by
  have hXt : Xᵀ = Mᵀ * A := by rw [← hA.1, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hB : affineMatrixOffset M Q X Y =
      A * colProj Q + colProj M * A - colProj M * A * colProj Q := by
    simp only [affineMatrixOffset, ← hA.2, hXt, colProj, Matrix.mul_assoc]
  rw [affineMatrixProj, hB, ← add_sub_assoc, ← add_assoc, ← matrix_subspace_decomposition M Q A]
/-- Under Gram invertibility and `Mᵀ * Y = Xᵀ * Q`, `affineMatrixProj` lands in the set. -/
theorem affineMatrixProj_mem_affineConstraintSet (hM : IsUnit (Mᵀ * M).det)
    (hQ : IsUnit (Qᵀ * Q).det) (hcompat : Mᵀ * Y = Xᵀ * Q) (A : Matrix (Fin n) (Fin N) ℝ) :
    affineMatrixProj M Q X Y A ∈ affineConstraintSet M Q X Y := by
  have hMinv := Matrix.mul_nonsing_inv _ hM; have hQinv := Matrix.nonsing_inv_mul _ hQ
  refine ⟨?_, ?_⟩
  · have hMp : Mᵀ * affineMatrixProj M Q X Y A = Xᵀ := by
      have h1 : Mᵀ * (colProjPerp M * A * colProjPerp Q) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_mul_colProjPerp hM, Matrix.zero_mul,
          Matrix.zero_mul]
      rw [affineMatrixProj, affineMatrixOffset, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add,
        h1]; simp only [← Matrix.mul_assoc, hcompat, hMinv, Matrix.one_mul]; abel
    calc (affineMatrixProj M Q X Y A)ᵀ * M = (Mᵀ * affineMatrixProj M Q X Y A)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = X := by rw [hMp, Matrix.transpose_transpose]
  · have h1 : (colProjPerp M * A * colProjPerp Q) * Q = 0 := by
      rw [Matrix.mul_assoc, colProjPerp_mul_self_matrix hQ, Matrix.mul_zero]
    rw [affineMatrixProj, affineMatrixOffset, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul, h1]
    simp only [Matrix.mul_assoc, hQinv, Matrix.mul_one]; abel
/-- Frobenius orthogonality of `A - affineMatrixProj M Q X Y A` to tangent matrices `D`. -/
theorem trace_transpose_sub_affineMatrixProj_mul_eq_zero (A : Matrix (Fin n) (Fin N) ℝ)
    {D : Matrix (Fin n) (Fin N) ℝ} (hDM : Dᵀ * M = 0) (hDQ : D * Q = 0) :
    Matrix.trace ((A - affineMatrixProj M Q X Y A)ᵀ * D) = 0 := by
  have hMtD : Mᵀ * D = 0 := by simpa using congrArg Matrix.transpose hDM
  have hleft (R : Matrix (Fin t₁) (Fin N) ℝ) : Matrix.trace ((M * R)ᵀ * D) = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hMtD, Matrix.mul_zero, Matrix.trace_zero]
  have hright (L : Matrix (Fin n) (Fin t₂) ℝ) : Matrix.trace ((L * Qᵀ)ᵀ * D) = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.trace_mul_comm Q (Lᵀ * D), Matrix.mul_assoc, hDQ, Matrix.mul_zero, Matrix.trace_zero]
  let R : Matrix (Fin t₁) (Fin N) ℝ := (Mᵀ * M)⁻¹ * Mᵀ * A - (Mᵀ * M)⁻¹ * Mᵀ * A * colProj Q -
    (Mᵀ * M)⁻¹ * Xᵀ + (Mᵀ * M)⁻¹ * Xᵀ * Q * (Qᵀ * Q)⁻¹ * Qᵀ
  let L : Matrix (Fin n) (Fin t₂) ℝ := A * Q * (Qᵀ * Q)⁻¹ - Y * (Qᵀ * Q)⁻¹
  have hdecomp : A - affineMatrixProj M Q X Y A = M * R + L * Qᵀ := by
    have hA := matrix_subspace_decomposition M Q A; dsimp only [R, L]
    conv_lhs => enter [1]; rw [hA]
    simp only [affineMatrixProj, affineMatrixOffset, colProj, Matrix.mul_add, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hdecomp, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, hleft R, hright L]
  exact add_zero 0
/-- Pythagorean Frobenius-norm identity for `affineMatrixProj`. -/
theorem frobeniusSq_sub_eq_add_frobeniusSq_affineMatrixProj (hM : IsUnit (Mᵀ * M).det)
    (hQ : IsUnit (Qᵀ * Q).det) (hcompat : Mᵀ * Y = Xᵀ * Q) (A : Matrix (Fin n) (Fin N) ℝ)
    {C : Matrix (Fin n) (Fin N) ℝ} (hC : C ∈ affineConstraintSet M Q X Y) :
    frobeniusSq (A - C) = frobeniusSq (A - affineMatrixProj M Q X Y A) +
      frobeniusSq (affineMatrixProj M Q X Y A - C) := by
  let P := affineMatrixProj M Q X Y A
  rcases affineMatrixProj_mem_affineConstraintSet hM hQ hcompat A with ⟨hPM, hPQ⟩
  have hDM : (P - C)ᵀ * M = 0 := by rw [Matrix.transpose_sub, Matrix.sub_mul, hPM, hC.1, sub_self]
  have hDQ : (P - C) * Q = 0 := by rw [Matrix.sub_mul, hPQ, hC.2, sub_self]
  have horth₁ := trace_transpose_sub_affineMatrixProj_mul_eq_zero (X := X) (Y := Y) A hDM hDQ
  have horth₂ : Matrix.trace ((P - C)ᵀ * (A - P)) = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, horth₁]
  calc frobeniusSq (A - C) = Matrix.trace (((A - P) + (P - C))ᵀ * ((A - P) + (P - C))) := by
        rw [frobeniusSq, sub_add_sub_cancel]
    _ = frobeniusSq (A - P) + Matrix.trace ((A - P)ᵀ * (P - C)) +
          Matrix.trace ((P - C)ᵀ * (A - P)) + frobeniusSq (P - C) := by
        simp only [frobeniusSq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
          Matrix.trace_add]; abel
    _ = frobeniusSq (A - P) + frobeniusSq (P - C) := by rw [horth₁, horth₂]; ring
/-- Unique Frobenius-minimizer characterization of `affineMatrixProj`. -/
theorem eq_affineMatrixProj_of_mem_of_forall_frobeniusSq_le (hM : IsUnit (Mᵀ * M).det)
    (hQ : IsUnit (Qᵀ * Q).det) (hcompat : Mᵀ * Y = Xᵀ * Q) {A P₀ : Matrix (Fin n) (Fin N) ℝ}
    (hP₀ : P₀ ∈ affineConstraintSet M Q X Y)
    (hle : ∀ C ∈ affineConstraintSet M Q X Y, frobeniusSq (A - P₀) ≤ frobeniusSq (A - C)) :
    P₀ = affineMatrixProj M Q X Y A := by
  have h0 : frobeniusSq (affineMatrixProj M Q X Y A - P₀) = 0 := by
    linarith [hle _ (affineMatrixProj_mem_affineConstraintSet hM hQ hcompat A),
      frobeniusSq_sub_eq_add_frobeniusSq_affineMatrixProj hM hQ hcompat A hP₀,
      frobeniusSq_nonneg (affineMatrixProj M Q X Y A - P₀)]
  exact (sub_eq_zero.mp (frobeniusSq_eq_zero_iff.mp h0)).symm
end ImplicitAffine
section AffineDist
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} {n N t₁ t₂ : ℕ} (M : Matrix (Fin n) (Fin t₁) ℝ)
  (Q : Matrix (Fin N) (Fin t₂) ℝ) (X : Matrix (Fin N) (Fin t₁) ℝ)
  (Y : Matrix (Fin n) (Fin t₂) ℝ) {A : Ω₁ → Matrix (Fin n) (Fin N) ℝ}
  {A_tilde : Ω₂ → Matrix (Fin n) (Fin N) ℝ}
/-- Distributional invariance of `affineMatrixProj` when `IdentDistrib A A_tilde P₁ P₂`. -/
theorem identDistrib_affineMatrixProj (h : IdentDistrib A A_tilde P₁ P₂) :
    IdentDistrib (fun ω ↦ affineMatrixProj M Q X Y (A ω))
      (fun ω ↦ colProjPerp M * A_tilde ω * colProjPerp Q + affineMatrixOffset M Q X Y) P₁ P₂ :=
  h.comp (continuous_affineMatrixProj M Q X Y).measurable
/-- Expectation identity for measurable functions composed with `affineMatrixProj`. -/
theorem integral_comp_affineMatrixProj_eq (h : IdentDistrib A A_tilde P₁ P₂)
    {ψ : Matrix (Fin n) (Fin N) ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ ω, ψ (affineMatrixProj M Q X Y (A ω)) ∂P₁ =
      ∫ ω, ψ (colProjPerp M * A_tilde ω * colProjPerp Q + affineMatrixOffset M Q X Y) ∂P₂ :=
  ((identDistrib_affineMatrixProj M Q X Y h).comp hψ).integral_eq
end AffineDist
/-- Rademacher ensemble counterexample separating conditioning from `affineMatrixProj`. -/
theorem exists_rademacher_cond_ne_affineMatrixProj :
    let P : Measure (Fin 1 × Fin 2 → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let A : (Fin 1 × Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
    ∃ (M : Matrix (Fin 1) (Fin 0) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ) (X : Matrix (Fin 2) (Fin 0) ℝ)
      (Y : Matrix (Fin 1) (Fin 1) ℝ), IsUnit (Mᵀ * M).det ∧ IsUnit (Qᵀ * Q).det ∧
      Mᵀ * Y = Xᵀ * Q ∧ P {ω | A ω ∈ affineConstraintSet M Q X Y} ≠ 0 ∧
      (∀ᵐ ω ∂P, A ω ∈ affineConstraintSet M Q X Y → A ω * colProjPerp Q = 0) ∧
      P {ω | A ω * colProjPerp Q ≠ 0} ≠ 0 ∧
      (P[|{ω | A ω ∈ affineConstraintSet M Q X Y}]).map A ≠
        P.map (fun ω ↦ affineMatrixProj M Q X Y (A ω)) := by
  intro P A; let M : Matrix (Fin 1) (Fin 0) ℝ := 0; let X : Matrix (Fin 2) (Fin 0) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hQ : IsUnit (Qᵀ * Q).det := by
    rw [Matrix.det_fin_one, show (Qᵀ * Q) 0 0 = 2 by simp [Q, Matrix.mul_apply]]; norm_num
  have hmass (ω₀ : Fin 1 × Fin 2 → ℝ) (hpm : ∀ p, ω₀ p = -1 ∨ ω₀ p = 1) : P {ω₀} ≠ 0 := by
    rw [Measure.pi_singleton]; exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by simp [hpm p]
  have hω₁_mem : A (fun _ ↦ 1) ∈ affineConstraintSet M Q X Y := ⟨by ext _ j; exact Fin.elim0 j,
    by ext i j; fin_cases i; fin_cases j; simp [A, Q, Y, Matrix.mul_apply]⟩
  have hS_ne : P {ω | A ω ∈ affineConstraintSet M Q X Y} ≠ 0 := fun h0 ↦ hmass (fun _ ↦ 1)
    (fun _ ↦ Or.inr rfl) (measure_mono_null (Set.singleton_subset_iff.mpr hω₁_mem) h0)
  have hae_rad : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = -1 ∨ x = 1 := by
    rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp
  have hae_pm : ∀ᵐ ω ∂P, ∀ p : Fin 1 × Fin 2, ω p = -1 ∨ ω p = 1 := ae_all_iff.mpr fun p ↦
    (measurePreserving_eval (fun _ : Fin 1 × Fin 2 ↦ TauCeti.Probability.rademacherMeasure) p
      ).quasiMeasurePreserving.ae hae_rad
  have hae_zero : ∀ᵐ ω ∂P, A ω ∈ affineConstraintSet M Q X Y → A ω * colProjPerp Q = 0 :=
    hae_pm.mono fun ω hpm hmem ↦ by
      have hsum : ω (0, 0) + ω (0, 1) = 2 := by
        simpa [A, Q, Y, Matrix.mul_apply] using congr_fun (congr_fun hmem.2 0) 0
      have h00 : ω (0, 0) = 1 := by
        rcases hpm (0, 0) with h | h <;> rcases hpm (0, 1) with h' | h' <;> linarith
      rw [show A ω = Qᵀ by ext i j; fin_cases i; fin_cases j <;>
        simp [A, Q, h00, show ω (0, 1) = 1 by linarith], transpose_mul_colProjPerp hQ]
  let ω₂ : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
  have hω₂_ne : A ω₂ * colProjPerp Q ≠ 0 := by
    have hAQ0 : A ω₂ * Q = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [A, ω₂, Q, Matrix.mul_apply, Fin.sum_univ_two]
    rw [colProjPerp, Matrix.mul_sub, Matrix.mul_one, colProj, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hAQ0, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    intro h0; simpa [A, ω₂] using congr_fun (congr_fun h0 0) 0
  have hperp_ne : P {ω | A ω * colProjPerp Q ≠ 0} ≠ 0 := fun h0 ↦ hmass ω₂
    (fun p ↦ by by_cases hp : p.2 = 0 <;> simp [ω₂, hp])
    (measure_mono_null (Set.singleton_subset_iff.mpr hω₂_ne) h0)
  refine ⟨M, Q, X, Y, by simp, hQ, by ext i; exact i.elim0, hS_ne, hae_zero, hperp_ne, fun h ↦ ?_⟩
  let E : Set (Matrix (Fin 1) (Fin 2) ℝ) := {B | B * colProjPerp Q ≠ 0}
  have hE_meas : MeasurableSet E := (isClosed_singleton.preimage
    (continuous_id.matrix_mul continuous_const)).isOpen_compl.measurableSet
  have hA_meas : Measurable A :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  let S : Set (Fin 1 × Fin 2 → ℝ) := {ω | A ω ∈ affineConstraintSet M Q X Y}
  have hS_meas : MeasurableSet S := (((isClosed_eq
    (continuous_id.matrix_transpose.matrix_mul continuous_const) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_mul continuous_const) continuous_const)
    ).measurableSet).preimage hA_meas
  have hcond_zero : ((P[|S]).map A) E = 0 := by
    rw [Measure.map_apply hA_meas hE_meas, cond_apply hS_meas, nonpos_iff_eq_zero.mp <|
      (measure_mono (s := S ∩ A ⁻¹' E) (t := {ω | ¬(ω ∈ S → A ω * colProjPerp Q = 0)})
        fun ω ⟨hSω, hEω⟩ h ↦ hEω (h hSω)).trans (ae_iff.mp hae_zero).le, mul_zero]
  have hproj_perp (ω) : affineMatrixProj M Q X Y (A ω) * colProjPerp Q = A ω * colProjPerp Q := by
    have hB_perp : affineMatrixOffset M Q X Y * colProjPerp Q = 0 := by
      simp only [affineMatrixOffset, M, X, Matrix.zero_mul, sub_zero, add_zero, Matrix.mul_assoc,
        transpose_mul_colProjPerp hQ, Matrix.mul_zero]
    rw [affineMatrixProj, show colProjPerp M = 1 by simp [colProjPerp, colProj, M],
      Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, colProjPerp_mul_colProjPerp hQ, hB_perp,
      add_zero]
  have hproj_meas : Measurable (fun ω ↦ affineMatrixProj M Q X Y (A ω)) :=
    (continuous_affineMatrixProj M Q X Y).measurable.comp hA_meas
  have hpush_ne : (P.map (fun ω ↦ affineMatrixProj M Q X Y (A ω))) E ≠ 0 := by
    rwa [Measure.map_apply hproj_meas hE_meas,
      show (fun ω ↦ affineMatrixProj M Q X Y (A ω)) ⁻¹' E =
        {ω | A ω * colProjPerp Q ≠ 0} by ext ω; simp [E, hproj_perp]]
  exact hpush_ne (h ▸ hcond_zero)
/-! ### Part B: Stein's Lemma (Univariate, Bivariate, Multivariate Gaussian, and AMP Onsager) -/
/-- Scaled univariate Gaussian integration by parts on `gaussianReal 0 1`. -/
theorem integral_mul_comp_scale_eq_sq_mul_integral_deriv_gaussianReal (σ : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hzφ : Integrable (fun z ↦ (σ * z) * φ (σ * z)) (gaussianReal 0 1))
    (hdφ : Integrable (fun z ↦ deriv φ (σ * z)) (gaussianReal 0 1)) :
    ∫ z : ℝ, (σ * z) * φ (σ * z) ∂(gaussianReal 0 1) =
      σ ^ 2 * ∫ z : ℝ, deriv φ (σ * z) ∂(gaussianReal 0 1) := by
  rcases eq_or_ne σ 0 with rfl | hσ; · simp
  have hd (z : ℝ) : HasDerivAt (fun z ↦ φ (σ * z)) (deriv φ (σ * z) * σ) z :=
    (hφ (σ * z)).hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul σ)
  have hder := funext fun z ↦ (hd z).deriv
  have hzf : Integrable (fun z : ℝ ↦ z * φ (σ * z)) (gaussianReal 0 1) :=
    (hzφ.const_mul σ⁻¹).congr (ae_of_all _ fun z ↦ by dsimp only; field_simp [hσ])
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun z : ℝ ↦ φ (σ * z)) (fun z ↦ (hd z).differentiableAt) hzf (hder ▸ hdφ.mul_const σ)
  calc ∫ z : ℝ, (σ * z) * φ (σ * z) ∂(gaussianReal 0 1)
      = σ * ∫ z : ℝ, z * φ (σ * z) ∂(gaussianReal 0 1) := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = σ ^ 2 * ∫ z : ℝ, deriv φ (σ * z) ∂(gaussianReal 0 1) := by
        rw [hstein, hder, integral_mul_const]; ring
/-- Bivariate Gaussian Stein's lemma under $\mathcal{N}(0, v) \otimes \mathcal{N}(0, 1)$. -/
theorem stein_lemma_bivariate_gaussianReal (v : ℝ≥0) (c η : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ_int : Integrable φ (gaussianReal 0 v))
    (hzφ : Integrable (fun z : ℝ ↦ z * φ z) (gaussianReal 0 v))
    (hdφ : Integrable (deriv φ) (gaussianReal 0 v)) :
    ∫ p : ℝ × ℝ, (c * p.1 + η * p.2) * φ p.1 ∂((gaussianReal 0 v).prod (gaussianReal 0 1)) =
      (c * (v : ℝ)) * ∫ z : ℝ, deriv φ z ∂(gaussianReal 0 v) := by
  let μ₁ := gaussianReal 0 v; let μ₂ := gaussianReal 0 1
  have hid₂ : Integrable (fun y : ℝ ↦ y) μ₂ :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 1 (by simp)).integrable le_rfl
  have hsplit : (fun p : ℝ × ℝ ↦ (c * p.1 + η * p.2) * φ p.1) =
      fun p : ℝ × ℝ ↦ (c * (p.1 * φ p.1)) * (1 : ℝ) + (η * φ p.1) * p.2 := by ext p; ring
  have hstein₁ : ∫ z : ℝ, z * φ z ∂μ₁ = (v : ℝ) * ∫ z : ℝ, deriv φ z ∂μ₁ := by
    simpa using TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      0 v φ hφ (by simpa using hzφ) hdφ
  rw [hsplit, integral_add ((hzφ.const_mul c).mul_prod (integrable_const (1 : ℝ) (μ := μ₂)))
    ((hφ_int.const_mul η).mul_prod hid₂),
    integral_prod_mul (fun x : ℝ ↦ c * (x * φ x)) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (fun x : ℝ ↦ η * φ x) (fun y : ℝ ↦ y),
    show ∫ y : ℝ, y ∂μ₂ = 0 by simp [μ₂], show ∫ _y : ℝ, (1 : ℝ) ∂μ₂ = 1 by simp [μ₂],
    mul_zero, add_zero, mul_one, integral_const_mul, hstein₁, mul_assoc]
/-- Mixed second moment $\mathbb{E}[(c Z_2 + \eta Z_\perp) Z_2] = c v$. -/
theorem integral_bivariate_gaussianReal_cov (v : ℝ≥0) (c η : ℝ) :
    ∫ p : ℝ × ℝ, (c * p.1 + η * p.2) * p.1 ∂((gaussianReal 0 v).prod (gaussianReal 0 1)) =
      c * (v : ℝ) := by
  have hid := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v) 1 (by simp)).integrable le_rfl
  have hsq := ((memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v) 2
    ENNReal.ofNat_ne_top).integrable_sq).congr (ae_of_all _ fun z ↦ sq z)
  simpa using stein_lemma_bivariate_gaussianReal v c η differentiable_id hid hsq (by simp)
/-- Canonical `ProbabilityTheory.covariance` identity for `(c * p.1 + η * p.2, p.1)`. -/
theorem covariance_bivariate_gaussianReal (v : ℝ≥0) (c η : ℝ) :
    ProbabilityTheory.covariance (fun p : ℝ × ℝ ↦ c * p.1 + η * p.2) Prod.fst
      ((gaussianReal 0 v).prod (gaussianReal 0 1)) = c * (v : ℝ) := by
  let μ := (gaussianReal 0 v).prod (gaussianReal 0 1)
  have hfst : MemLp Prod.fst 2 μ := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v) 2
    ENNReal.ofNat_ne_top).comp_measurePreserving measurePreserving_fst
  have hsnd : MemLp Prod.snd 2 μ := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2
    ENNReal.ofNat_ne_top).comp_measurePreserving measurePreserving_snd
  have hX : MemLp (fun p : ℝ × ℝ ↦ c * p.1 + η * p.2) 2 μ :=
    (hfst.const_mul c).add (hsnd.const_mul η)
  rw [ProbabilityTheory.covariance_eq_sub hX hfst]
  have hmean_fst : ∫ p : ℝ × ℝ, p.1 ∂μ = 0 := by
    simpa [μ] using integral_prod_mul (μ := gaussianReal 0 v) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ))
  simpa [μ, Pi.mul_apply, hmean_fst] using integral_bivariate_gaussianReal_cov v c η
private lemma posSemidef_apply_zero_one_eq_zero {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T.PosSemidef) (h11 : T 1 1 = 0) : T 0 1 = 0 := by
  have hq : star (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (T *ᵥ ![0, 1]) = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h11]
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    congr_fun (hT.dotProduct_mulVec_zero_iff.mp hq) 0
private lemma multivariateGaussian_fin_two_eq_map_prod {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T.PosSemidef) : multivariateGaussian 0 T =
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦
        WithLp.toLp 2 ![T 0 1 / Real.sqrt (T 1 1) * p.1 +
          Real.sqrt (T 0 0 - (T 0 1) ^ 2 / T 1 1) * p.2, Real.sqrt (T 1 1) * p.1])) := by
  have hsymm : T 1 0 = T 0 1 := (congr_fun (congr_fun hT.isHermitian 1) 0).symm
  let σ := sqrt (T 1 1); let c₀ := T 0 1 / σ; let η := sqrt (T 0 0 - (T 0 1) ^ 2 / T 1 1)
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![c₀, η; σ, 0]
  have hLLt : L * Lᵀ = T := by
    rcases eq_or_lt_of_le (hT.diag_nonneg (i := 1)) with hzero | hpos
    · have h01 := posSemidef_apply_zero_one_eq_zero hT hzero.symm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, σ, c₀, η, ← hzero, h01, hsymm, Matrix.mul_apply, Fin.sum_univ_two,
          Real.mul_self_sqrt (hT.diag_nonneg (i := 0))]
    · have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; have hσ2 := Real.sq_sqrt hpos.le
      have hdet : 0 ≤ T 0 0 * T 1 1 - (T 0 1) ^ 2 := by
        have hq := hT.dotProduct_mulVec_nonneg ![T 1 1, -T 0 1]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at hq; nlinarith
      have hη2 : η ^ 2 = T 0 0 - (T 0 1) ^ 2 / T 1 1 := Real.sq_sqrt <| by
        rw [show T 0 0 - (T 0 1) ^ 2 / T 1 1 = (T 0 0 * T 1 1 - (T 0 1) ^ 2) / T 1 1 by
          field_simp [hpos.ne']]; exact div_nonneg hdet hpos.le
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
          Matrix.cons_val_fin_one]
      · calc _ = (T 0 1 / σ) ^ 2 + η ^ 2 := by simp [c₀]; ring
          _ = T 0 0 := by rw [div_pow, hσ2, hη2]; ring
      · simp [c₀, div_mul_cancel₀ _ hσ]
      · simp [c₀, hsymm, mul_div_cancel₀ _ hσ]
      · simpa [sq] using hσ2
  have hlin : multivariateGaussian 0 T = (multivariateGaussian 0 1).map L.toEuclideanLin := by
    simpa [hLLt] using (TauCeti.Probability.map_affine_multivariateGaussian
      0 Matrix.PosSemidef.one L 0).symm
  rw [hlin, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    ← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ gaussianReal 0 1).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map f) ?_
  funext z; ext i; fin_cases i <;>
    simp [Function.comp_apply, MeasurableEquiv.piFinTwo, piFinTwoEquiv, L, c₀, η, σ, dotProduct,
      Fin.sum_univ_two]
/-- Multivariate Gaussian Stein's lemma under `multivariateGaussian 0 S` for PSD `S`. -/
theorem stein_lemma_multivariateGaussian {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    (hS : S.PosSemidef) (j k : Fin t) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (x k)) (multivariateGaussian 0 S))
    (hxφ : Integrable (fun x : EuclideanSpace ℝ (Fin t) ↦ x j * φ (x k))
      (multivariateGaussian 0 S))
    (hdφ : Integrable (fun x : EuclideanSpace ℝ (Fin t) ↦ deriv φ (x k))
      (multivariateGaussian 0 S)) :
    ∫ x : EuclideanSpace ℝ (Fin t), x j * φ (x k) ∂(multivariateGaussian 0 S) =
      S j k * ∫ x : EuclideanSpace ℝ (Fin t), deriv φ (x k) ∂(multivariateGaussian 0 S) := by
  let π₂ : EuclideanSpace ℝ (Fin t) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x (![j, k] i)
  let T : Matrix (Fin 2) (Fin 2) ℝ := S.submatrix ![j, k] ![j, k]
  have hmap_π₂ : (multivariateGaussian 0 S).map π₂ = multivariateGaussian 0 T := by
    simpa only [WithLp.ofLp_zero, Pi.zero_apply, show (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = 0
      from rfl] using TauCeti.Probability.map_comp_multivariateGaussian 0 hS ![j, k]
  let σ := sqrt (T 1 1); let c₀ := T 0 1 / σ; let η := sqrt (T 0 0 - (T 0 1) ^ 2 / T 1 1)
  let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![c₀ * p.1 + η * p.2, σ * p.1]
  let μ₀ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hmap_μ₀ : (multivariateGaussian 0 S).map π₂ = μ₀.map ψ :=
    hmap_π₂.trans (multivariateGaussian_fin_two_eq_map_prod (hS.submatrix ![j, k]))
  have ⟨hπ₂_meas, hψ_meas⟩ : Measurable π₂ ∧ Measurable ψ := ⟨by fun_prop, by fun_prop⟩
  have hg₁ : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 1)) :=
    hφ.continuous.measurable.comp (by fun_prop)
  have hg₂ : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * φ (y 1)) :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0).mul hg₁
  have hg₃ : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv φ (y 1)) :=
    (measurable_deriv φ).comp (by fun_prop)
  have hφ_p : Integrable (fun p : ℝ × ℝ ↦ φ (σ * p.1)) μ₀ :=
    (integrable_map_measure hg₁.aestronglyMeasurable hψ_meas.aemeasurable).mp <| hmap_μ₀ ▸
      (integrable_map_measure hg₁.aestronglyMeasurable hπ₂_meas.aemeasurable).mpr hφ_int
  have hyφ_p : Integrable (fun p : ℝ × ℝ ↦ (c₀ * p.1 + η * p.2) * φ (σ * p.1)) μ₀ :=
    (integrable_map_measure hg₂.aestronglyMeasurable hψ_meas.aemeasurable).mp <| hmap_μ₀ ▸
      (integrable_map_measure hg₂.aestronglyMeasurable hπ₂_meas.aemeasurable).mpr hxφ
  have hdφ_p : Integrable (fun p : ℝ × ℝ ↦ deriv φ (σ * p.1)) μ₀ :=
    (integrable_map_measure hg₃.aestronglyMeasurable hψ_meas.aemeasurable).mp <| hmap_μ₀ ▸
      (integrable_map_measure hg₃.aestronglyMeasurable hπ₂_meas.aemeasurable).mpr hdφ
  have hφ_1 : Integrable (fun z : ℝ ↦ φ (σ * z)) (gaussianReal 0 1) := by
    simpa [μ₀, integral_const] using hφ_p.integral_prod_left
  have hdφ_1 : Integrable (fun z : ℝ ↦ deriv φ (σ * z)) (gaussianReal 0 1) := by
    simpa [μ₀, integral_const] using hdφ_p.integral_prod_left
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin t), x j * φ (x k) ∂(multivariateGaussian 0 S) =
      ∫ p : ℝ × ℝ, (c₀ * p.1 + η * p.2) * φ (σ * p.1) ∂μ₀ :=
    (integral_map hπ₂_meas.aemeasurable hg₂.aestronglyMeasurable).symm.trans <| by
      rw [hmap_μ₀, integral_map hψ_meas.aemeasurable hg₂.aestronglyMeasurable]; simp [ψ]
  have hrhs : ∫ x : EuclideanSpace ℝ (Fin t), deriv φ (x k) ∂(multivariateGaussian 0 S) =
      ∫ z : ℝ, deriv φ (σ * z) ∂(gaussianReal 0 1) :=
    (integral_map hπ₂_meas.aemeasurable hg₃.aestronglyMeasurable).symm.trans <| by
      rw [hmap_μ₀, integral_map hψ_meas.aemeasurable hg₃.aestronglyMeasurable]
      simpa [μ₀, ψ] using integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun z : ℝ ↦ deriv φ (σ * z)) (fun _ : ℝ ↦ (1 : ℝ))
  rw [hlhs, hrhs, show S j k = T 0 1 from rfl]
  have hid₂ : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 1 (by simp)).integrable le_rfl
  rcases eq_or_ne (T 0 1) 0 with h01 | h01
  · have hrew : (fun p : ℝ × ℝ ↦ (c₀ * p.1 + η * p.2) * φ (σ * p.1)) =
        fun p : ℝ × ℝ ↦ (η * φ (σ * p.1)) * p.2 := by ext p; simp [c₀, h01]; ring
    rw [hrew, integral_prod_mul (fun z : ℝ ↦ η * φ (σ * z)) (fun y : ℝ ↦ y),
      show ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 by simp, h01, mul_zero, zero_mul]
  · have hT : T.PosSemidef := hS.submatrix ![j, k]
    have hpos : 0 < T 1 1 := (hT.diag_nonneg (i := 1)).lt_of_ne' fun h0 ↦
      h01 (posSemidef_apply_zero_one_eq_zero hT h0)
    have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; have hc₀ : c₀ ≠ 0 := div_ne_zero h01 hσ
    have hprod_zφ : Integrable (fun p : ℝ × ℝ ↦ (σ * p.1) * φ (σ * p.1)) μ₀ :=
      ((hyφ_p.sub ((hφ_1.const_mul η).mul_prod hid₂)).const_mul (σ / c₀)).congr
        (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply]; field_simp [hc₀]; ring)
    have hzφ_1 : Integrable (fun z : ℝ ↦ (σ * z) * φ (σ * z)) (gaussianReal 0 1) := by
      simpa [μ₀, integral_const] using hprod_zφ.integral_prod_left
    have hsplit : (fun p : ℝ × ℝ ↦ (c₀ * p.1 + η * p.2) * φ (σ * p.1)) = fun p : ℝ × ℝ ↦
        ((c₀ / σ) * ((σ * p.1) * φ (σ * p.1))) * (1 : ℝ) + (η * φ (σ * p.1)) * p.2 := by
      ext p; field_simp [hσ]
    rw [hsplit, integral_add ((hzφ_1.const_mul (c₀ / σ)).mul_prod (integrable_const (1 : ℝ)))
      ((hφ_1.const_mul η).mul_prod hid₂),
      integral_prod_mul (fun z : ℝ ↦ (c₀ / σ) * ((σ * z) * φ (σ * z))) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (fun z : ℝ ↦ η * φ (σ * z)) (fun y : ℝ ↦ y),
      show ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 by simp,
      show ∫ _y : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 by simp, mul_zero, add_zero, mul_one,
      integral_const_mul, integral_mul_comp_scale_eq_sq_mul_integral_deriv_gaussianReal σ hφ
        hzφ_1 hdφ_1, ← mul_assoc]; congr 1; dsimp [c₀]; field_simp [hσ]
/-- Stein's lemma for the AMP Onsager coefficient. -/
theorem stein_lemma_amp_onsager (μ_W : Measure ℝ) (σ₀ : ℝ) {g₀ : ℝ → ℝ → ℝ}
    (hg₀ : ∀ w, Differentiable ℝ fun b ↦ g₀ b w)
    (hzg₀ : ∀ w, Integrable (fun z ↦ (σ₀ * z) * g₀ (σ₀ * z) w) (gaussianReal 0 1))
    (hdg₀ : ∀ w, Integrable (fun z ↦ deriv (fun b ↦ g₀ b w) (σ₀ * z)) (gaussianReal 0 1)) :
    ∫ w : ℝ, (∫ z : ℝ, (σ₀ * z) * g₀ (σ₀ * z) w ∂(gaussianReal 0 1)) ∂μ_W = σ₀ ^ 2 * ∫ w : ℝ,
      (∫ z : ℝ, deriv (fun b : ℝ ↦ g₀ b w) (σ₀ * z) ∂(gaussianReal 0 1)) ∂μ_W := by
  rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun w ↦
    integral_mul_comp_scale_eq_sq_mul_integral_deriv_gaussianReal σ₀ (hg₀ w) (hzg₀ w) (hdg₀ w))
/-! ### Part C: Orthogonal-Basis Projection Vanishing ($L^2$, Sample-Path, and Almost Sure) -/
section OrthBasis
variable {n t : ℕ}
/-- Orthogonal-basis projection `(n : ℝ)⁻¹ • (V * Vᵀ)`. -/
noncomputable def orthBasisProj (V : Matrix (Fin n) (Fin t) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • (V * Vᵀ)
/-- Defining formula for `orthBasisProj`. -/
theorem orthBasisProj_def (V : Matrix (Fin n) (Fin t) ℝ) :
    orthBasisProj V = (n : ℝ)⁻¹ • (V * Vᵀ) := rfl
/-- `orthBasisProj V` is symmetric. -/
@[simp, grind =] theorem transpose_orthBasisProj (V : Matrix (Fin n) (Fin t) ℝ) :
    (orthBasisProj V)ᵀ = orthBasisProj V := by simp [orthBasisProj, Matrix.transpose_mul]
/-- Factorization identity for `orthBasisProj` when `0 < n` and `vecL2Norm a ≠ 0`. -/
theorem orthBasisProj_mulVec_eq (hn : 0 < n) (V : Matrix (Fin n) (Fin t) ℝ) {a : Fin n → ℝ}
    (ha : vecL2Norm a ≠ 0) : (orthBasisProj V).mulVec a = (vecL2Norm a / Real.sqrt n) •
      V.mulVec ((Real.sqrt n)⁻¹ • (Vᵀ.mulVec ((vecL2Norm a)⁻¹ • a))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hsqrt := (Real.sqrt_pos.mpr hn_pos).ne'
  simp only [orthBasisProj, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
    smul_smul]; congr 1
  calc (n : ℝ)⁻¹ = (sqrt n * sqrt n)⁻¹ := by rw [mul_self_sqrt hn_pos.le]
    _ = vecL2Norm a / sqrt n * ((sqrt n)⁻¹ * (vecL2Norm a)⁻¹) := by field_simp [ha, hsqrt]
/-- Action of `orthBasisProj V` on `a : Fin n → ℝ` via column inner products. -/
theorem orthBasisProj_mulVec_eq_mulVec_vecInner (V : Matrix (Fin n) (Fin t) ℝ) (a : Fin n → ℝ) :
    (orthBasisProj V).mulVec a = V.mulVec (fun r : Fin t ↦ vecInner (fun i ↦ V i r) a) := by
  ext i; rw [orthBasisProj, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    vecInner_def]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
section OrthUnit
variable {V : Matrix (Fin n) (Fin t) ℝ}
/-- Idempotence of `orthBasisProj V` when `Vᵀ * V = (n : ℝ) • 1` and `0 < n`. -/
theorem orthBasisProj_mul_orthBasisProj (hn : 0 < n)
    (hV : Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ)) :
    orthBasisProj V * orthBasisProj V = orthBasisProj V := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmid : V * Vᵀ * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp [Matrix.mul_assoc]
  calc orthBasisProj V * orthBasisProj V
      = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • (V * (Vᵀ * V) * Vᵀ) := by simp [orthBasisProj, smul_smul, hmid]
    _ = ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ))) • (V * Vᵀ) := by
        rw [hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, mul_assoc]
    _ = orthBasisProj V := by rw [inv_mul_cancel₀ hn', mul_one, orthBasisProj]
/-- Normalized self inner product of `V.mulVec c` when `Vᵀ * V = (n : ℝ) • 1` and `0 < n`. -/
theorem vecInner_mulVec_self_of_transpose_mul_eq (hn : 0 < n)
    (hV : Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ)) (c : Fin t → ℝ) :
    vecInner (V.mulVec c) (V.mulVec c) = ∑ r : Fin t, (c r) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hentry (r s : Fin t) : (∑ i : Fin n, V i r * V i s) = if r = s then (n : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hV r) s
  have hsum : (∑ i : Fin n, (V.mulVec c) i * (V.mulVec c) i) = (n : ℝ) * ∑ r : Fin t, (c r) ^ 2 :=
    calc (∑ i : Fin n, (V.mulVec c) i * (V.mulVec c) i)
        = ∑ i, ∑ r, ∑ s, c r * c s * (V i r * V i s) := Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r : Fin t, ∑ s : Fin t, c r * c s * (∑ i : Fin n, V i r * V i s) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) * ∑ r : Fin t, (c r) ^ 2 := by
          simp only [hentry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [vecInner_def, hsum, inv_mul_cancel_left₀ hn']
/-- Parseval identity for `orthBasisProj V` when `0 < n` and `Vᵀ * V = (n : ℝ) • 1`. -/
theorem vecInner_orthBasisProj_self (hn : 0 < n)
    (hV : Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ)) (a : Fin n → ℝ) :
    vecInner ((orthBasisProj V).mulVec a) ((orthBasisProj V).mulVec a) =
      ∑ r : Fin t, (vecInner (fun i ↦ V i r) a) ^ 2 := by
  rw [orthBasisProj_mulVec_eq_mulVec_vecInner, vecInner_mulVec_self_of_transpose_mul_eq hn hV]
end OrthUnit
end OrthBasis
private lemma sq_vecInner_eq_sum {n : ℕ} (u a : Fin n → ℝ) :
    (vecInner u a) ^ 2 = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (a i * a j) := by
  rw [vecInner_def, mul_pow, sq (∑ i : Fin n, u i * a i), Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
section PairwiseMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
private lemma integrable_mul_of_pairwise_indepFun {a : Ω → Fin n → ℝ}
    (h_int1 : ∀ i, Integrable (a · i) P) (h_int2 : ∀ i, Integrable (fun ω ↦ (a ω i) ^ 2) P)
    (h_indep : Pairwise fun i j ↦ IndepFun (a · i) (a · j) P) (i j : Fin n) :
    Integrable (fun ω ↦ a ω i * a ω j) P := by
  rcases eq_or_ne i j with rfl | hij; · exact (h_int2 i).congr (ae_of_all _ fun ω ↦ sq (a ω i))
  exact (h_indep hij).integrable_mul (h_int1 i) (h_int1 j)
/-- Integrability of `(vecInner u (a ω)) ^ 2` for pairwise independent entries. -/
theorem integrable_sq_vecInner_of_pairwise_indepFun (u : Fin n → ℝ) {a : Ω → Fin n → ℝ}
    (h_int1 : ∀ i, Integrable (a · i) P) (h_int2 : ∀ i, Integrable (fun ω ↦ (a ω i) ^ 2) P)
    (h_indep : Pairwise fun i j ↦ IndepFun (a · i) (a · j) P) :
    Integrable (fun ω ↦ (vecInner u (a ω)) ^ 2) P := by
  simp_rw [sq_vecInner_eq_sum]; exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _
    fun j _ ↦ (integrable_mul_of_pairwise_indepFun h_int1 h_int2 h_indep i j).const_mul _
    ).const_mul _
/-- Second moment of `vecInner u (a ω)` for pairwise independent zero-mean entries. -/
theorem integral_sq_vecInner_of_pairwise_indepFun {u : Fin n → ℝ} {a : Ω → Fin n → ℝ} {σ_a : ℝ}
    (h_int1 : ∀ i, Integrable (a · i) P) (h_int2 : ∀ i, Integrable (fun ω ↦ (a ω i) ^ 2) P)
    (h_indep : Pairwise fun i j ↦ IndepFun (a · i) (a · j) P)
    (h_mean : ∀ i, ∫ ω, a ω i ∂P = 0) (h_var : ∀ i, ∫ ω, (a ω i) ^ 2 ∂P = σ_a ^ 2) :
    ∫ ω, (vecInner u (a ω)) ^ 2 ∂P = (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, (u i) ^ 2) * σ_a ^ 2) := by
  have hint_term (i j : Fin n) : Integrable (fun ω ↦ (u i * u j) * (a ω i * a ω j)) P :=
    (integrable_mul_of_pairwise_indepFun h_int1 h_int2 h_indep i j).const_mul _
  have hcov (i j : Fin n) : ∫ ω, a ω i * a ω j ∂P = if i = j then σ_a ^ 2 else 0 := by
    rcases eq_or_ne i j with rfl | hij; · simp only [↓reduceIte, ← sq, h_var i]
    simp only [hij, ↓reduceIte, (h_indep hij).integral_fun_mul_eq_mul_integral
      (h_int1 i).aestronglyMeasurable (h_int1 j).aestronglyMeasurable, h_mean i, zero_mul]
  simp_rw [sq_vecInner_eq_sum]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_term i j]; congr 1
  calc (∑ i : Fin n, ∫ ω, (∑ j : Fin n, (u i * u j) * (a ω i * a ω j)) ∂P)
      = ∑ i, ∑ j, (u i * u j) * ∫ ω, a ω i * a ω j ∂P := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
          exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ = (∑ i : Fin n, (u i) ^ 2) * σ_a ^ 2 := by simp [hcov, ← Finset.sum_mul, sq]
/-- Expected normalized squared norm identity for `orthBasisProj V`. -/
theorem integral_vecInner_orthBasisProj_self {t : ℕ} {V : Matrix (Fin n) (Fin t) ℝ} (hn : 0 < n)
    (hV : Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ)) {a : Ω → Fin n → ℝ} {σ_a : ℝ}
    (h_int1 : ∀ i, Integrable (a · i) P) (h_int2 : ∀ i, Integrable (fun ω ↦ (a ω i) ^ 2) P)
    (h_indep : Pairwise fun i j ↦ IndepFun (a · i) (a · j) P)
    (h_mean : ∀ i, ∫ ω, a ω i ∂P = 0) (h_var : ∀ i, ∫ ω, (a ω i) ^ 2 ∂P = σ_a ^ 2) :
    ∫ ω, vecInner ((orthBasisProj V).mulVec (a ω)) ((orthBasisProj V).mulVec (a ω)) ∂P =
      (t : ℝ) * σ_a ^ 2 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcol_norm (r : Fin t) : ∑ i : Fin n, (V i r) ^ 2 = (n : ℝ) := by
    simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun hV r) r
  simp_rw [vecInner_orthBasisProj_self hn hV]; rw [integral_finsetSum _ fun r _ ↦
    integrable_sq_vecInner_of_pairwise_indepFun (fun i ↦ V i r) h_int1 h_int2 h_indep]
  have hterm (r : Fin t) : ∫ ω, (vecInner (fun i ↦ V i r) (a ω)) ^ 2 ∂P = σ_a ^ 2 / (n : ℝ) := by
    rw [integral_sq_vecInner_of_pairwise_indepFun h_int1 h_int2 h_indep h_mean h_var,
      hcol_norm r]; field_simp [hn']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end PairwiseMoments
/-- $L^2$ expectation vanishing: $\frac{t \sigma_a^2}{n(N)} \to 0$ as $n(N) \to \infty$. -/
theorem tendsto_integral_vecInner_orthBasisProj_self_zero (t : ℕ) (σ_a : ℝ) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun N ↦ (t : ℝ) * σ_a ^ 2 / (n N : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N ↦ ((n N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
section SamplePath
variable {t : ℕ} {n : ℕ → ℕ} {V : (N : ℕ) → Matrix (Fin (n N)) (Fin t) ℝ}
  {a : (N : ℕ) → Fin (n N) → ℝ}
/-- Sample-path projection vanishing when column inner products converge to `0`. -/
theorem tendsto_vecInner_orthBasisProj_self_zero (hn : ∀ᶠ N in atTop, 0 < n N)
    (hV : ∀ᶠ N in atTop, (V N)ᵀ * V N = (n N : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    (ha : ∀ r, Tendsto (fun N ↦ vecInner (fun i ↦ V N i r) (a N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecInner ((orthBasisProj (V N)).mulVec (a N))
      ((orthBasisProj (V N)).mulVec (a N))) atTop (𝓝 0) := by
  have hsum : Tendsto (fun N ↦ ∑ r : Fin t, (vecInner (fun i ↦ V N i r) (a N)) ^ 2)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun r _ ↦ (ha r).pow 2
  refine hsum.congr' ?_
  filter_upwards [hn, hV] with N hnN hVN
  exact (vecInner_orthBasisProj_self hnN hVN (a N)).symm
/-- Sample-path empirical mean and variance vanishing for `(orthBasisProj (V N)).mulVec (a N)`. -/
theorem tendsto_vecMean_and_vecVariance_orthBasisProj_zero (hn : ∀ᶠ N in atTop, 0 < n N)
    (hV : ∀ᶠ N in atTop, (V N)ᵀ * V N = (n N : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    (ha : ∀ r, Tendsto (fun N ↦ vecInner (fun i ↦ V N i r) (a N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecMean ((orthBasisProj (V N)).mulVec (a N))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ vecVariance ((orthBasisProj (V N)).mulVec (a N))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun N ↦ vecSecondMoment ((orthBasisProj (V N)).mulVec (a N))) atTop (𝓝 0) :=
    by simpa [vecSecondMoment_eq_vecInner_self] using
      tendsto_vecInner_orthBasisProj_self_zero hn hV ha
  refine ⟨?_, squeeze_zero (fun _ ↦ vecVariance_nonneg _)
    (fun _ ↦ vecVariance_le_vecSecondMoment _) h2⟩
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_vecMean_le_vecSecondMoment _) h2)
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsqrt)
end SamplePath
/-- Almost sure orthogonal-basis projection vanishing under $(2+\kappa)$-moment bounds. -/
theorem ae_tendsto_vecInner_orthBasisProj_self_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℕ} {n : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hn_ge : ∀ N : ℕ, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hn_pos : ∀ N, 0 < n N)
    {V : (N : ℕ) → Matrix (Fin (n N)) (Fin t) ℝ}
    (hV : ∀ᶠ N in atTop, (V N)ᵀ * V N = (n N : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    {a : (N : ℕ) → Ω → Fin (n N) → ℝ} {κ M : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hmeas : ∀ N i, AEStronglyMeasurable (a N · i) P)
    (hindep : ∀ N, iIndepFun (fun i : Fin (n N) ↦ fun ω ↦ a N ω i) P)
    (hmean : ∀ N i, ∫ ω, a N ω i ∂P = 0)
    (hmom : ∀ N i, Integrable (fun ω ↦ |a N ω i| ^ (2 + κ)) P ∧ ∫ ω, |a N ω i| ^ (2 + κ) ∂P ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecInner ((orthBasisProj (V N)).mulVec (a N ω))
      ((orthBasisProj (V N)).mulVec (a N ω))) atTop (𝓝 0) := by
  have hmul_rpow (c x : ℝ) : |c * x| ^ (2 + κ) = |c| ^ (2 + κ) * |x| ^ (2 + κ) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]
  have hcol (r : Fin t) : ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecInner (V N · r) (a N ω)) atTop (𝓝 0) := by
    let X (N m : ℕ) (ω : Ω) : ℝ := if hm : m < n N then V N ⟨m, hm⟩ r * a N ω ⟨m, hm⟩ else 0
    have hindep_X (N : ℕ) : iIndepFun ((Finset.range (n N)).restrict (X N)) P := by
      let g : {m // m ∈ Finset.range (n N)} → Fin (n N) := fun m ↦ ⟨m.1, Finset.mem_range.mp m.2⟩
      exact (((hindep N).comp (fun i x ↦ V N i r * x)
        (fun _ ↦ measurable_const.mul measurable_id)).precomp (g := g)
        (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h))).congr fun m ↦
        Eventually.of_forall fun ω ↦ by simp [X, g, Finset.mem_range.mp m.2]
    have hmeas_X (N m : ℕ) (hm : m < n N) : AEStronglyMeasurable (X N m) P := by
      simpa [X, hm] using (hmeas N ⟨m, hm⟩).const_mul (V N ⟨m, hm⟩ r)
    have hmean_X (N m : ℕ) (hm : m < n N) : ∫ ω, X N m ω ∂P = 0 := by
      simp only [X, hm, ↓reduceDIte, integral_const_mul, hmean N ⟨m, hm⟩, mul_zero]
    have hint_X (N m : ℕ) (hm : m < n N) : Integrable (fun ω ↦ |X N m ω| ^ (2 + κ)) P := by
      simp only [X, hm, ↓reduceDIte, hmul_rpow]; exact (hmom N ⟨m, hm⟩).1.const_mul _
    have hmom_X : ∀ᶠ N : ℕ in atTop,
        (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), ∫ ω, |X N m ω| ^ (2 + κ) ∂P ≤
          max M 0 * (n N : ℝ) ^ (κ / 2) := by
      filter_upwards [hV] with N hVN
      have hnN_pos : (0 : ℝ) < (n N : ℝ) := Nat.cast_pos.mpr (hn_pos N)
      have hcol_norm : ∑ i : Fin (n N), (V N i r) ^ 2 = (n N : ℝ) := by
        simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun hVN r) r
      have hentry (i : Fin (n N)) : ∫ ω, |V N i r * a N ω i| ^ (2 + κ) ∂P ≤
          (V N i r) ^ 2 * ((n N : ℝ) ^ (κ / 2) * max M 0) := by
        have habs : |V N i r| ≤ Real.sqrt (n N : ℝ) := Real.sqrt_sq_eq_abs (V N i r) ▸
          Real.sqrt_le_sqrt (hcol_norm ▸ Finset.single_le_sum (fun l _ ↦ sq_nonneg (V N l r))
            (Finset.mem_univ i))
        have hrpow_κ : |V N i r| ^ κ ≤ (n N : ℝ) ^ (κ / 2) := (Real.rpow_le_rpow (abs_nonneg _)
          habs hκ0.le).trans_eq <| by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnN_pos.le, one_div_mul_eq_div]
        have hrpow_split : |V N i r| ^ (2 + κ) ≤ (V N i r) ^ 2 * (n N : ℝ) ^ (κ / 2) := by
          rcases eq_or_ne (V N i r) 0 with h0 | hne
          · simp [h0, Real.zero_rpow (by linarith : (2 : ℝ) + κ ≠ 0)]
          · rw [Real.rpow_add (abs_pos.mpr hne) 2 κ, Real.rpow_two, sq_abs]
            exact mul_le_mul_of_nonneg_left hrpow_κ (sq_nonneg _)
        simp_rw [hmul_rpow, integral_const_mul]; nlinarith [(hmom N i).2, le_max_left M 0,
          le_max_right M 0, hrpow_split, Real.rpow_nonneg (abs_nonneg (V N i r)) (2 + κ)]
      have hsum_eq : (∑ m ∈ Finset.range (n N), ∫ ω, |X N m ω| ^ (2 + κ) ∂P) =
          ∑ i : Fin (n N), ∫ ω, |V N i r * a N ω i| ^ (2 + κ) ∂P := by
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ∫ ω, |X N m ω| ^ (2 + κ) ∂P) (n N)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [X, i.2]
      rw [hsum_eq]
      calc (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ ω, |V N i r * a N ω i| ^ (2 + κ) ∂P
          ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), (V N i r) ^ 2 * ((n N : ℝ) ^ (κ / 2) * max M 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hentry i)
              (inv_nonneg.mpr hnN_pos.le)
        _ = (n N : ℝ)⁻¹ * ((n N : ℝ) * ((n N : ℝ) ^ (κ / 2) * max M 0)) := by
            rw [← Finset.sum_mul, hcol_norm]
        _ = max M 0 * (n N : ℝ) ^ (κ / 2) := by rw [inv_mul_cancel_left₀ hnN_pos.ne', mul_comm]
    refine (ae_tendsto_row_avg_zero_of_moment_le_rpow (k := n) (c₀ := c₀) (c := max M 0) hc₀ hκ0
      hκ1 (Eventually.of_forall hn_ge) hindep_X hmeas_X hmean_X hint_X hmom_X).mono fun ω hω ↦
      hω.congr fun N ↦ ?_
    rw [vecInner_def, ← Fin.sum_univ_eq_sum_range (fun m ↦ X N m ω) (n N)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [X, i.2]
  exact (ae_all_iff.mpr hcol).mono fun _ ↦
    tendsto_vecInner_orthBasisProj_self_zero (Eventually.of_forall hn_pos) hV

/-- Specialization of `ae_tendsto_vecInner_orthBasisProj_self_zero` to $n(N) = N + 1$ without
extra linear growth rate parameters. -/
theorem ae_tendsto_vecInner_orthBasisProj_self_zero_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℕ}
    {V : (N : ℕ) → Matrix (Fin (N + 1)) (Fin t) ℝ}
    (hV : ∀ᶠ N in atTop, (V N)ᵀ * V N = ((N + 1 : ℕ) : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    {a : (N : ℕ) → Ω → Fin (N + 1) → ℝ} {κ M : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hmeas : ∀ N i, AEStronglyMeasurable (a N · i) P)
    (hindep : ∀ N, iIndepFun (fun i : Fin (N + 1) ↦ fun ω ↦ a N ω i) P)
    (hmean : ∀ N i, ∫ ω, a N ω i ∂P = 0)
    (hmom : ∀ N i, Integrable (fun ω ↦ |a N ω i| ^ (2 + κ)) P ∧ ∫ ω, |a N ω i| ^ (2 + κ) ∂P ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecInner ((orthBasisProj (V N)).mulVec (a N ω))
      ((orthBasisProj (V N)).mulVec (a N ω))) atTop (𝓝 0) :=
  ae_tendsto_vecInner_orthBasisProj_self_zero one_pos
    (fun N ↦ by simpa only [one_mul] using (show (N : ℝ) ≤ (N + 1 : ℕ) by exact_mod_cast
      (by omega : N ≤ N + 1)))
    (fun N ↦ Nat.succ_pos N) hV hκ0 hκ1 hmeas hindep hmean hmom

private noncomputable def ps3Prob (N : ℕ) : ℝ := (4 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹

private noncomputable def ps3Small (N : ℕ) : ℝ :=
  Real.sqrt (1 / (2 * (1 - (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)))

private noncomputable def ps3Nu (N : ℕ) : Measure ℝ :=
  ENNReal.ofReal (ps3Prob N) • Measure.dirac ((N + 1 : ℕ) : ℝ) +
  ENNReal.ofReal (ps3Prob N) • Measure.dirac (-((N + 1 : ℕ) : ℝ)) +
  ENNReal.ofReal (1 / 2 - ps3Prob N) • Measure.dirac (ps3Small N) +
  ENNReal.ofReal (1 / 2 - ps3Prob N) • Measure.dirac (-ps3Small N)

private lemma ps3Prob_pos (N : ℕ) : 0 < ps3Prob N := by dsimp [ps3Prob]; positivity

private lemma ps3Prob_le_quarter (N : ℕ) : ps3Prob N ≤ 1 / 4 := by
  have hm1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hm2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  dsimp [ps3Prob]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma ps3Small_nonneg (N : ℕ) : 0 ≤ ps3Small N := Real.sqrt_nonneg _

private lemma ps3Small_le_one (N : ℕ) : ps3Small N ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hm2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hinv : (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hden : 1 ≤ 2 * (1 - (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by linarith
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow, div_le_one (by linarith)]; exact hden

private lemma ps3Small_sq (N : ℕ) :
    (ps3Small N) ^ 2 = 1 / (2 * (1 - (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  have h1 : 2 * ps3Prob N = (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by dsimp [ps3Prob]; ring
  have h2 : (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by linarith [ps3Prob_le_quarter N]
  have harg : 0 ≤ 1 / (2 * (1 - (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    div_nonneg zero_le_one (by linarith)
  exact Real.sq_sqrt harg

private instance instIsProbabilityMeasure_ps3Nu (N : ℕ) : IsProbabilityMeasure (ps3Nu N) := by
  constructor
  have hp0 : 0 ≤ ps3Prob N := (ps3Prob_pos N).le
  have hq0 : 0 ≤ 1 / 2 - ps3Prob N := by linarith [ps3Prob_le_quarter N]
  simp only [ps3Nu, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hp0 hp0, ← ENNReal.ofReal_add (add_nonneg hp0 hp0) hq0,
    ← ENNReal.ofReal_add (by linarith) hq0]
  rw [show ps3Prob N + ps3Prob N + (1 / 2 - ps3Prob N) + (1 / 2 - ps3Prob N) = 1 by ring,
    ENNReal.ofReal_one]

private lemma integrable_ps3Nu (N : ℕ) (φ : ℝ → ℝ) : Integrable φ (ps3Nu N) := by
  have hid (z w : ℝ) : Integrable φ (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  exact (((hid ((N + 1 : ℕ) : ℝ) (ps3Prob N)).add_measure
    (hid (-((N + 1 : ℕ) : ℝ)) (ps3Prob N))).add_measure
    (hid (ps3Small N) (1 / 2 - ps3Prob N))).add_measure
    (hid (-ps3Small N) (1 / 2 - ps3Prob N))

private lemma integral_ps3Nu (N : ℕ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(ps3Nu N) =
      ps3Prob N * φ ((N + 1 : ℕ) : ℝ) + ps3Prob N * φ (-((N + 1 : ℕ) : ℝ)) +
      (1 / 2 - ps3Prob N) * φ (ps3Small N) + (1 / 2 - ps3Prob N) * φ (-ps3Small N) := by
  have hp0 : 0 ≤ ps3Prob N := (ps3Prob_pos N).le
  have hq0 : 0 ≤ 1 / 2 - ps3Prob N := by linarith [ps3Prob_le_quarter N]
  have hid (w : ℝ) (z : ℝ) : Integrable φ (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi12 : Integrable φ (ENNReal.ofReal (ps3Prob N) • Measure.dirac ((N + 1 : ℕ) : ℝ) +
      ENNReal.ofReal (ps3Prob N) • Measure.dirac (-((N + 1 : ℕ) : ℝ))) :=
    (hid _ _).add_measure (hid _ _)
  have hi123 : Integrable φ ((ENNReal.ofReal (ps3Prob N) • Measure.dirac ((N + 1 : ℕ) : ℝ) +
      ENNReal.ofReal (ps3Prob N) • Measure.dirac (-((N + 1 : ℕ) : ℝ))) +
      ENNReal.ofReal (1 / 2 - ps3Prob N) • Measure.dirac (ps3Small N)) :=
    hi12.add_measure (hid _ _)
  rw [ps3Nu, integral_add_measure hi123 (hid _ _), integral_add_measure hi12 (hid _ _),
    integral_add_measure (hid _ _) (hid _ _)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0,
    integral_dirac, smul_eq_mul]

private lemma ps3Nu_mean_zero (N : ℕ) : ∫ x : ℝ, x ∂(ps3Nu N) = 0 := by
  rw [integral_ps3Nu]; ring

private lemma ps3Nu_var_one (N : ℕ) : ∫ x : ℝ, x ^ 2 ∂(ps3Nu N) = 1 := by
  rw [integral_ps3Nu]
  let m : ℝ := ((N + 1 : ℕ) : ℝ)
  have hm0 : m ≠ 0 := by positivity
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hprob : 2 * ps3Prob N = (2 * m ^ 2)⁻¹ := by dsimp [ps3Prob, m]; ring
  have hden : 1 - (2 * m ^ 2)⁻¹ ≠ 0 := by
    have : 2 * ps3Prob N ≤ 1 / 2 := by linarith [ps3Prob_le_quarter N]
    linarith
  have hhalf1 : (2 * m ^ 2)⁻¹ * m ^ 2 = 1 / 2 := by field_simp [hm2]
  have hhalf2 : (1 - (2 * m ^ 2)⁻¹) * (1 / (2 * (1 - (2 * m ^ 2)⁻¹))) = 1 / 2 := by
    let d : ℝ := 1 - (2 * m ^ 2)⁻¹
    have hd : d ≠ 0 := hden
    change d * (1 / (2 * d)) = 1 / 2
    field_simp [hd]
  calc ps3Prob N * ((N + 1 : ℕ) : ℝ) ^ 2 + ps3Prob N * (-((N + 1 : ℕ) : ℝ)) ^ 2 +
        (1 / 2 - ps3Prob N) * (ps3Small N) ^ 2 + (1 / 2 - ps3Prob N) * (-ps3Small N) ^ 2
      = (2 * ps3Prob N) * m ^ 2 + (1 - 2 * ps3Prob N) * (ps3Small N) ^ 2 := by dsimp [m]; ring
    _ = (2 * m ^ 2)⁻¹ * m ^ 2 + (1 - (2 * m ^ 2)⁻¹) * (1 / (2 * (1 - (2 * m ^ 2)⁻¹))) := by
        rw [hprob, ps3Small_sq]
    _ = 1 / 2 + 1 / 2 := by rw [hhalf1, hhalf2]
    _ = 1 := by norm_num

private lemma ps3Nu_real_tail_ge {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (hc1 : 1 < c)
    (hc2 : c ≤ ((N + 1 : ℕ) : ℝ)) :
    (ps3Nu N).real {x : ℝ | c ≤ |x|} = (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hm_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hsmall1 : |ps3Small N| ≤ 1 := by
    rw [abs_of_nonneg (ps3Small_nonneg N)]; exact ps3Small_le_one N
  have hsmall2 : |-ps3Small N| ≤ 1 := by rw [abs_neg]; exact hsmall1
  have hm_mem : ((N + 1 : ℕ) : ℝ) ∈ {x : ℝ | c ≤ |x|} := by
    dsimp only [Set.mem_ofPred_eq]; rw [abs_of_pos hm_pos]; exact hc2
  have hnm_mem : -((N + 1 : ℕ) : ℝ) ∈ {x : ℝ | c ≤ |x|} := by
    dsimp only [Set.mem_ofPred_eq]; rw [abs_neg, abs_of_pos hm_pos]; exact hc2
  have hc_not : ps3Small N ∉ {x : ℝ | c ≤ |x|} := not_le.mpr (hsmall1.trans_lt hc1)
  have hnc_not : -ps3Small N ∉ {x : ℝ | c ≤ |x|} := not_le.mpr (hsmall2.trans_lt hc1)
  have hs_meas : MeasurableSet {x : ℝ | c ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h1 : (ps3Nu N) {x : ℝ | c ≤ |x|} = ENNReal.ofReal ((2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simp only [ps3Nu, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs_meas,
      Set.indicator_of_mem hm_mem, Set.indicator_of_mem hnm_mem,
      Set.indicator_of_notMem hc_not, Set.indicator_of_notMem hnc_not,
      Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_add (ps3Prob_pos N).le (ps3Prob_pos N).le]
    congr 1; dsimp [ps3Prob]; ring
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity)]

private lemma ps3Nu_real_tail_gt {N : ℕ} (hN : 1 ≤ N) :
    (ps3Nu N).real {x : ℝ | 1 < |x|} = (2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hm : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hN
  have hsmall1 : |ps3Small N| ≤ 1 := by
    rw [abs_of_nonneg (ps3Small_nonneg N)]; exact ps3Small_le_one N
  have hsmall2 : |-ps3Small N| ≤ 1 := by rw [abs_neg]; exact hsmall1
  have hm_mem : ((N + 1 : ℕ) : ℝ) ∈ {x : ℝ | 1 < |x|} := by
    dsimp only [Set.mem_ofPred_eq]; rw [abs_of_pos (zero_lt_one.trans hm)]; exact hm
  have hnm_mem : -((N + 1 : ℕ) : ℝ) ∈ {x : ℝ | 1 < |x|} := by
    dsimp only [Set.mem_ofPred_eq]; rw [abs_neg, abs_of_pos (zero_lt_one.trans hm)]; exact hm
  have hc_not : ps3Small N ∉ {x : ℝ | 1 < |x|} := not_lt.mpr hsmall1
  have hnc_not : -ps3Small N ∉ {x : ℝ | 1 < |x|} := not_lt.mpr hsmall2
  have hs_meas : MeasurableSet {x : ℝ | 1 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h1 : (ps3Nu N) {x : ℝ | 1 < |x|} = ENNReal.ofReal ((2 * ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simp only [ps3Nu, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs_meas,
      Set.indicator_of_mem hm_mem, Set.indicator_of_mem hnm_mem,
      Set.indicator_of_notMem hc_not, Set.indicator_of_notMem hnc_not,
      Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_add (ps3Prob_pos N).le (ps3Prob_pos N).le]
    congr 1; dsimp [ps3Prob]; ring
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity)]

private lemma ps3_measurePreserving_eval_infinitePi {ι : Type} {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (Function.eval i) (Measure.infinitePi μ) (μ i) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  have h1 : (Function.eval i : ((k : ι) → X k) → X i) =
      (fun g : (k : ({i} : Finset ι)) → X k.1 ↦ g ⟨i, Finset.mem_singleton_self i⟩) ∘
        ({i} : Finset ι).restrict := by ext f; rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply _) (Finset.measurable_restrict {i}),
    Measure.infinitePi_map_restrict μ]
  exact (measurePreserving_eval (fun k : ({i} : Finset ι) ↦ μ k.1)
    ⟨i, Finset.mem_singleton_self i⟩).map_eq

/-- Counterexample refuting literal Proposition 7 (`\label{ps3}`, `Appendix.tex:62-70`) under
independent zero-mean finite-variance entries alone: when `n(N) = N + 1`, `t = 1`, `σ_a = 1`,
and `a(N)` has independent symmetric 4-point entries with mean `0` and variance `1`, almost surely
`vecInner ((orthBasisProj (V N)).mulVec (a N ω)) ...` stays `≥ 1 / 4` infinitely often. -/
theorem exists_finiteVariance_not_ae_tendsto_vecInner_orthBasisProj_self_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : (N : ℕ) → Matrix (Fin (N + 1)) (Fin 1) ℝ)
      (a : (N : ℕ) → Ω → Fin (N + 1) → ℝ) (σ_a : ℝ),
      0 < σ_a ∧
      (∀ N, (V N)ᵀ * V N = ((N + 1 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ N i, Measurable (a N · i) ∧ Integrable (a N · i) P ∧
        Integrable (fun ω ↦ (a N ω i) ^ 2) P) ∧
      (∀ N, iIndepFun (fun i : Fin (N + 1) ↦ fun ω ↦ a N ω i) P) ∧
      (∀ N i, ∫ ω, a N ω i ∂P = 0) ∧
      (∀ N i, ∫ ω, (a N ω i) ^ 2 ∂P = σ_a ^ 2) ∧
      ∀ᵐ ω ∂P, ¬ Tendsto (fun N ↦ vecInner ((orthBasisProj (V N)).mulVec (a N ω))
        ((orthBasisProj (V N)).mulVec (a N ω))) atTop (𝓝 0) := by
  let RowP (N : ℕ) : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) ↦ ps3Nu N
  let Ω : Type := (N : ℕ) → (Fin (N + 1) → ℝ)
  let P : Measure Ω := Measure.infinitePi RowP
  let V (N : ℕ) : Matrix (Fin (N + 1)) (Fin 1) ℝ := fun _ _ ↦ 1
  let a (N : ℕ) (ω : Ω) (i : Fin (N + 1)) : ℝ := ω N i
  have hV (N : ℕ) : (V N)ᵀ * V N = ((N + 1 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r s; fin_cases r; fin_cases s
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]; dsimp [V]; simp
  have hrow_mp (N : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω N) P (RowP N) :=
    ps3_measurePreserving_eval_infinitePi RowP N
  have hcoord_mp (N : ℕ) (i : Fin (N + 1)) :
      MeasurePreserving (fun ω : Ω ↦ a N ω i) P (ps3Nu N) :=
    (measurePreserving_eval (fun _ : Fin (N + 1) ↦ ps3Nu N) i).comp (hrow_mp N)
  have hmeas (N : ℕ) (i : Fin (N + 1)) : Measurable (fun ω : Ω ↦ a N ω i) :=
    (hcoord_mp N i).measurable
  have hint1 (N : ℕ) (i : Fin (N + 1)) : Integrable (fun ω : Ω ↦ a N ω i) P :=
    (hcoord_mp N i).integrable_comp_of_integrable (integrable_ps3Nu N fun x ↦ x)
  have hint2 (N : ℕ) (i : Fin (N + 1)) : Integrable (fun ω : Ω ↦ (a N ω i) ^ 2) P :=
    (hcoord_mp N i).integrable_comp_of_integrable (integrable_ps3Nu N fun x ↦ x ^ 2)
  have hindep (N : ℕ) : iIndepFun (fun i : Fin (N + 1) ↦ fun ω ↦ a N ω i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas N i).aemeasurable).mpr ?_
    have hmap : P.map (fun ω i ↦ a N ω i) = RowP N := (hrow_mp N).map_eq
    rw [hmap]
    exact congrArg Measure.pi (funext fun i ↦ (hcoord_mp N i).map_eq.symm)
  have hmean (N : ℕ) (i : Fin (N + 1)) : ∫ ω, a N ω i ∂P = 0 := by
    calc ∫ ω, a N ω i ∂P
        = ∫ x : ℝ, x ∂(P.map (fun ω ↦ a N ω i)) :=
          (integral_map (hmeas N i).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x : ℝ, x ∂(ps3Nu N) := by rw [(hcoord_mp N i).map_eq]
      _ = 0 := ps3Nu_mean_zero N
  have hvar (N : ℕ) (i : Fin (N + 1)) : ∫ ω, (a N ω i) ^ 2 ∂P = (1 : ℝ) ^ 2 := by
    calc ∫ ω, (a N ω i) ^ 2 ∂P
        = ∫ x : ℝ, x ^ 2 ∂(P.map (fun ω ↦ a N ω i)) :=
          (integral_map (hmeas N i).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂(ps3Nu N) := by rw [(hcoord_mp N i).map_eq]
      _ = (1 : ℝ) ^ 2 := by rw [ps3Nu_var_one N, one_pow]
  let BadRow (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
    {x | 1 / 4 ≤ vecInner ((orthBasisProj (V N)).mulVec x) ((orthBasisProj (V N)).mulVec x)}
  have hBadRow_meas (N : ℕ) : MeasurableSet (BadRow N) := by
    have hfn : Measurable (fun x : Fin (N + 1) → ℝ ↦
        vecInner ((orthBasisProj (V N)).mulVec x) ((orthBasisProj (V N)).mulVec x)) := by
      simp_rw [vecInner_orthBasisProj_self (Nat.succ_pos N) (hV N), Fin.sum_univ_one,
        vecInner_def, V]
      fun_prop
    exact measurableSet_le measurable_const hfn
  have hBadRow_ge {N : ℕ} (hN6 : 6 ≤ N) :
      (3 / 16 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹ ≤ (RowP N).real (BadRow N) := by
    let m : ℝ := ((N + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have hN1 : 1 ≤ N := by omega
    have hm_gt1 : 1 < m := by dsimp [m]; exact_mod_cast Nat.succ_lt_succ hN1
    let S_ex (i : Fin (N + 1)) (x : Fin (N + 1) → ℝ) : ℝ := ∑ j ∈ Finset.univ.erase i, x j
    let G (i : Fin (N + 1)) : Set (Fin (N + 1) → ℝ) :=
      {x | |S_ex i x| ≤ m / 2} ∩ ⋂ j ∈ Finset.univ.erase i, {x | |x j| ≤ 1}
    let D (i : Fin (N + 1)) : Set (Fin (N + 1) → ℝ) := {x | m ≤ |x i|} ∩ G i
    have hD_sub (i : Fin (N + 1)) : D i ⊆ BadRow N := by
      rintro x ⟨hxi, hSi, _⟩
      have hxi' : m ≤ |x i| := hxi
      have hSi' : |S_ex i x| ≤ m / 2 := hSi
      have htri : m / 2 ≤ |∑ j : Fin (N + 1), x j| := by
        have hsplit : ∑ j : Fin (N + 1), x j = x i + S_ex i x :=
          (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
        rw [hsplit]
        have hsub := abs_sub_abs_le_abs_sub (x i) (-S_ex i x)
        rw [sub_neg_eq_add, abs_neg] at hsub
        linarith
      have hhalf : (1 / 2 : ℝ) ≤ |m⁻¹ * ∑ j : Fin (N + 1), x j| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
        calc (1 / 2 : ℝ) = m⁻¹ * (m / 2) := by field_simp [hm_pos.ne']
          _ ≤ m⁻¹ * |∑ j : Fin (N + 1), x j| := mul_le_mul_of_nonneg_left htri (by positivity)
      have hsq : (1 / 4 : ℝ) ≤ (m⁻¹ * ∑ j : Fin (N + 1), x j) ^ 2 := by
        nlinarith [sq_abs (m⁻¹ * ∑ j : Fin (N + 1), x j)]
      dsimp only [BadRow, Set.mem_ofPred_eq]
      rw [vecInner_orthBasisProj_self (Nat.succ_pos N) (hV N), Fin.sum_univ_one, vecInner_def]
      simpa [V, m] using hsq
    have hD_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (N + 1))) D := by
      intro i _ k _ hik
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxk
      have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have hle1 : |x k| ≤ 1 := Set.mem_iInter₂.mp hxi.2.2 k hki
      have hgem : m ≤ |x k| := hxk.1
      linarith
    have hD_meas (i : Fin (N + 1)) : MeasurableSet (D i) := by
      have hm1 : MeasurableSet {x : Fin (N + 1) → ℝ | m ≤ |x i|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
      have hm2 : MeasurableSet {x : Fin (N + 1) → ℝ | |S_ex i x| ≤ m / 2} :=
        measurableSet_le (continuous_abs.measurable.comp
          (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j)) measurable_const
      have hm3 : MeasurableSet (⋂ j ∈ Finset.univ.erase i, {x : Fin (N + 1) → ℝ | |x j| ≤ 1}) :=
        MeasurableSet.biInter (Finset.univ.erase i).countable_toSet fun j _ ↦
          measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
      exact hm1.inter (hm2.inter hm3)
    let ms (j : Fin (N + 1)) : MeasurableSpace (Fin (N + 1) → ℝ) :=
      MeasurableSpace.comap (fun x : Fin (N + 1) → ℝ ↦ x j) inferInstance
    have hiInd : iIndep ms (RowP N) := by
      have hpi : iIndepFun (fun (j : Fin (N + 1)) (x : Fin (N + 1) → ℝ) ↦ x j) (RowP N) :=
        iIndepFun_pi (X := fun _ z ↦ z) fun _ ↦ aemeasurable_id
      exact hpi.iIndep
    have hD_prod (i : Fin (N + 1)) :
        (RowP N) (D i) = (RowP N) {x | m ≤ |x i|} * (RowP N) (G i) := by
      have hdisj : Disjoint ({i} : Set (Fin (N + 1))) (Finset.univ.erase i : Set (Fin (N + 1))) :=
        by simp
      have hind_sub := indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le)
        hiInd hdisj
      have hleft_m : MeasurableSet[⨆ j ∈ ({i} : Set (Fin (N + 1))), ms j] {x | m ≤ |x i|} := by
        have hxi_m : Measurable[ms i] (fun x : Fin (N + 1) → ℝ ↦ x i) := comap_measurable _
        have hxi_m' : Measurable[⨆ j ∈ ({i} : Set (Fin (N + 1))), ms j]
            (fun x : Fin (N + 1) → ℝ ↦ x i) :=
          hxi_m.mono (le_iSup₂ (f := fun j _ ↦ ms j) i (Set.mem_singleton i)) le_rfl
        exact measurableSet_le measurable_const (continuous_abs.measurable.comp hxi_m')
      have hright_m : MeasurableSet[⨆ j ∈ (Finset.univ.erase i : Set (Fin (N + 1))), ms j]
          (G i) := by
        let mT := ⨆ j ∈ (Finset.univ.erase i : Set (Fin (N + 1))), ms j
        have hxj_m (j : Fin (N + 1)) (hj : j ∈ Finset.univ.erase i) :
            Measurable[mT] (fun x : Fin (N + 1) → ℝ ↦ x j) :=
          (comap_measurable _).mono (le_iSup₂ (f := fun k _ ↦ ms k) j hj) le_rfl
        have hS_m : Measurable[mT] (S_ex i) :=
          Finset.measurable_fun_sum _ fun j hj ↦ hxj_m j hj
        have h1_m : MeasurableSet[mT] {x : Fin (N + 1) → ℝ | |S_ex i x| ≤ m / 2} :=
          measurableSet_le (continuous_abs.measurable.comp hS_m) measurable_const
        have h2_m : MeasurableSet[mT]
            (⋂ j ∈ Finset.univ.erase i, {x : Fin (N + 1) → ℝ | |x j| ≤ 1}) :=
          MeasurableSet.biInter (Finset.univ.erase i).countable_toSet fun j hj ↦
            measurableSet_le (continuous_abs.measurable.comp (hxj_m j hj)) measurable_const
        exact h1_m.inter h2_m
      have hind_eq : (RowP N) ({x | m ≤ |x i|} ∩ G i) =
          (RowP N) {x | m ≤ |x i|} * (RowP N) (G i) := by
        simpa [Kernel.const_apply, ae_iff] using hind_sub {x | m ≤ |x i|} (G i) hleft_m hright_m
      exact hind_eq
    have hcoord_row_mp (j : Fin (N + 1)) :
        MeasurePreserving (fun x : Fin (N + 1) → ℝ ↦ x j) (RowP N) (ps3Nu N) :=
      measurePreserving_eval (fun _ : Fin (N + 1) ↦ ps3Nu N) j
    have htail_j (j : Fin (N + 1)) :
        (RowP N).real {x | 1 < |x j|} = (2 * m ^ 2)⁻¹ := by
      have hpre : {x : Fin (N + 1) → ℝ | 1 < |x j|} =
          (fun x : Fin (N + 1) → ℝ ↦ x j) ⁻¹' {y : ℝ | 1 < |y|} := rfl
      rw [measureReal_def, hpre, (hcoord_row_mp j).measure_preimage
        (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet,
        ← measureReal_def]
      exact ps3Nu_real_tail_gt hN1
    have htail_m_j (j : Fin (N + 1)) :
        (RowP N).real {x | m ≤ |x j|} = (2 * m ^ 2)⁻¹ := by
      have hpre : {x : Fin (N + 1) → ℝ | m ≤ |x j|} =
          (fun x : Fin (N + 1) → ℝ ↦ x j) ⁻¹' {y : ℝ | m ≤ |y|} := rfl
      rw [measureReal_def, hpre, (hcoord_row_mp j).measure_preimage
        (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet,
        ← measureReal_def]
      exact ps3Nu_real_tail_ge hN1 m hm_gt1 le_rfl
    have hG_ge (i : Fin (N + 1)) : (3 / 8 : ℝ) ≤ (RowP N).real (G i) := by
      have hX_int1 (k : Fin (N + 1)) : Integrable (fun x : Fin (N + 1) → ℝ ↦ x k) (RowP N) :=
        (hcoord_row_mp k).integrable_comp_of_integrable (integrable_ps3Nu N fun y ↦ y)
      have hX_int2 (k : Fin (N + 1)) :
          Integrable (fun x : Fin (N + 1) → ℝ ↦ (x k) ^ 2) (RowP N) :=
        (hcoord_row_mp k).integrable_comp_of_integrable (integrable_ps3Nu N fun y ↦ y ^ 2)
      have hX_prod (k l : Fin (N + 1)) :
          Integrable (fun x : Fin (N + 1) → ℝ ↦ x k * x l) (RowP N) := by
        refine ((hX_int2 k).add (hX_int2 l)).mono'
          ((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|x k| - |x l|), sq_abs (x k), sq_abs (x l),
          mul_nonneg (abs_nonneg (x k)) (abs_nonneg (x l))]
      have hX_m0 (k : Fin (N + 1)) : ∫ x : Fin (N + 1) → ℝ, x k ∂(RowP N) = 0 := by
        have h0 := ps3Nu_mean_zero N
        rw [← (hcoord_row_mp k).map_eq, integral_map (hcoord_row_mp k).measurable.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)] at h0
        exact h0
      have hX_v1 (k : Fin (N + 1)) : ∫ x : Fin (N + 1) → ℝ, (x k) ^ 2 ∂(RowP N) = 1 := by
        have h2 := ps3Nu_var_one N
        rw [← (hcoord_row_mp k).map_eq,
          integral_map (hcoord_row_mp k).measurable.aemeasurable
            (continuous_pow 2).aestronglyMeasurable] at h2
        exact h2
      have hiInd_pi : iIndepFun (fun k (x : Fin (N + 1) → ℝ) ↦ x k) (RowP N) :=
        iIndepFun_pi (X := fun _ y ↦ y) fun _ ↦ aemeasurable_id
      have hS_sq_int : Integrable (fun x : Fin (N + 1) → ℝ ↦ (S_ex i x) ^ 2) (RowP N) := by
        have hs : Integrable (fun x : Fin (N + 1) → ℝ ↦
            ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, x k * x l) (RowP N) :=
          integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hX_prod k l
        exact hs.congr (ae_of_all _ fun x ↦ by simp only [S_ex, sq, Finset.sum_mul_sum])
      have hS_sq_val : ∫ x : Fin (N + 1) → ℝ, (S_ex i x) ^ 2 ∂(RowP N) = (N : ℝ) := by
        have hexp : (fun x : Fin (N + 1) → ℝ ↦ (S_ex i x) ^ 2) = fun x ↦
            ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, x k * x l := by
          ext x; simp only [S_ex, sq, Finset.sum_mul_sum]
        rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hX_prod k l]
        have hrow (k : Fin (N + 1)) (hk : k ∈ Finset.univ.erase i) :
            ∫ x : Fin (N + 1) → ℝ, ∑ l ∈ Finset.univ.erase i, x k * x l ∂(RowP N) = 1 := by
          rw [integral_finsetSum _ fun l _ ↦ hX_prod k l]
          have ht (l : Fin (N + 1)) : ∫ x : Fin (N + 1) → ℝ, x k * x l ∂(RowP N) =
              if l = k then 1 else 0 := by
            by_cases hkl : k = l
            · subst hkl; simp [← sq, hX_v1 k]
            · simp only [Ne.symm hkl, ↓reduceIte]
              rw [(hiInd_pi.indepFun hkl).integral_fun_mul_eq_mul_integral
                (measurable_pi_apply k).aestronglyMeasurable
                (measurable_pi_apply l).aestronglyMeasurable, hX_m0 k, hX_m0 l, mul_zero]
          simp_rw [ht, Finset.sum_ite_eq']
          exact ite_eq_left_iff.mpr fun hnk ↦ absurd hk hnk
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp
      have hchev : (RowP N).real {x | m / 2 < |S_ex i x|} ≤ 1 / 2 := by
        have hsub : {x : Fin (N + 1) → ℝ | m / 2 < |S_ex i x|} ⊆
            {x : Fin (N + 1) → ℝ | (m / 2) ^ 2 ≤ (S_ex i x) ^ 2} := fun x hx ↦ by
          rw [Set.mem_ofPred_eq, ← sq_abs (S_ex i x)]
          exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hx.le
        have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all (RowP N) fun x ↦
          sq_nonneg (S_ex i x)) hS_sq_int ((m / 2) ^ 2)
        have hm2_pos : 0 < (m / 2) ^ 2 := by positivity
        have hle1 : (RowP N).real {x | (m / 2) ^ 2 ≤ (S_ex i x) ^ 2} ≤ (N : ℝ) / (m / 2) ^ 2 :=
          (le_div_iff₀' hm2_pos).mpr (hmul.trans hS_sq_val.le)
        have hle2 : (N : ℝ) / (m / 2) ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm2_pos (by norm_num)]
          have hN6r : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
          dsimp [m]; push_cast; nlinarith
        exact (measureReal_mono hsub (measure_ne_top (RowP N) _)).trans (hle1.trans hle2)
      have hG_compl_sub : (G i)ᶜ ⊆ {x | m / 2 < |S_ex i x|} ∪
          (⋃ j ∈ Finset.univ.erase i, {x | 1 < |x j|}) := by
        intro x hx
        by_cases h1 : m / 2 < |S_ex i x|
        · exact Or.inl h1
        · refine Or.inr ?_
          by_contra h2
          apply hx
          refine ⟨not_lt.mp h1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
          change |x j| ≤ 1
          exact not_lt.mp fun hgt ↦ h2 (Set.mem_iUnion₂.mpr ⟨j, hj, hgt⟩)
      have hunion_le : (RowP N).real (⋃ j ∈ Finset.univ.erase i, {x | 1 < |x j|}) ≤ 1 / 8 := by
        have hbu := measureReal_biUnion_finset_le (μ := RowP N) (s := Finset.univ.erase i)
          (f := fun j ↦ {x : Fin (N + 1) → ℝ | 1 < |x j|})
        refine hbu.trans ?_
        simp_rw [htail_j]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        dsimp [m]; push_cast; nlinarith [sq_nonneg ((N : ℝ) - 1)]
      have hGc_le : (RowP N).real (G i)ᶜ ≤ 5 / 8 := by
        have h1 := measureReal_mono hG_compl_sub (measure_ne_top (RowP N) _)
        have h2 := measureReal_union_le (μ := RowP N) {x | m / 2 < |S_ex i x|}
          (⋃ j ∈ Finset.univ.erase i, {x | 1 < |x j|})
        linarith
      have hGm : MeasurableSet (G i) := by
        have hm2 : MeasurableSet {x : Fin (N + 1) → ℝ | |S_ex i x| ≤ m / 2} :=
          measurableSet_le (continuous_abs.measurable.comp
            (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j)) measurable_const
        have hm3 : MeasurableSet (⋂ j ∈ Finset.univ.erase i, {x : Fin (N + 1) → ℝ | |x j| ≤ 1}) :=
          MeasurableSet.biInter (Finset.univ.erase i).countable_toSet fun j _ ↦
            measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j))
              measurable_const
        exact hm2.inter hm3
      rw [measureReal_compl hGm, probReal_univ] at hGc_le
      linarith
    have hD_ge (i : Fin (N + 1)) : (3 / 16 : ℝ) * m ^ (-2 : ℝ) ≤ (RowP N).real (D i) := by
      have hrw : (RowP N).real (D i) = (RowP N).real {x | m ≤ |x i|} * (RowP N).real (G i) := by
        simp only [measureReal_def, hD_prod i, ENNReal.toReal_mul]
      have hpow : (2 * m ^ 2)⁻¹ * (3 / 8 : ℝ) = (3 / 16 : ℝ) * m ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
        ring
      rw [hrw, htail_m_j i, ← hpow]
      exact mul_le_mul_of_nonneg_left (hG_ge i) (by positivity)
    have hsum_D : (3 / 16 : ℝ) * m⁻¹ ≤ (RowP N).real (⋃ i : Fin (N + 1), D i) := by
      have hU_eq : (⋃ i : Fin (N + 1), D i) = ⋃ i ∈ (Finset.univ : Finset (Fin (N + 1))), D i := by
        ext x; simp
      rw [hU_eq, measureReal_def, measure_biUnion_finset hD_disj (fun i _ ↦ hD_meas i),
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (RowP N) _)]
      have hterm : ∑ i : Fin (N + 1), (RowP N).real (D i) ≥
          ∑ _i : Fin (N + 1), (3 / 16 : ℝ) * m ^ (-2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hD_ge i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        measureReal_def] at hterm ⊢
      refine (le_trans ?_ hterm)
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
      have hm_eq : ((N + 1 : ℕ) : ℝ) = m := rfl
      rw [hm_eq]; field_simp [hm_pos.ne']; rfl
    have hU_sub : (⋃ i : Fin (N + 1), D i) ⊆ BadRow N := Set.iUnion_subset hD_sub
    exact hsum_D.trans (measureReal_mono hU_sub (measure_ne_top (RowP N) _))
  let Ev (N : ℕ) : Set Ω := (fun ω : Ω ↦ ω N) ⁻¹' (BadRow N)
  have hEv_meas (N : ℕ) : MeasurableSet (Ev N) :=
    (hBadRow_meas N).preimage (measurable_pi_apply N)
  have hInd_inf : iIndepFun (fun (N : ℕ) (ω : Ω) ↦ ω N) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hIndEv : iIndepSet Ev P := by
    rw [iIndepSet_iff_iIndep]
    simp_rw [Ev, Set.preimage, MeasurableSpace.generateFrom_singleton]
    rw [← @iIndepFun_iff_iIndep _ _ _ _ (fun _ ↦ ⊤)]
    refine hInd_inf.comp (mγ := fun _ ↦ ⊤) (fun N x ↦ x ∈ BadRow N) fun N s _ ↦ ?_
    by_cases hT : True ∈ s <;> by_cases hF : False ∈ s
    · convert MeasurableSet.univ; ext x; by_cases hx : x ∈ BadRow N <;> simp [hx, hT, hF]
    · convert hBadRow_meas N; ext x; by_cases hx : x ∈ BadRow N <;> simp [hx, hT, hF]
    · convert (hBadRow_meas N).compl; ext x; by_cases hx : x ∈ BadRow N <;> simp [hx, hT, hF]
    · convert MeasurableSet.empty; ext x; by_cases hx : x ∈ BadRow N <;> simp [hx, hT, hF]
  have htop : ∑' N : ℕ, P (Ev N) = ⊤ := by
    by_contra hne
    have hsum_le : ∀ S : Finset ℕ, ∑ N ∈ S, P.real (Ev N) ≤ (∑' N : ℕ, P (Ev N)).toReal := by
      intro S
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun N _ ↦ measure_ne_top P _)]
      exact ENNReal.toReal_mono hne (sum_le_tsum S)
    have hsum : Summable (fun N : ℕ ↦ P.real (Ev N)) :=
      summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hsum_le
    have hsum6 : Summable (fun k : ℕ ↦ P.real (Ev (k + 6))) := (summable_nat_add_iff 6).mpr hsum
    have hsum_inv7 : Summable (fun k : ℕ ↦ ((k + 7 : ℕ) : ℝ)⁻¹) := by
      have hmul : Summable (fun k : ℕ ↦ (3 / 16 : ℝ) * ((k + 7 : ℕ) : ℝ)⁻¹) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum6
        have hpre : P.real (Ev (k + 6)) = (RowP (k + 6)).real (BadRow (k + 6)) := by
          rw [measureReal_def, measureReal_def,
            (hrow_mp (k + 6)).measure_preimage (hBadRow_meas _).nullMeasurableSet]
        rw [hpre]
        exact (hBadRow_ge (by omega : 6 ≤ k + 6)).trans_eq rfl
      exact (summable_mul_left_iff (by norm_num : (3 / 16 : ℝ) ≠ 0)).mp hmul
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 7).mp hsum_inv7)
  have hlim1 : P (Filter.limsup Ev atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEv_meas hIndEv htop
  have hlim_meas : MeasurableSet (Filter.limsup Ev atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hEv_meas _
  have hc0 : P (Filter.limsup Ev atTop)ᶜ = 0 := by
    rw [measure_compl hlim_meas (measure_ne_top P _), hlim1, measure_univ, tsub_self]
  have hae : ∀ᵐ ω ∂P, ¬ Tendsto (fun N ↦ vecInner ((orthBasisProj (V N)).mulVec (a N ω))
      ((orthBasisProj (V N)).mulVec (a N ω))) atTop (𝓝 0) := by
    refine (ae_iff.mpr hc0).mono fun ω hω ht ↦ ?_
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (1 / 4) (by norm_num))
    rcases Set.mem_iUnion.mp ((Set.mem_iInter.mp hω) M) with ⟨N, hNM⟩
    rcases Set.mem_iUnion.mp hNM with ⟨hge, hmem⟩
    have hlt := hM N hge
    have hge14 : 1 / 4 ≤ vecInner ((orthBasisProj (V N)).mulVec (a N ω))
        ((orthBasisProj (V N)).mulVec (a N ω)) := hmem
    linarith
  exact ⟨Ω, inferInstance, P, inferInstance, V, a, 1, one_pos, hV,
    fun N i ↦ ⟨hmeas N i, hint1 N i, hint2 N i⟩, hindep, hmean, hvar, hae⟩

end Papers.arxiv_2305_08754
