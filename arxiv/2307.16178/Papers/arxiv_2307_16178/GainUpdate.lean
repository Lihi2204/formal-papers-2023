module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Quick Gain Updates for Perturbed Static Output Feedback Control

This module formalizes the least-squares gain-update design and SVD perturbation parameterization
from MirSaleh Bahavarnia and Ahmad F. Taha, *"Quick Updates for the Perturbed Static Output
Feedback Control Problem in Linear Systems with Applications to Power Systems"*
(`arXiv:2307.16178v5`), inside `namespace Papers.arxiv_2307_16178` under standard Lean axioms.

## Main declarations

- **Vectorization and Frobenius norm equivalence**:
  `frobenius_norm_sq_eq_vec_dotProduct`, `kronecker_mulVec_vec_eq` (reusing canonical
  `Matrix.vecLinearEquiv` for inverse vectorization).
- **Least-squares formulation and closed-form optimal update**:
  `sofUpdateObjective`, `vecLeastSquaresObjective`,
  `sofUpdateObjective_eq_vecLeastSquaresObjective`, `pinv_kronecker`, `gOpt`, `gainUpdateOpt`,
  `vec_gainUpdateOpt_eq_gOpt`, `gainUpdateOpt_eq_vecLinearEquiv_symm_gOpt`,
  `rank_kronecker_transpose`, `isMinOn_sofUpdateObjective_gainUpdateOpt`,
  `eq_gainUpdateOpt_of_isMinOn`, `residualProjector`, `optUpdateCost`,
  `residualProjector_transpose_mul_self`, `residualProjector_isIdempotent`,
  `optUpdateCost_eq_dotProduct`.
- **SVD structure of the residual projector**:
  `blockZeroId`, `svdLeftInverseMatrix`, `kroneckerLeftSVDFactor`, `kroneckerRightSVDFactor`,
  `lemma1_residualProjector_svd`, `lemma1_kronecker_isUnitaryFullSVD`.
- **Perturbation parameterization, square counterexample, and converse cost identity**:
  `stackCosSin`, `svdPerturbation`, `errata2_square_counterexample`,
  `proposition1_perturbation_param_general`, `proposition1_perturbation_param`,
  `optUpdateCost_of_perturbation_param`.
- **SVD formula for the optimal gain update**:
  `corollary1_gainUpdateOpt_svd`.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 3.2 (`root.tex:158-189`), Section 4
  (`root.tex:190-235`), Appendix A (`root.tex:672-693`), and Appendix B (`root.tex:694-721`):
  - Equations `(10)`–`(15)` and Assumption 1 (`root.tex:161-188`): `sofUpdateObjective`,
    `vecLeastSquaresObjective`, `sofUpdateObjective_eq_vecLeastSquaresObjective`,
    `pinv_kronecker`, `gOpt`, `gainUpdateOpt`, `vec_gainUpdateOpt_eq_gOpt`,
    `gainUpdateOpt_eq_vecLinearEquiv_symm_gOpt`, `isMinOn_sofUpdateObjective_gainUpdateOpt`,
    `eq_gainUpdateOpt_of_isMinOn`, `residualProjector`, `optUpdateCost`,
    `residualProjector_transpose_mul_self`, `optUpdateCost_eq_dotProduct`.
  - Lemma 1 (Equation `(16)`, `root.tex:196-205`) and Appendix A (`root.tex:672-693`):
    `blockZeroId`, `kroneckerLeftSVDFactor`, `kroneckerRightSVDFactor`,
    `lemma1_residualProjector_svd`, `lemma1_kronecker_isUnitaryFullSVD`.
  - Proposition 1 (Equations `(17)` and `(18)`, `root.tex:209-222`) and Appendix B
    (`root.tex:694-721`): `stackCosSin`, `svdPerturbation`, `proposition1_perturbation_param`,
    `proposition1_perturbation_param_general`, `optUpdateCost_of_perturbation_param`,
    `errata2_square_counterexample`.
  - Corollary 1 (`root.tex:224-234`): `svdLeftInverseMatrix`, `corollary1_gainUpdateOpt_svd`.

## Formalization Notes

- In `arXiv:2307.16178v5`, Proposition 1 (`root.tex:209-218`, Equations `(17)`–`(18)`) states that
  under Assumption 1 (`B` full column rank, `C` full row rank), any norm-bounded perturbation
  `Δ ∈ ℝ^{n × n}` with `0 < ‖Δ‖_F ≤ ρ` admits unit vectors `φ_c ∈ ℝ^{m p}` and
  `φ_s ∈ ℝ^{n^2 - m p}` realizing `(17)`. When `p * m = n * n` (for example `n = m = p = 2`,
  `A = 0`, `B = I_2`, `C = I_2`, `F = -I_2`, `ρ = 1`, `Δ = (1 / 2) • I_2`, which satisfies both
  Hurwitz stability of `A + B F C` and Assumption 1), `n * n - p * m = 0`, so no unit vector
  `φ_s` exists (`errata2_square_counterexample`). Both the repaired theorem under
  `0 < m`, `0 < p`, `p * m < n * n` (`proposition1_perturbation_param`) and the general version
  (`proposition1_perturbation_param_general`) are proved below, selecting canonical basis vectors
  on boundary cases `θ ∈ {0, 1}`.
-/

public section

namespace Papers.arxiv_2307_16178

open scoped Matrix Matrix.Norms.Frobenius Kronecker ComplexOrder

/-! ### 1. Frobenius–Euclidean Vectorization Identities -/

/-- The squared Frobenius norm of a real matrix equals the Euclidean dot product of its
vectorization with itself. -/
theorem frobenius_norm_sq_eq_vec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = dotProduct X.vec X.vec := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vec_dotProduct_vec]
  rfl

/-- Vectorization identity `(Cᵀ ⊗ₖ B) *ᵥ G.vec = (B * G * C).vec`. -/
theorem kronecker_mulVec_vec_eq {n m p : Type*} [Fintype m] [Fintype p]
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (G : Matrix m p ℝ) :
    (Cᵀ ⊗ₖ B) *ᵥ G.vec = (B * G * C).vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-! ### 2. Least-Squares Formulation and Closed-Form Optimal Update -/

/-- The squared Frobenius-norm objective `‖B * G * C + Δ‖ ^ 2` for updating a static output
feedback gain by `G` under plant perturbation `Δ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sofUpdateObjective {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  ‖B * G * C + Δ‖ ^ 2

/-- Definitional unfolding of `sofUpdateObjective`. -/
theorem sofUpdateObjective_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) :
    sofUpdateObjective B C Δ G = ‖B * G * C + Δ‖ ^ 2 := rfl

/-- Evaluating `sofUpdateObjective` at the zero gain update gives `‖Δ‖ ^ 2`. -/
@[simp, grind =]
theorem sofUpdateObjective_zero_gain {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    sofUpdateObjective B C Δ 0 = ‖Δ‖ ^ 2 := by
  simp [sofUpdateObjective_def]

/-- The vectorized Euclidean least-squares objective `dotProduct (H *ᵥ g + δ) (H *ᵥ g + δ)`. -/
@[expose, nolint defsWithUnderscore]
def vecLeastSquaresObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (δ : ι → ℝ) (g : κ → ℝ) : ℝ :=
  dotProduct (H *ᵥ g + δ) (H *ᵥ g + δ)

/-- Definitional unfolding of `vecLeastSquaresObjective`. -/
theorem vecLeastSquaresObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (δ : ι → ℝ) (g : κ → ℝ) :
    vecLeastSquaresObjective H δ g = dotProduct (H *ᵥ g + δ) (H *ᵥ g + δ) := rfl

/-- Evaluating `vecLeastSquaresObjective` at `0` gives `dotProduct δ δ`. -/
@[simp, grind =]
theorem vecLeastSquaresObjective_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (δ : ι → ℝ) :
    vecLeastSquaresObjective H δ 0 = dotProduct δ δ := by
  simp [vecLeastSquaresObjective_def]

/-- Equivalence between the matrix Frobenius-norm gain-update objective and the vectorized
least-squares objective with design matrix `Cᵀ ⊗ₖ B`. -/
theorem sofUpdateObjective_eq_vecLeastSquaresObjective {n m p : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin p) ℝ) :
    sofUpdateObjective B C Δ G =
      vecLeastSquaresObjective (Cᵀ ⊗ₖ B) Δ.vec G.vec := by
  rw [sofUpdateObjective_def, frobenius_norm_sq_eq_vec_dotProduct, Matrix.vec_add,
    ← kronecker_mulVec_vec_eq, vecLeastSquaresObjective_def]

/-- Over any star-ordered field, the Moore–Penrose pseudoinverse distributes over Kronecker
products: `(A ⊗ₖ D).pinv = A.pinv ⊗ₖ D.pinv`. -/
theorem pinv_kronecker {R l m p q : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype l] [Fintype m] [Fintype p] [Fintype q]
    (A : Matrix l m R) (D : Matrix p q R) :
    (A ⊗ₖ D).pinv = A.pinv ⊗ₖ D.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_pinv_mul_self, Matrix.mul_pinv_mul_self]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.pinv_mul_self_mul_pinv, Matrix.pinv_mul_self_mul_pinv]
  · rw [← Matrix.mul_kronecker_mul]
    exact (Matrix.isHermitian_mul_pinv A).kronecker (Matrix.isHermitian_mul_pinv D)
  · rw [← Matrix.mul_kronecker_mul]
    exact (Matrix.isHermitian_pinv_mul A).kronecker (Matrix.isHermitian_pinv_mul D)

/-- Closed-form optimal vectorized gain update `-((Cᵀ.pinv ⊗ₖ B.pinv) *ᵥ Δ.vec)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gOpt {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    Fin p × Fin m → ℝ :=
  -((Cᵀ.pinv ⊗ₖ B.pinv) *ᵥ Δ.vec)

/-- Definitional unfolding of `gOpt`. -/
theorem gOpt_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    gOpt B C Δ = -((Cᵀ.pinv ⊗ₖ B.pinv) *ᵥ Δ.vec) := rfl

/-- At zero perturbation, `gOpt` vanishes. -/
@[simp, grind =]
theorem gOpt_zero {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    gOpt B C 0 = 0 := by
  simp [gOpt_def]

/-- Closed-form optimal static output feedback gain update `-B.pinv * Δ * (Cᵀ.pinv)ᵀ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gainUpdateOpt {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  -B.pinv * Δ * (Cᵀ.pinv)ᵀ

/-- Definitional unfolding of `gainUpdateOpt`. -/
theorem gainUpdateOpt_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    gainUpdateOpt B C Δ = -B.pinv * Δ * (Cᵀ.pinv)ᵀ := rfl

/-- At zero perturbation, `gainUpdateOpt` vanishes. -/
@[simp, grind =]
theorem gainUpdateOpt_zero {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    gainUpdateOpt B C 0 = 0 := by
  simp [gainUpdateOpt_def]

/-- Vectorizing `gainUpdateOpt B C Δ` recovers `gOpt B C Δ`. -/
theorem vec_gainUpdateOpt_eq_gOpt {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    (gainUpdateOpt B C Δ).vec = gOpt B C Δ := by
  rw [gainUpdateOpt_def, Matrix.neg_mul, Matrix.neg_mul, Matrix.vec_neg,
    ← Matrix.kronecker_mulVec_vec, gOpt_def]

/-- Inverse-vectorizing `gOpt B C Δ` via `(Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm`
yields `gainUpdateOpt B C Δ`. -/
theorem gainUpdateOpt_eq_vecLinearEquiv_symm_gOpt {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    gainUpdateOpt B C Δ = (Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm (gOpt B C Δ) := by
  rw [← vec_gainUpdateOpt_eq_gOpt, Matrix.vecLinearEquiv_symm_vec]

/-- Under full column rank of `B` and full row rank of `C`, `Cᵀ ⊗ₖ B` has full column rank
`p * m`. -/
theorem rank_kronecker_transpose {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hB : B.rank = m) (hC : C.rank = p) :
    (Cᵀ ⊗ₖ B).rank = p * m := by
  rw [Matrix.rank_kronecker, Matrix.rank_transpose, hC, hB]

private lemma vecLeastSquaresObjective_eq_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (H : Matrix ι κ ℝ) (δ : ι → ℝ) (g : κ → ℝ) :
    vecLeastSquaresObjective H δ g =
      ‖H.toEuclideanLin (WithLp.toLp 2 g) - WithLp.toLp 2 (-δ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, vecLeastSquaresObjective_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply, sub_eq_add_neg, sq]

private lemma toLp_vec_gainUpdateOpt {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    WithLp.toLp 2 (gainUpdateOpt B C Δ).vec =
      (Cᵀ ⊗ₖ B).pinv.toEuclideanLin (WithLp.toLp 2 (-Δ.vec)) := by
  apply (WithLp.ofLp_injective 2)
  rw [WithLp.ofLp_toLp, vec_gainUpdateOpt_eq_gOpt, gOpt_def, ← pinv_kronecker]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_neg]

/-- `gainUpdateOpt B C Δ` globally minimizes `sofUpdateObjective B C Δ`. -/
theorem isMinOn_sofUpdateObjective_gainUpdateOpt {n m p : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ G : Matrix (Fin m) (Fin p) ℝ,
      sofUpdateObjective B C Δ (gainUpdateOpt B C Δ) ≤ sofUpdateObjective B C Δ G := by
  intro G
  rw [sofUpdateObjective_eq_vecLeastSquaresObjective,
    sofUpdateObjective_eq_vecLeastSquaresObjective,
    vecLeastSquaresObjective_eq_norm_sq, vecLeastSquaresObjective_eq_norm_sq,
    toLp_vec_gainUpdateOpt]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.isLeastSquaresSol_pinv (Cᵀ ⊗ₖ B) (WithLp.toLp 2 (-Δ.vec)) (WithLp.toLp 2 G.vec)) 2

/-- Under full column rank of `B` and full row rank of `C`, `gainUpdateOpt B C Δ` is the
unique global minimizer of `sofUpdateObjective B C Δ`. -/
theorem eq_gainUpdateOpt_of_isMinOn {n m p : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    {G₀ : Matrix (Fin m) (Fin p) ℝ} (hB : B.rank = m) (hC : C.rank = p)
    (hmin : ∀ G : Matrix (Fin m) (Fin p) ℝ,
      sofUpdateObjective B C Δ G₀ ≤ sofUpdateObjective B C Δ G) :
    G₀ = gainUpdateOpt B C Δ := by
  let H : Matrix (Fin n × Fin n) (Fin p × Fin m) ℝ := Cᵀ ⊗ₖ B
  let b : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (-Δ.vec)
  have hls : H.IsLeastSquaresSol b (WithLp.toLp 2 G₀.vec) := by
    intro y
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy : y = WithLp.toLp 2
        (((Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm y.ofLp).vec) := by
      rw [← Matrix.coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]
    rw [hy, ← vecLeastSquaresObjective_eq_norm_sq, ← vecLeastSquaresObjective_eq_norm_sq,
      ← sofUpdateObjective_eq_vecLeastSquaresObjective,
      ← sofUpdateObjective_eq_vecLeastSquaresObjective]
    exact hmin ((Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm y.ofLp)
  have heq : H.toEuclideanLin (WithLp.toLp 2 G₀.vec) =
      H.toEuclideanLin (WithLp.toLp 2 (gainUpdateOpt B C Δ).vec) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls, toLp_vec_gainUpdateOpt,
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hmulVec : H *ᵥ G₀.vec = H *ᵥ (gainUpdateOpt B C Δ).vec := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp heq
  have hinj : Function.Injective H.mulVec := by
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
      Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    exact rank_kronecker_transpose B C hB hC
  exact Matrix.vec_inj.mp (hinj hmulVec)

/-- The orthogonal projector `1 - H * H.pinv` onto the orthogonal complement of the column space
of `H`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def residualProjector {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  1 - H * H.pinv

/-- Definitional unfolding of `residualProjector`. -/
theorem residualProjector_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι κ ℝ) :
    residualProjector H = 1 - H * H.pinv := rfl

/-- The residual projector of the zero matrix is the identity matrix. -/
@[simp, grind =]
theorem residualProjector_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] :
    residualProjector (0 : Matrix ι κ ℝ) = 1 := by
  simp [residualProjector_def]

/-- The minimum squared Frobenius-norm update cost `sofUpdateObjective B C Δ (gainUpdateOpt B C Δ)`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def optUpdateCost {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sofUpdateObjective B C Δ (gainUpdateOpt B C Δ)

/-- Definitional unfolding of `optUpdateCost`. -/
theorem optUpdateCost_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    optUpdateCost B C Δ = sofUpdateObjective B C Δ (gainUpdateOpt B C Δ) := rfl

/-- The minimum update cost at zero perturbation is `0`. -/
@[simp, grind =]
theorem optUpdateCost_zero {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    optUpdateCost B C 0 = 0 := by
  simp [optUpdateCost_def]

private lemma residualProjector_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι κ ℝ) :
    (residualProjector H)ᵀ = residualProjector H := by
  rw [residualProjector_def, Matrix.transpose_sub, Matrix.transpose_one]
  have hH : (H * H.pinv)ᵀ = H * H.pinv := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_pinv H
  rw [hH]

/-- The residual projector `1 - H * H.pinv` is idempotent. -/
theorem residualProjector_isIdempotent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι κ ℝ) :
    residualProjector H * residualProjector H = residualProjector H := by
  rw [residualProjector_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have hid : (H * H.pinv) * (H * H.pinv) = H * H.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  rw [hid]
  abel

/-- The residual projector `P = 1 - H * H.pinv` satisfies `Pᵀ * P = P`. -/
theorem residualProjector_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (H : Matrix ι κ ℝ) :
    (residualProjector H)ᵀ * residualProjector H = residualProjector H := by
  rw [residualProjector_transpose, residualProjector_isIdempotent]

private lemma dotProduct_mulVec_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]

/-- Quadratic-form expression `dotProduct Δ.vec (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec)` for the
minimum update cost. -/
theorem optUpdateCost_eq_dotProduct {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    optUpdateCost B C Δ = dotProduct Δ.vec (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec) := by
  let H := Cᵀ ⊗ₖ B
  have hres : H *ᵥ (gainUpdateOpt B C Δ).vec + Δ.vec = residualProjector H *ᵥ Δ.vec := by
    rw [vec_gainUpdateOpt_eq_gOpt, gOpt_def, ← pinv_kronecker, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, residualProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [optUpdateCost_def, sofUpdateObjective_eq_vecLeastSquaresObjective,
    vecLeastSquaresObjective_def, hres, dotProduct_mulVec_left, Matrix.mulVec_mulVec,
    residualProjector_transpose_mul_self]

/-! ### 3. SVD Structure of the Residual Projector -/

/-- The `N × N` diagonal projection matrix with `0` on the first `k` diagonal entries and `1` on
the remaining `N - k` diagonal entries. -/
@[expose, nolint defsWithUnderscore]
def blockZeroId (k N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) < k then 0 else 1

/-- Definitional unfolding of `blockZeroId`. -/
theorem blockZeroId_def (k N : ℕ) :
    blockZeroId k N = Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) < k then 0 else 1 := rfl

/-- Entrywise evaluation of `blockZeroId`. -/
@[simp, grind =]
theorem blockZeroId_apply (k N : ℕ) (i j : Fin N) :
    blockZeroId k N i j = if i = j then (if (i : ℕ) < k then 0 else 1) else 0 := by
  simp [blockZeroId_def, Matrix.diagonal_apply]

/-- When `k = 0`, `blockZeroId 0 N` is the identity matrix. -/
@[simp, grind =]
theorem blockZeroId_zero (N : ℕ) : blockZeroId 0 N = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- The `k × N` left-pseudoinverse singular-value matrix placing `(σ i)⁻¹` on the leading `k`
diagonal entries (`k ≤ N`) and `0` elsewhere. -/
@[expose, nolint defsWithUnderscore]
noncomputable def svdLeftInverseMatrix {k N : ℕ} (hkN : k ≤ N) (σ : Fin (min N k) → ℝ) :
    Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of fun (i : Fin k) (j : Fin N) ↦
    if h : (i : ℕ) = (j : ℕ) then
      (σ ⟨Fin.castLE hkN i, Nat.lt_min.2 ⟨h ▸ j.2, i.2⟩⟩)⁻¹
    else 0

/-- Definitional unfolding of `svdLeftInverseMatrix`. -/
theorem svdLeftInverseMatrix_def {k N : ℕ} (hkN : k ≤ N) (σ : Fin (min N k) → ℝ) :
    svdLeftInverseMatrix hkN σ = Matrix.of fun (i : Fin k) (j : Fin N) ↦
      if h : (i : ℕ) = (j : ℕ) then
        (σ ⟨Fin.castLE hkN i, Nat.lt_min.2 ⟨h ▸ j.2, i.2⟩⟩)⁻¹
      else 0 := rfl

/-- Entrywise evaluation of `svdLeftInverseMatrix`. -/
@[simp, grind =]
theorem svdLeftInverseMatrix_apply {k N : ℕ} (hkN : k ≤ N) (σ : Fin (min N k) → ℝ)
    (i : Fin k) (j : Fin N) :
    svdLeftInverseMatrix hkN σ i j =
      if h : (i : ℕ) = (j : ℕ) then
        (σ ⟨Fin.castLE hkN i, Nat.lt_min.2 ⟨h ▸ j.2, i.2⟩⟩)⁻¹
      else 0 := rfl

/-- For zero singular values, `svdLeftInverseMatrix` vanishes. -/
@[simp, grind =]
theorem svdLeftInverseMatrix_zero {k N : ℕ} (hkN : k ≤ N) :
    svdLeftInverseMatrix hkN (0 : Fin (min N k) → ℝ) = 0 := by
  ext i j
  simp

private lemma svdLeftInverseMatrix_mul_rectDiagMatrix {k N : ℕ} (hkN : k ≤ N)
    (σ : Fin (min N k) → ℝ) (hσ : ∀ i, 0 < σ i) :
    svdLeftInverseMatrix hkN σ * Matrix.rectDiagMatrix σ = 1 := by
  ext i l
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hil : i = l
  · subst hil
    have hiN : (i : ℕ) < N := Nat.lt_of_lt_of_le i.2 hkN
    have himin : (i : ℕ) < min N k := Nat.lt_min.2 ⟨hiN, i.2⟩
    rw [ite_eq_left rfl, Finset.sum_eq_single ⟨i, hiN⟩]
    · rw [svdLeftInverseMatrix_apply, Matrix.rectDiagMatrix_apply, dite_eq_left rfl,
        dite_eq_left rfl]
      exact inv_mul_cancel₀ (hσ ⟨i, himin⟩).ne'
    · intro j _ hj
      have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      rw [svdLeftInverseMatrix_apply, dite_eq_right hij, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hil]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hjl : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hil (Fin.ext (hij.trans h))
      rw [Matrix.rectDiagMatrix_apply, dite_eq_right hjl, mul_zero]
    · rw [svdLeftInverseMatrix_apply, dite_eq_right hij, zero_mul]

private lemma rectDiagMatrix_mul_svdLeftInverseMatrix {k N : ℕ} (hkN : k ≤ N)
    (σ : Fin (min N k) → ℝ) (hσ : ∀ i, 0 < σ i) :
    Matrix.rectDiagMatrix σ * svdLeftInverseMatrix hkN σ =
      Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) < k then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    by_cases hak : (a : ℕ) < k
    · have hamin : (a : ℕ) < min N k := Nat.lt_min.2 ⟨a.2, hak⟩
      rw [ite_eq_left hak, Finset.sum_eq_single ⟨a, hak⟩]
      · rw [Matrix.rectDiagMatrix_apply, svdLeftInverseMatrix_apply, dite_eq_left rfl,
          dite_eq_left rfl]
        exact mul_inv_cancel₀ (hσ ⟨a, hamin⟩).ne'
      · intro j _ hj
        have haj : (a : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        rw [Matrix.rectDiagMatrix_apply, dite_eq_right haj, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hak]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have haj : (a : ℕ) ≠ (j : ℕ) := fun h ↦ hak (h ▸ j.2)
      rw [Matrix.rectDiagMatrix_apply, dite_eq_right haj, zero_mul]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases haj : (a : ℕ) = (j : ℕ)
    · have hjb : (j : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext (haj.trans h))
      rw [svdLeftInverseMatrix_apply, dite_eq_right hjb, mul_zero]
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right haj, zero_mul]

private lemma reindex_mul {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β'] [Semiring R]
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β R) (B : Matrix β γ R) :
    Matrix.reindex e₁ e₃ (A * B) = Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B := by
  ext i k
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e₂ _ _ fun j ↦ by simp

private lemma reindex_one {α α' R : Type*} [DecidableEq α] [DecidableEq α'] [Zero R] [One R]
    (e : α ≃ α') :
    Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]

private lemma reindex_sub {α β α' β' R : Type*} [Sub R] (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A B : Matrix α β R) :
    Matrix.reindex e₁ e₂ (A - B) = Matrix.reindex e₁ e₂ A - Matrix.reindex e₁ e₂ B := rfl

private lemma reindex_transpose {α β α' β' R : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A : Matrix α β R) :
    Matrix.reindex e₂ e₁ Aᵀ = (Matrix.reindex e₁ e₂ A)ᵀ := rfl

private lemma unitary_mul_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℝ} (hU : U ∈ Matrix.unitaryGroup α ℝ) : U * Uᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_transpose_mul {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℝ} (hU : U ∈ Matrix.unitaryGroup α ℝ) : Uᵀ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hU

private lemma transpose_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℝ} (hU : U ∈ Matrix.unitaryGroup α ℝ) :
    Uᵀ ∈ Matrix.unitaryGroup α ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  exact unitary_transpose_mul hU

private lemma kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℝ) (V : Matrix.unitaryGroup β ℝ) :
    (U : Matrix α α ℝ) ⊗ₖ (V : Matrix β β ℝ) ∈ Matrix.unitaryGroup (α × β) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_kronecker,
    ← Matrix.mul_kronecker_mul, unitary_mul_transpose U.2, unitary_mul_transpose V.2,
    Matrix.one_kronecker_one]

private lemma reindex_mem_unitaryGroup {α α' : Type*} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] (e : α ≃ α') {U : Matrix α α ℝ}
    (hU : U ∈ Matrix.unitaryGroup α ℝ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup α' ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← reindex_transpose, ← reindex_mul e e e,
    unitary_mul_transpose hU, reindex_one]

private lemma rank_reindex {α β α' β' : Type*} [Finite α] [Fintype β] [Finite α']
    [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β ℝ) :
    (Matrix.reindex e₁ e₂ M).rank = M.rank := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite α'
  refine le_antisymm (M.rank_submatrix_le e₁.symm e₂.symm) ?_
  have hM : M = (Matrix.reindex e₁ e₂ M).submatrix e₁ e₂ := by
    ext i j
    simp [Matrix.reindex_apply]
  conv_lhs => rw [hM]
  exact (Matrix.reindex e₁ e₂ M).rank_submatrix_le e₁ e₂

private lemma rank_unitary_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {U : Matrix α α ℝ} (hU : U ∈ Matrix.unitaryGroup α ℝ) (A : Matrix α β ℝ) :
    (U * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right U A) ?_
  calc A.rank = (Uᵀ * (U * A)).rank := by
        rw [← Matrix.mul_assoc, unitary_transpose_mul hU, Matrix.one_mul]
    _ ≤ (U * A).rank := Matrix.rank_mul_le_right Uᵀ (U * A)

private lemma rank_mul_unitary {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {V : Matrix β β ℝ} (hV : V ∈ Matrix.unitaryGroup β ℝ) :
    (A * V).rank = A.rank := by
  have := Fintype.ofFinite α
  refine le_antisymm (Matrix.rank_mul_le_left A V) ?_
  calc A.rank = ((A * V) * Vᵀ).rank := by
        rw [Matrix.mul_assoc, unitary_mul_transpose hV, Matrix.mul_one]
    _ ≤ (A * V).rank := Matrix.rank_mul_le_left (A * V) Vᵀ

private lemma reindex_pinv {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β ℝ) :
    (Matrix.reindex e₁ e₂ M).pinv = Matrix.reindex e₂ e₁ M.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← reindex_mul e₁ e₂ e₁, ← reindex_mul e₁ e₁ e₂, Matrix.mul_pinv_mul_self]
  · rw [← reindex_mul e₂ e₁ e₂, ← reindex_mul e₂ e₂ e₁, Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← reindex_mul e₁ e₂ e₁, ← reindex_transpose]
    have hH : (M * M.pinv)ᵀ = M * M.pinv := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_pinv M
    rw [hH]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← reindex_mul e₂ e₁ e₂, ← reindex_transpose]
    have hH : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_pinv_mul M
    rw [hH]

private lemma pinv_eq_of_svd_pos {N K : ℕ} (hkN : K ≤ N)
    {H : Matrix (Fin N) (Fin K) ℝ}
    {U_H : Matrix (Fin N) (Fin N) ℝ} (hUH : U_H ∈ Matrix.unitaryGroup (Fin N) ℝ)
    {V_H : Matrix (Fin K) (Fin K) ℝ} (hVH : V_H ∈ Matrix.unitaryGroup (Fin K) ℝ)
    {σ : Fin (min N K) → ℝ} (hσ : ∀ i, 0 < σ i)
    (hH : H = U_H * Matrix.rectDiagMatrix σ * V_Hᵀ) :
    H.pinv = V_H * svdLeftInverseMatrix hkN σ * U_Hᵀ := by
  let S := Matrix.rectDiagMatrix σ
  let S_inv := svdLeftInverseMatrix hkN σ
  let G := V_H * S_inv * U_Hᵀ
  have hHG : H * G = U_H * (S * S_inv) * U_Hᵀ := by
    calc H * G
        = (U_H * S * V_Hᵀ) * (V_H * S_inv * U_Hᵀ) := by rw [hH]
      _ = U_H * S * (V_Hᵀ * V_H) * S_inv * U_Hᵀ := by simp only [Matrix.mul_assoc]
      _ = U_H * (S * S_inv) * U_Hᵀ := by
          rw [unitary_transpose_mul hVH, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hGH : G * H = 1 := by
    calc G * H
        = (V_H * S_inv * U_Hᵀ) * (U_H * S * V_Hᵀ) := by rw [hH]
      _ = V_H * S_inv * (U_Hᵀ * U_H) * S * V_Hᵀ := by simp only [Matrix.mul_assoc]
      _ = V_H * (S_inv * S) * V_Hᵀ := by
          rw [unitary_transpose_mul hUH, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [svdLeftInverseMatrix_mul_rectDiagMatrix hkN σ hσ, Matrix.mul_one,
            unitary_mul_transpose hVH]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc H G H, hGH, Matrix.mul_one]
  · rw [hGH, Matrix.one_mul]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hHG,
      rectDiagMatrix_mul_svdLeftInverseMatrix hkN σ hσ]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hGH,
      Matrix.transpose_one]

/-- Under full column rank of `B` and full row rank of `C`, `p * m ≤ n * n`. -/
theorem mul_rank_le_sq {n m p : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} (hB : B.rank = m) (hC : C.rank = p) :
    p * m ≤ n * n := by
  have hm : m ≤ n := by simpa [hB] using B.rank_le_card_height
  have hp : p ≤ n := by simpa [hC] using C.rank_le_card_width
  exact Nat.mul_le_mul hp hm

/-- Left singular-vector factor `U_H = reindex (V_C ⊗ₖ U_B) * U_Ω` of the reindexed Kronecker
design matrix `Cᵀ ⊗ₖ B`. -/
@[expose, nolint defsWithUnderscore]
def kroneckerLeftSVDFactor {n : ℕ}
    (U_B V_C : Matrix.unitaryGroup (Fin n) ℝ)
    (U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
    (U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)

/-- Definitional unfolding of `kroneckerLeftSVDFactor`. -/
theorem kroneckerLeftSVDFactor_def {n : ℕ}
    (U_B V_C : Matrix.unitaryGroup (Fin n) ℝ)
    (U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ) :
    kroneckerLeftSVDFactor U_B V_C U_Ω =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
        (U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) := rfl

/-- At identity unitary factors, `kroneckerLeftSVDFactor 1 1 1 = 1`. -/
@[simp, grind =]
theorem kroneckerLeftSVDFactor_one {n : ℕ} :
    kroneckerLeftSVDFactor (1 : Matrix.unitaryGroup (Fin n) ℝ) 1 1 = 1 := by
  simp [kroneckerLeftSVDFactor_def]

/-- Right singular-vector factor `V_H = reindex (U_C ⊗ₖ V_B) * V_Ω` of the reindexed Kronecker
design matrix `Cᵀ ⊗ₖ B`. -/
@[expose, nolint defsWithUnderscore]
def kroneckerRightSVDFactor {m p : ℕ}
    (V_B : Matrix.unitaryGroup (Fin m) ℝ) (U_C : Matrix.unitaryGroup (Fin p) ℝ)
    (V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ) :
    Matrix (Fin (p * m)) (Fin (p * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((U_C : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (V_B : Matrix (Fin m) (Fin m) ℝ)) *
    (V_Ω : Matrix (Fin (p * m)) (Fin (p * m)) ℝ)

/-- Definitional unfolding of `kroneckerRightSVDFactor`. -/
theorem kroneckerRightSVDFactor_def {m p : ℕ}
    (V_B : Matrix.unitaryGroup (Fin m) ℝ) (U_C : Matrix.unitaryGroup (Fin p) ℝ)
    (V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ) :
    kroneckerRightSVDFactor V_B U_C V_Ω =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((U_C : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (V_B : Matrix (Fin m) (Fin m) ℝ)) *
        (V_Ω : Matrix (Fin (p * m)) (Fin (p * m)) ℝ) := rfl

/-- At identity unitary factors, `kroneckerRightSVDFactor 1 1 1 = 1`. -/
@[simp, grind =]
theorem kroneckerRightSVDFactor_one {m p : ℕ} :
    kroneckerRightSVDFactor (1 : Matrix.unitaryGroup (Fin m) ℝ)
      (1 : Matrix.unitaryGroup (Fin p) ℝ) 1 = 1 := by
  simp [kroneckerRightSVDFactor_def]

/-- SVD characterization of the Kronecker design matrix `Cᵀ ⊗ₖ B`, positivity of all its
singular values, and diagonalization of its residual projector. -/
theorem lemma1_residualProjector_svd {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p) :
    let H : Matrix (Fin (n * n)) (Fin (p * m)) ℝ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B)
    let U_H := kroneckerLeftSVDFactor U_B V_C U_Ω
    let V_H := kroneckerRightSVDFactor V_B U_C V_Ω
    U_H ∈ Matrix.unitaryGroup (Fin (n * n)) ℝ ∧
      V_H ∈ Matrix.unitaryGroup (Fin (p * m)) ℝ ∧
      H = U_H * Matrix.rectDiagMatrix σ_Ω * V_Hᵀ ∧
      (∀ i : Fin (min (n * n) (p * m)), 0 < σ_Ω i) ∧
      Matrix.reindex finProdFinEquiv finProdFinEquiv (residualProjector (Cᵀ ⊗ₖ B)) =
        U_H * blockZeroId (p * m) (n * n) * U_Hᵀ := by
  intro H U_H V_H
  let U_Kron : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ))
  let V_Kron : Matrix (Fin (p * m)) (Fin (p * m)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((U_C : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (V_B : Matrix (Fin m) (Fin m) ℝ))
  let Ω_mat : Matrix (Fin (n * n)) (Fin (p * m)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B)
  have hUKron : U_Kron ∈ Matrix.unitaryGroup (Fin (n * n)) ℝ :=
    reindex_mem_unitaryGroup finProdFinEquiv (kronecker_mem_unitaryGroup V_C U_B)
  have hVKron : V_Kron ∈ Matrix.unitaryGroup (Fin (p * m)) ℝ :=
    reindex_mem_unitaryGroup finProdFinEquiv (kronecker_mem_unitaryGroup U_C V_B)
  have hUH_unit : U_H ∈ Matrix.unitaryGroup (Fin (n * n)) ℝ := Submonoid.mul_mem _ hUKron U_Ω.2
  have hVH_unit : V_H ∈ Matrix.unitaryGroup (Fin (p * m)) ℝ := Submonoid.mul_mem _ hVKron V_Ω.2
  have hB_eq : B = (U_B : Matrix (Fin n) (Fin n) ℝ) * Matrix.rectDiagMatrix σ_B *
      (V_B : Matrix (Fin m) (Fin m) ℝ)ᵀ := hSVD_B.2.2
  have hC_eq : C = (U_C : Matrix (Fin p) (Fin p) ℝ) * Matrix.rectDiagMatrix σ_C *
      (V_C : Matrix (Fin n) (Fin n) ℝ)ᵀ := hSVD_C.2.2
  have hΩ_eq : Ω_mat = (U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *
      Matrix.rectDiagMatrix σ_Ω * (V_Ω : Matrix (Fin (p * m)) (Fin (p * m)) ℝ)ᵀ := hSVD_Ω.2.2
  have hCtB : Cᵀ ⊗ₖ B =
      ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B) *
        ((U_C : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (V_B : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
    conv_lhs => rw [hC_eq, hB_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.transpose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hH_Ω : H = U_Kron * Ω_mat * V_Kronᵀ := by
    change Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B) *
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((U_C : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (V_B : Matrix (Fin m) (Fin m) ℝ)))ᵀ
    rw [hCtB, reindex_mul finProdFinEquiv finProdFinEquiv finProdFinEquiv,
      reindex_mul finProdFinEquiv finProdFinEquiv finProdFinEquiv, ← reindex_transpose]
  have hH_svd : H = U_H * Matrix.rectDiagMatrix σ_Ω * V_Hᵀ := by
    rw [hH_Ω, hΩ_eq]
    dsimp [U_H, V_H, kroneckerLeftSVDFactor, kroneckerRightSVDFactor, U_Kron, V_Kron]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hmp_le : p * m ≤ n * n := mul_rank_le_sq hB hC
  have hrank_Ω : Ω_mat.rank = p * m := by
    have h1 : H.rank = Ω_mat.rank := by
      rw [hH_Ω, rank_mul_unitary _ (transpose_mem_unitaryGroup hVKron), rank_unitary_mul hUKron]
    rw [← h1]
    change (Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B)).rank = p * m
    rw [rank_reindex, rank_kronecker_transpose B C hB hC]
  have hrank_min : Ω_mat.rank ≤ min (n * n) (p * m) := by
    rw [hrank_Ω]
    exact le_min hmp_le le_rfl
  have hred := Matrix.isUnitaryReducedSVD_of_isUnitaryFullSVD hSVD_Ω hrank_min
  have hσ_pos : ∀ i : Fin (min (n * n) (p * m)), 0 < σ_Ω i := by
    intro i
    have hi : (i : ℕ) < Ω_mat.rank := by omega
    have hcast : Fin.castLE hrank_min ⟨i, hi⟩ = i := Fin.ext rfl
    rw [← hcast]
    exact hred.2.2.1 ⟨i, hi⟩
  have hP : Matrix.reindex finProdFinEquiv finProdFinEquiv (residualProjector (Cᵀ ⊗ₖ B)) =
      U_H * blockZeroId (p * m) (n * n) * U_Hᵀ := by
    rw [residualProjector_def, reindex_sub, reindex_one,
      reindex_mul finProdFinEquiv finProdFinEquiv finProdFinEquiv,
      ← reindex_pinv finProdFinEquiv finProdFinEquiv]
    change 1 - H * H.pinv = U_H * blockZeroId (p * m) (n * n) * U_Hᵀ
    rw [pinv_eq_of_svd_pos hmp_le hUH_unit hVH_unit hσ_pos hH_svd]
    have hHH : H * (V_H * svdLeftInverseMatrix hmp_le σ_Ω * U_Hᵀ) =
        U_H * (Matrix.rectDiagMatrix σ_Ω * svdLeftInverseMatrix hmp_le σ_Ω) * U_Hᵀ := by
      calc H * (V_H * svdLeftInverseMatrix hmp_le σ_Ω * U_Hᵀ)
          = (U_H * Matrix.rectDiagMatrix σ_Ω * V_Hᵀ) *
              (V_H * svdLeftInverseMatrix hmp_le σ_Ω * U_Hᵀ) := by rw [hH_svd]
        _ = U_H * Matrix.rectDiagMatrix σ_Ω * (V_Hᵀ * V_H) *
              svdLeftInverseMatrix hmp_le σ_Ω * U_Hᵀ := by simp only [Matrix.mul_assoc]
        _ = U_H * (Matrix.rectDiagMatrix σ_Ω * svdLeftInverseMatrix hmp_le σ_Ω) * U_Hᵀ := by
            rw [unitary_transpose_mul hVH_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hHH, rectDiagMatrix_mul_svdLeftInverseMatrix hmp_le σ_Ω hσ_pos]
    have h1 : (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) = U_H * 1 * U_Hᵀ := by
      rw [Matrix.mul_one, unitary_mul_transpose hUH_unit]
    conv_lhs => enter [1]; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, blockZeroId_apply]
    split_ifs <;> simp
  exact ⟨hUH_unit, hVH_unit, hH_svd, hσ_pos, hP⟩

/-- The Kronecker SVD factors `(kroneckerLeftSVDFactor U_B V_C U_Ω, σ_Ω,
kroneckerRightSVDFactor V_B U_C V_Ω)` form a full unitary SVD of the reindexed Kronecker design
matrix `H`. -/
theorem lemma1_kronecker_isUnitaryFullSVD {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p) :
    let H : Matrix (Fin (n * n)) (Fin (p * m)) ℝ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B)
    let U_H := kroneckerLeftSVDFactor U_B V_C U_Ω
    let V_H := kroneckerRightSVDFactor V_B U_C V_Ω
    ∃ (hUH : U_H ∈ Matrix.unitaryGroup (Fin (n * n)) ℝ)
      (hVH : V_H ∈ Matrix.unitaryGroup (Fin (p * m)) ℝ),
      Matrix.IsUnitaryFullSVD H ⟨U_H, hUH⟩ σ_Ω ⟨V_H, hVH⟩ := by
  intro H U_H V_H
  obtain ⟨hUH, hVH, hH_svd, _, _⟩ := lemma1_residualProjector_svd hSVD_B hSVD_C hSVD_Ω hB hC
  obtain ⟨hσ_nn, hσ_anti, _⟩ := hSVD_Ω
  refine ⟨hUH, hVH, (Matrix.isUnitaryFullSVD_def H ⟨U_H, hUH⟩ σ_Ω ⟨V_H, hVH⟩).mpr
    ⟨hσ_nn, hσ_anti, ?_⟩⟩
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH_svd

/-! ### 4. Perturbation Parameterization, Counterexample, and Converse Identity -/

/-- Stacks scaled cosine and sine components `cos (π * θ / 2) • φ_c` (length `k`) and
`sin (π * θ / 2) • φ_s` (length `N - k`) into a vector in `Fin N → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stackCosSin (k N : ℕ) (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ)
    (θ : ℝ) : Fin N → ℝ :=
  fun (i : Fin N) ↦
    if h : (i : ℕ) < k then
      Real.cos (Real.pi * θ / 2) * φ_c ⟨i, h⟩
    else
      Real.sin (Real.pi * θ / 2) *
        φ_s ⟨(i : ℕ) - k, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) i.2⟩

/-- Definitional unfolding of `stackCosSin`. -/
theorem stackCosSin_def (k N : ℕ) (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ) :
    stackCosSin k N φ_c φ_s θ = fun (i : Fin N) ↦
      if h : (i : ℕ) < k then
        Real.cos (Real.pi * θ / 2) * φ_c ⟨i, h⟩
      else
        Real.sin (Real.pi * θ / 2) *
          φ_s ⟨(i : ℕ) - k, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) i.2⟩ := rfl

/-- Evaluation of `stackCosSin` on the first `k` coordinates. -/
@[simp, grind =]
theorem stackCosSin_apply_lt {k N : ℕ} (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ)
    {i : Fin N} (hi : (i : ℕ) < k) :
    stackCosSin k N φ_c φ_s θ i = Real.cos (Real.pi * θ / 2) * φ_c ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Evaluation of `stackCosSin` on the remaining `N - k` coordinates. -/
@[simp, grind =]
theorem stackCosSin_apply_ge {k N : ℕ} (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ)
    {i : Fin N} (hi : k ≤ (i : ℕ)) :
    stackCosSin k N φ_c φ_s θ i =
      Real.sin (Real.pi * θ / 2) *
        φ_s ⟨(i : ℕ) - k, Nat.sub_lt_sub_right hi i.2⟩ :=
  dite_eq_right (Nat.not_lt.mpr hi)

/-- Counterexample in the square full-rank case `n = m = p = 2`: all standing Hurwitz-stability,
full-rank, and norm-bound assumptions hold, yet the trailing residual space `Fin (2 * 2 - 2 * 2)`
has dimension zero and has no unit vector. -/
theorem errata2_square_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := -1
    let ρ : ℝ := 1
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    (A + B * F * C).IsHurwitzStable ∧
      B.rank = 2 ∧ C.rank = 2 ∧ 0 < ‖Δ‖ ∧ ‖Δ‖ ≤ ρ ∧
      ¬ ∃ φ_s : Fin (2 * 2 - 2 * 2) → ℝ, ‖WithLp.toLp 2 φ_s‖ = 1 := by
  intro A B C F ρ Δ
  have hstab : (A + B * F * C).IsHurwitzStable := by
    have heq : A + B * F * C = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A, B, C, F]
    rw [heq, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num
  have hnorm : ‖Δ‖ = (1 / 2 : ℝ) * Real.sqrt 2 := by
    dsimp [Δ]
    rw [Matrix.frobenius_norm_smul_one]
    norm_num
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle : (1 / 2 : ℝ) * Real.sqrt 2 ≤ 1 := by
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hstab, by simp [B], by simp [C], hnorm ▸ by positivity, hnorm ▸ hle, ?_⟩
  rintro ⟨φ_s, hφ_s⟩
  have hzero : φ_s = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hzero] at hφ_s
  change ‖(0 : EuclideanSpace ℝ (Fin (2 * 2 - 2 * 2)))‖ = 1 at hφ_s
  rw [norm_zero] at hφ_s
  norm_num at hφ_s

private lemma norm_toLp_sq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private lemma norm_toLp_eq_one_iff {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ = 1 ↔ dotProduct v v = 1 := by
  rw [← norm_toLp_sq_eq_dotProduct]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  have hn : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
  nlinarith

private lemma dotProduct_stackCosSin_self {k N : ℕ} (hkN : k ≤ N)
    (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ) :
    dotProduct (stackCosSin k N φ_c φ_s θ) (stackCosSin k N φ_c φ_s θ) =
      Real.cos (Real.pi * θ / 2) ^ 2 * dotProduct φ_c φ_c +
        Real.sin (Real.pi * θ / 2) ^ 2 * dotProduct φ_s φ_s := by
  let e : Fin (k + (N - k)) ≃ Fin N := finCongr (Nat.add_sub_of_le hkN)
  rw [dotProduct, ← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fin.sum_univ_add]
  congr 1
  · rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : ((e (Fin.castAdd (N - k) a) : Fin N) : ℕ) < k := a.2
    rw [stackCosSin_apply_lt φ_c φ_s θ ha]
    have hidx : (⟨((e (Fin.castAdd (N - k) a) : Fin N) : ℕ), ha⟩ : Fin k) = a := Fin.ext rfl
    rw [hidx]
    ring
  · rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : k ≤ ((e (Fin.natAdd k b) : Fin N) : ℕ) := Nat.le_add_right k b
    rw [stackCosSin_apply_ge φ_c φ_s θ hb]
    have hidx : (⟨((e (Fin.natAdd k b) : Fin N) : ℕ) - k,
        Nat.sub_lt_sub_right hb (e (Fin.natAdd k b)).2⟩ : Fin (N - k)) = b :=
      Fin.ext (Nat.add_sub_cancel_left k b)
    rw [hidx]
    ring

private lemma dotProduct_stackCosSin_blockZeroId {k N : ℕ} (hkN : k ≤ N)
    (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ) :
    dotProduct (stackCosSin k N φ_c φ_s θ) (blockZeroId k N *ᵥ stackCosSin k N φ_c φ_s θ) =
      Real.sin (Real.pi * θ / 2) ^ 2 * dotProduct φ_s φ_s := by
  let e : Fin (k + (N - k)) ≃ Fin N := finCongr (Nat.add_sub_of_le hkN)
  rw [dotProduct, ← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fin.sum_univ_add]
  have h1 : ∑ x : Fin k, stackCosSin k N φ_c φ_s θ (e (Fin.castAdd (N - k) x)) *
      (blockZeroId k N *ᵥ stackCosSin k N φ_c φ_s θ) (e (Fin.castAdd (N - k) x)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha : ((e (Fin.castAdd (N - k) a) : Fin N) : ℕ) < k := a.2
    rw [blockZeroId_def, Matrix.mulVec_diagonal, ite_eq_left ha, zero_mul, mul_zero]
  rw [h1, zero_add, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb : k ≤ ((e (Fin.natAdd k b) : Fin N) : ℕ) := Nat.le_add_right k b
  have hnot : ¬ ((e (Fin.natAdd k b) : Fin N) : ℕ) < k := Nat.not_lt.mpr hb
  rw [blockZeroId_def, Matrix.mulVec_diagonal, ite_eq_right hnot, one_mul,
    stackCosSin_apply_ge φ_c φ_s θ hb]
  have hidx : (⟨((e (Fin.natAdd k b) : Fin N) : ℕ) - k,
      Nat.sub_lt_sub_right hb (e (Fin.natAdd k b)).2⟩ : Fin (N - k)) = b :=
    Fin.ext (Nat.add_sub_cancel_left k b)
  rw [hidx]
  ring

private lemma exists_stackCosSin_of_unit {k N : ℕ} (hkN : k ≤ N)
    (ψ : Fin N → ℝ) (hψ : dotProduct ψ ψ = 1) :
    ∃ (φ_c : Fin k → ℝ) (φ_s : Fin (N - k) → ℝ) (θ : ℝ),
      θ ∈ Set.Icc 0 1 ∧
      (k = 0 ∨ ‖WithLp.toLp 2 φ_c‖ = 1) ∧
      (k = N ∨ ‖WithLp.toLp 2 φ_s‖ = 1) ∧
      stackCosSin k N φ_c φ_s θ = ψ ∧
      dotProduct ψ (blockZeroId k N *ᵥ ψ) = Real.sin (Real.pi * θ / 2) ^ 2 := by
  let e : Fin (k + (N - k)) ≃ Fin N := finCongr (Nat.add_sub_of_le hkN)
  let μ : Fin k → ℝ := fun a ↦ ψ (e (Fin.castAdd (N - k) a))
  let ν : Fin (N - k) → ℝ := fun b ↦ ψ (e (Fin.natAdd k b))
  let n_μ : ℝ := ‖WithLp.toLp 2 μ‖
  let n_ν : ℝ := ‖WithLp.toLp 2 ν‖
  have hn_μ : 0 ≤ n_μ := norm_nonneg _
  have hn_ν : 0 ≤ n_ν := norm_nonneg _
  have hsum : n_μ ^ 2 + n_ν ^ 2 = 1 := by
    simp only [n_μ, n_ν, norm_toLp_sq_eq_dotProduct, dotProduct]
    rw [← hψ, dotProduct, ← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fin.sum_univ_add]
  have hn_ν_le : n_ν ≤ 1 := by nlinarith
  let θ : ℝ := (2 / Real.pi) * Real.arcsin n_ν
  have hθ_mem : θ ∈ Set.Icc 0 1 := by
    refine ⟨mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr hn_ν), ?_⟩
    calc (2 / Real.pi) * Real.arcsin n_ν
        ≤ (2 / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two n_ν) (by positivity)
      _ = 1 := by field_simp
  have hangle : Real.pi * θ / 2 = Real.arcsin n_ν := by
    dsimp [θ]
    field_simp
  have hsin : Real.sin (Real.pi * θ / 2) = n_ν := by
    rw [hangle, Real.sin_arcsin (by linarith) hn_ν_le]
  have hcos : Real.cos (Real.pi * θ / 2) = n_μ := by
    rw [hangle, Real.cos_arcsin, show 1 - n_ν ^ 2 = n_μ ^ 2 by linarith, Real.sqrt_sq hn_μ]
  let φ_c : Fin k → ℝ :=
    if hk : k = 0 then fun _ ↦ 0
    else if hn : n_μ = 0 then Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1
    else fun a ↦ n_μ⁻¹ * μ a
  let φ_s : Fin (N - k) → ℝ :=
    if hk : k = N then fun _ ↦ 0
    else if hn : n_ν = 0 then Pi.single ⟨0, Nat.sub_pos_of_lt (lt_of_le_of_ne hkN hk)⟩ 1
    else fun b ↦ n_ν⁻¹ * ν b
  have hφ_c_spec : (k = 0 ∨ ‖WithLp.toLp 2 φ_c‖ = 1) ∧
      ∀ a : Fin k, Real.cos (Real.pi * θ / 2) * φ_c a = μ a := by
    by_cases hk : k = 0
    · refine ⟨Or.inl hk, fun a ↦ ?_⟩
      exact Fin.elim0 (hk ▸ a)
    · refine ⟨Or.inr ?_, fun a ↦ ?_⟩
      · by_cases hn : n_μ = 0
        · simp only [φ_c, dite_eq_right hk, dite_eq_left hn, norm_toLp_eq_one_iff,
            dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        · simp only [φ_c, dite_eq_right hk, dite_eq_right hn, norm_toLp_eq_one_iff, dotProduct]
          have hdot : ∑ x : Fin k, (n_μ⁻¹ * μ x) * (n_μ⁻¹ * μ x) = n_μ⁻¹ * n_μ⁻¹ * n_μ ^ 2 := by
            rw [norm_toLp_sq_eq_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hdot]
          field_simp
      · by_cases hn : n_μ = 0
        · have hμ_zero : WithLp.toLp 2 μ = 0 := norm_eq_zero.mp (by simpa [n_μ] using hn)
          have hμa : μ a = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v a) hμ_zero
          simp [φ_c, hk, hn, hcos, hμa]
        · simp only [φ_c, dite_eq_right hk, dite_eq_right hn, hcos]
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hφ_s_spec : (k = N ∨ ‖WithLp.toLp 2 φ_s‖ = 1) ∧
      ∀ b : Fin (N - k), Real.sin (Real.pi * θ / 2) * φ_s b = ν b := by
    by_cases hk : k = N
    · refine ⟨Or.inl hk, fun b ↦ ?_⟩
      have hsub : N - k = 0 := by omega
      exact Fin.elim0 (hsub ▸ b)
    · refine ⟨Or.inr ?_, fun b ↦ ?_⟩
      · by_cases hn : n_ν = 0
        · simp only [φ_s, dite_eq_right hk, dite_eq_left hn, norm_toLp_eq_one_iff,
            dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        · simp only [φ_s, dite_eq_right hk, dite_eq_right hn, norm_toLp_eq_one_iff, dotProduct]
          have hdot :
              ∑ x : Fin (N - k), (n_ν⁻¹ * ν x) * (n_ν⁻¹ * ν x) = n_ν⁻¹ * n_ν⁻¹ * n_ν ^ 2 := by
            rw [norm_toLp_sq_eq_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hdot]
          field_simp
      · by_cases hn : n_ν = 0
        · have hν_zero : WithLp.toLp 2 ν = 0 := norm_eq_zero.mp (by simpa [n_ν] using hn)
          have hνb : ν b = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (N - k)) ↦ v b) hν_zero
          simp [φ_s, hk, hn, hsin, hνb]
        · simp only [φ_s, dite_eq_right hk, dite_eq_right hn, hsin]
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hstack : stackCosSin k N φ_c φ_s θ = ψ := by
    ext i
    by_cases hi : (i : ℕ) < k
    · rw [stackCosSin_apply_lt φ_c φ_s θ hi, hφ_c_spec.2 ⟨i, hi⟩]
      rfl
    · have hi' : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
      rw [stackCosSin_apply_ge φ_c φ_s θ hi',
        hφ_s_spec.2 ⟨(i : ℕ) - k, Nat.sub_lt_sub_right hi' i.2⟩]
      dsimp only [ν]
      congr 1
      exact Fin.ext (by dsimp [e]; omega)
  have hquad : dotProduct ψ (blockZeroId k N *ᵥ ψ) = Real.sin (Real.pi * θ / 2) ^ 2 := by
    rw [← hstack, dotProduct_stackCosSin_blockZeroId hkN, hsin]
    rcases hφ_s_spec.1 with rfl | hunit
    · have hν0 : dotProduct ν ν = 0 := by simp [dotProduct]
      rw [← norm_toLp_sq_eq_dotProduct] at hν0
      have hn0 : n_ν = 0 := sq_eq_zero_iff.mp hν0
      simp [hn0]
    · rw [(norm_toLp_eq_one_iff φ_s).mp hunit, mul_one]
  exact ⟨φ_c, φ_s, θ, hθ_mem, hφ_c_spec.1, hφ_s_spec.1, hstack, hquad⟩

private lemma reindex_mulVec {α β α' β' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β ℝ) (v : β' → ℝ) :
    Matrix.reindex e₁ e₂ M *ᵥ v = fun i' ↦ (M *ᵥ (v ∘ e₂)) (e₁.symm i') := by
  ext i'
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e₂ _ _ fun j ↦ by simp).symm

private lemma dotProduct_reindex {α α' : Type*} [Fintype α] [Fintype α']
    (e : α ≃ α') (u v : α' → ℝ) :
    dotProduct u v = dotProduct (u ∘ e) (v ∘ e) :=
  (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma vecLinearEquiv_symm_kronecker_mulVec {n : ℕ}
    (U_B V_C : Matrix (Fin n) (Fin n) ℝ) (w : Fin (n * n) → ℝ) :
    (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
        ((V_C ⊗ₖ U_B) *ᵥ fun ij ↦ w (finProdFinEquiv ij)) =
      U_B * (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
        (fun ij ↦ w (finProdFinEquiv ij)) * V_Cᵀ := by
  let W := (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
    (fun ij : Fin n × Fin n ↦ w (finProdFinEquiv ij))
  have hW : W.vec = fun ij ↦ w (finProdFinEquiv ij) := by
    rw [← Matrix.coe_vecLinearEquiv]
    exact (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).apply_symm_apply _
  rw [← hW, Matrix.kronecker_mulVec_vec U_B W V_C,
    Matrix.vecLinearEquiv_symm_vec, Matrix.vecLinearEquiv_symm_vec]

/-- Norm-bounded plant perturbation matrix parameterized in SVD angular coordinates `(τ, θ)` and
block unit vectors `(φ_c, φ_s)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def svdPerturbation {n m p : ℕ} (ρ τ θ : ℝ)
    (U_B V_C : Matrix.unitaryGroup (Fin n) ℝ)
    (U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (ρ * Real.sin (Real.pi * τ / 2)) •
    ((U_B : Matrix (Fin n) (Fin n) ℝ) *
      (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm (fun ij ↦
        ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ
          stackCosSin (p * m) (n * n) φ_c φ_s θ) (finProdFinEquiv ij)) *
      (V_C : Matrix (Fin n) (Fin n) ℝ)ᵀ)

/-- Definitional unfolding of `svdPerturbation`. -/
theorem svdPerturbation_def {n m p : ℕ} (ρ τ θ : ℝ)
    (U_B V_C : Matrix.unitaryGroup (Fin n) ℝ)
    (U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ) :
    svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s =
      (ρ * Real.sin (Real.pi * τ / 2)) •
        ((U_B : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm (fun ij ↦
            ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ
              stackCosSin (p * m) (n * n) φ_c φ_s θ) (finProdFinEquiv ij)) *
          (V_C : Matrix (Fin n) (Fin n) ℝ)ᵀ) := rfl

/-- At `ρ = 0`, `svdPerturbation` vanishes. -/
@[simp, grind =]
theorem svdPerturbation_zero_rho {n m p : ℕ} (τ θ : ℝ)
    (U_B V_C : Matrix.unitaryGroup (Fin n) ℝ)
    (U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ) :
    svdPerturbation 0 τ θ U_B V_C U_Ω φ_c φ_s = 0 := by
  simp [svdPerturbation_def]

/-- General SVD parameterization of a norm-bounded perturbation `Δ` and closed-form formula for the
minimum update cost, handling degenerate block dimensions `p * m = 0` and `p * m = n * n`. -/
theorem proposition1_perturbation_param_general {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {Δ : Matrix (Fin n) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    {ρ r τ : ℝ} (hr : ‖Δ‖ = r) (hr_mem : r ∈ Set.Ioc 0 ρ)
    (hτ : r = ρ * Real.sin (Real.pi * τ / 2)) :
    ∃ (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ) (θ : ℝ),
      θ ∈ Set.Icc 0 1 ∧
      (p * m = 0 ∨ ‖WithLp.toLp 2 φ_c‖ = 1) ∧
      (p * m = n * n ∨ ‖WithLp.toLp 2 φ_s‖ = 1) ∧
      Δ = svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s ∧
      optUpdateCost B C Δ =
        (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 := by
  have hr_pos : 0 < r := hr_mem.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  obtain ⟨hUH_unit, _, _, _, hP⟩ := lemma1_residualProjector_svd hSVD_B hSVD_C hSVD_Ω hB hC
  let U_H := kroneckerLeftSVDFactor U_B V_C U_Ω
  let δ : Fin (n * n) → ℝ := fun idx ↦ Δ.vec (finProdFinEquiv.symm idx)
  have hδ_dot : dotProduct δ δ = r ^ 2 := by
    rw [← hr, frobenius_norm_sq_eq_vec_dotProduct,
      dotProduct_reindex (finProdFinEquiv (m := n) (n := n)).symm Δ.vec Δ.vec]
    rfl
  let χ : Fin (n * n) → ℝ := U_Hᵀ *ᵥ δ
  have hχ_dot : dotProduct χ χ = r ^ 2 := by
    dsimp [χ]
    rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      unitary_mul_transpose hUH_unit, Matrix.one_mulVec, hδ_dot]
  let ψ : Fin (n * n) → ℝ := r⁻¹ • χ
  have hψ_dot : dotProduct ψ ψ = 1 := by
    dsimp [ψ]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hχ_dot]
    field_simp
  have hmp_le : p * m ≤ n * n := mul_rank_le_sq hB hC
  obtain ⟨φ_c, φ_s, θ, hθ_mem, hφ_c, hφ_s, hstack, hquad⟩ :=
    exists_stackCosSin_of_unit hmp_le ψ hψ_dot
  refine ⟨φ_c, φ_s, θ, hθ_mem, hφ_c, hφ_s, ?_, ?_⟩
  · have hδ_eq : δ = r • (U_H *ᵥ ψ) := by
      dsimp [ψ, χ]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, unitary_mul_transpose hUH_unit,
        Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
    have hUH_mul : U_H *ᵥ ψ = fun idx ↦
        (((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          fun ij ↦ ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ ψ) (finProdFinEquiv ij))
          (finProdFinEquiv.symm idx) := by
      change (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
        (U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)) *ᵥ ψ = _
      rw [← Matrix.mulVec_mulVec, reindex_mulVec]
      rfl
    have hΔ_vec : Δ.vec = r • (((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
        (U_B : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        fun ij ↦ ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ ψ) (finProdFinEquiv ij)) := by
      ext ij
      have hij := congrFun hδ_eq (finProdFinEquiv ij)
      rw [hUH_mul] at hij
      dsimp only [δ, Pi.smul_apply, smul_eq_mul] at hij ⊢
      rw [Equiv.symm_apply_apply] at hij
      exact hij
    rw [svdPerturbation_def]
    calc Δ = (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm Δ.vec :=
          (Matrix.vecLinearEquiv_symm_vec Δ).symm
      _ = r • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
            (((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
              fun ij ↦ ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ ψ)
                (finProdFinEquiv ij)) := by
          rw [hΔ_vec, map_smul]
      _ = (ρ * Real.sin (Real.pi * τ / 2)) •
            ((U_B : Matrix (Fin n) (Fin n) ℝ) *
              (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm (fun ij ↦
                ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ
                  stackCosSin (p * m) (n * n) φ_c φ_s θ) (finProdFinEquiv ij)) *
              (V_C : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
          rw [vecLinearEquiv_symm_kronecker_mulVec, hstack, hτ]
  · have hP_quad : dotProduct Δ.vec (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec) =
        dotProduct δ ((U_H * blockZeroId (p * m) (n * n) * U_Hᵀ) *ᵥ δ) := by
      rw [dotProduct_reindex (finProdFinEquiv (m := n) (n := n)).symm Δ.vec
        (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec)]
      have h1 : Δ.vec ∘ (finProdFinEquiv (m := n) (n := n)).symm = δ := rfl
      have h2 : (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec) ∘
            (finProdFinEquiv (m := n) (n := n)).symm =
          (U_H * blockZeroId (p * m) (n * n) * U_Hᵀ) *ᵥ δ := by
        rw [← hP, reindex_mulVec]
        ext idx
        simp only [Function.comp_apply]
        congr 1
        ext ij
        simp only [Function.comp_apply, δ, Equiv.symm_apply_apply]
      rw [h1, h2]
    have hχ_eq : χ = r • ψ := by
      dsimp [ψ]
      rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
    have hquad_step : dotProduct δ ((U_H * blockZeroId (p * m) (n * n) * U_Hᵀ) *ᵥ δ) =
        dotProduct χ (blockZeroId (p * m) (n * n) *ᵥ χ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec δ U_H (blockZeroId (p * m) (n * n) *ᵥ (U_Hᵀ *ᵥ δ)),
        ← Matrix.mulVec_transpose U_H δ]
    rw [optUpdateCost_eq_dotProduct, hP_quad, hquad_step, hχ_eq, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hquad, hτ]
    ring

/-- Repaired SVD parameterization of a norm-bounded perturbation `Δ` and closed-form minimum update
cost under `0 < m`, `0 < p`, and `p * m < n * n`. -/
theorem proposition1_perturbation_param {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {Δ : Matrix (Fin n) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    (hm : 0 < m) (hp : 0 < p) (hmp : p * m < n * n)
    {ρ r τ : ℝ} (hr : ‖Δ‖ = r) (hr_mem : r ∈ Set.Ioc 0 ρ)
    (hτ : r = ρ * Real.sin (Real.pi * τ / 2)) :
    ∃ (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ) (θ : ℝ),
      θ ∈ Set.Icc 0 1 ∧
      ‖WithLp.toLp 2 φ_c‖ = 1 ∧
      ‖WithLp.toLp 2 φ_s‖ = 1 ∧
      Δ = svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s ∧
      optUpdateCost B C Δ =
        (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 := by
  obtain ⟨φ_c, φ_s, θ, hθ, hc, hs, hΔ, hcost⟩ :=
    proposition1_perturbation_param_general hSVD_B hSVD_C hSVD_Ω hB hC hr hr_mem hτ
  exact ⟨φ_c, φ_s, θ, hθ, hc.resolve_left (Nat.mul_pos hp hm).ne', hs.resolve_left hmp.ne,
    hΔ, hcost⟩

private lemma dotProduct_conj_blockZeroId {k N : ℕ}
    (U_H : Matrix (Fin N) (Fin N) ℝ) (hUH : U_H ∈ Matrix.unitaryGroup (Fin N) ℝ)
    (r : ℝ) (ψ : Fin N → ℝ) :
    dotProduct (r • (U_H *ᵥ ψ)) ((U_H * blockZeroId k N * U_Hᵀ) *ᵥ (r • (U_H *ᵥ ψ))) =
      r ^ 2 * dotProduct ψ (blockZeroId k N *ᵥ ψ) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : U_Hᵀ *ᵥ (U_H *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, unitary_transpose_mul hUH, Matrix.one_mulVec]
  rw [h1, Matrix.dotProduct_mulVec (U_H *ᵥ ψ) U_H (blockZeroId k N *ᵥ ψ),
    ← Matrix.mulVec_transpose U_H (U_H *ᵥ ψ), h1]
  ring

/-- Converse identity: any perturbation `svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s` has Frobenius
norm `ρ * sin (π * τ / 2)` and optimal update cost
`(ρ * sin (π * τ / 2) * sin (π * θ / 2)) ^ 2`. -/
theorem optUpdateCost_of_perturbation_param {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Set.Ioc 0 1) (θ : ℝ)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ)
    (hφ_c : ‖WithLp.toLp 2 φ_c‖ = 1) (hφ_s : ‖WithLp.toLp 2 φ_s‖ = 1) :
    let Δ := svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s
    ‖Δ‖ = ρ * Real.sin (Real.pi * τ / 2) ∧
      optUpdateCost B C Δ =
        (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 := by
  intro Δ
  obtain ⟨hUH_unit, _, _, _, hP⟩ := lemma1_residualProjector_svd hSVD_B hSVD_C hSVD_Ω hB hC
  let U_H := kroneckerLeftSVDFactor U_B V_C U_Ω
  let ψ : Fin (n * n) → ℝ := stackCosSin (p * m) (n * n) φ_c φ_s θ
  let r : ℝ := ρ * Real.sin (Real.pi * τ / 2)
  let δ : Fin (n * n) → ℝ := fun idx ↦ Δ.vec (finProdFinEquiv.symm idx)
  have hmp_le : p * m ≤ n * n := mul_rank_le_sq hB hC
  have hφ_c_dot : dotProduct φ_c φ_c = 1 := (norm_toLp_eq_one_iff φ_c).mp hφ_c
  have hφ_s_dot : dotProduct φ_s φ_s = 1 := (norm_toLp_eq_one_iff φ_s).mp hφ_s
  have hψ_dot : dotProduct ψ ψ = 1 := by
    dsimp [ψ]
    rw [dotProduct_stackCosSin_self hmp_le, hφ_c_dot, hφ_s_dot, mul_one, mul_one,
      Real.cos_sq_add_sin_sq]
  have hδ_eq : δ = r • (U_H *ᵥ ψ) := by
    ext idx
    dsimp [δ, Δ, svdPerturbation, r]
    rw [← vecLinearEquiv_symm_kronecker_mulVec (U_B : Matrix (Fin n) (Fin n) ℝ)
      (V_C : Matrix (Fin n) (Fin n) ℝ)
      ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ stackCosSin (p * m) (n * n) φ_c φ_s θ),
      Matrix.vecLinearEquiv_symm_apply, Prod.mk.eta]
    change r * (((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      fun ij ↦ ((U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) *ᵥ ψ) (finProdFinEquiv ij))
        (finProdFinEquiv.symm idx) = r * (U_H *ᵥ ψ) idx
    congr 1
    change _ = ((Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((V_C : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (U_B : Matrix (Fin n) (Fin n) ℝ)) *
      (U_Ω : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)) *ᵥ ψ) idx
    rw [← Matrix.mulVec_mulVec, reindex_mulVec]
    rfl
  have hr_nonneg : 0 ≤ r := by
    refine mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · exact div_nonneg (mul_nonneg Real.pi_pos.le hτ.1.le) zero_le_two
    · nlinarith [Real.pi_pos, hτ.2]
  have hnorm_eq : ‖Δ‖ = r := by
    refine (sq_eq_sq₀ (norm_nonneg _) hr_nonneg).mp ?_
    rw [frobenius_norm_sq_eq_vec_dotProduct,
      dotProduct_reindex (finProdFinEquiv (m := n) (n := n)).symm Δ.vec Δ.vec]
    change dotProduct δ δ = r ^ 2
    rw [hδ_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hunit : dotProduct (U_H *ᵥ ψ) (U_H *ᵥ ψ) = dotProduct ψ ψ := by
      rw [Matrix.dotProduct_mulVec (U_H *ᵥ ψ) U_H ψ, ← Matrix.mulVec_transpose U_H (U_H *ᵥ ψ),
        Matrix.mulVec_mulVec, unitary_transpose_mul hUH_unit, Matrix.one_mulVec]
    rw [hunit, hψ_dot, mul_one, sq]
  have hcost_eq : optUpdateCost B C Δ =
      (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 := by
    rw [optUpdateCost_eq_dotProduct,
      dotProduct_reindex (finProdFinEquiv (m := n) (n := n)).symm Δ.vec
        (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec)]
    have h1 : Δ.vec ∘ (finProdFinEquiv (m := n) (n := n)).symm = δ := rfl
    have hP_mul : (residualProjector (Cᵀ ⊗ₖ B) *ᵥ Δ.vec) ∘
          (finProdFinEquiv (m := n) (n := n)).symm =
        (U_H * blockZeroId (p * m) (n * n) * U_Hᵀ) *ᵥ δ := by
      rw [← hP, reindex_mulVec]
      ext idx
      simp only [Function.comp_apply]
      congr 1
      ext ij
      simp only [Function.comp_apply, δ, Equiv.symm_apply_apply]
    rw [h1, hP_mul, hδ_eq, dotProduct_conj_blockZeroId U_H hUH_unit r ψ,
      dotProduct_stackCosSin_blockZeroId hmp_le, hφ_s_dot, mul_one]
    dsimp [r]
    ring
  exact ⟨hnorm_eq, hcost_eq⟩

/-! ### 5. SVD Formula for the Optimal Gain Update -/

/-- Closed-form SVD expression for the optimal static output feedback gain update under full column
rank of `B` and full row rank of `C`. -/
theorem corollary1_gainUpdateOpt_svd {n m p : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (Δ : Matrix (Fin n) (Fin n) ℝ)
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p) :
    let U_H := kroneckerLeftSVDFactor U_B V_C U_Ω
    let V_H := kroneckerRightSVDFactor V_B U_C V_Ω
    gainUpdateOpt B C Δ =
      -(Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm (fun ji ↦
        ((V_H * svdLeftInverseMatrix (mul_rank_le_sq hB hC) σ_Ω * U_Hᵀ) *ᵥ
          (fun idx ↦ Δ.vec (finProdFinEquiv.symm idx))) (finProdFinEquiv ji)) := by
  intro U_H V_H
  obtain ⟨hUH_unit, hVH_unit, hH_svd, hσ_pos, _⟩ :=
    lemma1_residualProjector_svd hSVD_B hSVD_C hSVD_Ω hB hC
  have hH_pinv := pinv_eq_of_svd_pos (mul_rank_le_sq hB hC) hUH_unit hVH_unit hσ_pos hH_svd
  rw [← hH_pinv, reindex_pinv finProdFinEquiv finProdFinEquiv]
  have hcomp : (fun idx ↦ Δ.vec (finProdFinEquiv.symm idx)) ∘
      (finProdFinEquiv (m := n) (n := n)) = Δ.vec := by
    ext ij
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hmulVec : ∀ ji : Fin p × Fin m,
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B).pinv *ᵥ
        fun idx ↦ Δ.vec (finProdFinEquiv.symm idx)) (finProdFinEquiv ji) =
      ((Cᵀ.pinv ⊗ₖ B.pinv) *ᵥ Δ.vec) ji := by
    intro ji
    rw [reindex_mulVec, hcomp, ← pinv_kronecker]
    dsimp only
    rw [Equiv.symm_apply_apply]
  have hunvec : (Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm (fun ji ↦
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Cᵀ ⊗ₖ B).pinv *ᵥ
        fun idx ↦ Δ.vec (finProdFinEquiv.symm idx)) (finProdFinEquiv ji)) =
      (Matrix.vecLinearEquiv ℝ (Fin m) (Fin p)).symm ((Cᵀ.pinv ⊗ₖ B.pinv) *ᵥ Δ.vec) := by
    congr 1
    ext ji
    exact hmulVec ji
  rw [hunvec, ← neg_eq_iff_eq_neg.mpr (vec_gainUpdateOpt_eq_gOpt B C Δ),
    ← Matrix.vec_neg, Matrix.vecLinearEquiv_symm_vec, neg_neg]

end Papers.arxiv_2307_16178
