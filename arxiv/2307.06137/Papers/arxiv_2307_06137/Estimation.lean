module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v1), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06137.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Empirical Risk Minimization, Block Relaxation, and Boundary Projection

Formalization of Section 4 (Empirical Risk Minimization Algorithms, Algorithm 1 block relaxation,
and sampled distribution proxies) and Section 6.2 (boundary projection onto the Gaussian
logarithmic range) of `arXiv:2307.06137v1`.

## Main declarations

- `frechetRiskEmpirical_nonneg`, `frechetRiskEmpirical_eq_zero_of_const`: basic properties of the
  empirical Fréchet risk functional.
- `lsqObjective_nonneg`, `blockObjective_nonneg`: nonnegativity of the empirical least-squares
  objectives under a positive semidefinite reference covariance.
- `blockTensor4_add_A₁`, `blockTensor4_smul_A₁` (and counterparts for `A₂`, `A₃`, `A₄`):
  individual block-wise linearity of the symmetrized rank-$K$ CP tensor `blockTensor4`.
- `IsBlockRelaxationStep`, `IsBlockRelaxationTrajectory`, `blockObjective_antitone_of_step`,
  `tendsto_blockObjective_of_trajectory`: coordinate-block updates of Algorithm 1 monotonically
  decrease `blockObjective` and converge to `⨅ t, blockObjective ... (seq t)`.
- `sampleCov_isSymm`, `sampleCov_posSemidef`: symmetry and positive semidefiniteness of the
  empirical sample covariance matrix.
- `boundaryProjFactor_mem_Icc`, `isInGaussianLogRange_boundaryProjXi`,
  `boundaryProjFactor_eq_one_iff`, `boundaryProjXi_eq_self_of_mem`: properties of the line-segment
  boundary projection onto the Gaussian logarithmic image.

## Source correspondence

- Section 4.1 (`\label{sec:est_full}`, `\label{empirical_frechet}`, `\label{eq:optim_basic}`,
  `\label{eq:optim_low}`, `\label{alg:block}`): `frechetRiskEmpirical_nonneg`,
  `frechetRiskEmpirical_eq_zero_of_const`, `lsqObjective_nonneg`, `blockObjective_nonneg`,
  `blockTensor4_add_A₁`–`blockTensor4_smul_A₄`, `IsBlockRelaxationStep`,
  `IsBlockRelaxationTrajectory`, `blockObjective_antitone_of_step`,
  `tendsto_blockObjective_of_trajectory`.
- Section 4.2 (`\label{sec:est_notfull}`): `sampleCov_isSymm`, `sampleCov_posSemidef`.
- Section 6.2 (`\label{eq:fall}`): `boundaryProjFactor_mem_Icc`,
  `isInGaussianLogRange_boundaryProjXi`, `boundaryProjFactor_eq_one_iff`,
  `boundaryProjXi_eq_self_of_mem`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2307_06137

/-! ### 1. Empirical Fréchet Risk and Least-Squares Objectives -/

/-- The empirical Fréchet risk functional is nonnegative for all Gaussian parameters. -/
theorem frechetRiskEmpirical_nonneg {d n : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ms : Fin n → EuclideanSpace ℝ (Fin d))
    (Ss : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frechetRiskEmpirical m S ms Ss := by
  rw [frechetRiskEmpirical_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (wassersteinDistGaussian m S (ms i) (Ss i)))

/-- When every observed Gaussian matches the candidate `(m, S)`, the empirical Fréchet risk
equals zero. -/
theorem frechetRiskEmpirical_eq_zero_of_const {d n : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ms : Fin n → EuclideanSpace ℝ (Fin d))
    (Ss : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ i : Fin n, ms i = m) (hS : ∀ i : Fin n, Ss i = S) :
    frechetRiskEmpirical m S ms Ss = 0 := by
  rw [frechetRiskEmpirical_def]
  suffices ∑ i : Fin n, wassersteinDistGaussian m S (ms i) (Ss i) ^ 2 = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [wassersteinDistGaussian_def, hm i, hS i,
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero,
    zero_pow two_ne_zero]

/-- Nonnegativity of `xiNormSq` whenever the reference covariance `SStar` is positive
semidefinite. -/
private theorem xiNormSq_nonneg_of_posSemidef {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef) (x : XiSpace d) :
    0 ≤ xiNormSq mStar SStar x := by
  rw [xiNormSq_def]
  refine add_nonneg (sq_nonneg _) ?_
  have hconj : (x.V * SStar * x.Vᴴ).PosSemidef := hSStar.mul_mul_conjTranspose_same x.V
  have hsymm : x.Vᴴ = x.V := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact x.symm.eq
  rw [hsymm] at hconj
  exact hconj.trace_nonneg

/-- The empirical least-squares objective on `XiSpace` is nonnegative when the reference
covariance `S₂Star` is positive semidefinite. -/
theorem lsqObjective_nonneg {d₁ d₂ n : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂Star : S₂Star.PosSemidef)
    (Xs : Fin n → XiSpace d₁) (Ys : Fin n → XiSpace d₂)
    (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) :
    0 ≤ lsqObjective m₂Star S₂Star Xs Ys B hB := by
  rw [lsqObjective_def]
  exact Finset.sum_nonneg fun i _ ↦ xiNormSq_nonneg_of_posSemidef m₂Star hS₂Star _

/-- The low-rank block-relaxation objective is nonnegative when the reference covariance
`S₂Star` is positive semidefinite. -/
theorem blockObjective_nonneg {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂Star : S₂Star.PosSemidef)
    (Xs : Fin n → XiSpace d₁) (Ys : Fin n → XiSpace d₂)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    0 ≤ blockObjective m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ := by
  rw [blockObjective_def]
  exact lsqObjective_nonneg m₂Star hS₂Star Xs Ys _ _

/-! ### 2. Block-Wise Linearity of `blockTensor4` -/

private theorem symmTensor4_add {d₁ d₂ : ℕ} (A B : Tensor4 d₁ d₂) :
    symmTensor4 (A + B) = symmTensor4 A + symmTensor4 B := by
  ext p q r s
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp
  · simp

private theorem symmTensor4_smul {d₁ d₂ : ℕ} (c : ℝ) (A : Tensor4 d₁ d₂) :
    symmTensor4 (c • A) = c • symmTensor4 A := by
  ext p q r s
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp
  · simp

private theorem cpTensor4_add_A₁ {d₁ d₂ K : ℕ} (A₁ B₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 (A₁ + B₁) A₂ A₃ A₄ = cpTensor4 A₁ A₂ A₃ A₄ + cpTensor4 B₁ A₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.add_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_smul_A₁ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 (c • A₁) A₂ A₃ A₄ = c • cpTensor4 A₁ A₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.smul_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_add_A₂ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ B₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ (A₂ + B₂) A₃ A₄ = cpTensor4 A₁ A₂ A₃ A₄ + cpTensor4 A₁ B₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.add_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_smul_A₂ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ (c • A₂) A₃ A₄ = c • cpTensor4 A₁ A₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.smul_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_add_A₃ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ B₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ A₂ (A₃ + B₃) A₄ = cpTensor4 A₁ A₂ A₃ A₄ + cpTensor4 A₁ A₂ B₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.add_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_smul_A₃ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ A₂ (c • A₃) A₄ = c • cpTensor4 A₁ A₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.smul_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_add_A₄ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ B₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ A₂ A₃ (A₄ + B₄) = cpTensor4 A₁ A₂ A₃ A₄ + cpTensor4 A₁ A₂ A₃ B₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.add_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem cpTensor4_smul_A₄ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ A₂ A₃ (c • A₄) = c • cpTensor4 A₁ A₂ A₃ A₄ := by
  ext p q r s
  simp only [cpTensor4_def, Finset.sum_apply, Pi.smul_apply, outerProd4_apply, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Additivity of `blockTensor4` in the first factor matrix `A₁`. -/
theorem blockTensor4_add_A₁ {d₁ d₂ K : ℕ} (A₁ B₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 (A₁ + B₁) A₂ A₃ A₄ =
      blockTensor4 A₁ A₂ A₃ A₄ + blockTensor4 B₁ A₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_add_A₁, symmTensor4_add]
  module

/-- Scalar-multiplication homogeneity of `blockTensor4` in the first factor matrix `A₁`. -/
theorem blockTensor4_smul_A₁ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 (c • A₁) A₂ A₃ A₄ = c • blockTensor4 A₁ A₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_smul_A₁, symmTensor4_smul]
  module

/-- Additivity of `blockTensor4` in the second factor matrix `A₂`. -/
theorem blockTensor4_add_A₂ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ B₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ (A₂ + B₂) A₃ A₄ =
      blockTensor4 A₁ A₂ A₃ A₄ + blockTensor4 A₁ B₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_add_A₂, symmTensor4_add]
  module

/-- Scalar-multiplication homogeneity of `blockTensor4` in the second factor matrix `A₂`. -/
theorem blockTensor4_smul_A₂ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ (c • A₂) A₃ A₄ = c • blockTensor4 A₁ A₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_smul_A₂, symmTensor4_smul]
  module

/-- Additivity of `blockTensor4` in the third factor matrix `A₃`. -/
theorem blockTensor4_add_A₃ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ B₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ (A₃ + B₃) A₄ =
      blockTensor4 A₁ A₂ A₃ A₄ + blockTensor4 A₁ A₂ B₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_add_A₃, symmTensor4_add]
  module

/-- Scalar-multiplication homogeneity of `blockTensor4` in the third factor matrix `A₃`. -/
theorem blockTensor4_smul_A₃ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ (c • A₃) A₄ = c • blockTensor4 A₁ A₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_smul_A₃, symmTensor4_smul]
  module

/-- Additivity of `blockTensor4` in the fourth factor matrix `A₄`. -/
theorem blockTensor4_add_A₄ {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ B₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ A₃ (A₄ + B₄) =
      blockTensor4 A₁ A₂ A₃ A₄ + blockTensor4 A₁ A₂ A₃ B₄ := by
  simp only [blockTensor4_def, cpTensor4_add_A₄, symmTensor4_add]
  module

/-- Scalar-multiplication homogeneity of `blockTensor4` in the fourth factor matrix `A₄`. -/
theorem blockTensor4_smul_A₄ {d₁ d₂ K : ℕ} (c : ℝ) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ A₃ (c • A₄) = c • blockTensor4 A₁ A₂ A₃ A₄ := by
  simp only [blockTensor4_def, cpTensor4_smul_A₄, symmTensor4_smul]
  module

/-! ### 3. Algorithm 1: Block Relaxation Monotonicity and Objective Convergence -/

/-- Tuple of four factor matrices `(A₁, A₂, A₃, A₄)` in the rank-$K$ CP parameterization. -/
abbrev FactorTuple (d₁ d₂ K : ℕ) : Type :=
  Matrix (Fin d₁) (Fin K) ℝ × Matrix (Fin (d₁ + 1)) (Fin K) ℝ ×
    Matrix (Fin d₂) (Fin K) ℝ × Matrix (Fin (d₂ + 1)) (Fin K) ℝ

/-- One full sweep of the block relaxation algorithm updating `(A₁, A₂, A₃, A₄)` sequentially
to `(A₁', A₂', A₃', A₄')` by minimizing `blockObjective` along each factor block while keeping
the other three blocks fixed at their latest values, starting from `(A₁, A₂, A₃, A₄)`. -/
def IsBlockRelaxationStep {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ)
    (A₁' : Matrix (Fin d₁) (Fin K) ℝ) (A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃' : Matrix (Fin d₂) (Fin K) ℝ) (A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : Prop :=
  blockObjective m₂Star S₂Star Xs Ys A₁' A₂ A₃ A₄ ≤
    blockObjective m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ ∧
  (∀ B₁, blockObjective m₂Star S₂Star Xs Ys A₁' A₂ A₃ A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys B₁ A₂ A₃ A₄) ∧
  (∀ B₂, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃ A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' B₂ A₃ A₄) ∧
  (∀ B₃, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' A₂' B₃ A₄) ∧
  (∀ B₄, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄' ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' B₄)

/-- Definitional characterization of `IsBlockRelaxationStep`. -/
@[simp]
theorem isBlockRelaxationStep_iff {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ)
    (A₁' : Matrix (Fin d₁) (Fin K) ℝ) (A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃' : Matrix (Fin d₂) (Fin K) ℝ) (A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    IsBlockRelaxationStep m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ A₁' A₂' A₃' A₄' ↔
      blockObjective m₂Star S₂Star Xs Ys A₁' A₂ A₃ A₄ ≤
        blockObjective m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ ∧
      (∀ B₁, blockObjective m₂Star S₂Star Xs Ys A₁' A₂ A₃ A₄ ≤
          blockObjective m₂Star S₂Star Xs Ys B₁ A₂ A₃ A₄) ∧
      (∀ B₂, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃ A₄ ≤
          blockObjective m₂Star S₂Star Xs Ys A₁' B₂ A₃ A₄) ∧
      (∀ B₃, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄ ≤
          blockObjective m₂Star S₂Star Xs Ys A₁' A₂' B₃ A₄) ∧
      (∀ B₄, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄' ≤
          blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' B₄) := Iff.rfl

/-- Constructor for `IsBlockRelaxationStep` from the four coordinate-block optimality
conditions. -/
theorem IsBlockRelaxationStep.of_forall_le {d₁ d₂ n K : ℕ}
    {m₂Star : EuclideanSpace ℝ (Fin d₂)} {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Xs : Fin n → XiSpace d₁} {Ys : Fin n → XiSpace d₂}
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) {A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃ : Matrix (Fin d₂) (Fin K) ℝ} {A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    {A₁' : Matrix (Fin d₁) (Fin K) ℝ} {A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃' : Matrix (Fin d₂) (Fin K) ℝ} {A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    (h₁ : ∀ B₁, blockObjective m₂Star S₂Star Xs Ys A₁' A₂ A₃ A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys B₁ A₂ A₃ A₄)
    (h₂ : ∀ B₂, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃ A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' B₂ A₃ A₄)
    (h₃ : ∀ B₃, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄ ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' A₂' B₃ A₄)
    (h₄ : ∀ B₄, blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄' ≤
      blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' B₄) :
    IsBlockRelaxationStep m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ A₁' A₂' A₃' A₄' :=
  ⟨h₁ A₁, h₁, h₂, h₃, h₄⟩

/-- An infinite sequence of factor-matrix tuples generated by iterative block relaxation. -/
def IsBlockRelaxationTrajectory {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (seq : ℕ → FactorTuple d₁ d₂ K) : Prop :=
  ∀ t : ℕ, IsBlockRelaxationStep m₂Star S₂Star Xs Ys
    (seq t).1 (seq t).2.1 (seq t).2.2.1 (seq t).2.2.2
    (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2

/-- Definitional characterization of `IsBlockRelaxationTrajectory`. -/
@[simp]
theorem isBlockRelaxationTrajectory_iff {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (seq : ℕ → FactorTuple d₁ d₂ K) :
    IsBlockRelaxationTrajectory m₂Star S₂Star Xs Ys seq ↔
      ∀ t : ℕ, IsBlockRelaxationStep m₂Star S₂Star Xs Ys
        (seq t).1 (seq t).2.1 (seq t).2.2.1 (seq t).2.2.2
        (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := Iff.rfl

/-- Each block relaxation sweep monotonically decreases `blockObjective`. -/
theorem blockObjective_antitone_of_step {d₁ d₂ n K : ℕ} {m₂Star : EuclideanSpace ℝ (Fin d₂)}
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} {Xs : Fin n → XiSpace d₁}
    {Ys : Fin n → XiSpace d₂}
    {A₁ : Matrix (Fin d₁) (Fin K) ℝ} {A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃ : Matrix (Fin d₂) (Fin K) ℝ} {A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    {A₁' : Matrix (Fin d₁) (Fin K) ℝ} {A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃' : Matrix (Fin d₂) (Fin K) ℝ} {A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    (hstep : IsBlockRelaxationStep m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ A₁' A₂' A₃' A₄') :
    blockObjective m₂Star S₂Star Xs Ys A₁' A₂' A₃' A₄' ≤
      blockObjective m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ := by
  rcases hstep with ⟨h₀, _, h₂, h₃, h₄⟩
  exact (h₄ A₄).trans ((h₃ A₃).trans ((h₂ A₂).trans h₀))

/-- Along any block relaxation trajectory, the sequence of objective values is antitone. -/
theorem antitone_blockObjective_of_trajectory {d₁ d₂ n K : ℕ}
    {m₂Star : EuclideanSpace ℝ (Fin d₂)} {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Xs : Fin n → XiSpace d₁} {Ys : Fin n → XiSpace d₂}
    {seq : ℕ → FactorTuple d₁ d₂ K}
    (htraj : IsBlockRelaxationTrajectory m₂Star S₂Star Xs Ys seq) :
    Antitone (fun t ↦ blockObjective m₂Star S₂Star Xs Ys
      (seq t).1 (seq t).2.1 (seq t).2.2.1 (seq t).2.2.2) :=
  antitone_nat_of_succ_le fun t ↦ blockObjective_antitone_of_step (htraj t)

/-- Along any block relaxation trajectory with positive semidefinite reference covariance
`S₂Star`, the objective values are antitone, bounded below by `0`, and converge to their
infimum. -/
theorem tendsto_blockObjective_of_trajectory {d₁ d₂ n K : ℕ}
    {m₂Star : EuclideanSpace ℝ (Fin d₂)} {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂Star : S₂Star.PosSemidef) {Xs : Fin n → XiSpace d₁} {Ys : Fin n → XiSpace d₂}
    {seq : ℕ → FactorTuple d₁ d₂ K}
    (htraj : IsBlockRelaxationTrajectory m₂Star S₂Star Xs Ys seq) :
    Tendsto
      (fun t ↦ blockObjective m₂Star S₂Star Xs Ys
        (seq t).1 (seq t).2.1 (seq t).2.2.1 (seq t).2.2.2)
      atTop
      (𝓝 (⨅ t, blockObjective m₂Star S₂Star Xs Ys
        (seq t).1 (seq t).2.1 (seq t).2.2.1 (seq t).2.2.2)) := by
  refine tendsto_atTop_ciInf (antitone_blockObjective_of_trajectory htraj) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact blockObjective_nonneg m₂Star hS₂Star Xs Ys _ _ _ _

/-! ### 4. Sampled Distribution Proxies -/

/-- The empirical sample covariance matrix `sampleCov W` is positive semidefinite for any
sample family. -/
theorem sampleCov_posSemidef {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) :
    (sampleCov W).PosSemidef := by
  rw [sampleCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine Matrix.posSemidef_sum _ fun m _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (W m - sampleMean W).ofLp

/-- The empirical sample covariance matrix `sampleCov W` is symmetric for any sample family. -/
theorem sampleCov_isSymm {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) :
    (sampleCov W).IsSymm := by
  change (sampleCov W)ᵀ = sampleCov W
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (sampleCov_posSemidef W).isHermitian

/-! ### 5. Boundary Projection onto the Gaussian Logarithmic Range -/

private def boundaryProjSet {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {η : ℝ | η ∈ Set.Icc (0 : ℝ) 1 ∧ (η • V + 1).PosSemidef}

private theorem zero_mem_boundaryProjSet {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    (0 : ℝ) ∈ boundaryProjSet V := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)

private theorem bddAbove_boundaryProjSet {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (boundaryProjSet V) :=
  ⟨1, fun _ hη ↦ hη.1.2⟩

private theorem isClosed_boundaryProjSet {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    IsClosed (boundaryProjSet V) := by
  have hcont : Continuous (fun η : ℝ ↦ η • V + (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (continuous_id.smul continuous_const).add continuous_const
  exact isClosed_Icc.inter (isClosed_setOfPred_posSemidef.preimage hcont)

private theorem boundaryProjFactor_mem_boundaryProjSet {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) :
    boundaryProjFactor V ∈ boundaryProjSet V := by
  rw [boundaryProjFactor_def]
  exact (isClosed_boundaryProjSet V).csSup_mem ⟨0, zero_mem_boundaryProjSet V⟩
    (bddAbove_boundaryProjSet V)

/-- For any matrix `V`, the boundary projection factor lies in `[0, 1]`. -/
theorem boundaryProjFactor_mem_Icc {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    boundaryProjFactor V ∈ Set.Icc (0 : ℝ) 1 :=
  (boundaryProjFactor_mem_boundaryProjSet V).1

/-- For any tangent element `y : XiSpace d`, its boundary projection `boundaryProjXi y` lies
in the Gaussian logarithmic range `IsInGaussianLogRange`. -/
theorem isInGaussianLogRange_boundaryProjXi {d : ℕ} (y : XiSpace d) :
    IsInGaussianLogRange (boundaryProjXi y) := by
  rw [isInGaussianLogRange_iff, boundaryProjXi_def, XiSpace.smul_V]
  exact (boundaryProjFactor_mem_boundaryProjSet y.V).2

/-- The boundary projection factor equals `1` if and only if `y` already belongs to the
Gaussian logarithmic range. -/
theorem boundaryProjFactor_eq_one_iff {d : ℕ} (y : XiSpace d) :
    boundaryProjFactor y.V = 1 ↔ IsInGaussianLogRange y := by
  constructor
  · intro h1
    have hmem := (boundaryProjFactor_mem_boundaryProjSet y.V).2
    rw [h1, one_smul] at hmem
    exact (isInGaussianLogRange_iff y).mpr hmem
  · intro hy
    have h1mem : (1 : ℝ) ∈ boundaryProjSet y.V := by
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      simpa using (isInGaussianLogRange_iff y).mp hy
    apply le_antisymm
    · exact (boundaryProjFactor_mem_Icc y.V).2
    · rw [boundaryProjFactor_def]
      exact le_csSup (bddAbove_boundaryProjSet y.V) h1mem

/-- If `y` already lies in the Gaussian logarithmic range, boundary projection leaves `y`
unchanged. -/
theorem boundaryProjXi_eq_self_of_mem {d : ℕ} {y : XiSpace d}
    (hy : IsInGaussianLogRange y) :
    boundaryProjXi y = y := by
  rw [boundaryProjXi_def, (boundaryProjFactor_eq_one_iff y).mpr hy, one_smul]

end Papers.arxiv_2307_06137

end
