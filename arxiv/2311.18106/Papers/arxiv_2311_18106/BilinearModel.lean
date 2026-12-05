module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.SpinGlassConformalKPZ.NestedParisi
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# General Bilinear Hamiltonian Models, Replicated Partition Functions, and Specializations

This module formalizes the mathematical framework of general bilinear random Hamiltonian models,
their quenched free energy and zero-temperature ground-state limits, the integer-replica Gaussian
moment generating function and overlap Gram matrix representation, the replica saddle-point action
and its stationarity system, and concrete statistical-physics specializations (the
Sherrington–Kirkpatrick model, the square-root Hopfield model, the asymmetric Little model, and
the positive binary and spherical perceptrons) from Sections 2.1, 2.2, and 4 of Mihailo Stojnic,
*Generic proving of replica symmetry breaking*, `arXiv:2311.18106v1`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.gaussVec`, `Papers.arxiv_2311_18106.gaussMat`,
  `Papers.arxiv_2311_18106.toMatrix`: standard i.i.d. Gaussian disorder measures on
  `Fin N → ℝ` and `Fin m × Fin n → ℝ`, and matrix reshaping `toMatrix`.
- `Papers.arxiv_2311_18106.vecNormSq`, `Papers.arxiv_2311_18106.vecNorm`,
  `Papers.arxiv_2311_18106.vecDot`, `Papers.arxiv_2311_18106.vecDot_eq_dotProduct`,
  `Papers.arxiv_2311_18106.IsUnitNormVec`, `Papers.arxiv_2311_18106.IsUnitNormFamily`:
  Euclidean squared norm, norm, inner product, Cauchy–Schwarz inequality, and unit-sphere
  configuration predicates.
- `Papers.arxiv_2311_18106.bilinearHamiltonian`, `Papers.arxiv_2311_18106.bilinearPartition`,
  `Papers.arxiv_2311_18106.bilinearFreeEnergyN`, `Papers.arxiv_2311_18106.bilinearFreeEnergy`,
  `Papers.arxiv_2311_18106.bilinearGroundStateEnergy`: bilinear Hamiltonian $\mathcal{H}(G) =
  \mathbf{y}^T G \mathbf{x}$, partition function $Z_{\mathrm{sq}}(\beta, G)$, finite-size and
  thermodynamic-limit quenched free energies, ground-state limit, Gaussian integrability
  `integrable_log_bilinearPartition`, and zero-temperature convergence
  `tendsto_log_bilinearPartition_div_beta`.
- `Papers.arxiv_2311_18106.hasDerivAt_log_integral_bilinearPartition_rpow_zero`,
  `Papers.arxiv_2311_18106.tendsto_replica_log_moment`: rigorous replica-trick derivative at
  $n_r = 0$ and limit $\lim_{n_r \to 0} n_r^{-1} \log \mathbb{E}_G[Z_{\mathrm{sq}}(\beta, G)^{n_r}]
  = \mathbb{E}_G[\log Z_{\mathrm{sq}}(\beta, G)]$.
- `Papers.arxiv_2311_18106.replicaOverlapP`, `Papers.arxiv_2311_18106.replicaOverlapQ`,
  `Papers.arxiv_2311_18106.sum_sq_replica_coupling_eq_trace`,
  `Papers.arxiv_2311_18106.integral_exp_sum_bilinearHamiltonian_eq`,
  `Papers.arxiv_2311_18106.integral_bilinearPartition_pow_eq`: replica overlap Gram matrices
  $P = X^T X$ and $Q = Y^T Y$, the trace-Frobenius decoupling identity, single-configuration
  Gaussian MGF evaluation, and the full replicated partition function formula.
- `Papers.arxiv_2311_18106.saddleActionFull`, `Papers.arxiv_2311_18106.saddleLambda`,
  `Papers.arxiv_2311_18106.saddleGamma`, `Papers.arxiv_2311_18106.saddleAction`,
  `Papers.arxiv_2311_18106.hasDerivAt_saddleActionFull_P_entry`,
  `Papers.arxiv_2311_18106.hasDerivAt_saddleActionFull_Q_entry`,
  `Papers.arxiv_2311_18106.deriv_saddleActionFull_eq_zero_iff`,
  `Papers.arxiv_2311_18106.saddleActionFull_at_saddle_eq_saddleAction`,
  `Papers.arxiv_2311_18106.saddleActionFull_printedGamma_ne_saddleAction`: replica saddle-point
  action functional, partial derivatives with respect to $P$ and $Q$, unique multiplier
  stationarity $\Lambda_{\mathrm{saddle}} = -(\beta^2 / 2) Q$ and
  $\Gamma_{\mathrm{saddle}} = -(\beta^2 / 2) P$, reduced saddle action, and errata counterexample.
- `Papers.arxiv_2311_18106.skConfigVec`, `Papers.arxiv_2311_18106.skConfigFamily`,
  `Papers.arxiv_2311_18106.IsNormalizedHypercubeVec`,
  `Papers.arxiv_2311_18106.IsNormalizedHypercubeFamily`,
  `Papers.arxiv_2311_18106.IsPositiveUnitSphereVec`,
  `Papers.arxiv_2311_18106.IsPositiveUnitSphereFamily`,
  `Papers.arxiv_2311_18106.IsSKModelSpecialization`,
  `Papers.arxiv_2311_18106.IsSqrtHopfieldSpecialization`,
  `Papers.arxiv_2311_18106.IsAsymmetricLittleSpecialization`,
  `Papers.arxiv_2311_18106.IsPositiveBinaryPerceptronSpecialization`,
  `Papers.arxiv_2311_18106.IsPositiveSphericalPerceptronSpecialization`: canonical configurations
  and model specializations with constructive unit-norm and positive-orthant witnesses.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`):
- Section 2.1:
  - `\label{eq:hamsqrt}` (eq. 1): `bilinearHamiltonian`, `bilinearHamiltonian_def`,
    `bilinearHamiltonian_eq_dotProduct_mulVec`, `abs_bilinearHamiltonian_toMatrix_le`.
  - `\label{eq:partfunsqrt}` (eq. 2): `bilinearPartition`, `bilinearPartition_def`,
    `bilinearPartition_pos`, `bilinearPartition_zero_beta`, `log_bilinearPartition_bounds`,
    `integrable_log_bilinearPartition`.
  - `\label{eq:logpartfunsqrt}` (eq. 3): `bilinearFreeEnergyN`, `bilinearFreeEnergy`.
  - `\label{eq:limlogpartfunsqrt}` (eq. 4): `bilinearGroundStateEnergy`,
    `tendsto_log_bilinearPartition_div_beta`.
- Section 2.2:
  - `\label{eq:logZn0sqrt}` (eq. 5): `hasDerivAt_log_integral_bilinearPartition_rpow_zero`,
    `tendsto_replica_log_moment`.
  - `\label{eq:rep1sqrt}` (eq. 6) and `\label{eq:defQYsqrt}` (eq. 7): `replicaOverlapP`,
    `replicaOverlapQ`, `replicaOverlapP_isSymm`, `replicaOverlapQ_isSymm`,
    `replicaOverlapP_diag_of_unitNorm`, `replicaOverlapQ_diag_of_unitNorm`,
    `sum_sq_replica_coupling_eq_trace`, `integral_exp_sum_bilinearHamiltonian_eq`,
    `integral_bilinearPartition_pow_eq`.
  - `\label{eq:defssaddlesqrt}` (eq. 11), `\label{eq:saddlelamsqrt}` (eq. 12),
    `\label{eq:saddlelam1sqrt}` (eq. 13), `\label{eq:defssaddle1sqrt}` (eq. 14):
    `saddleActionFull`, `saddleLambda`, `saddleGamma`, `saddleAction`,
    `hasDerivAt_saddleActionFull_P_entry`, `hasDerivAt_saddleActionFull_Q_entry`,
    `deriv_saddleActionFull_eq_zero_iff`, `saddleActionFull_at_saddle_eq_saddleAction`.
- Section 2.1 & Section 4:
  `skConfigVec`, `isUnitNormVec_skConfigVec`, `skConfigFamily`, `isUnitNormFamily_skConfigFamily`,
  `IsNormalizedHypercubeVec`, `IsNormalizedHypercubeFamily`, `IsPositiveUnitSphereVec`,
  `IsPositiveUnitSphereFamily`, `exists_isPositiveUnitSphereVec`,
  `IsSKModelSpecialization`, `IsSqrtHopfieldSpecialization`, `IsAsymmetricLittleSpecialization`,
  `IsPositiveBinaryPerceptronSpecialization`, `IsPositiveSphericalPerceptronSpecialization`.

## Formalization Notes

In `genprovrsb.tex` line 817 (`\label{eq:defssaddlesqrt}`, eq. 11),
the fourth term is printed as $\log(\sum_{X \in S_X} e^{-\mathrm{tr}(\Gamma X^T X)})^{1/n}$ with
$\Gamma$ in place of $\Lambda$; the preceding line 809 and the substituted reduced action in
line 834 (`\label{eq:defssaddle1sqrt}`, eq. 14) confirm that the $X$-channel multiplier is
$\Lambda$, formalized in `saddleActionFull` and witnessed by
`saddleActionFull_printedGamma_ne_saddleAction`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Gaussian disorder measures and Euclidean vector helpers -/

/-- Standard i.i.d. Gaussian measure $\mathcal{N}(0, 1)^{\otimes N}$ on `Fin N → ℝ`,
re-exporting `ProbabilityTheory.gaussVec`. -/
noncomputable abbrev gaussVec (N : ℕ) : Measure (Fin N → ℝ) :=
  ProbabilityTheory.gaussVec N

/-- Definitional expansion of `gaussVec`. -/
theorem gaussVec_def (N : ℕ) : gaussVec N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 :=
  ProbabilityTheory.gaussVec_def N

/-- Standard i.i.d. Gaussian disorder measure $\mathcal{N}(0, 1)^{\otimes (m \times n)}$ on
`Fin m × Fin n → ℝ`. -/
noncomputable def gaussMat (m n : ℕ) : Measure (Fin m × Fin n → ℝ) :=
  Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1

/-- Definitional expansion of `gaussMat`. -/
theorem gaussMat_def (m n : ℕ) :
    gaussMat m n = Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1 := rfl

/-- `gaussMat m n` is a probability measure on `Fin m × Fin n → ℝ`. -/
instance instIsProbabilityMeasureGaussMat (m n : ℕ) : IsProbabilityMeasure (gaussMat m n) := by
  rw [gaussMat_def]; infer_instance

/-- Reshapes a disorder sample `g : Fin m × Fin n → ℝ` into an $m \times n$ real matrix. -/
def toMatrix {m n : ℕ} (g : Fin m × Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ g (i, j)

/-- Definitional expansion of `toMatrix`. -/
theorem toMatrix_def {m n : ℕ} (g : Fin m × Fin n → ℝ) :
    toMatrix g = Matrix.of fun i j ↦ g (i, j) := rfl

/-- Entrywise evaluation of `toMatrix g`. -/
@[simp, grind =]
theorem toMatrix_apply {m n : ℕ} (g : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    toMatrix g i j = g (i, j) := rfl

/-- Squared Euclidean norm $\sum_{i=0}^{N-1} v_i^2$ of a vector `v : Fin N → ℝ`. -/
def vecNormSq {N : ℕ} (v : Fin N → ℝ) : ℝ := ∑ i : Fin N, v i ^ 2

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def {N : ℕ} (v : Fin N → ℝ) : vecNormSq v = ∑ i : Fin N, v i ^ 2 := rfl

/-- Euclidean norm $\sqrt{\sum_{i=0}^{N-1} v_i^2}$ of a vector `v : Fin N → ℝ`. -/
noncomputable def vecNorm {N : ℕ} (v : Fin N → ℝ) : ℝ := √(vecNormSq v)

/-- Definitional expansion of `vecNorm`. -/
theorem vecNorm_def {N : ℕ} (v : Fin N → ℝ) : vecNorm v = √(vecNormSq v) := rfl

/-- Euclidean inner product $\sum_{i=0}^{N-1} u_i v_i$ of two vectors `u, v : Fin N → ℝ`. -/
def vecDot {N : ℕ} (u v : Fin N → ℝ) : ℝ := ∑ i : Fin N, u i * v i

/-- Definitional expansion of `vecDot`. -/
theorem vecDot_def {N : ℕ} (u v : Fin N → ℝ) : vecDot u v = ∑ i : Fin N, u i * v i := rfl

/-- Equivalence of `vecDot` with `Matrix.dotProduct` (`u ⬝ᵥ v`). -/
theorem vecDot_eq_dotProduct {N : ℕ} (u v : Fin N → ℝ) : vecDot u v = u ⬝ᵥ v := rfl

/-- Symmetry of the Euclidean inner product `vecDot`. -/
theorem vecDot_comm {N : ℕ} (u v : Fin N → ℝ) : vecDot u v = vecDot v u := by
  simp_rw [vecDot, mul_comm]

/-- Nonnegativity of the squared Euclidean norm `vecNormSq`. -/
theorem vecNormSq_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of the Euclidean norm `vecNorm`. -/
theorem vecNorm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- The inner product of a vector with itself equals its squared Euclidean norm. -/
@[simp, grind =]
theorem vecDot_self_eq_vecNormSq {N : ℕ} (v : Fin N → ℝ) : vecDot v v = vecNormSq v := by
  simp_rw [vecDot, vecNormSq, sq]

/-- Squaring `vecNorm v` recovers `vecNormSq v`. -/
@[simp, grind =]
theorem vecNorm_sq {N : ℕ} (v : Fin N → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

/-- Cauchy–Schwarz inequality for `vecDot` and `vecNorm` on `Fin N → ℝ`. -/
theorem abs_vecDot_le_vecNorm_mul_vecNorm {N : ℕ} (u v : Fin N → ℝ) :
    |vecDot u v| ≤ vecNorm u * vecNorm v := by
  have hcs : vecDot u v ^ 2 ≤ vecNormSq u * vecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← Real.sqrt_sq_eq_abs, vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hcs

/-- Predicate stating that `v : Fin N → ℝ` lies on the unit sphere $\mathbb{S}^{N-1}$
(`vecNorm v = 1`). -/
def IsUnitNormVec {N : ℕ} (v : Fin N → ℝ) : Prop := vecNorm v = 1

/-- Definitional expansion of `IsUnitNormVec`. -/
theorem isUnitNormVec_def {N : ℕ} (v : Fin N → ℝ) : IsUnitNormVec v = (vecNorm v = 1) := rfl

/-- Characterization of `IsUnitNormVec` in terms of `vecNorm`. -/
@[simp, grind =]
theorem isUnitNormVec_iff {N : ℕ} {v : Fin N → ℝ} : IsUnitNormVec v ↔ vecNorm v = 1 := Iff.rfl

/-- `v` has unit Euclidean norm if and only if its squared norm `vecNormSq v` equals `1`. -/
theorem isUnitNormVec_iff_vecNormSq {N : ℕ} {v : Fin N → ℝ} :
    IsUnitNormVec v ↔ vecNormSq v = 1 := by
  rw [isUnitNormVec_iff, vecNorm_def]
  constructor
  · intro h
    calc vecNormSq v = √(vecNormSq v) ^ 2 := (Real.sq_sqrt (vecNormSq_nonneg v)).symm
      _ = 1 := by rw [h, one_pow]
  · intro h
    rw [h, Real.sqrt_one]

/-- Predicate stating that every member of a configuration family `x : Fin l → Fin N → ℝ` has unit
Euclidean norm. -/
def IsUnitNormFamily {l N : ℕ} (x : Fin l → Fin N → ℝ) : Prop :=
  ∀ i : Fin l, IsUnitNormVec (x i)

/-- Definitional expansion of `IsUnitNormFamily`. -/
theorem isUnitNormFamily_def {l N : ℕ} (x : Fin l → Fin N → ℝ) :
    IsUnitNormFamily x = (∀ i : Fin l, IsUnitNormVec (x i)) := rfl

/-- Pointwise characterization of `IsUnitNormFamily`. -/
@[simp, grind =]
theorem isUnitNormFamily_iff {l N : ℕ} {x : Fin l → Fin N → ℝ} :
    IsUnitNormFamily x ↔ ∀ i : Fin l, IsUnitNormVec (x i) := Iff.rfl

/-! ### 2. Bilinear Hamiltonian, Partition Function, Free Energy, and Ground State Limit -/

/-- The bilinear Hamiltonian $\mathcal{H}(G) = \mathbf{y}^T G \mathbf{x} =
\sum_{i=1}^m \sum_{j=1}^n y_i G_{i, j} x_j$ associated with an interaction matrix
`G : Matrix (Fin m) (Fin n) ℝ` and configuration vectors `x : Fin n → ℝ` and `y : Fin m → ℝ`. -/
def bilinearHamiltonian {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, y i * G i j * x j

/-- Definitional expansion of `bilinearHamiltonian`. -/
theorem bilinearHamiltonian_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    bilinearHamiltonian G x y = ∑ i : Fin m, ∑ j : Fin n, y i * G i j * x j := rfl

/-- Matrix-vector inner product representation $\mathcal{H}(G) = \mathbf{y} \cdot (G \mathbf{x})$
of `bilinearHamiltonian`. -/
theorem bilinearHamiltonian_eq_dotProduct_mulVec {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bilinearHamiltonian G x y = y ⬝ᵥ G.mulVec x := by
  simp only [bilinearHamiltonian, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The bilinear Hamiltonian vanishes when the interaction matrix is zero. -/
@[simp, grind =]
theorem bilinearHamiltonian_zero_left {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bilinearHamiltonian (0 : Matrix (Fin m) (Fin n) ℝ) x y = 0 := by
  simp [bilinearHamiltonian]

/-- The bilinear Hamiltonian vanishes when the right configuration vector `x` is zero. -/
@[simp, grind =]
theorem bilinearHamiltonian_zero_right {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    bilinearHamiltonian G 0 y = 0 := by
  simp [bilinearHamiltonian]

/-- Negating the interaction matrix negates `bilinearHamiltonian`. -/
@[simp, grind =]
theorem bilinearHamiltonian_neg_left {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    bilinearHamiltonian (-G) x y = -bilinearHamiltonian G x y := by
  simp_rw [bilinearHamiltonian, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Additivity of `bilinearHamiltonian` in the interaction matrix `G`. -/
theorem bilinearHamiltonian_add_left {m n : ℕ} (G₁ G₂ : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    bilinearHamiltonian (G₁ + G₂) x y =
      bilinearHamiltonian G₁ x y + bilinearHamiltonian G₂ x y := by
  simp_rw [bilinearHamiltonian, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Entrywise absolute-value bound for `bilinearHamiltonian (toMatrix g) x y`. -/
theorem abs_bilinearHamiltonian_toMatrix_le {m n : ℕ} (g : Fin m × Fin n → ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    |bilinearHamiltonian (toMatrix g) x y| ≤
      ∑ p : Fin m × Fin n, |y p.1| * |x p.2| * |g p| := by
  rw [bilinearHamiltonian, Fintype.sum_prod_type]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [toMatrix_apply, abs_mul, abs_mul]
  exact le_of_eq (by ring)

/-- The bilinear partition function
$Z_{\mathrm{sq}}(\beta, G) = \sum_{i_1=1}^l \sum_{i_2=1}^l \exp(\beta \mathbf{y}^{(i_2)T} G
\mathbf{x}^{(i_1)})$ at inverse temperature `β`. -/
noncomputable def bilinearPartition {m n l : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) : ℝ :=
  ∑ i₁ : Fin l, ∑ i₂ : Fin l, Real.exp (β * bilinearHamiltonian G (x i₁) (y i₂))

/-- Definitional expansion of `bilinearPartition`. -/
theorem bilinearPartition_def {m n l : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    bilinearPartition β G x y =
      ∑ i₁ : Fin l, ∑ i₂ : Fin l, Real.exp (β * bilinearHamiltonian G (x i₁) (y i₂)) := rfl

/-- Rewriting `bilinearPartition` as a single sum over the product index type `Fin l × Fin l`. -/
theorem bilinearPartition_eq_sum_prod {m n l : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    bilinearPartition β G x y =
      ∑ p : Fin l × Fin l, Real.exp (β * bilinearHamiltonian G (x p.1) (y p.2)) :=
  (Fintype.sum_prod_type
    (fun p : Fin l × Fin l ↦ Real.exp (β * bilinearHamiltonian G (x p.1) (y p.2)))).symm

/-- Rewriting `Real.log (bilinearPartition β G x y)` as `Finset.logSumExp` over
`Finset.univ : Finset (Fin l × Fin l)`. -/
theorem log_bilinearPartition_eq_logSumExp {m n l : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    Real.log (bilinearPartition β G x y) =
      (Finset.univ : Finset (Fin l × Fin l)).logSumExp
        (fun p ↦ β * bilinearHamiltonian G (x p.1) (y p.2)) := by
  rw [Finset.logSumExp_def, bilinearPartition_eq_sum_prod]

/-- Nonemptiness of `Finset.univ : Finset (Fin l × Fin l)` whenever `0 < l`. -/
theorem univProdNonempty {l : ℕ} (hl : 0 < l) :
    (Finset.univ : Finset (Fin l × Fin l)).Nonempty :=
  ⟨(⟨0, hl⟩, ⟨0, hl⟩), Finset.mem_univ _⟩

/-- For `0 < l`, the bilinear partition function `bilinearPartition β G x y` is strictly
positive. -/
theorem bilinearPartition_pos {m n l : ℕ} (hl : 0 < l) (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    0 < bilinearPartition β G x y := by
  rw [bilinearPartition_eq_sum_prod]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (univProdNonempty hl)

/-- At zero inverse temperature `β = 0`, `bilinearPartition 0 G x y` equals `(l : ℝ) ^ 2`. -/
@[simp, grind =]
theorem bilinearPartition_zero_beta {m n l : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    bilinearPartition 0 G x y = (l : ℝ) ^ 2 := by
  simp [bilinearPartition, sq]

private lemma sup'_mul_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (f : ι → ℝ) :
    s.sup' hs (fun i ↦ β * f i) = β * s.sup' hs f := by
  refine le_antisymm (s.sup'_le hs _ fun i hi ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (s.le_sup' f hi) hβ
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_mem_eq_sup' hs f
    rw [hmax]
    exact s.le_sup' (fun i ↦ β * f i) hi₀

/-- Sandwich bounds for `Real.log (bilinearPartition β G x y)` at `0 < l` and `0 ≤ β` in terms of
the maximum of `bilinearHamiltonian` over all configuration pairs and the entropy term
`Real.log ((l : ℝ) ^ 2)`. -/
theorem log_bilinearPartition_bounds {m n l : ℕ} (hl : 0 < l) {β : ℝ} (hβ : 0 ≤ β)
    (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    β * Finset.univ.sup' (univProdNonempty hl)
        (fun p : Fin l × Fin l ↦ bilinearHamiltonian G (x p.1) (y p.2)) ≤
      Real.log (bilinearPartition β G x y) ∧
    Real.log (bilinearPartition β G x y) ≤
      β * Finset.univ.sup' (univProdNonempty hl)
        (fun p : Fin l × Fin l ↦ bilinearHamiltonian G (x p.1) (y p.2)) +
        Real.log ((l : ℝ) ^ 2) := by
  have hs := univProdNonempty hl
  rw [log_bilinearPartition_eq_logSumExp]
  have hsup := sup'_mul_nonneg hs hβ
    (fun p : Fin l × Fin l ↦ bilinearHamiltonian G (x p.1) (y p.2))
  have hcard : ((Finset.univ : Finset (Fin l × Fin l)).card : ℝ) = (l : ℝ) ^ 2 := by
    simp [sq]
  constructor
  · rw [← hsup]
    exact Finset.sup'_le_logSumExp hs _
  · rw [← hsup, ← hcard]
    exact Finset.logSumExp_le_sup'_add_log_card hs _

private lemma abs_log_bilinearPartition_le {m n l : ℕ} (hl : 0 < l) (β : ℝ)
    (g : Fin m × Fin n → ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    |Real.log (bilinearPartition β (toMatrix g) x y)| ≤
      |Real.log ((l : ℝ) ^ 2)| +
        (|β| * ∑ q : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|) *
          ∑ p : Fin m × Fin n, |g p| := by
  have hs := univProdNonempty hl
  set C : ℝ := |β| * ∑ q : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|
  have hdiff :
      |Real.log (bilinearPartition β (toMatrix g) x y) -
        Real.log (bilinearPartition β (toMatrix 0) x y)| ≤
      C * ∑ p : Fin m × Fin n, |g p| := by
    rw [log_bilinearPartition_eq_logSumExp, log_bilinearPartition_eq_logSumExp]
    refine abs_logSumExp_sub_le hs fun q _ ↦ ?_
    have h0 : toMatrix (0 : Fin m × Fin n → ℝ) = 0 := by ext i j; rfl
    rw [h0, bilinearHamiltonian_zero_left, mul_zero, sub_zero, abs_mul]
    have hle : |bilinearHamiltonian (toMatrix g) (x q.1) (y q.2)| ≤
        (∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|) * ∑ p : Fin m × Fin n, |g p| := by
      refine (abs_bilinearHamiltonian_toMatrix_le g (x q.1) (y q.2)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hterm : |y q.2 p.1| * |x q.1 p.2| ≤
          ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j| := by
        rw [← Fintype.sum_prod_type (fun r : Fin m × Fin n ↦ |y q.2 r.1| * |x q.1 r.2|)]
        exact Finset.single_le_sum (f := fun r : Fin m × Fin n ↦ |y q.2 r.1| * |x q.1 r.2|)
          (fun r _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ p)
      exact mul_le_mul_of_nonneg_right hterm (abs_nonneg (g p))
    have hq_le : ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j| ≤
        ∑ r : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y r.2 i| * |x r.1 j| :=
      Finset.single_le_sum
        (f := fun r : Fin l × Fin l ↦ ∑ i : Fin m, ∑ j : Fin n, |y r.2 i| * |x r.1 j|)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ q)
    calc |β| * |bilinearHamiltonian (toMatrix g) (x q.1) (y q.2)|
        ≤ |β| * ((∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|) *
            ∑ p : Fin m × Fin n, |g p|) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg β)
      _ ≤ |β| * ((∑ r : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y r.2 i| * |x r.1 j|) *
            ∑ p : Fin m × Fin n, |g p|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            (abs_nonneg β)
      _ = C * ∑ p : Fin m × Fin n, |g p| := by ring
  have h0_part : bilinearPartition β (toMatrix (0 : Fin m × Fin n → ℝ)) x y = (l : ℝ) ^ 2 := by
    have h0 : toMatrix (0 : Fin m × Fin n → ℝ) = 0 := by ext i j; rfl
    simp [bilinearPartition, h0, sq]
  rw [h0_part] at hdiff
  calc |Real.log (bilinearPartition β (toMatrix g) x y)|
      = |(Real.log (bilinearPartition β (toMatrix g) x y) - Real.log ((l : ℝ) ^ 2)) +
          Real.log ((l : ℝ) ^ 2)| := by ring_nf
    _ ≤ |Real.log (bilinearPartition β (toMatrix g) x y) - Real.log ((l : ℝ) ^ 2)| +
          |Real.log ((l : ℝ) ^ 2)| := abs_add_le _ _
    _ ≤ |Real.log ((l : ℝ) ^ 2)| + C * ∑ p : Fin m × Fin n, |g p| := by linarith

private lemma continuous_bilinearPartition {m n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    Continuous (fun g : Fin m × Fin n → ℝ ↦ bilinearPartition β (toMatrix g) x y) := by
  unfold bilinearPartition bilinearHamiltonian toMatrix
  fun_prop

/-- For any inverse temperature `β` and configuration families `x` and `y`, the log-partition
function `g ↦ Real.log (bilinearPartition β (toMatrix g) x y)` is integrable under the Gaussian
disorder measure `gaussMat m n`. -/
theorem integrable_log_bilinearPartition {m n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    Integrable (fun g : Fin m × Fin n → ℝ ↦ Real.log (bilinearPartition β (toMatrix g) x y))
      (gaussMat m n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [bilinearPartition]
  set C : ℝ := |β| * ∑ q : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|
  have hC : 0 ≤ C :=
    mul_nonneg (abs_nonneg β)
      (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  set M : ℝ := |Real.log ((l : ℝ) ^ 2)| + C + 1
  have hprod_int :
      Integrable (fun g : Fin m × Fin n → ℝ ↦ ∏ p : Fin m × Fin n, Real.exp (1 * |g p|))
        (gaussMat m n) := by
    rw [gaussMat_def]
    exact Integrable.fintype_prod (μ := fun _ : Fin m × Fin n ↦ gaussianReal 0 1)
      fun _ ↦ integrable_exp_abs_mul_gaussianReal 1
  have hcont : Continuous (fun g : Fin m × Fin n → ℝ ↦
      Real.log (bilinearPartition β (toMatrix g) x y)) :=
    (continuous_bilinearPartition β x y).log fun g ↦
      (bilinearPartition_pos hl β (toMatrix g) x y).ne'
  refine (hprod_int.const_mul M).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : 1 + ∑ p : Fin m × Fin n, |g p| ≤ ∏ p : Fin m × Fin n, Real.exp (1 * |g p|) := by
    have hexp : ∏ p : Fin m × Fin n, Real.exp (1 * |g p|) =
        Real.exp (∑ p : Fin m × Fin n, |g p|) := by
      simp_rw [one_mul, ← Real.exp_sum]
    rw [hexp]
    linarith [Real.add_one_le_exp (∑ p : Fin m × Fin n, |g p|)]
  have hsum_nonneg : 0 ≤ ∑ p : Fin m × Fin n, |g p| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |Real.log (bilinearPartition β (toMatrix g) x y)|
      ≤ |Real.log ((l : ℝ) ^ 2)| + C * ∑ p : Fin m × Fin n, |g p| :=
        abs_log_bilinearPartition_le hl β g x y
    _ ≤ M * (1 + ∑ p : Fin m × Fin n, |g p|) := by
        dsimp [M]; nlinarith [abs_nonneg (Real.log ((l : ℝ) ^ 2))]
    _ ≤ M * ∏ p : Fin m × Fin n, Real.exp (1 * |g p|) :=
        mul_le_mul_of_nonneg_left h1 (by dsimp [M]; positivity)

/-- Finite-size average quenched free energy
$f_{\mathrm{sq}, n}(\beta) = \frac{\mathbb{E}_G \log Z_{\mathrm{sq}}(\beta, G)}{\beta \sqrt{n}}$. -/
noncomputable def bilinearFreeEnergyN {m n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) : ℝ :=
  (β * √(n : ℝ))⁻¹ *
    ∫ g : Fin m × Fin n → ℝ, Real.log (bilinearPartition β (toMatrix g) x y) ∂gaussMat m n

/-- Definitional expansion of `bilinearFreeEnergyN`. -/
theorem bilinearFreeEnergyN_def {m n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    bilinearFreeEnergyN β x y =
      (β * √(n : ℝ))⁻¹ *
        ∫ g : Fin m × Fin n → ℝ, Real.log (bilinearPartition β (toMatrix g) x y)
          ∂gaussMat m n := rfl

/-- Thermodynamic-limit average quenched free energy
$f_{\mathrm{sq}}(\beta) = \lim_{n \to \infty} f_{\mathrm{sq}, n}(\beta_n)$ along system-size
sequences `mSeq` and `lSeq`. -/
noncomputable def bilinearFreeEnergy (mSeq lSeq : ℕ → ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ) : ℝ :=
  limUnder atTop (fun n ↦ bilinearFreeEnergyN (β n) (x n) (y n))

/-- Definitional expansion of `bilinearFreeEnergy`. -/
theorem bilinearFreeEnergy_def (mSeq lSeq : ℕ → ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ) :
    bilinearFreeEnergy mSeq lSeq β x y =
      limUnder atTop (fun n ↦ bilinearFreeEnergyN (β n) (x n) (y n)) := rfl

/-- Zero-temperature ground-state free energy limit
$\lim_{\beta \to \infty} f_{\mathrm{sq}}(\beta)$. -/
noncomputable def bilinearGroundStateEnergy (mSeq lSeq : ℕ → ℕ) (β : ℝ → ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ) : ℝ :=
  limUnder atTop (fun b : ℝ ↦ bilinearFreeEnergy mSeq lSeq (β b) x y)

/-- Definitional expansion of `bilinearGroundStateEnergy`. -/
theorem bilinearGroundStateEnergy_def (mSeq lSeq : ℕ → ℕ) (β : ℝ → ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ) :
    bilinearGroundStateEnergy mSeq lSeq β x y =
      limUnder atTop (fun b : ℝ ↦ bilinearFreeEnergy mSeq lSeq (β b) x y) := rfl

/-- Zero-temperature ground-state convergence at finite system size: for `0 < l`, as
$\beta \to \infty$, $(\beta \sqrt{n})^{-1} \log Z_{\mathrm{sq}}(\beta, G)$ converges to
$n^{-1/2} \max_{i_1, i_2} \mathcal{H}(G)(\mathbf{x}^{(i_1)}, \mathbf{y}^{(i_2)})$. -/
theorem tendsto_log_bilinearPartition_div_beta {m n l : ℕ} (hl : 0 < l)
    (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    Tendsto (fun β : ℝ ↦ (β * √(n : ℝ))⁻¹ * Real.log (bilinearPartition β G x y)) atTop
      (𝓝 ((√(n : ℝ))⁻¹ * Finset.univ.sup' (univProdNonempty hl)
        (fun p : Fin l × Fin l ↦ bilinearHamiltonian G (x p.1) (y p.2)))) := by
  set M := Finset.univ.sup' (univProdNonempty hl)
    (fun p : Fin l × Fin l ↦ bilinearHamiltonian G (x p.1) (y p.2))
  have hdiv : Tendsto (fun β : ℝ ↦ Real.log ((l : ℝ) ^ 2) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hup : Tendsto (fun β : ℝ ↦ M + Real.log ((l : ℝ) ^ 2) / β) atTop (𝓝 M) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hbeta : Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (bilinearPartition β G x y)) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hb := (log_bilinearPartition_bounds hl hβ.le G x y).1
      exact (le_inv_mul_iff₀ hβ).mpr hb
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hb := (log_bilinearPartition_bounds hl hβ.le G x y).2
      rw [inv_mul_le_iff₀ hβ, mul_add, mul_div_cancel₀ _ hβ.ne']
      exact hb
  have hscale := hbeta.const_mul (√(n : ℝ))⁻¹
  refine hscale.congr fun β ↦ by ring

/-! ### 3. Replica Trick, Replicated Partition Function MGF, and Saddle Action -/

/-- Exact derivative at $n_r = 0$ of the log-moment generating function
$n_r \mapsto \log \mathbb{E}_G[Z_{\mathrm{sq}}(\beta, G)^{n_r}]$ for `0 < l`. -/
theorem hasDerivAt_log_integral_bilinearPartition_rpow_zero {m n l : ℕ} (hl : 0 < l) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    HasDerivAt
      (fun n_r : ℝ ↦
        Real.log (∫ g : Fin m × Fin n → ℝ,
          (bilinearPartition β (toMatrix g) x y) ^ n_r ∂gaussMat m n))
      (∫ g : Fin m × Fin n → ℝ,
        Real.log (bilinearPartition β (toMatrix g) x y) ∂gaussMat m n) 0 := by
  let Z : (Fin m × Fin n → ℝ) → ℝ := fun g ↦ bilinearPartition β (toMatrix g) x y
  let L : (Fin m × Fin n → ℝ) → ℝ := fun g ↦ Real.log (Z g)
  have hZ_pos : ∀ g, 0 < Z g := fun g ↦ bilinearPartition_pos hl β (toMatrix g) x y
  have hZ_cont : Continuous Z := continuous_bilinearPartition β x y
  have hL_cont : Continuous L := hZ_cont.log fun g ↦ (hZ_pos g).ne'
  set C : ℝ := |β| * ∑ q : Fin l × Fin l, ∑ i : Fin m, ∑ j : Fin n, |y q.2 i| * |x q.1 j|
  set A : ℝ := |Real.log ((l : ℝ) ^ 2)|
  let bound : (Fin m × Fin n → ℝ) → ℝ := fun g ↦
    Real.exp (2 * A) * ∏ p : Fin m × Fin n, Real.exp ((2 * C) * |g p|)
  have hbound_int : Integrable bound (gaussMat m n) := by
    refine (Integrable.fintype_prod (μ := fun _ : Fin m × Fin n ↦ gaussianReal 0 1)
      fun _ ↦ integrable_exp_abs_mul_gaussianReal (2 * C)).const_mul (Real.exp (2 * A))
  have hF_deriv :
      HasDerivAt (fun n_r : ℝ ↦ ∫ g : Fin m × Fin n → ℝ, (Z g) ^ n_r ∂gaussMat m n)
        (∫ g : Fin m × Fin n → ℝ, L g * (Z g) ^ (0 : ℝ) ∂gaussMat m n) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun n_r g ↦ (Z g) ^ n_r)
      (F' := fun n_r g ↦ L g * (Z g) ^ n_r)
      (s := Metric.ball (0 : ℝ) 1)
      (bound := bound)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun n_r ↦
        (hZ_cont.rpow_const fun g ↦ Or.inl (hZ_pos g).ne').aestronglyMeasurable)
      (by simp only [Real.rpow_zero]; exact integrable_const 1)
      (hL_cont.mul (hZ_cont.rpow_const fun g ↦ Or.inl (hZ_pos g).ne')).aestronglyMeasurable
      (ae_of_all _ fun g n_r hn_r ↦ ?_)
      hbound_int
      (ae_of_all _ fun g n_r _ ↦ ?_)).2
    · have hnr : |n_r| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hn_r
        exact hn_r.le
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_def_of_pos (hZ_pos g),
        abs_of_pos (Real.exp_pos _), mul_comm (Real.log (Z g)) n_r]
      change |L g| * Real.exp (n_r * L g) ≤ bound g
      have h1 : |L g| ≤ Real.exp |L g| := by linarith [Real.add_one_le_exp |L g|]
      have h2 : n_r * L g ≤ |L g| := by
        calc n_r * L g ≤ |n_r * L g| := le_abs_self _
          _ = |n_r| * |L g| := abs_mul n_r (L g)
          _ ≤ 1 * |L g| := mul_le_mul_of_nonneg_right hnr (abs_nonneg _)
          _ = |L g| := one_mul _
      have h3 : |L g| ≤ A + C * ∑ p : Fin m × Fin n, |g p| :=
        abs_log_bilinearPartition_le hl β g x y
      calc |L g| * Real.exp (n_r * L g)
          ≤ Real.exp |L g| * Real.exp |L g| :=
            mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * |L g|) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * (A + C * ∑ p : Fin m × Fin n, |g p|)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = bound g := by
            dsimp [bound]
            rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
            congr 1
            ring
    · simpa only [id_eq, mul_one, L] using (hasDerivAt_id n_r).const_rpow (hZ_pos g)
  have h0_eq : (fun g : Fin m × Fin n → ℝ ↦ (Z g) ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext g; simp
  have h0_val : ∫ g : Fin m × Fin n → ℝ, (Z g) ^ (0 : ℝ) ∂gaussMat m n = 1 := by
    rw [h0_eq]; simp
  have hL_eq : (fun g : Fin m × Fin n → ℝ ↦ L g * (Z g) ^ (0 : ℝ)) = L := by
    ext g; simp
  rw [hL_eq] at hF_deriv
  have hlog := hF_deriv.log (by rw [h0_val]; exact one_ne_zero)
  rw [h0_val, div_one] at hlog
  exact hlog

/-- Rigorous replica log-moment limit: for `0 < l`,
$\lim_{n_r \to 0} n_r^{-1} \log \mathbb{E}_G[Z_{\mathrm{sq}}(\beta, G)^{n_r}] =
\mathbb{E}_G[\log Z_{\mathrm{sq}}(\beta, G)]$. -/
theorem tendsto_replica_log_moment {m n l : ℕ} (hl : 0 < l) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    Tendsto
      (fun n_r : ℝ ↦
        n_r⁻¹ * Real.log (∫ g : Fin m × Fin n → ℝ,
          (bilinearPartition β (toMatrix g) x y) ^ n_r ∂gaussMat m n))
      (𝓝[≠] 0)
      (𝓝 (∫ g : Fin m × Fin n → ℝ,
        Real.log (bilinearPartition β (toMatrix g) x y) ∂gaussMat m n)) := by
  have hd := hasDerivAt_log_integral_bilinearPartition_rpow_zero hl β x y
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simpa [smul_eq_mul] using hd

/-- Replica overlap Gram matrix $P = X^T X \in \mathbb{R}^{n_r \times n_r}$ with entries
$P_{a, b} = \langle \mathbf{x}^{(I_1(a))}, \mathbf{x}^{(I_1(b))} \rangle$ for an $n_r$-replica
index tuple `I₁ : Fin n_r → Fin l`. -/
def replicaOverlapP {n l n_r : ℕ} (x : Fin l → Fin n → ℝ) (I₁ : Fin n_r → Fin l) :
    Matrix (Fin n_r) (Fin n_r) ℝ :=
  Matrix.of fun a b ↦ vecDot (x (I₁ a)) (x (I₁ b))

/-- Definitional expansion of `replicaOverlapP`. -/
theorem replicaOverlapP_def {n l n_r : ℕ} (x : Fin l → Fin n → ℝ) (I₁ : Fin n_r → Fin l) :
    replicaOverlapP x I₁ = Matrix.of fun a b ↦ vecDot (x (I₁ a)) (x (I₁ b)) := rfl

/-- Entrywise evaluation of `replicaOverlapP`. -/
@[simp, grind =]
theorem replicaOverlapP_apply {n l n_r : ℕ} (x : Fin l → Fin n → ℝ) (I₁ : Fin n_r → Fin l)
    (a b : Fin n_r) :
    replicaOverlapP x I₁ a b = vecDot (x (I₁ a)) (x (I₁ b)) := rfl

/-- Replica overlap Gram matrix $Q = Y^T Y \in \mathbb{R}^{n_r \times n_r}$ with entries
$Q_{a, b} = \langle \mathbf{y}^{(I_2(a))}, \mathbf{y}^{(I_2(b))} \rangle$ for an $n_r$-replica
index tuple `I₂ : Fin n_r → Fin l`. -/
def replicaOverlapQ {m l n_r : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : Fin n_r → Fin l) :
    Matrix (Fin n_r) (Fin n_r) ℝ :=
  Matrix.of fun a b ↦ vecDot (y (I₂ a)) (y (I₂ b))

/-- Definitional expansion of `replicaOverlapQ`. -/
theorem replicaOverlapQ_def {m l n_r : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : Fin n_r → Fin l) :
    replicaOverlapQ y I₂ = Matrix.of fun a b ↦ vecDot (y (I₂ a)) (y (I₂ b)) := rfl

/-- Entrywise evaluation of `replicaOverlapQ`. -/
@[simp, grind =]
theorem replicaOverlapQ_apply {m l n_r : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : Fin n_r → Fin l)
    (a b : Fin n_r) :
    replicaOverlapQ y I₂ a b = vecDot (y (I₂ a)) (y (I₂ b)) := rfl

/-- The replica overlap matrix `replicaOverlapP x I₁` is symmetric. -/
theorem replicaOverlapP_isSymm {n l n_r : ℕ} (x : Fin l → Fin n → ℝ) (I₁ : Fin n_r → Fin l) :
    (replicaOverlapP x I₁).IsSymm := by
  ext a b
  simp [replicaOverlapP, vecDot_comm]

/-- The replica overlap matrix `replicaOverlapQ y I₂` is symmetric. -/
theorem replicaOverlapQ_isSymm {m l n_r : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : Fin n_r → Fin l) :
    (replicaOverlapQ y I₂).IsSymm := by
  ext a b
  simp [replicaOverlapQ, vecDot_comm]

/-- For a unit-norm configuration family `x`, every diagonal entry of `replicaOverlapP x I₁` equals
`1`. -/
theorem replicaOverlapP_diag_of_unitNorm {n l n_r : ℕ} {x : Fin l → Fin n → ℝ}
    (hx : IsUnitNormFamily x) (I₁ : Fin n_r → Fin l) (a : Fin n_r) :
    replicaOverlapP x I₁ a a = 1 := by
  rw [replicaOverlapP_apply, vecDot_self_eq_vecNormSq]
  exact isUnitNormVec_iff_vecNormSq.mp (hx (I₁ a))

/-- For a unit-norm configuration family `y`, every diagonal entry of `replicaOverlapQ y I₂` equals
`1`. -/
theorem replicaOverlapQ_diag_of_unitNorm {m l n_r : ℕ} {y : Fin l → Fin m → ℝ}
    (hy : IsUnitNormFamily y) (I₂ : Fin n_r → Fin l) (a : Fin n_r) :
    replicaOverlapQ y I₂ a a = 1 := by
  rw [replicaOverlapQ_apply, vecDot_self_eq_vecNormSq]
  exact isUnitNormVec_iff_vecNormSq.mp (hy (I₂ a))

/-- Trace-Frobenius decoupling identity for the squared replica coupling tensor:
$\sum_{i, j} (\sum_{a=1}^{n_r} y^{(I_2(a))}_i x^{(I_1(a))}_j)^2 = \mathrm{tr}(Q P)$. -/
theorem sum_sq_replica_coupling_eq_trace {m n l n_r : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) (I₁ I₂ : Fin n_r → Fin l) :
    (∑ p : Fin m × Fin n, (∑ a : Fin n_r, y (I₂ a) p.1 * x (I₁ a) p.2) ^ 2) =
      Matrix.trace (replicaOverlapQ y I₂ * replicaOverlapP x I₁) := by
  simp_rw [sq, Fintype.sum_mul_sum]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [replicaOverlapQ_apply, replicaOverlapP_apply, vecDot, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_bilinearHamiltonian_toMatrix_eq {m n l n_r : ℕ} (g : Fin m × Fin n → ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) (I₁ I₂ : Fin n_r → Fin l) :
    (∑ a : Fin n_r, bilinearHamiltonian (toMatrix g) (x (I₁ a)) (y (I₂ a))) =
      ∑ p : Fin m × Fin n, (∑ a : Fin n_r, y (I₂ a) p.1 * x (I₁ a) p.2) * g p := by
  rw [Fintype.sum_prod_type]
  simp only [bilinearHamiltonian, toMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Single-configuration-tuple Gaussian moment generating function identity:
$\mathbb{E}_G[\exp(\beta \sum_{a=1}^{n_r} \mathbf{y}^{(I_2(a))T} G \mathbf{x}^{(I_1(a))})] =
\exp(\frac{\beta^2}{2} \mathrm{tr}(Q P))$. -/
theorem integral_exp_sum_bilinearHamiltonian_eq {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) (I₁ I₂ : Fin n_r → Fin l) :
    (∫ g : Fin m × Fin n → ℝ,
        Real.exp (β * ∑ a : Fin n_r, bilinearHamiltonian (toMatrix g) (x (I₁ a)) (y (I₂ a)))
        ∂gaussMat m n) =
      Real.exp ((β ^ 2 / 2) * Matrix.trace (replicaOverlapQ y I₂ * replicaOverlapP x I₁)) := by
  let c : Fin m × Fin n → ℝ := fun p ↦ β * ∑ a : Fin n_r, y (I₂ a) p.1 * x (I₁ a) p.2
  have hrew : (fun g : Fin m × Fin n → ℝ ↦
      Real.exp (β * ∑ a : Fin n_r, bilinearHamiltonian (toMatrix g) (x (I₁ a)) (y (I₂ a)))) =
      fun g ↦ ∏ p : Fin m × Fin n, Real.exp (c p * g p) := by
    ext g
    rw [sum_bilinearHamiltonian_toMatrix_eq, Finset.mul_sum, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [c]; ring
  rw [hrew, gaussMat_def,
    integral_fintype_prod_eq_prod (f := fun p z ↦ Real.exp (c p * z))]
  simp_rw [TauCeti.Probability.gaussian_exp_integral, ← Real.exp_sum]
  congr 1
  have hsq : (∑ p : Fin m × Fin n, c p ^ 2 / 2) =
      (β ^ 2 / 2) * ∑ p : Fin m × Fin n, (∑ a : Fin n_r, y (I₂ a) p.1 * x (I₁ a) p.2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [c]; ring
  rw [hsq, sum_sq_replica_coupling_eq_trace]

private lemma integrable_exp_sum_bilinearHamiltonian {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) (I₁ I₂ : Fin n_r → Fin l) :
    Integrable
      (fun g : Fin m × Fin n → ℝ ↦
        Real.exp (β * ∑ a : Fin n_r, bilinearHamiltonian (toMatrix g) (x (I₁ a)) (y (I₂ a))))
      (gaussMat m n) := by
  let c : Fin m × Fin n → ℝ := fun p ↦ β * ∑ a : Fin n_r, y (I₂ a) p.1 * x (I₁ a) p.2
  have hrew : (fun g : Fin m × Fin n → ℝ ↦
      Real.exp (β * ∑ a : Fin n_r, bilinearHamiltonian (toMatrix g) (x (I₁ a)) (y (I₂ a)))) =
      fun g ↦ ∏ p : Fin m × Fin n, Real.exp (c p * g p) := by
    ext g
    rw [sum_bilinearHamiltonian_toMatrix_eq, Finset.mul_sum, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [c]; ring
  rw [hrew, gaussMat_def]
  exact Integrable.fintype_prod (μ := fun _ : Fin m × Fin n ↦ gaussianReal 0 1)
    fun p ↦ integrable_exp_mul_gaussianReal (c p)

/-- Expansion of the $n_r$-th power of `bilinearPartition` over $n_r$-replica configuration tuples
`I₁, I₂ : Fin n_r → Fin l`. -/
theorem bilinearPartition_pow_eq_sum {m n l n_r : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    (bilinearPartition β G x y) ^ n_r =
      ∑ I₁ : Fin n_r → Fin l, ∑ I₂ : Fin n_r → Fin l,
        Real.exp (β * ∑ a : Fin n_r, bilinearHamiltonian G (x (I₁ a)) (y (I₂ a))) := by
  let e : (Fin n_r → Fin l) × (Fin n_r → Fin l) ≃ (Fin n_r → Fin l × Fin l) :=
    { toFun := fun p a ↦ (p.1 a, p.2 a)
      invFun := fun I ↦ (fun a ↦ (I a).1, fun a ↦ (I a).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [bilinearPartition_eq_sum_prod, Fintype.sum_pow, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I₁ _ ↦ Finset.sum_congr rfl fun I₂ _ ↦ ?_
  rw [← Real.exp_sum, Finset.mul_sum]
  rfl

/-- Full replicated partition function Gaussian expectation identity:
$\mathbb{E}_G[Z_{\mathrm{sq}}(\beta, G)^{n_r}] =
\sum_{I_1, I_2} \exp(\frac{\beta^2}{2} \mathrm{tr}(Q(I_2) P(I_1)))$. -/
theorem integral_bilinearPartition_pow_eq {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ) :
    (∫ g : Fin m × Fin n → ℝ, (bilinearPartition β (toMatrix g) x y) ^ n_r ∂gaussMat m n) =
      ∑ I₁ : Fin n_r → Fin l, ∑ I₂ : Fin n_r → Fin l,
        Real.exp ((β ^ 2 / 2) * Matrix.trace (replicaOverlapQ y I₂ * replicaOverlapP x I₁)) := by
  simp_rw [bilinearPartition_pow_eq_sum]
  rw [integral_finsetSum _ fun I₁ _ ↦
    integrable_finsetSum _ fun I₂ _ ↦ integrable_exp_sum_bilinearHamiltonian β x y I₁ I₂]
  refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
  rw [integral_finsetSum _ fun I₂ _ ↦ integrable_exp_sum_bilinearHamiltonian β x y I₁ I₂]
  refine Finset.sum_congr rfl fun I₂ _ ↦ integral_exp_sum_bilinearHamiltonian_eq β x y I₁ I₂

/-- Full replica saddle-point action functional $s_{\mathrm{sq}}(\beta, \Lambda, \Gamma, P, Q)$
incorporating the Fourier-Lagrange multipliers $\Lambda, \Gamma \in \mathbb{R}^{n_r \times n_r}$
enforcing $P = X^T X$ and $Q = Y^T Y$. -/
noncomputable def saddleActionFull {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (Λ Γ P Q : Matrix (Fin n_r) (Fin n_r) ℝ) : ℝ :=
  (β ^ 2 / (2 * (n : ℝ))) * Matrix.trace (Q * P) +
    Matrix.trace (Λ * P) / (n : ℝ) +
    Matrix.trace (Γ * Q) / (n : ℝ) +
    (n : ℝ)⁻¹ * Real.log (∑ I₁ : Fin n_r → Fin l,
      Real.exp (-Matrix.trace (Λ * replicaOverlapP x I₁))) +
    (n : ℝ)⁻¹ * Real.log (∑ I₂ : Fin n_r → Fin l,
      Real.exp (-Matrix.trace (Γ * replicaOverlapQ y I₂)))

/-- Definitional expansion of `saddleActionFull`. -/
theorem saddleActionFull_def {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (Λ Γ P Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    saddleActionFull β x y Λ Γ P Q =
      (β ^ 2 / (2 * (n : ℝ))) * Matrix.trace (Q * P) +
        Matrix.trace (Λ * P) / (n : ℝ) +
        Matrix.trace (Γ * Q) / (n : ℝ) +
        (n : ℝ)⁻¹ * Real.log (∑ I₁ : Fin n_r → Fin l,
          Real.exp (-Matrix.trace (Λ * replicaOverlapP x I₁))) +
        (n : ℝ)⁻¹ * Real.log (∑ I₂ : Fin n_r → Fin l,
          Real.exp (-Matrix.trace (Γ * replicaOverlapQ y I₂))) := rfl

/-- Stationary Lagrange multiplier matrix $\Lambda_{\mathrm{saddle}}(\beta, Q) =
-\frac{\beta^2}{2} Q$. -/
noncomputable def saddleLambda {n_r : ℕ} (β : ℝ) (Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    Matrix (Fin n_r) (Fin n_r) ℝ :=
  -(β ^ 2 / 2) • Q

/-- Definitional expansion of `saddleLambda`. -/
theorem saddleLambda_def {n_r : ℕ} (β : ℝ) (Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    saddleLambda β Q = -(β ^ 2 / 2) • Q := rfl

/-- Stationary Lagrange multiplier matrix $\Gamma_{\mathrm{saddle}}(\beta, P) =
-\frac{\beta^2}{2} P$. -/
noncomputable def saddleGamma {n_r : ℕ} (β : ℝ) (P : Matrix (Fin n_r) (Fin n_r) ℝ) :
    Matrix (Fin n_r) (Fin n_r) ℝ :=
  -(β ^ 2 / 2) • P

/-- Definitional expansion of `saddleGamma`. -/
theorem saddleGamma_def {n_r : ℕ} (β : ℝ) (P : Matrix (Fin n_r) (Fin n_r) ℝ) :
    saddleGamma β P = -(β ^ 2 / 2) • P := rfl

/-- Reduced replica saddle-point action $s_{\mathrm{sq}}(\beta, P, Q)$ obtained after substituting
the stationary multipliers $\Lambda_{\mathrm{saddle}} = -\frac{\beta^2}{2} Q$ and
$\Gamma_{\mathrm{saddle}} = -\frac{\beta^2}{2} P$. -/
noncomputable def saddleAction {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (P Q : Matrix (Fin n_r) (Fin n_r) ℝ) : ℝ :=
  -(β ^ 2 / (2 * (n : ℝ))) * Matrix.trace (Q * P) +
    (n : ℝ)⁻¹ * Real.log (∑ I₁ : Fin n_r → Fin l,
      Real.exp ((β ^ 2 / 2) * Matrix.trace (Q * replicaOverlapP x I₁))) +
    (n : ℝ)⁻¹ * Real.log (∑ I₂ : Fin n_r → Fin l,
      Real.exp ((β ^ 2 / 2) * Matrix.trace (P * replicaOverlapQ y I₂)))

/-- Definitional expansion of `saddleAction`. -/
theorem saddleAction_def {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (P Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    saddleAction β x y P Q =
      -(β ^ 2 / (2 * (n : ℝ))) * Matrix.trace (Q * P) +
        (n : ℝ)⁻¹ * Real.log (∑ I₁ : Fin n_r → Fin l,
          Real.exp ((β ^ 2 / 2) * Matrix.trace (Q * replicaOverlapP x I₁))) +
        (n : ℝ)⁻¹ * Real.log (∑ I₂ : Fin n_r → Fin l,
          Real.exp ((β ^ 2 / 2) * Matrix.trace (P * replicaOverlapQ y I₂))) := rfl

/-- Replaces the `(i, j)` entry of a matrix `M : Matrix (Fin n_r) (Fin n_r) ℝ` with `t`. -/
def updateMatrixEntry {n_r : ℕ} (M : Matrix (Fin n_r) (Fin n_r) ℝ) (i j : Fin n_r) (t : ℝ) :
    Matrix (Fin n_r) (Fin n_r) ℝ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then t else M a b

/-- Entrywise evaluation of `updateMatrixEntry`. -/
@[simp, grind =]
theorem updateMatrixEntry_apply {n_r : ℕ} (M : Matrix (Fin n_r) (Fin n_r) ℝ) (i j a b : Fin n_r)
    (t : ℝ) :
    updateMatrixEntry M i j t a b = if a = i ∧ b = j then t else M a b := rfl

private lemma trace_mul_updateMatrixEntry {n_r : ℕ} (A M : Matrix (Fin n_r) (Fin n_r) ℝ)
    (b a : Fin n_r) (t : ℝ) :
    Matrix.trace (A * updateMatrixEntry M b a t) =
      Matrix.trace (A * M) + A a b * (t - M b a) := by
  let c : ℝ := A a b * (t - M b a)
  change Matrix.trace (A * updateMatrixEntry M b a t) = Matrix.trace (A * M) + c
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, updateMatrixEntry_apply]
  have hpoint : ∀ i j : Fin n_r,
      A i j * (if j = b ∧ i = a then t else M j i) =
        A i j * M j i + if j = b then (if i = a then c else 0) else 0 := by
    intro i j
    by_cases hi : i = a <;> by_cases hj : j = b
    · subst hi hj; simp [c]; ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma trace_updateMatrixEntry_mul {n_r : ℕ} (M A : Matrix (Fin n_r) (Fin n_r) ℝ)
    (b a : Fin n_r) (t : ℝ) :
    Matrix.trace (updateMatrixEntry M b a t * A) =
      Matrix.trace (M * A) + A a b * (t - M b a) := by
  rw [Matrix.trace_mul_comm, trace_mul_updateMatrixEntry, Matrix.trace_mul_comm]

/-- Partial derivative of `saddleActionFull` with respect to the `(b, a)` entry of `P`:
$\frac{\partial s_{\mathrm{sq}}}{\partial P_{b, a}} = \frac{\beta^2}{2n} Q_{a, b} +
\frac{\Lambda_{a, b}}{n}$. -/
theorem hasDerivAt_saddleActionFull_P_entry {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (Λ Γ P Q : Matrix (Fin n_r) (Fin n_r) ℝ) (a b : Fin n_r) :
    HasDerivAt
      (fun t : ℝ ↦ saddleActionFull β x y Λ Γ (updateMatrixEntry P b a t) Q)
      ((β ^ 2 / (2 * (n : ℝ))) * Q a b + Λ a b / (n : ℝ)) (P b a) := by
  have hrew : (fun t : ℝ ↦ saddleActionFull β x y Λ Γ (updateMatrixEntry P b a t) Q) =
      fun t : ℝ ↦ saddleActionFull β x y Λ Γ P Q +
        ((β ^ 2 / (2 * (n : ℝ))) * Q a b + Λ a b / (n : ℝ)) * (t - P b a) := by
    ext t
    simp only [saddleActionFull, trace_mul_updateMatrixEntry]
    ring
  rw [hrew]
  have hd := (((hasDerivAt_id (P b a)).sub_const (P b a)).const_mul
    ((β ^ 2 / (2 * (n : ℝ))) * Q a b + Λ a b / (n : ℝ))).const_add
    (saddleActionFull β x y Λ Γ P Q)
  simpa using hd

/-- Partial derivative of `saddleActionFull` with respect to the `(b, a)` entry of `Q`:
$\frac{\partial s_{\mathrm{sq}}}{\partial Q_{b, a}} = \frac{\beta^2}{2n} P_{a, b} +
\frac{\Gamma_{a, b}}{n}$. -/
theorem hasDerivAt_saddleActionFull_Q_entry {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (Λ Γ P Q : Matrix (Fin n_r) (Fin n_r) ℝ) (a b : Fin n_r) :
    HasDerivAt
      (fun t : ℝ ↦ saddleActionFull β x y Λ Γ P (updateMatrixEntry Q b a t))
      ((β ^ 2 / (2 * (n : ℝ))) * P a b + Γ a b / (n : ℝ)) (Q b a) := by
  have hrew : (fun t : ℝ ↦ saddleActionFull β x y Λ Γ P (updateMatrixEntry Q b a t)) =
      fun t : ℝ ↦ saddleActionFull β x y Λ Γ P Q +
        ((β ^ 2 / (2 * (n : ℝ))) * P a b + Γ a b / (n : ℝ)) * (t - Q b a) := by
    ext t
    simp only [saddleActionFull, trace_updateMatrixEntry_mul, trace_mul_updateMatrixEntry]
    ring
  rw [hrew]
  have hd := (((hasDerivAt_id (Q b a)).sub_const (Q b a)).const_mul
    ((β ^ 2 / (2 * (n : ℝ))) * P a b + Γ a b / (n : ℝ))).const_add
    (saddleActionFull β x y Λ Γ P Q)
  simpa using hd

/-- For `0 < n`, all partial derivatives of `saddleActionFull` with respect to the entries of `P`
and `Q` vanish if and only if $\Lambda = \Lambda_{\mathrm{saddle}}(\beta, Q)$ and
$\Gamma = \Gamma_{\mathrm{saddle}}(\beta, P)$. -/
theorem deriv_saddleActionFull_eq_zero_iff {m n l n_r : ℕ} (hn : 0 < n) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (Λ Γ P Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    ((∀ a b : Fin n_r,
        deriv (fun t : ℝ ↦ saddleActionFull β x y Λ Γ (updateMatrixEntry P b a t) Q) (P b a) = 0) ∧
      (∀ a b : Fin n_r,
        deriv (fun t : ℝ ↦ saddleActionFull β x y Λ Γ P (updateMatrixEntry Q b a t)) (Q b a) = 0)) ↔
      (Λ = saddleLambda β Q ∧ Γ = saddleGamma β P) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [(hasDerivAt_saddleActionFull_P_entry β x y Λ Γ P Q _ _).deriv,
    (hasDerivAt_saddleActionFull_Q_entry β x y Λ Γ P Q _ _).deriv]
  constructor
  · rintro ⟨hP, hQ⟩
    constructor
    · ext a b
      have hab := hP a b
      simp only [saddleLambda, Matrix.smul_apply, smul_eq_mul]
      have hmul : ((β ^ 2 / (2 * (n : ℝ))) * Q a b + Λ a b / (n : ℝ)) * (n : ℝ) = 0 := by
        rw [hab, zero_mul]
      have hring : ((β ^ 2 / (2 * (n : ℝ))) * Q a b + Λ a b / (n : ℝ)) * (n : ℝ) =
          (β ^ 2 / 2) * Q a b + Λ a b := by
        field_simp [hn_ne]
      linarith
    · ext a b
      have hab := hQ a b
      simp only [saddleGamma, Matrix.smul_apply, smul_eq_mul]
      have hmul : ((β ^ 2 / (2 * (n : ℝ))) * P a b + Γ a b / (n : ℝ)) * (n : ℝ) = 0 := by
        rw [hab, zero_mul]
      have hring : ((β ^ 2 / (2 * (n : ℝ))) * P a b + Γ a b / (n : ℝ)) * (n : ℝ) =
          (β ^ 2 / 2) * P a b + Γ a b := by
        field_simp [hn_ne]
      linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> intro a b <;>
      simp only [saddleLambda, saddleGamma, Matrix.smul_apply, smul_eq_mul] <;>
      ring

/-- Evaluating `saddleActionFull` at the stationary multipliers `saddleLambda β Q` and
`saddleGamma β P` yields the reduced saddle-point action `saddleAction β x y P Q`. -/
theorem saddleActionFull_at_saddle_eq_saddleAction {m n l n_r : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ)
    (P Q : Matrix (Fin n_r) (Fin n_r) ℝ) :
    saddleActionFull β x y (saddleLambda β Q) (saddleGamma β P) P Q =
      saddleAction β x y P Q := by
  simp only [saddleActionFull, saddleAction, saddleLambda, saddleGamma,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, neg_mul, neg_neg,
    Matrix.trace_mul_comm P Q]
  ring

/-! ### 4. Concrete Specializations (SK, Square-Root Hopfield, Asymmetric Little, Perceptrons) -/

/-- Normalized hypercube spin configuration vector
$\mathbf{x}(\sigma)_i = \frac{1}{\sqrt{N}} s(\sigma_i) \in \{-\frac{1}{\sqrt{N}},
\frac{1}{\sqrt{N}}\}^N$ associated with a Boolean spin configuration `σ : Fin N → Bool`. -/
noncomputable def skConfigVec {N : ℕ} (σ : Fin N → Bool) : Fin N → ℝ :=
  fun i ↦ (√(N : ℝ))⁻¹ * isingSpin (σ i)

/-- Definitional expansion of `skConfigVec`. -/
theorem skConfigVec_def {N : ℕ} (σ : Fin N → Bool) :
    skConfigVec σ = fun i ↦ (√(N : ℝ))⁻¹ * isingSpin (σ i) := rfl

/-- Coordinate evaluation of `skConfigVec`. -/
@[simp, grind =]
theorem skConfigVec_apply {N : ℕ} (σ : Fin N → Bool) (i : Fin N) :
    skConfigVec σ i = (√(N : ℝ))⁻¹ * isingSpin (σ i) := rfl

/-- For `0 < N`, every normalized hypercube configuration `skConfigVec σ` has unit Euclidean
norm. -/
theorem isUnitNormVec_skConfigVec {N : ℕ} (hN : 0 < N) (σ : Fin N → Bool) :
    IsUnitNormVec (skConfigVec σ) := by
  rw [isUnitNormVec_iff_vecNormSq, vecNormSq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, skConfigVec σ i ^ 2 = (N : ℝ)⁻¹ := fun i ↦ by
    rw [skConfigVec_apply, mul_pow, isingSpin_sq, mul_one, inv_pow, Real.sq_sqrt hN_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hN_pos.ne']

/-- Canonical enumeration `Fin (2 ^ N) → Fin N → ℝ` of all $2^N$ normalized hypercube
configurations in $\{-\frac{1}{\sqrt{N}}, \frac{1}{\sqrt{N}}\}^N$. -/
noncomputable def skConfigFamily (N : ℕ) : Fin (2 ^ N) → Fin N → ℝ :=
  fun k ↦ skConfigVec ((Fintype.equivFinOfCardEq (by simp)).symm k)

/-- Definitional expansion of `skConfigFamily`. -/
theorem skConfigFamily_def (N : ℕ) :
    skConfigFamily N = fun k ↦ skConfigVec ((Fintype.equivFinOfCardEq (by simp)).symm k) := rfl

/-- Evaluation of `skConfigFamily` at index `k`. -/
@[simp]
theorem skConfigFamily_apply (N : ℕ) (k : Fin (2 ^ N)) :
    skConfigFamily N k = skConfigVec ((Fintype.equivFinOfCardEq (by simp)).symm k) := rfl

/-- For `0 < N`, the full binary configuration family `skConfigFamily N` is a unit-norm family. -/
theorem isUnitNormFamily_skConfigFamily {N : ℕ} (hN : 0 < N) :
    IsUnitNormFamily (skConfigFamily N) := fun _ ↦
  isUnitNormVec_skConfigVec hN _

/-- Predicate stating that `v : Fin N → ℝ` takes values in the normalized hypercube
$\{-\frac{1}{\sqrt{N}}, \frac{1}{\sqrt{N}}\}^N$. -/
def IsNormalizedHypercubeVec {N : ℕ} (v : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, v i = -(√(N : ℝ))⁻¹ ∨ v i = (√(N : ℝ))⁻¹

/-- Definitional expansion of `IsNormalizedHypercubeVec`. -/
theorem isNormalizedHypercubeVec_def {N : ℕ} (v : Fin N → ℝ) :
    IsNormalizedHypercubeVec v =
      (∀ i : Fin N, v i = -(√(N : ℝ))⁻¹ ∨ v i = (√(N : ℝ))⁻¹) := rfl

/-- Every `skConfigVec σ` lies in the normalized hypercube
$\{-\frac{1}{\sqrt{N}}, \frac{1}{\sqrt{N}}\}^N$. -/
theorem isNormalizedHypercubeVec_skConfigVec {N : ℕ} (σ : Fin N → Bool) :
    IsNormalizedHypercubeVec (skConfigVec σ) := fun i ↦ by
  rw [skConfigVec_apply]
  cases σ i <;> simp

/-- For `0 < N`, every vector in the normalized hypercube
$\{-\frac{1}{\sqrt{N}}, \frac{1}{\sqrt{N}}\}^N$ has unit Euclidean norm. -/
theorem isUnitNormVec_of_isNormalizedHypercubeVec {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ}
    (hv : IsNormalizedHypercubeVec v) :
    IsUnitNormVec v := by
  rw [isUnitNormVec_iff_vecNormSq, vecNormSq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, v i ^ 2 = (N : ℝ)⁻¹ := fun i ↦ by
    rcases hv i with h | h <;> rw [h] <;> simp [Real.sq_sqrt hN_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hN_pos.ne']

/-- Predicate stating that every vector in a family `x : Fin l → Fin N → ℝ` belongs to the
normalized hypercube $\{-\frac{1}{\sqrt{N}}, \frac{1}{\sqrt{N}}\}^N$. -/
def IsNormalizedHypercubeFamily {l N : ℕ} (x : Fin l → Fin N → ℝ) : Prop :=
  ∀ k : Fin l, IsNormalizedHypercubeVec (x k)

/-- Definitional expansion of `IsNormalizedHypercubeFamily`. -/
theorem isNormalizedHypercubeFamily_def {l N : ℕ} (x : Fin l → Fin N → ℝ) :
    IsNormalizedHypercubeFamily x = (∀ k : Fin l, IsNormalizedHypercubeVec (x k)) := rfl

/-- The canonical binary configuration family `skConfigFamily N` is a normalized hypercube
family. -/
theorem isNormalizedHypercubeFamily_skConfigFamily (N : ℕ) :
    IsNormalizedHypercubeFamily (skConfigFamily N) := fun _ ↦
  isNormalizedHypercubeVec_skConfigVec _

/-- For `0 < N`, every normalized hypercube family is a unit-norm family. -/
theorem IsNormalizedHypercubeFamily.isUnitNormFamily {l N : ℕ} (hN : 0 < N)
    {x : Fin l → Fin N → ℝ} (hx : IsNormalizedHypercubeFamily x) :
    IsUnitNormFamily x := fun k ↦
  isUnitNormVec_of_isNormalizedHypercubeVec hN (hx k)

/-- Predicate stating that `v : Fin m → ℝ` belongs to the positive-orthant unit sphere
$\mathbb{S}_+^{m-1} = \{v \in \mathbb{R}^m \mid \|v\|_2 = 1 \wedge \forall i,\, v_i \ge 0\}$. -/
def IsPositiveUnitSphereVec {m : ℕ} (v : Fin m → ℝ) : Prop :=
  IsUnitNormVec v ∧ ∀ i : Fin m, 0 ≤ v i

/-- Definitional expansion of `IsPositiveUnitSphereVec`. -/
theorem isPositiveUnitSphereVec_def {m : ℕ} (v : Fin m → ℝ) :
    IsPositiveUnitSphereVec v = (IsUnitNormVec v ∧ ∀ i : Fin m, 0 ≤ v i) := rfl

/-- For `0 < m`, the uniform positive vector `fun _ ↦ (√(m : ℝ))⁻¹` belongs to the
positive-orthant unit sphere $\mathbb{S}_+^{m-1}$. -/
theorem isPositiveUnitSphereVec_const_inv_sqrt {m : ℕ} (hm : 0 < m) :
    IsPositiveUnitSphereVec (fun _ : Fin m ↦ (√(m : ℝ))⁻¹) := by
  refine ⟨isUnitNormVec_of_isNormalizedHypercubeVec hm fun _ ↦ Or.inr rfl, fun _ ↦ by positivity⟩

/-- For `0 < m`, the positive-orthant unit sphere $\mathbb{S}_+^{m-1}$ is inhabited. -/
theorem exists_isPositiveUnitSphereVec {m : ℕ} (hm : 0 < m) :
    ∃ v : Fin m → ℝ, IsPositiveUnitSphereVec v :=
  ⟨fun _ ↦ (√(m : ℝ))⁻¹, isPositiveUnitSphereVec_const_inv_sqrt hm⟩

/-- Predicate stating that every vector in `y : Fin l → Fin m → ℝ` lies in the positive-orthant
unit sphere $\mathbb{S}_+^{m-1}$. -/
def IsPositiveUnitSphereFamily {l m : ℕ} (y : Fin l → Fin m → ℝ) : Prop :=
  ∀ k : Fin l, IsPositiveUnitSphereVec (y k)

/-- Definitional expansion of `IsPositiveUnitSphereFamily`. -/
theorem isPositiveUnitSphereFamily_def {l m : ℕ} (y : Fin l → Fin m → ℝ) :
    IsPositiveUnitSphereFamily y = (∀ k : Fin l, IsPositiveUnitSphereVec (y k)) := rfl

/-- Every positive-orthant unit-sphere family is a unit-norm family. -/
theorem IsPositiveUnitSphereFamily.isUnitNormFamily {l m : ℕ} {y : Fin l → Fin m → ℝ}
    (hy : IsPositiveUnitSphereFamily y) :
    IsUnitNormFamily y := fun k ↦ (hy k).1

/-- Specialization predicate for the Sherrington–Kirkpatrick (SK) model: $m = n$ and both
configuration families equal the full normalized hypercube `skConfigFamily n`. -/
def IsSKModelSpecialization {n : ℕ} (x y : Fin (2 ^ n) → Fin n → ℝ) : Prop :=
  x = skConfigFamily n ∧ y = skConfigFamily n

/-- Definitional expansion of `IsSKModelSpecialization`. -/
theorem isSKModelSpecialization_def {n : ℕ} (x y : Fin (2 ^ n) → Fin n → ℝ) :
    IsSKModelSpecialization x y = (x = skConfigFamily n ∧ y = skConfigFamily n) := rfl

/-- The canonical pair `(skConfigFamily n, skConfigFamily n)` satisfies
`IsSKModelSpecialization`. -/
theorem isSKModelSpecialization_skConfigFamily (n : ℕ) :
    IsSKModelSpecialization (skConfigFamily n) (skConfigFamily n) := ⟨rfl, rfl⟩

/-- Specialization predicate for the square-root Hopfield model: `x` ranges over normalized
hypercube configurations in $\{-\frac{1}{\sqrt{n}}, \frac{1}{\sqrt{n}}\}^n$ and `y` lies on the
unit sphere $\mathbb{S}^{m-1}$. -/
def IsSqrtHopfieldSpecialization {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) : Prop :=
  IsNormalizedHypercubeFamily x ∧ IsUnitNormFamily y

/-- Definitional expansion of `IsSqrtHopfieldSpecialization`. -/
theorem isSqrtHopfieldSpecialization_def {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) :
    IsSqrtHopfieldSpecialization x y =
      (IsNormalizedHypercubeFamily x ∧ IsUnitNormFamily y) := rfl

/-- Specialization predicate for the asymmetric Little model: `x` lies in the normalized
hypercube $\{-\frac{1}{\sqrt{n}}, \frac{1}{\sqrt{n}}\}^n$ and `y` lies in the normalized
hypercube $\{-\frac{1}{\sqrt{m}}, \frac{1}{\sqrt{m}}\}^m$. -/
def IsAsymmetricLittleSpecialization {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) : Prop :=
  IsNormalizedHypercubeFamily x ∧ IsNormalizedHypercubeFamily y

/-- Definitional expansion of `IsAsymmetricLittleSpecialization`. -/
theorem isAsymmetricLittleSpecialization_def {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) :
    IsAsymmetricLittleSpecialization x y =
      (IsNormalizedHypercubeFamily x ∧ IsNormalizedHypercubeFamily y) := rfl

/-- For `0 < m`, every asymmetric Little model specialization is a square-root Hopfield model
specialization. -/
theorem IsAsymmetricLittleSpecialization.isSqrtHopfieldSpecialization {m n l : ℕ} (hm : 0 < m)
    {x : Fin l → Fin n → ℝ} {y : Fin l → Fin m → ℝ}
    (h : IsAsymmetricLittleSpecialization x y) :
    IsSqrtHopfieldSpecialization x y :=
  ⟨h.1, h.2.isUnitNormFamily hm⟩

/-- For `0 < n`, the Sherrington–Kirkpatrick model specialization is an asymmetric Little model
specialization with $m = n$. -/
theorem IsSKModelSpecialization.isAsymmetricLittleSpecialization {n : ℕ}
    {x y : Fin (2 ^ n) → Fin n → ℝ} (h : IsSKModelSpecialization x y) :
    IsAsymmetricLittleSpecialization x y := by
  rcases h with ⟨rfl, rfl⟩
  exact ⟨isNormalizedHypercubeFamily_skConfigFamily n,
    isNormalizedHypercubeFamily_skConfigFamily n⟩

/-- Specialization predicate for the positive binary perceptron: `x` lies in the normalized
hypercube $\{-\frac{1}{\sqrt{n}}, \frac{1}{\sqrt{n}}\}^n$ and `y` lies in the positive-orthant
unit sphere $\mathbb{S}_+^{m-1}$. -/
def IsPositiveBinaryPerceptronSpecialization {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) : Prop :=
  IsNormalizedHypercubeFamily x ∧ IsPositiveUnitSphereFamily y

/-- Definitional expansion of `IsPositiveBinaryPerceptronSpecialization`. -/
theorem isPositiveBinaryPerceptronSpecialization_def {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) :
    IsPositiveBinaryPerceptronSpecialization x y =
      (IsNormalizedHypercubeFamily x ∧ IsPositiveUnitSphereFamily y) := rfl

/-- Specialization predicate for the positive spherical perceptron: `x` lies on the unit sphere
$\mathbb{S}^{n-1}$ and `y` lies in the positive-orthant unit sphere $\mathbb{S}_+^{m-1}$. -/
def IsPositiveSphericalPerceptronSpecialization {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) : Prop :=
  IsUnitNormFamily x ∧ IsPositiveUnitSphereFamily y

/-- Definitional expansion of `IsPositiveSphericalPerceptronSpecialization`. -/
theorem isPositiveSphericalPerceptronSpecialization_def {m n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin m → ℝ) :
    IsPositiveSphericalPerceptronSpecialization x y =
      (IsUnitNormFamily x ∧ IsPositiveUnitSphereFamily y) := rfl

/-- For `0 < n`, every positive binary perceptron specialization is both a positive spherical
perceptron specialization and a square-root Hopfield specialization. -/
theorem IsPositiveBinaryPerceptronSpecialization.isPositiveSphericalPerceptronSpecialization
    {m n l : ℕ} (hn : 0 < n) {x : Fin l → Fin n → ℝ} {y : Fin l → Fin m → ℝ}
    (h : IsPositiveBinaryPerceptronSpecialization x y) :
    IsPositiveSphericalPerceptronSpecialization x y :=
  ⟨h.1.isUnitNormFamily hn, h.2⟩

/-- Every positive binary perceptron specialization is a square-root Hopfield specialization. -/
theorem IsPositiveBinaryPerceptronSpecialization.isSqrtHopfieldSpecialization
    {m n l : ℕ} {x : Fin l → Fin n → ℝ} {y : Fin l → Fin m → ℝ}
    (h : IsPositiveBinaryPerceptronSpecialization x y) :
    IsSqrtHopfieldSpecialization x y :=
  ⟨h.1, h.2.isUnitNormFamily⟩

/-- Constructive inhabitation of `IsPositiveBinaryPerceptronSpecialization` (and hence of the
square-root Hopfield and positive spherical perceptron specializations) for all `0 < m` and
`l, n : ℕ`. -/
theorem exists_isPositiveBinaryPerceptronSpecialization {m n l : ℕ} (hm : 0 < m) :
    ∃ (x : Fin l → Fin n → ℝ) (y : Fin l → Fin m → ℝ),
      IsPositiveBinaryPerceptronSpecialization x y :=
  ⟨fun _ ↦ skConfigVec (fun _ ↦ true),
    fun _ _ ↦ (√(m : ℝ))⁻¹,
    fun _ ↦ isNormalizedHypercubeVec_skConfigVec _,
    fun _ ↦ isPositiveUnitSphereVec_const_inv_sqrt hm⟩

/-- Counterexample on a genuine positive binary perceptron specialization (`m = n = 1`,
`l = 2`, `n_r = 1`, `β = 1`) showing that if the fourth term of `\label{eq:defssaddlesqrt}`
(eq. 11) uses the printed multiplier $\Gamma$ instead of $\Lambda$, substituting the stationary
multipliers $\Lambda_{\mathrm{saddle}} = -(\beta^2 / 2) Q$ and
$\Gamma_{\mathrm{saddle}} = -(\beta^2 / 2) P$ does not recover `saddleAction`
(`\label{eq:defssaddle1sqrt}`, eq. 14). -/
theorem saddleActionFull_printedGamma_ne_saddleAction :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (y : Fin 2 → Fin 1 → ℝ)
      (P Q : Matrix (Fin 1) (Fin 1) ℝ),
      IsPositiveBinaryPerceptronSpecialization x y ∧
      let β : ℝ := 1
      let Λ := saddleLambda β Q
      let Γ := saddleGamma β P
      (β ^ 2 / (2 * (1 : ℝ))) * Matrix.trace (Q * P) +
        Matrix.trace (Λ * P) / (1 : ℝ) +
        Matrix.trace (Γ * Q) / (1 : ℝ) +
        (1 : ℝ)⁻¹ * Real.log (∑ I₁ : Fin 1 → Fin 2,
          Real.exp (-Matrix.trace (Γ * replicaOverlapP x I₁))) +
        (1 : ℝ)⁻¹ * Real.log (∑ I₂ : Fin 1 → Fin 2,
          Real.exp (-Matrix.trace (Γ * replicaOverlapQ y I₂))) ≠
      saddleAction β x y P Q := by
  refine ⟨skConfigFamily 1, fun _ _ ↦ (√((1 : ℕ) : ℝ))⁻¹, 0, 1,
    ⟨isNormalizedHypercubeFamily_skConfigFamily 1,
      fun _ ↦ isPositiveUnitSphereVec_const_inv_sqrt Nat.one_pos⟩, ?_⟩
  have hx : ∀ I₁ : Fin 1 → Fin 2, replicaOverlapP (skConfigFamily 1) I₁ 0 0 = 1 := fun I₁ ↦
    replicaOverlapP_diag_of_unitNorm (isUnitNormFamily_skConfigFamily Nat.one_pos) I₁ 0
  simp only [saddleAction, saddleLambda, saddleGamma, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, smul_zero, Matrix.trace_fin_one, Matrix.zero_apply, neg_zero, Real.exp_zero]
  simp_rw [hx]
  have hcard : (Finset.univ : Finset (Fin 1 → Fin 2)).card = 2 := by decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  intro h
  norm_num [Real.exp_zero] at h
  have hlog : Real.log (2 * Real.exp (1 / 2)) = Real.log 2 + 1 / 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith [h, hlog]

end Papers.arxiv_2311_18106
