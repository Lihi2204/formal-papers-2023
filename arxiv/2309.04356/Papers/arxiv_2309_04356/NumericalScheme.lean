module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piotr Bartman, Anna Ochal, and Mircea Sofonea, "Duality Arguments in the Analysis of a
Viscoelastic Contact Problem", arXiv:2309.04356 (v1, 2023-09-08),
https://arxiv.org/abs/2309.04356v1. Original paper copyright (c) 2023 Piotr Bartman, Anna Ochal,
and Mircea Sofonea, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_04356.VariationalFormulations

import PaperLib.Analysis.Variational.HistoryDependent.VariationalInequality

/-!
# Fully Discrete Approximation, Nonsmooth Optimization Equivalence, and 2D Viscoelastic Benchmark

Spatial finite-element discretization, uniform time stepping, right-rectangle discrete Volterra
relaxation, the fully discrete displacement variational inequality $\mathcal{P}_1^{Vh}$, its
equivalence with the sequential nonsmooth convex subdifferential optimization problem
$\mathcal{P}_1^{Oh}$, isotropic Lamé and plane-strain elasticity tensors, constant scalar
relaxation tensors, and a concrete two-dimensional viscoelastic contact benchmark.

## Main declarations

- `Papers.arxiv_2309_04356.lameElasticityTensor`, `toMatrix_apply_lameElasticityTensor_ae`,
  `isUniformlyEllipticTensor_lameElasticityTensor`, `isotropicElasticityTensor`,
  `toMatrix_apply_isotropicElasticityTensor_two_ae`,
  `isUniformlyEllipticTensor_isotropicElasticityTensor`,
  `not_isUniformlyEllipticTensor_isotropicElasticityTensor_zero`, `constantScalarRelaxationTensor`,
  `applyFourthOrderTensor_constantScalarRelaxationTensor`,
  `toMatrix_apply_constantScalarRelaxationTensor_ae`.
- `Papers.arxiv_2309_04356.IsPiecewiseAffineFEMSubspace`, `discreteTimeStep`,
  `discreteTimeNode`, `discreteTimeLag`, `discreteStressRelaxationSum`, `discreteRelaxationOp`,
  `discreteRelaxationHistory`, `discreteRelaxationPrevOp`, `discreteRelaxationOp_eq_history_add`,
  `inner_discreteRelaxationOp_constantScalar`.
- `Papers.arxiv_2309_04356.IsDiscreteDisplacementSolution`,
  `existsUnique_isDiscreteDisplacementSolution_of_stepCoercive`,
  `existsUnique_isDiscreteDisplacementSolution_constantScalar`,
  `existsUnique_isDiscreteDisplacementSolution_of_smallStep`, `discreteDisplacementSolution`.
- `Papers.arxiv_2309_04356.discreteStepCostFunctional`, `convexOn_discreteStepCostFunctional`,
  `IsDiscreteOptimizationSolution`, `isDiscreteOptimizationSolution_iff_forall_le`,
  `isDiscreteOptimizationSolution_iff_isDiscreteDisplacementSolution`,
  `existsUnique_isDiscreteOptimizationSolution`.
- `Papers.arxiv_2309_04356.unitDiskDomain`, `unitDiskClampedArc`, `unitDiskTractionArc`,
  `unitDiskContactArc`, `benchmarkElasticityTensor`, `benchmarkViscoelasticRelaxationTensor`,
  `benchmarkElasticRelaxationTensor`, `benchmarkYieldLimit`, `benchmarkBodyForce`,
  `benchmarkTractionForce`, `benchmarkForceTrajectory`,
  `existsUnique_benchmark_continuous_and_discrete_solutions`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2309.04356v1`), Section 6:
- `\eqref{Vh}` (lines 971–980): `IsPiecewiseAffineFEMSubspace`, `isPiecewiseAffineFEMSubspace_bot`.
- Lines 981–997, `\eqref{P1_disc}`: `discreteTimeStep`, `discreteTimeNode`, `discreteTimeLag`,
  `IsDiscreteDisplacementSolution`, `existsUnique_isDiscreteDisplacementSolution_of_stepCoercive`,
  `existsUnique_isDiscreteDisplacementSolution_constantScalar`,
  `existsUnique_isDiscreteDisplacementSolution_of_smallStep`, `discreteDisplacementSolution`.
- `\eqref{elastic_tensor}`, `\eqref{relaxation_tensor}` (lines 1020–1034): `lameElasticityTensor`,
  `toMatrix_apply_lameElasticityTensor_ae`, `isUniformlyEllipticTensor_lameElasticityTensor`,
  `isotropicElasticityTensor`, `toMatrix_apply_isotropicElasticityTensor_two_ae`,
  `isUniformlyEllipticTensor_isotropicElasticityTensor`, `constantScalarRelaxationTensor`,
  `toMatrix_apply_constantScalarRelaxationTensor_ae`.
- `\eqref{eq:integral}`, `\eqref{eq:Sh}` (lines 1040–1052): `discreteStressRelaxationSum`,
  `discreteRelaxationOp`, `discreteRelaxationHistory`, `discreteRelaxationPrevOp`,
  `inner_discreteRelaxationOp_eq`, `discreteRelaxationOp_eq_history_add`,
  `discreteRelaxationHistory_constantScalar_eq_prev`, `inner_discreteRelaxationOp_constantScalar`.
- `\eqref{L}`, Problem $\mathcal{P}_1^{Oh}$, and equivalence with $\mathcal{P}_1^{Vh}$
  (lines 1053–1074): `discreteStepCostFunctional`, `convexOn_discreteStepCostFunctional`,
  `IsDiscreteOptimizationSolution`, `isDiscreteOptimizationSolution_iff_forall_le`,
  `isDiscreteOptimizationSolution_iff_clarkeGradSubdiff`,
  `isDiscreteOptimizationSolution_iff_isDiscreteDisplacementSolution`,
  `existsUnique_isDiscreteOptimizationSolution`.
- Two-dimensional benchmark (lines 999–1035, 1116–1119): `unitDiskDomain`, `unitDiskClampedArc`,
  `unitDiskTractionArc`, `unitDiskContactArc`, `benchmarkElasticityTensor`,
  `benchmarkViscoelasticRelaxationTensor`, `benchmarkElasticRelaxationTensor`,
  `benchmarkYieldLimit`, `benchmarkTractionForce`, `benchmarkForceTrajectory`,
  `existsUnique_benchmark_continuous_and_discrete_solutions`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.VariationalAnalysis (stationaryVISol stationaryVISol_eq stationaryVISol_mem)
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2309_04356

private lemma continuous_inner_of_continuous {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : X → V} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ ⟪f x, g x⟫_ℝ := by
  have heq : (fun x ↦ ⟪f x, g x⟫_ℝ) =
      fun x ↦ (1 / 2 : ℝ) * (‖f x + g x‖ ^ 2 - ‖f x‖ ^ 2 - ‖g x‖ ^ 2) := by
    ext x; linarith [norm_add_sq_real (f x) (g x)]
  rw [heq]
  exact continuous_const.mul
    ((((hf.add hg).norm.pow 2).sub (hf.norm.pow 2)).sub (hg.norm.pow 2))

/-! ### Section 1: Lamé, Plane-Strain Isotropic Elasticity, and Constant Scalar Relaxation -/
section IsotropicAndScalarTensors
private lemma sum_kronecker_pair {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (∑ k : Fin d, ∑ l : Fin d,
      ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) * M k l) =
      M i j + M j i := by
  have h1 : (∑ k : Fin d, ∑ l : Fin d, (if i = k ∧ j = l then (1 : ℝ) else 0) * M k l) =
      M i j := by
    have hin (k : Fin d) : (∑ l : Fin d, (if i = k ∧ j = l then (1 : ℝ) else 0) * M k l) =
        if i = k then M k j else 0 := by
      by_cases hik : i = k
      · subst hik; simp [Finset.sum_ite_eq]
      · simp [hik]
    simp_rw [hin]; simp [Finset.sum_ite_eq]
  have h2 : (∑ k : Fin d, ∑ l : Fin d, (if i = l ∧ j = k then (1 : ℝ) else 0) * M k l) =
      M j i := by
    rw [Finset.sum_comm]
    have hin (l : Fin d) : (∑ k : Fin d, (if i = l ∧ j = k then (1 : ℝ) else 0) * M k l) =
        if i = l then M j l else 0 := by
      by_cases hil : i = l
      · subst hil; simp [Finset.sum_ite_eq]
      · simp [hil]
    simp_rw [hin]; simp [Finset.sum_ite_eq]
  simp_rw [add_mul, Finset.sum_add_distrib, h1, h2]
private lemma sum_kronecker_diag {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (∑ k : Fin d, ∑ l : Fin d, (if k = l then (1 : ℝ) else 0) * M k l) = ∑ k : Fin d, M k k :=
  Finset.sum_congr rfl fun k _ ↦ by simp [Finset.sum_ite_eq]
/-- Scalar $(i, j, k, l)$ component $\lambda \delta_{ij}\delta_{kl} +
\mu_{\mathrm{shear}}(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$ of an isotropic Hooke–Lamé
fourth-order tensor. -/
def lameEntry {d : ℕ} (lam μ_shear : ℝ) (i j k l : Fin d) : ℝ :=
  lam * (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
    μ_shear * ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0))
@[simp, grind =] theorem lameEntry_apply {d : ℕ} (lam μ_shear : ℝ) (i j k l : Fin d) :
    lameEntry lam μ_shear i j k l =
      lam * (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
        μ_shear * ((if i = k ∧ j = l then (1 : ℝ) else 0) +
          (if i = l ∧ j = k then (1 : ℝ) else 0)) := by rfl
theorem lameEntry_symm_left {d : ℕ} (lam μ_shear : ℝ) (i j k l : Fin d) :
    lameEntry lam μ_shear i j k l = lameEntry lam μ_shear j i k l := by
  simp only [lameEntry_apply]
  have hij : (if i = j then (1 : ℝ) else 0) = if j = i then (1 : ℝ) else 0 :=
    ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h1 : (if i = k ∧ j = l then (1 : ℝ) else 0) = if j = l ∧ i = k then (1 : ℝ) else 0 :=
    ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : (if i = l ∧ j = k then (1 : ℝ) else 0) = if j = k ∧ i = l then (1 : ℝ) else 0 :=
    ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hij, h1, h2, add_comm (if j = l ∧ i = k then (1 : ℝ) else 0)]
theorem lameEntry_symm_pair {d : ℕ} (lam μ_shear : ℝ) (i j k l : Fin d) :
    lameEntry lam μ_shear i j k l = lameEntry lam μ_shear k l i j := by
  simp only [lameEntry_apply]
  have h1 : (if i = k ∧ j = l then (1 : ℝ) else 0) = if k = i ∧ l = j then (1 : ℝ) else 0 :=
    ite_congr (propext ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : (if i = l ∧ j = k then (1 : ℝ) else 0) = if k = j ∧ l = i then (1 : ℝ) else 0 :=
    ite_congr (propext ⟨fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, h2, mul_right_comm lam]
/-- Spatially constant isotropic Hooke–Lamé fourth-order elasticity tensor $\mathcal{A} \in
\mathbf{Q}_\infty$ with entries `lameEntry lam μ_shear i j k l`. -/
def lameElasticityTensor (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam μ_shear : ℝ) :
    FourthOrderTensorSpace d Ω :=
  mkFourthOrderTensor
    (fun i j k l ↦ (MeasureTheory.memLp_top_const (lameEntry lam μ_shear i j k l)).toLp _)
    (fun i j k l ↦ congrArg (fun r : ℝ ↦ (MeasureTheory.memLp_top_const r).toLp (fun _ ↦ r))
      (lameEntry_symm_left lam μ_shear i j k l))
    (fun i j k l ↦ congrArg (fun r : ℝ ↦ (MeasureTheory.memLp_top_const r).toLp (fun _ ↦ r))
      (lameEntry_symm_pair lam μ_shear i j k l))
theorem lameElasticityTensor_def (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam μ_shear : ℝ) : lameElasticityTensor d Ω lam μ_shear =
      mkFourthOrderTensor
        (fun i j k l ↦ (MeasureTheory.memLp_top_const (lameEntry lam μ_shear i j k l)).toLp _)
        (fun i j k l ↦ congrArg (fun r : ℝ ↦ (MeasureTheory.memLp_top_const r).toLp (fun _ ↦ r))
          (lameEntry_symm_left lam μ_shear i j k l))
        (fun i j k l ↦ congrArg (fun r : ℝ ↦ (MeasureTheory.memLp_top_const r).toLp (fun _ ↦ r))
          (lameEntry_symm_pair lam μ_shear i j k l)) := by rfl
/-- Almost everywhere formula on $\Omega$ for component $(i, j, k, l)$ of `lameElasticityTensor`. -/
theorem fourthOrderEntry_lameElasticityTensor_ae (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam μ_shear : ℝ) (i j k l : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      fourthOrderEntry (lameElasticityTensor d Ω lam μ_shear) i j k l x =
        lam * (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
          μ_shear * ((if i = k ∧ j = l then (1 : ℝ) else 0) +
            (if i = l ∧ j = k then (1 : ℝ) else 0)) := by
  rw [lameElasticityTensor_def, fourthOrderEntry_mkFourthOrderTensor, ← lameEntry_apply]
  exact (MeasureTheory.memLp_top_const _).coeFn_toLp
@[simp, grind =] theorem lameElasticityTensor_zero (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) : lameElasticityTensor d Ω 0 0 = 0 := by
  refine fourthOrderTensorSpace_ext fun i j k l ↦ Lp.ext ?_
  filter_upwards [fourthOrderEntry_lameElasticityTensor_ae d Ω 0 0 i j k l,
    fourthOrderEntry_zero i j k l ▸ Lp.coeFn_zero ℝ ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hx, hz, Pi.zero_apply]; ring
private lemma sum_lameEntry_toMatrix {d : ℕ} (lam μ_shear : ℝ) (τ : Matrix.SymmFrobenius (Fin d))
    (i j : Fin d) : (∑ k : Fin d, ∑ l : Fin d, lameEntry lam μ_shear i j k l * τ.toMatrix k l) =
      lam * (∑ k : Fin d, τ.toMatrix k k) * (if i = j then 1 else 0) +
        2 * μ_shear * τ.toMatrix i j := by
  have hsum : (∑ k : Fin d, ∑ l : Fin d, lameEntry lam μ_shear i j k l * τ.toMatrix k l) =
      lam * (if i = j then (1 : ℝ) else 0) *
        (∑ k : Fin d, ∑ l : Fin d, (if k = l then (1 : ℝ) else 0) * τ.toMatrix k l) +
      μ_shear * (∑ k : Fin d, ∑ l : Fin d,
        ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) *
          τ.toMatrix k l) := by
    simp_rw [lameEntry_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_kronecker_diag τ.toMatrix, sum_kronecker_pair τ.toMatrix i j,
    τ.toMatrix_apply_comm j i]
  ring
/-- Almost everywhere on $\Omega$, `lameElasticityTensor` acts on $\boldsymbol{\omega} \in Q$ by
$(\mathcal{A}\boldsymbol{\omega})_{ij} = \lambda (\mathrm{tr}\,\boldsymbol{\omega})\delta_{ij} +
2\mu_{\mathrm{shear}}\omega_{ij}$. -/
theorem toMatrix_apply_lameElasticityTensor_ae (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam μ_shear : ℝ) (ω : StressSpace Ω) (i j : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (applyFourthOrderTensor (lameElasticityTensor d Ω lam μ_shear) ω x).toMatrix i j =
        lam * (∑ k : Fin d, (ω x).toMatrix k k) * (if i = j then 1 else 0) +
          2 * μ_shear * (ω x).toMatrix i j := by
  filter_upwards [toMatrix_applyFourthOrderTensor_ae (lameElasticityTensor d Ω lam μ_shear) ω i j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr
      (fourthOrderEntry_lameElasticityTensor_ae d Ω lam μ_shear i j k)] with x happ hce
  rw [happ, ← sum_lameEntry_toMatrix lam μ_shear (ω x) i j]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [hce k l, lameEntry_apply]
/-- Uniform pointwise ellipticity of `lameElasticityTensor` with constant $2\mu_{\mathrm{shear}}$
whenever $\mu_{\mathrm{shear}} > 0$ and $\lambda \ge 0$. -/
theorem isUniformlyEllipticTensor_lameElasticityTensor {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {lam μ_shear : ℝ} (hμ : 0 < μ_shear)
    (hlam : 0 ≤ lam) :
    IsUniformlyEllipticTensor (2 * μ_shear) (lameElasticityTensor d Ω lam μ_shear) := by
  rw [isUniformlyEllipticTensor_iff]; refine ⟨by positivity, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
    ae_all_iff.mpr (fourthOrderEntry_lameElasticityTensor_ae d Ω lam μ_shear i j k)] with x hce τ
  have hin (i j : Fin d) : (∑ k : Fin d, ∑ l : Fin d,
        fourthOrderEntry (lameElasticityTensor d Ω lam μ_shear) i j k l x *
          τ.toMatrix k l * τ.toMatrix i j) =
      lam * (∑ k : Fin d, τ.toMatrix k k) * ((if i = j then (1 : ℝ) else 0) * τ.toMatrix i j) +
        2 * μ_shear * τ.toMatrix i j ^ 2 := by
    simp_rw [← Finset.sum_mul]
    have h1 : (∑ k : Fin d, ∑ l : Fin d,
        fourthOrderEntry (lameElasticityTensor d Ω lam μ_shear) i j k l x * τ.toMatrix k l) =
        ∑ k : Fin d, ∑ l : Fin d, lameEntry lam μ_shear i j k l * τ.toMatrix k l :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hce i j k l, lameEntry]
    rw [h1, sum_lameEntry_toMatrix]; ring
  have htot : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      fourthOrderEntry (lameElasticityTensor d Ω lam μ_shear) i j k l x *
        τ.toMatrix k l * τ.toMatrix i j) =
      lam * (∑ k : Fin d, τ.toMatrix k k) ^ 2 + 2 * μ_shear * ‖τ‖ ^ 2 := by
    simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_kronecker_diag τ.toMatrix, τ.norm_sq_eq_sum_sq]; ring
  rw [htot]; linarith [mul_nonneg hlam (sq_nonneg (∑ k : Fin d, τ.toMatrix k k))]
/-- Spatially constant isotropic linear elasticity tensor parameterized by Young's modulus $E$ and
Poisson's ratio $\kappa$. -/
def isotropicElasticityTensor (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (E κ : ℝ) :
    FourthOrderTensorSpace d Ω :=
  lameElasticityTensor d Ω (E * κ / ((1 + κ) * (1 - 2 * κ))) (E / (2 * (1 + κ)))
theorem isotropicElasticityTensor_def (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (E κ : ℝ) :
    isotropicElasticityTensor d Ω E κ =
      lameElasticityTensor d Ω (E * κ / ((1 + κ) * (1 - 2 * κ))) (E / (2 * (1 + κ))) := by rfl
@[simp, grind =] theorem isotropicElasticityTensor_zero_left (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (κ : ℝ) : isotropicElasticityTensor d Ω 0 κ = 0 := by
  rw [isotropicElasticityTensor_def, zero_mul, zero_div, zero_div, lameElasticityTensor_zero]
/-- Almost everywhere matrix-entry formula for `isotropicElasticityTensor` in dimension $d$. -/
theorem toMatrix_apply_isotropicElasticityTensor_ae (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (E κ : ℝ) (ω : StressSpace Ω) (i j : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (applyFourthOrderTensor (isotropicElasticityTensor d Ω E κ) ω x).toMatrix i j =
        (E * κ / ((1 + κ) * (1 - 2 * κ))) * (∑ k : Fin d, (ω x).toMatrix k k) *
          (if i = j then 1 else 0) + (E / (1 + κ)) * (ω x).toMatrix i j := by
  have htwo : 2 * (E / (2 * (1 + κ))) = E / (1 + κ) := by
    rw [← mul_div_assoc, mul_div_mul_left E (1 + κ) two_ne_zero]
  rw [isotropicElasticityTensor_def]
  filter_upwards [toMatrix_apply_lameElasticityTensor_ae d Ω
    (E * κ / ((1 + κ) * (1 - 2 * κ))) (E / (2 * (1 + κ))) ω i j] with x hx
  rw [hx, htwo]
/-- Two-dimensional plane-strain elasticity formula: a.e. on $\Omega \subseteq \mathbb{R}^2$,
$(\mathcal{A}\boldsymbol{\omega})_{ij} = \frac{E\kappa}{(1 + \kappa)(1 - 2\kappa)}
(\omega_{00} + \omega_{11})\delta_{ij} + \frac{E}{1 + \kappa}\omega_{ij}$. -/
theorem toMatrix_apply_isotropicElasticityTensor_two_ae
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (E κ : ℝ) (ω : StressSpace Ω) (i j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (applyFourthOrderTensor (isotropicElasticityTensor 2 Ω E κ) ω x).toMatrix i j =
        (E * κ / ((1 + κ) * (1 - 2 * κ))) * ((ω x).toMatrix 0 0 + (ω x).toMatrix 1 1) *
          (if i = j then 1 else 0) + (E / (1 + κ)) * (ω x).toMatrix i j := by
  filter_upwards [toMatrix_apply_isotropicElasticityTensor_ae 2 Ω E κ ω i j] with x hx
  rw [hx, Fin.sum_univ_two]
/-- Uniform pointwise ellipticity of `isotropicElasticityTensor` with constant
$\frac{E}{1 + \kappa}$ for $E > 0$ and $\kappa \in [0, 1/2)$. -/
theorem isUniformlyEllipticTensor_isotropicElasticityTensor {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {E κ : ℝ} (hE : 0 < E) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ < 1 / 2) :
    IsUniformlyEllipticTensor (E / (1 + κ)) (isotropicElasticityTensor d Ω E κ) := by
  have h1 : 0 < 1 + κ := by linarith
  have h2 : 0 < 1 - 2 * κ := by linarith
  have htwo : E / (1 + κ) = 2 * (E / (2 * (1 + κ))) := by
    rw [← mul_div_assoc, mul_div_mul_left E (1 + κ) two_ne_zero]
  rw [isotropicElasticityTensor_def, htwo]
  exact isUniformlyEllipticTensor_lameElasticityTensor (by positivity) (by positivity)
/-- Sharpness witness: when $E = 0$ on a nonempty open domain $\Omega \subseteq \mathbb{R}^d$
($d > 0$), `isotropicElasticityTensor d Ω 0 κ` is not uniformly elliptic. -/
theorem not_isUniformlyEllipticTensor_isotropicElasticityTensor_zero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (κ m : ℝ) : ¬ IsUniformlyEllipticTensor m (isotropicElasticityTensor d Ω 0 κ) := by
  rw [isotropicElasticityTensor_zero_left]; exact not_isUniformlyEllipticTensor_zero hd hne m
/-- Time-constant scalar fourth-order relaxation trajectory $\mathcal{B} \in C([0, T];
\mathbf{Q}_\infty)$ acting by $(\mathcal{B}(t)\boldsymbol{\omega})_{ij} = b\,\omega_{ij}$. -/
def constantScalarRelaxationTensor (T : ℝ) (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (b : ℝ) : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) :=
  ContinuousMap.const _ (scalarFourthOrderTensor (d := d) (Ω := Ω) b)
theorem constantScalarRelaxationTensor_def (T : ℝ) (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (b : ℝ) : constantScalarRelaxationTensor T d Ω b =
      ContinuousMap.const _ (scalarFourthOrderTensor (d := d) (Ω := Ω) b) := by rfl
@[simp, grind =] theorem constantScalarRelaxationTensor_apply (T : ℝ) (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (b : ℝ) (t : Icc (0 : ℝ) T) :
    constantScalarRelaxationTensor T d Ω b t = scalarFourthOrderTensor (d := d) (Ω := Ω) b := by
  rfl
/-- `constantScalarRelaxationTensor T d Ω b t` acts on `StressSpace Ω` as `b • ·`. -/
@[grind =] theorem applyFourthOrderTensor_constantScalarRelaxationTensor (T : ℝ) (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (b : ℝ) (t : Icc (0 : ℝ) T) (ω : StressSpace Ω) :
    applyFourthOrderTensor (constantScalarRelaxationTensor T d Ω b t) ω = b • ω := by
  rw [constantScalarRelaxationTensor_apply, applyFourthOrderTensor_scalarFourthOrderTensor]
/-- Almost everywhere matrix-entry formula $(\mathcal{B}(t)\boldsymbol{\omega})_{ij}(x) =
b\,\omega_{ij}(x)$ for `constantScalarRelaxationTensor`. -/
theorem toMatrix_apply_constantScalarRelaxationTensor_ae (T : ℝ) (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (b : ℝ) (t : Icc (0 : ℝ) T) (ω : StressSpace Ω)
    (i j : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (applyFourthOrderTensor (constantScalarRelaxationTensor T d Ω b t) ω x).toMatrix i j =
        b * (ω x).toMatrix i j := by
  rw [applyFourthOrderTensor_constantScalarRelaxationTensor]
  filter_upwards [Lp.coeFn_smul b ω] with x hx
  rw [hx, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
/-- `stressElasticityOp (scalarFourthOrderTensor b)` acts on `StressSpace Ω` by `b • ·`. -/
@[simp, grind =] theorem stressElasticityOp_scalarFourthOrderTensor {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (b : ℝ) (ω : StressSpace Ω) :
    stressElasticityOp (scalarFourthOrderTensor (d := d) (Ω := Ω) b) ω = b • ω := by
  rw [stressElasticityOp_def, applyFourthOrderTensor_scalarFourthOrderTensor]
/-- `displacementElasticityOp (scalarFourthOrderTensor b)` acts on `ClampedDisplacementSpace` by
`b • ·`. -/
@[simp, grind =] theorem displacementElasticityOp_scalarFourthOrderTensor {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
    {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
    (b : ℝ) (w : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    displacementElasticityOp (scalarFourthOrderTensor (d := d) (Ω := Ω) b) w = b • w := by
  rw [displacementElasticityOp_apply, stressElasticityOp_scalarFourthOrderTensor, map_smul,
    strainLeftInverseOp_strainOp]
end IsotropicAndScalarTensors

/-! ### Section 2: Finite Element Subspaces, Time Grid, and Right-Rectangle Discrete Relaxation -/

section SpatialAndTimeDiscretization
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
section FEMSubspaceDefs
variable (𝒯 : Set (Set (EuclideanSpace ℝ (Fin d))))
  (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
/-- Predicate characterizing a finite-dimensional continuous piecewise-affine ($\mathbb{P}_1$)
finite element subspace $V^h \subseteq V$ subordinate to an element cover $\mathcal{T}^h$ of
$\Omega$. -/
def IsPiecewiseAffineFEMSubspace : Prop :=
  Module.Finite ℝ Vh ∧ (⋃ T_elem ∈ 𝒯, T_elem) = (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    ∀ v ∈ Vh, ∃ w : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), EuclideanSpace ℝ (Fin d)),
      (∀ i : Fin d, ∀ᵐ x ∂volume, ∀ hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        displacementValueOp v i x = w ⟨x, subset_closure hx⟩ i) ∧
      ∀ T_elem ∈ 𝒯, ∃ A_elem : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          x ∈ T_elem → w ⟨x, hx⟩ = A_elem x
theorem isPiecewiseAffineFEMSubspace_def : IsPiecewiseAffineFEMSubspace 𝒯 Vh =
    (Module.Finite ℝ Vh ∧ (⋃ T_elem ∈ 𝒯, T_elem) = (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ v ∈ Vh, ∃ w : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), EuclideanSpace ℝ (Fin d)),
        (∀ i : Fin d, ∀ᵐ x ∂volume, ∀ hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          displacementValueOp v i x = w ⟨x, subset_closure hx⟩ i) ∧
        ∀ T_elem ∈ 𝒯, ∃ A_elem : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
            x ∈ T_elem → w ⟨x, hx⟩ = A_elem x) := by rfl
@[simp, grind =] theorem isPiecewiseAffineFEMSubspace_iff : IsPiecewiseAffineFEMSubspace 𝒯 Vh ↔
    Module.Finite ℝ Vh ∧ (⋃ T_elem ∈ 𝒯, T_elem) = (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ v ∈ Vh, ∃ w : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), EuclideanSpace ℝ (Fin d)),
        (∀ i : Fin d, ∀ᵐ x ∂volume, ∀ hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          displacementValueOp v i x = w ⟨x, subset_closure hx⟩ i) ∧
        ∀ T_elem ∈ 𝒯, ∃ A_elem : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
            x ∈ T_elem → w ⟨x, hx⟩ = A_elem x := by rfl
end FEMSubspaceDefs
/-- Every `IsPiecewiseAffineFEMSubspace` is finite-dimensional over $\mathbb{R}$. -/
theorem IsPiecewiseAffineFEMSubspace.finiteDimensional {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hVh : IsPiecewiseAffineFEMSubspace 𝒯 Vh) : FiniteDimensional ℝ Vh := hVh.1
/-- Every `IsPiecewiseAffineFEMSubspace` is norm-closed in `ClampedDisplacementSpace`. -/
theorem IsPiecewiseAffineFEMSubspace.isClosed {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hVh : IsPiecewiseAffineFEMSubspace 𝒯 Vh) :
    IsClosed (Vh : Set (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) := by
  have := hVh.finiteDimensional; exact Vh.isClosed_of_finiteDimensional
/-- Non-vacuity witness: $\bot \le V$ is a piecewise-affine finite element subspace over
$\{\Omega\}$. -/
theorem isPiecewiseAffineFEMSubspace_bot :
    IsPiecewiseAffineFEMSubspace {(Ω : Set (EuclideanSpace ℝ (Fin d)))}
      (⊥ : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) := by
  refine ⟨inferInstance, by simp, fun v hv ↦ ?_⟩
  rw [Submodule.mem_bot] at hv; subst hv
  refine ⟨0, fun i ↦ ?_, fun _ _ ↦ ⟨0, fun _ _ _ ↦ rfl⟩⟩
  have hz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      displacementValueOp
        (0 : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) i x = 0 := by
    rw [map_zero, PiLp.zero_apply]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  exact (ae_restrict_iff' Ω.isOpen.measurableSet).mp hz
end SpatialAndTimeDiscretization

section TimeGridAndDiscreteRelaxation
/-- Uniform discrete time step $k = T / N$. -/
def discreteTimeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)
theorem discreteTimeStep_def (T : ℝ) (N : ℕ) : discreteTimeStep T N = T / (N : ℝ) := by rfl
theorem discreteTimeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ discreteTimeStep T N := by
  rw [discreteTimeStep_def]; positivity
theorem discreteTimeStep_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    0 < discreteTimeStep T N := by rw [discreteTimeStep_def]; exact div_pos hT (Nat.cast_pos.mpr hN)
theorem discreteTimeStep_mul_natCast (T : ℝ) {N : ℕ} (hN : 0 < N) :
    discreteTimeStep T N * (N : ℝ) = T := by
  rw [discreteTimeStep_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
section TimeNodeAPI
variable {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
/-- Uniform time-grid node $t_n = k (i + 1) \in [0, T]$ indexed by $i \in \mathrm{Fin}\,N$. -/
def discreteTimeNode (i : Fin N) : Icc (0 : ℝ) T :=
  ⟨discreteTimeStep T N * ((i.val + 1 : ℕ) : ℝ),
    mul_nonneg (discreteTimeStep_nonneg hT N) (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt))
      (discreteTimeStep_nonneg hT N)).trans_eq (discreteTimeStep_mul_natCast T hN)⟩
theorem discreteTimeNode_def (i : Fin N) : discreteTimeNode hT hN i =
    ⟨discreteTimeStep T N * ((i.val + 1 : ℕ) : ℝ),
      mul_nonneg (discreteTimeStep_nonneg hT N) (Nat.cast_nonneg _),
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt))
        (discreteTimeStep_nonneg hT N)).trans_eq (discreteTimeStep_mul_natCast T hN)⟩ := by rfl
@[simp, grind =] theorem coe_discreteTimeNode (i : Fin N) :
    (discreteTimeNode hT hN i : ℝ) = discreteTimeStep T N * ((i.val + 1 : ℕ) : ℝ) := by rfl
@[simp, grind =] theorem discreteTimeNode_last :
    discreteTimeNode hT hN ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = ⟨T, right_mem_Icc.mpr hT⟩ := by
  ext; change discreteTimeStep T N * (((N - 1) + 1 : ℕ) : ℝ) = T
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hN), discreteTimeStep_mul_natCast T hN]
/-- Discrete time lag $t_i - t_j = k (i - j) \in [0, T]$ for $j \le i$ in $\mathrm{Fin}\,N$. -/
def discreteTimeLag {i j : Fin N} (_hj : j ≤ i) : Icc (0 : ℝ) T :=
  ⟨discreteTimeStep T N * ((i.val - j.val : ℕ) : ℝ),
    mul_nonneg (discreteTimeStep_nonneg hT N) (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.sub_le i.val j.val).trans i.isLt.le))
      (discreteTimeStep_nonneg hT N)).trans_eq (discreteTimeStep_mul_natCast T hN)⟩
theorem discreteTimeLag_def {i j : Fin N} (_hj : j ≤ i) : discreteTimeLag hT hN _hj =
    ⟨discreteTimeStep T N * ((i.val - j.val : ℕ) : ℝ),
      mul_nonneg (discreteTimeStep_nonneg hT N) (Nat.cast_nonneg _),
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.sub_le i.val j.val).trans i.isLt.le))
        (discreteTimeStep_nonneg hT N)).trans_eq (discreteTimeStep_mul_natCast T hN)⟩ := by rfl
@[simp, grind =] theorem coe_discreteTimeLag {i j : Fin N} (_hj : j ≤ i) :
    (discreteTimeLag hT hN _hj : ℝ) = discreteTimeStep T N * ((i.val - j.val : ℕ) : ℝ) := by rfl
/-- Exact node-difference identity $(t_i - t_j) = t_i - t_j$ in $\mathbb{R}$ for $j \le i$. -/
theorem coe_discreteTimeLag_eq_sub {i j : Fin N} (hj : j ≤ i) :
    (discreteTimeLag hT hN hj : ℝ) =
      (discreteTimeNode hT hN i : ℝ) - (discreteTimeNode hT hN j : ℝ) := by
  have hij : j.val ≤ i.val := hj
  rw [coe_discreteTimeLag, coe_discreteTimeNode, coe_discreteTimeNode, Nat.cast_sub hij]
  push_cast; ring
@[simp, grind =] theorem discreteTimeLag_self (i : Fin N) :
    discreteTimeLag hT hN (le_refl i) = ⟨0, left_mem_Icc.mpr hT⟩ := by ext; simp
end TimeNodeAPI

private lemma sum_attach_Iic_eq_add {α : Type*} [AddCommMonoid α] {N : ℕ} (i : Fin N)
    (g : (j : Fin N) → j ≤ i → α) :
    ((Finset.Iic i).attach.sum fun x ↦ g x.1 (Finset.mem_Iic.mp x.2)) =
      ((Finset.Iio i).attach.sum fun x ↦ g x.1 (Finset.mem_Iio.mp x.2).le) + g i (le_refl i) := by
  let G : Fin N → α := fun j ↦ if hj : j ≤ i then g j hj else 0
  have hIic : ((Finset.Iic i).attach.sum fun x ↦ g x.1 (Finset.mem_Iic.mp x.2)) =
      ∑ j ∈ Finset.Iic i, G j :=
    (Finset.sum_congr rfl fun x _ ↦ by simp [G, Finset.mem_Iic.mp x.2]).trans
      (Finset.sum_attach (Finset.Iic i) G)
  have hIio : ((Finset.Iio i).attach.sum fun x ↦ g x.1 (Finset.mem_Iio.mp x.2).le) =
      ∑ j ∈ Finset.Iio i, G j :=
    (Finset.sum_congr rfl fun x _ ↦ by simp [G, (Finset.mem_Iio.mp x.2).le]).trans
      (Finset.sum_attach (Finset.Iio i) G)
  have hgi : g i (le_refl i) = G i := by simp [G]
  have hins : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).symm, fun h ↦ h.elim le_of_eq le_of_lt⟩
  have hnot : i ∉ Finset.Iio i := by simp
  rw [hIic, hIio, hgi, hins, Finset.sum_insert hnot, add_comm]

section DiscreteRelaxationOperators
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
  (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin N)
  (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
/-- Right-rectangle discrete stress relaxation quadrature sum $k \sum_{j=0}^{i}
\mathcal{B}(t_i - t_j)\boldsymbol{\varepsilon}(\mathbf{u}^{hk}_j) \in Q$ at step $i$. -/
def discreteStressRelaxationSum : StressSpace Ω :=
  discreteTimeStep T N • (Finset.Iic i).attach.sum fun ⟨j, hj⟩ ↦
    applyFourthOrderTensor (ℬ (discreteTimeLag hT hN (Finset.mem_Iic.mp hj))) (strainOp (u_hk j))
/-- Right-rectangle discrete displacement relaxation operator $(\mathcal{S}\mathbf{u}^{hk})_i \in V$
induced by `strainLeftInverseOp` applied to `discreteStressRelaxationSum`. -/
def discreteRelaxationOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  strainLeftInverseOp (discreteStressRelaxationSum hT hN ℬ u_hk i)
/-- Strictly causal past-history component of `discreteRelaxationOp` summing over $j < i$. -/
def discreteRelaxationHistory : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  strainLeftInverseOp (discreteTimeStep T N • (Finset.Iio i).attach.sum fun ⟨j, hj⟩ ↦
    applyFourthOrderTensor (ℬ (discreteTimeLag hT hN (Finset.mem_Iio.mp hj).le))
      (strainOp (u_hk j)))
/-- Previous-step discrete relaxation $(\mathcal{S}\mathbf{u}^{hk})_{i-1} \in V$, equal to $0$ at
$i = 0$ and to `discreteRelaxationOp` at $i - 1$ for $i > 0$. -/
def discreteRelaxationPrevOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  if _hi : 0 < i.val then
    discreteRelaxationOp hT hN ℬ u_hk ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
  else 0
section DiscreteRelaxationAPI
theorem discreteStressRelaxationSum_def : discreteStressRelaxationSum hT hN ℬ u_hk i =
    discreteTimeStep T N • (Finset.Iic i).attach.sum fun ⟨j, hj⟩ ↦
      applyFourthOrderTensor (ℬ (discreteTimeLag hT hN (Finset.mem_Iic.mp hj)))
        (strainOp (u_hk j)) := by rfl
theorem discreteRelaxationOp_def : discreteRelaxationOp hT hN ℬ u_hk i =
    strainLeftInverseOp (discreteStressRelaxationSum hT hN ℬ u_hk i) := by rfl
theorem discreteRelaxationHistory_def : discreteRelaxationHistory hT hN ℬ u_hk i =
    strainLeftInverseOp (discreteTimeStep T N • (Finset.Iio i).attach.sum fun ⟨j, hj⟩ ↦
      applyFourthOrderTensor (ℬ (discreteTimeLag hT hN (Finset.mem_Iio.mp hj).le))
        (strainOp (u_hk j))) := by rfl
theorem discreteRelaxationPrevOp_def : discreteRelaxationPrevOp hT hN ℬ u_hk i =
    if _hi : 0 < i.val then
      discreteRelaxationOp hT hN ℬ u_hk ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
    else 0 := by rfl
/-- Inner-product representation $((\mathcal{S}\mathbf{u}^{hk})_i, \mathbf{v})_V =
(k \sum_{j \le i} \mathcal{B}(t_i - t_j)\boldsymbol{\varepsilon}(\mathbf{u}^{hk}_j),
\boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
theorem inner_discreteRelaxationOp_eq : ⟪discreteRelaxationOp hT hN ℬ u_hk i, v⟫_ℝ =
    ⟪discreteStressRelaxationSum hT hN ℬ u_hk i, strainOp v⟫_ℝ := by
  rw [discreteRelaxationOp_def, inner_strainLeftInverseOp_eq_inner_strainOp]
/-- Decomposition of `discreteRelaxationOp` into strictly causal past history ($j < i$) plus the
current-step instantaneous relaxation term $k\,\mathcal{B}(0)\mathbf{u}^{hk}_i$. -/
theorem discreteRelaxationOp_eq_history_add : discreteRelaxationOp hT hN ℬ u_hk i =
    discreteRelaxationHistory hT hN ℬ u_hk i +
      discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩) (u_hk i) := by
  rw [discreteRelaxationOp_def, discreteStressRelaxationSum_def,
    sum_attach_Iic_eq_add i (fun j hj ↦
      applyFourthOrderTensor (ℬ (discreteTimeLag hT hN hj)) (strainOp (u_hk j))),
    discreteTimeLag_self, smul_add, map_add, ← discreteRelaxationHistory_def, map_smul,
    displacementElasticityOp_apply, stressElasticityOp_def]
/-- Inner-product form of `discreteRelaxationOp_eq_history_add`. -/
theorem inner_discreteRelaxationOp_eq_history_add : ⟪discreteRelaxationOp hT hN ℬ u_hk i, v⟫_ℝ =
    ⟪discreteRelaxationHistory hT hN ℬ u_hk i, v⟫_ℝ +
      ⟪discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩) (u_hk i),
        v⟫_ℝ := by rw [discreteRelaxationOp_eq_history_add, inner_add_left]
/-- Strict causality: `discreteRelaxationHistory` at step $i$ depends only on `u_hk j` ($j < i$). -/
theorem discreteRelaxationHistory_congr
    {u₁ u₂ : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos}
    (h : ∀ j : Fin N, j < i → u₁ j = u₂ j) :
    discreteRelaxationHistory hT hN ℬ u₁ i = discreteRelaxationHistory hT hN ℬ u₂ i := by
  rw [discreteRelaxationHistory_def, discreteRelaxationHistory_def]; congr 2
  exact Finset.sum_congr rfl fun x _ ↦ by
    change applyFourthOrderTensor _ (strainOp (u₁ x.1)) =
      applyFourthOrderTensor _ (strainOp (u₂ x.1))
    rw [h x.1 (Finset.mem_Iio.mp x.2)]
/-- For $\mathcal{B}(t) = b\mathcal{I}$, `discreteRelaxationHistory` equals
`discreteRelaxationPrevOp`. -/
theorem discreteRelaxationHistory_constantScalar_eq_prev (b : ℝ) :
    discreteRelaxationHistory hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i =
      discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i := by
  rw [discreteRelaxationHistory_def, discreteRelaxationPrevOp_def]; split_ifs with hi
  · rw [discreteRelaxationOp_def, discreteStressRelaxationSum_def]
    let i' : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
    have hset : Finset.Iio i = Finset.Iic i' := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, i']; omega
    have hsum {s : Finset (Fin N)} (lag : (x : {j // j ∈ s}) → Icc (0 : ℝ) T) :
        (s.attach.sum fun x ↦ applyFourthOrderTensor
          (constantScalarRelaxationTensor T d Ω b (lag x)) (strainOp (u_hk x.1))) =
        ∑ j ∈ s, b • strainOp (u_hk j) :=
      (Finset.sum_congr rfl fun _ _ ↦
        applyFourthOrderTensor_constantScalarRelaxationTensor T d Ω b _ _).trans
        (Finset.sum_attach s fun j ↦ b • strainOp (u_hk j))
    rw [hsum _, hsum _, hset]
  · have hempty : (Finset.Iio i).attach = ∅ := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_attach, Finset.notMem_empty, Finset.mem_Iio, Fin.lt_def] at hj ⊢; omega
    rw [hempty, Finset.sum_empty, smul_zero, map_zero]
/-- Operator recursion $(\mathcal{S}\mathbf{u}^{hk})_i = (\mathcal{S}\mathbf{u}^{hk})_{i-1} +
(k b)\mathbf{u}^{hk}_i$ for `constantScalarRelaxationTensor`. -/
theorem discreteRelaxationOp_constantScalar (b : ℝ) :
    discreteRelaxationOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i =
      discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i +
        (discreteTimeStep T N * b) • u_hk i := by
  rw [discreteRelaxationOp_eq_history_add, discreteRelaxationHistory_constantScalar_eq_prev,
    constantScalarRelaxationTensor_apply, displacementElasticityOp_scalarFourthOrderTensor,
    smul_smul]
/-- Inner-product recursion $((\mathcal{S}\mathbf{u}^{hk})_i, \mathbf{v})_V =
((\mathcal{S}\mathbf{u}^{hk})_{i-1}, \mathbf{v})_V + (k b \mathbf{u}^{hk}_i, \mathbf{v})_V$ for
`constantScalarRelaxationTensor`. -/
theorem inner_discreteRelaxationOp_constantScalar (b : ℝ) :
    ⟪discreteRelaxationOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i, v⟫_ℝ =
      ⟪discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i, v⟫_ℝ +
        ⟪(discreteTimeStep T N * b) • u_hk i, v⟫_ℝ := by
  rw [discreteRelaxationOp_constantScalar, inner_add_left]
end DiscreteRelaxationAPI
end DiscreteRelaxationOperators
end TimeGridAndDiscreteRelaxation

/-! ### Section 3: Fully Discrete Variational Problem $\mathcal{P}_1^{Vh}$ and Unique Solvability -/

section DiscreteDisplacementProblem
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
section DiscreteDisplacementSolutionDefs
variable (𝒜 : FourthOrderTensorSpace d Ω) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
/-- **Problem $\mathcal{P}_1^{Vh}$ (fully discrete displacement variational inequality)**. -/
def IsDiscreteDisplacementSolution : Prop :=
  ∀ i : Fin N, u_hk i ∈ Vh ∧ ∀ v ∈ Vh, ⟪f (discreteTimeNode hT hN i), v - u_hk i⟫_ℝ ≤
    ⟪displacementElasticityOp 𝒜 (u_hk i), v - u_hk i⟫_ℝ +
      ⟪discreteRelaxationOp hT hN ℬ u_hk i, v - u_hk i⟫_ℝ +
      contactFunctional F v - contactFunctional F (u_hk i)
theorem isDiscreteDisplacementSolution_def : IsDiscreteDisplacementSolution hT hN 𝒜 ℬ F f Vh u_hk =
    (∀ i : Fin N, u_hk i ∈ Vh ∧ ∀ v ∈ Vh, ⟪f (discreteTimeNode hT hN i), v - u_hk i⟫_ℝ ≤
      ⟪displacementElasticityOp 𝒜 (u_hk i), v - u_hk i⟫_ℝ +
        ⟪discreteRelaxationOp hT hN ℬ u_hk i, v - u_hk i⟫_ℝ +
        contactFunctional F v - contactFunctional F (u_hk i)) := by rfl
@[simp, grind =] theorem isDiscreteDisplacementSolution_iff :
    IsDiscreteDisplacementSolution hT hN 𝒜 ℬ F f Vh u_hk ↔
      ∀ i : Fin N, u_hk i ∈ Vh ∧ ∀ v ∈ Vh, ⟪f (discreteTimeNode hT hN i), v - u_hk i⟫_ℝ ≤
        ⟪displacementElasticityOp 𝒜 (u_hk i), v - u_hk i⟫_ℝ +
          ⟪discreteRelaxationOp hT hN ℬ u_hk i, v - u_hk i⟫_ℝ +
          contactFunctional F v - contactFunctional F (u_hk i) := by rfl
end DiscreteDisplacementSolutionDefs

/-- **Unique Solvability of Problem $\mathcal{P}_1^{Vh}$ under Step Coercivity**. -/
theorem existsUnique_isDiscreteDisplacementSolution_of_stepCoercive
    (𝒜 : FourthOrderTensorSpace d Ω) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    {Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hVh_closed :
      IsClosed (Vh : Set (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)))
    {m_step : ℝ} (hm_step : 0 < m_step)
    (hcoercive : ∀ w : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      m_step * ‖w‖ ^ 2 ≤
        ⟪displacementElasticityOp 𝒜 w +
          discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩) w, w⟫_ℝ) :
    ∃! u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      IsDiscreteDisplacementSolution hT hN 𝒜 ℬ F f Vh u_hk := by
  let V := ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  let A_step : V →L[ℝ] V :=
    displacementElasticityOp 𝒜 +
      discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩)
  have hA_mono : ∀ u₁ u₂ : V, m_step * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A_step u₁ - A_step u₂, u₁ - u₂⟫_ℝ :=
    fun u₁ u₂ ↦ by rw [← map_sub]; exact hcoercive (u₁ - u₂)
  have hK_ne : (Vh : Set V).Nonempty := ⟨0, Vh.zero_mem⟩
  have hcvx : ConvexOn ℝ Set.univ (contactFunctional F : V → ℝ) := convexOn_contactFunctional hF
  have hlsc : LowerSemicontinuous (contactFunctional F : V → ℝ) :=
    lowerSemicontinuous_contactFunctional F
  let G : V → V := stationaryVISol hK_ne hVh_closed Vh.convex hm_step hA_mono
    A_step.lipschitzWith hcvx hlsc
  have hstep_iff (u_hk : Fin N → V) (i : Fin N) :
      (u_hk i ∈ Vh ∧ ∀ v ∈ Vh, ⟪f (discreteTimeNode hT hN i), v - u_hk i⟫_ℝ ≤
        ⟪displacementElasticityOp 𝒜 (u_hk i), v - u_hk i⟫_ℝ +
          ⟪discreteRelaxationOp hT hN ℬ u_hk i, v - u_hk i⟫_ℝ +
          contactFunctional F v - contactFunctional F (u_hk i)) ↔
        u_hk i = G (f (discreteTimeNode hT hN i) - discreteRelaxationHistory hT hN ℬ u_hk i) := by
    set rhs := f (discreteTimeNode hT hN i) - discreteRelaxationHistory hT hN ℬ u_hk i
    refine ⟨fun ⟨hmem, hvi⟩ ↦ (stationaryVISol_eq hK_ne hVh_closed Vh.convex
      hm_step hA_mono A_step.lipschitzWith hcvx hlsc hmem fun v hv ↦ ?_).symm, fun heq ↦ ?_⟩
    · have hv_i := hvi v hv; rw [inner_discreteRelaxationOp_eq_history_add] at hv_i
      change ⟪rhs, v - u_hk i⟫_ℝ ≤ ⟪displacementElasticityOp 𝒜 (u_hk i) +
        discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩) (u_hk i),
        v - u_hk i⟫_ℝ + contactFunctional F v - contactFunctional F (u_hk i)
      dsimp only [rhs]; rw [inner_sub_left, inner_add_left]; linarith
    · rw [heq]
      refine ⟨stationaryVISol_mem hK_ne hVh_closed Vh.convex hm_step hA_mono
        A_step.lipschitzWith hcvx hlsc rhs, fun v hv ↦ ?_⟩
      have hspec : ⟪rhs, v - G rhs⟫_ℝ ≤
          ⟪A_step (G rhs), v - G rhs⟫_ℝ + contactFunctional F v - contactFunctional F (G rhs) :=
        PaperLib.VariationalAnalysis.stationaryVISol_spec hK_ne hVh_closed Vh.convex hm_step hA_mono
          A_step.lipschitzWith hcvx hlsc rhs hv
      change ⟪rhs, v - G rhs⟫_ℝ ≤ ⟪displacementElasticityOp 𝒜 (G rhs) +
        discreteTimeStep T N • displacementElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩) (G rhs),
        v - G rhs⟫_ℝ + contactFunctional F v - contactFunctional F (G rhs) at hspec
      dsimp only [rhs] at hspec; rw [inner_sub_left, inner_add_left] at hspec
      rw [← heq, inner_discreteRelaxationOp_eq_history_add, heq]; dsimp only [rhs]; linarith
  have hex_prefix : ∀ k ≤ N, ∃ u : Fin N → V, ∀ i : Fin N, i.val < k →
      u i = G (f (discreteTimeNode hT hN i) - discreteRelaxationHistory hT hN ℬ u i) := by
    intro k hk; induction k with
    | zero => exact ⟨0, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨u_prev, hu_prev⟩ := ih (Nat.le_of_succ_le hk); let i_k : Fin N := ⟨k, hk⟩
      let u_next : Fin N → V := Function.update u_prev i_k
        (G (f (discreteTimeNode hT hN i_k) - discreteRelaxationHistory hT hN ℬ u_prev i_k))
      refine ⟨u_next, fun i hi ↦ ?_⟩
      have hhist : discreteRelaxationHistory hT hN ℬ u_next i =
          discreteRelaxationHistory hT hN ℬ u_prev i :=
        discreteRelaxationHistory_congr hT hN ℬ i fun j hj ↦ Function.update_of_ne (by
          intro heq; have hj' : j.val < i.val := hj
          rw [heq] at hj'; change k < i.val at hj'; omega) _ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ i_k := by intro h; subst h; exact Nat.lt_irrefl k hlt
        dsimp only [u_next]; rw [Function.update_of_ne hne, hhist, hu_prev i hlt]
      · subst i_k; have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hi_eq; dsimp only [u_next]; rw [Function.update_self, hhist]
  obtain ⟨u_sol, hu_sol⟩ := hex_prefix N le_rfl
  refine ⟨u_sol, (isDiscreteDisplacementSolution_iff hT hN 𝒜 ℬ F f Vh u_sol).mpr fun i ↦
    (hstep_iff u_sol i).mpr (hu_sol i i.isLt), fun u' hu' ↦ ?_⟩
  have hu'_eq (i : Fin N) :=
    (hstep_iff u' i).mp ((isDiscreteDisplacementSolution_iff hT hN 𝒜 ℬ F f Vh u').mp hu' i)
  have huniq : ∀ (n : ℕ) (i : Fin N), i.val = n → u' i = u_sol i := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hn; rw [hu'_eq i, hu_sol i i.isLt,
        discreteRelaxationHistory_congr hT hN ℬ i fun j hj ↦ ih j.val (hn ▸ hj) j rfl]
  exact funext fun i ↦ huniq i.val i rfl
section DiscreteSolvabilityResults
variable {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
  {b : ℝ} (hb : 0 ≤ b)
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include h𝒜 hb hF in
/-- **Unique Solvability for Nonnegative Constant Scalar Relaxation (closed subspace)**. -/
theorem existsUnique_isDiscreteDisplacementSolution_constantScalar_of_isClosed
    {Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hVh_closed :
      IsClosed (Vh : Set (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))) :
    ∃! u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      IsDiscreteDisplacementSolution hT hN 𝒜 (constantScalarRelaxationTensor T d Ω b) F f Vh
        u_hk := by
  refine existsUnique_isDiscreteDisplacementSolution_of_stepCoercive hT hN 𝒜
    (constantScalarRelaxationTensor T d Ω b) hF f hVh_closed
    ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1 fun w ↦ ?_
  rw [constantScalarRelaxationTensor_apply, displacementElasticityOp_scalarFourthOrderTensor,
    smul_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hkb : 0 ≤ (discreteTimeStep T N * b) * ‖w‖ ^ 2 :=
    mul_nonneg (mul_nonneg (discreteTimeStep_nonneg hT N) hb) (sq_nonneg _)
  linarith [mul_norm_sq_le_inner_displacementElasticityOp h𝒜 w]
variable (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  [FiniteDimensional ℝ Vh]
include h𝒜 hF in
/-- **Small-Time-Step Unique Solvability of Problem $\mathcal{P}_1^{Vh}$ for General Relaxation
Tensors** when $k \|\widetilde{\mathcal{B}}(0)\|_{\mathcal{L}(Q)} < m_{\mathcal{A}}$. -/
theorem existsUnique_isDiscreteDisplacementSolution_of_smallStep
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (hstep : discreteTimeStep T N * ‖stressElasticityOp (ℬ ⟨0, left_mem_Icc.mpr hT⟩)‖ < m_𝒜) :
    ∃! u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      IsDiscreteDisplacementSolution hT hN 𝒜 ℬ F f Vh u_hk := by
  let B₀ := ℬ ⟨0, left_mem_Icc.mpr hT⟩
  let L₀ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _ :=
    displacementElasticityOp B₀
  refine existsUnique_isDiscreteDisplacementSolution_of_stepCoercive hT hN 𝒜 ℬ hF f
    Vh.isClosed_of_finiteDimensional (sub_pos.mpr hstep) fun w ↦ ?_
  have hB_le : |⟪L₀ w, w⟫_ℝ| ≤ ‖stressElasticityOp B₀‖ * ‖w‖ ^ 2 := calc
    |⟪L₀ w, w⟫_ℝ| ≤ ‖L₀ w‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖L₀‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (L₀.le_opNorm w) (norm_nonneg w)
    _ ≤ (‖stressElasticityOp B₀‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_displacementElasticityOp_le B₀) (norm_nonneg w))
        (norm_nonneg w)
    _ = ‖stressElasticityOp B₀‖ * ‖w‖ ^ 2 := by ring
  have hneg : -(‖stressElasticityOp B₀‖ * ‖w‖ ^ 2) ≤ ⟪L₀ w, w⟫_ℝ := by
    linarith [neg_abs_le ⟪L₀ w, w⟫_ℝ]
  have hB_lower := mul_le_mul_of_nonneg_left hneg (discreteTimeStep_nonneg hT N)
  rw [inner_add_left, real_inner_smul_left]
  linarith [mul_norm_sq_le_inner_displacementElasticityOp h𝒜 w]
include hT hN h𝒜 hb hF f Vh
/-- **Unconditional Unique Solvability of Problem $\mathcal{P}_1^{Vh}$ for Finite-Dimensional
Subspaces and Constant Scalar Relaxation**. -/
theorem existsUnique_isDiscreteDisplacementSolution_constantScalar :
    ∃! u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      IsDiscreteDisplacementSolution hT hN 𝒜 (constantScalarRelaxationTensor T d Ω b) F f Vh
        u_hk :=
  existsUnique_isDiscreteDisplacementSolution_constantScalar_of_isClosed hT hN h𝒜 hb hF f
    Vh.isClosed_of_finiteDimensional
/-- Unique discrete displacement trajectory solving Problem $\mathcal{P}_1^{Vh}$ for $b \ge 0$. -/
def discreteDisplacementSolution :
    Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  (existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f Vh).choose
theorem discreteDisplacementSolution_def : discreteDisplacementSolution hT hN h𝒜 hb hF f Vh =
    (existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f Vh).choose := by
  rfl
/-- Subspace membership `discreteDisplacementSolution ... i ∈ Vh` at every step `i`. -/
theorem discreteDisplacementSolution_mem (i : Fin N) :
    discreteDisplacementSolution hT hN h𝒜 hb hF f Vh i ∈ Vh :=
  ((existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f
    Vh).choose_spec.1 i).1
/-- `discreteDisplacementSolution` satisfies `IsDiscreteDisplacementSolution`. -/
theorem discreteDisplacementSolution_spec :
    IsDiscreteDisplacementSolution hT hN 𝒜 (constantScalarRelaxationTensor T d Ω b) F f Vh
      (discreteDisplacementSolution hT hN h𝒜 hb hF f Vh) :=
  (existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f Vh).choose_spec.1
/-- Uniqueness characterization of `discreteDisplacementSolution`. -/
theorem discreteDisplacementSolution_eq
    {u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos}
    (hu : IsDiscreteDisplacementSolution hT hN 𝒜 (constantScalarRelaxationTensor T d Ω b) F f Vh
      u_hk) : discreteDisplacementSolution hT hN h𝒜 hb hF f Vh = u_hk :=
  ((existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f Vh).choose_spec.2
    u_hk hu).symm
end DiscreteSolvabilityResults
end DiscreteDisplacementProblem

/-! ### Section 4: Cost Functional $\mathcal{L}_i$, Problem $\mathcal{P}_1^{Oh}$, and Equivalence -/

section DiscreteOptimizationEquivalence
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}

section StepBilinearHelpers
variable (𝒜 : FourthOrderTensorSpace d Ω) (T_step : ℝ) (N : ℕ) (b : ℝ)
  (w w₁ w₂ z z₁ z₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
private def stepBilinearForm : ℝ :=
  ⟪displacementElasticityOp 𝒜 w + (discreteTimeStep T_step N * b) • w, z⟫_ℝ
private lemma stepBilinearForm_symm :
    stepBilinearForm 𝒜 T_step N b w z = stepBilinearForm 𝒜 T_step N b z w := by
  simp only [stepBilinearForm, inner_add_left, real_inner_smul_left]
  rw [inner_displacementElasticityOp_symm 𝒜 w z, real_inner_comm (displacementElasticityOp 𝒜 z) w,
    real_inner_comm w z]
private lemma stepBilinearForm_add_left : stepBilinearForm 𝒜 T_step N b (w₁ + w₂) z =
    stepBilinearForm 𝒜 T_step N b w₁ z + stepBilinearForm 𝒜 T_step N b w₂ z := by
  simp only [stepBilinearForm, map_add, smul_add]; rw [← inner_add_left]; congr 1; abel
private lemma stepBilinearForm_add_right : stepBilinearForm 𝒜 T_step N b w (z₁ + z₂) =
    stepBilinearForm 𝒜 T_step N b w z₁ + stepBilinearForm 𝒜 T_step N b w z₂ :=
  inner_add_right _ z₁ z₂
private lemma stepBilinearForm_sub_left : stepBilinearForm 𝒜 T_step N b (w₁ - w₂) z =
    stepBilinearForm 𝒜 T_step N b w₁ z - stepBilinearForm 𝒜 T_step N b w₂ z := by
  simp only [stepBilinearForm, map_sub, smul_sub]; rw [← inner_sub_left]; congr 1; abel
private lemma stepBilinearForm_sub_right : stepBilinearForm 𝒜 T_step N b w (z₁ - z₂) =
    stepBilinearForm 𝒜 T_step N b w z₁ - stepBilinearForm 𝒜 T_step N b w z₂ :=
  inner_sub_right _ z₁ z₂
private lemma stepBilinearForm_smul_left (c : ℝ) :
    stepBilinearForm 𝒜 T_step N b (c • w) z = c * stepBilinearForm 𝒜 T_step N b w z := by
  simp only [stepBilinearForm, map_smul]; rw [smul_comm, ← smul_add, real_inner_smul_left]
private lemma stepBilinearForm_smul_right (c : ℝ) :
    stepBilinearForm 𝒜 T_step N b w (c • z) = c * stepBilinearForm 𝒜 T_step N b w z :=
  real_inner_smul_right _ z c
private lemma half_stepBilinearForm_sub_eq :
    (1 / 2 : ℝ) * stepBilinearForm 𝒜 T_step N b z z -
      (1 / 2 : ℝ) * stepBilinearForm 𝒜 T_step N b w w - stepBilinearForm 𝒜 T_step N b w (z - w) =
      (1 / 2 : ℝ) * stepBilinearForm 𝒜 T_step N b (z - w) (z - w) := by
  have hz : z = w + (z - w) := (add_sub_cancel w z).symm
  nth_rw 1 [hz]; nth_rw 2 [hz]
  rw [stepBilinearForm_add_left, stepBilinearForm_add_right, stepBilinearForm_add_right,
    stepBilinearForm_symm 𝒜 T_step N b (z - w) w]
  ring
end StepBilinearHelpers
private lemma stepBilinearForm_self_nonneg (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (N : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (z : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    0 ≤ stepBilinearForm 𝒜 T N b z z := by
  simp only [stepBilinearForm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hm := ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
  have h1 : 0 ≤ m_𝒜 * ‖z‖ ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  have h2 : 0 ≤ (discreteTimeStep T N * b) * ‖z‖ ^ 2 :=
    mul_nonneg (mul_nonneg (discreteTimeStep_nonneg hT N) hb) (sq_nonneg _)
  linarith [mul_norm_sq_le_inner_displacementElasticityOp h𝒜 z]

section CostFunctionalAPI
variable (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (𝒜 : FourthOrderTensorSpace d Ω) (T_cost : ℝ) (N : ℕ) (b : ℝ)
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f_i s_prev : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
/-- Discrete step cost functional $\mathcal{L}_i : V^h \to \mathbb{R}$ given by
$\mathcal{L}_i(\mathbf{w}^h) = \frac{1}{2}(A\mathbf{w}^h + k b \mathbf{w}^h, \mathbf{w}^h)_V +
j(\mathbf{w}^h) + ((\mathcal{S}\mathbf{u}^{hk})_{i-1} - \mathbf{f}_i, \mathbf{w}^h)_V$. -/
def discreteStepCostFunctional (w : Vh) : ℝ :=
  (1 / 2 : ℝ) * ⟪displacementElasticityOp 𝒜 w.1 + (discreteTimeStep T_cost N * b) • w.1, w.1⟫_ℝ +
    contactFunctional F w.1 + ⟪s_prev - f_i, w.1⟫_ℝ
theorem discreteStepCostFunctional_def :
    discreteStepCostFunctional Vh 𝒜 T_cost N b F f_i s_prev = fun w : Vh ↦
      (1 / 2 : ℝ) *
        ⟪displacementElasticityOp 𝒜 w.1 + (discreteTimeStep T_cost N * b) • w.1, w.1⟫_ℝ +
        contactFunctional F w.1 + ⟪s_prev - f_i, w.1⟫_ℝ := by rfl
@[simp, grind =] theorem discreteStepCostFunctional_apply (w : Vh) :
    discreteStepCostFunctional Vh 𝒜 T_cost N b F f_i s_prev w =
      (1 / 2 : ℝ) *
        ⟪displacementElasticityOp 𝒜 w.1 + (discreteTimeStep T_cost N * b) • w.1, w.1⟫_ℝ +
        contactFunctional F w.1 + ⟪s_prev - f_i, w.1⟫_ℝ := by rfl
/-- Continuity of `discreteStepCostFunctional` on $V^h$. -/
theorem continuous_discreteStepCostFunctional :
    Continuous (discreteStepCostFunctional Vh 𝒜 T_cost N b F f_i s_prev) := by
  rw [discreteStepCostFunctional_def]
  let L := (displacementElasticityOp 𝒜 +
    (discreteTimeStep T_cost N * b) • ContinuousLinearMap.id ℝ _).comp Vh.subtypeL
  have hquad : Continuous (fun w : Vh ↦ (1 / 2 : ℝ) *
      ⟪displacementElasticityOp 𝒜 w.1 + (discreteTimeStep T_cost N * b) • w.1, w.1⟫_ℝ) :=
    continuous_const.mul (continuous_inner_of_continuous L.continuous Vh.subtypeL.continuous)
  have hj : Continuous (fun w : Vh ↦ contactFunctional F w.1) :=
    (continuous_contactFunctional F).comp Vh.subtypeL.continuous
  have hlin : Continuous (fun w : Vh ↦ ⟪s_prev - f_i, w.1⟫_ℝ) :=
    continuous_inner_of_continuous continuous_const Vh.subtypeL.continuous
  exact (hquad.add hj).add hlin
/-- Lower semicontinuity of `discreteStepCostFunctional` on $V^h$. -/
theorem lowerSemicontinuous_discreteStepCostFunctional :
    LowerSemicontinuous (discreteStepCostFunctional Vh 𝒜 T_cost N b F f_i s_prev) :=
  (continuous_discreteStepCostFunctional Vh 𝒜 T_cost N b F f_i s_prev).lowerSemicontinuous
end CostFunctionalAPI
/-- Global convexity of `discreteStepCostFunctional` on $V^h$ under $T \ge 0$, $b \ge 0$, uniform
ellipticity of $\mathcal{A}$, and $F \ge 0$ a.e. on $\Gamma_3$. -/
theorem convexOn_discreteStepCostFunctional (hT : 0 ≤ T) {m_𝒜 : ℝ}
    {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (N : ℕ) {b : ℝ}
    (hb : 0 ≤ b)
    {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (f_i s_prev : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ConvexOn ℝ Set.univ (discreteStepCostFunctional Vh 𝒜 T N b F f_i s_prev) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a c ha hc hac ↦ ?_⟩
  simp only [discreteStepCostFunctional_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
    smul_eq_mul]
  let u₁ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos := w₁
  let u₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos := w₂
  have hj := (convexOn_contactFunctional hF).2 trivial trivial ha hc hac (x := u₁) (y := u₂)
  simp only [smul_eq_mul] at hj
  have hexp_combo : stepBilinearForm 𝒜 T N b (a • u₁ + c • u₂) (a • u₁ + c • u₂) =
      a ^ 2 * stepBilinearForm 𝒜 T N b u₁ u₁ + 2 * a * c * stepBilinearForm 𝒜 T N b u₁ u₂ +
        c ^ 2 * stepBilinearForm 𝒜 T N b u₂ u₂ := by
    rw [stepBilinearForm_add_left, stepBilinearForm_add_right, stepBilinearForm_add_right,
      stepBilinearForm_smul_left, stepBilinearForm_smul_right, stepBilinearForm_smul_left,
      stepBilinearForm_smul_right, stepBilinearForm_smul_left, stepBilinearForm_smul_right,
      stepBilinearForm_smul_left, stepBilinearForm_smul_right,
      stepBilinearForm_symm 𝒜 T N b u₂ u₁]; ring
  have hexp_sub : stepBilinearForm 𝒜 T N b (u₁ - u₂) (u₁ - u₂) =
      stepBilinearForm 𝒜 T N b u₁ u₁ - 2 * stepBilinearForm 𝒜 T N b u₁ u₂ +
        stepBilinearForm 𝒜 T N b u₂ u₂ := by
    rw [stepBilinearForm_sub_left, stepBilinearForm_sub_right, stepBilinearForm_sub_right,
      stepBilinearForm_symm 𝒜 T N b u₂ u₁]; ring
  have hquad_id : a * ((1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b u₁ u₁) +
        c * ((1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b u₂ u₂) -
        (1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b (a • u₁ + c • u₂) (a • u₁ + c • u₂) =
        (1 / 2 : ℝ) * a * c * stepBilinearForm 𝒜 T N b (u₁ - u₂) (u₁ - u₂) := by
    rw [hexp_combo, hexp_sub, ← mul_one (a * _), ← mul_one (c * _), ← hac]; ring
  have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * a * c * stepBilinearForm 𝒜 T N b (u₁ - u₂) (u₁ - u₂) :=
    mul_nonneg (mul_nonneg (by positivity) hc) (stepBilinearForm_self_nonneg hT h𝒜 N hb (u₁ - u₂))
  have hlin : ⟪s_prev - f_i, a • u₁ + c • u₂⟫_ℝ =
      a * ⟪s_prev - f_i, u₁⟫_ℝ + c * ⟪s_prev - f_i, u₂⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  dsimp only [stepBilinearForm, u₁, u₂] at hquad_id hquad_nonneg hj hlin; linarith
section OptimizationProblemAPI
variable (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) (𝒜 : FourthOrderTensorSpace d Ω) (b : ℝ)
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
/-- **Problem $\mathcal{P}_1^{Oh}$ (discrete nonsmooth convex optimization problem)**:
$0 \in \partial \mathcal{L}_i(\mathbf{u}^{hk}_i)$ on $V^h$ at every step $i$. -/
def IsDiscreteOptimizationSolution : Prop :=
  ∃ hu : ∀ i : Fin N, u_hk i ∈ Vh,
    ∀ i : Fin N, (0 : Vh) ∈ TauCeti.subdifferential (innerₗ Vh)
      (fun w : Vh ↦ (discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
        (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i) w :
          EReal))
      ⟨u_hk i, hu i⟩
theorem isDiscreteOptimizationSolution_def : IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk =
    (∃ hu : ∀ i : Fin N, u_hk i ∈ Vh,
      ∀ i : Fin N, (0 : Vh) ∈ TauCeti.subdifferential (innerₗ Vh)
        (fun w : Vh ↦ (discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
          (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i) w :
            EReal))
        ⟨u_hk i, hu i⟩) := by rfl
@[simp, grind =] theorem isDiscreteOptimizationSolution_iff :
    IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk ↔
      ∃ hu : ∀ i : Fin N, u_hk i ∈ Vh,
        ∀ i : Fin N, (0 : Vh) ∈ TauCeti.subdifferential (innerₗ Vh)
          (fun w : Vh ↦ (discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
            (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i) w :
              EReal))
          ⟨u_hk i, hu i⟩ := by rfl
/-- Global minimization characterization of Problem $\mathcal{P}_1^{Oh}$ over $V^h$. -/
theorem isDiscreteOptimizationSolution_iff_forall_le :
    IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk ↔
      ∃ hu : ∀ i : Fin N, u_hk i ∈ Vh, ∀ (i : Fin N) (v : Vh),
        discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
            (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i)
            ⟨u_hk i, hu i⟩ ≤
          discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
            (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i) v := by
  rw [isDiscreteOptimizationSolution_iff]
  refine exists_congr fun hu ↦ forall_congr' fun i ↦ ?_
  rw [TauCeti.mem_subdifferential_coe_iff]; simp only [map_zero, add_zero]
end OptimizationProblemAPI
section OptimizationEquivalenceTheorems
variable (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) {b : ℝ} (hb : 0 ≤ b)
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (Vh : Submodule ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include h𝒜 hb hF
/-- Clarke generalized-gradient agreement for Problem $\mathcal{P}_1^{Oh}$ via
`VariationalAnalysis.clarkeGradSubdiff`. -/
theorem isDiscreteOptimizationSolution_iff_clarkeGradSubdiff
    (u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk ↔
      ∃ hu : ∀ i : Fin N, u_hk i ∈ Vh,
        ∀ i : Fin N, (0 : Vh) ∈ VariationalAnalysis.clarkeGradSubdiff
          (discreteStepCostFunctional Vh 𝒜 T N b F (f (discreteTimeNode hT hN i))
            (discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i))
          ⟨u_hk i, hu i⟩ := by
  rw [isDiscreteOptimizationSolution_iff_forall_le]
  refine exists_congr fun hu ↦ forall_congr' fun i ↦ ?_
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
    (convexOn_discreteStepCostFunctional hT h𝒜 N hb hF Vh _ _)
    (continuous_discreteStepCostFunctional Vh 𝒜 T N b F _ _).continuousAt]
  simp only [Set.mem_ofPred_eq, inner_zero_left, add_zero]
/-- **Equivalence of Discrete Optimization and Discrete Variational Inequality
($\mathcal{P}_1^{Oh} \iff \mathcal{P}_1^{Vh}$)**. -/
theorem isDiscreteOptimizationSolution_iff_isDiscreteDisplacementSolution
    (u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk ↔
      IsDiscreteDisplacementSolution hT hN 𝒜 (constantScalarRelaxationTensor T d Ω b) F f Vh
        u_hk := by
  rw [isDiscreteOptimizationSolution_iff_forall_le, isDiscreteDisplacementSolution_iff]
  have hdiff_id (f_i s_prev u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
      (hu : u ∈ Vh) (hv : v ∈ Vh) :
      discreteStepCostFunctional Vh 𝒜 T N b F f_i s_prev ⟨v, hv⟩ -
        discreteStepCostFunctional Vh 𝒜 T N b F f_i s_prev ⟨u, hu⟩ =
        (stepBilinearForm 𝒜 T N b u (v - u) + (contactFunctional F v - contactFunctional F u) +
          ⟪s_prev - f_i, v - u⟫_ℝ) +
        (1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b (v - u) (v - u) := by
    have hq := half_stepBilinearForm_sub_eq 𝒜 T N b u v
    simp only [discreteStepCostFunctional_apply]; rw [inner_sub_right (s_prev - f_i) v u]
    dsimp only [stepBilinearForm] at hq ⊢; linarith
  refine ⟨fun ⟨hu, hmin⟩ i ↦ ⟨hu i, fun v hv ↦ ?_⟩,
    fun hvi ↦ ⟨fun i ↦ (hvi i).1, fun i ⟨v, hv⟩ ↦ ?_⟩⟩
  · set f_i := f (discreteTimeNode hT hN i)
    set s_prev := discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i
    set u := u_hk i
    set S := stepBilinearForm 𝒜 T N b u (v - u) + (contactFunctional F v - contactFunctional F u) +
      ⟪s_prev - f_i, v - u⟫_ℝ
    have hS_nonneg : 0 ≤ S := by
      by_contra hlt; push Not at hlt
      let Q := (1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b (v - u) (v - u)
      let M := max (1 : ℝ) Q
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 Q)
      let θ := min (1 / 2 : ℝ) ((-S) / (2 * M))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let w_θ := (1 - θ) • u + θ • v
      have hw_θ : w_θ ∈ Vh := Vh.add_mem (Vh.smul_mem _ (hu i)) (Vh.smul_mem _ hv)
      have hmin_θ : 0 ≤ discreteStepCostFunctional Vh 𝒜 T N b F f_i s_prev ⟨w_θ, hw_θ⟩ -
          discreteStepCostFunctional Vh 𝒜 T N b F f_i s_prev ⟨u, hu i⟩ :=
        sub_nonneg.mpr (hmin i ⟨w_θ, hw_θ⟩)
      rw [hdiff_id f_i s_prev u w_θ (hu i) hw_θ] at hmin_θ
      have hw_sub : w_θ - u = θ • (v - u) := by
        dsimp only [w_θ]; rw [sub_smul, one_smul, smul_sub]; abel
      have hj_θ : contactFunctional F w_θ - contactFunctional F u ≤
          θ * (contactFunctional F v - contactFunctional F u) := by
        have hcvx := (convexOn_contactFunctional hF).2 trivial trivial
          (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring) (x := u) (y := v)
        simp only [smul_eq_mul] at hcvx; dsimp only [w_θ]; linarith
      have hB_quad : (1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b (θ • (v - u)) (θ • (v - u)) =
          θ ^ 2 * Q := by
        rw [stepBilinearForm_smul_left, stepBilinearForm_smul_right]; dsimp only [Q]; ring
      rw [hw_sub, stepBilinearForm_smul_right, hB_quad, real_inner_smul_right] at hmin_θ
      have hdiv : 0 ≤ S + θ * Q :=
        nonneg_of_mul_nonneg_right (by dsimp only [S]; linarith : 0 ≤ θ * (S + θ * Q)) hθ_pos
      have hθQ : θ * Q ≤ (-S) / 2 := calc
        θ * Q ≤ θ * M := mul_le_mul_of_nonneg_left (le_max_right 1 Q) hθ_pos.le
        _ ≤ ((-S) / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
        _ = (-S) / 2 := by field_simp
      linarith
    rw [inner_discreteRelaxationOp_constantScalar]
    dsimp only [S, stepBilinearForm, f_i, s_prev, u] at hS_nonneg
    rw [inner_add_left, inner_sub_left] at hS_nonneg; linarith
  · obtain ⟨hu_i, hvi_i⟩ := hvi i
    set f_i := f (discreteTimeNode hT hN i)
    set s_prev := discreteRelaxationPrevOp hT hN (constantScalarRelaxationTensor T d Ω b) u_hk i
    have hv_ineq := hvi_i v hv; rw [inner_discreteRelaxationOp_constantScalar] at hv_ineq
    have h1 : 0 ≤ stepBilinearForm 𝒜 T N b (u_hk i) (v - u_hk i) +
        (contactFunctional F v - contactFunctional F (u_hk i)) + ⟪s_prev - f_i, v - u_hk i⟫_ℝ := by
      dsimp only [stepBilinearForm, f_i, s_prev]; rw [inner_add_left, inner_sub_left]; linarith
    have h2 : 0 ≤ (1 / 2 : ℝ) * stepBilinearForm 𝒜 T N b (v - u_hk i) (v - u_hk i) :=
      mul_nonneg (by norm_num) (stepBilinearForm_self_nonneg hT h𝒜 N hb (v - u_hk i))
    linarith [hdiff_id f_i s_prev (u_hk i) v hu_i hv]

/-- **Unique Solvability of Problem $\mathcal{P}_1^{Oh}$** on finite-dimensional $V^h \le V$. -/
theorem existsUnique_isDiscreteOptimizationSolution [FiniteDimensional ℝ Vh] :
    ∃! u_hk : Fin N → ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      IsDiscreteOptimizationSolution hT hN 𝒜 b F f Vh u_hk := by
  simp_rw [isDiscreteOptimizationSolution_iff_isDiscreteDisplacementSolution hT hN h𝒜 hb hF f Vh]
  exact existsUnique_isDiscreteDisplacementSolution_constantScalar hT hN h𝒜 hb hF f Vh
end OptimizationEquivalenceTheorems
end DiscreteOptimizationEquivalence

/-! ### Section 5: Concrete Two-Dimensional Viscoelastic Benchmark and Joint Non-Vacuity -/

section TwoDimensionalBenchmark
/-- Concrete two-dimensional bounded open disk domain $\Omega = B(\mathbf{0}, 1) \subset
\mathbb{R}^2$. -/
def unitDiskDomain : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
theorem unitDiskDomain_def :
    (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl
/-- `unitDiskDomain` is a bounded $C^{1, 0}$ domain in $\mathbb{R}^2$. -/
theorem isBoundedCkHolderDomain_unitDiskDomain :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 0 (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isBoundedCkHolderDomain_ball le_rfl le_rfl le_rfl zero_le_one one_pos 0
/-- `unitDiskDomain` is a bounded Lipschitz domain in $\mathbb{R}^2$. -/
theorem isBoundedLipschitzDomain_unitDiskDomain :
    MeasureTheory.IsBoundedLipschitzDomain (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedCkHolderDomain_unitDiskDomain.isBoundedLipschitzDomain
/-- `unitDiskDomain` is connected in $\mathbb{R}^2$. -/
theorem isConnected_unitDiskDomain :
    IsConnected (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, Metric.mem_ball_self one_pos⟩, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩
/-- The frontier of `unitDiskDomain` is the unit circle $S^1 = \partial B(\mathbf{0}, 1)$. -/
theorem frontier_unitDiskDomain :
    frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) = Metric.sphere 0 1 :=
  frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero

private def rot90Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-(x 1), x 0]
  invFun x := WithLp.toLp 2 ![x 1, -(x 0)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
private lemma hausdorff_rot90 (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) (rot90Equiv '' s) =
      (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) s :=
  rot90Equiv.isometry.hausdorffMeasure_image (Or.inr rot90Equiv.surjective) s
private def unitDiskArcQ1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 0 ∧ 0 ≤ x 1}
private def unitDiskArcQ2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ 0 ∧ 0 < x 1}
/-- Clamped boundary arc $\Gamma_1 \subset \partial\Omega$ (third-quadrant arc of $S^1$). -/
def unitDiskClampedArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | x 0 < 0 ∧ x 1 ≤ 0}
/-- Traction boundary arc $\Gamma_2 \subset \partial\Omega$ (upper semicircular arc of $S^1$). -/
def unitDiskTractionArc : Set (EuclideanSpace ℝ (Fin 2)) := unitDiskArcQ1 ∪ unitDiskArcQ2
/-- Potential contact boundary arc $\Gamma_3 \subset \partial\Omega$ (fourth-quadrant arc). -/
def unitDiskContactArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | 0 ≤ x 0 ∧ x 1 < 0}
theorem unitDiskClampedArc_def : unitDiskClampedArc =
    {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | x 0 < 0 ∧ x 1 ≤ 0} := by rfl
theorem unitDiskTractionArc_def : unitDiskTractionArc =
    {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 0 ∧ 0 ≤ x 1} ∪
      {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ 0 ∧ 0 < x 1} := by rfl
theorem unitDiskContactArc_def : unitDiskContactArc =
    {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | 0 ≤ x 0 ∧ x 1 < 0} := by rfl
private lemma measurableSet_frontier_coord {s₀ s₁ : Set ℝ} (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) : MeasurableSet
      {x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} :=
  isClosed_frontier.measurableSet.inter
    ((hs₀.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (hs₁.preimage (EuclideanSpace.proj 1).continuous.measurable))
private lemma measurableSet_unitDiskArcQ1 : MeasurableSet unitDiskArcQ1 :=
  measurableSet_frontier_coord measurableSet_Ioi measurableSet_Ici
private lemma measurableSet_unitDiskArcQ2 : MeasurableSet unitDiskArcQ2 :=
  measurableSet_frontier_coord measurableSet_Iic measurableSet_Ioi
/-- Borel measurability of `unitDiskClampedArc`. -/
theorem measurableSet_unitDiskClampedArc : MeasurableSet unitDiskClampedArc :=
  measurableSet_frontier_coord measurableSet_Iio measurableSet_Iic
/-- Borel measurability of `unitDiskTractionArc`. -/
theorem measurableSet_unitDiskTractionArc : MeasurableSet unitDiskTractionArc :=
  measurableSet_unitDiskArcQ1.union measurableSet_unitDiskArcQ2
/-- Borel measurability of `unitDiskContactArc`. -/
theorem measurableSet_unitDiskContactArc : MeasurableSet unitDiskContactArc :=
  measurableSet_frontier_coord measurableSet_Ici measurableSet_Iio
/-- `unitDiskClampedArc` lies in the frontier of `unitDiskDomain`. -/
theorem unitDiskClampedArc_subset_frontier :
    unitDiskClampedArc ⊆ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) := fun _ h ↦ h.1
/-- `unitDiskTractionArc` lies in the frontier of `unitDiskDomain`. -/
theorem unitDiskTractionArc_subset_frontier :
    unitDiskTractionArc ⊆ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro _ (hx | hx) <;> exact hx.1
/-- `unitDiskContactArc` lies in the frontier of `unitDiskDomain`. -/
theorem unitDiskContactArc_subset_frontier :
    unitDiskContactArc ⊆ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) := fun _ h ↦ h.1
private lemma rot90Equiv_mem_frontier_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rot90Equiv x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x ∈ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [frontier_unitDiskDomain, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
    rot90Equiv.norm_map]
private lemma image_rot90_Q1 : rot90Equiv '' unitDiskArcQ1 = unitDiskArcQ2 := by
  ext y; refine ⟨fun ⟨x, ⟨hxS, hx0, hx1⟩, hxy⟩ ↦ hxy ▸ ⟨(rot90Equiv_mem_frontier_iff x).mpr hxS,
    show -(x 1) ≤ 0 by linarith, show 0 < x 0 from hx0⟩, fun ⟨hyS, hy0, hy1⟩ ↦
    ⟨rot90Equiv.symm y, ⟨?_, show 0 < y 1 from hy1, show 0 ≤ -(y 0) by linarith⟩,
      rot90Equiv.apply_symm_apply y⟩⟩
  rw [← rot90Equiv_mem_frontier_iff, rot90Equiv.apply_symm_apply]; exact hyS
private lemma image_rot90_Q2 : rot90Equiv '' unitDiskArcQ2 = unitDiskClampedArc := by
  ext y; refine ⟨fun ⟨x, ⟨hxS, hx0, hx1⟩, hxy⟩ ↦ hxy ▸ ⟨(rot90Equiv_mem_frontier_iff x).mpr hxS,
    show -(x 1) < 0 by linarith, show x 0 ≤ 0 from hx0⟩, fun ⟨hyS, hy0, hy1⟩ ↦
    ⟨rot90Equiv.symm y, ⟨?_, show y 1 ≤ 0 from hy1, show 0 < -(y 0) by linarith⟩,
      rot90Equiv.apply_symm_apply y⟩⟩
  rw [← rot90Equiv_mem_frontier_iff, rot90Equiv.apply_symm_apply]; exact hyS
private lemma image_rot90_Q3 : rot90Equiv '' unitDiskClampedArc = unitDiskContactArc := by
  ext y; refine ⟨fun ⟨x, ⟨hxS, hx0, hx1⟩, hxy⟩ ↦ hxy ▸ ⟨(rot90Equiv_mem_frontier_iff x).mpr hxS,
    show 0 ≤ -(x 1) by linarith, show x 0 < 0 from hx0⟩, fun ⟨hyS, hy0, hy1⟩ ↦
    ⟨rot90Equiv.symm y, ⟨?_, show y 1 < 0 from hy1, show -(y 0) ≤ 0 by linarith⟩,
      rot90Equiv.apply_symm_apply y⟩⟩
  rw [← rot90Equiv_mem_frontier_iff, rot90Equiv.apply_symm_apply]; exact hyS
/-- The three boundary parts $\Gamma_1$, $\Gamma_2$, and $\Gamma_3$ cover $\partial\Omega = S^1$. -/
theorem unitDiskBoundary_union :
    unitDiskClampedArc ∪ unitDiskTractionArc ∪ unitDiskContactArc =
      frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro x ((hx | hx) | hx)
    · exact unitDiskClampedArc_subset_frontier hx
    · exact unitDiskTractionArc_subset_frontier hx
    · exact unitDiskContactArc_subset_frontier hx
  · have hnorm : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have hs := hx
      rw [frontier_unitDiskDomain, mem_sphere_zero_iff_norm,
        ← sq_eq_sq₀ (norm_nonneg x) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hs
      simpa [Real.norm_eq_abs, sq_abs] using hs
    rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
    · rcases le_or_gt (x 1) 0 with hx1 | hx1
      · exact Or.inl (Or.inl ⟨hx, hx0, hx1⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hx0.le, hx1⟩))
    · have hx1_ne : x 1 ≠ 0 := by intro h0; rw [hx0, h0] at hnorm; norm_num at hnorm
      rcases lt_or_gt_of_ne hx1_ne with hx1 | hx1
      · exact Or.inr ⟨hx, hx0.ge, hx1⟩
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hx0.le, hx1⟩))
    · rcases lt_or_ge (x 1) 0 with hx1 | hx1
      · exact Or.inr ⟨hx, hx0.le, hx1⟩
      · exact Or.inl (Or.inr (Or.inl ⟨hx, hx0, hx1⟩))
/-- Pairwise disjointness of $\Gamma_1$, $\Gamma_2$, and $\Gamma_3$ on $\partial\Omega$. -/
theorem disjoint_unitDiskBoundaryParts :
    Disjoint unitDiskClampedArc unitDiskTractionArc ∧
      Disjoint unitDiskClampedArc unitDiskContactArc ∧
      Disjoint unitDiskTractionArc unitDiskContactArc := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro x ⟨_, hx0, hx1⟩ (⟨_, hy0, _⟩ | ⟨_, _, hy1⟩) <;> linarith
  · rintro x ⟨_, hx0, _⟩ ⟨_, hy0, _⟩; linarith
  · rintro x (⟨_, _, hx1⟩ | ⟨_, _, hx1⟩) ⟨_, _, hy1⟩ <;> linarith
private lemma hausdorffMeasure_unitDiskArcQ1_ne_zero :
    (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) unitDiskArcQ1 ≠ 0 := by
  intro hQ1
  have hQ2 : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) unitDiskArcQ2 = 0 := by
    rw [← image_rot90_Q1, hausdorff_rot90, hQ1]
  have hQ3 : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) unitDiskClampedArc = 0 := by
    rw [← image_rot90_Q2, hausdorff_rot90, hQ2]
  have hQ4 : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) unitDiskContactArc = 0 := by
    rw [← image_rot90_Q3, hausdorff_rot90, hQ3]
  have hS_zero : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2)))
      (frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [← unitDiskBoundary_union]
    refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
    rw [hQ4, add_zero]; refine (measure_union_le _ _).trans ?_
    rw [hQ3, zero_add]; exact (measure_union_le _ _).trans (by rw [hQ1, hQ2, add_zero])
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    isBoundedLipschitzDomain_unitDiskDomain ⟨0, Metric.mem_ball_self one_pos⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
    pos_iff_ne_zero, ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff] at hpos
  exact hpos hS_zero
private lemma surfaceMeasure_pos_of_hausdorff_ne_zero {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) s ≠ 0) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))
      s := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hs_meas, inter_eq_self_of_subset_left hs_sub,
    pos_iff_ne_zero, ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff]; exact hne
/-- Positive Euclidean surface measure $\sigma_\partial(\Gamma_1) > 0$ on `unitDiskClampedArc`. -/
theorem surfaceMeasure_unitDiskClampedArc_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))
      unitDiskClampedArc := by
  refine surfaceMeasure_pos_of_hausdorff_ne_zero measurableSet_unitDiskClampedArc
    unitDiskClampedArc_subset_frontier ?_
  rw [← image_rot90_Q2, ← image_rot90_Q1, hausdorff_rot90, hausdorff_rot90]
  exact hausdorffMeasure_unitDiskArcQ1_ne_zero
/-- Positive Euclidean surface measure $\sigma_\partial(\Gamma_2) > 0$ on `unitDiskTractionArc`. -/
theorem surfaceMeasure_unitDiskTractionArc_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))
      unitDiskTractionArc :=
  (surfaceMeasure_pos_of_hausdorff_ne_zero measurableSet_unitDiskArcQ1 (fun _ hx ↦ hx.1)
    hausdorffMeasure_unitDiskArcQ1_ne_zero).trans_le (measure_mono subset_union_left)
/-- Positive Euclidean surface measure $\sigma_\partial(\Gamma_3) > 0$ on `unitDiskContactArc`. -/
theorem surfaceMeasure_unitDiskContactArc_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))
      unitDiskContactArc := by
  refine surfaceMeasure_pos_of_hausdorff_ne_zero measurableSet_unitDiskContactArc
    unitDiskContactArc_subset_frontier ?_
  rw [← image_rot90_Q3, ← image_rot90_Q2, ← image_rot90_Q1, hausdorff_rot90, hausdorff_rot90,
    hausdorff_rot90]
  exact hausdorffMeasure_unitDiskArcQ1_ne_zero
private instance instIsFiniteMeasure_unitDiskSurface :
    IsFiniteMeasure
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))) where
  measure_univ_lt_top := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ,
      ← inter_self (frontier (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
    exact TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_unitDiskDomain
private abbrev diskSurfMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.euclideanSurfaceMeasure (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))
/-- Benchmark plane-strain elasticity tensor on `unitDiskDomain` ($E = 10^4$, $\kappa = 2/5$). -/
def benchmarkElasticityTensor : FourthOrderTensorSpace 2 unitDiskDomain :=
  isotropicElasticityTensor 2 unitDiskDomain 10000 (2 / 5)
/-- Uniform ellipticity of `benchmarkElasticityTensor` with constant $10000 / (1 + 2 / 5)$. -/
theorem isUniformlyEllipticTensor_benchmarkElasticityTensor :
    IsUniformlyEllipticTensor (10000 / (1 + 2 / 5)) benchmarkElasticityTensor :=
  isUniformlyEllipticTensor_isotropicElasticityTensor (by norm_num) (by norm_num) (by norm_num)
/-- Benchmark viscoelastic relaxation tensor on $[0, 5]$ with scalar parameter $b = 10^4$. -/
def benchmarkViscoelasticRelaxationTensor :
    C(Icc (0 : ℝ) 5, FourthOrderTensorSpace 2 unitDiskDomain) :=
  constantScalarRelaxationTensor 5 2 unitDiskDomain 10000
/-- Benchmark purely elastic relaxation baseline on $[0, 5]$ with scalar parameter $b = 0$. -/
def benchmarkElasticRelaxationTensor :
    C(Icc (0 : ℝ) 5, FourthOrderTensorSpace 2 unitDiskDomain) :=
  constantScalarRelaxationTensor 5 2 unitDiskDomain 0
/-- Constant rigid-plastic yield limit $F = 10 \in L^2(\Gamma_3)$ on `unitDiskContactArc`. -/
def benchmarkYieldLimit : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDiskContactArc) :=
  (MeasureTheory.memLp_const (10 : ℝ)).toLp (fun _ ↦ 10)
/-- Almost everywhere nonnegativity $F \ge 0$ of `benchmarkYieldLimit` on $\Gamma_3$. -/
theorem benchmarkYieldLimit_nonneg : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDiskContactArc]
    benchmarkYieldLimit := by
  rw [benchmarkYieldLimit]
  exact (MeasureTheory.memLp_const (10 : ℝ)).coeFn_toLp.mono fun _ hx ↦ by
    rw [Pi.zero_apply, hx]; norm_num
/-- `benchmarkYieldLimit` is nonzero ($F \ne 0$) in $L^2(\Gamma_3)$. -/
theorem benchmarkYieldLimit_ne_zero : benchmarkYieldLimit ≠ 0 := by
  intro h0; let μ₃ := diskSurfMeasure.restrict unitDiskContactArc
  have hne_bot : (ae μ₃).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]; exact surfaceMeasure_unitDiskContactArc_pos.ne')
  have hfalse : ∀ᵐ _x ∂μ₃, False := by
    filter_upwards [show benchmarkYieldLimit =ᵐ[μ₃] fun _ ↦ (10 : ℝ) from
      (MeasureTheory.memLp_const (10 : ℝ)).coeFn_toLp, h0 ▸ Lp.coeFn_zero ℝ 2 μ₃] with _ hx1 hx0
    have h10 : (10 : ℝ) = 0 := hx1.symm.trans hx0; norm_num at h10
  exact hfalse.exists.choose_spec
/-- Strict positivity $0 < \|F\|_{L^2(\Gamma_3)}$ of `benchmarkYieldLimit`. -/
theorem norm_benchmarkYieldLimit_pos : 0 < ‖benchmarkYieldLimit‖ :=
  norm_pos_iff.mpr benchmarkYieldLimit_ne_zero
/-- Zero body-force trajectory $\mathbf{f}_0 = \mathbf{0} \in C([0, 5]; L^2(\Omega)^2)$. -/
def benchmarkBodyForce : C(Icc (0 : ℝ) 5, PiLp 2 (fun _ : Fin 2 ↦
    Lp ℝ 2 (volume.restrict (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))))) := 0
/-- Vertical sinusoidal surface-traction trajectory $\mathbf{f}_2(t)(x) = (0, 10\sin t) \in
C([0, 5]; L^2(\Gamma_2)^2)$ on `unitDiskTractionArc`. -/
def benchmarkTractionForce : C(Icc (0 : ℝ) 5, PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2
    ((TauCeti.PDE.euclideanSurfaceMeasure
      (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDiskTractionArc))) where
  toFun t := (10 * Real.sin (t : ℝ)) • (WithLp.toLp 2
    ![(0 : Lp ℝ 2 (diskSurfMeasure.restrict unitDiskTractionArc)),
      (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)])
  continuous_toFun := by fun_prop
/-- Almost everywhere on $\Gamma_2$, the horizontal component of `benchmarkTractionForce t` is 0. -/
theorem benchmarkTractionForce_zero_ae (t : Icc (0 : ℝ) 5) :
    ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure
      (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDiskTractionArc,
      benchmarkTractionForce t 0 x = 0 := by
  let μ₂ := diskSurfMeasure.restrict unitDiskTractionArc
  have h0 : benchmarkTractionForce t 0 = (0 : Lp ℝ 2 μ₂) := smul_zero (10 * Real.sin (t : ℝ))
  rw [h0]; exact Lp.coeFn_zero ℝ 2 μ₂
/-- Almost everywhere on $\Gamma_2$, the vertical component of `benchmarkTractionForce t` equals
$10\sin t$. -/
theorem benchmarkTractionForce_one_ae (t : Icc (0 : ℝ) 5) :
    ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure
      (unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDiskTractionArc,
      benchmarkTractionForce t 1 x = 10 * Real.sin (t : ℝ) := by
  let μ₂ := diskSurfMeasure.restrict unitDiskTractionArc
  let one₂ : Lp ℝ 2 μ₂ := (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have h1 : benchmarkTractionForce t 1 = (10 * Real.sin (t : ℝ)) • one₂ := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul (10 * Real.sin (t : ℝ)) one₂,
    (MeasureTheory.memLp_const (1 : ℝ)).coeFn_toLp (μ := μ₂)] with x hsmul hone
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hone, mul_one]
/-- `benchmarkTractionForce` is nonzero ($\mathbf{f}_2 \ne \mathbf{0}$) in
$C([0, 5]; L^2(\Gamma_2)^2)$. -/
theorem benchmarkTractionForce_ne_zero : benchmarkTractionForce ≠ 0 := by
  intro h0; let t₁ : Icc (0 : ℝ) 5 := ⟨1, by norm_num⟩
  let μ₂ := diskSurfMeasure.restrict unitDiskTractionArc
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hne_bot : (ae μ₂).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]; exact surfaceMeasure_unitDiskTractionArc_pos.ne')
  have ht₁ : benchmarkTractionForce t₁ 1 = 0 := by rw [h0]; rfl
  have hfalse : ∀ᵐ _x ∂μ₂, False := by
    filter_upwards [benchmarkTractionForce_one_ae t₁, ht₁ ▸ Lp.coeFn_zero ℝ 2 μ₂] with _ hx1 hx0
    have heq : 10 * Real.sin 1 = 0 := hx1.symm.trans hx0; linarith
  exact hfalse.exists.choose_spec
/-- Strict positivity $0 < \|\mathbf{f}_2\|$ of `benchmarkTractionForce`. -/
theorem norm_benchmarkTractionForce_pos : 0 < ‖benchmarkTractionForce‖ :=
  norm_pos_iff.mpr benchmarkTractionForce_ne_zero
/-- Riesz-represented applied force trajectory $\mathbf{f} \in C([0, 5]; V)$ on `unitDiskDomain`. -/
def benchmarkForceTrajectory :
    C(Icc (0 : ℝ) 5, ClampedDisplacementSpace zero_lt_two isBoundedLipschitzDomain_unitDiskDomain
      isConnected_unitDiskDomain measurableSet_unitDiskClampedArc unitDiskClampedArc_subset_frontier
      surfaceMeasure_unitDiskClampedArc_pos) :=
  forceTrajectory benchmarkBodyForce benchmarkTractionForce

/-- **Joint Intended-Domain Non-Vacuity and Solvability on the 2D Viscoelastic Benchmark**: on
`unitDiskDomain` with pairwise-disjoint positive-surface-measure boundary partition
$(\Gamma_1, \Gamma_2, \Gamma_3)$, nonzero yield limit `benchmarkYieldLimit`, and nonzero sinusoidal
traction `benchmarkTractionForce`, the continuous weak problems $\mathcal{P}_1^V$,
$\mathcal{P}_2^V$, $\mathcal{P}_3^V$ and the fully discrete schemes $\mathcal{P}_1^{Vh}$ and
$\mathcal{P}_1^{Oh}$ ($b = 10^4$ and $b = 0$) all admit unique solutions. -/
theorem existsUnique_benchmark_continuous_and_discrete_solutions :
    let hT5 : (0 : ℝ) ≤ 5 := by norm_num
    let V2 := ClampedDisplacementSpace zero_lt_two isBoundedLipschitzDomain_unitDiskDomain
      isConnected_unitDiskDomain measurableSet_unitDiskClampedArc unitDiskClampedArc_subset_frontier
      surfaceMeasure_unitDiskClampedArc_pos
    0 < ‖benchmarkYieldLimit‖ ∧ 0 < ‖benchmarkTractionForce‖ ∧
      (∃! u : C(Icc (0 : ℝ) 5, V2),
        IsDisplacementSolution hT5 benchmarkElasticityTensor benchmarkViscoelasticRelaxationTensor
          benchmarkYieldLimit benchmarkForceTrajectory u) ∧
      (∃! σ : C(Icc (0 : ℝ) 5, StressSpace unitDiskDomain),
        IsStressSolution hT5 isUniformlyEllipticTensor_benchmarkElasticityTensor
          benchmarkViscoelasticRelaxationTensor benchmarkYieldLimit benchmarkForceTrajectory σ) ∧
      (∃! ω : C(Icc (0 : ℝ) 5, StressSpace unitDiskDomain),
        IsStrainSolution hT5 benchmarkElasticityTensor benchmarkViscoelasticRelaxationTensor
          benchmarkYieldLimit benchmarkForceTrajectory ω) ∧
      ∀ {N : ℕ} (hN : 0 < N) (Vh : Submodule ℝ V2) [FiniteDimensional ℝ Vh],
        (∃! u_hk : Fin N → V2,
          IsDiscreteDisplacementSolution hT5 hN benchmarkElasticityTensor
            benchmarkViscoelasticRelaxationTensor benchmarkYieldLimit benchmarkForceTrajectory Vh
            u_hk) ∧
        (∃! u_hk : Fin N → V2,
          IsDiscreteOptimizationSolution hT5 hN benchmarkElasticityTensor 10000
            benchmarkYieldLimit benchmarkForceTrajectory Vh u_hk) ∧
        (∃! u_hk : Fin N → V2,
          IsDiscreteOptimizationSolution hT5 hN benchmarkElasticityTensor 0
            benchmarkYieldLimit benchmarkForceTrajectory Vh u_hk) := by
  intro hT5 V2
  have h𝒜 := isUniformlyEllipticTensor_benchmarkElasticityTensor
  have hF := benchmarkYieldLimit_nonneg
  obtain ⟨u₀, hu₀_vi, huniq⟩ := PaperLib.ContinuousMap.existsUnique_historyDependentVISol hT5
    (Set.univ_nonempty : (Set.univ : Set V2).Nonempty) isClosed_univ convex_univ
    (by norm_num : 0 < (10000 / (1 + 2 / 5) : ℝ))
    (mul_norm_sub_sq_le_inner_displacementElasticityOp h𝒜)
    (lipschitzWith_displacementElasticityOp benchmarkElasticityTensor)
    (isHistoryDependent_displacementRelaxationOp hT5 benchmarkViscoelasticRelaxationTensor)
    (convexOn_contactFunctional hF) (lowerSemicontinuous_contactFunctional benchmarkYieldLimit)
    benchmarkForceTrajectory
  have hu₀ : IsDisplacementSolution hT5 benchmarkElasticityTensor
      benchmarkViscoelasticRelaxationTensor benchmarkYieldLimit benchmarkForceTrajectory u₀ :=
    (isDisplacementSolution_iff _ _ _ _ _ _).mpr fun t v ↦ (hu₀_vi t).2 v trivial
  have hu_uniq (u' : C(Icc (0 : ℝ) 5, V2)) (hu' : IsDisplacementSolution hT5
      benchmarkElasticityTensor benchmarkViscoelasticRelaxationTensor benchmarkYieldLimit
      benchmarkForceTrajectory u') : u' = u₀ :=
    huniq u' fun t ↦ ⟨trivial, fun v _ ↦ (isDisplacementSolution_iff _ _ _ _ _ _).mp hu' t v⟩
  let ω₀ := strainTrajectory u₀
  have hω₀ := (isStrainSolution_strainTrajectory_iff_isDisplacementSolution h𝒜 hF _ u₀).mpr hu₀
  have hω_uniq (ω' : C(Icc (0 : ℝ) 5, StressSpace unitDiskDomain))
      (hω' : IsStrainSolution hT5 benchmarkElasticityTensor benchmarkViscoelasticRelaxationTensor
        benchmarkYieldLimit benchmarkForceTrajectory ω') : ω' = ω₀ := by
    rw [← strainTrajectory_strainLeftInverseTrajectory_of_isStrainSolution hω',
      hu_uniq _ (isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution hF hω')]
  let e := stressConstitutiveHomeomorph hT5 h𝒜 benchmarkViscoelasticRelaxationTensor
  have hσ_ex : ∃! σ : C(Icc (0 : ℝ) 5, StressSpace unitDiskDomain),
      IsStressSolution hT5 h𝒜 benchmarkViscoelasticRelaxationTensor benchmarkYieldLimit
        benchmarkForceTrajectory σ := by
    refine ⟨e ω₀, ?_, fun σ' hσ' ↦ ?_⟩
    · rw [stressConstitutiveHomeomorph_apply]
      exact (isStressSolution_stressConstitutiveMap_iff_isStrainSolution h𝒜 hF _ ω₀).mpr hω₀
    · rw [← e.apply_symm_apply σ', hω_uniq (e.symm σ') ?_]
      rw [stressConstitutiveHomeomorph_symm_apply]
      exact isStrainSolution_of_isStressSolution h𝒜 hσ'
  refine ⟨norm_benchmarkYieldLimit_pos, norm_benchmarkTractionForce_pos, ⟨u₀, hu₀, hu_uniq⟩,
    hσ_ex, ⟨ω₀, hω₀, hω_uniq⟩, fun {N} hN Vh _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact existsUnique_isDiscreteDisplacementSolution_constantScalar hT5 hN h𝒜 (by norm_num) hF _ Vh
  · exact existsUnique_isDiscreteOptimizationSolution hT5 hN h𝒜 (by norm_num) hF _ Vh
  · exact existsUnique_isDiscreteOptimizationSolution hT5 hN h𝒜 le_rfl hF _ Vh
end TwoDimensionalBenchmark
end Papers.arxiv_2309_04356
end
