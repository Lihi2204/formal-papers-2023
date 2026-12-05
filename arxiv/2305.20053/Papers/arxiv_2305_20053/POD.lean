module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedPod
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2305_20053.ReducedBasis

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Proper Orthogonal Decomposition (POD), Spectral Truncation, and Optimality

Formalizes the weighted POD covariance eigenvalue problem, spectral truncation error, Ky Fan /
Hilbert--Schmidt optimality, and weighted snapshot SVD equivalence in Section 3.3
(`sections/neural_operators.tex`, lines 268--299) of Luo, O'Leary-Roseberry, Chen, and Ghattas
(`arXiv:2305.20053v1`) under standard Lean axioms:
* Truncated POD basis (`podTruncBasis`, `isWeightedOrthonormal_podTruncBasis`,
  `norm_sub_rbProjectorCLM_podTruncBasis_sq`).
* State covariance matrix (`stateCovMatrix`, `stateCovMatrix_isSymm`, `stateCovMatrix_posSemidef`)
  and the $M_u$-weighted POD eigenvalue problem (`IsWeightedPODEigenpair`).
* Spectral existence of an ordered $M_u$-orthonormal POD eigenbasis
  (`exists_ordered_weightedPODEigenbasis`).
* Exact covariance second-moment identity (`integral_inner_mul_inner_eq_cov`), modal variance and
  orthogonality (`integral_inner_sq_eq_eigenvalue`, `integral_inner_mul_inner_of_ne_eq_zero`),
  and exact POD truncation error (`integral_pod_truncation_error_sq`).
* Ky Fan / Hilbert--Schmidt optimality among all $M_u$-orthonormal rank-$r_U$ bases
  (`pod_truncation_error_optimal`, `integral_pod_truncation_error_le`).
* Weighted snapshot POD via SVD of $M_u^{1/2} U$ (`weightedSnapshotPOD_eigenpair`,
  `weightedSnapshotPOD_of_compactSVD`, `exists_weightedSnapshotPOD_svd`).
* Concrete non-degenerate optimality witness (`pod_weighted_optimality_witness`).
-/

public section

namespace Papers.arxiv_2305_20053

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Truncated $M_u$-Orthonormal POD Basis -/

section TruncatedBasis
variable {d_U r_U : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
  (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (hr : r_U ≤ d_U)
/-- Rank-`r_U` POD basis matrix formed from the first `r_U` modes of `ϕ`. -/
noncomputable abbrev podTruncBasis : Matrix (Fin d_U) (Fin r_U) ℝ :=
  Matrix.weightedPodTruncMatrix M_u ϕ hr
/-- Entry formula for `podTruncBasis M_u ϕ hr`. -/
@[grind =] theorem podTruncBasis_apply (i : Fin d_U) (j : Fin r_U) :
    podTruncBasis M_u ϕ hr i j = Matrix.ofWeightedEuclidean (ϕ (Fin.castLE hr j)) i :=
  Matrix.weightedPodTruncMatrix_apply M_u ϕ hr i j
/-- The truncated POD basis matrix `podTruncBasis M_u ϕ hr` is `M_u`-orthonormal. -/
theorem isWeightedOrthonormal_podTruncBasis :
    IsWeightedOrthonormal M_u (podTruncBasis M_u ϕ hr) :=
  Matrix.isQOrthonormal_weightedPodTruncMatrix M_u ϕ hr
/-- Pointwise Parseval POD truncation identity for squared projection error onto `podTruncBasis`. -/
theorem norm_sub_rbProjectorCLM_podTruncBasis_sq (w : Matrix.WeightedEuclidean M_u) :
    ‖w - rbProjectorCLM M_u (podTruncBasis M_u ϕ hr) w‖ ^ 2 =
      ∑ i : Fin d_U with r_U ≤ i.1, ⟪ϕ i, w⟫_ℝ ^ 2 := by
  have hproj : rbProjectorCLM M_u (podTruncBasis M_u ϕ hr) w =
      Matrix.toWeightedEuclidean
        (Matrix.qOrthProj M_u (podTruncBasis M_u ϕ hr) *ᵥ Matrix.ofWeightedEuclidean w) := by
    rw [Matrix.weightedEuclidean_ext_iff, ofWeightedEuclidean_rbProjectorCLM,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
  rw [hproj]
  exact Matrix.norm_sub_qOrthProj_weightedPodTruncMatrix_sq M_u ϕ hr w
end TruncatedBasis

/-! ### 2. State Covariance Matrix and Weighted POD Eigenvalue Problem -/

section StateCov
variable {X : Type*} [MeasurableSpace X] {d_U : ℕ} {M_u : Matrix (Fin d_U) (Fin d_U) ℝ}
  (ν_x : Measure X) (u_rv : X → Matrix.WeightedEuclidean M_u)
  (u_bar : Matrix.WeightedEuclidean M_u)
/-- State covariance matrix `C_u = E[(u - ū)(u - ū)ᵀ]` in coordinate form. -/
noncomputable def stateCovMatrix : Matrix (Fin d_U) (Fin d_U) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
      Matrix.ofWeightedEuclidean (u_rv x - u_bar) j ∂ν_x
/-- Entry formula for `stateCovMatrix`. -/
@[simp, grind =] theorem stateCovMatrix_apply (i j : Fin d_U) :
    stateCovMatrix ν_x u_rv u_bar i j =
      ∫ x, Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j ∂ν_x := by rfl
/-- The state covariance matrix is symmetric. -/
theorem stateCovMatrix_isSymm : (stateCovMatrix ν_x u_rv u_bar).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, stateCovMatrix_apply]
  congr 1; ext x; exact mul_comm _ _
/-- The state covariance matrix is Hermitian. -/
theorem stateCovMatrix_isHermitian : (stateCovMatrix ν_x u_rv u_bar).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact stateCovMatrix_isSymm ν_x u_rv u_bar
/-- The state covariance matrix is positive semidefinite under componentwise product
integrability. -/
theorem stateCovMatrix_posSemidef
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x) :
    (stateCovMatrix ν_x u_rv u_bar).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨stateCovMatrix_isHermitian ν_x u_rv u_bar, fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ (stateCovMatrix ν_x u_rv u_bar *ᵥ v) =
      ∫ x, (∑ i : Fin d_U, v i * Matrix.ofWeightedEuclidean (u_rv x - u_bar) i) ^ 2 ∂ν_x := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, stateCovMatrix_apply]
    have hmul : ∀ i : Fin d_U,
        v i * ∑ j : Fin d_U, (∫ x, Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
            Matrix.ofWeightedEuclidean (u_rv x - u_bar) j ∂ν_x) * v j =
          ∑ j : Fin d_U, ∫ x, (v i * Matrix.ofWeightedEuclidean (u_rv x - u_bar) i) *
            (v j * Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ∂ν_x := fun i ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]; congr 1; ext x; ring
    have hint_ij : ∀ i j : Fin d_U,
        Integrable (fun x ↦ (v i * Matrix.ofWeightedEuclidean (u_rv x - u_bar) i) *
          (v j * Matrix.ofWeightedEuclidean (u_rv x - u_bar) j)) ν_x := fun i j ↦
      ((hint i j).const_mul (v i * v j)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp_rw [hmul, ← integral_finsetSum _ fun j _ ↦ hint_ij _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    congr 1; ext x; rw [sq, Finset.sum_mul_sum]
  rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _
end StateCov
/-- Predicate asserting that `(ϕ, lam)` solves the $M_u$-weighted POD eigenvalue problem
`C_u M_u ϕ_i = λ_i ϕ_i`. -/
abbrev IsWeightedPODEigenpair {d_U : ℕ} (M_u C_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u))
    (lam : Fin d_U → ℝ) : Prop :=
  Matrix.IsWeightedPodEigenpair M_u C_u ϕ lam
/-- Characterization of `IsWeightedPODEigenpair`. -/
@[grind =] theorem isWeightedPODEigenpair_iff {d_U : ℕ}
    (M_u C_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ) :
    IsWeightedPODEigenpair M_u C_u ϕ lam ↔
      ∀ i : Fin d_U,
        (C_u * M_u) *ᵥ Matrix.ofWeightedEuclidean (ϕ i) =
          lam i • Matrix.ofWeightedEuclidean (ϕ i) :=
  Matrix.isWeightedPodEigenpair_iff M_u C_u ϕ lam

/-! ### 3. Spectral Existence of an Ordered $M_u$-Orthonormal POD Eigenbasis -/

/-- Spectral existence of an $M_u$-orthonormal POD eigenbasis with nonincreasing nonnegative
eigenvalues for any positive semidefinite covariance matrix `C_u`. -/
theorem exists_ordered_weightedPODEigenbasis {d_U : ℕ}
    (M_u C_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (hC : C_u.PosSemidef) :
    ∃ (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ),
      Antitone lam ∧ (∀ i : Fin d_U, 0 ≤ lam i) ∧ IsWeightedPODEigenpair M_u C_u ϕ lam :=
  Matrix.exists_ordered_weightedPodEigenbasis M_u C_u hC

/-! ### 4. Covariance Second-Moment Identity and Exact POD Truncation Error -/

section MomentsAndOptimality
variable {X : Type*} [MeasurableSpace X] {d_U r_U : ℕ}
  (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
  (ν_x : Measure X) (u_rv : X → Matrix.WeightedEuclidean M_u)
  (u_bar : Matrix.WeightedEuclidean M_u)

private lemma inner_weightedEuclidean_eq_mulVec_dot (v y : Matrix.WeightedEuclidean M_u) :
    ⟪v, y⟫_ℝ = (M_u *ᵥ Matrix.ofWeightedEuclidean v) ⬝ᵥ Matrix.ofWeightedEuclidean y := by
  have hMu : M_uᵀ = M_u := by have hM : M_u.PosDef := Fact.out; simpa using hM.isHermitian.eq
  rw [Matrix.inner_weightedEuclidean_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hMu]
private lemma inner_mul_inner_eq_sum (v w y : Matrix.WeightedEuclidean M_u) :
    ⟪v, y⟫_ℝ * ⟪w, y⟫_ℝ = ∑ i : Fin d_U, ∑ j : Fin d_U,
      ((M_u *ᵥ Matrix.ofWeightedEuclidean v) i * (M_u *ᵥ Matrix.ofWeightedEuclidean w) j) *
        (Matrix.ofWeightedEuclidean y i * Matrix.ofWeightedEuclidean y j) := by
  rw [inner_weightedEuclidean_eq_mulVec_dot, inner_weightedEuclidean_eq_mulVec_dot,
    dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integrable_inner_mul_inner
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (v w : Matrix.WeightedEuclidean M_u) :
    Integrable (fun x ↦ ⟪v, u_rv x - u_bar⟫_ℝ * ⟪w, u_rv x - u_bar⟫_ℝ) ν_x := by
  simp_rw [inner_mul_inner_eq_sum M_u v w]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _
/-- Covariance second-moment identity relating modal cross-moments to `stateCovMatrix`. -/
theorem integral_inner_mul_inner_eq_cov
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (v w : Matrix.WeightedEuclidean M_u) :
    ∫ x, ⟪v, u_rv x - u_bar⟫_ℝ * ⟪w, u_rv x - u_bar⟫_ℝ ∂ν_x =
      Matrix.ofWeightedEuclidean v ⬝ᵥ
        ((M_u * stateCovMatrix ν_x u_rv u_bar * M_u) *ᵥ Matrix.ofWeightedEuclidean w) := by
  set a := M_u *ᵥ Matrix.ofWeightedEuclidean v; set b := M_u *ᵥ Matrix.ofWeightedEuclidean w
  have hMu : M_uᵀ = M_u := by have hM : M_u.PosDef := Fact.out; simpa using hM.isHermitian.eq
  simp_rw [inner_mul_inner_eq_sum M_u v w]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (a i * b j)]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _, integral_const_mul]
  have hcov : ∑ i : Fin d_U, ∑ j : Fin d_U,
      (a i * b j) * (∫ x, Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j ∂ν_x) =
      a ⬝ᵥ (stateCovMatrix ν_x u_rv u_bar *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, stateCovMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcov]
  calc a ⬝ᵥ (stateCovMatrix ν_x u_rv u_bar *ᵥ b)
      = ((stateCovMatrix ν_x u_rv u_bar *ᵥ b) ᵥ* M_u) ⬝ᵥ Matrix.ofWeightedEuclidean v := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    _ = (M_u *ᵥ (stateCovMatrix ν_x u_rv u_bar *ᵥ b)) ⬝ᵥ Matrix.ofWeightedEuclidean v := by
          rw [← Matrix.mulVec_transpose, hMu]
    _ = Matrix.ofWeightedEuclidean v ⬝ᵥ
          ((M_u * stateCovMatrix ν_x u_rv u_bar * M_u) *ᵥ Matrix.ofWeightedEuclidean w) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
/-- Each POD mode's expected squared projection coefficient equals its eigenvalue `lam i`. -/
theorem integral_inner_sq_eq_eigenvalue
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ)
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (hpod : IsWeightedPODEigenpair M_u (stateCovMatrix ν_x u_rv u_bar) ϕ lam) (i : Fin d_U) :
    ∫ x, ⟪ϕ i, u_rv x - u_bar⟫_ℝ ^ 2 ∂ν_x = lam i := by
  simp_rw [sq]; rw [integral_inner_mul_inner_eq_cov M_u ν_x u_rv u_bar hint (ϕ i) (ϕ i)]
  rw [Matrix.mul_assoc M_u, ← Matrix.mulVec_mulVec, (isWeightedPODEigenpair_iff _ _ _ _).mp hpod i,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← Matrix.inner_weightedEuclidean_apply,
    real_inner_self_eq_norm_sq, ϕ.orthonormal.1 i, one_pow, mul_one]
/-- Distinct POD modes have uncorrelated projection coefficients under `ν_x`. -/
theorem integral_inner_mul_inner_of_ne_eq_zero
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ)
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (hpod : IsWeightedPODEigenpair M_u (stateCovMatrix ν_x u_rv u_bar) ϕ lam)
    {i k : Fin d_U} (hne : i ≠ k) :
    ∫ x, ⟪ϕ i, u_rv x - u_bar⟫_ℝ * ⟪ϕ k, u_rv x - u_bar⟫_ℝ ∂ν_x = 0 := by
  rw [integral_inner_mul_inner_eq_cov M_u ν_x u_rv u_bar hint (ϕ i) (ϕ k)]
  rw [Matrix.mul_assoc M_u, ← Matrix.mulVec_mulVec, (isWeightedPODEigenpair_iff _ _ _ _).mp hpod k,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← Matrix.inner_weightedEuclidean_apply,
    ϕ.orthonormal.2 hne, mul_zero]
/-- Expected squared POD truncation error equals the trailing eigenvalue sum `∑_{r_U ≤ i} λ_i`,
derived directly from the covariance eigenvalue problem `IsWeightedPODEigenpair`. -/
theorem integral_pod_truncation_error_sq
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ)
    (hr : r_U ≤ d_U)
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (hpod : IsWeightedPODEigenpair M_u (stateCovMatrix ν_x u_rv u_bar) ϕ lam) :
    ∫ x, ‖(u_rv x - u_bar) -
        rbProjectorCLM M_u (podTruncBasis M_u ϕ hr) (u_rv x - u_bar)‖ ^ 2 ∂ν_x =
      ∑ i : Fin d_U with r_U ≤ i.1, lam i := by
  simp_rw [norm_sub_rbProjectorCLM_podTruncBasis_sq M_u ϕ hr]
  have hint_sq : ∀ i : Fin d_U, Integrable (fun x ↦ ⟪ϕ i, u_rv x - u_bar⟫_ℝ ^ 2) ν_x := fun i ↦ by
    simpa only [sq] using integrable_inner_mul_inner M_u ν_x u_rv u_bar hint (ϕ i) (ϕ i)
  rw [integral_finsetSum _ fun i _ ↦ hint_sq i]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_inner_sq_eq_eigenvalue M_u ν_x u_rv u_bar ϕ lam hint hpod i

/-! ### 5. Ky Fan / Hilbert--Schmidt POD Optimality Theorem -/

/-- Ky Fan / Hilbert--Schmidt optimality of POD: for any $M_u$-orthonormal rank-`r_U` basis `Ψ_u`,
the expected squared projection error is at least the trailing POD eigenvalue sum
`∑_{r_U ≤ i} λ_i`. -/
theorem pod_truncation_error_optimal
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ)
    (hr : r_U ≤ d_U)
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (hpod : IsWeightedPODEigenpair M_u (stateCovMatrix ν_x u_rv u_bar) ϕ lam)
    (hanti : Antitone lam)
    {Ψ_u : Matrix (Fin d_U) (Fin r_U) ℝ} (hΨ : IsWeightedOrthonormal M_u Ψ_u) :
    ∑ i : Fin d_U with r_U ≤ i.1, lam i ≤
      ∫ x, ‖(u_rv x - u_bar) - rbProjectorCLM M_u Ψ_u (u_rv x - u_bar)‖ ^ 2 ∂ν_x := by
  have hproj : ∀ w : Matrix.WeightedEuclidean M_u,
      rbProjectorCLM M_u Ψ_u w =
        Matrix.toWeightedEuclidean (Matrix.qOrthProj M_u Ψ_u *ᵥ Matrix.ofWeightedEuclidean w) :=
    fun w ↦ by
      rw [Matrix.weightedEuclidean_ext_iff, ofWeightedEuclidean_rbProjectorCLM,
        Matrix.ofWeightedEuclidean_toWeightedEuclidean]
  simp_rw [hproj]
  exact Matrix.weightedPod_kyFan_optimal M_u ν_x u_rv u_bar ϕ lam hr hint hpod hanti hΨ
/-- Direct optimality comparison: the truncated POD basis achieves expected squared projection error
less than or equal to any other $M_u$-orthonormal rank-`r_U` basis `Ψ_u`. -/
theorem integral_pod_truncation_error_le
    (ϕ : OrthonormalBasis (Fin d_U) ℝ (Matrix.WeightedEuclidean M_u)) (lam : Fin d_U → ℝ)
    (hr : r_U ≤ d_U)
    (hint : ∀ i j : Fin d_U,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - u_bar) i *
        Matrix.ofWeightedEuclidean (u_rv x - u_bar) j) ν_x)
    (hpod : IsWeightedPODEigenpair M_u (stateCovMatrix ν_x u_rv u_bar) ϕ lam)
    (hanti : Antitone lam)
    {Ψ_u : Matrix (Fin d_U) (Fin r_U) ℝ} (hΨ : IsWeightedOrthonormal M_u Ψ_u) :
    ∫ x, ‖(u_rv x - u_bar) -
        rbProjectorCLM M_u (podTruncBasis M_u ϕ hr) (u_rv x - u_bar)‖ ^ 2 ∂ν_x ≤
      ∫ x, ‖(u_rv x - u_bar) - rbProjectorCLM M_u Ψ_u (u_rv x - u_bar)‖ ^ 2 ∂ν_x := by
  rw [integral_pod_truncation_error_sq M_u ν_x u_rv u_bar ϕ lam hr hint hpod]
  exact pod_truncation_error_optimal M_u ν_x u_rv u_bar ϕ lam hr hint hpod hanti hΨ
end MomentsAndOptimality

/-! ### 6. Weighted Snapshot POD via SVD of $M_u^{1/2} U$ -/

/-- Equivalence between left singular vectors `V` of the weighted snapshot matrix `M_u^{1/2} U`
and $M_u$-orthonormal eigenvectors `Φ = M_u^{-1/2} V` of `U Uᵀ M_u`. -/
theorem weightedSnapshotPOD_eigenpair {d_U N r_U : ℕ}
    {M_u : Matrix (Fin d_U) (Fin d_U) ℝ} (hM : M_u.PosDef)
    (U_snap : Matrix (Fin d_U) (Fin N) ℝ) {V : Matrix (Fin d_U) (Fin r_U) ℝ}
    (hV : Vᵀ * V = 1) (σ_sq : Fin r_U → ℝ)
    (hV_eig : ∀ j : Fin r_U,
      ((CFC.sqrt M_u * U_snap) * (CFC.sqrt M_u * U_snap)ᵀ) *ᵥ (fun i ↦ V i j) =
        σ_sq j • (fun i ↦ V i j)) :
    IsWeightedOrthonormal M_u (hM.invSqrt * V) ∧
      ∀ j : Fin r_U,
        (U_snap * U_snapᵀ * M_u) *ᵥ (fun i ↦ (hM.invSqrt * V) i j) =
          σ_sq j • (fun i ↦ (hM.invSqrt * V) i j) := by
  refine ⟨isWeightedOrthonormal_invSqrt_mul hM hV, fun j ↦ ?_⟩
  have hcol : (fun i ↦ (hM.invSqrt * V) i j) = hM.invSqrt *ᵥ (fun i ↦ V i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsymm : (CFC.sqrt M_u)ᵀ = CFC.sqrt M_u := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_u)).isHermitian.eq
  have hmat : (U_snap * U_snapᵀ * M_u) * hM.invSqrt =
      hM.invSqrt * ((CFC.sqrt M_u * U_snap) * (CFC.sqrt M_u * U_snap)ᵀ) := by
    calc (U_snap * U_snapᵀ * M_u) * hM.invSqrt
        = U_snap * U_snapᵀ * (CFC.sqrt M_u * (CFC.sqrt M_u)ᵀ) * hM.invSqrt := by
            rw [hM.posSemidef.sqrt_mul_transpose_sqrt]
      _ = U_snap * U_snapᵀ * CFC.sqrt M_u * (CFC.sqrt M_u * hM.invSqrt) := by
            rw [hsymm]; simp only [Matrix.mul_assoc]
      _ = (hM.invSqrt * CFC.sqrt M_u) * (U_snap * U_snapᵀ * CFC.sqrt M_u) := by
            rw [hM.sqrt_mul_invSqrt, Matrix.mul_one, hM.invSqrt_mul_sqrt, Matrix.one_mul]
      _ = hM.invSqrt * ((CFC.sqrt M_u * U_snap) * (CFC.sqrt M_u * U_snap)ᵀ) := by
            rw [Matrix.transpose_mul, hsymm]; simp only [Matrix.mul_assoc]
  rw [hcol, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, hV_eig j, Matrix.mulVec_smul]

/-- Any compact SVD `D` of the weighted snapshot matrix `CFC.sqrt M_u * U_snap` yields an
$M_u$-orthonormal matrix `hM.invSqrt * D.U` whose columns are eigenvectors of
`U_snap * U_snapᵀ * M_u` with eigenvalues `D.s j ^ 2`. -/
theorem weightedSnapshotPOD_of_compactSVD {d_U N r_U : ℕ}
    {M_u : Matrix (Fin d_U) (Fin d_U) ℝ} (hM : M_u.PosDef)
    {U_snap : Matrix (Fin d_U) (Fin N) ℝ} {D : Matrix.CompactSVD d_U N r_U}
    (hD : D.IsCompactSVD (CFC.sqrt M_u * U_snap)) :
    IsWeightedOrthonormal M_u (hM.invSqrt * D.U) ∧
      ∀ j : Fin r_U,
        (U_snap * U_snapᵀ * M_u) *ᵥ (fun i ↦ (hM.invSqrt * D.U) i j) =
          (D.s j ^ 2) • (fun i ↦ (hM.invSqrt * D.U) i j) :=
  Matrix.weightedSnapshotPod_of_compactSVD hM hD

/-- Existence of an ordered $M_u$-orthonormal snapshot POD basis `Φ` and nonincreasing nonnegative
singular values `σ` from the thin SVD of `CFC.sqrt M_u * U_snap`. -/
theorem exists_weightedSnapshotPOD_svd {d_U N : ℕ}
    {M_u : Matrix (Fin d_U) (Fin d_U) ℝ} (hM : M_u.PosDef)
    (U_snap : Matrix (Fin d_U) (Fin N) ℝ) :
    ∃ (Φ : Matrix (Fin d_U) (Fin (min d_U N)) ℝ) (σ : Fin (min d_U N) → ℝ),
      Antitone σ ∧ (∀ j, 0 ≤ σ j) ∧ IsWeightedOrthonormal M_u Φ ∧
        ∀ j : Fin (min d_U N),
          (U_snap * U_snapᵀ * M_u) *ᵥ (fun i ↦ Φ i j) = (σ j ^ 2) • (fun i ↦ Φ i j) :=
  Matrix.exists_weightedSnapshotPod_svd hM U_snap

/-! ### 7. Concrete Non-Degenerate Non-Vacuity Witness -/

/-- Concrete 3D weighted POD witness (`d_U = 3, r_U = 2`, `M_u = diag(2, 1, 1)`) with strictly
distinct positive eigenvalues `18 > 4 > 1 > 0`, verifying spectral existence, exact trailing
eigenvalue truncation error `= 1`, and strict optimality over a non-optimal $M_u$-orthonormal
rank-2 basis. -/
theorem pod_weighted_optimality_witness :
    let M_u : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 1, 1]
    ∃ (hM : M_u.PosDef),
      let _ : Fact M_u.PosDef := ⟨hM⟩
      ∃ (u_rv : Fin 3 → Matrix.WeightedEuclidean M_u)
        (ϕ : OrthonormalBasis (Fin 3) ℝ (Matrix.WeightedEuclidean M_u))
        (lam : Fin 3 → ℝ)
        (Ψ_u : Matrix (Fin 3) (Fin 2) ℝ),
        (stateCovMatrix Measure.count u_rv 0).PosSemidef ∧
        Antitone lam ∧ 0 < lam 2 ∧ lam 2 < lam 1 ∧ lam 1 < lam 0 ∧
        IsWeightedPODEigenpair M_u (stateCovMatrix Measure.count u_rv 0) ϕ lam ∧
        IsWeightedOrthonormal M_u Ψ_u ∧
        (∀ (ϕ_s : OrthonormalBasis (Fin 3) ℝ (Matrix.WeightedEuclidean M_u))
          (lam_s : Fin 3 → ℝ), Antitone lam_s →
          IsWeightedPODEigenpair M_u (stateCovMatrix Measure.count u_rv 0) ϕ_s lam_s →
          ∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u
            (podTruncBasis M_u ϕ_s (by decide : 2 ≤ 3)) (u_rv x - 0)‖ ^ 2 ∂Measure.count =
            lam 2) ∧
        (∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u
            (podTruncBasis M_u ϕ (by decide : 2 ≤ 3)) (u_rv x - 0)‖ ^ 2 ∂Measure.count = lam 2) ∧
        (∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u
            (podTruncBasis M_u ϕ (by decide : 2 ≤ 3)) (u_rv x - 0)‖ ^ 2 ∂Measure.count <
          ∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u Ψ_u (u_rv x - 0)‖ ^ 2 ∂Measure.count) := by
  let M_u : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 1, 1]
  have hM : M_u.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let _ : Fact M_u.PosDef := ⟨hM⟩
  have hcount : ∀ x : Fin 3, (Measure.count : Measure (Fin 3)).real {x} = 1 := fun x ↦ by
    simp [Measure.real_def]
  let c : Fin 3 → ℝ := ![3, 2, 1]
  let u_rv : Fin 3 → Matrix.WeightedEuclidean M_u :=
    fun k ↦ Matrix.toWeightedEuclidean fun i ↦ if i = k then c k else 0
  have hint : ∀ i j : Fin 3,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u_rv x - 0) i *
        Matrix.ofWeightedEuclidean (u_rv x - 0) j) Measure.count := fun _ _ ↦ Integrable.of_finite
  have hcov : stateCovMatrix Measure.count u_rv 0 = Matrix.diagonal ![(9 : ℝ), 4, 1] := by
    ext i j; rw [stateCovMatrix_apply, integral_fintype (hint i j)]
    simp only [hcount, one_smul, sub_zero, u_rv, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    fin_cases i <;> fin_cases j <;> simp [c, Matrix.diagonal] <;> norm_num
  have hcov_psd := stateCovMatrix_posSemidef Measure.count u_rv 0 hint
  have h2 : (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) = 1 := by
    rw [show (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) = 2 / (Real.sqrt 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let scale : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1, 1]
  let vecs : Fin 3 → Matrix.WeightedEuclidean M_u :=
    fun k ↦ Matrix.toWeightedEuclidean fun i ↦ if i = k then scale k else 0
  have hortho : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]; intro j k; rw [Matrix.inner_weightedEuclidean_apply]
    simp only [vecs, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    simp only [dotProduct, Matrix.mulVec, M_u, Matrix.diagonal, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [scale, h2]
  have hdim : Module.finrank ℝ (Matrix.WeightedEuclidean M_u) = Fintype.card (Fin 3) := by
    rw [(Matrix.weightedEuclideanEquivLp M_u).symm.toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let ϕ : OrthonormalBasis (Fin 3) ℝ (Matrix.WeightedEuclidean M_u) :=
    OrthonormalBasis.mk hortho
      (hortho.linearIndependent.span_eq_top_of_card_eq_finrank hdim.symm).ge
  let lam : Fin 3 → ℝ := ![18, 4, 1]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam]; norm_num
  have hpod : IsWeightedPODEigenpair M_u (stateCovMatrix Measure.count u_rv 0) ϕ lam :=
    (isWeightedPODEigenpair_iff _ _ _ _).mpr fun k ↦ by
    have hϕk : Matrix.ofWeightedEuclidean (ϕ k) = fun i ↦ if i = k then scale k else 0 := by
      simp only [ϕ, OrthonormalBasis.coe_mk, vecs, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    rw [hϕk, hcov]; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, M_u, Matrix.diagonal, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> simp [lam, scale]; ring
  have htrunc :
      ∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u
          (podTruncBasis M_u ϕ (by decide : 2 ≤ 3)) (u_rv x - 0)‖ ^ 2 ∂Measure.count = lam 2 := by
    rw [integral_pod_truncation_error_sq M_u Measure.count u_rv 0 ϕ lam (by decide) hint hpod,
      Finset.sum_filter, Fin.sum_univ_three]; norm_num [lam]
  have hall_opt :
      ∀ (ϕ_s : OrthonormalBasis (Fin 3) ℝ (Matrix.WeightedEuclidean M_u)) (lam_s : Fin 3 → ℝ),
        Antitone lam_s →
        IsWeightedPODEigenpair M_u (stateCovMatrix Measure.count u_rv 0) ϕ_s lam_s →
        ∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u
          (podTruncBasis M_u ϕ_s (by decide : 2 ≤ 3)) (u_rv x - 0)‖ ^ 2 ∂Measure.count =
          lam 2 := fun ϕ_s lam_s hanti_s hpod_s ↦
    le_antisymm
      (htrunc ▸ integral_pod_truncation_error_le M_u Measure.count u_rv 0 ϕ_s lam_s (by decide)
        hint hpod_s hanti_s (isWeightedOrthonormal_podTruncBasis M_u ϕ (by decide : 2 ≤ 3)))
      (htrunc ▸ integral_pod_truncation_error_le M_u Measure.count u_rv 0 ϕ lam (by decide)
        hint hpod hanti (isWeightedOrthonormal_podTruncBasis M_u ϕ_s (by decide : 2 ≤ 3)))
  let Ψ_u : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  have hΨ : IsWeightedOrthonormal M_u Ψ_u := by
    rw [isWeightedOrthonormal_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ_u, M_u, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three]
  have hproj : ∀ k : Fin 3, Matrix.ofWeightedEuclidean (rbProjectorCLM M_u Ψ_u (u_rv k)) =
      fun i ↦ if k ≠ 0 ∧ i = k then c k else 0 := fun k ↦ by
    rw [rbProjectorCLM_apply, ofWeightedEuclidean_rbDecodeCLM, ofLp_rbEncodeCLM]
    simp only [u_rv, Matrix.ofWeightedEuclidean_toWeightedEuclidean]; ext i
    fin_cases k <;> fin_cases i <;>
      simp [Ψ_u, M_u, c, Matrix.mulVec, dotProduct, Matrix.diagonal, Fin.sum_univ_two]
  have hnonopt :
      ∫ x, ‖(u_rv x - 0) - rbProjectorCLM M_u Ψ_u (u_rv x - 0)‖ ^ 2 ∂Measure.count = 18 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hcount, one_smul, sub_zero, Fin.sum_univ_three,
      Matrix.norm_sq_weightedEuclidean_apply, map_sub, hproj, u_rv,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    simp [M_u, c, Matrix.mulVec, dotProduct, Matrix.diagonal]; norm_num
  refine ⟨hM, u_rv, ϕ, lam, Ψ_u, hcov_psd, hanti, by norm_num [lam], by norm_num [lam],
    by norm_num [lam], hpod, hΨ, hall_opt, htrunc, by rw [htrunc, hnonopt]; norm_num [lam]⟩

end Papers.arxiv_2305_20053
