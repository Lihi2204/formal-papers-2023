module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Preliminaries for iDDGT (`arXiv:2309.06330`)

Hilbert-space stacked carriers, singular-value bounds between the horizontal block matrix
`A = [A_0, ..., A_{n-1}]` and the block-diagonal operator `boldA = diag(A_0, ..., A_{n-1})`,
the strong-convexity gradient lower bound (`convex_property`), consensus-averaging norm
contractions (`average`), and the directed primitive doubly stochastic mixing contraction
(`eq:sigma`, `consensus`).

## Main declarations

* `StackedX`, `StackedZ`, `localCLM`, `globalCouplingCLM`, `blockDiagCLM`, `colSpace`,
  `replicateZ`, `sigmaMaxA`, `sigmaMinA`, `sigmaMaxBoldA`, `sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA`,
  `sigmaMinA_mul_norm_le_adjoint`.
* `convex_property`, `average_vec`, `average_frobenius`, `average_spectral`.
* `IsValidMixingMatrix`, `consensusCoeff`, `consensusCoeff_mem_Ico`, `consensusCoeff_mem_Ioo`,
  `eq_sigma_open_interval_counterexample`, `consensus`, `consensus_lifted`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Canonical Stacked Carriers and Coupling Operators -/

section StackedCarriers

/-- Agent-stacked Euclidean primal space `ℝ^{∑ i, d_i}` realized as `PiLp 2`. -/
abbrev StackedX {n : ℕ} (d : Fin n → ℕ) : Type :=
  PiLp 2 fun i : Fin n ↦ EuclideanSpace ℝ (Fin (d i))

/-- Agent-stacked Euclidean dual/tracker space `ℝ^{np}` realized as `PiLp 2`. -/
abbrev StackedZ (n p : ℕ) : Type :=
  PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin p)

/-- Local continuous linear operator `A_i : ℝ^{d_i} →L[ℝ] ℝ^p` from matrix `A i`. -/
def localCLM {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (d i)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap (A i).toEuclideanLin

@[simp]
theorem localCLM_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (d i))) :
    localCLM A i x = (A i).toEuclideanLin x := by
  unfold localCLM; rfl

/-- Global coupling operator `A : StackedX d →L[ℝ] EuclideanSpace ℝ (Fin p)` given by
`x ↦ ∑ i, A_i x_i`. -/
def globalCouplingCLM {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    StackedX d →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin n, localCLM A i (x i)
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp]
theorem globalCouplingCLM_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) :
    globalCouplingCLM A x = ∑ i : Fin n, localCLM A i (x i) := by
  unfold globalCouplingCLM; rfl

theorem globalCouplingCLM_adjoint_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (v : EuclideanSpace ℝ (Fin p))
    (i : Fin n) :
    ((globalCouplingCLM A).adjoint v) i = (localCLM A i).adjoint v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  let e : StackedX d := WithLp.toLp 2 fun j : Fin n ↦ if h : j = i then h ▸ u else 0
  have he_eq : e i = u := by simp [e]
  have he_ne : ∀ j : Fin n, j ≠ i → e j = 0 := fun j hj ↦ by simp [e, hj]
  have h1 : ⟪((globalCouplingCLM A).adjoint v) i, u⟫_ℝ =
      ⟪(globalCouplingCLM A).adjoint v, e⟫_ℝ := by
    conv_rhs => rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · rw [he_eq]
    · intro j _ hji; rw [he_ne j hji, inner_zero_right]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : ⟪(globalCouplingCLM A).adjoint v, e⟫_ℝ = ⟪v, globalCouplingCLM A e⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (globalCouplingCLM A) e v
  have h3 : globalCouplingCLM A e = localCLM A i u := by
    rw [globalCouplingCLM_apply, Finset.sum_eq_single i]
    · rw [he_eq]
    · intro j _ hji; rw [he_ne j hji, map_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, h3, ContinuousLinearMap.adjoint_inner_left]

/-- Block-diagonal operator `boldA = diag(A_0, ..., A_{n-1}) : StackedX d →L[ℝ] StackedZ n p`. -/
def blockDiagCLM {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    StackedX d →L[ℝ] StackedZ n p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ localCLM A i (x i)
      map_add' := fun x y ↦ by ext i k; simp [map_add]
      map_smul' := fun c x ↦ by ext i k; simp [map_smul] }

@[simp]
theorem blockDiagCLM_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) (i : Fin n) :
    blockDiagCLM A x i = localCLM A i (x i) := by
  unfold blockDiagCLM; rfl

theorem blockDiagCLM_adjoint_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (z : StackedZ n p) (i : Fin n) :
    ((blockDiagCLM A).adjoint z) i = (localCLM A i).adjoint (z i) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  let e : StackedX d := WithLp.toLp 2 fun j : Fin n ↦ if h : j = i then h ▸ u else 0
  have he_eq : e i = u := by simp [e]
  have he_ne : ∀ j : Fin n, j ≠ i → e j = 0 := fun j hj ↦ by simp [e, hj]
  have h1 : ⟪((blockDiagCLM A).adjoint z) i, u⟫_ℝ =
      ⟪(blockDiagCLM A).adjoint z, e⟫_ℝ := by
    conv_rhs => rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · rw [he_eq]
    · intro j _ hji; rw [he_ne j hji, inner_zero_right]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : ⟪(blockDiagCLM A).adjoint z, e⟫_ℝ = ⟪z, blockDiagCLM A e⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (blockDiagCLM A) e z
  have h3 : ⟪z, blockDiagCLM A e⟫_ℝ = ⟪z i, localCLM A i u⟫_ℝ := by
    conv_lhs => rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · rw [blockDiagCLM_apply, he_eq]
    · intro j _ hji; rw [blockDiagCLM_apply, he_ne j hji, map_zero, inner_zero_right]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, h3, ContinuousLinearMap.adjoint_inner_left]

/-- Column space `Col(A)` of the global coupling operator `A = [A_0, ..., A_{n-1}]`. -/
def colSpace {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  LinearMap.range (globalCouplingCLM A).toLinearMap

theorem colSpace_def {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    colSpace A = LinearMap.range (globalCouplingCLM A).toLinearMap := by
  unfold colSpace; rfl

@[simp]
theorem mem_colSpace_iff {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    v ∈ colSpace A ↔ ∃ x : StackedX d, globalCouplingCLM A x = v := by
  unfold colSpace; exact Iff.rfl

theorem isClosed_colSpace {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    IsClosed (colSpace A : Set (EuclideanSpace ℝ (Fin p))) :=
  (colSpace A).isClosed_of_finiteDimensional

/-- Replication embedding `v ↦ (v, ..., v)` into `StackedZ n p`, i.e., `1 ⊗ v`. -/
def replicateZ (n : ℕ) {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : StackedZ n p :=
  WithLp.toLp 2 fun _ : Fin n ↦ v

@[simp]
theorem replicateZ_apply (n : ℕ) {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    replicateZ n v i = v := by
  unfold replicateZ; rfl

@[simp]
theorem replicateZ_zero (n p : ℕ) : replicateZ n (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  unfold replicateZ; rfl

theorem replicateZ_add (n : ℕ) {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    replicateZ n (u + v) = replicateZ n u + replicateZ n v := by
  unfold replicateZ; rfl

theorem replicateZ_sub (n : ℕ) {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    replicateZ n (u - v) = replicateZ n u - replicateZ n v := by
  unfold replicateZ; rfl

theorem replicateZ_smul (n : ℕ) {p : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    replicateZ n (c • v) = c • replicateZ n v := by
  unfold replicateZ; rfl

theorem norm_replicateZ (n : ℕ) {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖replicateZ n v‖ = Real.sqrt n * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2]
  simp only [replicateZ_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

theorem blockDiagCLM_adjoint_replicateZ {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (blockDiagCLM A).adjoint (replicateZ n v) = (globalCouplingCLM A).adjoint v := by
  ext i k
  simp [blockDiagCLM_adjoint_apply, globalCouplingCLM_adjoint_apply]

theorem inner_replicateZ {n p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (z : StackedZ n p) :
    ⟪replicateZ n v, z⟫_ℝ = ⟪v, ∑ i : Fin n, z i⟫_ℝ := by
  rw [PiLp.inner_apply, inner_sum]
  simp only [replicateZ_apply]

theorem sum_blockDiagCLM_apply {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) :
    ∑ i : Fin n, blockDiagCLM A x i = globalCouplingCLM A x := by
  simp only [blockDiagCLM_apply, globalCouplingCLM_apply]

/-- Largest singular value `σ_max(A)` of `A = [A_0, ..., A_{n-1}]` (the `ℓ²` operator norm). -/
def sigmaMaxA {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : ℝ :=
  ‖globalCouplingCLM A‖

theorem sigmaMaxA_def {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    sigmaMaxA A = ‖globalCouplingCLM A‖ := by
  unfold sigmaMaxA; rfl

/-- Smallest nonzero singular value `σ_min(A)` of `A = [A_0, ..., A_{n-1}]`. -/
def sigmaMinA {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : ℝ :=
  (globalCouplingCLM A).smallestNonzeroSingularValue

theorem sigmaMinA_def {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    sigmaMinA A = (globalCouplingCLM A).smallestNonzeroSingularValue := by
  unfold sigmaMinA; rfl

/-- Largest singular value `σ_max(boldA)` of `boldA = diag(A_0, ..., A_{n-1})`. -/
def sigmaMaxBoldA {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : ℝ :=
  ‖blockDiagCLM A‖

theorem sigmaMaxBoldA_def {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    sigmaMaxBoldA A = ‖blockDiagCLM A‖ := by
  unfold sigmaMaxBoldA; rfl

theorem sigmaMaxA_nonneg {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : 0 ≤ sigmaMaxA A := by
  rw [sigmaMaxA_def]; exact norm_nonneg _

theorem sigmaMinA_nonneg {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : 0 ≤ sigmaMinA A := by
  rw [sigmaMinA_def]; exact ContinuousLinearMap.smallestNonzeroSingularValue_nonneg _

theorem sigmaMaxBoldA_nonneg {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) : 0 ≤ sigmaMaxBoldA A := by
  rw [sigmaMaxBoldA_def]; exact norm_nonneg _

theorem sigmaMinA_pos_iff {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    0 < sigmaMinA A ↔ globalCouplingCLM A ≠ 0 := by
  rw [sigmaMinA_def]; exact ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff _

theorem sigmaMaxA_pos_of_ne_zero {n p : ℕ} {d : Fin n → ℕ}
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ} (hA : globalCouplingCLM A ≠ 0) :
    0 < sigmaMaxA A := by
  rw [sigmaMaxA_def]; exact norm_pos_iff.mpr hA

theorem sigmaMinA_le_sigmaMaxA {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    sigmaMinA A ≤ sigmaMaxA A := by
  rw [sigmaMinA_def, sigmaMaxA_def]
  exact ContinuousLinearMap.smallestNonzeroSingularValue_le_opNorm _

theorem norm_globalCouplingCLM_le {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) :
    ‖globalCouplingCLM A x‖ ≤ sigmaMaxA A * ‖x‖ := by
  rw [sigmaMaxA_def]; exact (globalCouplingCLM A).le_opNorm x

theorem norm_globalCouplingCLM_adjoint_le {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(globalCouplingCLM A).adjoint v‖ ≤ sigmaMaxA A * ‖v‖ := by
  rw [sigmaMaxA_def]
  have h := (globalCouplingCLM A).adjoint.le_opNorm v
  rwa [LinearIsometryEquiv.norm_map] at h

theorem norm_blockDiagCLM_le {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) :
    ‖blockDiagCLM A x‖ ≤ sigmaMaxBoldA A * ‖x‖ := by
  rw [sigmaMaxBoldA_def]; exact (blockDiagCLM A).le_opNorm x

theorem norm_blockDiagCLM_adjoint_le {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (z : StackedZ n p) :
    ‖(blockDiagCLM A).adjoint z‖ ≤ sigmaMaxBoldA A * ‖z‖ := by
  rw [sigmaMaxBoldA_def]
  have h := (blockDiagCLM A).adjoint.le_opNorm z
  rwa [LinearIsometryEquiv.norm_map] at h

/-- Coercivity on the column space: for `v ∈ colSpace A`, `σ_min(A) * ‖v‖ ≤ ‖Aᵀ v‖`. -/
theorem sigmaMinA_mul_norm_le_adjoint {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {v : EuclideanSpace ℝ (Fin p)} (hv : v ∈ colSpace A) :
    sigmaMinA A * ‖v‖ ≤ ‖(globalCouplingCLM A).adjoint v‖ := by
  obtain ⟨x, hx⟩ := (mem_colSpace_iff A v).mp hv
  have hmem : v ∈ (LinearMap.ker (globalCouplingCLM A).adjoint.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu0 : (globalCouplingCLM A).adjoint u = 0 := LinearMap.mem_ker.mp hu
    rw [← hx, ← ContinuousLinearMap.adjoint_inner_left (globalCouplingCLM A) x u, hu0,
      inner_zero_left]
  have hcoerc :=
    ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_adjoint, ← sigmaMinA_def] at hcoerc
  exact hcoerc

/-- Norm coupling inequality `σ_max(A) ≤ √n * σ_max(boldA)` (Paper Eq. in `main_theorem`). -/
theorem sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    sigmaMaxA A ≤ Real.sqrt n * sigmaMaxBoldA A := by
  rw [sigmaMaxA_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg n) (sigmaMaxBoldA_nonneg A)) fun x ↦ ?_
  have hsum : ‖globalCouplingCLM A x‖ ≤ ∑ i : Fin n, ‖blockDiagCLM A x i‖ := by
    rw [globalCouplingCLM_apply]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hcs : ∑ i : Fin n, ‖blockDiagCLM A x i‖ ≤ Real.sqrt n * ‖blockDiagCLM A x‖ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖blockDiagCLM A x i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsq
    rw [← PiLp.norm_sq_eq_of_L2] at hsq
    have hnonneg : 0 ≤ ∑ i : Fin n, ‖blockDiagCLM A x i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [← sq_le_sq₀ hnonneg (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsq
  calc ‖globalCouplingCLM A x‖
      ≤ ∑ i : Fin n, ‖blockDiagCLM A x i‖ := hsum
    _ ≤ Real.sqrt n * ‖blockDiagCLM A x‖ := hcs
    _ ≤ Real.sqrt n * (sigmaMaxBoldA A * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_blockDiagCLM_le A x) (Real.sqrt_nonneg n)
    _ = (Real.sqrt n * sigmaMaxBoldA A) * ‖x‖ := by ring

theorem sigmaMaxBoldA_pos_of_ne_zero {n p : ℕ} {d : Fin n → ℕ}
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ} (hA : globalCouplingCLM A ≠ 0) :
    0 < sigmaMaxBoldA A := by
  by_contra! hle
  have h0 : sigmaMaxBoldA A = 0 := le_antisymm hle (sigmaMaxBoldA_nonneg A)
  have hleA := sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA A
  rw [h0, mul_zero] at hleA
  exact (sigmaMaxA_pos_of_ne_zero hA).not_ge hleA

end StackedCarriers

/-! ### 2. `Lemma convex_property` and `Lemma average` -/

section PreliminaryLemmas

/-- **Lemma `convex_property`** (`iDDGT.tex:547-553`, citing Nesterov Theorem 2.1.10):
If `f : E → ℝ` is continuously differentiable with gradient `g` and `μ`-strongly convex over
`E`, then `μ * ‖x - y‖ ≤ ‖g x - g y‖` for all `x, y : E`. -/
theorem convex_property {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f)
    (hg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (x y : E) : μ * ‖x - y‖ ≤ ‖g x - g y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h1 := hf.add_inner_add_half_le_of_hasFDerivAt (hg x) y
    have h2 := hf.add_inner_add_half_le_of_hasFDerivAt (hg y) x
    rw [norm_sub_rev y x] at h1
    have hinner : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    have hcoerc : μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by linarith
    have hcs : μ * ‖x - y‖ * ‖x - y‖ ≤ ‖g x - g y‖ * ‖x - y‖ := by
      simpa [sq, mul_assoc] using hcoerc.trans (real_inner_le_norm (g x - g y) (x - y))
    exact le_of_mul_le_mul_right hcs hpos

/-- **Lemma `average` (stacked vector form)** (`iDDGT.tex:555-558`, proof `929-937`):
For any block-partitioned stacked vector `B ∈ StackedZ n m`, subtracting the replicated average
`1 ⊗ ((1 / n) ∑ i, B i)` does not increase Euclidean norm: `‖B - 1 ⊗ avg(B)‖ ≤ ‖B‖`. -/
theorem average_vec {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : PiLp 2 fun _ : Fin n ↦ E) :
    ‖B - WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, B i))‖ ≤ ‖B‖ := by
  have hsq := Matrix.norm_sq_eq_completeConsensus_add_sub B
  have havg : Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) B =
      WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, B i)) := by
    ext i
    rw [Matrix.kronIdMap_completeConsensus_apply, Fintype.card_fin]
  rw [havg] at hsq
  have hnorm_sq : ‖B - WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, B i))‖ ^ 2 ≤
      ‖B‖ ^ 2 := by
    linarith [sq_nonneg ‖WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, B i))‖]
  exact le_of_sq_le_sq hnorm_sq (norm_nonneg B)

/-- Centered matrix `B - 1 * (1/n) ∑ i, B_i` on block rows `Fin n × Fin m`. -/
def centerBlockMatrix {n m q : ℕ} (B : Matrix (Fin n × Fin m) (Fin q) ℝ) :
    Matrix (Fin n × Fin m) (Fin q) ℝ :=
  Matrix.of fun (i, r) c ↦ B (i, r) c - (n : ℝ)⁻¹ * ∑ j : Fin n, B (j, r) c

theorem centerBlockMatrix_apply {n m q : ℕ} (B : Matrix (Fin n × Fin m) (Fin q) ℝ)
    (i : Fin n) (r : Fin m) (c : Fin q) :
    centerBlockMatrix B (i, r) c = B (i, r) c - (n : ℝ)⁻¹ * ∑ j : Fin n, B (j, r) c := by
  unfold centerBlockMatrix; rfl

section FrobeniusAvg

open scoped Matrix.Norms.Frobenius

/-- **Lemma `average` (Frobenius matrix norm form)** (`iDDGT.tex:555-558`):
For `B ∈ ℝ^{nm × q}`, `‖B - 1 * (1/n) ∑ i, B_i‖_F ≤ ‖B‖_F`. -/
theorem average_frobenius {n m q : ℕ} (B : Matrix (Fin n × Fin m) (Fin q) ℝ) :
    ‖centerBlockMatrix B‖ ≤ ‖B‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (centerBlockMatrix B) B]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hinner_sq : ∀ M : Matrix (Fin n × Fin m) (Fin q) ℝ,
        ‖M‖ ^ 2 = ∑ rc : Fin m × Fin q, ∑ i : Fin n, M (i, rc.1) rc.2 ^ 2 := fun M ↦ by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      calc ∑ x : Fin n × Fin m, ∑ c : Fin q, M x c * M x c
          = ∑ i : Fin n, ∑ r : Fin m, ∑ c : Fin q, M (i, r) c ^ 2 := by
            simp_rw [Fintype.sum_prod_type, sq]
        _ = ∑ r : Fin m, ∑ c : Fin q, ∑ i : Fin n, M (i, r) c ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ rc : Fin m × Fin q, ∑ i : Fin n, M (i, rc.1) rc.2 ^ 2 :=
            (Fintype.sum_prod_type fun rc : Fin m × Fin q ↦ ∑ i : Fin n, M (i, rc.1) rc.2 ^ 2).symm
    have hsq : ‖centerBlockMatrix B‖ ^ 2 ≤ ‖B‖ ^ 2 := by
      rw [hinner_sq, hinner_sq]
      refine Finset.sum_le_sum fun ⟨r, c⟩ _ ↦ ?_
      set s : ℝ := ∑ j : Fin n, B (j, r) c
      set μ : ℝ := (n : ℝ)⁻¹ * s
      have hs : s = (n : ℝ) * μ := by simp [μ, mul_inv_cancel_left₀ hpos.ne']
      have hid : ∑ i : Fin n, (B (i, r) c - μ) ^ 2 =
          (∑ i : Fin n, B (i, r) c ^ 2) - (n : ℝ) * μ ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        have h2 : ∑ i : Fin n, 2 * B (i, r) c * μ = 2 * μ * s := by
          simp only [s, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h2, hs]; ring
      simpa only [centerBlockMatrix_apply] using
        hid.le.trans (by linarith [mul_nonneg hpos.le (sq_nonneg μ)])
    exact le_of_sq_le_sq hsq (norm_nonneg B)

end FrobeniusAvg

/-- **Lemma `average` (spectral matrix norm form)** (`iDDGT.tex:555-558`):
For `B ∈ ℝ^{nm × q}`, `‖B - 1 * (1/n) ∑ i, B_i‖_2 ≤ ‖B‖_2`. -/
theorem average_spectral {n m q : ℕ} (B : Matrix (Fin n × Fin m) (Fin q) ℝ) :
    Matrix.spectralNorm (centerBlockMatrix B) ≤ Matrix.spectralNorm B := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg B)]
  intro y
  let f : Fin n → Fin m → ℝ := fun i r ↦ (B.toEuclideanLin y).ofLp (i, r)
  let u : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (f i)
  have hu_norm : ‖u‖ = ‖B.toEuclideanLin y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have havg_norm : ‖(centerBlockMatrix B).toEuclideanLin y‖ =
      ‖u - WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, u i))‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoord : ((centerBlockMatrix B).toEuclideanLin y).ofLp (i, r) =
        (u i r) - (n : ℝ)⁻¹ * ∑ j : Fin n, u j r := by
      change (∑ c : Fin q, centerBlockMatrix B (i, r) c * y.ofLp c) =
        (∑ c : Fin q, B (i, r) c * y.ofLp c) -
          (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : Fin q, B (j, r) c * y.ofLp c
      simp only [centerBlockMatrix_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have havg_coord : ((u - WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ j : Fin n, u j))) i) r =
        (u i r) - (n : ℝ)⁻¹ * ∑ j : Fin n, u j r := by
      simp [PiLp.sub_apply, Finset.sum_apply, smul_eq_mul]
    rw [hcoord, havg_coord]
  calc ‖(centerBlockMatrix B).toEuclideanLin y‖
      = ‖u - WithLp.toLp 2 (fun _ : Fin n ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, u i))‖ := havg_norm
    _ ≤ ‖u‖ := average_vec u
    _ = ‖B.toEuclideanLin y‖ := hu_norm
    _ ≤ Matrix.spectralNorm B * ‖y‖ := Matrix.norm_toEuclideanLin_le_spectralNorm B y

end PreliminaryLemmas

/-! ### 3. `Assumption 2` (`W`), Spectral Gap (`eq:sigma`), and `Lemma consensus` -/

section MixingMatrix

/-- **Assumption 2 (`W`)** (`iDDGT.tex:663-665`): `W` is primitive, doubly stochastic, and has
strictly positive diagonal entries. -/
def IsValidMixingMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.IsPrimitive ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i : Fin n, 0 < W i i

theorem isValidMixingMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsValidMixingMatrix W ↔
      W.IsPrimitive ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i : Fin n, 0 < W i i := by
  unfold IsValidMixingMatrix; rfl

/-- Consensus contraction coefficient `σ = ‖W - (1/n) 1 1ᵀ‖_2` (`iDDGT.tex:670-672`). -/
def consensusCoeff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.spectralNorm (W - Matrix.completeConsensus (Fin n))

theorem consensusCoeff_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    consensusCoeff W = Matrix.spectralNorm (W - Matrix.completeConsensus (Fin n)) := by
  unfold consensusCoeff; rfl

theorem consensusCoeff_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ consensusCoeff W :=
  Matrix.spectralNorm_nonneg _

theorem consensusCoeff_eq_l2OpNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    consensusCoeff W = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (W - Matrix.completeConsensus (Fin n))‖ := by
  unfold consensusCoeff; rfl

private lemma isBalancedConsensus_of_isValidMixingMatrix {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W) :
    W.IsBalancedConsensus :=
  Matrix.IsBalancedConsensus.of_mem_doublyStochastic hW.2.1

private lemma prod_mem_doublyStochastic_transpose_mul {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    (Wᵀ * W) ∈ doublyStochastic ℝ (Fin n) :=
  (doublyStochastic ℝ (Fin n)).mul_mem (transpose_mem_doublyStochastic_iff.mpr hW) hW

private lemma transpose_mul_self_isPrimitive_of_pos_diag {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W) :
    (Wᵀ * W).IsPrimitive := by
  have hP_nn : ∀ i j : Fin n, 0 ≤ (Wᵀ * W) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Matrix.transpose_apply]
    exact mul_nonneg (nonneg_of_mem_doublyStochastic hW.2.1)
      (nonneg_of_mem_doublyStochastic hW.2.1)
  have hW_to_P : ∀ i j : Fin n, W.supportDigraph.Adj i j →
      (Wᵀ * W).supportDigraph.Adj i j := fun i j hij ↦ by
    change 0 < (Wᵀ * W) i j
    rw [Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos (hW.2.2 i) hij) ?_
    have hmem : W i i * W i j ≤ ∑ k : Fin n, Wᵀ i k * W k j := by
      simpa only [Matrix.transpose_apply] using
        Finset.single_le_sum (f := fun k ↦ Wᵀ i k * W k j)
          (fun k _ ↦ by
            rw [Matrix.transpose_apply]
            exact mul_nonneg (nonneg_of_mem_doublyStochastic hW.2.1)
              (nonneg_of_mem_doublyStochastic hW.2.1))
          (Finset.mem_univ i)
    exact hmem
  have hP_irr : (Wᵀ * W).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_transGen hP_nn]
    have hW_tg := (Matrix.isIrreducible_iff_forall_transGen hW.1.nonneg).mp hW.1.isIrreducible
    intro i j
    exact Relation.TransGen.lift id hW_to_P i j (hW_tg i j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨hP_nn, 1, Nat.one_pos, fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact Matrix.isPrimitive_of_isIrreducible_of_pos_diag hP_irr
      ⟨⟨0, hn⟩, hW_to_P ⟨0, hn⟩ ⟨0, hn⟩ (hW.2.2 ⟨0, hn⟩)⟩

/-- Strict mixing contraction `σ < 1` under `Assumption 2 (W)` (`iDDGT.tex:670-672`). -/
theorem consensusCoeff_lt_one {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W) :
    consensusCoeff W < 1 := by
  let J := Matrix.completeConsensus (Fin n)
  let D := W - J
  by_cases hsub : n ≤ 1
  · have : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hsub)
    have hW0 : W = J := by
      ext i j
      rw [Subsingleton.elim j i]
      have hsum : ∑ k : Fin n, W i k = 1 :=
        (Matrix.isBalancedConsensus_iff_sum.mp (isBalancedConsensus_of_isValidMixingMatrix hW)).1 i
      rw [Fintype.sum_subsingleton _ i] at hsum
      have hn1 : n = 1 := le_antisymm hsub (NeZero.pos n)
      simp [J, Matrix.completeConsensus_apply, hn1, hsum]
    have hD0 : D = 0 := sub_eq_zero.mpr hW0
    rw [consensusCoeff_def, show W - Matrix.completeConsensus (Fin n) = 0 from hD0,
      Matrix.spectralNorm_zero]
    exact zero_lt_one
  · have hnt : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa using Nat.lt_of_not_ge hsub)
    let P := Wᵀ * W
    have hP_herm : P.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    have hP_ds := prod_mem_doublyStochastic_transpose_mul hW.2.1
    have hP_prim := transpose_mul_self_isPrimitive_of_pos_diag hW
    have hP_irr := hP_prim.isIrreducible
    have hP_perron : Matrix.perronRoot P = 1 :=
      Matrix.perronRoot_eq_one_of_mem_rowStochastic
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP_ds).1
    let r := Matrix.consensusUnitVec (Fin n)
    have hr_nn : 0 ≤ r := fun i ↦ by
      simp [r, Matrix.consensusUnitVec_apply, inv_nonneg, Real.sqrt_nonneg]
    have hr_norm : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
    have hr_eig : P *ᵥ r = (1 : ℝ) • r := by
      have hP1 : P *ᵥ 1 = 1 :=
        (Matrix.IsBalancedConsensus.of_mem_doublyStochastic hP_ds).mulVec_one
      have hr_eq : r = ((Real.sqrt (Fintype.card (Fin n)))⁻¹) • (1 : Fin n → ℝ) := rfl
      rw [hr_eq, Matrix.mulVec_smul, hP1, one_smul]
    have hr_perron : r = Matrix.perronVec P :=
      Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hP_irr hr_nn hr_norm hr_eig
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ hP_herm.eigenvalues i ≠ 1
    have hS_ne : S.Nonempty := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let k1 : Fin (Fintype.card (Fin n)) := ⟨1, by simp [Fintype.card_fin]; omega⟩
      have hlt : hP_herm.eigenvalues₀ k1 < Matrix.perronRoot P :=
        hP_herm.eigenvalues₀_lt_perronRoot_of_isIrreducible hP_irr (by simp [k1])
      rw [hP_perron] at hlt
      refine ⟨e k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hek : hP_herm.eigenvalues (e k1) = hP_herm.eigenvalues₀ k1 := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [hek]
      exact hlt.ne
    let μ : ℝ := S.sup' hS_ne fun i ↦ |hP_herm.eigenvalues i|
    have hμ_nonneg : 0 ≤ μ := by
      obtain ⟨i₀, hi₀⟩ := hS_ne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |hP_herm.eigenvalues i|) hi₀)
    have hμ_lt : μ < 1 := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      have hne : hP_herm.eigenvalues i ≠ Matrix.perronRoot P := by
        rw [hP_perron]; exact (Finset.mem_filter.mp hi).2
      simpa [hP_perron] using hP_herm.abs_eigenvalues_lt_perronRoot_of_ne hP_prim hne
    have hW_bal := isBalancedConsensus_of_isValidMixingMatrix hW
    have hD_proj : D * Matrix.consensusProjMatrix (Fin n) = D := by
      rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]
      change (W - J) * (1 - J) = W - J
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_one, Matrix.mul_one]
      rw [hW_bal.mul_completeConsensus, Matrix.completeConsensus_mul_self]
      abel
    have hDD : Dᵀ * D = P - J := by
      change (W - J)ᵀ * (W - J) = P - J
      rw [Matrix.transpose_sub, Matrix.transpose_completeConsensus, sub_mul, mul_sub, mul_sub,
        hW_bal.transpose.mul_completeConsensus, hW_bal.completeConsensus_mul,
        Matrix.completeConsensus_mul_self]
      change P - J - (J - J) = P - J
      abel
    have hnorm_le : consensusCoeff W ≤ Real.sqrt μ := by
      rw [consensusCoeff_def, Matrix.spectralNorm_le_iff (Real.sqrt_nonneg μ)]
      intro u
      let y_vec : Fin n → ℝ := Matrix.consensusProjMatrix (Fin n) *ᵥ u.ofLp
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y_vec
      have hy_norm : ‖y‖ ≤ ‖u‖ := by
        have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (Matrix.consensusProjMatrix (Fin n))).le_opNorm u
        rw [Matrix.l2OpNorm_consensusProjMatrix, one_mul] at h
        exact h
      have hDy : D.toEuclideanLin u = D.toEuclideanLin y := by
        ext i
        change (D *ᵥ u.ofLp) i = (D *ᵥ (Matrix.consensusProjMatrix (Fin n) *ᵥ u.ofLp)) i
        rw [Matrix.mulVec_mulVec, hD_proj]
      have hJy : J *ᵥ y_vec = 0 := by
        change J *ᵥ (Matrix.consensusProjMatrix (Fin n) *ᵥ u.ofLp) = 0
        rw [Matrix.mulVec_mulVec, Matrix.completeConsensus_mul_consensusProjMatrix,
          Matrix.zero_mulVec]
      have hry : r ⬝ᵥ y_vec = 0 := by
        have hsum : ∑ j : Fin n, y_vec j = 0 :=
          (Matrix.completeConsensus_mulVec_eq_zero_iff y_vec).mp hJy
        simp [r, Matrix.consensusUnitVec_apply, dotProduct, ← Finset.mul_sum, hsum]
      have hsq_eq : ‖D.toEuclideanLin u‖ ^ 2 = y_vec ⬝ᵥ (P *ᵥ y_vec) := by
        rw [hDy, EuclideanSpace.norm_sq_eq]
        have h1 :
            ∑ i : Fin n, ‖(D.toEuclideanLin y).ofLp i‖ ^ 2 = (D *ᵥ y_vec) ⬝ᵥ (D *ᵥ y_vec) := by
          simp_rw [Real.norm_eq_abs, sq_abs]
          simp only [dotProduct, sq]
          rfl
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hDD,
          Matrix.sub_mulVec, hJy, sub_zero, dotProduct_comm]
      let b := hP_herm.eigenvectorBasis
      have hspectral : y_vec ⬝ᵥ (P *ᵥ y_vec) =
          ∑ i : Fin n, hP_herm.eigenvalues i * (b.repr y i) ^ 2 := by
        have hy_repr : y = ∑ i : Fin n, b.repr y i • b i := (b.sum_repr y).symm
        have hPy : WithLp.toLp 2 (P *ᵥ y_vec) =
            ∑ i : Fin n, (b.repr y i * hP_herm.eigenvalues i) • b i := by
          have hP_lin : WithLp.toLp 2 (P *ᵥ y_vec) = P.toEuclideanLin y := rfl
          rw [hP_lin]
          conv_lhs => rw [hy_repr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          have hbi : P.toEuclideanLin (b i) = hP_herm.eigenvalues i • b i := by
            ext k; exact congrFun (hP_herm.mulVec_eigenvectorBasis i) k
          rw [hbi, smul_smul, mul_comm]
        have hinner : ⟪y, WithLp.toLp 2 (P *ᵥ y_vec)⟫_ℝ = y_vec ⬝ᵥ (P *ᵥ y_vec) := by
          simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [← hinner]
        conv_lhs => rw [hy_repr, hPy]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [b.orthonormal.1 i]; ring
        · intro j _ hji; simp [b.orthonormal.2 hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hy_parseval : y_vec ⬝ᵥ y_vec = ∑ i : Fin n, (b.repr y i) ^ 2 := by
        have h1 : y_vec ⬝ᵥ y_vec = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
        rw [h1, ← b.sum_sq_norm_inner_right y]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hterm_le : ∀ i : Fin n,
          hP_herm.eigenvalues i * (b.repr y i) ^ 2 ≤ μ * (b.repr y i) ^ 2 := fun i ↦ by
        by_cases hi : i ∈ S
        · have hleμ : hP_herm.eigenvalues i ≤ μ :=
            (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |hP_herm.eigenvalues k|) hi)
          exact mul_le_mul_of_nonneg_right hleμ (sq_nonneg _)
        · have heq1 : hP_herm.eigenvalues i = Matrix.perronRoot P := by
            rw [hP_perron]
            exact by_contra fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          obtain ⟨c, hc⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hP_irr
            (heq1 ▸ hP_herm.mulVec_eigenvectorBasis i)
          have hrep0 : b.repr y i = 0 := by
            rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              show (⇑(b i) : Fin n → ℝ) = c • r from hc.trans (by rw [hr_perron]),
              dotProduct_smul, dotProduct_comm y.ofLp r, hry, smul_zero]
          simp [hrep0]
      have hy_norm_sq : y_vec ⬝ᵥ y_vec = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
      have hsq_bound : ‖D.toEuclideanLin u‖ ^ 2 ≤ (Real.sqrt μ * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμ_nonneg]
        calc ‖D.toEuclideanLin u‖ ^ 2
            = ∑ i : Fin n, hP_herm.eigenvalues i * (b.repr y i) ^ 2 := hsq_eq.trans hspectral
          _ ≤ ∑ i : Fin n, μ * (b.repr y i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = μ * (y_vec ⬝ᵥ y_vec) := by rw [← Finset.mul_sum, ← hy_parseval]
          _ = μ * ‖y‖ ^ 2 := by rw [hy_norm_sq]
          _ ≤ μ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2) hμ_nonneg
      exact le_of_sq_le_sq hsq_bound (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg u))
    exact hnorm_le.trans_lt (by rw [Real.sqrt_lt' zero_lt_one]; linarith)

/-- `eq:sigma` (`iDDGT.tex:670-672`), repaired to `[0, 1)`: under `Assumption 2 (W)`,
`consensusCoeff W ∈ Set.Ico 0 1`. -/
theorem consensusCoeff_mem_Ico {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W) :
    consensusCoeff W ∈ Set.Ico 0 1 :=
  ⟨consensusCoeff_nonneg W, consensusCoeff_lt_one hW⟩

/-- `eq:sigma` holds in the strict open interval `(0, 1)` whenever
`W ≠ completeConsensus (Fin n)`. -/
theorem consensusCoeff_mem_Ioo {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    (hne : W ≠ Matrix.completeConsensus (Fin n)) :
    consensusCoeff W ∈ Set.Ioo 0 1 := by
  refine ⟨?_, consensusCoeff_lt_one hW⟩
  rw [consensusCoeff_def, Matrix.spectralNorm_def, norm_pos_iff]
  intro h0
  apply hne
  rw [← sub_eq_zero]
  refine Matrix.toEuclideanLin.injective ?_
  ext x i
  have h := ContinuousLinearMap.ext_iff.mp h0 x
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h

/-- Counterexample to the strict open-interval claim `σ ∈ (0, 1)` in `eq:sigma` (`iDDGT.tex:671`):
`W = completeConsensus (Fin 2)` satisfies `Assumption 2 (W)` yet `consensusCoeff W = 0 ∉ (0, 1)`. -/
theorem eq_sigma_open_interval_counterexample :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      IsValidMixingMatrix W ∧
        consensusCoeff W = 0 ∧ consensusCoeff W ∉ Set.Ioo (0 : ℝ) 1 := by
  let W := Matrix.completeConsensus (Fin 2)
  have hpos : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    simp [W, Matrix.completeConsensus_apply]
  have hW : IsValidMixingMatrix W := by
    refine ⟨?_, ?_, fun i ↦ hpos i i⟩
    · exact ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hpos i j⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ (hpos i j).le, ?_, ?_⟩ <;>
        intro k <;> simp [W, Matrix.completeConsensus_apply]
  refine ⟨W, hW, ?_, ?_⟩
  · simp [consensusCoeff_def, W]
  · simp [consensusCoeff_def, W]

/-- **Lemma `consensus`** (`iDDGT.tex:674-677`, citing Qu & Li 2017):
For `W` satisfying `Assumption 2`, `‖W x - (1/n) 1 1ᵀ x‖ ≤ σ * ‖x - (1/n) 1 1ᵀ x‖` for all
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem consensus {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    (x : EuclideanSpace ℝ (Fin n)) :
    let J := Matrix.completeConsensus (Fin n)
    ‖WithLp.toLp 2 (W *ᵥ x.ofLp) - WithLp.toLp 2 (J *ᵥ x.ofLp)‖ ≤
      consensusCoeff W * ‖x - WithLp.toLp 2 (J *ᵥ x.ofLp)‖ := by
  intro J
  have hbal := isBalancedConsensus_of_isValidMixingMatrix hW
  have hsub := Matrix.kronIdMap_sub_completeConsensus_eq (E := ℝ) hbal x
  have hle := Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (E := ℝ) (W - J)
    (x - Matrix.kronIdMap J x)
  rw [hsub] at hle
  have hkW : Matrix.kronIdMap (E := ℝ) W x = WithLp.toLp 2 (W *ᵥ x.ofLp) := by
    ext i; simp [Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct]
  have hkJ : Matrix.kronIdMap (E := ℝ) J x = WithLp.toLp 2 (J *ᵥ x.ofLp) := by
    ext i; simp [Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct]
  rwa [hkW, hkJ, ← consensusCoeff_eq_l2OpNorm] at hle

/-- Kronecker-lifted **Lemma `consensus`** on `PiLp 2 (fun _ : Fin n ↦ E)` (used in `key_lemma`):
`‖(W ⊗ I) x - (J ⊗ I) x‖ ≤ consensusCoeff W * ‖x - (J ⊗ I) x‖`. -/
theorem consensus_lifted {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    (x : PiLp 2 fun _ : Fin n ↦ E) :
    let J := Matrix.completeConsensus (Fin n)
    ‖Matrix.kronIdMap W x - Matrix.kronIdMap J x‖ ≤
      consensusCoeff W * ‖x - Matrix.kronIdMap J x‖ := by
  intro J
  have hbal := isBalancedConsensus_of_isValidMixingMatrix hW
  rw [← Matrix.kronIdMap_sub_completeConsensus_eq hbal x, consensusCoeff_eq_l2OpNorm]
  exact Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (W - J) (x - Matrix.kronIdMap J x)

end MixingMatrix

end Papers.arxiv_2309_06330

end
