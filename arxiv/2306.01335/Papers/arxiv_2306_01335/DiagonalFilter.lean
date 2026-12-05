module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01335.ContractionRegularization

/-!
# Diagonal iResNet Architecture, Data-Dependent Filters, and Empirical Losses

Formalizes the fundamental normal-equation subspace identities, the diagonal invertible residual
network (iResNet) architecture, its componentwise local approximation property, componentwise
fixed-point inversion with bias, data-dependent spectral filter representations, the repaired
bias-filter regularization lemma, and the empirical approximation and reconstruction error
functionals under standard Lean axioms, following Sections 2, 3.1, and 5 of
Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel (*Invertible residual networks in
the context of regularization theory for linear inverse problems*, `arXiv:2306.01335`):

1. **Diagonal architecture**: squared-norm Pythagorean expansion, Bessel contraction chain, and
   characterization `LipschitzWith L (orthonormalDiagMap v g) ↔ ∀ j, LipschitzWith L (g j)`.
2. **Normal-equation subspaces & local approximation property**: kernel and range-closure
   identities `ker (gramOp Atilde) = ker Atilde` and
   `closure (range (gramOp Atilde)) = closure (range Atilde.adjoint) = (ker Atilde)ᗮ =
   (ker (gramOp Atilde))ᗮ`, Gram diagonalization `⟪gramOp Atilde x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ`,
   range containment `orthonormalDiagMap v g x ∈ (ker Atilde)ᗮ`, coordinate squared-norm residual
   expansion, coordinatewise local approximation implication, and finite-index equivalence.
3. **Componentwise inversion, bias, & data-dependent filters**: coordinatewise fixed-point bias
   `diagBiasCoord` and bias vector `diagBiasVec`, identification
   `iResNetInv (orthonormalDiagMap v g) hL _ 0 = diagBiasVec ...`, coordinate inversion
   `⟪iResNetInv (orthonormalDiagMap v g) hL _ z, v j⟫_ℝ = iResNetInv (g j) hL (hg j) ⟪z, v j⟫_ℝ`,
   data-dependent spectral filter series with and without bias, and `dataDepFilterF`.
4. **Filter-based spectral regularization with bias**: restored series representation for
   `spectralFilterWithBias` and the repaired convergence theorem
   `tendsto_spectralFilterWithBias_repaired`.
5. **Empirical approximation and reconstruction functionals**: `sampleApproxError`,
   `meanApproxError`, `noisyApproxTrainingLoss`, and `meanRecoSqError`.

## Main declarations

* `hasSum_norm_sub_sq_diagResidual`, `norm_sub_sq_diagResidual_le_bessel`,
  `lipschitzWith_orthonormalDiagMap_iff`.
* `ker_gramOp_eq_ker`, `orthogonal_ker_gramOp_eq_orthogonal_ker`,
  `closure_range_adjoint_eq_orthogonal_ker`, `closure_range_gramOp_eq_orthogonal_ker`,
  `gramOp_apply_right`, `inner_gramOp_right`, `orthonormalDiagMap_mem_orthogonal_ker`,
  `hasSum_norm_sq_gramOp_sub_diagPhi`, `hasLocalApproxProperty_diag_coord`,
  `hasLocalApproxProperty_diag_of_summable_bound`,
  `hasLocalApproxProperty_diag_of_uniform_bound`, `hasLocalApproxProperty_diag_iff_coord`.
* `diagBiasCoord`, `diagBiasCoord_def`, `diagBiasCoord_apply`, `abs_diagBiasCoord_le`,
  `summable_diagBiasCoord_sq`, `diagBiasVec`, `diagBiasVec_def`, `hasSum_diagBiasVec`,
  `inner_diagBiasVec`, `iResNetInv_orthonormalDiagMap_zero`,
  `inner_iResNetInv_orthonormalDiagMap`, `hasSum_iResNetInv_orthonormalDiagMap_sub_diagBiasVec`,
  `hasSum_iResNetInv_orthonormalDiagMap`, `hasSum_iResNetReconstruct_sub_diagBiasVec`,
  `hasSum_iResNetReconstruct_diag`, `dataDepFilterF`, `dataDepFilterF_def`,
  `dataDepFilterF_apply`, `hasSum_iResNetReconstruct_dataDepFilterF`.
* `spectralFilterWithBias_apply_tsum`, `tendsto_spectralFilterWithBias_repaired`.
* `sampleApproxError`, `sampleApproxError_def`, `sampleApproxError_apply`,
  `sampleApproxError_nonneg`, `meanApproxError`, `meanApproxError_def`, `meanApproxError_apply`,
  `meanApproxError_nonneg`, `noisyApproxTrainingLoss`, `noisyApproxTrainingLoss_def`,
  `noisyApproxTrainingLoss_apply`, `noisyApproxTrainingLoss_nonneg`,
  `noisyApproxTrainingLoss_zero_eq`, `meanRecoSqError`, `meanRecoSqError_def`,
  `meanRecoSqError_apply`, `meanRecoSqError_nonneg`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`):
- Section 2 (`\label{sec:setting}`, line 205):
  `ker_gramOp_eq_ker`, `orthogonal_ker_gramOp_eq_orthogonal_ker`,
  `closure_range_adjoint_eq_orthogonal_ker`, `closure_range_gramOp_eq_orthogonal_ker`,
  `gramOp_apply_right`, `inner_gramOp_right`.
- Subsection 3.1:
  - `\label{eq:diagonal_architecture_residual}` (`(3.12)`):
    `InnerProductSpace.orthonormalDiagMap`.
  - `(3.13)`: `hasSum_norm_sub_sq_diagResidual`, `norm_sub_sq_diagResidual_le_bessel`,
    `lipschitzWith_orthonormalDiagMap_iff`.
  - `(3.14)`: `orthonormalDiagMap_mem_orthogonal_ker`, `hasSum_norm_sq_gramOp_sub_diagPhi`,
    `hasLocalApproxProperty_diag_coord`, `hasLocalApproxProperty_diag_of_summable_bound`,
    `hasLocalApproxProperty_diag_of_uniform_bound`, `hasLocalApproxProperty_diag_iff_coord`.
  - `\label{eq:data_dep_filterfunc}` (`(3.15)`),
    `\label{eq:data_dep_filterfunc_y}` (`(3.16)`),
    `\label{eq:filter_function}` (`(3.17)`):
    `hasSum_iResNetInv_orthonormalDiagMap`, `hasSum_iResNetReconstruct_diag`.
  - `\label{eq:data_dep_filterfunc_original_problem}` (`(3.18)`):
    `dataDepFilterF`, `hasSum_iResNetReconstruct_dataDepFilterF`.
  - `\label{eq:linear_filter_with_bias}` (`(3.19)`):
    `spectralFilterWithBias_apply_tsum`.
  - `\label{lem:filter_regularization_with_bias}` &
    `\label{eq:conv_param_choice_ass_linear_filter_with_bias}` (`Lemma 3.3`, `(3.20)`):
    `tendsto_spectralFilterWithBias_repaired`.
- Section 5:
  - `(5.2)`–`(5.3)`:
    `sampleApproxError`, `meanApproxError`.
  - `\label{eq:loss_function_approx}` (`(5.5)`):
    `noisyApproxTrainingLoss`, `noisyApproxTrainingLoss_zero_eq`.
  - `(5.6)`–`(5.8)`:
    `diagBiasCoord`, `diagBiasVec`, `iResNetInv_orthonormalDiagMap_zero`,
    `inner_iResNetInv_orthonormalDiagMap`,
    `hasSum_iResNetInv_orthonormalDiagMap_sub_diagBiasVec`,
    `hasSum_iResNetReconstruct_sub_diagBiasVec`.
  - `\label{eq:reco_error}` (`(5.9)`):
    `meanRecoSqError`.

## Formalization Notes

1. In `Lemma 3.3`:
   - Parameter-choice equation `(3.20)` (`\label{eq:conv_param_choice_ass_linear_filter_with_bias}`,
     line 631) writes `|\hat{r}_{L(\delta)}(\sigma_i)|` instead of
     `|\hat{r}_{L(\delta)}(\sigma_i^2)|`; since `\hat{r}_L` acts on squared singular values
     `\sigma_i^2` in `(3.19)` and `(ii)`, the convergence theorem requires `\sigma_i^2`
     (repaired in `tendsto_spectralFilterWithBias_repaired`).
   - Line 620 writes `b_L \in X` where item `(iii)` (line 624) and `(3.19)` (line 610) write
     `\hat{b}_L \in X`.
   - Equation `(3.19)` (`\label{eq:linear_filter_with_bias}`, line 610) omits the singular basis
     vector `v_j` inside the summand `\hat{r}_L(\sigma_j^2) \sigma_j \langle y, u_j \rangle v_j`
     (restored in `spectralFilterWithBias_apply_tsum`).
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (adjoint_inner_left coe_coe spectralFilterWithBias
  spectralFilterWithBias_eq_add_tsum)
open InnerProductSpace (orthonormalDiagMap hasSum_norm_sub_sq_orthonormalDiagMap
  summable_orthonormalDiagMap_of_lipschitz inner_orthonormalDiagMap
  lipschitzWith_orthonormalDiagMap orthonormalDiagMap_mem_closure_span
  hasSum_inner_smul_of_mem_closure_span hasSum_orthonormalDiagMap orthonormalHilbertBasis
  coe_orthonormalHilbertBasis eq_of_sub_orthonormalDiagMap_eq
  hasSum_of_sub_orthonormalDiagMap_eq_of_mem_closure_span)
open scoped InnerProductSpace NNReal

/-! ### 1. Diagonal Architecture and Lipschitz Characterization -/

section DiagResidual

variable {ι X : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Squared-norm `HasSum` expansion for differences of a diagonal residual map
`orthonormalDiagMap v g` whose component maps `(g j)` are uniformly `L`-Lipschitz and
square-summable at `0`. -/
theorem hasSum_norm_sub_sq_diagResidual {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2)
    (x y : X) :
    HasSum (fun j ↦ (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2)
      (‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2) :=
  hasSum_norm_sub_sq_orthonormalDiagMap hv
    (summable_orthonormalDiagMap_of_lipschitz hv hg hg0 x)
    (summable_orthonormalDiagMap_of_lipschitz hv hg hg0 y)

/-- Three-step Bessel contraction chain for differences of `orthonormalDiagMap v g`:
equality with the coordinatewise squared sum, Bessel-type upper bound by
`L ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2`, and ambient norm upper bound by `L ^ 2 * ‖x - y‖ ^ 2`. -/
theorem norm_sub_sq_diagResidual_le_bessel {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2)
    (x y : X) :
    ‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2 =
        ∑' j, (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2 ∧
      (∑' j, (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2) ≤
        (L : ℝ) ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2 ∧
      (L : ℝ) ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
  have hpyth := hasSum_norm_sub_sq_diagResidual hv hg hg0 x y
  have hterm : ∀ j, (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2 ≤
      (L : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2 := fun j ↦ by
    have hd : |g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ| ≤ (L : ℝ) * |⟪x - y, v j⟫_ℝ| := by
      have h0 := (hg j).dist_le_mul ⟪x, v j⟫_ℝ ⟪y, v j⟫_ℝ
      simpa only [Real.dist_eq, inner_sub_left] using h0
    calc
      (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2 = |g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
      _ ≤ ((L : ℝ) * |⟪x - y, v j⟫_ℝ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = (L : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2 := by rw [mul_pow, sq_abs]
  have hbes : HasSum (fun j ↦ (L : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2)
      ((L : ℝ) ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2) :=
    ((hv.inner_products_summable (x - y)).congr fun j ↦ by
      simp only [Real.norm_eq_abs, sq_abs, real_inner_comm]).hasSum.mul_left _
  refine ⟨hpyth.tsum_eq.symm, ?_, ?_⟩
  · rw [hpyth.tsum_eq]
    exact hasSum_le hterm hpyth hbes
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hbes' := hv.tsum_inner_products_le (x - y)
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hbes'

omit [CompleteSpace X] in
private theorem summable_coord_sq_on_spanSingleton {v : ι → X} (hv : Orthonormal ℝ v)
    {g : ι → ℝ → ℝ} (hg0 : Summable fun j ↦ g j 0 ^ 2) (s : ℝ) (j : ι) :
    Summable fun k ↦ g k ⟪s • v j, v k⟫_ℝ ^ 2 := by
  classical
  refine ((hasSum_ite_eq j (g j s ^ 2)).summable.add hg0).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  rcases eq_or_ne k j with rfl | hkj
  · simp [hv.norm_eq_one k, real_inner_smul_left, sq_nonneg]
  · simp [hkj, real_inner_smul_left, hv.inner_eq_zero (Ne.symm hkj)]

/-- Under orthonormality of `v` and square-summability of `(g j 0)`, the diagonal residual map
`orthonormalDiagMap v g` is `L`-Lipschitz on `X` if and only if every coordinate map `g j` is
`L`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_orthonormalDiagMap_iff {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    {g : ι → ℝ → ℝ} (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    LipschitzWith L (orthonormalDiagMap v g) ↔ ∀ j, LipschitzWith L (g j) := by
  constructor
  · intro hLip j
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have hs_sum := summable_coord_sq_on_spanSingleton hv hg0 s j
    have ht_sum := summable_coord_sq_on_spanSingleton hv hg0 t j
    have hxs : ⟪orthonormalDiagMap v g (s • v j), v j⟫_ℝ = g j s := by
      rw [inner_orthonormalDiagMap hv hs_sum j, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hv.norm_eq_one j, one_pow, mul_one]
    have hxt : ⟪orthonormalDiagMap v g (t • v j), v j⟫_ℝ = g j t := by
      rw [inner_orthonormalDiagMap hv ht_sum j, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hv.norm_eq_one j, one_pow, mul_one]
    calc
      dist (g j s) (g j t) = |g j s - g j t| := Real.dist_eq _ _
      _ = |⟪orthonormalDiagMap v g (s • v j) - orthonormalDiagMap v g (t • v j), v j⟫_ℝ| := by
          rw [inner_sub_left, hxs, hxt]
      _ ≤ ‖orthonormalDiagMap v g (s • v j) - orthonormalDiagMap v g (t • v j)‖ * ‖v j‖ :=
          abs_real_inner_le_norm _ _
      _ = dist (orthonormalDiagMap v g (s • v j)) (orthonormalDiagMap v g (t • v j)) := by
          rw [hv.norm_eq_one j, mul_one, dist_eq_norm]
      _ ≤ (L : ℝ) * dist (s • v j) (t • v j) := hLip.dist_le_mul _ _
      _ = (L : ℝ) * dist s t := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one,
            Real.dist_eq]
  · intro hg
    exact lipschitzWith_orthonormalDiagMap hv hg hg0

end DiagResidual

/-! ### 2. Normal-Equation Subspace Identities and Coordinatewise Local Approximation -/

section KernelAndDiagLocalApprox

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The normal-equation Gram operator `gramOp Atilde` has the same kernel as `Atilde`. -/
theorem ker_gramOp_eq_ker (Atilde : X →L[ℝ] Y) :
    LinearMap.ker (gramOp Atilde : X →ₗ[ℝ] X) = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  constructor
  · intro hx
    have hinner : ⟪Atilde x, Atilde x⟫_ℝ = 0 := by
      rw [← adjoint_inner_left, ← gramOp_apply, hx, inner_zero_left]
    exact inner_self_eq_zero.mp hinner
  · intro hx
    rw [gramOp_apply, hx, map_zero]

/-- The orthogonal complement of the kernel of `gramOp Atilde` coincides with the orthogonal
complement of the kernel of `Atilde`. -/
theorem orthogonal_ker_gramOp_eq_orthogonal_ker (Atilde : X →L[ℝ] Y) :
    (LinearMap.ker (gramOp Atilde : X →ₗ[ℝ] X))ᗮ =
      (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  rw [ker_gramOp_eq_ker]

/-- The topological closure of the range of `Atilde.adjoint` equals the orthogonal complement of
the kernel of `Atilde`. -/
theorem closure_range_adjoint_eq_orthogonal_ker (Atilde : X →L[ℝ] Y) :
    (LinearMap.range (Atilde.adjoint : Y →ₗ[ℝ] X)).topologicalClosure =
      (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  have horth :
      (LinearMap.range (Atilde.adjoint : Y →ₗ[ℝ] X))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker, coe_coe]
    constructor
    · intro hx
      have hmem : Atilde.adjoint (Atilde x) ∈ LinearMap.range (Atilde.adjoint : Y →ₗ[ℝ] X) :=
        ⟨Atilde x, rfl⟩
      have hinner : ⟪Atilde x, Atilde x⟫_ℝ = 0 := by
        rw [← adjoint_inner_left]
        exact hx _ hmem
      exact inner_self_eq_zero.mp hinner
    · intro hx z hz
      obtain ⟨y, rfl⟩ := hz
      change ⟪Atilde.adjoint y, x⟫_ℝ = 0
      rw [adjoint_inner_left, hx, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]

/-- The topological closure of the range of `gramOp Atilde` equals the orthogonal complement of
the kernel of `Atilde`. -/
theorem closure_range_gramOp_eq_orthogonal_ker (Atilde : X →L[ℝ] Y) :
    (LinearMap.range (gramOp Atilde : X →ₗ[ℝ] X)).topologicalClosure =
      (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  have horth :
      (LinearMap.range (gramOp Atilde : X →ₗ[ℝ] X))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker, coe_coe]
    constructor
    · intro hx
      have hmem : gramOp Atilde x ∈ LinearMap.range (gramOp Atilde : X →ₗ[ℝ] X) := ⟨x, rfl⟩
      have hinner : ⟪Atilde x, Atilde x⟫_ℝ = 0 := by
        rw [← adjoint_inner_left, ← gramOp_apply]
        exact hx _ hmem
      exact inner_self_eq_zero.mp hinner
    · intro hx z hz
      obtain ⟨w, rfl⟩ := hz
      change ⟪gramOp Atilde w, x⟫_ℝ = 0
      rw [gramOp_apply, adjoint_inner_left, hx, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]

/-- Action of `gramOp Atilde` on a right singular vector `v j` is `σ j ^ 2 • v j`. -/
theorem gramOp_apply_right {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (j : ι) : gramOp Atilde (v j) = (σ j ^ 2) • v j := by
  rw [gramOp_def, h.gram_apply_right j]

/-- Coordinate action of `gramOp Atilde` along the right singular vectors:
`⟪gramOp Atilde x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ`. -/
theorem inner_gramOp_right {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (x : X) (j : ι) :
    ⟪gramOp Atilde x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ := by
  rw [gramOp_apply, adjoint_inner_left, h.apply_right j, real_inner_smul_right,
    h.inner_apply_left x j, ← mul_assoc, sq]

omit [CompleteSpace Y] in
/-- Any diagonal map `orthonormalDiagMap v g x` along the right singular vectors of an SVD
automatically lies in `(ker Atilde)ᗮ`. -/
theorem orthonormalDiagMap_mem_orthogonal_ker {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (g : ι → ℝ → ℝ) (x : X) :
    orthonormalDiagMap v g x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  rw [← h.closure_span_right_eq_orthogonal_ker]
  exact orthonormalDiagMap_mem_closure_span v g x

/-- Squared-norm Pythagorean expansion of
`‖gramOp Atilde x - iResNetPhi (orthonormalDiagMap v g) x‖ ^ 2` for `x ∈ (ker Atilde)ᗮ` under
coordinate square-summability of `(g j ⟪x, v j⟫_ℝ)`. -/
theorem hasSum_norm_sq_gramOp_sub_diagPhi {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {g : ι → ℝ → ℝ} {x : X}
    (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hg : Summable fun j ↦ g j ⟪x, v j⟫_ℝ ^ 2) :
    HasSum (fun j ↦ (g j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2)
      (‖gramOp Atilde x - iResNetPhi (orthonormalDiagMap v g) x‖ ^ 2) := by
  have hx_mem : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx
  have hx_sum : HasSum (fun j ↦ ⟪x, v j⟫_ℝ • v j) x :=
    hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx_mem
  have hgram_sum : HasSum (fun j ↦ (σ j ^ 2 * ⟪x, v j⟫_ℝ) • v j) (gramOp Atilde x) := by
    rw [gramOp_def]
    exact h.hasSum_gram_apply x
  have hg_sum : HasSum (fun j ↦ g j ⟪x, v j⟫_ℝ • v j) (orthonormalDiagMap v g x) :=
    hasSum_orthonormalDiagMap h.orthonormal_right hg
  have hdiff : HasSum (fun j ↦ (g j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) • v j)
      (gramOp Atilde x - iResNetPhi (orthonormalDiagMap v g) x) := by
    have hsub := hgram_sum.sub (hx_sum.sub hg_sum)
    rw [← iResNetPhi_apply] at hsub
    refine hsub.congr_fun fun j ↦ ?_
    rw [← sub_smul, ← sub_smul]
    congr 1
    ring
  have horth : Pairwise fun i j ↦
      ⟪(g i ⟪x, v i⟫_ℝ - (1 - σ i ^ 2) * ⟪x, v i⟫_ℝ) • v i,
        (g j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, h.orthonormal_right.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hdiff).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, h.orthonormal_right.norm_eq_one j, mul_one, sq_abs]

private theorem isBigO_coord_of_hasLocalApproxProperty {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {f : ℝ → ι → ℝ → ℝ} {ψ : ℝ → ℝ} {x : X}
    (happrox : HasLocalApproxProperty Atilde (fun M ↦ orthonormalDiagMap v (f M)) ψ x)
    (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hsum_ev : ∀ᶠ M in 𝓝[<] 1, Summable fun j ↦ f M j ⟪x, v j⟫_ℝ ^ 2) (j : ι) :
    (fun M ↦ f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) =O[𝓝[<] 1]
      fun M ↦ (1 - M) * ψ (1 - M) := by
  obtain ⟨hψ, C, _, hC⟩ := (hasLocalApproxProperty_iff_exists_bound Atilde _ ψ x).mp happrox
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hC, hsum_ev] with M hM hCM hM_sum
  have hsum := hasSum_norm_sq_gramOp_sub_diagPhi h hx hM_sum
  have hj_sq : (f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 ≤
      ‖gramOp Atilde x - iResNetPhi (orthonormalDiagMap v (f M)) x‖ ^ 2 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum j fun _ _ ↦ sq_nonneg _
  have hj_abs : |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤
      ‖gramOp Atilde x - iResNetPhi (orthonormalDiagMap v (f M)) x‖ :=
    (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by simpa only [sq_abs] using hj_sq)
  have hpos : 0 < (1 - M) * ψ (1 - M) :=
    mul_pos (sub_pos.mpr hM.2) (hψ.pos (sub_pos.mpr hM.2))
  simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hj_abs.trans hCM

/-- Coordinatewise consequence of the local approximation property for diagonal iResNets:
for `x ∈ (ker Atilde)ᗮ`, each coordinate residual satisfies
`|f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| = O((1 - M) * ψ (1 - M))` as `M → 1⁻`. -/
theorem hasLocalApproxProperty_diag_coord {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {f : ℝ → ι → ℝ → ℝ} {ψ : ℝ → ℝ} {x : X}
    (happrox : HasLocalApproxProperty Atilde (fun M ↦ orthonormalDiagMap v (f M)) ψ x)
    (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, ∀ j, LipschitzWith (Real.toNNReal M) (f M j))
    (hf0 : ∀ M ∈ Set.Ico (0 : ℝ) 1, Summable fun j ↦ f M j 0 ^ 2) :
    ∀ j, (fun M ↦ f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) =O[𝓝[<] 1]
      fun M ↦ (1 - M) * ψ (1 - M) := by
  have hsum_ev : ∀ᶠ M in 𝓝[<] 1, Summable fun j ↦ f M j ⟪x, v j⟫_ℝ ^ 2 := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with M hM
    exact summable_orthonormalDiagMap_of_lipschitz h.orthonormal_right (hf_lip M hM) (hf0 M hM) x
  exact fun j ↦ isBigO_coord_of_hasLocalApproxProperty h happrox hx hsum_ev j

/-- For arbitrary index types `ι`, a coordinatewise approximation bound weighted by a
square-summable sequence `c : ι → ℝ` implies `HasLocalApproxProperty` for the diagonal
iResNet at `x ∈ (ker Atilde)ᗮ`. -/
theorem hasLocalApproxProperty_diag_of_summable_bound {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {f : ℝ → ι → ℝ → ℝ} {ψ : ℝ → ℝ} {x : X}
    (hψ : Real.IsIndexFunction ψ) (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {c : ι → ℝ} (hc : Summable fun j ↦ c j ^ 2)
    (hbound : ∀ᶠ M in 𝓝[<] 1, ∀ j,
      |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤ c j * ((1 - M) * ψ (1 - M))) :
    HasLocalApproxProperty Atilde (fun M ↦ orthonormalDiagMap v (f M)) ψ x := by
  rw [hasLocalApproxProperty_iff_exists_bound Atilde _ ψ x]
  refine ⟨hψ, Real.sqrt (∑' j, c j ^ 2), Real.sqrt_nonneg _, ?_⟩
  have hx_sum : Summable fun j ↦ ⟪x, v j⟫_ℝ ^ 2 :=
    (h.orthonormal_right.inner_products_summable x).congr fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hlin_sum : Summable fun j ↦ (1 + ‖Atilde‖ ^ 2) ^ 2 * ⟪x, v j⟫_ℝ ^ 2 :=
    hx_sum.mul_left _
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hbound] with M hM hMb
  have hpos : 0 < (1 - M) * ψ (1 - M) := mul_pos (sub_pos.mpr hM.2) (hψ.pos (sub_pos.mpr hM.2))
  have hfM_sum : Summable fun j ↦ f M j ⟪x, v j⟫_ℝ ^ 2 := by
    have hdom : Summable fun j ↦
        2 * (c j ^ 2 * ((1 - M) * ψ (1 - M)) ^ 2) +
          2 * ((1 + ‖Atilde‖ ^ 2) ^ 2 * ⟪x, v j⟫_ℝ ^ 2) :=
      ((hc.mul_right _).mul_left 2).add (hlin_sum.mul_left 2)
    refine hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    have herr_sq : (f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 ≤
        c j ^ 2 * ((1 - M) * ψ (1 - M)) ^ 2 := by
      rw [← sq_abs (f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMb j) 2
    have hlin_abs : |1 - σ j ^ 2| ≤ 1 + ‖Atilde‖ ^ 2 := by
      calc
        |1 - σ j ^ 2| ≤ |1| + |σ j ^ 2| := abs_sub _ _
        _ = 1 + σ j ^ 2 := by rw [abs_one, abs_of_nonneg (sq_nonneg _)]
        _ ≤ 1 + ‖Atilde‖ ^ 2 :=
          add_le_add_right
            (pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2) 1
    have hlin_sq : ((1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 ≤ (1 + ‖Atilde‖ ^ 2) ^ 2 * ⟪x, v j⟫_ℝ ^ 2 := by
      rw [mul_pow, ← sq_abs (1 - σ j ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hlin_abs 2) (sq_nonneg _)
    calc
      f M j ⟪x, v j⟫_ℝ ^ 2
        = ((f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) +
            (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 := by ring_nf
      _ ≤ 2 * (f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 +
            2 * ((1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) ^ 2 := by
          nlinarith [sq_nonneg
            ((f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ)]
      _ ≤ 2 * (c j ^ 2 * ((1 - M) * ψ (1 - M)) ^ 2) +
            2 * ((1 + ‖Atilde‖ ^ 2) ^ 2 * ⟪x, v j⟫_ℝ ^ 2) := by
          gcongr
  have hsum := hasSum_norm_sq_gramOp_sub_diagPhi h hx hfM_sum
  have hmaj : HasSum (fun j ↦ c j ^ 2 * ((1 - M) * ψ (1 - M)) ^ 2)
      ((∑' j, c j ^ 2) * ((1 - M) * ψ (1 - M)) ^ 2) := by
    simpa only [← tsum_mul_right] using (hc.mul_right (((1 - M) * ψ (1 - M)) ^ 2)).hasSum
  have hle_sq :
      ‖gramOp Atilde x - iResNetPhi (orthonormalDiagMap v (f M)) x‖ ^ 2 ≤
        (Real.sqrt (∑' j, c j ^ 2) * ((1 - M) * ψ (1 - M))) ^ 2 := by
    have h1 := hasSum_le (fun j ↦ ?_) hsum hmaj
    · rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    · rw [← sq_abs (f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMb j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hpos.le) two_ne_zero).mp hle_sq

/-- For finite index types `ι`, a uniform coordinate bound constant over `j` implies the local
approximation property for the diagonal iResNet at `x ∈ (ker Atilde)ᗮ`. -/
theorem hasLocalApproxProperty_diag_of_uniform_bound [Finite ι] {Atilde : X →L[ℝ] Y}
    {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {f : ℝ → ι → ℝ → ℝ}
    {ψ : ℝ → ℝ} {x : X} (hψ : Real.IsIndexFunction ψ)
    (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) {C : ℝ}
    (hbound : ∀ᶠ M in 𝓝[<] 1, ∀ j,
      |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤ C * ((1 - M) * ψ (1 - M))) :
    HasLocalApproxProperty Atilde (fun M ↦ orthonormalDiagMap v (f M)) ψ x :=
  hasLocalApproxProperty_diag_of_summable_bound h hψ hx (c := fun _ ↦ C) Summable.of_finite hbound

/-- For finite index types `ι`, the local approximation property for a diagonal iResNet at
`x ∈ (ker Atilde)ᗮ` is equivalent to `Real.IsIndexFunction ψ` together with the coordinatewise
big-`O` condition for every `j : ι`. -/
theorem hasLocalApproxProperty_diag_iff_coord [Finite ι] {Atilde : X →L[ℝ] Y}
    {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {f : ℝ → ι → ℝ → ℝ}
    {ψ : ℝ → ℝ} {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    HasLocalApproxProperty Atilde (fun M ↦ orthonormalDiagMap v (f M)) ψ x ↔
      Real.IsIndexFunction ψ ∧
        ∀ j, (fun M ↦ f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ) =O[𝓝[<] 1]
          fun M ↦ (1 - M) * ψ (1 - M) := by
  constructor
  · intro happrox
    refine ⟨happrox.1, ?_⟩
    exact isBigO_coord_of_hasLocalApproxProperty h happrox hx
      (Filter.Eventually.of_forall fun _ ↦ Summable.of_finite)
  · rintro ⟨hψ, hcoord⟩
    have hex : ∀ j : ι, ∃ C : ℝ, ∀ᶠ M in 𝓝[<] 1,
        |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤ C * |(1 - M) * ψ (1 - M)| := by
      intro j
      obtain ⟨C, hCj⟩ := (hcoord j).bound
      exact ⟨C, by simpa only [Real.norm_eq_abs] using hCj⟩
    classical
    let Cj : ι → ℝ := fun j ↦ Classical.choose (hex j)
    obtain ⟨C, hC_top⟩ := (Set.finite_range Cj).bddAbove
    have hC_ev : ∀ᶠ M in 𝓝[<] 1, ∀ j,
        |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤
          C * ((1 - M) * ψ (1 - M)) := by
      have hall : ∀ᶠ M in 𝓝[<] 1, ∀ j,
          |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ| ≤
            Cj j * |(1 - M) * ψ (1 - M)| :=
        eventually_all.mpr fun j ↦ Classical.choose_spec (hex j)
      filter_upwards [Ico_mem_nhdsLT zero_lt_one, hall] with M hM hMall j
      have hpos : 0 < (1 - M) * ψ (1 - M) :=
        mul_pos (sub_pos.mpr hM.2) (hψ.pos (sub_pos.mpr hM.2))
      have hCj_le : Cj j ≤ C := hC_top ⟨j, rfl⟩
      calc
        |f M j ⟪x, v j⟫_ℝ - (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ|
          ≤ Cj j * |(1 - M) * ψ (1 - M)| := hMall j
        _ = Cj j * ((1 - M) * ψ (1 - M)) := by rw [abs_of_pos hpos]
        _ ≤ C * ((1 - M) * ψ (1 - M)) := mul_le_mul_of_nonneg_right hCj_le hpos.le
    exact hasLocalApproxProperty_diag_of_uniform_bound h hψ hx hC_ev

end KernelAndDiagLocalApprox

/-! ### 3. Componentwise Inversion, Diagonal Bias, and Data-Dependent Filters -/

section DiagBiasAndFilter

variable {ι X : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Coordinatewise axis intercept `b_{L, j} = (Id - g_j)⁻¹(0)` of a contractive diagonal
subnetwork `g j`. -/
noncomputable def diagBiasCoord (g : ι → ℝ → ℝ) {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) (j : ι) : ℝ :=
  iResNetInv (g j) hL (hg j) 0

/-- Definitional formula for `diagBiasCoord`. -/
theorem diagBiasCoord_def (g : ι → ℝ → ℝ) {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) :
    diagBiasCoord g hL hg = fun j ↦ iResNetInv (g j) hL (hg j) 0 := by
  rfl

/-- Evaluation formula for `diagBiasCoord`. -/
@[simp, grind =]
theorem diagBiasCoord_apply (g : ι → ℝ → ℝ) {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) (j : ι) :
    diagBiasCoord g hL hg j = iResNetInv (g j) hL (hg j) 0 := by
  rfl

/-- Quantitative bound on each diagonal bias coordinate:
`|diagBiasCoord g hL hg j| ≤ (1 - L)⁻¹ * |g j 0|`. -/
theorem abs_diagBiasCoord_le (g : ι → ℝ → ℝ) {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) (j : ι) :
    |diagBiasCoord g hL hg j| ≤ (1 - (L : ℝ))⁻¹ * |g j 0| := by
  have hinv0 : iResNetInv (g j) hL (hg j) (iResNetPhi (g j) 0) = 0 :=
    iResNetInv_iResNetPhi (g j) hL (hg j) 0
  have hle := norm_iResNetInv_sub_le hL (hg j) 0 (iResNetPhi (g j) 0)
  rw [diagBiasCoord_apply]
  rw [hinv0, sub_zero, iResNetPhi_apply, zero_sub, zero_sub, neg_neg, Real.norm_eq_abs,
    Real.norm_eq_abs] at hle
  exact hle

/-- Square-summability of `(diagBiasCoord g hL hg j)` from square-summability of `(g j 0)`. -/
theorem summable_diagBiasCoord_sq {g : ι → ℝ → ℝ} {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    Summable fun j ↦ diagBiasCoord g hL hg j ^ 2 := by
  refine (hg0.mul_left ((1 - (L : ℝ))⁻¹ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  calc
    diagBiasCoord g hL hg j ^ 2 = |diagBiasCoord g hL hg j| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 - (L : ℝ))⁻¹ * |g j 0|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_diagBiasCoord_le g hL hg j) 2
    _ = (1 - (L : ℝ))⁻¹ ^ 2 * g j 0 ^ 2 := by rw [mul_pow, sq_abs]

/-- Ambient bias vector `b_L = ∑' j, diagBiasCoord g hL hg j • v j` of a diagonal iResNet. -/
noncomputable def diagBiasVec {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2) : X :=
  ((orthonormalHilbertBasis hv).repr.symm
    ⟨fun j ↦ diagBiasCoord g hL hg j, memℓp_gen (by
      simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
        summable_diagBiasCoord_sq hL hg hg0)⟩ : X)

/-- Unconditional series expansion of `diagBiasVec`. -/
theorem hasSum_diagBiasVec {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    HasSum (fun j ↦ diagBiasCoord g hL hg j • v j) (diagBiasVec hv hL hg hg0) := by
  have hsum := (Submodule.span ℝ (Set.range v)).topologicalClosure.subtypeL.hasSum
    ((orthonormalHilbertBasis hv).hasSum_repr_symm
      ⟨fun j ↦ diagBiasCoord g hL hg j, memℓp_gen (by
        simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
          summable_diagBiasCoord_sq hL hg hg0)⟩)
  refine hsum.congr_fun fun j ↦ ?_
  change diagBiasCoord g hL hg j • v j =
    (Submodule.span ℝ (Set.range v)).topologicalClosure.subtypeL
      (diagBiasCoord g hL hg j • orthonormalHilbertBasis hv j)
  rw [map_smul, Submodule.subtypeL_apply, coe_orthonormalHilbertBasis]

/-- Series formula for `diagBiasVec`. -/
theorem diagBiasVec_def {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    diagBiasVec hv hL hg hg0 = ∑' j, diagBiasCoord g hL hg j • v j :=
  (hasSum_diagBiasVec hv hL hg hg0).tsum_eq.symm

/-- Coordinate extraction `⟪diagBiasVec hv hL hg hg0, v j⟫_ℝ = diagBiasCoord g hL hg j`. -/
theorem inner_diagBiasVec {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2)
    (j : ι) :
    ⟪diagBiasVec hv hL hg hg0, v j⟫_ℝ = diagBiasCoord g hL hg j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then diagBiasCoord g hL hg j else 0)
      ⟪v j, diagBiasVec hv hL hg hg0⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_diagBiasVec hv hL hg hg0)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (diagBiasCoord g hL hg j)).unique hsum).symm

/-- Value of the inverse diagonal iResNet at `0`:
`iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) 0 =
diagBiasVec hv hL hg hg0`. -/
theorem iResNetInv_orthonormalDiagMap_zero {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    (hL : L < 1) {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j))
    (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) 0 =
      diagBiasVec hv hL hg hg0 := by
  have hfix_j : ∀ j, g j (diagBiasCoord g hL hg j) = diagBiasCoord g hL hg j := fun j ↦ by
    rw [diagBiasCoord_apply]
    have hphi := iResNetPhi_iResNetInv (g j) hL (hg j) 0
    rw [iResNetPhi_apply, sub_eq_zero] at hphi
    exact hphi.symm
  have hsum_map :
      HasSum (fun j ↦ diagBiasCoord g hL hg j • v j)
        (orthonormalDiagMap v g (diagBiasVec hv hL hg hg0)) := by
    have hsum := hasSum_orthonormalDiagMap hv
      (summable_orthonormalDiagMap_of_lipschitz hv hg hg0 (diagBiasVec hv hL hg hg0))
    refine hsum.congr_fun fun j ↦ ?_
    rw [inner_diagBiasVec hv hL hg hg0 j, hfix_j j]
  have hdiag_fix :
      orthonormalDiagMap v g (diagBiasVec hv hL hg hg0) = diagBiasVec hv hL hg hg0 :=
    hsum_map.unique (hasSum_diagBiasVec hv hL hg hg0)
  have hphi0 :
      iResNetPhi (orthonormalDiagMap v g) (diagBiasVec hv hL hg hg0) = 0 := by
    rw [iResNetPhi_apply, hdiag_fix, sub_self]
  calc
    iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) 0
      = iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0)
          (iResNetPhi (orthonormalDiagMap v g) (diagBiasVec hv hL hg hg0)) := by rw [hphi0]
    _ = diagBiasVec hv hL hg hg0 :=
        iResNetInv_iResNetPhi (orthonormalDiagMap v g) hL
          (lipschitzWith_orthonormalDiagMap hv hg hg0) (diagBiasVec hv hL hg hg0)

/-- Componentwise inversion formula for diagonal iResNets: for every `z : X` and `j : ι`,
`⟪iResNetInv (orthonormalDiagMap v g) hL _ z, v j⟫_ℝ = iResNetInv (g j) hL (hg j) ⟪z, v j⟫_ℝ`. -/
theorem inner_iResNetInv_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    (hL : L < 1) {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j))
    (hg0 : Summable fun j ↦ g j 0 ^ 2) (z : X) (j : ι) :
    ⟪iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) z,
        v j⟫_ℝ =
      iResNetInv (g j) hL (hg j) ⟪z, v j⟫_ℝ := by
  let xbar :=
    iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) z
  have hphi : xbar - orthonormalDiagMap v g xbar = z := by
    rw [← iResNetPhi_apply]
    exact iResNetPhi_iResNetInv (orthonormalDiagMap v g) hL
      (lipschitzWith_orthonormalDiagMap hv hg hg0) z
  have hcoord := (eq_of_sub_orthonormalDiagMap_eq hv
    (summable_orthonormalDiagMap_of_lipschitz hv hg hg0 xbar) hphi).1 j
  rw [← iResNetPhi_apply (g j)] at hcoord
  have hinv := congrArg (iResNetInv (g j) hL (hg j)) hcoord
  rwa [iResNetInv_iResNetPhi (g j) hL (hg j)] at hinv

/-- Data-dependent spectral filter expansion with bias for `z ∈ closure (span ℝ (range v))`:
if `iResNetInv (g j) hL (hg j) s - diagBiasCoord g hL hg j = rL (σ j ^ 2) s * s`, then
`iResNetInv (orthonormalDiagMap v g) hL _ z - diagBiasVec ...` expands unconditionally as
`∑' j, (rL (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) • v j`. -/
theorem hasSum_iResNetInv_orthonormalDiagMap_sub_diagBiasVec {v : ι → X} (hv : Orthonormal ℝ v)
    {L : ℝ≥0} (hL : L < 1) {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j))
    (hg0 : Summable fun j ↦ g j 0 ^ 2) (σ : ι → ℝ) (rL : ℝ → ℝ → ℝ)
    (hr : ∀ j s, iResNetInv (g j) hL (hg j) s - diagBiasCoord g hL hg j = rL (σ j ^ 2) s * s)
    {z : X} (hz : z ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    HasSum (fun j ↦ (rL (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) • v j)
      (iResNetInv (orthonormalDiagMap v g) hL
        (lipschitzWith_orthonormalDiagMap hv hg hg0) z - diagBiasVec hv hL hg hg0) := by
  let xbar :=
    iResNetInv (orthonormalDiagMap v g) hL (lipschitzWith_orthonormalDiagMap hv hg hg0) z
  have hphi : xbar - orthonormalDiagMap v g xbar = z := by
    rw [← iResNetPhi_apply]
    exact iResNetPhi_iResNetInv (orthonormalDiagMap v g) hL
      (lipschitzWith_orthonormalDiagMap hv hg hg0) z
  have hxbar := hasSum_of_sub_orthonormalDiagMap_eq_of_mem_closure_span hv hz hphi
  have hsub := hxbar.sub (hasSum_diagBiasVec hv hL hg hg0)
  refine hsub.congr_fun fun j ↦ ?_
  rw [← sub_smul, inner_iResNetInv_orthonormalDiagMap hv hL hg hg0 z j, hr j ⟪z, v j⟫_ℝ]

private theorem diagBiasCoord_eq_zero_of_zero {g : ι → ℝ → ℝ} {L : ℝ≥0} (hL : L < 1)
    (hg : ∀ j, LipschitzWith L (g j)) (hg_zero : ∀ j, g j 0 = 0) (j : ι) :
    diagBiasCoord g hL hg j = 0 := by
  rw [diagBiasCoord_apply]
  have hphi0 : iResNetPhi (g j) 0 = 0 := by rw [iResNetPhi_apply, hg_zero j, sub_self]
  have hinv0 := iResNetInv_iResNetPhi (g j) hL (hg j) 0
  rwa [hphi0] at hinv0

/-- Bias-free data-dependent spectral filter expansion for `z ∈ closure (span ℝ (range v))` when
every subnetwork vanishes at `0` (`g j 0 = 0`). -/
theorem hasSum_iResNetInv_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {L : ℝ≥0}
    (hL : L < 1) {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j))
    (hg_zero : ∀ j, g j 0 = 0) {hf : LipschitzWith L (orthonormalDiagMap v g)}
    (σ : ι → ℝ) (rL : ℝ → ℝ → ℝ)
    (hr : ∀ j s, iResNetInv (g j) hL (hg j) s = rL (σ j ^ 2) s * s)
    {z : X} (hz : z ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    HasSum (fun j ↦ (rL (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) • v j)
      (iResNetInv (orthonormalDiagMap v g) hL hf z) := by
  have hg0 : Summable fun j ↦ g j 0 ^ 2 := by
    simp only [hg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero]
  have hbias_j := diagBiasCoord_eq_zero_of_zero hL hg hg_zero
  have hbias_vec : diagBiasVec hv hL hg hg0 = 0 := by
    rw [diagBiasVec_def]
    simp only [hbias_j, zero_smul, tsum_zero]
  have hsub := hasSum_iResNetInv_orthonormalDiagMap_sub_diagBiasVec hv hL hg hg0 σ rL
    (fun j s ↦ by rw [hbias_j j, sub_zero, hr j s]) hz
  rwa [hbias_vec, sub_zero] at hsub

end DiagBiasAndFilter

section DiagReconstructFilter

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Data-dependent spectral filter representation with bias for `iResNetReconstruct Atilde`
along an SVD `(u, v, σ)` of `Atilde`: for every `y : Y`,
`iResNetReconstruct Atilde (orthonormalDiagMap v g) hL _ y - diagBiasVec ...` expands as
`∑' j, (rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j`. -/
theorem hasSum_iResNetReconstruct_sub_diagBiasVec {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg0 : Summable fun j ↦ g j 0 ^ 2)
    (rL : ℝ → ℝ → ℝ)
    (hr : ∀ j s, iResNetInv (g j) hL (hg j) s - diagBiasCoord g hL hg j = rL (σ j ^ 2) s * s)
    (y : Y) :
    HasSum (fun j ↦ (rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (orthonormalDiagMap v g) hL
        (lipschitzWith_orthonormalDiagMap h.orthonormal_right hg hg0) y -
          diagBiasVec h.orthonormal_right hL hg hg0) := by
  have hadj_mem : Atilde.adjoint y ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [h.closure_span_right_eq_orthogonal_ker, Submodule.mem_orthogonal']
    intro k hk
    have hAk : Atilde k = 0 := hk
    rw [adjoint_inner_left, hAk, inner_zero_right]
  have hadj_inner : ∀ j, ⟪Atilde.adjoint y, v j⟫_ℝ = σ j * ⟪y, u j⟫_ℝ := fun j ↦ by
    rw [adjoint_inner_left, h.apply_right j, real_inner_smul_right]
  have hbase := hasSum_iResNetInv_orthonormalDiagMap_sub_diagBiasVec
    h.orthonormal_right hL hg hg0 σ rL hr hadj_mem
  rw [← iResNetReconstruct_apply] at hbase
  refine hbase.congr_fun fun j ↦ ?_
  rw [hadj_inner j, mul_assoc]

/-- Bias-free data-dependent spectral filter expansion for `iResNetReconstruct Atilde` when
`g j 0 = 0` for all `j : ι`. -/
theorem hasSum_iResNetReconstruct_diag {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {L : ℝ≥0} (hL : L < 1) {g : ι → ℝ → ℝ}
    (hg : ∀ j, LipschitzWith L (g j)) (hg_zero : ∀ j, g j 0 = 0)
    {hf : LipschitzWith L (orthonormalDiagMap v g)} (rL : ℝ → ℝ → ℝ)
    (hr : ∀ j s, iResNetInv (g j) hL (hg j) s = rL (σ j ^ 2) s * s) (y : Y) :
    HasSum (fun j ↦ (rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (orthonormalDiagMap v g) hL hf y) := by
  have hg0 : Summable fun j ↦ g j 0 ^ 2 := by
    simp only [hg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero]
  have hbias_j := diagBiasCoord_eq_zero_of_zero hL hg hg_zero
  have hbias_vec : diagBiasVec h.orthonormal_right hL hg hg0 = 0 := by
    rw [diagBiasVec_def]
    simp only [hbias_j, zero_smul, tsum_zero]
  have hsub := hasSum_iResNetReconstruct_sub_diagBiasVec h hL hg hg0 rL
    (fun j s ↦ by rw [hbias_j j, sub_zero, hr j s]) y
  rwa [hbias_vec, sub_zero] at hsub

/-- Original-problem data-dependent filter function `F_L(σ, s) = σ ^ 2 * r_L(σ ^ 2, σ * s)`
for generalized-inverse representations of diagonal iResNet reconstructions. -/
def dataDepFilterF (rL : ℝ → ℝ → ℝ) (σ s : ℝ) : ℝ :=
  σ ^ 2 * rL (σ ^ 2) (σ * s)

/-- Definitional formula for `dataDepFilterF`. -/
theorem dataDepFilterF_def (rL : ℝ → ℝ → ℝ) :
    dataDepFilterF rL = fun σ s ↦ σ ^ 2 * rL (σ ^ 2) (σ * s) := by
  rfl

/-- Evaluation formula for `dataDepFilterF`. -/
@[simp, grind =]
theorem dataDepFilterF_apply (rL : ℝ → ℝ → ℝ) (σ s : ℝ) :
    dataDepFilterF rL σ s = σ ^ 2 * rL (σ ^ 2) (σ * s) := by
  rfl

/-- Original-problem filter expansion of a bias-free diagonal iResNet reconstruction in terms of
`dataDepFilterF`:
`HasSum (fun j ↦ (dataDepFilterF rL (σ j) ⟪y, u j⟫_ℝ * (σ j)⁻¹ * ⟪y, u j⟫_ℝ) • v j)
(iResNetReconstruct Atilde (orthonormalDiagMap v g) hL hf y)`. -/
theorem hasSum_iResNetReconstruct_dataDepFilterF {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {L : ℝ≥0} (hL : L < 1)
    {g : ι → ℝ → ℝ} (hg : ∀ j, LipschitzWith L (g j)) (hg_zero : ∀ j, g j 0 = 0)
    {hf : LipschitzWith L (orthonormalDiagMap v g)} (rL : ℝ → ℝ → ℝ)
    (hr : ∀ j s, iResNetInv (g j) hL (hg j) s = rL (σ j ^ 2) s * s) (y : Y) :
    HasSum
      (fun j ↦ (dataDepFilterF rL (σ j) ⟪y, u j⟫_ℝ * (σ j)⁻¹ * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (orthonormalDiagMap v g) hL hf y) := by
  refine (hasSum_iResNetReconstruct_diag h hL hg hg_zero rL hr y).congr_fun fun j ↦ ?_
  have hσ_ne : σ j ≠ 0 := (h.singularValue_pos j).ne'
  rw [dataDepFilterF_apply]
  congr 1
  field_simp [hσ_ne]

end DiagReconstructFilter

/-! ### 4. Filter-Based Spectral Regularization with Bias -/

section BiasFilterRegularization

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Restored series formula for a linear spectral filter with bias `b`:
`spectralFilterWithBias b h rhat hr y = b + ∑' j, (rhat (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j`. -/
theorem spectralFilterWithBias_apply_tsum {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (b : X) (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) :
    spectralFilterWithBias b h rhat hr y =
      b + ∑' j, (rhat (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j :=
  spectralFilterWithBias_eq_add_tsum b h rhat hr y

/-- **Repaired Filter-Based Spectral Regularization with Bias**: if `rhat L` is piecewise
continuous on `[0, ‖Atilde‖ ^ 2]` for `L ∈ [0, 1)`, converges pointwise at each `σ j ^ 2`
to `(σ j ^ 2)⁻¹`, satisfies uniform stability `σ j ^ 2 * |rhat L (σ j ^ 2)| ≤ C` for some `C > 0`,
and `‖b L‖ → 0` as `L → 1⁻`, then for any `xdag ∈ (ker Atilde)ᗮ`, `‖yd δ - Atilde xdag‖ ≤ δ`,
and parameter choice `L : ℝ → ℝ` into `[0, 1)` with `L δ → 1` and
`δ * √(⨆ i, |rhat (L δ) (σ i ^ 2)|) → 0`, the biased filter reconstruction converges to `xdag`
as `δ → 0⁺`. -/
theorem tendsto_spectralFilterWithBias_repaired {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ → ℝ) (b : ℝ → X)
    (hpc : ∀ L ∈ Set.Ico (0 : ℝ) 1, Real.IsPiecewiseContinuousOn 0 (‖Atilde‖ ^ 2) (rhat L))
    (hpoint : ∀ j, Tendsto (fun L ↦ rhat L (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹))
    {C : ℝ} (hC : 0 < C)
    (hfilt : ∀ L ∈ Set.Ico (0 : ℝ) 1, ∀ j, σ j ^ 2 * |rhat L (σ j ^ 2)| ≤ C)
    (hb : Tendsto (fun L ↦ ‖b L‖) (𝓝[<] 1) (𝓝 0))
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - Atilde xdag‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_param : Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i, |rhat (L δ) (σ i ^ 2)|)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        spectralFilterWithBias (b (L δ)) h (rhat (L δ))
          (h.bddAbove_abs_mul_singularValue
            (h.isPiecewiseContinuousOn_bddAbove_abs (hpc (L δ) (hL_mem δ hδ)))) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) :=
  h.tendsto_spectralFilterWithBias_of_piecewiseContinuous rhat b hpc hpoint hC.le hfilt hb hx hyd
    hL_mem hL_lim hL_param

end BiasFilterRegularization

/-! ### 5. Empirical Approximation and Reconstruction Loss Functionals -/

section NumericalLossFunctionals

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-sample approximation error `‖iResNetPhi f x - gramOp Atilde x‖` for testing the
local approximation property on a fixed sample `x : X`. -/
noncomputable def sampleApproxError (Atilde : X →L[ℝ] Y) (f : X → X) (x : X) : ℝ :=
  ‖iResNetPhi f x - gramOp Atilde x‖

/-- Definitional formula for `sampleApproxError`. -/
theorem sampleApproxError_def (Atilde : X →L[ℝ] Y) (f : X → X) :
    sampleApproxError Atilde f = fun x ↦ ‖iResNetPhi f x - gramOp Atilde x‖ := by
  rfl

/-- Evaluation formula for `sampleApproxError` in simp-normal form. -/
@[simp, grind =]
theorem sampleApproxError_apply (Atilde : X →L[ℝ] Y) (f : X → X) (x : X) :
    sampleApproxError Atilde f x = ‖x - f x - Atilde.adjoint (Atilde x)‖ := by
  rfl

/-- `sampleApproxError` is always nonnegative. -/
theorem sampleApproxError_nonneg (Atilde : X →L[ℝ] Y) (f : X → X) (x : X) :
    0 ≤ sampleApproxError Atilde f x :=
  norm_nonneg _

/-- Mean approximation error `N⁻¹ * ∑ i, ‖iResNetPhi f (xData i) - gramOp Atilde (xData i)‖`
over a finite dataset `xData : Fin N → X`. -/
noncomputable def meanApproxError {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, sampleApproxError Atilde f (xData i)

/-- Definitional formula for `meanApproxError`. -/
theorem meanApproxError_def {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) :
    meanApproxError Atilde f =
      fun xData : Fin N → X ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, sampleApproxError Atilde f (xData i) := by
  rfl

/-- Evaluation formula for `meanApproxError` in simp-normal form. -/
@[simp, grind =]
theorem meanApproxError_apply {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) :
    meanApproxError Atilde f xData =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖xData i - f (xData i) - Atilde.adjoint (Atilde (xData i))‖ := by
  rfl

/-- `meanApproxError` is always nonnegative. -/
theorem meanApproxError_nonneg {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) : 0 ≤ meanApproxError Atilde f xData :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sampleApproxError_nonneg Atilde f (xData i))

/-- Empirical noisy approximation training loss
`N⁻¹ * ∑ i, ‖iResNetPhi f (xData i) - gramOp Atilde (xData i) - η i‖ ^ 2` with additive sample
noise `η : Fin N → X`. -/
noncomputable def noisyApproxTrainingLoss {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData η : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖iResNetPhi f (xData i) - gramOp Atilde (xData i) - η i‖ ^ 2

/-- Definitional formula for `noisyApproxTrainingLoss`. -/
theorem noisyApproxTrainingLoss_def {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) :
    noisyApproxTrainingLoss Atilde f = fun xData η : Fin N → X ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖iResNetPhi f (xData i) - gramOp Atilde (xData i) - η i‖ ^ 2 := by
  rfl

/-- Evaluation formula for `noisyApproxTrainingLoss` in simp-normal form. -/
@[simp, grind =]
theorem noisyApproxTrainingLoss_apply {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData η : Fin N → X) :
    noisyApproxTrainingLoss Atilde f xData η =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖xData i - f (xData i) - Atilde.adjoint (Atilde (xData i)) - η i‖ ^ 2 := by
  rfl

/-- `noisyApproxTrainingLoss` is always nonnegative. -/
theorem noisyApproxTrainingLoss_nonneg {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData η : Fin N → X) : 0 ≤ noisyApproxTrainingLoss Atilde f xData η :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- In the noise-free case `η = 0`, `noisyApproxTrainingLoss` coincides with
`approxTrainingLoss`. -/
theorem noisyApproxTrainingLoss_zero_eq {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) :
    noisyApproxTrainingLoss Atilde f xData 0 = approxTrainingLoss Atilde f xData := by
  rw [noisyApproxTrainingLoss_def, approxTrainingLoss_def]
  simp only [Pi.zero_apply, sub_zero]

/-- Averaged squared reconstruction error
`N⁻¹ * ∑ i, ‖xData i - iResNetInv f hL hf (gramOp Atilde (xData i) + η i)‖ ^ 2` over a finite
test dataset `xData : Fin N → X` with additive noise `η : Fin N → X`. -/
noncomputable def meanRecoSqError {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) (xData η : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖xData i - iResNetInv f hL hf (gramOp Atilde (xData i) + η i)‖ ^ 2

/-- Definitional formula for `meanRecoSqError`. -/
theorem meanRecoSqError_def {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) :
    meanRecoSqError Atilde f hL hf = fun xData η : Fin N → X ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖xData i - iResNetInv f hL hf (gramOp Atilde (xData i) + η i)‖ ^ 2 := by
  rfl

/-- Evaluation formula for `meanRecoSqError` in simp-normal form. -/
@[simp, grind =]
theorem meanRecoSqError_apply {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (xData η : Fin N → X) :
    meanRecoSqError Atilde f hL hf xData η =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖xData i - iResNetInv f hL hf (Atilde.adjoint (Atilde (xData i)) + η i)‖ ^ 2 := by
  rfl

/-- `meanRecoSqError` is always nonnegative. -/
theorem meanRecoSqError_nonneg {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (xData η : Fin N → X) :
    0 ≤ meanRecoSqError Atilde f hL hf xData η :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end NumericalLossFunctionals

end Papers.arxiv_2306_01335

end
