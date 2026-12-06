module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Morrison, Benjamin P. Russo,
   Yingzhao Lian, Rushikesh Kamalapurkar, "Fault Detection via Occupation Kernel Principal
   Component Analysis", arXiv:2303.11138 (v2), https://arxiv.org/abs/2303.11138, DOI:
   https://doi.org/10.1109/LCSYS.2023.3287568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.InnerProductSpace.OccupationKernel.CovariancePCA
public import Papers.arxiv_2303_11138.KernelsAndKPCA

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Occupation Kernel Principal Component Analysis and Fault Detection

This module formalizes Section 3 (Occupation Kernel PCA and OKPCA for Fault Detection) of
Morrison, Russo, Lian, and Kamalapurkar, *Fault Detection via Occupation Kernel Principal
Component Analysis* (`arXiv:2303.11138v2`), together with an intended-domain fault-detection
witness in a Gaussian radial basis function reproducing kernel Hilbert space on $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2303_11138.trajOccupationFunctional`,
  `Papers.arxiv_2303_11138.trajOccupationKernel`,
  `Papers.arxiv_2303_11138.exists_uniform_bound_trajOccupationFunctional_of_isCompact`:
  occupation functional, uniform operator-norm bound on compact subsets, and Riesz-representer
  occupation kernel $\Gamma_\gamma \in H$ for continuous trajectories on $[0, T]$.
* `Papers.arxiv_2303_11138.trajOccupationKernel_apply`: pointwise integral representation
  $\Gamma_\gamma(x) = \int_0^T K(x, \gamma(t))\,dt$.
* `Papers.arxiv_2303_11138.trajectoryCovOp`, `Papers.arxiv_2303_11138.centeredTrajectoryCovOp`,
  `Papers.arxiv_2303_11138.trajNonlinearPrincipalComponent`: trajectory covariance operators and
  nonlinear principal components on trajectory spaces.
* `Papers.arxiv_2303_11138.occGramMatrix`, `Papers.arxiv_2303_11138.centeredOccGramMatrix`,
  `Papers.arxiv_2303_11138.posSemidef_centeredOccGramMatrix`,
  `Papers.arxiv_2303_11138.centeredOccGram_matrixFormCoefficients`,
  `Papers.arxiv_2303_11138.exists_centeredOccGram_eigenvector_decomp`,
  `Papers.arxiv_2303_11138.centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`,
  `Papers.arxiv_2303_11138.okpcaPrincipalVectors`: occupation-kernel feature map, centered Gram
  matrix $\tilde{K}_\Gamma = (J_M - I) K (J_M - I)$, matrix-form eigenvector reduction,
  eigenfunction reconstruction for the centered trajectory covariance operator, and canonical
  orthonormal principal vectors.
* `Papers.arxiv_2303_11138.okpcaReconstructionError`,
  `Papers.arxiv_2303_11138.okpcaReconstructionError_eq_double_integral`,
  `Papers.arxiv_2303_11138.okpcaReconstructionError_eq_inner`,
  `Papers.arxiv_2303_11138.okpcaReconstructionError_eq_dist_sq_proj`: Hoffman reconstruction
  error for trajectories, its four-term double-integral Gram expansion, inner-product form, and
  orthogonal-projection distance characterization.
* `Papers.arxiv_2303_11138.IsEpsFaultyTrajectory`,
  `Papers.arxiv_2303_11138.empiricalFaultThreshold`,
  `Papers.arxiv_2303_11138.not_isEpsFaulty_training_of_one_lt_multiplier`,
  `Papers.arxiv_2303_11138.okpca_gaussian_nonvacuity_witness`: $\varepsilon$-faultiness predicate,
  empirical maximum-training-error threshold rule, zero-training-false-positive theorem, and a
  concrete Gaussian RKHS separation witness.

## Source correspondence

From `main.tex`:

* Section 3, Definition 4 (`main.tex:122-124`): `trajOccupationFunctional`,
  `trajOccupationKernel`, `trajOccupationKernel_spec`,
  `exists_uniform_bound_trajOccupationFunctional_of_isCompact`.
* Section 3, Proposition 1 (`main.tex:126-139`):
  `trajOccupationKernel_apply`, `trajOccupationKernel_apply_eqOn`.
* Section 3, Definition 5 (`main.tex:141-144`): `trajectoryCovOp`, `centeredTrajectoryCovOp`,
  `centeredTrajectoryCovOp_eq_trajectoryCovOp_of_sum_eq_zero`.
* Section 3, Definition 6 (`main.tex:147-149`): `trajNonlinearPrincipalComponent`,
  `trajNonlinearPrincipalComponent_sum_smul`.
* Section 3, Proposition 2 (`main.tex:151-165`): `occFeatureMap`, `occFeatureMap_isKernelFunction`,
  `occGramMatrix`, `centeredOccGramMatrix`, `centeredOccGramMatrix_eq_sub_one_mul`,
  `posSemidef_centeredOccGramMatrix`, `centeredOccGram_matrixFormCoefficients`,
  `exists_centeredOccGram_eigenvector_decomp`,
  `centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`, `okpcaPrincipalVectors`.
* Section 3.1, Definition 7 (Eq. (4), `main.tex:168-173`):
  `trajFeatureCenter`, `centeredTrajFeature`, `okpcaReconstructionError`.
* Section 3.1, Remark 2 (`main.tex:175-192`): `norm_sq_centeredOccFeature_eq`,
  `inner_centeredOccFeature_principalVector_of_eigenvector`,
  `inner_trajOccupationKernel_eq_double_integral`, `okpcaReconstructionError_eq_double_integral`.
* Section 3.1, Remark 3 (`main.tex:194-199`): `okpcaReconstructionError_eq_inner`,
  `okpcaReconstructionError_eq_dist_sq_proj`, `okpcaReconstructionError_nonneg`,
  `okpcaReconstructionError_eq_zero_iff`.
* Section 3.1, Definition 8 and Remark 4 (`main.tex:201-206`): `IsEpsFaultyTrajectory`,
  `empiricalFaultThreshold`, `not_isEpsFaulty_training_of_one_lt_multiplier`,
  `okpcaReconstructionError_timeReverse_test`.

## Formalization notes

* Section 3, Proposition 2 (`main.tex:151-161`) applies the centered Gram matrix $\tilde{K}_\Gamma$
  to an uncentered trajectory family $\Gamma = \{\gamma_i\}_{i=1}^M$ while writing $C_\Gamma$ for
  the covariance operator; when $\sum_{i=1}^M \Gamma_{\gamma_i} \ne 0$, the reconstructed vector
  $v^{(k)} = \sum_{i=1}^M \alpha_i^{(k)} \Gamma_{\gamma_i}$ is an eigenfunction of the centered
  trajectory covariance operator `centeredTrajectoryCovOp` with eigenvalue $\lambda_k / M$
  (`centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`) rather than the uncentered
  `trajectoryCovOp` of Definition 5, and $\lambda_k$ in $\lambda_k \langle \alpha^{(k)},
  \alpha^{(k)} \rangle = 1$ (indexed over $\mathbb{R}^M$ rather than $\mathbb{R}^n$) denotes the
  centered-Gram eigenvalue $\tilde{K}_\Gamma \alpha^{(k)} = \lambda_k \alpha^{(k)}$. See
  `Papers.arxiv_2303_11138.Errata` for compiling counterexamples and sharp repairs.
* Utility helpers `ContinuousMap.timeReverse`, `Matrix.IsHermitian.centerGram`,
  `occupationFunctional`, `occupationKernel`, and `AffineLinearRKHS` are scoped under
  `namespace Papers.arxiv_2303_11138`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11138

open PaperLib
open scoped Real InnerProductSpace ComplexOrder Matrix

/-- Reversal of a continuous trajectory `γ : C(Set.Icc a b, X)` sending `t ↦ γ (a + b - t)`. -/
@[expose] def ContinuousMap.timeReverse {a b : ℝ} {X : Type*} [TopologicalSpace X]
    (γ : C(Set.Icc a b, X)) : C(Set.Icc a b, X) where
  toFun t := γ ⟨a + b - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
  continuous_toFun :=
    γ.continuous.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)

/-- Double-centering preserves Hermitian symmetry (dot-notation bridge to
`PaperLib.Matrix.IsHermitian.centerGram`). -/
theorem Matrix.IsHermitian.centerGram {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}
    (hK : K.IsHermitian) : (PaperLib.Matrix.centerGram K).IsHermitian :=
  PaperLib.Matrix.IsHermitian.centerGram hK

section OccupationKernel

variable {X : Type*} [TopologicalSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

omit [TopologicalSpace X] in
/-- Symmetry of the scalar reproducing kernel `RKHS.kernel H x y 1 = RKHS.kernel H y x 1`
over `ℝ`. -/
theorem kernel_one_symm (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have hadj : ((RKHS.kernel H y x).adjoint 1 : ℝ) = RKHS.kernel H x y 1 :=
    congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) ((RKHS.isHermitian_kernel H).apply x y)
  have hin := ContinuousLinearMap.adjoint_inner_right (RKHS.kernel H y x) (1 : ℝ) (1 : ℝ)
  rw [hadj] at hin
  simpa [RCLike.inner_apply'] using hin

private lemma continuous_comp_projIcc {T : ℝ} (hT : 0 ≤ T) (γ : C(Set.Icc (0 : ℝ) T, X))
    {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ f (γ (Set.projIcc 0 T hT t))) :=
  hf.comp (γ.continuous.comp continuous_projIcc)

private lemma exists_norm_eval_bound (hc : ∀ g : H, Continuous g) {T : ℝ}
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Set.Icc (0 : ℝ) T, ‖RKHS.eval H (γ t)‖ ≤ C := by
  have hpt :
      ∀ g : H, ∃ C : ℝ, ∀ t : Set.Icc (0 : ℝ) T, ‖RKHS.eval H (γ t) g‖ ≤ C := by
    intro g
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ ‖RKHS.eval H (γ t) g‖) := by
      simp_rw [RKHS.eval_apply]
      exact ((hc g).comp γ.continuous).norm
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    exact ⟨C, fun t ↦ hC ⟨t, Set.mem_univ t, rfl⟩⟩
  obtain ⟨C, hC⟩ :=
    banach_steinhaus (g := fun t : Set.Icc (0 : ℝ) T ↦ RKHS.eval H (γ t)) hpt
  exact ⟨max C 0, le_max_right C 0, fun t ↦ (hC t).trans (le_max_left C 0)⟩

/-- The bounded linear occupation functional
`g ↦ ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))` on an RKHS `H` of continuous functions
over `X` for a trajectory `γ : C(Set.Icc (0 : ℝ) T, X)`. -/
def occupationFunctional (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : H →L[ℝ] ℝ :=
  let hbound := exists_norm_eval_bound H hc γ
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))
      map_add' := fun g₁ g₂ ↦ by
        simp only [RKHS.coe_add, Pi.add_apply]
        exact intervalIntegral.integral_add
          ((continuous_comp_projIcc hT γ (hc g₁)).intervalIntegrable 0 T)
          ((continuous_comp_projIcc hT γ (hc g₂)).intervalIntegrable 0 T)
      map_smul' := fun r g ↦ by
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul r _ }
    (hbound.choose * T)
    (fun g ↦ by
      have hC_le : ∀ t : Set.Icc (0 : ℝ) T, ‖RKHS.eval H (γ t)‖ ≤ hbound.choose :=
        hbound.choose_spec.2
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) T,
          ‖g (γ (Set.projIcc 0 T hT t))‖ ≤ hbound.choose * ‖g‖ := by
        intro t _
        calc ‖g (γ (Set.projIcc 0 T hT t))‖
            = ‖RKHS.eval H (γ (Set.projIcc 0 T hT t)) g‖ := by rw [RKHS.eval_apply]
          _ ≤ ‖RKHS.eval H (γ (Set.projIcc 0 T hT t))‖ * ‖g‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ hbound.choose * ‖g‖ :=
              mul_le_mul_of_nonneg_right (hC_le _) (norm_nonneg g)
      calc ‖∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))‖
          ≤ (hbound.choose * ‖g‖) * |T - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = hbound.choose * T * ‖g‖ := by
            rw [sub_zero, abs_of_nonneg hT]; ring)

variable {H}

/-- Evaluation formula for `RKHS.occupationFunctional`. -/
@[simp]
theorem occupationFunctional_apply (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (g : H) :
    occupationFunctional H hc hT γ g =
      ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t)) := by
  unfold occupationFunctional
  exact LinearMap.mkContinuous_apply _ _ _ g

/-- Evaluation of `RKHS.occupationFunctional` along an ambient curve `γ₀ : ℝ → X`
agreeing with `γ` on `Set.Icc 0 T`. -/
theorem occupationFunctional_apply_eqOn (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), γ₀ t = γ ⟨t, ht⟩) (g : H) :
    occupationFunctional H hc hT γ g = ∫ t in (0 : ℝ)..T, g (γ₀ t) := by
  rw [occupationFunctional_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT] at ht
  rw [Set.projIcc_of_mem hT ht', hγ t ht']

/-- Operator-norm bound on `RKHS.occupationFunctional` from a uniform evaluation-functional bound
along `γ`. -/
theorem norm_occupationFunctional_le_of_norm_eval_le (hc : ∀ g : H, Continuous g) {T : ℝ}
    (hT : 0 ≤ T) {C : ℝ} (hC : 0 ≤ C) (γ : C(Set.Icc (0 : ℝ) T, X))
    (heval : ∀ t : Set.Icc (0 : ℝ) T, ‖RKHS.eval H (γ t)‖ ≤ C) :
    ‖occupationFunctional H hc hT γ‖ ≤ C * (T - 0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (sub_nonneg.mpr hT)) fun g ↦ ?_
  rw [occupationFunctional_apply]
  have hpt :
      ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖g (γ (Set.projIcc 0 T hT t))‖ ≤ C * ‖g‖ := by
    intro t _
    calc ‖g (γ (Set.projIcc 0 T hT t))‖
        = ‖RKHS.eval H (γ (Set.projIcc 0 T hT t)) g‖ := by rw [RKHS.eval_apply]
      _ ≤ ‖RKHS.eval H (γ (Set.projIcc 0 T hT t))‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right (heval _) (norm_nonneg g)
  calc ‖∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))‖
      ≤ (C * ‖g‖) * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = C * (T - 0) * ‖g‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hT)]; ring

variable (H) in
/-- The occupation kernel `Γ_γ ∈ H` associated with a continuous trajectory
`γ : C(Set.Icc (0 : ℝ) T, X)`, defined as the Riesz representative of
`RKHS.occupationFunctional H hc hT γ`. -/
def occupationKernel (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : H :=
  (InnerProductSpace.toDual ℝ H).symm (occupationFunctional H hc hT γ)

/-- Riesz representation characterization of `RKHS.occupationKernel`. -/
theorem inner_occupationKernel (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (g : H) :
    ⟪g, occupationKernel H hc hT γ⟫_ℝ =
      ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t)) := by
  rw [real_inner_comm, occupationKernel, InnerProductSpace.toDual_symm_apply,
    occupationFunctional_apply]

/-- Pointwise integral representation of `RKHS.occupationKernel`. -/
theorem occupationKernel_apply (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (x : X) :
    occupationKernel H hc hT γ x =
      ∫ t in (0 : ℝ)..T, RKHS.kernel H x (γ (Set.projIcc 0 T hT t)) 1 := by
  have hrep : occupationKernel H hc hT γ x =
      ⟪RKHS.kerFun H x (1 : ℝ), occupationKernel H hc hT γ⟫_ℝ := by
    rw [RKHS.kerFun_inner]
    simp
  rw [hrep, inner_occupationKernel hc hT γ (RKHS.kerFun H x (1 : ℝ))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RKHS.kerFun_apply, kernel_one_symm]

/-- Pointwise integral representation of `RKHS.occupationKernel` along an ambient curve
`γ₀ : ℝ → X` agreeing with `γ` on `Set.Icc 0 T`. -/
theorem occupationKernel_apply_eqOn (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), γ₀ t = γ ⟨t, ht⟩) (x : X) :
    occupationKernel H hc hT γ x = ∫ t in (0 : ℝ)..T, RKHS.kernel H x (γ₀ t) 1 := by
  rw [occupationKernel_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT] at ht
  rw [Set.projIcc_of_mem hT ht', hγ t ht']

/-- Time-reversal invariance of `RKHS.occupationKernel`. -/
theorem occupationKernel_timeReverse (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    occupationKernel H hc hT (ContinuousMap.timeReverse γ) = occupationKernel H hc hT γ := by
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [inner_occupationKernel, inner_occupationKernel]
  have hcongr :
      (∫ t in (0 : ℝ)..T, g (ContinuousMap.timeReverse γ (Set.projIcc 0 T hT t))) =
        ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT (T - t))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT] at ht
    have hsub : T - t ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    rw [Set.projIcc_of_mem hT ht', Set.projIcc_of_mem hT hsub]
    change g (γ ⟨0 + T - t, _⟩) = g (γ ⟨T - t, hsub⟩)
    exact congrArg (fun u ↦ g (γ u)) (Subtype.ext (by ring))
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (f := fun t ↦ g (γ (Set.projIcc 0 T hT t))) T, sub_self, sub_zero]

/-- Double-integral formula for the inner product of two occupation kernels on `[0, T]`. -/
theorem occupationKernel_inner_occupationKernel_zero (hc : ∀ g : H, Continuous g) {T : ℝ}
    (hT : 0 ≤ T) (γ₁ γ₂ : C(Set.Icc (0 : ℝ) T, X)) :
    ⟪occupationKernel H hc hT γ₁, occupationKernel H hc hT γ₂⟫_ℝ =
      ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T,
        RKHS.kernel H (γ₁ (Set.projIcc 0 T hT t)) (γ₂ (Set.projIcc 0 T hT τ)) 1 := by
  rw [inner_occupationKernel hc hT γ₂ (occupationKernel H hc hT γ₁)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [occupationKernel_apply hc hT γ₁]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact kernel_one_symm H _ _

end OccupationKernel

section AffineLinear

private lemma posSemidef_affineLinearKernel :
    Matrix.PosSemidef (fun x y : ℝ ↦ x * y + 1) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 1]
  exact TauCeti.posSemidef_of_inner_eq (Φ₀ := φ) fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [φ, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The affine-linear kernel operator `K(x, y) = x * y + 1` on `ℝ` is positive semidefinite. -/
instance instFactPosSemidefAffineLinearKernelOp :
    Fact (TauCeti.positiveDefiniteKernelOperator (fun x y : ℝ ↦ x * y + 1)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_affineLinearKernel⟩

/-- Canonical reproducing kernel Hilbert space on `ℝ` with affine-linear kernel
`K(x, y) = x * y + 1`. -/
abbrev AffineLinearRKHS :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (fun x y : ℝ ↦ x * y + 1))

/-- Pointwise evaluation of the reproducing kernel of `RKHS.AffineLinearRKHS`. -/
theorem kernel_affineLinearRKHS_apply (x y : ℝ) :
    RKHS.kernel AffineLinearRKHS x y 1 = x * y + 1 := by
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Joint continuity of the operator-valued reproducing kernel of `RKHS.AffineLinearRKHS`. -/
theorem continuous_kernel_affineLinearRKHS :
    Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel AffineLinearRKHS p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ RKHS.kernel AffineLinearRKHS p.1 p.2) =
      fun p : ℝ × ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (p.1 * p.2 + 1) := by
    funext p
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact ContinuousLinearMap.ext fun z ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
      ring
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp
    ((continuous_fst.mul continuous_snd).add continuous_const)

end AffineLinear

/-! ### Occupation Kernels and Integral Representation -/

section OccupationKernels

variable {X : Type*} [TopologicalSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The bounded linear *occupation functional* `g ↦ ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))`
on an RKHS `H` of continuous functions over `X` for a trajectory `γ : C(Set.Icc (0 : ℝ) T, X)`
(`0 ≤ T`). -/
@[expose]
def trajOccupationFunctional (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : H →L[ℝ] ℝ :=
  occupationFunctional H hc hT γ

/-- Definitional expansion of `trajOccupationFunctional`. -/
theorem trajOccupationFunctional_def (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    trajOccupationFunctional H hc hT γ = occupationFunctional H hc hT γ := rfl

variable {H} in
/-- Evaluation formula for `trajOccupationFunctional`. -/
@[simp, grind =]
theorem trajOccupationFunctional_apply (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (g : H) :
    trajOccupationFunctional H hc hT γ g =
      ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t)) :=
  occupationFunctional_apply hc hT γ g

/-- The *occupation kernel* `Γ_γ ∈ H` corresponding to a continuous trajectory
`γ : C(Set.Icc (0 : ℝ) T, X)` (`0 ≤ T`), defined as the Riesz representative of
`trajOccupationFunctional H hc hT γ`. -/
@[expose]
def trajOccupationKernel (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : H :=
  occupationKernel H hc hT γ

/-- Definitional expansion of `trajOccupationKernel`. -/
theorem trajOccupationKernel_def (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    trajOccupationKernel H hc hT γ = occupationKernel H hc hT γ := rfl

variable {H} in
/-- Riesz representation characterization of `trajOccupationKernel`:
`⟪g, Γ_γ⟫_ℝ = ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t))` for all `g : H`. -/
@[simp, grind =]
theorem trajOccupationKernel_spec (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (g : H) :
    ⟪g, trajOccupationKernel H hc hT γ⟫_ℝ =
      ∫ t in (0 : ℝ)..T, g (γ (Set.projIcc 0 T hT t)) :=
  inner_occupationKernel hc hT γ g

variable {H} in
/-- Riesz pairing of `trajOccupationKernel` along an ambient curve `γ₀ : ℝ → X` agreeing with
`γ` on `Set.Icc 0 T`. -/
theorem trajOccupationKernel_spec_eqOn (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), γ₀ t = γ ⟨t, ht⟩) (g : H) :
    ⟪g, trajOccupationKernel H hc hT γ⟫_ℝ = ∫ t in (0 : ℝ)..T, g (γ₀ t) := by
  rw [trajOccupationKernel_spec, ← occupationFunctional_apply hc hT γ g]
  exact occupationFunctional_apply_eqOn hc hT γ hγ g

variable {H} in
/-- Pointwise integral representation of `trajOccupationKernel`:
`Γ_γ(x) = ∫ t in (0 : ℝ)..T, RKHS.kernel H x (γ (Set.projIcc 0 T hT t)) 1`. -/
theorem trajOccupationKernel_apply (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) (x : X) :
    trajOccupationKernel H hc hT γ x =
      ∫ t in (0 : ℝ)..T, RKHS.kernel H x (γ (Set.projIcc 0 T hT t)) 1 :=
  occupationKernel_apply hc hT γ x

variable {H} in
/-- Pointwise integral representation of `trajOccupationKernel` along an ambient curve
`γ₀ : ℝ → X` agreeing with `γ` on `Set.Icc 0 T`. -/
theorem trajOccupationKernel_apply_eqOn (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), γ₀ t = γ ⟨t, ht⟩) (x : X) :
    trajOccupationKernel H hc hT γ x = ∫ t in (0 : ℝ)..T, RKHS.kernel H x (γ₀ t) 1 :=
  occupationKernel_apply_eqOn hc hT γ hγ x

variable {H} in
/-- Time-reversal invariance of `trajOccupationKernel`: reversing `γ` on `[0, T]` leaves
`trajOccupationKernel` unchanged. -/
@[simp]
theorem trajOccupationKernel_timeReverse (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    trajOccupationKernel H hc hT (ContinuousMap.timeReverse γ) =
      trajOccupationKernel H hc hT γ :=
  occupationKernel_timeReverse hc hT γ

end OccupationKernels

section CompactSubsetOccupationKernel

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- On a compact subset `X ⊂ EuclideanSpace ℝ (Fin n)` (`hX : IsCompact X`), the occupation
functionals `trajOccupationFunctional H hc hT γ` are uniformly bounded in operator norm across
all continuous trajectories `γ : C(Set.Icc (0 : ℝ) T, X)` (via the uniform boundedness
principle applied to point evaluations). -/
theorem exists_uniform_bound_trajOccupationFunctional_of_isCompact
    (hX : IsCompact X) (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ γ : C(Set.Icc (0 : ℝ) T, X), ‖trajOccupationFunctional H hc hT γ‖ ≤ C * T := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hpt : ∀ g : H, ∃ C : ℝ, ∀ x : X, ‖RKHS.eval H x g‖ ≤ C := by
    intro g
    have hcont : Continuous (fun x : X ↦ ‖RKHS.eval H x g‖) := by
      simp_rw [RKHS.eval_apply]
      exact (hc g).norm
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    exact ⟨C, fun x ↦ hC ⟨x, Set.mem_univ x, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun x : X ↦ RKHS.eval H x) hpt
  refine ⟨max C 0, le_max_right C 0, fun γ ↦ ?_⟩
  have heval : ∀ t : Set.Icc (0 : ℝ) T, ‖RKHS.eval H (γ t)‖ ≤ max C 0 :=
    fun t ↦ (hC (γ t)).trans (le_max_left C 0)
  have hbound :=
    norm_occupationFunctional_le_of_norm_eval_le hc hT (le_max_right C 0) γ heval
  simpa only [trajOccupationFunctional_def, sub_zero] using hbound

end CompactSubsetOccupationKernel

/-! ### Trajectory Covariance & Gram Reduction -/

section TrajectoryPCA

variable {X : Type*} [TopologicalSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *trajectory covariance operator* `C_Γ = M⁻¹ • ∑ j, (Φ (γ j) ⊗ Φ (γ j))` for a finite
family of trajectories `γ : Fin M → C(Set.Icc (0 : ℝ) T, X)` and a feature mapping
`Φ : C(Set.Icc (0 : ℝ) T, X) → H`. -/
@[expose]
def trajectoryCovOp {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) : H →L[ℝ] H :=
  InnerProductSpace.featureCovOp (fun j ↦ Φ (γ j))

/-- Definitional expansion of `trajectoryCovOp`. -/
theorem trajectoryCovOp_def {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    trajectoryCovOp Φ γ = InnerProductSpace.featureCovOp (fun j ↦ Φ (γ j)) := rfl

/-- Action of `trajectoryCovOp Φ γ` on `v : H`. -/
@[simp, grind =]
theorem trajectoryCovOp_apply {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (v : H) :
    trajectoryCovOp Φ γ v = ((M : ℝ)⁻¹) • ∑ j : Fin M, ⟪Φ (γ j), v⟫_ℝ • Φ (γ j) := by
  simp [trajectoryCovOp_def, InnerProductSpace.featureCovOp_apply]

/-- The empirical feature center `Φ₀ = M⁻¹ • ∑ j, Φ (γ j)` of a trajectory family `γ` in `H`. -/
@[expose]
def trajFeatureCenter {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) : H :=
  InnerProductSpace.familyMean (fun j ↦ Φ (γ j))

/-- Definitional expansion of `trajFeatureCenter`. -/
theorem trajFeatureCenter_def {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    trajFeatureCenter Φ γ = ((M : ℝ)⁻¹) • ∑ j : Fin M, Φ (γ j) := by
  rw [trajFeatureCenter, InnerProductSpace.familyMean_def, Fintype.card_fin]

/-- The centered trajectory feature `Φ̃(γ_test) = Φ(γ_test) - Φ₀` relative to `γ`. -/
@[expose]
def centeredTrajFeature {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (γ_test : C(Set.Icc (0 : ℝ) T, X)) : H :=
  Φ γ_test - trajFeatureCenter Φ γ

/-- Definitional expansion of `centeredTrajFeature`. -/
theorem centeredTrajFeature_def {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (γ_test : C(Set.Icc (0 : ℝ) T, X)) :
    centeredTrajFeature Φ γ γ_test = Φ γ_test - trajFeatureCenter Φ γ := rfl

/-- On training trajectories `γ j`, `centeredTrajFeature Φ γ (γ j)` agrees with
`InnerProductSpace.centeredFeature (fun i ↦ Φ (γ i)) j`. -/
theorem centeredTrajFeature_train_eq {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (j : Fin M) :
    centeredTrajFeature Φ γ (γ j) = InnerProductSpace.centeredFeature (fun i ↦ Φ (γ i)) j := by
  rw [centeredTrajFeature, trajFeatureCenter, InnerProductSpace.centeredFeature_apply]

/-- When `M ≥ 1`, the centered training trajectory features sum to zero in `H`. -/
theorem sum_centeredTrajFeature_train_eq_zero {T : ℝ} {M : ℕ} [NeZero M]
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    ∑ j : Fin M, centeredTrajFeature Φ γ (γ j) = 0 := by
  simp_rw [centeredTrajFeature_train_eq]
  exact InnerProductSpace.sum_centeredFeature_eq_zero (fun i ↦ Φ (γ i))

/-- The *centered trajectory covariance operator*
`C̃_Γ = M⁻¹ • ∑ j, (centeredTrajFeature Φ γ (γ j) ⊗ centeredTrajFeature Φ γ (γ j))`. -/
@[expose]
def centeredTrajectoryCovOp {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) : H →L[ℝ] H :=
  InnerProductSpace.featureCovOp (fun j ↦ centeredTrajFeature Φ γ (γ j))

/-- Definitional expansion of `centeredTrajectoryCovOp`. -/
theorem centeredTrajectoryCovOp_def {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    centeredTrajectoryCovOp Φ γ =
      InnerProductSpace.featureCovOp (fun j ↦ centeredTrajFeature Φ γ (γ j)) := rfl

/-- When `{Φ (γ j)}` is already centered (`∑ j, Φ (γ j) = 0`), `centeredTrajectoryCovOp Φ γ`
coincides with `trajectoryCovOp Φ γ`. -/
theorem centeredTrajectoryCovOp_eq_trajectoryCovOp_of_sum_eq_zero {T : ℝ} {M : ℕ}
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    (hcenter : ∑ j : Fin M, Φ (γ j) = 0) :
    centeredTrajectoryCovOp Φ γ = trajectoryCovOp Φ γ := by
  have hmean : trajFeatureCenter Φ γ = 0 := by
    rw [trajFeatureCenter_def, hcenter, smul_zero]
  have hfeat : (fun j ↦ centeredTrajFeature Φ γ (γ j)) = fun j ↦ Φ (γ j) := by
    ext j
    simp [centeredTrajFeature_def, hmean]
  rw [centeredTrajectoryCovOp_def, hfeat, trajectoryCovOp_def]

/-- `trajectoryCovOp Φ γ` is positive, has rank at most `M`, and every eigenvector with nonzero
eigenvalue lies in `Submodule.span ℝ (Set.range (fun j ↦ Φ (γ j)))`. -/
theorem trajectoryCovOp_positive_and_finrank {T : ℝ} {M : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    (trajectoryCovOp Φ γ).IsPositive ∧
      Module.finrank ℝ (LinearMap.range (trajectoryCovOp Φ γ).toLinearMap) ≤ M ∧
      ∀ {v : H} {lam : ℝ}, trajectoryCovOp Φ γ v = lam • v → lam ≠ 0 →
        v ∈ Submodule.span ℝ (Set.range fun j ↦ Φ (γ j)) :=
  ⟨InnerProductSpace.isPositive_featureCovOp _,
    (InnerProductSpace.finrank_range_featureCovOp_le (fun j ↦ Φ (γ j))).trans_eq
      (Fintype.card_fin M),
    fun hv hlam ↦ InnerProductSpace.mem_span_of_featureCovOp_apply_eq (fun j ↦ Φ (γ j)) hv hlam⟩

/-- When `M ≥ 1`, `centeredTrajectoryCovOp Φ γ` is positive and has rank at most `M - 1`. -/
theorem centeredTrajectoryCovOp_positive_and_finrank {T : ℝ} {M : ℕ} [NeZero M]
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    (centeredTrajectoryCovOp Φ γ).IsPositive ∧
      Module.finrank ℝ (LinearMap.range (centeredTrajectoryCovOp Φ γ).toLinearMap) ≤ M - 1 :=
  ⟨InnerProductSpace.isPositive_featureCovOp _,
    (InnerProductSpace.finrank_range_featureCovOp_le_sub_one
      (fun j ↦ centeredTrajFeature Φ γ (γ j))
      (sum_centeredTrajFeature_train_eq_zero Φ γ)).trans_eq (by rw [Fintype.card_fin])⟩

/-- The *nonlinear principal component* of `Γ` at a test trajectory `γ` corresponding to `Φ` and
an eigenfunction `v` of the trajectory covariance operator, defined as `⟪v, Φ γ⟫_ℝ`. -/
@[expose]
def trajNonlinearPrincipalComponent {T : ℝ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (v : H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : ℝ :=
  ⟪v, Φ γ⟫_ℝ

/-- Definitional expansion of `trajNonlinearPrincipalComponent`. -/
theorem trajNonlinearPrincipalComponent_def {T : ℝ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (v : H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    trajNonlinearPrincipalComponent Φ v γ = ⟪v, Φ γ⟫_ℝ := rfl

/-- Evaluation of `trajNonlinearPrincipalComponent` for `v = ∑ i, α i • Φ (γ i)`. -/
theorem trajNonlinearPrincipalComponent_sum_smul {T : ℝ} {M : ℕ}
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (α : Fin M → ℝ)
    (γ_test : C(Set.Icc (0 : ℝ) T, X)) :
    trajNonlinearPrincipalComponent Φ (∑ i, α i • Φ (γ i)) γ_test =
      ∑ i : Fin M, α i * ⟪Φ (γ i), Φ γ_test⟫_ℝ := by
  rw [trajNonlinearPrincipalComponent_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

end TrajectoryPCA

section OccupationKernelPCA

variable {X : Type*} [TopologicalSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The occupation-kernel feature map `Φ(γ) = Γ_γ` from `C(Set.Icc (0 : ℝ) T, X)` to `H`. -/
@[expose]
def occFeatureMap (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : H :=
  trajOccupationKernel H hc hT γ

/-- Definitional expansion of `occFeatureMap`. -/
theorem occFeatureMap_def (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    occFeatureMap H hc hT γ = trajOccupationKernel H hc hT γ := rfl

/-- The occupation-kernel pairing `(γ₁, γ₂) ↦ ⟪Γ_{γ₂}, Γ_{γ₁}⟫_ℝ` is a kernel function on
`C(Set.Icc (0 : ℝ) T, X)`. -/
theorem occFeatureMap_isKernelFunction (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    IsKernelFunction (fun γ₁ γ₂ : C(Set.Icc (0 : ℝ) T, X) ↦
      ⟪occFeatureMap H hc hT γ₂, occFeatureMap H hc hT γ₁⟫_ℝ) := by
  rw [isKernelFunction_iff_posSemidef]
  exact TauCeti.posSemidef_of_inner_eq fun _ _ ↦ real_inner_comm _ _

/-- The occupation-kernel Gram matrix `K = (⟪Γ_{γ_i}, Γ_{γ_j}⟫_ℝ)_{i, j = 1}^M`. -/
@[expose]
def occGramMatrix (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.gram ℝ (fun i ↦ occFeatureMap H hc hT (γ i))

/-- Entrywise evaluation of `occGramMatrix`. -/
@[simp, grind =]
theorem occGramMatrix_apply (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (i j : Fin M) :
    occGramMatrix H hc hT γ i j =
      ⟪trajOccupationKernel H hc hT (γ i), trajOccupationKernel H hc hT (γ j)⟫_ℝ := rfl

/-- The centered occupation-kernel Gram matrix `K̃_Γ = K - J_M K - K J_M + J_M K J_M`. -/
@[expose]
def centeredOccGramMatrix (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.centerGram (occGramMatrix H hc hT γ)

/-- Definitional expansion of `centeredOccGramMatrix`. -/
theorem centeredOccGramMatrix_def (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    centeredOccGramMatrix H hc hT γ = Matrix.centerGram (occGramMatrix H hc hT γ) := rfl

/-- Factorization `K̃_Γ = (J_M - I) K (J_M - I)` of `centeredOccGramMatrix`. -/
theorem centeredOccGramMatrix_eq_sub_one_mul (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    {M : ℕ} (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    centeredOccGramMatrix H hc hT γ =
      (Matrix.uniformAveragingMatrix (Fin M) - 1) * occGramMatrix H hc hT γ *
        (Matrix.uniformAveragingMatrix (Fin M) - 1) :=
  Matrix.centerGram_eq_sub_one_mul _

/-- `centeredOccGramMatrix H hc hT γ` is symmetric and positive semidefinite. -/
theorem posSemidef_centeredOccGramMatrix (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    {M : ℕ} (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    (centeredOccGramMatrix H hc hT γ).PosSemidef :=
  PaperLib.Matrix.PosSemidef.centerGram (Matrix.posSemidef_gram ℝ _)

/-- Matrix-form eigenvector equation for centered occupation-kernel PCA: if
`v = ∑ i, α i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i)` satisfies
`centeredTrajectoryCovOp (occFeatureMap H hc hT) γ v = lam • v` with `M ≥ 1`, then
`((M : ℝ) * lam) • (K̃_Γ *ᵥ α) = (K̃_Γ * K̃_Γ) *ᵥ α`, where
`K̃_Γ = centeredOccGramMatrix H hc hT γ`. -/
theorem centeredOccGram_matrixFormCoefficients (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} [NeZero M] (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    {α : Fin M → ℝ} {v : H} {lam : ℝ}
    (hv_sum : v = ∑ i, α i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i))
    (hv_eig : centeredTrajectoryCovOp (occFeatureMap H hc hT) γ v = lam • v) :
    ((M : ℝ) * lam) • (centeredOccGramMatrix H hc hT γ *ᵥ α) =
      (centeredOccGramMatrix H hc hT γ * centeredOccGramMatrix H hc hT γ) *ᵥ α := by
  have hgram :
      Matrix.gram ℝ (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) =
        centeredOccGramMatrix H hc hT γ := by
    simp_rw [centeredTrajFeature_train_eq]
    exact InnerProductSpace.gram_centeredFeature_eq_centerGram (fun i ↦ occFeatureMap H hc hT (γ i))
  have h := InnerProductSpace.mulVec_matrixForm_of_featureCovOp_apply_eq
    (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) hv_sum hv_eig
  simpa only [Fintype.card_fin, hgram] using h

/-- Every solution `α` to `((M : ℝ) * lam) • (K̃_Γ *ᵥ α) = (K̃_Γ * K̃_Γ) *ᵥ α` with `lam ≠ 0`
decomposes as `α = α₁ + α₀` where `K̃_Γ *ᵥ α₁ = (lam * M) • α₁`, `K̃_Γ *ᵥ α₀ = 0`, and
`∑ i, α i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i) =
∑ i, α₁ i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i)`. -/
theorem exists_centeredOccGram_eigenvector_decomp (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} [NeZero M] (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    {α : Fin M → ℝ} {lam : ℝ}
    (h : ((M : ℝ) * lam) • (centeredOccGramMatrix H hc hT γ *ᵥ α) =
      (centeredOccGramMatrix H hc hT γ * centeredOccGramMatrix H hc hT γ) *ᵥ α)
    (hlam : lam ≠ 0) :
    ∃ α₁ α₀ : Fin M → ℝ, α = α₁ + α₀ ∧
      centeredOccGramMatrix H hc hT γ *ᵥ α₁ = (lam * (M : ℝ)) • α₁ ∧
      centeredOccGramMatrix H hc hT γ *ᵥ α₀ = 0 ∧
      ∑ i, α i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i) =
        ∑ i, α₁ i • centeredTrajFeature (occFeatureMap H hc hT) γ (γ i) := by
  have hgram :
      Matrix.gram ℝ (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) =
        centeredOccGramMatrix H hc hT γ := by
    simp_rw [centeredTrajFeature_train_eq]
    exact InnerProductSpace.gram_centeredFeature_eq_centerGram (fun i ↦ occFeatureMap H hc hT (γ i))
  have h' :
      ((Fintype.card (Fin M) : ℝ) * lam) •
          (Matrix.gram ℝ (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) *ᵥ α) =
        (Matrix.gram ℝ (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) *
          Matrix.gram ℝ (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j))) *ᵥ α := by
    simpa only [Fintype.card_fin, hgram] using h
  simpa only [Fintype.card_fin, hgram] using
    InnerProductSpace.exists_gram_eigenvector_decomp_of_mulVec_sq_eq
      (fun j ↦ centeredTrajFeature (occFeatureMap H hc hT) γ (γ j)) h' hlam

/-- Eigenfunction reconstruction from the centered occupation-kernel Gram matrix: for `M ≥ 1` and
eigenvectors `α k` of `K̃_Γ` with eigenvalues `lamK k > 0` (`K̃_Γ *ᵥ α k = lamK k • α k`)
normalized by `lamK k * (α k ⬝ᵥ α k) = 1`, each vector `v k = ∑ i, α k i • Γ_{γ_i}` has unit norm
in `H` and is an eigenfunction of the centered trajectory covariance operator
`centeredTrajectoryCovOp (occFeatureMap H hc hT) γ` with eigenvalue `lamK k / M`. Moreover, if the
`α k` are pairwise orthogonal, the `v k` form an orthonormal family in `H`. -/
theorem centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) {M N : ℕ} [NeZero M] (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    (α : Fin N → Fin M → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, centeredOccGramMatrix H hc hT γ *ᵥ α k = lamK k • α k)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    (∀ k, ‖∑ i, α k i • trajOccupationKernel H hc hT (γ i)‖ = 1) ∧
      (∀ k, centeredTrajectoryCovOp (occFeatureMap H hc hT) γ
          (∑ i, α k i • trajOccupationKernel H hc hT (γ i)) =
        (lamK k / (M : ℝ)) • ∑ i, α k i • trajOccupationKernel H hc hT (γ i)) ∧
      (Pairwise (fun j k ↦ α j ⬝ᵥ α k = 0) →
        Orthonormal ℝ (fun k ↦ ∑ i, α k i • trajOccupationKernel H hc hT (γ i))) := by
  have heig' : ∀ k,
      Matrix.centerGram (Matrix.gram ℝ (fun i ↦ occFeatureMap H hc hT (γ i))) *ᵥ α k =
        lamK k • α k :=
    fun k ↦ heig k
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun horth ↦ ?_⟩
  · have hlam_ne : lamK k ≠ 0 := left_ne_zero_of_mul_eq_one (hnorm k)
    have hsum :
        ∑ i, α k i • InnerProductSpace.centeredFeature (fun j ↦ occFeatureMap H hc hT (γ j)) i =
          ∑ i, α k i • occFeatureMap H hc hT (γ i) :=
      InnerProductSpace.sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq
        (fun j ↦ occFeatureMap H hc hT (γ j)) (heig' k) hlam_ne
    have hsq : ‖∑ i, α k i • occFeatureMap H hc hT (γ i)‖ ^ 2 = 1 := by
      rw [← hsum, InnerProductSpace.norm_sum_smul_sq_eq_dotProduct_gram,
        InnerProductSpace.gram_centeredFeature_eq_centerGram, heig' k, dotProduct_smul,
        smul_eq_mul, hnorm k]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (∑ i, α k i • occFeatureMap H hc hT (γ i))])
  · have hcov :=
      InnerProductSpace.featureCovOp_centeredFeature_sum_smul_of_centerGram_eigenvectors
        (fun i ↦ occFeatureMap H hc hT (γ i)) α lamK heig' hnorm k
    simpa only [centeredTrajectoryCovOp_def, centeredTrajFeature_train_eq, occFeatureMap_def,
      Fintype.card_fin] using hcov
  · exact InnerProductSpace.orthonormal_sum_smul_of_centerGram_eigenvectors
      (fun i ↦ occFeatureMap H hc hT (γ i)) α lamK heig' horth hnorm

/-- Canonical spectral principal component vectors constructed from the positive-eigenvalue
eigenvectors of the centered occupation-kernel Gram matrix `centeredOccGramMatrix H hc hT γ`. -/
def okpcaPrincipalVectors (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    (j : {j : Fin M // 0 < ((Matrix.isHermitian_gram ℝ
      (fun i ↦ occFeatureMap H hc hT (γ i))).centerGram.eigenvalues j)}) : H :=
  InnerProductSpace.spectralEigenfunctions (fun i ↦ occFeatureMap H hc hT (γ i)) j.1

/-- The canonical spectral principal vectors `okpcaPrincipalVectors` form an orthonormal family
in `H` consisting of eigenfunctions of `centeredTrajectoryCovOp (occFeatureMap H hc hT) γ`. -/
theorem orthonormal_and_eigenfunctions_okpcaPrincipalVectors (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} [NeZero M] (γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) :
    Orthonormal ℝ (okpcaPrincipalVectors H hc hT γ) ∧
      ∀ j, centeredTrajectoryCovOp (occFeatureMap H hc hT) γ
          (okpcaPrincipalVectors H hc hT γ j) =
        (((Matrix.isHermitian_gram ℝ
          (fun i ↦ occFeatureMap H hc hT (γ i))).centerGram.eigenvalues j.1) / (M : ℝ)) •
          okpcaPrincipalVectors H hc hT γ j := by
  refine ⟨InnerProductSpace.orthonormal_spectralEigenfunctions _, fun j ↦ ?_⟩
  simpa only [okpcaPrincipalVectors, centeredTrajectoryCovOp_def, centeredTrajFeature_train_eq,
    Fintype.card_fin] using
    InnerProductSpace.featureCovOp_centeredFeature_spectralEigenfunctions
      (fun i ↦ occFeatureMap H hc hT (γ i)) j.1

/-- When eigenvectors `α k` of `centeredOccGramMatrix H hc hT γ` correspond to strictly increasing
nonzero eigenvalues `0 < lamK 0 < ... < lamK (N - 1)` and satisfy `lamK k * (α k ⬝ᵥ α k) = 1`,
distinct eigenvectors are automatically orthogonal in `ℝ^M`, so the reconstructed eigenfunctions
`v k = ∑ i, α k i • Γ_{γ_i}` form an orthonormal family in `H`. -/
theorem orthonormal_of_centeredOccGram_strictMono_eigenvalues (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) {M N : ℕ} [NeZero M] (γ : Fin M → C(Set.Icc (0 : ℝ) T, X))
    (α : Fin N → Fin M → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, centeredOccGramMatrix H hc hT γ *ᵥ α k = lamK k • α k)
    (hmono : StrictMono lamK)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    Orthonormal ℝ (fun k ↦ ∑ i, α k i • trajOccupationKernel H hc hT (γ i)) := by
  have horth : Pairwise (fun j k ↦ α j ⬝ᵥ α k = 0) := by
    intro j k hjk
    have hsymm : (centeredOccGramMatrix H hc hT γ).IsHermitian :=
      (posSemidef_centeredOccGramMatrix H hc hT γ).isHermitian
    have hmul_symm :
        (centeredOccGramMatrix H hc hT γ *ᵥ α j) ⬝ᵥ α k =
          α j ⬝ᵥ (centeredOccGramMatrix H hc hT γ *ᵥ α k) := by
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hsr : centeredOccGramMatrix H hc hT γ s r = centeredOccGramMatrix H hc hT γ r s := by
        simpa [star_trivial] using congrFun (congrFun hsymm.eq r) s
      rw [hsr]
      ring
    rw [heig j, heig k, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hmul_symm
    have hdiff : (lamK j - lamK k) * (α j ⬝ᵥ α k) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hmono.injective.ne hjk))
  exact (centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram H hc hT γ α lamK heig hnorm).2.2
    horth

end OccupationKernelPCA

/-! ### Hoffman Reconstruction Error and Fault Detection -/

section FaultDetection

variable {X : Type*} [TopologicalSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *reconstruction error* `R_V(γ) = ‖Φ̃(γ)‖_H^2 - ∑ j, ⟪Φ̃(γ), v j⟫_H^2` of a test
trajectory `γ` with respect to training trajectories `Γ`, feature map `Φ`, and principal
component vectors `V : Fin N → H`. -/
def okpcaReconstructionError {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : ℝ :=
  InnerProductSpace.hoffmanRecError V (centeredTrajFeature Φ Γ γ)

/-- Definitional expansion of `okpcaReconstructionError`. -/
theorem okpcaReconstructionError_def {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError Φ Γ V γ =
      ‖centeredTrajFeature Φ Γ γ‖ ^ 2 -
        ∑ j : Fin N, ⟪centeredTrajFeature Φ Γ γ, V j⟫_ℝ ^ 2 :=
  InnerProductSpace.hoffmanRecError_def V (centeredTrajFeature Φ Γ γ)

/-- Inner-product representation of `okpcaReconstructionError`:
`R(γ) = ⟪Φ̃(γ), Φ̃(γ) - ∑ j, ⟪Φ̃(γ), v j⟫_H • v j⟫_H`. -/
theorem okpcaReconstructionError_eq_inner {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError Φ Γ V γ =
      ⟪centeredTrajFeature Φ Γ γ,
        centeredTrajFeature Φ Γ γ - ∑ j : Fin N, ⟪centeredTrajFeature Φ Γ γ, V j⟫_ℝ • V j⟫_ℝ :=
  InnerProductSpace.hoffmanRecError_eq_inner V (centeredTrajFeature Φ Γ γ)

/-- Orthogonal-projection characterization of `okpcaReconstructionError`: when `V : Fin N → H`
is orthonormal, `R(γ)` equals the squared norm residual
`‖Φ̃(γ) - (InnerProductSpace.finiteSpan V).starProjection (Φ̃(γ))‖^2`. -/
theorem okpcaReconstructionError_eq_dist_sq_proj {T : ℝ} {M N : ℕ}
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) {V : Fin N → H}
    (hV : Orthonormal ℝ V) (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError Φ Γ V γ =
      ‖centeredTrajFeature Φ Γ γ -
        (InnerProductSpace.finiteSpan V).starProjection (centeredTrajFeature Φ Γ γ)‖ ^ 2 :=
  InnerProductSpace.hoffmanRecError_eq_norm_sq_sub_starProjection hV (centeredTrajFeature Φ Γ γ)

/-- For an orthonormal family `V`, `okpcaReconstructionError Φ Γ V γ ≥ 0`. -/
theorem okpcaReconstructionError_nonneg {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) {V : Fin N → H} (hV : Orthonormal ℝ V)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    0 ≤ okpcaReconstructionError Φ Γ V γ :=
  InnerProductSpace.hoffmanRecError_nonneg hV (centeredTrajFeature Φ Γ γ)

/-- For an orthonormal family `V`, `okpcaReconstructionError Φ Γ V γ = 0` if and only if
`centeredTrajFeature Φ Γ γ ∈ Submodule.span ℝ (Set.range V)`. -/
theorem okpcaReconstructionError_eq_zero_iff {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) {V : Fin N → H} (hV : Orthonormal ℝ V)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError Φ Γ V γ = 0 ↔
      centeredTrajFeature Φ Γ γ ∈ Submodule.span ℝ (Set.range V) :=
  InnerProductSpace.hoffmanRecError_eq_zero_iff hV (centeredTrajFeature Φ Γ γ)

/-- Adding an extra orthonormal principal component never increases `okpcaReconstructionError`. -/
theorem okpcaReconstructionError_succ_le {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin (N + 1) → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError Φ Γ V γ ≤ okpcaReconstructionError Φ Γ (Fin.init V) γ := by
  simp only [okpcaReconstructionError_def, Fin.sum_univ_castSucc, Fin.init_def]
  linarith [sq_nonneg ⟪centeredTrajFeature Φ Γ γ, V (Fin.last N)⟫_ℝ]

/-- Three-term Gram expansion of `‖Φ̃(γ)‖_H^2` under occupation-kernel feature maps. -/
theorem norm_sq_centeredOccFeature_eq [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ}
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (γ : C(Set.Icc (0 : ℝ) T, X)) :
    ‖centeredTrajFeature (occFeatureMap H hc hT) Γ γ‖ ^ 2 =
      ⟪trajOccupationKernel H hc hT γ, trajOccupationKernel H hc hT γ⟫_ℝ -
        ∑ j : Fin M,
          (2 * ⟪trajOccupationKernel H hc hT γ, trajOccupationKernel H hc hT (Γ j)⟫_ℝ) /
            (M : ℝ) +
        ∑ i : Fin M, ∑ j : Fin M,
          ⟪trajOccupationKernel H hc hT (Γ i), trajOccupationKernel H hc hT (Γ j)⟫_ℝ /
            ((M : ℝ) ^ 2) := by
  have h := InnerProductSpace.norm_sq_sub_familyMean_eq
    (fun j ↦ occFeatureMap H hc hT (Γ j)) (occFeatureMap H hc hT γ)
  rw [centeredTrajFeature_def, trajFeatureCenter, h, Fintype.card_fin]
  simp only [occFeatureMap_def, div_eq_inv_mul, Finset.mul_sum, inv_pow]
  ring_nf

/-- Four-sum Gram expansion of `⟪Φ̃(γ), v^(k)⟫_H` when `v^(k) = ∑ j, α_j^(k) • Γ_{γ_j}` comes
from a nonzero-eigenvalue eigenvector `α^(k)` of `centeredOccGramMatrix`. -/
theorem inner_centeredOccFeature_principalVector_of_eigenvector [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M : ℕ} [NeZero M]
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) {α : Fin M → ℝ} {lamK : ℝ}
    (heig : centeredOccGramMatrix H hc hT Γ *ᵥ α = lamK • α) (hlamK : lamK ≠ 0)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    ⟪centeredTrajFeature (occFeatureMap H hc hT) Γ γ,
        ∑ j, α j • trajOccupationKernel H hc hT (Γ j)⟫_ℝ =
      ∑ j : Fin M, α j *
        (⟪trajOccupationKernel H hc hT γ, trajOccupationKernel H hc hT (Γ j)⟫_ℝ -
          ((M : ℝ)⁻¹) * ∑ n : Fin M,
            ⟪trajOccupationKernel H hc hT (Γ n), trajOccupationKernel H hc hT (Γ j)⟫_ℝ -
          ((M : ℝ)⁻¹) * ∑ l : Fin M,
            ⟪trajOccupationKernel H hc hT γ, trajOccupationKernel H hc hT (Γ l)⟫_ℝ +
          (((M : ℝ)⁻¹) ^ 2) * ∑ n : Fin M, ∑ l : Fin M,
            ⟪trajOccupationKernel H hc hT (Γ n), trajOccupationKernel H hc hT (Γ l)⟫_ℝ) := by
  have hsum : ∑ j, α j = 0 := Matrix.sum_eq_zero_of_centerGram_mulVec_eq heig hlamK
  have h := InnerProductSpace.inner_sub_familyMean_sum_smul_eq
    (fun j ↦ occFeatureMap H hc hT (Γ j)) (occFeatureMap H hc hT γ) hsum
  rw [centeredTrajFeature_def, trajFeatureCenter]
  simpa only [occFeatureMap_def, Fintype.card_fin] using h

/-- Double-integral inner-product identity for occupation kernels on `[0, T]`:
`⟪Γ_{γ₁}, Γ_{γ₂}⟫_ℝ = ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, K(γ₁(τ), γ₂(t))`. -/
theorem inner_trajOccupationKernel_eq_double_integral [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (γ₁ γ₂ : C(Set.Icc (0 : ℝ) T, X)) :
    ⟪trajOccupationKernel H hc hT γ₁, trajOccupationKernel H hc hT γ₂⟫_ℝ =
      ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T,
        RKHS.kernel H (γ₁ (Set.projIcc 0 T hT τ)) (γ₂ (Set.projIcc 0 T hT t)) 1 := by
  rw [trajOccupationKernel_def, trajOccupationKernel_def, real_inner_comm,
    occupationKernel_inner_occupationKernel_zero hc hT γ₂ γ₁]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact kernel_one_symm H _ _

/-- Complete double-integral formula for `okpcaReconstructionError` when each principal vector
`V k = ∑ j, α k j • Γ_{Γ j}` arises from a nonzero-eigenvalue eigenvector of
`centeredOccGramMatrix`. -/
theorem okpcaReconstructionError_eq_double_integral [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M N : ℕ} [NeZero M]
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (α : Fin N → Fin M → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, centeredOccGramMatrix H hc hT Γ *ᵥ α k = lamK k • α k)
    (hlamK : ∀ k, lamK k ≠ 0) (γ : C(Set.Icc (0 : ℝ) T, X)) :
    let K_int : C(Set.Icc (0 : ℝ) T, X) → C(Set.Icc (0 : ℝ) T, X) → ℝ :=
      fun η₁ η₂ ↦ ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T,
        RKHS.kernel H (η₁ (Set.projIcc 0 T hT τ)) (η₂ (Set.projIcc 0 T hT t)) 1
    okpcaReconstructionError (occFeatureMap H hc hT) Γ
        (fun k ↦ ∑ j, α k j • trajOccupationKernel H hc hT (Γ j)) γ =
      (K_int γ γ - ∑ j : Fin M, (2 * K_int γ (Γ j)) / (M : ℝ) +
          ∑ i : Fin M, ∑ j : Fin M, K_int (Γ i) (Γ j) / ((M : ℝ) ^ 2)) -
        ∑ k : Fin N,
          (∑ j : Fin M, α k j *
            (K_int γ (Γ j) - ((M : ℝ)⁻¹) * ∑ n : Fin M, K_int (Γ n) (Γ j) -
              ((M : ℝ)⁻¹) * ∑ l : Fin M, K_int γ (Γ l) +
              (((M : ℝ)⁻¹) ^ 2) * ∑ n : Fin M, ∑ l : Fin M, K_int (Γ n) (Γ l))) ^ 2 := by
  intro K_int
  have hK : ∀ η₁ η₂, ⟪trajOccupationKernel H hc hT η₁, trajOccupationKernel H hc hT η₂⟫_ℝ =
      K_int η₁ η₂ :=
    inner_trajOccupationKernel_eq_double_integral hc hT
  rw [okpcaReconstructionError_def, norm_sq_centeredOccFeature_eq hc hT Γ γ]
  simp_rw [hK]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_centeredOccFeature_principalVector_of_eigenvector hc hT Γ (heig k) (hlamK k) γ]
  simp_rw [hK]

/-- Time-reversal invariance of `okpcaReconstructionError` on test trajectories: reversing `γ` on
`[0, T]` leaves its OKPCA reconstruction error unchanged. -/
theorem okpcaReconstructionError_timeReverse_test [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M N : ℕ}
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError (occFeatureMap H hc hT) Γ V (ContinuousMap.timeReverse γ) =
      okpcaReconstructionError (occFeatureMap H hc hT) Γ V γ := by
  simp only [okpcaReconstructionError_def, centeredTrajFeature_def, occFeatureMap_def,
    trajOccupationKernel_timeReverse]

/-- Time-reversal invariance of `okpcaReconstructionError` under reversing every training
trajectory `Γ i ↦ ContinuousMap.timeReverse (Γ i)`. -/
theorem okpcaReconstructionError_timeReverse_train [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hc : ∀ g : H, Continuous g) {T : ℝ} (hT : 0 ≤ T) {M N : ℕ}
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    okpcaReconstructionError (occFeatureMap H hc hT)
        (fun i ↦ ContinuousMap.timeReverse (Γ i)) V γ =
      okpcaReconstructionError (occFeatureMap H hc hT) Γ V γ := by
  simp only [okpcaReconstructionError_def, centeredTrajFeature_def, trajFeatureCenter_def,
    occFeatureMap_def, trajOccupationKernel_timeReverse]

/-- A test trajectory `γ` is *`ε`-faulty* (for `ε > 0`) with respect to training data `Γ`, feature
map `Φ`, and principal component vectors `V` if `R_V(γ) > ε`. -/
def IsEpsFaultyTrajectory {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H) (ε : ℝ)
    (γ : C(Set.Icc (0 : ℝ) T, X)) : Prop :=
  ε < okpcaReconstructionError Φ Γ V γ

/-- Unfolding lemma for `IsEpsFaultyTrajectory`. -/
theorem isEpsFaultyTrajectory_def {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H) (ε : ℝ)
    (γ : C(Set.Icc (0 : ℝ) T, X)) :
    IsEpsFaultyTrajectory Φ Γ V ε γ ↔ ε < okpcaReconstructionError Φ Γ V γ := Iff.rfl

/-- Monotonicity of `IsEpsFaultyTrajectory` in the threshold: if `ε₁ ≤ ε₂` and `γ` is `ε₂`-faulty,
then `γ` is also `ε₁`-faulty. -/
theorem IsEpsFaultyTrajectory.mono_threshold {T : ℝ} {M N : ℕ} (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {γ : C(Set.Icc (0 : ℝ) T, X)} (h : IsEpsFaultyTrajectory Φ Γ V ε₂ γ) :
    IsEpsFaultyTrajectory Φ Γ V ε₁ γ :=
  lt_of_le_of_lt hε h

/-- The empirical fault-detection threshold `ε = η * max_{i = 1, ..., M} R_V(Γ_i)` scaled by a
multiplier `η : ℝ`. -/
def empiricalFaultThreshold {T : ℝ} {M N : ℕ} [NeZero M] (Φ : C(Set.Icc (0 : ℝ) T, X) → H)
    (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H) (η : ℝ) : ℝ :=
  η * Finset.univ.sup'
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
    (fun i ↦ okpcaReconstructionError Φ Γ V (Γ i))

/-- Every training trajectory `Γ i` has reconstruction error at most the maximum training
reconstruction error. -/
theorem okpcaReconstructionError_le_max_train {T : ℝ} {M N : ℕ} [NeZero M]
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    (i : Fin M) :
    okpcaReconstructionError Φ Γ V (Γ i) ≤
      Finset.univ.sup'
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
        (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j)) :=
  Finset.le_sup' (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j)) (Finset.mem_univ i)

/-- When the threshold multiplier satisfies `1 < η` and the maximum training reconstruction error
is strictly positive, no training trajectory is classified as `ε`-faulty under
`empiricalFaultThreshold Φ Γ V η`. -/
theorem not_isEpsFaulty_training_of_one_lt_multiplier {T : ℝ} {M N : ℕ} [NeZero M]
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) (V : Fin N → H)
    {η : ℝ} (hη : 1 < η)
    (hmax : 0 < Finset.univ.sup'
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
      (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j))) (i : Fin M) :
    ¬ IsEpsFaultyTrajectory Φ Γ V (empiricalFaultThreshold Φ Γ V η) (Γ i) := by
  rw [isEpsFaultyTrajectory_def, empiricalFaultThreshold, not_lt]
  calc
    okpcaReconstructionError Φ Γ V (Γ i)
      ≤ Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
          (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j)) :=
        okpcaReconstructionError_le_max_train Φ Γ V i
    _ = 1 * Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
          (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j)) := (one_mul _).symm
    _ ≤ η * Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, Finset.mem_univ _⟩
          (fun j ↦ okpcaReconstructionError Φ Γ V (Γ j)) :=
        mul_le_mul_of_nonneg_right hη.le hmax.le

/-- When `V` is orthonormal and spans all centered training features, every training trajectory has
zero reconstruction error. -/
theorem okpcaReconstructionError_training_eq_zero_of_span {T : ℝ} {M N : ℕ}
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (Γ : Fin M → C(Set.Icc (0 : ℝ) T, X)) {V : Fin N → H}
    (hV : Orthonormal ℝ V)
    (hspan : ∀ i : Fin M, centeredTrajFeature Φ Γ (Γ i) ∈ Submodule.span ℝ (Set.range V))
    (i : Fin M) :
    okpcaReconstructionError Φ Γ V (Γ i) = 0 :=
  (okpcaReconstructionError_eq_zero_iff Φ Γ hV (Γ i)).mpr (hspan i)

end FaultDetection

/-! ### Intended-Domain Non-Vacuity Witness in Gaussian RKHS on `ℝ²` -/

section NonVacuityWitness

/-- First normal witness trajectory `γ₁(t) = (t, 0)` on `[0, 1]` in `ℝ²`. -/
noncomputable def witnessPosPath :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) where
  toFun t := WithLp.toLp 2 ![t.1, 0]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_const

/-- Second normal witness trajectory `γ₂(t) = (-t, 0)` on `[0, 1]` in `ℝ²`. -/
noncomputable def witnessNegPath :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) where
  toFun t := WithLp.toLp 2 ![-t.1, 0]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtype_val.neg
    · exact continuous_const

/-- Off-manifold faulty witness trajectory `γ_fault(t) = (0, 10)` on `[0, 1]` in `ℝ²`. -/
noncomputable def witnessFaultyPath :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) where
  toFun _ := WithLp.toLp 2 ![0, 10]
  continuous_toFun := continuous_const

private lemma norm_sq_vec2 (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma witnessPos_ne_witnessNeg_occ :
    trajOccupationKernel (GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1)
      continuous_of_mem_gaussianRKHS zero_le_one witnessPosPath ≠
    trajOccupationKernel (GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1)
      continuous_of_mem_gaussianRKHS zero_le_one witnessNegPath := by
  intro heq
  let H := GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hinner :
      ⟪RKHS.kerFun H x₀ 1,
        trajOccupationKernel H continuous_of_mem_gaussianRKHS zero_le_one witnessPosPath⟫_ℝ =
      ⟪RKHS.kerFun H x₀ 1,
        trajOccupationKernel H continuous_of_mem_gaussianRKHS zero_le_one witnessNegPath⟫_ℝ :=
    congrArg (⟪RKHS.kerFun H x₀ 1, ·⟫_ℝ) heq
  rw [trajOccupationKernel_spec_eqOn (γ₀ := fun t : ℝ ↦ WithLp.toLp 2 ![t, 0])
      continuous_of_mem_gaussianRKHS zero_le_one witnessPosPath (fun _ _ ↦ rfl),
    trajOccupationKernel_spec_eqOn (γ₀ := fun t : ℝ ↦ WithLp.toLp 2 ![-t, 0])
      continuous_of_mem_gaussianRKHS zero_le_one witnessNegPath (fun _ _ ↦ rfl)] at hinner
  have heval1 (t : ℝ) :
      (RKHS.kerFun H x₀ 1) (WithLp.toLp 2 ![t, 0]) = Real.exp (- (t - 1) ^ 2) := by
    rw [RKHS.kerFun_apply, kernel_gaussianRKHS_apply, gaussianKernel_apply]
    have hdiff : WithLp.toLp 2 ![t, 0] - x₀ = WithLp.toLp 2 ![t - 1, 0] := by
      ext i; fin_cases i <;> simp [x₀]
    rw [hdiff, norm_sq_vec2]
    congr 1
    ring
  have heval2 (t : ℝ) :
      (RKHS.kerFun H x₀ 1) (WithLp.toLp 2 ![-t, 0]) = Real.exp (- (-t - 1) ^ 2) := by
    rw [RKHS.kerFun_apply, kernel_gaussianRKHS_apply, gaussianKernel_apply]
    have hdiff : WithLp.toLp 2 ![-t, 0] - x₀ = WithLp.toLp 2 ![-t - 1, 0] := by
      ext i; fin_cases i <;> simp [x₀]
    rw [hdiff, norm_sq_vec2]
    congr 1
    ring
  have h1 :
      ∫ t in (0 : ℝ)..1, (RKHS.kerFun H x₀ 1) (WithLp.toLp 2 ![t, 0]) =
        ∫ t in (0 : ℝ)..1, Real.exp (- (t - 1) ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ heval1 t
  have h2 :
      ∫ t in (0 : ℝ)..1, (RKHS.kerFun H x₀ 1) (WithLp.toLp 2 ![-t, 0]) =
        ∫ t in (0 : ℝ)..1, Real.exp (- (-t - 1) ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ heval2 t
  rw [h1, h2] at hinner
  have hlt :
      (∫ t in (0 : ℝ)..1, Real.exp (- (-t - 1) ^ 2)) <
        ∫ t in (0 : ℝ)..1, Real.exp (- (t - 1) ^ 2) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (- (-t - 1) ^ 2)).continuousOn
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (- (t - 1) ^ 2)).continuousOn
      (fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
      ⟨1, ⟨zero_le_one, le_rfl⟩, Real.exp_lt_exp.mpr (by norm_num)⟩
  linarith

private lemma inner_ker_axis_witness_eq (y₂ : ℝ) :
    let H := GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₂]
    ⟪RKHS.kerFun H y 1,
      trajOccupationKernel H continuous_of_mem_gaussianRKHS zero_le_one witnessPosPath -
        trajOccupationKernel H continuous_of_mem_gaussianRKHS
          zero_le_one witnessNegPath⟫_ℝ = 0 := by
  intro H y
  rw [inner_sub_right,
    trajOccupationKernel_spec_eqOn (γ₀ := fun t : ℝ ↦ WithLp.toLp 2 ![t, 0])
      continuous_of_mem_gaussianRKHS zero_le_one witnessPosPath (fun _ _ ↦ rfl),
    trajOccupationKernel_spec_eqOn (γ₀ := fun t : ℝ ↦ WithLp.toLp 2 ![-t, 0])
      continuous_of_mem_gaussianRKHS zero_le_one witnessNegPath (fun _ _ ↦ rfl)]
  have hcongr :
      ∫ t in (0 : ℝ)..1, (RKHS.kerFun H y 1) (WithLp.toLp 2 ![t, 0]) =
        ∫ t in (0 : ℝ)..1, (RKHS.kerFun H y 1) (WithLp.toLp 2 ![-t, 0]) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [RKHS.kerFun_apply, RKHS.kerFun_apply, kernel_gaussianRKHS_apply, kernel_gaussianRKHS_apply,
      gaussianKernel_apply, gaussianKernel_apply]
    have hd1 : WithLp.toLp 2 ![t, 0] - y = WithLp.toLp 2 ![t, -y₂] := by
      ext i; fin_cases i <;> simp [y]
    have hd2 : WithLp.toLp 2 ![-t, 0] - y = WithLp.toLp 2 ![-t, -y₂] := by
      ext i; fin_cases i <;> simp [y]
    rw [hd1, hd2, norm_sq_vec2, norm_sq_vec2]
    congr 1
    ring
  linarith

private lemma okpca_two_traj_separation_aux {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
    (Φ : C(Set.Icc (0 : ℝ) T, X) → H) (γ₁ γ₂ γf : C(Set.Icc (0 : ℝ) T, X)) (y_ker : H)
    (hd_ne : Φ γ₁ - Φ γ₂ ≠ 0)
    (hperp_d : ⟪y_ker, Φ γ₁ - Φ γ₂⟫_ℝ = 0)
    (hval_f : ⟪y_ker, Φ γf⟫_ℝ = 1)
    {c : ℝ} (hc_lt : c < 1)
    (hb1 : ⟪y_ker, Φ γ₁⟫_ℝ ≤ c)
    (hb2 : ⟪y_ker, Φ γ₂⟫_ℝ ≤ c) :
    let Γ : Fin 2 → C(Set.Icc (0 : ℝ) T, X) := ![γ₁, γ₂]
    let d : H := Φ γ₁ - Φ γ₂
    let v : Fin 1 → H := fun _ ↦ (‖d‖⁻¹) • d
    Orthonormal ℝ v ∧
      (∃ lam > (0 : ℝ), centeredTrajectoryCovOp Φ Γ (v 0) = lam • v 0) ∧
      okpcaReconstructionError Φ Γ v γ₁ = 0 ∧
      ∃ ε > 0, ¬ IsEpsFaultyTrajectory Φ Γ v ε γ₁ ∧
        IsEpsFaultyTrajectory Φ Γ v ε γf := by
  intro Γ d v
  have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp only [v, ↓reduceIte, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hd_norm, one_pow]
  have hc0 : centeredTrajFeature Φ Γ (Γ 0) = (1 / 2 : ℝ) • d := by
    simp only [centeredTrajFeature_def, trajFeatureCenter_def, Γ, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, d]
    module
  have hc1 : centeredTrajFeature Φ Γ (Γ 1) = (- (1 / 2 : ℝ)) • d := by
    simp only [centeredTrajFeature_def, trajFeatureCenter_def, Γ, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, d]
    module
  have heig : centeredTrajectoryCovOp Φ Γ (v 0) = ((1 / 4 : ℝ) * ‖d‖ ^ 2) • v 0 := by
    rw [centeredTrajectoryCovOp_def, InnerProductSpace.featureCovOp_apply, Fintype.card_fin,
      Fin.sum_univ_two, hc0, hc1]
    simp only [v, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      smul_smul]
    module
  have hlam_pos : 0 < (1 / 4 : ℝ) * ‖d‖ ^ 2 := by
    have : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    positivity
  have hrec_pos : okpcaReconstructionError Φ Γ v γ₁ = 0 := by
    rw [okpcaReconstructionError_eq_zero_iff Φ Γ hv_orth]
    have hmem : centeredTrajFeature Φ Γ γ₁ = ((1 / 2 : ℝ) * ‖d‖) • v 0 := by
      have h0 : centeredTrajFeature Φ Γ γ₁ = centeredTrajFeature Φ Γ (Γ 0) := by
        simp only [Γ, Matrix.cons_val_zero]
      rw [h0, hc0]
      simp only [v, smul_smul]
      congr 1
      field_simp [hd_norm]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hnot_mem : centeredTrajFeature Φ Γ γf ∉ Submodule.span ℝ (Set.range v) := by
    intro hmem
    have hperp : ⟪y_ker, centeredTrajFeature Φ Γ γf⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ ⟪y_ker, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        simp only [v, real_inner_smul_right]
        rw [hperp_d, mul_zero]
      · exact inner_zero_right _
      · intro u w _ _ hu hw
        rw [inner_add_right, hu, hw, add_zero]
      · intro a u _ hu
        rw [real_inner_smul_right, hu, mul_zero]
    have hpos_inner : 0 < ⟪y_ker, centeredTrajFeature Φ Γ γf⟫_ℝ := by
      simp only [centeredTrajFeature_def, trajFeatureCenter_def, Γ, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_right, real_inner_smul_right,
        inner_add_right]
      linarith
    linarith
  have hrec_fault_pos : 0 < okpcaReconstructionError Φ Γ v γf := by
    have hne : okpcaReconstructionError Φ Γ v γf ≠ 0 := by
      rwa [ne_eq, okpcaReconstructionError_eq_zero_iff Φ Γ hv_orth]
    exact lt_of_le_of_ne (okpcaReconstructionError_nonneg Φ Γ hv_orth γf) hne.symm
  refine ⟨hv_orth, ⟨(1 / 4 : ℝ) * ‖d‖ ^ 2, hlam_pos, heig⟩, hrec_pos,
    okpcaReconstructionError Φ Γ v γf / 2, half_pos hrec_fault_pos, ?_, ?_⟩
  · rw [isEpsFaultyTrajectory_def, hrec_pos, not_lt]
    exact (half_pos hrec_fault_pos).le
  · rw [isEpsFaultyTrajectory_def]
    exact half_lt_self hrec_fault_pos

/-- **Intended-domain non-vacuity witness**: in `GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1` on
`[0, 1]`, two distinct continuous planar trajectories `γ₁(t) = (t, 0)` and `γ₂(t) = (-t, 0)`
produce a unit-norm principal component `v` of the centered trajectory covariance operator with
strictly positive eigenvalue, zero reconstruction error `R_V(γ₁) = 0` on normal training data,
and strictly positive reconstruction error `R_V(γ_fault) > 0` (making `γ_fault` `ε`-faulty for
`ε = R_V(γ_fault) / 2 > 0`) on the off-manifold trajectory `γ_fault(t) = (0, 10)`. -/
theorem okpca_gaussian_nonvacuity_witness :
    let H := GaussianRKHS (EuclideanSpace ℝ (Fin 2)) 1
    let Φ := occFeatureMap H continuous_of_mem_gaussianRKHS zero_le_one
    let Γ : Fin 2 → C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
      ![witnessPosPath, witnessNegPath]
    let d : H := Φ witnessPosPath - Φ witnessNegPath
    let v : Fin 1 → H := fun _ ↦ (‖d‖⁻¹) • d
    Orthonormal ℝ v ∧
      (∃ lam > (0 : ℝ), centeredTrajectoryCovOp Φ Γ (v 0) = lam • v 0) ∧
      okpcaReconstructionError Φ Γ v witnessPosPath = 0 ∧
      ∃ ε > 0, ¬ IsEpsFaultyTrajectory Φ Γ v ε witnessPosPath ∧
        IsEpsFaultyTrajectory Φ Γ v ε witnessFaultyPath := by
  intro H Φ
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
  have hd_ne : Φ witnessPosPath - Φ witnessNegPath ≠ 0 :=
    sub_ne_zero.mpr witnessPos_ne_witnessNeg_occ
  have hperp_d : ⟪RKHS.kerFun H y 1, Φ witnessPosPath - Φ witnessNegPath⟫_ℝ = 0 :=
    inner_ker_axis_witness_eq 10
  have hval_fault : ⟪RKHS.kerFun H y 1, Φ witnessFaultyPath⟫_ℝ = 1 := by
    dsimp only [Φ]
    rw [occFeatureMap_def,
      trajOccupationKernel_spec_eqOn (γ₀ := fun _ : ℝ ↦ y)
        continuous_of_mem_gaussianRKHS zero_le_one witnessFaultyPath (fun _ _ ↦ rfl)]
    have hev : ∀ t : ℝ, (RKHS.kerFun H y 1) y = 1 := fun _ ↦ by
      rw [RKHS.kerFun_apply, kernel_gaussianRKHS_apply, gaussianKernel_self]
    rw [intervalIntegral.integral_congr fun t _ ↦ hev t, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  have hval_bound (η : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)))
      (hη : ∀ t : Set.Icc (0 : ℝ) 1, (η t) 1 = 0) :
      ⟪RKHS.kerFun H y 1, Φ η⟫_ℝ ≤ Real.exp (- 100) := by
    dsimp only [Φ]
    rw [occFeatureMap_def, trajOccupationKernel_spec]
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (RKHS.kerFun H y 1) (η (Set.projIcc 0 1 zero_le_one t)) ≤ Real.exp (- 100) := by
      intro t _
      rw [RKHS.kerFun_apply, kernel_gaussianRKHS_apply, gaussianKernel_apply, Real.exp_le_exp]
      have hcomp : (10 : ℝ) ^ 2 ≤ ‖η (Set.projIcc 0 1 zero_le_one t) - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h1 : (η (Set.projIcc 0 1 zero_le_one t) - y) 1 = - 10 := by
          simp [y, hη]
        have hnorm10 : ‖(-10 : ℝ)‖ ^ 2 = (10 : ℝ) ^ 2 := by norm_num
        rw [h1, hnorm10]
        linarith [sq_nonneg ‖(η (Set.projIcc 0 1 zero_le_one t) - y) 0‖]
      linarith
    have hint :
        IntervalIntegrable
          (fun t ↦ (RKHS.kerFun H y 1) (η (Set.projIcc 0 1 zero_le_one t)))
          MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable
        ((continuous_of_mem_gaussianRKHS _).comp (η.continuous.comp continuous_projIcc)) 0 1
    calc
      ∫ t in (0 : ℝ)..1, (RKHS.kerFun H y 1) (η (Set.projIcc 0 1 zero_le_one t))
        ≤ ∫ _ in (0 : ℝ)..1, Real.exp (- 100) :=
          intervalIntegral.integral_mono_on zero_le_one hint
            (continuous_const.intervalIntegrable 0 1) hle
      _ = Real.exp (- 100) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  exact okpca_two_traj_separation_aux Φ witnessPosPath witnessNegPath witnessFaultyPath
    (RKHS.kerFun H y 1) hd_ne hperp_d hval_fault (Real.exp_lt_one_iff.mpr (by norm_num))
    (hval_bound witnessPosPath (fun t ↦ by simp [witnessPosPath]))
    (hval_bound witnessNegPath (fun t ↦ by simp [witnessNegPath]))

end NonVacuityWitness

end Papers.arxiv_2303_11138
