module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.MHEModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Observability Gramian and Second-Order Hessian Decomposition

Formalization of Sections 4.1 (sensitivity Jacobian, Observability Gramian, Gauss-Newton Hessian
decomposition, and $L$-step observability after feedback) of Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) under standard Lean axioms:

1. Sensitivity Jacobian $J_k$, square-root sensitivity matrix $N$, and Observability Gramian
   $\mathcal{O} = N N^T = 2 \sum_k J_k^T J_k \succeq 0$.
2. Exact second-order Gauss-Newton Hessian decomposition of the noisy and noise-free MHPE
   objectives (Proposition `prop:diff_C`):
   $\nabla_p^2 C = \mathcal{O} + \nabla^2 \theta + \mathcal{R}$ and
   $\nabla_p^2 \widebar{C}(\bar{p}) = \mathcal{O}(\bar{p}) + \nabla^2 \theta(\bar{p})$,
   together with positive semidefiniteness of $\nabla^2 \theta(p)$.
3. $L$-step observability after feedback (`as:observability_feedback`).

## Main declarations

* `Papers.arxiv_2303_13993.predOutputJacobian`, `Papers.arxiv_2303_13993.observabilitySqrt`,
  `Papers.arxiv_2303_13993.observabilityGramian`,
  `Papers.arxiv_2303_13993.secondOrderResidual`: sensitivity Jacobian, square-root factor,
  Observability Gramian, and second-order residual matrix.
* `Papers.arxiv_2303_13993.hessianMatrix_cumulativeError`,
  `Papers.arxiv_2303_13993.hessianMatrix_noiseFreeError_trueParam`,
  `Papers.arxiv_2303_13993.hessianMatrix_penalty_posSemidef`: Proposition `prop:diff_C` and
  penalty Hessian positive semidefiniteness on `Optimization.hessianMatrix`.
* `Papers.arxiv_2303_13993.IsLStepObservableAfterFeedback`:
  Definition `as:observability_feedback`.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 4.1: `predOutputJacobian`, `observabilitySqrt`,
    `observabilityGramian`, `secondOrderResidual`, `hessianMatrix_cumulativeError`,
    `hessianMatrix_noiseFreeError_trueParam`.
  - Section 4.1:
    `IsLStepObservableAfterFeedback`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Sensitivity Jacobian, Observability Gramian, and Second-Order Residual -/

section ObservabilityGramianDefs

variable {nx nu np ny : ℕ}

/-- Jacobian matrix $J_k(p, x_{\mathrm{init}}, u_{\mathrm{seq}}) \in \mathbb{R}^{n_y \times n_p}$
of $p \mapsto h(x_k(p), p)$ in the standard orthonormal bases. -/
noncomputable def predOutputJacobian (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L) : Matrix (Fin ny) (Fin np) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin np) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin ny) ℝ).toBasis
    (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k) p :
      EuclideanSpace ℝ (Fin np) →ₗ[ℝ] EuclideanSpace ℝ (Fin ny))

/-- Definitional formula for `predOutputJacobian`. -/
theorem predOutputJacobian_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L) :
    predOutputJacobian dyn xInit uSeq p k =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin np) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin ny) ℝ).toBasis
        (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k) p :
          EuclideanSpace ℝ (Fin np) →ₗ[ℝ] EuclideanSpace ℝ (Fin ny)) := rfl

/-- Square-root sensitivity factor $N(p, x_{\mathrm{init}}, u_{\mathrm{seq}}) \in
\mathbb{R}^{n_p \times (L \cdot n_y)}$ with entries $N_{i, (k, j)} = \sqrt{2}(J_k)_{j, i}$. -/
noncomputable def observabilitySqrt (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin np) (Fin L × Fin ny) ℝ :=
  Matrix.of fun i kj ↦ Real.sqrt 2 * predOutputJacobian dyn xInit uSeq p kj.1 kj.2 i

/-- Definitional formula for `observabilitySqrt`. -/
theorem observabilitySqrt_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    observabilitySqrt dyn xInit uSeq p =
      Matrix.of fun i kj ↦ Real.sqrt 2 * predOutputJacobian dyn xInit uSeq p kj.1 kj.2 i := rfl

/-- Observability Gramian $\mathcal{O}(p, x_{\mathrm{init}}, u_{\mathrm{seq}}) = N N^T \in
\mathbb{R}^{n_p \times n_p}$. -/
noncomputable def observabilityGramian (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin np) (Fin np) ℝ :=
  observabilitySqrt dyn xInit uSeq p * (observabilitySqrt dyn xInit uSeq p)ᵀ

/-- Definitional factorization $\mathcal{O} = N N^T$ of `observabilityGramian`. -/
theorem observabilityGramian_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    observabilityGramian dyn xInit uSeq p =
      observabilitySqrt dyn xInit uSeq p * (observabilitySqrt dyn xInit uSeq p)ᵀ := rfl

/-- Sum-of-squares expansion $\mathcal{O} = 2 \sum_{k : \mathrm{Fin}\,L} J_k^T J_k$. -/
theorem observabilityGramian_eq_two_smul_sum (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    observabilityGramian dyn xInit uSeq p =
      (2 : ℝ) • ∑ k : Fin L,
        (predOutputJacobian dyn xInit uSeq p k)ᵀ * predOutputJacobian dyn xInit uSeq p k := by
  ext i₁ i₂
  simp only [observabilityGramian_def, observabilitySqrt_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  calc Real.sqrt 2 * predOutputJacobian dyn xInit uSeq p k j i₁ *
        (Real.sqrt 2 * predOutputJacobian dyn xInit uSeq p k j i₂)
      = (Real.sqrt 2 * Real.sqrt 2) *
          (predOutputJacobian dyn xInit uSeq p k j i₁ *
            predOutputJacobian dyn xInit uSeq p k j i₂) := by ring
    _ = 2 * (predOutputJacobian dyn xInit uSeq p k j i₁ *
          predOutputJacobian dyn xInit uSeq p k j i₂) := by rw [hsq]

/-- The Observability Gramian $\mathcal{O} = N N^T$ is always positive semidefinite. -/
theorem observabilityGramian_posSemidef (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    (observabilityGramian dyn xInit uSeq p).PosSemidef := by
  rw [observabilityGramian_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  have hrew : (∑ i : Fin np, ∑ j : Fin np, ∑ kj : Fin L × Fin ny,
      x i * (observabilitySqrt dyn xInit uSeq p i kj *
        observabilitySqrt dyn xInit uSeq p j kj * x j)) =
      ∑ kj : Fin L × Fin ny,
        (∑ i : Fin np, x i * observabilitySqrt dyn xInit uSeq p i kj) ^ 2 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun (kj : Fin L × Fin ny) (i : Fin np) ↦
      ∑ j : Fin np, x i * observabilitySqrt dyn xInit uSeq p i kj *
        (x j * observabilitySqrt dyn xInit uSeq p j kj))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (f := fun (kj : Fin L × Fin ny) (j : Fin np) ↦
      x i * observabilitySqrt dyn xInit uSeq p i kj *
        (x j * observabilitySqrt dyn xInit uSeq p j kj))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun kj _ ↦ by ring
  rw [hrew]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Second-order residual matrix $\mathcal{R}(p, x_{\mathrm{init}}, u_{\mathrm{seq}},
v_{\mathrm{seq}}) \in \mathbb{R}^{n_p \times n_p}$ in $\nabla_p^2 C = \mathcal{O} +
\nabla^2 \theta + \mathcal{R}$, indexed to match `Optimization.hessianMatrix`. -/
noncomputable def secondOrderResidual (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) (p : EuclideanSpace ℝ (Fin np)) :
    Matrix (Fin np) (Fin np) ℝ :=
  Matrix.of fun i j ↦
    2 * ∑ k : Fin L,
      ⟪fderiv ℝ (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k)) p
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)),
        horizonPredOutput dyn xInit uSeq p k -
          (horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k)⟫

/-- Definitional formula for `secondOrderResidual`. -/
theorem secondOrderResidual_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) (p : EuclideanSpace ℝ (Fin np)) :
    secondOrderResidual dyn xInit uSeq vSeq p =
      Matrix.of fun i j ↦
        2 * ∑ k : Fin L,
          ⟪fderiv ℝ (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k)) p
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)),
            horizonPredOutput dyn xInit uSeq p k -
              (horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k)⟫ := rfl

/-- In the noise-free case ($v_{\mathrm{seq}} = 0$) at $p = \bar{p}$, the second-order residual
$\mathcal{R}(\bar{p}, x_{\mathrm{init}}, u_{\mathrm{seq}}, 0)$ vanishes identically. -/
@[simp]
theorem secondOrderResidual_trueParam_zero (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    secondOrderResidual dyn xInit uSeq 0 dyn.trueParam = 0 := by
  ext i j
  simp [secondOrderResidual_def]

end ObservabilityGramianDefs

/-! ### 2. Gauss-Newton Second-Order Derivative Decomposition (Proposition 4.2) -/

section SecondOrderDecomposition

variable {nx nu np ny : ℕ}

private theorem hasFDerivAt_norm_sq_sub_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {p : E} (hg : DifferentiableAt ℝ g p) (c : F) :
    HasFDerivAt (fun q ↦ ‖c - g q‖ ^ 2)
      (-((2 : ℝ) • (innerSL ℝ (c - g p)).comp (fderiv ℝ g p))) p := by
  have hsub : HasFDerivAt (fun q ↦ c - g q) (-fderiv ℝ g p) p := by
    have h1 : HasFDerivAt (fun q ↦ c - g q) (0 - fderiv ℝ g p) p :=
      (hasFDerivAt_const c p).sub hg.hasFDerivAt
    rwa [zero_sub] at h1
  convert hsub.norm_sq using 1
  ext u
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_neg_right]
  ring

private theorem sndFDeriv_norm_sq_sub_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {p : E} (hg : ContDiffAt ℝ 2 g p) (c : F) (u w : E) :
    fderiv ℝ (fderiv ℝ (fun q ↦ ‖c - g q‖ ^ 2)) p u w =
      2 * ⟪fderiv ℝ g p u, fderiv ℝ g p w⟫ +
        2 * ⟪fderiv ℝ (fderiv ℝ g) p u w, g p - c⟫ := by
  have hdiff1 : ∀ᶠ q in 𝓝 p,
      fderiv ℝ (fun y ↦ ‖c - g y‖ ^ 2) q =
        -((2 : ℝ) • (innerSL ℝ (c - g q)).comp (fderiv ℝ g q)) := by
    filter_upwards [hg.eventually (by decide)] with q hq
    exact (hasFDerivAt_norm_sq_sub_const (hq.differentiableAt (by decide)) c).fderiv
  rw [Filter.EventuallyEq.fderiv_eq hdiff1]
  have hg1 : DifferentiableAt ℝ g p := hg.differentiableAt (by decide)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  let inSL : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hsub1 : HasFDerivAt (fun q ↦ c - g q) (-fderiv ℝ g p) p := by
    have h1 : HasFDerivAt (fun q ↦ c - g q) (0 - fderiv ℝ g p) p :=
      (hasFDerivAt_const c p).sub hg1.hasFDerivAt
    rwa [zero_sub] at h1
  have hL : HasFDerivAt (fun q ↦ inSL (c - g q)) (inSL.comp (-fderiv ℝ g p)) p :=
    inSL.hasFDerivAt.comp p hsub1
  have hbil := hL.clm_comp hg2.hasFDerivAt
  have hneg : HasFDerivAt (fun q ↦ -((2 : ℝ) • (inSL (c - g q)).comp (fderiv ℝ g q)))
      (-((2 : ℝ) • ((ContinuousLinearMap.compL ℝ E F ℝ (inSL (c - g p))).comp
        (fderiv ℝ (fderiv ℝ g) p) +
        ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ g p)).comp
          (inSL.comp (-fderiv ℝ g p))))) p :=
    (hbil.const_smul (2 : ℝ)).neg
  change (fderiv ℝ (fun q ↦ -((2 : ℝ) • (inSL (c - g q)).comp (fderiv ℝ g q))) p) u w = _
  rw [hneg.fderiv]
  simp only [inSL, neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  change -(2 * (⟪c - g p, fderiv ℝ (fderiv ℝ g) p u w⟫ +
      ⟪-(fderiv ℝ g p u), fderiv ℝ g p w⟫)) =
    2 * ⟪fderiv ℝ g p u, fderiv ℝ g p w⟫ + 2 * ⟪fderiv ℝ (fderiv ℝ g) p u w, g p - c⟫
  simp only [inner_neg_left, inner_sub_left, real_inner_comm (g p - c)]
  ring

/-- **Proposition 4.2 (`prop:diff_C`, noisy case)**: the Hessian matrix of the noisy MHPE
objective $C$ decomposes as $\nabla_p^2 C = \mathcal{O} + \nabla^2 \theta + \mathcal{R}$. -/
theorem hessianMatrix_cumulativeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    (p : EuclideanSpace ℝ (Fin np)) :
    Optimization.hessianMatrix (cumulativeError dyn θ xInit uSeq vSeq) p =
      observabilityGramian dyn xInit uSeq p + Optimization.hessianMatrix θ p +
        secondOrderResidual dyn xInit uSeq vSeq p := by
  ext i j
  rw [Optimization.hessianMatrix_apply, Matrix.add_apply, Matrix.add_apply,
    observabilityGramian_eq_two_smul_sum, Matrix.smul_apply, Matrix.sum_apply,
    Optimization.hessianMatrix_apply, secondOrderResidual_def, Matrix.of_apply]
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  let termFn : Fin L → EuclideanSpace ℝ (Fin np) → ℝ := fun k y ↦
    ‖(horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k) -
      horizonPredOutput dyn xInit uSeq y k‖ ^ 2
  have hsum_diff : ∀ k : Fin L, ContDiff ℝ 2 (termFn k) := fun k ↦
    ((contDiff_const (c := horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k)).sub
      ((contDiff_horizonPredOutput_param dyn xInit uSeq k).of_le (by decide))).norm_sq ℝ
  have hθ_diff : ContDiff ℝ 2 (θ : EuclideanSpace ℝ (Fin np) → ℝ) := θ.contDiff.of_le le_top
  let sumDeriv : EuclideanSpace ℝ (Fin np) →
      (EuclideanSpace ℝ (Fin np) →L[ℝ] ℝ) := fun q ↦ ∑ k : Fin L, fderiv ℝ (termFn k) q
  have hsumDeriv_eq : sumDeriv = ∑ k : Fin L, fderiv ℝ (termFn k) := by
    ext q
    simp [sumDeriv]
  have hf1 : fderiv ℝ (cumulativeError dyn θ xInit uSeq vSeq) =
      fun q ↦ sumDeriv q + fderiv ℝ (θ : _ → ℝ) q := by
    funext q
    have hcum : cumulativeError dyn θ xInit uSeq vSeq =
        (∑ k : Fin L, termFn k) + (θ : _ → ℝ) := by
      ext y
      simp [cumulativeError_def, termFn]
    rw [hcum, fderiv_add (DifferentiableAt.sum fun k _ ↦ (hsum_diff k).differentiable (by decide) q)
      (hθ_diff.differentiable (by decide) q),
      fderiv_sum fun k _ ↦ (hsum_diff k).differentiable (by decide) q]
  rw [hf1, hsumDeriv_eq]
  have hf2_sum : DifferentiableAt ℝ (∑ k : Fin L, fderiv ℝ (termFn k)) p :=
    DifferentiableAt.sum fun k _ ↦
      ((hsum_diff k).fderiv_right (m := 1) le_rfl).differentiable (by decide) p
  have hf2_θ : DifferentiableAt ℝ (fderiv ℝ (θ : EuclideanSpace ℝ (Fin np) → ℝ)) p :=
    (hθ_diff.fderiv_right (m := 1) le_rfl).differentiable (by decide) p
  have hadd_fderiv : fderiv ℝ (fun q ↦ (∑ k : Fin L, fderiv ℝ (termFn k)) q +
      fderiv ℝ (θ : _ → ℝ) q) p =
      fderiv ℝ (∑ k : Fin L, fderiv ℝ (termFn k)) p + fderiv ℝ (fderiv ℝ (θ : _ → ℝ)) p :=
    fderiv_add hf2_sum hf2_θ
  have hsum_fderiv : fderiv ℝ (∑ k : Fin L, fderiv ℝ (termFn k)) p =
      ∑ k : Fin L, fderiv ℝ (fderiv ℝ (termFn k)) p :=
    fderiv_sum fun k _ ↦ ((hsum_diff k).fderiv_right (m := 1) le_rfl).differentiable (by decide) p
  rw [hadd_fderiv, hsum_fderiv]
  simp only [add_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ k : Fin L,
      fderiv ℝ (fderiv ℝ (termFn k)) p ei ej =
      2 * ((predOutputJacobian dyn xInit uSeq p k)ᵀ * predOutputJacobian dyn xInit uSeq p k) i j +
        2 * ⟪fderiv ℝ (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k)) p ei ej,
          horizonPredOutput dyn xInit uSeq p k -
            (horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k)⟫ := by
    intro k
    have hk_c2 : ContDiffAt ℝ 2 (fun q ↦ horizonPredOutput dyn xInit uSeq q k) p :=
      ((contDiff_horizonPredOutput_param dyn xInit uSeq k).of_le (by decide)).contDiffAt
    dsimp only [termFn]
    rw [sndFDeriv_norm_sq_sub_const hk_c2 _ ei ej]
    congr 2
    dsimp only [ei, ej]
    rw [Matrix.mul_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [predOutputJacobian_def, star_trivial, dotProduct, Matrix.transpose_apply,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  have hsum_eq : ∑ k : Fin L, fderiv ℝ (fderiv ℝ (termFn k)) p ei ej =
      ∑ k : Fin L, (2 * ((predOutputJacobian dyn xInit uSeq p k)ᵀ *
          predOutputJacobian dyn xInit uSeq p k) i j +
        2 * ⟪fderiv ℝ (fderiv ℝ (fun q ↦ horizonPredOutput dyn xInit uSeq q k)) p ei ej,
          horizonPredOutput dyn xInit uSeq p k -
            (horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k)⟫) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_eq, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, add_right_comm]

/-- **Proposition 4.2 (`prop:diff_C`, noise-free case at $\bar{p}$)**:
$\nabla_p^2 \widebar{C}(\bar{p}, x_{\mathrm{init}}, u_{\mathrm{seq}}) =
\mathcal{O}(\bar{p}, x_{\mathrm{init}}, u_{\mathrm{seq}}) + \nabla^2 \theta(\bar{p})$. -/
theorem hessianMatrix_noiseFreeError_trueParam (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    Optimization.hessianMatrix (noiseFreeError dyn θ xInit uSeq) dyn.trueParam =
      observabilityGramian dyn xInit uSeq dyn.trueParam +
        Optimization.hessianMatrix θ dyn.trueParam := by
  have hnf : noiseFreeError dyn θ xInit uSeq = cumulativeError dyn θ xInit uSeq 0 := by
    funext p
    exact noiseFreeError_def dyn θ xInit uSeq p
  rw [hnf, hessianMatrix_cumulativeError, secondOrderResidual_trueParam_zero, add_zero]

/-- For any smooth convex penalty function $\theta$, its Hessian matrix $\nabla^2 \theta(p)$ is
positive semidefinite at every $p \in \mathbb{R}^{n_p}$. -/
theorem hessianMatrix_penalty_posSemidef (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (p : EuclideanSpace ℝ (Fin np)) :
    (Optimization.hessianMatrix θ p).PosSemidef := by
  have hθ2 : ContDiff ℝ 2 (θ : EuclideanSpace ℝ (Fin np) → ℝ) := θ.contDiff.of_le le_top
  have h0 : Optimization.hessianMatrix θ p - (0 : ℝ) • (1 : Matrix (Fin np) (Fin np) ℝ) =
      Optimization.hessianMatrix θ p := by simp
  rw [← h0, hessianMatrix_sub_smul_posSemidef_iff hθ2.contDiffAt 0]
  intro v
  simp only [zero_mul]
  let γ : ℝ → EuclideanSpace ℝ (Fin np) := fun t ↦ p + t • v
  let φ : ℝ → ℝ := fun t ↦ θ (γ t)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hγ_lin : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      dsimp only [γ]
      conv_lhs => rw [← one_smul ℝ p, ← hab, add_smul]
      simp only [smul_eq_mul, add_smul, mul_smul]
      module
    dsimp only [φ]
    rw [hγ_lin]
    exact θ.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  have hθ1 : Differentiable ℝ (θ : EuclideanSpace ℝ (Fin np) → ℝ) := hθ2.differentiable (by decide)
  have hθ2' : Differentiable ℝ (fderiv ℝ (θ : EuclideanSpace ℝ (Fin np) → ℝ)) :=
    (hθ2.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (θ : _ → ℝ) (γ t) v) t := fun t ↦
    (hθ1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ_deriv2 : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ (θ : _ → ℝ) (γ s) v)
      (fderiv ℝ (fderiv ℝ (θ : _ → ℝ)) (γ t) v v) t := fun t ↦ by
    have hdf : HasDerivAt (fun s ↦ fderiv ℝ (θ : _ → ℝ) (γ s))
        (fderiv ℝ (fderiv ℝ (θ : _ → ℝ)) (γ t) v) t :=
      (hθ2' (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa only [map_zero, add_zero] using hdf.clm_apply (hasDerivAt_const t v)
  have hderiv_eq : deriv φ = fun t ↦ fderiv ℝ (θ : _ → ℝ) (γ t) v :=
    funext fun t ↦ (hφ_deriv t).deriv
  have hmono : Monotone (fun t ↦ fderiv ℝ (θ : _ → ℝ) (γ t) v) := by
    rw [← hderiv_eq]
    exact monotoneOn_univ.mp (hφ_conv.monotoneOn_deriv fun t _ ↦ (hφ_deriv t).differentiableAt)
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ (θ : _ → ℝ)) (γ 0) v v := by
    refine ge_of_tendsto' (hφ_deriv2 0).tendsto_slope_zero fun t ↦ ?_
    by_cases ht : t = 0
    · simp [ht]
    · simp only [smul_eq_mul, inv_mul_eq_div]
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono (by linarith : 0 + t ≤ 0))) hneg.le
      · exact div_nonneg (sub_nonneg.mpr (hmono (by linarith : 0 ≤ 0 + t))) hpos.le
  simpa only [γ, zero_smul, add_zero] using hnonneg

end SecondOrderDecomposition

/-! ### 3. L-Step Observability After Feedback (Definition 4.1) -/

section ObservabilityAfterFeedback

variable {nx nu np ny : ℕ}

/-- **Definition 4.1 (`as:observability_feedback`)**: system `dyn` is $L$-step observable after
feedback on $\widebar{B}(0, M)$ at time $t \ge L - 1$ with level $\bar{\delta}$ if for every
$x_{t-L+1} \in \widebar{B}(0, M)$ there exists $u_{t,L} \in \mathcal{U}^L$ such that
$\mathcal{O}(\bar{p}, x_{t-L+1}, u_{t,L}) \succeq \bar{\delta} I$. -/
def IsLStepObservableAfterFeedback (dyn : ParamDynamics nx nu np ny) (L : ℕ)
    (M δbar : ℝ) : Prop :=
  ∀ xInit : EuclideanSpace ℝ (Fin nx), ‖xInit‖ ≤ M →
    ∃ uSeq : Fin L → EuclideanSpace ℝ (Fin nu),
      (∀ k, uSeq k ∈ dyn.ctrlSet) ∧
      (observabilityGramian dyn xInit uSeq dyn.trueParam -
        δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef

/-- Definitional characterization of `IsLStepObservableAfterFeedback`. -/
theorem isLStepObservableAfterFeedback_def (dyn : ParamDynamics nx nu np ny) (L : ℕ)
    (M δbar : ℝ) :
    IsLStepObservableAfterFeedback dyn L M δbar =
      (∀ xInit : EuclideanSpace ℝ (Fin nx), ‖xInit‖ ≤ M →
        ∃ uSeq : Fin L → EuclideanSpace ℝ (Fin nu),
          (∀ k, uSeq k ∈ dyn.ctrlSet) ∧
          (observabilityGramian dyn xInit uSeq dyn.trueParam -
            δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef) := rfl

end ObservabilityAfterFeedback

end Papers.arxiv_2303_13993

end
