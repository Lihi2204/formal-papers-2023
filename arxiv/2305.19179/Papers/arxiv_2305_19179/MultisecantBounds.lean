module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.Defs

/-!
# Multisecant Hessian Approximation Bounds and Type I / Type II Models

Formalization under standard Lean axioms of the multisecant Hessian approximation error bounds,
Type I / Type II objective and gradient upper bounds, and subspace / out-of-subspace Hessian
estimation bounds from Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration Framework
with Explicit Global (Accelerated) Convergence Rates* (`arXiv:2305.19179v1`).

## Main declarations

* `hessianMatrix`: standard-basis matrix representation of `TauCeti.hessianOperator f x`, with
  `hessianMatrix_def`, `toEuclideanLin_hessianMatrix`, `l2_opNorm_hessianMatrix`,
  `isSymm_hessianMatrix`, and `hessianMatrix_sub_norm_le`.
* `norm_gradDiffCol_sub_hessian_dirCol_le`: column-wise secant bound handling both nondegenerate
  and degenerate (`y i = z i`) secant pairs.
* `norm_hessian_dirMatrix_sub_gradDiffMatrix_apply_le`,
  `abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le`,
  `l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le`,
  `norm_transpose_hessian_dirMatrix_sub_gradDiffMatrix_le`: weighted and operator-norm multisecant
  approximation bounds.
* `sum_abs_mul_le_norm_mul_norm`, `inner_dirMatrix_gradDiffMatrix_sub_hessian_le`,
  `type1_upper_bound`, `type2_upper_bound`: quadratic-form estimate and Type I / Type II upper
  bounds for cubic-regularized multisecant steps.
* `h0Matrix`, `tildeH0Matrix`, `tildeH0Matrix_eq_proj_symm`,
  `norm_tildeH0Matrix_sub_proj_hessian_le`, `norm_one_sub_gramProj_hessian_dirMatrix_le`,
  `norm_one_sub_gramProj_hessian_dirMatrix_div_le`: subspace and out-of-subspace Hessian bounds.

## Source correspondence

`ms.tex`:
* `\label{thm:bound_secant_alpha}` (`\eqref{eq:bound_hessian_scalar}`,
  `\eqref{eq:bound_hessian_dalpha}`): `abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le`,
  `l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le`,
  `norm_transpose_hessian_dirMatrix_sub_gradDiffMatrix_le`.
* `\label{thm:upper_bound_algo}` (`\eqref{eq:type1_bound}`, `\eqref{eq:type2_bound}`):
  `type1_upper_bound`, `type2_upper_bound`.

`missingproofs.tex`:
* `\label{eq:def_h0}`, `\label{prop:accuracy_estimation}`: `h0Matrix`, `tildeH0Matrix`,
  `tildeH0Matrix_eq_proj_symm`, `norm_tildeH0Matrix_sub_proj_hessian_le`.
* `\label{prop:bound_projector_hessian}`: `norm_one_sub_gramProj_hessian_dirMatrix_le`,
  `norm_one_sub_gramProj_hessian_dirMatrix_le'`,
  `norm_one_sub_gramProj_hessian_dirMatrix_div_le`.

## Source notes

None; `norm_tildeH0Matrix_sub_proj_hessian_le` omits the unused Requirement 1b hypothesis of
`\label{prop:accuracy_estimation}` while making `IsUnit (Dᵀ * D)` and `TauCeti.HasLipschitzHessian`
explicit, and `norm_one_sub_gramProj_hessian_dirMatrix_div_le` guards `D α ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm

section HessianMatrix

variable {d : ℕ}

/-- Matrix representation of `TauCeti.hessianOperator f x` in the standard basis of
`EuclideanSpace ℝ (Fin d)`. -/
def hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦ (TauCeti.hessianOperator f x (EuclideanSpace.single j 1)) k

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f x =
      Matrix.of fun k j ↦ (TauCeti.hessianOperator f x (EuclideanSpace.single j 1)) k := rfl

@[simp, grind =]
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k j : Fin d) :
    hessianMatrix f x k j = (TauCeti.hessianOperator f x (EuclideanSpace.single j 1)) k := rfl

/-- Applying `(hessianMatrix f x).toEuclideanLin` agrees with `TauCeti.hessianOperator f x`. -/
theorem toEuclideanLin_hessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).toEuclideanLin v = TauCeti.hessianOperator f x v := by
  have hv := euclideanSpace_eq_sum_single v
  conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]
  ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The Euclidean linear map induced by `hessianMatrix f x` equals `TauCeti.hessianOperator f x`.
-/
theorem toEuclideanLin_hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).toEuclideanLin = TauCeti.hessianOperator f x :=
  LinearMap.ext fun v ↦ toEuclideanLin_hessianMatrix_apply f x v

/-- The continuous linear map `Matrix.toEuclideanCLM (hessianMatrix f x)` equals
`TauCeti.hessianOperator f x`. -/
theorem toEuclideanCLM_hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) = TauCeti.hessianOperator f x := by
  ext v
  simp [toEuclideanLin_hessianMatrix_apply]

/-- The Euclidean operator norm of `hessianMatrix f x` equals `‖TauCeti.hessianOperator f x‖`. -/
theorem l2_opNorm_hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x‖ = ‖TauCeti.hessianOperator f x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_hessianMatrix]

/-- Symmetry of `hessianMatrix f x` when `f` has a Lipschitz continuous Hessian. -/
theorem isSymm_hessianMatrix {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).IsSymm := by
  ext k j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  have hsym := hf.isSymmetric_hessian x (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hsym

/-- Lipschitz continuity of `hessianMatrix f` in the Euclidean operator norm. -/
theorem hessianMatrix_sub_norm_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (y z : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f y - hessianMatrix f z‖ ≤ L * ‖y - z‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_hessianMatrix,
    toEuclideanCLM_hessianMatrix]
  exact hf.lipschitz_hessian y z

end HessianMatrix

section SecantBounds

/-- Cauchy-Schwarz inequality for absolute-value weighted coordinates:
`∑ i, |α i| * ε i ≤ ‖α‖ * ‖ε‖`. -/
theorem sum_abs_mul_le_norm_mul_norm {n : ℕ} (α ε : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |α i| * ε i ≤ ‖α‖ * ‖ε‖ := by
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |α i|
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |ε i|
  have hu : ‖u‖ = ‖α‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, sq_abs]
  have hv : ‖v‖ = ‖ε‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, sq_abs]
  calc
    ∑ i : Fin n, |α i| * ε i ≤ ∑ i : Fin n, |α i| * |ε i| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    _ = ⟪u, v⟫_ℝ := by simp [u, v, PiLp.inner_apply, mul_comm]
    _ ≤ |⟪u, v⟫_ℝ| := le_abs_self _
    _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = ‖α‖ * ‖ε‖ := by rw [hu, hv]

variable {d N : ℕ}

/-- Column-wise secant approximation bound: for every index `i` (handling both `y i ≠ z i` and
degenerate `y i = z i` columns),
`‖gradDiffCol f y z i - TauCeti.hessianOperator f x (dirCol y z i)‖ ≤ (L / 2) * ε i`. -/
theorem norm_gradDiffCol_sub_hessian_dirCol_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (y z : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖gradDiffCol f y z i - TauCeti.hessianOperator f x (dirCol y z i)‖ ≤
      (L / 2) * errorVector y z x i := by
  by_cases hne : y i = z i
  · have hnn : 0 ≤ (L / 2) * errorVector y z x i :=
      mul_nonneg (div_nonneg hf.nonneg zero_le_two) (errorVector_nonneg y z x i)
    simpa [gradDiffCol_def, dirCol_def, hne] using hnn
  · set r : ℝ := ‖y i - z i‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdiff :
        gradDiffCol f y z i - TauCeti.hessianOperator f x (dirCol y z i) =
          r⁻¹ • ((gradient f (y i) - gradient f (z i) -
              TauCeti.hessianOperator f (z i) (y i - z i)) +
            (TauCeti.hessianOperator f (z i) - TauCeti.hessianOperator f x) (y i - z i)) := by
      rw [gradDiffCol_def, dirCol_def, map_smul, ← smul_sub]
      congr 1
      simp only [sub_apply]
      abel
    have h1 :
        ‖gradient f (y i) - gradient f (z i) - TauCeti.hessianOperator f (z i) (y i - z i)‖ ≤
          L / 2 * r ^ 2 :=
      hf.norm_gradient_sub_sub_hessian_le (z i) (y i)
    have h2 :
        ‖(TauCeti.hessianOperator f (z i) - TauCeti.hessianOperator f x) (y i - z i)‖ ≤
          L * ‖z i - x‖ * r := by
      calc
        ‖(TauCeti.hessianOperator f (z i) - TauCeti.hessianOperator f x) (y i - z i)‖
            ≤ ‖TauCeti.hessianOperator f (z i) - TauCeti.hessianOperator f x‖ * r :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖z i - x‖) * r :=
            mul_le_mul_of_nonneg_right (hf.lipschitz_hessian (z i) x) hr_pos.le
    calc
      ‖gradDiffCol f y z i - TauCeti.hessianOperator f x (dirCol y z i)‖
          = r⁻¹ * ‖(gradient f (y i) - gradient f (z i) -
                TauCeti.hessianOperator f (z i) (y i - z i)) +
              (TauCeti.hessianOperator f (z i) - TauCeti.hessianOperator f x) (y i - z i)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      _ ≤ r⁻¹ * (L / 2 * r ^ 2 + L * ‖z i - x‖ * r) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
            (inv_nonneg.mpr hr_pos.le)
      _ = (L / 2) * errorVector y z x i := by
          rw [errorVector_apply]
          field_simp [hr_pos.ne']
          ring

/-- Action of `hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z` on `α`. -/
theorem toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    (hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α =
      TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
        (gradDiffMatrix f y z).toEuclideanLin α := by
  rw [map_sub, LinearMap.sub_apply, ← toEuclideanLin_mul_apply,
    toEuclideanLin_hessianMatrix_apply]

/-- Weighted vector bound on the secant Hessian residual `∇²f(x) (D α) - G α`. -/
theorem norm_hessian_dirMatrix_sub_gradDiffMatrix_apply_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
        (gradDiffMatrix f y z).toEuclideanLin α‖ ≤
      (L / 2) * ∑ i : Fin N, |α i| * errorVector y z x i := by
  have hα := euclideanSpace_eq_sum_single α
  have hDα : (dirMatrix y z).toEuclideanLin α = ∑ i : Fin N, α i • dirCol y z i := by
    conv_lhs => rw [hα]
    simp_rw [map_sum, map_smul, toEuclideanLin_dirMatrix_single]
  have hGα :
      (gradDiffMatrix f y z).toEuclideanLin α = ∑ i : Fin N, α i • gradDiffCol f y z i := by
    conv_lhs => rw [hα]
    simp_rw [map_sum, map_smul, toEuclideanLin_gradDiffMatrix_single]
  have hdiff :
      TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
          (gradDiffMatrix f y z).toEuclideanLin α =
        ∑ i : Fin N,
          α i • (TauCeti.hessianOperator f x (dirCol y z i) - gradDiffCol f y z i) := by
    rw [hDα, hGα, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_sub]
  calc
    ‖TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
        (gradDiffMatrix f y z).toEuclideanLin α‖
        = ‖∑ i : Fin N,
            α i • (TauCeti.hessianOperator f x (dirCol y z i) - gradDiffCol f y z i)‖ := by
          rw [hdiff]
    _ ≤ ∑ i : Fin N,
          ‖α i • (TauCeti.hessianOperator f x (dirCol y z i) - gradDiffCol f y z i)‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin N,
          |α i| * ‖gradDiffCol f y z i - TauCeti.hessianOperator f x (dirCol y z i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    _ ≤ ∑ i : Fin N, |α i| * ((L / 2) * errorVector y z x i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_gradDiffCol_sub_hessian_dirCol_le hf y z x i) (abs_nonneg _)
    _ = (L / 2) * ∑ i : Fin N, |α i| * errorVector y z x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Bilinear secant approximation error bound (`\label{thm:bound_secant_alpha}`,
`\eqref{eq:bound_hessian_scalar}`):
`|⟪w, (∇²f(x) D - G) α⟫| ≤ (L * ‖w‖ / 2) * ∑ i, |α i| * ε i`. -/
theorem abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x w : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    |⟪w, (hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α⟫_ℝ| ≤
      (L * ‖w‖ / 2) * ∑ i : Fin N, |α i| * errorVector y z x i := by
  rw [toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix]
  calc
    |⟪w, TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
        (gradDiffMatrix f y z).toEuclideanLin α⟫_ℝ|
        ≤ ‖w‖ * ‖TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
            (gradDiffMatrix f y z).toEuclideanLin α‖ :=
          abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * ((L / 2) * ∑ i : Fin N, |α i| * errorVector y z x i) :=
        mul_le_mul_of_nonneg_left
          (norm_hessian_dirMatrix_sub_gradDiffMatrix_apply_le hf y z x α) (norm_nonneg w)
    _ = (L * ‖w‖ / 2) * ∑ i : Fin N, |α i| * errorVector y z x i := by ring

/-- Euclidean operator-norm multisecant error bound (`\label{thm:bound_secant_alpha}`,
`\eqref{eq:bound_hessian_dalpha}`): `‖∇²f(x) D - G‖ ≤ (L / 2) * ‖ε‖`. -/
theorem l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z‖ ≤
      (L / 2) * ‖errorVector y z x‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg hf.nonneg zero_le_two) (norm_nonneg _)) fun α ↦ ?_
  change ‖(hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α‖ ≤
    (L / 2) * ‖errorVector y z x‖ * ‖α‖
  rw [toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix]
  calc
    ‖TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
        (gradDiffMatrix f y z).toEuclideanLin α‖
        ≤ (L / 2) * ∑ i : Fin N, |α i| * errorVector y z x i :=
          norm_hessian_dirMatrix_sub_gradDiffMatrix_apply_le hf y z x α
    _ ≤ (L / 2) * (‖α‖ * ‖errorVector y z x‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_mul_le_norm_mul_norm α (errorVector y z x))
          (div_nonneg hf.nonneg zero_le_two)
    _ = (L / 2) * ‖errorVector y z x‖ * ‖α‖ := by ring

/-- Vector-norm multisecant error bound (`\label{thm:bound_secant_alpha}`,
`\eqref{eq:bound_hessian_dalpha}`): `‖(∇²f(x) D - G)ᵀ w‖ ≤ (L * ‖w‖ / 2) * ‖ε‖`. -/
theorem norm_transpose_hessian_dirMatrix_sub_gradDiffMatrix_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x w : EuclideanSpace ℝ (Fin d)) :
    ‖((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z)ᵀ).toEuclideanLin w‖ ≤
      (L * ‖w‖ / 2) * ‖errorVector y z x‖ := by
  calc
    ‖((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z)ᵀ).toEuclideanLin w‖
        ≤ ‖(hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z)ᵀ‖ * ‖w‖ :=
          norm_toEuclideanLin_le _ w
    _ = ‖hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z‖ * ‖w‖ := by
        rw [l2_opNorm_transpose]
    _ ≤ ((L / 2) * ‖errorVector y z x‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x) (norm_nonneg w)
    _ = (L * ‖w‖ / 2) * ‖errorVector y z x‖ := by ring

end SecantBounds

section UpperBoundModels

variable {d N : ℕ}

/-- Quadratic-form secant approximation error bound:
`|⟪D α, G α - ∇²f(x) (D α)⟫| ≤ (L / 2) * ‖D‖ * ‖ε‖ * ‖α‖ ^ 2`. -/
theorem inner_dirMatrix_gradDiffMatrix_sub_hessian_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    |⟪(dirMatrix y z).toEuclideanLin α,
        (gradDiffMatrix f y z).toEuclideanLin α -
          TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α)⟫_ℝ| ≤
      (L / 2) * ‖dirMatrix y z‖ * ‖errorVector y z x‖ * ‖α‖ ^ 2 := by
  have heq :
      ⟪(dirMatrix y z).toEuclideanLin α,
          (gradDiffMatrix f y z).toEuclideanLin α -
            TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α)⟫_ℝ =
        -⟪(dirMatrix y z).toEuclideanLin α,
            (hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α⟫_ℝ := by
    rw [toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix, ← inner_neg_right, neg_sub]
  rw [heq, abs_neg]
  calc
    |⟪(dirMatrix y z).toEuclideanLin α,
        (hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α⟫_ℝ|
        ≤ (L * ‖(dirMatrix y z).toEuclideanLin α‖ / 2) *
            ∑ i : Fin N, |α i| * errorVector y z x i :=
          abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x
            ((dirMatrix y z).toEuclideanLin α) α
    _ ≤ (L * (‖dirMatrix y z‖ * ‖α‖) / 2) * (‖α‖ * ‖errorVector y z x‖) := by
        refine mul_le_mul ?_ (sum_abs_mul_le_norm_mul_norm α (errorVector y z x)) ?_ ?_
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (dirMatrix y z) α) hf.nonneg)
            zero_le_two
        · exact Finset.sum_nonneg fun i _ ↦
            mul_nonneg (abs_nonneg _) (errorVector_nonneg y z x i)
        · exact div_nonneg
            (mul_nonneg hf.nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))) zero_le_two
    _ = (L / 2) * ‖dirMatrix y z‖ * ‖errorVector y z x‖ * ‖α‖ ^ 2 := by ring

/-- Type I cubic-regularized multisecant upper bound (`\label{thm:upper_bound_algo}`,
`\eqref{eq:type1_bound}`): for `x_next = x + D α`, `f x_next ≤ type1Model f D G ε L x α`. -/
theorem type1_upper_bound {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (y z : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    f (x + (dirMatrix y z).toEuclideanLin α) ≤
      type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) L x α := by
  have hcub := hf.apply_le_add_inner_add_half_hessian_add_cubic x
    (x + (dirMatrix y z).toEuclideanLin α)
  rw [add_sub_cancel_left] at hcub
  have hcomm := real_inner_comm ((dirMatrix y z).toEuclideanLin α)
    (TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α))
  have hquad_err := (abs_le.mp (inner_dirMatrix_gradDiffMatrix_sub_hessian_le hf y z x α)).1
  rw [inner_sub_right] at hquad_err
  have hH_quad :
      ⟪α, (type1Matrix (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) L).toEuclideanLin
          α⟫_ℝ =
        ⟪(dirMatrix y z).toEuclideanLin α, (gradDiffMatrix f y z).toEuclideanLin α⟫_ℝ +
          (L / 2) * ‖dirMatrix y z‖ * ‖errorVector y z x‖ * ‖α‖ ^ 2 := by
    rw [type1Matrix_def, ← subproblemMatrix_def, inner_subproblemMatrix_self, map_smul,
      LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [type1Model_def, hH_quad]
  linarith

/-- Type II gradient-norm upper bound (`\label{thm:upper_bound_algo}`, `\eqref{eq:type2_bound}`):
for `x_next = x + D α`, `‖gradient f x_next‖ ≤ type2Model f D G ε L x α`. -/
theorem type2_upper_bound {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (y z : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    ‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖ ≤
      type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) L x α := by
  have hsplit :
      gradient f (x + (dirMatrix y z).toEuclideanLin α) =
        (gradient f (x + (dirMatrix y z).toEuclideanLin α) - gradient f x -
            TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α)) +
          (TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
            (gradDiffMatrix f y z).toEuclideanLin α) +
          (gradient f x + (gradDiffMatrix f y z).toEuclideanLin α) := by
    abel
  have ht1 := hf.norm_gradient_sub_sub_hessian_le x (x + (dirMatrix y z).toEuclideanLin α)
  rw [add_sub_cancel_left] at ht1
  have ht2 := norm_hessian_dirMatrix_sub_gradDiffMatrix_apply_le hf y z x α
  calc
    ‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖
        ≤ ‖gradient f (x + (dirMatrix y z).toEuclideanLin α) - gradient f x -
              TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α)‖ +
            ‖TauCeti.hessianOperator f x ((dirMatrix y z).toEuclideanLin α) -
              (gradDiffMatrix f y z).toEuclideanLin α‖ +
            ‖gradient f x + (gradDiffMatrix f y z).toEuclideanLin α‖ := by
          conv_lhs => rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L / 2 * ‖(dirMatrix y z).toEuclideanLin α‖ ^ 2 +
          (L / 2) * (∑ i : Fin N, |α i| * errorVector y z x i) +
          ‖gradient f x + (gradDiffMatrix f y z).toEuclideanLin α‖ :=
        add_le_add (add_le_add ht1 ht2) le_rfl
    _ = type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) L x α := by
        rw [type2Model_def]
        ring

end UpperBoundModels

section SubspaceHessianApproximation

variable {d N : ℕ}

/-- Unregularized symmetrized subspace Hessian approximation `H₀ = (Gᵀ * D + Dᵀ * G) / 2`. -/
def h0Matrix (D G : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  subproblemMatrix D G 0

/-- Definitional unfolding of `h0Matrix`. -/
theorem h0Matrix_def (D G : Matrix (Fin d) (Fin N) ℝ) :
    h0Matrix D G = subproblemMatrix D G 0 := rfl

/-- Explicit formula `h0Matrix D G = (1 / 2) • (Gᵀ * D + Dᵀ * G)`. -/
theorem h0Matrix_eq (D G : Matrix (Fin d) (Fin N) ℝ) :
    h0Matrix D G = ((1 : ℝ) / 2) • (Gᵀ * D + Dᵀ * G) := by
  rw [h0Matrix_def, subproblemMatrix_def, add_zero]

/-- Symmetry of `h0Matrix D G`. -/
theorem isSymm_h0Matrix (D G : Matrix (Fin d) (Fin N) ℝ) : (h0Matrix D G).IsSymm := by
  rw [h0Matrix_def]
  exact isSymm_subproblemMatrix D G Matrix.isSymm_zero

/-- Lifted ambient-space Hessian approximation `H̃₀ = D_†ᵀ * H₀ * D_†`. -/
def tildeH0Matrix (D G : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (pseudoInvLeft D)ᵀ * h0Matrix D G * pseudoInvLeft D

/-- Definitional unfolding of `tildeH0Matrix`. -/
theorem tildeH0Matrix_def (D G : Matrix (Fin d) (Fin N) ℝ) :
    tildeH0Matrix D G = (pseudoInvLeft D)ᵀ * h0Matrix D G * pseudoInvLeft D := rfl

/-- Symmetry of `tildeH0Matrix D G`. -/
theorem isSymm_tildeH0Matrix (D G : Matrix (Fin d) (Fin N) ℝ) : (tildeH0Matrix D G).IsSymm := by
  rw [Matrix.IsSymm, tildeH0Matrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_h0Matrix D G).eq, Matrix.mul_assoc]

/-- Symmetric projector form `H̃₀ = (1 / 2) • (P * G * D_† + D_†ᵀ * Gᵀ * P)`. -/
theorem tildeH0Matrix_eq_proj_symm (D G : Matrix (Fin d) (Fin N) ℝ) :
    tildeH0Matrix D G =
      ((1 : ℝ) / 2) •
        (gramProj D * G * pseudoInvLeft D + (pseudoInvLeft D)ᵀ * Gᵀ * gramProj D) := by
  have hP_left : (pseudoInvLeft D)ᵀ * Dᵀ = gramProj D := by
    rw [← Matrix.transpose_mul, ← gramProj_eq_mul_pseudoInvLeft, (isSymm_gramProj D).eq]
  rw [tildeH0Matrix_def, h0Matrix_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    (pseudoInvLeft D)ᵀ * (Gᵀ * D + Dᵀ * G) * pseudoInvLeft D
        = (pseudoInvLeft D)ᵀ * (Gᵀ * D) * pseudoInvLeft D +
            (pseudoInvLeft D)ᵀ * (Dᵀ * G) * pseudoInvLeft D := by
          rw [Matrix.mul_add, Matrix.add_mul]
    _ = ((pseudoInvLeft D)ᵀ * Gᵀ) * (D * pseudoInvLeft D) +
          (((pseudoInvLeft D)ᵀ * Dᵀ) * G) * pseudoInvLeft D := by
          simp only [Matrix.mul_assoc]
    _ = (pseudoInvLeft D)ᵀ * Gᵀ * gramProj D + gramProj D * G * pseudoInvLeft D := by
        rw [← gramProj_eq_mul_pseudoInvLeft, hP_left]
    _ = gramProj D * G * pseudoInvLeft D + (pseudoInvLeft D)ᵀ * Gᵀ * gramProj D := add_comm _ _

/-- Subspace Hessian approximation error bound (`\label{prop:accuracy_estimation}`):
`‖(H̃₀ - P ∇²f(x) P) D α‖ ≤ (L / 2) * ‖D_†‖ * ‖ε‖ * ‖D α‖`.
Holds under `TauCeti.HasLipschitzHessian L f` and `IsUnit (Dᵀ * D)` without needing
Requirement 1b. -/
theorem norm_tildeH0Matrix_sub_proj_hessian_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖(tildeH0Matrix (dirMatrix y z) (gradDiffMatrix f y z) -
        gramProj (dirMatrix y z) * hessianMatrix f x * gramProj (dirMatrix y z)).toEuclideanLin
        ((dirMatrix y z).toEuclideanLin α)‖ ≤
      (L / 2) * ‖pseudoInvLeft (dirMatrix y z)‖ * ‖errorVector y z x‖ *
        ‖(dirMatrix y z).toEuclideanLin α‖ := by
  set D := dirMatrix y z
  set G := gradDiffMatrix f y z
  set P := gramProj D
  set Ddag := pseudoInvLeft D
  set H := hessianMatrix f x
  have hP_left : Ddagᵀ * Dᵀ = P := by
    rw [← Matrix.transpose_mul, ← gramProj_eq_mul_pseudoInvLeft, (isSymm_gramProj D).eq]
  have hsplit :
      tildeH0Matrix D G - P * H * P =
        ((1 : ℝ) / 2) • ((P * G * Ddag - P * H * P) + (Ddagᵀ * Gᵀ * P - P * H * P)) := by
    rw [tildeH0Matrix_eq_proj_symm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have h1_eq :
      (P * G * Ddag - P * H * P).toEuclideanLin (D.toEuclideanLin α) =
        P.toEuclideanLin ((G - H * D).toEuclideanLin α) := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      Matrix.sub_mul, Matrix.mul_assoc (P * G) Ddag D, pseudoInvLeft_mul_self hD,
      Matrix.mul_one, Matrix.mul_assoc (P * H) P D, gramProj_mul_self_right hD,
      Matrix.mul_assoc P H D, ← Matrix.mul_sub]
  have h1_bound :
      ‖(P * G * Ddag - P * H * P).toEuclideanLin (D.toEuclideanLin α)‖ ≤
        (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ := by
    rw [h1_eq]
    calc
      ‖P.toEuclideanLin ((G - H * D).toEuclideanLin α)‖
          ≤ ‖(G - H * D).toEuclideanLin α‖ := norm_toEuclideanLin_gramProj_le hD _
      _ = ‖(H * D - G).toEuclideanLin α‖ := by
          rw [show (G - H * D).toEuclideanLin α = -((H * D - G).toEuclideanLin α) by
            rw [← LinearMap.neg_apply, ← map_neg, neg_sub], norm_neg]
      _ ≤ ‖H * D - G‖ * ‖α‖ := norm_toEuclideanLin_le (H * D - G) α
      _ ≤ ((L / 2) * ‖errorVector y z x‖) * (‖Ddag‖ * ‖D.toEuclideanLin α‖) := by
          refine mul_le_mul (l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x)
            (norm_le_opNorm_pseudoInvLeft_mul hD α) (norm_nonneg α) ?_
          exact mul_nonneg (div_nonneg hf.nonneg zero_le_two) (norm_nonneg _)
      _ = (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ := by ring
  have h2_eq :
      (Ddagᵀ * Gᵀ * P - P * H * P).toEuclideanLin (D.toEuclideanLin α) =
        Ddagᵀ.toEuclideanLin (((G - H * D)ᵀ).toEuclideanLin (D.toEuclideanLin α)) := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      Matrix.sub_mul, Matrix.mul_assoc (Ddagᵀ * Gᵀ) P D, gramProj_mul_self_right hD,
      Matrix.mul_assoc (P * H) P D, gramProj_mul_self_right hD,
      show P * H * D = Ddagᵀ * (H * D)ᵀ * D by
        rw [Matrix.transpose_mul, (isSymm_hessianMatrix hf x).eq, ← Matrix.mul_assoc, hP_left],
      Matrix.mul_assoc Ddagᵀ Gᵀ D, Matrix.mul_assoc Ddagᵀ ((H * D)ᵀ) D,
      ← Matrix.mul_sub Ddagᵀ, ← Matrix.sub_mul, ← Matrix.transpose_sub, ← Matrix.mul_assoc,
      toEuclideanLin_mul_apply]
  have h2_bound :
      ‖(Ddagᵀ * Gᵀ * P - P * H * P).toEuclideanLin (D.toEuclideanLin α)‖ ≤
        (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ := by
    rw [h2_eq]
    calc
      ‖Ddagᵀ.toEuclideanLin (((G - H * D)ᵀ).toEuclideanLin (D.toEuclideanLin α))‖
          ≤ ‖Ddagᵀ‖ * ‖((G - H * D)ᵀ).toEuclideanLin (D.toEuclideanLin α)‖ :=
            norm_toEuclideanLin_le Ddagᵀ _
      _ = ‖Ddag‖ * ‖((H * D - G)ᵀ).toEuclideanLin (D.toEuclideanLin α)‖ := by
          rw [l2_opNorm_transpose, show ((G - H * D)ᵀ).toEuclideanLin (D.toEuclideanLin α) =
              -(((H * D - G)ᵀ).toEuclideanLin (D.toEuclideanLin α)) by
            rw [← LinearMap.neg_apply, ← map_neg, ← Matrix.transpose_neg, neg_sub], norm_neg]
      _ ≤ ‖Ddag‖ * ((L * ‖D.toEuclideanLin α‖ / 2) * ‖errorVector y z x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_transpose_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x (D.toEuclideanLin α))
            (norm_nonneg Ddag)
      _ = (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ := by ring
  rw [hsplit, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  calc
    (1 : ℝ) / 2 * ‖(P * G * Ddag - P * H * P).toEuclideanLin (D.toEuclideanLin α) +
        (Ddagᵀ * Gᵀ * P - P * H * P).toEuclideanLin (D.toEuclideanLin α)‖
        ≤ (1 : ℝ) / 2 * (‖(P * G * Ddag - P * H * P).toEuclideanLin (D.toEuclideanLin α)‖ +
            ‖(Ddagᵀ * Gᵀ * P - P * H * P).toEuclideanLin (D.toEuclideanLin α)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 : ℝ) / 2 * ((L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ +
          (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_bound h2_bound) (by norm_num)
    _ = (L / 2) * ‖Ddag‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ := by ring

/-- Out-of-subspace Hessian approximation bound (`\label{prop:bound_projector_hessian}`, tight
product form): `‖(I - P) ∇²f(x) D α‖ ≤ (‖(I - P) G‖ + (L / 2) ‖ε‖) ‖D_†‖ ‖D α‖`. -/
theorem norm_one_sub_gramProj_hessian_dirMatrix_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖((1 - gramProj (dirMatrix y z)) * hessianMatrix f x).toEuclideanLin
        ((dirMatrix y z).toEuclideanLin α)‖ ≤
      (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ +
          (L / 2) * ‖errorVector y z x‖) *
        ‖pseudoInvLeft (dirMatrix y z)‖ * ‖(dirMatrix y z).toEuclideanLin α‖ := by
  have heq :
      ((1 - gramProj (dirMatrix y z)) * hessianMatrix f x).toEuclideanLin
          ((dirMatrix y z).toEuclideanLin α) =
        (1 - gramProj (dirMatrix y z)).toEuclideanLin
            ((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α) +
          ((1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z).toEuclideanLin α := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add,
      Matrix.mul_assoc, ← Matrix.mul_add, sub_add_cancel]
  have h1 :
      ‖(1 - gramProj (dirMatrix y z)).toEuclideanLin
          ((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α)‖ ≤
        (L / 2) * ‖errorVector y z x‖ * ‖α‖ := by
    calc
      ‖(1 - gramProj (dirMatrix y z)).toEuclideanLin
          ((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α)‖
          ≤ ‖(hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α‖ :=
            norm_toEuclideanLin_one_sub_gramProj_le hD _
      _ ≤ ‖hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z‖ * ‖α‖ :=
          norm_toEuclideanLin_le _ α
      _ ≤ ((L / 2) * ‖errorVector y z x‖) * ‖α‖ :=
          mul_le_mul_of_nonneg_right
            (l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x) (norm_nonneg α)
  have h2 :
      ‖((1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z).toEuclideanLin α‖ ≤
        ‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ * ‖α‖ :=
    norm_toEuclideanLin_le _ α
  have hnonneg :
      0 ≤ ‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ +
        (L / 2) * ‖errorVector y z x‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg hf.nonneg zero_le_two) (norm_nonneg _))
  calc
    ‖((1 - gramProj (dirMatrix y z)) * hessianMatrix f x).toEuclideanLin
        ((dirMatrix y z).toEuclideanLin α)‖
        ≤ ‖(1 - gramProj (dirMatrix y z)).toEuclideanLin
              ((hessianMatrix f x * dirMatrix y z - gradDiffMatrix f y z).toEuclideanLin α)‖ +
            ‖((1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z).toEuclideanLin α‖ := by
          rw [heq]; exact norm_add_le _ _
    _ ≤ (L / 2) * ‖errorVector y z x‖ * ‖α‖ +
          ‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ * ‖α‖ := add_le_add h1 h2
    _ = (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ +
          (L / 2) * ‖errorVector y z x‖) * ‖α‖ := by ring
    _ ≤ (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ +
          (L / 2) * ‖errorVector y z x‖) *
          (‖pseudoInvLeft (dirMatrix y z)‖ * ‖(dirMatrix y z).toEuclideanLin α‖) :=
        mul_le_mul_of_nonneg_left (norm_le_opNorm_pseudoInvLeft_mul hD α) hnonneg
    _ = (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ +
          (L / 2) * ‖errorVector y z x‖) *
          ‖pseudoInvLeft (dirMatrix y z)‖ * ‖(dirMatrix y z).toEuclideanLin α‖ := by ring

/-- Out-of-subspace Hessian approximation bound (`\label{prop:bound_projector_hessian}`, product
form with `L * ‖ε‖`). -/
theorem norm_one_sub_gramProj_hessian_dirMatrix_le' {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖((1 - gramProj (dirMatrix y z)) * hessianMatrix f x).toEuclideanLin
        ((dirMatrix y z).toEuclideanLin α)‖ ≤
      (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ + L * ‖errorVector y z x‖) *
        ‖pseudoInvLeft (dirMatrix y z)‖ * ‖(dirMatrix y z).toEuclideanLin α‖ := by
  have hle : (L / 2) * ‖errorVector y z x‖ ≤ L * ‖errorVector y z x‖ :=
    mul_le_mul_of_nonneg_right (half_le_self hf.nonneg) (norm_nonneg _)
  refine (norm_one_sub_gramProj_hessian_dirMatrix_le hf hD x α).trans ?_
  gcongr

/-- Out-of-subspace Hessian approximation bound (`\label{prop:bound_projector_hessian}`, divided
`condNumber` form). Note that `D α ≠ 0` guarantees `‖D‖ ≠ 0`, guarding both denominators. -/
theorem norm_one_sub_gramProj_hessian_dirMatrix_div_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    {α : EuclideanSpace ℝ (Fin N)} (hDa : (dirMatrix y z).toEuclideanLin α ≠ 0) :
    ‖((1 - gramProj (dirMatrix y z)) * hessianMatrix f x).toEuclideanLin
          ((dirMatrix y z).toEuclideanLin α)‖ /
        ‖(dirMatrix y z).toEuclideanLin α‖ ≤
      (‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ + L * ‖errorVector y z x‖) *
        (condNumber (dirMatrix y z) / ‖dirMatrix y z‖) := by
  have hDa_pos : 0 < ‖(dirMatrix y z).toEuclideanLin α‖ := norm_pos_iff.mpr hDa
  have hD_norm_ne : ‖dirMatrix y z‖ ≠ 0 := fun h0 ↦ by
    have hle := norm_toEuclideanLin_le (dirMatrix y z) α
    rw [h0, zero_mul] at hle
    exact hDa_pos.not_ge hle
  rw [condNumber_def, mul_div_cancel_right₀ _ hD_norm_ne]
  exact (div_le_iff₀ hDa_pos).mpr (norm_one_sub_gramProj_hessian_dirMatrix_le' hf hD x α)

end SubspaceHessianApproximation

end Papers.arxiv_2305_19179
