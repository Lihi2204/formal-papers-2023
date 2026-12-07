module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Vacek, Erin Carson, Kirk M.
   Soodhalter, "The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid
   V-Cycle Methods", arXiv:2306.06182 (v2, arXiv:2306.06182v3), https://arxiv.org/abs/2306.06182,
   DOI: https://doi.org/10.1137/23m1578255, SIAM Journal on Scientific Computing (2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2306_06182.Hierarchy

/-!
# Exact V-Cycle Error Propagator and Coarse-Level Perturbation Structure

Formalization of the foundational perturbation framework in Section 3 of Petr Vacek, Erin Carson,
and Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves on the Convergence of
Multigrid V-Cycle Methods* (`arXiv:2306.06182v3`, *SIAM Journal on Scientific Computing*, 2024,
`doi:10.1137/23m1578255`), proved under standard Lean axioms.

This module establishes the recursive exact V-cycle error propagation matrix $\mathbf{E}$ (with its
two-level specialization in Footnote 1), the coarse-to-fine error propagation matrix $\mathbf{S}$,
the Rayleigh-quotient maximum characterization and product upper bound on
$\|\mathbf{S}\|_{\mathbf{A}_0, \mathbf{A}}$ (avoiding division by
$\|\mathbf{P}_J \mathbf{S}_{J-1} \vec{v}\|_{\mathbf{A}}$ via submultiplicativity of
`Matrix.twoMetricEnergyOpNorm`, and assuming `[Nonempty (I 0)]` for
$\|\mathbf{S}\|_{\mathbf{A}_0, \mathbf{A}} = 1$ when $\mathbf{N}_j = \mathbf{0}$), single-step
error decompositions and energy-norm bounds, and a concrete non-diagonal two-level SPD Galerkin
witness.

## Main declarations

- **Exact V-cycle error propagation matrix $\mathbf{E}$**:
  `Papers.arxiv_2306_06182.exVCycleErrorMatrix`,
  `Papers.arxiv_2306_06182.exVCycleErrorMatrix_zero`,
  `Papers.arxiv_2306_06182.exVCycleErrorMatrix_succ`,
  `Papers.arxiv_2306_06182.exVCycleErrorMatrix_one`,
  `Papers.arxiv_2306_06182.exVCycleErrorMatrix_one_eq_twoGridErrorMatrix`,
  `Papers.arxiv_2306_06182.exVCycleStep_error_eq`,
  `Papers.arxiv_2306_06182.exVCycleIterate_error_eq`,
  `Papers.arxiv_2306_06182.energyNorm_sub_exVCycleStep_le`,
  `Papers.arxiv_2306_06182.energyNorm_sub_exVCycleIterate_le`.
- **Coarse-error propagation matrix $\mathbf{S}$ & perturbation bounds**:
  `Papers.arxiv_2306_06182.coarseErrorPropMatrix`,
  `Papers.arxiv_2306_06182.coarseErrorPropMatrix_zero`,
  `Papers.arxiv_2306_06182.coarseErrorPropMatrix_succ`,
  `Papers.arxiv_2306_06182.coarseErrorPropMatrix_one`,
  `Papers.arxiv_2306_06182.vCycleStep_sub_vCycleStep`,
  `Papers.arxiv_2306_06182.exVCycleStep_sub_vCycleStep`,
  `Papers.arxiv_2306_06182.isGreatest_energyNorm_coarseErrorPropMatrix_div`,
  `Papers.arxiv_2306_06182.energyOpNorm_coarseErrorPropMatrix_le_prod`,
  `Papers.arxiv_2306_06182.energyOpNorm_coarseErrorPropMatrix_lt_one`,
  `Papers.arxiv_2306_06182.energyOpNorm_coarseErrorPropMatrix_eq_one_of_zero`,
  `Papers.arxiv_2306_06182.energyOpNorm_coarseErrorPropMatrix_le_one`,
  `Papers.arxiv_2306_06182.sub_inVCycleStep_eq`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleStep_le`,
  `Papers.arxiv_2306_06182.energyNorm_exVCycleStep_sub_inVCycleStep_le`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleStep_le_coarse`,
  `Papers.arxiv_2306_06182.exists_galerkinHierarchy_contractive_fin_two`.

## Source correspondence

- `ex_article_current.tex` (`arXiv:2306.06182v3`):
  - Section `\label{sec:inV-cycle_analysis}` & Footnote 1:
    `exVCycleErrorMatrix`, `exVCycleErrorMatrix_one`,
    `exVCycleErrorMatrix_one_eq_twoGridErrorMatrix`, `exVCycleStep_error_eq`,
    `exVCycleIterate_error_eq`, `energyNorm_sub_exVCycleStep_le`,
    `energyNorm_sub_exVCycleIterate_le`.
  - `\label{eq:error_decompomposition}`: `sub_inVCycleStep_eq`.
  - `\label{eq:error_bound_with_difference}`: `energyNorm_sub_inVCycleStep_le`.
  - `\label{eq:matrixS}` & `\label{eq:difference=S_coarse_err}`:
    `coarseErrorPropMatrix`, `vCycleStep_sub_vCycleStep`, `exVCycleStep_sub_vCycleStep`.
  - `\label{eq:norm_of_S_definition}` & `\label{eq:galerkin_og_used}`:
    `isGreatest_energyNorm_coarseErrorPropMatrix_div`,
    `energyOpNorm_coarseErrorPropMatrix_le_prod`,
    `energyOpNorm_coarseErrorPropMatrix_lt_one`,
    `energyOpNorm_coarseErrorPropMatrix_eq_one_of_zero`,
    `energyOpNorm_coarseErrorPropMatrix_le_one`.
  - `\label{eq:difference_one_V_cycle_coarsest_err}`:
    `energyNorm_exVCycleStep_sub_inVCycleStep_le`.
  - `\label{eq:error_bound_with_difference_coarse}`:
    `energyNorm_sub_inVCycleStep_le_coarse`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Private Linear-Action Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix l m ℝ) (Y : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma toEuclideanLin_inv_cancel {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (v : EuclideanSpace ℝ n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one_apply]

private lemma inv_toEuclideanLin_cancel {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (v : EuclideanSpace ℝ n) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one_apply]

end Helpers

/-! ### 2. Exact V-Cycle Error Propagation Matrix `E` -/

section ExactVCycleError

/-- Recursive error propagation matrix `E_j` of the exact V-cycle method: `E_0 = 0`, and
`E_{j+1} = (1 - N_{j+1} A_{j+1})(1 - P_j (1 - E_j) A_j⁻¹ P_jᵀ A_{j+1})(1 - M_{j+1} A_{j+1})`. -/
noncomputable def exVCycleErrorMatrix {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) : ∀ j : ℕ, Matrix (I j) (I j) ℝ
  | 0 => 0
  | j + 1 =>
    (1 - N (j + 1) * A (j + 1)) *
      (1 - P j * (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1)) *
      (1 - M (j + 1) * A (j + 1))

/-- Definitional expansion of `exVCycleErrorMatrix`. -/
theorem exVCycleErrorMatrix_def {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) :
    exVCycleErrorMatrix A P M N = fun j ↦ match j with
      | 0 => 0
      | k + 1 =>
        (1 - N (k + 1) * A (k + 1)) *
          (1 - P k * (1 - exVCycleErrorMatrix A P M N k) * (A k)⁻¹ * (P k)ᵀ * A (k + 1)) *
          (1 - M (k + 1) * A (k + 1)) := by
  funext j
  cases j <;> rfl

/-- At the coarsest level `j = 0`, the exact V-cycle error propagation matrix is `0`. -/
@[simp, grind =]
theorem exVCycleErrorMatrix_zero {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) :
    exVCycleErrorMatrix A P M N 0 = 0 := rfl

/-- Recursive step equation for `exVCycleErrorMatrix` at level `j + 1`. -/
theorem exVCycleErrorMatrix_succ {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) (j : ℕ) :
    exVCycleErrorMatrix A P M N (j + 1) =
      (1 - N (j + 1) * A (j + 1)) *
        (1 - P j * (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1)) *
        (1 - M (j + 1) * A (j + 1)) := rfl

/-- Two-level specialization (`j = 1`) of `exVCycleErrorMatrix`:
`(1 - N 1 * A 1) * (1 - P 0 * (A 0)⁻¹ * (P 0)ᵀ * A 1) * (1 - M 1 * A 1)`. -/
theorem exVCycleErrorMatrix_one {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) :
    exVCycleErrorMatrix A P M N 1 =
      (1 - N 1 * A 1) * (1 - P 0 * (A 0)⁻¹ * (P 0)ᵀ * A 1) * (1 - M 1 * A 1) := by
  simp [exVCycleErrorMatrix_succ]

/-- In a Galerkin hierarchy of depth at least `1`, `exVCycleErrorMatrix A P M N 1` coincides with
`Matrix.twoGridErrorMatrix (A 1) (P 0) (1 - M 1 * A 1) (1 - N 1 * A 1) 1`. -/
theorem exVCycleErrorMatrix_one_eq_twoGridErrorMatrix {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ} (hJ : 1 ≤ J)
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M N : ∀ k, Matrix (I k) (I k) ℝ) :
    exVCycleErrorMatrix A P M N 1 =
      Matrix.twoGridErrorMatrix (A 1) (P 0) (1 - M 1 * A 1) (1 - N 1 * A 1) 1 := by
  rw [exVCycleErrorMatrix_one, twoGridErrorMatrix_one, amgErrorPropagation_def,
    amgCoarseCorrection_def, ← hH.galerkin_eq 0 hJ]

/-- Single-step error propagation for `exVCycleStep`: if `A k` is invertible for all `k ≤ j` and
`(A j).toEuclideanLin x = f`, then `x - exVCycleStep A P M N j f v₀` equals
`(exVCycleErrorMatrix A P M N j).toEuclideanLin (x - v₀)`. -/
theorem exVCycleStep_error_eq {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) {j : ℕ} (hunit : ∀ k ≤ j, IsUnit (A k))
    {f x : EuclideanSpace ℝ (I j)} (hx : (A j).toEuclideanLin x = f)
    (v₀ : EuclideanSpace ℝ (I j)) :
    x - exVCycleStep A P M N j f v₀ =
      (exVCycleErrorMatrix A P M N j).toEuclideanLin (x - v₀) := by
  induction j with
  | zero =>
    rw [exVCycleStep_def, vCycleStep_zero, exactSolveCoarse_apply, ← hx,
      inv_toEuclideanLin_cancel (hunit 0 le_rfl), sub_self, exVCycleErrorMatrix_zero]
    simp
  | succ j ih =>
    rw [exVCycleStep_def, vCycleStep_succ]
    dsimp only
    set v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
    set f_coarse := (P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁)
    set v₂ := vCycleStep A P M N (exactSolveCoarse (A 0)) j f_coarse 0
    set v₃ := v₁ + (P j).toEuclideanLin v₂
    have hunit_j : ∀ k ≤ j, IsUnit (A k) := fun k hk ↦ hunit k (Nat.le_succ_of_le hk)
    have hAj : IsUnit (A j) := hunit j (Nat.le_succ j)
    have hx_mul : A (j + 1) *ᵥ x.ofLp = f.ofLp := congr_arg WithLp.ofLp hx
    have hv₁_err : x - v₁ = (1 - M (j + 1) * A (j + 1)).toEuclideanLin (x - v₀) :=
      WithLp.ofLp_injective 2 (affineSmoother_sub_eq hx_mul v₀.ofLp)
    have hf_coarse : f_coarse = ((P j)ᵀ * A (j + 1)).toEuclideanLin (x - v₁) := by
      rw [toEuclideanLin_mul_apply]
      simp only [f_coarse, ← hx, map_sub]
    let x_c : EuclideanSpace ℝ (I j) := (A j)⁻¹.toEuclideanLin f_coarse
    have hxc_sol : (A j).toEuclideanLin x_c = f_coarse := toEuclideanLin_inv_cancel hAj f_coarse
    have hv₂_err : x_c - v₂ = (exVCycleErrorMatrix A P M N j).toEuclideanLin (x_c - 0) :=
      ih hunit_j hxc_sol 0
    have hv₂_eq : v₂ = (1 - exVCycleErrorMatrix A P M N j).toEuclideanLin x_c := by
      rw [sub_zero, sub_eq_iff_eq_add] at hv₂_err
      have hsub : v₂ = x_c - (exVCycleErrorMatrix A P M N j).toEuclideanLin x_c :=
        (sub_eq_of_eq_add' hv₂_err).symm
      rw [hsub]
      apply WithLp.ofLp_injective 2
      change x_c.ofLp - exVCycleErrorMatrix A P M N j *ᵥ x_c.ofLp =
        (1 - exVCycleErrorMatrix A P M N j) *ᵥ x_c.ofLp
      rw [sub_mulVec, one_mulVec]
    have hv₂_full : v₂ =
        ((1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1)).toEuclideanLin
          (x - v₁) := by
      rw [hv₂_eq, show x_c = (A j)⁻¹.toEuclideanLin f_coarse from rfl, hf_coarse]
      simp only [toEuclideanLin_mul_apply]
    have hv₃_err : x - v₃ =
        (1 - P j * (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ *
          A (j + 1)).toEuclideanLin (x - v₁) := by
      have hv₃_sub : x - v₃ = (x - v₁) - (P j).toEuclideanLin v₂ := by
        simp only [v₃]
        abel
      rw [hv₃_sub, hv₂_full, ← toEuclideanLin_mul_apply]
      apply WithLp.ofLp_injective 2
      change (x - v₁).ofLp -
          (P j * ((1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1))) *ᵥ
            (x - v₁).ofLp =
        (1 - P j * (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1)) *ᵥ
          (x - v₁).ofLp
      rw [sub_mulVec, one_mulVec]
      simp only [Matrix.mul_assoc]
    have hv₄_err :
        x - (v₃ + (N (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₃)) =
          (1 - N (j + 1) * A (j + 1)).toEuclideanLin (x - v₃) :=
      WithLp.ofLp_injective 2 (affineSmoother_sub_eq hx_mul v₃.ofLp)
    rw [hv₄_err, hv₃_err, hv₁_err, exVCycleErrorMatrix_succ]
    simp only [toEuclideanLin_mul_apply]

/-- Multi-step error propagation for `exVCycleIterate`: if `A k` is invertible for all `k ≤ j`
and `(A j).toEuclideanLin x = b`, then after `n` steps
`x - exVCycleIterate ... n = (exVCycleErrorMatrix A P M N j ^ n).toEuclideanLin (x - x₀)`. -/
theorem exVCycleIterate_error_eq {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) {j : ℕ} (hunit : ∀ k ≤ j, IsUnit (A k))
    {b x : EuclideanSpace ℝ (I j)} (hx : (A j).toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (I j)) (n : ℕ) :
    x - exVCycleIterate A P M N j b x₀ n =
      (exVCycleErrorMatrix A P M N j ^ n).toEuclideanLin (x - x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [exVCycleIterate_succ, exVCycleStep_error_eq A P M N hunit hx, ih,
      ← toEuclideanLin_mul_apply, ← pow_succ']

/-- Single-step `A J`-energy error bound for the exact V-cycle method:
`‖x - x^{new}_{ex}‖_{A_J} ≤ ‖E_J‖_{A_J} * ‖x - x^{prev}‖_{A_J}`. -/
theorem energyNorm_sub_exVCycleStep_le {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    {J : ℕ} (hunit : ∀ k ≤ J, IsUnit (A k)) (hAJ : (A J).PosDef)
    {b x : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (x_prev : EuclideanSpace ℝ (I J)) :
    (A J).energyNorm (x - exVCycleStep A P M N J b x_prev) ≤
      twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) *
        (A J).energyNorm (x - x_prev) := by
  rw [exVCycleStep_error_eq A P M N hunit hx x_prev]
  exact hAJ.energyNorm_mulVec_le_twoMetricEnergyOpNorm hAJ
    (exVCycleErrorMatrix A P M N J) (x - x_prev)

/-- Multi-step `A J`-energy error bound for `exVCycleIterate`:
`‖x - x^{(n)}_{ex}‖_{A_J} ≤ ‖E_J‖_{A_J} ^ n * ‖x - x₀‖_{A_J}`. -/
theorem energyNorm_sub_exVCycleIterate_le {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    {J : ℕ} (hunit : ∀ k ≤ J, IsUnit (A k)) (hAJ : (A J).PosDef)
    {b x : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (I J)) (n : ℕ) :
    (A J).energyNorm (x - exVCycleIterate A P M N J b x₀ n) ≤
      twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ^ n *
        (A J).energyNorm (x - x₀) := by
  rw [exVCycleIterate_error_eq A P M N hunit hx x₀ n]
  exact (hAJ.energyNorm_mulVec_le_twoMetricEnergyOpNorm hAJ _ (x - x₀)).trans
    (mul_le_mul_of_nonneg_right (hAJ.twoMetricEnergyOpNorm_pow_le _ n) ((A J).energyNorm_nonneg _))

end ExactVCycleError

/-! ### 3. Coarse-Error Propagation Matrix `S` and Perturbation Bounds -/

section CoarseErrorProp

/-- Coarse-to-fine error propagation matrix `S_j : ℝ^{I_0} → ℝ^{I_j}`: `S_0 = 1` and
`S_{j+1} = (1 - N_{j+1} A_{j+1}) * P_j * S_j`. -/
def coarseErrorPropMatrix {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (N : ∀ k, Matrix (I k) (I k) ℝ) : ∀ j : ℕ, Matrix (I j) (I 0) ℝ
  | 0 => 1
  | j + 1 => (1 - N (j + 1) * A (j + 1)) * P j * coarseErrorPropMatrix A P N j

/-- Definitional expansion of `coarseErrorPropMatrix`. -/
theorem coarseErrorPropMatrix_def {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (N : ∀ k, Matrix (I k) (I k) ℝ) :
    coarseErrorPropMatrix A P N = fun j ↦ match j with
      | 0 => 1
      | k + 1 => (1 - N (k + 1) * A (k + 1)) * P k * coarseErrorPropMatrix A P N k := by
  funext j
  cases j <;> rfl

/-- At level `0`, `coarseErrorPropMatrix` is the identity matrix `1`. -/
@[simp, grind =]
theorem coarseErrorPropMatrix_zero {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (N : ∀ k, Matrix (I k) (I k) ℝ) :
    coarseErrorPropMatrix A P N 0 = 1 := rfl

/-- Recursive step equation for `coarseErrorPropMatrix` at level `j + 1`. -/
theorem coarseErrorPropMatrix_succ {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (N : ∀ k, Matrix (I k) (I k) ℝ) (j : ℕ) :
    coarseErrorPropMatrix A P N (j + 1) =
      (1 - N (j + 1) * A (j + 1)) * P j * coarseErrorPropMatrix A P N j := rfl

/-- Two-level specialization (`j = 1`) of `coarseErrorPropMatrix`: `(1 - N 1 * A 1) * P 0`. -/
theorem coarseErrorPropMatrix_one {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (N : ∀ k, Matrix (I k) (I k) ℝ) :
    coarseErrorPropMatrix A P N 1 = (1 - N 1 * A 1) * P 0 := by
  simp [coarseErrorPropMatrix_succ]

/-- Difference between two V-cycle steps sharing the same input `(f, v₀)` and smoothers `M, N`
but using different coarsest-level solvers `sc₁`, `sc₂` equals `S_j` applied to the coarsest-level
difference `sc₁ f₀ - sc₂ f₀`. -/
theorem vCycleStep_sub_vCycleStep {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc₁ sc₂ : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) :
    vCycleStep A P M N sc₁ j f v₀ - vCycleStep A P M N sc₂ j f v₀ =
      (coarseErrorPropMatrix A P N j).toEuclideanLin
        (sc₁ (vCycleCoarseRhs A P M j f v₀) - sc₂ (vCycleCoarseRhs A P M j f v₀)) := by
  induction j with
  | zero =>
    rw [vCycleStep_zero, vCycleStep_zero, vCycleCoarseRhs_zero, coarseErrorPropMatrix_zero,
      toEuclideanLin_one_apply]
  | succ j ih =>
    rw [vCycleStep_succ, vCycleStep_succ, vCycleCoarseRhs_succ]
    dsimp only
    set v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
    set f_coarse := (P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁)
    set v₂₁ := vCycleStep A P M N sc₁ j f_coarse 0
    set v₂₂ := vCycleStep A P M N sc₂ j f_coarse 0
    set v₃₁ := v₁ + (P j).toEuclideanLin v₂₁
    set v₃₂ := v₁ + (P j).toEuclideanLin v₂₂
    have hpost :
        (v₃₁ + (N (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₃₁)) -
          (v₃₂ + (N (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₃₂)) =
          (1 - N (j + 1) * A (j + 1)).toEuclideanLin (v₃₁ - v₃₂) :=
      WithLp.ofLp_injective 2 (affineSmoother_sub_affineSmoother (A (j + 1)) (N (j + 1))
        f.ofLp v₃₁.ofLp v₃₂.ofLp)
    have hv₃_sub : v₃₁ - v₃₂ = (P j).toEuclideanLin (v₂₁ - v₂₂) := by
      simp only [v₃₁, v₃₂, add_sub_add_left_eq_sub, map_sub]
    rw [hpost, hv₃_sub, ih f_coarse 0, coarseErrorPropMatrix_succ]
    simp only [toEuclideanLin_mul_apply]

/-- Difference between one exact V-cycle step and one inexact V-cycle step equals
`S_j (exactSolveCoarse (A 0) f₀ - sc f₀)` where `f₀ = vCycleCoarseRhs A P M j f v₀`. -/
theorem exVCycleStep_sub_vCycleStep {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I j)) :
    exVCycleStep A P M N j f v₀ - vCycleStep A P M N sc j f v₀ =
      (coarseErrorPropMatrix A P N j).toEuclideanLin
        (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M j f v₀) -
          sc (vCycleCoarseRhs A P M j f v₀)) :=
  vCycleStep_sub_vCycleStep A P M N (exactSolveCoarse (A 0)) sc j f v₀

/-- Variational Rayleigh-quotient maximum characterization of `‖S_J‖_{A_0, A_J}` on a nonempty
coarsest index space `[Nonempty (I 0)]`:
`twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J)` is the greatest value of
`‖S_J v‖_{A_J} / ‖v‖_{A_0}` over nonzero `v ∈ EuclideanSpace ℝ (I 0)`. -/
theorem isGreatest_energyNorm_coarseErrorPropMatrix_div {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] [Nonempty (I 0)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (N : ∀ k, Matrix (I k) (I k) ℝ) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace ℝ (I 0), v ≠ 0 ∧
      r = (A J).energyNorm ((coarseErrorPropMatrix A P N J).toEuclideanLin v) /
            (A 0).energyNorm v}
      (twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J)) :=
  (hH.posDef_level 0 (Nat.zero_le J)).isGreatest_energyNorm_div_energyNorm hH.posDef_finest
    (coarseErrorPropMatrix A P N J)

/-- Product bound on the `(A_0 → A_j)`-energy operator norm of `coarseErrorPropMatrix` under a
Galerkin hierarchy:
`‖S_j‖_{A_0 → A_j} ≤ ∏ k < j, ‖1 - N_{k+1} A_{k+1}‖_{A_{k+1}}`. -/
theorem energyOpNorm_coarseErrorPropMatrix_le_prod {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (N : ∀ k, Matrix (I k) (I k) ℝ)
    {j : ℕ} (hj : j ≤ J) :
    twoMetricEnergyOpNorm (A 0) (A j) (coarseErrorPropMatrix A P N j) ≤
      ∏ k ∈ Finset.range j,
        twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) := by
  induction j with
  | zero =>
    rw [coarseErrorPropMatrix_zero, Finset.range_zero, Finset.prod_empty]
    exact twoMetricEnergyOpNorm_one_self_le (hH.posDef_level 0 hj)
  | succ j ih =>
    have hjJ : j ≤ J := Nat.le_of_succ_le hj
    have hj_lt : j < J := hj
    have hAj : (A j).PosDef := hH.posDef_level j hjJ
    have hAj1 : (A (j + 1)).PosDef := hH.posDef_level (j + 1) hj
    have hmul1 :
        twoMetricEnergyOpNorm (A 0) (A (j + 1)) (coarseErrorPropMatrix A P N (j + 1)) ≤
          twoMetricEnergyOpNorm (A (j + 1)) (A (j + 1)) (1 - N (j + 1) * A (j + 1)) *
            twoMetricEnergyOpNorm (A 0) (A (j + 1)) (P j * coarseErrorPropMatrix A P N j) := by
      rw [coarseErrorPropMatrix_succ, Matrix.mul_assoc]
      exact hAj1.twoMetricEnergyOpNorm_mul_le (A 0) (A (j + 1)) _ _
    have hmul2 :
        twoMetricEnergyOpNorm (A 0) (A (j + 1)) (P j * coarseErrorPropMatrix A P N j) ≤
          twoMetricEnergyOpNorm (A j) (A (j + 1)) (P j) *
            twoMetricEnergyOpNorm (A 0) (A j) (coarseErrorPropMatrix A P N j) :=
      hAj.twoMetricEnergyOpNorm_mul_le (A 0) (A (j + 1)) _ _
    have hP_le : twoMetricEnergyOpNorm (A j) (A (j + 1)) (P j) ≤ 1 := by
      rw [hH.galerkin_eq j hj_lt, amgCoarseMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
      exact hAj1.twoMetricEnergyOpNorm_conjTranspose_mul_mul_le (hH.injective_prolongation j hj_lt)
    have hprod_step :
        twoMetricEnergyOpNorm (A 0) (A (j + 1)) (P j * coarseErrorPropMatrix A P N j) ≤
          ∏ k ∈ Finset.range j,
            twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) := by
      calc twoMetricEnergyOpNorm (A 0) (A (j + 1)) (P j * coarseErrorPropMatrix A P N j)
          ≤ twoMetricEnergyOpNorm (A j) (A (j + 1)) (P j) *
              twoMetricEnergyOpNorm (A 0) (A j) (coarseErrorPropMatrix A P N j) := hmul2
        _ ≤ 1 * twoMetricEnergyOpNorm (A 0) (A j) (coarseErrorPropMatrix A P N j) :=
              mul_le_mul_of_nonneg_right hP_le (twoMetricEnergyOpNorm_nonneg _ _ _)
        _ = twoMetricEnergyOpNorm (A 0) (A j) (coarseErrorPropMatrix A P N j) := one_mul _
        _ ≤ ∏ k ∈ Finset.range j,
              twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) := ih hjJ
    calc twoMetricEnergyOpNorm (A 0) (A (j + 1)) (coarseErrorPropMatrix A P N (j + 1))
        ≤ twoMetricEnergyOpNorm (A (j + 1)) (A (j + 1)) (1 - N (j + 1) * A (j + 1)) *
            twoMetricEnergyOpNorm (A 0) (A (j + 1)) (P j * coarseErrorPropMatrix A P N j) := hmul1
      _ ≤ twoMetricEnergyOpNorm (A (j + 1)) (A (j + 1)) (1 - N (j + 1) * A (j + 1)) *
            ∏ k ∈ Finset.range j,
              twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) :=
          mul_le_mul_of_nonneg_left hprod_step (twoMetricEnergyOpNorm_nonneg _ _ _)
      _ = ∏ k ∈ Finset.range (j + 1),
            twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) := by
          rw [Finset.prod_range_succ, mul_comm]

/-- If `1 ≤ J`, `IsGalerkinHierarchy J A P`, and every post-smoother `N (k + 1)` (`k < J`) is
contractive, then `twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) < 1`. -/
theorem energyOpNorm_coarseErrorPropMatrix_lt_one {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ} (hJ : 1 ≤ J)
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {N : ∀ k, Matrix (I k) (I k) ℝ}
    (hN : ∀ k < J, IsContractiveSmoother (A (k + 1)) (N (k + 1))) :
    twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  have hle := energyOpNorm_coarseErrorPropMatrix_le_prod hH N le_rfl
  rw [Finset.prod_range_succ] at hle
  have hprod_le :
      ∏ k ∈ Finset.range m,
        twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1)) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ twoMetricEnergyOpNorm_nonneg _ _ _) fun k hk ↦
      (hN k (lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self m))).2.le
  have hstep :
      (∏ k ∈ Finset.range m,
          twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1))) *
        twoMetricEnergyOpNorm (A (m + 1)) (A (m + 1)) (1 - N (m + 1) * A (m + 1)) < 1 := by
    calc (∏ k ∈ Finset.range m,
            twoMetricEnergyOpNorm (A (k + 1)) (A (k + 1)) (1 - N (k + 1) * A (k + 1))) *
            twoMetricEnergyOpNorm (A (m + 1)) (A (m + 1)) (1 - N (m + 1) * A (m + 1))
        ≤ 1 * twoMetricEnergyOpNorm (A (m + 1)) (A (m + 1)) (1 - N (m + 1) * A (m + 1)) :=
          mul_le_mul_of_nonneg_right hprod_le (twoMetricEnergyOpNorm_nonneg _ _ _)
      _ = twoMetricEnergyOpNorm (A (m + 1)) (A (m + 1)) (1 - N (m + 1) * A (m + 1)) := one_mul _
      _ < 1 := (hN m (Nat.lt_succ_self m)).2
  exact lt_of_le_of_lt hle hstep

/-- When `[Nonempty (I 0)]`, `IsGalerkinHierarchy J A P`, and post-smoothing is omitted on every
level (`∀ k < J, N (k + 1) = 0`), `coarseErrorPropMatrix` is an energy isometry of norm `1`. -/
theorem energyOpNorm_coarseErrorPropMatrix_eq_one_of_zero {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] [Nonempty (I 0)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {N : ∀ k, Matrix (I k) (I k) ℝ}
    (hN : ∀ k < J, N (k + 1) = 0) :
    twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) = 1 := by
  have hiso : ∀ j ≤ J, ∀ v : EuclideanSpace ℝ (I 0),
      (A j).energyNorm ((coarseErrorPropMatrix A P N j).toEuclideanLin v) = (A 0).energyNorm v := by
    intro j hj v
    induction j with
    | zero =>
      rw [coarseErrorPropMatrix_zero, toEuclideanLin_one_apply]
    | succ j ih =>
      have hj_lt : j < J := hj
      rw [coarseErrorPropMatrix_succ, hN j hj_lt, Matrix.zero_mul, sub_zero, Matrix.one_mul,
        toEuclideanLin_mul_apply]
      have hP_iso : (A (j + 1)).energyNorm
          ((P j).toEuclideanLin ((coarseErrorPropMatrix A P N j).toEuclideanLin v)) =
          (A j).energyNorm ((coarseErrorPropMatrix A P N j).toEuclideanLin v) := by
        rw [energyNorm_def, energyNorm_def, ← LinearMap.adjoint_inner_right,
          ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
          ← toEuclideanLin_mul_apply, conjTranspose_eq_transpose_of_trivial,
          ← amgCoarseMatrix_def, ← hH.galerkin_eq j hj_lt]
      rw [hP_iso, ih (Nat.le_of_succ_le hj)]
  exact PosDef.twoMetricEnergyOpNorm_eq_of_isometry (hH.posDef_level 0 (Nat.zero_le J))
    hH.posDef_finest (hiso J le_rfl)

/-- Under `IsGalerkinHierarchy J A P`, if every post-smoother `N (k + 1)` (`k < J`) is admissible,
then `twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) ≤ 1`. -/
theorem energyOpNorm_coarseErrorPropMatrix_le_one {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {N : ∀ k, Matrix (I k) (I k) ℝ}
    (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1))) :
    twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) ≤ 1 := by
  refine (energyOpNorm_coarseErrorPropMatrix_le_prod hH N le_rfl).trans ?_
  exact Finset.prod_le_one₀ (fun k _ ↦ twoMetricEnergyOpNorm_nonneg _ _ _) fun k hk ↦
    (hN k (Finset.mem_range.mp hk)).energyOpNorm_one_sub_mul_le_one
      (hH.posDef_level (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

/-- Exact error decomposition for one step of the inexact V-cycle method:
`x - x^{new}_{in} = E_j (x - x^{prev}) + (x^{new}_{ex} - x^{new}_{in})`. -/
theorem sub_inVCycleStep_eq {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {j : ℕ}
    (hunit : ∀ k ≤ j, IsUnit (A k)) {b x : EuclideanSpace ℝ (I j)}
    (hx : (A j).toEuclideanLin x = b) (x_prev : EuclideanSpace ℝ (I j)) :
    x - vCycleStep A P M N sc j b x_prev =
      (exVCycleErrorMatrix A P M N j).toEuclideanLin (x - x_prev) +
        (exVCycleStep A P M N j b x_prev - vCycleStep A P M N sc j b x_prev) := by
  rw [← exVCycleStep_error_eq A P M N hunit hx x_prev]
  abel

/-- Energy-norm perturbation error bound for one step of the inexact V-cycle method:
`‖x - x^{new}_{in}‖_{A_J} ≤ ‖E_J‖_{A_J} * ‖x - x^{prev}‖_{A_J} + ‖x^{new}_{ex} - x^{new}_{in}‖`. -/
theorem energyNorm_sub_inVCycleStep_le {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {J : ℕ}
    (hunit : ∀ k ≤ J, IsUnit (A k)) (hAJ : (A J).PosDef)
    {b x : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (x_prev : EuclideanSpace ℝ (I J)) :
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) *
          (A J).energyNorm (x - x_prev) +
        (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) := by
  rw [sub_inVCycleStep_eq A P M N sc hunit hx x_prev]
  exact (energyNorm_add_le hAJ _ _).trans
    (add_le_add
      (hAJ.energyNorm_mulVec_le_twoMetricEnergyOpNorm hAJ
        (exVCycleErrorMatrix A P M N J) (x - x_prev))
      le_rfl)

/-- Energy-norm bound on the single-step discrepancy `x^{new}_{ex} - x^{new}_{in}` in terms of
the coarsest-level error `v_0 - v_{0,in}`:
`‖x^{new}_{ex} - x^{new}_{in}‖_{A_J} ≤ ‖S_J‖_{A_0 → A_J} * ‖v_0 - v_{0,in}‖_{A_0}`. -/
theorem energyNorm_exVCycleStep_sub_inVCycleStep_le {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {J : ℕ}
    (hA0 : (A 0).PosDef) (hAJ : (A J).PosDef)
    (b x_prev : EuclideanSpace ℝ (I J)) :
    (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) ≤
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
        (A 0).energyNorm
          (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
            sc (vCycleCoarseRhs A P M J b x_prev)) := by
  rw [exVCycleStep_sub_vCycleStep]
  exact hA0.energyNorm_mulVec_le_twoMetricEnergyOpNorm hAJ (coarseErrorPropMatrix A P N J) _

/-- Combined single-step energy-norm error bound for the inexact V-cycle method in terms of
the finest-level error and the coarsest-level solver error:
`‖x - x^{new}_{in}‖_{A_J} ≤ ‖E_J‖_{A_J} * ‖x - x^{prev}‖_{A_J} + ‖S_J‖ ‖v_0 - v_{0,in}‖`. -/
theorem energyNorm_sub_inVCycleStep_le_coarse {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {J : ℕ}
    (hunit : ∀ k ≤ J, IsUnit (A k)) (hA0 : (A 0).PosDef) (hAJ : (A J).PosDef)
    {b x : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (x_prev : EuclideanSpace ℝ (I J)) :
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) *
          (A J).energyNorm (x - x_prev) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          (A 0).energyNorm
            (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
              sc (vCycleCoarseRhs A P M J b x_prev)) :=
  (energyNorm_sub_inVCycleStep_le A P M N sc hunit hAJ hx x_prev).trans
    (add_le_add le_rfl (energyNorm_exVCycleStep_sub_inVCycleStep_le A P M N sc hA0 hAJ b x_prev))

end CoarseErrorProp

/-! ### 4. Nontrivial Two-Level SPD Witness -/

section Witness

private abbrev witnessIdx : ℕ → Type
  | 0 => Fin 1
  | _ + 1 => Fin 2

private instance witnessIdxFintype : ∀ k, Fintype (witnessIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | _ + 1 => inferInstanceAs (Fintype (Fin 2))

private instance witnessIdxDecEq : ∀ k, DecidableEq (witnessIdx k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | _ + 1 => inferInstanceAs (DecidableEq (Fin 2))

private def witnessP : ∀ k, Matrix (witnessIdx (k + 1)) (witnessIdx k) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | _ + 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def witnessA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private noncomputable def witnessA : ∀ k, Matrix (witnessIdx k) (witnessIdx k) ℝ
  | 0 => Matrix.amgCoarseMatrix (witnessP 0)ᵀ witnessA1 (witnessP 0)
  | _ + 1 => witnessA1

private noncomputable def witnessS : ∀ k, Matrix (witnessIdx k) (witnessIdx k) ℝ
  | 0 => 1
  | _ + 1 => (1 / 3 : ℝ) • 1

private lemma witnessA1_posDef : witnessA1.PosDef := by
  have hHerm : witnessA1.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessA1]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [show star x ⬝ᵥ (witnessA1 *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, witnessA1, of_apply,
      ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
    ring]
  rcases hne with h0 | h1
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- Concrete non-diagonal two-level SPD witness (`I 0 = Fin 1`, `I 1 = Fin 2`,
`A₁ = [[2, -1], [-1, 2]]`, constant prolongation `P₀ = [1, 1]ᵀ`, damped Jacobi smoother
`S₁ = (1 / 3) • I`) inhabiting `IsGalerkinHierarchy`, `IsContractiveSmoother`, and verifying
both `twoMetricEnergyOpNorm (A 0) (A 1) (coarseErrorPropMatrix A P S 1) < 1` and
`twoMetricEnergyOpNorm (A 0) (A 1) (coarseErrorPropMatrix A P 0 1) = 1`. -/
theorem exists_galerkinHierarchy_contractive_fin_two :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, DecidableEq (I k))
      (_ : Nonempty (I 0))
      (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
      (S : ∀ k, Matrix (I k) (I k) ℝ),
      IsGalerkinHierarchy 1 A P ∧
      IsContractiveSmoother (A 1) (S 1) ∧
      twoMetricEnergyOpNorm (A 0) (A 1) (coarseErrorPropMatrix A P S 1) < 1 ∧
      twoMetricEnergyOpNorm (A 0) (A 1) (coarseErrorPropMatrix A P 0 1) = 1 := by
  have hP0_inj : Function.Injective (witnessP 0).mulVec := fun u v huv ↦ by
    have huv0 := congr_fun huv (0 : Fin 2)
    change (witnessP 0 *ᵥ u) (0 : Fin 2) = (witnessP 0 *ᵥ v) (0 : Fin 2) at huv0
    simp only [witnessP, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at huv0
    funext j
    fin_cases j
    exact huv0
  have hH : IsGalerkinHierarchy 1 witnessA witnessP :=
    { posDef_finest := witnessA1_posDef
      injective_prolongation := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        exact hP0_inj
      galerkin_eq := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        rfl }
  have hS1_unit : IsUnit (witnessS 1) := by
    refine isUnit_iff_exists_inv.mpr ⟨(3 : ℝ) • 1, ?_⟩
    change ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((3 : ℝ) • 1) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  have hS1_norm :
      twoMetricEnergyOpNorm (witnessA 1) (witnessA 1) (1 - witnessS 1 * witnessA 1) < 1 := by
    change twoMetricEnergyOpNorm witnessA1 witnessA1 (1 - ((1 / 3 : ℝ) • 1) * witnessA1) < 1
    have hle :
        twoMetricEnergyOpNorm witnessA1 witnessA1 (1 - ((1 / 3 : ℝ) • 1) * witnessA1) ≤ 2 / 3 := by
      refine (witnessA1_posDef.twoMetricEnergyOpNorm_le_iff witnessA1_posDef _ (by norm_num)).mpr
        fun v ↦ ?_
      rw [energyNorm_def, energyNorm_def]
      have hlhs : RCLike.re ⟪((1 - ((1 / 3 : ℝ) • 1) * witnessA1).toEuclideanLin v),
          witnessA1.toEuclideanLin ((1 - ((1 / 3 : ℝ) • 1) * witnessA1).toEuclideanLin v)⟫_ℝ =
          (2 / 9 : ℝ) * (v 0 + v 1) ^ 2 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
        change (witnessA1 *ᵥ ((1 - ((1 / 3 : ℝ) • 1) * witnessA1) *ᵥ v.ofLp)) ⬝ᵥ
            ((1 - ((1 / 3 : ℝ) • 1) * witnessA1) *ᵥ v.ofLp) =
            (2 / 9 : ℝ) * (v 0 + v 1) ^ 2
        simp only [dotProduct, mulVec, Fin.sum_univ_two, witnessA1, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
        ring
      have hrhs : RCLike.re ⟪v, witnessA1.toEuclideanLin v⟫_ℝ =
          (1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 2 : ℝ) * (v 0 - v 1) ^ 2 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
        change (witnessA1 *ᵥ v.ofLp) ⬝ᵥ v.ofLp =
            (1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 2 : ℝ) * (v 0 - v 1) ^ 2
        simp only [dotProduct, mulVec, Fin.sum_univ_two, witnessA1, Matrix.of_apply,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
        ring
      rw [hlhs, hrhs]
      have hsq_le : (2 / 9 : ℝ) * (v 0 + v 1) ^ 2 ≤
          (2 / 3 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 2 : ℝ) * (v 0 - v 1) ^ 2) := by
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]
      calc Real.sqrt ((2 / 9 : ℝ) * (v 0 + v 1) ^ 2)
          ≤ Real.sqrt ((2 / 3 : ℝ) ^ 2 *
              ((1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 2 : ℝ) * (v 0 - v 1) ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = (2 / 3 : ℝ) *
              Real.sqrt ((1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 2 : ℝ) * (v 0 - v 1) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    exact lt_of_le_of_lt hle (by norm_num)
  have hCS : IsContractiveSmoother (witnessA 1) (witnessS 1) := ⟨hS1_unit, hS1_norm⟩
  let hNe : Nonempty (witnessIdx 0) := inferInstanceAs (Nonempty (Fin 1))
  refine ⟨witnessIdx, witnessIdxFintype, witnessIdxDecEq, hNe,
    witnessA, witnessP, witnessS, hH, hCS, ?_, ?_⟩
  · exact energyOpNorm_coarseErrorPropMatrix_lt_one le_rfl hH fun k hk ↦ by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      exact hCS
  · exact energyOpNorm_coarseErrorPropMatrix_eq_one_of_zero hH fun _ _ ↦ rfl

end Witness

end Papers.arxiv_2306_06182
