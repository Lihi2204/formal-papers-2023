module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.Dual
public import Papers.arxiv_2311_12624.ReproducingKernels

/-!
# Optimal Recovery Minimax Game, Variational RKHS Norm, and Representer Theorem (Section 2)

Formalization of the optimal recovery and classical representer foundations from Section 2
(lines 126–155) of Boumediene Hamzi, Marcus Hutter, and Houman Owhadi,
*"Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning"*
(`arXiv:2311.12624v1`):

1. **Optimal recovery minimax game and quadratic operator representation**:
   - Interpolation slice `interpSlice`, nullspace `interpNullspace`, relative recovery error
     `relRecoveryError`, worst-case relative error `worstCaseRelError`, and minimax value
     `minimaxRelError`.
   - Gram matrix `gramQ` and explicit optimal recovery solution `optimalRecoveryQ` /
     `optimalRecoveryQOf` for a positive symmetric linear bijection
     `Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ` inducing the quadratic norm `‖u‖ ^ 2 = (Q.symm u) u`, with
     Pythagorean decomposition (`norm_sq_add_optimalRecoveryQ`), minimum-norm optimality
     (`optimalRecoveryQ_min_norm`), best representer approximation (`optimalRecoveryQ_best_approx`),
     and minimax saddle-point optimality (`optimalRecoveryQ_minimax_game`,
     `minimaxRelError_eq_one`, `optimalRecoveryQ_minimax_linear`).
2. **Dual variational norm formula and forward `(ℬ, Q, δ) → RKHS` bridge**:
   - Exact dual variational norm characterization
     `‖u‖ ^ 2 = sSup {r | ∃ φ : StrongDual ℝ ℬ, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)}`
     (`quadDual_norm_sq_eq_sSup`).
   - Forward construction `isClassicalRKHS_of_quadDual`: when `ℬ` is a real Banach space of
     functions on `X` whose point evaluations `δ x : StrongDual ℝ ℬ` satisfy `(δ x) u = u x`,
     `K x y = (δ x) (Q (δ y))` endows `ℬ` with a compatible inner product making `(ℬ, K)` a
     classical RKHS in which `optimalRecoveryQ` coincides with `rkhsInterpolant`.
3. **Classical representer theorem and Riesz duality bridge**:
   - Kernel Gram matrix `kernelGram`, RKHS interpolant `rkhsInterpolant`, evaluation formula
     (`rkhsInterpolant_apply`), nodal interpolation (`rkhsInterpolant_eq_at_node`), quadratic-form
     norm identity (`rkhsInterpolant_norm_sq`), subspace orthogonality
     (`inner_sub_rkhsInterpolant_eq_zero`), Pythagorean identity
     (`norm_sq_eq_sub_add_rkhsInterpolant`), lower bound (`sqrt_quadForm_le_norm`), and Riesz
     duality equivalence (`rkhsInterpolant_eq_optimalRecoveryQ`).
4. **Concrete non-degenerate intended-domain witness**:
   - `euclideanTwoOptimalRecoveryWitness` instantiating the minimax game, quadratic operator
     representation, and dual variational norm formula on `EuclideanTwoGaussianRKHS`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex`:
   - Minimax game and quadratic operator representation (Eq. (1), Eq. (3), lines 126–146):
     `interpSlice`, `interpNullspace`, `relRecoveryError`, `worstCaseRelError`, `minimaxRelError`,
     `gramQ`, `optimalRecoveryQ`, `optimalRecoveryQOf`, `optimalRecoveryQ_mem_interpSlice`,
     `norm_sq_add_optimalRecoveryQ`, `optimalRecoveryQ_min_norm`, `optimalRecoveryQ_best_approx`,
     `optimalRecoveryQ_minimax_game`, `optimalRecoveryQ_isMinOn_worstCaseRelError`,
     `worstCaseRelError_zero_eq_top`, `minimaxRelError_eq_one`, `optimalRecoveryQ_minimax_linear`.
   - Dual variational norm and forward RKHS bridge (lines 148–150): `quadDual_norm_sq_eq_sSup`,
     `isClassicalRKHS_of_quadDual`.
   - Classical representer theorem (Eq. (4), lines 151–155): `kernelGram`,
     `rkhsInterpolant`, `rkhsInterpolant_apply`, `rkhsInterpolant_eq_at_node`,
     `rkhsInterpolant_norm_sq`, `inner_sub_rkhsInterpolant_eq_zero`,
     `norm_sq_eq_sub_add_rkhsInterpolant`, `sqrt_quadForm_le_norm`,
     `rkhsInterpolant_eq_optimalRecoveryQ`.
   - Concrete witness: `euclideanTwoOptimalRecoveryWitness`.

## Formalization Notes

- **Extended-nonnegative (`ℝ≥0∞`) minimax game in Eq. (1)**: For homogeneous observations
  `y = 0` with a nontrivial observation nullspace `interpNullspace φ`, any nonzero candidate
  `v ∈ interpSlice φ 0` (or any `v ≠ 0`) has unbounded worst-case squared relative recovery error
  `relRecoveryError (t • w) v → +∞` as `t → 0+` (`worstCaseRelError_zero_eq_top`), whereas the
  optimal recovery `optimalRecoveryQ Q φ 0 = 0` achieves worst-case error `1`. Defining
  `worstCaseRelError` and `minimaxRelError` in `ℝ≥0∞` (via `ENNReal.ofReal`) maps unbounded
  worst-case loss faithfully to `⊤` (rather than `ℝ`-valued `Real.sSup` mapping unbounded sets to
  `0`), yielding `minimaxRelError φ y = 1` (`minimaxRelError_eq_one`) and
  `IsMinOn (worstCaseRelError φ y) (interpSlice φ y) (optimalRecoveryQ Q φ y)`
  (`optimalRecoveryQ_isMinOn_worstCaseRelError`) unconditionally for all `y : Fin N → ℝ`,
  including `y = 0`.
-/

public section

open InnerProductSpace Submodule
open scoped ENNReal Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2311_12624

/-! ### 1. Optimal Recovery Minimax Game and Quadratic Operator Representation -/

section OptimalRecovery

section RelError

variable {ℬ : Type*} [NormedAddCommGroup ℬ]

/-- Squared relative recovery error `‖u - v‖ ^ 2 / ‖u‖ ^ 2`. -/
@[expose, nolint defsWithUnderscore] noncomputable def relRecoveryError (u v : ℬ) : ℝ :=
  ‖u - v‖ ^ 2 / ‖u‖ ^ 2

/-- Unfolding equation for `relRecoveryError`. -/
theorem relRecoveryError_def (u v : ℬ) :
    relRecoveryError u v = ‖u - v‖ ^ 2 / ‖u‖ ^ 2 := rfl

end RelError

variable {ℬ : Type*} [NormedAddCommGroup ℬ] [NormedSpace ℝ ℬ] {N : ℕ}

/-- Affine slice of functions `v : ℬ` matching observations `φ i v = y i` for all `i : Fin N`. -/
@[expose, nolint defsWithUnderscore] def interpSlice
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) : Set ℬ :=
  {v : ℬ | ∀ i, φ i v = y i}

/-- Unfolding equation for `interpSlice`. -/
theorem interpSlice_def (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) :
    interpSlice φ y = {v : ℬ | ∀ i, φ i v = y i} := rfl

/-- Membership characterization for `interpSlice`. -/
@[simp, grind =]
theorem mem_interpSlice_iff {φ : Fin N → StrongDual ℝ ℬ} {y : Fin N → ℝ} {v : ℬ} :
    v ∈ interpSlice φ y ↔ ∀ i, φ i v = y i := Iff.rfl

/-- Nullspace of the observation functionals `φ : Fin N → StrongDual ℝ ℬ`. -/
@[expose, nolint defsWithUnderscore] def interpNullspace
    (φ : Fin N → StrongDual ℝ ℬ) : Submodule ℝ ℬ where
  carrier := {w : ℬ | ∀ i, φ i w = 0}
  zero_mem' i := map_zero (φ i)
  add_mem' ha hb i := by rw [map_add, ha i, hb i, add_zero]
  smul_mem' c _ ha i := by rw [map_smul, ha i, smul_zero]

/-- Membership characterization for `interpNullspace`. -/
@[simp, grind =]
theorem mem_interpNullspace_iff {φ : Fin N → StrongDual ℝ ℬ} {w : ℬ} :
    w ∈ interpNullspace φ ↔ ∀ i, φ i w = 0 := Iff.rfl

/-- Worst-case squared relative recovery error over nonzero `u ∈ interpSlice φ y`, valued in
`ℝ≥0∞` so unbounded error evaluates to `⊤`. -/
@[expose, nolint defsWithUnderscore] noncomputable def worstCaseRelError
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (v : ℬ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ u ∈ interpSlice φ y, u ≠ 0 ∧ r = ENNReal.ofReal (relRecoveryError u v)}

/-- Unfolding equation for `worstCaseRelError`. -/
theorem worstCaseRelError_def (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) (v : ℬ) :
    worstCaseRelError φ y v =
      sSup {r : ℝ≥0∞ |
        ∃ u ∈ interpSlice φ y, u ≠ 0 ∧ r = ENNReal.ofReal (relRecoveryError u v)} := rfl

/-- Minimax squared relative recovery error over candidates `v ∈ interpSlice φ y`, valued in
`ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore] noncomputable def minimaxRelError
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) :
    ℝ≥0∞ :=
  sInf {worstCaseRelError φ y v | v ∈ interpSlice φ y}

/-- Unfolding equation for `minimaxRelError`. -/
theorem minimaxRelError_def (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) :
    minimaxRelError φ y = sInf {worstCaseRelError φ y v | v ∈ interpSlice φ y} := rfl

/-- Gram matrix `Θ_{i, j} = φ_i (Q φ_j)` associated to `Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ)
    (φ : Fin N → StrongDual ℝ ℬ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ φ i (Q (φ j))

/-- Pointwise entry formula for `gramQ`. -/
@[simp, grind =]
theorem gramQ_apply (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ : Fin N → StrongDual ℝ ℬ)
    (i j : Fin N) :
    gramQ Q φ i j = φ i (Q (φ j)) := rfl

/-- Explicit optimal recovery solution `v* = ∑ i, ∑ j, y_i Θ⁻¹_{i, j} Q φ_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) : ℬ :=
  ∑ i : Fin N, ∑ j : Fin N, (y i * (gramQ Q φ)⁻¹ i j) • Q (φ j)

/-- Unfolding equation for `optimalRecoveryQ`. -/
theorem optimalRecoveryQ_def (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ : Fin N → StrongDual ℝ ℬ)
    (y : Fin N → ℝ) :
    optimalRecoveryQ Q φ y =
      ∑ i : Fin N, ∑ j : Fin N, (y i * (gramQ Q φ)⁻¹ i j) • Q (φ j) := rfl

/-- Optimal recovery map applied to the observations `i ↦ φ i u` of an element `u : ℬ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def optimalRecoveryQOf
    (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ)
    (φ : Fin N → StrongDual ℝ ℬ) (u : ℬ) : ℬ :=
  optimalRecoveryQ Q φ (fun i ↦ φ i u)

/-- Unfolding equation for `optimalRecoveryQOf`. -/
theorem optimalRecoveryQOf_def (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ : Fin N → StrongDual ℝ ℬ)
    (u : ℬ) :
    optimalRecoveryQOf Q φ u = optimalRecoveryQ Q φ (fun i ↦ φ i u) := rfl

/-- The explicit optimal recovery solution `optimalRecoveryQ Q φ y` interpolates `y` at `φ`. -/
theorem optimalRecoveryQ_mem_interpSlice (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det) :
    optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y ∈ interpSlice φ y := by
  intro k
  rw [optimalRecoveryQ_def, map_sum]
  have hrow : ∀ i : Fin N,
      φ k (∑ j : Fin N,
        (y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j) •
          (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ j)) =
        y i * ((gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ *
          gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ) i k := fun i ↦ by
    rw [map_sum, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, gramQ_apply]
    change y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j * φ k (Q (φ j)) =
      y i * ((gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j * φ j (Q (φ k)))
    rw [hsymm (φ k) (φ j), mul_assoc]
  have hsum : (∑ i : Fin N, φ k (∑ j : Fin N,
      (y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j) •
        (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ j))) =
      ∑ i : Fin N, y i * (1 : Matrix (Fin N) (Fin N) ℝ) i k :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hrow i, Matrix.nonsing_inv_mul _ hdet]
  rw [hsum]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma quadDual_symm (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁)) (u v : ℬ) :
    (Q.symm u) v = (Q.symm v) u := by
  have h := hsymm (Q.symm u) (Q.symm v)
  simpa only [LinearEquiv.apply_symm_apply] using h

private lemma quadDual_add_sq (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u) (u v : ℬ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (Q.symm v) u + ‖v‖ ^ 2 := by
  rw [hnorm (u + v), hnorm u, hnorm v]
  simp only [map_add, add_apply]
  rw [quadDual_symm Q hsymm u v]
  ring

private lemma quadDual_sub_sq (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u) (u v : ℬ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (Q.symm v) u + ‖v‖ ^ 2 := by
  rw [hnorm (u - v), hnorm u, hnorm v]
  simp only [map_sub, sub_apply]
  rw [quadDual_symm Q hsymm u v]
  ring

private lemma quadDual_optimalRecoveryQ (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ) (z : ℬ) :
    (Q.symm (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y)) z =
      ∑ i : Fin N, ∑ j : Fin N,
        y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j * φ j z := by
  rw [optimalRecoveryQ_def, map_sum]
  simp_rw [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hqj : Q.symm ((Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (φ j)) = φ j := Q.symm_apply_apply (φ j)
  rw [hqj]

private lemma quadDual_optimalRecoveryQ_eq_norm_sq (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    {u : ℬ} (hu : u ∈ interpSlice φ y) :
    (Q.symm (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y)) u =
      ‖optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖ ^ 2 := by
  set vStar := optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y
  have hvStar : vStar ∈ interpSlice φ y := optimalRecoveryQ_mem_interpSlice Q hsymm φ y hdet
  have h1 : (Q.symm vStar) u =
      ∑ i : Fin N, ∑ j : Fin N,
        y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j * y j := by
    rw [quadDual_optimalRecoveryQ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu j]
  have h2 : (Q.symm vStar) vStar =
      ∑ i : Fin N, ∑ j : Fin N,
        y i * (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ)⁻¹ i j * y j := by
    rw [quadDual_optimalRecoveryQ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hvStar j]
  rw [h1, ← h2, ← hnorm vStar]

/-- Pythagorean identity for quadratic-norm optimal recovery: for every `u ∈ interpSlice φ y`,
`‖u‖ ^ 2 = ‖u - optimalRecoveryQ Q φ y‖ ^ 2 + ‖optimalRecoveryQ Q φ y‖ ^ 2`. -/
theorem norm_sq_add_optimalRecoveryQ (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    {u : ℬ} (hu : u ∈ interpSlice φ y) :
    ‖u‖ ^ 2 =
      ‖u - optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖ ^ 2 +
        ‖optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖ ^ 2 := by
  set vStar := optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y
  have hsub := quadDual_sub_sq Q hsymm hnorm u vStar
  rw [quadDual_optimalRecoveryQ_eq_norm_sq Q hsymm hnorm φ y hdet hu] at hsub
  linarith

/-- Minimum-norm interpolation property: `optimalRecoveryQ Q φ y` has the smallest norm among all
elements of `interpSlice φ y`. -/
theorem optimalRecoveryQ_min_norm (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    {v : ℬ} (hv : v ∈ interpSlice φ y) :
    ‖optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖ ≤ ‖v‖ := by
  have hpyth := norm_sq_add_optimalRecoveryQ Q hsymm hnorm φ y hdet hv
  have hsq : ‖optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖v - optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise best approximation property: `optimalRecoveryQOf Q φ u` is the closest element to
`u` in the representer span `Submodule.span ℝ (Set.range fun j : Fin N ↦ Q (φ j))`. -/
theorem optimalRecoveryQ_best_approx (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (u w : ℬ) (hw : w ∈ Submodule.span ℝ (Set.range fun j : Fin N ↦ Q (φ j))) :
    ‖u - optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ u‖ ≤ ‖u - w‖ := by
  set vStar := optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ u
  have hvStar_mem : vStar ∈ Submodule.span ℝ (Set.range fun j : Fin N ↦ Q (φ j)) := by
    dsimp only [vStar]
    rw [optimalRecoveryQOf_def, optimalRecoveryQ_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hvStar_interp : vStar ∈ interpSlice φ (fun i ↦ φ i u) :=
    optimalRecoveryQ_mem_interpSlice Q hsymm φ (fun i ↦ φ i u) hdet
  have horth : ∀ z ∈ Submodule.span ℝ (Set.range fun j : Fin N ↦ Q (φ j)),
      (Q.symm z) (u - vStar) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [LinearEquiv.symm_apply_apply, map_sub, hvStar_interp j, sub_self]
    | zero => simp
    | add x y _ _ hx hy =>
        rw [map_add, add_apply, hx, hy, add_zero]
    | smul c x _ hx =>
        rw [map_smul, smul_apply, smul_eq_mul, hx, mul_zero]
  have hdecomp : u - w = (u - vStar) + (vStar - w) := by abel
  have hsq_eq : ‖u - w‖ ^ 2 = ‖u - vStar‖ ^ 2 + ‖vStar - w‖ ^ 2 := by
    rw [hdecomp, quadDual_add_sq Q hsymm hnorm (u - vStar) (vStar - w),
      horth (vStar - w) (Submodule.sub_mem _ hvStar_mem hw), mul_zero, add_zero]
  have hsq : ‖u - vStar‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by linarith [sq_nonneg ‖vStar - w‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_relRecoveryError_gt_of_nullspace
    (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    {w : ℬ} (hw_mem : w ∈ interpNullspace φ) (hw_ne : w ≠ 0)
    (v₀ : ℬ) {M : ℝ} (hM : M < 1) :
    ∃ t : ℝ, 0 < t ∧
      optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y + t • w ∈ interpSlice φ y ∧
      optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y + t • w ≠ 0 ∧
      M < relRecoveryError (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y + t • w) v₀ := by
  set vStar := optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y
  have hvStar : vStar ∈ interpSlice φ y := optimalRecoveryQ_mem_interpSlice Q hsymm φ y hdet
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set r : ℝ := max 0 M
  have hr_nonneg : 0 ≤ r := le_max_left 0 M
  have hr_lt : r < 1 := max_lt zero_lt_one hM
  have hMr : M ≤ r := le_max_right 0 M
  set s : ℝ := Real.sqrt r
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg r
  have hs_lt : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr_nonneg hr_lt
  have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  obtain ⟨n : ℕ, hn⟩ :=
    exists_nat_gt ((‖vStar‖ + ‖vStar - v₀‖) / ((1 - s) * ‖w‖) + 1)
  have hn_pos : (0 : ℝ) < n := by
    have hnn : 0 ≤ (‖vStar‖ + ‖vStar - v₀‖) / ((1 - s) * ‖w‖) := by positivity
    linarith
  refine ⟨(n : ℝ), hn_pos, ?_, ?_, ?_⟩
  · intro i
    rw [map_add, map_smul, smul_eq_mul, hvStar i, hw_mem i, mul_zero, add_zero]
  · intro h0
    have h1 : (n : ℝ) • w = -vStar := eq_neg_of_add_eq_zero_right h0
    have h2 : (n : ℝ) * ‖w‖ = ‖vStar‖ := by
      have hn1 := congrArg norm h1
      rwa [norm_smul, Real.norm_of_nonneg hn_pos.le, norm_neg] at hn1
    have h3 : (‖vStar‖ + ‖vStar - v₀‖) / ((1 - s) * ‖w‖) < (n : ℝ) := by linarith
    have h4 : ‖vStar‖ + ‖vStar - v₀‖ < (n : ℝ) * ((1 - s) * ‖w‖) :=
      (div_lt_iff₀ (by positivity)).mp h3
    have h5 : (n : ℝ) * ((1 - s) * ‖w‖) ≤ (n : ℝ) * ‖w‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw_norm_pos.le (by linarith)) hn_pos.le
    linarith [norm_nonneg (vStar - v₀)]
  · set u : ℬ := vStar + (n : ℝ) • w
    have hu_slice : u ∈ interpSlice φ y := fun i ↦ by
      rw [map_add, map_smul, smul_eq_mul, hvStar i, hw_mem i, mul_zero, add_zero]
    have hpyth : ‖u‖ ^ 2 = (n : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖vStar‖ ^ 2 := by
      have hp := norm_sq_add_optimalRecoveryQ Q hsymm hnorm φ y hdet hu_slice
      have husub : u - vStar = (n : ℝ) • w := by simp [u]
      rw [husub, norm_smul, Real.norm_of_nonneg hn_pos.le, mul_pow] at hp
      exact hp
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
      rw [hu0, norm_zero, sq, mul_zero] at hpyth
      have hterm : 0 < (n : ℝ) ^ 2 * ‖w‖ ^ 2 :=
        mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos hw_norm_pos)
      linarith [sq_nonneg ‖vStar‖]
    have hu_le : ‖u‖ ≤ (n : ℝ) * ‖w‖ + ‖vStar‖ := by
      calc ‖u‖ ≤ ‖vStar‖ + ‖(n : ℝ) • w‖ := norm_add_le vStar ((n : ℝ) • w)
        _ = (n : ℝ) * ‖w‖ + ‖vStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn_pos.le, add_comm]
    have husub_ge : (n : ℝ) * ‖w‖ - ‖vStar - v₀‖ ≤ ‖u - v₀‖ := by
      have htri : ‖(n : ℝ) • w‖ ≤ ‖u - v₀‖ + ‖vStar - v₀‖ := by
        calc ‖(n : ℝ) • w‖ = ‖(u - v₀) - (vStar - v₀)‖ := by
              congr 1; simp only [u]; abel
          _ ≤ ‖u - v₀‖ + ‖vStar - v₀‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg hn_pos.le] at htri
      linarith
    have hnum_ge : s * ‖u‖ < ‖u - v₀‖ := by
      have hbound1 : ‖vStar‖ + ‖vStar - v₀‖ < (n : ℝ) * ((1 - s) * ‖w‖) :=
        (div_lt_iff₀ (by positivity)).mp (by linarith)
      have hbound2 : s * ((n : ℝ) * ‖w‖ + ‖vStar‖) < (n : ℝ) * ‖w‖ - ‖vStar - v₀‖ := by
        have hsv : s * ‖vStar‖ ≤ ‖vStar‖ := mul_le_of_le_one_left (norm_nonneg _) hs_lt.le
        nlinarith
      have hbound3 : s * ‖u‖ ≤ s * ((n : ℝ) * ‖w‖ + ‖vStar‖) :=
        mul_le_mul_of_nonneg_left hu_le hs_nonneg
      linarith
    have hsq_lt : r * ‖u‖ ^ 2 < ‖u - v₀‖ ^ 2 := by
      have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_nonneg
      have hsq : (s * ‖u‖) ^ 2 < ‖u - v₀‖ ^ 2 :=
        sq_lt_sq' (by linarith [mul_nonneg hs_nonneg (norm_nonneg u)]) hnum_ge
      rwa [mul_pow, hs_sq] at hsq
    rw [relRecoveryError_def]
    exact hMr.trans_lt ((lt_div_iff₀ (sq_pos_of_pos hu_norm_pos)).mpr hsq_lt)

private lemma one_le_sSup_ofReal_of_forall_lt {P : ℝ → Prop}
    (h : ∀ M : ℝ, M < 1 → ∃ r : ℝ, P r ∧ M < r) :
    1 ≤ sSup {q : ℝ≥0∞ | ∃ r : ℝ, P r ∧ q = ENNReal.ofReal r} := by
  by_contra hlt
  push Not at hlt
  set S : Set ℝ≥0∞ := {q : ℝ≥0∞ | ∃ r : ℝ, P r ∧ q = ENNReal.ofReal r}
  have hS_ne_top : sSup S ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  have ha_lt : (sSup S).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hS_ne_top ENNReal.one_ne_top).mpr hlt
  obtain ⟨r, hr_P, hr_gt⟩ := h (sSup S).toReal ha_lt
  have hr_pos : 0 < r := (ENNReal.toReal_nonneg).trans_lt hr_gt
  have hofReal_lt : sSup S < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hS_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr_gt
  have hle : ENNReal.ofReal r ≤ sSup S := le_sSup ⟨r, hr_P, rfl⟩
  exact (not_le_of_gt hofReal_lt) hle

/-- Solution of both the fixed-data optimal recovery minimax game and the recovery-map minimax
game: when `interpNullspace φ` is nontrivial, `optimalRecoveryQ Q φ y` achieves relative error
`≤ 1` on `interpSlice φ y` with exact worst-case relative error `1`, minimizes `worstCaseRelError`
on `interpSlice φ y` for every `y : Fin N → ℝ` (including `y = 0`), `optimalRecoveryQOf Q φ`
achieves global worst-case relative error `1`, and no recovery map `Ψ : (Fin N → ℝ) → ℬ` (linear
or nonlinear) achieves worst-case relative error `< 1`. -/
theorem optimalRecoveryQ_minimax_game (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0) :
    (∀ (y : Fin N → ℝ) (u : ℬ), u ∈ interpSlice φ y → u ≠ 0 →
      relRecoveryError u (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) ≤ 1) ∧
    (∀ y : Fin N → ℝ,
      worstCaseRelError φ y (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) = 1) ∧
    (∀ (y : Fin N → ℝ) (v : ℬ), v ∈ interpSlice φ y →
      1 ≤ worstCaseRelError φ y v) ∧
    (∀ y : Fin N → ℝ,
      IsMinOn (worstCaseRelError φ y) (interpSlice φ y)
        (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y)) ∧
    (sSup {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
      r = ENNReal.ofReal
        (relRecoveryError u (optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ u))} = 1) ∧
    (∀ Ψ : (Fin N → ℝ) → ℬ,
      1 ≤ sSup {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
        r = ENNReal.ofReal (relRecoveryError u (Ψ (fun i ↦ φ i u)))}) := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hw
  have ha1 : ∀ (y : Fin N → ℝ) (u : ℬ), u ∈ interpSlice φ y → u ≠ 0 →
      relRecoveryError u (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) ≤ 1 := by
    intro y u hu hu_ne
    rw [relRecoveryError_def]
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    rw [div_le_one hu_pos]
    have hpyth := norm_sq_add_optimalRecoveryQ Q hsymm hnorm φ y hdet hu
    linarith [sq_nonneg ‖optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y‖]
  have ha3 : ∀ (y : Fin N → ℝ) (v : ℬ), v ∈ interpSlice φ y →
      1 ≤ worstCaseRelError φ y v := by
    intro y v _
    rw [worstCaseRelError_def]
    have hsub : {q : ℝ≥0∞ | ∃ r : ℝ,
        (∃ u ∈ interpSlice φ y, u ≠ 0 ∧ r = relRecoveryError u v) ∧
        q = ENNReal.ofReal r} ⊆
        {r : ℝ≥0∞ | ∃ u ∈ interpSlice φ y, u ≠ 0 ∧ r = ENNReal.ofReal (relRecoveryError u v)} := by
      rintro q ⟨r, ⟨u, hu, hu_ne, rfl⟩, rfl⟩
      exact ⟨u, hu, hu_ne, rfl⟩
    refine le_trans (one_le_sSup_ofReal_of_forall_lt fun M hM ↦ ?_) (sSup_le_sSup hsub)
    obtain ⟨t, _, hut_mem, hut_ne, hut_gt⟩ :=
      exists_relRecoveryError_gt_of_nullspace Q hsymm hnorm φ y hdet hw_mem hw_ne v hM
    exact ⟨_, ⟨_, hut_mem, hut_ne, rfl⟩, hut_gt⟩
  have ha2 : ∀ y : Fin N → ℝ,
      worstCaseRelError φ y (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) = 1 := by
    intro y
    set vStar := optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y
    have hvStar_mem : vStar ∈ interpSlice φ y := optimalRecoveryQ_mem_interpSlice Q hsymm φ y hdet
    have hle : worstCaseRelError φ y vStar ≤ 1 := by
      rw [worstCaseRelError_def]
      refine sSup_le ?_
      rintro q ⟨u, hu, hu_ne, rfl⟩
      exact ENNReal.ofReal_le_one.mpr (ha1 y u hu hu_ne)
    exact le_antisymm hle (ha3 y vStar hvStar_mem)
  have ha4 : ∀ y : Fin N → ℝ,
      IsMinOn (worstCaseRelError φ y) (interpSlice φ y)
        (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) := by
    intro y v hv
    rw [ha2 y]
    exact ha3 y v hv
  have hb1 : sSup {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
      r = ENNReal.ofReal
        (relRecoveryError u (optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ u))} = 1 := by
    set T : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
      r = ENNReal.ofReal
        (relRecoveryError u (optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ u))}
    have h0_eq : optimalRecoveryQOf (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ w = 0 := by
      rw [optimalRecoveryQOf_def, optimalRecoveryQ_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hw_mem i, zero_mul, zero_smul]
    have h1_mem : (1 : ℝ≥0∞) ∈ T := by
      refine ⟨w, hw_ne, ?_⟩
      rw [h0_eq, relRecoveryError_def, sub_zero,
        div_self (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)).ne', ENNReal.ofReal_one]
    have hT_ub : ∀ r ∈ T, r ≤ 1 := by
      rintro r ⟨u, hu_ne, rfl⟩
      exact ENNReal.ofReal_le_one.mpr (ha1 (fun i ↦ φ i u) u (fun _ ↦ rfl) hu_ne)
    exact le_antisymm (sSup_le hT_ub) (le_sSup h1_mem)
  have hb2 : ∀ Ψ : (Fin N → ℝ) → ℬ,
      1 ≤ sSup {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
        r = ENNReal.ofReal (relRecoveryError u (Ψ (fun i ↦ φ i u)))} := by
    intro Ψ
    have hsub : {q : ℝ≥0∞ | ∃ r : ℝ,
        (∃ u : ℬ, u ≠ 0 ∧ r = relRecoveryError u (Ψ (fun i ↦ φ i u))) ∧
        q = ENNReal.ofReal r} ⊆
        {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
          r = ENNReal.ofReal (relRecoveryError u (Ψ (fun i ↦ φ i u)))} := by
      rintro q ⟨r, ⟨u, hu_ne, rfl⟩, rfl⟩
      exact ⟨u, hu_ne, rfl⟩
    refine le_trans (one_le_sSup_ofReal_of_forall_lt fun M hM ↦ ?_) (sSup_le_sSup hsub)
    obtain ⟨t, _, hut_mem, hut_ne, hut_gt⟩ :=
      exists_relRecoveryError_gt_of_nullspace Q hsymm hnorm φ 0 hdet hw_mem hw_ne (Ψ 0) hM
    have h0_eq : optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ 0 = 0 := by
      rw [optimalRecoveryQ_def]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h0_eq, zero_add] at hut_mem hut_ne hut_gt
    have hphi : (fun i ↦ φ i (t • w)) = 0 := funext fun i ↦ hut_mem i
    refine ⟨_, ⟨t • w, hut_ne, rfl⟩, ?_⟩
    simpa only [hphi] using hut_gt
  exact ⟨ha1, ha2, ha3, ha4, hb1, hb2⟩

/-- For homogeneous observations `y = 0` and nontrivial `interpNullspace φ`, every nonzero
candidate `v ≠ 0` (in particular every nonzero `v ∈ interpSlice φ 0`) has worst-case relative
recovery error `⊤`. -/
theorem worstCaseRelError_zero_eq_top (φ : Fin N → StrongDual ℝ ℬ)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0) {v : ℬ} (hv : v ≠ 0) :
    worstCaseRelError φ 0 v = ⊤ := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hw
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [worstCaseRelError_def, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_contra! hlt
  have ha_ne_top : a ≠ ⊤ := ha.ne
  obtain ⟨n : ℕ, hn⟩ :=
    exists_nat_gt (2 * ‖w‖ * (Real.sqrt (max a.toReal 1)) / ‖v‖ + 1)
  have hn_pos : (0 : ℝ) < n := by
    have hnn : 0 ≤ 2 * ‖w‖ * (Real.sqrt (max a.toReal 1)) / ‖v‖ := by positivity
    linarith
  let t : ℝ := (n : ℝ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hn_pos
  have hu_mem : t • w ∈ interpSlice φ 0 := fun i ↦ by
    rw [map_smul, smul_eq_mul, hw_mem i, mul_zero]; rfl
  have hu_ne : t • w ≠ 0 := smul_ne_zero ht_pos.ne' hw_ne
  have htw_lt : t * ‖w‖ < ‖v‖ / 2 := by
    have hgt1 : 2 * ‖w‖ * Real.sqrt (max a.toReal 1) / ‖v‖ < (n : ℝ) := by linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (max a.toReal 1) :=
      Real.one_le_sqrt.mpr (le_max_right _ _)
    have hgt2 : 2 * ‖w‖ / ‖v‖ < (n : ℝ) := by
      have hle : 2 * ‖w‖ / ‖v‖ ≤ 2 * ‖w‖ * Real.sqrt (max a.toReal 1) / ‖v‖ :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsqrt_ge) hv_pos.le
      exact hle.trans_lt hgt1
    have hmul : 2 * ‖w‖ < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).mp hgt2
    have hdiv : ‖w‖ / (n : ℝ) < ‖v‖ / 2 := by
      rw [div_lt_div_iff₀ hn_pos zero_lt_two]
      linarith
    simpa only [t, inv_mul_eq_div] using hdiv
  have hnum_gt : ‖v‖ / 2 < ‖t • w - v‖ := by
    have htri : ‖v‖ ≤ ‖t • w - v‖ + ‖t • w‖ := by
      calc ‖v‖ = ‖(t • w) - (t • w - v)‖ := by congr 1; abel
        _ ≤ ‖t • w‖ + ‖t • w - v‖ := norm_sub_le _ _
        _ = ‖t • w - v‖ + ‖t • w‖ := add_comm _ _
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    linarith
  have hden_pos : 0 < t * ‖w‖ := mul_pos ht_pos hw_pos
  have hden_lt : t * ‖w‖ < ‖v‖ / (2 * Real.sqrt (max a.toReal 1)) := by
    have hsqrt_pos : 0 < Real.sqrt (max a.toReal 1) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hgt1 : 2 * ‖w‖ * Real.sqrt (max a.toReal 1) / ‖v‖ < (n : ℝ) := by linarith
    have hmul : 2 * ‖w‖ * Real.sqrt (max a.toReal 1) < (n : ℝ) * ‖v‖ :=
      (div_lt_iff₀ hv_pos).mp hgt1
    have hdiv : ‖w‖ / (n : ℝ) < ‖v‖ / (2 * Real.sqrt (max a.toReal 1)) := by
      rw [div_lt_div_iff₀ hn_pos (by positivity)]
      linarith
    simpa only [t, inv_mul_eq_div] using hdiv
  have hratio_gt : Real.sqrt (max a.toReal 1) < (‖v‖ / 2) / (t * ‖w‖) := by
    rw [lt_div_iff₀ hden_pos]
    have h1 : (t * ‖w‖) * (2 * Real.sqrt (max a.toReal 1)) < ‖v‖ :=
      (lt_div_iff₀ (by positivity)).mp hden_lt
    linarith
  have hratio_sq_gt : max a.toReal 1 < relRecoveryError (t • w) v := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (max a.toReal 1) := Real.sqrt_nonneg _
    have hnorm_tw : ‖t • w‖ = t * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hquot_gt : Real.sqrt (max a.toReal 1) < ‖t • w - v‖ / ‖t • w‖ := by
      calc Real.sqrt (max a.toReal 1) < (‖v‖ / 2) / (t * ‖w‖) := hratio_gt
        _ < ‖t • w - v‖ / (t * ‖w‖) := div_lt_div_of_pos_right hnum_gt hden_pos
        _ = ‖t • w - v‖ / ‖t • w‖ := by rw [hnorm_tw]
    have hsq : (Real.sqrt (max a.toReal 1)) ^ 2 < (‖t • w - v‖ / ‖t • w‖) ^ 2 :=
      sq_lt_sq' (by linarith) hquot_gt
    rw [Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _)), div_pow] at hsq
    simpa only [relRecoveryError_def] using hsq
  have ha_lt_rel : a.toReal < relRecoveryError (t • w) v :=
    (le_max_left _ _).trans_lt hratio_sq_gt
  have hrel_pos : 0 < relRecoveryError (t • w) v :=
    (ENNReal.toReal_nonneg).trans_lt ha_lt_rel
  have ha_lt_ofReal : a < ENNReal.ofReal (relRecoveryError (t • w) v) := by
    rw [← ENNReal.ofReal_toReal ha_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hrel_pos).mpr ha_lt_rel
  have hle_sSup : ENNReal.ofReal (relRecoveryError (t • w) v) ≤
      sSup {r : ℝ≥0∞ | ∃ u ∈ interpSlice φ 0, u ≠ 0 ∧ r = ENNReal.ofReal (relRecoveryError u v)} :=
    le_sSup ⟨t • w, hu_mem, hu_ne, rfl⟩
  exact (not_le_of_gt (ha_lt_ofReal.trans_le hle_sSup)) hlt.le

/-- `optimalRecoveryQ Q φ y` minimizes `worstCaseRelError φ y` on `interpSlice φ y` for every
`y : Fin N → ℝ` (including `y = 0`). -/
theorem optimalRecoveryQ_isMinOn_worstCaseRelError (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0) :
    IsMinOn (worstCaseRelError φ y) (interpSlice φ y)
      (optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y) :=
  (optimalRecoveryQ_minimax_game Q hsymm hnorm φ hdet hw).2.2.2.1 y

/-- For every observation vector `y : Fin N → ℝ` (including `y = 0`), the minimax relative
recovery error equals `1`. -/
theorem minimaxRelError_eq_one (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) (y : Fin N → ℝ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0) :
    minimaxRelError φ y = 1 := by
  set vStar := optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ y
  have hvStar_mem : vStar ∈ interpSlice φ y := optimalRecoveryQ_mem_interpSlice Q hsymm φ y hdet
  obtain ⟨_, ha2, ha3, _, _, _⟩ := optimalRecoveryQ_minimax_game Q hsymm hnorm φ hdet hw
  rw [minimaxRelError_def]
  refine le_antisymm (sInf_le ⟨vStar, hvStar_mem, ha2 y⟩) (le_sInf ?_)
  rintro r ⟨v, hv, rfl⟩
  exact ha3 y v hv

/-- Backward-compatible corollary of `minimaxRelError_eq_one` for nonzero observations `y ≠ 0`. -/
theorem minimaxRelError_eq_one_of_ne_zero (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ) {y : Fin N → ℝ} (_hy : y ≠ 0)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0) :
    minimaxRelError φ y = 1 :=
  minimaxRelError_eq_one Q hsymm hnorm φ y hdet hw

/-- For every continuous or linear recovery map `Ψ : (Fin N → ℝ) →ₗ[ℝ] ℬ`, the global worst-case
relative recovery error is at least `1`. -/
theorem optimalRecoveryQ_minimax_linear (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (φ : Fin N → StrongDual ℝ ℬ)
    (hdet : IsUnit (gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) φ).det)
    (hw : ∃ w ∈ interpNullspace φ, w ≠ 0)
    (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℬ) :
    1 ≤ sSup {r : ℝ≥0∞ | ∃ u : ℬ, u ≠ 0 ∧
      r = ENNReal.ofReal (relRecoveryError u (Ψ (fun i ↦ φ i u)))} :=
  (optimalRecoveryQ_minimax_game Q hsymm hnorm φ hdet hw).2.2.2.2.2 Ψ

/-- **Dual Variational Norm Formula**: for a quadratic norm `‖u‖ ^ 2 = (Q.symm u) u` induced by a
positive symmetric linear bijection `Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ`, every `u : ℬ` satisfies
`‖u‖ ^ 2 = sSup {r : ℝ | ∃ φ : StrongDual ℝ ℬ, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)}`. -/
theorem quadDual_norm_sq_eq_sSup (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u) (u : ℬ) :
    ‖u‖ ^ 2 =
      sSup {r : ℝ | ∃ φ : StrongDual ℝ ℬ, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)} := by
  let S : Set ℝ := {r : ℝ | ∃ φ : StrongDual ℝ ℬ, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)}
  have hS_ub : ∀ r ∈ S, r ≤ ‖u‖ ^ 2 := by
    rintro r ⟨φ, hφ_pos, rfl⟩
    let t : ℝ := φ u / φ (Q φ)
    have hexpand : 0 ≤ ‖u - t • Q φ‖ ^ 2 := sq_nonneg _
    rw [quadDual_sub_sq Q hsymm hnorm u (t • Q φ)] at hexpand
    have hq_norm : ‖t • Q φ‖ ^ 2 = t ^ 2 * φ (Q φ) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm (Q φ), Q.symm_apply_apply]
    have hq_cross : (Q.symm (t • Q φ)) u = t * φ u := by
      rw [map_smul, Q.symm_apply_apply, smul_apply, smul_eq_mul]
    rw [hq_norm, hq_cross] at hexpand
    have ht_mul : t * φ (Q φ) = φ u := div_mul_cancel₀ _ hφ_pos.ne'
    have hcs : (φ u) ^ 2 ≤ ‖u‖ ^ 2 * φ (Q φ) := by
      have hsq : t ^ 2 * φ (Q φ) = t * φ u := by
        calc t ^ 2 * φ (Q φ) = t * (t * φ (Q φ)) := by ring
          _ = t * φ u := by rw [ht_mul]
      have hle : t * φ u ≤ ‖u‖ ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hφ_pos.le
      calc (φ u) ^ 2 = (t * φ (Q φ)) * φ u := by rw [ht_mul, sq]
        _ = (t * φ u) * φ (Q φ) := by ring
        _ ≤ ‖u‖ ^ 2 * φ (Q φ) := hmul
    exact (div_le_iff₀ hφ_pos).mpr hcs
  change ‖u‖ ^ 2 = sSup S
  by_cases hu : u = 0
  · subst hu
    have hS_sub : ∀ r ∈ S, r = 0 := by
      rintro r ⟨φ, _, rfl⟩
      simp
    rw [norm_zero, zero_pow two_ne_zero]
    rcases S.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · rw [hemp, Real.sSup_empty]
    · have hr0_eq : r₀ = 0 := hS_sub r₀ hr₀
      exact le_antisymm (le_csSup ⟨0, fun r hr ↦ (hS_sub r hr).le⟩ (hr0_eq ▸ hr₀))
        (csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ (hS_sub r hr).le)
  · let φ₀ : StrongDual ℝ ℬ := Q.symm u
    have hφ₀_quad : φ₀ (Q φ₀) = ‖u‖ ^ 2 := by
      dsimp only [φ₀]
      rw [Q.apply_symm_apply, hnorm u]
    have hφ₀_pos : 0 < φ₀ (Q φ₀) := by
      rw [hφ₀_quad]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hφ₀_eval : φ₀ u = ‖u‖ ^ 2 := (hnorm u).symm
    have hmem : ‖u‖ ^ 2 ∈ S := by
      refine ⟨φ₀, hφ₀_pos, ?_⟩
      rw [hφ₀_eval, hφ₀_quad]
      field_simp [(hφ₀_quad ▸ hφ₀_pos).ne']
    exact le_antisymm (le_csSup ⟨‖u‖ ^ 2, hS_ub⟩ hmem) (csSup_le ⟨‖u‖ ^ 2, hmem⟩ hS_ub)

end OptimalRecovery

/-! ### 2. Classical Representer Theorem -/

section ClassicalRepresenter

/-- Kernel Gram matrix `Θ_{i, j} = K (x i) (x j)` on `Fin N → X`. -/
@[expose, nolint defsWithUnderscore] def kernelGram
    {X : Type*} {N : ℕ} (K : X → X → ℝ) (x : Fin N → X) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ K (x i) (x j)

/-- Pointwise entry formula for `kernelGram`. -/
@[simp, grind =]
theorem kernelGram_apply {X : Type*} {N : ℕ} (K : X → X → ℝ) (x : Fin N → X) (i j : Fin N) :
    kernelGram K x i j = K (x i) (x j) := rfl

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FunLike H X ℝ] {K : X → X → ℝ}

/-- Classical RKHS optimal interpolant `v*(·) = ∑ i, ∑ j, y_i Θ⁻¹_{i, j} K(x_j, ·)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def rkhsInterpolant
    {N : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) : H :=
  ∑ i : Fin N, ∑ j : Fin N, (y i * (kernelGram K x)⁻¹ i j) • classicalKerFun hH (x j)

/-- Unfolding equation for `rkhsInterpolant`. -/
theorem rkhsInterpolant_def {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) :
    rkhsInterpolant hH x y =
      ∑ i : Fin N, ∑ j : Fin N, (y i * (kernelGram K x)⁻¹ i j) • classicalKerFun hH (x j) := rfl

/-- Pointwise evaluation formula `v*(z) = yᵀ Θ⁻¹ K(x, z)` for `rkhsInterpolant`. -/
@[simp, grind =]
theorem rkhsInterpolant_apply {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (z : X) :
    rkhsInterpolant hH x y z =
      ∑ i : Fin N, ∑ j : Fin N, y i * (kernelGram K x)⁻¹ i j * K (x j) z := by
  rw [rkhsInterpolant_def, reproducing_classicalKerFun hH _ z, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, inner_classicalKerFun_right, classicalKerFun_apply]

/-- When `kernelGram K x` is invertible, `rkhsInterpolant hH x y` interpolates `y` at every node
`x k`. -/
theorem rkhsInterpolant_eq_at_node {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (hdet : IsUnit (kernelGram K x).det) (k : Fin N) :
    rkhsInterpolant hH x y (x k) = y k := by
  rw [rkhsInterpolant_apply hH]
  have hterm : ∀ i j : Fin N,
      y i * (kernelGram K x)⁻¹ i j * K (x j) (x k) =
        y i * ((kernelGram K x)⁻¹ i j * kernelGram K x j k) := fun i j ↦ by
    rw [kernelGram_apply, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]]
  simp

/-- Squared RKHS norm identity `‖v*‖² = yᵀ Θ⁻¹ y` for `rkhsInterpolant`. -/
theorem rkhsInterpolant_norm_sq {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (hdet : IsUnit (kernelGram K x).det) :
    ‖rkhsInterpolant hH x y‖ ^ 2 = y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [rkhsInterpolant_def]
  rw [inner_sum]
  simp_rw [inner_sum, inner_smul_right, inner_classicalKerFun_right,
    rkhsInterpolant_eq_at_node hH x y hdet]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Residual orthogonality: if `u ∈ H` agrees with `y` at all nodes `x k`, then `u - v*` is
orthogonal to `Submodule.span ℝ (Set.range fun k : Fin N ↦ classicalKerFun hH (x k))`. -/
theorem inner_sub_rkhsInterpolant_eq_zero {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (hdet : IsUnit (kernelGram K x).det) (u : H)
    (hu : ∀ k : Fin N, u (x k) = y k) :
    ∀ w ∈ Submodule.span ℝ (Set.range fun k : Fin N ↦ classicalKerFun hH (x k)),
      ⟪u - rkhsInterpolant hH x y, w⟫_ℝ = 0 := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      rw [inner_sub_left, inner_classicalKerFun_right, inner_classicalKerFun_right,
        hu k, rkhsInterpolant_eq_at_node hH x y hdet k, sub_self]
  | zero => exact inner_zero_right _
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

/-- Pythagorean decomposition `‖u‖² = ‖u - v*‖² + ‖v*‖²` for any `u ∈ H` interpolating `y` at
`x`. -/
theorem norm_sq_eq_sub_add_rkhsInterpolant {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (hdet : IsUnit (kernelGram K x).det) (u : H)
    (hu : ∀ k : Fin N, u (x k) = y k) :
    ‖u‖ ^ 2 = ‖u - rkhsInterpolant hH x y‖ ^ 2 + ‖rkhsInterpolant hH x y‖ ^ 2 := by
  set v := rkhsInterpolant hH x y
  have hv_mem : v ∈ Submodule.span ℝ (Set.range fun k : Fin N ↦ classicalKerFun hH (x k)) := by
    dsimp only [v]
    rw [rkhsInterpolant_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : ⟪u - v, v⟫_ℝ = 0 :=
    inner_sub_rkhsInterpolant_eq_zero hH x y hdet u hu v hv_mem
  have hu_eq : u = (u - v) + v := by abel
  nth_rw 1 [hu_eq]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Lower bound `√(yᵀ Θ⁻¹ y) ≤ ‖u‖` for any `u ∈ H` interpolating `y` at `x`. -/
theorem sqrt_quadForm_le_norm {N : ℕ} (hH : IsClassicalRKHS H K) (x : Fin N → X)
    (y : Fin N → ℝ) (hdet : IsUnit (kernelGram K x).det) (u : H)
    (hu : ∀ k : Fin N, u (x k) = y k) :
    Real.sqrt (y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y)) ≤ ‖u‖ := by
  rw [← rkhsInterpolant_norm_sq hH x y hdet, Real.sqrt_sq (norm_nonneg _)]
  have hpyth := norm_sq_eq_sub_add_rkhsInterpolant hH x y hdet u hu
  have hsq : ‖rkhsInterpolant hH x y‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖u - rkhsInterpolant hH x y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Riesz duality bridge: in any classical RKHS `H`, the Riesz isomorphism `Q = (toDual ℝ H)⁻¹`
and point-evaluation functionals `φ i = toDual ℝ H (classicalKerFun hH (x i))` satisfy the
quadratic-norm axioms and identify `optimalRecoveryQ Q φ y` with `rkhsInterpolant hH x y`. -/
theorem rkhsInterpolant_eq_optimalRecoveryQ {N : ℕ} (hH : IsClassicalRKHS H K)
    (x : Fin N → X) (y : Fin N → ℝ) :
    let Q : StrongDual ℝ H ≃ₗ[ℝ] H := (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv
    let φ : Fin N → StrongDual ℝ H :=
      fun i ↦ (InnerProductSpace.toDual ℝ H) (classicalKerFun hH (x i))
    (∀ ψ₁ ψ₂ : StrongDual ℝ H, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁)) ∧
    (∀ u : H, ‖u‖ ^ 2 = (Q.symm u) u) ∧
    (∀ (u : H) (i : Fin N), φ i u = u (x i)) ∧
    gramQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ = kernelGram K x ∧
    optimalRecoveryQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ y = rkhsInterpolant hH x y := by
  dsimp only
  set Q : StrongDual ℝ H ≃ₗ[ℝ] H := (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv
  set φ : Fin N → StrongDual ℝ H :=
    fun i ↦ (InnerProductSpace.toDual ℝ H) (classicalKerFun hH (x i))
  have hQ_apply : ∀ ψ : StrongDual ℝ H, Q ψ = (InnerProductSpace.toDual ℝ H).symm ψ :=
    fun _ ↦ rfl
  have hQ_symm : Q.symm = (InnerProductSpace.toDual ℝ H).toLinearEquiv := rfl
  have hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ H, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁) := by
    intro ψ₁ ψ₂
    have h1 : ψ₁ (Q ψ₂) = ⟪Q ψ₁, Q ψ₂⟫_ℝ := by simp [hQ_apply]
    have h2 : ψ₂ (Q ψ₁) = ⟪Q ψ₂, Q ψ₁⟫_ℝ := by simp [hQ_apply]
    rw [h1, h2, real_inner_comm]
  have hnorm : ∀ u : H, ‖u‖ ^ 2 = (Q.symm u) u := by
    intro u
    rw [← real_inner_self_eq_norm_sq, hQ_symm]
    exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := u) (y := u)).symm
  have heval : ∀ (u : H) (i : Fin N), φ i u = u (x i) := by
    intro u i
    dsimp only [φ]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, reproducing_classicalKerFun]
  have hQφ : ∀ j : Fin N, (Q : StrongDual ℝ H →ₗ[ℝ] H) (φ j) = classicalKerFun hH (x j) :=
    fun j ↦ (InnerProductSpace.toDual ℝ H).symm_apply_apply _
  have hgram : gramQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ = kernelGram K x := by
    ext i j
    rw [gramQ_apply, hQφ j, heval, classicalKerFun_apply, kernelGram_apply,
      reproducingKernel_symm hH]
  have hinterp : optimalRecoveryQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ y = rkhsInterpolant hH x y := by
    rw [optimalRecoveryQ_def, rkhsInterpolant_def, hgram]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQφ j]
  exact ⟨hsymm, hnorm, heval, hgram, hinterp⟩

end ClassicalRepresenter

/-! ### 3. Forward `(ℬ, Q, δ) → RKHS` Bridge -/

section ForwardDualRKHS

/-- **Forward `(ℬ, Q, δ) → RKHS` Representation**: if `ℬ` is a real Banach space of functions on
`X` with quadratic norm `‖u‖ ^ 2 = (Q.symm u) u` and point-evaluation functionals
`δ : X → StrongDual ℝ ℬ` satisfying `(δ x) u = u x`, then `K x y = (δ x) (Q (δ y))` is the
reproducing kernel of `(ℬ, ‖·‖)` (equipped with the norm-induced inner product), and
`optimalRecoveryQ` coincides with `rkhsInterpolant`. -/
theorem isClassicalRKHS_of_quadDual {ℬ X : Type*}
    [NormedAddCommGroup ℬ] [NormedSpace ℝ ℬ] [CompleteSpace ℬ] [FunLike ℬ X ℝ]
    (Q : StrongDual ℝ ℬ ≃ₗ[ℝ] ℬ)
    (hsymm : ∀ ψ₁ ψ₂ : StrongDual ℝ ℬ, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁))
    (hnorm : ∀ u : ℬ, ‖u‖ ^ 2 = (Q.symm u) u)
    (δ : X → StrongDual ℝ ℬ) (hδ : ∀ (x : X) (u : ℬ), δ x u = u x) :
    ∃ (instIPS : InnerProductSpace ℝ ℬ),
      let K : X → X → ℝ := fun x y ↦ δ x (Q (δ y))
      @IsClassicalRKHS ℬ X _ instIPS _ _ K ∧
      (∀ (u v : ℬ), @inner ℝ ℬ instIPS.toInner u v = (Q.symm u) v) ∧
      ∀ {N : ℕ} (x : Fin N → X) (y : Fin N → ℝ)
        (hRK : @IsClassicalRKHS ℬ X _ instIPS _ _ K),
        optimalRecoveryQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (fun i ↦ δ (x i)) y =
          @rkhsInterpolant ℬ X _ instIPS _ _ K (N := N) hRK x y := by
  have hpara : ∀ u v : ℬ, ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
    intro u v
    have h1 := quadDual_add_sq Q hsymm hnorm u v
    have h2 := quadDual_sub_sq Q hsymm hnorm u v
    simp only [sq] at h1 h2
    linarith
  let instIPS : InnerProductSpace ℝ ℬ := InnerProductSpace.ofNorm (𝕜 := ℝ) hpara
  let K : X → X → ℝ := fun x y ↦ δ x (Q (δ y))
  have hinner : ∀ u v : ℬ, @inner ℝ ℬ instIPS.toInner u v = (Q.symm u) v := by
    intro u v
    have hpol : @inner ℝ ℬ instIPS.toInner u v =
        (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) := by
      have hp1 : ‖u + v‖ ^ 2 =
          ‖u‖ ^ 2 + 2 * @inner ℝ ℬ instIPS.toInner u v + ‖v‖ ^ 2 :=
        @norm_add_sq_real ℬ _ instIPS u v
      have hp2 : ‖u - v‖ ^ 2 =
          ‖u‖ ^ 2 - 2 * @inner ℝ ℬ instIPS.toInner u v + ‖v‖ ^ 2 :=
        @norm_sub_sq_real ℬ _ instIPS u v
      linarith
    rw [hpol, quadDual_add_sq Q hsymm hnorm u v, quadDual_sub_sq Q hsymm hnorm u v,
      quadDual_symm Q hsymm v u]
    ring
  have hker_eval : ∀ x y : X, (Q (δ x)) y = K x y := by
    intro x y
    rw [← hδ y (Q (δ x)), hsymm (δ y) (δ x)]
  have hrep_Q : ∀ (f : ℬ) (x : X), @inner ℝ ℬ instIPS.toInner f (Q (δ x)) = f x := by
    intro f x
    rw [hinner f (Q (δ x)), quadDual_symm Q hsymm f (Q (δ x)), Q.symm_apply_apply, hδ x f]
  have hRK : @IsClassicalRKHS ℬ X _ instIPS _ _ K := by
    let coeMap : ℬ →L[ℝ] (X → ℝ) :=
      ContinuousLinearMap.pi fun x ↦ @innerSL ℝ ℬ _ _ instIPS (Q (δ x))
    have hcoe_apply (f : ℬ) (x : X) : coeMap f x = f x := by
      simp only [coeMap, ContinuousLinearMap.pi_apply, innerSL_apply_apply]
      rw [@real_inner_comm ℬ _ instIPS]
      exact hrep_Q f x
    have hinj : Function.Injective coeMap := by
      intro f g hfg
      exact DFunLike.ext f g fun x ↦ by
        rw [← hcoe_apply f x, ← hcoe_apply g x, hfg]
    let instRKHS : RKHS ℝ ℬ X ℝ :=
      { coeCLM := coeMap
        coeCLM_injective := hinj }
    refine (@isClassicalRKHS_iff_exists_rkhs ℬ X _ instIPS _ _ K).mpr
      ⟨instRKHS, fun f ↦ funext (hcoe_apply f), fun x y ↦ ?_⟩
    have hkerFun (z : X) :
        @RKHS.kerFun ℝ _ X ℝ _ _ ℬ _ _ instRKHS _ _ z 1 = Q (δ z) := by
      refine @ext_inner_right ℝ ℬ _ _ instIPS _ _ fun f ↦ ?_
      rw [@RKHS.kerFun_inner ℝ _ X ℝ _ _ ℬ _ _ instRKHS _ _ z 1 f]
      simp only [RCLike.inner_apply', RCLike.conj_to_real, one_mul]
      exact (hcoe_apply f z).trans
        ((hrep_Q f z).symm.trans (@real_inner_comm ℬ _ instIPS (Q (δ z)) f))
    have hki := @RKHS.kernel_inner ℝ _ X ℝ _ _ ℬ _ _ instRKHS _ _ x y 1 1
    simp only [hkerFun, RCLike.inner_apply', RCLike.conj_to_real, mul_one] at hki
    exact hki.trans ((hrep_Q (Q (δ y)) x).trans ((hker_eval y x).trans (hsymm (δ y) (δ x))))
  refine ⟨instIPS, hRK, hinner, fun {N} x y hRK' ↦ ?_⟩
  have hgram : gramQ (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (fun i ↦ δ (x i)) = kernelGram K x := rfl
  rw [optimalRecoveryQ_def, rkhsInterpolant_def, hgram]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hkj : (Q : StrongDual ℝ ℬ →ₗ[ℝ] ℬ) (δ (x j)) =
      @classicalKerFun ℬ X _ instIPS _ _ K hRK' (x j) :=
    @classicalKerFun_unique ℬ X _ instIPS _ _ K hRK' (x j) (Q (δ (x j))) (hker_eval (x j))
  exact congrArg ((y i * (kernelGram K x)⁻¹ i j) • ·) hkj

end ForwardDualRKHS

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Non-degenerate intended-domain witness on `EuclideanTwoGaussianRKHS` with `N = 2` distinct
nodes `(0, 0), (1, 0)` and observations `y = ![1, 2]` (plus `y = 0`): verifies joint satisfiability
of the quadratic-operator axioms, invertible Gram determinant, nontrivial observation nullspace,
minimax recovery game value `1` for both `y = ![1, 2]` and `y = 0`, `IsMinOn` optimality, `⊤`
worst-case error on nonzero nullspace elements at `y = 0`, and dual variational norm formula. -/
theorem euclideanTwoOptimalRecoveryWitness :
    let H := EuclideanTwoGaussianRKHS
    let hH := isClassicalRKHS_euclideanTwoGaussianRKHS
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
    let y : Fin 2 → ℝ := ![1, 2]
    let Q : StrongDual ℝ H ≃ₗ[ℝ] H := (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv
    let φ : Fin 2 → StrongDual ℝ H :=
      fun i ↦ (InnerProductSpace.toDual ℝ H) (classicalKerFun hH (x i))
    IsUnit (gramQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ).det ∧
    (∃ w ∈ interpNullspace φ, w ≠ 0) ∧
    minimaxRelError φ y = 1 ∧
    minimaxRelError φ 0 = 1 ∧
    IsMinOn (worstCaseRelError φ 0) (interpSlice φ 0)
      (optimalRecoveryQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ 0) ∧
    (∀ w ∈ interpNullspace φ, w ≠ 0 → worstCaseRelError φ 0 w = ⊤) ∧
    (∀ u : H,
      ‖u‖ ^ 2 =
        sSup {r : ℝ | ∃ ψ : StrongDual ℝ H, 0 < ψ (Q ψ) ∧ r = (ψ u) ^ 2 / ψ (Q ψ)}) := by
  dsimp only
  set H := EuclideanTwoGaussianRKHS
  set hH := isClassicalRKHS_euclideanTwoGaussianRKHS
  set x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
  set y : Fin 2 → ℝ := ![1, 2]
  set Q : StrongDual ℝ H ≃ₗ[ℝ] H := (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv
  set φ : Fin 2 → StrongDual ℝ H :=
    fun i ↦ (InnerProductSpace.toDual ℝ H) (classicalKerFun hH (x i))
  obtain ⟨hsymm, hnorm, heval, hgram, _⟩ := rkhsInterpolant_eq_optimalRecoveryQ hH x y
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h0 : x i 0 = x j 0 := congrArg (· 0) hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hdet : IsUnit (gramQ (Q : StrongDual ℝ H →ₗ[ℝ] H) φ).det := by
    rw [hgram]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (isStrictlyPosDef_euclideanTwoGaussianKernel.isUnit_submatrix hx_inj)
  have hnot_fin : ¬ FiniteDimensional ℝ H :=
    not_finiteDimensional_euclideanTwoGaussian_featureSpace (inner_classicalKerFun hH)
  have hw : ∃ w ∈ interpNullspace φ, w ≠ 0 := by
    by_contra hno
    push Not at hno
    let evalMap : H →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun u i ↦ φ i u
        map_add' := fun u v ↦ funext fun i ↦ map_add (φ i) u v
        map_smul' := fun c u ↦ funext fun i ↦ map_smul (φ i) c u }
    have hinj : Function.Injective evalMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      exact hno u (fun i ↦ congrFun hu i)
    exact hnot_fin (FiniteDimensional.of_injective evalMap hinj)
  exact ⟨hdet, hw, minimaxRelError_eq_one Q hsymm hnorm φ y hdet hw,
    minimaxRelError_eq_one Q hsymm hnorm φ 0 hdet hw,
    optimalRecoveryQ_isMinOn_worstCaseRelError Q hsymm hnorm φ 0 hdet hw,
    fun _ _ hne ↦ worstCaseRelError_zero_eq_top φ hw hne,
    fun u ↦ quadDual_norm_sq_eq_sSup Q hsymm hnorm u⟩

end ConcreteWitness

end Papers.arxiv_2311_12624
