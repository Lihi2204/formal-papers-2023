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
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Direction Update Rules, Random Projector Moments, and Initial Smoothness Estimate

Formalization of the direction update schemes (`\label{alg:forward_estimate}`,
`\label{alg:ortho_random}`), random subspace projector requirements
(`\label{assump:random_projector}`) and moment bounds, Special Cases (a)–(c)
(`\label{sec:special_cases}`, `ms.tex:474-486`), and initial finite-difference Lipschitz
Hessian estimator (`\label{eq:m0}` in `numerics.tex`) for Damien Scieur, *Adaptive Quasi-Newton
and Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates*
(`arXiv:2305.19179v1`), under standard Lean axioms.

## Source notes

* `missingproofs.tex:308` misprints the RHS of `\mathbb{E}[\|P(y-x)\|^3]` with `\|y-x\|^2`
  instead of `\|y-x\|^3` (line 315 uses `\|y-x\|^3`); `integral_norm_proj_cube_le` states `‖u‖ ^ 3`.
* `ms.tex:280` drops the oldest column when the column count equals `N` (keeping at most `N`
  columns), and `ms.tex:208` vs. `ms.tex:278` negate both `d_t` and the step sign in `x_{t+1/2}`,
  producing the same forward iterate and projector.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

section OrthonormalCols

variable {d k : ℕ}

/-- Predicate that the columns of `D : Matrix (Fin d) (Fin k) ℝ` are orthonormal (`Dᵀ * D = 1`),
reusing upstream `Matrix.IsOrthonormalCols`. -/
abbrev IsOrthonormalCols (D : Matrix (Fin d) (Fin k) ℝ) : Prop := D.IsOrthonormalCols

theorem isOrthonormalCols_def (D : Matrix (Fin d) (Fin k) ℝ) :
    IsOrthonormalCols D = (Dᵀ * D = 1) := propext Matrix.isOrthonormalCols_iff

@[grind =]
theorem isOrthonormalCols_iff {D : Matrix (Fin d) (Fin k) ℝ} :
    IsOrthonormalCols D ↔ Dᵀ * D = 1 := Matrix.isOrthonormalCols_iff

theorem isOrthonormalCols_fin_zero (D : Matrix (Fin d) (Fin 0) ℝ) : IsOrthonormalCols D := by
  rw [isOrthonormalCols_iff]; ext i; exact Fin.elim0 i

theorem isUnit_transpose_mul_self {D : Matrix (Fin d) (Fin k) ℝ} (hD : IsOrthonormalCols D) :
    IsUnit (Dᵀ * D) := by rw [isOrthonormalCols_iff.mp hD]; exact isUnit_one

theorem pseudoInvLeft_eq_transpose {D : Matrix (Fin d) (Fin k) ℝ} (hD : IsOrthonormalCols D) :
    pseudoInvLeft D = Dᵀ := by
  rw [pseudoInvLeft_def, isOrthonormalCols_iff.mp hD, inv_one, Matrix.one_mul]

theorem gramProj_eq_mul_transpose {D : Matrix (Fin d) (Fin k) ℝ} (hD : IsOrthonormalCols D) :
    gramProj D = D * Dᵀ := by
  rw [gramProj_eq_mul_pseudoInvLeft, pseudoInvLeft_eq_transpose hD]

/-- Multiplication by an orthonormal-column matrix preserves Euclidean norms. -/
theorem norm_toEuclideanLin_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D) (α : EuclideanSpace ℝ (Fin k)) :
    ‖D.toEuclideanLin α‖ = ‖α‖ := by
  have hsq : ‖D.toEuclideanLin α‖ ^ 2 = ‖α‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply,
      isOrthonormalCols_iff.mp hD, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Any orthonormal-column matrix has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D) : ‖D‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α ↦ ?_
  simp [norm_toEuclideanLin_of_isOrthonormalCols hD α]

/-- Any nonempty orthonormal-column matrix (`0 < k`) has Euclidean operator norm `1`. -/
theorem l2_opNorm_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ} (hk : 0 < k)
    (hD : IsOrthonormalCols D) : ‖D‖ = 1 := by
  refine le_antisymm (l2_opNorm_le_one_of_isOrthonormalCols hD) ?_
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)
  have hle := norm_toEuclideanLin_le D e
  rwa [norm_toEuclideanLin_of_isOrthonormalCols hD e, show ‖e‖ = 1 by simp [e], mul_one] at hle

/-- Any nonempty orthonormal-column matrix (`0 < k`) has pseudoinverse operator norm `1`. -/
theorem l2_opNorm_pseudoInvLeft_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ}
    (hk : 0 < k) (hD : IsOrthonormalCols D) : ‖pseudoInvLeft D‖ = 1 := by
  rw [pseudoInvLeft_eq_transpose hD, l2_opNorm_transpose, l2_opNorm_of_isOrthonormalCols hk hD]

/-- Any nonempty orthonormal-column matrix (`0 < k`) has spectral condition number `1`. -/
theorem condNumber_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ} (hk : 0 < k)
    (hD : IsOrthonormalCols D) : condNumber D = 1 := by
  rw [condNumber_def, l2_opNorm_pseudoInvLeft_of_isOrthonormalCols hk hD,
    l2_opNorm_of_isOrthonormalCols hk hD, mul_one]

/-- Every orthonormal-column matrix satisfies `ReqBoundedCond D 1`. -/
theorem reqBoundedCond_of_isOrthonormalCols {D : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D) : ReqBoundedCond D 1 := by
  rw [reqBoundedCond_iff]
  refine ⟨isUnit_transpose_mul_self hD, ?_⟩
  by_cases hk : 0 < k
  · rw [condNumber_of_isOrthonormalCols hk hD]
  · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk
    have hD0 : D = 0 := by ext i j; exact Fin.elim0 j
    rw [condNumber_def, hD0, norm_zero, mul_zero]; exact zero_le_one

end OrthonormalCols

section ForwardEstimate

variable {d k : ℕ}

/-- Drop the first column of a matrix `A : Matrix (Fin d) (Fin (k + 1)) ℝ`. -/
def dropFirstCol (A : Matrix (Fin d) (Fin (k + 1)) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ A i j.succ

theorem dropFirstCol_def (A : Matrix (Fin d) (Fin (k + 1)) ℝ) :
    dropFirstCol A = Matrix.of fun i j ↦ A i j.succ := rfl

@[simp, grind =]
theorem dropFirstCol_apply (A : Matrix (Fin d) (Fin (k + 1)) ℝ) (i : Fin d) (j : Fin k) :
    dropFirstCol A i j = A i j.succ := rfl

/-- Dropping the first column preserves column orthonormality. -/
theorem isOrthonormalCols_dropFirstCol {A : Matrix (Fin d) (Fin (k + 1)) ℝ}
    (hA : IsOrthonormalCols A) : IsOrthonormalCols (dropFirstCol A) := by
  rw [isOrthonormalCols_iff] at hA ⊢; ext i j
  have hij := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ M i.succ j.succ) hA
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hij

/-- Append a Euclidean vector `v` as the last column of `A : Matrix (Fin d) (Fin k) ℝ`. -/
def appendCol (A : Matrix (Fin d) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j

theorem appendCol_def (A : Matrix (Fin d) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    appendCol A v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j := rfl

@[simp, grind =]
theorem appendCol_apply_castSucc (A : Matrix (Fin d) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin k) :
    appendCol A v i j.castSucc = A i j := by simp [appendCol_def]

@[simp, grind =]
theorem appendCol_apply_last (A : Matrix (Fin d) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    appendCol A v i (Fin.last k) = v i := by simp [appendCol_def]

private lemma transpose_toEuclideanLin_eq_zero_iff (A : Matrix (Fin d) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Aᵀ.toEuclideanLin v = 0 ↔ ∀ j : Fin k, ∑ i : Fin d, A i j * v i = 0 := by
  rw [PiLp.ext_iff]
  exact forall_congr' fun j ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma norm_sq_eq_sum_sq (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, v i * v i := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Appending a unit vector `v` orthogonal to all columns of `A` preserves `IsOrthonormalCols`. -/
theorem isOrthonormalCols_appendCol {A : Matrix (Fin d) (Fin k) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hA : IsOrthonormalCols A)
    (horth : Aᵀ.toEuclideanLin v = 0) (hnorm : ‖v‖ = 1) :
    IsOrthonormalCols (appendCol A v) := by
  have horth' := (transpose_toEuclideanLin_eq_zero_iff A v).mp horth
  have hnorm2 : ∑ i : Fin d, v i * v i = 1 := by rw [← norm_sq_eq_sum_sq, hnorm, one_pow]
  rw [isOrthonormalCols_iff] at hA ⊢; ext a b
  cases a using Fin.lastCases <;> cases b using Fin.lastCases
  · simp [Matrix.mul_apply, hnorm2]
  · rename_i b'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_apply_last,
      appendCol_apply_castSucc, Matrix.one_apply, (Fin.castSucc_ne_last b').symm, ↓reduceIte]
    simpa [mul_comm] using horth' b'
  · rename_i a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_apply_castSucc,
      appendCol_apply_last, Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte]
    exact horth' a'
  · rename_i a' b'
    have hij := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M a' b') hA
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij

theorem mul_transpose_appendCol (A : Matrix (Fin d) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    appendCol A v * (appendCol A v)ᵀ = A * Aᵀ + Matrix.vecMulVec v v := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.vecMulVec_apply]

theorem gramProj_appendCol {A : Matrix (Fin d) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hA : IsOrthonormalCols A) (horth : Aᵀ.toEuclideanLin v = 0) (hnorm : ‖v‖ = 1) :
    gramProj (appendCol A v) = A * Aᵀ + Matrix.vecMulVec v v := by
  rw [gramProj_eq_mul_transpose (isOrthonormalCols_appendCol hA horth hnorm),
    mul_transpose_appendCol]

/-- Orthogonal residual `g - D_tilde * (D_tildeᵀ * g)` of `g` against the columns of `D_tilde`. -/
def forwardResidual (D_tilde : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  g - D_tilde.toEuclideanLin (D_tildeᵀ.toEuclideanLin g)

theorem forwardResidual_def (D_tilde : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    forwardResidual D_tilde g = g - D_tilde.toEuclideanLin (D_tildeᵀ.toEuclideanLin g) := rfl

/-- Normalized negative orthogonal forward direction `-(‖r‖⁻¹ • r)`. -/
def forwardDir (D_tilde : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(‖forwardResidual D_tilde g‖⁻¹ • forwardResidual D_tilde g)

theorem forwardDir_def (D_tilde : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    forwardDir D_tilde g = -(‖forwardResidual D_tilde g‖⁻¹ • forwardResidual D_tilde g) := rfl

theorem transpose_toEuclideanLin_forwardResidual {D_tilde : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D_tilde) (g : EuclideanSpace ℝ (Fin d)) :
    D_tildeᵀ.toEuclideanLin (forwardResidual D_tilde g) = 0 := by
  rw [forwardResidual_def, map_sub, toEuclideanLin_mul_apply, isOrthonormalCols_iff.mp hD,
    toEuclideanLin_one_apply, sub_self]

theorem transpose_toEuclideanLin_forwardDir {D_tilde : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D_tilde) (g : EuclideanSpace ℝ (Fin d)) :
    D_tildeᵀ.toEuclideanLin (forwardDir D_tilde g) = 0 := by
  rw [forwardDir_def, map_neg, map_smul, transpose_toEuclideanLin_forwardResidual hD g, smul_zero,
    neg_zero]

theorem norm_forwardDir {D_tilde : Matrix (Fin d) (Fin k) ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hres : forwardResidual D_tilde g ≠ 0) : ‖forwardDir D_tilde g‖ = 1 := by
  have hn : ‖forwardResidual D_tilde g‖ ≠ 0 := norm_ne_zero_iff.mpr hres
  rw [forwardDir_def, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]

private lemma toEuclideanLin_vecMulVec_self (v g : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec v v).toEuclideanLin g = ⟪v, g⟫_ℝ • v := by
  ext i
  have hdot : ⟪v, g⟫_ℝ = ∑ j : Fin d, v j * g j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul, hdot, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem toEuclideanLin_gramProj_eq_self_of_forwardResidual_eq_zero
    {D_tilde : Matrix (Fin d) (Fin k) ℝ} (hD : IsOrthonormalCols D_tilde)
    {g : EuclideanSpace ℝ (Fin d)} (hres : forwardResidual D_tilde g = 0) :
    (gramProj D_tilde).toEuclideanLin g = g := by
  rw [gramProj_eq_mul_transpose hD, ← toEuclideanLin_mul_apply]
  rw [forwardResidual_def, sub_eq_zero] at hres; exact hres.symm

/-- Single-step theorem for `\label{alg:forward_estimate}` /
`\label{thm:forward_estimate_properties}`: appending `forwardDir D_prev (gradient f x)` when the
residual is nonzero yields orthonormal `D_next` with `condNumber = 1` and `ReqProjectorGrad`. -/
theorem forwardEstimateStep_props (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {D_prev : Matrix (Fin d) (Fin k) ℝ}
    (hD : IsOrthonormalCols D_prev) (hres : forwardResidual D_prev (gradient f x) ≠ 0) :
    let D_next := appendCol D_prev (forwardDir D_prev (gradient f x))
    IsOrthonormalCols D_next ∧ condNumber D_next = 1 ∧ ReqBoundedCond D_next 1 ∧
      ReqProjectorGrad f D_next x := by
  intro D_next
  let g := gradient f x; let r := forwardResidual D_prev g; let v := forwardDir D_prev g
  have horth := transpose_toEuclideanLin_forwardDir hD g
  have hnorm := norm_forwardDir hres
  have hD_next := isOrthonormalCols_appendCol hD horth hnorm
  refine ⟨hD_next, condNumber_of_isOrthonormalCols (Nat.succ_pos k) hD_next,
    reqBoundedCond_of_isOrthonormalCols hD_next, ?_⟩
  rw [reqProjectorGrad_iff, gramProj_appendCol hD horth hnorm]
  have hr_orth : ⟪r, D_prev.toEuclideanLin (D_prevᵀ.toEuclideanLin g)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_toEuclideanLin_left,
      transpose_toEuclideanLin_forwardResidual hD g, inner_zero_right]
  have hg_eq : g = r + D_prev.toEuclideanLin (D_prevᵀ.toEuclideanLin g) := by
    dsimp only [r]; rw [forwardResidual_def]; abel
  have hrg : ⟪r, g⟫_ℝ = ‖r‖ ^ 2 := by
    nth_rw 1 [hg_eq]; rw [inner_add_right, hr_orth, add_zero, real_inner_self_eq_norm_sq]
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hres
  have hvv : (Matrix.vecMulVec v v).toEuclideanLin g = r := by
    rw [toEuclideanLin_vecMulVec_self]
    have hvg : ⟪v, g⟫_ℝ = -(‖r‖⁻¹ * ‖r‖ ^ 2) := by
      rw [show v = -(‖r‖⁻¹ • r) from forwardDir_def D_prev g, inner_neg_left,
        real_inner_smul_left, hrg]
    rw [hvg, show v = -(‖r‖⁻¹ • r) from forwardDir_def D_prev g, smul_neg, neg_smul, neg_neg,
      smul_smul, show ‖r‖⁻¹ * ‖r‖ ^ 2 * ‖r‖⁻¹ = 1 by field_simp [hr_ne], one_smul]
  rw [map_add, LinearMap.add_apply, ← toEuclideanLin_mul_apply, hvv, add_comm]
  exact hg_eq.symm

/-- Base case (`k = 1`) of the forward-estimate update from an empty direction buffer. -/
theorem forwardEstimateBase_props (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hg : gradient f x₀ ≠ 0) :
    let D₁ := appendCol (0 : Matrix (Fin d) (Fin 0) ℝ) (-(‖gradient f x₀‖⁻¹ • gradient f x₀))
    IsOrthonormalCols D₁ ∧ condNumber D₁ = 1 ∧ ReqBoundedCond D₁ 1 ∧
      ReqProjectorGrad f D₁ x₀ := by
  have h0 := isOrthonormalCols_fin_zero (0 : Matrix (Fin d) (Fin 0) ℝ)
  have hres : forwardResidual (0 : Matrix (Fin d) (Fin 0) ℝ) (gradient f x₀) = gradient f x₀ := by
    simp [forwardResidual_def]
  have hstep := forwardEstimateStep_props f x₀ h0 (by simpa [hres] using hg)
  simpa [forwardDir_def, hres] using hstep

/-- Drop the oldest column when the direction buffer reaches capacity `N`. -/
def forwardEstimateDrop (N : ℕ) :
    (Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ) → (Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ)
  | ⟨0, D⟩ => ⟨0, D⟩
  | ⟨k + 1, D⟩ => if k + 1 = N then ⟨k, dropFirstCol D⟩ else ⟨k + 1, D⟩

/-- Single guarded step of Algorithm 1 (`\label{alg:forward_estimate}`): prune when full, then
append `forwardDir` if the orthogonal residual is nonzero (or keep `D_tilde` if `0`). -/
def forwardEstimateStep (N : ℕ) (s : Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ :=
  @ite _ (forwardResidual (forwardEstimateDrop N s).2 g = 0) (Classical.propDecidable _)
    (forwardEstimateDrop N s)
    ⟨(forwardEstimateDrop N s).1 + 1,
      appendCol (forwardEstimateDrop N s).2 (forwardDir (forwardEstimateDrop N s).2 g)⟩

/-- Inductive sequence of direction matrices produced by Algorithm 1 along iterates `x`. -/
def forwardEstimateSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (N : ℕ) : ℕ → Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ
  | 0 => forwardEstimateStep N ⟨0, 0⟩ (gradient f (x 0))
  | t + 1 => forwardEstimateStep N (forwardEstimateSeq f x N t) (gradient f (x (t + 1)))

private lemma forwardEstimateDrop_props {N : ℕ} (hN : 0 < N)
    {s : Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ} (hk : s.1 ≤ N) (hD : IsOrthonormalCols s.2) :
    (forwardEstimateDrop N s).1 < N ∧ IsOrthonormalCols (forwardEstimateDrop N s).2 := by
  rcases s with ⟨k, D⟩
  cases k with
  | zero => exact ⟨hN, hD⟩
  | succ k' =>
    by_cases hfull : k' + 1 = N
    · have hd : forwardEstimateDrop N ⟨k' + 1, D⟩ = ⟨k', dropFirstCol D⟩ := by
        dsimp only [forwardEstimateDrop]; split_ifs; rfl
      rw [hd]; exact ⟨hk, isOrthonormalCols_dropFirstCol hD⟩
    · have hd : forwardEstimateDrop N ⟨k' + 1, D⟩ = ⟨k' + 1, D⟩ := by
        dsimp only [forwardEstimateDrop]; split_ifs; rfl
      rw [hd]; exact ⟨Nat.lt_of_le_of_ne hk hfull, hD⟩

private lemma forwardEstimateStep_inv_props {N : ℕ} (hN : 0 < N)
    {s : Σ k : ℕ, Matrix (Fin d) (Fin k) ℝ} (hk : s.1 ≤ N) (hD : IsOrthonormalCols s.2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (forwardEstimateStep N s (gradient f x)).1 ≤ N ∧
      IsOrthonormalCols (forwardEstimateStep N s (gradient f x)).2 ∧
      ReqBoundedCond (forwardEstimateStep N s (gradient f x)).2 1 ∧
      ReqProjectorGrad f (forwardEstimateStep N s (gradient f x)).2 x := by
  obtain ⟨hk', hD'⟩ := forwardEstimateDrop_props hN hk hD
  by_cases hres : forwardResidual (forwardEstimateDrop N s).2 (gradient f x) = 0
  · have hs : forwardEstimateStep N s (gradient f x) = forwardEstimateDrop N s := by
      rw [forwardEstimateStep]; split_ifs; rfl
    rw [hs]
    refine ⟨hk'.le, hD', reqBoundedCond_of_isOrthonormalCols hD', ?_⟩
    rw [reqProjectorGrad_iff]
    exact toEuclideanLin_gramProj_eq_self_of_forwardResidual_eq_zero hD' hres
  · have hs : forwardEstimateStep N s (gradient f x) =
        ⟨(forwardEstimateDrop N s).1 + 1,
          appendCol (forwardEstimateDrop N s).2
            (forwardDir (forwardEstimateDrop N s).2 (gradient f x))⟩ := by
      rw [forwardEstimateStep]; split_ifs; rfl
    rw [hs]
    obtain ⟨hD_next, -, hcond, hproj⟩ := forwardEstimateStep_props f x hD' hres
    exact ⟨hk', hD_next, hcond, hproj⟩

/-- **Theorem (`\label{thm:forward_estimate_properties}`):** for `0 < N`, every iterate `t` of
`forwardEstimateSeq` keeps buffer size `≤ N`, orthonormal columns, `ReqBoundedCond ... 1`,
and `ReqProjectorGrad f ... (x t)`. -/
theorem forwardEstimateSeq_props (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) (t : ℕ) :
    (forwardEstimateSeq f x N t).1 ≤ N ∧
      IsOrthonormalCols (forwardEstimateSeq f x N t).2 ∧
      ReqBoundedCond (forwardEstimateSeq f x N t).2 1 ∧
      ReqProjectorGrad f (forwardEstimateSeq f x N t).2 (x t) := by
  induction t with
  | zero =>
    simpa [forwardEstimateSeq] using
      forwardEstimateStep_inv_props hN (Nat.zero_le N) (isOrthonormalCols_fin_zero 0) f (x 0)
  | succ t ih =>
    simpa [forwardEstimateSeq] using forwardEstimateStep_inv_props hN ih.1 ih.2.1 f (x (t + 1))

theorem forwardPair_sub (x d : EuclideanSpace ℝ (Fin d)) (h : ℝ) : (x + h • d) - x = h • d :=
  add_sub_cancel_left x (h • d)

/-- Appending the forward-estimate pair `(x + h • d, x)` yields last column `d` in `dirCol`. -/
theorem dirCol_forwardPair (Y Z : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
    (x d : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) (hd : ‖d‖ = 1)
    (hY : Y (Fin.last k) = x + h • d) (hZ : Z (Fin.last k) = x) :
    dirCol Y Z (Fin.last k) = d := by
  rw [dirCol_def, hY, hZ, forwardPair_sub, norm_smul, Real.norm_of_nonneg hh.le, hd, mul_one,
    smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

/-- Appending `(x + h • d, x)` to `(Y_tilde, Z_tilde)` appends column `d` to `dirMatrix`. -/
theorem dirMatrix_forwardPair (Y_tilde Z_tilde : Fin k → EuclideanSpace ℝ (Fin d))
    (x d : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) (hd : ‖d‖ = 1) :
    dirMatrix (Fin.lastCases (x + h • d) Y_tilde) (Fin.lastCases x Z_tilde) =
      appendCol (dirMatrix Y_tilde Z_tilde) d := by
  ext i j; cases j using Fin.lastCases with
  | last =>
    have hnorm : ‖h • d‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hd, mul_one]
    simp [dirMatrix_apply, hnorm, mul_div_cancel_left₀ _ hh.ne']
  | cast j' => simp [dirMatrix_apply]

theorem errorVector_forwardPair_last (Y_tilde Z_tilde : Fin k → EuclideanSpace ℝ (Fin d))
    (x d : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) (hd : ‖d‖ = 1) :
    errorVector (Fin.lastCases (x + h • d) Y_tilde) (Fin.lastCases x Z_tilde) x (Fin.last k) =
      h := by simp [errorVector_apply, norm_smul, Real.norm_of_nonneg hh, hd]

theorem errorVector_forwardPair_castSucc (Y_tilde Z_tilde : Fin k → EuclideanSpace ℝ (Fin d))
    (x d : EuclideanSpace ℝ (Fin d)) (h : ℝ) (i : Fin k) :
    errorVector (Fin.lastCases (x + h • d) Y_tilde) (Fin.lastCases x Z_tilde) x i.castSucc =
      errorVector Y_tilde Z_tilde x i := by simp [errorVector_apply]

/-- Entrywise step-size and iterate-distance bounds imply `‖errorVector Y Z x‖ ≤ √k (h + 2B)`. -/
theorem norm_errorVector_le_of_bounded (Y Z : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hdiff : ∀ i, ‖Y i - Z i‖ ≤ h) (hdist : ∀ i, ‖Z i - x‖ ≤ B) :
    ‖errorVector Y Z x‖ ≤ Real.sqrt k * (h + 2 * B) := by
  have hsq : ‖errorVector Y Z x‖ ^ 2 ≤ (Real.sqrt k * (h + 2 * B)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ i : Fin k, ‖errorVector Y Z x i‖ ^ 2 ≤ ∑ _i : Fin k, (h + 2 * B) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hle : errorVector Y Z x i ≤ h + 2 * B := by
            rw [errorVector_apply]; linarith [hdiff i, hdist i]
          exact pow_le_pow_left₀ (errorVector_nonneg Y Z x i) hle 2
      _ = (k : ℝ) * (h + 2 * B) ^ 2 := by simp [nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Under radius bound `R` around `xStar`, `ReqBoundedEpsilon` holds with `δ = √k (h + 4R)`. -/
theorem reqBoundedEpsilon_forwardEstimate (Y Z : Fin k → EuclideanSpace ℝ (Fin d))
    (x xStar : EuclideanSpace ℝ (Fin d)) {h R : ℝ} (hk : 0 < k)
    (hD : IsOrthonormalCols (dirMatrix Y Z)) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hdiff : ∀ i, ‖Y i - Z i‖ ≤ h) (hZ_rad : ∀ i, ‖Z i - xStar‖ ≤ R)
    (hx_rad : ‖x - xStar‖ ≤ R) :
    ReqBoundedEpsilon (dirMatrix Y Z) (errorVector Y Z x) (Real.sqrt k * (h + 4 * R)) := by
  rw [reqBoundedEpsilon_iff, l2_opNorm_of_isOrthonormalCols hk hD, mul_one]
  refine ⟨by positivity, ?_⟩
  have hdist : ∀ i, ‖Z i - x‖ ≤ 2 * R := fun i ↦ by
    calc ‖Z i - x‖ = ‖(Z i - xStar) - (x - xStar)‖ := by abel_nf
      _ ≤ ‖Z i - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hZ_rad i, hx_rad]
  simpa [show 2 * (2 * R) = 4 * R by ring] using
    norm_errorVector_le_of_bounded Y Z x hh (by positivity) hdiff hdist

end ForwardEstimate

section RandomProjector

variable {d N : ℕ}

/-- Forward evaluation points `Y i = x + h • D.col i` for `\label{alg:ortho_random}`. -/
def orthoRandomY (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  x + h • WithLp.toLp 2 (D.col i)

theorem orthoRandomY_def (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (i : Fin N) : orthoRandomY x h D i = x + h • WithLp.toLp 2 (D.col i) := rfl

/-- Base points `Z = [x, ..., x]` for `\label{alg:ortho_random}`. -/
def orthoRandomZ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ x

theorem orthoRandomZ_def (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    orthoRandomZ x N = fun _ ↦ x := rfl

private lemma norm_col_of_isOrthonormalCols {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsOrthonormalCols D) (i : Fin N) : ‖WithLp.toLp 2 (D.col i)‖ = 1 := by
  have hcol : WithLp.toLp 2 (D.col i) = D.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.col_apply]
  rw [hcol, norm_toEuclideanLin_of_isOrthonormalCols hD]; simp

/-- In `\label{alg:ortho_random}`, `dirMatrix (orthoRandomY x h D) (orthoRandomZ x N) = D`. -/
theorem dirMatrix_orthoRandom {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsOrthonormalCols D)
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    dirMatrix (orthoRandomY x h D) (orthoRandomZ x N) = D := by
  ext k i
  have hdiff : orthoRandomY x h D i - orthoRandomZ x N i = h • WithLp.toLp 2 (D.col i) := by
    rw [orthoRandomY_def, orthoRandomZ_def, add_sub_cancel_left]
  have hnorm : ‖orthoRandomY x h D i - orthoRandomZ x N i‖ = h := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hh.le, norm_col_of_isOrthonormalCols hD i, mul_one]
  rw [dirMatrix_apply, hnorm, hdiff]; simp [Matrix.col_apply, mul_div_cancel_left₀ _ hh.ne']

/-- In `\label{alg:ortho_random}`, `errorVector` is the constant vector `[h, ..., h]`. -/
theorem errorVector_orthoRandom {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsOrthonormalCols D)
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) :
    errorVector (orthoRandomY x h D) (orthoRandomZ x N) x = WithLp.toLp 2 (fun _ ↦ h) := by
  ext i
  simp [errorVector_apply, orthoRandomY_def, orthoRandomZ_def, norm_smul,
    Real.norm_of_nonneg hh, norm_col_of_isOrthonormalCols hD i]

/-- In `\label{alg:ortho_random}`, `‖errorVector‖ = √N * h`. -/
theorem norm_errorVector_orthoRandom {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsOrthonormalCols D)
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) :
    ‖errorVector (orthoRandomY x h D) (orthoRandomZ x N) x‖ = Real.sqrt N * h := by
  rw [errorVector_orthoRandom hD x hh]
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin N ↦ h))‖ ^ 2 = (Real.sqrt N * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    simp [Real.norm_eq_abs, sq_abs, nsmul_eq_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Summary properties of `\label{alg:ortho_random}` (`ms.tex:303`): `dirMatrix = D`,
`‖ε‖ / ‖D‖ = √N * h`, `condNumber D = 1`, and `ReqBoundedCond D 1`. -/
theorem orthoRandom_props {D : Matrix (Fin d) (Fin N) ℝ} (hN : 0 < N)
    (hD : IsOrthonormalCols D) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    dirMatrix (orthoRandomY x h D) (orthoRandomZ x N) = D ∧
      ‖errorVector (orthoRandomY x h D) (orthoRandomZ x N) x‖ / ‖D‖ = Real.sqrt N * h ∧
      condNumber D = 1 ∧ ReqBoundedCond D 1 := by
  refine ⟨dirMatrix_orthoRandom hD x hh, ?_, condNumber_of_isOrthonormalCols hN hD,
    reqBoundedCond_of_isOrthonormalCols hD⟩
  rw [norm_errorVector_orthoRandom hD x hh.le, l2_opNorm_of_isOrthonormalCols hN hD, div_one]

/-- Requirement 1a (`\label{assump:random_projector}`): `P` is an integrable random symmetric
idempotent projector with expectation `(N / d) • 1`. -/
def HasRandomProjectorMean (Ω : Type*) [MeasureSpace Ω] (d N : ℕ)
    (P : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Integrable P ∧ (∀ ω, (P ω).IsSymm ∧ P ω * P ω = P ω) ∧
    ∫ ω, P ω = ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem hasRandomProjectorMean_def (Ω : Type*) [MeasureSpace Ω] (d N : ℕ)
    (P : Ω → Matrix (Fin d) (Fin d) ℝ) :
    HasRandomProjectorMean Ω d N P =
      (Integrable P ∧ (∀ ω, (P ω).IsSymm ∧ P ω * P ω = P ω) ∧
        ∫ ω, P ω = ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp, grind =]
theorem hasRandomProjectorMean_iff {Ω : Type*} [MeasureSpace Ω] {d N : ℕ}
    {P : Ω → Matrix (Fin d) (Fin d) ℝ} :
    HasRandomProjectorMean Ω d N P ↔
      Integrable P ∧ (∀ ω, (P ω).IsSymm ∧ P ω * P ω = P ω) ∧
        ∫ ω, P ω = ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

private lemma norm_toEuclideanLin_sq_eq_inner {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQsymm : Q.IsSymm) (hQid : Q * Q = Q) (u : EuclideanSpace ℝ (Fin d)) :
    ‖Q.toEuclideanLin u‖ ^ 2 = ⟪u, Q.toEuclideanLin u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply,
    hQsymm.eq, hQid]

private lemma norm_toEuclideanLin_le_of_isSymm_idemp {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQsymm : Q.IsSymm) (hQid : Q * Q = Q) (u : EuclideanSpace ℝ (Fin d)) :
    ‖Q.toEuclideanLin u‖ ≤ ‖u‖ := by
  have hsq : ‖Q.toEuclideanLin u‖ ^ 2 ≤ ‖Q.toEuclideanLin u‖ * ‖u‖ := by
    rw [norm_toEuclideanLin_sq_eq_inner hQsymm hQid u, real_inner_comm]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖Q.toEuclideanLin u‖ = 0
  · rw [h0]; exact norm_nonneg u
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private def matrixApplyLM (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun M := M.toEuclideanLin u
  map_add' M₁ M₂ := by ext i; simp [Matrix.toLpLin_apply]
  map_smul' r M := by ext i; simp [Matrix.toLpLin_apply]

private def matrixApplyCLM (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ⟨matrixApplyLM u, LinearMap.continuous_of_finiteDimensional (matrixApplyLM u)⟩

private def matrixQuadCLM (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := (innerSL ℝ v).comp (matrixApplyCLM u)

private lemma matrixQuadCLM_apply (u v : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) : matrixQuadCLM u v M = ⟪v, M.toEuclideanLin u⟫_ℝ := rfl

/-- First random-projector moment (`missingproofs.tex:307`):
`∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 2 = (N / d) * ‖u‖ ^ 2`. -/
theorem integral_norm_proj_sq {Ω : Type*} [MeasureSpace Ω]
    {P : Ω → Matrix (Fin d) (Fin d) ℝ} (hP : HasRandomProjectorMean Ω d N P)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 2 = ((N : ℝ) / d) * ‖u‖ ^ 2 := by
  have heq : (fun ω ↦ ‖(P ω).toEuclideanLin u‖ ^ 2) = fun ω ↦ matrixQuadCLM u u (P ω) :=
    funext fun ω ↦ norm_toEuclideanLin_sq_eq_inner (hP.2.1 ω).1 (hP.2.1 ω).2 u
  rw [heq, (matrixQuadCLM u u).integral_comp_comm hP.1, hP.2.2, matrixQuadCLM_apply, map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

section ProbMoments

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
  {P : Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma integrable_norm_proj_pow (hP : HasRandomProjectorMean Ω d N P)
    (u : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Integrable (fun ω ↦ ‖(P ω).toEuclideanLin u‖ ^ m) volume := by
  have hae := (matrixApplyCLM u).continuous.comp_aestronglyMeasurable hP.1.aestronglyMeasurable
  refine Integrable.of_bound ((continuous_norm.pow m).comp_aestronglyMeasurable hae) (‖u‖ ^ m)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_toEuclideanLin_le_of_isSymm_idemp (hP.2.1 ω).1 (hP.2.1 ω).2 u) m

/-- Second random-projector moment (`missingproofs.tex:308`, corrected RHS `‖u‖ ^ 3`):
`∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 3 ≤ (N / d) * ‖u‖ ^ 3`. -/
theorem integral_norm_proj_cube_le (hP : HasRandomProjectorMean Ω d N P)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 3 ≤ ((N : ℝ) / d) * ‖u‖ ^ 3 := by
  have hmono : ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 3 ≤
      ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 2 * ‖u‖ := by
    refine integral_mono (integrable_norm_proj_pow hP u 3)
      ((integrable_norm_proj_pow hP u 2).mul_const _) fun ω ↦ ?_
    have hle := norm_toEuclideanLin_le_of_isSymm_idemp (hP.2.1 ω).1 (hP.2.1 ω).2 u
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hle (sq_nonneg ‖(P ω).toEuclideanLin u‖)
  calc ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 3 ≤ ∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 2 * ‖u‖ := hmono
    _ = (∫ ω, ‖(P ω).toEuclideanLin u‖ ^ 2) * ‖u‖ := integral_mul_const _ _
    _ = ((N : ℝ) / d) * ‖u‖ ^ 3 := by rw [integral_norm_proj_sq hP u]; ring

/-- Third random-projector moment (`missingproofs.tex:309`): quadratic form expectation bound
with variance term `(N * (d - N) / d ^ 2) * ‖A‖ * ‖u‖ ^ 2`. -/
theorem integral_inner_proj_hessian_proj_le (hP : HasRandomProjectorMean Ω d N P)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪(P ω).toEuclideanLin u, A.toEuclideanLin ((P ω).toEuclideanLin u)⟫_ℝ ≤
      ((N : ℝ) / d) ^ 2 * ⟪u, A.toEuclideanLin u⟫_ℝ +
        ((N : ℝ) * ((d : ℝ) - N) / d ^ 2) * ‖A‖ * ‖u‖ ^ 2 := by
  let c : ℝ := (N : ℝ) / d
  let Δ : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ P ω - c • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hΔ_int : Integrable Δ volume := hP.1.sub (integrable_const _)
  have hΔ_mean : ∫ ω, Δ ω = 0 := by
    rw [integral_sub hP.1 (integrable_const _), integral_const, probReal_univ, one_smul, hP.2.2,
      sub_self]
  let w : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (Δ ω).toEuclideanLin u
  have hw_eq : ∀ ω, (P ω).toEuclideanLin u = c • u + w ω := fun ω ↦ by
    dsimp only [w, Δ]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      add_sub_cancel]
  have hw_ae : AEStronglyMeasurable w volume :=
    (matrixApplyCLM u).continuous.comp_aestronglyMeasurable hΔ_int.aestronglyMeasurable
  have hw_bound : ∀ ω, ‖w ω‖ ≤ (1 + |c|) * ‖u‖ := fun ω ↦ by
    rw [show w ω = (P ω).toEuclideanLin u - c • u by rw [hw_eq ω]; abel]
    calc ‖(P ω).toEuclideanLin u - c • u‖ ≤ ‖(P ω).toEuclideanLin u‖ + ‖c • u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + |c| * ‖u‖ := add_le_add
        (norm_toEuclideanLin_le_of_isSymm_idemp (hP.2.1 ω).1 (hP.2.1 ω).2 u)
        (by rw [norm_smul, Real.norm_eq_abs])
      _ = (1 + |c|) * ‖u‖ := by ring
  let t0 : ℝ := ⟪c • u, A.toEuclideanLin (c • u)⟫_ℝ
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (innerSL ℝ (c • u)).comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (matrixApplyCLM u)) +
      (innerSL ℝ (A.toEuclideanLin (c • u))).comp (matrixApplyCLM u)
  let t3 : Ω → ℝ := fun ω ↦ ⟪w ω, A.toEuclideanLin (w ω)⟫_ℝ
  have ht3_bound : ∀ ω, |t3 ω| ≤ ‖A‖ * ‖w ω‖ ^ 2 := fun ω ↦ by
    calc |t3 ω| ≤ ‖w ω‖ * ‖A.toEuclideanLin (w ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w ω‖ * (‖A‖ * ‖w ω‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A (w ω)) (norm_nonneg _)
      _ = ‖A‖ * ‖w ω‖ ^ 2 := by ring
  have ht3_int : Integrable t3 volume := by
    have ht3_ae : AEStronglyMeasurable t3 volume := continuous_inner.comp_aestronglyMeasurable
      (hw_ae.prodMk ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp_aestronglyMeasurable hw_ae))
    refine Integrable.of_bound ht3_ae (‖A‖ * ((1 + |c|) * ‖u‖) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (ht3_bound ω).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw_bound ω) 2) (norm_nonneg _))
  have hexp : ∀ ω, ⟪(P ω).toEuclideanLin u, A.toEuclideanLin ((P ω).toEuclideanLin u)⟫_ℝ =
      (t0 + t3 ω) + L (Δ ω) := fun ω ↦ by
    have hL : L (Δ ω) = ⟪c • u, A.toEuclideanLin (w ω)⟫_ℝ + ⟪w ω, A.toEuclideanLin (c • u)⟫_ℝ := by
      change ⟪c • u, A.toEuclideanLin (w ω)⟫_ℝ + ⟪A.toEuclideanLin (c • u), w ω⟫_ℝ = _
      rw [real_inner_comm (A.toEuclideanLin (c • u)) (w ω)]
    rw [hw_eq ω, map_add, inner_add_left, inner_add_right, inner_add_right, hL]; ring
  have hL_int : Integrable (fun ω ↦ L (Δ ω)) volume := L.integrable_comp hΔ_int
  have hL_zero : ∫ ω, L (Δ ω) = 0 := by rw [L.integral_comp_comm hΔ_int, hΔ_mean, map_zero]
  have hw2_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) volume := by
    refine Integrable.of_bound ((continuous_norm.pow 2).comp_aestronglyMeasurable hw_ae)
      (((1 + |c|) * ‖u‖) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw_bound ω) 2
  have ht3_le : ∫ ω, t3 ω ≤ ‖A‖ * ∫ ω, ‖w ω‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono ht3_int (hw2_int.const_mul ‖A‖) fun ω ↦
      (le_abs_self (t3 ω)).trans (ht3_bound ω)
  have hw2_eval : ∫ ω, ‖w ω‖ ^ 2 = (c - c ^ 2) * ‖u‖ ^ 2 := by
    have hsq : ∀ ω, ‖w ω‖ ^ 2 = (‖(P ω).toEuclideanLin u‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2) -
        2 * c * ⟪(P ω).toEuclideanLin u, u⟫_ℝ := fun ω ↦ by
      rw [show w ω = (P ω).toEuclideanLin u - c • u by rw [hw_eq ω]; abel, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hp_lin_int : Integrable (fun ω ↦ 2 * c * ⟪(P ω).toEuclideanLin u, u⟫_ℝ) volume := by
      simpa [matrixQuadCLM_apply, real_inner_comm] using
        ((matrixQuadCLM u u).integrable_comp hP.1).const_mul (2 * c)
    have hp_lin_eval : ∫ ω, 2 * c * ⟪(P ω).toEuclideanLin u, u⟫_ℝ = 2 * c ^ 2 * ‖u‖ ^ 2 := by
      have heq_in : (fun ω ↦ ⟪(P ω).toEuclideanLin u, u⟫_ℝ) = fun ω ↦ matrixQuadCLM u u (P ω) :=
        funext fun ω ↦ real_inner_comm _ _
      rw [integral_const_mul, heq_in, (matrixQuadCLM u u).integral_comp_comm hP.1, hP.2.2,
        matrixQuadCLM_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hadd_int : Integrable (fun ω ↦ ‖(P ω).toEuclideanLin u‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2) volume :=
      (integrable_norm_proj_pow hP u 2).add (integrable_const _)
    simp_rw [hsq]
    rw [integral_sub hadd_int hp_lin_int,
      integral_add (integrable_norm_proj_pow hP u 2) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_norm_proj_sq hP u, hp_lin_eval]; ring
  have hc_id : c - c ^ 2 = (N : ℝ) * ((d : ℝ) - N) / d ^ 2 := by
    by_cases hd0 : (d : ℝ) = 0
    · simp [c, hd0]
    · dsimp only [c]; field_simp [hd0]
  have ht0_eq : t0 = c ^ 2 * ⟪u, A.toEuclideanLin u⟫_ℝ := by
    simp only [t0, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  calc ∫ ω, ⟪(P ω).toEuclideanLin u, A.toEuclideanLin ((P ω).toEuclideanLin u)⟫_ℝ
      = ∫ ω, (t0 + t3 ω) + L (Δ ω) := by simp_rw [hexp]
    _ = (∫ ω, t0 + t3 ω) + ∫ ω, L (Δ ω) :=
        integral_add ((integrable_const t0).add ht3_int) hL_int
    _ = t0 + ∫ ω, t3 ω := by
        rw [integral_add (integrable_const t0) ht3_int, integral_const, probReal_univ, smul_eq_mul,
          one_mul, hL_zero, add_zero]
    _ ≤ c ^ 2 * ⟪u, A.toEuclideanLin u⟫_ℝ + ‖A‖ * ((c - c ^ 2) * ‖u‖ ^ 2) := by
        rw [ht0_eq, ← hw2_eval]; exact add_le_add le_rfl ht3_le
    _ = ((N : ℝ) / d) ^ 2 * ⟪u, A.toEuclideanLin u⟫_ℝ +
          ((N : ℝ) * ((d : ℝ) - N) / d ^ 2) * ‖A‖ * ‖u‖ ^ 2 := by
        rw [hc_id]; dsimp only [c]; ring

end ProbMoments

end RandomProjector

section UniformCoordWitness

/-- Single-column matrix consisting of the `ω`-th standard basis vector in `ℝ^d`. -/
def coordDirMatrix {d : ℕ} (ω : Fin d) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = ω then 1 else 0

theorem coordDirMatrix_def {d : ℕ} (ω : Fin d) :
    coordDirMatrix ω = Matrix.of fun i _ ↦ if i = ω then 1 else 0 := rfl

/-- Each coordinate basis matrix `coordDirMatrix ω` has orthonormal columns. -/
theorem isOrthonormalCols_coordDirMatrix {d : ℕ} (ω : Fin d) :
    IsOrthonormalCols (coordDirMatrix ω) := by
  rw [isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
  simp [coordDirMatrix_def, Matrix.mul_apply]

/-- Uniform measure `(d : ℝ≥0∞)⁻¹ • Measure.count` on `Fin d`. -/
def uniformFinMeasure (d : ℕ) : Measure (Fin d) := (d : ℝ≥0∞)⁻¹ • Measure.count

/-- `MeasureSpace (Fin d)` equipped with the uniform probability measure `uniformFinMeasure d`. -/
@[instance_reducible]
def uniformFinMeasureSpace (d : ℕ) : MeasureSpace (Fin d) := ⟨uniformFinMeasure d⟩

/-- When `0 < d`, `uniformFinMeasure d` is a probability measure on `Fin d`. -/
theorem isProbabilityMeasure_uniformFinMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformFinMeasure d) := by
  refine ⟨?_⟩
  have hne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have htop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe,
    ENNReal.inv_mul_cancel hne htop]

section UniformCoordSpace

/-- Local uniform `MeasureSpace` instance on `Fin d`. -/
local instance instUniformFinMeasureSpace (d : ℕ) : MeasureSpace (Fin d) :=
  uniformFinMeasureSpace d

theorem isProbabilityMeasure_uniformFin {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (volume : Measure (Fin d)) :=
  isProbabilityMeasure_uniformFinMeasure hd

/-- Concrete probability-space witness for `HasRandomProjectorMean` with `N = 1`: uniform random
coordinate directions `coordDirMatrix ω` on `Fin d` (`0 < d`). -/
theorem hasRandomProjectorMean_coordDirMatrix {d : ℕ} (hd : 0 < d) :
    HasRandomProjectorMean (Fin d) d 1 (fun ω ↦ gramProj (coordDirMatrix ω)) := by
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d)) := isProbabilityMeasure_uniformFin hd
  have hint : Integrable (fun ω : Fin d ↦ gramProj (coordDirMatrix ω)) volume := by
    have : IsFiniteMeasure (volume : Measure (Fin d)) := inferInstance
    exact Integrable.of_finite
  refine ⟨hint, fun ω ↦ ⟨isSymm_gramProj _,
    gramProj_mul_self (isUnit_transpose_mul_self (isOrthonormalCols_coordDirMatrix ω))⟩, ?_⟩
  have hvol : (volume : Measure (Fin d)) = (d : ℝ≥0∞)⁻¹ • Measure.count := rfl
  rw [hvol, integral_smul_measure, MeasureTheory.integral_count]
  have hsum : (∑ ω : Fin d, gramProj (coordDirMatrix ω)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have hgram : ∀ ω : Fin d,
        gramProj (coordDirMatrix ω) i j = if ω = i ∧ ω = j then 1 else 0 := fun ω ↦ by
      rw [gramProj_eq_mul_transpose (isOrthonormalCols_coordDirMatrix ω)]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, coordDirMatrix_def,
        Matrix.of_apply]
      by_cases hi : i = ω <;> by_cases hj : j = ω <;> simp [hi, hj, eq_comm]
    simp_rw [Matrix.sum_apply, hgram]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, fun ω ↦ show ¬(ω = i ∧ ω = j) from fun ⟨h1, h2⟩ ↦ hij (h1 ▸ h2)]
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_one, one_div]

/-- Non-vacuity check in dimension `d = 2`: `coordDirMatrix` satisfies `IsOrthonormalCols`
everywhere and `HasRandomProjectorMean` with `N = 1`. -/
theorem coordDirMatrix_two_witness :
    IsProbabilityMeasure (volume : Measure (Fin 2)) ∧
      (∀ ω : Fin 2, IsOrthonormalCols (coordDirMatrix ω)) ∧
      HasRandomProjectorMean (Fin 2) 2 1 (fun ω ↦ gramProj (coordDirMatrix ω)) :=
  ⟨isProbabilityMeasure_uniformFin (by norm_num), isOrthonormalCols_coordDirMatrix,
    hasRandomProjectorMean_coordDirMatrix (by norm_num)⟩

end UniformCoordSpace

end UniformCoordWitness

section InitialSmoothness

variable {d : ℕ}

/-- Initial finite-difference Lipschitz Hessian estimator `M₀` (`\label{eq:m0}` in
`numerics.tex:40`). -/
def initialSmoothnessEst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (h τ : ℝ) : ℝ :=
  (2 / ‖(τ * h) • gradient f x₀‖ ^ 2) *
    ‖gradient f (x₀ + (τ * h) • gradient f x₀) - gradient f x₀ -
      τ • (gradient f (x₀ + h • gradient f x₀) - gradient f x₀)‖

theorem initialSmoothnessEst_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (h τ : ℝ) :
    initialSmoothnessEst f x₀ h τ =
      (2 / ‖(τ * h) • gradient f x₀‖ ^ 2) *
        ‖gradient f (x₀ + (τ * h) • gradient f x₀) - gradient f x₀ -
          τ • (gradient f (x₀ + h • gradient f x₀) - gradient f x₀)‖ := rfl

theorem initialSmoothnessEst_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (h τ : ℝ) : 0 ≤ initialSmoothnessEst f x₀ h τ := by
  rw [initialSmoothnessEst_def]; positivity

/-- Upper bound `M₀ ≤ L * (1 + |τ|⁻¹)` for `initialSmoothnessEst` when `f` has `L`-Lipschitz
Hessian, `h ≠ 0`, `τ ≠ 0`, and `gradient f x₀ ≠ 0`. -/
theorem initialSmoothnessEst_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (x₀ : EuclideanSpace ℝ (Fin d)) {h τ : ℝ}
    (hh : h ≠ 0) (hτ : τ ≠ 0) (hg : gradient f x₀ ≠ 0) :
    initialSmoothnessEst f x₀ h τ ≤ L * (1 + |τ|⁻¹) := by
  set g₀ := gradient f x₀; set sh := h • g₀; set sτh := (τ * h) • g₀
  have hsτh_eq : sτh = τ • sh := by simp [sτh, sh, smul_smul]
  have h1 := hf.norm_gradient_sub_sub_hessian_le x₀ (x₀ + sτh)
  have h2 := hf.norm_gradient_sub_sub_hessian_le x₀ (x₀ + sh)
  rw [add_sub_cancel_left] at h1 h2
  have hdecomp : gradient f (x₀ + sτh) - g₀ - τ • (gradient f (x₀ + sh) - g₀) =
      (gradient f (x₀ + sτh) - g₀ - TauCeti.hessianOperator f x₀ sτh) -
        τ • (gradient f (x₀ + sh) - g₀ - TauCeti.hessianOperator f x₀ sh) := by
    have hlin : TauCeti.hessianOperator f x₀ sτh = τ • TauCeti.hessianOperator f x₀ sh := by
      rw [hsτh_eq, map_smul]
    rw [hlin]; module
  have hdiff_bound :
      ‖gradient f (x₀ + sτh) - g₀ - τ • (gradient f (x₀ + sh) - g₀)‖ ≤
        L / 2 * ‖sτh‖ ^ 2 + |τ| * (L / 2 * ‖sh‖ ^ 2) := by
    rw [hdecomp]
    calc ‖(gradient f (x₀ + sτh) - g₀ - TauCeti.hessianOperator f x₀ sτh) -
            τ • (gradient f (x₀ + sh) - g₀ - TauCeti.hessianOperator f x₀ sh)‖
        ≤ ‖gradient f (x₀ + sτh) - g₀ - TauCeti.hessianOperator f x₀ sτh‖ +
            ‖τ • (gradient f (x₀ + sh) - g₀ - TauCeti.hessianOperator f x₀ sh)‖ :=
          norm_sub_le _ _
      _ = ‖gradient f (x₀ + sτh) - g₀ - TauCeti.hessianOperator f x₀ sτh‖ +
            |τ| * ‖gradient f (x₀ + sh) - g₀ - TauCeti.hessianOperator f x₀ sh‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ L / 2 * ‖sτh‖ ^ 2 + |τ| * (L / 2 * ‖sh‖ ^ 2) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg τ))
  have hsτh_sq_eq : ‖sτh‖ ^ 2 = |τ| ^ 2 * ‖sh‖ ^ 2 := by
    rw [hsτh_eq, norm_smul, Real.norm_eq_abs, mul_pow]
  have hτ_abs_ne : |τ| ≠ 0 := abs_ne_zero.mpr hτ
  have hsh_ne : ‖sh‖ ≠ 0 := by simp [sh, norm_smul, hh, hg]
  rw [initialSmoothnessEst_def]
  calc (2 / ‖sτh‖ ^ 2) * ‖gradient f (x₀ + sτh) - g₀ - τ • (gradient f (x₀ + sh) - g₀)‖
      ≤ (2 / ‖sτh‖ ^ 2) * (L / 2 * ‖sτh‖ ^ 2 + |τ| * (L / 2 * ‖sh‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
    _ = L * (1 + |τ|⁻¹) := by rw [hsτh_sq_eq]; field_simp [hτ_abs_ne, hsh_ne]

end InitialSmoothness

section FullMemoryCase

variable {d : ℕ}

/-- Full-memory Special Case (c) (`ms.tex:485`): when `N = d` and `D` is invertible, `gramProj D`
equals the identity matrix `1`. -/
theorem gramProj_eq_one_of_isUnit {D : Matrix (Fin d) (Fin d) ℝ} (hD : IsUnit D) :
    gramProj D = 1 := by
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hDDdet : IsUnit (Dᵀ * D).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hDdet.mul hDdet
  have hleft : (Dᵀ * D)⁻¹ * Dᵀ = D⁻¹ := by
    calc (Dᵀ * D)⁻¹ * Dᵀ
        = (Dᵀ * D)⁻¹ * (Dᵀ * (D * D⁻¹)) := by rw [Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one]
      _ = ((Dᵀ * D)⁻¹ * (Dᵀ * D)) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ := by rw [Matrix.nonsing_inv_mul _ hDDdet, Matrix.one_mul]
  rw [gramProj_def, Matrix.mul_assoc, hleft, Matrix.mul_nonsing_inv D hDdet]

/-- In the full-memory regime (`N = d`, `IsUnit D`), `ReqProjectorGrad f D x` holds
unconditionally for every objective `f` and point `x`. -/
theorem reqProjectorGrad_of_isUnit (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : IsUnit D) (x : EuclideanSpace ℝ (Fin d)) :
    ReqProjectorGrad f D x := by
  rw [reqProjectorGrad_iff, gramProj_eq_one_of_isUnit hD, toEuclideanLin_one_apply]

/-- In the full-memory regime (`IsUnit D`), out-of-subspace projections `(1 - gramProj D) * A`
and `A - gramProj D * A * gramProj D` vanish identically for every `A`. -/
theorem one_sub_gramProj_mul_eq_zero_of_isUnit {D : Matrix (Fin d) (Fin d) ℝ} (hD : IsUnit D)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (1 - gramProj D) * A = 0 ∧ A - gramProj D * A * gramProj D = 0 := by
  rw [gramProj_eq_one_of_isUnit hD]
  simp

/-- Special Case (a) (`ms.tex:479-483`, `\label{sec:special_cases}`): as the finite-difference
step `h → 0⁺` along unit directions `u i` (`‖u i‖ = 1`), the secant column
`gradDiffCol f (fun j ↦ z j + h • u j) z i` converges to `TauCeti.hessianOperator f (z i) (u i)`. -/
theorem tendsto_gradDiffCol_hessian {N : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (z u : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (hu : ‖u i‖ = 1) :
    Filter.Tendsto (fun h : ℝ ↦ gradDiffCol f (fun j ↦ z j + h • u j) z i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.hessianOperator f (z i) (u i))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : {h : ℝ | (L / 2) * h < ε} ∈ nhds (0 : ℝ) :=
    ((continuous_id.const_mul (L / 2)).tendsto' 0 0 (mul_zero _)).eventually (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hmem] with h hh hLh
  have hh_pos : 0 < h := hh
  have hdiff : (z i + h • u i) - z i = h • u i := add_sub_cancel_left _ _
  have hnorm : ‖(z i + h • u i) - z i‖ = h := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hh_pos.le, hu, mul_one]
  have hcol : gradDiffCol f (fun j ↦ z j + h • u j) z i - TauCeti.hessianOperator f (z i) (u i) =
      h⁻¹ • (gradient f (z i + h • u i) - gradient f (z i) -
        TauCeti.hessianOperator f (z i) (h • u i)) := by
    rw [gradDiffCol_def, hnorm, map_smul, smul_sub, smul_sub, inv_smul_smul₀ hh_pos.ne']
    module
  rw [dist_eq_norm, hcol, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  have hsec := hf.norm_gradient_sub_sub_hessian_le (z i) (z i + h • u i)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hh_pos.le, hu, mul_one] at hsec
  calc h⁻¹ * ‖gradient f (z i + h • u i) - gradient f (z i) -
          TauCeti.hessianOperator f (z i) (h • u i)‖
      ≤ h⁻¹ * (L / 2 * h ^ 2) := mul_le_mul_of_nonneg_left hsec (inv_nonneg.mpr hh_pos.le)
    _ = (L / 2) * h := by field_simp [hh_pos.ne']
    _ < ε := hLh

end FullMemoryCase

end Papers.arxiv_2305_19179
