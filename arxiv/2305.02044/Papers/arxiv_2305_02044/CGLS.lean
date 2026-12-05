module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Papež, Petr Tichý, "Estimating the
   error in CG-like algorithms for least-squares and least-norm problems", arXiv:2305.02044,
   https://arxiv.org/abs/2305.02044. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NormalConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Interval

/-!
# Error Estimation in the CGLS Algorithm for Linear Least-Squares Problems

Formalization of Section 2.1–2.2 (`\label{sec:LSQR_CGLS}`) and the relative error identity of
Section 6 of Papež and Tichý (`arXiv:2305.02044`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Least-squares error decomposition and singular-value bound (`Section 2.1`)**:
   Pythagorean splitting `‖A (x - x_k)‖ ^ 2 = ‖r_k‖ ^ 2 - ‖r‖ ^ 2` where
   `r = b - (A * A⁺) b` is the minimum-norm least-squares residual and `r_k = b - A x_k`,
   together with the Euclidean 2-norm bound `‖x - x_k‖ ≤ (1 / σ) * ‖A (x - x_k)‖` from a
   lower bound `σ > 0` on the smallest singular value of `A`.
2. **Algorithm CGLS (`\label{alg:cgls}`) and equivalence with `normalCGIter`**:
   State tuple `CGLSState m n`, step scalars `cglsStepGamma` and `cglsStepDelta`, state update
   `cglsInit`, `cglsStep`, `cglsIter`, the Hestenes–Stiefel lower-bound estimator
   `cglsEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k, γ_j * ‖s_j‖ ^ 2`, and exact state-by-state
   equivalence with `A.toEuclideanLin.toContinuousLinearMap.normalCGIter`.
3. **Hestenes–Stiefel energy-norm error identities (`Section 2.2`)**:
   The single-step algebraic identity (`\label{eqn:LSQR_HS}`), normal-residual error identity
   `s_{k+1} = Aᵀ A (x - x_{k+1})` (`\label{eqn:rel1}`), local-orthogonality step expansion,
   exact-arithmetic orthogonality `⟪p_j, s_{j+1}⟫_ℝ = 0` (`\label{eqn:rel2}`), telescoping
   decomposition `‖A (x - x_ℓ)‖ ^ 2 = cglsEstimate A b x₀ ℓ k + ‖A (x - x_{k+1})‖ ^ 2`, lower
   bound `cglsEstimate A b x₀ ℓ k ≤ ‖A (x - x_ℓ)‖ ^ 2`, and the `x₀ = 0` relative energy-error
   identity.

## Main declarations

* `CGLSState`, `CGLSState.toNormalCGState`, `cglsStepGamma`, `cglsStepDelta`, `cglsInit`,
  `cglsStep`, `cglsIter`, `cglsEstimate`.
* `norm_toEuclideanLin_sub_sq_eq_residual_sq_sub`,
  `norm_sub_le_inv_sigma_mul_norm_toEuclideanLin`.
* `toEuclideanCLM_adjoint_eq_transpose`, `cglsIter_eq_normalCGIter_state`,
  `cglsIter_eq_normalCGIter`, `cglsIter_stepGamma_eq_stepAlpha`.
* `norm_toEuclideanLin_sub_sq_sub_succ`, `transpose_toEuclideanLin_residual_eq`,
  `norm_toEuclideanLin_sub_sq_sub_succ_of_step`, `cglsIter_inner_p_succ_s`,
  `cglsIter_norm_toEuclideanLin_sub_sq_sub_succ`, `cglsIter_hestenes_stiefel_telescoping`,
  `cglsEstimate_le_norm_toEuclideanLin_sub_sq`, `cglsIter_hestenes_stiefel_zero_init`,
  `cglsIter_rel_energy_error_eq`.

## Source correspondence

* `main.tex`:
  - Section 2.1 (`lines 331–352`): `norm_toEuclideanLin_sub_sq_eq_residual_sq_sub`,
    `inner_min_residual_sub_residual_eq_zero`,
    `norm_toEuclideanLin_sub_sq_eq_of_toEuclideanLin_eq`,
    `norm_sub_le_inv_sigma_mul_norm_toEuclideanLin`.
  - Algorithm CGLS (`\label{alg:cgls}`, `lines 261–286`): `CGLSState`, `cglsStepGamma`,
    `cglsStepDelta`, `cglsInit`, `cglsStep`, `cglsIter`, `cglsIter_eq_normalCGIter`.
  - Section 2.2 (`\label{eqn:LSQR_HS}`, `\label{eqn:rel1}`, `\label{eqn:rel2}`,
    `lines 356–384`) and Section 6 (`line 1609`): `norm_toEuclideanLin_sub_sq_sub_succ`,
    `transpose_toEuclideanLin_residual_eq`, `norm_toEuclideanLin_sub_sq_sub_succ_of_step`,
    `cglsIter_inner_p_succ_s`, `cglsIter_hestenes_stiefel_telescoping`,
    `cglsEstimate_le_norm_toEuclideanLin_sub_sq`, `cglsIter_hestenes_stiefel_zero_init`,
    `cglsIter_rel_energy_error_eq`.
-/

public section

noncomputable section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2305_02044

/-! ### Section 2.1: Least-Squares Error Decomposition and Singular-Value Bound -/

section LeastSquaresDecomposition

/-- Orthogonality of the minimum-norm least-squares residual `r = b - (A * A⁺) b` to the
residual difference `r_k - r` for any `x_k : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_min_residual_sub_residual_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_k : EuclideanSpace ℝ (Fin n)) :
    let r := b - (A * A.pinv).toEuclideanLin b
    let r_k := b - A.toEuclideanLin x_k
    ⟪r, r_k - r⟫_ℝ = 0 := by
  intro r r_k
  have hr : r = (1 - A * A.pinv).toEuclideanLin b := by
    simp [r, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hdiff : r_k - r = A.toEuclideanLin (A.pinv.toEuclideanLin b - x_k) := by
    simp [r, r_k, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hA : (1 - A * A.pinv)ᴴ * A = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (Matrix.isHermitian_mul_pinv A).eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  rw [show r_k - r = A.toEuclideanLin (A.pinv.toEuclideanLin b - x_k) from hdiff,
    show r = (1 - A * A.pinv).toEuclideanLin b from hr,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  change ⟪b, (Matrix.toLpLin 2 2 ((1 - A * A.pinv)ᴴ * A)) (A.pinv.toEuclideanLin b - x_k)⟫_ℝ = 0
  rw [hA, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- **Pythagorean residual-error decomposition (`Section 2.1`, eq. (10)).** For any least-squares
solution `x` of `min_z ‖b - A z‖` and any vector `x_k`, letting `r = b - (A * A⁺) b` and
`r_k = b - A x_k`, we have `‖A (x - x_k)‖ ^ 2 = ‖r_k‖ ^ 2 - ‖r‖ ^ 2`. -/
theorem norm_toEuclideanLin_sub_sq_eq_residual_sq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    let r := b - (A * A.pinv).toEuclideanLin b
    let r_k := b - A.toEuclideanLin x_k
    ‖A.toEuclideanLin (x - x_k)‖ ^ 2 = ‖r_k‖ ^ 2 - ‖r‖ ^ 2 := by
  intro r r_k
  have hAx : A.toEuclideanLin x = A.toEuclideanLin (A.pinv.toEuclideanLin b) := by
    rw [A.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have herr : ‖A.toEuclideanLin (x - x_k)‖ ^ 2 =
      ‖A.toEuclideanLin (x_k - A.pinv.toEuclideanLin b)‖ ^ 2 := by
    rw [map_sub, hAx, ← map_sub, ← neg_sub, map_neg, norm_neg]
  have hr : ‖r‖ ^ 2 = ‖(1 - A * A.pinv).toEuclideanLin b‖ ^ 2 := by
    congr 1; simp [r, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hrk : ‖r_k‖ ^ 2 = ‖A.toEuclideanLin x_k - b‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [herr, hr, hrk, A.norm_toEuclideanLin_sub_sq_eq_pinv b x_k, add_sub_cancel_right]

/-- Compatible-system specialization: when `A x = b`, the `Aᵀ A`-energy error norm squared equals
the squared residual norm `‖b - A x_k‖ ^ 2`. -/
theorem norm_toEuclideanLin_sub_sq_eq_of_toEuclideanLin_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hb : A.toEuclideanLin x = b) (x_k : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin (x - x_k)‖ ^ 2 = ‖b - A.toEuclideanLin x_k‖ ^ 2 := by
  rw [map_sub, hb]

/-- **Singular-value 2-norm error bound (`Section 2.1`).** If `σ > 0` bounds the smallest singular
value of `A` from below (`σ * ‖z‖ ≤ ‖A z‖` for all `z`), then `‖x - x_k‖ ≤ (1 / σ) * ‖A (x - x_k)‖`.
-/
theorem norm_sub_le_inv_sigma_mul_norm_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : ∀ z : EuclideanSpace ℝ (Fin n), σ * ‖z‖ ≤ ‖A.toEuclideanLin z‖)
    (x x_k : EuclideanSpace ℝ (Fin n)) :
    ‖x - x_k‖ ≤ (1 / σ) * ‖A.toEuclideanLin (x - x_k)‖ := by
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' hσ_pos).mpr (hσ (x - x_k))

end LeastSquaresDecomposition

/-! ### Algorithm CGLS (`\label{alg:cgls}`) and Bridge to `normalCGIter` -/

section AlgorithmCGLS

/-- Iteration state `(x_k, r_k, s_k, p_k)` of Algorithm CGLS (`\label{alg:cgls}`). -/
@[ext]
structure CGLSState (m n : ℕ) where
  /-- Current approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k = b - A x_k ∈ ℝ^m`. -/
  r : EuclideanSpace ℝ (Fin m)
  /-- Current normal-equation residual `s_k = Aᵀ r_k ∈ ℝ^n`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Current conjugate search direction `p_k ∈ ℝ^n`. -/
  p : EuclideanSpace ℝ (Fin n)

/-- Embed a `CGLSState m n` into `NormalCGState` over real Euclidean spaces. -/
def CGLSState.toNormalCGState {m n : ℕ} (st : CGLSState m n) :
    NormalCGState (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  ⟨st.x, st.r, st.s, st.p⟩

/-- Definitional unfolding of `CGLSState.toNormalCGState`. -/
theorem CGLSState.toNormalCGState_def {m n : ℕ} (st : CGLSState m n) :
    st.toNormalCGState = ⟨st.x, st.r, st.s, st.p⟩ := by rw [CGLSState.toNormalCGState]

/-- Evaluation of `CGLSState.toNormalCGState`. -/
@[simp, grind =] theorem CGLSState.toNormalCGState_apply {m n : ℕ} (st : CGLSState m n) :
    st.toNormalCGState = ⟨st.x, st.r, st.s, st.p⟩ := by rw [CGLSState.toNormalCGState]

/-- CGLS step size `γ_k = ‖s_k‖ ^ 2 / ‖A p_k‖ ^ 2` (line 6 of Algorithm CGLS). -/
def cglsStepGamma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) : ℝ :=
  ‖st.s‖ ^ 2 / ‖A.toEuclideanLin st.p‖ ^ 2

/-- Definitional formula for `cglsStepGamma`. -/
theorem cglsStepGamma_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) :
    cglsStepGamma A st = ‖st.s‖ ^ 2 / ‖A.toEuclideanLin st.p‖ ^ 2 := by rw [cglsStepGamma]

/-- Simplification rule for `cglsStepGamma`. -/
@[simp, grind =] theorem cglsStepGamma_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : CGLSState m n) :
    cglsStepGamma A st = ‖st.s‖ ^ 2 / ‖A.toEuclideanLin st.p‖ ^ 2 := by rw [cglsStepGamma]

/-- Nonnegativity of `cglsStepGamma`. -/
theorem cglsStepGamma_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) :
    0 ≤ cglsStepGamma A st := by
  rw [cglsStepGamma_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- CGLS direction-update scalar `δ_{k+1} = ‖s_{k+1}‖ ^ 2 / ‖s_k‖ ^ 2` (line 10 of CGLS). -/
def cglsStepDelta {n : ℕ} (s s_next : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖s_next‖ ^ 2 / ‖s‖ ^ 2

/-- Definitional formula for `cglsStepDelta`. -/
theorem cglsStepDelta_def {n : ℕ} (s s_next : EuclideanSpace ℝ (Fin n)) :
    cglsStepDelta s s_next = ‖s_next‖ ^ 2 / ‖s‖ ^ 2 := by rw [cglsStepDelta]

/-- Simplification rule for `cglsStepDelta`. -/
@[simp, grind =] theorem cglsStepDelta_apply {n : ℕ} (s s_next : EuclideanSpace ℝ (Fin n)) :
    cglsStepDelta s s_next = ‖s_next‖ ^ 2 / ‖s‖ ^ 2 := by rw [cglsStepDelta]

/-- Initialization of Algorithm CGLS (`lines 2–3`): `r₀ = b - A x₀`, `s₀ = p₀ = Aᵀ r₀`. -/
def cglsInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : CGLSState m n :=
  let r₀ := b - A.toEuclideanLin x₀
  let s₀ := Aᵀ.toEuclideanLin r₀
  ⟨x₀, r₀, s₀, s₀⟩

/-- Definitional formula for `cglsInit`. -/
theorem cglsInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    cglsInit A b x₀ = ⟨x₀, b - A.toEuclideanLin x₀,
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀),
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)⟩ := by rw [cglsInit]

/-- Simplification rule for `cglsInit`. -/
@[simp, grind =] theorem cglsInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    cglsInit A b x₀ = ⟨x₀, b - A.toEuclideanLin x₀,
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀),
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)⟩ := by rw [cglsInit]

/-- Single iteration of Algorithm CGLS (`lines 5–11`), leaving converged states `st.s = 0` fixed. -/
def cglsStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) : CGLSState m n := by
  classical
  exact if st.s = 0 then st else
    let q := A.toEuclideanLin st.p; let γ := cglsStepGamma A st
    let r' := st.r - γ • q; let s' := Aᵀ.toEuclideanLin r'
    ⟨st.x + γ • st.p, r', s', s' + cglsStepDelta st.s s' • st.p⟩

/-- Definitional characterization of `cglsStep`. -/
theorem cglsStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) :
    (st.s = 0 → cglsStep A st = st) ∧ (st.s ≠ 0 → cglsStep A st =
      let q := A.toEuclideanLin st.p; let γ := cglsStepGamma A st
      let r' := st.r - γ • q; let s' := Aᵀ.toEuclideanLin r'
      ⟨st.x + γ • st.p, r', s', s' + cglsStepDelta st.s s' • st.p⟩) := by
  classical exact ⟨fun hs ↦ by simp [cglsStep, hs], fun hs ↦ by simp [cglsStep, hs]⟩

/-- When `st.s = 0`, `cglsStep` leaves `st` unchanged. -/
@[simp, grind =] theorem cglsStep_eq_self_of_s_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {st : CGLSState m n} (hs : st.s = 0) : cglsStep A st = st := (cglsStep_def A st).1 hs

/-- Unfolding `cglsStep` when `st.s ≠ 0`. -/
theorem cglsStep_of_s_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {st : CGLSState m n} (hs : st.s ≠ 0) :
    cglsStep A st =
      let q := A.toEuclideanLin st.p; let γ := cglsStepGamma A st
      let r' := st.r - γ • q; let s' := Aᵀ.toEuclideanLin r'
      ⟨st.x + γ • st.p, r', s', s' + cglsStepDelta st.s s' • st.p⟩ := (cglsStep_def A st).2 hs

/-- Unconditional iterate update `(cglsStep A st).x = st.x + γ • st.p`. -/
@[simp, grind =] theorem cglsStep_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) :
    (cglsStep A st).x = st.x + cglsStepGamma A st • st.p := by
  by_cases hs : st.s = 0 <;> [simp [hs]; rw [cglsStep_of_s_ne_zero A hs]]

/-- Unconditional residual update `(cglsStep A st).r = st.r - γ • A st.p`. -/
@[simp, grind =] theorem cglsStep_r {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGLSState m n) :
    (cglsStep A st).r = st.r - cglsStepGamma A st • A.toEuclideanLin st.p := by
  by_cases hs : st.s = 0 <;> [simp [hs]; rw [cglsStep_of_s_ne_zero A hs]]

/-- The `k`-th iterate of Algorithm CGLS starting from `x₀`. -/
def cglsIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → CGLSState m n
  | 0 => cglsInit A b x₀
  | k + 1 => cglsStep A (cglsIter A b x₀ k)

/-- Definitional recurrence for `cglsIter`. -/
theorem cglsIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    cglsIter A b x₀ 0 = cglsInit A b x₀ ∧
      ∀ k : ℕ, cglsIter A b x₀ (k + 1) = cglsStep A (cglsIter A b x₀ k) := by
  rw [cglsIter]; exact ⟨rfl, fun k ↦ by rw [cglsIter]⟩

/-- Base case `k = 0` of `cglsIter`. -/
@[simp, grind =] theorem cglsIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    cglsIter A b x₀ 0 = cglsInit A b x₀ := (cglsIter_def A b x₀).1

/-- Step case `k + 1` of `cglsIter`. -/
@[simp, grind =] theorem cglsIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    cglsIter A b x₀ (k + 1) = cglsStep A (cglsIter A b x₀ k) := (cglsIter_def A b x₀).2 k

/-- The CGLS Hestenes–Stiefel lower-bound estimator `Δ^{CGLS}_{ℓ:k} = ∑_{j=ℓ}^k γ_j ‖s_j‖^2`
(`Section 2.2`). -/
def cglsEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k, cglsStepGamma A (cglsIter A b x₀ j) * ‖(cglsIter A b x₀ j).s‖ ^ 2

/-- Definitional formula for `cglsEstimate`. -/
theorem cglsEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cglsEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      cglsStepGamma A (cglsIter A b x₀ j) * ‖(cglsIter A b x₀ j).s‖ ^ 2 := by rw [cglsEstimate]

/-- Simplification rule for `cglsEstimate`. -/
@[simp, grind =] theorem cglsEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cglsEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      cglsStepGamma A (cglsIter A b x₀ j) * ‖(cglsIter A b x₀ j).s‖ ^ 2 := by rw [cglsEstimate]

/-- Nonnegativity of `cglsEstimate`. -/
theorem cglsEstimate_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    0 ≤ cglsEstimate A b x₀ ℓ k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (cglsStepGamma_nonneg A _) (sq_nonneg _)

/-- Adjoint of `A.toEuclideanLin.toContinuousLinearMap` equals
`Aᵀ.toEuclideanLin.toContinuousLinearMap`. -/
theorem toEuclideanCLM_adjoint_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.toEuclideanLin.toContinuousLinearMap).adjoint = Aᵀ.toEuclideanLin.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- State-by-state equivalence between `cglsIter A b x₀ k` and
`A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k`. -/
theorem cglsIter_eq_normalCGIter_state {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (cglsIter A b x₀ k).toNormalCGState =
      A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT_adj : T.adjoint = Aᵀ.toEuclideanLin.toContinuousLinearMap :=
    toEuclideanCLM_adjoint_eq_transpose A
  induction k with
  | zero =>
    rw [cglsIter_zero, cglsInit_def, ContinuousLinearMap.normalCGIter_zero,
      ContinuousLinearMap.normalCGInit_def, hT_adj]
    rfl
  | succ k ih =>
    rw [cglsIter_succ, ContinuousLinearMap.normalCGIter_succ, ← ih]
    by_cases hs : (cglsIter A b x₀ k).s = 0
    · have hq0 : (cglsIter A b x₀ k).toNormalCGState.q = 0 := hs
      rw [cglsStep_eq_self_of_s_eq_zero A hs,
        ContinuousLinearMap.normalCGStep_eq_self_of_q_eq_zero T hq0]
    · have hq0 : (cglsIter A b x₀ k).toNormalCGState.q ≠ 0 := hs
      rw [cglsStep_of_s_ne_zero A hs, ContinuousLinearMap.normalCGStep_of_q_ne_zero T hq0]
      simp only [CGLSState.toNormalCGState, NormalCGState.stepAlpha_def, cglsStepGamma_def,
        NormalCGState.stepBeta_def, cglsStepDelta_def, hT_adj,
        LinearMap.coe_toContinuousLinearMap', T]

/-- Componentwise equivalence between `cglsIter` and `normalCGIter` at every step `k`. -/
theorem cglsIter_eq_normalCGIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (cglsIter A b x₀ k).x = (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k).x ∧
    (cglsIter A b x₀ k).r = (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k).r ∧
    (cglsIter A b x₀ k).s = (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k).q ∧
    (cglsIter A b x₀ k).p = (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k).d := by
  have h := congrArg (fun st : NormalCGState _ _ ↦ (st.x, st.r, st.q, st.d))
    (cglsIter_eq_normalCGIter_state A b x₀ k)
  exact ⟨congrArg Prod.fst h, congrArg (fun t ↦ t.2.1) h,
    congrArg (fun t ↦ t.2.2.1) h, congrArg (fun t ↦ t.2.2.2) h⟩

/-- Equivalence of CGLS step size `cglsStepGamma` and `NormalCGState.stepAlpha`. -/
theorem cglsIter_stepGamma_eq_stepAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    cglsStepGamma A (cglsIter A b x₀ k) =
      (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ k).stepAlpha
        A.toEuclideanLin.toContinuousLinearMap := by
  rw [← cglsIter_eq_normalCGIter_state]
  simp [NormalCGState.stepAlpha_def]

end AlgorithmCGLS

/-! ### Section 2.2: Hestenes–Stiefel Identities and Telescoping Error Bounds -/

section HestenesStiefelCGLS

/-- **Single-step algebraic energy-norm identity (`\label{eqn:LSQR_HS}`).** For any vectors
`x, x_k, x_{k+1}`, `‖A (x - x_k)‖ ^ 2 - ‖A (x - x_{k+1})‖ ^ 2` equals
`‖A (x_{k+1} - x_k)‖ ^ 2 + 2 * ⟪A (x_{k+1} - x_k), A (x - x_{k+1})⟫_ℝ`. -/
theorem norm_toEuclideanLin_sub_sq_sub_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x x_k x_next : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin (x - x_k)‖ ^ 2 - ‖A.toEuclideanLin (x - x_next)‖ ^ 2 =
      ‖A.toEuclideanLin (x_next - x_k)‖ ^ 2 +
        2 * ⟪A.toEuclideanLin (x_next - x_k), A.toEuclideanLin (x - x_next)⟫_ℝ := by
  have hsplit : A.toEuclideanLin (x - x_k) =
      A.toEuclideanLin (x - x_next) + A.toEuclideanLin (x_next - x_k) := by
    rw [← map_add]; congr 1; abel
  have hsq := congrArg (‖·‖ ^ 2) hsplit
  rw [norm_add_sq_real, real_inner_comm] at hsq
  linarith

/-- **Normal-residual error relation (`\label{eqn:rel1}`).** If `x` is a least-squares solution
for `(A, b)`, then `Aᵀ (b - A y) = (Aᵀ * A) (x - y)` for every `y`. -/
theorem transpose_toEuclideanLin_residual_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (y : EuclideanSpace ℝ (Fin n)) :
    Aᵀ.toEuclideanLin (b - A.toEuclideanLin y) = (Aᵀ * A).toEuclideanLin (x - y) := by
  have hnorm : (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b :=
    A.isLeastSquaresSol_iff_normal_eq.mp hx
  rw [map_sub, ← hnorm, map_sub]
  congr 1
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- **Local-orthogonality step expansion (`Section 2.2`, lines 361–368).** Whenever `x` is a
least-squares solution, `x_{k+1} - x_k = γ_k • p_k`, and `s_{k+1} = Aᵀ (b - A x_{k+1})`, we have
`‖A (x - x_k)‖ ^ 2 - ‖A (x - x_{k+1})‖ ^ 2 = γ_k ^ 2 * ‖A p_k‖ ^ 2 + 2 * γ_k * ⟪p_k, s_{k+1}⟫_ℝ`.
-/
theorem norm_toEuclideanLin_sub_sq_sub_succ_of_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    {x_k x_next p_k s_next : EuclideanSpace ℝ (Fin n)} {γ_k : ℝ}
    (hstep : x_next - x_k = γ_k • p_k)
    (hs_next : s_next = Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_next)) :
    ‖A.toEuclideanLin (x - x_k)‖ ^ 2 - ‖A.toEuclideanLin (x - x_next)‖ ^ 2 =
      γ_k ^ 2 * ‖A.toEuclideanLin p_k‖ ^ 2 + 2 * γ_k * ⟪p_k, s_next⟫_ℝ := by
  rw [norm_toEuclideanLin_sub_sq_sub_succ A x x_k x_next, hstep, map_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_smul_left, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hs_eq : Aᵀ.toEuclideanLin (A.toEuclideanLin (x - x_next)) = s_next := by
    rw [hs_next, transpose_toEuclideanLin_residual_eq A hx x_next]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hconj : A.conjTranspose.toEuclideanLin = Aᵀ.toEuclideanLin := rfl
  rw [hconj, hs_eq]
  ring

/-- **Local orthogonality (`\label{eqn:rel2}`).** Along CGLS iterations, `⟪p_j, s_{j+1}⟫_ℝ = 0`. -/
theorem cglsIter_inner_p_succ_s {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    ⟪(cglsIter A b x₀ j).p, (cglsIter A b x₀ (j + 1)).s⟫_ℝ = 0 := by
  obtain ⟨_, _, hs_succ, _⟩ := cglsIter_eq_normalCGIter A b x₀ (j + 1)
  obtain ⟨_, _, _, hp_j⟩ := cglsIter_eq_normalCGIter A b x₀ j
  rw [hs_succ, hp_j, real_inner_comm]
  exact A.toEuclideanLin.toContinuousLinearMap.normalCGIter_inner_q_d_eq_zero b x₀ j.lt_succ_self

/-- Step-size energy identity `γ_j * ‖A p_j‖ ^ 2 = ‖s_j‖ ^ 2` along CGLS iterations. -/
theorem cglsIter_gamma_mul_norm_apply_p_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    cglsStepGamma A (cglsIter A b x₀ j) * ‖A.toEuclideanLin (cglsIter A b x₀ j).p‖ ^ 2 =
      ‖(cglsIter A b x₀ j).s‖ ^ 2 := by
  by_cases hs : (cglsIter A b x₀ j).s = 0
  · simp [hs]
  · obtain ⟨_, _, hs_eq, hp_eq⟩ := cglsIter_eq_normalCGIter A b x₀ j
    have hq : (A.toEuclideanLin.toContinuousLinearMap.normalCGIter b x₀ j).q ≠ 0 := hs_eq ▸ hs
    have hAd := A.toEuclideanLin.toContinuousLinearMap.normalCGIter_apply_d_ne_zero b x₀ hq
    have hAp : A.toEuclideanLin (cglsIter A b x₀ j).p ≠ 0 := by
      simpa [hp_eq] using hAd
    rw [cglsStepGamma_def, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hAp))]

/-- **Exact single-step CGLS energy-error drop (`Section 2.2`).** For any least-squares solution
`x` and iteration index `j`,
`‖A (x - x_j)‖ ^ 2 - ‖A (x - x_{j+1})‖ ^ 2 = γ_j * ‖s_j‖ ^ 2`. -/
theorem cglsIter_norm_toEuclideanLin_sub_sq_sub_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    ‖A.toEuclideanLin (x - (cglsIter A b x₀ j).x)‖ ^ 2 -
        ‖A.toEuclideanLin (x - (cglsIter A b x₀ (j + 1)).x)‖ ^ 2 =
      cglsStepGamma A (cglsIter A b x₀ j) * ‖(cglsIter A b x₀ j).s‖ ^ 2 := by
  have hstep : (cglsIter A b x₀ (j + 1)).x - (cglsIter A b x₀ j).x =
      cglsStepGamma A (cglsIter A b x₀ j) • (cglsIter A b x₀ j).p := by
    rw [cglsIter_succ, cglsStep_x, add_sub_cancel_left]
  have hs_next : (cglsIter A b x₀ (j + 1)).s =
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin (cglsIter A b x₀ (j + 1)).x) := by
    obtain ⟨hx_eq, hr_eq, hs_eq, _⟩ := cglsIter_eq_normalCGIter A b x₀ (j + 1)
    rw [hs_eq, A.toEuclideanLin.toContinuousLinearMap.normalCGIter_q_eq,
      toEuclideanCLM_adjoint_eq_transpose,
      A.toEuclideanLin.toContinuousLinearMap.normalCGIter_r_eq, hx_eq]
    rfl
  rw [norm_toEuclideanLin_sub_sq_sub_succ_of_step A hx hstep hs_next,
    cglsIter_inner_p_succ_s, mul_zero, add_zero, sq, mul_assoc,
    cglsIter_gamma_mul_norm_apply_p_sq]

/-- **CGLS Hestenes–Stiefel telescoping identity (`Section 2.2`, unnumbered eq. after (13)).**
For any least-squares solution `x` and `ℓ ≤ k`,
`‖A (x - x_ℓ)‖ ^ 2 = cglsEstimate A b x₀ ℓ k + ‖A (x - x_{k+1})‖ ^ 2`. -/
theorem cglsIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ‖A.toEuclideanLin (x - (cglsIter A b x₀ ℓ).x)‖ ^ 2 =
      cglsEstimate A b x₀ ℓ k + ‖A.toEuclideanLin (x - (cglsIter A b x₀ (k + 1)).x)‖ ^ 2 := by
  induction k, hℓk using Nat.le_induction with
  | base =>
    rw [cglsEstimate_def, Finset.Icc_self, Finset.sum_singleton]
    linarith [cglsIter_norm_toEuclideanLin_sub_sq_sub_succ A hx x₀ ℓ]
  | succ k hℓk ih =>
    have hsum : cglsEstimate A b x₀ ℓ (k + 1) =
        cglsEstimate A b x₀ ℓ k +
          cglsStepGamma A (cglsIter A b x₀ (k + 1)) * ‖(cglsIter A b x₀ (k + 1)).s‖ ^ 2 := by
      simp only [cglsEstimate_def]
      exact Finset.sum_Icc_succ_top (Nat.le_succ_of_le hℓk) _
    rw [hsum]
    linarith [ih, cglsIter_norm_toEuclideanLin_sub_sq_sub_succ A hx x₀ (k + 1)]

/-- **Lower-bound property of the CGLS estimator (`Section 2.2`).** In exact arithmetic,
`cglsEstimate A b x₀ ℓ k ≤ ‖A (x - x_ℓ)‖ ^ 2` for every least-squares solution `x` and `ℓ ≤ k`.
-/
theorem cglsEstimate_le_norm_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    cglsEstimate A b x₀ ℓ k ≤ ‖A.toEuclideanLin (x - (cglsIter A b x₀ ℓ).x)‖ ^ 2 := by
  linarith [cglsIter_hestenes_stiefel_telescoping A hx x₀ hℓk,
    sq_nonneg ‖A.toEuclideanLin (x - (cglsIter A b x₀ (k + 1)).x)‖]

/-- **Zero-initial-guess Hestenes–Stiefel identity (`Section 6`).** When `x₀ = 0`,
`‖A x‖ ^ 2 = cglsEstimate A b 0 0 k + ‖A (x - x_{k+1})‖ ^ 2` for every `k : ℕ`. -/
theorem cglsIter_hestenes_stiefel_zero_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (k : ℕ) :
    ‖A.toEuclideanLin x‖ ^ 2 =
      cglsEstimate A b 0 0 k + ‖A.toEuclideanLin (x - (cglsIter A b 0 (k + 1)).x)‖ ^ 2 := by
  have h := cglsIter_hestenes_stiefel_telescoping A hx 0 (Nat.zero_le k)
  have hx0 : (cglsIter A b 0 0).x = 0 := by simp
  rwa [hx0, sub_zero] at h

/-- **Relative energy-error identity (`Section 6`).** When `x₀ = 0` and `A x ≠ 0`,
`‖A (x - x_{k+1})‖ ^ 2 / ‖A x‖ ^ 2 = 1 - cglsEstimate A b 0 0 k / ‖A x‖ ^ 2`. -/
theorem cglsIter_rel_energy_error_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (hAx : A.toEuclideanLin x ≠ 0) (k : ℕ) :
    ‖A.toEuclideanLin (x - (cglsIter A b 0 (k + 1)).x)‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 =
      1 - cglsEstimate A b 0 0 k / ‖A.toEuclideanLin x‖ ^ 2 := by
  have hpos : ‖A.toEuclideanLin x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hAx)
  rw [eq_sub_iff_add_eq, ← add_div, add_comm,
    ← cglsIter_hestenes_stiefel_zero_init A hx k, div_self hpos]

end HestenesStiefelCGLS

end Papers.arxiv_2305_02044
