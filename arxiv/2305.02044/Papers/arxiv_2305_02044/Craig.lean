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
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Interval

/-!
# Error Estimation in CGNE and CRAIG for Linear Least-Norm Problems

Formalization of Section 3 (`\label{sec:Craigestim}`, including `\label{sec:Craig}`,
`\label{alg:CGNE}`, `\label{alg:Craig}`, `\label{eqn:Craig_HS}`, `\label{sec:CGNE}`, and
`\label{sec:CRAIG}`) and the relative error identities of Section 6 (`line 1609`) of Papež and
Tichý (`arXiv:2305.02044`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Least-norm problem and dual energy-norm identity (`Section 3.1`, `\label{eq:lnproblem}`,
   `\label{eq:normeq2}`, `\label{eq:Craigxminim}`)**:
   Dual energy-norm identity `⟪y - y_k, (A * Aᵀ) (y - y_k)⟫_ℝ = ‖x - x_k‖ ^ 2` for `x = Aᵀ y`,
   `x_k = Aᵀ y_k`, and Pythagorean minimum-norm optimality `‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖z - x‖ ^ 2`
   and `‖x‖ ≤ ‖z‖` whenever `A Aᵀ y = b` and `A z = b`.
2. **Algorithm CGNE (`\label{alg:CGNE}`) and error estimation (`\label{sec:CGNE}`)**:
   State tuple `CGNEState m n`, step scalars `cgneStepGamma` and `cgneStepBeta`, iteration
   `cgneInit`--`cgneIter`, estimator `cgneEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k, γ_j ‖r_j‖^2`,
   exact equivalence with `Aᵀ.toEuclideanLin.toContinuousLinearMap.normalCGIter`, single-step
   algebraic identity (`\label{eqn:Craig_HS}`), finite-precision auxiliary step identity, and
   exact-arithmetic Hestenes–Stiefel telescoping bounds.
3. **Algorithm CRAIG (`\label{alg:Craig}`) and error estimation (`\label{sec:CRAIG}`)**:
   State tuple `CraigState m n`, iteration `craigInit`--`craigIter`, estimator
   `craigEstimate A b ℓ k = ∑ j ∈ Finset.Icc ℓ k, ζ_{j+1}^2`, invariant `Aᵀ y_k = x_k`,
   unit-norm Golub–Kahan vectors and residual factorization under nonzero `α_i`,
   finite-precision local-orthogonality error-drop identity, local-orthogonality and
   exact-arithmetic Hestenes–Stiefel telescoping, and bridge to `Matrix.IsGolubKahanBidiag` and
   `Matrix.craigIterate`.

## Main declarations

* `craig_energyNorm_sub_eq_norm_sub_sq`, `craig_min_norm_pythagoras`,
  `craig_norm_le_of_toEuclideanLin_eq`.
* `CGNEState`, `cgneStepGamma`, `cgneStepBeta`, `cgneInit`, `cgneStep`, `cgneIter`,
  `cgneEstimate`, `cgneIter_eq_normalCGIter`, `cgneIter_eq_normalCGIter_of_transpose`.
* `norm_sub_sq_sub_succ`, `cgne_inner_sub_eq_gamma_mul_inner`,
  `cgne_norm_sub_sq_sub_succ_of_step`, `cgneIter_norm_sub_sq_sub_succ`,
  `cgneIter_hestenes_stiefel_telescoping`, `cgneEstimate_le_norm_sub_sq`,
  `cgneIter_hestenes_stiefel_zero_init`, `cgneIter_rel_error_eq`.
* `CraigState`, `craigInit`, `craigStep`, `craigIter`, `craigIter_transpose_y_eq_x`,
  `craigEstimate`, `craigIter_beta_ne_zero_of_alpha_ne_zero`, `norm_craigIter_u_eq_one`,
  `norm_craigIter_v_eq_one`, `craigIter_residual_factorization`,
  `craigIter_apply_sub_eq_of_eq`, `craigIterate_mulVec_sub_eq`,
  `craig_norm_sub_sq_sub_of_step`, `craigIter_norm_sub_sq_sub_succ_eq`,
  `craigIter_norm_sub_sq_sub_succ`, `craigIter_hestenes_stiefel_telescoping`,
  `craigEstimate_le_norm_sub_sq`, `craigIter_hestenes_stiefel_zero_init`,
  `craigIter_rel_error_eq`, `craigIter_exact_orthogonality`,
  `craigIter_exact_hestenes_stiefel_telescoping`.

## Source correspondence

* `main.tex`:
  - Section 3.1 (`\label{eq:lnproblem}`, `\label{eq:normeq2}`, `\label{eq:Craigxminim}`,
    `lines 633–664`): `craig_energyNorm_sub_eq_norm_sub_sq`, `craig_min_norm_pythagoras`,
    `craig_norm_le_of_toEuclideanLin_eq`.
  - Algorithm CGNE (`\label{alg:CGNE}`, `lines 671–698`): `CGNEState`, `cgneStepGamma`,
    `cgneStepBeta`, `cgneInit`, `cgneStep`, `cgneIter`, `cgneIter_eq_normalCGIter`.
  - Section 3.2 (`\label{eqn:Craig_HS}`, `\label{sec:CGNE}`, `lines 745–795`) and Section 6
    (`line 1609`): `norm_sub_sq_sub_succ`, `cgne_inner_sub_eq_gamma_mul_inner`,
    `cgne_norm_sub_sq_sub_succ_of_step`, `cgneIter_norm_sub_sq_sub_succ`,
    `cgneIter_hestenes_stiefel_telescoping`, `cgneEstimate_le_norm_sub_sq`,
    `cgneIter_hestenes_stiefel_zero_init`, `cgneIter_rel_error_eq`.
  - Algorithm CRAIG (`\label{alg:Craig}`, `lines 703–740`) and Section 3.3 (`\label{sec:CRAIG}`,
    `lines 796–831`): `CraigState`, `craigInit`, `craigStep`, `craigIter`,
    `craigIter_transpose_y_eq_x`, `craigEstimate`, `norm_craigIter_u_eq_one`,
    `norm_craigIter_v_eq_one`, `craigIter_residual_factorization`,
    `craigIter_apply_sub_eq_of_eq`, `craigIterate_mulVec_sub_eq`,
    `craig_norm_sub_sq_sub_of_step`, `craigIter_norm_sub_sq_sub_succ_eq`,
    `craigIter_norm_sub_sq_sub_succ`, `craigIter_hestenes_stiefel_telescoping`,
    `craigIter_exact_orthogonality`, `craigIter_exact_hestenes_stiefel_telescoping`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2305_02044

/-! ### Section 3.1: Least-Norm Problem and Dual Energy-Norm Identity -/

section LeastNormDuality

/-- **Dual energy-norm identity (`\label{eq:Craigxminim}`, line 658).** Setting
`x = Aᵀ.toEuclideanLin y` and `x_k = Aᵀ.toEuclideanLin y_k`, the `A Aᵀ`-energy norm squared of
`y - y_k` equals the squared Euclidean norm `‖x - x_k‖ ^ 2`. -/
theorem craig_energyNorm_sub_eq_norm_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y y_k : EuclideanSpace ℝ (Fin m)) :
    ⟪y - y_k, (A * Aᵀ).toEuclideanLin (y - y_k)⟫_ℝ =
      ‖Aᵀ.toEuclideanLin y - Aᵀ.toEuclideanLin y_k‖ ^ 2 := by
  have hcomp : (A * Aᵀ).toEuclideanLin (y - y_k) =
      A.toEuclideanLin (Aᵀ.toEuclideanLin (y - y_k)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    show A.conjTranspose = Aᵀ from rfl, real_inner_self_eq_norm_sq, map_sub]

/-- **Pythagorean minimum-norm decomposition (`\label{eq:lnproblem}`, `\label{eq:normeq2}`).**
If `(A * Aᵀ).toEuclideanLin y = b` and `x = Aᵀ.toEuclideanLin y`, then `A.toEuclideanLin x = b`
and for every `z` satisfying `A.toEuclideanLin z = b`, `‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖z - x‖ ^ 2`. -/
theorem craig_min_norm_pythagoras {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)}
    (hy : (A * Aᵀ).toEuclideanLin y = b) {z : EuclideanSpace ℝ (Fin n)}
    (hz : A.toEuclideanLin z = b) :
    let x := Aᵀ.toEuclideanLin y
    A.toEuclideanLin x = b ∧ ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖z - x‖ ^ 2 := by
  intro x
  have hAx : A.toEuclideanLin x = b := by
    simpa [x, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hy
  have horth : ⟪x, z - x⟫_ℝ = 0 := by
    have hx' : x = A.toEuclideanLin.adjoint y := by
      rw [show x = Aᵀ.toEuclideanLin y from rfl, show Aᵀ = A.conjTranspose from rfl,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hx', LinearMap.adjoint_inner_left, map_sub, hz, ← hx', hAx, sub_self, inner_zero_right]
  have hsq := congrArg (‖·‖ ^ 2) (add_sub_cancel x z).symm
  rw [norm_add_sq_real, horth, mul_zero, add_zero] at hsq
  exact ⟨hAx, hsq⟩

/-- **Minimum-norm optimality (`\label{eq:lnproblem}`, line 636).** If
`(A * Aᵀ).toEuclideanLin y = b` and `A.toEuclideanLin z = b`, then
`‖Aᵀ.toEuclideanLin y‖ ≤ ‖z‖`. -/
theorem craig_norm_le_of_toEuclideanLin_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)}
    (hy : (A * Aᵀ).toEuclideanLin y = b) {z : EuclideanSpace ℝ (Fin n)}
    (hz : A.toEuclideanLin z = b) :
    ‖Aᵀ.toEuclideanLin y‖ ≤ ‖z‖ := by
  have hpyth := (craig_min_norm_pythagoras A hy hz).2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖z - Aᵀ.toEuclideanLin y‖])

end LeastNormDuality

/-! ### Algorithm CGNE (`\label{alg:CGNE}`) and Bridge to `normalCGIter` -/

section AlgorithmCGNE

/-- Iteration state `(x_k, r_k, p_k)` of Algorithm CGNE (`\label{alg:CGNE}`). -/
@[ext]
structure CGNEState (m n : ℕ) where
  /-- Current approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k = b - A x_k ∈ ℝ^m`. -/
  r : EuclideanSpace ℝ (Fin m)
  /-- Current search direction `p_k ∈ ℝ^n`. -/
  p : EuclideanSpace ℝ (Fin n)

/-- CGNE step size `γ_k = ‖r_k‖ ^ 2 / ‖p_k‖ ^ 2` (line 5 of Algorithm CGNE). -/
def cgneStepGamma {m n : ℕ} (st : CGNEState m n) : ℝ :=
  ‖st.r‖ ^ 2 / ‖st.p‖ ^ 2

/-- Definitional formula for `cgneStepGamma`. -/
theorem cgneStepGamma_def {m n : ℕ} (st : CGNEState m n) :
    cgneStepGamma st = ‖st.r‖ ^ 2 / ‖st.p‖ ^ 2 := by rw [cgneStepGamma]

/-- Simplification rule for `cgneStepGamma`. -/
@[simp, grind =] theorem cgneStepGamma_apply {m n : ℕ} (st : CGNEState m n) :
    cgneStepGamma st = ‖st.r‖ ^ 2 / ‖st.p‖ ^ 2 := cgneStepGamma_def st

/-- Nonnegativity of `cgneStepGamma`. -/
theorem cgneStepGamma_nonneg {m n : ℕ} (st : CGNEState m n) : 0 ≤ cgneStepGamma st :=
  cgneStepGamma_def st ▸ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- CGNE direction-update scalar `β_{k+1} = ‖r_{k+1}‖ ^ 2 / ‖r_k‖ ^ 2` (line 8 of CGNE). -/
def cgneStepBeta {m : ℕ} (r rNext : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖rNext‖ ^ 2 / ‖r‖ ^ 2

/-- Definitional formula for `cgneStepBeta`. -/
theorem cgneStepBeta_def {m : ℕ} (r rNext : EuclideanSpace ℝ (Fin m)) :
    cgneStepBeta r rNext = ‖rNext‖ ^ 2 / ‖r‖ ^ 2 := by rw [cgneStepBeta]

/-- Simplification rule for `cgneStepBeta`. -/
@[simp, grind =] theorem cgneStepBeta_apply {m : ℕ} (r rNext : EuclideanSpace ℝ (Fin m)) :
    cgneStepBeta r rNext = ‖rNext‖ ^ 2 / ‖r‖ ^ 2 := cgneStepBeta_def r rNext

/-- Nonnegativity of `cgneStepBeta`. -/
theorem cgneStepBeta_nonneg {m : ℕ} (r rNext : EuclideanSpace ℝ (Fin m)) :
    0 ≤ cgneStepBeta r rNext :=
  cgneStepBeta_def r rNext ▸ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Initialization of Algorithm CGNE (`lines 2–3`): `r₀ = b - A x₀`, `p₀ = Aᵀ r₀`. -/
def cgneInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : CGNEState m n :=
  let r₀ := b - A.toEuclideanLin x₀
  ⟨x₀, r₀, Aᵀ.toEuclideanLin r₀⟩

/-- Definitional formula for `cgneInit`. -/
theorem cgneInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    cgneInit A b x₀ =
      ⟨x₀, b - A.toEuclideanLin x₀, Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)⟩ := by
  rw [cgneInit]

/-- Simplification rule for `cgneInit`. -/
@[simp, grind =] theorem cgneInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    cgneInit A b x₀ =
      ⟨x₀, b - A.toEuclideanLin x₀, Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)⟩ :=
  cgneInit_def A b x₀

/-- Single iteration of Algorithm CGNE (`lines 5–9`), leaving converged states `st.r = 0` fixed. -/
def cgneStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGNEState m n) : CGNEState m n := by
  classical
  exact if st.r = 0 then st else
    let γ := cgneStepGamma st
    let r' := st.r - γ • A.toEuclideanLin st.p
    ⟨st.x + γ • st.p, r', Aᵀ.toEuclideanLin r' + cgneStepBeta st.r r' • st.p⟩

/-- Definitional characterization of `cgneStep`. -/
theorem cgneStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGNEState m n) :
    (st.r = 0 → cgneStep A st = st) ∧ (st.r ≠ 0 → cgneStep A st =
      let γ := cgneStepGamma st
      let r' := st.r - γ • A.toEuclideanLin st.p
      ⟨st.x + γ • st.p, r', Aᵀ.toEuclideanLin r' + cgneStepBeta st.r r' • st.p⟩) := by
  classical exact ⟨fun hr ↦ by simp [cgneStep, hr], fun hr ↦ by simp [cgneStep, hr]⟩

/-- When `st.r = 0`, `cgneStep` leaves `st` unchanged. -/
@[simp, grind =] theorem cgneStep_eq_self_of_r_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {st : CGNEState m n} (hr : st.r = 0) : cgneStep A st = st := (cgneStep_def A st).1 hr

/-- Unfolding `cgneStep` when `st.r ≠ 0`. -/
theorem cgneStep_of_r_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {st : CGNEState m n} (hr : st.r ≠ 0) :
    cgneStep A st =
      let γ := cgneStepGamma st
      let r' := st.r - γ • A.toEuclideanLin st.p
      ⟨st.x + γ • st.p, r', Aᵀ.toEuclideanLin r' + cgneStepBeta st.r r' • st.p⟩ :=
  (cgneStep_def A st).2 hr

/-- Unconditional iterate update `(cgneStep A st).x = st.x + γ • st.p`. -/
@[simp, grind =] theorem cgneStep_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGNEState m n) :
    (cgneStep A st).x = st.x + cgneStepGamma st • st.p := by
  by_cases hr : st.r = 0 <;> [simp [hr]; rw [cgneStep_of_r_ne_zero A hr]]

/-- Unconditional residual update `(cgneStep A st).r = st.r - γ • A st.p`. -/
@[simp, grind =] theorem cgneStep_r {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CGNEState m n) :
    (cgneStep A st).r = st.r - cgneStepGamma st • A.toEuclideanLin st.p := by
  by_cases hr : st.r = 0 <;> [simp [hr]; rw [cgneStep_of_r_ne_zero A hr]]

/-- The `k`-th iterate of Algorithm CGNE starting from `x₀`. -/
def cgneIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → CGNEState m n
  | 0 => cgneInit A b x₀
  | k + 1 => cgneStep A (cgneIter A b x₀ k)

/-- Definitional recurrence for `cgneIter`. -/
theorem cgneIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    cgneIter A b x₀ 0 = cgneInit A b x₀ ∧
      ∀ k : ℕ, cgneIter A b x₀ (k + 1) = cgneStep A (cgneIter A b x₀ k) := by
  rw [cgneIter]; exact ⟨rfl, fun k ↦ by rw [cgneIter]⟩

/-- Base case `k = 0` of `cgneIter`. -/
@[simp, grind =] theorem cgneIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    cgneIter A b x₀ 0 = cgneInit A b x₀ := (cgneIter_def A b x₀).1

/-- Step case `k + 1` of `cgneIter`. -/
@[simp, grind =] theorem cgneIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    cgneIter A b x₀ (k + 1) = cgneStep A (cgneIter A b x₀ k) := (cgneIter_def A b x₀).2 k

/-- The CGNE Hestenes–Stiefel lower-bound estimator `Δ^{CGNE}_{ℓ:k} = ∑_{j=ℓ}^k γ_j ‖r_j‖^2`
(`Section 3.2`, line 793). -/
def cgneEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k, cgneStepGamma (cgneIter A b x₀ j) * ‖(cgneIter A b x₀ j).r‖ ^ 2

/-- Definitional formula for `cgneEstimate`. -/
theorem cgneEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cgneEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      cgneStepGamma (cgneIter A b x₀ j) * ‖(cgneIter A b x₀ j).r‖ ^ 2 := by rw [cgneEstimate]

/-- Simplification rule for `cgneEstimate`. -/
@[simp, grind =] theorem cgneEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) :
    cgneEstimate A b x₀ ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      cgneStepGamma (cgneIter A b x₀ j) * ‖(cgneIter A b x₀ j).r‖ ^ 2 :=
  cgneEstimate_def A b x₀ ℓ k

/-- Nonnegativity of `cgneEstimate`. -/
theorem cgneEstimate_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ k : ℕ) : 0 ≤ cgneEstimate A b x₀ ℓ k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (cgneStepGamma_nonneg _) (sq_nonneg _)

/-- Adjoint of `Aᵀ.toEuclideanLin.toContinuousLinearMap` equals
`A.toEuclideanLin.toContinuousLinearMap`. -/
theorem transpose_toEuclideanCLM_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ.toEuclideanLin.toContinuousLinearMap).adjoint = A.toEuclideanLin.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- **Equivalence of CGNE with `normalCGIter` on `Aᵀ` (`Section 3.1`–`3.2`).** Whenever
`A.toEuclideanLin x = b`, letting `T := Aᵀ.toEuclideanLin.toContinuousLinearMap` and
`nst := T.normalCGIter (x - x₀) 0`, CGNE iterates satisfy `x_k = x₀ + Aᵀ (nst k).x`,
`r_k = (nst k).q`, and `p_k = Aᵀ (nst k).d` at every step `k`. -/
theorem cgneIter_eq_normalCGIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let T := Aᵀ.toEuclideanLin.toContinuousLinearMap
    let nst := T.normalCGIter (x - x₀) 0
    (cgneIter A b x₀ k).x = x₀ + Aᵀ.toEuclideanLin (nst k).x ∧
    (cgneIter A b x₀ k).r = (nst k).q ∧
    (cgneIter A b x₀ k).p = Aᵀ.toEuclideanLin (nst k).d := by
  intro T nst
  have hT_adj : T.adjoint = A.toEuclideanLin.toContinuousLinearMap :=
    transpose_toEuclideanCLM_adjoint A
  induction k with
  | zero =>
    rw [cgneIter_zero, cgneInit_def]
    have hq0 : (nst 0).q = b - A.toEuclideanLin x₀ := by
      simp [nst, ContinuousLinearMap.normalCGInit_def, hT_adj, map_sub, hx]
    refine ⟨by simp [nst], hq0.symm, ?_⟩
    change Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀) = T (nst 0).d
    rw [show (nst 0).d = b - A.toEuclideanLin x₀ from hq0]; rfl
  | succ k ih =>
    obtain ⟨ihx, ihr, ihp⟩ := ih
    by_cases hr : (cgneIter A b x₀ k).r = 0
    · have hnst_succ : nst (k + 1) = nst k := T.normalCGStep_eq_self_of_q_eq_zero (ihr ▸ hr)
      rw [cgneIter_succ, cgneStep_eq_self_of_r_eq_zero A hr, hnst_succ]
      exact ⟨ihx, ihr, ihp⟩
    · have hγ : cgneStepGamma (cgneIter A b x₀ k) = (nst k).stepAlpha T := by
        rw [cgneStepGamma_def, NormalCGState.stepAlpha_def, ihr, ihp]; rfl
      have hnst_x : (nst (k + 1)).x = (nst k).x + (nst k).stepAlpha T • (nst k).d := by
        dsimp only [nst]
        rw [ContinuousLinearMap.normalCGIter_succ, ContinuousLinearMap.normalCGStep_x]
      have hx_succ : (cgneIter A b x₀ (k + 1)).x = x₀ + Aᵀ.toEuclideanLin (nst (k + 1)).x := by
        rw [cgneIter_succ, cgneStep_x, ihx, hγ, ihp, hnst_x, map_add, map_smul, add_assoc]
      have hr_succ : (cgneIter A b x₀ (k + 1)).r = (nst (k + 1)).q := by
        rw [cgneIter_succ, cgneStep_r, ihr, hγ, ihp, T.normalCGIter_succ_q, hT_adj]; rfl
      have hr_diff : (cgneIter A b x₀ k).r -
          cgneStepGamma (cgneIter A b x₀ k) • A.toEuclideanLin (cgneIter A b x₀ k).p =
          (nst (k + 1)).q := by rw [← cgneStep_r, ← cgneIter_succ]; exact hr_succ
      have hp_succ : (cgneIter A b x₀ (k + 1)).p = Aᵀ.toEuclideanLin (nst (k + 1)).d := by
        rw [cgneIter_succ, cgneStep_of_r_ne_zero A hr]
        dsimp only
        rw [hr_diff, cgneStepBeta_def, ihr, ← NormalCGState.stepBeta_def, ihp,
          T.normalCGIter_succ_d, map_add, map_smul]
      exact ⟨hx_succ, hr_succ, hp_succ⟩

/-- **Preimage-initialized equivalence of CGNE with `normalCGIter` (`Section 3.1`).** When
`A.toEuclideanLin x = b` and `x₀ = Aᵀ.toEuclideanLin y₀`, CGNE iterates satisfy
`x_k = Aᵀ.toEuclideanLin (nst k).x`, `r_k = (nst k).q`, and `p_k = Aᵀ.toEuclideanLin (nst k).d`
for `nst := Aᵀ.toEuclideanLin.toContinuousLinearMap.normalCGIter x y₀`. -/
theorem cgneIter_eq_normalCGIter_of_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let T := Aᵀ.toEuclideanLin.toContinuousLinearMap
    let nst := T.normalCGIter x y₀
    (cgneIter A b (Aᵀ.toEuclideanLin y₀) k).x = Aᵀ.toEuclideanLin (nst k).x ∧
    (cgneIter A b (Aᵀ.toEuclideanLin y₀) k).r = (nst k).q ∧
    (cgneIter A b (Aᵀ.toEuclideanLin y₀) k).p = Aᵀ.toEuclideanLin (nst k).d := by
  intro T nst
  set nst0 := T.normalCGIter (x - Aᵀ.toEuclideanLin y₀) 0
  have hshift : ∀ m : ℕ, nst m =
      ⟨y₀ + (nst0 m).x, (nst0 m).r, (nst0 m).q, (nst0 m).d⟩ := by
    intro m; induction m with
    | zero =>
      ext <;> simp [nst, nst0, T, ContinuousLinearMap.normalCGInit_def]
    | succ m ihm =>
      have hsucc1 : nst (m + 1) = T.normalCGStep (nst m) := rfl
      have hsucc0 : nst0 (m + 1) = T.normalCGStep (nst0 m) := rfl
      rw [hsucc1, hsucc0, ihm]
      by_cases hq : (nst0 m).q = 0
      · rw [T.normalCGStep_eq_self_of_q_eq_zero
          (st := ⟨y₀ + (nst0 m).x, (nst0 m).r, (nst0 m).q, (nst0 m).d⟩) hq,
          T.normalCGStep_eq_self_of_q_eq_zero hq]
      · rw [T.normalCGStep_of_q_ne_zero
          (st := ⟨y₀ + (nst0 m).x, (nst0 m).r, (nst0 m).q, (nst0 m).d⟩) hq,
          T.normalCGStep_of_q_ne_zero hq]
        ext <;> simp [NormalCGState.stepAlpha_def, add_assoc]
  obtain ⟨hx', hr', hp'⟩ := cgneIter_eq_normalCGIter A hx (Aᵀ.toEuclideanLin y₀) k
  rw [hshift k]; simp only [hx', hr', hp', map_add]; exact ⟨rfl, rfl, rfl⟩

end AlgorithmCGNE

/-! ### Section 3.2: Error Estimate in CGNE -/

section HestenesStiefelCGNE

/-- **Single-step algebraic squared-error identity (`\label{eqn:Craig_HS}`, line 745).** For any
vectors `x, x_k, x_{k+1}`,
`‖x - x_k‖ ^ 2 - ‖x - x_{k+1}‖ ^ 2 = ‖x_{k+1} - x_k‖ ^ 2 + 2 * ⟪x_{k+1} - x_k, x - x_{k+1}⟫_ℝ`.
-/
theorem norm_sub_sq_sub_succ {n : ℕ} (x x_k x_next : EuclideanSpace ℝ (Fin n)) :
    ‖x - x_k‖ ^ 2 - ‖x - x_next‖ ^ 2 =
      ‖x_next - x_k‖ ^ 2 + 2 * ⟪x_next - x_k, x - x_next⟫_ℝ := by
  have hsq := congrArg (‖·‖ ^ 2) (show x - x_k = (x - x_next) + (x_next - x_k) by abel)
  rw [norm_add_sq_real, real_inner_comm] at hsq; linarith

/-- **Auxiliary-sequence inner-product identity (`Section 3.2`, line 767).** Whenever
`A.toEuclideanLin x = b`, `x_k = Aᵀ.toEuclideanLin y_k`, `x_{k+1} = Aᵀ.toEuclideanLin y_{k+1}`, and
`y_{k+1} - y_k = γ_k • s_k`, we have
`⟪x_{k+1} - x_k, x - x_{k+1}⟫_ℝ = γ_k * ⟪s_k, b - A.toEuclideanLin x_{k+1}⟫_ℝ`. -/
theorem cgne_inner_sub_eq_gamma_mul_inner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {y_k y_next s_k : EuclideanSpace ℝ (Fin m)} {x_k x_next : EuclideanSpace ℝ (Fin n)} {γ_k : ℝ}
    (hx_k : x_k = Aᵀ.toEuclideanLin y_k) (hx_next : x_next = Aᵀ.toEuclideanLin y_next)
    (hy : y_next - y_k = γ_k • s_k) :
    ⟪x_next - x_k, x - x_next⟫_ℝ = γ_k * ⟪s_k, b - A.toEuclideanLin x_next⟫_ℝ := by
  have hxdiff : x_next - x_k = Aᵀ.toEuclideanLin (γ_k • s_k) := by
    rw [hx_next, hx_k, ← map_sub, hy]
  rw [hxdiff, show Aᵀ = A.conjTranspose from rfl, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, real_inner_smul_left, map_sub, hx]

/-- **Finite-precision CGNE error-drop identity (`Section 3.2`, line 774).** Under the auxiliary
recurrence hypotheses of `cgne_inner_sub_eq_gamma_mul_inner`,
`‖x - x_k‖ ^ 2 - ‖x - x_{k+1}‖ ^ 2 = γ_k ^ 2 * ‖Aᵀ s_k‖ ^ 2 + 2 * γ_k * ⟪s_k, b - A x_{k+1}⟫_ℝ`.
-/
theorem cgne_norm_sub_sq_sub_succ_of_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {y_k y_next s_k : EuclideanSpace ℝ (Fin m)} {x_k x_next : EuclideanSpace ℝ (Fin n)} {γ_k : ℝ}
    (hx_k : x_k = Aᵀ.toEuclideanLin y_k) (hx_next : x_next = Aᵀ.toEuclideanLin y_next)
    (hy : y_next - y_k = γ_k • s_k) :
    ‖x - x_k‖ ^ 2 - ‖x - x_next‖ ^ 2 =
      γ_k ^ 2 * ‖Aᵀ.toEuclideanLin s_k‖ ^ 2 + 2 * γ_k * ⟪s_k, b - A.toEuclideanLin x_next⟫_ℝ := by
  have hxdiff : x_next - x_k = γ_k • Aᵀ.toEuclideanLin s_k := by
    rw [hx_next, hx_k, ← map_sub, hy, map_smul]
  rw [norm_sub_sq_sub_succ x x_k x_next, cgne_inner_sub_eq_gamma_mul_inner A hx hx_k hx_next hy,
    hxdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Exact single-step CGNE squared-error drop (`Section 3.2`, line 781).** When
`A.toEuclideanLin x = b`, `‖x - x_j‖ ^ 2 - ‖x - x_{j+1}‖ ^ 2 = γ_j * ‖r_j‖ ^ 2`. -/
theorem cgneIter_norm_sub_sq_sub_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    ‖x - (cgneIter A b x₀ j).x‖ ^ 2 - ‖x - (cgneIter A b x₀ (j + 1)).x‖ ^ 2 =
      cgneStepGamma (cgneIter A b x₀ j) * ‖(cgneIter A b x₀ j).r‖ ^ 2 := by
  let T := Aᵀ.toEuclideanLin.toContinuousLinearMap
  obtain ⟨hx_j, hr_j, hp_j⟩ := cgneIter_eq_normalCGIter A hx x₀ j
  obtain ⟨hx_succ, hr_succ, _⟩ := cgneIter_eq_normalCGIter A hx x₀ (j + 1)
  have horth : ⟪(cgneIter A b x₀ j).p, x - (cgneIter A b x₀ (j + 1)).x⟫_ℝ = 0 := by
    have hdiff : x - (cgneIter A b x₀ (j + 1)).x =
        (T.normalCGIter (x - x₀) 0 (j + 1)).r := by
      rw [T.normalCGIter_r_eq, hx_succ]; change x - (x₀ + Aᵀ.toEuclideanLin _) = x - x₀ - _
      abel
    have hres : A.toEuclideanLin (x - (cgneIter A b x₀ (j + 1)).x) =
        (cgneIter A b x₀ (j + 1)).r := by
      rw [hdiff, hr_succ, T.normalCGIter_q_eq (x - x₀) 0 (j + 1), transpose_toEuclideanCLM_adjoint]
      rfl
    rw [hp_j]
    change ⟪T (T.normalCGIter (x - x₀) 0 j).d, x - (cgneIter A b x₀ (j + 1)).x⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, transpose_toEuclideanCLM_adjoint]
    change ⟪(T.normalCGIter (x - x₀) 0 j).d,
      A.toEuclideanLin (x - (cgneIter A b x₀ (j + 1)).x)⟫_ℝ = 0
    rw [hres, hr_succ, real_inner_comm]
    exact T.normalCGIter_inner_q_d_eq_zero (x - x₀) 0 j.lt_succ_self
  have hstep : (cgneIter A b x₀ (j + 1)).x - (cgneIter A b x₀ j).x =
      cgneStepGamma (cgneIter A b x₀ j) • (cgneIter A b x₀ j).p := by
    rw [cgneIter_succ, cgneStep_x, add_sub_cancel_left]
  rw [norm_sub_sq_sub_succ x (cgneIter A b x₀ j).x (cgneIter A b x₀ (j + 1)).x,
    hstep, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  by_cases hr0 : (cgneIter A b x₀ j).r = 0
  · simp [hr0]
  · have hp0 : (cgneIter A b x₀ j).p ≠ 0 := by
      simpa [hp_j, T] using T.normalCGIter_apply_d_ne_zero (x - x₀) 0 (hr_j ▸ hr0)
    rw [sq, mul_assoc, cgneStepGamma_def,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0))]

/-- **CGNE Hestenes–Stiefel telescoping identity (`Section 3.2`, line 789).** Whenever
`A.toEuclideanLin x = b` and `ℓ ≤ k`,
`‖x - x_ℓ‖ ^ 2 = cgneEstimate A b x₀ ℓ k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem cgneIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ‖x - (cgneIter A b x₀ ℓ).x‖ ^ 2 =
      cgneEstimate A b x₀ ℓ k + ‖x - (cgneIter A b x₀ (k + 1)).x‖ ^ 2 := by
  induction k, hℓk using Nat.le_induction with
  | base =>
    rw [cgneEstimate_def, Finset.Icc_self, Finset.sum_singleton]
    linarith [cgneIter_norm_sub_sq_sub_succ A hx x₀ ℓ]
  | succ k hℓk ih =>
    rw [show cgneEstimate A b x₀ ℓ (k + 1) = cgneEstimate A b x₀ ℓ k +
        cgneStepGamma (cgneIter A b x₀ (k + 1)) * ‖(cgneIter A b x₀ (k + 1)).r‖ ^ 2 from by
      simp only [cgneEstimate_def]; exact Finset.sum_Icc_succ_top (Nat.le_succ_of_le hℓk) _]
    linarith [ih, cgneIter_norm_sub_sq_sub_succ A hx x₀ (k + 1)]

/-- **Lower-bound property of the CGNE estimator (`Section 3.2`, line 793).** When
`A.toEuclideanLin x = b` and `ℓ ≤ k`, `cgneEstimate A b x₀ ℓ k ≤ ‖x - x_ℓ‖ ^ 2`. -/
theorem cgneEstimate_le_norm_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    cgneEstimate A b x₀ ℓ k ≤ ‖x - (cgneIter A b x₀ ℓ).x‖ ^ 2 := by
  linarith [cgneIter_hestenes_stiefel_telescoping A hx x₀ hℓk,
    sq_nonneg ‖x - (cgneIter A b x₀ (k + 1)).x‖]

/-- **Zero-initial-guess Hestenes–Stiefel identity (`Section 6`, line 1609).** When `x₀ = 0` and
`A.toEuclideanLin x = b`, `‖x‖ ^ 2 = cgneEstimate A b 0 0 k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem cgneIter_hestenes_stiefel_zero_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (k : ℕ) :
    ‖x‖ ^ 2 = cgneEstimate A b 0 0 k + ‖x - (cgneIter A b 0 (k + 1)).x‖ ^ 2 := by
  have h := cgneIter_hestenes_stiefel_telescoping A hx 0 (Nat.zero_le k)
  have hx0 : (cgneIter A b 0 0).x = 0 := by simp
  rwa [hx0, sub_zero] at h

/-- **Relative Euclidean error identity for CGNE (`Section 6`, line 1609).** When `x₀ = 0`,
`A.toEuclideanLin x = b`, and `x ≠ 0`,
`‖x - x_{k+1}‖ ^ 2 / ‖x‖ ^ 2 = 1 - cgneEstimate A b 0 0 k / ‖x‖ ^ 2`. -/
theorem cgneIter_rel_error_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (hx0 : x ≠ 0) (k : ℕ) :
    ‖x - (cgneIter A b 0 (k + 1)).x‖ ^ 2 / ‖x‖ ^ 2 =
      1 - cgneEstimate A b 0 0 k / ‖x‖ ^ 2 := by
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
  rw [eq_sub_iff_add_eq, ← add_div, add_comm,
    ← cgneIter_hestenes_stiefel_zero_init A hx k, div_self hpos]

end HestenesStiefelCGNE

/-! ### Algorithm CRAIG (`\label{alg:Craig}`) and Error Estimate (`\label{sec:CRAIG}`) -/

section AlgorithmCRAIG

/-- Iteration state `(x_k, y_k, u_{k+1}, v_{k+1}, d_k, ζ_k, α_{k+1}, β_{k+1})` of Algorithm CRAIG
(`\label{alg:Craig}`, lines 703–740). At `k = 0`, `x = y = d = 0`, `ζ = -1`, `β = β₁`, `u = u₁`,
`α = α₁`, `v = v₁`. -/
@[ext]
structure CraigState (m n : ℕ) where
  /-- Current primal approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current dual approximate solution `y_k ∈ ℝ^m` satisfying `Aᵀ y_k = x_k`. -/
  y : EuclideanSpace ℝ (Fin m)
  /-- Next left Golub–Kahan vector `u_{k+1} ∈ ℝ^m`. -/
  u : EuclideanSpace ℝ (Fin m)
  /-- Next right Golub–Kahan vector `v_{k+1} ∈ ℝ^n`. -/
  v : EuclideanSpace ℝ (Fin n)
  /-- Current dual search direction `d_k ∈ ℝ^m`. -/
  d : EuclideanSpace ℝ (Fin m)
  /-- Current CRAIG scalar `ζ_k`. -/
  ζ : ℝ
  /-- Next Golub–Kahan diagonal scalar `α_{k+1}`. -/
  α : ℝ
  /-- Next Golub–Kahan subdiagonal scalar `β_{k+1}`. -/
  β : ℝ

/-- Initialization of Algorithm CRAIG (`lines 2–5` of `\label{alg:Craig}`). -/
def craigInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : CraigState m n := by
  classical
  let β₁ := ‖b‖
  let u₁ : EuclideanSpace ℝ (Fin m) := if β₁ = 0 then 0 else (1 / β₁) • b
  let w₁ := Aᵀ.toEuclideanLin u₁
  let α₁ := ‖w₁‖
  let v₁ : EuclideanSpace ℝ (Fin n) := if α₁ = 0 then 0 else (1 / α₁) • w₁
  exact ⟨0, 0, u₁, v₁, 0, -1, α₁, β₁⟩

/-- Definitional formula for `craigInit`. -/
theorem craigInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    craigInit A b = by
      classical
      let β₁ := ‖b‖
      let u₁ : EuclideanSpace ℝ (Fin m) := if β₁ = 0 then 0 else (1 / β₁) • b
      let w₁ := Aᵀ.toEuclideanLin u₁
      let α₁ := ‖w₁‖
      let v₁ : EuclideanSpace ℝ (Fin n) := if α₁ = 0 then 0 else (1 / α₁) • w₁
      exact ⟨0, 0, u₁, v₁, 0, -1, α₁, β₁⟩ := by
  classical simp [craigInit]

/-- Initial primal iterate `(craigInit A b).x = 0`. -/
@[simp, grind =] theorem craigInit_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (craigInit A b).x = 0 := by classical simp [craigInit]

/-- Initial dual iterate `(craigInit A b).y = 0`. -/
@[simp, grind =] theorem craigInit_y {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (craigInit A b).y = 0 := by classical simp [craigInit]

/-- Initial dual direction `(craigInit A b).d = 0`. -/
@[simp, grind =] theorem craigInit_d {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (craigInit A b).d = 0 := by classical simp [craigInit]

/-- Initial scalar `(craigInit A b).ζ = -1`. -/
@[simp, grind =] theorem craigInit_ζ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (craigInit A b).ζ = -1 := by classical simp [craigInit]

/-- Single iteration of Algorithm CRAIG (`lines 7–12` of `\label{alg:Craig}`). -/
def craigStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CraigState m n) : CraigState m n := by
  classical
  let ζ' := -(st.β / st.α) * st.ζ
  let x' := st.x + ζ' • st.v
  let d' := (1 / st.α) • (st.u - st.β • st.d)
  let y' := st.y + ζ' • d'
  let uRaw := A.toEuclideanLin st.v - st.α • st.u
  let β' := ‖uRaw‖
  let u' : EuclideanSpace ℝ (Fin m) := if β' = 0 then 0 else (1 / β') • uRaw
  let vRaw := Aᵀ.toEuclideanLin u' - β' • st.v
  let α' := ‖vRaw‖
  let v' : EuclideanSpace ℝ (Fin n) := if α' = 0 then 0 else (1 / α') • vRaw
  exact ⟨x', y', u', v', d', ζ', α', β'⟩

/-- Definitional formula for `craigStep`. -/
theorem craigStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : CraigState m n) :
    craigStep A st = by
      classical
      let ζ' := -(st.β / st.α) * st.ζ
      let x' := st.x + ζ' • st.v
      let d' := (1 / st.α) • (st.u - st.β • st.d)
      let y' := st.y + ζ' • d'
      let uRaw := A.toEuclideanLin st.v - st.α • st.u
      let β' := ‖uRaw‖
      let u' : EuclideanSpace ℝ (Fin m) := if β' = 0 then 0 else (1 / β') • uRaw
      let vRaw := Aᵀ.toEuclideanLin u' - β' • st.v
      let α' := ‖vRaw‖
      let v' : EuclideanSpace ℝ (Fin n) := if α' = 0 then 0 else (1 / α') • vRaw
      exact ⟨x', y', u', v', d', ζ', α', β'⟩ := by
  classical simp [craigStep]

/-- Scalar update `(craigStep A st).ζ = -(st.β / st.α) * st.ζ`. -/
@[simp, grind =] theorem craigStep_ζ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : CraigState m n) :
    (craigStep A st).ζ = -(st.β / st.α) * st.ζ := by classical simp [craigStep]

/-- Primal iterate update `(craigStep A st).x = st.x + (craigStep A st).ζ • st.v`. -/
@[simp, grind =] theorem craigStep_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : CraigState m n) :
    (craigStep A st).x = st.x + (craigStep A st).ζ • st.v := by classical simp [craigStep]

/-- Direction update `(craigStep A st).d = (1 / st.α) • (st.u - st.β • st.d)`. -/
@[simp, grind =] theorem craigStep_d {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : CraigState m n) :
    (craigStep A st).d = (1 / st.α) • (st.u - st.β • st.d) := by classical simp [craigStep]

/-- Dual iterate update `(craigStep A st).y = st.y + (craigStep A st).ζ • (craigStep A st).d`. -/
@[simp, grind =] theorem craigStep_y {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : CraigState m n) :
    (craigStep A st).y = st.y + (craigStep A st).ζ • (craigStep A st).d := by
  classical simp [craigStep]

/-- The `k`-th state of Algorithm CRAIG (`\label{alg:Craig}`). -/
def craigIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℕ → CraigState m n
  | 0 => craigInit A b
  | k + 1 => craigStep A (craigIter A b k)

/-- Definitional recurrence for `craigIter`. -/
theorem craigIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    craigIter A b 0 = craigInit A b ∧
      ∀ k : ℕ, craigIter A b (k + 1) = craigStep A (craigIter A b k) := by
  rw [craigIter]; exact ⟨rfl, fun k ↦ by rw [craigIter]⟩

/-- Base case `k = 0` of `craigIter`. -/
@[simp, grind =] theorem craigIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : craigIter A b 0 = craigInit A b := (craigIter_def A b).1

/-- Step case `k + 1` of `craigIter`. -/
@[simp, grind =] theorem craigIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    craigIter A b (k + 1) = craigStep A (craigIter A b k) := (craigIter_def A b).2 k

private theorem norm_smul_inv_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) : ‖w‖ • (if ‖w‖ = 0 then (0 : E) else (1 / ‖w‖) • w) = w := by
  split_ifs with h
  · rw [h, zero_smul]; exact (norm_eq_zero.mp h).symm
  · rw [smul_smul, mul_one_div_cancel h, one_smul]

private theorem norm_normalize_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} {_ : Decidable (‖w‖ = 0)} (hw : ‖w‖ ≠ 0) :
    ‖if ‖w‖ = 0 then (0 : E) else (1 / ‖w‖) • w‖ = 1 := by
  split_ifs with h
  · exact absurd h hw
  · rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg w)),
      one_div_mul_cancel hw]

private theorem craigIter_invariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Aᵀ.toEuclideanLin (craigIter A b k).y = (craigIter A b k).x ∧
      Aᵀ.toEuclideanLin (craigIter A b k).u -
          (craigIter A b k).β • Aᵀ.toEuclideanLin (craigIter A b k).d =
        (craigIter A b k).α • (craigIter A b k).v := by
  classical
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [craigIter_zero, craigInit_d, map_zero, smul_zero, sub_zero]
    dsimp [craigInit]; exact (norm_smul_inv_self _).symm
  | succ k ih =>
    obtain ⟨ihxy, ihuv⟩ := ih
    set st := craigIter A b k
    have hv_zero : st.α = 0 → st.v = 0 := fun hα ↦ by
      cases k <;> [dsimp [st, craigIter, craigInit] at hα ⊢;
        dsimp [st, craigIter, craigStep] at hα ⊢] <;> exact ite_eq_left_iff.mpr fun h ↦ absurd hα h
    have hAd : Aᵀ.toEuclideanLin (craigStep A st).d = st.v := by
      by_cases hα : st.α = 0
      · simp [hα, hv_zero hα]
      · rw [craigStep_d, map_smul, map_sub, map_smul, ihuv, smul_smul, one_div_mul_cancel hα,
          one_smul]
    rw [craigIter_succ]
    exact ⟨by rw [craigStep_y, map_add, map_smul, ihxy, hAd, craigStep_x],
      by rw [hAd]; dsimp [craigStep]; exact (norm_smul_inv_self _).symm⟩

/-- **Primal-dual relation in CRAIG (`Section 3.3`, line 799).** At every step `k` of Algorithm
CRAIG, `Aᵀ.toEuclideanLin (craigIter A b k).y = (craigIter A b k).x`. -/
theorem craigIter_transpose_y_eq_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Aᵀ.toEuclideanLin (craigIter A b k).y = (craigIter A b k).x :=
  (craigIter_invariant A b k).1

private theorem craigIter_beta_smul_u {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (craigIter A b 0).β • (craigIter A b 0).u = b ∧
      ∀ j : ℕ, (craigIter A b (j + 1)).β • (craigIter A b (j + 1)).u =
        A.toEuclideanLin (craigIter A b j).v - (craigIter A b j).α • (craigIter A b j).u := by
  classical exact ⟨by dsimp [craigIter, craigInit]; exact norm_smul_inv_self b,
    fun j ↦ by dsimp [craigIter, craigStep]; exact norm_smul_inv_self _⟩

private theorem craigIter_alpha_smul_v {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (craigIter A b 0).α • (craigIter A b 0).v = Aᵀ.toEuclideanLin (craigIter A b 0).u ∧
      ∀ j : ℕ, (craigIter A b (j + 1)).α • (craigIter A b (j + 1)).v =
        Aᵀ.toEuclideanLin (craigIter A b (j + 1)).u -
          (craigIter A b (j + 1)).β • (craigIter A b j).v := by
  classical exact ⟨by dsimp [craigIter, craigInit]; exact norm_smul_inv_self _,
    fun j ↦ by dsimp [craigIter, craigStep]; exact norm_smul_inv_self _⟩

/-- If the Golub–Kahan diagonal scalar `(craigIter A b i).α` is nonzero, then the subdiagonal
scalar `(craigIter A b i).β` is also nonzero. -/
theorem craigIter_beta_ne_zero_of_alpha_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {i : ℕ} (hα : (craigIter A b i).α ≠ 0) :
    (craigIter A b i).β ≠ 0 := by
  classical
  cases i <;> [dsimp [craigIter, craigInit] at hα ⊢; dsimp [craigIter, craigStep] at hα ⊢] <;>
    exact fun hβ ↦ hα (by simp [hβ])

/-- Unit normalization of left Golub–Kahan vectors `(craigIter A b j).u` whenever
`(craigIter A b j).β ≠ 0` (`\label{alg:Craig}`, lines 4 and 11). -/
theorem norm_craigIter_u_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {j : ℕ} (hβ : (craigIter A b j).β ≠ 0) :
    ‖(craigIter A b j).u‖ = 1 := by
  classical
  cases j <;> [dsimp [craigIter, craigInit] at hβ ⊢; dsimp [craigIter, craigStep] at hβ ⊢] <;>
    exact norm_normalize_of_ne_zero hβ

/-- Unit normalization of right Golub–Kahan vectors `(craigIter A b j).v` whenever
`(craigIter A b j).α ≠ 0` (`\label{alg:Craig}`, lines 5 and 12). -/
theorem norm_craigIter_v_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {j : ℕ} (hα : (craigIter A b j).α ≠ 0) :
    ‖(craigIter A b j).v‖ = 1 := by
  classical
  cases j <;> [dsimp [craigIter, craigInit] at hα ⊢; dsimp [craigIter, craigStep] at hα ⊢] <;>
    exact norm_normalize_of_ne_zero hα

/-- The CRAIG Hestenes–Stiefel lower-bound estimator
`Δ^{CRAIG}_{ℓ:k} = ∑_{j=ℓ}^k ζ_{j+1} ^ 2` (`Section 3.3`, line 829). -/
def craigEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k, (craigIter A b (j + 1)).ζ ^ 2

/-- Definitional formula for `craigEstimate`. -/
theorem craigEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) :
    craigEstimate A b ℓ k = ∑ j ∈ Finset.Icc ℓ k, (craigIter A b (j + 1)).ζ ^ 2 := by
  rw [craigEstimate]

/-- Simplification rule for `craigEstimate`. -/
@[simp, grind =] theorem craigEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) :
    craigEstimate A b ℓ k = ∑ j ∈ Finset.Icc ℓ k, (craigIter A b (j + 1)).ζ ^ 2 :=
  craigEstimate_def A b ℓ k

/-- Nonnegativity of `craigEstimate`. -/
theorem craigEstimate_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) : 0 ≤ craigEstimate A b ℓ k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end AlgorithmCRAIG

/-! ### Section 3.3: Error Estimate in CRAIG and Bridge to `Matrix.craigIterate` -/

section HestenesStiefelCRAIG

/-- **CRAIG residual factorization (`Section 3.3`, line 809).** Without any global orthogonality
assumption, whenever `(craigIter A b i).α ≠ 0` for all `i < k`, the `k`-th CRAIG residual satisfies
`b - A.toEuclideanLin (craigIter A b k).x = -((craigIter A b k).ζ * (craigIter A b k).β) •
(craigIter A b k).u`. -/
theorem craigIter_residual_factorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (hα : ∀ i < k, (craigIter A b i).α ≠ 0) :
    b - A.toEuclideanLin (craigIter A b k).x =
      -((craigIter A b k).ζ * (craigIter A b k).β) • (craigIter A b k).u := by
  induction k with
  | zero =>
    rw [craigIter_zero, craigInit_x, craigInit_ζ, map_zero, sub_zero, neg_one_mul, neg_neg,
      ← craigIter_zero A b]; exact (craigIter_beta_smul_u A b).1.symm
  | succ j ih =>
    have hAv : A.toEuclideanLin (craigIter A b j).v =
        (craigIter A b (j + 1)).β • (craigIter A b (j + 1)).u +
          (craigIter A b j).α • (craigIter A b j).u := by
      rw [(craigIter_beta_smul_u A b).2 j, sub_add_cancel]
    rw [craigIter_succ, craigStep_x, map_add, map_smul, sub_add_eq_sub_sub,
      ih fun i hi ↦ hα i (Nat.lt_succ_of_lt hi), ← craigIter_succ A b j, hAv, smul_add,
      smul_smul, smul_smul, sub_add_eq_sub_sub, sub_right_comm, ← sub_smul,
      show -((craigIter A b j).ζ * (craigIter A b j).β) -
        (craigIter A b (j + 1)).ζ * (craigIter A b j).α = 0 by
          rw [craigIter_succ, craigStep_ζ]; field_simp [hα j (Nat.lt_succ_self j)]; ring,
      zero_smul, zero_sub, ← neg_smul]

/-- **CRAIG error-residual relation (`Section 3.3`, line 809).** When `A.toEuclideanLin x = b`
and `(craigIter A b i).α ≠ 0` for all `i < k`,
`A.toEuclideanLin (x - (craigIter A b k).x) = -(ζ_k * β_{k+1}) • u_{k+1}`. -/
theorem craigIter_apply_sub_eq_of_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (k : ℕ) (hα : ∀ i < k, (craigIter A b i).α ≠ 0) :
    A.toEuclideanLin (x - (craigIter A b k).x) =
      -((craigIter A b k).ζ * (craigIter A b k).β) • (craigIter A b k).u := by
  rw [map_sub, hx]; exact craigIter_residual_factorization A b k hα

/-- **CRAIG error-residual relation (`Section 3.3`, line 809).** Under a `k`-step Golub–Kahan
lower bidiagonalization (`0 < k`) starting at `b - A *ᵥ x₀` with `∀ i, α i ≠ 0`, for any exact
solution `x` of `A *ᵥ x = b`,
`A *ᵥ (x - Matrix.craigIterate x₀ V β₁ α β) = -(ζ_{k-1} * βNext) • uNext`. -/
theorem craigIterate_mulVec_sub_eq {m n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext)
    (hα : ∀ i, α i ≠ 0) (hx : A *ᵥ x = b) :
    A *ᵥ (x - Matrix.craigIterate x₀ V β₁ α β) =
      -(Matrix.craigCoeff β₁ α β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ * βNext) • uNext := by
  rw [Matrix.mulVec_sub, hx, Matrix.craigIterate_residual hk hGK hα]

/-- **Finite-precision CRAIG error-drop identity (`Section 3.3`, lines 801–816).** Whenever
`x_k - x_{k-1} = ζ_k • v_k`, `‖v_k‖ = 1`, `x_{k-1} = Aᵀ.toEuclideanLin y_{k-1}`,
`x_k = Aᵀ.toEuclideanLin y_k`, `y_k - y_{k-1} = ζ_k • d_k`, and
`A.toEuclideanLin (x - x_k) = -(ζ_k * β_{k+1}) • u_{k+1}`, we have
`‖x - x_{k-1}‖ ^ 2 - ‖x - x_k‖ ^ 2 = ζ_k ^ 2 * (1 - 2 * β_{k+1} * ⟪d_k, u_{k+1}⟫_ℝ)`. -/
theorem craig_norm_sub_sq_sub_of_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x x_prev x_k : EuclideanSpace ℝ (Fin n)} {y_prev y_k d_k u_next : EuclideanSpace ℝ (Fin m)}
    {v_k : EuclideanSpace ℝ (Fin n)} {ζ_k β_next : ℝ}
    (hx_step : x_k - x_prev = ζ_k • v_k) (hv_norm : ‖v_k‖ = 1)
    (hx_prev : x_prev = Aᵀ.toEuclideanLin y_prev) (hx_k : x_k = Aᵀ.toEuclideanLin y_k)
    (hy_step : y_k - y_prev = ζ_k • d_k)
    (hres : A.toEuclideanLin (x - x_k) = -(ζ_k * β_next) • u_next) :
    ‖x - x_prev‖ ^ 2 - ‖x - x_k‖ ^ 2 = ζ_k ^ 2 * (1 - 2 * β_next * ⟪d_k, u_next⟫_ℝ) := by
  have h1 : x_k - x_prev = A.toEuclideanLin.adjoint (y_k - y_prev) := by
    rw [hx_k, hx_prev, ← map_sub, show Aᵀ = A.conjTranspose from rfl,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [norm_sub_sq_sub_succ x x_prev x_k, show ‖x_k - x_prev‖ ^ 2 = ζ_k ^ 2 by
      rw [hx_step, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv_norm, one_pow, mul_one],
    show ⟪x_k - x_prev, x - x_k⟫_ℝ = -ζ_k ^ 2 * β_next * ⟪d_k, u_next⟫_ℝ by
      rw [h1, LinearMap.adjoint_inner_left, hy_step, hres,
        real_inner_smul_left, real_inner_smul_right]; ring]
  ring

/-- **Finite-precision CRAIG error-drop identity along `craigIter` (`Section 3.3`, lines
801–816).** Whenever `A.toEuclideanLin x = b` and `(craigIter A b i).α ≠ 0` for all `i ≤ j`,
`‖x - st_j.x‖ ^ 2 - ‖x - st_{j+1}.x‖ ^ 2 = st_{j+1}.ζ ^ 2 * (1 - 2 * st_{j+1}.β *
⟪st_{j+1}.d, st_{j+1}.u⟫_ℝ)`. -/
theorem craigIter_norm_sub_sq_sub_succ_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (j : ℕ) (hα : ∀ i ≤ j, (craigIter A b i).α ≠ 0) :
    ‖x - (craigIter A b j).x‖ ^ 2 - ‖x - (craigIter A b (j + 1)).x‖ ^ 2 =
      (craigIter A b (j + 1)).ζ ^ 2 *
        (1 - 2 * (craigIter A b (j + 1)).β *
          ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ) :=
  craig_norm_sub_sq_sub_of_step A (by rw [craigIter_succ, craigStep_x, add_sub_cancel_left])
    (norm_craigIter_v_eq_one A b (hα j le_rfl))
    (craigIter_transpose_y_eq_x A b j).symm (craigIter_transpose_y_eq_x A b (j + 1)).symm
    (by rw [craigIter_succ, craigStep_y, add_sub_cancel_left])
    (craigIter_apply_sub_eq_of_eq A hx (j + 1) fun i hi ↦ hα i (Nat.lt_succ_iff.mp hi))

/-- **Single-step CRAIG squared-error drop under local orthogonality (`Section 3.3`, line 821).**
When `A.toEuclideanLin x = b`, `(craigIter A b i).α ≠ 0` for all `i ≤ j`, and local orthogonality
`⟪st_{j+1}.d, st_{j+1}.u⟫_ℝ = 0` holds, `‖x - st_j.x‖ ^ 2 - ‖x - st_{j+1}.x‖ ^ 2 = st_{j+1}.ζ ^ 2`.
-/
theorem craigIter_norm_sub_sq_sub_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (j : ℕ) (hα : ∀ i ≤ j, (craigIter A b i).α ≠ 0)
    (horth : ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ = 0) :
    ‖x - (craigIter A b j).x‖ ^ 2 - ‖x - (craigIter A b (j + 1)).x‖ ^ 2 =
      (craigIter A b (j + 1)).ζ ^ 2 := by
  rw [craigIter_norm_sub_sq_sub_succ_eq A hx j hα, horth, mul_zero, sub_zero, mul_one]

/-- **CRAIG Hestenes–Stiefel telescoping identity (`Section 3.3`, line 825).** When
`A.toEuclideanLin x = b`, `(craigIter A b i).α ≠ 0` for all `i ≤ k`, and local orthogonality
`⟪d_{j+1}, u_{j+1}⟫_ℝ = 0` holds for all `j ∈ Finset.Icc ℓ k` (`ℓ ≤ k`),
`‖x - x_ℓ‖ ^ 2 = craigEstimate A b ℓ k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem craigIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hα : ∀ i ≤ k, (craigIter A b i).α ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ k,
      ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ = 0) :
    ‖x - (craigIter A b ℓ).x‖ ^ 2 =
      craigEstimate A b ℓ k + ‖x - (craigIter A b (k + 1)).x‖ ^ 2 := by
  induction k, hℓk using Nat.le_induction with
  | base =>
    rw [craigEstimate_def, Finset.Icc_self, Finset.sum_singleton]
    linarith [craigIter_norm_sub_sq_sub_succ A hx ℓ hα
      (horth ℓ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))]
  | succ k hℓk ih =>
    rw [show craigEstimate A b ℓ (k + 1) =
        craigEstimate A b ℓ k + (craigIter A b (k + 1 + 1)).ζ ^ 2 from by
      simp only [craigEstimate_def]; exact Finset.sum_Icc_succ_top (Nat.le_succ_of_le hℓk) _]
    linarith [ih (fun i hi ↦ hα i (Nat.le_succ_of_le hi))
        (fun j hj ↦ horth j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj)),
      craigIter_norm_sub_sq_sub_succ A hx (k + 1) hα
        (horth (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hℓk, le_rfl⟩))]

/-- **Lower-bound property of the CRAIG estimator (`Section 3.3`, line 829).** Under the hypotheses
of `craigIter_hestenes_stiefel_telescoping`, `craigEstimate A b ℓ k ≤ ‖x - x_ℓ‖ ^ 2`. -/
theorem craigEstimate_le_norm_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hα : ∀ i ≤ k, (craigIter A b i).α ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ k,
      ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ = 0) :
    craigEstimate A b ℓ k ≤ ‖x - (craigIter A b ℓ).x‖ ^ 2 := by
  linarith [craigIter_hestenes_stiefel_telescoping A hx hℓk hα horth,
    sq_nonneg ‖x - (craigIter A b (k + 1)).x‖]

/-- **Zero-initial-guess CRAIG Hestenes–Stiefel identity (`Section 6`, line 1609).** Since
`(craigIter A b 0).x = 0`, `‖x‖ ^ 2 = craigEstimate A b 0 k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem craigIter_hestenes_stiefel_zero_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (k : ℕ) (hα : ∀ i ≤ k, (craigIter A b i).α ≠ 0)
    (horth : ∀ j ∈ Finset.Icc 0 k,
      ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ = 0) :
    ‖x‖ ^ 2 = craigEstimate A b 0 k + ‖x - (craigIter A b (k + 1)).x‖ ^ 2 := by
  have h := craigIter_hestenes_stiefel_telescoping A hx (Nat.zero_le k) hα horth
  rwa [craigIter_zero, craigInit_x, sub_zero] at h

/-- **Relative Euclidean error identity for CRAIG (`Section 6`, line 1609).** When `x ≠ 0`,
`‖x - x_{k+1}‖ ^ 2 / ‖x‖ ^ 2 = 1 - craigEstimate A b 0 k / ‖x‖ ^ 2`. -/
theorem craigIter_rel_error_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (hx0 : x ≠ 0) (k : ℕ) (hα : ∀ i ≤ k, (craigIter A b i).α ≠ 0)
    (horth : ∀ j ∈ Finset.Icc 0 k,
      ⟪(craigIter A b (j + 1)).d, (craigIter A b (j + 1)).u⟫_ℝ = 0) :
    ‖x - (craigIter A b (k + 1)).x‖ ^ 2 / ‖x‖ ^ 2 =
      1 - craigEstimate A b 0 k / ‖x‖ ^ 2 := by
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
  rw [eq_sub_iff_add_eq, ← add_div, add_comm,
    ← craigIter_hestenes_stiefel_zero_init A hx k hα horth, div_self hpos]

private theorem craigIter_d_inner_u_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {p : ℕ}
    (hu : ∀ t < p, ⟪(craigIter A b p).u, (craigIter A b t).u⟫_ℝ = 0) :
    ∀ r ≤ p, ⟪(craigIter A b r).d, (craigIter A b p).u⟫_ℝ = 0 := by
  intro r hr
  induction r with
  | zero => rw [craigIter_zero, craigInit_d, inner_zero_left]
  | succ r ih =>
    rw [craigIter_succ, craigStep_d, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_comm (craigIter A b p).u, hu r hr, ih (Nat.le_of_lt hr),
      mul_zero, sub_zero, mul_zero]

private theorem inner_eq_ite_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (h0 : ‖f 0‖ = 1) :
    ∀ i ≤ 0, ∀ j ≤ i, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0 := fun i hi j hj ↦ by
  obtain rfl := Nat.le_zero.mp hi; obtain rfl := Nat.le_zero.mp hj
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, real_inner_self_eq_norm_sq, h0, one_pow]

private theorem inner_eq_ite_of_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) {N : ℕ}
    (hprev : ∀ i ≤ N, ∀ j ≤ i, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0)
    (hself : ‖f (N + 1)‖ = 1) (horth : ∀ j ≤ N, ⟪f (N + 1), f j⟫_ℝ = 0) :
    ∀ i ≤ N + 1, ∀ j ≤ i, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0 := fun i hi j hj ↦ by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hprev i (Nat.lt_succ_iff.mp hlt) j hj
  · rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
      exact horth j (Nat.lt_succ_iff.mp hjlt)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, real_inner_self_eq_norm_sq, hself, one_pow]

private theorem craigIter_u_succ_inner_u_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {N : ℕ}
    (huN : ∀ i ≤ N, ∀ j ≤ i,
      ⟪(craigIter A b i).u, (craigIter A b j).u⟫_ℝ = if i = j then 1 else 0)
    (hvN : ∀ i ≤ N, ∀ j ≤ i,
      ⟪(craigIter A b i).v, (craigIter A b j).v⟫_ℝ = if i = j then 1 else 0) :
    ∀ j ≤ N, ⟪(craigIter A b (N + 1)).u, (craigIter A b j).u⟫_ℝ = 0 := by
  classical
  intro j hj
  by_cases hβ : (craigIter A b (N + 1)).β = 0
  · rw [show (craigIter A b (N + 1)).u = 0 from by
      dsimp [craigIter, craigStep] at hβ ⊢; exact ite_eq_left_iff.mpr fun h ↦ absurd hβ h,
      inner_zero_left]
  · have hmul : (craigIter A b (N + 1)).β *
        ⟪(craigIter A b (N + 1)).u, (craigIter A b j).u⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, (craigIter_beta_smul_u A b).2 N, inner_sub_left,
        real_inner_smul_left, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, show A.conjTranspose = Aᵀ from rfl]
      cases j with
      | zero =>
        rw [← (craigIter_alpha_smul_v A b).1, real_inner_smul_right,
          hvN N le_rfl 0 (Nat.zero_le N), huN N le_rfl 0 (Nat.zero_le N)]
        split_ifs with hN <;> [rw [hN]; skip] <;> ring
      | succ r =>
        have hAu : Aᵀ.toEuclideanLin (craigIter A b (r + 1)).u =
            (craigIter A b (r + 1)).α • (craigIter A b (r + 1)).v +
              (craigIter A b (r + 1)).β • (craigIter A b r).v := by
          rw [(craigIter_alpha_smul_v A b).2 r, sub_add_cancel]
        have hvr : ⟪(craigIter A b N).v, (craigIter A b r).v⟫_ℝ = 0 := by
          rw [hvN N le_rfl r (by omega), ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
        rw [hAu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hvN N le_rfl (r + 1) hj, huN N le_rfl (r + 1) hj, hvr]
        split_ifs with hrN <;> [rw [hrN]; skip] <;> ring
    exact (mul_eq_zero.mp hmul).resolve_left hβ

private theorem craigIter_exact_orthogonality_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (N : ℕ) (hα : ∀ i ≤ N, (craigIter A b i).α ≠ 0) :
    (∀ i ≤ N, ∀ j ≤ i,
      ⟪(craigIter A b i).u, (craigIter A b j).u⟫_ℝ = if i = j then 1 else 0) ∧
    (∀ i ≤ N, ∀ j ≤ i,
      ⟪(craigIter A b i).v, (craigIter A b j).v⟫_ℝ = if i = j then 1 else 0) ∧
    (∀ j ≤ N, ⟪(craigIter A b (N + 1)).u, (craigIter A b j).u⟫_ℝ = 0) := by
  induction N with
  | zero =>
    have hu0 := inner_eq_ite_zero (fun i ↦ (craigIter A b i).u)
      (norm_craigIter_u_eq_one A b (craigIter_beta_ne_zero_of_alpha_ne_zero A b (hα 0 le_rfl)))
    have hv0 := inner_eq_ite_zero (fun i ↦ (craigIter A b i).v)
      (norm_craigIter_v_eq_one A b (hα 0 le_rfl))
    exact ⟨hu0, hv0, craigIter_u_succ_inner_u_eq_zero A b hu0 hv0⟩
  | succ N ih =>
    obtain ⟨huN, hvN, hu_next⟩ := ih fun i hi ↦ hα i (Nat.le_succ_of_le hi)
    have hα1 := hα (N + 1) le_rfl
    have hu_succ := inner_eq_ite_of_step (fun i ↦ (craigIter A b i).u) huN
      (norm_craigIter_u_eq_one A b (craigIter_beta_ne_zero_of_alpha_ne_zero A b hα1)) hu_next
    have hv_succ := inner_eq_ite_of_step (fun i ↦ (craigIter A b i).v) hvN
      (norm_craigIter_v_eq_one A b hα1) fun j hj ↦ by
      have hAv : A.toEuclideanLin (craigIter A b j).v =
          (craigIter A b (j + 1)).β • (craigIter A b (j + 1)).u +
            (craigIter A b j).α • (craigIter A b j).u := by
        rw [(craigIter_beta_smul_u A b).2 j, sub_add_cancel]
      have hmul : (craigIter A b (N + 1)).α *
          ⟪(craigIter A b (N + 1)).v, (craigIter A b j).v⟫_ℝ = 0 := by
        rw [← real_inner_smul_left, (craigIter_alpha_smul_v A b).2 N, inner_sub_left,
          real_inner_smul_left, show Aᵀ = A.conjTranspose from rfl,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hAv,
          inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hu_next j hj, mul_zero, add_zero]
        by_cases hjN : j = N
        · subst hjN; rw [hu_succ (j + 1) le_rfl (j + 1) le_rfl, hvN j le_rfl j le_rfl]
          simp only [↓reduceIte, mul_one, sub_self]
        · rw [hu_next (j + 1) (by omega), hvN N le_rfl j hj,
            ite_eq_right_iff.mpr fun h ↦ False.elim (hjN h.symm)]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hα1
    exact ⟨hu_succ, hv_succ, craigIter_u_succ_inner_u_eq_zero A b hu_succ hv_succ⟩

/-- **Exact-arithmetic Golub–Kahan and local orthogonality for CRAIG (`Section 3.3`).** Whenever
`(craigIter A b i).α ≠ 0` for all `i ≤ k + 1` (which also forces `(craigIter A b i).β ≠ 0`), the
vectors `(craigIter A b i).u` and `(craigIter A b i).v` are orthonormal and
`⟪(craigIter A b i).d, (craigIter A b i).u⟫_ℝ = 0` for all `i ≤ k + 1` (in particular
`⟪(craigIter A b (k + 1)).d, (craigIter A b (k + 1)).u⟫_ℝ = 0`). -/
theorem craigIter_exact_orthogonality {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (hα : ∀ i ≤ k + 1, (craigIter A b i).α ≠ 0) :
    (∀ i ≤ k + 1, ∀ j ≤ i,
      ⟪(craigIter A b i).u, (craigIter A b j).u⟫_ℝ = if i = j then 1 else 0) ∧
    (∀ i ≤ k + 1, ∀ j ≤ i,
      ⟪(craigIter A b i).v, (craigIter A b j).v⟫_ℝ = if i = j then 1 else 0) ∧
    (∀ i ≤ k + 1, ⟪(craigIter A b i).d, (craigIter A b i).u⟫_ℝ = 0) := by
  obtain ⟨hu, hv, _⟩ := craigIter_exact_orthogonality_aux A b (k + 1) hα
  refine ⟨hu, hv, fun i hi ↦ craigIter_d_inner_u_eq_zero A b (fun t ht ↦ ?_) i le_rfl⟩
  rw [hu i hi t (Nat.le_of_lt ht), ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

/-- **Exact-arithmetic CRAIG Hestenes–Stiefel telescoping (`Section 3.3`, line 825).** In exact
arithmetic, whenever `A.toEuclideanLin x = b` and `(craigIter A b i).α ≠ 0` for all `i ≤ k`,
`‖x - (craigIter A b ℓ).x‖ ^ 2 = craigEstimate A b ℓ k + ‖x - (craigIter A b (k + 1)).x‖ ^ 2`
without any external orthogonality assumption. -/
theorem craigIter_exact_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hα : ∀ i ≤ k, (craigIter A b i).α ≠ 0) :
    ‖x - (craigIter A b ℓ).x‖ ^ 2 =
      craigEstimate A b ℓ k + ‖x - (craigIter A b (k + 1)).x‖ ^ 2 := by
  refine craigIter_hestenes_stiefel_telescoping A hx hℓk hα fun j hj ↦ ?_
  have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
  have ⟨_, _, hnext⟩ := craigIter_exact_orthogonality_aux A b j fun i hi ↦ hα i (le_trans hi hjle)
  exact craigIter_d_inner_u_eq_zero A b (fun t ht ↦ hnext t (Nat.lt_succ_iff.mp ht)) (j + 1) le_rfl

end HestenesStiefelCRAIG

end Papers.arxiv_2305_02044
