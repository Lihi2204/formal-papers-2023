module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Mozaffari, Sikan Li, Zhao Zhang,
   Maryam Mehri Dehnavi, "MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer Using Rank-1
   Updates", arXiv:2306.01685 (v1), https://arxiv.org/abs/2306.01685. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_01685.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Stabilized Kronecker Preconditioning, First-Order Loss Reduction, and Scheduling in MKOR

Formalizes the exploding-gradient stabilization identity, Kronecker preconditioner positive
definiteness, first-order Taylor loss reduction (Lemma 3.3) together with nonlinear local descent,
hybrid MKOR-H step selection, the knee-point learning-rate scheduler, and intended-domain quadratic
Hessian witnesses and counterexamples for *MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer
Using Rank-1 Updates* (`arXiv:2306.01685v1`), under standard Lean axioms inside
`namespace Papers.arxiv_2306_01685`.

## Main declarations

* `Papers.arxiv_2306_01685.convexIdentityMix`,
  `Papers.arxiv_2306_01685.normStabilize_eq_ite_convexIdentityMix`,
  `Papers.arxiv_2306_01685.stabilizedPrecondition_eq`,
  `Papers.arxiv_2306_01685.stabilizedKronecker`,
  `Papers.arxiv_2306_01685.stabilizedKronecker_eq`,
  `Papers.arxiv_2306_01685.stabilizedKronecker_mulVec_vec`
* `Papers.arxiv_2306_01685.convexIdentityMix_posSemidef`,
  `Papers.arxiv_2306_01685.convexIdentityMix_posDef`,
  `Papers.arxiv_2306_01685.convexIdentityMix_posDef_of_posSemidef_of_lt_one`,
  `Papers.arxiv_2306_01685.kronecker_convexIdentityMix_posDef_of_posSemidef_of_lt_one`,
  `Papers.arxiv_2306_01685.stabilizedKronecker_posDef`
* `Papers.arxiv_2306_01685.firstOrderTaylor`,
  `Papers.arxiv_2306_01685.firstOrderTaylor_sub_eq_sub_inner`,
  `Papers.arxiv_2306_01685.stabilizedStep`,
  `Papers.arxiv_2306_01685.firstOrderTaylor_stabilizedStep_sub`,
  `Papers.arxiv_2306_01685.firstOrderTaylor_stabilizedStep_le`,
  `Papers.arxiv_2306_01685.firstOrderTaylor_stabilizedStep_lt`,
  `Papers.arxiv_2306_01685.firstOrderTaylor_stabilizedStep_lt_iff`,
  `Papers.arxiv_2306_01685.eventually_loss_lt_stabilizedStep`
* `Papers.arxiv_2306_01685.mkorHybridSelect`,
  `Papers.arxiv_2306_01685.mkorHybridSelect_mkorLayerDelta`,
  `Papers.arxiv_2306_01685.isKneePoint`, `Papers.arxiv_2306_01685.kneePointLr`,
  `Papers.arxiv_2306_01685.kneePointLr_le_self`
* `Papers.arxiv_2306_01685.kroneckerQuadLoss`,
  `Papers.arxiv_2306_01685.hasGradientAt_kroneckerQuadLoss`,
  `Papers.arxiv_2306_01685.differentiable_kroneckerQuadLoss`,
  `Papers.arxiv_2306_01685.gradient_kroneckerQuadLoss`,
  `Papers.arxiv_2306_01685.fderiv_gradient_kroneckerQuadLoss`,
  `Papers.arxiv_2306_01685.exists_lemma33_intended_domain_witness`
* `Papers.arxiv_2306_01685.exists_stationary_counterexample_lemma33`,
  `Papers.arxiv_2306_01685.exists_zeta_gt_one_counterexample_lemma33`,
  `Papers.arxiv_2306_01685.exists_stabilizedKronecker_ne_unscaled_one`,
  `Papers.arxiv_2306_01685.exists_convexIdentityMix_inv_ne`

## Source correspondence

Formalizes `arXiv:2306.01685v1`:
* `src/formulation.tex` lines 182–186 (`\subsection{Hybrid MKOR}`)
* `src/learning_rate.tex` `\label{subsection:exploding_gradient}`, `\label{lemma:loss_reduction}`
* `src/appendix.tex` §8.13 `\label{subsection:knee_point_scheduler}` (lines 366–373) and §8.14
  lines 399–421 (`\label{eq:taylor_expansion}`,
  Equations (17)–(19))

## Formalization Notes

Statement discrepancies in `src/learning_rate.tex` and `src/appendix.tex` of `arXiv:2306.01685v1`
repaired here with compiling `Fin 2` / `Fin 2 × Fin 2` counterexamples (see
`README.md#formalization-notes`):
1. Equations (7)–(8) mix `L_t^m, R_t^m` with `I`, whereas Algorithm 1 lines 6–7, Equation (9), and
   Lemma 3.3 mix the inverse factors `L^{-1}, R^{-1}`; inversion does not commute with
   `convexIdentityMix` (`exists_convexIdentityMix_inv_ne`).
2. Equation (18) writes trailing `+ I` instead of `+ (1 - \zeta)^2 I`
   (`exists_stabilizedKronecker_ne_unscaled_one`, `stabilizedKronecker_eq`).
3. Lemma 3.3 omits `-` in the inline first-order Taylor formula
   (clarified in Equation (17)) and states strict decrease `<`
   without bounding `\zeta` in `[0, 1]` or excluding stationary points `\nabla \mathcal{L}(w_0) = 0`
   (`exists_stationary_counterexample_lemma33`, `exists_zeta_gt_one_counterexample_lemma33`). Weak
   decrease holds across all points for invertible positive-definite `L, R` and `\zeta \in [0, 1]`
   (`firstOrderTaylor_stabilizedStep_le`), and strict decrease holds if and only if
   `\nabla \mathcal{L}(w_0) \neq 0` (`firstOrderTaylor_stabilizedStep_lt`,
   `firstOrderTaylor_stabilizedStep_lt_iff`).
-/

public section

namespace Papers.arxiv_2306_01685

open Filter Matrix
open scoped Gradient InnerProductSpace Kronecker Topology

/-! ### 1. Convex Identity Mixing and Stabilized Kronecker Preconditioner Expansion -/

section ConvexIdentityMix

variable {m n : Type*}

/-- Convex combination `ζ • M + (1 - ζ) • 1` interpolating a square matrix `M` with `1`. -/
def convexIdentityMix [DecidableEq m] (ζ : ℝ) (M : Matrix m m ℝ) : Matrix m m ℝ :=
  ζ • M + (1 - ζ) • 1

theorem convexIdentityMix_def [DecidableEq m] (ζ : ℝ) (M : Matrix m m ℝ) :
    convexIdentityMix ζ M = ζ • M + (1 - ζ) • 1 := by rfl

@[simp, grind =]
theorem convexIdentityMix_zero [DecidableEq m] (M : Matrix m m ℝ) :
    convexIdentityMix 0 M = 1 := by simp [convexIdentityMix_def]

@[simp, grind =]
theorem convexIdentityMix_one [DecidableEq m] (M : Matrix m m ℝ) :
    convexIdentityMix 1 M = M := by simp [convexIdentityMix_def]

/-- `convexIdentityMix` preserves matrix symmetry. -/
theorem convexIdentityMix_isSymm [DecidableEq m] (ζ : ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm) :
    (convexIdentityMix ζ M).IsSymm := by
  rw [convexIdentityMix_def]
  exact (hM.smul ζ).add (isSymm_one.smul (1 - ζ))

/-- `normStabilize ε ζ X` applies `convexIdentityMix ζ X` whenever `ε < X.maxNorm`. -/
theorem normStabilize_eq_ite_convexIdentityMix [Fintype m] [DecidableEq m]
    (ε ζ : ℝ) (X : Matrix m m ℝ) :
    normStabilize ε ζ X = if ε < X.maxNorm then convexIdentityMix ζ X else X := by
  rw [normStabilize_def, convexIdentityMix_def]

/-- Four-term decomposition of two-sided stabilized preconditioning
`convexIdentityMix ζ L⁻¹ * G * convexIdentityMix ζ R⁻¹` into full Kronecker-factored, left-only,
right-only, and unpreconditioned gradient terms. -/
theorem stabilizedPrecondition_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) (G : Matrix m n ℝ) :
    convexIdentityMix ζ L⁻¹ * G * convexIdentityMix ζ R⁻¹ =
      ζ ^ 2 • (L⁻¹ * G * R⁻¹) + (ζ * (1 - ζ)) • (L⁻¹ * G) +
        (ζ * (1 - ζ)) • (G * R⁻¹) + (1 - ζ) ^ 2 • G := by
  rw [convexIdentityMix_def, convexIdentityMix_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Stabilized Kronecker inverse preconditioner
`(ζ • L⁻¹ + (1 - ζ) • 1) ⊗ₖ (ζ • R⁻¹ + (1 - ζ) • 1)` on `m × n`. -/
noncomputable def stabilizedKronecker [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) : Matrix (m × n) (m × n) ℝ :=
  convexIdentityMix ζ L⁻¹ ⊗ₖ convexIdentityMix ζ R⁻¹

theorem stabilizedKronecker_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) :
    stabilizedKronecker ζ L R = convexIdentityMix ζ L⁻¹ ⊗ₖ convexIdentityMix ζ R⁻¹ := by rfl

@[simp, grind =]
theorem stabilizedKronecker_zero [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (L : Matrix m m ℝ) (R : Matrix n n ℝ) :
    stabilizedKronecker 0 L R = 1 := by simp [stabilizedKronecker_def]

@[simp, grind =]
theorem stabilizedKronecker_one [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (L : Matrix m m ℝ) (R : Matrix n n ℝ) :
    stabilizedKronecker 1 L R = L⁻¹ ⊗ₖ R⁻¹ := by simp [stabilizedKronecker_def]

/-- Four-term expansion of `stabilizedKronecker ζ L R` into `L⁻¹ ⊗ₖ R⁻¹`, `L⁻¹ ⊗ₖ 1`, `1 ⊗ₖ R⁻¹`,
and `(1 - ζ) ^ 2 • 1`. -/
theorem stabilizedKronecker_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) :
    stabilizedKronecker ζ L R =
      ζ ^ 2 • (L⁻¹ ⊗ₖ R⁻¹) + (ζ * (1 - ζ)) • (L⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) +
        (ζ * (1 - ζ)) • ((1 : Matrix m m ℝ) ⊗ₖ R⁻¹) +
        (1 - ζ) ^ 2 • (1 : Matrix (m × n) (m × n) ℝ) := by
  rw [← one_kronecker_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [stabilizedKronecker_def, convexIdentityMix_def, Matrix.add_apply, Matrix.smul_apply,
    kronecker_apply, smul_eq_mul]
  ring

/-- Column-stacking vectorization identity relating `stabilizedKronecker ζ R L *ᵥ G.vec` to
`(convexIdentityMix ζ L⁻¹ * G * convexIdentityMix ζ R⁻¹).vec` when `R` is symmetric. -/
theorem stabilizedKronecker_mulVec_vec [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ζ : ℝ) (L : Matrix m m ℝ) {R : Matrix n n ℝ} (hR : R.IsSymm) (G : Matrix m n ℝ) :
    stabilizedKronecker ζ R L *ᵥ G.vec =
      (convexIdentityMix ζ L⁻¹ * G * convexIdentityMix ζ R⁻¹).vec := by
  rw [stabilizedKronecker_def, kronecker_mulVec_vec, (convexIdentityMix_isSymm ζ hR.inv).eq]

end ConvexIdentityMix

/-! ### 2. Positive (Semi-)Definiteness of Stabilized Kronecker Preconditioners -/

section PosDefStabilized

variable {m n : Type*}

/-- If `M` is positive semidefinite and `ζ ∈ Set.Icc 0 1`, then `convexIdentityMix ζ M` is positive
semidefinite. -/
theorem convexIdentityMix_posSemidef [DecidableEq m] {M : Matrix m m ℝ} {ζ : ℝ}
    (hM : M.PosSemidef) (hζ : ζ ∈ Set.Icc 0 1) : (convexIdentityMix ζ M).PosSemidef := by
  rw [convexIdentityMix_def]
  exact (hM.smul hζ.1).add (PosSemidef.one.smul (sub_nonneg.mpr hζ.2))

/-- If `M` is positive definite and `ζ ∈ Set.Icc 0 1`, then `convexIdentityMix ζ M` is positive
definite. -/
theorem convexIdentityMix_posDef [DecidableEq m] {M : Matrix m m ℝ} {ζ : ℝ}
    (hM : M.PosDef) (hζ : ζ ∈ Set.Icc 0 1) : (convexIdentityMix ζ M).PosDef := by
  rw [convexIdentityMix_def]
  rcases eq_or_lt_of_le hζ.1 with rfl | hζpos
  · simp [PosDef.one]
  · exact (hM.smul hζpos).add_posSemidef (PosSemidef.one.smul (sub_nonneg.mpr hζ.2))

/-- If `M` is positive semidefinite and `0 ≤ ζ < 1`, then `convexIdentityMix ζ M` is strictly
positive definite. -/
theorem convexIdentityMix_posDef_of_posSemidef_of_lt_one [DecidableEq m] {M : Matrix m m ℝ}
    {ζ : ℝ} (hM : M.PosSemidef) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) : (convexIdentityMix ζ M).PosDef := by
  rw [convexIdentityMix_def]
  exact PosDef.posSemidef_add (hM.smul hζ₀) (PosDef.one.smul (sub_pos.mpr hζ₁))

/-- For direct positive-semidefinite inverse-factor approximations `Linv` and `Rinv` and
`0 ≤ ζ < 1`, `convexIdentityMix ζ Linv ⊗ₖ convexIdentityMix ζ Rinv` is positive definite without
matrix inversion. -/
theorem kronecker_convexIdentityMix_posDef_of_posSemidef_of_lt_one
    [Finite m] [DecidableEq m] [Finite n] [DecidableEq n]
    {Linv : Matrix m m ℝ} {Rinv : Matrix n n ℝ} {ζ : ℝ}
    (hL : Linv.PosSemidef) (hR : Rinv.PosSemidef) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) :
    (convexIdentityMix ζ Linv ⊗ₖ convexIdentityMix ζ Rinv).PosDef :=
  (convexIdentityMix_posDef_of_posSemidef_of_lt_one hL hζ₀ hζ₁).kronecker
    (convexIdentityMix_posDef_of_posSemidef_of_lt_one hR hζ₀ hζ₁)

/-- If `L` and `R` are positive definite and `ζ ∈ Set.Icc 0 1`, then `stabilizedKronecker ζ L R` is
positive definite. -/
theorem stabilizedKronecker_posDef [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {L : Matrix m m ℝ} {R : Matrix n n ℝ} {ζ : ℝ}
    (hL : L.PosDef) (hR : R.PosDef) (hζ : ζ ∈ Set.Icc 0 1) :
    (stabilizedKronecker ζ L R).PosDef := by
  rw [stabilizedKronecker_def]
  exact (convexIdentityMix_posDef hL.inv hζ).kronecker (convexIdentityMix_posDef hR.inv hζ)

end PosDefStabilized

/-! ### 3. First-Order Taylor Loss Reduction and Nonlinear Local Descent -/

section LossReduction

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- First-order Taylor approximation `loss w₀ + fderiv ℝ loss w₀ (w - w₀)` around `w₀`. -/
noncomputable def firstOrderTaylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss : E → ℝ) (w₀ w : E) : ℝ :=
  loss w₀ + fderiv ℝ loss w₀ (w - w₀)

theorem firstOrderTaylor_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss : E → ℝ) (w₀ w : E) :
    firstOrderTaylor loss w₀ w = loss w₀ + fderiv ℝ loss w₀ (w - w₀) := by rfl

@[simp, grind =]
theorem firstOrderTaylor_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss : E → ℝ) (w₀ : E) :
    firstOrderTaylor loss w₀ w₀ = loss w₀ := by simp [firstOrderTaylor_def]

/-- For `loss` differentiable at `w₀` on a real Hilbert space, evaluating `firstOrderTaylor loss w₀`
at `w₀ - Δw` subtracts `⟪∇ loss w₀, Δw⟫_ℝ`. -/
theorem firstOrderTaylor_sub_eq_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → ℝ} {w₀ : E}
    (hloss : DifferentiableAt ℝ loss w₀) (Δw : E) :
    firstOrderTaylor loss w₀ (w₀ - Δw) = loss w₀ - ⟪∇ loss w₀, Δw⟫_ℝ := by
  rw [firstOrderTaylor_def, (hasGradientAt_iff_hasFDerivAt.mp hloss.hasGradientAt).fderiv,
    sub_sub_cancel_left, ContinuousLinearMap.map_neg, InnerProductSpace.toDual_apply_apply,
    sub_eq_add_neg]

/-- Stabilized Kronecker-preconditioned gradient step
`WithLp.toLp 2 (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp)` on `EuclideanSpace ℝ (m × n)`. -/
noncomputable def stabilizedStep {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ)
    (loss : EuclideanSpace ℝ (m × n) → ℝ) (w₀ : EuclideanSpace ℝ (m × n)) :
    EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp)

theorem stabilizedStep_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ)
    (loss : EuclideanSpace ℝ (m × n) → ℝ) (w₀ : EuclideanSpace ℝ (m × n)) :
    stabilizedStep ζ L R loss w₀ =
      WithLp.toLp 2 (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp) := by rfl

/-- Exact quadratic-form expression for the change in `firstOrderTaylor` under `stabilizedStep` for
`loss` differentiable at `w₀`. -/
theorem firstOrderTaylor_stabilizedStep_sub {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ζ : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ)
    {loss : EuclideanSpace ℝ (m × n) → ℝ} {w₀ : EuclideanSpace ℝ (m × n)}
    (hloss : DifferentiableAt ℝ loss w₀) :
    firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) - loss w₀ =
      -((∇ loss w₀).ofLp ⬝ᵥ (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp)) := by
  rw [firstOrderTaylor_sub_eq_sub_inner hloss, stabilizedStep_def, euclidean_inner_eq_dotProduct,
    WithLp.ofLp_toLp, sub_sub_cancel_left]

/-- Non-increase of `firstOrderTaylor` along `stabilizedStep` for any differentiable `loss` at
`w₀`, positive-definite `L`, `R`, and `ζ ∈ Set.Icc 0 1` (including stationary points). -/
theorem firstOrderTaylor_stabilizedStep_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m m ℝ} {R : Matrix n n ℝ} {ζ : ℝ}
    {loss : EuclideanSpace ℝ (m × n) → ℝ} {w₀ : EuclideanSpace ℝ (m × n)}
    (hloss : DifferentiableAt ℝ loss w₀) (hL : L.PosDef) (hR : R.PosDef) (hζ : ζ ∈ Set.Icc 0 1) :
    firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) ≤ loss w₀ := by
  have hP := (stabilizedKronecker_posDef hL hR hζ).posSemidef
  have hquad : 0 ≤ (∇ loss w₀).ofLp ⬝ᵥ (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp) := by
    simpa using hP.dotProduct_mulVec_nonneg (∇ loss w₀).ofLp
  linarith [firstOrderTaylor_stabilizedStep_sub ζ L R hloss]

/-- Strict reduction of `firstOrderTaylor` along `stabilizedStep` when `loss` is differentiable at
`w₀`, `L` and `R` are positive definite, `ζ ∈ Set.Icc 0 1`, and `∇ loss w₀ ≠ 0`. -/
theorem firstOrderTaylor_stabilizedStep_lt {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m m ℝ} {R : Matrix n n ℝ} {ζ : ℝ}
    {loss : EuclideanSpace ℝ (m × n) → ℝ} {w₀ : EuclideanSpace ℝ (m × n)}
    (hloss : DifferentiableAt ℝ loss w₀) (hL : L.PosDef) (hR : R.PosDef) (hζ : ζ ∈ Set.Icc 0 1)
    (hg : ∇ loss w₀ ≠ 0) :
    firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) < loss w₀ := by
  have hP := stabilizedKronecker_posDef hL hR hζ
  have hne : (∇ loss w₀).ofLp ≠ 0 := fun h ↦ hg ((WithLp.ofLp_eq_zero 2).mp h)
  have hquad : 0 < (∇ loss w₀).ofLp ⬝ᵥ (stabilizedKronecker ζ L R *ᵥ (∇ loss w₀).ofLp) := by
    simpa using hP.dotProduct_mulVec_pos hne
  linarith [firstOrderTaylor_stabilizedStep_sub ζ L R hloss]

/-- For `loss` differentiable at `w₀`, positive-definite `L`, `R`, and `ζ ∈ Set.Icc 0 1`,
`firstOrderTaylor` strictly decreases along `stabilizedStep` if and only if `∇ loss w₀ ≠ 0`. -/
theorem firstOrderTaylor_stabilizedStep_lt_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m m ℝ} {R : Matrix n n ℝ} {ζ : ℝ}
    {loss : EuclideanSpace ℝ (m × n) → ℝ} {w₀ : EuclideanSpace ℝ (m × n)}
    (hloss : DifferentiableAt ℝ loss w₀) (hL : L.PosDef) (hR : R.PosDef) (hζ : ζ ∈ Set.Icc 0 1) :
    firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) < loss w₀ ↔ ∇ loss w₀ ≠ 0 := by
  refine ⟨fun hlt hg ↦ ?_, firstOrderTaylor_stabilizedStep_lt hloss hL hR hζ⟩
  have hstep : stabilizedStep ζ L R loss w₀ = 0 := by simp [stabilizedStep_def, hg]
  rw [hstep, sub_zero, firstOrderTaylor_self] at hlt
  exact lt_irrefl _ hlt

private lemma eventually_loss_lt_of_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → ℝ} {w₀ Δw : E}
    (hloss : DifferentiableAt ℝ loss w₀) (hpos : 0 < ⟪∇ loss w₀, Δw⟫_ℝ) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), loss (w₀ - α • Δw) < loss w₀ := by
  have hΔnorm : 0 < ‖Δw‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hpos
  have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hloss.hasGradientAt
  set ε : ℝ := ⟪∇ loss w₀, Δw⟫_ℝ / (2 * ‖Δw‖)
  have hε : 0 < ε := div_pos hpos (mul_pos zero_lt_two hΔnorm)
  have hcont : Continuous fun α : ℝ ↦ (-α) • Δw := by fun_prop
  have htend : Tendsto (fun α : ℝ ↦ (-α) • Δw) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
    simpa using hcont.tendsto 0
  rw [eventually_nhdsWithin_iff]
  filter_upwards [htend.eventually (ho.bound hε)] with α hα hαpos
  rw [Set.mem_Ioi] at hαpos
  have hle : loss (w₀ + (-α) • Δw) - loss w₀ - ⟪∇ loss w₀, (-α) • Δw⟫_ℝ ≤ ε * ‖(-α) • Δw‖ :=
    (le_abs_self _).trans hα
  have h2 : ‖(-α) • Δw‖ = α * ‖Δw‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hαpos.le]
  have h3 : ⟪∇ loss w₀, (-α) • Δw⟫_ℝ = -(α * ⟪∇ loss w₀, Δw⟫_ℝ) := by
    rw [real_inner_smul_right, neg_mul]
  rw [h3, h2, neg_smul, ← sub_eq_add_neg w₀ (α • Δw), sub_neg_eq_add] at hle
  have hεmul : ε * (α * ‖Δw‖) = α * ⟪∇ loss w₀, Δw⟫_ℝ / 2 := by
    dsimp [ε]
    field_simp [hΔnorm.ne']
  have half_pos : 0 < α * ⟪∇ loss w₀, Δw⟫_ℝ / 2 := by positivity
  linarith

/-- True nonlinear local descent: if `loss` is differentiable at `w₀`, `L` and `R` are positive
definite, `ζ ∈ Set.Icc 0 1`, and `∇ loss w₀ ≠ 0`, then
`loss (w₀ - α • stabilizedStep ζ L R loss w₀) < loss w₀` for all sufficiently small `α > 0`. -/
theorem eventually_loss_lt_stabilizedStep {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m m ℝ} {R : Matrix n n ℝ} {ζ : ℝ}
    {loss : EuclideanSpace ℝ (m × n) → ℝ} {w₀ : EuclideanSpace ℝ (m × n)}
    (hloss : DifferentiableAt ℝ loss w₀) (hL : L.PosDef) (hR : R.PosDef)
    (hζ : ζ ∈ Set.Icc 0 1) (hg : ∇ loss w₀ ≠ 0) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), loss (w₀ - α • stabilizedStep ζ L R loss w₀) < loss w₀ := by
  refine eventually_loss_lt_of_inner_pos hloss ?_
  have hlt := firstOrderTaylor_stabilizedStep_lt hloss hL hR hζ hg
  rw [firstOrderTaylor_sub_eq_sub_inner hloss] at hlt
  linarith

end LossReduction

/-! ### 4. Hybrid MKOR-H Switching and Knee-Point Learning-Rate Scheduler -/

section HybridAndScheduler

/-- Hybrid MKOR-H step selector: retains `secondOrderStep` while `threshold ≤ rate` and falls back
to `firstOrderStep` once loss reduction flattens. -/
noncomputable def mkorHybridSelect {α : Type*} (rate threshold : ℝ)
    (secondOrderStep firstOrderStep : α) : α :=
  if threshold ≤ rate then secondOrderStep else firstOrderStep

theorem mkorHybridSelect_def {α : Type*} (rate threshold : ℝ)
    (secondOrderStep firstOrderStep : α) :
    mkorHybridSelect rate threshold secondOrderStep firstOrderStep =
      if threshold ≤ rate then secondOrderStep else firstOrderStep := by rfl

theorem mkorHybridSelect_of_le {α : Type*} {rate threshold : ℝ} (h : threshold ≤ rate)
    (secondOrderStep firstOrderStep : α) :
    mkorHybridSelect rate threshold secondOrderStep firstOrderStep = secondOrderStep := by
  simp [mkorHybridSelect_def, h]

theorem mkorHybridSelect_of_lt {α : Type*} {rate threshold : ℝ} (h : rate < threshold)
    (secondOrderStep firstOrderStep : α) :
    mkorHybridSelect rate threshold secondOrderStep firstOrderStep = firstOrderStep := by
  simp [mkorHybridSelect_def, not_le.mpr h]

/-- Selecting between MKOR's second-order rescaled update and the raw first-order gradient via
`mkorHybridSelect` agrees with `mkorLayerDelta` driven by `decide (threshold ≤ rate)`. -/
theorem mkorHybridSelect_mkorLayerDelta {m n : Type*} [Fintype m] [Fintype n]
    (rate threshold : ℝ) (Linv : Matrix m m ℝ) (Rinv : Matrix n n ℝ) (grad : Matrix m n ℝ) :
    mkorHybridSelect rate threshold
        (mkorLayerDelta true Linv Rinv grad) (mkorLayerDelta false Linv Rinv grad) =
      mkorLayerDelta (decide (threshold ≤ rate)) Linv Rinv grad := by
  by_cases h : threshold ≤ rate <;> simp [mkorHybridSelect_def, h]

/-- Knee-point detection predicate: holds when `avgRate < β * totalDelta`. -/
def isKneePoint (avgRate β totalDelta : ℝ) : Prop :=
  avgRate < β * totalDelta

@[simp, grind =]
theorem isKneePoint_iff (avgRate β totalDelta : ℝ) :
    isKneePoint avgRate β totalDelta ↔ avgRate < β * totalDelta := by rfl

/-- Knee-point learning-rate update: multiplies `lr` by `decay` when `avgRate < β * totalDelta` and
keeps `lr` unchanged otherwise. -/
noncomputable def kneePointLr (avgRate β totalDelta decay lr : ℝ) : ℝ :=
  if avgRate < β * totalDelta then decay * lr else lr

theorem kneePointLr_def (avgRate β totalDelta decay lr : ℝ) :
    kneePointLr avgRate β totalDelta decay lr =
      if avgRate < β * totalDelta then decay * lr else lr := by rfl

theorem kneePointLr_of_isKneePoint {avgRate β totalDelta : ℝ}
    (h : isKneePoint avgRate β totalDelta) (decay lr : ℝ) :
    kneePointLr avgRate β totalDelta decay lr = decay * lr := by
  simp [kneePointLr_def, (isKneePoint_iff _ _ _).mp h]

theorem kneePointLr_of_not_isKneePoint {avgRate β totalDelta : ℝ}
    (h : ¬ isKneePoint avgRate β totalDelta) (decay lr : ℝ) :
    kneePointLr avgRate β totalDelta decay lr = lr := by
  simp [kneePointLr_def, (isKneePoint_iff _ _ _).not.mp h]

/-- For `0 ≤ lr` and `decay ∈ Set.Icc 0 1`, `kneePointLr` is nonnegative and at most `lr`. -/
theorem kneePointLr_le_self (avgRate β totalDelta : ℝ) {decay lr : ℝ}
    (hdecay : decay ∈ Set.Icc 0 1) (hlr : 0 ≤ lr) :
    0 ≤ kneePointLr avgRate β totalDelta decay lr ∧
      kneePointLr avgRate β totalDelta decay lr ≤ lr := by
  rw [kneePointLr_def]
  split_ifs
  · exact ⟨mul_nonneg hdecay.1 hlr, mul_le_of_le_one_left hlr hdecay.2⟩
  · exact ⟨hlr, le_rfl⟩

end HybridAndScheduler

/-! ### 5. Quadratic Kronecker-Hessian Model, Witness, and Counterexamples -/

section QuadraticModelAndCounterexamples

private noncomputable def matrixEuclideanCLM {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [mulVec_add]
      map_smul' := fun r v ↦ by ext i; simp [mulVec_smul] }

@[simp]
private lemma matrixEuclideanCLM_apply {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    matrixEuclideanCLM H v = WithLp.toLp 2 (H *ᵥ v.ofLp) := by rfl

/-- Quadratic objective `(1 / 2) * (wᵀ H w) + ⟪c, w⟫_ℝ` on `EuclideanSpace ℝ (m × n)`. -/
noncomputable def kroneckerQuadLoss {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix (m × n) (m × n) ℝ) (c : EuclideanSpace ℝ (m × n))
    (w : EuclideanSpace ℝ (m × n)) : ℝ :=
  (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (H *ᵥ w.ofLp)) + ⟪c, w⟫_ℝ

theorem kroneckerQuadLoss_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix (m × n) (m × n) ℝ) (c : EuclideanSpace ℝ (m × n))
    (w : EuclideanSpace ℝ (m × n)) :
    kroneckerQuadLoss H c w = (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (H *ᵥ w.ofLp)) + ⟪c, w⟫_ℝ := by rfl

@[simp, grind =]
theorem kroneckerQuadLoss_zero {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix (m × n) (m × n) ℝ) (c : EuclideanSpace ℝ (m × n)) :
    kroneckerQuadLoss H c 0 = 0 := by simp [kroneckerQuadLoss_def]

/-- When `H` is symmetric, `kroneckerQuadLoss H c` has gradient `WithLp.toLp 2 (H *ᵥ w.ofLp) + c`
at every `w`. -/
theorem hasGradientAt_kroneckerQuadLoss {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix (m × n) (m × n) ℝ} (hH : H.IsSymm) (c w : EuclideanSpace ℝ (m × n)) :
    HasGradientAt (kroneckerQuadLoss H c) (WithLp.toLp 2 (H *ᵥ w.ofLp) + c) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad_eq : kroneckerQuadLoss H c =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, matrixEuclideanCLM H x⟫_ℝ + ⟪c, x⟫_ℝ := by
    ext x
    simp [kroneckerQuadLoss_def, euclidean_inner_eq_dotProduct]
  rw [hquad_eq]
  have hf₁ := (((hasFDerivAt_id w).inner ℝ (matrixEuclideanCLM H).hasFDerivAt).const_mul
    (1 / 2 : ℝ))
  have hf₂ := (hasFDerivAt_const c w).inner ℝ (hasFDerivAt_id w)
  refine (hf₁.add hf₂).congr_fderiv ?_
  ext u
  have hsymm_dot : w.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = (H *ᵥ w.ofLp) ⬝ᵥ u.ofLp := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, zero_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, inner_zero_left, smul_eq_mul,
    euclidean_inner_eq_dotProduct, matrixEuclideanCLM_apply, hsymm_dot, dotProduct_comm u.ofLp]
  ring

/-- When `H` is symmetric, `kroneckerQuadLoss H c` is differentiable everywhere. -/
theorem differentiable_kroneckerQuadLoss {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix (m × n) (m × n) ℝ} (hH : H.IsSymm) (c : EuclideanSpace ℝ (m × n)) :
    Differentiable ℝ (kroneckerQuadLoss H c) :=
  fun w ↦ (hasGradientAt_kroneckerQuadLoss hH c w).differentiableAt

/-- Gradient formula `∇ (kroneckerQuadLoss H c) w = WithLp.toLp 2 (H *ᵥ w.ofLp) + c` for symmetric
`H`. -/
theorem gradient_kroneckerQuadLoss {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix (m × n) (m × n) ℝ} (hH : H.IsSymm) (c w : EuclideanSpace ℝ (m × n)) :
    ∇ (kroneckerQuadLoss H c) w = WithLp.toLp 2 (H *ᵥ w.ofLp) + c :=
  (hasGradientAt_kroneckerQuadLoss hH c w).gradient

/-- When `L` and `R` are symmetric, the Fréchet derivative of `∇ (kroneckerQuadLoss (L ⊗ₖ R) c)` at
`w₀` acts on `v` as `WithLp.toLp 2 ((L ⊗ₖ R) *ᵥ v.ofLp)`, realizing the exact Hessian `L ⊗ₖ R`. -/
theorem fderiv_gradient_kroneckerQuadLoss {m n : Type*} [Fintype m] [Fintype n]
    {L : Matrix m m ℝ} {R : Matrix n n ℝ} (hL : L.IsSymm) (hR : R.IsSymm)
    (c w₀ v : EuclideanSpace ℝ (m × n)) :
    fderiv ℝ (∇ (kroneckerQuadLoss (L ⊗ₖ R) c)) w₀ v =
      WithLp.toLp 2 ((L ⊗ₖ R) *ᵥ v.ofLp) := by
  have hgrad : ∇ (kroneckerQuadLoss (L ⊗ₖ R) c) =
      fun w ↦ matrixEuclideanCLM (L ⊗ₖ R) w + c := by
    ext w i
    rw [gradient_kroneckerQuadLoss (hL.kronecker hR) c w, matrixEuclideanCLM_apply]
  rw [hgrad, ((matrixEuclideanCLM (L ⊗ₖ R)).hasFDerivAt.add_const c).fderiv,
    matrixEuclideanCLM_apply]

private lemma fin2_vec_ne_zero_iff (x : Fin 2 → ℝ) : x ≠ 0 ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra! h
    exact hx (by ext i; fin_cases i <;> simp [h])
  · rintro (h0 | h1) hx
    · exact h0 (by simp [hx])
    · exact h1 (by simp [hx])

private lemma posDef_fin2_two_one : (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hsum : star x ⬝ᵥ (Matrix.of ![![(2 : ℝ), 1], ![1, 2]] *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    rcases (fin2_vec_ne_zero_iff x).mp hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma posDef_fin2_three_one_two : (Matrix.of ![![(3 : ℝ), 1], ![1, 2]]).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hsum : star x ⬝ᵥ (Matrix.of ![![(3 : ℝ), 1], ![1, 2]] *ᵥ x) =
        (x 0 + x 1) ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    rcases (fin2_vec_ne_zero_iff x).mp hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Non-degenerate intended-domain witness on `Fin 2 × Fin 2` with non-diagonal positive definite
factors `L` and `R`, interior mixing parameter `ζ = 1 / 2`, exact Hessian `L ⊗ₖ R`, nonzero
gradient, strict first-order Taylor loss reduction, and eventual strict nonlinear loss descent. -/
theorem exists_lemma33_intended_domain_witness :
    ∃ (L R : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let loss := kroneckerQuadLoss (L ⊗ₖ R) 0
      L.PosDef ∧ R.PosDef ∧ L 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧ ζ ∈ Set.Ioo 0 1 ∧
        Differentiable ℝ loss ∧
        (∀ v, fderiv ℝ (∇ loss) w₀ v = WithLp.toLp 2 ((L ⊗ₖ R) *ᵥ v.ofLp)) ∧
        ∇ loss w₀ ≠ 0 ∧
        firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) < loss w₀ ∧
        (∀ᶠ α in 𝓝[>] (0 : ℝ), loss (w₀ - α • stabilizedStep ζ L R loss w₀) < loss w₀) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![1, 2]]
  let ζ : ℝ := 1 / 2
  let w₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun ij ↦ if ij = (0, 0) then (1 : ℝ) else 0
  have hL : L.PosDef := posDef_fin2_two_one
  have hR : R.PosDef := posDef_fin2_three_one_two
  have hLsymm : L.IsSymm := isHermitian_iff_isSymm.mp hL.isHermitian
  have hRsymm : R.IsSymm := isHermitian_iff_isSymm.mp hR.isHermitian
  have hζIoo : ζ ∈ Set.Ioo 0 1 := by simp [ζ]; norm_num
  have hζIcc : ζ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hζIoo
  have hw₀ : w₀.ofLp ≠ 0 := fun h ↦ by simpa [w₀] using congr_fun h (0, 0)
  have hg : ∇ (kroneckerQuadLoss (L ⊗ₖ R) 0) w₀ ≠ 0 := by
    rw [gradient_kroneckerQuadLoss (hLsymm.kronecker hRsymm) 0 w₀, add_zero]
    intro h
    have hmul : (L ⊗ₖ R) *ᵥ w₀.ofLp = 0 := by simpa using congr_arg WithLp.ofLp h
    exact hw₀ ((hL.kronecker hR).mulVec_injective (hmul.trans (mulVec_zero _).symm))
  have hdiff := differentiable_kroneckerQuadLoss (hLsymm.kronecker hRsymm) 0
  exact ⟨L, R, ζ, w₀, hL, hR, by simp [L], by simp [R], hζIoo, hdiff,
    fderiv_gradient_kroneckerQuadLoss hLsymm hRsymm 0 w₀, hg,
    firstOrderTaylor_stabilizedStep_lt (hdiff w₀) hL hR hζIcc hg,
    eventually_loss_lt_stabilizedStep (hdiff w₀) hL hR hζIcc hg⟩

/-- Stationary-point counterexample on `Fin 2 × Fin 2`: with positive definite `L = 1`, `R = 1`,
`ζ = 1 / 2 ∈ Set.Ioo 0 1`, and exact Hessian `L ⊗ₖ R`, strict first-order Taylor decrease fails at
`w₀ = 0` where `∇ loss w₀ = 0`. -/
theorem exists_stationary_counterexample_lemma33 :
    ∃ (L R : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let loss := kroneckerQuadLoss (L ⊗ₖ R) 0
      L.PosDef ∧ R.PosDef ∧ ζ ∈ Set.Ioo 0 1 ∧ Differentiable ℝ loss ∧
        (∀ v, fderiv ℝ (∇ loss) w₀ v = WithLp.toLp 2 ((L ⊗ₖ R) *ᵥ v.ofLp)) ∧
        ¬ (firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) < loss w₀) := by
  have hdiff := differentiable_kroneckerQuadLoss
    ((isSymm_one (n := Fin 2) (α := ℝ)).kronecker (isSymm_one (n := Fin 2) (α := ℝ))) 0
  refine ⟨1, 1, 1 / 2, 0, PosDef.one, PosDef.one, by norm_num, hdiff,
    fderiv_gradient_kroneckerQuadLoss isSymm_one isSymm_one 0 0, ?_⟩
  rw [firstOrderTaylor_stabilizedStep_lt_iff (hdiff 0) PosDef.one PosDef.one (by norm_num),
    not_not, gradient_kroneckerQuadLoss (isSymm_one.kronecker isSymm_one)]
  simp

/-- Unbounded-`ζ` counterexample on `Fin 2 × Fin 2`: for positive definite `L = (2 : ℝ) • 1` and
`R = 1` with `ζ = 3 > 1` and `∇ loss w₀ ≠ 0`, `firstOrderTaylor` strictly increases. -/
theorem exists_zeta_gt_one_counterexample_lemma33 :
    ∃ (L R : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let loss := kroneckerQuadLoss (L ⊗ₖ R) 0
      L.PosDef ∧ R.PosDef ∧ Differentiable ℝ loss ∧
        (∀ v, fderiv ℝ (∇ loss) w₀ v = WithLp.toLp 2 ((L ⊗ₖ R) *ᵥ v.ofLp)) ∧
        ∇ loss w₀ ≠ 0 ∧
        loss w₀ < firstOrderTaylor loss w₀ (w₀ - stabilizedStep ζ L R loss w₀) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let w₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun ij ↦ if ij = (0, 0) then (1 : ℝ) else 0
  have hL : L.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hLsymm : L.IsSymm := isSymm_one.smul 2
  have hLinv : L⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    inv_eq_right_inv (by ext i j; simp [L, Matrix.one_apply])
  have hP : stabilizedKronecker 3 L R =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    rw [stabilizedKronecker_def, hLinv, show R⁻¹ = 1 from inv_one, ← one_kronecker_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [convexIdentityMix_def, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
      smul_eq_mul]
    ring
  have hg_val : (∇ (kroneckerQuadLoss (L ⊗ₖ R) 0) w₀).ofLp = (2 : ℝ) • w₀.ofLp := by
    rw [gradient_kroneckerQuadLoss (hLsymm.kronecker isSymm_one) 0 w₀, add_zero, WithLp.ofLp_toLp]
    have hLR : L ⊗ₖ R = (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
      simp [L, R, smul_kronecker]
    rw [hLR, smul_mulVec, one_mulVec]
  have hg_ne : ∇ (kroneckerQuadLoss (L ⊗ₖ R) 0) w₀ ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_arg WithLp.ofLp h) (0, 0)
    rw [hg_val] at h00
    simp [w₀] at h00
  have hquad : (∇ (kroneckerQuadLoss (L ⊗ₖ R) 0) w₀).ofLp ⬝ᵥ
      (stabilizedKronecker 3 L R *ᵥ (∇ (kroneckerQuadLoss (L ⊗ₖ R) 0) w₀).ofLp) = -2 := by
    rw [hP, hg_val, smul_mulVec, mulVec_smul, one_mulVec]
    simp [w₀, dotProduct]
  have hdiff := differentiable_kroneckerQuadLoss
    (hLsymm.kronecker (isSymm_one (n := Fin 2) (α := ℝ))) 0
  refine ⟨L, R, 3, w₀, hL, PosDef.one, hdiff,
    fderiv_gradient_kroneckerQuadLoss hLsymm isSymm_one 0 w₀, hg_ne, ?_⟩
  linarith [firstOrderTaylor_stabilizedStep_sub 3 L R (hdiff w₀), hquad]

/-- Counterexample on `Fin 2 × Fin 2` showing that omitting the factor `(1 - ζ) ^ 2` on the
trailing identity matrix in `stabilizedKronecker_eq` falsifies the identity for `L = R = 1` and
`ζ = 1 / 2`. -/
theorem exists_stabilizedKronecker_ne_unscaled_one :
    ∃ (L R : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ),
      L.PosDef ∧ R.PosDef ∧ ζ ∈ Set.Ioo 0 1 ∧
        stabilizedKronecker ζ L R ≠
          ζ ^ 2 • (L⁻¹ ⊗ₖ R⁻¹) + (ζ * (1 - ζ)) • (L⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
            (ζ * (1 - ζ)) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ R⁻¹) +
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  refine ⟨1, 1, 1 / 2, PosDef.one, PosDef.one, by norm_num, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h (0, 0)) (0, 0)
  simp [stabilizedKronecker_def, convexIdentityMix_def] at h00
  norm_num at h00

/-- Counterexample on `Fin 2` showing `(convexIdentityMix ζ L)⁻¹ ≠ convexIdentityMix ζ L⁻¹` for
positive definite `L = diagonal ![1, 2]` and `ζ = 1 / 2`. -/
theorem exists_convexIdentityMix_inv_ne :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ),
      L.PosDef ∧ ζ ∈ Set.Ioo 0 1 ∧ (convexIdentityMix ζ L)⁻¹ ≠ convexIdentityMix ζ L⁻¹ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 2]
  have hL : L.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLinv : L⁻¹ = diagonal ![(1 : ℝ), 1 / 2] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, diagonal, Matrix.mul_apply]
  have hMixInv : (convexIdentityMix (1 / 2) L)⁻¹ = diagonal ![(1 : ℝ), 2 / 3] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [convexIdentityMix_def, L, diagonal, Matrix.mul_apply]; norm_num
  refine ⟨L, 1 / 2, hL, by norm_num, fun h ↦ ?_⟩
  have h11 := congr_fun (congr_fun h 1) 1
  rw [hMixInv, hLinv] at h11
  simp [convexIdentityMix_def, diagonal] at h11
  norm_num at h11

end QuadraticModelAndCounterexamples

end Papers.arxiv_2306_01685
