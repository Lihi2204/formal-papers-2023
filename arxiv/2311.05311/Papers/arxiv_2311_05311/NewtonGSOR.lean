module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Santoshi Subhalaxmi Ray and Manideepa Saha, "Newton-GSOR method for solving large-scale
unconstrained optimization problems", arXiv:2311.05311 (staged source, 2023-11-09; no vN suffix),
https://arxiv.org/abs/2311.05311. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedSplitting
public import Papers.arxiv_2311_05311.OptimalityAndNewton

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Newton-GSOR Method: Banded Inner Splittings, Convergence, and Algorithm 2

Formalization of Section 2 (`SubS23.tex`, `(2.5)`–`(2.7)`, lines 192–274, and Algorithm 2) of:

* Santoshi Subhalaxmi Ray and Manideepa Saha,
  *"Newton-GSOR method for solving large-scale unconstrained optimization problems"*,
  `arXiv:2311.05311` (staged source dated 2023-11-09; no `vN` version suffix).

## Main declarations

* Banded Hessian decomposition and inner stationary steps (`(2.5)`–`(2.7)`):
  `Papers.arxiv_2311_05311.hessianMatrix_banded_decomp`, `Papers.arxiv_2311_05311.gjInnerStep`,
  `Papers.arxiv_2311_05311.gjInnerIter`,
  `Papers.arxiv_2311_05311.ggsInnerStep`, `Papers.arxiv_2311_05311.ggsInnerIter`,
  `Papers.arxiv_2311_05311.gsorInnerStep`,
  `Papers.arxiv_2311_05311.gsorInnerStep_one`,
  `Papers.arxiv_2311_05311.gsorInnerStep_zero_band`,
  `Papers.arxiv_2311_05311.gsorInnerIter`, `Papers.arxiv_2311_05311.gsorInnerStep_fixed_iff`.
* Residual identities, convergence, descent, and finite stopping guarantees:
  `Papers.arxiv_2311_05311.gsorInnerIter_residual_succ`,
  `Papers.arxiv_2311_05311.gsorInnerIter_residual_curr`,
  `Papers.arxiv_2311_05311.gsorInnerIter_sub_newtonDir_eq`,
  `Papers.arxiv_2311_05311.gjInnerIter_tendsto_newtonDir_of_diagDom`,
  `Papers.arxiv_2311_05311.gsorInnerIter_tendsto_newtonDir_of_diagDom`,
  `Papers.arxiv_2311_05311.ggsInnerIter_tendsto_newtonDir_of_diagDom`,
  `Papers.arxiv_2311_05311.gsorInnerIter_tendsto_newtonDir_of_posDef`,
  `Papers.arxiv_2311_05311.exists_gsorInnerIter_succ_sub_lt_of_posDef`,
  `Papers.arxiv_2311_05311.inner_grad_gsorInnerIter_one_neg_of_posDef`,
  `Papers.arxiv_2311_05311.eventually_inner_grad_gsorInnerIter_neg_of_posDef`,
  `Papers.arxiv_2311_05311.inner_grad_gsorInnerIter_succ_neg_of_norm_sub_lt`.
* Repaired Algorithm 2 (outer gradient stopping, inner `Nat.find` termination, and convergence):
  `Papers.arxiv_2311_05311.newtonGSORStopIdx`, `Papers.arxiv_2311_05311.newtonGSORDir`,
  `Papers.arxiv_2311_05311.newtonGSORStep`,
  `Papers.arxiv_2311_05311.newtonGSORAlgStep`, `Papers.arxiv_2311_05311.newtonGSORAlgIter`,
  `Papers.arxiv_2311_05311.newtonGSORStopIdx_spec`,
  `Papers.arxiv_2311_05311.norm_newtonGSORDir_sub_newtonDir_le`,
  `Papers.arxiv_2311_05311.newtonGSORDir_tendsto_newtonDir`,
  `Papers.arxiv_2311_05311.exists_tol_inner_grad_newtonGSORDir_neg`,
  `Papers.arxiv_2311_05311.newtonGSORAlgIter_fixed_of_norm_grad_lt`,
  `Papers.arxiv_2311_05311.norm_newtonGSORStep_quadratic_sub_min_le`.
* Section 2 Algorithm 2 source discrepancy witnesses:
  `Papers.arxiv_2311_05311.erratum_alg2_omega_two_oscillates`,
  `Papers.arxiv_2311_05311.erratum_alg2_stopping_value_vs_grad`,
  `Papers.arxiv_2311_05311.erratum_alg2_laplacian_sign`.

## Source correspondence

From `SubS23.tex`:

* Banded splitting `H_k = T_m - E_m - F_m` (lines 193–230):
  `Papers.arxiv_2311_05311.hessianMatrix_banded_decomp`.
* Generalized Jacobi `\eqref{eq5}` / `(2.5)` (lines 232–236):
  `Papers.arxiv_2311_05311.gjInnerStep`, `Papers.arxiv_2311_05311.gjInnerStep_eq_mulVec_add`,
  `Papers.arxiv_2311_05311.gjInnerStep_zero_band`, `Papers.arxiv_2311_05311.gjInnerIter`.
* Generalized Gauss–Seidel `\eqref{eq6}` / `(2.6)` (lines 238–244):
  `Papers.arxiv_2311_05311.ggsInnerStep`, `Papers.arxiv_2311_05311.ggsInnerStep_eq_mulVec_add`,
  `Papers.arxiv_2311_05311.ggsInnerStep_zero_band`, `Papers.arxiv_2311_05311.ggsInnerIter`.
* Generalized SOR `\eqref{eq7}` / `(2.7)` (lines 244–248):
  `Papers.arxiv_2311_05311.gsorInnerStep`,
  `Papers.arxiv_2311_05311.gsorInnerStep_eq_mulVec_add`,
  `Papers.arxiv_2311_05311.gsorInnerStep_one`,
  `Papers.arxiv_2311_05311.gsorInnerStep_zero_band`,
  `Papers.arxiv_2311_05311.gsorInnerIter`,
  `Papers.arxiv_2311_05311.gsorInnerIter_tendsto_newtonDir_of_diagDom`,
  `Papers.arxiv_2311_05311.gsorInnerIter_tendsto_newtonDir_of_posDef`.
* Algorithm 2 (`\label{alg2}`, lines 251–274):
  `Papers.arxiv_2311_05311.newtonGSORStopIdx`, `Papers.arxiv_2311_05311.newtonGSORDir`,
  `Papers.arxiv_2311_05311.newtonGSORStep`,
  `Papers.arxiv_2311_05311.newtonGSORAlgStep`, `Papers.arxiv_2311_05311.newtonGSORAlgIter`,
  `Papers.arxiv_2311_05311.norm_newtonGSORDir_sub_newtonDir_le`,
  `Papers.arxiv_2311_05311.norm_newtonGSORStep_quadratic_sub_min_le`.

## Formalization Notes

* Algorithm 2 line 256 (`ω ∈ (1, 2]`): includes `ω = 2`, where GSOR fails the Stein–Lyapunov
  contraction condition (`0 < ω < 2`) and oscillates indefinitely without satisfying
  `‖d^{(k+1)} - d^{(k)}‖ < ε₂` (`Papers.arxiv_2311_05311.erratum_alg2_omega_two_oscillates`).
* Algorithm 2 line 258 (`‖f(x^{(k)})‖ < ε₁`): tests the objective value rather than
  `‖∇f(x^{(k)})‖ < ε₁`; shifting by a constant prevents termination at an exact minimizer, while
  root-crossings trigger false termination away from critical points
  (`Papers.arxiv_2311_05311.erratum_alg2_stopping_value_vs_grad`).
* Algorithm 2 line 261 (`f̂ := Δf(x^{(k)})`): writes the scalar Laplacian `Δf` instead of `-∇f`;
  even reading `Δ` as `∇` drops the minus sign and produces an ascent direction
  (`Papers.arxiv_2311_05311.erratum_alg2_laplacian_sign`).
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient Matrix RealInnerProductSpace ComplexOrder

namespace Papers.arxiv_2311_05311

/-! ### 1. Banded Hessian decomposition and GJ / GGS / GSOR inner steps -/

section InnerSchemes

variable {n : ℕ}

/-- Three-way banded decomposition `H(f, x) = T_m - E_m - F_m` of the Hessian matrix. -/
theorem hessianMatrix_banded_decomp (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x =
      Matrix.bandedPart m (hessianMatrix f x) -
        Matrix.bandedStrictLowerNegPart m (hessianMatrix f x) -
        Matrix.bandedStrictUpperNegPart m (hessianMatrix f x) :=
  Matrix.eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart m
    (hessianMatrix f x)

/-- One inner Generalized Jacobi (GJ) step `(2.5)` for `H(f, x) d = -∇f(x)`. -/
noncomputable def gjInnerStep (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.splittingStep
    (Matrix.bandedPart m (hessianMatrix f x))
    (Matrix.bandedStrictLowerNegPart m (hessianMatrix f x) +
      Matrix.bandedStrictUpperNegPart m (hessianMatrix f x))
    (-(∇ f x).ofLp) d.ofLp)

/-- Definitional formula for `Papers.arxiv_2311_05311.gjInnerStep`. -/
theorem gjInnerStep_def (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gjInnerStep m f x d = WithLp.toLp 2 (Matrix.splittingStep
      (Matrix.bandedPart m (hessianMatrix f x))
      (Matrix.bandedStrictLowerNegPart m (hessianMatrix f x) +
        Matrix.bandedStrictUpperNegPart m (hessianMatrix f x))
      (-(∇ f x).ofLp) d.ofLp) := rfl

/-- Explicit matrix-vector form `(2.5)` of `Papers.arxiv_2311_05311.gjInnerStep`. -/
theorem gjInnerStep_eq_mulVec_add (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gjInnerStep m f x d = WithLp.toLp 2
      (Matrix.gJacobiMatrix m (hessianMatrix f x) *ᵥ d.ofLp +
        (Matrix.bandedPart m (hessianMatrix f x))⁻¹ *ᵥ (-(∇ f x).ofLp)) := by
  rw [gjInnerStep_def, Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    Matrix.gJacobiMatrix_eq_splittingIterMatrix]

/-- At `m = 0`, `gjInnerStep` reduces to the classical Jacobi inner step. -/
@[simp, grind =] theorem gjInnerStep_zero_band (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gjInnerStep 0 f x d = WithLp.toLp 2 (Matrix.splittingStep
      (hessianMatrix f x).diagPart
      ((hessianMatrix f x).diagPart - hessianMatrix f x)
      (-(∇ f x).ofLp) d.ofLp) := by
  rw [gjInnerStep_def, Matrix.bandedPart_zero_eq_diagPart,
    Matrix.bandedStrictLowerNegPart_zero_band, Matrix.bandedStrictUpperNegPart_zero_band,
    ← Matrix.diagPart_sub_self_eq_add]

/-- Iterated Generalized Jacobi inner sequence `d^{(k)}` starting from `d₀`. -/
noncomputable def gjInnerIter (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (gjInnerStep m f x)^[k] d₀

/-- Definitional formula for `Papers.arxiv_2311_05311.gjInnerIter`. -/
theorem gjInnerIter_def (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gjInnerIter m f x d₀ k = (gjInnerStep m f x)^[k] d₀ := rfl

@[simp, grind =] theorem gjInnerIter_zero (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) : gjInnerIter m f x d₀ 0 = d₀ := rfl

@[simp, grind =] theorem gjInnerIter_succ (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gjInnerIter m f x d₀ (k + 1) = gjInnerStep m f x (gjInnerIter m f x d₀ k) :=
  Function.iterate_succ_apply' (gjInnerStep m f x) k d₀

/-- One inner Generalized Gauss–Seidel (GGS) step `(2.6)` for `H(f, x) d = -∇f(x)`. -/
noncomputable def ggsInnerStep (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.splittingStep
    (Matrix.bandedPart m (hessianMatrix f x) -
      Matrix.bandedStrictLowerNegPart m (hessianMatrix f x))
    (Matrix.bandedStrictUpperNegPart m (hessianMatrix f x))
    (-(∇ f x).ofLp) d.ofLp)

/-- Definitional formula for `Papers.arxiv_2311_05311.ggsInnerStep`. -/
theorem ggsInnerStep_def (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    ggsInnerStep m f x d = WithLp.toLp 2 (Matrix.splittingStep
      (Matrix.bandedPart m (hessianMatrix f x) -
        Matrix.bandedStrictLowerNegPart m (hessianMatrix f x))
      (Matrix.bandedStrictUpperNegPart m (hessianMatrix f x))
      (-(∇ f x).ofLp) d.ofLp) := rfl

/-- Explicit matrix-vector form `(2.6)` of `Papers.arxiv_2311_05311.ggsInnerStep`. -/
theorem ggsInnerStep_eq_mulVec_add (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    ggsInnerStep m f x d = WithLp.toLp 2
      (Matrix.gGaussSeidelMatrix m (hessianMatrix f x) *ᵥ d.ofLp +
        (Matrix.bandedPart m (hessianMatrix f x) -
          Matrix.bandedStrictLowerNegPart m (hessianMatrix f x))⁻¹ *ᵥ (-(∇ f x).ofLp)) := by
  rw [ggsInnerStep_def, Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    Matrix.gGaussSeidelMatrix_eq_splittingIterMatrix]

/-- At `m = 0`, `ggsInnerStep` reduces to the classical Gauss–Seidel inner step. -/
@[simp, grind =] theorem ggsInnerStep_zero_band (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    ggsInnerStep 0 f x d = WithLp.toLp 2 (Matrix.splittingStep
      ((hessianMatrix f x).diagPart - (hessianMatrix f x).strictLowerNegPart)
      (hessianMatrix f x).strictUpperNegPart
      (-(∇ f x).ofLp) d.ofLp) := by
  rw [ggsInnerStep_def, Matrix.bandedPart_zero_eq_diagPart,
    Matrix.bandedStrictLowerNegPart_zero_band, Matrix.bandedStrictUpperNegPart_zero_band]

/-- Iterated Generalized Gauss–Seidel inner sequence `d^{(k)}` starting from `d₀`. -/
noncomputable def ggsInnerIter (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (ggsInnerStep m f x)^[k] d₀

/-- Definitional formula for `Papers.arxiv_2311_05311.ggsInnerIter`. -/
theorem ggsInnerIter_def (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ggsInnerIter m f x d₀ k = (ggsInnerStep m f x)^[k] d₀ := rfl

@[simp, grind =] theorem ggsInnerIter_zero (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) : ggsInnerIter m f x d₀ 0 = d₀ := rfl

@[simp, grind =] theorem ggsInnerIter_succ (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ggsInnerIter m f x d₀ (k + 1) = ggsInnerStep m f x (ggsInnerIter m f x d₀ k) :=
  Function.iterate_succ_apply' (ggsInnerStep m f x) k d₀

/-- One inner Generalized SOR (GSOR) step `(2.7)` for `H(f, x) d = -∇f(x)`. -/
noncomputable def gsorInnerStep (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.splittingStep
    (Matrix.gsorM m (hessianMatrix f x) ω)
    (Matrix.gsorN m (hessianMatrix f x) ω)
    (-(∇ f x).ofLp) d.ofLp)

/-- Definitional formula for `Papers.arxiv_2311_05311.gsorInnerStep`. -/
theorem gsorInnerStep_def (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gsorInnerStep m ω f x d = WithLp.toLp 2 (Matrix.splittingStep
      (Matrix.gsorM m (hessianMatrix f x) ω)
      (Matrix.gsorN m (hessianMatrix f x) ω)
      (-(∇ f x).ofLp) d.ofLp) := rfl

/-- Explicit matrix-vector form `(2.7)` of `Papers.arxiv_2311_05311.gsorInnerStep` for `ω ≠ 0`. -/
theorem gsorInnerStep_eq_mulVec_add (m : ℕ) {ω : ℝ} (hω : ω ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    gsorInnerStep m ω f x d = WithLp.toLp 2
      (Matrix.gsorMatrix m (hessianMatrix f x) ω *ᵥ d.ofLp +
        (ω • (Matrix.bandedPart m (hessianMatrix f x) -
          ω • Matrix.bandedStrictLowerNegPart m (hessianMatrix f x))⁻¹) *ᵥ
          (-(∇ f x).ofLp)) := by
  rw [gsorInnerStep_def, Matrix.splittingStep_gsor m (hessianMatrix f x) hω]

/-- At `ω = 1`, `gsorInnerStep` reduces to `ggsInnerStep`. -/
@[simp, grind =] theorem gsorInnerStep_one (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gsorInnerStep m 1 f x d = ggsInnerStep m f x d := by
  rw [gsorInnerStep_def, Matrix.gsorM_one, Matrix.gsorN_one, ggsInnerStep_def]

/-- At `m = 0`, `gsorInnerStep` reduces to the classical SOR inner step. -/
@[simp, grind =] theorem gsorInnerStep_zero_band (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    gsorInnerStep 0 ω f x d = WithLp.toLp 2 (Matrix.splittingStep
      ((hessianMatrix f x).sorM ω) ((hessianMatrix f x).sorN ω)
      (-(∇ f x).ofLp) d.ofLp) := by
  rw [gsorInnerStep_def, Matrix.gsorM_zero_band, Matrix.gsorN_zero_band]

/-- Iterated Generalized SOR inner sequence `d^{(k)}` starting from `d₀`. -/
noncomputable def gsorInnerIter (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (gsorInnerStep m ω f x)^[k] d₀

/-- Definitional formula for `Papers.arxiv_2311_05311.gsorInnerIter`. -/
theorem gsorInnerIter_def (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gsorInnerIter m ω f x d₀ k = (gsorInnerStep m ω f x)^[k] d₀ := rfl

@[simp, grind =] theorem gsorInnerIter_zero (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) : gsorInnerIter m ω f x d₀ 0 = d₀ := rfl

@[simp, grind =] theorem gsorInnerIter_succ (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gsorInnerIter m ω f x d₀ (k + 1) =
      gsorInnerStep m ω f x (gsorInnerIter m ω f x d₀ k) :=
  Function.iterate_succ_apply' (gsorInnerStep m ω f x) k d₀

@[simp, grind =] theorem gsorInnerIter_one (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gsorInnerIter m 1 f x d₀ k = ggsInnerIter m f x d₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gsorInnerIter_succ, ih, gsorInnerStep_one, ggsInnerIter_succ]

private theorem iterate_toLp_splittingStep {M N : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((fun d : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (Matrix.splittingStep M N b d.ofLp))^[k] d₀).ofLp =
      (Matrix.splittingStep M N b)^[k] d₀.ofLp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]

/-- Relating `gsorInnerIter` to coordinate iterates of `Matrix.splittingStep`. -/
theorem gsorInnerIter_ofLp_eq (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (gsorInnerIter m ω f x d₀ k).ofLp =
      (Matrix.splittingStep (Matrix.gsorM m (hessianMatrix f x) ω)
        (Matrix.gsorN m (hessianMatrix f x) ω) (-(∇ f x).ofLp))^[k] d₀.ofLp := by
  have hs : gsorInnerStep m ω f x = fun d ↦
      WithLp.toLp 2 (Matrix.splittingStep (Matrix.gsorM m (hessianMatrix f x) ω)
        (Matrix.gsorN m (hessianMatrix f x) ω) (-(∇ f x).ofLp) d.ofLp) :=
    funext (gsorInnerStep_def m ω f x)
  rw [gsorInnerIter_def, hs]
  exact iterate_toLp_splittingStep (-(∇ f x).ofLp) d₀ k

/-- Fixed points of `gsorInnerStep` coincide with the exact Newton direction `newtonDir f x`. -/
theorem gsorInnerStep_fixed_iff {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω))
    (hH : IsUnit (hessianMatrix f x)) (d : EuclideanSpace ℝ (Fin n)) :
    gsorInnerStep m ω f x d = d ↔ d = newtonDir f x := by
  have hsplit := Matrix.isMatrixSplitting_gsor hM
  rw [gsorInnerStep_def, ← newtonDir_eq_iff hH]
  have hiff := Matrix.splittingStep_fixed_iff hsplit (-(∇ f x).ofLp) d.ofLp
  constructor
  · intro h
    exact hiff.mp (congrArg WithLp.ofLp h)
  · intro h
    apply WithLp.ofLp_injective 2
    exact hiff.mpr h

end InnerSchemes

/-! ### 2. Residual identities, convergence, descent, and finite stopping guarantees -/

section ConvergenceAndDescent

variable {n : ℕ}

private theorem tendsto_of_splittingStep {M N : Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (d₀ : EuclideanSpace ℝ (Fin n))
    {step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ d, step d = WithLp.toLp 2 (Matrix.splittingStep M N (-(∇ f x).ofLp) d.ofLp))
    (hH : IsUnit (hessianMatrix f x))
    (hsplit : (hessianMatrix f x).IsMatrixSplitting M N)
    (hrho : spectralRadius ℂ ((Matrix.splittingIterMatrix M N).map Complex.ofReal) < 1) :
    Tendsto (fun k : ℕ ↦ step^[k] d₀) atTop (𝓝 (newtonDir f x)) ∧
      Tendsto (fun k : ℕ ↦ step^[k + 1] d₀ - step^[k] d₀) atTop (𝓝 0) := by
  have hconv := Matrix.forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one
    hsplit hH hrho (-(∇ f x).ofLp) d₀.ofLp
  have hnewton_vec : (hessianMatrix f x)⁻¹ *ᵥ (-(∇ f x).ofLp) = (newtonDir f x).ofLp := by
    have hmul : (hessianMatrix f x)⁻¹ *ᵥ (-(∇ f x).ofLp) =
        -((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := Matrix.mulVec_neg _ _
    ext i
    rw [hmul, Pi.neg_apply, newtonDir_apply]
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  have hs : step = fun d ↦
      WithLp.toLp 2 (Matrix.splittingStep M N (-(∇ f x).ofLp) d.ofLp) := funext hstep
  have heq : (fun k : ℕ ↦ step^[k] d₀) =
      fun k : ℕ ↦ WithLp.toLp 2 ((Matrix.splittingStep M N (-(∇ f x).ofLp))^[k] d₀.ofLp) := by
    funext k
    apply WithLp.ofLp_injective 2
    rw [hs]
    exact iterate_toLp_splittingStep (-(∇ f x).ofLp) d₀ k
  have hlim : Tendsto (fun k : ℕ ↦ step^[k] d₀) atTop (𝓝 (newtonDir f x)) := by
    rw [heq]
    have hlim' := (hcont.tendsto _).comp hconv.1
    simpa [Function.comp_def, hnewton_vec] using hlim'
  refine ⟨hlim, ?_⟩
  have hshift : Tendsto (fun k : ℕ ↦ step^[k + 1] d₀) atTop (𝓝 (newtonDir f x)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  simpa using hshift.sub hlim

/-- Residual identity at step `k + 1`:
`H(x) d_{k+1} + ∇f(x) = -N_ω (d_{k+1} - d_k)`. -/
theorem gsorInnerIter_residual_succ {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω))
    (d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hessianMatrix f x *ᵥ (gsorInnerIter m ω f x d₀ (k + 1)).ofLp + (∇ f x).ofLp =
      -(Matrix.gsorN m (hessianMatrix f x) ω *ᵥ
        (gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k).ofLp) := by
  set H := hessianMatrix f x
  set M := Matrix.gsorM m H ω
  set N := Matrix.gsorN m H ω
  set d := gsorInnerIter m ω f x d₀ k
  set d1 := gsorInnerIter m ω f x d₀ (k + 1)
  have hMd1 : M *ᵥ d1.ofLp = N *ᵥ d.ofLp + (-(∇ f x).ofLp) := by
    have hstep : d1.ofLp = M⁻¹ *ᵥ (N *ᵥ d.ofLp + (-(∇ f x).ofLp)) := by
      change (gsorInnerIter m ω f x d₀ (k + 1)).ofLp = _
      rw [gsorInnerIter_succ, gsorInnerStep_def, Matrix.splittingStep_def, WithLp.ofLp_toLp]
    rw [hstep, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mulVec]
  calc
    H *ᵥ d1.ofLp + (∇ f x).ofLp = (M - N) *ᵥ d1.ofLp + (∇ f x).ofLp := by
      rw [Matrix.gsorM_sub_gsorN]
    _ = M *ᵥ d1.ofLp - N *ᵥ d1.ofLp + (∇ f x).ofLp := by rw [Matrix.sub_mulVec]
    _ = -(N *ᵥ (d1 - d).ofLp) := by
      rw [hMd1, WithLp.ofLp_sub, Matrix.mulVec_sub]
      abel

/-- Residual identity at step `k`:
`H(x) d_k + ∇f(x) = -M_ω (d_{k+1} - d_k)`. -/
theorem gsorInnerIter_residual_curr {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω))
    (d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hessianMatrix f x *ᵥ (gsorInnerIter m ω f x d₀ k).ofLp + (∇ f x).ofLp =
      -(Matrix.gsorM m (hessianMatrix f x) ω *ᵥ
        (gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k).ofLp) := by
  have h1 := gsorInnerIter_residual_succ hM d₀ k
  set H := hessianMatrix f x
  set M := Matrix.gsorM m H ω
  set N := Matrix.gsorN m H ω
  set d := gsorInnerIter m ω f x d₀ k
  set d1 := gsorInnerIter m ω f x d₀ (k + 1)
  have hMN : H *ᵥ (d1 - d).ofLp = M *ᵥ (d1 - d).ofLp - N *ᵥ (d1 - d).ofLp := by
    have hsubMN : H = M - N := (Matrix.gsorM_sub_gsorN m H ω).symm
    rw [hsubMN, Matrix.sub_mulVec]
  have hd_eq : H *ᵥ d.ofLp = H *ᵥ d1.ofLp - H *ᵥ (d1 - d).ofLp := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub]
    abel
  rw [hd_eq, sub_add_eq_add_sub, h1, hMN]
  abel

/-- Exact error identity for GSOR inner iterates relative to `newtonDir f x`:
`d_{k+1} - newtonDir f x = -(H⁻¹ * N_ω) *ᵥ (d_{k+1} - d_k)`. -/
theorem gsorInnerIter_sub_newtonDir_eq {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω))
    (hH : IsUnit (hessianMatrix f x)) (d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (gsorInnerIter m ω f x d₀ (k + 1) - newtonDir f x).ofLp =
      -((hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω) *ᵥ
        (gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k).ofLp := by
  have hres : hessianMatrix f x *ᵥ (gsorInnerIter m ω f x d₀ (k + 1) - newtonDir f x).ofLp =
      -(Matrix.gsorN m (hessianMatrix f x) ω *ᵥ
        (gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k).ofLp) := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hessianMatrix_mulVec_newtonDir hH,
      sub_neg_eq_add]
    exact gsorInnerIter_residual_succ hM d₀ k
  have hmul := congrArg ((hessianMatrix f x)⁻¹ *ᵥ ·) hres
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (hessianMatrix f x)
    ((hessianMatrix f x).isUnit_iff_isUnit_det.mp hH), Matrix.one_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec] at hmul
  exact hmul

/-- **Strict row diagonal dominance GJ convergence**: when `H(f, x)` is strictly row diagonally
dominant, the Generalized Jacobi inner iterates converge to `newtonDir f x` for all `m : ℕ`. -/
theorem gjInnerIter_tendsto_newtonDir_of_diagDom {m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hdom : (hessianMatrix f x).IsStrictlyRowDiagDominant) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gjInnerIter m f x d₀ k) atTop (𝓝 (newtonDir f x)) ∧
      Tendsto (fun k : ℕ ↦ gjInnerIter m f x d₀ (k + 1) - gjInnerIter m f x d₀ k)
        atTop (𝓝 0) := by
  have hunitT := hdom.isUnit_bandedPart m
  have hsplit := Matrix.isMatrixSplitting_gJacobi hunitT
  have hrho :
      spectralRadius ℂ ((Matrix.splittingIterMatrix (Matrix.bandedPart m (hessianMatrix f x))
        (Matrix.bandedStrictLowerNegPart m (hessianMatrix f x) +
          Matrix.bandedStrictUpperNegPart m (hessianMatrix f x))).map Complex.ofReal) < 1 := by
    rw [← Matrix.gJacobiMatrix_eq_splittingIterMatrix, Matrix.gJacobiMatrix_map_ofReal hunitT]
    exact hdom.map_ofReal.spectralRadius_gJacobiMatrix_lt_one m
  exact tendsto_of_splittingStep d₀ (gjInnerStep_def m f x) hdom.isUnit hsplit hrho

/-- **Strict row diagonal dominance GSOR convergence**: when `H(f, x)` is strictly row diagonally
dominant and `ω ∈ Set.Ioc 0 1`, the GSOR inner iterates converge to `newtonDir f x` for all
`m : ℕ`. -/
theorem gsorInnerIter_tendsto_newtonDir_of_diagDom {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdom : (hessianMatrix f x).IsStrictlyRowDiagDominant)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gsorInnerIter m ω f x d₀ k) atTop (𝓝 (newtonDir f x)) ∧
      Tendsto (fun k : ℕ ↦ gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k)
        atTop (𝓝 0) := by
  have hω_ne : ω ≠ 0 := hω.1.ne'
  have hω_norm : ‖ω‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hω.1] using hω.2
  have hsplit := hdom.isMatrixSplitting_gsor m hω_ne hω_norm
  have hrho :
      spectralRadius ℂ ((Matrix.splittingIterMatrix (Matrix.gsorM m (hessianMatrix f x) ω)
        (Matrix.gsorN m (hessianMatrix f x) ω)).map Complex.ofReal) < 1 := by
    rw [Matrix.splittingIterMatrix_gsor m (hessianMatrix f x) hω_ne,
      Matrix.gsorMatrix_map_ofReal ((Matrix.isUnit_gsorM_iff hω_ne).mp hsplit.isUnit)]
    exact hdom.map_ofReal.spectralRadius_gsorMatrix_lt_one m hω
  exact tendsto_of_splittingStep d₀ (gsorInnerStep_def m ω f x) hdom.isUnit hsplit hrho

/-- **Strict row diagonal dominance GGS convergence**: specialization of GSOR convergence at
`ω = 1`. -/
theorem ggsInnerIter_tendsto_newtonDir_of_diagDom {m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hdom : (hessianMatrix f x).IsStrictlyRowDiagDominant) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ ggsInnerIter m f x d₀ k) atTop (𝓝 (newtonDir f x)) ∧
      Tendsto (fun k : ℕ ↦ ggsInnerIter m f x d₀ (k + 1) - ggsInnerIter m f x d₀ k)
        atTop (𝓝 0) := by
  simpa [gsorInnerIter_one] using
    gsorInnerIter_tendsto_newtonDir_of_diagDom hdom (ω := 1) ⟨zero_lt_one, le_rfl⟩ d₀

/-- **Generalized Ostrowski–Reich Newton-GSOR inner convergence**: if `H(f, x)` is positive
definite, its `m`-band truncation `T_m` is positive definite, and `ω ∈ Set.Ioo 0 2`, then for any
initial inner guess `d₀`, the GSOR iterates `d_k` converge to `newtonDir f x` and step increments
`d_{k+1} - d_k` vanish. -/
theorem gsorInnerIter_tendsto_newtonDir_of_posDef {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gsorInnerIter m ω f x d₀ k) atTop (𝓝 (newtonDir f x)) ∧
      Tendsto (fun k : ℕ ↦ gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k)
        atTop (𝓝 0) := by
  have hunit : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω) ∧
      IsUnit (Matrix.bandedPart m (hessianMatrix f x) -
        ω • Matrix.bandedStrictLowerNegPart m (hessianMatrix f x)) := by
    simpa using hH.isUnit_gsorM (𝕜 := ℝ) hTm hω
  have hsplit := Matrix.isMatrixSplitting_gsor hunit.1
  have hAc : ((hessianMatrix f x).map Complex.ofReal).PosDef :=
    Matrix.posDef_map_ofReal_iff.mpr hH
  have hTmc : (Matrix.bandedPart m ((hessianMatrix f x).map Complex.ofReal)).PosDef := by
    rw [← Matrix.bandedPart_map_ofReal]
    exact Matrix.posDef_map_ofReal_iff.mpr hTm
  have hrho :
      spectralRadius ℂ ((Matrix.splittingIterMatrix (Matrix.gsorM m (hessianMatrix f x) ω)
        (Matrix.gsorN m (hessianMatrix f x) ω)).map Complex.ofReal) < 1 := by
    rw [Matrix.splittingIterMatrix_gsor m (hessianMatrix f x) hω.1.ne',
      Matrix.gsorMatrix_map_ofReal hunit.2]
    exact (hAc.spectralRadius_gsorMatrix_lt_one hTmc hω).2
  exact tendsto_of_splittingStep d₀ (gsorInnerStep_def m ω f x) hH.isUnit hsplit hrho

/-- **Finite-step inner termination**: under Generalized Ostrowski–Reich (`H.PosDef`, `T_m.PosDef`,
`ω ∈ (0, 2)`), for every `ε₂ > 0`, there exists `k : ℕ` with `‖d_{k+1} - d_k‖ < ε₂`. -/
theorem exists_gsorInnerIter_succ_sub_lt_of_posDef {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (d₀ : EuclideanSpace ℝ (Fin n)) {ε₂ : ℝ} (hε : 0 < ε₂) :
    ∃ k : ℕ, ‖gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k‖ < ε₂ := by
  have hzero := (gsorInnerIter_tendsto_newtonDir_of_posDef hH hTm hω d₀).2
  have hball : ∀ᶠ k in atTop,
      dist (gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k) 0 < ε₂ :=
    hzero.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨k, hk⟩ := hball.exists
  exact ⟨k, by simpa [dist_zero_right] using hk⟩

/-- **First-step strict descent guarantee from `d₀ = 0`**: when `H(f, x)` and `T_m` are positive
definite, `ω ∈ (0, 2)`, and `∇ f x ≠ 0`, the very first GSOR inner iterate `d^{(1)}` from
`d^{(0)} = 0` is already a strict descent direction (`⟪∇ f x, d^{(1)}⟫ < 0`). -/
theorem inner_grad_gsorInnerIter_one_neg_of_posDef {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hg : ∇ f x ≠ 0) :
    ⟪∇ f x, gsorInnerIter m ω f x 0 1⟫ < 0 := by
  set H := hessianMatrix f x
  set M := Matrix.gsorM m H ω
  have hM : IsUnit M := by
    simpa [M, H] using (hH.isUnit_gsorM (𝕜 := ℝ) hTm hω).1
  have hpos_coef : (0 : ℝ) < (2 - ω) / ω := div_pos (by linarith [hω.2]) hω.1
  have hM_sum_pd : (Mᴴ + M).PosDef := by
    have h1 := hH.isHermitian.gsorM_conjTranspose_add_gsorM m hω.1.ne'
    change (Mᴴ + M) = ((2 - ω) / ω) • Matrix.bandedPart m H + H at h1
    rw [h1]
    exact (hTm.smul hpos_coef).add hH
  set u : Fin n → ℝ := (∇ f x).ofLp
  set y : Fin n → ℝ := M⁻¹ *ᵥ u
  have hu_ne : u ≠ 0 := fun h ↦ hg (WithLp.ofLp_injective 2 h)
  have hy_ne : y ≠ 0 := fun h ↦ by
    have hMy : M *ᵥ y = u := by
      simp only [y, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at hMy
    exact hu_ne hMy.symm
  have hquad_pos : 0 < star y ⬝ᵥ ((Mᴴ + M) *ᵥ y) := hM_sum_pd.dotProduct_mulVec_pos hy_ne
  have hMy_eq : M *ᵥ y = u := by
    simp only [y, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mulVec]
  have hsum_eq : star y ⬝ᵥ ((Mᴴ + M) *ᵥ y) = 2 * (u ⬝ᵥ y) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have hterm1 : star y ⬝ᵥ (Mᴴ *ᵥ y) = u ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hMy_eq]
      simp
    have hterm2 : star y ⬝ᵥ (M *ᵥ y) = u ⬝ᵥ y := by
      rw [hMy_eq, dotProduct_comm]
      simp
    linarith
  have huy_pos : 0 < u ⬝ᵥ y := by linarith
  have hd1 : gsorInnerIter m ω f x 0 1 = WithLp.toLp 2 (-y) := by
    rw [gsorInnerIter_succ, gsorInnerIter_zero, gsorInnerStep_def, WithLp.ofLp_zero,
      Matrix.splittingStep_zero_vec, Matrix.mulVec_neg]
  rw [hd1, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm,
    dotProduct_neg, neg_lt_zero]
  exact huy_pos

/-- **Asymptotic descent guarantee for Newton-GSOR inner iterates**: under Generalized
Ostrowski–Reich (`H.PosDef`, `T_m.PosDef`, `ω ∈ (0, 2)`), when `∇ f x ≠ 0`, all sufficiently large
inner iterates `d_k` satisfy `⟪∇ f x, d_k⟫ < 0` (and hence yield strict objective decrease under
small line-search steps when `f` is differentiable at `x`). -/
theorem eventually_inner_grad_gsorInnerIter_neg_of_posDef {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hg : ∇ f x ≠ 0) (d₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ k in atTop, ⟪∇ f x, gsorInnerIter m ω f x d₀ k⟫ < 0 := by
  have hconv := (gsorInnerIter_tendsto_newtonDir_of_posDef hH hTm hω d₀).1
  have hcont : Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪∇ f x, d⟫) :=
    continuous_const.inner continuous_id
  have hlim : Tendsto (fun k : ℕ ↦ ⟪∇ f x, gsorInnerIter m ω f x d₀ k⟫) atTop
      (𝓝 ⟪∇ f x, newtonDir f x⟫) :=
    (hcont.tendsto (newtonDir f x)).comp hconv
  exact hlim.eventually (Iio_mem_nhds (inner_grad_newtonDir_neg_of_posDef hH hg))

/-- **Explicit tolerance-based descent guarantee**: if `H(f, x).PosDef`, `T_m.PosDef`,
`ω ∈ (0, 2)`, `∇ f x ≠ 0`, and the consecutive step difference satisfies
`‖∇ f x‖ * ‖(Matrix.toEuclideanLin (H⁻¹ * Matrix.gsorN m H ω)).toContinuousLinearMap‖ *`
`‖d_{k+1} - d_k‖ < -⟪∇ f x, newtonDir f x⟫`,
then `d_{k+1}` is strictly a descent direction: `⟪∇ f x, d_{k+1}⟫ < 0`. -/
theorem inner_grad_gsorInnerIter_succ_neg_of_norm_sub_lt {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (d₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (htol : ‖∇ f x‖ *
        ‖(Matrix.toEuclideanLin
          ((hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω)).toContinuousLinearMap‖ *
        ‖gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k‖ <
      -⟪∇ f x, newtonDir f x⟫) :
    ⟪∇ f x, gsorInnerIter m ω f x d₀ (k + 1)⟫ < 0 := by
  have hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω) := by
    simpa using (hH.isUnit_gsorM (𝕜 := ℝ) hTm hω).1
  set E := (hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω
  set Δ := gsorInnerIter m ω f x d₀ (k + 1) - gsorInnerIter m ω f x d₀ k
  have herr : gsorInnerIter m ω f x d₀ (k + 1) - newtonDir f x =
      -(Matrix.toEuclideanLin E Δ) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_neg, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, ← Matrix.neg_mulVec]
    exact gsorInnerIter_sub_newtonDir_eq hM hH.isUnit d₀ k
  have hsplit_inner : ⟪∇ f x, gsorInnerIter m ω f x d₀ (k + 1)⟫ =
      ⟪∇ f x, newtonDir f x⟫ - ⟪∇ f x, Matrix.toEuclideanLin E Δ⟫ := by
    have heq : gsorInnerIter m ω f x d₀ (k + 1) =
        newtonDir f x - Matrix.toEuclideanLin E Δ := by
      calc
        gsorInnerIter m ω f x d₀ (k + 1) =
            newtonDir f x + (gsorInnerIter m ω f x d₀ (k + 1) - newtonDir f x) := by abel
        _ = newtonDir f x - Matrix.toEuclideanLin E Δ := by rw [herr, sub_eq_add_neg]
    rw [heq, inner_sub_right]
  have hcs : |⟪∇ f x, Matrix.toEuclideanLin E Δ⟫| ≤
      ‖∇ f x‖ * ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖Δ‖ := by
    calc
      |⟪∇ f x, Matrix.toEuclideanLin E Δ⟫| ≤ ‖∇ f x‖ * ‖Matrix.toEuclideanLin E Δ‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖∇ f x‖ * (‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖Δ‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanLin E).toContinuousLinearMap.le_opNorm Δ)
          (norm_nonneg _)
      _ = ‖∇ f x‖ * ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖Δ‖ := by ring
  have hneg : -⟪∇ f x, Matrix.toEuclideanLin E Δ⟫ ≤
      |⟪∇ f x, Matrix.toEuclideanLin E Δ⟫| := neg_le_abs _
  linarith

end ConvergenceAndDescent

/-! ### 3. Repaired Algorithm 2 (Newton-GSOR) -/

section RepairedAlg2

variable {n : ℕ}

/-- Minimal inner stopping index `K` satisfying `‖d_{K+1} - d_K‖ < ε₂` starting from `d₀ = 0`
(defaulting to `0` when the stopping set is empty). -/
noncomputable def newtonGSORStopIdx (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε₂ : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, ‖gsorInnerIter m ω f x 0 (k + 1) - gsorInnerIter m ω f x 0 k‖ < ε₂
  then Nat.find h
  else 0

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonGSORStopIdx`. -/
theorem newtonGSORStopIdx_def (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε₂ : ℝ) :
    newtonGSORStopIdx m ω f x ε₂ =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ, ‖gsorInnerIter m ω f x 0 (k + 1) - gsorInnerIter m ω f x 0 k‖ < ε₂
      then Nat.find h
      else 0 := rfl

/-- Repaired Algorithm 2 inner stopping specification: under Generalized Ostrowski–Reich
(`H.PosDef`, `T_m.PosDef`, `ω ∈ (0, 2)`) and `0 < ε₂`, `K = newtonGSORStopIdx m ω f x ε₂`
attains `‖d_{K+1} - d_K‖ < ε₂` minimally. -/
theorem newtonGSORStopIdx_spec {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) {ε₂ : ℝ} (hε : 0 < ε₂) :
    ‖gsorInnerIter m ω f x 0 (newtonGSORStopIdx m ω f x ε₂ + 1) -
        gsorInnerIter m ω f x 0 (newtonGSORStopIdx m ω f x ε₂)‖ < ε₂ ∧
      ∀ j < newtonGSORStopIdx m ω f x ε₂,
        ε₂ ≤ ‖gsorInnerIter m ω f x 0 (j + 1) - gsorInnerIter m ω f x 0 j‖ := by
  classical
  have hex := exists_gsorInnerIter_succ_sub_lt_of_posDef hH hTm hω 0 hε
  simp only [newtonGSORStopIdx_def, hex, ↓reduceDIte]
  refine ⟨Nat.find_spec hex, fun j hj ↦ ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

/-- Repaired Algorithm 2 search direction `d^{(K+1)}` returned by the terminating inner GSOR
loop. -/
noncomputable def newtonGSORDir (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε₂ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  gsorInnerIter m ω f x 0 (newtonGSORStopIdx m ω f x ε₂ + 1)

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonGSORDir`. -/
theorem newtonGSORDir_def (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε₂ : ℝ) :
    newtonGSORDir m ω f x ε₂ =
      gsorInnerIter m ω f x 0 (newtonGSORStopIdx m ω f x ε₂ + 1) := rfl

/-- Repaired Algorithm 2 outer update step `x + d^{(K+1)}`. -/
noncomputable def newtonGSORStep (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lineSearchStep x (newtonGSORDir m ω f x ε₂) 1

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonGSORStep`. -/
theorem newtonGSORStep_def (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonGSORStep m ω f ε₂ x = lineSearchStep x (newtonGSORDir m ω f x ε₂) 1 := rfl

theorem newtonGSORStep_eq_add (m : ℕ) (ω : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonGSORStep m ω f ε₂ x = x + newtonGSORDir m ω f x ε₂ :=
  lineSearchStep_one x (newtonGSORDir m ω f x ε₂)

/-- Repaired Algorithm 2 guarded outer step: stops (`x`) once `‖∇ f x‖ < ε₁`, otherwise takes
`newtonGSORStep m ω f ε₂ x`. -/
noncomputable def newtonGSORAlgStep (m : ℕ) (ω ε₁ ε₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let _ := Classical.propDecidable
  if ‖∇ f x‖ < ε₁ then x else newtonGSORStep m ω f ε₂ x

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonGSORAlgStep`. -/
theorem newtonGSORAlgStep_def (m : ℕ) (ω ε₁ ε₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonGSORAlgStep m ω ε₁ ε₂ f x =
      let _ := Classical.propDecidable
      if ‖∇ f x‖ < ε₁ then x else newtonGSORStep m ω f ε₂ x := rfl

/-- Repaired Algorithm 2 outer iteration sequence `x^{(k)}` from initial guess `x₀`. -/
noncomputable def newtonGSORAlgIter (m : ℕ) (ω ε₁ ε₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (newtonGSORAlgStep m ω ε₁ ε₂ f)^[k] x₀

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonGSORAlgIter`. -/
theorem newtonGSORAlgIter_def (m : ℕ) (ω ε₁ ε₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonGSORAlgIter m ω ε₁ ε₂ f x₀ k = (newtonGSORAlgStep m ω ε₁ ε₂ f)^[k] x₀ := rfl

@[simp, grind =] theorem newtonGSORAlgIter_zero (m : ℕ) (ω ε₁ ε₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    newtonGSORAlgIter m ω ε₁ ε₂ f x₀ 0 = x₀ := rfl

@[simp, grind =] theorem newtonGSORAlgIter_succ (m : ℕ) (ω ε₁ ε₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonGSORAlgIter m ω ε₁ ε₂ f x₀ (k + 1) =
      newtonGSORAlgStep m ω ε₁ ε₂ f (newtonGSORAlgIter m ω ε₁ ε₂ f x₀ k) :=
  Function.iterate_succ_apply' (newtonGSORAlgStep m ω ε₁ ε₂ f) k x₀

/-- Once the outer gradient stopping criterion `‖∇ f x‖ < ε₁` holds, repaired Algorithm 2
terminates immediately at `x`. -/
theorem newtonGSORAlgIter_fixed_of_norm_grad_lt {m : ℕ} {ω ε₁ ε₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖∇ f x‖ < ε₁)
    (k : ℕ) : newtonGSORAlgIter m ω ε₁ ε₂ f x k = x := by
  have hstep : newtonGSORAlgStep m ω ε₁ ε₂ f x = x := by
    classical
    simp only [newtonGSORAlgStep_def, hx, ↓reduceIte]
  induction k with
  | zero => rfl
  | succ k ih => rw [newtonGSORAlgIter_succ, ih, hstep]

/-- Quantitative inner error bound: under Generalized Ostrowski–Reich and `0 < ε₂`,
`‖newtonGSORDir m ω f x ε₂ - newtonDir f x‖ ≤ ‖toEuclideanLin (H⁻¹ * N_ω)‖ * ε₂`. -/
theorem norm_newtonGSORDir_sub_newtonDir_le {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) {ε₂ : ℝ} (hε : 0 < ε₂) :
    ‖newtonGSORDir m ω f x ε₂ - newtonDir f x‖ ≤
      ‖(Matrix.toEuclideanLin
        ((hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω)).toContinuousLinearMap‖ *
        ε₂ := by
  have hM : IsUnit (Matrix.gsorM m (hessianMatrix f x) ω) := by
    simpa using (hH.isUnit_gsorM (𝕜 := ℝ) hTm hω).1
  set E := (hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω
  set K := newtonGSORStopIdx m ω f x ε₂
  set Δ := gsorInnerIter m ω f x 0 (K + 1) - gsorInnerIter m ω f x 0 K
  have herr : newtonGSORDir m ω f x ε₂ - newtonDir f x = -(Matrix.toEuclideanLin E Δ) := by
    rw [newtonGSORDir_def]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_neg, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, ← Matrix.neg_mulVec]
    exact gsorInnerIter_sub_newtonDir_eq hM hH.isUnit 0 K
  have hK := (newtonGSORStopIdx_spec hH hTm hω hε).1
  rw [herr, norm_neg]
  exact ((Matrix.toEuclideanLin E).toContinuousLinearMap.le_opNorm Δ).trans
    (mul_le_mul_of_nonneg_left hK.le (norm_nonneg _))

/-- As inner tolerance `ε₂ → 0⁺`, `newtonGSORDir m ω f x ε₂` converges to `newtonDir f x`. -/
theorem newtonGSORDir_tendsto_newtonDir {m : ℕ} {ω : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef) (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    Tendsto (fun ε₂ : ℝ ↦ newtonGSORDir m ω f x ε₂) (𝓝[>] 0) (𝓝 (newtonDir f x)) := by
  set C : ℝ := ‖(Matrix.toEuclideanLin
    ((hessianMatrix f x)⁻¹ * Matrix.gsorN m (hessianMatrix f x) ω)).toContinuousLinearMap‖
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨η / (C + 1), div_pos hη (by positivity), fun {ε₂} hε_pos hdist ↦ ?_⟩
  have hε_lt : ε₂ < η / (C + 1) := by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using hdist
  have hle := norm_newtonGSORDir_sub_newtonDir_le hH hTm hω hε_pos
  rw [dist_eq_norm]
  have hC1 : 0 ≤ C := norm_nonneg _
  have hlt1 : C * ε₂ ≤ C * (η / (C + 1)) := mul_le_mul_of_nonneg_left hε_lt.le hC1
  have hlt2 : C * (η / (C + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact hle.trans_lt (hlt1.trans_lt hlt2)

/-- For sufficiently small positive inner tolerance `ε₂`, `newtonGSORDir m ω f x ε₂` is a strict
descent direction whenever `H.PosDef`, `T_m.PosDef`, `ω ∈ (0, 2)`, and `∇ f x ≠ 0`. -/
theorem exists_tol_inner_grad_newtonGSORDir_neg {m : ℕ} {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef)
    (hTm : (Matrix.bandedPart m (hessianMatrix f x)).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hg : ∇ f x ≠ 0) :
    ∃ δ > 0, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) δ, ⟪∇ f x, newtonGSORDir m ω f x ε₂⟫ < 0 := by
  have hlim := newtonGSORDir_tendsto_newtonDir hH hTm hω
  have hcont : Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪∇ f x, d⟫) :=
    continuous_const.inner continuous_id
  have hmem : ∀ᶠ ε₂ in 𝓝[>] (0 : ℝ), ⟪∇ f x, newtonGSORDir m ω f x ε₂⟫ < 0 :=
    ((hcont.tendsto _).comp hlim).eventually
      (Iio_mem_nhds (inner_grad_newtonDir_neg_of_posDef hH hg))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := hmem
  refine ⟨δ, hδ_pos, fun ε₂ hε ↦ ?_⟩
  exact hδ ε₂ (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2) hε.1

/-- **Quantitative quadratic convergence of repaired Algorithm 2**: for any SPD quadratic
`q(x) = ½ xᵀ A x - ⟪b, x⟫ + c` with `(bandedPart m A).PosDef` and `ω ∈ (0, 2)`, one outer
Newton-GSOR step lands within `‖toEuclideanLin (A⁻¹ * gsorN m A ω)‖ * ε₂` of the exact global
minimizer `x^* = A⁻¹ b`. -/
theorem norm_newtonGSORStep_quadratic_sub_min_le {m : ℕ} {ω : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hTm : (Matrix.bandedPart m A).PosDef)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {ε₂ : ℝ} (hε : 0 < ε₂) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ (2⁻¹ : ℝ) * (star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) - ⟪b, z⟫ + c
    let xStar : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A⁻¹ b
    hessianMatrix q x = A ∧ IsMinOn q univ xStar ∧
      ‖newtonGSORStep m ω q ε₂ x - xStar‖ ≤
        ‖(Matrix.toEuclideanLin (A⁻¹ * Matrix.gsorN m A ω)).toContinuousLinearMap‖ * ε₂ := by
  intro q xStar
  have hAsym : A.IsSymm := hA.isHermitian
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
      (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_sym : ∀ u v, L u v = L v u := fun u v ↦ by
    change ⟪Matrix.toEuclideanLin A u, v⟫ = ⟪Matrix.toEuclideanLin A v, u⟫
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial]
    rw [dotProduct_comm _ (A *ᵥ u.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hAsym.eq, dotProduct_comm]
  have hB : ∀ z : EuclideanSpace ℝ (Fin n),
      HasGradientAt q (Matrix.toEuclideanLin A z - b) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hq_eq : q = fun w ↦ (2⁻¹ : ℝ) • L w w - ⟪b, w⟫ + c := by
      ext w
      change (2⁻¹ : ℝ) * (star w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) - ⟪b, w⟫ + c =
        (2⁻¹ : ℝ) * ⟪Matrix.toEuclideanLin A w, w⟫ - ⟪b, w⟫ + c
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm]
    have hdiff1 : HasFDerivAt (fun w ↦ (2⁻¹ : ℝ) • L w w)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin A z)) z := by
      refine ((L.hasFDerivAt_apply_self z).const_smul (2⁻¹ : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, hL_sym v z, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply]
      change (2⁻¹ : ℝ) * (⟪Matrix.toEuclideanLin A z, v⟫ + ⟪Matrix.toEuclideanLin A z, v⟫) =
        ⟪Matrix.toEuclideanLin A z, v⟫
      ring
    have hdiff2 : HasFDerivAt (fun w ↦ ⟪b, w⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b) z :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b).hasFDerivAt
    rw [hq_eq, map_sub]
    exact (hdiff1.sub hdiff2).add_const c
  have hgrad_eq : ∇ q = fun z ↦ Matrix.toEuclideanLin A z - b :=
    funext fun z ↦ (hB z).gradient
  have hH_eq : hessianMatrix q x = A := by
    have hfgrad : fderiv ℝ (∇ q) x = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
      rw [hgrad_eq]
      exact ((Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt.sub_const b).fderiv
    have hop : TauCeti.hessianOperator q x = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
      rw [← TauCeti.fderiv_gradient, hfgrad]
    rw [hessianMatrix_eq_toEuclideanLin_symm, hop]
    exact Matrix.toEuclideanLin.symm_apply_apply A
  have hquad := newtonStep_quadratic_eq_min hA b c x
  have hq_step : newtonStep q x = xStar := hquad.1
  have hsub : newtonGSORStep m ω q ε₂ x - xStar =
      newtonGSORDir m ω q x ε₂ - newtonDir q x := by
    rw [newtonGSORStep_eq_add, ← hq_step, newtonStep_eq_add]
    abel
  refine ⟨hH_eq, hquad.2, ?_⟩
  rw [hsub]
  have hbound := norm_newtonGSORDir_sub_newtonDir_le (m := m) (ω := ω) (f := q) (x := x)
    (hH_eq ▸ hA) (hH_eq ▸ hTm) hω hε
  simpa [hH_eq] using hbound

end RepairedAlg2

/-! ### 4. Compiled-source Algorithm 2 errata witnesses -/

section Alg2Errata

private lemma grad_half_norm_sq_add {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) x = x := by
  have h := TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 c x
  simpa [one_div, one_smul] using h

private lemma hessianMatrix_half_norm_sq_add {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) x = 1 := by
  have hg : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) = id :=
    funext (grad_half_norm_sq_add c)
  have hop : TauCeti.hessianOperator
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← TauCeti.fderiv_gradient, hg, fderiv_id]
  rw [hessianMatrix_eq_toEuclideanLin_symm, hop]
  exact Matrix.toLpLin_symm_id 2

private lemma contDiff_half_norm_sq_add {n : ℕ} (c : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) =
      fun y ↦ (2⁻¹ : ℝ) * (∑ j : Fin n, (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) y) ^ 2) +
        c := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) y = y j := by
      simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [hj, Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)).add contDiff_const
  exact (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)).contDiff.pow 2

private lemma strongConvexOn_half_norm_sq_add {n : ℕ} (c : ℝ) :
    StrongConvexOn univ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2 + c) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun y _ ↦ (((contDiff_half_norm_sq_add c).differentiable (by simp)) y).hasGradientAt)]
  intro u _ v _
  rw [grad_half_norm_sq_add c v, grad_half_norm_sq_add c u, real_inner_self_eq_norm_sq, one_mul]

/-- **Algorithm 2 `ω = 2` oscillation witness (line 256 `ω ∈ (1, 2]`)**: on the `C^∞`
`1`-strongly convex quadratic `f(x) = ½ ‖x‖² + c` over `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), at
`ω = 2` (permitted by `(1, 2]`), nonzero points `x` exist and for every `m : ℕ` and `x ≠ 0` the
inner GSOR sequence from `d₀ = 0` alternates between `0` and `(-2 : ℝ) • x`, so
`‖d_{k+1} - d_k‖ = 2 * ‖x‖` never drops below `ε₂` whenever `ε₂ ≤ 2 * ‖x‖`. -/
theorem erratum_alg2_omega_two_oscillates {n : ℕ} [NeZero n] (c : ℝ) (m : ℕ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 + c
    ContDiff ℝ ⊤ f ∧ StrongConvexOn univ 1 f ∧ (∀ z, (hessianMatrix f z).PosDef) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ∀ k : ℕ,
        gsorInnerIter m 2 f x 0 (2 * k) = 0 ∧
        gsorInnerIter m 2 f x 0 (2 * k + 1) = (-2 : ℝ) • x ∧
        ‖gsorInnerIter m 2 f x 0 (k + 1) - gsorInnerIter m 2 f x 0 k‖ = 2 * ‖x‖ := by
  intro f
  have hf_cinfty : ContDiff ℝ ⊤ f := contDiff_half_norm_sq_add c
  have hsc : StrongConvexOn univ 1 f := strongConvexOn_half_norm_sq_add c
  have hf_pd : ∀ z, (hessianMatrix f z).PosDef := fun z ↦ by
    rw [hessianMatrix_half_norm_sq_add]
    exact Matrix.PosDef.one
  have hex_x0 : ∃ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
    simp at h0
  refine ⟨hf_cinfty, hsc, hf_pd, hex_x0, fun x hx k ↦ ?_⟩
  have hH : hessianMatrix f x = 1 := hessianMatrix_half_norm_sq_add c x
  have hg : ∇ f x = x := grad_half_norm_sq_add c x
  have hT : Matrix.bandedPart m (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext i j
    rw [Matrix.bandedPart_apply]
    by_cases hij : i = j
    · subst hij; simp [Nat.dist_self]
    · simp [hij]
  have hE : Matrix.bandedStrictLowerNegPart m (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext i j
    rw [Matrix.bandedStrictLowerNegPart_apply]
    by_cases hlt : j.val + m < i.val
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hlt, hne]
    · simp [hlt]
  have hF : Matrix.bandedStrictUpperNegPart m (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext i j
    rw [Matrix.bandedStrictUpperNegPart_apply]
    by_cases hlt : i.val + m < j.val
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hlt, hne]
    · simp [hlt]
  have hstep_val : ∀ d : EuclideanSpace ℝ (Fin n),
      gsorInnerStep m 2 f x d = -d + (-2 : ℝ) • x := by
    intro d
    rw [gsorInnerStep_eq_mulVec_add m (by norm_num), hH, hg]
    have hG : Matrix.gsorMatrix m (1 : Matrix (Fin n) (Fin n) ℝ) 2 = -1 := by
      rw [Matrix.gsorMatrix_def, hT, hE, hF]
      simp only [smul_zero, sub_zero, inv_one, add_zero, Matrix.one_mul]
      ext i j
      by_cases hij : i = j
      · simp [hij]; norm_num
      · simp [hij]
    have hM2 : (2 : ℝ) • (Matrix.bandedPart m (1 : Matrix (Fin n) (Fin n) ℝ) -
        (2 : ℝ) • Matrix.bandedStrictLowerNegPart m (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (2 : ℝ) • 1 := by
      rw [hT, hE]
      simp
    rw [hG, hM2, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp
  have heven_odd : ∀ j : ℕ,
      gsorInnerIter m 2 f x 0 (2 * j) = 0 ∧
      gsorInnerIter m 2 f x 0 (2 * j + 1) = (-2 : ℝ) • x := by
    intro j
    induction j with
    | zero => simp [hstep_val]
    | succ j ih =>
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have h2 : 2 * (j + 1) + 1 = 2 * (j + 1) + 1 := rfl
      have hev : gsorInnerIter m 2 f x 0 (2 * (j + 1)) = 0 := by
        rw [h1, gsorInnerIter_succ, ih.2, hstep_val, neg_add_cancel]
      have hod : gsorInnerIter m 2 f x 0 (2 * (j + 1) + 1) = (-2 : ℝ) • x := by
        rw [h2, gsorInnerIter_succ, hev, hstep_val, neg_zero, zero_add]
      exact ⟨hev, hod⟩
  refine ⟨(heven_odd k).1, (heven_odd k).2, ?_⟩
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj : j + j = 2 * j := by omega
    rw [hj, (heven_odd j).1, (heven_odd j).2, sub_zero, norm_smul, norm_neg,
      Real.norm_of_nonneg zero_le_two]
  · rw [(heven_odd j).2, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, (heven_odd (j + 1)).1,
      zero_sub, neg_smul, neg_neg, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- **Algorithm 2 stopping criterion witness (line 258 `‖f(x^{(k)})‖ < ε₁`)**:
1. On `f(x) = ½ ‖x‖² + 10` over `EuclideanSpace ℝ (Fin 2)`, `0` is the unique global minimizer
   (`∇f(0) = 0`), yet `‖f(0)‖ = 10`, so `‖f(0)‖ < ε₁` fails for every `ε₁ ∈ (0, 10]`.
2. On `g(x) = ½ ‖x‖² - ½` over `EuclideanSpace ℝ (Fin 2)`, at `x = !₂[1, 0]`, `‖g(x)‖ = 0 < ε₁`
   holds for every `ε₁ > 0`, even though `∇g(x) = x ≠ 0` and `x` is not optimal (`g 0 < g x`). -/
theorem erratum_alg2_stopping_value_vs_grad :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 + 10
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 - (2⁻¹ : ℝ)
    let xBad : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    (ContDiff ℝ ⊤ f ∧ StrongConvexOn univ 1 f ∧ IsMinOn f univ 0 ∧ ∇ f 0 = 0 ∧
      ∀ ε₁ ≤ (10 : ℝ), ¬ ‖f 0‖ < ε₁) ∧
    (ContDiff ℝ ⊤ g ∧ StrongConvexOn univ 1 g ∧ ∇ g xBad = xBad ∧ ∇ g xBad ≠ 0 ∧
      g 0 < g xBad ∧ ∀ ε₁ > (0 : ℝ), ‖g xBad‖ < ε₁) := by
  intro f g xBad
  have hf_cinfty := contDiff_half_norm_sq_add (n := 2) 10
  have hf_sc := strongConvexOn_half_norm_sq_add (n := 2) 10
  have hf_grad0 : ∇ f 0 = 0 := grad_half_norm_sq_add 10 0
  have hf_min0 : IsMinOn f univ 0 :=
    (fermat_optimality_iff_gradient_eq_zero (hf_sc.convexOn (fun _ ↦ by positivity))
      (hf_cinfty.differentiable (by simp)) 0).mpr hf_grad0
  have hf_norm0 : ‖f 0‖ = 10 := by
    simp [f]
  have hg_eq : g = fun x : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 + (-(2⁻¹ : ℝ)) := by
    ext x; ring
  have hg_cinfty : ContDiff ℝ ⊤ g := hg_eq ▸ contDiff_half_norm_sq_add (-(2⁻¹ : ℝ))
  have hg_sc : StrongConvexOn univ 1 g := hg_eq ▸ strongConvexOn_half_norm_sq_add (-(2⁻¹ : ℝ))
  have hg_grad : ∇ g xBad = xBad := by
    rw [hg_eq]
    exact grad_half_norm_sq_add (-(2⁻¹ : ℝ)) xBad
  have hxBad_norm : ‖xBad‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [xBad, Fin.sum_univ_two]
  have hxBad_ne : xBad ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hxBad_norm
    norm_num at hxBad_norm
  have hg_norm_bad : ‖g xBad‖ = 0 := by
    simp [g, hxBad_norm]
  have hg_lt : g 0 < g xBad := by
    simp [g, hxBad_norm]
  refine ⟨⟨hf_cinfty, hf_sc, hf_min0, hf_grad0, fun ε₁ hε₁ ↦ ?_⟩,
      ⟨hg_cinfty, hg_sc, hg_grad, ?_, hg_lt, fun ε₁ hε₁ ↦ ?_⟩⟩
  · rw [hf_norm0]
    linarith
  · rw [hg_grad]
    exact hxBad_ne
  · simpa [hg_norm_bad] using hε₁

/-- **Algorithm 2 RHS witness (line 261 `f̂ := Δf(x^{(k)})`)**: on `f(x) = ½ ‖x‖²` over
`EuclideanSpace ℝ (Fin 2)`, the scalar Laplacian `∑ i, H_{ii}(x)` is constantly `2` (a scalar
unrelated to `-∇f(x) = -x`), and even interpreting the RHS as `+∇f(x)` (dropping the minus sign)
yields `H(x)⁻¹ (+∇f(x)) = +x` — an ascent direction (`⟪∇f(x), d⟫ > 0`) whose `x + d` iteration
diverges geometrically as `2^k • x₀`. -/
theorem erratum_alg2_laplacian_sign :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let faultyStep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x + WithLp.toLp 2 ((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)
    ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
      (∑ i : Fin 2, hessianMatrix f x₀ i i = 2) ∧
      WithLp.toLp 2 ((hessianMatrix f x₀)⁻¹ *ᵥ (∇ f x₀).ofLp) = x₀ ∧
      0 < ⟪∇ f x₀, WithLp.toLp 2 ((hessianMatrix f x₀)⁻¹ *ᵥ (∇ f x₀).ofLp)⟫ ∧
      (∀ k : ℕ, ‖faultyStep^[k] x₀‖ = (2 : ℝ) ^ k * ‖x₀‖) ∧
      newtonGSORStep 1 1 f (2⁻¹ : ℝ) x₀ = 0 := by
  intro f faultyStep x₀ hx₀
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 + 0 := by
    ext x; ring
  have hgrad : ∇ f x₀ = x₀ := hf_eq ▸ grad_half_norm_sq_add 0 x₀
  have hhess : ∀ x, hessianMatrix f x = 1 := fun x ↦ hf_eq ▸ hessianMatrix_half_norm_sq_add 0 x
  have hhess₀ : hessianMatrix f x₀ = 1 := hhess x₀
  have hlap : ∑ i : Fin 2, hessianMatrix f x₀ i i = 2 := by
    rw [Fin.sum_univ_two, hhess₀]
    norm_num
  have hdir : WithLp.toLp 2 ((hessianMatrix f x₀)⁻¹ *ᵥ (∇ f x₀).ofLp) = x₀ := by
    rw [hhess₀, hgrad, inv_one, Matrix.one_mulVec]
  have hasc : 0 < ⟪∇ f x₀, WithLp.toLp 2 ((hessianMatrix f x₀)⁻¹ *ᵥ (∇ f x₀).ofLp)⟫ := by
    rw [hdir, hgrad, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hfaulty : ∀ x : EuclideanSpace ℝ (Fin 2), faultyStep x = (2 : ℝ) • x := by
    intro x
    have hx_grad : ∇ f x = x := hf_eq ▸ grad_half_norm_sq_add 0 x
    dsimp [faultyStep]
    rw [hhess x, hx_grad, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, two_smul]
  have hpow : ∀ k : ℕ, faultyStep^[k] x₀ = ((2 : ℝ) ^ k) • x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfaulty, smul_smul, pow_succ']
  have hnorm_pow : ∀ k : ℕ, ‖faultyStep^[k] x₀‖ = (2 : ℝ) ^ k * ‖x₀‖ := by
    intro k
    rw [hpow k, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hrepaired : newtonGSORStep 1 1 f (2⁻¹ : ℝ) x₀ = 0 := by
    have hpd : (hessianMatrix f x₀).PosDef := by rw [hhess₀]; exact Matrix.PosDef.one
    have hT : Matrix.bandedPart 1 (hessianMatrix f x₀) = 1 := by
      rw [hhess₀]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.bandedPart_apply]
    have hN : Matrix.gsorN 1 (hessianMatrix f x₀) 1 = 0 := by
      rw [Matrix.gsorN_one, hhess₀]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.bandedStrictUpperNegPart_apply]
    have hbnd : ‖newtonGSORDir 1 1 f x₀ (2⁻¹ : ℝ) - newtonDir f x₀‖ ≤ 0 := by
      have h0 := norm_newtonGSORDir_sub_newtonDir_le (m := 1) (ω := 1) (f := f) (x := x₀)
        hpd (by rw [hT]; exact Matrix.PosDef.one) ⟨zero_lt_one, by norm_num⟩
        (by norm_num : (0 : ℝ) < 2⁻¹)
      simpa [hN] using h0
    have hdir_eq : newtonGSORDir 1 1 f x₀ (2⁻¹ : ℝ) = newtonDir f x₀ :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)
    rw [newtonGSORStep_eq_add, hdir_eq, newtonDir_def, matrixDescentDir_def, hhess₀, hgrad,
      inv_one, Matrix.toLpLin_one, LinearMap.id_apply, add_neg_cancel]
  exact ⟨hlap, hdir, hasc, hnorm_pow, hrepaired⟩

end Alg2Errata

end Papers.arxiv_2311_05311
