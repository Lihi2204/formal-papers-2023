module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Adaptive Heavy Ball Method Under Growth Error Bound Conditions

Formalization of Section 4 (`main2024.tex:883-1232`) of Qinian Jin, *On growth error bound
conditions with an application to heavy ball method* (`arXiv:2310.03947v2`): the adaptive heavy
ball (AHB) optimization method, its Fejér monotonicity and global convergence on finite-dimensional
Euclidean spaces, linear and sublinear convergence rates under Hölder growth error bound
conditions, and the consistent linear least-squares tomography model, proved in Lean with standard
axioms.

Given a continuously differentiable convex objective `f : EuclideanSpace ℝ (Fin d) → ℝ` whose
gradient is globally `L`-Lipschitz (`0 < L`) and whose minimum value `f_*` on a nonempty solution
set `S` is known, the adaptive heavy ball method updates `(x_k, x_{k-1}, \tilde\gamma_k)` with
constant step-size `\alpha_k = (1 + \mu_0) / L` (`0 ≤ \mu_0 < 1`) and adaptive momentum parameter
`\beta_k \in [0, \beta]` (`\beta \in (0, \infty]` modeled on `ℝ≥0∞`) chosen via a computable
surrogate `\tilde\gamma_k` upper-bounding `\gamma_k = ⟪x_k - x_{k-1}, x_k - \hat x⟫_ℝ`.

## Main declarations

* `Papers.arxiv_2310_03947.ahbStepSize`, `Papers.arxiv_2310_03947.ahbIter`,
  `Papers.arxiv_2310_03947.ahbPrevIter`, `Papers.arxiv_2310_03947.ahbGrad`,
  `Papers.arxiv_2310_03947.ahbMomentumDir`, `Papers.arxiv_2310_03947.ahbGammaTilde`,
  `Papers.arxiv_2310_03947.ahbBeta`, `Papers.arxiv_2310_03947.ahbGamma`: constant step-size,
  iterate sequence, previous iterate, gradient, momentum direction, computable surrogate sequence,
  adaptive momentum coefficient, and exact inner-product sequence of the adaptive heavy ball
  method, together with `@[simp, grind =]` recurrence lemmas for finite and infinite `\beta`.
* `Papers.arxiv_2310_03947.sub_add_norm_gradient_sq_div_le_inner`,
  `Papers.arxiv_2310_03947.norm_gradient_sq_div_le_sub`,
  `Papers.arxiv_2310_03947.norm_ahbIter_succ_sub_sq_le_conv5`,
  `Papers.arxiv_2310_03947.norm_ahbIter_succ_sub_sq_le_conv7`,
  `Papers.arxiv_2310_03947.ahbGamma_succ_le_conv9`: gradient cocoercivity, self-bounding
  inequality, polarization upper bounds, and recursive upper bound on `\gamma_k`.
* `Papers.arxiv_2310_03947.ahbGamma_le_ahbGammaTilde`,
  `Papers.arxiv_2310_03947.norm_ahbIter_succ_sub_sq_le`,
  `Papers.arxiv_2310_03947.pos_and_norm_ahbIter_succ_sub_sq_le`: inductive surrogate dominance
  `\gamma_k ≤ \tilde\gamma_k` and strict Fejér-type suboptimality decrease
  `‖x_{k+1} - \hat x‖ ^ 2 ≤ ‖x_k - \hat x‖ ^ 2 - (2 * (1 - \mu_0 ^ 2) / L) * (f x_k - f_*)`.
* `Papers.arxiv_2310_03947.exists_le_mul_one_add_rpow_of_sub_rpow`: Polyak's scalar sequence
  calculus lemma deriving `\Delta_k ≤ \tilde C * (1 + k) ^ (-(1 / (\theta - 1)))` from
  `\Delta_{k+1} ≤ \Delta_k - C * \Delta_k ^ \theta` (`0 < C`, `1 < \theta`).
* `Papers.arxiv_2310_03947.exists_isMinOn_tendsto_ahbIter`,
  `Papers.arxiv_2310_03947.norm_ahbIter_succ_sub_sq_le_linear_sharp`,
  `Papers.arxiv_2310_03947.norm_ahbIter_succ_sub_sq_le_linear`,
  `Papers.arxiv_2310_03947.exists_norm_ahbIter_sub_le_rpow_of_holder_growth`,
  `Papers.arxiv_2310_03947.exists_isMinOn_tendsto_and_rates_ahbIter`: global iterate convergence
  to a minimizer `x^\dag \in S` on `EuclideanSpace ℝ (Fin d)` and linear (`\alpha = 2`) and
  sublinear (`\alpha > 2`) convergence rates under Hölder growth error bounds.
* `Papers.arxiv_2310_03947.leastSquaresObj`,
  `Papers.arxiv_2310_03947.exists_quad_growth_leastSquaresObj`,
  `Papers.arxiv_2310_03947.exists_linear_convergence_ahbIter_leastSquaresObj`,
  `Papers.arxiv_2310_03947.cappedQuarticObj`,
  `Papers.arxiv_2310_03947.exists_sublinear_convergence_ahbIter_cappedQuarticObj`: consistent
  linear least-squares tomography objective (satisfying global quadratic growth without requiring
  trivial kernel or strong convexity) and a smooth convex capped-quartic witness satisfying all
  hypotheses of the `\alpha = 4 > 2` sublinear rate regime.

## Source correspondence

From `main2024.tex`, Section 4 (lines 883–1232):

* Equations `\label{conv.4}`, `\label{conv.10}` and
  Algorithm 1: `ahbStepSize`, `ahbIter`, `ahbPrevIter`, `ahbGrad`,
  `ahbMomentumDir`, `ahbGammaTilde`, `ahbBeta`, `ahbGamma`.
* Equations `\label{conv.5}`, `\label{conv.9}`:
  `sub_add_norm_gradient_sq_div_le_inner`, `norm_gradient_sq_div_le_sub`,
  `norm_ahbIter_succ_sub_sq_le_conv5`, `norm_ahbIter_succ_sub_sq_le_conv7`,
  `ahbGamma_succ_le_conv9`.
* Lemma 4.2: `ahbGamma_le_ahbGammaTilde`.
* Lemma 4.3: `norm_ahbIter_succ_sub_sq_le`,
  `pos_and_norm_ahbIter_succ_sub_sq_le`, `norm_ahbIter_succ_sub_le`.
* Lemma 4.4: `exists_le_mul_one_add_rpow_of_sub_rpow`.
* Theorem 4.5:
  `exists_isMinOn_tendsto_ahbIter`, `norm_ahbIter_succ_sub_sq_le_linear_sharp`,
  `norm_ahbIter_succ_sub_sq_le_linear`, `exists_norm_ahbIter_sub_le_rpow_of_holder_growth`,
  `exists_isMinOn_tendsto_and_rates_ahbIter`.
* Example 4.6 (lines 1190–1216): `leastSquaresObj`, `exists_quad_growth_leastSquaresObj`,
  `exists_linear_convergence_ahbIter_leastSquaresObj`, plus `cappedQuarticObj` and
  `exists_sublinear_convergence_ahbIter_cappedQuarticObj`.

## Formalization Notes

None. Note that in the proof of the `\alpha = 2` case of Theorem 4.5, combining
`c_0 = 2(1 - \mu_0^2)/L` with `2 ^ (-2) = 1 / 4` yields the sharper linear contraction constant
`1 - (1 - \mu_0^2)\kappa / (2L)`, which immediately implies the stated bound
`1 - (1 - \mu_0^2)\kappa / (4L)` in `\label{AHB.rate1}`; both bounds are formalized below.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL
  convexOn_iff_inner_sub_nonneg_of_hasGradientAt)

namespace Papers.arxiv_2310_03947

/-! ### Adaptive Heavy Ball (AHB) Iteration and Recurrence API -/

section AlgorithmAHB

/-- Constant step-size `(1 + μ₀) / L` of the adaptive heavy ball method. -/
def ahbStepSize (L μ₀ : ℝ) : ℝ := (1 + μ₀) / L

/-- Defining formula for `ahbStepSize`. -/
theorem ahbStepSize_def (L μ₀ : ℝ) : ahbStepSize L μ₀ = (1 + μ₀) / L := by rfl

private lemma ahbStepSize_nonneg {L μ₀ : ℝ} (hL : 0 < L) (hμ₀ : 0 ≤ μ₀) : 0 ≤ ahbStepSize L μ₀ :=
  div_nonneg (by linarith) hL.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def ahbBetaFormula (L μ₀ : ℝ) (β : ℝ≥0∞) (g m : E) (γ_tilde : ℝ) : ℝ :=
  if ‖m‖ = 0 then 0
  else (min (ENNReal.ofReal (max 0 ((ahbStepSize L μ₀ * ⟪g, m⟫_ℝ - γ_tilde) / ‖m‖ ^ 2))) β).toReal

private def ahbState (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) : ℕ → E × E × ℝ
  | 0 => (x₀, x₀, 0)
  | k + 1 =>
    let st := ahbState f f_star L μ₀ β x₀ k
    let xk := st.1; let xprev := st.2.1; let gt := st.2.2
    let gk := gradient f xk; let mk := xk - xprev
    let bk := ahbBetaFormula L μ₀ β gk mk gt
    let xnext := xk - ahbStepSize L μ₀ • gk + bk • mk
    let gtnext :=
      ‖xnext - xk‖ ^ 2 - ahbStepSize L μ₀ * (f xk - f_star + ‖gk‖ ^ 2 / (2 * L)) + bk * gt
    (xnext, xk, gtnext)

/-- Iterate `x_k` generated by the adaptive heavy ball method. -/
def ahbIter (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : E :=
  (ahbState f f_star L μ₀ β x₀ k).1

/-- Previous iterate `x_{k-1}` at step `k` (with convention `x_{-1} = x₀` at `k = 0`). -/
def ahbPrevIter (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : E :=
  (ahbState f f_star L μ₀ β x₀ k).2.1

/-- Computable surrogate scalar `γ̃_k` of the adaptive heavy ball method. -/
def ahbGammaTilde (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : ℝ :=
  (ahbState f f_star L μ₀ β x₀ k).2.2

/-- Gradient `g_k := gradient f x_k` evaluated at the `k`-th iterate. -/
def ahbGrad (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : E :=
  gradient f (ahbIter f f_star L μ₀ β x₀ k)

/-- Momentum direction `m_k := x_k - x_{k-1}` at the `k`-th iteration. -/
def ahbMomentumDir (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : E :=
  ahbIter f f_star L μ₀ β x₀ k - ahbPrevIter f f_star L μ₀ β x₀ k

/-- Adaptive momentum coefficient `β_k ∈ [0, β]` at the `k`-th iteration. -/
def ahbBeta (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) : ℝ :=
  ahbBetaFormula L μ₀ β (ahbGrad f f_star L μ₀ β x₀ k) (ahbMomentumDir f f_star L μ₀ β x₀ k)
    (ahbGammaTilde f f_star L μ₀ β x₀ k)

/-- Exact solution-dependent inner product `γ_k := ⟪m_k, x_k - x_hat⟫_ℝ` with respect to a
reference point `x_hat`. -/
def ahbGamma (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ x_hat : E) (k : ℕ) : ℝ :=
  ⟪ahbMomentumDir f f_star L μ₀ β x₀ k, ahbIter f f_star L μ₀ β x₀ k - x_hat⟫_ℝ

/-- Defining formula for `ahbGrad`. -/
theorem ahbGrad_def (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ahbGrad f f_star L μ₀ β x₀ k = gradient f (ahbIter f f_star L μ₀ β x₀ k) := by rfl

/-- Defining formula for `ahbMomentumDir`. -/
theorem ahbMomentumDir_def (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ahbMomentumDir f f_star L μ₀ β x₀ k =
      ahbIter f f_star L μ₀ β x₀ k - ahbPrevIter f f_star L μ₀ β x₀ k := by rfl

/-- Defining formula for `ahbBeta`. -/
theorem ahbBeta_def (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ahbBeta f f_star L μ₀ β x₀ k =
      if ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ = 0 then 0
      else
        (min (ENNReal.ofReal (max 0
          ((ahbStepSize L μ₀ * ⟪ahbGrad f f_star L μ₀ β x₀ k,
              ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ -
            ahbGammaTilde f f_star L μ₀ β x₀ k) /
            ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2))) β).toReal := by rfl

/-- Defining formula for `ahbGamma`. -/
theorem ahbGamma_def (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ x_hat : E) (k : ℕ) :
    ahbGamma f f_star L μ₀ β x₀ x_hat k =
      ⟪ahbMomentumDir f f_star L μ₀ β x₀ k, ahbIter f f_star L μ₀ β x₀ k - x_hat⟫_ℝ := by rfl

@[simp, grind =] theorem ahbIter_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) :
    ahbIter f f_star L μ₀ β x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem ahbPrevIter_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) :
    ahbPrevIter f f_star L μ₀ β x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem ahbPrevIter_succ (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E)
    (k : ℕ) : ahbPrevIter f f_star L μ₀ β x₀ (k + 1) = ahbIter f f_star L μ₀ β x₀ k := by rfl

@[simp, grind =] theorem ahbMomentumDir_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) :
    ahbMomentumDir f f_star L μ₀ β x₀ 0 = 0 := by simp [ahbMomentumDir_def]

@[simp, grind =] theorem ahbIter_succ (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ahbIter f f_star L μ₀ β x₀ (k + 1) =
      ahbIter f f_star L μ₀ β x₀ k - ahbStepSize L μ₀ • ahbGrad f f_star L μ₀ β x₀ k +
        ahbBeta f f_star L μ₀ β x₀ k • ahbMomentumDir f f_star L μ₀ β x₀ k := by rfl

/-- At step `k + 1`, the momentum direction `m_{k+1} = x_{k+1} - x_k` equals
`-α_k • g_k + β_k • m_k`. -/
@[simp, grind =] theorem ahbMomentumDir_succ (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E)
    (k : ℕ) : ahbMomentumDir f f_star L μ₀ β x₀ (k + 1) =
      -ahbStepSize L μ₀ • ahbGrad f f_star L μ₀ β x₀ k +
        ahbBeta f f_star L μ₀ β x₀ k • ahbMomentumDir f f_star L μ₀ β x₀ k := by
  rw [ahbMomentumDir_def, ahbPrevIter_succ, ahbIter_succ, neg_smul]; abel

@[simp, grind =] theorem ahbGammaTilde_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) :
    ahbGammaTilde f f_star L μ₀ β x₀ 0 = 0 := by rfl

/-- Recurrence relation for the computable surrogate `γ̃_{k+1}` in terms of `m_{k+1}`, `f(x_k)`,
`‖g_k‖`, and `γ̃_k`. -/
@[simp, grind =] theorem ahbGammaTilde_succ (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E)
    (k : ℕ) : ahbGammaTilde f f_star L μ₀ β x₀ (k + 1) =
      ‖ahbMomentumDir f f_star L μ₀ β x₀ (k + 1)‖ ^ 2 -
        ahbStepSize L μ₀ * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star +
          ‖ahbGrad f f_star L μ₀ β x₀ k‖ ^ 2 / (2 * L)) +
        ahbBeta f f_star L μ₀ β x₀ k * ahbGammaTilde f f_star L μ₀ β x₀ k := by rfl

@[simp, grind =] theorem ahbGamma_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ x_hat : E) :
    ahbGamma f f_star L μ₀ β x₀ x_hat 0 = 0 := by simp [ahbGamma_def]

/-- When `m_k = 0`, the adaptive momentum coefficient `β_k` vanishes. -/
theorem ahbBeta_of_eq_zero {f : E → ℝ} {f_star L μ₀ : ℝ} {β : ℝ≥0∞} {x₀ : E} {k : ℕ}
    (hm : ahbMomentumDir f f_star L μ₀ β x₀ k = 0) :
    ahbBeta f f_star L μ₀ β x₀ k = 0 := by simp [ahbBeta_def, hm]

@[simp, grind =] theorem ahbBeta_zero (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) :
    ahbBeta f f_star L μ₀ β x₀ 0 = 0 :=
  ahbBeta_of_eq_zero (ahbMomentumDir_zero f f_star L μ₀ β x₀)

/-- When `m_k ≠ 0`, `β_k` evaluates to the capped nonnegative projection onto `[0, β]`. -/
theorem ahbBeta_of_ne_zero {f : E → ℝ} {f_star L μ₀ : ℝ} {β : ℝ≥0∞} {x₀ : E} {k : ℕ}
    (hm : ahbMomentumDir f f_star L μ₀ β x₀ k ≠ 0) :
    ahbBeta f f_star L μ₀ β x₀ k =
      (min (ENNReal.ofReal (max 0
        ((ahbStepSize L μ₀ * ⟪ahbGrad f f_star L μ₀ β x₀ k,
            ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ -
          ahbGammaTilde f f_star L μ₀ β x₀ k) /
          ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2))) β).toReal := by
  rw [ahbBeta_def, ite_eq_right_iff.2 fun h ↦ absurd (norm_eq_zero.1 h) hm]

/-- Explicit real `min`/`max` formula for `β_k` when `β = (b : ℝ≥0)` is finite and `m_k ≠ 0`. -/
theorem ahbBeta_of_coe {f : E → ℝ} {f_star L μ₀ : ℝ} {b : ℝ≥0} {x₀ : E} {k : ℕ}
    (hm : ahbMomentumDir f f_star L μ₀ (b : ℝ≥0∞) x₀ k ≠ 0) :
    ahbBeta f f_star L μ₀ (b : ℝ≥0∞) x₀ k =
      min (max 0 ((ahbStepSize L μ₀ *
          ⟪ahbGrad f f_star L μ₀ (b : ℝ≥0∞) x₀ k,
            ahbMomentumDir f f_star L μ₀ (b : ℝ≥0∞) x₀ k⟫_ℝ -
        ahbGammaTilde f f_star L μ₀ (b : ℝ≥0∞) x₀ k) /
        ‖ahbMomentumDir f f_star L μ₀ (b : ℝ≥0∞) x₀ k‖ ^ 2)) (b : ℝ) := by
  rw [ahbBeta_of_ne_zero hm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min (le_max_left 0 _) b.coe_nonneg)]

/-- Explicit uncapped `max 0 (...)` formula for `β_k` when `β = ⊤` (`β = ∞`) and `m_k ≠ 0`. -/
theorem ahbBeta_of_top {f : E → ℝ} {f_star L μ₀ : ℝ} {x₀ : E} {k : ℕ}
    (hm : ahbMomentumDir f f_star L μ₀ ⊤ x₀ k ≠ 0) :
    ahbBeta f f_star L μ₀ ⊤ x₀ k =
      max 0 ((ahbStepSize L μ₀ *
          ⟪ahbGrad f f_star L μ₀ ⊤ x₀ k, ahbMomentumDir f f_star L μ₀ ⊤ x₀ k⟫_ℝ -
        ahbGammaTilde f f_star L μ₀ ⊤ x₀ k) /
        ‖ahbMomentumDir f f_star L μ₀ ⊤ x₀ k‖ ^ 2) := by
  rw [ahbBeta_of_ne_zero hm, min_top_right, ENNReal.toReal_ofReal (le_max_left 0 _)]

/-- Every adaptive momentum coefficient `β_k` is nonnegative. -/
theorem ahbBeta_nonneg (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    0 ≤ ahbBeta f f_star L μ₀ β x₀ k := by
  rw [ahbBeta_def]; split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Every adaptive momentum coefficient `β_k` satisfies `ENNReal.ofReal β_k ≤ β`. -/
theorem ofReal_ahbBeta_le (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ENNReal.ofReal (ahbBeta f f_star L μ₀ β x₀ k) ≤ β := by
  rw [ahbBeta_def]; split_ifs
  · simp
  · rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
    exact min_le_right _ _

/-- For `0 < β`, the adaptive momentum coefficient `β_k` is strictly positive if and only if
`m_k ≠ 0` and `γ̃_k < ahbStepSize L μ₀ * ⟪g_k, m_k⟫_ℝ`. -/
theorem ahbBeta_pos_iff {f : E → ℝ} {f_star L μ₀ : ℝ} {β : ℝ≥0∞} (hβ : 0 < β) (x₀ : E) (k : ℕ) :
    0 < ahbBeta f f_star L μ₀ β x₀ k ↔
      ahbMomentumDir f f_star L μ₀ β x₀ k ≠ 0 ∧
        ahbGammaTilde f f_star L μ₀ β x₀ k <
          ahbStepSize L μ₀ *
            ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ := by
  set m := ahbMomentumDir f f_star L μ₀ β x₀ k
  set num := ahbStepSize L μ₀ * ⟪ahbGrad f f_star L μ₀ β x₀ k, m⟫_ℝ -
      ahbGammaTilde f f_star L μ₀ β x₀ k
  by_cases hm : m = 0
  · simp [ahbBeta_of_eq_zero hm, hm]
  · rw [ahbBeta_of_ne_zero hm]
    have hm2 : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
    have hfin : min (ENNReal.ofReal (max 0 (num / ‖m‖ ^ 2))) β ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    rw [ENNReal.toReal_pos_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨hr, _⟩, _⟩
      rw [ENNReal.ofReal_pos, lt_max_iff] at hr
      exact ⟨hm, sub_pos.1 ((div_pos_iff_of_pos_right hm2).1 (hr.resolve_left (lt_irrefl 0)))⟩
    · rintro ⟨_, hlt⟩
      exact ⟨⟨ENNReal.ofReal_pos.2 (lt_max_of_lt_right (div_pos (sub_pos.2 hlt) hm2)), hβ⟩,
        hfin.lt_top⟩

/-- Whenever `m_k ≠ 0`, `β_k` minimizes the quadratic function
`t ↦ t ^ 2 * ‖m_k‖ ^ 2 + 2 * t * γ̃_k - 2 * α_k * t * ⟪g_k, m_k⟫_ℝ` over all `t ≥ 0` with
`ENNReal.ofReal t ≤ β`. -/
theorem ahbBeta_quad_le {f : E → ℝ} {f_star L μ₀ : ℝ} {β : ℝ≥0∞} {x₀ : E} {k : ℕ}
    (hm : ahbMomentumDir f f_star L μ₀ β x₀ k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (htβ : ENNReal.ofReal t ≤ β) :
    ahbBeta f f_star L μ₀ β x₀ k ^ 2 * ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2 +
        2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGammaTilde f f_star L μ₀ β x₀ k -
        2 * ahbStepSize L μ₀ * ahbBeta f f_star L μ₀ β x₀ k *
          ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ ≤
      t ^ 2 * ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2 +
        2 * t * ahbGammaTilde f f_star L μ₀ β x₀ k -
        2 * ahbStepSize L μ₀ * t *
          ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ := by
  set m := ahbMomentumDir f f_star L μ₀ β x₀ k; set g := ahbGrad f f_star L μ₀ β x₀ k
  set gt := ahbGammaTilde f f_star L μ₀ β x₀ k; set α := ahbStepSize L μ₀
  set bk := ahbBeta f f_star L μ₀ β x₀ k
  have hm2 : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
  set t_star := (α * ⟪g, m⟫_ℝ - gt) / ‖m‖ ^ 2
  have hcomp : ∀ s : ℝ, s ^ 2 * ‖m‖ ^ 2 + 2 * s * gt - 2 * α * s * ⟪g, m⟫_ℝ =
      ‖m‖ ^ 2 * ((s - t_star) ^ 2 - t_star ^ 2) := fun s ↦ by
    have hne : ‖m‖ ^ 2 ≠ 0 := hm2.ne'; dsimp only [t_star]; field_simp; ring
  rw [hcomp bk, hcomp t]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hm2.le
  have hbk_eq : bk = (min (ENNReal.ofReal (max 0 t_star)) β).toReal := ahbBeta_of_ne_zero hm
  by_cases hts : t_star ≤ 0
  · have hbk0 : bk = 0 := by simp [hbk_eq, max_eq_left hts]
    rw [hbk0]; nlinarith
  · push Not at hts
    have hmax : max 0 t_star = t_star := max_eq_right hts.le
    by_cases hleβ : ENNReal.ofReal t_star ≤ β
    · have hbk_ts : bk = t_star := by
        rw [hbk_eq, hmax, min_eq_left hleβ, ENNReal.toReal_ofReal hts.le]
      rw [hbk_ts, sub_self]; nlinarith [sq_nonneg (t - t_star)]
    · push Not at hleβ
      have hβ_fin : β ≠ ⊤ := ne_top_of_lt hleβ
      have hbk_β : bk = β.toReal := by rw [hbk_eq, hmax, min_eq_right hleβ.le]
      have ht_le_bk : t ≤ bk := by
        rw [hbk_β, ← ENNReal.ofReal_le_iff_le_toReal hβ_fin]; exact htβ
      have hbk_lt_ts : bk < t_star := by
        by_contra! hge
        exact hleβ.not_ge ((ENNReal.ofReal_le_ofReal hge).trans_eq
          (hbk_β ▸ ENNReal.ofReal_toReal hβ_fin))
      nlinarith

private lemma ahbBeta_quad_nonpos (f : E → ℝ) (f_star L μ₀ : ℝ) (β : ℝ≥0∞) (x₀ : E) (k : ℕ) :
    ahbBeta f f_star L μ₀ β x₀ k ^ 2 * ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2 +
        2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGammaTilde f f_star L μ₀ β x₀ k -
        2 * ahbStepSize L μ₀ * ahbBeta f f_star L μ₀ β x₀ k *
          ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ ≤ 0 := by
  by_cases hm : ahbMomentumDir f f_star L μ₀ β x₀ k = 0
  · simp [ahbBeta_of_eq_zero hm, hm]
  · simpa using ahbBeta_quad_le hm le_rfl (by simp)

end AlgorithmAHB

/-! ### Co-coercivity Inequalities and Surrogate Dominance / Descent Lemmas -/

section HilbertAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasLipschitzGrad_of_differentiable {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_diff : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt, hlip⟩

/-- A differentiable function on a Hilbert space whose `gradient` is globally `L`-Lipschitz
(`0 ≤ L`) is automatically `C^1` (`ContDiff ℝ 1`), so `ContDiff ℝ 1 f` and `Differentiable ℝ f`
coincide under Lipschitz continuity of `gradient f`. -/
theorem contDiff_one_iff_differentiable_of_lipschitz_gradient {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f := by
  refine ⟨fun h ↦ h.differentiable one_ne_zero, fun hd ↦ contDiff_one_iff_fderiv.2 ⟨hd, ?_⟩⟩
  have hsmooth := hasLipschitzGrad_of_differentiable hL hd hlip
  rw [← toDual_comp_gradient (𝕜 := ℝ) (F := E) (f := f)]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hsmooth.continuous_grad

/-- Gradient cocoercivity lower bound at any global minimizer `x_hat` of a convex differentiable
function with `L`-Lipschitz gradient (`0 < L`):
`f x - f x_hat + ‖gradient f x‖ ^ 2 / (2 * L) ≤ ⟪gradient f x, x - x_hat⟫_ℝ`. -/
theorem sub_add_norm_gradient_sq_div_le_inner {f : E → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x_hat : E} (hmin : IsMinOn f univ x_hat) (x : E) :
    f x - f x_hat + ‖gradient f x‖ ^ 2 / (2 * L) ≤ ⟪gradient f x, x - x_hat⟫_ℝ := by
  have hsmooth := hasLipschitzGrad_of_differentiable hL.le hf_diff hlip
  have hzero : gradient f x_hat = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf_conv
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x x_hat
  rw [hzero, zero_sub, norm_neg, show x_hat - x = -(x - x_hat) by abel, inner_neg_right] at hbreg
  have hdiv : 1 / (2 * L) * ‖gradient f x‖ ^ 2 = ‖gradient f x‖ ^ 2 / (2 * L) := by ring
  linarith

/-- Self-bounding gradient inequality `‖gradient f x‖ ^ 2 / (2 * L) ≤ f x - f x_hat` at any global
minimizer `x_hat` of a differentiable function with `L`-Lipschitz gradient (`0 < L`). -/
theorem norm_gradient_sq_div_le_sub {f : E → ℝ} {L : ℝ}
    (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x_hat : E} (hmin : IsMinOn f univ x_hat) (x : E) :
    ‖gradient f x‖ ^ 2 / (2 * L) ≤ f x - f x_hat := by
  have hsmooth := hasLipschitzGrad_of_differentiable hL.le hf_diff hlip
  exact (div_le_iff₀ (by positivity)).2
    (by linarith [hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x])

/-- Polarization and cocoercivity upper bound on `‖x_{k+1} - x_hat‖ ^ 2` before substituting the
explicit `μ₀` suboptimality bound. -/
theorem norm_ahbIter_succ_sub_sq_le_conv5 {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (hμ₀ : 0 ≤ μ₀)
    (β : ℝ≥0∞) (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star)
    (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ^ 2 ≤
      ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ ^ 2 -
        (1 / L - ahbStepSize L μ₀) * ahbStepSize L μ₀ * ‖ahbGrad f f_star L μ₀ β x₀ k‖ ^ 2 -
        2 * ahbStepSize L μ₀ * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star) -
        2 * ahbStepSize L μ₀ * ahbBeta f f_star L μ₀ β x₀ k *
          ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ +
        ahbBeta f f_star L μ₀ β x₀ k ^ 2 * ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2 +
        2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
  set xk := ahbIter f f_star L μ₀ β x₀ k; set gk := ahbGrad f f_star L μ₀ β x₀ k
  set mk := ahbMomentumDir f f_star L μ₀ β x₀ k; set bk := ahbBeta f f_star L μ₀ β x₀ k
  set αk := ahbStepSize L μ₀
  have hstep : ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat =
      (xk - x_hat) + (bk • mk - αk • gk) := by rw [ahbIter_succ]; abel
  have hexp : ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ^ 2 =
      ‖xk - x_hat‖ ^ 2 + αk ^ 2 * ‖gk‖ ^ 2 - 2 * αk * bk * ⟪gk, mk⟫_ℝ + bk ^ 2 * ‖mk‖ ^ 2 -
        2 * αk * ⟪gk, xk - x_hat⟫_ℝ + 2 * bk * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
    rw [hstep, norm_add_sq_real (xk - x_hat) (bk • mk - αk • gk),
      norm_sub_sq_real (bk • mk) (αk • gk), norm_smul, norm_smul,
      Real.norm_of_nonneg (ahbBeta_nonneg f f_star L μ₀ β x₀ k),
      Real.norm_of_nonneg (ahbStepSize_nonneg hL hμ₀), real_inner_smul_left, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm mk gk,
      real_inner_comm mk (xk - x_hat), real_inner_comm gk (xk - x_hat), ahbGamma_def]
    dsimp only [xk, gk, mk, bk, αk]; ring
  have hcoco : f xk - f_star + ‖gk‖ ^ 2 / (2 * L) ≤ ⟪gk, xk - x_hat⟫_ℝ := by
    rw [← hf_star]; exact sub_add_norm_gradient_sq_div_le_inner hf_conv hf_diff hL hlip hmin xk
  have hmul : 2 * αk * (f xk - f_star + ‖gk‖ ^ 2 / (2 * L)) ≤ 2 * αk * ⟪gk, xk - x_hat⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoco (mul_nonneg zero_le_two (ahbStepSize_nonneg hL hμ₀))
  have halg : 2 * αk * (‖gk‖ ^ 2 / (2 * L)) = (1 / L) * αk * ‖gk‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'; field_simp
  rw [hexp]; linarith

/-- One-step squared distance upper bound after substituting `α_k = (1 + μ₀) / L` and
`‖g_k‖ ^ 2 / (2 * L) ≤ f(x_k) - f_*`. -/
theorem norm_ahbIter_succ_sub_sq_le_conv7 {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (hμ₀ : 0 ≤ μ₀)
    (β : ℝ≥0∞) (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star)
    (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ^ 2 ≤
      ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ ^ 2 -
        2 * (1 - μ₀) * ahbStepSize L μ₀ * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star) +
        ahbBeta f f_star L μ₀ β x₀ k ^ 2 * ‖ahbMomentumDir f f_star L μ₀ β x₀ k‖ ^ 2 -
        2 * ahbStepSize L μ₀ * ahbBeta f f_star L μ₀ β x₀ k *
          ⟪ahbGrad f f_star L μ₀ β x₀ k, ahbMomentumDir f f_star L μ₀ β x₀ k⟫_ℝ +
        2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
  have hc5 := norm_ahbIter_succ_sub_sq_le_conv5 hf_conv hf_diff hL hlip hμ₀ β x₀ hmin hf_star k
  set xk := ahbIter f f_star L μ₀ β x₀ k; set gk := ahbGrad f f_star L μ₀ β x₀ k
  set αk := ahbStepSize L μ₀
  have hself : ‖gk‖ ^ 2 / (2 * L) ≤ f xk - f_star := by
    rw [← hf_star]; exact norm_gradient_sq_div_le_sub hf_diff hL hlip hmin xk
  have hcoeff : -(1 / L - αk) * αk * ‖gk‖ ^ 2 = 2 * μ₀ * αk * (‖gk‖ ^ 2 / (2 * L)) := by
    dsimp only [αk]; rw [ahbStepSize_def]; have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
  have hmul : 2 * μ₀ * αk * (‖gk‖ ^ 2 / (2 * L)) ≤ 2 * μ₀ * αk * (f xk - f_star) :=
    mul_le_mul_of_nonneg_left hself
      (mul_nonneg (mul_nonneg zero_le_two hμ₀) (ahbStepSize_nonneg hL hμ₀))
  linarith

/-- Recursive upper bound on `γ_{k+1} = ⟪m_{k+1}, x_{k+1} - x_hat⟫_ℝ` derived from gradient
cocoercivity. -/
theorem ahbGamma_succ_le_conv9 {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (hμ₀ : 0 ≤ μ₀)
    (β : ℝ≥0∞) (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star)
    (k : ℕ) :
    ahbGamma f f_star L μ₀ β x₀ x_hat (k + 1) ≤
      ‖ahbMomentumDir f f_star L μ₀ β x₀ (k + 1)‖ ^ 2 -
        ahbStepSize L μ₀ * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star +
          ‖ahbGrad f f_star L μ₀ β x₀ k‖ ^ 2 / (2 * L)) +
        ahbBeta f f_star L μ₀ β x₀ k * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
  set xk := ahbIter f f_star L μ₀ β x₀ k; set gk := ahbGrad f f_star L μ₀ β x₀ k
  set bk := ahbBeta f f_star L μ₀ β x₀ k; set αk := ahbStepSize L μ₀
  have hsplit : ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat =
      ahbMomentumDir f f_star L μ₀ β x₀ (k + 1) + (xk - x_hat) := by
    dsimp only [xk]; rw [ahbMomentumDir_def, ahbPrevIter_succ]; abel
  have hin : ⟪ahbMomentumDir f f_star L μ₀ β x₀ (k + 1), xk - x_hat⟫_ℝ =
      -αk * ⟪gk, xk - x_hat⟫_ℝ + bk * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
    rw [ahbMomentumDir_succ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← ahbGamma_def]
  have hid : ahbGamma f f_star L μ₀ β x₀ x_hat (k + 1) =
      ‖ahbMomentumDir f f_star L μ₀ β x₀ (k + 1)‖ ^ 2 - αk * ⟪gk, xk - x_hat⟫_ℝ +
        bk * ahbGamma f f_star L μ₀ β x₀ x_hat k := by
    rw [ahbGamma_def, hsplit, inner_add_right, real_inner_self_eq_norm_sq, hin]; ring
  have hcoco : f xk - f_star + ‖gk‖ ^ 2 / (2 * L) ≤ ⟪gk, xk - x_hat⟫_ℝ := by
    rw [← hf_star]; exact sub_add_norm_gradient_sq_div_le_inner hf_conv hf_diff hL hlip hmin xk
  have hmul : αk * (f xk - f_star + ‖gk‖ ^ 2 / (2 * L)) ≤ αk * ⟪gk, xk - x_hat⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoco (ahbStepSize_nonneg hL hμ₀)
  rw [hid]; linarith

/-- **Surrogate dominance:** for every global minimizer `x_hat` with `f x_hat = f_star` and every
iteration `k : ℕ`, `γ_k ≤ γ̃_k`. -/
theorem ahbGamma_le_ahbGammaTilde {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (hμ₀ : 0 ≤ μ₀)
    (β : ℝ≥0∞) (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star)
    (k : ℕ) :
    ahbGamma f f_star L μ₀ β x₀ x_hat k ≤ ahbGammaTilde f f_star L μ₀ β x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc9 := ahbGamma_succ_le_conv9 hf_conv hf_diff hL hlip hμ₀ β x₀ hmin hf_star k
    have hmul := mul_le_mul_of_nonneg_left ih (ahbBeta_nonneg f f_star L μ₀ β x₀ k)
    rw [ahbGammaTilde_succ]; linarith

/-- **One-step suboptimality decrease:** for every global minimizer `x_hat` with `f x_hat = f_star`
and every iteration `k : ℕ`,
`‖x_{k+1} - x_hat‖ ^ 2 ≤ ‖x_k - x_hat‖ ^ 2 - (2 * (1 - μ₀ ^ 2) / L) * (f x_k - f_star)`. -/
theorem norm_ahbIter_succ_sub_sq_le {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (hμ₀ : 0 ≤ μ₀)
    (β : ℝ≥0∞) (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star)
    (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ^ 2 ≤
      ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ ^ 2 -
        (2 * (1 - μ₀ ^ 2) / L) * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star) := by
  have hc7 := norm_ahbIter_succ_sub_sq_le_conv7 hf_conv hf_diff hL hlip hμ₀ β x₀ hmin hf_star k
  have hdom := ahbGamma_le_ahbGammaTilde hf_conv hf_diff hL hlip hμ₀ β x₀ hmin hf_star k
  have hmul : 2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGamma f f_star L μ₀ β x₀ x_hat k ≤
      2 * ahbBeta f f_star L μ₀ β x₀ k * ahbGammaTilde f f_star L μ₀ β x₀ k :=
    mul_le_mul_of_nonneg_left hdom (mul_nonneg zero_le_two (ahbBeta_nonneg f f_star L μ₀ β x₀ k))
  have hq := ahbBeta_quad_nonpos f f_star L μ₀ β x₀ k
  have hc0 : 2 * (1 - μ₀) * ahbStepSize L μ₀ = 2 * (1 - μ₀ ^ 2) / L := by rw [ahbStepSize_def]; ring
  rw [hc0] at hc7; linarith

/-- Positivity of `c₀ := 2 * (1 - μ₀ ^ 2) / L` paired with the one-step squared distance decrease
under `0 ≤ μ₀ < 1` and `0 < L`. -/
theorem pos_and_norm_ahbIter_succ_sub_sq_le {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞)
    (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star) :
    0 < 2 * (1 - μ₀ ^ 2) / L ∧
      ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ^ 2 ≤
        ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ ^ 2 -
          (2 * (1 - μ₀ ^ 2) / L) * (f (ahbIter f f_star L μ₀ β x₀ k) - f_star) :=
  ⟨div_pos (by nlinarith) hL,
    norm_ahbIter_succ_sub_sq_le hf_conv hf_diff hL hlip hμ₀ β x₀ hmin hf_star⟩

/-- Fejér monotonicity of the adaptive heavy ball iterates toward every global minimizer `x_hat`:
`‖x_{k+1} - x_hat‖ ≤ ‖x_k - x_hat‖` for `0 ≤ μ₀ < 1`. -/
theorem norm_ahbIter_succ_sub_le {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞)
    (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star) (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_hat‖ ≤ ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ := by
  obtain ⟨hc0, hdesc⟩ :=
    pos_and_norm_ahbIter_succ_sub_sq_le hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀ hmin hf_star
  have hsub_nonneg : 0 ≤ f (ahbIter f f_star L μ₀ β x₀ k) - f_star := by
    rw [← hf_star]; exact sub_nonneg.2 (hmin (mem_univ _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (le_trans (hdesc k) (sub_le_self _ (mul_nonneg hc0.le hsub_nonneg)))

/-- Antitonicity of `k ↦ ‖x_k - x_hat‖` for any global minimizer `x_hat`. -/
theorem antitone_norm_ahbIter_sub {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞)
    (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star) :
    Antitone (fun k : ℕ ↦ ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖) :=
  antitone_nat_of_succ_le
    (norm_ahbIter_succ_sub_le hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀ hmin hf_star)

/-- Objective suboptimality `f(x_k) - f_star` converges to `0` as `k → ∞` on any Hilbert space. -/
theorem tendsto_sub_f_star_ahbIter {f : E → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞)
    (x₀ : E) {x_hat : E} (hmin : IsMinOn f univ x_hat) (hf_star : f x_hat = f_star) :
    Tendsto (fun k : ℕ ↦ f (ahbIter f f_star L μ₀ β x₀ k) - f_star) atTop (𝓝 0) := by
  obtain ⟨hc0, hdesc⟩ :=
    pos_and_norm_ahbIter_succ_sub_sq_le hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀ hmin hf_star
  set c0 := 2 * (1 - μ₀ ^ 2) / L
  set d2 : ℕ → ℝ := fun k ↦ ‖ahbIter f f_star L μ₀ β x₀ k - x_hat‖ ^ 2
  have hanti : Antitone d2 := antitone_nat_of_succ_le fun k ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      (norm_ahbIter_succ_sub_le hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀ hmin hf_star k)
  have htend : Tendsto d2 atTop (𝓝 (⨅ k, d2 k)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hdiff_zero : Tendsto (fun k ↦ (d2 k - d2 (k + 1)) / c0) atTop (𝓝 0) := by
    simpa [sub_self, zero_div] using
      (htend.sub (htend.comp (tendsto_add_atTop_nat 1))).div_const c0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_zero (fun k ↦ ?_)
      (fun k ↦ ?_)
  · rw [← hf_star]; exact sub_nonneg.2 (hmin (mem_univ _))
  · have hk := hdesc k; exact (le_div_iff₀ hc0).2 (by linarith)

end HilbertAnalysis

/-! ### Polyak's Scalar Sequence Calculus Lemma -/

section SequenceCalculus

/-- **Polyak's sequence calculus lemma:** if `Δ : ℕ → ℝ` is nonnegative and satisfies
`Δ (k + 1) ≤ Δ k - C * (Δ k) ^ θ` for all `k : ℕ` with `0 < C` and `1 < θ`, then there exists a
constant `C_tilde > 0` such that `Δ k ≤ C_tilde * (1 + (k : ℝ)) ^ (-(1 / (θ - 1)))` for all
`k : ℕ`. -/
theorem exists_le_mul_one_add_rpow_of_sub_rpow {Δ : ℕ → ℝ} {C θ : ℝ}
    (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hC : 0 < C) (hθ : 1 < θ)
    (hΔ_step : ∀ k : ℕ, Δ (k + 1) ≤ Δ k - C * Δ k ^ θ) :
    ∃ C_tilde > 0, ∀ k : ℕ, Δ k ≤ C_tilde * (1 + (k : ℝ)) ^ (-(1 / (θ - 1))) := by
  have hp : 0 < θ - 1 := sub_pos.2 hθ
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hanti : Antitone Δ := antitone_nat_of_succ_le fun k ↦ by
    linarith [hΔ_step k, mul_nonneg hC.le (Real.rpow_nonneg (hΔ_nonneg k) θ)]
  rcases (hΔ_nonneg 0).eq_or_lt with hΔ0_zero | hΔ0_pos
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    rw [le_antisymm ((hanti (Nat.zero_le k)).trans hΔ0_zero.symm.le) (hΔ_nonneg k), one_mul]
    exact Real.rpow_nonneg (by positivity) _
  · set p := θ - 1
    have hone_step : ∀ j : ℕ, 0 < Δ (j + 1) → Δ j ^ (-p) + p * C ≤ Δ (j + 1) ^ (-p) := by
      intro j hj1
      set a := Δ (j + 1); set b := Δ j
      have hab : a ≤ b := hanti (Nat.le_succ j)
      have hb0 : 0 < b := hj1.trans_le hab
      set cs := p * b ^ (-θ)
      let Φ : ℝ → ℝ := fun t ↦ t ^ (-p) + cs * t
      let Φ' : ℝ → ℝ := fun t ↦ -p * t ^ (-p - 1) + cs * 1
      have hΦ_cont : ContinuousOn Φ (Icc a b) := fun t ht ↦
        ((Real.continuousAt_rpow_const t (-p) (Or.inl (hj1.trans_le ht.1).ne')).add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      have hΦ_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt Φ (Φ' t) (Ici t) t := fun t ht ↦
        ((Real.hasDerivAt_rpow_const (Or.inl (hj1.trans_le ht.1).ne')).add
          ((hasDerivAt_id t).const_mul cs)).hasDerivWithinAt
      have hbound : ∀ t ∈ Ico a b, Φ' t ≤ 0 := fun t ht ↦ by
        have ht_pos : 0 < t := hj1.trans_le ht.1
        have hexp : -p - 1 = -θ := by dsimp only [p]; ring
        have hle_inv : b ^ (-θ) ≤ t ^ (-θ) := by
          rw [Real.rpow_neg hb0.le, Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos θ)
            (Real.rpow_le_rpow ht_pos.le ht.2.le hθ_pos.le)
        dsimp only [Φ', cs]; rw [hexp, mul_one]
        linarith [mul_le_mul_of_nonneg_left hle_inv hp.le]
      have hΦ_le : Φ b ≤ Φ a := image_le_of_deriv_right_le_deriv_boundary hΦ_cont hΦ_deriv
        (B := fun _ : ℝ ↦ Φ a) (B' := fun _ : ℝ ↦ (0 : ℝ)) le_rfl continuousOn_const
        (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (Φ a)) hbound (right_mem_Icc.2 hab)
      have htan : b ^ (-p) + cs * (b - a) ≤ a ^ (-p) := by dsimp only [Φ] at hΦ_le; linarith
      have hcs_pos : 0 ≤ cs := mul_nonneg hp.le (Real.rpow_nonneg hb0.le _)
      have hstep_ba : C * b ^ θ ≤ b - a := by dsimp only [a, b]; linarith [hΔ_step j]
      have hcancel : cs * (C * b ^ θ) = p * C := by
        dsimp only [cs]; rw [Real.rpow_neg hb0.le]
        have hne : b ^ θ ≠ 0 := (Real.rpow_pos_of_pos hb0 θ).ne'; field_simp
      linarith [mul_le_mul_of_nonneg_left hstep_ba hcs_pos]
    have hind : ∀ k : ℕ, 0 < Δ k → Δ 0 ^ (-p) + (k : ℝ) * (p * C) ≤ Δ k ^ (-p) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1
        have h1 := ih (hk1.trans_le (hanti (Nat.le_succ k)))
        have h2 := hone_step k hk1
        push_cast; linarith
    set m := min (Δ 0 ^ (-p)) (p * C)
    have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos hΔ0_pos (-p)) (mul_pos hp hC)
    set C_tilde := m ^ (-(1 / p))
    have hCt_pos : 0 < C_tilde := Real.rpow_pos_of_pos hm_pos _
    refine ⟨C_tilde, hCt_pos, fun k ↦ ?_⟩
    have h1k_pos : 0 < 1 + (k : ℝ) := by positivity
    rcases (hΔ_nonneg k).eq_or_lt with hΔk0 | hΔk_pos
    · rw [← hΔk0]; exact mul_nonneg hCt_pos.le (Real.rpow_nonneg h1k_pos.le _)
    · have hsum := hind k hΔk_pos
      have hm_le : m * (1 + (k : ℝ)) ≤ Δ k ^ (-p) := by
        have hm1 : m ≤ Δ 0 ^ (-p) := min_le_left _ _
        have hm2 : (k : ℝ) * m ≤ (k : ℝ) * (p * C) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)
        linarith
      have hrpow_le : (Δ k ^ (-p)) ^ (-(1 / p)) ≤ (m * (1 + (k : ℝ))) ^ (-(1 / p)) := by
        rw [Real.rpow_neg (Real.rpow_nonneg hΔk_pos.le _),
          Real.rpow_neg (mul_pos hm_pos h1k_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hm_pos h1k_pos) _)
          (Real.rpow_le_rpow (mul_pos hm_pos h1k_pos).le hm_le (one_div_nonneg.2 hp.le))
      have hlhs : (Δ k ^ (-p)) ^ (-(1 / p)) = Δ k := by
        rw [← Real.rpow_mul hΔk_pos.le, show -p * -(1 / p) = 1 by field_simp [hp.ne'],
          Real.rpow_one]
      rw [hlhs, Real.mul_rpow hm_pos.le h1k_pos.le] at hrpow_le
      exact hrpow_le

end SequenceCalculus

/-! ### Global Convergence and Convergence Rates Under Growth Error Bounds -/

section EuclideanConvergence

variable {d : ℕ}

/-- Global convergence of the adaptive heavy ball method on `EuclideanSpace ℝ (Fin d)`: when `f` is
continuously differentiable and convex on `Set.univ` with `L`-Lipschitz gradient (`0 < L`),
nonempty solution set `S = {x | IsMinOn f Set.univ x}`, and minimum value `f_star`, there exists a
minimizer `x_dag ∈ S` such that `‖x_k - x_dag‖ → 0` (equivalently `x_k → x_dag`) and `‖x_k - x_dag‖`
is monotonically nonincreasing. -/
theorem exists_isMinOn_tendsto_ahbIter {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f) (hL : 0 < L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hS : {x : EuclideanSpace ℝ (Fin d) | IsMinOn f univ x}.Nonempty)
    (hf_star : ∀ x : EuclideanSpace ℝ (Fin d), IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ x_dag : EuclideanSpace ℝ (Fin d),
      IsMinOn f univ x_dag ∧
        Tendsto (fun k : ℕ ↦ ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖) atTop (𝓝 0) ∧
        Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag) ∧
        ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ≤
          ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ := by
  have hd : Differentiable ℝ f := hf_diff.differentiable one_ne_zero
  obtain ⟨x_hat, hx_hat⟩ := hS
  have hf_hat : f x_hat = f_star := hf_star x_hat hx_hat
  set x_seq := ahbIter f f_star L μ₀ β x₀
  have hanti_hat := antitone_norm_ahbIter_sub hf_conv hd hL hlip hμ₀ hμ1 β x₀ hx_hat hf_hat
  have hmem_ball : ∀ k : ℕ, x_seq k ∈ closedBall x_hat ‖x₀ - x_hat‖ := fun k ↦ by
    rw [mem_closedBall_iff_norm]; simpa [x_seq] using hanti_hat (Nat.zero_le k)
  obtain ⟨x_dag, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall x_hat ‖x₀ - x_hat‖).tendsto_subseq hmem_ball
  have hf_sub : Tendsto (fun n : ℕ ↦ f (x_seq (φ n)) - f_star) atTop (𝓝 0) :=
    (tendsto_sub_f_star_ahbIter hf_conv hd hL hlip hμ₀ hμ1 β x₀ hx_hat hf_hat).comp
      hφ_mono.tendsto_atTop
  have hf_cont : Tendsto (fun n : ℕ ↦ f (x_seq (φ n)) - f_star) atTop (𝓝 (f x_dag - f_star)) :=
    ((hf_diff.continuous.tendsto x_dag).comp hφ_tendsto).sub_const f_star
  have hfdag_eq : f x_dag = f_star := sub_eq_zero.1 (tendsto_nhds_unique hf_cont hf_sub)
  have hdag_min : IsMinOn f univ x_dag := fun z hz ↦ by rw [hfdag_eq, ← hf_hat]; exact hx_hat hz
  have hanti_dag := antitone_norm_ahbIter_sub hf_conv hd hL hlip hμ₀ hμ1 β x₀ hdag_min hfdag_eq
  have hlim_dag : Tendsto (fun k : ℕ ↦ ‖x_seq k - x_dag‖) atTop
      (𝓝 (⨅ k : ℕ, ‖x_seq k - x_dag‖)) :=
    tendsto_atTop_ciInf hanti_dag ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have hinf_eq : (⨅ k : ℕ, ‖x_seq k - x_dag‖) = 0 := tendsto_nhds_unique
    (hlim_dag.comp hφ_mono.tendsto_atTop) (tendsto_iff_norm_sub_tendsto_zero.1 hφ_tendsto)
  rw [hinf_eq] at hlim_dag
  exact ⟨x_dag, hdag_min, hlim_dag, tendsto_iff_norm_sub_tendsto_zero.2 hlim_dag,
    norm_ahbIter_succ_sub_le hf_conv hd hL hlip hμ₀ hμ1 β x₀ hdag_min hfdag_eq⟩

/-- Distance-to-limit versus distance-to-solution-set bound: because `‖x_n - y‖` is nonincreasing
for every `y ∈ S` and `x_n → x_dag`, `‖x_k - x_dag‖ ≤ 2 * Metric.infDist x_k S` for all `k : ℕ`. -/
theorem norm_ahbIter_sub_le_two_mul_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_star L μ₀ : ℝ} {β : ℝ≥0∞}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hS : {x : E | IsMinOn f univ x}.Nonempty)
    (hf_star : ∀ x : E, IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) {x₀ x_dag : E}
    (htend : Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag)) (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ≤
      2 * Metric.infDist (ahbIter f f_star L μ₀ β x₀ k) {x : E | IsMinOn f univ x} := by
  set x_seq := ahbIter f f_star L μ₀ β x₀
  have hhalf : ‖x_seq k - x_dag‖ / 2 ≤ Metric.infDist (x_seq k) {x : E | IsMinOn f univ x} := by
    rw [Metric.le_infDist hS]
    intro y hy
    have hanti_y :=
      antitone_norm_ahbIter_sub hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀ hy (hf_star y hy)
    have hdag_le : ‖x_dag - y‖ ≤ ‖x_seq k - y‖ := le_of_tendsto (htend.sub_const y).norm
      (eventually_atTop.2 ⟨k, fun n hnk ↦ hanti_y hnk⟩)
    have htri : ‖x_seq k - x_dag‖ ≤ ‖x_seq k - y‖ + ‖x_dag - y‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev y x_dag] using
        norm_add_le (x_seq k - y) (y - x_dag)
    rw [dist_eq_norm]; linarith
  linarith

/-- One-step power-law decrease `‖x_{k+1} - x_dag‖ ^ 2 ≤ ‖x_k - x_dag‖ ^ 2 - 2 ^ (-α) * c₀ * κ *
‖x_k - x_dag‖ ^ α` under the local Hölder growth error bound on `Metric.ball x_dag R`. -/
theorem norm_ahbIter_succ_sub_sq_le_of_growth_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_star L μ₀ κ α R : ℝ} {β : ℝ≥0∞}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hf_star : ∀ x : E, IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) {x₀ x_dag : E}
    (hdag_min : IsMinOn f univ x_dag)
    (htend : Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag))
    (hκ : 0 < κ) (hα : 2 ≤ α)
    (hR : ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ < R)
    (hgeb : ∀ x ∈ Metric.ball x_dag R,
      κ * Metric.infDist x {z : E | IsMinOn f univ z} ^ α ≤ f x - f_star) (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ^ 2 ≤
      ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 -
        2 ^ (-α) * (2 * (1 - μ₀ ^ 2) / L) * κ * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ α := by
  set S := {z : E | IsMinOn f univ z}
  obtain ⟨hc0, hdesc⟩ := pos_and_norm_ahbIter_succ_sub_sq_le hf_conv hf_diff hL hlip hμ₀ hμ1 β x₀
    hdag_min (hf_star x_dag hdag_min)
  set xk := ahbIter f f_star L μ₀ β x₀ k
  have hgeb_k := hgeb xk (mem_ball_iff_norm.2 (hR k))
  have hdist := norm_ahbIter_sub_le_two_mul_infDist hf_conv hf_diff hL hlip ⟨x_dag, hdag_min⟩
    hf_star hμ₀ hμ1 htend k
  have hrpow : (‖xk - x_dag‖ / 2) ^ α ≤ Metric.infDist xk S ^ α :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) zero_le_two) (by linarith) (by linarith)
  have hpow_eq : (‖xk - x_dag‖ / 2) ^ α = 2 ^ (-α) * ‖xk - x_dag‖ ^ α := by
    rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.rpow_neg zero_le_two]; ring
  have hmul1 : κ * (2 ^ (-α) * ‖xk - x_dag‖ ^ α) ≤ f xk - f_star := by
    rw [← hpow_eq]; exact (mul_le_mul_of_nonneg_left hrpow hκ.le).trans hgeb_k
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 hc0.le
  have hk := hdesc k; linarith

/-- **Sharper linear convergence rate (`α = 2`):** under the local quadratic growth bound on
`Metric.ball x_dag R`, `‖x_{k+1} - x_dag‖ ^ 2 ≤ (1 - (1 - μ₀ ^ 2) * κ / (2 * L)) *
‖x_k - x_dag‖ ^ 2` for all `k : ℕ`. -/
theorem norm_ahbIter_succ_sub_sq_le_linear_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_star L μ₀ κ R : ℝ} {β : ℝ≥0∞}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hf_star : ∀ x : E, IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) {x₀ x_dag : E}
    (hdag_min : IsMinOn f univ x_dag)
    (htend : Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag))
    (hκ : 0 < κ) (hR : ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ < R)
    (hgeb : ∀ x ∈ Metric.ball x_dag R,
      κ * Metric.infDist x {z : E | IsMinOn f univ z} ^ (2 : ℝ) ≤ f x - f_star) (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ^ 2 ≤
      (1 - (1 - μ₀ ^ 2) * κ / (2 * L)) * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 := by
  have hstep := norm_ahbIter_succ_sub_sq_le_of_growth_bound hf_conv hf_diff hL hlip hf_star
    hμ₀ hμ1 hdag_min htend hκ le_rfl hR hgeb k
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg zero_le_two]; norm_num
  rw [h2, Real.rpow_two] at hstep
  have halg : ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 -
      1 / 4 * (2 * (1 - μ₀ ^ 2) / L) * κ * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 =
      (1 - (1 - μ₀ ^ 2) * κ / (2 * L)) * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
  rwa [halg] at hstep

/-- **Linear convergence rate (`α = 2`):** under the local quadratic growth bound on
`Metric.ball x_dag R`, `‖x_{k+1} - x_dag‖ ^ 2 ≤ (1 - (1 - μ₀ ^ 2) * κ / (4 * L)) *
‖x_k - x_dag‖ ^ 2` for all `k : ℕ`. -/
theorem norm_ahbIter_succ_sub_sq_le_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_star L μ₀ κ R : ℝ} {β : ℝ≥0∞}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hf_star : ∀ x : E, IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) {x₀ x_dag : E}
    (hdag_min : IsMinOn f univ x_dag)
    (htend : Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag))
    (hκ : 0 < κ) (hR : ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ < R)
    (hgeb : ∀ x ∈ Metric.ball x_dag R,
      κ * Metric.infDist x {z : E | IsMinOn f univ z} ^ (2 : ℝ) ≤ f x - f_star) (k : ℕ) :
    ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ^ 2 ≤
      (1 - (1 - μ₀ ^ 2) * κ / (4 * L)) * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2 := by
  have hsharp := norm_ahbIter_succ_sub_sq_le_linear_sharp hf_conv hf_diff hL hlip hf_star
    hμ₀ hμ1 hdag_min htend hκ hR hgeb k
  have hfrac : (1 - μ₀ ^ 2) * κ / (4 * L) ≤ (1 - μ₀ ^ 2) * κ / (2 * L) :=
    div_le_div_of_nonneg_left (mul_pos (by nlinarith) hκ).le (by positivity) (by linarith)
  exact hsharp.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- **Sublinear convergence rate (`α > 2`):** under the local Hölder growth error bound with
exponent `α > 2` on `Metric.ball x_dag R`, there exists `C > 0` such that
`‖x_k - x_dag‖ ≤ C * ((k : ℝ) + 1) ^ (-(1 / (α - 2)))` for all `k : ℕ`. -/
theorem exists_norm_ahbIter_sub_le_rpow_of_holder_growth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_star L μ₀ κ α R : ℝ} {β : ℝ≥0∞}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hf_star : ∀ x : E, IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) {x₀ x_dag : E}
    (hdag_min : IsMinOn f univ x_dag)
    (htend : Tendsto (ahbIter f f_star L μ₀ β x₀) atTop (𝓝 x_dag))
    (hκ : 0 < κ) (hα : 2 < α)
    (hR : ∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ < R)
    (hgeb : ∀ x ∈ Metric.ball x_dag R,
      κ * Metric.infDist x {z : E | IsMinOn f univ z} ^ α ≤ f x - f_star) :
    ∃ C > 0, ∀ k : ℕ,
      ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ≤ C * ((k : ℝ) + 1) ^ (-(1 / (α - 2))) := by
  let Δ : ℕ → ℝ := fun k ↦ ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2
  set C_step := 2 ^ (-α) * (2 * (1 - μ₀ ^ 2) / L) * κ
  have hC_pos : 0 < C_step :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two (-α)) (div_pos (by nlinarith) hL)) hκ
  have hθ : 1 < α / 2 := by linarith
  have hstep : ∀ k : ℕ, Δ (k + 1) ≤ Δ k - C_step * Δ k ^ (α / 2) := fun k ↦ by
    have hg := norm_ahbIter_succ_sub_sq_le_of_growth_bound hf_conv hf_diff hL hlip hf_star
      hμ₀ hμ1 hdag_min htend hκ hα.le hR hgeb k
    have hpow : Δ k ^ (α / 2) = ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ α := by
      dsimp only [Δ]; rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    rwa [← hpow] at hg
  obtain ⟨Ct, hCt_pos, hCt_bound⟩ :=
    exists_le_mul_one_add_rpow_of_sub_rpow (Δ := Δ) (fun k ↦ sq_nonneg _) hC_pos hθ hstep
  refine ⟨Ct ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hCt_pos _, fun k ↦ ?_⟩
  have hk_pos : 0 < 1 + (k : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (sq_nonneg ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖) (hCt_bound k)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (Δ k) ^ (1 / 2 : ℝ) = ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ := by
    dsimp only [Δ]; rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hrhs : (Ct * (1 + (k : ℝ)) ^ (-(1 / (α / 2 - 1)))) ^ (1 / 2 : ℝ) =
      Ct ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / (α - 2))) := by
    rw [Real.mul_rpow hCt_pos.le (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le,
      add_comm (1 : ℝ) (k : ℝ)]
    have hα2 : α - 2 ≠ 0 := (sub_pos.2 hα).ne'
    have hαhalf : α / 2 - 1 ≠ 0 := (sub_pos.2 hθ).ne'
    congr 2; field_simp
  rwa [hlhs, hrhs] at hrpow

/-- **Combined convergence and rate theorem for the adaptive heavy ball method** on
`EuclideanSpace ℝ (Fin d)`: global convergence of `ahbIter` to some global minimizer `x_dag ∈ S`
together with linear convergence for `α = 2` and `O((k + 1)^{-1 / (α - 2)})` convergence for
`α > 2` whenever `f` satisfies a Hölder growth error bound of exponent `α ≥ 2` on a ball
`Metric.ball x_dag R` containing all iterates. -/
theorem exists_isMinOn_tendsto_and_rates_ahbIter {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f_star L μ₀ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f) (hL : 0 < L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hS : {x : EuclideanSpace ℝ (Fin d) | IsMinOn f univ x}.Nonempty)
    (hf_star : ∀ x : EuclideanSpace ℝ (Fin d), IsMinOn f univ x → f x = f_star)
    (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ x_dag ∈ {x : EuclideanSpace ℝ (Fin d) | IsMinOn f univ x},
      Tendsto (fun k : ℕ ↦ ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖) atTop (𝓝 0) ∧
      (∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ≤
        ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖) ∧
      ∀ (κ α R : ℝ), 0 < κ → 2 ≤ α →
        (∀ k : ℕ, ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ < R) →
        (∀ x ∈ Metric.ball x_dag R,
          κ * Metric.infDist x {z : EuclideanSpace ℝ (Fin d) | IsMinOn f univ z} ^ α ≤
            f x - f_star) →
        (α = 2 → ∀ k : ℕ,
          ‖ahbIter f f_star L μ₀ β x₀ (k + 1) - x_dag‖ ^ 2 ≤
            (1 - (1 - μ₀ ^ 2) * κ / (4 * L)) * ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ^ 2) ∧
        (2 < α → ∃ C > 0, ∀ k : ℕ,
          ‖ahbIter f f_star L μ₀ β x₀ k - x_dag‖ ≤ C * ((k : ℝ) + 1) ^ (-(1 / (α - 2)))) := by
  obtain ⟨x_dag, hdag_min, htend_norm, htend, hmono⟩ :=
    exists_isMinOn_tendsto_ahbIter hf_conv hf_diff hL hlip hS hf_star hμ₀ hμ1 β x₀
  have hd : Differentiable ℝ f := hf_diff.differentiable one_ne_zero
  refine ⟨x_dag, hdag_min, htend_norm, hmono, fun κ α R hκ _ hR hgeb ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    exact norm_ahbIter_succ_sub_sq_le_linear hf_conv hd hL hlip hf_star hμ₀ hμ1 hdag_min htend
      hκ hR hgeb
  · intro hα_gt
    exact exists_norm_ahbIter_sub_le_rpow_of_holder_growth hf_conv hd hL hlip hf_star hμ₀ hμ1
      hdag_min htend hκ hα_gt hR hgeb

end EuclideanConvergence

/-! ### Linear Least-Squares Tomography Model and Non-Degenerate Growth Witnesses -/

section LeastSquaresModel

variable {N M : ℕ}

/-- Linear least-squares objective `(1 / 2) * ‖A x - y‖ ^ 2` modeling discretized linear inverse
problems such as fan-beam computed tomography. -/
def leastSquaresObj (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 / 2 * ‖A x - y‖ ^ 2

/-- Defining formula for `leastSquaresObj`. -/
theorem leastSquaresObj_def (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    leastSquaresObj A y x = 1 / 2 * ‖A x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem leastSquaresObj_of_map_eq {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {y : EuclideanSpace ℝ (Fin M)} {x : EuclideanSpace ℝ (Fin N)} (hx : A x = y) :
    leastSquaresObj A y x = 0 := by simp [leastSquaresObj_def, hx]

/-- Nonnegativity of `leastSquaresObj A y x`. -/
theorem leastSquaresObj_nonneg (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ leastSquaresObj A y x := by
  rw [leastSquaresObj_def]; exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Exact gradient `A.adjoint (A x - y)` of `leastSquaresObj A y` at `x`. -/
theorem hasGradientAt_leastSquaresObj
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (leastSquaresObj A y) (A.adjoint (A x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin M) ↦ 1 / 2 * ‖z‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • innerSL ℝ (A x - y))) (A x - y) :=
    ((hasStrictFDerivAt_norm_sq (A x - y)).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ A z - y) A x :=
    A.hasFDerivAt.sub_const y
  refine (hnorm.comp x haff).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    smul_eq_mul]
  rw [← ContinuousLinearMap.adjoint_inner_left]; ring

@[simp, grind =]
theorem gradient_leastSquaresObj
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (leastSquaresObj A y) x = A.adjoint (A x - y) :=
  (hasGradientAt_leastSquaresObj A y x).gradient

/-- Lipschitz bound `‖gradient (leastSquaresObj A y) x₁ - gradient (leastSquaresObj A y) x₂‖ ≤
‖A‖ ^ 2 * ‖x₁ - x₂‖`. -/
theorem norm_gradient_leastSquaresObj_sub_le
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (x₁ x₂ : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (leastSquaresObj A y) x₁ - gradient (leastSquaresObj A y) x₂‖ ≤
      ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by
  rw [gradient_leastSquaresObj, gradient_leastSquaresObj, ← map_sub,
    show (A x₁ - y) - (A x₂ - y) = A (x₁ - x₂) by rw [sub_sub_sub_cancel_right, ← map_sub]]
  calc ‖A.adjoint (A (x₁ - x₂))‖
    _ ≤ ‖A.adjoint‖ * ‖A (x₁ - x₂)‖ := A.adjoint.le_opNorm _
    _ ≤ ‖A.adjoint‖ * (‖A‖ * ‖x₁ - x₂‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by
      rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]; ring

/-- Global convexity of `leastSquaresObj A y` on `Set.univ`. -/
theorem convexOn_leastSquaresObj
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    ConvexOn ℝ univ (leastSquaresObj A y) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_leastSquaresObj A y x)]
  intro x₁ _ x₂ _
  rw [← map_sub,
    show (A x₂ - y) - (A x₁ - y) = A (x₂ - x₁) by rw [sub_sub_sub_cancel_right, ← map_sub],
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Continuous differentiability (`ContDiff ℝ 1`) of `leastSquaresObj A y`. -/
theorem contDiff_leastSquaresObj
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    ContDiff ℝ 1 (leastSquaresObj A y) := by
  rw [contDiff_one_iff_differentiable_of_lipschitz_gradient (sq_nonneg ‖A‖)
    (norm_gradient_leastSquaresObj_sub_le A y)]
  exact fun x ↦ (hasGradientAt_leastSquaresObj A y x).differentiableAt

/-- For a consistent right-hand side `y = A x_true`, the global minimizers of `leastSquaresObj A y`
are precisely the solutions of the linear system `A x = y`, attaining minimum value `0`. -/
theorem isMinOn_leastSquaresObj_iff
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {y : EuclideanSpace ℝ (Fin M)} {x_true : EuclideanSpace ℝ (Fin N)} (hy : y = A x_true)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (leastSquaresObj A y) univ x ↔ A x = y := by
  constructor
  · intro hmin
    have hle : leastSquaresObj A y x ≤ leastSquaresObj A y x_true := hmin (mem_univ x_true)
    rw [leastSquaresObj_of_map_eq hy.symm] at hle
    have hzero : leastSquaresObj A y x = 0 := le_antisymm hle (leastSquaresObj_nonneg A y x)
    rw [leastSquaresObj_def] at hzero
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)))
  · intro hx z _; rw [leastSquaresObj_of_map_eq hx]; exact leastSquaresObj_nonneg A y z

/-- Whenever `A` has a nontrivial kernel (`LinearMap.ker A.toLinearMap ≠ ⊥`, e.g. underdetermined
discretizations with `M < N`), `leastSquaresObj A y` is not `m`-strongly convex for any `0 < m`. -/
theorem not_strongConvexOn_leastSquaresObj_of_ker_ne_bot
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    (hker : LinearMap.ker A.toLinearMap ≠ ⊥) (y : EuclideanSpace ℝ (Fin M)) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m (leastSquaresObj A y) := by
  intro hsc
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_leastSquaresObj A y z)) v 0
  have hAv : A v = 0 := LinearMap.mem_ker.1 hv_mem
  have hdiff : A.adjoint (A v - y) - A.adjoint (A 0 - y) = 0 := by simp [hAv]
  rw [hdiff, inner_zero_left, sub_zero] at hmono
  linarith [mul_pos hm (sq_pos_of_pos (norm_pos_iff.2 hv_ne))]

/-- **Global quadratic growth bound for consistent linear least squares:** for every nonzero
operator `A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)` (`A ≠ 0`) and consistent
data `y = A x_true`, there exists `κ > 0` such that
`κ * Metric.infDist x {z | IsMinOn (leastSquaresObj A y) Set.univ z} ^ 2 ≤ leastSquaresObj A y x`
for all `x : EuclideanSpace ℝ (Fin N)`. -/
theorem exists_quad_growth_leastSquaresObj
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)} (hA : A ≠ 0)
    {y : EuclideanSpace ℝ (Fin M)} {x_true : EuclideanSpace ℝ (Fin N)} (hy : y = A x_true) :
    ∃ κ > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      κ * Metric.infDist x
          {z : EuclideanSpace ℝ (Fin N) | IsMinOn (leastSquaresObj A y) univ z} ^ 2 ≤
        leastSquaresObj A y x := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.ker A.toLinearMap
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin N), A w ≠ 0 := by
    by_contra! hall; exact hA (ContinuousLinearMap.ext hall)
  set u0 := w - K.starProjection w
  have hu0_orth : u0 ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  have hAw : A u0 = A w := by
    have hker : A (K.starProjection w) = 0 := LinearMap.mem_ker.1 (K.starProjection_apply_mem w)
    simp [u0, map_sub, hker]
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ hw (by simpa [h0] using hAw.symm)
  set Sph : Set (EuclideanSpace ℝ (Fin N)) := (Kᗮ : Set (EuclideanSpace ℝ (Fin N))) ∩ sphere 0 1
  have hSph_nonempty : Sph.Nonempty := ⟨‖u0‖⁻¹ • u0, Kᗮ.smul_mem ‖u0‖⁻¹ hu0_orth, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0_ne)]⟩
  have hSph_compact : IsCompact Sph :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).inter_left Kᗮ.isClosed_of_finiteDimensional
  obtain ⟨v_min, hv_mem, hv_min⟩ := hSph_compact.exists_isMinOn hSph_nonempty
    (continuous_norm.comp A.continuous).continuousOn
  set σ := ‖A v_min‖
  have hσ_pos : 0 < σ := by
    rw [norm_pos_iff]; intro hAv0
    have hv0 : v_min = 0 := Submodule.mem_bot ℝ |>.1
      (by rw [← K.orthogonal_disjoint.eq_bot]; exact ⟨LinearMap.mem_ker.2 hAv0, hv_mem.1⟩)
    have hnorm1 : ‖v_min‖ = 1 := mem_sphere_zero_iff_norm.1 hv_mem.2
    simp [hv0] at hnorm1
  have hcoerc : ∀ v ∈ Kᗮ, σ * ‖v‖ ≤ ‖A v‖ := fun v hv ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hunit : ‖v‖⁻¹ • v ∈ Sph := ⟨Kᗮ.smul_mem ‖v‖⁻¹ hv, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
      have hle : σ ≤ ‖v‖⁻¹ * ‖A v‖ := by
        simpa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v))]
          using hv_min hunit
      rw [mul_comm]; exact (le_inv_mul_iff₀ (norm_pos_iff.2 hv0)).1 hle
  refine ⟨σ ^ 2 / 2, by positivity, fun x ↦ ?_⟩
  set k_part := K.starProjection (x - x_true)
  set v := (x - x_true) - k_part
  have hk_ker : A k_part = 0 := LinearMap.mem_ker.1 (K.starProjection_apply_mem (x - x_true))
  set z := x_true + k_part
  have hz_sol : A z = y := by simp [z, map_add, hk_ker, hy]
  have hxz : x - z = v := by dsimp only [z, v]; abel
  have hdist_le : Metric.infDist x
      {w : EuclideanSpace ℝ (Fin N) | IsMinOn (leastSquaresObj A y) univ w} ≤ ‖v‖ := by
    rw [← hxz, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ((isMinOn_leastSquaresObj_iff hy z).2 hz_sol)
  have hAx_sub : A x - y = A v := by rw [← hz_sol, ← map_sub, hxz]
  have hsq1 := pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
  have hsq2 := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (norm_nonneg v))
    (hcoerc v (K.sub_starProjection_mem_orthogonal (x - x_true))) 2
  rw [leastSquaresObj_def, hAx_sub]; nlinarith [sq_pos_of_pos hσ_pos]

/-- **Linear convergence of the adaptive heavy ball method on consistent linear least squares:**
for any nonzero `A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)`, consistent data
`y = A x_true`, `0 ≤ μ₀ < 1`, `β : ℝ≥0∞`, and initial guess `x₀`, `ahbIter` with `L = ‖A‖ ^ 2` and
`f_star = 0` converges linearly to a solution `x_dag` of `A x_dag = y`. -/
theorem exists_linear_convergence_ahbIter_leastSquaresObj
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)} (hA : A ≠ 0)
    {y : EuclideanSpace ℝ (Fin M)} {x_true : EuclideanSpace ℝ (Fin N)} (hy : y = A x_true)
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ x_dag : EuclideanSpace ℝ (Fin N),
      A x_dag = y ∧
      Tendsto (ahbIter (leastSquaresObj A y) 0 (‖A‖ ^ 2) μ₀ β x₀) atTop (𝓝 x_dag) ∧
      ∃ κ > 0, ∀ k : ℕ,
        ‖ahbIter (leastSquaresObj A y) 0 (‖A‖ ^ 2) μ₀ β x₀ (k + 1) - x_dag‖ ^ 2 ≤
          (1 - (1 - μ₀ ^ 2) * κ / (4 * ‖A‖ ^ 2)) *
            ‖ahbIter (leastSquaresObj A y) 0 (‖A‖ ^ 2) μ₀ β x₀ k - x_dag‖ ^ 2 := by
  have hL : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hA)
  have hconv := convexOn_leastSquaresObj A y
  have hcd := contDiff_leastSquaresObj A y
  have hlip := norm_gradient_leastSquaresObj_sub_le A y
  have hS : {z : EuclideanSpace ℝ (Fin N) | IsMinOn (leastSquaresObj A y) univ z}.Nonempty :=
    ⟨x_true, (isMinOn_leastSquaresObj_iff hy x_true).2 hy.symm⟩
  have hf_star : ∀ z : EuclideanSpace ℝ (Fin N),
      IsMinOn (leastSquaresObj A y) univ z → leastSquaresObj A y z = 0 := fun z hz ↦
    leastSquaresObj_of_map_eq ((isMinOn_leastSquaresObj_iff hy z).1 hz)
  obtain ⟨x_dag, hdag_min, _, htend, hmono⟩ :=
    exists_isMinOn_tendsto_ahbIter hconv hcd hL hlip hS hf_star hμ₀ hμ1 β x₀
  obtain ⟨κ, hκ, hqg⟩ := exists_quad_growth_leastSquaresObj hA hy
  set R := ‖x₀ - x_dag‖ + 1
  have hanti : Antitone (fun k : ℕ ↦
      ‖ahbIter (leastSquaresObj A y) 0 (‖A‖ ^ 2) μ₀ β x₀ k - x_dag‖) :=
    antitone_nat_of_succ_le hmono
  have hR : ∀ k : ℕ, ‖ahbIter (leastSquaresObj A y) 0 (‖A‖ ^ 2) μ₀ β x₀ k - x_dag‖ < R := fun k ↦ by
    have h0 := hanti (Nat.zero_le k); simp only [ahbIter_zero] at h0; linarith
  have hgeb : ∀ x ∈ Metric.ball x_dag R,
      κ * Metric.infDist x {z : EuclideanSpace ℝ (Fin N) | IsMinOn (leastSquaresObj A y) univ z}
        ^ (2 : ℝ) ≤ leastSquaresObj A y x - 0 := fun x _ ↦ by
    rw [Real.rpow_two, sub_zero]; exact hqg x
  exact ⟨x_dag, (isMinOn_leastSquaresObj_iff hy x_dag).1 hdag_min, htend, κ, hκ,
    norm_ahbIter_succ_sub_sq_le_linear hconv (hcd.differentiable one_ne_zero) hL hlip hf_star
      hμ₀ hμ1 hdag_min htend hκ hR hgeb⟩

end LeastSquaresModel

section CappedQuarticWitness

variable {d : ℕ}

/-- Smooth globally convex capped-quartic potential on `EuclideanSpace ℝ (Fin d)`: equal to
`(1 / 4) * ‖x‖ ^ 4` inside the unit ball `‖x‖ ≤ 1` and quadratically extrapolated as
`(1 / 2) * ‖x‖ ^ 2 - 1 / 4` outside, providing a canonical smooth `L`-Lipschitz-gradient witness
for the `α = 4 > 2` sublinear convergence regime. -/
def cappedQuarticObj (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x‖ ≤ 1 then 1 / 4 * ‖x‖ ^ 4 else 1 / 2 * ‖x‖ ^ 2 - 1 / 4

/-- Defining formula for `cappedQuarticObj`. -/
theorem cappedQuarticObj_def (x : EuclideanSpace ℝ (Fin d)) :
    cappedQuarticObj x = if ‖x‖ ≤ 1 then 1 / 4 * ‖x‖ ^ 4 else 1 / 2 * ‖x‖ ^ 2 - 1 / 4 := by rfl

private def cappedQuarticGrad (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  min (‖x‖ ^ 2) 1 • x

@[simp, grind =]
theorem cappedQuarticObj_zero : cappedQuarticObj (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [cappedQuarticObj_def]

private lemma cappedQuarticObj_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < cappedQuarticObj x := by
  rw [cappedQuarticObj_def]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  split_ifs with hle
  · positivity
  · push Not at hle; nlinarith

private lemma hasFDerivAt_half_norm_sq_sub (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 / 2 * ‖z‖ ^ 2 - 1 / 4) (innerSL ℝ x) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine (h1.sub_const (1 / 4 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring

private lemma hasFDerivAt_cappedQuarticObj (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt cappedQuarticObj (innerSL ℝ (cappedQuarticGrad x)) x := by
  rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
  · have hq4 := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).pow 2).const_mul (1 / 4 : ℝ)
    have hev : cappedQuarticObj =ᶠ[𝓝 x] fun z ↦ 1 / 4 * (‖z‖ ^ 2) ^ 2 := by
      filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hlt] with z hz
      rw [cappedQuarticObj_def, ite_eq_left_iff.2 fun h ↦ absurd hz.le h]; ring
    refine (hq4.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v
    have hmin : min (‖x‖ ^ 2) 1 = ‖x‖ ^ 2 := min_eq_left (by nlinarith [norm_nonneg x])
    simp only [cappedQuarticGrad, hmin, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul]
    ring
  · set q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 / 2 * ‖z‖ ^ 2 - 1 / 4
    have hdiff_bound : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖cappedQuarticObj z - q z‖ ≤ ‖z - x‖ ^ 2 := fun z ↦ by
      dsimp only [q]; rw [cappedQuarticObj_def]
      split_ifs with hz
      · have hid : 1 / 4 * ‖z‖ ^ 4 - (1 / 2 * ‖z‖ ^ 2 - 1 / 4) =
            1 / 4 * (‖z‖ + 1) ^ 2 * (‖z‖ - ‖x‖) ^ 2 := by rw [heq]; ring
        rw [hid, Real.norm_of_nonneg (by positivity)]
        have h1 : (‖z‖ + 1) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
        have h2 : (‖z‖ - ‖x‖) ^ 2 ≤ ‖z - x‖ ^ 2 := by
          rw [← sq_abs, ← sq_abs ‖z - x‖]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_norm_sub_norm_le z x).trans (le_abs_self _)) 2
        nlinarith [sq_nonneg (‖z‖ - ‖x‖)]
      · simp
    have hrem : HasFDerivAt (fun z ↦ cappedQuarticObj z - q z)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      have hx0 : cappedQuarticObj x - q x = 0 := by
        dsimp only [q]
        rw [cappedQuarticObj_def, ite_eq_left_iff.2 fun h ↦ absurd heq.le h, heq]; ring
      intro c hc
      filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
      rw [mem_ball_zero_iff] at hh
      have hb := hdiff_bound (x + h)
      rw [add_sub_cancel_left] at hb
      simpa [hx0] using hb.trans (by nlinarith [norm_nonneg h] : ‖h‖ ^ 2 ≤ c * ‖h‖)
    have hgrad_eq : cappedQuarticGrad x = x := by simp [cappedQuarticGrad, heq]
    rw [hgrad_eq, ← add_zero (innerSL ℝ x)]
    exact ((hasFDerivAt_half_norm_sq_sub x).add hrem).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply, q]; ring)
  · have hev : cappedQuarticObj =ᶠ[𝓝 x] fun z ↦ 1 / 2 * ‖z‖ ^ 2 - 1 / 4 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with z hz
      rw [cappedQuarticObj_def]; exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hz)
    have hmin : min (‖x‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith)
    simpa [cappedQuarticGrad, hmin] using (hasFDerivAt_half_norm_sq_sub x).congr_of_eventuallyEq hev

private lemma hasGradientAt_cappedQuarticObj (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt cappedQuarticObj (cappedQuarticGrad x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_cappedQuarticObj x)

private lemma lipschitz_cappedQuarticGrad_le_one {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖cappedQuarticGrad u - cappedQuarticGrad v‖ ≤ 3 * ‖u - v‖ := by
  have hmu : min (‖u‖ ^ 2) 1 = ‖u‖ ^ 2 := min_eq_left (by nlinarith [norm_nonneg u])
  have hmv : min (‖v‖ ^ 2) 1 = ‖v‖ ^ 2 := min_eq_left (by nlinarith [norm_nonneg v])
  have hsplit : cappedQuarticGrad u - cappedQuarticGrad v =
      ‖u‖ ^ 2 • (u - v) + (‖u‖ ^ 2 - ‖v‖ ^ 2) • v := by
    simp only [cappedQuarticGrad, hmu, hmv, smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖u‖ ^ 2 • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg u])
  have h2_factor : (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| ≤ 2 * ‖u - v‖ := by
    have habs : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    nlinarith [norm_nonneg u, norm_nonneg v, abs_nonneg (‖u‖ - ‖v‖)]
  have h2 : ‖(‖u‖ ^ 2 - ‖v‖ ^ 2) • v‖ ≤ 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hv).trans h2_factor
  linarith [norm_add_le (‖u‖ ^ 2 • (u - v)) ((‖u‖ ^ 2 - ‖v‖ ^ 2) • v)]

private lemma lipschitz_cappedQuarticGrad_le_gt {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ ≤ 1) (hv : 1 < ‖v‖) :
    ‖cappedQuarticGrad u - cappedQuarticGrad v‖ ≤ 4 * ‖u - v‖ := by
  let c0 : EuclideanSpace ℝ (Fin d) := 0
  set p := TauCeti.projClosedBall c0 1 v
  have hp_eq : p = (1 / ‖v‖) • v := by
    have hv' : 1 < ‖v - c0‖ := by simpa [c0] using hv
    simpa [p, c0] using TauCeti.projClosedBall_of_lt_norm_sub hv'
  have hp_norm : ‖p‖ = 1 := by
    rw [hp_eq, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (by positivity)]
  have hu_proj : TauCeti.projClosedBall c0 1 u = u :=
    TauCeti.projClosedBall_of_norm_sub_le (by simpa [c0] using hu)
  have hup_le : ‖u - p‖ ≤ ‖u - v‖ := by
    simpa [hu_proj, p] using TauCeti.norm_projClosedBall_sub_projClosedBall_le c0 zero_le_one u v
  have hgp : cappedQuarticGrad p = p := by simp [cappedQuarticGrad, hp_norm]
  have hgv : cappedQuarticGrad v = v := by
    simp [cappedQuarticGrad, min_eq_right (by nlinarith : (1 : ℝ) ≤ ‖v‖ ^ 2)]
  have hpv_norm : ‖p - v‖ ≤ ‖u - v‖ := by
    have hpv : p - v = (1 / ‖v‖ - 1) • v := by rw [hp_eq, sub_smul, one_smul]
    have hneg : 1 / ‖v‖ - 1 ≤ 0 := sub_nonpos.2 (div_le_one_of_le₀ hv.le (by positivity))
    have hnorm_pv : ‖p - v‖ = ‖v‖ - 1 := by
      rw [hpv, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg]
      have hv0 : ‖v‖ ≠ 0 := by positivity
      field_simp; ring
    have htri : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
      rw [norm_sub_rev]; exact (le_abs_self _).trans (abs_norm_sub_norm_le v u)
    linarith
  have h1 := lipschitz_cappedQuarticGrad_le_one hu hp_norm.le
  have htri_g : ‖cappedQuarticGrad u - cappedQuarticGrad v‖ ≤
      ‖cappedQuarticGrad u - cappedQuarticGrad p‖ + ‖p - v‖ := by
    simpa only [sub_add_sub_cancel, hgp, hgv] using
      norm_add_le (cappedQuarticGrad u - cappedQuarticGrad p)
        (cappedQuarticGrad p - cappedQuarticGrad v)
  linarith

/-- Global `4`-Lipschitz continuity of `gradient cappedQuarticObj`. -/
theorem norm_gradient_cappedQuarticObj_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient cappedQuarticObj x - gradient cappedQuarticObj y‖ ≤ 4 * ‖x - y‖ := by
  rw [(hasGradientAt_cappedQuarticObj x).gradient, (hasGradientAt_cappedQuarticObj y).gradient]
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · linarith [lipschitz_cappedQuarticGrad_le_one hx hy, norm_nonneg (x - y)]
    · exact lipschitz_cappedQuarticGrad_le_gt hx (not_le.1 hy)
  · by_cases hy : ‖y‖ ≤ 1
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact lipschitz_cappedQuarticGrad_le_gt hy (not_le.1 hx)
    · have hmx : min (‖x‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [not_le.1 hx])
      have hmy : min (‖y‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [not_le.1 hy])
      simp only [cappedQuarticGrad, hmx, hmy, one_smul]; linarith [norm_nonneg (x - y)]

/-- Global convexity of `cappedQuarticObj` on `Set.univ`. -/
theorem convexOn_cappedQuarticObj :
    ConvexOn ℝ univ (cappedQuarticObj : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_cappedQuarticObj x)]
  intro x _ y _
  set sx := min (‖x‖ ^ 2) 1; set sy := min (‖y‖ ^ 2) 1
  have hsx0 : 0 ≤ sx := le_min (sq_nonneg _) zero_le_one
  have hsy0 : 0 ≤ sy := le_min (sq_nonneg _) zero_le_one
  have hexp : ⟪cappedQuarticGrad y - cappedQuarticGrad x, y - x⟫_ℝ =
      sy * ‖y‖ ^ 2 - (sy + sx) * ⟪x, y⟫_ℝ + sx * ‖x‖ ^ 2 := by
    simp only [cappedQuarticGrad, sx, sy, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm y x]; ring
  have hcs : (sy + sx) * ⟪x, y⟫_ℝ ≤ (sy + sx) * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (add_nonneg hsy0 hsx0)
  have hprod : 0 ≤ (sy * ‖y‖ - sx * ‖x‖) * (‖y‖ - ‖x‖) := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · have hs_le : sx ≤ sy := min_le_min_right 1 (pow_le_pow_left₀ (norm_nonneg x) hxy 2)
      exact mul_nonneg (sub_nonneg.2 (mul_le_mul hs_le hxy (norm_nonneg x) hsy0))
        (sub_nonneg.2 hxy)
    · have hs_le : sy ≤ sx := min_le_min_right 1 (pow_le_pow_left₀ (norm_nonneg y) hyx 2)
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (mul_le_mul hs_le hyx (norm_nonneg y) hsx0)) (sub_nonpos.2 hyx)
  have hfact : sy * ‖y‖ ^ 2 - (sy + sx) * (‖x‖ * ‖y‖) + sx * ‖x‖ ^ 2 =
      (sy * ‖y‖ - sx * ‖x‖) * (‖y‖ - ‖x‖) := by ring
  linarith

/-- Continuous differentiability (`ContDiff ℝ 1`) of `cappedQuarticObj`. -/
theorem contDiff_cappedQuarticObj :
    ContDiff ℝ 1 (cappedQuarticObj : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [contDiff_one_iff_differentiable_of_lipschitz_gradient (L := 4) zero_le_four
    norm_gradient_cappedQuarticObj_sub_le]
  exact fun x ↦ (hasGradientAt_cappedQuarticObj x).differentiableAt

/-- The unique global minimizer of `cappedQuarticObj` is `0`. -/
theorem isMinOn_cappedQuarticObj_iff (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn cappedQuarticObj univ x ↔ x = 0 := by
  constructor
  · intro hmin; by_contra hx
    have hle : cappedQuarticObj x ≤ cappedQuarticObj 0 := hmin (mem_univ 0)
    linarith [cappedQuarticObj_pos_of_ne_zero hx, cappedQuarticObj_zero (d := d)]
  · rintro rfl z _; rw [cappedQuarticObj_zero]
    by_cases hz : z = 0
    · simp [hz]
    · exact (cappedQuarticObj_pos_of_ne_zero hz).le

/-- On any nontrivial Euclidean space `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `cappedQuarticObj`
violates the quadratic growth bound (`α = 2`) on `Metric.ball 0 1`, while satisfying the quartic
growth bound (`α = 4 > 2`) with `κ = 1 / 4`, and `ahbIter` initialized at a nonzero point in
`Metric.ball 0 1` converges to `0` at the sublinear rate `O((k + 1)^{-1 / 2})`. -/
theorem exists_sublinear_convergence_ahbIter_cappedQuarticObj [NeZero d]
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ1 : μ₀ < 1) (β : ℝ≥0∞) :
    let S := {z : EuclideanSpace ℝ (Fin d) | IsMinOn cappedQuarticObj univ z}
    (¬ ∃ κ > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      κ * Metric.infDist x S ^ (2 : ℝ) ≤ cappedQuarticObj x) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 / 4 : ℝ) * Metric.infDist x S ^ (4 : ℝ) ≤ cappedQuarticObj x - 0) ∧
    ∃ x₀ : EuclideanSpace ℝ (Fin d), x₀ ≠ 0 ∧
      Tendsto (ahbIter cappedQuarticObj 0 4 μ₀ β x₀) atTop (𝓝 0) ∧
      ∃ C > 0, ∀ k : ℕ,
        ‖ahbIter cappedQuarticObj 0 4 μ₀ β x₀ k‖ ≤ C * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  set S := {z : EuclideanSpace ℝ (Fin d) | IsMinOn cappedQuarticObj univ z}
  have hS_eq : S = {0} := Set.ext isMinOn_cappedQuarticObj_iff
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hgeb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 / 4 : ℝ) * Metric.infDist x S ^ (4 : ℝ) ≤ cappedQuarticObj x - 0 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [hS_eq, Metric.infDist_singleton, dist_zero_right, sub_zero, cappedQuarticObj_def,
      ite_eq_left_iff.2 fun h ↦ absurd hx.le h]
    norm_cast
  refine ⟨?_, hgeb, ?_⟩
  · rintro ⟨κ, hκ, hqg⟩
    set t := min (1 / 2 : ℝ) (κ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have hx_norm : ‖t • e0‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
    have hx_ball : t • e0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_ball_zero_iff, hx_norm]; linarith
    have hle := hqg (t • e0) hx_ball
    rw [hS_eq, Metric.infDist_singleton, dist_zero_right, hx_norm, Real.rpow_two,
      cappedQuarticObj_def, ite_eq_left_iff.2 fun h ↦ absurd (hx_norm.trans_le (by linarith)) h,
      hx_norm, show t ^ 4 = t ^ 2 * t ^ 2 by ring] at hle
    have ht_le_κ : t ≤ κ / 2 := min_le_right _ _
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have h4k : 4 * κ ≤ t ^ 2 := by nlinarith
    have ht2_q : t ^ 2 ≤ 1 / 4 := by nlinarith
    have ht2_k : t ^ 2 ≤ κ ^ 2 / 4 := by nlinarith
    rcases lt_or_ge κ 1 with hκ1 | hκ1 <;> nlinarith
  · set x₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e0
    have hx0_norm : ‖x₀‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
    have hx0_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx0_norm
    have hL : (0 : ℝ) < 4 := zero_lt_four
    have hS_ne : S.Nonempty := ⟨0, (isMinOn_cappedQuarticObj_iff 0).2 rfl⟩
    have hf_star : ∀ z : EuclideanSpace ℝ (Fin d),
        IsMinOn cappedQuarticObj univ z → cappedQuarticObj z = 0 := fun z hz ↦ by
      rw [(isMinOn_cappedQuarticObj_iff z).1 hz, cappedQuarticObj_zero]
    obtain ⟨x_dag, hdag_min, _, htend, hmono⟩ := exists_isMinOn_tendsto_ahbIter
      convexOn_cappedQuarticObj contDiff_cappedQuarticObj hL
      norm_gradient_cappedQuarticObj_sub_le hS_ne hf_star hμ₀ hμ1 β x₀
    have hdag0 : x_dag = 0 := (isMinOn_cappedQuarticObj_iff x_dag).1 hdag_min
    subst hdag0
    have hanti : Antitone (fun k : ℕ ↦ ‖ahbIter cappedQuarticObj 0 4 μ₀ β x₀ k - 0‖) :=
      antitone_nat_of_succ_le hmono
    have hR : ∀ k : ℕ, ‖ahbIter cappedQuarticObj 0 4 μ₀ β x₀ k - 0‖ < 1 := fun k ↦ by
      have h0 := hanti (Nat.zero_le k)
      simp only [ahbIter_zero, sub_zero, hx0_norm] at h0
      rw [sub_zero]; linarith
    obtain ⟨C, hC, hrate⟩ := exists_norm_ahbIter_sub_le_rpow_of_holder_growth
      convexOn_cappedQuarticObj (contDiff_cappedQuarticObj.differentiable one_ne_zero) hL
      norm_gradient_cappedQuarticObj_sub_le hf_star hμ₀ hμ1 hdag_min htend
      (by positivity : (0 : ℝ) < 1 / 4) (by norm_num : (2 : ℝ) < 4) hR hgeb
    refine ⟨x₀, hx0_ne, htend, C, hC, fun k ↦ ?_⟩
    have hk := hrate k
    rw [sub_zero, show -((1 : ℝ) / ((4 : ℝ) - 2)) = -(1 / 2 : ℝ) by norm_num] at hk
    exact hk

end CappedQuarticWitness

end Papers.arxiv_2310_03947

end
