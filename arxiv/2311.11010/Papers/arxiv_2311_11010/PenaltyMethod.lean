module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2311_11010.WaveOperator

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Penalty Regularization, Primal–Dual Iterations, and WRI Equivalence

This module formalizes Section 3.2 ("Regularization by the quadratic penalty method") and
Appendix B ("WRI method") of Ali Gholami, *Full Waveform Inversion and Lagrange Multipliers*
(`arXiv:2311.11010v1`), under standard Lean axioms:

1. **Damped Lagrangian and quadratic penalty objective (`penaltyDampedLagrangian`,
   `penaltyObjective`)**: completing the square in the multiplier, unique maximization over the
   multiplier, and exact partial Fréchet gradients (`HasGradientAt` and `gradient`).
2. **Block saddle-point system and global saddle optimality (`penaltySaddleMatrix`,
   `IsPenaltySaddleSol`)**: $2 \times 2$ block matrix representation and unconditional three-way
   equivalence (for $\mu > 0$) between `IsSaddlePointOn`, vanishing gradients, and
   `IsPenaltySaddleSol`.
3. **Closed-form Schur complement solutions (`wmiWavefield`, `penaltyMultiplierDual`,
   `mwiMultiplier`)**: Guttman push-through identity and unique global saddle-point attainment.
4. **Wavefield-oriented vs. multiplier-oriented iterations and WRI (`wmiMultiplier`,
   `wmiModelNext`, `mwiWavefield`, `mwiModelNext`, `mwiScaledLambda`, `mwiScaledWavefield`,
   `mwiScaledModelNext`, `IsWriStep`)**: primal/dual/scaled iterate equivalence, Tikhonov form via
   `Matrix.tikhonovMatrix`, and alternating WRI equivalence at $\alpha = \mu^{-1}$.
5. **Asymptotic regimes and causal 1D benchmark**: $\mu \to 0^+$ damping and $\mu \to +\infty$
   feasibility/over-damping limits, plus a heterogeneous causal 1D acoustic wave benchmark.

## Main declarations

* `Papers.arxiv_2311_11010.penaltyDampedLagrangian`, `Papers.arxiv_2311_11010.penaltyObjective`,
  `Papers.arxiv_2311_11010.penaltyDampedLagrangian_eq_penaltyObjective_sub`,
  `Papers.arxiv_2311_11010.isGreatest_penaltyDampedLagrangian_multiplier`
* `Papers.arxiv_2311_11010.penaltySaddleMatrix`, `Papers.arxiv_2311_11010.IsPenaltySaddleSol`,
  `Papers.arxiv_2311_11010.isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol`,
  `Papers.arxiv_2311_11010.penaltyDampedLagrangian_saddlePoint_tfae`
* `Papers.arxiv_2311_11010.wmiWavefield`, `Papers.arxiv_2311_11010.penaltyMultiplierDual`,
  `Papers.arxiv_2311_11010.mwiMultiplier`, `Papers.arxiv_2311_11010.wmiMultiplier`,
  `Papers.arxiv_2311_11010.wmiModelNext`, `Papers.arxiv_2311_11010.mwiWavefield`,
  `Papers.arxiv_2311_11010.mwiModelNext`, `Papers.arxiv_2311_11010.mwiScaledLambda`,
  `Papers.arxiv_2311_11010.mwiScaledWavefield`, `Papers.arxiv_2311_11010.mwiScaledModelNext`
* `Papers.arxiv_2311_11010.IsWriStep`, `Papers.arxiv_2311_11010.isWriStep_tfae`,
  `Papers.arxiv_2311_11010.tendsto_penaltyDampedLagrangian_atTop`,
  `Papers.arxiv_2311_11010.tendsto_mwiMultiplier_nhdsWithin_zero`,
  `Papers.arxiv_2311_11010.tendsto_mwiScaledLambda_atTop`,
  `Papers.arxiv_2311_11010.tendsto_mwiMultiplier_atTop`,
  `Papers.arxiv_2311_11010.tendsto_wmiWavefield_atTop`,
  `Papers.arxiv_2311_11010.exists_heterogeneous_causal_penalty_wri_benchmark`

## Source correspondence

Read against `2023_multiplier.tex` (`arXiv:2311.11010v1`):
* `\label{LP}`, `\label{Penalty_obj}`: `penaltyDampedLagrangian`, `penaltyObjective`,
  `penaltyDampedLagrangian_eq_penaltyObjective_sub`,
  `isGreatest_penaltyDampedLagrangian_multiplier`, partial `HasGradientAt`/`gradient` theorems,
  `tendsto_penaltyDampedLagrangian_atTop`.
* `\label{penalty}`: `penaltySaddleMatrix`, `IsPenaltySaddleSol`,
  `isPenaltySaddleSol_iff_penaltySaddleMatrix_mulVec`,
  `isSaddlePointOn_penaltyDampedLagrangian_iff_gradients_eq_zero`,
  `isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol`,
  `penaltyDampedLagrangian_saddlePoint_tfae`.
* `\label{Explicit_uv}`, `\label{Explicit_v2}`:
  `wmiWavefield`, `penaltyMultiplierDual`, `mwiMultiplier`,
  `penaltyMultiplierDual_eq_mwiMultiplier`, `isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier`,
  `existsUnique_isSaddlePointOn_penaltyDampedLagrangian`.
* `\label{WMI_penalty}`, `\label{WMI_penaltya}`–`\label{WMI_penaltyc}`: `wmiWavefield`,
  `wmiMultiplier`, `wmiModelNext`.
* `\label{MWI_penalty}`, `\label{MWI_penaltya}`–`\label{MWI_penaltyc}`: `mwiMultiplier`,
  `mwiWavefield`, `mwiModelNext`, `wmiMultiplier_eq_mwiMultiplier`, `wmiWavefield_eq_mwiWavefield`,
  `wmiModelNext_eq_mwiModelNext`, `tendsto_mwiMultiplier_nhdsWithin_zero`,
  `tendsto_mwiMultiplier_atTop`, `tendsto_wmiWavefield_atTop`.
* `\label{MWI_penalty2}`, `\label{MWI_penalty2a}`–`\label{MWI_penalty2c}`: `mwiScaledLambda`,
  `mwiScaledWavefield`, `mwiScaledModelNext`, `mwiScaledLambda_eq_inv_smul_mwiMultiplier`,
  `mwiScaledLambda_eq_tikhonovMatrix`, `mwiScaledWavefield_eq_wmiWavefield`,
  `mwiScaledModelNext_eq_wmiModelNext`, `tendsto_mwiScaledLambda_atTop`.
* `\label{WRI}`, `\label{WRI_b}`: `IsWriStep`,
  `forall_penaltyObjective_le_iff_eq_wmiWavefield`, `isWriStep_wmiWavefield_wmiModelNext`,
  `isWriStep_iff_eq_wmiWavefield_wmiModelNext`, `isWriStep_tfae`.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2311_11010

/-! ### 1. Damped Lagrangian and Quadratic Penalty Objective -/

section DampedLagrangianAndPenaltyObjective

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Multiplier-damped FWI Lagrangian
$\mathcal{L}_\mu(m, u, v) = \mathcal{L}(m, u, v) - \frac{1}{2\mu}\|v\|_2^2$. -/
noncomputable def penaltyDampedLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) : ℝ :=
  fwiLagrangian Dtt L0 P bStar dStar m u v - (1 / (2 * μ)) * ‖v‖ ^ 2

/-- Definitional unfolding of `penaltyDampedLagrangian`. -/
theorem penaltyDampedLagrangian_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v =
      fwiLagrangian Dtt L0 P bStar dStar m u v - (1 / (2 * μ)) * ‖v‖ ^ 2 := by rfl

/-- At `v = 0`, `penaltyDampedLagrangian` reduces to $\frac{1}{2}\|P u - d^*\|_2^2$. -/
@[simp, grind =] theorem penaltyDampedLagrangian_zero_multiplier
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u 0 =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 := by
  rw [penaltyDampedLagrangian_def, fwiLagrangian_zero_multiplier]; simp

/-- Quadratic penalty objective
$\mathcal{P}_\mu(m, u) = \frac{1}{2}\|P u - d^*\|_2^2 + \frac{\mu}{2}\|A(m) u - b^*\|_2^2$. -/
noncomputable def penaltyObjective (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) : ℝ :=
  (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
    (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - bStar‖ ^ 2

/-- Definitional unfolding of `penaltyObjective`. -/
theorem penaltyObjective_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    penaltyObjective Dtt L0 P bStar dStar μ m u =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - bStar‖ ^ 2 := by rfl

/-- For `0 ≤ μ`, `penaltyObjective` is nonnegative. -/
theorem penaltyObjective_nonneg (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 ≤ μ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    0 ≤ penaltyObjective Dtt L0 P bStar dStar μ m u := by
  rw [penaltyObjective_def]; positivity

/-- For `0 < μ`, `penaltyObjective` vanishes iff `(m, u)` satisfies `IsFwiSolution`. -/
theorem penaltyObjective_eq_zero_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 < μ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    penaltyObjective Dtt L0 P bStar dStar μ m u = 0 ↔
      IsFwiSolution Dtt L0 P bStar dStar m u := by
  rw [penaltyObjective_def, isFwiSolution_iff]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - bStar‖ ^ 2 := by positivity
  rw [add_eq_zero_iff_of_nonneg h1 h2]
  have hμ2 : (μ / 2 : ℝ) ≠ 0 := by positivity
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hμ2, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, and_comm]

/-- **Completing the square in the Lagrange multiplier**: for `μ ≠ 0`,
$\mathcal{L}_\mu(m, u, v) = \mathcal{P}_\mu(m, u) - \frac{1}{2\mu}\|v - \mu(A(m)u - b^*)\|_2^2$. -/
theorem penaltyDampedLagrangian_eq_penaltyObjective_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v =
      penaltyObjective Dtt L0 P bStar dStar μ m u -
        (1 / (2 * μ)) * ‖v - μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)‖ ^ 2 := by
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  rw [penaltyDampedLagrangian_def, fwiLagrangian_def, penaltyObjective_def]
  change (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + ⟪v, r⟫_ℝ - (1 / (2 * μ)) * ‖v‖ ^ 2 =
    (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + (μ / 2) * ‖r‖ ^ 2 -
      (1 / (2 * μ)) * ‖v - μ • r‖ ^ 2
  rw [norm_sub_sq_real v (μ • r), inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hμ]; ring

/-- Evaluating `penaltyDampedLagrangian` at $v = \mu (A(m) u - b^*)$ gives `penaltyObjective`. -/
theorem penaltyDampedLagrangian_optimal_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u
        (μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)) =
      penaltyObjective Dtt L0 P bStar dStar μ m u := by
  rw [penaltyDampedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ m u]; simp

/-- For `0 < μ`, maximizing `penaltyDampedLagrangian` over `v` attains `penaltyObjective`. -/
theorem isGreatest_penaltyDampedLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    IsGreatest (Set.range fun v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v)
      (penaltyObjective Dtt L0 P bStar dStar μ m u) := by
  refine ⟨⟨μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar),
    penaltyDampedLagrangian_optimal_multiplier Dtt L0 P bStar dStar hμ.ne' m u⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [penaltyDampedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m u v]
  have hnonneg :
      0 ≤ (1 / (2 * μ)) * ‖v - μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)‖ ^ 2 := by
    positivity
  linarith

/-- For `0 < μ`, `penaltyDampedLagrangian` attains `penaltyObjective` iff
$v = \mu (A(m) u - b^*)$. -/
theorem penaltyDampedLagrangian_eq_penaltyObjective_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v =
        penaltyObjective Dtt L0 P bStar dStar μ m u ↔
      v = μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) := by
  rw [penaltyDampedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m u v,
    sub_eq_self, mul_eq_zero]
  simp [hμ.ne', sub_eq_zero]

/-- Exact Fréchet gradient of `penaltyDampedLagrangian` with respect to the multiplier `v`:
$\nabla_v \mathcal{L}_\mu(m, u, v) = (A(m) u - b^*) - \mu^{-1} v$. -/
theorem hasGradientAt_penaltyDampedLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v')
      (((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) - μ⁻¹ • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL := (hasGradientAt_fwiLagrangian_multiplier Dtt L0 P bStar dStar m u v).hasFDerivAt
  have hnorm : HasFDerivAt (fun v' : EuclideanSpace ℝ (X × T) ↦ (1 / (2 * μ)) * ‖v'‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) (μ⁻¹ • v)) v := by
    refine ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_smul (1 / (2 * μ))).congr_fderiv ?_
    ext h
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    by_cases hμ : μ = 0
    · simp [hμ]
    · field_simp [hμ]
  simpa only [penaltyDampedLagrangian_def, map_sub] using hL.fun_sub hnorm

/-- Partial `gradient` of `penaltyDampedLagrangian` with respect to the multiplier `v`. -/
@[simp] theorem gradient_penaltyDampedLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v') v =
      ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) - μ⁻¹ • v :=
  (hasGradientAt_penaltyDampedLagrangian_multiplier Dtt L0 P bStar dStar μ m u v).gradient

/-- Exact Fréchet gradient of `penaltyDampedLagrangian` with respect to the model `m`:
$\nabla_m \mathcal{L}_\mu(m, u, v) = \langle v, D_{tt} u \rangle_t$. -/
theorem hasGradientAt_penaltyDampedLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun m' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m' u v)
      (timeInner v (Dtt.toEuclideanLin u)) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [penaltyDampedLagrangian_def] using
    (hasGradientAt_fwiLagrangian_model Dtt L0 P bStar dStar m u v).hasFDerivAt.sub_const
      ((1 / (2 * μ)) * ‖v‖ ^ 2)

/-- Partial `gradient` of `penaltyDampedLagrangian` with respect to the model `m`. -/
@[simp] theorem gradient_penaltyDampedLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m' u v) m =
      timeInner v (Dtt.toEuclideanLin u) :=
  (hasGradientAt_penaltyDampedLagrangian_model Dtt L0 P bStar dStar μ m u v).gradient

/-- Exact Fréchet gradient of `penaltyObjective` with respect to the model `m`:
$\nabla_m \mathcal{P}_\mu(m, u) = \mu\,\langle A(m) u - b^*, D_{tt} u \rangle_t$. -/
theorem hasGradientAt_penaltyObjective_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun m' ↦ penaltyObjective Dtt L0 P bStar dStar μ m' u)
      (μ • timeInner ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)
        (Dtt.toEuclideanLin u)) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let w := Dtt.toEuclideanLin u
  let Lm : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ (X × T) :=
    (spaceMulBilin.flip w).toContinuousLinearMap
  let c0 := L0.toEuclideanLin u - bStar
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  have hr : spaceMul m w + c0 = r := by dsimp [c0, r, w]; rw [waveMatrix_toEuclideanLin_apply]; abel
  have h2 : HasFDerivAt
      (fun m' ↦ (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin u - bStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ X) (μ • timeInner r w)) m := by
    have heq : (fun m' ↦ (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin u - bStar‖ ^ 2) =
        fun m' ↦ (μ / 2) * ‖Lm m' + c0‖ ^ 2 := by
      ext m'; congr 2
      simp only [Lm, c0, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply,
        spaceMulBilin_apply, waveMatrix_toEuclideanLin_apply, w]; abel
    rw [heq]
    have hnorm := ((hasStrictFDerivAt_norm_sq (Lm m + c0)).hasFDerivAt.comp m
      (Lm.hasFDerivAt.add_const c0)).const_smul (μ / 2)
    refine hnorm.congr_fderiv ?_
    ext δm
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Lm,
      LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, spaceMulBilin_apply,
      inner_spaceMul_right, inner_smul_left, RCLike.conj_to_real]
    rw [hr]; ring
  simpa only [penaltyObjective_def] using
    h2.const_add ((1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2)

/-- Partial `gradient` of `penaltyObjective` with respect to the model `m`. -/
@[simp] theorem gradient_penaltyObjective_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ penaltyObjective Dtt L0 P bStar dStar μ m' u) m =
      μ • timeInner ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) (Dtt.toEuclideanLin u) :=
  (hasGradientAt_penaltyObjective_model Dtt L0 P bStar dStar μ m u).gradient

/-- Envelope identity matching the model gradient of `penaltyObjective` with that of
`penaltyDampedLagrangian` at $v = \mu (A(m) u - b^*)$. -/
theorem gradient_penaltyObjective_model_eq_gradient_penaltyDampedLagrangian
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ penaltyObjective Dtt L0 P bStar dStar μ m' u) m =
      gradient (fun m' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m' u
        (μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar))) m := by
  rw [gradient_penaltyObjective_model, gradient_penaltyDampedLagrangian_model, timeInner_smul_left]

/-- As $\mu \to +\infty$, `penaltyDampedLagrangian` converges pointwise to `fwiLagrangian`. -/
theorem tendsto_penaltyDampedLagrangian_atTop (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    Filter.Tendsto (fun μ : ℝ ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v)
      Filter.atTop (𝓝 (fwiLagrangian Dtt L0 P bStar dStar m u v)) := by
  have heq : (fun μ : ℝ ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) =
      fun μ : ℝ ↦ fwiLagrangian Dtt L0 P bStar dStar m u v - μ⁻¹ * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    ext μ; rw [penaltyDampedLagrangian_def]; ring
  rw [heq]
  simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul tendsto_const_nhds)

end DampedLagrangianAndPenaltyObjective

section WavefieldGradientsAndSaddle

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma ofLp_eq_iff {ι : Type*} {x y : EuclideanSpace ℝ ι} : x = y ↔ x.ofLp = y.ofLp :=
  ⟨congrArg WithLp.ofLp, fun h ↦ by ext i; exact congrFun h i⟩

/-- Exact Fréchet gradient of `penaltyDampedLagrangian` with respect to the wavefield `u`:
$\nabla_u \mathcal{L}_\mu(m, u, v) = P^\top (P u - d^*) + A(m)^\top v$. -/
theorem hasGradientAt_penaltyDampedLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun u' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' v)
      (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [penaltyDampedLagrangian_def] using
    (hasGradientAt_fwiLagrangian_wavefield Dtt L0 P bStar dStar m u v).hasFDerivAt.sub_const
      ((1 / (2 * μ)) * ‖v‖ ^ 2)

/-- Partial `gradient` of `penaltyDampedLagrangian` with respect to the wavefield `u`. -/
@[simp] theorem gradient_penaltyDampedLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' v) u =
      Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v :=
  (hasGradientAt_penaltyDampedLagrangian_wavefield Dtt L0 P bStar dStar μ m u v).gradient

/-- Exact Fréchet gradient of `penaltyObjective` with respect to the wavefield `u`:
$\nabla_u \mathcal{P}_\mu(m, u) = P^\top (P u - d^*) + \mu\,A(m)^\top (A(m) u - b^*)$. -/
theorem hasGradientAt_penaltyObjective_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun u' ↦ penaltyObjective Dtt L0 P bStar dStar μ m u')
      (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
          ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let LP : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ D :=
    P.toEuclideanLin.toContinuousLinearMap
  let LA : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T) :=
    (waveMatrix Dtt L0 m).toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun u' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u' - dStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T))
        (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar))) u := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (LP u - dStar)).hasFDerivAt.comp u
      (LP.hasFDerivAt.sub_const dStar)).const_smul (1 / 2 : ℝ)
    refine hnorm.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ← inner_toEuclideanLin_transpose]
    dsimp [LP]; ring
  have h2 : HasFDerivAt
      (fun u' ↦ (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u' - bStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T))
        (μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
          ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar))) u := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (LA u - bStar)).hasFDerivAt.comp u
      (LA.hasFDerivAt.sub_const bStar)).const_smul (μ / 2)
    refine hnorm.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, ← inner_toEuclideanLin_transpose]
    dsimp [LA]; ring
  simpa only [penaltyObjective_def, map_add] using h1.fun_add h2

/-- Partial `gradient` of `penaltyObjective` with respect to the wavefield `u`. -/
@[simp] theorem gradient_penaltyObjective_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ penaltyObjective Dtt L0 P bStar dStar μ m u') u =
      Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
          ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) :=
  (hasGradientAt_penaltyObjective_wavefield Dtt L0 P bStar dStar μ m u).gradient

/-- Normal-equation form of the wavefield gradient of `penaltyObjective`. -/
theorem gradient_penaltyObjective_wavefield_eq_waveNormalMatrix_sub
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ penaltyObjective Dtt L0 P bStar dStar μ m u') u =
      (waveNormalMatrix P (waveMatrix Dtt L0 m) μ).toEuclideanLin u -
        (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar) := by
  rw [gradient_penaltyObjective_wavefield, waveNormalMatrix_def]
  simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, smul_sub]
  abel

end WavefieldGradientsAndSaddle

/-! ### 2. Block Penalty Saddle-Point System and Global Saddle Optimality -/

section PenaltySaddleMatrix

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- $2 \times 2$ block saddle-point operator matrix on `(X × T) ⊕ (X × T)`. -/
noncomputable def penaltySaddleMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (μ : ℝ) (m : EuclideanSpace ℝ X) :
    Matrix ((X × T) ⊕ (X × T)) ((X × T) ⊕ (X × T)) ℝ :=
  Matrix.fromBlocks (waveMatrix Dtt L0 m) (-(μ⁻¹ • (1 : Matrix (X × T) (X × T) ℝ)))
    (Pᵀ * P) (waveMatrix Dtt L0 m)ᵀ

/-- Definitional unfolding of `penaltySaddleMatrix`. -/
theorem penaltySaddleMatrix_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : penaltySaddleMatrix Dtt L0 P μ m =
      Matrix.fromBlocks (waveMatrix Dtt L0 m) (-(μ⁻¹ • (1 : Matrix (X × T) (X × T) ℝ)))
        (Pᵀ * P) (waveMatrix Dtt L0 m)ᵀ := by rfl

/-- Top-left `(inl, inl)` block entry of `penaltySaddleMatrix`. -/
@[simp, grind =] theorem penaltySaddleMatrix_inl_inl (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (μ : ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    penaltySaddleMatrix Dtt L0 P μ m (Sum.inl i) (Sum.inl j) = waveMatrix Dtt L0 m i j := by rfl

/-- Top-right `(inl, inr)` block entry of `penaltySaddleMatrix`. -/
@[simp, grind =] theorem penaltySaddleMatrix_inl_inr (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (μ : ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    penaltySaddleMatrix Dtt L0 P μ m (Sum.inl i) (Sum.inr j) =
      if i = j then -μ⁻¹ else 0 := by
  by_cases h : i = j <;> simp [penaltySaddleMatrix, h]

/-- Bottom-left `(inr, inl)` block entry of `penaltySaddleMatrix`. -/
@[simp, grind =] theorem penaltySaddleMatrix_inr_inl (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (μ : ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    penaltySaddleMatrix Dtt L0 P μ m (Sum.inr i) (Sum.inl j) = (Pᵀ * P) i j := by rfl

/-- Bottom-right `(inr, inr)` block entry of `penaltySaddleMatrix`. -/
@[simp, grind =] theorem penaltySaddleMatrix_inr_inr (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (μ : ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    penaltySaddleMatrix Dtt L0 P μ m (Sum.inr i) (Sum.inr j) = (waveMatrix Dtt L0 m)ᵀ i j := by rfl

end PenaltySaddleMatrix

section WavefieldGradientsAndSaddle

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Coupled primal–dual penalty saddle-point equations
$A(m) u^+ - \mu^{-1} v^+ = b^*$ and $P^\top (P u^+ - d^*) + A(m)^\top v^+ = 0$. -/
def IsPenaltySaddleSol (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = bStar ∧
    Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
      (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0

/-- Definitional unfolding of `IsPenaltySaddleSol`. -/
theorem isPenaltySaddleSol_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus =
      ((waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = bStar ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0) := by rfl

/-- Equivalence characterization of `IsPenaltySaddleSol`. -/
@[simp, grind =] theorem isPenaltySaddleSol_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {m : EuclideanSpace ℝ X} {uPlus vPlus : EuclideanSpace ℝ (X × T)} :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = bStar ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0 := Iff.rfl

/-- Equivalence between `IsPenaltySaddleSol` and the $2 \times 2$ block matrix-vector equation
driven by `penaltySaddleMatrix`. -/
theorem isPenaltySaddleSol_iff_penaltySaddleMatrix_mulVec (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus ↔
      penaltySaddleMatrix Dtt L0 P μ m *ᵥ Sum.elim uPlus.ofLp vPlus.ofLp =
        Sum.elim bStar.ofLp (Pᵀ.toEuclideanLin dStar).ofLp := by
  rw [isPenaltySaddleSol_iff, penaltySaddleMatrix_def, Matrix.fromBlocks_mulVec]
  have hsum : ∀ (a₁ b₁ a₂ b₂ : (X × T) → ℝ),
      Sum.elim a₁ b₁ = Sum.elim a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun i ↦ congrFun h (Sum.inr i)⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  rw [hsum]
  refine and_congr ?_ ?_
  · rw [ofLp_eq_iff]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [ofLp_eq_iff]
    simp only [WithLp.ofLp_add, WithLp.ofLp_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_sub, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    exact ⟨fun h ↦ by
      calc Pᵀ *ᵥ P *ᵥ uPlus.ofLp + (waveMatrix Dtt L0 m)ᵀ *ᵥ vPlus.ofLp
          = (Pᵀ *ᵥ P *ᵥ uPlus.ofLp - Pᵀ *ᵥ dStar.ofLp + (waveMatrix Dtt L0 m)ᵀ *ᵥ vPlus.ofLp) +
              Pᵀ *ᵥ dStar.ofLp := by abel
        _ = Pᵀ *ᵥ dStar.ofLp := by rw [h, zero_add], fun h ↦ by rw [← h]; abel⟩

private lemma isSaddlePointOn_univ_iff {E F β : Type*} [Preorder β] (f : E → F → β)
    (a : E) (b : F) :
    IsSaddlePointOn Set.univ Set.univ f a b ↔ (∀ y, f a y ≤ f a b) ∧ (∀ x, f a b ≤ f x b) :=
  ⟨fun h ↦ ⟨fun y ↦ h a trivial y trivial, fun x ↦ h x trivial b trivial⟩,
    fun ⟨hy, hx⟩ x _ y _ ↦ (hy y).trans (hx x)⟩

omit [DecidableEq D] in
private lemma penaltyDampedLagrangian_sub_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u vPlus -
        penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus vPlus =
      ⟪gradient (fun u' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' vPlus) uPlus,
        u - uPlus⟫_ℝ + (1 / 2 : ℝ) * ‖P.toEuclideanLin (u - uPlus)‖ ^ 2 := by
  classical
  rw [gradient_penaltyDampedLagrangian_wavefield, penaltyDampedLagrangian_def,
    penaltyDampedLagrangian_def, fwiLagrangian_def, fwiLagrangian_def]
  have hP : P.toEuclideanLin u - dStar =
      (P.toEuclideanLin uPlus - dStar) + P.toEuclideanLin (u - uPlus) := by rw [map_sub]; abel
  have hA : (waveMatrix Dtt L0 m).toEuclideanLin u - bStar =
      ((waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar) +
        (waveMatrix Dtt L0 m).toEuclideanLin (u - uPlus) := by rw [map_sub]; abel
  rw [hP, hA, norm_add_sq_real, inner_add_right, inner_add_left,
    inner_toEuclideanLin_transpose P, inner_toEuclideanLin_transpose (waveMatrix Dtt L0 m)]
  ring

omit [DecidableEq D] in
private lemma penaltyDampedLagrangian_sub_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (uPlus v vPlus : EuclideanSpace ℝ (X × T)) :
    penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v -
        penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus vPlus =
      ⟪gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v') vPlus,
        v - vPlus⟫_ℝ - (1 / (2 * μ)) * ‖v - vPlus‖ ^ 2 := by
  let r := (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar
  rw [gradient_penaltyDampedLagrangian_multiplier, penaltyDampedLagrangian_def,
    penaltyDampedLagrangian_def, fwiLagrangian_def, fwiLagrangian_def]
  have hv : ‖v‖ ^ 2 = ‖vPlus + (v - vPlus)‖ ^ 2 := by rw [add_sub_cancel]
  have hinn : ⟪v, r⟫_ℝ - ⟪vPlus, r⟫_ℝ = ⟪r, v - vPlus⟫_ℝ := by
    rw [← inner_sub_left, real_inner_comm]
  have hrhs : ⟪r - μ⁻¹ • vPlus, v - vPlus⟫_ℝ = ⟪r, v - vPlus⟫_ℝ - μ⁻¹ * ⟪vPlus, v - vPlus⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  change (1 / 2 : ℝ) * ‖P.toEuclideanLin uPlus - dStar‖ ^ 2 + ⟪v, r⟫_ℝ - (1 / (2 * μ)) * ‖v‖ ^ 2 -
      ((1 / 2 : ℝ) * ‖P.toEuclideanLin uPlus - dStar‖ ^ 2 + ⟪vPlus, r⟫_ℝ -
        (1 / (2 * μ)) * ‖vPlus‖ ^ 2) =
    ⟪r - μ⁻¹ • vPlus, v - vPlus⟫_ℝ - (1 / (2 * μ)) * ‖v - vPlus‖ ^ 2
  rw [hv, norm_add_sq_real, hrhs, eq_add_of_sub_eq' hinn]
  field_simp [hμ]; ring

/-- Equivalence between `IsPenaltySaddleSol` and joint vanishing of the multiplier and wavefield
partial gradients of `penaltyDampedLagrangian`. -/
theorem isPenaltySaddleSol_iff_gradients_eq_zero (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus ↔
      gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦
          penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' vPlus) uPlus = 0 := by
  rw [isPenaltySaddleSol_iff, gradient_penaltyDampedLagrangian_multiplier,
    gradient_penaltyDampedLagrangian_wavefield, sub_right_comm, sub_eq_zero]

omit [DecidableEq D] in
/-- For `0 < μ`, `(uPlus, vPlus)` is a global saddle point of `penaltyDampedLagrangian` on
`Set.univ × Set.univ` iff both partial gradients wrt `v` and `u` vanish (without `IsUnit A`). -/
theorem isSaddlePointOn_penaltyDampedLagrangian_iff_gradients_eq_zero
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 < μ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) uPlus vPlus ↔
      gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦
          penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' vPlus) uPlus = 0 := by
  classical
  rw [isSaddlePointOn_univ_iff]
  refine and_congr ?_ ?_
  · let gv := gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v') vPlus
    refine ⟨fun hmax ↦ ?_, fun hgv v ↦ ?_⟩
    · have hle := hmax (vPlus + μ • gv)
      have hexp := penaltyDampedLagrangian_sub_multiplier Dtt L0 P bStar dStar hμ.ne' m uPlus
        (vPlus + μ • gv) vPlus
      dsimp only [gv] at hexp
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hexp
      have hdiff : penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus (vPlus + μ • gv) -
          penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus vPlus = (μ / 2) * ‖gv‖ ^ 2 := by
        rw [hexp]; field_simp [hμ.ne']; ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
    · have hexp := penaltyDampedLagrangian_sub_multiplier Dtt L0 P bStar dStar hμ.ne' m uPlus v
        vPlus
      rw [hgv, inner_zero_left, zero_sub] at hexp
      have hnonneg : 0 ≤ (1 / (2 * μ)) * ‖v - vPlus‖ ^ 2 := by positivity
      linarith
  · let gu := gradient (fun u' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' vPlus) uPlus
    refine ⟨fun hmin ↦ ?_, fun hgu u ↦ ?_⟩
    · let c : ℝ := ‖P.toEuclideanLin gu‖ ^ 2 + 1
      have hc : 0 < c := by positivity
      let t : ℝ := ‖gu‖ ^ 2 / c
      have ht : 0 ≤ t := by positivity
      have hle := hmin (uPlus - t • gu)
      have hexp := penaltyDampedLagrangian_sub_wavefield Dtt L0 P bStar dStar μ m
        (uPlus - t • gu) uPlus vPlus
      dsimp only [gu] at hexp
      have hsub : uPlus - t • gu - uPlus = -(t • gu) := by abel
      rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, map_neg, map_smul,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow] at hexp
      have htP : t * ‖P.toEuclideanLin gu‖ ^ 2 ≤ ‖gu‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (by simp [c]) ht).trans_eq (div_mul_cancel₀ _ hc.ne')
      have h2 : t ^ 2 * ‖P.toEuclideanLin gu‖ ^ 2 ≤ t * ‖gu‖ ^ 2 := by
        calc t ^ 2 * ‖P.toEuclideanLin gu‖ ^ 2 = t * (t * ‖P.toEuclideanLin gu‖ ^ 2) := by ring
          _ ≤ t * ‖gu‖ ^ 2 := mul_le_mul_of_nonneg_left htP ht
      have h3 : ‖gu‖ ^ 4 / c ≤ 0 := by
        have heq : t * ‖gu‖ ^ 2 = ‖gu‖ ^ 4 / c := by dsimp [t]; ring
        linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg h3 hc.le
      rw [div_mul_cancel₀ _ hc.ne'] at hmul
      exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp (le_antisymm hmul (by positivity)))
    · have hexp := penaltyDampedLagrangian_sub_wavefield Dtt L0 P bStar dStar μ m u uPlus vPlus
      rw [hgu, inner_zero_left, zero_add] at hexp
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖P.toEuclideanLin (u - uPlus)‖ ^ 2 := by positivity
      linarith

/-- For `0 < μ`, `(uPlus, vPlus)` is a global saddle point of `penaltyDampedLagrangian` iff it
solves `IsPenaltySaddleSol`. -/
theorem isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 < μ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) uPlus vPlus ↔
      IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus :=
  (isSaddlePointOn_penaltyDampedLagrangian_iff_gradients_eq_zero Dtt L0 P bStar dStar hμ m
    uPlus vPlus).trans
    (isPenaltySaddleSol_iff_gradients_eq_zero Dtt L0 P bStar dStar μ m uPlus vPlus).symm

/-- **Three-way saddle-point optimality equivalence** for `0 < μ`. -/
theorem penaltyDampedLagrangian_saddlePoint_tfae (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    List.TFAE [
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) uPlus vPlus,
      gradient (fun v' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u' vPlus) uPlus = 0,
      IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus] := by
  tfae_have 1 ↔ 2 :=
    isSaddlePointOn_penaltyDampedLagrangian_iff_gradients_eq_zero Dtt L0 P bStar dStar hμ m
      uPlus vPlus
  tfae_have 3 ↔ 2 :=
    isPenaltySaddleSol_iff_gradients_eq_zero Dtt L0 P bStar dStar μ m uPlus vPlus
  tfae_finish

/-! ### 3. Closed-Form Schur Complement Solutions -/

/-- Closed-form wavefield-oriented normal-equation wavefield
$u^+ = (P^\top P + \mu A(m)^\top A(m))^{-1} (P^\top d^* + \mu A(m)^\top b^*)$. -/
noncomputable def wmiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveNormalMatrix P (waveMatrix Dtt L0 m) μ)⁻¹.toEuclideanLin
    (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar)

/-- Definitional unfolding of `wmiWavefield`. -/
theorem wmiWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : wmiWavefield Dtt L0 P bStar dStar μ m =
      (waveNormalMatrix P (waveMatrix Dtt L0 m) μ)⁻¹.toEuclideanLin
        (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar) := by rfl

/-- Space–time dual Schur closed-form Lagrange multiplier. -/
noncomputable def penaltyMultiplierDual (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  ((waveDualSchur P (waveMatrix Dtt L0 m) μ)⁻¹ * (waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)

/-- Definitional unfolding of `penaltyMultiplierDual`. -/
theorem penaltyMultiplierDual_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : penaltyMultiplierDual Dtt L0 P bStar dStar μ m =
      ((waveDualSchur P (waveMatrix Dtt L0 m) μ)⁻¹ * (waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar) := by rfl

/-- Data-space Schur closed-form Lagrange multiplier. -/
noncomputable def mwiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ * (dataSchurMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)

/-- Definitional unfolding of `mwiMultiplier`. -/
theorem mwiMultiplier_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiMultiplier Dtt L0 P bStar dStar μ m =
      ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ *
        (dataSchurMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar) := by rfl

/-- **Guttman equivalence of the dual multiplier formulas** for `0 < μ`. -/
theorem penaltyMultiplierDual_eq_mwiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    penaltyMultiplierDual Dtt L0 P bStar dStar μ m = mwiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [penaltyMultiplierDual_def, mwiMultiplier_def, Matrix.mul_assoc,
    waveDualSchur_inv_mul_eq_dataSchurMatrix_inv P (waveMatrix Dtt L0 m) hμ]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `(wmiWavefield, mwiMultiplier)` solves
`IsPenaltySaddleSol`. -/
theorem isPenaltySaddleSol_wmiWavefield_mwiMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m
      (wmiWavefield Dtt L0 P bStar dStar μ m) (mwiMultiplier Dtt L0 P bStar dStar μ m) := by
  obtain ⟨h1, _, h3, _⟩ := schur_waveNormalMatrix_solution P hμ hA bStar dStar
  rw [isPenaltySaddleSol_iff, mwiMultiplier_def, ← h3]
  exact ⟨by rw [wmiWavefield_def, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]; abel, h1⟩

/-- **Closed-form solution and uniqueness of `IsPenaltySaddleSol`** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsPenaltySaddleSol Dtt L0 P bStar dStar μ m uPlus vPlus ↔
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m ∧
        vPlus = mwiMultiplier Dtt L0 P bStar dStar μ m := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸
    isPenaltySaddleSol_wmiWavefield_mwiMultiplier P bStar dStar hμ hA⟩
  obtain ⟨hu, hv⟩ := schur_waveNormalMatrix_unique P hμ hA bStar dStar h.1 h.2
  exact ⟨hu, hv.trans (schur_waveNormalMatrix_solution P hμ hA bStar dStar).2.2.1⟩

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `(wmiWavefield, mwiMultiplier)` is a global
saddle point of `penaltyDampedLagrangian`. -/
theorem isSaddlePointOn_penaltyDampedLagrangian_wmiWavefield_mwiMultiplier
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ}
    {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsSaddlePointOn Set.univ Set.univ
      (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v)
      (wmiWavefield Dtt L0 P bStar dStar μ m) (mwiMultiplier Dtt L0 P bStar dStar μ m) :=
  (isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol Dtt L0 P bStar dStar hμ m _ _).mpr
    (isPenaltySaddleSol_wmiWavefield_mwiMultiplier P bStar dStar hμ hA)

/-- Global saddle-point characterization for `0 < μ` and invertible `waveMatrix Dtt L0 m`. -/
theorem isSaddlePointOn_penaltyDampedLagrangian_iff_eq {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) uPlus vPlus ↔
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m ∧
        vPlus = mwiMultiplier Dtt L0 P bStar dStar μ m :=
  (isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol Dtt L0 P bStar dStar hμ m
    uPlus vPlus).trans
    (isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier P bStar dStar hμ hA uPlus vPlus)

omit [DecidableEq D] in
/-- **Unique global saddle point of `penaltyDampedLagrangian`** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem existsUnique_isSaddlePointOn_penaltyDampedLagrangian {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    ∃! uv : EuclideanSpace ℝ (X × T) × EuclideanSpace ℝ (X × T),
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v) uv.1 uv.2 := by
  classical
  refine ⟨(wmiWavefield Dtt L0 P bStar dStar μ m, mwiMultiplier Dtt L0 P bStar dStar μ m),
    isSaddlePointOn_penaltyDampedLagrangian_wmiWavefield_mwiMultiplier P bStar dStar hμ hA, ?_⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨rfl, rfl⟩ := (isSaddlePointOn_penaltyDampedLagrangian_iff_eq P bStar dStar hμ hA u v).mp
    huv
  rfl

/-! ### 4. Wavefield-Oriented vs. Multiplier-Oriented Penalty Iterations and WRI -/

/-- Wavefield-oriented penalty multiplier update $\lambda^+ = \mu (A(m) u^+ - b^*)$. -/
noncomputable def wmiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  μ • ((waveMatrix Dtt L0 m).toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m) - bStar)

/-- Definitional unfolding of `wmiMultiplier`. -/
theorem wmiMultiplier_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : wmiMultiplier Dtt L0 P bStar dStar μ m =
      μ • ((waveMatrix Dtt L0 m).toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m) -
        bStar) := by rfl

/-- Wavefield-oriented penalty model update. -/
noncomputable def wmiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt α m (wmiWavefield Dtt L0 P bStar dStar μ m)
    (wmiMultiplier Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `wmiModelNext`. -/
theorem wmiModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) : wmiModelNext Dtt L0 P bStar dStar α μ m =
      fwiModelUpdate Dtt α m (wmiWavefield Dtt L0 P bStar dStar μ m)
        (wmiMultiplier Dtt L0 P bStar dStar μ m) := by rfl

/-- Multiplier-oriented penalty wavefield update $u^+ = A(m)^{-1} (b^* + \mu^{-1} \lambda^+)$. -/
noncomputable def mwiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin (bStar + μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `mwiWavefield`. -/
theorem mwiWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiWavefield Dtt L0 P bStar dStar μ m =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
        (bStar + μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m) := by rfl

/-- Multiplier-oriented penalty model update. -/
noncomputable def mwiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt α m (mwiWavefield Dtt L0 P bStar dStar μ m)
    (mwiMultiplier Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `mwiModelNext`. -/
theorem mwiModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiModelNext Dtt L0 P bStar dStar α μ m =
      fwiModelUpdate Dtt α m (mwiWavefield Dtt L0 P bStar dStar μ m)
        (mwiMultiplier Dtt L0 P bStar dStar μ m) := by rfl

/-- **Exact multiplier equivalence** for `0 < μ` and invertible `waveMatrix Dtt L0 m`. -/
theorem wmiMultiplier_eq_mwiMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    wmiMultiplier Dtt L0 P bStar dStar μ m = mwiMultiplier Dtt L0 P bStar dStar μ m :=
  (schur_waveNormalMatrix_solution P hμ hA bStar dStar).2.2.1

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `wmiMultiplier` equals
`penaltyMultiplierDual`. -/
theorem wmiMultiplier_eq_penaltyMultiplierDual {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    wmiMultiplier Dtt L0 P bStar dStar μ m = penaltyMultiplierDual Dtt L0 P bStar dStar μ m :=
  (schur_waveNormalMatrix_solution P hμ hA bStar dStar).2.1

/-- **Exact wavefield equivalence** for `0 < μ` and invertible `waveMatrix Dtt L0 m`. -/
theorem wmiWavefield_eq_mwiWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    wmiWavefield Dtt L0 P bStar dStar μ m = mwiWavefield Dtt L0 P bStar dStar μ m := by
  obtain ⟨_, _, h3, h4⟩ := schur_waveNormalMatrix_solution P hμ hA bStar dStar
  rw [mwiWavefield_def, mwiMultiplier_def, ← h3]; exact h4

/-- **Exact model-update equivalence** for `0 < μ`, invertible `waveMatrix Dtt L0 m`, and `α`. -/
theorem wmiModelNext_eq_mwiModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    wmiModelNext Dtt L0 P bStar dStar α μ m = mwiModelNext Dtt L0 P bStar dStar α μ m := by
  rw [wmiModelNext_def, mwiModelNext_def, wmiWavefield_eq_mwiWavefield P bStar dStar hμ hA,
    wmiMultiplier_eq_mwiMultiplier P bStar dStar hμ hA]

/-- Scaled multiplier-oriented WRI dual variable $\bar\lambda^+$. -/
noncomputable def mwiScaledLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ * (dampedDataMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)

/-- Definitional unfolding of `mwiScaledLambda`. -/
theorem mwiScaledLambda_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiScaledLambda Dtt L0 P bStar dStar μ m =
      ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ *
        (dampedDataMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar) := by rfl

/-- Scaled multiplier-oriented WRI wavefield update $u^+ = A(m)^{-1} (b^* + \bar\lambda^+)$. -/
noncomputable def mwiScaledWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin (bStar + mwiScaledLambda Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `mwiScaledWavefield`. -/
theorem mwiScaledWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiScaledWavefield Dtt L0 P bStar dStar μ m =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
        (bStar + mwiScaledLambda Dtt L0 P bStar dStar μ m) := by rfl

/-- Scaled multiplier-oriented WRI model update with unit step length on $\bar\lambda^+$. -/
noncomputable def mwiScaledModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt 1 m (mwiScaledWavefield Dtt L0 P bStar dStar μ m)
    (mwiScaledLambda Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `mwiScaledModelNext`. -/
theorem mwiScaledModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : mwiScaledModelNext Dtt L0 P bStar dStar μ m =
      fwiModelUpdate Dtt 1 m (mwiScaledWavefield Dtt L0 P bStar dStar μ m)
        (mwiScaledLambda Dtt L0 P bStar dStar μ m) := by rfl

/-- Change-of-variable identity $\bar\lambda^+ = \mu^{-1} \lambda^+$ for `0 < μ`. -/
theorem mwiScaledLambda_eq_inv_smul_mwiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    mwiScaledLambda Dtt L0 P bStar dStar μ m = μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [mwiScaledLambda_def, mwiMultiplier_def,
    dataSchurMatrix_inv_eq_smul_dampedDataMatrix_inv P (waveMatrix Dtt L0 m) hμ,
    Matrix.mul_smul, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-- Inverse change-of-variable identity $\lambda^+ = \mu \bar\lambda^+$ for `0 < μ`. -/
theorem mwiMultiplier_eq_smul_mwiScaledLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    mwiMultiplier Dtt L0 P bStar dStar μ m = μ • mwiScaledLambda Dtt L0 P bStar dStar μ m := by
  rw [mwiScaledLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m, smul_smul,
    mul_inv_cancel₀ hμ.ne', one_smul]

/-- **Tikhonov operator representation of `mwiScaledLambda`** for `0 < μ`. -/
theorem mwiScaledLambda_eq_tikhonovMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    mwiScaledLambda Dtt L0 P bStar dStar μ m =
      ((P * (waveMatrix Dtt L0 m)⁻¹).tikhonovMatrix μ).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar) := by
  rw [mwiScaledLambda_def, Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv _ hμ]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hG : (P * (waveMatrix Dtt L0 m)⁻¹)ᴴ = (waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hD : P * (waveMatrix Dtt L0 m)⁻¹ * (P * (waveMatrix Dtt L0 m)⁻¹)ᴴ + μ • 1 =
      dampedDataMatrix P (waveMatrix Dtt L0 m) μ := by
    rw [hG, dampedDataMatrix_def, add_comm]; simp [Matrix.mul_assoc]
  rw [hD, hG]

/-- For `0 < μ`, `mwiScaledWavefield` coincides with `mwiWavefield`. -/
theorem mwiScaledWavefield_eq_mwiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    mwiScaledWavefield Dtt L0 P bStar dStar μ m = mwiWavefield Dtt L0 P bStar dStar μ m := by
  rw [mwiScaledWavefield_def, mwiWavefield_def,
    mwiScaledLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `mwiScaledWavefield` equals `wmiWavefield`. -/
theorem mwiScaledWavefield_eq_wmiWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    mwiScaledWavefield Dtt L0 P bStar dStar μ m = wmiWavefield Dtt L0 P bStar dStar μ m := by
  rw [mwiScaledWavefield_eq_mwiWavefield Dtt L0 P bStar dStar hμ m,
    wmiWavefield_eq_mwiWavefield P bStar dStar hμ hA]

/-- For `0 < μ`, `mwiScaledModelNext` equals `mwiModelNext` at step length $\alpha = \mu^{-1}$. -/
theorem mwiScaledModelNext_eq_mwiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    mwiScaledModelNext Dtt L0 P bStar dStar μ m = mwiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m := by
  rw [mwiScaledModelNext_def, mwiModelNext_def,
    mwiScaledWavefield_eq_mwiWavefield Dtt L0 P bStar dStar hμ m,
    mwiScaledLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m,
    fwiModelUpdate_smul_multiplier, one_mul]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `mwiScaledModelNext` equals `wmiModelNext`
at step length $\alpha = \mu^{-1}$. -/
theorem mwiScaledModelNext_eq_wmiModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    mwiScaledModelNext Dtt L0 P bStar dStar μ m = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m := by
  rw [mwiScaledModelNext_eq_mwiModelNext Dtt L0 P bStar dStar hμ m,
    wmiModelNext_eq_mwiModelNext P bStar dStar μ⁻¹ hμ hA]

end WavefieldGradientsAndSaddle

section AlternatingWRI

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Alternating Wavefield Reconstruction Inversion (WRI) step `(uPlus, mPlus)` minimizing
$\mathcal{P}_\mu(m, u)$ over `u` and subsequently minimizing
$\frac{\mu}{2}\|A(m') u^+ - b^*\|_2^2$ over `m'`. -/
def IsWriStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) : Prop :=
  (∀ u, penaltyObjective Dtt L0 P bStar dStar μ m uPlus ≤
      penaltyObjective Dtt L0 P bStar dStar μ m u) ∧
    (∀ m', (μ / 2) * ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar‖ ^ 2 ≤
      (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2)

/-- Definitional unfolding of `IsWriStep`. -/
theorem isWriStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsWriStep Dtt L0 P bStar dStar μ m uPlus mPlus =
      ((∀ u, penaltyObjective Dtt L0 P bStar dStar μ m uPlus ≤
          penaltyObjective Dtt L0 P bStar dStar μ m u) ∧
        (∀ m', (μ / 2) * ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar‖ ^ 2 ≤
          (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2)) := by rfl

/-- Equivalence characterization of `IsWriStep`. -/
@[simp, grind =] theorem isWriStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {m : EuclideanSpace ℝ X} {uPlus : EuclideanSpace ℝ (X × T)}
    {mPlus : EuclideanSpace ℝ X} :
    IsWriStep Dtt L0 P bStar dStar μ m uPlus mPlus ↔
      (∀ u, penaltyObjective Dtt L0 P bStar dStar μ m uPlus ≤
          penaltyObjective Dtt L0 P bStar dStar μ m u) ∧
        (∀ m', (μ / 2) * ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar‖ ^ 2 ≤
          (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2) := Iff.rfl

/-- **Exact spatial completing-the-square identity for the WRI model subproblem**: holds
unconditionally even at unilluminated points where $\langle D_{tt} u^+, D_{tt} u^+ \rangle_t(x)
= 0$. -/
theorem norm_waveMatrix_sub_sq_eq_fwiModelUpdate_add (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (m m' : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    let r := (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar
    let mPlus := fwiModelUpdate Dtt 1 m uPlus r
    ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2 =
      ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar‖ ^ 2 +
        ∑ x : X, (m' x - mPlus x) ^ 2 *
          timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x := by
  intro r mPlus
  let w := Dtt.toEuclideanLin uPlus
  have hdecomp : ∀ m'' : EuclideanSpace ℝ X,
      (waveMatrix Dtt L0 m'').toEuclideanLin uPlus - bStar = r + spaceMul (m'' - m) w := by
    intro m''
    have hsub := waveMatrix_toEuclideanLin_sub Dtt L0 m'' m uPlus
    dsimp only [r, w]; rw [← hsub]; abel
  have hnorm_sum : ∀ z : EuclideanSpace ℝ (X × T),
      ‖z‖ ^ 2 = ∑ x : X, ∑ t : T, (z (x, t)) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum ((waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar),
    hnorm_sum ((waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexpand : ∀ m'' : EuclideanSpace ℝ X,
      ∑ t : T, (((waveMatrix Dtt L0 m'').toEuclideanLin uPlus - bStar) (x, t)) ^ 2 =
        (∑ t : T, (r (x, t)) ^ 2) + 2 * (m'' x - m x) * timeInner r w x +
          (m'' x - m x) ^ 2 * timeInner w w x := fun m'' ↦ by
    rw [hdecomp m'']
    have hpt : ∀ t : T, ((r + spaceMul (m'' - m) w) (x, t)) ^ 2 =
        (r (x, t)) ^ 2 + 2 * (m'' x - m x) * (r (x, t) * w (x, t)) +
          (m'' x - m x) ^ 2 * (w (x, t) * w (x, t)) := fun t ↦ by
      simp only [PiLp.add_apply, spaceMul_apply, PiLp.sub_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← timeInner_apply]
  rw [hexpand m', hexpand mPlus]
  let δ := m' x - m x
  let δPlus := mPlus x - m x
  have hδPlus : δPlus = -(timeInner r w x / timeInner w w x) := by
    dsimp [δPlus, mPlus, w]; rw [fwiModelUpdate_apply, one_mul]; ring
  have ha : timeInner r w x = -δPlus * timeInner w w x := by
    by_cases he : timeInner w w x = 0
    · have hw0 : ∀ t : T, w (x, t) = 0 := by
        have hsum0 : ∑ t : T, w (x, t) * w (x, t) = 0 := by rwa [← timeInner_apply]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun t _ ↦ mul_self_nonneg (w (x, t)))).mp hsum0
        exact fun t ↦ mul_self_eq_zero.mp (hall t (Finset.mem_univ t))
      have ha0 : timeInner r w x = 0 := by
        rw [timeInner_apply]; exact Finset.sum_eq_zero fun t _ ↦ by rw [hw0 t, mul_zero]
      rw [ha0, he, mul_zero]
    · rw [hδPlus, neg_neg, div_mul_cancel₀ _ he]
  have hdiff : m' x - mPlus x = δ - δPlus := by dsimp [δ, δPlus]; ring
  change (∑ t : T, (r (x, t)) ^ 2) + 2 * δ * timeInner r w x + δ ^ 2 * timeInner w w x =
    ((∑ t : T, (r (x, t)) ^ 2) + 2 * δPlus * timeInner r w x + δPlus ^ 2 * timeInner w w x) +
      (m' x - mPlus x) ^ 2 * timeInner w w x
  rw [ha, hdiff]; ring

end AlternatingWRI

section AlternatingWRIcharacterization

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- **Quadratic excess of `penaltyObjective` around `wmiWavefield`** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem penaltyObjective_sub_wmiWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (u : EuclideanSpace ℝ (X × T)) :
    let u0 := wmiWavefield Dtt L0 P bStar dStar μ m
    penaltyObjective Dtt L0 P bStar dStar μ m u -
        penaltyObjective Dtt L0 P bStar dStar μ m u0 =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin (u - u0)‖ ^ 2 +
        (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin (u - u0)‖ ^ 2 := by
  intro u0
  obtain ⟨hstat, _, _, _⟩ := schur_waveNormalMatrix_solution P hμ hA bStar dStar
  change Pᵀ.toEuclideanLin (P.toEuclideanLin u0 - dStar) + (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
    (μ • ((waveMatrix Dtt L0 m).toEuclideanLin u0 - bStar)) = 0 at hstat
  rw [penaltyObjective_def, penaltyObjective_def]
  have hP : P.toEuclideanLin u - dStar =
      (P.toEuclideanLin u0 - dStar) + P.toEuclideanLin (u - u0) := by rw [map_sub]; abel
  have hAm : (waveMatrix Dtt L0 m).toEuclideanLin u - bStar =
      ((waveMatrix Dtt L0 m).toEuclideanLin u0 - bStar) +
        (waveMatrix Dtt L0 m).toEuclideanLin (u - u0) := by rw [map_sub]; abel
  rw [hP, hAm, norm_add_sq_real, norm_add_sq_real, inner_toEuclideanLin_transpose P,
    inner_toEuclideanLin_transpose (waveMatrix Dtt L0 m)]
  have hlin : ⟪Pᵀ.toEuclideanLin (P.toEuclideanLin u0 - dStar), u - u0⟫_ℝ +
      μ * ⟪(waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
        ((waveMatrix Dtt L0 m).toEuclideanLin u0 - bStar), u - u0⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← map_smul, ← inner_add_left, hstat, inner_zero_left]
  linarith

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `wmiWavefield` globally minimizes
`penaltyObjective`. -/
theorem isLeast_penaltyObjective_wavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsLeast (Set.range (penaltyObjective Dtt L0 P bStar dStar μ m))
      (penaltyObjective Dtt L0 P bStar dStar μ m (wmiWavefield Dtt L0 P bStar dStar μ m)) := by
  refine ⟨⟨wmiWavefield Dtt L0 P bStar dStar μ m, rfl⟩, fun _ ⟨u, hu⟩ ↦ ?_⟩
  subst hu
  have hexp := penaltyObjective_sub_wmiWavefield P bStar dStar hμ hA u
  dsimp only at hexp
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ‖P.toEuclideanLin (u - wmiWavefield Dtt L0 P bStar dStar μ m)‖ ^ 2 +
        (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin
          (u - wmiWavefield Dtt L0 P bStar dStar μ m)‖ ^ 2 := by positivity
  linarith

/-- **Unique minimizer of the WRI wavefield subproblem** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem forall_penaltyObjective_le_iff_eq_wmiWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (uPlus : EuclideanSpace ℝ (X × T)) :
    (∀ u, penaltyObjective Dtt L0 P bStar dStar μ m uPlus ≤
        penaltyObjective Dtt L0 P bStar dStar μ m u) ↔
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m := by
  let u0 := wmiWavefield Dtt L0 P bStar dStar μ m
  refine ⟨fun hmin ↦ ?_, fun h u ↦ h ▸ (isLeast_penaltyObjective_wavefield P bStar dStar hμ hA).2
    ⟨u, rfl⟩⟩
  have hle := hmin u0
  have hexp := penaltyObjective_sub_wmiWavefield P bStar dStar hμ hA uPlus
  dsimp only at hexp
  have hP0 : 0 ≤ (1 / 2 : ℝ) * ‖P.toEuclideanLin (uPlus - u0)‖ ^ 2 := by positivity
  have hsum_le : (1 / 2 : ℝ) * ‖P.toEuclideanLin (uPlus - u0)‖ ^ 2 +
      (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin (uPlus - u0)‖ ^ 2 ≤ 0 := by
    dsimp only [u0] at hle ⊢; linarith
  have hAsq : ‖(waveMatrix Dtt L0 m).toEuclideanLin (uPlus - u0)‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith) (sq_nonneg _)
  have hAeq := norm_eq_zero.mp (sq_eq_zero_iff.mp hAsq)
  have hofLp : (uPlus - u0).ofLp = 0 := Matrix.mulVec_injective_of_isUnit hA
    (by rw [Matrix.mulVec_zero]; exact congrArg WithLp.ofLp hAeq)
  exact sub_eq_zero.mp (ofLp_eq_iff.mpr hofLp)

/-- **Unconditional validity of the WRI alternating step** for `0 < μ` and invertible
`waveMatrix Dtt L0 m` (including at unilluminated spatial grid points). -/
theorem isWriStep_wmiWavefield_wmiModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsWriStep Dtt L0 P bStar dStar μ m (wmiWavefield Dtt L0 P bStar dStar μ m)
      (wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m) := by
  rw [isWriStep_iff]
  refine ⟨(forall_penaltyObjective_le_iff_eq_wmiWavefield P bStar dStar hμ hA _).mpr rfl,
    fun m' ↦ ?_⟩
  let u0 := wmiWavefield Dtt L0 P bStar dStar μ m
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u0 - bStar
  let m0 := fwiModelUpdate Dtt 1 m u0 r
  have hm_eq : wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m = m0 := by
    rw [wmiModelNext_def, wmiMultiplier_def, fwiModelUpdate_smul_multiplier,
      inv_mul_cancel₀ hμ.ne']
  rw [hm_eq]
  have hid := norm_waveMatrix_sub_sq_eq_fwiModelUpdate_add Dtt L0 bStar m m' u0
  dsimp only at hid
  change (μ / 2) * ‖(waveMatrix Dtt L0 m0).toEuclideanLin u0 - bStar‖ ^ 2 ≤
    (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin u0 - bStar‖ ^ 2
  rw [hid, mul_add]
  have hprod_nonneg : 0 ≤ (μ / 2) * ∑ x : X,
      (m' x - m0 x) ^ 2 * timeInner (Dtt.toEuclideanLin u0) (Dtt.toEuclideanLin u0) x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (sq_nonneg _) (timeInner_self_nonneg (Dtt.toEuclideanLin u0) x))
  linarith

/-- **Exact characterization of alternating WRI under positive temporal illumination**. -/
theorem isWriStep_iff_eq_wmiWavefield_wmiModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
        (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x)
    (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsWriStep Dtt L0 P bStar dStar μ m uPlus mPlus ↔
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m := by
  refine ⟨fun ⟨hu, hm⟩ ↦ ?_, fun ⟨hu, hm⟩ ↦ hu ▸ hm ▸
    isWriStep_wmiWavefield_wmiModelNext P bStar dStar hμ hA⟩
  have hu_eq := (forall_penaltyObjective_le_iff_eq_wmiWavefield P bStar dStar hμ hA uPlus).mp hu
  refine ⟨hu_eq, ?_⟩; subst hu_eq
  let u0 := wmiWavefield Dtt L0 P bStar dStar μ m
  let m0 := fwiModelUpdate Dtt 1 m u0 ((waveMatrix Dtt L0 m).toEuclideanLin u0 - bStar)
  have hm0_eq : wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m = m0 := by
    rw [wmiModelNext_def, wmiMultiplier_def, fwiModelUpdate_smul_multiplier,
      inv_mul_cancel₀ hμ.ne']
  rw [hm0_eq]
  have hle := hm m0
  have hid := norm_waveMatrix_sub_sq_eq_fwiModelUpdate_add Dtt L0 bStar m mPlus u0
  change ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin u0 - bStar‖ ^ 2 =
    ‖(waveMatrix Dtt L0 m0).toEuclideanLin u0 - bStar‖ ^ 2 +
      ∑ x : X, (mPlus x - m0 x) ^ 2 *
        timeInner (Dtt.toEuclideanLin u0) (Dtt.toEuclideanLin u0) x at hid
  change (μ / 2) * ‖(waveMatrix Dtt L0 mPlus).toEuclideanLin u0 - bStar‖ ^ 2 ≤
    (μ / 2) * ‖(waveMatrix Dtt L0 m0).toEuclideanLin u0 - bStar‖ ^ 2 at hle
  have hμ2 : 0 < μ / 2 := by positivity
  have hsum_zero : ∑ x : X, (mPlus x - m0 x) ^ 2 *
      timeInner (Dtt.toEuclideanLin u0) (Dtt.toEuclideanLin u0) x = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (sq_nonneg _) (timeInner_self_nonneg (Dtt.toEuclideanLin u0) x))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (sq_nonneg (mPlus x - m0 x))
      (timeInner_self_nonneg (Dtt.toEuclideanLin u0) x)).mp hsum_zero
  ext x
  exact (mul_eq_zero.mp (hall x (Finset.mem_univ x))).elim
    (fun h1 ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (fun h2 ↦ absurd h2 (hillum x).ne')

/-- **Four-way equivalence of WRI and the primal/dual/scaled penalty iterations at $\alpha =
\mu^{-1}$** under strictly positive temporal illumination energy. -/
theorem isWriStep_tfae {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
        (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x)
    (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    List.TFAE [
      IsWriStep Dtt L0 P bStar dStar μ m uPlus mPlus,
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m,
      uPlus = mwiWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = mwiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m,
      uPlus = mwiScaledWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = mwiScaledModelNext Dtt L0 P bStar dStar μ m] := by
  tfae_have 1 ↔ 2 :=
    isWriStep_iff_eq_wmiWavefield_wmiModelNext P bStar dStar hμ hA hillum uPlus mPlus
  tfae_have 2 ↔ 3 := by
    rw [wmiWavefield_eq_mwiWavefield P bStar dStar hμ hA,
      wmiModelNext_eq_mwiModelNext P bStar dStar μ⁻¹ hμ hA]
  tfae_have 4 ↔ 2 := by
    rw [mwiScaledWavefield_eq_wmiWavefield P bStar dStar hμ hA,
      mwiScaledModelNext_eq_wmiModelNext P bStar dStar hμ hA]
  tfae_finish

/-! ### 5. Asymptotic Regimes and Heterogeneous Causal 1D Benchmark -/

/-- As $\mu \to 0^+$, `mwiScaledLambda` converges to `(P * A(m)⁻¹)⁺ (d^* - P A(m)⁻¹ b^*)`. -/
theorem tendsto_mwiScaledLambda_nhdsWithin_zero (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiScaledLambda Dtt L0 P bStar dStar μ m) (𝓝[>] (0 : ℝ))
      (𝓝 ((P * (waveMatrix Dtt L0 m)⁻¹).pinv.toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar))) := by
  refine (Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero (P * (waveMatrix Dtt L0 m)⁻¹)
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)).congr' ?_
  exact eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun μ hμ ↦
    (mwiScaledLambda_eq_tikhonovMatrix Dtt L0 P bStar dStar hμ m).symm)

/-- **Zero-penalty multiplier damping limit**: as $\mu \to 0^+$, `mwiMultiplier` dampens to `0`. -/
theorem tendsto_mwiMultiplier_nhdsWithin_zero (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiMultiplier Dtt L0 P bStar dStar μ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let v0 := (P * (waveMatrix Dtt L0 m)⁻¹).pinv.toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)
  have hsmul : Filter.Tendsto (fun μ : ℝ ↦ μ • mwiScaledLambda Dtt L0 P bStar dStar μ m)
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • v0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).smul
      (tendsto_mwiScaledLambda_nhdsWithin_zero Dtt L0 P bStar dStar m)
  rw [zero_smul] at hsmul
  exact hsmul.congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun μ hμ ↦
    (mwiMultiplier_eq_smul_mwiScaledLambda Dtt L0 P bStar dStar hμ m).symm))

/-- **Large-penalty adjoint-state multiplier limit**: as $\mu \to +\infty$, `mwiMultiplier`
converges to $A(m)^{-\top} P^\top (d^* - P A(m)^{-1} b^*)$. -/
theorem tendsto_mwiMultiplier_atTop (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiMultiplier Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar))) := by
  let A := waveMatrix Dtt L0 m
  let r := dStar - (P * A⁻¹).toEuclideanLin bStar
  have hS : Filter.Tendsto (fun μ : ℝ ↦ dataSchurMatrix P A μ) Filter.atTop
      (𝓝 (1 : Matrix D D ℝ)) := by
    have heq : (fun μ : ℝ ↦ dataSchurMatrix P A μ) =
        fun μ : ℝ ↦ (1 : Matrix D D ℝ) + μ⁻¹ • (P * A⁻¹ * A⁻¹ᵀ * Pᵀ) := by
      ext μ i j; rw [dataSchurMatrix_def]
    rw [heq]
    simpa using
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (P * A⁻¹ * A⁻¹ᵀ * Pᵀ))
  have hSinv : Filter.Tendsto (fun μ : ℝ ↦ (dataSchurMatrix P A μ)⁻¹) Filter.atTop
      (𝓝 (1 : Matrix D D ℝ)) := by
    have hcont : ContinuousAt (fun M : Matrix D D ℝ ↦ M⁻¹) (1 : Matrix D D ℝ) :=
      ContinuousAt.matrix_inv (A := fun M : Matrix D D ℝ ↦ M) continuousAt_id (by simp)
    simpa only [Function.comp_def, inv_one] using hcont.tendsto.comp hS
  have hSr : Filter.Tendsto (fun μ : ℝ ↦ (dataSchurMatrix P A μ)⁻¹.toEuclideanLin r) Filter.atTop
      (𝓝 r) := by
    have hclm : Continuous (fun M : Matrix D D ℝ ↦ M.toEuclideanLin r) := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        (Continuous.clm_apply (Matrix.continuous_toEuclideanCLM (ι := D) (𝕜 := ℝ)) continuous_const)
    have h1r : (1 : Matrix D D ℝ).toEuclideanLin r = r := by simp [Matrix.toEuclideanLin]
    simpa only [Function.comp_def, h1r] using hclm.continuousAt.tendsto.comp hSinv
  let L : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ (X × T) :=
    (A⁻¹ᵀ * Pᵀ).toEuclideanLin.toContinuousLinearMap
  refine ((L.continuous.tendsto r).comp hSr).congr fun μ ↦ ?_
  simp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap', mwiMultiplier_def, A, r,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- For invertible `waveMatrix Dtt L0 m`, `wmiMultiplier` converges to the unregularized
adjoint-state multiplier as $\mu \to +\infty$. -/
theorem tendsto_wmiMultiplier_atTop {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {m : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    Filter.Tendsto (fun μ : ℝ ↦ wmiMultiplier Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar))) := by
  refine (tendsto_mwiMultiplier_atTop Dtt L0 P bStar dStar m).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (wmiMultiplier_eq_mwiMultiplier P bStar dStar hμ hA).symm

/-- **Large-penalty over-damping of the scaled WRI multiplier**: as $\mu \to +\infty$,
`mwiScaledLambda` converges to `0`. -/
theorem tendsto_mwiScaledLambda_atTop (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiScaledLambda Dtt L0 P bStar dStar μ m) Filter.atTop (𝓝 0) := by
  let vInf := ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)
  have hsmul : Filter.Tendsto (fun μ : ℝ ↦ μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m)
      Filter.atTop (𝓝 ((0 : ℝ) • vInf)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_mwiMultiplier_atTop Dtt L0 P bStar dStar m)
  rw [zero_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (mwiScaledLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m).symm

/-- As $\mu \to +\infty$, `mwiWavefield` converges to $A(m)^{-1} b^*$. -/
theorem tendsto_mwiWavefield_atTop (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiWavefield Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 ((waveMatrix Dtt L0 m)⁻¹.toEuclideanLin bStar)) := by
  let vInf := ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar)
  have hv0 : Filter.Tendsto (fun μ : ℝ ↦ μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m)
      Filter.atTop (𝓝 ((0 : ℝ) • vInf)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_mwiMultiplier_atTop Dtt L0 P bStar dStar m)
  rw [zero_smul] at hv0
  have hsum : Filter.Tendsto (fun μ : ℝ ↦ bStar + μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m)
      Filter.atTop (𝓝 bStar) := by simpa only [add_zero] using tendsto_const_nhds.add hv0
  let LAinv : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T) :=
    (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin.toContinuousLinearMap
  exact (LAinv.continuous.tendsto bStar).comp hsum

/-- **Large-penalty wave-equation feasibility recovery**: for invertible `waveMatrix Dtt L0 m`, as
$\mu \to +\infty$, `wmiWavefield` converges to $A(m)^{-1} b^*$. -/
theorem tendsto_wmiWavefield_atTop {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {m : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    Filter.Tendsto (fun μ : ℝ ↦ wmiWavefield Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 ((waveMatrix Dtt L0 m)⁻¹.toEuclideanLin bStar)) := by
  refine (tendsto_mwiWavefield_atTop Dtt L0 P bStar dStar m).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (wmiWavefield_eq_mwiWavefield P bStar dStar hμ hA).symm

end AlternatingWRIcharacterization

section CausalPenaltyBenchmark

/-- **Multi-grid heterogeneous causal 1D penalty and WRI benchmark** on `Fin 2 × Fin 2` with
sparse 1-receiver sampling `Fin 1 → Fin 2` and nonzero multiplier `vPlus ≠ 0`. -/
theorem exists_heterogeneous_causal_penalty_wri_benchmark :
    ∃ (m mPlus : EuclideanSpace ℝ (Fin 2)) (bStar uPlus vPlus : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (loc : Fin 1 → Fin 2) (dStar : EuclideanSpace ℝ (Fin 1 × Fin 2)),
      let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
      let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
      let P := receiverSamplingMatrix (T := Fin 2) loc
      m 0 ≠ m 1 ∧ (∀ x, 0 < m x) ∧ vPlus ≠ 0 ∧ IsUnit (causalWaveMatrix 2 2 1 1 m) ∧
        IsPenaltySaddleSol Dtt L0 P bStar dStar 1 m uPlus vPlus ∧
        IsSaddlePointOn Set.univ Set.univ
          (fun u v ↦ penaltyDampedLagrangian Dtt L0 P bStar dStar 1 m u v) uPlus vPlus ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) ∧
        IsWriStep Dtt L0 P bStar dStar 1 m uPlus mPlus ∧
        mPlus = wmiModelNext Dtt L0 P bStar dStar 1 1 m ∧
        mPlus = mwiModelNext Dtt L0 P bStar dStar 1 1 m ∧
        mPlus = mwiScaledModelNext Dtt L0 P bStar dStar 1 m := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let uPlus : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt.2 = 0 then 1 else 0
  let loc : Fin 1 → Fin 2 := fun _ ↦ 0
  let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
  let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
  let P := receiverSamplingMatrix (T := Fin 2) loc
  let A := waveMatrix Dtt L0 m
  have hm_pos : ∀ x : Fin 2, 0 < m x := fun x ↦ by fin_cases x <;> norm_num [m]
  have hUnitC : IsUnit (causalWaveMatrix 2 2 1 1 m) :=
    isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one fun x ↦ (hm_pos x).le
  have hUnitA : IsUnit A := by rwa [causalWaveMatrix_def, acousticWaveMatrix_def] at hUnitC
  have hdetAT : IsUnit Aᵀ.det := by
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hUnitA
  let δd : EuclideanSpace ℝ (Fin 1 × Fin 2) := WithLp.toLp 2 fun rt ↦ if rt.2 = 0 then 1 else 0
  let vPlus : EuclideanSpace ℝ (Fin 2 × Fin 2) := (Aᵀ)⁻¹.toEuclideanLin (Pᵀ.toEuclideanLin δd)
  let bStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := A.toEuclideanLin uPlus - vPlus
  let dStar : EuclideanSpace ℝ (Fin 1 × Fin 2) := P.toEuclideanLin uPlus + δd
  have hATv : Aᵀ.toEuclideanLin vPlus = Pᵀ.toEuclideanLin δd := by
    dsimp [vPlus]
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdetAT, Matrix.toLpLin_one, LinearMap.id_apply]
  have hv_ne : vPlus ≠ 0 := fun hv0 ↦ by
    have hPT0 : Pᵀ.toEuclideanLin δd = 0 := by rw [← hATv, hv0, map_zero]
    have hval : Pᵀ.toEuclideanLin δd (0, 0) = 1 := by
      simp [P, loc, δd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hzero : Pᵀ.toEuclideanLin δd (0, 0) = 0 := by simp [hPT0]
    linarith
  have hsaddleSol : IsPenaltySaddleSol Dtt L0 P bStar dStar 1 m uPlus vPlus := by
    rw [isPenaltySaddleSol_iff]
    refine ⟨by simp [A, bStar], ?_⟩
    have hsub : P.toEuclideanLin uPlus - dStar = -δd := by simp [dStar]
    rw [hsub, map_neg, hATv, neg_add_cancel]
  obtain ⟨hu_eq, _⟩ := (isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier P bStar dStar
    zero_lt_one hUnitA uPlus vPlus).mp hsaddleSol
  have hillum : ∀ x : Fin 2,
      0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x := fun x ↦ by
    rw [timeInner_self_pos_iff]; refine ⟨0, ?_⟩
    have hval : Dtt.toEuclideanLin uPlus (x, 0) = 1 := by
      simp [Dtt, uPlus, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hval]; exact one_ne_zero
  let mPlus := wmiModelNext Dtt L0 P bStar dStar 1 1 m
  have hwri : IsWriStep Dtt L0 P bStar dStar 1 m uPlus mPlus := by
    rw [hu_eq]
    simpa only [inv_one] using isWriStep_wmiWavefield_wmiModelNext P bStar dStar zero_lt_one hUnitA
  refine ⟨m, mPlus, bStar, uPlus, vPlus, loc, dStar, by norm_num [m], hm_pos, hv_ne, hUnitC,
    hsaddleSol, (isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol Dtt L0 P bStar
      dStar zero_lt_one m uPlus vPlus).mpr hsaddleSol,
    hillum, hwri, rfl, wmiModelNext_eq_mwiModelNext P bStar dStar 1 zero_lt_one hUnitA, ?_⟩
  symm
  simpa only [inv_one] using mwiScaledModelNext_eq_wmiModelNext P bStar dStar zero_lt_one hUnitA

end CausalPenaltyBenchmark

end Papers.arxiv_2311_11010
