module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2307_05287.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Convex.Strong

/-!
# Stochastic Gradient Estimators, Variance Reduction, and Supermartingale Convergence

This module formalizes the concrete stochastic gradient estimators (SGD, SAGA, SARAH), the
abstract variance-reduced gradient estimator specification (Definition 3.4), the supermartingale
convergence lemma (Lemma 3.1), and a concrete non-degenerate joint benchmark witness for
Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems"*,
`arXiv:2307.05287v1` (Section 3).

## Main declarations

- Concrete stochastic gradient estimators: `sgdGradX`, `sagaGradX`, `sagaGradY`, `sagaUpdateTable`,
  `sarahGradXStep`, `sarahGradYStep`.
- Variance-tracking sequences and Cauchy–Schwarz bounds: `vUpsilon`, `vGamma`, `vUpsilon_nonneg`,
  `vGamma_nonneg`, `vGamma_sq_le`, `vGamma_le_sqrt_mul_sqrt`.
- Abstract variance-reduced estimator specification: `IsVarianceReducedEstimator`,
  `IsVarianceReducedEstimator.adapted_vUpsilon`, `IsVarianceReducedEstimator.adapted_vGamma`,
  `IsVarianceReducedEstimator.integrable_vUpsilon`,
  `IsVarianceReducedEstimator.integrable_vGamma`.
- Supermartingale convergence: `supermartingale_convergence`,
  `supermartingale_convergence_of_bdd`.
- Joint non-vacuity benchmark witness: `exists_nontrivial_standingAssumptions_and_run`.

## Source correspondence

Anchored to `arXiv:2307.05287v1`, Section 3 and Appendices A–B:
- Definitions 3.1–3.3: `sgdGradX`,
  `sagaGradX`, `sagaGradY`, `sagaUpdateTable`, `sarahGradXStep`, `sarahGradYStep`.
- Definition 3.4 (`\label{Def211}`, `(2.1)`–`(2.3)`): `vUpsilon`, `vGamma`, `vGamma_sq_le`,
  `vGamma_le_sqrt_mul_sqrt`, `IsVarianceReducedEstimator`.
- Lemma 3.1 (`\label{lem23}`, `(2.9)`): `supermartingale_convergence`,
  `supermartingale_convergence_of_bdd`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. Concrete Stochastic Gradient Estimators (SGD, SAGA, SARAH) -/

section ConcreteEstimatorsX

variable {n : ℕ} {Ex Ey : Type*} [AddCommGroup Ex] [Module ℝ Ex]

/-- Mini-batch stochastic gradient descent (SGD) estimator `(1 / b) • ∑ i ∈ B_k, gradHX i x y`. -/
noncomputable def sgdGradX (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ) (B : Finset (Fin n))
    (x : Ex) (y : Ey) : Ex := (1 / (b : ℝ)) • ∑ i ∈ B, gradHX i x y

/-- Definitional unfolding of `sgdGradX`. -/
theorem sgdGradX_def (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ) (B : Finset (Fin n))
    (x : Ex) (y : Ey) : sgdGradX gradHX b B x y = (1 / (b : ℝ)) • ∑ i ∈ B, gradHX i x y := by rfl

@[simp, grind =] theorem sgdGradX_apply (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ)
    (B : Finset (Fin n)) (x : Ex) (y : Ey) :
    sgdGradX gradHX b B x y = (b : ℝ)⁻¹ • ∑ i ∈ B, gradHX i x y := by rw [sgdGradX_def, one_div]

/-- SAGA gradient estimator in `x`. -/
noncomputable def sagaGradX (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ) (B : Finset (Fin n))
    (φ : Fin n → Ex) (u : Ex) (y : Ey) : Ex :=
  (1 / (b : ℝ)) • ∑ i ∈ B, (gradHX i u y - gradHX i (φ i) y) +
    (1 / (n : ℝ)) • ∑ j : Fin n, gradHX j (φ j) y

/-- Definitional unfolding of `sagaGradX`. -/
theorem sagaGradX_def (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ) (B : Finset (Fin n))
    (φ : Fin n → Ex) (u : Ex) (y : Ey) :
    sagaGradX gradHX b B φ u y = (1 / (b : ℝ)) • ∑ i ∈ B, (gradHX i u y - gradHX i (φ i) y) +
      (1 / (n : ℝ)) • ∑ j : Fin n, gradHX j (φ j) y := by rfl

/-- One-step SARAH recursive gradient update in `x` (full gradient when `p_k = 0`, mini-batch
difference plus `prevEst` when `p_k ≠ 0`). -/
noncomputable def sarahGradXStep (gradHX : Fin n → Ex → Ey → Ex) (b p_k : ℕ) (B : Finset (Fin n))
    (u uPrev : Ex) (y yPrev : Ey) (prevEst : Ex) : Ex :=
  if p_k = 0 then (1 / (n : ℝ)) • ∑ j : Fin n, gradHX j u y
  else (1 / (b : ℝ)) • ∑ i ∈ B, (gradHX i u y - gradHX i uPrev yPrev) + prevEst

/-- Definitional unfolding of `sarahGradXStep`. -/
theorem sarahGradXStep_def (gradHX : Fin n → Ex → Ey → Ex) (b p_k : ℕ) (B : Finset (Fin n))
    (u uPrev : Ex) (y yPrev : Ey) (prevEst : Ex) :
    sarahGradXStep gradHX b p_k B u uPrev y yPrev prevEst =
      if p_k = 0 then (1 / (n : ℝ)) • ∑ j : Fin n, gradHX j u y
      else (1 / (b : ℝ)) • ∑ i ∈ B, (gradHX i u y - gradHX i uPrev yPrev) + prevEst := by rfl

@[simp, grind =] theorem sarahGradXStep_zero (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ)
    (B : Finset (Fin n)) (u uPrev : Ex) (y yPrev : Ey) (prevEst : Ex) :
    sarahGradXStep gradHX b 0 B u uPrev y yPrev prevEst =
      (n : ℝ)⁻¹ • ∑ j : Fin n, gradHX j u y := by simp [sarahGradXStep_def]

@[simp, grind =] theorem sarahGradXStep_of_ne_zero (gradHX : Fin n → Ex → Ey → Ex) (b : ℕ)
    {p_k : ℕ} (hp : p_k ≠ 0) (B : Finset (Fin n)) (u uPrev : Ex) (y yPrev : Ey) (prevEst : Ex) :
    sarahGradXStep gradHX b p_k B u uPrev y yPrev prevEst =
      (b : ℝ)⁻¹ • ∑ i ∈ B, (gradHX i u y - gradHX i uPrev yPrev) + prevEst := by
  simp [sarahGradXStep_def, hp]

end ConcreteEstimatorsX

section ConcreteEstimatorsY

variable {n : ℕ} {Ex Ey : Type*} [AddCommGroup Ey] [Module ℝ Ey]

/-- SAGA gradient estimator in `y`. -/
noncomputable def sagaGradY (gradHY : Fin n → Ex → Ey → Ey) (b : ℕ) (B : Finset (Fin n))
    (ξ : Fin n → Ey) (x : Ex) (v : Ey) : Ey :=
  (1 / (b : ℝ)) • ∑ i ∈ B, (gradHY i x v - gradHY i x (ξ i)) +
    (1 / (n : ℝ)) • ∑ j : Fin n, gradHY j x (ξ j)

/-- Definitional unfolding of `sagaGradY`. -/
theorem sagaGradY_def (gradHY : Fin n → Ex → Ey → Ey) (b : ℕ) (B : Finset (Fin n))
    (ξ : Fin n → Ey) (x : Ex) (v : Ey) :
    sagaGradY gradHY b B ξ x v = (1 / (b : ℝ)) • ∑ i ∈ B, (gradHY i x v - gradHY i x (ξ i)) +
      (1 / (n : ℝ)) • ∑ j : Fin n, gradHY j x (ξ j) := by rfl

/-- One-step SARAH recursive gradient update in `y` (full gradient when `p_k = 0`, mini-batch
difference plus `prevEst` when `p_k ≠ 0`). -/
noncomputable def sarahGradYStep (gradHY : Fin n → Ex → Ey → Ey) (b p_k : ℕ) (B : Finset (Fin n))
    (x xPrev : Ex) (v vPrev : Ey) (prevEst : Ey) : Ey :=
  if p_k = 0 then (1 / (n : ℝ)) • ∑ j : Fin n, gradHY j x v
  else (1 / (b : ℝ)) • ∑ i ∈ B, (gradHY i x v - gradHY i xPrev vPrev) + prevEst

/-- Definitional unfolding of `sarahGradYStep`. -/
theorem sarahGradYStep_def (gradHY : Fin n → Ex → Ey → Ey) (b p_k : ℕ) (B : Finset (Fin n))
    (x xPrev : Ex) (v vPrev : Ey) (prevEst : Ey) :
    sarahGradYStep gradHY b p_k B x xPrev v vPrev prevEst =
      if p_k = 0 then (1 / (n : ℝ)) • ∑ j : Fin n, gradHY j x v
      else (1 / (b : ℝ)) • ∑ i ∈ B, (gradHY i x v - gradHY i xPrev vPrev) + prevEst := by rfl

@[simp, grind =] theorem sarahGradYStep_zero (gradHY : Fin n → Ex → Ey → Ey) (b : ℕ)
    (B : Finset (Fin n)) (x xPrev : Ex) (v vPrev : Ey) (prevEst : Ey) :
    sarahGradYStep gradHY b 0 B x xPrev v vPrev prevEst =
      (n : ℝ)⁻¹ • ∑ j : Fin n, gradHY j x v := by simp [sarahGradYStep_def]

@[simp, grind =] theorem sarahGradYStep_of_ne_zero (gradHY : Fin n → Ex → Ey → Ey) (b : ℕ)
    {p_k : ℕ} (hp : p_k ≠ 0) (B : Finset (Fin n)) (x xPrev : Ex) (v vPrev : Ey) (prevEst : Ey) :
    sarahGradYStep gradHY b p_k B x xPrev v vPrev prevEst =
      (b : ℝ)⁻¹ • ∑ i ∈ B, (gradHY i x v - gradHY i xPrev vPrev) + prevEst := by
  simp [sarahGradYStep_def, hp]

end ConcreteEstimatorsY

/-- SAGA memory-table update rule: `φ_{k+1}^i = w` if `i ∈ B`, and `φ_k^i` otherwise. -/
def sagaUpdateTable {n : ℕ} {α : Type*} (B : Finset (Fin n)) (φ : Fin n → α) (w : α)
    (i : Fin n) : α := if i ∈ B then w else φ i

/-- Definitional unfolding of `sagaUpdateTable`. -/
theorem sagaUpdateTable_def {n : ℕ} {α : Type*} (B : Finset (Fin n)) (φ : Fin n → α) (w : α)
    (i : Fin n) : sagaUpdateTable B φ w i = if i ∈ B then w else φ i := by rfl

@[simp, grind =] theorem sagaUpdateTable_of_mem {n : ℕ} {α : Type*} {B : Finset (Fin n)}
    (φ : Fin n → α) (w : α) {i : Fin n} (hi : i ∈ B) : sagaUpdateTable B φ w i = w :=
  ite_eq_left hi

@[simp, grind =] theorem sagaUpdateTable_of_notMem {n : ℕ} {α : Type*} {B : Finset (Fin n)}
    (φ : Fin n → α) (w : α) {i : Fin n} (hi : i ∉ B) : sagaUpdateTable B φ w i = φ i :=
  ite_eq_right hi

/-! ### 2. Variance-Reduced Gradient Estimator Specification (Definition 3.4) -/

/-- Quadratic variance-tracking sum `Υ_k(ω) = ∑ i : Fin s, (v k i ω) ^ 2`. -/
def vUpsilon {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin s, (v k i ω) ^ 2

/-- Definitional unfolding of `vUpsilon`. -/
theorem vUpsilon_def {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) :
    vUpsilon s v k ω = ∑ i : Fin s, (v k i ω) ^ 2 := by rfl

/-- Linear variance-tracking sum `Γ_k(ω) = ∑ i : Fin s, v k i ω`. -/
def vGamma {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin s, v k i ω

/-- Definitional unfolding of `vGamma`. -/
theorem vGamma_def {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) :
    vGamma s v k ω = ∑ i : Fin s, v k i ω := by rfl

/-- Nonnegativity `0 ≤ vUpsilon s v k ω`. -/
theorem vUpsilon_nonneg {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ vUpsilon s v k ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity `0 ≤ vGamma s v k ω` when all `v k i ω ≥ 0`. -/
theorem vGamma_nonneg {Ω : Type*} (s : ℕ) {v : ℕ → Fin s → Ω → ℝ}
    (hv : ∀ k i ω, 0 ≤ v k i ω) (k : ℕ) (ω : Ω) :
    0 ≤ vGamma s v k ω := Finset.sum_nonneg fun i _ ↦ hv k i ω

/-- Deterministic Cauchy–Schwarz inequality `(Γ_k(ω)) ^ 2 ≤ s * Υ_k(ω)`. -/
theorem vGamma_sq_le {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (vGamma s v k ω) ^ 2 ≤ (s : ℝ) * vUpsilon s v k ω := by
  simpa [vGamma_def, vUpsilon_def] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s))) (f := fun i ↦ v k i ω))

/-- Deterministic square-root Cauchy–Schwarz bound `Γ_k(ω) ≤ √s * √(Υ_k(ω))`. -/
theorem vGamma_le_sqrt_mul_sqrt {Ω : Type*} (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) (ω : Ω) :
    vGamma s v k ω ≤ Real.sqrt s * Real.sqrt (vUpsilon s v k ω) := by
  calc vGamma s v k ω ≤ |vGamma s v k ω| := le_abs_self _
    _ = Real.sqrt ((vGamma s v k ω) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((s : ℝ) * vUpsilon s v k ω) := Real.sqrt_le_sqrt (vGamma_sq_le s v k ω)
    _ = Real.sqrt s * Real.sqrt (vUpsilon s v k ω) := Real.sqrt_mul (Nat.cast_nonneg s) _

/-- Abstract variance-reduced stochastic gradient estimator predicate (`(2.1)`, `(2.2)`, `(2.3)`,
and estimator convergence) along a sequence `z : ℕ → Ω → BlockSpace Ex Ey`. -/
structure IsVarianceReducedEstimator {n : ℕ} {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)
    (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (V₁ V₂ V_Υ ρ : ℝ) : Prop where
  /-- Nonnegativity `0 ≤ V₁`. -/
  V₁_nonneg : 0 ≤ V₁
  /-- Nonnegativity `0 ≤ V₂`. -/
  V₂_nonneg : 0 ≤ V₂
  /-- Nonnegativity `0 ≤ V_Υ`. -/
  V_Υ_nonneg : 0 ≤ V_Υ
  /-- Geometric decay rate `ρ ∈ (0, 1]`. -/
  ρ_mem : ρ ∈ Set.Ioc 0 1
  /-- Pointwise nonnegativity of the auxiliary random variables `v_k^i`. -/
  v_nonneg : ∀ k i ω, 0 ≤ v k i ω
  /-- Strong adaptedness of each component `k ↦ v k i` to `ℱ`. -/
  adapted_v : ∀ i, StronglyAdapted ℱ (fun k ω ↦ v k i ω)
  /-- `μ`-integrability of `(v_k^i)^2`. -/
  integrable_v_sq : ∀ k i, Integrable (fun ω ↦ (v k i ω) ^ 2) μ
  /-- `μ`-integrability of `v_k^i`. -/
  integrable_v : ∀ k i, Integrable (fun ω ↦ v k i ω) μ
  /-- `μ`-integrability of the joint squared gradient-estimation error at step `k`. -/
  integrable_err_sq : ∀ k, Integrable
    (fun ω ↦ ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2) μ
  /-- `μ`-integrability of the joint `L¹` gradient-estimation error at step `k`. -/
  integrable_err : ∀ k, Integrable
    (fun ω ↦ ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖) μ
  /-- `μ`-integrability of the squared step difference `‖z_{k+1} - z_k‖^2`. -/
  integrable_diff_sq : ∀ k, Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖ ^ 2) μ
  /-- `μ`-integrability of the step difference `‖z_{k+1} - z_k‖`. -/
  integrable_diff : ∀ k, Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖) μ
  /-- Conditional mean-squared error bound `(2.1)`. -/
  mse_bound : ∀ k,
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 | ℱ k]
      ≤ᵐ[μ] fun ω ↦ vUpsilon s v k ω +
        V₁ * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2)
  /-- Conditional `L¹` error bound `(2.2)`. -/
  l1_bound : ∀ k,
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ | ℱ k]
      ≤ᵐ[μ] fun ω ↦ vGamma s v k ω +
        V₂ * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖)
  /-- Conditional geometric decay `(2.3)` of `Υ_k`. -/
  geom_decay : ∀ k,
    μ[vUpsilon s v (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 - ρ) * vUpsilon s v k ω +
      V_Υ * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
        ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2)
  /-- Estimator convergence: if `𝔼 ‖z_k - z_{k-1}‖^2 → 0`, then `𝔼 Υ_k → 0` and `𝔼 Γ_k → 0`. -/
  estimator_conv :
    Tendsto (fun k : ℕ ↦
      ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ)
      atTop (𝓝 0) →
    Tendsto (fun k ↦ ∫ ω, vUpsilon s v k ω ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, vGamma s v k ω ∂μ) atTop (𝓝 0)

namespace IsVarianceReducedEstimator

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
  {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
  {s : ℕ} {v : ℕ → Fin s → Ω → ℝ} {V₁ V₂ V_Υ ρ : ℝ}

/-- Strong adaptedness of `vUpsilon s v` under `IsVarianceReducedEstimator`. -/
theorem adapted_vUpsilon
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) :
    StronglyAdapted ℱ (vUpsilon s v) := fun k ↦
  (show vUpsilon s v k = fun ω ↦ ∑ i : Fin s, (v k i ω) ^ 2 from rfl) ▸
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hvr.adapted_v i k).pow 2

/-- Strong adaptedness of `vGamma s v` under `IsVarianceReducedEstimator`. -/
theorem adapted_vGamma
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) :
    StronglyAdapted ℱ (vGamma s v) := fun k ↦
  (show vGamma s v k = fun ω ↦ ∑ i : Fin s, v k i ω from rfl) ▸
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hvr.adapted_v i k

/-- `μ`-integrability of `vUpsilon s v k` under `IsVarianceReducedEstimator`. -/
theorem integrable_vUpsilon
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    Integrable (vUpsilon s v k) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ hvr.integrable_v_sq k i

/-- `μ`-integrability of `vGamma s v k` under `IsVarianceReducedEstimator`. -/
theorem integrable_vGamma
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    Integrable (vGamma s v k) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ hvr.integrable_v k i

end IsVarianceReducedEstimator

/-! ### 3. Supermartingale Convergence Lemma (Lemma 3.1) -/

/-- **Supermartingale convergence**: if `X, Y : ℕ → Ω → ℝ` are strongly adapted, `μ`-almost
everywhere nonnegative processes on a finite measure space `(Ω, μ)` with `X k` integrable and
`μ[X (k + 1) | ℱ k] + Y k ≤ᵐ[μ] X k` for every `k : ℕ`, then `∑ k, Y k ω < ∞` holds `μ`-almost
everywhere and `X k ω` converges `μ`-almost everywhere to a finite nonnegative limit. -/
theorem supermartingale_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hY_adp : StronglyAdapted ℱ Y)
    (hX_int : ∀ k, Integrable (X k) μ)
    (hX_nonneg : ∀ k, 0 ≤ᵐ[μ] X k) (hY_nonneg : ∀ k, 0 ≤ᵐ[μ] Y k)
    (h_step : ∀ k, (fun ω ↦ μ[X (k + 1) | ℱ k] ω + Y k ω) ≤ᵐ[μ] X k) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ Y k ω)) ∧
      ∀ᵐ ω ∂μ, ∃ x_lim ≥ 0, Tendsto (fun k ↦ X k ω) atTop (𝓝 x_lim) := by
  have hrs : IsAlmostSupermartingale X 0 Y 0 ℱ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hX_adp, stronglyAdapted_zero ℝ ℱ, hY_adp, stronglyAdapted_zero ℝ ℱ,
      hX_int, hX_nonneg, fun _ ↦ EventuallyLE.rfl, hY_nonneg, fun _ ↦ EventuallyLE.rfl, fun k ↦ ?_⟩
    filter_upwards [h_step k] with ω hω
    simp only [Pi.zero_apply]; linarith
  exact hrs.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ summable_zero) (ae_of_all _ fun _ ↦ summable_zero)

/-- Bounded-process specialization of `supermartingale_convergence`: if `X, Y` are strongly adapted
nonnegative processes on a finite measure space with each `X k` bounded above by `B k` and
`μ[X (k + 1) | ℱ k] + Y k ≤ᵐ[μ] X k` for all `k`, then `∑ k, Y k ω < ∞` a.e. and `X k ω`
converges a.e. to a finite nonnegative limit. -/
theorem supermartingale_convergence_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hY_adp : StronglyAdapted ℱ Y)
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hX_bdd : ∀ k ω, X k ω ≤ B k)
    (hY_nonneg : ∀ k ω, 0 ≤ Y k ω)
    (h_step : ∀ k, (fun ω ↦ μ[X (k + 1) | ℱ k] ω + Y k ω) ≤ᵐ[μ] X k) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ Y k ω)) ∧
      ∀ᵐ ω ∂μ, ∃ x_lim ≥ 0, Tendsto (fun k ↦ X k ω) atTop (𝓝 x_lim) := by
  have hX_int : ∀ k, Integrable (X k) μ := fun k ↦
    Integrable.mono' (integrable_const (max (B k) 0))
      ((hX_adp k).mono (ℱ.le k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hX_nonneg k ω)]; exact (hX_bdd k ω).trans (le_max_left _ _))
  exact supermartingale_convergence hX_adp hY_adp hX_int
    (fun k ↦ ae_of_all _ (hX_nonneg k)) (fun k ↦ ae_of_all _ (hY_nonneg k)) h_step

/-! ### 4. Non-Degenerate Joint Benchmark Witness -/

section BenchmarkWitness

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def benchMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_benchMeasure : IsProbabilityMeasure benchMeasure := by
  constructor
  simp only [benchMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma strongConvex_half_norm_sq :
    StrongConvexOn Set.univ 1 (fun x : E1 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hasFDerivAt_half_norm_sq z).hasFDerivWithinAt)]
  intro x _ y _; simp only [innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, real_inner_comm]; linarith

private lemma quad_zero_min (u v : E1) :
    (1 / 2 : ℝ) * ‖(0 : E1)‖ ^ 2 + (⟪(0 : E1), v⟫ + (1 / 2 : ℝ) * ‖(0 : E1) - v‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (⟪u, v⟫ + (1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    inner_zero_left, zero_sub, norm_neg, zero_add]
  linarith [sq_nonneg ‖u‖]

private lemma hasFDerivAt_benchH (i : Fin 2) (z : BlockSpace E1 E1) :
    HasFDerivAt
      (fun w : BlockSpace E1 E1 ↦
        if i.val = 0 then (1 / 2 : ℝ) * ‖w.fst - w.snd‖ ^ 2 else (1 / 2 : ℝ) * ‖w.fst + w.snd‖ ^ 2)
      (InnerProductSpace.toDual ℝ (BlockSpace E1 E1)
        (mkBlock (if i.val = 0 then z.fst - z.snd else z.fst + z.snd)
          (if i.val = 0 then z.snd - z.fst else z.fst + z.snd))) z := by
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    have hdiff := (WithLp.fstL 2 ℝ E1 E1).hasFDerivAt.sub
      (WithLp.sndL 2 ℝ E1 E1).hasFDerivAt (x := z)
    refine ((hasFDerivAt_half_norm_sq (z.fst - z.snd)).comp z hdiff).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, toDual_apply_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, mkBlock_fst, mkBlock_snd]
    rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_sub_left]; ring
  · simp only [hi, ↓reduceIte]
    have hsum := (WithLp.fstL 2 ℝ E1 E1).hasFDerivAt.add
      (WithLp.sndL 2 ℝ E1 E1).hasFDerivAt (x := z)
    refine ((hasFDerivAt_half_norm_sq (z.fst + z.snd)).comp z hsum).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, toDual_apply_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, mkBlock_fst, mkBlock_snd]
    rw [inner_add_right, inner_add_left, inner_add_left]

private lemma norm_benchGrad_sub_le (i : Fin 2) (z₁ z₂ : BlockSpace E1 E1) :
    ‖mkBlock (if i.val = 0 then z₁.fst - z₁.snd else z₁.fst + z₁.snd)
        (if i.val = 0 then z₁.snd - z₁.fst else z₁.fst + z₁.snd) -
      mkBlock (if i.val = 0 then z₂.fst - z₂.snd else z₂.fst + z₂.snd)
        (if i.val = 0 then z₂.snd - z₂.fst else z₂.fst + z₂.snd)‖ ≤ 2 * ‖z₁ - z₂‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (norm_nonneg _))
  rw [norm_block_sub_sq, mul_pow]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, mkBlock_fst, mkBlock_snd]
    rw [show (z₁.fst - z₁.snd) - (z₂.fst - z₂.snd) =
          (z₁.fst - z₂.fst) - (z₁.snd - z₂.snd) by abel,
        show (z₁.snd - z₁.fst) - (z₂.snd - z₂.fst) =
          (z₁.snd - z₂.snd) - (z₁.fst - z₂.fst) by abel, norm_block_sub_sq]
    nlinarith [norm_sub_le (z₁.fst - z₂.fst) (z₁.snd - z₂.snd),
      norm_sub_le (z₁.snd - z₂.snd) (z₁.fst - z₂.fst),
      norm_nonneg ((z₁.fst - z₂.fst) - (z₁.snd - z₂.snd)),
      norm_nonneg ((z₁.snd - z₂.snd) - (z₁.fst - z₂.fst)),
      sq_nonneg (‖z₁.fst - z₂.fst‖ - ‖z₁.snd - z₂.snd‖)]
  · simp only [hi, ↓reduceIte, mkBlock_fst, mkBlock_snd]
    rw [show (z₁.fst + z₁.snd) - (z₂.fst + z₂.snd) =
          (z₁.fst - z₂.fst) + (z₁.snd - z₂.snd) by abel, norm_block_sub_sq]
    nlinarith [norm_add_le (z₁.fst - z₂.fst) (z₁.snd - z₂.snd),
      norm_nonneg ((z₁.fst - z₂.fst) + (z₁.snd - z₂.snd)),
      sq_nonneg (‖z₁.fst - z₂.fst‖ - ‖z₁.snd - z₂.snd‖)]

private noncomputable def benchStandingAssumptions : StandingAssumptions 2 E1 E1 :=
  { f := fun x ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ), g := fun y ↦ ((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ)
    hTerm := fun i x y ↦
      if i.val = 0 then (1 / 2 : ℝ) * ‖x - y‖ ^ 2 else (1 / 2 : ℝ) * ‖x + y‖ ^ 2
    gradHX := fun i x y ↦ if i.val = 0 then x - y else x + y
    gradHY := fun i x y ↦ if i.val = 0 then y - x else x + y
    ϕ₁ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, ϕ₂ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    gradPhi₁ := id, gradPhi₂ := id, phiLow := 0, θ₁ := 1, θ₂ := 1, η₁ := 1, η₂ := 1
    lipY := fun _ ↦ 1, lipX := fun _ ↦ 1, hn := by decide
    f_ne_bot := fun _ ↦ EReal.coe_ne_bot _, f_proper := ⟨0, EReal.coe_ne_top _⟩
    f_lsc := (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
    g_ne_bot := fun _ ↦ EReal.coe_ne_bot _, g_proper := ⟨0, EReal.coe_ne_top _⟩
    g_lsc := (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
    hasFDerivAt_hTerm := hasFDerivAt_benchH
    obj_bddBelow := fun z ↦ by
      rw [compositeObj_def, finiteSumCoupling_def, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hsum_nn : 0 ≤ ∑ i : Fin 2, (if i.val = 0 then (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2
          else (1 / 2 : ℝ) * ‖z.fst + z.snd‖ ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
      positivity
    lip_gradHX := fun i y x₁ x₂ ↦ by by_cases hi : i.val = 0 <;> simp [hi]
    lipY_nonneg := fun _ ↦ zero_le_one, lipX_nonneg := fun _ ↦ zero_le_one
    lip_gradHY := fun i x y₁ y₂ ↦ by
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, one_mul]; rw [show (x + y₁) - (x + y₂) = y₁ - y₂ by abel]
    lipOn_gradHTerm := fun _ _ _ _ ↦
      ⟨2, zero_lt_two, fun i z₁ _ z₂ _ ↦ norm_benchGrad_sub_le i z₁ z₂⟩
    θ₁_pos := zero_lt_one, θ₂_pos := zero_lt_one, η₁_nonneg := zero_le_one, η₂_nonneg := zero_le_one
    hasGradientAt_ϕ₁ := fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]; exact (hasFDerivAt_half_norm_sq x).congr_fderiv rfl
    hasGradientAt_ϕ₂ := fun y ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]; exact (hasFDerivAt_half_norm_sq y).congr_fderiv rfl
    strongConvex_ϕ₁ := strongConvex_half_norm_sq, strongConvex_ϕ₂ := strongConvex_half_norm_sq
    lip_gradPhi₁ := fun x₁ x₂ ↦ by simp, lip_gradPhi₂ := fun y₁ y₂ ↦ by simp }

private def benchSchedule : InertialSchedule :=
  { γ₁seq := 0, μ₁seq := 0, γ₂seq := 0, μ₂seq := 0, α₁seq := 0, β₁seq := 0, α₂seq := 0, β₂seq := 0
    γ₁ := 0, γ₂ := 0, α₁ := 0, α₂ := 0
    γ₁_nonneg := le_rfl, γ₂_nonneg := le_rfl, α₁_nonneg := le_rfl, α₂_nonneg := le_rfl
    γ₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, μ₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    γ₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, μ₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    α₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, β₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    α₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, β₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩ }

private lemma stronglyMeasurable_of_bool {α : Type} [TopologicalSpace α] (g : Bool → α) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] g :=
  ⟨fun _ ↦ ⟨g, fun _ ↦ trivial, Set.finite_range g⟩, fun _ ↦ tendsto_const_nhds⟩

/-- Non-degenerate joint benchmark witness on `n = 2`, `Ex = Ey = EuclideanSpace ℝ (Fin 1)`, and
the two-point fair-coin probability space `Bool`: instantiates `StandingAssumptions` with a
non-separable coupled finite-sum `H_i`, `θ₁ = θ₂ = 1 > 0`, `[IsProbabilityMeasure μ]`,
`Assumption41`, `IsSTiBPALMRun` from random non-stationary initial states (`z 0 true ≠ z 0 false`),
and `IsVarianceReducedEstimator` simultaneously. -/
theorem exists_nontrivial_standingAssumptions_and_run :
    ∃ (P : StandingAssumptions 2 (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (sched : InertialSchedule) (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (z : ℕ → Bool → BlockSpace (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (estX estY : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (v : ℕ → Fin 1 → Bool → ℝ),
      IsProbabilityMeasure μ ∧ P.θ₁ = 1 ∧ P.θ₂ = 1 ∧
      (∃ x y, P.hTerm 0 x y ≠ P.hTerm 1 x y) ∧ z 0 true ≠ z 0 false ∧
      Assumption41 P z 1 ∧ IsSTiBPALMRun P sched ℱ z estX estY ∧
      IsVarianceReducedEstimator P sched ℱ μ z estX estY 1 v 0 0 0 (1 / 2) := by
  let e₀ : E1 := EuclideanSpace.single 0 1
  let P := benchStandingAssumptions
  let sched := benchSchedule
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let xSeq : ℕ → Bool → E1 := fun k ω ↦ if k = 0 then (if ω then (1 : ℝ) else 2) • e₀ else 0
  let ySeq : ℕ → Bool → E1 := fun k ω ↦ if k = 0 then (if ω then (2 : ℝ) else 1) • e₀ else 0
  let z : ℕ → Bool → BlockSpace E1 E1 := fun k ω ↦ mkBlock (xSeq k ω) (ySeq k ω)
  let estX : ℕ → Bool → E1 := fun k ω ↦
    P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd
  let estY : ℕ → Bool → E1 := fun k ω ↦
    P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)
  let v : ℕ → Fin 1 → Bool → ℝ := fun _ _ _ ↦ 0
  have hfullHX : ∀ x y : E1, P.fullGradHX x y = x := fun x y ↦ by
    rw [StandingAssumptions.fullGradHX_def, Fin.sum_univ_two]
    simp only [P, benchStandingAssumptions, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    ext j; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hfullHY : ∀ x y : E1, P.fullGradHY x y = y := fun x y ↦ by
    rw [StandingAssumptions.fullGradHY_def, Fin.sum_univ_two]
    simp only [P, benchStandingAssumptions, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    ext j; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  refine ⟨P, sched, benchMeasure, ℱ, z, estX, estY, v, inferInstance, rfl, rfl, ?_, ?_,
    ⟨zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩⟩, ?_, ?_⟩
  · refine ⟨e₀, e₀, ?_⟩
    simp only [P, benchStandingAssumptions, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      sub_self, norm_zero]
    have he₀ : 0 < ‖e₀ + e₀‖ := norm_pos_iff.mpr fun h ↦ by
      have h0 := congr_arg (fun u : E1 ↦ u 0) h; simp [e₀] at h0
    have hsq : 0 < (1 / 2 : ℝ) * ‖e₀ + e₀‖ ^ 2 := by positivity
    linarith
  · intro heq; have hfst := congr_arg (fun w : BlockSpace E1 E1 ↦ w.fst 0) heq
    simp [z, xSeq, e₀] at hfst
  · refine ⟨fun _ ↦ stronglyMeasurable_of_bool _, fun _ ↦ stronglyMeasurable_of_bool _,
      fun _ ↦ stronglyMeasurable_of_bool _, fun _ _ ↦ EReal.coe_ne_top _,
      fun _ _ ↦ EReal.coe_ne_top _, fun k ω x _ ↦ ?_, fun k ω y _ ↦ ?_⟩
    · change stibpalmXObj P sched (fun m ↦ (z m ω).fst) (estX k ω) k (z (k + 1) ω).fst ≤
        stibpalmXObj P sched (fun m ↦ (z m ω).fst) (estX k ω) k x
      have hexX : extrapX sched (fun m ↦ (z m ω).fst) k = xSeq k ω := by
        simp [extrapX_def, sched, benchSchedule, z]
      have hestX : estX k ω = xSeq k ω := by dsimp [estX]; rw [hexX, hfullHX]
      have hx_succ : xSeq (k + 1) ω = 0 := by simp [xSeq]
      rw [stibpalmXObj_def, stibpalmXObj_def]
      simp only [P, benchStandingAssumptions, sched, benchSchedule, Pi.zero_apply, z, mkBlock_fst,
        hestX, hx_succ, zero_mul, add_zero, bregmanDivergence_half_norm_sq, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact quad_zero_min x (xSeq k ω)
    · change stibpalmYObj P sched (fun m ↦ (z m ω).snd) (estY k ω) k (z (k + 1) ω).snd ≤
        stibpalmYObj P sched (fun m ↦ (z m ω).snd) (estY k ω) k y
      have hexY : extrapY sched (fun m ↦ (z m ω).snd) k = ySeq k ω := by
        simp [extrapY_def, sched, benchSchedule, z]
      have hestY : estY k ω = ySeq k ω := by dsimp [estY]; rw [hexY, hfullHY]
      have hy_succ : ySeq (k + 1) ω = 0 := by simp [ySeq]
      rw [stibpalmYObj_def, stibpalmYObj_def]
      simp only [P, benchStandingAssumptions, sched, benchSchedule, Pi.zero_apply, z, mkBlock_snd,
        hestY, hy_succ, zero_mul, add_zero, bregmanDivergence_half_norm_sq, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact quad_zero_min y (ySeq k ω)
  · refine ⟨le_rfl, le_rfl, le_rfl, ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ le_rfl,
      fun _ _ ↦ stronglyMeasurable_of_bool _, fun _ _ ↦ Integrable.of_finite,
      fun _ _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite,
      fun _ ↦ ?_, fun _ ↦ ?_, fun k ↦ ?_, fun _ ↦ by simp [vUpsilon_def, vGamma_def, v]⟩
    · simp only [estX, estY, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, vUpsilon_def, v, Finset.sum_const_zero, zero_mul]
      rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
    · simp only [estX, estY, sub_self, norm_zero, add_zero, vGamma_def, v,
        Finset.sum_const_zero, zero_mul]
      rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
    · rw [show vUpsilon 1 v (k + 1) = 0 by ext; simp [vUpsilon_def, v], condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp [vUpsilon_def, v]

end BenchmarkWitness

end Papers.arxiv_2307_05287
