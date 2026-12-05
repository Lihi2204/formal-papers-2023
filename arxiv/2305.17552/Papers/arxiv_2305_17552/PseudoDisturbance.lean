module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import TauCeti.Probability.Distributions.Gaussian.MomentRecursion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Pseudo-Disturbance Signals and Linear-System Recovery

Formalization of the setting, discounted infinite-horizon LQR policy evaluation, and the three
classes of Pseudo-Disturbance (PD) signals with linear-system recovery guarantees from Ghai, Gupta,
Xia, Singh, and Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*), verified under
standard Lean axioms:

1. **Setting & Discounted LQR Policy Evaluation**: `nextState`, `linearPolicy`, `quadCost`,
   `lqrValueMatrix`, `lqrValueFun`, `lqrQFun`, symmetry, discounted Bellman–Lyapunov equations,
   and convergence of discounted expected quadratic cost under i.i.d. zero-mean background noise
   (`Sξ`) to `lqrValueFun P v₀` with `v₀ = (γ / (1 - γ)) * (P * Sξ).trace` (`v₀ = 0` when
   `Sξ = 0`).
2. **PD Class I (Value-Function Gradients)**: `pd1GradEstimator` and `pd1TDEstimator` under
   `n ~ multivariateGaussian 0 S` (`S.PosDef`), exact action gradient `∇_u (Q x · - c x ·)`, and
   unbiased recovery `𝔼[ŵ_t | x_t] = 2 γ Bᵀ P w_t` via Gaussian integration by parts.
3. **PD Class II (Vector Value Functions)**: `vectorValueMatrix`, `vectorValueFun`, `vectorQFun`,
   `pd2Signal`, invertibility of `1 - γ • Aπ`, closed form `L * (1 - γ • Aπ)⁻¹` for Schur-stable
   `Aπ` and `0 ≤ γ ≤ 1`, stochastic evaluation, `ŵ_t = γ L (1 - γ Aπ)⁻¹ w_t`, and rank/unit
   preservation for `γ ≠ 0`.
4. **PD Class III (Simulator Based)**: `pd3Signal`, bounded-error recovery `‖ŵ_t - w_t‖ ≤ δ`
   when `‖fSim x u - f x u‖ ≤ δ`, exact recovery when `fSim = f`, and `Fin 2` witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. Setting, Linear Baseline Policy, and Discounted LQR Policy Evaluation -/

section SettingAndLQR

/-- General discrete-time nonlinear state transition with additive disturbance `f x u + w`. -/
def nextState {dx du : ℕ} (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) →
    EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) (w : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) := f x u + w
/-- Definitional unfolding of `nextState`. -/
theorem nextState_def {dx du : ℕ} (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) →
    EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) (w : EuclideanSpace ℝ (Fin dx)) :
    nextState f x u w = f x u + w := rfl
/-- Evaluation lemma for `nextState`. -/
@[simp, grind =] lemma nextState_apply {dx du : ℕ} (f : EuclideanSpace ℝ (Fin dx) →
    EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) (w : EuclideanSpace ℝ (Fin dx)) :
    nextState f x u w = f x u + w := rfl
/-- Specialization of `nextState` to a linear plant equals `Optimization.ldsNextState`. -/
theorem ldsNextState_eq_nextState {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du))
    (w : EuclideanSpace ℝ (Fin dx)) : Optimization.ldsNextState plant x u w =
      nextState (fun y v ↦ Optimization.matMulVecEuc plant.A y +
        Optimization.matMulVecEuc plant.B v) x u w := rfl

/-- Linear state-feedback baseline policy `x ↦ -K x`. -/
noncomputable def linearPolicy {dx du : ℕ} (K : Matrix (Fin du) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin du) :=
  -Optimization.matMulVecEuc K x
/-- Definitional unfolding of `linearPolicy`. -/
theorem linearPolicy_def {dx du : ℕ} (K : Matrix (Fin du) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : linearPolicy K x = -Optimization.matMulVecEuc K x := rfl
/-- Pointwise evaluation of `linearPolicy`. -/
@[simp, grind =] lemma linearPolicy_apply {dx du : ℕ} (K : Matrix (Fin du) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : linearPolicy K x = -Optimization.matMulVecEuc K x := rfl

/-- Instantaneous quadratic stage cost `⟪x, Rx x⟫_ℝ + ⟪u, Ru u⟫_ℝ`. -/
noncomputable def quadCost {dx du : ℕ} (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ
/-- Definitional unfolding of `quadCost`. -/
theorem quadCost_def {dx du : ℕ} (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : quadCost Rx Ru x u =
      ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ := rfl
/-- Pointwise evaluation of `quadCost`. -/
@[simp, grind =] lemma quadCost_apply {dx du : ℕ} (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : quadCost Rx Ru x u =
      ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ := rfl
private lemma matMulVecEuc_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.matMulVecEuc M (-x) = -Optimization.matMulVecEuc M x := by
  simpa using Optimization.matMulVecEuc_smul M (-1) x
private lemma matMulVecEuc_add_left {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Optimization.matMulVecEuc (M + N) x =
      Optimization.matMulVecEuc M x + Optimization.matMulVecEuc N x := by
  ext i; simp [Optimization.matMulVecEuc_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
private lemma matMulVecEuc_sub_left {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Optimization.matMulVecEuc (M - N) x =
      Optimization.matMulVecEuc M x - Optimization.matMulVecEuc N x := by
  ext i; simp [Optimization.matMulVecEuc_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma matMulVecEuc_smul_left {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.matMulVecEuc (c • M) x = c • Optimization.matMulVecEuc M x := by
  ext i
  simp [Optimization.matMulVecEuc_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
private lemma matMulVecEuc_two_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Optimization.matMulVecEuc (2 • c • M) x i = 2 * c * Optimization.matMulVecEuc M x i := by
  simp [Optimization.matMulVecEuc_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul,
    Finset.mul_sum, mul_assoc]
private lemma inner_matMulVecEuc_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪y, Optimization.matMulVecEuc M x⟫_ℝ = ⟪Optimization.matMulVecEuc Mᵀ y, x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Optimization.matMulVecEuc_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma inner_matMulVecEuc_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Optimization.matMulVecEuc M x, y⟫_ℝ = ⟪x, Optimization.matMulVecEuc Mᵀ y⟫_ℝ := by
  rw [real_inner_comm, inner_matMulVecEuc_transpose, real_inner_comm]
private lemma inner_matMulVecEuc_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Optimization.matMulVecEuc M x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Optimization.matMulVecEuc_apply,
    dotProduct, Matrix.mulVec]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private lemma hasSum_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : ℕ → E} {a : E} (hf : HasSum f a)
    (φ : E →ₗ[ℝ] F) : HasSum (fun t ↦ φ (f t)) (φ a) := by
  simpa only [HasSum, Function.comp_def, map_sum] using
    (LinearMap.continuous_of_finiteDimensional φ).continuousAt.tendsto.comp hf
private lemma hasSum_congr' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f g : ℕ → E} {a : E} (hf : HasSum f a) (hfg : ∀ t, f t = g t) : HasSum g a :=
  funext hfg ▸ hf

/-- Quadratic stage cost under `u = -K x` equals `⟪x, (Rx + Kᵀ * Ru * K) x⟫_ℝ`. -/
theorem quadCost_linearPolicy {dx du : ℕ} (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (K : Matrix (Fin du) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : quadCost Rx Ru x (linearPolicy K x) =
      ⟪x, Optimization.matMulVecEuc (Rx + Kᵀ * Ru * K) x⟫_ℝ := by
  rw [quadCost_apply, linearPolicy_apply, matMulVecEuc_add_left, inner_add_right]
  congr 1; rw [Optimization.matMulVecEuc_mul, Optimization.matMulVecEuc_mul, matMulVecEuc_neg,
    inner_neg_left, inner_neg_right, neg_neg, inner_matMulVecEuc_left]

/-- Discounted infinite-horizon LQR policy evaluation matrix. -/
noncomputable def lqrValueMatrix {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (γ : ℝ) : Matrix (Fin dx) (Fin dx) ℝ :=
  Matrix.steinSeries (√γ • (plant.A - plant.B * K)) (Rx + Kᵀ * Ru * K)
/-- Definitional unfolding of `lqrValueMatrix`. -/
theorem lqrValueMatrix_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) (γ : ℝ) : lqrValueMatrix plant K Rx Ru γ =
      Matrix.steinSeries (√γ • (plant.A - plant.B * K)) (Rx + Kᵀ * Ru * K) := rfl

/-- Symmetry of `lqrValueMatrix` when `Rx`, `Ru` are symmetric and `√γ • (A - B K)` is Schur
stable. -/
theorem isSymm_lqrValueMatrix {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) {Rx : Matrix (Fin dx) (Fin dx) ℝ}
    {Ru : Matrix (Fin du) (Fin du) ℝ} {γ : ℝ}
    (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable)
    (hRx : Rx.IsSymm) (hRu : Ru.IsSymm) : (lqrValueMatrix plant K Rx Ru γ).IsSymm := by
  refine hSchur.isSymm_steinSeries (hRx.add ?_)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hRu.eq, Matrix.mul_assoc]
private lemma smul_sqrt_conj_pow {dx : ℕ} (Aπ M : Matrix (Fin dx) (Fin dx) ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (k : ℕ) :
    γ ^ k • ((Aπᵀ ^ k) * M * (Aπ ^ k)) = (((√γ • Aπ)ᵀ ^ k) * M * ((√γ • Aπ) ^ k)) := by
  have h2 : (√γ • Aπ)ᵀ ^ k = (√γ) ^ k • Aπᵀ ^ k := by rw [Matrix.transpose_smul, smul_pow]
  rw [smul_pow, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_pow,
    Real.mul_self_sqrt hγ]

/-- Discounted Bellman–Lyapunov equation `P = Rx + Kᵀ Ru K + γ (A - B K)ᵀ P (A - B K)`. -/
theorem lqrValueMatrix_bellman {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable) :
    lqrValueMatrix plant K Rx Ru γ = Rx + Kᵀ * Ru * K + γ • ((plant.A - plant.B * K)ᵀ *
      lqrValueMatrix plant K Rx Ru γ * (plant.A - plant.B * K)) := by
  have hstein := hSchur.steinLinearMap_steinSeries (Rx + Kᵀ * Ru * K)
  rw [Matrix.steinLinearMap_apply, ← lqrValueMatrix_def] at hstein
  have hconj := smul_sqrt_conj_pow (plant.A - plant.B * K) (lqrValueMatrix plant K Rx Ru γ) hγ 1
  simp only [pow_one] at hconj; rw [← hconj] at hstein; exact sub_eq_iff_eq_add.mp hstein

/-- Quadratic infinite-horizon LQR state value function `x ↦ ⟪x, P x⟫_ℝ + v₀`. -/
noncomputable def lqrValueFun {dx : ℕ} (P : Matrix (Fin dx) (Fin dx) ℝ) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ := ⟪x, Optimization.matMulVecEuc P x⟫_ℝ + v₀
/-- Definitional unfolding of `lqrValueFun`. -/
theorem lqrValueFun_def {dx : ℕ} (P : Matrix (Fin dx) (Fin dx) ℝ) (v₀ : ℝ) :
    lqrValueFun P v₀ = fun x ↦ ⟪x, Optimization.matMulVecEuc P x⟫_ℝ + v₀ := rfl
/-- Pointwise evaluation of `lqrValueFun`. -/
@[simp, grind =] lemma lqrValueFun_apply {dx : ℕ} (P : Matrix (Fin dx) (Fin dx) ℝ) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    lqrValueFun P v₀ x = ⟪x, Optimization.matMulVecEuc P x⟫_ℝ + v₀ := rfl

/-- Quadratic infinite-horizon LQR state-action Q-function. -/
noncomputable def lqrQFun {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    (P : Matrix (Fin dx) (Fin dx) ℝ) (γ q₀ : ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ +
    γ * ⟪Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u,
      Optimization.matMulVecEuc P
        (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u)⟫_ℝ + q₀
/-- Definitional unfolding of `lqrQFun`. -/
theorem lqrQFun_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    (P : Matrix (Fin dx) (Fin dx) ℝ) (γ q₀ : ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : lqrQFun plant Rx Ru P γ q₀ x u =
      ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ +
        γ * ⟪Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u,
          Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.A x +
            Optimization.matMulVecEuc plant.B u)⟫_ℝ + q₀ := rfl
/-- Pointwise evaluation of `lqrQFun`. -/
@[simp, grind =] lemma lqrQFun_apply {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    (P : Matrix (Fin dx) (Fin dx) ℝ) (γ q₀ : ℝ) (x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : lqrQFun plant Rx Ru P γ q₀ x u =
      ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ + ⟪u, Optimization.matMulVecEuc Ru u⟫_ℝ +
        γ * ⟪Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u,
          Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.A x +
            Optimization.matMulVecEuc plant.B u)⟫_ℝ + q₀ := rfl

/-- Bellman consistency `Q(x, -K x) = V(x)` for `lqrQFun` and `lqrValueFun`. -/
theorem lqrQFun_linearPolicy_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    lqrQFun plant Rx Ru (lqrValueMatrix plant K Rx Ru γ) γ v₀ x (linearPolicy K x) =
      lqrValueFun (lqrValueMatrix plant K Rx Ru γ) v₀ x := by
  set P := lqrValueMatrix plant K Rx Ru γ; set Aπ := plant.A - plant.B * K
  have hcl : Optimization.matMulVecEuc plant.A x +
      Optimization.matMulVecEuc plant.B (linearPolicy K x) = Optimization.matMulVecEuc Aπ x := by
    rw [linearPolicy_apply, matMulVecEuc_neg, ← Optimization.matMulVecEuc_mul,
      matMulVecEuc_sub_left, sub_eq_add_neg]
  have hquad : ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ +
      ⟪linearPolicy K x, Optimization.matMulVecEuc Ru (linearPolicy K x)⟫_ℝ =
      ⟪x, Optimization.matMulVecEuc (Rx + Kᵀ * Ru * K) x⟫_ℝ := by
    simpa [quadCost_apply] using quadCost_linearPolicy Rx Ru K x
  have hnext : γ * ⟪Optimization.matMulVecEuc Aπ x, Optimization.matMulVecEuc P
      (Optimization.matMulVecEuc Aπ x)⟫_ℝ =
      ⟪x, Optimization.matMulVecEuc (γ • (Aπᵀ * P * Aπ)) x⟫_ℝ := by
    rw [inner_matMulVecEuc_left, ← Optimization.matMulVecEuc_mul Aπᵀ P,
      ← Optimization.matMulVecEuc_mul (Aπᵀ * P) Aπ, ← real_inner_smul_right,
      ← matMulVecEuc_smul_left]
  rw [lqrQFun_apply, hcl, hquad, hnext, ← inner_add_right, ← matMulVecEuc_add_left,
    ← lqrValueMatrix_bellman plant K Rx Ru hγ hSchur]; rfl

/-- Closed-loop state trajectory under `linearPolicy K` and disturbance sequence `w`. -/
noncomputable def closedLoopTraj {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) : ℕ → EuclideanSpace ℝ (Fin dx)
  | 0 => x₀
  | t + 1 => Optimization.ldsNextState plant (closedLoopTraj plant K x₀ w t)
      (linearPolicy K (closedLoopTraj plant K x₀ w t)) (w t)

/-- At step `0`, `closedLoopTraj` equals `x₀`. -/
@[simp, grind =] lemma closedLoopTraj_zero {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) : closedLoopTraj plant K x₀ w 0 = x₀ := rfl

/-- One-step closed-loop transition `x_{t+1} = (A - B K) x_t + w_t`. -/
@[simp, grind =] lemma closedLoopTraj_succ {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : closedLoopTraj plant K x₀ w (t + 1) =
      Optimization.matMulVecEuc (plant.A - plant.B * K) (closedLoopTraj plant K x₀ w t) +
        w t := by
  rw [closedLoopTraj, Optimization.ldsNextState_def, linearPolicy_apply, matMulVecEuc_neg,
    ← Optimization.matMulVecEuc_mul, matMulVecEuc_sub_left, sub_eq_add_neg]
private lemma euc_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
private lemma memLp_finsetSum {ι Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 Pprob) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 Pprob := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integrable_euc_of_memLp_coord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pprob : Measure Ω} [IsProbabilityMeasure Pprob] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 Pprob) : Integrable X Pprob := by
  rw [show X = fun ω ↦ ∑ i : Fin n, (X ω i) • PiLp.single 2 i (1 : ℝ) from by
    ext ω j; rw [euc_sum_apply, Finset.sum_eq_single j] <;> simp_all]
  exact integrable_finsetSum Finset.univ fun i _ ↦ ((hX i).integrable one_le_two).smul_const _
private lemma memLp_closedLoopTraj {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω} [IsFiniteMeasure Pprob]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx)}
    (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob) (t : ℕ) (i : Fin dx) :
    MemLp (fun ω ↦ closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t i) 2 Pprob := by
  induction t generalizing i with
  | zero => exact memLp_const (x₀ i)
  | succ t ih =>
    rw [show (fun ω ↦ closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) (t + 1) i) = fun ω ↦
      (∑ k : Fin dx, (plant.A - plant.B * K) i k * closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t k) +
        ξ t ω i from by ext ω; simp [closedLoopTraj_succ, Optimization.matMulVecEuc_apply]]
    exact (memLp_finsetSum Finset.univ _ fun k _ ↦ (ih k).const_mul _).add (hmemLp t i)
private lemma closedLoopTraj_ortho {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω} [IsProbabilityMeasure Pprob]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} (hiid : iIndepFun ξ Pprob)
    (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (t : ℕ) : ∀ s ≥ t, ∀ i j,
      ∫ ω, closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t i * ξ s ω j ∂Pprob = 0 := by
  have hξ_mean_coord : ∀ s j, ∫ ω, ξ s ω j ∂Pprob = 0 := fun s j ↦ by
    simpa [hmean s] using (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (integrable_euc_of_memLp_coord (hmemLp s))
  induction t with
  | zero => intro s _ i j; simp [integral_const_mul, hξ_mean_coord s j]
  | succ t ih =>
    intro s hs i j; set Aπ := plant.A - plant.B * K
    have hx_mem := memLp_closedLoopTraj plant K x₀ hmemLp t
    have hpt : (fun ω ↦ closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) (t + 1) i * ξ s ω j) =
        fun ω ↦ (∑ k : Fin dx,
          Aπ i k * (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t k * ξ s ω j)) +
          ξ t ω i * ξ s ω j := by
      ext ω; simp only [closedLoopTraj_succ, PiLp.add_apply, Optimization.matMulVecEuc_apply, Aπ]
      rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint1 : Integrable (fun ω ↦ ∑ k : Fin dx,
        Aπ i k * (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t k * ξ s ω j)) Pprob :=
      integrable_finsetSum Finset.univ fun k _ ↦
        by simpa only [Pi.mul_apply] using ((hx_mem k).integrable_mul (hmemLp s j)).const_mul _
    have hint2 : Integrable (fun ω ↦ ξ t ω i * ξ s ω j) Pprob := by
      change Integrable ((fun ω ↦ ξ t ω i) * (fun ω ↦ ξ s ω j)) Pprob
      exact (hmemLp t i).integrable_mul (hmemLp s j)
    have hterm1 : (∑ k : Fin dx, ∫ ω,
        Aπ i k * (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t k * ξ s ω j) ∂Pprob) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_const_mul, ih s (Nat.le_of_succ_le hs) k j, mul_zero]
    have hmul : (∫ ω, ξ t ω i * ξ s ω j ∂Pprob) =
        (∫ ω, ξ t ω i ∂Pprob) * ∫ ω, ξ s ω j ∂Pprob :=
      ((hiid.indepFun (show t ≠ s by omega)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).integral_mul_eq_mul_integral
        ((hmemLp t i).integrable one_le_two).aestronglyMeasurable
        ((hmemLp s j).integrable one_le_two).aestronglyMeasurable
    rw [hpt, integral_add hint1 hint2, integral_finsetSum Finset.univ fun k _ ↦
      by simpa only [Pi.mul_apply] using ((hx_mem k).integrable_mul (hmemLp s j)).const_mul _,
      hterm1, hmul, hξ_mean_coord t i, zero_mul, add_zero]
private lemma integrable_doubleSum {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace Ω] {Pprob : Measure Ω} (C : ι₁ → ι₂ → ℝ) (X : ι₁ → Ω → ℝ)
    (Y : ι₂ → Ω → ℝ) (hX : ∀ a, MemLp (X a) 2 Pprob) (hY : ∀ b, MemLp (Y b) 2 Pprob) :
    Integrable (fun ω ↦ ∑ a : ι₁, ∑ b : ι₂, C a b * (X a ω * Y b ω)) Pprob :=
  integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    by simpa only [Pi.mul_apply] using ((hX a).integrable_mul (hY b)).const_mul (C a b)
private lemma integral_doubleSum_zero {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace Ω] {Pprob : Measure Ω} (C : ι₁ → ι₂ → ℝ) (X : ι₁ → Ω → ℝ)
    (Y : ι₂ → Ω → ℝ) (hX : ∀ a, MemLp (X a) 2 Pprob) (hY : ∀ b, MemLp (Y b) 2 Pprob)
    (hortho : ∀ a b, ∫ ω, X a ω * Y b ω ∂Pprob = 0) :
    (∫ ω, ∑ a : ι₁, ∑ b : ι₂, C a b * (X a ω * Y b ω) ∂Pprob) = 0 := by
  have hint_ab : ∀ a b, Integrable (fun ω ↦ C a b * (X a ω * Y b ω)) Pprob := fun a b ↦ by
    simpa only [Pi.mul_apply] using ((hX a).integrable_mul (hY b)).const_mul (C a b)
  rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    hint_ab a b]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
  exact Finset.sum_eq_zero fun b _ ↦ by rw [integral_const_mul, hortho a b, mul_zero]
private lemma integral_quadForm_closedLoopTraj_succ {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin dx)) {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] (Sξ : Matrix (Fin dx) (Fin dx) ℝ)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} (hiid : iIndepFun ξ Pprob)
    (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (hcov : ∀ t, vecCov Pprob (fun ω i ↦ ξ t ω i) = Sξ)
    (M : Matrix (Fin dx) (Fin dx) ℝ) (t : ℕ) :
    let x := fun r ω ↦ closedLoopTraj plant K x₀ (fun u ↦ ξ u ω) r
    ∫ ω, ⟪x (t + 1) ω, Optimization.matMulVecEuc M (x (t + 1) ω)⟫_ℝ ∂Pprob =
      ∫ ω, ⟪x t ω, Optimization.matMulVecEuc
        ((plant.A - plant.B * K)ᵀ * M * (plant.A - plant.B * K)) (x t ω)⟫_ℝ ∂Pprob +
        (M * Sξ).trace := by
  intro x; have hx_mem := memLp_closedLoopTraj plant K x₀ hmemLp t
  have hx_ortho := closedLoopTraj_ortho plant K x₀ hiid hmemLp hmean t
  set Aπ := plant.A - plant.B * K
  have hbilin : ∀ (N : Matrix (Fin dx) (Fin dx) ℝ) (u v : EuclideanSpace ℝ (Fin dx)),
      ⟪u, Optimization.matMulVecEuc N v⟫_ℝ = ∑ a : Fin dx, ∑ b : Fin dx, N a b * (v b * u a) :=
    fun N u v ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Optimization.matMulVecEuc_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hexpand : ∀ ω, ⟪x (t + 1) ω, Optimization.matMulVecEuc M (x (t + 1) ω)⟫_ℝ =
      ⟪x t ω, Optimization.matMulVecEuc (Aπᵀ * M * Aπ) (x t ω)⟫_ℝ +
        (∑ a : Fin dx, ∑ b : Fin dx, (M * Aπ) a b * (ξ t ω a * x t ω b)) +
        (∑ a : Fin dx, ∑ b : Fin dx, (Aπᵀ * M) a b * (x t ω a * ξ t ω b)) +
        ⟪ξ t ω, Optimization.matMulVecEuc M (ξ t ω)⟫_ℝ := fun ω ↦ by
    set y := closedLoopTraj plant K x₀ (fun u ↦ ξ u ω) t
    change ⟪closedLoopTraj plant K x₀ (fun u ↦ ξ u ω) (t + 1),
      Optimization.matMulVecEuc M (closedLoopTraj plant K x₀ (fun u ↦ ξ u ω) (t + 1))⟫_ℝ = _
    rw [closedLoopTraj_succ, Optimization.matMulVecEuc_add, inner_add_left, inner_add_right,
      inner_add_right,
      show ⟪Optimization.matMulVecEuc Aπ y,
          Optimization.matMulVecEuc M (Optimization.matMulVecEuc Aπ y)⟫_ℝ =
          ⟪y, Optimization.matMulVecEuc (Aπᵀ * M * Aπ) y⟫_ℝ from by
        rw [inner_matMulVecEuc_left, ← Optimization.matMulVecEuc_mul Aπᵀ M,
          ← Optimization.matMulVecEuc_mul (Aπᵀ * M) Aπ],
      show ⟪ξ t ω, Optimization.matMulVecEuc M (Optimization.matMulVecEuc Aπ y)⟫_ℝ =
          ∑ a : Fin dx, ∑ b : Fin dx, (M * Aπ) a b * (ξ t ω a * y b) from by
        rw [← Optimization.matMulVecEuc_mul, hbilin]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
      show ⟪Optimization.matMulVecEuc Aπ y, Optimization.matMulVecEuc M (ξ t ω)⟫_ℝ =
          ∑ a : Fin dx, ∑ b : Fin dx, (Aπᵀ * M) a b * (y a * ξ t ω b) from by
        rw [inner_matMulVecEuc_left, ← Optimization.matMulVecEuc_mul, hbilin]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
    ring
  have hint_quad : ∀ (N : Matrix (Fin dx) (Fin dx) ℝ)
      {Y : Ω → EuclideanSpace ℝ (Fin dx)} (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 Pprob),
      Integrable (fun ω ↦ ⟪Y ω, Optimization.matMulVecEuc N (Y ω)⟫_ℝ) Pprob := fun N Y hY ↦ by
    simp_rw [hbilin N]; exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        by simpa only [Pi.mul_apply] using ((hY b).integrable_mul (hY a)).const_mul (N a b)
  have hint_c1 : Integrable (fun ω ↦ ∑ a : Fin dx, ∑ b : Fin dx,
      (M * Aπ) a b * (ξ t ω a * x t ω b)) Pprob :=
    integrable_doubleSum (M * Aπ) (fun a ω ↦ ξ t ω a) (fun b ω ↦ x t ω b) (hmemLp t) hx_mem
  have hint_c2 : Integrable (fun ω ↦ ∑ a : Fin dx, ∑ b : Fin dx,
      (Aπᵀ * M) a b * (x t ω a * ξ t ω b)) Pprob :=
    integrable_doubleSum (Aπᵀ * M) (fun a ω ↦ x t ω a) (fun b ω ↦ ξ t ω b) hx_mem (hmemLp t)
  have hint12 : Integrable (fun ω ↦ ⟪x t ω, Optimization.matMulVecEuc (Aπᵀ * M * Aπ) (x t ω)⟫_ℝ +
      ∑ a : Fin dx, ∑ b : Fin dx, (M * Aπ) a b * (ξ t ω a * x t ω b)) Pprob :=
    (hint_quad (Aπᵀ * M * Aπ) hx_mem).add hint_c1
  have hint123 : Integrable (fun ω ↦ (⟪x t ω, Optimization.matMulVecEuc (Aπᵀ * M * Aπ) (x t ω)⟫_ℝ +
      ∑ a : Fin dx, ∑ b : Fin dx, (M * Aπ) a b * (ξ t ω a * x t ω b)) +
      ∑ a : Fin dx, ∑ b : Fin dx, (Aπᵀ * M) a b * (x t ω a * ξ t ω b)) Pprob :=
    hint12.add hint_c2
  have hc1_zero : (∫ ω, ∑ a : Fin dx, ∑ b : Fin dx,
      (M * Aπ) a b * (ξ t ω a * x t ω b) ∂Pprob) = 0 :=
    integral_doubleSum_zero _ (fun a ω ↦ ξ t ω a) (fun b ω ↦ x t ω b) (hmemLp t) hx_mem
      fun a b ↦ by simpa only [mul_comm] using hx_ortho t le_rfl b a
  have hc2_zero : (∫ ω, ∑ a : Fin dx, ∑ b : Fin dx,
      (Aπᵀ * M) a b * (x t ω a * ξ t ω b) ∂Pprob) = 0 :=
    integral_doubleSum_zero _ (fun a ω ↦ x t ω a) (fun b ω ↦ ξ t ω b) hx_mem (hmemLp t)
      fun a b ↦ hx_ortho t le_rfl a b
  have h4_trace : (∫ ω, ⟪ξ t ω, Optimization.matMulVecEuc M (ξ t ω)⟫_ℝ ∂Pprob) =
      (M * Sξ).trace := by
    simp_rw [inner_matMulVecEuc_eq_dotProduct]
    rw [integral_dotProduct_mulVec_eq_trace_vecSecondMoment M (hmemLp t),
      vecSecondMoment_eq_secondMomentMatrix (hmemLp t), hcov t,
      show vecMean Pprob (fun ω i ↦ ξ t ω i) = 0 from by
        ext i; rw [vecMean_apply]
        simpa [hmean t] using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (integrable_euc_of_memLp_coord (hmemLp t))]
    simp [secondMomentMatrix_def]
  simp_rw [hexpand]
  rw [integral_add hint123 (hint_quad M (hmemLp t)), integral_add hint12 hint_c2,
    integral_add (hint_quad (Aπᵀ * M * Aπ) hx_mem) hint_c1, hc1_zero, hc2_zero, h4_trace,
    add_zero, add_zero]
private lemma integral_quadForm_closedLoopTraj_eq {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin dx)) {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] (Sξ : Matrix (Fin dx) (Fin dx) ℝ)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} (hiid : iIndepFun ξ Pprob)
    (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (hcov : ∀ t, vecCov Pprob (fun ω i ↦ ξ t ω i) = Sξ)
    (t : ℕ) : ∀ M : Matrix (Fin dx) (Fin dx) ℝ,
      let x := fun r ω ↦ closedLoopTraj plant K x₀ (fun u ↦ ξ u ω) r
      let Aπ := plant.A - plant.B * K
      ∫ ω, ⟪x t ω, Optimization.matMulVecEuc M (x t ω)⟫_ℝ ∂Pprob =
        ⟪x₀, Optimization.matMulVecEuc ((Aπᵀ ^ t) * M * (Aπ ^ t)) x₀⟫_ℝ +
          ∑ j ∈ Finset.range t, (((Aπᵀ ^ j) * M * (Aπ ^ j)) * Sξ).trace := by
  induction t with
  | zero => intro M x Aπ; simp [x]
  | succ t ih =>
    intro M x Aπ
    rw [integral_quadForm_closedLoopTraj_succ plant K x₀ Sξ hiid hmemLp hmean hcov M t,
      ih (Aπᵀ * M * Aπ), Finset.sum_range_succ']
    have hpow : ∀ k : ℕ, (Aπᵀ ^ k) * (Aπᵀ * M * Aπ) * (Aπ ^ k) =
        (Aπᵀ ^ (k + 1)) * M * (Aπ ^ (k + 1)) := fun k ↦ by
      rw [pow_succ Aπᵀ k, pow_succ' Aπ k]; simp only [Matrix.mul_assoc]
    rw [hpow t, Finset.sum_congr rfl fun j _ ↦ by rw [hpow j]]
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]; ring

/-- Infinite-horizon discounted LQR policy evaluation (`HasSum` form). -/
theorem hasSum_gamma_mul_integral_quadCost {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable)
    {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω} [IsProbabilityMeasure Pprob]
    (Sξ : Matrix (Fin dx) (Fin dx) ℝ) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx))
    (hiid : iIndepFun ξ Pprob) (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (hcov : ∀ t, vecCov Pprob (fun ω i ↦ ξ t ω i) = Sξ)
    (x₀ : EuclideanSpace ℝ (Fin dx)) :
    let P := lqrValueMatrix plant K Rx Ru γ
    let v₀ := (γ / (1 - γ)) * (P * Sξ).trace
    HasSum (fun t : ℕ ↦ γ ^ t * ∫ ω,
      quadCost Rx Ru (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)
        (linearPolicy K (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)) ∂Pprob)
      (lqrValueFun P v₀ x₀) := by
  intro P v₀; set Aπ := plant.A - plant.B * K; set B := √γ • Aπ; set Q := Rx + Kᵀ * Ru * K
  have hstein : HasSum (fun k : ℕ ↦ (Bᵀ ^ k) * Q * (B ^ k)) P := hSchur.hasSum_steinSeries Q
  let φ₁ : Matrix (Fin dx) (Fin dx) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪x₀, Optimization.matMulVecEuc M x₀⟫_ℝ
      map_add' := fun M N ↦ by rw [matMulVecEuc_add_left, inner_add_right]
      map_smul' := fun c M ↦ by rw [matMulVecEuc_smul_left, real_inner_smul_right]; rfl }
  have hsum₁ : HasSum (fun t : ℕ ↦ ⟪x₀, Optimization.matMulVecEuc
      (γ ^ t • ((Aπᵀ ^ t) * Q * (Aπ ^ t))) x₀⟫_ℝ) ⟪x₀, Optimization.matMulVecEuc P x₀⟫_ℝ :=
    hasSum_congr' (hasSum_linearMap hstein φ₁) fun t ↦ by
      change ⟪x₀, Optimization.matMulVecEuc (Bᵀ ^ t * Q * B ^ t) x₀⟫_ℝ = _
      dsimp only [B]; rw [smul_sqrt_conj_pow Aπ Q hγ0 t]
  let a : ℕ → ℝ := fun j ↦ (((Bᵀ ^ j) * Q * (B ^ j)) * Sξ).trace
  let φ₂ : Matrix (Fin dx) (Fin dx) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M * Sξ).trace
      map_add' := fun M N ↦ by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl }
  have ha_sum : HasSum a ((P * Sξ).trace) := hasSum_linearMap hstein φ₂
  let b : ℕ → ℝ := fun k ↦ γ * γ ^ k
  have hb_sum : HasSum b (γ / (1 - γ)) := by
    simpa [b, div_eq_mul_inv] using (hasSum_geometric_of_lt_one hγ0 hγ1).mul_left γ
  have hb_norm : Summable (fun k ↦ ‖b k‖) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left γ |>.congr fun k ↦ by
      simp [b, Real.norm_of_nonneg (mul_nonneg hγ0 (pow_nonneg hγ0 k))]
  have ha_norm : Summable (fun j ↦ ‖a j‖) := by
    simpa only [Real.norm_eq_abs] using ha_sum.summable.abs
  have hconv : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), b (m - j) * a j) v₀ := by
    have h := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
    rw [ha_sum.tsum_eq, hb_sum.tsum_eq, mul_comm] at h
    exact hasSum_congr' h fun m ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (a j) (b (m - j))
  let g₂ : ℕ → ℝ := fun t ↦ γ ^ t * ∑ j ∈ Finset.range t, (((Aπᵀ ^ j) * Q * (Aπ ^ j)) * Sξ).trace
  have hg₂_succ : ∀ m : ℕ, g₂ (m + 1) = ∑ j ∈ Finset.range (m + 1), b (m - j) * a j := fun m ↦ by
    simp only [g₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : γ ^ (m + 1) = (γ * γ ^ (m - j)) * γ ^ j := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have htr : γ ^ j * (((Aπᵀ ^ j) * Q * (Aπ ^ j)) * Sξ).trace = a j := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, smul_sqrt_conj_pow Aπ Q hγ0 j]
    rw [hpow, mul_assoc, htr]
  have hsum₂ : HasSum g₂ v₀ := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show g₂ 0 = 0 from by simp [g₂], sub_zero]
    exact hasSum_congr' hconv fun m ↦ (hg₂_succ m).symm
  have hterm : ∀ t : ℕ, γ ^ t * ∫ ω, quadCost Rx Ru (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)
        (linearPolicy K (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)) ∂Pprob =
      ⟪x₀, Optimization.matMulVecEuc (γ ^ t • ((Aπᵀ ^ t) * Q * (Aπ ^ t))) x₀⟫_ℝ + g₂ t := fun t ↦ by
    simp_rw [quadCost_linearPolicy]
    rw [integral_quadForm_closedLoopTraj_eq plant K x₀ Sξ hiid hmemLp hmean hcov t Q,
      mul_add, matMulVecEuc_smul_left, real_inner_smul_right]
  exact hasSum_congr' (hsum₁.add hsum₂) fun t ↦ (hterm t).symm

/-- Infinite-horizon discounted LQR policy evaluation (`tsum` form). -/
theorem tsum_gamma_mul_integral_quadCost_eq_lqrValueFun {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable)
    {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω} [IsProbabilityMeasure Pprob]
    (Sξ : Matrix (Fin dx) (Fin dx) ℝ) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx))
    (hiid : iIndepFun ξ Pprob) (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (hcov : ∀ t, vecCov Pprob (fun ω i ↦ ξ t ω i) = Sξ)
    (x₀ : EuclideanSpace ℝ (Fin dx)) :
    let P := lqrValueMatrix plant K Rx Ru γ
    let v₀ := (γ / (1 - γ)) * (P * Sξ).trace
    (∑' t : ℕ, γ ^ t * ∫ ω, quadCost Rx Ru (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)
      (linearPolicy K (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)) ∂Pprob) =
      lqrValueFun P v₀ x₀ :=
  (hasSum_gamma_mul_integral_quadCost plant K Rx Ru hγ0 hγ1 hSchur Sξ ξ hiid hmemLp hmean hcov
    x₀).tsum_eq

/-- Noiseless infinite-horizon discounted LQR policy evaluation (`Sξ = 0`). -/
theorem tsum_gamma_mul_quadCost_noiseless_eq_lqrValueFun {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable)
    (x₀ : EuclideanSpace ℝ (Fin dx)) :
    (∑' t : ℕ, γ ^ t * quadCost Rx Ru (closedLoopTraj plant K x₀ 0 t)
      (linearPolicy K (closedLoopTraj plant K x₀ 0 t))) =
      lqrValueFun (lqrValueMatrix plant K Rx Ru γ) 0 x₀ := by
  set P := lqrValueMatrix plant K Rx Ru γ; set Aπ := plant.A - plant.B * K
  set Q := Rx + Kᵀ * Ru * K
  have htraj : ∀ t : ℕ, closedLoopTraj plant K x₀ 0 t = Optimization.matMulVecEuc (Aπ ^ t) x₀ := by
    intro t; induction t with
    | zero => simp [Aπ]
    | succ t ih => rw [closedLoopTraj_succ, ih, Pi.zero_apply, add_zero,
        ← Optimization.matMulVecEuc_mul, ← pow_succ']
  let φ : Matrix (Fin dx) (Fin dx) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪x₀, Optimization.matMulVecEuc M x₀⟫_ℝ
      map_add' := fun M N ↦ by rw [matMulVecEuc_add_left, inner_add_right]
      map_smul' := fun c M ↦ by rw [matMulVecEuc_smul_left, real_inner_smul_right]; rfl }
  have hsum : HasSum (fun t : ℕ ↦ ⟪x₀, Optimization.matMulVecEuc
      (γ ^ t • ((Aπᵀ ^ t) * Q * (Aπ ^ t))) x₀⟫_ℝ) ⟪x₀, Optimization.matMulVecEuc P x₀⟫_ℝ :=
    hasSum_congr' (hasSum_linearMap (hSchur.hasSum_steinSeries Q) φ) fun t ↦ by
      change ⟪x₀, Optimization.matMulVecEuc ((√γ • Aπ)ᵀ ^ t * Q * (√γ • Aπ) ^ t) x₀⟫_ℝ = _
      rw [smul_sqrt_conj_pow Aπ Q hγ0 t]
  have hpt : ∀ t : ℕ, γ ^ t * quadCost Rx Ru (closedLoopTraj plant K x₀ 0 t)
        (linearPolicy K (closedLoopTraj plant K x₀ 0 t)) =
      ⟪x₀, Optimization.matMulVecEuc (γ ^ t • ((Aπᵀ ^ t) * Q * (Aπ ^ t))) x₀⟫_ℝ := fun t ↦ by
    dsimp only [Q]
    rw [quadCost_linearPolicy, htraj t, inner_matMulVecEuc_left, Matrix.transpose_pow Aπ t,
      ← Optimization.matMulVecEuc_mul (Aπᵀ ^ t) (Rx + Kᵀ * Ru * K),
      ← Optimization.matMulVecEuc_mul ((Aπᵀ ^ t) * (Rx + Kᵀ * Ru * K)) (Aπ ^ t) x₀,
      ← real_inner_smul_right, ← matMulVecEuc_smul_left]
  simpa only [lqrValueFun_apply, add_zero] using (hasSum_congr' hsum fun t ↦ (hpt t).symm).tsum_eq

end SettingAndLQR

/-! ### 2. PD Class I: Value-Function Gradients -/

section PD1

/-- First PD Class I zeroth-order gradient estimator
`(γ * V x_next) • Sinv n - gradient (fun u' ↦ Q x u' - c x u') u`. -/
noncomputable def pd1GradEstimator {dx du : ℕ} (γ : ℝ) (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  (γ * V x_next) • Optimization.matMulVecEuc Sinv n - gradient (fun u' ↦ Q x u' - c x u') u
/-- Definitional unfolding of `pd1GradEstimator`. -/
theorem pd1GradEstimator_def {dx du : ℕ} (γ : ℝ) (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : pd1GradEstimator γ V Q c Sinv x_next x u n =
      (γ * V x_next) • Optimization.matMulVecEuc Sinv n -
        gradient (fun u' ↦ Q x u' - c x u') u := rfl
/-- Pointwise evaluation of `pd1GradEstimator`. -/
@[simp, grind =] lemma pd1GradEstimator_apply {dx du : ℕ} (γ : ℝ)
    (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : pd1GradEstimator γ V Q c Sinv x_next x u n =
      (γ * V x_next) • Optimization.matMulVecEuc Sinv n -
        gradient (fun u' ↦ Q x u' - c x u') u := rfl

/-- Second PD Class I temporal-difference estimator `(c x u + γ * V x_next - Q x u) • Sinv n`. -/
noncomputable def pd1TDEstimator {dx du : ℕ} (γ : ℝ) (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  (c x u + γ * V x_next - Q x u) • Optimization.matMulVecEuc Sinv n
/-- Definitional unfolding of `pd1TDEstimator`. -/
theorem pd1TDEstimator_def {dx du : ℕ} (γ : ℝ) (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : pd1TDEstimator γ V Q c Sinv x_next x u n =
      (c x u + γ * V x_next - Q x u) • Optimization.matMulVecEuc Sinv n := rfl
/-- Pointwise evaluation of `pd1TDEstimator`. -/
@[simp, grind =] lemma pd1TDEstimator_apply {dx du : ℕ} (γ : ℝ)
    (V : EuclideanSpace ℝ (Fin dx) → ℝ)
    (Q c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (Sinv : Matrix (Fin du) (Fin du) ℝ) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u n : EuclideanSpace ℝ (Fin du)) : pd1TDEstimator γ V Q c Sinv x_next x u n =
      (c x u + γ * V x_next - Q x u) • Optimization.matMulVecEuc Sinv n := rfl
private noncomputable def matMulVecEucCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := Optimization.matMulVecEuc M
      map_add' := Optimization.matMulVecEuc_add M
      map_smul' := fun c x ↦ Optimization.matMulVecEuc_smul M c x }

@[simp] private lemma matMulVecEucCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matMulVecEucCLM M x = Optimization.matMulVecEuc M x := rfl

/-- Exact action gradient `∇_u (Q(x, u) - c(x, u)) = 2 γ Bᵀ P (A x + B u)` for symmetric `P`. -/
theorem gradient_lqrQFun_sub_quadCost {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Rx : Matrix (Fin dx) (Fin dx) ℝ) (Ru : Matrix (Fin du) (Fin du) ℝ)
    {P : Matrix (Fin dx) (Fin dx) ℝ} (hP : P.IsSymm) (γ q₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    gradient (fun u' ↦ lqrQFun plant Rx Ru P γ q₀ x u' - quadCost Rx Ru x u') u =
      Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P))
        (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u) := by
  have hfun : (fun u' ↦ lqrQFun plant Rx Ru P γ q₀ x u' - quadCost Rx Ru x u') =
      fun u' ↦ γ * ⟪Optimization.matMulVecEuc plant.A x + matMulVecEucCLM plant.B u',
        matMulVecEucCLM P (Optimization.matMulVecEuc plant.A x +
          matMulVecEucCLM plant.B u')⟫_ℝ + q₀ := by
    ext u'; simp only [lqrQFun_apply, quadCost_apply, matMulVecEucCLM_apply]; ring
  rw [hfun]
  let z : EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx) :=
    fun u' ↦ Optimization.matMulVecEuc plant.A x + matMulVecEucCLM plant.B u'
  have hz : HasFDerivAt z (matMulVecEucCLM plant.B) u := by
    simpa [z] using (matMulVecEucCLM plant.B).hasFDerivAt.const_add
      (Optimization.matMulVecEuc plant.A x)
  have hfull : HasFDerivAt (fun u' ↦ γ * ⟪z u', matMulVecEucCLM P (z u')⟫_ℝ + q₀)
      (γ • ((fderivInnerCLM ℝ (z u, matMulVecEucCLM P (z u))).comp
        ((matMulVecEucCLM plant.B).prod ((matMulVecEucCLM P).comp (matMulVecEucCLM plant.B)))))
      u := ((hz.inner ℝ ((matMulVecEucCLM P).hasFDerivAt.comp u hz)).const_mul γ).add_const q₀
  set g := Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P))
    (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u)
  have hdual : γ • ((fderivInnerCLM ℝ (z u, matMulVecEucCLM P (z u))).comp
      ((matMulVecEucCLM plant.B).prod ((matMulVecEucCLM P).comp (matMulVecEucCLM plant.B)))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin du))) g := by
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, matMulVecEucCLM_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, z]
    set y := Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u
    have hsymm : ⟪y, Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B h)⟫_ℝ =
        ⟪Optimization.matMulVecEuc P y, Optimization.matMulVecEuc plant.B h⟫_ℝ := by
      rw [inner_matMulVecEuc_transpose P y, hP.eq]
    rw [hsymm, real_inner_comm (Optimization.matMulVecEuc plant.B h), ← two_mul,
      inner_matMulVecEuc_left plant.B h (Optimization.matMulVecEuc P y),
      ← Optimization.matMulVecEuc_mul plant.Bᵀ P y, real_inner_comm h]
    simp only [g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVecEuc_two_smul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdual] at hfull
  simpa only [z, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin du))).symm_apply_apply] using
    hfull.hasGradientAt.gradient
private lemma inner_add_sub_inner_self_of_isSymm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (y w : EuclideanSpace ℝ (Fin n)) :
    ⟪y + w, Optimization.matMulVecEuc P (y + w)⟫_ℝ - ⟪y, Optimization.matMulVecEuc P y⟫_ℝ =
      ⟪w, Optimization.matMulVecEuc P w⟫_ℝ + 2 * ⟪w, Optimization.matMulVecEuc P y⟫_ℝ := by
  rw [Optimization.matMulVecEuc_add, inner_add_left, inner_add_right, inner_add_right]
  rw [show ⟪y, Optimization.matMulVecEuc P w⟫_ℝ = ⟪w, Optimization.matMulVecEuc P y⟫_ℝ by
    rw [inner_matMulVecEuc_transpose P y w, hP.eq, real_inner_comm]]; ring
private lemma prod_sigma_range_eq_finsupp_prod {n : ℕ} (d : Fin n →₀ ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∏ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.range (d i)), x p.1) =
      d.prod (fun i e ↦ x i ^ e) := by
  rw [Finset.prod_sigma, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]; simp [Finset.prod_const]
private lemma prod_sigma_erase_eq {n : ℕ} (d : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n))
    (l : Fin n) {r : ℕ} (hr : r ∈ Finset.range (d l)) :
    (∏ q ∈ (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩, x q.1) =
      (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) := by
  rw [show (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩ =
      Finset.univ.sigma fun i : Fin n ↦ if i = l then (Finset.range (d i)).erase r
        else Finset.range (d i) from by
      ext ⟨i, k⟩; simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_univ, true_and,
        ne_eq, Sigma.mk.inj_iff, heq_eq_eq]; by_cases hi : i = l <;> simp [hi],
    Finset.prod_sigma, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i = l
  · subst hi; simp [Finset.prod_const, Finset.card_erase_of_mem hr]
  · simp [hi, Finset.prod_const]
private lemma integrable_eval_mvPolynomial_multivariateGaussian_zero {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun k ↦ x k) P)
      (multivariateGaussian 0 S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    exact ((IsGaussian.integrable_prod_clm (multivariateGaussian 0 S)
      (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i))
      (fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) p.1) 0).const_mul c).congr (ae_of_all _ fun x ↦ by
        simp [MvPolynomial.eval_monomial, prod_sigma_range_eq_finsupp_prod])
  | add p q hp hq => exact (hp.add hq).congr (ae_of_all _ fun x ↦ by simp [map_add])
private lemma integral_mul_eval_mvPolynomial_multivariateGaussian_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin n), x a * MvPolynomial.eval (fun k ↦ x k) P
        ∂multivariateGaussian 0 S) = ∑ l : Fin n, S a l * ∫ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv l P) ∂multivariateGaussian 0 S := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
        x a * MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.monomial d c)) = fun x ↦
        c * (x a * ∏ p ∈ Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i), x p.1) from by
      ext x; rw [MvPolynomial.eval_monomial, prod_sigma_range_eq_finsupp_prod]; ring,
      integral_const_mul, TauCeti.Probability.integral_eval_mul_prod_multivariateGaussian hS
        (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)) (fun p ↦ p.1) a,
      Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : ∑ r ∈ Finset.range (d l), S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          ∏ q ∈ (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩, x q.1
          ∂multivariateGaussian 0 S = (d l : ℝ) * (S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) ∂multivariateGaussian 0 S) := by
      trans ∑ _r ∈ Finset.range (d l), S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) ∂multivariateGaussian 0 S
      · exact Finset.sum_congr rfl fun r hr ↦ by
          congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ prod_sigma_erase_eq d x l hr)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only; rw [hinner]; simp only [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
    rw [integral_const_mul]; ring
  | add p q hp hq =>
    have hmul : ∀ r, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        x a * MvPolynomial.eval (fun k ↦ x k) r) (multivariateGaussian 0 S) := fun r ↦
      (integrable_eval_mvPolynomial_multivariateGaussian_zero S (MvPolynomial.X a * r)).congr
        (ae_of_all _ fun x ↦ by simp [map_mul])
    simp only [map_add, mul_add]; rw [integral_add (hmul p) (hmul q), hp, hq,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_add (integrable_eval_mvPolynomial_multivariateGaussian_zero S _)
        (integrable_eval_mvPolynomial_multivariateGaussian_zero S _), mul_add]
private lemma integrable_linear_multivariateGaussian_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, c k * x k)
      (multivariateGaussian 0 S) :=
  integrable_finsetSum Finset.univ fun k _ ↦ by
    have h := integrable_eval_mvPolynomial_multivariateGaussian_zero S
      (MvPolynomial.C (c k) * MvPolynomial.X k)
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h; exact h
private lemma integral_linear_multivariateGaussian_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ k : Fin n, c k * x k ∂multivariateGaussian 0 S) = 0 := by
  rw [integral_finsetSum Finset.univ fun k _ ↦ by
    have h := integrable_eval_mvPolynomial_multivariateGaussian_zero S
      (MvPolynomial.C (c k) * MvPolynomial.X k)
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h; exact h]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian 0 S k]; simp
private lemma integral_euc_coord_of_mvPolynomial {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : Fin n → MvPolynomial (Fin n) ℝ)
    (hf : ∀ x j, f x j = MvPolynomial.eval (fun k ↦ x k) (p j)) (j : Fin n) :
    (∫ x, f x ∂multivariateGaussian 0 S) j = ∫ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun k ↦ x k) (p j) ∂multivariateGaussian 0 S := by
  have hint : Integrable f (multivariateGaussian 0 S) := by
    rw [show f = fun x ↦ ∑ i : Fin n, (f x i) • PiLp.single 2 i (1 : ℝ) from by
      ext x i; rw [euc_sum_apply, Finset.sum_eq_single i] <;> simp_all]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_eval_mvPolynomial_multivariateGaussian_zero S (p i)).congr
        (ae_of_all _ fun x ↦ (hf x i).symm)).smul_const _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ by simpa using hf x j))
private lemma integral_inv_mul_mvPolynomial_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hPoly : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ)
    (hpderiv : ∀ l : Fin n, (∫ x : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv l hPoly)
      ∂multivariateGaussian 0 S) = v l) (j : Fin n) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      ∑ a : Fin n, S⁻¹ j a * (x a * MvPolynomial.eval (fun k ↦ x k) hPoly)
      ∂multivariateGaussian 0 S) = v j := by
  set μ := multivariateGaussian 0 S
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (Ne.isUnit hS.det_pos.ne')
  rw [integral_finsetSum Finset.univ fun a _ ↦ by
    have h := integrable_eval_mvPolynomial_multivariateGaussian_zero S
      (MvPolynomial.C (S⁻¹ j a) * (MvPolynomial.X a * hPoly))
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h; exact h]
  calc (∑ a : Fin n, ∫ x : EuclideanSpace ℝ (Fin n),
        S⁻¹ j a * (x a * MvPolynomial.eval (fun k ↦ x k) hPoly) ∂μ)
      = ∑ a : Fin n, S⁻¹ j a * ∫ x : EuclideanSpace ℝ (Fin n),
          x a * MvPolynomial.eval (fun k ↦ x k) hPoly ∂μ :=
        Finset.sum_congr rfl fun a _ ↦ integral_const_mul (S⁻¹ j a) _
    _ = ∑ a : Fin n, S⁻¹ j a * ∑ l : Fin n, S a l * v l := Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_mul_eval_mvPolynomial_multivariateGaussian_zero hS.posSemidef a hPoly]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [hpderiv l]
    _ = ∑ l : Fin n, (∑ a : Fin n, S⁻¹ j a * S a l) * v l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = v j := by simp [← Matrix.mul_apply, hinv, Matrix.one_apply]
private lemma sum_ite_eq_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (l : ι) (f : ι → R) : (∑ x : ι, if x = l then f x else 0) = f l := by
  rw [Finset.sum_eq_single l] <;> simp_all
private lemma linear_policy_next_inner_decomp {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (n : EuclideanSpace ℝ (Fin du)) :
    Optimization.matMulVecEuc plant.A x +
        Optimization.matMulVecEuc plant.B (linearPolicy K x + n) =
      Optimization.matMulVecEuc (plant.A - plant.B * K) x +
        Optimization.matMulVecEuc plant.B n := by
  rw [Optimization.matMulVecEuc_add, linearPolicy_apply, matMulVecEuc_neg,
    ← Optimization.matMulVecEuc_mul, matMulVecEuc_sub_left]; abel
private lemma integral_quad_mvPolynomial_pderiv {du : ℕ} {S : Matrix (Fin du) (Fin du) ℝ}
    (c₀ : ℝ) (g : Fin du → ℝ) (Q : Matrix (Fin du) (Fin du) ℝ) (l : Fin du) :
    (∫ n : EuclideanSpace ℝ (Fin du), MvPolynomial.eval (fun k ↦ n k) (MvPolynomial.pderiv l
      (MvPolynomial.C c₀ + (∑ k : Fin du, MvPolynomial.C (g k) * MvPolynomial.X k) +
        ∑ a : Fin du, ∑ b : Fin du,
          MvPolynomial.C (Q a b) * MvPolynomial.X a * MvPolynomial.X b))
      ∂multivariateGaussian 0 S) = g l := by
  set μ := multivariateGaussian 0 S
  set hPoly : MvPolynomial (Fin du) ℝ := MvPolynomial.C c₀ +
    (∑ k : Fin du, MvPolynomial.C (g k) * MvPolynomial.X k) +
    ∑ a : Fin du, ∑ b : Fin du, MvPolynomial.C (Q a b) * MvPolynomial.X a * MvPolynomial.X b
  have hprod : ∀ a b : Fin du, MvPolynomial.pderiv l
      (MvPolynomial.C (Q a b) * MvPolynomial.X a * MvPolynomial.X b) =
      (if a = l then MvPolynomial.C (Q l b) * MvPolynomial.X b else 0) +
      (if b = l then MvPolynomial.C (Q a l) * MvPolynomial.X a else 0) := fun a b ↦ by
    rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
    by_cases ha : a = l <;> by_cases hb : b = l <;> simp [ha, hb, mul_add]
  have hpderiv_eq : MvPolynomial.pderiv l hPoly = MvPolynomial.C (g l) +
      (∑ b : Fin du, MvPolynomial.C (Q l b) * MvPolynomial.X b) +
      (∑ a : Fin du, MvPolynomial.C (Q a l) * MvPolynomial.X a) := by
    simp only [hPoly, map_add, map_sum, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, hprod,
      Finset.sum_add_distrib]
    rw [sum_ite_eq_single l (fun x ↦ (MvPolynomial.C (g x) : MvPolynomial (Fin du) ℝ)),
      Finset.sum_comm, Finset.sum_congr rfl (fun b _ ↦ sum_ite_eq_single l fun _ ↦
        (MvPolynomial.C (Q l b) * MvPolynomial.X b : MvPolynomial (Fin du) ℝ)),
      Finset.sum_congr rfl (fun a _ ↦ sum_ite_eq_single l fun _ ↦
        (MvPolynomial.C (Q a l) * MvPolynomial.X a : MvPolynomial (Fin du) ℝ)), add_assoc]
  have heval : (fun n : EuclideanSpace ℝ (Fin du) ↦
      MvPolynomial.eval (fun k ↦ n k) (MvPolynomial.pderiv l hPoly)) =
      fun n ↦ g l + (∑ b : Fin du, Q l b * n b) + (∑ a : Fin du, Q a l * n a) := by
    ext n; rw [hpderiv_eq]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hint1 : Integrable (fun n : EuclideanSpace ℝ (Fin du) ↦
      g l + ∑ b : Fin du, Q l b * n b) μ :=
    (integrable_const (g l)).add (integrable_linear_multivariateGaussian_zero S _)
  rw [heval, integral_add hint1 (integrable_linear_multivariateGaussian_zero S _),
    integral_add (integrable_const (g l)) (integrable_linear_multivariateGaussian_zero S _),
    integral_linear_multivariateGaussian_zero, integral_linear_multivariateGaussian_zero]; simp

/-- **PD Class I Linear-System Recovery (Gradient Estimator)**: for symmetric `P` and
`n ~ multivariateGaussian 0 S` (`S.PosDef`), `𝔼[pd1GradEstimator ...] = 2 γ Bᵀ P w`. -/
theorem integral_pd1GradEstimator_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) {P : Matrix (Fin dx) (Fin dx) ℝ} (hP : P.IsSymm)
    (γ v₀ q₀ : ℝ) {S : Matrix (Fin du) (Fin du) ℝ} (hS : S.PosDef)
    (x w : EuclideanSpace ℝ (Fin dx)) :
    ∫ n : EuclideanSpace ℝ (Fin du),
      pd1GradEstimator γ (lqrValueFun P v₀) (lqrQFun plant Rx Ru P γ q₀) (quadCost Rx Ru) S⁻¹
        (Optimization.ldsNextState plant x (linearPolicy K x + n) w) x (linearPolicy K x + n) n
        ∂multivariateGaussian 0 S =
      Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) w := by
  set μ := multivariateGaussian 0 S; set z₀ := Optimization.matMulVecEuc (plant.A - plant.B * K) x
  set z := z₀ + w; set g := Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) z
  set M := (2 • γ) • (plant.Bᵀ * P * plant.B)
  have hnext : ∀ n : EuclideanSpace ℝ (Fin du),
      Optimization.ldsNextState plant x (linearPolicy K x + n) w =
      z + Optimization.matMulVecEuc plant.B n := fun n ↦ by
    rw [Optimization.ldsNextState_def, linear_policy_next_inner_decomp]; simp only [z, z₀]; abel
  have hV_poly : ∀ n : EuclideanSpace ℝ (Fin du),
      γ * lqrValueFun P v₀ (Optimization.ldsNextState plant x (linearPolicy K x + n) w) =
      (γ * ⟪z, Optimization.matMulVecEuc P z⟫_ℝ + γ * v₀) + (∑ k : Fin du, g k * n k) +
        (∑ a : Fin du, ∑ b : Fin du, (γ * (plant.Bᵀ * P * plant.B) a b) * n a * n b) := by
    intro n; rw [hnext n, lqrValueFun_apply, Optimization.matMulVecEuc_add, inner_add_left,
      inner_add_right, inner_add_right]
    have hsymm : ⟪z, Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ =
        ⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ := by
      rw [inner_matMulVecEuc_transpose P z, hP.eq]
    have hcomm : ⟪Optimization.matMulVecEuc plant.B n, Optimization.matMulVecEuc P z⟫_ℝ =
        ⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ :=
      real_inner_comm _ _
    have hlin : 2 * ⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ * γ =
        ∑ k : Fin du, g k * n k := by
      rw [inner_matMulVecEuc_transpose plant.B (Optimization.matMulVecEuc P z) n,
        ← Optimization.matMulVecEuc_mul plant.Bᵀ P z]
      simp only [g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVecEuc_two_smul]
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hquad : γ * ⟪Optimization.matMulVecEuc plant.B n,
        Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ =
        ∑ a : Fin du, ∑ b : Fin du, (γ * (plant.Bᵀ * P * plant.B) a b) * n a * n b := by
      rw [inner_matMulVecEuc_left, ← Optimization.matMulVecEuc_mul plant.Bᵀ P,
        ← Optimization.matMulVecEuc_mul (plant.Bᵀ * P) plant.B n]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Optimization.matMulVecEuc_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsymm, hcomm]
    calc γ * (⟪z, Optimization.matMulVecEuc P z⟫_ℝ +
          ⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ +
          (⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ +
          ⟪Optimization.matMulVecEuc plant.B n,
            Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ) + v₀)
        = (γ * ⟪z, Optimization.matMulVecEuc P z⟫_ℝ + γ * v₀) +
          2 * ⟪Optimization.matMulVecEuc P z, Optimization.matMulVecEuc plant.B n⟫_ℝ * γ +
          γ * ⟪Optimization.matMulVecEuc plant.B n,
            Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ := by ring
      _ = _ := by rw [hlin, hquad]
  let hPoly : MvPolynomial (Fin du) ℝ :=
    MvPolynomial.C (γ * ⟪z, Optimization.matMulVecEuc P z⟫_ℝ + γ * v₀) +
      (∑ k : Fin du, MvPolynomial.C (g k) * MvPolynomial.X k) +
      (∑ a : Fin du, ∑ b : Fin du,
        MvPolynomial.C (γ * (plant.Bᵀ * P * plant.B) a b) * MvPolynomial.X a * MvPolynomial.X b)
  have hPoly_eval : ∀ n : EuclideanSpace ℝ (Fin du),
      MvPolynomial.eval (fun k ↦ n k) hPoly =
        γ * lqrValueFun P v₀ (Optimization.ldsNextState plant x (linearPolicy K x + n) w) := by
    intro n; rw [hV_poly n]; simp only [hPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_assoc]
  have hpderiv_int : ∀ l : Fin du, (∫ n : EuclideanSpace ℝ (Fin du),
      MvPolynomial.eval (fun k ↦ n k) (MvPolynomial.pderiv l hPoly) ∂μ) = g l :=
    fun l ↦ integral_quad_mvPolynomial_pderiv _ (fun k ↦ g k)
      (fun a b ↦ γ * (plant.Bᵀ * P * plant.B) a b) l
  have hgrad_decomp : ∀ n : EuclideanSpace ℝ (Fin du),
      gradient (fun u' ↦ lqrQFun plant Rx Ru P γ q₀ x u' - quadCost Rx Ru x u')
        (linearPolicy K x + n) =
      Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) z₀ +
        Optimization.matMulVecEuc M n := fun n ↦ by
    rw [gradient_lqrQFun_sub_quadCost plant Rx Ru hP γ q₀ x (linearPolicy K x + n),
      linear_policy_next_inner_decomp, Optimization.matMulVecEuc_add,
      ← Optimization.matMulVecEuc_mul (2 • γ • (plant.Bᵀ * P)) plant.B n]
    congr 2; simp [M, Matrix.smul_mul, nsmul_eq_mul, Matrix.mul_assoc]
  let p : Fin du → MvPolynomial (Fin du) ℝ := fun i ↦
    (∑ a : Fin du, MvPolynomial.C (S⁻¹ i a) * (MvPolynomial.X a * hPoly)) -
      (MvPolynomial.C (Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) z₀ i) +
        ∑ k : Fin du, MvPolynomial.C (M i k) * MvPolynomial.X k)
  have hp_eval : ∀ (n : EuclideanSpace ℝ (Fin du)) (i : Fin du),
      pd1GradEstimator γ (lqrValueFun P v₀) (lqrQFun plant Rx Ru P γ q₀) (quadCost Rx Ru) S⁻¹
        (Optimization.ldsNextState plant x (linearPolicy K x + n) w) x
        (linearPolicy K x + n) n i = MvPolynomial.eval (fun k ↦ n k) (p i) := fun n i ↦ by
    rw [pd1GradEstimator_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Optimization.matMulVecEuc_apply, Finset.mul_sum, hgrad_decomp n, PiLp.add_apply,
      Optimization.matMulVecEuc_apply]
    simp only [p, map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hPoly_eval n]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
  ext j; rw [integral_euc_coord_of_mvPolynomial S _ p hp_eval j]
  have heval_j : (fun n : EuclideanSpace ℝ (Fin du) ↦ MvPolynomial.eval (fun k ↦ n k) (p j)) =
      fun n ↦ (∑ a : Fin du, S⁻¹ j a * (n a * MvPolynomial.eval (fun k ↦ n k) hPoly)) -
        (Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) z₀ j +
          ∑ k : Fin du, M j k * n k) := by
    ext n
    simp only [p, map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hsum_int : Integrable (fun n : EuclideanSpace ℝ (Fin du) ↦
      ∑ a : Fin du, S⁻¹ j a * (n a * MvPolynomial.eval (fun k ↦ n k) hPoly)) μ :=
    integrable_finsetSum Finset.univ fun a _ ↦ by
      have h := integrable_eval_mvPolynomial_multivariateGaussian_zero S
        (MvPolynomial.C (S⁻¹ j a) * (MvPolynomial.X a * hPoly))
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h; exact h
  have hgrad_int : Integrable (fun n : EuclideanSpace ℝ (Fin du) ↦
      Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) z₀ j +
        ∑ k : Fin du, M j k * n k) μ :=
    (integrable_const _).add (integrable_linear_multivariateGaussian_zero S _)
  rw [heval_j, integral_sub hsum_int hgrad_int,
    integral_inv_mul_mvPolynomial_eq hS hPoly g hpderiv_int j,
    integral_add (integrable_const _) (integrable_linear_multivariateGaussian_zero S _),
    integral_linear_multivariateGaussian_zero]
  simp [g, z, Optimization.matMulVecEuc_add]

/-- **PD Class I Linear-System Recovery (Temporal-Difference Estimator)**: for symmetric `P` and
`n ~ multivariateGaussian 0 S` (`S.PosDef`), `𝔼[pd1TDEstimator ...] = 2 γ Bᵀ P w`. -/
theorem integral_pd1TDEstimator_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) (Rx : Matrix (Fin dx) (Fin dx) ℝ)
    (Ru : Matrix (Fin du) (Fin du) ℝ) {P : Matrix (Fin dx) (Fin dx) ℝ} (hP : P.IsSymm)
    (γ v₀ q₀ : ℝ) {S : Matrix (Fin du) (Fin du) ℝ} (hS : S.PosDef)
    (x w : EuclideanSpace ℝ (Fin dx)) :
    ∫ n : EuclideanSpace ℝ (Fin du),
      pd1TDEstimator γ (lqrValueFun P v₀) (lqrQFun plant Rx Ru P γ q₀) (quadCost Rx Ru) S⁻¹
        (Optimization.ldsNextState plant x (linearPolicy K x + n) w) x (linearPolicy K x + n) n
        ∂multivariateGaussian 0 S =
      Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) w := by
  set z₀ := Optimization.matMulVecEuc (plant.A - plant.B * K) x
  set β := Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) w
  set α := γ * ⟪w, Optimization.matMulVecEuc P w⟫_ℝ +
    2 * γ * ⟪w, Optimization.matMulVecEuc P z₀⟫_ℝ + (γ * v₀ - q₀)
  have htd_scalar : ∀ n : EuclideanSpace ℝ (Fin du),
      quadCost Rx Ru x (linearPolicy K x + n) +
        γ * lqrValueFun P v₀ (Optimization.ldsNextState plant x (linearPolicy K x + n) w) -
        lqrQFun plant Rx Ru P γ q₀ x (linearPolicy K x + n) = α + ∑ k : Fin du, β k * n k := by
    intro n; have hy := linear_policy_next_inner_decomp plant K x n
    have hnext : Optimization.ldsNextState plant x (linearPolicy K x + n) w =
        (z₀ + Optimization.matMulVecEuc plant.B n) + w := by
      rw [Optimization.ldsNextState_def, hy]
    have hdiff := inner_add_sub_inner_self_of_isSymm hP (z₀ + Optimization.matMulVecEuc plant.B n) w
    have hlin : 2 * γ * ⟪w, Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ =
        ∑ k : Fin du, β k * n k := by
      rw [inner_matMulVecEuc_transpose P w, hP.eq,
        inner_matMulVecEuc_transpose plant.B (Optimization.matMulVecEuc P w) n,
        ← Optimization.matMulVecEuc_mul plant.Bᵀ P w]
      simp only [β, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVecEuc_two_smul]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [quadCost_apply, lqrValueFun_apply, lqrQFun_apply, hnext, hy]
    calc ⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ +
          ⟪linearPolicy K x + n, Optimization.matMulVecEuc Ru (linearPolicy K x + n)⟫_ℝ +
          γ * (⟪(z₀ + Optimization.matMulVecEuc plant.B n) + w,
            Optimization.matMulVecEuc P ((z₀ + Optimization.matMulVecEuc plant.B n) + w)⟫_ℝ + v₀) -
          (⟪x, Optimization.matMulVecEuc Rx x⟫_ℝ +
            ⟪linearPolicy K x + n, Optimization.matMulVecEuc Ru (linearPolicy K x + n)⟫_ℝ +
            γ * ⟪z₀ + Optimization.matMulVecEuc plant.B n,
              Optimization.matMulVecEuc P (z₀ + Optimization.matMulVecEuc plant.B n)⟫_ℝ + q₀)
        = γ * (⟪(z₀ + Optimization.matMulVecEuc plant.B n) + w,
            Optimization.matMulVecEuc P ((z₀ + Optimization.matMulVecEuc plant.B n) + w)⟫_ℝ -
            ⟪z₀ + Optimization.matMulVecEuc plant.B n,
              Optimization.matMulVecEuc P (z₀ + Optimization.matMulVecEuc plant.B n)⟫_ℝ) +
          (γ * v₀ - q₀) := by ring
      _ = α + 2 * γ * ⟪w, Optimization.matMulVecEuc P (Optimization.matMulVecEuc plant.B n)⟫_ℝ := by
          rw [hdiff, Optimization.matMulVecEuc_add, inner_add_right]; simp only [α]; ring
      _ = α + ∑ k : Fin du, β k * n k := by rw [hlin]
  let hPoly : MvPolynomial (Fin du) ℝ :=
    MvPolynomial.C α + ∑ k : Fin du, MvPolynomial.C (β k) * MvPolynomial.X k
  have hpderiv_int : ∀ l : Fin du, (∫ n : EuclideanSpace ℝ (Fin du),
      MvPolynomial.eval (fun k ↦ n k) (MvPolynomial.pderiv l hPoly)
      ∂multivariateGaussian 0 S) = β l := fun l ↦ by
    rw [show MvPolynomial.pderiv l hPoly = MvPolynomial.C (β l) from by
      simp only [hPoly, map_add, map_sum, MvPolynomial.pderiv_C, zero_add,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      exact sum_ite_eq_single l fun k ↦ MvPolynomial.C (β k)]; simp
  let p : Fin du → MvPolynomial (Fin du) ℝ := fun j ↦
    ∑ a : Fin du, MvPolynomial.C (S⁻¹ j a) * (MvPolynomial.X a * hPoly)
  ext j; rw [integral_euc_coord_of_mvPolynomial S _ p (fun n j ↦ by
    rw [pd1TDEstimator_apply, PiLp.smul_apply, smul_eq_mul, Optimization.matMulVecEuc_apply,
      Finset.mul_sum, htd_scalar n]
    simp only [p, hPoly, map_sum, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun a _ ↦ by ring) j]
  simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact integral_inv_mul_mvPolynomial_eq hS hPoly β hpderiv_int j
/-- Specialization of `integral_pd1GradEstimator_eq` to `P = lqrValueMatrix plant K Rx Ru γ`. -/
theorem integral_pd1GradEstimator_lqr_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) {Rx : Matrix (Fin dx) (Fin dx) ℝ}
    {Ru : Matrix (Fin du) (Fin du) ℝ} (γ v₀ q₀ : ℝ)
    (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable) (hRx : Rx.IsSymm)
    (hRu : Ru.IsSymm) {S : Matrix (Fin du) (Fin du) ℝ} (hS : S.PosDef)
    (x w : EuclideanSpace ℝ (Fin dx)) : let P := lqrValueMatrix plant K Rx Ru γ
    ∫ n : EuclideanSpace ℝ (Fin du),
      pd1GradEstimator γ (lqrValueFun P v₀) (lqrQFun plant Rx Ru P γ q₀) (quadCost Rx Ru) S⁻¹
        (Optimization.ldsNextState plant x (linearPolicy K x + n) w) x (linearPolicy K x + n) n
        ∂multivariateGaussian 0 S = Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) w :=
  integral_pd1GradEstimator_eq plant K Rx Ru
    (isSymm_lqrValueMatrix plant K hSchur hRx hRu) γ v₀ q₀ hS x w
/-- Specialization of `integral_pd1TDEstimator_eq` to `P = lqrValueMatrix plant K Rx Ru γ`. -/
theorem integral_pd1TDEstimator_lqr_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K : Matrix (Fin du) (Fin dx) ℝ) {Rx : Matrix (Fin dx) (Fin dx) ℝ}
    {Ru : Matrix (Fin du) (Fin du) ℝ} (γ v₀ q₀ : ℝ)
    (hSchur : (√γ • (plant.A - plant.B * K)).IsSchurStable) (hRx : Rx.IsSymm)
    (hRu : Ru.IsSymm) {S : Matrix (Fin du) (Fin du) ℝ} (hS : S.PosDef)
    (x w : EuclideanSpace ℝ (Fin dx)) : let P := lqrValueMatrix plant K Rx Ru γ
    ∫ n : EuclideanSpace ℝ (Fin du),
      pd1TDEstimator γ (lqrValueFun P v₀) (lqrQFun plant Rx Ru P γ q₀) (quadCost Rx Ru) S⁻¹
        (Optimization.ldsNextState plant x (linearPolicy K x + n) w) x (linearPolicy K x + n) n
        ∂multivariateGaussian 0 S = Optimization.matMulVecEuc (2 • γ • (plant.Bᵀ * P)) w :=
  integral_pd1TDEstimator_eq plant K Rx Ru
    (isSymm_lqrValueMatrix plant K hSchur hRx hRu) γ v₀ q₀ hS x w

end PD1

/-! ### 3. PD Class II: Vector Value Functions -/

section PD2

/-- Discounted infinite-horizon vector value matrix `∑_{t=0}^∞ γ^t L Aπ^t`. -/
noncomputable def vectorValueMatrix {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ) : Matrix (Fin dw) (Fin dx) ℝ :=
  ∑' t : ℕ, γ ^ t • (L * Aπ ^ t)
/-- Definitional unfolding of `vectorValueMatrix`. -/
theorem vectorValueMatrix_def {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ) :
    vectorValueMatrix Aπ L γ = ∑' t : ℕ, γ ^ t • (L * Aπ ^ t) := rfl

/-- Discounted infinite-horizon vector state value function `x ↦ (vectorValueMatrix Aπ L γ) x`. -/
noncomputable def vectorValueFun {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dw) :=
  Optimization.matMulVecEuc (vectorValueMatrix Aπ L γ) x
/-- Definitional unfolding of `vectorValueFun`. -/
theorem vectorValueFun_def {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ) :
    vectorValueFun Aπ L γ = Optimization.matMulVecEuc (vectorValueMatrix Aπ L γ) := rfl
/-- Pointwise evaluation of `vectorValueFun`. -/
@[simp, grind =] lemma vectorValueFun_apply {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    vectorValueFun Aπ L γ x = Optimization.matMulVecEuc (vectorValueMatrix Aπ L γ) x := rfl

/-- Discounted infinite-horizon vector state-action Q-function. -/
noncomputable def vectorQFun {dx du dw : ℕ} (plant : Optimization.LinearPlant dx du)
    (Aπ : Matrix (Fin dx) (Fin dx) ℝ) (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin dw) :=
  Optimization.matMulVecEuc L x + γ • vectorValueFun Aπ L γ
    (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u)
/-- Definitional unfolding of `vectorQFun`. -/
theorem vectorQFun_def {dx du dw : ℕ} (plant : Optimization.LinearPlant dx du)
    (Aπ : Matrix (Fin dx) (Fin dx) ℝ) (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    vectorQFun plant Aπ L γ x u = Optimization.matMulVecEuc L x + γ • vectorValueFun Aπ L γ
      (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u) := rfl
/-- Pointwise evaluation of `vectorQFun`. -/
@[simp, grind =] lemma vectorQFun_apply {dx du dw : ℕ} (plant : Optimization.LinearPlant dx du)
    (Aπ : Matrix (Fin dx) (Fin dx) ℝ) (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    vectorQFun plant Aπ L γ x u = Optimization.matMulVecEuc L x + γ • vectorValueFun Aπ L γ
      (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u) := rfl

/-- PD Class II deterministic signal `c(x) + γ • V(x_next) - Q(x, u)`. -/
noncomputable def pd2Signal {dx du dw : ℕ} (γ : ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (V : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (Q : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dw))
    (x_next x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin dw) := c x + γ • V x_next - Q x u
/-- Definitional unfolding of `pd2Signal`. -/
theorem pd2Signal_def {dx du dw : ℕ} (γ : ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (V : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (Q : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dw))
    (x_next x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    pd2Signal γ c V Q x_next x u = c x + γ • V x_next - Q x u := rfl
/-- Pointwise evaluation of `pd2Signal`. -/
@[simp, grind =] lemma pd2Signal_apply {dx du dw : ℕ} (γ : ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (V : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (Q : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dw))
    (x_next x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    pd2Signal γ c V Q x_next x u = c x + γ • V x_next - Q x u := rfl
private lemma isSchurStable_smul_of_nonneg_le_one {dx : ℕ} {A : Matrix (Fin dx) (Fin dx) ℝ}
    (hA : A.IsSchurStable) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : (γ • A).IsSchurStable := by
  obtain ⟨M, hM, r, hr, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  refine Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mpr ⟨M, hM, r, hr, fun k x ↦ ?_⟩
  rw [smul_pow, Matrix.smul_mulVec]
  have hnorm : ‖WithLp.toLp 2 (γ ^ k • ((A ^ k) *ᵥ x))‖ =
      γ ^ k * ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ := by
    change ‖γ ^ k • WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ0 k)]
  rw [hnorm]; exact (mul_le_mul (pow_le_one₀ hγ0 hγ1) (hbound k x) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _)
private lemma summable_pow_of_isSchurStable {dx : ℕ} {B : Matrix (Fin dx) (Fin dx) ℝ}
    (hB : B.IsSchurStable) : Summable (fun t : ℕ ↦ B ^ t) := by
  obtain ⟨M, _, r, hr, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hB
  change Summable (fun (t : ℕ) (i : Fin dx) ↦ (B ^ t) i); rw [Pi.summable]; intro i
  change Summable (fun (t : ℕ) (j : Fin dx) ↦ (B ^ t) i j); rw [Pi.summable]; intro j
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left M)
    fun k ↦ ?_
  let ej : Fin dx → ℝ := Pi.single j 1
  have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
  have hij_le : ‖(B ^ k) i j‖ ≤ ‖WithLp.toLp 2 ((B ^ k) *ᵥ ej)‖ := by
    simpa [show (B ^ k) *ᵥ ej = fun a ↦ (B ^ k) a j from by ext a; simp [ej]] using
      PiLp.norm_apply_le (WithLp.toLp 2 ((B ^ k) *ᵥ ej)) i
  exact hij_le.trans ((hbound k ej).trans_eq (by rw [hej_norm, mul_one]))
private lemma one_sub_mul_tsum_pow_of_isSchurStable {dx : ℕ} {B : Matrix (Fin dx) (Fin dx) ℝ}
    (hB : B.IsSchurStable) :
    (1 - B) * (∑' t : ℕ, B ^ t) = 1 ∧ (∑' t : ℕ, B ^ t) * (1 - B) = 1 := by
  set S := ∑' t : ℕ, B ^ t
  have hpartial := (summable_pow_of_isSchurStable hB).hasSum.tendsto_sum_nat
  have htele_left : ∀ N : ℕ, (1 - B) * (∑ t ∈ Finset.range N, B ^ t) = 1 - B ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul,
        Matrix.one_mul, ← pow_succ']; abel
  have htele_right : ∀ N : ℕ, (∑ t ∈ Finset.range N, B ^ t) * (1 - B) = 1 - B ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub,
        Matrix.mul_one, ← pow_succ]; abel
  have hrhs : Tendsto (fun N : ℕ ↦ 1 - B ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Matrix.isSchurStable_iff.mp hB)
  exact ⟨tendsto_nhds_unique ((continuous_const_mul (1 - B)).tendsto S
      |>.comp hpartial |>.congr htele_left) hrhs,
    tendsto_nhds_unique ((continuous_mul_const (1 - B)).tendsto S
      |>.comp hpartial |>.congr htele_right) hrhs⟩

/-- For any Schur-stable matrix `Aπ` and `0 ≤ γ ≤ 1`, `1 - γ • Aπ` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_smul {dx : ℕ} {Aπ : Matrix (Fin dx) (Fin dx) ℝ}
    (hA : Aπ.IsSchurStable) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : IsUnit (1 - γ • Aπ) := by
  obtain ⟨h1, h2⟩ :=
    one_sub_mul_tsum_pow_of_isSchurStable (isSchurStable_smul_of_nonneg_le_one hA hγ0 hγ1)
  exact ⟨⟨1 - γ • Aπ, ∑' t : ℕ, (γ • Aπ) ^ t, h1, h2⟩, rfl⟩

/-- Closed-form matrix expression `vectorValueMatrix Aπ L γ = L * (1 - γ • Aπ)⁻¹`. -/
theorem vectorValueMatrix_eq_mul_inv {dx dw : ℕ} {Aπ : Matrix (Fin dx) (Fin dx) ℝ}
    (L : Matrix (Fin dw) (Fin dx) ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : Aπ.IsSchurStable) : vectorValueMatrix Aπ L γ = L * (1 - γ • Aπ)⁻¹ := by
  have hB := isSchurStable_smul_of_nonneg_le_one hA hγ0 hγ1
  obtain ⟨h1B, _⟩ := one_sub_mul_tsum_pow_of_isSchurStable hB
  let φ : Matrix (Fin dx) (Fin dx) ℝ →ₗ[ℝ] Matrix (Fin dw) (Fin dx) ℝ :=
    { toFun := fun M ↦ L * M
      map_add' := fun M N ↦ Matrix.mul_add L M N
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul] }
  have hsumL : HasSum (fun t : ℕ ↦ γ ^ t • (L * Aπ ^ t)) (L * ∑' t : ℕ, (γ • Aπ) ^ t) :=
    hasSum_congr' (hasSum_linearMap (summable_pow_of_isSchurStable hB).hasSum φ) fun t ↦ by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, smul_pow, Matrix.mul_smul]
  rw [vectorValueMatrix_def, hsumL.tsum_eq, (Matrix.inv_eq_right_inv h1B).symm]

/-- Stochastic evaluation of the vector value function under zero-mean disturbances `ξ`. -/
theorem hasSum_gamma_mul_integral_vectorCost {dx du dw : ℕ}
    (plant : Optimization.LinearPlant dx du) (K : Matrix (Fin du) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : (plant.A - plant.B * K).IsSchurStable)
    {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω} [IsProbabilityMeasure Pprob]
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dx)) (hmemLp : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 Pprob)
    (hmean : ∀ t, ∫ ω, ξ t ω ∂Pprob = 0) (x₀ : EuclideanSpace ℝ (Fin dx)) :
    HasSum (fun t : ℕ ↦ γ ^ t • ∫ ω,
      Optimization.matMulVecEuc L (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t) ∂Pprob)
      (vectorValueFun (plant.A - plant.B * K) L γ x₀) := by
  set Aπ := plant.A - plant.B * K
  have hsumm := summable_pow_of_isSchurStable (isSchurStable_smul_of_nonneg_le_one hA hγ0 hγ1)
  have hmean_traj : ∀ t : ℕ,
      (∫ ω, closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t ∂Pprob) =
        Optimization.matMulVecEuc (Aπ ^ t) x₀ := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have hint_x := integrable_euc_of_memLp_coord (memLp_closedLoopTraj plant K x₀ hmemLp t)
      rw [show (fun ω ↦ closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) (t + 1)) =
          fun ω ↦ matMulVecEucCLM Aπ (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t) + ξ t ω from
          funext fun ω ↦ closedLoopTraj_succ plant K x₀ (fun r ↦ ξ r ω) t,
        integral_add ((matMulVecEucCLM Aπ).integrable_comp hint_x)
          (integrable_euc_of_memLp_coord (hmemLp t)),
        (matMulVecEucCLM Aπ).integral_comp_comm hint_x, matMulVecEucCLM_apply, ih, hmean t,
        add_zero, ← Optimization.matMulVecEuc_mul, ← pow_succ']
  let ψ : Matrix (Fin dx) (Fin dx) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin dw) :=
    { toFun := fun M ↦ Optimization.matMulVecEuc (L * M) x₀
      map_add' := fun M N ↦ by rw [Matrix.mul_add, matMulVecEuc_add_left]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, matMulVecEuc_smul_left] }
  have hsum := hasSum_linearMap hsumm.hasSum ψ
  rw [show ψ (∑' t : ℕ, (γ • Aπ) ^ t) = vectorValueFun Aπ L γ x₀ from by
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ← vectorValueMatrix_eq_mul_inv L hγ0 hγ1 hA,
      (Matrix.inv_eq_right_inv (one_sub_mul_tsum_pow_of_isSchurStable
        (isSchurStable_smul_of_nonneg_le_one hA hγ0 hγ1)).1).symm, vectorValueFun_apply]] at hsum
  refine hasSum_congr' hsum fun t ↦ ?_
  have hint_x := integrable_euc_of_memLp_coord (memLp_closedLoopTraj plant K x₀ hmemLp t)
  rw [show (fun ω ↦ Optimization.matMulVecEuc L (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t)) =
      fun ω ↦ matMulVecEucCLM L (closedLoopTraj plant K x₀ (fun r ↦ ξ r ω) t) from rfl,
    (matMulVecEucCLM L).integral_comp_comm hint_x, matMulVecEucCLM_apply, hmean_traj t,
    ← Optimization.matMulVecEuc_mul, ← matMulVecEuc_smul_left]
  simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, smul_pow, Matrix.mul_smul]

/-- **PD Class II Linear-System Recovery**: when `Aπ` is Schur stable and `0 ≤ γ ≤ 1`,
`pd2Signal` recovers `Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹)) w`. -/
theorem pd2Signal_eq_mulVec {dx du dw : ℕ} (plant : Optimization.LinearPlant dx du)
    {Aπ : Matrix (Fin dx) (Fin dx) ℝ} (L : Matrix (Fin dw) (Fin dx) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hA : Aπ.IsSchurStable)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du))
    (w : EuclideanSpace ℝ (Fin dx)) :
    pd2Signal γ (Optimization.matMulVecEuc L) (vectorValueFun Aπ L γ)
        (vectorQFun plant Aπ L γ) (Optimization.ldsNextState plant x u w) x u =
      Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹)) w := by
  rw [pd2Signal_apply, vectorQFun_apply, Optimization.ldsNextState_def, vectorValueFun_apply,
    vectorValueFun_apply, Optimization.matMulVecEuc_add, smul_add,
    vectorValueMatrix_eq_mul_inv L hγ0 hγ1 hA, ← add_assoc, add_sub_cancel_left,
    ← matMulVecEuc_smul_left]

/-- **PD Class II Full-Column-Rank Preservation**: if `γ ≠ 0` (`0 ≤ γ ≤ 1`), `Aπ.IsSchurStable`,
and `Optimization.matMulVecEuc L` is injective, then
`Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹))` is injective. -/
theorem injective_pd2Matrix_of_injective {dx dw : ℕ} {Aπ : Matrix (Fin dx) (Fin dx) ℝ}
    (L : Matrix (Fin dw) (Fin dx) ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_ne : γ ≠ 0)
    (hA : Aπ.IsSchurStable) (hL : Function.Injective (Optimization.matMulVecEuc L)) :
    Function.Injective (Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹))) := by
  let Tlin : EuclideanSpace ℝ (Fin dx) →ₗ[ℝ] EuclideanSpace ℝ (Fin dw) :=
    { toFun := Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹))
      map_add' := Optimization.matMulVecEuc_add _
      map_smul' := fun c v ↦ Optimization.matMulVecEuc_smul _ c v }
  change Function.Injective Tlin; rw [injective_iff_map_eq_zero]
  intro w hw; change Optimization.matMulVecEuc (γ • (L * (1 - γ • Aπ)⁻¹)) w = 0 at hw
  rw [matMulVecEuc_smul_left, smul_eq_zero] at hw
  rcases hw with rfl | hw
  · exact (hγ_ne rfl).elim
  · rw [Optimization.matMulVecEuc_mul, ← Optimization.matMulVecEuc_zero L] at hw
    have hmul : (1 - γ • Aπ) * (1 - γ • Aπ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (1 - γ • Aπ) ((isUnit_one_sub_smul hA hγ0 hγ1).map Matrix.detMonoidHom)
    calc w = Optimization.matMulVecEuc (1 : Matrix (Fin dx) (Fin dx) ℝ) w :=
          (Optimization.one_matMulVecEuc w).symm
      _ = Optimization.matMulVecEuc ((1 - γ • Aπ) * (1 - γ • Aπ)⁻¹) w := by rw [hmul]
      _ = Optimization.matMulVecEuc (1 - γ • Aπ) (Optimization.matMulVecEuc (1 - γ • Aπ)⁻¹ w) :=
          Optimization.matMulVecEuc_mul _ _ w
      _ = Optimization.matMulVecEuc (1 - γ • Aπ) 0 := by rw [hL hw]
      _ = 0 := Optimization.matMulVecEuc_zero _

/-- **PD Class II Invertibility Preservation**: when `dw = dx`, if `γ ≠ 0` (`0 ≤ γ ≤ 1`),
`Aπ.IsSchurStable`, and `IsUnit L`, then `IsUnit (γ • (L * (1 - γ • Aπ)⁻¹))`. -/
theorem isUnit_pd2Matrix_of_isUnit {dx : ℕ} {Aπ : Matrix (Fin dx) (Fin dx) ℝ}
    (L : Matrix (Fin dx) (Fin dx) ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_ne : γ ≠ 0)
    (hA : Aπ.IsSchurStable) (hL : IsUnit L) : IsUnit (γ • (L * (1 - γ • Aπ)⁻¹)) := by
  rw [Algebra.smul_def]; exact (RingHom.isUnit_map (algebraMap ℝ (Matrix (Fin dx) (Fin dx) ℝ))
    (Ne.isUnit hγ_ne)).mul (hL.mul (Matrix.isUnit_nonsing_inv_iff.mpr
      (isUnit_one_sub_smul hA hγ0 hγ1)))

end PD2

/-! ### 4. PD Class III: Simulator Based -/

section PD3

/-- PD Class III simulator-based signal `x_next - fSim x u`. -/
def pd3Signal {dx du : ℕ} (fSim : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) →
    EuclideanSpace ℝ (Fin dx)) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin dx) := x_next - fSim x u
/-- Definitional unfolding of `pd3Signal`. -/
theorem pd3Signal_def {dx du : ℕ} (fSim : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) →
    EuclideanSpace ℝ (Fin dx)) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : pd3Signal fSim x_next x u = x_next - fSim x u := rfl
/-- Pointwise evaluation of `pd3Signal`. -/
@[simp, grind =] lemma pd3Signal_apply {dx du : ℕ} (fSim : EuclideanSpace ℝ (Fin dx) →
    EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx)) (x_next x : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : pd3Signal fSim x_next x u = x_next - fSim x u := rfl

/-- **PD Class III Approximate Disturbance Recovery**: if `‖fSim x u - f x u‖ ≤ δ`, then
`‖pd3Signal fSim (nextState f x u w) x u - w‖ ≤ δ`. -/
theorem norm_pd3Signal_sub_le {dx du : ℕ} {f fSim : EuclideanSpace ℝ (Fin dx) →
    EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx)} {x : EuclideanSpace ℝ (Fin dx)}
    {u : EuclideanSpace ℝ (Fin du)} {w : EuclideanSpace ℝ (Fin dx)} {δ : ℝ}
    (hδ : ‖fSim x u - f x u‖ ≤ δ) : ‖pd3Signal fSim (nextState f x u w) x u - w‖ ≤ δ := by
  rw [show pd3Signal fSim (nextState f x u w) x u - w = -(fSim x u - f x u) from by
    rw [pd3Signal_apply, nextState_apply]; abel, norm_neg]; exact hδ

/-- **PD Class III Exact Disturbance Recovery**: when `fSim = f`,
`pd3Signal fSim (nextState f x u w) x u = w`. -/
theorem pd3Signal_eq_of_eq {dx du : ℕ} {f fSim : EuclideanSpace ℝ (Fin dx) →
    EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx)} (hf : fSim = f)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du))
    (w : EuclideanSpace ℝ (Fin dx)) : pd3Signal fSim (nextState f x u w) x u = w := by
  subst hf; rw [pd3Signal_apply, nextState_apply, add_sub_cancel_left]

end PD3

/-! ### 5. Structured Models and Non-Degenerate `Fin 2` Consistency Witnesses -/

section ModelsAndWitnesses

/-- Discounted infinite-horizon LQR control model bundling a linear plant `(A, B)`, linear
feedback gain `K`, quadratic state and control weights `(Rx, Ru)`, and discount factor `γ`. -/
structure QuadraticControlModel (dx du : ℕ) where
  /-- Underlying discrete-time linear plant. -/
  plant : Optimization.LinearPlant dx du
  /-- Linear feedback gain matrix `K ∈ ℝ^{du × dx}`. -/
  K : Matrix (Fin du) (Fin dx) ℝ
  /-- Quadratic state cost matrix `Rx ∈ ℝ^{dx × dx}`. -/
  Rx : Matrix (Fin dx) (Fin dx) ℝ
  /-- Quadratic control cost matrix `Ru ∈ ℝ^{du × du}`. -/
  Ru : Matrix (Fin du) (Fin du) ℝ
  /-- Discount factor `γ ∈ ℝ`. -/
  γ : ℝ

/-- Closed-loop transition matrix `A - B K` of a `QuadraticControlModel`. -/
def QuadraticControlModel.closedLoopMatrix {dx du : ℕ} (m : QuadraticControlModel dx du) :
    Matrix (Fin dx) (Fin dx) ℝ := m.plant.A - m.plant.B * m.K

/-- Discounted Stein-series value matrix of a `QuadraticControlModel`. -/
noncomputable def QuadraticControlModel.valueMatrix {dx du : ℕ}
    (m : QuadraticControlModel dx du) : Matrix (Fin dx) (Fin dx) ℝ :=
  lqrValueMatrix m.plant m.K m.Rx m.Ru m.γ

/-- Discounted value function of a `QuadraticControlModel`. -/
noncomputable def QuadraticControlModel.valueFun {dx du : ℕ}
    (m : QuadraticControlModel dx du) (v₀ : ℝ) : EuclideanSpace ℝ (Fin dx) → ℝ :=
  lqrValueFun m.valueMatrix v₀

/-- Discounted state-action Q-function of a `QuadraticControlModel`. -/
noncomputable def QuadraticControlModel.qFun {dx du : ℕ} (m : QuadraticControlModel dx du)
    (q₀ : ℝ) : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ :=
  lqrQFun m.plant m.Rx m.Ru m.valueMatrix m.γ q₀

/-- Vector-cost linear control model bundling a linear plant `(A, B)`, linear feedback gain `K`,
linear readout matrix `L ∈ ℝ^{dw × dx}`, and discount factor `γ`. -/
structure VectorCostModel (dx du dw : ℕ) where
  /-- Underlying discrete-time linear plant. -/
  plant : Optimization.LinearPlant dx du
  /-- Linear feedback gain matrix `K ∈ ℝ^{du × dx}`. -/
  K : Matrix (Fin du) (Fin dx) ℝ
  /-- Linear vector-cost matrix `L ∈ ℝ^{dw × dx}`. -/
  L : Matrix (Fin dw) (Fin dx) ℝ
  /-- Discount factor `γ ∈ ℝ`. -/
  γ : ℝ

/-- Closed-loop transition matrix `A - B K` of a `VectorCostModel`. -/
def VectorCostModel.closedLoopMatrix {dx du dw : ℕ} (m : VectorCostModel dx du dw) :
    Matrix (Fin dx) (Fin dx) ℝ := m.plant.A - m.plant.B * m.K

/-- Vector value matrix of a `VectorCostModel`. -/
noncomputable def VectorCostModel.valueMatrix {dx du dw : ℕ} (m : VectorCostModel dx du dw) :
    Matrix (Fin dw) (Fin dx) ℝ := vectorValueMatrix m.closedLoopMatrix m.L m.γ

/-- Non-degenerate 2-dimensional benchmark `QuadraticControlModel`. -/
noncomputable def benchmarkQuadModel : QuadraticControlModel 2 2 :=
  ⟨⟨(1 / 2 : ℝ) • 1, 1⟩, (1 / 4 : ℝ) • 1, 1, 1, 1 / 2⟩

/-- Non-degenerate 2-dimensional benchmark `VectorCostModel`. -/
noncomputable def benchmarkVectorModel : VectorCostModel 2 2 2 :=
  ⟨⟨(1 / 2 : ℝ) • 1, 1⟩, (1 / 4 : ℝ) • 1, 1, 1 / 2⟩

/-- Joint non-vacuity witness on `Fin 2` establishing that all hypotheses of the discounted LQR
evaluation, PD Class I Gaussian expectation recovery, PD Class II invertibility and linear
recovery, and PD Class III simulator recovery are simultaneously satisfied on a non-degenerate
2-dimensional system. -/
theorem exists_pseudoDisturbance_fin_two_witness :
    let m := benchmarkQuadModel
    let vm := benchmarkVectorModel
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    (√m.γ • m.closedLoopMatrix).IsSchurStable ∧
      m.Rx.IsSymm ∧ m.Ru.IsSymm ∧ S.PosDef ∧
      vm.closedLoopMatrix.IsSchurStable ∧ IsUnit vm.L ∧
      IsUnit (vm.γ • (vm.L * (1 - vm.γ • vm.closedLoopMatrix)⁻¹)) := by
  intro m vm S
  have hcl_eq : m.closedLoopMatrix = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [m, QuadraticControlModel.closedLoopMatrix, benchmarkQuadModel, Matrix.one_mul,
      ← sub_smul]; norm_num
  have hvm_eq : vm.closedLoopMatrix = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [vm, VectorCostModel.closedLoopMatrix, benchmarkVectorModel, Matrix.one_mul,
      ← sub_smul]; norm_num
  have hsqrt_abs : |√(1 / 2 : ℝ) * (1 / 4 : ℝ)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact lt_trans (mul_lt_of_lt_one_left (by positivity)
      (Real.sqrt_lt' (by positivity) |>.mpr (by norm_num))) (by norm_num)
  have hschur1 : (√m.γ • m.closedLoopMatrix).IsSchurStable := by
    rw [hcl_eq, smul_smul]; exact Matrix.isSchurStable_smul_one hsqrt_abs
  have hschur2 : vm.closedLoopMatrix.IsSchurStable := by
    rw [hvm_eq]; exact Matrix.isSchurStable_smul_one (by norm_num)
  exact ⟨hschur1, Matrix.isSymm_one, Matrix.isSymm_one, Matrix.PosDef.one, hschur2, isUnit_one,
    isUnit_pd2Matrix_of_isUnit vm.L (by norm_num [vm, benchmarkVectorModel])
      (by norm_num [vm, benchmarkVectorModel]) (by norm_num [vm, benchmarkVectorModel])
      hschur2 isUnit_one⟩

end ModelsAndWitnesses

end Papers.arxiv_2305_17552
