module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanshui Zhang, Hongxia Wang, "Optimization
   Methods Rooting in Optimal Control", arXiv:2312.01334v3, https://arxiv.org/abs/2312.01334v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Optimal Control Formulation for Unconstrained Optimization

This module formalizes Section 2 of Zhang and Wang (`arXiv:2312.01334v3`), which embeds an
unconstrained optimization problem $\min_x f(x)$ into a finite-horizon discrete-time optimal
control problem (OCP) with integrator dynamics $x_{k+1} = x_k + u_k$ and quadratic control weight
matrix $R$.

## Main declarations

* `ocpTrajectory`: discrete-time integrator state trajectory $x_{k+1} = x_k + u_k$.
* `ocpCost` / `ocpCostHalf`: finite-horizon OCP objective functionals with quadratic control
  penalty $\langle u_k, R u_k \rangle$ and half-weighted $\frac{1}{2}\langle u_k, R u_k \rangle$.
* `ocpCost_optimalControl_necessary`: first-order necessary optimality condition for `ocpCost`.
* `ocpCostHalf_optimalControl_necessary` / `ocpCostHalf_optimalControl_sufficient`: necessary and
  (for convex objectives) sufficient feedback control law
  $u_k = -R^{-1} \sum_{i=k+1}^{N+1} \nabla f(x_i)$.
* `IsImplicitOcpTrajectory`: implicit state-update equation induced by the optimal control law.

## Source correspondence

* `main.tex:107-124` (Eqs. (1), (3), (4)): OCP cost and state dynamics.
* `main.tex:135-138` (Remark 3): $N = 0$ single-step degeneration.
* `main.tex:140-149` (Lemma 1, Eq. (5)): optimal control strategy.
* `main.tex:151-154` (Eq. (6)): implicit state update recursion.

## Formalization notes

* In Lemma 1 (`main.tex:140-145`, Eq. (5)), minimizing Eq. (3) with unscaled $u_k^\top R u_k$
  yields $u_k = -\frac{1}{2} R^{-1} \sum_{i=k+1}^{N+1} f'(x_i)$ rather than
  $u_k = -R^{-1} \sum_{i=k+1}^{N+1} f'(x_i)$ due to $\nabla_{u_k}(u_k^\top R u_k) = 2 R u_k$;
  the exact formula Eq. (5) holds under the half-weighted LQR energy
  $\frac{1}{2} u_k^\top R u_k$ (`ocpCostHalf`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01334

open scoped InnerProductSpace Matrix

/-- Discrete-time integrator state trajectory $x_k = x_0 + \sum_{j=0}^{k-1} u_j$ satisfying
$x_{k+1} = x_k + u_k$. -/
def ocpTrajectory {E : Type*} [AddCommMonoid E] (x₀ : E) (u : ℕ → E) (k : ℕ) : E :=
  x₀ + ∑ j ∈ Finset.range k, u j

lemma ocpTrajectory_def {E : Type*} [AddCommMonoid E] (x₀ : E) (u : ℕ → E) (k : ℕ) :
    ocpTrajectory x₀ u k = x₀ + ∑ j ∈ Finset.range k, u j :=
  rfl

@[simp]
lemma ocpTrajectory_zero {E : Type*} [AddCommMonoid E] (x₀ : E) (u : ℕ → E) :
    ocpTrajectory x₀ u 0 = x₀ := by
  simp [ocpTrajectory_def]

@[simp]
lemma ocpTrajectory_succ {E : Type*} [AddCommMonoid E] (x₀ : E) (u : ℕ → E) (k : ℕ) :
    ocpTrajectory x₀ u (k + 1) = ocpTrajectory x₀ u k + u k := by
  simp [ocpTrajectory_def, Finset.sum_range_succ, add_assoc]

/-- Perturbing the control at stage `k` by `d` leaves states `i ≤ k` unchanged and translates all
subsequent states `i > k` by `d`. -/
theorem ocpTrajectory_update_add {E : Type*} [AddCommGroup E]
    (x₀ : E) (u : ℕ → E) (k : ℕ) (d : E) (i : ℕ) :
    ocpTrajectory x₀ (Function.update u k (u k + d)) i =
      if k < i then ocpTrajectory x₀ u i + d else ocpTrajectory x₀ u i := by
  classical
  simp only [ocpTrajectory_def]
  split_ifs with hki
  · have hmem : k ∈ Finset.range i := Finset.mem_range.mpr hki
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j ↦ u j) hmem]
    simp only [Function.update_self]
    have hsum : ∑ j ∈ (Finset.range i).erase k, Function.update u k (u k + d) j =
        ∑ j ∈ (Finset.range i).erase k, u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]
    abel
  · have hsum : ∑ j ∈ Finset.range i, Function.update u k (u k + d) j =
        ∑ j ∈ Finset.range i, u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := by
        intro h
        subst h
        exact hki (Finset.mem_range.mp hj)
      rw [Function.update_of_ne hjk]
    rw [hsum]

/-- Action of an `n × n` real matrix on `EuclideanSpace ℝ (Fin n)`. -/
def mulVecEuc {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (R *ᵥ v.ofLp)

lemma mulVecEuc_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R v = WithLp.toLp 2 (R *ᵥ v.ofLp) :=
  rfl

@[simp]
lemma mulVecEuc_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    mulVecEuc R 0 = 0 := by
  ext i
  simp [mulVecEuc_def]

@[simp]
lemma mulVecEuc_add {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R (u + v) = mulVecEuc R u + mulVecEuc R v := by
  ext i
  simp [mulVecEuc_def, Matrix.mulVec_add]

@[simp]
lemma mulVecEuc_smul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R (c • v) = c • mulVecEuc R v := by
  ext i
  simp [mulVecEuc_def, Matrix.mulVec_smul]

lemma inner_mulVecEuc_eq_dotProduct {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, mulVecEuc R v⟫_ℝ = star u.ofLp ⬝ᵥ (R *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma inner_mulVecEuc_symm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, mulVecEuc R v⟫_ℝ = ⟪mulVecEuc R u, v⟫_ℝ := by
  have hcomm : ⟪mulVecEuc R u, v⟫_ℝ = ⟪v, mulVecEuc R u⟫_ℝ := real_inner_comm _ _
  rw [hcomm]
  simp only [inner_mulVecEuc_eq_dotProduct]
  have hRT : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : R j i = R i j := by
    have := congr_fun (congr_fun hRT i) j
    simpa using this
  rw [hji]
  ring

lemma inner_mulVecEuc_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < ⟪u, mulVecEuc R u⟫_ℝ := by
  rw [inner_mulVecEuc_eq_dotProduct]
  have hu' : u.ofLp ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective _ h)
  exact hR.dotProduct_mulVec_pos hu'

lemma inner_mulVecEuc_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪u, mulVecEuc R u⟫_ℝ := by
  by_cases hu : u = 0
  · subst hu
    simp
  · exact (inner_mulVecEuc_pos hR hu).le

lemma mulVecEuc_inv_mulVecEuc {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R⁻¹ (mulVecEuc R u) = u := by
  ext i
  have hunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  simp [mulVecEuc_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hunit]

lemma mulVecEuc_mulVecEuc_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R (mulVecEuc R⁻¹ u) = u := by
  ext i
  have hunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  simp [mulVecEuc_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hunit]

lemma mulVecEuc_eq_zero_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    mulVecEuc R u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := congr_arg (mulVecEuc R⁻¹) h
  simpa [mulVecEuc_inv_mulVecEuc hR] using h1

/-- Finite-horizon optimal control cost functional
$J(x_0, u) = \sum_{k=0}^N [f(x_k) + \langle u_k, R u_k \rangle] + f(x_{N+1})$. -/
noncomputable def ocpCost {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), (f (ocpTrajectory x₀ u k) + ⟪u k, mulVecEuc R (u k)⟫_ℝ)) +
    f (ocpTrajectory x₀ u (N + 1))

lemma ocpCost_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCost f R N x₀ u =
      (∑ k ∈ Finset.range (N + 1), (f (ocpTrajectory x₀ u k) + ⟪u k, mulVecEuc R (u k)⟫_ℝ)) +
        f (ocpTrajectory x₀ u (N + 1)) :=
  rfl

/-- Half-weighted quadratic control cost functional
$J_{1/2}(x_0, u) = \sum_{k=0}^N [f(x_k) + \frac{1}{2}\langle u_k, R u_k \rangle] + f(x_{N+1})$. -/
noncomputable def ocpCostHalf {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k ∈ Finset.range (N + 1),
    (f (ocpTrajectory x₀ u k) + (1 / 2 : ℝ) * ⟪u k, mulVecEuc R (u k)⟫_ℝ)) +
    f (ocpTrajectory x₀ u (N + 1))

lemma ocpCostHalf_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCostHalf f R N x₀ u =
      (∑ k ∈ Finset.range (N + 1),
        (f (ocpTrajectory x₀ u k) + (1 / 2 : ℝ) * ⟪u k, mulVecEuc R (u k)⟫_ℝ)) +
        f (ocpTrajectory x₀ u (N + 1)) :=
  rfl

/-- For horizon $N = 0$, the OCP cost degenerates into the single-step problem
$f(x_0) + \langle u_0, R u_0 \rangle + f(x_0 + u_0)$. -/
theorem ocpCost_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCost f R 0 x₀ u = f x₀ + ⟪u 0, mulVecEuc R (u 0)⟫_ℝ + f (x₀ + u 0) := by
  simp [ocpCost_def]

private lemma hasDerivAt_quad_perturbation {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsHermitian) (u₀ d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ⟪u₀ + t • d, mulVecEuc R (u₀ + t • d)⟫_ℝ)
      (2 * ⟪mulVecEuc R u₀, d⟫_ℝ) 0 := by
  have hexp : (fun t : ℝ ↦ ⟪u₀ + t • d, mulVecEuc R (u₀ + t • d)⟫_ℝ) =
      fun t : ℝ ↦ ⟪u₀, mulVecEuc R u₀⟫_ℝ + t * (2 * ⟪mulVecEuc R u₀, d⟫_ℝ) +
        t ^ 2 * ⟪d, mulVecEuc R d⟫_ℝ := by
    ext t
    rw [mulVecEuc_add, mulVecEuc_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hsym1 : ⟪u₀, mulVecEuc R d⟫_ℝ = ⟪mulVecEuc R u₀, d⟫_ℝ := inner_mulVecEuc_symm hR u₀ d
    have hsym2 : ⟪d, mulVecEuc R u₀⟫_ℝ = ⟪mulVecEuc R u₀, d⟫_ℝ :=
      real_inner_comm (mulVecEuc R u₀) d
    simp only [conj_trivial]
    rw [hsym1, hsym2]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun t : ℝ ↦ ⟪u₀, mulVecEuc R u₀⟫_ℝ + t * (2 * ⟪mulVecEuc R u₀, d⟫_ℝ))
      (2 * ⟪mulVecEuc R u₀, d⟫_ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ⟪mulVecEuc R u₀, d⟫_ℝ)).const_add
      ⟪u₀, mulVecEuc R u₀⟫_ℝ
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ⟪d, mulVecEuc R d⟫_ℝ) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ⟪d, mulVecEuc R d⟫_ℝ)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_state_perturbation {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f (gradF x) x)
    (d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪gradF x, d⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradF x))
      (x + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp

private lemma ocpCost_sum_reindexed {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCost f R N x₀ u =
      (∑ i ∈ Finset.range (N + 2), f (ocpTrajectory x₀ u i)) +
        ∑ j ∈ Finset.range (N + 1), ⟪u j, mulVecEuc R (u j)⟫_ℝ := by
  rw [ocpCost_def, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun i ↦ f (ocpTrajectory x₀ u i)) (N + 1)]
  ring

private lemma ocpCostHalf_sum_reindexed {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCostHalf f R N x₀ u =
      (∑ i ∈ Finset.range (N + 2), f (ocpTrajectory x₀ u i)) +
        ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪u j, mulVecEuc R (u j)⟫_ℝ := by
  rw [ocpCostHalf_def, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun i ↦ f (ocpTrajectory x₀ u i)) (N + 1)]
  ring

/-- Directional derivative of `ocpCost` with respect to a perturbation of `u k` (`k ≤ N`). -/
theorem hasDerivAt_ocpCost_update {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (gradF x) x)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : k ≤ N) (d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ocpCost f R N x₀ (Function.update u k (u k + t • d)))
      ⟪(2 : ℝ) • mulVecEuc R (u k) +
        ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i), d⟫_ℝ 0 := by
  classical
  have hdecomp :
      (fun t : ℝ ↦ ocpCost f R N x₀ (Function.update u k (u k + t • d))) =
        fun t : ℝ ↦
          (∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i)) +
          (∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d)) +
          (∑ j ∈ (Finset.range (N + 1)).erase k, ⟪u j, mulVecEuc R (u j)⟫_ℝ) +
          ⟪u k + t • d, mulVecEuc R (u k + t • d)⟫_ℝ := by
    ext t
    rw [ocpCost_sum_reindexed]
    have hsplit : Finset.range (N + 2) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) (N + 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (N + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ i ∈ Finset.range (k + 1),
        f (ocpTrajectory x₀ (Function.update u k (u k + t • d)) i) =
        ∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ocpTrajectory_update_add, ite_eq_right]
      simp only [Finset.mem_range] at hi
      omega
    have hs2 : ∑ i ∈ Finset.Icc (k + 1) (N + 1),
        f (ocpTrajectory x₀ (Function.update u k (u k + t • d)) i) =
        ∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ocpTrajectory_update_add, ite_eq_left]
      simp only [Finset.mem_Icc] at hi
      omega
    have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [hs1, hs2, ← Finset.add_sum_erase _ _ hkmem, Function.update_self]
    have hs3 : ∑ j ∈ (Finset.range (N + 1)).erase k,
        ⟪Function.update u k (u k + t • d) j,
          mulVecEuc R (Function.update u k (u k + t • d) j)⟫_ℝ =
        ∑ j ∈ (Finset.range (N + 1)).erase k, ⟪u j, mulVecEuc R (u j)⟫_ℝ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hs3]
    ring
  rw [hdecomp]
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d))
      (∑ i ∈ Finset.Icc (k + 1) (N + 1), ⟪gradF (ocpTrajectory x₀ u i), d⟫_ℝ) 0 := by
    convert HasDerivAt.sum
      (fun i (_ : i ∈ Finset.Icc (k + 1) (N + 1)) ↦
        hasDerivAt_state_perturbation (hf (ocpTrajectory x₀ u i)) d) using 1
    ext t
    exact (Finset.sum_apply t (Finset.Icc (k + 1) (N + 1))
      (fun i t ↦ f (ocpTrajectory x₀ u i + t • d))).symm
  have hd_quad := hasDerivAt_quad_perturbation hR (u k) d
  have htot := ((hd_sum.const_add (∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i))).add_const
    (∑ j ∈ (Finset.range (N + 1)).erase k, ⟪u j, mulVecEuc R (u j)⟫_ℝ)).add hd_quad
  convert htot using 1
  rw [inner_add_left, inner_smul_left, sum_inner]
  simp only [conj_trivial]
  ring

/-- Directional derivative of `ocpCostHalf` with respect to a perturbation of `u k` (`k ≤ N`). -/
theorem hasDerivAt_ocpCostHalf_update {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (gradF x) x)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : k ≤ N) (d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ocpCostHalf f R N x₀ (Function.update u k (u k + t • d)))
      ⟪mulVecEuc R (u k) +
        ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i), d⟫_ℝ 0 := by
  classical
  have hdecomp :
      (fun t : ℝ ↦ ocpCostHalf f R N x₀ (Function.update u k (u k + t • d))) =
        fun t : ℝ ↦
          (∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i)) +
          (∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d)) +
          (∑ j ∈ (Finset.range (N + 1)).erase k, (1 / 2 : ℝ) * ⟪u j, mulVecEuc R (u j)⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪u k + t • d, mulVecEuc R (u k + t • d)⟫_ℝ := by
    ext t
    rw [ocpCostHalf_sum_reindexed]
    have hsplit : Finset.range (N + 2) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) (N + 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (N + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ i ∈ Finset.range (k + 1),
        f (ocpTrajectory x₀ (Function.update u k (u k + t • d)) i) =
        ∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ocpTrajectory_update_add, ite_eq_right]
      simp only [Finset.mem_range] at hi
      omega
    have hs2 : ∑ i ∈ Finset.Icc (k + 1) (N + 1),
        f (ocpTrajectory x₀ (Function.update u k (u k + t • d)) i) =
        ∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ocpTrajectory_update_add, ite_eq_left]
      simp only [Finset.mem_Icc] at hi
      omega
    have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [hs1, hs2, ← Finset.add_sum_erase _ _ hkmem, Function.update_self]
    have hs3 : ∑ j ∈ (Finset.range (N + 1)).erase k,
        (1 / 2 : ℝ) * ⟪Function.update u k (u k + t • d) j,
          mulVecEuc R (Function.update u k (u k + t • d) j)⟫_ℝ =
        ∑ j ∈ (Finset.range (N + 1)).erase k, (1 / 2 : ℝ) * ⟪u j, mulVecEuc R (u j)⟫_ℝ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hs3]
    ring
  rw [hdecomp]
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ i ∈ Finset.Icc (k + 1) (N + 1), f (ocpTrajectory x₀ u i + t • d))
      (∑ i ∈ Finset.Icc (k + 1) (N + 1), ⟪gradF (ocpTrajectory x₀ u i), d⟫_ℝ) 0 := by
    convert HasDerivAt.sum
      (fun i (_ : i ∈ Finset.Icc (k + 1) (N + 1)) ↦
        hasDerivAt_state_perturbation (hf (ocpTrajectory x₀ u i)) d) using 1
    ext t
    exact (Finset.sum_apply t (Finset.Icc (k + 1) (N + 1))
      (fun i t ↦ f (ocpTrajectory x₀ u i + t • d))).symm
  have hd_quad := (hasDerivAt_quad_perturbation hR (u k) d).const_mul (1 / 2 : ℝ)
  have htot := ((hd_sum.const_add (∑ i ∈ Finset.range (k + 1), f (ocpTrajectory x₀ u i))).add_const
    (∑ j ∈ (Finset.range (N + 1)).erase k, (1 / 2 : ℝ) * ⟪u j, mulVecEuc R (u j)⟫_ℝ)).add hd_quad
  convert htot using 1
  rw [inner_add_left, sum_inner]
  ring

/-- First-order necessary optimality condition for `ocpCost` (Eq. (3)): any global
minimizer satisfies $u_k = -\frac{1}{2} R^{-1} \sum_{i=k+1}^{N+1} \nabla f(x_i)$. -/
theorem ocpCost_optimalControl_necessary {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (gradF x) x)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hmin : ∀ v, ocpCost f R N x₀ u ≤ ocpCost f R N x₀ v)
    {k : ℕ} (hk : k ≤ N) :
    u k = -(1 / 2 : ℝ) •
      mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
  set v := (2 : ℝ) • mulVecEuc R (u k) +
    ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)
  have hloc : IsLocalMin
      (fun t : ℝ ↦ ocpCost f R N x₀ (Function.update u k (u k + t • v))) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa using hmin (Function.update u k (u k + t • v))
  have hzero : v = 0 := by
    have h0 : ⟪v, v⟫_ℝ = 0 :=
      (hasDerivAt_ocpCost_update hf hR.isHermitian N x₀ u hk v).deriv ▸ hloc.deriv_eq_zero
    exact inner_self_eq_zero.mp h0
  have hRu : mulVecEuc R (u k) =
      -(1 / 2 : ℝ) • ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i) := by
    have h1 := eq_neg_of_add_eq_zero_left hzero
    calc
      mulVecEuc R (u k) = (1 / 2 : ℝ) • ((2 : ℝ) • mulVecEuc R (u k)) := by
        rw [smul_smul]
        norm_num
      _ = (1 / 2 : ℝ) • (-∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
        rw [h1]
      _ = -(1 / 2 : ℝ) • ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i) := by
        rw [smul_neg, neg_smul]
  calc
    u k = mulVecEuc R⁻¹ (mulVecEuc R (u k)) := (mulVecEuc_inv_mulVecEuc hR (u k)).symm
    _ = mulVecEuc R⁻¹
          (-(1 / 2 : ℝ) • ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
        rw [hRu]
    _ = -(1 / 2 : ℝ) •
          mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
        rw [mulVecEuc_smul]

/-- Lemma 1 (Eq. (5)) under the standard half-weighted control energy `ocpCostHalf`:
any optimal control strategy satisfies $u_k = -R^{-1} \sum_{i=k+1}^{N+1} \nabla f(x_i)$. -/
theorem ocpCostHalf_optimalControl_necessary {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (gradF x) x)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hmin : ∀ v, ocpCostHalf f R N x₀ u ≤ ocpCostHalf f R N x₀ v)
    {k : ℕ} (hk : k ≤ N) :
    u k = -mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
  set v := mulVecEuc R (u k) +
    ∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)
  have hloc : IsLocalMin
      (fun t : ℝ ↦ ocpCostHalf f R N x₀ (Function.update u k (u k + t • v))) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa using hmin (Function.update u k (u k + t • v))
  have hzero : v = 0 := by
    have h0 : ⟪v, v⟫_ℝ = 0 :=
      (hasDerivAt_ocpCostHalf_update hf hR.isHermitian N x₀ u hk v).deriv ▸ hloc.deriv_eq_zero
    exact inner_self_eq_zero.mp h0
  have hRu : mulVecEuc R (u k) =
      -∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i) :=
    eq_neg_of_add_eq_zero_left hzero
  calc
    u k = mulVecEuc R⁻¹ (mulVecEuc R (u k)) := (mulVecEuc_inv_mulVecEuc hR (u k)).symm
    _ = mulVecEuc R⁻¹ (-∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
        rw [hRu]
    _ = -mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)) := by
        rw [← neg_one_smul ℝ, mulVecEuc_smul, neg_one_smul]

private lemma convex_sub_ge_inner_grad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hf : ∀ x, HasGradientAt f (gradF x) x)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪gradF x, y - x⟫_ℝ ≤ f y - f x := by
  by_contra hlt
  push Not at hlt
  set δ := ⟪gradF x, y - x⟫_ℝ - (f y - f x)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradF x, y - x⟫_ℝ 0 :=
    hasDerivAt_state_perturbation (hf x) (y - x)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  rcases Metric.tendsto_nhdsWithin_nhds.mp hd (δ / 2) (half_pos hδ) with ⟨r, hr_pos, hr⟩
  set t := min (r / 2) (1 / 2 : ℝ)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_le1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have ht_dist : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hslope := hr ht_pos.ne' ht_dist
  rw [Real.dist_eq, abs_lt] at hslope
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hconv_ineq : f (x + t • (y - x)) ≤ f x + t * (f y - f x) := by
    rw [hcomb]
    have h1 := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h1
    linarith
  have hslope_lb : (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
    rw [div_le_iff₀ ht_pos]
    linarith
  have hleft := hslope.1
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hleft
  have hdiv : (f (x + t • (y - x)) - f x) / t = t⁻¹ * (f (x + t • (y - x)) - f x) :=
    div_eq_inv_mul _ _
  linarith

/-- Sufficiency of the control law Eq. (5) for global optimality of `ocpCostHalf` when
$f$ is convex and $R$ is positive definite. -/
theorem ocpCostHalf_optimalControl_sufficient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hf : ∀ x, HasGradientAt f (gradF x) x)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hlaw : ∀ k ≤ N,
      u k = -mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i)))
    (v : ℕ → EuclideanSpace ℝ (Fin n)) :
    ocpCostHalf f R N x₀ u ≤ ocpCostHalf f R N x₀ v := by
  rw [ocpCostHalf_sum_reindexed, ocpCostHalf_sum_reindexed]
  have hf_sum : ∑ i ∈ Finset.range (N + 2),
      ⟪gradF (ocpTrajectory x₀ u i), ocpTrajectory x₀ v i - ocpTrajectory x₀ u i⟫_ℝ ≤
      (∑ i ∈ Finset.range (N + 2), f (ocpTrajectory x₀ v i)) -
        ∑ i ∈ Finset.range (N + 2), f (ocpTrajectory x₀ u i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ convex_sub_ge_inner_grad hconv hf _ _
  have hquad_nonneg : 0 ≤ ∑ k ∈ Finset.range (N + 1),
      (1 / 2 : ℝ) * ⟪v k - u k, mulVecEuc R (v k - u k)⟫_ℝ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by norm_num) (inner_mulVecEuc_nonneg hR _)
  have hquad_id : ∀ k ∈ Finset.range (N + 1),
      (1 / 2 : ℝ) * ⟪v k, mulVecEuc R (v k)⟫_ℝ - (1 / 2 : ℝ) * ⟪u k, mulVecEuc R (u k)⟫_ℝ =
        ⟪mulVecEuc R (u k), v k - u k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪v k - u k, mulVecEuc R (v k - u k)⟫_ℝ := by
    intro k _
    have hsub : v k - u k = v k + (-1 : ℝ) • u k := by
      rw [neg_one_smul, sub_eq_add_neg]
    have hexp : ⟪v k - u k, mulVecEuc R (v k - u k)⟫_ℝ =
        ⟪v k, mulVecEuc R (v k)⟫_ℝ - 2 * ⟪mulVecEuc R (u k), v k⟫_ℝ +
          ⟪u k, mulVecEuc R (u k)⟫_ℝ := by
      rw [hsub, mulVecEuc_add, mulVecEuc_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      have hsym1 : ⟪v k, mulVecEuc R (u k)⟫_ℝ = ⟪mulVecEuc R (u k), v k⟫_ℝ :=
        real_inner_comm _ _
      have hsym2 : ⟪u k, mulVecEuc R (v k)⟫_ℝ = ⟪mulVecEuc R (u k), v k⟫_ℝ :=
        inner_mulVecEuc_symm hR.isHermitian (u k) (v k)
      simp only [conj_trivial]
      rw [hsym1, hsym2]
      ring
    rw [hexp, inner_sub_right, inner_mulVecEuc_symm hR.isHermitian (u k) (u k)]
    ring
  have hsum_parts :
      ∑ i ∈ Finset.range (N + 2),
        ⟪gradF (ocpTrajectory x₀ u i), ocpTrajectory x₀ v i - ocpTrajectory x₀ u i⟫_ℝ =
      ∑ k ∈ Finset.range (N + 1),
        ⟪∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i), v k - u k⟫_ℝ := by
    have hdiff : ∀ i : ℕ,
        ocpTrajectory x₀ v i - ocpTrajectory x₀ u i = ∑ k ∈ Finset.range i, (v k - u k) := by
      intro i
      simp only [ocpTrajectory_def, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
    simp_rw [hdiff, inner_sum]
    rw [Finset.sum_sigma']
    simp_rw [sum_inner]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro _ _
      rfl
  have hvanish : ∀ k ∈ Finset.range (N + 1),
      ⟪∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i), v k - u k⟫_ℝ +
        ⟪mulVecEuc R (u k), v k - u k⟫_ℝ = 0 := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hlaw k hk', ← neg_one_smul ℝ, mulVecEuc_smul, mulVecEuc_mulVecEuc_inv hR,
      inner_smul_left]
    simp only [conj_trivial]
    ring
  have hqsum : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪v k, mulVecEuc R (v k)⟫_ℝ -
      ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪u k, mulVecEuc R (u k)⟫_ℝ =
      (∑ k ∈ Finset.range (N + 1), ⟪mulVecEuc R (u k), v k - u k⟫_ℝ) +
        ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪v k - u k, mulVecEuc R (v k - u k)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hquad_id
  have hzero_sum :
      (∑ k ∈ Finset.range (N + 1),
        ⟪∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (ocpTrajectory x₀ u i), v k - u k⟫_ℝ) +
      ∑ k ∈ Finset.range (N + 1), ⟪mulVecEuc R (u k), v k - u k⟫_ℝ = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hvanish
  rw [hsum_parts] at hf_sum
  linarith [hf_sum, hquad_nonneg, hqsum, hzero_sum]

/-- Implicit state-update relation (Eq. (6)):
$x_{k+1} = x_k - R^{-1} \sum_{i=k+1}^{N+1} \nabla f(x_i)$ for $k = 0, \dots, N$. -/
def IsImplicitOcpTrajectory {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k ≤ N,
    x (k + 1) = x k - mulVecEuc R⁻¹ (∑ i ∈ Finset.Icc (k + 1) (N + 1), gradF (x i))

/-- A stationary trajectory $x_k \equiv x_*$ solves the implicit OCP update relation for a
positive definite weight $R$ if and only if $\nabla f(x_*) = 0$. -/
theorem isImplicitOcpTrajectory_const_iff {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (N : ℕ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsImplicitOcpTrajectory gradF R N (fun _ ↦ xStar) ↔ gradF xStar = 0 := by
  have hRinv : R⁻¹.PosDef := hR.inv
  refine ⟨fun h ↦ ?_, fun hgrad k _ ↦ ?_⟩
  · have h0 := h 0 (Nat.zero_le N)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel] at h0
    rw [← Nat.cast_smul_eq_nsmul ℝ (N + 1)] at h0
    have hmul0 : mulVecEuc R⁻¹ (((N + 1 : ℕ) : ℝ) • gradF xStar) = 0 := by
      have : xStar - mulVecEuc R⁻¹ (((N + 1 : ℕ) : ℝ) • gradF xStar) = xStar := h0.symm
      exact sub_eq_self.mp this
    rw [mulVecEuc_eq_zero_iff hRinv, smul_eq_zero] at hmul0
    rcases hmul0 with hN | hg
    · exfalso
      exact Nat.cast_add_one_ne_zero N (by simpa using hN)
    · exact hg
  · simp [hgrad]

end Papers.arxiv_2312_01334

end
