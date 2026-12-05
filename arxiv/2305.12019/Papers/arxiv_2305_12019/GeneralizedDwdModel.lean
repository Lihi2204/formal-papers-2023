module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Distance Weighted Discrimination: Primal, Dual, KKT, and Dual Lower Bounds

This module formalizes Section 2 of Amruth and Lam (`arXiv:2305.12019`):

1. **Data, Separating Hyperplanes, and Models**: binary classification data `(X, y)` with
   `yᵢ ∈ {-1, +1}`, signed data matrix `Z = X diag(y)`, separating hyperplane
   `H = {x | ⟪w, x⟫ + β = 0}`, Support Vector Machine (`\eqref{eq-svm}`), standard DWD
   (`\eqref{eq-dwd}`), and Generalized DWD (`\eqref{eq-primal}`) with barrier `θ_q` and weights `e`.
2. **Lagrangian, Dual Derivation (`Proposition 1`), Weak Duality, and KKT Conditions**: exact
   Lagrangian splitting, conjugate constant `κ = ((q + 1) / q) q^(1 / (q + 1))`, dual problem
   (`\eqref{eq-dual}`, Proposition 1), Fenchel–Young equality characterization, weak duality,
   strict interior feasibility (Slater's condition), KKT optimality conditions
   (`\eqref{eq-optimality}`), zero duality gap, and KKT characterization from zero gap. (The full
   coordinatewise minimax derivation, optimal existence, Slater KKT necessity, and `Proposition 2`
   are formalized in `GeneralizedDwdDuality.lean`.)

## Main declarations

* **Models & objectives**: `signedDataMatrix`, `IsBinaryLabels`, `dwdHyperplane`,
  `IsSvmFeasible`, `svmObj`, `dwdBarrier`, `IsPrimalFeasible`, `primalObj`, `primalObjEReal`.
* **Lagrangian, dual & KKT**: `dwdLagrangian`, `dualKappa`, `IsDualFeasible`, `dualPsi`,
  `dualObj`, `IsDwdKKT`, `scalar_barrier_young_le`, `scalar_barrier_young_eq_iff`,
  `weak_duality`, `weak_duality_dualObj`, `exists_strict_primal_feasible`,
  `exists_strict_dual_feasible`, `IsDwdKKT.duality_gap_zero`, `IsDwdKKT.primal_optimal`,
  `IsDwdKKT.dual_optimal`, `IsDwdKKT.dualObj_optimal`,
  `IsPrimalFeasible.isDwdKKT_of_duality_gap_zero`, `exists_dwdKKT_witness_fin2`.

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019`, Section 2):
* `\label{eq-r}`, `\label{eq-primal}`: `signedDataMatrix`,
  `IsSvmFeasible`, `svmObj`, `dwdBarrier`, `IsPrimalFeasible`, `primalObj`.
* Proposition 1 & `\label{eq-optimality}`: `dwdLagrangian`, `dualKappa`,
  `IsDualFeasible`, `dualPsi`, `dualObj`, `IsDwdKKT`, `weak_duality`, `IsDwdKKT.duality_gap_zero`,
  `IsDwdKKT.primal_optimal`, `IsDwdKKT.dual_optimal`,
  `IsPrimalFeasible.isDwdKKT_of_duality_gap_zero`.

## Formalization Notes

None in Section 2 (binary class nonemptiness `∃ i, y i = 1` and `∃ j, y j = -1` is made explicit).
-/

public section

namespace Papers.arxiv_2305_12019

open Finset Matrix Real
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-! ### 1. Training data, separating hyperplanes, SVM, and Generalized DWD -/

/-- Binary class-label predicate `yᵢ ∈ {-1, +1}` for `y : Fin n → ℝ`. -/
@[expose] def IsBinaryLabels {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, y i = 1 ∨ y i = -1

theorem isBinaryLabels_def {n : ℕ} (y : Fin n → ℝ) :
    IsBinaryLabels y ↔ ∀ i : Fin n, y i = 1 ∨ y i = -1 :=
  Iff.rfl

theorem IsBinaryLabels.sq_eq_one {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryLabels y) (i : Fin n) :
    y i ^ 2 = 1 := by
  rcases hy i with h | h <;> simp [h]

theorem IsBinaryLabels.abs_eq_one {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryLabels y) (i : Fin n) :
    |y i| = 1 := by
  rcases hy i with h | h <;> simp [h]

/-- Signed data matrix `Z = X * diag(y) ∈ ℝ^{d × n}`. -/
@[expose] def signedDataMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  X * Matrix.diagonal y

theorem signedDataMatrix_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    signedDataMatrix X y = X * Matrix.diagonal y :=
  rfl

@[simp, grind =]
theorem signedDataMatrix_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (j : Fin d) (i : Fin n) :
    signedDataMatrix X y j i = X j i * y i := by
  simp [signedDataMatrix, Matrix.mul_diagonal]

/-- Separating hyperplane `H = {x ∈ ℝ^d | ⟪w, x⟫ + β = 0}`. -/
@[expose] def dwdHyperplane {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪w, x⟫ + β = 0}

theorem mem_dwdHyperplane_iff {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dwdHyperplane w β ↔ ⟪w, x⟫ + β = 0 :=
  Iff.rfl

/-- Feasibility predicate for the Support Vector Machine model:
`Zᵀ w + β y + ξ ≥ δ 𝟏`, `ξ ≥ 0`, and `‖w‖² ≤ 1`. -/
@[expose] def IsSvmFeasible {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ : Fin n → ℝ) (δ : ℝ) : Prop :=
  (∀ i : Fin n, δ ≤ (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i) ∧
    (∀ i : Fin n, 0 ≤ ξ i) ∧
    ‖w‖ ^ 2 ≤ 1

theorem isSvmFeasible_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ : Fin n → ℝ) (δ : ℝ) :
    IsSvmFeasible Z y w β ξ δ ↔
      (∀ i : Fin n, δ ≤ (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i) ∧
        (∀ i : Fin n, 0 ≤ ξ i) ∧
        ‖w‖ ^ 2 ≤ 1 :=
  Iff.rfl

/-- Support Vector Machine objective `δ - C ⟪𝟏, ξ⟫`. -/
@[expose] def svmObj {n : ℕ} (C : ℝ) (ξ : Fin n → ℝ) (δ : ℝ) : ℝ :=
  δ - C * ∑ i : Fin n, ξ i

theorem svmObj_def {n : ℕ} (C : ℝ) (ξ : Fin n → ℝ) (δ : ℝ) :
    svmObj C ξ δ = δ - C * ∑ i : Fin n, ξ i :=
  rfl

/-- Extended-real Generalized DWD barrier function `θ_q(t) = t^(-q)` for `t > 0` and `+∞` for
`t ≤ 0`. -/
@[expose] def dwdBarrier (q : ℝ) (t : ℝ) : EReal :=
  if 0 < t then ((t ^ (-q) : ℝ) : EReal) else ⊤

theorem dwdBarrier_def (q t : ℝ) :
    dwdBarrier q t = if 0 < t then ((t ^ (-q) : ℝ) : EReal) else ⊤ :=
  rfl

@[simp, grind =]
theorem dwdBarrier_of_pos {q t : ℝ} (ht : 0 < t) :
    dwdBarrier q t = ((t ^ (-q) : ℝ) : EReal) := by
  simp [dwdBarrier, ht]

@[simp, grind =]
theorem dwdBarrier_of_nonpos {q t : ℝ} (ht : t ≤ 0) :
    dwdBarrier q t = ⊤ := by
  simp [dwdBarrier, not_lt.mpr ht]

theorem dwdBarrier_ne_bot (q t : ℝ) : dwdBarrier q t ≠ ⊥ := by
  by_cases ht : 0 < t <;> simp [dwdBarrier, ht]

/-- Primal feasible region `F_P` of Generalized DWD:
`Zᵀ w + β y + ξ - r = 0`, `‖w‖ ≤ 1`, `ξ ≥ 0`, and `r > 0`. -/
@[expose] def IsPrimalFeasible {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
    ‖w‖ ≤ 1 ∧
    (∀ i : Fin n, 0 ≤ ξ i) ∧
    (∀ i : Fin n, 0 < r i)

theorem isPrimalFeasible_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsPrimalFeasible Z y r ξ w β ↔
      (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
        ‖w‖ ≤ 1 ∧
        (∀ i : Fin n, 0 ≤ ξ i) ∧
        (∀ i : Fin n, 0 < r i) :=
  Iff.rfl

/-- Real-valued Generalized DWD primal objective `Φ(r, ξ) = ∑ᵢ rᵢ^(-q) + C ⟪e, ξ⟫` on `r > 0`. -/
@[expose] def primalObj {n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (r i) ^ (-q)) + C * ∑ i : Fin n, e i * ξ i

theorem primalObj_def {n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ) :
    primalObj q C e r ξ = (∑ i : Fin n, (r i) ^ (-q)) + C * ∑ i : Fin n, e i * ξ i :=
  rfl

/-- Extended-real Generalized DWD primal objective `∑ᵢ θ_q(rᵢ) + C ⟪e, ξ⟫`. -/
@[expose] def primalObjEReal {n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ) : EReal :=
  (∑ i : Fin n, dwdBarrier q (r i)) + ((C * ∑ i : Fin n, e i * ξ i : ℝ) : EReal)

theorem primalObjEReal_def {n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ) :
    primalObjEReal q C e r ξ =
      (∑ i : Fin n, dwdBarrier q (r i)) + ((C * ∑ i : Fin n, e i * ξ i : ℝ) : EReal) :=
  rfl

/-- At `q = 1` and `e = 1`, `primalObj` specializes to the standard DWD objective
`∑ᵢ 1 / rᵢ + C ⟪𝟏, ξ⟫`. -/
theorem primalObj_one_eq_standardDwd {n : ℕ} (C : ℝ) (r ξ : Fin n → ℝ) :
    primalObj 1 C (fun _ ↦ 1) r ξ = (∑ i : Fin n, (r i)⁻¹) + C * ∑ i : Fin n, ξ i := by
  simp [primalObj, Real.rpow_neg_one]

/-- Strictly interior primal point `(r, ξ, w, β) = (𝟏, 𝟏, 0, 0)` in `F_P`. -/
theorem exists_strict_primal_feasible {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    IsPrimalFeasible Z y (fun _ ↦ 1) (fun _ ↦ 1) 0 0 := by
  refine ⟨fun i ↦ ?_, by simp, fun _ ↦ zero_le_one, fun _ ↦ zero_lt_one⟩
  simp

/-! ### 2. Lagrangian, Dual Problem (`Proposition 1`), Weak/Strong Duality, and KKT -/

private lemma inner_toLp_mulVec {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ) :
    ⟪w, WithLp.toLp 2 (Z *ᵥ α)⟫ = ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i := by
  rw [PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ x : Fin d, (∑ x_1 : Fin n, Z x x_1 * α x_1) * w.ofLp x
      = ∑ x : Fin d, ∑ x_1 : Fin n, α x_1 * (Z x x_1 * w.ofLp x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
    _ = ∑ i : Fin n, α i * ∑ j : Fin d, Z j i * w.ofLp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

/-- Dual scaling constant `κ = ((q + 1) / q) * q^(1 / (q + 1))`. -/
@[expose] def dualKappa (q : ℝ) : ℝ :=
  ((q + 1) / q) * q ^ ((1 : ℝ) / (q + 1))

theorem dualKappa_def (q : ℝ) :
    dualKappa q = ((q + 1) / q) * q ^ ((1 : ℝ) / (q + 1)) :=
  rfl

theorem dualKappa_pos {q : ℝ} (hq : 0 < q) : 0 < dualKappa q := by
  rw [dualKappa_def]
  exact mul_pos (div_pos (by linarith) hq) (Real.rpow_pos_of_pos hq _)

/-- Lagrangian `L(r, w, β, ξ; α, η, λ)` associated with `\eqref{eq-primal}` (lines 401–405). -/
@[expose] def dwdLagrangian {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α η : Fin n → ℝ)
    (lam : ℝ) : ℝ :=
  (∑ i : Fin n, (r i) ^ (-q)) + C * (∑ i : Fin n, e i * ξ i) -
    (∑ i : Fin n, α i * ((Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i)) +
    (lam / 2) * (‖w‖ ^ 2 - 1) - (∑ i : Fin n, η i * ξ i)

theorem dwdLagrangian_def {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α η : Fin n → ℝ)
    (lam : ℝ) :
    dwdLagrangian q C e Z y r w β ξ α η lam =
      (∑ i : Fin n, (r i) ^ (-q)) + C * (∑ i : Fin n, e i * ξ i) -
        (∑ i : Fin n, α i * ((Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i)) +
        (lam / 2) * (‖w‖ ^ 2 - 1) - (∑ i : Fin n, η i * ξ i) :=
  rfl

/-- Algebraic rearrangement of `dwdLagrangian` grouping terms by primal variables `(r, ξ, β, w)`
(line 405). -/
theorem dwdLagrangian_eq_dual_form {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (ξ α η : Fin n → ℝ) (lam : ℝ) :
    dwdLagrangian q C e Z y r w β ξ α η lam =
      (∑ i : Fin n, ((r i) ^ (-q) + α i * r i)) +
        (∑ i : Fin n, ξ i * (C * e i - α i - η i)) -
        β * (∑ i : Fin n, y i * α i) -
        ⟪w, WithLp.toLp 2 (Z *ᵥ α)⟫ +
        (lam / 2) * (⟪w, w⟫ - 1) := by
  have hw_sq : ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
  simp only [dwdLagrangian, inner_toLp_mulVec, hw_sq, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ x : Fin n,
        ((r x) ^ (-q) + C * (e x * ξ x) - α x * ((Zᵀ *ᵥ w.ofLp) x + β * y x + ξ x - r x) -
          η x * ξ x) =
      ∑ x : Fin n,
        ((r x) ^ (-q) + α x * r x + ξ x * (C * e x - α x - η x) - β * (y x * α x) -
          α x * (Zᵀ *ᵥ w.ofLp) x) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq]

/-- Scalar Fenchel–Young inequality for the barrier `t ↦ t^(-q)`:
`κ * α^(q / (q + 1)) ≤ t^(-q) + α * t` for all `t > 0`, `α ≥ 0`, `q > 0`. -/
theorem scalar_barrier_young_le {q t α : ℝ} (hq : 0 < q) (ht : 0 < t) (hα : 0 ≤ α) :
    dualKappa q * α ^ (q / (q + 1)) ≤ t ^ (-q) + α * t := by
  have hq1 : 0 < q + 1 := by linarith
  have hw1 : 0 < 1 / (q + 1) := div_pos zero_lt_one hq1
  have hw2 : 0 < q / (q + 1) := div_pos hq hq1
  have hw_sum : 1 / (q + 1) + q / (q + 1) = 1 := by field_simp [hq1.ne']; ring
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [Real.zero_rpow (ne_of_gt hw2), mul_zero, zero_mul, add_zero]
    exact (Real.rpow_pos_of_pos ht _).le
  · let a : ℝ := (q / (q + 1)) * t ^ (-q)
    let b : ℝ := (1 / (q + 1)) * (α * t)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le ha hb hw_sum
    have hpow_a : a ^ (1 / (q + 1)) =
        (q / (q + 1)) ^ (1 / (q + 1)) * t ^ (-q / (q + 1)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
      ring_nf
    have hpow_b : b ^ (q / (q + 1)) =
        (1 / (q + 1)) ^ (q / (q + 1)) * α ^ (q / (q + 1)) * t ^ (q / (q + 1)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hα_pos.le ht.le, mul_assoc]
    have ht_cancel : t ^ (-q / (q + 1)) * t ^ (q / (q + 1)) = 1 := by
      rw [← Real.rpow_add ht, neg_div, neg_add_cancel, Real.rpow_zero]
    have hconst : (q / (q + 1)) ^ (1 / (q + 1)) * (1 / (q + 1)) ^ (q / (q + 1)) =
        (q + 1)⁻¹ * q ^ ((1 : ℝ) / (q + 1)) := by
      rw [div_eq_mul_inv, one_div, Real.mul_rpow hq.le (by positivity), mul_assoc,
        ← Real.rpow_add (by positivity : (0 : ℝ) < (q + 1)⁻¹)]
      have hexp : (q + 1)⁻¹ + q * (q + 1)⁻¹ = 1 := by field_simp [hq1.ne']; ring
      rw [hexp, Real.rpow_one, mul_comm]
    have hlhs_eq : a ^ (1 / (q + 1)) * b ^ (q / (q + 1)) =
        (q + 1)⁻¹ * q ^ ((1 : ℝ) / (q + 1)) * α ^ (q / (q + 1)) := by
      calc a ^ (1 / (q + 1)) * b ^ (q / (q + 1))
          = ((q / (q + 1)) ^ (1 / (q + 1)) * (1 / (q + 1)) ^ (q / (q + 1))) *
              α ^ (q / (q + 1)) * (t ^ (-q / (q + 1)) * t ^ (q / (q + 1))) := by
              rw [hpow_a, hpow_b]; ring
        _ = (q + 1)⁻¹ * q ^ ((1 : ℝ) / (q + 1)) * α ^ (q / (q + 1)) := by
              rw [hconst, ht_cancel, mul_one]
    have hrhs_eq : 1 / (q + 1) * a + q / (q + 1) * b =
        (q / (q + 1) ^ 2) * (t ^ (-q) + α * t) := by
      dsimp only [a, b]; field_simp [hq1.ne']
    rw [hlhs_eq, hrhs_eq] at hyoung
    have hscale : (q + 1) ^ 2 / q * ((q + 1)⁻¹ * q ^ ((1 : ℝ) / (q + 1)) * α ^ (q / (q + 1))) ≤
        (q + 1) ^ 2 / q * ((q / (q + 1) ^ 2) * (t ^ (-q) + α * t)) :=
      mul_le_mul_of_nonneg_left hyoung (by positivity)
    have hcoeff1 : (q + 1) ^ 2 / q * ((q + 1)⁻¹ * q ^ ((1 : ℝ) / (q + 1)) * α ^ (q / (q + 1))) =
        dualKappa q * α ^ (q / (q + 1)) := by
      rw [dualKappa_def]; field_simp [hq.ne', hq1.ne']
    have hcoeff2 : (q + 1) ^ 2 / q * ((q / (q + 1) ^ 2) * (t ^ (-q) + α * t)) =
        t ^ (-q) + α * t := by
      field_simp [hq.ne', hq1.ne']
    linarith

/-- Exact equality case of `scalar_barrier_young_le` when `α = q / t^(q + 1)` for `t > 0`. -/
theorem scalar_barrier_young_eq {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    dualKappa q * (q / t ^ (q + 1)) ^ (q / (q + 1)) = t ^ (-q) + (q / t ^ (q + 1)) * t := by
  have hq1 : 0 < q + 1 := by linarith
  have hpow : (q / t ^ (q + 1)) ^ (q / (q + 1)) =
      q ^ (q / (q + 1)) * t ^ (-q) := by
    rw [Real.div_rpow hq.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    have hexp : (q + 1) * (q / (q + 1)) = q := by field_simp [hq1.ne']
    rw [hexp, Real.rpow_neg ht.le, div_eq_mul_inv]
  have hq_exp : q ^ ((1 : ℝ) / (q + 1)) * q ^ (q / (q + 1)) = q := by
    rw [← Real.rpow_add hq]
    have hexp : (1 : ℝ) / (q + 1) + q / (q + 1) = 1 := by field_simp [hq1.ne']; ring
    rw [hexp, Real.rpow_one]
  have ht_exp : (q / t ^ (q + 1)) * t = q * t ^ (-q) := by
    rw [Real.rpow_add ht, Real.rpow_one, Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos ht _).ne', ht.ne']
  calc dualKappa q * (q / t ^ (q + 1)) ^ (q / (q + 1))
      = ((q + 1) / q) * (q ^ ((1 : ℝ) / (q + 1)) * q ^ (q / (q + 1))) * t ^ (-q) := by
          rw [dualKappa_def, hpow]; ring
    _ = ((q + 1) / q) * q * t ^ (-q) := by rw [hq_exp]
    _ = t ^ (-q) + q * t ^ (-q) := by field_simp [hq.ne']; ring
    _ = t ^ (-q) + (q / t ^ (q + 1)) * t := by rw [ht_exp]

/-- Exact equality characterization for `scalar_barrier_young_le`: for `q > 0`, `t > 0`, and
`α ≥ 0`, `κ α^(q / (q + 1)) = t^(-q) + α t` if and only if `α = q / t^(q + 1)`. -/
theorem scalar_barrier_young_eq_iff {q t α : ℝ} (hq : 0 < q) (ht : 0 < t) (hα : 0 ≤ α) :
    dualKappa q * α ^ (q / (q + 1)) = t ^ (-q) + α * t ↔ α = q / t ^ (q + 1) := by
  constructor
  · intro heq
    have hq1 : 0 < q + 1 := by linarith
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα with rfl | hpos
      · rw [Real.zero_rpow (div_pos hq hq1).ne', mul_zero, zero_mul, add_zero] at heq
        exact False.elim ((Real.rpow_pos_of_pos ht (-q)).ne heq)
      · exact hpos
    let t₀ : ℝ := (q / α) ^ (1 / (q + 1))
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hq hα_pos) _
    have ht₀_pow : t₀ ^ (q + 1) = q / α := by
      dsimp only [t₀]
      rw [← Real.rpow_mul (div_pos hq hα_pos).le]
      have hexp : (1 / (q + 1)) * (q + 1) = 1 := by field_simp [hq1.ne']
      rw [hexp, Real.rpow_one]
    have hα_t₀ : α = q / t₀ ^ (q + 1) := by
      rw [ht₀_pow, div_div_cancel₀ hq.ne']
    have ht₀_eq : t₀ ^ (-q) + α * t₀ = t ^ (-q) + α * t := by
      have h1 : dualKappa q * α ^ (q / (q + 1)) = t₀ ^ (-q) + α * t₀ := by
        rw [hα_t₀]
        exact scalar_barrier_young_eq hq ht₀
      linarith
    let f : ℝ → ℝ := fun s ↦ s ^ (-q) + α * s
    let f' : ℝ → ℝ := fun s ↦ -q * s ^ (-q - 1) + α
    have hf_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt f (f' s) s := fun {s} hs ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-q)) ((-q) * s ^ (-q - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.ne')
      have h2 : HasDerivAt (fun x : ℝ ↦ α * x) (α * 1) s := (hasDerivAt_id s).const_mul α
      simpa only [f, f', mul_one] using h1.fun_add h2
    have hf'_mono : StrictMonoOn f' (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro s hs
        have h1 : ContinuousAt (fun x : ℝ ↦ -q * x ^ (-q - 1)) s :=
          continuousAt_const.mul ((Real.continuousAt_rpow_const s (-q - 1) (Or.inl hs.ne')))
        exact (h1.add continuousAt_const).continuousWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        have h1 : HasDerivAt (fun x : ℝ ↦ -q * x ^ (-q - 1))
            ((-q) * ((-q - 1) * s ^ (-q - 1 - 1))) s :=
          (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (-q)
        have h2 : HasDerivAt f' ((-q) * ((-q - 1) * s ^ (-q - 1 - 1)) + 0) s :=
          h1.fun_add (hasDerivAt_const s α)
        rw [h2.deriv, add_zero]
        have hpow : 0 < s ^ (-q - 1 - 1) := Real.rpow_pos_of_pos hs _
        have hneg : 0 < (-q) * (-q - 1) := by nlinarith
        nlinarith
    have hf'_t₀ : f' t₀ = 0 := by
      dsimp only [f']
      have hpow : t₀ ^ (-q - 1) = (t₀ ^ (q + 1))⁻¹ := by
        have hexp : -q - 1 = -(q + 1) := by ring
        rw [hexp, Real.rpow_neg ht₀.le]
      rw [hpow, ht₀_pow, inv_div]
      field_simp [hq.ne']
      ring
    have htt₀ : t = t₀ := by
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
          (fun x hx ↦ (hf_deriv (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ hf_deriv (lt_trans ht hx.1))
        have hfc : f' c < 0 := hf'_t₀ ▸ hf'_mono (lt_trans ht hc.1) ht₀ hc.2
        have hsub : 0 < t₀ - t := sub_pos.mpr hlt
        have hdiff : f t₀ - f t = f' c * (t₀ - t) := (div_eq_iff hsub.ne').mp hslope.symm
        have hlt_f : f t₀ < f t := by nlinarith
        exact False.elim (hlt_f.ne ht₀_eq)
      · rfl
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
          (fun x hx ↦ (hf_deriv (lt_of_lt_of_le ht₀ hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ hf_deriv (lt_trans ht₀ hx.1))
        have hfc : 0 < f' c := hf'_t₀ ▸ hf'_mono ht₀ (lt_trans ht₀ hc.1) hc.1
        have hsub : 0 < t - t₀ := sub_pos.mpr hgt
        have hdiff : f t - f t₀ = f' c * (t - t₀) := (div_eq_iff hsub.ne').mp hslope.symm
        have hlt_f : f t₀ < f t := by nlinarith
        exact False.elim (hlt_f.ne ht₀_eq)
    rwa [htt₀]
  · rintro rfl
    exact scalar_barrier_young_eq hq ht

/-- Dual feasible region `F_D = {α ∈ ℝ^n | 0 ≤ α ≤ C e, ⟪y, α⟫ = 0}`. -/
@[expose] def IsDualFeasible {n : ℕ} (C : ℝ) (e y α : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ α i) ∧
    (∀ i : Fin n, α i ≤ C * e i) ∧
    (∑ i : Fin n, y i * α i = 0)

theorem isDualFeasible_def {n : ℕ} (C : ℝ) (e y α : Fin n → ℝ) :
    IsDualFeasible C e y α ↔
      (∀ i : Fin n, 0 ≤ α i) ∧
        (∀ i : Fin n, α i ≤ C * e i) ∧
        (∑ i : Fin n, y i * α i = 0) :=
  Iff.rfl

/-- Dual minimization objective `Ψ(α) = ‖Z α‖ - κ ∑ᵢ αᵢ^(q / (q + 1))`. -/
@[expose] def dualPsi {d n : ℕ} (q : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (α : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Z *ᵥ α)‖ - dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1))

theorem dualPsi_def {d n : ℕ} (q : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (α : Fin n → ℝ) :
    dualPsi q Z α =
      ‖WithLp.toLp 2 (Z *ᵥ α)‖ - dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) :=
  rfl

/-- Dual maximization objective `-Ψ(α) = κ ∑ᵢ αᵢ^(q / (q + 1)) - ‖Z α‖`. -/
@[expose] def dualObj {d n : ℕ} (q : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (α : Fin n → ℝ) : ℝ :=
  -dualPsi q Z α

theorem dualObj_def {d n : ℕ} (q : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (α : Fin n → ℝ) :
    dualObj q Z α = -dualPsi q Z α :=
  rfl

/-- Lagrangian minimax lower bound for `λ > 0` (line 460): when `α ∈ F_D`, `λ > 0`, and
`η = C e - α`, `κ ∑ᵢ αᵢ^(q / (q + 1)) - ‖Z α‖² / (2 λ) - λ / 2 ≤ L(r, w, β, ξ; α, η, λ)`
for all `r > 0`, `w ∈ ℝ^d`, `β ∈ ℝ`, `ξ ∈ ℝ^n`. -/
theorem dual_quad_bound_le_dwdLagrangian {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ : Fin n → ℝ)
    {α : Fin n → ℝ} (hd : IsDualFeasible C e y α) {lam : ℝ} (hlam : 0 < lam) :
    dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) -
        ‖WithLp.toLp 2 (Z *ᵥ α)‖ ^ 2 / (2 * lam) - lam / 2 ≤
      dwdLagrangian q C e Z y r w β ξ α (fun i ↦ C * e i - α i) lam := by
  obtain ⟨hα_nn, _, hyα⟩ := hd
  rw [dwdLagrangian_eq_dual_form]
  have hyoung_sum : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) ≤
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ scalar_barrier_young_le hq (hr i) (hα_nn i)
  have hξ_zero : ∑ i : Fin n, ξ i * (C * e i - α i - (C * e i - α i)) = 0 := by simp
  set v := WithLp.toLp 2 (Z *ᵥ α)
  have hcs : ⟪w, v⟫ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
  have hw_sq : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hsq : 0 ≤ (lam / 2) * (‖w‖ - ‖v‖ / lam) ^ 2 := by positivity
  have hid : (lam / 2) * (‖w‖ - ‖v‖ / lam) ^ 2 =
      -‖w‖ * ‖v‖ + (lam / 2) * (‖w‖ ^ 2 - 1) + ‖v‖ ^ 2 / (2 * lam) + lam / 2 := by
    field_simp [hlam.ne']; ring
  rw [hξ_zero, hyα, mul_zero, add_zero, sub_zero, hw_sq]
  linarith

private lemma sum_alpha_mul_r_eq {d n : ℕ} {Z : Matrix (Fin d) (Fin n) ℝ}
    {y r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0)
    (hyα : ∑ i : Fin n, y i * α i = 0) :
    ∑ i : Fin n, α i * r i =
      (∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i) + (∑ i : Fin n, α i * ξ i) := by
  have hident : ∑ i : Fin n, α i * r i =
      (∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i) + β * (∑ i : Fin n, y i * α i) +
        (∑ i : Fin n, α i * ξ i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hfeas i
    linear_combination -α i * hi
  rw [hyα, mul_zero, add_zero] at hident
  exact hident

private lemma sum_ce_sub_alpha_mul_xi_eq {n : ℕ} (C : ℝ) (e ξ α : Fin n → ℝ) :
    ∑ i : Fin n, (C * e i - α i) * ξ i =
      C * (∑ i : Fin n, e i * ξ i) - ∑ i : Fin n, α i * ξ i := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring) rfl

private lemma sum_alpha_mul_Zw_le {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw_norm : ‖w‖ ≤ 1) (α : Fin n → ℝ) :
    ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i ≤ ‖WithLp.toLp 2 (Z *ᵥ α)‖ := by
  calc ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i
      = ⟪w, WithLp.toLp 2 (Z *ᵥ α)⟫ := (inner_toLp_mulVec Z w α).symm
    _ ≤ ‖w‖ * ‖WithLp.toLp 2 (Z *ᵥ α)‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖WithLp.toLp 2 (Z *ᵥ α)‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)
    _ = ‖WithLp.toLp 2 (Z *ᵥ α)‖ := one_mul _

/-- **Weak Duality (`Proposition 1`)**: for any primal-feasible
`(r, ξ, w, β)` and dual-feasible `α`, `-Ψ(α) ≤ Φ(r, ξ)`. -/
theorem weak_duality {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {α : Fin n → ℝ} (hp : IsPrimalFeasible Z y r ξ w β) (hd : IsDualFeasible C e y α) :
    -dualPsi q Z α ≤ primalObj q C e r ξ := by
  obtain ⟨hfeas, hw_norm, hξ_nn, hr_pos⟩ := hp
  obtain ⟨hα_nn, hα_le, hyα⟩ := hd
  have hyoung_sum : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) ≤
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ scalar_barrier_young_le hq (hr_pos i) (hα_nn i)
  have hcomp_nn : 0 ≤ ∑ i : Fin n, (C * e i - α i) * ξ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hα_le i)) (hξ_nn i)
  have hcs := sum_alpha_mul_Zw_le Z hw_norm α
  have hident := sum_alpha_mul_r_eq hfeas hyα
  have hce_split := sum_ce_sub_alpha_mul_xi_eq C e ξ α
  have hsum_split : ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) =
      (∑ i : Fin n, (r i) ^ (-q)) + ∑ i : Fin n, α i * r i := Finset.sum_add_distrib
  rw [dualPsi_def, primalObj_def]
  linarith

/-- Weak duality phrased with `dualObj q Z α ≤ primalObj q C e r ξ`. -/
theorem weak_duality_dualObj {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {α : Fin n → ℝ} (hp : IsPrimalFeasible Z y r ξ w β) (hd : IsDualFeasible C e y α) :
    dualObj q Z α ≤ primalObj q C e r ξ := by
  rw [dualObj_def]
  exact weak_duality hq hp hd

/-- **Strict dual interior feasibility (Slater's condition)** whenever `C > 0`, `e > 0`, and
both binary classes `yᵢ = +1` and `yⱼ = -1` are nonempty: there exists `α` with `0 < αᵢ < C eᵢ`
for all `i` and `⟪y, α⟫ = 0`. -/
theorem exists_strict_dual_feasible {n : ℕ} {C : ℝ} (hC : 0 < C) {e y : Fin n → ℝ}
    (he : ∀ i : Fin n, 0 < e i) (hy : IsBinaryLabels y)
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1) :
    ∃ α : Fin n → ℝ, (∀ i : Fin n, 0 < α i ∧ α i < C * e i) ∧ ∑ i : Fin n, y i * α i = 0 := by
  classical
  let Spos : Finset (Fin n) := Finset.univ.filter (fun i ↦ y i = 1)
  let Sneg : Finset (Fin n) := Finset.univ.filter (fun i ↦ y i = -1)
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨i, hi⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hSneg_ne : Sneg.Nonempty := by
    obtain ⟨j, hj⟩ := hneg; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let Wpos : ℝ := ∑ i ∈ Spos, C * e i
  let Wneg : ℝ := ∑ i ∈ Sneg, C * e i
  have hWpos : 0 < Wpos := Finset.sum_pos (fun i _ ↦ mul_pos hC (he i)) hSpos_ne
  have hWneg : 0 < Wneg := Finset.sum_pos (fun i _ ↦ mul_pos hC (he i)) hSneg_ne
  let M : ℝ := 2 * max Wpos Wneg
  have hM_pos : 0 < M := by positivity
  have hWpos_lt : Wpos < M := by
    dsimp only [M]; linarith [le_max_left Wpos Wneg, hWpos]
  have hWneg_lt : Wneg < M := by
    dsimp only [M]; linarith [le_max_right Wpos Wneg, hWneg]
  let α : Fin n → ℝ := fun i ↦ if y i = 1 then (Wneg / M) * (C * e i) else (Wpos / M) * (C * e i)
  refine ⟨α, fun i ↦ ?_, ?_⟩
  · dsimp only [α]
    split_ifs
    · refine ⟨mul_pos (div_pos hWneg hM_pos) (mul_pos hC (he i)), ?_⟩
      calc (Wneg / M) * (C * e i) < 1 * (C * e i) :=
            mul_lt_mul_of_pos_right ((div_lt_one hM_pos).mpr hWneg_lt) (mul_pos hC (he i))
        _ = C * e i := one_mul _
    · refine ⟨mul_pos (div_pos hWpos hM_pos) (mul_pos hC (he i)), ?_⟩
      calc (Wpos / M) * (C * e i) < 1 * (C * e i) :=
            mul_lt_mul_of_pos_right ((div_lt_one hM_pos).mpr hWpos_lt) (mul_pos hC (he i))
        _ = C * e i := one_mul _
  · have hpart : ∑ i : Fin n, y i * α i =
        (∑ i ∈ Spos, y i * α i) + (∑ i ∈ Sneg, y i * α i) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith)]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ hy i, fun _ ↦ trivial⟩
    rw [hpart]
    have hsum1 : ∑ i ∈ Spos, y i * α i = (Wneg / M) * Wpos := by
      have heq : ∀ i ∈ Spos, y i * α i = (Wneg / M) * (C * e i) := fun i hi ↦ by
        have hyi : y i = 1 := (Finset.mem_filter.mp hi).2
        simp [α, hyi]
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hsum2 : ∑ i ∈ Sneg, y i * α i = -((Wpos / M) * Wneg) := by
      have heq : ∀ i ∈ Sneg, y i * α i = -((Wpos / M) * (C * e i)) := fun i hi ↦ by
        have hyi : y i = -1 := (Finset.mem_filter.mp hi).2
        simp [α, hyi]; norm_num
      rw [Finset.sum_congr rfl heq, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2]; ring

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for Generalized DWD:
1. `Zᵀ w + β y + ξ - r = 0`,
2. `⟪y, α⟫ = 0`,
3. `r > 0`, `0 < α ≤ C e`, `ξ ≥ 0`,
4. `⟪C e - α, ξ⟫ = 0`,
5. `αᵢ = q / rᵢ^(q + 1)` for all `i`,
6. either `Z α ≠ 0` and `w = Z α / ‖Z α‖`, or `Z α = 0` and `‖w‖² ≤ 1`. -/
@[expose] def IsDwdKKT {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
    (∑ i : Fin n, y i * α i = 0) ∧
    (∀ i : Fin n, 0 < r i) ∧
    (∀ i : Fin n, 0 < α i) ∧
    (∀ i : Fin n, α i ≤ C * e i) ∧
    (∀ i : Fin n, 0 ≤ ξ i) ∧
    (∑ i : Fin n, (C * e i - α i) * ξ i = 0) ∧
    (∀ i : Fin n, α i = q / (r i) ^ (q + 1)) ∧
    ((Z *ᵥ α ≠ 0 ∧ w = (‖WithLp.toLp 2 (Z *ᵥ α)‖)⁻¹ • WithLp.toLp 2 (Z *ᵥ α)) ∨
      (Z *ᵥ α = 0 ∧ ‖w‖ ^ 2 ≤ 1))

theorem isDwdKKT_def {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α : Fin n → ℝ) :
    IsDwdKKT q C e Z y r w β ξ α ↔
      (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
        (∑ i : Fin n, y i * α i = 0) ∧
        (∀ i : Fin n, 0 < r i) ∧
        (∀ i : Fin n, 0 < α i) ∧
        (∀ i : Fin n, α i ≤ C * e i) ∧
        (∀ i : Fin n, 0 ≤ ξ i) ∧
        (∑ i : Fin n, (C * e i - α i) * ξ i = 0) ∧
        (∀ i : Fin n, α i = q / (r i) ^ (q + 1)) ∧
        ((Z *ᵥ α ≠ 0 ∧ w = (‖WithLp.toLp 2 (Z *ᵥ α)‖)⁻¹ • WithLp.toLp 2 (Z *ᵥ α)) ∨
          (Z *ᵥ α = 0 ∧ ‖w‖ ^ 2 ≤ 1)) :=
  Iff.rfl

theorem IsDwdKKT.primalFeasible {d n : ℕ} {q C : ℝ} {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    IsPrimalFeasible Z y r ξ w β := by
  rcases hkkt with ⟨h1, _, h3, _, _, h6, _, _, h9⟩
  refine ⟨h1, ?_, h6, h3⟩
  rcases h9 with ⟨hZa, rfl⟩ | ⟨_, hw2⟩
  · have hv : (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
      fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · nlinarith [norm_nonneg w]

theorem IsDwdKKT.dualFeasible {d n : ℕ} {q C : ℝ} {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    IsDualFeasible C e y α :=
  ⟨fun i ↦ (hkkt.2.2.2.1 i).le, hkkt.2.2.2.2.1, hkkt.2.1⟩

/-- **Strong Duality from KKT**: any solution of `\eqref{eq-optimality}` achieves zero duality gap
`Φ(r, ξ) = -Ψ(α)`. -/
theorem IsDwdKKT.duality_gap_zero {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    primalObj q C e r ξ = -dualPsi q Z α := by
  rcases hkkt with ⟨h1, h2, h3, _, _, _, h7, h8, h9⟩
  have hyoung_eq : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) =
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h8 i]
    exact scalar_barrier_young_eq hq (h3 i)
  have hinner_eq : ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i = ‖WithLp.toLp 2 (Z *ᵥ α)‖ := by
    rw [← inner_toLp_mulVec]
    rcases h9 with ⟨hZa, rfl⟩ | ⟨hZa, _⟩
    · have hv : (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
        fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hv]
    · have hv : (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) = 0 := by
        ext j; simp [hZa]
      rw [hv, inner_zero_right, norm_zero]
  have hident := sum_alpha_mul_r_eq h1 h2
  rw [hinner_eq] at hident
  have hce_split := sum_ce_sub_alpha_mul_xi_eq C e ξ α
  rw [dualPsi_def, primalObj_def, hyoung_eq, Finset.sum_add_distrib, hident]
  linarith [h7, hce_split]

/-- Any KKT tuple yields a global minimizer of the primal Generalized DWD problem
`\eqref{eq-primal}`. -/
theorem IsDwdKKT.primal_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α)
    {r' ξ' : Fin n → ℝ} {w' : EuclideanSpace ℝ (Fin d)} {β' : ℝ}
    (hp' : IsPrimalFeasible Z y r' ξ' w' β') :
    primalObj q C e r ξ ≤ primalObj q C e r' ξ' := by
  rw [hkkt.duality_gap_zero hq]
  exact weak_duality hq hp' hkkt.dualFeasible

/-- Any KKT tuple yields a global minimizer of the dual Generalized DWD problem
`\eqref{eq-dual}`. -/
theorem IsDwdKKT.dual_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α)
    {α' : Fin n → ℝ} (hd' : IsDualFeasible C e y α') :
    dualPsi q Z α ≤ dualPsi q Z α' := by
  have h := weak_duality hq hkkt.primalFeasible hd'
  rw [hkkt.duality_gap_zero hq] at h
  linarith

/-- Any KKT tuple maximizes `dualObj q Z` over `F_D`. -/
theorem IsDwdKKT.dualObj_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α)
    {α' : Fin n → ℝ} (hd' : IsDualFeasible C e y α') :
    dualObj q Z α' ≤ dualObj q Z α := by
  simp only [dualObj_def, neg_le_neg_iff]
  exact hkkt.dual_optimal hq hd'

/-- **Zero Duality Gap Implies KKT (`\eqref{eq-optimality}`)**: any primal–dual feasible pair
`((r, ξ, w, β), α)` attaining zero duality gap `Φ(r, ξ) = -Ψ(α)` satisfies `IsDwdKKT`. -/
theorem IsPrimalFeasible.isDwdKKT_of_duality_gap_zero {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ}
    (hp : IsPrimalFeasible Z y r ξ w β) (hd : IsDualFeasible C e y α)
    (hgap : primalObj q C e r ξ = -dualPsi q Z α) :
    IsDwdKKT q C e Z y r w β ξ α := by
  obtain ⟨hfeas, hw_norm, hξ_nn, hr_pos⟩ := hp
  obtain ⟨hα_nn, hα_le, hyα⟩ := hd
  have hyoung : ∀ i : Fin n,
      dualKappa q * (α i) ^ (q / (q + 1)) ≤ (r i) ^ (-q) + α i * r i :=
    fun i ↦ scalar_barrier_young_le hq (hr_pos i) (hα_nn i)
  have hyoung_sum : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) ≤
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hyoung i
  have hcomp_term : ∀ i : Fin n, 0 ≤ (C * e i - α i) * ξ i :=
    fun i ↦ mul_nonneg (sub_nonneg.mpr (hα_le i)) (hξ_nn i)
  have hcomp_nn : 0 ≤ ∑ i : Fin n, (C * e i - α i) * ξ i :=
    Finset.sum_nonneg fun i _ ↦ hcomp_term i
  have hcs := sum_alpha_mul_Zw_le Z hw_norm α
  have hident := sum_alpha_mul_r_eq hfeas hyα
  have hce_split := sum_ce_sub_alpha_mul_xi_eq C e ξ α
  have hsum_split : ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) =
      (∑ i : Fin n, (r i) ^ (-q)) + ∑ i : Fin n, α i * r i := Finset.sum_add_distrib
  rw [dualPsi_def, primalObj_def] at hgap
  have hyoung_sum_eq :
      dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) =
        ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    linarith
  have hcomp_eq : ∑ i : Fin n, (C * e i - α i) * ξ i = 0 := by linarith
  have hcs_eq : ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i = ‖WithLp.toLp 2 (Z *ᵥ α)‖ := by linarith
  have hyoung_pt : ∀ i : Fin n,
      dualKappa q * (α i) ^ (q / (q + 1)) = (r i) ^ (-q) + α i * r i := by
    have hsum_zero :
        ∑ i : Fin n, ((r i) ^ (-q) + α i * r i - dualKappa q * (α i) ^ (q / (q + 1))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hyoung_sum_eq, sub_self]
    have hle_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hyoung i)).mp hsum_zero
    intro i
    exact (sub_eq_zero.mp (hle_zero i (Finset.mem_univ i))).symm
  have hgrad : ∀ i : Fin n, α i = q / (r i) ^ (q + 1) := fun i ↦
    (scalar_barrier_young_eq_iff hq (hr_pos i) (hα_nn i)).mp (hyoung_pt i)
  have hα_pos : ∀ i : Fin n, 0 < α i := fun i ↦ by
    rw [hgrad i]
    exact div_pos hq (Real.rpow_pos_of_pos (hr_pos i) _)
  refine ⟨hfeas, hyα, hr_pos, hα_pos, hα_le, hξ_nn, hcomp_eq, hgrad, ?_⟩
  by_cases hZa : Z *ᵥ α = 0
  · exact Or.inr ⟨hZa, by nlinarith [norm_nonneg w, hw_norm]⟩
  · refine Or.inl ⟨hZa, ?_⟩
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    have hv : v ≠ 0 := fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hinner_v : ⟪w, v⟫ = ‖v‖ := by
      rw [inner_toLp_mulVec]
      exact hcs_eq
    have hsq : ‖w - ‖v‖⁻¹ • v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne', real_inner_smul_right, hinner_v,
        inv_mul_cancel₀ hv_pos.ne']
      nlinarith [norm_nonneg w, hw_norm]
    have hnorm : ‖w - ‖v‖⁻¹ • v‖ ≤ 0 := by nlinarith [norm_nonneg (w - ‖v‖⁻¹ • v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))


/-- Concrete non-vacuity sanity check on `ℝ²` (`d = 2, n = 2, q = 1, C = 2, e = 1`): for linearly
separable data `x₀ = (1, 0), y₀ = +1` and `x₁ = (-1, 0), y₁ = -1`, the primal-dual tuple
`w* = (1, 0)`, `β* = 0`, `r* = (1, 1)`, `ξ* = (0, 0)`, `α* = (1, 1)` satisfies `IsDwdKKT`. -/
theorem exists_dwdKKT_witness_fin2 :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y r ξ α : Fin 2 → ℝ) (w : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      IsBinaryLabels y ∧ (∃ i, y i = 1) ∧ (∃ j, y j = -1) ∧
      IsDwdKKT 1 2 (fun _ ↦ 1) (signedDataMatrix X y) y r w β ξ α := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 0]]
  let y : Fin 2 → ℝ := ![1, -1]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨X, y, (fun _ ↦ 1), (fun _ ↦ 0), (fun _ ↦ 1), w, 0, ?_, ⟨0, by simp [y]⟩,
    ⟨1, by simp [y]⟩, ?_⟩
  · intro i; fin_cases i <;> simp [y]
  · refine ⟨?_, ?_, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
      fun _ ↦ le_rfl, by simp, fun _ ↦ by norm_num, Or.inl ⟨?_, ?_⟩⟩
    · intro i
      fin_cases i <;>
        simp [X, y, w, signedDataMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]
    · simp [y, Fin.sum_univ_two]
    · intro h0
      have h := congr_fun h0 0
      simp [X, y, signedDataMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    · have hw_norm : ‖w‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [w, Fin.sum_univ_two]
      have hZa_eq : (WithLp.toLp 2 (signedDataMatrix X y *ᵥ fun _ ↦ 1) :
          EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • w := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [X, y, w, signedDataMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        · simp [X, y, w, signedDataMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hZa_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hw_norm, smul_smul]
      norm_num

end

end Papers.arxiv_2305_12019
