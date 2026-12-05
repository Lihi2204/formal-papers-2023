module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Salazar Celis, "Adaptive Thiele
   interpolation", arXiv:2303.10957 (v1), https://arxiv.org/abs/2303.10957v1, DOI:
   https://doi.org/10.1145/3594252.3594254. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ThieleContinuedFraction
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Adaptive Selection for Thiele Rational Interpolation

This module formalizes the core existence and adaptive-selection theorems of Section 2, Wallis
polynomial degree bounds, Remark 2's projective zero and stopping criterion analysis, and concrete
non-vacuity witnesses for Oliver Salazar Celis, *Adaptive Thiele interpolation*
(`arXiv:2303.10957v1`).

## Main declarations

* `Papers.arxiv_2303_10957.finExtend`: canonical extension of a finite vector `Fin (n + 1) → K`
  to `ℕ → K` (padding by `0` past index `n`).
* `Papers.arxiv_2303_10957.thieleInvDiff_congr_prefix`,
  `Papers.arxiv_2303_10957.thieleDiagInvDiff_congr_prefix`,
  `Papers.arxiv_2303_10957.thieleNumPoly_congr_prefix`,
  `Papers.arxiv_2303_10957.thieleDenPoly_congr_prefix`: prefix invariance of projective inverse
  differences and Wallis polynomials.
* `Papers.arxiv_2303_10957.thieleNumPoly_natDegree_le`,
  `Papers.arxiv_2303_10957.thieleDenPoly_natDegree_le`: exact Wallis polynomial degree bounds
  $\deg A_m \le \lfloor (m + 1) / 2 \rfloor$ and $\deg B_m \le \lfloor m / 2 \rfloor$.
* `Papers.arxiv_2303_10957.thiele_exist_of_consecutive_convergents_ne`: Theorem 1, showing that if
  points $(x_i)_{0 \le i \le n}$ are ordered so that every two consecutive homogeneous Thiele
  convergents differ, then $\varphi_i[x_0, \dots, x_i] \neq \infty$ for all $0 \le i \le n$.
* `Papers.arxiv_2303_10957.adaptive_step_properties`: inductive step analysis of Theorem 2,
  establishing non-vanishing of the linearized residual, finiteness of
  $\varphi_{j+1}[x_0, \dots, x_{j+1}]$, non-vanishing of $B_{j+1}(x_{j+1})$ via the inverse Wallis
  transfer matrix product, non-vanishing of the cross-residual expression, and unconditional
  distinctness of consecutive convergents.
* `Papers.arxiv_2303_10957.thiele_adaptive_different_and_exist`: Theorem 2, proving that any
  adaptive ordering satisfying $C_j(x_{j+1}) \neq f_{j+1}$ at each step yields finite diagonal
  inverse differences $\varphi_i[x_0, \dots, x_i] \neq \infty$, pairwise distinct consecutive
  convergents (both in $K(X)$ via `thieleRatFunc` and on the homogeneous carrier
  `thieleHomRatFunc` of Theorem 1), non-vanishing $B_i(x_i) \neq 0$, and exact interpolation at the
  nodes.
* `Papers.arxiv_2303_10957.thieleInvDiff_succ_succ_eq_some_zero_of_none`,
  `Papers.arxiv_2303_10957.thieleInvDiff_succ_eq_some_zero_iff`,
  `Papers.arxiv_2303_10957.thieleRatFunc_eq_pred_pred_of_zero`,
  `Papers.arxiv_2303_10957.thiele_stopping_criterion_iff`,
  `Papers.arxiv_2303_10957.thiele_stopping_criterion_bound`: Remark 2 necessity and sufficiency
  of intermediate $\infty$ for a zero inverse difference, convergent collapse $C_{m+2} = C_m$ and
  denominator vanishing $B_{m+2}(x_{m+1}) = 0$ when $\varphi_{m+2} = 0$, and stopping criterion
  equivalence and bound.
* `Papers.arxiv_2303_10957.thiele_adaptive_and_exist_nonvacuous_witness`,
  `Papers.arxiv_2303_10957.thiele_adaptive_zero_invDiff_witness`: concrete non-degenerate
  three-point rational witnesses inhabiting the hypotheses of Theorems 1 and 2 and exhibiting
  Remark 2's intermediate-$\infty$ / zero-difference collapse.

## Source correspondence

`Thiele_Salazar.tex` (`arXiv:2303.10957v1`):
* Equation, Equation:
  `NumericalAnalysis.thieleInvDiff`, `NumericalAnalysis.thieleDiagInvDiff`,
  `NumericalAnalysis.thieleHomRatFunc`, `NumericalAnalysis.thielePolyQuot`.
* Theorem:
  `Papers.arxiv_2303_10957.thiele_exist_of_consecutive_convergents_ne`.
* Theorem, Equations,,,:
  `Papers.arxiv_2303_10957.adaptive_step_properties`,
  `Papers.arxiv_2303_10957.thiele_adaptive_different_and_exist`.
* Remark 2: `Papers.arxiv_2303_10957.thieleInvDiff_succ_succ_eq_some_zero_of_none`,
  `Papers.arxiv_2303_10957.thieleInvDiff_succ_eq_some_zero_iff`,
  `Papers.arxiv_2303_10957.thieleRatFunc_eq_pred_pred_of_zero`,
  `Papers.arxiv_2303_10957.thiele_stopping_criterion_iff`,
  `Papers.arxiv_2303_10957.thiele_stopping_criterion_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10957

open PaperLib.NumericalAnalysis
open scoped Polynomial Matrix

section FiniteSequences

variable {K : Type*} [Zero K]

/-- Canonical extension of a finite vector `Fin (n + 1) → K` to `ℕ → K`, padding by `0` beyond
index `n`. -/
def finExtend {n : ℕ} (v : Fin (n + 1) → K) (k : ℕ) : K :=
  if hk : k < n + 1 then v ⟨k, hk⟩ else 0

@[simp]
theorem finExtend_lt {n : ℕ} (v : Fin (n + 1) → K) {k : ℕ} (hk : k < n + 1) :
    finExtend v k = v ⟨k, hk⟩ := by
  simp [finExtend, hk]

@[simp]
theorem finExtend_fin {n : ℕ} (v : Fin (n + 1) → K) (i : Fin (n + 1)) :
    finExtend v i.1 = v i := by
  simp [finExtend, i.2]

theorem finExtend_injOn {n : ℕ} {x : Fin (n + 1) → K} (hx : Function.Injective x)
    {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) (hij : i ≠ j) :
    finExtend x i ≠ finExtend x j := by
  rw [finExtend_lt x hi, finExtend_lt x hj]
  intro heq
  exact hij (congr_arg Fin.val (hx heq))

end FiniteSequences

section PrefixInvariance

variable {K : Type*} [Field K]

open Classical in
/-- Row $i$ of the projective inverse-difference table depends only on nodes $x_0, \dots, x_i$
and $x_k$, and values $f_0, \dots, f_i$ and $f_k$. -/
theorem thieleInvDiff_congr_prefix (x₁ x₂ f₁ f₂ : ℕ → K) :
    ∀ (i k : ℕ),
      (∀ r ≤ i, x₁ r = x₂ r) →
      (∀ r ≤ i, f₁ r = f₂ r) →
      x₁ k = x₂ k →
      f₁ k = f₂ k →
      thieleInvDiff x₁ f₁ i k = thieleInvDiff x₂ f₂ i k
  | 0, k, _, _, _, hfk => by
    simp [hfk]
  | i + 1, k, hx, hf, hxk, hfk => by
    have hx' : ∀ r ≤ i, x₁ r = x₂ r := fun r hr ↦ hx r (by omega)
    have hf' : ∀ r ≤ i, f₁ r = f₂ r := fun r hr ↦ hf r (by omega)
    have hdiag := thieleInvDiff_congr_prefix x₁ x₂ f₁ f₂ i i hx' hf'
      (hx i (by omega)) (hf i (by omega))
    have hcol := thieleInvDiff_congr_prefix x₁ x₂ f₁ f₂ i k hx' hf' hxk hfk
    have hxi : x₁ i = x₂ i := hx i (by omega)
    cases hd : thieleInvDiff x₁ f₁ i i with
    | none =>
      have hd₂ : thieleInvDiff x₂ f₂ i i = none := hdiag.symm.trans hd
      rw [thieleInvDiff_succ_of_none x₁ f₁ i k hd, thieleInvDiff_succ_of_none x₂ f₂ i k hd₂]
    | some a =>
      have hd₂ : thieleInvDiff x₂ f₂ i i = some a := hdiag.symm.trans hd
      cases hc : thieleInvDiff x₁ f₁ i k with
      | none =>
        have hc₂ : thieleInvDiff x₂ f₂ i k = none := hcol.symm.trans hc
        rw [thieleInvDiff_succ_of_some_none x₁ f₁ i k hd hc,
          thieleInvDiff_succ_of_some_none x₂ f₂ i k hd₂ hc₂]
      | some b =>
        have hc₂ : thieleInvDiff x₂ f₂ i k = some b := hcol.symm.trans hc
        rw [thieleInvDiff_succ_of_some_some x₁ f₁ i k hd hc,
          thieleInvDiff_succ_of_some_some x₂ f₂ i k hd₂ hc₂, hxk, hxi]

open Classical in
theorem thieleDiagInvDiff_congr_prefix (x₁ x₂ f₁ f₂ : ℕ → K) (i : ℕ)
    (hx : ∀ r ≤ i, x₁ r = x₂ r) (hf : ∀ r ≤ i, f₁ r = f₂ r) :
    thieleDiagInvDiff x₁ f₁ i = thieleDiagInvDiff x₂ f₂ i := by
  rw [thieleDiagInvDiff_def, thieleDiagInvDiff_def]
  exact thieleInvDiff_congr_prefix x₁ x₂ f₁ f₂ i i hx hf (hx i le_rfl) (hf i le_rfl)

theorem thieleExtNumPoly_congr_prefix (x₁ x₂ a₁ a₂ : ℕ → K) :
    ∀ s : ℕ,
      (∀ r < s - 1, x₁ r = x₂ r) →
      (∀ r < s - 1, a₁ r = a₂ r) →
      thieleExtNumPoly x₁ a₁ s = thieleExtNumPoly x₂ a₂ s
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | 2, _, ha => by
    rw [← thieleNumPoly_def, ← thieleNumPoly_def, thieleNumPoly_zero, thieleNumPoly_zero,
      ha 0 (by omega)]
  | m + 3, hx, ha => by
    have hx1 : ∀ r < m + 1, x₁ r = x₂ r := fun r hr ↦ hx r (by omega)
    have ha1 : ∀ r < m + 1, a₁ r = a₂ r := fun r hr ↦ ha r (by omega)
    have hx0 : ∀ r < m, x₁ r = x₂ r := fun r hr ↦ hx r (by omega)
    have ha0 : ∀ r < m, a₁ r = a₂ r := fun r hr ↦ ha r (by omega)
    rw [← thieleNumPoly_def, ← thieleNumPoly_def, thieleNumPoly_succ, thieleNumPoly_succ,
      ha (m + 1) (by omega), hx m (by omega),
      thieleExtNumPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 2) hx1 ha1,
      thieleExtNumPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 1) hx0 ha0]

theorem thieleExtDenPoly_congr_prefix (x₁ x₂ a₁ a₂ : ℕ → K) :
    ∀ s : ℕ,
      (∀ r < s - 1, x₁ r = x₂ r) →
      (∀ r < s - 1, a₁ r = a₂ r) →
      thieleExtDenPoly x₁ a₁ s = thieleExtDenPoly x₂ a₂ s
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | 2, _, _ => by
    rw [← thieleDenPoly_def, ← thieleDenPoly_def, thieleDenPoly_zero, thieleDenPoly_zero]
  | m + 3, hx, ha => by
    have hx1 : ∀ r < m + 1, x₁ r = x₂ r := fun r hr ↦ hx r (by omega)
    have ha1 : ∀ r < m + 1, a₁ r = a₂ r := fun r hr ↦ ha r (by omega)
    have hx0 : ∀ r < m, x₁ r = x₂ r := fun r hr ↦ hx r (by omega)
    have ha0 : ∀ r < m, a₁ r = a₂ r := fun r hr ↦ ha r (by omega)
    rw [← thieleDenPoly_def, ← thieleDenPoly_def, thieleDenPoly_succ, thieleDenPoly_succ,
      ha (m + 1) (by omega), hx m (by omega),
      thieleExtDenPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 2) hx1 ha1,
      thieleExtDenPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 1) hx0 ha0]

theorem thieleNumPoly_congr_prefix (x₁ x₂ a₁ a₂ : ℕ → K) (m : ℕ)
    (hx : ∀ r ≤ m, x₁ r = x₂ r) (ha : ∀ r ≤ m, a₁ r = a₂ r) :
    thieleNumPoly x₁ a₁ m = thieleNumPoly x₂ a₂ m := by
  rw [thieleNumPoly_def, thieleNumPoly_def]
  exact thieleExtNumPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 2)
    (fun r hr ↦ hx r (by omega)) (fun r hr ↦ ha r (by omega))

theorem thieleDenPoly_congr_prefix (x₁ x₂ a₁ a₂ : ℕ → K) (m : ℕ)
    (hx : ∀ r ≤ m, x₁ r = x₂ r) (ha : ∀ r ≤ m, a₁ r = a₂ r) :
    thieleDenPoly x₁ a₁ m = thieleDenPoly x₂ a₂ m := by
  rw [thieleDenPoly_def, thieleDenPoly_def]
  exact thieleExtDenPoly_congr_prefix x₁ x₂ a₁ a₂ (m + 2)
    (fun r hr ↦ hx r (by omega)) (fun r hr ↦ ha r (by omega))

end PrefixInvariance

section DegreeBounds

variable {K : Type*} [Field K]

/-- Exact Wallis numerator polynomial degree bound: $\deg A_m \le \lfloor (m + 1) / 2 \rfloor$. -/
theorem thieleNumPoly_natDegree_le (x a : ℕ → K) :
    ∀ m : ℕ, (thieleNumPoly x a m).natDegree ≤ (m + 1) / 2
  | 0 => by
    rw [thieleNumPoly_zero, Polynomial.natDegree_C]
  | 1 => by
    rw [thieleNumPoly_one]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C]
      omega
    · rw [Polynomial.natDegree_X_sub_C]
  | m + 2 => by
    rw [thieleNumPoly_succ_succ]
    have ih1 := thieleNumPoly_natDegree_le x a (m + 1)
    have ih0 := thieleNumPoly_natDegree_le x a m
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C]
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_sub_C]
      omega

/-- Exact Wallis denominator polynomial degree bound: $\deg B_m \le \lfloor m / 2 \rfloor$. -/
theorem thieleDenPoly_natDegree_le (x a : ℕ → K) :
    ∀ m : ℕ, (thieleDenPoly x a m).natDegree ≤ m / 2
  | 0 => by
    rw [thieleDenPoly_zero, Polynomial.natDegree_one]
  | 1 => by
    rw [thieleDenPoly_one, Polynomial.natDegree_C]
  | m + 2 => by
    rw [thieleDenPoly_succ_succ]
    have ih1 := thieleDenPoly_natDegree_le x a (m + 1)
    have ih0 := thieleDenPoly_natDegree_le x a m
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C]
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_sub_C]
      omega

end DegreeBounds

section AdaptiveTheorems

variable {K : Type*} [Field K]

open Classical in
/-- **Theorem 1**: If the points $(x_i)_{0 \le i \le n}$ are ordered such
that every two consecutive homogeneous convergents of the Thiele continued fraction are different,
then every diagonal inverse difference $\varphi_i[x_0, \dots, x_i]$ ($0 \le i \le n$) is finite
($\neq \infty$). -/
theorem thiele_exist_of_consecutive_convergents_ne {n : ℕ}
    {x f : Fin (n + 1) → K}
    (hconv : ∀ j : ℕ, j < n →
      thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) j ≠
        thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) (j + 1)) :
    ∀ i ≤ n, (thieleDiagInvDiff (finExtend x) (finExtend f) i).isSome := by
  intro i hi
  cases i with
  | zero =>
    simp
  | succ j =>
    cases h : thieleDiagInvDiff (finExtend x) (finExtend f) (j + 1) with
    | some _ => rfl
    | none =>
      exfalso
      apply hconv j (Nat.lt_of_succ_le hi)
      exact (thieleHomRatFunc_succ_of_none (finExtend x)
        (thieleDiagInvDiff (finExtend x) (finExtend f)) j h).symm

open Classical in
/-- Converse of Theorem 1: for finite inverse-difference coefficients, consecutive Thiele
convergents are distinct in $K(X)$ (when denominators are nonzero) and at every non-node
evaluation point. -/
theorem thiele_consecutive_convergents_ne_of_finite {n : ℕ}
    {x : Fin (n + 1) → K} (a : ℕ → K) :
    (∀ j < n, ∀ z : K, (∀ k ≤ j, z ≠ finExtend x k) →
      thielePolyQuot (finExtend x) a j z ≠ thielePolyQuot (finExtend x) a (j + 1) z) ∧
    (∀ j < n,
      thieleDenPoly (finExtend x) a j ≠ 0 →
      thieleDenPoly (finExtend x) a (j + 1) ≠ 0 →
      thieleRatFunc (finExtend x) a j ≠ thieleRatFunc (finExtend x) a (j + 1)) := by
  refine ⟨fun j _ z hz ↦ thielePolyQuot_ne_succ (finExtend x) a j z hz, ?_⟩
  intro j _ hb0 hb1
  exact thieleRatFunc_ne_succ (finExtend x) a j hb0 hb1

open Classical in
/-- Helper showing that non-equality of the field-valued convergent $A_j(z) / B_j(z) \neq y$ when
$B_j(z) \neq 0$ implies projective non-equality `thielePolyQuot x a j z ≠ some y`. -/
theorem thielePolyQuot_ne_some_of_eval_ne (x a : ℕ → K) (j : ℕ) (z y : K)
    (hb : (thieleDenPoly x a j).eval z ≠ 0)
    (heval : thieleConvergentEval x a j z ≠ y) :
    thielePolyQuot x a j z ≠ some y := by
  classical
  rw [thielePolyQuot_def]
  rw [thieleConvergentEval_def] at heval
  simp only [hb, ↓reduceIte, ne_eq, Option.some.injEq]
  exact heval

open Classical in
/-- Inductive step of **Theorem 2**: given finite inverse differences
$a_0, \dots, a_j$ up to step $j < n$ and a distinct next node $x_{j+1}$ satisfying
$C_j(x_{j+1}) \neq f(x_{j+1})$:
1. the linearized residual $R_j(x_{j+1}, f_{j+1})$ is nonzero;
2. $\varphi_{j+1}[x_0, \dots, x_{j+1}]$ is finite ($\neq \infty$);
3. $B_{j+1}(x_{j+1}) \neq 0$ (via the invertible transfer matrix product);
4. the cross-residual expression
   $-(f_{j+1} B_j(x_{j+1}) - A_j(x_{j+1})) B_{j+1}(x_{j+1}) +
    (f_{j+1} B_{j+1}(x_{j+1}) - A_{j+1}(x_{j+1})) B_j(x_{j+1})$
   is nonzero;
5. consecutive convergents $C_j$ and $C_{j+1}$ differ at every $z \notin \{x_0, \dots, x_j\}$
   and unconditionally in $K(X)$. -/
theorem adaptive_step_properties {n : ℕ}
    {x f : Fin (n + 1) → K} (hx : Function.Injective x)
    {j : ℕ} (hj : j < n) {a : ℕ → K}
    (hdiag : ∀ r ≤ j, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r))
    (hadapt : thielePolyQuot (finExtend x) a j (finExtend x (j + 1)) ≠
      some (finExtend f (j + 1))) :
    thieleResidual (finExtend x) a j (finExtend x (j + 1)) (finExtend f (j + 1)) ≠ 0 ∧
    (∃ a_next : K,
      thieleDiagInvDiff (finExtend x) (finExtend f) (j + 1) = some a_next ∧
      let a' := Function.update a (j + 1) a_next
      (thieleDenPoly (finExtend x) a' (j + 1)).eval (finExtend x (j + 1)) ≠ 0 ∧
      -(thieleResidual (finExtend x) a' j (finExtend x (j + 1)) (finExtend f (j + 1))) *
          (thieleDenPoly (finExtend x) a' (j + 1)).eval (finExtend x (j + 1)) +
        thieleResidual (finExtend x) a' (j + 1) (finExtend x (j + 1)) (finExtend f (j + 1)) *
          (thieleDenPoly (finExtend x) a' j).eval (finExtend x (j + 1)) ≠ 0 ∧
      (∀ z : K, (∀ k ≤ j, z ≠ finExtend x k) →
        thielePolyQuot (finExtend x) a' j z ≠ thielePolyQuot (finExtend x) a' (j + 1) z) ∧
      thieleRatFunc (finExtend x) a' j ≠ thieleRatFunc (finExtend x) a' (j + 1)) := by
  classical
  have hres_ne :
      thieleResidual (finExtend x) a j (finExtend x (j + 1)) (finExtend f (j + 1)) ≠ 0 := by
    intro hres0
    rw [thieleResidual_def] at hres0
    by_cases hb0 : (thieleDenPoly (finExtend x) a j).eval (finExtend x (j + 1)) = 0
    · have ha0 : (thieleNumPoly (finExtend x) a j).eval (finExtend x (j + 1)) = 0 := by
        have hr := hres0
        simp only [hb0, mul_zero, zero_sub, neg_eq_zero] at hr
        exact hr
      rcases thieleNumPoly_denPoly_not_both_zero (finExtend x) a j (finExtend x (j + 1))
        (fun k hk ↦ finExtend_injOn hx (by omega) (by omega) (by omega)) with hna | hnb
      · exact hna ha0
      · exact hnb hb0
    · apply hadapt
      rw [thielePolyQuot_def]
      simp only [hb0, ↓reduceIte, Option.some.injEq]
      rw [div_eq_iff hb0]
      exact (sub_eq_zero.mp hres0).symm
  obtain ⟨a_next, ha_next⟩ :
      ∃ a_next : K, thieleDiagInvDiff (finExtend x) (finExtend f) (j + 1) = some a_next := by
    rw [thieleDiagInvDiff_def]
    cases j with
    | zero =>
      have h0 : thieleInvDiff (finExtend x) (finExtend f) 0 0 = some (a 0) := by
        simpa [thieleDiagInvDiff_def] using hdiag 0 le_rfl
      rw [thieleInvDiff_succ_of_some_some _ _ 0 1 h0 (thieleInvDiff_zero _ _ 1)]
      have hne01 : finExtend f 1 ≠ a 0 := by
        intro heq
        apply hres_ne
        simp [thieleResidual_def, heq]
      simp [hne01]
    | succ d =>
      rw [thieleInvDiff_succ_eq_residual_ratio (finExtend x) (finExtend f) a (d + 1) (by omega)
        hdiag (d + 2) (fun r hr ↦ finExtend_injOn hx (by omega) (by omega) (by omega))]
      simp [hres_ne]
  refine ⟨hres_ne, a_next, ha_next, ?_⟩
  set a' := Function.update a (j + 1) a_next
  have hdiag' : ∀ r ≤ j + 1, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a' r) := by
    intro r hr
    rcases Nat.of_le_succ hr with hrj | rfl
    · have hne : r ≠ j + 1 := by omega
      simp [a', Function.update_of_ne hne, hdiag r hrj]
    · simp [a', ha_next]
  have hinterp := thieleConvergent_interpolates (finExtend x) (finExtend f) a' (j + 1)
    (fun r s hr hs hrs ↦ finExtend_injOn hx (by omega) (by omega) hrs) hdiag'
  have hb_next : (thieleDenPoly (finExtend x) a' (j + 1)).eval (finExtend x (j + 1)) ≠ 0 :=
    hinterp.2.1
  have hb_j : (thieleDenPoly (finExtend x) a' j).eval (finExtend x j) ≠ 0 :=
    (thieleConvergent_interpolates (finExtend x) (finExtend f) a' j
      (fun r s hr hs hrs ↦ finExtend_injOn hx (by omega) (by omega) hrs)
      (fun r hr ↦ hdiag' r (Nat.le_succ_of_le hr))).2.1
  have hb0 : thieleDenPoly (finExtend x) a' j ≠ 0 := fun h ↦ hb_j (by simp [h])
  have hb1 : thieleDenPoly (finExtend x) a' (j + 1) ≠ 0 := fun h ↦ hb_next (by simp [h])
  have hres_next :
      thieleResidual (finExtend x) a' (j + 1) (finExtend x (j + 1)) (finExtend f (j + 1)) = 0 :=
    hinterp.1 (j + 1) le_rfl
  have hres_j' :
      thieleResidual (finExtend x) a' j (finExtend x (j + 1)) (finExtend f (j + 1)) ≠ 0 := by
    have hnum_eq := thieleNumPoly_congr_prefix (finExtend x) (finExtend x) a' a j
      (fun _ _ ↦ rfl) (fun r hr ↦ by simp [a', Function.update_of_ne (by omega : r ≠ j + 1)])
    have hden_eq := thieleDenPoly_congr_prefix (finExtend x) (finExtend x) a' a j
      (fun _ _ ↦ rfl) (fun r hr ↦ by simp [a', Function.update_of_ne (by omega : r ≠ j + 1)])
    simpa only [thieleResidual_def, hnum_eq, hden_eq] using hres_ne
  refine ⟨hb_next, ?_, fun z hz ↦ thielePolyQuot_ne_succ (finExtend x) a' j z hz,
    thieleRatFunc_ne_succ (finExtend x) a' j hb0 hb1⟩
  rw [hres_next, zero_mul, add_zero]
  exact mul_ne_zero (neg_ne_zero.mpr hres_j') hb_next

open Classical in
/-- **Theorem 2**: If the distinct points $(x_i)_{0 \le i \le n}$ are
ordered using an adaptive strategy where in each step $0 \le j < n$ (given finite
$\varphi_0, \dots, \varphi_j$) we have $C_j(x_{j+1}) \neq f(x_{j+1})$, then:
1. every diagonal inverse difference $\varphi_i[x_0, \dots, x_i]$ ($0 \le i \le n$) is finite
   ($\neq \infty$);
2. every two consecutive convergents $C_j, C_{j+1}$ ($0 \le j < n$) are unconditionally distinct
   pointwise off $\{x_0, \dots, x_j\}$, in $K(X)$ via `thieleRatFunc`, and on the homogeneous
   convergent carrier `thieleHomRatFunc` of Theorem 1;
3. $B_i(x_i) \neq 0$ for every $0 \le i \le n$, and $C_n$ interpolates $(x_i, f_i)$ for all
   $0 \le i \le n$ (in the linearized sense $f_i B_n(x_i) - A_n(x_i) = 0$, and
   $A_n(x_i) / B_n(x_i) = f_i$ whenever $B_n(x_i) \neq 0$, in particular at $i = n$). -/
theorem thiele_adaptive_different_and_exist {n : ℕ}
    {x f : Fin (n + 1) → K} (hx : Function.Injective x)
    (hadapt : ∀ (j : ℕ), j < n → ∀ (a : ℕ → K),
      (∀ r ≤ j, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r)) →
      thielePolyQuot (finExtend x) a j (finExtend x (j + 1)) ≠ some (finExtend f (j + 1))) :
    ∃ a : ℕ → K,
      (∀ i ≤ n, thieleDiagInvDiff (finExtend x) (finExtend f) i = some (a i)) ∧
      (∀ j < n, ∀ z : K, (∀ k ≤ j, z ≠ finExtend x k) →
        thielePolyQuot (finExtend x) a j z ≠ thielePolyQuot (finExtend x) a (j + 1) z) ∧
      (∀ j < n,
        thieleRatFunc (finExtend x) a j ≠ thieleRatFunc (finExtend x) a (j + 1)) ∧
      (∀ j < n,
        thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) j ≠
          thieleHomRatFunc (finExtend x)
            (thieleDiagInvDiff (finExtend x) (finExtend f)) (j + 1)) ∧
      (∀ i ≤ n, (thieleDenPoly (finExtend x) a i).eval (finExtend x i) ≠ 0) ∧
      (∀ i ≤ n,
        thieleResidual (finExtend x) a n (finExtend x i) (finExtend f i) = 0) ∧
      (∀ i ≤ n, (thieleDenPoly (finExtend x) a n).eval (finExtend x i) ≠ 0 →
        thieleConvergentEval (finExtend x) a n (finExtend x i) = finExtend f i) := by
  have hex : ∀ m ≤ n, ∃ a : ℕ → K,
      ∀ r ≤ m, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ finExtend f 0, fun r hr ↦ ?_⟩
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      simp
    | succ j ih =>
      intro hjn
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hjn)
      have hj : j < n := Nat.lt_of_succ_le hjn
      obtain ⟨_, a_next, ha_next, _⟩ :=
        adaptive_step_properties hx hj ha (hadapt j hj a ha)
      refine ⟨Function.update a (j + 1) a_next, fun r hr ↦ ?_⟩
      rcases Nat.of_le_succ hr with hrj | rfl
      · simp [Function.update_of_ne (by omega : r ≠ j + 1), ha r hrj]
      · simp [ha_next]
  obtain ⟨a, ha⟩ := hex n le_rfl
  have hinterp := thieleConvergent_interpolates (finExtend x) (finExtend f) a n
    (fun r s hr hs hrs ↦ finExtend_injOn hx (by omega) (by omega) hrs) ha
  have hden_eval : ∀ i ≤ n, (thieleDenPoly (finExtend x) a i).eval (finExtend x i) ≠ 0 :=
    fun i hi ↦ (thieleConvergent_interpolates (finExtend x) (finExtend f) a i
      (fun r s hr hs hrs ↦ finExtend_injOn hx (by omega) (by omega) hrs)
      (fun r hr ↦ ha r (Nat.le_trans hr hi))).2.1
  have hrat_ne : ∀ j < n,
      thieleRatFunc (finExtend x) a j ≠ thieleRatFunc (finExtend x) a (j + 1) := by
    intro j hj
    have hb0 : thieleDenPoly (finExtend x) a j ≠ 0 :=
      fun h ↦ hden_eval j (Nat.le_of_lt hj) (by simp [h])
    have hb1 : thieleDenPoly (finExtend x) a (j + 1) ≠ 0 :=
      fun h ↦ hden_eval (j + 1) hj (by simp [h])
    exact thieleRatFunc_ne_succ (finExtend x) a j hb0 hb1
  have hhom_eq : ∀ i ≤ n,
      thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) i =
        thieleRatFunc (finExtend x) a i := by
    intro i hi
    rw [thieleHomRatFunc_def, thieleRatFunc_def,
      thieleHomNumPoly_eq_thieleNumPoly (finExtend x) a _ i
        (fun r hr ↦ ha r (Nat.le_trans hr hi)),
      thieleHomDenPoly_eq_thieleDenPoly (finExtend x) a _ i
        (fun r hr ↦ ha r (Nat.le_trans hr hi))]
  have hhom_ne : ∀ j < n,
      thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) j ≠
        thieleHomRatFunc (finExtend x)
          (thieleDiagInvDiff (finExtend x) (finExtend f)) (j + 1) := by
    intro j hj
    rw [hhom_eq j (Nat.le_of_lt hj), hhom_eq (j + 1) hj]
    exact hrat_ne j hj
  exact ⟨a, ha, fun j _ z hz ↦ thielePolyQuot_ne_succ (finExtend x) a j z hz,
    hrat_ne, hhom_ne, hden_eval, hinterp.1, hinterp.2.2⟩

end AdaptiveTheorems

section RemarkTwo

open Classical in
/-- **Remark 2 (projective zero after intermediate $\infty$)**: When an intermediate off-diagonal
inverse difference $\varphi_{i+1}[x_0, \dots, x_i, x_k] = \infty$ (`none`) occurs for $k > i + 1$
while the diagonal entry $\varphi_{i+1}[x_0, \dots, x_{i+1}]$ is finite, projective arithmetic
produces $\varphi_{i+2}[x_0, \dots, x_{i+1}, x_k] = 0$ (`some 0`) at the next step. -/
theorem thieleInvDiff_succ_succ_eq_some_zero_of_none {K : Type*} [Field K]
    (x f : ℕ → K) (i k : ℕ) {a_next : K}
    (hdiag : thieleDiagInvDiff x f (i + 1) = some a_next)
    (hinf : thieleInvDiff x f (i + 1) k = none) :
    thieleInvDiff x f (i + 2) k = some 0 :=
  thieleInvDiff_succ_of_some_none x f (i + 1) k
    ((thieleDiagInvDiff_def x f (i + 1)).symm.trans hdiag) hinf

open Classical in
/-- **Remark 2 (necessity and sufficiency of intermediate $\infty$ for a zero inverse
difference)**: Whenever $x_k \neq x_i$, the inverse difference
$\varphi_{i+1}[x_0, \dots, x_i, x_k]$ vanishes (`some 0`) if and only if the diagonal entry
$\varphi_i[x_0, \dots, x_i]$ is finite (`isSome`) and the previous-row entry
$\varphi_i[x_0, \dots, x_{i-1}, x_k]$ is infinite (`none`). -/
theorem thieleInvDiff_succ_eq_some_zero_iff {K : Type*} [Field K]
    (x f : ℕ → K) (i k : ℕ) (hx : x k ≠ x i) :
    thieleInvDiff x f (i + 1) k = some 0 ↔
      (thieleDiagInvDiff x f i).isSome ∧ thieleInvDiff x f i k = none := by
  classical
  rw [thieleDiagInvDiff_def]
  cases hd : thieleInvDiff x f i i with
  | none =>
    rw [thieleInvDiff_succ_of_none x f i k hd]
    simp
  | some a =>
    cases hc : thieleInvDiff x f i k with
    | none =>
      rw [thieleInvDiff_succ_of_some_none x f i k hd hc]
      simp
    | some b =>
      rw [thieleInvDiff_succ_of_some_some x f i k hd hc]
      simp only [Option.isSome_some, true_and, reduceCtorEq, iff_false]
      split_ifs with hba
      · simp
      · simp only [Option.some.injEq]
        exact div_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hba)

/-- **Remark 2 (convergent collapse when $\varphi_{m+2} = 0$)**: If the $(m+2)$-nd inverse
difference vanishes ($a_{m+2} = 0$), then $X - x_{m+1}$ factors out of both Wallis polynomials
$A_{m+2}$ and $B_{m+2}$, so $B_{m+2}(x_{m+1}) = 0$ and the rational convergent collapses in
$K(X)$ to $C_{m+2} = C_m$. -/
theorem thieleRatFunc_eq_pred_pred_of_zero {K : Type*} [Field K]
    (x a : ℕ → K) (m : ℕ) (h0 : a (m + 2) = 0) :
    thieleNumPoly x a (m + 2) =
      (Polynomial.X - Polynomial.C (x (m + 1))) * thieleNumPoly x a m ∧
    thieleDenPoly x a (m + 2) =
      (Polynomial.X - Polynomial.C (x (m + 1))) * thieleDenPoly x a m ∧
    (thieleDenPoly x a (m + 2)).eval (x (m + 1)) = 0 ∧
    thieleRatFunc x a (m + 2) = thieleRatFunc x a m := by
  have hnum : thieleNumPoly x a (m + 2) =
      (Polynomial.X - Polynomial.C (x (m + 1))) * thieleNumPoly x a m := by
    rw [thieleNumPoly_succ_succ, h0, map_zero, zero_mul, zero_add]
  have hden : thieleDenPoly x a (m + 2) =
      (Polynomial.X - Polynomial.C (x (m + 1))) * thieleDenPoly x a m := by
    rw [thieleDenPoly_succ_succ, h0, map_zero, zero_mul, zero_add]
  have heval : (thieleDenPoly x a (m + 2)).eval (x (m + 1)) = 0 := by
    rw [hden]
    simp
  have hrat : thieleRatFunc x a (m + 2) = thieleRatFunc x a m := by
    rw [thieleRatFunc_def, thieleRatFunc_def, hnum, hden, map_mul, map_mul]
    have hne : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (x (m + 1))) ≠ 0 := by
      intro h
      exact Polynomial.X_sub_C_ne_zero (x (m + 1))
        (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))
    exact mul_div_mul_left _ _ hne
  exact ⟨hnum, hden, heval, hrat⟩

/-- **Remark 2 (tolerance stopping criterion equivalence)**: The remaining-node maximum
interpolation residual is strictly less than $\mathrm{tol} \cdot \max_{i < j \le n} \|f_j\|$
if and only if every remaining node $k$ ($i < k \le n$) satisfies the uniform relative accuracy
bound $\|C_i(x_k) - f_k\| < \mathrm{tol} \cdot M_{\mathrm{rem}}$. -/
theorem thiele_stopping_criterion_iff {K : Type*} [NormedField K] {n : ℕ}
    (x a : ℕ → K) (f : Fin (n + 1) → K) (i : ℕ) (hi : i < n) (tol : ℝ) :
    let rem : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ i < k.1)
    have hrem : rem.Nonempty := ⟨⟨n, Nat.lt_succ_self n⟩, by simp [rem, hi]⟩
    (rem.sup' hrem (fun k ↦ ‖thieleConvergentEval x a i (x k.1) - f k‖) <
        tol * rem.sup' hrem (fun j ↦ ‖f j‖)) ↔
      ∀ k : Fin (n + 1), i < k.1 →
        ‖thieleConvergentEval x a i (x k.1) - f k‖ <
          tol * rem.sup' hrem (fun j ↦ ‖f j‖) := by
  intro rem hrem
  rw [Finset.sup'_lt_iff]
  simp [rem]

/-- **Remark 2 (tolerance stopping criterion bound)**: When the remaining-node maximum
interpolation residual is strictly less than $\mathrm{tol} \cdot \max_{i < j \le n} \|f_j\|$,
every remaining node $k$ ($i < k \le n$) satisfies the uniform relative accuracy bound
$\|C_i(x_k) - f_k\| < \mathrm{tol} \cdot M_{\mathrm{rem}}$. -/
theorem thiele_stopping_criterion_bound {K : Type*} [NormedField K] {n : ℕ}
    (x a : ℕ → K) (f : Fin (n + 1) → K) (i : ℕ) (hi : i < n) (tol : ℝ) :
    let rem : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ i < k.1)
    have hrem : rem.Nonempty := ⟨⟨n, Nat.lt_succ_self n⟩, by simp [rem, hi]⟩
    (rem.sup' hrem (fun k ↦ ‖thieleConvergentEval x a i (x k.1) - f k‖) <
        tol * rem.sup' hrem (fun j ↦ ‖f j‖)) →
      ∀ k : Fin (n + 1), i < k.1 →
        ‖thieleConvergentEval x a i (x k.1) - f k‖ <
          tol * rem.sup' hrem (fun j ↦ ‖f j‖) :=
  fun h ↦ (thiele_stopping_criterion_iff x a f i hi tol).mp h

end RemarkTwo

section NonVacuityWitnesses

private theorem witness_nodes_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℚ) := by
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
    simp at hij

private theorem witness_prefix_and_hadapt (c : ℚ) (hc : (2 : ℚ) ≠ c) :
    let x : Fin 3 → ℚ := ![0, 1, 2]
    let f : Fin 3 → ℚ := ![0, 1, c]
    thieleDiagInvDiff (finExtend x) (finExtend f) 0 = some 0 ∧
    thieleInvDiff (finExtend x) (finExtend f) 1 1 = some 1 ∧
    thieleDiagInvDiff (finExtend x) (finExtend f) 1 = some 1 ∧
    (∀ (j : ℕ), j < 2 → ∀ (a : ℕ → ℚ),
      (∀ r ≤ j, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r)) →
      thielePolyQuot (finExtend x) a j (finExtend x (j + 1)) ≠ some (finExtend f (j + 1))) := by
  intro x f
  have hd0 : thieleDiagInvDiff (finExtend x) (finExtend f) 0 = some 0 := by
    simp [f]
  have h11 : thieleInvDiff (finExtend x) (finExtend f) 1 1 = some 1 := by
    rw [thieleInvDiff_succ_of_some_some _ _ 0 1
      (thieleInvDiff_zero _ _ 0) (thieleInvDiff_zero _ _ 1)]
    simp [x, f]
  have hd1 : thieleDiagInvDiff (finExtend x) (finExtend f) 1 = some 1 := by
    rw [thieleDiagInvDiff_def]
    exact h11
  refine ⟨hd0, h11, hd1, fun j hj a ha ↦ ?_⟩
  match j with
  | 0 =>
    have ha0 : a 0 = 0 := Option.some.inj ((ha 0 le_rfl).symm.trans hd0)
    rw [thielePolyQuot_def, thieleNumPoly_zero, thieleDenPoly_zero]
    simp [ha0, f]
  | 1 =>
    have ha0 : a 0 = 0 := Option.some.inj ((ha 0 (by omega)).symm.trans hd0)
    have ha1 : a 1 = 1 := Option.some.inj ((ha 1 le_rfl).symm.trans hd1)
    rw [thielePolyQuot_def, thieleNumPoly_one, thieleDenPoly_one]
    simp only [ha0, ha1, finExtend_lt x (by omega : 0 < 3), finExtend_lt x (by omega : 2 < 3),
      finExtend_lt f (by omega : 2 < 3), x, f, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    simp [hc]

/-- Unconditional non-degenerate three-point witness ($n = 2$, $K = \mathbb{Q}$, $x = (0, 1, 2)$,
$f = (0, 1, 4)$) jointly satisfying the hypotheses of Theorem 1
(`thiele_exist_of_consecutive_convergents_ne`) and Theorem 2
(`thiele_adaptive_different_and_exist`), with explicit finite diagonal inverse differences
$\varphi_0 = 0$, $\varphi_1 = 1$, and $\varphi_2 = -2$. -/
theorem thiele_adaptive_and_exist_nonvacuous_witness :
    let x : Fin 3 → ℚ := ![0, 1, 2]
    let f : Fin 3 → ℚ := ![0, 1, 4]
    Function.Injective x ∧
    (∀ (j : ℕ), j < 2 → ∀ (a : ℕ → ℚ),
      (∀ r ≤ j, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r)) →
      thielePolyQuot (finExtend x) a j (finExtend x (j + 1)) ≠ some (finExtend f (j + 1))) ∧
    (∀ j : ℕ, j < 2 →
      thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) j ≠
        thieleHomRatFunc (finExtend x)
          (thieleDiagInvDiff (finExtend x) (finExtend f)) (j + 1)) ∧
    thieleDiagInvDiff (finExtend x) (finExtend f) 0 = some 0 ∧
    thieleDiagInvDiff (finExtend x) (finExtend f) 1 = some 1 ∧
    thieleDiagInvDiff (finExtend x) (finExtend f) 2 = some (-2) := by
  intro x f
  have hx : Function.Injective x := witness_nodes_injective
  obtain ⟨hd0, h11, hd1, hadapt⟩ := witness_prefix_and_hadapt 4 (by norm_num)
  have h12 : thieleInvDiff (finExtend x) (finExtend f) 1 2 = some (1 / 2) := by
    rw [thieleInvDiff_succ_of_some_some _ _ 0 2
      (thieleInvDiff_zero _ _ 0) (thieleInvDiff_zero _ _ 2)]
    simp only [finExtend_lt x (by omega : 0 < 3), finExtend_lt x (by omega : 2 < 3),
      finExtend_lt f (by omega : 0 < 3), finExtend_lt f (by omega : 2 < 3), x, f]
    norm_num
  have hd2 : thieleDiagInvDiff (finExtend x) (finExtend f) 2 = some (-2) := by
    rw [thieleDiagInvDiff_def, thieleInvDiff_succ_of_some_some _ _ 1 2 h11 h12]
    simp only [finExtend_lt x (by omega : 1 < 3), finExtend_lt x (by omega : 2 < 3), x]
    norm_num
  have hdec : (fun a b : ℚ ↦ Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℚ) :=
    Subsingleton.elim _ _
  have hdiag_eq : @thieleDiagInvDiff ℚ _ (fun a b ↦ Classical.propDecidable (a = b)) =
      @thieleDiagInvDiff ℚ _ inferInstance :=
    congr_arg (fun d : DecidableEq ℚ ↦ @thieleDiagInvDiff ℚ _ d) hdec
  have hquot_eq : @thielePolyQuot ℚ _ (fun a b ↦ Classical.propDecidable (a = b)) =
      @thielePolyQuot ℚ _ inferInstance :=
    congr_arg (fun d : DecidableEq ℚ ↦ @thielePolyQuot ℚ _ d) hdec
  obtain ⟨_, _, _, _, hhom_ne', _, _, _⟩ :=
    thiele_adaptive_different_and_exist (f := f) hx (by
      simpa only [hdiag_eq, hquot_eq] using hadapt)
  have hhom_ne : ∀ j : ℕ, j < 2 →
      thieleHomRatFunc (finExtend x) (thieleDiagInvDiff (finExtend x) (finExtend f)) j ≠
        thieleHomRatFunc (finExtend x)
          (thieleDiagInvDiff (finExtend x) (finExtend f)) (j + 1) := by
    simpa only [hdiag_eq] using hhom_ne'
  exact ⟨hx, hadapt, hhom_ne, hd0, hd1, hd2⟩

/-- Unconditional non-degenerate three-point adaptive witness ($n = 2$, $K = \mathbb{Q}$,
$x = (0, 1, 2)$, $f = (0, 1, 0)$) satisfying the full adaptive hypothesis of Theorem 2 while
exhibiting Remark 2's phenomenon: $\varphi_1[x_0, x_2] = \infty$ (`none`),
$\varphi_2[x_0, x_1, x_2] = 0$ (`some 0`), $B_2(x_1) = 0$, and $C_2 = C_0$ in $\mathbb{Q}(X)$. -/
theorem thiele_adaptive_zero_invDiff_witness :
    let x : Fin 3 → ℚ := ![0, 1, 2]
    let f : Fin 3 → ℚ := ![0, 1, 0]
    Function.Injective x ∧
    (∀ (j : ℕ), j < 2 → ∀ (a : ℕ → ℚ),
      (∀ r ≤ j, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r)) →
      thielePolyQuot (finExtend x) a j (finExtend x (j + 1)) ≠ some (finExtend f (j + 1))) ∧
    thieleInvDiff (finExtend x) (finExtend f) 1 2 = none ∧
    thieleDiagInvDiff (finExtend x) (finExtend f) 2 = some 0 ∧
    (∀ a : ℕ → ℚ,
      (∀ r ≤ 2, thieleDiagInvDiff (finExtend x) (finExtend f) r = some (a r)) →
      (thieleDenPoly (finExtend x) a 2).eval (finExtend x 1) = 0 ∧
      thieleRatFunc (finExtend x) a 2 = thieleRatFunc (finExtend x) a 0) := by
  intro x f
  have hx : Function.Injective x := witness_nodes_injective
  obtain ⟨_, h11, _, hadapt⟩ := witness_prefix_and_hadapt 0 (by norm_num)
  have h12 : thieleInvDiff (finExtend x) (finExtend f) 1 2 = none := by
    rw [thieleInvDiff_succ_of_some_some _ _ 0 2
      (thieleInvDiff_zero _ _ 0) (thieleInvDiff_zero _ _ 2)]
    simp [f]
  have hd2 : thieleDiagInvDiff (finExtend x) (finExtend f) 2 = some 0 := by
    rw [thieleDiagInvDiff_def]
    exact thieleInvDiff_succ_of_some_none _ _ 1 2 h11 h12
  refine ⟨hx, hadapt, h12, hd2, fun a ha ↦ ?_⟩
  have ha2 : a 2 = 0 := Option.some.inj ((ha 2 le_rfl).symm.trans hd2)
  have hcol := thieleRatFunc_eq_pred_pred_of_zero (finExtend x) a 0 ha2
  exact ⟨hcol.2.2.1, hcol.2.2.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_10957
