module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v1), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DRSubmodular
public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import Papers.arxiv_2307_09616.Defs
public import Papers.arxiv_2307_09616.LyapunovContinuous
public import Papers.arxiv_2307_09616.ReducedDomain

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized Aided Frank-Wolfe Variant via Potential Function Analysis

Formalization of Algorithm `\label{algorithm 2}` and Subsection `\label{subsection 4.3}` of
`arXiv:2307.09616v1` (*Continuous Non-monotone DR-submodular Maximization with Down-closed
Convex Constraint*), proved under standard Lean axioms.

We formalize the discrete-time potential function and error-decomposed approximation framework,
the two-phase discretized Aided Frank-Wolfe Variant algorithm (`alg2StepSize`, `alg2Iterate`,
`alg2UpperBound`), domain feasibility and coordinate exponential upper bounds across both phases,
existence of linear-maximization trajectories over compact down-closed convex domains, exact
nonpositivity of the ODE discretization errors $Err_1$ and $Err_2$ for Table 3 parameters, the
quadratic smoothness error bound $\sum Err_3 = O(DL / (N_1 + N_2))$, the $0.385 - \varepsilon$
expected and best-of-two approximation guarantees in $O(DL / \varepsilon)$ iterations (including
the $\delta$-approximate stationary extension and the $(1 - 1 / N)^{-j}$ step-size observation),
and a joint intended-domain non-vacuity witness on a non-box linear packing polytope.

## Source correspondence

- `sample.tex`, Subsection `\label{subsection 4.3}`, Definition 17 and Eqs. (35)--(39)
  (`\label{potential function}`--`\label{potential optimization problem}`, lines 791--841):
  `discretePotential`, `discretePotential_eq_lyapunovFn`, `discretePotential_step_ge`,
  `discretePotential_approx_of_step_bounds`, `discretePotential_approx_of_nonpos_errors`.
- `sample.tex`, Algorithm `\label{algorithm 2}` (lines 764--786): `alg2Grid`, `alg2StepSize`,
  `alg2UpperBound`, `alg2Iterate`, `alg2Iterate_mem_of_mem`, `alg2Iterate_coord_le`,
  `exists_alg2_trajectory`.
- `sample.tex`, Subsection `\label{subsection 4.3}`, Eqs. (40)--(41) (`\label{approximation ratio
  in potential function}`, lines 844--863, splitting Algorithm `\label{algorithm 2}` at the exact
  switch index $j < N_1$ vs. $j \ge N_1$): `alg2Err1`, `alg2Err1_def`, `alg2Err1_apply`,
  `alg2Err1_nonpos`, `alg2Err2`, `alg2Err2_def`, `alg2Err2_apply`, `alg2Err2_nonpos`,
  `table3_a_discrete_err1`, `table3_h_discrete_err2`, `table3_discrete_vel_coeff`,
  `alg2_expected_potential_approx`.
- `sample.tex`, Eq. (42), Theorem 18, and Section 4.3 / Section 5 remarks (lines 866--884, 900):
  `euclidNormSq_smul`, `alg2_step_sq_sum_eq`, `alg2_step_sq_sum_le`,
  `alg2_expected_approx_of_steps`, `alg2_expected_approx_0385_of_gap`,
  `discretized_alg2_theorem18`, `discretized_alg2_theorem18_0372`,
  `discretized_alg2_best_of_two_0385`, `discretized_alg2_approx_stationary_0385`,
  `alg2_geom_weight_step_sizes`, `exists_discretized_alg2_0385_witness`.

## Formalization notes

As in Eq. (27) (`\label{ upper bound of x^*}`, `sample.tex`, lines 661--663; see
`exists_counterexample_bernoulli_sup_gt_lattice_sup`), the per-step Bernoulli expectation of
$F((\mathbf{x}^* \wedge \pi) \vee \mathbf{1}_A)$ and $F(\mathbf{x}^* \wedge \mathbf{1}_A)$ is
bounded via the Hadamard combinations $F(\mathbf{x}^* + \mathbf{y} \odot (\mathbf{1} -
\mathbf{x}^*))$ and $F(\mathbf{y} \odot \mathbf{x}^*)$ before applying
`stationary_two_mul_ge_hadamard` and `stationary_hadamard_mul_le`.
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators

/-! ### Discrete potential function and error-decomposed approximation bounds -/

/-- Discrete-time potential function `E(j) = a(j) F(x(j)) + h(j) F(y) - d(j) F(xStar)`. -/
def discretePotential {n : ℕ} (a h d : ℕ → ℝ) (F : (Fin n → ℝ) → ℝ) (y xStar : Fin n → ℝ)
    (x : ℕ → (Fin n → ℝ)) (j : ℕ) : ℝ :=
  a j * F (x j) + h j * F y - d j * F xStar
/-- Unfolding equation for `discretePotential`. -/
theorem discretePotential_def {n : ℕ} (a h d : ℕ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (y xStar : Fin n → ℝ) (x : ℕ → (Fin n → ℝ)) :
    discretePotential a h d F y xStar x = fun j ↦ a j * F (x j) + h j * F y - d j * F xStar := by
  rfl
/-- Evaluation formula for `discretePotential`. -/
@[simp] theorem discretePotential_apply {n : ℕ} (a h d : ℕ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (y xStar : Fin n → ℝ) (x : ℕ → (Fin n → ℝ)) (j : ℕ) :
    discretePotential a h d F y xStar x j = a j * F (x j) + h j * F y - d j * F xStar := by rfl
/-- On any time grid `t : ℕ → ℝ`, `discretePotential` agrees with `lyapunovFn` at `t j`. -/
theorem discretePotential_eq_lyapunovFn {n : ℕ} (a h d : ℝ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (y xStar : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℕ → ℝ) (j : ℕ) :
    discretePotential (fun k ↦ a (t k)) (fun k ↦ h (t k)) (fun k ↦ d (t k)) F y xStar
        (fun k ↦ x (t k)) j = lyapunovFn a h d F y xStar x (t j) := by
  rw [discretePotential_apply, lyapunovFn_apply]

/-- One-step lower bound on the increment of `discretePotential` under `L`-smoothness, a discrete
upper bound on `F xStar`, and the discrete parameter-error identities. -/
theorem discretePotential_step_ge {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L X F) {a h d p q r err1 err2 err3 : ℕ → ℝ} {y xStar : Fin n → ℝ}
    {x v : ℕ → (Fin n → ℝ)} {j : ℕ} (hxj : x j ∈ X) (hxj1 : x (j + 1) ∈ X)
    (ha1 : 0 ≤ a (j + 1)) (hd : d j ≤ d (j + 1))
    (hup : F xStar ≤ p j * F (x j) + q j * dotProduct (gradVec F (x j)) (v j) + r j * F y)
    (hvel : a (j + 1) • (x (j + 1) - x j) = ((d (j + 1) - d j) * q j) • v j)
    (herr1 : a (j + 1) - a j - (d (j + 1) - d j) * p j = -err1 j)
    (herr2 : h (j + 1) - h j - (d (j + 1) - d j) * r j = -err2 j)
    (herr3 : a (j + 1) * L / 2 * euclidNormSq (x (j + 1) - x j) = err3 j) :
    -err1 j * F (x j) - err2 j * F y - err3 j ≤
      discretePotential a h d F y xStar x (j + 1) - discretePotential a h d F y xStar x j := by
  have hsmooth := mul_le_mul_of_nonneg_left (hL.quad_lower_bound hxj hxj1) ha1
  have hdot : a (j + 1) * dotProduct (gradVec F (x j)) (x (j + 1) - x j) =
      (d (j + 1) - d j) * q j * dotProduct (gradVec F (x j)) (v j) := by
    rw [← smul_eq_mul, ← dotProduct_smul, hvel, dotProduct_smul, smul_eq_mul]
  have hd_up := mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr hd)
  rw [mul_sub, mul_add, show a (j + 1) * (L / 2 * euclidNormSq (x (j + 1) - x j)) = err3 j by
    rw [← herr3]; ring] at hsmooth
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show (d (j + 1) - d j) * p j = a (j + 1) - a j + err1 j by linarith,
    show (d (j + 1) - d j) * r j = h (j + 1) - h j + err2 j by linarith, ← hdot] at hd_up
  simp only [discretePotential_apply, add_mul, sub_mul] at hd_up ⊢; linarith

/-- Telescoping approximation ratio bound for `discretePotential` over `N` steps with positive-part
discretization errors `max (err1 j) 0`, `max (err2 j) 0`, and quadratic error `err3 j`. -/
theorem discretePotential_approx_of_step_bounds {n : ℕ} {a h d err1 err2 err3 : ℕ → ℝ}
    {F : (Fin n → ℝ) → ℝ} {y xStar : Fin n → ℝ} {x : ℕ → (Fin n → ℝ)} {N : ℕ}
    (hstep : ∀ j ∈ Finset.range N, -err1 j * F (x j) - err2 j * F y - err3 j ≤
      discretePotential a h d F y xStar x (j + 1) - discretePotential a h d F y xStar x j)
    (hFx_nonneg : ∀ j ∈ Finset.range N, 0 ≤ F (x j))
    (hFx_le : ∀ j ∈ Finset.range N, F (x j) ≤ F xStar) (hFy_nonneg : 0 ≤ F y)
    (hden : 0 < a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) :
    (d N - d 0 - ∑ j ∈ Finset.range N, max (err1 j) 0) /
          (a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) * F xStar +
        a 0 / (a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) * F (x 0) -
        (∑ j ∈ Finset.range N, err3 j) /
          (a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) ≤
      a N / (a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) * F (x N) +
        (h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) /
          (a N + h N - h 0 + ∑ j ∈ Finset.range N, max (err2 j) 0) * F y := by
  have hterm_ge :
      ∑ j ∈ Finset.range N, (-max (err1 j) 0 * F xStar - max (err2 j) 0 * F y - err3 j) ≤
      discretePotential a h d F y xStar x N - discretePotential a h d F y xStar x 0 := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      ((Finset.sum_le_sum hstep).trans_eq (Finset.sum_range_sub _ N))
    have h1 : err1 j * F (x j) ≤ max (err1 j) 0 * F xStar := by
      rcases le_or_gt (err1 j) 0 with hle | hgt
      · rw [max_eq_right hle, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hle (hFx_nonneg j hj)
      · rw [max_eq_left hgt.le]; exact mul_le_mul_of_nonneg_left (hFx_le j hj) hgt.le
    linarith [mul_le_mul_of_nonneg_right (le_max_left (err2 j) 0) hFy_nonneg]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul, ← Finset.sum_mul,
    discretePotential_apply] at hterm_ge
  simp only [div_mul_eq_mul_div]; rw [← add_div, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- When `err1 j ≤ 0` and `err2 j ≤ 0` for all `j < N`, and `0 ≤ a 0`, `0 ≤ F (x 0)`, the
potential approximation bound reduces cleanly without `err1⁺` or `err2⁺` penalties. -/
theorem discretePotential_approx_of_nonpos_errors {n : ℕ} {a h d err1 err2 err3 : ℕ → ℝ}
    {F : (Fin n → ℝ) → ℝ} {y xStar : Fin n → ℝ} {x : ℕ → (Fin n → ℝ)} {N : ℕ}
    (hstep : ∀ j ∈ Finset.range N, -err1 j * F (x j) - err2 j * F y - err3 j ≤
      discretePotential a h d F y xStar x (j + 1) - discretePotential a h d F y xStar x j)
    (herr1 : ∀ j ∈ Finset.range N, err1 j ≤ 0) (herr2 : ∀ j ∈ Finset.range N, err2 j ≤ 0)
    (hFx_nonneg : ∀ j ∈ Finset.range N, 0 ≤ F (x j))
    (hFx_le : ∀ j ∈ Finset.range N, F (x j) ≤ F xStar) (hFy_nonneg : 0 ≤ F y)
    (ha0 : 0 ≤ a 0) (hx0 : 0 ≤ F (x 0)) (hden : 0 < a N + h N - h 0) :
    (d N - d 0) / (a N + h N - h 0) * F xStar -
        (∑ j ∈ Finset.range N, err3 j) / (a N + h N - h 0) ≤
      a N / (a N + h N - h 0) * F (x N) + (h N - h 0) / (a N + h N - h 0) * F y := by
  have hs1 : ∑ j ∈ Finset.range N, max (err1 j) 0 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ max_eq_right (herr1 j hj)
  have hs2 : ∑ j ∈ Finset.range N, max (err2 j) 0 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ max_eq_right (herr2 j hj)
  have hbase := discretePotential_approx_of_step_bounds hstep hFx_nonneg hFx_le hFy_nonneg
    (by simpa [hs2] using hden)
  simp only [hs1, hs2, sub_zero, add_zero] at hbase
  linarith [mul_nonneg (div_nonneg ha0 hden.le) hx0]

/-! ### Discretized Aided Frank-Wolfe Variant: grid, step sizes, feasibility, and bounds -/

/-- Uniform discretization time grid `t_j = j / (N₁ + N₂)`. -/
noncomputable def alg2Grid (N₁ N₂ j : ℕ) : ℝ := (j : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
/-- Unfolding equation for `alg2Grid`. -/
theorem alg2Grid_def (N₁ N₂ j : ℕ) : alg2Grid N₁ N₂ j = (j : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) := by rfl
/-- Evaluation formula for `alg2Grid`. -/
@[simp] theorem alg2Grid_apply (N₁ N₂ j : ℕ) :
    alg2Grid N₁ N₂ j = (j : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) := by rfl
/-- At `j = 0`, `alg2Grid N₁ N₂ 0 = 0`. -/
theorem alg2Grid_zero (N₁ N₂ : ℕ) : alg2Grid N₁ N₂ 0 = 0 := by simp
/-- At the terminal step `N₁ + N₂`, `alg2Grid N₁ N₂ (N₁ + N₂) = 1` when `0 < N₁ + N₂`. -/
theorem alg2Grid_total {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) : alg2Grid N₁ N₂ (N₁ + N₂) = 1 := by
  rw [alg2Grid_apply, div_self (Nat.cast_pos.mpr hN).ne']
/-- Whenever `j ≤ N₁ + N₂` and `0 < N₁ + N₂`, `alg2Grid N₁ N₂ j ∈ [0, 1]`. -/
theorem alg2Grid_mem_Icc {N₁ N₂ j : ℕ} (hN : 0 < N₁ + N₂) (hj : j ≤ N₁ + N₂) :
    alg2Grid N₁ N₂ j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hj)⟩
/-- Uniform step width `alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j = 1 / (N₁ + N₂)`. -/
theorem alg2Grid_succ_sub (N₁ N₂ j : ℕ) : alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j =
    1 / ((N₁ + N₂ : ℕ) : ℝ) := by simp only [alg2Grid_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma alg2Grid_le_theta {N₁ N₂ j : ℕ} (hj : j ≤ N₁) :
    alg2Grid N₁ N₂ j ≤ (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg _)

private lemma theta_lt_alg2Grid_succ {N₁ N₂ j : ℕ} (hN : 0 < N₁ + N₂) (hj : N₁ ≤ j) :
    (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) < alg2Grid N₁ N₂ (j + 1) :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_of_le hj)) (Nat.cast_pos.mpr hN)

/-- Step size of the discretized Aided Frank-Wolfe Variant: `1 - exp (-1 / (N₁ + N₂))` for
`j < N₁` and `1 / ((N₁ + N₂) * exp (1 / (N₁ + N₂)))` for `j ≥ N₁`. -/
noncomputable def alg2StepSize (N₁ N₂ j : ℕ) : ℝ :=
  if j < N₁ then 1 - Real.exp (-(1 / ((N₁ + N₂ : ℕ) : ℝ)))
  else 1 / (((N₁ + N₂ : ℕ) : ℝ) * Real.exp (1 / ((N₁ + N₂ : ℕ) : ℝ)))
/-- Unfolding equation for `alg2StepSize`. -/
theorem alg2StepSize_def (N₁ N₂ j : ℕ) : alg2StepSize N₁ N₂ j =
    if j < N₁ then 1 - Real.exp (-(1 / ((N₁ + N₂ : ℕ) : ℝ)))
    else 1 / (((N₁ + N₂ : ℕ) : ℝ) * Real.exp (1 / ((N₁ + N₂ : ℕ) : ℝ))) := by rfl
/-- Evaluation formula for `alg2StepSize`. -/
@[simp] theorem alg2StepSize_apply (N₁ N₂ j : ℕ) : alg2StepSize N₁ N₂ j =
    if j < N₁ then 1 - Real.exp (-(1 / ((N₁ + N₂ : ℕ) : ℝ)))
    else 1 / (((N₁ + N₂ : ℕ) : ℝ) * Real.exp (1 / ((N₁ + N₂ : ℕ) : ℝ))) := by rfl
/-- Phase-1 step size formula (`j < N₁`). -/
theorem alg2StepSize_of_lt {N₁ N₂ j : ℕ} (hj : j < N₁) :
    alg2StepSize N₁ N₂ j = 1 - Real.exp (-(1 / ((N₁ + N₂ : ℕ) : ℝ))) := by simp [hj]
/-- Phase-2 step size formula (`N₁ ≤ j`). -/
theorem alg2StepSize_of_ge {N₁ N₂ j : ℕ} (hj : N₁ ≤ j) :
    alg2StepSize N₁ N₂ j = 1 / (((N₁ + N₂ : ℕ) : ℝ) * Real.exp (1 / ((N₁ + N₂ : ℕ) : ℝ))) := by
  simp [not_lt.mpr hj]
/-- Every step size `alg2StepSize N₁ N₂ j` is nonnegative. -/
theorem alg2StepSize_nonneg (N₁ N₂ j : ℕ) : 0 ≤ alg2StepSize N₁ N₂ j := by
  by_cases hj : j < N₁
  · rw [alg2StepSize_of_lt hj, sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg _))
  · rw [alg2StepSize_of_ge (not_lt.mp hj)]; positivity
/-- When `0 < N₁ + N₂`, every step size is bounded above by `1 / (N₁ + N₂)`. -/
theorem alg2StepSize_le_inv_total {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) (j : ℕ) :
    alg2StepSize N₁ N₂ j ≤ 1 / ((N₁ + N₂ : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  by_cases hj : j < N₁
  · rw [alg2StepSize_of_lt hj]; linarith [Real.add_one_le_exp (-(1 / ((N₁ + N₂ : ℕ) : ℝ)))]
  · rw [alg2StepSize_of_ge (not_lt.mp hj), one_div, one_div]
    exact inv_anti₀ hpos (le_mul_of_one_le_right hpos.le (Real.one_le_exp (inv_nonneg.mpr hpos.le)))

/-- Upper bound vector constraining the linear maximization subproblem at step `j`:
`(1 - x) * charVec Aᶜ` for `j < N₁` and `1 - x` for `j ≥ N₁`. -/
def alg2UpperBound {n : ℕ} (A : Finset (Fin n)) (N₁ j : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 - x) * (if j < N₁ then charVec Aᶜ else 1)
/-- Unfolding equation for `alg2UpperBound`. -/
theorem alg2UpperBound_def {n : ℕ} (A : Finset (Fin n)) (N₁ j : ℕ) (x : Fin n → ℝ) :
    alg2UpperBound A N₁ j x = (1 - x) * (if j < N₁ then charVec Aᶜ else 1) := by rfl
/-- Evaluation formula for `alg2UpperBound`. -/
@[simp] theorem alg2UpperBound_apply {n : ℕ} (A : Finset (Fin n)) (N₁ j : ℕ) (x : Fin n → ℝ)
    (i : Fin n) :
    alg2UpperBound A N₁ j x i = (1 - x i) * (if j < N₁ then charVec Aᶜ i else 1) := by
  simp only [alg2UpperBound_def, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; split_ifs <;> simp
/-- When `x ≤ 1`, `0 ≤ alg2UpperBound A N₁ j x`. -/
theorem alg2UpperBound_nonneg {n : ℕ} (A : Finset (Fin n)) (N₁ j : ℕ) {x : Fin n → ℝ}
    (hx : x ≤ 1) : 0 ≤ alg2UpperBound A N₁ j x := fun i ↦ by
  rw [alg2UpperBound_apply]; refine mul_nonneg (sub_nonneg.mpr (hx i)) ?_
  split_ifs <;> [exact (mem_unitCube_iff.mp (charVec_mem_unitCube Aᶜ)).1 i; exact zero_le_one]

/-- Discrete iterates generated by a velocity sequence `v : ℕ → (Fin n → ℝ)` starting from
`0` with step sizes `alg2StepSize N₁ N₂ j`. -/
noncomputable def alg2Iterate {n : ℕ} (N₁ N₂ : ℕ) (v : ℕ → (Fin n → ℝ)) : ℕ → (Fin n → ℝ)
  | 0 => 0
  | j + 1 => alg2Iterate N₁ N₂ v j + alg2StepSize N₁ N₂ j • v j
/-- Base iterate `alg2Iterate N₁ N₂ v 0 = 0`. -/
@[simp] theorem alg2Iterate_zero {n : ℕ} (N₁ N₂ : ℕ) (v : ℕ → (Fin n → ℝ)) :
    alg2Iterate N₁ N₂ v 0 = 0 := by rfl
/-- Step recurrence `alg2Iterate N₁ N₂ v (j + 1) = x j + alg2StepSize N₁ N₂ j • v j`. -/
@[simp] theorem alg2Iterate_succ {n : ℕ} (N₁ N₂ : ℕ) (v : ℕ → (Fin n → ℝ)) (j : ℕ) :
    alg2Iterate N₁ N₂ v (j + 1) = alg2Iterate N₁ N₂ v j + alg2StepSize N₁ N₂ j • v j := by rfl

private lemma alg2Iterate_eq_sum {n : ℕ} (N₁ N₂ : ℕ) (v : ℕ → (Fin n → ℝ)) (k : ℕ) :
    alg2Iterate N₁ N₂ v k = ∑ j ∈ Finset.range k, alg2StepSize N₁ N₂ j • v j := by
  induction k with | zero => simp | succ k ih => rw [alg2Iterate_succ, ih, Finset.sum_range_succ]

private lemma sum_smul_mem_convex_of_zero_mem {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP0 : (0 : Fin n → ℝ) ∈ P) (hP_conv : Convex ℝ P) {w : ℕ → ℝ} {v : ℕ → (Fin n → ℝ)}
    (k : ℕ) (hw0 : ∀ j ∈ Finset.range k, 0 ≤ w j)
    (hw_sum : ∑ j ∈ Finset.range k, w j ≤ 1) (hv : ∀ j ∈ Finset.range k, v j ∈ P) :
    (∑ j ∈ Finset.range k, w j • v j) ∈ P := by
  have hmem := hP_conv.sum_mem (t := Finset.univ)
    (w := fun | none => 1 - ∑ j ∈ Finset.range k, w j | some (j : Fin k) => w j.val)
    (z := fun | none => 0 | some (j : Fin k) => v j.val)
    (fun | none, _ => sub_nonneg.mpr hw_sum | some j, _ => hw0 j.val (Finset.mem_range.mpr j.isLt))
    (by simp [Fintype.sum_option, Fin.sum_univ_eq_sum_range])
    (fun | none, _ => hP0 | some j, _ => hv j.val (Finset.mem_range.mpr j.isLt))
  rw [Fintype.sum_option] at hmem; simp only [smul_zero, zero_add] at hmem
  rwa [Fin.sum_univ_eq_sum_range (fun j ↦ w j • v j) k] at hmem

/-- Discrete feasibility of `alg2Iterate`: when `P` is a down-closed convex domain, `0 < N₁ + N₂`,
and `v j ∈ P` for all `j < N₁ + N₂`, every iterate `alg2Iterate N₁ N₂ v k` (`k ≤ N₁ + N₂`)
remains in `P`. -/
theorem alg2Iterate_mem_of_mem {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    {v : ℕ → (Fin n → ℝ)} (hv : ∀ j < N₁ + N₂, v j ∈ P) {k : ℕ} (hk : k ≤ N₁ + N₂) :
    alg2Iterate N₁ N₂ v k ∈ P := by
  rw [alg2Iterate_eq_sum]
  have hw_sum : ∑ j ∈ Finset.range k, alg2StepSize N₁ N₂ j ≤ 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ alg2StepSize_le_inv_total hN j).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)
  exact sum_smul_mem_convex_of_zero_mem hP.zero_mem hP.convex k
    (fun j _ ↦ alg2StepSize_nonneg N₁ N₂ j) hw_sum
    (fun j hj ↦ hv j ((Finset.mem_range.mp hj).trans_le hk))

private lemma exp_neg_le_one_sub_mul_exp_neg (u : ℝ) :
    Real.exp (-u) ≤ 1 - u * Real.exp (-u) := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith

/-- Discrete coordinatewise exponential upper bounds for `alg2Iterate`: setting
`θ := N₁ / (N₁ + N₂)`, every coordinate `i ∈ A` satisfies
`alg2Iterate N₁ N₂ v k i ≤ table3_thetaA θ (alg2Grid N₁ N₂ k)` and every `i ∈ Aᶜ` satisfies
`alg2Iterate N₁ N₂ v k i ≤ table3_thetaAc (alg2Grid N₁ N₂ k)` for all `k ≤ N₁ + N₂`. -/
theorem alg2Iterate_coord_le {n : ℕ} {A : Finset (Fin n)} {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    {v : ℕ → (Fin n → ℝ)}
    (hv : ∀ j < N₁ + N₂, v j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ v j))
    {k : ℕ} (hk : k ≤ N₁ + N₂) (i : Fin n) :
    (i ∈ A → alg2Iterate N₁ N₂ v k i ≤
      table3_thetaA ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) (alg2Grid N₁ N₂ k)) ∧
    (i ∈ Aᶜ → alg2Iterate N₁ N₂ v k i ≤ table3_thetaAc (alg2Grid N₁ N₂ k)) := by
  let N : ℝ := ((N₁ + N₂ : ℕ) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr hN
  have hη_le1 : ∀ j, alg2StepSize N₁ N₂ j ≤ 1 := fun j ↦
    (alg2StepSize_le_inv_total hN j).trans ((div_le_one hN_pos).mpr (Nat.one_le_cast.mpr hN))
  have hone_sub_ge : ∀ j, Real.exp (-(1 / N)) ≤ 1 - alg2StepSize N₁ N₂ j := fun j ↦ by
    by_cases hj : j < N₁
    · rw [alg2StepSize_of_lt hj]; ring_nf; exact le_rfl
    · rw [alg2StepSize_of_ge (not_lt.mp hj), show 1 / (N * Real.exp (1 / N)) =
        (1 / N) * Real.exp (-(1 / N)) by rw [Real.exp_neg]; field_simp [hN_pos.ne']]
      exact exp_neg_le_one_sub_mul_exp_neg (1 / N)
  have hphase1 : ∀ m ≤ N₁, i ∈ A → alg2Iterate N₁ N₂ v m i ≤ 0 := fun m hm hiA ↦ by
    induction m with | zero => simp | succ m ih =>
      have hv_m := hv m (lt_of_lt_of_le hm (Nat.le_add_right N₁ N₂)) i
      simp only [alg2UpperBound_apply, show m < N₁ from hm, ↓reduceIte, charVec_apply,
        Finset.mem_compl, hiA, not_true_eq_false, mul_zero] at hv_m
      have hnon := mul_le_mul_of_nonneg_left hv_m (alg2StepSize_nonneg N₁ N₂ m)
      rw [alg2Iterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [ih (Nat.le_of_succ_le hm)]
  have hstep_exp : ∀ (b c : ℕ), Real.exp (-((b : ℝ) / N)) ≤ 1 - alg2Iterate N₁ N₂ v c i →
      v c i ≤ 1 - alg2Iterate N₁ N₂ v c i →
      Real.exp (-(((b + 1 : ℕ) : ℝ) / N)) ≤ 1 - alg2Iterate N₁ N₂ v (c + 1) i := fun b c hb hvc ↦ by
    have hrec : (1 - alg2StepSize N₁ N₂ c) * (1 - alg2Iterate N₁ N₂ v c i) ≤
        1 - alg2Iterate N₁ N₂ v (c + 1) i := by
      rw [alg2Iterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hvc (alg2StepSize_nonneg N₁ N₂ c)]
    have hprod := mul_le_mul (hone_sub_ge c) hb (Real.exp_pos _).le (sub_nonneg.mpr (hη_le1 c))
    rw [← Real.exp_add, show -(1 / N) + -((b : ℝ) / N) = -(((b + 1 : ℕ) : ℝ) / N) by
      push_cast; ring] at hprod
    exact hprod.trans hrec
  refine ⟨fun hiA ↦ ?_, fun hiAc ↦ ?_⟩
  · by_cases hk1 : k ≤ N₁
    · rw [table3_thetaA_of_le (alg2Grid_le_theta hk1)]; exact hphase1 k hk1 hiA
    · obtain ⟨m, rfl⟩ : ∃ m, k = N₁ + m := ⟨k - N₁, by omega⟩
      have hphase2 : ∀ m, N₁ + m ≤ N₁ + N₂ →
          Real.exp (-((m : ℝ) / N)) ≤ 1 - alg2Iterate N₁ N₂ v (N₁ + m) i := fun m hm ↦ by
        induction m with | zero => simp; linarith [hphase1 N₁ le_rfl hiA] | succ m ih =>
          have hv_m := hv (N₁ + m) (Nat.lt_of_succ_le hm) i
          simp only [alg2UpperBound_apply, show ¬ (N₁ + m < N₁) by omega, ↓reduceIte, mul_one]
            at hv_m
          simpa [Nat.add_assoc] using hstep_exp m (N₁ + m) (ih ((Nat.le_succ _).trans hm)) hv_m
      rw [table3_thetaA_of_gt (show (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) < alg2Grid N₁ N₂ (N₁ + m) from
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_of_not_ge hk1)) (Nat.cast_pos.mpr hN)),
        show alg2Grid N₁ N₂ (N₁ + m) - (N₁ : ℝ) / N = (m : ℝ) / N by
          dsimp only [N]; simp only [alg2Grid_apply, Nat.cast_add]; ring]
      linarith [hphase2 m hk]
  · have hAc : ∀ m ≤ N₁ + N₂, Real.exp (-((m : ℝ) / N)) ≤ 1 - alg2Iterate N₁ N₂ v m i := by
      intro m hm; induction m with | zero => simp | succ m ih =>
        refine hstep_exp m m (ih (Nat.le_of_succ_le hm)) ?_
        by_cases hjm : m < N₁ <;>
          simpa [alg2UpperBound_apply, hjm, charVec_apply, hiAc] using hv m hm i
    rw [table3_thetaAc_apply, alg2Grid_apply]; linarith [hAc k hk]

private lemma exists_alg2_step_choice {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    (N₁ j : ℕ) (x : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, x ∈ P → v ∈ P ∧ v ≤ alg2UpperBound A N₁ j x ∧
      ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j x →
        dotProduct (gradVec F x) w ≤ dotProduct (gradVec F x) v := by
  by_cases hx : x ∈ P
  · obtain ⟨v, hvS, hvmax⟩ := (hP.isCompact.inter_right isClosed_Iic).exists_isMaxOn
      ⟨0, hP.zero_mem, alg2UpperBound_nonneg A N₁ j (hP.isDownClosed.le_one_of_mem hx)⟩
      (show Continuous fun w : Fin n → ℝ ↦ dotProduct (gradVec F x) w by
        simp only [dotProduct]; fun_prop).continuousOn
    exact ⟨v, fun _ ↦ ⟨hvS.1, hvS.2, fun w hwP hwu ↦ hvmax ⟨hwP, hwu⟩⟩⟩
  · exact ⟨0, fun h ↦ absurd h hx⟩

/-- Existence of a valid Algorithm 2 trajectory: for every down-closed convex domain `P`,
objective `F`, subset `A`, and positive horizon `0 < N₁ + N₂`, there exists a velocity policy
`v : ℕ → (Fin n → ℝ)` satisfying feasibility, upper bounds, and linear-maximization optimality
at every step `j < N₁ + N₂`. -/
theorem exists_alg2_trajectory {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) :
    ∃ v : ℕ → (Fin n → ℝ), (∀ j < N₁ + N₂, v j ∈ P) ∧
      (∀ j < N₁ + N₂, v j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ v j)) ∧
      (∀ j < N₁ + N₂, ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ v j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ v j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ v j)) (v j)) := by
  let xRec : ℕ → Fin n → ℝ := Nat.rec 0 fun j xj ↦
    xj + alg2StepSize N₁ N₂ j • Classical.choose (exists_alg2_step_choice hP F A N₁ j xj)
  let v : ℕ → (Fin n → ℝ) := fun j ↦ Classical.choose (exists_alg2_step_choice hP F A N₁ j (xRec j))
  have hiter : ∀ k, alg2Iterate N₁ N₂ v k = xRec k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [alg2Iterate_succ, ih]
  have hmem : ∀ k ≤ N₁ + N₂, xRec k ∈ P ∧ ∀ j < k, v j ∈ P ∧
      v j ≤ alg2UpperBound A N₁ j (xRec j) ∧ ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j (xRec j) →
        dotProduct (gradVec F (xRec j)) w ≤ dotProduct (gradVec F (xRec j)) (v j) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hP.zero_mem, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro hk; have ihk := ih (Nat.le_of_succ_le hk)
      have hv_all : ∀ j < k + 1, v j ∈ P ∧ v j ≤ alg2UpperBound A N₁ j (xRec j) ∧
          ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j (xRec j) →
            dotProduct (gradVec F (xRec j)) w ≤ dotProduct (gradVec F (xRec j)) (v j) :=
        fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ihk.2 j)
          (fun h ↦ h ▸ Classical.choose_spec (exists_alg2_step_choice hP F A N₁ k (xRec k)) ihk.1)
      have heq : alg2Iterate N₁ N₂ (fun j ↦ if j < k + 1 then v j else 0) (k + 1) =
          xRec (k + 1) := by
        rw [← hiter (k + 1), alg2Iterate_eq_sum, alg2Iterate_eq_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
      refine ⟨heq ▸ alg2Iterate_mem_of_mem hP hN (v := fun j ↦ if j < k + 1 then v j else 0)
        (fun j _ ↦ by split_ifs with hjk <;> [exact (hv_all j hjk).1; exact hP.zero_mem]) hk,
        hv_all⟩
  have hN_spec := (hmem (N₁ + N₂) le_rfl).2
  exact ⟨v, fun j hj ↦ (hN_spec j hj).1, fun j hj ↦ by rw [hiter j]; exact (hN_spec j hj).2.1,
    fun j hj ↦ by rw [hiter j]; exact (hN_spec j hj).2.2⟩

/-! ### Table 3 discretization errors and expected potential bound -/

/-- Phase-1/2 Table 3 discrete error `Err₁(j)`: `0` for `j < N₁` and
`exp (t_j) * (1 + (t_{j+1} - t_j)) - exp (t_{j+1})` for `j ≥ N₁`. -/
noncomputable def alg2Err1 (N₁ N₂ j : ℕ) : ℝ :=
  if j < N₁ then 0
  else Real.exp (alg2Grid N₁ N₂ j) * (1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j)) -
    Real.exp (alg2Grid N₁ N₂ (j + 1))
/-- Unfolding equation for `alg2Err1`. -/
theorem alg2Err1_def (N₁ N₂ j : ℕ) : alg2Err1 N₁ N₂ j = if j < N₁ then 0 else
    Real.exp (alg2Grid N₁ N₂ j) * (1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j)) -
      Real.exp (alg2Grid N₁ N₂ (j + 1)) := by rfl
/-- Evaluation formula for `alg2Err1`. -/
@[simp] theorem alg2Err1_apply (N₁ N₂ j : ℕ) : alg2Err1 N₁ N₂ j = if j < N₁ then 0 else
    Real.exp (alg2Grid N₁ N₂ j) * (1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j)) -
      Real.exp (alg2Grid N₁ N₂ (j + 1)) := by rfl

/-- Phase-1/2 Table 3 discrete error `Err₂(j)`: `1 + (t_{j+1} - t_j) - exp (t_{j+1} - t_j)` for
`j < N₁` and `0` for `j ≥ N₁`. -/
noncomputable def alg2Err2 (N₁ N₂ j : ℕ) : ℝ :=
  if j < N₁ then 1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) -
    Real.exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j)
  else 0
/-- Unfolding equation for `alg2Err2`. -/
theorem alg2Err2_def (N₁ N₂ j : ℕ) : alg2Err2 N₁ N₂ j =
    if j < N₁ then 1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) -
      Real.exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) else 0 := by rfl
/-- Evaluation formula for `alg2Err2`. -/
@[simp] theorem alg2Err2_apply (N₁ N₂ j : ℕ) : alg2Err2 N₁ N₂ j =
    if j < N₁ then 1 + (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) -
      Real.exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) else 0 := by rfl

/-- `alg2Err1 N₁ N₂ j ≤ 0` for all `N₁, N₂, j`. -/
theorem alg2Err1_nonpos (N₁ N₂ j : ℕ) : alg2Err1 N₁ N₂ j ≤ 0 := by
  by_cases hj : j < N₁
  · simp [hj]
  · simp only [alg2Err1_apply, hj, ↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j))
      (Real.exp_pos (alg2Grid N₁ N₂ j)).le
    rw [← Real.exp_add, add_sub_cancel] at hmul; linarith

/-- `alg2Err2 N₁ N₂ j ≤ 0` for all `N₁, N₂, j`. -/
theorem alg2Err2_nonpos (N₁ N₂ j : ℕ) : alg2Err2 N₁ N₂ j ≤ 0 := by
  by_cases hj : j < N₁
  · simp only [alg2Err2_apply, hj, ↓reduceIte]
    linarith [Real.add_one_le_exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j)]
  · simp [hj]

private lemma table3_d_alg2Grid_of_ge {N₁ N₂ j : ℕ} (hN : 0 < N₁ + N₂) (hj : N₁ ≤ j) :
    table3_d ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) (alg2Grid N₁ N₂ j) =
      Real.exp ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) *
        (alg2Grid N₁ N₂ j + 1 - (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [show alg2Grid N₁ N₂ N₁ = (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) from rfl,
      table3_d_of_le le_rfl]; ring
  · exact table3_d_of_gt (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr hN))

private lemma table3_h_alg2Grid_of_ge {N₁ N₂ j : ℕ} (hN : 0 < N₁ + N₂) (hj : N₁ ≤ j) :
    table3_h ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) (alg2Grid N₁ N₂ j) =
      Real.exp ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) *
        (alg2Grid N₁ N₂ j + 2 - (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)) - alg2Grid N₁ N₂ j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [show alg2Grid N₁ N₂ N₁ = (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) from rfl,
      table3_h_of_le le_rfl]; ring
  · exact table3_h_of_gt (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr hN))

/-- Exact Table 3 discrete `a`-equation matching `alg2Err1 N₁ N₂ j`. -/
theorem table3_a_discrete_err1 {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) (j : ℕ) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    table3_a (alg2Grid N₁ N₂ (j + 1)) - table3_a (alg2Grid N₁ N₂ j) -
        (table3_d θ (alg2Grid N₁ N₂ (j + 1)) - table3_d θ (alg2Grid N₁ N₂ j)) *
          (if j < N₁ then 1 else Real.exp (alg2Grid N₁ N₂ j - θ)) =
      -alg2Err1 N₁ N₂ j := by
  intro θ; by_cases hj : j < N₁
  · simp only [hj, ↓reduceIte, table3_a_apply, alg2Err1_apply, mul_one]
    rw [table3_d_of_le (alg2Grid_le_theta hj.le), table3_d_of_le (alg2Grid_le_theta hj),
      sub_self, neg_zero]
  · have hj_ge := not_lt.mp hj; simp only [hj, ↓reduceIte, table3_a_apply, alg2Err1_apply]
    rw [table3_d_of_gt (theta_lt_alg2Grid_succ hN hj_ge), table3_d_alg2Grid_of_ge hN hj_ge]
    have hexp : Real.exp θ * Real.exp (alg2Grid N₁ N₂ j - θ) = Real.exp (alg2Grid N₁ N₂ j) := by
      rw [← Real.exp_add, add_sub_cancel]
    linear_combination -(alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) * hexp

/-- Exact Table 3 discrete `h`-equation matching `alg2Err2 N₁ N₂ j`. -/
theorem table3_h_discrete_err2 {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) (j : ℕ) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    table3_h θ (alg2Grid N₁ N₂ (j + 1)) - table3_h θ (alg2Grid N₁ N₂ j) -
        (table3_d θ (alg2Grid N₁ N₂ (j + 1)) - table3_d θ (alg2Grid N₁ N₂ j)) *
          (if j < N₁ then 2 - Real.exp (-alg2Grid N₁ N₂ j) else 1 - Real.exp (-θ)) =
      -alg2Err2 N₁ N₂ j := by
  intro θ; by_cases hj : j < N₁
  · have hj1 : j + 1 ≤ N₁ := hj
    simp only [hj, ↓reduceIte, alg2Err2_apply]
    rw [table3_h_of_le (alg2Grid_le_theta hj.le), table3_h_of_le (alg2Grid_le_theta hj1),
      table3_d_of_le (alg2Grid_le_theta hj.le), table3_d_of_le (alg2Grid_le_theta hj1)]
    have h1 : Real.exp (alg2Grid N₁ N₂ (j + 1)) * Real.exp (-alg2Grid N₁ N₂ j) =
        Real.exp (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) := by
      rw [← Real.exp_add, ← sub_eq_add_neg]
    have h2 : Real.exp (alg2Grid N₁ N₂ j) * Real.exp (-alg2Grid N₁ N₂ j) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination h1 - h2
  · have hj_ge := not_lt.mp hj; simp only [hj, ↓reduceIte, alg2Err2_apply]
    rw [table3_h_of_gt (theta_lt_alg2Grid_succ hN hj_ge), table3_h_alg2Grid_of_ge hN hj_ge,
      table3_d_of_gt (theta_lt_alg2Grid_succ hN hj_ge), table3_d_alg2Grid_of_ge hN hj_ge]
    have hexp : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (alg2Grid N₁ N₂ (j + 1) - alg2Grid N₁ N₂ j) * hexp

/-- Exact velocity-coefficient identity linking Table 3 `d, q, a` to `alg2StepSize`. -/
theorem table3_discrete_vel_coeff {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) (j : ℕ) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    (table3_d θ (alg2Grid N₁ N₂ (j + 1)) - table3_d θ (alg2Grid N₁ N₂ j)) *
        (if j < N₁ then 1 else Real.exp (alg2Grid N₁ N₂ j - θ)) =
      table3_a (alg2Grid N₁ N₂ (j + 1)) * alg2StepSize N₁ N₂ j := by
  intro θ; have hN_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hsub := alg2Grid_succ_sub N₁ N₂ j
  by_cases hj : j < N₁
  · have hj1 : j + 1 ≤ N₁ := hj
    simp only [hj, ↓reduceIte, mul_one, table3_a_apply, alg2StepSize_of_lt hj]
    rw [table3_d_of_le (alg2Grid_le_theta hj1), table3_d_of_le (alg2Grid_le_theta hj.le),
      mul_sub, mul_one, ← Real.exp_add,
      show alg2Grid N₁ N₂ (j + 1) + -(1 / ((N₁ + N₂ : ℕ) : ℝ)) = alg2Grid N₁ N₂ j by linarith]
  · have hj_ge := not_lt.mp hj; simp only [hj, ↓reduceIte, table3_a_apply, alg2StepSize_of_ge hj_ge]
    rw [table3_d_of_gt (theta_lt_alg2Grid_succ hN hj_ge), table3_d_alg2Grid_of_ge hN hj_ge,
      show (Real.exp θ * (alg2Grid N₁ N₂ (j + 1) + 1 - θ) -
        Real.exp θ * (alg2Grid N₁ N₂ j + 1 - θ)) * Real.exp (alg2Grid N₁ N₂ j - θ) =
        Real.exp θ * Real.exp (alg2Grid N₁ N₂ j - θ) * (1 / ((N₁ + N₂ : ℕ) : ℝ)) by
        linear_combination Real.exp (alg2Grid N₁ N₂ j - θ) * Real.exp θ * hsub,
      ← Real.exp_add, add_sub_cancel, show Real.exp (alg2Grid N₁ N₂ (j + 1)) =
        Real.exp (alg2Grid N₁ N₂ j) * Real.exp (1 / ((N₁ + N₂ : ℕ) : ℝ)) by
        rw [← Real.exp_add]; congr 1; linarith]
    field_simp [hN_pos.ne', (Real.exp_pos (1 / ((N₁ + N₂ : ℕ) : ℝ))).ne']

private lemma alg2_step_grad_bound {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P) {N₁ N₂ j : ℕ} (hN : 0 < N₁ + N₂) (hj : j < N₁ + N₂)
    {A : Finset (Fin n)} {xj vj : Fin n → ℝ} (hxj : xj ∈ P) (hdiff : DifferentiableAt ℝ F xj)
    (hbound : ∀ i, (i ∈ A → xj i ≤ table3_thetaA ((N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ))
        (alg2Grid N₁ N₂ j)) ∧ (i ∈ Aᶜ → xj i ≤ table3_thetaAc (alg2Grid N₁ N₂ j)))
    (hopt : ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j xj →
      dotProduct (gradVec F xj) w ≤ dotProduct (gradVec F xj) vj) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let p_j := if j < N₁ then 1 else Real.exp (alg2Grid N₁ N₂ j - θ)
    let cInf_j := if j < N₁ then 1 else 0
    let cSup_j := if j < N₁ then table3_thetaAc (alg2Grid N₁ N₂ j) else 1 - Real.exp (-θ)
    F xStar ≤ p_j * F xj + p_j * dotProduct (gradVec F xj) vj +
      cInf_j * F (xStar ⊓ charVec A) + cSup_j * F (xStar ⊔ charVec A) := by
  intro θ p_j cInf_j cSup_j
  have hx_c := hP.isDownClosed.subset_unitCube hxj
  have hxStar_c := hP.isDownClosed.subset_unitCube hxStar
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg N₁) (Nat.cast_nonneg (N₁ + N₂))
  let θA := table3_thetaA θ (alg2Grid N₁ N₂ j); let θAc := table3_thetaAc (alg2Grid N₁ N₂ j)
  let piA : ℝ → ℝ := fun _ ↦ if j < N₁ then 0 else 1
  have hpiA : piA (alg2Grid N₁ N₂ j) ∈ Set.Icc (0 : ℝ) 1 := by dsimp [piA]; split_ifs <;> simp
  let π := piControlVec A piA (fun _ ↦ 1) (alg2Grid N₁ N₂ j)
  have hπ' := mem_unitCube_iff.mp
    (piControlVec_mem_unitCube A (piAc := fun _ ↦ 1) hpiA ⟨zero_le_one, le_rfl⟩)
  have hlow := aided_sup_inf_lower_bound_of_piAc_eq_one hf hcont hnonneg hx_c hxStar_c A
    (table3_thetaA_nonneg θ _) (table3_thetaA_le_thetaAc hθ0 (alg2Grid_mem_Icc hN hj.le).1)
    (table3_thetaAc_le_one _) (fun i hi ↦ (hbound i).1 hi) (fun i hi ↦ (hbound i).2 hi)
    (piA := piA) (piAc := fun _ ↦ 1) (t := alg2Grid N₁ N₂ j) hpiA rfl
  let w := xj ⊔ (π ⊓ xStar) - xj
  have hw_le_xStar : w ≤ π ⊓ xStar := fun i ↦ by
    simp only [w, Pi.sub_apply, Pi.sup_apply]; by_cases hle : xj i ≤ (π ⊓ xStar) i
    · rw [max_eq_right hle]; exact sub_le_self _ ((mem_unitCube_iff.mp hx_c).1 i)
    · rw [max_eq_left (le_of_not_ge hle), sub_self]
      exact le_min (hπ'.1 i) ((mem_unitCube_iff.mp hxStar_c).1 i)
  have hw_le : w ≤ alg2UpperBound A N₁ j xj := fun i ↦ by
    simp only [w, alg2UpperBound_apply, Pi.sub_apply, Pi.sup_apply]
    by_cases hle : xj i ≤ (π ⊓ xStar) i
    · rw [max_eq_right hle]
      have hx0i : (0 : ℝ) ≤ xj i := (mem_unitCube_iff.mp hx_c).1 i
      have hmin : (π ⊓ xStar) i ≤ π i := inf_le_left
      have hx1i : (π ⊓ xStar) i ≤ 1 := inf_le_right.trans ((mem_unitCube_iff.mp hxStar_c).2 i)
      by_cases hi : i ∈ A <;> by_cases hj1 : j < N₁ <;>
        simp only [π, piA, piControlVec_apply, hi, hj1, charVec_apply, Finset.mem_compl,
          not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, mul_one] at hmin ⊢ <;>
        nlinarith
    · rw [max_eq_left (le_of_not_ge hle), sub_self]
      simpa using alg2UpperBound_nonneg A N₁ j (mem_unitCube_iff.mp hx_c).2 i
  have hz_c : xj ⊔ (π ⊓ xStar) ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨(mem_unitCube_iff.mp hx_c).1.trans le_sup_left,
      sup_le (mem_unitCube_iff.mp hx_c).2 (inf_le_of_left_le hπ'.2)⟩
  have htan := drSubmodular_sub_le_dotProduct_gradVec_of_le (hf.mono (by rw [unitCube_def]))
    (hcont.mono (by rw [unitCube_def])) (mem_unitCube_iff.mp hx_c) hz_c le_sup_left hdiff
  have hoptw := hopt w (hP.isDownClosed.mem_of_le (fun _ ↦ sub_nonneg.mpr le_sup_left)
    (hw_le_xStar.trans inf_le_right) hxStar) hw_le
  have hraw : (1 - θA) * F xStar - (1 - piA (alg2Grid N₁ N₂ j)) * (1 - θA) *
      F (xStar ⊓ charVec A) - (θAc - θA) * F (xStar ⊔ charVec A) ≤
      F xj + dotProduct (gradVec F xj) vj := by
    dsimp only [π, θA, θAc] at hlow htan hoptw ⊢; linarith
  by_cases hj1 : j < N₁
  · have hθA_eq : θA = 0 := table3_thetaA_of_le (alg2Grid_le_theta hj1.le)
    simp only [piA, hj1, ↓reduceIte, p_j, cInf_j, cSup_j, θAc] at hraw ⊢
    rw [hθA_eq, sub_zero, one_mul, mul_one, sub_zero] at hraw; linarith
  · have htj_ge : θ ≤ alg2Grid N₁ N₂ j :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hj1)) (Nat.cast_nonneg _)
    have h1θA : 1 - θA = Real.exp (-(alg2Grid N₁ N₂ j - θ)) := by
      rcases eq_or_lt_of_le htj_ge with heq | hgt
      · dsimp only [θA]; rw [heq, table3_thetaA_of_le le_rfl]; simp
      · dsimp only [θA]; rw [table3_thetaA_of_gt hgt]; ring
    have hθAc_sub : θAc - θA = Real.exp (-(alg2Grid N₁ N₂ j - θ)) * (1 - Real.exp (-θ)) := by
      have hexp : Real.exp (-alg2Grid N₁ N₂ j) =
          Real.exp (-(alg2Grid N₁ N₂ j - θ)) * Real.exp (-θ) := by rw [← Real.exp_add]; ring_nf
      rw [show θAc = 1 - Real.exp (-alg2Grid N₁ N₂ j) from table3_thetaAc_apply _,
        show θA = 1 - (1 - θA) by ring, h1θA, hexp]; ring
    simp only [piA, hj1, ↓reduceIte, sub_self, zero_mul, sub_zero] at hraw
    rw [h1θA, hθAc_sub] at hraw
    have hmul := mul_le_mul_of_nonneg_left hraw (Real.exp_pos (alg2Grid N₁ N₂ j - θ)).le
    have hex : Real.exp (alg2Grid N₁ N₂ j - θ) * Real.exp (-(alg2Grid N₁ N₂ j - θ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [hj1, ↓reduceIte, p_j, cInf_j, cSup_j]
    rw [mul_sub, mul_add] at hmul; simp only [← mul_assoc, hex, one_mul] at hmul; linarith

private lemma alg2_traj_potential_bound {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L : ℝ} {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ P) {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    {A : Finset (Fin n)} {v : ℕ → (Fin n → ℝ)} (hv_mem : ∀ j < N₁ + N₂, v j ∈ P)
    (hv_le : ∀ j < N₁ + N₂, v j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ v j))
    (hv_opt : ∀ j < N₁ + N₂, ∀ w ∈ P, w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ v j) →
      dotProduct (gradVec F (alg2Iterate N₁ N₂ v j)) w ≤
        dotProduct (gradVec F (alg2Iterate N₁ N₂ v j)) (v j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let x := alg2Iterate N₁ N₂ v
    ((2 - θ) * Real.exp θ - 1) * F xStar - ∑ j ∈ Finset.range (N₁ + N₂),
        table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 * euclidNormSq (x (j + 1) - x j) ≤
      Real.exp 1 * F (x (N₁ + N₂)) + ((2 - θ) * Real.exp θ - 2) * F (xStar ⊔ charVec A) +
        (Real.exp θ - 1) * F (xStar ⊓ charVec A) := by
  intro θ x; have hN_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg N₁) hN_pos.le,
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right N₁ N₂))⟩
  let t := alg2Grid N₁ N₂; let a : ℕ → ℝ := fun j ↦ table3_a (t j)
  let d : ℕ → ℝ := fun j ↦ table3_d θ (t j)
  let cInf : ℕ → ℝ := fun j ↦ if j < N₁ then d (j + 1) - d j else 0
  let cSup : ℕ → ℝ := fun j ↦
    (d (j + 1) - d j) * (if j < N₁ then table3_thetaAc (t j) else 1 - Real.exp (-θ))
  let err3 : ℕ → ℝ := fun j ↦ a (j + 1) * L / 2 * euclidNormSq (x (j + 1) - x j)
  have hd_mono : ∀ j, d j ≤ d (j + 1) := fun j ↦ by
    have ht_le : t j ≤ t (j + 1) := by simp only [t, alg2Grid_apply]; gcongr; exact Nat.le_succ j
    dsimp only [d]; by_cases hj : j < N₁
    · rw [table3_d_of_le (alg2Grid_le_theta hj.le), table3_d_of_le (alg2Grid_le_theta hj)]
      exact Real.exp_le_exp.mpr ht_le
    · rw [table3_d_of_gt (theta_lt_alg2Grid_succ hN (not_lt.mp hj)),
        table3_d_alg2Grid_of_ge hN (not_lt.mp hj)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos θ).le
  have hstep : ∀ j ∈ Finset.range (N₁ + N₂), (d (j + 1) - d j) * F xStar - err3 j ≤
      (a (j + 1) * F (x (j + 1)) - a j * F (x j)) + cInf j * F (xStar ⊓ charVec A) +
        cSup j * F (xStar ⊔ charVec A) := fun j hj ↦ by
    have hjN := Finset.mem_range.mp hj
    have hxj_mem := alg2Iterate_mem_of_mem hP hN hv_mem hjN.le
    have hxj_c := hP.isDownClosed.subset_unitCube hxj_mem
    have hsmooth := mul_le_mul_of_nonneg_left (hL.quad_lower_bound hxj_c
      (hP.isDownClosed.subset_unitCube (alg2Iterate_mem_of_mem hP hN hv_mem hjN)))
      (Real.exp_pos (t (j + 1))).le
    have hgrad := alg2_step_grad_bound hP hf hL.continuousOn hnonneg
      hxStar hN hjN hxj_mem (hL.differentiableAt hxj_c) (alg2Iterate_coord_le hN hv_le hjN.le)
      (hv_opt j hjN)
    have hvel : a (j + 1) * dotProduct (gradVec F (x j)) (x (j + 1) - x j) =
        (d (j + 1) - d j) * (if j < N₁ then 1 else Real.exp (t j - θ)) *
          dotProduct (gradVec F (x j)) (v j) := by
      rw [show x (j + 1) - x j = alg2StepSize N₁ N₂ j • v j by
          dsimp only [x]; rw [alg2Iterate_succ, add_sub_cancel_left],
        dotProduct_smul, smul_eq_mul, ← mul_assoc, table3_discrete_vel_coeff hN j]
    have herr1_le : (d (j + 1) - d j) * (if j < N₁ then 1 else Real.exp (t j - θ)) * F (x j) ≤
        (a (j + 1) - a j) * F (x j) := mul_le_mul_of_nonneg_right
      (by linarith [table3_a_discrete_err1 hN j, alg2Err1_nonpos N₁ N₂ j]) (hnonneg _ hxj_c)
    have hd_grad := mul_le_mul_of_nonneg_left hgrad (sub_nonneg.mpr (hd_mono j))
    dsimp only [err3, cInf, cSup, a, t] at hd_grad hsmooth hvel herr1_le ⊢
    by_cases hj1 : j < N₁ <;>
      · simp only [hj1, ↓reduceIte, mul_add, mul_sub, ← mul_assoc, mul_one, zero_mul,
          add_zero, table3_a_apply] at hd_grad hsmooth hvel herr1_le ⊢; linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hsum_d : ∑ j ∈ Finset.range (N₁ + N₂), d (j + 1) - ∑ j ∈ Finset.range (N₁ + N₂), d j =
      (2 - θ) * Real.exp θ - 1 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub d (N₁ + N₂)]
    dsimp only [d, t]; rw [alg2Grid_zero, alg2Grid_total hN, table3_d_zero hθ.1, table3_d_one hθ.2]
    ring
  have hsum_a : ∑ j ∈ Finset.range (N₁ + N₂), a (j + 1) * F (x (j + 1)) -
      ∑ j ∈ Finset.range (N₁ + N₂), a j * F (x j) ≤ Real.exp 1 * F (x (N₁ + N₂)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ a j * F (x j)) (N₁ + N₂)]
    have hF0 := hnonneg _ (hP.isDownClosed.subset_unitCube (alg2Iterate_mem_of_mem hP hN hv_mem
      (Nat.zero_le _)))
    simp only [a, t, alg2Grid_zero, table3_a_zero, one_mul, alg2Grid_total hN, table3_a_one]
    linarith
  have hsum_inf : ∑ j ∈ Finset.range (N₁ + N₂), cInf j = Real.exp θ - 1 := by
    have hs2 : ∑ j ∈ Finset.range N₂, cInf (N₁ + j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [cInf]
    rw [Finset.sum_range_add, hs2, add_zero]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      ((Finset.sum_range_sub (fun j ↦ Real.exp (t j)) N₁).trans (by simp [t, θ]))
    have hj1 := Finset.mem_range.mp hj; simp only [cInf, d, hj1, ↓reduceIte]
    rw [table3_d_of_le (alg2Grid_le_theta hj1.le), table3_d_of_le (alg2Grid_le_theta hj1)]
  have hsum_sup : ∑ j ∈ Finset.range (N₁ + N₂), cSup j ≤ (2 - θ) * Real.exp θ - 2 := by
    rw [Finset.sum_range_add]
    have hs1 : ∑ j ∈ Finset.range N₁, cSup j ≤ Real.exp θ - 1 - θ := by
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
        ((Finset.sum_range_sub (fun j ↦ Real.exp (t j) - t j) N₁).trans (by simp [t, θ]; ring))
      have hj1 := Finset.mem_range.mp hj; simp only [cSup, d, hj1, ↓reduceIte, table3_thetaAc_apply]
      rw [table3_d_of_le (alg2Grid_le_theta hj1.le), table3_d_of_le (alg2Grid_le_theta hj1),
        mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ← sub_eq_add_neg]; linarith [Real.add_one_le_exp (t (j + 1) - t j)]
    have hs2 : ∑ j ∈ Finset.range N₂, cSup (N₁ + j) = (1 - θ) * (Real.exp θ - 1) := by
      have hcongr : ∑ j ∈ Finset.range N₂, cSup (N₁ + j) =
          ∑ _ ∈ Finset.range N₂, (Real.exp θ - 1) / ((N₁ + N₂ : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_not : ¬ (N₁ + j < N₁) := Nat.not_lt.mpr (Nat.le_add_right N₁ j)
        simp only [cSup, hj_not, ↓reduceIte, d]
        rw [table3_d_of_gt (theta_lt_alg2Grid_succ hN (Nat.le_add_right N₁ j)),
          table3_d_alg2Grid_of_ge hN (Nat.le_add_right N₁ j)]
        have hsub := alg2Grid_succ_sub N₁ N₂ (N₁ + j)
        have hexp : Real.exp θ * Real.exp (-θ) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (Real.exp θ * (1 - Real.exp (-θ))) * hsub -
          (1 / ((N₁ + N₂ : ℕ) : ℝ)) * hexp
      have h1θ : (N₂ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = 1 - θ := by
        dsimp only [θ]; field_simp [hN_pos.ne']; push_cast; ring
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination (Real.exp θ - 1) * h1θ
    nlinarith
  have hFsup0 : 0 ≤ F (xStar ⊔ charVec A) :=
    hnonneg _ (mem_unitCube_iff.mpr ⟨(hP.isDownClosed.nonneg_of_mem hxStar).trans le_sup_left,
      sup_le (hP.isDownClosed.le_one_of_mem hxStar)
        (mem_unitCube_iff.mp (charVec_mem_unitCube A)).2⟩)
  rw [hsum_d, hsum_inf] at hsum; nlinarith [mul_le_mul_of_nonneg_right hsum_sup hFsup0]

private lemma table3_sup_inf_coeff_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (2 - θ) * Real.exp θ - 2 ∧ 0 ≤ (Real.exp θ - 1) - ((2 - θ) * Real.exp θ - 2) := by
  have h1 : 0 ≤ (2 - θ) * Real.exp θ - 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp θ] :
      1 + θ ≤ Real.exp θ) (by linarith [hθ.2] : 0 ≤ 2 - θ), hθ.1, hθ.2]
  have h2 : 0 ≤ (Real.exp θ - 1) - ((2 - θ) * Real.exp θ - 2) := by
    have hex := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-θ)] : 1 - θ ≤ Real.exp (-θ)) (Real.exp_pos θ).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos θ).ne'] at hex; linarith
  exact ⟨h1, h2⟩

private lemma bernoulli_weighted_traj_sum {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L : ℝ} {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_c : y ∈ unitCube n) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) {v : Finset (Fin n) → ℕ → (Fin n → ℝ)}
    (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let err3Exp := ∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
      ∑ j ∈ Finset.range (N₁ + N₂),
        table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 *
          euclidNormSq (alg2Iterate N₁ N₂ (v A) (j + 1) - alg2Iterate N₁ N₂ (v A) j)
    ((2 - θ) * Real.exp θ - 1) * F xStar - err3Exp ≤
      Real.exp 1 * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        ((2 - θ) * Real.exp θ - 2) * F (xStar + y * (1 - xStar)) +
        (Real.exp θ - 1) * F (y * xStar) := by
  intro θ err3Exp; have hN_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg N₁) hN_pos.le,
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right N₁ N₂))⟩
  have hxStar_c := hP.isDownClosed.subset_unitCube hxStar
  have hsum_A := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (alg2_traj_potential_bound hP hL hf hnonneg hxStar hN
      (hv_mem A) (hv_le A) (hv_opt A))
      (Optimization.bernoulliSetDist_nonneg (mem_unitCube_iff.mp hy_c) A)
  have hs : ∀ c : ℝ, ∀ f : Finset (Fin n) → ℝ, ∑ A, Optimization.bernoulliSetDist y A *
      (c * f A) = c * ∑ A, Optimization.bernoulliSetDist y A * f A :=
    fun c f ↦ by simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul, hs] at hsum_A
  have hb_eq : ∀ g : Finset (Fin n) → ℝ, (∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
      g A) = ∑ A : Finset (Fin n), (g A * ∏ i ∈ A, y i) * ∏ j ∈ Aᶜ, (1 - y j) := fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [Optimization.bernoulliSetDist_apply]; ring
  have hinf := (hb_eq _).trans_le
    (drSubmodular_sum_bernoulli_inf_charVec_le hf hL.continuousOn hy_c hxStar_c)
  have hsup := (hb_eq _).trans_le
    (drSubmodular_sum_bernoulli_sup_charVec_le hf hL.continuousOn hy_c hxStar_c)
  have h1 := mul_le_mul_of_nonneg_left hsup (table3_sup_inf_coeff_nonneg hθ).1
  have h2 := mul_le_mul_of_nonneg_left hinf (sub_nonneg.mpr (Real.one_le_exp hθ.1))
  dsimp only [θ, err3Exp] at hsum_A h1 h2 ⊢; linarith

/-- Eq. (41) expected potential approximation ratio bound for Algorithm 2 before bounding the
quadratic smoothness penalty `Err₃`. -/
theorem alg2_expected_potential_approx {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L : ℝ} {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) {v : Finset (Fin n) → ℕ → (Fin n → ℝ)}
    (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
    let err3Exp := ∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
      ∑ j ∈ Finset.range (N₁ + N₂),
        table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 *
          euclidNormSq (alg2Iterate N₁ N₂ (v A) (j + 1) - alg2Iterate N₁ N₂ (v A) j)
    aidedApproxRatio θ * F xStar - err3Exp / denom ≤
      (Real.exp 1 / denom) * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        (((3 - θ) * Real.exp θ - 3) / denom) * F y := by
  intro θ denom err3Exp; have hN_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg N₁) hN_pos.le,
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right N₁ N₂))⟩
  have hy_c := hP.isDownClosed.subset_unitCube hy_stat.mem
  have hbase := bernoulli_weighted_traj_sum hP hL hf hnonneg hy_c hxStar hN hv_mem hv_le hv_opt
  have hstat_had := stationary_two_mul_ge_hadamard hP.isDownClosed.subset_unitCube hf
    hL.continuousOn hy_stat (hL.differentiableAt hy_c) hxStar
  have hhad_inf := stationary_hadamard_mul_le hP.isDownClosed hf hL.continuousOn hy_stat
    (hL.differentiableAt hy_c) (hP.isDownClosed.subset_unitCube hxStar)
  have hnum : ((2 - θ) * Real.exp θ - 1) * F xStar - err3Exp ≤
      Real.exp 1 * (∑ A : Finset (Fin n),
        Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        ((3 - θ) * Real.exp θ - 3) * F y := by
    have h1 := mul_le_mul_of_nonneg_left hstat_had (table3_sup_inf_coeff_nonneg hθ).1
    have h2 := mul_le_mul_of_nonneg_left hhad_inf (table3_sup_inf_coeff_nonneg hθ).2
    dsimp only [θ, err3Exp] at hbase ⊢; linarith
  rw [aidedApproxRatio_def]
  have hdiv := div_le_div_of_nonneg_right hnum (aidedApproxRatio_denom_pos hθ).le
  simpa only [sub_div, add_div, mul_div_right_comm] using hdiv

/-! ### Quadratic smoothness error bound, `O(DL / ε)` complexity, and `0.385 - ε` guarantees -/

/-- Scaling of squared Euclidean norm: `euclidNormSq (c • v) = c ^ 2 * euclidNormSq v`. -/
theorem euclidNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
  simp only [euclidNormSq_eq_sum_sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Exact Eq. (42) evaluation of the weighted step-size-squared sum across Phases 1 and 2. -/
theorem alg2_step_sq_sum_eq {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) :
    let N : ℝ := ((N₁ + N₂ : ℕ) : ℝ); let θ : ℝ := (N₁ : ℝ) / N
    ∑ j ∈ Finset.range (N₁ + N₂),
        table3_a (alg2Grid N₁ N₂ (j + 1)) * (alg2StepSize N₁ N₂ j) ^ 2 =
      (1 - Real.exp (-(1 / N))) * (Real.exp θ - 1) +
        (Real.exp 1 - Real.exp θ) / (N ^ 2 * Real.exp (1 / N) * (Real.exp (1 / N) - 1)) := by
  intro N θ; have hN_pos : 0 < N := Nat.cast_pos.mpr hN; rw [Finset.sum_range_add]
  have hs1 : ∑ j ∈ Finset.range N₁,
      table3_a (alg2Grid N₁ N₂ (j + 1)) * (alg2StepSize N₁ N₂ j) ^ 2 =
      (1 - Real.exp (-(1 / N))) * (Real.exp θ - 1) := by
    have hcongr : ∑ j ∈ Finset.range N₁,
        table3_a (alg2Grid N₁ N₂ (j + 1)) * (alg2StepSize N₁ N₂ j) ^ 2 =
        (1 - Real.exp (-(1 / N))) * ∑ j ∈ Finset.range N₁,
          (Real.exp (alg2Grid N₁ N₂ (j + 1)) - Real.exp (alg2Grid N₁ N₂ j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [table3_a_apply, alg2StepSize_of_lt (Finset.mem_range.mp hj), sq, mul_left_comm]
      congr 1; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; linarith [alg2Grid_succ_sub N₁ N₂ j]
    rw [hcongr, Finset.sum_range_sub (fun j ↦ Real.exp (alg2Grid N₁ N₂ j)) N₁]; simp [θ, N]
  have hs2 : ∑ j ∈ Finset.range N₂,
      table3_a (alg2Grid N₁ N₂ (N₁ + j + 1)) * (alg2StepSize N₁ N₂ (N₁ + j)) ^ 2 =
      (Real.exp 1 - Real.exp θ) / (N ^ 2 * Real.exp (1 / N) * (Real.exp (1 / N) - 1)) := by
    have hcongr : ∑ j ∈ Finset.range N₂,
        table3_a (alg2Grid N₁ N₂ (N₁ + j + 1)) * (alg2StepSize N₁ N₂ (N₁ + j)) ^ 2 =
        (∑ j ∈ Finset.range N₂, Real.exp (alg2Grid N₁ N₂ (N₁ + j))) /
          (N ^ 2 * Real.exp (1 / N)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [table3_a_apply, alg2StepSize_of_ge (Nat.le_add_right N₁ j)]
      have hexp : Real.exp (alg2Grid N₁ N₂ (N₁ + j + 1)) =
          Real.exp (alg2Grid N₁ N₂ (N₁ + j)) * Real.exp (1 / N) := by
        rw [← Real.exp_add]; congr 1; dsimp only [N]; linarith [alg2Grid_succ_sub N₁ N₂ (N₁ + j)]
      rw [hexp]; dsimp only [N]; field_simp [hN_pos.ne', (Real.exp_pos (1 / N)).ne']
    have hgeom : (Real.exp (1 / N) - 1) *
        ∑ j ∈ Finset.range N₂, Real.exp (alg2Grid N₁ N₂ (N₁ + j)) = Real.exp 1 - Real.exp θ := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        ((Finset.sum_range_sub (fun j ↦ Real.exp (alg2Grid N₁ N₂ (N₁ + j))) N₂).trans ?_)
      · rw [sub_mul, one_mul, ← Real.exp_add]; congr 2
        have h := alg2Grid_succ_sub N₁ N₂ (N₁ + j); rw [Nat.add_assoc] at h; dsimp only [N]
        linarith
      · rw [alg2Grid_total hN]; rfl
    have hden_pos : 0 < Real.exp (1 / N) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hgeom_div : ∑ j ∈ Finset.range N₂, Real.exp (alg2Grid N₁ N₂ (N₁ + j)) =
        (Real.exp 1 - Real.exp θ) / (Real.exp (1 / N) - 1) :=
      (eq_div_iff hden_pos.ne').mpr (by rw [mul_comm]; exact hgeom)
    rw [hcongr, hgeom_div, div_div, mul_comm (Real.exp (1 / N) - 1), mul_assoc]
  rw [hs1, hs2]

/-- Eq. (42) upper bound: `∑ j < N₁ + N₂, a_{j+1} * (alg2StepSize N₁ N₂ j)^2 ≤ (e - 1) / (N₁ + N₂)`.
-/
theorem alg2_step_sq_sum_le {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) :
    ∑ j ∈ Finset.range (N₁ + N₂),
        table3_a (alg2Grid N₁ N₂ (j + 1)) * (alg2StepSize N₁ N₂ j) ^ 2 ≤
      (Real.exp 1 - 1) / ((N₁ + N₂ : ℕ) : ℝ) := by
  let N : ℝ := ((N₁ + N₂ : ℕ) : ℝ); let θ : ℝ := (N₁ : ℝ) / N
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN; rw [alg2_step_sq_sum_eq hN]
  have hterm1 : (1 - Real.exp (-(1 / N))) * (Real.exp θ - 1) ≤ (Real.exp θ - 1) / N :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(1 / N))])
      (sub_nonneg.mpr (Real.one_le_exp (div_nonneg (Nat.cast_nonneg N₁) hN_pos.le)))).trans_eq
      (one_div_mul_eq_div _ _)
  have hden_ge : N ≤ N ^ 2 * Real.exp (1 / N) * (Real.exp (1 / N) - 1) := by
    have hmul : (1 + 1 / N) * (1 / N) ≤ Real.exp (1 / N) * (Real.exp (1 / N) - 1) :=
      mul_le_mul (by linarith [Real.add_one_le_exp (1 / N)])
        (by linarith [Real.add_one_le_exp (1 / N)]) (by positivity) (Real.exp_pos _).le
    have hid : 1 + N = N ^ 2 * ((1 + 1 / N) * (1 / N)) := by field_simp [hN_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hmul (sq_nonneg N)]
  have hterm2 : (Real.exp 1 - Real.exp θ) /
      (N ^ 2 * Real.exp (1 / N) * (Real.exp (1 / N) - 1)) ≤ (Real.exp 1 - Real.exp θ) / N :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.exp_le_exp.mpr
      ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right N₁ N₂))))) hN_pos hden_ge
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

private lemma alg2_err3_exp_le {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L : ℝ} (hL : 0 ≤ L) {y : Fin n → ℝ}
    (hy_c : y ∈ unitCube n) {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    {v : Finset (Fin n) → ℕ → (Fin n → ℝ)} (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P) :
    ∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
        ∑ j ∈ Finset.range (N₁ + N₂), table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 *
          euclidNormSq (alg2Iterate N₁ N₂ (v A) (j + 1) - alg2Iterate N₁ N₂ (v A) j) ≤
      (Real.exp 1 - 1) * domainDiamSq P * L / (2 * ((N₁ + N₂ : ℕ) : ℝ)) := by
  have herr_traj : ∀ A : Finset (Fin n), ∑ j ∈ Finset.range (N₁ + N₂),
      table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 *
        euclidNormSq (alg2Iterate N₁ N₂ (v A) (j + 1) - alg2Iterate N₁ N₂ (v A) j) ≤
      (Real.exp 1 - 1) * domainDiamSq P * L / (2 * ((N₁ + N₂ : ℕ) : ℝ)) := fun A ↦ by
    have hsum : ∑ j ∈ Finset.range (N₁ + N₂), table3_a (alg2Grid N₁ N₂ (j + 1)) * L / 2 *
          euclidNormSq (alg2Iterate N₁ N₂ (v A) (j + 1) - alg2Iterate N₁ N₂ (v A) j) ≤
        (domainDiamSq P * L / 2) * ∑ j ∈ Finset.range (N₁ + N₂),
          table3_a (alg2Grid N₁ N₂ (j + 1)) * (alg2StepSize N₁ N₂ j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [alg2Iterate_succ, add_sub_cancel_left, euclidNormSq_smul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (euclidNormSq_le_domainDiamSq hP (hv_mem A j (Finset.mem_range.mp hj))) (sq_nonneg _))
        (div_nonneg (mul_nonneg (by rw [table3_a_apply]; exact (Real.exp_pos _).le) hL)
          two_pos.le)).trans_eq (by ring)
    exact hsum.trans ((mul_le_mul_of_nonneg_left (alg2_step_sq_sum_le hN)
      (div_nonneg (mul_nonneg (domainDiamSq_nonneg hP.nonempty) hL) two_pos.le)).trans_eq
      (by ring))
  refine (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (herr_traj A)
    (Optimization.bernoulliSetDist_nonneg (mem_unitCube_iff.mp hy_c) A)).trans_eq ?_
  rw [← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul]

private lemma alg2_err3_div_lt {D L ε denom N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hden : Real.exp 1 ≤ denom) (hbd : D * L / ε ≤ N) :
    (Real.exp 1 - 1) * D * L / (2 * denom * N) < ε := by
  have hden_pos : 0 < denom := (Real.exp_pos 1).trans_le hden
  have hdiv_le : (Real.exp 1 - 1) * D * L / (2 * denom * N) ≤
      (Real.exp 1 - 1) / (2 * denom) * ε := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos hden_pos) hN)]
    exact ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hbd)
      (sub_nonneg.mpr (Real.one_le_exp zero_le_one))).trans_eq'
      (by ring)).trans_eq (by field_simp [hden_pos.ne'])
  have hfac_lt : (Real.exp 1 - 1) / (2 * denom) < 1 :=
    (div_lt_one (mul_pos two_pos hden_pos)).mpr (by linarith [Real.exp_pos 1])
  exact hdiv_le.trans_lt (by nlinarith)

/-- Explicit step-count expected approximation bound for Algorithm 2 at arbitrary `0 < N₁ + N₂`:
the penalty from discretization is at most
`(e - 1) * domainDiamSq P * L / (2 * (e + (3 - θ) * exp θ - 3) * (N₁ + N₂))`. -/
theorem alg2_expected_approx_of_steps {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L : ℝ} {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) {v : Finset (Fin n) → ℕ → (Fin n → ℝ)}
    (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
    let errBd := (Real.exp 1 - 1) * domainDiamSq P * L / (2 * denom * ((N₁ + N₂ : ℕ) : ℝ))
    aidedApproxRatio θ * F xStar - errBd ≤
      (Real.exp 1 / denom) * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        (((3 - θ) * Real.exp θ - 3) / denom) * F y := by
  intro θ denom errBd; have hN_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg N₁) hN_pos.le,
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right N₁ N₂))⟩
  have hbase := alg2_expected_potential_approx hP hL hf hnonneg hy_stat hxStar hN
    hv_mem hv_le hv_opt
  have herr := (div_le_div_of_nonneg_right (alg2_err3_exp_le hP hL.nonneg
    (hP.isDownClosed.subset_unitCube hy_stat.mem) hN hv_mem)
    (aidedApproxRatio_denom_pos hθ).le).trans_eq
    (show (Real.exp 1 - 1) * domainDiamSq P * L / (2 * ((N₁ + N₂ : ℕ) : ℝ)) / denom = errBd by
      dsimp only [errBd]; rw [div_div]; ring)
  linarith

/-- Whenever `θ = N₁ / (N₁ + N₂) ∈ [0.35, 0.40]` and `domainDiamSq P * L / ε ≤ N₁ + N₂`,
Algorithm 2 attains strictly better than `(0.385 : ℝ) * F xStar - ε` (`0 < ε`, `0 ≤ F xStar`).
-/
theorem alg2_expected_approx_0385_of_gap {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    (hθ_mem : (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) ∈ Set.Icc (35 / 100 : ℝ) (40 / 100))
    (hN_bd : domainDiamSq P * L / ε ≤ ((N₁ + N₂ : ℕ) : ℝ))
    {v : Finset (Fin n) → ℕ → (Fin n → ℝ)} (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
    (385 / 1000 : ℝ) * F xStar - ε <
      (Real.exp 1 / denom) * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        (((3 - θ) * Real.exp θ - 3) / denom) * F y := by
  intro θ denom
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have hbase := alg2_expected_approx_of_steps hP hL hf hnonneg hy_stat hxStar hN
    hv_mem hv_le hv_opt
  have hden_ge : Real.exp 1 ≤ denom := by
    dsimp only [denom]; linarith [three_sub_mul_exp_sub_three_nonneg hθ01]
  have herr_lt := alg2_err3_div_lt hε (Nat.cast_pos.mpr hN) hden_ge hN_bd
  nlinarith [mul_le_mul_of_nonneg_right (aidedApproxRatio_gt_0385_on_Icc hθ_mem).le
    (hnonneg xStar (hP.isDownClosed.subset_unitCube hxStar))]

private lemma alg2_rational_counts {D L ε : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hε : 0 < ε)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let k : ℕ := max 1 (Nat.ceil (D * L / (((a + b : ℕ) : ℝ) * ε)))
    let N₁ : ℕ := a * k; let N₂ : ℕ := b * k
    0 < N₁ ∧ 0 < N₂ ∧ (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = (a : ℝ) / ((a + b : ℕ) : ℝ) ∧
      (N₁ : ℝ) ≤ ((a : ℝ) / ((a + b : ℕ) : ℝ)) * (D * L / ε) + (a : ℝ) ∧
      (N₂ : ℝ) ≤ ((b : ℝ) / ((a + b : ℕ) : ℝ)) * (D * L / ε) + (b : ℝ) ∧
      ((N₁ + N₂ : ℕ) : ℝ) ≤ D * L / ε + ((a + b : ℕ) : ℝ) ∧
      D * L / ε ≤ ((N₁ + N₂ : ℕ) : ℝ) := by
  intro k N₁ N₂; have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ D * L / (((a + b : ℕ) : ℝ) * ε) + 1 := by
    rcases le_total 1 (Nat.ceil (D * L / (((a + b : ℕ) : ℝ) * ε))) with h | h
    · simp only [k, max_eq_right h]; exact (Nat.ceil_lt_add_one (by positivity)).le
    · simp only [k, max_eq_left h, Nat.cast_one]
      linarith [show 0 ≤ D * L / (((a + b : ℕ) : ℝ) * ε) by positivity]
  have hceil : D * L / (((a + b : ℕ) : ℝ) * ε) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk_mul : ∀ c : ℕ, ((c * k : ℕ) : ℝ) ≤
      ((c : ℝ) / ((a + b : ℕ) : ℝ)) * (D * L / ε) + (c : ℝ) := fun c ↦ by
    rw [Nat.cast_mul]; refine (mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg c)).trans_eq ?_
    field_simp [hab_pos.ne', hε.ne']
  have hN_eq : ((N₁ + N₂ : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) * (k : ℝ) := by simp [N₁, N₂]; ring
  refine ⟨Nat.mul_pos ha hk_pos, Nat.mul_pos hb hk_pos, ?_, hk_mul a, hk_mul b, ?_, ?_⟩
  · dsimp only [N₁, N₂]; push_cast; field_simp [(Nat.cast_pos.mpr hk_pos).ne']
  · rw [hN_eq]; refine (mul_le_mul_of_nonneg_left hk_le hab_pos.le).trans_eq ?_
    field_simp [hab_pos.ne', hε.ne']
  · rw [hN_eq]; refine (mul_le_mul_of_nonneg_left hceil hab_pos.le).trans_eq' ?_
    field_simp [hab_pos.ne', hε.ne']

private lemma discretized_alg2_rational_core {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hθ_Icc : (a : ℝ) / ((a + b : ℕ) : ℝ) ∈ Set.Icc (35 / 100 : ℝ) (40 / 100)) :
    ∃ (N₁ N₂ : ℕ) (v : Finset (Fin n) → ℕ → (Fin n → ℝ)),
      0 < N₁ ∧ 0 < N₂ ∧ (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = (a : ℝ) / ((a + b : ℕ) : ℝ) ∧
      (N₁ : ℝ) ≤ ((a : ℝ) / ((a + b : ℕ) : ℝ)) * (domainDiamSq P * L / ε) + (a : ℝ) ∧
      (N₂ : ℝ) ≤ ((b : ℝ) / ((a + b : ℕ) : ℝ)) * (domainDiamSq P * L / ε) + (b : ℝ) ∧
      ((N₁ + N₂ : ℕ) : ℝ) ≤ domainDiamSq P * L / ε + ((a + b : ℕ) : ℝ) ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ∈ P) ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j)) ∧
      (∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
        w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
            dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) ∧
      (∀ A, ∀ j ≤ N₁ + N₂, alg2Iterate N₁ N₂ (v A) j ∈ P) ∧
      let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
      let p := Real.exp 1 / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)
      p ∈ Set.Icc (0 : ℝ) 1 ∧ (385 / 1000 : ℝ) * F xStar - ε <
        p * (∑ A : Finset (Fin n),
              Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
          (1 - p) * F y := by
  let k : ℕ := max 1 (Nat.ceil (domainDiamSq P * L / (((a + b : ℕ) : ℝ) * ε)))
  let N₁ : ℕ := a * k; let N₂ : ℕ := b * k
  obtain ⟨hN₁, hN₂, hθ_eq, hN₁_le, hN₂_le, hN_le, hN_bd⟩ :=
    alg2_rational_counts (domainDiamSq_nonneg hP.nonempty) hL.nonneg hε ha hb
  have hN : 0 < N₁ + N₂ := Nat.add_pos_left hN₁ _
  choose v hv_mem hv_le hv_opt using fun A : Finset (Fin n) ↦ exists_alg2_trajectory hP F A hN
  have hθ_mem : (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) ∈ Set.Icc (35 / 100 : ℝ) (40 / 100) := by rwa [hθ_eq]
  have happrox := alg2_expected_approx_0385_of_gap hP hε hL hf hnonneg hy_stat hxStar
    hN hθ_mem hN_bd hv_mem hv_le hv_opt
  let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ); let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have hden_pos : 0 < denom := aidedApproxRatio_denom_pos hθ01
  refine ⟨N₁, N₂, v, hN₁, hN₂, hθ_eq, hN₁_le, hN₂_le, hN_le, hv_mem, hv_le, hv_opt,
    fun A j hj ↦ alg2Iterate_mem_of_mem hP hN (hv_mem A) hj,
    ⟨div_nonneg (Real.exp_pos 1).le hden_pos.le, (div_le_one hden_pos).mpr
      (by dsimp only [denom]; linarith [three_sub_mul_exp_sub_three_nonneg hθ01])⟩, ?_⟩
  rwa [show 1 - Real.exp 1 / denom = ((3 - θ) * Real.exp θ - 3) / denom by
    rw [one_sub_div hden_pos.ne']; dsimp only [denom]; ring]

/-- Discretized Aided Frank-Wolfe Variant main theorem with explicit `O(DL / ε)` iteration counts
(`N₁ = 3 * k`, `N₂ = 5 * k`, `θ = 3 / 8`): for every `ε > 0`, there exist `N₁, N₂` with
`N₁ ≤ (3 / 8) * (D * L / ε) + 3`, `N₂ ≤ (5 / 8) * (D * L / ε) + 5`, and
`N₁ + N₂ ≤ D * L / ε + 8` and feasible Algorithm 2 trajectories achieving expected value
strictly exceeding `(0.385 : ℝ) * F xStar - ε`. -/
theorem discretized_alg2_theorem18 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P) :
    ∃ (N₁ N₂ : ℕ) (v : Finset (Fin n) → ℕ → (Fin n → ℝ)),
      0 < N₁ ∧ 0 < N₂ ∧
      (N₁ : ℝ) ≤ (3 / 8 : ℝ) * (domainDiamSq P * L / ε) + 3 ∧
      (N₂ : ℝ) ≤ (5 / 8 : ℝ) * (domainDiamSq P * L / ε) + 5 ∧
      ((N₁ + N₂ : ℕ) : ℝ) ≤ domainDiamSq P * L / ε + 8 ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ∈ P) ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j)) ∧
      (∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
        w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
            dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) ∧
      (∀ A, ∀ j ≤ N₁ + N₂, alg2Iterate N₁ N₂ (v A) j ∈ P) ∧
      let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
      let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
      let p := Real.exp 1 / denom
      p ∈ Set.Icc (0 : ℝ) 1 ∧ (385 / 1000 : ℝ) * F xStar - ε <
        p * (∑ A : Finset (Fin n),
              Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
          (1 - p) * F y := by
  obtain ⟨N₁, N₂, v, h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    discretized_alg2_rational_core hP hε hL hf hnonneg hy_stat hxStar
      (by decide : 0 < 3) (by decide : 0 < 5) ⟨by norm_num, by norm_num⟩
  norm_num at h4 h5; rw [show ((3 + 5 : ℕ) : ℝ) = 8 by norm_num] at h6
  exact ⟨N₁, N₂, v, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Exact `θ = 0.372 = 93 / 250` instantiation of Algorithm 2 (`N₁ = 93 * k`, `N₂ = 157 * k`,
`N₁ + N₂ = 250 * k ≤ D * L / ε + 250`), matching the optimal parameter choice. -/
theorem discretized_alg2_theorem18_0372 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P) :
    ∃ (N₁ N₂ : ℕ) (v : Finset (Fin n) → ℕ → (Fin n → ℝ)),
      0 < N₁ ∧ 0 < N₂ ∧ (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = 372 / 1000 ∧
      (N₁ : ℝ) ≤ (372 / 1000 : ℝ) * (domainDiamSq P * L / ε) + 93 ∧
      (N₂ : ℝ) ≤ (628 / 1000 : ℝ) * (domainDiamSq P * L / ε) + 157 ∧
      ((N₁ + N₂ : ℕ) : ℝ) ≤ domainDiamSq P * L / ε + 250 ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ∈ P) ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j)) ∧
      (∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
        w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
            dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) ∧
      (∀ A, ∀ j ≤ N₁ + N₂, alg2Iterate N₁ N₂ (v A) j ∈ P) ∧
      let denom := Real.exp 1 + (3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3
      let p := Real.exp 1 / denom
      p ∈ Set.Icc (0 : ℝ) 1 ∧ (385 / 1000 : ℝ) * F xStar - ε <
        p * (∑ A : Finset (Fin n),
              Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
          (1 - p) * F y := by
  obtain ⟨N₁, N₂, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    discretized_alg2_rational_core hP hε hL hf hnonneg hy_stat hxStar
      (by decide : 0 < 93) (by decide : 0 < 157) ⟨by norm_num, by norm_num⟩
  have h3' : (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = 372 / 1000 := by rw [h3]; norm_num
  rw [show ((93 : ℕ) : ℝ) / ((93 + 157 : ℕ) : ℝ) = 372 / 1000 by norm_num, Nat.cast_ofNat] at h4
  rw [show ((157 : ℕ) : ℝ) / ((93 + 157 : ℕ) : ℝ) = 628 / 1000 by norm_num, Nat.cast_ofNat] at h5
  rw [show ((93 + 157 : ℕ) : ℝ) = 250 by norm_num] at h6; rw [h3'] at h11 h12
  exact ⟨N₁, N₂, v, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Deterministic best-of-two variant returning `max (F (x A (N₁ + N₂))) (F y)`: preserves the
`0.385 - ε` guarantee whenever `θ = N₁ / (N₁ + N₂) ∈ [0.35, 0.40]` and `DL / ε ≤ N₁ + N₂`. -/
theorem discretized_alg2_best_of_two_0385 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    (hθ_mem : (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) ∈ Set.Icc (35 / 100 : ℝ) (40 / 100))
    (hN_bd : domainDiamSq P * L / ε ≤ ((N₁ + N₂ : ℕ) : ℝ))
    {v : Finset (Fin n) → ℕ → (Fin n → ℝ)} (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    (385 / 1000 : ℝ) * F xStar - ε < ∑ A : Finset (Fin n),
      Optimization.bernoulliSetDist y A * max (F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) (F y) := by
  let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ); let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have hden_pos : 0 < denom := aidedApproxRatio_denom_pos hθ01
  have hy_bd := mem_unitCube_iff.mp (hP.isDownClosed.subset_unitCube hy_stat.mem)
  have h1 : ∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
      F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂)) ≤ ∑ A : Finset (Fin n),
      Optimization.bernoulliSetDist y A * max (F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) (F y) :=
    Finset.sum_le_sum fun A _ ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Optimization.bernoulliSetDist_nonneg hy_bd A)
  have h2 : F y ≤ ∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A *
      max (F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) (F y) := by
    refine (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
      (Optimization.bernoulliSetDist_nonneg hy_bd A)).trans_eq' ?_
    rw [← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul]
  have hM := add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_pos 1).le hden_pos.le))
    (mul_le_mul_of_nonneg_left h2
      (div_nonneg (three_sub_mul_exp_sub_three_nonneg hθ01) hden_pos.le))
  rw [← add_mul, show Real.exp 1 / denom + ((3 - θ) * Real.exp θ - 3) / denom = 1 by
    rw [← add_div, div_eq_one_iff_eq hden_pos.ne']; dsimp only [denom]; ring, one_mul] at hM
  exact (alg2_expected_approx_0385_of_gap hP hε hL hf hnonneg hy_stat hxStar hN
    hθ_mem hN_bd hv_mem hv_le hv_opt).trans_le hM

private lemma approx_stationary_hadamard_combo {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {y xStar : Fin n → ℝ} {δ : ℝ}
    (hy_stat : IsApproxStationaryPoint P δ F y) (hdiff : DifferentiableAt ℝ F y)
    (hxStar : xStar ∈ P) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ((2 - θ) * Real.exp θ - 2) * F (xStar + y * (1 - xStar)) +
        (Real.exp θ - 1) * F (y * xStar) ≤
      ((3 - θ) * Real.exp θ - 3) * F y + (Real.exp θ - 1) * δ := by
  obtain ⟨hy_mem, hy_gap⟩ := isApproxStationaryPoint_iff.mp hy_stat
  have hy_c := hP.subset_unitCube hy_mem; have hxStar_c := hP.subset_unitCube hxStar
  have hmul_mem := hP.mul_mem_of_mem_unitCube hy_mem hxStar_c
  rw [mem_unitCube_iff] at hy_c hxStar_c; rw [unitCube_def] at hf hcont
  have hy0 : ∀ i, (0 : ℝ) ≤ y i := hy_c.1; have hy1 : ∀ i, y i ≤ 1 := hy_c.2
  have hx0 : ∀ i, (0 : ℝ) ≤ xStar i := hxStar_c.1; have hx1 : ∀ i, xStar i ≤ 1 := hxStar_c.2
  let u : Fin n → ℝ := xStar + y * (1 - xStar); let w : Fin n → ℝ := y * xStar
  have hyu : y ≤ u := fun i ↦ by
    simp only [u, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; nlinarith [hx0 i, hy1 i]
  have hu_c : u ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨hy_c.1.trans hyu, fun i ↦ by
    simp only [u, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; nlinarith [hy1 i, hx1 i]⟩
  have hwy : w ≤ y := fun i ↦ by simp only [w, Pi.mul_apply]; nlinarith [hy0 i, hx1 i]
  have hw_c : w ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun i ↦ mul_nonneg (hy0 i) (hx0 i), hwy.trans hy_c.2⟩
  have hup := drSubmodular_sub_le_dotProduct_gradVec_of_le hf hcont hy_c hu_c hyu hdiff
  have hdn := drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hy_c hw_c hwy hdiff
  have hdot2 : dotProduct (gradVec F y) (u - y) + dotProduct (gradVec F y) (w - y) ≤ δ := by
    rw [← dotProduct_add, show (u - y) + (w - y) = xStar - y by
      ext i; simp only [u, w, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]; ring]
    exact hy_gap xStar hxStar
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : F u + F w ≤ 2 * F y + δ)
      (table3_sup_inf_coeff_nonneg hθ).1,
    mul_le_mul_of_nonneg_left (by linarith [hy_gap w hmul_mem] : F w ≤ F y + δ)
      (table3_sup_inf_coeff_nonneg hθ).2]

/-- Approximate-stationary extension of Algorithm 2: when `y` is a `δ`-approximate Frank-Wolfe
stationary point (`IsApproxStationaryPoint P δ F y`), the output incurs only an additional
`(exp θ - 1) * δ / denom` slack alongside the `O(DL / (N₁ + N₂))` discretization gap. -/
theorem discretized_alg2_approx_stationary_0385 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {L δ ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hL : IsLSmoothOn L (unitCube n) F) (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w)
    {y xStar : Fin n → ℝ} (hy_stat : IsApproxStationaryPoint P δ F y) (hxStar : xStar ∈ P)
    {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    (hθ_mem : (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) ∈ Set.Icc (35 / 100 : ℝ) (40 / 100))
    (hN_bd : domainDiamSq P * L / ε ≤ ((N₁ + N₂ : ℕ) : ℝ))
    {v : Finset (Fin n) → ℕ → (Fin n → ℝ)} (hv_mem : ∀ A, ∀ j < N₁ + N₂, v A j ∈ P)
    (hv_le : ∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j))
    (hv_opt : ∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
      w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
        dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) :
    let θ := (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ)
    let denom := Real.exp 1 + (3 - θ) * Real.exp θ - 3
    (385 / 1000 : ℝ) * F xStar - ε - ((Real.exp θ - 1) / denom) * δ <
      (Real.exp 1 / denom) * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        (((3 - θ) * Real.exp θ - 3) / denom) * F y := by
  intro θ denom
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have hy_c := hP.isDownClosed.subset_unitCube (isApproxStationaryPoint_iff.mp hy_stat).1
  have hbase := bernoulli_weighted_traj_sum hP hL hf hnonneg hy_c hxStar hN
    hv_mem hv_le hv_opt
  have hcomb := approx_stationary_hadamard_combo hP.isDownClosed hf hL.continuousOn hy_stat
    (hL.differentiableAt hy_c) hxStar hθ01
  have herr_exp := alg2_err3_exp_le hP hL.nonneg hy_c hN hv_mem
  have hnum : ((2 - θ) * Real.exp θ - 1) * F xStar -
      (Real.exp 1 - 1) * domainDiamSq P * L / (2 * ((N₁ + N₂ : ℕ) : ℝ)) -
      (Real.exp θ - 1) * δ ≤ Real.exp 1 * (∑ A : Finset (Fin n),
        Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        ((3 - θ) * Real.exp θ - 3) * F y := by dsimp only [θ] at hbase herr_exp ⊢; linarith
  have hdiv := div_le_div_of_nonneg_right hnum (aidedApproxRatio_denom_pos hθ01).le
  have hratio := aidedApproxRatio_gt_0385_on_Icc hθ_mem; rw [aidedApproxRatio_def] at hratio
  have hden_ge : Real.exp 1 ≤ denom := by
    dsimp only [denom]; linarith [three_sub_mul_exp_sub_three_nonneg hθ01]
  have herr_lt := alg2_err3_div_lt hε (Nat.cast_pos.mpr hN) hden_ge hN_bd
  have hstep1 := mul_le_mul_of_nonneg_right hratio.le
    (hnonneg xStar (hP.isDownClosed.subset_unitCube hxStar))
  rw [show (((2 - θ) * Real.exp θ - 1) * F xStar -
        (Real.exp 1 - 1) * domainDiamSq P * L / (2 * ((N₁ + N₂ : ℕ) : ℝ)) -
        (Real.exp θ - 1) * δ) / denom =
      ((2 - θ) * Real.exp θ - 1) / denom * F xStar -
        (Real.exp 1 - 1) * domainDiamSq P * L / (2 * denom * ((N₁ + N₂ : ℕ) : ℝ)) -
        ((Real.exp θ - 1) / denom) * δ by
        rw [sub_div, sub_div, div_div, mul_right_comm 2 _ denom]; ring,
    show (Real.exp 1 * (∑ A : Finset (Fin n),
          Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        ((3 - θ) * Real.exp θ - 3) * F y) / denom =
      (Real.exp 1 / denom) * (∑ A : Finset (Fin n),
        Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
        (((3 - θ) * Real.exp θ - 3) / denom) * F y by ring] at hdiv
  linarith

/-- Geometric weight remark: approximating `exp (j / N)` by `a(j) = (1 - 1 / N)^{-j}` in
the two-phase discrete potential yields step sizes `1 / N` in Phase 1 and `(1 - 1 / N) / N` in
Phase 2. -/
theorem alg2_geom_weight_step_sizes {N N₁ j : ℕ} (hN : 2 ≤ N) :
    let a : ℕ → ℝ := fun k ↦ (1 - 1 / (N : ℝ)) ^ (-(k : ℤ))
    let d : ℕ → ℝ := fun k ↦ if k ≤ N₁ then a k else a N₁ * (1 + ((k - N₁ : ℕ) : ℝ) / (N : ℝ))
    let q : ℕ → ℝ := fun k ↦ if k < N₁ then 1 else a k / a N₁
    (j < N₁ → (d (j + 1) - d j) * q j / a (j + 1) = 1 / (N : ℝ)) ∧
    (N₁ ≤ j → (d (j + 1) - d j) * q j / a (j + 1) = (1 - 1 / (N : ℝ)) * (1 / (N : ℝ))) := by
  intro a d q; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have ha_step : ∀ k : ℕ, a k = (1 - 1 / (N : ℝ)) * a (k + 1) := fun k ↦ by
    dsimp only [a]; rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h1_pos.ne', zpow_neg_one,
      mul_left_comm, mul_inv_cancel₀ h1_pos.ne', mul_one]
  have ha_ne : ∀ k : ℕ, a k ≠ 0 := fun k ↦ zpow_ne_zero _ h1_pos.ne'
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hj_le : j ≤ N₁ := hj.le; have hj1_le : j + 1 ≤ N₁ := hj
    simp only [d, q, hj, hj_le, hj1_le, ↓reduceIte, mul_one]; rw [ha_step j]
    field_simp [ha_ne (j + 1)]; ring
  · have hj1_gt : ¬ (j + 1 ≤ N₁) := by omega
    have hdj : d j = a N₁ * (1 + ((j - N₁ : ℕ) : ℝ) / (N : ℝ)) := by
      rcases eq_or_lt_of_le hj with rfl | hgt <;> [simp [d]; simp [d, not_le.mpr hgt]]
    have hdiff : d (j + 1) - d j = a N₁ * (1 / (N : ℝ)) := by
      dsimp only [d]; simp only [hj1_gt, ↓reduceIte]; dsimp only [d] at hdj; rw [hdj]
      rw [show j + 1 - N₁ = (j - N₁) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    simp only [q, not_lt.mpr hj, ↓reduceIte]; rw [hdiff, ha_step j]
    field_simp [ha_ne N₁, ha_ne (j + 1)]

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness for discretized Algorithm 2: on a non-box linear
packing polytope `P ⊂ unitCube 2` with `0 < domainDiamSq P`, a smooth (`IsLSmoothOn 1`),
nonnegative, genuinely non-monotone DR-submodular quadratic objective `F`, a non-optimal
stationary point `y ∈ P` (`F y < F xStar`), and global maximizer `xStar ∈ P` (`0 < F xStar`),
explicit Algorithm 2 trajectories with `N₁ / (N₁ + N₂) = 372 / 1000` remain feasible in `P` and
strictly satisfy the `0.385 - ε` output bound at `ε = 1 / 10`. -/
theorem exists_discretized_alg2_0385_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (y xStar : Fin 2 → ℝ)
      (N₁ N₂ : ℕ) (v : Finset (Fin 2) → ℕ → (Fin 2 → ℝ)),
      IsDownClosedConvexDomain P ∧ P ≠ unitCube 2 ∧ 0 < domainDiamSq P ∧
      IsLSmoothOn 1 (unitCube 2) F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ w ∈ unitCube 2, 0 ≤ F w) ∧ ¬ MonotoneOn F P ∧
      IsStationaryPoint P F y ∧ xStar ∈ P ∧ IsMaxOn F P xStar ∧
      0 < F xStar ∧ F y < F xStar ∧
      0 < N₁ ∧ 0 < N₂ ∧ (N₁ : ℝ) / ((N₁ + N₂ : ℕ) : ℝ) = 372 / 1000 ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ∈ P) ∧
      (∀ A, ∀ j < N₁ + N₂, v A j ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j)) ∧
      (∀ A, ∀ j < N₁ + N₂, ∀ w ∈ P,
        w ≤ alg2UpperBound A N₁ j (alg2Iterate N₁ N₂ (v A) j) →
          dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) w ≤
            dotProduct (gradVec F (alg2Iterate N₁ N₂ (v A) j)) (v A j)) ∧
      (∀ A, ∀ j ≤ N₁ + N₂, alg2Iterate N₁ N₂ (v A) j ∈ P) ∧
      let denom := Real.exp 1 + (3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3
      let p := Real.exp 1 / denom
      p ∈ Set.Icc (0 : ℝ) 1 ∧ (385 / 1000 : ℝ) * F xStar - (1 / 10 : ℝ) <
        p * (∑ A : Finset (Fin 2),
              Optimization.bernoulliSetDist y A * F (alg2Iterate N₁ N₂ (v A) (N₁ + N₂))) +
          (1 - p) * F y := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]; let b : Fin 1 → ℝ := ![1]
  let P : Set (Fin 2 → ℝ) := {z ∈ unitCube 2 | A.mulVec z ≤ b}
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![-1, 0]]
  let h : Fin 2 → ℝ := ![1, 1 / 2]; let F : (Fin 2 → ℝ) → ℝ := nqpObjective H h 0
  let y : Fin 2 → ℝ := ![0, 1]; let xStar : Fin 2 → ℝ := ![1, 0]
  have hP_dom : IsDownClosedConvexDomain P := isDownClosedConvexDomain_linearPacking A b
    (fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [A]) (fun i ↦ by fin_cases i; norm_num [b])
  have hP_ne : P ≠ unitCube 2 := fun heq ↦ by
    have hle := (heq.symm ▸ one_mem_unitCube).2 0
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hle; linarith
  have hF_eval : ∀ z : Fin 2 → ℝ, F z = z 0 * (1 - z 1) + (1 / 2 : ℝ) * z 1 := fun z ↦ by
    simp only [F, nqpObjective_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, H, h,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hgrad : ∀ z : Fin 2 → ℝ, gradVec F z = ![1 - z 1, 1 / 2 - z 0] := fun z ↦ by
    rw [gradVec_nqpObjective (by ext i j; fin_cases i <;> fin_cases j <;> rfl : H.IsSymm) h 0 z]
    ext i; fin_cases i <;> (simp [H, h, dotProduct, Fin.sum_univ_two]; ring)
  have hF_diff : Differentiable ℝ F := differentiable_nqpObjective H h 0
  have hF_smooth : IsLSmoothOn 1 (unitCube 2) F := by
    rw [isLSmoothOn_iff]; refine ⟨zero_le_one, fun _ _ ↦ hF_diff.differentiableAt, fun u _ v _ ↦ ?_⟩
    rw [hF_eval u, hF_eval v, hgrad u, dotProduct, Fin.sum_univ_two, euclidNormSq_eq_sum_sq,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
    nlinarith [sq_nonneg ((v 0 - u 0) - (v 1 - u 1))]
  have hF_dr : Optimization.IsDRSubmodularOn (unitCube 2) F := isDRSubmodularOn_nqpObjective
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [H]) h 0 (unitCube 2)
  have hF_nonneg : ∀ w ∈ unitCube 2, 0 ≤ F w := fun w hw ↦ by
    rw [mem_unitCube_iff] at hw; have : 0 ≤ w 0 := hw.1 0; have : 0 ≤ w 1 := hw.1 1
    have : w 1 ≤ 1 := hw.2 1; rw [hF_eval w]; nlinarith
  have hmemP : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ 1 → 0 ≤ x₁ → x₁ ≤ 1 → x₀ + x₁ ≤ 1 →
      ![x₀, x₁] ∈ P := fun x₀ x₁ _ _ _ _ _ ↦
    ⟨mem_unitCube_iff.mpr ⟨fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption⟩, fun i ↦ by
      fin_cases i; norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith⟩
  have hnot_mono : ¬ MonotoneOn F P := fun hmono ↦ by
    have hle := hmono (hmemP (3 / 4) 0 (by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num))
      (hmemP (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [hF_eval, hF_eval] at hle; norm_num at hle
  have hy_mem : y ∈ P := hmemP 0 1 le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
  have hy_stat : IsStationaryPoint P F y := by
    rw [isStationaryPoint_iff]; refine ⟨hy_mem, fun w hw ↦ ?_⟩
    have : w 1 ≤ 1 := (mem_unitCube_iff.mp hw.1).2 1
    rw [hgrad y, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, y]; linarith
  have hxStar_mem : xStar ∈ P := hmemP 1 0 zero_le_one le_rfl le_rfl zero_le_one (by norm_num)
  have hdiam : 0 < domainDiamSq P := by linarith [euclidNormSq_le_domainDiamSq hP_dom hxStar_mem,
    (show euclidNormSq xStar = 1 by simp [euclidNormSq_eq_sum_sq, Fin.sum_univ_two, xStar])]
  have hFxStar : F xStar = 1 := by rw [hF_eval xStar]; norm_num [xStar]
  have hFy : F y = 1 / 2 := by rw [hF_eval y]; norm_num [y]
  have hopt : IsMaxOn F P xStar := fun z hz ↦ by
    have hzc := mem_unitCube_iff.mp hz.1; have : z 0 ≤ 1 := hzc.2 0; have : 0 ≤ z 1 := hzc.1 1
    have : z 1 ≤ 1 := hzc.2 1; change F z ≤ F xStar; rw [hF_eval z, hFxStar]; nlinarith
  obtain ⟨N₁, N₂, v, h1, h2, h3, _, _, _, h7, h8, h9, h10, h11, h12⟩ :=
    discretized_alg2_theorem18_0372 hP_dom (by norm_num : (0 : ℝ) < 1 / 10)
      hF_smooth hF_dr hF_nonneg hy_stat hxStar_mem
  exact ⟨P, F, y, xStar, N₁, N₂, v, hP_dom, hP_ne, hdiam, hF_smooth, hF_diff, hF_dr, hF_nonneg,
    hnot_mono, hy_stat, hxStar_mem, hopt, by linarith, by linarith, h1, h2, h3, h7, h8, h9, h10,
    h11, h12⟩

end Papers.arxiv_2307_09616

end
