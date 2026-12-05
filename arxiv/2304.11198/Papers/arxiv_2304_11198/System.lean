module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K Mishra, Pushpak Jagtap,
   "Approximation-free control for unknown systems with performance and input constraints",
   arXiv:2304.11198, https://arxiv.org/abs/2304.11198. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_11198.Controller

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fin.Basic

/-!
# Pure-Feedback Nonlinear System, Backstepping Errors, and Feasibility Conditions

This module formalizes the $n$-th order pure-feedback nonlinear system `\eqref{sys1}` on
$\mathbb{R}_0^+ = [0, \infty)$, Assumptions 1–4 (`\label{a1}`–`\label{a4}`), the recursive
backstepping error variables $z_i$ (`\eqref{error}`) and approximation-free virtual/actual control
inputs $\upsilon_i$ (`\eqref{vi}`), the recursive feasibility parameters $\delta_i, \varphi_i, r_i$
(`\eqref{varphi}`–`\eqref{ri}`), the feasibility condition `\eqref{cond}`, the initial
constraint `\eqref{trivcond}`, the parametrized initial bound $p_i = |z_i(0)| + \Delta_i$
(`main.tex:125, 159, 606-616`), and the closed-loop error dynamics (`\eqref{erd}`–`\eqref{ernd}`).

## Main declarations

- `Papers.arxiv_2304_11198.prefixVec`: prefix state vector
  $\bar{\xi}_i = [\xi_1, \ldots, \xi_{i+1}]^T \in \mathbb{R}^{i+1}$.
- `Papers.arxiv_2304_11198.IsPureFeedbackSolution`: $n$-th order pure-feedback ODE dynamics
  `\eqref{sys1}` on $[0, \infty)$, with `isPureFeedbackSolution_of_hasDerivAt`.
- `Papers.arxiv_2304_11198.HasLinearGrowthBound`,
  `Papers.arxiv_2304_11198.linearGrowthBound_map_zero`,
  `Papers.arxiv_2304_11198.HasGainBounds`, `Papers.arxiv_2304_11198.HasTrajectoryBounds`,
  `Papers.arxiv_2304_11198.hasTrajectoryBounds_of_hasDerivAt`,
  `Papers.arxiv_2304_11198.HasDisturbanceBounds`: Assumptions 1–4 (`\label{a1}`–`\label{a4}`).
- `Papers.arxiv_2304_11198.backstepError`, `Papers.arxiv_2304_11198.virtualInput`: recursive
  backstepping tracking errors $z_i$ (`\eqref{error}`) and virtual/actual controls $\upsilon_i$
  (`\eqref{vi}`).
- `Papers.arxiv_2304_11198.feasibilityDelta`, `Papers.arxiv_2304_11198.feasibilityPhi`,
  `Papers.arxiv_2304_11198.feasibilityRate`, `Papers.arxiv_2304_11198.IsFeasibleDesign`,
  `Papers.arxiv_2304_11198.IsInitiallyWithinBounds`, `Papers.arxiv_2304_11198.parametrizedP`:
  recursive feasibility quantities (`\eqref{varphi}`–`\eqref{ri}`), feasibility condition
  `\eqref{cond}`, initial bound `\eqref{trivcond}`, and parametrized initial performance bounds.
- `Papers.arxiv_2304_11198.hasDerivWithinAt_backstepError_and_virtualInput`,
  `Papers.arxiv_2304_11198.hasDerivAt_backstepError_and_virtualInput`,
  `Papers.arxiv_2304_11198.backstepErrorDeriv_of_lt`,
  `Papers.arxiv_2304_11198.backstepErrorDeriv_last`: closed-loop error dynamics
  `\eqref{erd}`–`\eqref{ernd}`.

## Source correspondence

- `main.tex` (`arXiv:2304.11198`, Section I `125`, Section II
  `\eqref{sys1}`–`\eqref{a4}`, Section III `\eqref{inpd}`, `\eqref{cond}`–`\eqref{trivcond}`,
  Section IV `\eqref{erd}`–`\eqref{ernd}`, Section V `606-616`).

## Formalization notes

- In `\eqref{sys1}` (`main.tex` line 136), the drift term in the $n$-th state equation is written
  $f_i(\bar{\xi}_n)$ instead of $f_n(\bar{\xi}_n)$; it is correctly written $f_n(\bar{\xi}_n)$
  in `\eqref{ernd}` (line 311) and used throughout the analysis. See `## Formalization Notes` in
  `Papers/arxiv_2304_11198/README.md`.
-/

public section

namespace Papers.arxiv_2304_11198

open Finset

/-! ### Prefix state vectors and Euclidean norm comparison -/

/-- Prefix vector $\bar{\xi}_i = [\xi_0, \ldots, \xi_i]^T \in \mathbb{R}^{i+1}$ (0-indexed)
of an $n$-dimensional state vector `x : Fin n → ℝ` at index `i : Fin n`. -/
@[expose] noncomputable def prefixVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (i.1 + 1)) :=
  WithLp.toLp 2 (fun j : Fin (i.1 + 1) ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)

/-- Coordinate evaluation of `prefixVec`. -/
@[simp]
theorem prefixVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : Fin (i.1 + 1)) :
    prefixVec x i j = x ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ := rfl

/-- Coordinatewise domination $|u_j| \le w_j$ implies Euclidean norm bound $\|u\| \le \|w\|$. -/
theorem norm_le_norm_of_abs_le {k : ℕ} (u w : EuclideanSpace ℝ (Fin k))
    (h : ∀ j : Fin k, |u j| ≤ w j) : ‖u‖ ≤ ‖w‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hj := h j
    rw [abs_of_nonneg (le_trans (abs_nonneg (u j)) hj)]
    nlinarith [abs_nonneg (u j)]
  nlinarith [norm_nonneg u, norm_nonneg w]

/-! ### Pure-feedback nonlinear system and Assumptions 1–4 -/

/-- A trajectory $\xi : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$ solves the $n$-th order
pure-feedback nonlinear system `\eqref{sys1}` on $\mathbb{R}_0^+ = [0, \infty)$ under control
input $\upsilon : \mathbb{R} \to \mathbb{R}$. -/
def IsPureFeedbackSolution {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (u : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ξ s i)
      (f i (prefixVec (ξ t) i) +
        g i (prefixVec (ξ t) i) *
          (if h : i.1 + 1 < n then ξ t ⟨i.1 + 1, h⟩ else u t) + d i t) (Set.Ici 0) t

/-- Unfolding lemma for `IsPureFeedbackSolution`. -/
theorem isPureFeedbackSolution_def {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (u : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) :
    IsPureFeedbackSolution f g d u ξ ↔
      ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun s ↦ ξ s i)
          (f i (prefixVec (ξ t) i) +
            g i (prefixVec (ξ t) i) *
              (if h : i.1 + 1 < n then ξ t ⟨i.1 + 1, h⟩ else u t) + d i t) (Set.Ici 0) t := Iff.rfl

/-- Two-sided differentiability for $t \ge 0$ implies `IsPureFeedbackSolution` on $[0, \infty)$. -/
theorem isPureFeedbackSolution_of_hasDerivAt {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {u : ℝ → ℝ} {ξ : ℝ → Fin n → ℝ}
    (h : ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
      HasDerivAt (fun s ↦ ξ s i)
        (f i (prefixVec (ξ t) i) +
          g i (prefixVec (ξ t) i) *
            (if h : i.1 + 1 < n then ξ t ⟨i.1 + 1, h⟩ else u t) + d i t) t) :
    IsPureFeedbackSolution f g d u ξ := fun i t ht ↦ (h i t ht).hasDerivWithinAt

/-- Assumption 1: $|f_i(\bar{\xi}_i)| \le k_i \|\bar{\xi}_i\|$ for all $i$. -/
def HasLinearGrowthBound {n : ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ) (k : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin (i.1 + 1))), |f i v| ≤ k i * ‖v‖

/-- Unfolding lemma for `HasLinearGrowthBound`. -/
@[simp]
theorem hasLinearGrowthBound_iff {n : ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ) (k : Fin n → ℝ) :
    HasLinearGrowthBound f k ↔
      ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin (i.1 + 1))), |f i v| ≤ k i * ‖v‖ := Iff.rfl

/-- Assumption 1 implies the origin equilibrium condition $f_i(\bar{0}_i) = 0$ (`\eqref{sys1}`). -/
theorem linearGrowthBound_map_zero {n : ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ} {k : Fin n → ℝ}
    (ha1 : HasLinearGrowthBound f k) (i : Fin n) : f i 0 = 0 :=
  abs_nonpos_iff.mp (by simpa only [norm_zero, mul_zero] using ha1 i 0)

/-- Assumption 2: $0 \le \underline{g}_i \le g_i(\bar{\xi}_i) \le \bar{g}_i$
for all $i$. -/
def HasGainBounds {n : ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (gLower gUpper : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin (i.1 + 1))),
    0 ≤ gLower i ∧ gLower i ≤ g i v ∧ g i v ≤ gUpper i

/-- Unfolding lemma for `HasGainBounds`. -/
@[simp]
theorem hasGainBounds_iff {n : ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (gLower gUpper : Fin n → ℝ) :
    HasGainBounds g gLower gUpper ↔
      ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin (i.1 + 1))),
        0 ≤ gLower i ∧ gLower i ≤ g i v ∧ g i v ≤ gUpper i := Iff.rfl

/-- Assumption 3: $y_d$ and $\dot{y}_d$ are continuous on $[0, \infty)$ with
$|y_d(t)| \le \bar{v}_0$ and $|\dot{y}_d(t)| \le r_0$ for all $t \ge 0$. -/
def HasTrajectoryBounds (yd yd' : ℝ → ℝ) (vBar0 r0 : ℝ) : Prop :=
  ContinuousOn yd (Set.Ici 0) ∧
    ContinuousOn yd' (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt yd (yd' t) (Set.Ici 0) t) ∧
    (∀ t : ℝ, 0 ≤ t → |yd t| ≤ vBar0) ∧
    (∀ t : ℝ, 0 ≤ t → |yd' t| ≤ r0)

/-- Unfolding lemma for `HasTrajectoryBounds`. -/
@[simp]
theorem hasTrajectoryBounds_iff (yd yd' : ℝ → ℝ) (vBar0 r0 : ℝ) :
    HasTrajectoryBounds yd yd' vBar0 r0 ↔
      ContinuousOn yd (Set.Ici 0) ∧
        ContinuousOn yd' (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt yd (yd' t) (Set.Ici 0) t) ∧
        (∀ t : ℝ, 0 ≤ t → |yd t| ≤ vBar0) ∧
        (∀ t : ℝ, 0 ≤ t → |yd' t| ≤ r0) := Iff.rfl

/-- Two-sided differentiability for $t \ge 0$ implies `HasTrajectoryBounds` on $[0, \infty)$. -/
theorem hasTrajectoryBounds_of_hasDerivAt {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    (hc : ContinuousOn yd (Set.Ici 0)) (hc' : ContinuousOn yd' (Set.Ici 0))
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt yd (yd' t) t)
    (hb : ∀ t : ℝ, 0 ≤ t → |yd t| ≤ vBar0) (hb' : ∀ t : ℝ, 0 ≤ t → |yd' t| ≤ r0) :
    HasTrajectoryBounds yd yd' vBar0 r0 := ⟨hc, hc', fun t ht ↦ (hd t ht).hasDerivWithinAt, hb, hb'⟩

/-- Assumption 4: $|d_i(t)| \le \bar{d}_i$ for all $i$ and $t \ge 0$. -/
def HasDisturbanceBounds {n : ℕ} (d : Fin n → ℝ → ℝ) (dBar : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (t : ℝ), 0 ≤ t → |d i t| ≤ dBar i

/-- Unfolding lemma for `HasDisturbanceBounds`. -/
@[simp]
theorem hasDisturbanceBounds_iff {n : ℕ} (d : Fin n → ℝ → ℝ) (dBar : Fin n → ℝ) :
    HasDisturbanceBounds d dBar ↔ ∀ (i : Fin n) (t : ℝ), 0 ≤ t → |d i t| ≤ dBar i := Iff.rfl

/-! ### Recursive backstepping error variables and virtual control inputs -/

/-- Auxiliary recursive definition of the virtual/actual control input $\upsilon_m(t)$
for $m < n$ (`\eqref{error}`, `\eqref{vi}`). -/
noncomputable def virtualInputAux {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) : (m : ℕ) → m < n → ℝ → ℝ
  | 0, hm, t =>
    approxFreeCtrl (vBar ⟨0, hm⟩) (c ⟨0, hm⟩)
      (auxError (ξ t ⟨0, hm⟩ - yd t) (perfFun (p ⟨0, hm⟩) (q ⟨0, hm⟩) (μ ⟨0, hm⟩) t))
  | m + 1, hm, t =>
    approxFreeCtrl (vBar ⟨m + 1, hm⟩) (c ⟨m + 1, hm⟩)
      (auxError
        (ξ t ⟨m + 1, hm⟩ - virtualInputAux p q μ vBar c yd ξ m (Nat.lt_of_succ_lt hm) t)
        (perfFun (p ⟨m + 1, hm⟩) (q ⟨m + 1, hm⟩) (μ ⟨m + 1, hm⟩) t))

/-- Virtual (for $i.1 + 1 < n$) or actual (for $i.1 + 1 = n$) control input $\upsilon_i(t)$
(`\eqref{vi}`). -/
noncomputable def virtualInput {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  virtualInputAux p q μ vBar c yd ξ i.1 i.2 t

/-- Backstepping error variable $z_i(t) = \xi_i(t) - \upsilon_{i-1}(t)$ with $\upsilon_{-1} = y_d$
(`\eqref{error}`). -/
noncomputable def backstepError {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if h : i.1 = 0 then ξ t i - yd t
  else ξ t i - virtualInput p q μ vBar c yd ξ ⟨i.1 - 1, by omega⟩ t

/-- At $i = 0$ (first coordinate), `backstepError` is $\xi_0(t) - y_d(t)$. -/
theorem backstepError_zero {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (h0 : 0 < n) (t : ℝ) :
    backstepError p q μ vBar c yd ξ ⟨0, h0⟩ t = ξ t ⟨0, h0⟩ - yd t := by simp [backstepError]

/-- For $m + 1 < n$, `backstepError` at $m + 1$ is $\xi_{m+1}(t) - \upsilon_m(t)$. -/
theorem backstepError_succ {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (m : ℕ) (hm : m + 1 < n) (t : ℝ) :
    backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ t =
      ξ t ⟨m + 1, hm⟩ - virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm⟩ t := by
  simp [backstepError]

/-- Every virtual/actual input satisfies
$\upsilon_i(t) = \mathrm{approxFreeCtrl}(\bar{v}_i, c_i, z_i(t) / \psi_i(t))$ (`\eqref{vi}`). -/
theorem virtualInput_eq {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) :
    virtualInput p q μ vBar c yd ξ i t =
      approxFreeCtrl (vBar i) (c i)
        (auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)) := by
  rcases i with ⟨m, hm⟩; cases m <;> simp [virtualInput, virtualInputAux, backstepError]

/-- Recovery of state coordinate $\xi_0(t) = z_0(t) + y_d(t)$. -/
theorem state_eq_backstepError_add_yd {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) (h0 : 0 < n) (t : ℝ) :
    ξ t ⟨0, h0⟩ = backstepError p q μ vBar c yd ξ ⟨0, h0⟩ t + yd t := by
      rw [backstepError_zero]; ring

/-- Recovery of state coordinate $\xi_{m+1}(t) = z_{m+1}(t) + \upsilon_m(t)$. -/
theorem state_succ_eq_backstepError_add_virtualInput {n : ℕ} (p q μ vBar c : Fin n → ℝ)
    (yd : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) (m : ℕ) (hm : m + 1 < n) (t : ℝ) :
    ξ t ⟨m + 1, hm⟩ =
      backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ t +
        virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm⟩ t := by
          rw [backstepError_succ]; ring

/-! ### Recursive feasibility parameters and conditions -/

/-- Upper-bound prefix vector
$\delta_i = [p_0 + \bar{v}_0, \ldots, p_i + \bar{v}_i]^T \in \mathbb{R}^{i+1}$
(where index $0$ uses $\bar{v}_0$ from Assumption 3 and index $j+1$ uses $\bar{v}_j$). -/
noncomputable def feasibilityDelta {n : ℕ} (p : Fin n → ℝ) (vBar0 : ℝ) (vBar : Fin n → ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin (i.1 + 1)) :=
  WithLp.toLp 2 (fun j : Fin (i.1 + 1) ↦
    p ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ +
      if h : j.1 = 0 then vBar0 else vBar ⟨j.1 - 1, by omega⟩)

/-- Coordinate evaluation of `feasibilityDelta` at $j = 0$. -/
@[simp]
theorem feasibilityDelta_zero {n : ℕ} (p : Fin n → ℝ) (vBar0 : ℝ) (vBar : Fin n → ℝ)
    (i : Fin n) :
    feasibilityDelta p vBar0 vBar i 0 =
      p ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ i.1) i.2⟩ + vBar0 := by simp [feasibilityDelta]

/-- Coordinate evaluation of `feasibilityDelta` at $j + 1$. -/
@[simp]
theorem feasibilityDelta_succ {n : ℕ} (p : Fin n → ℝ) (vBar0 : ℝ) (vBar : Fin n → ℝ)
    (i : Fin n) (j : ℕ) (hj : j + 1 < i.1 + 1) :
    feasibilityDelta p vBar0 vBar i ⟨j + 1, hj⟩ =
      p ⟨j + 1, Nat.lt_of_lt_of_le hj i.2⟩ +
        vBar ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj i.2)⟩ := by simp [feasibilityDelta]

/-- Mutual recursion computing $(\varphi_m, r_m)$ for $m < n$ (`\eqref{varphi}`–`\eqref{ri}`). -/
noncomputable def feasibilityPairAux {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) : (m : ℕ) → m < n → ℝ × ℝ
  | 0, hm =>
    let i : Fin n := ⟨0, hm⟩
    let φ := k i * ‖feasibilityDelta p vBar0 vBar i‖ + dBar i +
      (if hm1 : 1 < n then gUpper i * p ⟨1, hm1⟩ else 0) + gUpper i * vBar i + r0
    (φ, (φ / q i + μ i * (p i - q i) / p i) * |phiLower (vBar i) (c i)|)
  | m + 1, hm =>
    let rPrev := (feasibilityPairAux k dBar gUpper p q μ vBar c vBar0 r0 m
      (Nat.lt_of_succ_lt hm)).2
    let i : Fin n := ⟨m + 1, hm⟩
    let φ := k i * ‖feasibilityDelta p vBar0 vBar i‖ + dBar i +
      (if hm1 : m + 2 < n then gUpper i * p ⟨m + 2, hm1⟩ else 0) + gUpper i * vBar i + rPrev
    (φ, (φ / q i + μ i * (p i - q i) / p i) * |phiLower (vBar i) (c i)|)

/-- Feasibility aggregate $\varphi_i$
(`\eqref{varphi}` for $i + 1 < n$, `\eqref{varphin}` for $i + 1 = n$). -/
noncomputable def feasibilityPhi {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (i : Fin n) : ℝ :=
  (feasibilityPairAux k dBar gUpper p q μ vBar c vBar0 r0 i.1 i.2).1

/-- Virtual-control derivative bound $r_i$ (`\eqref{ri}`). -/
noncomputable def feasibilityRate {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (i : Fin n) : ℝ :=
  (feasibilityPairAux k dBar gUpper p q μ vBar c vBar0 r0 i.1 i.2).2

/-- Explicit formula for `feasibilityRate` in terms of `feasibilityPhi` (`\eqref{ri}`). -/
theorem feasibilityRate_eq {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (i : Fin n) :
    feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i =
      (feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i +
        μ i * (p i - q i) / p i) * |phiLower (vBar i) (c i)| := by
  rcases i with ⟨m, hm⟩; cases m <;> rfl

/-- General formula for `feasibilityPhi` at index `0` (`\eqref{varphi}` / `\eqref{varphin}`). -/
theorem feasibilityPhi_zero {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (h0 : 0 < n) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨0, h0⟩ =
      k ⟨0, h0⟩ * ‖feasibilityDelta p vBar0 vBar ⟨0, h0⟩‖ + dBar ⟨0, h0⟩ +
        (if hm1 : 1 < n then gUpper ⟨0, h0⟩ * p ⟨1, hm1⟩ else 0) +
        gUpper ⟨0, h0⟩ * vBar ⟨0, h0⟩ + r0 := by simp [feasibilityPhi, feasibilityPairAux]

/-- General formula for `feasibilityPhi` at successor index `m + 1`
(`\eqref{varphi}` / `\eqref{varphin}`). -/
theorem feasibilityPhi_succ {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (m : ℕ) (hm : m + 1 < n) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨m + 1, hm⟩ =
      k ⟨m + 1, hm⟩ * ‖feasibilityDelta p vBar0 vBar ⟨m + 1, hm⟩‖ + dBar ⟨m + 1, hm⟩ +
        (if hm1 : m + 2 < n then gUpper ⟨m + 1, hm⟩ * p ⟨m + 2, hm1⟩ else 0) +
        gUpper ⟨m + 1, hm⟩ * vBar ⟨m + 1, hm⟩ +
        feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  simp [feasibilityPhi, feasibilityRate, feasibilityPairAux]

/-- Explicit formula for `feasibilityPhi` at $i = 0$ when $1 < n$ (`\eqref{varphi}`). -/
theorem feasibilityPhi_zero_of_one_lt {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (h1 : 1 < n) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨0, Nat.zero_lt_of_lt h1⟩ =
      k ⟨0, Nat.zero_lt_of_lt h1⟩ * ‖feasibilityDelta p vBar0 vBar ⟨0, Nat.zero_lt_of_lt h1⟩‖ +
        dBar ⟨0, Nat.zero_lt_of_lt h1⟩ + gUpper ⟨0, Nat.zero_lt_of_lt h1⟩ * p ⟨1, h1⟩ +
        gUpper ⟨0, Nat.zero_lt_of_lt h1⟩ * vBar ⟨0, Nat.zero_lt_of_lt h1⟩ + r0 := by
  simp [feasibilityPhi, feasibilityPairAux, h1]

/-- Explicit formula for `feasibilityPhi` at $i = 0$ when $n = 1$ (`\eqref{varphin}`). -/
theorem feasibilityPhi_zero_of_eq_one {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (hn : n = 1) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨0, by omega⟩ =
      k ⟨0, by omega⟩ * ‖feasibilityDelta p vBar0 vBar ⟨0, by omega⟩‖ +
        dBar ⟨0, by omega⟩ + gUpper ⟨0, by omega⟩ * vBar ⟨0, by omega⟩ + r0 := by
  simp [feasibilityPhi, feasibilityPairAux, hn]

/-- Explicit formula for `feasibilityPhi` at $m + 1$ when $m + 2 < n$ (`\eqref{varphi}`). -/
theorem feasibilityPhi_succ_of_lt {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (m : ℕ) (hm2 : m + 2 < n) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ =
      k ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ *
          ‖feasibilityDelta p vBar0 vBar ⟨m + 1, Nat.lt_of_succ_lt hm2⟩‖ +
        dBar ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ +
        gUpper ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ * p ⟨m + 2, hm2⟩ +
        gUpper ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ * vBar ⟨m + 1, Nat.lt_of_succ_lt hm2⟩ +
        feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0
          ⟨m, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm2)⟩ := by
  simp [feasibilityPhi, feasibilityRate, feasibilityPairAux, hm2]

/-- Explicit formula for `feasibilityPhi` at the last index $m + 1 = n - 1$ (`\eqref{varphin}`). -/
theorem feasibilityPhi_succ_of_eq {n : ℕ} (k dBar gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) (m : ℕ) (hm1 : m + 1 < n) (heq : ¬ m + 2 < n) :
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨m + 1, hm1⟩ =
      k ⟨m + 1, hm1⟩ * ‖feasibilityDelta p vBar0 vBar ⟨m + 1, hm1⟩‖ + dBar ⟨m + 1, hm1⟩ +
        gUpper ⟨m + 1, hm1⟩ * vBar ⟨m + 1, hm1⟩ +
        feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  simp [feasibilityPhi, feasibilityRate, feasibilityPairAux, heq]

/-- Feasibility condition `\eqref{cond}` for prescribed performance and input constraints:
$\varphi_i < (\bar{g}_i + \underline{g}_i)\bar{v}_i + \mu_i(q_i - p_i)$ for all $i$. -/
def IsFeasibleDesign {n : ℕ} (k dBar gLower gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) : Prop :=
  ∀ i : Fin n,
    feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i <
      (gUpper i + gLower i) * vBar i + μ i * (q i - p i)

/-- Unfolding lemma for `IsFeasibleDesign`. -/
@[simp]
theorem isFeasibleDesign_iff {n : ℕ} (k dBar gLower gUpper p q μ vBar c : Fin n → ℝ)
    (vBar0 r0 : ℝ) :
    IsFeasibleDesign k dBar gLower gUpper p q μ vBar c vBar0 r0 ↔
      ∀ i : Fin n,
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i <
          (gUpper i + gLower i) * vBar i + μ i * (q i - p i) := Iff.rfl

/-- Initial condition `\eqref{trivcond}`: $|z_i(0)| < \psi_i(0) = p_i$ for all $i$. -/
def IsInitiallyWithinBounds {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, |backstepError p q μ vBar c yd ξ i 0| < perfFun (p i) (q i) (μ i) 0

/-- Unfolding lemma for `IsInitiallyWithinBounds`. -/
theorem isInitiallyWithinBounds_iff {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) :
    IsInitiallyWithinBounds p q μ vBar c yd ξ ↔
      ∀ i : Fin n, |backstepError p q μ vBar c yd ξ i 0| < perfFun (p i) (q i) (μ i) 0 := Iff.rfl

/-- Equivalence between `IsInitiallyWithinBounds` and $|z_i(0)| < p_i$ (`\eqref{trivcond}`). -/
@[simp]
theorem isInitiallyWithinBounds_iff_lt_p {n : ℕ} (p q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ)
    (ξ : ℝ → Fin n → ℝ) :
    IsInitiallyWithinBounds p q μ vBar c yd ξ ↔
      ∀ i : Fin n, |backstepError p q μ vBar c yd ξ i 0| < p i := by simp [IsInitiallyWithinBounds]

/-! ### Parametrized initial performance bounds (`main.tex:125, 159, 606-616`) -/

/-- Auxiliary mutual recursion computing $(p_m, \upsilon_m(0))$ for $m < n$ under the
initial-state parametrization $p_i = |z_i(0)| + \Delta_i$ (`main.tex:606-616`). -/
noncomputable def parametrizedPairAux {n : ℕ} (vBar c : Fin n → ℝ) (yd0 : ℝ)
    (x0 Δ : Fin n → ℝ) : (m : ℕ) → m < n → ℝ × ℝ
  | 0, hm =>
    let i : Fin n := ⟨0, hm⟩; let z0 := x0 i - yd0; let p0 := |z0| + Δ i
    (p0, approxFreeCtrl (vBar i) (c i) (auxError z0 p0))
  | m + 1, hm =>
    let uPrev := (parametrizedPairAux vBar c yd0 x0 Δ m (Nat.lt_of_succ_lt hm)).2
    let i : Fin n := ⟨m + 1, hm⟩; let zm := x0 i - uPrev; let pm := |zm| + Δ i
    (pm, approxFreeCtrl (vBar i) (c i) (auxError zm pm))

/-- Parametrized initial performance bound $p_i = |z_i(0)| + \Delta_i$ as a function of the
initial state $x_0 = \xi(0)$, reference value $y_d(0)$, and transient margins $\Delta_i$
(`main.tex:606-616`). -/
noncomputable def parametrizedP {n : ℕ} (vBar c : Fin n → ℝ) (yd0 : ℝ)
    (x0 Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (parametrizedPairAux vBar c yd0 x0 Δ i.1 i.2).1

private theorem parametrizedPairAux_spec {n : ℕ}
    (q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ) (x0 Δ : Fin n → ℝ)
    (ξ : ℝ → Fin n → ℝ) (hξ0 : ξ 0 = x0) (m : ℕ) (hm : m < n) :
    (parametrizedPairAux vBar c (yd 0) x0 Δ m hm).1 =
        |backstepError (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ ⟨m, hm⟩ 0| +
          Δ ⟨m, hm⟩ ∧
      (parametrizedPairAux vBar c (yd 0) x0 Δ m hm).2 =
        virtualInput (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ ⟨m, hm⟩ 0 := by
  induction m with
  | zero =>
    have hz : backstepError (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ ⟨0, hm⟩ 0 =
        x0 ⟨0, hm⟩ - yd 0 := by rw [backstepError_zero, congr_fun hξ0 ⟨0, hm⟩]
    exact ⟨by simp only [parametrizedPairAux, hz], by rw [virtualInput_eq, perfFun_zero, hz]; rfl⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hz : backstepError (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ ⟨m + 1, hm⟩ 0 =
        x0 ⟨m + 1, hm⟩ - (parametrizedPairAux vBar c (yd 0) x0 Δ m hm').2 := by
      rw [backstepError_succ, congr_fun hξ0 ⟨m + 1, hm⟩, (ih hm').2]
    exact ⟨by simp only [parametrizedPairAux, hz], by rw [virtualInput_eq, perfFun_zero, hz]; rfl⟩

/-- Under $\xi(0) = x_0$, `parametrizedP` satisfies $p_i = |z_i(0)| + \Delta_i$ for all $i$
(`main.tex:606-616`). -/
theorem parametrizedP_eq_abs_backstepError_add {n : ℕ}
    (q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ) (x0 Δ : Fin n → ℝ)
    (ξ : ℝ → Fin n → ℝ) (hξ0 : ξ 0 = x0) (i : Fin n) :
    parametrizedP vBar c (yd 0) x0 Δ i =
      |backstepError (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ i 0| + Δ i :=
  (parametrizedPairAux_spec q μ vBar c yd x0 Δ ξ hξ0 i.1 i.2).1

/-- If $q_i \le \Delta_i$ for all $i$, then $q_i \le p_i$ holds for the parametrized initial
bounds $p_i = |z_i(0)| + \Delta_i$. -/
theorem q_le_parametrizedP {n : ℕ}
    (vBar c : Fin n → ℝ) (yd0 : ℝ) (x0 Δ q : Fin n → ℝ)
    (hqΔ : ∀ i : Fin n, q i ≤ Δ i) (i : Fin n) :
    q i ≤ parametrizedP vBar c yd0 x0 Δ i := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    have h1 := hqΔ ⟨0, hm⟩; have h2 : 0 ≤ |x0 ⟨0, hm⟩ - yd0| := abs_nonneg _
    simp only [parametrizedP, parametrizedPairAux]; linarith
  | succ m =>
    have h1 := hqΔ ⟨m + 1, hm⟩
    have h2 : 0 ≤ |x0 ⟨m + 1, hm⟩ -
      (parametrizedPairAux vBar c yd0 x0 Δ m (Nat.lt_of_succ_lt hm)).2| := abs_nonneg _
    simp only [parametrizedP, parametrizedPairAux]; linarith

/-- Under $\xi(0) = x_0$ and $\Delta_i > 0$ for all $i$, the parametrized performance bounds
$p_i = |z_i(0)| + \Delta_i$ satisfy the initial condition `\eqref{trivcond}` (`main.tex:606`). -/
theorem isInitiallyWithinBounds_of_parametrizedP {n : ℕ}
    (q μ vBar c : Fin n → ℝ) (yd : ℝ → ℝ) (x0 Δ : Fin n → ℝ)
    (ξ : ℝ → Fin n → ℝ) (hξ0 : ξ 0 = x0) (hΔ : ∀ i : Fin n, 0 < Δ i) :
    IsInitiallyWithinBounds (parametrizedP vBar c (yd 0) x0 Δ) q μ vBar c yd ξ := by
  rw [isInitiallyWithinBounds_iff_lt_p]; intro i
  rw [parametrizedP_eq_abs_backstepError_add q μ vBar c yd x0 Δ ξ hξ0 i]; linarith [hΔ i]

/-! ### Closed-loop error dynamics (`\eqref{erd}`–`\eqref{ernd}`) -/

/-- Recursive closed-loop derivative values $\dot{z}_i(t)$ and $\dot{\upsilon}_i(t)$ for $m < n$. -/
noncomputable def closedLoopDerivPair {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) (t : ℝ) : (m : ℕ) → m < n → ℝ × ℝ
  | 0, hm =>
    let i : Fin n := ⟨0, hm⟩
    let dz := f i (prefixVec (ξ t) i) +
      g i (prefixVec (ξ t) i) *
        (if h : 1 < n then ξ t ⟨1, h⟩ else virtualInput p q μ vBar c yd ξ i t) + d i t - yd' t
    let ψ := perfFun (p i) (q i) (μ i) t
    let dψ := -μ i * (p i - q i) * Real.exp (-μ i * t)
    let θ := auxError (backstepError p q μ vBar c yd ξ i t) ψ
    let dθ := (dz * ψ - backstepError p q μ vBar c yd ξ i t * dψ) / ψ ^ 2
    (dz, ctrlGain (vBar i) (c i) θ * dθ)
  | m + 1, hm =>
    let duPrev := (closedLoopDerivPair f g d p q μ vBar c yd yd' ξ t m (Nat.lt_of_succ_lt hm)).2
    let i : Fin n := ⟨m + 1, hm⟩
    let dz := f i (prefixVec (ξ t) i) +
      g i (prefixVec (ξ t) i) *
        (if h : m + 2 < n then ξ t ⟨m + 2, h⟩ else virtualInput p q μ vBar c yd ξ i t) +
      d i t - duPrev
    let ψ := perfFun (p i) (q i) (μ i) t
    let dψ := -μ i * (p i - q i) * Real.exp (-μ i * t)
    let θ := auxError (backstepError p q μ vBar c yd ξ i t) ψ
    let dθ := (dz * ψ - backstepError p q μ vBar c yd ξ i t * dψ) / ψ ^ 2
    (dz, ctrlGain (vBar i) (c i) θ * dθ)

/-- Exact derivative formula $\dot{\upsilon}_i(t) = \phi_i(\theta_i(t)) \dot{\theta}_i(t)$
(`\eqref{inpd}`). -/
noncomputable def virtualInputDeriv {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (closedLoopDerivPair f g d p q μ vBar c yd yd' ξ t i.1 i.2).2

/-- Exact derivative formula $\dot{z}_i(t)$ (`\eqref{erd}`–`\eqref{ernd}`). -/
noncomputable def backstepErrorDeriv {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (closedLoopDerivPair f g d p q μ vBar c yd yd' ξ t i.1 i.2).1

private theorem hasDerivWithinAt_virtualInput_of_backstepError {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {p q μ vBar c : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hc : ∀ i : Fin n, c i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (idx : Fin n)
    (hθ : auxError (backstepError p q μ vBar c yd ξ idx t) (perfFun (p idx) (q idx) (μ idx) t) ∈
      openUnitInterval)
    (hdz : HasDerivWithinAt (backstepError p q μ vBar c yd ξ idx)
      (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ idx t) (Set.Ici 0) t) :
    HasDerivWithinAt (virtualInput p q μ vBar c yd ξ idx)
      (virtualInputDeriv f g d p q μ vBar c yd yd' ξ idx t) (Set.Ici 0) t := by
  have hdθ := hdz.div (hasDerivAt_perfFun (p idx) (q idx) (μ idx) t).hasDerivWithinAt
    (perfFun_pos (hq0 idx) (hq idx) (hμ idx) ht).ne'
  rw [show virtualInput p q μ vBar c yd ξ idx = approxFreeCtrl (vBar idx) (c idx) ∘
      fun s ↦ auxError (backstepError p q μ vBar c yd ξ idx s) (perfFun (p idx) (q idx) (μ idx) s)
    from funext fun s ↦ virtualInput_eq p q μ vBar c yd ξ idx s]
  rcases idx with ⟨m, hm⟩
  cases m <;>
    exact (hasDerivAt_approxFreeCtrl (vBar := vBar _) (hc _) hθ).comp_hasDerivWithinAt t hdθ

private theorem hasDerivAt_virtualInput_of_backstepError {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {p q μ vBar c : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hc : ∀ i : Fin n, c i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (idx : Fin n)
    (hθ : auxError (backstepError p q μ vBar c yd ξ idx t) (perfFun (p idx) (q idx) (μ idx) t) ∈
      openUnitInterval)
    (hdz : HasDerivAt (backstepError p q μ vBar c yd ξ idx)
      (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ idx t) t) :
    HasDerivAt (virtualInput p q μ vBar c yd ξ idx)
      (virtualInputDeriv f g d p q μ vBar c yd yd' ξ idx t) t := by
  have hdθ := hasDerivAt_auxError hdz (hasDerivAt_perfFun (p idx) (q idx) (μ idx) t)
    (perfFun_pos (hq0 idx) (hq idx) (hμ idx) ht).ne'
  rw [show virtualInput p q μ vBar c yd ξ idx = approxFreeCtrl (vBar idx) (c idx) ∘
      fun s ↦ auxError (backstepError p q μ vBar c yd ξ idx s) (perfFun (p idx) (q idx) (μ idx) s)
    from funext fun s ↦ virtualInput_eq p q μ vBar c yd ξ idx s]
  rcases idx with ⟨m, hm⟩
  cases m <;>
    exact (hasDerivAt_approxFreeCtrl (vBar := vBar _) (hc _) hθ).comp t hdθ

private theorem hsol_within_apply {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {p q μ vBar c : Fin n → ℝ}
    {yd : ℝ → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hsol : ∀ h0 : 0 < n, IsPureFeedbackSolution f g d
      (virtualInput p q μ vBar c yd ξ ⟨n - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩) ξ)
    {t : ℝ} (ht : 0 ≤ t) (idx : Fin n) :
    HasDerivWithinAt (fun s ↦ ξ s idx)
      (f idx (prefixVec (ξ t) idx) + g idx (prefixVec (ξ t) idx) *
        (if h : idx.1 + 1 < n then ξ t ⟨idx.1 + 1, h⟩ else virtualInput p q μ vBar c yd ξ idx t) +
        d idx t) (Set.Ici 0) t := by
  have hs := hsol (Nat.zero_lt_of_lt idx.2) idx t ht
  split_ifs at hs ⊢ with h1
  · exact hs
  · have hid : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt idx.2) Nat.zero_lt_one⟩ : Fin n) = idx :=
      Fin.ext (by dsimp only; omega)
    rwa [hid] at hs

private theorem hsol_at_apply {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {p q μ vBar c : Fin n → ℝ}
    {yd : ℝ → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hsol : ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
      HasDerivAt (fun s ↦ ξ s i)
        (f i (prefixVec (ξ t) i) + g i (prefixVec (ξ t) i) *
          (if h : i.1 + 1 < n then ξ t ⟨i.1 + 1, h⟩
           else virtualInput p q μ vBar c yd ξ
             ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.zero_lt_one⟩ t) + d i t) t)
    {t : ℝ} (ht : 0 ≤ t) (idx : Fin n) :
    HasDerivAt (fun s ↦ ξ s idx)
      (f idx (prefixVec (ξ t) idx) + g idx (prefixVec (ξ t) idx) *
        (if h : idx.1 + 1 < n then ξ t ⟨idx.1 + 1, h⟩ else virtualInput p q μ vBar c yd ξ idx t) +
        d idx t) t := by
  have hs := hsol idx t ht
  split_ifs at hs ⊢ with h1
  · exact hs
  · have hid : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt idx.2) Nat.zero_lt_one⟩ : Fin n) = idx :=
      Fin.ext (by dsimp only; omega)
    rwa [hid] at hs

/-- Joint inductive proof that `backstepError` and `virtualInput` have right-derivatives
`backstepErrorDeriv` and `virtualInputDeriv` on $[0, \infty)$ at $t \ge 0$ when
$\theta_j(t) \in (-1, 1)$ and $0 < q_j \le p_j$, $\mu_j > 0$, $c_j \ne 0$ for all $j \le i$. -/
theorem hasDerivWithinAt_backstepError_and_virtualInput {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ)
    (hsol : ∀ h0 : 0 < n, IsPureFeedbackSolution f g d
      (virtualInput p q μ vBar c yd ξ ⟨n - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩) ξ)
    (hyd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt yd (yd' t) (Set.Ici 0) t)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hc : ∀ i : Fin n, c i ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin n)
    (hθ : ∀ j : Fin n, j.1 ≤ i.1 →
      auxError (backstepError p q μ vBar c yd ξ j t) (perfFun (p j) (q j) (μ j) t) ∈
        openUnitInterval) :
    HasDerivWithinAt (backstepError p q μ vBar c yd ξ i)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t) (Set.Ici 0) t ∧
      HasDerivWithinAt (virtualInput p q μ vBar c yd ξ i)
        (virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t) (Set.Ici 0) t := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have hdz : HasDerivWithinAt (backstepError p q μ vBar c yd ξ ⟨0, hm⟩)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, hm⟩ t) (Set.Ici 0) t := by
      rw [show backstepError p q μ vBar c yd ξ ⟨0, hm⟩ = fun s ↦ ξ s ⟨0, hm⟩ - yd s from
        funext fun s ↦ backstepError_zero p q μ vBar c yd ξ hm s]
      exact (hsol_within_apply hsol ht ⟨0, hm⟩).sub (hyd t ht)
    exact ⟨hdz, hasDerivWithinAt_virtualInput_of_backstepError hq0 hq hμ hc ht ⟨0, hm⟩
      (hθ ⟨0, hm⟩ (Nat.le_refl 0)) hdz⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have ih' := ih hm' (fun j hj ↦ hθ j (Nat.le_succ_of_le hj))
    have hdz : HasDerivWithinAt (backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m + 1, hm⟩ t) (Set.Ici 0) t := by
      rw [show backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ =
          fun s ↦ ξ s ⟨m + 1, hm⟩ - virtualInput p q μ vBar c yd ξ ⟨m, hm'⟩ s from
        funext fun s ↦ backstepError_succ p q μ vBar c yd ξ m hm s]
      exact (hsol_within_apply hsol ht ⟨m + 1, hm⟩).sub ih'.2
    exact ⟨hdz, hasDerivWithinAt_virtualInput_of_backstepError hq0 hq hμ hc ht ⟨m + 1, hm⟩
      (hθ ⟨m + 1, hm⟩ (Nat.le_refl (m + 1))) hdz⟩

/-- Joint inductive proof that `backstepError` and `virtualInput` have two-sided derivatives
`backstepErrorDeriv` and `virtualInputDeriv` at $t \ge 0$ when $\theta_j(t) \in (-1, 1)$
and $0 < q_j \le p_j$, $\mu_j > 0$, $c_j \ne 0$ for all $j \le i$. -/
theorem hasDerivAt_backstepError_and_virtualInput {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ)
    (hsol : ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
      HasDerivAt (fun s ↦ ξ s i)
        (f i (prefixVec (ξ t) i) +
          g i (prefixVec (ξ t) i) *
            (if h : i.1 + 1 < n then ξ t ⟨i.1 + 1, h⟩
             else virtualInput p q μ vBar c yd ξ
               ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.zero_lt_one⟩ t) +
          d i t) t)
    (hyd : ∀ t : ℝ, 0 ≤ t → HasDerivAt yd (yd' t) t)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hc : ∀ i : Fin n, c i ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin n)
    (hθ : ∀ j : Fin n, j.1 ≤ i.1 →
      auxError (backstepError p q μ vBar c yd ξ j t) (perfFun (p j) (q j) (μ j) t) ∈
        openUnitInterval) :
    HasDerivAt (backstepError p q μ vBar c yd ξ i)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t) t ∧
      HasDerivAt (virtualInput p q μ vBar c yd ξ i)
        (virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t) t := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have hdz : HasDerivAt (backstepError p q μ vBar c yd ξ ⟨0, hm⟩)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, hm⟩ t) t := by
      rw [show backstepError p q μ vBar c yd ξ ⟨0, hm⟩ = fun s ↦ ξ s ⟨0, hm⟩ - yd s from
        funext fun s ↦ backstepError_zero p q μ vBar c yd ξ hm s]
      exact (hsol_at_apply hsol ht ⟨0, hm⟩).sub (hyd t ht)
    exact ⟨hdz, hasDerivAt_virtualInput_of_backstepError hq0 hq hμ hc ht ⟨0, hm⟩
      (hθ ⟨0, hm⟩ (Nat.le_refl 0)) hdz⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have ih' := ih hm' (fun j hj ↦ hθ j (Nat.le_succ_of_le hj))
    have hdz : HasDerivAt (backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩)
        (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m + 1, hm⟩ t) t := by
      rw [show backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ =
          fun s ↦ ξ s ⟨m + 1, hm⟩ - virtualInput p q μ vBar c yd ξ ⟨m, hm'⟩ s from
        funext fun s ↦ backstepError_succ p q μ vBar c yd ξ m hm s]
      exact (hsol_at_apply hsol ht ⟨m + 1, hm⟩).sub ih'.2
    exact ⟨hdz, hasDerivAt_virtualInput_of_backstepError hq0 hq hμ hc ht ⟨m + 1, hm⟩
      (hθ ⟨m + 1, hm⟩ (Nat.le_refl (m + 1))) hdz⟩

/-- Closed-loop error derivative identity `\eqref{erd}` for $i + 1 < n$:
$\dot{z}_i = f_i(\bar{\xi}_i) + g_i(\bar{\xi}_i) z_{i+1} +
g_i(\bar{\xi}_i) \upsilon_i + d_i - \dot{\upsilon}_{i-1}$. -/
theorem backstepErrorDeriv_of_lt {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ)
    (m : ℕ) (hm1 : m + 1 < n) (t : ℝ) :
    backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m, Nat.lt_of_succ_lt hm1⟩ t =
      f ⟨m, Nat.lt_of_succ_lt hm1⟩ (prefixVec (ξ t) ⟨m, Nat.lt_of_succ_lt hm1⟩) +
        g ⟨m, Nat.lt_of_succ_lt hm1⟩ (prefixVec (ξ t) ⟨m, Nat.lt_of_succ_lt hm1⟩) *
          backstepError p q μ vBar c yd ξ ⟨m + 1, hm1⟩ t +
        g ⟨m, Nat.lt_of_succ_lt hm1⟩ (prefixVec (ξ t) ⟨m, Nat.lt_of_succ_lt hm1⟩) *
          virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm1⟩ t +
        d ⟨m, Nat.lt_of_succ_lt hm1⟩ t -
        if m = 0 then yd' t
        else virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m - 1, by omega⟩ t := by
  have hstate := state_succ_eq_backstepError_add_virtualInput p q μ vBar c yd ξ m hm1 t
  cases m with
  | zero =>
    simp only [backstepErrorDeriv, closedLoopDerivPair, hm1, ↓reduceDIte, ↓reduceIte, hstate]; ring
  | succ m =>
    simp only [backstepErrorDeriv, virtualInputDeriv, closedLoopDerivPair, hm1, ↓reduceDIte,
      ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, hstate]; ring

/-- Closed-loop error derivative identity `\eqref{ernd}` for the last index $m = n - 1$:
$\dot{z}_n = f_n(\bar{\xi}_n) + g_n(\bar{\xi}_n) \upsilon_n + d_n - \dot{\upsilon}_{n-1}$. -/
theorem backstepErrorDeriv_last {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ)
    (m : ℕ) (hm : m < n) (heq : ¬ m + 1 < n) (t : ℝ) :
    backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm⟩ t =
      f ⟨m, hm⟩ (prefixVec (ξ t) ⟨m, hm⟩) +
        g ⟨m, hm⟩ (prefixVec (ξ t) ⟨m, hm⟩) * virtualInput p q μ vBar c yd ξ ⟨m, hm⟩ t +
        d ⟨m, hm⟩ t -
        if m = 0 then yd' t
        else virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m - 1, by omega⟩ t := by
  cases m with
  | zero => simp only [backstepErrorDeriv, closedLoopDerivPair, heq, ↓reduceDIte, ↓reduceIte]
  | succ m =>
    simp only [backstepErrorDeriv, virtualInputDeriv, closedLoopDerivPair, heq, ↓reduceDIte,
      ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]

/-- Relationship between `virtualInputDeriv` and `backstepErrorDeriv` via `\eqref{inpd}`
and `\eqref{newtheta}`. -/
theorem virtualInputDeriv_eq {n : ℕ}
    (f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
    (d : Fin n → ℝ → ℝ) (p q μ vBar c : Fin n → ℝ)
    (yd yd' : ℝ → ℝ) (ξ : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hψ0 : perfFun (p i) (q i) (μ i) t ≠ 0) :
    virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t =
      ctrlGain (vBar i) (c i)
          (auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)) *
        ((backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
            auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
              deriv (perfFun (p i) (q i) (μ i)) t) /
          perfFun (p i) (q i) (μ i) t) := by
  rcases i with ⟨m, hm⟩
  cases m <;>
    · simp only [virtualInputDeriv, backstepErrorDeriv, closedLoopDerivPair, deriv_perfFun_eq]
      congr 1; exact auxError_deriv_rewrite hψ0

end Papers.arxiv_2304_11198
