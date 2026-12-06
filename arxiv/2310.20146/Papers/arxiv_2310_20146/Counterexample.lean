module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Bilinear Counterexample for Ergodic Function-Value Convergence of OGAProx

This module formalizes Section 2 of Hui Ouyang, *A Note on the Convergence of the OGAProx*
(`arXiv:2310.20146v1`), in Lean with standard Lean axioms. On the two-dimensional bilinear
saddle-point problem `f(x, y) = x * y`, `(0, 0)` is the unique saddle point and the minimax gap
`f(x̂_k, 0) - f(0, ŷ_k)` vanishes identically along every ergodic trajectory, yet adaptive positive
step sizes satisfying the Optimistic Gradient Ascent-Proximal Point Algorithm (OGAProx) recursion
can keep `(x^k, y^k)` and `(x̂_k, ŷ_k)` strictly bounded away from zero so that `f(x̂_k, ŷ_k)` fails
to converge to `f(0, 0) = 0`.

## Main declarations

* `Papers.arxiv_2310_20146.bilinearObj`: the scalar bilinear objective `f(x, y) = x * y`.
* `Papers.arxiv_2310_20146.isSaddlePointOn_bilinearObj_iff` and
  `Papers.arxiv_2310_20146.bilinearObj_minimax_gap_zero`: uniqueness of the saddle point `(0, 0)`
  and vanishing of the minimax gap `f(x, 0) - f(0, y) = 0 = f(0, 0)`.
* `Papers.arxiv_2310_20146.proximalMap_zero_ereal` and
  `Papers.arxiv_2310_20146.proximalMap_bilinearObj_fst`: closed-form Hilbert proximal operators
  `prox_{σ · 0}(z) = z` and `prox_{τ f(·, y^{k+1})}(x^k) = x^k - τ * y^{k+1}`.
* `Papers.arxiv_2310_20146.bilinearOGAProxIter`,
  `Papers.arxiv_2310_20146.bilinearOGAProxIter_succ_eq_proximalMap`, and
  `Papers.arxiv_2310_20146.bilinearOGAProxIter_succ_eq_sum`: the OGAProx iterate sequence on
  `f(x, y) = x * y`, its proximal-operator realization, and its cumulative-sum formulas.
* `Papers.arxiv_2310_20146.scalarErgodicAvg`, `Papers.arxiv_2310_20146.bilinearErgodicX`, and
  `Papers.arxiv_2310_20146.bilinearErgodicY`: weighted ergodic averages and their uniform-weight
  specialization for constant `t_k ≡ t_0 > 0`.
* `Papers.arxiv_2310_20146.example_counterexample_ii_formula`,
  `Papers.arxiv_2310_20146.bilinearOGAProxIter_isBounded_of_mul_lt_one`, and
  `Papers.arxiv_2310_20146.example_counterexample_ii_repaired`: exact closed-form identity for
  `f(x̂_k, ŷ_k)` under constant parameters `θ_k ≡ 1`, `t_k ≡ 1`, Lyapunov boundedness under
  `τ * σ < 1`, and `O(1 / k^2)` convergence `f(x̂_k, ŷ_k) → f(0, 0)`.
* `Papers.arxiv_2310_20146.errata_example_counterexample_ii_formula_ne` and
  `Papers.arxiv_2310_20146.errata_example_counterexample_ii_not_tendsto_of_large_steps`:
  counterexamples documenting the two statement discrepancies in the constant-parameter clause of
  Section 2.
* `Papers.arxiv_2310_20146.counterexampleAssump2Tau`,
  `Papers.arxiv_2310_20146.example_counterexample_assump2_iter_gt`,
  `Papers.arxiv_2310_20146.example_counterexample_assump2_ergodic_gt`, and
  `Papers.arxiv_2310_20146.example_counterexample_assump2_not_tendsto`: the adaptive positive
  step-size schedule for `ε ∈ (0, 6 / (2 * π^2))` under which `x^k > 1 / 2`,
  `y^k > 1 - ε^2 > 0`, and `f(x̂_k, ŷ_k) > (1 - ε^2) / 2 > 0` does not converge to `f(0, 0)`.

## Source correspondence

Read against `fconvergence.tex` (`arXiv:2310.20146v1`):

* Section 2 and Eq. (2.1) (lines 316–336):
  `bilinearObj`, `isSaddlePointOn_bilinearObj_iff`, `isSaddlePointOn_bilinearObj_zero`,
  `bilinearObj_minimax_gap_zero`.
* Eqs. (2.2)–(2.3) (lines 344–367):
  `moreauYosidaResolvent_zero_ereal`, `proximalMap_zero_ereal`,
  `moreauYosidaResolvent_bilinearObj_fst`, `proximalMap_bilinearObj_fst`,
  `bilinearPrev`, `bilinearOGAProxIter`, `bilinearOGAProxIter_succ_eq_proximalMap`.
* Eqs. (2.4)–(2.5) (lines 370–386, 403–412):
  `bilinearOGAProxIter_snd_succ_eq_sum`, `bilinearOGAProxIter_fst_succ_eq_sum`,
  `bilinearOGAProxIter_succ_eq_sum`, `scalarErgodicAvg`, `scalarErgodicAvg_const`,
  `bilinearErgodicX`, `bilinearErgodicY`.
* Example 2.1(i) (lines 415–421, 458):
  `example_counterexample_minimax_gap_eq_zero`, `example_counterexample_minimax_gap_tendsto`.
* Example 2.1(ii) and Eq. (2.8b)
  (lines 422–430, 460–505):
  `bilinearOGAProxIter_sum_fst_const`, `bilinearOGAProxIter_sum_snd_const`,
  `example_counterexample_ii_formula`, `bilinearOGAProxIter_isBounded_of_mul_lt_one`,
  `example_counterexample_ii_repaired`, `errata_example_counterexample_ii_formula_ne`,
  `errata_example_counterexample_ii_not_tendsto_of_large_steps`.
* Example 2.1(iii) and Example 2.1(iii)(b)
  (lines 431–454, 506–566):
  `counterexampleAssump2Tau`, `counterexampleAssump2Tau_eq`, `counterexampleAssump2Tau_pos`,
  `example_counterexample_assump2_iter_gt`, `example_counterexample_assump2_ergodic_gt`,
  `example_counterexample_assump2_not_tendsto`.

## Formalization notes

In Example 2.1(ii) (lines 422–430 and 492–501 of `arXiv:2310.20146v1`):

1. When substituting `\sum_{i=0}^{k-1} y^{i+1} = \frac{1}{\tau}(x^0 - x^{k+1}) - y^{k+1}` from
   Eq. (2.8b) into `\hat{y}_k`, line 493 writes `x^k` in place of `x^{k+1}` while still
   subtracting `y^{k+1}`, producing the factor `x^0 - x^k - \tau y^{k+1}` instead of the true value
   `x^0 - x^k = x^0 - x^{k+1} - \tau y^{k+1}`. For `(x^0, y^0) = (1, 1)`, `\tau = \sigma = 1 / 4`,
   `\theta_k \equiv 1`, `t_k \equiv 1`, and `k = 1`, `f(\hat{x}_1, \hat{y}_1) = 55 / 64` whereas
   the printed expression evaluates to `-33 / 512`
   (`errata_example_counterexample_ii_formula_ne`).
2. Lines 422–430 state `f(\hat{x}_k, \hat{y}_k) \to f(x^*, y^*)` for arbitrary positive constant
   step sizes `\tau, \sigma \in \mathbf{R}_{++}`, citing Boț–Csetnek–Sedlmayer (2022) on line 461
   for iterate boundedness without recording its step-size condition `\tau \sigma < 1` (since
   `L_{yx} = 1` and `L_{yy} = 0`). For `\tau = \sigma = 2`, `(x^k, y^k)` grows exponentially and
   `f(\hat{x}_k, \hat{y}_k) \le -4` for all `k \ge 1`, so `f(\hat{x}_k, \hat{y}_k)` does not
   converge to `0` (`errata_example_counterexample_ii_not_tendsto_of_large_steps`). Under
   `\tau \sigma < 1`, boundedness and `O(1 / k^2)` convergence hold
   (`example_counterexample_ii_repaired`).
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_20146

/-! ### Bilinear objective and unique saddle point -/

/-- The scalar bilinear saddle-point objective `f(x, y) = x * y` on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def bilinearObj (x y : ℝ) : ℝ := x * y

/-- Defining equation for `bilinearObj`. -/
theorem bilinearObj_def (x y : ℝ) : bilinearObj x y = x * y := rfl

@[simp, grind =]
theorem bilinearObj_apply (x y : ℝ) : bilinearObj x y = x * y := rfl

/-- A pair `(xStar, yStar) ∈ ℝ × ℝ` is a global saddle point of `bilinearObj` if and only if
`xStar = 0` and `yStar = 0`. -/
theorem isSaddlePointOn_bilinearObj_iff (xStar yStar : ℝ) :
    IsSaddlePointOn univ univ bilinearObj xStar yStar ↔ xStar = 0 ∧ yStar = 0 := by
  constructor
  · intro h
    have hx : xStar * xStar ≤ 0 * yStar := h 0 (mem_univ _) xStar (mem_univ _)
    have hy : xStar * 0 ≤ (-yStar) * yStar := h (-yStar) (mem_univ _) 0 (mem_univ _)
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ x _ y _
    simp

/-- The origin `(0, 0)` is a global saddle point of `bilinearObj`. -/
theorem isSaddlePointOn_bilinearObj_zero :
    IsSaddlePointOn univ univ bilinearObj 0 0 :=
  (isSaddlePointOn_bilinearObj_iff 0 0).2 ⟨rfl, rfl⟩

/-- At the saddle point `(0, 0)`, the minimax gap `bilinearObj x 0 - bilinearObj 0 y` vanishes
identically for all `(x, y) ∈ ℝ × ℝ` and equals `bilinearObj 0 0 = 0`. -/
theorem bilinearObj_minimax_gap_zero (x y : ℝ) :
    bilinearObj x 0 - bilinearObj 0 y = 0 ∧ bilinearObj 0 0 = 0 := by
  simp

/-! ### Proximal operators for the scalar bilinear saddle-point problem -/

private lemma moreauYosidaResolvent_zero_ereal_nnreal {σ : ℝ≥0} (hσ : 0 < σ) (z : ℝ) :
    TauCeti.moreauYosidaResolvent (0 : ℝ → EReal) σ z = {z} := by
  have hσ_real : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.2 hσ
  ext y
  rw [TauCeti.mem_moreauYosidaResolvent_iff, mem_singleton_iff]
  simp only [ne_eq, edist_ne_top, not_false_eq_true, Pi.zero_apply, zero_add, forall_const,
    true_and, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, EReal.coe_le_coe_iff,
    Real.dist_eq, sq_abs]
  constructor
  · intro hy
    have h0 := hy z
    rw [sub_self, zero_pow two_ne_zero, zero_div] at h0
    have hsq : (z - y) ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 * (σ : ℝ))
      have hne : 2 * (σ : ℝ) ≠ 0 := by positivity
      rwa [mul_zero, mul_div_cancel₀ _ hne] at hmul
    nlinarith
  · rintro rfl w
    rw [sub_self, zero_pow two_ne_zero, zero_div]
    positivity

/-- For any positive step size `0 < σ`, the Moreau–Yosida resolvent of the identically zero
extended-real functional `0 : ℝ → EReal` at `z` is the singleton `{z}`. -/
theorem moreauYosidaResolvent_zero_ereal {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    TauCeti.moreauYosidaResolvent (0 : ℝ → EReal) ⟨σ, hσ.le⟩ z = {z} :=
  moreauYosidaResolvent_zero_ereal_nnreal (σ := ⟨σ, hσ.le⟩) (NNReal.coe_pos.1 hσ) z

/-- For any positive step size `0 < σ`, the proximal operator of `0 : ℝ → EReal` with parameter
`σ` is the identity map `z ↦ z`. -/
@[simp]
theorem proximalMap_zero_ereal {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    TauCeti.proximalMap (0 : ℝ → EReal) ⟨σ, hσ.le⟩ z = z := by
  let σ' : ℝ≥0 := ⟨σ, hσ.le⟩
  have heq : TauCeti.moreauYosidaResolvent (0 : ℝ → EReal) σ' z = {z} :=
    moreauYosidaResolvent_zero_ereal hσ z
  have hne : (TauCeti.moreauYosidaResolvent (0 : ℝ → EReal) σ' z).Nonempty := by
    rw [heq]
    exact singleton_nonempty z
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [heq, mem_singleton_iff] at hmem

private lemma moreauYosidaResolvent_bilinearObj_fst_nnreal {τ : ℝ≥0} (hτ : 0 < τ)
    (yNext xk : ℝ) :
    TauCeti.moreauYosidaResolvent (fun x : ℝ ↦ ((bilinearObj x yNext : ℝ) : EReal))
      τ xk = {xk - (τ : ℝ) * yNext} := by
  have hτ_real : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hne2τ : 2 * (τ : ℝ) ≠ 0 := by positivity
  have hsq_id (x : ℝ) :
      x * yNext + (xk - x) ^ 2 / (2 * (τ : ℝ)) =
        (xk * yNext - (τ : ℝ) * yNext ^ 2 / 2) +
          (x - (xk - (τ : ℝ) * yNext)) ^ 2 / (2 * (τ : ℝ)) := by
    field_simp
    ring
  ext x
  rw [TauCeti.mem_moreauYosidaResolvent_iff, mem_singleton_iff]
  simp only [ne_eq, edist_ne_top, not_false_eq_true, bilinearObj_apply, forall_const, true_and,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.dist_eq, sq_abs]
  constructor
  · intro hx
    have h0 := hx (xk - (τ : ℝ) * yNext)
    rw [hsq_id x, hsq_id (xk - (τ : ℝ) * yNext), sub_self, zero_pow two_ne_zero, zero_div,
      add_zero] at h0
    have hle : (x - (xk - (τ : ℝ) * yNext)) ^ 2 / (2 * (τ : ℝ)) ≤ 0 := by linarith
    have hsq : (x - (xk - (τ : ℝ) * yNext)) ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
      rwa [mul_zero, mul_div_cancel₀ _ hne2τ] at hmul
    nlinarith
  · rintro rfl z
    rw [hsq_id (xk - (τ : ℝ) * yNext), hsq_id z, sub_self, zero_pow two_ne_zero, zero_div,
      add_zero]
    exact le_add_of_nonneg_right (by positivity)

/-- For any positive step size `0 < τ` and dual point `yNext : ℝ`, the Moreau–Yosida resolvent of
`x ↦ bilinearObj x yNext` at `xk` is the singleton `{xk - τ * yNext}`. -/
theorem moreauYosidaResolvent_bilinearObj_fst {τ : ℝ} (hτ : 0 < τ) (yNext xk : ℝ) :
    TauCeti.moreauYosidaResolvent (fun x : ℝ ↦ ((bilinearObj x yNext : ℝ) : EReal))
      ⟨τ, hτ.le⟩ xk = {xk - τ * yNext} :=
  moreauYosidaResolvent_bilinearObj_fst_nnreal (τ := ⟨τ, hτ.le⟩) (NNReal.coe_pos.1 hτ) yNext xk

/-- For any positive step size `0 < τ` and dual point `yNext : ℝ`, the proximal operator of
`x ↦ bilinearObj x yNext` at `xk` with parameter `τ` evaluates to `xk - τ * yNext`. -/
theorem proximalMap_bilinearObj_fst {τ : ℝ} (hτ : 0 < τ) (yNext xk : ℝ) :
    TauCeti.proximalMap (fun x : ℝ ↦ ((bilinearObj x yNext : ℝ) : EReal)) ⟨τ, hτ.le⟩ xk =
      xk - τ * yNext := by
  let τ' : ℝ≥0 := ⟨τ, hτ.le⟩
  have heq : TauCeti.moreauYosidaResolvent (fun x : ℝ ↦ ((bilinearObj x yNext : ℝ) : EReal))
      τ' xk = {xk - τ * yNext} :=
    moreauYosidaResolvent_bilinearObj_fst hτ yNext xk
  have hne : (TauCeti.moreauYosidaResolvent (fun x : ℝ ↦ ((bilinearObj x yNext : ℝ) : EReal))
      τ' xk).Nonempty := by
    rw [heq]
    exact singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [heq, mem_singleton_iff] at hmem

/-! ### Scalar OGAProx iterates, cumulative sums, and ergodic averages -/

/-- Shifted sequence helper returning `u 0` at index `0` and `u n` at index `n + 1`, encoding the
initial convention `x^{-1} = x^0`. -/
@[expose, nolint defsWithUnderscore]
def bilinearPrev (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n + 1 => u n

/-- Case-split characterization of `bilinearPrev`. -/
theorem bilinearPrev_def (u : ℕ → ℝ) (k : ℕ) :
    bilinearPrev u k = match k with | 0 => u 0 | n + 1 => u n := rfl

@[simp, grind =]
theorem bilinearPrev_zero (u : ℕ → ℝ) : bilinearPrev u 0 = u 0 := rfl

@[simp, grind =]
theorem bilinearPrev_succ (u : ℕ → ℝ) (n : ℕ) : bilinearPrev u (n + 1) = u n := rfl

/-- Three-component state `(x^k, y^k, x^{k-1})` advancing the scalar OGAProx iteration for
`bilinearObj` from `(x^0, y^0) = (x0, y0)` with `(x^{-1}, y^{-1}) = (x^0, y^0)`. -/
@[expose, nolint defsWithUnderscore]
def bilinearOGAProxState (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x0, y0, x0)
  | k + 1 =>
    let s := bilinearOGAProxState x0 y0 σ τ θ k
    let yNext := s.2.1 + σ k * ((1 + θ k) * s.1 - θ k * s.2.2)
    let xNext := s.1 - τ k * yNext
    (xNext, yNext, s.1)

/-- The iterate sequence `(x^k, y^k)` generated by OGAProx on `bilinearObj` starting from
`(x^0, y^0) = (x0, y0)` with convention `(x^{-1}, y^{-1}) = (x^0, y^0)`. -/
@[expose, nolint defsWithUnderscore]
def bilinearOGAProxIter (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) : ℝ × ℝ :=
  let s := bilinearOGAProxState x0 y0 σ τ θ k
  (s.1, s.2.1)

/-- Projection formula for `bilinearOGAProxIter` in terms of `bilinearOGAProxState`. -/
theorem bilinearOGAProxIter_def (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    bilinearOGAProxIter x0 y0 σ τ θ k =
      ((bilinearOGAProxState x0 y0 σ τ θ k).1, (bilinearOGAProxState x0 y0 σ τ θ k).2.1) := rfl

@[simp, grind =]
theorem bilinearOGAProxIter_zero (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) :
    bilinearOGAProxIter x0 y0 σ τ θ 0 = (x0, y0) := rfl

private lemma bilinearOGAProxState_prev (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxState x0 y0 σ τ θ k).2.2 =
      bilinearPrev (fun i ↦ (bilinearOGAProxIter x0 y0 σ τ θ i).1) k := by
  cases k <;> rfl

/-- Dual update recurrence `y^{k+1} = y^k + σ_k * ((1 + θ_k) * x^k - θ_k * x^{k-1})` for
`bilinearOGAProxIter`. -/
theorem bilinearOGAProxIter_succ_snd (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 =
      (bilinearOGAProxIter x0 y0 σ τ θ k).2 +
        σ k * ((1 + θ k) * (bilinearOGAProxIter x0 y0 σ τ θ k).1 -
          θ k * bilinearPrev (fun i ↦ (bilinearOGAProxIter x0 y0 σ τ θ i).1) k) := by
  simp only [bilinearOGAProxIter_def, bilinearOGAProxState, bilinearOGAProxState_prev]

/-- Primal update recurrence `x^{k+1} = x^k - τ_k * y^{k+1}` for `bilinearOGAProxIter`. -/
theorem bilinearOGAProxIter_succ_fst (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).1 =
      (bilinearOGAProxIter x0 y0 σ τ θ k).1 -
        τ k * (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 := rfl

/-- Genuine proximal-operator realization of both OGAProx update steps on `bilinearObj` whenever
the step-size sequences `σ` and `τ` are strictly positive. -/
theorem bilinearOGAProxIter_succ_eq_proximalMap (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 =
        TauCeti.proximalMap (0 : ℝ → EReal) ⟨σ k, (hσ k).le⟩
          ((bilinearOGAProxIter x0 y0 σ τ θ k).2 +
            σ k * ((1 + θ k) * (bilinearOGAProxIter x0 y0 σ τ θ k).1 -
              θ k * bilinearPrev (fun i ↦ (bilinearOGAProxIter x0 y0 σ τ θ i).1) k)) ∧
      (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).1 =
        TauCeti.proximalMap
          (fun x : ℝ ↦ ((bilinearObj x (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 : ℝ) : EReal))
          ⟨τ k, (hτ k).le⟩ (bilinearOGAProxIter x0 y0 σ τ θ k).1 := by
  rw [proximalMap_zero_ereal (hσ k), proximalMap_bilinearObj_fst (hτ k)]
  exact ⟨bilinearOGAProxIter_succ_snd x0 y0 σ τ θ k, bilinearOGAProxIter_succ_fst x0 y0 σ τ θ k⟩

/-- Cumulative-sum representation for the dual iterate `y^{k+1}` of `bilinearOGAProxIter`. -/
theorem bilinearOGAProxIter_snd_succ_eq_sum (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 =
      (bilinearOGAProxIter x0 y0 σ τ θ 0).2 +
        ∑ i ∈ Finset.range (k + 1),
          σ i * ((1 + θ i) * (bilinearOGAProxIter x0 y0 σ τ θ i).1 -
            θ i * bilinearPrev (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).1) i) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, bilinearOGAProxIter_succ_snd]
  | succ n ih =>
    rw [bilinearOGAProxIter_succ_snd x0 y0 σ τ θ (n + 1), ih, Finset.sum_range_succ _ (n + 1),
      add_assoc]

/-- Cumulative-sum representation for the primal iterate `x^{k+1}` of `bilinearOGAProxIter`. -/
theorem bilinearOGAProxIter_fst_succ_eq_sum (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).1 =
      (bilinearOGAProxIter x0 y0 σ τ θ 0).1 -
        ∑ i ∈ Finset.range (k + 1), τ i * (bilinearOGAProxIter x0 y0 σ τ θ (i + 1)).2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, bilinearOGAProxIter_succ_fst]
  | succ n ih =>
    rw [bilinearOGAProxIter_succ_fst x0 y0 σ τ θ (n + 1), ih, Finset.sum_range_succ _ (n + 1)]
    ring

/-- Combined cumulative-sum formulas for `(y^{k+1}, x^{k+1})` along `bilinearOGAProxIter`. -/
theorem bilinearOGAProxIter_succ_eq_sum (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) (k : ℕ) :
    (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 =
        (bilinearOGAProxIter x0 y0 σ τ θ 0).2 +
          ∑ i ∈ Finset.range (k + 1),
            σ i * ((1 + θ i) * (bilinearOGAProxIter x0 y0 σ τ θ i).1 -
              θ i * bilinearPrev (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).1) i) ∧
      (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).1 =
        (bilinearOGAProxIter x0 y0 σ τ θ 0).1 -
          ∑ i ∈ Finset.range (k + 1), τ i * (bilinearOGAProxIter x0 y0 σ τ θ (i + 1)).2 :=
  ⟨bilinearOGAProxIter_snd_succ_eq_sum x0 y0 σ τ θ k,
    bilinearOGAProxIter_fst_succ_eq_sum x0 y0 σ τ θ k⟩

/-- Weighted scalar ergodic average `(∑_{i < k} t_i)⁻¹ * ∑_{j < k} t_j * z_{j+1}`. -/
@[expose, nolint defsWithUnderscore]
def scalarErgodicAvg (t z : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, t i)⁻¹ * ∑ j ∈ Finset.range k, t j * z (j + 1)

/-- Defining formula for `scalarErgodicAvg`. -/
theorem scalarErgodicAvg_def (t z : ℕ → ℝ) (k : ℕ) :
    scalarErgodicAvg t z k =
      (∑ i ∈ Finset.range k, t i)⁻¹ * ∑ j ∈ Finset.range k, t j * z (j + 1) := rfl

@[simp, grind =]
theorem scalarErgodicAvg_apply (t z : ℕ → ℝ) (k : ℕ) :
    scalarErgodicAvg t z k =
      (∑ i ∈ Finset.range k, t i)⁻¹ * ∑ j ∈ Finset.range k, t j * z (j + 1) := rfl

/-- For constant positive weights `t_i ≡ t0 > 0` and `0 < k`, the weighted ergodic average reduces
to the uniform Cesàro mean `k⁻¹ * ∑_{j < k} z_{j+1}`. -/
theorem scalarErgodicAvg_const {t0 : ℝ} (ht0 : 0 < t0) (z : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    scalarErgodicAvg (fun _ ↦ t0) z k = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, z (j + 1) := by
  have ht0_ne : t0 ≠ 0 := ht0.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [scalarErgodicAvg_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Weighted primal ergodic sequence `x̂_k` associated with `bilinearOGAProxIter`. -/
@[expose, nolint defsWithUnderscore]
def bilinearErgodicX (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) : ℝ :=
  scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).1) k

/-- Defining formula for `bilinearErgodicX`. -/
theorem bilinearErgodicX_def (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) :
    bilinearErgodicX x0 y0 σ τ θ t k =
      scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).1) k := rfl

@[simp, grind =]
theorem bilinearErgodicX_apply (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) :
    bilinearErgodicX x0 y0 σ τ θ t k =
      scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).1) k := rfl

/-- Weighted dual ergodic sequence `ŷ_k` associated with `bilinearOGAProxIter`. -/
@[expose, nolint defsWithUnderscore]
def bilinearErgodicY (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) : ℝ :=
  scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).2) k

/-- Defining formula for `bilinearErgodicY`. -/
theorem bilinearErgodicY_def (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) :
    bilinearErgodicY x0 y0 σ τ θ t k =
      scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).2) k := rfl

@[simp, grind =]
theorem bilinearErgodicY_apply (x0 y0 : ℝ) (σ τ θ t : ℕ → ℝ) (k : ℕ) :
    bilinearErgodicY x0 y0 σ τ θ t k =
      scalarErgodicAvg t (fun j ↦ (bilinearOGAProxIter x0 y0 σ τ θ j).2) k := rfl

/-- Uniform-weight simplification for `bilinearErgodicX` and `bilinearErgodicY` when `t_k ≡ t0 > 0`
and `0 < k`. -/
theorem bilinearErgodicXY_const (x0 y0 : ℝ) (σ τ θ : ℕ → ℝ) {t0 : ℝ} (ht0 : 0 < t0) {k : ℕ}
    (hk : 0 < k) :
    bilinearErgodicX x0 y0 σ τ θ (fun _ ↦ t0) k =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (bilinearOGAProxIter x0 y0 σ τ θ (j + 1)).1 ∧
      bilinearErgodicY x0 y0 σ τ θ (fun _ ↦ t0) k =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (bilinearOGAProxIter x0 y0 σ τ θ (j + 1)).2 :=
  ⟨scalarErgodicAvg_const ht0 _ hk, scalarErgodicAvg_const ht0 _ hk⟩

/-! ### Vanishing of the ergodic minimax gap -/

/-- Along `(x^0, y^0) = (1, 1)` and any step-size and weight sequences, the minimax gap
`bilinearObj (x̂_k) 0 - bilinearObj 0 (ŷ_k)` vanishes identically for every `k`. -/
theorem example_counterexample_minimax_gap_eq_zero (σ τ θ : ℕ → ℝ) (t0 : ℝ) (k : ℕ) :
    bilinearObj (bilinearErgodicX 1 1 σ τ θ (fun _ ↦ t0) k) 0 -
      bilinearObj 0 (bilinearErgodicY 1 1 σ τ θ (fun _ ↦ t0) k) = 0 := by
  simp

/-- Consequently, the ergodic minimax gap `bilinearObj (x̂_{k+1}) 0 - bilinearObj 0 (ŷ_{k+1})`
converges to `bilinearObj 0 0 = 0` as `k → ∞` for arbitrary parameter schedules. -/
theorem example_counterexample_minimax_gap_tendsto (σ τ θ : ℕ → ℝ) (t0 : ℝ) :
    Tendsto (fun k : ℕ ↦
      bilinearObj (bilinearErgodicX 1 1 σ τ θ (fun _ ↦ t0) (k + 1)) 0 -
        bilinearObj 0 (bilinearErgodicY 1 1 σ τ θ (fun _ ↦ t0) (k + 1)))
      atTop (𝓝 (bilinearObj 0 0)) := by
  simp only [bilinearObj_apply, mul_zero, zero_mul, sub_self]
  exact tendsto_const_nhds

/-! ### Constant-parameter ergodic product identity, Lyapunov boundedness, and discrepancies -/

private lemma sum_sub_bilinearPrev_eq (u : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (u i - bilinearPrev u i) = u k - u 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bilinearPrev_succ]
    ring

/-- Under constant step sizes `σ_i ≡ σ > 0` and extrapolation parameter `θ_i ≡ θ`, the cumulative
primal sum `∑_{i=0}^k x^i` satisfies `x^0 + ∑_{j=0}^{k-1} x^{j+1} = ∑_{i=0}^k x^i` and equals
`(1 / σ) * (y^{k+1} - y^0) + θ * (x^0 - x^k)`. -/
theorem bilinearOGAProxIter_sum_fst_const (x0 y0 : ℝ) {σ : ℝ} (hσ : 0 < σ) (τ : ℕ → ℝ) (θ : ℝ)
    (k : ℕ) :
    let z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) τ (fun _ ↦ θ)
    (z 0).1 + ∑ j ∈ Finset.range k, (z (j + 1)).1 = ∑ i ∈ Finset.range (k + 1), (z i).1 ∧
      ∑ i ∈ Finset.range (k + 1), (z i).1 =
        (1 / σ) * ((z (k + 1)).2 - (z 0).2) + θ * ((z 0).1 - (z k).1) := by
  intro z
  have hσ_ne : σ ≠ 0 := hσ.ne'
  refine ⟨(add_comm _ _).trans (Finset.sum_range_succ' (fun i ↦ (z i).1) k).symm, ?_⟩
  have hy := bilinearOGAProxIter_snd_succ_eq_sum x0 y0 (fun _ ↦ σ) τ (fun _ ↦ θ) k
  have hsplit :
      ∑ i ∈ Finset.range (k + 1),
          σ * ((1 + θ) * (z i).1 - θ * bilinearPrev (fun j ↦ (z j).1) i) =
        σ * (∑ i ∈ Finset.range (k + 1), (z i).1) +
          σ * θ * ∑ i ∈ Finset.range (k + 1),
            ((z i).1 - bilinearPrev (fun j ↦ (z j).1) i) := by
    calc ∑ i ∈ Finset.range (k + 1),
            σ * ((1 + θ) * (z i).1 - θ * bilinearPrev (fun j ↦ (z j).1) i)
        = ∑ i ∈ Finset.range (k + 1),
            (σ * (z i).1 + σ * θ * ((z i).1 - bilinearPrev (fun j ↦ (z j).1) i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = σ * (∑ i ∈ Finset.range (k + 1), (z i).1) +
            σ * θ * ∑ i ∈ Finset.range (k + 1),
              ((z i).1 - bilinearPrev (fun j ↦ (z j).1) i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, sum_sub_bilinearPrev_eq] at hy
  change ∑ i ∈ Finset.range (k + 1), (z i).1 =
    (1 / σ) * ((z (k + 1)).2 - (z 0).2) + θ * ((z 0).1 - (z k).1)
  have hlin : σ * (∑ i ∈ Finset.range (k + 1), (z i).1) =
      ((z (k + 1)).2 - (z 0).2) + σ * θ * ((z 0).1 - (z k).1) := by
    linarith
  calc ∑ i ∈ Finset.range (k + 1), (z i).1
      = (1 / σ) * (σ * ∑ i ∈ Finset.range (k + 1), (z i).1) := by field_simp
    _ = (1 / σ) * (((z (k + 1)).2 - (z 0).2) + σ * θ * ((z 0).1 - (z k).1)) := by rw [hlin]
    _ = (1 / σ) * ((z (k + 1)).2 - (z 0).2) + θ * ((z 0).1 - (z k).1) := by field_simp

/-- Under constant primal step sizes `τ_i ≡ τ > 0`, the cumulative dual sum `∑_{i=0}^k y^{i+1}`
satisfies `(∑_{i=0}^{k-1} y^{i+1}) + y^{k+1} = ∑_{i=0}^k y^{i+1}` and equals
`(1 / τ) * (x^0 - x^{k+1})`. -/
theorem bilinearOGAProxIter_sum_snd_const (x0 y0 : ℝ) (σ : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (θ : ℕ → ℝ) (k : ℕ) :
    let z := bilinearOGAProxIter x0 y0 σ (fun _ ↦ τ) θ
    (∑ i ∈ Finset.range k, (z (i + 1)).2) + (z (k + 1)).2 =
        ∑ i ∈ Finset.range (k + 1), (z (i + 1)).2 ∧
      ∑ i ∈ Finset.range (k + 1), (z (i + 1)).2 =
        (1 / τ) * ((z 0).1 - (z (k + 1)).1) := by
  intro z
  have hτ_ne : τ ≠ 0 := hτ.ne'
  refine ⟨(Finset.sum_range_succ (fun i ↦ (z (i + 1)).2) k).symm, ?_⟩
  have hx := bilinearOGAProxIter_fst_succ_eq_sum x0 y0 σ (fun _ ↦ τ) θ k
  rw [← Finset.mul_sum] at hx
  have hlin : τ * ∑ i ∈ Finset.range (k + 1), (z (i + 1)).2 = (z 0).1 - (z (k + 1)).1 := by
    linarith
  calc ∑ i ∈ Finset.range (k + 1), (z (i + 1)).2
      = (1 / τ) * (τ * ∑ i ∈ Finset.range (k + 1), (z (i + 1)).2) := by field_simp
    _ = (1 / τ) * ((z 0).1 - (z (k + 1)).1) := by rw [hlin]

/-- Exact closed-form algebraic identity for `bilinearObj (x̂_k) (ŷ_k)` under constant positive
step sizes `τ, σ > 0`, unit extrapolation `θ_k ≡ 1`, unit weights `t_k ≡ 1`, and `0 < k` from any
initial pair `(x0, y0)`. -/
theorem bilinearErgodic_bilinearObj_const_formula (x0 y0 : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {k : ℕ} (hk : 0 < k) :
    let z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
    let xHat := bilinearErgodicX x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    bilinearObj (xHat k) (yHat k) =
        (1 / (k : ℝ) ^ 2) * (1 / (τ * σ)) *
          (((z 0).1 - (z k).1) * ((z (k + 1)).2 - (z 0).2 - σ * (z k).1)) ∧
      bilinearObj (xHat k) (yHat k) =
        (1 / (k : ℝ) ^ 2) * (1 / (τ * σ)) *
          (((z 0).1 - (z (k + 1)).1 - τ * (z (k + 1)).2) *
            ((z (k + 1)).2 - (z 0).2 - σ * (z k).1)) := by
  intro z xHat yHat
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  obtain ⟨hx_avg, hy_avg⟩ :=
    bilinearErgodicXY_const x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) zero_lt_one hk
  obtain ⟨hx_split, hx_sum⟩ := bilinearOGAProxIter_sum_fst_const x0 y0 hσ (fun _ ↦ τ) 1 k
  obtain ⟨hy_split, hy_sum⟩ :=
    bilinearOGAProxIter_sum_snd_const x0 y0 (fun _ ↦ σ) hτ (fun _ ↦ 1) k
  have hsum_x : ∑ j ∈ Finset.range k, (z (j + 1)).1 =
      (1 / σ) * ((z (k + 1)).2 - (z 0).2) - (z k).1 := by
    linarith
  have hsum_y : ∑ j ∈ Finset.range k, (z (j + 1)).2 =
      (1 / τ) * ((z 0).1 - (z (k + 1)).1) - (z (k + 1)).2 := by
    linarith
  have hx_step : (z (k + 1)).1 = (z k).1 - τ * (z (k + 1)).2 :=
    bilinearOGAProxIter_succ_fst x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) k
  have h2 : bilinearObj (xHat k) (yHat k) =
      (1 / (k : ℝ) ^ 2) * (1 / (τ * σ)) *
        (((z 0).1 - (z (k + 1)).1 - τ * (z (k + 1)).2) *
          ((z (k + 1)).2 - (z 0).2 - σ * (z k).1)) := by
    change (xHat k) * (yHat k) = _
    rw [show xHat k = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (z (j + 1)).1 from hx_avg,
      show yHat k = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (z (j + 1)).2 from hy_avg,
      hsum_x, hsum_y]
    field_simp
  refine ⟨?_, h2⟩
  rw [h2, hx_step]
  ring

/-- Repaired closed-form identity for `bilinearObj (x̂_k) (ŷ_k)` starting from `(x^0, y^0) = (1, 1)`
under constant `τ > 0`, `σ > 0`, `θ_k ≡ 1`, `t_k ≡ 1`, and `0 < k`. -/
theorem example_counterexample_ii_formula {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) {k : ℕ}
    (hk : 0 < k) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    bilinearObj (xHat k) (yHat k) =
        (1 / (k : ℝ) ^ 2) * (1 / (τ * σ)) *
          (((z 0).1 - (z k).1) * ((z (k + 1)).2 - (z 0).2 - σ * (z k).1)) ∧
      bilinearObj (xHat k) (yHat k) =
        (1 / (k : ℝ) ^ 2) * (1 / (τ * σ)) *
          (((z 0).1 - (z (k + 1)).1 - τ * (z (k + 1)).2) *
            ((z (k + 1)).2 - (z 0).2 - σ * (z k).1)) :=
  bilinearErgodic_bilinearObj_const_formula 1 1 hτ hσ hk

/-- Counterexample to the printed algebraic formula for `f(x̂_k, ŷ_k)`: for `(x^0, y^0) = (1, 1)`,
`τ = σ = 1 / 4` (satisfying `0 < τ`, `0 < σ`, and `τ * σ < 1`), `θ_k ≡ 1`, `t_k ≡ 1`, and `k = 1`,
`bilinearObj (x̂_1) (ŷ_1) = 55 / 64`, whereas the expression using `x^0 - x^k - τ * y^{k+1}` in
place of `x^0 - x^{k+1} - τ * y^{k+1}` evaluates to `-33 / 512 ≠ 55 / 64`. -/
theorem errata_example_counterexample_ii_formula_ne :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ 1)
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ 1) (fun _ ↦ 1)
    bilinearObj (xHat 1) (yHat 1) = 55 / 64 ∧
      (1 / (1 : ℝ) ^ 2) * (1 / ((1 / 4 : ℝ) * (1 / 4))) *
          (((z 0).1 - (z 1).1 - (1 / 4) * (z 2).2) *
            ((z 2).2 - (z 0).2 - (1 / 4) * (z 1).1)) = -33 / 512 ∧
      bilinearObj (xHat 1) (yHat 1) ≠
        (1 / (1 : ℝ) ^ 2) * (1 / ((1 / 4 : ℝ) * (1 / 4))) *
          (((z 0).1 - (z 1).1 - (1 / 4) * (z 2).2) *
            ((z 2).2 - (z 0).2 - (1 / 4) * (z 1).1)) := by
  intro z xHat yHat
  have hz0 : (z 0).1 = 1 ∧ (z 0).2 = 1 := ⟨rfl, rfl⟩
  have hy1 : (z 1).2 = 5 / 4 := by
    have h := bilinearOGAProxIter_succ_snd 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ 1) 0
    norm_num [z] at h ⊢
    exact h
  have hx1 : (z 1).1 = 11 / 16 := by
    have h := bilinearOGAProxIter_succ_fst 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ 1) 0
    change (z 1).1 = (z 0).1 - (1 / 4) * (z 1).2 at h
    rw [hz0.1, hy1] at h
    norm_num at h ⊢
    exact h
  have hy2 : (z 2).2 = 43 / 32 := by
    have h := bilinearOGAProxIter_succ_snd 1 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ 1) 1
    change (z 2).2 = (z 1).2 + (1 / 4) * ((1 + 1) * (z 1).1 - 1 * (z 0).1) at h
    rw [hz0.1, hx1, hy1] at h
    norm_num at h ⊢
    exact h
  have hval : bilinearObj (xHat 1) (yHat 1) = 55 / 64 := by
    change (scalarErgodicAvg (fun _ ↦ 1) (fun j ↦ (z j).1) 1) *
      (scalarErgodicAvg (fun _ ↦ 1) (fun j ↦ (z j).2) 1) = 55 / 64
    simp only [scalarErgodicAvg_apply, Finset.sum_range_one, one_mul, inv_one]
    rw [hx1, hy1]
    norm_num
  have hprinted :
      (1 / (1 : ℝ) ^ 2) * (1 / ((1 / 4 : ℝ) * (1 / 4))) *
        (((z 0).1 - (z 1).1 - (1 / 4) * (z 2).2) *
          ((z 2).2 - (z 0).2 - (1 / 4) * (z 1).1)) = -33 / 512 := by
    rw [hz0.1, hz0.2, hx1, hy2]
    norm_num
  refine ⟨hval, hprinted, ?_⟩
  rw [hval, hprinted]
  norm_num

private lemma large_step_alternating_growth (k : ℕ) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1)
    (5 : ℝ) ^ k ≤ (-1 : ℝ) ^ k * (z k).1 ∧
      3 * ((-1 : ℝ) ^ k * (z k).1) ≤ (-1 : ℝ) ^ k * (z (k + 1)).2 := by
  induction k with
  | zero =>
    have hy1 := bilinearOGAProxIter_succ_snd 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) 0
    simp only [pow_zero, one_mul, bilinearOGAProxIter_zero, bilinearPrev_zero] at hy1 ⊢
    norm_num [hy1]
  | succ n ih =>
    intro z
    have ih1 : (5 : ℝ) ^ n ≤ (-1 : ℝ) ^ n * (z n).1 := ih.1
    have ih2 : 3 * ((-1 : ℝ) ^ n * (z n).1) ≤ (-1 : ℝ) ^ n * (z (n + 1)).2 := ih.2
    have hx_step :=
      bilinearOGAProxIter_succ_fst 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) n
    have hy_step :=
      bilinearOGAProxIter_succ_snd 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) (n + 1)
    change (z (n + 1)).1 = (z n).1 - 2 * (z (n + 1)).2 at hx_step
    change (z (n + 2)).2 = (z (n + 1)).2 + 2 * ((1 + 1) * (z (n + 1)).1 - 1 * (z n).1) at hy_step
    have ha_next :
        (-1 : ℝ) ^ (n + 1) * (z (n + 1)).1 =
          2 * ((-1 : ℝ) ^ n * (z (n + 1)).2) - (-1 : ℝ) ^ n * (z n).1 := by
      rw [pow_succ, hx_step]
      ring
    have hb_next :
        (-1 : ℝ) ^ (n + 1) * (z (n + 2)).2 =
          3 * ((-1 : ℝ) ^ (n + 1) * (z (n + 1)).1) +
            ((-1 : ℝ) ^ n * (z (n + 1)).2 + (-1 : ℝ) ^ n * (z n).1) := by
      rw [pow_succ, hy_step, hx_step]
      ring
    have h5n_pos : (0 : ℝ) < (5 : ℝ) ^ n := by positivity
    constructor
    · rw [pow_succ, ha_next]
      linarith
    · rw [hb_next]
      linarith

private lemma add_one_le_five_pow (k : ℕ) : (k : ℝ) + 1 ≤ (5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Counterexample showing that `bilinearObj (x̂_k) (ŷ_k)` fails to converge to `bilinearObj 0 0`
for arbitrary positive constant step sizes when `τ * σ < 1` is omitted: for `(x^0, y^0) = (1, 1)`,
`τ = 2`, `σ = 2`, `θ_k ≡ 1`, and `t_k ≡ 1`, `bilinearObj (x̂_{k+1}) (ŷ_{k+1}) ≤ -4` for all `k`
and therefore does not converge to `0`. -/
theorem errata_example_counterexample_ii_not_tendsto_of_large_steps :
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    ¬ Tendsto (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1)))
        atTop (𝓝 (bilinearObj 0 0)) := by
  intro xHat yHat hlim
  set z := bilinearOGAProxIter 1 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1)
  have hle4 (k : ℕ) : bilinearObj (xHat (k + 1)) (yHat (k + 1)) ≤ -4 := by
    have hform := (example_counterexample_ii_formula (τ := 2) (σ := 2) (by norm_num) (by norm_num)
      (Nat.succ_pos k)).1
    change bilinearObj (xHat (k + 1)) (yHat (k + 1)) =
      (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (2 * 2)) *
        (((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - 2 * (z (k + 1)).1)) at hform
    obtain ⟨ha, hb⟩ := large_step_alternating_growth (k + 1)
    change (5 : ℝ) ^ (k + 1) ≤ (-1 : ℝ) ^ (k + 1) * (z (k + 1)).1 at ha
    change 3 * ((-1 : ℝ) ^ (k + 1) * (z (k + 1)).1) ≤ (-1 : ℝ) ^ (k + 1) * (z (k + 2)).2 at hb
    set s := (-1 : ℝ) ^ (k + 1)
    have hs_sq : s * s = 1 := by
      simp only [s, ← mul_pow]
      norm_num
    have hs_abs : |s| = 1 := by simp [s]
    have hs_le : s ≤ 1 := (le_abs_self s).trans_eq hs_abs
    have hz0 : (z 0).1 = 1 ∧ (z 0).2 = 1 := ⟨rfl, rfl⟩
    have hprod_id :
        ((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - 2 * (z (k + 1)).1) =
          -((s * (z (k + 1)).1 - s) * (s * (z (k + 2)).2 - 2 * (s * (z (k + 1)).1) - s)) := by
      rw [hz0.1, hz0.2]
      calc (1 - (z (k + 1)).1) * ((z (k + 2)).2 - 1 - 2 * (z (k + 1)).1)
          = (s * s) * ((1 - (z (k + 1)).1) * ((z (k + 2)).2 - 1 - 2 * (z (k + 1)).1)) := by
              rw [hs_sq, one_mul]
        _ = -((s * (z (k + 1)).1 - s) *
              (s * (z (k + 2)).2 - 2 * (s * (z (k + 1)).1) - s)) := by ring
    have h5k_ge1 : (1 : ℝ) ≤ (5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hf1 : 4 * (5 : ℝ) ^ k ≤ s * (z (k + 1)).1 - s := by
      have hpow : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := by rw [pow_succ]; ring
      linarith
    have hf2 : 4 * (5 : ℝ) ^ k ≤ s * (z (k + 2)).2 - 2 * (s * (z (k + 1)).1) - s := by
      have hpow : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := by rw [pow_succ]; ring
      linarith
    have hmul_ge : 16 * ((5 : ℝ) ^ k) ^ 2 ≤
        (s * (z (k + 1)).1 - s) * (s * (z (k + 2)).2 - 2 * (s * (z (k + 1)).1) - s) := by
      have h4pos : (0 : ℝ) ≤ 4 * (5 : ℝ) ^ k := by positivity
      nlinarith
    have hk_le_pow : ((k + 1 : ℕ) : ℝ) ≤ (5 : ℝ) ^ k := by
      simpa only [Nat.cast_add, Nat.cast_one] using add_one_le_five_pow k
    have hk_sq_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((5 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_le_pow 2
    have hnum :
        ((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - 2 * (z (k + 1)).1) ≤
          -16 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hprod_id]
      linarith
    have hden_pos : (0 : ℝ) < (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (2 * 2)) := by positivity
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hform]
    calc (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (2 * 2)) *
            (((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - 2 * (z (k + 1)).1))
        ≤ (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (2 * 2)) * (-16 * ((k + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnum hden_pos.le
      _ = -4 := by field_simp; ring
  have hev := hlim.eventually (Ioi_mem_nhds (by simp : (-1 : ℝ) < bilinearObj 0 0))
  obtain ⟨k, hk⟩ := hev.exists
  linarith [hle4 k, mem_Ioi.1 hk]

private def bilinearLyapunov (x0 y0 σ τ α : ℝ) (k : ℕ) : ℝ :=
  let z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
  let dx := (z k).1 - bilinearPrev (fun i ↦ (z i).1) k
  (z k).1 ^ 2 / (2 * τ) + (z k).2 ^ 2 / (2 * σ) + dx * (z k).2 + dx ^ 2 / (2 * α)

private lemma bilinearLyapunov_nonincreasing (x0 y0 : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hτσ : τ * σ < 1) (k : ℕ) :
    bilinearLyapunov x0 y0 σ τ ((τ + 1 / σ) / 2) (k + 1) ≤
      bilinearLyapunov x0 y0 σ τ ((τ + 1 / σ) / 2) k := by
  set α := (τ + 1 / σ) / 2
  set z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
  have hτ_lt_inv_σ : τ < 1 / σ := (lt_div_iff₀ hσ).2 hτσ
  have hτ_lt_α : τ < α := by simp only [α]; linarith
  have hα_lt_inv_σ : α < 1 / σ := by simp only [α]; linarith
  have hα_pos : 0 < α := hτ.trans hτ_lt_α
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hc1 : 0 ≤ (1 / τ - 1 / α) / 2 := by
    have : 1 / α < 1 / τ := one_div_lt_one_div_of_lt hτ hτ_lt_α
    linarith
  have hc2 : 0 ≤ (1 / σ - α) / 2 := by linarith
  have hy_step := bilinearOGAProxIter_succ_snd x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) k
  have hx_step := bilinearOGAProxIter_succ_fst x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) k
  change (z (k + 1)).2 =
    (z k).2 + σ * ((1 + 1) * (z k).1 - 1 * bilinearPrev (fun i ↦ (z i).1) k) at hy_step
  change (z (k + 1)).1 = (z k).1 - τ * (z (k + 1)).2 at hx_step
  set dx0 := (z k).1 - bilinearPrev (fun i ↦ (z i).1) k
  set dy := (z (k + 1)).2 - (z k).2
  set dx1 := (z (k + 1)).1 - (z k).1
  have hdy : dy = σ * ((z k).1 + dx0) := by simp only [dy, dx0, hy_step]; ring
  have hdx1 : dx1 = -τ * ((z k).2 + dy) := by
    simp only [dx1, dy]
    linarith [hx_step]
  have hid :
      bilinearLyapunov x0 y0 σ τ α (k + 1) - bilinearLyapunov x0 y0 σ τ α k =
        -((1 / τ - 1 / α) / 2 * dx1 ^ 2 + (1 / σ - α) / 2 * dy ^ 2 +
          (dx0 - α * dy) ^ 2 / (2 * α)) := by
    simp only [bilinearLyapunov, bilinearPrev_succ]
    change ((z (k + 1)).1 ^ 2 / (2 * τ) + (z (k + 1)).2 ^ 2 / (2 * σ) +
        ((z (k + 1)).1 - (z k).1) * (z (k + 1)).2 + ((z (k + 1)).1 - (z k).1) ^ 2 / (2 * α)) -
      ((z k).1 ^ 2 / (2 * τ) + (z k).2 ^ 2 / (2 * σ) + dx0 * (z k).2 + dx0 ^ 2 / (2 * α)) = _
    have hzk1 : (z (k + 1)).1 = (z k).1 + dx1 := by simp [dx1]
    have hyk1 : (z (k + 1)).2 = (z k).2 + dy := by simp [dy]
    rw [hzk1, hyk1, hdx1, hdy]
    field_simp
    ring
  have hnonneg :
      0 ≤ (1 / τ - 1 / α) / 2 * dx1 ^ 2 + (1 / σ - α) / 2 * dy ^ 2 +
        (dx0 - α * dy) ^ 2 / (2 * α) :=
    add_nonneg (add_nonneg (mul_nonneg hc1 (sq_nonneg _)) (mul_nonneg hc2 (sq_nonneg _)))
      (div_nonneg (sq_nonneg _) (by positivity))
  linarith

private lemma bilinearLyapunov_le_zero (x0 y0 : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hτσ : τ * σ < 1) (k : ℕ) :
    bilinearLyapunov x0 y0 σ τ ((τ + 1 / σ) / 2) k ≤
      bilinearLyapunov x0 y0 σ τ ((τ + 1 / σ) / 2) 0 := by
  induction k with
  | zero => exact le_rfl
  | succ n ih => exact (bilinearLyapunov_nonincreasing x0 y0 hτ hσ hτσ n).trans ih

private lemma abs_le_add_one_of_sq_le {u B : ℝ} (hB : 0 ≤ B) (h : u ^ 2 ≤ B) :
    |u| ≤ B + 1 := by
  by_contra! hgt
  have h1 : 1 < |u| := by linarith
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith

/-- Whenever `0 < τ`, `0 < σ`, and `τ * σ < 1`, the constant-parameter OGAProx iterate sequence
`bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)` is bounded in `ℝ × ℝ`. -/
theorem bilinearOGAProxIter_isBounded_of_mul_lt_one (x0 y0 : ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    Bornology.IsBounded
      (range (bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1))) := by
  set z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
  set α := (τ + 1 / σ) / 2
  have hτ_lt_inv_σ : τ < 1 / σ := (lt_div_iff₀ hσ).2 hτσ
  have hτ_lt_α : τ < α := by simp only [α]; linarith
  have hα_lt_inv_σ : α < 1 / σ := by simp only [α]; linarith
  have hα_pos : 0 < α := hτ.trans hτ_lt_α
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hc_pos : 0 < (1 / σ - α) / 2 := by linarith
  set E0 := bilinearLyapunov x0 y0 σ τ α 0
  have hE0_nonneg : 0 ≤ E0 := by
    simp only [E0, bilinearLyapunov, bilinearOGAProxIter_zero, bilinearPrev_zero, sub_self,
      zero_mul, zero_pow two_ne_zero, zero_div, add_zero]
    positivity
  set Bx := 2 * τ * E0
  set By := E0 / ((1 / σ - α) / 2)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (Bx + 1) (By + 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hEk_le : bilinearLyapunov x0 y0 σ τ α k ≤ E0 :=
    bilinearLyapunov_le_zero x0 y0 hτ hσ hτσ k
  set dx := (z k).1 - bilinearPrev (fun i ↦ (z i).1) k
  have hEk_decomp :
      bilinearLyapunov x0 y0 σ τ α k =
        (z k).1 ^ 2 / (2 * τ) + (1 / σ - α) / 2 * (z k).2 ^ 2 +
          (dx + α * (z k).2) ^ 2 / (2 * α) := by
    simp only [bilinearLyapunov]
    change (z k).1 ^ 2 / (2 * τ) + (z k).2 ^ 2 / (2 * σ) + dx * (z k).2 + dx ^ 2 / (2 * α) = _
    field_simp
    ring
  have hsq_nonneg : 0 ≤ (dx + α * (z k).2) ^ 2 / (2 * α) := by positivity
  have hx_div_le : (z k).1 ^ 2 / (2 * τ) ≤ E0 := by
    have hy_nonneg : 0 ≤ (1 / σ - α) / 2 * (z k).2 ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  have hy_mul_le : (1 / σ - α) / 2 * (z k).2 ^ 2 ≤ E0 := by
    have hx_nonneg : 0 ≤ (z k).1 ^ 2 / (2 * τ) := by positivity
    linarith
  have hx_sq : (z k).1 ^ 2 ≤ Bx := by
    have hmul := mul_le_mul_of_nonneg_left hx_div_le (by positivity : (0 : ℝ) ≤ 2 * τ)
    have hne : 2 * τ ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hne] at hmul
  have hy_sq : (z k).2 ^ 2 ≤ By := (le_div_iff₀' hc_pos).2 hy_mul_le
  have hx_abs : |(z k).1| ≤ Bx + 1 := abs_le_add_one_of_sq_le (by positivity) hx_sq
  have hy_abs : |(z k).2| ≤ By + 1 := abs_le_add_one_of_sq_le (by positivity) hy_sq
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max hx_abs hy_abs

/-- Under the step-size condition `0 < τ`, `0 < σ`, and `τ * σ < 1` with `θ_k ≡ 1` and `t_k ≡ 1`,
the constant-parameter OGAProx iterates from any `(x0, y0)` satisfy
`bilinearObj (x̂_{k+1}) (ŷ_{k+1}) =O[atTop] (1 / (k + 1)^2)` and converge to `bilinearObj 0 0 = 0`.
-/
theorem bilinearErgodic_bilinearObj_isBigO_and_tendsto_of_mul_lt_one (x0 y0 : ℝ) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    let xHat := bilinearErgodicX x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    ((fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1))) =O[atTop]
        (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1)))
        atTop (𝓝 (bilinearObj 0 0)) := by
  intro xHat yHat
  set z := bilinearOGAProxIter x0 y0 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
  have hbdd := bilinearOGAProxIter_isBounded_of_mul_lt_one x0 y0 hτ hσ hτσ
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := (norm_nonneg (z 0)).trans (hM (z 0) ⟨0, rfl⟩)
  have hcoord (n : ℕ) : |(z n).1| ≤ M ∧ |(z n).2| ≤ M := by
    have hn := hM (z n) ⟨n, rfl⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
  set C := (2 * M) * (2 * M + σ * M) / (τ * σ)
  have hbigO : (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1))) =O[atTop]
      (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun k ↦ ?_⟩
    have hform := (bilinearErgodic_bilinearObj_const_formula x0 y0 hτ hσ (Nat.succ_pos k)).1
    change bilinearObj (xHat (k + 1)) (yHat (k + 1)) =
      (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (τ * σ)) *
        (((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - σ * (z (k + 1)).1)) at hform
    have hf1 : |(z 0).1 - (z (k + 1)).1| ≤ 2 * M := by
      have h1 := (abs_sub (z 0).1 (z (k + 1)).1).trans
        (add_le_add (hcoord 0).1 (hcoord (k + 1)).1)
      linarith
    have hf2 : |(z (k + 2)).2 - (z 0).2 - σ * (z (k + 1)).1| ≤ 2 * M + σ * M := by
      calc |(z (k + 2)).2 - (z 0).2 - σ * (z (k + 1)).1|
          ≤ |(z (k + 2)).2 - (z 0).2| + |σ * (z (k + 1)).1| := abs_sub _ _
        _ ≤ (|(z (k + 2)).2| + |(z 0).2|) + σ * |(z (k + 1)).1| := by
            rw [abs_mul, abs_of_pos hσ]
            gcongr
            exact abs_sub _ _
        _ ≤ (M + M) + σ * M := by
            gcongr
            · exact (hcoord (k + 2)).2
            · exact (hcoord 0).2
            · exact (hcoord (k + 1)).1
        _ = 2 * M + σ * M := by ring
    have hprod_le :
        |((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - σ * (z (k + 1)).1)| ≤
          (2 * M) * (2 * M + σ * M) := by
      rw [abs_mul]
      exact mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
    rw [hform, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (τ * σ))]
    calc (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (τ * σ)) *
            |((z 0).1 - (z (k + 1)).1) * ((z (k + 2)).2 - (z 0).2 - σ * (z (k + 1)).1)|
        ≤ (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 / (τ * σ)) * ((2 * M) * (2 * M + σ * M)) := by
          gcongr
      _ = C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          simp only [C]
          ring
  refine ⟨hbigO, ?_⟩
  rw [bilinearObj_apply, mul_zero]
  have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    convert (h1.mul h1) using 1
    · ext k
      push_cast
      field_simp
    · norm_num
  exact hbigO.trans_tendsto h2

/-- Repaired constant-parameter convergence statement from `(x^0, y^0) = (1, 1)`: whenever
`0 < τ`, `0 < σ`, and `τ * σ < 1` with `θ_k ≡ 1` and `t_k ≡ 1`, the OGAProx iterates are bounded
and `bilinearObj (x̂_{k+1}) (ŷ_{k+1})` converges to `bilinearObj 0 0 = 0` at rate
`O(1 / (k + 1)^2)`. -/
theorem example_counterexample_ii_repaired {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1)
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) (fun _ ↦ 1)
    Bornology.IsBounded (range z) ∧
      ((fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1))) =O[atTop]
        (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1)))
        atTop (𝓝 (bilinearObj 0 0)) :=
  ⟨bilinearOGAProxIter_isBounded_of_mul_lt_one 1 1 hτ hσ hτσ,
    bilinearErgodic_bilinearObj_isBigO_and_tendsto_of_mul_lt_one 1 1 hτ hσ hτσ⟩

/-! ### Adaptive positive step-size counterexample to ergodic function-value convergence -/

/-- State recursion `(x^k, y^k, x^{k-1})` from `(1, 1)` under `σ_k = ε`, `θ_k = ε`, and the
adaptive primal step size `τ_k = ε / (y^{k+1} * (k + 1)^2)` when `y^{k+1} ≠ 0` (else `0`). -/
@[expose, nolint defsWithUnderscore]
def bilinearAssump2State (ε : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 1)
  | k + 1 =>
    let s := bilinearAssump2State ε k
    let yNext := s.2.1 + ε * ((1 + ε) * s.1 - ε * s.2.2)
    let τk := if yNext ≠ 0 then ε / (yNext * ((k + 1 : ℕ) : ℝ) ^ 2) else 0
    let xNext := s.1 - τk * yNext
    (xNext, yNext, s.1)

/-- The adaptive primal step-size schedule `τ_k` defined recursively from `(x^0, y^0) = (1, 1)`
with `σ_k = ε` and `θ_k = ε`. -/
@[expose, nolint defsWithUnderscore]
def counterexampleAssump2Tau (ε : ℝ) (k : ℕ) : ℝ :=
  let s := bilinearAssump2State ε k
  let yNext := s.2.1 + ε * ((1 + ε) * s.1 - ε * s.2.2)
  if yNext ≠ 0 then ε / (yNext * ((k + 1 : ℕ) : ℝ) ^ 2) else 0

/-- Defining formula for `counterexampleAssump2Tau`. -/
theorem counterexampleAssump2Tau_def (ε : ℝ) (k : ℕ) :
    counterexampleAssump2Tau ε k =
      let s := bilinearAssump2State ε k
      let yNext := s.2.1 + ε * ((1 + ε) * s.1 - ε * s.2.2)
      if yNext ≠ 0 then ε / (yNext * ((k + 1 : ℕ) : ℝ) ^ 2) else 0 := rfl

private lemma bilinearAssump2State_eq_bilinearOGAProxState (ε : ℝ) (k : ℕ) :
    bilinearAssump2State ε k =
      bilinearOGAProxState 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [bilinearAssump2State, bilinearOGAProxState, counterexampleAssump2Tau, ← ih]

/-- Along `z = bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)`, the
primal step size `counterexampleAssump2Tau ε k` satisfies the feedback rule
`if y^{k+1} ≠ 0 then ε / (y^{k+1} * (k + 1)^2) else 0` for every `k : ℕ`. -/
theorem counterexampleAssump2Tau_eq (ε : ℝ) (k : ℕ) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)
    counterexampleAssump2Tau ε k =
      if (z (k + 1)).2 ≠ 0 then ε / ((z (k + 1)).2 * ((k + 1 : ℕ) : ℝ) ^ 2) else 0 := by
  intro z
  rw [counterexampleAssump2Tau_def, bilinearAssump2State_eq_bilinearOGAProxState]
  rfl

private lemma sum_one_div_succ_sq_le_pi_sq_div_six (M : ℕ) :
    ∑ i ∈ Finset.range M, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  set f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hinj : Function.Injective (fun i : ℕ ↦ i + 1) := fun a b h ↦ Nat.succ.inj h
  have himg : ∑ n ∈ (Finset.range M).image (· + 1), f n =
      ∑ i ∈ Finset.range M, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_image fun a _ b _ h ↦ hinj h
  rw [← himg]
  exact sum_le_hasSum ((Finset.range M).image (· + 1)) (fun n _ ↦ by positivity) hasSum_zeta_two

private lemma one_sub_sq_pos_of_mem_Ioo_pi {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) :
    0 < 1 - ε ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : 18 < 2 * Real.pi ^ 2 := by nlinarith
  have hbound : 6 / (2 * Real.pi ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans hbound
  nlinarith

private lemma example_counterexample_assump2_prefix {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (N : ℕ) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)
    ∀ i ≤ N, 1 / 2 < (z i).1 ∧ 1 - ε ^ 2 < (z i).2 := by
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 6 / (2 * Real.pi ^ 2) := hε.2
  have h1e2 : 0 < 1 - ε ^ 2 := one_sub_sq_pos_of_mem_Ioo_pi hε
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  induction N with
  | zero =>
    intro z i hi
    have hi0 : i = 0 := Nat.le_zero.1 hi
    subst hi0
    simp only [z, bilinearOGAProxIter_zero]
    exact ⟨by norm_num, by nlinarith⟩
  | succ n ih =>
    intro z i hi
    rcases Nat.of_le_succ hi with hin | rfl
    · exact ih i hin
    · have hy_sum := bilinearOGAProxIter_snd_succ_eq_sum 1 1 (fun _ ↦ ε)
        (counterexampleAssump2Tau ε) (fun _ ↦ ε) n
      change (z (n + 1)).2 =
        (z 0).2 + ∑ j ∈ Finset.range (n + 1),
          ε * ((1 + ε) * (z j).1 - ε * bilinearPrev (fun m ↦ (z m).1) j) at hy_sum
      have hsplit :
          ∑ j ∈ Finset.range (n + 1),
              ε * ((1 + ε) * (z j).1 - ε * bilinearPrev (fun m ↦ (z m).1) j) =
            ε * (∑ j ∈ Finset.range (n + 1), (z j).1) +
              ε ^ 2 * ∑ j ∈ Finset.range (n + 1),
                ((z j).1 - bilinearPrev (fun m ↦ (z m).1) j) := by
        calc ∑ j ∈ Finset.range (n + 1),
                ε * ((1 + ε) * (z j).1 - ε * bilinearPrev (fun m ↦ (z m).1) j)
            = ∑ j ∈ Finset.range (n + 1),
                (ε * (z j).1 + ε ^ 2 * ((z j).1 - bilinearPrev (fun m ↦ (z m).1) j)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ε * (∑ j ∈ Finset.range (n + 1), (z j).1) +
                ε ^ 2 * ∑ j ∈ Finset.range (n + 1),
                  ((z j).1 - bilinearPrev (fun m ↦ (z m).1) j) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsplit, sum_sub_bilinearPrev_eq] at hy_sum
      have hz0 : (z 0).1 = 1 ∧ (z 0).2 = 1 := ⟨rfl, rfl⟩
      have hsum_pos : 0 < ∑ j ∈ Finset.range (n + 1), (z j).1 := by
        refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero n))
        have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        linarith [(ih j hjn).1]
      have hxn_pos : 0 < (z n).1 := by linarith [(ih n le_rfl).1]
      have hy_gt : 1 - ε ^ 2 < (z (n + 1)).2 := by
        rw [hz0.1, hz0.2] at hy_sum
        nlinarith
      have hy_succ_pos (j : ℕ) (hj : j ≤ n) : 0 < (z (j + 1)).2 := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · linarith
        · linarith [(ih (j + 1) (Nat.succ_le_of_lt hlt)).2]
      have hx_sum := bilinearOGAProxIter_fst_succ_eq_sum 1 1 (fun _ ↦ ε)
        (counterexampleAssump2Tau ε) (fun _ ↦ ε) n
      change (z (n + 1)).1 =
        (z 0).1 - ∑ j ∈ Finset.range (n + 1), counterexampleAssump2Tau ε j * (z (j + 1)).2
        at hx_sum
      have hterm_eq :
          ∑ j ∈ Finset.range (n + 1), counterexampleAssump2Tau ε j * (z (j + 1)).2 =
            ε * ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hyj_ne : (z (j + 1)).2 ≠ 0 := (hy_succ_pos j hjn).ne'
        have htau := counterexampleAssump2Tau_eq ε j
        change counterexampleAssump2Tau ε j =
          if (z (j + 1)).2 ≠ 0 then ε / ((z (j + 1)).2 * ((j + 1 : ℕ) : ℝ) ^ 2) else 0 at htau
        rw [htau, ite_eq_left hyj_ne]
        field_simp
      have hzeta := sum_one_div_succ_sq_le_pi_sq_div_six (n + 1)
      have heps_pi : ε * (Real.pi ^ 2 / 6) < 1 / 2 := by
        have hmul := mul_lt_mul_of_pos_right hε_lt (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6)
        have hpi_ne : Real.pi ^ 2 ≠ 0 := hpi_pos.ne'
        have hrhs : 6 / (2 * Real.pi ^ 2) * (Real.pi ^ 2 / 6) = (1 / 2 : ℝ) := by
          field_simp
        rwa [hrhs] at hmul
      have hx_gt : 1 / 2 < (z (n + 1)).1 := by
        rw [hz0.1, hterm_eq] at hx_sum
        have hle := mul_le_mul_of_nonneg_left hzeta hε_pos.le
        linarith
      exact ⟨hx_gt, hy_gt⟩

/-- For any `ε ∈ (0, 6 / (2 * π^2))` and every iteration index `k : ℕ`, the iterates `(x^k, y^k)`
generated from `(1, 1)` under `σ_k = ε`, `θ_k = ε`, and `counterexampleAssump2Tau ε` satisfy
`x^k > 1 / 2` and `y^k > 1 - ε^2 > 0`. -/
theorem example_counterexample_assump2_iter_gt {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (k : ℕ) :
    let z := bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)
    1 / 2 < (z k).1 ∧ 1 - ε ^ 2 < (z k).2 ∧ 0 < 1 - ε ^ 2 := by
  obtain ⟨hx, hy⟩ := example_counterexample_assump2_prefix hε k k le_rfl
  exact ⟨hx, hy, one_sub_sq_pos_of_mem_Ioo_pi hε⟩

/-- For `ε ∈ (0, 6 / (2 * π^2))`, every primal step size `counterexampleAssump2Tau ε k` is strictly
positive, so the trajectory is an instance of `bilinearOGAProxIter` with positive primal and dual
proximal step sizes at every iteration. -/
theorem counterexampleAssump2Tau_pos {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (k : ℕ) :
    0 < counterexampleAssump2Tau ε k := by
  obtain ⟨-, hy, h1e2⟩ := example_counterexample_assump2_iter_gt hε (k + 1)
  have hy_pos :
      0 < (bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)
        (k + 1)).2 := h1e2.trans hy
  rw [counterexampleAssump2Tau_eq ε k, ite_eq_left hy_pos.ne']
  have hε_pos : 0 < ε := hε.1
  positivity

/-- For `ε ∈ (0, 6 / (2 * π^2))`, constant positive weights `t_k ≡ t0 > 0`, and `0 < k`, the
ergodic sequences `(x̂_k, ŷ_k)` satisfy
`bilinearObj (x̂_k) (ŷ_k) = x̂_k * ŷ_k > (1 - ε^2) / 2 > 0`. -/
theorem example_counterexample_assump2_ergodic_gt {ε t0 : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (ht0 : 0 < t0) {k : ℕ} (hk : 0 < k) :
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0)
    bilinearObj (xHat k) (yHat k) = xHat k * yHat k ∧
      (1 - ε ^ 2) / 2 < xHat k * yHat k ∧ 0 < (1 - ε ^ 2) / 2 := by
  intro xHat yHat
  set z := bilinearOGAProxIter 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε)
  have h1e2 : 0 < 1 - ε ^ 2 := one_sub_sq_pos_of_mem_Ioo_pi hε
  obtain ⟨hx_avg, hy_avg⟩ :=
    bilinearErgodicXY_const 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε) (fun _ ↦ ε) ht0 hk
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 hk.ne'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hx_sum : (k : ℝ) * (1 / 2) < ∑ j ∈ Finset.range k, (z (j + 1)).1 := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
      (example_counterexample_assump2_iter_gt hε (j + 1)).1
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
  have hy_sum : (k : ℝ) * (1 - ε ^ 2) < ∑ j ∈ Finset.range k, (z (j + 1)).2 := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
      (example_counterexample_assump2_iter_gt hε (j + 1)).2.1
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
  have hxHat_gt : 1 / 2 < xHat k := by
    change 1 / 2 < bilinearErgodicX 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0) k
    rw [hx_avg]
    calc (1 / 2 : ℝ) = (k : ℝ)⁻¹ * ((k : ℝ) * (1 / 2)) := by field_simp
      _ < (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (z (j + 1)).1 :=
          mul_lt_mul_of_pos_left hx_sum (inv_pos.2 hk_pos)
  have hyHat_gt : 1 - ε ^ 2 < yHat k := by
    change 1 - ε ^ 2 < bilinearErgodicY 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0) k
    rw [hy_avg]
    calc 1 - ε ^ 2 = (k : ℝ)⁻¹ * ((k : ℝ) * (1 - ε ^ 2)) := by field_simp
      _ < (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (z (j + 1)).2 :=
          mul_lt_mul_of_pos_left hy_sum (inv_pos.2 hk_pos)
  refine ⟨rfl, ?_, by positivity⟩
  calc (1 - ε ^ 2) / 2 = (1 / 2) * (1 - ε ^ 2) := by ring
    _ < xHat k * yHat k :=
        mul_lt_mul'' hxHat_gt hyHat_gt (by positivity) h1e2.le

/-- Main counterexample conclusion: for `ε ∈ (0, 6 / (2 * π^2))` and constant positive weights
`t_k ≡ t0 > 0`, the ergodic minimax gap `bilinearObj (x̂_{k+1}) 0 - bilinearObj 0 (ŷ_{k+1})`
converges to `bilinearObj 0 0 = 0`, whereas the ergodic function values
`bilinearObj (x̂_{k+1}) (ŷ_{k+1})` do not converge to `bilinearObj 0 0 = 0`. -/
theorem example_counterexample_assump2_not_tendsto {ε t0 : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (ht0 : 0 < t0) :
    let xHat := bilinearErgodicX 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0)
    let yHat := bilinearErgodicY 1 1 (fun _ ↦ ε) (counterexampleAssump2Tau ε)
      (fun _ ↦ ε) (fun _ ↦ t0)
    Tendsto (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) 0 - bilinearObj 0 (yHat (k + 1)))
        atTop (𝓝 (bilinearObj 0 0)) ∧
      ¬ Tendsto (fun k : ℕ ↦ bilinearObj (xHat (k + 1)) (yHat (k + 1)))
        atTop (𝓝 (bilinearObj 0 0)) := by
  intro xHat yHat
  refine ⟨example_counterexample_minimax_gap_tendsto _ _ _ t0, fun hlim ↦ ?_⟩
  have hpos : bilinearObj 0 0 < (1 - ε ^ 2) / 2 := by
    rw [bilinearObj_apply, mul_zero]
    exact (example_counterexample_assump2_ergodic_gt hε ht0 (Nat.succ_pos 0)).2.2
  have hev := hlim.eventually (Iio_mem_nhds hpos)
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨hval, hgt, -⟩ := example_counterexample_assump2_ergodic_gt hε ht0 (Nat.succ_pos k)
  change bilinearObj (xHat (k + 1)) (yHat (k + 1)) = xHat (k + 1) * yHat (k + 1) at hval
  change (1 - ε ^ 2) / 2 < xHat (k + 1) * yHat (k + 1) at hgt
  linarith [mem_Iio.1 hk]

end Papers.arxiv_2310_20146
