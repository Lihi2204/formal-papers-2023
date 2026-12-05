module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_12912.ArmijoConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Complexity, Counterexample, and Convex Rate for Armijo Step Sizes

This module formalizes **Theorem 13** and **Remark 2** from Subsection 4.1 of P. B. Assunção, O.
P. Ferreira, and L. F.
Prudente, *A generalized conditional gradient method for multiobjective composite optimization
problems* (`arXiv:2302.12912v1`):

- Objective and gradient evaluation counters `armijoFunEvals` and `armijoGradEvals`.
- **Theorem 13**: gradient-evaluation bound (`armijoGradEvals_le`),
  repaired function-evaluation bounds (`armijoFunEvals_le_of_le_inv` for `γ ε ≤ 1 / ω₂` and
  unconditional `armijoFunEvals_le_max`), combined tolerance complexity
  (`armijoEvalComplexity_repaired`), asymptotic `=O(ε⁻²)` and `=O(|ln ε| ε⁻²)` rates as `ε → 0⁺`
  (`armijoGradBound_isBigO`, `armijoFunBound_isBigO`), and an explicit counterexample showing
  the unguarded source function-evaluation bound can become strictly negative
  (`th_cbas_counterexample`).
- **Remark 2**: faster `O(1/k)` objective rate
  `min_j (f_j(x^k) - f_j(x^*)) ≤ 1 / (ζ γ k)` for `1 ≤ k` under `(A1)`–`(A6)`
  (`armijo_convex_min_sub_le`, `armijo_convex_min_sub_le_ereal`).

## Main declarations

- `Papers.arxiv_2302_12912.armijoFunEvals`, `Papers.arxiv_2302_12912.armijoGradEvals`.
- `Papers.arxiv_2302_12912.armijoGradEvals_le`,
  `Papers.arxiv_2302_12912.armijoFunEvals_le_of_le_inv`,
  `Papers.arxiv_2302_12912.armijoFunEvals_le_max`,
  `Papers.arxiv_2302_12912.armijoEvalComplexity_repaired`,
  `Papers.arxiv_2302_12912.armijoGradBound_isBigO`,
  `Papers.arxiv_2302_12912.armijoFunBound_isBigO`,
  `Papers.arxiv_2302_12912.th_cbas_counterexample`.
- `Papers.arxiv_2302_12912.armijo_convex_min_sub_le`,
  `Papers.arxiv_2302_12912.armijo_convex_min_sub_le_ereal`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Subsection 4.1`, lines 636–688):

- `Theorem 13` (`\label{th:cbas}`, lines 636–649): `armijoFunEvals`, `armijoGradEvals`,
  `armijoGradEvals_le`, `armijoFunEvals_le_of_le_inv`, `armijoFunEvals_le_max`,
  `armijoEvalComplexity_repaired`, `armijoGradBound_isBigO`, `armijoFunBound_isBigO`,
  `th_cbas_counterexample`.
- `Remark 2` (`\label{des.teo.mos.1}`, lines 652–688): `armijo_convex_min_sub_le`,
  `armijo_convex_min_sub_le_ereal`.

## Formalization Notes

- In `Theorem 13` (`\label{th:cbas}`, lines 636–649), for `ε > 0` with `γ * ε > 1 / ω₂`, the factor
  `1 + ln(γ ε) / ln(ω₂)` is negative, yielding a negative function-evaluation bound when
  `|θ(x^0)| ≤ ε` and `f_{j*}(x^0) > f_{j*}^{inf}` (`th_cbas_counterexample`). Requiring
  `γ * ε ≤ 1 / ω₂` or clamping with `max 1 (1 + ln(γ ε) / ln(ω₂))` repairs the bound.
- In `Remark 2`, `(A1)`–`(A3)` remain standing alongside `(A4)`–`(A6)`
  and `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Evaluation complexity, asymptotics, and counterexample (Theorem 13) -/

section EvalCounts

/-- Total scalar objective evaluations `f_1, ..., f_m` performed by Algorithm 1 with Armijo line
search up to reaching iteration `K`: `m` evaluations at `x^0` plus `m * (ℓ_i + 1)` at each outer
step `i < K`. -/
def armijoFunEvals (m : ℕ) (innerSteps : ℕ → ℕ) (K : ℕ) : ℕ :=
  m * (1 + ∑ i ∈ Finset.range K, (innerSteps i + 1))

/-- Definitional formula for `armijoFunEvals`. -/
theorem armijoFunEvals_def (m : ℕ) (innerSteps : ℕ → ℕ) (K : ℕ) :
    armijoFunEvals m innerSteps K = m * (1 + ∑ i ∈ Finset.range K, (innerSteps i + 1)) := rfl

/-- Total scalar gradient evaluations `∇h_1, ..., ∇h_m` performed by Algorithm 1 up to reaching
iteration `K`: `m * (K + 1)`. -/
def armijoGradEvals (m : ℕ) (K : ℕ) : ℕ := m * (K + 1)

/-- Definitional formula for `armijoGradEvals`. -/
theorem armijoGradEvals_def (m : ℕ) (K : ℕ) : armijoGradEvals m K = m * (K + 1) := rfl

end EvalCounts

section EvaluationComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

private lemma first_tol_step_le_ncard {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hlt : ∀ i < K, ε < |gapFun H G (x i)|) :
    (K : ℝ) ≤ ((maxInitObj H G (x 0) - minInfObj H G) /
      (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) := by
  have hfin := armijo_bad_steps_finite hH hGLip hHLip hΩ hTraj hε
  have hcard : K ≤ hfin.toFinset.card := by
    simpa using Finset.card_le_card (fun i hi ↦ hfin.mem_toFinset.2 (hlt i (Finset.mem_range.1 hi)))
  have hle_ncard : (K : ℝ) ≤ (({k : ℕ | ε < |gapFun H G (x k)|}).ncard : ℝ) := by
    rw [show {k : ℕ | ε < |gapFun H G (x k)|} = (hfin.toFinset : Set ℕ) from hfin.coe_toFinset.symm,
      Set.ncard_coe_finset]
    exact_mod_cast hcard
  exact hle_ncard.trans (armijo_bad_steps_ncard_le hH hGLip hHLip hΩ hTraj hε)

/-- **Theorem 13 (gradient bound)**: unconditional gradient-evaluation bound up to the first
iterate `K` with `|θ(x^K)| ≤ ε`. -/
theorem armijoGradEvals_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hlt : ∀ i < K, ε < |gapFun H G (x i)|) :
    (armijoGradEvals m K : ℝ) ≤
      (m : ℝ) * (((maxInitObj H G (x 0) - minInfObj H G) /
        (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) := by
  have hK := first_tol_step_le_ncard hH hGLip hHLip hΩ hTraj hε hlt
  rw [armijoGradEvals_def]; push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

/-- **Theorem 13 (repaired function bound, small `ε`)**: under `γ * ε ≤ 1 / ω₂`, guaranteeing
`0 ≤ 1 + ln(γ ε) / ln(ω₂)`, the literal source upper bound holds. -/
theorem armijoFunEvals_le_of_le_inv {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε)
    (hγε : armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε ≤ 1 / ω₂)
    {K : ℕ} (hlt : ∀ i < K, ε < |gapFun H G (x i)|) :
    (armijoFunEvals m innerSteps K : ℝ) ≤
      (m : ℝ) * ((1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂) *
        ((maxInitObj H G (x 0) - minInfObj H G) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  have hlog_ω2_neg := Real.log_neg (hTraj.hω1_pos.trans hTraj.hω12) hTraj.hω2_lt
  have hfactor_nn : 0 ≤ 1 + Real.log (γ * ε) / Real.log ω₂ := by
    have hlog_le := Real.log_le_log (mul_pos hγ_pos hε) hγε
    rw [one_div, Real.log_inv] at hlog_le
    linarith [(le_div_iff_of_neg hlog_ω2_neg).2 (show Real.log (γ * ε) ≤ (-1 : ℝ) * Real.log ω₂
      by linarith)]
  have hsum_inner : 1 + ∑ i ∈ Finset.range K, ((innerSteps i : ℝ) + 1) ≤
      (1 + Real.log (γ * ε) / Real.log ω₂) * (K : ℝ) + 1 := by
    have hsum := Finset.sum_le_sum fun i hi ↦
      armijo_inner_evals_le hH hGLip hHLip hΩ hTraj i hε (hlt i (Finset.mem_range.1 hi))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (K : ℝ)] at hsum; linarith
  have hmul_B := mul_le_mul_of_nonneg_left
    (first_tol_step_le_ncard hH hGLip hHLip hΩ hTraj hε hlt) hfactor_nn
  rw [armijoFunEvals_def]; push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

/-- **Theorem 13 (repaired function bound, general `ε`)**: unconditional function-evaluation
bound for all `ε > 0`, clamping the logarithmic factor below by `1`. -/
theorem armijoFunEvals_le_max {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hlt : ∀ i < K, ε < |gapFun H G (x i)|) :
    (armijoFunEvals m innerSteps K : ℝ) ≤
      (m : ℝ) * (max 1 (1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂) *
        ((maxInitObj H G (x 0) - minInfObj H G) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) := by
  let C := max 1 (1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂)
  have hterm : ∀ i ∈ Finset.range K, (innerSteps i : ℝ) + 1 ≤ C := fun i hi ↦
    (armijo_inner_evals_le hH hGLip hHLip hΩ hTraj i hε (hlt i (Finset.mem_range.1 hi))).trans
      (le_max_right _ _)
  have hsum_inner : 1 + ∑ i ∈ Finset.range K, ((innerSteps i : ℝ) + 1) ≤ C * (K : ℝ) + 1 := by
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (K : ℝ)] at hsum; linarith
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hmul_B := mul_le_mul_of_nonneg_left
    (first_tol_step_le_ncard hH hGLip hHLip hΩ hTraj hε hlt) hC0
  rw [armijoFunEvals_def]; push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

/-- **Theorem 13 (combined `\label{th:cbas}`)**: for every `ε > 0`, Algorithm 1 generates an
iterate `x^K` with `|θ(x^K)| ≤ ε` within the repaired function-evaluation and gradient bounds. -/
theorem armijoEvalComplexity_repaired {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, |gapFun H G (x K)| ≤ ε ∧ (∀ i < K, ε < |gapFun H G (x i)|) ∧
      (armijoFunEvals m innerSteps K : ℝ) ≤
        (m : ℝ) * (max 1 (1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂) *
          ((maxInitObj H G (x 0) - minInfObj H G) /
            (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) ∧
      (armijoGradEvals m K : ℝ) ≤
        (m : ℝ) * (((maxInitObj H G (x 0) - minInfObj H G) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) := by
  classical
  have habs_tend : Tendsto (fun k ↦ |gapFun H G (x k)|) atTop (𝓝 0) := by
    simpa using (armijo_tendsto_gapFun hH hGLip hHLip hΩ hTraj).abs
  have hex : ∃ k : ℕ, |gapFun H G (x k)| ≤ ε := (habs_tend.eventually (Iic_mem_nhds hε)).exists
  let K : ℕ := Nat.find hex
  have hlt : ∀ i < K, ε < |gapFun H G (x i)| := fun i hi ↦ lt_of_not_ge (Nat.find_min hex hi)
  exact ⟨K, Nat.find_spec hex, hlt,
    armijoFunEvals_le_max hH hGLip hHLip hΩ hTraj hε hlt,
    armijoGradEvals_le hH hGLip hHLip hΩ hTraj hε hlt⟩

/-- Asymptotic `O(ε⁻²)` rate of the Theorem 13 gradient-evaluation upper bound as `ε → 0⁺`. -/
theorem armijoGradBound_isBigO {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    (fun ε : ℝ ↦ (m : ℝ) * (((maxInitObj H G (x 0) - minInfObj H G) /
        (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ 1 / ε ^ 2) := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  let B : ℝ := |maxInitObj H G (x 0) - minInfObj H G| / (ζ * γ)
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  have hζγ_pos : 0 < ζ * γ := mul_pos hTraj.hζ0 hγ_pos
  refine Asymptotics.IsBigO.of_bound ((m : ℝ) * (B + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
  have hinv_ge : 1 ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε.1)).2 hε2_le
  have hdiv_le : |maxInitObj H G (x 0) - minInfObj H G| / (ζ * γ) = B := rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg ε))]
  have h1 : |(m : ℝ) * (((maxInitObj H G (x 0) - minInfObj H G) / (ζ * γ)) * (1 / ε ^ 2) + 1)| ≤
      (m : ℝ) * (B * (1 / ε ^ 2) + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg m)
    rw [abs_mul, abs_div, abs_of_pos hζγ_pos, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg ε)),
      abs_one]
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
  have hB : 0 ≤ B := by positivity
  nlinarith

/-- Asymptotic `O(|ln ε| ε⁻²)` rate of the Theorem 13 function-evaluation upper bound as `ε → 0⁺`.
-/
theorem armijoFunBound_isBigO {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    (fun ε : ℝ ↦ (m : ℝ) * (max 1 (1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) /
        Real.log ω₂) * ((maxInitObj H G (x 0) - minInfObj H G) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ |Real.log ε| * (1 / ε ^ 2)) := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  let B : ℝ := |maxInitObj H G (x 0) - minInfObj H G| / (ζ * γ)
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  have hζγ_pos : 0 < ζ * γ := mul_pos hTraj.hζ0 hγ_pos
  have hlogω_neg := Real.log_neg (hTraj.hω1_pos.trans hTraj.hω12) hTraj.hω2_lt
  have hlogω_pos : 0 < |Real.log ω₂| := abs_pos.2 hlogω_neg.ne
  let C1 : ℝ := 1 + |Real.log γ| / |Real.log ω₂| + 1 / |Real.log ω₂|
  have hC1_ge : 1 ≤ C1 := by
    have hnn : 0 ≤ |Real.log γ| / |Real.log ω₂| + 1 / |Real.log ω₂| := by positivity
    dsimp only [C1]; linarith
  refine Asymptotics.IsBigO.of_bound ((m : ℝ) * (C1 * B + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
  have hε_lt1 : ε < 1 := hε.2.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hlog_lt : Real.log ε < -1 := by
    simpa [Real.log_exp] using Real.log_lt_log hε.1 hε.2
  have h1_le_abslog : 1 ≤ |Real.log ε| := by linarith [neg_le_abs (Real.log ε)]
  have hinv_ge : 1 ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε.1)).2 (by nlinarith [hε.1, hε_lt1])
  have h1_le_prod : 1 ≤ |Real.log ε| * (1 / ε ^ 2) := by nlinarith
  have hmax_le : |max 1 (1 + Real.log (γ * ε) / Real.log ω₂)| ≤ C1 * |Real.log ε| := by
    have hlog_mul : Real.log (γ * ε) = Real.log γ + Real.log ε :=
      Real.log_mul hγ_pos.ne' hε.1.ne'
    have h2 : |1 + Real.log (γ * ε) / Real.log ω₂| ≤ C1 * |Real.log ε| := by
      have htri : |1 + Real.log (γ * ε) / Real.log ω₂| ≤
          1 + (|Real.log γ| + |Real.log ε|) / |Real.log ω₂| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_div, hlog_mul]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_add_le _ _) hlogω_pos.le)
      have hrew : 1 + (|Real.log γ| + |Real.log ε|) / |Real.log ω₂| =
          (1 + |Real.log γ| / |Real.log ω₂|) + (1 / |Real.log ω₂|) * |Real.log ε| := by ring
      have hmul1 : 1 + |Real.log γ| / |Real.log ω₂| ≤
          (1 + |Real.log γ| / |Real.log ω₂|) * |Real.log ε| :=
        le_mul_of_one_le_right (by positivity) h1_le_abslog
      dsimp only [C1]; linarith
    have hmax_abs : |max 1 (1 + Real.log (γ * ε) / Real.log ω₂)| =
        max 1 (1 + Real.log (γ * ε) / Real.log ω₂) :=
      abs_of_nonneg (zero_le_one.trans (le_max_left _ _))
    rw [hmax_abs]
    exact max_le (by nlinarith) ((le_abs_self _).trans h2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg zero_le_one (sq_nonneg ε)))]
  have hLHS : |(m : ℝ) * (max 1 (1 + Real.log (γ * ε) / Real.log ω₂) *
        ((maxInitObj H G (x 0) - minInfObj H G) / (ζ * γ)) * (1 / ε ^ 2) + 1)| ≤
      (m : ℝ) * (C1 * |Real.log ε| * B * (1 / ε ^ 2) + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg m)
    rw [abs_one, abs_mul, abs_mul, abs_div, abs_of_pos hζγ_pos,
      abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg ε))]
    have : |max 1 (1 + Real.log (γ * ε) / Real.log ω₂)| * B * (1 / ε ^ 2) ≤
        C1 * |Real.log ε| * B * (1 / ε ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax_le (by positivity))
        (by positivity)
    exact add_le_add this le_rfl
  rw [show (m : ℝ) * (C1 * B + 1) * (|Real.log ε| * (1 / ε ^ 2)) =
      (m : ℝ) * ((C1 * B + 1) * (|Real.log ε| * (1 / ε ^ 2))) by ring]
  refine hLHS.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
  have hC1B : 0 ≤ C1 * B := by positivity
  have hring : C1 * |Real.log ε| * B * (1 / ε ^ 2) + 1 =
      (C1 * B) * (|Real.log ε| * (1 / ε ^ 2)) + 1 := by ring
  rw [hring]
  nlinarith [h1_le_prod]

private lemma convexOn_norm_sq_univ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ConvexOn ℝ univ (fun x : V ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm_ab : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
    ring
  have hnorm_sub := norm_sub_sq_real x y
  have ha1 : a ^ 2 = a * (1 - b) := by rw [← hab]; ring
  have hb1 : b ^ 2 = b * (1 - a) := by rw [← hab]; ring
  have hnn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)
  simp only [smul_eq_mul]; nlinarith

private lemma cbas_hasGrad (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      if j = 0 then ‖y‖ ^ 2 + 10000 else ‖y‖ ^ 2) ((2 : ℝ) • z) z := by
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) ((2 : ℝ) • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hd0 using 1; ext v; simp
  fin_cases j
  · exact (hd.add_const (10000 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma cbas_gap_eval (y : EuclideanSpace ℝ (Fin 1)) (hy0 : 0 < y 0) (hy1 : y 0 ≤ 1) :
    let G := indicatorVec (m := 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    let H : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun z j ↦ if j = 0 then ‖z‖ ^ 2 + 10000 else ‖z‖ ^ 2
    let hG := hasProperConvexLscPart_indicatorVec_of_compact (m := 2)
      ⟨0, mem_closedBall_self zero_le_one⟩ (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    let hDom := hasConvexCompactDom_indicatorVec (m := 2)
      ⟨0, mem_closedBall_self zero_le_one⟩ (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    gapFun H G y = -2 * y 0 * (1 + y 0) ∧
      gapMinimizer H hG hDom y = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
  intro G H hG hDom
  let uMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have huMin_mem : uMin ∈ vecEffDom G := by
    rw [vecEffDom_indicatorVec, mem_closedBall_zero_iff, hnorm_eq]; simp [uMin]
  have hy_mem : y ∈ vecEffDom G := by
    rw [vecEffDom_indicatorVec, mem_closedBall_zero_iff, hnorm_eq, abs_of_pos hy0]; exact hy1
  have hinner_eval : ∀ u : EuclideanSpace ℝ (Fin 1),
      ⟪(2 : ℝ) • y, u - y⟫ = 2 * y 0 * (u 0 - y 0) := fun u ↦ by
    rw [real_inner_smul_left, PiLp.inner_apply]; simp [Finset.univ_unique]; ring
  have hsubObj_eval : ∀ u ∈ vecEffDom G, gapSubObj H G y u = 2 * y 0 * (u 0 - y 0) := by
    intro u hu
    have hyC : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simpa [G] using hy_mem
    have huC : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simpa [G] using hu
    have hfun_eq : (fun j : Fin 2 ↦ (G u j).toReal - (G y j).toReal +
        ⟪gradient (fun z ↦ H z j) y, u - y⟫) = fun _ ↦ 2 * y 0 * (u 0 - y 0) := by
      ext j; dsimp only [G]
      rw [indicatorVec_of_mem huC, indicatorVec_of_mem hyC, EReal.toReal_zero, sub_zero, zero_add,
        (cbas_hasGrad y j).gradient, hinner_eval u]
    rw [gapSubObj_def, hfun_eq]; simp
  have huMin_min : IsMinOn (gapSubObj H G y) (vecEffDom G) uMin := fun u hu ↦ by
    change gapSubObj H G y uMin ≤ gapSubObj H G y u
    rw [hsubObj_eval u hu, hsubObj_eval uMin huMin_mem]
    have hu0 := (abs_le.1 (by rwa [vecEffDom_indicatorVec, mem_closedBall_zero_iff,
      hnorm_eq] at hu)).1
    exact mul_le_mul_of_nonneg_left (by linarith [show uMin 0 = -1 from rfl]) (by linarith)
  have hgap_val : gapFun H G y = -2 * y 0 * (1 + y 0) := by
    rw [gapFun_eq_of_isMinOn huMin_mem huMin_min, hsubObj_eval uMin huMin_mem]
    change 2 * y 0 * (-1 - y 0) = _; ring
  have hp_val := gapFun_eq_gapSubObj_gapMinimizer (H := H) hG hDom y
  rw [hgap_val, hsubObj_eval _ (gapMinimizer_mem hG hDom y)] at hp_val
  refine ⟨hgap_val, ?_⟩
  ext i; fin_cases i
  have hp0 : (gapMinimizer H hG hDom y).ofLp 0 = -1 := by nlinarith
  simpa [uMin] using hp0

/-- **Exact counterexample to the unguarded evaluation bound in Theorem 13**: there exist a
concrete problem on `EuclideanSpace ℝ (Fin 1)` with `m = 2` satisfying `(A1)`–`(A6)` and an
infinite Armijo trajectory `(x^k, λ_k, ℓ_k)` with `ζ = 1/2`, `ω₁ = 1/4`, `ω₂ = 1/2`, `Ω = 2`,
and `ε = 128`, such that `|θ(x^0)| ≤ ε`, yet the source function-evaluation upper bound
`m * ((1 + ln(γ ε) / ln(ω₂)) * ((f_{j*}(x^0) - f_{j*}^{inf}) / (ζ γ)) * (1 / ε^2) + 1)`
is strictly negative while `armijoFunEvals 2 innerSteps 0 = 2 > 0`. -/
theorem th_cbas_counterexample :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → Fin 2 → EReal)
      (H : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
      (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H)
      (Ω ζ ω₁ ω₂ : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → ℝ) (innerSteps : ℕ → ℕ)
      (ε : ℝ), HasDiffSmoothPart H ∧ HasConvexSmoothPart H ∧ DiamBound G Ω ∧
      IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps ∧
      0 < ε ∧ |gapFun H G (x 0)| ≤ ε ∧
      (2 : ℝ) * ((1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂) *
        ((maxInitObj H G (x 0) - minInfObj H G) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) + 1) < 0 ∧
      0 < (armijoFunEvals 2 innerSteps 0 : ℝ) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let G : EuclideanSpace ℝ (Fin 1) → Fin 2 → EReal := indicatorVec C
  let H : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun z j ↦ if j = 0 then ‖z‖ ^ 2 + 10000 else ‖z‖ ^ 2
  have hC_ne : C.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hH : HasDiffSmoothPart H := ⟨fun j ↦ by
    have hnsq : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    fin_cases j <;> [simpa [H] using (hnsq.add contDiff_const).of_le le_top;
      simpa [H] using hnsq.of_le le_top]⟩
  have hG := hasProperConvexLscPart_indicatorVec_of_compact (m := 2) hC_ne
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  have hDom := hasConvexCompactDom_indicatorVec (m := 2) hC_ne
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  let hGLip : HasLipschitzPart G := indicatorVecHasLipschitzPart 2 C
  let hHLip : HasLipschitzGradPart H :=
    { lipConst := fun _ ↦ 2, lipConst_pos := fun _ ↦ zero_lt_two
      lipschitzGrad := fun j ↦ ⟨zero_le_two, fun z ↦ by
        dsimp only [H]
        rw [(cbas_hasGrad z j).gradient]; exact (cbas_hasGrad z j).hasFDerivAt, fun z w ↦ by
        dsimp only [H]
        rw [(cbas_hasGrad z j).gradient, (cbas_hasGrad w j).gradient, ← smul_sub, norm_smul,
          Real.norm_of_nonneg zero_le_two]⟩ }
  have hHconv : HasConvexSmoothPart H := ⟨fun j ↦ by
    fin_cases j
    · exact (convexOn_norm_sq_univ.add (convexOn_const (10000 : ℝ) convex_univ)).congr
        fun z _ ↦ by simp [H]
    · simpa [H] using convexOn_norm_sq_univ⟩
  have hΩ : DiamBound G 2 :=
    ⟨zero_lt_two, by rw [vecEffDom_indicatorVec]; simpa using Metric.diam_closedBall zero_le_one⟩
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hρ_le : gradSupNorm H G ≤ 2 := by
    refine csSup_le ⟨0, 0, by rw [vecEffDom_indicatorVec]; exact mem_closedBall_self zero_le_one,
      0, by dsimp only [H]; rw [(cbas_hasGrad 0 0).gradient]; simp⟩ ?_
    rintro r ⟨z, hz, j, rfl⟩
    rw [vecEffDom_indicatorVec, mem_closedBall_zero_iff] at hz
    dsimp only [H]
    rw [(cbas_hasGrad z j).gradient, norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
  have hγ_eq : armijoGamma H G hGLip hHLip 2 (1 / 2) (1 / 4) = 1 / 32 := by
    have hlg1 : maxLipNonSmooth hGLip = 1 :=
      maxLipNonSmooth_indicatorVec 2 C
    rw [armijoGamma_def, hlg1, show maxLipGrad hHLip = 2 by simp [maxLipGrad_def, hHLip]]
    have hρ_nn := gradSupNorm_nonneg hH hDom
    have hfirst : (1 / 32 : ℝ) ≤ 1 / ((gradSupNorm H G + 1) * 2) :=
      (le_div_iff₀ (by linarith)).2 (by linarith)
    rw [show 2 * (1 / 4 : ℝ) * (1 - 1 / 2) / (2 * 2 ^ 2) = 1 / 32 by norm_num, min_eq_right hfirst]
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt 2 / 4)
  have hx0_val : x0 0 = Real.sqrt 2 / 4 := rfl
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx0_pos : 0 < x0 0 := by rw [hx0_val]; positivity
  have hx0_le : x0 0 ≤ 1 / 2 := by rw [hx0_val]; linarith
  have hx0_mem : x0 ∈ vecEffDom G := by
    rw [vecEffDom_indicatorVec, mem_closedBall_zero_iff, hnorm_eq, abs_of_pos hx0_pos]; linarith
  have hstep_choice : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < y 0 → y 0 ≤ 1 / 2 →
      ∀ q1 q2 : ℚ, q1 ≠ 0 → y 0 = (q1 : ℝ) * Real.sqrt 2 + (q2 : ℝ) →
      ∃ ℓ : ℕ, ∃ lam : ℝ,
        IsArmijoLineSearchStep H G hG hDom (1 / 2) (1 / 4) (1 / 2) y lam ℓ ∧
        let y' := y + lam • gapDir H hG hDom y
        0 < y' 0 ∧ y' 0 ≤ 1 / 2 ∧
          ∃ q1' q2' : ℚ, q1' ≠ 0 ∧ y' 0 = (q1' : ℝ) * Real.sqrt 2 + (q2' : ℝ) := by
    intro y hy_pos hy_le q1 q2 hq1 hy_eq
    have hy_mem : y ∈ vecEffDom G := by
      rw [vecEffDom_indicatorVec, mem_closedBall_zero_iff, hnorm_eq, abs_of_pos hy_pos]; linarith
    obtain ⟨hgap_y, hmin_y⟩ := cbas_gap_eval y hy_pos (by linarith)
    obtain ⟨ηBar, hηBar0, _, hηBar_step⟩ := exists_armijo_step_interval hH hG hDom
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hy_mem
      (by rw [hgap_y]; nlinarith)
    let η : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num) : Tendsto η atTop (𝓝 0)).eventually (Iic_mem_nhds hηBar0)).exists
    have hexN : ∃ i : ℕ, IsArmijoStep H G hG hDom (1 / 2) y (η i) :=
      ⟨N, hηBar_step (η N) ⟨by positivity, hN⟩⟩
    classical
    let ℓ : ℕ := Nat.find hexN; let lam : ℝ := η ℓ
    have hls : IsArmijoLineSearchStep H G hG hDom (1 / 2) (1 / 4) (1 / 2) y lam ℓ :=
      ⟨by norm_num, by norm_num, by norm_num, η, pow_zero _, fun i _ ↦ by
        dsimp only [η]; rw [pow_succ']
        constructor <;> linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i],
        fun i hi ↦ Nat.find_min hexN hi, Nat.find_spec hexN, rfl⟩
    have hy'_mem := hls.isArmijoStep.step_mem_vecEffDom hy_mem
    have hy'_eval : (y + lam • gapDir H hG hDom y) 0 = y 0 - lam * (1 + y 0) := by
      have hmin0 : gapMinimizer H hG hDom y 0 = -1 := by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmin_y
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gapDir_def, PiLp.sub_apply, hmin0]
      ring
    have hcoord1 := hls.isArmijoStep.coord_le_add_gapFun hy_mem 1
    have hyC : y ∈ C := by simpa [G] using hy_mem
    have hy'C : y + lam • gapDir H hG hDom y ∈ C := by simpa [G] using hy'_mem
    have hleft : compositeObjVec H G (y + lam • gapDir H hG hDom y) 1 =
        (y 0 - lam * (1 + y 0)) ^ 2 := by
      dsimp only [compositeObjVec_apply, H, G]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, indicatorVec_of_mem hy'C,
        EReal.toReal_zero, add_zero, hnorm_eq, sq_abs, hy'_eval]
    have hright : compositeObjVec H G y 1 + (1 / 2 : ℝ) * lam * gapFun H G y =
        y 0 ^ 2 - lam * y 0 * (1 + y 0) := by
      dsimp only [compositeObjVec_apply, H, G]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, indicatorVec_of_mem hyC,
        EReal.toReal_zero, add_zero, hnorm_eq, sq_abs, hgap_y]; ring
    have hlam_le_frac : lam * (1 + y 0) ≤ y 0 := by
      have hfac : lam * (1 + y 0) * (lam * (1 + y 0) - y 0) ≤ 0 := by nlinarith
      linarith [nonpos_of_mul_nonpos_right hfac (mul_pos hls.lam_pos (by linarith))]
    have hlam_lt1 : lam < 1 :=
      lt_of_mul_lt_mul_right (show lam * (1 + y 0) < 1 * (1 + y 0) by nlinarith) (by linarith)
    let r : ℚ := (1 / 2 : ℚ) ^ ℓ
    have hlam_r : lam = (r : ℝ) := by simp [lam, η, r]
    have hr1 : 1 - r ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (hlam_r ▸ hlam_lt1) : r < 1).ne'
    have hy'_ne : (y + lam • gapDir H hG hDom y) 0 ≠ 0 := fun hzero ↦ by
      rw [hy'_eval, hlam_r] at hzero
      have hy_rat : y 0 = ((r / (1 - r) : ℚ) : ℝ) := by
        push_cast; exact (eq_div_iff (by exact_mod_cast hr1)).2 (by linarith)
      rw [hy_eq] at hy_rat; push_cast at hy_rat
      have hsqrt_rat : Real.sqrt 2 = (((r / (1 - r) - q2) / q1 : ℚ) : ℝ) := by
        push_cast; exact (eq_div_iff (by exact_mod_cast hq1)).2 (by linarith)
      exact absurd ⟨(r / (1 - r) - q2) / q1, hsqrt_rat.symm⟩ irrational_sqrt_two
    refine ⟨ℓ, lam, hls, lt_of_le_of_ne (by rw [hy'_eval]; linarith) hy'_ne.symm,
      by rw [hy'_eval]; nlinarith [hls.lam_pos], (1 - r) * q1, (1 - r) * q2 - r,
      mul_ne_zero hr1 hq1, ?_⟩
    rw [hy'_eval, hy_eq, hlam_r]; push_cast; ring
  let State := {y : EuclideanSpace ℝ (Fin 1) // 0 < y 0 ∧ y 0 ≤ 1 / 2 ∧
    ∃ q1 q2 : ℚ, q1 ≠ 0 ∧ y 0 = (q1 : ℝ) * Real.sqrt 2 + (q2 : ℝ)}
  let s0 : State := ⟨x0, hx0_pos, hx0_le, 1 / 4, 0, by norm_num, by rw [hx0_val]; norm_num; ring⟩
  let nextState : State → State × ℝ × ℕ := fun s ↦
    let hq := s.2.2.2
    let ex := hstep_choice s.1 s.2.1 s.2.2.1 (Classical.choose hq)
      (Classical.choose (Classical.choose_spec hq))
      (Classical.choose_spec (Classical.choose_spec hq)).1
      (Classical.choose_spec (Classical.choose_spec hq)).2
    let spec := Classical.choose_spec (Classical.choose_spec ex)
    (⟨s.1 + Classical.choose (Classical.choose_spec ex) • gapDir H hG hDom s.1,
      spec.2.1, spec.2.2.1, spec.2.2.2⟩, Classical.choose (Classical.choose_spec ex),
      Classical.choose ex)
  let stateAt : ℕ → State := Nat.rec s0 fun _ s ↦ (nextState s).1
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (stateAt k).1
  let lam : ℕ → ℝ := fun k ↦ (nextState (stateAt k)).2.1
  let innerSteps : ℕ → ℕ := fun k ↦ (nextState (stateAt k)).2.2
  have hTraj : IsArmijoTraj H G hG hDom (1 / 2) (1 / 4) (1 / 2) x lam innerSteps :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hx0_mem, fun k ↦ by
      have hk := (stateAt k).2
      rw [(cbas_gap_eval (x k) hk.1 (by linarith [hk.2.1])).1]; nlinarith [hk.1],
      fun _ ↦ rfl, fun k ↦ by
      let hq := (stateAt k).2.2.2
      exact (Classical.choose_spec (Classical.choose_spec (hstep_choice (stateAt k).1
        (stateAt k).2.1 (stateAt k).2.2.1 (Classical.choose hq)
        (Classical.choose (Classical.choose_spec hq))
        (Classical.choose_spec (Classical.choose_spec hq)).1
        (Classical.choose_spec (Classical.choose_spec hq)).2))).1⟩
  have hx0_state : x 0 = x0 := rfl
  have hgap0_abs : |gapFun H G (x 0)| ≤ 128 := by
    rw [hx0_state, (cbas_gap_eval x0 hx0_pos (by linarith)).1, hx0_val,
      abs_of_neg (by nlinarith)]; nlinarith
  have hmax0 : 10000 ≤ maxInitObj H G (x 0) := by
    have hx0_C : x 0 ∈ C := by rw [hx0_state]; simpa [G] using hx0_mem
    have h0 : 10000 ≤ compositeObjVec H G (x 0) 0 := by
      dsimp only [compositeObjVec_apply, H, G]
      rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, indicatorVec_of_mem hx0_C,
        EReal.toReal_zero, add_zero]
      linarith [sq_nonneg ‖x 0‖]
    exact h0.trans (compositeObjVec_le_maxInitObj H G (x 0) 0)
  have hmin_inf : minInfObj H G = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ vecEffDom G := by
      rw [vecEffDom_indicatorVec]; exact mem_closedBall_self zero_le_one
    have hle0 : minInfObj H G ≤ 0 := by
      have h1 := minInfObj_le hH hG hDom 1 h0_mem
      dsimp only [compositeObjVec_apply, H, G] at h1
      rw [ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero,
        indicatorVec_of_mem (mem_closedBall_self zero_le_one)] at h1
      simpa using h1
    have hge0 : 0 ≤ minInfObj H G := by
      rw [minInfObj_def]
      refine Finset.le_inf' _ _ fun j _ ↦ le_csInf ⟨compositeObjVec H G 0 j, 0, h0_mem, rfl⟩ ?_
      rintro y ⟨z, hz, rfl⟩
      rw [vecEffDom_indicatorVec] at hz; dsimp only [compositeObjVec_apply, H, G]
      rw [indicatorVec_of_mem hz, EReal.toReal_zero, add_zero]; split_ifs <;> positivity
    exact le_antisymm hle0 hge0
  have hlog_eq : Real.log (armijoGamma H G hGLip hHLip 2 (1 / 2) (1 / 4) * 128) /
      Real.log (1 / 2) = -2 := by
    rw [hγ_eq, show (1 / 32 : ℝ) * 128 = 2 ^ 2 by norm_num,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_pow, Real.log_inv]
    field_simp [(Real.log_pos one_lt_two).ne']; norm_num
  refine ⟨G, H, hG, hDom, hGLip, hHLip, 2, 1 / 2, 1 / 4, 1 / 2,
    x, lam, innerSteps, 128, hH, hHconv, hΩ, hTraj, by norm_num, hgap0_abs, ?_,
    by simp [armijoFunEvals_def]⟩
  rw [hlog_eq, hγ_eq, hmin_inf]
  norm_num
  linarith

end EvaluationComplexity

/-! ### Faster objective rate under smooth convexity `(A6)` (Remark 2) -/

section ConvexSmoothRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- **Remark 2**: under `(A1)`–`(A6)`, if `f_j(x^k) → f_j(xStar)` for
all `j` at some `xStar ∈ vecEffDom G`, then `min_j (f_j(x^k) - f_j(xStar)) ≤ 1 / (ζ γ k)` for
all `k ≥ 1`. -/
theorem armijo_convex_min_sub_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) (hHconv : HasConvexSmoothPart H)
    {Ω ζ ω₁ ω₂ : ℝ} (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps)
    {xStar : E} (hxStar_mem : xStar ∈ vecEffDom G)
    (hxStar_lim : ∀ j : Fin m,
      Tendsto (fun k ↦ compositeObjVec H G (x k) j) atTop (𝓝 (compositeObjVec H G xStar j)))
    {k : ℕ} (hk : 1 ≤ k) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j) ≤
      1 / (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * (k : ℝ)) := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  let a : ℕ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty
    fun j ↦ compositeObjVec H G (x t) j - compositeObjVec H G xStar j
  have hζγ_pos := mul_pos hTraj.hζ0 (armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos)
  have ha_nn : ∀ t : ℕ, 0 ≤ a t := fun t ↦ by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ compositeObjVec H G (x t) j - compositeObjVec H G xStar j)
    change a t = compositeObjVec H G (x t) j - compositeObjVec H G xStar j at hj; rw [hj]
    exact sub_nonneg.2 ((hTraj.antitone_compositeObjVec j).le_of_tendsto (hxStar_lim j) t)
  have ha_step : ∀ t : ℕ, ζ * γ * a t ^ 2 ≤ a t - a (t + 1) := fun t ↦ by
    have hcoord_ge : ∀ j : Fin m, (G xStar j).toReal - (G (x t) j).toReal +
          ⟪gradient (fun y ↦ H y j) (x t), xStar - x t⟫ ≤
        compositeObjVec H G xStar j - compositeObjVec H G (x t) j := fun j ↦ by
      have hh := (hHconv.convexOn j).add_inner_le_of_hasFDerivAt
        (hH.hasGradientAt j (x t)).hasFDerivAt xStar
      simp only [compositeObjVec_apply]; linarith
    have hgap_le : gapFun H G (x t) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G xStar j - compositeObjVec H G (x t) j) :=
      (gapFun_le_gapSubObj hG hDom (x t) hxStar_mem).trans (Finset.sup'_le _ _ fun j _ ↦
        (hcoord_ge j).trans (Finset.le_sup' (fun i ↦
          compositeObjVec H G xStar i - compositeObjVec H G (x t) i) (Finset.mem_univ j)))
    obtain ⟨j1, _, hj1⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ compositeObjVec H G (x t) j - compositeObjVec H G xStar j)
    change a t = compositeObjVec H G (x t) j1 - compositeObjVec H G xStar j1 at hj1
    have hsup_eq_neg : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G xStar j - compositeObjVec H G (x t) j) = -a t :=
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
        have := Finset.inf'_le (fun i ↦ compositeObjVec H G (x t) i - compositeObjVec H G xStar i)
          (Finset.mem_univ j)
        change a t ≤ _ at this; linarith)
        (by linarith [Finset.le_sup' (fun i ↦
          compositeObjVec H G xStar i - compositeObjVec H G (x t) i) (Finset.mem_univ j1)])
    have ha_le_abs : a t ≤ |gapFun H G (x t)| := by
      rw [abs_of_neg (hTraj.gap_neg t)]; linarith [hsup_eq_neg ▸ hgap_le]
    have ha1_le := Finset.inf'_le (fun i ↦ compositeObjVec H G (x (t + 1)) i -
      compositeObjVec H G xStar i) (Finset.mem_univ j1)
    have hdesc := (armijo_sq_gap_descent hH hGLip hHLip hΩ hTraj t j1).2
    have hmul_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha_nn t) ha_le_abs 2) hζγ_pos.le
    linarith
  exact ((polyak_quadratic_recurrence hζγ_pos hk (fun t _ ↦ ha_nn t)
    (fun t _ ↦ ha_step t)).2).le

/-- **Remark 2** (`\label{des.teo.mos.1}`, extended-real limit assumption): taking
`F(x^k) → F(xStar)` in `(Fin m → EReal)`. -/
theorem armijo_convex_min_sub_le_ereal {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) (hHconv : HasConvexSmoothPart H)
    {Ω ζ ω₁ ω₂ : ℝ} (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps)
    {xStar : E} (hxStar_mem : xStar ∈ vecEffDom G)
    (hxStar_lim : Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop
      (𝓝 (erealCompositeObjVec H G xStar)))
    {k : ℕ} (hk : 1 ≤ k) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j) ≤
      1 / (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * (k : ℝ)) := by
  refine armijo_convex_min_sub_le hH hGLip hHLip hHconv hΩ hTraj hxStar_mem (fun j ↦ ?_) hk
  have hj := (tendsto_pi_nhds.1 hxStar_lim) j
  have heq : (fun k ↦ erealCompositeObjVec H G (x k) j) =
      fun k ↦ ((compositeObjVec H G (x k) j : ℝ) : EReal) :=
    funext fun k ↦ erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hTraj.mem_vecEffDom k) j
  rw [heq, erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hxStar_mem j] at hj
  exact EReal.tendsto_coe.1 hj

end ConvexSmoothRate

end Papers.arxiv_2302_12912
