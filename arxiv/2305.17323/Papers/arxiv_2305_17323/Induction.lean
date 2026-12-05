/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.AssumptionC
public import Papers.arxiv_2305_17323.Equivalence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Primal Induction Lemma and Product-Measure Integrability (`arXiv:2305.17323`)

Formalizes the primal half of Section 3.2 of Grimmer–Li (*Some Primal-Dual Theory for
Subgradient Methods for Strongly Convex Optimization*):

1. **Cumulative curvature, primal regularizer subgradients, and unnormalized residuals**:
   `totalCurv` (`w_{k-1}`), `primalRegSubgrad` (`n_k` from the primal proximal step),
   `unnormDistSq` (`R_k(y)` from `(eq:Rk-definition)`), and `unnormDualResidual` (`D_k` from
   `(eq:Dk-definition)`), together with quadratic growth bounds `neg_div_le_switchGap_*` and
   `switchGap_abs_le` (`prop:exp-bound` Part 1).
2. **Product-measure `L²`/`L¹` integrability**:
   inductive `Measure.infinitePi` integrability (`integrable_primalIter_sub_norm_sq`,
   `integrable_primalIter_sub_norm`, `integrable_switchGap_primalIter`,
   `integrable_g_add_norm_sq_primalIter`, `integrable_g_norm_sq_primalIter`) derived directly
   from Assumptions A and C without external integrability hypotheses.
3. **Primal induction lemma (`lem:switching-proximal-primal-induction`)**:
   both one-step conditional expectation bounds over `μ₀` (without second-countability) and the
   product-measure recurrence `primalInductionStep` for `y ∈ {xOpt, xSL}`.

## Main declarations
- `totalCurv`, `primalRegSubgrad`, `unnormDistSq`, `unnormDualResidual`,
  `dualQuadModel_dualIter_eq_primalIter`.
- `neg_div_le_switchGap_zero`, `neg_div_le_switchGap_of_ne_zero`, `neg_div_le_switchGap_of_pos`,
  `norm_integral_add_sq_le_of_quadGrowth`, `switchGap_le_add_abs_mul_norm`, `switchGap_abs_le`,
  `switchGap_abs_le_of_subdifferential`.
- `norm_primalStep_sub_sq_le_of_eq_zero`, `norm_primalStep_sub_sq_eq_of_ne_zero`,
  `integrable_norm_primalStep_sub_sq`, `primalStep_norm_sq_integral_le`, `primalInductionStep_cond`.
- `integrable_primalIter_sub_norm_sq`, `integrable_primalIter_sub_norm`,
  `integrable_switchGap_primalIter`, `integrable_g_add_norm_sq_primalIter`,
  `integrable_g_norm_sq_primalIter`, `primalInductionStep`.
- `hasSubgradQuadGrowthAt_dirac_of_le`, `primalInductionStep_det`,
  `primalInductionStep_det_zero_reg`.

## Source correspondence
Section 3.2 of `super-results.tex`: `(eq:Rk-definition)`,
`(eq:Dk-definition)`, `prop:exp-bound` (Part 1, `|δ_k(y)|`), and
`lem:switching-proximal-primal-induction`.

## Formalization notes
None (`switchGap_abs_le` states the denominator positivity guard `0 < L₁` for `L₀² / L₁`, while
`switchGap_le_add_abs_mul_norm` and `switchGap_abs_le_of_subdifferential` cover all `L₁ ≥ 0`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Curvature weights, primal regularizer subgradients, and unnormalized residuals -/

section Defs

variable {m : ℕ} {H Ω : Type*}

/-- Cumulative curvature weight `μ * ∑ i < k, lam i` (`totalCurv ... 0 = 0`,
`totalCurv ... (k + 1) = w_k`). -/
def totalCurv (lam : ℕ → ℝ) (μ : ℝ) (k : ℕ) : ℝ := μ * totalDualWeight lam k

/-- Definitional unfolding of `totalCurv`. -/
theorem totalCurv_def (lam : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    totalCurv lam μ k = μ * totalDualWeight lam k := rfl

@[simp, grind =] theorem totalCurv_zero (lam : ℕ → ℝ) (μ : ℝ) : totalCurv lam μ 0 = 0 := by
  simp [totalCurv_def]

/-- Step recurrence of `totalCurv`. -/
theorem totalCurv_succ (lam : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    totalCurv lam μ (k + 1) = totalCurv lam μ k + μ * lam k := by
  rw [totalCurv_def, totalCurv_def, totalDualWeight_succ, mul_add]

/-- Nonnegativity of `totalCurv` when `0 ≤ μ` and `∀ i < k, 0 ≤ lam i`. -/
theorem totalCurv_nonneg {lam : ℕ → ℝ} {μ : ℝ} {k : ℕ} (hμ : 0 ≤ μ)
    (hlam : ∀ i < k, 0 ≤ lam i) : 0 ≤ totalCurv lam μ k :=
  mul_nonneg hμ (totalDualWeight_nonneg hlam)

/-- Positivity of `totalCurv` when `0 < k`, `0 < μ`, and `∀ i < k, 0 < lam i`. -/
theorem totalCurv_pos {lam : ℕ → ℝ} {μ : ℝ} {k : ℕ} (hk : 0 < k) (hμ : 0 < μ)
    (hlam : ∀ i < k, 0 < lam i) : 0 < totalCurv lam μ k :=
  mul_pos hμ (totalDualWeight_pos hk hlam)

section PrimalRegSubgrad
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Regularizer subgradient sequence `n_j` extracted from the primal proximal steps:
`n_0 = 0` and `n_{i+1} = ḡ_i - g_0(x_i; ξ_i)` when `s(x_i) = 0`, else `0`. -/
def primalRegSubgrad (r : H → EReal) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) : ℕ → H
  | 0 => 0
  | i + 1 => if s (primalIter r g s α x₀ ξ i) = 0 then
      primalSubgrad r g s α x₀ ξ i - g 0 (primalIter r g s α x₀ ξ i) (ξ i)
    else 0

/-- Definitional unfolding of `primalRegSubgrad`. -/
theorem primalRegSubgrad_def (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (j : ℕ) :
    primalRegSubgrad r g s α x₀ ξ j = Nat.casesOn j 0 (fun i ↦
      if s (primalIter r g s α x₀ ξ i) = 0 then
        primalSubgrad r g s α x₀ ξ i - g 0 (primalIter r g s α x₀ ξ i) (ξ i)
      else 0) := by cases j <;> rfl

@[simp, grind =] theorem primalRegSubgrad_zero (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) :
    primalRegSubgrad r g s α x₀ ξ 0 = 0 := rfl

@[simp, grind =] theorem primalRegSubgrad_succ (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (i : ℕ) :
    primalRegSubgrad r g s α x₀ ξ (i + 1) =
      if s (primalIter r g s α x₀ ξ i) = 0 then
        primalSubgrad r g s α x₀ ξ i - g 0 (primalIter r g s α x₀ ξ i) (ξ i)
      else 0 := rfl

/-- Step-weight agreement between `dualRegSubgrad` and `primalRegSubgrad`. -/
theorem dualRegSubgrad_eq_primalRegSubgrad_of_stepWeight (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω)
    {j : ℕ} (hβ : ∀ t < j, β t = βbar) (hα : ∀ t < j, 0 < α t)
    (hW : ∀ t < j, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t < j, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t) :
    dualRegSubgrad g r s lam β μ x₀ ξ j = primalRegSubgrad r g s α x₀ ξ j := by
  cases j with
  | zero => simp
  | succ i =>
    rw [primalRegSubgrad_succ]
    exact dualRegSubgrad_succ_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ
      (fun t ht ↦ hβ t (Nat.lt_succ_of_le ht)) (fun t ht ↦ hα t (Nat.lt_succ_of_le ht))
      (fun t ht ↦ hW t (Nat.lt_succ_of_le ht)) (fun t ht ↦ hstep t (Nat.lt_succ_of_le ht))

/-- `primalRegSubgrad ... ξ j` depends only on coordinates `ξ 0, ..., ξ (j - 1)`. -/
theorem primalRegSubgrad_eq_of_eqOn_lt (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H) {ξ₁ ξ₂ : ℕ → Ω} (j : ℕ)
    (hξ : ∀ t < j, ξ₁ t = ξ₂ t) :
    primalRegSubgrad r g s α x₀ ξ₁ j = primalRegSubgrad r g s α x₀ ξ₂ j := by
  cases j with
  | zero => rfl
  | succ i =>
    have hx_i : primalIter r g s α x₀ ξ₁ i = primalIter r g s α x₀ ξ₂ i :=
      primalIter_eq_of_eqOn_lt r g s α x₀ i fun t ht ↦ hξ t (Nat.lt_succ_of_lt ht)
    have hx_s : primalIter r g s α x₀ ξ₁ (i + 1) = primalIter r g s α x₀ ξ₂ (i + 1) :=
      primalIter_eq_of_eqOn_lt r g s α x₀ (i + 1) hξ
    simp only [primalRegSubgrad_succ, hx_i, primalSubgrad_def, hx_s, hξ i (Nat.lt_succ_self i)]

end PrimalRegSubgrad

section Residuals
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- Unnormalized expected squared distance `R_k(y)` from `(eq:Rk-definition)`. -/
def unnormDistSq (P : Measure (ℕ → Ω)) (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (μ : ℝ) (x₀ y : H) (k : ℕ) : ℝ :=
  (totalCurv lam μ k / 2) * ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P

/-- Definitional unfolding of `unnormDistSq`. -/
theorem unnormDistSq_def (P : Measure (ℕ → Ω)) (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (μ : ℝ) (x₀ y : H) (k : ℕ) :
    unnormDistSq P r g s α lam μ x₀ y k =
      (totalCurv lam μ k / 2) * ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P := rfl

@[simp, grind =] theorem unnormDistSq_zero (P : Measure (ℕ → Ω)) (r : H → EReal)
    (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (μ : ℝ) (x₀ y : H) :
    unnormDistSq P r g s α lam μ x₀ y 0 = 0 := by simp [unnormDistSq_def]

/-- Nonnegativity of `unnormDistSq` when `0 ≤ μ` and `∀ i < k, 0 ≤ lam i`. -/
theorem unnormDistSq_nonneg (P : Measure (ℕ → Ω)) (r : H → EReal)
    (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1)) (α : ℕ → ℝ) {lam : ℕ → ℝ} {μ : ℝ}
    {k : ℕ} (hμ : 0 ≤ μ) (hlam : ∀ i < k, 0 ≤ lam i) (x₀ y : H) :
    0 ≤ unnormDistSq P r g s α lam μ x₀ y k :=
  mul_nonneg (div_nonneg (totalCurv_nonneg hμ hlam) zero_le_two)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Unnormalized expected dual residual `D_k` from `(eq:Dk-definition)` on `dualQuadModel`
evaluated at `(primalIter, primalRegSubgrad)`. -/
def unnormDualResidual (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (μ : ℝ) (x₀ xOpt : H) (k : ℕ) : ℝ :=
  ∫ ω, (feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal) -
    sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
      (primalRegSubgrad r g s α x₀ ω) ω k))) ∂P

/-- Definitional unfolding of `unnormDualResidual`. -/
theorem unnormDualResidual_def (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (μ : ℝ) (x₀ xOpt : H) (k : ℕ) :
    unnormDualResidual P f g r s α lam μ x₀ xOpt k =
      ∫ ω, (feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal) -
        sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
          (primalRegSubgrad r g s α x₀ ω) ω k))) ∂P := rfl

@[simp, grind =] theorem unnormDualResidual_zero (P : Measure (ℕ → Ω))
    (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (μ : ℝ) (x₀ xOpt : H) :
    unnormDualResidual P f g r s α lam μ x₀ xOpt 0 = 0 := by
  rw [unnormDualResidual_def]
  simp only [feasibleDualWeight_zero, zero_mul, zero_sub]
  rw [show (fun ω ↦ -sInf (Set.range (dualQuadModel f g r s lam μ
      (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω 0))) = fun _ ↦ (0 : ℝ) from by
    ext ω
    rw [show dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
        (primalRegSubgrad r g s α x₀ ω) ω 0 = fun _ ↦ (0 : ℝ) from
      funext fun z ↦ dualQuadModel_zero _ _ _ _ _ _ _ _ _ z, Set.range_const, csInf_singleton,
      neg_zero]]
  simp

omit [MeasurableSpace Ω] in
/-- Congruence of `dualQuadModel` between `(dualIter, dualRegSubgrad)` (`β = 0`) and
`(primalIter, primalRegSubgrad)` under `α_t = λ_t / (μ ∑_{i ≤ t} λ_i)`. -/
theorem dualQuadModel_dualIter_eq_primalIter (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    (μ : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hα : ∀ t < k, 0 < α t)
    (hW : ∀ t < k, μ * (∑ i ∈ Finset.range (t + 1), lam i) ≠ 0)
    (hstep : ∀ t < k, (μ * (∑ i ∈ Finset.range (t + 1), lam i)) * α t = lam t) (z : H) :
    dualQuadModel f g r s lam μ (dualIter g r s lam (fun _ ↦ 0) μ x₀ ξ)
        (dualRegSubgrad g r s lam (fun _ ↦ 0) μ x₀ ξ) ξ k z =
      dualQuadModel f g r s lam μ (primalIter r g s α x₀ ξ) (primalRegSubgrad r g s α x₀ ξ)
        ξ k z := by
  rw [dualQuadModel_def, dualQuadModel_def, dualLinearizedRegModel_def,
    dualLinearizedRegModel_def]
  have hy_eq : ∀ i ≤ k, dualIter g r s lam (fun _ ↦ 0) μ x₀ ξ i = primalIter r g s α x₀ ξ i :=
    fun i hi ↦ dualIter_eq_primalIter_of_stepWeight g r s lam α (fun _ ↦ 0) μ 0 x₀ ξ
      (fun _ _ ↦ rfl) (fun t ht ↦ hα t (ht.trans_le hi))
      (fun t ht ↦ by simpa only [add_zero] using hW t (ht.trans_le hi))
      (fun t ht ↦ by simpa only [add_zero] using hstep t (ht.trans_le hi))
  have hn_eq : ∀ i < k, dualRegSubgrad g r s lam (fun _ ↦ 0) μ x₀ ξ (i + 1) =
      primalRegSubgrad r g s α x₀ ξ (i + 1) := fun i hi ↦
    dualRegSubgrad_eq_primalRegSubgrad_of_stepWeight g r s lam α (fun _ ↦ 0) μ 0 x₀ ξ
      (fun _ _ ↦ rfl) (fun t ht ↦ hα t (ht.trans_le hi))
      (fun t ht ↦ by simpa only [add_zero] using hW t (ht.trans_le hi))
      (fun t ht ↦ by simpa only [add_zero] using hstep t (ht.trans_le hi))
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [dualComponentModel_def, hy_eq i (Nat.le_of_lt (Finset.mem_range.1 hi))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [hy_eq i hi'.le, hy_eq (i + 1) hi', hn_eq i hi']

end Residuals
end Defs

/-! ### 2. Quadratic growth bounds on `switchGap`, pointwise step bounds, and integrability -/

section BoundsAndIntegrability

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower bound `-‖g_0(y) + n_y‖² / (2 * μ) ≤ switchGap ... 0 x` from strong convexity and a
reference subgradient `g_0_y ∈ ∂(f 0)(y)`. -/
theorem neg_div_le_switchGap_zero {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {μ : ℝ} (hμ : 0 < μ) (hf0 : StrongConvexOn Set.univ μ (f 0)) {y n_y g_0_y : H}
    (hg : g_0_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f 0 z : EReal)) y) (x : H) :
    -(‖g_0_y + n_y‖ ^ 2 / (2 * μ)) ≤ switchGap f r y n_y 0 x := by
  have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf0 hg x
  have hcs : -⟪g_0_y + n_y, x - y⟫_ℝ ≤ ‖g_0_y + n_y‖ * ‖x - y‖ := by
    rw [← inner_neg_left, ← norm_neg (g_0_y + n_y)]
    exact real_inner_le_norm _ _
  have hsq : 0 ≤ μ / 2 * (‖x - y‖ - ‖g_0_y + n_y‖ / μ) ^ 2 := by positivity
  have hexp : μ / 2 * (‖x - y‖ - ‖g_0_y + n_y‖ / μ) ^ 2 =
      μ / 2 * ‖x - y‖ ^ 2 - ‖g_0_y + n_y‖ * ‖x - y‖ + ‖g_0_y + n_y‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']; ring
  have hin : ⟪g_0_y, x - y⟫_ℝ + ⟪n_y, x - y⟫_ℝ = ⟪g_0_y + n_y, x - y⟫_ℝ :=
    (inner_add_left _ _ _).symm
  rw [switchGap_zero, relaxedObj_def, relaxedObj_self]
  linarith

/-- Lower bound `-‖g_idx(y)‖² / (2 * μ) ≤ switchGap f r y n_y idx x` for `idx ≠ 0`. -/
theorem neg_div_le_switchGap_of_ne_zero {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {μ : ℝ} (hμ : 0 < μ) {idx : Fin (m + 1)} (hidx : idx ≠ 0)
    (hf_idx : StrongConvexOn Set.univ μ (f idx)) {y n_y g_idx_y : H}
    (hg : g_idx_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f idx z : EReal)) y) (x : H) :
    -(‖g_idx_y‖ ^ 2 / (2 * μ)) ≤ switchGap f r y n_y idx x := by
  have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf_idx hg x
  have hcs : -⟪g_idx_y, x - y⟫_ℝ ≤ ‖g_idx_y‖ * ‖x - y‖ := by
    rw [← inner_neg_left, ← norm_neg g_idx_y]
    exact real_inner_le_norm _ _
  have hsq : 0 ≤ μ / 2 * (‖x - y‖ - ‖g_idx_y‖ / μ) ^ 2 := by positivity
  have hexp : μ / 2 * (‖x - y‖ - ‖g_idx_y‖ / μ) ^ 2 =
      μ / 2 * ‖x - y‖ ^ 2 - ‖g_idx_y‖ * ‖x - y‖ + ‖g_idx_y‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']; ring
  rw [switchGap_of_ne_zero _ _ _ _ hidx]
  linarith

/-- Lower bound `-(L₀² / L₁) ≤ switchGap f r y n_y (s x) x` when `0 < L₁` under Assumption C. -/
theorem neg_div_le_switchGap_of_pos [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ : ℝ} (hL₁ : 0 < L₁) {x : H}
    (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    -(L₀ ^ 2 / L₁) ≤ switchGap f r y n_y (s x) x := by
  have hnonneg : 0 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x := by
    by_cases hs : s x = 0
    · exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
        (by simpa [hs] using hC.le_of_eq_zero hs)
    · exact (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC.le_of_ne_zero hs)
  refine neg_le_iff_add_nonneg.2 (nonneg_of_mul_nonneg_left ?_ hL₁)
  rw [add_mul, div_mul_cancel₀ _ hL₁.ne']
  linarith

/-- Norm-squared bound on the conditional mean subgradient at `x` from `HasSubgradQuadGrowthAt`. -/
theorem norm_integral_add_sq_le_of_quadGrowth [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x)
    (hg_int : Integrable (g (s x) x) μ₀) :
    ‖(∫ ξ, g (s x) x ξ ∂μ₀) + if s x = 0 then n_y else 0‖ ^ 2 ≤
      L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x := by
  by_cases hs : s x = 0
  · simp only [hs, ↓reduceIte]
    have hg0_int : Integrable (g 0 x) μ₀ := hs ▸ hg_int
    have hadd_int : Integrable (fun ξ ↦ g 0 x ξ + n_y) μ₀ := hg0_int.add (integrable_const n_y)
    have hvar := (integral_norm_add_sq_eq hadd_int (hC.integrable_of_eq_zero hs) 0).2
    have hmean : ∫ ξ, (g 0 x ξ + n_y) ∂μ₀ = (∫ ξ, g 0 x ξ ∂μ₀) + n_y := by
      rw [integral_add hg0_int (integrable_const n_y), integral_const]
      simp [Measure.real]
    simp only [add_zero] at hvar
    rw [hmean] at hvar
    have hnn : 0 ≤ ∫ ξ, ‖g 0 x ξ + n_y - (∫ ξ', g 0 x ξ' ∂μ₀ + n_y)‖ ^ 2 ∂μ₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle := hC.le_of_eq_zero hs
    linarith
  · simp only [hs, ↓reduceIte, add_zero]
    have hvar := (integral_norm_add_sq_eq hg_int (hC.integrable_of_ne_zero hs) 0).2
    simp only [add_zero] at hvar
    have hnn : 0 ≤ ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hC.le_of_ne_zero hs]

private lemma switchGap_pos_sq_le [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ μ : ℝ} (hμ : 0 ≤ μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hg_int : ∀ x : H, Integrable (g (s x) x) μ₀)
    (hg_sub : ∀ x : H, (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    {x : H} (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x)
    (hpos : 0 < switchGap f r y n_y (s x) x) :
    switchGap f r y n_y (s x) x ^ 2 ≤
      (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x) * ‖x - y‖ ^ 2 := by
  let v : H := (∫ ξ, g (s x) x ξ ∂μ₀) + if s x = 0 then n_y else 0
  have hδ_ip : switchGap f r y n_y (s x) x ≤ ⟪v, x - y⟫_ℝ := by
    have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential
      (hf (s x)) (hg_sub x) y
    have hnn : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _)
    have hflip : ∀ w : H, ⟪w, y - x⟫_ℝ = -⟪w, x - y⟫_ℝ := fun w ↦ by
      rw [← inner_neg_right, neg_sub]
    by_cases hs : s x = 0
    · rw [hs, switchGap_zero, relaxedObj_def, relaxedObj_self]
      simp only [v, hs, ↓reduceIte, inner_add_left]
      have hsc0 : f 0 x + ⟪∫ ξ, g 0 x ξ ∂μ₀, y - x⟫_ℝ ≤ f 0 y := by
        have := hs ▸ hsc; linarith
      rw [hflip] at hsc0
      linarith
    · rw [switchGap_of_ne_zero _ _ _ _ hs]
      simp only [v, hs, ↓reduceIte, add_zero]
      rw [hflip] at hsc
      linarith
  have hv_sq : ‖v‖ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x :=
    norm_integral_add_sq_le_of_quadGrowth hC (hg_int x)
  have h1 : switchGap f r y n_y (s x) x ^ 2 ≤ (‖v‖ * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ hpos.le (hδ_ip.trans (real_inner_le_norm v (x - y))) 2
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hv_sq (sq_nonneg _))

/-- Upper quadratic bound `switchGap ... (s x) x ≤ L₁ * ‖x - y‖ ^ 2 + |L₀| * ‖x - y‖` (valid
even at `L₁ = 0`). -/
theorem switchGap_le_add_abs_mul_norm [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ μ : ℝ} (hμ : 0 ≤ μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hg_int : ∀ x : H, Integrable (g (s x) x) μ₀)
    (hg_sub : ∀ x : H, (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    {x : H} (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    switchGap f r y n_y (s x) x ≤ L₁ * ‖x - y‖ ^ 2 + |L₀| * ‖x - y‖ := by
  have hL₁ : 0 ≤ L₁ := hC.nonneg
  by_cases hneg : switchGap f r y n_y (s x) x ≤ 0
  · exact hneg.trans (add_nonneg (mul_nonneg hL₁ (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  · push Not at hneg
    have hδ_sq := switchGap_pos_sq_le hμ hf hg_int hg_sub hC hneg
    set d := switchGap f r y n_y (s x) x
    set q := L₁ * ‖x - y‖ ^ 2 + |L₀| * ‖x - y‖
    by_contra! hgt
    set t := d - q
    have ht_pos : 0 < t := sub_pos.2 hgt
    have hd_eq : d = q + t := by ring
    have hq2_eq : q ^ 2 - (L₀ ^ 2 + L₁ * q) * ‖x - y‖ ^ 2 =
        L₁ * |L₀| * ‖x - y‖ ^ 3 := by
      dsimp [q]; rw [← sq_abs L₀]; ring
    have hlin_eq : 2 * q - L₁ * ‖x - y‖ ^ 2 = L₁ * ‖x - y‖ ^ 2 + 2 * (|L₀| * ‖x - y‖) := by
      dsimp [q]; ring
    have hdiff : d ^ 2 - (L₀ ^ 2 + L₁ * d) * ‖x - y‖ ^ 2 =
        (q ^ 2 - (L₀ ^ 2 + L₁ * q) * ‖x - y‖ ^ 2) + t * (2 * q - L₁ * ‖x - y‖ ^ 2) + t ^ 2 := by
      rw [hd_eq]; ring
    have hpos_diff : 0 < d ^ 2 - (L₀ ^ 2 + L₁ * d) * ‖x - y‖ ^ 2 := by
      rw [hdiff, hq2_eq, hlin_eq]
      have h1 : 0 ≤ L₁ * |L₀| * ‖x - y‖ ^ 3 := by positivity
      have h2 : 0 ≤ t * (L₁ * ‖x - y‖ ^ 2 + 2 * (|L₀| * ‖x - y‖)) := by positivity
      have h3 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      linarith
    linarith

/-- Sharp `prop:exp-bound` Part 1 (`0 < L₁`):
`|switchGap f r y n_y (s x) x| ≤ L₁ * ‖x - y‖ ^ 2 + L₀ ^ 2 / L₁`. -/
theorem switchGap_abs_le [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ μ : ℝ} (hμ : 0 ≤ μ) (hL₁ : 0 < L₁)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hg_int : ∀ x : H, Integrable (g (s x) x) μ₀)
    (hg_sub : ∀ x : H, (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    {x : H} (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    |switchGap f r y n_y (s x) x| ≤ L₁ * ‖x - y‖ ^ 2 + L₀ ^ 2 / L₁ := by
  have hlow : -(L₀ ^ 2 / L₁) ≤ switchGap f r y n_y (s x) x :=
    neg_div_le_switchGap_of_pos hL₁ hC
  refine abs_le.2 ⟨by linarith [mul_nonneg hL₁.le (sq_nonneg ‖x - y‖)], ?_⟩
  by_cases hneg : switchGap f r y n_y (s x) x ≤ 0
  · exact hneg.trans (add_nonneg (mul_nonneg hL₁.le (sq_nonneg _))
      (div_nonneg (sq_nonneg _) hL₁.le))
  · push Not at hneg
    have hδ_sq := switchGap_pos_sq_le hμ hf hg_int hg_sub hC hneg
    set d := switchGap f r y n_y (s x) x
    set q := L₁ * ‖x - y‖ ^ 2 + L₀ ^ 2 / L₁
    by_contra! hgt
    set t := d - q
    have ht_pos : 0 < t := sub_pos.2 hgt
    have hd_eq : d = q + t := by ring
    have hq2_eq : q ^ 2 - (L₀ ^ 2 + L₁ * q) * ‖x - y‖ ^ 2 = (L₀ ^ 2 / L₁) ^ 2 := by
      dsimp [q]; field_simp [hL₁.ne']; ring
    have hlin_eq : 2 * q - L₁ * ‖x - y‖ ^ 2 = L₁ * ‖x - y‖ ^ 2 + 2 * (L₀ ^ 2 / L₁) := by
      dsimp [q]; ring
    have hdiff : d ^ 2 - (L₀ ^ 2 + L₁ * d) * ‖x - y‖ ^ 2 =
        (q ^ 2 - (L₀ ^ 2 + L₁ * q) * ‖x - y‖ ^ 2) + t * (2 * q - L₁ * ‖x - y‖ ^ 2) + t ^ 2 := by
      rw [hd_eq]; ring
    have hpos_diff : 0 < d ^ 2 - (L₀ ^ 2 + L₁ * d) * ‖x - y‖ ^ 2 := by
      rw [hdiff, hq2_eq, hlin_eq]
      have h1 : 0 ≤ (L₀ ^ 2 / L₁) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ t * (L₁ * ‖x - y‖ ^ 2 + 2 * (L₀ ^ 2 / L₁)) := by positivity
      have h3 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      linarith
    linarith


/-- Uniform quadratic bound on `|switchGap f r y n_y (s x) x|` valid for all `L₁ ≥ 0`
(including `L₁ = 0`) using any reference subgradients `g_y i ∈ ∂(f i)(y)`. -/
theorem switchGap_abs_le_of_subdifferential [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H} {g_y : Fin (m + 1) → H} {L₀ L₁ μ : ℝ}
    (hμ : 0 < μ) (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hg_y : ∀ i, g_y i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) y)
    (hg_int : ∀ x : H, Integrable (g (s x) x) μ₀)
    (hg_sub : ∀ x : H, (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    {x : H} (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    let B₀ := max (‖g_y 0 + n_y‖ ^ 2 / (2 * μ))
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ))
    |switchGap f r y n_y (s x) x| ≤ (L₁ + 1) * ‖x - y‖ ^ 2 + (B₀ + L₀ ^ 2) := by
  intro B₀
  have hB₀ : 0 ≤ B₀ := le_max_of_le_left (by positivity)
  have hlow : -B₀ ≤ switchGap f r y n_y (s x) x := by
    by_cases hs : s x = 0
    · rw [hs]
      have h1 := neg_div_le_switchGap_zero (r := r) hμ (hf 0) (n_y := n_y) (hg_y 0) x
      exact (neg_le_neg (le_max_left _ _)).trans h1
    · have h1 := neg_div_le_switchGap_of_ne_zero (r := r) hμ hs (hf (s x)) (n_y := n_y)
        (hg_y (s x)) x
      have hle : ‖g_y (s x)‖ ^ 2 / (2 * μ) ≤ B₀ :=
        (Finset.le_sup' (fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ)) (Finset.mem_univ _)).trans
          (le_max_right _ _)
      exact (neg_le_neg hle).trans h1
  have hupp := switchGap_le_add_abs_mul_norm hμ.le hf hg_int hg_sub hC
  have hsq : |L₀| * ‖x - y‖ ≤ L₀ ^ 2 + ‖x - y‖ ^ 2 := by
    have h0 : 0 ≤ (|L₀| - ‖x - y‖) ^ 2 := sq_nonneg _
    rw [← sq_abs L₀]; nlinarith [abs_nonneg L₀, norm_nonneg (x - y)]
  have hL₁ := hC.nonneg
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg ‖x - y‖, sq_nonneg L₀]
  · linarith [sq_nonneg ‖x - y‖]

end BoundsAndIntegrability

section StepBounds

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise quadratic step inequality at a feasible switch `s x = 0` via Moreau nonexpansiveness
and the fixed-point identity `prox_{α, r}(y + α • n_y) = y`. -/
theorem norm_primalStep_sub_sq_le_of_eq_zero [CompleteSpace H]
    {r : H → EReal} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    {α : ℝ} (hα : 0 < α) {x y n_y : H} (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hs : s x = 0) (ξ : Ω) :
    ‖primalStep r g s α x ξ - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * α * ⟪g 0 x ξ + n_y, x - y⟫_ℝ + α ^ 2 * ‖g 0 x ξ + n_y‖ ^ 2 := by
  have hstep : primalStep r g s α x ξ =
      TauCeti.proximalMap r (Real.toNNReal α) (x - α • g 0 x ξ) :=
    primalStep_of_eq_zero hs ξ
  have hfix : TauCeti.proximalMap r (Real.toNNReal α) (y + α • n_y) = y :=
    proximalMap_fixedPoint_of_mem_subdifferential hr hconv hlsc hα hn
  have hlip := (TauCeti.lipschitzWith_proximalMap hr hconv hlsc
    (Real.toNNReal_pos.2 hα)).dist_le_mul (x - α • g 0 x ξ) (y + α • n_y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [hfix, ← hstep] at hlip
  have hvec : (x - α • g 0 x ξ) - (y + α • n_y) = (x - y) - α • (g 0 x ξ + n_y) := by module
  rw [hvec] at hlip
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [norm_sub_sq_real (x - y), real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le,
    mul_pow] at hsq
  rw [real_inner_comm]; linarith

/-- Pointwise quadratic step identity at an infeasible switch `s x ≠ 0`. -/
theorem norm_primalStep_sub_sq_eq_of_ne_zero
    (r : H → EReal) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (α : ℝ) {x y : H} (hs : s x ≠ 0) (ξ : Ω) :
    ‖primalStep r g s α x ξ - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪g (s x) x ξ, x - y⟫_ℝ + α ^ 2 * ‖g (s x) x ξ‖ ^ 2 := by
  rw [primalStep_of_ne_zero hs ξ,
    show (x - α • g (s x) x ξ) - y = (x - y) - α • g (s x) x ξ by module,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm (x - y)]
  ring

/-- Crude upper bound on `‖primalStep r g s α x ξ - y‖ ^ 2` for integrability. -/
theorem norm_primalStep_sub_sq_le_two_mul [CompleteSpace H]
    {r : H → EReal} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    {α : ℝ} (hα : 0 < α) {x y n_y : H} (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (ξ : Ω) :
    ‖primalStep r g s α x ξ - y‖ ^ 2 ≤
      2 * ‖x - y‖ ^ 2 +
        2 * α ^ 2 * ‖g (s x) x ξ + if s x = 0 then n_y else 0‖ ^ 2 := by
  by_cases hs : s x = 0
  · have h1 := norm_primalStep_sub_sq_le_of_eq_zero hr hconv hlsc g s hα hn hs ξ
    have hcs : -⟪g 0 x ξ + n_y, x - y⟫_ℝ ≤ ‖g 0 x ξ + n_y‖ * ‖x - y‖ := by
      rw [← inner_neg_left, ← norm_neg (g 0 x ξ + n_y)]; exact real_inner_le_norm _ _
    have hsq : 0 ≤ (‖x - y‖ - α * ‖g 0 x ξ + n_y‖) ^ 2 := sq_nonneg _
    simp only [hs, ↓reduceIte]; nlinarith
  · have h1 := norm_primalStep_sub_sq_eq_of_ne_zero r g s α (y := y) hs ξ
    have hcs : -⟪g (s x) x ξ, x - y⟫_ℝ ≤ ‖g (s x) x ξ‖ * ‖x - y‖ := by
      rw [← inner_neg_left, ← norm_neg (g (s x) x ξ)]; exact real_inner_le_norm _ _
    have hsq : 0 ≤ (‖x - y‖ - α * ‖g (s x) x ξ‖) ^ 2 := sq_nonneg _
    simp only [hs, ↓reduceIte, add_zero]; nlinarith

/-- One-step `μ₀`-integrability of `ξ ↦ ‖primalStep r g s α x ξ - y‖ ^ 2` from Assumption C. -/
theorem integrable_norm_primalStep_sub_sq [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) {α : ℝ} (hα : 0 < α) {x y n_y : H} {L₀ L₁ : ℝ}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hg_int : Integrable (g (s x) x) μ₀)
    (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    Integrable (fun ξ ↦ ‖primalStep r g s α x ξ - y‖ ^ 2) μ₀ := by
  have haesm : AEStronglyMeasurable (fun ξ ↦ ‖primalStep r g s α x ξ - y‖ ^ 2) μ₀ := by
    by_cases hs : s x = 0
    · have hcont : Continuous (TauCeti.proximalMap r (Real.toNNReal α)) :=
        (TauCeti.lipschitzWith_proximalMap hr hconv hlsc (Real.toNNReal_pos.2 hα)).continuous
      have hg0 : AEStronglyMeasurable (g 0 x) μ₀ := hs ▸ hg_int.aestronglyMeasurable
      have hcomp : AEStronglyMeasurable (fun ξ ↦ ‖TauCeti.proximalMap r (Real.toNNReal α)
          (x - α • g 0 x ξ) - y‖ ^ 2) μ₀ :=
        (continuous_norm.pow 2).comp_aestronglyMeasurable
          ((hcont.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.sub (hg0.const_smul α))).sub
            aestronglyMeasurable_const)
      refine hcomp.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [primalStep_of_eq_zero hs ξ]
    · have hcomp : AEStronglyMeasurable (fun ξ ↦ ‖(x - α • g (s x) x ξ) - y‖ ^ 2) μ₀ :=
        (continuous_norm.pow 2).comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.sub ((hg_int.aestronglyMeasurable).const_smul α)).sub
            aestronglyMeasurable_const)
      refine hcomp.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [primalStep_of_ne_zero hs ξ]
  have hdom : Integrable (fun ξ ↦ 2 * ‖x - y‖ ^ 2 +
      2 * α ^ 2 * ‖g (s x) x ξ + if s x = 0 then n_y else 0‖ ^ 2) μ₀ := by
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    by_cases hs : s x = 0
    · simpa [hs] using hC.integrable_of_eq_zero hs
    · simpa [hs] using hC.integrable_of_ne_zero hs
  refine hdom.mono' haesm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_primalStep_sub_sq_le_two_mul hr hconv hlsc g s hα hn ξ

/-- **One-step conditional primal expectation inequality (`lem:switching-proximal-primal-induction`
over `μ₀`)**: holds without finite-dimensionality or second-countability. -/
theorem primalStep_norm_sq_integral_le [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) {μ : ℝ} (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    {α : ℝ} (hα : 0 < α) {x y n_y : H} {L₀ L₁ : ℝ}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hg_int : Integrable (g (s x) x) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    ∫ ξ, ‖primalStep r g s α x ξ - y‖ ^ 2 ∂μ₀ ≤
      ‖x - y‖ ^ 2 - 2 * α * (switchGap f r y n_y (s x) x + (μ / 2) * ‖x - y‖ ^ 2) +
        α ^ 2 * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x) := by
  have hint_lhs := integrable_norm_primalStep_sub_sq hr hconv hlsc hα hn hg_int hC
  let v : Ω → H := fun ξ ↦ g (s x) x ξ + if s x = 0 then n_y else 0
  have hv1 : Integrable v μ₀ := hg_int.add (integrable_const _)
  have hv2 : Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) μ₀ := by
    by_cases hs : s x = 0
    · simpa [v, hs] using hC.integrable_of_eq_zero hs
    · simpa [v, hs] using hC.integrable_of_ne_zero hs
  have hint_ip : Integrable (fun ξ ↦ ⟪v ξ, x - y⟫_ℝ) μ₀ := by
    have hcomp := (innerSL ℝ (x - y)).integrable_comp hv1
    exact hcomp.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  have hint_rhs : Integrable (fun ξ ↦ ‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ +
      α ^ 2 * ‖v ξ‖ ^ 2) μ₀ :=
    ((integrable_const _).sub (hint_ip.const_mul (2 * α))).add (hv2.const_mul (α ^ 2))
  have hpw : ∀ ξ, ‖primalStep r g s α x ξ - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ + α ^ 2 * ‖v ξ‖ ^ 2 := fun ξ ↦ by
    by_cases hs : s x = 0
    · simpa [v, hs] using norm_primalStep_sub_sq_le_of_eq_zero hr hconv hlsc g s hα hn hs ξ
    · simpa [v, hs] using (norm_primalStep_sub_sq_eq_of_ne_zero r g s α (y := y) hs ξ).le
  have hint_mono := integral_mono hint_lhs hint_rhs hpw
  have heval_rhs : ∫ ξ, (‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ + α ^ 2 * ‖v ξ‖ ^ 2) ∂μ₀ =
      ‖x - y‖ ^ 2 - 2 * α * ⟪∫ ξ, v ξ ∂μ₀, x - y⟫_ℝ + α ^ 2 * ∫ ξ, ‖v ξ‖ ^ 2 ∂μ₀ := by
    have ha : ∫ ξ, (‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ + α ^ 2 * ‖v ξ‖ ^ 2) ∂μ₀ =
        (∫ ξ, (‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ) ∂μ₀) +
          ∫ ξ, α ^ 2 * ‖v ξ‖ ^ 2 ∂μ₀ :=
      integral_add ((integrable_const _).sub (hint_ip.const_mul (2 * α)))
        (hv2.const_mul (α ^ 2))
    have hb : ∫ ξ, (‖x - y‖ ^ 2 - 2 * α * ⟪v ξ, x - y⟫_ℝ) ∂μ₀ =
        (∫ _ : Ω, ‖x - y‖ ^ 2 ∂μ₀) - ∫ ξ, 2 * α * ⟪v ξ, x - y⟫_ℝ ∂μ₀ :=
      integral_sub (integrable_const _) (hint_ip.const_mul (2 * α))
    have hc : ∫ ξ, ⟪v ξ, x - y⟫_ℝ ∂μ₀ = ⟪∫ ξ, v ξ ∂μ₀, x - y⟫_ℝ := by
      have hc' := (innerSL ℝ (x - y)).integral_comp_comm hv1
      simpa only [innerSL_apply_apply, real_inner_comm] using hc'
    rw [ha, hb, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, hc]
  have hmean_v : ∫ ξ, v ξ ∂μ₀ = (∫ ξ, g (s x) x ξ ∂μ₀) + if s x = 0 then n_y else 0 := by
    simp only [v]
    rw [integral_add hg_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsc_lb : switchGap f r y n_y (s x) x + (μ / 2) * ‖x - y‖ ^ 2 ≤
      ⟪∫ ξ, v ξ ∂μ₀, x - y⟫_ℝ := by
    have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential (hf (s x)) hg_sub y
    have hflip : ⟪∫ ξ, g (s x) x ξ ∂μ₀, y - x⟫_ℝ = -⟪∫ ξ, g (s x) x ξ ∂μ₀, x - y⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev y x, hflip] at hsc
    rw [hmean_v]
    by_cases hs : s x = 0
    · rw [hs, switchGap_zero, relaxedObj_def, relaxedObj_self]
      simp only [↓reduceIte, inner_add_left]
      have hsc0 : f 0 x - ⟪∫ ξ, g 0 x ξ ∂μ₀, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ f 0 y := by
        have := hs ▸ hsc; linarith
      linarith
    · rw [switchGap_of_ne_zero _ _ _ _ hs]
      simp only [hs, ↓reduceIte, add_zero]
      linarith
  have hvar_ub : ∫ ξ, ‖v ξ‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x := by
    by_cases hs : s x = 0
    · simpa [v, hs] using hC.le_of_eq_zero hs
    · simpa [v, hs] using hC.le_of_ne_zero hs
  rw [heval_rhs] at hint_mono
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  nlinarith

/-- Weighted one-step conditional inequality over `μ₀` matching
`lem:switching-proximal-primal-induction`. -/
theorem primalInductionStep_cond [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) {μ : ℝ} (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    {α w_prev w_next lam_k : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam_k)
    (hw_eq : w_next = w_prev + μ * lam_k) (hstep : w_next * α = lam_k)
    {x y n_y : H} {L₀ L₁ : ℝ}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hg_int : Integrable (g (s x) x) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hC : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) :
    (w_next / 2) * ∫ ξ, ‖primalStep r g s α x ξ - y‖ ^ 2 ∂μ₀ ≤
      (w_prev / 2) * ‖x - y‖ ^ 2 -
        (lam_k / 2) * ((2 - L₁ * α) * switchGap f r y n_y (s x) x - L₀ ^ 2 * α) := by
  have hw_nn : 0 ≤ w_next := by
    have : w_next = lam_k / α := eq_div_of_mul_eq hα.ne' hstep
    rw [this]; exact div_nonneg hlam hα.le
  have h1 := mul_le_mul_of_nonneg_left
    (primalStep_norm_sq_integral_le hr hconv hlsc hf hα hn hg_int hg_sub hC)
    (div_nonneg hw_nn zero_le_two)
  refine h1.trans_eq ?_
  have hsq : w_next / 2 * (α ^ 2 * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)) =
      lam_k / 2 * (α * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)) := by
    calc w_next / 2 * (α ^ 2 * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x))
        = (w_next * α) / 2 * (α * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)) := by ring
      _ = lam_k / 2 * (α * (L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)) := by rw [hstep]
  have hlin : w_next / 2 * (2 * α * (switchGap f r y n_y (s x) x + μ / 2 * ‖x - y‖ ^ 2)) =
      lam_k * switchGap f r y n_y (s x) x + (μ * lam_k) / 2 * ‖x - y‖ ^ 2 := by
    calc w_next / 2 * (2 * α * (switchGap f r y n_y (s x) x + μ / 2 * ‖x - y‖ ^ 2))
        = (w_next * α) * (switchGap f r y n_y (s x) x + μ / 2 * ‖x - y‖ ^ 2) := by ring
      _ = lam_k * switchGap f r y n_y (s x) x + (μ * lam_k) / 2 * ‖x - y‖ ^ 2 := by
          rw [hstep]; ring
  rw [mul_add, mul_sub, hsq, hlin, hw_eq]; ring

end StepBounds

section InfinitePiIntegrability

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
  [MeasurableSpace Ω]

omit [SecondCountableTopology H] [CompleteSpace H] in
private lemma measurable_f_of_subdifferential {μ₀ : Measure Ω}
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    (hg_sub : ∀ idx x,
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f idx w : EReal)) x)
    (idx : Fin (m + 1)) : Measurable (f idx) := by
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have hpre : (f idx) ⁻¹' Set.Ioi c =
      ⋃ x : H, {z : H | c < f idx x + ⟪∫ ξ, g idx x ξ ∂μ₀, z - x⟫_ℝ} := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨z, by simpa using hz⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hle := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f idx)).1 (hg_sub idx x) z
    rw [innerₗ_apply_apply, real_inner_comm] at hle
    exact hx.trans_le hle
  rw [hpre]
  exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const
    (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))

private lemma measurable_eval_switch_local {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {idx : α → Fin (m + 1)} (hidx : Measurable idx) {F : Fin (m + 1) → α → γ}
    (hF : ∀ i, Measurable (F i)) : Measurable (fun a ↦ F (idx a) a) := by
  intro s hs
  have hpre : (fun a ↦ F (idx a) a) ⁻¹' s =
      ⋃ i : Fin (m + 1), {a | idx a = i} ∩ (F i) ⁻¹' s := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx a, rfl, h⟩, fun ⟨i, hi, ha⟩ ↦ hi ▸ ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx (MeasurableSet.singleton i)).inter ((hF i) hs)

/-- Inductive `L²` integrability of `ω ↦ ‖primalIter r g s α x₀ ω k - y‖ ^ 2` over
`Measure.infinitePi (fun _ : ℕ ↦ μ₀)` derived from Assumption C without external integrability
assumptions. -/
theorem integrable_primalIter_sub_norm_sq {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 ≤ μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖primalIter r g s α x₀ ω k - y‖ ^ 2)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  induction k with
  | zero => simp
  | succ k ih =>
    let X : (ℕ → Ω) → H := fun ω ↦ primalIter r g s α x₀ ω k
    have hX_meas : Measurable X := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
    have hX_dep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂ :=
      fun _ _ hξ ↦ primalIter_eq_of_eqOn_lt r g s α x₀ k hξ
    let Φ : H → Ω → ℝ := fun x ξ ↦ ‖primalStep r g s (α k) x ξ - y‖ ^ 2
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have h0 : Measurable (fun p : H × Ω ↦ p.1 - α k • g 0 p.1 p.2) :=
        measurable_fst.sub ((hg_meas 0).const_smul (α k))
      have hprox : Measurable (fun p : H × Ω ↦
          TauCeti.proximalMap r (Real.toNNReal (α k)) (p.1 - α k • g 0 p.1 p.2)) :=
        ((TauCeti.lipschitzWith_proximalMap hr hconv hlsc
          (Real.toNNReal_pos.2 (hα k))).continuous.measurable).comp h0
      have hsw : Measurable (fun p : H × Ω ↦ g (s p.1) p.1 p.2) :=
        measurable_eval_switch_local (hs_meas.comp measurable_fst) hg_meas
      have helse : Measurable (fun p : H × Ω ↦ p.1 - α k • g (s p.1) p.1 p.2) :=
        measurable_fst.sub (hsw.const_smul (α k))
      have hstep : Measurable (fun p : H × Ω ↦ primalStep r g s (α k) p.1 p.2) := by
        simp_rw [primalStep_def]
        exact Measurable.ite ((hs_meas.comp measurable_fst) (MeasurableSet.singleton 0)) hprox helse
      exact (hstep.sub measurable_const).norm.pow_const 2
    have hΦ_int : ∀ ω, Integrable (Φ (X ω)) μ₀ := fun ω ↦
      integrable_norm_primalStep_sub_sq hr hconv hlsc (hα k) hn (hg_int (s (X ω)) (X ω))
        (hC.at_iter k ω)
    have hnorm_meas : StronglyMeasurable (fun x ↦ ∫ ξ, ‖Φ x ξ‖ ∂μ₀) :=
      (hΦ_meas.norm.stronglyMeasurable).integral_prod_right
    let A : ℝ := 2 + 2 * (α k) ^ 2 * L₁ * (L₁ + 1)
    let B : ℝ := 2 * (α k) ^ 2 * (L₀ ^ 2 + L₁ * L₀ ^ 2)
    have hL₁ : 0 ≤ L₁ := (hC.at_iter k (fun _ ↦ (nonempty_of_isProbabilityMeasure μ₀).some)).nonneg
    have hbound : ∀ ω, ‖∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀‖ ≤ A * ‖X ω - y‖ ^ 2 + B := fun ω ↦ by
      have hint_nn : 0 ≤ ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hint_nn]
      have hCω := hC.at_iter k ω
      have h1 : (∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀) ≤ 2 * ‖X ω - y‖ ^ 2 + 2 * (α k) ^ 2 *
          ∫ ξ, ‖g (s (X ω)) (X ω) ξ + if s (X ω) = 0 then n_y else 0‖ ^ 2 ∂μ₀ := by
        have hdom : Integrable (fun ξ ↦ 2 * ‖X ω - y‖ ^ 2 + 2 * (α k) ^ 2 *
            ‖g (s (X ω)) (X ω) ξ + if s (X ω) = 0 then n_y else 0‖ ^ 2) μ₀ := by
          refine (integrable_const _).add (Integrable.const_mul ?_ _)
          by_cases hs : s (X ω) = 0
          · simpa [hs] using hCω.integrable_of_eq_zero hs
          · simpa [hs] using hCω.integrable_of_ne_zero hs
        have hle := integral_mono (hΦ_int ω).norm hdom fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact norm_primalStep_sub_sq_le_two_mul hr hconv hlsc g s (hα k) hn ξ
        have hdom_mul : Integrable (fun ξ ↦ 2 * (α k) ^ 2 *
            ‖g (s (X ω)) (X ω) ξ + if s (X ω) = 0 then n_y else 0‖ ^ 2) μ₀ := by
          refine Integrable.const_mul ?_ _
          by_cases hs : s (X ω) = 0
          · simpa [hs] using hCω.integrable_of_eq_zero hs
          · simpa [hs] using hCω.integrable_of_ne_zero hs
        rw [integral_add (integrable_const _) hdom_mul, integral_const,
          probReal_univ, one_smul, integral_const_mul] at hle
        exact hle
      have h2 : ∫ ξ, ‖g (s (X ω)) (X ω) ξ + if s (X ω) = 0 then n_y else 0‖ ^ 2 ∂μ₀ ≤
          L₀ ^ 2 + L₁ * switchGap f r y n_y (s (X ω)) (X ω) := by
        by_cases hs : s (X ω) = 0
        · simp only [hs, ↓reduceIte]
          exact hCω.le_of_eq_zero hs
        · simp only [hs, ↓reduceIte, add_zero]
          exact hCω.le_of_ne_zero hs
      have h3 : switchGap f r y n_y (s (X ω)) (X ω) ≤
          L₁ * ‖X ω - y‖ ^ 2 + |L₀| * ‖X ω - y‖ :=
        switchGap_le_add_abs_mul_norm hμ hf (fun x ↦ hg_int (s x) x) (fun x ↦ hg_sub (s x) x) hCω
      have h4 : |L₀| * ‖X ω - y‖ ≤ L₀ ^ 2 + ‖X ω - y‖ ^ 2 := by
        have h0 : 0 ≤ (|L₀| - ‖X ω - y‖) ^ 2 := sq_nonneg _
        rw [← sq_abs L₀]; nlinarith [abs_nonneg L₀, norm_nonneg (X ω - y)]
      have hL₁_δ : L₁ * switchGap f r y n_y (s (X ω)) (X ω) ≤
          L₁ * (L₁ * ‖X ω - y‖ ^ 2 + L₀ ^ 2 + ‖X ω - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hL₁
      have hα2 : 0 ≤ 2 * (α k) ^ 2 := by positivity
      have hmul : 2 * (α k) ^ 2 *
          ∫ ξ, ‖g (s (X ω)) (X ω) ξ + if s (X ω) = 0 then n_y else 0‖ ^ 2 ∂μ₀ ≤
          2 * (α k) ^ 2 * (L₀ ^ 2 + L₁ * (L₁ * ‖X ω - y‖ ^ 2 + L₀ ^ 2 + ‖X ω - y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα2
      dsimp only [A, B]
      linarith
    have hΦ_norm : Integrable (fun ω ↦ ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀) P :=
      ((ih.const_mul A).add (integrable_const B)).mono'
        (hnorm_meas.comp_measurable hX_meas).aestronglyMeasurable (Eventually.of_forall hbound)
    exact integrable_comp_eval_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas hΦ_int hΦ_norm

/-- `L¹` integrability of `ω ↦ ‖primalIter r g s α x₀ ω k - y‖` on `Measure.infinitePi`. -/
theorem integrable_primalIter_sub_norm {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 ≤ μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖primalIter r g s α x₀ ω k - y‖)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hsq := integrable_primalIter_sub_norm_sq hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
    hn hC k
  have hmeas : Measurable (fun ω ↦ ‖primalIter r g s α x₀ ω k - y‖) :=
    ((measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k).sub measurable_const).norm
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖primalIter r g s α x₀ ω k - y‖ ≤ 1 + ‖primalIter r g s α x₀ ω k - y‖ ^ 2
  nlinarith [sq_nonneg (‖primalIter r g s α x₀ ω k - y‖ - 1)]

/-- Integrability of `ω ↦ switchGap f r y n_y (s (primalIter ... ω k)) (primalIter ... ω k)`
over `Measure.infinitePi` (valid for all `L₁ ≥ 0`). -/
theorem integrable_switchGap_primalIter {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hf_meas : ∀ i, Measurable (f i) := measurable_f_of_subdifferential hg_sub
  have hX_meas : Measurable (fun ω ↦ primalIter r g s α x₀ ω k) :=
    measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hδ_meas : Measurable (fun ω ↦ switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k)) := by
    simp_rw [switchGap_def, relaxedObj_def]
    have hsX := hs_meas.comp hX_meas
    have hf0 : Measurable (fun ω ↦ f 0 (primalIter r g s α x₀ ω k) + (r y).toReal) :=
      ((hf_meas 0).comp hX_meas).add measurable_const
    have hinn : Measurable (fun ω ↦ ⟪n_y, primalIter r g s α x₀ ω k - y⟫_ℝ) :=
      continuous_inner.measurable2 measurable_const (hX_meas.sub measurable_const)
    have h0 : Measurable (fun ω ↦ (f 0 (primalIter r g s α x₀ ω k) + (r y).toReal +
        ⟪n_y, primalIter r g s α x₀ ω k - y⟫_ℝ) -
        (f 0 y + (r y).toReal + ⟪n_y, y - y⟫_ℝ)) := (hf0.add hinn).sub measurable_const
    have hsw : Measurable (fun ω ↦ f (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k)) :=
      measurable_eval_switch_local hsX fun i ↦ (hf_meas i).comp hX_meas
    have hswy : Measurable (fun ω ↦ f (s (primalIter r g s α x₀ ω k)) y) :=
      measurable_eval_switch_local (F := fun i _ ↦ f i y) hsX fun i ↦ measurable_const
    exact Measurable.ite (hsX (MeasurableSet.singleton 0)) h0 (hsw.sub hswy)
  have hsq := integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int
    hg_sub hα hn hC k
  let g_y : Fin (m + 1) → H := fun i ↦ ∫ ξ, g i y ξ ∂μ₀
  let B₀ : ℝ := max (‖g_y 0 + n_y‖ ^ 2 / (2 * μ))
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ))
  refine ((hsq.const_mul (L₁ + 1)).add (integrable_const (B₀ + L₀ ^ 2))).mono'
    hδ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  exact switchGap_abs_le_of_subdifferential hμ hf (fun i ↦ hg_sub i y) (fun x ↦ hg_int (s x) x)
    (fun x ↦ hg_sub (s x) x) (hC.at_iter k ω)

/-- Product-measure `L²` integrability of `ω ↦ ‖g (s (x_k ω)) (x_k ω) (ω k) + n_y (if s = 0)‖ ^ 2`
over `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem integrable_g_add_norm_sq_primalIter {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k) +
      if s (primalIter r g s α x₀ ω k) = 0 then n_y else 0‖ ^ 2)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : (ℕ → Ω) → H := fun ω ↦ primalIter r g s α x₀ ω k
  have hX_meas : Measurable X := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hX_dep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂ :=
    fun _ _ hξ ↦ primalIter_eq_of_eqOn_lt r g s α x₀ k hξ
  let Φ : H → Ω → ℝ := fun x ξ ↦ ‖g (s x) x ξ + if s x = 0 then n_y else 0‖ ^ 2
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hsw : Measurable (fun p : H × Ω ↦ g (s p.1) p.1 p.2) :=
      measurable_eval_switch_local (hs_meas.comp measurable_fst) hg_meas
    have hshift : Measurable (fun p : H × Ω ↦ if s p.1 = 0 then n_y else 0) :=
      Measurable.ite ((hs_meas.comp measurable_fst) (MeasurableSet.singleton 0))
        measurable_const measurable_const
    exact (hsw.add hshift).norm.pow_const 2
  have hΦ_int : ∀ ω, Integrable (Φ (X ω)) μ₀ := fun ω ↦ by
    have hCω := hC.at_iter k ω
    by_cases hs : s (X ω) = 0
    · simpa [Φ, hs] using hCω.integrable_of_eq_zero hs
    · simpa [Φ, hs] using hCω.integrable_of_ne_zero hs
  have hnorm_meas : StronglyMeasurable (fun x ↦ ∫ ξ, ‖Φ x ξ‖ ∂μ₀) :=
    (hΦ_meas.norm.stronglyMeasurable).integral_prod_right
  have hδ_int := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hn hC k
  have hΦ_norm : Integrable (fun ω ↦ ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀) P := by
    refine ((integrable_const (L₀ ^ 2)).add (hδ_int.const_mul L₁)).mono'
      (hnorm_meas.comp_measurable hX_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hint_nn : 0 ≤ ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hint_nn]
    have hCω := hC.at_iter k ω
    have heq : (fun ξ ↦ ‖Φ (X ω) ξ‖) = Φ (X ω) := funext fun ξ ↦ Real.norm_of_nonneg (sq_nonneg _)
    dsimp only [Pi.add_apply]
    change ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s (X ω)) (X ω)
    rw [heq]
    dsimp only [Φ]
    by_cases hs : s (X ω) = 0
    · simp only [hs, ↓reduceIte]; exact hCω.le_of_eq_zero hs
    · simp only [hs, ↓reduceIte, add_zero]; exact hCω.le_of_ne_zero hs
  exact integrable_comp_eval_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas hΦ_int hΦ_norm

/-- Product-measure `L²` integrability of `ω ↦ ‖g (s (x_k ω)) (x_k ω) (ω k)‖ ^ 2`. -/
theorem integrable_g_norm_sq_primalIter {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k)‖ ^ 2)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hadd := integrable_g_add_norm_sq_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub
    hα hn hC k
  have hX_meas : Measurable (fun ω ↦ primalIter r g s α x₀ ω k) :=
    measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hg_meas_k : Measurable (fun ω ↦
      ‖g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k)‖ ^ 2) :=
    (measurable_eval_switch_local (hs_meas.comp hX_meas) fun i ↦
      (hg_meas i).comp (hX_meas.prodMk (measurable_pi_apply k))).norm.pow_const 2
  refine ((hadd.const_mul 2).add (integrable_const (2 * ‖n_y‖ ^ 2))).mono'
    hg_meas_k.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set v := g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k)
  set w := if s (primalIter r g s α x₀ ω k) = 0 then n_y else 0
  have h1 : ‖v‖ ≤ ‖v + w‖ + ‖w‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (v + w) w
  have h2 : ‖v‖ ^ 2 ≤ 2 * ‖v + w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖v + w‖ - ‖w‖)]
  have hw_le : ‖w‖ ^ 2 ≤ ‖n_y‖ ^ 2 := by
    by_cases hs : s (primalIter r g s α x₀ ω k) = 0 <;> simp [w, hs]
  change ‖v‖ ^ 2 ≤ 2 * ‖v + w‖ ^ 2 + 2 * ‖n_y‖ ^ 2
  linarith

end InfinitePiIntegrability

/-! ### 3. Primal induction lemma (`lem:switching-proximal-primal-induction`) -/

section PrimalInduction

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- **Primal induction lemma (`lem:switching-proximal-primal-induction`)**:
under Assumptions A and C over `P = Measure.infinitePi (fun _ : ℕ ↦ μ₀)` with
`α_k = λ_k / (μ ∑_{i ≤ k} λ_i)`, for any `y` with `n_y ∈ ∂r(y)` (in particular `y ∈ {xOpt, xSL}`):
`R_{k+1}(y) ≤ R_k(y) - (λ_k / 2) * ((2 - L₁ * α_k) * E[δ_k(y)] - L₀^2 * α_k)`. -/
theorem primalInductionStep {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ k, 0 < α k) (hlam : ∀ k, 0 ≤ lam k)
    (hstep : ∀ k, totalCurv lam μ (k + 1) * α k = lam k)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    unnormDistSq P r g s α lam μ x₀ y (k + 1) ≤
      unnormDistSq P r g s α lam μ x₀ y k - (lam k / 2) * ((2 - L₁ * α k) *
        (∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
          (primalIter r g s α x₀ ω k) ∂P) - L₀ ^ 2 * α k) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : (ℕ → Ω) → H := fun ω ↦ primalIter r g s α x₀ ω k
  have hX_meas : Measurable X := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hX_dep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂ :=
    fun _ _ hξ ↦ primalIter_eq_of_eqOn_lt r g s α x₀ k hξ
  let Φ : H → Ω → ℝ := fun x ξ ↦ ‖primalStep r g s (α k) x ξ - y‖ ^ 2
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have h0 : Measurable (fun p : H × Ω ↦ p.1 - α k • g 0 p.1 p.2) :=
      measurable_fst.sub ((hg_meas 0).const_smul (α k))
    have hprox : Measurable (fun p : H × Ω ↦
        TauCeti.proximalMap r (Real.toNNReal (α k)) (p.1 - α k • g 0 p.1 p.2)) :=
      ((TauCeti.lipschitzWith_proximalMap hr hconv hlsc
        (Real.toNNReal_pos.2 (hα k))).continuous.measurable).comp h0
    have hsw : Measurable (fun p : H × Ω ↦ g (s p.1) p.1 p.2) :=
      measurable_eval_switch_local (hs_meas.comp measurable_fst) hg_meas
    have helse : Measurable (fun p : H × Ω ↦ p.1 - α k • g (s p.1) p.1 p.2) :=
      measurable_fst.sub (hsw.const_smul (α k))
    have hstep_m : Measurable (fun p : H × Ω ↦ primalStep r g s (α k) p.1 p.2) := by
      simp_rw [primalStep_def]
      exact Measurable.ite ((hs_meas.comp measurable_fst) (MeasurableSet.singleton 0)) hprox helse
    exact (hstep_m.sub measurable_const).norm.pow_const 2
  have h_int_next : Integrable (fun ω ↦ Φ (X ω) (ω k)) P :=
    integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int hg_sub hα hn
      hC (k + 1)
  have htower := integral_comp_eval_eq_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas h_int_next
  have hcond_int := integrable_integral_comp_eval_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas h_int_next
  have h_int_cur : Integrable (fun ω ↦ ‖X ω - y‖ ^ 2) P :=
    integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int hg_sub hα hn
      hC k
  have hδ_int : Integrable (fun ω ↦ switchGap f r y n_y (s (X ω)) (X ω)) P :=
    integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα hn hC k
  let rhs : (ℕ → Ω) → ℝ := fun ω ↦ (totalCurv lam μ k / 2) * ‖X ω - y‖ ^ 2 -
    (lam k / 2) * ((2 - L₁ * α k) * switchGap f r y n_y (s (X ω)) (X ω) - L₀ ^ 2 * α k)
  have hrhs_int : Integrable rhs P :=
    (h_int_cur.const_mul _).sub (((hδ_int.const_mul _).sub (integrable_const _)).const_mul _)
  have hlhs_int : Integrable (fun ω ↦ (totalCurv lam μ (k + 1) / 2) * ∫ ξ, Φ (X ω) ξ ∂μ₀) P :=
    hcond_int.const_mul _
  have hpw : ∀ ω, (totalCurv lam μ (k + 1) / 2) * ∫ ξ, Φ (X ω) ξ ∂μ₀ ≤ rhs ω := fun ω ↦
    primalInductionStep_cond hr hconv hlsc hf (hα k) (hlam k) (totalCurv_succ lam μ k) (hstep k)
      hn (hg_int (s (X ω)) (X ω)) (hg_sub (s (X ω)) (X ω)) (hC.at_iter k ω)
  have hint_le := integral_mono hlhs_int hrhs_int hpw
  have hL : unnormDistSq P r g s α lam μ x₀ y (k + 1) =
      ∫ ω, (totalCurv lam μ (k + 1) / 2) * ∫ ξ, Φ (X ω) ξ ∂μ₀ ∂P := by
    have heq : (fun ω ↦ ‖primalIter r g s α x₀ ω (k + 1) - y‖ ^ 2) = fun ω ↦ Φ (X ω) (ω k) := rfl
    rw [unnormDistSq_def, heq, htower, ← integral_const_mul]
  have hR : ∫ ω, rhs ω ∂P = unnormDistSq P r g s α lam μ x₀ y k - (lam k / 2) *
      ((2 - L₁ * α k) * (∫ ω, switchGap f r y n_y (s (X ω)) (X ω) ∂P) - L₀ ^ 2 * α k) := by
    have ha : ∫ ω, rhs ω ∂P = (∫ ω, (totalCurv lam μ k / 2) * ‖X ω - y‖ ^ 2 ∂P) -
        ∫ ω, (lam k / 2) * ((2 - L₁ * α k) * switchGap f r y n_y (s (X ω)) (X ω) -
          L₀ ^ 2 * α k) ∂P :=
      integral_sub (h_int_cur.const_mul _)
        (((hδ_int.const_mul _).sub (integrable_const _)).const_mul _)
    have hb : ∫ ω, ((2 - L₁ * α k) * switchGap f r y n_y (s (X ω)) (X ω) - L₀ ^ 2 * α k) ∂P =
        (∫ ω, (2 - L₁ * α k) * switchGap f r y n_y (s (X ω)) (X ω) ∂P) -
          ∫ _ : ℕ → Ω, L₀ ^ 2 * α k ∂P :=
      integral_sub (hδ_int.const_mul _) (integrable_const _)
    rw [ha, integral_const_mul, integral_const_mul, hb, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    rfl
  rw [hL, ← hR]
  exact hint_le

end PrimalInduction

section DeterministicInduction

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic Assumption C at `x` over `Measure.dirac ()` from pointwise norm-squared
bounds. -/
theorem hasSubgradQuadGrowthAt_dirac_of_le
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ : ℝ} (hL₁ : 0 ≤ L₁) {x : H}
    (hC0 : s x = 0 → ‖g 0 x + n_y‖ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x)
    (hCs : s x ≠ 0 → ‖g (s x) x‖ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x) :
    HasSubgradQuadGrowthAt (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z) r s y n_y
      L₀ L₁ x := by
  refine ⟨hL₁, fun hs ↦ ⟨integrable_const _, ?_⟩, fun hs ↦ ⟨integrable_const _, ?_⟩⟩
  · rw [integral_const, probReal_univ, one_smul]
    exact hC0 hs
  · rw [integral_const, probReal_univ, one_smul]
    exact hCs hs

/-- Deterministic one-step primal induction lemma over `Measure.dirac ()`, without
`[MeasurableSpace H]`, `[BorelSpace H]`, `[SecondCountableTopology H]`, or
`[MeasurableSpace Ω]`. -/
theorem primalInductionStep_det [CompleteSpace H]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {μ : ℝ} (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    {α lam : ℕ → ℝ} (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 ≤ lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (ω₀ : ℕ → Ω) (k : ℕ)
    (hg_sub : g (s (primalIter r g s α x₀ ω₀ k)) (primalIter r g s α x₀ ω₀ k) (ω₀ k) ∈
      TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (f (s (primalIter r g s α x₀ ω₀ k)) z : EReal))
        (primalIter r g s α x₀ ω₀ k))
    (hC : HasSubgradQuadGrowthAt (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ k)) r s y n_y L₀ L₁ (primalIter r g s α x₀ ω₀ k)) :
    let x := primalIter r g s α x₀ ω₀
    (totalCurv lam μ (k + 1) / 2) * ‖x (k + 1) - y‖ ^ 2 ≤
      (totalCurv lam μ k / 2) * ‖x k - y‖ ^ 2 -
        (lam k / 2) * ((2 - L₁ * α k) * switchGap f r y n_y (s (x k)) (x k) -
          L₀ ^ 2 * α k) := by
  dsimp only
  let xk := primalIter r g s α x₀ ω₀ k
  let g' : Fin (m + 1) → H → Unit → H := fun i z _ ↦ g i z (ω₀ k)
  have hg_int : Integrable (g' (s xk) xk) (Measure.dirac ()) := integrable_const _
  have hg_sub' : (∫ ξ, g' (s xk) xk ξ ∂Measure.dirac ()) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s xk) z : EReal)) xk := by
    rw [integral_const, probReal_univ, one_smul]
    exact hg_sub
  have hcond := primalInductionStep_cond (μ₀ := Measure.dirac ()) hr hconv hlsc hf
    (hα k) (hlam k) (totalCurv_succ lam μ k) (hstep k) hn hg_int hg_sub' hC
  have hint_eq : (∫ ξ : Unit, ‖primalStep r g' s (α k) xk ξ - y‖ ^ 2 ∂Measure.dirac ()) =
      ‖primalIter r g s α x₀ ω₀ (k + 1) - y‖ ^ 2 := by
    have hfun : (fun ξ : Unit ↦ ‖primalStep r g' s (α k) xk ξ - y‖ ^ 2) =
        fun _ ↦ ‖primalIter r g s α x₀ ω₀ (k + 1) - y‖ ^ 2 := rfl
    rw [hfun, integral_const, probReal_univ, one_smul]
  rwa [hint_eq] at hcond

/-- Deterministic one-step primal induction lemma for zero regularizer (`r = 0`, `n_y = 0`),
requiring neither `[CompleteSpace H]` nor any measurability assumptions on `H` or `Ω`. -/
theorem primalInductionStep_det_zero_reg
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {μ : ℝ} (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    {α lam : ℕ → ℝ} (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 ≤ lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    {x₀ y : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (k : ℕ)
    (hg_sub : g (s (primalIter 0 g s α x₀ ω₀ k)) (primalIter 0 g s α x₀ ω₀ k) (ω₀ k) ∈
      TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (f (s (primalIter 0 g s α x₀ ω₀ k)) z : EReal))
        (primalIter 0 g s α x₀ ω₀ k))
    (hC : HasSubgradQuadGrowthAt (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ k)) 0 s y 0 L₀ L₁ (primalIter 0 g s α x₀ ω₀ k)) :
    let x := primalIter 0 g s α x₀ ω₀
    (totalCurv lam μ (k + 1) / 2) * ‖x (k + 1) - y‖ ^ 2 ≤
      (totalCurv lam μ k / 2) * ‖x k - y‖ ^ 2 -
        (lam k / 2) * ((2 - L₁ * α k) * switchGap f 0 y 0 (s (x k)) (x k) -
          L₀ ^ 2 * α k) := by
  dsimp only
  let xk := primalIter 0 g s α x₀ ω₀ k
  let v := g (s xk) xk (ω₀ k)
  have hx_next : primalIter 0 g s α x₀ ω₀ (k + 1) = xk - α k • v := by
    rw [primalIter_succ, primalStep_zero_reg]
  have hnorm_eq : ‖primalIter 0 g s α x₀ ω₀ (k + 1) - y‖ ^ 2 =
      ‖xk - y‖ ^ 2 - 2 * α k * ⟪v, xk - y⟫_ℝ + (α k) ^ 2 * ‖v‖ ^ 2 := by
    rw [hx_next, show xk - α k • v - y = (xk - y) - α k • v by module, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hα k).le, mul_pow,
      real_inner_comm (xk - y)]
    ring
  have hsc_lb : switchGap f 0 y 0 (s xk) xk + (μ / 2) * ‖xk - y‖ ^ 2 ≤ ⟪v, xk - y⟫_ℝ := by
    have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential (hf (s xk)) hg_sub y
    have hflip : ⟪v, y - xk⟫_ℝ = -⟪v, xk - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev y xk, hflip] at hsc
    have hsc' : f (s xk) xk - ⟪v, xk - y⟫_ℝ + μ / 2 * ‖xk - y‖ ^ 2 ≤ f (s xk) y := by linarith
    by_cases hs : s xk = 0
    · rw [hs, switchGap_zero, relaxedObj_def, relaxedObj_self]
      simp only [Pi.zero_apply, EReal.toReal_zero, add_zero, inner_zero_left]
      rw [hs] at hsc'
      linarith
    · rw [switchGap_of_ne_zero _ _ _ _ hs]
      linarith
  have hv_ub : ‖v‖ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk := by
    by_cases hs : s xk = 0
    · have hle := hC.le_of_eq_zero hs
      rw [integral_const, probReal_univ, one_smul, add_zero] at hle
      simpa only [v, hs] using hle
    · have hle := hC.le_of_ne_zero hs
      rw [integral_const, probReal_univ, one_smul] at hle
      exact hle
  have hstep_le : ‖primalIter 0 g s α x₀ ω₀ (k + 1) - y‖ ^ 2 ≤
      ‖xk - y‖ ^ 2 - 2 * α k * (switchGap f 0 y 0 (s xk) xk + (μ / 2) * ‖xk - y‖ ^ 2) +
        (α k) ^ 2 * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk) := by
    have hα_nn : 0 ≤ 2 * α k := mul_nonneg zero_le_two (hα k).le
    have hα2_nn : 0 ≤ (α k) ^ 2 := sq_nonneg _
    nlinarith [hnorm_eq, hsc_lb, hv_ub]
  have hw_nn : 0 ≤ totalCurv lam μ (k + 1) := by
    have : totalCurv lam μ (k + 1) = lam k / α k := eq_div_of_mul_eq (hα k).ne' (hstep k)
    rw [this]; exact div_nonneg (hlam k) (hα k).le
  have h1 := mul_le_mul_of_nonneg_left hstep_le (div_nonneg hw_nn zero_le_two)
  refine h1.trans_eq ?_
  have hsq : totalCurv lam μ (k + 1) / 2 *
        ((α k) ^ 2 * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk)) =
      lam k / 2 * (α k * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk)) := by
    calc totalCurv lam μ (k + 1) / 2 *
          ((α k) ^ 2 * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk))
        = (totalCurv lam μ (k + 1) * α k) / 2 *
            (α k * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk)) := by ring
      _ = lam k / 2 * (α k * (L₀ ^ 2 + L₁ * switchGap f 0 y 0 (s xk) xk)) := by rw [hstep k]
  have hlin : totalCurv lam μ (k + 1) / 2 *
        (2 * α k * (switchGap f 0 y 0 (s xk) xk + μ / 2 * ‖xk - y‖ ^ 2)) =
      lam k * switchGap f 0 y 0 (s xk) xk + (μ * lam k) / 2 * ‖xk - y‖ ^ 2 := by
    calc totalCurv lam μ (k + 1) / 2 *
          (2 * α k * (switchGap f 0 y 0 (s xk) xk + μ / 2 * ‖xk - y‖ ^ 2))
        = (totalCurv lam μ (k + 1) * α k) *
            (switchGap f 0 y 0 (s xk) xk + μ / 2 * ‖xk - y‖ ^ 2) := by ring
      _ = lam k * switchGap f 0 y 0 (s xk) xk + (μ * lam k) / 2 * ‖xk - y‖ ^ 2 := by
          rw [hstep k]; ring
  rw [mul_add, mul_sub, hsq, hlin, totalCurv_succ lam μ k]; ring

end DeterministicInduction
end Papers.arxiv_2305_17323
end
end
