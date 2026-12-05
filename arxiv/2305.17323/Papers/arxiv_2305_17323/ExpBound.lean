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

public import Papers.arxiv_2305_17323.Induction

/-!
# Exponential Iterate Bounds (`prop:exp-bound`) and `L₁ = 0` Analysis (`arXiv:2305.17323`)

Formalizes Proposition `prop:exp-bound` from Section 3.2 of Grimmer–Li (*Some Primal-Dual Theory
for Subgradient Methods for Strongly Convex Optimization*), together with sharp `L₁ = 0`
linear-in-`T` bounds, a boundary sharpness witness for the `0 < L₁` denominator guard, and a
`[Nontrivial H]` witness:

1. **Expectation gap bound and exponential iterate envelope (`prop:exp-bound`, `0 < L₁`)**:
   `expect_switchGap_abs_le`, `abs_expect_switchGap_le`, `expect_norm_sub_sq_step_le`, and
   `expect_norm_sub_sq_le_pow`.
2. **Sharp `L₁ = 0` (uniformly Lipschitz) linear-in-`T` bounds**:
   `expect_norm_sub_sq_le_linear_of_L1_zero_of_opt` (for `(xOpt, nOpt)`) and
   `expect_norm_sub_sq_le_linear_of_L1_zero` (for arbitrary `y` with `n_y ∈ ∂r(y)`, e.g. `xSL`).
3. **Boundary sharpness at `L₁ = 0` (`prop_exp_bound_L1_zero_sharpness`) and `[Nontrivial H]`
   witness (`exists_expect_norm_sub_sq_le_pow_witness`)**.

## Source correspondence
Section 3.2 of `super-results.tex`: `prop:exp-bound` (`497–520`).

## Formalization notes
None (`prop:exp-bound` divides by `L₁` and `L₁²` and uses `b > 1`, so `expect_norm_sub_sq_le_pow`
states `0 < L₁` explicitly while `expect_norm_sub_sq_le_linear_of_L1_zero` covers `L₁ = 0`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Step-size and curvature inequalities for `prop:exp-bound` -/

section Helpers

/-- From `totalCurv lam μ (k + 1) * α k = lam k` with `0 < μ`, `∀ i ≤ k, 0 ≤ lam i`, and
`0 < lam k`, the primal stepsize satisfies `α k ≤ 1 / μ`. -/
theorem alpha_le_inv_mu {lam α : ℕ → ℝ} {μ : ℝ} {k : ℕ} (hμ : 0 < μ)
    (hlam_nn : ∀ i ≤ k, 0 ≤ lam i) (hlam_pos : 0 < lam k)
    (hstep : totalCurv lam μ (k + 1) * α k = lam k) : α k ≤ 1 / μ := by
  have hcurv_k : 0 ≤ totalCurv lam μ k :=
    totalCurv_nonneg hμ.le fun i hi ↦ hlam_nn i (Nat.le_of_lt hi)
  have hcurv_succ : μ * lam k ≤ totalCurv lam μ (k + 1) := by
    rw [totalCurv_succ]; linarith
  by_cases hα0 : α k ≤ 0
  · exact hα0.trans (by positivity)
  · push Not at hα0
    have hmul : (μ * lam k) * α k ≤ lam k := by
      calc (μ * lam k) * α k ≤ totalCurv lam μ (k + 1) * α k :=
            mul_le_mul_of_nonneg_right hcurv_succ hα0.le
        _ = lam k := hstep
    have hμα : μ * α k ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hlam_pos
      simpa [one_mul, mul_assoc, mul_comm (lam k)] using hmul
    exact (le_div_iff₀' hμ).2 hμα

private lemma abs_two_sub_mul_le {μ L₁ a : ℝ} (hL₁ : 0 ≤ L₁) (ha_pos : 0 < a)
    (ha_le : a ≤ 1 / μ) : |2 - L₁ * a| ≤ max 2 (L₁ / μ - 2) := by
  have hLa_nn : 0 ≤ L₁ * a := mul_nonneg hL₁ ha_pos.le
  have hLa_le : L₁ * a ≤ L₁ / μ := (mul_le_mul_of_nonneg_left ha_le hL₁).trans_eq (by ring)
  refine abs_le.2 ⟨?_, ?_⟩
  · have : 2 - L₁ * a ≥ 2 - L₁ / μ := by linarith
    linarith [le_max_right (2 : ℝ) (L₁ / μ - 2)]
  · linarith [le_max_left (2 : ℝ) (L₁ / μ - 2)]

end Helpers

/-! ### 2. `prop:exp-bound` (`0 < L₁`) -/

section PropExpBound

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- Trajectory-level Part 1 of `prop:exp-bound` (`0 < L₁`):
`∫ |δ_k(y)| ∂P ≤ L₁ * ∫ ‖x_k - y‖² ∂P + L₀^2 / L₁`. -/
theorem expect_switchGap_abs_le {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∫ ω, |switchGap f r y n_y (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k)| ∂P ≤
      L₁ * (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) + L₀ ^ 2 / L₁ := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hδ_int := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hn hC k
  have hsq_int := integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int
    hg_sub hα hn hC k
  have hmono := integral_mono hδ_int.abs ((hsq_int.const_mul L₁).add (integrable_const _))
    fun ω ↦ switchGap_abs_le hμ.le hL₁ hf (fun x ↦ hg_int (s x) x) (fun x ↦ hg_sub (s x) x)
      (hC.at_iter k ω)
  have hadd : (∫ ω, (L₁ * ‖primalIter r g s α x₀ ω k - y‖ ^ 2 + L₀ ^ 2 / L₁) ∂P) =
      L₁ * (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) + L₀ ^ 2 / L₁ := by
    rw [integral_add (hsq_int.const_mul L₁) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  exact hmono.trans_eq hadd

/-- Absolute value of expected `switchGap` along iterates (`0 < L₁`):
`|∫ δ_k(y) ∂P| ≤ L₁ * ∫ ‖x_k - y‖² ∂P + L₀^2 / L₁`. -/
theorem abs_expect_switchGap_le {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ y n_y : H} {μ L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    |∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) ∂P| ≤
      L₁ * (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) + L₀ ^ 2 / L₁ := by
  have h1 : |∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k) ∂Measure.infinitePi (fun _ : ℕ ↦ μ₀)| ≤
      ∫ ω, |switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k)| ∂Measure.infinitePi (fun _ : ℕ ↦ μ₀) :=
    abs_integral_le_integral_abs
  exact h1.trans (expect_switchGap_abs_le hr hconv hlsc hμ hL₁ hf hs_meas hg_meas hg_int hg_sub hα
    hn hC k)

private lemma expect_norm_sub_sq_succ_le_raw {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∫ ω, ‖primalIter r g s α x₀ ω (k + 1) - y‖ ^ 2 ∂P ≤
      (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) -
        α k * ((2 - L₁ * α k) *
          (∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
            (primalIter r g s α x₀ ω k) ∂P) - L₀ ^ 2 * α k) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hpr := primalInductionStep hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
    (fun t ↦ (hlam t).le) hstep hn hC k
  dsimp only at hpr
  rw [unnormDistSq_def, unnormDistSq_def] at hpr
  have hW_pos : 0 < totalCurv lam μ (k + 1) :=
    totalCurv_pos (Nat.succ_pos k) hμ fun i _ ↦ hlam i
  have hW2_pos : 0 < totalCurv lam μ (k + 1) / 2 := div_pos hW_pos zero_lt_two
  have hdiv := div_le_div_of_nonneg_right hpr hW2_pos.le
  rw [mul_div_cancel_left₀ _ hW2_pos.ne'] at hdiv
  have hcurv_le : totalCurv lam μ k / totalCurv lam μ (k + 1) ≤ 1 := by
    refine (div_le_one hW_pos).2 ?_
    rw [totalCurv_succ]
    linarith [mul_pos hμ (hlam k)]
  have hak_nn : 0 ≤ ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hcoef_le : totalCurv lam μ k / totalCurv lam μ (k + 1) *
      (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) ≤
      ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_right hcurv_le hak_nn).trans_eq (one_mul _)
  have hsub_split : ((totalCurv lam μ k / 2) *
        (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) -
      (lam k / 2) * ((2 - L₁ * α k) * (∫ ω, switchGap f r y n_y
        (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) ∂P) - L₀ ^ 2 * α k)) /
      (totalCurv lam μ (k + 1) / 2) =
      (totalCurv lam μ k / totalCurv lam μ (k + 1)) *
        (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) -
      α k * ((2 - L₁ * α k) * (∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k) ∂P) - L₀ ^ 2 * α k) := by
    have hk : lam k = totalCurv lam μ (k + 1) * α k := (hstep k).symm
    rw [hk]; field_simp [hW_pos.ne']
  rw [hsub_split] at hdiv
  linarith

/-- One-step affine recurrence inequality for `E[‖x_k - y‖²]` (`super-results.tex:513–517`)
when `0 < L₁`. -/
theorem expect_norm_sub_sq_step_le {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let M : ℝ := max 2 (L₁ / μ - 2)
    ∫ ω, ‖primalIter r g s α x₀ ω (k + 1) - y‖ ^ 2 ∂P ≤
      (1 + M * L₁ / μ) * (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) +
        (M / μ * (L₀ ^ 2 / L₁) + L₀ ^ 2 / μ ^ 2) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let M : ℝ := max 2 (L₁ / μ - 2)
  let ak := ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P
  let ak1 := ∫ ω, ‖primalIter r g s α x₀ ω (k + 1) - y‖ ^ 2 ∂P
  let Eδ := ∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
    (primalIter r g s α x₀ ω k) ∂P
  have hraw : ak1 ≤ ak - α k * ((2 - L₁ * α k) * Eδ - L₀ ^ 2 * α k) :=
    expect_norm_sub_sq_succ_le_raw hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα hlam
      hstep hn hC k
  have hak_nn : 0 ≤ ak := integral_nonneg fun _ ↦ sq_nonneg _
  have hEδ_abs : |Eδ| ≤ L₁ * ak + L₀ ^ 2 / L₁ :=
    abs_expect_switchGap_le hr hconv hlsc hμ hL₁ hf hs_meas hg_meas hg_int hg_sub hα hn hC k
  have hα_le : α k ≤ 1 / μ :=
    alpha_le_inv_mu hμ (fun i _ ↦ (hlam i).le) (hlam k) (hstep k)
  have hmod_le : |2 - L₁ * α k| ≤ M :=
    abs_two_sub_mul_le hL₁.le (hα k) hα_le
  have hneg_prod : -((2 - L₁ * α k) * Eδ) ≤ M * (L₁ * ak + L₀ ^ 2 / L₁) := by
    calc -((2 - L₁ * α k) * Eδ) ≤ |(2 - L₁ * α k) * Eδ| := neg_le_abs _
      _ = |2 - L₁ * α k| * |Eδ| := abs_mul _ _
      _ ≤ M * (L₁ * ak + L₀ ^ 2 / L₁) :=
          mul_le_mul hmod_le hEδ_abs (abs_nonneg _) (zero_le_two.trans (le_max_left _ _))
  have hstep1 : ak1 ≤ ak + α k * (M * (L₁ * ak + L₀ ^ 2 / L₁) + L₀ ^ 2 * α k) := by
    have hmul : α k * (-((2 - L₁ * α k) * Eδ) + L₀ ^ 2 * α k) ≤
        α k * (M * (L₁ * ak + L₀ ^ 2 / L₁) + L₀ ^ 2 * α k) :=
      mul_le_mul_of_nonneg_left (by linarith) (hα k).le
    linarith
  have hM_nn : 0 ≤ M := zero_le_two.trans (le_max_left _ _)
  have hrhs_nn : 0 ≤ M * (L₁ * ak + L₀ ^ 2 / L₁) :=
    mul_nonneg hM_nn (add_nonneg (mul_nonneg hL₁.le hak_nn) (div_nonneg (sq_nonneg _) hL₁.le))
  have hterm1 : α k * (M * (L₁ * ak + L₀ ^ 2 / L₁)) ≤
      (1 / μ) * (M * (L₁ * ak + L₀ ^ 2 / L₁)) :=
    mul_le_mul_of_nonneg_right hα_le hrhs_nn
  have hterm2 : α k * (L₀ ^ 2 * α k) ≤ (1 / μ) * (L₀ ^ 2 * (1 / μ)) :=
    mul_le_mul hα_le (mul_le_mul_of_nonneg_left hα_le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hα k).le) (div_nonneg zero_le_one hμ.le)
  have heq_rhs : (1 + M * L₁ / μ) * ak + (M / μ * (L₀ ^ 2 / L₁) + L₀ ^ 2 / μ ^ 2) =
      ak + (1 / μ) * (M * (L₁ * ak + L₀ ^ 2 / L₁)) + (1 / μ) * (L₀ ^ 2 * (1 / μ)) := by
    ring
  rw [heq_rhs]
  change ak1 ≤ _
  linarith

/-- **Repaired Proposition `prop:exp-bound` (`super-results.tex:497–502`, Part 2, `0 < L₁`)**:
under Assumptions A and C (`0 < L₁`) with `(eq:alpha-lambda)` (`βbar = 0`),
`E[‖x_T - y‖²] ≤ (1 + max{2, L₁ / μ - 2} * L₁ / μ) ^ T * (‖x₀ - y‖² + L₀² / L₁² +
  L₀² / (μ * max{2, L₁ / μ - 2} * L₁))`. -/
theorem expect_norm_sub_sq_le_pow {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let M : ℝ := max 2 (L₁ / μ - 2)
    ∫ ω, ‖primalIter r g s α x₀ ω T - y‖ ^ 2 ∂P ≤
      (1 + M * L₁ / μ) ^ T *
        (‖x₀ - y‖ ^ 2 + L₀ ^ 2 / L₁ ^ 2 + L₀ ^ 2 / (μ * M * L₁)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let M : ℝ := max 2 (L₁ / μ - 2)
  let a : ℕ → ℝ := fun k ↦ ∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P
  let b : ℝ := 1 + M * L₁ / μ
  let c : ℝ := M / μ * (L₀ ^ 2 / L₁) + L₀ ^ 2 / μ ^ 2
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hb_gt : 1 < b := by
    have : 0 < M * L₁ / μ := by positivity
    dsimp [b]; linarith
  have hc_nn : 0 ≤ c := by positivity
  have hrec : ∀ k, a (k + 1) ≤ b * a k + c := fun k ↦
    expect_norm_sub_sq_step_le hr hconv hlsc hμ hL₁ hf hs_meas hg_meas hg_int hg_sub hα hlam
      hstep hn hC k
  have hbound := affine_recurrence_le_pow hb_gt hc_nn hrec T
  have ha0 : a 0 = ‖x₀ - y‖ ^ 2 := by
    simp [a, integral_const, probReal_univ]
  have hdiv : c / (b - 1) = L₀ ^ 2 / L₁ ^ 2 + L₀ ^ 2 / (μ * M * L₁) := by
    dsimp [b, c]
    have hsub : 1 + M * L₁ / μ - 1 = M * L₁ / μ := by ring
    rw [hsub]
    field_simp [hμ.ne', hL₁.ne', hM_pos.ne']
  rw [ha0, hdiv] at hbound
  exact hbound.trans_eq (by ring)

end PropExpBound

/-! ### 3. Sharp `L₁ = 0` linear-in-`T` iterate bounds -/

section L1Zero

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- One-step `L₁ = 0` bound when `0 ≤ switchGap`:
`E[‖x_{k+1} - y‖²] ≤ E[‖x_k - y‖²] + L₀² / μ²`. -/
theorem expect_norm_sub_sq_step_le_of_L1_zero_of_nonneg {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {L₀ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ 0 α x₀) (k : ℕ)
    (hδ_nn : ∀ ω, 0 ≤ switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k)) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∫ ω, ‖primalIter r g s α x₀ ω (k + 1) - y‖ ^ 2 ∂P ≤
      (∫ ω, ‖primalIter r g s α x₀ ω k - y‖ ^ 2 ∂P) + L₀ ^ 2 / μ ^ 2 := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hraw := expect_norm_sub_sq_succ_le_raw hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub
    hα hlam hstep hn hC k
  dsimp only at hraw
  rw [zero_mul, sub_zero] at hraw
  have hEδ_nn : 0 ≤ ∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k) ∂P := integral_nonneg hδ_nn
  have hα_le : α k ≤ 1 / μ := alpha_le_inv_mu hμ (fun i _ ↦ (hlam i).le) (hlam k) (hstep k)
  have hα2 : L₀ ^ 2 * (α k) ^ 2 ≤ L₀ ^ 2 / μ ^ 2 := by
    have ha2 : (α k) ^ 2 ≤ (1 / μ) ^ 2 := pow_le_pow_left₀ (hα k).le hα_le 2
    exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)).trans_eq (by ring)
  have hprod_nn : 0 ≤ 2 * α k * (∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
      (primalIter r g s α x₀ ω k) ∂P) := mul_nonneg (mul_nonneg zero_le_two (hα k).le) hEδ_nn
  linarith

/-- **Sharp `L₁ = 0` bound at `(xOpt, nOpt)`**: under Assumptions A and C (`L₁ = 0`),
optimal `(xOpt, nOpt)`, and switching map `s`,
`E[‖x_T - xOpt‖²] ≤ ‖x₀ - xOpt‖² + T * (L₀² / μ²)` (linear in `T`, instead of exponential). -/
theorem expect_norm_sub_sq_le_linear_of_L1_zero_of_opt {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ 0 α x₀) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∫ ω, ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2 ∂P ≤
      ‖x₀ - xOpt‖ ^ 2 + (T : ℝ) * (L₀ ^ 2 / μ ^ 2) := by
  dsimp only
  induction T with
  | zero => simp [integral_const, probReal_univ]
  | succ k ih =>
    have hstep_k := expect_norm_sub_sq_step_le_of_L1_zero_of_nonneg (k := k) hr hconv hlsc hμ hf
      hs_meas hg_meas hg_int hg_sub hα hlam hstep hnOpt.mem_subdifferential hC fun ω ↦
      switchGap_nonneg_of_isOptSubgradient hopt hnOpt (fun h0 ↦ (hs.eq_zero_iff _).1 h0)
        (fun hne ↦ hs.apply_pos_of_ne_zero hne)
    push_cast
    linarith

/-- **Sharp `L₁ = 0` bound for general `y` (e.g. `y = xSL`)**: with reference subgradients
`g_y i ∈ ∂(f i)(y)`, setting `B₀ = max ‖g_y 0 + n_y‖² / (2 μ) (sup_{i} ‖g_y i‖² / (2 μ))`,
`E[‖x_T - y‖²] ≤ ‖x₀ - y‖² + T * (2 * B₀ / μ + L₀² / μ²)`. -/
theorem expect_norm_sub_sq_le_linear_of_L1_zero {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ y n_y : H} {g_y : Fin (m + 1) → H}
    {L₀ : ℝ} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hg_y : ∀ i, g_y i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) y)
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ 0 α x₀) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let B₀ : ℝ := max (‖g_y 0 + n_y‖ ^ 2 / (2 * μ))
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ))
    ∫ ω, ‖primalIter r g s α x₀ ω T - y‖ ^ 2 ∂P ≤
      ‖x₀ - y‖ ^ 2 + (T : ℝ) * (2 * B₀ / μ + L₀ ^ 2 / μ ^ 2) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let B₀ : ℝ := max (‖g_y 0 + n_y‖ ^ 2 / (2 * μ))
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ))
  have hB₀_nn : 0 ≤ B₀ := le_max_of_le_left (by positivity)
  induction T with
  | zero => simp [integral_const, probReal_univ]
  | succ k ih =>
    have hraw := expect_norm_sub_sq_succ_le_raw hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub
      hα hlam hstep hn hC k
    dsimp only at hraw
    rw [zero_mul, sub_zero] at hraw
    have hδ_int := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
      hg_sub hα hn hC k
    have hpw_low : ∀ ω, -B₀ ≤ switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k) := fun ω ↦ by
      set x := primalIter r g s α x₀ ω k
      by_cases hs : s x = 0
      · rw [hs]
        exact (neg_le_neg (le_max_left _ _)).trans
          (neg_div_le_switchGap_zero (r := r) hμ (hf 0) (n_y := n_y) (hg_y 0) x)
      · have hle : ‖g_y (s x)‖ ^ 2 / (2 * μ) ≤ B₀ :=
          (Finset.le_sup' (fun i : Fin (m + 1) ↦ ‖g_y i‖ ^ 2 / (2 * μ))
            (Finset.mem_univ (s x))).trans (le_max_right _ _)
        exact (neg_le_neg hle).trans
          (neg_div_le_switchGap_of_ne_zero (r := r) hμ hs (hf (s x)) (hg_y (s x)) x)
    have hEδ_low : -B₀ ≤ ∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k) ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const _) hδ_int hpw_low
    have hα_le : α k ≤ 1 / μ := alpha_le_inv_mu hμ (fun i _ ↦ (hlam i).le) (hlam k) (hstep k)
    have hneg_2 : -(2 * α k * (∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
        (primalIter r g s α x₀ ω k) ∂P)) ≤ 2 * B₀ / μ := by
      calc -(2 * α k * ∫ ω, switchGap f r y n_y (s (primalIter r g s α x₀ ω k))
              (primalIter r g s α x₀ ω k) ∂P)
          ≤ 2 * α k * B₀ := by nlinarith [(hα k).le]
        _ ≤ 2 * (1 / μ) * B₀ := by nlinarith
        _ = 2 * B₀ / μ := by ring
    have hα2 : L₀ ^ 2 * (α k) ^ 2 ≤ L₀ ^ 2 / μ ^ 2 := by
      have ha2 : (α k) ^ 2 ≤ (1 / μ) ^ 2 := pow_le_pow_left₀ (hα k).le hα_le 2
      exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)).trans_eq (by ring)
    push_cast
    linarith

end L1Zero

/-! ### 4. Boundary sharpness at `L₁ = 0` and `[Nontrivial H]` witness -/

section CounterexampleAndWitness

/-- **Boundary sharpness at `L₁ = 0` (`prop:exp-bound`, `super-results.tex:497–502`)**:
for `H = ℝ`, `Ω = Bool` with uniform probability measure `μ₀`, `f 0 x = x ^ 2 / 2` (`μ = 1`),
`g 0 x b = x + if b then 1 else -1`, `r = 0`, `λ_k = 1`, `α_k = 1 / (k + 1)`, `x₀ = 0`,
`xOpt = 0`, `nOpt = 0`:
1. All standing assumptions A–C and `(eq:alpha-lambda)` hold with `L₀ = 2` and `L₁ = 0`.
2. At `T = 1`, `E[‖x_1 - 0‖²] = 1` and `|δ_1(0)| = 1 / 2` everywhere, while `L₁ = 0` yields
   `b = 1 + max 2 (L₁ / μ - 2) * L₁ / μ = 1` (confirming sharpness of `0 < L₁` for `b > 1` and
   for the `L₀² / L₁` and `L₀² / L₁²` denominators). -/
theorem prop_exp_bound_L1_zero_sharpness :
    let μ₀ : Measure Bool :=
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let g : Fin 1 → ℝ → Bool → ℝ := fun _ x b ↦ x + if b then 1 else -1
    let s : ℝ → Fin 1 := fun _ ↦ 0
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let lam : ℕ → ℝ := fun _ ↦ 1
    let L₀ : ℝ := 2
    let L₁ : ℝ := 0
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    IsProbabilityMeasure μ₀ ∧
      IsUniformlyStronglyConvex f 1 ∧
      IsConstrainedOpt f 0 0 ∧
      IsOptSubgradient f 0 0 0 ∧
      IsSlaterPoint f 0 0 ∧
      (∀ i x, Integrable (g i x) μ₀) ∧
      (∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f i z : EReal)) x) ∧
      (∀ t, totalCurv lam 1 (t + 1) * α t = lam t) ∧
      HasSubgradQuadGrowth μ₀ f g 0 s 0 0 L₀ L₁ α 0 ∧
      (1 + max 2 (L₁ / 1 - 2) * L₁ / 1 = 1) ∧
      (∀ ω : ℕ → Bool,
        L₁ * ‖primalIter 0 g s α 0 ω 1 - 0‖ ^ 2 + L₀ ^ 2 / L₁ <
          |switchGap f 0 0 0 (s (primalIter 0 g s α 0 ω 1)) (primalIter 0 g s α 0 ω 1)|) ∧
      (1 + max 2 (L₁ / 1 - 2) * L₁ / 1) ^ 1 *
        (‖(0 : ℝ) - 0‖ ^ 2 + L₀ ^ 2 / L₁ ^ 2 + L₀ ^ 2 / (1 * max 2 (L₁ / 1 - 2) * L₁)) <
          ∫ ω, ‖primalIter 0 g s α 0 ω 1 - 0‖ ^ 2 ∂P := by
  dsimp only
  let μ₀ : Measure Bool :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
  let g : Fin 1 → ℝ → Bool → ℝ := fun _ x b ↦ x + if b then 1 else -1
  let s : ℝ → Fin 1 := fun _ ↦ 0
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let lam : ℕ → ℝ := fun _ ↦ 1
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    norm_cast
    norm_num⟩
  have hf_sc : IsUniformlyStronglyConvex f 1 := fun i ↦ by
    have heq : f i = quadAnchor (0 : ℝ) 1 (0 : ℝ) := by ext x; simp [f, quadAnchor_def]; ring
    rw [heq]; exact strongConvexOn_quadAnchor 0 1 0
  have hopt : IsConstrainedOpt f 0 0 := by
    refine ⟨isConstraintsFeasible_zero f 0, by simp, by simp, fun x _ ↦ ?_⟩
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      EReal.coe_zero, Pi.zero_apply, add_zero, EReal.coe_nonneg]
    exact div_nonneg (sq_nonneg x) zero_le_two
  have hn0 : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal) 0 :=
    (TauCeti.mem_subdifferential_iff (innerₗ ℝ)).2 ⟨by simp, by simp, fun _ ↦ by simp⟩
  have hopt_sub : IsOptSubgradient f 0 0 0 := ⟨hn0, fun x _ ↦ by
    rw [relaxedObj_self, relaxedObj_def]
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Pi.zero_apply, EReal.toReal_zero, add_zero, inner_zero_left]
    exact div_nonneg (sq_nonneg x) zero_le_two⟩
  have hSL : IsSlaterPoint f 0 0 := (isSlaterPoint_zero_constraints f 0 0).2 ⟨0, hn0⟩
  have hint_g : ∀ i x, Integrable (g i x) μ₀ := fun _ _ ↦ Integrable.of_finite
  have hmean_g : ∀ i x, ∫ ξ, g i x ξ ∂μ₀ = x := fun _ x ↦ by
    have : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hi1 : Integrable (fun b : Bool ↦ x + if b then 1 else -1)
        (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have hi2 : Integrable (fun b : Bool ↦ x + if b then 1 else -1)
        (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    simp only [g, μ₀, integral_add_measure hi1 hi2, integral_smul_measure,
      integral_dirac, ↓reduceIte, Bool.false_eq_true, ENNReal.coe_toReal, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
    ring
  have hsub_g : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f i z : EReal)) x := fun i x ↦ by
    rw [hmean_g i x, TauCeti.mem_subdifferential_coe_iff]
    intro z
    simp only [f, innerₗ_apply_apply]
    rw [RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (z - x)]
  have hstep : ∀ t, totalCurv lam 1 (t + 1) * α t = lam t := fun t ↦ by
    simp only [totalCurv_def, totalDualWeight_def, lam, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul, α]
    push_cast
    rw [one_div]
    exact mul_inv_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0)
  have hx_bound : ∀ k (ξ : ℕ → Bool), |primalIter (0 : ℝ → EReal) g s α 0 ξ k| ≤ 1 := fun k ξ ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [primalIter_succ, primalStep_zero_reg]
      simp only [s, g, α, smul_eq_mul]
      set x := primalIter (0 : ℝ → EReal) g s α 0 ξ k
      set e : ℝ := if ξ k then 1 else -1
      have he : |e| ≤ 1 := by dsimp [e]; split_ifs <;> norm_num
      have hrewrite : x - 1 / ((k : ℝ) + 1) * (x + e) =
          ((k : ℝ) / ((k : ℝ) + 1)) * x - (1 / ((k : ℝ) + 1)) * e := by
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]; ring
      rw [hrewrite]
      have hk1 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
      have hk2 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      calc |((k : ℝ) / ((k : ℝ) + 1)) * x - (1 / ((k : ℝ) + 1)) * e|
          ≤ |((k : ℝ) / ((k : ℝ) + 1)) * x| + |(1 / ((k : ℝ) + 1)) * e| := abs_sub _ _
        _ = ((k : ℝ) / ((k : ℝ) + 1)) * |x| + (1 / ((k : ℝ) + 1)) * |e| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk1, abs_of_nonneg hk2]
        _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * 1 + (1 / ((k : ℝ) + 1)) * 1 := by gcongr
        _ = 1 := by
            have hk : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk]
  have hC : HasSubgradQuadGrowth μ₀ f g 0 s 0 0 2 0 α 0 := fun k ξ ↦ by
    refine ⟨le_rfl, fun _ ↦ ⟨Integrable.of_finite, ?_⟩, fun hs_ne ↦ absurd (Fin.eq_zero _) hs_ne⟩
    have h4 : ∫ b : Bool, ‖g 0 (primalIter (0 : ℝ → EReal) g s α 0 ξ k) b + 0‖ ^ 2 ∂μ₀ ≤
        ∫ _ : Bool, (4 : ℝ) ∂μ₀ := by
      refine integral_mono Integrable.of_finite (integrable_const _) fun b ↦ ?_
      have hxb := hx_bound k ξ
      have he : |(if b then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
      have hn2 : |primalIter (0 : ℝ → EReal) g s α 0 ξ k + if b then (1 : ℝ) else -1| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      simpa only [g, add_zero, Real.norm_eq_abs, sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg _) hn2 2).trans_eq (by norm_num)
    rw [integral_const, probReal_univ, one_smul] at h4
    exact le_trans h4 (by norm_num)
  have hx1_val : ∀ ω : ℕ → Bool, primalIter (0 : ℝ → EReal) g s α 0 ω 1 =
      if ω 0 then -1 else 1 := fun ω ↦ by
    rw [primalIter_succ, primalStep_zero_reg, primalIter_zero]
    simp only [α, Nat.cast_zero, zero_add, div_one, g, zero_add, smul_eq_mul, one_mul, zero_sub]
    split_ifs <;> norm_num
  have hx1_sq : ∀ ω : ℕ → Bool, ‖primalIter (0 : ℝ → EReal) g s α 0 ω 1 - 0‖ ^ 2 = 1 := fun ω ↦ by
    rw [hx1_val ω]
    split_ifs <;> norm_num
  refine ⟨hprob, hf_sc, hopt, hopt_sub, hSL, hint_g, hsub_g, hstep, hC, ?_, fun ω ↦ ?_, ?_⟩
  · norm_num
  · change 0 * ‖primalIter (0 : ℝ → EReal) g s α 0 ω 1 - 0‖ ^ 2 + 2 ^ 2 / 0 <
      |switchGap f (0 : ℝ → EReal) 0 0 (s (primalIter (0 : ℝ → EReal) g s α 0 ω 1))
        (primalIter (0 : ℝ → EReal) g s α 0 ω 1)|
    rw [hx1_val ω, switchGap_zero, relaxedObj_def, relaxedObj_self]
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Pi.zero_apply,
      EReal.toReal_zero, add_zero, inner_zero_left, sub_zero, Real.norm_eq_abs, sq_abs, zero_mul,
      div_zero]
    split_ifs <;> norm_num
  · change _ < ∫ ω, ‖primalIter (0 : ℝ → EReal) g s α 0 ω 1 - 0‖ ^ 2 ∂P
    simp_rw [hx1_sq]
    rw [integral_const, probReal_univ, one_smul]
    norm_num

/-- **`[Nontrivial H]` witness for `expect_norm_sub_sq_le_pow` (`0 < L₁`)**: for
`f 0 x = ‖x‖² / 2` (`μ = 1 / 2`), `λ_k = k + 1`, `α_k = 4 / (k + 2)`, `L₀ = 0`, `L₁ = 2`,
starting at `x₀ ≠ 0`, at `T = 1` the expected squared distance equals `‖x₀‖² > 0` and strictly
satisfies the exponential envelope `‖x₀‖² < 9 ^ 1 * ‖x₀‖²`. -/
theorem exists_expect_norm_sub_sq_le_pow_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    let μ₀ : Measure Unit := Measure.dirac ()
    let g : Fin 1 → H → Unit → H := fun _ x _ ↦ x
    let s : H → Fin 1 := fun _ ↦ 0
    let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 2)
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∃ x₀ : H, x₀ ≠ 0 ∧
      0 < ∫ ω, ‖primalIter 0 g s α x₀ ω 1 - 0‖ ^ 2 ∂P ∧
      ∫ ω, ‖primalIter 0 g s α x₀ ω 1 - 0‖ ^ 2 ∂P <
        (1 + max 2 ((2 : ℝ) / (1 / 2) - 2) * 2 / (1 / 2)) ^ 1 *
          (‖x₀ - 0‖ ^ 2 + 0 ^ 2 / 2 ^ 2 +
            0 ^ 2 / ((1 / 2) * max 2 ((2 : ℝ) / (1 / 2) - 2) * 2)) := by
  dsimp only
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let μ₀ : Measure Unit := Measure.dirac ()
  let g : Fin 1 → H → Unit → H := fun _ x _ ↦ x
  let s : H → Fin 1 := fun _ ↦ 0
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 2)
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hx1 : ∀ ω : ℕ → Unit, primalIter (0 : H → EReal) g s α x₀ ω 1 = -x₀ := fun ω ↦ by
    rw [primalIter_succ, primalStep_zero_reg, primalIter_zero]
    simp only [g, α, Nat.cast_zero, zero_add]
    rw [show (4 / 2 : ℝ) • x₀ = (2 : ℝ) • x₀ by norm_num, two_smul]
    abel
  have hint : ∫ ω, ‖primalIter (0 : H → EReal) g s α x₀ ω 1 - 0‖ ^ 2 ∂P = ‖x₀‖ ^ 2 := by
    simp_rw [hx1, sub_zero, norm_neg, integral_const, probReal_univ, one_smul]
  have hx0_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  refine ⟨x₀, hx₀, by rwa [hint], ?_⟩
  rw [hint]
  norm_num
  linarith

end CounterexampleAndWitness

end Papers.arxiv_2305_17323
end
end
