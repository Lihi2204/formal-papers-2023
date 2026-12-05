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

public import Papers.arxiv_2305_17323.Duality

/-!
# Primal–Dual Equivalence, Step-Weight Inversion, and Proximal Dual Averaging (`arXiv:2305.17323`)

Formalizes the primal–dual equivalence theorem (`thm:super-equivalence`), the inverse-weight
stepsize-to-weight correspondence (`rmk:weights`, `eq:weights`), the concrete stepsize–weight
schedules (harmonic, linear, square-root, and geometric smooth), the zero-curvature specialization,
and the normalized proximal dual averaging representation `(eq:proximal-dual-avg)` for `m = 0` in
Grimmer–Li (*Some Primal-Dual Theory for Subgradient Methods for Strongly Convex Optimization*).

## Main declarations
- **Core step-weight equivalence (`thm:super-equivalence`, `(eq:alpha-lambda)`)**:
  `dualState_eq_of_stepWeight`, `dualIter_eq_primalIter_of_stepWeight`,
  `dualRegSubgrad_succ_eq_of_stepWeight`, `dualRegSubgrad_succ_eq_inv_smul_of_eq_zero`,
  `dualSubgrad_eq_primalSubgrad_of_stepWeight`, `dualWeight_pos_of_alpha_eq_div`,
  `dualIter_eq_primalIter_of_alpha_eq_div`, `dualIter_eq_primalIter`,
  `dualIter_eq_primalIter_of_pos_weight`, `dualIter_eq_primalIter_zero_curv`,
  `dualIter_eq_primalIter_zero_curv_of_alpha`.
- **Inverse-weight recurrence (`rmk:weights`, `(eq:weights)`)**:
  `invWeight`, `invWeight_def`, `invWeight_zero`, `invWeight_succ`, `invWeight_pos`,
  `invWeight_eq_prod`, `stepWeight_relation_invWeight`, `alpha_eq_invWeight_div`,
  `dualIter_eq_primalIter_of_invWeight`, `dualIter_eq_primalIter_of_invWeight_zero_beta`,
  `exists_dualWeights_of_stepsizes`.
- **Concrete stepsize–weight schedules**:
  `harmonic_stepWeight_eq`, `harmonic_alpha_eq_div`, `invWeight_harmonic`,
  `dualIter_eq_primalIter_harmonic`, `totalDualWeight_linear`, `linear_stepWeight_eq`,
  `linear_alpha_eq_div`, `invWeight_linear`, `dualIter_eq_primalIter_linear`,
  `sum_linear_weight_mul_alpha`, `sum_linear_weight_mul_alpha_le`, `sqrtStepsize_pos`,
  `sqrtStepsize_zero`, `mul_sqrtStepsize_succ_lt_one`, `invWeight_sqrt`, `invWeight_sqrt_pos`,
  `dualIter_eq_primalIter_sqrt`, `geometricWeight_pos`, `totalDualWeight_geometric`,
  `geometric_stepWeight_eq`, `geometric_alpha_eq_div`, `invWeight_geometric`,
  `dualIter_eq_primalIter_geometric`.
- **Proximal dual averaging (`(eq:proximal-dual-avg)`)**:
  `proxDualAvgModel`, `proxDualAvgModel_def`, `proxDualAvgModel_zero_reg`,
  `proxDualAvgModel_eq_dualModel_div`, `proxDualAvgModel_add_reg_eq_dualModel_add_reg_div`,
  `isMinOn_proxDualAvgModel_add_reg_primalIter_succ`.
- **Witnesses**: `exists_constrained_reg_primal_dual_eq_witness`,
  `exists_primalIter_ne_dualIter_of_weight_mismatch`.

## Source correspondence
Sections 2.1 and 3 of `super-results.tex` (`(eq:proximal-dual-avg)`,
`thm:super-equivalence`, `(eq:alpha-lambda)`, `rmk:weights`, `(eq:weights)`, Remark 2 `\mu = 0`,
Remark 3 `O(1/T)` schedule identities, and Remark 4 geometric smooth schedule).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section
open Set
open scoped InnerProductSpace
namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Core step-weight induction and primal–dual equivalence (`thm:super-equivalence`) -/
section StepWeightEquivalence
variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Core step-weight induction (`thm:super-equivalence`)**: if `β t = βbar`, `0 < α t`,
`W_t := μ * ∑ i ≤ t, λ_i + βbar ≠ 0`, and `W_t * α t = λ_t` for all `t < k`, then the dual
averaging state `(y_k, S_k, n_k)` matches the primal iterates and proximal subgradients. -/
theorem dualState_eq_of_stepWeight (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t < k, β t = βbar) (hα : ∀ t < k, 0 < α t)
    (hW : ∀ t < k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t < k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t) :
    dualState g r s lam β μ x₀ ξ k =
      (primalIter r g s α x₀ ξ k,
        ∑ i ∈ Finset.range k, ((μ * lam i) • primalIter r g s α x₀ ξ i -
          lam i • primalSubgrad r g s α x₀ ξ i),
        Nat.casesOn k 0 (fun j ↦ if s (primalIter r g s α x₀ ξ j) = 0 then
          primalSubgrad r g s α x₀ ξ j - g 0 (primalIter r g s α x₀ ξ j) (ξ j) else 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (fun t ht ↦ hβ t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hα t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hW t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    set x := primalIter r g s α x₀ ξ
    set v := primalSubgrad r g s α x₀ ξ
    set W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar
    have hβk : β k = βbar := hβ k (Nat.lt_succ_self k)
    have hαk : 0 < α k := hα k (Nat.lt_succ_self k)
    have hWk : W ≠ 0 := hW k (Nat.lt_succ_self k)
    have hstepk : W * α k = lam k := hstep k (Nat.lt_succ_self k)
    have hdisp : ∀ i ∈ Finset.range (k + 1),
        x i = x₀ + (-∑ t ∈ Finset.range i, α t • v t) := fun i hi ↦ by
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      change primalIter r g s α x₀ ξ i =
        x₀ + -∑ t ∈ Finset.range i, α t • primalSubgrad r g s α x₀ ξ t
      rw [primalIter_eq_sub_sum_smul r g s α x₀ ξ
        (fun t ht ↦ hα t (lt_of_lt_of_le ht (Nat.le_succ_of_le hi')))]
      abel
    have hsum_step :
        (∑ i ∈ Finset.range (k + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
            ∑ i ∈ Finset.range k, lam i • v i =
          W • (-∑ t ∈ Finset.range k, α t • v t) := by
      have htel := primalDual_stepSum_eq lam α μ βbar v k
        (fun t ht ↦ hstep t (Nat.lt_succ_of_le ht))
      rw [Finset.sum_range_succ (fun i ↦ lam i • v i) k,
        Finset.sum_range_succ (fun t ↦ α t • v t) k, neg_add, smul_add, smul_neg, smul_neg,
        smul_smul, hstepk] at htel
      have hsub :
          (∑ i ∈ Finset.range (k + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
              ∑ i ∈ Finset.range k, lam i • v i =
            ((∑ i ∈ Finset.range (k + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
              (∑ i ∈ Finset.range k, lam i • v i + lam k • v k)) + lam k • v k := by abel
      rw [hsub, htel]; dsimp only [W]; rw [← smul_neg]; abel
    have hacc : (dualState g r s lam β μ x₀ ξ k).2.1 +
        (μ * lam k) • (dualState g r s lam β μ x₀ ξ k).1 + β k • x₀ = W • x k := by
      have hfst : (dualState g r s lam β μ x₀ ξ k).1 = x k := congrArg Prod.fst ihk
      have hsnd : (dualState g r s lam β μ x₀ ξ k).2.1 =
          ∑ i ∈ Finset.range k, ((μ * lam i) • x i - lam i • v i) :=
        congrArg (fun p ↦ p.2.1) ihk
      have hW_eq : (∑ i ∈ Finset.range (k + 1), lam i * μ) • x₀ +
            (∑ i ∈ Finset.range (k + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
            (∑ i ∈ Finset.range k, lam i • v i) + βbar • x₀ =
          W • x₀ + ((∑ i ∈ Finset.range (k + 1),
              (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
            ∑ i ∈ Finset.range k, lam i • v i) := by
        rw [← Finset.sum_mul, mul_comm _ μ,
          show W • x₀ = (μ * ∑ i ∈ Finset.range (k + 1), lam i) • x₀ + βbar • x₀ from
            add_smul _ _ _]
        abel
      rw [hfst, hsnd, hβk, Finset.sum_sub_distrib,
        show (∑ i ∈ Finset.range k, (μ * lam i) • x i) -
            (∑ i ∈ Finset.range k, lam i • v i) + (μ * lam k) • x k + βbar • x₀ =
          (∑ i ∈ Finset.range (k + 1), (μ * lam i) • x i) -
            (∑ i ∈ Finset.range k, lam i • v i) + βbar • x₀ by
          rw [Finset.sum_range_succ (fun i ↦ (μ * lam i) • x i) k]; abel,
        Finset.sum_congr rfl fun i hi ↦ by rw [hdisp i hi, smul_add, mul_comm μ (lam i)],
        Finset.sum_add_distrib, ← Finset.sum_smul, hW_eq, hsum_step,
        ← primalIter_sub_eq_neg_sum_smul r g s α x₀ ξ
          (fun t ht ↦ hα t (Nat.lt_succ_of_lt ht)), ← smul_add, add_sub_cancel]
    have hzHat : W⁻¹ • ((dualState g r s lam β μ x₀ ξ k).2.1 +
          (μ * lam k) • (dualState g r s lam β μ x₀ ξ k).1 + β k • x₀ -
          lam k • g (s (dualState g r s lam β μ x₀ ξ k).1)
            (dualState g r s lam β μ x₀ ξ k).1 (ξ k)) =
        x k - α k • g (s (x k)) (x k) (ξ k) := by
      have hfst : (dualState g r s lam β μ x₀ ξ k).1 = x k := congrArg Prod.fst ihk
      rw [hacc, hfst, smul_sub, smul_smul, inv_mul_cancel₀ hWk, one_smul, smul_smul, ← hstepk,
        inv_mul_cancel_left₀ hWk]
    have hdiv_lam : lam k / W = α k := by rw [← hstepk, mul_div_cancel_left₀ _ hWk]
    have hdiv_W : W / lam k = (α k)⁻¹ := by rw [← hstepk, div_mul_eq_div_div, div_self hWk, one_div]
    have hfst : (dualState g r s lam β μ x₀ ξ k).1 = x k := congrArg Prod.fst ihk
    have hsnd : (dualState g r s lam β μ x₀ ξ k).2.1 =
        ∑ i ∈ Finset.range k, ((μ * lam i) • x i - lam i • v i) :=
      congrArg (fun p ↦ p.2.1) ihk
    rw [dualState_succ, dualStep_def]
    dsimp only
    rw [show μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k = W by simp only [W, hβk], hzHat, hfst,
      hdiv_lam, hdiv_W, hsnd]
    by_cases hsk : s (x k) = 0
    · have hy : TauCeti.proximalMap r (Real.toNNReal (α k))
          (x k - α k • g 0 (x k) (ξ k)) = x (k + 1) :=
        (primalStep_of_eq_zero hsk (ξ k)).symm
      have hn : (α k)⁻¹ • (x k - α k • g 0 (x k) (ξ k) - x (k + 1)) = v k - g 0 (x k) (ξ k) := by
        rw [show x k - α k • g 0 (x k) (ξ k) - x (k + 1) =
          (x k - x (k + 1)) - α k • g 0 (x k) (ξ k) by abel, smul_sub, smul_smul,
          inv_mul_cancel₀ hαk.ne', one_smul, ← primalSubgrad_of_eq_zero hsk]
      simp only [hsk, ↓reduceIte]
      change (TauCeti.proximalMap r (Real.toNNReal (α k)) (x k - α k • g 0 (x k) (ξ k)), _, _) = _
      rw [hy, hn, add_sub_cancel, Finset.sum_range_succ]
      congr 1; congr 1; abel
    · have hy : x k - α k • g (s (x k)) (x k) (ξ k) = x (k + 1) :=
        (primalStep_of_ne_zero hsk (ξ k)).symm
      have hv_eq : g (s (x k)) (x k) (ξ k) = v k := (primalSubgrad_of_ne_zero hsk).symm
      simp only [hsk, ↓reduceIte]
      change (x k - α k • g (s (x k)) (x k) (ξ k), _, _) = _
      rw [hy, hv_eq, Finset.sum_range_succ]
      congr 1; congr 1; abel

/-- **Iterate equivalence (`thm:super-equivalence`)** under step-weight coupling:
`dualIter g r s lam β μ x₀ ξ k = primalIter r g s α x₀ ξ k`. -/
theorem dualIter_eq_primalIter_of_stepWeight (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t < k, β t = βbar) (hα : ∀ t < k, 0 < α t)
    (hW : ∀ t < k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t < k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t) :
    dualIter g r s lam β μ x₀ ξ k = primalIter r g s α x₀ ξ k := by
  rw [dualIter_def, dualState_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ hβ hα hW hstep]

/-- **Regularizer subgradient equivalence (`thm:super-equivalence`)** under step-weight coupling:
`n_{k+1}` produced by dual averaging equals `ḡ_k - g_0(x_k; ξ_k)` when `s(x_k) = 0` and `0`
otherwise. -/
theorem dualRegSubgrad_succ_eq_of_stepWeight (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t ≤ k, β t = βbar) (hα : ∀ t ≤ k, 0 < α t)
    (hW : ∀ t ≤ k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t ≤ k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t) :
    dualRegSubgrad g r s lam β μ x₀ ξ (k + 1) =
      if s (primalIter r g s α x₀ ξ k) = 0 then
        primalSubgrad r g s α x₀ ξ k - g 0 (primalIter r g s α x₀ ξ k) (ξ k)
      else 0 := by
  rw [dualRegSubgrad_def, dualState_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ
    (fun t ht ↦ hβ t (Nat.lt_succ_iff.1 ht)) (fun t ht ↦ hα t (Nat.lt_succ_iff.1 ht))
    (fun t ht ↦ hW t (Nat.lt_succ_iff.1 ht)) (fun t ht ↦ hstep t (Nat.lt_succ_iff.1 ht))]

/-- Proximal regularizer subgradient formula `(α_k)⁻¹ • (x_k - α_k • g_0(x_k; ξ_k) - x_{k+1})` at
feasible steps `s (x_k) = 0`. -/
theorem dualRegSubgrad_succ_eq_inv_smul_of_eq_zero (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t ≤ k, β t = βbar) (hα : ∀ t ≤ k, 0 < α t)
    (hW : ∀ t ≤ k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t ≤ k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t)
    (hsk : s (primalIter r g s α x₀ ξ k) = 0) :
    dualRegSubgrad g r s lam β μ x₀ ξ (k + 1) =
      (α k)⁻¹ • (primalIter r g s α x₀ ξ k - α k • g 0 (primalIter r g s α x₀ ξ k) (ξ k) -
        primalIter r g s α x₀ ξ (k + 1)) := by
  rw [dualRegSubgrad_succ_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ hβ hα hW hstep]
  simp only [hsk, ↓reduceIte]
  rw [primalSubgrad_of_eq_zero hsk, smul_sub, smul_sub, smul_sub, smul_smul,
    inv_mul_cancel₀ (hα k le_rfl).ne', one_smul]
  abel

/-- **Effective subgradient equivalence (`thm:super-equivalence`)** under step-weight coupling:
`dualSubgrad g r s lam β μ x₀ ξ k = primalSubgrad r g s α x₀ ξ k`. -/
theorem dualSubgrad_eq_primalSubgrad_of_stepWeight (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t ≤ k, β t = βbar) (hα : ∀ t ≤ k, 0 < α t)
    (hW : ∀ t ≤ k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0)
    (hstep : ∀ t ≤ k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t) :
    dualSubgrad g r s lam β μ x₀ ξ k = primalSubgrad r g s α x₀ ξ k := by
  rw [dualSubgrad_def, dualIter_eq_primalIter_of_stepWeight g r s lam α β μ βbar x₀ ξ
    (fun t ht ↦ hβ t (Nat.le_of_lt ht)) (fun t ht ↦ hα t (Nat.le_of_lt ht))
    (fun t ht ↦ hW t (Nat.le_of_lt ht)) (fun t ht ↦ hstep t (Nat.le_of_lt ht)),
    dualRegSubgrad_succ_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ hβ hα hW hstep]
  by_cases hsk : s (primalIter r g s α x₀ ξ k) = 0
  · simp [hsk]
  · simp [hsk, primalSubgrad_of_ne_zero hsk]

/-- Positivity of `lam t` and the denominator `μ * ∑ i ≤ t, lam i + βbar` deduced from
`(eq:alpha-lambda)` with `0 ≤ μ`, `0 ≤ βbar`, `∀ i ≤ t, 0 ≤ lam i`, and `0 < α t`. -/
theorem dualWeight_pos_of_alpha_eq_div {lam α : ℕ → ℝ} {μ βbar : ℝ} {t : ℕ}
    (hμ : 0 ≤ μ) (hβbar : 0 ≤ βbar) (hlam : ∀ i ≤ t, 0 ≤ lam i) (hα : 0 < α t)
    (heq : α t = lam t / (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar)) :
    0 < lam t ∧ 0 < μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range (t + 1), lam i :=
    Finset.sum_nonneg fun i hi ↦ hlam i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hWnn : 0 ≤ μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar := add_nonneg
    (mul_nonneg hμ hsum) hβbar
  have hWne : μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0 := by
    intro h0; rw [h0, div_zero] at heq; exact hα.ne' heq
  have hWpos : 0 < μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar :=
    lt_of_le_of_ne hWnn hWne.symm
  have hlamne : lam t ≠ 0 := by
    intro h0; rw [h0, zero_div] at heq; exact hα.ne' heq
  exact ⟨lt_of_le_of_ne (hlam t le_rfl) hlamne.symm, hWpos⟩

/-- **Finite-horizon primal–dual equivalence** directly from `(eq:alpha-lambda)` without sign
assumptions on `μ`, `βbar`, or `lam`. -/
theorem dualIter_eq_primalIter_of_alpha_eq_div (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α β : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : ∀ t < k, β t = βbar) (hα : ∀ t < k, 0 < α t)
    (heq : ∀ t < k, α t = lam t / (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar)) :
    dualIter g r s lam β μ x₀ ξ k = primalIter r g s α x₀ ξ k := by
  have hW : ∀ t < k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0 := fun t ht h0 ↦ by
    have ht_eq := heq t ht; rw [h0, div_zero] at ht_eq; exact (hα t ht).ne' ht_eq
  have hstep : ∀ t < k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t :=
    fun t ht ↦ by rw [heq t ht, mul_div_cancel₀ _ (hW t ht)]
  exact dualIter_eq_primalIter_of_stepWeight g r s lam α β μ βbar x₀ ξ hβ hα hW hstep

/-- **Primal–dual equivalence (`thm:super-equivalence`)**: under constant regularization
`β := fun _ ↦ βbar`, equal initializations `x₀ = y₀`, nonnegative `μ`, `βbar`, `lam`, positive
stepsizes `0 < α t`, and `(eq:alpha-lambda)`, the dual averaging and primal switching proximal
iterates are identical. -/
theorem dualIter_eq_primalIter (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α : ℕ → ℝ) (μ βbar : ℝ) (x₀ y₀ : H) (ξ : ℕ → Ω)
    (hμ : 0 ≤ μ) (hβbar : 0 ≤ βbar) (hlam : ∀ t, 0 ≤ lam t) (hα : ∀ t, 0 < α t)
    (hxy : x₀ = y₀)
    (heq : ∀ t, α t = lam t / (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar)) (k : ℕ) :
    dualIter g r s lam (fun _ ↦ βbar) μ y₀ ξ k = primalIter r g s α x₀ ξ k := by
  subst hxy
  have hW : ∀ t < k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0 := fun t _ ↦
    (dualWeight_pos_of_alpha_eq_div hμ hβbar (fun i _ ↦ hlam i) (hα t) (heq t)).2.ne'
  have hstep : ∀ t < k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t :=
    fun t ht ↦ by rw [heq t, mul_div_cancel₀ _ (hW t ht)]
  exact dualIter_eq_primalIter_of_stepWeight g r s lam α (fun _ ↦ βbar) μ βbar x₀ ξ
    (fun _ _ ↦ rfl) (fun t _ ↦ hα t) hW hstep

/-- **Primal–dual equivalence from positive weights**: when `0 ≤ μ`, `0 ≤ βbar`, `0 < μ ∨ 0 < βbar`,
and `0 < lam t` for all `t`, defining `α t` by `(eq:alpha-lambda)` automatically yields `0 < α t`
and `dualIter ... k = primalIter ... k`. -/
theorem dualIter_eq_primalIter_of_pos_weight (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α : ℕ → ℝ) (μ βbar : ℝ) (x₀ y₀ : H) (ξ : ℕ → Ω)
    (hμ : 0 ≤ μ) (hβbar : 0 ≤ βbar) (hpos : 0 < μ ∨ 0 < βbar) (hlam : ∀ t, 0 < lam t)
    (hxy : x₀ = y₀)
    (heq : ∀ t, α t = lam t / (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar)) (k : ℕ) :
    dualIter g r s lam (fun _ ↦ βbar) μ y₀ ξ k = primalIter r g s α x₀ ξ k := by
  have hα : ∀ t, 0 < α t := fun t ↦ by
    have hsum : 0 < ∑ i ∈ Finset.range (t + 1), lam i :=
      Finset.sum_pos (fun i _ ↦ hlam i) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero t))
    have hWpos : 0 < μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar := by
      rcases hpos with hμ' | hβ'
      · exact add_pos_of_pos_of_nonneg (mul_pos hμ' hsum) hβbar
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hμ hsum.le) hβ'
    rw [heq t]; exact div_pos (hlam t) hWpos
  exact dualIter_eq_primalIter g r s lam α μ βbar x₀ y₀ ξ hμ hβbar (fun t ↦ (hlam t).le) hα
    hxy heq k

/-- **Zero-curvature specialization (Remark 2, `μ = 0`)**: with `0 < βbar`, `0 < lam t`, and
`α t = lam t / βbar`, unregularized/zero-curvature dual averaging agrees with the primal
method. -/
theorem dualIter_eq_primalIter_zero_curv (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α : ℕ → ℝ) (βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω)
    (hβbar : 0 < βbar) (hlam : ∀ t, 0 < lam t) (heq : ∀ t, α t = lam t / βbar) (k : ℕ) :
    dualIter g r s lam (fun _ ↦ βbar) 0 x₀ ξ k = primalIter r g s α x₀ ξ k :=
  dualIter_eq_primalIter_of_pos_weight g r s lam α 0 βbar x₀ x₀ ξ le_rfl hβbar.le
    (Or.inr hβbar) hlam rfl (fun t ↦ by simpa only [zero_mul, zero_add] using heq t) k

/-- **Zero-curvature specialization from stepsizes (Remark 2, `μ = 0`)**: with `0 < βbar`,
`0 < α t`, and Nesterov's linear weight rule `lam t = α t * βbar`, the dual averaging and primal
iterates coincide. -/
theorem dualIter_eq_primalIter_zero_curv_of_alpha (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam α : ℕ → ℝ) (βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω)
    (hβbar : 0 < βbar) (hα : ∀ t, 0 < α t) (hlam : ∀ t, lam t = α t * βbar) (k : ℕ) :
    dualIter g r s lam (fun _ ↦ βbar) 0 x₀ ξ k = primalIter r g s α x₀ ξ k :=
  dualIter_eq_primalIter_zero_curv g r s lam α βbar x₀ ξ hβbar
    (fun t ↦ by rw [hlam t]; exact mul_pos (hα t) hβbar)
    (fun t ↦ by rw [hlam t, mul_div_cancel_right₀ _ hβbar.ne']) k
end StepWeightEquivalence

/-! ### 2. Inverse-weight recurrence (`rmk:weights`, `(eq:weights)`) -/
section InverseWeights

/-- Dual weight sequence `{λ_k}` induced by primal stepsizes `{α_k}`, curvature `μ`, and initial
weight `lam₀` via `(eq:weights)`:
`λ_{k+1} = (α_{k+1} / (1 - μ * α_{k+1})) * (λ_k / α_k)`. -/
def invWeight (μ : ℝ) (α : ℕ → ℝ) (lam₀ : ℝ) : ℕ → ℝ
  | 0 => lam₀
  | k + 1 => (α (k + 1) / (1 - μ * α (k + 1))) * (invWeight μ α lam₀ k / α k)

/-- Definitional unfolding of `invWeight`. -/
theorem invWeight_def (μ : ℝ) (α : ℕ → ℝ) (lam₀ : ℝ) (k : ℕ) :
    invWeight μ α lam₀ k = Nat.casesOn k lam₀
      (fun j ↦ (α (j + 1) / (1 - μ * α (j + 1))) * (invWeight μ α lam₀ j / α j)) := by
  cases k <;> rfl

/-- Initial value `invWeight μ α lam₀ 0 = lam₀`. -/
@[simp, grind =] theorem invWeight_zero (μ : ℝ) (α : ℕ → ℝ) (lam₀ : ℝ) :
    invWeight μ α lam₀ 0 = lam₀ := rfl

/-- Step recurrence `(eq:weights)` of `invWeight`. -/
theorem invWeight_succ (μ : ℝ) (α : ℕ → ℝ) (lam₀ : ℝ) (k : ℕ) :
    invWeight μ α lam₀ (k + 1) =
      (α (k + 1) / (1 - μ * α (k + 1))) * (invWeight μ α lam₀ k / α k) := rfl

/-- Strict positivity of `invWeight` when `0 < lam₀`, `0 < α i` (`i ≤ k`), and
`μ * α (i + 1) < 1` (`i < k`). -/
theorem invWeight_pos {μ lam₀ : ℝ} {α : ℕ → ℝ} (hlam₀ : 0 < lam₀) (k : ℕ)
    (hα : ∀ i ≤ k, 0 < α i) (hμ : ∀ i < k, μ * α (i + 1) < 1) :
    0 < invWeight μ α lam₀ k := by
  induction k with
  | zero => exact hlam₀
  | succ k ih =>
    rw [invWeight_succ]
    refine mul_pos (div_pos (hα (k + 1) le_rfl) (sub_pos.2 (hμ k (Nat.lt_succ_self k))))
      (div_pos (ih (fun i hi ↦ hα i (Nat.le_succ_of_le hi))
        (fun i hi ↦ hμ i (Nat.lt_succ_of_lt hi))) (hα k (Nat.le_succ k)))

/-- **Closed-form product formula (`(eq:weights)`)** for `invWeight`. -/
theorem invWeight_eq_prod {μ lam₀ : ℝ} {α : ℕ → ℝ} (hα : ∀ k, α k ≠ 0)
    (hone : ∀ k, 1 - μ * α (k + 1) ≠ 0) (T : ℕ) :
    invWeight μ α lam₀ T =
      (α T / ∏ k ∈ Finset.Icc 1 T, (1 - μ * α k)) * (lam₀ / α 0) :=
  stepWeight_prod_formula (invWeight_succ μ α lam₀) hα hone T

/-- **Step-weight relation (`rmk:weights`)**: `(μ * ∑ i ≤ k, invWeight μ α lam₀ i + βbar) * α k =
invWeight μ α lam₀ k`. -/
theorem stepWeight_relation_invWeight {μ βbar lam₀ : ℝ} {α : ℕ → ℝ}
    (h0 : (μ * lam₀ + βbar) * α 0 = lam₀) (hα : ∀ k, α k ≠ 0)
    (hone : ∀ k, 1 - μ * α (k + 1) ≠ 0) (k : ℕ) :
    (μ * (∑ i ∈ Finset.range (k + 1), invWeight μ α lam₀ i) + βbar) * α k =
      invWeight μ α lam₀ k :=
  stepWeight_inv_recurrence h0 (invWeight_succ μ α lam₀) hα hone k

/-- Exact `(eq:alpha-lambda)` expression for `α k` in terms of `invWeight`, together
with strict positivity of the denominator `μ * ∑ i ≤ k, invWeight μ α lam₀ i + βbar`. -/
theorem alpha_eq_invWeight_div {μ βbar lam₀ : ℝ} {α : ℕ → ℝ}
    (h0 : (μ * lam₀ + βbar) * α 0 = lam₀) (hlam₀ : 0 < lam₀) (hα : ∀ j, 0 < α j)
    (hμ : ∀ j, μ * α (j + 1) < 1) (k : ℕ) :
    α k = invWeight μ α lam₀ k /
        (μ * (∑ i ∈ Finset.range (k + 1), invWeight μ α lam₀ i) + βbar) ∧
      0 < μ * (∑ i ∈ Finset.range (k + 1), invWeight μ α lam₀ i) + βbar := by
  have hrel := stepWeight_relation_invWeight h0 (fun j ↦ (hα j).ne')
    (fun j ↦ sub_ne_zero.2 (hμ j).ne') k
  have hlam_pos := invWeight_pos hlam₀ k (fun i _ ↦ hα i) (fun i _ ↦ hμ i)
  have hWpos : 0 < μ * (∑ i ∈ Finset.range (k + 1), invWeight μ α lam₀ i) + βbar := by
    have hdiv : μ * (∑ i ∈ Finset.range (k + 1), invWeight μ α lam₀ i) + βbar =
        invWeight μ α lam₀ k / α k := (eq_div_iff (hα k).ne').2 hrel
    rw [hdiv]; exact div_pos hlam_pos (hα k)
  exact ⟨(eq_div_iff hWpos.ne').2 (by rw [mul_comm]; exact hrel), hWpos⟩

/-- **Primal-to-dual equivalence via `invWeight` (`rmk:weights`)**: any primal
stepsizes satisfying `0 < α j`, `μ * α (j + 1) < 1`, and `(μ * lam₀ + βbar) * α 0 = lam₀` match
dual averaging with weights `invWeight μ α lam₀` and constant regularization `β j = βbar`. -/
theorem dualIter_eq_primalIter_of_invWeight {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (α β : ℕ → ℝ) (μ βbar lam₀ : ℝ) (x₀ : H) (ξ : ℕ → Ω)
    (hβ : ∀ j, β j = βbar) (hα : ∀ j, 0 < α j) (hμ : ∀ j, μ * α (j + 1) < 1)
    (hlam₀ : 0 < lam₀) (h0 : (μ * lam₀ + βbar) * α 0 = lam₀) (k : ℕ) :
    dualIter g r s (invWeight μ α lam₀) β μ x₀ ξ k = primalIter r g s α x₀ ξ k :=
  dualIter_eq_primalIter_of_stepWeight g r s (invWeight μ α lam₀) α β μ βbar x₀ ξ
    (fun t _ ↦ hβ t) (fun t _ ↦ hα t)
    (fun t _ ↦ (alpha_eq_invWeight_div h0 hlam₀ hα hμ t).2.ne')
    (fun t _ ↦ stepWeight_relation_invWeight h0 (fun j ↦ (hα j).ne')
      (fun j ↦ sub_ne_zero.2 (hμ j).ne') t)

/-- **Unregularized (`β = 0`) primal-to-dual equivalence (`rmk:weights`)**: for `0 < μ`,
`α 0 = 1 / μ`, `0 < α (j + 1)`, and `μ * α (j + 1) < 1`, the dual averaging iterates with
`invWeight μ α lam₀` and `β := fun _ ↦ 0` agree with `primalIter`. -/
theorem dualIter_eq_primalIter_of_invWeight_zero_beta {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (α : ℕ → ℝ) (μ lam₀ : ℝ) (x₀ : H) (ξ : ℕ → Ω)
    (hμ_pos : 0 < μ) (hα₀ : α 0 = 1 / μ) (hα_pos : ∀ j, 0 < α (j + 1))
    (hμ_lt : ∀ j, μ * α (j + 1) < 1) (hlam₀ : 0 < lam₀) (k : ℕ) :
    dualIter g r s (invWeight μ α lam₀) (fun _ ↦ 0) μ x₀ ξ k = primalIter r g s α x₀ ξ k := by
  have hα : ∀ j, 0 < α j := fun j ↦ match j with
    | 0 => by rw [hα₀]; exact one_div_pos.2 hμ_pos
    | j + 1 => hα_pos j
  have h0 : (μ * lam₀ + 0) * α 0 = lam₀ := by
    rw [add_zero, hα₀]; field_simp [hμ_pos.ne']
  exact dualIter_eq_primalIter_of_invWeight g r s α (fun _ ↦ 0) μ 0 lam₀ x₀ ξ
    (fun _ ↦ rfl) hα hμ_lt hlam₀ h0 k

/-- **Existential inverse-weight correspondence (`rmk:weights`)**: any sequence of stepsizes with
`α 0 ∈ (0, 1 / μ]` and `α (k + 1) ∈ (0, 1 / μ)` admits nonnegative constant regularization
`βbar = lam₀ * (1 / α 0 - μ)` (vanishing iff `α 0 = 1 / μ`) and strictly positive dual weights
`lam = invWeight μ α lam₀` satisfying `(eq:alpha-lambda)` and `dualIter = primalIter`. -/
theorem exists_dualWeights_of_stepsizes {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (α : ℕ → ℝ) {μ lam₀ : ℝ} (hμ : 0 < μ) (hlam₀ : 0 < lam₀)
    (hα₀_pos : 0 < α 0) (hα₀_le : α 0 ≤ 1 / μ)
    (hα_pos : ∀ k, 0 < α (k + 1)) (hα_lt : ∀ k, α (k + 1) < 1 / μ)
    (x₀ : H) (ξ : ℕ → Ω) :
    ∃ (βbar : ℝ) (lam : ℕ → ℝ),
      0 ≤ βbar ∧ (βbar = 0 ↔ α 0 = 1 / μ) ∧ (∀ k, 0 < lam k) ∧
        (∀ k, α k = lam k / (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar)) ∧
        (∀ k, dualIter g r s lam (fun _ ↦ βbar) μ x₀ ξ k = primalIter r g s α x₀ ξ k) := by
  have hα : ∀ j, 0 < α j := fun j ↦ match j with
    | 0 => hα₀_pos
    | j + 1 => hα_pos j
  have hμ_lt : ∀ j, μ * α (j + 1) < 1 := fun j ↦ by
    have h := mul_lt_mul_of_pos_left (hα_lt j) hμ
    rwa [mul_one_div_cancel hμ.ne'] at h
  have h0 : (μ * lam₀ + lam₀ * (1 / α 0 - μ)) * α 0 = lam₀ := by
    field_simp [hα₀_pos.ne']; ring
  refine ⟨lam₀ * (1 / α 0 - μ), invWeight μ α lam₀, ?_, ?_, ?_, ?_, ?_⟩
  · have hle : μ ≤ 1 / α 0 := by
      rw [le_div_iff₀ hα₀_pos]
      have h := mul_le_mul_of_nonneg_left hα₀_le hμ.le
      rwa [mul_one_div_cancel hμ.ne'] at h
    exact mul_nonneg hlam₀.le (sub_nonneg.2 hle)
  · rw [mul_eq_zero, or_iff_right hlam₀.ne', sub_eq_zero, one_div, inv_eq_iff_eq_inv]
    simp [one_div]
  · intro k
    exact invWeight_pos hlam₀ k (fun i _ ↦ hα i) (fun i _ ↦ hμ_lt i)
  · intro k
    exact (alpha_eq_invWeight_div h0 hlam₀ hα hμ_lt k).1
  · intro k
    exact dualIter_eq_primalIter_of_invWeight g r s α (fun _ ↦ lam₀ * (1 / α 0 - μ)) μ
      (lam₀ * (1 / α 0 - μ)) lam₀ x₀ ξ (fun _ ↦ rfl) hα hμ_lt hlam₀ h0 k
end InverseWeights

/-! ### 3. Concrete stepsize–weight schedules (`rmk:weights`, Section 2) -/
section ConcreteSchedules

/-- Step-weight identity for the harmonic stepsize `α k = 1 / (μ * (k + 1))` with uniform weights
`lam k = 1` and `βbar = 0`. -/
theorem harmonic_stepWeight_eq {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    (μ * (∑ _ ∈ Finset.range (k + 1), (1 : ℝ)) + 0) * (1 / (μ * ((k : ℝ) + 1))) = 1 := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one, add_zero]
  field_simp [hμ, (by positivity : (k : ℝ) + 1 ≠ 0)]

/-- `(eq:alpha-lambda)` ratio for the harmonic schedule `α k = 1 / (μ * (k + 1))`, `lam k = 1`,
`βbar = 0`. -/
theorem harmonic_alpha_eq_div (μ : ℝ) (k : ℕ) :
    1 / (μ * ((k : ℝ) + 1)) =
      (1 : ℝ) / (μ * (∑ _ ∈ Finset.range (k + 1), (1 : ℝ)) + 0) := by
  simp [Finset.sum_const, nsmul_eq_mul]

/-- `invWeight` recovers `λ_k = 1` for the harmonic stepsize `1 / (μ * (k + 1))`. -/
theorem invWeight_harmonic {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    invWeight μ (fun j ↦ 1 / (μ * ((j : ℝ) + 1))) 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [invWeight_succ, ih]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hμ, h1, h2]
    push_cast; ring

/-- Primal–dual iterate equivalence for the harmonic schedule (`α k = 1 / (μ * (k + 1))`,
`lam k = 1`, `βbar = 0`). -/
theorem dualIter_eq_primalIter_harmonic {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    {μ : ℝ} (hμ : 0 < μ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) :
    dualIter g r s (fun _ ↦ 1) (fun _ ↦ 0) μ x₀ ξ k =
      primalIter r g s (fun j ↦ 1 / (μ * ((j : ℝ) + 1))) x₀ ξ k :=
  dualIter_eq_primalIter g r s (fun _ ↦ 1) (fun j ↦ 1 / (μ * ((j : ℝ) + 1))) μ 0 x₀ x₀ ξ
    hμ.le le_rfl (fun _ ↦ zero_le_one) (fun t ↦ by positivity) rfl
    (fun t ↦ harmonic_alpha_eq_div μ t) k

/-- Exact total dual weight `∑ k < T, (k + 1) = T * (T + 1) / 2` for the linear schedule. -/
theorem totalDualWeight_linear (T : ℕ) :
    totalDualWeight (fun k ↦ (k : ℝ) + 1) T = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [totalDualWeight_succ, ih]
    push_cast; ring

/-- Step-weight identity for the linear schedule `α k = 2 / (μ * (k + 2))`, `lam k = k + 1`,
`βbar = 0`. -/
theorem linear_stepWeight_eq {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    (μ * (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1)) + 0) *
      (2 / (μ * ((k : ℝ) + 2))) = (k : ℝ) + 1 := by
  have hsum : ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
    rw [← totalDualWeight_def, totalDualWeight_linear]; push_cast; ring
  rw [hsum, add_zero]
  field_simp [hμ, (by positivity : (k : ℝ) + 2 ≠ 0)]

/-- `(eq:alpha-lambda)` ratio for the linear schedule `α k = 2 / (μ * (k + 2))`, `lam k = k + 1`,
`βbar = 0`. -/
theorem linear_alpha_eq_div (μ : ℝ) (k : ℕ) :
    2 / (μ * ((k : ℝ) + 2)) =
      ((k : ℝ) + 1) / (μ * (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1)) + 0) := by
  have hsum : ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
    rw [← totalDualWeight_def, totalDualWeight_linear]; push_cast; ring
  rw [hsum, add_zero]
  by_cases hμ : μ = 0
  · simp [hμ]
  · field_simp [hμ, (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]

/-- `invWeight` recovers `λ_k = k + 1` for the linear stepsize `2 / (μ * (k + 2))`. -/
theorem invWeight_linear {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    invWeight μ (fun j ↦ 2 / (μ * ((j : ℝ) + 2))) 1 k = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [invWeight_succ, ih]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : ((k + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hμ, h1, h2, h3]
    push_cast; ring

/-- Primal–dual iterate equivalence for the linear schedule (`α k = 2 / (μ * (k + 2))`,
`lam k = k + 1`, `βbar = 0`). -/
theorem dualIter_eq_primalIter_linear {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    {μ : ℝ} (hμ : 0 < μ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) :
    dualIter g r s (fun j ↦ (j : ℝ) + 1) (fun _ ↦ 0) μ x₀ ξ k =
      primalIter r g s (fun j ↦ 2 / (μ * ((j : ℝ) + 2))) x₀ ξ k :=
  dualIter_eq_primalIter g r s (fun j ↦ (j : ℝ) + 1) (fun j ↦ 2 / (μ * ((j : ℝ) + 2))) μ 0
    x₀ x₀ ξ hμ.le le_rfl (fun _ ↦ by positivity) (fun _ ↦ by positivity) rfl
    (fun t ↦ linear_alpha_eq_div μ t) k

/-- Exact formula `∑ k < T, (k + 1) * (2 / (μ * (k + 2))) = (2 / μ) * (T - ∑ k < T, 1 / (k + 2))`
used in Remark 3 (`O(1/T)` linear-weight convergence rate). -/
theorem sum_linear_weight_mul_alpha (μ : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2))) =
      (2 / μ) * ((T : ℝ) - ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 2)) := by
  have hterm : ∀ k ∈ Finset.range T, ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2))) =
      (2 / μ) * (1 - 1 / ((k : ℝ) + 2)) := fun k _ ↦ by
    by_cases hμ : μ = 0
    · simp [hμ]
    · field_simp [hμ, (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

/-- Harmonic-drop upper bound `∑ k < T, (k + 1) * (2 / (μ * (k + 2))) ≤ 2 * T / μ` when `0 ≤ μ`. -/
theorem sum_linear_weight_mul_alpha_le {μ : ℝ} (hμ : 0 ≤ μ) (T : ℕ) :
    ∑ k ∈ Finset.range T, ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2))) ≤ 2 * (T : ℝ) / μ := by
  rw [sum_linear_weight_mul_alpha]
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 2) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hle : (T : ℝ) - ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 2) ≤ T := by linarith
  calc
    (2 / μ) * ((T : ℝ) - ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 2))
        ≤ (2 / μ) * T := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two hμ)
    _ = 2 * (T : ℝ) / μ := by ring

/-- Strict positivity of the square-root stepsize `1 / (μ * √(k + 1))` when `0 < μ`. -/
theorem sqrtStepsize_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < 1 / (μ * Real.sqrt ((k : ℝ) + 1)) := by
  have hsqrt : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Initial square-root stepsize evaluation `1 / (μ * √(0 + 1)) = 1 / μ`. -/
theorem sqrtStepsize_zero (μ : ℝ) : 1 / (μ * Real.sqrt ((0 : ℝ) + 1)) = 1 / μ := by simp

/-- Step contraction condition `μ * α (k + 1) < 1` for the square-root stepsize when `0 < μ`. -/
theorem mul_sqrtStepsize_succ_lt_one {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    μ * (1 / (μ * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))) < 1 := by
  have hgt : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hsqrt : 1 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hgt
  rw [show μ * (1 / (μ * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))) =
      1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) by field_simp [hμ.ne']]
  exact div_lt_one (zero_lt_one.trans hsqrt) |>.2 hsqrt

/-- Exact `invWeight` product formula (`rmk:weights`) for the square-root stepsize
`α k = 1 / (μ * √(k + 1))` with `lam₀ = 1`. -/
theorem invWeight_sqrt {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    invWeight μ (fun j ↦ 1 / (μ * Real.sqrt ((j : ℝ) + 1))) 1 k =
      (1 / Real.sqrt ((k : ℝ) + 1)) /
        ∏ i ∈ Finset.Icc 1 k, (1 - 1 / Real.sqrt ((i : ℝ) + 1)) := by
  have hα_ne : ∀ j : ℕ, 1 / (μ * Real.sqrt ((j : ℝ) + 1)) ≠ 0 :=
    fun j ↦ (sqrtStepsize_pos hμ j).ne'
  have hone : ∀ j : ℕ, 1 - μ * (1 / (μ * Real.sqrt (((j + 1 : ℕ) : ℝ) + 1))) ≠ 0 :=
    fun j ↦ sub_ne_zero.2 (mul_sqrtStepsize_succ_lt_one hμ j).ne'
  rw [invWeight_eq_prod hα_ne hone k]
  have hprod : ∏ i ∈ Finset.Icc 1 k, (1 - μ * (1 / (μ * Real.sqrt ((i : ℝ) + 1)))) =
      ∏ i ∈ Finset.Icc 1 k, (1 - 1 / Real.sqrt ((i : ℝ) + 1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show μ * (1 / (μ * Real.sqrt ((i : ℝ) + 1))) = 1 / Real.sqrt ((i : ℝ) + 1) by
      field_simp [hμ.ne']]
  rw [hprod]
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
  field_simp [hμ.ne']

/-- Strict positivity of `invWeight` for the square-root stepsize `1 / (μ * √(k + 1))`
when `0 < μ`. -/
theorem invWeight_sqrt_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < invWeight μ (fun j ↦ 1 / (μ * Real.sqrt ((j : ℝ) + 1))) 1 k :=
  invWeight_pos one_pos k (fun i _ ↦ sqrtStepsize_pos hμ i)
    (fun i _ ↦ mul_sqrtStepsize_succ_lt_one hμ i)

/-- Primal–dual iterate equivalence for the square-root schedule (`α k = 1 / (μ * √(k + 1))`,
`lam₀ = 1`, `βbar = 0`). -/
theorem dualIter_eq_primalIter_sqrt {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    {μ : ℝ} (hμ : 0 < μ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) :
    dualIter g r s (invWeight μ (fun j ↦ 1 / (μ * Real.sqrt ((j : ℝ) + 1))) 1)
        (fun _ ↦ 0) μ x₀ ξ k =
      primalIter r g s (fun j ↦ 1 / (μ * Real.sqrt ((j : ℝ) + 1))) x₀ ξ k :=
  dualIter_eq_primalIter_of_invWeight_zero_beta g r s
    (fun j ↦ 1 / (μ * Real.sqrt ((j : ℝ) + 1))) μ 1 x₀ ξ hμ
    (by rw [Nat.cast_zero]; exact sqrtStepsize_zero μ) (fun j ↦ sqrtStepsize_pos hμ (j + 1))
    (fun j ↦ mul_sqrtStepsize_succ_lt_one hμ j) one_pos k

/-- Strict positivity of the geometric smooth-schedule weights when `0 < μ < L₁`. -/
theorem geometricWeight_pos {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (k : ℕ) :
    0 < if k = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k := by
  have hLpos : 0 < L₁ := hμ.trans hL
  have hsub : 0 < 1 - μ / L₁ := sub_pos.2 ((div_lt_one hLpos).2 hL)
  split_ifs <;> positivity

/-- Closed-form geometric weight sum `totalDualWeight ... (T + 1) = (1 - μ / L₁)⁻¹ ^ T` used in
Remark 4 (linear convergence under `L₁`-smoothness). -/
theorem totalDualWeight_geometric {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (T : ℕ) :
    totalDualWeight (fun k ↦ if k = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k) (T + 1) =
      (1 - μ / L₁)⁻¹ ^ T := by
  have hLpos : 0 < L₁ := hμ.trans hL
  have hsub_ne : 1 - μ / L₁ ≠ 0 := (sub_pos.2 ((div_lt_one hLpos).2 hL)).ne'
  induction T with
  | zero => simp [totalDualWeight_def]
  | succ T ih =>
    rw [totalDualWeight_succ, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [pow_succ, show (1 - μ / L₁)⁻¹ ^ T + (μ / L₁) * ((1 - μ / L₁)⁻¹ ^ T * (1 - μ / L₁)⁻¹) =
        (1 - μ / L₁)⁻¹ ^ T * (1 + (μ / L₁) * (1 - μ / L₁)⁻¹) by ring,
      show 1 + (μ / L₁) * (1 - μ / L₁)⁻¹ = (1 - μ / L₁)⁻¹ by field_simp [hsub_ne]; ring]

/-- Step-weight identity for the geometric smooth schedule (`α 0 = 1 / μ`, `α (k + 1) = 1 / L₁`,
`lam k = (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k` for `k > 0`, `βbar = 0`). -/
theorem geometric_stepWeight_eq {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (k : ℕ) :
    (μ * (∑ i ∈ Finset.range (k + 1),
          (if i = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ i)) + 0) *
        (if k = 0 then 1 / μ else 1 / L₁) =
      if k = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k := by
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (if i = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ i) = (1 - μ / L₁)⁻¹ ^ k := by
    rw [← totalDualWeight_def, totalDualWeight_geometric hμ hL k]
  rw [hsum, add_zero]
  cases k with
  | zero => simp [mul_inv_cancel₀ hμ.ne']
  | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte]; ring

/-- `(eq:alpha-lambda)` ratio for the geometric smooth schedule when `0 < μ < L₁`. -/
theorem geometric_alpha_eq_div {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (k : ℕ) :
    (if k = 0 then 1 / μ else 1 / L₁) =
      (if k = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k) /
        (μ * (∑ i ∈ Finset.range (k + 1),
          (if i = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ i)) + 0) := by
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (if i = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ i) = (1 - μ / L₁)⁻¹ ^ k := by
    rw [← totalDualWeight_def, totalDualWeight_geometric hμ hL k]
  have hWne : μ * (1 - μ / L₁)⁻¹ ^ k ≠ 0 := by
    have hLpos : 0 < L₁ := hμ.trans hL
    have hsub : 0 < 1 - μ / L₁ := sub_pos.2 ((div_lt_one hLpos).2 hL)
    positivity
  rw [← geometric_stepWeight_eq hμ hL k, hsum, add_zero, mul_div_cancel_left₀ _ hWne]

/-- `invWeight` matches the geometric smooth weights when `0 < μ < L₁`. -/
theorem invWeight_geometric {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (k : ℕ) :
    invWeight μ (fun j ↦ if j = 0 then 1 / μ else 1 / L₁) 1 k =
      if k = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k := by
  have hLpos : 0 < L₁ := hμ.trans hL
  have hsub_ne : 1 - μ / L₁ ≠ 0 := (sub_pos.2 ((div_lt_one hLpos).2 hL)).ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [invWeight_succ, ih]
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, pow_one]
      field_simp [hμ.ne', hLpos.ne', hsub_ne]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one_div]
      rw [show ((1 / L₁) / (1 - μ / L₁)) *
            (((μ / L₁) * (1 - μ / L₁)⁻¹ ^ (k + 1)) / (1 / L₁)) =
          (μ / L₁) * ((1 - μ / L₁)⁻¹ ^ (k + 1) * (1 - μ / L₁)⁻¹) by
          field_simp [hLpos.ne', hsub_ne], ← pow_succ]

/-- Primal–dual iterate equivalence for the geometric smooth schedule (`0 < μ < L₁`,
`α 0 = 1 / μ`, `α (k + 1) = 1 / L₁`, `βbar = 0`). -/
theorem dualIter_eq_primalIter_geometric {m : ℕ} {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    {μ L₁ : ℝ} (hμ : 0 < μ) (hL : μ < L₁) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) :
    dualIter g r s (fun j ↦ if j = 0 then (1 : ℝ) else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ j)
        (fun _ ↦ 0) μ x₀ ξ k =
      primalIter r g s (fun j ↦ if j = 0 then 1 / μ else 1 / L₁) x₀ ξ k := by
  have hLpos : 0 < L₁ := hμ.trans hL
  exact dualIter_eq_primalIter g r s
    (fun j ↦ if j = 0 then 1 else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ j)
    (fun j ↦ if j = 0 then 1 / μ else 1 / L₁) μ 0 x₀ x₀ ξ hμ.le le_rfl
    (fun t ↦ (geometricWeight_pos hμ hL t).le)
    (fun t ↦ by split_ifs <;> positivity) rfl
    (fun t ↦ geometric_alpha_eq_div hμ hL t) k
end ConcreteSchedules

/-! ### 4. Proximal dual averaging (`(eq:proximal-dual-avg)`, `m = 0`) -/
section ProximalDualAveraging
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconstrained (`m = 0`) normalized proximal dual averaging model `m^{(k)}(z)` from
`(eq:proximal-dual-avg)`. -/
def proxDualAvgModel (f₀ : H → ℝ) (g₀ : H → Ω → H) (r : H → EReal) (lam : ℕ → ℝ) (μ : ℝ)
    (x n : ℕ → H) (ξ : ℕ → Ω) (k : ℕ) (z : H) : EReal :=
  let Λ : ℝ := totalDualWeight lam (k + 1)
  (((∑ i ∈ Finset.range (k + 1),
      lam i * (f₀ (x i) + ⟪g₀ (x i) (ξ i), z - x i⟫_ℝ + (μ / 2) * ‖z - x i‖ ^ 2)) / Λ : ℝ) :
    EReal) +
    (((∑ i ∈ Finset.range k,
        lam i * ((r (x (i + 1))).toReal + ⟪n (i + 1), z - x (i + 1)⟫_ℝ) : ℝ) : EReal) +
      ((lam k : ℝ) : EReal) * r z) / (Λ : EReal)

/-- Definitional unfolding of `proxDualAvgModel`. -/
theorem proxDualAvgModel_def (f₀ : H → ℝ) (g₀ : H → Ω → H) (r : H → EReal) (lam : ℕ → ℝ)
    (μ : ℝ) (x n : ℕ → H) (ξ : ℕ → Ω) (k : ℕ) (z : H) :
    proxDualAvgModel f₀ g₀ r lam μ x n ξ k z =
      let Λ : ℝ := totalDualWeight lam (k + 1)
      (((∑ i ∈ Finset.range (k + 1),
          lam i * (f₀ (x i) + ⟪g₀ (x i) (ξ i), z - x i⟫_ℝ + (μ / 2) * ‖z - x i‖ ^ 2)) / Λ : ℝ) :
        EReal) +
        (((∑ i ∈ Finset.range k,
            lam i * ((r (x (i + 1))).toReal + ⟪n (i + 1), z - x (i + 1)⟫_ℝ) : ℝ) : EReal) +
          ((lam k : ℝ) : EReal) * r z) / (Λ : EReal) := rfl

/-- Without regularization (`r = 0`, `n = 0`), `proxDualAvgModel` reduces to the
normalized quadratic lower-bound average. -/
@[simp, grind =] theorem proxDualAvgModel_zero_reg (f₀ : H → ℝ) (g₀ : H → Ω → H) (lam : ℕ → ℝ)
    (μ : ℝ) (x : ℕ → H) (ξ : ℕ → Ω) (k : ℕ) (z : H) :
    proxDualAvgModel f₀ g₀ (0 : H → EReal) lam μ x 0 ξ k z =
      (((∑ i ∈ Finset.range (k + 1),
        lam i * (f₀ (x i) + ⟪g₀ (x i) (ξ i), z - x i⟫_ℝ + (μ / 2) * ‖z - x i‖ ^ 2)) /
        totalDualWeight lam (k + 1) : ℝ) : EReal) := by
  simp [proxDualAvgModel_def]

/-- Relation between `proxDualAvgModel` (`m = 0`) and `dualModel`
divided by `totalDualWeight lam (k + 1)` whenever `0 ≤ totalDualWeight lam (k + 1)`. -/
theorem proxDualAvgModel_eq_dualModel_div (f : Fin 1 → H → ℝ) (g : Fin 1 → H → Ω → H)
    (r : H → EReal) (s : H → Fin 1) (lam : ℕ → ℝ) (μ : ℝ) (x n : ℕ → H) (ξ : ℕ → Ω)
    {k : ℕ} (hΛ : 0 ≤ totalDualWeight lam (k + 1)) (z : H) :
    proxDualAvgModel (f 0) (g 0) r lam μ x n ξ k z =
      dualModel f g r s lam μ x n ξ k z / (totalDualWeight lam (k + 1) : EReal) := by
  set Λ : ℝ := totalDualWeight lam (k + 1)
  have hΛe : (0 : EReal) ≤ (Λ : EReal) := EReal.coe_nonneg.2 hΛ
  have hreg : dualRegTerm r s lam x k z = ((lam k : ℝ) : EReal) * r z := by
    simp [dualRegTerm_def, Fin.eq_zero]
  have hlin : dualLinearizedRegModel r s lam x n k z =
      ∑ i ∈ Finset.range k, lam i * ((r (x (i + 1))).toReal + ⟪n (i + 1), z - x (i + 1)⟫_ℝ) := by
    rw [dualLinearizedRegModel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.eq_zero (s (x i))]
  have hfun : dualQuadModel f g r s lam μ x n ξ k z +
        lam k * dualComponentModel f g s μ x ξ k z =
      (∑ i ∈ Finset.range (k + 1),
        lam i * (f 0 (x i) + ⟪g 0 (x i) (ξ i), z - x i⟫_ℝ + (μ / 2) * ‖z - x i‖ ^ 2)) +
        dualLinearizedRegModel r s lam x n k z := by
    rw [dualQuadModel_def, add_right_comm, ← Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualComponentModel_def, Fin.eq_zero (s (x i))]
  rw [dualModel_def, hreg, hfun, hlin, EReal.coe_add, add_assoc,
    EReal.add_div_of_nonneg_right hΛe, ← EReal.coe_div, proxDualAvgModel_def]

/-- Regularized objective decomposition for `(eq:proximal-dual-avg)`: adding the quadratic penalty
`(β_k / (2 * ∑_{i=0}^k λ_i)) * ‖z - x₀‖²` to `proxDualAvgModel` equals the penalized unnormalized
`dualModel` divided by `totalDualWeight lam (k + 1)`. -/
theorem proxDualAvgModel_add_reg_eq_dualModel_add_reg_div (f : Fin 1 → H → ℝ)
    (g : Fin 1 → H → Ω → H) (r : H → EReal) (s : H → Fin 1) (lam : ℕ → ℝ) (μ βk : ℝ)
    (x n : ℕ → H) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hΛ : 0 ≤ totalDualWeight lam (k + 1)) (z : H) :
    proxDualAvgModel (f 0) (g 0) r lam μ x n ξ k z +
        (((βk / (2 * totalDualWeight lam (k + 1))) * ‖z - x₀‖ ^ 2 : ℝ) : EReal) =
      (dualModel f g r s lam μ x n ξ k z + ((βk / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) /
        (totalDualWeight lam (k + 1) : EReal) := by
  set Λ : ℝ := totalDualWeight lam (k + 1)
  have hΛe : (0 : EReal) ≤ (Λ : EReal) := EReal.coe_nonneg.2 hΛ
  have hpen : ((βk / (2 * Λ) * ‖z - x₀‖ ^ 2 : ℝ) : EReal) =
      ((βk / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) / (Λ : EReal) := by
    rw [← EReal.coe_div, show βk / (2 * Λ) * ‖z - x₀‖ ^ 2 = (βk / 2 * ‖z - x₀‖ ^ 2) / Λ by ring]
  rw [proxDualAvgModel_eq_dualModel_div f g r s lam μ x n ξ hΛ z, hpen,
    ← EReal.add_div_of_nonneg_right hΛe]

private lemma dualModel_congr {m : ℕ} (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) {y₁ y₂ n₁ n₂ : ℕ → H}
    (ξ : ℕ → Ω) (k : ℕ) (z : H) (hy : ∀ i ≤ k, y₁ i = y₂ i)
    (hn : ∀ i < k, n₁ (i + 1) = n₂ (i + 1)) :
    dualModel f g r s lam μ y₁ n₁ ξ k z = dualModel f g r s lam μ y₂ n₂ ξ k z := by
  have hcomp : ∀ i ≤ k, dualComponentModel f g s μ y₁ ξ i z =
      dualComponentModel f g s μ y₂ ξ i z := fun i hi ↦ by
    simp only [dualComponentModel_def, hy i hi]
  have hquad : dualQuadModel f g r s lam μ y₁ n₁ ξ k z =
      dualQuadModel f g r s lam μ y₂ n₂ ξ k z := by
    rw [dualQuadModel_def, dualQuadModel_def, dualLinearizedRegModel_def,
      dualLinearizedRegModel_def]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hcomp i (Nat.le_of_lt (Finset.mem_range.1 hi))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [hy i hi'.le, hy (i + 1) hi', hn i hi']
  have hreg : dualRegTerm r s lam y₁ k z = dualRegTerm r s lam y₂ k z := by
    rw [dualRegTerm_def, dualRegTerm_def, hy k le_rfl]
  rw [dualModel_def, dualModel_def, hquad, hcomp k le_rfl, hreg]

/-- **Proximal dual averaging optimality (`(eq:proximal-dual-avg)`)**: for unconstrained (`m = 0`)
proper convex lower semicontinuous `r`, constant `β_k = βbar`, and `(eq:alpha-lambda)`, the primal
proximal iterate `x_{k+1}` globally minimizes `m^{(k)}(z) + (βbar / (2 ∑_{i=0}^k λ_i))‖z - x₀‖²`
with `n_{i+1} = (α_i)⁻¹ • (x_i - x_{i+1}) - g_0(x_i; ξ_i) ∈ ∂r(x_{i+1})`. -/
theorem isMinOn_proxDualAvgModel_add_reg_primalIter_succ [CompleteSpace H]
    {r : H → EReal} (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (f₀ : H → ℝ) (g₀ : H → Ω → H) (lam α : ℕ → ℝ)
    (μ βbar : ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hμ : 0 ≤ μ) (hβbar : 0 ≤ βbar) (hlam : ∀ t ≤ k, 0 ≤ lam t) (hα : ∀ t ≤ k, 0 < α t)
    (heq : ∀ t ≤ k, α t = lam t / (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar)) :
    let g : Fin 1 → H → Ω → H := fun _ ↦ g₀
    let s : H → Fin 1 := fun _ ↦ 0
    let x := primalIter r g s α x₀ ξ
    let n : ℕ → H := fun j ↦ primalSubgrad r g s α x₀ ξ (j - 1) - g₀ (x (j - 1)) (ξ (j - 1))
    IsMinOn (fun z : H ↦ proxDualAvgModel f₀ g₀ r lam μ x n ξ k z +
        (((βbar / (2 * totalDualWeight lam (k + 1))) * ‖z - x₀‖ ^ 2 : ℝ) : EReal))
      Set.univ (x (k + 1)) := by
  intro g s x n
  let f : Fin 1 → H → ℝ := fun _ ↦ f₀
  let β : ℕ → ℝ := fun _ ↦ βbar
  let y := dualIter g r s lam β μ x₀ ξ
  let nd := dualRegSubgrad g r s lam β μ x₀ ξ
  have hpos_k : 0 < lam k ∧ 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar :=
    dualWeight_pos_of_alpha_eq_div hμ hβbar hlam (hα k le_rfl) (heq k le_rfl)
  have hW : ∀ t ≤ k, μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar ≠ 0 := fun t ht ↦
    (dualWeight_pos_of_alpha_eq_div hμ hβbar (fun i hi ↦ hlam i (hi.trans ht))
      (hα t ht) (heq t ht)).2.ne'
  have hstep : ∀ t ≤ k, (μ * (∑ i ∈ Finset.range (t + 1), lam i) + βbar) * α t = lam t :=
    fun t ht ↦ by rw [heq t ht, mul_div_cancel₀ _ (hW t ht)]
  have hy_eq : ∀ i ≤ k + 1, y i = x i := fun i hi ↦
    dualIter_eq_primalIter_of_stepWeight g r s lam α β μ βbar x₀ ξ (fun _ _ ↦ rfl)
      (fun t ht ↦ hα t (Nat.le_of_lt_succ (lt_of_lt_of_le ht hi)))
      (fun t ht ↦ hW t (Nat.le_of_lt_succ (lt_of_lt_of_le ht hi)))
      (fun t ht ↦ hstep t (Nat.le_of_lt_succ (lt_of_lt_of_le ht hi)))
  have hn_eq : ∀ i < k, nd (i + 1) = n (i + 1) := fun i hi ↦ by
    change dualRegSubgrad g r s lam β μ x₀ ξ (i + 1) = n (i + 1)
    rw [dualRegSubgrad_succ_eq_of_stepWeight g r s lam α β μ βbar x₀ ξ (fun _ _ ↦ rfl)
      (fun t ht ↦ hα t (ht.trans hi.le)) (fun t ht ↦ hW t (ht.trans hi.le))
      (fun t ht ↦ hstep t (ht.trans hi.le))]
    simp [s, g, x, n]
  have hΛ : 0 ≤ totalDualWeight lam (k + 1) := totalDualWeight_nonneg
    fun i hi ↦ hlam i (Nat.lt_succ_iff.1 hi)
  refine isMinOn_univ_iff.2 fun z ↦ ?_
  have hmin := dualIter_succ_mem_argmin hr hconv hlsc f g s lam β μ x₀ ξ hpos_k.1 hpos_k.2 z
  dsimp only at hmin
  have hmod_eq : ∀ w : H, dualModel f g r s lam μ y nd ξ k w =
      dualModel f g r s lam μ x n ξ k w := fun w ↦
    dualModel_congr f g r s lam μ ξ k w (fun i hi ↦ hy_eq i (Nat.le_succ_of_le hi)) hn_eq
  have hLHS : dualModel f g r s lam μ y nd ξ k (y (k + 1)) +
      ((β k / 2 * ‖y (k + 1) - x₀‖ ^ 2 : ℝ) : EReal) =
      dualModel f g r s lam μ x n ξ k (x (k + 1)) +
        ((βbar / 2 * ‖x (k + 1) - x₀‖ ^ 2 : ℝ) : EReal) := by
    rw [hy_eq (k + 1) le_rfl, hmod_eq (x (k + 1))]
  have hRHS : dualModel f g r s lam μ y nd ξ k z + ((β k / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) =
      dualModel f g r s lam μ x n ξ k z + ((βbar / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) := by
    rw [hmod_eq z]
  have hmin' : dualModel f g r s lam μ x n ξ k (x (k + 1)) +
        ((βbar / 2 * ‖x (k + 1) - x₀‖ ^ 2 : ℝ) : EReal) ≤
      dualModel f g r s lam μ x n ξ k z + ((βbar / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) := by
    rwa [hLHS, hRHS] at hmin
  rw [proxDualAvgModel_add_reg_eq_dualModel_add_reg_div f g r s lam μ βbar x n x₀ ξ hΛ,
    proxDualAvgModel_add_reg_eq_dualModel_add_reg_div f g r s lam μ βbar x n x₀ ξ hΛ]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hΛ) hmin'
end ProximalDualAveraging

/-! ### 5. Non-vacuity and sharpness witnesses on `[Nontrivial H]` -/
section Witnesses

/-- **Constrained regularized equivalence witness** on any nontrivial real inner product space `H`:
with `m = 1`, nonzero quadratic regularizer `r x = ((‖x‖ ^ 2 / 2 : ℝ) : EReal)`, `μ = 1`,
`βbar = 1`, `λ_k = 1`, and `α_k = 1 / (k + 2)` starting at an initially infeasible point `2 • v`
(`v ≠ 0`), step `0` takes a violated constraint step to `0` (`s x₀ ≠ 0`) and step `1` takes a
feasible proximal step to `(1 / 4) • v` (`s x₁ = 0`) with `dualIter = primalIter` everywhere and
nonzero regularizer subgradient `dualRegSubgrad ... 2 = (1 / 4) • v ≠ 0`. -/
theorem exists_constrained_reg_primal_dual_eq_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (g : Fin 2 → H → Unit → H) (s : H → Fin 2) (x₀ : H),
      let r : H → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
      let lam : ℕ → ℝ := fun _ ↦ 1
      let β : ℕ → ℝ := fun _ ↦ 1
      let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
      let ξ : ℕ → Unit := fun _ ↦ ()
      (∀ k : ℕ, dualIter g r s lam β 1 x₀ ξ k = primalIter r g s α x₀ ξ k) ∧
        s (primalIter r g s α x₀ ξ 0) ≠ 0 ∧
        s (primalIter r g s α x₀ ξ 1) = 0 ∧
        dualRegSubgrad g r s lam β 1 x₀ ξ 2 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : Fin 2 → H → ℝ := fun i x ↦ if i = 0 then ‖x - v‖ ^ 2 / 2 else ‖x‖ ^ 2 - ‖v‖ ^ 2
  let g : Fin 2 → H → Unit → H := fun i x _ ↦ if i = 0 then x - v else (2 : ℝ) • x
  let s : H → Fin 2 := defaultSwitch f
  let r : H → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  let lam : ℕ → ℝ := fun _ ↦ 1
  let β : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let ξ : ℕ → Unit := fun _ ↦ ()
  have hne0 : s ((2 : ℝ) • v) ≠ 0 := by
    intro h0
    have hle := ((defaultSwitch_eq_zero_iff f ((2 : ℝ) • v)).1 h0) 0
    simp only [f, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte, norm_smul, Real.norm_ofNat,
      mul_pow, sub_le_iff_le_add, zero_add] at hle
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    linarith
  have hx1 : primalIter r g s α ((2 : ℝ) • v) ξ 1 = 0 := by
    rw [primalIter_succ, primalIter_zero, primalStep_of_ne_zero hne0]
    simp only [α, g, hne0, ↓reduceIte, Nat.cast_zero, zero_add, smul_smul]
    norm_num
  have hs1 : s (primalIter r g s α ((2 : ℝ) • v) ξ 1) = 0 := by
    rw [hx1, show s 0 = 0 from (defaultSwitch_eq_zero_iff f 0).2 fun j ↦ by
      fin_cases j; simp [f]]
  refine ⟨g, s, (2 : ℝ) • v, ?_, hne0, hs1, ?_⟩
  · intro k
    refine dualIter_eq_primalIter g r s lam α 1 1 ((2 : ℝ) • v) ((2 : ℝ) • v) ξ zero_le_one
      zero_le_one (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) rfl (fun t ↦ ?_) k
    simp [lam, Finset.sum_const, nsmul_eq_mul]
    ring
  · have hx2 : primalIter r g s α ((2 : ℝ) • v) ξ 2 = ((1 / 4 : ℝ)) • v := by
      rw [primalIter_succ, primalStep_of_eq_zero hs1, hx1]
      simp only [g, ↓reduceIte, zero_sub, smul_neg, sub_neg_eq_add, zero_add, α, Nat.cast_one,
        show (1 : ℝ) + 2 = 3 by norm_num, r, TauCeti.proximalMap_half_norm_sq,
        Real.coe_toNNReal (1 / 3 : ℝ) (by norm_num), smul_smul]
      norm_num
    have hW : ∀ t ≤ 1, (1 : ℝ) * (∑ _ ∈ Finset.range (t + 1), lam t) + 1 ≠ 0 := fun t _ ↦ by
      simp only [lam, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
      positivity
    have hstep : ∀ t ≤ 1, ((1 : ℝ) * (∑ i ∈ Finset.range (t + 1), lam i) + 1) * α t = lam t :=
      fun t _ ↦ by
        simp only [lam, α, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : (t : ℝ) + 1 + 1 ≠ 0)]; ring
    rw [dualRegSubgrad_succ_eq_of_stepWeight g r s lam α β 1 1 ((2 : ℝ) • v) ξ
      (fun _ _ ↦ rfl) (fun t _ ↦ by simp only [α]; positivity)
      (fun t ht ↦ by simpa [lam] using hW t ht) hstep]
    simp only [hs1, ↓reduceIte]
    rw [primalSubgrad_of_eq_zero hs1, hx1, hx2]
    simp only [α, g, ↓reduceIte, Nat.cast_one, zero_sub, sub_neg_eq_add, smul_neg, smul_smul]
    rw [← neg_smul]
    nth_rw 2 [← one_smul ℝ v]
    rw [← add_smul]
    refine smul_ne_zero (by norm_num) hv

/-- **Sharpness witness for `(eq:alpha-lambda)`** on any nontrivial real normed space `H`:
when all remaining hypotheses of `thm:super-equivalence` hold (`0 < α`, `0 < lam`, `0 ≤ μ`,
`0 ≤ βbar`, constant `β := fun _ ↦ βbar`, equal starts `x₀ = y₀`) except `α 0 = lam 0 /
(μ * lam 0 + βbar)`, the very first iterates already differ (`x₁ ≠ y₁`). -/
theorem exists_primalIter_ne_dualIter_of_weight_mismatch {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] :
    ∃ (g : Fin 1 → H → Unit → H) (s : H → Fin 1) (lam α : ℕ → ℝ) (μ βbar : ℝ) (x₀ : H)
      (ξ : ℕ → Unit),
      0 ≤ μ ∧ 0 ≤ βbar ∧ (∀ k, 0 < lam k) ∧ (∀ k, 0 < α k) ∧
        α 0 ≠ lam 0 / (μ * lam 0 + βbar) ∧
        primalIter (0 : H → EReal) g s α x₀ ξ 1 ≠
          dualIter g (0 : H → EReal) s lam (fun _ ↦ βbar) μ x₀ ξ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun _ _ _ ↦ v, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, 1, 0, 0, fun _ ↦ (),
    zero_le_one, le_rfl, fun _ ↦ one_pos, fun _ ↦ two_pos, by norm_num, ?_⟩
  rw [primalIter_succ, primalStep_zero_reg, primalIter_zero, zero_sub]
  rw [dualIter_def, dualState_succ, dualState_zero, dualStep_def]
  simp only [Finset.range_one, Finset.sum_singleton, mul_one, smul_zero, add_zero, zero_add,
    zero_sub, proximalMap_zero_fun, inv_one, one_smul, ite_self]
  intro hneg
  have hdiff : (-2 : ℝ) • v = (-1 : ℝ) • v := by simpa [neg_smul] using hneg
  have hcoeff := smul_left_injective ℝ hv hdiff
  norm_num at hcoeff
end Witnesses
end Papers.arxiv_2305_17323
end
end
