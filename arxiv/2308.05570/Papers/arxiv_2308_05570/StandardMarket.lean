module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Kant Bansal, Yue Chen, Pengcheng You,
   Enrique Mallada, "Intercept Function and Quantity Bidding in Two-stage Electricity Market
   with Market Power Mitigation", arXiv:2308.05570, https://arxiv.org/abs/2308.05570. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05570.MarketModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Two-Stage Intercept Market Equilibria

This module formalizes Section 3.1 and the real-time subgame analysis of
Section 3.2, together with Appendices A–B, of
*Intercept Function and Quantity Bidding in Two-stage Electricity Market with Market Power
Mitigation* (`arXiv:2308.05570`):

1. **Competitive equilibrium (`\label{comp_eqbm_wout_mpm_thrm}`, Appendix A)**: existence and full
   characterization (`isCompetitiveEquilibrium_iff`, `exists_isCompetitiveEquilibrium`,
   `competitiveEquilibrium_socialPlanner_alignment`) showing $\lambda^d = \lambda^r = \lambda^*$,
   $\beta_j^d + \beta_j^r = \frac{b^d + b^r - c_j^{-1}}{\sum_k c_k^{-1}} d$, and alignment with
   the social planner dispatch and cost.
2. **Real-time augmented subgame (`\label{augmented_dispatch_thrm}`, Appendix B)**: when
   $|\mathcal{G}| > 1$, the real-time subgame Nash equilibrium exists uniquely and coincides with
   the optimal primal-dual solution `(augDispatch, augPrice)` of the strictly convex augmented
   dispatch problem (`isRealTimeSubgameNash_iff`, `existsUnique_isRealTimeSubgameNash`,
   `augDispatch_isMinOn`, `augDispatch_eq_of_isMinOn`, `augDispatch_isKKTPoint_iff`), whereas for
   $|\mathcal{G}| = 1$ with $d^r \ne 0$ no subgame equilibrium exists
   (`not_exists_isRealTimeSubgameNash_card_one`).

## Main declarations

- `Papers.arxiv_2308_05570.isCompetitiveEquilibrium_iff`,
  `exists_isCompetitiveEquilibrium`, `competitiveEquilibrium_socialPlanner_alignment`.
- `Papers.arxiv_2308_05570.augCost`, `augDispatch`, `augPrice`, `augProgram`,
  `isRealTimeSubgameNash_iff`, `existsUnique_isRealTimeSubgameNash`,
  `augDispatch_isMinOn`, `augDispatch_eq_of_isMinOn`, `augDispatch_isKKTPoint_iff`,
  `not_exists_isRealTimeSubgameNash_card_one`.

## Source correspondence

Anchored to `main.tex` (`\label{sec_3}` and Appendices A–B):
- `\label{comp_eqbm_wout_mpm_thrm}`, `\label{appendix_comp_eqbm_wout_mpm_thrm}`.
- `\label{augmented_dispatch_thrm}`, `\label{strat_eqbm_wout_mpm_augmented_proof}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open Optimization GameTheory Finset
open scoped BigOperators

/-! ### Competitive Equilibrium in the Standard Market (Theorem 1 & Appendix A) -/

section StandardCompetitive

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Complete characterization of competitive equilibria in the standard two-stage intercept-bidding
market: for `bd, br : ℝ`,
`c_j > 0`, and nonempty `G, L`, `(beta_d, beta_r, d_d, lam_d, lam_r)` is a competitive
equilibrium iff `(lam_d, lam_r)` both equal `socialPlannerPrice c d`, the intercepts sum to
`(bd + br - c_j⁻¹) / invCostSum c * d`, and both stages clear. -/
theorem isCompetitiveEquilibrium_iff [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (bd br : ℝ)
    (beta_d beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsCompetitiveEquilibrium c d bd br beta_d beta_r d_d lam_d lam_r ↔
      lam_d = socialPlannerPrice c d ∧ lam_r = socialPlannerPrice c d ∧
        (∀ j : G, beta_d j + beta_r j =
          (bd + br - (c j)⁻¹) / invCostSum c * totalDemand d) ∧
        (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) ∧
        (∑ j : G, interceptDispatch br lam_r (beta_r j) = ∑ l : L, (d l - d_d l)) := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  rw [isCompetitiveEquilibrium_def]
  constructor
  · rintro ⟨hgen, hload, hcd, hcr⟩
    obtain ⟨l₀⟩ := ‹Nonempty L›
    have hlam : lam_d = lam_r := by
      have hl := hload l₀
      have hl_plus := hl (Set.mem_univ (d_d l₀ + 1))
      have hl_minus := hl (Set.mem_univ (d_d l₀ - 1))
      change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
          loadPayment (d l₀) (d_d l₀ + 1) lam_d lam_r at hl_plus
      change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
          loadPayment (d l₀) (d_d l₀ - 1) lam_d lam_r at hl_minus
      simp only [loadPayment_def] at hl_plus hl_minus
      linarith
    have hbeta : ∀ j : G, beta_d j + beta_r j = (bd + br - (c j)⁻¹) * lam_r := fun j ↦ by
      have hmax := hgen j
      let gstar := (c j)⁻¹ * lam_r
      let b1 := bd * lam_d - gstar / 2
      let b2 := br * lam_r - gstar / 2
      have hquad : ∀ p : ℝ × ℝ,
          generatorProfit (c j) (interceptDispatch bd lam_d p.1)
              (interceptDispatch br lam_r p.2) lam_d lam_r =
            (lam_r ^ 2 / (2 * c j)) -
              (c j / 2) * (interceptDispatch bd lam_d p.1 +
                interceptDispatch br lam_r p.2 - gstar) ^ 2 := fun p ↦ by
        simp only [generatorProfit_def, interceptDispatch_def, gstar, hlam]
        have hcj : c j ≠ 0 := (hc j).ne'
        field_simp
        ring
      have hopt := hmax (Set.mem_univ (b1, b2))
      change generatorProfit (c j) _ _ lam_d lam_r ≤
          generatorProfit (c j) _ _ lam_d lam_r at hopt
      rw [hquad (b1, b2), hquad (beta_d j, beta_r j)] at hopt
      have hb12 : interceptDispatch bd lam_d b1 + interceptDispatch br lam_r b2 - gstar = 0 := by
        simp only [interceptDispatch_def, b1, b2]; ring
      rw [hb12, zero_pow two_ne_zero, mul_zero, sub_zero] at hopt
      have hsq_le : (c j / 2) * (interceptDispatch bd lam_d (beta_d j) +
          interceptDispatch br lam_r (beta_r j) - gstar) ^ 2 ≤ 0 := by linarith
      have hsq_ge : 0 ≤ (c j / 2) * (interceptDispatch bd lam_d (beta_d j) +
          interceptDispatch br lam_r (beta_r j) - gstar) ^ 2 :=
        mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      have hsq0 : (c j / 2) * (interceptDispatch bd lam_d (beta_d j) +
          interceptDispatch br lam_r (beta_r j) - gstar) ^ 2 = 0 := le_antisymm hsq_le hsq_ge
      have hlin : interceptDispatch bd lam_d (beta_d j) +
          interceptDispatch br lam_r (beta_r j) = gstar := by
        rcases mul_eq_zero.mp hsq0 with hc0 | hsq
        · exact absurd hc0 (half_pos (hc j)).ne'
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simp only [interceptDispatch_def, gstar, hlam] at hlin
      linarith
    have hlam_r : lam_r = socialPlannerPrice c d := by
      have hsum_clear := congrArg₂ (· + ·) hcd hcr
      have hsum_lhs : ∑ j : G, interceptDispatch bd lam_d (beta_d j) +
          ∑ j : G, interceptDispatch br lam_r (beta_r j) =
            ∑ j : G, (bd * lam_d + br * lam_r - (beta_d j + beta_r j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [interceptDispatch_def]; ring
      have hsum_rhs : ∑ l : L, d_d l + ∑ l : L, (d l - d_d l) = totalDemand d := by
        rw [← Finset.sum_add_distrib, totalDemand_def]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum_lhs, hsum_rhs] at hsum_clear
      have hterm : ∀ j : G, bd * lam_d + br * lam_r - (beta_d j + beta_r j) =
          (c j)⁻¹ * lam_r := fun j ↦ by
        rw [hbeta j, hlam]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← invCostSum_def] at hsum_clear
      rw [socialPlannerPrice_def]
      field_simp
      linarith
    refine ⟨hlam.trans hlam_r, hlam_r, fun j ↦ ?_, hcd, hcr⟩
    rw [hbeta j, hlam_r, socialPlannerPrice_def]
    ring
  · rintro ⟨rfl, rfl, hbeta, hcd, hcr⟩
    refine ⟨fun j p _ ↦ ?_, fun l x _ ↦ ?_, hcd, hcr⟩
    · change generatorProfit (c j) (interceptDispatch bd (socialPlannerPrice c d) p.1)
          (interceptDispatch br (socialPlannerPrice c d) p.2)
          (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        generatorProfit (c j) (interceptDispatch bd (socialPlannerPrice c d) (beta_d j))
          (interceptDispatch br (socialPlannerPrice c d) (beta_r j))
          (socialPlannerPrice c d) (socialPlannerPrice c d)
      have hcj : c j ≠ 0 := (hc j).ne'
      have hsum_star : interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
          interceptDispatch br (socialPlannerPrice c d) (beta_r j) -
          (c j)⁻¹ * socialPlannerPrice c d = 0 := by
        simp only [interceptDispatch_def]
        have hbj := hbeta j
        have hpdef : socialPlannerPrice c d = totalDemand d / invCostSum c :=
          socialPlannerPrice_def c d
        rw [hpdef]
        calc
          bd * (totalDemand d / invCostSum c) - beta_d j +
              (br * (totalDemand d / invCostSum c) - beta_r j) -
              (c j)⁻¹ * (totalDemand d / invCostSum c)
            = (bd + br - (c j)⁻¹) / invCostSum c * totalDemand d - (beta_d j + beta_r j) := by
                ring
          _ = 0 := by rw [hbj]; ring
      have hdiff : ∀ p1 p2 : ℝ,
          generatorProfit (c j) (interceptDispatch bd (socialPlannerPrice c d) p1)
              (interceptDispatch br (socialPlannerPrice c d) p2)
              (socialPlannerPrice c d) (socialPlannerPrice c d) =
            (socialPlannerPrice c d) ^ 2 / (2 * c j) -
              (c j / 2) * (interceptDispatch bd (socialPlannerPrice c d) p1 +
                interceptDispatch br (socialPlannerPrice c d) p2 -
                (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := fun p1 p2 ↦ by
        simp only [generatorProfit_def]
        field_simp
        ring
      rw [hdiff p.1 p.2, hdiff (beta_d j) (beta_r j), hsum_star, zero_pow two_ne_zero, mul_zero,
        sub_zero]
      have hnn : 0 ≤ (c j / 2) * (interceptDispatch bd (socialPlannerPrice c d) p.1 +
          interceptDispatch br (socialPlannerPrice c d) p.2 -
          (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      linarith
    · change loadPayment (d l) (d_d l) (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        loadPayment (d l) x (socialPlannerPrice c d) (socialPlannerPrice c d)
      simp only [loadPayment_def]
      linarith

/-- Existence of a competitive equilibrium in the standard two-stage market, constructed
explicitly with `d_d = d`. -/
theorem exists_isCompetitiveEquilibrium [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (bd br : ℝ) :
    ∃ beta_d beta_r d_d lam_d lam_r,
      IsCompetitiveEquilibrium c d bd br beta_d beta_r d_d lam_d lam_r := by
  classical
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  let d_d : L → ℝ := d
  let lam := socialPlannerPrice c d
  let beta_d : G → ℝ := fun j ↦ bd * lam - (c j)⁻¹ * lam
  let beta_r : G → ℝ := fun _ ↦ br * lam
  refine ⟨beta_d, beta_r, d_d, lam, lam, ?_⟩
  rw [isCompetitiveEquilibrium_iff hc d bd br]
  refine ⟨rfl, rfl, fun j ↦ ?_, ?_, ?_⟩
  · simp only [beta_d, beta_r, lam, socialPlannerPrice_def]
    ring
  · simp only [interceptDispatch_def, beta_d, sub_sub_cancel, ← Finset.sum_mul, ← invCostSum_def,
      lam, socialPlannerPrice_def, d_d, totalDemand_def]
    field_simp
  · simp only [interceptDispatch_def, beta_r, sub_self, Finset.sum_const_zero, d_d, sub_self]

/-- Social-planner alignment: at any competitive
equilibrium of the standard market, the total dispatch $g_j^d + g_j^r$ equals
`socialPlannerDispatch c d j`, clearing prices equal `socialPlannerPrice c d`, aggregate cost
equals `socialPlannerOptimalCost c d`, aggregate profit equals `socialPlannerOptimalCost c d`,
and aggregate load payment equals `2 * socialPlannerOptimalCost c d`. -/
theorem competitiveEquilibrium_socialPlanner_alignment [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) {d : L → ℝ} {bd br : ℝ}
    {beta_d beta_r : G → ℝ} {d_d : L → ℝ} {lam_d lam_r : ℝ}
    (heq : IsCompetitiveEquilibrium c d bd br beta_d beta_r d_d lam_d lam_r) :
    (∀ j : G, interceptDispatch bd lam_d (beta_d j) +
        interceptDispatch br lam_r (beta_r j) = socialPlannerDispatch c d j) ∧
      socialCost c (fun j ↦ interceptDispatch bd lam_d (beta_d j) +
        interceptDispatch br lam_r (beta_r j)) = socialPlannerOptimalCost c d ∧
      aggregateProfit c (fun j ↦ interceptDispatch bd lam_d (beta_d j))
        (fun j ↦ interceptDispatch br lam_r (beta_r j)) lam_d lam_r =
        socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r = (totalDemand d) ^ 2 / invCostSum c := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  obtain ⟨rfl, rfl, hbeta, -, -⟩ := (isCompetitiveEquilibrium_iff hc d bd br _ _ _ _ _).mp heq
  have hg : ∀ j : G, interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
      interceptDispatch br (socialPlannerPrice c d) (beta_r j) = socialPlannerDispatch c d j := by
    intro j
    simp only [interceptDispatch_def, socialPlannerDispatch_def, socialPlannerPrice_def]
    have hbj := hbeta j
    calc
      bd * (totalDemand d / invCostSum c) - beta_d j +
          (br * (totalDemand d / invCostSum c) - beta_r j)
        = (bd + br) * (totalDemand d / invCostSum c) - (beta_d j + beta_r j) := by ring
      _ = (bd + br) * (totalDemand d / invCostSum c) -
            (bd + br - (c j)⁻¹) / invCostSum c * totalDemand d := by rw [hbj]
      _ = (c j)⁻¹ / invCostSum c * totalDemand d := by ring
  refine ⟨hg, ?_, ?_, ?_⟩
  · have hfun : (fun j : G ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
        interceptDispatch br (socialPlannerPrice c d) (beta_r j)) =
        socialPlannerDispatch c d := funext hg
    rw [hfun, socialCost_socialPlannerDispatch hc d]
  · simp only [aggregateProfit_def, generatorProfit_def]
    have hterm : ∀ j : G,
        socialPlannerPrice c d * interceptDispatch br (socialPlannerPrice c d) (beta_r j) +
          socialPlannerPrice c d * interceptDispatch bd (socialPlannerPrice c d) (beta_d j) -
          c j / 2 * (interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
            interceptDispatch br (socialPlannerPrice c d) (beta_r j)) ^ 2 =
          socialPlannerPrice c d * socialPlannerDispatch c d j -
            c j / 2 * (socialPlannerDispatch c d j) ^ 2 := fun j ↦ by
      rw [← hg j]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_socialPlannerDispatch hc d, ← socialCost_def, socialCost_socialPlannerDispatch hc d,
      socialPlannerPrice_def, socialPlannerOptimalCost_def]
    ring
  · simp only [aggregatePayment_def, loadPayment_def]
    have hterm : ∀ l : L,
        socialPlannerPrice c d * d_d l + socialPlannerPrice c d * (d l - d_d l) =
          socialPlannerPrice c d * d l := fun l ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, ← totalDemand_def, socialPlannerPrice_def]
    ring

end StandardCompetitive

/-! ### Real-Time Augmented Social Planner Subgame (Theorem 2 & Appendix B) -/

section RealTimeSubgame

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Augmented real-time marginal cost coefficient
$C_j = \frac{1}{b^r (|\mathcal{G}| - 1)} + c_j$. -/
noncomputable def augCost (br : ℝ) (cardG : ℕ) (c_j : ℝ) : ℝ :=
  1 / (br * ((cardG : ℝ) - 1)) + c_j

/-- Definitional unfolding of `augCost`. -/
theorem augCost_def (br : ℝ) (cardG : ℕ) (c_j : ℝ) :
    augCost br cardG c_j = 1 / (br * ((cardG : ℝ) - 1)) + c_j := rfl

/-- Positivity of `augCost br (Fintype.card G) (c j)` when `br > 0`, `c j > 0`, and `1 < |G|`. -/
theorem augCost_pos {br : ℝ} (hbr : 0 < br) {cardG : ℕ} (hG : 1 < cardG)
    {c_j : ℝ} (hc : 0 < c_j) : 0 < augCost br cardG c_j := by
  rw [augCost_def]
  have hG1 : (0 : ℝ) < (cardG : ℝ) - 1 := by
    have : (1 : ℝ) < (cardG : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  positivity

/-- Sum of inverse augmented costs $\sum_{j \in \mathcal{G}} C_j^{-1}$. -/
noncomputable def invAugCostSum (br : ℝ) (c : G → ℝ) : ℝ :=
  ∑ j : G, (augCost br (Fintype.card G) (c j))⁻¹

/-- Definitional unfolding of `invAugCostSum`. -/
theorem invAugCostSum_def (br : ℝ) (c : G → ℝ) :
    invAugCostSum br c = ∑ j : G, (augCost br (Fintype.card G) (c j))⁻¹ := rfl

/-- Positivity of `invAugCostSum br c` when `br > 0`, `∀ j, 0 < c j`, and `1 < Fintype.card G`. -/
theorem invAugCostSum_pos {br : ℝ} (hbr : 0 < br) {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (hG : 1 < Fintype.card G) : 0 < invAugCostSum br c := by
  obtain ⟨j₀⟩ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  exact Finset.sum_pos
    (fun j _ ↦ inv_pos.mpr (augCost_pos hbr hG (hc j))) ⟨j₀, Finset.mem_univ j₀⟩

/-- Augmented real-time subgame clearing price:
$\lambda^r = \frac{d^r + \sum_j \frac{c_j g_j^d}{C_j}}{\sum_j C_j^{-1}}$. -/
noncomputable def augPrice (c g_d : G → ℝ) (br d_r : ℝ) : ℝ :=
  (d_r + ∑ j : G, c j * g_d j / augCost br (Fintype.card G) (c j)) / invAugCostSum br c

/-- Definitional unfolding of `augPrice`. -/
theorem augPrice_def (c g_d : G → ℝ) (br d_r : ℝ) :
    augPrice c g_d br d_r =
      (d_r + ∑ j : G, c j * g_d j / augCost br (Fintype.card G) (c j)) /
        invAugCostSum br c := rfl

/-- Augmented real-time subgame dispatch:
$g_j^r = \frac{\lambda^r - c_j g_j^d}{C_j}$. -/
noncomputable def augDispatch (c g_d : G → ℝ) (br d_r : ℝ) (j : G) : ℝ :=
  (augPrice c g_d br d_r - c j * g_d j) / augCost br (Fintype.card G) (c j)

/-- Definitional unfolding of `augDispatch`. -/
theorem augDispatch_def (c g_d : G → ℝ) (br d_r : ℝ) (j : G) :
    augDispatch c g_d br d_r j =
      (augPrice c g_d br d_r - c j * g_d j) / augCost br (Fintype.card G) (c j) := rfl

/-- Augmented real-time social planner objective (`\eqref{augmented_obj}`):
$\sum_{j \in \mathcal{G}} \left(\frac{1}{2 b^r (|\mathcal{G}| - 1)} (g_j^r)^2 +
\frac{c_j}{2}(g_j^d + g_j^r)^2\right)$. -/
noncomputable def augObjective (c g_d g_r : G → ℝ) (br : ℝ) : ℝ :=
  ∑ j : G, ((1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (g_r j) ^ 2 +
    (c j / 2) * (g_d j + g_r j) ^ 2)

/-- Definitional unfolding of `augObjective`. -/
theorem augObjective_def (c g_d g_r : G → ℝ) (br : ℝ) :
    augObjective c g_d g_r br =
      ∑ j : G, ((1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (g_r j) ^ 2 +
        (c j / 2) * (g_d j + g_r j) ^ 2) := rfl

/-- The augmented convex real-time social planner problem (`\eqref{augmented_dispatch}`) encoded as
a canonical `Optimization.NonlinearProgram` over `EuclideanSpace ℝ G`. -/
noncomputable def augProgram (c g_d : G → ℝ) (br d_r : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ G) Unit Empty where
  obj x := augObjective c g_d x.ofLp br
  eqCon _ x := (∑ j : G, x j) - d_r
  ineqCon := isEmptyElim

/-- Definitional unfolding of `augProgram`. -/
theorem augProgram_def (c g_d : G → ℝ) (br d_r : ℝ) :
    augProgram c g_d br d_r =
      ⟨fun x ↦ augObjective c g_d x.ofLp br, fun _ x ↦ (∑ j : G, x j) - d_r, isEmptyElim⟩ := rfl

/-- Supply-demand balance $\sum_j g_j^r = d^r$ for `augDispatch`. -/
theorem sum_augDispatch {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d_r : ℝ) :
    ∑ j : G, augDispatch c g_d br d_r j = d_r := by
  have hS : invAugCostSum br c ≠ 0 := (invAugCostSum_pos hbr hc hG).ne'
  have hterm : ∀ j : G, augDispatch c g_d br d_r j =
      augPrice c g_d br d_r * (augCost br (Fintype.card G) (c j))⁻¹ -
        c j * g_d j / augCost br (Fintype.card G) (c j) := fun j ↦ by
    rw [augDispatch_def, sub_div, div_eq_mul_inv]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← invAugCostSum_def, augPrice_def]
  field_simp
  ring

/-- Stationarity relation $C_j g_j^r + c_j g_j^d = \lambda^r$ at `augDispatch` and `augPrice`. -/
theorem augCost_mul_augDispatch {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ}
    (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ) (j : G) :
    augCost br (Fintype.card G) (c j) * augDispatch c g_d br d_r j + c j * g_d j =
      augPrice c g_d br d_r := by
  have hC : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
  rw [augDispatch_def]
  field_simp
  ring

/-- First-order KKT relation `\eqref{augemented_obj_kkt_cond}`:
$\frac{1}{b^r(|\mathcal{G}|-1)} g_j^r - \lambda^r + c_j (g_j^d + g_j^r) = 0$. -/
theorem aug_kkt_stationarity {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d_r : ℝ) (j : G) :
    1 / (br * ((Fintype.card G : ℝ) - 1)) * augDispatch c g_d br d_r j -
      augPrice c g_d br d_r + c j * (g_d j + augDispatch c g_d br d_r j) = 0 := by
  have h := augCost_mul_augDispatch g_d hc hbr hG d_r j
  rw [augCost_def] at h
  linarith

/-- Characterization of real-time subgame Nash equilibria (`\label{augmented_dispatch_thrm}`,
Appendix B): when `|G| > 1`, `br > 0`, and `c_j > 0`, a bid profile `beta_r` is a real-time
subgame Nash equilibrium iff the resulting price is `augPrice` and each bid is
`br * augPrice - augDispatch`. -/
theorem isRealTimeSubgameNash_iff [DecidableEq G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (g_d : G → ℝ) {br : ℝ} (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ)
    (beta_r : G → ℝ) :
    IsRealTimeSubgameNash c g_d br d_r beta_r ↔
      ∀ j : G, beta_r j = br * augPrice c g_d br d_r - augDispatch c g_d br d_r j := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card G : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  have hGne : (Fintype.card G : ℝ) ≠ 0 := hGpos.ne'
  have hG1ne : (Fintype.card G : ℝ) - 1 ≠ 0 := hG1.ne'
  have hbrne : br ≠ 0 := hbr.ne'
  have hfoc_expand : ∀ (j : G) (b : G → ℝ),
      let lam := clearingPrice br d_r b
      let gr := interceptDispatch br lam (b j)
      let Lcoef := 1 / (br * (Fintype.card G : ℝ)) * (gr - lam * br * ((Fintype.card G : ℝ) - 1) +
          c j * (g_d j + gr) * br * ((Fintype.card G : ℝ) - 1))
      rtSubgameUtility c g_d br 0 d_r j (Function.update b j (b j + 0)) =
        rtSubgameUtility c g_d br 0 d_r j b ∧
      ∀ δ : ℝ, rtSubgameUtility c g_d br 0 d_r j (Function.update b j (b j + δ)) -
          rtSubgameUtility c g_d br 0 d_r j b =
        Lcoef * δ -
          (((Fintype.card G : ℝ) - 1) / (br * (Fintype.card G : ℝ) ^ 2) +
            (c j / 2) * (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) ^ 2) * δ ^ 2 := by
    intro j b
    dsimp only
    refine ⟨by simp, fun δ ↦ ?_⟩
    set n : ℝ := (Fintype.card G : ℝ)
    have hsum_upd : ∑ k : G, Function.update b j (b j + δ) k = (∑ k : G, b k) + δ := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update b j (b j + δ)) (Finset.mem_univ j),
        Function.update_self,
        ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)]
      have hrest : ∑ k ∈ Finset.univ.erase j, Function.update b j (b j + δ) k =
          ∑ k ∈ Finset.univ.erase j, b k :=
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [hrest]; ring
    simp only [rtSubgameUtility_def, generatorProfit_def, interceptDispatch_def, clearingPrice_def,
      Function.update_self, zero_mul, add_zero]
    rw [hsum_upd]
    set S := ∑ k : G, b k
    set lam := (d_r + S) / (br * n)
    have hlam_upd : (d_r + (S + δ)) / (br * n) = lam + δ / (br * n) := by
      dsimp only [lam]; field_simp; ring
    have hgr_upd : br * (lam + δ / (br * n)) - (b j + δ) =
        (br * lam - b j) - ((n - 1) / n) * δ := by
      field_simp
      ring
    rw [hlam_upd, hgr_upd]
    field_simp
    ring
  constructor
  · intro hne_eq
    have hstat : ∀ j : G,
        1 / (br * ((Fintype.card G : ℝ) - 1)) *
            interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) -
          clearingPrice br d_r beta_r +
          c j * (g_d j + interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j)) = 0 := by
      intro j
      have hquad := (hfoc_expand j beta_r).2
      set n : ℝ := (Fintype.card G : ℝ)
      set lam := clearingPrice br d_r beta_r
      set gr := interceptDispatch br lam (beta_r j)
      set Lcoef := 1 / (br * n) * (gr - lam * br * (n - 1) + c j * (g_d j + gr) * br * (n - 1))
      set Qcoef := (n - 1) / (br * n ^ 2) + (c j / 2) * ((n - 1) / n) ^ 2
      have hQpos : 0 < Qcoef := by
        dsimp only [Qcoef]
        have h1 : 0 < (n - 1) / (br * n ^ 2) := div_pos hG1 (mul_pos hbr (sq_pos_of_pos hGpos))
        have h2 : 0 ≤ (c j / 2) * ((n - 1) / n) ^ 2 := mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
        linarith
      have hle : ∀ δ : ℝ, Lcoef * δ ≤ Qcoef * δ ^ 2 := fun δ ↦ by
        have hne_j := hne_eq j (beta_r j + δ)
        have hd := hquad δ
        linarith
      have hL0 : Lcoef = 0 := by
        by_contra hne0
        have h := hle (Lcoef / (2 * Qcoef))
        have hcontra : Lcoef * (Lcoef / (2 * Qcoef)) - Qcoef * (Lcoef / (2 * Qcoef)) ^ 2 =
            Lcoef ^ 2 / (4 * Qcoef) := by
          have hQne : Qcoef ≠ 0 := hQpos.ne'
          field_simp; ring
        have hpos : 0 < Lcoef ^ 2 / (4 * Qcoef) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
        linarith
      have hinner : gr - lam * br * (n - 1) + c j * (g_d j + gr) * br * (n - 1) = 0 := by
        rcases mul_eq_zero.mp hL0 with h0 | h1
        · exact absurd h0 (div_ne_zero one_ne_zero (mul_ne_zero hbrne hGne))
        · exact h1
      dsimp only [n, lam, gr] at hinner
      have hdiv_eq : 1 / (br * ((Fintype.card G : ℝ) - 1)) *
            interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) -
          clearingPrice br d_r beta_r +
          c j * (g_d j + interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j)) =
        (interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) -
            clearingPrice br d_r beta_r * br * ((Fintype.card G : ℝ) - 1) +
            c j * (g_d j + interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j)) *
              br * ((Fintype.card G : ℝ) - 1)) /
          (br * ((Fintype.card G : ℝ) - 1)) := by
        have hden : br * ((Fintype.card G : ℝ) - 1) ≠ 0 := mul_ne_zero hbrne hG1ne
        refine (eq_div_iff hden).mpr ?_
        have hcancel : 1 / (br * ((Fintype.card G : ℝ) - 1)) *
            interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) *
            (br * ((Fintype.card G : ℝ) - 1)) =
            interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) := by
          rw [mul_right_comm, one_div_mul_cancel hden, one_mul]
        rw [add_mul, sub_mul, hcancel]
        ring
      rw [hdiv_eq, hinner, zero_div]
    have hgr_eq : ∀ j : G,
        interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) =
          (clearingPrice br d_r beta_r - c j * g_d j) /
            augCost br (Fintype.card G) (c j) := fun j ↦ by
      have hCj : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
      have hsj := hstat j
      have hC_eq : augCost br (Fintype.card G) (c j) *
            interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) =
          clearingPrice br d_r beta_r - c j * g_d j := by
        rw [augCost_def]
        linarith
      exact eq_div_of_mul_eq hCj (by linear_combination hC_eq)
    have hsum_clear : ∑ j : G, interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) =
        d_r := (@clearingPrice_iff G _ hne br hbrne d_r beta_r _).mpr rfl
    have hlam_eq : clearingPrice br d_r beta_r = augPrice c g_d br d_r := by
      simp_rw [hgr_eq, sub_div, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum,
        ← invAugCostSum_def] at hsum_clear
      have hS : invAugCostSum br c ≠ 0 := (invAugCostSum_pos hbr hc hG).ne'
      rw [augPrice_def]
      simp_rw [← div_eq_mul_inv] at hsum_clear ⊢
      field_simp at hsum_clear ⊢
      linarith
    intro j
    have hj := hgr_eq j
    rw [hlam_eq, ← augDispatch_def, interceptDispatch_def] at hj
    linarith
  · intro hbeta j y
    have hclear : clearingPrice br d_r beta_r = augPrice c g_d br d_r := by
      refine ((@clearingPrice_iff G _ hne br hbrne d_r beta_r (augPrice c g_d br d_r)).mp ?_).symm
      have hterm : ∀ k : G, interceptDispatch br (augPrice c g_d br d_r) (beta_r k) =
          augDispatch c g_d br d_r k := fun k ↦ by
        rw [interceptDispatch_def, hbeta k]; ring
      simp_rw [hterm]
      exact sum_augDispatch g_d hc hbr hG d_r
    have hgr_eq : interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) =
        augDispatch c g_d br d_r j := by
      rw [hclear, interceptDispatch_def, hbeta j]; ring
    have hL0 : 1 / (br * (Fintype.card G : ℝ)) *
        (interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) -
          clearingPrice br d_r beta_r * br * ((Fintype.card G : ℝ) - 1) +
          c j * (g_d j + interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j)) *
            br * ((Fintype.card G : ℝ) - 1)) = 0 := by
      rw [hclear]
      have hkkt := aug_kkt_stationarity g_d hc hbr hG d_r j
      have hgr_eq' : interceptDispatch br (augPrice c g_d br d_r) (beta_r j) =
          augDispatch c g_d br d_r j := by
        rw [interceptDispatch_def, hbeta j]; ring
      rw [hgr_eq']
      have hinner : augDispatch c g_d br d_r j -
          augPrice c g_d br d_r * br * ((Fintype.card G : ℝ) - 1) +
          c j * (g_d j + augDispatch c g_d br d_r j) * br * ((Fintype.card G : ℝ) - 1) = 0 := by
        field_simp at hkkt ⊢
        linarith
      rw [hinner, mul_zero]
    have hdiff := (hfoc_expand j beta_r).2 (y - beta_r j)
    rw [add_sub_cancel] at hdiff
    have hQnn : 0 ≤ (((Fintype.card G : ℝ) - 1) / (br * (Fintype.card G : ℝ) ^ 2) +
        (c j / 2) * (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) ^ 2) *
        (y - beta_r j) ^ 2 := by
      have h1 : 0 ≤ ((Fintype.card G : ℝ) - 1) / (br * (Fintype.card G : ℝ) ^ 2) :=
        div_nonneg hG1.le (mul_nonneg hbr.le (sq_nonneg _))
      have h2 : 0 ≤ (c j / 2) * (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) ^ 2 :=
        mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      exact mul_nonneg (add_nonneg h1 h2) (sq_nonneg _)
    rw [hL0, zero_mul, zero_sub] at hdiff
    linarith

/-- Existence and uniqueness of the real-time subgame Nash equilibrium. -/
theorem existsUnique_isRealTimeSubgameNash [DecidableEq G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (g_d : G → ℝ) {br : ℝ} (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ) :
    ∃! beta_r : G → ℝ, IsRealTimeSubgameNash c g_d br d_r beta_r := by
  refine ⟨fun j ↦ br * augPrice c g_d br d_r - augDispatch c g_d br d_r j, ?_, ?_⟩
  · exact (isRealTimeSubgameNash_iff hc g_d hbr hG d_r _).mpr fun _ ↦ rfl
  · intro b hb
    exact funext ((isRealTimeSubgameNash_iff hc g_d hbr hG d_r b).mp hb)

/-- Exact quadratic excess identity for `augObjective` relative to `augDispatch` over feasible
real-time dispatches $\sum_j g_j^r = d^r$. -/
theorem augObjective_sub_optimal {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ}
    (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ) {g_r : G → ℝ}
    (hg : ∑ j : G, g_r j = d_r) :
    augObjective c g_d g_r br - augObjective c g_d (augDispatch c g_d br d_r) br =
      ∑ j : G, (augCost br (Fintype.card G) (c j) / 2) *
        (g_r j - augDispatch c g_d br d_r j) ^ 2 := by
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card G : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  have hG1ne : (Fintype.card G : ℝ) - 1 ≠ 0 := hG1.ne'
  have hbrne : br ≠ 0 := hbr.ne'
  have hterm : ∀ j : G,
      (augCost br (Fintype.card G) (c j) / 2) * (g_r j - augDispatch c g_d br d_r j) ^ 2 =
        ((1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (g_r j) ^ 2 +
          (c j / 2) * (g_d j + g_r j) ^ 2) -
        ((1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (augDispatch c g_d br d_r j) ^ 2 +
          (c j / 2) * (g_d j + augDispatch c g_d br d_r j) ^ 2) -
        augPrice c g_d br d_r * (g_r j - augDispatch c g_d br d_r j) := fun j ↦ by
    have hstat := augCost_mul_augDispatch g_d hc hbr hG d_r j
    rw [augCost_def] at hstat ⊢
    field_simp
    have hlin : (1 + c j * (br * ((Fintype.card G : ℝ) - 1))) * augDispatch c g_d br d_r j =
        (br * ((Fintype.card G : ℝ) - 1)) * (augPrice c g_d br d_r - c j * g_d j) := by
      field_simp at hstat
      linarith
    have hrhs : (2 * (1 + c j * (br * ((Fintype.card G : ℝ) - 1))) *
        (g_r j - augDispatch c g_d br d_r j) ^ 2 / 2 -
        (g_r j ^ 2 + c j * (br * ((Fintype.card G : ℝ) - 1)) * (g_d j + g_r j) ^ 2 -
          (augDispatch c g_d br d_r j ^ 2 +
            c j * (br * ((Fintype.card G : ℝ) - 1)) * (g_d j + augDispatch c g_d br d_r j) ^ 2) -
          2 * br * ((Fintype.card G : ℝ) - 1) * augPrice c g_d br d_r *
            (g_r j - augDispatch c g_d br d_r j))) = 0 := by
      linear_combination -2 * (g_r j - augDispatch c g_d br d_r j) * hlin
    linarith [hrhs]
  have hzero : ∑ j : G, (g_r j - augDispatch c g_d br d_r j) = 0 := by
    rw [Finset.sum_sub_distrib, hg, sum_augDispatch g_d hc hbr hG d_r, sub_self]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero,
    ← augObjective_def]

/-- Global optimality of `augDispatch` for the augmented convex dispatch problem
(`\eqref{augmented_dispatch}`). -/
theorem augDispatch_isMinOn {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d_r : ℝ) :
    IsMinOn (fun g_r ↦ augObjective c g_d g_r br) {g_r : G → ℝ | ∑ j : G, g_r j = d_r}
      (augDispatch c g_d br d_r) := by
  intro g_r hg
  change augObjective c g_d (augDispatch c g_d br d_r) br ≤ augObjective c g_d g_r br
  have hdiff := augObjective_sub_optimal g_d hc hbr hG d_r hg
  have hnn : 0 ≤ ∑ j : G, (augCost br (Fintype.card G) (c j) / 2) *
      (g_r j - augDispatch c g_d br d_r j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (half_pos (augCost_pos hbr hG (hc j))).le (sq_nonneg _)
  linarith

/-- Uniqueness of the global minimizer of `augObjective` on the real-time balance set. -/
theorem augDispatch_eq_of_isMinOn {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j) {br : ℝ}
    (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ) {g_r : G → ℝ}
    (hg : ∑ j : G, g_r j = d_r)
    (hmin : IsMinOn (fun h ↦ augObjective c g_d h br)
      {h : G → ℝ | ∑ j : G, h j = d_r} g_r) :
    g_r = augDispatch c g_d br d_r := by
  have hle : augObjective c g_d g_r br ≤ augObjective c g_d (augDispatch c g_d br d_r) br :=
    hmin (sum_augDispatch g_d hc hbr hG d_r)
  have hdiff := augObjective_sub_optimal g_d hc hbr hG d_r hg
  have hsum_nonpos : ∑ j : G, (augCost br (Fintype.card G) (c j) / 2) *
      (g_r j - augDispatch c g_d br d_r j) ^ 2 ≤ 0 := by linarith
  have hsum_eq0 : ∑ j : G, (augCost br (Fintype.card G) (c j) / 2) *
      (g_r j - augDispatch c g_d br d_r j) ^ 2 = 0 :=
    le_antisymm hsum_nonpos
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (half_pos (augCost_pos hbr hG (hc j))).le (sq_nonneg _))
  have hzero : ∀ j ∈ (Finset.univ : Finset G),
      (augCost br (Fintype.card G) (c j) / 2) * (g_r j - augDispatch c g_d br d_r j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (half_pos (augCost_pos hbr hG (hc j))).le (sq_nonneg _)).mp hsum_eq0
  ext j
  rcases mul_eq_zero.mp (hzero j (Finset.mem_univ j)) with hC | hsq
  · exact absurd hC (half_pos (augCost_pos hbr hG (hc j))).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private noncomputable def augCoordProj (j : G) : StrongDual ℝ (EuclideanSpace ℝ G) :=
  EuclideanSpace.proj (𝕜 := ℝ) j

omit [Fintype G] in
private lemma augCoordProj_apply (j : G) (v : EuclideanSpace ℝ G) : augCoordProj j v = v j := rfl

private lemma fderiv_augObjective (c g_d : G → ℝ) (br : ℝ) (x : EuclideanSpace ℝ G) :
    fderiv ℝ (fun y : EuclideanSpace ℝ G ↦ augObjective c g_d y.ofLp br) x =
      ∑ j : G, ((1 / (br * ((Fintype.card G : ℝ) - 1)) + c j) * x j + c j * g_d j) •
        augCoordProj j := by
  have hterm : ∀ j : G,
      HasFDerivAt (fun y : EuclideanSpace ℝ G ↦
          (1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (y j) ^ 2 +
            (c j / 2) * (g_d j + y j) ^ 2)
        (((1 / (br * ((Fintype.card G : ℝ) - 1)) + c j) * x j + c j * g_d j) •
          augCoordProj j) x := fun j ↦ by
    have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (y j) ^ 2)
        ((2 * x j) • augCoordProj j) x := by
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (augCoordProj j y) ^ 2)
          ((2 • (augCoordProj j x) ^ (2 - 1)) • augCoordProj j) x :=
        (augCoordProj j).hasFDerivAt.pow 2
      change HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (y j) ^ 2) _ x at hp
      have hlin : ((2 • (augCoordProj j x) ^ (2 - 1)) • augCoordProj j) =
          ((2 * x j) • augCoordProj j) := by
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, augCoordProj_apply]
        norm_num
      exact hlin ▸ hp
    have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ g_d j + y j) (augCoordProj j) x :=
      (augCoordProj j).hasFDerivAt.const_add (g_d j)
    have hsq2 : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (g_d j + y j) ^ 2)
        ((2 * (g_d j + x j)) • augCoordProj j) x := by
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (g_d j + y j) ^ 2)
          ((2 • (g_d j + x j) ^ (2 - 1)) • augCoordProj j) x :=
        hadd.pow 2
      have hlin : ((2 • (g_d j + x j) ^ (2 - 1)) • augCoordProj j) =
          ((2 * (g_d j + x j)) • augCoordProj j) := by
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, augCoordProj_apply]
        norm_num
      exact hlin ▸ hp
    have hsum := (hsq1.const_mul (1 / (2 * br * ((Fintype.card G : ℝ) - 1)))).add
      (hsq2.const_mul (c j / 2))
    have hcomb : (1 / (2 * br * ((Fintype.card G : ℝ) - 1))) • ((2 * x j) • augCoordProj j) +
        (c j / 2) • ((2 * (g_d j + x j)) • augCoordProj j) =
        ((1 / (br * ((Fintype.card G : ℝ) - 1)) + c j) * x j + c j * g_d j) •
          augCoordProj j := by
      have hcoef : (1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (2 * x j) +
          (c j / 2) * (2 * (g_d j + x j)) =
          (1 / (br * ((Fintype.card G : ℝ) - 1)) + c j) * x j + c j * g_d j := by
        have h1 : (1 / (2 * br * ((Fintype.card G : ℝ) - 1))) * (2 * x j) =
            (1 / (br * ((Fintype.card G : ℝ) - 1))) * x j := by
          by_cases h0 : br * ((Fintype.card G : ℝ) - 1) = 0
          · rw [show 2 * br * ((Fintype.card G : ℝ) - 1) = 2 * (br * ((Fintype.card G : ℝ) - 1))
              by ring, h0, mul_zero, div_zero, zero_mul, zero_mul]
          · field_simp
        rw [h1]
        ring
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, augCoordProj_apply]
      calc
        1 / (2 * br * (↑(Fintype.card G) - 1)) * (2 * x.ofLp j * v.ofLp j) +
            c j / 2 * (2 * (g_d j + x.ofLp j) * v.ofLp j)
          = ((1 / (2 * br * (↑(Fintype.card G) - 1))) * (2 * x.ofLp j) +
              (c j / 2) * (2 * (g_d j + x.ofLp j))) * v.ofLp j := by ring
        _ = ((1 / (br * (↑(Fintype.card G) - 1)) + c j) * x.ofLp j + c j * g_d j) * v.ofLp j := by
              rw [hcoef]
    exact hcomb ▸ hsum
  exact (HasFDerivAt.fun_sum fun j _ ↦ hterm j).fderiv

/-- KKT primal-dual characterization of `augProgram`:
`(x, μ)` is a KKT point iff `x.ofLp = augDispatch c g_d br d_r` and
`μ () = augPrice c g_d br d_r`. -/
theorem augDispatch_isKKTPoint_iff {c : G → ℝ} (g_d : G → ℝ) (hc : ∀ j, 0 < c j)
    {br : ℝ} (hbr : 0 < br) (hG : 1 < Fintype.card G) (d_r : ℝ)
    (x : EuclideanSpace ℝ G) (μ : Unit → ℝ) (lam : Empty → ℝ) :
    (augProgram c g_d br d_r).IsKKTPoint x μ lam ↔
      x.ofLp = augDispatch c g_d br d_r ∧ μ () = augPrice c g_d br d_r := by
  classical
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff]
  simp only [augProgram_def, isEmptyElim, and_true, forall_const,
    IsEmpty.forall_iff, true_and, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hfc : fderiv ℝ (fun y : EuclideanSpace ℝ G ↦ (∑ j : G, y j) - d_r) x =
      ∑ j : G, augCoordProj j :=
    ((HasFDerivAt.fun_sum fun j _ ↦ (augCoordProj j).hasFDerivAt).sub_const d_r).fderiv
  rw [fderiv_augObjective, hfc]
  have hstat_iff :
      (∑ j : G, ((1 / (br * ((Fintype.card G : ℝ) - 1)) + c j) * x j + c j * g_d j) •
          augCoordProj j) -
        μ PUnit.unit • (∑ j : G, augCoordProj j) = 0 ↔
        ∀ j : G, augCost br (Fintype.card G) (c j) * x j + c j * g_d j = μ () := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    constructor
    · intro h j
      let ej : EuclideanSpace ℝ G := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hv := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ G) ↦ L ej) h
      simp only [zero_apply, sum_apply, sub_apply, smul_apply, smul_eq_mul,
        augCoordProj_apply] at hv
      have hsingle : ∀ k : G, ej k = if k = j then 1 else 0 := fun k ↦ by
        simp only [ej, Pi.single_apply]
      simp_rw [hsingle, mul_ite, mul_one, mul_zero] at hv
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [hkj])
        (fun hju ↦ absurd (Finset.mem_univ j) hju)] at hv
      simp only [↓reduceIte, augCost_def] at hv ⊢
      exact sub_eq_zero.mp hv
    · intro h
      ext v
      simp only [zero_apply, sum_apply, sub_apply, smul_apply, smul_eq_mul, augCoordProj_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj := h j
        rw [augCost_def] at hj
        rw [hj]; ring
  rw [hstat_iff, sub_eq_zero]
  constructor
  · rintro ⟨hsum, hstation⟩
    have hx_eq : ∀ j : G, x j = (μ () - c j * g_d j) / augCost br (Fintype.card G) (c j) := by
      intro j
      have hCj : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
      have hj := hstation j
      field_simp at hj ⊢
      linarith
    have hμ : μ () = augPrice c g_d br d_r := by
      have hsum' : ∑ j : G, (μ () - c j * g_d j) / augCost br (Fintype.card G) (c j) = d_r := by
        simpa only [hx_eq] using hsum
      simp_rw [sub_div, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum,
        ← invAugCostSum_def] at hsum'
      have hS : invAugCostSum br c ≠ 0 := (invAugCostSum_pos hbr hc hG).ne'
      rw [augPrice_def]
      simp_rw [← div_eq_mul_inv] at hsum' ⊢
      field_simp at hsum' ⊢
      linarith
    refine ⟨?_, hμ⟩
    ext j
    rw [hx_eq j, hμ, augDispatch_def]
  · rintro ⟨hx, hμ⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · have hsum := sum_augDispatch g_d hc hbr hG d_r
      simpa only [← hx] using hsum
    · have hj := congr_fun hx j
      change x.ofLp j = augDispatch c g_d br d_r j at hj
      rw [hj, hμ]
      exact augCost_mul_augDispatch g_d hc hbr hG d_r j

/-- Monopolist nonexistence: when $|\mathcal{G}| = 1$ and $d^r \ne 0$, no
real-time subgame Nash equilibrium exists because the single generator can profitably shift its
intercept bid $\beta_j^r$. (At $d^r = 0$, $g_j^r \equiv 0$, so profit is constant and clearing
prices remain arbitrary.) -/
theorem not_exists_isRealTimeSubgameNash_card_one [DecidableEq G] (c g_d : G → ℝ) {br : ℝ}
    (hbr : 0 < br) (hG : Fintype.card G = 1) {d_r : ℝ} (hd_r : d_r ≠ 0) :
    ¬ ∃ beta_r : G → ℝ, IsRealTimeSubgameNash c g_d br d_r beta_r := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := hne
  rintro ⟨beta_r, hne_eq⟩
  have huniq : ∀ k : G, k = j := fun k ↦
    (Fintype.card_le_one_iff_subsingleton.mp hG.le).elim k j
  have hsum_upd : ∀ δ : ℝ, ∑ k : G, Function.update beta_r j (beta_r j + δ) k = beta_r j + δ :=
    fun δ ↦ by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ absurd (huniq k) hkj)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Function.update_self]
  have hsum_self : ∑ k : G, beta_r k = beta_r j := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ absurd (huniq k) hkj)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  have hbrne : br ≠ 0 := hbr.ne'
  have hclear_self : clearingPrice br d_r beta_r = (d_r + beta_r j) / br := by
    rw [clearingPrice_def, hsum_self, hG, Nat.cast_one, mul_one]
  have hclear_upd : ∀ δ : ℝ,
      clearingPrice br d_r (Function.update beta_r j (beta_r j + δ)) =
        (d_r + (beta_r j + δ)) / br := fun δ ↦ by
    rw [clearingPrice_def, hsum_upd δ, hG, Nat.cast_one, mul_one]
  have hdisp_self : interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j) = d_r := by
    rw [interceptDispatch_def, hclear_self]
    field_simp
    ring
  have hdisp_upd : ∀ δ : ℝ,
      interceptDispatch br (clearingPrice br d_r (Function.update beta_r j (beta_r j + δ)))
        (Function.update beta_r j (beta_r j + δ) j) = d_r := fun δ ↦ by
    rw [interceptDispatch_def, Function.update_self, hclear_upd δ]
    field_simp
    ring
  have hdev : ∀ δ : ℝ,
      rtSubgameUtility c g_d br 0 d_r j (Function.update beta_r j (beta_r j + δ)) -
        rtSubgameUtility c g_d br 0 d_r j beta_r = (d_r / br) * δ := fun δ ↦ by
    simp only [rtSubgameUtility_def, generatorProfit_def]
    rw [hdisp_upd δ, hdisp_self, hclear_upd δ, hclear_self]
    field_simp
    ring
  rcases lt_or_gt_of_ne hd_r with hneg | hpos
  · have hle := hne_eq j (beta_r j - 1)
    have hd := hdev (-1)
    rw [show beta_r j + -1 = beta_r j - 1 from by ring] at hd
    have hpos2 : 0 < (d_r / br) * (-1) :=
      mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hneg hbr) (by norm_num)
    linarith
  · have hle := hne_eq j (beta_r j + 1)
    have hd := hdev 1
    have hpos2 : 0 < (d_r / br) * 1 := mul_pos (div_pos hpos hbr) one_pos
    linarith

end RealTimeSubgame

end Papers.arxiv_2308_05570
