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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slope Function Bidding in a Standard Two-Stage Market (Section 6, Part I)

This module formalizes the slope function (linear supply function) bidding mechanism in Section
6 of *Intercept Function and Quantity Bidding in Two-stage Electricity
Market with Market Power Mitigation* (`arXiv:2308.05570`), developing:

1. **Competitive equilibrium**:
   `IsSlopeCompetitiveEquilibrium`, full characterization (`isSlopeCompetitiveEquilibrium_iff`),
   unconditional existence (`exists_isSlopeCompetitiveEquilibrium`), and social-planner
   efficiency alignment (`slopeCompetitiveEquilibrium_socialPlanner_alignment`, Theorem 8).
2. **Real-time slope subgame Nash equilibrium**: `IsSlopeRTSubgameNash`, complete best-response
   share characterization (`isSlopeRTSubgameNash_iff`), uniqueness of the Stage-2 equilibrium
   (`slopeRTSubgameNash_unique`), and closed-form symmetric equilibrium
   (`slopeRTSubgameNash_symmetric`) whenever $|\mathcal{G}| \ge 3$, $d^r > 0$, $c_j > 0$, and
   $g_j^d \ge 0$.
3. **Two-stage slope Nash predicates and Theorem 9 profile**: `IsSlopeSimultaneousNash`,
   `slopeTwoStageUtility`, `IsSlopeSequentialNash`, and the claimed equilibrium quantities
   `slopeNashClaimedBetaD`, `slopeNashClaimedBetaR`, `slopeNashClaimedLoadDA`,
   `slopeNashClaimedPriceDA`, and `slopeNashClaimedPriceRT`
   (`\eqref{strat_eqbm_wout_mpm_slope_eq}`).
   Counterexamples and general nonexistence of symmetric interior sequential slope equilibria are
   proved in `Papers.arxiv_2308_05570.SlopeImpossibility` and `SlopeComparison`.

## Source correspondence

Anchored to `main.tex` (Section 6):
- Lines 702–718: Theorem 8.
- Lines 719–725: Theorem 9 definitions and claimed profile
  `\eqref{strat_eqbm_wout_mpm_slope_eq.a}`–`\eqref{strat_eqbm_wout_mpm_slope_eq.c}`.

## Formalization Notes

See `Papers.arxiv_2308_05570.SlopeImpossibility` and `SlopeComparison` for the formal
counterexamples and general impossibility proof for `Theorem \ref{strat_eqbm_wout_mpm_slope}`.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset
open scoped BigOperators

section SlopeMechanism

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Slope supply function dispatch $g_j^v = \hat{b}_j^v \lambda^v$ (`main.tex:704`). -/
def slopeDispatch (bhat lam : ℝ) : ℝ := bhat * lam

/-- Definitional unfolding of `slopeDispatch`. -/
theorem slopeDispatch_def (bhat lam : ℝ) : slopeDispatch bhat lam = bhat * lam := rfl

/-- Stage clearing price under slope function bidding
$\lambda^v = \frac{d^v}{\sum_{j \in \mathcal{G}} \hat{b}_j^v}$ arising from
$\sum_j \hat{b}_j^v \lambda^v = d^v$. -/
noncomputable def slopeClearingPrice (totalDem : ℝ) (bhat : G → ℝ) : ℝ :=
  totalDem / ∑ j : G, bhat j

/-- Definitional unfolding of `slopeClearingPrice`. -/
theorem slopeClearingPrice_def (totalDem : ℝ) (bhat : G → ℝ) :
    slopeClearingPrice totalDem bhat = totalDem / ∑ j : G, bhat j := rfl

/-- Clearing-price equivalence under slope bidding when aggregate slope is nonzero. -/
theorem slopeClearingPrice_iff {totalDem : ℝ} {bhat : G → ℝ} (hB : ∑ j : G, bhat j ≠ 0)
    (lam : ℝ) :
    ∑ j : G, slopeDispatch (bhat j) lam = totalDem ↔ lam = slopeClearingPrice totalDem bhat := by
  simp only [slopeDispatch_def, slopeClearingPrice_def, ← Finset.sum_mul]
  constructor
  · intro h
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact h)
  · intro h
    rw [h, mul_div_cancel₀ _ hB]

/-- Competitive equilibrium predicate for a standard two-stage slope-bidding market: nonnegative
slope bids $\hat{b}_j^d, \hat{b}_j^r \ge 0$
maximize generator profit at fixed prices $(\lambda^d, \lambda^r)$, load allocations minimize
payment, and both stages clear. -/
def IsSlopeCompetitiveEquilibrium (c : G → ℝ) (d : L → ℝ) (bhat_d bhat_r : G → ℝ)
    (d_d : L → ℝ) (lam_d lam_r : ℝ) : Prop :=
  (∀ j : G, 0 ≤ bhat_d j ∧ 0 ≤ bhat_r j) ∧
    (∀ j : G, IsMaxOn (fun p : ℝ × ℝ ↦
        generatorProfit (c j) (slopeDispatch p.1 lam_d) (slopeDispatch p.2 lam_r) lam_d lam_r)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (bhat_d j, bhat_r j)) ∧
    (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
    (∑ j : G, slopeDispatch (bhat_d j) lam_d = ∑ l : L, d_d l) ∧
    (∑ j : G, slopeDispatch (bhat_r j) lam_r = ∑ l : L, (d l - d_d l))

/-- Definitional unfolding of `IsSlopeCompetitiveEquilibrium`. -/
theorem isSlopeCompetitiveEquilibrium_def (c : G → ℝ) (d : L → ℝ) (bhat_d bhat_r : G → ℝ)
    (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsSlopeCompetitiveEquilibrium c d bhat_d bhat_r d_d lam_d lam_r =
      ((∀ j : G, 0 ≤ bhat_d j ∧ 0 ≤ bhat_r j) ∧
        (∀ j : G, IsMaxOn (fun p : ℝ × ℝ ↦
            generatorProfit (c j) (slopeDispatch p.1 lam_d) (slopeDispatch p.2 lam_r)
              lam_d lam_r)
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (bhat_d j, bhat_r j)) ∧
        (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
        (∑ j : G, slopeDispatch (bhat_d j) lam_d = ∑ l : L, d_d l) ∧
        (∑ j : G, slopeDispatch (bhat_r j) lam_r = ∑ l : L, (d l - d_d l))) := rfl

omit [Fintype L] in
private lemma slope_ce_equal_prices [Nonempty L] {d : L → ℝ} {d_d : L → ℝ} {lam_d lam_r : ℝ}
    (hload : ∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) :
    lam_d = lam_r := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have hl_plus := hload l₀ (Set.mem_univ (d_d l₀ + 1))
  have hl_minus := hload l₀ (Set.mem_univ (d_d l₀ - 1))
  change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
      loadPayment (d l₀) (d_d l₀ + 1) lam_d lam_r at hl_plus
  change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
      loadPayment (d l₀) (d_d l₀ - 1) lam_d lam_r at hl_minus
  simp only [loadPayment_def] at hl_plus hl_minus
  linarith

omit [Fintype G] in
private lemma slope_ce_sum_eq_invCost {c : G → ℝ} (hc : ∀ j, 0 < c j)
    {bhat_d bhat_r : G → ℝ} {lam_d lam_r : ℝ} (hlam : lam_d = lam_r) (hlam0 : lam_r ≠ 0)
    (hgen : ∀ j : G, IsMaxOn (fun p : ℝ × ℝ ↦
        generatorProfit (c j) (slopeDispatch p.1 lam_d) (slopeDispatch p.2 lam_r) lam_d lam_r)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (bhat_d j, bhat_r j)) :
    ∀ j : G, bhat_d j + bhat_r j = (c j)⁻¹ := fun j ↦ by
  have hcj : c j ≠ 0 := (hc j).ne'
  let gstar := (c j)⁻¹ * lam_r
  have hp_mem : ((c j)⁻¹, (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    ⟨(inv_pos.mpr (hc j)).le, le_rfl⟩
  have hquad : ∀ p : ℝ × ℝ,
      generatorProfit (c j) (slopeDispatch p.1 lam_d) (slopeDispatch p.2 lam_r) lam_d lam_r =
        lam_r ^ 2 / (2 * c j) -
          (c j / 2) * (slopeDispatch p.1 lam_d + slopeDispatch p.2 lam_r - gstar) ^ 2 := fun p ↦ by
    simp only [generatorProfit_def, slopeDispatch_def, hlam, gstar]
    field_simp
    ring
  have hopt := hgen j hp_mem
  change generatorProfit (c j) _ _ lam_d lam_r ≤ generatorProfit (c j) _ _ lam_d lam_r at hopt
  rw [hquad ((c j)⁻¹, 0), hquad (bhat_d j, bhat_r j)] at hopt
  have hpeak : slopeDispatch (c j)⁻¹ lam_d + slopeDispatch 0 lam_r - gstar = 0 := by
    simp only [slopeDispatch_def, gstar, hlam]
    ring
  rw [hpeak, zero_pow two_ne_zero, mul_zero, sub_zero] at hopt
  have hsq_le : (c j / 2) * (slopeDispatch (bhat_d j) lam_d +
      slopeDispatch (bhat_r j) lam_r - gstar) ^ 2 ≤ 0 := by linarith
  have hsq_ge : 0 ≤ (c j / 2) * (slopeDispatch (bhat_d j) lam_d +
      slopeDispatch (bhat_r j) lam_r - gstar) ^ 2 :=
    mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
  have hsq0 := le_antisymm hsq_le hsq_ge
  have hlin : slopeDispatch (bhat_d j) lam_d + slopeDispatch (bhat_r j) lam_r = gstar := by
    rcases mul_eq_zero.mp hsq0 with hc0 | hsq
    · exact absurd hc0 (half_pos (hc j)).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  simp only [slopeDispatch_def, gstar, hlam] at hlin
  have hmul : (bhat_d j + bhat_r j) * lam_r = (c j)⁻¹ * lam_r := by linarith
  exact mul_right_cancel₀ hlam0 hmul

/-- Complete characterization of competitive equilibria under slope bidding (Theorem 8,
Proposition 1 of `pyou_discovery`) when aggregate demand
`totalDemand d ≠ 0`. -/
theorem isSlopeCompetitiveEquilibrium_iff [Nonempty G] [Nonempty L] {c : G → ℝ}
    (hc : ∀ j, 0 < c j) {d : L → ℝ} (hd : totalDemand d ≠ 0) (bhat_d bhat_r : G → ℝ)
    (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsSlopeCompetitiveEquilibrium c d bhat_d bhat_r d_d lam_d lam_r ↔
      lam_d = socialPlannerPrice c d ∧ lam_r = socialPlannerPrice c d ∧
        (∀ j : G, bhat_d j + bhat_r j = (c j)⁻¹ ∧ 0 ≤ bhat_d j ∧ 0 ≤ bhat_r j) ∧
        (∑ j : G, slopeDispatch (bhat_d j) lam_d = ∑ l : L, d_d l) ∧
        (∑ j : G, slopeDispatch (bhat_r j) lam_r = ∑ l : L, (d l - d_d l)) := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  rw [isSlopeCompetitiveEquilibrium_def]
  constructor
  · rintro ⟨hnn, hgen, hload, hcd, hcr⟩
    have hlam : lam_d = lam_r := slope_ce_equal_prices hload
    have hlam0 : lam_r ≠ 0 := by
      intro h0
      have hd0 : lam_d = 0 := hlam.trans h0
      simp only [slopeDispatch_def, hd0, h0, mul_zero, Finset.sum_const_zero] at hcd hcr
      have htot : totalDemand d = 0 := by
        rw [totalDemand_def]
        calc
          ∑ l : L, d l = ∑ l : L, d_d l + ∑ l : L, (d l - d_d l) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = 0 + 0 := by rw [← hcd, ← hcr]
          _ = 0 := by ring
      exact hd htot
    have hsum_b := slope_ce_sum_eq_invCost hc hlam hlam0 hgen
    have hlam_r : lam_r = socialPlannerPrice c d := by
      have hsum_clear := congrArg₂ (· + ·) hcd hcr
      have hsum_lhs : ∑ j : G, slopeDispatch (bhat_d j) lam_d +
          ∑ j : G, slopeDispatch (bhat_r j) lam_r =
            ∑ j : G, (c j)⁻¹ * lam_r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [slopeDispatch_def, hlam]
        calc
          bhat_d j * lam_r + bhat_r j * lam_r = (bhat_d j + bhat_r j) * lam_r := by ring
          _ = (c j)⁻¹ * lam_r := by rw [hsum_b j]
      have hsum_rhs : ∑ l : L, d_d l + ∑ l : L, (d l - d_d l) = totalDemand d := by
        rw [← Finset.sum_add_distrib, totalDemand_def]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum_lhs, hsum_rhs, ← Finset.sum_mul, ← invCostSum_def] at hsum_clear
      rw [socialPlannerPrice_def]
      exact eq_div_of_mul_eq hS (by rw [mul_comm]; exact hsum_clear)
    refine ⟨hlam.trans hlam_r, hlam_r, fun j ↦ ⟨hsum_b j, (hnn j).1, (hnn j).2⟩, hcd, hcr⟩
  · rintro ⟨rfl, rfl, hsum_b, hcd, hcr⟩
    refine ⟨fun j ↦ ⟨(hsum_b j).2.1, (hsum_b j).2.2⟩, fun j p _ ↦ ?_, fun l x _ ↦ ?_, hcd, hcr⟩
    · change generatorProfit (c j) (slopeDispatch p.1 (socialPlannerPrice c d))
          (slopeDispatch p.2 (socialPlannerPrice c d))
          (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        generatorProfit (c j) (slopeDispatch (bhat_d j) (socialPlannerPrice c d))
          (slopeDispatch (bhat_r j) (socialPlannerPrice c d))
          (socialPlannerPrice c d) (socialPlannerPrice c d)
      have hcj : c j ≠ 0 := (hc j).ne'
      have hdiff : ∀ p1 p2 : ℝ,
          generatorProfit (c j) (slopeDispatch p1 (socialPlannerPrice c d))
              (slopeDispatch p2 (socialPlannerPrice c d))
              (socialPlannerPrice c d) (socialPlannerPrice c d) =
            (socialPlannerPrice c d) ^ 2 / (2 * c j) -
              (c j / 2) * (slopeDispatch p1 (socialPlannerPrice c d) +
                slopeDispatch p2 (socialPlannerPrice c d) -
                (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := fun p1 p2 ↦ by
        simp only [generatorProfit_def, slopeDispatch_def]
        field_simp
        ring
      have hstar : slopeDispatch (bhat_d j) (socialPlannerPrice c d) +
          slopeDispatch (bhat_r j) (socialPlannerPrice c d) -
          (c j)⁻¹ * socialPlannerPrice c d = 0 := by
        simp only [slopeDispatch_def]
        calc
          bhat_d j * socialPlannerPrice c d + bhat_r j * socialPlannerPrice c d -
              (c j)⁻¹ * socialPlannerPrice c d
            = (bhat_d j + bhat_r j - (c j)⁻¹) * socialPlannerPrice c d := by ring
          _ = 0 := by rw [(hsum_b j).1]; ring
      rw [hdiff p.1 p.2, hdiff (bhat_d j) (bhat_r j), hstar, zero_pow two_ne_zero, mul_zero,
        sub_zero]
      have hnn : 0 ≤ (c j / 2) * (slopeDispatch p.1 (socialPlannerPrice c d) +
          slopeDispatch p.2 (socialPlannerPrice c d) -
          (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      linarith
    · change loadPayment (d l) (d_d l) (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        loadPayment (d l) x (socialPlannerPrice c d) (socialPlannerPrice c d)
      simp only [loadPayment_def]
      linarith

/-- Unconditional existence of a competitive equilibrium under slope bidding, valid for all `d :
L → ℝ`. -/
theorem exists_isSlopeCompetitiveEquilibrium [Nonempty G] {c : G → ℝ}
    (hc : ∀ j, 0 < c j) (d : L → ℝ) :
    ∃ bhat_d bhat_r d_d lam_d lam_r,
      IsSlopeCompetitiveEquilibrium c d bhat_d bhat_r d_d lam_d lam_r := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  let bhat_d : G → ℝ := fun j ↦ (c j)⁻¹
  let bhat_r : G → ℝ := fun _ ↦ 0
  let d_d : L → ℝ := d
  let lam := socialPlannerPrice c d
  refine ⟨bhat_d, bhat_r, d_d, lam, lam, ?_⟩
  refine ⟨fun j ↦ ⟨(inv_pos.mpr (hc j)).le, le_rfl⟩, fun j p _ ↦ ?_, fun l x _ ↦ ?_, ?_, ?_⟩
  · change generatorProfit (c j) (slopeDispatch p.1 lam) (slopeDispatch p.2 lam) lam lam ≤
      generatorProfit (c j) (slopeDispatch (bhat_d j) lam) (slopeDispatch (bhat_r j) lam) lam lam
    have hcj : c j ≠ 0 := (hc j).ne'
    have hdiff : ∀ p1 p2 : ℝ,
        generatorProfit (c j) (slopeDispatch p1 lam) (slopeDispatch p2 lam) lam lam =
          lam ^ 2 / (2 * c j) -
            (c j / 2) * (slopeDispatch p1 lam + slopeDispatch p2 lam - (c j)⁻¹ * lam) ^ 2 :=
      fun p1 p2 ↦ by
        simp only [generatorProfit_def, slopeDispatch_def]
        field_simp
        ring
    have hstar : slopeDispatch (bhat_d j) lam + slopeDispatch (bhat_r j) lam - (c j)⁻¹ * lam =
        0 := by
      simp only [slopeDispatch_def, bhat_d, bhat_r]
      ring
    rw [hdiff p.1 p.2, hdiff (bhat_d j) (bhat_r j), hstar, zero_pow two_ne_zero, mul_zero,
      sub_zero]
    have hnn : 0 ≤ (c j / 2) * (slopeDispatch p.1 lam + slopeDispatch p.2 lam -
        (c j)⁻¹ * lam) ^ 2 := mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
    linarith
  · change loadPayment (d l) (d_d l) lam lam ≤ loadPayment (d l) x lam lam
    simp only [loadPayment_def]
    linarith
  · simp only [slopeDispatch_def, bhat_d, ← Finset.sum_mul, ← invCostSum_def, lam,
      socialPlannerPrice_def, d_d, totalDemand_def]
    field_simp
  · simp only [slopeDispatch_def, bhat_r, zero_mul, Finset.sum_const_zero, d_d, sub_self]

/-- Social-planner alignment of slope competitive equilibria (`main.tex:718`): at any slope
competitive equilibrium (for any demand `d : L → ℝ`), total dispatch equals
`socialPlannerDispatch c d`, prices equal `socialPlannerPrice c d`, and aggregate cost, profit,
and payment match the social planner optimum. -/
theorem slopeCompetitiveEquilibrium_socialPlanner_alignment [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) {d : L → ℝ} {bhat_d bhat_r : G → ℝ} {d_d : L → ℝ}
    {lam_d lam_r : ℝ} (heq : IsSlopeCompetitiveEquilibrium c d bhat_d bhat_r d_d lam_d lam_r) :
    (∀ j : G, slopeDispatch (bhat_d j) lam_d + slopeDispatch (bhat_r j) lam_r =
        socialPlannerDispatch c d j) ∧
      socialCost c (fun j ↦ slopeDispatch (bhat_d j) lam_d +
        slopeDispatch (bhat_r j) lam_r) = socialPlannerOptimalCost c d ∧
      aggregateProfit c (fun j ↦ slopeDispatch (bhat_d j) lam_d)
        (fun j ↦ slopeDispatch (bhat_r j) lam_r) lam_d lam_r =
        socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r = (totalDemand d) ^ 2 / invCostSum c := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  by_cases hd0 : totalDemand d = 0
  · rw [isSlopeCompetitiveEquilibrium_def] at heq
    rcases heq with ⟨-, hgen, hload, hcd, hcr⟩
    have hlam : lam_d = lam_r := slope_ce_equal_prices hload
    have hlam0 : lam_r = 0 := by
      by_contra hne
      have hsum_b := slope_ce_sum_eq_invCost hc hlam hne hgen
      have hsum_clear := congrArg₂ (· + ·) hcd hcr
      have hsum_lhs : ∑ j : G, slopeDispatch (bhat_d j) lam_d +
          ∑ j : G, slopeDispatch (bhat_r j) lam_r = invCostSum c * lam_r := by
        rw [← Finset.sum_add_distrib, invCostSum_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [slopeDispatch_def, hlam]
        calc
          bhat_d j * lam_r + bhat_r j * lam_r = (bhat_d j + bhat_r j) * lam_r := by ring
          _ = (c j)⁻¹ * lam_r := by rw [hsum_b j]
      have hsum_rhs : ∑ l : L, d_d l + ∑ l : L, (d l - d_d l) = totalDemand d := by
        rw [← Finset.sum_add_distrib, totalDemand_def]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum_lhs, hsum_rhs, hd0] at hsum_clear
      rcases mul_eq_zero.mp hsum_clear with hS0 | h0
      · exact hS hS0
      · exact hne h0
    have hd0' : lam_d = 0 := hlam.trans hlam0
    have hsp0 : ∀ j : G, socialPlannerDispatch c d j = 0 := fun j ↦ by
      rw [socialPlannerDispatch_def, hd0, mul_zero]
    have hopt0 : socialPlannerOptimalCost c d = 0 := by
      rw [socialPlannerOptimalCost_def, hd0]; ring
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
    · simp only [slopeDispatch_def, hd0', hlam0, mul_zero, add_zero, hsp0 j]
    · simp only [socialCost_def, slopeDispatch_def, hd0', hlam0, mul_zero, add_zero,
        zero_pow two_ne_zero, Finset.sum_const_zero, hopt0]
    · simp only [aggregateProfit_def, generatorProfit_def, slopeDispatch_def, hd0', hlam0,
        mul_zero, add_zero, zero_pow two_ne_zero, sub_self, Finset.sum_const_zero, hopt0]
    · simp only [aggregatePayment_def, loadPayment_def, hd0', hlam0, zero_mul, add_zero,
        Finset.sum_const_zero, hd0]
      ring
  · obtain ⟨rfl, rfl, hsum_b, -, -⟩ :=
      (isSlopeCompetitiveEquilibrium_iff hc hd0 _ _ _ _ _).mp heq
    have hg : ∀ j : G, slopeDispatch (bhat_d j) (socialPlannerPrice c d) +
        slopeDispatch (bhat_r j) (socialPlannerPrice c d) = socialPlannerDispatch c d j := by
      intro j
      simp only [slopeDispatch_def, socialPlannerDispatch_def, socialPlannerPrice_def]
      calc
        bhat_d j * (totalDemand d / invCostSum c) + bhat_r j * (totalDemand d / invCostSum c)
          = (bhat_d j + bhat_r j) * (totalDemand d / invCostSum c) := by ring
        _ = (c j)⁻¹ * (totalDemand d / invCostSum c) := by rw [(hsum_b j).1]
        _ = (c j)⁻¹ / invCostSum c * totalDemand d := by ring
    refine ⟨hg, ?_, ?_, ?_⟩
    · have hfun : (fun j : G ↦ slopeDispatch (bhat_d j) (socialPlannerPrice c d) +
          slopeDispatch (bhat_r j) (socialPlannerPrice c d)) = socialPlannerDispatch c d :=
        funext hg
      rw [hfun, socialCost_socialPlannerDispatch hc d]
    · simp only [aggregateProfit_def, generatorProfit_def]
      have hterm : ∀ j : G,
          socialPlannerPrice c d * slopeDispatch (bhat_r j) (socialPlannerPrice c d) +
            socialPlannerPrice c d * slopeDispatch (bhat_d j) (socialPlannerPrice c d) -
            c j / 2 * (slopeDispatch (bhat_d j) (socialPlannerPrice c d) +
              slopeDispatch (bhat_r j) (socialPlannerPrice c d)) ^ 2 =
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

end SlopeMechanism

/-! ### Real-Time Slope Subgame Equilibrium Characterization and Uniqueness -/

section SlopeRealTimeSubgame

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Real-time subgame Nash utility for strategic generator `j : G` under slope bidding
$\hat{b}^r : \mathcal{G} \to \mathbb{R}_{\ge 0}$, given day-ahead dispatches `g_d`, day-ahead
price `lam_d`, and residual real-time demand `d_r`. -/
noncomputable def slopeRTSubgameUtility (c g_d : G → ℝ) (lam_d d_r : ℝ)
    (j : G) (bhat_r : G → ℝ) : ℝ :=
  let lam_r := slopeClearingPrice d_r bhat_r
  generatorProfit (c j) (g_d j) (slopeDispatch (bhat_r j) lam_r) lam_d lam_r

/-- Definitional unfolding of `slopeRTSubgameUtility`. -/
theorem slopeRTSubgameUtility_def (c g_d : G → ℝ) (lam_d d_r : ℝ) (j : G) (bhat_r : G → ℝ) :
    slopeRTSubgameUtility c g_d lam_d d_r j bhat_r =
      generatorProfit (c j) (g_d j)
        (slopeDispatch (bhat_r j) (slopeClearingPrice d_r bhat_r))
        lam_d (slopeClearingPrice d_r bhat_r) := rfl

/-- Real-time subgame Nash equilibrium (`GameTheory.IsNashEquilibriumOn` on `Set.Ici (0 : ℝ)`)
among strategic generators submitting nonnegative slope bids with positive aggregate slope
$\sum_j \hat{b}_j^r > 0$. -/
def IsSlopeRTSubgameNash [DecidableEq G] (c g_d : G → ℝ) (d_r : ℝ)
    (bhat_r : G → ℝ) : Prop :=
  0 < ∑ j : G, bhat_r j ∧
    GameTheory.IsNashEquilibriumOn (fun _ : G ↦ Set.Ici (0 : ℝ))
      (slopeRTSubgameUtility c g_d 0 d_r) bhat_r

/-- Definitional unfolding of `IsSlopeRTSubgameNash`. -/
theorem isSlopeRTSubgameNash_def [DecidableEq G] (c g_d : G → ℝ) (d_r : ℝ) (bhat_r : G → ℝ) :
    IsSlopeRTSubgameNash c g_d d_r bhat_r =
      (0 < ∑ j : G, bhat_r j ∧
        GameTheory.IsNashEquilibriumOn (fun _ : G ↦ Set.Ici (0 : ℝ))
          (slopeRTSubgameUtility c g_d 0 d_r) bhat_r) := rfl

private lemma sum_erase_add_self [DecidableEq G] (b : G → ℝ) (j : G) :
    (∑ k ∈ Finset.univ.erase j, b k) + b j = ∑ k : G, b k := by
  rw [add_comm]
  exact Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)

private lemma sum_update_erase [DecidableEq G] (b : G → ℝ) (j : G) (z : ℝ) :
    ∑ k : G, Function.update b j z k = (∑ k ∈ Finset.univ.erase j, b k) + z := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update b j z) (Finset.mem_univ j),
    Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase j, Function.update b j z k =
      ∑ k ∈ Finset.univ.erase j, b k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  rw [hrest, add_comm]

private lemma slopeRTSubgameUtility_share_eq [DecidableEq G] {c g_d : G → ℝ} {d_r : ℝ}
    {b : G → ℝ} {j : G} (hBneg : 0 < ∑ k ∈ Finset.univ.erase j, b k) {z : ℝ} (hz : 0 ≤ z) :
    let Bneg := ∑ k ∈ Finset.univ.erase j, b k
    let u := z / (Bneg + z)
    slopeRTSubgameUtility c g_d 0 d_r j (Function.update b j z) =
      (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 := by
  intro Bneg u
  have hB : 0 < Bneg + z := by linarith
  have hBne : Bneg ≠ 0 := hBneg.ne'
  have hsum_ne : ∑ k : G, Function.update b j z k ≠ 0 := by
    rw [sum_update_erase]; exact hB.ne'
  have hsum_eq : ∑ k : G, Function.update b j z k = Bneg + z := sum_update_erase b j z
  simp only [slopeRTSubgameUtility_def, generatorProfit_def, slopeDispatch_def,
    slopeClearingPrice_def, Function.update_self, zero_mul, add_zero, hsum_eq, u]
  field_simp
  ring

private lemma slopeRTSubgame_quad_diff [DecidableEq G] {c g_d : G → ℝ} {d_r : ℝ}
    {b : G → ℝ} {j : G} (hBneg : 0 < ∑ k ∈ Finset.univ.erase j, b k) (hbj : 0 ≤ b j)
    {s u : ℝ} (hs : s < 1) (hsB : s = b j / (∑ k ∈ Finset.univ.erase j, b k + b j)) :
    (d_r ^ 2 / ∑ k ∈ Finset.univ.erase j, b k) * u * (1 - u) -
        (c j / 2) * (g_d j + u * d_r) ^ 2 -
      ((d_r ^ 2 / ∑ k ∈ Finset.univ.erase j, b k) * s * (1 - s) -
        (c j / 2) * (g_d j + s * d_r) ^ 2) =
      d_r * (slopeClearingPrice d_r b * ((1 - 2 * s) / (1 - s)) -
        c j * (g_d j + s * d_r)) * (u - s) -
      (d_r ^ 2 / ∑ k ∈ Finset.univ.erase j, b k + (c j / 2) * d_r ^ 2) * (u - s) ^ 2 := by
  set Bneg := ∑ k ∈ Finset.univ.erase j, b k
  have hBtot : Bneg + b j = ∑ k : G, b k := sum_erase_add_self b j
  have hBtot_pos : 0 < Bneg + b j := by linarith
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hBne : Bneg ≠ 0 := hBneg.ne'
  have hBtot_ne : Bneg + b j ≠ 0 := hBtot_pos.ne'
  have hlam_eq : slopeClearingPrice d_r b = (d_r / Bneg) * (1 - s) := by
    rw [slopeClearingPrice_def, ← hBtot, hsB]
    field_simp
    ring
  rw [hlam_eq]
  field_simp
  ring

/-- Complete share-FOC characterization of real-time subgame Nash equilibria under slope bidding
when $d^r > 0$ and $c_j > 0$. -/
theorem isSlopeRTSubgameNash_iff [DecidableEq G] {c g_d : G → ℝ} (hc : ∀ j, 0 < c j)
    {d_r : ℝ} (hdr : 0 < d_r) (bhat_r : G → ℝ) :
    IsSlopeRTSubgameNash c g_d d_r bhat_r ↔
      (∀ j : G, 0 ≤ bhat_r j) ∧ (0 < ∑ j : G, bhat_r j) ∧
        (∀ j : G, bhat_r j < ∑ k : G, bhat_r k) ∧
        (let lam_r := slopeClearingPrice d_r bhat_r
         let s : G → ℝ := fun j ↦ bhat_r j / ∑ k : G, bhat_r k
         ∀ j : G, (bhat_r j = 0 → lam_r ≤ c j * g_d j) ∧
           (0 < bhat_r j → lam_r * ((1 - 2 * s j) / (1 - s j)) =
             c j * (g_d j + s j * d_r))) := by
  rw [isSlopeRTSubgameNash_def, GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hBpos, hnn, hbr⟩
    have hnn' : ∀ j : G, 0 ≤ bhat_r j := fun j ↦ hnn j
    have hBneg : ∀ j : G, 0 < ∑ k ∈ Finset.univ.erase j, bhat_r k := fun j ↦ by
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.univ.erase j, bhat_r k :=
        Finset.sum_nonneg fun k _ ↦ hnn' k
      rcases eq_or_lt_of_le hnn_sum with hzero | hpos
      · exfalso
        have hbj_pos : 0 < bhat_r j := by
          have hadd := sum_erase_add_self bhat_r j
          linarith
        let y : ℝ := bhat_r j / 2
        have hy_mem : y ∈ Set.Ici (0 : ℝ) := div_nonneg hbj_pos.le (by norm_num)
        have hle := hbr j y hy_mem
        have hsum0 : ∑ k : G, bhat_r k = bhat_r j := by
          rw [← sum_erase_add_self bhat_r j, ← hzero, zero_add]
        have hsum_upd : ∑ k : G, Function.update bhat_r j y k = y := by
          rw [sum_update_erase, ← hzero, zero_add]
        have heq_upd : slopeRTSubgameUtility c g_d 0 d_r j (Function.update bhat_r j y) =
            (2 * d_r / bhat_r j) * d_r - (c j / 2) * (g_d j + d_r) ^ 2 := by
          simp only [slopeRTSubgameUtility_def, generatorProfit_def, slopeDispatch_def,
            slopeClearingPrice_def, Function.update_self, hsum_upd, zero_mul, add_zero, y]
          have hbj_ne : bhat_r j ≠ 0 := hbj_pos.ne'
          field_simp
        have heq_cur : slopeRTSubgameUtility c g_d 0 d_r j bhat_r =
            (d_r / bhat_r j) * d_r - (c j / 2) * (g_d j + d_r) ^ 2 := by
          simp only [slopeRTSubgameUtility_def, generatorProfit_def, slopeDispatch_def,
            slopeClearingPrice_def, hsum0, zero_mul, add_zero]
          have hbj_ne : bhat_r j ≠ 0 := hbj_pos.ne'
          field_simp
        rw [heq_upd, heq_cur] at hle
        have hgain : 0 < d_r ^ 2 / bhat_r j := div_pos (sq_pos_of_ne_zero hdr.ne') hbj_pos
        have hdiff : (2 * d_r / bhat_r j) * d_r - (d_r / bhat_r j) * d_r =
            d_r ^ 2 / bhat_r j := by ring
        linarith
      · exact hpos
    have hlt_tot : ∀ j : G, bhat_r j < ∑ k : G, bhat_r k := fun j ↦ by
      have hadd := sum_erase_add_self bhat_r j
      linarith [hBneg j]
    refine ⟨hnn', hBpos, hlt_tot, fun j ↦ ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩⟩
    · let Bneg := ∑ k ∈ Finset.univ.erase j, bhat_r k
      have hBneg_j : 0 < Bneg := hBneg j
      have hBtot : Bneg + bhat_r j = ∑ k : G, bhat_r k := sum_erase_add_self bhat_r j
      let Q : ℝ := d_r ^ 2 / Bneg + (c j / 2) * d_r ^ 2
      have hQ : 0 < Q := add_pos (div_pos (sq_pos_of_ne_zero hdr.ne') hBneg_j)
        (mul_pos (half_pos (hc j)) (sq_pos_of_ne_zero hdr.ne'))
      let L0 : ℝ := d_r * (slopeClearingPrice d_r bhat_r - c j * g_d j)
      by_contra hlt
      push Not at hlt
      have hL0 : 0 < L0 := mul_pos hdr (sub_pos.mpr hlt)
      let u : ℝ := min (1 / 2) (L0 / (2 * Q))
      have hu_pos : 0 < u := lt_min (by norm_num) (div_pos hL0 (by positivity))
      have hu_lt : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hu_le : u ≤ L0 / (2 * Q) := min_le_right _ _
      let z : ℝ := Bneg * u / (1 - u)
      have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hBneg_j.le hu_pos.le) (by linarith)
      have hle := hbr j z hz_nn
      have hu_eq : z / (Bneg + z) = u := by
        have h1u : 1 - u ≠ 0 := by linarith
        have hBne : Bneg ≠ 0 := hBneg_j.ne'
        dsimp only [z]
        field_simp
        ring
      have hcur_eq : slopeRTSubgameUtility c g_d 0 d_r j bhat_r =
          slopeRTSubgameUtility c g_d 0 d_r j (Function.update bhat_r j 0) := by
        have hfn : Function.update bhat_r j 0 = bhat_r := Function.update_eq_self_iff.mpr h0.symm
        rw [hfn]
      rw [hcur_eq, slopeRTSubgameUtility_share_eq hBneg_j hz_nn,
        slopeRTSubgameUtility_share_eq hBneg_j le_rfl, hu_eq, zero_div] at hle
      have hsub := slopeRTSubgame_quad_diff (c := c) (g_d := g_d) (d_r := d_r) hBneg_j (hnn' j)
        (s := 0) (u := u) (by norm_num) (by rw [h0, zero_div])
      simp only [mul_zero, zero_mul, sub_zero, div_one, mul_one, add_zero] at hsub
      change (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 -
          (0 - (c j / 2) * (g_d j) ^ 2) = L0 * u - Q * u ^ 2 at hsub
      have hquad_pos : 0 < L0 * u - Q * u ^ 2 := by
        have hQu2' : (2 * Q) * u ≤ L0 := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Q)).mp hu_le
        have hQu : Q * u ≤ L0 / 2 := by linarith
        have hQu2 : Q * u ^ 2 ≤ L0 * u / 2 := by
          calc
            Q * u ^ 2 = (Q * u) * u := by ring
            _ ≤ (L0 / 2) * u := mul_le_mul_of_nonneg_right hQu hu_pos.le
            _ = L0 * u / 2 := by ring
        have hLu : 0 < L0 * u := mul_pos hL0 hu_pos
        linarith
      simp only [mul_zero, zero_mul, add_zero, zero_sub] at hle
      change (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 ≤
          -(c j / 2 * (g_d j) ^ 2) at hle
      have h0rhs : (0 : ℝ) - (c j / 2) * (g_d j) ^ 2 = -(c j / 2 * (g_d j) ^ 2) := by ring
      linarith
    · let Bneg := ∑ k ∈ Finset.univ.erase j, bhat_r k
      have hBneg_j : 0 < Bneg := hBneg j
      have hBtot : Bneg + bhat_r j = ∑ k : G, bhat_r k := sum_erase_add_self bhat_r j
      let s0 : ℝ := bhat_r j / ∑ k : G, bhat_r k
      have hs0_pos : 0 < s0 := div_pos hpos hBpos
      have hs0_lt : s0 < 1 := (div_lt_one hBpos).mpr (hlt_tot j)
      have hs0_eq : s0 = bhat_r j / (Bneg + bhat_r j) := by rw [hBtot]
      let lam_r := slopeClearingPrice d_r bhat_r
      let Q : ℝ := d_r ^ 2 / Bneg + (c j / 2) * d_r ^ 2
      have hQ : 0 < Q := add_pos (div_pos (sq_pos_of_ne_zero hdr.ne') hBneg_j)
        (mul_pos (half_pos (hc j)) (sq_pos_of_ne_zero hdr.ne'))
      let Llin : ℝ := d_r * (lam_r * ((1 - 2 * s0) / (1 - s0)) - c j * (g_d j + s0 * d_r))
      by_contra hne
      have hLne : Llin ≠ 0 := mul_ne_zero hdr.ne' (sub_ne_zero.mpr hne)
      let a : ℝ := min (min (s0 / 2) ((1 - s0) / 2)) (|Llin| / (2 * Q))
      have ha_pos : 0 < a := lt_min
        (lt_min (half_pos hs0_pos) (half_pos (sub_pos.mpr hs0_lt)))
        (div_pos (abs_pos.mpr hLne) (by positivity))
      let δ : ℝ := if 0 < Llin then a else -a
      have hδ_abs : |δ| = a := by
        by_cases hLp : 0 < Llin <;> simp [δ, hLp, abs_of_pos ha_pos]
      have hLδ : Llin * δ = |Llin| * a := by
        by_cases hLp : 0 < Llin
        · simp [δ, hLp, abs_of_pos hLp]
        · have hLn : Llin < 0 := lt_of_le_of_ne (not_lt.mp hLp) hLne
          simp [δ, hLp, abs_of_neg hLn]
      let u : ℝ := s0 + δ
      have ha_le1 : a ≤ s0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have ha_le2 : a ≤ (1 - s0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have ha_le3 : a ≤ |Llin| / (2 * Q) := min_le_right _ _
      have hu_pos : 0 < u := by
        have : -a ≤ δ := neg_le_of_abs_le (le_of_eq hδ_abs)
        dsimp only [u]; linarith
      have hu_lt : u < 1 := by
        have : δ ≤ a := le_of_abs_le (le_of_eq hδ_abs)
        dsimp only [u]; linarith
      let z : ℝ := Bneg * u / (1 - u)
      have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hBneg_j.le hu_pos.le) (by linarith)
      have hu_eq : z / (Bneg + z) = u := by
        have h1u : 1 - u ≠ 0 := by linarith
        have hBne : Bneg ≠ 0 := hBneg_j.ne'
        dsimp only [z]
        field_simp
        ring
      have hcur_eq : slopeRTSubgameUtility c g_d 0 d_r j bhat_r =
          slopeRTSubgameUtility c g_d 0 d_r j (Function.update bhat_r j (bhat_r j)) := by
        rw [Function.update_eq_self]
      have hle := hbr j z hz_nn
      rw [hcur_eq, slopeRTSubgameUtility_share_eq hBneg_j hz_nn,
        slopeRTSubgameUtility_share_eq hBneg_j (hnn' j), hu_eq, ← hs0_eq] at hle
      have hsub := slopeRTSubgame_quad_diff (c := c) (g_d := g_d) (d_r := d_r) hBneg_j (hnn' j)
        hs0_lt hs0_eq (u := u)
      have hus : u - s0 = δ := by dsimp only [u]; ring
      rw [hus] at hsub
      change (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 -
          ((d_r ^ 2 / Bneg) * s0 * (1 - s0) - (c j / 2) * (g_d j + s0 * d_r) ^ 2) =
        Llin * δ - Q * δ ^ 2 at hsub
      have hquad_pos : 0 < Llin * δ - Q * δ ^ 2 := by
        have hQδ2 : (2 * Q) * a ≤ |Llin| :=
          (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Q)).mp ha_le3
        have hQδ : Q * a ≤ |Llin| / 2 := by linarith
        have hδ2 : δ ^ 2 = a ^ 2 := by rw [← sq_abs δ, hδ_abs]
        have hQa2 : Q * a ^ 2 ≤ (|Llin| / 2) * a := by
          calc
            Q * a ^ 2 = (Q * a) * a := by ring
            _ ≤ (|Llin| / 2) * a := mul_le_mul_of_nonneg_right hQδ ha_pos.le
        have hLa_pos : 0 < |Llin| * a := mul_pos (abs_pos.mpr hLne) ha_pos
        rw [hLδ, hδ2]
        linarith
      linarith
  · rintro ⟨hnn, hBpos, hlt_tot, hfoc⟩
    refine ⟨hBpos, fun j ↦ hnn j, fun j z hz ↦ ?_⟩
    rw [Set.mem_Ici] at hz
    dsimp only at hfoc
    let Bneg := ∑ k ∈ Finset.univ.erase j, bhat_r k
    have hBtot : Bneg + bhat_r j = ∑ k : G, bhat_r k := sum_erase_add_self bhat_r j
    have hBneg_j : 0 < Bneg := by linarith [hlt_tot j]
    let u : ℝ := z / (Bneg + z)
    have hu_nn : 0 ≤ u := div_nonneg hz (by linarith)
    have hu_lt : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let s0 : ℝ := bhat_r j / ∑ k : G, bhat_r k
    have hs0_lt : s0 < 1 := (div_lt_one hBpos).mpr (hlt_tot j)
    have hs0_eq : s0 = bhat_r j / (Bneg + bhat_r j) := by rw [hBtot]
    have hcur_eq : slopeRTSubgameUtility c g_d 0 d_r j bhat_r =
        slopeRTSubgameUtility c g_d 0 d_r j (Function.update bhat_r j (bhat_r j)) := by
      rw [Function.update_eq_self]
    rw [hcur_eq, slopeRTSubgameUtility_share_eq hBneg_j hz,
      slopeRTSubgameUtility_share_eq hBneg_j (hnn j), ← hs0_eq]
    have hsub := slopeRTSubgame_quad_diff (c := c) (g_d := g_d) (d_r := d_r) hBneg_j (hnn j)
      hs0_lt hs0_eq (u := u)
    let Q : ℝ := d_r ^ 2 / Bneg + (c j / 2) * d_r ^ 2
    have hQ : 0 ≤ Q := add_nonneg (div_nonneg (sq_nonneg d_r) hBneg_j.le)
      (mul_nonneg (half_pos (hc j)).le (sq_nonneg d_r))
    rcases eq_or_lt_of_le (hnn j) with h0 | hpos
    · have hf0 := (hfoc j).1 h0.symm
      have hs0_0 : s0 = 0 := by dsimp only [s0]; rw [← h0, zero_div]
      simp only [hs0_0, mul_zero, zero_mul, sub_zero, div_one, mul_one, add_zero] at hsub
      change (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 -
          (0 - (c j / 2) * (g_d j) ^ 2) =
        d_r * (slopeClearingPrice d_r bhat_r - c j * g_d j) * u - Q * u ^ 2 at hsub
      have hLle : d_r * (slopeClearingPrice d_r bhat_r - c j * g_d j) * u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hdr.le (by linarith)) hu_nn
      have hQu2 : 0 ≤ Q * u ^ 2 := mul_nonneg hQ (sq_nonneg u)
      have hgoal_le : (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 ≤
          0 - (c j / 2) * (g_d j) ^ 2 := by
        linarith
      rw [hs0_0]
      simpa only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub] using hgoal_le
    · have hQsq : 0 ≤ Q * (u - s0) ^ 2 := mul_nonneg hQ (sq_nonneg _)
      have hfeq := (hfoc j).2 hpos
      change (d_r ^ 2 / Bneg) * u * (1 - u) - (c j / 2) * (g_d j + u * d_r) ^ 2 -
          ((d_r ^ 2 / Bneg) * s0 * (1 - s0) - (c j / 2) * (g_d j + s0 * d_r) ^ 2) =
        d_r * (slopeClearingPrice d_r bhat_r * ((1 - 2 * s0) / (1 - s0)) -
          c j * (g_d j + s0 * d_r)) * (u - s0) - Q * (u - s0) ^ 2 at hsub
      rw [hfeq, sub_self, mul_zero, zero_mul, zero_sub] at hsub
      linarith

private lemma slope_foc_share_mono {s₁ s₂ : ℝ} (hs₁' : s₁ < 1) (hs₂' : s₂ < 1)
    (hle : s₂ ≤ s₁) :
    (1 - 2 * s₁) / (1 - s₁) ≤ (1 - 2 * s₂) / (1 - s₂) := by
  have h1 : 0 < 1 - s₁ := sub_pos.mpr hs₁'
  have h2 : 0 < 1 - s₂ := sub_pos.mpr hs₂'
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Uniqueness of the real-time subgame Nash equilibrium under slope bidding when
$c_j > 0$, $g_j^d \ge 0$, and $d^r > 0$ (in particular yielding a unique equilibrium for
$|\mathcal{G}| \ge 3$). -/
theorem slopeRTSubgameNash_unique [DecidableEq G] {c g_d : G → ℝ} (hc : ∀ j, 0 < c j)
    (hg : ∀ j, 0 ≤ g_d j) {d_r : ℝ} (hdr : 0 < d_r) {b₁ b₂ : G → ℝ}
    (hb₁ : IsSlopeRTSubgameNash c g_d d_r b₁) (hb₂ : IsSlopeRTSubgameNash c g_d d_r b₂) :
    b₁ = b₂ := by
  obtain ⟨hnn₁, hB₁, hlt₁, hfoc₁⟩ := (isSlopeRTSubgameNash_iff hc hdr b₁).mp hb₁
  obtain ⟨hnn₂, hB₂, hlt₂, hfoc₂⟩ := (isSlopeRTSubgameNash_iff hc hdr b₂).mp hb₂
  let lam₁ := slopeClearingPrice d_r b₁
  let lam₂ := slopeClearingPrice d_r b₂
  let s₁ : G → ℝ := fun j ↦ b₁ j / ∑ k : G, b₁ k
  let s₂ : G → ℝ := fun j ↦ b₂ j / ∑ k : G, b₂ k
  have hlam₁_pos : 0 < lam₁ := div_pos hdr hB₁
  have hlam₂_pos : 0 < lam₂ := div_pos hdr hB₂
  have hs_le_of_lam_lt : ∀ {l₁ l₂ : ℝ} {x₁ x₂ : G → ℝ},
      (∀ j, 0 ≤ x₁ j) → (0 < ∑ j, x₁ j) → (∀ j, x₁ j < ∑ k, x₁ k) →
      (∀ j, (x₁ j = 0 → l₁ ≤ c j * g_d j) ∧
        (0 < x₁ j → l₁ * ((1 - 2 * (x₁ j / ∑ k, x₁ k)) / (1 - x₁ j / ∑ k, x₁ k)) =
          c j * (g_d j + (x₁ j / ∑ k, x₁ k) * d_r))) →
      (∀ j, 0 ≤ x₂ j) → (0 < ∑ j, x₂ j) → (∀ j, x₂ j < ∑ k, x₂ k) →
      (∀ j, (x₂ j = 0 → l₂ ≤ c j * g_d j) ∧
        (0 < x₂ j → l₂ * ((1 - 2 * (x₂ j / ∑ k, x₂ k)) / (1 - x₂ j / ∑ k, x₂ k)) =
          c j * (g_d j + (x₂ j / ∑ k, x₂ k) * d_r))) →
      0 < l₁ → l₁ < l₂ → False := by
    intro l₁ l₂ x₁ x₂ hnnA hBA hltA hfA hnnB hBB hltB hfB hl₁ hl₁₂
    have hcomp : ∀ j : G, x₁ j / ∑ k, x₁ k ≤ x₂ j / ∑ k, x₂ k ∧
        (0 < x₂ j → x₁ j / ∑ k, x₁ k < x₂ j / ∑ k, x₂ k) := by
      intro j
      set a := x₁ j / ∑ k, x₁ k
      set b := x₂ j / ∑ k, x₂ k
      have ha_nn : 0 ≤ a := div_nonneg (hnnA j) hBA.le
      have hb_nn : 0 ≤ b := div_nonneg (hnnB j) hBB.le
      have ha_1 : a < 1 := (div_lt_one hBA).mpr (hltA j)
      have hb_1 : b < 1 := (div_lt_one hBB).mpr (hltB j)
      have hle_ab : a ≤ b := by
        by_contra hab
        push Not at hab
        have ha_pos : 0 < a := lt_of_le_of_lt hb_nn hab
        have hx₁_pos : 0 < x₁ j := (div_pos_iff_of_pos_right hBA).mp ha_pos
        have hfe1 := (hfA j).2 hx₁_pos
        change l₁ * ((1 - 2 * a) / (1 - a)) = c j * (g_d j + a * d_r) at hfe1
        have hc_rhs_nn : 0 ≤ c j * (g_d j + a * d_r) :=
          mul_nonneg (hc j).le (add_nonneg (hg j) (mul_nonneg ha_nn hdr.le))
        have hfrac_a_nn : 0 ≤ (1 - 2 * a) / (1 - a) := by
          have : 0 ≤ l₁ * ((1 - 2 * a) / (1 - a)) := by linarith
          exact nonneg_of_mul_nonneg_right this hl₁
        have hfrac_le : (1 - 2 * a) / (1 - a) ≤ (1 - 2 * b) / (1 - b) :=
          slope_foc_share_mono ha_1 hb_1 hab.le
        have hRHS_ge : c j * (g_d j + b * d_r) ≤ c j * (g_d j + a * d_r) := by
          have : b * d_r ≤ a * d_r := mul_le_mul_of_nonneg_right hab.le hdr.le
          exact mul_le_mul_of_nonneg_left (by linarith) (hc j).le
        rcases eq_or_lt_of_le (hnnB j) with hx2_0 | hx2_pos
        · have hb0 : b = 0 := by dsimp only [b]; rw [← hx2_0, zero_div]
          rw [hb0, zero_mul, add_zero] at hRHS_ge
          have hf2 := (hfB j).1 hx2_0.symm
          have h1 : l₂ ≤ l₁ * ((1 - 2 * a) / (1 - a)) := by linarith
          have hfrac_le1 : (1 - 2 * a) / (1 - a) ≤ 1 := by
            rw [div_le_one (sub_pos.mpr ha_1)]; linarith
          have h2 : l₁ * ((1 - 2 * a) / (1 - a)) ≤ l₁ := by
            calc
              l₁ * ((1 - 2 * a) / (1 - a)) ≤ l₁ * 1 := mul_le_mul_of_nonneg_left hfrac_le1 hl₁.le
              _ = l₁ := mul_one _
          linarith
        · have hfe2 := (hfB j).2 hx2_pos
          change l₂ * ((1 - 2 * b) / (1 - b)) = c j * (g_d j + b * d_r) at hfe2
          have h1 : l₁ * ((1 - 2 * a) / (1 - a)) < l₂ * ((1 - 2 * a) / (1 - a)) := by
            rcases eq_or_lt_of_le hfrac_a_nn with h0 | hpos
            · have hca0 : c j * (g_d j + a * d_r) = 0 := by
                rw [← hfe1, ← h0, mul_zero]
              have : 0 < c j * (g_d j + a * d_r) :=
                mul_pos (hc j) (add_pos_of_nonneg_of_pos (hg j) (mul_pos ha_pos hdr))
              linarith
            · exact mul_lt_mul_of_pos_right hl₁₂ hpos
          have h2 : l₂ * ((1 - 2 * a) / (1 - a)) ≤ l₂ * ((1 - 2 * b) / (1 - b)) :=
            mul_le_mul_of_nonneg_left hfrac_le (by linarith)
          linarith
      refine ⟨hle_ab, fun hx₂_pos ↦ ?_⟩
      rcases eq_or_lt_of_le (hnnA j) with hx1_0 | hx1_pos
      · have ha0 : a = 0 := by dsimp only [a]; rw [← hx1_0, zero_div]
        rw [ha0]
        exact div_pos hx₂_pos hBB
      · by_contra hab_eq
        have hab : a = b := le_antisymm hle_ab (not_lt.mp hab_eq)
        have hfe1 := (hfA j).2 hx1_pos
        have hfe2 := (hfB j).2 hx₂_pos
        change l₁ * ((1 - 2 * a) / (1 - a)) = c j * (g_d j + a * d_r) at hfe1
        change l₂ * ((1 - 2 * b) / (1 - b)) = c j * (g_d j + b * d_r) at hfe2
        have hfrac_pos : 0 < (1 - 2 * a) / (1 - a) := by
          have : 0 < c j * (g_d j + a * d_r) :=
            mul_pos (hc j) (add_pos_of_nonneg_of_pos (hg j) (mul_pos (div_pos hx1_pos hBA) hdr))
          have hmul_pos : 0 < l₁ * ((1 - 2 * a) / (1 - a)) := by linarith
          exact pos_of_mul_pos_right hmul_pos hl₁.le
        have h1 : l₁ * ((1 - 2 * a) / (1 - a)) < l₂ * ((1 - 2 * a) / (1 - a)) :=
          mul_lt_mul_of_pos_right hl₁₂ hfrac_pos
        have h2 : l₁ * ((1 - 2 * a) / (1 - a)) = l₂ * ((1 - 2 * b) / (1 - b)) := by
          rw [hfe1, hfe2, hab]
        rw [← hab] at h2
        linarith
    have hsum_1 : ∑ j : G, x₁ j / ∑ k, x₁ k = 1 := by
      rw [← Finset.sum_div, div_self hBA.ne']
    have hsum_2 : ∑ j : G, x₂ j / ∑ k, x₂ k = 1 := by
      rw [← Finset.sum_div, div_self hBB.ne']
    have hex : ∃ j₀ : G, 0 < x₂ j₀ := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ j : G, x₂ j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j₀, hj₀_pos⟩ := hex
    have hlt_sum : ∑ j : G, x₁ j / ∑ k, x₁ k < ∑ j : G, x₂ j / ∑ k, x₂ k :=
      Finset.sum_lt_sum (fun j _ ↦ (hcomp j).1) ⟨j₀, Finset.mem_univ j₀, (hcomp j₀).2 hj₀_pos⟩
    linarith
  have hlam_eq : lam₁ = lam₂ := by
    rcases lt_trichotomy lam₁ lam₂ with hlt | heq | hgt
    · exact absurd hlt (fun h ↦ hs_le_of_lam_lt hnn₁ hB₁ hlt₁ hfoc₁ hnn₂ hB₂ hlt₂ hfoc₂ hlam₁_pos h)
    · exact heq
    · exact absurd hgt (fun h ↦ hs_le_of_lam_lt hnn₂ hB₂ hlt₂ hfoc₂ hnn₁ hB₁ hlt₁ hfoc₁ hlam₂_pos h)
  have hB_eq : ∑ j : G, b₁ j = ∑ j : G, b₂ j := by
    have hdef : d_r / ∑ j, b₁ j = d_r / ∑ j, b₂ j := hlam_eq
    have hmul : d_r * ∑ j, b₂ j = d_r * ∑ j, b₁ j :=
      (div_eq_div_iff hB₁.ne' hB₂.ne').mp hdef
    exact (mul_left_cancel₀ hdr.ne' hmul).symm
  ext j
  have hs_eq : s₁ j = s₂ j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb₂_pos : 0 < b₂ j := by
        have : 0 < s₂ j := lt_of_le_of_lt (div_nonneg (hnn₁ j) hB₁.le) hlt
        exact (div_pos_iff_of_pos_right hB₂).mp this
      have hf2 := (hfoc₂ j).2 hb₂_pos
      change lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) = c j * (g_d j + s₂ j * d_r) at hf2
      rcases eq_or_lt_of_le (hnn₁ j) with h1_0 | h1_pos
      · have hf1 := (hfoc₁ j).1 h1_0.symm
        change lam₁ ≤ c j * g_d j at hf1
        have hs2_pos : 0 < s₂ j := div_pos hb₂_pos hB₂
        have hfrac_lt : (1 - 2 * s₂ j) / (1 - s₂ j) < 1 := by
          have hs2_1 : 0 < 1 - s₂ j := sub_pos.mpr ((div_lt_one hB₂).mpr (hlt₂ j))
          rw [div_lt_one hs2_1]; linarith
        have h1 : lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) < lam₂ := by
          calc
            lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) < lam₂ * 1 :=
              mul_lt_mul_of_pos_left hfrac_lt hlam₂_pos
            _ = lam₂ := mul_one _
        have hcs : c j * g_d j < c j * (g_d j + s₂ j * d_r) :=
          mul_lt_mul_of_pos_left (by linarith [mul_pos hs2_pos hdr]) (hc j)
        rw [← hlam_eq] at h1 hf2
        linarith
      · have hf1 := (hfoc₁ j).2 h1_pos
        change lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) = c j * (g_d j + s₁ j * d_r) at hf1
        have hfrac_lt : (1 - 2 * s₂ j) / (1 - s₂ j) < (1 - 2 * s₁ j) / (1 - s₁ j) := by
          have h1_s1 : 0 < 1 - s₁ j := sub_pos.mpr ((div_lt_one hB₁).mpr (hlt₁ j))
          have h1_s2 : 0 < 1 - s₂ j := sub_pos.mpr ((div_lt_one hB₂).mpr (hlt₂ j))
          rw [div_lt_div_iff₀ h1_s2 h1_s1]
          nlinarith
        have h1 : lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) <
            lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) := by
          rw [hlam_eq]
          exact mul_lt_mul_of_pos_left hfrac_lt hlam₂_pos
        have h2 : c j * (g_d j + s₁ j * d_r) < c j * (g_d j + s₂ j * d_r) :=
          mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_right hlt hdr]) (hc j)
        linarith
    · have hb₁_pos : 0 < b₁ j := by
        have : 0 < s₁ j := lt_of_le_of_lt (div_nonneg (hnn₂ j) hB₂.le) hgt
        exact (div_pos_iff_of_pos_right hB₁).mp this
      have hf1 := (hfoc₁ j).2 hb₁_pos
      change lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) = c j * (g_d j + s₁ j * d_r) at hf1
      rcases eq_or_lt_of_le (hnn₂ j) with h2_0 | h2_pos
      · have hf2 := (hfoc₂ j).1 h2_0.symm
        change lam₂ ≤ c j * g_d j at hf2
        have hs1_pos : 0 < s₁ j := div_pos hb₁_pos hB₁
        have hfrac_lt : (1 - 2 * s₁ j) / (1 - s₁ j) < 1 := by
          have hs1_1 : 0 < 1 - s₁ j := sub_pos.mpr ((div_lt_one hB₁).mpr (hlt₁ j))
          rw [div_lt_one hs1_1]; linarith
        have h1 : lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) < lam₁ := by
          calc
            lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) < lam₁ * 1 :=
              mul_lt_mul_of_pos_left hfrac_lt hlam₁_pos
            _ = lam₁ := mul_one _
        have hcs : c j * g_d j < c j * (g_d j + s₁ j * d_r) :=
          mul_lt_mul_of_pos_left (by linarith [mul_pos hs1_pos hdr]) (hc j)
        rw [hlam_eq] at h1 hf1
        linarith
      · have hf2 := (hfoc₂ j).2 h2_pos
        change lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) = c j * (g_d j + s₂ j * d_r) at hf2
        have hfrac_lt : (1 - 2 * s₁ j) / (1 - s₁ j) < (1 - 2 * s₂ j) / (1 - s₂ j) := by
          have h1_s1 : 0 < 1 - s₁ j := sub_pos.mpr ((div_lt_one hB₁).mpr (hlt₁ j))
          have h1_s2 : 0 < 1 - s₂ j := sub_pos.mpr ((div_lt_one hB₂).mpr (hlt₂ j))
          rw [div_lt_div_iff₀ h1_s1 h1_s2]
          nlinarith
        have h1 : lam₁ * ((1 - 2 * s₁ j) / (1 - s₁ j)) <
            lam₂ * ((1 - 2 * s₂ j) / (1 - s₂ j)) := by
          rw [← hlam_eq]
          exact mul_lt_mul_of_pos_left hfrac_lt hlam₁_pos
        have h2 : c j * (g_d j + s₂ j * d_r) < c j * (g_d j + s₁ j * d_r) :=
          mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_right hgt hdr]) (hc j)
        linarith
  have := congrArg (· * ∑ k : G, b₁ k) hs_eq
  dsimp only [s₁, s₂] at this
  rw [hB_eq, div_mul_cancel₀ _ hB₂.ne', div_mul_cancel₀ _ hB₂.ne'] at this
  exact this

/-- Unique symmetric real-time subgame Nash equilibrium for symmetric day-ahead dispatches
$g_j^d = g_0 \ge 0$ when $|\mathcal{G}| \ge 3$, $c_j = c > 0$, and $d^r > 0$. -/
theorem slopeRTSubgameNash_symmetric [DecidableEq G] (hG : 2 < Fintype.card G) {c g₀ d_r : ℝ}
    (hc : 0 < c) (hg : 0 ≤ g₀) (hdr : 0 < d_r) :
    let K : ℝ := (Fintype.card G : ℝ) - 1
    let bsym : G → ℝ := fun _ ↦ (K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r))
    IsSlopeRTSubgameNash (fun _ ↦ c) (fun _ ↦ g₀) d_r bsym ∧
      slopeClearingPrice d_r bsym = (K / (K - 1)) * c * (g₀ + d_r / (K + 1)) := by
  dsimp only
  set K : ℝ := (Fintype.card G : ℝ) - 1
  have hK : 2 ≤ K := by
    have : (3 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
    dsimp only [K]; linarith
  have hK1 : 0 < K - 1 := by linarith
  have hKpos : 0 < K := by linarith
  have hKne : K ≠ 0 := hKpos.ne'
  have hK1ne : K - 1 ≠ 0 := hK1.ne'
  have hKp1ne : K + 1 ≠ 0 := by linarith
  have hG_eq : (Fintype.card G : ℝ) = K + 1 := by dsimp only [K]; ring
  have hden_pos : 0 < K * c * ((K + 1) * g₀ + d_r) :=
    mul_pos (mul_pos hKpos hc) (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hg) hdr)
  have hb_pos : 0 < (K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r)) :=
    div_pos (mul_pos hK1 hdr) hden_pos
  have hBsum : ∑ _ : G, (K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r)) =
      (K + 1) * ((K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG_eq]
  have hprice :
      slopeClearingPrice d_r (fun _ : G ↦ (K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r))) =
      (K / (K - 1)) * c * (g₀ + d_r / (K + 1)) := by
    rw [slopeClearingPrice_def, hBsum]
    field_simp
  refine ⟨?_, hprice⟩
  rw [isSlopeRTSubgameNash_iff (fun _ ↦ hc) hdr]
  refine ⟨fun _ ↦ hb_pos.le, ?_, fun _ ↦ ?_, fun _ ↦ ⟨fun h0 ↦ absurd h0 hb_pos.ne', fun _ ↦ ?_⟩⟩
  · rw [hBsum]; exact mul_pos (by linarith) hb_pos
  · rw [hBsum]; nlinarith
  · rw [hprice, hBsum]
    have hs : ((K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r))) /
        ((K + 1) * ((K - 1) * d_r / (K * c * ((K + 1) * g₀ + d_r)))) = 1 / (K + 1) := by
      field_simp
    have hfrac : (1 - 2 * (1 / (K + 1))) / (1 - 1 / (K + 1)) = (K - 1) / K := by
      have hnum : 1 - 2 * (1 / (K + 1)) = (K - 1) / (K + 1) := by field_simp; ring
      have hden : 1 - 1 / (K + 1) = K / (K + 1) := by field_simp; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hKp1ne]
    rw [hs, hfrac]
    field_simp

end SlopeRealTimeSubgame

/-! ### Two-Stage Slope Nash Equilibria and Claimed Theorem 9 Profile -/

section SlopeTwoStageNash

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Simultaneous two-stage Nash equilibrium under slope bidding (`main.tex:702-725`):
all generators choose nonnegative slope pairs $(\hat{b}_j^d, \hat{b}_j^r)$ with positive aggregate
slopes, all loads choose day-ahead quantities $d_l^d$, and no participant can strictly improve
its two-stage payoff. -/
def IsSlopeSimultaneousNash [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ)
    (bhat_d bhat_r : G → ℝ) (d_d : L → ℝ) : Prop :=
  (0 < ∑ j : G, bhat_d j) ∧ (0 < ∑ j : G, bhat_r j) ∧
    GameTheory.IsNashEquilibriumOn
      (X := fun q : G ⊕ L ↦ Sum.casesOn q (fun _ ↦ ℝ × ℝ) (fun _ ↦ ℝ))
      (fun q ↦ match q with
        | Sum.inl _ => {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
        | Sum.inr _ => Set.univ)
      (fun p strat ↦
        let bd : G → ℝ := fun k ↦ (strat (Sum.inl k)).1
        let br : G → ℝ := fun k ↦ (strat (Sum.inl k)).2
        let dd : L → ℝ := fun m ↦ strat (Sum.inr m)
        let Dd : ℝ := ∑ m : L, dd m
        let Dr : ℝ := totalDemand d - Dd
        let lam_d := slopeClearingPrice Dd bd
        let lam_r := slopeClearingPrice Dr br
        match p with
        | Sum.inl j =>
          generatorProfit (c j) (slopeDispatch (bd j) lam_d) (slopeDispatch (br j) lam_r)
            lam_d lam_r
        | Sum.inr l => -loadPayment (d l) (dd l) lam_d lam_r)
      (fun q ↦ match q with
        | Sum.inl j => (bhat_d j, bhat_r j)
        | Sum.inr l => d_d l)

/-- Definitional unfolding of `IsSlopeSimultaneousNash`. -/
theorem isSlopeSimultaneousNash_def [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ)
    (bhat_d bhat_r : G → ℝ) (d_d : L → ℝ) :
    IsSlopeSimultaneousNash c d bhat_d bhat_r d_d =
      ((0 < ∑ j : G, bhat_d j) ∧ (0 < ∑ j : G, bhat_r j) ∧
        GameTheory.IsNashEquilibriumOn
          (X := fun q : G ⊕ L ↦ Sum.casesOn q (fun _ ↦ ℝ × ℝ) (fun _ ↦ ℝ))
          (fun q ↦ match q with
            | Sum.inl _ => {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
            | Sum.inr _ => Set.univ)
          (fun p strat ↦
            let bd : G → ℝ := fun k ↦ (strat (Sum.inl k)).1
            let br : G → ℝ := fun k ↦ (strat (Sum.inl k)).2
            let dd : L → ℝ := fun m ↦ strat (Sum.inr m)
            let Dd : ℝ := ∑ m : L, dd m
            let Dr : ℝ := totalDemand d - Dd
            let lam_d := slopeClearingPrice Dd bd
            let lam_r := slopeClearingPrice Dr br
            match p with
            | Sum.inl j =>
              generatorProfit (c j) (slopeDispatch (bd j) lam_d) (slopeDispatch (br j) lam_r)
                lam_d lam_r
            | Sum.inr l => -loadPayment (d l) (dd l) lam_d lam_r)
          (fun q ↦ match q with
            | Sum.inl j => (bhat_d j, bhat_r j)
            | Sum.inr l => d_d l)) := rfl

/-- Two-stage sequential utility profile on `G ⊕ L` under slope bidding given a real-time
subgame equilibrium selector `(rtSlope, rtPrice)`. -/
noncomputable def slopeTwoStageUtility (c : G → ℝ) (d : L → ℝ)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (p : G ⊕ L) (strat : G ⊕ L → ℝ) : ℝ :=
  let bhat_d : G → ℝ := fun j ↦ strat (Sum.inl j)
  let d_d : L → ℝ := fun l ↦ strat (Sum.inr l)
  let D_d : ℝ := ∑ l : L, d_d l
  let d_r : ℝ := totalDemand d - D_d
  let lam_d : ℝ := slopeClearingPrice D_d bhat_d
  let g_d : G → ℝ := fun j ↦ slopeDispatch (bhat_d j) lam_d
  match p with
  | Sum.inl j =>
    let lam_r := rtPrice g_d d_r
    generatorProfit (c j) (g_d j) (slopeDispatch (rtSlope g_d d_r j) lam_r) lam_d lam_r
  | Sum.inr l => -loadPayment (d l) (d_d l) lam_d (rtPrice g_d d_r)

/-- Definitional unfolding of `slopeTwoStageUtility`. -/
theorem slopeTwoStageUtility_def (c : G → ℝ) (d : L → ℝ)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (p : G ⊕ L) (strat : G ⊕ L → ℝ) :
    slopeTwoStageUtility c d rtSlope rtPrice p strat =
      (let bhat_d : G → ℝ := fun j ↦ strat (Sum.inl j)
       let d_d : L → ℝ := fun l ↦ strat (Sum.inr l)
       let D_d : ℝ := ∑ l : L, d_d l
       let d_r : ℝ := totalDemand d - D_d
       let lam_d : ℝ := slopeClearingPrice D_d bhat_d
       let g_d : G → ℝ := fun j ↦ slopeDispatch (bhat_d j) lam_d
       match p with
       | Sum.inl j =>
         let lam_r := rtPrice g_d d_r
         generatorProfit (c j) (g_d j) (slopeDispatch (rtSlope g_d d_r j) lam_r) lam_d lam_r
       | Sum.inr l => -loadPayment (d l) (d_d l) lam_d (rtPrice g_d d_r)) := rfl

/-- Sequential two-stage Nash equilibrium predicate under slope bidding (`main.tex:702-725`):
`(rtSlope, rtPrice)` solves every nonnegative day-ahead dispatch subgame with positive residual
demand (`IsSlopeRTSubgameNash`), aggregate day-ahead slope is positive, and `Sum.elim bhat_d d_d`
is a Nash equilibrium on `Set.Ici (0 : ℝ)` (generators) × `Set.univ` (loads). -/
def IsSlopeSequentialNash [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (bhat_d : G → ℝ) (d_d : L → ℝ) : Prop :=
  (∀ g_d d_r, (∀ j : G, 0 ≤ g_d j) → 0 < d_r →
    IsSlopeRTSubgameNash c g_d d_r (rtSlope g_d d_r) ∧
      rtPrice g_d d_r = slopeClearingPrice d_r (rtSlope g_d d_r)) ∧
    0 < ∑ j : G, bhat_d j ∧
    GameTheory.IsNashEquilibriumOn
      (Sum.elim (fun _ : G ↦ Set.Ici (0 : ℝ)) (fun _ : L ↦ Set.univ))
      (slopeTwoStageUtility c d rtSlope rtPrice) (Sum.elim bhat_d d_d)

/-- Definitional unfolding of `IsSlopeSequentialNash`. -/
theorem isSlopeSequentialNash_def [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (bhat_d : G → ℝ) (d_d : L → ℝ) :
    IsSlopeSequentialNash c d rtSlope rtPrice bhat_d d_d =
      ((∀ g_d d_r, (∀ j : G, 0 ≤ g_d j) → 0 < d_r →
        IsSlopeRTSubgameNash c g_d d_r (rtSlope g_d d_r) ∧
          rtPrice g_d d_r = slopeClearingPrice d_r (rtSlope g_d d_r)) ∧
        0 < ∑ j : G, bhat_d j ∧
        GameTheory.IsNashEquilibriumOn
          (Sum.elim (fun _ : G ↦ Set.Ici (0 : ℝ)) (fun _ : L ↦ Set.univ))
          (slopeTwoStageUtility c d rtSlope rtPrice) (Sum.elim bhat_d d_d)) := rfl

/-- Claimed day-ahead slope bid from `\eqref{strat_eqbm_wout_mpm_slope_eq.a}`:
$\hat{b}_j^d = \frac{|\mathcal{L}|(|\mathcal{G}|-1)+1}{|\mathcal{L}|(|\mathcal{G}|-1)}
\frac{|\mathcal{G}|-2}{|\mathcal{G}|-1}\frac{1}{c}$. -/
noncomputable def slopeNashClaimedBetaD (c : ℝ) (cardG cardL : ℕ) : ℝ :=
  (((cardL : ℝ) * ((cardG : ℝ) - 1) + 1) / ((cardL : ℝ) * ((cardG : ℝ) - 1))) *
    (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) * (1 / c)

/-- Definitional unfolding of `slopeNashClaimedBetaD`. -/
theorem slopeNashClaimedBetaD_def (c : ℝ) (cardG cardL : ℕ) :
    slopeNashClaimedBetaD c cardG cardL =
      (((cardL : ℝ) * ((cardG : ℝ) - 1) + 1) / ((cardL : ℝ) * ((cardG : ℝ) - 1))) *
        (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) * (1 / c) := rfl

/-- Claimed real-time slope bid from `\eqref{strat_eqbm_wout_mpm_slope_eq.a}`:
$\hat{b}_j^r = \frac{1}{|\mathcal{L}|+1}\frac{(|\mathcal{G}|-2)^2}{(|\mathcal{G}|-1)^2}
\frac{1}{c}$. -/
noncomputable def slopeNashClaimedBetaR (c : ℝ) (cardG cardL : ℕ) : ℝ :=
  (1 / ((cardL : ℝ) + 1)) * (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) ^ 2 * (1 / c)

/-- Definitional unfolding of `slopeNashClaimedBetaR`. -/
theorem slopeNashClaimedBetaR_def (c : ℝ) (cardG cardL : ℕ) :
    slopeNashClaimedBetaR c cardG cardL =
      (1 / ((cardL : ℝ) + 1)) * (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) ^ 2 * (1 / c) := rfl

/-- Claimed day-ahead load allocation from `\eqref{strat_eqbm_wout_mpm_slope_eq.b}`:
$d_l^d = \frac{|\mathcal{L}|(|\mathcal{G}|-1)+1}{|\mathcal{L}|(|\mathcal{L}|+1)(|\mathcal{G}|-1)}
d$. -/
noncomputable def slopeNashClaimedLoadDA (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  (((cardL : ℝ) * ((cardG : ℝ) - 1) + 1) /
    ((cardL : ℝ) * ((cardL : ℝ) + 1) * ((cardG : ℝ) - 1))) * totalD

/-- Definitional unfolding of `slopeNashClaimedLoadDA`. -/
theorem slopeNashClaimedLoadDA_def (cardG cardL : ℕ) (totalD : ℝ) :
    slopeNashClaimedLoadDA cardG cardL totalD =
      (((cardL : ℝ) * ((cardG : ℝ) - 1) + 1) /
        ((cardL : ℝ) * ((cardL : ℝ) + 1) * ((cardG : ℝ) - 1))) * totalD := rfl

/-- Claimed day-ahead clearing price from `\eqref{strat_eqbm_wout_mpm_slope_eq.c}`:
$\lambda^d = \frac{|\mathcal{L}|}{|\mathcal{L}|+1}\frac{|\mathcal{G}|-1}{|\mathcal{G}|-2}
\frac{c}{|\mathcal{G}|}d$. -/
noncomputable def slopeNashClaimedPriceDA (c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  ((cardL : ℝ) / ((cardL : ℝ) + 1)) * (((cardG : ℝ) - 1) / ((cardG : ℝ) - 2)) *
    (c / (cardG : ℝ)) * totalD

/-- Definitional unfolding of `slopeNashClaimedPriceDA`. -/
theorem slopeNashClaimedPriceDA_def (c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    slopeNashClaimedPriceDA c cardG cardL totalD =
      ((cardL : ℝ) / ((cardL : ℝ) + 1)) * (((cardG : ℝ) - 1) / ((cardG : ℝ) - 2)) *
        (c / (cardG : ℝ)) * totalD := rfl

/-- Claimed real-time clearing price from `\eqref{strat_eqbm_wout_mpm_slope_eq.c}`:
$\lambda^r = \frac{|\mathcal{G}|-1}{|\mathcal{G}|-2}\frac{c}{|\mathcal{G}|}d$. -/
noncomputable def slopeNashClaimedPriceRT (c : ℝ) (cardG : ℕ) (totalD : ℝ) : ℝ :=
  (((cardG : ℝ) - 1) / ((cardG : ℝ) - 2)) * (c / (cardG : ℝ)) * totalD

/-- Definitional unfolding of `slopeNashClaimedPriceRT`. -/
theorem slopeNashClaimedPriceRT_def (c : ℝ) (cardG : ℕ) (totalD : ℝ) :
    slopeNashClaimedPriceRT c cardG totalD =
      (((cardG : ℝ) - 1) / ((cardG : ℝ) - 2)) * (c / (cardG : ℝ)) * totalD := rfl

end SlopeTwoStageNash

end Papers.arxiv_2308_05570
