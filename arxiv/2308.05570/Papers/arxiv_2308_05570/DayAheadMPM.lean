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

public import Papers.arxiv_2308_05570.StandardMarket

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Day-Ahead Market Power Mitigation Policy (Section 4.2 & Appendices F–G)

This module formalizes Section 4.2 and Appendices F–G of
*Intercept Function and Quantity Bidding in Two-stage Electricity Market with Market Power
Mitigation* (`arXiv:2308.05570`), modeling a system-level day-ahead default-bid MPM policy where
generators are dispatched truthfully in the day-ahead stage via $g_j^d = c_j^{-1}\lambda^d$
(`\eqref{da_true_dispatch}`) and $\lambda^d = \frac{d^d}{\sum_k c_k^{-1}}$
(`\eqref{da_true_prc}`), while bidding intercept functions $\beta_j^r$ in real time.

## Main declarations

- `Papers.arxiv_2308_05570.daMPMPrice`, `daMPMDispatch`: truthful day-ahead clearing price
  and dispatch.
- `Papers.arxiv_2308_05570.IsDayAheadMPMCompetitiveEquilibrium`,
  `isDayAheadMPMCompetitiveEquilibrium_iff`, `exists_isDayAheadMPMCompetitiveEquilibrium`,
  `daMPMCompetitiveEquilibrium_nonunique_load_alloc`: characterization and existence of competitive
  equilibria (`\label{comp_eqbm_da_mpm}`, Appendix F), clarifying that $\beta_j^r$ (rather than
  $\beta_j^d$) equals $\frac{b^r}{\sum_k c_k^{-1}} d$ and that individual load allocations $d_l^d$
  remain non-unique when $|\mathcal{L}| \ge 2$ (`d^d = d`, `d^r = 0`, $g_j^d = g_j^*$, $g_j^r = 0$,
  $\lambda^d = \lambda^r = \lambda^*$).
- `Papers.arxiv_2308_05570.daMPMLoadUtility`, `IsDayAheadMPMNash`,
  `isDayAheadMPMNash_iff`, `existsUnique_isDayAheadMPMNash`, `daMPMNash_bounds`,
  `daMPMNash_erratum_betaD_mismatch`: characterization, uniqueness, and Stage-2/Stage-1
  Stackelberg-Nash proof (`\label{strat_eqbm_da_mpm_thrm}`, Corollary 2, Appendix G), together
  with an explicit counterexample showing the source formula `\eqref{strat_eqbm_traditional.b2}`
  (labeled $\beta_j^d$ with $b^d$ instead of $b^r \lambda^r - g_j^r$) does not match the actual
  real-time equilibrium bid $\beta_j^r$.

## Source correspondence

Anchored to `main.tex` (Section 4.2, Appendices F–G):
- `\label{da_true_dispatch}`, `\label{da_true_prc}`.
- `\label{comp_eqbm_da_mpm}`, `\label{app_comp_eqbm_da_mpm}`.
- `\label{strat_eqbm_da_mpm_thrm}`, `\label{app_strat_eqbm_da_mpm}`.

## Formalization Notes

1. `Theorem \ref{comp_eqbm_da_mpm}` (`\eqref{comp_eqbm_da_mpm.a}`): states
   $\beta_j^d = \frac{b^d}{\sum_k c_k^{-1}} d$, whereas under DA-MPM generators are truthfully
   dispatched in day-ahead and submit intercept bids $\beta_j^r$ in real time (yielding
   $\beta_j^r = \frac{b^r}{\sum_k c_k^{-1}} d$). Also `main.tex:529` / Table 1 claim uniqueness of
   the CE whereas individual $d_l^d$ are arbitrary summing to $d$ when $|\mathcal{L}| \ge 2$
   (`daMPMCompetitiveEquilibrium_nonunique_load_alloc`).
2. `Theorem \ref{strat_eqbm_da_mpm_thrm}` (`\eqref{strat_eqbm_traditional.b2}`): states a formula
   labeled $\beta_j^d$ using $b^d$ and missing the $+\frac{1}{|\mathcal{L}|+1}$ term from
   $\lambda^r$; the true equilibrium real-time intercept bid is `daMPMNashBetaR`
   (`daMPMNash_erratum_betaD_mismatch`).
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset
open scoped BigOperators

section DayAheadMPM

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Truthful day-ahead clearing price under day-ahead MPM (`\eqref{da_true_prc}`):
$\lambda^d = \frac{d^d}{\sum_k c_k^{-1}}$. -/
noncomputable def daMPMPrice (c : G → ℝ) (totalD_da : ℝ) : ℝ :=
  totalD_da / invCostSum c

/-- Definitional unfolding of `daMPMPrice`. -/
theorem daMPMPrice_def (c : G → ℝ) (totalD_da : ℝ) :
    daMPMPrice c totalD_da = totalD_da / invCostSum c := rfl

/-- Truthful day-ahead dispatch under day-ahead MPM (`\eqref{da_true_dispatch}`):
$g_j^d = c_j^{-1} \lambda^d$. -/
noncomputable def daMPMDispatch (c : G → ℝ) (totalD_da : ℝ) (j : G) : ℝ :=
  (c j)⁻¹ * daMPMPrice c totalD_da

/-- Definitional unfolding of `daMPMDispatch`. -/
theorem daMPMDispatch_def (c : G → ℝ) (totalD_da : ℝ) (j : G) :
    daMPMDispatch c totalD_da j = (c j)⁻¹ * daMPMPrice c totalD_da := rfl

/-- Supply-demand clearing in the day-ahead stage: $\sum_j g_j^d = d^d$. -/
theorem sum_daMPMDispatch [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j) (totalD_da : ℝ) :
    ∑ j : G, daMPMDispatch c totalD_da j = totalD_da := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  simp only [daMPMDispatch_def, daMPMPrice_def, ← Finset.sum_mul, ← invCostSum_def]
  field_simp

/-- Competitive equilibrium predicate for a two-stage market with a day-ahead MPM policy
(`\label{comp_eqbm_da_mpm}`, equation `\eqref{generator_price_taking_profit_bids_da_mpm}`):
generators are dispatched truthfully in day ahead (`daMPMDispatch`) and submit price-taking
real-time intercept bids $\beta_j^r$, loads allocate $d_l^d$ price-taking, and both stages
clear. -/
def IsDayAheadMPMCompetitiveEquilibrium (c : G → ℝ) (d : L → ℝ) (br : ℝ)
    (beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) : Prop :=
  let totalD_da := ∑ l : L, d_d l
  (∀ j : G, IsMaxOn (fun b : ℝ ↦
      generatorProfit (c j) (daMPMDispatch c totalD_da j)
        (interceptDispatch br lam_r b) lam_d lam_r) Set.univ (beta_r j)) ∧
    (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
    lam_d = daMPMPrice c totalD_da ∧
    (∑ j : G, interceptDispatch br lam_r (beta_r j) = ∑ l : L, (d l - d_d l))

/-- Definitional unfolding of `IsDayAheadMPMCompetitiveEquilibrium`. -/
theorem isDayAheadMPMCompetitiveEquilibrium_def (c : G → ℝ) (d : L → ℝ) (br : ℝ)
    (beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d lam_d lam_r =
      ((∀ j : G, IsMaxOn (fun b : ℝ ↦
          generatorProfit (c j) (daMPMDispatch c (∑ l : L, d_d l) j)
            (interceptDispatch br lam_r b) lam_d lam_r) Set.univ (beta_r j)) ∧
        (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
        lam_d = daMPMPrice c (∑ l : L, d_d l) ∧
        (∑ j : G, interceptDispatch br lam_r (beta_r j) = ∑ l : L, (d l - d_d l))) := rfl

/-- Repaired characterization of competitive equilibria under a day-ahead MPM policy
(`\label{comp_eqbm_da_mpm}`, Appendix F): $(\beta^r, d^d, \lambda^d, \lambda^r)$ is a
competitive equilibrium iff $\lambda^d = \lambda^r = \frac{d}{\sum_k c_k^{-1}}$, aggregate
day-ahead load equals total demand ($\sum_l d_l^d = d$, $d^r = 0$), and each generator submits
real-time intercept $\beta_j^r = \frac{b^r}{\sum_k c_k^{-1}} d$ (so $g_j^d = g_j^*$ and
$g_j^r = 0$). -/
theorem isDayAheadMPMCompetitiveEquilibrium_iff [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (br : ℝ)
    (beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d lam_d lam_r ↔
      lam_d = socialPlannerPrice c d ∧ lam_r = socialPlannerPrice c d ∧
        (∑ l : L, d_d l = totalDemand d) ∧
        (∀ j : G, beta_r j = br * socialPlannerPrice c d) := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  rw [isDayAheadMPMCompetitiveEquilibrium_def]
  constructor
  · rintro ⟨hgen, hload, hlamd, hcr⟩
    obtain ⟨l₀⟩ := ‹Nonempty L›
    have hlam : lam_d = lam_r := by
      have hl_plus := hload l₀ (Set.mem_univ (d_d l₀ + 1))
      have hl_minus := hload l₀ (Set.mem_univ (d_d l₀ - 1))
      change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
          loadPayment (d l₀) (d_d l₀ + 1) lam_d lam_r at hl_plus
      change loadPayment (d l₀) (d_d l₀) lam_d lam_r ≤
          loadPayment (d l₀) (d_d l₀ - 1) lam_d lam_r at hl_minus
      simp only [loadPayment_def] at hl_plus hl_minus
      linarith
    set Dd := ∑ l : L, d_d l
    have hgen_tot : ∀ j : G, daMPMDispatch c Dd j + interceptDispatch br lam_r (beta_r j) =
        (c j)⁻¹ * lam_r := fun j ↦ by
      have hcj : c j ≠ 0 := (hc j).ne'
      have hquad : ∀ b : ℝ,
          generatorProfit (c j) (daMPMDispatch c Dd j) (interceptDispatch br lam_r b)
            lam_d lam_r =
            (lam_r ^ 2 / (2 * c j) + (lam_d - lam_r) * daMPMDispatch c Dd j) -
              (c j / 2) * (daMPMDispatch c Dd j + interceptDispatch br lam_r b -
                (c j)⁻¹ * lam_r) ^ 2 := fun b ↦ by
        simp only [generatorProfit_def, interceptDispatch_def]
        field_simp
        ring
      let bstar := br * lam_r - ((c j)⁻¹ * lam_r - daMPMDispatch c Dd j)
      have hopt := hgen j (Set.mem_univ bstar)
      change generatorProfit (c j) (daMPMDispatch c Dd j) (interceptDispatch br lam_r bstar)
          lam_d lam_r ≤
        generatorProfit (c j) (daMPMDispatch c Dd j) (interceptDispatch br lam_r (beta_r j))
          lam_d lam_r at hopt
      rw [hquad bstar, hquad (beta_r j)] at hopt
      have hbstar : daMPMDispatch c Dd j + interceptDispatch br lam_r bstar -
          (c j)⁻¹ * lam_r = 0 := by
        simp only [interceptDispatch_def, bstar]; ring
      rw [hbstar, zero_pow two_ne_zero, mul_zero, sub_zero] at hopt
      have hsq_le : (c j / 2) * (daMPMDispatch c Dd j +
          interceptDispatch br lam_r (beta_r j) - (c j)⁻¹ * lam_r) ^ 2 ≤ 0 := by linarith
      have hsq_ge : 0 ≤ (c j / 2) * (daMPMDispatch c Dd j +
          interceptDispatch br lam_r (beta_r j) - (c j)⁻¹ * lam_r) ^ 2 :=
        mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      have hsq0 : (c j / 2) * (daMPMDispatch c Dd j +
          interceptDispatch br lam_r (beta_r j) - (c j)⁻¹ * lam_r) ^ 2 = 0 :=
        le_antisymm hsq_le hsq_ge
      rcases mul_eq_zero.mp hsq0 with hc0 | hsq
      · exact absurd hc0 (half_pos (hc j)).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hlamr : lam_r = socialPlannerPrice c d := by
      have hsum_tot := congrArg₂ (· + ·) (sum_daMPMDispatch hc Dd) hcr
      have hsum_lhs : ∑ j : G, daMPMDispatch c Dd j +
          ∑ j : G, interceptDispatch br lam_r (beta_r j) =
          ∑ j : G, (c j)⁻¹ * lam_r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hgen_tot j
      have hsum_rhs : Dd + ∑ l : L, (d l - d_d l) = totalDemand d := by
        simp only [Dd, Finset.sum_sub_distrib, totalDemand_def]; ring
      rw [hsum_lhs, hsum_rhs, ← Finset.sum_mul, ← invCostSum_def] at hsum_tot
      rw [socialPlannerPrice_def]
      field_simp
      linarith
    have hDd : Dd = totalDemand d := by
      have hlam_eq : lam_d = socialPlannerPrice c d := hlam.trans hlamr
      rw [hlamd, daMPMPrice_def, socialPlannerPrice_def] at hlam_eq
      exact mul_right_cancel₀ (inv_ne_zero hS) (by simpa [div_eq_mul_inv] using hlam_eq)
    refine ⟨hlam.trans hlamr, hlamr, hDd, fun j ↦ ?_⟩
    have hj := hgen_tot j
    rw [daMPMDispatch_def, hDd, daMPMPrice_def, ← socialPlannerPrice_def, hlamr,
      interceptDispatch_def] at hj
    linarith
  · rintro ⟨rfl, rfl, hDd, hbeta⟩
    refine ⟨fun j b _ ↦ ?_, fun l x _ ↦ ?_, ?_, ?_⟩
    · change generatorProfit (c j) (daMPMDispatch c (∑ l : L, d_d l) j)
          (interceptDispatch br (socialPlannerPrice c d) b)
          (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        generatorProfit (c j) (daMPMDispatch c (∑ l : L, d_d l) j)
          (interceptDispatch br (socialPlannerPrice c d) (beta_r j))
          (socialPlannerPrice c d) (socialPlannerPrice c d)
      have hcj : c j ≠ 0 := (hc j).ne'
      have hquad : ∀ b0 : ℝ,
          generatorProfit (c j) (daMPMDispatch c (∑ l : L, d_d l) j)
              (interceptDispatch br (socialPlannerPrice c d) b0)
              (socialPlannerPrice c d) (socialPlannerPrice c d) =
            (socialPlannerPrice c d) ^ 2 / (2 * c j) -
              (c j / 2) * (daMPMDispatch c (∑ l : L, d_d l) j +
                interceptDispatch br (socialPlannerPrice c d) b0 -
                (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := fun b0 ↦ by
        simp only [generatorProfit_def, interceptDispatch_def]
        field_simp
        ring
      rw [hquad b, hquad (beta_r j)]
      have hopt : daMPMDispatch c (∑ l : L, d_d l) j +
          interceptDispatch br (socialPlannerPrice c d) (beta_r j) -
          (c j)⁻¹ * socialPlannerPrice c d = 0 := by
        rw [daMPMDispatch_def, hDd, daMPMPrice_def, ← socialPlannerPrice_def,
          interceptDispatch_def, hbeta j]
        ring
      rw [hopt, zero_pow two_ne_zero, mul_zero, sub_zero]
      have hnn : 0 ≤ (c j / 2) * (daMPMDispatch c (∑ l : L, d_d l) j +
          interceptDispatch br (socialPlannerPrice c d) b -
          (c j)⁻¹ * socialPlannerPrice c d) ^ 2 := mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
      linarith
    · change loadPayment (d l) (d_d l) (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        loadPayment (d l) x (socialPlannerPrice c d) (socialPlannerPrice c d)
      simp only [loadPayment_def]
      linarith
    · rw [hDd, daMPMPrice_def, socialPlannerPrice_def]
    · have hzero : ∀ j : G,
          interceptDispatch br (socialPlannerPrice c d) (beta_r j) = 0 := fun j ↦ by
        rw [interceptDispatch_def, hbeta j, sub_self]
      simp_rw [hzero, Finset.sum_const_zero, Finset.sum_sub_distrib, hDd, totalDemand_def, sub_self]

/-- Existence of a competitive equilibrium under a day-ahead MPM policy. -/
theorem exists_isDayAheadMPMCompetitiveEquilibrium [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (br : ℝ) :
    ∃ beta_r : G → ℝ, ∃ d_d : L → ℝ, ∃ lam_d lam_r : ℝ,
      IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d lam_d lam_r := by
  refine ⟨fun _ ↦ br * socialPlannerPrice c d, d, socialPlannerPrice c d,
    socialPlannerPrice c d, ?_⟩
  rw [isDayAheadMPMCompetitiveEquilibrium_iff hc d br]
  exact ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Non-uniqueness counterexample to `main.tex:529` / Table 1: whenever $|\mathcal{L}| \ge 2$
(e.g. `Fin 2`), distinct individual load allocations `d_d` and `d_d'` with equal total day-ahead
demand $\sum_l d_l^d = d$ both yield valid DA-MPM competitive equilibria. -/
theorem daMPMCompetitiveEquilibrium_nonunique_load_alloc [Nonempty G] {c : G → ℝ}
    (hc : ∀ j, 0 < c j) (d : Fin 2 → ℝ) (br : ℝ) :
    let beta_r : G → ℝ := fun _ ↦ br * socialPlannerPrice c d
    let lam := socialPlannerPrice c d
    let d_d1 : Fin 2 → ℝ := fun l ↦ if l = 0 then totalDemand d else 0
    let d_d2 : Fin 2 → ℝ := fun l ↦ if l = 0 then 0 else totalDemand d
    IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d1 lam lam ∧
      IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d2 lam lam ∧
      (totalDemand d ≠ 0 → d_d1 ≠ d_d2) := by
  dsimp only
  have h1 : IsDayAheadMPMCompetitiveEquilibrium c d br
      (fun _ ↦ br * socialPlannerPrice c d) (fun l ↦ if l = 0 then totalDemand d else 0)
      (socialPlannerPrice c d) (socialPlannerPrice c d) := by
    rw [isDayAheadMPMCompetitiveEquilibrium_iff hc d br]
    refine ⟨rfl, rfl, ?_, fun _ ↦ rfl⟩
    simp
  have h2 : IsDayAheadMPMCompetitiveEquilibrium c d br
      (fun _ ↦ br * socialPlannerPrice c d) (fun l ↦ if l = 0 then 0 else totalDemand d)
      (socialPlannerPrice c d) (socialPlannerPrice c d) := by
    rw [isDayAheadMPMCompetitiveEquilibrium_iff hc d br]
    refine ⟨rfl, rfl, ?_, fun _ ↦ rfl⟩
    simp
  refine ⟨h1, h2, fun hne heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  simp only [↓reduceIte] at h0
  exact hne h0

/-- Social-planner alignment of any competitive equilibrium under DA-MPM: total dispatch equals
`socialPlannerDispatch c d`, real-time
dispatches vanish, and social cost, aggregate profit, and aggregate payment match the social
planner benchmark. -/
theorem daMPMCompetitiveEquilibrium_socialPlanner_alignment [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) {d : L → ℝ} {br : ℝ} {beta_r : G → ℝ}
    {d_d : L → ℝ} {lam_d lam_r : ℝ}
    (heq : IsDayAheadMPMCompetitiveEquilibrium c d br beta_r d_d lam_d lam_r) :
    (∀ j : G, daMPMDispatch c (∑ l : L, d_d l) j = socialPlannerDispatch c d j) ∧
      (∀ j : G, interceptDispatch br lam_r (beta_r j) = 0) ∧
      socialCost c (fun j ↦
        daMPMDispatch c (∑ l : L, d_d l) j + interceptDispatch br lam_r (beta_r j)) =
        socialPlannerOptimalCost c d ∧
      aggregateProfit c (daMPMDispatch c (∑ l : L, d_d l))
        (fun j ↦ interceptDispatch br lam_r (beta_r j)) lam_d lam_r =
        socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r = (totalDemand d) ^ 2 / invCostSum c := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  obtain ⟨rfl, rfl, hDd, hbeta⟩ :=
    (isDayAheadMPMCompetitiveEquilibrium_iff hc d br beta_r d_d lam_d lam_r).mp heq
  have hgd : ∀ j : G, daMPMDispatch c (∑ l : L, d_d l) j = socialPlannerDispatch c d j := fun j ↦ by
    rw [daMPMDispatch_def, hDd, daMPMPrice_def, socialPlannerDispatch_def]
    ring
  have hgr : ∀ j : G, interceptDispatch br (socialPlannerPrice c d) (beta_r j) = 0 := fun j ↦ by
    rw [interceptDispatch_def, hbeta j, sub_self]
  refine ⟨hgd, hgr, ?_, ?_, ?_⟩
  · have hfun : (fun j : G ↦
        daMPMDispatch c (∑ l : L, d_d l) j +
          interceptDispatch br (socialPlannerPrice c d) (beta_r j)) =
        socialPlannerDispatch c d := funext fun j ↦ by rw [hgd j, hgr j, add_zero]
    rw [hfun, socialCost_socialPlannerDispatch hc d]
  · simp only [aggregateProfit_def, generatorProfit_def]
    have hterm : ∀ j : G,
        socialPlannerPrice c d * interceptDispatch br (socialPlannerPrice c d) (beta_r j) +
          socialPlannerPrice c d * daMPMDispatch c (∑ l : L, d_d l) j -
          c j / 2 * (daMPMDispatch c (∑ l : L, d_d l) j +
            interceptDispatch br (socialPlannerPrice c d) (beta_r j)) ^ 2 =
          socialPlannerPrice c d * socialPlannerDispatch c d j -
            c j / 2 * (socialPlannerDispatch c d j) ^ 2 := fun j ↦ by
      rw [hgd j, hgr j]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_socialPlannerDispatch hc d,
      ← socialCost_def, socialCost_socialPlannerDispatch hc d, socialPlannerPrice_def,
      socialPlannerOptimalCost_def]
    ring
  · simp only [aggregatePayment_def, loadPayment_def]
    have hterm : ∀ l : L,
        socialPlannerPrice c d * d_d l + socialPlannerPrice c d * (d l - d_d l) =
          socialPlannerPrice c d * d l := fun l ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, ← totalDemand_def, socialPlannerPrice_def]
    ring

/-- Explicit counterexample witnessing the intercept part of Erratum 1 on
`Theorem \ref{comp_eqbm_da_mpm}` (`\eqref{comp_eqbm_da_mpm.a}`): for $|\mathcal{G}| = 2$,
$|\mathcal{L}| = 1$, $c_j = 1$, $d_1 = 1$, $b^d = 2$, $b^r = 1$, the source formula
$\frac{b^d}{\sum_k c_k^{-1}} d = 1$ (labeled $\beta_j^d$ even though generators do not submit
$\beta^d$ under DA-MPM) differs from the true real-time CE intercept
$\frac{b^r}{\sum_k c_k^{-1}} d = 1/2$, and substituting it into $\beta_j^r$ violates
`IsDayAheadMPMCompetitiveEquilibrium`. -/
theorem daMPMCompetitiveEquilibrium_erratum_betaD_mismatch :
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let bd : ℝ := 2
    let br : ℝ := 1
    let betaD_source : Fin 2 → ℝ := fun _ ↦ bd / invCostSum c * totalDemand d
    betaD_source 0 = 1 ∧
      br * socialPlannerPrice c d = 1 / 2 ∧
      ¬ IsDayAheadMPMCompetitiveEquilibrium c d br betaD_source d
        (socialPlannerPrice c d) (socialPlannerPrice c d) := by
  dsimp only
  have hc : ∀ j : Fin 2, (0 : ℝ) < (1 : ℝ) := fun _ ↦ one_pos
  have heval : (2 : ℝ) / invCostSum (fun _ : Fin 2 ↦ (1 : ℝ)) * totalDemand (fun _ : Fin 1 ↦ 1) =
      1 := by
    simp [invCostSum_def, totalDemand_def]
  have hsp : socialPlannerPrice (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ 1) = 1 / 2 := by
    simp [socialPlannerPrice_def, invCostSum_def, totalDemand_def]
  refine ⟨heval, by rw [hsp]; norm_num, fun heq ↦ ?_⟩
  obtain ⟨-, -, -, hbr⟩ :=
    (isDayAheadMPMCompetitiveEquilibrium_iff hc (fun _ : Fin 1 ↦ 1) 1 _ _ _ _).mp heq
  have h0 := hbr 0
  rw [heval, hsp] at h0
  norm_num at h0

/-- Aggregate equilibrium day-ahead demand $d^d$ under DA-MPM. -/
noncomputable def daMPMTotalDA (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) : ℝ :=
  (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) * totalD

/-- Definitional unfolding of `daMPMTotalDA`. -/
theorem daMPMTotalDA_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) :
    daMPMTotalDA br c cardL totalD =
      (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) * totalD := rfl

/-- Aggregate equilibrium real-time demand $d^r$ under DA-MPM. -/
noncomputable def daMPMTotalRT (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) : ℝ :=
  invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c) * totalD

/-- Definitional unfolding of `daMPMTotalRT`. -/
theorem daMPMTotalRT_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) :
    daMPMTotalRT br c cardL totalD =
      invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c) * totalD := rfl

/-- Equilibrium day-ahead dispatch $g_j^d$ under DA-MPM (`\eqref{strat_eqbm_traditional.a}`). -/
noncomputable def daMPMNashGD (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) : ℝ :=
  (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) *
    socialPlannerDispatch c (fun _ : Unit ↦ totalD) j

/-- Definitional unfolding of `daMPMNashGD`. -/
theorem daMPMNashGD_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) :
    daMPMNashGD br c cardL totalD j =
      (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) *
        socialPlannerDispatch c (fun _ : Unit ↦ totalD) j := rfl

/-- Equilibrium real-time dispatch $g_j^r$ under DA-MPM (`\eqref{strat_eqbm_traditional.b1}`). -/
noncomputable def daMPMNashGR (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) : ℝ :=
  (augCost br (Fintype.card G) (c j))⁻¹ / ((cardL : ℝ) + 1) * (totalD / invCostSum c)

/-- Definitional unfolding of `daMPMNashGR`. -/
theorem daMPMNashGR_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) :
    daMPMNashGR br c cardL totalD j =
      (augCost br (Fintype.card G) (c j))⁻¹ / ((cardL : ℝ) + 1) * (totalD / invCostSum c) := rfl

/-- True equilibrium real-time intercept bid $\beta_j^r = b^r \lambda^r - g_j^r$ under DA-MPM,
repairing `\eqref{strat_eqbm_traditional.b2}` (which had $b^d$ instead of $b^r$ and omitted the
$+\frac{1}{|\mathcal{L}|+1}$ term in $\lambda^r$). -/
noncomputable def daMPMNashBetaR (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) : ℝ :=
  (br * (1 + 1 / ((cardL : ℝ) + 1) - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) -
    (augCost br (Fintype.card G) (c j))⁻¹ / ((cardL : ℝ) + 1)) * (totalD / invCostSum c)

/-- Definitional unfolding of `daMPMNashBetaR`. -/
theorem daMPMNashBetaR_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) (j : G) :
    daMPMNashBetaR br c cardL totalD j =
      (br * (1 + 1 / ((cardL : ℝ) + 1) -
          invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) -
        (augCost br (Fintype.card G) (c j))⁻¹ / ((cardL : ℝ) + 1)) *
        (totalD / invCostSum c) := rfl

/-- Equilibrium day-ahead demand $d_l^d$ of load $l$ under DA-MPM
(`\eqref{strat_eqbm_traditional.e}`). -/
noncomputable def daMPMNashLoadDA (br : ℝ) (c : G → ℝ) (cardL : ℕ) (d : L → ℝ) (l : L) : ℝ :=
  d l + (totalDemand d / ((cardL : ℝ) + 1) - d l) * (invAugCostSum br c / invCostSum c)

/-- Definitional unfolding of `daMPMNashLoadDA`. -/
theorem daMPMNashLoadDA_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (d : L → ℝ) (l : L) :
    daMPMNashLoadDA br c cardL d l =
      d l + (totalDemand d / ((cardL : ℝ) + 1) - d l) *
        (invAugCostSum br c / invCostSum c) := rfl

/-- Equilibrium day-ahead clearing price $\lambda^d$ under DA-MPM
(`\eqref{strat_eqbm_traditional.d}`). -/
noncomputable def daMPMNashPriceDA (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) : ℝ :=
  (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) * (totalD / invCostSum c)

/-- Definitional unfolding of `daMPMNashPriceDA`. -/
theorem daMPMNashPriceDA_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) :
    daMPMNashPriceDA br c cardL totalD =
      (1 - invAugCostSum br c / (((cardL : ℝ) + 1) * invCostSum c)) *
        (totalD / invCostSum c) := rfl

/-- Equilibrium real-time clearing price $\lambda^r$ under DA-MPM
(`\eqref{strat_eqbm_traditional.f}`). -/
noncomputable def daMPMNashPriceRT (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) : ℝ :=
  daMPMNashPriceDA br c cardL totalD + (1 / ((cardL : ℝ) + 1)) * (totalD / invCostSum c)

/-- Definitional unfolding of `daMPMNashPriceRT`. -/
theorem daMPMNashPriceRT_def (br : ℝ) (c : G → ℝ) (cardL : ℕ) (totalD : ℝ) :
    daMPMNashPriceRT br c cardL totalD =
      daMPMNashPriceDA br c cardL totalD + (1 / ((cardL : ℝ) + 1)) * (totalD / invCostSum c) := rfl

/-- Stackelberg-Nash real-time price as a function of total day-ahead demand `D_d` under DA-MPM
(`\eqref{price_dispatch_real_time_startegic_thrm}`):
$\lambda^r = \frac{d^r}{\sum_k C_k^{-1}} + \frac{d^d}{\sum_k c_k^{-1}}$. -/
theorem daMPM_subgame_price {c : G → ℝ} (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (totalD D_d : ℝ) :
    augPrice (fun j ↦ c j) (daMPMDispatch c D_d) br (totalD - D_d) =
      (totalD - D_d) / invAugCostSum br c + D_d / invCostSum c := by
  have hS : invCostSum c ≠ 0 := by
    have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
    exact (@invCostSum_pos G _ hne c hc).ne'
  have hSC : invAugCostSum br c ≠ 0 := (invAugCostSum_pos hbr hc hG).ne'
  rw [augPrice_def]
  have hterm : ∀ j : G, c j * daMPMDispatch c D_d j / augCost br (Fintype.card G) (c j) =
      (D_d / invCostSum c) * (augCost br (Fintype.card G) (c j))⁻¹ := fun j ↦ by
    have hcj : c j ≠ 0 := (hc j).ne'
    rw [daMPMDispatch_def, daMPMPrice_def]
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, ← invAugCostSum_def]
  field_simp

/-- Stackelberg-Nash real-time dispatch under DA-MPM
(`\eqref{price_dispatch_real_time_startegic_thrm}`):
$g_j^r = \frac{1}{C_j} \frac{d^r}{\sum_k C_k^{-1}}$. -/
theorem daMPM_subgame_dispatch {c : G → ℝ} (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (totalD D_d : ℝ) (j : G) :
    augDispatch (fun k ↦ c k) (daMPMDispatch c D_d) br (totalD - D_d) j =
      (totalD - D_d) / invAugCostSum br c / augCost br (Fintype.card G) (c j) := by
  have hcj : c j ≠ 0 := (hc j).ne'
  rw [augDispatch_def, daMPM_subgame_price hc hbr hG, daMPMDispatch_def, daMPMPrice_def]
  field_simp
  ring

/-- Leader utility for load `l : L` in the DA-MPM Stackelberg-Nash game
(`\eqref{load_payment_startegic_thrm}`): each load anticipates truthful day-ahead clearing
(`daMPMPrice`) and the given real-time price functional `rtPrice (∑ m, d_d m)`. -/
noncomputable def daMPMLoadUtility (c : G → ℝ) (d : L → ℝ) (rtPrice : ℝ → ℝ)
    (l : L) (d_d : L → ℝ) : ℝ :=
  -loadPayment (d l) (d_d l) (daMPMPrice c (∑ m : L, d_d m)) (rtPrice (∑ m : L, d_d m))

/-- Definitional unfolding of `daMPMLoadUtility`. -/
theorem daMPMLoadUtility_def (c : G → ℝ) (d : L → ℝ) (rtPrice : ℝ → ℝ)
    (l : L) (d_d : L → ℝ) :
    daMPMLoadUtility c d rtPrice l d_d =
      -loadPayment (d l) (d_d l) (daMPMPrice c (∑ m : L, d_d m))
        (rtPrice (∑ m : L, d_d m)) := rfl

/-- Stackelberg-Nash equilibrium under a day-ahead MPM policy:
the follower real-time subgame solver `(rtDispatch, rtPrice)` achieves real-time subgame Nash
optimality given `daMPMDispatch c D_d` for every day-ahead demand `D_d`, and the load leader
profile `d_d : L → ℝ` is a Nash equilibrium (`GameTheory.IsNashEquilibrium`) under
`daMPMLoadUtility`. -/
def IsDayAheadMPMNash [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (br : ℝ)
    (rtDispatch : ℝ → G → ℝ) (rtPrice : ℝ → ℝ) (d_d : L → ℝ) : Prop :=
  (∀ D_d : ℝ,
    let d_r := totalDemand d - D_d
    let beta_r : G → ℝ := fun j ↦ interceptDispatch br (rtPrice D_d) (rtDispatch D_d j)
    IsRealTimeSubgameNash c (daMPMDispatch c D_d) br d_r beta_r ∧
      rtPrice D_d = clearingPrice br d_r beta_r) ∧
    GameTheory.IsNashEquilibrium (daMPMLoadUtility c d rtPrice) d_d

/-- Definitional unfolding of `IsDayAheadMPMNash`. -/
theorem isDayAheadMPMNash_def [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (br : ℝ)
    (rtDispatch : ℝ → G → ℝ) (rtPrice : ℝ → ℝ) (d_d : L → ℝ) :
    IsDayAheadMPMNash c d br rtDispatch rtPrice d_d =
      ((∀ D_d : ℝ,
        let d_r := totalDemand d - D_d
        let beta_r : G → ℝ := fun j ↦ interceptDispatch br (rtPrice D_d) (rtDispatch D_d j)
        IsRealTimeSubgameNash c (daMPMDispatch c D_d) br d_r beta_r ∧
          rtPrice D_d = clearingPrice br d_r beta_r) ∧
        GameTheory.IsNashEquilibrium (daMPMLoadUtility c d rtPrice) d_d) :=
  rfl

/-- Strict comparison `invAugCostSum br c < invCostSum c` and strict positivity when `br > 0`,
`c_j > 0`, and `|G| > 1`. -/
theorem invAugCostSum_lt_invCostSum {br : ℝ} (hbr : 0 < br) {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (hG : 1 < Fintype.card G) :
    0 < invAugCostSum br c ∧ invAugCostSum br c < invCostSum c := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hpos := invAugCostSum_pos hbr hc hG
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card G : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  have hlt_j : ∀ j : G, (augCost br (Fintype.card G) (c j))⁻¹ < (c j)⁻¹ := fun j ↦ by
    rw [augCost_def]
    refine inv_strictAnti₀ (hc j) ?_
    have hadd : 0 < 1 / (br * ((Fintype.card G : ℝ) - 1)) := by positivity
    linarith
  refine ⟨hpos, ?_⟩
  exact Finset.sum_lt_sum (fun j _ ↦ (hlt_j j).le)
    ⟨Classical.arbitrary G, Finset.mem_univ _, hlt_j _⟩

/-- Full characterization and uniqueness of the Stackelberg-Nash equilibrium under a day-ahead
MPM policy (`\label{strat_eqbm_da_mpm_thrm}`, Appendix G): when `|G| > 1`, `c_j > 0`, `br > 0`,
and `L` is nonempty, `(rtDispatch, rtPrice, d_d)` is a Stackelberg-Nash equilibrium iff
`rtDispatch D_d = augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d)`,
`rtPrice D_d = augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d)`, and
`d_d l = daMPMNashLoadDA br c (Fintype.card L) d l`. -/
theorem isDayAheadMPMNash_iff [DecidableEq G] [DecidableEq L] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (rtDispatch : ℝ → G → ℝ) (rtPrice : ℝ → ℝ) (d_d : L → ℝ) :
    IsDayAheadMPMNash c d br rtDispatch rtPrice d_d ↔
      (∀ D_d : ℝ, rtDispatch D_d = augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d)) ∧
      (∀ D_d : ℝ, rtPrice D_d = augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d)) ∧
      (∀ l : L, d_d l = daMPMNashLoadDA br c (Fintype.card L) d l) := by
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hLne : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hL1ne : (Fintype.card L : ℝ) + 1 ≠ 0 := by positivity
  have hbrne : br ≠ 0 := hbr.ne'
  have hSpos : 0 < invCostSum c := invCostSum_pos hc
  have hSne : invCostSum c ≠ 0 := hSpos.ne'
  have hSCpos : 0 < invAugCostSum br c := invAugCostSum_pos hbr hc hG
  have hSCne : invAugCostSum br c ≠ 0 := hSCpos.ne'
  have hpay_expand : ∀ (l : L) (dd : L → ℝ) (δ : ℝ),
      let Dd := ∑ m : L, dd m
      let Dd' := ∑ m : L, Function.update dd l (dd l + δ) m
      let lam_d := daMPMPrice c Dd
      let lam_d' := daMPMPrice c Dd'
      let lam_r := augPrice c (daMPMDispatch c Dd) br (totalDemand d - Dd)
      let lam_r' := augPrice c (daMPMDispatch c Dd') br (totalDemand d - Dd')
      let Lload := lam_d - lam_r + d l / invCostSum c - (d l - dd l) / invAugCostSum br c
      let Qload := 1 / invAugCostSum br c
      (-loadPayment (d l) (Function.update dd l (dd l + δ) l) lam_d' lam_r') -
        (-loadPayment (d l) (dd l) lam_d lam_r) =
          -(Lload * δ + Qload * δ ^ 2) := by
    intro l dd δ
    dsimp only
    have hsum_upd : ∑ m : L, Function.update dd l (dd l + δ) m = (∑ m : L, dd m) + δ := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update dd l (dd l + δ)) (Finset.mem_univ l),
        Function.update_self, ← Finset.add_sum_erase Finset.univ dd (Finset.mem_univ l)]
      have hrest : ∑ m ∈ Finset.univ.erase l, Function.update dd l (dd l + δ) m =
          ∑ m ∈ Finset.univ.erase l, dd m :=
        Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hrest]; ring
    rw [hsum_upd, daMPM_subgame_price hc hbr hG, daMPM_subgame_price hc hbr hG]
    simp only [loadPayment_def, Function.update_self, daMPMPrice_def]
    field_simp
    ring
  rw [isDayAheadMPMNash_def]
  constructor
  · rintro ⟨hrt, hlead⟩
    have hrt_eq : ∀ D_d : ℝ,
        rtDispatch D_d = augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) ∧
        rtPrice D_d = augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d) := by
      intro D_d
      rcases hrt D_d with ⟨hsub, hpr⟩
      have hbeta := (isRealTimeSubgameNash_iff hc (daMPMDispatch c D_d) hbr hG
        (totalDemand d - D_d) _).mp hsub
      have hclear : clearingPrice br (totalDemand d - D_d)
          (fun j ↦ interceptDispatch br (rtPrice D_d) (rtDispatch D_d j)) =
          augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d) := by
        refine ((@clearingPrice_iff G _ hneG br hbrne (totalDemand d - D_d) _ _).mp ?_).symm
        have hterm : ∀ k : G,
            interceptDispatch br (augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d))
              (interceptDispatch br (rtPrice D_d) (rtDispatch D_d k)) =
            augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) k := fun k ↦ by
          have hk := hbeta k
          simp only [interceptDispatch_def] at hk ⊢
          linarith
        simp_rw [hterm]
        exact sum_augDispatch (daMPMDispatch c D_d) hc hbr hG (totalDemand d - D_d)
      have hp : rtPrice D_d = augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d) :=
        hpr.trans hclear
      refine ⟨funext fun j ↦ ?_, hp⟩
      have hj := hbeta j
      simp only [interceptDispatch_def] at hj
      rw [hp] at hj
      linarith
    have hrtD_fun : rtDispatch = fun D_d ↦
        augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) :=
      funext fun D_d ↦ (hrt_eq D_d).1
    have hrtP_fun : rtPrice = fun D_d ↦
        augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d) :=
      funext fun D_d ↦ (hrt_eq D_d).2
    rw [hrtP_fun, GameTheory.isNashEquilibrium_iff] at hlead
    set Dd := ∑ m : L, d_d m
    have hload_foc : ∀ l : L,
        daMPMPrice c Dd - augPrice c (daMPMDispatch c Dd) br (totalDemand d - Dd) +
          d l / invCostSum c - (d l - d_d l) / invAugCostSum br c = 0 := by
      intro l
      set Lload := daMPMPrice c Dd - augPrice c (daMPMDispatch c Dd) br (totalDemand d - Dd) +
          d l / invCostSum c - (d l - d_d l) / invAugCostSum br c
      set Qload := 1 / invAugCostSum br c
      have hQpos : 0 < Qload := by positivity
      have hle : ∀ δ : ℝ, -(Lload * δ) ≤ Qload * δ ^ 2 := fun δ ↦ by
        have hne_l := hlead l (d_d l + δ)
        rw [daMPMLoadUtility_def, daMPMLoadUtility_def] at hne_l
        have hexp := hpay_expand l d_d δ
        dsimp only at hexp hne_l
        linarith
      by_contra hne0
      have h := hle (-Lload / (2 * Qload))
      have hcontra : -(Lload * (-Lload / (2 * Qload))) - Qload * (-Lload / (2 * Qload)) ^ 2 =
          Lload ^ 2 / (4 * Qload) := by
        have hQne : Qload ≠ 0 := hQpos.ne'
        field_simp; ring
      have hpos : 0 < Lload ^ 2 / (4 * Qload) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
      linarith
    have hsum_foc : (Fintype.card L : ℝ) *
        (daMPMPrice c Dd - augPrice c (daMPMDispatch c Dd) br (totalDemand d - Dd)) +
        totalDemand d / invCostSum c - (totalDemand d - Dd) / invAugCostSum br c = 0 := by
      have h := Finset.sum_eq_zero (s := (Finset.univ : Finset L)) fun l _ ↦ hload_foc l
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.sum_div] at h
      rw [← totalDemand_def] at h
      change _ = 0 at h
      linarith
    rw [daMPM_subgame_price hc hbr hG, daMPMPrice_def] at hsum_foc
    have hDd_eq : Dd = daMPMTotalDA br c (Fintype.card L) (totalDemand d) := by
      rw [daMPMTotalDA_def]
      field_simp at hsum_foc ⊢
      linarith
    refine ⟨fun D_d ↦ (hrt_eq D_d).1, fun D_d ↦ (hrt_eq D_d).2, fun l ↦ ?_⟩
    have hl' := hload_foc l
    rw [daMPM_subgame_price hc hbr hG, daMPMPrice_def, hDd_eq, daMPMTotalDA_def] at hl'
    have hstep : -((totalDemand d * (invAugCostSum br c / ((Fintype.card L : ℝ) + 1) /
        invCostSum c)) / invAugCostSum br c) +
        d l / invCostSum c - (d l - d_d l) / invAugCostSum br c = 0 := by
      calc
        -((totalDemand d * (invAugCostSum br c / ((Fintype.card L : ℝ) + 1) /
            invCostSum c)) / invAugCostSum br c) +
            d l / invCostSum c - (d l - d_d l) / invAugCostSum br c
          = (1 - invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c)) *
              totalDemand d / invCostSum c -
            ((totalDemand d - (1 - invAugCostSum br c /
              (((Fintype.card L : ℝ) + 1) * invCostSum c)) * totalDemand d) / invAugCostSum br c +
              (1 - invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c)) *
              totalDemand d / invCostSum c) +
            d l / invCostSum c - (d l - d_d l) / invAugCostSum br c := by
              field_simp; ring
        _ = 0 := hl'
    rw [daMPMNashLoadDA_def]
    have hl'' : d_d l = d l + (totalDemand d / ((Fintype.card L : ℝ) + 1) - d l) *
        (invAugCostSum br c / invCostSum c) := by
      have hsc_inv : (totalDemand d * (invAugCostSum br c / ((Fintype.card L : ℝ) + 1) /
          invCostSum c)) / invAugCostSum br c =
          totalDemand d / (((Fintype.card L : ℝ) + 1) * invCostSum c) := by
        field_simp
      rw [hsc_inv] at hstep
      have hdiff : (d l - d_d l) / invAugCostSum br c =
          d l / invCostSum c - totalDemand d / (((Fintype.card L : ℝ) + 1) * invCostSum c) := by
        linarith
      have heq : (d l - d_d l) / invAugCostSum br c * invAugCostSum br c =
          (d l / invCostSum c - totalDemand d / (((Fintype.card L : ℝ) + 1) * invCostSum c)) *
            invAugCostSum br c := congrArg (· * invAugCostSum br c) hdiff
      field_simp at heq ⊢
      linarith
    exact hl''
  · rintro ⟨hrtD, hrtP, hdd⟩
    have hrtD_fun : rtDispatch = fun D_d ↦
        augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) := funext hrtD
    have hrtP_fun : rtPrice = fun D_d ↦
        augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d) := funext hrtP
    rw [hrtD_fun, hrtP_fun]
    refine ⟨fun D_d ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      refine (isRealTimeSubgameNash_iff hc (daMPMDispatch c D_d) hbr hG
        (totalDemand d - D_d) _).mpr fun j ↦ ?_
      simp only [interceptDispatch_def]
    · refine (@clearingPrice_iff G _ hneG br hbrne (totalDemand d - D_d) _
        (augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d))).mp ?_
      have hterm : ∀ k : G,
          interceptDispatch br (augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d))
            (interceptDispatch br (augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d))
              (augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) k)) =
            augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d) k := fun k ↦ by
        simp only [interceptDispatch_def]; ring
      simp_rw [hterm]
      exact sum_augDispatch (daMPMDispatch c D_d) hc hbr hG (totalDemand d - D_d)
    · rw [GameTheory.isNashEquilibrium_iff]
      intro l y
      rw [daMPMLoadUtility_def, daMPMLoadUtility_def]
      have hexp := hpay_expand l d_d (y - d_d l)
      dsimp only at hexp
      have hupd : Function.update d_d l (d_d l + (y - d_d l)) = Function.update d_d l y := by
        ext m; simp [Function.update_apply]
      rw [hupd] at hexp
      have hDd : ∑ m : L, d_d m = daMPMTotalDA br c (Fintype.card L) (totalDemand d) := by
        simp_rw [hdd, daMPMNashLoadDA]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, daMPMTotalDA_def]
        rw [← totalDemand_def]
        field_simp
        ring
      have hL0 : daMPMPrice c (∑ m : L, d_d m) -
          augPrice c (daMPMDispatch c (∑ m : L, d_d m)) br (totalDemand d - ∑ m : L, d_d m) +
          d l / invCostSum c - (d l - d_d l) / invAugCostSum br c = 0 := by
        rw [daMPM_subgame_price hc hbr hG, daMPMPrice_def, hDd, hdd l, daMPMTotalDA_def,
          daMPMNashLoadDA]
        field_simp
        ring
      have hQnn : 0 ≤ (1 / invAugCostSum br c) * (y - d_d l) ^ 2 := by positivity
      rw [hL0, zero_mul, zero_add] at hexp
      linarith

/-- Existence and uniqueness of the Stackelberg-Nash equilibrium under a day-ahead MPM policy. -/
theorem existsUnique_isDayAheadMPMNash [DecidableEq G] [DecidableEq L] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) :
    ∃! p : (ℝ → G → ℝ) × (ℝ → ℝ) × (L → ℝ),
      IsDayAheadMPMNash c d br p.1 p.2.1 p.2.2 := by
  refine ⟨⟨fun D_d ↦ augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d),
    fun D_d ↦ augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d),
    daMPMNashLoadDA br c (Fintype.card L) d⟩, ?_, ?_⟩
  · change IsDayAheadMPMNash c d br
        (fun D_d ↦ augDispatch c (daMPMDispatch c D_d) br (totalDemand d - D_d))
        (fun D_d ↦ augPrice c (daMPMDispatch c D_d) br (totalDemand d - D_d))
        (daMPMNashLoadDA br c (Fintype.card L) d)
    rw [isDayAheadMPMNash_iff hc d hbr hG]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨rtD, rtP, dd⟩ hne
    obtain ⟨hD, hP, hdd⟩ := (isDayAheadMPMNash_iff hc d hbr hG rtD rtP dd).mp hne
    exact Prod.ext (funext hD) (Prod.ext (funext hP) (funext hdd))

/-- Corollary 2 (`\label{load_allocation_day_ahead_int}`–`\label{load_allocation_real_time_int}`):
when `|G| > 1`, `|L| ≥ 1`, `br > 0`, `c_j > 0`, and `totalD > 0`, at the DA-MPM Nash equilibrium
we have $d^d \in (d/2, d)$ and $d^r \in (0, d/2)$, as well as exact consistency of dispatches,
prices, and real-time intercept bids. -/
theorem daMPMNash_bounds [Nonempty L] {c : G → ℝ} (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) {d : L → ℝ} (hd : 0 < totalDemand d) :
    let Dd := ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l
    let Dr := totalDemand d - Dd
    Dd = daMPMTotalDA br c (Fintype.card L) (totalDemand d) ∧
      Dr = daMPMTotalRT br c (Fintype.card L) (totalDemand d) ∧
      (totalDemand d / 2 < Dd ∧ Dd < totalDemand d) ∧
      (0 < Dr ∧ Dr < totalDemand d / 2) ∧
      (∀ j : G, daMPMDispatch c Dd j = daMPMNashGD br c (Fintype.card L) (totalDemand d) j) ∧
      (∀ j : G, augDispatch c (daMPMDispatch c Dd) br Dr j =
        daMPMNashGR br c (Fintype.card L) (totalDemand d) j) ∧
      (∀ j : G, interceptDispatch br (augPrice c (daMPMDispatch c Dd) br Dr)
          (augDispatch c (daMPMDispatch c Dd) br Dr j) =
        daMPMNashBetaR br c (Fintype.card L) (totalDemand d) j) ∧
      daMPMPrice c Dd = daMPMNashPriceDA br c (Fintype.card L) (totalDemand d) ∧
      augPrice c (daMPMDispatch c Dd) br Dr =
        daMPMNashPriceRT br c (Fintype.card L) (totalDemand d) := by
  dsimp only
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hLpos : (1 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.one_le_cast.mpr hL
  have hL1ne : (Fintype.card L : ℝ) + 1 ≠ 0 := by positivity
  have hSpos : 0 < invCostSum c := invCostSum_pos hc
  have hSne : invCostSum c ≠ 0 := hSpos.ne'
  obtain ⟨hSCpos, hSClt⟩ := invAugCostSum_lt_invCostSum hbr hc hG
  have hDd : ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l =
      daMPMTotalDA br c (Fintype.card L) (totalDemand d) := by
    simp only [daMPMNashLoadDA, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← totalDemand_def, daMPMTotalDA_def]
    field_simp
    ring
  have hDr : totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l =
      daMPMTotalRT br c (Fintype.card L) (totalDemand d) := by
    rw [hDd, daMPMTotalDA_def, daMPMTotalRT_def]
    ring
  have hratio_pos : 0 < invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c) := by
    positivity
  have hratio_half : invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h1 : 2 * invAugCostSum br c < 2 * invCostSum c := by linarith
    have h2 : 2 * invCostSum c ≤ ((Fintype.card L : ℝ) + 1) * invCostSum c :=
      mul_le_mul_of_nonneg_right (by linarith) hSpos.le
    linarith
  have hDr_pos : 0 < daMPMTotalRT br c (Fintype.card L) (totalDemand d) := by
    rw [daMPMTotalRT_def]; positivity
  have hDr_half : daMPMTotalRT br c (Fintype.card L) (totalDemand d) < totalDemand d / 2 := by
    rw [daMPMTotalRT_def]
    calc
      invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c) * totalDemand d
        < (1 / 2) * totalDemand d := mul_lt_mul_of_pos_right hratio_half hd
      _ = totalDemand d / 2 := by ring
  have hDd_half : totalDemand d / 2 < daMPMTotalDA br c (Fintype.card L) (totalDemand d) := by
    rw [daMPMTotalDA_def]; linarith [hDr_half, show (1 - invAugCostSum br c /
      (((Fintype.card L : ℝ) + 1) * invCostSum c)) * totalDemand d =
      totalDemand d - daMPMTotalRT br c (Fintype.card L) (totalDemand d) from by
        rw [daMPMTotalRT_def]; ring]
  have hDd_lt : daMPMTotalDA br c (Fintype.card L) (totalDemand d) < totalDemand d := by
    rw [daMPMTotalDA_def]; linarith [hDr_pos, show (1 - invAugCostSum br c /
      (((Fintype.card L : ℝ) + 1) * invCostSum c)) * totalDemand d =
      totalDemand d - daMPMTotalRT br c (Fintype.card L) (totalDemand d) from by
        rw [daMPMTotalRT_def]; ring]
  have hlamd : daMPMPrice c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) =
      daMPMNashPriceDA br c (Fintype.card L) (totalDemand d) := by
    rw [hDd, daMPMPrice_def, daMPMTotalDA_def, daMPMNashPriceDA]
    ring
  have hlamr : augPrice c (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
      (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) =
      daMPMNashPriceRT br c (Fintype.card L) (totalDemand d) := by
    rw [daMPM_subgame_price hc hbr hG, hDd, daMPMTotalDA_def, daMPMNashPriceRT, daMPMNashPriceDA]
    field_simp
    ring
  refine ⟨hDd, hDr, ⟨hDd ▸ hDd_half, hDd ▸ hDd_lt⟩, ⟨hDr ▸ hDr_pos, hDr ▸ hDr_half⟩,
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hlamd, hlamr⟩
  · rw [daMPMDispatch_def, hlamd, daMPMNashGD, daMPMNashPriceDA, socialPlannerDispatch_def]
    simp only [totalDemand_def, Finset.univ_unique, Finset.sum_singleton]
    ring
  · rw [daMPM_subgame_dispatch hc hbr hG, hDr, daMPMTotalRT_def, daMPMNashGR]
    field_simp
  · rw [interceptDispatch_def, hlamr]
    rw [daMPM_subgame_dispatch hc hbr hG, hDr, daMPMTotalRT_def]
    rw [daMPMNashPriceRT, daMPMNashPriceDA, daMPMNashBetaR]
    field_simp
    ring

/-- Explicit counterexample witnessing Erratum 2 on `Theorem \ref{strat_eqbm_da_mpm_thrm}`
(`\eqref{strat_eqbm_traditional.b2}`): for $|\mathcal{G}| = 2$, $|\mathcal{L}| = 1$, $c_j = 1$,
$d_1 = 1$, $b^d = 1$, $b^r = 1$, the true equilibrium real-time intercept bid is
$\beta_j^r = 1/2$, whereas the source formula `\eqref{strat_eqbm_traditional.b2}` (labeled
$\beta_j^d$) evaluates to $1/4 \ne 1/2$. -/
theorem daMPMNash_erratum_betaD_mismatch :
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let bd : ℝ := 1
    let br : ℝ := 1
    let cardL : ℕ := 1
    let betaD_source (j : Fin 2) : ℝ :=
      (bd - bd * invAugCostSum br c / ((cardL + 1 : ℝ) * invCostSum c) -
        (augCost br (Fintype.card (Fin 2)) (c j))⁻¹ / (cardL + 1 : ℝ)) *
        (totalDemand d / invCostSum c)
    daMPMNashBetaR br c cardL (totalDemand d) 0 = 1 / 2 ∧
      betaD_source 0 = 1 / 4 ∧
      daMPMNashBetaR br c cardL (totalDemand d) 0 ≠ betaD_source 0 := by
  dsimp only
  simp only [daMPMNashBetaR, invAugCostSum_def, invCostSum_def, augCost_def, totalDemand_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end DayAheadMPM

end Papers.arxiv_2308_05570
