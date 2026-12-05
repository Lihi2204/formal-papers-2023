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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Time Market Power Mitigation Policy (Section 4.1 & Appendices D–E)

This module formalizes Section 4.1 and Appendices D–E of
*Intercept Function and Quantity Bidding in Two-stage Electricity Market with Market Power
Mitigation* (`arXiv:2308.05570`), modeling a system-level real-time default-bid MPM policy where
the operator substitutes each generator's real-time offer with its truthful marginal-cost curve
$g_j^r = c_j^{-1}\lambda^r - g_j^d$ (`\eqref{rt_true_dispatch}`), fixing the real-time price
at $\lambda^r = \frac{d}{\sum_k c_k^{-1}}$ (`\eqref{rt_true_prc}`).

## Main declarations

- `Papers.arxiv_2308_05570.rtMPMDispatch`, `rtMPMPrice`: truthful real-time response and price.
- `Papers.arxiv_2308_05570.IsRealTimeMPMCompetitiveEquilibrium`,
  `isRealTimeMPMCompetitiveEquilibrium_iff`, `exists_isRealTimeMPMCompetitiveEquilibrium`,
  `rtMPMCompetitiveEquilibrium_socialPlanner_alignment`: characterization, existence, non-uniqueness
  of load splits and day-ahead bids, and social-planner alignment of competitive equilibria
  (`\label{comp_eqbm_rt_mpm_thrm}`, Appendix D).
- `Papers.arxiv_2308_05570.rtMPMNashUtility`, `IsRealTimeMPMNash`,
  `isRealTimeMPMNash_iff`, `existsUnique_isRealTimeMPMNash`: characterization and uniqueness of the
  two-stage strategic Nash equilibrium (`\label{strat_eqbm_rt_mpm_thrm}`, Appendix E), proving
  that for $|\mathcal{G}| > 1$ all demand shifts completely to the real-time market ($d_l^d = 0$,
  $d_l^r = d_l$, $g_j^d = 0$, $g_j^r = g_j^*$, $\beta_j^d = b^d \lambda^*$,
  $\lambda^d = \lambda^r = \lambda^*$).

## Source correspondence

Anchored to `main.tex` (Section 4.1, Appendices D–E):
- `\label{rt_true_dispatch}`, `\label{rt_true_prc}`.
- `\label{comp_eqbm_rt_mpm_thrm}`, `\label{app_comp_eqbm_rt_mpm}`.
- `\label{strat_eqbm_rt_mpm_thrm}`,
  `\label{app_strat_eqbm_rt_mpm}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset
open scoped BigOperators

section RealTimeMPM

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Truthful real-time clearing price under a real-time MPM policy (`\eqref{rt_true_prc}`),
coinciding with the social planner price $\lambda^r = \frac{d}{\sum_{k} c_k^{-1}}$. -/
noncomputable def rtMPMPrice (c : G → ℝ) (d : L → ℝ) : ℝ :=
  socialPlannerPrice c d

/-- Definitional unfolding of `rtMPMPrice`. -/
theorem rtMPMPrice_def (c : G → ℝ) (d : L → ℝ) :
    rtMPMPrice c d = totalDemand d / invCostSum c := rfl

/-- Truthful real-time dispatch under a real-time MPM policy (`\eqref{rt_true_dispatch}`):
$g_j^r = c_j^{-1} \lambda^r - g_j^d$. -/
noncomputable def rtMPMDispatch (c : G → ℝ) (d : L → ℝ) (g_d : G → ℝ) (j : G) : ℝ :=
  (c j)⁻¹ * rtMPMPrice c d - g_d j

/-- Definitional unfolding of `rtMPMDispatch`. -/
theorem rtMPMDispatch_def (c : G → ℝ) (d : L → ℝ) (g_d : G → ℝ) (j : G) :
    rtMPMDispatch c d g_d j = (c j)⁻¹ * rtMPMPrice c d - g_d j := rfl

/-- Total dispatch $g_j^d + g_j^r$ under truthful real-time MPM equals the social planner
dispatch $g_j^*$ regardless of $g_j^d$. -/
theorem add_rtMPMDispatch (c : G → ℝ) (d : L → ℝ) (g_d : G → ℝ) (j : G) :
    g_d j + rtMPMDispatch c d g_d j = socialPlannerDispatch c d j := by
  rw [rtMPMDispatch_def, rtMPMPrice_def, socialPlannerDispatch_def]
  ring

/-- Market-clearing balance in real time under `rtMPMDispatch` when the day-ahead market
clears $\sum_j g_j^d = \sum_l d_l^d$. -/
theorem sum_rtMPMDispatch [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j) (d d_d : L → ℝ)
    {g_d : G → ℝ} (hcd : ∑ j : G, g_d j = ∑ l : L, d_d l) :
    ∑ j : G, rtMPMDispatch c d g_d j = ∑ l : L, (d l - d_d l) := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  simp only [rtMPMDispatch_def, rtMPMPrice_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← invCostSum_def, hcd, totalDemand_def]
  field_simp

/-- Competitive equilibrium predicate for a two-stage market with a real-time MPM policy
(`\label{comp_eqbm_rt_mpm_thrm}`, equations `\eqref{generator_profit_rt_mpm}`–
`\eqref{load_payment_intermediate_rt_mpm}`): generators bid $\beta_j^d$ price-taking in day-ahead
with truthful RT response `(rtMPMDispatch, rtMPMPrice)`, loads bid $d_l^d$ price-taking, and both
stages clear. -/
def IsRealTimeMPMCompetitiveEquilibrium (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) : Prop :=
  (∀ j : G, IsMaxOn (fun b : ℝ ↦
      let gd := interceptDispatch bd lam_d b
      generatorProfit (c j) gd (rtMPMDispatch c d (fun _ ↦ gd) j) lam_d lam_r)
      Set.univ (beta_d j)) ∧
    (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
    (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) ∧
    (∑ j : G, rtMPMDispatch c d (fun k ↦ interceptDispatch bd lam_d (beta_d k)) j =
      ∑ l : L, (d l - d_d l)) ∧
    lam_r = rtMPMPrice c d

/-- Definitional unfolding of `IsRealTimeMPMCompetitiveEquilibrium`. -/
theorem isRealTimeMPMCompetitiveEquilibrium_def (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsRealTimeMPMCompetitiveEquilibrium c d bd beta_d d_d lam_d lam_r =
      ((∀ j : G, IsMaxOn (fun b : ℝ ↦
          let gd := interceptDispatch bd lam_d b
          generatorProfit (c j) gd (rtMPMDispatch c d (fun _ ↦ gd) j) lam_d lam_r)
          Set.univ (beta_d j)) ∧
        (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
        (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) ∧
        (∑ j : G, rtMPMDispatch c d (fun k ↦ interceptDispatch bd lam_d (beta_d k)) j =
          ∑ l : L, (d l - d_d l)) ∧
        lam_r = rtMPMPrice c d) := rfl

/-- Characterization of competitive equilibria under a real-time MPM policy
(`\label{comp_eqbm_rt_mpm_thrm}`, Appendix D): $(\beta^d, d^d, \lambda^d, \lambda^r)$ is a
competitive equilibrium iff $\lambda^d = \lambda^r = \frac{d}{\sum_k c_k^{-1}}$ and the
day-ahead market clears (allowing arbitrary $d_l^d$ and any $\beta^d$ satisfying day-ahead
clearing). -/
theorem isRealTimeMPMCompetitiveEquilibrium_iff [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (bd : ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsRealTimeMPMCompetitiveEquilibrium c d bd beta_d d_d lam_d lam_r ↔
      lam_d = socialPlannerPrice c d ∧ lam_r = socialPlannerPrice c d ∧
        (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) := by
  rw [isRealTimeMPMCompetitiveEquilibrium_def]
  constructor
  · rintro ⟨_, hload, hcd, -, hlamr⟩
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
    rw [rtMPMPrice_def] at hlamr
    exact ⟨hlam.trans hlamr, hlamr, hcd⟩
  · rintro ⟨rfl, rfl, hcd⟩
    refine ⟨fun j b _ ↦ ?_, fun l x _ ↦ ?_, hcd, ?_, rfl⟩
    · change generatorProfit (c j) (interceptDispatch bd (socialPlannerPrice c d) b)
          (rtMPMDispatch c d (fun _ ↦ interceptDispatch bd (socialPlannerPrice c d) b) j)
          (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        generatorProfit (c j) (interceptDispatch bd (socialPlannerPrice c d) (beta_d j))
          (rtMPMDispatch c d (fun _ ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j)) j)
          (socialPlannerPrice c d) (socialPlannerPrice c d)
      simp only [generatorProfit_def, rtMPMDispatch_def, rtMPMPrice_def]
      have hconst : ∀ y : ℝ,
          socialPlannerPrice c d * ((c j)⁻¹ * (totalDemand d / invCostSum c) - y) +
            socialPlannerPrice c d * y -
            c j / 2 * (y + ((c j)⁻¹ * (totalDemand d / invCostSum c) - y)) ^ 2 =
            socialPlannerPrice c d * ((c j)⁻¹ * (totalDemand d / invCostSum c)) -
              c j / 2 * ((c j)⁻¹ * (totalDemand d / invCostSum c)) ^ 2 := fun y ↦ by ring
      rw [hconst, hconst]
    · change loadPayment (d l) (d_d l) (socialPlannerPrice c d) (socialPlannerPrice c d) ≤
        loadPayment (d l) x (socialPlannerPrice c d) (socialPlannerPrice c d)
      simp only [loadPayment_def]
      linarith
    · exact sum_rtMPMDispatch hc d d_d hcd

/-- Non-unique existence of competitive equilibria under real-time MPM: for any generator bid
profile
$\beta^d : \mathcal{G} \to \mathbb{R}$ and any day-ahead load allocation $d^d$ clearing the
day-ahead market, a competitive equilibrium exists (with total dispatch matching
`socialPlannerDispatch` and social cost matching `socialPlannerOptimalCost`). -/
theorem exists_isRealTimeMPMCompetitiveEquilibrium [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (bd : ℝ) :
    ∃ beta_d : G → ℝ, ∃ d_d : L → ℝ, ∃ lam_d lam_r : ℝ,
      IsRealTimeMPMCompetitiveEquilibrium c d bd beta_d d_d lam_d lam_r := by
  classical
  let lam := socialPlannerPrice c d
  let beta_d : G → ℝ := fun _ ↦ bd * lam
  let d_d : L → ℝ := fun _ ↦ 0
  refine ⟨beta_d, d_d, lam, lam, ?_⟩
  rw [isRealTimeMPMCompetitiveEquilibrium_iff hc d bd]
  refine ⟨rfl, rfl, ?_⟩
  simp only [interceptDispatch_def, beta_d, sub_self, Finset.sum_const_zero, d_d]

/-- Alignment of any real-time MPM competitive equilibrium with the social planner solution. -/
theorem rtMPMCompetitiveEquilibrium_socialPlanner_alignment [Nonempty G] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) {d : L → ℝ} {bd : ℝ} {beta_d : G → ℝ} {d_d : L → ℝ}
    {lam_d lam_r : ℝ}
    (heq : IsRealTimeMPMCompetitiveEquilibrium c d bd beta_d d_d lam_d lam_r) :
    (∀ j : G,
      let gd := interceptDispatch bd lam_d (beta_d j)
      gd + rtMPMDispatch c d (fun _ ↦ gd) j = socialPlannerDispatch c d j) ∧
      socialCost c (fun j ↦
        let gd := interceptDispatch bd lam_d (beta_d j)
        gd + rtMPMDispatch c d (fun _ ↦ gd) j) = socialPlannerOptimalCost c d ∧
      aggregateProfit c (fun j ↦ interceptDispatch bd lam_d (beta_d j))
        (fun j ↦ rtMPMDispatch c d (fun k ↦ interceptDispatch bd lam_d (beta_d k)) j)
        lam_d lam_r = socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r = (totalDemand d) ^ 2 / invCostSum c := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  obtain ⟨rfl, rfl, hcd⟩ := (isRealTimeMPMCompetitiveEquilibrium_iff hc d bd _ _ _ _).mp heq
  have hg : ∀ j : G,
      interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
        rtMPMDispatch c d (fun _ ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j)) j =
        socialPlannerDispatch c d j := fun j ↦
    add_rtMPMDispatch c d (fun k ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d k)) j
  refine ⟨hg, ?_, ?_, ?_⟩
  · have hfun : (fun j : G ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
        rtMPMDispatch c d (fun _ ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j)) j) =
        socialPlannerDispatch c d := funext hg
    rw [hfun, socialCost_socialPlannerDispatch hc d]
  · rw [aggregateProfit_eq_aggregatePayment_sub_socialCost hcd (sum_rtMPMDispatch hc d d_d hcd)]
    have hfun : (fun j : G ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d j) +
        rtMPMDispatch c d (fun k ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d k)) j) =
        socialPlannerDispatch c d := funext fun j ↦
      add_rtMPMDispatch c d (fun k ↦ interceptDispatch bd (socialPlannerPrice c d) (beta_d k)) j
    rw [hfun, socialCost_socialPlannerDispatch hc d]
    simp only [aggregatePayment_def, loadPayment_def]
    have hterm : ∀ l : L,
        socialPlannerPrice c d * d_d l + socialPlannerPrice c d * (d l - d_d l) =
          socialPlannerPrice c d * d l := fun l ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, ← totalDemand_def, socialPlannerPrice_def,
      socialPlannerOptimalCost_def]
    ring
  · simp only [aggregatePayment_def, loadPayment_def]
    have hterm : ∀ l : L,
        socialPlannerPrice c d * d_d l + socialPlannerPrice c d * (d l - d_d l) =
          socialPlannerPrice c d * d l := fun l ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, ← totalDemand_def, socialPlannerPrice_def]
    ring

/-- Two-stage strategic utility on player type `G ⊕ L` under a real-time MPM policy:
in real time, generators are dispatched truthfully according to `(rtMPMDispatch, rtMPMPrice)` so
both generators and loads optimize anticipating the day-ahead clearing price and fixed
real-time price `rtMPMPrice c d`. -/
noncomputable def rtMPMNashUtility (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (p : G ⊕ L) (strat : G ⊕ L → ℝ) : ℝ :=
  let beta_d : G → ℝ := fun j ↦ strat (Sum.inl j)
  let d_d : L → ℝ := fun l ↦ strat (Sum.inr l)
  let D_d : ℝ := ∑ l : L, d_d l
  let lam_d : ℝ := clearingPrice bd D_d beta_d
  let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
  match p with
  | Sum.inl j =>
    generatorProfit (c j) (g_d j) (rtMPMDispatch c d g_d j) lam_d (rtMPMPrice c d)
  | Sum.inr l => -loadPayment (d l) (d_d l) lam_d (rtMPMPrice c d)

/-- Definitional unfolding of `rtMPMNashUtility` on generator `Sum.inl j`. -/
theorem rtMPMNashUtility_inl (c : G → ℝ) (d : L → ℝ) (bd : ℝ) (j : G) (strat : G ⊕ L → ℝ) :
    rtMPMNashUtility c d bd (Sum.inl j) strat =
      (let beta_d : G → ℝ := fun k ↦ strat (Sum.inl k);
       let D_d : ℝ := ∑ l : L, strat (Sum.inr l);
       let lam_d : ℝ := clearingPrice bd D_d beta_d;
       let g_d : G → ℝ := fun k ↦ interceptDispatch bd lam_d (beta_d k);
       generatorProfit (c j) (g_d j) (rtMPMDispatch c d g_d j) lam_d (rtMPMPrice c d)) :=
  rfl

/-- Definitional unfolding of `rtMPMNashUtility` on load `Sum.inr l`. -/
theorem rtMPMNashUtility_inr (c : G → ℝ) (d : L → ℝ) (bd : ℝ) (l : L) (strat : G ⊕ L → ℝ) :
    rtMPMNashUtility c d bd (Sum.inr l) strat =
      (let beta_d : G → ℝ := fun k ↦ strat (Sum.inl k);
       let D_d : ℝ := ∑ m : L, strat (Sum.inr m);
       let lam_d : ℝ := clearingPrice bd D_d beta_d;
       -loadPayment (d l) (strat (Sum.inr l)) lam_d (rtMPMPrice c d)) :=
  rfl

/-- Two-stage strategic Nash equilibrium under real-time MPM. -/
def IsRealTimeMPMNash [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) : Prop :=
  GameTheory.IsNashEquilibrium (rtMPMNashUtility c d bd) (Sum.elim beta_d d_d)

/-- Definitional unfolding of `IsRealTimeMPMNash`. -/
theorem isRealTimeMPMNash_def [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) :
    IsRealTimeMPMNash c d bd beta_d d_d =
      GameTheory.IsNashEquilibrium (rtMPMNashUtility c d bd) (Sum.elim beta_d d_d) := rfl

/-- Characterization and uniqueness of the two-stage Nash equilibrium under real-time MPM
(`\label{strat_eqbm_rt_mpm_thrm}`, Appendix E): when $|\mathcal{G}| > 1$, `bd > 0`, and loads are
nonempty, `(beta_d, d_d)` is a Nash equilibrium iff `beta_d j = bd * socialPlannerPrice c d` and
`d_d l = 0` for every load `l`. Hence all electricity shifts to real-time ($d_l^r = d_l$,
$g_j^d = 0$, $g_j^r = g_j^*$, $\lambda^d = \lambda^r = \lambda^*$). Notice that Stage-1 Nash
optimality already holds independently of positivity of `c` (while clearing and social-cost
alignment in `rtMPMNash_socialPlanner_alignment` use `0 < c j`). -/
theorem isRealTimeMPMNash_iff [DecidableEq G] [DecidableEq L] [Nonempty L]
    {c : G → ℝ} (d : L → ℝ) {bd : ℝ} (hbd : 0 < bd)
    (hG : 1 < Fintype.card G) (beta_d : G → ℝ) (d_d : L → ℝ) :
    IsRealTimeMPMNash c d bd beta_d d_d ↔
      (∀ j : G, beta_d j = bd * socialPlannerPrice c d) ∧ (∀ l : L, d_d l = 0) := by
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGne : (Fintype.card G : ℝ) ≠ 0 := hGpos.ne'
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card G : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hbdne : bd ≠ 0 := hbd.ne'
  have hgen_expand : ∀ (j : G) (b : G → ℝ) (dd : L → ℝ) (δ : ℝ),
      let Dd := ∑ l : L, dd l
      let lam_d := clearingPrice bd Dd b
      let gd_j := interceptDispatch bd lam_d (b j)
      let Lgen := gd_j / (bd * (Fintype.card G : ℝ)) -
          (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) * (lam_d - rtMPMPrice c d)
      let Qgen := ((Fintype.card G : ℝ) - 1) / (bd * (Fintype.card G : ℝ) ^ 2)
      rtMPMNashUtility c d bd (Sum.inl j)
          (Function.update (Sum.elim b dd) (Sum.inl j) (b j + δ)) -
        rtMPMNashUtility c d bd (Sum.inl j) (Sum.elim b dd) =
          Lgen * δ - Qgen * δ ^ 2 := by
    intro j b dd δ
    dsimp only
    have hupd : Function.update (Sum.elim b dd) (Sum.inl j) (b j + δ) =
        Sum.elim (Function.update b j (b j + δ)) dd := by
      ext (k | m) <;> simp [Function.update_apply]
    rw [hupd, rtMPMNashUtility_inl, rtMPMNashUtility_inl]
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum_upd : ∑ k : G, Function.update b j (b j + δ) k = (∑ k : G, b k) + δ := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update b j (b j + δ)) (Finset.mem_univ j),
        Function.update_self, ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)]
      have hrest : ∑ k ∈ Finset.univ.erase j, Function.update b j (b j + δ) k =
          ∑ k ∈ Finset.univ.erase j, b k :=
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [hrest]; ring
    simp only [generatorProfit_def, rtMPMDispatch_def, interceptDispatch_def, clearingPrice_def,
      Function.update_self, hsum_upd]
    field_simp
    ring
  have hload_expand : ∀ (l : L) (b : G → ℝ) (dd : L → ℝ) (δ : ℝ),
      let Dd := ∑ m : L, dd m
      let lam_d := clearingPrice bd Dd b
      let Lload := lam_d - rtMPMPrice c d + dd l / (bd * (Fintype.card G : ℝ))
      let Qload := 1 / (bd * (Fintype.card G : ℝ))
      rtMPMNashUtility c d bd (Sum.inr l)
          (Function.update (Sum.elim b dd) (Sum.inr l) (dd l + δ)) -
        rtMPMNashUtility c d bd (Sum.inr l) (Sum.elim b dd) =
          -(Lload * δ + Qload * δ ^ 2) := by
    intro l b dd δ
    dsimp only
    have hupd : Function.update (Sum.elim b dd) (Sum.inr l) (dd l + δ) =
        Sum.elim b (Function.update dd l (dd l + δ)) := by
      ext (k | m) <;> simp [Function.update_apply]
    rw [hupd, rtMPMNashUtility_inr, rtMPMNashUtility_inr]
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum_upd : ∑ m : L, Function.update dd l (dd l + δ) m = (∑ m : L, dd m) + δ := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update dd l (dd l + δ)) (Finset.mem_univ l),
        Function.update_self, ← Finset.add_sum_erase Finset.univ dd (Finset.mem_univ l)]
      have hrest : ∑ m ∈ Finset.univ.erase l, Function.update dd l (dd l + δ) m =
          ∑ m ∈ Finset.univ.erase l, dd m :=
        Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hrest]; ring
    simp only [loadPayment_def, clearingPrice_def, Function.update_self, hsum_upd]
    field_simp
    ring
  rw [isRealTimeMPMNash_def, GameTheory.isNashEquilibrium_iff]
  constructor
  · intro hne
    set Dd := ∑ l : L, d_d l
    set lam_d := clearingPrice bd Dd beta_d
    have hgen_foc : ∀ j : G,
        interceptDispatch bd lam_d (beta_d j) / (bd * (Fintype.card G : ℝ)) -
          (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) * (lam_d - rtMPMPrice c d) = 0 := by
      intro j
      set Lgen := interceptDispatch bd lam_d (beta_d j) / (bd * (Fintype.card G : ℝ)) -
          (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) * (lam_d - rtMPMPrice c d)
      set Qgen := ((Fintype.card G : ℝ) - 1) / (bd * (Fintype.card G : ℝ) ^ 2)
      have hQpos : 0 < Qgen := by positivity
      have hle : ∀ δ : ℝ, Lgen * δ ≤ Qgen * δ ^ 2 := fun δ ↦ by
        have hne_j := hne (Sum.inl j) (beta_d j + δ)
        have hexp := hgen_expand j beta_d d_d δ
        dsimp only at hexp
        change _ ≤ _ at hne_j
        linarith
      by_contra hne0
      have h := hle (Lgen / (2 * Qgen))
      have hcontra : Lgen * (Lgen / (2 * Qgen)) - Qgen * (Lgen / (2 * Qgen)) ^ 2 =
          Lgen ^ 2 / (4 * Qgen) := by
        have hQne : Qgen ≠ 0 := hQpos.ne'
        field_simp; ring
      have hpos : 0 < Lgen ^ 2 / (4 * Qgen) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
      linarith
    have hload_foc : ∀ l : L,
        lam_d - rtMPMPrice c d + d_d l / (bd * (Fintype.card G : ℝ)) = 0 := by
      intro l
      set Lload := lam_d - rtMPMPrice c d + d_d l / (bd * (Fintype.card G : ℝ))
      set Qload := 1 / (bd * (Fintype.card G : ℝ))
      have hQpos : 0 < Qload := by positivity
      have hle : ∀ δ : ℝ, -(Lload * δ) ≤ Qload * δ ^ 2 := fun δ ↦ by
        have hne_l := hne (Sum.inr l) (d_d l + δ)
        have hexp := hload_expand l beta_d d_d δ
        dsimp only at hexp
        change _ ≤ _ at hne_l
        linarith
      by_contra hne0
      have h := hle (-Lload / (2 * Qload))
      have hcontra : -(Lload * (-Lload / (2 * Qload))) - Qload * (-Lload / (2 * Qload)) ^ 2 =
          Lload ^ 2 / (4 * Qload) := by
        have hQne : Qload ≠ 0 := hQpos.ne'
        field_simp; ring
      have hpos : 0 < Lload ^ 2 / (4 * Qload) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
      linarith
    have hsum_gen : Dd / (bd * (Fintype.card G : ℝ)) -
        ((Fintype.card G : ℝ) - 1) * (lam_d - rtMPMPrice c d) = 0 := by
      have h := Finset.sum_eq_zero (s := (Finset.univ : Finset G)) fun j _ ↦ hgen_foc j
      have hclear : ∑ j : G, interceptDispatch bd lam_d (beta_d j) = Dd :=
        (@clearingPrice_iff G _ hneG bd hbdne Dd beta_d _).mpr rfl
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hclear] at h
      field_simp at h ⊢
      linarith
    have hsum_load : (Fintype.card L : ℝ) * (lam_d - rtMPMPrice c d) +
        Dd / (bd * (Fintype.card G : ℝ)) = 0 := by
      have h := Finset.sum_eq_zero (s := (Finset.univ : Finset L)) fun l _ ↦ hload_foc l
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div] at h
      exact h
    have hprice_eq : lam_d = rtMPMPrice c d := by
      have hdiff :
          ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) * (lam_d - rtMPMPrice c d) = 0 := by
        linarith
      have hL1 : (1 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.one_le_cast.mpr hL
      have hpos : (0 : ℝ) < (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 := by linarith
      rcases mul_eq_zero.mp hdiff with h0 | h1
      · exact absurd h0 hpos.ne'
      · exact sub_eq_zero.mp h1
    have hdd0 : ∀ l : L, d_d l = 0 := fun l ↦ by
      have hl := hload_foc l
      rw [hprice_eq, sub_self, zero_add] at hl
      have hden : 0 < bd * (Fintype.card G : ℝ) := by positivity
      exact div_eq_zero_iff.mp hl |>.resolve_right hden.ne'
    have hbeta_eq : ∀ j : G, beta_d j = bd * socialPlannerPrice c d := fun j ↦ by
      have hj := hgen_foc j
      rw [hprice_eq, sub_self, mul_zero, sub_zero] at hj
      have hden : 0 < bd * (Fintype.card G : ℝ) := by positivity
      have hgd0 : interceptDispatch bd (rtMPMPrice c d) (beta_d j) = 0 :=
        (div_eq_zero_iff.mp hj).resolve_right hden.ne'
      rw [interceptDispatch_def, rtMPMPrice_def, ← socialPlannerPrice_def] at hgd0
      linarith
    exact ⟨hbeta_eq, hdd0⟩
  · rintro ⟨hbeta, hdd⟩
    have hDd0 : ∑ l : L, d_d l = 0 := Finset.sum_eq_zero fun l _ ↦ hdd l
    have hlam : clearingPrice bd (∑ l : L, d_d l) beta_d = rtMPMPrice c d := by
      rw [clearingPrice_def, hDd0, zero_add]
      have hsum_b : ∑ j : G, beta_d j = (Fintype.card G : ℝ) * (bd * socialPlannerPrice c d) := by
        simp only [hbeta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_b, rtMPMPrice_def, ← socialPlannerPrice_def]
      field_simp
    have hgd0 : ∀ j : G,
        interceptDispatch bd (clearingPrice bd (∑ l : L, d_d l) beta_d) (beta_d j) = 0 :=
      fun j ↦ by
        rw [interceptDispatch_def, hlam, rtMPMPrice_def, ← socialPlannerPrice_def, hbeta j,
          sub_self]
    rintro (j | l) y
    · have hexp := hgen_expand j beta_d d_d (y - beta_d j)
      dsimp only at hexp
      have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inl j) y =
          Function.update (Sum.elim beta_d d_d) (Sum.inl j) (beta_d j + (y - beta_d j)) := by
        simp only [add_sub_cancel]
      rw [← hupd] at hexp
      rw [hgd0 j, hlam, sub_self, mul_zero, zero_div, sub_zero, zero_mul, zero_sub] at hexp
      have hQnn : 0 ≤ (((Fintype.card G : ℝ) - 1) / (bd * (Fintype.card G : ℝ) ^ 2)) *
          (y - beta_d j) ^ 2 := by positivity
      linarith
    · have hexp := hload_expand l beta_d d_d (y - d_d l)
      dsimp only at hexp
      have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inr l) y =
          Function.update (Sum.elim beta_d d_d) (Sum.inr l) (d_d l + (y - d_d l)) := by
        simp only [add_sub_cancel]
      rw [← hupd] at hexp
      rw [hdd l, hlam, sub_self, zero_div, add_zero, zero_mul, zero_add] at hexp
      have hQnn : 0 ≤ (1 / (bd * (Fintype.card G : ℝ))) * (y - 0) ^ 2 := by positivity
      have hdiff_le : rtMPMNashUtility c d bd (Sum.inr l)
          (Function.update (Sum.elim beta_d d_d) (Sum.inr l) y) -
          rtMPMNashUtility c d bd (Sum.inr l) (Sum.elim beta_d d_d) ≤ 0 := by
        rw [hexp]
        linarith
      exact sub_nonpos.mp hdiff_le

/-- Existence and uniqueness of the two-stage strategic Nash equilibrium under real-time MPM. -/
theorem existsUnique_isRealTimeMPMNash [DecidableEq G] [DecidableEq L] [Nonempty L]
    (c : G → ℝ) (d : L → ℝ) {bd : ℝ} (hbd : 0 < bd)
    (hG : 1 < Fintype.card G) :
    ∃! p : (G → ℝ) × (L → ℝ), IsRealTimeMPMNash c d bd p.1 p.2 := by
  refine ⟨⟨fun _ ↦ bd * socialPlannerPrice c d, fun _ ↦ 0⟩, ?_, ?_⟩
  · exact (isRealTimeMPMNash_iff d hbd hG _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨b, dd⟩ hne
    obtain ⟨hb, hdd⟩ := (isRealTimeMPMNash_iff d hbd hG b dd).mp hne
    exact Prod.ext (funext hb) (funext hdd)

/-- Alignment of the unique real-time MPM Nash equilibrium (`\label{strat_eqbm_rt_mpm_thrm}`,
`\eqref{strat_eqbm_traditional_rt_mpm}`) with the social planner solution: when `c_j > 0`, `bd > 0`,
`|G| > 1`, and `L` is nonempty, `g_j^d = 0`, `g_j^r = socialPlannerDispatch c d j`,
`d_r l = d l`, `lam_d = lam_r = socialPlannerPrice c d`, and `socialCost` attains
`socialPlannerOptimalCost c d`. -/
theorem rtMPMNash_socialPlanner_alignment [DecidableEq G] [DecidableEq L] [Nonempty L]
    {c : G → ℝ} (hc : ∀ j, 0 < c j) {d : L → ℝ} {bd : ℝ} (hbd : 0 < bd)
    (hG : 1 < Fintype.card G) {beta_d : G → ℝ} {d_d : L → ℝ}
    (heq : IsRealTimeMPMNash c d bd beta_d d_d) :
    let Dd := ∑ l : L, d_d l
    let lam_d := clearingPrice bd Dd beta_d
    let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
    let g_r : G → ℝ := rtMPMDispatch c d g_d
    lam_d = socialPlannerPrice c d ∧ rtMPMPrice c d = socialPlannerPrice c d ∧
      (∀ j : G, g_d j = 0) ∧ (∀ j : G, g_r j = socialPlannerDispatch c d j) ∧
      (∀ l : L, d l - d_d l = d l) ∧
      socialCost c (fun j ↦ g_d j + g_r j) = socialPlannerOptimalCost c d := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hbeta, hdd⟩ := (isRealTimeMPMNash_iff d hbd hG beta_d d_d).mp heq
  have hDd0 : ∑ l : L, d_d l = 0 := Finset.sum_eq_zero fun l _ ↦ hdd l
  have hlamd : clearingPrice bd (∑ l : L, d_d l) beta_d = socialPlannerPrice c d := by
    rw [clearingPrice_def, hDd0, zero_add]
    have hsum_b : ∑ j : G, beta_d j = (Fintype.card G : ℝ) * (bd * socialPlannerPrice c d) := by
      simp only [hbeta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_b]
    have hbdne : bd ≠ 0 := hbd.ne'
    field_simp
  have hgd : ∀ j : G, interceptDispatch bd (clearingPrice bd (∑ l : L, d_d l) beta_d)
      (beta_d j) = 0 := fun j ↦ by
    rw [interceptDispatch_def, hlamd, hbeta j, sub_self]
  refine ⟨hlamd, rfl, hgd, fun j ↦ ?_, fun l ↦ by rw [hdd l, sub_zero], ?_⟩
  · rw [rtMPMDispatch_def, hgd j, sub_zero, rtMPMPrice_def, socialPlannerDispatch_def]
    ring
  · have htot : (fun j : G ↦ interceptDispatch bd (clearingPrice bd (∑ l : L, d_d l) beta_d)
        (beta_d j) + rtMPMDispatch c d (fun k ↦ interceptDispatch bd
          (clearingPrice bd (∑ l : L, d_d l) beta_d) (beta_d k)) j) =
        socialPlannerDispatch c d := by
      ext j
      exact add_rtMPMDispatch c d
        (fun k ↦ interceptDispatch bd (clearingPrice bd (∑ l : L, d_d l) beta_d) (beta_d k)) j
    rw [htot, socialCost_socialPlannerDispatch hc d]

end RealTimeMPM

end Papers.arxiv_2308_05570
