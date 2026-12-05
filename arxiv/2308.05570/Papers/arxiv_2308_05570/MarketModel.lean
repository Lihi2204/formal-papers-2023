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

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market Model, Social Planner Benchmark, and Equilibrium Definitions

This module formalizes Section 2 of
*Intercept Function and Quantity Bidding in Two-stage Electricity Market with Market Power
Mitigation* (`arXiv:2308.05570`), introducing:

1. **Social planner benchmark**: total demand `totalDemand`, inverse-cost sum `invCostSum`,
   quadratic dispatch cost `socialCost`, the constrained program `socialPlannerProgram` on
   `EuclideanSpace ℝ G`, and exact characterization of the unique global minimizer and KKT
   primal-dual pair `(socialPlannerDispatch, socialPlannerPrice)`.
2. **Two-stage intercept bidding and payoffs**: affine intercept supply `interceptDispatch`,
   market-clearing price `clearingPrice`, generator profit `generatorProfit`, load payment
   `loadPayment`, and aggregate welfare quantities.
3. **Market equilibrium predicates**: price-taking `IsCompetitiveEquilibrium`, real-time subgame
   Nash equilibrium `IsRealTimeSubgameNash`, two-stage Nash equilibrium `IsTwoStageNash`, and
   symmetric generator bidding `IsSymmetricBids`, built directly on `GameTheory.IsNashEquilibrium`
   and `GameTheory.IsSymmetricProfile`.

## Main declarations

- `Papers.arxiv_2308_05570.totalDemand`, `invCostSum`, `socialCost`,
  `socialPlannerDispatch`, `socialPlannerPrice`, `socialPlannerOptimalCost`,
  `socialPlannerProgram`, `isMinOn_socialPlannerDispatch`, `eq_socialPlannerDispatch_of_isMinOn`,
  `isKKTPoint_socialPlannerProgram_iff`.
- `Papers.arxiv_2308_05570.interceptDispatch`, `clearingPrice`, `clearingPrice_iff`,
  `generatorProfit`, `loadPayment`, `aggregateProfit`, `aggregatePayment`.
- `Papers.arxiv_2308_05570.IsCompetitiveEquilibrium`, `IsRealTimeSubgameNash`,
  `IsTwoStageNash`, `IsSymmetricBids`.

## Source correspondence

Anchored to `main.tex`:
- `\label{gen_two_stage}`–`\label{planner_problem}`: social planner problem and optimal dispatch.
- `\label{gen_intercept_bid_da}`–`\label{rt_power_bal}`: two-stage intercept clearing.
- `\label{generator_profit}`–`\label{load_strategic_payment}`: payoffs and behavior.
- `\label{market_eqbm}`, `\label{symm_market_eqbm}`: market equilibrium and symmetric bids.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open Optimization GameTheory Finset
open scoped BigOperators

/-! ### Aggregate Market Quantities and Social Planner Benchmark -/

section SocialPlanner

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Total inelastic demand $d = \sum_{l \in \mathcal{L}} d_l$ across all loads. -/
def totalDemand (d : L → ℝ) : ℝ := ∑ l : L, d l

/-- Definitional unfolding of `totalDemand`. -/
theorem totalDemand_def (d : L → ℝ) : totalDemand d = ∑ l : L, d l := rfl

/-- Total inverse quadratic cost coefficient $\sum_{j \in \mathcal{G}} c_j^{-1}$. -/
noncomputable def invCostSum (c : G → ℝ) : ℝ := ∑ j : G, (c j)⁻¹

/-- Definitional unfolding of `invCostSum`. -/
theorem invCostSum_def (c : G → ℝ) : invCostSum c = ∑ j : G, (c j)⁻¹ := rfl

/-- Positivity of `invCostSum c` when `G` is nonempty and every cost coefficient is positive. -/
theorem invCostSum_pos [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j) : 0 < invCostSum c :=
  Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hc j)) Finset.univ_nonempty

/-- Aggregate quadratic generation cost $\sum_{j \in \mathcal{G}} \frac{c_j}{2} g_j^2$. -/
noncomputable def socialCost (c g : G → ℝ) : ℝ := ∑ j : G, (c j / 2) * (g j) ^ 2

/-- Definitional unfolding of `socialCost`. -/
theorem socialCost_def (c g : G → ℝ) :
    socialCost c g = ∑ j : G, (c j / 2) * (g j) ^ 2 := rfl

/-- Optimal social planner dispatch $g_j^* = \frac{c_j^{-1}}{\sum_{k} c_k^{-1}} d$. -/
noncomputable def socialPlannerDispatch (c : G → ℝ) (d : L → ℝ) (j : G) : ℝ :=
  (c j)⁻¹ / invCostSum c * totalDemand d

/-- Definitional unfolding of `socialPlannerDispatch`. -/
theorem socialPlannerDispatch_def (c : G → ℝ) (d : L → ℝ) (j : G) :
    socialPlannerDispatch c d j = (c j)⁻¹ / invCostSum c * totalDemand d := rfl

/-- Optimal social planner marginal price $\lambda^* = \frac{d}{\sum_{k} c_k^{-1}}$. -/
noncomputable def socialPlannerPrice (c : G → ℝ) (d : L → ℝ) : ℝ :=
  totalDemand d / invCostSum c

/-- Definitional unfolding of `socialPlannerPrice`. -/
theorem socialPlannerPrice_def (c : G → ℝ) (d : L → ℝ) :
    socialPlannerPrice c d = totalDemand d / invCostSum c := rfl

/-- Minimum social cost $\frac{d^2}{2 \sum_k c_k^{-1}}$ at the social planner optimum. -/
noncomputable def socialPlannerOptimalCost (c : G → ℝ) (d : L → ℝ) : ℝ :=
  (totalDemand d) ^ 2 / (2 * invCostSum c)

/-- Definitional unfolding of `socialPlannerOptimalCost`. -/
theorem socialPlannerOptimalCost_def (c : G → ℝ) (d : L → ℝ) :
    socialPlannerOptimalCost c d = (totalDemand d) ^ 2 / (2 * invCostSum c) := rfl

/-- The social planner dispatch satisfies supply-demand balance $\sum_j g_j^* = d$. -/
theorem sum_socialPlannerDispatch [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) :
    ∑ j : G, socialPlannerDispatch c d j = totalDemand d := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  simp only [socialPlannerDispatch_def, div_mul_eq_mul_div, ← Finset.sum_div,
    ← Finset.sum_mul, ← invCostSum_def]
  field_simp

/-- Relation `c_j * g_j^* = \lambda^*` at the social planner optimum. -/
theorem mul_socialPlannerDispatch {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ) (j : G) :
    c j * socialPlannerDispatch c d j = socialPlannerPrice c d := by
  have hcj : c j ≠ 0 := (hc j).ne'
  rw [socialPlannerDispatch_def, socialPlannerPrice_def]
  field_simp

/-- Social cost evaluated at `socialPlannerDispatch c d` equals `socialPlannerOptimalCost c d`. -/
theorem socialCost_socialPlannerDispatch [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (d : L → ℝ) :
    socialCost c (socialPlannerDispatch c d) = socialPlannerOptimalCost c d := by
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  rw [socialCost_def, socialPlannerOptimalCost_def]
  have hterm : ∀ j : G, (c j / 2) * (socialPlannerDispatch c d j) ^ 2 =
      ((totalDemand d) ^ 2 / (2 * (invCostSum c) ^ 2)) * (c j)⁻¹ := fun j ↦ by
    have hcj : c j ≠ 0 := (hc j).ne'
    rw [socialPlannerDispatch_def]
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, ← invCostSum_def]
  field_simp

/-- Exact quadratic excess identity relative to the social planner optimum for any feasible
dispatch $\sum_j g_j = d$:
$\sum_j \frac{c_j}{2} g_j^2 - \frac{d^2}{2 \sum_k c_k^{-1}}
  = \sum_j \frac{c_j}{2} (g_j - g_j^*)^2$. -/
theorem socialCost_sub_optimalCost [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j) (d : L → ℝ)
    {g : G → ℝ} (hg : ∑ j : G, g j = totalDemand d) :
    socialCost c g - socialPlannerOptimalCost c d =
      ∑ j : G, (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2 := by
  have hquad : ∀ j : G, (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2 =
      (c j / 2) * (g j) ^ 2 - socialPlannerPrice c d * g j +
        (c j / 2) * (socialPlannerDispatch c d j) ^ 2 := fun j ↦ by
    have hmul := mul_socialPlannerDispatch hc d j
    calc
      (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2
        = (c j / 2) * (g j) ^ 2 - (c j * socialPlannerDispatch c d j) * g j +
            (c j / 2) * (socialPlannerDispatch c d j) ^ 2 := by ring
      _ = (c j / 2) * (g j) ^ 2 - socialPlannerPrice c d * g j +
            (c j / 2) * (socialPlannerDispatch c d j) ^ 2 := by rw [hmul]
  simp_rw [hquad, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hg]
  rw [← socialCost_def, ← socialCost_def, socialCost_socialPlannerDispatch hc d,
    socialPlannerPrice_def, socialPlannerOptimalCost_def]
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  field_simp
  ring

/-- Global optimality of `socialPlannerDispatch c d` for the social planner problem. -/
theorem isMinOn_socialPlannerDispatch [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (d : L → ℝ) :
    IsMinOn (socialCost c) {g : G → ℝ | ∑ j : G, g j = totalDemand d}
      (socialPlannerDispatch c d) := by
  intro g hg
  change socialCost c (socialPlannerDispatch c d) ≤ socialCost c g
  have hdiff := socialCost_sub_optimalCost hc d hg
  rw [socialCost_socialPlannerDispatch hc d]
  have hnonneg : 0 ≤ ∑ j : G, (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (half_pos (hc j)).le (sq_nonneg _)
  linarith

/-- Uniqueness of the social planner global minimizer. -/
theorem eq_socialPlannerDispatch_of_isMinOn [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (d : L → ℝ) {g : G → ℝ} (hg : ∑ j : G, g j = totalDemand d)
    (hmin : IsMinOn (socialCost c) {h : G → ℝ | ∑ j : G, h j = totalDemand d} g) :
    g = socialPlannerDispatch c d := by
  have hle : socialCost c g ≤ socialCost c (socialPlannerDispatch c d) :=
    hmin (sum_socialPlannerDispatch hc d)
  rw [socialCost_socialPlannerDispatch hc d] at hle
  have hsum_nonpos : ∑ j : G, (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2 ≤ 0 := by
    linarith [socialCost_sub_optimalCost hc d hg]
  have hzero : ∀ j ∈ (Finset.univ : Finset G),
      (c j / 2) * (g j - socialPlannerDispatch c d j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (half_pos (hc j)).le (sq_nonneg _)).mp
      (le_antisymm hsum_nonpos (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (half_pos (hc j)).le (sq_nonneg _)))
  ext j
  have hj := hzero j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with hc0 | hsq0
  · exact absurd hc0 (half_pos (hc j)).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- The social planner optimization problem (`\eqref{planner_problem}`) encoded as a canonical
`Optimization.NonlinearProgram` over `EuclideanSpace ℝ G`. -/
noncomputable def socialPlannerProgram (c : G → ℝ) (d : L → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ G) Unit Empty where
  obj x := socialCost c x.ofLp
  eqCon _ x := (∑ j : G, x j) - totalDemand d
  ineqCon := isEmptyElim

/-- Definitional unfolding of `socialPlannerProgram`. -/
theorem socialPlannerProgram_def (c : G → ℝ) (d : L → ℝ) :
    socialPlannerProgram c d =
      ⟨fun x ↦ socialCost c x.ofLp, fun _ x ↦ (∑ j : G, x j) - totalDemand d, isEmptyElim⟩ :=
  rfl

private noncomputable def coordProj (j : G) : StrongDual ℝ (EuclideanSpace ℝ G) :=
  EuclideanSpace.proj (𝕜 := ℝ) j

omit [Fintype G] in
private lemma coordProj_apply (j : G) (v : EuclideanSpace ℝ G) : coordProj j v = v j := rfl

private lemma fderiv_sum_coords (d : L → ℝ) (x : EuclideanSpace ℝ G) :
    fderiv ℝ (fun y : EuclideanSpace ℝ G ↦ (∑ j : G, y j) - totalDemand d) x =
      ∑ j : G, coordProj j := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (∑ j : G, y j) - totalDemand d)
      (∑ j : G, coordProj j) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ (coordProj j).hasFDerivAt).sub_const (totalDemand d)
  exact hd.fderiv

private lemma fderiv_socialCost (c : G → ℝ) (x : EuclideanSpace ℝ G) :
    fderiv ℝ (fun y : EuclideanSpace ℝ G ↦ socialCost c y.ofLp) x =
      ∑ j : G, (c j * x j) • coordProj j := by
  have hterm : ∀ j : G, HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (c j / 2) * (y j) ^ 2)
      ((c j * x j) • coordProj j) x := fun j ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (y j) ^ 2)
        ((2 * x j) • coordProj j) x := by
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (coordProj j y) ^ 2)
          ((2 • (coordProj j x) ^ (2 - 1)) • coordProj j) x :=
        (coordProj j).hasFDerivAt.pow 2
      change HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (y j) ^ 2) _ x at hp
      convert hp using 1
      rw [coordProj_apply]; ext v; simp [smul_eq_mul]
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ G ↦ (c j / 2) * (y j) ^ 2)
        ((c j / 2) • ((2 * x j) • coordProj j)) x := hsq.const_mul (c j / 2)
    have hcoef : (c j / 2) • ((2 * x j) • coordProj j) = (c j * x j) • coordProj j := by
      rw [smul_smul]; congr 1; ring
    exact hcoef ▸ hmul
  exact (HasFDerivAt.fun_sum fun j _ ↦ hterm j).fderiv

/-- KKT characterization of `socialPlannerProgram`: `(x, μ)` is a KKT point if and only if
`x.ofLp = socialPlannerDispatch c d` and `μ () = socialPlannerPrice c d`. -/
theorem isKKTPoint_socialPlannerProgram_iff [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (d : L → ℝ) (x : EuclideanSpace ℝ G) (μ : Unit → ℝ) (lam : Empty → ℝ) :
    (socialPlannerProgram c d).IsKKTPoint x μ lam ↔
      x.ofLp = socialPlannerDispatch c d ∧ μ () = socialPlannerPrice c d := by
  classical
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff]
  simp only [socialPlannerProgram_def, isEmptyElim, and_true, forall_const,
    IsEmpty.forall_iff, true_and, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [fderiv_socialCost, fderiv_sum_coords]
  have hstat_iff :
      (∑ j : G, (c j * x j) • coordProj j) - μ PUnit.unit • (∑ j : G, coordProj j) = 0 ↔
        ∀ j : G, c j * x j = μ () := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    constructor
    · intro h j
      let ej : EuclideanSpace ℝ G := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hv := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ G) ↦ L ej) h
      simp only [zero_apply, sum_apply, sub_apply, smul_apply, smul_eq_mul, coordProj_apply] at hv
      have hsingle : ∀ k : G, ej k = if k = j then 1 else 0 := fun k ↦ by
        simp only [ej, Pi.single_apply]
      simp_rw [hsingle, mul_ite, mul_one, mul_zero] at hv
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [hkj])
        (fun hju ↦ absurd (Finset.mem_univ j) hju)] at hv
      simp only [↓reduceIte] at hv
      exact sub_eq_zero.mp hv
    · intro h
      ext v
      simp only [zero_apply, sum_apply, sub_apply, smul_apply, smul_eq_mul, coordProj_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [h j]; ring
  rw [hstat_iff, sub_eq_zero]
  constructor
  · rintro ⟨hsum, hstation⟩
    have hx_eq : ∀ j : G, x j = (c j)⁻¹ * μ () := fun j ↦ by
      have hcj : c j ≠ 0 := (hc j).ne'
      have hj := hstation j
      field_simp [hj] at *
      linarith
    have hμ : μ () = socialPlannerPrice c d := by
      have hsum' : ∑ j : G, (c j)⁻¹ * μ () = totalDemand d := by
        simpa only [hx_eq] using hsum
      rw [← Finset.sum_mul, ← invCostSum_def] at hsum'
      have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
      rw [socialPlannerPrice_def]
      field_simp
      linarith
    refine ⟨?_, hμ⟩
    ext j
    rw [hx_eq j, hμ, socialPlannerDispatch_def, socialPlannerPrice_def]
    ring
  · rintro ⟨hx, hμ⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · have hsum := sum_socialPlannerDispatch hc d
      simpa only [← hx] using hsum
    · have hj := congr_fun hx j
      change x.ofLp j = socialPlannerDispatch c d j at hj
      rw [hj, hμ]
      exact mul_socialPlannerDispatch hc d j

end SocialPlanner

/-! ### Two-Stage Mechanism, Clearing, Payoffs, and Equilibrium Predicates -/

section MechanismAndEquilibria

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Intercept supply function dispatch $g_j^v = b^v \lambda^v - \beta_j^v$. -/
def interceptDispatch (b lam beta : ℝ) : ℝ := b * lam - beta

/-- Definitional unfolding of `interceptDispatch`. -/
theorem interceptDispatch_def (b lam beta : ℝ) :
    interceptDispatch b lam beta = b * lam - beta := rfl

/-- Stage clearing price
$\lambda^v = \frac{d^v + \sum_{j \in \mathcal{G}} \beta_j^v}{b^v |\mathcal{G}|}$
arising from $\sum_j (b^v \lambda^v - \beta_j^v) = d^v$. -/
noncomputable def clearingPrice (b totalDem : ℝ) (beta : G → ℝ) : ℝ :=
  (totalDem + ∑ j : G, beta j) / (b * (Fintype.card G : ℝ))

/-- Definitional unfolding of `clearingPrice`. -/
theorem clearingPrice_def (b totalDem : ℝ) (beta : G → ℝ) :
    clearingPrice b totalDem beta =
      (totalDem + ∑ j : G, beta j) / (b * (Fintype.card G : ℝ)) := rfl

/-- Clearing-price equivalence: $\sum_{j \in \mathcal{G}} (b \lambda - \beta_j) = D$
if and only if $\lambda = \mathrm{clearingPrice}\ b\ D\ \beta$, when $b \ne 0$ and $G$ is
nonempty. -/
theorem clearingPrice_iff [Nonempty G] {b : ℝ} (hb : b ≠ 0) (totalDem : ℝ) (beta : G → ℝ)
    (lam : ℝ) :
    ∑ j : G, interceptDispatch b lam (beta j) = totalDem ↔
      lam = clearingPrice b totalDem beta := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [interceptDispatch_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, clearingPrice_def]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Generator two-stage profit
$\pi_j(g_j^d, g_j^r, \lambda^d, \lambda^r)
  = \lambda^r g_j^r + \lambda^d g_j^d - \frac{c_j}{2}(g_j^d + g_j^r)^2$. -/
noncomputable def generatorProfit (c_j g_d g_r lam_d lam_r : ℝ) : ℝ :=
  lam_r * g_r + lam_d * g_d - (c_j / 2) * (g_d + g_r) ^ 2

/-- Definitional unfolding of `generatorProfit`. -/
theorem generatorProfit_def (c_j g_d g_r lam_d lam_r : ℝ) :
    generatorProfit c_j g_d g_r lam_d lam_r =
      lam_r * g_r + lam_d * g_d - (c_j / 2) * (g_d + g_r) ^ 2 := rfl

/-- Load two-stage payment
$\rho_l(d_l^d, \lambda^d, \lambda^r) = \lambda^d d_l^d + \lambda^r (d_l - d_l^d)$. -/
def loadPayment (d_l d_d lam_d lam_r : ℝ) : ℝ :=
  lam_d * d_d + lam_r * (d_l - d_d)

/-- Definitional unfolding of `loadPayment`. -/
theorem loadPayment_def (d_l d_d lam_d lam_r : ℝ) :
    loadPayment d_l d_d lam_d lam_r = lam_d * d_d + lam_r * (d_l - d_d) := rfl

/-- Aggregate generator profit across $\mathcal{G}$. -/
noncomputable def aggregateProfit (c g_d g_r : G → ℝ) (lam_d lam_r : ℝ) : ℝ :=
  ∑ j : G, generatorProfit (c j) (g_d j) (g_r j) lam_d lam_r

/-- Definitional unfolding of `aggregateProfit`. -/
theorem aggregateProfit_def (c g_d g_r : G → ℝ) (lam_d lam_r : ℝ) :
    aggregateProfit c g_d g_r lam_d lam_r =
      ∑ j : G, generatorProfit (c j) (g_d j) (g_r j) lam_d lam_r := rfl

/-- Aggregate load payment across $\mathcal{L}$. -/
def aggregatePayment (d d_d : L → ℝ) (lam_d lam_r : ℝ) : ℝ :=
  ∑ l : L, loadPayment (d l) (d_d l) lam_d lam_r

/-- Definitional unfolding of `aggregatePayment`. -/
theorem aggregatePayment_def (d d_d : L → ℝ) (lam_d lam_r : ℝ) :
    aggregatePayment d d_d lam_d lam_r =
      ∑ l : L, loadPayment (d l) (d_d l) lam_d lam_r := rfl

/-- Accounting identity: when day-ahead and real-time markets clear, aggregate load payment
equals aggregate generator revenue $\lambda^d \sum_j g_j^d + \lambda^r \sum_j g_j^r$, so
aggregate profit equals aggregate payment minus total generation cost. -/
theorem aggregateProfit_eq_aggregatePayment_sub_socialCost
    {c g_d g_r : G → ℝ} {d d_d : L → ℝ} {lam_d lam_r : ℝ}
    (hclear_d : ∑ j : G, g_d j = ∑ l : L, d_d l)
    (hclear_r : ∑ j : G, g_r j = ∑ l : L, (d l - d_d l)) :
    aggregateProfit c g_d g_r lam_d lam_r =
      aggregatePayment d d_d lam_d lam_r - socialCost c (fun j ↦ g_d j + g_r j) := by
  simp only [aggregateProfit_def, generatorProfit_def, aggregatePayment_def, loadPayment_def,
    socialCost_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hclear_d, hclear_r]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Competitive equilibrium (price-taking participation, Definition 1 + Definition 3) in the
standard two-stage intercept-bidding market: each generator maximizes profit at fixed prices
$(\lambda^d, \lambda^r)$, each load minimizes payment at fixed prices, and both stages clear. -/
def IsCompetitiveEquilibrium (c : G → ℝ) (d : L → ℝ) (bd br : ℝ)
    (beta_d beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) : Prop :=
  (∀ j : G, IsMaxOn (fun p : ℝ × ℝ ↦
      generatorProfit (c j) (interceptDispatch bd lam_d p.1) (interceptDispatch br lam_r p.2)
        lam_d lam_r) Set.univ (beta_d j, beta_r j)) ∧
    (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
    (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) ∧
    (∑ j : G, interceptDispatch br lam_r (beta_r j) = ∑ l : L, (d l - d_d l))

/-- Definitional unfolding of `IsCompetitiveEquilibrium`. -/
theorem isCompetitiveEquilibrium_def (c : G → ℝ) (d : L → ℝ) (bd br : ℝ)
    (beta_d beta_r : G → ℝ) (d_d : L → ℝ) (lam_d lam_r : ℝ) :
    IsCompetitiveEquilibrium c d bd br beta_d beta_r d_d lam_d lam_r =
      ((∀ j : G, IsMaxOn (fun p : ℝ × ℝ ↦
          generatorProfit (c j) (interceptDispatch bd lam_d p.1) (interceptDispatch br lam_r p.2)
            lam_d lam_r) Set.univ (beta_d j, beta_r j)) ∧
        (∀ l : L, IsMinOn (fun x : ℝ ↦ loadPayment (d l) x lam_d lam_r) Set.univ (d_d l)) ∧
        (∑ j : G, interceptDispatch bd lam_d (beta_d j) = ∑ l : L, d_d l) ∧
        (∑ j : G, interceptDispatch br lam_r (beta_r j) = ∑ l : L, (d l - d_d l))) :=
  rfl

/-- Real-time subgame Nash equilibrium utility for strategic generator `j : G` given day-ahead
dispatches `g_d : G → ℝ`, day-ahead price `lam_d : ℝ`, and residual real-time demand `d_r : ℝ`. -/
noncomputable def rtSubgameUtility (c g_d : G → ℝ) (br lam_d d_r : ℝ)
    (j : G) (beta_r : G → ℝ) : ℝ :=
  let lam_r := clearingPrice br d_r beta_r
  generatorProfit (c j) (g_d j) (interceptDispatch br lam_r (beta_r j)) lam_d lam_r

/-- Definitional unfolding of `rtSubgameUtility`. -/
theorem rtSubgameUtility_def (c g_d : G → ℝ) (br lam_d d_r : ℝ) (j : G) (beta_r : G → ℝ) :
    rtSubgameUtility c g_d br lam_d d_r j beta_r =
      generatorProfit (c j) (g_d j) (interceptDispatch br (clearingPrice br d_r beta_r) (beta_r j))
        lam_d (clearingPrice br d_r beta_r) := rfl

/-- Real-time subgame Nash equilibrium (`GameTheory.IsNashEquilibrium`) among strategic
generators bidding `beta_r : G → ℝ` given day-ahead dispatches `g_d` and residual demand `d_r`. -/
def IsRealTimeSubgameNash [DecidableEq G] (c g_d : G → ℝ) (br d_r : ℝ)
    (beta_r : G → ℝ) : Prop :=
  GameTheory.IsNashEquilibrium (rtSubgameUtility c g_d br 0 d_r) beta_r

/-- Definitional unfolding of `IsRealTimeSubgameNash`. -/
theorem isRealTimeSubgameNash_def [DecidableEq G] (c g_d : G → ℝ) (br d_r : ℝ)
    (beta_r : G → ℝ) :
    IsRealTimeSubgameNash c g_d br d_r beta_r =
      GameTheory.IsNashEquilibrium (rtSubgameUtility c g_d br 0 d_r) beta_r :=
  rfl

/-- Equivalence showing `IsRealTimeSubgameNash` is independent of the fixed day-ahead price
`lam_d`. -/
theorem isRealTimeSubgameNash_iff_with_lam_d [DecidableEq G] (c g_d : G → ℝ) (br lam_d d_r : ℝ)
    (beta_r : G → ℝ) :
    IsRealTimeSubgameNash c g_d br d_r beta_r ↔
      GameTheory.IsNashEquilibrium (rtSubgameUtility c g_d br lam_d d_r) beta_r := by
  simp only [IsRealTimeSubgameNash, GameTheory.isNashEquilibrium_iff, rtSubgameUtility,
    generatorProfit_def]
  refine forall₂_congr fun j y ↦ ?_
  have hdiff : ∀ b : G → ℝ,
      clearingPrice br d_r b *
          interceptDispatch br (clearingPrice br d_r b) (b j) +
        lam_d * g_d j -
        c j / 2 * (g_d j + interceptDispatch br (clearingPrice br d_r b) (b j)) ^ 2 =
      (clearingPrice br d_r b *
          interceptDispatch br (clearingPrice br d_r b) (b j) +
        0 * g_d j -
        c j / 2 * (g_d j + interceptDispatch br (clearingPrice br d_r b) (b j)) ^ 2) +
        lam_d * g_d j := fun _ ↦ by ring
  rw [hdiff (Function.update beta_r j y), hdiff beta_r]
  exact (add_le_add_iff_right (lam_d * g_d j)).symm

/-- Combined two-stage action-profile utility on player type `G ⊕ L` for strategic participants
playing `(beta_d, d_d)` in day-ahead and anticipating a given real-time subgame solver
`(rtDispatch, rtPrice)` as a function of `(g_d, d_r)`. -/
noncomputable def twoStageUtility (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (p : G ⊕ L) (strat : G ⊕ L → ℝ) : ℝ :=
  let beta_d : G → ℝ := fun j ↦ strat (Sum.inl j)
  let d_d : L → ℝ := fun l ↦ strat (Sum.inr l)
  let D_d : ℝ := ∑ l : L, d_d l
  let d_r : ℝ := totalDemand d - D_d
  let lam_d : ℝ := clearingPrice bd D_d beta_d
  let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
  match p with
  | Sum.inl j => generatorProfit (c j) (g_d j) (rtDispatch g_d d_r j) lam_d (rtPrice g_d d_r)
  | Sum.inr l => -loadPayment (d l) (d_d l) lam_d (rtPrice g_d d_r)

/-- Definitional unfolding of `twoStageUtility` on a generator `Sum.inl j`. -/
theorem twoStageUtility_inl (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (j : G) (strat : G ⊕ L → ℝ) :
    twoStageUtility c d bd rtDispatch rtPrice (Sum.inl j) strat =
      (let beta_d : G → ℝ := fun k ↦ strat (Sum.inl k);
       let D_d : ℝ := ∑ l : L, strat (Sum.inr l);
       let d_r : ℝ := totalDemand d - D_d;
       let lam_d : ℝ := clearingPrice bd D_d beta_d;
       let g_d : G → ℝ := fun k ↦ interceptDispatch bd lam_d (beta_d k);
       generatorProfit (c j) (g_d j) (rtDispatch g_d d_r j) lam_d (rtPrice g_d d_r)) :=
  rfl

/-- Definitional unfolding of `twoStageUtility` on a load `Sum.inr l`. -/
theorem twoStageUtility_inr (c : G → ℝ) (d : L → ℝ) (bd : ℝ)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (l : L) (strat : G ⊕ L → ℝ) :
    twoStageUtility c d bd rtDispatch rtPrice (Sum.inr l) strat =
      (let beta_d : G → ℝ := fun k ↦ strat (Sum.inl k);
       let D_d : ℝ := ∑ m : L, strat (Sum.inr m);
       let d_r : ℝ := totalDemand d - D_d;
       let lam_d : ℝ := clearingPrice bd D_d beta_d;
       let g_d : G → ℝ := fun k ↦ interceptDispatch bd lam_d (beta_d k);
       -loadPayment (d l) (strat (Sum.inr l)) lam_d (rtPrice g_d d_r)) :=
  rfl

/-- Two-stage Nash equilibrium (`GameTheory.IsNashEquilibrium` on `G ⊕ L`) paired with a
real-time subgame Nash equilibrium selector `(rtDispatch, rtPrice)` satisfying subgame optimality
at every day-ahead outcome `(g_d, d_r)`. -/
def IsTwoStageNash [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (bd br : ℝ)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) : Prop :=
  (∀ g_d d_r,
    let beta_r : G → ℝ := fun j ↦ interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r j)
    IsRealTimeSubgameNash c g_d br d_r beta_r ∧
      rtPrice g_d d_r = clearingPrice br d_r beta_r) ∧
    GameTheory.IsNashEquilibrium (twoStageUtility c d bd rtDispatch rtPrice)
      (Sum.elim beta_d d_d)

/-- Definitional unfolding of `IsTwoStageNash`. -/
theorem isTwoStageNash_def [DecidableEq G] [DecidableEq L] (c : G → ℝ) (d : L → ℝ) (bd br : ℝ)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    (beta_d : G → ℝ) (d_d : L → ℝ) :
    IsTwoStageNash c d bd br rtDispatch rtPrice beta_d d_d =
      ((∀ g_d d_r,
        let beta_r : G → ℝ := fun j ↦ interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r j)
        IsRealTimeSubgameNash c g_d br d_r beta_r ∧
          rtPrice g_d d_r = clearingPrice br d_r beta_r) ∧
        GameTheory.IsNashEquilibrium (twoStageUtility c d bd rtDispatch rtPrice)
          (Sum.elim beta_d d_d)) := rfl

/-- Symmetric generator-side bids (Definition 4) via
`GameTheory.IsSymmetricProfile`. -/
def IsSymmetricBids (beta_d beta_r : G → ℝ) : Prop :=
  GameTheory.IsSymmetricProfile beta_d ∧ GameTheory.IsSymmetricProfile beta_r

omit [Fintype G] in
/-- Characterization of `IsSymmetricBids`. -/
@[simp, grind =]
theorem isSymmetricBids_iff (beta_d beta_r : G → ℝ) :
    IsSymmetricBids beta_d beta_r ↔
      (∀ j k : G, beta_d j = beta_d k) ∧ (∀ j k : G, beta_r j = beta_r k) := by
  simp only [IsSymmetricBids, GameTheory.isSymmetricProfile_iff]

end MechanismAndEquilibria

end Papers.arxiv_2308_05570
