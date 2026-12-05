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

public import Papers.arxiv_2308_05570.StandardNash
public import Papers.arxiv_2308_05570.RealTimeMPM
public import Papers.arxiv_2308_05570.DayAheadMPM

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market Analysis: Welfare, Profit, Payment Ratios, and Monotonicity (Section 5)

This module formalizes Section 5 of
*Intercept Function and Quantity Bidding in Two-stage Electricity Market with Market Power
Mitigation* (`arXiv:2308.05570`), comparing standard two-stage markets with real-time and
day-ahead MPM policies.

## Main declarations

- `Papers.arxiv_2308_05570.daMPMHeterogeneityDelta`,
  `daMPMHeterogeneityDelta_nonneg`, `daMPMHeterogeneityDelta_eq_zero_iff`:
  heterogeneity term $\Delta \ge 0$ (`\ref{tab:cost_profit_table}`) proved via Cauchy–Schwarz,
  vanishing iff generators have identical costs.
- `Papers.arxiv_2308_05570.daMPM_nash_metrics`, `std_nash_metrics`,
  `rtMPM_nash_metrics`: exact closed-form social cost, aggregate generator profit, and aggregate
  load payment at Nash equilibrium under DA-MPM, Standard, and RT-MPM markets, matching Table 2.
- `Papers.arxiv_2308_05570.daMPM_profit_lt_ce` (Corollary 3),
  `daMPM_socialCost_homogeneous` (Corollary 4), `std_profit_and_payment_gt_ce`:
  welfare comparisons between Nash and competitive equilibria.
- `Papers.arxiv_2308_05570.daMPMProfitRatio`, `daMPMPaymentRatio`, `daMPM_ratios_monotone`,
  `stdProfitRatio`, `stdPaymentRatio`, `std_ratios_unit_slope_monotone`:
  normalized Nash-to-CE ratios and exact monotonicity in $|\mathcal{L}|$ and $|\mathcal{G}|$
  under DA-MPM (general $b^r > 0$) and in the standard market under $b^d = b^r = 1/c$
  (Figure 1).

## Source correspondence

Anchored to `main.tex` (Section 5):
- `\label{tab:eqbm_table}` (Table 1) and `\label{tab:cost_profit_table}` (Table 2).
- Corollaries 3 and 4 (`main.tex:638-646`).
- Normalized profit/payment ratio monotonicity (`\label{fig:ratio}`, `main.tex:686-697`).

## Formalization Notes

None in Section 5 (Figure 1 monotonicity in `main.tex:686-692` is explicitly analyzed under
$b^d = b^r = 1/c$).
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open Finset
open scoped BigOperators

section MarketAnalysis

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Heterogeneity term $\Delta$ from Table 2:
$\Delta := \sum_{j \in \mathcal{G}} \frac{c_j}{C_j^2} -
  \frac{\left(\sum_{j \in \mathcal{G}} C_j^{-1}\right)^2}{\sum_{j \in \mathcal{G}} c_j^{-1}}$,
where $C_j = \frac{1}{b^r(|\mathcal{G}| - 1)} + c_j$. -/
noncomputable def daMPMHeterogeneityDelta (br : ℝ) (c : G → ℝ) : ℝ :=
  (∑ j : G, c j / (augCost br (Fintype.card G) (c j)) ^ 2) -
    (invAugCostSum br c) ^ 2 / invCostSum c

/-- Definitional unfolding of `daMPMHeterogeneityDelta`. -/
theorem daMPMHeterogeneityDelta_def (br : ℝ) (c : G → ℝ) :
    daMPMHeterogeneityDelta br c =
      (∑ j : G, c j / (augCost br (Fintype.card G) (c j)) ^ 2) -
        (invAugCostSum br c) ^ 2 / invCostSum c := rfl

/-- Nonnegativity $\Delta \ge 0$, proved by Cauchy–Schwarz on
vectors $u_j = \sqrt{c_j} C_j^{-1}$ and $v_j = c_j^{-1/2}$. -/
theorem daMPMHeterogeneityDelta_nonneg [Nonempty G] {br : ℝ} (hbr : 0 < br) {c : G → ℝ}
    (hc : ∀ j, 0 < c j) (hG : 1 < Fintype.card G) :
    0 ≤ daMPMHeterogeneityDelta br c := by
  have hS : 0 < invCostSum c := invCostSum_pos hc
  let f : G → ℝ := fun j ↦ Real.sqrt (c j) / augCost br (Fintype.card G) (c j)
  let g : G → ℝ := fun j ↦ 1 / Real.sqrt (c j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) f g
  have hfg : ∑ j : G, f j * g j = invAugCostSum br c := by
    rw [invAugCostSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : Real.sqrt (c j) ≠ 0 := (Real.sqrt_pos.mpr (hc j)).ne'
    dsimp only [f, g]
    field_simp
  have hf2 : ∑ j : G, (f j) ^ 2 = ∑ j : G, c j / (augCost br (Fintype.card G) (c j)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt (hc j).le]
  have hg2 : ∑ j : G, (g j) ^ 2 = invCostSum c := by
    rw [invCostSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [div_pow, one_pow, Real.sq_sqrt (hc j).le, inv_eq_one_div]
  rw [hfg, hf2, hg2] at hcs
  have hC : ∀ j : G, 0 < augCost br (Fintype.card G) (c j) := fun j ↦
    augCost_pos hbr hG (hc j)
  rw [daMPMHeterogeneityDelta_def, sub_nonneg, div_le_iff₀ hS]
  exact hcs

/-- Heterogeneity characterization: when `br > 0`, `c_j > 0`, and `|G| > 1`, $\Delta = 0$ if and
only if all generators have identical costs $c_j = c_k$. -/
theorem daMPMHeterogeneityDelta_eq_zero_iff [Nonempty G] {br : ℝ} (hbr : 0 < br) {c : G → ℝ}
    (hc : ∀ j, 0 < c j) (hG : 1 < Fintype.card G) :
    daMPMHeterogeneityDelta br c = 0 ↔ ∀ j k : G, c j = c k := by
  have hS : 0 < invCostSum c := invCostSum_pos hc
  have hSne : invCostSum c ≠ 0 := hS.ne'
  have hSC : 0 < invAugCostSum br c := invAugCostSum_pos hbr hc hG
  constructor
  · intro h0
    have hmul : (∑ j : G, c j / (augCost br (Fintype.card G) (c j)) ^ 2) * invCostSum c =
        (invAugCostSum br c) ^ 2 := by
      rw [daMPMHeterogeneityDelta_def] at h0
      have hdiv : (∑ j : G, c j / (augCost br (Fintype.card G) (c j)) ^ 2) =
          (invAugCostSum br c) ^ 2 / invCostSum c := sub_eq_zero.mp h0
      rw [hdiv, div_mul_cancel₀ _ hSne]
    let r : ℝ := invAugCostSum br c / invCostSum c
    have hsq_sum : ∑ j : G, c j * (1 / augCost br (Fintype.card G) (c j) - r / c j) ^ 2 = 0 := by
      have hterm : ∀ j : G, c j * (1 / augCost br (Fintype.card G) (c j) - r / c j) ^ 2 =
          c j / (augCost br (Fintype.card G) (c j)) ^ 2 -
            2 * r * (augCost br (Fintype.card G) (c j))⁻¹ + r ^ 2 * (c j)⁻¹ := fun j ↦ by
        have hcj : c j ≠ 0 := (hc j).ne'
        have hCj : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
        simp only [inv_eq_one_div]
        field_simp
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← invAugCostSum_def, ← invCostSum_def]
      dsimp only [r]
      field_simp at hmul ⊢
      linarith
    have hzero : ∀ j : G, 1 / augCost br (Fintype.card G) (c j) - r / c j = 0 := fun j ↦ by
      have hmem : c j * (1 / augCost br (Fintype.card G) (c j) - r / c j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hc k).le (sq_nonneg _)).mp hsq_sum j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hmem with hcj | hsq
      · exact absurd hcj (hc j).ne'
      · exact sq_eq_zero_iff.mp hsq
    have hrpos : 0 < r := div_pos hSC hS
    have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
    have hconst : ∀ j : G, c j = r / ((1 - r) * (br * ((Fintype.card G : ℝ) - 1))) := by
      intro j
      have hj := hzero j
      have hCj : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
      have hcj : c j ≠ 0 := (hc j).ne'
      have heq : c j = r * augCost br (Fintype.card G) (c j) := by
        field_simp at hj
        linarith
      rw [augCost_def] at heq
      have h1r : 1 - r ≠ 0 := by
        intro h1
        have hr1 : r = 1 := by linarith
        rw [hr1, one_mul] at heq
        have hadd : 0 < 1 / (br * ((Fintype.card G : ℝ) - 1)) := by positivity
        linarith
      have heq2 : (1 - r) * c j = r / (br * ((Fintype.card G : ℝ) - 1)) := by
        linear_combination heq
      have hbrG : br * ((Fintype.card G : ℝ) - 1) ≠ 0 := mul_ne_zero hbr.ne' hG1.ne'
      have hden : (1 - r) * (br * ((Fintype.card G : ℝ) - 1)) ≠ 0 := mul_ne_zero h1r hbrG
      have heq3 : c j * ((1 - r) * (br * ((Fintype.card G : ℝ) - 1))) = r := by
        calc
          c j * ((1 - r) * (br * ((Fintype.card G : ℝ) - 1)))
            = ((1 - r) * c j) * (br * ((Fintype.card G : ℝ) - 1)) := by ring
          _ = (r / (br * ((Fintype.card G : ℝ) - 1))) * (br * ((Fintype.card G : ℝ) - 1)) := by
              rw [heq2]
          _ = r := div_mul_cancel₀ _ hbrG
      exact (eq_div_iff hden).mpr heq3
    intro j k
    rw [hconst j, hconst k]
  · intro hconst
    obtain ⟨j₀⟩ := ‹Nonempty G›
    have hcj : ∀ j : G, c j = c j₀ := fun j ↦ hconst j j₀
    have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hc0 : c j₀ ≠ 0 := (hc j₀).ne'
    have hC0 : augCost br (Fintype.card G) (c j₀) ≠ 0 := (augCost_pos hbr hG (hc j₀)).ne'
    rw [daMPMHeterogeneityDelta_def, invAugCostSum_def, invCostSum_def]
    simp_rw [hcj]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

/-- Tuple `(d_d, D^d, D^r, g_d, g_r, \lambda^d, \lambda^r)` bundling the unique DA-MPM
Stackelberg-Nash equilibrium outcome. -/
noncomputable def daMPMNashOutcome (br : ℝ) (c : G → ℝ) (d : L → ℝ) :
    (L → ℝ) × ℝ × ℝ × (G → ℝ) × (G → ℝ) × ℝ × ℝ :=
  let d_d : L → ℝ := daMPMNashLoadDA br c (Fintype.card L) d
  let Dd := ∑ l : L, d_d l
  let Dr := totalDemand d - Dd
  let g_d : G → ℝ := daMPMDispatch c Dd
  let g_r : G → ℝ := augDispatch c g_d br Dr
  let lam_d := daMPMPrice c Dd
  let lam_r := augPrice c g_d br Dr
  (d_d, Dd, Dr, g_d, g_r, lam_d, lam_r)

/-- Definitional unfolding of `daMPMNashOutcome`. -/
theorem daMPMNashOutcome_def (br : ℝ) (c : G → ℝ) (d : L → ℝ) :
    daMPMNashOutcome br c d =
      (let d_d : L → ℝ := daMPMNashLoadDA br c (Fintype.card L) d
       let Dd := ∑ l : L, d_d l
       let Dr := totalDemand d - Dd
       let g_d : G → ℝ := daMPMDispatch c Dd
       let g_r : G → ℝ := augDispatch c g_d br Dr
       let lam_d := daMPMPrice c Dd
       let lam_r := augPrice c g_d br Dr
       (d_d, Dd, Dr, g_d, g_r, lam_d, lam_r)) := rfl

/-- Equilibrium welfare metrics (`socialCost`, `aggregateProfit`, `aggregatePayment`) under a
day-ahead MPM policy (`\label{tab:cost_profit_table}`, row 1):
1. Social cost equals `socialPlannerOptimalCost c d * (1 + Δ / ((|L| + 1)^2 * invCostSum c))`,
2. Aggregate profit equals
   `socialPlannerOptimalCost c d * (1 - ρ * (2|L|/(|L|+1)^2) - Δ / ((|L|+1)^2 * invCostSum c))`,
3. Aggregate payment equals
   `(totalDemand d)^2 / invCostSum c * (1 - ρ * (|L|/(|L|+1)^2))`. -/
theorem daMPM_nash_metrics [Nonempty L] {c : G → ℝ} (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let (d_d, _Dd, _Dr, g_d, g_r, lam_d, lam_r) := daMPMNashOutcome br c d
    let rho := invAugCostSum br c / invCostSum c
    let Lr : ℝ := (Fintype.card L : ℝ)
    socialCost c (fun j ↦ g_d j + g_r j) =
      socialPlannerOptimalCost c d *
        (1 + daMPMHeterogeneityDelta br c / (invCostSum c * (Lr + 1) ^ 2)) ∧
      aggregateProfit c g_d g_r lam_d lam_r =
        socialPlannerOptimalCost c d *
          (1 - rho * (2 * Lr / (Lr + 1) ^ 2) -
            daMPMHeterogeneityDelta br c / (invCostSum c * (Lr + 1) ^ 2)) ∧
      aggregatePayment d d_d lam_d lam_r =
        (totalDemand d) ^ 2 / invCostSum c * (1 - rho * (Lr / (Lr + 1) ^ 2)) := by
  dsimp only [daMPMNashOutcome]
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hL1 : (Fintype.card L : ℝ) + 1 ≠ 0 := by positivity
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  have hSC : invAugCostSum br c ≠ 0 := (invAugCostSum_pos hbr hc hG).ne'
  have hDd : ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l =
      daMPMTotalDA br c (Fintype.card L) (totalDemand d) := by
    simp only [daMPMNashLoadDA_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← totalDemand_def,
      daMPMTotalDA_def]
    field_simp
    ring
  have hDr : totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l =
      daMPMTotalRT br c (Fintype.card L) (totalDemand d) := by
    rw [hDd, daMPMTotalDA_def, daMPMTotalRT_def]
    ring
  have hlam_d : daMPMPrice c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) =
      daMPMNashPriceDA br c (Fintype.card L) (totalDemand d) := by
    rw [hDd, daMPMPrice_def, daMPMTotalDA_def, daMPMNashPriceDA_def]
    ring
  have hlam_r : augPrice c (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l))
      br (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) =
      daMPMNashPriceRT br c (Fintype.card L) (totalDemand d) := by
    rw [daMPM_subgame_price hc hbr hG, hDd, daMPMTotalDA_def, daMPMNashPriceRT_def,
      daMPMNashPriceDA_def]
    field_simp
    ring
  have hgd : ∀ j : G, daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j =
      (1 - invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c)) *
        (c j)⁻¹ * (totalDemand d / invCostSum c) := fun j ↦ by
    rw [daMPMDispatch_def, hlam_d, daMPMNashPriceDA_def]
    ring
  have hgr : ∀ j : G, augDispatch c
      (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
      (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j =
      (augCost br (Fintype.card G) (c j))⁻¹ / ((Fintype.card L : ℝ) + 1) *
        (totalDemand d / invCostSum c) := fun j ↦ by
    rw [daMPM_subgame_dispatch hc hbr hG, hDr, daMPMTotalRT_def]
    field_simp
  have hsc : socialCost c (fun j ↦
      daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j +
      augDispatch c (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
        (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j) =
      socialPlannerOptimalCost c d *
        (1 + daMPMHeterogeneityDelta br c / (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2)) := by
    rw [socialCost_def]
    have hterm : ∀ j : G, (c j / 2) *
        (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j +
          augDispatch c (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
            (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j) ^ 2 =
        (totalDemand d) ^ 2 / (2 * (invCostSum c) ^ 2) *
          ((1 - invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c)) ^ 2 * (c j)⁻¹ +
            2 * (1 - invAugCostSum br c / (((Fintype.card L : ℝ) + 1) * invCostSum c)) /
              ((Fintype.card L : ℝ) + 1) * (augCost br (Fintype.card G) (c j))⁻¹ +
            (1 / ((Fintype.card L : ℝ) + 1) ^ 2) *
              (c j / (augCost br (Fintype.card G) (c j)) ^ 2)) := fun j ↦ by
      have hcj : c j ≠ 0 := (hc j).ne'
      have hCj : augCost br (Fintype.card G) (c j) ≠ 0 := (augCost_pos hbr hG (hc j)).ne'
      rw [hgd j, hgr j]
      field_simp
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← invAugCostSum_def, ← invCostSum_def]
    rw [socialPlannerOptimalCost_def, daMPMHeterogeneityDelta_def]
    field_simp
    ring
  have hpay : aggregatePayment d (daMPMNashLoadDA br c (Fintype.card L) d)
      (daMPMPrice c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l))
      (augPrice c (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
        (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) =
      (totalDemand d) ^ 2 / invCostSum c *
        (1 - invAugCostSum br c / invCostSum c *
          ((Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2)) := by
    rw [aggregatePayment_def]
    simp_rw [loadPayment_def]
    rw [hlam_d, hlam_r]
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← totalDemand_def, hDd]
    rw [daMPMTotalDA_def, daMPMNashPriceRT_def, daMPMNashPriceDA_def]
    field_simp
    ring
  refine ⟨hsc, ?_, hpay⟩
  have hclear_d : ∑ j : G, daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j =
      ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l :=
    sum_daMPMDispatch hc _
  have hclear_r : ∑ j : G, augDispatch c
      (daMPMDispatch c (∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l)) br
      (totalDemand d - ∑ l : L, daMPMNashLoadDA br c (Fintype.card L) d l) j =
      ∑ l : L, (d l - daMPMNashLoadDA br c (Fintype.card L) d l) := by
    rw [sum_augDispatch _ hc hbr hG, Finset.sum_sub_distrib, totalDemand_def]
  rw [aggregateProfit_eq_aggregatePayment_sub_socialCost hclear_d hclear_r, hpay, hsc,
    socialPlannerOptimalCost_def]
  field_simp
  ring

/-- Tuple `(d_d, D^d, D^r, g_d, g_r, \lambda^d, \lambda^r)` bundling the unique symmetric standard
two-stage Nash equilibrium outcome for homogeneous generators. -/
noncomputable def stdNashOutcome (bd br c : ℝ) (d : L → ℝ) :
    (L → ℝ) × ℝ × ℝ × (G → ℝ) × (G → ℝ) × ℝ × ℝ :=
  let beta_d : G → ℝ := fun _ ↦
    stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
  let d_d : L → ℝ := stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d
  let Dd := ∑ l : L, d_d l
  let Dr := totalDemand d - Dd
  let lam_d := clearingPrice bd Dd beta_d
  let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
  let lam_r := augPrice (fun _ : G ↦ c) g_d br Dr
  let g_r : G → ℝ := augDispatch (fun _ : G ↦ c) g_d br Dr
  (d_d, Dd, Dr, g_d, g_r, lam_d, lam_r)

/-- Definitional unfolding of `stdNashOutcome`. -/
theorem stdNashOutcome_def (bd br c : ℝ) (d : L → ℝ) :
    stdNashOutcome (G := G) bd br c d =
      (let beta_d : G → ℝ := fun _ ↦
         stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
       let d_d : L → ℝ := stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d
       let Dd := ∑ l : L, d_d l
       let Dr := totalDemand d - Dd
       let lam_d := clearingPrice bd Dd beta_d
       let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
       let lam_r := augPrice (fun _ : G ↦ c) g_d br Dr
       let g_r : G → ℝ := augDispatch (fun _ : G ↦ c) g_d br Dr
       (d_d, Dd, Dr, g_d, g_r, lam_d, lam_r)) := rfl

/-- Equilibrium welfare metrics (`socialCost`, `aggregateProfit`, `aggregatePayment`) in the
standard symmetric Nash equilibrium with homogeneous generator cost $c > 0$
(`\label{tab:cost_profit_table}`, row 2):
1. Social cost equals `socialPlannerOptimalCost (fun _ ↦ c) d` (normalized ratio `1`),
2. Aggregate profit equals `(c * d^2 / (2 * |G|)) * ratio_prof`,
3. Aggregate payment equals `(c * d^2 / |G|) * ratio_pay`. -/
theorem std_nash_metrics [Nonempty L] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let (d_d, Dd, Dr, g_d, g_r, lam_d, lam_r) := stdNashOutcome (G := G) bd br c d
    let G1 : ℝ := (Fintype.card G : ℝ) - 1
    let d_tot := totalDemand d
    socialCost (fun _ : G ↦ c) (fun j ↦ g_d j + g_r j) =
      socialPlannerOptimalCost (fun _ : G ↦ c) d ∧
      aggregateProfit (fun _ : G ↦ c) g_d g_r lam_d lam_r =
        socialPlannerOptimalCost (fun _ : G ↦ c) d *
          (1 + 2 / (br * c * G1 + 1) * (Dd * Dr / d_tot ^ 2) +
            2 / (bd * c * G1) * (Dd ^ 2 / d_tot ^ 2) +
            2 / (br * c * G1) * (Dr ^ 2 / d_tot ^ 2)) ∧
      aggregatePayment d d_d lam_d lam_r =
        (d_tot ^ 2 / invCostSum (fun _ : G ↦ c)) *
          (1 + 1 / (br * c * G1 + 1) * (Dd * Dr / d_tot ^ 2) +
            1 / (bd * c * G1) * (Dd ^ 2 / d_tot ^ 2) +
            1 / (br * c * G1) * (Dr ^ 2 / d_tot ^ 2)) := by
  by_cases hd0 : totalDemand d = 0
  · dsimp only [stdNashOutcome]
    have hL : 0 < Fintype.card L := Fintype.card_pos
    have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
    have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG1 : (Fintype.card G : ℝ) - 1 ≠ 0 :=
      (sub_pos.mpr (Nat.one_lt_cast.mpr hG)).ne'
    have hDne : stdNashDenom bd br c (Fintype.card G) (Fintype.card L) ≠ 0 :=
      (stdNashDenom_pos hbd hbr hc hG hL).ne'
    have hDd0 : ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l = 0 := by
      rw [sum_stdNashLoadDA hbd hbr hc hG d, hd0, stdNashTotalDA_def, mul_zero]
    have hDr0 : totalDemand d -
        ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l = 0 := by
      rw [hd0, hDd0, sub_zero]
    have halg := stdNash_prices_and_dispatches hbd hbr hc hG d
    dsimp only at halg
    rcases halg with ⟨hDd, hDr, hgd, hgr, _, hlamd, hlamr⟩
    have hgd0 : ∀ j : G, interceptDispatch bd (clearingPrice bd
        (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
        (fun _ ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) = 0 := fun j ↦ by
      rw [hgd j, hDd0, zero_div]
    have hgr0 : ∀ j : G, augDispatch (fun _ : G ↦ c) (fun k ↦ interceptDispatch bd
        (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
        (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) j =
        0 := fun j ↦ by
      rw [hgr j, hDr0, zero_div]
    have hlamd0 : clearingPrice bd
        (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
        (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) =
        0 := by
      rw [hlamd, stdNashPriceDA_def, hd0, stdNashTotalDA_def]
      ring
    have hlamr0 : augPrice (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
        (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
        (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) =
        0 := by
      rw [hlamr, stdNashPriceRT_def, stdNashPriceDA_def, hd0, stdNashTotalDA_def]
      ring
    have hopt0 : socialPlannerOptimalCost (fun _ : G ↦ c) d = 0 := by
      rw [socialPlannerOptimalCost_def, hd0]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [socialCost_def, hopt0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hgr0 j, hgd0 j, add_zero, zero_pow two_ne_zero, mul_zero]
    · rw [aggregateProfit_def, hopt0, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [generatorProfit_def, hlamr0, hgr0 j, hgd0 j, hlamd0]
      ring
    · rw [aggregatePayment_def]
      simp_rw [loadPayment_def]
      rw [hlamr0, hlamd0]
      simp only [zero_mul, add_zero, Finset.sum_const_zero]
      rw [hd0]
      ring
  · dsimp only [stdNashOutcome]
    have hL : 0 < Fintype.card L := Fintype.card_pos
    have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
    have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
    have hG1ne : (Fintype.card G : ℝ) - 1 ≠ 0 := hG1.ne'
    have hbdne : bd ≠ 0 := hbd.ne'
    have hbrne : br ≠ 0 := hbr.ne'
    have hcne : c ≠ 0 := hc.ne'
    have hbrc : br * c * ((Fintype.card G : ℝ) - 1) + 1 ≠ 0 := by positivity
    have hS : invCostSum (fun _ : G ↦ c) = (Fintype.card G : ℝ) / c := by
      rw [invCostSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
    have halg := stdNash_prices_and_dispatches hbd hbr hc hG d
    dsimp only at halg
    rcases halg with ⟨hDd, hDr, hgd, hgr, _, hlamd, hlamr⟩
    have hsc : socialCost (fun _ : G ↦ c) (fun j ↦
        interceptDispatch bd (clearingPrice bd
          (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
          (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) +
        augDispatch (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
          (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
            (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
          (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
          (totalDemand d -
            ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) j) =
        socialPlannerOptimalCost (fun _ : G ↦ c) d := by
      rw [socialCost_def, socialPlannerOptimalCost_def, hS]
      have hterm : ∀ j : G, (c / 2) *
          (interceptDispatch bd (clearingPrice bd
            (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
            (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
            (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) +
          augDispatch (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
            (clearingPrice bd
              (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
              (fun _ : G ↦
                stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
            (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
            (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
            j) ^ 2 =
          (c / 2) * (totalDemand d / (Fintype.card G : ℝ)) ^ 2 := fun j ↦ by
        rw [hgr j, hgd j]
        have hadd : (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) /
            (Fintype.card G : ℝ) +
            (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) /
              (Fintype.card G : ℝ) = totalDemand d / (Fintype.card G : ℝ) := by ring
        rw [hadd]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hpay : aggregatePayment d (stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d)
        (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (augPrice (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
          (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
            (fun _ : G ↦
              stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
          (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
          (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)) =
        (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) *
          (1 + 1 / (br * c * ((Fintype.card G : ℝ) - 1) + 1) *
            ((∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) *
              (totalDemand d -
                ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) /
              (totalDemand d) ^ 2) +
            1 / (bd * c * ((Fintype.card G : ℝ) - 1)) *
              ((∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) ^ 2 /
                (totalDemand d) ^ 2) +
            1 / (br * c * ((Fintype.card G : ℝ) - 1)) *
              ((totalDemand d -
                ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) ^ 2 /
                (totalDemand d) ^ 2)) := by
      have hsum_pay : aggregatePayment d
          (stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d)
          (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
            (fun _ : G ↦
              stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
          (augPrice (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
            (clearingPrice bd
              (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
              (fun _ : G ↦
                stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
            (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
            (totalDemand d -
              ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)) =
          stdNashPriceDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
            stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
          stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
            stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
        rw [aggregatePayment_def]
        simp only [loadPayment_def, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        rw [hlamr, hlamd, hDd, ← totalDemand_def]
        have hpart := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
        have hsub : totalDemand d - stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L)
            (totalDemand d) = stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L)
            (totalDemand d) := by linarith
        rw [← hsub]
        ring
      rw [hsum_pay, hDr, hDd, hS]
      set u : ℝ := (Fintype.card G : ℝ) - 1
      set m : ℝ := (Fintype.card L : ℝ)
      have hu : 0 < u := hG1
      have hm : 0 < m := Nat.cast_pos.mpr hL
      have hG_eq : (Fintype.card G : ℝ) = u + 1 := by dsimp only [u]; ring
      have hG1_eq : (Fintype.card G : ℝ) - 1 = u := rfl
      have hL_eq : (Fintype.card L : ℝ) = m := rfl
      have hgm_eq : (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 = u + m := by
        dsimp only [u, m]; ring
      rw [stdNashPriceRT_def, stdNashPriceDA_def, stdNashTotalDA_def, stdNashTotalRT_def,
        stdNashDenom_def]
      rw [hgm_eq, hG1_eq, hL_eq, hG_eq]
      have hd2 : (totalDemand d) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
      have hden1 : br * c + (m + 1) / u ≠ 0 := by positivity
      have hden2 : br * c + 1 / u ≠ 0 := by positivity
      have hden3 : bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m) ≠ 0 := by
        positivity
      have hden4 : br * c * u + 1 ≠ 0 := by positivity
      field_simp
      ring
    refine ⟨hsc, ?_, hpay⟩
    have hclear_d : ∑ _ : G, interceptDispatch bd
        (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) =
        ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l := by
      rw [Finset.sum_congr rfl fun j _ ↦ hgd j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hclear_r : ∑ j : G, augDispatch (fun _ : G ↦ c) (fun _ : G ↦ interceptDispatch bd
        (clearingPrice bd (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
          (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))) br
        (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) j =
        ∑ l : L, (d l - stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) := by
      rw [sum_augDispatch _ (fun _ ↦ hc) hbr hG, Finset.sum_sub_distrib, totalDemand_def]
    rw [aggregateProfit_eq_aggregatePayment_sub_socialCost hclear_d hclear_r, hpay, hsc,
      socialPlannerOptimalCost_def]
    field_simp
    ring

/-- Equilibrium welfare metrics (`socialCost`, `aggregateProfit`, `aggregatePayment`) under a
real-time MPM policy: at the unique two-stage Nash equilibrium,
social cost and aggregate profit equal `socialPlannerOptimalCost c d` (ratio `1`), and aggregate
payment equals `2 * socialPlannerOptimalCost c d` (ratio `1`). -/
theorem rtMPM_nash_metrics [Nonempty G] {c : G → ℝ} (hc : ∀ j, 0 < c j)
    (d : L → ℝ) (bd : ℝ) :
    let beta_d : G → ℝ := fun _ ↦ bd * socialPlannerPrice c d
    let d_d : L → ℝ := fun _ ↦ 0
    let Dd := ∑ l : L, d_d l
    let lam_d := clearingPrice bd Dd beta_d
    let g_d : G → ℝ := fun j ↦ interceptDispatch bd lam_d (beta_d j)
    let g_r : G → ℝ := rtMPMDispatch c d g_d
    let lam_r := rtMPMPrice c d
    socialCost c (fun j ↦ g_d j + g_r j) = socialPlannerOptimalCost c d ∧
      aggregateProfit c g_d g_r lam_d lam_r = socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r = (totalDemand d) ^ 2 / invCostSum c := by
  dsimp only
  have hS : invCostSum c ≠ 0 := (invCostSum_pos hc).ne'
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : ∀ j : G, interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
      (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d) +
      rtMPMDispatch c d (fun _ : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
        (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d)) j =
      socialPlannerDispatch c d j := fun j ↦
    add_rtMPMDispatch c d (fun _ : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
      (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d)) j
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun j : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
        (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d) +
        rtMPMDispatch c d (fun _ : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
          (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d)) j) =
        socialPlannerDispatch c d := funext hg
    rw [hfun, socialCost_socialPlannerDispatch hc d]
  · have hsum_gd : ∑ _ : G, interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
        (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d) = 0 := by
      simp only [Finset.sum_const_zero]
      by_cases hbd0 : bd = 0
      · simp [interceptDispatch_def, hbd0]
      · rw [(@clearingPrice_iff G _ ‹Nonempty G› bd hbd0 0 _ _).mpr rfl]
    have hclear_d : ∑ _ : G, interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
        (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d) =
        ∑ _ : L, (0 : ℝ) := by
      rw [hsum_gd, Finset.sum_const_zero]
    have hclear_r : ∑ j : G, rtMPMDispatch c d (fun _ : G ↦ interceptDispatch bd
        (clearingPrice bd (∑ _ : L, (0 : ℝ)) (fun _ : G ↦ bd * socialPlannerPrice c d))
        (bd * socialPlannerPrice c d)) j = ∑ l : L, (d l - (0 : ℝ)) :=
      sum_rtMPMDispatch hc d _ hclear_d
    rw [aggregateProfit_eq_aggregatePayment_sub_socialCost hclear_d hclear_r]
    have hfun : (fun j : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
        (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d) +
        rtMPMDispatch c d (fun _ : G ↦ interceptDispatch bd (clearingPrice bd (∑ _ : L, (0 : ℝ))
          (fun _ : G ↦ bd * socialPlannerPrice c d)) (bd * socialPlannerPrice c d)) j) =
        socialPlannerDispatch c d := funext hg
    rw [hfun, socialCost_socialPlannerDispatch hc d, aggregatePayment_def]
    simp only [loadPayment_def, mul_zero, sub_zero, zero_add, ← Finset.mul_sum, ← totalDemand_def,
      rtMPMPrice_def, socialPlannerPrice_def, socialPlannerOptimalCost_def]
    ring
  · rw [aggregatePayment_def]
    simp only [loadPayment_def, mul_zero, sub_zero, zero_add, ← Finset.mul_sum, ← totalDemand_def,
      rtMPMPrice_def, socialPlannerPrice_def]
    ring

/-- Corollary 3 (`main.tex:638-640`): under DA-MPM with positive demand `totalDemand d ≠ 0`,
`br > 0`, `c_j > 0`, and `|G| > 1`, aggregate generator profit at Nash equilibrium is strictly
below the competitive equilibrium / social planner level, and total load payment is strictly below
the competitive equilibrium level. -/
theorem daMPM_profit_lt_ce [Nonempty L] {c : G → ℝ} (hc : ∀ j, 0 < c j) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) {d : L → ℝ} (hd : totalDemand d ≠ 0) :
    let (d_d, _Dd, _Dr, g_d, g_r, lam_d, lam_r) := daMPMNashOutcome br c d
    aggregateProfit c g_d g_r lam_d lam_r < socialPlannerOptimalCost c d ∧
      aggregatePayment d d_d lam_d lam_r < (totalDemand d) ^ 2 / invCostSum c ∧
      socialPlannerOptimalCost c d ≤ socialCost c (fun j ↦ g_d j + g_r j) := by
  dsimp only [daMPMNashOutcome]
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr hL
  have hS : 0 < invCostSum c := invCostSum_pos hc
  obtain ⟨hSCpos, hSClt⟩ := invAugCostSum_lt_invCostSum hbr hc hG
  have hDelta : 0 ≤ daMPMHeterogeneityDelta br c := daMPMHeterogeneityDelta_nonneg hbr hc hG
  have hd2 : 0 < (totalDemand d) ^ 2 := sq_pos_of_ne_zero hd
  have hopt : 0 < socialPlannerOptimalCost c d := by
    rw [socialPlannerOptimalCost_def]; positivity
  obtain ⟨hsc, hprof, hpay⟩ := daMPM_nash_metrics hc hbr hG d
  have hterm1 : 0 < (invAugCostSum br c / invCostSum c) *
      (2 * (Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2) := by positivity
  have hterm2 : 0 ≤ daMPMHeterogeneityDelta br c /
      (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2) := by positivity
  have hterm_pay : 0 < (invAugCostSum br c / invCostSum c) *
      ((Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hprof]
    have hlt1 : 1 - (invAugCostSum br c / invCostSum c) *
        (2 * (Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2) -
        daMPMHeterogeneityDelta br c / (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2) < 1 := by
      linarith
    calc
      socialPlannerOptimalCost c d * (1 - (invAugCostSum br c / invCostSum c) *
          (2 * (Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2) -
          daMPMHeterogeneityDelta br c / (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2))
        < socialPlannerOptimalCost c d * 1 := mul_lt_mul_of_pos_left hlt1 hopt
      _ = socialPlannerOptimalCost c d := mul_one _
  · rw [hpay]
    have hce_pos : 0 < (totalDemand d) ^ 2 / invCostSum c := by positivity
    have hlt1 : 1 - (invAugCostSum br c / invCostSum c) *
        ((Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2) < 1 := by linarith
    calc
      (totalDemand d) ^ 2 / invCostSum c * (1 - (invAugCostSum br c / invCostSum c) *
          ((Fintype.card L : ℝ) / ((Fintype.card L : ℝ) + 1) ^ 2))
        < (totalDemand d) ^ 2 / invCostSum c * 1 := mul_lt_mul_of_pos_left hlt1 hce_pos
      _ = (totalDemand d) ^ 2 / invCostSum c := mul_one _
  · rw [hsc]
    have hge1 : 1 ≤ 1 + daMPMHeterogeneityDelta br c /
        (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2) := by linarith
    calc
      socialPlannerOptimalCost c d = socialPlannerOptimalCost c d * 1 := (mul_one _).symm
      _ ≤ socialPlannerOptimalCost c d * (1 + daMPMHeterogeneityDelta br c /
            (invCostSum c * ((Fintype.card L : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hge1 hopt.le

/-- Corollary 4 (`main.tex:644-646`): assuming homogeneous generators (`∀ j, c j = c0` with
`c0 > 0`), the DA-MPM Nash equilibrium social cost equals the competitive equilibrium / social
planner optimal cost. -/
theorem daMPM_socialCost_homogeneous [Nonempty L] {c0 : ℝ} (hc0 : 0 < c0) {br : ℝ} (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let c : G → ℝ := fun _ ↦ c0
    let (_d_d, _Dd, _Dr, g_d, g_r, _lam_d, _lam_r) := daMPMNashOutcome br c d
    socialCost c (fun j ↦ g_d j + g_r j) = socialPlannerOptimalCost c d := by
  dsimp only [daMPMNashOutcome]
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hDelta0 : daMPMHeterogeneityDelta br (fun _ : G ↦ c0) = 0 :=
    (daMPMHeterogeneityDelta_eq_zero_iff hbr (fun _ ↦ hc0) hG).mpr fun _ _ ↦ rfl
  obtain ⟨hsc, -, -⟩ := daMPM_nash_metrics (fun _ : G ↦ hc0) hbr hG d
  rw [hsc, hDelta0, zero_div, add_zero, mul_one]

/-- In the standard market with homogeneous generators (`bd, br, c > 0`, `|G| > 1`,
`totalDemand d ≠ 0`), both aggregate generator profit and aggregate load payment at the symmetric
Nash equilibrium are strictly above competitive equilibrium levels (`main.tex:676-696`). -/
theorem std_profit_and_payment_gt_ce [Nonempty L] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br)
    (hc : 0 < c) (hG : 1 < Fintype.card G) {d : L → ℝ} (hd : totalDemand d ≠ 0) :
    let (d_d, _Dd, _Dr, g_d, g_r, lam_d, lam_r) := stdNashOutcome (G := G) bd br c d
    socialPlannerOptimalCost (fun _ : G ↦ c) d <
        aggregateProfit (fun _ : G ↦ c) g_d g_r lam_d lam_r ∧
      (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) <
        aggregatePayment d d_d lam_d lam_r := by
  dsimp only [stdNashOutcome]
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
  have hS : 0 < invCostSum (fun _ : G ↦ c) := invCostSum_pos fun _ ↦ hc
  have hopt : 0 < socialPlannerOptimalCost (fun _ : G ↦ c) d := by
    rw [socialPlannerOptimalCost_def]; exact div_pos (sq_pos_of_ne_zero hd) (by positivity)
  have hce : 0 < (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) :=
    div_pos (sq_pos_of_ne_zero hd) hS
  have hDd : ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) :=
    sum_stdNashLoadDA hbd hbr hc hG d
  have hDr : totalDemand d -
      ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [hDd]
    have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
    linarith
  have hDpos : 0 < stdNashDenom bd br c (Fintype.card G) (Fintype.card L) :=
    stdNashDenom_pos hbd hbr hc hG hL
  have hGL : (0 : ℝ) < (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.one_le_cast.mpr hL
    linarith
  have hDd_pos :
      0 < stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 := by
    rw [stdNashTotalDA_def]
    have h1 : 0 < bd * (br * c + ((Fintype.card L : ℝ) + 1) / ((Fintype.card G : ℝ) - 1)) := by
      positivity
    exact sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero h1.ne' hDpos.ne') hd)
  have hDr_pos :
      0 < stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 := by
    rw [stdNashTotalRT_def]
    have h1 : 0 < br * (br * c + 1 / ((Fintype.card G : ℝ) - 1)) *
        ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) := by positivity
    exact sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero h1.ne' hDpos.ne') hd)
  have hDdDr_nn : 0 ≤ stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
      stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [stdNashTotalDA_def, stdNashTotalRT_def]
    have h1 : 0 ≤ bd * (br * c + ((Fintype.card L : ℝ) + 1) / ((Fintype.card G : ℝ) - 1)) /
        stdNashDenom bd br c (Fintype.card G) (Fintype.card L) := by positivity
    have h2 : 0 ≤ br * (br * c + 1 / ((Fintype.card G : ℝ) - 1)) *
        ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) /
        stdNashDenom bd br c (Fintype.card G) (Fintype.card L) := by positivity
    have heq : (bd * (br * c + ((Fintype.card L : ℝ) + 1) / ((Fintype.card G : ℝ) - 1)) /
        stdNashDenom bd br c (Fintype.card G) (Fintype.card L) * totalDemand d) *
        (br * (br * c + 1 / ((Fintype.card G : ℝ) - 1)) *
          ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) /
          stdNashDenom bd br c (Fintype.card G) (Fintype.card L) * totalDemand d) =
        (bd * (br * c + ((Fintype.card L : ℝ) + 1) / ((Fintype.card G : ℝ) - 1)) /
          stdNashDenom bd br c (Fintype.card G) (Fintype.card L)) *
        (br * (br * c + 1 / ((Fintype.card G : ℝ) - 1)) *
          ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) /
          stdNashDenom bd br c (Fintype.card G) (Fintype.card L)) * (totalDemand d) ^ 2 := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  obtain ⟨-, hprof, hpay⟩ := std_nash_metrics hbd hbr hc hG d
  dsimp only [stdNashOutcome] at hprof hpay
  have hd2 : 0 < (totalDemand d) ^ 2 := sq_pos_of_ne_zero hd
  have hterm1 : 0 ≤ 1 / (br * c * ((Fintype.card G : ℝ) - 1) + 1) *
      ((stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
        stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
        (totalDemand d) ^ 2) := by positivity
  have hterm2 : 0 < 1 / (bd * c * ((Fintype.card G : ℝ) - 1)) *
      (stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
        (totalDemand d) ^ 2) := by positivity
  have hterm3 : 0 < 1 / (br * c * ((Fintype.card G : ℝ) - 1)) *
      (stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
        (totalDemand d) ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hprof, hDr, hDd]
    have hp1 : 0 ≤ 2 / (br * c * ((Fintype.card G : ℝ) - 1) + 1) *
        ((stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
          stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
          (totalDemand d) ^ 2) := by positivity
    have hp2 : 0 < 2 / (bd * c * ((Fintype.card G : ℝ) - 1)) *
        (stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
          (totalDemand d) ^ 2) := by positivity
    have hp3 : 0 < 2 / (br * c * ((Fintype.card G : ℝ) - 1)) *
        (stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
          (totalDemand d) ^ 2) := by positivity
    have hgt1 : 1 < 1 + 2 / (br * c * ((Fintype.card G : ℝ) - 1) + 1) *
        ((stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
          stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
          (totalDemand d) ^ 2) +
        2 / (bd * c * ((Fintype.card G : ℝ) - 1)) *
          (stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
            (totalDemand d) ^ 2) +
        2 / (br * c * ((Fintype.card G : ℝ) - 1)) *
          (stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
            (totalDemand d) ^ 2) := by linarith
    calc
      socialPlannerOptimalCost (fun _ : G ↦ c) d
        = socialPlannerOptimalCost (fun _ : G ↦ c) d * 1 := (mul_one _).symm
      _ < socialPlannerOptimalCost (fun _ : G ↦ c) d * _ := mul_lt_mul_of_pos_left hgt1 hopt
  · rw [hpay, hDr, hDd]
    have hgt1 : 1 < 1 + 1 / (br * c * ((Fintype.card G : ℝ) - 1) + 1) *
        ((stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) *
          stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
          (totalDemand d) ^ 2) +
        1 / (bd * c * ((Fintype.card G : ℝ) - 1)) *
          (stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
            (totalDemand d) ^ 2) +
        1 / (br * c * ((Fintype.card G : ℝ) - 1)) *
          (stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ^ 2 /
            (totalDemand d) ^ 2) := by linarith
    calc
      (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c)
        = (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) * 1 := (mul_one _).symm
      _ < (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) * _ := mul_lt_mul_of_pos_left hgt1 hce

/-- Normalized aggregate generator profit ratio in the homogeneous DA-MPM market
(`main.tex:688`):
$$1 - \frac{b^r c(|\mathcal{G}| - 1)}{1 + b^r c(|\mathcal{G}| - 1)}
  \frac{2|\mathcal{L}|}{(|\mathcal{L}|+1)^2}.$$ -/
noncomputable def daMPMProfitRatio (br c : ℝ) (cardG cardL : ℕ) : ℝ :=
  1 - (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
    (2 * (cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `daMPMProfitRatio`. -/
theorem daMPMProfitRatio_def (br c : ℝ) (cardG cardL : ℕ) :
    daMPMProfitRatio br c cardG cardL =
      1 - (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
        (2 * (cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2) := rfl

/-- Normalized aggregate load payment ratio in the homogeneous DA-MPM market:
$$1 - \frac{b^r c(|\mathcal{G}| - 1)}{1 + b^r c(|\mathcal{G}| - 1)}
  \frac{|\mathcal{L}|}{(|\mathcal{L}|+1)^2}.$$ -/
noncomputable def daMPMPaymentRatio (br c : ℝ) (cardG cardL : ℕ) : ℝ :=
  1 - (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
    ((cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `daMPMPaymentRatio`. -/
theorem daMPMPaymentRatio_def (br c : ℝ) (cardG cardL : ℕ) :
    daMPMPaymentRatio br c cardG cardL =
      1 - (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
        ((cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2) := rfl

/-- Consistency of `daMPMProfitRatio` and `daMPMPaymentRatio` with `daMPM_nash_metrics` in the
homogeneous case $c_j = c$. -/
theorem daMPM_ratios_homogeneous [Nonempty L] {c0 br : ℝ} (hc0 : 0 < c0) (hbr : 0 < br)
    (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let c : G → ℝ := fun _ ↦ c0
    let (d_d, _Dd, _Dr, g_d, g_r, lam_d, lam_r) := daMPMNashOutcome br c d
    aggregateProfit c g_d g_r lam_d lam_r =
        socialPlannerOptimalCost c d * daMPMProfitRatio br c0 (Fintype.card G) (Fintype.card L) ∧
      aggregatePayment d d_d lam_d lam_r =
        (totalDemand d) ^ 2 / invCostSum c *
          daMPMPaymentRatio br c0 (Fintype.card G) (Fintype.card L) := by
  dsimp only [daMPMNashOutcome]
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
  have hc0ne : c0 ≠ 0 := hc0.ne'
  have hden : 1 + br * c0 * ((Fintype.card G : ℝ) - 1) ≠ 0 := by positivity
  have hS : invCostSum (fun _ : G ↦ c0) = (Fintype.card G : ℝ) / c0 := by
    rw [invCostSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  have hSC : invAugCostSum br (fun _ : G ↦ c0) =
      (Fintype.card G : ℝ) / (1 / (br * ((Fintype.card G : ℝ) - 1)) + c0) := by
    simp only [invAugCostSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, augCost_def]
    exact (div_eq_mul_inv _ _).symm
  have hrho : invAugCostSum br (fun _ : G ↦ c0) / invCostSum (fun _ : G ↦ c0) =
      (br * c0 * ((Fintype.card G : ℝ) - 1)) / (1 + br * c0 * ((Fintype.card G : ℝ) - 1)) := by
    rw [hSC, hS]
    have hden2 : 1 / (br * ((Fintype.card G : ℝ) - 1)) + c0 ≠ 0 := by positivity
    field_simp
  have hDelta0 : daMPMHeterogeneityDelta br (fun _ : G ↦ c0) = 0 :=
    (daMPMHeterogeneityDelta_eq_zero_iff hbr (fun _ ↦ hc0) hG).mpr fun _ _ ↦ rfl
  obtain ⟨-, hprof, hpay⟩ := daMPM_nash_metrics (fun _ : G ↦ hc0) hbr hG d
  rw [hprof, hpay, hrho, hDelta0, zero_div, sub_zero, daMPMProfitRatio_def, daMPMPaymentRatio_def]
  exact ⟨rfl, rfl⟩

/-- Monotonicity of DA-MPM normalized ratios (`main.tex:686-691`, Figure 1(a)-(b)):
for any `br, c > 0`, both `daMPMProfitRatio` and `daMPMPaymentRatio` strictly increase with the
number of loads (`1 ≤ cardL₁ < cardL₂`) and strictly decrease with the number of generators
(`1 < cardG₁ < cardG₂`). -/
theorem daMPM_ratios_monotone {br c : ℝ} (hbr : 0 < br) (hc : 0 < c) :
    (∀ {cardG cardL₁ cardL₂ : ℕ}, 1 < cardG → 1 ≤ cardL₁ → cardL₁ < cardL₂ →
      daMPMProfitRatio br c cardG cardL₁ < daMPMProfitRatio br c cardG cardL₂ ∧
      daMPMPaymentRatio br c cardG cardL₁ < daMPMPaymentRatio br c cardG cardL₂) ∧
    (∀ {cardG₁ cardG₂ cardL : ℕ}, 1 < cardG₁ → cardG₁ < cardG₂ → 1 ≤ cardL →
      daMPMProfitRatio br c cardG₂ cardL < daMPMProfitRatio br c cardG₁ cardL ∧
      daMPMPaymentRatio br c cardG₂ cardL < daMPMPaymentRatio br c cardG₁ cardL) := by
  constructor
  · intro cardG cardL₁ cardL₂ hG hL₁ hL₁₂
    have hG1 : (0 : ℝ) < (cardG : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
    have hL₁_r : (1 : ℝ) ≤ (cardL₁ : ℝ) := Nat.one_le_cast.mpr hL₁
    have hL_lt : (cardL₁ : ℝ) < (cardL₂ : ℝ) := Nat.cast_lt.mpr hL₁₂
    have hfac : 0 < (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) := by
      positivity
    have hfrac : (cardL₂ : ℝ) / ((cardL₂ : ℝ) + 1) ^ 2 <
        (cardL₁ : ℝ) / ((cardL₁ : ℝ) + 1) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (cardL₁ : ℝ) * ((cardL₂ : ℝ) + 1) ^ 2 -
          (cardL₂ : ℝ) * ((cardL₁ : ℝ) + 1) ^ 2 =
          ((cardL₂ : ℝ) - (cardL₁ : ℝ)) * ((cardL₁ : ℝ) * (cardL₂ : ℝ) - 1) := by ring
      have hprod : 0 < ((cardL₂ : ℝ) - (cardL₁ : ℝ)) * ((cardL₁ : ℝ) * (cardL₂ : ℝ) - 1) := by
        have h1 : 0 < (cardL₂ : ℝ) - (cardL₁ : ℝ) := by linarith
        have h2 : 1 < (cardL₁ : ℝ) * (cardL₂ : ℝ) := by nlinarith
        exact mul_pos h1 (by linarith)
      linarith
    rw [daMPMProfitRatio_def, daMPMProfitRatio_def, daMPMPaymentRatio_def, daMPMPaymentRatio_def]
    have h2frac : 2 * (cardL₂ : ℝ) / ((cardL₂ : ℝ) + 1) ^ 2 <
        2 * (cardL₁ : ℝ) / ((cardL₁ : ℝ) + 1) ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have hmul1 : (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
        (2 * (cardL₂ : ℝ) / ((cardL₂ : ℝ) + 1) ^ 2) <
        (br * c * ((cardG : ℝ) - 1)) / (1 + br * c * ((cardG : ℝ) - 1)) *
        (2 * (cardL₁ : ℝ) / ((cardL₁ : ℝ) + 1) ^ 2) :=
      mul_lt_mul_of_pos_left h2frac hfac
    have hmul2 := mul_lt_mul_of_pos_left hfrac hfac
    constructor <;> linarith
  · intro cardG₁ cardG₂ cardL hG₁ hG₁₂ hL
    have hG₁_pos : (0 : ℝ) < (cardG₁ : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG₁)
    have hG_lt : (cardG₁ : ℝ) < (cardG₂ : ℝ) := Nat.cast_lt.mpr hG₁₂
    have hG₂_pos : (0 : ℝ) < (cardG₂ : ℝ) - 1 := by linarith
    have hLpos : (0 : ℝ) < (cardL : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_lt : (br * c * ((cardG₁ : ℝ) - 1)) / (1 + br * c * ((cardG₁ : ℝ) - 1)) <
        (br * c * ((cardG₂ : ℝ) - 1)) / (1 + br * c * ((cardG₂ : ℝ) - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hbr hc]
    have hq1 : 0 < 2 * (cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2 := by positivity
    have hq2 : 0 < (cardL : ℝ) / ((cardL : ℝ) + 1) ^ 2 := by positivity
    rw [daMPMProfitRatio_def, daMPMProfitRatio_def, daMPMPaymentRatio_def, daMPMPaymentRatio_def]
    have hmul1 := mul_lt_mul_of_pos_right hfac_lt hq1
    have hmul2 := mul_lt_mul_of_pos_right hfac_lt hq2
    exact ⟨by linarith, by linarith⟩

/-- Normalized aggregate profit ratio in the standard homogeneous market (`Table 2`, row 2):
$\pi_{\mathrm{NE}} / \pi_{\mathrm{CE}}$ expressed solely in terms of $b^d, b^r, c, |\mathcal{G}|,
|\mathcal{L}|$. -/
noncomputable def stdProfitRatio (bd br c : ℝ) (cardG cardL : ℕ) : ℝ :=
  let den := stdNashDenom bd br c cardG cardL
  let Dd := bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) / den
  let Dr := br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) / den
  let G1 : ℝ := (cardG : ℝ) - 1
  1 + 2 / (br * c * G1 + 1) * (Dd * Dr) + 2 / (bd * c * G1) * Dd ^ 2 +
    2 / (br * c * G1) * Dr ^ 2

/-- Definitional unfolding of `stdProfitRatio`. -/
theorem stdProfitRatio_def (bd br c : ℝ) (cardG cardL : ℕ) :
    stdProfitRatio bd br c cardG cardL =
      let den := stdNashDenom bd br c cardG cardL
      let Dd := bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) / den
      let Dr := br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) / den
      let G1 : ℝ := (cardG : ℝ) - 1
      1 + 2 / (br * c * G1 + 1) * (Dd * Dr) + 2 / (bd * c * G1) * Dd ^ 2 +
        2 / (br * c * G1) * Dr ^ 2 := rfl

/-- Normalized aggregate load payment ratio in the standard homogeneous market
(`Table 2`, row 2). -/
noncomputable def stdPaymentRatio (bd br c : ℝ) (cardG cardL : ℕ) : ℝ :=
  let den := stdNashDenom bd br c cardG cardL
  let Dd := bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) / den
  let Dr := br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) / den
  let G1 : ℝ := (cardG : ℝ) - 1
  1 + 1 / (br * c * G1 + 1) * (Dd * Dr) + 1 / (bd * c * G1) * Dd ^ 2 +
    1 / (br * c * G1) * Dr ^ 2

/-- Definitional unfolding of `stdPaymentRatio`. -/
theorem stdPaymentRatio_def (bd br c : ℝ) (cardG cardL : ℕ) :
    stdPaymentRatio bd br c cardG cardL =
      let den := stdNashDenom bd br c cardG cardL
      let Dd := bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) / den
      let Dr := br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) / den
      let G1 : ℝ := (cardG : ℝ) - 1
      1 + 1 / (br * c * G1 + 1) * (Dd * Dr) + 1 / (bd * c * G1) * Dd ^ 2 +
        1 / (br * c * G1) * Dr ^ 2 := rfl

/-- Consistency of `stdProfitRatio` and `stdPaymentRatio` with `std_nash_metrics`. -/
theorem std_ratios_eq_metrics [Nonempty L] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let (d_d, _Dd, _Dr, g_d, g_r, lam_d, lam_r) := stdNashOutcome (G := G) bd br c d
    aggregateProfit (fun _ : G ↦ c) g_d g_r lam_d lam_r =
        socialPlannerOptimalCost (fun _ : G ↦ c) d *
          stdProfitRatio bd br c (Fintype.card G) (Fintype.card L) ∧
      aggregatePayment d d_d lam_d lam_r =
        (totalDemand d) ^ 2 / invCostSum (fun _ : G ↦ c) *
          stdPaymentRatio bd br c (Fintype.card G) (Fintype.card L) := by
  dsimp only [stdNashOutcome]
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hDd := sum_stdNashLoadDA hbd hbr hc hG d
  have hDr : totalDemand d -
      ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [hDd]
    have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
    linarith
  obtain ⟨-, hprof, hpay⟩ := std_nash_metrics hbd hbr hc hG d
  dsimp only [stdNashOutcome] at hprof hpay
  by_cases hd0 : totalDemand d = 0
  · rw [hprof, hpay, socialPlannerOptimalCost_def, hd0]
    simp
  · have hDne : stdNashDenom bd br c (Fintype.card G) (Fintype.card L) ≠ 0 :=
      (stdNashDenom_pos hbd hbr hc hG hL).ne'
    have hd2 : (totalDemand d) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
    have hG1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
    have hG1ne : (Fintype.card G : ℝ) - 1 ≠ 0 := hG1.ne'
    have hden1 : br * c * ((Fintype.card G : ℝ) - 1) + 1 ≠ 0 := by positivity
    have hden2 : bd * c * ((Fintype.card G : ℝ) - 1) ≠ 0 := by positivity
    have hden3 : br * c * ((Fintype.card G : ℝ) - 1) ≠ 0 := by positivity
    rw [hprof, hpay]
    rw [hDr, hDd, stdNashTotalDA_def, stdNashTotalRT_def, stdProfitRatio_def, stdPaymentRatio_def]
    constructor <;> · congr 1; field_simp

/-- Exact closed form of the normalized payment and profit ratios in the standard homogeneous
market under $b^d = b^r = 1/c$ (`main.tex:686, 692`, Figure 1(c)-(d)):
setting $G = |\mathcal{G}|$ and $L = |\mathcal{L}|$,
$$\frac{\rho_{\mathrm{NE}}}{\rho_{\mathrm{CE}}} =
  1 + \frac{(G+L)^2 + (G-1)(G+L)(G+L-1) + G^2(G+L-1)^2}{(G-1)\bigl(G^2 + (G+1)L\bigr)^2},$$
and $\frac{\pi_{\mathrm{NE}}}{\pi_{\mathrm{CE}}} = 1 + 2\left(\frac{\rho_{\mathrm{NE}}}
{\rho_{\mathrm{CE}}} - 1\right)$. -/
theorem std_ratios_unit_slope_closed_form {c : ℝ} (hc : 0 < c) {cardG cardL : ℕ}
    (hG : 1 < cardG) (hL : 0 < cardL) :
    let G : ℝ := (cardG : ℝ)
    let L : ℝ := (cardL : ℝ)
    let excess :=
      ((G + L) ^ 2 + (G - 1) * (G + L) * (G + L - 1) + G ^ 2 * (G + L - 1) ^ 2) /
        ((G - 1) * (G ^ 2 + (G + 1) * L) ^ 2)
    stdPaymentRatio (1 / c) (1 / c) c cardG cardL = 1 + excess ∧
      stdProfitRatio (1 / c) (1 / c) c cardG cardL = 1 + 2 * excess := by
  dsimp only
  have hcne : c ≠ 0 := hc.ne'
  have hG1 : (0 : ℝ) < (cardG : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hG)
  have hLpos : (0 : ℝ) < (cardL : ℝ) := Nat.cast_pos.mpr hL
  have hGL : (0 : ℝ) < (cardG : ℝ) + (cardL : ℝ) - 1 := by linarith
  have hGpos : (0 : ℝ) < (cardG : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : stdNashDenom (1 / c) (1 / c) c cardG cardL =
      ((cardG : ℝ) ^ 2 + ((cardG : ℝ) + 1) * (cardL : ℝ)) /
        (c * ((cardG : ℝ) - 1)) := by
    rw [stdNashDenom_def]
    field_simp
    ring
  rw [stdPaymentRatio_def, stdProfitRatio_def, hD]
  have hden : (cardG : ℝ) ^ 2 + ((cardG : ℝ) + 1) * (cardL : ℝ) ≠ 0 := by positivity
  constructor
  · field_simp; ring
  · field_simp; ring

private lemma std_unit_excess_L_step {G L : ℕ} (hG : 1 < G) (hL : 0 < L) :
    let ex (Gv Lv : ℝ) : ℝ :=
      ((Gv + Lv) ^ 2 + (Gv - 1) * (Gv + Lv) * (Gv + Lv - 1) + Gv ^ 2 * (Gv + Lv - 1) ^ 2) /
        ((Gv - 1) * (Gv ^ 2 + (Gv + 1) * Lv) ^ 2)
    ex (G : ℝ) (L : ℝ) < ex (G : ℝ) ((L : ℝ) + 1) := by
  dsimp only
  set g : ℝ := (G : ℝ) - 2
  set l : ℝ := (L : ℝ) - 1
  have hg : 0 ≤ g := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  have hl : 0 ≤ l := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hG1 : 0 < (G : ℝ) - 1 := by linarith
  have hden1 : 0 < ((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * (L : ℝ)) ^ 2 := by
    have : (0 : ℝ) < (G : ℝ) := by linarith
    have : (0 : ℝ) < (L : ℝ) := by linarith
    positivity
  have hden2 : 0 < ((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * ((L : ℝ) + 1)) ^ 2 := by
    have : (0 : ℝ) < (G : ℝ) := by linarith
    have : (0 : ℝ) < (L : ℝ) + 1 := by linarith
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos_poly : 0 < ((G : ℝ) - 1) * (36 + 39 * l + 9 * l ^ 2 +
      g * (123 + 91 * l + 15 * l ^ 2) + g ^ 2 * (124 + 65 * l + 7 * l ^ 2) +
      g ^ 3 * (56 + 19 * l + l ^ 2) + g ^ 4 * (12 + 2 * l) + g ^ 5) := by
    have hsum : 0 < 36 + 39 * l + 9 * l ^ 2 +
        g * (123 + 91 * l + 15 * l ^ 2) + g ^ 2 * (124 + 65 * l + 7 * l ^ 2) +
        g ^ 3 * (56 + 19 * l + l ^ 2) + g ^ 4 * (12 + 2 * l) + g ^ 5 := by positivity
    exact mul_pos hG1 hsum
  have hid :
      ((((G : ℝ) + ((L : ℝ) + 1)) ^ 2 + ((G : ℝ) - 1) * ((G : ℝ) + ((L : ℝ) + 1)) *
          ((G : ℝ) + ((L : ℝ) + 1) - 1) + (G : ℝ) ^ 2 * ((G : ℝ) + ((L : ℝ) + 1) - 1) ^ 2) *
          (((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * (L : ℝ)) ^ 2) -
        (((G : ℝ) + (L : ℝ)) ^ 2 + ((G : ℝ) - 1) * ((G : ℝ) + (L : ℝ)) *
          ((G : ℝ) + (L : ℝ) - 1) + (G : ℝ) ^ 2 * ((G : ℝ) + (L : ℝ) - 1) ^ 2) *
          (((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * ((L : ℝ) + 1)) ^ 2)) =
      ((G : ℝ) - 1) * (36 + 39 * l + 9 * l ^ 2 +
        g * (123 + 91 * l + 15 * l ^ 2) + g ^ 2 * (124 + 65 * l + 7 * l ^ 2) +
        g ^ 3 * (56 + 19 * l + l ^ 2) + g ^ 4 * (12 + 2 * l) + g ^ 5) := by
    dsimp only [g, l]; ring
  linarith

private lemma std_unit_excess_G_step {G L : ℕ} (hG : 1 < G) (hL : 0 < L) :
    let ex (Gv Lv : ℝ) : ℝ :=
      ((Gv + Lv) ^ 2 + (Gv - 1) * (Gv + Lv) * (Gv + Lv - 1) + Gv ^ 2 * (Gv + Lv - 1) ^ 2) /
        ((Gv - 1) * (Gv ^ 2 + (Gv + 1) * Lv) ^ 2)
    ex ((G : ℝ) + 1) (L : ℝ) < ex (G : ℝ) (L : ℝ) := by
  dsimp only
  set g : ℝ := (G : ℝ) - 2
  set l : ℝ := (L : ℝ) - 1
  have hg : 0 ≤ g := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  have hl : 0 ≤ l := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hden1 :
      0 < (((G : ℝ) + 1) - 1) * (((G : ℝ) + 1) ^ 2 + (((G : ℝ) + 1) + 1) * (L : ℝ)) ^ 2 := by
    have hG1' : (0 : ℝ) < ((G : ℝ) + 1) - 1 := by linarith
    have : (0 : ℝ) < (G : ℝ) := by linarith
    have : (0 : ℝ) < (L : ℝ) := by linarith
    positivity
  have hden2 : 0 < ((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * (L : ℝ)) ^ 2 := by
    have : (0 : ℝ) < (G : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (G : ℝ) := by linarith
    have : (0 : ℝ) < (L : ℝ) := by linarith
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos_poly : 0 < (4549 + 6768 * l + 3767 * l ^ 2 + 924 * l ^ 3 + 84 * l ^ 4 +
      g * (11728 + 15348 * l + 7334 * l ^ 2 + 1499 * l ^ 3 + 109 * l ^ 4) +
      g ^ 2 * (13664 + 15374 * l + 6118 * l ^ 2 + 997 * l ^ 3 + 54 * l ^ 4) +
      g ^ 3 * (9366 + 8782 * l + 2786 * l ^ 2 + 338 * l ^ 3 + 12 * l ^ 4) +
      g ^ 4 * (4109 + 3072 * l + 726 * l ^ 2 + 58 * l ^ 3 + l ^ 4) +
      g ^ 5 * (1174 + 654 * l + 102 * l ^ 2 + 4 * l ^ 3) +
      g ^ 6 * (212 + 78 * l + 6 * l ^ 2) +
      g ^ 7 * (22 + 4 * l) + g ^ 8) := by positivity
  have hid :
      ((((G : ℝ) + (L : ℝ)) ^ 2 + ((G : ℝ) - 1) * ((G : ℝ) + (L : ℝ)) *
          ((G : ℝ) + (L : ℝ) - 1) + (G : ℝ) ^ 2 * ((G : ℝ) + (L : ℝ) - 1) ^ 2) *
          ((((G : ℝ) + 1) - 1) * (((G : ℝ) + 1) ^ 2 + (((G : ℝ) + 1) + 1) * (L : ℝ)) ^ 2) -
        ((((G : ℝ) + 1) + (L : ℝ)) ^ 2 + (((G : ℝ) + 1) - 1) * (((G : ℝ) + 1) + (L : ℝ)) *
          (((G : ℝ) + 1) + (L : ℝ) - 1) + ((G : ℝ) + 1) ^ 2 * (((G : ℝ) + 1) + (L : ℝ) - 1) ^ 2) *
          (((G : ℝ) - 1) * ((G : ℝ) ^ 2 + ((G : ℝ) + 1) * (L : ℝ)) ^ 2)) =
      4549 + 6768 * l + 3767 * l ^ 2 + 924 * l ^ 3 + 84 * l ^ 4 +
        g * (11728 + 15348 * l + 7334 * l ^ 2 + 1499 * l ^ 3 + 109 * l ^ 4) +
        g ^ 2 * (13664 + 15374 * l + 6118 * l ^ 2 + 997 * l ^ 3 + 54 * l ^ 4) +
        g ^ 3 * (9366 + 8782 * l + 2786 * l ^ 2 + 338 * l ^ 3 + 12 * l ^ 4) +
        g ^ 4 * (4109 + 3072 * l + 726 * l ^ 2 + 58 * l ^ 3 + l ^ 4) +
        g ^ 5 * (1174 + 654 * l + 102 * l ^ 2 + 4 * l ^ 3) +
        g ^ 6 * (212 + 78 * l + 6 * l ^ 2) +
        g ^ 7 * (22 + 4 * l) + g ^ 8 := by
    dsimp only [g, l]; ring
  linarith

/-- Monotonicity of normalized profit and payment ratios in the standard homogeneous market under
$b^d = b^r = 1/c$ (`main.tex:692`, Figure 1(c)-(d)): both ratios strictly increase in the number of
loads $|\mathcal{L}|$ (`1 ≤ cardL₁ < cardL₂`) and strictly decrease in the number of generators
$|\mathcal{G}|$ (`1 < cardG₁ < cardG₂`). -/
theorem std_ratios_unit_slope_monotone {c : ℝ} (hc : 0 < c) :
    (∀ {cardG cardL₁ cardL₂ : ℕ}, 1 < cardG → 1 ≤ cardL₁ → cardL₁ < cardL₂ →
      stdPaymentRatio (1 / c) (1 / c) c cardG cardL₁ <
        stdPaymentRatio (1 / c) (1 / c) c cardG cardL₂ ∧
      stdProfitRatio (1 / c) (1 / c) c cardG cardL₁ <
        stdProfitRatio (1 / c) (1 / c) c cardG cardL₂) ∧
    (∀ {cardG₁ cardG₂ cardL : ℕ}, 1 < cardG₁ → cardG₁ < cardG₂ → 1 ≤ cardL →
      stdPaymentRatio (1 / c) (1 / c) c cardG₂ cardL <
        stdPaymentRatio (1 / c) (1 / c) c cardG₁ cardL ∧
      stdProfitRatio (1 / c) (1 / c) c cardG₂ cardL <
        stdProfitRatio (1 / c) (1 / c) c cardG₁ cardL) := by
  let ex : ℝ → ℝ → ℝ := fun Gv Lv ↦
    ((Gv + Lv) ^ 2 + (Gv - 1) * (Gv + Lv) * (Gv + Lv - 1) + Gv ^ 2 * (Gv + Lv - 1) ^ 2) /
      ((Gv - 1) * (Gv ^ 2 + (Gv + 1) * Lv) ^ 2)
  have hex_L : ∀ {cardG cardL₁ cardL₂ : ℕ}, 1 < cardG → 1 ≤ cardL₁ → cardL₁ < cardL₂ →
      ex (cardG : ℝ) (cardL₁ : ℝ) < ex (cardG : ℝ) (cardL₂ : ℝ) := by
    intro cardG cardL₁ cardL₂ hG hL₁ hL₁₂
    induction cardL₂ with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL₁₂) with hlt | rfl
      · have hk1 : 1 ≤ k := by omega
        have hstep := std_unit_excess_L_step hG (by omega : 0 < k)
        dsimp only at hstep
        have heq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [heq]
        exact (ih hlt).trans hstep
      · have hstep := std_unit_excess_L_step hG hL₁
        dsimp only at hstep
        have heq : ((cardL₁ + 1 : ℕ) : ℝ) = (cardL₁ : ℝ) + 1 := by push_cast; ring
        rw [heq]
        exact hstep
  have hex_G : ∀ {cardG₁ cardG₂ cardL : ℕ}, 1 < cardG₁ → cardG₁ < cardG₂ → 1 ≤ cardL →
      ex (cardG₂ : ℝ) (cardL : ℝ) < ex (cardG₁ : ℝ) (cardL : ℝ) := by
    intro cardG₁ cardG₂ cardL hG₁ hG₁₂ hL
    induction cardG₂ with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hG₁₂) with hlt | rfl
      · have hk1 : 1 < k := by omega
        have hstep := std_unit_excess_G_step hk1 hL
        dsimp only at hstep
        have heq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [heq]
        exact hstep.trans (ih hlt)
      · have hstep := std_unit_excess_G_step hG₁ hL
        dsimp only at hstep
        have heq : ((cardG₁ + 1 : ℕ) : ℝ) = (cardG₁ : ℝ) + 1 := by push_cast; ring
        rw [heq]
        exact hstep
  constructor
  · intro cardG cardL₁ cardL₂ hG hL₁ hL₁₂
    obtain ⟨hp1, hf1⟩ := std_ratios_unit_slope_closed_form hc hG hL₁
    obtain ⟨hp2, hf2⟩ := std_ratios_unit_slope_closed_form hc hG (by omega : 0 < cardL₂)
    have hlt := hex_L hG hL₁ hL₁₂
    dsimp only [ex] at hp1 hf1 hp2 hf2 hlt
    rw [hp1, hp2, hf1, hf2]
    exact ⟨by linarith, by linarith⟩
  · intro cardG₁ cardG₂ cardL hG₁ hG₁₂ hL
    obtain ⟨hp1, hf1⟩ := std_ratios_unit_slope_closed_form hc hG₁ hL
    obtain ⟨hp2, hf2⟩ := std_ratios_unit_slope_closed_form hc (by omega : 1 < cardG₂) hL
    have hlt := hex_G hG₁ hG₁₂ hL
    dsimp only [ex] at hp1 hf1 hp2 hf2 hlt
    rw [hp1, hp2, hf1, hf2]
    exact ⟨by linarith, by linarith⟩

end MarketAnalysis

end Papers.arxiv_2308_05570
