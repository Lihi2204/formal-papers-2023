module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte van Hezewijk, Nico Dellaert, Willem
   van Jaarsveld, "On non-negative auto-correlated integer demand processes", arXiv:2312.11273
   (v1), https://arxiv.org/abs/2312.11273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2312_11273.SES
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

/-!
# Inventory Control Dynamics, Lead-Time Variance Inflation, and Empirical Base-Stock Policy

Formalizes the periodic-review backorder inventory control model, order-up-to base-stock policy,
pathwise and probabilistic in-stock and fill-rate service metrics, Graves' lead-time demand
variance inflation under simple exponential smoothing (SES) via standard normal quantiles, and the
empirical quantile base-stock rule on `L`-period lead-time demand scenarios from van Hezewijk,
Dellaert, and van Jaarsveld (2023), *On non-negative auto-correlated integer demand processes*
(`arXiv:2312.11273v1`), proved completely under standard Lean axioms.

## Main declarations

- **Inventory transition dynamics and period costs**:
  `Papers.arxiv_2312_11273.netInventory`, `Papers.arxiv_2312_11273.endingInventory`,
  `Papers.arxiv_2312_11273.endingBackorders`,
  `Papers.arxiv_2312_11273.endingInventory_sub_endingBackorders`,
  `Papers.arxiv_2312_11273.endingInventory_mul_endingBackorders`,
  `Papers.arxiv_2312_11273.inventory_transition_eq`,
  `Papers.arxiv_2312_11273.satisfiedDemand`, `Papers.arxiv_2312_11273.coe_satisfiedDemand`,
  `Papers.arxiv_2312_11273.periodCost`, `Papers.arxiv_2312_11273.periodCost_nonneg`.
- **Inventory position, base-stock ordering, and service levels**:
  `Papers.arxiv_2312_11273.inventoryPosition`, `Papers.arxiv_2312_11273.baseStockOrder`,
  `Papers.arxiv_2312_11273.inventoryPosition_add_baseStockOrder`,
  `Papers.arxiv_2312_11273.netInventory_add_eq_inventoryPosition_sub_sum`,
  `Papers.arxiv_2312_11273.periodAvailableSupply`,
  `Papers.arxiv_2312_11273.netInventory_zero_nonneg_iff`,
  `Papers.arxiv_2312_11273.netInventory_succ_nonneg_iff`,
  `Papers.arxiv_2312_11273.netInventory_nonneg_iff`,
  `Papers.arxiv_2312_11273.inStockRate`, `Papers.arxiv_2312_11273.inStockProb`,
  `Papers.arxiv_2312_11273.integral_inStockRate_eq_inStockProb`,
  `Papers.arxiv_2312_11273.periodSatisfiedDemand`, `Papers.arxiv_2312_11273.fillRate`,
  `Papers.arxiv_2312_11273.fillRate_nonneg`, `Papers.arxiv_2312_11273.fillRate_le_one`,
  `Papers.arxiv_2312_11273.raw_fillRate_sum_gt_one`,
  `Papers.arxiv_2312_11273.newsvendorCriticalFractile`,
  `Papers.arxiv_2312_11273.newsvendorCriticalFractile_mem_Ioo`.
- **Lead-time demand moments, standard normal quantiles, and Graves' variance correction**:
  `Papers.arxiv_2312_11273.leadTimeDemand`, `Papers.arxiv_2312_11273.gravesInflationFactor`,
  `Papers.arxiv_2312_11273.sum_one_add_mul_sq_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_leadTimeDemand`,
  `Papers.arxiv_2312_11273.IsSESConsistent.variance_leadTimeDemand`,
  `Papers.arxiv_2312_11273.IsSESConsistent.variance_leadTimeDemand_zero`,
  `Papers.arxiv_2312_11273.IsSESConsistent.variance_leadTimeDemand_sub_sesMean`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_leadTimeDemand_sub_sesMean_sq`,
  `Papers.arxiv_2312_11273.stdNormalQuantile_newsvendorCriticalFractile_pos`,
  `Papers.arxiv_2312_11273.stationaryBaseStock`, `Papers.arxiv_2312_11273.gravesBaseStock`,
  `Papers.arxiv_2312_11273.gravesInflationFactor_ge_one`,
  `Papers.arxiv_2312_11273.stationaryBaseStock_le_gravesBaseStock`,
  `Papers.arxiv_2312_11273.stationaryBaseStock_lt_gravesBaseStock_criticalFractile`.
- **Empirical lead-time demand quantile base-stock rule**:
  `Papers.arxiv_2312_11273.quantile_empiricalMeasureOfFintype_mem_image`,
  `Papers.arxiv_2312_11273.target_le_empiricalCdfOfFintype_quantile`,
  `Papers.arxiv_2312_11273.quantile_empiricalMeasureOfFintype_le_iff`,
  `Papers.arxiv_2312_11273.empiricalBaseStock`,
  `Papers.arxiv_2312_11273.target_le_empiricalCdf_empiricalBaseStock`,
  `Papers.arxiv_2312_11273.empiricalBaseStock_le_iff`,
  `Papers.arxiv_2312_11273.exists_scenario_empiricalBaseStock_eq`,
  `Papers.arxiv_2312_11273.criticalFractile_le_empiricalCdf_empiricalBaseStock`.

## Source correspondence

- `input/4-ProblemDescriptionInventory.tex` and
  `input/Table-ModelNotationInventory.tex`:
  - Section 4:
    `\eqref{eq:transition-function}`, `\eqref{eq:satisfied-demand}`, `\eqref{eq:period-costs}`.
  - Section 4.1: `\eqref{eq:inventory-position}` (modeled via
    the pre-order `l`-period pipeline `inventoryPosition`, related to the `L = l + 1` post-order
    sum via `inventoryPosition_succ` and `inventoryPosition_add_baseStockOrder`),
    `\eqref{eq:in-stock-probability}` (`inStockProb` and its pathwise expectation identity
    `integral_inStockRate_eq_inStockProb`), `\eqref{eq:fill-rate}`,
    `\eqref{eq:basestock-level-graves}` (`stationaryBaseStock` and `gravesBaseStock` via
    `ProbabilityTheory.stdNormalQuantile`), and `\eqref{eq:basestock-level-empirical}`
    (`empiricalBaseStock` via `TauCeti.Probability.empiricalMeasureOfFintype`,
    `ProbabilityTheory.empiricalCdfOfFintype`, and `MeasureTheory.Measure.quantile` over `L`-period
    `leadTimeDemand` scenarios).
  - Section 4.2:
    newsvendor target fractile `P_1^* = p / (p + h)`.

## Formalization Notes

- In `\eqref{eq:satisfied-demand}` (`input/4-ProblemDescriptionInventory.tex`), the raw expression
  `min(I_{t-1} - b_{t-1} + q_t, d_t)` is strictly negative whenever existing backorders exceed
  available supply `b_{t-1} > I_{t-1} + q_t` (`raw_satisfiedDemand_neg_of_backorders_gt`), whereas
  Table 1 specifies `d_t^s ∈ ℕ` and the prose states that
  backorders are fulfilled first followed by current demand. Fulfilling backorders first yields
  `satisfiedDemand I_prev b_prev q_t d_t`, whose integer cast equals
  `max 0 (min (I_prev - b_prev + q_t) d_t)` (`coe_satisfiedDemand`).
- In `\eqref{eq:fill-rate}` (`input/4-ProblemDescriptionInventory.tex`), the unnormalized sum of
  period ratios `\sum_{t \in T} d_t^s / d_t` exceeds `1` on multi-period trajectories with strictly
  positive demand (`raw_fillRate_sum_gt_one`) and is undefined when `d_t = 0`, whereas the
  accompanying text defines fill rate as the proportion of cumulative demand met from stock
  (`fillRate`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2312_11273

public section

/-! ### Inventory transition dynamics and period costs -/

/-- Net inventory trajectory `I_t - b_t ∈ ℤ` starting from initial inventory `I₀` and initial
backorders `b₀`, with replenishment arrivals `q` and realized demands `d`. -/
def netInventory (I₀ b₀ : ℤ) (q d : ℕ → ℕ) : ℕ → ℤ
  | 0 => I₀ - b₀ + q 0 - d 0
  | t + 1 => netInventory I₀ b₀ q d t + q (t + 1) - d (t + 1)

/-- Definitional unfolding of `netInventory` as a primitive recursion on `ℕ`. -/
theorem netInventory_def (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    netInventory I₀ b₀ q d =
      Nat.rec (I₀ - b₀ + q 0 - d 0) (fun t acc ↦ acc + q (t + 1) - d (t + 1)) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp [netInventory, ih]

/-- Period-`0` net inventory after arrival `q 0` and demand `d 0`. -/
@[simp]
theorem netInventory_zero (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    netInventory I₀ b₀ q d 0 = I₀ - b₀ + q 0 - d 0 := by rfl

/-- One-step recurrence for `netInventory`. -/
@[simp]
theorem netInventory_succ (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    netInventory I₀ b₀ q d (t + 1) = netInventory I₀ b₀ q d t + q (t + 1) - d (t + 1) := by rfl

/-- Cumulative flow representation of `netInventory` up to period `t`. -/
theorem netInventory_eq_sum (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    netInventory I₀ b₀ q d t =
      I₀ - b₀ + ∑ s ∈ Finset.range (t + 1), ((q s : ℤ) - (d s : ℤ)) := by
  induction t with
  | zero => simp; ring
  | succ t ih =>
    rw [Finset.sum_range_succ _ (t + 1), netInventory_succ, ih]
    ring

/-- Ending on-hand inventory `I_t ∈ ℕ` at the end of period `t`. -/
def endingInventory (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) : ℕ :=
  (netInventory I₀ b₀ q d t).toNat

/-- Definitional unfolding of `endingInventory`. -/
theorem endingInventory_def (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    endingInventory I₀ b₀ q d = fun t ↦ (netInventory I₀ b₀ q d t).toNat := by rfl

/-- Evaluation formula for `endingInventory`. -/
@[simp, grind =]
theorem endingInventory_apply (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    endingInventory I₀ b₀ q d t = (netInventory I₀ b₀ q d t).toNat := by rfl

/-- Ending backorders `b_t ∈ ℕ` at the end of period `t`. -/
def endingBackorders (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) : ℕ :=
  (-netInventory I₀ b₀ q d t).toNat

/-- Definitional unfolding of `endingBackorders`. -/
theorem endingBackorders_def (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    endingBackorders I₀ b₀ q d = fun t ↦ (-netInventory I₀ b₀ q d t).toNat := by rfl

/-- Evaluation formula for `endingBackorders`. -/
@[simp, grind =]
theorem endingBackorders_apply (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    endingBackorders I₀ b₀ q d t = (-netInventory I₀ b₀ q d t).toNat := by rfl

/-- Decomposition of net inventory into ending on-hand inventory minus ending backorders. -/
theorem endingInventory_sub_endingBackorders (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    (endingInventory I₀ b₀ q d t : ℤ) - endingBackorders I₀ b₀ q d t =
      netInventory I₀ b₀ q d t := by
  simp only [endingInventory_apply, endingBackorders_apply]
  omega

/-- Complementarity of ending on-hand inventory and ending backorders. -/
theorem endingInventory_mul_endingBackorders (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    endingInventory I₀ b₀ q d t * endingBackorders I₀ b₀ q d t = 0 := by
  simp only [endingInventory_apply, endingBackorders_apply]
  rcases le_total (netInventory I₀ b₀ q d t) 0 with hle | hle
  · rw [Int.toNat_of_nonpos hle, zero_mul]
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr hle), mul_zero]

/-- Initial-period inventory balance equation relating `(I₀, b₀)` to period-`0` ending state. -/
theorem inventory_transition_zero (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    I₀ - b₀ + q 0 = d 0 + endingInventory I₀ b₀ q d 0 - endingBackorders I₀ b₀ q d 0 := by
  have h0 := endingInventory_sub_endingBackorders I₀ b₀ q d 0
  rw [netInventory_zero] at h0
  linarith

/-- Period-by-period flow conservation law relating ending on-hand inventory, ending backorders,
replenishment arrivals, and realized demand across consecutive periods. -/
theorem inventory_transition_eq (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    (endingInventory I₀ b₀ q d t : ℤ) - endingBackorders I₀ b₀ q d t + q (t + 1) =
      d (t + 1) + endingInventory I₀ b₀ q d (t + 1) - endingBackorders I₀ b₀ q d (t + 1) := by
  have ht := endingInventory_sub_endingBackorders I₀ b₀ q d t
  have ht1 := endingInventory_sub_endingBackorders I₀ b₀ q d (t + 1)
  rw [netInventory_succ] at ht1
  linarith

/-- Current-period demand met immediately from stock when existing backorders `b_prev` are
fulfilled first from available supply `I_prev + q_t`, followed by current demand `d_t`. -/
def satisfiedDemand (I_prev b_prev q_t d_t : ℕ) : ℕ :=
  min (I_prev + q_t - min (I_prev + q_t) b_prev) d_t

/-- Definitional unfolding of `satisfiedDemand`. -/
theorem satisfiedDemand_def :
    satisfiedDemand =
      fun I_prev b_prev q_t d_t ↦ min (I_prev + q_t - min (I_prev + q_t) b_prev) d_t := by rfl

/-- Evaluation formula for `satisfiedDemand`. -/
@[simp, grind =]
theorem satisfiedDemand_apply (I_prev b_prev q_t d_t : ℕ) :
    satisfiedDemand I_prev b_prev q_t d_t =
      min (I_prev + q_t - min (I_prev + q_t) b_prev) d_t := by rfl

/-- Satisfied demand never exceeds realized period demand. -/
theorem satisfiedDemand_le_demand (I_prev b_prev q_t d_t : ℕ) :
    satisfiedDemand I_prev b_prev q_t d_t ≤ d_t := by
  rw [satisfiedDemand_apply]
  exact Nat.min_le_right _ _

/-- Integer-cast identity showing `satisfiedDemand` equals
`max 0 (min (I_prev - b_prev + q_t) d_t)`. -/
theorem coe_satisfiedDemand (I_prev b_prev q_t d_t : ℕ) :
    (satisfiedDemand I_prev b_prev q_t d_t : ℤ) =
      max 0 (min ((I_prev : ℤ) - b_prev + q_t) d_t) := by
  simp only [satisfiedDemand_apply]
  omega

/-- Whenever prior backorders exceed available supply (`I_prev + q_t < b_prev`), the untruncated
expression `min (I_prev - b_prev + q_t) d_t` is strictly negative. -/
theorem raw_satisfiedDemand_neg_of_backorders_gt {I_prev b_prev q_t d_t : ℕ}
    (hb : I_prev + q_t < b_prev) :
    min ((I_prev : ℤ) - b_prev + q_t) d_t < 0 := by omega

/-- Single-period inventory holding and backorder penalty cost `h * I + p * b`. -/
def periodCost (h p : ℝ) (I b : ℕ) : ℝ := h * I + p * b

/-- Definitional unfolding of `periodCost`. -/
theorem periodCost_def (h p : ℝ) :
    periodCost h p = fun (I b : ℕ) ↦ h * I + p * b := by rfl

/-- Evaluation formula for `periodCost`. -/
@[simp, grind =]
theorem periodCost_apply (h p : ℝ) (I b : ℕ) :
    periodCost h p I b = h * I + p * b := by rfl

/-- Period cost is nonnegative whenever unit holding cost `h` and backorder penalty `p` are
nonnegative. -/
theorem periodCost_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (I b : ℕ) :
    0 ≤ periodCost h p I b := by
  rw [periodCost_apply]
  exact add_nonneg (mul_nonneg hh (Nat.cast_nonneg I)) (mul_nonneg hp (Nat.cast_nonneg b))

/-- Along any inventory trajectory, each period incurs exclusively either holding cost or
backorder penalty cost according to the sign of `netInventory`. -/
theorem periodCost_ending_eq (h p : ℝ) (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    periodCost h p (endingInventory I₀ b₀ q d t) (endingBackorders I₀ b₀ q d t) =
      if 0 ≤ netInventory I₀ b₀ q d t then h * endingInventory I₀ b₀ q d t
      else p * endingBackorders I₀ b₀ q d t := by
  rw [periodCost_apply]
  split_ifs with hnet
  · have hb : endingBackorders I₀ b₀ q d t = 0 := by
      rw [endingBackorders_apply]
      exact Int.toNat_of_nonpos (neg_nonpos.mpr hnet)
    rw [hb, Nat.cast_zero, mul_zero, add_zero]
  · have hI : endingInventory I₀ b₀ q d t = 0 := by
      rw [endingInventory_apply]
      exact Int.toNat_of_nonpos (le_of_not_ge hnet)
    rw [hI, Nat.cast_zero, mul_zero, zero_add]

/-! ### Inventory position, base-stock policy, and service levels -/

/-- Inventory position at the beginning of period `t` over a pipeline window of length `L`,
combining net inventory `I_prev - b_prev` with scheduled arrivals `q s` for `t ≤ s < t + L`. -/
def inventoryPosition (I_prev b_prev : ℕ) (q : ℕ → ℕ) (t L : ℕ) : ℤ :=
  (I_prev : ℤ) - b_prev + ∑ s ∈ Finset.Ico t (t + L), (q s : ℤ)

/-- Definitional unfolding of `inventoryPosition`. -/
theorem inventoryPosition_def (I_prev b_prev : ℕ) (q : ℕ → ℕ) :
    inventoryPosition I_prev b_prev q =
      fun t L ↦ (I_prev : ℤ) - b_prev + ∑ s ∈ Finset.Ico t (t + L), (q s : ℤ) := by rfl

/-- Evaluation formula for `inventoryPosition`. -/
@[simp, grind =]
theorem inventoryPosition_apply (I_prev b_prev : ℕ) (q : ℕ → ℕ) (t L : ℕ) :
    inventoryPosition I_prev b_prev q t L =
      (I_prev : ℤ) - b_prev + ∑ s ∈ Finset.Ico t (t + L), (q s : ℤ) := by rfl

/-- Extending the pipeline window from `l` (pre-order) to `l + 1` (post-order) adds
`q (t + l)`. -/
theorem inventoryPosition_succ (I_prev b_prev : ℕ) (q : ℕ → ℕ) (t l : ℕ) :
    inventoryPosition I_prev b_prev q t (l + 1) =
      inventoryPosition I_prev b_prev q t l + q (t + l) := by
  simp only [inventoryPosition_apply]
  have htop : t + (l + 1) = (t + l) + 1 := by omega
  rw [htop, Finset.sum_Ico_succ_top (by omega : t ≤ t + l)]
  ring

/-- Order-up-to base-stock replenishment quantity `max(0, S - IP)` as a natural number. -/
def baseStockOrder (S IP : ℤ) : ℕ := (S - IP).toNat

/-- Definitional unfolding of `baseStockOrder`. -/
theorem baseStockOrder_def : baseStockOrder = fun S IP ↦ (S - IP).toNat := by rfl

/-- Evaluation formula for `baseStockOrder`. -/
@[simp, grind =]
theorem baseStockOrder_apply (S IP : ℤ) : baseStockOrder S IP = (S - IP).toNat := by rfl

/-- Adding `baseStockOrder S IP` raises the inventory position `IP` to `max S IP`. -/
theorem inventoryPosition_add_baseStockOrder (S IP : ℤ) :
    IP + (baseStockOrder S IP : ℤ) = max S IP := by
  rw [baseStockOrder_apply]
  omega

/-- When `IP ≤ S`, placing `baseStockOrder S IP` restores the inventory position to `S`. -/
theorem inventoryPosition_add_baseStockOrder_of_le {S IP : ℤ} (h : IP ≤ S) :
    IP + (baseStockOrder S IP : ℤ) = S := by
  rw [inventoryPosition_add_baseStockOrder, max_eq_left h]

/-- Pipeline flow identity: net inventory after `L` periods equals the post-order inventory
position at the start of period `t + 1` minus cumulative demand over `t + 1, ..., t + L`. -/
theorem netInventory_add_eq_inventoryPosition_sub_sum (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t L : ℕ) :
    netInventory I₀ b₀ q d (t + L) =
      inventoryPosition (endingInventory I₀ b₀ q d t) (endingBackorders I₀ b₀ q d t) q (t + 1) L -
        ∑ k ∈ Finset.range L, (d (t + 1 + k) : ℤ) := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero,
      inventoryPosition_apply, Finset.Ico_self, add_zero]
    exact (endingInventory_sub_endingBackorders I₀ b₀ q d t).symm
  | succ L ih =>
    have hstep : t + (L + 1) = (t + L) + 1 := by omega
    have hord : t + 1 + L = t + L + 1 := by omega
    rw [hstep, netInventory_succ, ih, inventoryPosition_succ, Finset.sum_range_succ, hord]
    ring

/-- Empirical in-stock rate (`P₁` service level) over horizon `T`, defined as the fraction of
periods `t < T` ending without stockout (`0 ≤ netInventory I₀ b₀ q d t`). -/
def inStockRate (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (T : ℕ) : ℝ :=
  (((Finset.range T).filter fun t ↦ 0 ≤ netInventory I₀ b₀ q d t).card : ℝ) / T

/-- Definitional unfolding of `inStockRate`. -/
theorem inStockRate_def (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    inStockRate I₀ b₀ q d =
      fun T ↦ (((Finset.range T).filter fun t ↦ 0 ≤ netInventory I₀ b₀ q d t).card : ℝ) / T := by
  rfl

/-- Evaluation formula for `inStockRate`. -/
@[simp, grind =]
theorem inStockRate_apply (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (T : ℕ) :
    inStockRate I₀ b₀ q d T =
      (((Finset.range T).filter fun t ↦ 0 ≤ netInventory I₀ b₀ q d t).card : ℝ) / T := by rfl

/-- The in-stock service rate is always nonnegative. -/
theorem inStockRate_nonneg (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (T : ℕ) :
    0 ≤ inStockRate I₀ b₀ q d T := by
  rw [inStockRate_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg T)

/-- The in-stock service rate never exceeds `1`. -/
theorem inStockRate_le_one (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (T : ℕ) :
    inStockRate I₀ b₀ q d T ≤ 1 := by
  rw [inStockRate_apply]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [div_le_one hpos]
    have hcard : ((Finset.range T).filter fun t ↦ 0 ≤ netInventory I₀ b₀ q d t).card ≤ T := by
      simpa using Finset.card_filter_le (Finset.range T) (fun t ↦ 0 ≤ netInventory I₀ b₀ q d t)
    exact_mod_cast hcard

/-- Net supply `I_{t-1} - b_{t-1} + q_t` available to satisfy period-`t` demand after receiving
replenishment arrival `q t`. -/
def periodAvailableSupply (I₀ b₀ : ℤ) (q d : ℕ → ℕ) : ℕ → ℤ
  | 0 => I₀ - b₀ + q 0
  | t + 1 =>
      (endingInventory I₀ b₀ q d t : ℤ) - endingBackorders I₀ b₀ q d t + q (t + 1)

/-- Definitional unfolding of `periodAvailableSupply`. -/
theorem periodAvailableSupply_def (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    periodAvailableSupply I₀ b₀ q d = fun t ↦
      Nat.casesOn t (I₀ - b₀ + q 0) fun s ↦
        (endingInventory I₀ b₀ q d s : ℤ) - endingBackorders I₀ b₀ q d s + q (s + 1) := by
  ext t
  cases t <;> rfl

/-- Initial-period available net supply `I₀ - b₀ + q 0`. -/
@[simp]
theorem periodAvailableSupply_zero (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    periodAvailableSupply I₀ b₀ q d 0 = I₀ - b₀ + q 0 := by rfl

/-- Subsequent-period available net supply `I_t - b_t + q_{t+1}`. -/
@[simp]
theorem periodAvailableSupply_succ (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    periodAvailableSupply I₀ b₀ q d (t + 1) =
      (endingInventory I₀ b₀ q d t : ℤ) - endingBackorders I₀ b₀ q d t + q (t + 1) := by rfl

/-- Period `0` ends without stockout (`0 ≤ netInventory I₀ b₀ q d 0`) if and only if realized
demand `d 0` does not exceed initial available net supply `I₀ - b₀ + q 0`. -/
theorem netInventory_zero_nonneg_iff (I₀ b₀ : ℤ) (q d : ℕ → ℕ) :
    0 ≤ netInventory I₀ b₀ q d 0 ↔ (d 0 : ℤ) ≤ I₀ - b₀ + q 0 := by
  rw [netInventory_zero]
  omega

/-- Period `t + 1` ends without stockout (`0 ≤ netInventory I₀ b₀ q d (t + 1)`) if and only if
realized demand `d (t + 1)` does not exceed `endingInventory - endingBackorders + q (t + 1)`. -/
theorem netInventory_succ_nonneg_iff (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    0 ≤ netInventory I₀ b₀ q d (t + 1) ↔
      (d (t + 1) : ℤ) ≤
        (endingInventory I₀ b₀ q d t : ℤ) - endingBackorders I₀ b₀ q d t + q (t + 1) := by
  rw [netInventory_succ, ← endingInventory_sub_endingBackorders]
  omega

/-- Period `t` ends without stockout (`0 ≤ netInventory I₀ b₀ q d t`) if and only if realized
demand `d t` does not exceed `periodAvailableSupply I₀ b₀ q d t`. -/
theorem netInventory_nonneg_iff (I₀ b₀ : ℤ) (q d : ℕ → ℕ) (t : ℕ) :
    0 ≤ netInventory I₀ b₀ q d t ↔ (d t : ℤ) ≤ periodAvailableSupply I₀ b₀ q d t := by
  cases t with
  | zero => exact netInventory_zero_nonneg_iff I₀ b₀ q d
  | succ t => exact netInventory_succ_nonneg_iff I₀ b₀ q d t

private theorem measurable_netInventory {Ω : Type*} [MeasurableSpace Ω] (I₀ b₀ : ℤ)
    (Q D : ℕ → Ω → ℕ) :
    ∀ t, (∀ s ≤ t, Measurable (Q s)) → (∀ s ≤ t, Measurable (D s)) →
      Measurable (fun ω ↦ netInventory I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t)
  | 0, hQ, hD => by
    simp only [netInventory_zero]
    have hq0 : Measurable (fun ω ↦ (Q 0 ω : ℤ)) :=
      measurable_from_top.comp (hQ 0 le_rfl)
    have hd0 : Measurable (fun ω ↦ (D 0 ω : ℤ)) :=
      measurable_from_top.comp (hD 0 le_rfl)
    exact ((measurable_const.add hq0).sub hd0)
  | t + 1, hQ, hD => by
    simp only [netInventory_succ]
    have ih := measurable_netInventory I₀ b₀ Q D t
      (fun s hs ↦ hQ s (Nat.le_succ_of_le hs)) (fun s hs ↦ hD s (Nat.le_succ_of_le hs))
    have hqt : Measurable (fun ω ↦ (Q (t + 1) ω : ℤ)) :=
      measurable_from_top.comp (hQ (t + 1) le_rfl)
    have hdt : Measurable (fun ω ↦ (D (t + 1) ω : ℤ)) :=
      measurable_from_top.comp (hD (t + 1) le_rfl)
    exact (ih.add hqt).sub hdt

/-- Probabilistic horizon-averaged in-stock service level `(1 / T) * ∑_{t < T} P(I_{t-1} -
b_{t-1} + q_t ≥ d_t)` over stochastic replenishment arrivals `Q` and realized demands `D`. -/
def inStockProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I₀ b₀ : ℤ)
    (Q D : ℕ → Ω → ℕ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    P.real {ω | (D t ω : ℤ) ≤
      periodAvailableSupply I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t}) / T

/-- Definitional unfolding of `inStockProb`. -/
theorem inStockProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I₀ b₀ : ℤ)
    (Q D : ℕ → Ω → ℕ) :
    inStockProb P I₀ b₀ Q D = fun T ↦
      (∑ t ∈ Finset.range T,
        P.real {ω | (D t ω : ℤ) ≤
          periodAvailableSupply I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t}) / T := by
  rfl

/-- Evaluation formula for `inStockProb`. -/
@[simp, grind =]
theorem inStockProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I₀ b₀ : ℤ)
    (Q D : ℕ → Ω → ℕ) (T : ℕ) :
    inStockProb P I₀ b₀ Q D T =
      (∑ t ∈ Finset.range T,
        P.real {ω | (D t ω : ℤ) ≤
          periodAvailableSupply I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t}) / T := by
  rfl

/-- `inStockProb` is everywhere nonnegative. -/
theorem inStockProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I₀ b₀ : ℤ)
    (Q D : ℕ → Ω → ℕ) (T : ℕ) :
    0 ≤ inStockProb P I₀ b₀ Q D T := by
  rw [inStockProb_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg T)

/-- On any probability space `(Ω, P)`, `inStockProb` is bounded above by `1`. -/
theorem inStockProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I₀ b₀ : ℤ) (Q D : ℕ → Ω → ℕ) (T : ℕ) :
    inStockProb P I₀ b₀ Q D T ≤ 1 := by
  rw [inStockProb_apply]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [div_le_one hpos]
    calc
      ∑ t ∈ Finset.range T,
          P.real {ω | (D t ω : ℤ) ≤
            periodAvailableSupply I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t}
        ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans (by simp)
      _ = T := by simp

/-- The expectation of the pathwise in-stock rate `inStockRate` over any probability space `(Ω, P)`
equals the horizon-averaged in-stock probability `inStockProb`. -/
theorem integral_inStockRate_eq_inStockProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (I₀ b₀ : ℤ) (Q D : ℕ → Ω → ℕ) (T : ℕ)
    (hQ : ∀ t < T, Measurable (Q t)) (hD : ∀ t < T, Measurable (D t)) :
    ∫ ω, inStockRate I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) T ∂P =
      inStockProb P I₀ b₀ Q D T := by
  let S : ℕ → Set Ω := fun t ↦
    {ω | 0 ≤ netInventory I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t}
  have hS_meas : ∀ t ∈ Finset.range T, MeasurableSet (S t) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hm := measurable_netInventory I₀ b₀ Q D t
      (fun s hs ↦ hQ s (lt_of_le_of_lt hs ht_lt))
      (fun s hs ↦ hD s (lt_of_le_of_lt hs ht_lt))
    exact hm (MeasurableSet.of_discrete (s := Set.Ici (0 : ℤ)))
  have hS_eq : ∀ t, S t =
      {ω | (D t ω : ℤ) ≤ periodAvailableSupply I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t} := by
    intro t
    ext ω
    exact netInventory_nonneg_iff I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t
  have hcard : ∀ ω, (((Finset.range T).filter fun t ↦
      0 ≤ netInventory I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t).card : ℝ) =
      ∑ t ∈ Finset.range T, (S t).indicator (fun _ : Ω ↦ (1 : ℝ)) ω := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : 0 ≤ netInventory I₀ b₀ (fun s ↦ Q s ω) (fun s ↦ D s ω) t <;> simp [S, h]
  simp_rw [inStockRate_apply, hcard]
  rw [integral_div, integral_finsetSum (Finset.range T) fun t ht ↦
    (integrable_const (1 : ℝ)).indicator (hS_meas t ht)]
  rw [inStockProb_apply]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  change ∫ ω, (S t).indicator 1 ω ∂P = _
  rw [integral_indicator_one (hS_meas t ht), hS_eq t]

/-- Satisfied demand sequence along an inventory trajectory starting from on-hand stock `I₀ : ℕ`
and initial backorders `b₀ : ℕ`. -/
def periodSatisfiedDemand (I₀ b₀ : ℕ) (q d : ℕ → ℕ) : ℕ → ℕ
  | 0 => satisfiedDemand I₀ b₀ (q 0) (d 0)
  | t + 1 =>
      satisfiedDemand (endingInventory I₀ b₀ q d t) (endingBackorders I₀ b₀ q d t)
        (q (t + 1)) (d (t + 1))

/-- Definitional unfolding of `periodSatisfiedDemand`. -/
theorem periodSatisfiedDemand_def (I₀ b₀ : ℕ) (q d : ℕ → ℕ) :
    periodSatisfiedDemand I₀ b₀ q d = fun t ↦
      Nat.casesOn t (satisfiedDemand I₀ b₀ (q 0) (d 0)) fun s ↦
        satisfiedDemand (endingInventory I₀ b₀ q d s) (endingBackorders I₀ b₀ q d s)
          (q (s + 1)) (d (s + 1)) := by
  ext t
  cases t <;> rfl

/-- Initial-period satisfied demand along a trajectory. -/
@[simp]
theorem periodSatisfiedDemand_zero (I₀ b₀ : ℕ) (q d : ℕ → ℕ) :
    periodSatisfiedDemand I₀ b₀ q d 0 = satisfiedDemand I₀ b₀ (q 0) (d 0) := by rfl

/-- Subsequent-period satisfied demand along a trajectory. -/
@[simp]
theorem periodSatisfiedDemand_succ (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (t : ℕ) :
    periodSatisfiedDemand I₀ b₀ q d (t + 1) =
      satisfiedDemand (endingInventory I₀ b₀ q d t) (endingBackorders I₀ b₀ q d t)
        (q (t + 1)) (d (t + 1)) := by rfl

/-- Satisfied demand in every period `t` is bounded above by realized demand `d t`. -/
theorem periodSatisfiedDemand_le_demand (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (t : ℕ) :
    periodSatisfiedDemand I₀ b₀ q d t ≤ d t := by
  cases t with
  | zero => rw [periodSatisfiedDemand_zero]; exact satisfiedDemand_le_demand _ _ _ _
  | succ t => rw [periodSatisfiedDemand_succ]; exact satisfiedDemand_le_demand _ _ _ _

/-- Aggregate fill rate (`P₂` service level) over horizon `T`, defined as the proportion of
cumulative demand met immediately from stock and guarded to `1` when total demand is `0`. -/
def fillRate (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (T : ℕ) : ℝ :=
  if ∑ t ∈ Finset.range T, d t = 0 then 1
  else (∑ t ∈ Finset.range T, (periodSatisfiedDemand I₀ b₀ q d t : ℝ)) /
    (∑ t ∈ Finset.range T, (d t : ℝ))

/-- Definitional unfolding of `fillRate`. -/
theorem fillRate_def (I₀ b₀ : ℕ) (q d : ℕ → ℕ) :
    fillRate I₀ b₀ q d = fun T ↦
      if ∑ t ∈ Finset.range T, d t = 0 then 1
      else (∑ t ∈ Finset.range T, (periodSatisfiedDemand I₀ b₀ q d t : ℝ)) /
        (∑ t ∈ Finset.range T, (d t : ℝ)) := by rfl

/-- Evaluation formula for `fillRate`. -/
@[simp, grind =]
theorem fillRate_apply (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (T : ℕ) :
    fillRate I₀ b₀ q d T =
      if ∑ t ∈ Finset.range T, d t = 0 then 1
      else (∑ t ∈ Finset.range T, (periodSatisfiedDemand I₀ b₀ q d t : ℝ)) /
        (∑ t ∈ Finset.range T, (d t : ℝ)) := by rfl

/-- The aggregate fill rate is always nonnegative. -/
theorem fillRate_nonneg (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (T : ℕ) :
    0 ≤ fillRate I₀ b₀ q d T := by
  rw [fillRate_apply]
  split_ifs with hsum
  · norm_num
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The aggregate fill rate never exceeds `1`. -/
theorem fillRate_le_one (I₀ b₀ : ℕ) (q d : ℕ → ℕ) (T : ℕ) :
    fillRate I₀ b₀ q d T ≤ 1 := by
  rw [fillRate_apply]
  split_ifs with hsum
  · exact le_rfl
  · have hpos : (0 : ℝ) < ∑ t ∈ Finset.range T, (d t : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hsum
    rw [div_le_one hpos]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact_mod_cast periodSatisfiedDemand_le_demand I₀ b₀ q d t

/-- Trajectory witness (`I₀ = 2`, `b₀ = 0`, `q ≡ 0`, `d ≡ 1`, `T = 2`) with strictly positive
period demands where the unnormalized period-ratio sum `∑_{t < T} d_t^s / d_t` equals `2 > 1`,
whereas `fillRate` equals `1`. -/
theorem raw_fillRate_sum_gt_one :
    (∀ t < 2, 0 < (fun _ : ℕ ↦ (1 : ℕ)) t) ∧
      (1 : ℝ) < ∑ t ∈ Finset.range 2,
        (periodSatisfiedDemand 2 0 (fun _ ↦ 0) (fun _ ↦ 1) t : ℝ) /
          ((fun _ : ℕ ↦ (1 : ℕ)) t : ℝ) ∧
      fillRate 2 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 = 1 := by
  refine ⟨fun _ _ ↦ Nat.zero_lt_one, ?_, ?_⟩
  · simp [Finset.sum_range_succ, endingInventory_apply, endingBackorders_apply, netInventory]
  · simp [fillRate_apply, Finset.sum_range_succ, endingInventory_apply, endingBackorders_apply,
      netInventory]

/-- Newsvendor critical fractile `p / (p + h)` mapping unit holding cost `h` and backorder penalty
cost `p` to the target in-stock probability `P₁*`. -/
def newsvendorCriticalFractile (h p : ℝ) : ℝ := p / (p + h)

/-- Definitional unfolding of `newsvendorCriticalFractile`. -/
theorem newsvendorCriticalFractile_def :
    newsvendorCriticalFractile = fun h p ↦ p / (p + h) := by rfl

/-- Evaluation formula for `newsvendorCriticalFractile`. -/
@[simp, grind =]
theorem newsvendorCriticalFractile_apply (h p : ℝ) :
    newsvendorCriticalFractile h p = p / (p + h) := by rfl

/-- Positivity of `newsvendorCriticalFractile h p` for `0 < h` and `0 < p`. -/
theorem newsvendorCriticalFractile_pos {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    0 < newsvendorCriticalFractile h p := by
  rw [newsvendorCriticalFractile_apply]
  exact div_pos hp (add_pos hp hh)

/-- Strict upper bound `newsvendorCriticalFractile h p < 1` for `0 < h` and `0 < p`. -/
theorem newsvendorCriticalFractile_lt_one {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorCriticalFractile h p < 1 := by
  rw [newsvendorCriticalFractile_apply, div_lt_one (add_pos hp hh)]
  linarith

/-- For `0 < h` and `0 < p`, `newsvendorCriticalFractile h p` lies in `(0, 1)`. -/
theorem newsvendorCriticalFractile_mem_Ioo {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorCriticalFractile h p ∈ Set.Ioo 0 1 :=
  ⟨newsvendorCriticalFractile_pos hh hp, newsvendorCriticalFractile_lt_one hh hp⟩

/-! ### Lead-time demand moments and Graves' variance correction -/

/-- Cumulative demand over `L` consecutive periods starting at period `t`. -/
def leadTimeDemand (d : ℕ → ℝ) (t L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, d (t + k)

/-- Definitional unfolding of `leadTimeDemand`. -/
theorem leadTimeDemand_def (d : ℕ → ℝ) :
    leadTimeDemand d = fun t L ↦ ∑ k ∈ Finset.range L, d (t + k) := by rfl

/-- Evaluation formula for `leadTimeDemand`. -/
@[simp, grind =]
theorem leadTimeDemand_apply (d : ℕ → ℝ) (t L : ℕ) :
    leadTimeDemand d t L = ∑ k ∈ Finset.range L, d (t + k) := by rfl

/-- Graves' variance inflation factor `1 + α * (L - 1) + α^2 * (L - 1) * (2 * L - 1) / 6` for
`L`-period lead-time demand forecasted by simple exponential smoothing with parameter `α`. -/
def gravesInflationFactor (α : ℝ) (L : ℕ) : ℝ :=
  1 + α * ((L : ℝ) - 1) + α ^ 2 * (((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6)

/-- Definitional unfolding of `gravesInflationFactor`. -/
theorem gravesInflationFactor_def (α : ℝ) :
    gravesInflationFactor α = fun (L : ℕ) ↦
      1 + α * ((L : ℝ) - 1) + α ^ 2 * (((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6) := by rfl

/-- Evaluation formula for `gravesInflationFactor`. -/
@[simp, grind =]
theorem gravesInflationFactor_apply (α : ℝ) (L : ℕ) :
    gravesInflationFactor α L =
      1 + α * ((L : ℝ) - 1) + α ^ 2 * (((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6) := by rfl

/-- Closed-form polynomial summation identity connecting the squared innovation weights
`(1 + k * α)^2` over `0 ≤ k < L` to `(L : ℝ) * gravesInflationFactor α L`. -/
theorem sum_one_add_mul_sq_eq (α : ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range L, (1 + (k : ℝ) * α) ^ 2 = (L : ℝ) * gravesInflationFactor α L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [gravesInflationFactor_apply, Nat.cast_add, Nat.cast_one]
    ring

private theorem two_mul_sum_range_cast (L : ℕ) :
    2 * ∑ j ∈ Finset.range L, (j : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

namespace IsSESConsistent

section LeadTimeMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℕ} {α β f₁ mse₁ : ℝ}

/-- Square-integrability of `L`-period lead-time demand for an SES-consistent process. -/
theorem memLp_leadTimeDemand (h : IsSESConsistent P D α β f₁ mse₁) (t L : ℕ) :
    MemLp (fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L) 2 P := by
  simp only [leadTimeDemand_apply]
  exact memLp_finsetSum (Finset.range L) fun k _ ↦ h.memLp_demand (t + k)

/-- Unconditional expectation of `L`-period lead-time demand equals `L * f₁`. -/
theorem integral_leadTimeDemand (h : IsSESConsistent P D α β f₁ mse₁) (t L : ℕ) :
    ∫ ω, leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L ∂P = (L : ℝ) * f₁ := by
  let _ := h.isProbabilityMeasure
  simp only [leadTimeDemand_apply]
  rw [integral_finsetSum (Finset.range L) fun k _ ↦
    (h.memLp_demand (t + k)).integrable one_le_two]
  simp [h.integral_demand_eq]

/-- Exact unconditional variance of `L`-period lead-time demand starting at period `t` for an
SES-consistent demand process: Graves' innovation variance
`mse₁ * (L * gravesInflationFactor α L)` plus forecast-level drift variance
`mse₁ * (t * L^2 * α^2)`. -/
theorem variance_leadTimeDemand (h : IsSESConsistent P D α β f₁ mse₁) (t L : ℕ) :
    Var[fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L; P] =
      mse₁ * ((L : ℝ) * gravesInflationFactor α L + (t : ℝ) * (L : ℝ) ^ 2 * α ^ 2) := by
  let _ := h.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ (D (t + k) ω : ℝ)
  have hX : ∀ k ∈ Finset.range L, MemLp (X k) 2 P := fun k _ ↦ h.memLp_demand (t + k)
  simp only [leadTimeDemand_apply]
  rw [ProbabilityTheory.variance_fun_sum' hX]
  clear hX
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hrow : ∀ j ∈ Finset.range L,
        ∑ k ∈ Finset.range (L + 1), cov[X j, X k; P] =
          (∑ k ∈ Finset.range L, cov[X j, X k; P]) + cov[X j, X L; P] :=
      fun j _ ↦ Finset.sum_range_succ (fun k ↦ cov[X j, X k; P]) L
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ih, Finset.sum_range_succ]
    have hcov_lt : ∀ j ∈ Finset.range L,
        cov[X j, X L; P] = α * (1 + ((t : ℝ) + (j : ℝ)) * α) * mse₁ := by
      intro j hj
      have hjlt : t + j < t + L := Nat.add_lt_add_left (Finset.mem_range.mp hj) t
      simpa [X, Nat.cast_add] using h.cov_demand_eq_of_lt hjlt
    have hcov_gt : ∀ j ∈ Finset.range L,
        cov[X L, X j; P] = α * (1 + ((t : ℝ) + (j : ℝ)) * α) * mse₁ := by
      intro j hj
      rw [covariance_comm, hcov_lt j hj]
    have hsum_cov : ∑ j ∈ Finset.range L, cov[X j, X L; P] =
        α * mse₁ * ((L : ℝ) * (1 + (t : ℝ) * α) + α * (∑ j ∈ Finset.range L, (j : ℝ))) := by
      rw [Finset.sum_congr rfl hcov_lt]
      have hlin : ∀ j : ℕ, α * (1 + ((t : ℝ) + (j : ℝ)) * α) * mse₁ =
          α * mse₁ * (1 + (t : ℝ) * α) + α ^ 2 * mse₁ * (j : ℝ) := fun _ ↦ by ring
      simp_rw [hlin]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have hsum_cov_symm : ∑ j ∈ Finset.range L, cov[X L, X j; P] =
        ∑ j ∈ Finset.range L, cov[X j, X L; P] := by
      rw [Finset.sum_congr rfl hcov_gt, Finset.sum_congr rfl hcov_lt]
    have hdiag : cov[X L, X L; P] = (1 + ((t : ℝ) + (L : ℝ)) * α ^ 2) * mse₁ := by
      rw [covariance_self (h.memLp_demand (t + L)).aemeasurable]
      simpa [X, Nat.cast_add] using h.variance_demand_eq (t + L)
    rw [hsum_cov_symm, hsum_cov, hdiag]
    simp only [gravesInflationFactor_apply, Nat.cast_add, Nat.cast_one]
    linear_combination α ^ 2 * mse₁ * two_mul_sum_range_cast L

/-- Starting from the initial forecast `(f₁, mse₁)` at period `0`, the unconditional variance of
`L`-period lead-time demand equals `mse₁ * (L * gravesInflationFactor α L)`. -/
theorem variance_leadTimeDemand_zero (h : IsSESConsistent P D α β f₁ mse₁) (L : ℕ) :
    Var[fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) 0 L; P] =
      mse₁ * ((L : ℝ) * gravesInflationFactor α L) := by
  simpa using h.variance_leadTimeDemand 0 L

private theorem cov_sesMean_demand_add (h : IsSESConsistent P D α β f₁ mse₁) (t k : ℕ) :
    cov[fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t, fun ω ↦ (D (t + k) ω : ℝ); P] =
      (t : ℝ) * α ^ 2 * mse₁ := by
  let _ := h.isProbabilityMeasure
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    have hidx : t + 1 + k = t + (k + 1) := by omega
    have hlt : t < t + 1 + k := by omega
    have hdecomp : (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) =
        (fun ω ↦ α * (D t ω : ℝ)) +
          (fun ω ↦ (1 - α) * sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) := by
      ext ω
      simp [sesMean_succ]
    rw [hdecomp, covariance_add_left ((h.memLp_demand t).const_mul α)
      ((h.memLp_sesMean t).const_mul (1 - α)) (h.memLp_demand (t + 1 + k)),
      covariance_const_mul_left, covariance_const_mul_left, h.cov_demand_eq_of_lt hlt,
      hidx, ih (k + 1), Nat.cast_add, Nat.cast_one]
    ring

/-- Graves' lead-time forecast-error variance identity at arbitrary review period `t`: relative to
the updated SES forecast `L * sesMean α f₁ D t`, the `L`-period lead-time demand error has
time-invariant variance `mse₁ * (L * gravesInflationFactor α L)`. -/
theorem variance_leadTimeDemand_sub_sesMean (h : IsSESConsistent P D α β f₁ mse₁) (t L : ℕ) :
    Var[fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L -
        (L : ℝ) * sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t; P] =
      mse₁ * ((L : ℝ) * gravesInflationFactor α L) := by
  let _ := h.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L
  let F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t
  have hY : MemLp Y 2 P := h.memLp_leadTimeDemand t L
  have hF : MemLp F 2 P := h.memLp_sesMean t
  have hcov_FY : cov[F, Y; P] = (L : ℝ) * ((t : ℝ) * α ^ 2 * mse₁) := by
    change cov[F, fun ω ↦ ∑ k ∈ Finset.range L, (D (t + k) ω : ℝ); P] =
      (L : ℝ) * ((t : ℝ) * α ^ 2 * mse₁)
    rw [covariance_fun_sum_right' (fun k _ ↦ h.memLp_demand (t + k)) hF]
    have hterm : ∀ k, cov[F, fun ω ↦ (D (t + k) ω : ℝ); P] = (t : ℝ) * α ^ 2 * mse₁ :=
      cov_sesMean_demand_add h t
    simp [hterm]
  have hsub : (fun ω ↦ Y ω - (L : ℝ) * F ω) = Y + fun ω ↦ -((L : ℝ) * F ω) := by
    ext ω
    simp only [Pi.add_apply]
    ring
  have hnegF : MemLp (fun ω ↦ -((L : ℝ) * F ω)) 2 P := (hF.const_mul (L : ℝ)).neg
  change Var[fun ω ↦ Y ω - (L : ℝ) * F ω; P] = mse₁ * ((L : ℝ) * gravesInflationFactor α L)
  rw [hsub, variance_add hY hnegF]
  have hvar_neg : Var[fun ω ↦ -((L : ℝ) * F ω); P] = (L : ℝ) ^ 2 * Var[F; P] := by
    have heq : (fun ω ↦ -((L : ℝ) * F ω)) = (-(L : ℝ)) • F := by ext ω; simp
    rw [heq, variance_smul]
    ring
  have hcov_neg : cov[Y, fun ω ↦ -((L : ℝ) * F ω); P] = -(L : ℝ) * cov[F, Y; P] := by
    have heq : (fun ω ↦ -((L : ℝ) * F ω)) = fun ω ↦ (-(L : ℝ)) * F ω := by ext ω; ring
    rw [heq, covariance_const_mul_right, covariance_comm]
  rw [hvar_neg, hcov_neg, h.variance_leadTimeDemand t L, h.variance_sesMean_eq t, hcov_FY]
  ring

/-- Mean-squared lead-time forecast error at review period `t` equals
`mse₁ * (L * gravesInflationFactor α L)`. -/
theorem integral_leadTimeDemand_sub_sesMean_sq (h : IsSESConsistent P D α β f₁ mse₁) (t L : ℕ) :
    ∫ ω, (leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L -
        (L : ℝ) * sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ^ 2 ∂P =
      mse₁ * ((L : ℝ) * gravesInflationFactor α L) := by
  let _ := h.isProbabilityMeasure
  let E : Ω → ℝ := fun ω ↦ leadTimeDemand (fun s ↦ (D s ω : ℝ)) t L -
    (L : ℝ) * sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t
  have hE : MemLp E 2 P :=
    (h.memLp_leadTimeDemand t L).sub ((h.memLp_sesMean t).const_mul (L : ℝ))
  have hmean : ∫ ω, E ω ∂P = 0 := by
    simp only [E]
    rw [integral_sub ((h.memLp_leadTimeDemand t L).integrable one_le_two)
        (((h.memLp_sesMean t).integrable one_le_two).const_mul (L : ℝ)),
      h.integral_leadTimeDemand t L, integral_const_mul, h.integral_sesMean_eq t, sub_self]
  have hvar := h.variance_leadTimeDemand_sub_sesMean t L
  change Var[E; P] = mse₁ * ((L : ℝ) * gravesInflationFactor α L) at hvar
  rw [variance_eq_sub hE, Pi.pow_def, hmean] at hvar
  linarith

end LeadTimeMoments

end IsSESConsistent

/-- When backorder penalty `p` is at least holding cost `h > 0`, the newsvendor critical fractile
is at least `1 / 2`. -/
theorem one_half_le_newsvendorCriticalFractile {h p : ℝ} (hh : 0 < h) (hhp : h ≤ p) :
    1 / 2 ≤ newsvendorCriticalFractile h p := by
  rw [newsvendorCriticalFractile_apply, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- When backorder penalty `p` strictly exceeds holding cost `h > 0`, the newsvendor critical
fractile strictly exceeds `1 / 2`. -/
theorem one_half_lt_newsvendorCriticalFractile {h p : ℝ} (hh : 0 < h) (hhp : h < p) :
    1 / 2 < newsvendorCriticalFractile h p := by
  rw [newsvendorCriticalFractile_apply, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- The standard normal quantile `stdNormalQuantile target` is nonnegative for
`target ∈ [1 / 2, 1)`. -/
theorem stdNormalQuantile_nonneg_of_one_half_le {target : ℝ}
    (hlo : 1 / 2 ≤ target) (hhi : target < 1) :
    0 ≤ stdNormalQuantile target := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile.monotoneOn ⟨by norm_num, by norm_num⟩
    ⟨by linarith, hhi⟩ hlo

/-- The standard normal quantile `stdNormalQuantile target` is strictly positive for
`target ∈ (1 / 2, 1)`. -/
theorem stdNormalQuantile_pos_of_one_half_lt {target : ℝ}
    (hlo : 1 / 2 < target) (hhi : target < 1) :
    0 < stdNormalQuantile target := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, hhi⟩ hlo

/-- Nonnegativity of the standard normal quantile at `newsvendorCriticalFractile h p` whenever
`0 < h ≤ p`. -/
theorem stdNormalQuantile_newsvendorCriticalFractile_nonneg {h p : ℝ}
    (hh : 0 < h) (hhp : h ≤ p) :
    0 ≤ stdNormalQuantile (newsvendorCriticalFractile h p) :=
  stdNormalQuantile_nonneg_of_one_half_le (one_half_le_newsvendorCriticalFractile hh hhp)
    (newsvendorCriticalFractile_lt_one hh (lt_of_lt_of_le hh hhp))

/-- Strict positivity of the standard normal quantile at `newsvendorCriticalFractile h p` whenever
`0 < h < p`. -/
theorem stdNormalQuantile_newsvendorCriticalFractile_pos {h p : ℝ}
    (hh : 0 < h) (hhp : h < p) :
    0 < stdNormalQuantile (newsvendorCriticalFractile h p) :=
  stdNormalQuantile_pos_of_one_half_lt (one_half_lt_newsvendorCriticalFractile hh hhp)
    (newsvendorCriticalFractile_lt_one hh (lt_trans hh hhp))

/-- Stationary normal-approximation base-stock level `L * μ + Φ⁻¹(target) * σ * √L` for i.i.d.
Gaussian demand at target in-stock probability `target`. -/
def stationaryBaseStock (μ σ target : ℝ) (L : ℕ) : ℝ :=
  (L : ℝ) * μ + stdNormalQuantile target * σ * Real.sqrt L

/-- Definitional unfolding of `stationaryBaseStock`. -/
theorem stationaryBaseStock_def (μ σ target : ℝ) :
    stationaryBaseStock μ σ target =
      fun (L : ℕ) ↦ (L : ℝ) * μ + stdNormalQuantile target * σ * Real.sqrt L := by rfl

/-- Evaluation formula for `stationaryBaseStock`. -/
@[simp, grind =]
theorem stationaryBaseStock_apply (μ σ target : ℝ) (L : ℕ) :
    stationaryBaseStock μ σ target L =
      (L : ℝ) * μ + stdNormalQuantile target * σ * Real.sqrt L := by rfl

/-- Graves' SES-corrected base-stock level
`L * μ + Φ⁻¹(target) * σ * √L * √(gravesInflationFactor α L)` at target in-stock probability
`target`. -/
def gravesBaseStock (μ σ α target : ℝ) (L : ℕ) : ℝ :=
  (L : ℝ) * μ +
    stdNormalQuantile target * σ * Real.sqrt L * Real.sqrt (gravesInflationFactor α L)

/-- Definitional unfolding of `gravesBaseStock`. -/
theorem gravesBaseStock_def (μ σ α target : ℝ) :
    gravesBaseStock μ σ α target = fun (L : ℕ) ↦
      (L : ℝ) * μ +
        stdNormalQuantile target * σ * Real.sqrt L * Real.sqrt (gravesInflationFactor α L) := by
  rfl

/-- Evaluation formula for `gravesBaseStock`. -/
@[simp, grind =]
theorem gravesBaseStock_apply (μ σ α target : ℝ) (L : ℕ) :
    gravesBaseStock μ σ α target L =
      (L : ℝ) * μ +
        stdNormalQuantile target * σ * Real.sqrt L * Real.sqrt (gravesInflationFactor α L) := by
  rfl

/-- Graves' variance inflation factor is at least `1` whenever `0 ≤ α` and `1 ≤ L`. -/
theorem gravesInflationFactor_ge_one {α : ℝ} {L : ℕ} (hα : 0 ≤ α) (hL : 1 ≤ L) :
    1 ≤ gravesInflationFactor α L := by
  rw [gravesInflationFactor_apply]
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 : 0 ≤ (L : ℝ) - 1 := sub_nonneg.mpr hL_real
  have h2 : 0 ≤ 2 * (L : ℝ) - 1 := by linarith
  have ht1 : 0 ≤ α * ((L : ℝ) - 1) := mul_nonneg hα h1
  have ht2 : 0 ≤ α ^ 2 * (((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6) :=
    mul_nonneg (sq_nonneg α) (div_nonneg (mul_nonneg h1 h2) (by norm_num))
  linarith

/-- Graves' variance inflation factor is strictly greater than `1` when `0 < α` and `2 ≤ L`. -/
theorem one_lt_gravesInflationFactor {α : ℝ} {L : ℕ} (hα : 0 < α) (hL : 2 ≤ L) :
    1 < gravesInflationFactor α L := by
  rw [gravesInflationFactor_apply]
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 : 0 < (L : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (L : ℝ) - 1 := by linarith
  have ht1 : 0 < α * ((L : ℝ) - 1) := mul_pos hα h1
  have ht2 : 0 ≤ α ^ 2 * (((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6) :=
    mul_nonneg (sq_nonneg α) (div_nonneg (mul_nonneg h1.le h2.le) (by norm_num))
  linarith

/-- Graves' SES-corrected base-stock level dominates the stationary normal base-stock level
whenever `0 ≤ α`, `target ∈ [1 / 2, 1)`, `0 ≤ σ`, and `1 ≤ L`. -/
theorem stationaryBaseStock_le_gravesBaseStock (μ : ℝ) {σ α target : ℝ} {L : ℕ}
    (hα : 0 ≤ α) (ht_lo : 1 / 2 ≤ target) (ht_hi : target < 1) (hσ : 0 ≤ σ) (hL : 1 ≤ L) :
    stationaryBaseStock μ σ target L ≤ gravesBaseStock μ σ α target L := by
  rw [stationaryBaseStock_apply, gravesBaseStock_apply]
  have hz : 0 ≤ stdNormalQuantile target := stdNormalQuantile_nonneg_of_one_half_le ht_lo ht_hi
  have hsqrt : 1 ≤ Real.sqrt (gravesInflationFactor α L) := by
    simpa using Real.sqrt_le_sqrt (gravesInflationFactor_ge_one hα hL)
  have hcoef : 0 ≤ stdNormalQuantile target * σ * Real.sqrt L :=
    mul_nonneg (mul_nonneg hz hσ) (Real.sqrt_nonneg _)
  nlinarith

/-- Strict safety-stock inflation at `newsvendorCriticalFractile h p` whenever `0 < α`,
`0 < h < p`, `0 < σ`, and `2 ≤ L`. -/
theorem stationaryBaseStock_lt_gravesBaseStock_criticalFractile (μ : ℝ) {σ α h p : ℝ} {L : ℕ}
    (hα : 0 < α) (hh : 0 < h) (hhp : h < p) (hσ : 0 < σ) (hL : 2 ≤ L) :
    stationaryBaseStock μ σ (newsvendorCriticalFractile h p) L <
      gravesBaseStock μ σ α (newsvendorCriticalFractile h p) L := by
  rw [stationaryBaseStock_apply, gravesBaseStock_apply]
  have hz : 0 < stdNormalQuantile (newsvendorCriticalFractile h p) :=
    stdNormalQuantile_newsvendorCriticalFractile_pos hh hhp
  have hL_pos : 0 < Real.sqrt L :=
    Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hL)
  have hcoef : 0 < stdNormalQuantile (newsvendorCriticalFractile h p) * σ * Real.sqrt L :=
    mul_pos (mul_pos hz hσ) hL_pos
  have hsqrt : 1 < Real.sqrt (gravesInflationFactor α L) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (one_lt_gravesInflationFactor hα hL)
  nlinarith

/-! ### Empirical lead-time demand quantile base-stock rule -/

/-- Coverage of `(empiricalMeasureOfFintype x : Measure ℝ).quantile target` under the canonical
empirical CDF `empiricalCdfOfFintype x` whenever `target < 1`. -/
theorem target_le_empiricalCdfOfFintype_quantile {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) {target : ℝ} (htarget : target < 1) :
    target ≤ empiricalCdfOfFintype x
      ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile target) := by
  rw [empiricalCdfOfFintype_def]
  exact Measure.le_cdf_quantile _ htarget

/-- Galois upper-bound characterization of `(empiricalMeasureOfFintype x : Measure ℝ).quantile`
for `target ∈ (0, 1)`. -/
theorem quantile_empiricalMeasureOfFintype_le_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) {target y : ℝ} (h0 : 0 < target) (h1 : target < 1) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile target ≤ y ↔
      target ≤ empiricalCdfOfFintype x y := by
  rw [empiricalCdfOfFintype_def]
  exact Measure.quantile_le_iff _ h0 h1

/-- For any nonempty finite sample `x : κ → ℝ` and `target ∈ (0, 1)`, the empirical quantile
`(empiricalMeasureOfFintype x : Measure ℝ).quantile target` is attained by an observed sample
realization `x i`. -/
theorem quantile_empiricalMeasureOfFintype_mem_image {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) {target : ℝ} (h0 : 0 < target) (h1 : target < 1) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile target ∈
      Finset.univ.image x := by
  set q := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile target
  by_contra hnot
  have hcov : target ≤ empiricalCdfOfFintype x q :=
    target_le_empiricalCdfOfFintype_quantile x h1
  let A : Finset ℝ := (Finset.univ.image x).filter fun v ↦ v ≤ q
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hA_emp
    have hzero : empiricalCdfOfFintype x q = 0 := by
      rw [empiricalCdfOfFintype_apply]
      have hsum : (∑ i : κ, (Set.Iic q).indicator (1 : ℝ → ℝ) (x i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hxi : ¬ x i ≤ q := by
          intro hle
          have hmem : x i ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hle⟩
          rw [hA_emp] at hmem
          exact Finset.notMem_empty _ hmem
        simp [hxi]
      rw [hsum, mul_zero]
    linarith
  let m : ℝ := A.max' hA_ne
  have hm_mem : m ∈ A := Finset.max'_mem A hA_ne
  have hm_img : m ∈ Finset.univ.image x := (Finset.mem_filter.mp hm_mem).1
  have hm_le_q : m ≤ q := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_q : m < q := lt_of_le_of_ne hm_le_q fun heq ↦ hnot (heq ▸ hm_img)
  have hcdf_eq : empiricalCdfOfFintype x m = empiricalCdfOfFintype x q := by
    rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : x i ≤ m ↔ x i ≤ q := by
      refine ⟨fun h ↦ h.trans hm_le_q, fun h ↦ ?_⟩
      exact Finset.le_max' A (x i)
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), h⟩)
    by_cases hq : x i ≤ q
    · simp [hq, hiff.mpr hq]
    · have hm_not : ¬ x i ≤ m := fun hm ↦ hq (hiff.mp hm)
      simp [hq, hm_not]
  have hq_le_m : q ≤ m :=
    (quantile_empiricalMeasureOfFintype_le_iff x h0 h1).mpr (hcdf_eq.symm ▸ hcov)
  linarith

/-- Empirical quantile base-stock level computed as the `target`-quantile of the canonical
empirical distribution `empiricalMeasureOfFintype` of `L`-period lead-time demands across a finite
ensemble `ω : κ → ℕ → ℕ` of demand trajectories. -/
def empiricalBaseStock {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) (target : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) : Measure ℝ).quantile target

/-- Definitional unfolding of `empiricalBaseStock`. -/
theorem empiricalBaseStock_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) :
    empiricalBaseStock ω L = fun target ↦
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) : Measure ℝ).quantile target := by
  rfl

/-- Evaluation formula for `empiricalBaseStock`. -/
@[simp, grind =]
theorem empiricalBaseStock_apply {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) (target : ℝ) :
    empiricalBaseStock ω L target =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) : Measure ℝ).quantile target := by
  rfl

/-- Coverage guarantee for `empiricalBaseStock`: whenever `target < 1`, the empirical CDF of
`L`-period lead-time demand scenarios evaluated at `empiricalBaseStock ω L target` meets or
exceeds `target`. -/
theorem target_le_empiricalCdf_empiricalBaseStock {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) {target : ℝ} (htarget : target < 1) :
    target ≤ empiricalCdfOfFintype
      (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L)
      (empiricalBaseStock ω L target) := by
  rw [empiricalBaseStock_apply]
  exact target_le_empiricalCdfOfFintype_quantile _ htarget

/-- Minimality and threshold characterization of `empiricalBaseStock` for `target ∈ (0, 1)`. -/
theorem empiricalBaseStock_le_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) {target y : ℝ} (h0 : 0 < target) (h1 : target < 1) :
    empiricalBaseStock ω L target ≤ y ↔
      target ≤ empiricalCdfOfFintype
        (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) y := by
  rw [empiricalBaseStock_apply]
  exact quantile_empiricalMeasureOfFintype_le_iff _ h0 h1

/-- For `target ∈ (0, 1)`, `empiricalBaseStock ω L target` is attained by the cumulative `L`-period
integer demand of an observed scenario `i : κ`. -/
theorem exists_scenario_empiricalBaseStock_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) {target : ℝ} (h0 : 0 < target) (h1 : target < 1) :
    ∃ i : κ, empiricalBaseStock ω L target = ∑ k ∈ Finset.range L, (ω i k : ℝ) := by
  have hmem := quantile_empiricalMeasureOfFintype_mem_image
    (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) h0 h1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, by rw [empiricalBaseStock_apply, ← hi, leadTimeDemand_apply]; simp⟩

/-- For `target ∈ (0, 1)`, `empiricalBaseStock ω L target` is nonnegative. -/
theorem empiricalBaseStock_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) {target : ℝ} (h0 : 0 < target) (h1 : target < 1) :
    0 ≤ empiricalBaseStock ω L target := by
  obtain ⟨i, hi⟩ := exists_scenario_empiricalBaseStock_eq ω L h0 h1
  rw [hi]
  exact Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg (ω i k)

/-- Monotonicity of `empiricalBaseStock` in the target service probability on `(0, 1)`. -/
theorem monotoneOn_empiricalBaseStock {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) :
    MonotoneOn (empiricalBaseStock ω L) (Set.Ioo 0 1) := by
  rw [empiricalBaseStock_def]
  exact Measure.monotoneOn_quantile _

/-- Coverage of `empiricalBaseStock` instantiated at `newsvendorCriticalFractile h p` for
`0 < h` and `0 < p`. -/
theorem criticalFractile_le_empiricalCdf_empiricalBaseStock {κ : Type*} [Fintype κ] [Nonempty κ]
    (ω : κ → ℕ → ℕ) (L : ℕ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorCriticalFractile h p ≤
      empiricalCdfOfFintype (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L)
        (empiricalBaseStock ω L (newsvendorCriticalFractile h p)) :=
  target_le_empiricalCdf_empiricalBaseStock ω L (newsvendorCriticalFractile_lt_one hh hp)

end

end Papers.arxiv_2312_11273

end
