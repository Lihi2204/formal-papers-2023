module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Order.Interval.Set.ProjIcc

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.FinCases

/-!
# Duopoly Pricing Model with Reference Effects Under Multinomial Logit Demand

This module defines the two-firm dynamic pricing game with memory-based reference prices and
multinomial logit (MNL) choice demand from Section 2 of Guo, Ying, Lavaei, and Shen
(`arXiv:2305.17567v1`, `sec/2_model.tex`), together with the scaled log-revenue gradient and
quantitative box-containment assumptions.

## Main declarations

- `Papers.arxiv_2305_17567.Firm`: two competing firms/products `H` and `L`, with involution
  `Firm.other`.
- `Papers.arxiv_2305_17567.PriceVec`: canonical Euclidean space `EuclideanSpace ℝ Firm` for price
  and reference-price pairs.
- `Papers.arxiv_2305_17567.DuopolyMarket`: duopoly parameters `(a, b, c, pMin, pMax, alpha)`
  with positive sensitivities, positive price lower bound, and non-degenerate memory parameter
  `alpha ∈ [0, 1)`.
- `Papers.arxiv_2305_17567.DuopolyMarket.utility`, `DuopolyMarket.demand`,
  `DuopolyMarket.noPurchaseProb`, `DuopolyMarket.revenue`: MNL consumer utility, market share,
  no-purchase probability, and expected revenue.
- `Papers.arxiv_2305_17567.DuopolyMarket.projPrice`,
  `DuopolyMarket.projPriceVec`, `DuopolyMarket.nextRefPrice`: interval projection and exponential
  smoothing reference-price update.
- `Papers.arxiv_2305_17567.DuopolyMarket.IsSinglePeriodNE` and
  `DuopolyMarket.IsStationaryNE`: constrained single-period pure Nash equilibrium and stationary
  Nash equilibrium.
- `Papers.arxiv_2305_17567.DuopolyMarket.scaledGrad`, `DuopolyMarket.mgBound`,
  `DuopolyMarket.lrConst`, `DuopolyMarket.HasLambertBoxBounds`: scaled partial derivative
  `\label{eq: G_i_def}`, gradient and Lipschitz constants `\label{eq: M_G_l_r}`, and quantitative
  Lambert-$W$ outer box condition `\label{eq: p_bar_bound}`.

## Source correspondence

- Section 2 (`sec/2_model.tex:1-91`): utility, MNL demand, revenue, feasible interval, reference
  price
  update, single-period Nash equilibrium, stationary Nash equilibrium, and
  Lambert-$W$ outer box condition.
- Appendix B (`appendix/appendix_B.tex:24-59`): Lambert-$W$ upper-bound equation.
- Appendix E (`appendix/appendix_E.tex:224-235`): constants `M_G` and `l_r`.

## Formalization Notes

- In `sec/2_model.tex:32`, the memory parameter is written `α ∈ [0, 1]`, whereas `α < 1` is needed
  for reference-price tracking and convergence (used implicitly via `1 / (1 - α)` and `1 / (1 - α²)`
  in `appendix/appendix_E.tex:32` and `appendix/appendix_D.tex:43, 54-58`); `DuopolyMarket`
  enforces `alpha < 1`, and a compiling counterexample for `alpha = 1` is provided in
  `ErrataExamples.lean`.
- In `appendix/appendix_E.tex:233, 265`, the first denominator in `M_G` has a typographical
  subscript `b_H + c_L` instead of `b_H + c_H`; `mgBound` uses the corrected `b_H + c_H`, and a
  compiling counterexample for the literal expression is provided in `ErrataExamples.lean`.
-/

public section

namespace Papers.arxiv_2305_17567

/-- Two competing firms/products $H$ and $L$ in the duopoly market. -/
inductive Firm : Type
  | H : Firm
  | L : Firm
  deriving DecidableEq, Repr, Inhabited

namespace Firm

instance instFintypeFirm : Fintype Firm where
  elems := {.H, .L}
  complete x := by cases x <;> simp

/-- The competing product $-i$ opposite to product $i \in \{H, L\}$. -/
@[expose] def other : Firm → Firm
  | .H => .L
  | .L => .H

/-- Definitional characterization of `Firm.other`. -/
theorem other_def : other = fun i ↦ match i with | .H => .L | .L => .H := by rfl

@[simp]
theorem other_H : other .H = .L := by rfl

@[simp]
theorem other_L : other .L = .H := by rfl

@[simp]
theorem other_other (i : Firm) : other (other i) = i := by
  cases i <;> rfl

/-- Each firm is distinct from its competitor. -/
theorem other_ne (i : Firm) : other i ≠ i := by
  cases i <;> decide

/-- Each firm is distinct from its competitor (symmetric form). -/
theorem ne_other (i : Firm) : i ≠ other i :=
  (other_ne i).symm

/-- Every firm equals either `H` or `L`. -/
theorem eq_H_or_eq_L (i : Firm) : i = .H ∨ i = .L := by
  cases i <;> simp

/-- Every firm equals either `j` or `j.other`. -/
theorem eq_or_eq_other (i j : Firm) : i = j ∨ i = j.other := by
  cases i <;> cases j <;> simp

/-- Sum over both firms in $\{H, L\}$. -/
theorem sum_eq_add (f : Firm → ℝ) : (∑ i : Firm, f i) = f .H + f .L := by
  change (Finset.sum {.H, .L} f) = f .H + f .L
  rw [Finset.sum_pair (by decide)]

/-- Sum over both firms written as `f i + f i.other`. -/
theorem sum_eq_self_add_other (f : Firm → ℝ) (i : Firm) :
    (∑ j : Firm, f j) = f i + f i.other := by
  rw [sum_eq_add]
  cases i <;> simp [add_comm]

end Firm

/-- Canonical 2-dimensional Euclidean space $\mathbb{R}^{\{H, L\}}$ for price and reference-price
vectors, equipped with the standard $\ell_2$ norm. -/
abbrev PriceVec : Type := EuclideanSpace ℝ Firm

/-- Construct a `PriceVec` from its two coordinates `(p_H, p_L)`. -/
noncomputable def mkPriceVec (pH pL : ℝ) : PriceVec :=
  WithLp.toLp 2 (fun i : Firm ↦ match i with | .H => pH | .L => pL)

/-- Definitional equality for `mkPriceVec`. -/
theorem mkPriceVec_def (pH pL : ℝ) :
    mkPriceVec pH pL = WithLp.toLp 2 (fun i : Firm ↦ match i with | .H => pH | .L => pL) := by
  rfl

@[simp]
theorem mkPriceVec_H (pH pL : ℝ) : mkPriceVec pH pL .H = pH := by rfl

@[simp]
theorem mkPriceVec_L (pH pL : ℝ) : mkPriceVec pH pL .L = pL := by rfl

/-- Extensionality for `PriceVec` by its `H` and `L` coordinates. -/
theorem priceVec_ext {p q : PriceVec} (hH : p .H = q .H) (hL : p .L = q .L) : p = q := by
  ext i
  cases i <;> assumption

/-- Squared Euclidean norm of a `PriceVec` expanded in coordinates. -/
theorem priceVec_norm_sq (p : PriceVec) : ‖p‖ ^ 2 = (p .H) ^ 2 + (p .L) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Firm.sum_eq_add, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance between two `PriceVec`s expanded in coordinates. -/
theorem priceVec_sub_norm_sq (p q : PriceVec) :
    ‖p - q‖ ^ 2 = (p .H - q .H) ^ 2 + (p .L - q .L) ^ 2 := by
  rw [priceVec_norm_sq]
  simp

/-- Squared Euclidean distance expanded around firm `i` and its competitor `i.other`. -/
theorem priceVec_sub_norm_sq_firm (p q : PriceVec) (i : Firm) :
    ‖p - q‖ ^ 2 = (p i - q i) ^ 2 + (p i.other - q i.other) ^ 2 := by
  rw [priceVec_sub_norm_sq]
  cases i <;> simp [add_comm]

/-- Update coordinate `i` of a `PriceVec` to `x`. -/
noncomputable def updatePriceVec (p : PriceVec) (i : Firm) (x : ℝ) : PriceVec :=
  WithLp.toLp 2 (Function.update (fun j ↦ p j) i x)

/-- Definitional equality for `updatePriceVec`. -/
theorem updatePriceVec_def (p : PriceVec) (i : Firm) (x : ℝ) :
    updatePriceVec p i x = WithLp.toLp 2 (Function.update (fun j ↦ p j) i x) := by
  rfl

@[simp]
theorem updatePriceVec_self (p : PriceVec) (i : Firm) (x : ℝ) :
    updatePriceVec p i x i = x := by
  simp [updatePriceVec]

@[simp]
theorem updatePriceVec_other (p : PriceVec) (i : Firm) (x : ℝ) :
    updatePriceVec p i x i.other = p i.other := by
  simp [updatePriceVec, Firm.other_ne]

/-- Coordinate evaluation of `updatePriceVec`. -/
theorem updatePriceVec_apply (p : PriceVec) (i j : Firm) (x : ℝ) :
    updatePriceVec p i x j = if j = i then x else p j := by
  rcases Firm.eq_or_eq_other j i with rfl | rfl
  · simp
  · simp [Firm.other_ne]

/-- Parameters of the duopoly competition with memory-based reference effects and MNL demand.
The sensitivity parameters `b i` and `c i` are positive, the feasible price interval
`[pMin, pMax]` lies in `(0, ∞)`, and the reference-price memory factor `alpha` lies in `[0, 1)`.
-/
@[ext]
structure DuopolyMarket : Type where
  /-- Intrinsic product values $a_H, a_L \in \mathbb{R}$. -/
  a : Firm → ℝ
  /-- Price sensitivities $b_H, b_L > 0$. -/
  b : Firm → ℝ
  /-- Reference-price sensitivities $c_H, c_L > 0$. -/
  c : Firm → ℝ
  /-- Price lower bound $\underline{p} > 0$. -/
  pMin : ℝ
  /-- Price upper bound $\overline{p} \ge \underline{p}$. -/
  pMax : ℝ
  /-- Reference-price exponential smoothing memory parameter $\alpha \in [0, 1)$. -/
  alpha : ℝ
  /-- Positivity of price sensitivities. -/
  hb : ∀ i, 0 < b i
  /-- Positivity of reference-price sensitivities. -/
  hc : ∀ i, 0 < c i
  /-- Positivity of the price floor. -/
  hpMin : 0 < pMin
  /-- Non-emptiness of the feasible price interval. -/
  hp : pMin ≤ pMax
  /-- Non-negativity of the memory parameter. -/
  halpha_nonneg : 0 ≤ alpha
  /-- Strict upper bound $\alpha < 1$ required for reference-price adaptation. -/
  halpha_lt : alpha < 1

namespace DuopolyMarket

section CoreModel

variable (m : DuopolyMarket)

/-- Effective combined price-and-reference sensitivity $b_i + c_i > 0$. -/
theorem beta_pos (i : Firm) : 0 < m.b i + m.c i :=
  add_pos (m.hb i) (m.hc i)

/-- The innovation weight $1 - \alpha$ in the reference-price update is strictly positive. -/
theorem one_sub_alpha_pos : 0 < 1 - m.alpha :=
  sub_pos.mpr m.halpha_lt

/-- Swap the roles of products $H$ and $L$ in a `DuopolyMarket`. -/
@[expose] def swap : DuopolyMarket where
  a := fun i ↦ m.a i.other
  b := fun i ↦ m.b i.other
  c := fun i ↦ m.c i.other
  pMin := m.pMin
  pMax := m.pMax
  alpha := m.alpha
  hb := fun i ↦ m.hb i.other
  hc := fun i ↦ m.hc i.other
  hpMin := m.hpMin
  hp := m.hp
  halpha_nonneg := m.halpha_nonneg
  halpha_lt := m.halpha_lt

/-- Definitional equality for `DuopolyMarket.swap`. -/
theorem swap_def :
    m.swap =
      { a := fun i ↦ m.a i.other, b := fun i ↦ m.b i.other, c := fun i ↦ m.c i.other,
        pMin := m.pMin, pMax := m.pMax, alpha := m.alpha,
        hb := fun i ↦ m.hb i.other, hc := fun i ↦ m.hc i.other,
        hpMin := m.hpMin, hp := m.hp,
        halpha_nonneg := m.halpha_nonneg, halpha_lt := m.halpha_lt } := by
  rfl

@[simp] theorem swap_a (i : Firm) : m.swap.a i = m.a i.other := by rfl
@[simp] theorem swap_b (i : Firm) : m.swap.b i = m.b i.other := by rfl
@[simp] theorem swap_c (i : Firm) : m.swap.c i = m.c i.other := by rfl
@[simp] theorem swap_pMin : m.swap.pMin = m.pMin := by rfl
@[simp] theorem swap_pMax : m.swap.pMax = m.pMax := by rfl
@[simp] theorem swap_alpha : m.swap.alpha = m.alpha := by rfl

@[simp]
theorem swap_swap : m.swap.swap = m := by
  ext i <;> simp

/-- Deterministic consumer utility $u_i(p_i, r_i) = a_i - b_i p_i + c_i (r_i - p_i)$. -/
noncomputable def utility (i : Firm) (p r : PriceVec) : ℝ :=
  m.a i - m.b i * p i + m.c i * (r i - p i)

/-- Definitional equality for `utility`. -/
theorem utility_def (i : Firm) (p r : PriceVec) :
    m.utility i p r = m.a i - m.b i * p i + m.c i * (r i - p i) := by
  rfl

/-- Evaluation lemma for `utility`. -/
@[simp]
theorem utility_apply (i : Firm) (p r : PriceVec) :
    m.utility i p r = m.a i - m.b i * p i + m.c i * (r i - p i) := by
  rfl

/-- Alternative algebraic grouping $u_i(p_i, r_i) = a_i - (b_i + c_i) p_i + c_i r_i$. -/
theorem utility_eq_grouped (i : Firm) (p r : PriceVec) :
    m.utility i p r = m.a i - (m.b i + m.c i) * p i + m.c i * r i := by
  simp only [utility_apply]
  ring

/-- Utility evaluated at equal price and reference price: $u_i(p_i, p_i) = a_i - b_i p_i$. -/
theorem utility_self (i : Firm) (p : PriceVec) :
    m.utility i p p = m.a i - m.b i * p i := by
  simp [utility_apply]

/-- Multinomial logit (MNL) demand / market share for product $i$ at price vector `p` and
reference-price vector `r`:
$$d_i(\mathbf{p}, \mathbf{r}) = \frac{\exp(u_i(p_i, r_i))}{1 + \exp(u_i(p_i, r_i)) +
  \exp(u_{-i}(p_{-i}, r_{-i}))}.$$ -/
noncomputable def demand (i : Firm) (p r : PriceVec) : ℝ :=
  Real.exp (m.utility i p r) /
    (1 + Real.exp (m.utility i p r) + Real.exp (m.utility i.other p r))

/-- Definitional equality for `demand`. -/
theorem demand_def (i : Firm) (p r : PriceVec) :
    m.demand i p r =
      Real.exp (m.utility i p r) /
        (1 + Real.exp (m.utility i p r) + Real.exp (m.utility i.other p r)) := by
  rfl

/-- Symmetric form of the MNL denominator $1 + \exp(u_H) + \exp(u_L)$. -/
theorem demand_eq_symm_denom (i : Firm) (p r : PriceVec) :
    m.demand i p r =
      Real.exp (m.utility i p r) /
        (1 + Real.exp (m.utility .H p r) + Real.exp (m.utility .L p r)) := by
  rw [demand_def]
  cases i
  · simp
  · simp [Firm.other]; ring

/-- Positivity of the MNL denominator $1 + \exp(u_i) + \exp(u_{-i}) > 1$. -/
theorem one_lt_demand_denom (i : Firm) (p r : PriceVec) :
    1 < 1 + Real.exp (m.utility i p r) + Real.exp (m.utility i.other p r) := by
  linarith [Real.exp_pos (m.utility i p r), Real.exp_pos (m.utility i.other p r)]

/-- Strict positivity of MNL demand $d_i(\mathbf{p}, \mathbf{r}) > 0$. -/
theorem demand_pos (i : Firm) (p r : PriceVec) : 0 < m.demand i p r :=
  div_pos (Real.exp_pos _) (zero_lt_one.trans (m.one_lt_demand_denom i p r))

/-- MNL demand is strictly less than $1$. -/
theorem demand_lt_one (i : Firm) (p r : PriceVec) : m.demand i p r < 1 := by
  rw [demand_def, div_lt_one (zero_lt_one.trans (m.one_lt_demand_denom i p r))]
  linarith [Real.exp_pos (m.utility i.other p r)]

/-- Sum of both firms' demands is strictly less than $1$. -/
theorem demand_add_other_lt_one (i : Firm) (p r : PriceVec) :
    m.demand i p r + m.demand i.other p r < 1 := by
  rw [demand_def, demand_def, Firm.other_other]
  have hcomm :
      1 + Real.exp (m.utility i.other p r) + Real.exp (m.utility i p r) =
        1 + Real.exp (m.utility i p r) + Real.exp (m.utility i.other p r) := by
    ring
  rw [hcomm, ← add_div, div_lt_one (zero_lt_one.trans (m.one_lt_demand_denom i p r))]
  linarith

/-- No-purchase probability $d_0(\mathbf{p}, \mathbf{r}) = 1 - d_H(\mathbf{p}, \mathbf{r}) -
d_L(\mathbf{p}, \mathbf{r})$. -/
noncomputable def noPurchaseProb (p r : PriceVec) : ℝ :=
  1 - m.demand .H p r - m.demand .L p r

/-- Definitional equality for `noPurchaseProb`. -/
theorem noPurchaseProb_def (p r : PriceVec) :
    m.noPurchaseProb p r = 1 - m.demand .H p r - m.demand .L p r := by
  rfl

/-- Explicit rational formula for the no-purchase probability $d_0(\mathbf{p}, \mathbf{r})$. -/
theorem noPurchaseProb_eq (p r : PriceVec) :
    m.noPurchaseProb p r =
      1 / (1 + Real.exp (m.utility .H p r) + Real.exp (m.utility .L p r)) := by
  rw [noPurchaseProb_def, m.demand_eq_symm_denom .H, m.demand_eq_symm_denom .L]
  have hpos : 0 < 1 + Real.exp (m.utility .H p r) + Real.exp (m.utility .L p r) :=
    zero_lt_one.trans (m.one_lt_demand_denom .H p r)
  field_simp [hpos.ne']
  ring

/-- Strict positivity of the no-purchase probability $d_0(\mathbf{p}, \mathbf{r}) > 0$. -/
theorem noPurchaseProb_pos (p r : PriceVec) : 0 < m.noPurchaseProb p r := by
  rw [noPurchaseProb_eq]
  exact div_pos zero_lt_one (zero_lt_one.trans (m.one_lt_demand_denom .H p r))

/-- Expected single-period revenue $\Pi_i(\mathbf{p}, \mathbf{r}) = p_i \cdot
d_i(\mathbf{p}, \mathbf{r})$. -/
noncomputable def revenue (i : Firm) (p r : PriceVec) : ℝ :=
  p i * m.demand i p r

/-- Definitional equality for `revenue`. -/
theorem revenue_def (i : Firm) (p r : PriceVec) :
    m.revenue i p r = p i * m.demand i p r := by
  rfl

/-- Evaluation lemma for `revenue`. -/
@[simp]
theorem revenue_apply (i : Firm) (p r : PriceVec) :
    m.revenue i p r = p i * m.demand i p r := by
  rfl

/-- Feasible single-product price interval $\mathcal{P} = [\underline{p}, \overline{p}]$. -/
@[expose] def priceInterval : Set ℝ := Set.Icc m.pMin m.pMax

/-- Definitional equality for `priceInterval`. -/
theorem priceInterval_def : m.priceInterval = Set.Icc m.pMin m.pMax := by rfl

@[simp]
theorem mem_priceInterval_iff {x : ℝ} :
    x ∈ m.priceInterval ↔ m.pMin ≤ x ∧ x ≤ m.pMax :=
  Set.mem_Icc

/-- Feasible price box $\mathcal{P}^2 = [\underline{p}, \overline{p}]^2$ in `PriceVec`. -/
@[expose] def priceBox : Set PriceVec := {p : PriceVec | ∀ i, p i ∈ m.priceInterval}

/-- Definitional equality for `priceBox`. -/
theorem priceBox_def : m.priceBox = {p : PriceVec | ∀ i, p i ∈ m.priceInterval} := by rfl

@[simp]
theorem mem_priceBox_iff {p : PriceVec} :
    p ∈ m.priceBox ↔ ∀ i, p i ∈ m.priceInterval :=
  Iff.rfl

/-- Every coordinate of a price vector in $\mathcal{P}^2$ is strictly positive. -/
theorem coord_pos_of_mem_priceBox {p : PriceVec} (hp : p ∈ m.priceBox) (i : Firm) : 0 < p i :=
  lt_of_lt_of_le m.hpMin (hp i).1

/-- Squared $\ell_2$ diameter bound on $\mathcal{P}^2$:
$\|\mathbf{p} - \mathbf{q}\|_2^2 \le 2 (\overline{p} - \underline{p})^2$. -/
theorem priceVec_sub_norm_sq_le_of_mem_priceBox {p q : PriceVec}
    (hp : p ∈ m.priceBox) (hq : q ∈ m.priceBox) :
    ‖p - q‖ ^ 2 ≤ 2 * (m.pMax - m.pMin) ^ 2 := by
  rw [priceVec_sub_norm_sq]
  have hH : (p .H - q .H) ^ 2 ≤ (m.pMax - m.pMin) ^ 2 := by
    have h1 : -(m.pMax - m.pMin) ≤ p .H - q .H := by linarith [(hp .H).1, (hq .H).2]
    have h2 : p .H - q .H ≤ m.pMax - m.pMin := by linarith [(hp .H).2, (hq .H).1]
    nlinarith [sq_nonneg (m.pMax - m.pMin - (p .H - q .H)),
      sq_nonneg (m.pMax - m.pMin + (p .H - q .H))]
  have hL : (p .L - q .L) ^ 2 ≤ (m.pMax - m.pMin) ^ 2 := by
    have h1 : -(m.pMax - m.pMin) ≤ p .L - q .L := by linarith [(hp .L).1, (hq .L).2]
    have h2 : p .L - q .L ≤ m.pMax - m.pMin := by linarith [(hp .L).2, (hq .L).1]
    nlinarith [sq_nonneg (m.pMax - m.pMin - (p .L - q .L)),
      sq_nonneg (m.pMax - m.pMin + (p .L - q .L))]
  linarith

/-- $\ell_2$ diameter bound on $\mathcal{P}^2$:
$\|\mathbf{p} - \mathbf{q}\|_2 \le \sqrt{2} (\overline{p} - \underline{p})$. -/
theorem priceVec_sub_norm_le_of_mem_priceBox {p q : PriceVec}
    (hp : p ∈ m.priceBox) (hq : q ∈ m.priceBox) :
    ‖p - q‖ ≤ Real.sqrt 2 * (m.pMax - m.pMin) := by
  have hsq : ‖p - q‖ ^ 2 ≤ (Real.sqrt 2 * (m.pMax - m.pMin)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact m.priceVec_sub_norm_sq_le_of_mem_priceBox hp hq
  have hrhs : 0 ≤ Real.sqrt 2 * (m.pMax - m.pMin) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr m.hp)
  exact abs_le_of_sq_le_sq' hsq hrhs |>.2

/-- Scalar Euclidean projection $\mathrm{Proj}_{\mathcal{P}}(x)$ onto
$[\underline{p}, \overline{p}]$. -/
noncomputable def projPrice (x : ℝ) : ℝ :=
  (Set.projIcc m.pMin m.pMax m.hp x : ℝ)

/-- Definitional equality for `projPrice`. -/
theorem projPrice_def (x : ℝ) :
    m.projPrice x = (Set.projIcc m.pMin m.pMax m.hp x : ℝ) := by
  rfl

/-- Projected price always belongs to $\mathcal{P} = [\underline{p}, \overline{p}]$. -/
theorem projPrice_mem (x : ℝ) : m.projPrice x ∈ m.priceInterval :=
  (Set.projIcc m.pMin m.pMax m.hp x).2

/-- Projection acts as the identity on $\mathcal{P}$. -/
theorem projPrice_of_mem {x : ℝ} (hx : x ∈ m.priceInterval) : m.projPrice x = x := by
  rw [projPrice_def, Set.projIcc_of_mem m.hp hx]

/-- Projection clamps values below $\underline{p}$ to $\underline{p}$. -/
theorem projPrice_of_le_left {x : ℝ} (hx : x ≤ m.pMin) : m.projPrice x = m.pMin := by
  rw [projPrice_def, Set.projIcc_of_le_left m.hp hx]

/-- Projection clamps values above $\overline{p}$ to $\overline{p}$. -/
theorem projPrice_of_right_le {x : ℝ} (hx : m.pMax ≤ x) : m.projPrice x = m.pMax := by
  rw [projPrice_def, Set.projIcc_of_right_le m.hp hx]

/-- Projection onto $\mathcal{P}$ is non-expansive (1-Lipschitz). -/
theorem abs_projPrice_sub_projPrice_le (x y : ℝ) :
    |m.projPrice x - m.projPrice y| ≤ |x - y| := by
  have h := (LipschitzWith.projIcc m.hp).dist_le_mul x y
  simpa [projPrice_def, Subtype.dist_eq, Real.dist_eq] using h

/-- Non-expansiveness against a feasible point $y \in \mathcal{P}$:
$|\mathrm{Proj}_{\mathcal{P}}(x) - y| \le |x - y|$. -/
theorem abs_projPrice_sub_le_of_mem {x y : ℝ} (hy : y ∈ m.priceInterval) :
    |m.projPrice x - y| ≤ |x - y| := by
  conv_lhs => rw [← m.projPrice_of_mem hy]
  exact m.abs_projPrice_sub_projPrice_le x y

/-- Coordinatewise projection $\mathrm{Proj}_{\mathcal{P}^2}(\mathbf{p})$ onto
$\mathcal{P}^2$. -/
noncomputable def projPriceVec (p : PriceVec) : PriceVec :=
  WithLp.toLp 2 (fun i ↦ m.projPrice (p i))

/-- Definitional equality for `projPriceVec`. -/
theorem projPriceVec_def (p : PriceVec) :
    m.projPriceVec p = WithLp.toLp 2 (fun i ↦ m.projPrice (p i)) := by
  rfl

@[simp]
theorem projPriceVec_apply (p : PriceVec) (i : Firm) :
    m.projPriceVec p i = m.projPrice (p i) := by
  rfl

/-- Coordinatewise projected vector belongs to $\mathcal{P}^2$. -/
theorem projPriceVec_mem (p : PriceVec) : m.projPriceVec p ∈ m.priceBox :=
  fun i ↦ m.projPrice_mem (p i)

/-- Coordinatewise projection fixes every point of $\mathcal{P}^2$. -/
theorem projPriceVec_of_mem {p : PriceVec} (hp : p ∈ m.priceBox) :
    m.projPriceVec p = p := by
  ext i
  exact m.projPrice_of_mem (hp i)

/-- Exponential-smoothing reference price update
$\mathbf{r}^{t+1} = \alpha \mathbf{r}^t + (1 - \alpha) \mathbf{p}^t$. -/
noncomputable def nextRefPrice (r p : PriceVec) : PriceVec :=
  m.alpha • r + (1 - m.alpha) • p

/-- Definitional equality for `nextRefPrice`. -/
theorem nextRefPrice_def (r p : PriceVec) :
    m.nextRefPrice r p = m.alpha • r + (1 - m.alpha) • p := by
  rfl

@[simp]
theorem nextRefPrice_apply (r p : PriceVec) (i : Firm) :
    m.nextRefPrice r p i = m.alpha * r i + (1 - m.alpha) * p i := by
  simp [nextRefPrice_def]

/-- Convex combination preserves membership in $\mathcal{P}^2$. -/
theorem nextRefPrice_mem {r p : PriceVec} (hr : r ∈ m.priceBox) (hp : p ∈ m.priceBox) :
    m.nextRefPrice r p ∈ m.priceBox := by
  intro i
  have h1m : 0 ≤ 1 - m.alpha := m.one_sub_alpha_pos.le
  rw [mem_priceInterval_iff, nextRefPrice_apply]
  constructor
  · nlinarith [m.halpha_nonneg, h1m, (hr i).1, (hp i).1]
  · nlinarith [m.halpha_nonneg, h1m, (hr i).2, (hp i).2]

/-- Single-period constrained pure Nash equilibrium at reference price vector `r`,
instantiated via `GameTheory.IsNashEquilibriumOn`. -/
def IsSinglePeriodNE (r p : PriceVec) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Firm ↦ m.priceInterval)
    (fun i (x : Firm → ℝ) ↦ m.revenue i (WithLp.toLp 2 x) r) (fun i ↦ p i)

/-- Definitional equality for `IsSinglePeriodNE`. -/
theorem isSinglePeriodNE_def (r p : PriceVec) :
    m.IsSinglePeriodNE r p =
      GameTheory.IsNashEquilibriumOn (fun _ : Firm ↦ m.priceInterval)
        (fun i (x : Firm → ℝ) ↦ m.revenue i (WithLp.toLp 2 x) r) (fun i ↦ p i) := by
  rfl

/-- Coordinatewise best-response characterization of `IsSinglePeriodNE`:
$\mathbf{p} \in \mathcal{P}^2$ and for every $i \in \{H, L\}$ and $p_i' \in \mathcal{P}$,
$\Pi_i((p_i', p_{-i}), \mathbf{r}) \le \Pi_i(\mathbf{p}, \mathbf{r})$. -/
theorem isSinglePeriodNE_iff (r p : PriceVec) :
    m.IsSinglePeriodNE r p ↔
      p ∈ m.priceBox ∧
        ∀ i (p' : ℝ), p' ∈ m.priceInterval →
          m.revenue i (updatePriceVec p i p') r ≤ m.revenue i p r := by
  rw [isSinglePeriodNE_def, GameTheory.isNashEquilibriumOn_iff, mem_priceBox_iff]
  rfl

/-- Stationary Nash equilibrium (SNE): a price vector $\mathbf{p}^{\star\star}$ that is a
single-period Nash equilibrium when the reference price equals $\mathbf{p}^{\star\star}$. -/
@[expose] def IsStationaryNE (p : PriceVec) : Prop :=
  m.IsSinglePeriodNE p p

/-- Definitional equality for `IsStationaryNE`. -/
theorem isStationaryNE_def (p : PriceVec) :
    m.IsStationaryNE p = m.IsSinglePeriodNE p p := by
  rfl

/-- Coordinatewise characterization of a stationary Nash equilibrium. -/
theorem isStationaryNE_iff (p : PriceVec) :
    m.IsStationaryNE p ↔
      p ∈ m.priceBox ∧
        ∀ i (p' : ℝ), p' ∈ m.priceInterval →
          m.revenue i (updatePriceVec p i p') p ≤ m.revenue i p p :=
  m.isSinglePeriodNE_iff p p

/-- Scaled partial derivative of the log-revenue:
$$G_i(\mathbf{p}, \mathbf{r}) := \frac{1}{(b_i + c_i) p_i} + d_i(\mathbf{p}, \mathbf{r}) - 1.$$ -/
noncomputable def scaledGrad (i : Firm) (p r : PriceVec) : ℝ :=
  1 / ((m.b i + m.c i) * p i) + m.demand i p r - 1

/-- Definitional equality for `scaledGrad`. -/
theorem scaledGrad_def (i : Firm) (p r : PriceVec) :
    m.scaledGrad i p r = 1 / ((m.b i + m.c i) * p i) + m.demand i p r - 1 := by
  rfl

/-- Evaluation lemma for `scaledGrad`. -/
@[simp]
theorem scaledGrad_apply (i : Firm) (p r : PriceVec) :
    m.scaledGrad i p r = 1 / ((m.b i + m.c i) * p i) + m.demand i p r - 1 := by
  rfl

/-- Upper bound constant $M_G := \max\left\{\frac{1}{(b_H + c_H)\underline{p}},
\frac{1}{(b_L + c_L)\underline{p}}\right\} + 1$ for $|G_i(\mathbf{p}, \mathbf{r})|$ when
$\mathbf{p} \in \mathcal{P}^2$. -/
noncomputable def mgBound : ℝ :=
  max (1 / ((m.b .H + m.c .H) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin)) + 1

/-- Definitional equality for `mgBound`. -/
theorem mgBound_def :
    m.mgBound =
      max (1 / ((m.b .H + m.c .H) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin)) + 1 := by
  rfl

/-- Strict positivity of `mgBound` (in fact $1 < M_G$). -/
theorem one_lt_mgBound : 1 < m.mgBound := by
  rw [mgBound_def]
  have hpos : 0 < 1 / ((m.b .H + m.c .H) * m.pMin) :=
    div_pos zero_lt_one (mul_pos (m.beta_pos .H) m.hpMin)
  linarith [le_max_left (1 / ((m.b .H + m.c .H) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin))]

/-- Strict positivity of `mgBound`. -/
theorem mgBound_pos : 0 < m.mgBound :=
  zero_lt_one.trans m.one_lt_mgBound

/-- Global uniform bound $|G_i(\mathbf{p}, \mathbf{r})| \le M_G$ for $\mathbf{p} \in \mathcal{P}^2$
and arbitrary $\mathbf{r} \in \mathbb{R}^2$. -/
theorem abs_scaledGrad_le_mgBound (i : Firm) {p : PriceVec} (hp : p ∈ m.priceBox)
    (r : PriceVec) :
    |m.scaledGrad i p r| ≤ m.mgBound := by
  rw [scaledGrad_def, mgBound_def]
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hp_pos : 0 < p i := m.coord_pos_of_mem_priceBox hp i
  have hdiv_pos : 0 < 1 / ((m.b i + m.c i) * p i) :=
    div_pos zero_lt_one (mul_pos hβ hp_pos)
  have hdiv_le : 1 / ((m.b i + m.c i) * p i) ≤ 1 / ((m.b i + m.c i) * m.pMin) := by
    exact one_div_le_one_div_of_le (mul_pos hβ m.hpMin) (mul_le_mul_of_nonneg_left (hp i).1 hβ.le)
  have hd_pos : 0 < m.demand i p r := m.demand_pos i p r
  have hd_lt : m.demand i p r < 1 := m.demand_lt_one i p r
  have habs_d : |m.demand i p r - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmax : 1 / ((m.b i + m.c i) * m.pMin) ≤
      max (1 / ((m.b .H + m.c .H) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin)) := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    |1 / ((m.b i + m.c i) * p i) + m.demand i p r - 1|
        = |1 / ((m.b i + m.c i) * p i) + (m.demand i p r - 1)| := by ring_nf
    _ ≤ |1 / ((m.b i + m.c i) * p i)| + |m.demand i p r - 1| := abs_add_le _ _
    _ = 1 / ((m.b i + m.c i) * p i) + |m.demand i p r - 1| := by rw [abs_of_pos hdiv_pos]
    _ ≤ 1 / ((m.b i + m.c i) * m.pMin) + 1 := add_le_add hdiv_le habs_d
    _ ≤ max (1 / ((m.b .H + m.c .H) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin)) + 1 := by
        linarith

/-- Reference-price Lipschitz constant $l_r := \frac{1}{4}\sqrt{c_H^2 + c_L^2}$. -/
noncomputable def lrConst : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt ((m.c .H) ^ 2 + (m.c .L) ^ 2)

/-- Definitional equality for `lrConst`. -/
theorem lrConst_def :
    m.lrConst = (1 / 4 : ℝ) * Real.sqrt ((m.c .H) ^ 2 + (m.c .L) ^ 2) := by
  rfl

/-- Strict positivity of $l_r > 0$. -/
theorem lrConst_pos : 0 < m.lrConst := by
  rw [lrConst_def]
  have hsum : 0 < (m.c .H) ^ 2 + (m.c .L) ^ 2 :=
    add_pos (sq_pos_of_pos (m.hc .H)) (sq_pos_of_pos (m.hc .L))
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsum)

/-- Lambert-$W$ outer upper bound on the stationary Nash equilibrium price of product $i$:
$$\frac{1}{b_i + c_i} + \frac{1}{b_i} W_0\!\left(\frac{b_i}{b_i + c_i}
  \exp\!\left(a_i - \frac{b_i}{b_i + c_i}\right)\right).$$ -/
noncomputable def lambertUpperBound (i : Firm) : ℝ :=
  1 / (m.b i + m.c i) +
    (1 / m.b i) * Real.lambertW
      ((m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i)))

/-- Definitional equality for `lambertUpperBound`. -/
theorem lambertUpperBound_def (i : Firm) :
    m.lambertUpperBound i =
      1 / (m.b i + m.c i) +
        (1 / m.b i) * Real.lambertW
          ((m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i))) := by
  rfl

/-- Strict inequality $\frac{1}{b_i + c_i} < \text{lambertUpperBound}_i$. -/
theorem one_div_beta_lt_lambertUpperBound (i : Firm) :
    1 / (m.b i + m.c i) < m.lambertUpperBound i := by
  rw [lambertUpperBound_def]
  have harg : 0 < (m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i)) :=
    mul_pos (div_pos (m.hb i) (m.beta_pos i)) (Real.exp_pos _)
  have hW : 0 < Real.lambertW
      ((m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i))) :=
    Real.lambertW_pos harg
  linarith [mul_pos (div_pos zero_lt_one (m.hb i)) hW]

/-- Exact fixed-point equation satisfied by `lambertUpperBound`:
$(b_i + c_i) \text{lambertUpperBound}_i - 1 = \exp(a_i - b_i \text{lambertUpperBound}_i)$. -/
theorem lambertUpperBound_sub_eq (i : Firm) :
    (m.b i + m.c i) * m.lambertUpperBound i - 1 =
      Real.exp (m.a i - m.b i * m.lambertUpperBound i) := by
  have hbi : 0 < m.b i := m.hb i
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  set y := (m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i))
  have hy_pos : 0 < y := mul_pos (div_pos hbi hβi) (Real.exp_pos _)
  have hy_ge : -Real.exp (-1) ≤ y := by
    linarith [Real.exp_pos (-1), hy_pos]
  have hW_pos : 0 < Real.lambertW y := Real.lambertW_pos hy_pos
  have hW_ne : Real.lambertW y ≠ 0 := hW_pos.ne'
  have hexp_W : Real.exp (Real.lambertW y) = y / Real.lambertW y :=
    Real.exp_lambertW hy_ge hW_ne
  rw [lambertUpperBound_def]
  have hexp_arg : m.a i - m.b i * (1 / (m.b i + m.c i) + (1 / m.b i) * Real.lambertW y) =
      (m.a i - m.b i / (m.b i + m.c i)) + (-Real.lambertW y) := by
    field_simp [hbi.ne', hβi.ne']
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_neg, hexp_W]
  have hy_ne : y ≠ 0 := hy_pos.ne'
  field_simp [hbi.ne', hβi.ne', hW_ne, hy_ne]
  simp only [y]
  field_simp [hbi.ne', hβi.ne']
  ring

/-- Order characterization of `lambertUpperBound`:
$x < \text{lambertUpperBound}_i \iff (b_i + c_i) x - 1 < \exp(a_i - b_i x)$. -/
theorem lt_lambertUpperBound_iff (i : Firm) {x : ℝ} :
    x < m.lambertUpperBound i ↔
      (m.b i + m.c i) * x - 1 < Real.exp (m.a i - m.b i * x) := by
  have hbi : 0 < m.b i := m.hb i
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  set pMax := m.lambertUpperBound i
  have hpMax_eq := m.lambertUpperBound_sub_eq i
  constructor
  · intro hlt
    have h1 : (m.b i + m.c i) * x - 1 < (m.b i + m.c i) * pMax - 1 := by
      have hmul : (m.b i + m.c i) * x < (m.b i + m.c i) * pMax := mul_lt_mul_of_pos_left hlt hβi
      linarith
    have h2 : Real.exp (m.a i - m.b i * pMax) < Real.exp (m.a i - m.b i * x) := by
      rw [Real.exp_lt_exp]
      have hmul : m.b i * x < m.b i * pMax := mul_lt_mul_of_pos_left hlt hbi
      linarith
    linarith
  · intro hlt
    by_contra hle
    push Not at hle
    have h1 : (m.b i + m.c i) * pMax - 1 ≤ (m.b i + m.c i) * x - 1 := by
      have hmul : (m.b i + m.c i) * pMax ≤ (m.b i + m.c i) * x :=
        mul_le_mul_of_nonneg_left hle hβi.le
      linarith
    have h2 : Real.exp (m.a i - m.b i * x) ≤ Real.exp (m.a i - m.b i * pMax) := by
      rw [Real.exp_le_exp]
      have hmul : m.b i * pMax ≤ m.b i * x := mul_le_mul_of_nonneg_left hle hbi.le
      linarith
    linarith

/-- Sufficient quantitative Lambert-$W$ outer box condition:
$\underline{p} \le \frac{1}{b_i + c_i}$ and $\text{lambertUpperBound}_i \le \overline{p}$ for
both $i \in \{H, L\}$, guaranteeing that $\mathcal{P}^2$ strictly contains the unique stationary
Nash equilibrium in its interior. -/
@[expose] def HasLambertBoxBounds : Prop :=
  (∀ i, m.pMin ≤ 1 / (m.b i + m.c i)) ∧ (∀ i, m.lambertUpperBound i ≤ m.pMax)

/-- Definitional equality for `HasLambertBoxBounds`. -/
theorem hasLambertBoxBounds_def :
    m.HasLambertBoxBounds =
      ((∀ i, m.pMin ≤ 1 / (m.b i + m.c i)) ∧ (∀ i, m.lambertUpperBound i ≤ m.pMax)) := by
  rfl

/-- Logical characterization of `HasLambertBoxBounds`. -/
theorem hasLambertBoxBounds_iff :
    m.HasLambertBoxBounds ↔
      (∀ i, m.pMin ≤ 1 / (m.b i + m.c i)) ∧ (∀ i, m.lambertUpperBound i ≤ m.pMax) :=
  Iff.rfl

/-- Under `HasLambertBoxBounds`, the feasible price interval is non-degenerate
($\underline{p} < \overline{p}$). -/
theorem pMin_lt_pMax_of_hasLambertBoxBounds (hbox : m.HasLambertBoxBounds) :
    m.pMin < m.pMax := by
  calc
    m.pMin ≤ 1 / (m.b .H + m.c .H) := hbox.1 .H
    _ < m.lambertUpperBound .H := m.one_div_beta_lt_lambertUpperBound .H
    _ ≤ m.pMax := hbox.2 .H

end CoreModel

section SwapEquivariance

variable (m : DuopolyMarket)

/-- Swapping `H` and `L` in a `PriceVec`. -/
noncomputable def swapVec (p : PriceVec) : PriceVec :=
  WithLp.toLp 2 (fun i : Firm ↦ p i.other)

/-- Definitional equality for `swapVec`. -/
theorem swapVec_def (p : PriceVec) :
    swapVec p = WithLp.toLp 2 (fun i : Firm ↦ p i.other) := by
  rfl

@[simp]
theorem swapVec_apply (p : PriceVec) (i : Firm) : swapVec p i = p i.other := by rfl

@[simp]
theorem swapVec_swapVec (p : PriceVec) : swapVec (swapVec p) = p := by
  ext i
  simp

@[simp]
theorem swapVec_sub (p q : PriceVec) : swapVec (p - q) = swapVec p - swapVec q := by
  ext i
  simp

@[simp]
theorem swapVec_norm (p : PriceVec) : ‖swapVec p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), priceVec_norm_sq, priceVec_norm_sq]
  simp [add_comm]

theorem swap_utility (i : Firm) (p r : PriceVec) :
    m.swap.utility i (swapVec p) (swapVec r) = m.utility i.other p r := by
  simp [utility_apply]

@[simp]
theorem swap_demand (i : Firm) (p r : PriceVec) :
    m.swap.demand i (swapVec p) (swapVec r) = m.demand i.other p r := by
  simp [demand_def]

theorem swap_scaledGrad (i : Firm) (p r : PriceVec) :
    m.swap.scaledGrad i (swapVec p) (swapVec r) = m.scaledGrad i.other p r := by
  simp [scaledGrad_apply]

theorem swap_mem_priceBox_iff {p : PriceVec} :
    swapVec p ∈ m.swap.priceBox ↔ p ∈ m.priceBox := by
  simp only [mem_priceBox_iff, mem_priceInterval_iff, swapVec_apply, swap_pMin, swap_pMax]
  constructor
  · intro h i
    simpa using h i.other
  · intro h i
    exact h i.other

theorem swap_hasLambertBoxBounds_iff :
    m.swap.HasLambertBoxBounds ↔ m.HasLambertBoxBounds := by
  simp only [hasLambertBoxBounds_iff, swap_pMin, swap_pMax, swap_b, swap_c]
  have hlam : ∀ i, m.swap.lambertUpperBound i = m.lambertUpperBound i.other := fun i ↦ by
    simp [lambertUpperBound_def]
  simp only [hlam]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by simpa using h1 i.other, fun i ↦ by simpa using h2 i.other⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ h1 i.other, fun i ↦ h2 i.other⟩

end SwapEquivariance

end DuopolyMarket

end Papers.arxiv_2305_17567
