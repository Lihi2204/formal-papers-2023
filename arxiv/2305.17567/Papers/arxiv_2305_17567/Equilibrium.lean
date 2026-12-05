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

public import Papers.arxiv_2305_17567.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Demand Calculus and Single-Period Equilibrium Pricing Policy

This module establishes the partial derivatives of MNL demand, single-firm revenue, and
log-revenue, the strict unimodality of single-firm revenue, and the existence and uniqueness of
the constrained single-period Nash equilibrium pricing policy `eqPricingPolicy`
($\mathbf{p}^\star(\mathbf{r})$) from Section 2 and Appendix B of Guo, Ying, Lavaei, and Shen
(`arXiv:2305.17567v1`, `sec/2_model.tex`, `appendix/appendix_B.tex`).

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.hasDerivAt_demand_self`,
  `DuopolyMarket.hasDerivAt_demand_other`, `DuopolyMarket.hasDerivAt_demand_ref_self`,
  `DuopolyMarket.hasDerivAt_demand_ref_other`: partial derivatives of MNL demand.
- `Papers.arxiv_2305_17567.DuopolyMarket.hasDerivAt_revenue_self` and
  `DuopolyMarket.hasDerivAt_log_revenue_self`: derivatives of single-firm revenue and
  log-revenue.
- `Papers.arxiv_2305_17567.DuopolyMarket.unconstrainedBR`,
  `DuopolyMarket.revenue_lt_projPrice_unconstrainedBR`: strict unimodality of single-firm revenue
  and projected best-response characterization.
- `Papers.arxiv_2305_17567.DuopolyMarket.eqPricingPolicy`,
  `DuopolyMarket.existsUnique_isSinglePeriodNE`,
  `DuopolyMarket.existsUnique_singlePeriodFOC`,
  `DuopolyMarket.eqPricingPolicy_mem_Ioo`,
  `DuopolyMarket.eqPricingPolicy_eq_iff_foc`: unique single-period Nash equilibrium policy
  `\label{eq: equilibrium_policy}` and unique first-order system characterization
  `\label{eq: system_ne}` proved via Banach contraction.

## Source correspondence

- Section 2 (`sec/2_model.tex:50-58`): single-period equilibrium pricing policy
  `\label{eq: equilibrium_policy}`.
- Section 3 (`sec/3_learning.tex:30-32`): log-revenue derivative `\label{eq: def_D_i}`.
- Appendix B (`appendix/appendix_B.tex:3-12`): first-order system `\label{eq: system_ne}`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section DemandAndRevenueCalculus

private theorem hasDerivAt_exp_div_add_exp {u : ℝ → ℝ} {u' x C : ℝ}
    (hu : HasDerivAt u u' x) (hC : 0 < C) :
    HasDerivAt (fun t ↦ Real.exp (u t) / (C + Real.exp (u t)))
      (u' * (Real.exp (u x) / (C + Real.exp (u x))) *
        (1 - Real.exp (u x) / (C + Real.exp (u x)))) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (u t)) (Real.exp (u x) * u') x :=
    HasDerivAt.exp hu
  have hden : HasDerivAt (fun t ↦ C + Real.exp (u t)) (Real.exp (u x) * u') x :=
    hexp.const_add C
  have hne : C + Real.exp (u x) ≠ 0 := by positivity
  convert hexp.div hden hne using 1
  field_simp [hne]

private theorem hasDerivAt_const_div_add_exp {v : ℝ → ℝ} {v' x A B : ℝ}
    (hv : HasDerivAt v v' x) (hB : 0 < B) :
    HasDerivAt (fun t ↦ A / (B + Real.exp (v t)))
      (-v' * (A / (B + Real.exp (v x))) *
        (Real.exp (v x) / (B + Real.exp (v x)))) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (v t)) (Real.exp (v x) * v') x :=
    HasDerivAt.exp hv
  have hden : HasDerivAt (fun t ↦ B + Real.exp (v t)) (Real.exp (v x) * v') x :=
    hexp.const_add B
  have hne : B + Real.exp (v x) ≠ 0 := by positivity
  convert (hasDerivAt_const x A).div hden hne using 1
  field_simp [hne]
  ring

variable (m : DuopolyMarket)

private theorem hasDerivAt_utility_self (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.utility i (updatePriceVec p i x) r) (-(m.b i + m.c i)) (p i) := by
  have hfn : (fun x ↦ m.utility i (updatePriceVec p i x) r) =
      fun x ↦ -(m.b i + m.c i) * x + (m.a i + m.c i * r i) := by
    ext x
    simp only [utility_apply, updatePriceVec_self]
    ring
  rw [hfn]
  simpa using ((hasDerivAt_id (p i)).const_mul (-(m.b i + m.c i))).add_const
    (m.a i + m.c i * r i)

private theorem hasDerivAt_utility_other (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.utility i.other (updatePriceVec p i.other x) r)
      (-(m.b i.other + m.c i.other)) (p i.other) := by
  simpa using m.hasDerivAt_utility_self i.other p r

private theorem hasDerivAt_utility_ref_self (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.utility i p (updatePriceVec r i x)) (m.c i) (r i) := by
  have hfn : (fun x ↦ m.utility i p (updatePriceVec r i x)) =
      fun x ↦ m.c i * x + (m.a i - (m.b i + m.c i) * p i) := by
    ext x
    simp only [utility_apply, updatePriceVec_self]
    ring
  rw [hfn]
  simpa using ((hasDerivAt_id (r i)).const_mul (m.c i)).add_const
    (m.a i - (m.b i + m.c i) * p i)

/-- Partial derivative of $d_i(\mathbf{p}, \mathbf{r})$ with respect to own price $p_i$:
$$\frac{\partial d_i(\mathbf{p}, \mathbf{r})}{\partial p_i} =
  -(b_i + c_i) d_i(\mathbf{p}, \mathbf{r}) (1 - d_i(\mathbf{p}, \mathbf{r})).$$ -/
theorem hasDerivAt_demand_self (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.demand i (updatePriceVec p i x) r)
      (-(m.b i + m.c i) * m.demand i p r * (1 - m.demand i p r)) (p i) := by
  set C := 1 + Real.exp (m.utility i.other p r)
  have hC : 0 < C := by positivity
  have hfn : (fun x ↦ m.demand i (updatePriceVec p i x) r) =
      fun x ↦ Real.exp (m.utility i (updatePriceVec p i x) r) /
        (C + Real.exp (m.utility i (updatePriceVec p i x) r)) := by
    ext x
    simp only [demand_def, utility_apply, updatePriceVec_other, C]
    ring
  rw [hfn]
  have h0 := hasDerivAt_exp_div_add_exp (m.hasDerivAt_utility_self i p r) hC
  have hupd : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hval : Real.exp (m.utility i (updatePriceVec p i (p i)) r) /
      (C + Real.exp (m.utility i (updatePriceVec p i (p i)) r)) = m.demand i p r := by
    rw [hupd, demand_def]
    simp only [C]
    ring
  rw [hval] at h0
  exact h0

/-- Partial derivative of $d_i(\mathbf{p}, \mathbf{r})$ with respect to competitor price $p_{-i}$:
$$\frac{\partial d_i(\mathbf{p}, \mathbf{r})}{\partial p_{-i}} =
  (b_{-i} + c_{-i}) d_i(\mathbf{p}, \mathbf{r}) d_{-i}(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_demand_other (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.demand i (updatePriceVec p i.other x) r)
      ((m.b i.other + m.c i.other) * m.demand i p r * m.demand i.other p r) (p i.other) := by
  set A := Real.exp (m.utility i p r)
  set B := 1 + A
  have hB : 0 < B := by positivity
  have hfn : (fun x ↦ m.demand i (updatePriceVec p i.other x) r) =
      fun x ↦ A / (B + Real.exp (m.utility i.other (updatePriceVec p i.other x) r)) := by
    ext x
    have hself : updatePriceVec p i.other x i = p i := by
      rw [updatePriceVec_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h (Firm.ne_other i)
    simp only [demand_def, utility_apply, hself, A, B]
  rw [hfn]
  have h0 := @hasDerivAt_const_div_add_exp _ _ _ A B (m.hasDerivAt_utility_other i p r) hB
  have hupd : updatePriceVec p i.other (p i.other) = p := by
    ext j
    rw [updatePriceVec_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hdi : A / (B + Real.exp (m.utility i.other (updatePriceVec p i.other (p i.other)) r)) =
      m.demand i p r := by
    rw [hupd, demand_def]
  have hdoth :
      Real.exp (m.utility i.other (updatePriceVec p i.other (p i.other)) r) /
        (B + Real.exp (m.utility i.other (updatePriceVec p i.other (p i.other)) r)) =
      m.demand i.other p r := by
    rw [hupd, demand_def, Firm.other_other]
    simp only [A, B]
    ring_nf
  rw [hdi, hdoth] at h0
  convert h0 using 1
  ring

/-- Partial derivative of $d_i(\mathbf{p}, \mathbf{r})$ with respect to own reference price
$r_i$:
$$\frac{\partial d_i(\mathbf{p}, \mathbf{r})}{\partial r_i} =
  c_i d_i(\mathbf{p}, \mathbf{r}) (1 - d_i(\mathbf{p}, \mathbf{r})).$$ -/
theorem hasDerivAt_demand_ref_self (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.demand i p (updatePriceVec r i x))
      (m.c i * m.demand i p r * (1 - m.demand i p r)) (r i) := by
  set C := 1 + Real.exp (m.utility i.other p r)
  have hC : 0 < C := by positivity
  have hfn : (fun x ↦ m.demand i p (updatePriceVec r i x)) =
      fun x ↦ Real.exp (m.utility i p (updatePriceVec r i x)) /
        (C + Real.exp (m.utility i p (updatePriceVec r i x))) := by
    ext x
    simp only [demand_def, utility_apply, updatePriceVec_other, C]
    ring
  rw [hfn]
  have h0 := hasDerivAt_exp_div_add_exp (m.hasDerivAt_utility_ref_self i p r) hC
  have hupd : updatePriceVec r i (r i) = r := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hval : Real.exp (m.utility i p (updatePriceVec r i (r i))) /
      (C + Real.exp (m.utility i p (updatePriceVec r i (r i)))) = m.demand i p r := by
    rw [hupd, demand_def]
    simp only [C]
    ring
  rw [hval] at h0
  exact h0

/-- Partial derivative of $d_i(\mathbf{p}, \mathbf{r})$ with respect to competitor reference
price $r_{-i}$:
$$\frac{\partial d_i(\mathbf{p}, \mathbf{r})}{\partial r_{-i}} =
  -c_{-i} d_i(\mathbf{p}, \mathbf{r}) d_{-i}(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_demand_ref_other (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.demand i p (updatePriceVec r i.other x))
      (-m.c i.other * m.demand i p r * m.demand i.other p r) (r i.other) := by
  set A := Real.exp (m.utility i p r)
  set B := 1 + A
  have hB : 0 < B := by positivity
  have hfn : (fun x ↦ m.demand i p (updatePriceVec r i.other x)) =
      fun x ↦ A / (B + Real.exp (m.utility i.other p (updatePriceVec r i.other x))) := by
    ext x
    have hself : updatePriceVec r i.other x i = r i := by
      rw [updatePriceVec_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h (Firm.ne_other i)
    simp only [demand_def, utility_apply, hself, A, B]
  rw [hfn]
  have h0 :=
    @hasDerivAt_const_div_add_exp _ _ _ A B (m.hasDerivAt_utility_ref_self i.other p r) hB
  have hupd : updatePriceVec r i.other (r i.other) = r := by
    ext j
    rw [updatePriceVec_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hdi : A / (B + Real.exp (m.utility i.other p (updatePriceVec r i.other (r i.other)))) =
      m.demand i p r := by
    rw [hupd, demand_def]
  have hdoth :
      Real.exp (m.utility i.other p (updatePriceVec r i.other (r i.other))) /
        (B + Real.exp (m.utility i.other p (updatePriceVec r i.other (r i.other)))) =
      m.demand i.other p r := by
    rw [hupd, demand_def, Firm.other_other]
    simp only [A, B]
    ring_nf
  rw [hdi, hdoth] at h0
  exact h0

/-- Partial derivative of single-firm revenue $\Pi_i(\mathbf{p}, \mathbf{r})$ with respect to
own price $p_i$ (when $p_i \ne 0$):
$$\frac{\partial \Pi_i(\mathbf{p}, \mathbf{r})}{\partial p_i} =
  (b_i + c_i) \Pi_i(\mathbf{p}, \mathbf{r}) G_i(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_revenue_self (i : Firm) (p r : PriceVec) (hp : p i ≠ 0) :
    HasDerivAt (fun x ↦ m.revenue i (updatePriceVec p i x) r)
      ((m.b i + m.c i) * m.revenue i p r * m.scaledGrad i p r) (p i) := by
  have hfn : (fun x ↦ m.revenue i (updatePriceVec p i x) r) =
      fun x ↦ x * m.demand i (updatePriceVec p i x) r := by
    ext x
    simp [revenue_apply]
  rw [hfn]
  have hmul : HasDerivAt (fun x ↦ x * m.demand i (updatePriceVec p i x) r)
      (1 * m.demand i (updatePriceVec p i (p i)) r +
        p i * (-(m.b i + m.c i) * m.demand i p r * (1 - m.demand i p r))) (p i) :=
    (hasDerivAt_id (p i)).mul (m.hasDerivAt_demand_self i p r)
  have hupdate : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  rw [hupdate] at hmul
  convert hmul using 1
  have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
  simp only [revenue_apply, scaledGrad_apply]
  field_simp [hp, hβ]
  ring

/-- Partial derivative of log-revenue $\log \Pi_i(\mathbf{p}, \mathbf{r})$ with respect to
own price $p_i$ for $p_i > 0$:
$$\frac{\partial \log(\Pi_i(\mathbf{p}, \mathbf{r}))}{\partial p_i} =
  \frac{1}{p_i} + (b_i + c_i) d_i(\mathbf{p}, \mathbf{r}) - (b_i + c_i) =
  (b_i + c_i) G_i(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_log_revenue_self (i : Firm) (p r : PriceVec) (hp : 0 < p i) :
    HasDerivAt (fun x ↦ Real.log (m.revenue i (updatePriceVec p i x) r))
      ((m.b i + m.c i) * m.scaledGrad i p r) (p i) := by
  have hrev_pos : 0 < m.revenue i p r := by
    rw [revenue_apply]
    exact mul_pos hp (m.demand_pos i p r)
  have hupd : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hrev_ne : m.revenue i (updatePriceVec p i (p i)) r ≠ 0 := by
    rw [hupd]
    exact hrev_pos.ne'
  have hlog := (m.hasDerivAt_revenue_self i p r hp.ne').log hrev_ne
  rw [hupd] at hlog
  convert hlog using 1
  field_simp [hrev_pos.ne']

end DemandAndRevenueCalculus

section BestResponseAndEquilibriumPolicy

variable (m : DuopolyMarket)

/-- Auxiliary signed gap $G_i((x, p_{-i}), \mathbf{r})$ as a function of $x > 0$. -/
noncomputable def brGap (i : Firm) (pOther : ℝ) (r : PriceVec) (x : ℝ) : ℝ :=
  m.scaledGrad i (mkPriceVec (if i = .H then x else pOther) (if i = .L then x else pOther)) r

theorem brGap_eq (i : Firm) (pOther : ℝ) (r : PriceVec) (x : ℝ) :
    m.brGap i pOther r x =
      1 / ((m.b i + m.c i) * x) +
        Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other)) - 1 := by
  cases i <;> simp [brGap, scaledGrad_apply, demand_def, utility_apply] <;> ring_nf

theorem brGap_eq_update (i : Firm) (p r : PriceVec) (x : ℝ) :
    m.brGap i (p i.other) r x = m.scaledGrad i (updatePriceVec p i x) r := by
  dsimp [brGap]
  refine congrArg (fun v ↦ m.scaledGrad i v r) ?_
  ext j
  cases i <;> cases j <;> simp [updatePriceVec_apply]

private theorem continuousOn_brGap (i : Firm) (pOther : ℝ) (r : PriceVec) :
    ContinuousOn (m.brGap i pOther r) (Set.Ioi 0) := by
  intro x hx
  have hxpos : 0 < x := hx
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hfn : m.brGap i pOther r = fun t ↦
      1 / ((m.b i + m.c i) * t) +
        Real.exp (m.a i - (m.b i + m.c i) * t + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * t + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other)) - 1 := by
    ext t
    exact m.brGap_eq i pOther r t
  rw [hfn]
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun t ↦ 1 / ((m.b i + m.c i) * t)) x :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hβ hxpos).ne'
  have hu : Continuous (fun t ↦ m.a i - (m.b i + m.c i) * t + m.c i * r i) := by
    fun_prop
  have hexp : Continuous (fun t ↦ Real.exp (m.a i - (m.b i + m.c i) * t + m.c i * r i)) :=
    Real.continuous_exp.comp hu
  have hden_ne : 1 + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) +
      Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
        m.c i.other * r i.other) ≠ 0 := by
    positivity
  have h2 : ContinuousAt
      (fun t ↦ Real.exp (m.a i - (m.b i + m.c i) * t + m.c i * r i) /
        (1 + Real.exp (m.a i - (m.b i + m.c i) * t + m.c i * r i) +
          Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
            m.c i.other * r i.other))) x :=
    hexp.continuousAt.div
      ((continuousAt_const.add hexp.continuousAt).add continuousAt_const) hden_ne
  exact (h1.add h2).sub continuousAt_const

theorem strictAntiOn_brGap (i : Firm) (pOther : ℝ) (r : PriceVec) :
    StrictAntiOn (m.brGap i pOther r) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [m.brGap_eq, m.brGap_eq]
  have hxpos : 0 < x := hx
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hinv : 1 / ((m.b i + m.c i) * y) < 1 / ((m.b i + m.c i) * x) :=
    one_div_lt_one_div_of_lt (mul_pos hβ hxpos) (mul_lt_mul_of_pos_left hxy hβ)
  set C := 1 + Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
    m.c i.other * r i.other)
  have hC : 0 < C := by positivity
  have hu : m.a i - (m.b i + m.c i) * y + m.c i * r i <
      m.a i - (m.b i + m.c i) * x + m.c i * r i := by
    have hmul : (m.b i + m.c i) * x < (m.b i + m.c i) * y := mul_lt_mul_of_pos_left hxy hβ
    linarith
  have hexp_lt : Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) <
      Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) :=
    Real.exp_lt_exp.mpr hu
  have hfrac :
      Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) /
        (C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i)) <
      Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) /
        (C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i)) := by
    have h1 : C / (C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i)) <
        C / (C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i)) :=
      div_lt_div_of_pos_left hC (by positivity) (by linarith)
    have hx_eq :
        Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) /
          (C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i)) =
        1 - C / (C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i)) := by
      have hd : C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) ≠ 0 := by positivity
      field_simp [hd]
      ring
    have hy_eq :
        Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) /
          (C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i)) =
        1 - C / (C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i)) := by
      have hd : C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) ≠ 0 := by positivity
      field_simp [hd]
      ring
    linarith
  have hcomm1 : 1 + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) +
      Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther + m.c i.other * r i.other) =
      C + Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i) := by
    simp only [C]
    ring
  have hcomm2 : 1 + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) +
      Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther + m.c i.other * r i.other) =
      C + Real.exp (m.a i - (m.b i + m.c i) * x + m.c i * r i) := by
    simp only [C]
    ring
  rw [hcomm1, hcomm2]
  linarith

theorem exists_root_brGap (i : Firm) (pOther : ℝ) (r : PriceVec) :
    ∃ x : ℝ, 0 < x ∧ m.brGap i pOther r x = 0 := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  set E0 := Real.exp (m.a i + m.c i * r i)
  have hE0 : 0 < E0 := Real.exp_pos _
  set x1 : ℝ := 1 / (2 * (m.b i + m.c i))
  set x2 : ℝ := 2 * (1 + E0) / (m.b i + m.c i)
  have hx1_pos : 0 < x1 := div_pos zero_lt_one (by positivity)
  have hx2_pos : 0 < x2 := div_pos (by positivity) hβ
  have hx1_lt : x1 < x2 := by
    rw [div_lt_div_iff₀ (by positivity) hβ]
    nlinarith
  have hgap1 : 0 < m.brGap i pOther r x1 := by
    rw [m.brGap_eq]
    have hinv1 : 1 / ((m.b i + m.c i) * x1) = 2 := by
      simp only [x1]
      field_simp [hβ.ne']
    have hterm_pos : 0 <
        Real.exp (m.a i - (m.b i + m.c i) * x1 + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * x1 + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other)) := by
      positivity
    linarith
  have hgap2 : m.brGap i pOther r x2 < 0 := by
    rw [m.brGap_eq]
    have hinv2 : 1 / ((m.b i + m.c i) * x2) = 1 / (2 * (1 + E0)) := by
      simp only [x2]
      field_simp [hβ.ne', (by positivity : (1 + E0) ≠ 0)]
    have hexp_le : Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) ≤ E0 := by
      rw [Real.exp_le_exp]
      have hmul : 0 ≤ (m.b i + m.c i) * x2 := mul_nonneg hβ.le hx2_pos.le
      linarith
    have hterm_le : Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) /
        (1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) +
          Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
            m.c i.other * r i.other)) ≤ E0 / (1 + E0) := by
      have hden_ge : 1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) ≤
          1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other) := by
        linarith [Real.exp_pos (m.a i.other - (m.b i.other + m.c i.other) * pOther +
          m.c i.other * r i.other)]
      have h1 : Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other)) ≤
          Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) /
            (1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
      have h2 : Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * x2 + m.c i * r i)) ≤ E0 / (1 + E0) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
    have hsum_lt : 1 / (2 * (1 + E0)) + E0 / (1 + E0) < 1 := by
      have hpos1 : (0 : ℝ) < 1 + E0 := by positivity
      field_simp [hpos1.ne']
      linarith
    linarith
  have hsub : Set.Icc x1 x2 ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le hx1_pos hz.1
  have hcont : ContinuousOn (m.brGap i pOther r) (Set.Icc x1 x2) :=
    (m.continuousOn_brGap i pOther r).mono hsub
  have hmem0 : (0 : ℝ) ∈ Set.Icc (m.brGap i pOther r x2) (m.brGap i pOther r x1) :=
    ⟨hgap2.le, hgap1.le⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hx1_lt.le hcont hmem0
  exact ⟨x, hsub hxIcc, hx0⟩

/-- Unconstrained single-firm best-response price $p_i^{\mathrm{BR}}(p_{-i}; \mathbf{r}) > 0$,
defined as the unique positive root of $G_i((x, p_{-i}), \mathbf{r}) = 0$. -/
noncomputable def unconstrainedBR (i : Firm) (pOther : ℝ) (r : PriceVec) : ℝ :=
  Classical.choose (m.exists_root_brGap i pOther r)

/-- Positivity of `unconstrainedBR`. -/
theorem unconstrainedBR_pos (i : Firm) (pOther : ℝ) (r : PriceVec) :
    0 < m.unconstrainedBR i pOther r := by
  exact (Classical.choose_spec (m.exists_root_brGap i pOther r)).1

/-- Exact root property `brGap = 0` at `unconstrainedBR`. -/
theorem brGap_unconstrainedBR (i : Firm) (pOther : ℝ) (r : PriceVec) :
    m.brGap i pOther r (m.unconstrainedBR i pOther r) = 0 := by
  exact (Classical.choose_spec (m.exists_root_brGap i pOther r)).2

/-- Strict lower bound $\frac{1}{b_i + c_i} < p_i^{\mathrm{BR}}(p_{-i}; \mathbf{r})$. -/
theorem one_div_beta_lt_unconstrainedBR (i : Firm) (pOther : ℝ) (r : PriceVec) :
    1 / (m.b i + m.c i) < m.unconstrainedBR i pOther r := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hlo_pos : 0 < 1 / (m.b i + m.c i) := div_pos zero_lt_one hβ
  have hgap_lo : 0 < m.brGap i pOther r (1 / (m.b i + m.c i)) := by
    rw [m.brGap_eq]
    have h1 : 1 / ((m.b i + m.c i) * (1 / (m.b i + m.c i))) = 1 := by
      field_simp [hβ.ne']
    rw [h1]
    have hexp_pos : 0 <
        Real.exp (m.a i - (m.b i + m.c i) * (1 / (m.b i + m.c i)) + m.c i * r i) /
          (1 + Real.exp (m.a i - (m.b i + m.c i) * (1 / (m.b i + m.c i)) + m.c i * r i) +
            Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther +
              m.c i.other * r i.other)) := by positivity
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq, m.brGap_unconstrainedBR] at hgap_lo
    exact lt_irrefl 0 hgap_lo
  · have hanti := m.strictAntiOn_brGap i pOther r
      (m.unconstrainedBR_pos i pOther r) hlo_pos hlt
    rw [m.brGap_unconstrainedBR] at hanti
    linarith

/-- First-order condition satisfied by `unconstrainedBR`:
$G_i((p_i^{\mathrm{BR}}(p_{-i}; \mathbf{r}), p_{-i}), \mathbf{r}) = 0$. -/
theorem scaledGrad_unconstrainedBR (i : Firm) (p : PriceVec) (r : PriceVec) :
    m.scaledGrad i (updatePriceVec p i (m.unconstrainedBR i (p i.other) r)) r = 0 := by
  rw [← m.brGap_eq_update]
  exact m.brGap_unconstrainedBR i (p i.other) r

/-- Uniqueness of the positive root of $G_i((x, p_{-i}), \mathbf{r}) = 0$. -/
theorem eq_unconstrainedBR_of_scaledGrad_eq_zero (i : Firm) (p r : PriceVec)
    (hp : 0 < p i) (hgrad : m.scaledGrad i p r = 0) :
    p i = m.unconstrainedBR i (p i.other) r := by
  have hupd : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have h1 : m.brGap i (p i.other) r (p i) = 0 := by
    rw [m.brGap_eq_update, hupd]
    exact hgrad
  have h2 : m.brGap i (p i.other) r (m.unconstrainedBR i (p i.other) r) = 0 :=
    (Classical.choose_spec (m.exists_root_brGap i (p i.other) r)).2
  exact (m.strictAntiOn_brGap i (p i.other) r).injOn hp
    (m.unconstrainedBR_pos i (p i.other) r) (h1.trans h2.symm)

private theorem continuousOn_revenue_self (i : Firm) (p r : PriceVec) :
    ContinuousOn (fun x ↦ m.revenue i (updatePriceVec p i x) r) (Set.Ioi 0) := by
  intro x hx
  have hxpos : 0 < x := hx
  have h := m.hasDerivAt_revenue_self i (updatePriceVec p i x) r (by simp [hxpos.ne'])
  have heq : (fun t ↦ m.revenue i (updatePriceVec p i t) r) =
      fun t ↦ m.revenue i (updatePriceVec (updatePriceVec p i x) i t) r := by
    ext t
    congr 1
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  rw [heq]
  have h' : HasDerivAt (fun t ↦ m.revenue i (updatePriceVec (updatePriceVec p i x) i t) r)
      ((m.b i + m.c i) * m.revenue i (updatePriceVec p i x) r *
        m.scaledGrad i (updatePriceVec p i x) r) x := by
    simpa [updatePriceVec_self] using h
  exact h'.continuousAt.continuousWithinAt

/-- Strict unimodality (left branch): $\Pi_i((x, p_{-i}), \mathbf{r})$ is strictly increasing
on $(0, p_i^{\mathrm{BR}}]$. -/
theorem revenue_strictMonoOn_left (i : Firm) (p r : PriceVec) :
    StrictMonoOn (fun x ↦ m.revenue i (updatePriceVec p i x) r)
      (Set.Ioc 0 (m.unconstrainedBR i (p i.other) r)) := by
  set pStar := m.unconstrainedBR i (p i.other) r
  have hpStar_pos : 0 < pStar := m.unconstrainedBR_pos i (p i.other) r
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 pStar)
    ((m.continuousOn_revenue_self i p r).mono Set.Ioc_subset_Ioi_self) ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hxpos : 0 < x := hx.1
  have hxp : x < pStar := hx.2
  have h0 := m.hasDerivAt_revenue_self i (updatePriceVec p i x) r (by simp [hxpos.ne'])
  have heq : (fun t ↦ m.revenue i (updatePriceVec p i t) r) =
      fun t ↦ m.revenue i (updatePriceVec (updatePriceVec p i x) i t) r := by
    ext t
    congr 1
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hderiv : HasDerivAt (fun t ↦ m.revenue i (updatePriceVec p i t) r)
      ((m.b i + m.c i) * m.revenue i (updatePriceVec p i x) r *
        m.scaledGrad i (updatePriceVec p i x) r) x := by
    rw [heq]
    simpa [updatePriceVec_self] using h0
  rw [hderiv.deriv]
  have hrev_pos : 0 < m.revenue i (updatePriceVec p i x) r := by
    rw [revenue_apply, updatePriceVec_self]
    exact mul_pos hxpos (m.demand_pos i _ r)
  have hgrad_pos : 0 < m.scaledGrad i (updatePriceVec p i x) r := by
    rw [← m.brGap_eq_update]
    have h0' : m.brGap i (p i.other) r pStar = 0 :=
      (Classical.choose_spec (m.exists_root_brGap i (p i.other) r)).2
    rw [← h0']
    exact m.strictAntiOn_brGap i (p i.other) r hxpos hpStar_pos hxp
  exact mul_pos (mul_pos (m.beta_pos i) hrev_pos) hgrad_pos

/-- Strict unimodality (right branch): $\Pi_i((x, p_{-i}), \mathbf{r})$ is strictly decreasing
on $[p_i^{\mathrm{BR}}, \infty)$. -/
theorem revenue_strictAntiOn_right (i : Firm) (p r : PriceVec) :
    StrictAntiOn (fun x ↦ m.revenue i (updatePriceVec p i x) r)
      (Set.Ici (m.unconstrainedBR i (p i.other) r)) := by
  set pStar := m.unconstrainedBR i (p i.other) r
  have hpStar_pos : 0 < pStar := m.unconstrainedBR_pos i (p i.other) r
  refine strictAntiOn_of_deriv_neg (convex_Ici pStar)
    ((m.continuousOn_revenue_self i p r).mono (fun z hz ↦ lt_of_lt_of_le hpStar_pos hz)) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hpx : pStar < x := hx
  have hxpos : 0 < x := lt_trans hpStar_pos hpx
  have h0 := m.hasDerivAt_revenue_self i (updatePriceVec p i x) r (by simp [hxpos.ne'])
  have heq : (fun t ↦ m.revenue i (updatePriceVec p i t) r) =
      fun t ↦ m.revenue i (updatePriceVec (updatePriceVec p i x) i t) r := by
    ext t
    congr 1
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hderiv : HasDerivAt (fun t ↦ m.revenue i (updatePriceVec p i t) r)
      ((m.b i + m.c i) * m.revenue i (updatePriceVec p i x) r *
        m.scaledGrad i (updatePriceVec p i x) r) x := by
    rw [heq]
    simpa [updatePriceVec_self] using h0
  rw [hderiv.deriv]
  have hrev_pos : 0 < m.revenue i (updatePriceVec p i x) r := by
    rw [revenue_apply, updatePriceVec_self]
    exact mul_pos hxpos (m.demand_pos i _ r)
  have hgrad_neg : m.scaledGrad i (updatePriceVec p i x) r < 0 := by
    rw [← m.brGap_eq_update]
    have h0' : m.brGap i (p i.other) r pStar = 0 :=
      (Classical.choose_spec (m.exists_root_brGap i (p i.other) r)).2
    rw [← h0']
    exact m.strictAntiOn_brGap i (p i.other) r hpStar_pos hxpos hpx
  exact mul_neg_of_pos_of_neg (mul_pos (m.beta_pos i) hrev_pos) hgrad_neg

/-- Constrained single-firm best response on $\mathcal{P} = [\underline{p}, \overline{p}]$:
$p_i = \mathrm{Proj}_{\mathcal{P}}(p_i^{\mathrm{BR}}(p_{-i}; \mathbf{r}))$ is the unique
maximizer of $y \mapsto \Pi_i((y, p_{-i}), \mathbf{r})$ over $y \in \mathcal{P}$. -/
theorem revenue_lt_projPrice_unconstrainedBR (i : Firm) (p r : PriceVec) {y : ℝ}
    (hy : y ∈ m.priceInterval)
    (hne : y ≠ m.projPrice (m.unconstrainedBR i (p i.other) r)) :
    m.revenue i (updatePriceVec p i y) r <
      m.revenue i (updatePriceVec p i (m.projPrice (m.unconstrainedBR i (p i.other) r))) r := by
  set pStar := m.unconstrainedBR i (p i.other) r
  have hpStar_pos : 0 < pStar := m.unconstrainedBR_pos i (p i.other) r
  have hy_pos : 0 < y := lt_of_lt_of_le m.hpMin hy.1
  have hpMax_pos : 0 < m.pMax := lt_of_lt_of_le m.hpMin m.hp
  by_cases h1 : pStar ≤ m.pMin
  · have hproj : m.projPrice pStar = m.pMin := m.projPrice_of_le_left h1
    rw [hproj] at hne ⊢
    have hy_gt : m.pMin < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
    exact m.revenue_strictAntiOn_right i p r h1 (le_trans h1 hy.1) hy_gt
  · push Not at h1
    by_cases h2 : m.pMax ≤ pStar
    · have hproj : m.projPrice pStar = m.pMax := m.projPrice_of_right_le h2
      rw [hproj] at hne ⊢
      have hy_lt : y < m.pMax := lt_of_le_of_ne hy.2 hne
      exact m.revenue_strictMonoOn_left i p r ⟨hy_pos, le_trans hy.2 h2⟩
        ⟨hpMax_pos, h2⟩ hy_lt
    · push Not at h2
      have hmem : pStar ∈ m.priceInterval := ⟨h1.le, h2.le⟩
      have hproj : m.projPrice pStar = pStar := m.projPrice_of_mem hmem
      rw [hproj] at hne ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact m.revenue_strictMonoOn_left i p r ⟨hy_pos, hlt.le⟩ ⟨hpStar_pos, le_rfl⟩ hlt
      · exact m.revenue_strictAntiOn_right i p r le_rfl hgt.le hgt

/-- Characterization of single-period Nash equilibrium via projected best responses. -/
theorem isSinglePeriodNE_iff_eq_projPrice (r p : PriceVec) :
    m.IsSinglePeriodNE r p ↔
      ∀ i : Firm, p i = m.projPrice (m.unconstrainedBR i (p i.other) r) := by
  rw [m.isSinglePeriodNE_iff]
  constructor
  · rintro ⟨hpbox, hopt⟩ i
    by_contra hne
    have hmem : m.projPrice (m.unconstrainedBR i (p i.other) r) ∈ m.priceInterval :=
      m.projPrice_mem _
    have hlt := m.revenue_lt_projPrice_unconstrainedBR i p r (hpbox i) hne
    have hupdate : updatePriceVec p i (p i) = p := by
      ext j
      rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
    rw [hupdate] at hlt
    linarith [hopt i _ hmem]
  · intro heq
    refine ⟨fun i ↦ ?_, fun i y hy ↦ ?_⟩
    · rw [heq i]
      exact m.projPrice_mem _
    · by_cases hy_eq : y = p i
      · subst hy_eq
        have hupdate : updatePriceVec p i (p i) = p := by
          ext j
          rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
        rw [hupdate]
      · have hne' : y ≠ m.projPrice (m.unconstrainedBR i (p i.other) r) := by
          rwa [← heq i]
        have hlt := m.revenue_lt_projPrice_unconstrainedBR i p r hy hne'
        have hupdate :
            updatePriceVec p i (m.projPrice (m.unconstrainedBR i (p i.other) r)) = p := by
          ext k
          rcases Firm.eq_or_eq_other k i with rfl | rfl
          · simp [heq k]
          · simp
        rw [hupdate] at hlt
        exact hlt.le

private theorem one_sub_exp_mul_le {ρ z : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * (1 - Real.exp (-z)) ≤ 1 - Real.exp (-(ρ * z)) := by
  have h1m : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hsum : ρ + (1 - ρ) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hρ0 h1m (Real.exp_pos (-z)).le
    zero_le_one hsum
  rw [Real.one_rpow, mul_one, ← Real.exp_mul] at hgm
  have hexp_eq : -z * ρ = -(ρ * z) := by ring
  rw [hexp_eq] at hgm
  linarith

private noncomputable def brContractionFactor (i : Firm) (r : PriceVec) : ℝ :=
  let E := Real.exp (m.a i.other + m.c i.other * r i.other)
  E / (1 + E)

private theorem brContractionFactor_pos (i : Firm) (r : PriceVec) :
    0 < m.brContractionFactor i r := by
  dsimp [brContractionFactor]
  positivity

private theorem brContractionFactor_lt_one (i : Firm) (r : PriceVec) :
    m.brContractionFactor i r < 1 := by
  dsimp [brContractionFactor]
  set E := Real.exp (m.a i.other + m.c i.other * r i.other)
  rw [div_lt_one (by positivity)]
  linarith

private theorem unconstrainedBR_strictMono_and_lip (i : Firm) (r : PriceVec)
    {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hp12 : p1 < p2) :
    m.unconstrainedBR i p1 r < m.unconstrainedBR i p2 r ∧
      (m.b i + m.c i) * (m.unconstrainedBR i p2 r - m.unconstrainedBR i p1 r) <
        m.brContractionFactor i r * (m.b i.other + m.c i.other) * (p2 - p1) := by
  set y1 := m.unconstrainedBR i p1 r
  set y2 := m.unconstrainedBR i p2 r
  have hy1_pos : 0 < y1 := m.unconstrainedBR_pos i p1 r
  have hy2_pos : 0 < y2 := m.unconstrainedBR_pos i p2 r
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  have hβo : 0 < m.b i.other + m.c i.other := m.beta_pos i.other
  set Ei1 := Real.exp (m.a i - (m.b i + m.c i) * y1 + m.c i * r i)
  set Ei2 := Real.exp (m.a i - (m.b i + m.c i) * y2 + m.c i * r i)
  set Eo1 := Real.exp (m.a i.other - (m.b i.other + m.c i.other) * p1 + m.c i.other * r i.other)
  set Eo2 := Real.exp (m.a i.other - (m.b i.other + m.c i.other) * p2 + m.c i.other * r i.other)
  have hEo_lt : Eo2 < Eo1 := by
    rw [Real.exp_lt_exp]
    have hmul : (m.b i.other + m.c i.other) * p1 < (m.b i.other + m.c i.other) * p2 :=
      mul_lt_mul_of_pos_left hp12 hβo
    linarith
  have hgap1 : m.brGap i p1 r y1 = 0 :=
    (Classical.choose_spec (m.exists_root_brGap i p1 r)).2
  have hgap2 : m.brGap i p2 r y2 = 0 :=
    (Classical.choose_spec (m.exists_root_brGap i p2 r)).2
  have hy_lt : y1 < y2 := by
    have hgap2_y1 : 0 < m.brGap i p2 r y1 := by
      rw [m.brGap_eq, ← hgap1, m.brGap_eq]
      have h1 : Ei1 / (1 + Ei1 + Eo1) < Ei1 / (1 + Ei1 + Eo2) :=
        div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hgap2] at hgap2_y1
      exact lt_irrefl 0 hgap2_y1
    · have hanti := m.strictAntiOn_brGap i p2 r hy2_pos hy1_pos hlt
      rw [hgap2] at hanti
      linarith
  refine ⟨hy_lt, ?_⟩
  rw [m.brGap_eq] at hgap1 hgap2
  have heq1 : Ei1 / (1 + Ei1 + Eo1) = 1 - 1 / ((m.b i + m.c i) * y1) := by linarith
  have heq2 : Ei2 / (1 + Ei2 + Eo2) = 1 - 1 / ((m.b i + m.c i) * y2) := by linarith
  have hfrac_lt : Ei1 / (1 + Ei1 + Eo1) < Ei2 / (1 + Ei2 + Eo2) := by
    have hinv_lt : 1 / ((m.b i + m.c i) * y2) < 1 / ((m.b i + m.c i) * y1) :=
      one_div_lt_one_div_of_lt (mul_pos hβi hy1_pos) (mul_lt_mul_of_pos_left hy_lt hβi)
    linarith
  have hcross : Ei1 * (1 + Ei2 + Eo2) < Ei2 * (1 + Ei1 + Eo1) := by
    rwa [div_lt_div_iff₀ (by positivity) (by positivity)] at hfrac_lt
  have hsub_exp : Ei1 - Ei2 < Ei2 * Eo1 - Ei1 * Eo2 := by linarith
  have hEi2_eq : Ei2 = Ei1 * Real.exp (-((m.b i + m.c i) * (y2 - y1))) := by
    simp only [Ei1, Ei2, ← Real.exp_add]
    congr 1
    ring
  have hEo2_eq : Eo2 = Eo1 * Real.exp (-((m.b i.other + m.c i.other) * (p2 - p1))) := by
    simp only [Eo1, Eo2, ← Real.exp_add]
    congr 1
    ring
  rw [hEi2_eq, hEo2_eq] at hsub_exp
  set dy := (m.b i + m.c i) * (y2 - y1)
  set dp := (m.b i.other + m.c i.other) * (p2 - p1)
  have hEi1_pos : 0 < Ei1 := Real.exp_pos _
  have hstep1 : 1 - Real.exp (-dy) < Eo1 * (Real.exp (-dy) - Real.exp (-dp)) := by
    have hmul : Ei1 * (1 - Real.exp (-dy)) <
        Ei1 * (Eo1 * (Real.exp (-dy) - Real.exp (-dp))) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul hEi1_pos.le
  have hstep2 : (1 + Eo1) * (1 - Real.exp (-dy)) < Eo1 * (1 - Real.exp (-dp)) := by
    linarith
  have hEo1_le : Eo1 ≤ Real.exp (m.a i.other + m.c i.other * r i.other) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hrho_ge : Eo1 / (1 + Eo1) ≤ m.brContractionFactor i r := by
    dsimp [brContractionFactor]
    set Emax := Real.exp (m.a i.other + m.c i.other * r i.other)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1m_dp_pos : 0 < 1 - Real.exp (-dp) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hβo (sub_pos.mpr hp12))
  have hstep3 : 1 - Real.exp (-dy) <
      m.brContractionFactor i r * (1 - Real.exp (-dp)) := by
    have hdiv : 1 - Real.exp (-dy) < (Eo1 / (1 + Eo1)) * (1 - Real.exp (-dp)) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le hdiv (mul_le_mul_of_nonneg_right hrho_ge h1m_dp_pos.le)
  have hstep4 : m.brContractionFactor i r * (1 - Real.exp (-dp)) ≤
      1 - Real.exp (-(m.brContractionFactor i r * dp)) :=
    one_sub_exp_mul_le (m.brContractionFactor_pos i r).le
      (m.brContractionFactor_lt_one i r).le
  have hexp_cmp : Real.exp (-(m.brContractionFactor i r * dp)) < Real.exp (-dy) := by
    linarith
  rw [Real.exp_lt_exp] at hexp_cmp
  linarith [show dy = (m.b i + m.c i) * (y2 - y1) from rfl,
    show dp = (m.b i.other + m.c i.other) * (p2 - p1) from rfl]

private theorem abs_unconstrainedBR_sub_le_of_nonneg (i : Firm) (r : PriceVec)
    {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    (m.b i + m.c i) * |m.unconstrainedBR i p1 r - m.unconstrainedBR i p2 r| ≤
      m.brContractionFactor i r * (m.b i.other + m.c i.other) * |p1 - p2| := by
  rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
  · have hmono := m.unconstrainedBR_strictMono_and_lip i r hp1 hlt
    have hy_pos : 0 < m.unconstrainedBR i p2 r - m.unconstrainedBR i p1 r := sub_pos.mpr hmono.1
    have hp_pos : 0 < p2 - p1 := sub_pos.mpr hlt
    rw [abs_sub_comm, abs_of_pos hy_pos, abs_sub_comm p1 p2, abs_of_pos hp_pos]
    exact hmono.2.le
  · simp
  · have hmono := m.unconstrainedBR_strictMono_and_lip i r hp2 hgt
    have hy_pos : 0 < m.unconstrainedBR i p1 r - m.unconstrainedBR i p2 r := sub_pos.mpr hmono.1
    have hp_pos : 0 < p1 - p2 := sub_pos.mpr hgt
    rw [abs_of_pos hy_pos, abs_of_pos hp_pos]
    exact hmono.2.le

private theorem abs_proj_unconstrainedBR_sub_le (i : Firm) (r : PriceVec)
    {p1 p2 : ℝ} (hp1 : p1 ∈ m.priceInterval) (hp2 : p2 ∈ m.priceInterval) :
    (m.b i + m.c i) *
      |m.projPrice (m.unconstrainedBR i p1 r) - m.projPrice (m.unconstrainedBR i p2 r)| ≤
      m.brContractionFactor i r * (m.b i.other + m.c i.other) * |p1 - p2| := by
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  have hproj_lip :
      |m.projPrice (m.unconstrainedBR i p1 r) - m.projPrice (m.unconstrainedBR i p2 r)| ≤
        |m.unconstrainedBR i p1 r - m.unconstrainedBR i p2 r| :=
    m.abs_projPrice_sub_projPrice_le _ _
  calc
    (m.b i + m.c i) *
        |m.projPrice (m.unconstrainedBR i p1 r) - m.projPrice (m.unconstrainedBR i p2 r)|
        ≤ (m.b i + m.c i) * |m.unconstrainedBR i p1 r - m.unconstrainedBR i p2 r| :=
      mul_le_mul_of_nonneg_left hproj_lip hβi.le
    _ ≤ m.brContractionFactor i r * (m.b i.other + m.c i.other) * |p1 - p2| :=
      m.abs_unconstrainedBR_sub_le_of_nonneg i r
        (lt_of_lt_of_le m.hpMin hp1.1).le (lt_of_lt_of_le m.hpMin hp2.1).le

private noncomputable def roundTripBR (r : PriceVec) (x : Set.Icc m.pMin m.pMax) :
    Set.Icc m.pMin m.pMax :=
  ⟨m.projPrice (m.unconstrainedBR .H
    (m.projPrice (m.unconstrainedBR .L x.1 r)) r), m.projPrice_mem _⟩

private theorem contractingWith_roundTripBR (r : PriceVec) :
    ∃ K : NNReal, ContractingWith K (m.roundTripBR r) := by
  set rhoH := m.brContractionFactor .H r
  set rhoL := m.brContractionFactor .L r
  have hrhoH_pos : 0 < rhoH := m.brContractionFactor_pos .H r
  have hrhoL_pos : 0 < rhoL := m.brContractionFactor_pos .L r
  have hrhoH_lt : rhoH < 1 := m.brContractionFactor_lt_one .H r
  have hrhoL_lt : rhoL < 1 := m.brContractionFactor_lt_one .L r
  have hK_nonneg : 0 ≤ rhoH * rhoL := mul_nonneg hrhoH_pos.le hrhoL_pos.le
  have hK_lt : rhoH * rhoL < 1 := by
    have h1 : rhoH * rhoL ≤ rhoH * 1 := mul_le_mul_of_nonneg_left hrhoL_lt.le hrhoH_pos.le
    linarith
  set K : NNReal := ⟨rhoH * rhoL, hK_nonneg⟩
  refine ⟨K, ⟨hK_lt, fun x y ↦ ?_⟩⟩
  rw [edist_dist, edist_dist]
  have hdist_le : dist (m.roundTripBR r x) (m.roundTripBR r y) ≤
      (rhoH * rhoL) * dist x y := by
    simp only [Subtype.dist_eq, Real.dist_eq, roundTripBR]
    set z1 := m.projPrice (m.unconstrainedBR .L x.1 r)
    set z2 := m.projPrice (m.unconstrainedBR .L y.1 r)
    have hz1 : z1 ∈ m.priceInterval := m.projPrice_mem _
    have hz2 : z2 ∈ m.priceInterval := m.projPrice_mem _
    have hH := m.abs_proj_unconstrainedBR_sub_le .H r hz1 hz2
    have hL := m.abs_proj_unconstrainedBR_sub_le .L r x.2 y.2
    simp only [Firm.other_H, Firm.other_L] at hH hL
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
    have h1 : |m.projPrice (m.unconstrainedBR .H z1 r) -
        m.projPrice (m.unconstrainedBR .H z2 r)| ≤
        (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) * |z1 - z2| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβH]
      linarith
    have h2 : |z1 - z2| ≤ (rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβL]
      linarith
    have h3 : (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) *
        ((rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1|) =
        (rhoH * rhoL) * |x.1 - y.1| := by
      field_simp [hβH.ne', hβL.ne']
    have hcoeff_nonneg : 0 ≤ rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H) := by positivity
    calc
      |m.projPrice (m.unconstrainedBR .H z1 r) - m.projPrice (m.unconstrainedBR .H z2 r)|
          ≤ (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) * |z1 - z2| := h1
      _ ≤ (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) *
            ((rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1|) :=
          mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
      _ = (rhoH * rhoL) * |x.1 - y.1| := h3
  have hK_eq : (↑K : ENNReal) = ENNReal.ofReal (rhoH * rhoL) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [hK_eq, ← ENNReal.ofReal_mul hK_nonneg]
  exact ENNReal.ofReal_le_ofReal hdist_le

/-- Existence and uniqueness of the constrained single-period pure Nash equilibrium
$\mathbf{p}^\star(\mathbf{r})$ for every reference price vector $\mathbf{r} \in \mathbb{R}^2$. -/
theorem existsUnique_isSinglePeriodNE (r : PriceVec) :
    ∃! p : PriceVec, m.IsSinglePeriodNE r p := by
  have hne : Nonempty (Set.Icc m.pMin m.pMax) := ⟨⟨m.pMin, Set.left_mem_Icc.mpr m.hp⟩⟩
  have hcs : CompleteSpace (Set.Icc m.pMin m.pMax) := isClosed_Icc.completeSpace_coe
  obtain ⟨K, hcontr⟩ := m.contractingWith_roundTripBR r
  set xH := hcontr.fixedPoint (m.roundTripBR r)
  have hxH_fp : m.roundTripBR r xH = xH := hcontr.fixedPoint_isFixedPt
  set pH : ℝ := xH.1
  set pL : ℝ := m.projPrice (m.unconstrainedBR .L pH r)
  refine ⟨mkPriceVec pH pL, ?_, ?_⟩
  · change m.IsSinglePeriodNE r (mkPriceVec pH pL)
    rw [m.isSinglePeriodNE_iff_eq_projPrice]
    intro i
    cases i
    · simp only [mkPriceVec_H, mkPriceVec_L, Firm.other_H]
      exact (congrArg Subtype.val hxH_fp).symm
    · simp only [mkPriceVec_H, mkPriceVec_L, Firm.other_L, pL]
  · intro q hq
    rw [m.isSinglePeriodNE_iff_eq_projPrice] at hq
    have hqH : q .H = m.projPrice (m.unconstrainedBR .H (q .L) r) := by
      simpa using hq .H
    have hqL : q .L = m.projPrice (m.unconstrainedBR .L (q .H) r) := by
      simpa using hq .L
    have hqH_mem : q .H ∈ Set.Icc m.pMin m.pMax := by
      rw [hqH]
      exact m.projPrice_mem _
    have hq_fp : Function.IsFixedPt (m.roundTripBR r) ⟨q .H, hqH_mem⟩ := by
      ext
      simp only [roundTripBR]
      rw [← hqL, ← hqH]
    have hqH_eq : q .H = pH :=
      congrArg Subtype.val (hcontr.fixedPoint_unique hq_fp)
    have hqL_eq : q .L = pL := by
      rw [hqL, hqH_eq]
    exact priceVec_ext (by simpa using hqH_eq) (by simpa using hqL_eq)

/-- Single-period equilibrium pricing policy $\mathbf{p}^\star(\mathbf{r})$. -/
noncomputable def eqPricingPolicy (r : PriceVec) : PriceVec :=
  Classical.choose (m.existsUnique_isSinglePeriodNE r)

/-- The equilibrium pricing policy $\mathbf{p}^\star(\mathbf{r})$ is a single-period Nash
equilibrium at reference price $\mathbf{r}$. -/
theorem isSinglePeriodNE_eqPricingPolicy (r : PriceVec) :
    m.IsSinglePeriodNE r (m.eqPricingPolicy r) := by
  exact (Classical.choose_spec (m.existsUnique_isSinglePeriodNE r)).1

/-- Uniqueness characterization: any single-period Nash equilibrium at $\mathbf{r}$ equals
$\mathbf{p}^\star(\mathbf{r})$. -/
theorem eq_eqPricingPolicy_of_isSinglePeriodNE {r p : PriceVec}
    (hp : m.IsSinglePeriodNE r p) : p = m.eqPricingPolicy r := by
  exact (Classical.choose_spec (m.existsUnique_isSinglePeriodNE r)).2 p hp

/-- The equilibrium pricing policy always takes values in $\mathcal{P}^2$. -/
theorem eqPricingPolicy_mem_priceBox (r : PriceVec) :
    m.eqPricingPolicy r ∈ m.priceBox := by
  exact ((m.isSinglePeriodNE_iff r _).mp (m.isSinglePeriodNE_eqPricingPolicy r)).1

private theorem eqPricingPolicy_interior_eq (r : PriceVec) (i : Firm)
    (hint : m.eqPricingPolicy r i ∈ Set.Ioo m.pMin m.pMax) :
    m.eqPricingPolicy r i =
      1 / ((m.b i + m.c i) * (1 - m.demand i (m.eqPricingPolicy r) r)) := by
  have hproj : m.eqPricingPolicy r i =
      m.projPrice (m.unconstrainedBR i ((m.eqPricingPolicy r) i.other) r) :=
    (m.isSinglePeriodNE_iff_eq_projPrice r _).mp (m.isSinglePeriodNE_eqPricingPolicy r) i
  have hbr_eq : m.unconstrainedBR i ((m.eqPricingPolicy r) i.other) r = m.eqPricingPolicy r i :=
    Set.eq_of_coe_projIcc_eq (by simpa [projPrice_def] using hproj.symm) hint
  have hgrad := m.scaledGrad_unconstrainedBR i (m.eqPricingPolicy r) r
  have hupd : updatePriceVec (m.eqPricingPolicy r) i
      (m.unconstrainedBR i ((m.eqPricingPolicy r) i.other) r) = m.eqPricingPolicy r := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl
    · simp [hbr_eq]
    · simp
  rw [hupd, scaledGrad_apply] at hgrad
  have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
  have hp_pos : 0 < m.eqPricingPolicy r i := lt_trans m.hpMin hint.1
  have hmul_eq : m.eqPricingPolicy r i * ((m.b i + m.c i) *
      (1 - m.demand i (m.eqPricingPolicy r) r)) = 1 := by
    field_simp [hβ, hp_pos.ne'] at hgrad ⊢
    linarith
  exact eq_one_div_of_mul_eq_one_left hmul_eq

private theorem scaledGrad_eq_zero_iff_foc (i : Firm) (p r : PriceVec) (hp : 0 < p i) :
    m.scaledGrad i p r = 0 ↔
      p i = 1 / ((m.b i + m.c i) * (1 - m.demand i p r)) := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have h1m : 0 < 1 - m.demand i p r := sub_pos.mpr (m.demand_lt_one i p r)
  rw [scaledGrad_apply]
  constructor
  · intro hgrad
    have hmul : p i * ((m.b i + m.c i) * (1 - m.demand i p r)) = 1 := by
      field_simp [hβ.ne', hp.ne'] at hgrad ⊢
      linarith
    exact eq_one_div_of_mul_eq_one_left hmul
  · intro heq
    field_simp [hβ.ne', hp.ne', h1m.ne'] at heq ⊢
    linarith

private noncomputable def roundTripUnconstrainedBR (r : PriceVec) (x : Set.Ici (0 : ℝ)) :
    Set.Ici (0 : ℝ) :=
  ⟨m.unconstrainedBR .H (m.unconstrainedBR .L x.1 r) r, (m.unconstrainedBR_pos .H _ r).le⟩

private theorem contractingWith_roundTripUnconstrainedBR (r : PriceVec) :
    ∃ K : NNReal, ContractingWith K (m.roundTripUnconstrainedBR r) := by
  set rhoH := m.brContractionFactor .H r
  set rhoL := m.brContractionFactor .L r
  have hrhoH_pos : 0 < rhoH := m.brContractionFactor_pos .H r
  have hrhoL_pos : 0 < rhoL := m.brContractionFactor_pos .L r
  have hrhoH_lt : rhoH < 1 := m.brContractionFactor_lt_one .H r
  have hrhoL_lt : rhoL < 1 := m.brContractionFactor_lt_one .L r
  have hK_nonneg : 0 ≤ rhoH * rhoL := mul_nonneg hrhoH_pos.le hrhoL_pos.le
  have hK_lt : rhoH * rhoL < 1 := by
    have h1 : rhoH * rhoL ≤ rhoH * 1 := mul_le_mul_of_nonneg_left hrhoL_lt.le hrhoH_pos.le
    linarith
  set K : NNReal := ⟨rhoH * rhoL, hK_nonneg⟩
  refine ⟨K, ⟨hK_lt, fun x y ↦ ?_⟩⟩
  rw [edist_dist, edist_dist]
  have hdist_le : dist (m.roundTripUnconstrainedBR r x) (m.roundTripUnconstrainedBR r y) ≤
      (rhoH * rhoL) * dist x y := by
    simp only [Subtype.dist_eq, Real.dist_eq, roundTripUnconstrainedBR]
    set z1 := m.unconstrainedBR .L x.1 r
    set z2 := m.unconstrainedBR .L y.1 r
    have hH := m.abs_unconstrainedBR_sub_le_of_nonneg .H r
      (m.unconstrainedBR_pos .L x.1 r).le (m.unconstrainedBR_pos .L y.1 r).le
    have hL := m.abs_unconstrainedBR_sub_le_of_nonneg .L r x.2 y.2
    simp only [Firm.other_H, Firm.other_L] at hH hL
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
    have h1 : |m.unconstrainedBR .H z1 r - m.unconstrainedBR .H z2 r| ≤
        (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) * |z1 - z2| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβH]
      linarith
    have h2 : |z1 - z2| ≤ (rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβL]
      linarith
    have h3 : (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) *
        ((rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1|) =
        (rhoH * rhoL) * |x.1 - y.1| := by
      field_simp [hβH.ne', hβL.ne']
    have hcoeff_nonneg : 0 ≤ rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H) := by positivity
    calc
      |m.unconstrainedBR .H z1 r - m.unconstrainedBR .H z2 r|
          ≤ (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) * |z1 - z2| := h1
      _ ≤ (rhoH * (m.b .L + m.c .L) / (m.b .H + m.c .H)) *
            ((rhoL * (m.b .H + m.c .H) / (m.b .L + m.c .L)) * |x.1 - y.1|) :=
          mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
      _ = (rhoH * rhoL) * |x.1 - y.1| := h3
  have hK_eq : (↑K : ENNReal) = ENNReal.ofReal (rhoH * rhoL) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [hK_eq, ← ENNReal.ofReal_mul hK_nonneg]
  exact ENNReal.ofReal_le_ofReal hdist_le

/-- Existence and uniqueness of the positive solution to the single-period first-order system
$p_i = \frac{1}{(b_i + c_i)(1 - d_i(\mathbf{p}, \mathbf{r}))}$ on $(0, \infty)^2$ for every
reference price vector $\mathbf{r} \in \mathbb{R}^2$. -/
theorem existsUnique_singlePeriodFOC (r : PriceVec) :
    ∃! p : PriceVec, ∀ i, 0 < p i ∧ p i = 1 / ((m.b i + m.c i) * (1 - m.demand i p r)) := by
  have hne : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have hcs : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  obtain ⟨K, hcontr⟩ := m.contractingWith_roundTripUnconstrainedBR r
  set xH := hcontr.fixedPoint (m.roundTripUnconstrainedBR r)
  have hxH_fp : m.roundTripUnconstrainedBR r xH = xH := hcontr.fixedPoint_isFixedPt
  set pH : ℝ := xH.1
  set pL : ℝ := m.unconstrainedBR .L pH r
  have hpH_eq : pH = m.unconstrainedBR .H pL r := (congrArg Subtype.val hxH_fp).symm
  let pStar := mkPriceVec pH pL
  have hpStar_br : ∀ i, pStar i = m.unconstrainedBR i (pStar i.other) r := by
    intro i
    cases i
    · simpa [pStar] using hpH_eq
    · simp [pStar, pL]
  refine ⟨pStar, ?_, ?_⟩
  · intro i
    have hpos : 0 < pStar i := by
      rw [hpStar_br i]
      exact m.unconstrainedBR_pos i _ r
    refine ⟨hpos, (m.scaledGrad_eq_zero_iff_foc i pStar r hpos).mp ?_⟩
    have hupd : updatePriceVec pStar i (m.unconstrainedBR i (pStar i.other) r) = pStar := by
      ext j
      rcases Firm.eq_or_eq_other j i with rfl | rfl
      · simp [hpStar_br j]
      · simp
    have hgrad := m.scaledGrad_unconstrainedBR i pStar r
    rwa [hupd] at hgrad
  · intro q hq
    have hq_br : ∀ i, q i = m.unconstrainedBR i (q i.other) r := fun i ↦
      m.eq_unconstrainedBR_of_scaledGrad_eq_zero i q r (hq i).1
        ((m.scaledGrad_eq_zero_iff_foc i q r (hq i).1).mpr (hq i).2)
    have hq_fp : Function.IsFixedPt (m.roundTripUnconstrainedBR r) ⟨q .H, (hq .H).1.le⟩ := by
      ext
      simp only [roundTripUnconstrainedBR]
      have hH := hq_br .H
      have hL := hq_br .L
      simp only [Firm.other_H, Firm.other_L] at hH hL
      rw [← hL, ← hH]
    have hqH_eq : q .H = pH := congrArg Subtype.val (hcontr.fixedPoint_unique hq_fp)
    have hqL_eq : q .L = pL := by
      have hL := hq_br .L
      simp only [Firm.other_L] at hL
      rw [hL, hqH_eq]
    exact priceVec_ext (by simpa [pStar] using hqH_eq) (by simpa [pStar] using hqL_eq)

/-- Under `HasLambertBoxBounds` and $\mathbf{r} \in \mathcal{P}^2$, the unconstrained single-firm
best response lies strictly in the interior $(\underline{p}, \overline{p})$ for every competitor
price $p_{-i} \in \mathbb{R}$. -/
theorem unconstrainedBR_mem_Ioo_of_hasLambertBoxBounds (hbox : m.HasLambertBoxBounds)
    {r : PriceVec} (hr : r ∈ m.priceBox) (i : Firm) (pOther : ℝ) :
    m.unconstrainedBR i pOther r ∈ Set.Ioo m.pMin m.pMax := by
  set y := m.unconstrainedBR i pOther r
  have hy_lo : m.pMin < y :=
    lt_of_le_of_lt (hbox.1 i) (m.one_div_beta_lt_unconstrainedBR i pOther r)
  refine ⟨hy_lo, ?_⟩
  by_contra hge
  push Not at hge
  have hy_pos : 0 < y := m.unconstrainedBR_pos i pOther r
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hgap := m.brGap_unconstrainedBR i pOther r
  rw [m.brGap_eq] at hgap
  set Ei := Real.exp (m.a i - (m.b i + m.c i) * y + m.c i * r i)
  set Eo :=
    Real.exp (m.a i.other - (m.b i.other + m.c i.other) * pOther + m.c i.other * r i.other)
  have h1m_eq : 1 - Ei / (1 + Ei + Eo) = (1 + Eo) / (1 + Ei + Eo) := by
    have hden : 1 + Ei + Eo ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hinv_eq : 1 / ((m.b i + m.c i) * y) = (1 + Eo) / (1 + Ei + Eo) := by linarith
  have hcross : (m.b i + m.c i) * y * (1 + Eo) = 1 + Ei + Eo := by
    have hden : 1 + Ei + Eo ≠ 0 := by positivity
    field_simp [hβ.ne', hy_pos.ne', hden] at hinv_eq
    linarith
  have hprod_lt : ((m.b i + m.c i) * y - 1) * (1 + Eo) = Ei := by linarith
  have hsub_lt_Ei : (m.b i + m.c i) * y - 1 < Ei := by
    have hEo_pos : 0 < Eo := Real.exp_pos _
    have hgt : 0 < (m.b i + m.c i) * y - 1 := by
      have h1 : 1 / (m.b i + m.c i) < y := m.one_div_beta_lt_unconstrainedBR i pOther r
      rw [div_lt_iff₀ hβ] at h1
      linarith
    nlinarith
  have hu_le : m.a i - (m.b i + m.c i) * y + m.c i * r i ≤ m.a i - m.b i * y := by
    have hr_hi : r i ≤ m.pMax := (hr i).2
    have hc_pos : 0 < m.c i := m.hc i
    nlinarith
  have hlt_ub : y < m.lambertUpperBound i :=
    (m.lt_lambertUpperBound_iff i).mpr (lt_of_lt_of_le hsub_lt_Ei (Real.exp_le_exp.mpr hu_le))
  linarith [hbox.2 i]

/-- Under `HasLambertBoxBounds` and $\mathbf{r} \in \mathcal{P}^2$, the single-period equilibrium
pricing policy $\mathbf{p}^\star(\mathbf{r})$ lies strictly inside
$(\underline{p}, \overline{p})^2$. -/
theorem eqPricingPolicy_mem_Ioo (hbox : m.HasLambertBoxBounds)
    {r : PriceVec} (hr : r ∈ m.priceBox) (i : Firm) :
    m.eqPricingPolicy r i ∈ Set.Ioo m.pMin m.pMax := by
  have hproj : m.eqPricingPolicy r i =
      m.projPrice (m.unconstrainedBR i ((m.eqPricingPolicy r) i.other) r) :=
    (m.isSinglePeriodNE_iff_eq_projPrice r _).mp (m.isSinglePeriodNE_eqPricingPolicy r) i
  have hbr_mem := m.unconstrainedBR_mem_Ioo_of_hasLambertBoxBounds hbox hr i
    ((m.eqPricingPolicy r) i.other)
  rw [hproj, m.projPrice_of_mem (Set.Ioo_subset_Icc_self hbr_mem)]
  exact hbr_mem

/-- Under `HasLambertBoxBounds` and $\mathbf{r} \in \mathcal{P}^2$, the equilibrium pricing policy
$\mathbf{p}^\star(\mathbf{r})$ is the unique positive solution to the first-order system
$p_i = \frac{1}{(b_i + c_i)(1 - d_i(\mathbf{p}, \mathbf{r}))}$. -/
theorem eqPricingPolicy_eq_iff_foc (hbox : m.HasLambertBoxBounds)
    {r : PriceVec} (hr : r ∈ m.priceBox) (p : PriceVec) :
    p = m.eqPricingPolicy r ↔
      ∀ i, 0 < p i ∧ p i = 1 / ((m.b i + m.c i) * (1 - m.demand i p r)) := by
  constructor
  · rintro rfl i
    have hint := m.eqPricingPolicy_mem_Ioo hbox hr i
    exact ⟨lt_trans m.hpMin hint.1, m.eqPricingPolicy_interior_eq r i hint⟩
  · intro hfoc
    apply m.eq_eqPricingPolicy_of_isSinglePeriodNE
    rw [m.isSinglePeriodNE_iff_eq_projPrice]
    intro i
    have hbr : p i = m.unconstrainedBR i (p i.other) r :=
      m.eq_unconstrainedBR_of_scaledGrad_eq_zero i p r (hfoc i).1
        ((m.scaledGrad_eq_zero_iff_foc i p r (hfoc i).1).mpr (hfoc i).2)
    have hmem : m.unconstrainedBR i (p i.other) r ∈ m.priceInterval :=
      Set.Ioo_subset_Icc_self (m.unconstrainedBR_mem_Ioo_of_hasLambertBoxBounds hbox hr i _)
    rw [m.projPrice_of_mem hmem]
    exact hbr

end BestResponseAndEquilibriumPolicy

end DuopolyMarket

end Papers.arxiv_2305_17567
