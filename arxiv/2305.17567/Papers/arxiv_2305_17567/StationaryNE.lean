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

public import Papers.arxiv_2305_17567.Equilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Nash Equilibrium: Existence, Uniqueness, and Lambert-W Bounds

This module proves Proposition 2.1 and the first-order stationary Nash
equilibrium characterization of Guo, Ying, Lavaei, and Shen
(`arXiv:2305.17567v1`, `sec/2_model.tex`, `appendix/appendix_B.tex`).

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.IsUnconstrainedSNE` and
  `DuopolyMarket.isUnconstrainedSNE_iff_eq_ratio`: unconstrained first-order system
  `\label{eq: system_sne}`.
- `Papers.arxiv_2305_17567.DuopolyMarket.sne`,
  `DuopolyMarket.existsUnique_isUnconstrainedSNE`,
  `DuopolyMarket.sne_bounds`, `DuopolyMarket.sne_pos`, `DuopolyMarket.scaledGrad_sne`,
  `DuopolyMarket.nextRefPrice_sne`, `DuopolyMarket.swap_sne`: unique solution
  $\mathbf{p}^{\star\star}$ to the first-order SNE system and Proposition 2.1 Lambert-$W$ bounds.
- `Papers.arxiv_2305_17567.DuopolyMarket.sne_mem_Ioo_of_hasLambertBoxBounds`,
  `DuopolyMarket.sne_mem_priceBox_of_hasLambertBoxBounds`: sufficient outer box condition
  `HasLambertBoxBounds`.
- `Papers.arxiv_2305_17567.DuopolyMarket.existsUnique_isStationaryNE`,
  `DuopolyMarket.isStationaryNE_sne`, `DuopolyMarket.eq_sne_of_isStationaryNE`,
  `DuopolyMarket.isStationaryNE_iff_eqPricingPolicy`, `DuopolyMarket.revenue_le_sne`:
  existence, uniqueness, and equilibrium properties of the stationary Nash equilibrium under
  $\mathbf{p}^{\star\star} \in \mathcal{P}^2$ (`sec/2_model.tex:79`).

## Source correspondence

- Section 2 (`sec/2_model.tex:60-88`): stationary Nash equilibrium `\label{def:SNE}`,
  Proposition 2.1, standing feasibility $\mathbf{p}^{\star\star} \in
  \mathcal{P}^2$ (`sec/2_model.tex:79`), and sufficient outer box bound `\label{eq: p_bar_bound}`.
- Appendix B (`appendix/appendix_B.tex:14-59`): first-order SNE system `\label{eq: system_sne}`
  and proof of Proposition 2.1 via Lambert $W$.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section StationaryNashEquilibrium

variable (m : DuopolyMarket)

/-- Unconstrained stationary Nash equilibrium system:
$p_i > 0$ and $G_i(\mathbf{p}, \mathbf{p}) = 0$ for both $i \in \{H, L\}$. -/
def IsUnconstrainedSNE (p : PriceVec) : Prop :=
  ∀ i : Firm, 0 < p i ∧ m.scaledGrad i p p = 0

/-- Definitional equality for `IsUnconstrainedSNE`. -/
theorem isUnconstrainedSNE_def (p : PriceVec) :
    m.IsUnconstrainedSNE p = (∀ i : Firm, 0 < p i ∧ m.scaledGrad i p p = 0) := by
  rfl

/-- First-order ratio characterization:
`IsUnconstrainedSNE m p` holds if and only if for both $i \in \{H, L\}$,
$$p_i = \frac{1 + \exp(a_i - b_i p_i) + \exp(a_{-i} - b_{-i} p_{-i})}
  {(b_i + c_i)(1 + \exp(a_{-i} - b_{-i} p_{-i}))}.$$ -/
theorem isUnconstrainedSNE_iff_eq_ratio (p : PriceVec) :
    m.IsUnconstrainedSNE p ↔
      ∀ i : Firm, p i =
        (1 + Real.exp (m.a i - m.b i * p i) + Real.exp (m.a i.other - m.b i.other * p i.other)) /
          ((m.b i + m.c i) * (1 + Real.exp (m.a i.other - m.b i.other * p i.other))) := by
  constructor
  · intro hp i
    obtain ⟨hp_pos, hgrad⟩ := hp i
    rw [scaledGrad_apply, demand_def, utility_self, utility_self] at hgrad
    have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
    have hden1 : 1 + Real.exp (m.a i.other - m.b i.other * p i.other) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (m.a i - m.b i * p i) +
        Real.exp (m.a i.other - m.b i.other * p i.other) ≠ 0 := by positivity
    field_simp [hp_pos.ne', hβ, hden1, hden2] at hgrad ⊢
    linarith
  · intro h i
    have hp_pos : 0 < p i := by
      rw [h i]
      have hβ : 0 < m.b i + m.c i := m.beta_pos i
      positivity
    refine ⟨hp_pos, ?_⟩
    rw [scaledGrad_apply, demand_def, utility_self, utility_self]
    have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
    have hden1 : 1 + Real.exp (m.a i.other - m.b i.other * p i.other) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (m.a i - m.b i * p i) +
        Real.exp (m.a i.other - m.b i.other * p i.other) ≠ 0 := by positivity
    have hi := h i
    field_simp [hp_pos.ne', hβ, hden1, hden2] at hi ⊢
    linarith

private noncomputable def sneRatio (x : ℝ) : ℝ :=
  Real.exp (m.a .H - m.b .H * x) / ((m.b .H + m.c .H) * x - 1) - 1

private theorem sneRatio_pos {x : ℝ} (hx1 : 1 / (m.b .H + m.c .H) < x)
    (hx2 : x < m.lambertUpperBound .H) : 0 < m.sneRatio x := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hden_pos : 0 < (m.b .H + m.c .H) * x - 1 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx1
    linarith
  rw [sneRatio, sub_pos, one_lt_div hden_pos]
  exact (m.lt_lambertUpperBound_iff .H).mp hx2

private theorem sneRatio_strictAntiOn :
    StrictAntiOn m.sneRatio (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx y hy hxy
  simp only [sneRatio, sub_lt_sub_iff_right]
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hbH : 0 < m.b .H := m.hb .H
  have hx_den : 0 < (m.b .H + m.c .H) * x - 1 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx.1
    linarith
  have hxy_den : (m.b .H + m.c .H) * x - 1 < (m.b .H + m.c .H) * y - 1 := by
    have hmul : (m.b .H + m.c .H) * x < (m.b .H + m.c .H) * y := mul_lt_mul_of_pos_left hxy hβH
    linarith
  have hexp_lt : Real.exp (m.a .H - m.b .H * y) < Real.exp (m.a .H - m.b .H * x) := by
    rw [Real.exp_lt_exp]
    have hmul : m.b .H * x < m.b .H * y := mul_lt_mul_of_pos_left hxy hbH
    linarith
  calc
    Real.exp (m.a .H - m.b .H * y) / ((m.b .H + m.c .H) * y - 1)
        < Real.exp (m.a .H - m.b .H * x) / ((m.b .H + m.c .H) * y - 1) :=
      div_lt_div_of_pos_right hexp_lt (lt_trans hx_den hxy_den)
    _ < Real.exp (m.a .H - m.b .H * x) / ((m.b .H + m.c .H) * x - 1) :=
      div_lt_div_of_pos_left (Real.exp_pos _) hx_den hxy_den

private theorem continuousOn_sneRatio :
    ContinuousOn m.sneRatio (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hx_den : (m.b .H + m.c .H) * x - 1 ≠ 0 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx.1
    linarith
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun t ↦ Real.exp (m.a .H - m.b .H * t)) x := by fun_prop
  have h2 : ContinuousAt (fun t ↦ (m.b .H + m.c .H) * t - 1) x := by fun_prop
  exact (h1.div h2 hx_den).sub continuousAt_const

private noncomputable def sneSecondCoord (x : ℝ) : ℝ :=
  (m.a .L - Real.log (m.sneRatio x)) / m.b .L

private theorem sneSecondCoord_strictMonoOn :
    StrictMonoOn m.sneSecondCoord (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx y hy hxy
  simp only [sneSecondCoord]
  have hr_pos_y : 0 < m.sneRatio y := m.sneRatio_pos hy.1 hy.2
  have hr_lt : m.sneRatio y < m.sneRatio x := m.sneRatio_strictAntiOn hx hy hxy
  have hlog : Real.log (m.sneRatio y) < Real.log (m.sneRatio x) :=
    Real.log_lt_log hr_pos_y hr_lt
  exact div_lt_div_of_pos_right (by linarith) (m.hb .L)

private theorem continuousOn_sneSecondCoord :
    ContinuousOn m.sneSecondCoord (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx
  have hr_ne : m.sneRatio x ≠ 0 := (m.sneRatio_pos hx.1 hx.2).ne'
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (m.sneRatio t))
      (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) x :=
    (Real.continuousAt_log hr_ne).comp_continuousWithinAt (m.continuousOn_sneRatio x hx)
  exact ((continuousWithinAt_const.sub hlog).div_const (m.b .L))

private noncomputable def sneSubTerm (x : ℝ) : ℝ :=
  (((m.b .H + m.c .H) * x) / ((m.b .H + m.c .H) * x - 1)) *
    (Real.exp (m.a .H - m.b .H * x) / (1 + Real.exp (m.a .H - m.b .H * x)))

private theorem sneSubTerm_eq (x : ℝ) (hx : (m.b .H + m.c .H) * x - 1 ≠ 0) :
    m.sneSubTerm x =
      1 + m.sneRatio x / (1 + Real.exp (m.a .H - m.b .H * x)) := by
  simp only [sneSubTerm, sneRatio]
  set E := Real.exp (m.a .H - m.b .H * x)
  have hE : 1 + E ≠ 0 := by positivity
  field_simp [hx, hE]
  ring

private theorem one_lt_sneSubTerm {x : ℝ} (hx1 : 1 / (m.b .H + m.c .H) < x)
    (hx2 : x < m.lambertUpperBound .H) : 1 < m.sneSubTerm x := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hx_den : (m.b .H + m.c .H) * x - 1 ≠ 0 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx1
    linarith
  rw [m.sneSubTerm_eq x hx_den]
  have hr := m.sneRatio_pos hx1 hx2
  have hdiv : 0 < m.sneRatio x / (1 + Real.exp (m.a .H - m.b .H * x)) := by positivity
  linarith

private theorem sneSubTerm_strictAntiOn :
    StrictAntiOn m.sneSubTerm (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx y hy hxy
  simp only [sneSubTerm]
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hbH : 0 < m.b .H := m.hb .H
  have hx_den : 0 < (m.b .H + m.c .H) * x - 1 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx.1
    linarith
  have hy_den : 0 < (m.b .H + m.c .H) * y - 1 := by
    have hmul : 1 < y * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hy.1
    linarith
  have hf1 : ((m.b .H + m.c .H) * y) / ((m.b .H + m.c .H) * y - 1) <
      ((m.b .H + m.c .H) * x) / ((m.b .H + m.c .H) * x - 1) := by
    have heq_x : ((m.b .H + m.c .H) * x) / ((m.b .H + m.c .H) * x - 1) =
        1 + 1 / ((m.b .H + m.c .H) * x - 1) := by
      field_simp [hx_den.ne']
      ring
    have heq_y : ((m.b .H + m.c .H) * y) / ((m.b .H + m.c .H) * y - 1) =
        1 + 1 / ((m.b .H + m.c .H) * y - 1) := by
      field_simp [hy_den.ne']
      ring
    rw [heq_x, heq_y]
    have hden_lt : (m.b .H + m.c .H) * x - 1 < (m.b .H + m.c .H) * y - 1 := by
      have hmul : (m.b .H + m.c .H) * x < (m.b .H + m.c .H) * y := mul_lt_mul_of_pos_left hxy hβH
      linarith
    have hinv : 1 / ((m.b .H + m.c .H) * y - 1) < 1 / ((m.b .H + m.c .H) * x - 1) :=
      one_div_lt_one_div_of_lt hx_den hden_lt
    linarith
  have hf2 : Real.exp (m.a .H - m.b .H * y) / (1 + Real.exp (m.a .H - m.b .H * y)) <
      Real.exp (m.a .H - m.b .H * x) / (1 + Real.exp (m.a .H - m.b .H * x)) := by
    have hexp_lt : Real.exp (m.a .H - m.b .H * y) < Real.exp (m.a .H - m.b .H * x) := by
      rw [Real.exp_lt_exp]
      have hmul : m.b .H * x < m.b .H * y := mul_lt_mul_of_pos_left hxy hbH
      linarith
    have h1 : 1 / (1 + Real.exp (m.a .H - m.b .H * x)) <
        1 / (1 + Real.exp (m.a .H - m.b .H * y)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hdx : 1 + Real.exp (m.a .H - m.b .H * x) ≠ 0 := by positivity
    have hdy : 1 + Real.exp (m.a .H - m.b .H * y) ≠ 0 := by positivity
    have hx_eq : Real.exp (m.a .H - m.b .H * x) / (1 + Real.exp (m.a .H - m.b .H * x)) =
        1 - 1 / (1 + Real.exp (m.a .H - m.b .H * x)) := by
      field_simp [hdx]
      ring
    have hy_eq : Real.exp (m.a .H - m.b .H * y) / (1 + Real.exp (m.a .H - m.b .H * y)) =
        1 - 1 / (1 + Real.exp (m.a .H - m.b .H * y)) := by
      field_simp [hdy]
      ring
    linarith
  have hf1_pos : 0 < ((m.b .H + m.c .H) * y) / ((m.b .H + m.c .H) * y - 1) := by
    have hy_pos : 0 < (m.b .H + m.c .H) * y := by linarith
    exact div_pos hy_pos hy_den
  have hf2_pos : 0 < Real.exp (m.a .H - m.b .H * y) / (1 + Real.exp (m.a .H - m.b .H * y)) := by
    positivity
  exact mul_lt_mul'' hf1 hf2 hf1_pos.le hf2_pos.le

private theorem continuousOn_sneSubTerm :
    ContinuousOn m.sneSubTerm (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hx_den : (m.b .H + m.c .H) * x - 1 ≠ 0 := by
    have hmul : 1 < x * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hx.1
    linarith
  have hden2 : 1 + Real.exp (m.a .H - m.b .H * x) ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun t ↦ ((m.b .H + m.c .H) * t) / ((m.b .H + m.c .H) * t - 1)) x :=
    (by fun_prop : ContinuousAt (fun t ↦ (m.b .H + m.c .H) * t) x).div
      (by fun_prop) hx_den
  have h2 : ContinuousAt
      (fun t ↦ Real.exp (m.a .H - m.b .H * t) / (1 + Real.exp (m.a .H - m.b .H * t))) x :=
    (by fun_prop : ContinuousAt (fun t ↦ Real.exp (m.a .H - m.b .H * t)) x).div
      (by fun_prop) hden2
  exact h1.mul h2

private noncomputable def sneMasterFun (x : ℝ) : ℝ :=
  (m.b .L + m.c .L) * m.sneSecondCoord x - m.sneSubTerm x

private theorem sneMasterFun_strictMonoOn :
    StrictMonoOn m.sneMasterFun (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) := by
  intro x hx y hy hxy
  simp only [sneMasterFun]
  have h1 := mul_lt_mul_of_pos_left (m.sneSecondCoord_strictMonoOn hx hy hxy) (m.beta_pos .L)
  have h2 := m.sneSubTerm_strictAntiOn hx hy hxy
  linarith

private theorem continuousOn_sneMasterFun :
    ContinuousOn m.sneMasterFun (Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)) :=
  (continuousOn_const.mul m.continuousOn_sneSecondCoord).sub m.continuousOn_sneSubTerm

private theorem exists_neg_sneMasterFun :
    ∃ x ∈ Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H), m.sneMasterFun x < 0 := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hbL : 0 < m.b .L := m.hb .L
  set xlo_bound := 1 / (m.b .H + m.c .H)
  set xhi_bound := m.lambertUpperBound .H
  have hlt_bounds : xlo_bound < xhi_bound := m.one_div_beta_lt_lambertUpperBound .H
  set xmid := (xlo_bound + xhi_bound) / 2
  have hxmid_gt : xlo_bound < xmid := by simp only [xmid]; linarith
  have hxmid_lt : xmid < xhi_bound := by simp only [xmid]; linarith
  set Emin := Real.exp (m.a .H - m.b .H * xmid)
  set Klo := Real.exp (m.a .L - m.b .L / (m.b .L + m.c .L))
  have hEmin_pos : 0 < Emin := Real.exp_pos _
  have hKlo_pos : 0 < Klo := Real.exp_pos _
  set δ := min ((xmid - xlo_bound) / 2) (Emin / ((m.b .H + m.c .H) * (Klo + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hEmin_pos (by positivity))
  set x := xlo_bound + δ
  have hx_gt : xlo_bound < x := by linarith
  have hx_le_mid : x ≤ xmid := by
    have : δ ≤ (xmid - xlo_bound) / 2 := min_le_left _ _
    linarith
  have hx_lt : x < xhi_bound := lt_of_le_of_lt hx_le_mid hxmid_lt
  refine ⟨x, ⟨hx_gt, hx_lt⟩, ?_⟩
  have hden_pos : 0 < (m.b .H + m.c .H) * x - 1 := by
    have : (m.b .H + m.c .H) * x - 1 = (m.b .H + m.c .H) * δ := by
      simp only [x, xlo_bound]
      field_simp [hβH.ne']
      ring
    rw [this]
    exact mul_pos hβH hδ_pos
  have hden_le : (m.b .H + m.c .H) * x - 1 ≤ Emin / (Klo + 1) := by
    have hδ_le : δ ≤ Emin / ((m.b .H + m.c .H) * (Klo + 1)) := min_le_right _ _
    have heq : (m.b .H + m.c .H) * x - 1 = (m.b .H + m.c .H) * δ := by
      simp only [x, xlo_bound]
      field_simp [hβH.ne']
      ring
    rw [heq]
    have hmul : (m.b .H + m.c .H) * δ ≤
        (m.b .H + m.c .H) * (Emin / ((m.b .H + m.c .H) * (Klo + 1))) :=
      mul_le_mul_of_nonneg_left hδ_le hβH.le
    have hsimp : (m.b .H + m.c .H) * (Emin / ((m.b .H + m.c .H) * (Klo + 1))) =
        Emin / (Klo + 1) := by
      field_simp [hβH.ne', (by positivity : Klo + 1 ≠ 0)]
    linarith
  have hexp_ge : Emin ≤ Real.exp (m.a .H - m.b .H * x) := by
    rw [Real.exp_le_exp]
    have hmul : m.b .H * x ≤ m.b .H * xmid := mul_le_mul_of_nonneg_left hx_le_mid (m.hb .H).le
    linarith
  have hratio_ge : Klo ≤ m.sneRatio x := by
    rw [sneRatio, le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have h1 : (Klo + 1) * ((m.b .H + m.c .H) * x - 1) ≤ (Klo + 1) * (Emin / (Klo + 1)) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    have h2 : (Klo + 1) * (Emin / (Klo + 1)) = Emin := by
      field_simp [(by positivity : Klo + 1 ≠ 0)]
    linarith
  have hlog_ge : m.a .L - m.b .L / (m.b .L + m.c .L) ≤ Real.log (m.sneRatio x) := by
    rw [← Real.log_exp (m.a .L - m.b .L / (m.b .L + m.c .L))]
    exact Real.log_le_log hKlo_pos hratio_ge
  have hsec_le : (m.b .L + m.c .L) * m.sneSecondCoord x ≤ 1 := by
    simp only [sneSecondCoord]
    have h1 : m.a .L - Real.log (m.sneRatio x) ≤ m.b .L / (m.b .L + m.c .L) := by linarith
    have h2 : (m.a .L - Real.log (m.sneRatio x)) / m.b .L ≤ 1 / (m.b .L + m.c .L) := by
      rw [div_le_div_iff₀ hbL hβL]
      have hmul : (m.a .L - Real.log (m.sneRatio x)) * (m.b .L + m.c .L) ≤
          (m.b .L / (m.b .L + m.c .L)) * (m.b .L + m.c .L) :=
        mul_le_mul_of_nonneg_right h1 hβL.le
      have hsimp : (m.b .L / (m.b .L + m.c .L)) * (m.b .L + m.c .L) = m.b .L := by
        field_simp [hβL.ne']
      linarith
    have hmul2 : (m.b .L + m.c .L) * ((m.a .L - Real.log (m.sneRatio x)) / m.b .L) ≤
        (m.b .L + m.c .L) * (1 / (m.b .L + m.c .L)) :=
      mul_le_mul_of_nonneg_left h2 hβL.le
    have hsimp2 : (m.b .L + m.c .L) * (1 / (m.b .L + m.c .L)) = 1 := by
      field_simp [hβL.ne']
    linarith
  have hsub_gt : 1 < m.sneSubTerm x := m.one_lt_sneSubTerm hx_gt hx_lt
  simp only [sneMasterFun]
  linarith

private theorem exists_pos_sneMasterFun :
    ∃ x ∈ Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H), 0 < m.sneMasterFun x := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hbH : 0 < m.b .H := m.hb .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hbL : 0 < m.b .L := m.hb .L
  set xlo_bound := 1 / (m.b .H + m.c .H)
  set xhi_bound := m.lambertUpperBound .H
  have hlt_bounds : xlo_bound < xhi_bound := m.one_div_beta_lt_lambertUpperBound .H
  set xmid := (xlo_bound + xhi_bound) / 2
  have hxmid_gt : xlo_bound < xmid := by simp only [xmid]; linarith
  have hxmid_lt : xmid < xhi_bound := by simp only [xmid]; linarith
  set MS := m.sneSubTerm xmid
  set epsHi := Real.exp (m.a .L - m.b .L * (MS + 1) / (m.b .L + m.c .L))
  have hepsHi_pos : 0 < epsHi := Real.exp_pos _
  set Dmin := (m.b .H + m.c .H) * xmid - 1
  have hDmin_pos : 0 < Dmin := by
    have hmul : 1 < xmid * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hxmid_gt
    linarith
  set Emax := Real.exp (m.a .H - m.b .H * xmid)
  have hEmax_pos : 0 < Emax := Real.exp_pos _
  set LN := m.b .H * Emax + (m.b .H + m.c .H)
  have hLN_pos : 0 < LN := by positivity
  set δ := min ((xhi_bound - xmid) / 2) (epsHi * Dmin / (2 * LN))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (div_pos (mul_pos hepsHi_pos hDmin_pos) (by positivity))
  set x := xhi_bound - δ
  have hx_lt : x < xhi_bound := by linarith
  have hx_ge_mid : xmid ≤ x := by
    have : δ ≤ (xhi_bound - xmid) / 2 := min_le_left _ _
    linarith
  have hx_gt : xlo_bound < x := lt_of_lt_of_le hxmid_gt hx_ge_mid
  refine ⟨x, ⟨hx_gt, hx_lt⟩, ?_⟩
  have hsub_le : m.sneSubTerm x ≤ MS := by
    rcases eq_or_lt_of_le hx_ge_mid with heq | hlt
    · simp [MS, heq]
    · exact (m.sneSubTerm_strictAntiOn ⟨hxmid_gt, hxmid_lt⟩ ⟨hx_gt, hx_lt⟩ hlt).le
  have hexp_diff :
      Real.exp (m.a .H - m.b .H * x) - Real.exp (m.a .H - m.b .H * xhi_bound) ≤
        m.b .H * Emax * δ := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (m.a .H - m.b .H * s))
        (-m.b .H * Real.exp (m.a .H - m.b .H * t)) t := by
      intro t
      have hu : HasDerivAt (fun s ↦ m.a .H - m.b .H * s) (-m.b .H) t := by
        simpa using ((hasDerivAt_id t).const_mul (m.b .H)).const_sub (m.a .H)
      simpa [mul_comm] using HasDerivAt.exp hu
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x xhi_bound)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (C := -(m.b .H * Emax))
      (fun t ht ↦ ?_) x (by simp [hx_lt.le]) xhi_bound (by simp [hx_lt.le])
    · have hmvt' := hmvt hx_lt.le
      have hdx : xhi_bound - x = δ := by simp [x]
      linarith
    · rw [(hderiv t).deriv]
      rw [interior_Icc] at ht
      have hexp_t : Real.exp (m.a .H - m.b .H * t) ≤ Emax := by
        rw [Real.exp_le_exp]
        have htx : xmid ≤ t := le_trans hx_ge_mid ht.1.le
        have hmul : m.b .H * xmid ≤ m.b .H * t := mul_le_mul_of_nonneg_left htx hbH.le
        linarith
      nlinarith
  have hpMax_eq := m.lambertUpperBound_sub_eq .H
  have hnum_le :
      Real.exp (m.a .H - m.b .H * x) - ((m.b .H + m.c .H) * x - 1) ≤ LN * δ := by
    have h1 : Real.exp (m.a .H - m.b .H * x) - ((m.b .H + m.c .H) * x - 1) =
        (Real.exp (m.a .H - m.b .H * x) - Real.exp (m.a .H - m.b .H * xhi_bound)) +
          (m.b .H + m.c .H) * (xhi_bound - x) := by
      have hp : Real.exp (m.a .H - m.b .H * xhi_bound) = (m.b .H + m.c .H) * xhi_bound - 1 :=
        hpMax_eq.symm
      rw [hp]
      ring
    have hdx : xhi_bound - x = δ := by simp [x]
    rw [h1, hdx]
    simp only [LN]
    linarith
  have hden_ge : Dmin ≤ (m.b .H + m.c .H) * x - 1 := by
    simp only [Dmin]
    have hmul : (m.b .H + m.c .H) * xmid ≤ (m.b .H + m.c .H) * x :=
      mul_le_mul_of_nonneg_left hx_ge_mid hβH.le
    linarith
  have hratio_lt : m.sneRatio x < epsHi := by
    rw [sneRatio]
    have hden_pos : 0 < (m.b .H + m.c .H) * x - 1 := lt_of_lt_of_le hDmin_pos hden_ge
    have h1 : Real.exp (m.a .H - m.b .H * x) / ((m.b .H + m.c .H) * x - 1) - 1 =
        (Real.exp (m.a .H - m.b .H * x) - ((m.b .H + m.c .H) * x - 1)) /
          ((m.b .H + m.c .H) * x - 1) := by
      rw [div_sub_one hden_pos.ne']
    rw [h1]
    have hnum_nonneg : 0 ≤ Real.exp (m.a .H - m.b .H * x) - ((m.b .H + m.c .H) * x - 1) := by
      have hpos := m.sneRatio_pos hx_gt hx_lt
      rw [sneRatio, sub_pos, one_lt_div hden_pos] at hpos
      linarith
    have hLN_nonneg : 0 ≤ LN * δ := mul_nonneg hLN_pos.le hδ_pos.le
    calc
      (Real.exp (m.a .H - m.b .H * x) - ((m.b .H + m.c .H) * x - 1)) /
          ((m.b .H + m.c .H) * x - 1)
          ≤ (LN * δ) / ((m.b .H + m.c .H) * x - 1) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (LN * δ) / Dmin := div_le_div_of_nonneg_left hLN_nonneg hDmin_pos hden_ge
      _ ≤ (LN * (epsHi * Dmin / (2 * LN))) / Dmin := by
          gcongr
          exact min_le_right _ _
      _ = epsHi / 2 := by
          field_simp [hLN_pos.ne', hDmin_pos.ne']
      _ < epsHi := half_lt_self hepsHi_pos
  have hr_pos : 0 < m.sneRatio x := m.sneRatio_pos hx_gt hx_lt
  have hlog_lt : Real.log (m.sneRatio x) < m.a .L - m.b .L * (MS + 1) / (m.b .L + m.c .L) := by
    rw [← Real.log_exp (m.a .L - m.b .L * (MS + 1) / (m.b .L + m.c .L))]
    exact Real.log_lt_log hr_pos hratio_lt
  have hsec_gt : MS + 1 < (m.b .L + m.c .L) * m.sneSecondCoord x := by
    simp only [sneSecondCoord]
    have h1 : m.b .L * (MS + 1) / (m.b .L + m.c .L) < m.a .L - Real.log (m.sneRatio x) := by
      linarith
    have h2 : (MS + 1) / (m.b .L + m.c .L) < (m.a .L - Real.log (m.sneRatio x)) / m.b .L := by
      rw [div_lt_div_iff₀ hβL hbL]
      have hm1 : (m.b .L * (MS + 1) / (m.b .L + m.c .L)) * (m.b .L + m.c .L) <
          (m.a .L - Real.log (m.sneRatio x)) * (m.b .L + m.c .L) :=
        mul_lt_mul_of_pos_right h1 hβL
      have hsimp : (m.b .L * (MS + 1) / (m.b .L + m.c .L)) * (m.b .L + m.c .L) =
          (MS + 1) * m.b .L := by
        field_simp [hβL.ne']
      linarith
    have h3 : (m.b .L + m.c .L) * ((MS + 1) / (m.b .L + m.c .L)) <
        (m.b .L + m.c .L) * ((m.a .L - Real.log (m.sneRatio x)) / m.b .L) :=
      mul_lt_mul_of_pos_left h2 hβL
    have hsimp2 : (m.b .L + m.c .L) * ((MS + 1) / (m.b .L + m.c .L)) = MS + 1 := by
      field_simp [hβL.ne']
    linarith
  simp only [sneMasterFun]
  linarith

/-- Existence and uniqueness of the solution to the unconstrained first-order stationary Nash
equilibrium system. -/
theorem existsUnique_isUnconstrainedSNE :
    ∃! p : PriceVec, m.IsUnconstrainedSNE p := by
  set I := Set.Ioo (1 / (m.b .H + m.c .H)) (m.lambertUpperBound .H)
  obtain ⟨xlo, hxlo_mem, hxlo_neg⟩ := m.exists_neg_sneMasterFun
  obtain ⟨xhi, hxhi_mem, hxhi_pos⟩ := m.exists_pos_sneMasterFun
  have hxlo_lt : xlo < xhi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hxlo_neg
      linarith
    · have hmono := m.sneMasterFun_strictMonoOn hxhi_mem hxlo_mem hlt
      linarith
  have hIcc_sub : Set.Icc xlo xhi ⊆ I :=
    Set.ordConnected_Ioo.out hxlo_mem hxhi_mem
  have hcont : ContinuousOn m.sneMasterFun (Set.Icc xlo xhi) :=
    m.continuousOn_sneMasterFun.mono hIcc_sub
  obtain ⟨pH, hpH_Icc, hpH_zero⟩ :=
    intermediate_value_Icc hxlo_lt.le hcont ⟨hxlo_neg.le, hxhi_pos.le⟩
  have hpH_mem : pH ∈ I := hIcc_sub hpH_Icc
  set pL := m.sneSecondCoord pH
  have hr_pos : 0 < m.sneRatio pH := m.sneRatio_pos hpH_mem.1 hpH_mem.2
  have hexpL : Real.exp (m.a .L - m.b .L * pL) = m.sneRatio pH := by
    simp only [pL, sneSecondCoord]
    have hbL : m.b .L ≠ 0 := (m.hb .L).ne'
    have heq : m.a .L - m.b .L * ((m.a .L - Real.log (m.sneRatio pH)) / m.b .L) =
        Real.log (m.sneRatio pH) := by
      field_simp [hbL]
      ring
    rw [heq, Real.exp_log hr_pos]
  refine ⟨mkPriceVec pH pL, ?_, ?_⟩
  · change m.IsUnconstrainedSNE (mkPriceVec pH pL)
    rw [m.isUnconstrainedSNE_iff_eq_ratio]
    intro i
    set EH := Real.exp (m.a .H - m.b .H * pH)
    set EL := Real.exp (m.a .L - m.b .L * pL)
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hβH_den : (m.b .H + m.c .H) * pH - 1 ≠ 0 := by
      have hmul : 1 < pH * (m.b .H + m.c .H) := (div_lt_iff₀ hβH).mp hpH_mem.1
      linarith
    have hEL_eq : EL = EH / ((m.b .H + m.c .H) * pH - 1) - 1 := hexpL
    cases i
    · simp only [mkPriceVec_H, mkPriceVec_L, Firm.other_H]
      have h1EL : 1 + EL = EH / ((m.b .H + m.c .H) * pH - 1) := by linarith
      have h1EL_ne : 1 + EL ≠ 0 := by positivity
      have hmul_eq : pH * ((m.b .H + m.c .H) * (1 + EL)) = 1 + EH + EL := by
        have h1EL' : (1 + EL) * ((m.b .H + m.c .H) * pH - 1) = EH := by
          rw [h1EL]
          field_simp [hβH_den]
        linarith
      exact eq_div_of_mul_eq (mul_ne_zero hβH.ne' h1EL_ne) (by linarith)
    · simp only [mkPriceVec_H, mkPriceVec_L, Firm.other_L]
      have hmaster : (m.b .L + m.c .L) * pL = m.sneSubTerm pH := by
        have : m.sneMasterFun pH = 0 := hpH_zero
        simpa [sneMasterFun, pL, sub_eq_zero] using this
      have h1EH : 1 + EH ≠ 0 := by positivity
      have hβL : m.b .L + m.c .L ≠ 0 := (m.beta_pos .L).ne'
      have hsub_eq : m.sneSubTerm pH = (1 + EL + EH) / (1 + EH) := by
        rw [m.sneSubTerm_eq pH hβH_den, ← hexpL]
        field_simp [h1EH]
        ring
      rw [hsub_eq] at hmaster
      field_simp [hβL, h1EH] at hmaster ⊢
      linarith
  · intro q hq
    rw [m.isUnconstrainedSNE_iff_eq_ratio] at hq
    have hqH_eq := hq .H
    have hqL_eq := hq .L
    simp only [Firm.other_H, Firm.other_L] at hqH_eq hqL_eq
    set qH := q .H
    set qL := q .L
    set EH := Real.exp (m.a .H - m.b .H * qH)
    set EL := Real.exp (m.a .L - m.b .L * qL)
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
    have h1EL : 0 < 1 + EL := by positivity
    have h1EH : 0 < 1 + EH := by positivity
    have hmulH : (m.b .H + m.c .H) * qH = 1 + EH / (1 + EL) := by
      have : (m.b .H + m.c .H) * qH = (1 + EH + EL) / (1 + EL) := by
        rw [hqH_eq]
        field_simp [hβH.ne', h1EL.ne']
      rw [this]
      field_simp [h1EL.ne']
      ring
    have hgt1 : 1 / (m.b .H + m.c .H) < qH := by
      have hpos_div : 0 < EH / (1 + EL) := by positivity
      rw [div_lt_iff₀ hβH]
      linarith
    have hden_pos : 0 < (m.b .H + m.c .H) * qH - 1 := by
      have : (m.b .H + m.c .H) * qH - 1 = EH / (1 + EL) := by linarith
      rw [this]
      positivity
    have hEL_q : EL = m.sneRatio qH := by
      rw [sneRatio]
      have h1 : (m.b .H + m.c .H) * qH - 1 = EH / (1 + EL) := by linarith
      rw [h1]
      have hEH_ne : EH ≠ 0 := (Real.exp_pos _).ne'
      field_simp [h1EL.ne', hEH_ne]
      ring
    have hlt2 : qH < m.lambertUpperBound .H := by
      rw [m.lt_lambertUpperBound_iff .H]
      have hr_pos_q : 0 < m.sneRatio qH := by
        rw [← hEL_q]
        exact Real.exp_pos _
      rw [sneRatio, sub_pos, one_lt_div hden_pos] at hr_pos_q
      exact hr_pos_q
    have hqH_mem : qH ∈ I := ⟨hgt1, hlt2⟩
    have hqL_eq_sec : qL = m.sneSecondCoord qH := by
      simp only [sneSecondCoord, ← hEL_q]
      rw [Real.log_exp]
      field_simp [(m.hb .L).ne']
      ring
    have hmaster_q : m.sneMasterFun qH = 0 := by
      simp only [sneMasterFun, ← hqL_eq_sec, m.sneSubTerm_eq qH hden_pos.ne', ← hEL_q]
      have hmulL : (m.b .L + m.c .L) * qL = 1 + EL / (1 + EH) := by
        have : (m.b .L + m.c .L) * qL = (1 + EL + EH) / (1 + EH) := by
          rw [hqL_eq]
          field_simp [hβL.ne', h1EH.ne']
        rw [this]
        field_simp [h1EH.ne']
        ring
      linarith
    have hqH_eq_pH : qH = pH :=
      m.sneMasterFun_strictMonoOn.injOn hqH_mem hpH_mem (hmaster_q.trans hpH_zero.symm)
    have hqL_eq_pL : qL = pL := by
      rw [hqL_eq_sec, hqH_eq_pH]
    exact priceVec_ext (by simpa using hqH_eq_pH) (by simpa using hqL_eq_pL)

/-- Unique stationary Nash equilibrium candidate $\mathbf{p}^{\star\star}$ determined by the
unconstrained first-order system $G_i(\mathbf{p}, \mathbf{p}) = 0$ on $(0, \infty)^2$. -/
noncomputable def sne : PriceVec :=
  Classical.choose m.existsUnique_isUnconstrainedSNE

/-- The point `m.sne` satisfies `IsUnconstrainedSNE`. -/
theorem isUnconstrainedSNE_sne :
    m.IsUnconstrainedSNE m.sne := by
  exact (Classical.choose_spec m.existsUnique_isUnconstrainedSNE).1

/-- Uniqueness characterization of `m.sne` among solutions to `IsUnconstrainedSNE`. -/
theorem eq_sne_of_isUnconstrainedSNE {p : PriceVec}
    (hp : m.IsUnconstrainedSNE p) : p = m.sne := by
  exact (Classical.choose_spec m.existsUnique_isUnconstrainedSNE).2 p hp

/-- Each coordinate of $\mathbf{p}^{\star\star}$ is strictly positive. -/
theorem sne_pos (i : Firm) : 0 < m.sne i :=
  (m.isUnconstrainedSNE_sne i).1

/-- First-order condition at $\mathbf{p}^{\star\star}$:
$G_i(\mathbf{p}^{\star\star}, \mathbf{p}^{\star\star}) = 0$ for both $i \in \{H, L\}$. -/
theorem scaledGrad_sne (i : Firm) :
    m.scaledGrad i m.sne m.sne = 0 :=
  (m.isUnconstrainedSNE_sne i).2

/-- Quantitative lower and upper Lambert-$W$ bounds on each coordinate of
$\mathbf{p}^{\star\star}$:
$$\frac{1}{b_i + c_i} < p_i^{\star\star} < \frac{1}{b_i + c_i} + \frac{1}{b_i}
  W_0\!\left(\frac{b_i}{b_i + c_i} \exp\!\left(a_i - \frac{b_i}{b_i + c_i}\right)\right).$$ -/
theorem sne_bounds (i : Firm) :
    1 / (m.b i + m.c i) < m.sne i ∧
      m.sne i <
        1 / (m.b i + m.c i) +
          (1 / m.b i) * Real.lambertW
            ((m.b i / (m.b i + m.c i)) * Real.exp (m.a i - m.b i / (m.b i + m.c i))) := by
  have hratio := (m.isUnconstrainedSNE_iff_eq_ratio m.sne).mp m.isUnconstrainedSNE_sne i
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  set Ei := Real.exp (m.a i - m.b i * m.sne i)
  set Eo := Real.exp (m.a i.other - m.b i.other * m.sne i.other)
  have hEi_pos : 0 < Ei := Real.exp_pos _
  have hmul : (m.b i + m.c i) * m.sne i = 1 + Ei / (1 + Eo) := by
    rw [hratio]
    field_simp [hβi.ne', (by positivity : 1 + Eo ≠ 0)]
    ring
  have hgt : 1 / (m.b i + m.c i) < m.sne i := by
    have hpos_div : 0 < Ei / (1 + Eo) := by positivity
    rw [div_lt_iff₀ hβi]
    linarith
  have hlt_exp : (m.b i + m.c i) * m.sne i - 1 < Ei := by
    have hdiv : Ei / (1 + Eo) < Ei :=
      div_lt_self hEi_pos (by linarith [Real.exp_pos (m.a i.other - m.b i.other * m.sne i.other)])
    linarith
  have hlt_ub : m.sne i < m.lambertUpperBound i := (m.lt_lambertUpperBound_iff i).mpr hlt_exp
  rw [m.lambertUpperBound_def i] at hlt_ub
  exact ⟨hgt, hlt_ub⟩

/-- Under `HasLambertBoxBounds`, $\mathbf{p}^{\star\star}$ lies strictly in the interior
$(\underline{p}, \overline{p})^2$ of $\mathcal{P}^2$. -/
theorem sne_mem_Ioo_of_hasLambertBoxBounds (hbox : m.HasLambertBoxBounds) (i : Firm) :
    m.sne i ∈ Set.Ioo m.pMin m.pMax := by
  obtain ⟨hlo, hhi⟩ := m.sne_bounds i
  rw [← m.lambertUpperBound_def i] at hhi
  exact ⟨lt_of_le_of_lt (hbox.1 i) hlo, lt_of_lt_of_le hhi (hbox.2 i)⟩

/-- Under `HasLambertBoxBounds`, $\mathbf{p}^{\star\star}$ belongs to $\mathcal{P}^2$. -/
theorem sne_mem_priceBox_of_hasLambertBoxBounds (hbox : m.HasLambertBoxBounds) :
    m.sne ∈ m.priceBox :=
  fun i ↦ Set.Ioo_subset_Icc_self (m.sne_mem_Ioo_of_hasLambertBoxBounds hbox i)

/-- Stability property of $\mathbf{p}^{\star\star}$: if $\mathbf{p}^t = \mathbf{r}^t =
\mathbf{p}^{\star\star}$, then $\mathbf{r}^{t+1} = \mathbf{p}^{\star\star}$. -/
theorem nextRefPrice_sne :
    m.nextRefPrice m.sne m.sne = m.sne := by
  ext i
  simp only [nextRefPrice_apply]
  ring

/-- Swap equivariance of `sne`: `m.swap.sne` equals `swapVec m.sne`. -/
@[simp]
theorem swap_sne :
    m.swap.sne = swapVec m.sne := by
  symm
  apply m.swap.eq_sne_of_isUnconstrainedSNE
  intro i
  refine ⟨?_, ?_⟩
  · simpa using m.sne_pos i.other
  · simpa using m.scaledGrad_sne i.other

/-- Fixed-point characterization of stationary Nash equilibria:
$\mathbf{p}$ is a stationary Nash equilibrium if and only if
$\mathbf{p}^\star(\mathbf{p}) = \mathbf{p}$. -/
theorem isStationaryNE_iff_eqPricingPolicy (p : PriceVec) :
    m.IsStationaryNE p ↔ m.eqPricingPolicy p = p := by
  constructor
  · intro hp
    exact (m.eq_eqPricingPolicy_of_isSinglePeriodNE hp).symm
  · intro hfp
    rw [isStationaryNE_def]
    conv_rhs => rw [← hfp]
    exact m.isSinglePeriodNE_eqPricingPolicy p

/-- When $\mathbf{p}^{\star\star} \in \mathcal{P}^2$, $\mathbf{p}^{\star\star}$ is a stationary
Nash equilibrium. -/
theorem isStationaryNE_sne (hsne : m.sne ∈ m.priceBox) :
    m.IsStationaryNE m.sne := by
  rw [isStationaryNE_def, m.isSinglePeriodNE_iff_eq_projPrice]
  intro i
  have hbr : m.unconstrainedBR i (m.sne i.other) m.sne = m.sne i :=
    (m.eq_unconstrainedBR_of_scaledGrad_eq_zero i m.sne m.sne
      (m.sne_pos i) (m.scaledGrad_sne i)).symm
  rw [hbr, m.projPrice_of_mem (hsne i)]

private theorem scaledGrad_nonneg_of_sne_lt_of_isStationaryNE (hsne : m.sne ∈ m.priceBox)
    {p : PriceVec} (hp : m.IsStationaryNE p) {i : Firm} (hlt : m.sne i < p i) :
    0 ≤ m.scaledGrad i p p := by
  by_contra hneg
  push Not at hneg
  have hp_box : p ∈ m.priceBox := ((m.isStationaryNE_iff p).mp hp).1
  have hp_proj : p i = m.projPrice (m.unconstrainedBR i (p i.other) p) :=
    (m.isSinglePeriodNE_iff_eq_projPrice p p).mp hp i
  have hpMin_lt : m.pMin < p i := lt_of_le_of_lt (hsne i).1 hlt
  set y := m.unconstrainedBR i (p i.other) p
  have hupd : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hgap_neg : m.brGap i (p i.other) p (p i) < m.brGap i (p i.other) p y := by
    rw [m.brGap_eq_update, hupd, m.brGap_unconstrainedBR]
    exact hneg
  have hy_lt : y < p i := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hgap_neg
      exact lt_irrefl _ hgap_neg
    · have hanti := m.strictAntiOn_brGap i (p i.other) p
        (m.coord_pos_of_mem_priceBox hp_box i) (m.unconstrainedBR_pos i (p i.other) p) hgt
      linarith
  rcases le_total y m.pMin with hy1 | hy1
  · rw [m.projPrice_of_le_left hy1] at hp_proj
    linarith
  · rw [m.projPrice_of_mem ⟨hy1, hy_lt.le.trans (hp_box i).2⟩] at hp_proj
    linarith

private theorem scaledGrad_nonpos_of_lt_sne_of_isStationaryNE (hsne : m.sne ∈ m.priceBox)
    {p : PriceVec} (hp : m.IsStationaryNE p) {i : Firm} (hlt : p i < m.sne i) :
    m.scaledGrad i p p ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hp_box : p ∈ m.priceBox := ((m.isStationaryNE_iff p).mp hp).1
  have hp_proj : p i = m.projPrice (m.unconstrainedBR i (p i.other) p) :=
    (m.isSinglePeriodNE_iff_eq_projPrice p p).mp hp i
  have hp_lt_pMax : p i < m.pMax := lt_of_lt_of_le hlt (hsne i).2
  set y := m.unconstrainedBR i (p i.other) p
  have hupd : updatePriceVec p i (p i) = p := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hgap_pos : m.brGap i (p i.other) p y < m.brGap i (p i.other) p (p i) := by
    rw [m.brGap_unconstrainedBR, m.brGap_eq_update, hupd]
    exact hpos
  have hp_lt_y : p i < y := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt_y
    · rw [heq] at hgap_pos
      exact lt_irrefl _ hgap_pos
    · have hanti := m.strictAntiOn_brGap i (p i.other) p
        (m.unconstrainedBR_pos i (p i.other) p) (m.coord_pos_of_mem_priceBox hp_box i) hlt_y
      linarith
  rcases le_total m.pMax y with hy2 | hy2
  · rw [m.projPrice_of_right_le hy2] at hp_proj
    linarith
  · rw [m.projPrice_of_mem ⟨(hp_box i).1.trans hp_lt_y.le, hy2⟩] at hp_proj
    linarith

private theorem scaledGrad_sum_lt_of_le {p q : PriceVec} (hpH : 0 < p .H) (hpL : 0 < p .L)
    (hleH : p .H ≤ q .H) (hleL : p .L ≤ q .L) (hlt : p .H < q .H ∨ p .L < q .L) :
    m.scaledGrad .H q q + m.scaledGrad .L q q < m.scaledGrad .H p p + m.scaledGrad .L p p := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hinvH : 1 / ((m.b .H + m.c .H) * q .H) ≤ 1 / ((m.b .H + m.c .H) * p .H) :=
    one_div_le_one_div_of_le (mul_pos hβH hpH) (mul_le_mul_of_nonneg_left hleH hβH.le)
  have hinvL : 1 / ((m.b .L + m.c .L) * q .L) ≤ 1 / ((m.b .L + m.c .L) * p .L) :=
    one_div_le_one_div_of_le (mul_pos hβL hpL) (mul_le_mul_of_nonneg_left hleL hβL.le)
  have hexpH : Real.exp (m.a .H - m.b .H * q .H) ≤ Real.exp (m.a .H - m.b .H * p .H) := by
    rw [Real.exp_le_exp]; nlinarith [(m.hb .H).le]
  have hexpL : Real.exp (m.a .L - m.b .L * q .L) ≤ Real.exp (m.a .L - m.b .L * p .L) := by
    rw [Real.exp_le_exp]; nlinarith [(m.hb .L).le]
  have hd0 : m.noPurchaseProb p p ≤ m.noPurchaseProb q q := by
    rw [noPurchaseProb_eq, noPurchaseProb_eq, utility_self, utility_self, utility_self,
      utility_self]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum_p : m.scaledGrad .H p p + m.scaledGrad .L p p =
      1 / ((m.b .H + m.c .H) * p .H) + 1 / ((m.b .L + m.c .L) * p .L) -
        m.noPurchaseProb p p - 1 := by
    simp only [scaledGrad_apply, noPurchaseProb_def]; ring
  have hsum_q : m.scaledGrad .H q q + m.scaledGrad .L q q =
      1 / ((m.b .H + m.c .H) * q .H) + 1 / ((m.b .L + m.c .L) * q .L) -
        m.noPurchaseProb q q - 1 := by
    simp only [scaledGrad_apply, noPurchaseProb_def]; ring
  rw [hsum_p, hsum_q]
  rcases hlt with hH | hL
  · have hstrict := one_div_lt_one_div_of_lt (mul_pos hβH hpH) (mul_lt_mul_of_pos_left hH hβH)
    linarith
  · have hstrict := one_div_lt_one_div_of_lt (mul_pos hβL hpL) (mul_lt_mul_of_pos_left hL hβL)
    linarith

private theorem scaledGrad_sub_lt_of_lt_gt {p q : PriceVec} (hqH : 0 < q .H) (hpL : 0 < p .L)
    (hH : q .H < p .H) (hL : p .L < q .L) :
    m.scaledGrad .H p p - m.scaledGrad .L p p < m.scaledGrad .H q q - m.scaledGrad .L q q := by
  simp only [scaledGrad_apply, demand_def, utility_self, Firm.other_H, Firm.other_L]
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hinvH : 1 / ((m.b .H + m.c .H) * p .H) < 1 / ((m.b .H + m.c .H) * q .H) :=
    one_div_lt_one_div_of_lt (mul_pos hβH hqH) (mul_lt_mul_of_pos_left hH hβH)
  have hinvL : 1 / ((m.b .L + m.c .L) * q .L) < 1 / ((m.b .L + m.c .L) * p .L) :=
    one_div_lt_one_div_of_lt (mul_pos hβL hpL) (mul_lt_mul_of_pos_left hL hβL)
  set EHp := Real.exp (m.a .H - m.b .H * p .H)
  set EHq := Real.exp (m.a .H - m.b .H * q .H)
  set ELp := Real.exp (m.a .L - m.b .L * p .L)
  set ELq := Real.exp (m.a .L - m.b .L * q .L)
  have hEH : EHp < EHq := Real.exp_lt_exp.mpr (by linarith [mul_lt_mul_of_pos_left hH (m.hb .H)])
  have hEL : ELq < ELp := Real.exp_lt_exp.mpr (by linarith [mul_lt_mul_of_pos_left hL (m.hb .L)])
  have hdH : EHp / (1 + EHp + ELp) < EHq / (1 + EHq + ELq) := by
    have h1 : EHp / (1 + EHp + ELp) < EHp / (1 + EHp + ELq) :=
      div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
    have h2 : EHp / (1 + EHp + ELq) < EHq / (1 + EHq + ELq) := by
      have hx : EHp / (1 + EHp + ELq) = 1 - (1 + ELq) / ((1 + ELq) + EHp) := by
        have hd : 1 + EHp + ELq ≠ 0 := by positivity
        have hd' : (1 + ELq) + EHp ≠ 0 := by positivity
        field_simp [hd, hd']; ring
      have hy : EHq / (1 + EHq + ELq) = 1 - (1 + ELq) / ((1 + ELq) + EHq) := by
        have hd : 1 + EHq + ELq ≠ 0 := by positivity
        have hd' : (1 + ELq) + EHq ≠ 0 := by positivity
        field_simp [hd, hd']; ring
      rw [hx, hy]
      have hdiv_lt : (1 + ELq) / ((1 + ELq) + EHq) < (1 + ELq) / ((1 + ELq) + EHp) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      linarith
    exact h1.trans h2
  have hdL : ELq / (1 + ELq + EHq) < ELp / (1 + ELp + EHp) := by
    have h1 : ELq / (1 + ELq + EHq) < ELq / (1 + ELq + EHp) :=
      div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
    have h2 : ELq / (1 + ELq + EHp) < ELp / (1 + ELp + EHp) := by
      have hx : ELq / (1 + ELq + EHp) = 1 - (1 + EHp) / ((1 + EHp) + ELq) := by
        have hd : 1 + ELq + EHp ≠ 0 := by positivity
        have hd' : (1 + EHp) + ELq ≠ 0 := by positivity
        field_simp [hd, hd']; ring
      have hy : ELp / (1 + ELp + EHp) = 1 - (1 + EHp) / ((1 + EHp) + ELp) := by
        have hd : 1 + ELp + EHp ≠ 0 := by positivity
        have hd' : (1 + EHp) + ELp ≠ 0 := by positivity
        field_simp [hd, hd']; ring
      rw [hx, hy]
      have hdiv_lt : (1 + EHp) / ((1 + EHp) + ELp) < (1 + EHp) / ((1 + EHp) + ELq) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      linarith
    exact h1.trans h2
  linarith

private theorem scaledGrad_strictMono_other_aux (i : Firm) {p q : PriceVec}
    (hself : p i = q i) (hlt : p i.other < q i.other) :
    m.scaledGrad i p p < m.scaledGrad i q q := by
  simp only [scaledGrad_apply, demand_def, utility_self, hself]
  have hexp_lt : Real.exp (m.a i.other - m.b i.other * q i.other) <
      Real.exp (m.a i.other - m.b i.other * p i.other) :=
    Real.exp_lt_exp.mpr (by linarith [mul_lt_mul_of_pos_left hlt (m.hb i.other)])
  have hdiv :
      Real.exp (m.a i - m.b i * q i) /
        (1 + Real.exp (m.a i - m.b i * q i) + Real.exp (m.a i.other - m.b i.other * p i.other)) <
      Real.exp (m.a i - m.b i * q i) /
        (1 + Real.exp (m.a i - m.b i * q i) + Real.exp (m.a i.other - m.b i.other * q i.other)) :=
    div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
  linarith

/-- Uniqueness of the stationary Nash equilibrium under $\mathbf{p}^{\star\star} \in \mathcal{P}^2$:
every $\mathbf{p}$ satisfying `m.IsStationaryNE p` equals `m.sne`. -/
theorem eq_sne_of_isStationaryNE (hsne : m.sne ∈ m.priceBox) {p : PriceVec}
    (hp : m.IsStationaryNE p) : p = m.sne := by
  have hp_box : p ∈ m.priceBox := ((m.isStationaryNE_iff p).mp hp).1
  have hsneH0 := m.scaledGrad_sne .H
  have hsneL0 := m.scaledGrad_sne .L
  rcases lt_trichotomy (p .H) (m.sne .H) with hHlt | hHeq | hHgt
  · rcases lt_trichotomy (p .L) (m.sne .L) with hLlt | hLeq | hLgt
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.coord_pos_of_mem_priceBox hp_box .H)
        (m.coord_pos_of_mem_priceBox hp_box .L) hHlt.le hLlt.le (Or.inl hHlt)
      have gH := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hHlt
      have gL := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hLlt
      linarith
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.coord_pos_of_mem_priceBox hp_box .H)
        (m.coord_pos_of_mem_priceBox hp_box .L) hHlt.le hLeq.le (Or.inl hHlt)
      have gH := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hHlt
      have gL := m.scaledGrad_strictMono_other_aux .L hLeq (by simpa using hHlt)
      linarith
    · exfalso
      have hsub := m.scaledGrad_sub_lt_of_lt_gt (m.coord_pos_of_mem_priceBox hp_box .H)
        (m.sne_pos .L) hHlt hLgt
      have gH := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hHlt
      have gL := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hLgt
      linarith
  · rcases lt_trichotomy (p .L) (m.sne .L) with hLlt | hLeq | hLgt
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.coord_pos_of_mem_priceBox hp_box .H)
        (m.coord_pos_of_mem_priceBox hp_box .L) hHeq.le hLlt.le (Or.inr hLlt)
      have gH := m.scaledGrad_strictMono_other_aux .H hHeq (by simpa using hLlt)
      have gL := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hLlt
      linarith
    · exact priceVec_ext hHeq hLeq
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.sne_pos .H) (m.sne_pos .L)
        hHeq.symm.le hLgt.le (Or.inr hLgt)
      have gH := m.scaledGrad_strictMono_other_aux .H hHeq.symm (by simpa using hLgt)
      have gL := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hLgt
      linarith
  · rcases lt_trichotomy (p .L) (m.sne .L) with hLlt | hLeq | hLgt
    · exfalso
      have hsub := m.scaledGrad_sub_lt_of_lt_gt (m.sne_pos .H)
        (m.coord_pos_of_mem_priceBox hp_box .L) hHgt hLlt
      have gH := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hHgt
      have gL := m.scaledGrad_nonpos_of_lt_sne_of_isStationaryNE hsne hp hLlt
      linarith
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.sne_pos .H) (m.sne_pos .L)
        hHgt.le hLeq.symm.le (Or.inl hHgt)
      have gH := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hHgt
      have gL := m.scaledGrad_strictMono_other_aux .L hLeq.symm (by simpa using hHgt)
      linarith
    · exfalso
      have hsum := m.scaledGrad_sum_lt_of_le (m.sne_pos .H) (m.sne_pos .L)
        hHgt.le hLgt.le (Or.inl hHgt)
      have gH := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hHgt
      have gL := m.scaledGrad_nonneg_of_sne_lt_of_isStationaryNE hsne hp hLgt
      linarith

/-- Under $\mathbf{p}^{\star\star} \in \mathcal{P}^2$, there exists a unique stationary Nash
equilibrium, namely $\mathbf{p}^{\star\star}$. -/
theorem existsUnique_isStationaryNE (hsne : m.sne ∈ m.priceBox) :
    ∃! p : PriceVec, m.IsStationaryNE p :=
  ⟨m.sne, m.isStationaryNE_sne hsne, fun _ hp ↦ m.eq_sne_of_isStationaryNE hsne hp⟩

/-- Equilibrium property at $\mathbf{p}^{\star\star}$ under $\mathbf{p}^{\star\star} \in
\mathcal{P}^2$: unilateral deviations $p_i' \in \mathcal{P}$ cannot strictly improve firm $i$'s
revenue. -/
theorem revenue_le_sne (hsne : m.sne ∈ m.priceBox) (i : Firm) {p' : ℝ}
    (hp' : p' ∈ m.priceInterval) :
    m.revenue i (updatePriceVec m.sne i p') m.sne ≤
      m.revenue i m.sne m.sne :=
  ((m.isStationaryNE_iff m.sne).mp (m.isStationaryNE_sne hsne)).2 i p' hp'

end StationaryNashEquilibrium

end DuopolyMarket

end Papers.arxiv_2305_17567
