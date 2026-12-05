module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Holleran, Susan E. Martonosi,
   Michael Veatch, "International Vaccine Allocation: An Optimization Framework",
   arXiv:2303.05917 (v3), https://arxiv.org/abs/2303.05917v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05917.CompartmentalODE

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steady-State Initialization, Unclamped Caps, and Greedy Priority Reallocation

Formalizes Section 3.3 (, Equations (12)–(15): ,
, , ) of Holleran, Martonosi, and Veatch
(`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.initVaccShareDenominator`,
  `Papers.arxiv_2303_05917.initialCompartments`,
  `Papers.arxiv_2303_05917.initialWilling`: initial compartment headcounts and willingness at
  `t = 0` using `γ = γ^0 + Δγ`, with total-population conservation and nonnegativity.
- `Papers.arxiv_2303_05917.willingAfterInfection`,
  `Papers.arxiv_2303_05917.areaVaxCap`: unclamped post-infection willingness
  `W - β (W / N) I^E` and pre-reallocation vaccination cap `V^-(t)`.
- `Papers.arxiv_2303_05917.unusedVaxPool`,
  `Papers.arxiv_2303_05917.reallocateFromPool`,
  `Papers.arxiv_2303_05917.reallocatePriority`,
  `Papers.arxiv_2303_05917.priorityAllocation`: unused pool `Q`, greedy priority reallocation
  `V_a^*(t)`, exact min-cap dose utilization, feasibility idempotence, and priority schedules.

## Source correspondence

- Eq. (12): `initVaccShareDenominator`, `initVaccShareDenominator_pos`,
  `initialCompartments`, `initialWilling`, `initialCompartments_exposed_sum`,
  `initialCompartments_infectious_sum`, `initialCompartments_vacc_sum`,
  `initialCompartments_total`, `initialCompartments_S_eq`, `initialWilling_eq`,
  `initialWilling_le_S`, `initialCompartments_nonneg_and_willing`.
- Eqs. (13)–(15): `willingAfterInfection`,
  `willingAfterInfection_eq_mul`, `willingAfterInfection_zero_W`, `willingAfterInfection_nonneg`,
  `willingAfterInfection_le_S_after`, `areaVaxCap`, `areaVaxCap_le_willingAfterInfection`,
  `areaVaxCap_le_planned`, `areaVaxCap_nonneg`, `areaVaxCap_eq_planned_of_le`, `unusedVaxPool`,
  `reallocateFromPool`, `reallocatePriority`, `reallocatePriority_bounds`,
  `reallocatePriority_sum_eq_min`, `reallocatePriority_sum_le`, `reallocatePriority_nonneg`,
  `reallocatePriority_eq_self_of_feasible`, `reallocatePriority_zero_willing`,
  `priorityAllocation`, `priorityAllocation_nonneg`, `priorityAllocation_sum_le`,
  `priorityAllocation_head`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Initial compartment values and willingness at `t = 0` -/

/-- Denominator `p^r ρ^V + (1 - ρ^V)` weighting initial infections by vaccination status. -/
def initVaccShareDenominator (p : AreaRates) (q : EpidemicRates) : ℝ :=
  q.pr * p.ρV + (1 - p.ρV)

lemma initVaccShareDenominator_def (p : AreaRates) (q : EpidemicRates) :
    initVaccShareDenominator p q = q.pr * p.ρV + (1 - p.ρV) := by rfl

/-- Positivity of `initVaccShareDenominator` whenever `0 ≤ p^r`, `0 ≤ ρ^V ≤ 1`, and either
`0 < p^r` or `ρ^V < 1`. -/
theorem initVaccShareDenominator_pos {p : AreaRates} {q : EpidemicRates}
    (hpr : 0 ≤ q.pr) (hρ0 : 0 ≤ p.ρV) (hρ1 : p.ρV ≤ 1) (hne : 0 < q.pr ∨ p.ρV < 1) :
    0 < initVaccShareDenominator p q := by
  rw [initVaccShareDenominator_def]
  rcases hne with hprpos | hlt1
  · rcases eq_or_lt_of_le hρ0 with h0 | hpos
    · rw [← h0]; norm_num
    · have : 0 ≤ 1 - p.ρV := sub_nonneg.mpr hρ1
      linarith [mul_pos hprpos hpos]
  · have : 0 ≤ q.pr * p.ρV := mul_nonneg hpr hρ0
    linarith

/-- Initial compartment headcount vector at `t = 0` for area rates `p` and global rates `q`
(Equation (12), ). -/
noncomputable def initialCompartments (p : AreaRates) (q : EpidemicRates) : CompartmentCounts :=
  let denom := initVaccShareDenominator p q
  let E0 := ((1 - p.ρV) / denom) * (1 / q.rI) * p.ρI * p.N
  let EV0 := ((q.pr * p.ρV) / denom) * (1 / q.rI) * p.ρI * p.N
  let I0 := ((1 - p.ρV) / denom) * (1 / p.γ) * p.ρI * p.N
  let IV0 := ((q.pr * p.ρV) / denom) * (1 / p.γ) * p.ρI * p.N
  let SV0 := p.ρV * p.N - EV0 - IV0
  let S0 := p.N - E0 - EV0 - I0 - IV0 - SV0
  { S := S0, SV := SV0, E := E0, EV := EV0, I := I0, IV := IV0, D := 0, R := 0 }

lemma initialCompartments_def (p : AreaRates) (q : EpidemicRates) :
    initialCompartments p q =
      let denom := initVaccShareDenominator p q
      let E0 := ((1 - p.ρV) / denom) * (1 / q.rI) * p.ρI * p.N
      let EV0 := ((q.pr * p.ρV) / denom) * (1 / q.rI) * p.ρI * p.N
      let I0 := ((1 - p.ρV) / denom) * (1 / p.γ) * p.ρI * p.N
      let IV0 := ((q.pr * p.ρV) / denom) * (1 / p.γ) * p.ρI * p.N
      let SV0 := p.ρV * p.N - EV0 - IV0
      let S0 := p.N - E0 - EV0 - I0 - IV0 - SV0
      { S := S0, SV := SV0, E := E0, EV := EV0, I := I0, IV := IV0, D := 0, R := 0 } := by rfl

/-- Initial willing-to-vaccinate susceptible headcount `W(0)` (Equation (12), ). -/
noncomputable def initialWilling (p : AreaRates) (q : EpidemicRates) : ℝ :=
  let x := initialCompartments p q
  p.ρ * p.N - x.SV - x.EV - x.IV - p.ρ * x.E - p.ρ * x.I

lemma initialWilling_def (p : AreaRates) (q : EpidemicRates) :
    initialWilling p q =
      let x := initialCompartments p q
      p.ρ * p.N - x.SV - x.EV - x.IV - p.ρ * x.E - p.ρ * x.I := by rfl

private lemma initVaccShare_mul_sum {p : AreaRates} {q : EpidemicRates}
    (hden : initVaccShareDenominator p q ≠ 0) (c : ℝ) :
    ((1 - p.ρV) / initVaccShareDenominator p q) * c * p.ρI * p.N +
      ((q.pr * p.ρV) / initVaccShareDenominator p q) * c * p.ρI * p.N = c * p.ρI * p.N := by
  rw [initVaccShareDenominator_def] at hden ⊢
  have h1 : (1 - p.ρV) / (q.pr * p.ρV + (1 - p.ρV)) +
      q.pr * p.ρV / (q.pr * p.ρV + (1 - p.ρV)) = 1 := by
    rw [← add_div, show (1 - p.ρV) + q.pr * p.ρV = q.pr * p.ρV + (1 - p.ρV) by ring,
      div_self hden]
  calc
    _ = ((1 - p.ρV) / (q.pr * p.ρV + (1 - p.ρV)) +
          q.pr * p.ρV / (q.pr * p.ρV + (1 - p.ρV))) * (c * p.ρI * p.N) := by ring
    _ = c * p.ρI * p.N := by rw [h1, one_mul]

/-- Initial exposed compartments sum to `(1 / r^I) ρ^I N` whenever the share denominator is
nonzero. -/
theorem initialCompartments_exposed_sum {p : AreaRates} {q : EpidemicRates}
    (hden : initVaccShareDenominator p q ≠ 0) :
    (initialCompartments p q).E + (initialCompartments p q).EV = (1 / q.rI) * p.ρI * p.N := by
  simp only [initialCompartments_def]
  exact initVaccShare_mul_sum hden (1 / q.rI)

/-- Initial infectious compartments sum to `(1 / γ) ρ^I N` whenever the share denominator is
nonzero. -/
theorem initialCompartments_infectious_sum {p : AreaRates} {q : EpidemicRates}
    (hden : initVaccShareDenominator p q ≠ 0) :
    (initialCompartments p q).I + (initialCompartments p q).IV = (1 / p.γ) * p.ρI * p.N := by
  simp only [initialCompartments_def]
  exact initVaccShare_mul_sum hden (1 / p.γ)

/-- Initial vaccinated compartments satisfy `S^V(0) + E^V(0) + I^V(0) = ρ^V N`. -/
@[simp] theorem initialCompartments_vacc_sum (p : AreaRates) (q : EpidemicRates) :
    (initialCompartments p q).SV + (initialCompartments p q).EV + (initialCompartments p q).IV =
      p.ρV * p.N := by
  simp only [initialCompartments_def]; ring

/-- Initial total population across all eight compartments equals `N`. -/
@[simp] theorem initialCompartments_total (p : AreaRates) (q : EpidemicRates) :
    (initialCompartments p q).total = p.N := by
  simp only [CompartmentCounts.total_def, initialCompartments_def]; ring

/-- Simplified identity for initial unvaccinated susceptibles:
`S(0) = (1 - ρ^V) N - E(0) - I(0)`. -/
theorem initialCompartments_S_eq (p : AreaRates) (q : EpidemicRates) :
    (initialCompartments p q).S =
      (1 - p.ρV) * p.N - (initialCompartments p q).E - (initialCompartments p q).I := by
  simp only [initialCompartments_def]; ring

/-- Simplified identity for initial vaccine willingness:
`W(0) = (ρ - ρ^V) N - ρ (E(0) + I(0))`. -/
theorem initialWilling_eq (p : AreaRates) (q : EpidemicRates) :
    initialWilling p q =
      (p.ρ - p.ρV) * p.N - p.ρ * ((initialCompartments p q).E + (initialCompartments p q).I) := by
  simp only [initialWilling_def, initialCompartments_def]; ring

/-- Initial vaccine willingness never exceeds initial unvaccinated susceptibles whenever `ρ ≤ 1`
and `E(0) + I(0) ≤ N`. -/
theorem initialWilling_le_S {p : AreaRates} {q : EpidemicRates}
    (hρ : p.ρ ≤ 1)
    (hEI : (initialCompartments p q).E + (initialCompartments p q).I ≤ p.N) :
    initialWilling p q ≤ (initialCompartments p q).S := by
  rw [initialWilling_eq, initialCompartments_S_eq]
  have h1 : 0 ≤ (1 - p.ρ) * (p.N - ((initialCompartments p q).E + (initialCompartments p q).I)) :=
    mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hEI)
  linarith

/-- Sufficient rate conditions guaranteeing nonnegativity of all initial compartments and
`0 ≤ W(0) ≤ S(0)`. -/
theorem initialCompartments_nonneg_and_willing {p : AreaRates} {q : EpidemicRates}
    (hN : 0 ≤ p.N) (hpr : 0 ≤ q.pr) (hρV0 : 0 ≤ p.ρV) (hρV1 : p.ρV ≤ 1)
    (hden : 0 < initVaccShareDenominator p q) (hrI : 0 < q.rI) (hγ : 0 < p.γ)
    (hρI : 0 ≤ p.ρI) (hρ1 : p.ρ ≤ 1)
    (hvaccCap : (initialCompartments p q).EV + (initialCompartments p q).IV ≤ p.ρV * p.N)
    (hunvaccCap : (initialCompartments p q).E + (initialCompartments p q).I ≤ (1 - p.ρV) * p.N)
    (hwillCap : p.ρ * ((initialCompartments p q).E + (initialCompartments p q).I) ≤
      (p.ρ - p.ρV) * p.N) :
    (initialCompartments p q).nonneg ∧
      0 ≤ initialWilling p q ∧
      initialWilling p q ≤ (initialCompartments p q).S := by
  have h1m : 0 ≤ 1 - p.ρV := sub_nonneg.mpr hρV1
  have hE : 0 ≤ (initialCompartments p q).E := by
    simp only [initialCompartments_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg h1m hden.le)
      (one_div_nonneg.mpr hrI.le)) hρI) hN
  have hEV : 0 ≤ (initialCompartments p q).EV := by
    simp only [initialCompartments_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hpr hρV0) hden.le)
      (one_div_nonneg.mpr hrI.le)) hρI) hN
  have hI : 0 ≤ (initialCompartments p q).I := by
    simp only [initialCompartments_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg h1m hden.le)
      (one_div_nonneg.mpr hγ.le)) hρI) hN
  have hIV : 0 ≤ (initialCompartments p q).IV := by
    simp only [initialCompartments_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hpr hρV0) hden.le)
      (one_div_nonneg.mpr hγ.le)) hρI) hN
  have hSV : 0 ≤ (initialCompartments p q).SV := by
    simp only [initialCompartments_def] at hvaccCap ⊢; linarith
  have hS : 0 ≤ (initialCompartments p q).S := by rw [initialCompartments_S_eq]; linarith
  have hW0 : 0 ≤ initialWilling p q := by rw [initialWilling_eq]; linarith
  have hEI_le : (initialCompartments p q).E + (initialCompartments p q).I ≤ p.N := by
    have hρVN : 0 ≤ p.ρV * p.N := mul_nonneg hρV0 hN
    linarith
  refine ⟨(CompartmentCounts.nonneg_iff _).mpr ⟨hS, hSV, hE, hEV, hI, hIV, le_rfl, le_rfl⟩,
    hW0, initialWilling_le_S hρ1 hEI_le⟩

/-! ### Unclamped vaccination caps, unused pool `Q`, and greedy priority reallocation -/

/-- Unclamped post-infection vaccine willingness `W(t) - β(t) (W(t) / N) I^E(t)` entering
Equations (13) and (15). -/
noncomputable def willingAfterInfection (p : AreaRates) (q : EpidemicRates) (β : ℝ)
    (x : CompartmentCounts) (W : ℝ) : ℝ :=
  W - β * (W / p.N) * behaviorInfectious p.N q.Imax q.pe x.I x.IV

lemma willingAfterInfection_def (p : AreaRates) (q : EpidemicRates) (β : ℝ)
    (x : CompartmentCounts) (W : ℝ) :
    willingAfterInfection p q β x W =
      W - β * (W / p.N) * behaviorInfectious p.N q.Imax q.pe x.I x.IV := by rfl

/-- Factored form `W * (1 - β * I^E / N)` whenever `N ≠ 0`. -/
theorem willingAfterInfection_eq_mul {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W : ℝ} (hN : p.N ≠ 0) :
    willingAfterInfection p q β x W =
      W * (1 - β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N) := by
  rw [willingAfterInfection_def]; field_simp

/-- At `W = 0`, post-infection vaccine willingness equals `0`. -/
@[simp] theorem willingAfterInfection_zero (p : AreaRates) (q : EpidemicRates) (β : ℝ)
    (x : CompartmentCounts) :
    willingAfterInfection p q β x 0 = 0 := by
  simp [willingAfterInfection_def]

/-- Whenever `W = 0`, `willingAfterInfection` vanishes. -/
theorem willingAfterInfection_zero_W {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W : ℝ} (hW : W = 0) :
    willingAfterInfection p q β x W = 0 := by
  rw [hW]; exact willingAfterInfection_zero p q β x

/-- Nonnegativity of `willingAfterInfection` via the behavioral ceiling `I^E ≤ N I_max / 4`
whenever `0 ≤ W`, `0 < N`, `0 < I_max`, `0 ≤ β`, and `β * I_max / 4 ≤ 1`. -/
theorem willingAfterInfection_nonneg {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W : ℝ}
    (hW : 0 ≤ W) (hN : 0 < p.N) (hImax : 0 < q.Imax) (hβ : 0 ≤ β)
    (hhaz : β * q.Imax / 4 ≤ 1) :
    0 ≤ willingAfterInfection p q β x W := by
  rw [willingAfterInfection_eq_mul hN.ne']
  have hIE_cap : behaviorInfectious p.N q.Imax q.pe x.I x.IV ≤ p.N * q.Imax / 4 :=
    behaviorInfectious_le_cap hN hImax
  have hfrac : β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N ≤ 1 := by
    calc
      β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N
          ≤ β * (p.N * q.Imax / 4) / p.N := by gcongr
      _ = β * q.Imax / 4 := by field_simp
      _ ≤ 1 := hhaz
  exact mul_nonneg hW (sub_nonneg.mpr hfrac)

/-- Monotonicity of post-infection willingness against post-infection susceptibles: if `W ≤ x.S`
and `β * I^E / N ≤ 1`, then `willingAfterInfection p q β x W ≤ x.S - β (x.S / N) I^E`. -/
theorem willingAfterInfection_le_S_after {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W : ℝ} (hWS : W ≤ x.S)
    (hle : β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N ≤ 1) :
    willingAfterInfection p q β x W ≤
      x.S - β * (x.S / p.N) * behaviorInfectious p.N q.Imax q.pe x.I x.IV := by
  rw [willingAfterInfection_def]
  have hprod :
      0 ≤ (x.S - W) * (1 - β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N) :=
    mul_nonneg (sub_nonneg.mpr hWS) (sub_nonneg.mpr hle)
  have hid :
      (x.S - β * (x.S / p.N) * behaviorInfectious p.N q.Imax q.pe x.I x.IV) -
        (W - β * (W / p.N) * behaviorInfectious p.N q.Imax q.pe x.I x.IV) =
      (x.S - W) * (1 - β * behaviorInfectious p.N q.Imax q.pe x.I x.IV / p.N) := by
    simp only [div_eq_mul_inv]; ring
  linarith

/-- Pre-reallocation vaccination cap `V^-(t) = min {W(t) - β(t) (W(t) / N) I^E(t), V(t)}`
(Equation (13), ). -/
noncomputable def areaVaxCap (p : AreaRates) (q : EpidemicRates) (β : ℝ) (x : CompartmentCounts)
    (W V : ℝ) : ℝ :=
  min (willingAfterInfection p q β x W) V

lemma areaVaxCap_def (p : AreaRates) (q : EpidemicRates) (β : ℝ) (x : CompartmentCounts)
    (W V : ℝ) :
    areaVaxCap p q β x W V = min (willingAfterInfection p q β x W) V := by rfl

/-- `V^-(t)` never exceeds `willingAfterInfection`. -/
theorem areaVaxCap_le_willingAfterInfection (p : AreaRates) (q : EpidemicRates) (β : ℝ)
    (x : CompartmentCounts) (W V : ℝ) :
    areaVaxCap p q β x W V ≤ willingAfterInfection p q β x W := by
  rw [areaVaxCap_def]; exact min_le_left _ _

/-- `V^-(t)` never exceeds planned allocation `V(t)`. -/
theorem areaVaxCap_le_planned (p : AreaRates) (q : EpidemicRates) (β : ℝ)
    (x : CompartmentCounts) (W V : ℝ) :
    areaVaxCap p q β x W V ≤ V := by
  rw [areaVaxCap_def]; exact min_le_right _ _

/-- Nonnegativity of `V^-(t)` whenever `0 ≤ willingAfterInfection` and `0 ≤ V`. -/
theorem areaVaxCap_nonneg {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W V : ℝ}
    (hW : 0 ≤ willingAfterInfection p q β x W) (hV : 0 ≤ V) :
    0 ≤ areaVaxCap p q β x W V := by
  rw [areaVaxCap_def]; exact le_min hW hV

/-- When planned doses `V` do not exceed `willingAfterInfection`, `V^-(t) = V`. -/
theorem areaVaxCap_eq_planned_of_le {p : AreaRates} {q : EpidemicRates} {β : ℝ}
    {x : CompartmentCounts} {W V : ℝ}
    (hle : V ≤ willingAfterInfection p q β x W) :
    areaVaxCap p q β x W V = V := by
  rw [areaVaxCap_def]; exact min_eq_right hle

/-- Total unused vaccinations `Q = ∑_{a ∈ A} (V_a(t) - V_a^-(t))` available for reallocation
(Equation (14), ). -/
noncomputable def unusedVaxPool {A : Type*} [Fintype A] (p : A → AreaRates) (q : EpidemicRates)
    (β : A → ℝ) (x : A → CompartmentCounts) (W V : A → ℝ) : ℝ :=
  ∑ a : A, (V a - areaVaxCap (p a) q (β a) (x a) (W a) (V a))

lemma unusedVaxPool_def {A : Type*} [Fintype A] (p : A → AreaRates) (q : EpidemicRates)
    (β : A → ℝ) (x : A → CompartmentCounts) (W V : A → ℝ) :
    unusedVaxPool p q β x W V =
      ∑ a : A, (V a - areaVaxCap (p a) q (β a) (x a) (W a) (V a)) := by rfl

/-- The unused vaccination pool `Q` is unconditionally nonnegative. -/
theorem unusedVaxPool_nonneg {A : Type*} [Fintype A] (p : A → AreaRates) (q : EpidemicRates)
    (β : A → ℝ) (x : A → CompartmentCounts) (W V : A → ℝ) :
    0 ≤ unusedVaxPool p q β x W V := by
  rw [unusedVaxPool_def]
  exact Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (areaVaxCap_le_planned _ _ _ _ _ _)

/-- Sequential greedy reallocation of pool `remQ` along an ordered list `order` of areas. -/
def reallocateFromPool {A : Type*} [DecidableEq A] (cap vMinus : A → ℝ) :
    List A → ℝ → A → ℝ
  | [], _, a => vMinus a
  | head :: tail, remQ, a =>
    let vStarHead := min (cap head) (vMinus head + remQ)
    let nextQ := remQ - (vStarHead - vMinus head)
    if a = head then vStarHead else reallocateFromPool cap vMinus tail nextQ a

lemma reallocateFromPool_nil {A : Type*} [DecidableEq A] (cap vMinus : A → ℝ) (remQ : ℝ) (a : A) :
    reallocateFromPool cap vMinus [] remQ a = vMinus a := by rfl

lemma reallocateFromPool_cons {A : Type*} [DecidableEq A] (cap vMinus : A → ℝ)
    (head : A) (tail : List A) (remQ : ℝ) (a : A) :
    reallocateFromPool cap vMinus (head :: tail) remQ a =
      let vStarHead := min (cap head) (vMinus head + remQ)
      let nextQ := remQ - (vStarHead - vMinus head)
      if a = head then vStarHead else reallocateFromPool cap vMinus tail nextQ a := by rfl

/-- Administered daily vaccinations `V_a^*(t)` after reallocating unused doses
`Q = ∑_{a ∈ A} (V_a(t) - V_a^-(t))` along descending priority list `order`
(Equation (15), ). -/
noncomputable def reallocatePriority {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) (order : List A) : A → ℝ :=
  let cap : A → ℝ := fun a ↦ willingAfterInfection (p a) q (β a) (x a) (W a)
  let vMinus : A → ℝ := fun a ↦ areaVaxCap (p a) q (β a) (x a) (W a) (V a)
  let totalQ : ℝ := unusedVaxPool p q β x W V
  reallocateFromPool cap vMinus order totalQ

lemma reallocatePriority_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) (order : List A) :
    reallocatePriority p q β x W V order =
      let cap : A → ℝ := fun a ↦ willingAfterInfection (p a) q (β a) (x a) (W a)
      let vMinus : A → ℝ := fun a ↦ areaVaxCap (p a) q (β a) (x a) (W a) (V a)
      let totalQ : ℝ := unusedVaxPool p q β x W V
      reallocateFromPool cap vMinus order totalQ := by rfl

private lemma reallocateFromPool_sum_cons {A : Type*} [DecidableEq A]
    (cap vMinus : A → ℝ) (head : A) (tail : List A) (remQ : ℝ) (hnotmem : head ∉ tail) :
    let vStarHead := min (cap head) (vMinus head + remQ)
    let nextQ := remQ - (vStarHead - vMinus head)
    ∑ a ∈ (head :: tail).toFinset,
        (reallocateFromPool cap vMinus (head :: tail) remQ a - vMinus a) =
      (vStarHead - vMinus head) +
        ∑ a ∈ tail.toFinset, (reallocateFromPool cap vMinus tail nextQ a - vMinus a) := by
  intro vStarHead nextQ
  have hhead_not_fin : head ∉ tail.toFinset := by simpa [List.mem_toFinset] using hnotmem
  rw [List.toFinset_cons, Finset.sum_insert hhead_not_fin]
  simp only [reallocateFromPool_cons, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hne : a ≠ head := fun h ↦ hhead_not_fin (h ▸ ha)
  simp only [hne, ↓reduceIte]; rfl

private lemma reallocateFromPool_invariants {A : Type*} [DecidableEq A]
    (cap vMinus : A → ℝ) :
    ∀ (order : List A) (remQ : ℝ),
      order.Nodup →
      0 ≤ remQ →
      (∀ b ∈ order, vMinus b ≤ cap b) →
      (∀ a, vMinus a ≤ reallocateFromPool cap vMinus order remQ a) ∧
      (∀ a ∈ order, reallocateFromPool cap vMinus order remQ a ≤ cap a) ∧
      (∀ a ∉ order, reallocateFromPool cap vMinus order remQ a = vMinus a) ∧
      ∑ a ∈ order.toFinset, (reallocateFromPool cap vMinus order remQ a - vMinus a) ≤ remQ := by
  intro order
  induction order with
  | nil =>
    intro remQ _ hQ _
    simp [reallocateFromPool_nil, hQ]
  | cons head tail ih =>
    intro remQ hnodup hQ hle
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_tail⟩
    let vStarHead := min (cap head) (vMinus head + remQ)
    let nextQ := remQ - (vStarHead - vMinus head)
    have hvStar_ge : vMinus head ≤ vStarHead :=
      le_min (hle head (List.mem_cons_self ..)) (le_add_of_nonneg_right hQ)
    have hvStar_le_cap : vStarHead ≤ cap head := min_le_left _ _
    have hnextQ : 0 ≤ nextQ := by
      have : vStarHead ≤ vMinus head + remQ := min_le_right _ _
      dsimp [nextQ]; linarith
    obtain ⟨ih_ge, ih_cap, ih_notin, ih_sum⟩ :=
      ih nextQ hnodup_tail hnextQ fun b hb ↦ hle b (List.mem_cons_of_mem head hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      rw [reallocateFromPool_cons]
      split_ifs with ha
      · subst ha; exact hvStar_ge
      · exact ih_ge a
    · intro a ha
      rw [reallocateFromPool_cons]
      rcases List.mem_cons.mp ha with rfl | ha_tail
      · simp [vStarHead, hvStar_le_cap]
      · have hne : a ≠ head := fun h ↦ hnotmem (h ▸ ha_tail)
        simp only [hne, ↓reduceIte]; exact ih_cap a ha_tail
    · intro a ha
      have hne : a ≠ head := fun h ↦ ha (h ▸ List.mem_cons_self ..)
      simp only [reallocateFromPool_cons, hne, ↓reduceIte]
      exact ih_notin a fun h ↦ ha (List.mem_cons_of_mem head h)
    · rw [reallocateFromPool_sum_cons cap vMinus head tail remQ hnotmem]
      dsimp [vStarHead, nextQ] at ih_sum ⊢; linarith

/-- Greedy priority reallocation bounds: for any duplicate-free priority list `order`,
administered doses `V_a^*(t)` satisfy `areaVaxCap_a ≤ V_a^*(t)` everywhere,
`V_a^*(t) ≤ willingAfterInfection_a` for every `a ∈ order`, and `∑ a, V_a^*(t) ≤ ∑ a, V_a(t)`. -/
theorem reallocatePriority_bounds {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup) :
    let cap : A → ℝ := fun a ↦ willingAfterInfection (p a) q (β a) (x a) (W a)
    let vMinus : A → ℝ := fun a ↦ areaVaxCap (p a) q (β a) (x a) (W a) (V a)
    let vStar := reallocatePriority p q β x W V order
    (∀ a, vMinus a ≤ vStar a) ∧
      (∀ a ∈ order, vStar a ≤ cap a) ∧
      ∑ a : A, vStar a ≤ ∑ a : A, V a := by
  intro cap vMinus vStar
  have hle : ∀ b ∈ order, vMinus b ≤ cap b :=
    fun b _ ↦ areaVaxCap_le_willingAfterInfection _ _ _ _ _ _
  have hQ : 0 ≤ unusedVaxPool p q β x W V := unusedVaxPool_nonneg p q β x W V
  obtain ⟨hge, hcap, hnotin, hsum⟩ :=
    reallocateFromPool_invariants cap vMinus order (unusedVaxPool p q β x W V) hnodup hQ hle
  have hvStar : ∀ a, vStar a =
      reallocateFromPool cap vMinus order (unusedVaxPool p q β x W V) a := by
    intro a; dsimp only [vStar]; rw [reallocatePriority_def]
  refine ⟨fun a ↦ (hvStar a).symm ▸ hge a, fun a ha ↦ (hvStar a).symm ▸ hcap a ha, ?_⟩
  simp_rw [hvStar]
  have h1 :
      ∑ a ∈ order.toFinset,
        (reallocateFromPool cap vMinus order (unusedVaxPool p q β x W V) a - vMinus a) =
      ∑ a : A,
        (reallocateFromPool cap vMinus order (unusedVaxPool p q β x W V) a - vMinus a) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    rw [hnotin a (by simpa [List.mem_toFinset] using ha), sub_self]
  rw [h1, Finset.sum_sub_distrib] at hsum
  have hsub : unusedVaxPool p q β x W V + ∑ a : A, vMinus a = ∑ a : A, V a := by
    rw [unusedVaxPool_def, Finset.sum_sub_distrib, sub_add_cancel]
  linarith

private lemma reallocateFromPool_sum_eq_min {A : Type*} [DecidableEq A]
    (cap vMinus : A → ℝ) :
    ∀ (order : List A) (remQ : ℝ),
      order.Nodup →
      0 ≤ remQ →
      (∀ b ∈ order, vMinus b ≤ cap b) →
      ∑ a ∈ order.toFinset, (reallocateFromPool cap vMinus order remQ a - vMinus a) =
        min (∑ a ∈ order.toFinset, (cap a - vMinus a)) remQ := by
  intro order
  induction order with
  | nil =>
    intro remQ _ hQ _
    simp [reallocateFromPool_nil, hQ]
  | cons head tail ih =>
    intro remQ hnodup hQ hle
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_tail⟩
    have htail_le : ∀ b ∈ tail, vMinus b ≤ cap b :=
      fun b hb ↦ hle b (List.mem_cons_of_mem head hb)
    let vStarHead := min (cap head) (vMinus head + remQ)
    let nextQ := remQ - (vStarHead - vMinus head)
    have hnextQ : 0 ≤ nextQ := by
      have : vStarHead ≤ vMinus head + remQ := min_le_right _ _
      dsimp [nextQ]; linarith
    have ih_eq := ih nextQ hnodup_tail hnextQ htail_le
    have hhead_not_fin : head ∉ tail.toFinset := by simpa [List.mem_toFinset] using hnotmem
    rw [reallocateFromPool_sum_cons cap vMinus head tail remQ hnotmem, ih_eq,
      List.toFinset_cons, Finset.sum_insert hhead_not_fin]
    set D : ℝ := ∑ a ∈ tail.toFinset, (cap a - vMinus a)
    have hD_nonneg : 0 ≤ D :=
      Finset.sum_nonneg fun a ha ↦ sub_nonneg.mpr (htail_le a (List.mem_toFinset.mp ha))
    change (vStarHead - vMinus head) + min D nextQ =
      min ((cap head - vMinus head) + D) remQ
    refine le_antisymm ?_ ?_
    · have hvStar_le : vStarHead ≤ cap head := min_le_left _ _
      refine le_min (by linarith [min_le_left D nextQ, hvStar_le]) ?_
      have h2 : min D nextQ ≤ nextQ := min_le_right _ _
      dsimp [nextQ] at h2; linarith
    · rcases le_total (cap head) (vMinus head + remQ) with hcap_le | hadd_le
      · have hvStar_eq : vStarHead = cap head := min_eq_left hcap_le
        have hnext_eq : nextQ = remQ - (cap head - vMinus head) := by
          dsimp [nextQ]; rw [hvStar_eq]
        rw [hvStar_eq, hnext_eq]
        have h1 : min ((cap head - vMinus head) + D) remQ - (cap head - vMinus head) ≤ D := by
          linarith [min_le_left ((cap head - vMinus head) + D) remQ]
        have h2 : min ((cap head - vMinus head) + D) remQ - (cap head - vMinus head) ≤
            remQ - (cap head - vMinus head) := by
          linarith [min_le_right ((cap head - vMinus head) + D) remQ]
        linarith [le_min h1 h2]
      · have hvStar_eq : vStarHead = vMinus head + remQ := min_eq_right hadd_le
        have hnext_eq : nextQ = 0 := by dsimp [nextQ]; rw [hvStar_eq]; ring
        have hmin0 : min D nextQ = 0 := by rw [hnext_eq]; exact min_eq_right hD_nonneg
        rw [hvStar_eq, hmin0]
        linarith [min_le_right ((cap head - vMinus head) + D) remQ]

/-- Exact total dose utilization under exhaustive duplicate-free priority reallocation:
`∑ a, V_a^*(t) = min (∑ a, willingAfterInfection_a) (∑ a, V_a(t))`. -/
theorem reallocatePriority_sum_eq_min {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order) :
    let cap : A → ℝ := fun a ↦ willingAfterInfection (p a) q (β a) (x a) (W a)
    ∑ a : A, reallocatePriority p q β x W V order a = min (∑ a : A, cap a) (∑ a : A, V a) := by
  intro cap
  set vMinus : A → ℝ := fun a ↦ areaVaxCap (p a) q (β a) (x a) (W a) (V a)
  set totalQ : ℝ := unusedVaxPool p q β x W V
  have hQ : 0 ≤ totalQ := unusedVaxPool_nonneg p q β x W V
  have hle : ∀ b ∈ order, vMinus b ≤ cap b :=
    fun b _ ↦ areaVaxCap_le_willingAfterInfection _ _ _ _ _ _
  have hpool := reallocateFromPool_sum_eq_min cap vMinus order totalQ hnodup hQ hle
  have huniv : order.toFinset = Finset.univ := by ext a; simp [hmem a]
  rw [huniv] at hpool
  have hvStar : ∀ a, reallocatePriority p q β x W V order a =
      reallocateFromPool cap vMinus order totalQ a := by
    intro a; rw [reallocatePriority_def]
  simp_rw [← hvStar] at hpool
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hpool
  have htotalQ : totalQ = ∑ a : A, V a - ∑ a : A, vMinus a := by
    dsimp [totalQ]; rw [unusedVaxPool_def, Finset.sum_sub_distrib]
  rw [htotalQ] at hpool
  set C : ℝ := ∑ a : A, cap a
  set SV : ℝ := ∑ a : A, V a
  set M : ℝ := ∑ a : A, vMinus a
  refine le_antisymm
    (le_min (by linarith [min_le_left (C - M) (SV - M)])
      (by linarith [min_le_right (C - M) (SV - M)]))
    ?_
  have h1 : min C SV - M ≤ C - M := by linarith [min_le_left C SV]
  have h2 : min C SV - M ≤ SV - M := by linarith [min_le_right C SV]
  linarith [le_min h1 h2]

/-- Total administered daily vaccinations `∑ a, V_a^*(t)` never exceed total planned doses
`∑ a, V_a(t)` when `order.Nodup`. -/
theorem reallocatePriority_sum_le {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup) :
    ∑ a : A, reallocatePriority p q β x W V order a ≤ ∑ a : A, V a :=
  (reallocatePriority_bounds p q β x W V hnodup).2.2

/-- Administered vaccinations `V_a^*(t)` are nonnegative in area `a` whenever `order.Nodup`,
`0 ≤ V a`, and `0 ≤ willingAfterInfection (p a) q (β a) (x a) (W a)`. -/
theorem reallocatePriority_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup) {a : A}
    (hV : 0 ≤ V a) (hcap : 0 ≤ willingAfterInfection (p a) q (β a) (x a) (W a)) :
    0 ≤ reallocatePriority p q β x W V order a :=
  (areaVaxCap_nonneg hcap hV).trans ((reallocatePriority_bounds p q β x W V hnodup).1 a)

/-- When planned doses `V_a(t)` already satisfy `V_a(t) ≤ willingAfterInfection_a` for every
area `a`, no reallocation pool is generated (`Q = 0`) and `V_a^*(t) = V_a(t)` everywhere. -/
theorem reallocatePriority_eq_self_of_feasible {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup)
    (hfeas : ∀ a, V a ≤ willingAfterInfection (p a) q (β a) (x a) (W a)) :
    reallocatePriority p q β x W V order = V := by
  funext a
  set cap : A → ℝ := fun b ↦ willingAfterInfection (p b) q (β b) (x b) (W b)
  have hvMinus : (fun b ↦ areaVaxCap (p b) q (β b) (x b) (W b) (V b)) = V :=
    funext fun b ↦ areaVaxCap_eq_planned_of_le (hfeas b)
  have hQ0 : unusedVaxPool p q β x W V = 0 := by
    rw [unusedVaxPool_def]; simp [areaVaxCap_eq_planned_of_le (hfeas _)]
  rw [reallocatePriority_def]; dsimp only; rw [hvMinus, hQ0]
  have hinv := reallocateFromPool_invariants cap V order 0 hnodup le_rfl (fun b _ ↦ hfeas b)
  by_cases ha : a ∈ order
  · obtain ⟨hge, _, _, hsum⟩ := hinv
    have hnonneg : ∀ b ∈ order.toFinset, 0 ≤ reallocateFromPool cap V order 0 b - V b :=
      fun b _ ↦ sub_nonneg.mpr (hge b)
    have hzero : ∀ b ∈ order.toFinset, reallocateFromPool cap V order 0 b - V b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hsum (Finset.sum_nonneg hnonneg))
    linarith [hzero a (List.mem_toFinset.mpr ha)]
  · exact hinv.2.2.1 a ha

/-- When vaccine willingness `W_a(t)` reaches `0` in an area `a ∈ order` with nonnegative
planned allocation `0 ≤ V_a(t)`, administered vaccinations stop (`V_a^*(t) = 0`). -/
theorem reallocatePriority_zero_willing {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (β : A → ℝ) (x : A → CompartmentCounts)
    (W V : A → ℝ) {order : List A} (hnodup : order.Nodup) {a : A} (ha : a ∈ order)
    (hWa : W a = 0) (hVa : 0 ≤ V a) :
    reallocatePriority p q β x W V order a = 0 := by
  have hbounds := reallocatePriority_bounds p q β x W V hnodup
  have hcap0 : willingAfterInfection (p a) q (β a) (x a) (W a) = 0 :=
    willingAfterInfection_zero_W hWa
  have hvMinus0 : areaVaxCap (p a) q (β a) (x a) (W a) (V a) = 0 := by
    rw [areaVaxCap_def, hcap0, min_eq_left hVa]
  exact le_antisymm (hcap0 ▸ hbounds.2.1 a ha) (hvMinus0 ▸ hbounds.1 a)

/-- Static priority vaccine allocation schedule `V_a(t)` assigning the full daily budget `B(t)` to
the highest-priority area (`order.head?`) before greedy reallocation. -/
def priorityAllocation {A : Type*} [DecidableEq A] (order : List A) (B : ℕ → ℝ) :
    A → ℕ → ℝ :=
  fun a t ↦ match order with
    | [] => 0
    | head :: _ => if a = head then B t else 0

lemma priorityAllocation_def {A : Type*} [DecidableEq A] (order : List A) (B : ℕ → ℝ)
    (a : A) (t : ℕ) :
    priorityAllocation order B a t =
      match order with
      | [] => 0
      | head :: _ => if a = head then B t else 0 := by rfl

/-- Nonnegativity of `priorityAllocation` whenever the daily vaccine budget `B(t)` is
nonnegative. -/
theorem priorityAllocation_nonneg {A : Type*} [DecidableEq A] (order : List A) (B : ℕ → ℝ)
    {t : ℕ} (hB : 0 ≤ B t) (a : A) :
    0 ≤ priorityAllocation order B a t := by
  cases order with
  | nil => simp [priorityAllocation_def]
  | cons head tail =>
    rw [priorityAllocation_def]; dsimp only
    split_ifs
    · exact hB
    · exact le_rfl

/-- Total daily doses allocated by `priorityAllocation` never exceed `B(t)` when `0 ≤ B(t)`. -/
theorem priorityAllocation_sum_le {A : Type*} [Fintype A] [DecidableEq A]
    (order : List A) (B : ℕ → ℝ) {t : ℕ} (hB : 0 ≤ B t) :
    ∑ a : A, priorityAllocation order B a t ≤ B t := by
  cases order with
  | nil => simp [priorityAllocation_def, hB]
  | cons head tail =>
    simp only [priorityAllocation_def, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]

/-- For any nonempty priority list `head :: tail`, `priorityAllocation` assigns the full daily
budget `B(t)` to `head`. -/
@[simp] theorem priorityAllocation_head {A : Type*} [DecidableEq A] (head : A) (tail : List A)
    (B : ℕ → ℝ) (t : ℕ) :
    priorityAllocation (head :: tail) B head t = B t := by
  simp [priorityAllocation_def]

end Papers.arxiv_2303_05917
