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

public import Papers.arxiv_2303_05917.LinearApproximation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Area Non-Vacuity and Strict Objective Tradeoff for Exact `λ`-Optimality

Constructs an unconditional, intended-domain three-area (`Fin 3`: 1 donor + 2 nondonors) witness
establishing joint non-vacuity of `IsLambdaOptimal` at distinct Lagrange multipliers (`λ = 0` and
`λ = 1`) and proving the strict multi-area `λ`-tradeoff of Section 4 and
Section 5.1 of Holleran, Martonosi, and Veatch
(`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`): increasing `λ` strictly decreases
time-weighted nondonor infectious person-days (`timeWeightedNondonorInfections`) while strictly
increasing unpenalized mortality (`seirOptObjective`).

## Main declarations

- `Papers.arxiv_2303_05917.exists_isLambdaOptimal_tradeoff`: constructs two feasible three-area
  `SEIR-OPT` plans `plan₀` (donor-first priority) and `plan₁` (emergence-nondonor-first priority)
  over a `T = 4` day horizon under `scenario31AreaRates`, baseline epidemiological rates, and
  daily budget `B(t) = 1500`, proving `IsLambdaOptimal ... 0 0 plan₀`,
  `IsLambdaOptimal ... 0 1 plan₁`, `plan₀` achieves strictly lower unpenalized mortality
  `seirOptObjective`, and `plan₁` achieves strictly lower time-weighted nondonor infectious
  person-days `timeWeightedNondonorInfections`.

## Source correspondence

- Section 4 & Section 5.1:
  `exists_isLambdaOptimal_tradeoff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

private noncomputable def wRates : EpidemicRates :=
  { baselineEpidemicRates with T := 4 }

private noncomputable def wBudget : ℕ → ℝ :=
  fun _ ↦ baselineTrustRegionRates.B

private theorem wHnd : (Finset.univ.filter fun a : Fin 3 ↦ ¬ scenario31IsDonor a).Nonempty :=
  ⟨1, by decide⟩

private noncomputable def wX0 (a : Fin 3) : CompartmentCounts :=
  initialCompartments (scenario31AreaRates a) wRates

private noncomputable def wC0 (a : Fin 3) : ℝ :=
  behaviorInfectious (scenario31AreaRates a).N wRates.Imax wRates.pe (wX0 a).I (wX0 a).IV

private noncomputable def wE1 (a : Fin 3) : ℝ :=
  (wX0 a).E + (0.6 : ℝ) * ((wX0 a).S / (scenario31AreaRates a).N) * wC0 a -
    wRates.rI * (wX0 a).E

private noncomputable def wEV1 (a : Fin 3) : ℝ :=
  (wX0 a).EV + wRates.pr * (0.6 : ℝ) * ((wX0 a).SV / (scenario31AreaRates a).N) * wC0 a -
    wRates.rI * (wX0 a).EV

private noncomputable def wI1 (a : Fin 3) : ℝ :=
  (wX0 a).I + wRates.rI * (wX0 a).E - (scenario31AreaRates a).γ * (wX0 a).I

private noncomputable def wIV1 (a : Fin 3) : ℝ :=
  (wX0 a).IV + wRates.rI * (wX0 a).EV - (scenario31AreaRates a).γ * (wX0 a).IV

private noncomputable def wC1 (a : Fin 3) : ℝ :=
  behaviorInfectious (scenario31AreaRates a).N wRates.Imax wRates.pe (wI1 a) (wIV1 a)

private noncomputable def wI01 (a : Fin 3) (s : ℕ) : ℝ :=
  if s = 0 then (wX0 a).I else wI1 a

private noncomputable def wM1 : Fin 3 :=
  causalEmergenceArea scenario31IsDonor wI01 wRates.μ wHnd 1

private noncomputable def wBeta1 (a : Fin 3) : ℝ :=
  areaInfectionRate wRates.α0 wRates.Δα (mutationGammaCDF wRates.μ wRates.cv) wRates.TD wRates.L
    (fun b ↦ (scenario31AreaRates b).χ) wM1 (cumNondonorInfectious scenario31IsDonor wI01) a 1

private noncomputable def wS1Base (a : Fin 3) : ℝ :=
  (wX0 a).S - (0.6 : ℝ) * ((wX0 a).S / (scenario31AreaRates a).N) * wC0 a

private noncomputable def wSV1Base (a : Fin 3) : ℝ :=
  (wX0 a).SV - wRates.pr * (0.6 : ℝ) * ((wX0 a).SV / (scenario31AreaRates a).N) * wC0 a

private noncomputable def wE2Base (a : Fin 3) : ℝ :=
  wE1 a + wBeta1 a * (wS1Base a / (scenario31AreaRates a).N) * wC1 a - wRates.rI * wE1 a

private noncomputable def wEV2Base (a : Fin 3) : ℝ :=
  wEV1 a + wRates.pr * wBeta1 a * (wSV1Base a / (scenario31AreaRates a).N) * wC1 a -
    wRates.rI * wEV1 a

private noncomputable def wI2 (a : Fin 3) : ℝ :=
  wI1 a + wRates.rI * wE1 a - (scenario31AreaRates a).γ * wI1 a

private noncomputable def wIV2 (a : Fin 3) : ℝ :=
  wIV1 a + wRates.rI * wEV1 a - (scenario31AreaRates a).γ * wIV1 a

private noncomputable def wI3Base (a : Fin 3) : ℝ :=
  wI2 a + wRates.rI * wE2Base a - (scenario31AreaRates a).γ * wI2 a

private noncomputable def wIV3Base (a : Fin 3) : ℝ :=
  wIV2 a + wRates.rI * wEV2Base a - (scenario31AreaRates a).γ * wIV2 a

private noncomputable def wD4Base (a : Fin 3) : ℝ :=
  let d1 := (wX0 a).D + (scenario31AreaRates a).γ * wRates.pD * (wX0 a).I +
    (scenario31AreaRates a).γ * wRates.pVD * (wX0 a).IV
  let d2 := d1 + (scenario31AreaRates a).γ * wRates.pD * wI1 a +
    (scenario31AreaRates a).γ * wRates.pVD * wIV1 a
  let d3 := d2 + (scenario31AreaRates a).γ * wRates.pD * wI2 a +
    (scenario31AreaRates a).γ * wRates.pVD * wIV2 a
  d3 + (scenario31AreaRates a).γ * wRates.pD * wI3Base a +
    (scenario31AreaRates a).γ * wRates.pVD * wIV3Base a

private noncomputable def wTWBase : ℝ :=
  (3 * wI1 1 + 2 * wI2 1 + wI3Base 1) + (3 * wI1 2 + 2 * wI2 2 + wI3Base 2)

private noncomputable def wSlopeE2 (a : Fin 3) : ℝ :=
  wBeta1 a * wC1 a / (scenario31AreaRates a).N

private noncomputable def wSlopeE2Base (a : Fin 3) : ℝ :=
  (0.6 : ℝ) * wC1 a / (scenario31AreaRates a).N

private noncomputable def wCD : ℝ :=
  (scenario31AreaRates 0).γ * wRates.rI * wSlopeE2Base 0 * (wRates.pD - wRates.pr * wRates.pVD)

private noncomputable def wCND (a : Fin 3) : ℝ :=
  wRates.rI * wSlopeE2 a

private noncomputable def wCNDBase : ℝ :=
  wRates.rI * wSlopeE2Base 1

private lemma wM1_ne_zero : wM1 ≠ 0 := by
  have hnd : ¬ scenario31IsDonor wM1 :=
    causalEmergenceArea_nondonor scenario31IsDonor wI01 wRates.μ wHnd 1
  intro h0
  rw [h0, scenario31IsDonor_def] at hnd
  exact hnd rfl

private lemma wM1_cases : wM1 = 1 ∨ wM1 = 2 := by
  have hne := wM1_ne_zero
  have h012 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h012 wM1 with h | h | h
  · exact False.elim (hne h)
  · exact Or.inl h
  · exact Or.inr h

private lemma wBeta1_zero_eq : wBeta1 0 = 0.6 := by
  have hL : 1 ≤ wRates.L := by norm_num [wRates, baselineEpidemicRates_def]
  rw [wBeta1, areaInfectionRate_other_pre_lag wRates.α0 wRates.Δα
    (mutationGammaCDF wRates.μ wRates.cv) wRates.TD wRates.L
    (fun b ↦ (scenario31AreaRates b).χ) wM1
    (cumNondonorInfectious scenario31IsDonor wI01) wM1_ne_zero.symm hL]
  norm_num [wRates, scenario31AreaRates_def, baselineDonorArea_def, baselineEpidemicRates_def]

private lemma wI01_nonneg : ∀ (b : Fin 3) (s : ℕ), 0 ≤ wI01 b s := by
  intro b s
  dsimp only [wI01]
  split_ifs <;> fin_cases b <;>
    norm_num [wX0, wI1, wRates, scenario31AreaRates_def, baselineDonorArea_def,
      baselineNondonorArea_def, baselineEpidemicRates_def, initVaccShareDenominator_def,
      initialCompartments_def]

private lemma wBeta1_nondonor_bounds {a : Fin 3} (ha : ¬ scenario31IsDonor a) :
    0.6 ≤ wBeta1 a ∧ wBeta1 a ≤ wBeta1 wM1 := by
  have hmono : Monotone (cumNondonorInfectious scenario31IsDonor wI01) :=
    monotone_cumNondonorInfectious scenario31IsDonor fun b s _ ↦ wI01_nonneg b s
  have hL : 1 ≤ wRates.L := by norm_num [wRates, baselineEpidemicRates_def]
  have hΔα : 0 ≤ wRates.Δα := by norm_num [wRates, baselineEpidemicRates_def]
  have hm_χ : 0 ≤ (scenario31AreaRates wM1).χ := by
    rcases wM1_cases with h | h <;> rw [h] <;>
      norm_num [scenario31AreaRates_def, baselineDonorArea_def, baselineNondonorArea_def]
  have hm_bounds := areaInfectionRate_bounds (α0 := wRates.α0)
    (χ := fun b ↦ (scenario31AreaRates b).χ) (a := wM1)
    hΔα (monotone_mutationGammaCDF wRates.μ wRates.cv)
    (fun x ↦ ⟨mutationGammaCDF_nonneg _ _ x, mutationGammaCDF_le_one _ _ x⟩)
    wRates.TD wRates.L hm_χ wM1 hmono 1
  have hm_lo : 0.6 ≤ wBeta1 wM1 := by
    have hα0χ : wRates.α0 * (scenario31AreaRates wM1).χ = 0.6 := by
      rcases wM1_cases with h | h <;> rw [h] <;>
        norm_num [wRates, scenario31AreaRates_def, baselineNondonorArea_def,
          baselineEpidemicRates_def]
    exact hα0χ.symm ▸ hm_bounds.1
  by_cases ham : a = wM1
  · subst ham; exact ⟨hm_lo, le_rfl⟩
  · have hpre : wBeta1 a = 0.6 := by
      rw [wBeta1, areaInfectionRate_other_pre_lag wRates.α0 wRates.Δα
        (mutationGammaCDF wRates.μ wRates.cv) wRates.TD wRates.L
        (fun b ↦ (scenario31AreaRates b).χ) wM1
        (cumNondonorInfectious scenario31IsDonor wI01) ham hL]
      have ha12 : a = 1 ∨ a = 2 := by fin_cases a <;> simp_all [scenario31IsDonor_def]
      rcases ha12 with rfl | rfl <;>
        norm_num [wRates, scenario31AreaRates_def, baselineNondonorArea_def,
          baselineEpidemicRates_def]
    rw [hpre]
    exact ⟨le_rfl, hm_lo⟩

private lemma wParam_bounds :
    wRates.α0 * (scenario31AreaRates 0).χ = 0.6 ∧
    wRates.α0 * (scenario31AreaRates 1).χ = 0.6 ∧
    wRates.α0 * (scenario31AreaRates 2).χ = 0.6 ∧
    0 < wCD ∧ wCD < wCNDBase ∧
    0 < wC1 1 ∧ wC1 2 = wC1 1 ∧ 0 < wRates.rI := by
  norm_num [wRates, wX0, wC0, wE1, wEV1, wI1, wIV1, wC1, wSlopeE2Base, wCD, wCNDBase,
    scenario31AreaRates_def, baselineDonorArea_def, baselineNondonorArea_def,
    baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def,
    behaviorInfectious_def]

private lemma wSlope_bounds :
    0 < wCD ∧ wCD < wCND 1 ∧ wCD < wCND 2 ∧
    wCND 1 ≤ wCND wM1 ∧ wCND 2 ≤ wCND wM1 ∧ wCD ≤ wCND wM1 := by
  have hp := wParam_bounds
  have h1 := wBeta1_nondonor_bounds (a := 1) (by decide)
  have h2 := wBeta1_nondonor_bounds (a := 2) (by decide)
  have hrI := hp.2.2.2.2.2.2.2
  have hC1_pos : 0 < wC1 1 := hp.2.2.2.2.2.1
  have hC2_eq : wC1 2 = wC1 1 := hp.2.2.2.2.2.2.1
  have hN1 : (scenario31AreaRates 1).N = 50000 := by
    norm_num [scenario31AreaRates_def, baselineNondonorArea_def]
  have hN2 : (scenario31AreaRates 2).N = 50000 := by
    norm_num [scenario31AreaRates_def, baselineNondonorArea_def]
  have hNm : (scenario31AreaRates wM1).N = 50000 := by
    rcases wM1_cases with h | h <;> rw [h] <;> assumption
  have hCm : wC1 wM1 = wC1 1 := by
    rcases wM1_cases with h | h
    · rw [h]
    · rw [h, hC2_eq]
  have hbase_le_1 : wCNDBase ≤ wCND 1 := by
    rw [wCNDBase, wCND, wSlopeE2Base, wSlopeE2, hN1]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1.1 hC1_pos.le) (by norm_num))
      hrI.le
  have hbase_le_2 : wCNDBase ≤ wCND 2 := by
    rw [wCNDBase, wCND, wSlopeE2Base, wSlopeE2, hN1, hN2, hC2_eq]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2.1 hC1_pos.le) (by norm_num))
      hrI.le
  have h1_le_m : wCND 1 ≤ wCND wM1 := by
    rw [wCND, wCND, wSlopeE2, wSlopeE2, hN1, hNm, hCm]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1.2 hC1_pos.le) (by norm_num))
      hrI.le
  have h2_le_m : wCND 2 ≤ wCND wM1 := by
    rw [wCND, wCND, wSlopeE2, wSlopeE2, hN2, hNm, hC2_eq, hCm]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2.2 hC1_pos.le) (by norm_num))
      hrI.le
  have hm_lt : wCD < wCND wM1 := by
    rcases wM1_cases with h | h <;> rw [h]
    · exact lt_of_lt_of_le hp.2.2.2.2.1 hbase_le_1
    · exact lt_of_lt_of_le hp.2.2.2.2.1 hbase_le_2
  exact ⟨hp.2.2.2.1, lt_of_lt_of_le hp.2.2.2.2.1 hbase_le_1,
    lt_of_lt_of_le hp.2.2.2.2.1 hbase_le_2, h1_le_m, h2_le_m, hm_lt.le⟩

private lemma wFeasible_beta01 {plan : SeirOptPlan (Fin 3)}
    (hfeas : IsSeirOptFeasible scenario31AreaRates wRates scenario31IsDonor wHnd wBudget plan) :
    (∀ a : Fin 3, plan.β a 0 = 0.6) ∧ (∀ a : Fin 3, plan.β a 1 = wBeta1 a) := by
  have hβ0 : ∀ a : Fin 3, plan.β a 0 = 0.6 := by
    intro a
    rw [hfeas.beta_eq 0 (by norm_num [wRates, baselineEpidemicRates_def]) a, areaInfectionRate_zero]
    fin_cases a
    · exact wParam_bounds.1
    · exact wParam_bounds.2.1
    · exact wParam_bounds.2.2.1
  have hI01 : ∀ b : Fin 3, ∀ s ≤ 1, (plan.state b s).I = wI01 b s := by
    intro b s hs
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · rw [hfeas.init_state b]; rfl
    · have hs1 : s = 1 := by omega
      subst hs1
      rw [hfeas.step_I 0 (by norm_num [wRates, baselineEpidemicRates_def]) b, hfeas.init_state b]
      rfl
  have hβ1 : ∀ a : Fin 3, plan.β a 1 = wBeta1 a := by
    intro a
    have h := hfeas.beta_eq 1 (by norm_num [wRates, baselineEpidemicRates_def]) a
    dsimp only at h
    rw [h, causalEmergenceArea_congr scenario31IsDonor wRates.μ wHnd hI01]
    exact areaInfectionRate_congr wRates.α0 wRates.Δα (mutationGammaCDF wRates.μ wRates.cv)
      wRates.TD wRates.L (fun b ↦ (scenario31AreaRates b).χ) wM1 a
      fun s hs ↦ cumNondonorInfectious_congr scenario31IsDonor fun b _ u hu ↦
        hI01 b u (hu.trans hs)
  exact ⟨hβ0, hβ1⟩

private lemma wFeasible_affine_formulas {plan : SeirOptPlan (Fin 3)}
    (hfeas : IsSeirOptFeasible scenario31AreaRates wRates scenario31IsDonor wHnd wBudget plan) :
    seirOptObjective scenario31IsDonor 0 4 plan = wD4Base 0 - wCD * plan.V 0 0 ∧
    timeWeightedNondonorInfections scenario31IsDonor 4 plan =
      wTWBase - wCND 1 * plan.V 1 0 - wCND 2 * plan.V 2 0 ∧
    lagrangianObjective scenario31IsDonor 0 1 4 plan =
      wD4Base 0 + wTWBase - wCD * plan.V 0 0 - wCND 1 * plan.V 1 0 - wCND 2 * plan.V 2 0 := by
  have hT4 : wRates.T = 4 := rfl
  obtain ⟨hβ0, hβ1⟩ := wFeasible_beta01 hfeas
  have hS1 : ∀ a : Fin 3, (plan.state a 1).S = wS1Base a - plan.V a 0 := by
    intro a
    rw [hfeas.step_S 0 (by omega) a, hfeas.IE_eq 0 (by omega) a, hβ0 a, hfeas.init_state a]
    simp only [wS1Base, wX0, wC0]; ring
  have hSV1 : ∀ a : Fin 3, (plan.state a 1).SV = wSV1Base a + plan.V a 0 := by
    intro a
    rw [hfeas.step_SV 0 (by omega) a, hfeas.IE_eq 0 (by omega) a, hβ0 a, hfeas.init_state a]
    simp only [wSV1Base, wX0, wC0]; ring
  have hE1 : ∀ a : Fin 3, (plan.state a 1).E = wE1 a := fun a ↦ by
    rw [hfeas.step_E 0 (by omega) a, hfeas.IE_eq 0 (by omega) a, hβ0 a, hfeas.init_state a]; rfl
  have hEV1 : ∀ a : Fin 3, (plan.state a 1).EV = wEV1 a := fun a ↦ by
    rw [hfeas.step_EV 0 (by omega) a, hfeas.IE_eq 0 (by omega) a, hβ0 a, hfeas.init_state a]; rfl
  have hI1 : ∀ a : Fin 3, (plan.state a 1).I = wI1 a := fun a ↦ by
    rw [hfeas.step_I 0 (by omega) a, hfeas.init_state a]; rfl
  have hIV1 : ∀ a : Fin 3, (plan.state a 1).IV = wIV1 a := fun a ↦ by
    rw [hfeas.step_IV 0 (by omega) a, hfeas.init_state a]; rfl
  have hIE1 : ∀ a : Fin 3, plan.IE a 1 = wC1 a := fun a ↦ by
    rw [hfeas.IE_eq 1 (by omega) a, hI1 a, hIV1 a]; rfl
  have hE2 : ∀ a : Fin 3, (plan.state a 2).E = wE2Base a - wSlopeE2 a * plan.V a 0 := by
    intro a
    rw [hfeas.step_E 1 (by omega) a, hIE1 a, hβ1 a, hS1 a, hE1 a]
    simp only [wE2Base, wSlopeE2]; ring
  have hEV2 : ∀ a : Fin 3,
      (plan.state a 2).EV = wEV2Base a + wRates.pr * wSlopeE2 a * plan.V a 0 := by
    intro a
    rw [hfeas.step_EV 1 (by omega) a, hIE1 a, hβ1 a, hSV1 a, hEV1 a]
    simp only [wEV2Base, wSlopeE2]; ring
  have hI2 : ∀ a : Fin 3, (plan.state a 2).I = wI2 a := fun a ↦ by
    rw [hfeas.step_I 1 (by omega) a, hI1 a, hE1 a]; rfl
  have hIV2 : ∀ a : Fin 3, (plan.state a 2).IV = wIV2 a := fun a ↦ by
    rw [hfeas.step_IV 1 (by omega) a, hIV1 a, hEV1 a]; rfl
  have hI3 : ∀ a : Fin 3,
      (plan.state a 3).I = wI3Base a - wRates.rI * wSlopeE2 a * plan.V a 0 := by
    intro a
    rw [hfeas.step_I 2 (by omega) a, hI2 a, hE2 a]
    simp only [wI3Base]; ring
  have hIV3 : ∀ a : Fin 3,
      (plan.state a 3).IV = wIV3Base a + wRates.rI * wRates.pr * wSlopeE2 a * plan.V a 0 := by
    intro a
    rw [hfeas.step_IV 2 (by omega) a, hIV2 a, hEV2 a]
    simp only [wIV3Base]; ring
  have hD4_0 : (plan.state 0 4).D = wD4Base 0 - wCD * plan.V 0 0 := by
    rw [hfeas.step_D 3 (by omega) 0, hfeas.step_D 2 (by omega) 0,
      hfeas.step_D 1 (by omega) 0, hfeas.step_D 0 (by omega) 0,
      hfeas.init_state 0, hI1 0, hIV1 0, hI2 0, hIV2 0, hI3 0, hIV3 0]
    have hsl0 : wSlopeE2 0 = wSlopeE2Base 0 := by rw [wSlopeE2, wSlopeE2Base, wBeta1_zero_eq]
    simp only [wD4Base, wX0, wCD, hsl0]; ring
  have hobj : seirOptObjective scenario31IsDonor 0 4 plan = wD4Base 0 - wCD * plan.V 0 0 := by
    rw [seirOptObjective_def]
    have hfilt : (Finset.univ.filter fun a : Fin 3 ↦ scenario31IsDonor a) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, zero_mul, add_zero]
    exact hD4_0
  have htw : timeWeightedNondonorInfections scenario31IsDonor 4 plan =
      wTWBase - wCND 1 * plan.V 1 0 - wCND 2 * plan.V 2 0 := by
    rw [timeWeightedNondonorInfections_def]
    have hfilt : (Finset.univ.filter fun a : Fin 3 ↦ ¬ scenario31IsDonor a) = {1, 2} := by decide
    have hicc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hfilt, hicc, Finset.sum_pair (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [hI1 1, hI2 1, hI3 1, hI1 2, hI2 2, hI3 2]
    simp only [wTWBase, wCND]
    norm_num; ring
  refine ⟨hobj, htw, ?_⟩
  rw [lagrangianObjective_def, hobj, htw, one_mul]; ring

private lemma wExists_priority_plan (head : Fin 3) :
    ∃ plan : SeirOptPlan (Fin 3),
      IsSeirOptFeasible scenario31AreaRates wRates scenario31IsDonor wHnd wBudget plan ∧
      ∀ a : Fin 3, plan.V a 0 = if a = head then 1500 else 0 := by
  let order : List (Fin 3) := Finset.univ.toList
  have hnodup : order.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ a, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  let V : Fin 3 → ℕ → ℝ := priorityAllocation [head] wBudget
  have hB : ∀ t < wRates.T, ∑ a : Fin 3, V a t ≤ wBudget t := fun t _ ↦
    priorityAllocation_sum_le [head] wBudget (by norm_num [wBudget, baselineTrustRegionRates_def])
  have hV0 : ∀ a t, 0 ≤ V a t := fun a t ↦
    priorityAllocation_nonneg [head] wBudget (by norm_num [wBudget, baselineTrustRegionRates_def]) a
  have hq : 0 < wRates.Imax ∧ 0 ≤ wRates.α0 ∧ 0 ≤ wRates.Δα ∧ 0 ≤ wRates.pr ∧ 0 ≤ wRates.pe ∧
      0 < wRates.rI ∧ wRates.rI ≤ 1 ∧ 0 ≤ wRates.pD ∧ wRates.pD ≤ 1 ∧ 0 ≤ wRates.pVD ∧
      wRates.pVD ≤ 1 ∧ wRates.TD = 25 ∧ wRates.α0 = 0.6 ∧ wRates.Δα = 0.6 ∧
      wRates.pe * wRates.pr ≤ 1 ∧ 0 ≤ wRates.pe * wRates.pr := by
    norm_num [wRates, baselineEpidemicRates_def]
  rcases hq with ⟨hImax, hα0, hΔα, hpr0, hpe0, hrI0, hrI1, hpD0, hpD1, hpVD0, hpVD1,
    hTD_val, hα0_val, hΔα_val, hpepr, hpepr0⟩
  have hχ_all : ∀ b : Fin 3, (scenario31AreaRates b).χ = 1 := fun b ↦ by
    fin_cases b <;> norm_num [scenario31AreaRates_def, baselineDonorArea_def,
      baselineNondonorArea_def]
  have hp : ∀ a : Fin 3, 0 < (scenario31AreaRates a).N ∧
      0 ≤ (scenario31AreaRates a).χ ∧ 0 ≤ (scenario31AreaRates a).γ ∧
      (scenario31AreaRates a).γ ≤ 1 ∧
      ((wRates.α0 + wRates.Δα) * (scenario31AreaRates a).χ) * wRates.Imax / 4 ≤ 1 ∧
      wRates.pr * ((wRates.α0 + wRates.Δα) * (scenario31AreaRates a).χ) * wRates.Imax / 4 ≤ 1 ∧
      (0.9 : ℝ) ≤ 4 * (scenario31AreaRates a).γ := by
    intro a; fin_cases a <;>
      norm_num [scenario31AreaRates_def, wRates, baselineDonorArea_def, baselineNondonorArea_def,
        baselineEpidemicRates_def]
  have hinit : ∀ a : Fin 3, (initialCompartments (scenario31AreaRates a) wRates).nonneg ∧
      0 ≤ initialWilling (scenario31AreaRates a) wRates ∧
      initialWilling (scenario31AreaRates a) wRates ≤
        (initialCompartments (scenario31AreaRates a) wRates).S ∧
      (initialCompartments (scenario31AreaRates a) wRates).E +
        wRates.pe * (initialCompartments (scenario31AreaRates a) wRates).EV ≤
        ((scenario31AreaRates a).γ / wRates.rI) * ((scenario31AreaRates a).N * wRates.Imax) ∧
      (initialCompartments (scenario31AreaRates a) wRates).I +
        wRates.pe * (initialCompartments (scenario31AreaRates a) wRates).IV ≤
        (scenario31AreaRates a).N * wRates.Imax := by
    intro a
    have hbase : (initialCompartments (scenario31AreaRates a) wRates).nonneg ∧
        0 ≤ initialWilling (scenario31AreaRates a) wRates ∧
        initialWilling (scenario31AreaRates a) wRates ≤
          (initialCompartments (scenario31AreaRates a) wRates).S := by
      refine initialCompartments_nonneg_and_willing (hp a).1.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals fin_cases a <;>
        norm_num [scenario31AreaRates_def, wRates, baselineDonorArea_def, baselineNondonorArea_def,
          baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]
    refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_, ?_⟩
    all_goals fin_cases a <;>
      norm_num [scenario31AreaRates_def, wRates, baselineDonorArea_def, baselineNondonorArea_def,
        baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]
  set traj := simulateSeirV scenario31AreaRates wRates scenario31IsDonor wHnd order V
  have hind : ∀ t ≤ 4, ∀ a : Fin 3,
      (traj.state a t).nonneg ∧ 0 ≤ traj.W a t ∧ traj.W a t ≤ (traj.state a t).S ∧
      (traj.state a t).E + wRates.pe * (traj.state a t).EV ≤
        ((scenario31AreaRates a).γ / wRates.rI) * ((scenario31AreaRates a).N * wRates.Imax) ∧
      (traj.state a t).I + wRates.pe * (traj.state a t).IV ≤
        (scenario31AreaRates a).N * wRates.Imax := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht4
      have hprev : ∀ s < t, ∀ b : Fin 3,
          (traj.state b s).nonneg ∧ 0 ≤ traj.W b s ∧ traj.W b s ≤ (traj.state b s).S ∧
          (traj.state b s).E + wRates.pe * (traj.state b s).EV ≤
            ((scenario31AreaRates b).γ / wRates.rI) * ((scenario31AreaRates b).N * wRates.Imax) ∧
          (traj.state b s).I + wRates.pe * (traj.state b s).IV ≤
            (scenario31AreaRates b).N * wRates.Imax :=
        fun s hst b ↦ ih s hst (hst.le.trans ht4) b
      have heff : ∀ a : Fin 3, ∀ s < t,
          traj.β a s *
            (((traj.state a s).S + wRates.pe * wRates.pr * (traj.state a s).SV) /
              (scenario31AreaRates a).N) ≤ 4 * (scenario31AreaRates a).γ := by
        intro a s hst
        have hI_nn : ∀ b, ¬ scenario31IsDonor b → ∀ u ≤ s, 0 ≤ (traj.state b u).I :=
          fun b _ u hu ↦ ((CompartmentCounts.nonneg_iff _).mp
            (hprev u (lt_of_le_of_lt hu hst) b).1).2.2.2.2.1
        let Ifull : Fin 3 → ℕ → ℝ := fun b u ↦ (traj.state b u).I
        let Itrunc : Fin 3 → ℕ → ℝ := fun b u ↦ if u ≤ s then Ifull b u else 0
        have hItrunc_nn : ∀ b u, ¬ scenario31IsDonor b → 0 ≤ Itrunc b u := fun b u hb ↦ by
          dsimp only [Itrunc]; split_ifs with hus
          · exact hI_nn b hb u hus
          · exact le_rfl
        have hIcum_mono : Monotone (cumNondonorInfectious scenario31IsDonor Itrunc) :=
          monotone_cumNondonorInfectious scenario31IsDonor hItrunc_nn
        have hIcum_eq : ∀ u ≤ s,
            cumNondonorInfectious scenario31IsDonor Ifull u =
              cumNondonorInfectious scenario31IsDonor Itrunc u := by
          intro u hus
          refine cumNondonorInfectious_congr scenario31IsDonor fun b _ w hw ↦ ?_
          dsimp only [Itrunc]
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hw.trans hus))).symm
        have hβ_le : traj.β a s ≤ 0.9 := by
          rw [simulateSeirV_beta_eq_wholeTrajectory scenario31AreaRates wRates scenario31IsDonor
            wHnd order V a s, areaInfectionRate_congr wRates.α0 wRates.Δα
            (mutationGammaCDF wRates.μ wRates.cv) wRates.TD wRates.L
            (fun b ↦ (scenario31AreaRates b).χ)
            (causalEmergenceArea scenario31IsDonor Ifull wRates.μ wHnd s) a hIcum_eq]
          have hTD_pos : 0 < wRates.TD := by omega
          have hs_le_TD : s ≤ wRates.TD := by omega
          have hnom_le : ∀ u ≤ wRates.TD,
              nominalInfectionRate wRates.α0 wRates.Δα (mutationGammaCDF wRates.μ wRates.cv)
                wRates.TD (cumNondonorInfectious scenario31IsDonor Itrunc) u ≤ 0.9 := by
            intro u hu
            rw [nominalInfectionRate_def]
            have hφ := expectedVariantProp_le_half_of_le_TD
              (monotone_mutationGammaCDF wRates.μ wRates.cv)
              (fun x ↦ ⟨mutationGammaCDF_nonneg _ _ x, mutationGammaCDF_le_one _ _ x⟩)
              hTD_pos hIcum_mono hu
            rw [hα0_val, hΔα_val]; linarith
          rw [areaInfectionRate_def]
          split_ifs
          · rw [hχ_all _, mul_one]; exact hnom_le s hs_le_TD
          · rw [hχ_all a, mul_one]; exact hnom_le (s - wRates.L) ((Nat.sub_le s _).trans hs_le_TD)
        have hx_nn := (hprev s hst a).1
        have htot := simulateSeirV_population_conserved scenario31AreaRates wRates scenario31IsDonor
          wHnd order V a s
        rcases (CompartmentCounts.nonneg_iff _).mp hx_nn with
          ⟨hS, hSV, hE, hEV, hI, hIV, hD, hR⟩
        have hSSV : (traj.state a s).S + (traj.state a s).SV ≤ (scenario31AreaRates a).N := by
          rw [← htot, CompartmentCounts.total_def]; linarith
        have hnum_le : (traj.state a s).S + wRates.pe * wRates.pr * (traj.state a s).SV ≤
            (scenario31AreaRates a).N := by
          have := mul_le_mul_of_nonneg_right hpepr hSV; linarith
        have hfrac_le : ((traj.state a s).S + wRates.pe * wRates.pr * (traj.state a s).SV) /
            (scenario31AreaRates a).N ≤ 1 := (div_le_one (hp a).1).mpr hnum_le
        have hfrac_nn : 0 ≤ ((traj.state a s).S + wRates.pe * wRates.pr * (traj.state a s).SV) /
            (scenario31AreaRates a).N :=
          div_nonneg (add_nonneg hS (mul_nonneg hpepr0 hSV)) (hp a).1.le
        have hmul := mul_le_mul hβ_le hfrac_le hfrac_nn (by norm_num)
        linarith [(hp a).2.2.2.2.2.2]
      exact simulateSeirV_nonneg_and_willing_of_effHazard scenario31AreaRates wRates
        scenario31IsDonor wHnd hnodup hmem V hV0 (fun b ↦ (hp b).1) hinit hImax hα0 hΔα
        (fun b ↦ (hp b).2.1) hpr0 hpe0 hrI0 hrI1 (fun b ↦ (hp b).2.2.1) (fun b ↦ (hp b).2.2.2.1)
        hpD0 hpD1 hpVD0 hpVD1 (fun b ↦ (hp b).2.2.2.2.1) (fun b ↦ (hp b).2.2.2.2.2.1)
        t heff t le_rfl
  have htraj : ∀ t ≤ wRates.T, ∀ a, (traj.state a t).nonneg ∧ 0 ≤ traj.W a t :=
    fun t ht a ↦ ⟨(hind t ht a).1, (hind t ht a).2.1⟩
  have hVstar_nn := simulateSeirV_Vstar_nonneg scenario31AreaRates wRates scenario31IsDonor wHnd
    hnodup V hV0 (fun a ↦ (hp a).1) hImax hα0 hΔα (fun a ↦ (hp a).2.1)
    (fun a ↦ (hp a).2.2.2.2.1) wRates.T htraj
  have hfeas := simulationToPlan_Vstar_isSeirOptFeasible scenario31AreaRates wRates
    scenario31IsDonor wHnd wBudget hnodup hmem V hB htraj hVstar_nn
  let plan := simulationToPlan scenario31AreaRates wRates scenario31IsDonor wHnd order traj.Vstar
  refine ⟨plan, hfeas, ?_⟩
  have hV_eq : ∀ a : Fin 3, plan.V a 0 = V a 0 := by
    have hfun : (fun a : Fin 3 ↦ plan.V a 0) =
        reallocatePriority scenario31AreaRates wRates (fun b ↦ traj.β b 0)
          (fun b ↦ traj.state b 0) (fun b ↦ traj.W b 0) (fun b ↦ V b 0) order := by
      dsimp only [plan]
      simp only [simulationToPlan_V]
      exact simulateSeirV_Vstar_eq scenario31AreaRates wRates scenario31IsDonor wHnd order V 0
    have hre := reallocatePriority_eq_self_of_feasible scenario31AreaRates wRates
      (fun b ↦ traj.β b 0) (fun b ↦ traj.state b 0) (fun b ↦ traj.W b 0)
      (fun b ↦ V b 0) hnodup fun b ↦ ?_
    · exact congrFun (hfun.trans hre)
    · have hβ_b : traj.β b 0 = 0.6 := by
        rw [simulateSeirV_beta_zero]
        fin_cases b
        · exact wParam_bounds.1
        · exact wParam_bounds.2.1
        · exact wParam_bounds.2.2.1
      rw [hβ_b, (simulateSeirV_zero scenario31AreaRates wRates scenario31IsDonor wHnd order V b).1,
        (simulateSeirV_zero scenario31AreaRates wRates scenario31IsDonor wHnd order V b).2]
      have hVle : V b 0 ≤ 1500 := by
        dsimp only [V]; rw [priorityAllocation_def]; dsimp only
        split_ifs
        · norm_num [wBudget, baselineTrustRegionRates_def]
        · norm_num
      refine hVle.trans ?_
      fin_cases b <;>
        norm_num [scenario31AreaRates_def, wRates, baselineDonorArea_def, baselineNondonorArea_def,
          baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def,
          initialWilling_def, willingAfterInfection_def, behaviorInfectious_def]
  intro a
  rw [hV_eq a]
  dsimp only [V]; rw [priorityAllocation_def]; dsimp only
  split_ifs
  · norm_num [wBudget, baselineTrustRegionRates_def]
  · rfl

/-- Three-area (`Fin 3`: 1 donor + 2 nondonors) intended-domain non-vacuity and strict objective
tradeoff witness for exact `λ`-optimality (`IsLambdaOptimal`, ,
): under `scenario31AreaRates`, baseline epidemiological rates over a
`T = 4` day horizon, global mortality weight `ν = 0`, and daily vaccine budget `B(t) = 1500`, there
exist feasible plans `plan₀` (donor-first priority) and `plan₁` (emergence-nondonor-first priority)
with positive initial infections in every area such that `plan₀` is globally `0`-optimal, `plan₁`
is globally `1`-optimal, `plan₀` achieves strictly lower unpenalized mortality `seirOptObjective`,
and `plan₁` achieves strictly lower time-weighted nondonor infectious person-days
`timeWeightedNondonorInfections`. -/
theorem exists_isLambdaOptimal_tradeoff :
    let q : EpidemicRates := { baselineEpidemicRates with T := 4 }
    have hnd : (Finset.univ.filter fun a : Fin 3 ↦ ¬ scenario31IsDonor a).Nonempty :=
      ⟨1, by decide⟩
    let B : ℕ → ℝ := fun _ ↦ baselineTrustRegionRates.B
    q.T = 4 ∧
    ∃ plan₀ plan₁ : SeirOptPlan (Fin 3),
      (∀ a, 0 < (plan₀.state a 0).I) ∧
      (∀ a, 0 < (plan₁.state a 0).I) ∧
      IsLambdaOptimal scenario31AreaRates q scenario31IsDonor hnd B 0 0 plan₀ ∧
      IsLambdaOptimal scenario31AreaRates q scenario31IsDonor hnd B 0 1 plan₁ ∧
      seirOptObjective scenario31IsDonor 0 q.T plan₀ <
        seirOptObjective scenario31IsDonor 0 q.T plan₁ ∧
      timeWeightedNondonorInfections scenario31IsDonor q.T plan₁ <
        timeWeightedNondonorInfections scenario31IsDonor q.T plan₀ := by
  intro q hnd B
  change wRates.T = 4 ∧
    ∃ plan₀ plan₁ : SeirOptPlan (Fin 3),
      (∀ a, 0 < (plan₀.state a 0).I) ∧
      (∀ a, 0 < (plan₁.state a 0).I) ∧
      IsLambdaOptimal scenario31AreaRates wRates scenario31IsDonor wHnd wBudget 0 0 plan₀ ∧
      IsLambdaOptimal scenario31AreaRates wRates scenario31IsDonor wHnd wBudget 0 1 plan₁ ∧
      seirOptObjective scenario31IsDonor 0 wRates.T plan₀ <
        seirOptObjective scenario31IsDonor 0 wRates.T plan₁ ∧
      timeWeightedNondonorInfections scenario31IsDonor wRates.T plan₁ <
        timeWeightedNondonorInfections scenario31IsDonor wRates.T plan₀
  refine ⟨rfl, ?_⟩
  obtain ⟨plan₀, hfeas₀, hV₀⟩ := wExists_priority_plan 0
  obtain ⟨plan₁, hfeas₁, hV₁⟩ := wExists_priority_plan wM1
  obtain ⟨hobj₀, htw₀, _⟩ := wFeasible_affine_formulas hfeas₀
  obtain ⟨_, htw₁, hlag₁⟩ := wFeasible_affine_formulas hfeas₁
  obtain ⟨hobj₁, _, _⟩ := wFeasible_affine_formulas hfeas₁
  obtain ⟨hcD_pos, _, _, hc1_m, hc2_m, hcD_m⟩ := wSlope_bounds
  have hcM_pos : 0 < wCND wM1 := hcD_pos.trans_le hcD_m
  have hI0_pos : ∀ a : Fin 3, 0 < (initialCompartments (scenario31AreaRates a) wRates).I := by
    intro a; fin_cases a <;>
      norm_num [scenario31AreaRates_def, wRates, baselineDonorArea_def, baselineNondonorArea_def,
        baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]
  have hV1_0 : plan₁.V 0 0 = 0 := by
    rw [hV₁ 0]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm wM1_ne_zero
  have hV1_m : wCND 1 * plan₁.V 1 0 + wCND 2 * plan₁.V 2 0 = wCND wM1 * 1500 := by
    rcases wM1_cases with h | h <;> rw [hV₁ 1, hV₁ 2, h] <;> simp
  refine ⟨plan₀, plan₁,
    fun a ↦ by rw [hfeas₀.init_state a]; exact hI0_pos a,
    fun a ↦ by rw [hfeas₁.init_state a]; exact hI0_pos a,
    (isLambdaOptimal_iff _ _ _ _ _ _ _ _).mpr ⟨hfeas₀, fun plan' hfeas' ↦ ?_⟩,
    (isLambdaOptimal_iff _ _ _ _ _ _ _ _).mpr ⟨hfeas₁, fun plan' hfeas' ↦ ?_⟩,
    ?_, ?_⟩
  · have hV'0 : 0 ≤ plan'.V 0 0 := hfeas'.nonneg_V 0 (by omega) 0
    have hV'1 : 0 ≤ plan'.V 1 0 := hfeas'.nonneg_V 0 (by omega) 1
    have hV'2 : 0 ≤ plan'.V 2 0 := hfeas'.nonneg_V 0 (by omega) 2
    have hbud' : plan'.V 0 0 + plan'.V 1 0 + plan'.V 2 0 ≤ 1500 := by
      have hb := hfeas'.budget 0 (by change 0 < 4; omega)
      rw [Fin.sum_univ_three] at hb
      have hB0 : wBudget 0 = 1500 := by norm_num [wBudget, baselineTrustRegionRates_def]
      linarith
    obtain ⟨hobj', _, _⟩ := wFeasible_affine_formulas hfeas'
    change lagrangianObjective scenario31IsDonor 0 0 4 plan₀ ≤
      lagrangianObjective scenario31IsDonor 0 0 4 plan'
    rw [lagrangianObjective_zero_lam, lagrangianObjective_zero_lam, hobj₀, hobj', hV₀ 0]
    simp only [↓reduceIte]
    nlinarith
  · have hV'0 : 0 ≤ plan'.V 0 0 := hfeas'.nonneg_V 0 (by omega) 0
    have hV'1 : 0 ≤ plan'.V 1 0 := hfeas'.nonneg_V 0 (by omega) 1
    have hV'2 : 0 ≤ plan'.V 2 0 := hfeas'.nonneg_V 0 (by omega) 2
    have hbud' : plan'.V 0 0 + plan'.V 1 0 + plan'.V 2 0 ≤ 1500 := by
      have hb := hfeas'.budget 0 (by change 0 < 4; omega)
      rw [Fin.sum_univ_three] at hb
      have hB0 : wBudget 0 = 1500 := by norm_num [wBudget, baselineTrustRegionRates_def]
      linarith
    obtain ⟨_, _, hlag'⟩ := wFeasible_affine_formulas hfeas'
    change lagrangianObjective scenario31IsDonor 0 1 4 plan₁ ≤
      lagrangianObjective scenario31IsDonor 0 1 4 plan'
    rw [hlag₁, hlag', hV1_0]
    nlinarith [hV1_m]
  · change seirOptObjective scenario31IsDonor 0 4 plan₀ <
      seirOptObjective scenario31IsDonor 0 4 plan₁
    rw [hobj₀, hobj₁, hV₀ 0, hV1_0]
    simp only [↓reduceIte]
    nlinarith
  · change timeWeightedNondonorInfections scenario31IsDonor 4 plan₁ <
      timeWeightedNondonorInfections scenario31IsDonor 4 plan₀
    rw [htw₁, htw₀, hV₀ 1, hV₀ 2]
    have h01 : (if (1 : Fin 3) = 0 then (1500 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr (by decide)
    have h02 : (if (2 : Fin 3) = 0 then (1500 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr (by decide)
    rw [h01, h02, mul_zero, mul_zero, sub_zero, sub_zero]
    linarith [hV1_m, mul_pos hcM_pos (by norm_num : (0 : ℝ) < 1500)]

end Papers.arxiv_2303_05917
