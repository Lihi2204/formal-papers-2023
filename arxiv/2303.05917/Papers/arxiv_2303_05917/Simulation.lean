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

public import Papers.arxiv_2303_05917.PriorityReallocation
public import Papers.arxiv_2303_05917.VariantEmergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Daily Discrete-Time SEIR-V Simulation, Causal Emergence, and Conservation Laws

Formalizes the unclamped discrete-time `SEIR-V` dynamics (Section 3.1, ,
), causal emergence-area selection and Gamma-sigmoid transmission rates
(Section 3.2, –), and Steps 1–2 of the multi-area simulation
algorithm (Section 3.3, ) of Holleran, Martonosi, and Veatch
(`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.stepCompartment`, `Papers.arxiv_2303_05917.stepWilling`,
  `Papers.arxiv_2303_05917.stepCompartment_total`,
  `Papers.arxiv_2303_05917.step_nonneg_and_willing_invariant`: one-day unclamped Euler update,
  total-population conservation, and single-day nonnegativity and `0 ≤ W ≤ S` invariance.
- `Papers.arxiv_2303_05917.SimulationTrajectory`, `Papers.arxiv_2303_05917.causalEmergenceArea`,
  `Papers.arxiv_2303_05917.causalStepPrefix`, `Papers.arxiv_2303_05917.simulateSeirV`: online
  causal emergence detection and full multi-area discrete-time `SEIR-V` simulation.
- `Papers.arxiv_2303_05917.simulateSeirV_zero`, `simulateSeirV_beta_zero`, `simulateSeirV_succ`,
  `simulateSeirV_Vstar_eq`, `simulateSeirV_beta_eq_wholeTrajectory`,
  `simulateSeirV_emergence_coherent`, `simulateSeirV_population_conserved`,
  `simulateSeirV_budget_conserved`, `simulateSeirV_Vstar_fixedPoint`,
  `simulateSeirV_isSeirVDiscreteTrajectory`: recurrence, whole-trajectory coherence, conservation
  laws, `V^*` idempotence, and `SeirVDiscreteTrajectory` embedding.

## Source correspondence

- Section 3.1 Eqs.: `stepCompartment`, `stepWilling`,
  `stepCompartment_total`, `step_nonneg_and_willing_invariant`.
- Section 3.2 Eqs. (–) & Section 3.3 Steps 1–2: `SimulationTrajectory`, `causalEmergenceArea`,
  `causalStepPrefix`,
  `simulateSeirV`, and the `simulateSeirV_*` theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Single-day unclamped difference step and invariance laws -/

/-- One-day unclamped discrete-time Euler update of the eight `SEIR-V` compartments
(`t -> t + 1`, Equation (4), ). -/
noncomputable def stepCompartment (p : AreaRates) (q : EpidemicRates) (β Vstar : ℝ)
    (x : CompartmentCounts) : CompartmentCounts :=
  let IE := behaviorInfectious p.N q.Imax q.pe x.I x.IV
  let infectU := β * (x.S / p.N) * IE
  let infectV := q.pr * β * (x.SV / p.N) * IE
  { S := x.S - Vstar - infectU
    SV := x.SV + Vstar - infectV
    E := x.E + infectU - q.rI * x.E
    EV := x.EV + infectV - q.rI * x.EV
    I := x.I + q.rI * x.E - p.γ * x.I
    IV := x.IV + q.rI * x.EV - p.γ * x.IV
    D := x.D + p.γ * q.pD * x.I + p.γ * q.pVD * x.IV
    R := x.R + p.γ * (1 - q.pD) * x.I + p.γ * (1 - q.pVD) * x.IV }

lemma stepCompartment_def (p : AreaRates) (q : EpidemicRates) (β Vstar : ℝ)
    (x : CompartmentCounts) :
    stepCompartment p q β Vstar x =
      let IE := behaviorInfectious p.N q.Imax q.pe x.I x.IV
      let infectU := β * (x.S / p.N) * IE
      let infectV := q.pr * β * (x.SV / p.N) * IE
      { S := x.S - Vstar - infectU
        SV := x.SV + Vstar - infectV
        E := x.E + infectU - q.rI * x.E
        EV := x.EV + infectV - q.rI * x.EV
        I := x.I + q.rI * x.E - p.γ * x.I
        IV := x.IV + q.rI * x.EV - p.γ * x.IV
        D := x.D + p.γ * q.pD * x.I + p.γ * q.pVD * x.IV
        R := x.R + p.γ * (1 - q.pD) * x.I + p.γ * (1 - q.pVD) * x.IV } := by rfl

/-- One-day update `W(t + 1) = W(t) - β(t) (W(t) / N) I^E(t) - V^*(t)` of vaccine willingness
(Equation (4), ). -/
noncomputable def stepWilling (p : AreaRates) (q : EpidemicRates) (β Vstar : ℝ)
    (x : CompartmentCounts) (W : ℝ) : ℝ :=
  willingAfterInfection p q β x W - Vstar

lemma stepWilling_def (p : AreaRates) (q : EpidemicRates) (β Vstar : ℝ)
    (x : CompartmentCounts) (W : ℝ) :
    stepWilling p q β Vstar x W = willingAfterInfection p q β x W - Vstar := by rfl

/-- Exact discrete total-population conservation:
`(stepCompartment p q β Vstar x).total = x.total`. -/
@[simp] theorem stepCompartment_total (p : AreaRates) (q : EpidemicRates) (β Vstar : ℝ)
    (x : CompartmentCounts) :
    (stepCompartment p q β Vstar x).total = x.total := by
  simp only [CompartmentCounts.total_def, stepCompartment_def]
  ring

/-- Single-day invariant theorem: if `x` is nonnegative, `W ≤ x.S`,
`0 ≤ Vstar ≤ willingAfterInfection p q β x W`, rate bounds hold (`0 ≤ r^I ≤ 1`, `0 ≤ γ ≤ 1`,
`0 ≤ p^D ≤ 1`, `0 ≤ p_V^D ≤ 1`, `0 ≤ p^r`, `0 ≤ p^e`, `0 ≤ β`, `0 < N`, `0 < I_max`), active
infectious load satisfies `I + p^e I^V ≤ N I_max`, and daily infection hazards satisfy
`β I_max / 4 ≤ 1` and `p^r β I_max / 4 ≤ 1`, then `stepCompartment` remains nonnegative and
`0 ≤ stepWilling ≤ (stepCompartment ...).S`. -/
theorem step_nonneg_and_willing_invariant {p : AreaRates} {q : EpidemicRates}
    {β Vstar W : ℝ} {x : CompartmentCounts}
    (hx : x.nonneg) (hWS : W ≤ x.S)
    (hV0 : 0 ≤ Vstar)
    (hVcap : Vstar ≤ willingAfterInfection p q β x W)
    (hN : 0 < p.N) (hImax : 0 < q.Imax) (hβ : 0 ≤ β) (hpr : 0 ≤ q.pr)
    (hrI0 : 0 ≤ q.rI) (hrI1 : q.rI ≤ 1) (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hload : x.I + q.pe * x.IV ≤ p.N * q.Imax) (hpe : 0 ≤ q.pe)
    (hhazU : β * q.Imax / 4 ≤ 1) (hhazV : q.pr * β * q.Imax / 4 ≤ 1) :
    (stepCompartment p q β Vstar x).nonneg ∧
      0 ≤ stepWilling p q β Vstar x W ∧
      stepWilling p q β Vstar x W ≤ (stepCompartment p q β Vstar x).S := by
  rcases (CompartmentCounts.nonneg_iff x).mp hx with ⟨hS, hSV, hE, hEV, hI, hIV, hD, hR⟩
  have hIload0 : 0 ≤ x.I + q.pe * x.IV := add_nonneg hI (mul_nonneg hpe hIV)
  set IE := behaviorInfectious p.N q.Imax q.pe x.I x.IV
  have hIE0 : 0 ≤ IE := behaviorInfectious_nonneg hN hImax hIload0 hload
  have hIE_cap : IE ≤ p.N * q.Imax / 4 := behaviorInfectious_le_cap hN hImax
  have hfrac_le : β * IE / p.N ≤ 1 := by
    calc
      β * IE / p.N ≤ β * (p.N * q.Imax / 4) / p.N := by gcongr
      _ = β * q.Imax / 4 := by field_simp
      _ ≤ 1 := hhazU
  have hW_next0 : 0 ≤ stepWilling p q β Vstar x W := by rw [stepWilling_def]; linarith
  have hW_nextS : stepWilling p q β Vstar x W ≤ (stepCompartment p q β Vstar x).S := by
    rw [stepCompartment_def, stepWilling_def]
    dsimp only
    have hle := willingAfterInfection_le_S_after hWS hfrac_le
    linarith
  have hS_next : 0 ≤ (stepCompartment p q β Vstar x).S := hW_next0.trans hW_nextS
  have hinfectU0 : 0 ≤ β * (x.S / p.N) * IE :=
    mul_nonneg (mul_nonneg hβ (div_nonneg hS hN.le)) hIE0
  have hinfectV0 : 0 ≤ q.pr * β * (x.SV / p.N) * IE :=
    mul_nonneg (mul_nonneg (mul_nonneg hpr hβ) (div_nonneg hSV hN.le)) hIE0
  have hinfectV_le : q.pr * β * (x.SV / p.N) * IE ≤ x.SV := by
    have h1 : q.pr * β * (x.SV / p.N) * IE ≤ q.pr * β * (x.SV / p.N) * (p.N * q.Imax / 4) :=
      mul_le_mul_of_nonneg_left hIE_cap (mul_nonneg (mul_nonneg hpr hβ) (div_nonneg hSV hN.le))
    have h2 : q.pr * β * (x.SV / p.N) * (p.N * q.Imax / 4) = x.SV * (q.pr * β * q.Imax / 4) := by
      field_simp
    have h3 : x.SV * (q.pr * β * q.Imax / 4) ≤ x.SV * 1 :=
      mul_le_mul_of_nonneg_left hhazV hSV
    linarith
  rw [stepCompartment_def, CompartmentCounts.nonneg_iff]
  refine ⟨⟨hS_next, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩, hW_next0, hW_nextS⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · exact add_nonneg (add_nonneg hD (mul_nonneg (mul_nonneg hγ0 hpD0) hI))
      (mul_nonneg (mul_nonneg hγ0 hpVD0) hIV)
  · exact add_nonneg (add_nonneg hR (mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hpD1)) hI))
      (mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hpVD1)) hIV)

/-! ### Causal emergence area and full multi-area simulation -/

/-- Complete trajectory produced by simulating the discrete-time `SEIR-V` model over all days. -/
@[ext] structure SimulationTrajectory (A : Type*) where
  /-- Compartment headcount vector `state a t` in area `a` on day `t`. -/
  state : A → ℕ → CompartmentCounts
  /-- Remaining unvaccinated willing population `W_a(t)` in area `a` on day `t`. -/
  W : A → ℕ → ℝ
  /-- Actual administered vaccinations `V_a^*(t)` on day `t`. -/
  Vstar : A → ℕ → ℝ
  /-- Time-varying area infection rate `β_a(t)` used on day `t`. -/
  β : A → ℕ → ℝ

/-- Causal emergence area `m` on day `t`: once `I_cum(s) ≥ μ` occurs for some `s ≤ t`, returns
`emergenceArea` at the first threshold day `Nat.find h`; prior to reaching `μ`, returns the
running nondonor maximum `emergenceArea isDonor I t hnd`. -/
noncomputable def causalEmergenceArea {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (μ : ℝ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) (t : ℕ) : A :=
  if h : ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I s then
    emergenceArea isDonor I (Nat.find h) hnd
  else
    emergenceArea isDonor I t hnd

lemma causalEmergenceArea_def {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (μ : ℝ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) (t : ℕ) :
    causalEmergenceArea isDonor I μ hnd t =
      if h : ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I s then
        emergenceArea isDonor I (Nat.find h) hnd
      else
        emergenceArea isDonor I t hnd := by rfl

/-- `causalEmergenceArea` always selects a nondonor area. -/
theorem causalEmergenceArea_nondonor {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (μ : ℝ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) (t : ℕ) :
    ¬ isDonor (causalEmergenceArea isDonor I μ hnd t) := by
  rw [causalEmergenceArea_def]
  split_ifs
  · exact emergenceArea_nondonor isDonor I _ hnd
  · exact emergenceArea_nondonor isDonor I t hnd

private lemma emergenceArea_congr {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] {I₁ I₂ : A → ℕ → ℝ} (tStar : ℕ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (h : ∀ b, areaCumInfectious I₁ b tStar = areaCumInfectious I₂ b tStar) :
    emergenceArea isDonor I₁ tStar hnd = emergenceArea isDonor I₂ tStar hnd := by
  rw [emergenceArea_def, emergenceArea_def]
  have hfun : (fun a ↦ areaCumInfectious I₁ a tStar) = (fun a ↦ areaCumInfectious I₂ a tStar) :=
    funext h
  exact congrArg
    (fun g ↦ (Finset.exists_max_image (Finset.univ.filter fun a ↦ ¬ isDonor a) g hnd).choose)
    hfun

/-- Causal invariance of `causalEmergenceArea`: on day `t`, it depends only on `I b s` for
`s ≤ t`. -/
theorem causalEmergenceArea_congr {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] {I₁ I₂ : A → ℕ → ℝ} (μ : ℝ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) {t : ℕ}
    (hI : ∀ b, ∀ s ≤ t, I₁ b s = I₂ b s) :
    causalEmergenceArea isDonor I₁ μ hnd t = causalEmergenceArea isDonor I₂ μ hnd t := by
  classical
  have hIcum : ∀ s ≤ t, cumNondonorInfectious isDonor I₁ s = cumNondonorInfectious isDonor I₂ s :=
    fun s hst ↦ cumNondonorInfectious_congr isDonor fun a _ u hu ↦ hI a u (hu.trans hst)
  have hiff : (∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I₁ s) ↔
      (∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I₂ s) := by
    constructor <;> rintro ⟨s, hst, hs⟩ <;> refine ⟨s, hst, ?_⟩
    · rwa [← hIcum s hst]
    · rwa [hIcum s hst]
  have harea : ∀ u ≤ t, emergenceArea isDonor I₁ u hnd = emergenceArea isDonor I₂ u hnd := by
    intro u hut
    refine emergenceArea_congr isDonor u hnd fun b ↦ ?_
    simp only [areaCumInfectious_def]
    refine Finset.sum_congr rfl fun s hs ↦
      hI b s ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).trans hut)
  rw [causalEmergenceArea_def, causalEmergenceArea_def]
  by_cases hex₁ : ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I₁ s
  · have hex₂ : ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I₂ s := hiff.mp hex₁
    have hts : Nat.find hex₁ = Nat.find hex₂ := by
      congr 1; ext s
      by_cases hst : s ≤ t <;> simp [hst, hIcum]
    simp only [hex₁, hex₂, ↓reduceDIte]
    rw [← hts]
    exact harea (Nat.find hex₁) (Nat.find_spec hex₁).1
  · have hex₂ : ¬ ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I₂ s := mt hiff.mpr hex₁
    simp only [hex₁, hex₂, ↓reduceDIte]
    exact harea t le_rfl

/-- Once `t ≥ firstVariantDay isDonor I μ hreach`, `causalEmergenceArea` agrees permanently with
`emergenceArea isDonor I (firstVariantDay isDonor I μ hreach) hnd`. -/
theorem causalEmergenceArea_eq_emergenceArea_of_ge {A : Type*} [Fintype A]
    (isDonor : A → Prop) [DecidablePred isDonor] (I : A → ℕ → ℝ) (μ : ℝ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (hreach : ∃ s : ℕ, μ ≤ cumNondonorInfectious isDonor I s) {t : ℕ}
    (ht : firstVariantDay isDonor I μ hreach ≤ t) :
    causalEmergenceArea isDonor I μ hnd t =
      emergenceArea isDonor I (firstVariantDay isDonor I μ hreach) hnd := by
  set ts := firstVariantDay isDonor I μ hreach
  have hex : ∃ s ≤ t, μ ≤ cumNondonorInfectious isDonor I s :=
    ⟨ts, ht, firstVariantDay_spec isDonor I μ hreach⟩
  have hfind : Nat.find hex = ts := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨ht, firstVariantDay_spec isDonor I μ hreach⟩
    · by_contra! hlt
      exact (not_le.mpr (firstVariantDay_min isDonor I μ hreach hlt)) (Nat.find_spec hex).2
  rw [causalEmergenceArea_def]
  simp only [hex, ↓reduceDIte, hfind]

/-- Causal prefix recursion computing `(state, W)` on days `0, ..., t` from past daily
unvaccinated infectious counts `I_a(s)` (`s ≤ t`). -/
noncomputable def causalStepPrefix {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (t : ℕ) → (A → Fin (t + 1) → CompartmentCounts) × (A → Fin (t + 1) → ℝ) :=
  Nat.rec
    (fun a _ ↦ initialCompartments (p a) q, fun a _ ↦ initialWilling (p a) q)
    fun t prev ↦
      let Ihist : A → ℕ → ℝ := fun a s ↦
        if h : s ≤ t then (prev.1 a ⟨s, Nat.lt_succ_of_le h⟩).I else 0
      let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
      let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd t
      let βt : A → ℝ := fun a ↦
        areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
          (fun b ↦ (p b).χ) mArea IcumHist a t
      let st : A → CompartmentCounts := fun a ↦ prev.1 a ⟨t, Nat.lt_succ_self t⟩
      let Wt : A → ℝ := fun a ↦ prev.2 a ⟨t, Nat.lt_succ_self t⟩
      let VstarT : A → ℝ := reallocatePriority p q βt st Wt (fun a ↦ V a t) order
      let nextState : A → Fin (t + 2) → CompartmentCounts := fun a k ↦
        if hk : k.1 ≤ t then prev.1 a ⟨k.1, Nat.lt_succ_of_le hk⟩
        else stepCompartment (p a) q (βt a) (VstarT a) (st a)
      let nextW : A → Fin (t + 2) → ℝ := fun a k ↦
        if hk : k.1 ≤ t then prev.2 a ⟨k.1, Nat.lt_succ_of_le hk⟩
        else stepWilling (p a) q (βt a) (VstarT a) (st a) (Wt a)
      (nextState, nextW)

lemma causalStepPrefix_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (t : ℕ) :
    causalStepPrefix p q isDonor hnd order V t =
      Nat.rec
        (motive := fun n ↦ (A → Fin (n + 1) → CompartmentCounts) × (A → Fin (n + 1) → ℝ))
        (fun a _ ↦ initialCompartments (p a) q, fun a _ ↦ initialWilling (p a) q)
        (fun s prev ↦
          let Ihist : A → ℕ → ℝ := fun a u ↦
            if h : u ≤ s then (prev.1 a ⟨u, Nat.lt_succ_of_le h⟩).I else 0
          let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
          let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd s
          let βt : A → ℝ := fun a ↦
            areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
              (fun b ↦ (p b).χ) mArea IcumHist a s
          let st : A → CompartmentCounts := fun a ↦ prev.1 a ⟨s, Nat.lt_succ_self s⟩
          let Wt : A → ℝ := fun a ↦ prev.2 a ⟨s, Nat.lt_succ_self s⟩
          let VstarT : A → ℝ := reallocatePriority p q βt st Wt (fun a ↦ V a s) order
          let nextState : A → Fin (s + 2) → CompartmentCounts := fun a k ↦
            if hk : k.1 ≤ s then prev.1 a ⟨k.1, Nat.lt_succ_of_le hk⟩
            else stepCompartment (p a) q (βt a) (VstarT a) (st a)
          let nextW : A → Fin (s + 2) → ℝ := fun a k ↦
            if hk : k.1 ≤ s then prev.2 a ⟨k.1, Nat.lt_succ_of_le hk⟩
            else stepWilling (p a) q (βt a) (VstarT a) (st a) (Wt a)
          (nextState, nextW)) t := by rfl

private lemma causalStepPrefix_prefix {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (t : ℕ) (a : A) (k : Fin (t + 1)) :
    (causalStepPrefix p q isDonor hnd order V (t + 1)).1 a ⟨k.1, Nat.lt_succ_of_lt k.2⟩ =
        (causalStepPrefix p q isDonor hnd order V t).1 a k ∧
      (causalStepPrefix p q isDonor hnd order V (t + 1)).2 a ⟨k.1, Nat.lt_succ_of_lt k.2⟩ =
        (causalStepPrefix p q isDonor hnd order V t).2 a k := by
  have hk : k.1 ≤ t := Nat.lt_succ_iff.mp k.2
  refine ⟨by simp only [causalStepPrefix_def, hk, ↓reduceDIte],
    by simp only [causalStepPrefix_def, hk, ↓reduceDIte]⟩

private lemma causalStepPrefix_agree {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    ∀ {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (a : A) (k : Fin (t₁ + 1)),
      (causalStepPrefix p q isDonor hnd order V t₂).1 a
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right ht 1)⟩ =
        (causalStepPrefix p q isDonor hnd order V t₁).1 a k ∧
      (causalStepPrefix p q isDonor hnd order V t₂).2 a
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right ht 1)⟩ =
        (causalStepPrefix p q isDonor hnd order V t₁).2 a k := by
  intro t₁ t₂ ht
  induction ht with
  | refl => intro a k; exact ⟨rfl, rfl⟩
  | @step m hm ih =>
    intro a k
    obtain ⟨h1, h2⟩ := ih a k
    have hlt : k.1 < m + 1 := Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hm 1)
    obtain ⟨p1, p2⟩ := causalStepPrefix_prefix p q isDonor hnd order V m a ⟨k.1, hlt⟩
    exact ⟨p1.trans h1, p2.trans h2⟩

/-- Full discrete-time `SEIR-V` simulation driven by planned daily allocations `V` and descending
priority list `order` (Section 3.3, ). -/
noncomputable def simulateSeirV {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) : SimulationTrajectory A where
  state a t := (causalStepPrefix p q isDonor hnd order V t).1 a ⟨t, Nat.lt_succ_self t⟩
  W a t := (causalStepPrefix p q isDonor hnd order V t).2 a ⟨t, Nat.lt_succ_self t⟩
  Vstar a t :=
    let prev := causalStepPrefix p q isDonor hnd order V t
    let Ihist : A → ℕ → ℝ := fun b s ↦
      if h : s ≤ t then (prev.1 b ⟨s, Nat.lt_succ_of_le h⟩).I else 0
    let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
    let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd t
    let βt : A → ℝ := fun b ↦
      areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
        (fun c ↦ (p c).χ) mArea IcumHist b t
    reallocatePriority p q βt
      (fun b ↦ prev.1 b ⟨t, Nat.lt_succ_self t⟩)
      (fun b ↦ prev.2 b ⟨t, Nat.lt_succ_self t⟩)
      (fun b ↦ V b t) order a
  β a t :=
    let prev := causalStepPrefix p q isDonor hnd order V t
    let Ihist : A → ℕ → ℝ := fun b s ↦
      if h : s ≤ t then (prev.1 b ⟨s, Nat.lt_succ_of_le h⟩).I else 0
    let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
    let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd t
    areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
      (fun c ↦ (p c).χ) mArea IcumHist a t

lemma simulateSeirV_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    simulateSeirV p q isDonor hnd order V =
      { state := fun a t ↦ (causalStepPrefix p q isDonor hnd order V t).1 a ⟨t, Nat.lt_succ_self t⟩
        W := fun a t ↦ (causalStepPrefix p q isDonor hnd order V t).2 a ⟨t, Nat.lt_succ_self t⟩
        Vstar := fun a t ↦
          let prev := causalStepPrefix p q isDonor hnd order V t
          let Ihist : A → ℕ → ℝ := fun b s ↦
            if h : s ≤ t then (prev.1 b ⟨s, Nat.lt_succ_of_le h⟩).I else 0
          let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
          let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd t
          let βt : A → ℝ := fun b ↦
            areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
              (fun c ↦ (p c).χ) mArea IcumHist b t
          reallocatePriority p q βt
            (fun b ↦ prev.1 b ⟨t, Nat.lt_succ_self t⟩)
            (fun b ↦ prev.2 b ⟨t, Nat.lt_succ_self t⟩)
            (fun b ↦ V b t) order a
        β := fun a t ↦
          let prev := causalStepPrefix p q isDonor hnd order V t
          let Ihist : A → ℕ → ℝ := fun b s ↦
            if h : s ≤ t then (prev.1 b ⟨s, Nat.lt_succ_of_le h⟩).I else 0
          let IcumHist : ℕ → ℝ := cumNondonorInfectious isDonor Ihist
          let mArea : A := causalEmergenceArea isDonor Ihist q.μ hnd t
          areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
            (fun c ↦ (p c).χ) mArea IcumHist a t } := by rfl

/-- At day `0`, `simulateSeirV` agrees with `initialCompartments` and `initialWilling`
(Step 1 of ). -/
@[simp] theorem simulateSeirV_zero {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) :
    (simulateSeirV p q isDonor hnd order V).state a 0 = initialCompartments (p a) q ∧
      (simulateSeirV p q isDonor hnd order V).W a 0 = initialWilling (p a) q := by
  rw [simulateSeirV_def]
  dsimp only
  rw [causalStepPrefix_def]
  exact ⟨rfl, rfl⟩

/-- At day `0`, the simulated area infection rate equals `α_0 * χ_a` (Step 1 of
). -/
@[simp] theorem simulateSeirV_beta_zero {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) :
    (simulateSeirV p q isDonor hnd order V).β a 0 = q.α0 * (p a).χ := by
  rw [simulateSeirV_def]
  exact areaInfectionRate_zero q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
    (fun c ↦ (p c).χ) _ _ a

/-- Day-to-day state and willingness recurrence of `simulateSeirV` (Step 2 of
). -/
@[simp] theorem simulateSeirV_succ {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) (t : ℕ) :
    let traj := simulateSeirV p q isDonor hnd order V
    traj.state a (t + 1) =
        stepCompartment (p a) q (traj.β a t) (traj.Vstar a t) (traj.state a t) ∧
      traj.W a (t + 1) =
        stepWilling (p a) q (traj.β a t) (traj.Vstar a t) (traj.state a t) (traj.W a t) := by
  have hnot : ¬ (t + 1 ≤ t) := Nat.not_succ_le_self t
  refine ⟨?_, ?_⟩
  · simp only [simulateSeirV_def, causalStepPrefix_def, hnot, ↓reduceDIte]
  · simp only [simulateSeirV_def, causalStepPrefix_def, hnot, ↓reduceDIte]

/-- Exact relation between `simulateSeirV.Vstar` and `reallocatePriority` on day `t`. -/
theorem simulateSeirV_Vstar_eq {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (t : ℕ) :
    let traj := simulateSeirV p q isDonor hnd order V
    (fun a ↦ traj.Vstar a t) = reallocatePriority p q (fun b ↦ traj.β b t)
      (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ V b t) order := by
  intro traj; dsimp only [traj]; rw [simulateSeirV_def]

private lemma simulateSeirV_Ihist_eq {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) (b : A) :
    ((causalStepPrefix p q isDonor hnd order V t).1 b ⟨s, Nat.lt_succ_of_le hst⟩).I =
      ((simulateSeirV p q isDonor hnd order V).state b s).I := by
  have h := (causalStepPrefix_agree p q isDonor hnd order V hst b ⟨s, Nat.lt_succ_self s⟩).1
  rw [simulateSeirV_def]
  exact congrArg CompartmentCounts.I h

/-- Causal = whole-trajectory equivalence for `β_a(t)`: on every day `t`, the online causal
transmission rate `traj.β a t` equals `areaInfectionRate` evaluated on the completed trajectory
`I_a(s) = (traj.state a s).I` and `causalEmergenceArea`. -/
theorem simulateSeirV_beta_eq_wholeTrajectory {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) (t : ℕ) :
    let traj := simulateSeirV p q isDonor hnd order V
    let Ifull : A → ℕ → ℝ := fun b s ↦ (traj.state b s).I
    let IcumFull : ℕ → ℝ := cumNondonorInfectious isDonor Ifull
    traj.β a t =
      areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
        (fun b ↦ (p b).χ) (causalEmergenceArea isDonor Ifull q.μ hnd t) IcumFull a t := by
  intro traj Ifull IcumFull
  let Ihist : A → ℕ → ℝ := fun b s ↦
    if h : s ≤ t then
      ((causalStepPrefix p q isDonor hnd order V t).1 b ⟨s, Nat.lt_succ_of_le h⟩).I
    else 0
  have hI : ∀ b, ∀ s ≤ t, Ihist b s = Ifull b s := by
    intro b s hst
    dsimp [Ihist, Ifull]
    simp only [hst, ↓reduceDIte]
    exact simulateSeirV_Ihist_eq p q isDonor hnd order V hst b
  have hm : causalEmergenceArea isDonor Ihist q.μ hnd t =
      causalEmergenceArea isDonor Ifull q.μ hnd t :=
    causalEmergenceArea_congr isDonor q.μ hnd hI
  have hIcum : ∀ s ≤ t, cumNondonorInfectious isDonor Ihist s = IcumFull s :=
    fun s hst ↦ cumNondonorInfectious_congr isDonor fun b _ u hu ↦ hI b u (hu.trans hst)
  dsimp only [traj]
  rw [simulateSeirV_def]
  dsimp only
  rw [hm]
  exact areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
    (fun b ↦ (p b).χ) (causalEmergenceArea isDonor Ifull q.μ hnd t) a hIcum

/-- Temporal coherence of online variant emergence: once cumulative nondonor infections reach
`q.μ` at `ts = firstVariantDay ... hreach`, for every subsequent day `t ≥ ts` the causal
simulation uses the single time-invariant emergence area `m = emergenceArea isDonor Ifull ts hnd`.
-/
theorem simulateSeirV_emergence_coherent {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ)
    (hreach : ∃ s : ℕ, q.μ ≤ cumNondonorInfectious isDonor
      (fun b u ↦ ((simulateSeirV p q isDonor hnd order V).state b u).I) s)
    {t : ℕ}
    (ht : firstVariantDay isDonor
      (fun b u ↦ ((simulateSeirV p q isDonor hnd order V).state b u).I) q.μ hreach ≤ t)
    (a : A) :
    let traj := simulateSeirV p q isDonor hnd order V
    let Ifull : A → ℕ → ℝ := fun b u ↦ (traj.state b u).I
    let IcumFull : ℕ → ℝ := cumNondonorInfectious isDonor Ifull
    let ts := firstVariantDay isDonor Ifull q.μ hreach
    let m := emergenceArea isDonor Ifull ts hnd
    traj.β a t =
      areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
        (fun b ↦ (p b).χ) m IcumFull a t := by
  intro traj Ifull IcumFull ts m
  rw [simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order V a t,
    causalEmergenceArea_eq_emergenceArea_of_ge isDonor Ifull q.μ hnd hreach ht]

/-- Exact total-population conservation across all days `t` and areas `a`:
`(traj.state a t).total = (p a).N`. -/
theorem simulateSeirV_population_conserved {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) (t : ℕ) :
    ((simulateSeirV p q isDonor hnd order V).state a t).total = (p a).N := by
  induction t with
  | zero => rw [(simulateSeirV_zero p q isDonor hnd order V a).1, initialCompartments_total]
  | succ t ih => rw [(simulateSeirV_succ p q isDonor hnd order V a t).1, stepCompartment_total, ih]

/-- Daily vaccine budget conservation: whenever `order.Nodup` and planned allocations satisfy
`∑ a, V a t ≤ B t`, actual administered vaccinations satisfy `∑ a, traj.Vstar a t ≤ B t`. -/
theorem simulateSeirV_budget_conserved {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (V : A → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ t, ∑ a : A, V a t ≤ B t) (t : ℕ) :
    ∑ a : A, (simulateSeirV p q isDonor hnd order V).Vstar a t ≤ B t := by
  have hle := (reallocatePriority_bounds p q
    (fun b ↦ (simulateSeirV p q isDonor hnd order V).β b t)
    (fun b ↦ (simulateSeirV p q isDonor hnd order V).state b t)
    (fun b ↦ (simulateSeirV p q isDonor hnd order V).W b t)
    (fun b ↦ V b t) hnodup).2.2
  rw [← simulateSeirV_Vstar_eq] at hle
  exact hle.trans (hB t)

private lemma simulateSeirV_beta_and_Vstar_eq_of_prefix {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (t : ℕ)
    (hpref : ∀ s ≤ t, ∀ b,
      (simulateSeirV p q isDonor hnd order
        (simulateSeirV p q isDonor hnd order V).Vstar).state b s =
        (simulateSeirV p q isDonor hnd order V).state b s ∧
      (simulateSeirV p q isDonor hnd order
        (simulateSeirV p q isDonor hnd order V).Vstar).W b s =
        (simulateSeirV p q isDonor hnd order V).W b s) :
    ∀ a,
      (simulateSeirV p q isDonor hnd order
        (simulateSeirV p q isDonor hnd order V).Vstar).β a t =
        (simulateSeirV p q isDonor hnd order V).β a t ∧
      (simulateSeirV p q isDonor hnd order
        (simulateSeirV p q isDonor hnd order V).Vstar).Vstar a t =
        (simulateSeirV p q isDonor hnd order V).Vstar a t := by
  set traj := simulateSeirV p q isDonor hnd order V
  set traj' := simulateSeirV p q isDonor hnd order traj.Vstar
  have hI : ∀ b, ∀ s ≤ t, (traj'.state b s).I = (traj.state b s).I :=
    fun b s hs ↦ congrArg CompartmentCounts.I (hpref s hs b).1
  have hβ : ∀ b, traj'.β b t = traj.β b t := by
    intro b
    rw [simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order traj.Vstar b t,
      simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order V b t,
      causalEmergenceArea_congr isDonor q.μ hnd hI]
    exact areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
      (fun c ↦ (p c).χ) _ b
      fun s hs ↦ cumNondonorInfectious_congr isDonor fun c _ u hu ↦ hI c u (hu.trans hs)
  have hVstar : ∀ a, traj'.Vstar a t = traj.Vstar a t := by
    have hfun : (fun a ↦ traj'.Vstar a t) = (fun a ↦ traj.Vstar a t) := by
      rw [simulateSeirV_Vstar_eq]
      have hβ_fun : (fun b ↦ traj'.β b t) = (fun b ↦ traj.β b t) := funext hβ
      have hst_fun : (fun b ↦ traj'.state b t) = (fun b ↦ traj.state b t) :=
        funext fun b ↦ (hpref t le_rfl b).1
      have hW_fun : (fun b ↦ traj'.W b t) = (fun b ↦ traj.W b t) :=
        funext fun b ↦ (hpref t le_rfl b).2
      rw [hβ_fun, hst_fun, hW_fun]
      refine reallocatePriority_eq_self_of_feasible p q (fun b ↦ traj.β b t)
        (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ traj.Vstar b t) hnodup ?_
      intro b
      exact (reallocatePriority_bounds p q (fun c ↦ traj.β c t)
        (fun c ↦ traj.state c t) (fun c ↦ traj.W c t) (fun c ↦ V c t) hnodup).2.1 b (hmem b)
    exact congrFun hfun
  exact fun a ↦ ⟨hβ a, hVstar a⟩

/-- Idempotence / fixed-point property of administered vaccinations `V^*(t)`:
if `order` is duplicate-free and exhaustive, then re-simulating `simulateSeirV` with planned
allocations `traj.Vstar` leaves `state` and `W` unchanged on `t ≤ T` and leaves `β` and `Vstar`
unchanged on `t < T`. -/
theorem simulateSeirV_Vstar_fixedPoint {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (T : ℕ) :
    let traj := simulateSeirV p q isDonor hnd order V
    let traj' := simulateSeirV p q isDonor hnd order traj.Vstar
    (∀ t ≤ T, ∀ a, traj'.state a t = traj.state a t ∧ traj'.W a t = traj.W a t) ∧
      (∀ t < T, ∀ a, traj'.β a t = traj.β a t ∧ traj'.Vstar a t = traj.Vstar a t) := by
  intro traj traj'
  have hstate : ∀ t ≤ T, ∀ a, traj'.state a t = traj.state a t ∧ traj'.W a t = traj.W a t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htT a
      cases t with
      | zero =>
        have h0' := simulateSeirV_zero p q isDonor hnd order traj.Vstar a
        have h0 := simulateSeirV_zero p q isDonor hnd order V a
        rw [h0'.1, h0'.2, h0.1, h0.2]; exact ⟨rfl, rfl⟩
      | succ t =>
        have ht_lt : t < T := Nat.lt_of_succ_le htT
        have hpref : ∀ s ≤ t, ∀ b,
            traj'.state b s = traj.state b s ∧ traj'.W b s = traj.W b s :=
          fun s hs ↦ ih s (Nat.lt_succ_of_le hs) (hs.trans (Nat.le_of_lt ht_lt))
        have hstep := simulateSeirV_beta_and_Vstar_eq_of_prefix p q isDonor hnd hnodup hmem V t
          hpref a
        have hs' := simulateSeirV_succ p q isDonor hnd order traj.Vstar a t
        have hs := simulateSeirV_succ p q isDonor hnd order V a t
        rw [hs'.1, hs'.2, hs.1, hs.2, hstep.1, hstep.2, (hpref t le_rfl a).1,
          (hpref t le_rfl a).2]
        exact ⟨rfl, rfl⟩
  refine ⟨hstate, fun t htT a ↦ ?_⟩
  exact simulateSeirV_beta_and_Vstar_eq_of_prefix p q isDonor hnd hnodup hmem V t
    (fun s hs ↦ hstate s (hs.trans (Nat.le_of_lt htT))) a

/-- Each area's trajectory in `simulateSeirV` satisfies the discrete-time single-area `SEIR-V`
difference system `SeirVDiscreteTrajectory` from `CompartmentalODE.lean`. -/
theorem simulateSeirV_isSeirVDiscreteTrajectory {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) (a : A) :
    let traj := simulateSeirV p q isDonor hnd order V
    ∃ tr : SeirVDiscreteTrajectory (p a) q (traj.Vstar a) (traj.β a),
      tr.state = traj.state a ∧ tr.W = traj.W a ∧
        tr.IE = fun t ↦ behaviorInfectious (p a).N q.Imax q.pe
          (traj.state a t).I (traj.state a t).IV := by
  intro traj
  have hstep (t : ℕ) := simulateSeirV_succ p q isDonor hnd order V a t
  refine ⟨{
    state := traj.state a, W := traj.W a
    IE := fun t ↦ behaviorInfectious (p a).N q.Imax q.pe (traj.state a t).I (traj.state a t).IV
    IE_eq := fun _ _ ↦ rfl
    step_S := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_SV := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_E := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_EV := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_I := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_IV := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_D := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_R := fun t _ ↦ by rw [(hstep t).1, stepCompartment_def]
    step_W := fun t _ ↦ by rw [(hstep t).2, stepWilling_def, willingAfterInfection_def]
  }, rfl, rfl, rfl⟩

end Papers.arxiv_2303_05917
