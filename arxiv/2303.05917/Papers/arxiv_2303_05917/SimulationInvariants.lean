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

public import Papers.arxiv_2303_05917.Simulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Day Nonnegativity, Willingness, and Behavioral-Ceiling Invariants

Establishes finite- and infinite-horizon trajectory invariants for `simulateSeirV` (Section 3.3,
, Equations , , –
of Holleran, Martonosi, and Veatch, `arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.simulateSeirV_beta_bounds`,
  `Papers.arxiv_2303_05917.simulateSeirV_beta_nonneg`: global bounds
  `α_0 χ_a ≤ β_a(t) ≤ (α_0 + Δα) χ_a` and nonnegativity along any `simulateSeirV` prefix with
  nonnegative nondonor unvaccinated infections.
- `Papers.arxiv_2303_05917.simulateSeirV_nonneg_and_willing`: horizon-bounded nonnegativity of
  all eight compartments and `0 ≤ W_a(t) ≤ S_a(t)` whenever active infections remain within the
  behavioral ceiling `I_a(t) + p^e I_a^V(t) ≤ N_a I_max`.
- `Papers.arxiv_2303_05917.simulateSeirV_nonneg_and_willing_of_effHazard`: joint preservation
  of compartment nonnegativity, `0 ≤ W_a(t) ≤ S_a(t)`, and the exposed/infectious behavioral
  ceiling under the daily effective-susceptible hazard bound
  `β_a(s) ((S_a(s) + p^e p^r S_a^V(s)) / N_a) ≤ 4 γ_a`.
- `Papers.arxiv_2303_05917.simulateSeirV_nonneg_and_willing_invariant`: unconditional
  infinite-horizon preservation whenever `(α_0 + Δα) χ_a ≤ 4 γ_a`.

## Source correspondence

- Section 3.3 nonnegativity & behavioral-ceiling invariants (,
  , , –):
  `simulateSeirV_beta_bounds`, `simulateSeirV_beta_nonneg`, `simulateSeirV_nonneg_and_willing`,
  `simulateSeirV_nonneg_and_willing_of_effHazard`, `simulateSeirV_nonneg_and_willing_invariant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

/-- Global bounds `α_0 χ_a ≤ traj.β a t ≤ (α_0 + Δα) χ_a` on the online simulated area
transmission rate whenever `0 ≤ Δα`, `0 ≤ χ_a`, and cumulative nondonor unvaccinated infections
remain nonnegative on `s ≤ t`. -/
theorem simulateSeirV_beta_bounds {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ)
    (hΔα : 0 ≤ q.Δα) {a : A} (hχ : 0 ≤ (p a).χ) (t : ℕ)
    (hI_nn : ∀ b, ¬ isDonor b → ∀ s ≤ t,
      0 ≤ ((simulateSeirV p q isDonor hnd order V).state b s).I) :
    q.α0 * (p a).χ ≤ (simulateSeirV p q isDonor hnd order V).β a t ∧
      (simulateSeirV p q isDonor hnd order V).β a t ≤ (q.α0 + q.Δα) * (p a).χ := by
  set traj := simulateSeirV p q isDonor hnd order V
  let Ifull : A → ℕ → ℝ := fun b s ↦ (traj.state b s).I
  let Itrunc : A → ℕ → ℝ := fun b s ↦ if s ≤ t then Ifull b s else 0
  have hItrunc_nn : ∀ b s, ¬ isDonor b → 0 ≤ Itrunc b s := by
    intro b s hb
    dsimp only [Itrunc]
    split_ifs with hst
    · exact hI_nn b hb s hst
    · exact le_rfl
  have hIcum_mono : Monotone (cumNondonorInfectious isDonor Itrunc) :=
    monotone_cumNondonorInfectious isDonor hItrunc_nn
  have hIcum_eq : ∀ s ≤ t,
      cumNondonorInfectious isDonor Ifull s = cumNondonorInfectious isDonor Itrunc s := by
    intro s hst
    refine cumNondonorInfectious_congr isDonor fun b _ u hu ↦ ?_
    dsimp only [Itrunc]
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hu.trans hst))).symm
  rw [simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order V a t]
  rw [areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
    (fun b ↦ (p b).χ) (causalEmergenceArea isDonor Ifull q.μ hnd t) a hIcum_eq]
  exact areaInfectionRate_bounds (χ := fun b ↦ (p b).χ) (a := a) hΔα
    (monotone_mutationGammaCDF q.μ q.cv)
    (fun x ↦ ⟨mutationGammaCDF_nonneg _ _ x, mutationGammaCDF_le_one _ _ x⟩)
    q.TD q.L hχ (causalEmergenceArea isDonor Ifull q.μ hnd t) hIcum_mono t

/-- Nonnegativity `0 ≤ traj.β a t` whenever `0 ≤ α_0`, `0 ≤ Δα`, `0 ≤ χ_a`, and nondonor
unvaccinated infectious counts remain nonnegative on `s ≤ t`. -/
theorem simulateSeirV_beta_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ)
    (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) {a : A} (hχ : 0 ≤ (p a).χ) (t : ℕ)
    (hI_nn : ∀ b, ¬ isDonor b → ∀ s ≤ t,
      0 ≤ ((simulateSeirV p q isDonor hnd order V).state b s).I) :
    0 ≤ (simulateSeirV p q isDonor hnd order V).β a t :=
  (mul_nonneg hα0 hχ).trans (simulateSeirV_beta_bounds p q isDonor hnd order V hΔα hχ t hI_nn).1

private lemma simulateSeirV_Vstar_bounds {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hV : ∀ a t, 0 ≤ V a t) (hN : ∀ a, 0 < (p a).N) (hImax : 0 < q.Imax)
    (t : ℕ) {a : A}
    (hW0 : 0 ≤ (simulateSeirV p q isDonor hnd order V).W a t)
    (hβ0 : 0 ≤ (simulateSeirV p q isDonor hnd order V).β a t)
    (hhazU : (simulateSeirV p q isDonor hnd order V).β a t * q.Imax / 4 ≤ 1) :
    0 ≤ (simulateSeirV p q isDonor hnd order V).Vstar a t ∧
      (simulateSeirV p q isDonor hnd order V).Vstar a t ≤
        willingAfterInfection (p a) q ((simulateSeirV p q isDonor hnd order V).β a t)
          ((simulateSeirV p q isDonor hnd order V).state a t)
          ((simulateSeirV p q isDonor hnd order V).W a t) := by
  set traj := simulateSeirV p q isDonor hnd order V
  have hVbounds := reallocatePriority_bounds p q (fun b ↦ traj.β b t)
    (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ V b t) hnodup
  have hcap0 : 0 ≤ willingAfterInfection (p a) q (traj.β a t) (traj.state a t) (traj.W a t) :=
    willingAfterInfection_nonneg hW0 (hN a) hImax hβ0 hhazU
  have hvMin0 : 0 ≤ areaVaxCap (p a) q (traj.β a t) (traj.state a t) (traj.W a t) (V a t) :=
    areaVaxCap_nonneg hcap0 (hV a t)
  have hVeq : traj.Vstar a t = reallocatePriority p q (fun b ↦ traj.β b t)
      (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ V b t) order a :=
    congrFun (simulateSeirV_Vstar_eq p q isDonor hnd order V t) a
  rw [hVeq]
  exact ⟨hvMin0.trans (hVbounds.1 a), hVbounds.2.1 a (hmem a)⟩

private lemma step_ei_cap_invariant {p : AreaRates} {q : EpidemicRates}
    {β : ℝ} (Vstar : ℝ) {x : CompartmentCounts}
    (hx_nn : x.nonneg) (hN : 0 < p.N) (hImax0 : 0 < q.Imax) (hβ0 : 0 ≤ β)
    (hpr0 : 0 ≤ q.pr) (hpe0 : 0 ≤ q.pe) (hrI0 : 0 < q.rI) (hrI1 : q.rI ≤ 1)
    (hγ1 : p.γ ≤ 1)
    (hE_cap : x.E + q.pe * x.EV ≤ (p.γ / q.rI) * (p.N * q.Imax))
    (hI_cap : x.I + q.pe * x.IV ≤ p.N * q.Imax)
    (heff : β * ((x.S + q.pe * q.pr * x.SV) / p.N) ≤ 4 * p.γ) :
    (stepCompartment p q β Vstar x).E + q.pe * (stepCompartment p q β Vstar x).EV ≤
        (p.γ / q.rI) * (p.N * q.Imax) ∧
      (stepCompartment p q β Vstar x).I + q.pe * (stepCompartment p q β Vstar x).IV ≤
        p.N * q.Imax := by
  rcases (CompartmentCounts.nonneg_iff x).mp hx_nn with ⟨hS, hSV, _, _, hI, hIV, _, _⟩
  rw [stepCompartment_def]
  dsimp only
  set IE := behaviorInfectious p.N q.Imax q.pe x.I x.IV
  have hIE0 : 0 ≤ IE :=
    behaviorInfectious_nonneg hN hImax0 (add_nonneg hI (mul_nonneg hpe0 hIV)) hI_cap
  have hIE_cap : IE ≤ p.N * q.Imax / 4 := behaviorInfectious_le_cap hN hImax0
  have hnum0 : 0 ≤ x.S + q.pe * q.pr * x.SV :=
    add_nonneg hS (mul_nonneg (mul_nonneg hpe0 hpr0) hSV)
  have heff0 : 0 ≤ β * ((x.S + q.pe * q.pr * x.SV) / p.N) :=
    mul_nonneg hβ0 (div_nonneg hnum0 hN.le)
  have hin_le :
      β * (x.S / p.N) * IE + q.pe * (q.pr * β * (x.SV / p.N) * IE) ≤ p.γ * (p.N * q.Imax) := by
    calc
      β * (x.S / p.N) * IE + q.pe * (q.pr * β * (x.SV / p.N) * IE)
          = (β * ((x.S + q.pe * q.pr * x.SV) / p.N)) * IE := by ring
      _ ≤ (4 * p.γ) * (p.N * q.Imax / 4) :=
          mul_le_mul heff hIE_cap hIE0 (le_trans heff0 heff)
      _ = p.γ * (p.N * q.Imax) := by ring
  constructor
  · have hrem_le :
        (1 - q.rI) * (x.E + q.pe * x.EV) ≤ (1 - q.rI) * ((p.γ / q.rI) * (p.N * q.Imax)) :=
      mul_le_mul_of_nonneg_left hE_cap (sub_nonneg.mpr hrI1)
    have hidE :
        (x.E + β * (x.S / p.N) * IE - q.rI * x.E) +
          q.pe * (x.EV + q.pr * β * (x.SV / p.N) * IE - q.rI * x.EV) =
          (1 - q.rI) * (x.E + q.pe * x.EV) +
            (β * (x.S / p.N) * IE + q.pe * (q.pr * β * (x.SV / p.N) * IE)) := by
      ring
    have hidCap :
        (1 - q.rI) * ((p.γ / q.rI) * (p.N * q.Imax)) + p.γ * (p.N * q.Imax) =
          (p.γ / q.rI) * (p.N * q.Imax) := by
      field_simp
      ring
    linarith
  · have h1 : (1 - p.γ) * (x.I + q.pe * x.IV) ≤ (1 - p.γ) * (p.N * q.Imax) :=
      mul_le_mul_of_nonneg_left hI_cap (sub_nonneg.mpr hγ1)
    have h2 : q.rI * (x.E + q.pe * x.EV) ≤ q.rI * ((p.γ / q.rI) * (p.N * q.Imax)) :=
      mul_le_mul_of_nonneg_left hE_cap hrI0.le
    have hidI :
        (x.I + q.rI * x.E - p.γ * x.I) + q.pe * (x.IV + q.rI * x.EV - p.γ * x.IV) =
          (1 - p.γ) * (x.I + q.pe * x.IV) + q.rI * (x.E + q.pe * x.EV) := by
      ring
    have hidCap :
        (1 - p.γ) * (p.N * q.Imax) + q.rI * ((p.γ / q.rI) * (p.N * q.Imax)) =
          p.N * q.Imax := by
      field_simp
      ring
    linarith

private lemma simulateSeirV_step_invariant {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hV : ∀ a t, 0 ≤ V a t) (hN : ∀ a, 0 < (p a).N)
    (hImax0 : 0 < q.Imax) (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hpr0 : 0 ≤ q.pr) (hpe0 : 0 ≤ q.pe) (hrI0 : 0 < q.rI) (hrI1 : q.rI ≤ 1)
    (hγ0 : ∀ a, 0 ≤ (p a).γ) (hγ1 : ∀ a, (p a).γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hhazV : ∀ a, q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (t : ℕ)
    (hI_nn : ∀ b, ¬ isDonor b → ∀ s ≤ t,
      0 ≤ ((simulateSeirV p q isDonor hnd order V).state b s).I)
    (a : A)
    (hx_nn : ((simulateSeirV p q isDonor hnd order V).state a t).nonneg)
    (hW0 : 0 ≤ (simulateSeirV p q isDonor hnd order V).W a t)
    (hWS : (simulateSeirV p q isDonor hnd order V).W a t ≤
      ((simulateSeirV p q isDonor hnd order V).state a t).S)
    (hE_cap : ((simulateSeirV p q isDonor hnd order V).state a t).E +
      q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).EV ≤
        ((p a).γ / q.rI) * ((p a).N * q.Imax))
    (hI_cap : ((simulateSeirV p q isDonor hnd order V).state a t).I +
      q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).IV ≤
        (p a).N * q.Imax)
    (heff : (simulateSeirV p q isDonor hnd order V).β a t *
      ((((simulateSeirV p q isDonor hnd order V).state a t).S +
        q.pe * q.pr * ((simulateSeirV p q isDonor hnd order V).state a t).SV) / (p a).N) ≤
      4 * (p a).γ) :
    ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a (t + 1) ∧
      (simulateSeirV p q isDonor hnd order V).W a (t + 1) ≤
        ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).S ∧
      ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).E +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).EV ≤
          ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
      ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).I +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a (t + 1)).IV ≤
          (p a).N * q.Imax := by
  set traj := simulateSeirV p q isDonor hnd order V
  have hβ_bounds :=
    simulateSeirV_beta_bounds p q isDonor hnd order V hΔα (hχ a) t hI_nn
  have hβ0 : 0 ≤ traj.β a t := (mul_nonneg hα0 (hχ a)).trans hβ_bounds.1
  have hhazU_t : traj.β a t * q.Imax / 4 ≤ 1 := by
    have h1 : traj.β a t * q.Imax / 4 ≤ ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 := by
      gcongr; exact hβ_bounds.2
    exact h1.trans (hhazU a)
  have hhazV_t : q.pr * traj.β a t * q.Imax / 4 ≤ 1 := by
    have h1 : q.pr * traj.β a t * q.Imax / 4 ≤ q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 := by
      gcongr; exact hβ_bounds.2
    exact h1.trans (hhazV a)
  have hVstar := simulateSeirV_Vstar_bounds p q isDonor hnd hnodup hmem V hV hN hImax0
    t hW0 hβ0 hhazU_t
  have hstep := step_nonneg_and_willing_invariant
    hx_nn hWS hVstar.1 hVstar.2
    (hN a) hImax0 hβ0 hpr0 hrI0.le hrI1 (hγ0 a) (hγ1 a)
    hpD0 hpD1 hpVD0 hpVD1 hI_cap hpe0 hhazU_t hhazV_t
  have hei := step_ei_cap_invariant (traj.Vstar a t) hx_nn (hN a) hImax0 hβ0 hpr0 hpe0
    hrI0 hrI1 (hγ1 a) hE_cap hI_cap heff
  rw [(simulateSeirV_succ p q isDonor hnd order V a t).1,
    (simulateSeirV_succ p q isDonor hnd order V a t).2]
  exact ⟨hstep.1, hstep.2.1, hstep.2.2, hei.1, hei.2⟩

/-- Horizon-bounded trajectory nonnegativity and willingness invariant: over any horizon `T` along
which active infections stay within the behavioral ceiling `I_a(t) + p^e I_a^V(t) ≤ N_a I_max`,
all eight compartments remain nonnegative and `0 ≤ W_a(t) ≤ S_a(t)` holds for every area `a`
and every day `t ≤ T`. -/
theorem simulateSeirV_nonneg_and_willing {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hV : ∀ a t, 0 ≤ V a t)
    (hN : ∀ a, 0 < (p a).N)
    (hinit : ∀ a, (initialCompartments (p a) q).nonneg ∧
      0 ≤ initialWilling (p a) q ∧ initialWilling (p a) q ≤ (initialCompartments (p a) q).S)
    (hImax : 0 < q.Imax)
    (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hpr0 : 0 ≤ q.pr) (hpe0 : 0 ≤ q.pe)
    (hrI0 : 0 ≤ q.rI) (hrI1 : q.rI ≤ 1) (hγ0 : ∀ a, 0 ≤ (p a).γ) (hγ1 : ∀ a, (p a).γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hhazV : ∀ a, q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (T : ℕ)
    (hload : ∀ a, ∀ s < T,
      ((simulateSeirV p q isDonor hnd order V).state a s).I +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a s).IV ≤ (p a).N * q.Imax) :
    ∀ t ≤ T, ∀ a, ((simulateSeirV p q isDonor hnd order V).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a t ∧
      (simulateSeirV p q isDonor hnd order V).W a t ≤
        ((simulateSeirV p q isDonor hnd order V).state a t).S := by
  have hacc : ∀ t ≤ T, ∀ s ≤ t, ∀ a,
      ((simulateSeirV p q isDonor hnd order V).state a s).nonneg ∧
        0 ≤ (simulateSeirV p q isDonor hnd order V).W a s ∧
        (simulateSeirV p q isDonor hnd order V).W a s ≤
          ((simulateSeirV p q isDonor hnd order V).state a s).S := by
    intro t
    induction t with
    | zero =>
      intro _ s hs a
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      rw [(simulateSeirV_zero p q isDonor hnd order V a).1,
        (simulateSeirV_zero p q isDonor hnd order V a).2]
      exact hinit a
    | succ t ih =>
      intro htT s hs a
      have ht_lt : t < T := Nat.lt_of_succ_le htT
      have ih_le := ih (Nat.le_of_lt ht_lt)
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · set traj := simulateSeirV p q isDonor hnd order V
        have hI_nn : ∀ b, ¬ isDonor b → ∀ u ≤ t, 0 ≤ (traj.state b u).I := by
          intro b _ u hu
          exact ((CompartmentCounts.nonneg_iff _).mp (ih_le u hu b).1).2.2.2.2.1
        have hβ_bounds :=
          simulateSeirV_beta_bounds p q isDonor hnd order V hΔα (hχ a) t hI_nn
        have hβ0 : 0 ≤ traj.β a t := (mul_nonneg hα0 (hχ a)).trans hβ_bounds.1
        have hhazU_t : traj.β a t * q.Imax / 4 ≤ 1 := by
          have h1 : traj.β a t * q.Imax / 4 ≤ ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 := by
            gcongr; exact hβ_bounds.2
          exact h1.trans (hhazU a)
        have hhazV_t : q.pr * traj.β a t * q.Imax / 4 ≤ 1 := by
          have h1 : q.pr * traj.β a t * q.Imax / 4 ≤
              q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 := by
            gcongr; exact hβ_bounds.2
          exact h1.trans (hhazV a)
        rcases ih_le t le_rfl a with ⟨hx_nn, hW0, hWS⟩
        have hVstar := simulateSeirV_Vstar_bounds p q isDonor hnd hnodup hmem V hV hN hImax
          t hW0 hβ0 hhazU_t
        rw [(simulateSeirV_succ p q isDonor hnd order V a t).1,
          (simulateSeirV_succ p q isDonor hnd order V a t).2]
        exact step_nonneg_and_willing_invariant
          hx_nn hWS hVstar.1 hVstar.2
          (hN a) hImax hβ0 hpr0 hrI0 hrI1 (hγ0 a) (hγ1 a)
          hpD0 hpD1 hpVD0 hpVD1 (hload a t ht_lt) hpe0 hhazU_t hhazV_t
      · exact ih_le s (Nat.le_of_lt_succ hlt) a
  exact fun t ht a ↦ hacc t ht t le_rfl a

/-- Horizon-bounded trajectory nonnegativity and behavioral-ceiling invariant under daily
effective-susceptible hazard: over any horizon `T` along which
`β_a(s) ((S_a(s) + p^e p^r S_a^V(s)) / N_a) ≤ 4 γ_a` holds for all `s < T`, all eight
compartments remain nonnegative, `0 ≤ W_a(t) ≤ S_a(t)`,
`E_a(t) + p^e E_a^V(t) ≤ (γ_a / r^I) (N_a I_max)`, and `I_a(t) + p^e I_a^V(t) ≤ N_a I_max`
for every area `a` and every day `t ≤ T`. -/
theorem simulateSeirV_nonneg_and_willing_of_effHazard {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hV : ∀ a t, 0 ≤ V a t)
    (hN : ∀ a, 0 < (p a).N)
    (hinit : ∀ a, (initialCompartments (p a) q).nonneg ∧
      0 ≤ initialWilling (p a) q ∧ initialWilling (p a) q ≤ (initialCompartments (p a) q).S ∧
      (initialCompartments (p a) q).E + q.pe * (initialCompartments (p a) q).EV ≤
        ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
      (initialCompartments (p a) q).I + q.pe * (initialCompartments (p a) q).IV ≤
        (p a).N * q.Imax)
    (hImax : 0 < q.Imax)
    (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hpr0 : 0 ≤ q.pr) (hpe0 : 0 ≤ q.pe)
    (hrI0 : 0 < q.rI) (hrI1 : q.rI ≤ 1) (hγ0 : ∀ a, 0 ≤ (p a).γ) (hγ1 : ∀ a, (p a).γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hhazV : ∀ a, q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (T : ℕ)
    (heffHaz : ∀ a, ∀ s < T,
      (simulateSeirV p q isDonor hnd order V).β a s *
        ((((simulateSeirV p q isDonor hnd order V).state a s).S +
          q.pe * q.pr * ((simulateSeirV p q isDonor hnd order V).state a s).SV) / (p a).N) ≤
        4 * (p a).γ) :
    ∀ t ≤ T, ∀ a, ((simulateSeirV p q isDonor hnd order V).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a t ∧
      (simulateSeirV p q isDonor hnd order V).W a t ≤
        ((simulateSeirV p q isDonor hnd order V).state a t).S ∧
      ((simulateSeirV p q isDonor hnd order V).state a t).E +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).EV ≤
          ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
      ((simulateSeirV p q isDonor hnd order V).state a t).I +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).IV ≤
          (p a).N * q.Imax := by
  have hacc : ∀ t ≤ T, ∀ s ≤ t, ∀ a,
      ((simulateSeirV p q isDonor hnd order V).state a s).nonneg ∧
        0 ≤ (simulateSeirV p q isDonor hnd order V).W a s ∧
        (simulateSeirV p q isDonor hnd order V).W a s ≤
          ((simulateSeirV p q isDonor hnd order V).state a s).S ∧
        ((simulateSeirV p q isDonor hnd order V).state a s).E +
          q.pe * ((simulateSeirV p q isDonor hnd order V).state a s).EV ≤
            ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
        ((simulateSeirV p q isDonor hnd order V).state a s).I +
          q.pe * ((simulateSeirV p q isDonor hnd order V).state a s).IV ≤
            (p a).N * q.Imax := by
    intro t
    induction t with
    | zero =>
      intro _ s hs a
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      rw [(simulateSeirV_zero p q isDonor hnd order V a).1,
        (simulateSeirV_zero p q isDonor hnd order V a).2]
      exact hinit a
    | succ t ih =>
      intro htT s hs a
      have ht_lt : t < T := Nat.lt_of_succ_le htT
      have ih_le := ih (Nat.le_of_lt ht_lt)
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · have hI_nn : ∀ b, ¬ isDonor b → ∀ u ≤ t,
            0 ≤ ((simulateSeirV p q isDonor hnd order V).state b u).I := by
          intro b _ u hu
          exact ((CompartmentCounts.nonneg_iff _).mp (ih_le u hu b).1).2.2.2.2.1
        rcases ih_le t le_rfl a with ⟨hx_nn, hW0, hWS, hE_cap, hI_cap⟩
        exact simulateSeirV_step_invariant p q isDonor hnd hnodup hmem V hV hN hImax hα0 hΔα
          hχ hpr0 hpe0 hrI0 hrI1 hγ0 hγ1 hpD0 hpD1 hpVD0 hpVD1 hhazU hhazV t hI_nn a
          hx_nn hW0 hWS hE_cap hI_cap (heffHaz a t ht_lt)
      · exact ih_le s (Nat.le_of_lt_succ hlt) a
  exact fun t ht a ↦ hacc t ht t le_rfl a

/-- Infinite-horizon trajectory nonnegativity and behavioral-ceiling invariant: whenever
`(α_0 + Δα) χ_a ≤ 4 γ_a` and the initial exposed and infectious compartments satisfy the
behavioral ceiling, all eight compartments remain nonnegative, `0 ≤ W_a(t) ≤ S_a(t)`, and
`I_a(t) + p^e I_a^V(t) ≤ N_a I_max` holds unconditionally for all `t : ℕ`. -/
theorem simulateSeirV_nonneg_and_willing_invariant {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hV : ∀ a t, 0 ≤ V a t)
    (hN : ∀ a, 0 < (p a).N)
    (hinit : ∀ a, (initialCompartments (p a) q).nonneg ∧
      0 ≤ initialWilling (p a) q ∧ initialWilling (p a) q ≤ (initialCompartments (p a) q).S ∧
      (initialCompartments (p a) q).E + q.pe * (initialCompartments (p a) q).EV ≤
        ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
      (initialCompartments (p a) q).I + q.pe * (initialCompartments (p a) q).IV ≤
        (p a).N * q.Imax)
    (hImax : 0 < q.Imax)
    (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hpr0 : 0 ≤ q.pr) (hpr1 : q.pr ≤ 1) (hpe0 : 0 ≤ q.pe) (hpe1 : q.pe ≤ 1)
    (hrI0 : 0 < q.rI) (hrI1 : q.rI ≤ 1) (hγ0 : ∀ a, 0 ≤ (p a).γ) (hγ1 : ∀ a, (p a).γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hdom : ∀ a, (q.α0 + q.Δα) * (p a).χ ≤ 4 * (p a).γ) :
    ∀ t a, ((simulateSeirV p q isDonor hnd order V).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a t ∧
      (simulateSeirV p q isDonor hnd order V).W a t ≤
        ((simulateSeirV p q isDonor hnd order V).state a t).S ∧
      ((simulateSeirV p q isDonor hnd order V).state a t).E +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).EV ≤
          ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
      ((simulateSeirV p q isDonor hnd order V).state a t).I +
        q.pe * ((simulateSeirV p q isDonor hnd order V).state a t).IV ≤
          (p a).N * q.Imax := by
  have hhazV : ∀ a, q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1 := by
    intro a
    have hrate0 : 0 ≤ ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 :=
      div_nonneg (mul_nonneg (mul_nonneg (add_nonneg hα0 hΔα) (hχ a)) hImax.le) (by linarith)
    calc
      q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4
          = q.pr * (((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4) := by ring
      _ ≤ 1 * (((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4) :=
          mul_le_mul_of_nonneg_right hpr1 hrate0
      _ ≤ 1 := by linarith [hhazU a]
  have hacc : ∀ t : ℕ, ∀ s ≤ t, ∀ a,
      ((simulateSeirV p q isDonor hnd order V).state a s).nonneg ∧
        0 ≤ (simulateSeirV p q isDonor hnd order V).W a s ∧
        (simulateSeirV p q isDonor hnd order V).W a s ≤
          ((simulateSeirV p q isDonor hnd order V).state a s).S ∧
        ((simulateSeirV p q isDonor hnd order V).state a s).E +
          q.pe * ((simulateSeirV p q isDonor hnd order V).state a s).EV ≤
            ((p a).γ / q.rI) * ((p a).N * q.Imax) ∧
        ((simulateSeirV p q isDonor hnd order V).state a s).I +
          q.pe * ((simulateSeirV p q isDonor hnd order V).state a s).IV ≤
            (p a).N * q.Imax := by
    intro t
    induction t with
    | zero =>
      intro s hs a
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      rw [(simulateSeirV_zero p q isDonor hnd order V a).1,
        (simulateSeirV_zero p q isDonor hnd order V a).2]
      exact hinit a
    | succ t ih =>
      intro s hs a
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · set traj := simulateSeirV p q isDonor hnd order V
        set x := traj.state a t
        have hI_nn : ∀ b, ¬ isDonor b → ∀ u ≤ t, 0 ≤ (traj.state b u).I := by
          intro b _ u hu
          exact ((CompartmentCounts.nonneg_iff _).mp (ih u hu b).1).2.2.2.2.1
        rcases ih t le_rfl a with ⟨hx_nn, hW0, hWS, hE_cap, hI_cap⟩
        have hβ_bounds :=
          simulateSeirV_beta_bounds p q isDonor hnd order V hΔα (hχ a) t hI_nn
        have htot : x.total = (p a).N :=
          simulateSeirV_population_conserved p q isDonor hnd order V a t
        rcases (CompartmentCounts.nonneg_iff x).mp hx_nn with
          ⟨hS, hSV, hE, hEV, hI, hIV, hD, hR⟩
        have hSSV : x.S + x.SV ≤ (p a).N := by
          rw [← htot, CompartmentCounts.total_def]
          linarith
        have hpepr : q.pe * q.pr ≤ 1 := (mul_le_of_le_one_left hpr0 hpe1).trans hpr1
        have hnum_le : x.S + q.pe * q.pr * x.SV ≤ (p a).N := by
          have h1 : q.pe * q.pr * x.SV ≤ 1 * x.SV := mul_le_mul_of_nonneg_right hpepr hSV
          linarith
        have hfrac_le : (x.S + q.pe * q.pr * x.SV) / (p a).N ≤ 1 :=
          (div_le_one (hN a)).mpr hnum_le
        have hfrac_nn : 0 ≤ (x.S + q.pe * q.pr * x.SV) / (p a).N :=
          div_nonneg (add_nonneg hS (mul_nonneg (mul_nonneg hpe0 hpr0) hSV)) (hN a).le
        have heff : traj.β a t * ((x.S + q.pe * q.pr * x.SV) / (p a).N) ≤ 4 * (p a).γ := by
          have h1 : traj.β a t * ((x.S + q.pe * q.pr * x.SV) / (p a).N) ≤
              ((q.α0 + q.Δα) * (p a).χ) * 1 :=
            mul_le_mul hβ_bounds.2 hfrac_le hfrac_nn (mul_nonneg (add_nonneg hα0 hΔα) (hχ a))
          linarith [hdom a]
        exact simulateSeirV_step_invariant p q isDonor hnd hnodup hmem V hV hN hImax hα0 hΔα
          hχ hpr0 hpe0 hrI0 hrI1 hγ0 hγ1 hpD0 hpD1 hpVD0 hpVD1 hhazU hhazV t hI_nn a
          hx_nn hW0 hWS hE_cap hI_cap heff
      · exact ih s (Nat.le_of_lt_succ hlt) a
  exact fun t a ↦ hacc t t le_rfl a

end Papers.arxiv_2303_05917
