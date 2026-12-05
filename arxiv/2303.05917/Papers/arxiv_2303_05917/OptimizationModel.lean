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

public import Papers.arxiv_2303_05917.SimulationInvariants

import Mathlib.Tactic.Linarith

/-!
# The SEIR-OPT Optimization Problem, Simulation Equivalence, and Lagrangian Duality

Formalizes Section 4 (, Equations – and
) and the `λ`-optimality structure of Section 5.1 of
Holleran, Martonosi, and Veatch (`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.SeirOptPlan`,
  `Papers.arxiv_2303_05917.IsSeirOptFeasible`,
  `Papers.arxiv_2303_05917.seirOptObjective`: full `SEIR-OPT` trajectory space, unclamped
  nonlinear feasibility constraints with endogenous causal variant emergence, and weighted mortality
  objective `∑_{a ∈ D} D_a(T) + ν ∑_{a ∉ D} D_a(T)`.
- `Papers.arxiv_2303_05917.simulationToPlan`,
  `Papers.arxiv_2303_05917.isSeirOptFeasible_iff_simulation_fixedPoint`,
  `Papers.arxiv_2303_05917.simulateSeirV_Vstar_nonneg`,
  `Papers.arxiv_2303_05917.simulationToPlan_Vstar_isSeirOptFeasible`,
  `Papers.arxiv_2303_05917.exists_isSeirOptFeasible_of_budget_nonneg`: exact equivalence
  between `SEIR-OPT` feasibility and zero-waste fixed points of `simulateSeirV`, feasibility of
  reallocated simulation trajectories, and non-vacuity under any nonnegative daily budget.
- `Papers.arxiv_2303_05917.timeWeightedNondonorInfections`,
  `Papers.arxiv_2303_05917.lagrangianObjective`: time-weighted Lagrangian surrogate objective
  (`eq:lagr`), weak lower bound `seirOptObjective ≤ lagrangianObjective` for `λ ≥ 0`, and
  monotonicity in `λ`.
- `Papers.arxiv_2303_05917.IsLambdaOptimal`,
  `Papers.arxiv_2303_05917.isLambdaOptimal_zero_iff`,
  `Papers.arxiv_2303_05917.isLambdaOptimal_antitone_nondonorInfections`,
  `Papers.arxiv_2303_05917.isLambdaOptimal_mono_seirOptObjective`: exact `λ`-optimal plans and
  tradeoff laws for time-weighted nondonor infectious person-days versus unpenalized mortality.

## Source correspondence

- Equations (–): `SeirOptPlan`, `IsSeirOptFeasible`,
  `seirOptObjective`, `seirOptObjective_nonneg`.
- Equivalence of `SEIR-OPT` and `simulateSeirV` ( prose): `simulationToPlan`,
  `isSeirOptFeasible_iff_simulation_fixedPoint`, `simulateSeirV_Vstar_nonneg`,
  `simulationToPlan_Vstar_isSeirOptFeasible`, `exists_isSeirOptFeasible_of_budget_nonneg`.
- Equation & Section 5.1 `λ`-optimality:
  `timeWeightedNondonorInfections`, `lagrangianObjective`, `lagrangianObjective_zero_lam`,
  `seirOptObjective_le_lagrangianObjective`, `lagrangianObjective_mono_lam`, `IsLambdaOptimal`,
  `isLambdaOptimal_zero_iff`, `isLambdaOptimal_antitone_nondonorInfections`,
  `isLambdaOptimal_mono_seirOptObjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### SEIR-OPT trajectory plan, feasibility constraints, and objective -/

/-- Trajectory of all compartment, willingness, vaccination, effective infectiousness, and
area infection-rate variables in `SEIR-OPT` across areas `A` and days `t : ℕ`. -/
@[ext] structure SeirOptPlan (A : Type*) where
  /-- Eight-compartment trajectory `state a t`. -/
  state : A → ℕ → CompartmentCounts
  /-- Unvaccinated willing trajectory `W_a(t)`. -/
  W : A → ℕ → ℝ
  /-- Daily vaccine dose allocation `V_a(t)`. -/
  V : A → ℕ → ℝ
  /-- Equivalent behavior-modulated infectiousness trajectory `I_a^E(t)`. -/
  IE : A → ℕ → ℝ
  /-- Endogenous time-varying area infection rate `β_a(t)`. -/
  β : A → ℕ → ℝ

/-- Feasibility predicate for `SEIR-OPT` over time horizon `q.T` and daily vaccine budget `B(t)`
(Equations –). -/
@[ext] structure IsSeirOptFeasible {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (plan : SeirOptPlan A) : Prop where
  /-- Initial compartment counts at `t = 0`. -/
  init_state : ∀ a, plan.state a 0 = initialCompartments (p a) q
  /-- Initial vaccine willingness at `t = 0`. -/
  init_W : ∀ a, plan.W a 0 = initialWilling (p a) q
  /-- Daily vaccine budget constraint `∑_a V_a(t) ≤ B(t)`. -/
  budget : ∀ t < q.T, ∑ a : A, plan.V a t ≤ B t
  /-- Daily update of `W_a(t + 1)`. -/
  step_W : ∀ t < q.T, ∀ a, plan.W a (t + 1) =
    plan.W a t - plan.β a t * (plan.W a t / (p a).N) * plan.IE a t - plan.V a t
  /-- Daily update of `S_a(t + 1)`. -/
  step_S : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).S =
    (plan.state a t).S - plan.V a t - plan.β a t * ((plan.state a t).S / (p a).N) * plan.IE a t
  /-- Daily update of `S_a^V(t + 1)`. -/
  step_SV : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).SV =
    (plan.state a t).SV + plan.V a t -
      q.pr * plan.β a t * ((plan.state a t).SV / (p a).N) * plan.IE a t
  /-- Daily update of `E_a(t + 1)`. -/
  step_E : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).E =
    (plan.state a t).E + plan.β a t * ((plan.state a t).S / (p a).N) * plan.IE a t -
      q.rI * (plan.state a t).E
  /-- Daily update of `E_a^V(t + 1)`. -/
  step_EV : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).EV =
    (plan.state a t).EV + q.pr * plan.β a t * ((plan.state a t).SV / (p a).N) * plan.IE a t -
      q.rI * (plan.state a t).EV
  /-- Daily update of `I_a(t + 1)`. -/
  step_I : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).I =
    (plan.state a t).I + q.rI * (plan.state a t).E - (p a).γ * (plan.state a t).I
  /-- Daily update of `I_a^V(t + 1)`. -/
  step_IV : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).IV =
    (plan.state a t).IV + q.rI * (plan.state a t).EV - (p a).γ * (plan.state a t).IV
  /-- Daily update of `D_a(t + 1)`. -/
  step_D : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).D =
    (plan.state a t).D + (p a).γ * q.pD * (plan.state a t).I +
      (p a).γ * q.pVD * (plan.state a t).IV
  /-- Daily update of `R_a(t + 1)`. -/
  step_R : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).R =
    (plan.state a t).R + (p a).γ * (1 - q.pD) * (plan.state a t).I +
      (p a).γ * (1 - q.pVD) * (plan.state a t).IV
  /-- Equivalent infectious population `I_a^E(t)`. -/
  IE_eq : ∀ t < q.T, ∀ a, plan.IE a t =
    behaviorInfectious (p a).N q.Imax q.pe (plan.state a t).I (plan.state a t).IV
  /-- Endogenous area infection rate `β_a(t)` determined by cumulative nondonor unvaccinated
  infectious person-days (–). -/
  beta_eq : ∀ t < q.T, ∀ a,
    let Ifull : A → ℕ → ℝ := fun b s ↦ (plan.state b s).I
    let IcumFull : ℕ → ℝ := cumNondonorInfectious isDonor Ifull
    let mArea : A := causalEmergenceArea isDonor Ifull q.μ hnd t
    plan.β a t =
      areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
        (fun b ↦ (p b).χ) mArea IcumFull a t
  /-- Compartment nonnegativity across `t = 0, ..., T`. -/
  nonneg_state : ∀ t ≤ q.T, ∀ a, (plan.state a t).nonneg
  /-- Willingness nonnegativity across `t = 0, ..., T`. -/
  nonneg_W : ∀ t ≤ q.T, ∀ a, 0 ≤ plan.W a t
  /-- Vaccination allocation nonnegativity across `t = 0, ..., T`. -/
  nonneg_V : ∀ t ≤ q.T, ∀ a, 0 ≤ plan.V a t

/-- Weighted mortality objective `∑_{a ∈ D} D_a(T) + ν ∑_{a ∉ D} D_a(T)` of `SEIR-OPT`
(`ν = 0` models donor self-interest and `ν = 1` models global altruism, ). -/
noncomputable def seirOptObjective {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (ν : ℝ) (T : ℕ) (plan : SeirOptPlan A) : ℝ :=
  (∑ a : A with isDonor a, (plan.state a T).D) +
    ν * (∑ a : A with ¬ isDonor a, (plan.state a T).D)

lemma seirOptObjective_def {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (ν : ℝ) (T : ℕ) (plan : SeirOptPlan A) :
    seirOptObjective isDonor ν T plan =
      (∑ a : A with isDonor a, (plan.state a T).D) +
        ν * (∑ a : A with ¬ isDonor a, (plan.state a T).D) := by rfl

/-- When `0 ≤ ν`, any feasible `SEIR-OPT` plan has nonnegative weighted mortality objective. -/
theorem seirOptObjective_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ seirOptObjective isDonor ν q.T plan := by
  rw [seirOptObjective_def]
  have hD : ∀ a : A, 0 ≤ (plan.state a q.T).D :=
    fun a ↦ ((CompartmentCounts.nonneg_iff _).mp (hfeas.nonneg_state q.T le_rfl a)).2.2.2.2.2.2.1
  exact add_nonneg (Finset.sum_nonneg fun a _ ↦ hD a)
    (mul_nonneg hν (Finset.sum_nonneg fun a _ ↦ hD a))

/-! ### Equivalence between `SEIR-OPT` feasibility and `simulateSeirV` fixed points -/

private lemma plan_beta_eq_traj_beta {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    (order : List A) (plan : SeirOptPlan A) (t : ℕ)
    (hβ_plan : ∀ a,
      let Ifull : A → ℕ → ℝ := fun b s ↦ (plan.state b s).I
      let IcumFull : ℕ → ℝ := cumNondonorInfectious isDonor Ifull
      let mArea : A := causalEmergenceArea isDonor Ifull q.μ hnd t
      plan.β a t =
        areaInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
          (fun b ↦ (p b).χ) mArea IcumFull a t)
    (hI : ∀ b, ∀ s ≤ t, (plan.state b s).I =
      ((simulateSeirV p q isDonor hnd order plan.V).state b s).I)
    (a : A) :
    plan.β a t = (simulateSeirV p q isDonor hnd order plan.V).β a t := by
  rw [hβ_plan a, simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order plan.V a t,
    causalEmergenceArea_congr isDonor q.μ hnd hI]
  exact areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
    (fun b ↦ (p b).χ) _ a
    fun s hs ↦ cumNondonorInfectious_congr isDonor fun b _ u hu ↦ hI b u (hu.trans hs)

private lemma feasible_V_le_willingAfterInfection {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    {t : ℕ} (ht_lt : t < q.T) (a : A) :
    plan.V a t ≤ willingAfterInfection (p a) q (plan.β a t) (plan.state a t) (plan.W a t) := by
  have hW1 : 0 ≤ plan.W a (t + 1) := hfeas.nonneg_W (t + 1) (Nat.succ_le_of_lt ht_lt) a
  rw [hfeas.step_W t ht_lt a, hfeas.IE_eq t ht_lt a] at hW1
  rw [willingAfterInfection_def]
  linarith

private lemma seirOptFeasible_state_eq_simulateSeirV {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    {order : List A} (hnodup : order.Nodup) :
    ∀ t ≤ q.T,
      (∀ a, plan.state a t = (simulateSeirV p q isDonor hnd order plan.V).state a t ∧
        plan.W a t = (simulateSeirV p q isDonor hnd order plan.V).W a t) ∧
      (t < q.T → ∀ a,
        plan.β a t = (simulateSeirV p q isDonor hnd order plan.V).β a t ∧
        (simulateSeirV p q isDonor hnd order plan.V).Vstar a t = plan.V a t) := by
  set traj := simulateSeirV p q isDonor hnd order plan.V
  have hacc : ∀ t ≤ q.T, ∀ s ≤ t, ∀ a,
      plan.state a s = traj.state a s ∧ plan.W a s = traj.W a s := by
    intro t
    induction t with
    | zero =>
      intro _ s hs a
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      rw [hfeas.init_state a, hfeas.init_W a,
        (simulateSeirV_zero p q isDonor hnd order plan.V a).1,
        (simulateSeirV_zero p q isDonor hnd order plan.V a).2]
      exact ⟨rfl, rfl⟩
    | succ t ih =>
      intro htT s hs a
      have ht_lt : t < q.T := Nat.lt_of_succ_le htT
      have ih_le := ih (Nat.le_of_lt ht_lt)
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · have hIeq : ∀ b, ∀ u ≤ t, (plan.state b u).I = (traj.state b u).I :=
          fun b u hu ↦ congrArg CompartmentCounts.I (ih_le u hu b).1
        have hβ_t : ∀ b, plan.β b t = traj.β b t :=
          fun b ↦ plan_beta_eq_traj_beta order plan t (hfeas.beta_eq t ht_lt) hIeq b
        have hV_feas : ∀ b, plan.V b t ≤
            willingAfterInfection (p b) q (traj.β b t) (traj.state b t) (traj.W b t) :=
          fun b ↦ by
            obtain ⟨hsb, hwb⟩ := ih_le t le_rfl b
            rw [← hsb, ← hwb, ← hβ_t b]
            exact feasible_V_le_willingAfterInfection hfeas ht_lt b
        have hVstar_t : (fun b ↦ traj.Vstar b t) = (fun b ↦ plan.V b t) := by
          rw [simulateSeirV_Vstar_eq]
          exact reallocatePriority_eq_self_of_feasible p q (fun b ↦ traj.β b t)
            (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ plan.V b t) hnodup hV_feas
        obtain ⟨hsa, hwa⟩ := ih_le t le_rfl a
        have hvsa : traj.Vstar a t = plan.V a t := congrFun hVstar_t a
        have hst_eq : plan.state a (t + 1) = traj.state a (t + 1) := by
          rw [(simulateSeirV_succ p q isDonor hnd order plan.V a t).1,
            ← hsa, ← hβ_t a, hvsa, stepCompartment_def]
          dsimp only
          rw [← hfeas.IE_eq t ht_lt a]
          ext <;> simp only [hfeas.step_S t ht_lt a, hfeas.step_SV t ht_lt a,
            hfeas.step_E t ht_lt a, hfeas.step_EV t ht_lt a, hfeas.step_I t ht_lt a,
            hfeas.step_IV t ht_lt a, hfeas.step_D t ht_lt a, hfeas.step_R t ht_lt a]
        have hw_eq : plan.W a (t + 1) = traj.W a (t + 1) := by
          rw [(simulateSeirV_succ p q isDonor hnd order plan.V a t).2,
            ← hsa, ← hwa, ← hβ_t a, hvsa, stepWilling_def, willingAfterInfection_def,
            ← hfeas.IE_eq t ht_lt a, hfeas.step_W t ht_lt a]
        exact ⟨hst_eq, hw_eq⟩
      · exact ih_le s (Nat.le_of_lt_succ hlt) a
  intro t htT
  refine ⟨hacc t htT t le_rfl, fun ht_lt a ↦ ?_⟩
  have hIeq : ∀ b, ∀ s ≤ t, (plan.state b s).I = (traj.state b s).I :=
    fun b s hs ↦ congrArg CompartmentCounts.I (hacc t htT s hs b).1
  have hβ_all : ∀ b, plan.β b t = traj.β b t :=
    fun b ↦ plan_beta_eq_traj_beta order plan t (hfeas.beta_eq t ht_lt) hIeq b
  have hV_feas : ∀ b, plan.V b t ≤
      willingAfterInfection (p b) q (traj.β b t) (traj.state b t) (traj.W b t) := fun b ↦ by
    obtain ⟨hsb, hwb⟩ := hacc t htT t le_rfl b
    rw [← hsb, ← hwb, ← hβ_all b]
    exact feasible_V_le_willingAfterInfection hfeas ht_lt b
  refine ⟨hβ_all a, ?_⟩
  rw [congrFun (simulateSeirV_Vstar_eq p q isDonor hnd order plan.V t) a]
  exact congrFun (reallocatePriority_eq_self_of_feasible p q (fun b ↦ traj.β b t)
    (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ plan.V b t) hnodup hV_feas) a

/-- Lift a planned vaccination schedule `V` and its `simulateSeirV` trajectory to a
`SeirOptPlan`. -/
noncomputable def simulationToPlan {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) : SeirOptPlan A :=
  let traj := simulateSeirV p q isDonor hnd order V
  { state := traj.state, W := traj.W, V := V,
    IE := fun a t ↦
      behaviorInfectious (p a).N q.Imax q.pe (traj.state a t).I (traj.state a t).IV,
    β := traj.β }

lemma simulationToPlan_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    simulationToPlan p q isDonor hnd order V =
      let traj := simulateSeirV p q isDonor hnd order V
      { state := traj.state, W := traj.W, V := V,
        IE := fun a t ↦
          behaviorInfectious (p a).N q.Imax q.pe (traj.state a t).I (traj.state a t).IV,
        β := traj.β } := by rfl

@[simp] lemma simulationToPlan_state {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (simulationToPlan p q isDonor hnd order V).state =
      (simulateSeirV p q isDonor hnd order V).state := by
  rw [simulationToPlan_def]

@[simp] lemma simulationToPlan_W {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (simulationToPlan p q isDonor hnd order V).W =
      (simulateSeirV p q isDonor hnd order V).W := by
  rw [simulationToPlan_def]

@[simp] lemma simulationToPlan_V {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (simulationToPlan p q isDonor hnd order V).V = V := by
  rw [simulationToPlan_def]

@[simp] lemma simulationToPlan_IE {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (simulationToPlan p q isDonor hnd order V).IE = fun a t ↦
      behaviorInfectious (p a).N q.Imax q.pe
        ((simulateSeirV p q isDonor hnd order V).state a t).I
        ((simulateSeirV p q isDonor hnd order V).state a t).IV := by
  rw [simulationToPlan_def]

@[simp] lemma simulationToPlan_β {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (V : A → ℕ → ℝ) :
    (simulationToPlan p q isDonor hnd order V).β =
      (simulateSeirV p q isDonor hnd order V).β := by
  rw [simulationToPlan_def]

/-- Exact equivalence between `SEIR-OPT` feasibility and zero-waste `simulateSeirV` fixed
points: `plan` is feasible for `SEIR-OPT` iff `plan` agrees on `[0, T]` with `simulateSeirV`
driven by `plan.V`, satisfies nonnegativity of `state`, `W`, and `V`, meets the daily budget on
`t < T`, matches `IE` and `β`, and incurs zero dose waste (`V^*(t) = V(t)`). -/
theorem isSeirOptFeasible_iff_simulation_fixedPoint {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) {order : List A} (hnodup : order.Nodup) (plan : SeirOptPlan A) :
    IsSeirOptFeasible p q isDonor hnd B plan ↔
      (∀ t ≤ q.T, ∀ a,
        plan.state a t = (simulateSeirV p q isDonor hnd order plan.V).state a t ∧
        plan.W a t = (simulateSeirV p q isDonor hnd order plan.V).W a t ∧
        (plan.state a t).nonneg ∧
        0 ≤ plan.W a t ∧
        0 ≤ plan.V a t) ∧
      (∀ t < q.T,
        (∑ a : A, plan.V a t ≤ B t) ∧
        ∀ a,
          plan.IE a t =
            behaviorInfectious (p a).N q.Imax q.pe (plan.state a t).I (plan.state a t).IV ∧
          plan.β a t = (simulateSeirV p q isDonor hnd order plan.V).β a t ∧
          (simulateSeirV p q isDonor hnd order plan.V).Vstar a t = plan.V a t) := by
  set traj := simulateSeirV p q isDonor hnd order plan.V
  constructor
  · intro hfeas
    have hst := seirOptFeasible_state_eq_simulateSeirV hfeas hnodup
    refine ⟨fun t htT a ↦ ?_, fun t ht_lt ↦ ⟨hfeas.budget t ht_lt, fun a ↦ ?_⟩⟩
    · obtain ⟨h1, h2⟩ := (hst t htT).1 a
      exact ⟨h1, h2, hfeas.nonneg_state t htT a, hfeas.nonneg_W t htT a, hfeas.nonneg_V t htT a⟩
    · obtain ⟨hβ_t, hvstar_t⟩ := (hst t (Nat.le_of_lt ht_lt)).2 ht_lt a
      exact ⟨hfeas.IE_eq t ht_lt a, hβ_t, hvstar_t⟩
  · rintro ⟨hstate, hbud⟩
    refine {
      init_state := fun a ↦ by
        rw [(hstate 0 (Nat.zero_le q.T) a).1,
          (simulateSeirV_zero p q isDonor hnd order plan.V a).1]
      init_W := fun a ↦ by
        rw [(hstate 0 (Nat.zero_le q.T) a).2.1,
          (simulateSeirV_zero p q isDonor hnd order plan.V a).2]
      budget := fun t ht ↦ (hbud t ht).1
      step_W := fun t ht a ↦ ?_
      step_S := fun t ht a ↦ ?_
      step_SV := fun t ht a ↦ ?_
      step_E := fun t ht a ↦ ?_
      step_EV := fun t ht a ↦ ?_
      step_I := fun t ht a ↦ ?_
      step_IV := fun t ht a ↦ ?_
      step_D := fun t ht a ↦ ?_
      step_R := fun t ht a ↦ ?_
      IE_eq := fun t ht a ↦ ((hbud t ht).2 a).1
      beta_eq := fun t ht a ↦ by
        have hI : ∀ b, ∀ s ≤ t, (traj.state b s).I = (plan.state b s).I := fun b s hst ↦
          (congrArg CompartmentCounts.I ((hstate s (hst.trans (Nat.le_of_lt ht)) b).1)).symm
        rw [((hbud t ht).2 a).2.1,
          simulateSeirV_beta_eq_wholeTrajectory p q isDonor hnd order plan.V a t,
          causalEmergenceArea_congr isDonor q.μ hnd hI]
        exact areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
          (fun b ↦ (p b).χ) _ a
          fun s hs ↦ cumNondonorInfectious_congr isDonor fun b _ u hu ↦ hI b u (hu.trans hs)
      nonneg_state := fun t ht a ↦ (hstate t ht a).2.2.1
      nonneg_W := fun t ht a ↦ (hstate t ht a).2.2.2.1
      nonneg_V := fun t ht a ↦ (hstate t ht a).2.2.2.2
    }
    all_goals
      have htT : t ≤ q.T := Nat.le_of_lt ht
      have ht1T : t + 1 ≤ q.T := Nat.succ_le_of_lt ht
      obtain ⟨hst_t, hw_t, _, _, _⟩ := hstate t htT a
      obtain ⟨hst_t1, hw_t1, _, _, _⟩ := hstate (t + 1) ht1T a
      obtain ⟨hIE_plan, hβ_t, hvstar_t⟩ := (hbud t ht).2 a
      have hsucc := simulateSeirV_succ p q isDonor hnd order plan.V a t
      dsimp only at hsucc
      have hIE_t : plan.IE a t =
          behaviorInfectious (p a).N q.Imax q.pe (traj.state a t).I (traj.state a t).IV := by
        rw [hIE_plan, hst_t]
    · rw [hw_t1, hsucc.2, hvstar_t, stepWilling_def, willingAfterInfection_def,
        ← hIE_t, hw_t, hβ_t]
    · rw [hst_t1, hsucc.1, hvstar_t, stepCompartment_def]; dsimp only
      rw [← hIE_t, hst_t, hβ_t]
    · rw [hst_t1, hsucc.1, hvstar_t, stepCompartment_def]; dsimp only
      rw [← hIE_t, hst_t, hβ_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [← hIE_t, hst_t, hβ_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [← hIE_t, hst_t, hβ_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [hst_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [hst_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [hst_t]
    · rw [hst_t1, hsucc.1, stepCompartment_def]; dsimp only; rw [hst_t]

/-- Nonnegativity of reallocated doses `(simulateSeirV ...).Vstar a t` across `t ≤ T` whenever
`order.Nodup`, `0 ≤ V`, compartments and `W` remain nonnegative on `t ≤ T`, and daily hazard
bounds `((α_0 + Δα) χ_a) I_max / 4 ≤ 1` hold. -/
theorem simulateSeirV_Vstar_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    {order : List A} (hnodup : order.Nodup)
    (V : A → ℕ → ℝ) (hV0 : ∀ a t, 0 ≤ V a t)
    (hN : ∀ a, 0 < (p a).N) (hImax : 0 < q.Imax)
    (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (T : ℕ)
    (htraj : ∀ t ≤ T, ∀ a,
      ((simulateSeirV p q isDonor hnd order V).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a t) :
    ∀ t ≤ T, ∀ a, 0 ≤ (simulateSeirV p q isDonor hnd order V).Vstar a t := by
  intro t ht a
  set traj := simulateSeirV p q isDonor hnd order V
  have hI_nn : ∀ b, ¬ isDonor b → ∀ s ≤ t, 0 ≤ (traj.state b s).I := fun b _ s hs ↦
    ((CompartmentCounts.nonneg_iff _).mp (htraj s (hs.trans ht) b).1).2.2.2.2.1
  have hβ_bounds := simulateSeirV_beta_bounds p q isDonor hnd order V hΔα (hχ a) t hI_nn
  have hβ0 : 0 ≤ traj.β a t := (mul_nonneg hα0 (hχ a)).trans hβ_bounds.1
  have hhaz_t : traj.β a t * q.Imax / 4 ≤ 1 := by
    have h1 : traj.β a t * q.Imax / 4 ≤ ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 := by
      gcongr; exact hβ_bounds.2
    exact h1.trans (hhazU a)
  have hcap0 : 0 ≤ willingAfterInfection (p a) q (traj.β a t) (traj.state a t) (traj.W a t) :=
    willingAfterInfection_nonneg (htraj t ht a).2 (hN a) hImax hβ0 hhaz_t
  have hVeq : traj.Vstar a t = reallocatePriority p q (fun b ↦ traj.β b t)
      (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ V b t) order a :=
    congrFun (simulateSeirV_Vstar_eq p q isDonor hnd order V t) a
  rw [hVeq]
  exact reallocatePriority_nonneg p q (fun b ↦ traj.β b t)
    (fun b ↦ traj.state b t) (fun b ↦ traj.W b t) (fun b ↦ V b t) hnodup (hV0 a t) hcap0

/-- Feasibility of reallocated simulation trajectories: given any daily vaccine schedule `V` within
budget `∑ a, V a t ≤ B t` on `t < q.T` whose `simulateSeirV` trajectory has nonnegative
compartments, willingness `W`, and reallocated doses `V^*` on `t ≤ q.T`, lifting `traj.Vstar`
via `simulationToPlan` yields a feasible `SEIR-OPT` plan. -/
theorem simulationToPlan_Vstar_isSeirOptFeasible {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (V : A → ℕ → ℝ) (hB : ∀ t < q.T, ∑ a : A, V a t ≤ B t)
    (htraj : ∀ t ≤ q.T, ∀ a,
      ((simulateSeirV p q isDonor hnd order V).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V).W a t)
    (hVstar_nn : ∀ t ≤ q.T, ∀ a,
      0 ≤ (simulateSeirV p q isDonor hnd order V).Vstar a t) :
    IsSeirOptFeasible p q isDonor hnd B
      (simulationToPlan p q isDonor hnd order (simulateSeirV p q isDonor hnd order V).Vstar) := by
  set traj := simulateSeirV p q isDonor hnd order V
  set plan := simulationToPlan p q isDonor hnd order traj.Vstar
  set traj' := simulateSeirV p q isDonor hnd order traj.Vstar
  have hfp := simulateSeirV_Vstar_fixedPoint p q isDonor hnd hnodup hmem V q.T
  dsimp only at hfp
  refine (isSeirOptFeasible_iff_simulation_fixedPoint p q isDonor hnd B hnodup plan).mpr
    ⟨fun t ht a ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hnn, hW0⟩ := htraj t ht a
    exact ⟨rfl, rfl, show (traj'.state a t).nonneg from (hfp.1 t ht a).1 ▸ hnn,
      show 0 ≤ traj'.W a t from (hfp.1 t ht a).2 ▸ hW0, hVstar_nn t ht a⟩
  · refine ⟨?_, fun a ↦ ⟨rfl, rfl, (hfp.2 t ht a).2⟩⟩
    let B' : ℕ → ℝ := fun s ↦ if s < q.T then B s else ∑ b : A, V b s
    have hB' : ∀ s, ∑ b : A, V b s ≤ B' s := fun s ↦ by
      dsimp only [B']; split_ifs with hs <;> [exact hB s hs; exact le_rfl]
    have hcons := simulateSeirV_budget_conserved p q isDonor hnd hnodup V B' hB' t
    change ∑ a : A, traj.Vstar a t ≤ B t
    simpa [B', ht] using hcons

/-- Non-vacuity of `SEIR-OPT` under any nonnegative daily budget schedule: whenever `0 ≤ B(t)` for
all `t < q.T`, standard epidemiological rate bounds hold, initial states satisfy `nonneg` and
`0 ≤ W(0) ≤ S(0)`, daily unvaccinated and vaccinated hazards do not exceed `1`, and the zero-dose
trajectory stays within the behavioral ceiling `I + p^e I^V ≤ N I_max` on `t < q.T`, there exists a
feasible `SEIR-OPT` plan. -/
theorem exists_isSeirOptFeasible_of_budget_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (hB : ∀ t < q.T, 0 ≤ B t)
    (hN : ∀ a, 0 < (p a).N)
    (hinit : ∀ a, (initialCompartments (p a) q).nonneg ∧
      0 ≤ initialWilling (p a) q ∧ initialWilling (p a) q ≤ (initialCompartments (p a) q).S)
    (hImax : 0 < q.Imax) (hα0 : 0 ≤ q.α0) (hΔα : 0 ≤ q.Δα) (hχ : ∀ a, 0 ≤ (p a).χ)
    (hpr0 : 0 ≤ q.pr) (hpe0 : 0 ≤ q.pe)
    (hrI0 : 0 ≤ q.rI) (hrI1 : q.rI ≤ 1) (hγ0 : ∀ a, 0 ≤ (p a).γ) (hγ1 : ∀ a, (p a).γ ≤ 1)
    (hpD0 : 0 ≤ q.pD) (hpD1 : q.pD ≤ 1) (hpVD0 : 0 ≤ q.pVD) (hpVD1 : q.pVD ≤ 1)
    (hhazU : ∀ a, ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hhazV : ∀ a, q.pr * ((q.α0 + q.Δα) * (p a).χ) * q.Imax / 4 ≤ 1)
    (hload : ∀ a, ∀ s < q.T,
      ((simulateSeirV p q isDonor hnd Finset.univ.toList (fun _ _ ↦ 0)).state a s).I +
        q.pe * ((simulateSeirV p q isDonor hnd Finset.univ.toList (fun _ _ ↦ 0)).state a s).IV ≤
        (p a).N * q.Imax) :
    ∃ plan : SeirOptPlan A, IsSeirOptFeasible p q isDonor hnd B plan := by
  let order : List A := Finset.univ.toList
  have hnodup : order.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ a, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  let V0 : A → ℕ → ℝ := fun _ _ ↦ 0
  have hB0 : ∀ t < q.T, ∑ a : A, V0 a t ≤ B t := fun t ht ↦ by
    simp only [V0, Finset.sum_const_zero]; exact hB t ht
  have hV0 : ∀ a t, 0 ≤ V0 a t := fun _ _ ↦ le_rfl
  have htraj := simulateSeirV_nonneg_and_willing p q isDonor hnd hnodup hmem V0 hV0 hN hinit
    hImax hα0 hΔα hχ hpr0 hpe0 hrI0 hrI1 hγ0 hγ1 hpD0 hpD1 hpVD0 hpVD1 hhazU hhazV q.T hload
  have htraj' : ∀ t ≤ q.T, ∀ a,
      ((simulateSeirV p q isDonor hnd order V0).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order V0).W a t :=
    fun t ht a ↦ ⟨(htraj t ht a).1, (htraj t ht a).2.1⟩
  have hVstar_nn := simulateSeirV_Vstar_nonneg p q isDonor hnd hnodup V0 hV0 hN hImax hα0 hΔα hχ
    hhazU q.T htraj'
  exact ⟨simulationToPlan p q isDonor hnd order
      (simulateSeirV p q isDonor hnd order V0).Vstar,
    simulationToPlan_Vstar_isSeirOptFeasible p q isDonor hnd B hnodup hmem
      V0 hB0 htraj' hVstar_nn⟩

/-! ### Lagrangian surrogate objective and `λ`-optimality -/

/-- Time-weighted nondonor unvaccinated infectious person-days
`∑_{a ∉ D} ∑_{t=1}^T I_a(t) (T - t)`. -/
noncomputable def timeWeightedNondonorInfections {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (T : ℕ) (plan : SeirOptPlan A) : ℝ :=
  ∑ a : A with ¬ isDonor a, ∑ t ∈ Finset.Icc 1 T,
    (plan.state a t).I * ((T - t : ℕ) : ℝ)

lemma timeWeightedNondonorInfections_def {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (T : ℕ) (plan : SeirOptPlan A) :
    timeWeightedNondonorInfections isDonor T plan =
      ∑ a : A with ¬ isDonor a, ∑ t ∈ Finset.Icc 1 T,
        (plan.state a t).I * ((T - t : ℕ) : ℝ) := by rfl

/-- Time-weighted Lagrangian surrogate objective for `SEIR-OPT`:
`seirOptObjective isDonor ν T plan + λ * timeWeightedNondonorInfections isDonor T plan`. -/
noncomputable def lagrangianObjective {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (ν lam : ℝ) (T : ℕ) (plan : SeirOptPlan A) : ℝ :=
  seirOptObjective isDonor ν T plan + lam * timeWeightedNondonorInfections isDonor T plan

lemma lagrangianObjective_def {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (ν lam : ℝ) (T : ℕ) (plan : SeirOptPlan A) :
    lagrangianObjective isDonor ν lam T plan =
      seirOptObjective isDonor ν T plan +
        lam * timeWeightedNondonorInfections isDonor T plan := by rfl

/-- At `λ = 0`, `lagrangianObjective` reduces identically to `seirOptObjective`. -/
@[simp] theorem lagrangianObjective_zero_lam {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (ν : ℝ) (T : ℕ) (plan : SeirOptPlan A) :
    lagrangianObjective isDonor ν 0 T plan = seirOptObjective isDonor ν T plan := by
  simp [lagrangianObjective_def]

private lemma lagrangianPenalty_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan) :
    0 ≤ timeWeightedNondonorInfections isDonor q.T plan := by
  rw [timeWeightedNondonorInfections_def]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t ht ↦ ?_
  have hI : 0 ≤ (plan.state a t).I :=
    ((CompartmentCounts.nonneg_iff _).mp
      (hfeas.nonneg_state t (Finset.mem_Icc.mp ht).2 a)).2.2.2.2.1
  exact mul_nonneg hI (Nat.cast_nonneg _)

/-- Weak lower bound: for any feasible `SEIR-OPT` plan and `0 ≤ λ`, the unpenalized mortality
objective never exceeds `lagrangianObjective`. -/
theorem seirOptObjective_le_lagrangianObjective {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    (ν : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    seirOptObjective isDonor ν q.T plan ≤ lagrangianObjective isDonor ν lam q.T plan := by
  rw [lagrangianObjective_def]
  exact le_add_of_nonneg_right (mul_nonneg hlam (lagrangianPenalty_nonneg hfeas))

/-- Monotonicity of `lagrangianObjective` with respect to the multiplier `λ` along any feasible
`SEIR-OPT` plan. -/
theorem lagrangianObjective_mono_lam {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    (ν : ℝ) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    lagrangianObjective isDonor ν lam₁ q.T plan ≤
      lagrangianObjective isDonor ν lam₂ q.T plan := by
  rw [lagrangianObjective_def, lagrangianObjective_def]
  have hpen := lagrangianPenalty_nonneg hfeas
  gcongr

/-- A feasible `SEIR-OPT` plan is `λ`-optimal when it globally minimizes `lagrangianObjective`
over all feasible `SEIR-OPT` plans. -/
def IsLambdaOptimal {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (ν lam : ℝ) (plan : SeirOptPlan A) : Prop :=
  IsSeirOptFeasible p q isDonor hnd B plan ∧
    ∀ plan', IsSeirOptFeasible p q isDonor hnd B plan' →
      lagrangianObjective isDonor ν lam q.T plan ≤ lagrangianObjective isDonor ν lam q.T plan'

lemma isLambdaOptimal_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (ν lam : ℝ) (plan : SeirOptPlan A) :
    IsLambdaOptimal p q isDonor hnd B ν lam plan =
      (IsSeirOptFeasible p q isDonor hnd B plan ∧
        ∀ plan', IsSeirOptFeasible p q isDonor hnd B plan' →
          lagrangianObjective isDonor ν lam q.T plan ≤
            lagrangianObjective isDonor ν lam q.T plan') := by rfl

@[simp] lemma isLambdaOptimal_iff {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (ν lam : ℝ) (plan : SeirOptPlan A) :
    IsLambdaOptimal p q isDonor hnd B ν lam plan ↔
      IsSeirOptFeasible p q isDonor hnd B plan ∧
        ∀ plan', IsSeirOptFeasible p q isDonor hnd B plan' →
          lagrangianObjective isDonor ν lam q.T plan ≤
            lagrangianObjective isDonor ν lam q.T plan' := by rfl

/-- A plan is `0`-optimal iff it globally minimizes the unpenalized `SEIR-OPT` objective
`seirOptObjective` over all feasible plans. -/
theorem isLambdaOptimal_zero_iff {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) (ν : ℝ) (plan : SeirOptPlan A) :
    IsLambdaOptimal p q isDonor hnd B ν 0 plan ↔
      IsSeirOptFeasible p q isDonor hnd B plan ∧
        ∀ plan', IsSeirOptFeasible p q isDonor hnd B plan' →
          seirOptObjective isDonor ν q.T plan ≤ seirOptObjective isDonor ν q.T plan' := by
  simp only [isLambdaOptimal_iff, lagrangianObjective_zero_lam]

/-- Increasing the Lagrange multiplier `λ₁ < λ₂` weakly reduces time-weighted nondonor infectious
person-days across `λ`-optimal plans. -/
theorem isLambdaOptimal_antitone_nondonorInfections {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {ν lam₁ lam₂ : ℝ} {plan₁ plan₂ : SeirOptPlan A}
    (hlt : lam₁ < lam₂)
    (hopt₁ : IsLambdaOptimal p q isDonor hnd B ν lam₁ plan₁)
    (hopt₂ : IsLambdaOptimal p q isDonor hnd B ν lam₂ plan₂) :
    timeWeightedNondonorInfections isDonor q.T plan₂ ≤
      timeWeightedNondonorInfections isDonor q.T plan₁ := by
  have h12 := hopt₁.2 plan₂ hopt₂.1
  have h21 := hopt₂.2 plan₁ hopt₁.1
  rw [lagrangianObjective_def, lagrangianObjective_def] at h12 h21
  have hdiff : (lam₂ - lam₁) * timeWeightedNondonorInfections isDonor q.T plan₂ ≤
      (lam₂ - lam₁) * timeWeightedNondonorInfections isDonor q.T plan₁ := by linarith
  exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hlt)

/-- For `0 ≤ λ₁ < λ₂`, increasing the Lagrange multiplier weakly increases the unpenalized
mortality objective `seirOptObjective` across exact `λ`-optimal plans. -/
theorem isLambdaOptimal_mono_seirOptObjective {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {ν lam₁ lam₂ : ℝ} {plan₁ plan₂ : SeirOptPlan A}
    (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂)
    (hopt₁ : IsLambdaOptimal p q isDonor hnd B ν lam₁ plan₁)
    (hopt₂ : IsLambdaOptimal p q isDonor hnd B ν lam₂ plan₂) :
    seirOptObjective isDonor ν q.T plan₁ ≤ seirOptObjective isDonor ν q.T plan₂ := by
  have hanti := isLambdaOptimal_antitone_nondonorInfections hlt hopt₁ hopt₂
  have h12 := hopt₁.2 plan₂ hopt₂.1
  rw [lagrangianObjective_def, lagrangianObjective_def] at h12
  have hpen : lam₁ * timeWeightedNondonorInfections isDonor q.T plan₂ ≤
      lam₁ * timeWeightedNondonorInfections isDonor q.T plan₁ :=
    mul_le_mul_of_nonneg_left hanti hlam₁
  linarith

end Papers.arxiv_2303_05917
