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

public import Papers.arxiv_2303_05917.OptimizationModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized LP Trust-Region Subproblem, Algorithm 1, and Multi-Area Non-Vacuity

Formalizes Section 4 Equation, Algorithm 1, Table 4, and Section 5 Table 5 Scenario 3.1
multi-area non-vacuity of Holleran, Martonosi, and Veatch (`arXiv:2303.05917v3`,
`sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.lpBehaviorGain`, `mixCompartmentCounts`, `SeirOptPlan.mix`,
  `IsSeirLpFeasible`, `isSeirLpFeasible_convex`, `isSeirOptFeasible_mem_isSeirLpFeasible`,
  `lp_linearization_error_noBehavior`, `lp_linearization_error_behavior`: linearized LP
  subproblem around `(βhat, IEhat, Ghat)`, convexity, self-feasibility, and error bounds.
- `Papers.arxiv_2303_05917.TrustRegionRates`, `baselineTrustRegionRates`, `InnerLoopIterate`,
  `innerLoopStep`, `innerLoopIter`, `innerLoopIter_incumbent_le`, `innerLoopIter_VOpt_feasible`:
  Table 4 parameters (`B = 1500, ν = 0, λ ∈ [10⁻⁶, 10⁻⁴], ε_0 = 500, φ = 0.8`) and Algorithm 1
  inner-loop iterates (`ε_j = ε_0 φ^j → 0`, antitone `zOpt` / `LMin`, and feasibility of `VOpt`).
- `Papers.arxiv_2303_05917.expectedVariantProp_le_half_of_le_TD`, `scenario31AreaRates`,
  `scenario31EpidemicRates`, `exists_multiArea_fullHorizon_isSeirOptFeasible`,
  `exists_scenario31_twoWeek_isSeirOptFeasible`: 3-area (`Fin 3`) non-vacuity witnesses for
  `IsSeirOptFeasible` and `IsSeirLpFeasible` over 180-day and 14-day Scenario 3.1 horizons.

## Source correspondence

- Equation: `lpBehaviorGain`, `mixCompartmentCounts`, `SeirOptPlan.mix`,
  `IsSeirLpFeasible`, `isSeirLpFeasible_convex`, `isSeirOptFeasible_mem_isSeirLpFeasible`,
  `lp_linearization_error_noBehavior`, `lp_linearization_error_behavior`.
- Table 4 & Algorithm 1: `TrustRegionRates`,
  `baselineTrustRegionRates`, `baselineTrustRegionRates_bounds`, `InnerLoopIterate`,
  `innerLoopStep`, `innerLoopIter`, `innerLoopIter_eps`, `innerLoopIter_eps_pos`,
  `innerLoopIter_eps_tendsto_zero`, `innerLoopIter_zOpt_antitone`, `innerLoopIter_LMin_antitone`,
  `innerLoopIter_incumbent_le`, `innerLoopIter_VOpt_feasible`.
- Table 5 Scenario 3.1: `expectedVariantProp_le_half_of_le_TD`,
  `scenario31AreaRates`, `scenario31EpidemicRates`,
  `exists_multiArea_fullHorizon_isSeirOptFeasible`, `exists_scenario31_twoWeek_isSeirOptFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Linearized LP subproblem and trust-region regularization -/

/-- Linearized infectiousness gain `G_a(t)`: equals `1 - (Ihat + p^e IVhat) / (N I_max)` with
behavioral feedback (`withBehavior = true`) and `1` without behavioral feedback
(`withBehavior = false`, Section 4 ). -/
noncomputable def lpBehaviorGain (withBehavior : Bool) (N Imax pe Ihat IVhat : ℝ) : ℝ :=
  if withBehavior then 1 - (Ihat + pe * IVhat) / (N * Imax) else 1

lemma lpBehaviorGain_def (withBehavior : Bool) (N Imax pe Ihat IVhat : ℝ) :
    lpBehaviorGain withBehavior N Imax pe Ihat IVhat =
      if withBehavior then 1 - (Ihat + pe * IVhat) / (N * Imax) else 1 := by rfl

/-- Componentwise convex combination `(1 - θ) • x + θ • y` of two `CompartmentCounts` vectors. -/
def mixCompartmentCounts (θ : ℝ) (x y : CompartmentCounts) : CompartmentCounts where
  S := (1 - θ) * x.S + θ * y.S; SV := (1 - θ) * x.SV + θ * y.SV
  E := (1 - θ) * x.E + θ * y.E; EV := (1 - θ) * x.EV + θ * y.EV
  I := (1 - θ) * x.I + θ * y.I; IV := (1 - θ) * x.IV + θ * y.IV
  D := (1 - θ) * x.D + θ * y.D; R := (1 - θ) * x.R + θ * y.R

lemma mixCompartmentCounts_def (θ : ℝ) (x y : CompartmentCounts) :
    mixCompartmentCounts θ x y =
      { S := (1 - θ) * x.S + θ * y.S, SV := (1 - θ) * x.SV + θ * y.SV,
        E := (1 - θ) * x.E + θ * y.E, EV := (1 - θ) * x.EV + θ * y.EV,
        I := (1 - θ) * x.I + θ * y.I, IV := (1 - θ) * x.IV + θ * y.IV,
        D := (1 - θ) * x.D + θ * y.D, R := (1 - θ) * x.R + θ * y.R } := by rfl

/-- Convex combination `(1 - θ) • plan₁ + θ • plan₂` of two `SeirOptPlan` trajectories across
`state`, `W`, `V`, `IE`, and `β`. -/
noncomputable def SeirOptPlan.mix {A : Type*} (plan₁ plan₂ : SeirOptPlan A) (θ : ℝ) :
    SeirOptPlan A where
  state a t := mixCompartmentCounts θ (plan₁.state a t) (plan₂.state a t)
  W a t := (1 - θ) * plan₁.W a t + θ * plan₂.W a t
  V a t := (1 - θ) * plan₁.V a t + θ * plan₂.V a t
  IE a t := (1 - θ) * plan₁.IE a t + θ * plan₂.IE a t
  β a t := (1 - θ) * plan₁.β a t + θ * plan₂.β a t

lemma SeirOptPlan.mix_def {A : Type*} (plan₁ plan₂ : SeirOptPlan A) (θ : ℝ) :
    plan₁.mix plan₂ θ =
      { state := fun a t ↦ mixCompartmentCounts θ (plan₁.state a t) (plan₂.state a t),
        W := fun a t ↦ (1 - θ) * plan₁.W a t + θ * plan₂.W a t,
        V := fun a t ↦ (1 - θ) * plan₁.V a t + θ * plan₂.V a t,
        IE := fun a t ↦ (1 - θ) * plan₁.IE a t + θ * plan₂.IE a t,
        β := fun a t ↦ (1 - θ) * plan₁.β a t + θ * plan₂.β a t } := by rfl

/-- Feasibility predicate for the linearized LP subproblem around reference trajectories
`(βhat, IEhat, Ghat)` with trust-region exploration tolerance `eps`. -/
@[ext] structure IsSeirLpFeasible {A : Type*} [Fintype A]
    (p : A → AreaRates) (q : EpidemicRates) (B : ℕ → ℝ)
    (βhat IEhat Ghat : A → ℕ → ℝ) (eps : ℝ) (plan : SeirOptPlan A) : Prop where
  /-- Initial compartment counts at `t = 0`. -/
  init_state : ∀ a, plan.state a 0 = initialCompartments (p a) q
  /-- Initial vaccine willingness at `t = 0`. -/
  init_W : ∀ a, plan.W a 0 = initialWilling (p a) q
  /-- Daily vaccine budget constraint `∑_a V_a(t) ≤ B(t)`. -/
  budget : ∀ t < q.T, ∑ a : A, plan.V a t ≤ B t
  /-- Linearized daily update of `W_a(t + 1)` with fixed `βhat` and `IEhat`. -/
  step_W : ∀ t < q.T, ∀ a, plan.W a (t + 1) =
    plan.W a t - plan.β a t * (plan.W a t / (p a).N) * plan.IE a t - plan.V a t
  /-- Linearized daily update of `S_a(t + 1)`. -/
  step_S : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).S =
    (plan.state a t).S - plan.V a t - plan.β a t * ((plan.state a t).S / (p a).N) * plan.IE a t
  /-- Linearized daily update of `S_a^V(t + 1)`. -/
  step_SV : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).SV =
    (plan.state a t).SV + plan.V a t -
      q.pr * plan.β a t * ((plan.state a t).SV / (p a).N) * plan.IE a t
  /-- Linearized daily update of `E_a(t + 1)`. -/
  step_E : ∀ t < q.T, ∀ a, (plan.state a (t + 1)).E =
    (plan.state a t).E + plan.β a t * ((plan.state a t).S / (p a).N) * plan.IE a t -
      q.rI * (plan.state a t).E
  /-- Linearized daily update of `E_a^V(t + 1)`. -/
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
  /-- Fixed effective infectiousness `I_a^E(t) = IEhat a t` on `t < q.T`. -/
  IE_eq : ∀ t < q.T, ∀ a, plan.IE a t = IEhat a t
  /-- Fixed area transmission rate `β_a(t) = βhat a t` on `t < q.T`. -/
  beta_eq : ∀ t < q.T, ∀ a, plan.β a t = βhat a t
  /-- Trust-region regularization constraint `|G_a(t) (I_a(t) + p^e I_a^V(t)) - IEhat_a(t)| ≤ ε`
  across `t = 1, ..., T - 1`. -/
  trust_region : ∀ t ∈ Finset.Icc 1 (q.T - 1), ∀ a,
    |Ghat a t * ((plan.state a t).I + q.pe * (plan.state a t).IV) - IEhat a t| ≤ eps
  /-- Compartment nonnegativity across `t = 0, ..., T`. -/
  nonneg_state : ∀ t ≤ q.T, ∀ a, (plan.state a t).nonneg
  /-- Willingness nonnegativity across `t = 0, ..., T`. -/
  nonneg_W : ∀ t ≤ q.T, ∀ a, 0 ≤ plan.W a t
  /-- Vaccination allocation nonnegativity across `t = 0, ..., T`. -/
  nonneg_V : ∀ t ≤ q.T, ∀ a, 0 ≤ plan.V a t

/-- Convexity of the linearized LP feasible region: for any `0 ≤ θ ≤ 1`, any convex combination
`plan₁.mix plan₂ θ` of two `IsSeirLpFeasible` plans remains `IsSeirLpFeasible`. -/
theorem isSeirLpFeasible_convex {A : Type*} [Fintype A]
    {p : A → AreaRates} {q : EpidemicRates} {B : ℕ → ℝ}
    {βhat IEhat Ghat : A → ℕ → ℝ} {eps : ℝ}
    {plan₁ plan₂ : SeirOptPlan A}
    (h1 : IsSeirLpFeasible p q B βhat IEhat Ghat eps plan₁)
    (h2 : IsSeirLpFeasible p q B βhat IEhat Ghat eps plan₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsSeirLpFeasible p q B βhat IEhat Ghat eps (plan₁.mix plan₂ θ) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  refine {
    init_state := fun a ↦ by
      ext <;> simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.init_state a,
        h2.init_state a] <;> ring
    init_W := fun a ↦ by simp only [SeirOptPlan.mix_def, h1.init_W a, h2.init_W a]; ring
    budget := fun t ht ↦ by
      have hsum : ∑ a : A, (plan₁.mix plan₂ θ).V a t =
          (1 - θ) * (∑ a : A, plan₁.V a t) + θ * (∑ a : A, plan₂.V a t) := by
        simp only [SeirOptPlan.mix_def, Finset.sum_add_distrib, Finset.mul_sum]
      have hle := add_le_add (mul_le_mul_of_nonneg_left (h1.budget t ht) h1θ)
        (mul_le_mul_of_nonneg_left (h2.budget t ht) hθ0)
      linarith
    step_W := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, h1.step_W t ht a, h2.step_W t ht a,
        h1.beta_eq t ht a, h2.beta_eq t ht a, h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    step_S := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_S t ht a, h2.step_S t ht a,
        h1.beta_eq t ht a, h2.beta_eq t ht a, h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    step_SV := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_SV t ht a,
        h2.step_SV t ht a, h1.beta_eq t ht a, h2.beta_eq t ht a,
        h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    step_E := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_E t ht a, h2.step_E t ht a,
        h1.beta_eq t ht a, h2.beta_eq t ht a, h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    step_EV := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_EV t ht a,
        h2.step_EV t ht a, h1.beta_eq t ht a, h2.beta_eq t ht a,
        h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    step_I := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_I t ht a, h2.step_I t ht a]
      ring
    step_IV := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_IV t ht a,
        h2.step_IV t ht a]; ring
    step_D := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_D t ht a, h2.step_D t ht a]
      ring
    step_R := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, h1.step_R t ht a, h2.step_R t ht a]
      ring
    IE_eq := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, h1.IE_eq t ht a, h2.IE_eq t ht a]; ring
    beta_eq := fun t ht a ↦ by
      simp only [SeirOptPlan.mix_def, h1.beta_eq t ht a, h2.beta_eq t ht a]; ring
    trust_region := fun t ht a ↦ by
      set e1 := Ghat a t * ((plan₁.state a t).I + q.pe * (plan₁.state a t).IV) - IEhat a t
      set e2 := Ghat a t * ((plan₂.state a t).I + q.pe * (plan₂.state a t).IV) - IEhat a t
      have hid :
          Ghat a t * (((plan₁.mix plan₂ θ).state a t).I +
              q.pe * ((plan₁.mix plan₂ θ).state a t).IV) - IEhat a t =
            (1 - θ) * e1 + θ * e2 := by
        simp only [SeirOptPlan.mix_def, mixCompartmentCounts_def, e1, e2]; ring
      rw [hid]
      have htri : |(1 - θ) * e1 + θ * e2| ≤ (1 - θ) * |e1| + θ * |e2| := by
        calc |(1 - θ) * e1 + θ * e2| ≤ |(1 - θ) * e1| + |θ * e2| := abs_add_le _ _
          _ = (1 - θ) * |e1| + θ * |e2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
      have hbd := add_le_add (mul_le_mul_of_nonneg_left (h1.trust_region t ht a) h1θ)
        (mul_le_mul_of_nonneg_left (h2.trust_region t ht a) hθ0)
      linarith
    nonneg_state := fun t ht a ↦ by
      rcases (CompartmentCounts.nonneg_iff _).mp (h1.nonneg_state t ht a) with
        ⟨h1S, h1SV, h1E, h1EV, h1I, h1IV, h1D, h1R⟩
      rcases (CompartmentCounts.nonneg_iff _).mp (h2.nonneg_state t ht a) with
        ⟨h2S, h2SV, h2E, h2EV, h2I, h2IV, h2D, h2R⟩
      rw [SeirOptPlan.mix_def]; dsimp only; rw [mixCompartmentCounts_def,
        CompartmentCounts.nonneg_iff]
      exact ⟨add_nonneg (mul_nonneg h1θ h1S) (mul_nonneg hθ0 h2S),
        add_nonneg (mul_nonneg h1θ h1SV) (mul_nonneg hθ0 h2SV),
        add_nonneg (mul_nonneg h1θ h1E) (mul_nonneg hθ0 h2E),
        add_nonneg (mul_nonneg h1θ h1EV) (mul_nonneg hθ0 h2EV),
        add_nonneg (mul_nonneg h1θ h1I) (mul_nonneg hθ0 h2I),
        add_nonneg (mul_nonneg h1θ h1IV) (mul_nonneg hθ0 h2IV),
        add_nonneg (mul_nonneg h1θ h1D) (mul_nonneg hθ0 h2D),
        add_nonneg (mul_nonneg h1θ h1R) (mul_nonneg hθ0 h2R)⟩
    nonneg_W := fun t ht a ↦ by
      rw [SeirOptPlan.mix_def]; dsimp only
      exact add_nonneg (mul_nonneg h1θ (h1.nonneg_W t ht a)) (mul_nonneg hθ0 (h2.nonneg_W t ht a))
    nonneg_V := fun t ht a ↦ by
      rw [SeirOptPlan.mix_def]; dsimp only
      exact add_nonneg (mul_nonneg h1θ (h1.nonneg_V t ht a)) (mul_nonneg hθ0 (h2.nonneg_V t ht a))
  }

/-- Self-feasibility in the linearized LP subproblem: any `IsSeirOptFeasible` plan is feasible
for its own linearized LP subproblem around `(plan.β, plan.IE, Ghat)` for every `0 ≤ eps`. -/
theorem isSeirOptFeasible_mem_isSeirLpFeasible {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → AreaRates} {q : EpidemicRates} {isDonor : A → Prop} [DecidablePred isDonor]
    {hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty}
    {B : ℕ → ℝ} {plan : SeirOptPlan A} (hfeas : IsSeirOptFeasible p q isDonor hnd B plan)
    {eps : ℝ} (heps : 0 ≤ eps) :
    IsSeirLpFeasible p q B plan.β plan.IE
      (fun a t ↦ lpBehaviorGain true (p a).N q.Imax q.pe (plan.state a t).I (plan.state a t).IV)
      eps plan where
  init_state := hfeas.init_state
  init_W := hfeas.init_W
  budget := hfeas.budget
  step_W := hfeas.step_W
  step_S := hfeas.step_S
  step_SV := hfeas.step_SV
  step_E := hfeas.step_E
  step_EV := hfeas.step_EV
  step_I := hfeas.step_I
  step_IV := hfeas.step_IV
  step_D := hfeas.step_D
  step_R := hfeas.step_R
  IE_eq := fun _ _ _ ↦ rfl
  beta_eq := fun _ _ _ ↦ rfl
  trust_region := fun t ht a ↦ by
    have ht_lt : t < q.T := by obtain ⟨_, h2⟩ := Finset.mem_Icc.mp ht; omega
    rw [hfeas.IE_eq t ht_lt a, behaviorInfectious_def, lpBehaviorGain_def]
    simp [heps]
  nonneg_state := hfeas.nonneg_state
  nonneg_W := hfeas.nonneg_W
  nonneg_V := hfeas.nonneg_V

/-- Quantitative linearization error bound without behavioral feedback (`G_a(t) = 1`): along any
`IsSeirLpFeasible` plan with `Ghat = 1`, `noBehaviorInfectious` differs from `IEhat` by at most
`eps` on every day `t ∈ [1, q.T - 1]`. -/
theorem lp_linearization_error_noBehavior {A : Type*} [Fintype A]
    {p : A → AreaRates} {q : EpidemicRates} {B : ℕ → ℝ}
    {βhat IEhat Ihat IVhat : A → ℕ → ℝ} {eps : ℝ} {plan : SeirOptPlan A}
    (hlp : IsSeirLpFeasible p q B βhat IEhat
      (fun a t ↦ lpBehaviorGain false (p a).N q.Imax q.pe (Ihat a t) (IVhat a t))
      eps plan)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (q.T - 1)) (a : A) :
    |noBehaviorInfectious q.pe (plan.state a t).I (plan.state a t).IV - IEhat a t| ≤ eps := by
  have htr := hlp.trust_region t ht a
  rw [lpBehaviorGain_def] at htr
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at htr
  rwa [noBehaviorInfectious_def]

/-- Quantitative linearization error bound with behavioral feedback
(`G_a(t) = 1 - (Ihat + p^e IVhat) / (N I_max)`): along any `IsSeirLpFeasible` plan around
reference trajectory `(Ihat, IVhat)`, `behaviorInfectious` differs from `IEhat` by at most `eps`
plus the quadratic trust-region remainder
`|(I + p^e I^V) - (Ihat + p^e IVhat)| * |I + p^e I^V| / (N I_max)`. -/
theorem lp_linearization_error_behavior {A : Type*} [Fintype A]
    {p : A → AreaRates} {q : EpidemicRates} {B : ℕ → ℝ}
    {βhat IEhat Ihat IVhat : A → ℕ → ℝ} {eps : ℝ} {plan : SeirOptPlan A}
    (hlp : IsSeirLpFeasible p q B βhat IEhat
      (fun a t ↦ lpBehaviorGain true (p a).N q.Imax q.pe (Ihat a t) (IVhat a t))
      eps plan)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (q.T - 1)) {a : A}
    (hN : 0 < (p a).N) (hImax : 0 < q.Imax) :
    let M := (plan.state a t).I + q.pe * (plan.state a t).IV
    let Mhat := Ihat a t + q.pe * IVhat a t
    |behaviorInfectious (p a).N q.Imax q.pe (plan.state a t).I (plan.state a t).IV - IEhat a t| ≤
      eps + |M - Mhat| * |M| / ((p a).N * q.Imax) := by
  intro M Mhat
  have hK : 0 < (p a).N * q.Imax := mul_pos hN hImax
  have htr := hlp.trust_region t ht a
  rw [lpBehaviorGain_def] at htr
  simp only [↓reduceIte] at htr
  rw [behaviorInfectious_def]
  have hdiff : (1 - M / ((p a).N * q.Imax)) * M - IEhat a t =
      ((1 - Mhat / ((p a).N * q.Imax)) * M - IEhat a t) -
        ((M - Mhat) * M) / ((p a).N * q.Imax) := by
    field_simp; ring
  change |(1 - M / ((p a).N * q.Imax)) * M - IEhat a t| ≤ _
  rw [hdiff]
  have htri : |((1 - Mhat / ((p a).N * q.Imax)) * M - IEhat a t) -
      ((M - Mhat) * M) / ((p a).N * q.Imax)| ≤
      |(1 - Mhat / ((p a).N * q.Imax)) * M - IEhat a t| +
        |((M - Mhat) * M) / ((p a).N * q.Imax)| := abs_sub _ _
  have hrem : |((M - Mhat) * M) / ((p a).N * q.Imax)| =
      |M - Mhat| * |M| / ((p a).N * q.Imax) := by
    rw [abs_div, abs_mul, abs_of_pos hK]
  change |(1 - Mhat / ((p a).N * q.Imax)) * M - IEhat a t| ≤ eps at htr
  linarith

/-! ### Trust-region decay rates (Table 4) and Algorithm 1 inner-loop iterates -/

/-- Budget, objective-weight, multiplier-range, and trust-region parameters for Algorithm 1
(Table 4, ). -/
@[ext] structure TrustRegionRates where
  /-- Daily vaccine dose budget `B(t)`. -/
  B : ℝ
  /-- Objective function weight `ν` on nondonor deaths. -/
  ν : ℝ
  /-- Lower endpoint `λ_min = 10⁻⁶` of the Lagrange multiplier search range. -/
  lamMin : ℝ
  /-- Upper endpoint `λ_max = 10⁻⁴` of the Lagrange multiplier search range. -/
  lamMax : ℝ
  /-- Initial trust-region exploration tolerance `ε_0` for LP subproblems. -/
  eps0 : ℝ
  /-- Exploration convergence decay factor `φ ∈ (0, 1)` for LP subproblems. -/
  phi : ℝ

/-- Baseline optimization parameters from Table 4:
`B = 1500, ν = 0, λ ∈ [10⁻⁶, 10⁻⁴], ε_0 = 500, φ = 0.8`. -/
noncomputable def baselineTrustRegionRates : TrustRegionRates :=
  { B := 1500, ν := 0, lamMin := 1 / 1000000, lamMax := 1 / 10000, eps0 := 500, phi := 0.8 }

lemma baselineTrustRegionRates_def :
    baselineTrustRegionRates = ⟨1500, 0, 1 / 1000000, 1 / 10000, 500, 0.8⟩ := by rfl

/-- Positivity and contraction bounds for the baseline Table 4 optimization parameters. -/
theorem baselineTrustRegionRates_bounds :
    0 < baselineTrustRegionRates.B ∧ 0 ≤ baselineTrustRegionRates.ν ∧
    baselineTrustRegionRates.ν ≤ 1 ∧ 0 < baselineTrustRegionRates.lamMin ∧
    baselineTrustRegionRates.lamMin < baselineTrustRegionRates.lamMax ∧
    0 < baselineTrustRegionRates.eps0 ∧ 0 < baselineTrustRegionRates.phi ∧
    baselineTrustRegionRates.phi < 1 := by
  norm_num [baselineTrustRegionRates_def]

/-- Iterate state maintained across inner-loop steps `j` of Algorithm 1. -/
@[ext] structure InnerLoopIterate (A : Type*) where
  /-- Inner-loop iteration counter `j`. -/
  j : ℕ
  /-- Current trust-region radius `ε`. -/
  eps : ℝ
  /-- Most recent simulated Lagrangian value `L^{(j)}`. -/
  LPrev : ℝ
  /-- Best simulated Lagrangian value `L^{\min}` found so far. -/
  LMin : ℝ
  /-- Best simulated `SEIR-OPT` objective value `z^{\text{opt}}` found so far. -/
  zOpt : ℝ
  /-- Best simulated administered vaccination schedule `V^{\text{opt}}` found so far. -/
  VOpt : A → ℕ → ℝ

/-- Single inner-loop update of Algorithm 1: simulates candidate allocation `V`, evaluates the
Lagrangian and `SEIR-OPT` objectives on `traj.Vstar`, updates the incumbents `LMin`, `zOpt`, and
`VOpt`, and shrinks the trust-region radius `ε ← ε * φ`. -/
noncomputable def innerLoopStep {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam phi : ℝ) (V : A → ℕ → ℝ) (st : InnerLoopIterate A) :
    InnerLoopIterate A :=
  let traj := simulateSeirV p q isDonor hnd order V
  let plan := simulationToPlan p q isDonor hnd order traj.Vstar
  let LNew := lagrangianObjective isDonor ν lam q.T plan
  let zNew := seirOptObjective isDonor ν q.T plan
  { j := st.j + 1, eps := st.eps * phi, LPrev := LNew,
    LMin := if LNew < st.LMin then LNew else st.LMin,
    zOpt := if zNew < st.zOpt then zNew else st.zOpt,
    VOpt := if zNew < st.zOpt then traj.Vstar else st.VOpt }

lemma innerLoopStep_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam phi : ℝ) (V : A → ℕ → ℝ) (st : InnerLoopIterate A) :
    innerLoopStep p q isDonor hnd order ν lam phi V st =
      let traj := simulateSeirV p q isDonor hnd order V
      let plan := simulationToPlan p q isDonor hnd order traj.Vstar
      let LNew := lagrangianObjective isDonor ν lam q.T plan
      let zNew := seirOptObjective isDonor ν q.T plan
      { j := st.j + 1, eps := st.eps * phi, LPrev := LNew,
        LMin := if LNew < st.LMin then LNew else st.LMin,
        zOpt := if zNew < st.zOpt then zNew else st.zOpt,
        VOpt := if zNew < st.zOpt then traj.Vstar else st.VOpt } := by rfl

/-- Sequence of inner-loop iterates indexed by `j : ℕ`, initialized from `VSeq 0` and stepped
along candidate policies `VSeq (j + 1)`. -/
noncomputable def innerLoopIter {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) :
    ℕ → InnerLoopIterate A :=
  Nat.rec
    (let traj0 := simulateSeirV p q isDonor hnd order (VSeq 0)
     let plan0 := simulationToPlan p q isDonor hnd order traj0.Vstar
     let L0 := lagrangianObjective isDonor ν lam q.T plan0
     let z0 := seirOptObjective isDonor ν q.T plan0
     { j := 0, eps := eps0, LPrev := L0, LMin := L0, zOpt := z0, VOpt := traj0.Vstar })
    fun j st ↦ innerLoopStep p q isDonor hnd order ν lam phi (VSeq (j + 1)) st

lemma innerLoopIter_def {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) (j : ℕ) :
    innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j =
      Nat.rec
        (motive := fun _ ↦ InnerLoopIterate A)
        (let traj0 := simulateSeirV p q isDonor hnd order (VSeq 0)
         let plan0 := simulationToPlan p q isDonor hnd order traj0.Vstar
         let L0 := lagrangianObjective isDonor ν lam q.T plan0
         let z0 := seirOptObjective isDonor ν q.T plan0
         { j := 0, eps := eps0, LPrev := L0, LMin := L0, zOpt := z0, VOpt := traj0.Vstar })
        (fun k st ↦ innerLoopStep p q isDonor hnd order ν lam phi (VSeq (k + 1)) st) j := by rfl

/-- Exact trust-region radius `ε_j = ε_0 φ^j` at inner-loop iteration `j`. -/
@[simp] theorem innerLoopIter_eps {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) (j : ℕ) :
    (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).eps = eps0 * phi ^ j := by
  induction j with
  | zero => rw [innerLoopIter_def]; change eps0 = eps0 * phi ^ 0; ring
  | succ j ih =>
    rw [innerLoopIter_def] at ih ⊢; dsimp only; rw [innerLoopStep_def]; dsimp only
    rw [ih, pow_succ]; ring

/-- Strict positivity of the trust-region radius `ε_j` whenever `0 < ε_0` and `0 < φ`. -/
theorem innerLoopIter_eps_pos {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam : ℝ) {eps0 phi : ℝ} (heps0 : 0 < eps0) (hphi : 0 < phi)
    (VSeq : ℕ → A → ℕ → ℝ) (j : ℕ) :
    0 < (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).eps := by
  rw [innerLoopIter_eps]; positivity

/-- Geometric convergence `ε_j → 0` as `j → ∞` whenever `0 ≤ φ < 1`. -/
theorem innerLoopIter_eps_tendsto_zero {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 : ℝ) {phi : ℝ} (hphi0 : 0 ≤ phi) (hphi1 : phi < 1)
    (VSeq : ℕ → A → ℕ → ℝ) :
    Filter.Tendsto
      (fun j ↦ (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).eps)
      Filter.atTop (nhds 0) := by
  simp_rw [innerLoopIter_eps]
  have h := (tendsto_const_nhds (x := eps0)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hphi0 hphi1)
  simpa only [mul_zero] using h

/-- The incumbent `SEIR-OPT` objective `zOpt` is monotonically non-increasing across inner-loop
iterations. -/
theorem innerLoopIter_zOpt_antitone {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) :
    Antitone (fun j ↦ (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).zOpt) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [innerLoopIter_def]; dsimp only; rw [innerLoopStep_def]; dsimp only
  split_ifs with h <;> [exact h.le; exact le_rfl]

/-- The incumbent Lagrangian objective `LMin` is monotonically non-increasing across inner-loop
iterations. -/
theorem innerLoopIter_LMin_antitone {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) :
    Antitone (fun j ↦ (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).LMin) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [innerLoopIter_def]; dsimp only; rw [innerLoopStep_def]; dsimp only
  split_ifs with h <;> [exact h.le; exact le_rfl]

private theorem innerLoopIter_self_le {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) (k : ℕ) :
    let stk := innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq k
    let planK := simulationToPlan p q isDonor hnd order
      (simulateSeirV p q isDonor hnd order (VSeq k)).Vstar
    stk.zOpt ≤ seirOptObjective isDonor ν q.T planK ∧
      stk.LMin ≤ lagrangianObjective isDonor ν lam q.T planK := by
  cases k with
  | zero => rw [innerLoopIter_def]; exact ⟨le_rfl, le_rfl⟩
  | succ k' =>
    rw [innerLoopIter_def]; dsimp only; rw [innerLoopStep_def]; dsimp only
    constructor <;> split_ifs with h <;> [exact le_rfl; exact not_lt.mp h;
      exact le_rfl; exact not_lt.mp h]

/-- Incumbent optimality consistency of Algorithm 1 inner loop: at iteration `j`, `zOpt` and
`LMin` bound the simulated `SEIR-OPT` and Lagrangian objectives of every visited iterate `k ≤ j`. -/
theorem innerLoopIter_incumbent_le {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (order : List A) (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    let stj := innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j
    let planK := simulationToPlan p q isDonor hnd order
      (simulateSeirV p q isDonor hnd order (VSeq k)).Vstar
    stj.zOpt ≤ seirOptObjective isDonor ν q.T planK ∧
      stj.LMin ≤ lagrangianObjective isDonor ν lam q.T planK := by
  obtain ⟨hzSelf, hLSelf⟩ := innerLoopIter_self_le p q isDonor hnd order ν lam eps0 phi VSeq k
  exact ⟨(innerLoopIter_zOpt_antitone p q isDonor hnd order ν lam eps0 phi VSeq hkj).trans hzSelf,
    (innerLoopIter_LMin_antitone p q isDonor hnd order ν lam eps0 phi VSeq hkj).trans hLSelf⟩

/-- Anytime feasibility of the incumbent policy `VOpt`: if `VSeq 0, ..., VSeq j` satisfy the
daily budget on `t < q.T` and keep `simulateSeirV` compartments, `W`, and `V^*` nonnegative on
`t ≤ q.T`, then `(innerLoopIter ... j).VOpt` induces a feasible `SEIR-OPT` plan. -/
theorem innerLoopIter_VOpt_feasible {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → AreaRates) (q : EpidemicRates) (isDonor : A → Prop) [DecidablePred isDonor]
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty)
    (B : ℕ → ℝ) {order : List A} (hnodup : order.Nodup) (hmem : ∀ a, a ∈ order)
    (ν lam eps0 phi : ℝ) (VSeq : ℕ → A → ℕ → ℝ) (j : ℕ)
    (hB : ∀ k ≤ j, ∀ t < q.T, ∑ a : A, VSeq k a t ≤ B t)
    (htraj : ∀ k ≤ j, ∀ t ≤ q.T, ∀ a,
      ((simulateSeirV p q isDonor hnd order (VSeq k)).state a t).nonneg ∧
      0 ≤ (simulateSeirV p q isDonor hnd order (VSeq k)).W a t)
    (hVstar_nn : ∀ k ≤ j, ∀ t ≤ q.T, ∀ a,
      0 ≤ (simulateSeirV p q isDonor hnd order (VSeq k)).Vstar a t) :
    IsSeirOptFeasible p q isDonor hnd B
      (simulationToPlan p q isDonor hnd order
        (innerLoopIter p q isDonor hnd order ν lam eps0 phi VSeq j).VOpt) := by
  induction j with
  | zero =>
    rw [innerLoopIter_def]; dsimp only
    exact simulationToPlan_Vstar_isSeirOptFeasible p q isDonor hnd B hnodup hmem
      (VSeq 0) (hB 0 le_rfl) (htraj 0 le_rfl) (hVstar_nn 0 le_rfl)
  | succ j ih =>
    rw [innerLoopIter_def]; dsimp only; rw [innerLoopStep_def]; dsimp only
    split_ifs
    · exact simulationToPlan_Vstar_isSeirOptFeasible p q isDonor hnd B hnodup hmem
        (VSeq (j + 1)) (hB (j + 1) le_rfl) (htraj (j + 1) le_rfl) (hVstar_nn (j + 1) le_rfl)
    · exact ih (fun k hk ↦ hB k (Nat.le_succ_of_le hk))
        (fun k hk ↦ htraj k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hVstar_nn k (Nat.le_succ_of_le hk))

/-! ### Three-area Scenario 3.1 intended-domain non-vacuity witnesses -/

/-- Up to the dominance horizon `t ≤ T_D`, the expected variant proportion `φ(t)` never exceeds
`1 / 2` for any monotone `[0, 1]`-valued mutation CDF `F` and monotone `Icum`. -/
theorem expectedVariantProp_le_half_of_le_TD {F : ℝ → ℝ} (hF : Monotone F)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {TD : ℕ} (hTD : 0 < TD)
    {Icum : ℕ → ℝ} (hI : Monotone Icum) {t : ℕ} (ht : t ≤ TD) :
    expectedVariantProp F TD Icum t ≤ 1 / 2 := by
  rw [expectedVariantProp_def]
  have hsum_le :
      ∑ s ∈ Finset.Icc 1 t, condVariantProp TD t s * variantDayProb F Icum s ≤
        ∑ s ∈ Finset.Icc 1 t, (1 / 2 : ℝ) * variantDayProb F Icum s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have h1s : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hle_dom : t ≤ s + TD := by omega
    have hcond : condVariantProp TD t s ≤ 1 / 2 :=
      (condVariantProp_mono_t hTD hle_dom s).trans_eq (condVariantProp_dominance hTD s)
    exact mul_le_mul_of_nonneg_right hcond (variantDayProb_nonneg hF hI s)
  have hfactor : ∑ s ∈ Finset.Icc 1 t, (1 / 2 : ℝ) * variantDayProb F Icum s =
      (1 / 2 : ℝ) * (F (Icum t) - F (Icum 0)) := by
    rw [← Finset.mul_sum, sum_variantDayProb_eq]
  have h0 : 0 ≤ F (Icum 0) := (hFb (Icum 0)).1
  have h1 : F (Icum t) ≤ 1 := (hFb (Icum t)).2
  linarith

/-- Three-area baseline demographic and testing rates (`Fin 3`: area `0` is the donor area with
`N = 100000` and `Δγ = 0.035`; areas `1` and `2` are nondonor areas with `N = 50000` and
`Δγ = 0`, Table 5 ). -/
noncomputable def scenario31AreaRates (a : Fin 3) : AreaRates :=
  if a = 0 then baselineDonorArea else { baselineNondonorArea with N := 50000 }

lemma scenario31AreaRates_def (a : Fin 3) :
    scenario31AreaRates a =
      if a = 0 then baselineDonorArea else { baselineNondonorArea with N := 50000 } := by rfl

/-- Donor indicator on `Fin 3` (`0` is the donor area; `1` and `2` are nondonor areas). -/
def scenario31IsDonor (a : Fin 3) : Prop := a = 0

lemma scenario31IsDonor_def (a : Fin 3) : scenario31IsDonor a = (a = 0) := by rfl

/-- Decidability of `scenario31IsDonor`. -/
instance instDecidablePredScenario31IsDonor : DecidablePred scenario31IsDonor :=
  fun a ↦ inferInstanceAs (Decidable (a = 0))

/-- Global epidemiological parameters for Scenario 3.1 (Table 5, ):
matches `baselineEpidemicRates` except for the Scenario 3.1 mean threshold `μ = 55000`. -/
noncomputable def scenario31EpidemicRates : EpidemicRates :=
  { baselineEpidemicRates with μ := 55000 }

lemma scenario31EpidemicRates_def :
    scenario31EpidemicRates = { baselineEpidemicRates with μ := 55000 } := by rfl

/-- Full 180-day 3-area (`Fin 3`: 1 donor + 2 nondonors) intended-domain non-vacuity witness:
under `scenario31AreaRates`, daily budget `B(t) = 1500`, and `T = 180` days with variant
increment `Δα = 0.4`, both `IsSeirOptFeasible` and `IsSeirLpFeasible` are jointly inhabited with
positive initial infections in every area. -/
theorem exists_multiArea_fullHorizon_isSeirOptFeasible :
    let q : EpidemicRates := { baselineEpidemicRates with Δα := 0.4 }
    have hnd : (Finset.univ.filter fun a : Fin 3 ↦ ¬ scenario31IsDonor a).Nonempty :=
      ⟨1, by decide⟩
    let B : ℕ → ℝ := fun _ ↦ baselineTrustRegionRates.B
    q.T = 180 ∧
    ∃ plan : SeirOptPlan (Fin 3),
      (∀ a, 0 < (plan.state a 0).I) ∧
      IsSeirOptFeasible scenario31AreaRates q scenario31IsDonor hnd B plan ∧
      IsSeirLpFeasible scenario31AreaRates q B plan.β plan.IE
        (fun a t ↦ lpBehaviorGain true (scenario31AreaRates a).N q.Imax q.pe
          (plan.state a t).I (plan.state a t).IV)
        baselineTrustRegionRates.eps0 plan := by
  intro q hnd B
  refine ⟨by norm_num [q, baselineEpidemicRates_def], ?_⟩
  let order : List (Fin 3) := Finset.univ.toList
  have hnodup : order.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ a, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  let V : Fin 3 → ℕ → ℝ := priorityAllocation [0, 1, 2] B
  have hB : ∀ t < q.T, ∑ a : Fin 3, V a t ≤ B t := fun t _ ↦
    priorityAllocation_sum_le [0, 1, 2] B (by norm_num [B, baselineTrustRegionRates_def])
  have hV0 : ∀ a t, 0 ≤ V a t := fun a t ↦
    priorityAllocation_nonneg [0, 1, 2] B (by norm_num [B, baselineTrustRegionRates_def]) a
  have hp : ∀ a : Fin 3, 0 < (scenario31AreaRates a).N ∧
      0 ≤ (scenario31AreaRates a).χ ∧ 0 ≤ (scenario31AreaRates a).γ ∧
      (scenario31AreaRates a).γ ≤ 1 ∧
      ((q.α0 + q.Δα) * (scenario31AreaRates a).χ) * q.Imax / 4 ≤ 1 ∧
      (q.α0 + q.Δα) * (scenario31AreaRates a).χ ≤ 4 * (scenario31AreaRates a).γ := by
    intro a; fin_cases a <;>
      norm_num [scenario31AreaRates_def, q, baselineDonorArea_def, baselineNondonorArea_def,
        baselineEpidemicRates_def]
  have hinit : ∀ a : Fin 3, (initialCompartments (scenario31AreaRates a) q).nonneg ∧
      0 ≤ initialWilling (scenario31AreaRates a) q ∧
      initialWilling (scenario31AreaRates a) q ≤
        (initialCompartments (scenario31AreaRates a) q).S ∧
      (initialCompartments (scenario31AreaRates a) q).E +
        q.pe * (initialCompartments (scenario31AreaRates a) q).EV ≤
        ((scenario31AreaRates a).γ / q.rI) * ((scenario31AreaRates a).N * q.Imax) ∧
      (initialCompartments (scenario31AreaRates a) q).I +
        q.pe * (initialCompartments (scenario31AreaRates a) q).IV ≤
        (scenario31AreaRates a).N * q.Imax := by
    intro a
    have hbase : (initialCompartments (scenario31AreaRates a) q).nonneg ∧
        0 ≤ initialWilling (scenario31AreaRates a) q ∧
        initialWilling (scenario31AreaRates a) q ≤
          (initialCompartments (scenario31AreaRates a) q).S := by
      refine initialCompartments_nonneg_and_willing (hp a).1.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals fin_cases a <;>
        norm_num [scenario31AreaRates_def, q, baselineDonorArea_def, baselineNondonorArea_def,
          baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]
    refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_, ?_⟩
    all_goals fin_cases a <;>
      norm_num [scenario31AreaRates_def, q, baselineDonorArea_def, baselineNondonorArea_def,
        baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]
  have hq : 0 < q.Imax ∧ 0 ≤ q.α0 ∧ 0 ≤ q.Δα ∧ 0 ≤ q.pr ∧ q.pr ≤ 1 ∧ 0 ≤ q.pe ∧ q.pe ≤ 1 ∧
      0 < q.rI ∧ q.rI ≤ 1 ∧ 0 ≤ q.pD ∧ q.pD ≤ 1 ∧ 0 ≤ q.pVD ∧ q.pVD ≤ 1 := by
    norm_num [q, baselineEpidemicRates_def]
  rcases hq with ⟨hImax, hα0, hΔα, hpr0, hpr1, hpe0, hpe1, hrI0, hrI1, hpD0, hpD1, hpVD0, hpVD1⟩
  have hinv := simulateSeirV_nonneg_and_willing_invariant scenario31AreaRates q scenario31IsDonor
    hnd hnodup hmem V hV0 (fun a ↦ (hp a).1) hinit hImax hα0 hΔα (fun a ↦ (hp a).2.1)
    hpr0 hpr1 hpe0 hpe1 hrI0 hrI1 (fun a ↦ (hp a).2.2.1) (fun a ↦ (hp a).2.2.2.1)
    hpD0 hpD1 hpVD0 hpVD1 (fun a ↦ (hp a).2.2.2.2.1) (fun a ↦ (hp a).2.2.2.2.2)
  set traj := simulateSeirV scenario31AreaRates q scenario31IsDonor hnd order V
  have htraj : ∀ t ≤ q.T, ∀ a, (traj.state a t).nonneg ∧ 0 ≤ traj.W a t :=
    fun t _ a ↦ ⟨(hinv t a).1, (hinv t a).2.1⟩
  have hVstar_nn := simulateSeirV_Vstar_nonneg scenario31AreaRates q scenario31IsDonor hnd hnodup V
    hV0 (fun a ↦ (hp a).1) hImax hα0 hΔα (fun a ↦ (hp a).2.1) (fun a ↦ (hp a).2.2.2.2.1)
    q.T htraj
  have hfeas := simulationToPlan_Vstar_isSeirOptFeasible scenario31AreaRates q scenario31IsDonor
    hnd B hnodup hmem V hB htraj hVstar_nn
  refine ⟨simulationToPlan scenario31AreaRates q scenario31IsDonor hnd order traj.Vstar,
    ?_, hfeas, isSeirOptFeasible_mem_isSeirLpFeasible hfeas
      (by norm_num [baselineTrustRegionRates_def])⟩
  intro a
  rw [hfeas.init_state a]
  fin_cases a <;>
    norm_num [scenario31AreaRates_def, q, baselineDonorArea_def, baselineNondonorArea_def,
      baselineEpidemicRates_def, initVaccShareDenominator_def, initialCompartments_def]

/-- Scenario 3.1 epidemic rates over a 14-day three-area horizon
(`Fin 3`, `Δα = 0.6`, `μ = 55000`, `CV = 1/3`, `T = 14`, `B(t) = 1500`): using
`expectedVariantProp_le_half_of_le_TD`, shows inductively that `β_a(s) ≤ 0.9 ≤ 4 γ_a` for all
`s < 14`, so `IsSeirOptFeasible` and `IsSeirLpFeasible` hold jointly under donor-first priority
allocation. -/
theorem exists_scenario31_twoWeek_isSeirOptFeasible :
    let q : EpidemicRates := { scenario31EpidemicRates with T := 14 }
    have hnd : (Finset.univ.filter fun a : Fin 3 ↦ ¬ scenario31IsDonor a).Nonempty :=
      ⟨1, by decide⟩
    let B : ℕ → ℝ := fun _ ↦ baselineTrustRegionRates.B
    q.Δα = 0.6 ∧ q.μ = 55000 ∧ q.cv = 1 / 3 ∧
    ∃ plan : SeirOptPlan (Fin 3),
      (∀ a, 0 < (plan.state a 0).I) ∧
      IsSeirOptFeasible scenario31AreaRates q scenario31IsDonor hnd B plan ∧
      IsSeirLpFeasible scenario31AreaRates q B plan.β plan.IE
        (fun a t ↦ lpBehaviorGain true (scenario31AreaRates a).N q.Imax q.pe
          (plan.state a t).I (plan.state a t).IV)
        baselineTrustRegionRates.eps0 plan := by
  intro q hnd B
  refine ⟨by norm_num [q, scenario31EpidemicRates_def, baselineEpidemicRates_def],
    by norm_num [q, scenario31EpidemicRates_def, baselineEpidemicRates_def],
    by norm_num [q, scenario31EpidemicRates_def, baselineEpidemicRates_def], ?_⟩
  let order : List (Fin 3) := Finset.univ.toList
  have hnodup : order.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ a, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  let V : Fin 3 → ℕ → ℝ := priorityAllocation [0, 1, 2] B
  have hB : ∀ t < q.T, ∑ a : Fin 3, V a t ≤ B t := fun t _ ↦
    priorityAllocation_sum_le [0, 1, 2] B (by norm_num [B, baselineTrustRegionRates_def])
  have hV0 : ∀ a t, 0 ≤ V a t := fun a t ↦
    priorityAllocation_nonneg [0, 1, 2] B (by norm_num [B, baselineTrustRegionRates_def]) a
  set traj := simulateSeirV scenario31AreaRates q scenario31IsDonor hnd order V
  have hq : 0 < q.Imax ∧ 0 ≤ q.α0 ∧ 0 ≤ q.Δα ∧ 0 ≤ q.pr ∧ 0 ≤ q.pe ∧ 0 < q.rI ∧ q.rI ≤ 1 ∧
      0 ≤ q.pD ∧ q.pD ≤ 1 ∧ 0 ≤ q.pVD ∧ q.pVD ≤ 1 ∧ q.TD = 25 ∧ q.α0 = 0.6 ∧ q.Δα = 0.6 ∧
      q.pe * q.pr ≤ 1 ∧ 0 ≤ q.pe * q.pr := by
    norm_num [q, scenario31EpidemicRates_def, baselineEpidemicRates_def]
  rcases hq with ⟨hImax, hα0, hΔα, hpr0, hpe0, hrI0, hrI1, hpD0, hpD1, hpVD0, hpVD1,
    hTD_val, hα0_val, hΔα_val, hpepr, hpepr0⟩
  have hχ_all : ∀ b : Fin 3, (scenario31AreaRates b).χ = 1 := fun b ↦ by
    fin_cases b <;> norm_num [scenario31AreaRates_def, baselineDonorArea_def,
      baselineNondonorArea_def]
  have hp : ∀ a : Fin 3, 0 < (scenario31AreaRates a).N ∧
      0 ≤ (scenario31AreaRates a).χ ∧ 0 ≤ (scenario31AreaRates a).γ ∧
      (scenario31AreaRates a).γ ≤ 1 ∧
      ((q.α0 + q.Δα) * (scenario31AreaRates a).χ) * q.Imax / 4 ≤ 1 ∧
      q.pr * ((q.α0 + q.Δα) * (scenario31AreaRates a).χ) * q.Imax / 4 ≤ 1 ∧
      (0.9 : ℝ) ≤ 4 * (scenario31AreaRates a).γ := by
    intro a; fin_cases a <;>
      norm_num [scenario31AreaRates_def, q, scenario31EpidemicRates_def, baselineDonorArea_def,
        baselineNondonorArea_def, baselineEpidemicRates_def]
  have hinit : ∀ a : Fin 3, (initialCompartments (scenario31AreaRates a) q).nonneg ∧
      0 ≤ initialWilling (scenario31AreaRates a) q ∧
      initialWilling (scenario31AreaRates a) q ≤
        (initialCompartments (scenario31AreaRates a) q).S ∧
      (initialCompartments (scenario31AreaRates a) q).E +
        q.pe * (initialCompartments (scenario31AreaRates a) q).EV ≤
        ((scenario31AreaRates a).γ / q.rI) * ((scenario31AreaRates a).N * q.Imax) ∧
      (initialCompartments (scenario31AreaRates a) q).I +
        q.pe * (initialCompartments (scenario31AreaRates a) q).IV ≤
        (scenario31AreaRates a).N * q.Imax := by
    intro a
    have hbase : (initialCompartments (scenario31AreaRates a) q).nonneg ∧
        0 ≤ initialWilling (scenario31AreaRates a) q ∧
        initialWilling (scenario31AreaRates a) q ≤
          (initialCompartments (scenario31AreaRates a) q).S := by
      refine initialCompartments_nonneg_and_willing (hp a).1.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals fin_cases a <;>
        norm_num [scenario31AreaRates_def, q, scenario31EpidemicRates_def, baselineDonorArea_def,
          baselineNondonorArea_def, baselineEpidemicRates_def, initVaccShareDenominator_def,
          initialCompartments_def]
    refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_, ?_⟩
    all_goals fin_cases a <;>
      norm_num [scenario31AreaRates_def, q, scenario31EpidemicRates_def, baselineDonorArea_def,
        baselineNondonorArea_def, baselineEpidemicRates_def, initVaccShareDenominator_def,
        initialCompartments_def]
  have hind : ∀ t ≤ 14, ∀ a : Fin 3,
      (traj.state a t).nonneg ∧ 0 ≤ traj.W a t ∧ traj.W a t ≤ (traj.state a t).S ∧
      (traj.state a t).E + q.pe * (traj.state a t).EV ≤
        ((scenario31AreaRates a).γ / q.rI) * ((scenario31AreaRates a).N * q.Imax) ∧
      (traj.state a t).I + q.pe * (traj.state a t).IV ≤
        (scenario31AreaRates a).N * q.Imax := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht14
      have hprev : ∀ s < t, ∀ b : Fin 3,
          (traj.state b s).nonneg ∧ 0 ≤ traj.W b s ∧ traj.W b s ≤ (traj.state b s).S ∧
          (traj.state b s).E + q.pe * (traj.state b s).EV ≤
            ((scenario31AreaRates b).γ / q.rI) * ((scenario31AreaRates b).N * q.Imax) ∧
          (traj.state b s).I + q.pe * (traj.state b s).IV ≤
            (scenario31AreaRates b).N * q.Imax :=
        fun s hst b ↦ ih s hst (hst.le.trans ht14) b
      have heff : ∀ a : Fin 3, ∀ s < t,
          traj.β a s *
            (((traj.state a s).S + q.pe * q.pr * (traj.state a s).SV) /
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
          rw [simulateSeirV_beta_eq_wholeTrajectory scenario31AreaRates q scenario31IsDonor hnd
            order V a s, areaInfectionRate_congr q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD q.L
            (fun b ↦ (scenario31AreaRates b).χ)
            (causalEmergenceArea scenario31IsDonor Ifull q.μ hnd s) a hIcum_eq]
          have hTD_pos : 0 < q.TD := by omega
          have hs_le_TD : s ≤ q.TD := by omega
          have hnom_le : ∀ u ≤ q.TD,
              nominalInfectionRate q.α0 q.Δα (mutationGammaCDF q.μ q.cv) q.TD
                (cumNondonorInfectious scenario31IsDonor Itrunc) u ≤ 0.9 := by
            intro u hu
            rw [nominalInfectionRate_def]
            have hφ := expectedVariantProp_le_half_of_le_TD
              (monotone_mutationGammaCDF q.μ q.cv)
              (fun x ↦ ⟨mutationGammaCDF_nonneg _ _ x, mutationGammaCDF_le_one _ _ x⟩)
              hTD_pos hIcum_mono hu
            rw [hα0_val, hΔα_val]; linarith
          rw [areaInfectionRate_def]
          split_ifs
          · rw [hχ_all _, mul_one]; exact hnom_le s hs_le_TD
          · rw [hχ_all a, mul_one]; exact hnom_le (s - q.L) ((Nat.sub_le s q.L).trans hs_le_TD)
        have hx_nn := (hprev s hst a).1
        have htot := simulateSeirV_population_conserved scenario31AreaRates q scenario31IsDonor
          hnd order V a s
        rcases (CompartmentCounts.nonneg_iff _).mp hx_nn with
          ⟨hS, hSV, hE, hEV, hI, hIV, hD, hR⟩
        have hSSV : (traj.state a s).S + (traj.state a s).SV ≤ (scenario31AreaRates a).N := by
          rw [← htot, CompartmentCounts.total_def]; linarith
        have hnum_le : (traj.state a s).S + q.pe * q.pr * (traj.state a s).SV ≤
            (scenario31AreaRates a).N := by
          have := mul_le_mul_of_nonneg_right hpepr hSV; linarith
        have hfrac_le : ((traj.state a s).S + q.pe * q.pr * (traj.state a s).SV) /
            (scenario31AreaRates a).N ≤ 1 := (div_le_one (hp a).1).mpr hnum_le
        have hfrac_nn : 0 ≤ ((traj.state a s).S + q.pe * q.pr * (traj.state a s).SV) /
            (scenario31AreaRates a).N :=
          div_nonneg (add_nonneg hS (mul_nonneg hpepr0 hSV)) (hp a).1.le
        have hmul := mul_le_mul hβ_le hfrac_le hfrac_nn (by norm_num)
        linarith [(hp a).2.2.2.2.2.2]
      exact simulateSeirV_nonneg_and_willing_of_effHazard scenario31AreaRates q scenario31IsDonor
        hnd hnodup hmem V hV0 (fun b ↦ (hp b).1) hinit hImax hα0 hΔα (fun b ↦ (hp b).2.1)
        hpr0 hpe0 hrI0 hrI1 (fun b ↦ (hp b).2.2.1) (fun b ↦ (hp b).2.2.2.1)
        hpD0 hpD1 hpVD0 hpVD1 (fun b ↦ (hp b).2.2.2.2.1) (fun b ↦ (hp b).2.2.2.2.2.1)
        t heff t le_rfl
  have htraj : ∀ t ≤ q.T, ∀ a, (traj.state a t).nonneg ∧ 0 ≤ traj.W a t :=
    fun t ht a ↦ ⟨(hind t ht a).1, (hind t ht a).2.1⟩
  have hVstar_nn := simulateSeirV_Vstar_nonneg scenario31AreaRates q scenario31IsDonor hnd hnodup V
    hV0 (fun a ↦ (hp a).1) hImax hα0 hΔα (fun a ↦ (hp a).2.1) (fun a ↦ (hp a).2.2.2.2.1)
    q.T htraj
  have hfeas := simulationToPlan_Vstar_isSeirOptFeasible scenario31AreaRates q scenario31IsDonor
    hnd B hnodup hmem V hB htraj hVstar_nn
  refine ⟨simulationToPlan scenario31AreaRates q scenario31IsDonor hnd order traj.Vstar,
    ?_, hfeas, isSeirOptFeasible_mem_isSeirLpFeasible hfeas
      (by norm_num [baselineTrustRegionRates_def])⟩
  intro a
  rw [hfeas.init_state a]
  fin_cases a <;>
    norm_num [scenario31AreaRates_def, q, scenario31EpidemicRates_def, baselineDonorArea_def,
      baselineNondonorArea_def, baselineEpidemicRates_def, initVaccShareDenominator_def,
      initialCompartments_def]

end Papers.arxiv_2303_05917
