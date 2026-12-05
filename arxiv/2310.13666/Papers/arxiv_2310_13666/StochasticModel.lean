module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2310_13666.CatastropheRate
public import Mathlib.Probability.Distributions.Exponential

/-!
# Discrete-Time Stochastic Microtubule Model and Tubulin Pool Conservation

This module formalizes the discrete-time Euler stochastic simulation model from Appendix A of
Nelson, Rolls, Ciocanel, and McKinley, *"Minimal Mechanisms of Microtubule Length Regulation in
Living Cells"* (`arXiv:2310.13666v3`).

Over each step `[t_i, t_i + Δt]`, at most one shrinking phase is allowed per microtubule end;
length-dependent catastrophe rates are evaluated at `L_i`, independent exponential holding times
`t_g` and `t_s` are drawn, shrinking and zero-length reseeding update lengths and phases,
unavailable tubulin is released to the free pool, and Michaelis–Menten growth with scarce-tubulin
proportional allocation updates lengths while conserving total tubulin identically.

## Main declarations

- `Papers.arxiv_2310_13666.EndPhase`, `Papers.arxiv_2310_13666.instFintypeEndPhase`,
  `Papers.arxiv_2310_13666.card_endPhase`: microtubule end phase (`growth` or `shrinking`).
- `Papers.arxiv_2310_13666.StepDurations`, `Papers.arxiv_2310_13666.singleShrinkStep`,
  `Papers.arxiv_2310_13666.singleShrinkStep_durations_nonneg_and_sum`: single-shrinking-phase
  time-step partition over `[0, Δt]` and its entry/exit branch theorems.
- `Papers.arxiv_2310_13666.growthDurationMeasure`, `Papers.arxiv_2310_13666.stepDrawMeasure`,
  `Papers.arxiv_2310_13666.growthDurationMeasure_Ioi_toReal`,
  `Papers.arxiv_2310_13666.stepDrawMeasure_pureGrowth_toReal`,
  `Papers.arxiv_2310_13666.antitoneOn_stepDrawMeasure_pureGrowth`: exponential holding-time laws
  and antitone pure-growth survival probability in filament length `L`.
- `Papers.arxiv_2310_13666.TubulinState`, `Papers.arxiv_2310_13666.TubulinState.totalTubulin`,
  `Papers.arxiv_2310_13666.TubulinState.IsNonneg`,
  `Papers.arxiv_2310_13666.TubulinState.lengths_le_totalTubulin`: `N`-microtubule state with
  unavailable pool `U` and free pool `F`.
- `Papers.arxiv_2310_13666.shrinkAndReseedStep`,
  `Papers.arxiv_2310_13666.releaseUnavailableStep`, `Papers.arxiv_2310_13666.desiredGrowth`,
  `Papers.arxiv_2310_13666.allocatedGrowth`, `Papers.arxiv_2310_13666.depletedFreeTubulin`,
  `Papers.arxiv_2310_13666.growthStep`, `Papers.arxiv_2310_13666.eulerStochasticStep`,
  `Papers.arxiv_2310_13666.eulerTrajectory`,
  `Papers.arxiv_2310_13666.totalTubulin_eulerTrajectory`,
  `Papers.arxiv_2310_13666.isNonneg_eulerTrajectory`,
  `Papers.arxiv_2310_13666.lengths_eulerTrajectory_le_totalTubulin`: Euler substeps,
  nonnegativity preservation, and exact total tubulin conservation.

## Source correspondence

Formalizes Appendix A of `arXiv:2310.13666v3`:
- Section 2 & Figure A2: `EndPhase`,
  `StepDurations`, `singleShrinkStep`.
- Eq. (A1) & Eq. (A2):
  `growthDurationMeasure`, `stepDrawMeasure`, `antitoneOn_stepDrawMeasure_pureGrowth`.
- Appendix A reseeding, pool release, and Eqs. (A3)–(A5) / lines 770–783 (desired growth,
  proportional allocation, free-tubulin depletion): `TubulinState`, `shrinkAndReseedStep`,
  `releaseUnavailableStep`, `desiredGrowth`, `allocatedGrowth`, `depletedFreeTubulin`,
  `growthStep`, `eulerStochasticStep`, `eulerTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_13666

open MeasureTheory ProbabilityTheory Set

/-! ### Microtubule end phases and single-shrinking-phase time-step partitioning -/

section DiscreteTimeStochasticStep

/-- Dynamic instability state of a microtubule plus or minus end (`growth` or `shrinking`). -/
inductive EndPhase where
  /-- Polymerizing end phase. -/
  | growth
  /-- Depolymerizing end phase. -/
  | shrinking
  deriving DecidableEq, Repr

/-- Finite enumeration of the two microtubule end phases. -/
instance instFintypeEndPhase : Fintype EndPhase where
  elems := {.growth, .shrinking}
  complete := by rintro (_ | _) <;> simp

/-- There are exactly two microtubule end phases (`growth` and `shrinking`). -/
@[simp]
theorem card_endPhase : Fintype.card EndPhase = 2 := by rfl

/-- Growth duration, shrinking duration, and exit phase of a single end over `[0, Δt]`. -/
@[ext]
structure StepDurations where
  /-- Time spent polymerizing during `[0, Δt]`. -/
  timeGrowth : ℝ
  /-- Time spent depolymerizing during `[0, Δt]`. -/
  timeShrink : ℝ
  /-- Dynamic instability phase at the end of `[0, Δt]`. -/
  exitPhase : EndPhase

/-- Single-shrinking-phase step rule over `[0, Δt]` permitting at most one depolymerization run
per step given entry phase `enterPhase`, growth draw `tg`, and shrinking draw `ts`. -/
noncomputable def singleShrinkStep (Δt : ℝ) (enterPhase : EndPhase) (tg ts : ℝ) : StepDurations :=
  match enterPhase with
  | .growth =>
    if Δt ≤ tg then ⟨Δt, 0, .growth⟩
    else if Δt ≤ tg + ts then ⟨tg, Δt - tg, .shrinking⟩
    else ⟨Δt - ts, ts, .growth⟩
  | .shrinking =>
    if Δt ≤ ts then ⟨0, Δt, .shrinking⟩ else ⟨Δt - ts, ts, .growth⟩

/-- Definitional unfolding of `singleShrinkStep`. -/
theorem singleShrinkStep_def (Δt : ℝ) (enterPhase : EndPhase) (tg ts : ℝ) :
    singleShrinkStep Δt enterPhase tg ts =
      match enterPhase with
      | .growth =>
        if Δt ≤ tg then ⟨Δt, 0, .growth⟩
        else if Δt ≤ tg + ts then ⟨tg, Δt - tg, .shrinking⟩
        else ⟨Δt - ts, ts, .growth⟩
      | .shrinking =>
        if Δt ≤ ts then ⟨0, Δt, .shrinking⟩ else ⟨Δt - ts, ts, .growth⟩ := by rfl

/-- For `0 ≤ Δt` and `0 ≤ tg`, `singleShrinkStep` yields nonnegative growth duration. -/
theorem singleShrinkStep_timeGrowth_nonneg {Δt tg : ℝ} (hΔt : 0 ≤ Δt) (htg : 0 ≤ tg)
    (enterPhase : EndPhase) (ts : ℝ) :
    0 ≤ (singleShrinkStep Δt enterPhase tg ts).timeGrowth := by
  cases enterPhase <;> simp only [singleShrinkStep_def] <;> split_ifs <;> linarith

/-- For `0 ≤ Δt` and `0 ≤ ts`, `singleShrinkStep` yields nonnegative shrinking duration. -/
theorem singleShrinkStep_timeShrink_nonneg {Δt ts : ℝ} (hΔt : 0 ≤ Δt) (hts : 0 ≤ ts)
    (enterPhase : EndPhase) (tg : ℝ) :
    0 ≤ (singleShrinkStep Δt enterPhase tg ts).timeShrink := by
  cases enterPhase <;> simp only [singleShrinkStep_def] <;> split_ifs <;> linarith

/-- Growth and shrinking durations in `singleShrinkStep` partition the full time step `Δt`. -/
@[simp, grind =]
theorem singleShrinkStep_timeGrowth_add_timeShrink (Δt : ℝ) (enterPhase : EndPhase) (tg ts : ℝ) :
    (singleShrinkStep Δt enterPhase tg ts).timeGrowth +
      (singleShrinkStep Δt enterPhase tg ts).timeShrink = Δt := by
  cases enterPhase <;> simp only [singleShrinkStep_def] <;> split_ifs <;> ring

/-- Nonnegativity, partition identity, and shrinking upper bound for `singleShrinkStep`. -/
theorem singleShrinkStep_durations_nonneg_and_sum {Δt tg ts : ℝ} (hΔt : 0 ≤ Δt) (htg : 0 ≤ tg)
    (hts : 0 ≤ ts) (enterPhase : EndPhase) :
    0 ≤ (singleShrinkStep Δt enterPhase tg ts).timeGrowth ∧
      0 ≤ (singleShrinkStep Δt enterPhase tg ts).timeShrink ∧
      (singleShrinkStep Δt enterPhase tg ts).timeGrowth +
        (singleShrinkStep Δt enterPhase tg ts).timeShrink = Δt ∧
      (singleShrinkStep Δt enterPhase tg ts).timeShrink ≤ ts := by
  refine ⟨singleShrinkStep_timeGrowth_nonneg hΔt htg enterPhase ts,
    singleShrinkStep_timeShrink_nonneg hΔt hts enterPhase tg,
    singleShrinkStep_timeGrowth_add_timeShrink Δt enterPhase tg ts, ?_⟩
  cases enterPhase <;> simp only [singleShrinkStep_def] <;> split_ifs <;> linarith

/-- Pure-growth step branch (`enterPhase = .growth`, `Δt ≤ tg`). -/
theorem singleShrinkStep_growth_of_le {Δt tg : ℝ} (h : Δt ≤ tg) (ts : ℝ) :
    singleShrinkStep Δt .growth tg ts = ⟨Δt, 0, .growth⟩ := by simp [singleShrinkStep_def, h]

/-- Strict pure-growth step branch (`enterPhase = .growth`, `Δt < tg`). -/
theorem singleShrinkStep_growth_of_lt {Δt tg : ℝ} (h : Δt < tg) (ts : ℝ) :
    (singleShrinkStep Δt .growth tg ts).timeGrowth = Δt ∧
      (singleShrinkStep Δt .growth tg ts).timeShrink = 0 ∧
      (singleShrinkStep Δt .growth tg ts).exitPhase = .growth := by
  rw [singleShrinkStep_growth_of_le h.le ts]; exact ⟨rfl, rfl, rfl⟩

/-- Growth-to-shrink step branch (`enterPhase = .growth`, `tg < Δt ≤ tg + ts`). -/
theorem singleShrinkStep_growth_of_lt_of_le_add {Δt tg ts : ℝ} (htg : tg < Δt)
    (hle : Δt ≤ tg + ts) :
    singleShrinkStep Δt .growth tg ts = ⟨tg, Δt - tg, .shrinking⟩ := by
  simp [singleShrinkStep_def, not_le.mpr htg, hle]

/-- Growth-shrink-rescue step branch (`enterPhase = .growth`, `0 ≤ ts`, `tg + ts < Δt`). -/
theorem singleShrinkStep_growth_of_add_lt {Δt tg ts : ℝ} (hts : 0 ≤ ts) (h : tg + ts < Δt) :
    (singleShrinkStep Δt .growth tg ts).timeGrowth = Δt - ts ∧
      (singleShrinkStep Δt .growth tg ts).timeShrink = ts ∧
      (singleShrinkStep Δt .growth tg ts).exitPhase = .growth := by
  have h1 : ¬ Δt ≤ tg := by linarith
  have h2 : ¬ Δt ≤ tg + ts := not_le.mpr h
  simp [singleShrinkStep_def, h1, h2]

/-- Pure-shrinking step branch (`enterPhase = .shrinking`, `Δt ≤ ts`). -/
theorem singleShrinkStep_shrinking_of_le {Δt ts : ℝ} (h : Δt ≤ ts) (tg : ℝ) :
    singleShrinkStep Δt .shrinking tg ts = ⟨0, Δt, .shrinking⟩ := by
  simp [singleShrinkStep_def, h]

/-- Shrink-rescue step branch (`enterPhase = .shrinking`, `ts < Δt`). -/
theorem singleShrinkStep_shrinking_of_lt {Δt ts : ℝ} (h : ts < Δt) (tg : ℝ) :
    singleShrinkStep Δt .shrinking tg ts = ⟨Δt - ts, ts, .growth⟩ := by
  simp [singleShrinkStep_def, not_le.mpr h]

/-! ### Exponential holding-time measures for step draws -/

/-- Exponential distribution of the growth holding time `t_g` drawn at filament length `L` with
rate `catastropheRate lamMin lamGs γ L₀ φ L`. -/
noncomputable def growthDurationMeasure (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    Measure ℝ :=
  expMeasure (catastropheRate lamMin lamGs γ L₀ φ L)

/-- Definitional unfolding of `growthDurationMeasure`. -/
theorem growthDurationMeasure_def (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    growthDurationMeasure lamMin lamGs γ L₀ φ L =
      expMeasure (catastropheRate lamMin lamGs γ L₀ φ L) := by rfl

/-- Independent joint exponential law on `ℝ × ℝ` of `(t_g, t_s)` at length `L` and rescue rate
`lamSg`. -/
noncomputable def stepDrawMeasure (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L lamSg : ℝ) :
    Measure (ℝ × ℝ) :=
  (growthDurationMeasure lamMin lamGs γ L₀ φ L).prod (expMeasure lamSg)

/-- Definitional unfolding of `stepDrawMeasure`. -/
theorem stepDrawMeasure_def (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L lamSg : ℝ) :
    stepDrawMeasure lamMin lamGs γ L₀ φ L lamSg =
      (growthDurationMeasure lamMin lamGs γ L₀ φ L).prod (expMeasure lamSg) := by rfl

/-- When `0 < lamMin`, `growthDurationMeasure` is a probability measure on `ℝ` at every `L`. -/
theorem isProbabilityMeasure_growthDurationMeasure {lamMin : ℝ} (hlamMin : 0 < lamMin)
    (lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    IsProbabilityMeasure (growthDurationMeasure lamMin lamGs γ L₀ φ L) :=
  isProbabilityMeasure_expMeasure (catastropheRate_pos hlamMin lamGs γ L₀ φ L)

/-- When `0 < lamMin` and `0 < lamSg`, `stepDrawMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_stepDrawMeasure {lamMin lamSg : ℝ} (hlamMin : 0 < lamMin)
    (hlamSg : 0 < lamSg) (lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    IsProbabilityMeasure (stepDrawMeasure lamMin lamGs γ L₀ φ L lamSg) := by
  have h1 := isProbabilityMeasure_growthDurationMeasure hlamMin lamGs γ L₀ φ L
  have h2 := isProbabilityMeasure_expMeasure hlamSg
  rw [stepDrawMeasure_def]; exact inferInstance

/-- Under `growthDurationMeasure`, the probability that a growth phase survives past `Δt ≥ 0`
equals `exp (-(catastropheRate lamMin lamGs γ L₀ φ L * Δt))`. -/
theorem growthDurationMeasure_Ioi_toReal {lamMin Δt : ℝ} (hlamMin : 0 < lamMin) (hΔt : 0 ≤ Δt)
    (lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    (growthDurationMeasure lamMin lamGs γ L₀ φ L (Ioi Δt)).toReal =
      Real.exp (-(catastropheRate lamMin lamGs γ L₀ φ L * Δt)) := by
  let r : ℝ := catastropheRate lamMin lamGs γ L₀ φ L
  have hr : 0 < r := catastropheRate_pos hlamMin lamGs γ L₀ φ L
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [growthDurationMeasure_def]
  change (expMeasure r (Ioi Δt)).toReal = Real.exp (-(r * Δt))
  rw [← measureReal_def, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr Δt, ite_eq_left_iff.mpr (fun h ↦ absurd hΔt h)]
  ring

/-- Under `stepDrawMeasure`, the probability of the pure-growth event `{p | Δt < p.1}` equals
`exp (-(catastropheRate lamMin lamGs γ L₀ φ L * Δt))`. -/
theorem stepDrawMeasure_pureGrowth_toReal {lamMin lamSg Δt : ℝ} (hlamMin : 0 < lamMin)
    (hlamSg : 0 < lamSg) (hΔt : 0 ≤ Δt) (lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    (stepDrawMeasure lamMin lamGs γ L₀ φ L lamSg {p : ℝ × ℝ | Δt < p.1}).toReal =
      Real.exp (-(catastropheRate lamMin lamGs γ L₀ φ L * Δt)) := by
  have h2 : IsProbabilityMeasure (expMeasure lamSg) := isProbabilityMeasure_expMeasure hlamSg
  have hset : {p : ℝ × ℝ | Δt < p.1} = Ioi Δt ×ˢ (univ : Set ℝ) := by ext ⟨tg, ts⟩; simp
  rw [hset, stepDrawMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  exact growthDurationMeasure_Ioi_toReal hlamMin hΔt lamGs γ L₀ φ L

/-- Longer microtubules have smaller pure-growth survival probability across `[0, Δt]`: for
`0 < lamMin`, `0 < lamSg`, `0 ≤ Δt`, `0 < L₀`, `0 ≤ γ`, and `MonotoneOn φ (Ici 0)`, the
probability of `{p | Δt < p.1}` under `stepDrawMeasure` is antitone in `L` on `[0, ∞)`. -/
theorem antitoneOn_stepDrawMeasure_pureGrowth {lamMin lamSg Δt lamGs γ L₀ : ℝ} {φ : ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlamSg : 0 < lamSg) (hΔt : 0 ≤ Δt) (hL₀ : 0 < L₀) (hγ : 0 ≤ γ)
    (hφ : MonotoneOn φ (Ici 0)) :
    AntitoneOn
      (fun L ↦ (stepDrawMeasure lamMin lamGs γ L₀ φ L lamSg {p : ℝ × ℝ | Δt < p.1}).toReal)
      (Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ h12
  dsimp only
  rw [stepDrawMeasure_pureGrowth_toReal hlamMin hlamSg hΔt,
    stepDrawMeasure_pureGrowth_toReal hlamMin hlamSg hΔt]
  have hcat := @monotoneOn_catastropheRate lamMin lamGs γ L₀ φ hL₀ hγ hφ L₁ hL₁ L₂ hL₂ h12
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcat hΔt))

/-! ### Simulation state, tubulin substeps, and trajectory conservation -/

/-- State of an `N`-microtubule stochastic simulation tracking filament lengths, plus- and
minus-end phases, unavailable tubulin `U`, and free available tubulin `F`. -/
@[ext]
structure TubulinState (N : ℕ) where
  /-- Polymerized length `L_j` of each microtubule `j`. -/
  lengths : Fin N → ℝ
  /-- Plus-end dynamic instability phase of each microtubule `j`. -/
  plusPhase : Fin N → EndPhase
  /-- Minus-end dynamic instability phase of each microtubule `j`. -/
  minusPhase : Fin N → EndPhase
  /-- Unavailable (recently depolymerized) tubulin pool `U`. -/
  unavailable : ℝ
  /-- Free tubulin pool `F` available for polymerization. -/
  free : ℝ

/-- Total tubulin `T_tot = (∑ j, lengths j) + U + F` across microtubules and soluble pools. -/
def TubulinState.totalTubulin {N : ℕ} (s : TubulinState N) : ℝ :=
  (∑ j, s.lengths j) + s.unavailable + s.free

/-- Definitional unfolding of `TubulinState.totalTubulin`. -/
theorem TubulinState.totalTubulin_def {N : ℕ} (s : TubulinState N) :
    s.totalTubulin = (∑ j, s.lengths j) + s.unavailable + s.free := by rfl

/-- Constructor evaluation for `TubulinState.totalTubulin`. -/
@[simp, grind =]
theorem TubulinState.totalTubulin_mk {N : ℕ} (lengths : Fin N → ℝ)
    (plusPhase minusPhase : Fin N → EndPhase) (unavailable free : ℝ) :
    (TubulinState.mk lengths plusPhase minusPhase unavailable free).totalTubulin =
      (∑ j, lengths j) + unavailable + free := by rfl

/-- Physical nonnegativity of all filament lengths and both soluble tubulin pools. -/
def TubulinState.IsNonneg {N : ℕ} (s : TubulinState N) : Prop :=
  (∀ j, 0 ≤ s.lengths j) ∧ 0 ≤ s.unavailable ∧ 0 ≤ s.free

/-- Definitional unfolding of `TubulinState.IsNonneg`. -/
theorem TubulinState.isNonneg_def {N : ℕ} (s : TubulinState N) :
    s.IsNonneg = ((∀ j, 0 ≤ s.lengths j) ∧ 0 ≤ s.unavailable ∧ 0 ≤ s.free) := by rfl

/-- Characterization of `TubulinState.IsNonneg`. -/
@[simp, grind =]
theorem TubulinState.isNonneg_iff {N : ℕ} {s : TubulinState N} :
    s.IsNonneg ↔ (∀ j, 0 ≤ s.lengths j) ∧ 0 ≤ s.unavailable ∧ 0 ≤ s.free := Iff.rfl

/-- Each microtubule length in a nonnegative state is bounded above by `totalTubulin`. -/
theorem TubulinState.lengths_le_totalTubulin {N : ℕ} {s : TubulinState N} (hs : s.IsNonneg)
    (j : Fin N) : s.lengths j ≤ s.totalTubulin := by
  have hj := Finset.single_le_sum (fun i _ ↦ hs.1 i) (Finset.mem_univ j)
  have hU := hs.2.1; have hF := hs.2.2
  rw [TubulinState.totalTubulin_def]; linarith

/-- Depolymerization and complete-catastrophe reseeding substep: each microtubule `j` loses
`min (s.lengths j) (shrinkLoss j)` into `unavailable`, and any filament with
`s.lengths j ≤ shrinkLoss j` is reseeded at length `0` with both ends in `growth`. -/
noncomputable def shrinkAndReseedStep {N : ℕ} (shrinkLoss : Fin N → ℝ) (s : TubulinState N) :
    TubulinState N where
  lengths := fun j ↦ s.lengths j - min (s.lengths j) (shrinkLoss j)
  plusPhase := fun j ↦ if s.lengths j ≤ shrinkLoss j then .growth else s.plusPhase j
  minusPhase := fun j ↦ if s.lengths j ≤ shrinkLoss j then .growth else s.minusPhase j
  unavailable := s.unavailable + ∑ j, min (s.lengths j) (shrinkLoss j)
  free := s.free

/-- Definitional unfolding of `shrinkAndReseedStep`. -/
theorem shrinkAndReseedStep_def {N : ℕ} (shrinkLoss : Fin N → ℝ) (s : TubulinState N) :
    shrinkAndReseedStep shrinkLoss s =
      { lengths := fun j ↦ s.lengths j - min (s.lengths j) (shrinkLoss j)
        plusPhase := fun j ↦ if s.lengths j ≤ shrinkLoss j then .growth else s.plusPhase j
        minusPhase := fun j ↦ if s.lengths j ≤ shrinkLoss j then .growth else s.minusPhase j
        unavailable := s.unavailable + ∑ j, min (s.lengths j) (shrinkLoss j)
        free := s.free } := by rfl

/-- Complete-catastrophe reseeding resets length to `0` and both ends to `growth`. -/
theorem shrinkAndReseedStep_of_catastrophe {N : ℕ} {shrinkLoss : Fin N → ℝ} {s : TubulinState N}
    {j : Fin N} (hcat : s.lengths j ≤ shrinkLoss j) :
    (shrinkAndReseedStep shrinkLoss s).lengths j = 0 ∧
      (shrinkAndReseedStep shrinkLoss s).plusPhase j = .growth ∧
      (shrinkAndReseedStep shrinkLoss s).minusPhase j = .growth := by
  simp [shrinkAndReseedStep_def, hcat]

/-- Nonnegativity is preserved under `shrinkAndReseedStep` for nonnegative shrinkage losses. -/
theorem isNonneg_shrinkAndReseedStep {N : ℕ} {shrinkLoss : Fin N → ℝ} {s : TubulinState N}
    (hs : s.IsNonneg) (hLoss : ∀ j, 0 ≤ shrinkLoss j) :
    (shrinkAndReseedStep shrinkLoss s).IsNonneg := by
  rw [shrinkAndReseedStep_def]
  refine ⟨fun j ↦ sub_nonneg.mpr (min_le_left _ _), ?_, hs.2.2⟩
  exact add_nonneg hs.2.1 (Finset.sum_nonneg fun j _ ↦ le_min (hs.1 j) (hLoss j))

/-- Total tubulin is identically conserved by shrinking and complete-catastrophe reseeding. -/
@[simp, grind =]
theorem totalTubulin_shrinkAndReseedStep {N : ℕ} (shrinkLoss : Fin N → ℝ) (s : TubulinState N) :
    (shrinkAndReseedStep shrinkLoss s).totalTubulin = s.totalTubulin := by
  simp only [shrinkAndReseedStep_def, TubulinState.totalTubulin_def, Finset.sum_sub_distrib]; ring

/-- Soluble pool release transferring fraction `θ` of unavailable tubulin `U` into `F`. -/
def releaseUnavailableStep {N : ℕ} (θ : ℝ) (s : TubulinState N) : TubulinState N where
  lengths := s.lengths
  plusPhase := s.plusPhase
  minusPhase := s.minusPhase
  unavailable := (1 - θ) * s.unavailable
  free := s.free + θ * s.unavailable

/-- Definitional unfolding of `releaseUnavailableStep`. -/
theorem releaseUnavailableStep_def {N : ℕ} (θ : ℝ) (s : TubulinState N) :
    releaseUnavailableStep θ s =
      { lengths := s.lengths, plusPhase := s.plusPhase, minusPhase := s.minusPhase,
        unavailable := (1 - θ) * s.unavailable, free := s.free + θ * s.unavailable } := by rfl

/-- For release fraction `θ ∈ [0, 1]`, `releaseUnavailableStep` preserves state nonnegativity. -/
theorem isNonneg_releaseUnavailableStep {N : ℕ} {θ : ℝ} {s : TubulinState N} (hθ : θ ∈ Icc 0 1)
    (hs : s.IsNonneg) : (releaseUnavailableStep θ s).IsNonneg := by
  rw [releaseUnavailableStep_def]
  exact ⟨hs.1, mul_nonneg (sub_nonneg.mpr hθ.2) hs.2.1,
    add_nonneg hs.2.2 (mul_nonneg hθ.1 hs.2.1)⟩

/-- Total tubulin is identically conserved by unavailable-to-free tubulin release. -/
@[simp, grind =]
theorem totalTubulin_releaseUnavailableStep {N : ℕ} (θ : ℝ) (s : TubulinState N) :
    (releaseUnavailableStep θ s).totalTubulin = s.totalTubulin := by
  simp only [releaseUnavailableStep_def, TubulinState.totalTubulin_def]; ring

/-- Michaelis–Menten desired polymerization length `(F / (Fhalf + F)) * vg * tg`. -/
noncomputable def desiredGrowth (F Fhalf vg tg : ℝ) : ℝ := (F / (Fhalf + F)) * vg * tg

/-- Definitional unfolding of `desiredGrowth`. -/
theorem desiredGrowth_def (F Fhalf vg tg : ℝ) :
    desiredGrowth F Fhalf vg tg = (F / (Fhalf + F)) * vg * tg := by rfl

/-- Desired polymerization vanishes when the free tubulin pool `F` is `0`. -/
@[simp, grind =]
theorem desiredGrowth_zero_free (Fhalf vg tg : ℝ) : desiredGrowth 0 Fhalf vg tg = 0 := by
  simp [desiredGrowth_def]

/-- Michaelis–Menten desired polymerization is nonnegative for nonnegative arguments. -/
theorem desiredGrowth_nonneg {F Fhalf vg tg : ℝ} (hF : 0 ≤ F) (hFhalf : 0 ≤ Fhalf) (hvg : 0 ≤ vg)
    (htg : 0 ≤ tg) : 0 ≤ desiredGrowth F Fhalf vg tg := by
  rw [desiredGrowth_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hF (add_nonneg hFhalf hF)) hvg) htg

/-- Michaelis–Menten saturation bounds `desiredGrowth F Fhalf vg tg` above by `vg * tg`. -/
theorem desiredGrowth_le_unconstrained {F Fhalf vg tg : ℝ} (hF : 0 ≤ F) (hFhalf : 0 ≤ Fhalf)
    (hvg : 0 ≤ vg) (htg : 0 ≤ tg) : desiredGrowth F Fhalf vg tg ≤ vg * tg := by
  have hfrac : F / (Fhalf + F) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_left hFhalf) (add_nonneg hFhalf hF)
  calc
    desiredGrowth F Fhalf vg tg = (F / (Fhalf + F)) * (vg * tg) := by
      rw [desiredGrowth_def, mul_assoc]
    _ ≤ 1 * (vg * tg) := mul_le_mul_of_nonneg_right hfrac (mul_nonneg hvg htg)
    _ = vg * tg := one_mul _

/-- Scarce-tubulin proportional allocation rule: grants `xTilde j` when `∑ i, xTilde i ≤ F`,
and rations proportionally `(xTilde j / ∑ i, xTilde i) * F` when `F < ∑ i, xTilde i`. -/
noncomputable def allocatedGrowth {N : ℕ} (F : ℝ) (xTilde : Fin N → ℝ) (j : Fin N) : ℝ :=
  if ∑ i, xTilde i ≤ F then xTilde j else (xTilde j / ∑ i, xTilde i) * F

/-- Definitional unfolding of `allocatedGrowth`. -/
theorem allocatedGrowth_def {N : ℕ} (F : ℝ) (xTilde : Fin N → ℝ) (j : Fin N) :
    allocatedGrowth F xTilde j =
      if ∑ i, xTilde i ≤ F then xTilde j else (xTilde j / ∑ i, xTilde i) * F := by rfl

/-- When free tubulin covers total desired polymerization (`∑ i, xTilde i ≤ F`), each microtubule
receives `xTilde j`. -/
theorem allocatedGrowth_of_sum_le {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ} (h : ∑ i, xTilde i ≤ F)
    (j : Fin N) : allocatedGrowth F xTilde j = xTilde j := by simp [allocatedGrowth_def, h]

/-- When free tubulin is scarce (`F < ∑ i, xTilde i`), each microtubule receives
`(xTilde j / ∑ i, xTilde i) * F`. -/
theorem allocatedGrowth_of_lt_sum {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ} (h : F < ∑ i, xTilde i)
    (j : Fin N) : allocatedGrowth F xTilde j = (xTilde j / ∑ i, xTilde i) * F := by
  simp [allocatedGrowth_def, not_le.mpr h]

/-- Allocated polymerization is nonnegative when `0 ≤ F` and desired growths are nonnegative. -/
theorem allocatedGrowth_nonneg {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ} (hF : 0 ≤ F)
    (hx : ∀ i, 0 ≤ xTilde i) (j : Fin N) : 0 ≤ allocatedGrowth F xTilde j := by
  rw [allocatedGrowth_def]
  split_ifs with h
  · exact hx j
  · exact mul_nonneg (div_nonneg (hx j) (hF.trans_lt (not_le.mp h)).le) hF

/-- Allocated polymerization never exceeds desired polymerization `xTilde j` when `0 ≤ F` and
desired growths are nonnegative. -/
theorem allocatedGrowth_le {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ} (hF : 0 ≤ F)
    (hx : ∀ i, 0 ≤ xTilde i) (j : Fin N) : allocatedGrowth F xTilde j ≤ xTilde j := by
  rw [allocatedGrowth_def]
  split_ifs with h
  · exact le_rfl
  · have hlt : F < ∑ i, xTilde i := not_le.mp h
    have hsum_pos : 0 < ∑ i, xTilde i := hF.trans_lt hlt
    calc
      (xTilde j / ∑ i, xTilde i) * F = xTilde j * (F / ∑ i, xTilde i) := by ring
      _ ≤ xTilde j * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hlt.le hsum_pos.le) (hx j)
      _ = xTilde j := mul_one _

/-- Total allocated polymerization across all `N` microtubules equals `min F (∑ i, xTilde i)`
whenever `0 ≤ F`. -/
theorem sum_allocatedGrowth {N : ℕ} {F : ℝ} (hF : 0 ≤ F) (xTilde : Fin N → ℝ) :
    ∑ j, allocatedGrowth F xTilde j = min F (∑ i, xTilde i) := by
  by_cases h : ∑ i, xTilde i ≤ F
  · simp [allocatedGrowth_def, h]
  · have hlt : F < ∑ i, xTilde i := not_le.mp h
    have hsum_pos : 0 < ∑ i, xTilde i := hF.trans_lt hlt
    simp only [allocatedGrowth_def, h, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
    rw [div_self hsum_pos.ne', one_mul, min_eq_left hlt.le]

/-- Remaining free tubulin `F - ∑ i, x i` after depleting polymerized lengths `x`. -/
def depletedFreeTubulin {N : ℕ} (F : ℝ) (x : Fin N → ℝ) : ℝ := F - ∑ i, x i

/-- Definitional unfolding of `depletedFreeTubulin`. -/
theorem depletedFreeTubulin_def {N : ℕ} (F : ℝ) (x : Fin N → ℝ) :
    depletedFreeTubulin F x = F - ∑ i, x i := by rfl

/-- After allocating growth via `allocatedGrowth`, free tubulin stays nonnegative for `0 ≤ F`. -/
theorem depletedFreeTubulin_allocatedGrowth_nonneg {N : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (xTilde : Fin N → ℝ) : 0 ≤ depletedFreeTubulin F (allocatedGrowth F xTilde) := by
  rw [depletedFreeTubulin_def, sum_allocatedGrowth hF]; exact sub_nonneg.mpr (min_le_left F _)

/-- When free tubulin is scarce (`F < ∑ i, xTilde i`) and `0 ≤ F`, proportional allocation
exhausts the free tubulin pool completely. -/
theorem depletedFreeTubulin_allocatedGrowth_of_lt_sum {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ}
    (hF : 0 ≤ F) (h : F < ∑ i, xTilde i) :
    depletedFreeTubulin F (allocatedGrowth F xTilde) = 0 := by
  rw [depletedFreeTubulin_def, sum_allocatedGrowth hF, min_eq_left h.le, sub_self]

/-- When free tubulin covers demand (`∑ i, xTilde i ≤ F`), `depletedFreeTubulin` is
`F - ∑ i, xTilde i`. -/
theorem depletedFreeTubulin_allocatedGrowth_of_sum_le {N : ℕ} {F : ℝ} {xTilde : Fin N → ℝ}
    (h : ∑ i, xTilde i ≤ F) :
    depletedFreeTubulin F (allocatedGrowth F xTilde) = F - ∑ i, xTilde i := by
  simp [depletedFreeTubulin_def, allocatedGrowth_def, h]

/-- Polymerization substep applying `allocatedGrowth` to lengths and depleting free tubulin. -/
noncomputable def growthStep {N : ℕ} (xTilde : Fin N → ℝ) (s : TubulinState N) :
    TubulinState N where
  lengths := fun j ↦ s.lengths j + allocatedGrowth s.free xTilde j
  plusPhase := s.plusPhase
  minusPhase := s.minusPhase
  unavailable := s.unavailable
  free := depletedFreeTubulin s.free (allocatedGrowth s.free xTilde)

/-- Definitional unfolding of `growthStep`. -/
theorem growthStep_def {N : ℕ} (xTilde : Fin N → ℝ) (s : TubulinState N) :
    growthStep xTilde s =
      { lengths := fun j ↦ s.lengths j + allocatedGrowth s.free xTilde j
        plusPhase := s.plusPhase, minusPhase := s.minusPhase, unavailable := s.unavailable,
        free := depletedFreeTubulin s.free (allocatedGrowth s.free xTilde) } := by rfl

/-- State nonnegativity is preserved by `growthStep` for nonnegative desired growths. -/
theorem isNonneg_growthStep {N : ℕ} {xTilde : Fin N → ℝ} {s : TubulinState N}
    (hs : s.IsNonneg) (hx : ∀ j, 0 ≤ xTilde j) : (growthStep xTilde s).IsNonneg := by
  rw [growthStep_def]
  exact ⟨fun j ↦ add_nonneg (hs.1 j) (allocatedGrowth_nonneg hs.2.2 hx j), hs.2.1,
    depletedFreeTubulin_allocatedGrowth_nonneg hs.2.2 xTilde⟩

/-- Total tubulin is identically conserved by `growthStep`. -/
@[simp, grind =]
theorem totalTubulin_growthStep {N : ℕ} (xTilde : Fin N → ℝ) (s : TubulinState N) :
    (growthStep xTilde s).totalTubulin = s.totalTubulin := by
  simp only [growthStep_def, depletedFreeTubulin_def, TubulinState.totalTubulin_def,
    Finset.sum_add_distrib]
  ring

/-- Complete discrete-time Euler stochastic step over `[t_i, t_i + Δt]` combining
`singleShrinkStep` at both plus and minus ends, `shrinkAndReseedStep`, `releaseUnavailableStep`,
and Michaelis–Menten rationed `growthStep`. -/
noncomputable def eulerStochasticStep {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlus tsPlus tgMinus tsMinus : Fin N → ℝ) (s : TubulinState N) : TubulinState N :=
  let dPlus := fun j ↦ singleShrinkStep Δt (s.plusPhase j) (tgPlus j) (tsPlus j)
  let dMinus := fun j ↦ singleShrinkStep Δt (s.minusPhase j) (tgMinus j) (tsMinus j)
  let sPhased : TubulinState N :=
    { lengths := s.lengths, plusPhase := fun j ↦ (dPlus j).exitPhase,
      minusPhase := fun j ↦ (dMinus j).exitPhase, unavailable := s.unavailable, free := s.free }
  let shrinkLoss := fun j ↦ vsPlus * (dPlus j).timeShrink + vsMinus * (dMinus j).timeShrink
  let sReleased := releaseUnavailableStep θ (shrinkAndReseedStep shrinkLoss sPhased)
  let xTilde := fun j ↦
    desiredGrowth sReleased.free Fhalf vgPlus (dPlus j).timeGrowth +
      desiredGrowth sReleased.free Fhalf vgMinus (dMinus j).timeGrowth
  growthStep xTilde sReleased

/-- Definitional unfolding of `eulerStochasticStep`. -/
theorem eulerStochasticStep_def {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlus tsPlus tgMinus tsMinus : Fin N → ℝ) (s : TubulinState N) :
    eulerStochasticStep Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus tgPlus tsPlus tgMinus tsMinus s =
      let dPlus := fun j ↦ singleShrinkStep Δt (s.plusPhase j) (tgPlus j) (tsPlus j)
      let dMinus := fun j ↦ singleShrinkStep Δt (s.minusPhase j) (tgMinus j) (tsMinus j)
      let sPhased : TubulinState N :=
        { lengths := s.lengths, plusPhase := fun j ↦ (dPlus j).exitPhase,
          minusPhase := fun j ↦ (dMinus j).exitPhase, unavailable := s.unavailable,
          free := s.free }
      let shrinkLoss := fun j ↦ vsPlus * (dPlus j).timeShrink + vsMinus * (dMinus j).timeShrink
      let sReleased := releaseUnavailableStep θ (shrinkAndReseedStep shrinkLoss sPhased)
      let xTilde := fun j ↦
        desiredGrowth sReleased.free Fhalf vgPlus (dPlus j).timeGrowth +
          desiredGrowth sReleased.free Fhalf vgMinus (dMinus j).timeGrowth
      growthStep xTilde sReleased := by rfl

/-- The full composite discrete-time step `eulerStochasticStep` conserves `totalTubulin`
identically. -/
@[simp, grind =]
theorem totalTubulin_eulerStochasticStep {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlus tsPlus tgMinus tsMinus : Fin N → ℝ) (s : TubulinState N) :
    (eulerStochasticStep Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlus tsPlus tgMinus tsMinus s).totalTubulin = s.totalTubulin := by
  rw [eulerStochasticStep_def]
  simp only [totalTubulin_growthStep, totalTubulin_releaseUnavailableStep,
    totalTubulin_shrinkAndReseedStep, TubulinState.totalTubulin_mk]
  rw [TubulinState.totalTubulin_def]

/-- `eulerStochasticStep` preserves `IsNonneg` for nonnegative parameters, `θ ∈ [0, 1]`, and
nonnegative holding-time draws. -/
theorem isNonneg_eulerStochasticStep {N : ℕ} {Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ}
    {tgPlus tsPlus tgMinus tsMinus : Fin N → ℝ} {s : TubulinState N}
    (hΔt : 0 ≤ Δt) (hθ : θ ∈ Icc 0 1) (hFhalf : 0 ≤ Fhalf) (hvgPlus : 0 ≤ vgPlus)
    (hvgMinus : 0 ≤ vgMinus) (hvsPlus : 0 ≤ vsPlus) (hvsMinus : 0 ≤ vsMinus)
    (htgPlus : ∀ j, 0 ≤ tgPlus j) (htsPlus : ∀ j, 0 ≤ tsPlus j)
    (htgMinus : ∀ j, 0 ≤ tgMinus j) (htsMinus : ∀ j, 0 ≤ tsMinus j) (hs : s.IsNonneg) :
    (eulerStochasticStep Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlus tsPlus tgMinus tsMinus s).IsNonneg := by
  rw [eulerStochasticStep_def]
  let dPlus := fun j ↦ singleShrinkStep Δt (s.plusPhase j) (tgPlus j) (tsPlus j)
  let dMinus := fun j ↦ singleShrinkStep Δt (s.minusPhase j) (tgMinus j) (tsMinus j)
  have hsPhased :
      ({ lengths := s.lengths, plusPhase := fun j ↦ (dPlus j).exitPhase,
         minusPhase := fun j ↦ (dMinus j).exitPhase, unavailable := s.unavailable,
         free := s.free } : TubulinState N).IsNonneg := hs
  have hLoss : ∀ j, 0 ≤ vsPlus * (dPlus j).timeShrink + vsMinus * (dMinus j).timeShrink :=
    fun j ↦ add_nonneg
      (mul_nonneg hvsPlus (singleShrinkStep_timeShrink_nonneg hΔt (htsPlus j) _ _))
      (mul_nonneg hvsMinus (singleShrinkStep_timeShrink_nonneg hΔt (htsMinus j) _ _))
  have hsRel := isNonneg_releaseUnavailableStep hθ (isNonneg_shrinkAndReseedStep hsPhased hLoss)
  refine isNonneg_growthStep hsRel fun j ↦ add_nonneg ?_ ?_
  · exact desiredGrowth_nonneg hsRel.2.2 hFhalf hvgPlus
      (singleShrinkStep_timeGrowth_nonneg hΔt (htgPlus j) _ _)
  · exact desiredGrowth_nonneg hsRel.2.2 hFhalf hvgMinus
      (singleShrinkStep_timeGrowth_nonneg hΔt (htgMinus j) _ _)

/-- Multi-step trajectory iterating `eulerStochasticStep` from `s₀` along step-indexed draws. -/
noncomputable def eulerTrajectory {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ) (s₀ : TubulinState N) :
    ℕ → TubulinState N
  | 0 => s₀
  | k + 1 =>
    eulerStochasticStep Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      (tgPlusSeq k) (tsPlusSeq k) (tgMinusSeq k) (tsMinusSeq k)
      (eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
        tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k)

/-- Initial condition at step `0` of `eulerTrajectory`. -/
@[simp, grind =]
theorem eulerTrajectory_zero {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ) (s₀ : TubulinState N) :
    eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ 0 = s₀ := by rfl

/-- One-step recursion relation of `eulerTrajectory`. -/
@[simp, grind =]
theorem eulerTrajectory_succ {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ) (s₀ : TubulinState N) (k : ℕ) :
    eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ (k + 1) =
      eulerStochasticStep Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
        (tgPlusSeq k) (tsPlusSeq k) (tgMinusSeq k) (tsMinusSeq k)
        (eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
          tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k) := by rfl

/-- Total tubulin is identically invariant across all steps `k : ℕ` of `eulerTrajectory`. -/
@[simp, grind =]
theorem totalTubulin_eulerTrajectory {N : ℕ} (Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ)
    (tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ) (s₀ : TubulinState N) (k : ℕ) :
    (eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k).totalTubulin = s₀.totalTubulin := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- State nonnegativity is preserved across all steps `k : ℕ` of `eulerTrajectory`. -/
theorem isNonneg_eulerTrajectory {N : ℕ} {Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ}
    {tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ} {s₀ : TubulinState N}
    (hΔt : 0 ≤ Δt) (hθ : θ ∈ Icc 0 1) (hFhalf : 0 ≤ Fhalf) (hvgPlus : 0 ≤ vgPlus)
    (hvgMinus : 0 ≤ vgMinus) (hvsPlus : 0 ≤ vsPlus) (hvsMinus : 0 ≤ vsMinus)
    (htgPlus : ∀ k j, 0 ≤ tgPlusSeq k j) (htsPlus : ∀ k j, 0 ≤ tsPlusSeq k j)
    (htgMinus : ∀ k j, 0 ≤ tgMinusSeq k j) (htsMinus : ∀ k j, 0 ≤ tsMinusSeq k j)
    (hs₀ : s₀.IsNonneg) (k : ℕ) :
    (eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k).IsNonneg := by
  induction k with
  | zero => exact hs₀
  | succ k ih =>
    exact isNonneg_eulerStochasticStep hΔt hθ hFhalf hvgPlus hvgMinus hvsPlus hvsMinus
      (htgPlus k) (htsPlus k) (htgMinus k) (htsMinus k) ih

/-- At every step `k : ℕ` of `eulerTrajectory`, each microtubule length is bounded above by
the initial total tubulin `s₀.totalTubulin`. -/
theorem lengths_eulerTrajectory_le_totalTubulin {N : ℕ}
    {Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus : ℝ}
    {tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq : ℕ → Fin N → ℝ} {s₀ : TubulinState N}
    (hΔt : 0 ≤ Δt) (hθ : θ ∈ Icc 0 1) (hFhalf : 0 ≤ Fhalf) (hvgPlus : 0 ≤ vgPlus)
    (hvgMinus : 0 ≤ vgMinus) (hvsPlus : 0 ≤ vsPlus) (hvsMinus : 0 ≤ vsMinus)
    (htgPlus : ∀ k j, 0 ≤ tgPlusSeq k j) (htsPlus : ∀ k j, 0 ≤ tsPlusSeq k j)
    (htgMinus : ∀ k j, 0 ≤ tgMinusSeq k j) (htsMinus : ∀ k j, 0 ≤ tsMinusSeq k j)
    (hs₀ : s₀.IsNonneg) (k : ℕ) (j : Fin N) :
    (eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k).lengths j ≤ s₀.totalTubulin := by
  have hnonneg := isNonneg_eulerTrajectory hΔt hθ hFhalf hvgPlus hvgMinus hvsPlus hvsMinus
    htgPlus htsPlus htgMinus htsMinus hs₀ k
  exact (TubulinState.lengths_le_totalTubulin hnonneg j).trans_eq
    (totalTubulin_eulerTrajectory Δt θ Fhalf vgPlus vgMinus vsPlus vsMinus
      tgPlusSeq tsPlusSeq tgMinusSeq tsMinusSeq s₀ k)

end DiscreteTimeStochasticStep

end Papers.arxiv_2310_13666
