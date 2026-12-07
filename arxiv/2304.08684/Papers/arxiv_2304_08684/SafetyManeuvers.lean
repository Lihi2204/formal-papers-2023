module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Aaron D. Ames, "Intermittent
   Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit
   Transfers", arXiv:2304.08684 (v1), https://arxiv.org/abs/2304.08684. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08684.ImpulsiveSafety

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Event-Triggered Impulsive Safety Maneuvers

Formalization of Section 4 ("Impulsive Safety Maneuvers", Eqs. (12)–(13) at `main.tex:419-427`,
Proposition 2 at `main.tex:429-431`, and Remark 3 at `main.tex:435-440`) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Predicted inter-event rate and maneuver trigger functional (Eq. (12), `main.tex:419-421`)**:
  `Papers.arxiv_2304_08684.predictedInterEventRate`,
  `Papers.arxiv_2304_08684.predictedInterEventRate_def`,
  `Papers.arxiv_2304_08684.predictedInterEventRate_apply`,
  `Papers.arxiv_2304_08684.maneuverTriggerFn`,
  `Papers.arxiv_2304_08684.maneuverTriggerFn_def`,
  `Papers.arxiv_2304_08684.maneuverTriggerFn_apply`,
  `Papers.arxiv_2304_08684.predictedAvgInterEventTime`,
  `Papers.arxiv_2304_08684.predictedAvgInterEventTime_def`,
  `Papers.arxiv_2304_08684.predictedAvgInterEventTime_apply`,
  `Papers.arxiv_2304_08684.hasDerivAt_predictedAvgInterEventTime`,
  `Papers.arxiv_2304_08684.strictMonoOn_predictedAvgInterEventTime`.
* **Second-impulse maneuver trigger and two-step safety maneuver trajectories
  (Eq. (13), `main.tex:423-427`)**:
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger`,
  `Papers.arxiv_2304_08684.isSecondImpulseTrigger_def`,
  `Papers.arxiv_2304_08684.isSecondImpulseTrigger_iff`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.le`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.pos_of_mem_Ico`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.unique`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.eq_min_of_triggers`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.of_eq_min`,
  `Papers.arxiv_2304_08684.IsSecondImpulseTrigger.of_safetyOnly`,
  `Papers.arxiv_2304_08684.IsSafetyManeuverTrajectory`,
  `Papers.arxiv_2304_08684.isSafetyManeuverTrajectory_def`,
  `Papers.arxiv_2304_08684.isSafetyManeuverTrajectory_iff`.
* **Safety, two-step MIET, single-step MIET, and two-step inter-event improvement (Proposition 2,
  Remark 3)**:
  `Papers.arxiv_2304_08684.impulsiveSafetyManeuver_safety_and_nonZeno`,
  `Papers.arxiv_2304_08684.impulsiveSafetyManeuver_safety_and_nonZeno_of_preJump`,
  `Papers.arxiv_2304_08684.impulsiveSafetyManeuver_singleStep_miet`,
  `Papers.arxiv_2304_08684.twoStepAvgInterEvent_ge`,
  `Papers.arxiv_2304_08684.twoStepAvgInterEvent_strict_lt`,
  `Papers.arxiv_2304_08684.predictedAvgInterEventTime_strict_gt_of_pos_maneuverTriggerFn`.

## Formalization Notes

* **`arXiv:2304.08684v1` Section 4, Eq. (13) (`main.tex:422-427`)**:
  Prose at `main.tex:422` writes `τ_p(h(x(t_i)))` where Eq. (13) (`main.tex:426`) writes
  `τ_p(h(x(t_{i+1})))` (the post-jump state at the start of `[t_{i+1}, t_{i+2}]`).
  `IsSecondImpulseTrigger` follows Eq. (13) (`x(t_{i+1})`) and enforces `a ≤ t` (`t ≥ t_{i+1}`)
  for monotone jump times; `IsSecondImpulseTrigger.of_eq_min` and
  `IsSecondImpulseTrigger.eq_min_of_triggers` include the standing nonnegativity condition
  `0 ≤ τ_p(h(x(t_{i+1})))` of a predicted inter-event duration, and
  `impulsiveSafetyManeuver_singleStep_miet` establishes single-step MIET under `0 < τMin ≤ τ_p`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### Predicted Inter-Event Time Rate and Maneuver Trigger Functional -/

section ManeuverTriggerDefs

/-- Predicted inter-event time rate of change along flow `F`:
`τp'(x) = deriv τp (h x) * lieDeriv F h x`. -/
@[expose]
noncomputable def predictedInterEventRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) (x : E) : ℝ :=
  deriv τp (h x) * Dynamics.lieDeriv F h x

/-- Definitional unfolding of `predictedInterEventRate`. -/
theorem predictedInterEventRate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) :
    predictedInterEventRate F h τp = fun x ↦ deriv τp (h x) * Dynamics.lieDeriv F h x := rfl

/-- Pointwise evaluation of `predictedInterEventRate`. -/
@[simp, grind =]
theorem predictedInterEventRate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) (x : E) :
    predictedInterEventRate F h τp x = deriv τp (h x) * Dynamics.lieDeriv F h x := rfl

/-- Second-impulse maneuver trigger functional `Ξ_τ(x) = (1 + τp'(x)) / 2`. -/
@[expose] noncomputable def maneuverTriggerFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) (x : E) : ℝ :=
  (1 + predictedInterEventRate F h τp x) / 2

/-- Definitional unfolding of `maneuverTriggerFn`. -/
theorem maneuverTriggerFn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) :
    maneuverTriggerFn F h τp = fun x ↦ (1 + predictedInterEventRate F h τp x) / 2 := rfl

/-- Pointwise evaluation of `maneuverTriggerFn`. -/
@[simp, grind =]
theorem maneuverTriggerFn_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (τp : ℝ → ℝ) (x : E) :
    maneuverTriggerFn F h τp x = (1 + predictedInterEventRate F h τp x) / 2 := rfl

/-- Predicted average inter-event time `((t - tPrev) + τp (h (x t))) / 2` starting from the
first impulse time `tPrev`. -/
@[expose] noncomputable def predictedAvgInterEventTime {E : Type*} (τp : ℝ → ℝ) (h : E → ℝ)
    (tPrev : ℝ) (x : ℝ → E) (t : ℝ) : ℝ :=
  ((t - tPrev) + τp (h (x t))) / 2

/-- Definitional unfolding of `predictedAvgInterEventTime`. -/
theorem predictedAvgInterEventTime_def {E : Type*} (τp : ℝ → ℝ) (h : E → ℝ)
    (tPrev : ℝ) (x : ℝ → E) :
    predictedAvgInterEventTime τp h tPrev x =
      fun t ↦ ((t - tPrev) + τp (h (x t))) / 2 := rfl

/-- Pointwise evaluation of `predictedAvgInterEventTime`. -/
@[simp, grind =]
theorem predictedAvgInterEventTime_apply {E : Type*} (τp : ℝ → ℝ) (h : E → ℝ)
    (tPrev : ℝ) (x : ℝ → E) (t : ℝ) :
    predictedAvgInterEventTime τp h tPrev x t = ((t - tPrev) + τp (h (x t))) / 2 := rfl

/-- Along an undisturbed flow `x'(t) = F (x t)`, the time derivative of
`predictedAvgInterEventTime τp h tPrev x` equals `maneuverTriggerFn F h τp (x t)`. -/
theorem hasDerivAt_predictedAvgInterEventTime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {τp : ℝ → ℝ} {tPrev t : ℝ} {x : ℝ → E}
    (hx : HasDerivAt x (F (x t)) t)
    (hh : DifferentiableAt ℝ h (x t))
    (hτp : DifferentiableAt ℝ τp (h (x t))) :
    HasDerivAt (predictedAvgInterEventTime τp h tPrev x)
      (maneuverTriggerFn F h τp (x t)) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ s - tPrev) 1 t := (hasDerivAt_id t).sub_const tPrev
  have hx_bar : HasDerivAt (fun s : ℝ ↦ h (x s)) (Dynamics.lieDeriv F h (x t)) t := by
    simpa only [Function.comp_def, Dynamics.lieDeriv_def] using hh.hasFDerivAt.comp_hasDerivAt t hx
  have hτ_comp : HasDerivAt (fun s : ℝ ↦ τp (h (x s)))
      (deriv τp (h (x t)) * Dynamics.lieDeriv F h (x t)) t :=
    hτp.hasDerivAt.comp t hx_bar
  have hsum : HasDerivAt (fun s : ℝ ↦ ((s - tPrev) + τp (h (x s))) / 2)
      ((1 + deriv τp (h (x t)) * Dynamics.lieDeriv F h (x t)) / 2) t := by
    change HasDerivAt (((fun s : ℝ ↦ s - tPrev) + fun s ↦ τp (h (x s))) / 2)
      ((1 + deriv τp (h (x t)) * Dynamics.lieDeriv F h (x t)) / 2) t
    exact (ht.add hτ_comp).div_const 2
  simpa only [predictedAvgInterEventTime_def, maneuverTriggerFn_apply,
    predictedInterEventRate_apply] using hsum

/-- While `maneuverTriggerFn F h τp (x s) > 0` along an undisturbed flow on `[a, b]`,
`predictedAvgInterEventTime τp h tPrev x` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_predictedAvgInterEventTime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {τp : ℝ → ℝ} {tPrev a b : ℝ} {x : ℝ → E}
    (hxCont : ContinuousOn x (Icc a b))
    (hxDeriv : ∀ s ∈ Ioo a b, HasDerivAt x (F (x s)) s)
    (hhDiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ h (x s))
    (hτpDiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ τp (h (x s)))
    (hpos : ∀ s ∈ Ioo a b, 0 < maneuverTriggerFn F h τp (x s)) :
    StrictMonoOn (predictedAvgInterEventTime τp h tPrev x) (Icc a b) := by
  have hgCont : ContinuousOn (predictedAvgInterEventTime τp h tPrev x) (Icc a b) := by
    intro s hs
    have hsub : ContinuousWithinAt (fun t : ℝ ↦ t - tPrev) (Icc a b) s :=
      continuousAt_id.sub continuousAt_const |>.continuousWithinAt
    have hcomp : ContinuousWithinAt (fun t : ℝ ↦ τp (h (x t))) (Icc a b) s := by
      have hhAt : ContinuousAt h (x s) := (hhDiff s hs).continuousAt
      have hτAt : ContinuousAt τp (h (x s)) := (hτpDiff s hs).continuousAt
      exact (hτAt.comp hhAt).continuousWithinAt.comp (hxCont s hs) (mapsTo_univ _ _)
    exact (hsub.add hcomp).div_const 2
  intro u hu v hv huv
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (predictedAvgInterEventTime τp h tPrev x)
    (fun s ↦ maneuverTriggerFn F h τp (x s))
    huv
    (hgCont.mono (Icc_subset_Icc hu.1 hv.2))
    (fun s hs ↦ hasDerivAt_predictedAvgInterEventTime
      (hxDeriv s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hv.2⟩)
      (hhDiff s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩)
      (hτpDiff s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩))
  have hc_pos : 0 < maneuverTriggerFn F h τp (x c) :=
    hpos c ⟨hu.1.trans_lt hc.1, hc.2.trans_le hv.2⟩
  have hdiff_pos : 0 < v - u := sub_pos.mpr huv
  have hdiv_pos :
      0 < (predictedAvgInterEventTime τp h tPrev x v -
        predictedAvgInterEventTime τp h tPrev x u) / (v - u) :=
    hslope ▸ hc_pos
  exact sub_pos.mp ((div_pos_iff_of_pos_right hdiff_pos).mp hdiv_pos)

end ManeuverTriggerDefs

/-! ### Second-Impulse Maneuver Trigger and Safety Maneuver Trajectories -/

section ManeuverTrajectories

/-- Second-impulse trigger characterization (Eq. (13), `main.tex:423-427`):
`b = min {t ≥ a | Ξ(y t) ≤ 0 ∨ (a + τp (h (y a)) ≤ t ∧ Ξ_τ(y t) ≤ 0)}`, capturing
`min {t_safe, t_τ}` when both triggers exist as well as `t_safe` when `Ξ_τ` never turns
nonpositive after `a + τp (h (y a))`. -/
@[expose] def IsSecondImpulseTrigger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (y : ℝ → E) (a b : ℝ) : Prop :=
  IsLeast
    {t : ℝ | a ≤ t ∧
      (greedyTriggerFn F h dBar α (y t) ≤ 0 ∨
        (a + τp (h (y a)) ≤ t ∧ maneuverTriggerFn F h τp (y t) ≤ 0))}
    b

/-- Definitional unfolding of `IsSecondImpulseTrigger`. -/
theorem isSecondImpulseTrigger_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (y : ℝ → E) (a b : ℝ) :
    IsSecondImpulseTrigger F h dBar α τp y a b =
      IsLeast
        {t : ℝ | a ≤ t ∧
          (greedyTriggerFn F h dBar α (y t) ≤ 0 ∨
            (a + τp (h (y a)) ≤ t ∧ maneuverTriggerFn F h τp (y t) ≤ 0))}
        b := rfl

/-- Characterization of `IsSecondImpulseTrigger`. -/
@[simp, grind =]
theorem isSecondImpulseTrigger_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (y : ℝ → E) (a b : ℝ) :
    IsSecondImpulseTrigger F h dBar α τp y a b ↔
      IsLeast
        {t : ℝ | a ≤ t ∧
          (greedyTriggerFn F h dBar α (y t) ≤ 0 ∨
            (a + τp (h (y a)) ≤ t ∧ maneuverTriggerFn F h τp (y t) ≤ 0))}
        b := Iff.rfl

namespace IsSecondImpulseTrigger

/-- A second-impulse trigger time `b` after `a` satisfies `a ≤ b`. -/
theorem le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ} {y : ℝ → E} {a b : ℝ}
    (htrig : IsSecondImpulseTrigger F h dBar α τp y a b) : a ≤ b :=
  htrig.1.1

/-- Prior to `b`, on `[a, b)`, the greedy safety trigger functional `greedyTriggerFn`
remains strictly positive. -/
theorem pos_of_mem_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ} {y : ℝ → E} {a b t : ℝ}
    (htrig : IsSecondImpulseTrigger F h dBar α τp y a b) (ht : t ∈ Ico a b) :
    0 < greedyTriggerFn F h dBar α (y t) := by
  by_contra hle
  exact not_le_of_gt ht.2 (htrig.2 ⟨ht.1, Or.inl (le_of_not_gt hle)⟩)

/-- Second-impulse trigger times are unique. -/
theorem unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ} {y : ℝ → E} {a b₁ b₂ : ℝ}
    (h₁ : IsSecondImpulseTrigger F h dBar α τp y a b₁)
    (h₂ : IsSecondImpulseTrigger F h dBar α τp y a b₂) : b₁ = b₂ :=
  IsLeast.unique h₁ h₂

/-- When both `tSafe` (`IsEventTrigger Ξ y a tSafe`) and `tTau`
(`IsEventTrigger Ξ_τ y (a + τp (h (y a))) tTau`) exist and `0 ≤ τp (h (y a))`,
`min tSafe tTau` satisfies `IsSecondImpulseTrigger`. -/
theorem of_eq_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {y : ℝ → E} {a tSafe tTau : ℝ}
    (hτp : 0 ≤ τp (h (y a)))
    (hsafe : IsEventTrigger (greedyTriggerFn F h dBar α) y a tSafe)
    (htau : IsEventTrigger (maneuverTriggerFn F h τp) y (a + τp (h (y a))) tTau) :
    IsSecondImpulseTrigger F h dBar α τp y a (min tSafe tTau) := by
  refine ⟨⟨le_min hsafe.le (by linarith [htau.le]), ?_⟩, fun t ht ↦ ?_⟩
  · rcases le_total tSafe tTau with hle | hle
    · rw [min_eq_left hle]
      exact Or.inl hsafe.nonpos
    · rw [min_eq_right hle]
      exact Or.inr ⟨htau.le, htau.nonpos⟩
  · rcases ht.2 with h1 | h2
    · exact (min_le_left _ _).trans (hsafe.2 ⟨ht.1, h1⟩)
    · exact (min_le_right _ _).trans (htau.2 h2)

/-- When both `tSafe` and `tTau` exist and `0 ≤ τp (h (y a))`, any second-impulse trigger time
`b` equals `min tSafe tTau`. -/
theorem eq_min_of_triggers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {y : ℝ → E} {a b tSafe tTau : ℝ}
    (hτp : 0 ≤ τp (h (y a)))
    (hb : IsSecondImpulseTrigger F h dBar α τp y a b)
    (hsafe : IsEventTrigger (greedyTriggerFn F h dBar α) y a tSafe)
    (htau : IsEventTrigger (maneuverTriggerFn F h τp) y (a + τp (h (y a))) tTau) :
    b = min tSafe tTau :=
  hb.unique (of_eq_min hτp hsafe htau)

/-- When `maneuverTriggerFn F h τp (y t) > 0` for all `t ≥ a + τp (h (y a))`, a greedy safety
trigger `tSafe` also satisfies `IsSecondImpulseTrigger`. -/
theorem of_safetyOnly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {y : ℝ → E} {a tSafe : ℝ}
    (hsafe : IsEventTrigger (greedyTriggerFn F h dBar α) y a tSafe)
    (hno_tau : ∀ t ≥ a + τp (h (y a)), 0 < maneuverTriggerFn F h τp (y t)) :
    IsSecondImpulseTrigger F h dBar α τp y a tSafe := by
  refine ⟨⟨hsafe.le, Or.inl hsafe.nonpos⟩, fun t ht ↦ ?_⟩
  rcases ht.2 with h1 | ⟨ht_dwell, h2⟩
  · exact hsafe.2 ⟨ht.1, h1⟩
  · exact absurd h2 (not_le_of_gt (hno_tau t ht_dwell))

end IsSecondImpulseTrigger

/-- Event-triggered safety maneuver trajectory (Eq. (11) at `main.tex:305-311` alternating with
Eq. (13) at `main.tex:423-427`): an `IsImpulsiveArc` whose even steps `2 * k → 2 * k + 1` use the
greedy trigger `IsEventTrigger`, whose odd steps `2 * k + 1 → 2 * k + 2` use
`IsSecondImpulseTrigger`, and whose finite-jump terminal ray (if `N = n`) preserves
`0 < greedyTriggerFn F h dBar α (x n s)` for all `s ≥ t n`. -/
@[expose] def IsSafetyManeuverTrajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) : Prop :=
  IsImpulsiveArc F G K d N t x ∧
  (∀ k : ℕ, ((2 * k : ℕ) : ℕ∞) < N →
    IsEventTrigger (greedyTriggerFn F h dBar α)
      (x (2 * k)) (t (2 * k)) (t (2 * k + 1))) ∧
  (∀ k : ℕ, ((2 * k + 1 : ℕ) : ℕ∞) < N →
    IsSecondImpulseTrigger F h dBar α τp
      (x (2 * k + 1)) (t (2 * k + 1)) (t (2 * k + 2))) ∧
  (∀ n : ℕ, N = n → ∀ s ≥ t n, 0 < greedyTriggerFn F h dBar α (x n s))

/-- Definitional unfolding of `IsSafetyManeuverTrajectory`. -/
theorem isSafetyManeuverTrajectory_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsSafetyManeuverTrajectory F G K h dBar α τp d N t x =
      (IsImpulsiveArc F G K d N t x ∧
      (∀ k : ℕ, ((2 * k : ℕ) : ℕ∞) < N →
        IsEventTrigger (greedyTriggerFn F h dBar α)
          (x (2 * k)) (t (2 * k)) (t (2 * k + 1))) ∧
      (∀ k : ℕ, ((2 * k + 1 : ℕ) : ℕ∞) < N →
        IsSecondImpulseTrigger F h dBar α τp
          (x (2 * k + 1)) (t (2 * k + 1)) (t (2 * k + 2))) ∧
      (∀ n : ℕ, N = n → ∀ s ≥ t n,
        0 < greedyTriggerFn F h dBar α (x n s))) := rfl

/-- Characterization of `IsSafetyManeuverTrajectory`. -/
@[simp, grind =]
theorem isSafetyManeuverTrajectory_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α τp : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsSafetyManeuverTrajectory F G K h dBar α τp d N t x ↔
      (IsImpulsiveArc F G K d N t x ∧
      (∀ k : ℕ, ((2 * k : ℕ) : ℕ∞) < N →
        IsEventTrigger (greedyTriggerFn F h dBar α)
          (x (2 * k)) (t (2 * k)) (t (2 * k + 1))) ∧
      (∀ k : ℕ, ((2 * k + 1 : ℕ) : ℕ∞) < N →
        IsSecondImpulseTrigger F h dBar α τp
          (x (2 * k + 1)) (t (2 * k + 1)) (t (2 * k + 2))) ∧
      (∀ n : ℕ, N = n → ∀ s ≥ t n,
        0 < greedyTriggerFn F h dBar α (x n s))) := Iff.rfl

end ManeuverTrajectories

/-! ### Global Safety and Non-Zeno Guarantees (Proposition 2 & Remark 3) -/

section Proposition2AndRemark1

private lemma pos_greedyTriggerFn_of_isSafetyManeuverTrajectory
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {d : ℝ → E} {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsSafetyManeuverTrajectory F G K h dBar α τp d N t x)
    {i : ℕ} (hi : (i : ℕ∞) < N) {s : ℝ} (hs : s ∈ Ico (t i) (t (i + 1))) :
    0 < greedyTriggerFn F h dBar α (x i s) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k] at hi hs ⊢
    exact (htraj.2.1 k hi).pos_of_mem_Ico hs
  · exact (htraj.2.2.1 k hi).pos_of_mem_Ico hs

private noncomputable def mietStepConst (L : NNReal) (B dBar c : ℝ) : ℝ :=
  if (L : ℝ) * (B + dBar) = 0 then 1 else c / ((L : ℝ) * (B + dBar))

private lemma mietStepConst_pos {L : NNReal} {B dBar c : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hdBar : 0 ≤ dBar) :
    0 < mietStepConst L B dBar c := by
  dsimp [mietStepConst]
  split_ifs with h0
  · exact zero_lt_one
  · exact div_pos hc
      (lt_of_le_of_ne (mul_nonneg L.coe_nonneg (add_nonneg hB hdBar)) (Ne.symm h0))

private lemma mietStepConst_le_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {a b c B : ℝ} {L : NNReal} (hab : a ≤ b) (hc : 0 < c)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (F (y s) + d s) s)
    (hd : ∀ s ∈ Ioo a b, ‖d s‖ ≤ dBar)
    (hsafe : ∀ s ∈ Icc a b, y s ∈ Dynamics.safeSet h)
    (hstart : c ≤ greedyTriggerFn F h dBar α (y a))
    (hend : greedyTriggerFn F h dBar α (y b) ≤ 0)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h)) :
    mietStepConst L B dBar c ≤ b - a := by
  have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero hab hc hyCont hyDeriv hd hsafe
    hstart hend hF_bdd hΞ_lip
  dsimp [mietStepConst]
  split_ifs with h0
  · exact absurd h0 hsub_ge.1.ne'
  · exact hsub_ge.2

/-- **Proposition 2 (Event-Triggered Impulsive Safety Maneuvers — Post-Jump Initial State)**:
Under the safeguarding controller and regularity hypotheses of Proposition 1, along any
alternating safety maneuver trajectory starting from `x 0 (t 0) ∈ Dynamics.safeSet h` with
`c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))`:
1. Every even greedy inter-event step satisfies `τ ≤ t (2 * k + 1) - t (2 * k)` and every
   two-step maneuver cycle satisfies `τ ≤ t (2 * k + 2) - t (2 * k)` for a uniform `τ > 0`;
2. If infinitely many jumps occur (`N = ⊤`), `t i → ∞` (no Zeno accumulation) and every
   `s ≥ t 0` belongs to `[t i, t (i + 1)]` with `x i s ∈ Dynamics.safeSet h`;
3. For every `N : ℕ∞`, all active flow arcs and any finite-jump terminal ray remain in
   `Dynamics.safeSet h`. -/
theorem impulsiveSafetyManeuver_safety_and_nonZeno
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsSafetyManeuverTrajectory F G K h dBar α τp d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h)
    (hx0_buf : c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))) :
    (∃ τ > 0,
      (∀ k : ℕ, ((2 * k : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 1) - t (2 * k)) ∧
      (∀ k : ℕ, ((2 * k + 1 : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 2) - t (2 * k)) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) := by
  have harc := htraj.1
  have htail := htraj.2.2.2
  have hinv_epoch : ∀ i : ℕ, (i : ℕ∞) ≤ N →
      x i (t i) ∈ Dynamics.safeSet h ∧
        c ≤ greedyTriggerFn F h dBar α (x i (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨hx0_safe, hx0_buf⟩
    | succ m ih =>
      intro hm_succ
      have hm_lt : (m : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hm_succ
      obtain ⟨hxm_safe, _⟩ := ih hm_lt.le
      have hm_arc := harc.1 m hm_lt
      have hm_safe_Icc : ∀ s ∈ Icc (t m) (t (m + 1)), x m s ∈ Dynamics.safeSet h :=
        mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hm_arc.2.1
          hxm_safe hm_arc.2.2.1 (fun s _ ↦ hd s)
          (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hm_lt hs)
      have hpre_safe : x m (t (m + 1)) ∈ Dynamics.safeSet h :=
        hm_safe_Icc (t (m + 1)) (right_mem_Icc.mpr hm_arc.1)
      rw [hm_arc.2.2.2]
      exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
  have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      x i s ∈ Dynamics.safeSet h := by
    intro i hi
    have hi_arc := harc.1 i hi
    exact mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hi_arc.2.1
      (hinv_epoch i hi.le).1 hi_arc.2.2.1 (fun s _ ↦ hd s)
      (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hi hs)
  have hsafe_ray : ∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h := by
    intro n hn
    subst hn
    have hn_arc := harc.2 n rfl
    exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hn_arc.1
      (hinv_epoch n le_rfl).1 hn_arc.2 (fun s _ ↦ hd s) (htail n rfl)
  let τ : ℝ := mietStepConst L B dBar c
  have hτ_pos : 0 < τ :=
    mietStepConst_pos hc ((norm_nonneg (F (x 0 (t 0)))).trans (hF_bdd _ hx0_safe))
      ((norm_nonneg (d 0)).trans (hd 0))
  have heven_step : ∀ k : ℕ, ((2 * k : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 1) - t (2 * k) := by
    intro k hk
    have hk_arc := harc.1 (2 * k) hk
    exact mietStepConst_le_sub hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1 (fun s _ ↦ hd s)
      (hsafe_Icc (2 * k) hk) (hinv_epoch (2 * k) hk.le).2 (htraj.2.1 k hk).nonpos hF_bdd hΞ_lip
  have htwo_step : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 2) - t (2 * k) := by
    intro k hk
    have hk_even : ((2 * k : ℕ) : ℕ∞) < N :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (2 * k))) hk.le
    have h1 : τ ≤ t (2 * k + 1) - t (2 * k) := heven_step k hk_even
    have h2 : t (2 * k + 1) ≤ t (2 * k + 2) := (htraj.2.2.1 k hk).le
    linarith
  refine ⟨⟨τ, hτ_pos, heven_step, htwo_step, ?_⟩, hsafe_Icc, hsafe_ray⟩
  intro htop
  have hstep2 : ∀ k : ℕ, τ ≤ t (2 * (k + 1)) - t (2 * k) := by
    intro k
    have hk : ((2 * k + 1 : ℕ) : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top (2 * k + 1)
    simpa [Nat.mul_add] using htwo_step k hk
  have ht2_top : Tendsto (fun k : ℕ ↦ t (2 * k)) atTop atTop :=
    tendsto_atTop_of_step_ge hτ_pos hstep2
  have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i ↦
    (harc.1 i (by rw [htop]; exact WithTop.coe_lt_top i)).1
  have ht_half : ∀ i : ℕ, t (2 * (i / 2)) ≤ t i := fun i ↦
    harc.monotone (Nat.mul_div_le i 2) (by rw [htop]; exact le_top)
  have hdiv_top : Tendsto (fun i : ℕ ↦ i / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun i hi ↦ (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)⟩
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_half (ht2_top.comp hdiv_top)
  refine ⟨ht_top, fun s hs ↦ ?_⟩
  obtain ⟨i, hi_mem⟩ := exists_Icc_mem_of_tendsto ht_mono ht_top hs
  exact ⟨i, hi_mem, hsafe_Icc i (by rw [htop]; exact WithTop.coe_lt_top i) s hi_mem⟩

/-- **Proposition 2 (Event-Triggered Impulsive Safety Maneuvers — Pre-Jump Initial State)**:
From an arbitrary pre-jump state `x 0 (t 0) ∈ Dynamics.safeSet h` (without assuming
`c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))` at `t 0`), all post-jump even steps `k ≥ 1` satisfy
`τ ≤ t (2 * k + 1) - t (2 * k)` and `τ ≤ t (2 * k + 2) - t (2 * k)`, `t i → ∞` when `N = ⊤`,
and `x i s ∈ Dynamics.safeSet h` for all `t ≥ t 0`. -/
theorem impulsiveSafetyManeuver_safety_and_nonZeno_of_preJump
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsSafetyManeuverTrajectory F G K h dBar α τp d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h) :
    (∃ τ > 0,
      (∀ k : ℕ, 1 ≤ k → ((2 * k : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 1) - t (2 * k)) ∧
      (∀ k : ℕ, 1 ≤ k → ((2 * k + 1 : ℕ) : ℕ∞) < N → τ ≤ t (2 * k + 2) - t (2 * k)) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) := by
  have harc := htraj.1
  have htail := htraj.2.2.2
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨⟨1, zero_lt_one, fun _ _ hk ↦ (not_lt_zero hk).elim,
      fun _ _ hk ↦ (not_lt_zero hk).elim, fun htop ↦ by simp at htop⟩,
      fun _ hi ↦ (not_lt_zero hi).elim, fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := Nat.cast_eq_zero.mp hn.symm
    have hn_arc := harc.2 0 rfl
    exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hn_arc.1
      hx0_safe hn_arc.2 (fun s _ ↦ hd s) (htail 0 rfl)
  · have h0_lt : (0 : ℕ∞) < N := pos_iff_ne_zero.mpr hN0
    have h0_arc := harc.1 0 h0_lt
    have hsafe0 : ∀ s ∈ Icc (t 0) (t 1), x 0 s ∈ Dynamics.safeSet h :=
      mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα h0_arc.2.1 hx0_safe
        h0_arc.2.2.1 (fun s _ ↦ hd s)
        (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj h0_lt hs)
    have hpre1_safe : x 0 (t 1) ∈ Dynamics.safeSet h := hsafe0 (t 1) (right_mem_Icc.mpr h0_arc.1)
    have hx1_safe : x 1 (t 1) ∈ Dynamics.safeSet h := by
      rw [h0_arc.2.2.2]
      exact hsafeCtrl.jump_safe hpre1_safe
    have hx1_buf : c ≤ greedyTriggerFn F h dBar α (x 1 (t 1)) := by
      rw [h0_arc.2.2.2]
      exact hsafeCtrl.jump_buffered hpre1_safe
    have hinv_tail : ∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ N →
        x (m + 1) (t (m + 1)) ∈ Dynamics.safeSet h ∧
          c ≤ greedyTriggerFn F h dBar α (x (m + 1) (t (m + 1))) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨hx1_safe, hx1_buf⟩
      | succ p ih =>
        intro hp_succ
        have hp_lt : ((p + 1 : ℕ) : ℕ∞) < N :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (p + 1))) hp_succ
        obtain ⟨hxp_safe, _⟩ := ih hp_lt.le
        have hp_arc := harc.1 (p + 1) hp_lt
        have hp_safe_Icc : ∀ s ∈ Icc (t (p + 1)) (t (p + 2)),
            x (p + 1) s ∈ Dynamics.safeSet h :=
          mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hp_arc.2.1
            hxp_safe hp_arc.2.2.1 (fun s _ ↦ hd s)
            (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hp_lt hs)
        have hpre_safe : x (p + 1) (t (p + 2)) ∈ Dynamics.safeSet h :=
          hp_safe_Icc (t (p + 2)) (right_mem_Icc.mpr hp_arc.1)
        rw [hp_arc.2.2.2]
        exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
    have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
        x i s ∈ Dynamics.safeSet h := by
      intro i hi
      cases i with
      | zero => exact hsafe0
      | succ m =>
        have hm_arc := harc.1 (m + 1) hi
        exact mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hm_arc.2.1
          (hinv_tail m hi.le).1 hm_arc.2.2.1 (fun s _ ↦ hd s)
          (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hi hs)
    have hsafe_ray : ∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h := by
      intro n hn
      cases n with
      | zero => exact absurd hn hN0
      | succ m =>
        subst hn
        have hm_arc := harc.2 (m + 1) rfl
        exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hm_arc.1
          (hinv_tail m le_rfl).1 hm_arc.2 (fun s _ ↦ hd s) (htail (m + 1) rfl)
    let τ : ℝ := mietStepConst L B dBar c
    have hτ_pos : 0 < τ :=
      mietStepConst_pos hc ((norm_nonneg (F (x 1 (t 1)))).trans (hF_bdd _ hx1_safe))
        ((norm_nonneg (d 0)).trans (hd 0))
    have heven_step : ∀ k : ℕ, 1 ≤ k → ((2 * k : ℕ) : ℕ∞) < N →
        τ ≤ t (2 * k + 1) - t (2 * k) := by
      intro k hk1 hkN
      have hpos_idx : 0 < 2 * k := by omega
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hpos_idx
      have hm_lt : ((m + 1 : ℕ) : ℕ∞) < N := by rw [← hm_eq]; exact hkN
      have hbuf_2k : c ≤ greedyTriggerFn F h dBar α (x (2 * k) (t (2 * k))) := by
        have hb := (hinv_tail m hm_lt.le).2
        rwa [← hm_eq] at hb
      have hk_arc := harc.1 (2 * k) hkN
      exact mietStepConst_le_sub hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1 (fun s _ ↦ hd s)
        (hsafe_Icc (2 * k) hkN) hbuf_2k (htraj.2.1 k hkN).nonpos hF_bdd hΞ_lip
    have htwo_step : ∀ k : ℕ, 1 ≤ k → ((2 * k + 1 : ℕ) : ℕ∞) < N →
        τ ≤ t (2 * k + 2) - t (2 * k) := by
      intro k hk1 hkN
      have hk_even : ((2 * k : ℕ) : ℕ∞) < N :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (2 * k))) hkN.le
      have h1 : τ ≤ t (2 * k + 1) - t (2 * k) := heven_step k hk1 hk_even
      have h2 : t (2 * k + 1) ≤ t (2 * k + 2) := (htraj.2.2.1 k hkN).le
      linarith
    refine ⟨⟨τ, hτ_pos, heven_step, htwo_step, ?_⟩, hsafe_Icc, hsafe_ray⟩
    intro htop
    have hstep2 : ∀ m : ℕ, τ ≤ t (2 * (m + 1) + 2) - t (2 * (m + 1)) := by
      intro m
      have hm : ((2 * (m + 1) + 1 : ℕ) : ℕ∞) < N := by
        rw [htop]
        exact WithTop.coe_lt_top (2 * (m + 1) + 1)
      exact htwo_step (m + 1) (Nat.le_add_left 1 m) hm
    have ht2_shift : Tendsto (fun m : ℕ ↦ t (2 * (m + 1))) atTop atTop :=
      tendsto_atTop_of_step_ge hτ_pos hstep2
    have ht2_top : Tendsto (fun k : ℕ ↦ t (2 * k)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mp ht2_shift
    have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i ↦
      (harc.1 i (by rw [htop]; exact WithTop.coe_lt_top i)).1
    have ht_half : ∀ i : ℕ, t (2 * (i / 2)) ≤ t i := fun i ↦
      harc.monotone (Nat.mul_div_le i 2) (by rw [htop]; exact le_top)
    have hdiv_top : Tendsto (fun i : ℕ ↦ i / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b, fun i hi ↦ (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)⟩
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_mono ht_half (ht2_top.comp hdiv_top)
    refine ⟨ht_top, fun s hs ↦ ?_⟩
    obtain ⟨i, hi_mem⟩ := exists_Icc_mem_of_tendsto ht_mono ht_top hs
    exact ⟨i, hi_mem, hsafe_Icc i (by rw [htop]; exact WithTop.coe_lt_top i) s hi_mem⟩

/-- When the predicted inter-event time satisfies `τMin ≤ τp r` (`0 < τMin`) for all `r ≥ 0`,
every single inter-event interval `t (i + 1) - t i` along a safety maneuver trajectory admits the
uniform positive lower bound `min τ τMin > 0`. -/
theorem impulsiveSafetyManeuver_singleStep_miet
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α τp : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {c B τMin : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c) (hτMin : 0 < τMin)
    (hτp_ge : ∀ r ≥ 0, τMin ≤ τp r)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsSafetyManeuverTrajectory F G K h dBar α τp d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h)
    (hx0_buf : c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))) :
    ∃ τStep > 0, ∀ i : ℕ, (i : ℕ∞) < N → τStep ≤ t (i + 1) - t i := by
  have harc := htraj.1
  have hinv_epoch : ∀ i : ℕ, (i : ℕ∞) ≤ N →
      x i (t i) ∈ Dynamics.safeSet h ∧
        c ≤ greedyTriggerFn F h dBar α (x i (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨hx0_safe, hx0_buf⟩
    | succ m ih =>
      intro hm_succ
      have hm_lt : (m : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hm_succ
      obtain ⟨hxm_safe, _⟩ := ih hm_lt.le
      have hm_arc := harc.1 m hm_lt
      have hm_safe_Icc : ∀ s ∈ Icc (t m) (t (m + 1)), x m s ∈ Dynamics.safeSet h :=
        mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hm_arc.2.1
          hxm_safe hm_arc.2.2.1 (fun s _ ↦ hd s)
          (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hm_lt hs)
      have hpre_safe : x m (t (m + 1)) ∈ Dynamics.safeSet h :=
        hm_safe_Icc (t (m + 1)) (right_mem_Icc.mpr hm_arc.1)
      rw [hm_arc.2.2.2]
      exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
  have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      x i s ∈ Dynamics.safeSet h := by
    intro i hi
    have hi_arc := harc.1 i hi
    exact mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hi_arc.2.1
      (hinv_epoch i hi.le).1 hi_arc.2.2.1 (fun s _ ↦ hd s)
      (fun s hs ↦ pos_greedyTriggerFn_of_isSafetyManeuverTrajectory htraj hi hs)
  let τ : ℝ := mietStepConst L B dBar c
  have hτ_pos : 0 < τ :=
    mietStepConst_pos hc ((norm_nonneg (F (x 0 (t 0)))).trans (hF_bdd _ hx0_safe))
      ((norm_nonneg (d 0)).trans (hd 0))
  refine ⟨min τ τMin, lt_min hτ_pos hτMin, fun i hi ↦ ?_⟩
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k] at hi ⊢
    have hk_arc := harc.1 (2 * k) hi
    exact (min_le_left _ _).trans
      (mietStepConst_le_sub hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1 (fun s _ ↦ hd s)
        (hsafe_Icc (2 * k) hi) (hinv_epoch (2 * k) hi.le).2 (htraj.2.1 k hi).nonpos
        hF_bdd hΞ_lip)
  · have hk_arc := harc.1 (2 * k + 1) hi
    have htrig2 := (htraj.2.2.1 k hi).1.2
    rcases htrig2 with hsafe_nonpos | ⟨hdwell, _⟩
    · exact (min_le_left _ _).trans
        (mietStepConst_le_sub hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1 (fun s _ ↦ hd s)
          (hsafe_Icc (2 * k + 1) hi) (hinv_epoch (2 * k + 1) hi.le).2 hsafe_nonpos
          hF_bdd hΞ_lip)
    · have hx_nonneg : 0 ≤ h (x (2 * k + 1) (t (2 * k + 1))) :=
        (Dynamics.mem_safeSet_iff h _).mp (hinv_epoch (2 * k + 1) hi.le).1
      have hτMin_le : τMin ≤ t (2 * k + 2) - t (2 * k + 1) := by
        linarith [hτp_ge _ hx_nonneg]
      exact (min_le_right _ _).trans hτMin_le

/-- **Remark 3 (Two-Step Inter-Event Time Comparison, `main.tex:435-440`)**:
when the second impulse occurs after
the dwell `t₁ + τp (h x₁) ≤ t₂` with predicted subsequent inter-event time
`τp (h x₁) ≤ τp (h x₂)`, the two-step average inter-event time
`((t₂ - t₁) + τp (h x₂)) / 2` is at least the baseline predicted inter-event time
`τp (h x₁)`. -/
theorem twoStepAvgInterEvent_ge
    {E : Type*} {τp : ℝ → ℝ} {h : E → ℝ} {t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hdwell : t₁ + τp (h x₁) ≤ t₂) (hτp : τp (h x₁) ≤ τp (h x₂)) :
    τp (h x₁) ≤ ((t₂ - t₁) + τp (h x₂)) / 2 := by
  linarith

/-- Strict two-step inter-event average improvement when the second impulse moves to a state with
strictly larger predicted inter-event time `τp (h x₁) < τp (h x₂)`. -/
theorem twoStepAvgInterEvent_strict_lt
    {E : Type*} {τp : ℝ → ℝ} {h : E → ℝ} {t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hdwell : t₁ + τp (h x₁) ≤ t₂) (hτp : τp (h x₁) < τp (h x₂)) :
    τp (h x₁) < ((t₂ - t₁) + τp (h x₂)) / 2 := by
  linarith

/-- Along an undisturbed flow `x'(s) = F (x s)` past the dwell threshold
`tDwell = t₁ + τp (h (x t₁))`, while `0 < maneuverTriggerFn F h τp (x s)` on `(tDwell, t₂)`, the
predicted two-step average inter-event time strictly improves from `tDwell` to `t₂`. -/
theorem predictedAvgInterEventTime_strict_gt_of_pos_maneuverTriggerFn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {τp : ℝ → ℝ} {t₁ t₂ : ℝ} {x : ℝ → E}
    (hdwell : t₁ + τp (h (x t₁)) < t₂)
    (hxCont : ContinuousOn x (Icc (t₁ + τp (h (x t₁))) t₂))
    (hxDeriv : ∀ s ∈ Ioo (t₁ + τp (h (x t₁))) t₂, HasDerivAt x (F (x s)) s)
    (hhDiff : ∀ s ∈ Icc (t₁ + τp (h (x t₁))) t₂, DifferentiableAt ℝ h (x s))
    (hτpDiff : ∀ s ∈ Icc (t₁ + τp (h (x t₁))) t₂, DifferentiableAt ℝ τp (h (x s)))
    (hpos : ∀ s ∈ Ioo (t₁ + τp (h (x t₁))) t₂, 0 < maneuverTriggerFn F h τp (x s)) :
    predictedAvgInterEventTime τp h t₁ x (t₁ + τp (h (x t₁))) <
      predictedAvgInterEventTime τp h t₁ x t₂ :=
  strictMonoOn_predictedAvgInterEventTime hxCont hxDeriv hhDiff hτpDiff hpos
    (left_mem_Icc.mpr hdwell.le) (right_mem_Icc.mpr hdwell.le) hdwell

end Proposition2AndRemark1

end Papers.arxiv_2304_08684
