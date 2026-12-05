module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.DMGameValue

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaslighter Dynamic Programming, Approximate Stackelberg Equilibria, and Cost Bounds

This module formalizes the gaslighter's backward dynamic programming value functions `W`
(`leaderContinuationW`, `leaderFeedbackW`, `leaderCausalW`), follower response sets and existence
of optimal responses (`responseSet`, `responseSet_nonempty`), approximate feedback Stackelberg
equilibria (`IsFeedbackEpsStackelberg`, `IsFeedbackPolicyEpsStackelberg`) and their dynamic
programming verification, and repaired versions of the stealthy cost lower bound (Theorem 5).

## Main declarations

* `Papers.arxiv_2304_01134.leaderContinuationW`,
  `Papers.arxiv_2304_01134.leaderFeedbackW`,
  `Papers.arxiv_2304_01134.leaderCausalW`:
  gaslighter dynamic programming value recursions (`\eqref{eq:DP eq gaslighter}`).
* `Papers.arxiv_2304_01134.leaderCausalW_zero_eq_gaslighterCost`,
  `Papers.arxiv_2304_01134.leaderContinuationW_zero_eq_gaslighterCost`,
  `Papers.arxiv_2304_01134.leaderFeedbackW_zero_eq_gaslighterCost`:
  exact recovery of `gaslighterCost + gammaNorm` from the `k = 0` value functions.
* `Papers.arxiv_2304_01134.responseSet`, `Papers.arxiv_2304_01134.responseSet_nonempty`,
  `Papers.arxiv_2304_01134.IsFeedbackEpsStackelberg`,
  `Papers.arxiv_2304_01134.IsFeedbackPolicyEpsStackelberg`:
  follower reaction sets (`\eqref{eq:reaction set}`), nonemptiness over compact control sets,
  and approximate feedback Stackelberg equilibrium conditions (`\eqref{eq:condition epsilon
  Stackelberg leader}`).
* `Papers.arxiv_2304_01134.withGaslighterTerminal`,
  `Papers.arxiv_2304_01134.gaslighterInfoCost`,
  `Papers.arxiv_2304_01134.gaslighterCost_ge_of_unchanged_control`,
  `Papers.arxiv_2304_01134.gaslighterCost_ge_trivial_of_design_ge`,
  `Papers.arxiv_2304_01134.gaslighterInfoCost_ge_of_ess`:
  sharp repaired forms of the stealthy gaslighter cost lower bound (`\eqref{eq:estimation
  stackelberg cost}`).

## Source correspondence

* Section IV-B in `gaslighting.tex`, equations
  `\eqref{eq:DP eq gaslighter}`, `\eqref{eq:condition epsilon Stackelberg leader}`,
  `\eqref{eq:reaction set}`, and Theorems `\ref{thm:stackelberg}`, `\ref{thm:estimation}`.

## Formalization Notes

* Theorem `\ref{thm:estimation}` (`\eqref{eq:estimation stackelberg cost}`): the original
  inequality requires either an explicit lower bound on the design cost sum `\sum H(\phi^\circ_i)`
  and unchanged control `u^\circ = u` (or the information-state cost objective
  `gaslighterInfoCost`), as demonstrated by counterexamples in `WitnessesAndErrata.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Gaslighter dynamic programming value functions `W` -/

/-- Backward dynamic programming value function `W(x_k, \phi^\circ_k, u^\circ_k, k)` for
the gaslighter under stage-action sequence `uo`. -/
def leaderContinuationW {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hk : k < K then
    H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w *
      leaderContinuationW sys Γ H φo uo (k + 1) (sys.b x (uo ⟨k, hk⟩) + w)
  else
    Real.exp (sys.μ * Γ x)
termination_by K - k

lemma leaderContinuationW_of_ge {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : K ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) :
    leaderContinuationW sys Γ H φo uo k x = Real.exp (sys.μ * Γ x) := by
  rw [leaderContinuationW]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma leaderContinuationW_K {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leaderContinuationW sys Γ H φo uo K x = Real.exp (sys.μ * Γ x) :=
  leaderContinuationW_of_ge sys Γ H φo uo le_rfl x

lemma leaderContinuationW_step {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k < K)
    (x : EuclideanSpace ℝ (Fin n)) :
    leaderContinuationW sys Γ H φo uo k x =
      H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w *
        leaderContinuationW sys Γ H φo uo (k + 1) (sys.b x (uo ⟨k, hk⟩) + w) := by
  rw [leaderContinuationW]; split_ifs; rfl

/-- Backward dynamic programming value function for the gaslighter along an information-state
feedback policy `π`. -/
def leaderFeedbackW {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if hk : k < K then
    H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
      leaderFeedbackW sys Γ H φo π (k + 1) (sys.b x (π ⟨k, hk⟩ σ) + w)
        (gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ σ) y σ)
  else
    Real.exp (sys.μ * Γ x)
termination_by K - k

lemma leaderFeedbackW_of_ge {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) {k : ℕ} (hk : K ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leaderFeedbackW sys Γ H φo π k x σ = Real.exp (sys.μ * Γ x) := by
  rw [leaderFeedbackW]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma leaderFeedbackW_K {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K)
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leaderFeedbackW sys Γ H φo π K x σ = Real.exp (sys.μ * Γ x) :=
  leaderFeedbackW_of_ge sys Γ H φo π le_rfl x σ

lemma leaderFeedbackW_step {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) {k : ℕ} (hk : k < K)
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leaderFeedbackW sys Γ H φo π k x σ =
      H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
        leaderFeedbackW sys Γ H φo π (k + 1) (sys.b x (π ⟨k, hk⟩ σ) + w)
          (gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ σ) y σ) := by
  rw [leaderFeedbackW]; split_ifs; rfl

/-- Backward dynamic programming value function for the gaslighter under an arbitrary causal
control `u : CausalControl m K`. -/
def leaderCausalW {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u : CausalControl m K) (k : ℕ) (hist : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hk : k < K then
    H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
      leaderCausalW sys Γ H φo u (k + 1) (Fin.snoc hist y)
        (sys.b x (u ⟨k, hk⟩ hist) + w)
  else
    Real.exp (sys.μ * Γ x)
termination_by K - k

lemma leaderCausalW_of_ge {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u : CausalControl m K) {k : ℕ} (hk : K ≤ k)
    (hist : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    leaderCausalW sys Γ H φo u k hist x = Real.exp (sys.μ * Γ x) := by
  rw [leaderCausalW]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma leaderCausalW_K {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u : CausalControl m K)
    (hist : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    leaderCausalW sys Γ H φo u K hist x = Real.exp (sys.μ * Γ x) :=
  leaderCausalW_of_ge sys Γ H φo u le_rfl hist x

lemma leaderCausalW_step {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u : CausalControl m K) {k : ℕ} (hk : k < K)
    (hist : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    leaderCausalW sys Γ H φo u k hist x =
      H (φo ⟨k, hk⟩) + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
        leaderCausalW sys Γ H φo u (k + 1) (Fin.snoc hist y)
          (sys.b x (u ⟨k, hk⟩ hist) + w) := by
  rw [leaderCausalW]; split_ifs; rfl

lemma integral_phi_shift_eq_one {n m K : ℕ} {sys : ControlSystem n m K}
    (hsys : IsControlSystem sys) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : ℝ, sys.φ (y - sys.h x) = 1 := by
  simpa [sub_eq_add_neg] using
    (integral_add_right_eq_self sys.φ (-sys.h x)).trans hsys.2.2.2.1.integral_eq_one

private lemma integrable_phi_shift {n m K : ℕ} {sys : ControlSystem n m K}
    (hsys : IsControlSystem sys) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : ℝ ↦ sys.φ (y - sys.h x)) volume := by
  simpa [sub_eq_add_neg] using Integrable.comp_add_right hsys.2.2.2.1.integrable (-sys.h x)

private lemma integrable_phi_shift_mul_le {n m K : ℕ} {sys : ControlSystem n m K}
    (hsys : IsControlSystem sys) (x : EuclideanSpace ℝ (Fin n)) {eΓ : ℝ} (heΓ : 0 ≤ eΓ)
    {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ eΓ) :
    Integrable (fun y : ℝ ↦ sys.φ (y - sys.h x) * g y) volume :=
  ((integrable_phi_shift hsys x).const_mul eΓ).mono
    ((hsys.2.2.2.1.measurable.comp (measurable_id.sub_const _)).mul hm).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      have hxy := hg y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _),
        abs_of_nonneg hxy.1, Real.norm_of_nonneg (mul_nonneg heΓ (hsys.2.2.2.1.nonneg _)),
        mul_comm eΓ]
      exact mul_le_mul_of_nonneg_left hxy.2 (hsys.2.2.2.1.nonneg _))

private lemma leaderCausalW_zero_meas_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ) {eΓ : ℝ}
    (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ) (hu : ∀ k, Measurable (u k)) :
    ∀ (d k : ℕ), K - k ≤ d →
      Measurable (fun p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        leaderCausalW sys Γ (fun _ ↦ 0) φo u k p.1 p.2) ∧
      ∀ hist x, 0 ≤ leaderCausalW sys Γ (fun _ ↦ 0) φo u k hist x ∧
        leaderCausalW sys Γ (fun _ ↦ 0) φo u k hist x ≤ eΓ
  | 0, k, hd => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    simp_rw [leaderCausalW_of_ge sys Γ _ φo u hk]
    exact ⟨(measurable_const.mul (hΓ_m.comp measurable_snd)).exp,
      fun _ x ↦ ⟨(Real.exp_pos _).le, hΓ_bd x⟩⟩
  | d + 1, k, hd => by
    by_cases hk : k < K
    · have ih := leaderCausalW_zero_meas_bound sys Γ φo u hsys hΓ_m hΓ_bd hu d (k + 1) (by omega)
      simp_rw [leaderCausalW_step sys Γ _ φo u hk, zero_add]
      have hm_y : Measurable (fun q : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) × ℝ ↦
          sys.φ (q.2 - sys.h q.1.2.1) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc q.1.1 q.2)
              (sys.b q.1.2.1 (u ⟨k, hk⟩ q.1.1) + q.1.2.2)) := by
        have hsn : Measurable (fun q : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1.1 q.2) :=
          measurable_snoc_comp (measurable_fst.comp measurable_fst) measurable_snd
        have hx1 : Measurable (fun q : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) × ℝ ↦
            sys.b q.1.2.1 (u ⟨k, hk⟩ q.1.1) + q.1.2.2) :=
          (hsys.2.2.2.2.2.1.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            ((hu ⟨k, hk⟩).comp (measurable_fst.comp measurable_fst)))).add
            (measurable_snd.comp (measurable_snd.comp measurable_fst))
        exact (hsys.2.2.2.1.measurable.comp (measurable_snd.sub
          (hsys.2.2.2.2.2.2.1.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))).mul
          (ih.1.comp (hsn.prodMk hx1))
      have hm_w : Measurable (fun p : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦
          sys.ψ p.2 * ∫ y, sys.φ (y - sys.h p.1.2) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc p.1.1 y)
              (sys.b p.1.2 (u ⟨k, hk⟩ p.1.1) + p.2)) := by
        have hm_int : Measurable (fun p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n) ↦
            ∫ y, sys.φ (y - sys.h p.2.1) *
              leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc p.1 y)
                (sys.b p.2.1 (u ⟨k, hk⟩ p.1) + p.2.2)) :=
          hm_y.stronglyMeasurable.integral_prod_right'.measurable
        refine (hsys.2.2.1.measurable.comp measurable_snd).mul ?_
        exact hm_int.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      refine ⟨hm_w.stronglyMeasurable.integral_prod_right'.measurable, fun hist x ↦ ?_⟩
      have hy_bd : ∀ w, 0 ≤ (∫ y, sys.φ (y - sys.h x) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
            (sys.b x (u ⟨k, hk⟩ hist) + w)) ∧
          (∫ y, sys.φ (y - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
              (sys.b x (u ⟨k, hk⟩ hist) + w)) ≤ eΓ := fun w ↦ by
        have hiy : Integrable (fun y : ℝ ↦ sys.φ (y - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
              (sys.b x (u ⟨k, hk⟩ hist) + w)) volume :=
          integrable_phi_shift_mul_le hsys x (le_trans (Real.exp_pos _).le (hΓ_bd 0))
            (ih.1.comp ((measurable_snoc_comp
              (measurable_const : Measurable fun _ : ℝ ↦ hist) measurable_id).prodMk
              measurable_const))
            fun y ↦ ih.2 (Fin.snoc hist y) (sys.b x (u ⟨k, hk⟩ hist) + w)
        refine ⟨integral_nonneg fun y ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) (ih.2 _ _).1, ?_⟩
        calc
          ∫ y, sys.φ (y - sys.h x) *
              leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
                (sys.b x (u ⟨k, hk⟩ hist) + w)
            ≤ ∫ y, sys.φ (y - sys.h x) * eΓ :=
              integral_mono hiy ((integrable_phi_shift hsys x).mul_const eΓ) fun y ↦
                mul_le_mul_of_nonneg_left (ih.2 _ _).2 (hsys.2.2.2.1.nonneg _)
          _ = eΓ := by rw [integral_mul_const, integral_phi_shift_eq_one hsys x, one_mul]
      have hmw : Measurable (fun w ↦ sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
            (sys.b x (u ⟨k, hk⟩ hist) + w)) :=
        hm_w.comp ((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) ↦
          (hist, x)).prodMk measurable_id)
      have hiw : Integrable (fun w ↦ sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
            (sys.b x (u ⟨k, hk⟩ hist) + w)) volume :=
        (hsys.2.2.1.integrable.const_mul eΓ).mono hmw.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.1.nonneg w),
              abs_of_nonneg (hy_bd w).1,
              Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
                (hsys.2.2.1.nonneg w)), mul_comm eΓ]
            exact mul_le_mul_of_nonneg_left (hy_bd w).2 (hsys.2.2.1.nonneg w))
      refine ⟨integral_nonneg fun w ↦ mul_nonneg (hsys.2.2.1.nonneg w) (hy_bd w).1, ?_⟩
      calc
        ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
              (sys.b x (u ⟨k, hk⟩ hist) + w)
          ≤ ∫ w, sys.ψ w * eΓ :=
            integral_mono hiw (hsys.2.2.1.integrable.mul_const eΓ) fun w ↦
              mul_le_mul_of_nonneg_left (hy_bd w).2 (hsys.2.2.1.nonneg w)
        _ = eΓ := by rw [integral_mul_const, hsys.2.2.1.integral_eq_one, one_mul]
    · exact leaderCausalW_zero_meas_bound sys Γ φo u hsys hΓ_m hΓ_bd hu 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk)))

private lemma leaderCausalW_eq_sum_add_zero {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hΓ_m : Measurable Γ) {eΓ : ℝ} (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hu : ∀ k, Measurable (u k)) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ hist x,
      leaderCausalW sys Γ H φo u k hist x =
        (∑ j : Fin K, if k ≤ j.1 then H (φo j) else 0) +
          leaderCausalW sys Γ (fun _ ↦ 0) φo u k hist x
  | 0, k, hd, hist, x => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [leaderCausalW_of_ge sys Γ H φo u hk, leaderCausalW_of_ge sys Γ _ φo u hk]
    have h0 : (∑ j : Fin K, if k ≤ j.1 then H (φo j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · exact absurd h (by omega)
        · rfl
    rw [h0, zero_add]
  | d + 1, k, hd, hist, x => by
    by_cases hk : k < K
    · have ih := leaderCausalW_eq_sum_add_zero sys Γ H φo u hsys hΓ_m hΓ_bd hu d (k + 1) (by omega)
      have hmb := leaderCausalW_zero_meas_bound sys Γ φo u hsys hΓ_m hΓ_bd hu
        (K - (k + 1)) (k + 1) le_rfl
      let c : ℝ := ∑ j : Fin K, if k + 1 ≤ j.1 then H (φo j) else 0
      rw [leaderCausalW_step sys Γ H φo u hk, leaderCausalW_step sys Γ _ φo u hk, zero_add]
      have hy_eq : ∀ w,
          (∫ y, sys.φ (y - sys.h x) *
            leaderCausalW sys Γ H φo u (k + 1) (Fin.snoc hist y) (sys.b x (u ⟨k, hk⟩ hist) + w)) =
          c + ∫ y, sys.φ (y - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
              (sys.b x (u ⟨k, hk⟩ hist) + w) := fun w ↦ by
        have hiy : Integrable (fun y : ℝ ↦ sys.φ (y - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
              (sys.b x (u ⟨k, hk⟩ hist) + w)) volume :=
          integrable_phi_shift_mul_le hsys x (le_trans (Real.exp_pos _).le (hΓ_bd 0))
            (hmb.1.comp ((measurable_snoc_comp
              (measurable_const : Measurable fun _ : ℝ ↦ hist) measurable_id).prodMk
              measurable_const))
            fun y ↦ hmb.2 (Fin.snoc hist y) (sys.b x (u ⟨k, hk⟩ hist) + w)
        simp_rw [ih, mul_add]
        rw [integral_add ((integrable_phi_shift hsys x).mul_const c) hiy, integral_mul_const,
          integral_phi_shift_eq_one hsys x, one_mul]
      simp_rw [hy_eq, mul_add]
      have hmw : Measurable (fun w ↦ sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
            (sys.b x (u ⟨k, hk⟩ hist) + w)) := by
        have hm_j : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ sys.φ (q.2 - sys.h x) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist q.2)
              (sys.b x (u ⟨k, hk⟩ hist) + q.1)) :=
          (hsys.2.2.2.1.measurable.comp (measurable_snd.sub_const _)).mul
            (hmb.1.comp ((measurable_snoc_comp
              (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ hist)
              measurable_snd).prodMk (measurable_const.add measurable_fst)))
        exact hsys.2.2.1.measurable.mul hm_j.stronglyMeasurable.integral_prod_right'.measurable
      have hiw : Integrable (fun w ↦ sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
            (sys.b x (u ⟨k, hk⟩ hist) + w)) volume :=
        (hsys.2.2.1.integrable.const_mul eΓ).mono hmw.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            have hiy : Integrable (fun y : ℝ ↦ sys.φ (y - sys.h x) *
                leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
                  (sys.b x (u ⟨k, hk⟩ hist) + w)) volume :=
              integrable_phi_shift_mul_le hsys x (le_trans (Real.exp_pos _).le (hΓ_bd 0))
                (hmb.1.comp ((measurable_snoc_comp
                  (measurable_const : Measurable fun _ : ℝ ↦ hist) measurable_id).prodMk
                  measurable_const))
                fun y ↦ hmb.2 (Fin.snoc hist y) (sys.b x (u ⟨k, hk⟩ hist) + w)
            have hbd_y : 0 ≤ (∫ y, sys.φ (y - sys.h x) *
                leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
                  (sys.b x (u ⟨k, hk⟩ hist) + w)) ∧
                (∫ y, sys.φ (y - sys.h x) *
                  leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
                    (sys.b x (u ⟨k, hk⟩ hist) + w)) ≤ eΓ :=
              ⟨integral_nonneg fun y ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) (hmb.2 _ _).1,
                calc
                  ∫ y, sys.φ (y - sys.h x) *
                      leaderCausalW sys Γ (fun _ ↦ 0) φo u (k + 1) (Fin.snoc hist y)
                        (sys.b x (u ⟨k, hk⟩ hist) + w)
                    ≤ ∫ y, sys.φ (y - sys.h x) * eΓ :=
                      integral_mono hiy ((integrable_phi_shift hsys x).mul_const eΓ) fun y ↦
                        mul_le_mul_of_nonneg_left (hmb.2 _ _).2 (hsys.2.2.2.1.nonneg _)
                  _ = eΓ := by rw [integral_mul_const, integral_phi_shift_eq_one hsys x, one_mul]⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.1.nonneg w),
              abs_of_nonneg hbd_y.1,
              Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
                (hsys.2.2.1.nonneg w)), mul_comm eΓ]
            exact mul_le_mul_of_nonneg_left hbd_y.2 (hsys.2.2.1.nonneg w))
      rw [integral_add (hsys.2.2.1.integrable.mul_const c) hiw, integral_mul_const,
        hsys.2.2.1.integral_eq_one, one_mul]
      have hc_split : c = (if k + 1 ≤ k then H (φo ⟨k, hk⟩) else 0) +
          ∑ j ∈ Finset.univ.erase ⟨k, hk⟩, if k + 1 ≤ j.1 then H (φo j) else 0 := by
        dsimp only [c]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K))]
      have hk0 : (if k + 1 ≤ k then H (φo ⟨k, hk⟩) else 0) = 0 := by
        split_ifs with h
        · exact absurd h (by omega)
        · rfl
      have hsum_step : (∑ j : Fin K, if k ≤ j.1 then H (φo j) else 0) = H (φo ⟨k, hk⟩) + c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K)),
          hc_split, hk0, zero_add]
        simp only [le_rfl, ↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hkj : k + 1 ≤ j.1
        · simp [Nat.le_of_succ_le hkj, hkj]
        · have hk1 : ¬ k ≤ j.1 := by omega
          simp [hk1, hkj]
      rw [hsum_step]; ring
    · exact leaderCausalW_eq_sum_add_zero sys Γ H φo u hsys hΓ_m hΓ_bd hu 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hist x

private lemma leaderCausalW_tail {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort (K + 1)) (u : CausalControl m (K + 1)) (y₀ : ℝ) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ (hist : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      leaderCausalW sys Γ H φo u (k + 1) (Fin.cons y₀ hist) x =
        leaderCausalW (tailSystem sys) Γ H (Fin.tail φo) (tailControl u y₀) k hist x
  | 0, k, hd, hist, x => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [leaderCausalW_of_ge sys Γ H φo u (Nat.succ_le_succ hk),
      leaderCausalW_of_ge (tailSystem sys) Γ H _ _ hk, tailSystem_μ]
  | d + 1, k, hd, hist, x => by
    by_cases hk : k < K
    · rw [leaderCausalW_step sys Γ H φo u (Nat.succ_lt_succ hk),
        leaderCausalW_step (tailSystem sys) Γ H _ _ hk, tailSystem_ψ, tailSystem_φ, tailSystem_h,
        tailSystem_b]
      have h_ih : ∀ w y, leaderCausalW sys Γ H φo u (k + 1 + 1)
          (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons y₀ hist) y)
          (sys.b x (u ⟨k + 1, Nat.succ_lt_succ hk⟩ (Fin.cons y₀ hist)) + w) =
          leaderCausalW (tailSystem sys) Γ H (Fin.tail φo) (tailControl u y₀) (k + 1)
            (Fin.snoc (α := fun _ ↦ ℝ) hist y)
            (sys.b x (tailControl u y₀ ⟨k, hk⟩ hist) + w) := fun w y ↦ by
        rw [snoc_cons_eq]
        exact leaderCausalW_tail sys Γ H φo u y₀ d (k + 1) (by omega) _ _
      congr 1; simp_rw [h_ih]
    · exact leaderCausalW_tail sys Γ H φo u y₀ 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hist x

private lemma stateTraj_cons {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (x₀ w₀ : EuclideanSpace ℝ (Fin n))
    (w' : Fin K → EuclideanSpace ℝ (Fin n)) (y₀ : ℝ) (y' : Fin K → ℝ) :
    ∀ k : Fin (K + 1),
      stateTraj sys u (x₀, Fin.cons w₀ w', Fin.cons y₀ y') k.succ =
        stateTraj (tailSystem sys) (tailControl u y₀)
          (sys.b x₀ (u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0) + w₀, w', y') k :=
  Fin.induction
    (by
      rw [stateTraj_succ, Fin.castSucc_zero, stateTraj_zero, stateTraj_zero]
      have hpre : obsPrefix (Fin.cons y₀ y') 0 = Fin.elim0 := by ext i; exact Fin.elim0 i
      simp [hpre])
    fun k ih ↦ by
      rw [stateTraj_succ, stateTraj_succ]
      simp only [Fin.cons_succ]
      change sys.b (stateTraj sys u (x₀, Fin.cons w₀ w', Fin.cons y₀ y') k.castSucc.succ)
          (u k.succ (obsPrefix (Fin.cons y₀ y') k.succ)) + w' k =
        (tailSystem sys).b
          (stateTraj (tailSystem sys) (tailControl u y₀)
            (sys.b x₀ (u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0) + w₀, w', y') k.castSucc)
          (tailControl u y₀ k (obsPrefix y' k)) + w' k
      rw [ih, obsPrefix_cons, tailControl_apply, tailSystem_b]

private lemma radonNikodymFactor_cons {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (x₀ w₀ : EuclideanSpace ℝ (Fin n))
    (w' : Fin K → EuclideanSpace ℝ (Fin n)) (y₀ : ℝ) (y' : Fin K → ℝ) :
    radonNikodymFactor sys u (x₀, Fin.cons w₀ w', Fin.cons y₀ y') (K + 1) =
      likelihoodRatio sys.φ sys.h x₀ y₀ *
        radonNikodymFactor (tailSystem sys) (tailControl u y₀)
          (sys.b x₀ (u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0) + w₀, w', y') K := by
  simp only [radonNikodymFactor_def, Fin.isLt, ↓reduceIte]
  rw [Fin.prod_univ_succ]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change likelihoodRatio sys.φ sys.h
      (stateTraj sys u (x₀, Fin.cons w₀ w', Fin.cons y₀ y') i.castSucc.succ)
      (Fin.cons (α := fun _ ↦ ℝ) y₀ y' i.succ) =
    likelihoodRatio sys.φ sys.h
      (stateTraj (tailSystem sys) (tailControl u y₀)
        (sys.b x₀ (u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0) + w₀, w', y') i.castSucc) (y' i)
  rw [stateTraj_cons, Fin.cons_succ]

private lemma lintegral_pi_cons_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K : ℕ} (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : (Fin (K + 1) → α) → (Fin (K + 1) → β) → ℝ≥0∞}
    (hf : Measurable (fun q : (Fin (K + 1) → α) × (Fin (K + 1) → β) ↦ f q.1 q.2)) :
    ∫⁻ q : (Fin (K + 1) → α) × (Fin (K + 1) → β), f q.1 q.2
        ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) =
      ∫⁻ w₀ : α, ∫⁻ y₀ : β, ∫⁻ q' : (Fin K → α) × (Fin K → β),
        f (Fin.cons w₀ q'.1) (Fin.cons y₀ q'.2)
        ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) ∂ν ∂μ := by
  let ew := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ α) 0).symm
  let ey := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ β) 0).symm
  have hmp_w : MeasurePreserving ew (μ.prod (Measure.pi fun _ ↦ μ)) (Measure.pi fun _ ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ μ) 0).symm
  have hmp_y : MeasurePreserving ey (ν.prod (Measure.pi fun _ ↦ ν)) (Measure.pi fun _ ↦ ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ ν) 0).symm
  have hew_cons : ∀ p : α × (Fin K → α), ew p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; simp [ew, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero']
  have hey_cons : ∀ p : β × (Fin K → β), ey p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; simp [ey, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero']
  rw [lintegral_prod _ hf.aemeasurable, ← hmp_w.lintegral_comp_emb ew.measurableEmbedding]
  have hm_w0_w' : Measurable (fun p : α × (Fin K → α) ↦
      ∫⁻ y, f (ew p) y ∂(Measure.pi fun _ ↦ ν)) :=
    (hf.comp ((ew.measurable.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  rw [lintegral_prod _ hm_w0_w'.aemeasurable]
  refine lintegral_congr fun w₀ ↦ ?_
  have h_y : ∀ w', ∫⁻ y, f (ew (w₀, w')) y ∂(Measure.pi fun _ ↦ ν) =
      ∫⁻ y₀ : β, ∫⁻ y' : Fin K → β, f (ew (w₀, w')) (ey (y₀, y'))
        ∂(Measure.pi fun _ ↦ ν) ∂ν := fun w' ↦ by
    rw [← hmp_y.lintegral_comp_emb ey.measurableEmbedding]
    exact lintegral_prod _ (hf.comp (measurable_const.prodMk ey.measurable)).aemeasurable
  simp_rw [h_y]
  have hm_wy' : Measurable (fun p : (Fin K → α) × β ↦
      ∫⁻ y' : Fin K → β, f (ew (w₀, p.1)) (ey (p.2, y')) ∂(Measure.pi fun _ ↦ ν)) :=
    (hf.comp ((ew.measurable.comp (measurable_const.prodMk
      (measurable_fst.comp measurable_fst))).prodMk
      (ey.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_wy'.aemeasurable]
  refine lintegral_congr fun y₀ ↦ ?_
  have hm_q' : Measurable (fun q' : (Fin K → α) × (Fin K → β) ↦
      f (ew (w₀, q'.1)) (ey (y₀, q'.2))) :=
    hf.comp ((ew.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (ey.measurable.comp (measurable_const.prodMk measurable_snd)))
  rw [← lintegral_prod _ hm_q'.aemeasurable]
  refine lintegral_congr fun q' ↦ ?_
  rw [hew_cons, hey_cons]

private lemma lintegral_leaderCausalW_aux :
    ∀ {n m K : ℕ} (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ)
      (φo : GaslightingEffort K) (u : CausalControl m K),
      IsControlSystem sys → Measurable Γ →
      (∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) →
      (∀ k, Measurable (u k)) → ∀ {eΓ : ℝ}, (∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ) →
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
      let ψM := Measure.pi fun _ : Fin K ↦ volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
      let φM := Measure.pi fun _ : Fin K ↦ volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
      ∫⁻ q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
          ENNReal.ofReal (radonNikodymFactor sys u (x₀, q.1, q.2) K *
            Real.exp (sys.μ * Γ (stateTraj sys u (x₀, q.1, q.2) (Fin.last K)))) ∂(ψM.prod φM) =
        ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀)
  | n, m, 0, sys, Γ, φo, u, hsys, _, _, _, _, _, x₀ => by
    have := hsys.2.2.1.isProbabilityMeasure_withDensity
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    simp [radonNikodymFactor_zero, stateTraj_zero, leaderCausalW_K, measure_univ]
  | n, m, K + 1, sys, Γ, φo, u, hsys, hΓ_m, hφ_abs, hu, eΓ, hΓ_bd, x₀ => by
    have := hsys.2.2.1.isProbabilityMeasure_withDensity
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    let ψ₁ := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
    let φ₁ := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
    let ψM' := Measure.pi (fun _ : Fin K ↦ ψ₁)
    let φM' := Measure.pi (fun _ : Fin K ↦ φ₁)
    let ψM := Measure.pi (fun _ : Fin (K + 1) ↦ ψ₁)
    let φM := Measure.pi (fun _ : Fin (K + 1) ↦ φ₁)
    let u₀ := u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0
    have hmb1 := leaderCausalW_zero_meas_bound sys Γ φo u hsys hΓ_m hΓ_bd hu K 1 le_rfl
    let F : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) → (Fin (K + 1) → ℝ) → ℝ≥0∞ :=
      fun w y ↦ ENNReal.ofReal (radonNikodymFactor sys u (x₀, w, y) (K + 1) *
        Real.exp (sys.μ * Γ (stateTraj sys u (x₀, w, y) (Fin.last (K + 1)))))
    have hm_F : Measurable (fun q : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) × (Fin (K + 1) → ℝ) ↦
        F q.1 q.2) := by
      have hm_rn := measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
        hsys.2.2.2.1.measurable hu (K + 1)
      have hm_st := measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu (Fin.last (K + 1))
      have hm_map : Measurable (fun q : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ×
          (Fin (K + 1) → ℝ) ↦ (x₀, q.1, q.2)) :=
        measurable_const.prodMk measurable_id
      exact ((hm_rn.comp hm_map).mul
        ((measurable_const.mul (hΓ_m.comp (hm_st.comp hm_map))).exp)).ennreal_ofReal
    change (∫⁻ q : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) × (Fin (K + 1) → ℝ),
        F q.1 q.2 ∂(ψM.prod φM)) =
      ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀)
    have h_ih : ∀ w₀ y₀,
        ∫⁻ q' : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
          ENNReal.ofReal (radonNikodymFactor (tailSystem sys) (tailControl u y₀)
              (sys.b x₀ u₀ + w₀, q'.1, q'.2) K *
            Real.exp (sys.μ * Γ (stateTraj (tailSystem sys) (tailControl u y₀)
              (sys.b x₀ u₀ + w₀, q'.1, q'.2) (Fin.last K)))) ∂(ψM'.prod φM') =
        ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
          (sys.b x₀ u₀ + w₀)) := fun w₀ y₀ ↦ by
      have hi := lintegral_leaderCausalW_aux (tailSystem sys) Γ (Fin.tail φo) (tailControl u y₀)
        (isControlSystem_tail hsys) hΓ_m hφ_abs
        (fun j ↦ by
          change Measurable fun hist : Fin j → ℝ ↦ u j.succ (Fin.cons y₀ hist)
          exact (hu j.succ).comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
            (fun a ↦ measurable_pi_apply a) i))
        hΓ_bd (sys.b x₀ u₀ + w₀)
      simpa only [tailSystem_ψ, tailSystem_φ, tailSystem_μ,
        ← leaderCausalW_tail sys Γ (fun _ ↦ 0) φo u y₀ K 0 le_rfl Fin.elim0] using hi
    rw [lintegral_pi_cons_swap ψ₁ φ₁ hm_F]
    have h_reduce : ∀ w₀ y₀,
        (∫⁻ q' : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
          F (Fin.cons w₀ q'.1) (Fin.cons y₀ q'.2) ∂(ψM'.prod φM')) =
        ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
          ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
            (sys.b x₀ u₀ + w₀)) := fun w₀ y₀ ↦ by
      have hfac : ∀ q' : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
          F (Fin.cons w₀ q'.1) (Fin.cons y₀ q'.2) =
          ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
            ENNReal.ofReal (radonNikodymFactor (tailSystem sys) (tailControl u y₀)
                (sys.b x₀ u₀ + w₀, q'.1, q'.2) K *
              Real.exp (sys.μ * Γ (stateTraj (tailSystem sys) (tailControl u y₀)
                (sys.b x₀ u₀ + w₀, q'.1, q'.2) (Fin.last K)))) := fun q' ↦ by
        simp only [F]; rw [radonNikodymFactor_cons,
          show (Fin.last (K + 1) : Fin (K + 2)) = (Fin.last K).succ from rfl,
          stateTraj_cons, mul_assoc, ENNReal.ofReal_mul
            (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h x₀ y₀)]
      simp_rw [hfac]
      have hm_rn' := measurable_radonNikodymFactor (tailSystem sys) (tailControl u y₀)
        hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1 hsys.2.2.2.1.measurable
        (fun j ↦ (hu j.succ).comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
          (fun a ↦ measurable_pi_apply a) i)) K
      have hm_st' := measurable_stateTraj (tailSystem sys) (tailControl u y₀) hsys.2.2.2.2.2.1
        (fun j ↦ (hu j.succ).comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
          (fun a ↦ measurable_pi_apply a) i)) (Fin.last K)
      have hm_tail : Measurable (fun q' : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
          ENNReal.ofReal (radonNikodymFactor (tailSystem sys) (tailControl u y₀)
              (sys.b x₀ u₀ + w₀, q'.1, q'.2) K *
            Real.exp (sys.μ * Γ (stateTraj (tailSystem sys) (tailControl u y₀)
              (sys.b x₀ u₀ + w₀, q'.1, q'.2) (Fin.last K))))) :=
        ((hm_rn'.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_const.mul (hΓ_m.comp (hm_st'.comp
            (measurable_const.prodMk measurable_id)))).exp)).ennreal_ofReal
      rw [lintegral_const_mul _ hm_tail, h_ih w₀ y₀]
    rw [lintegral_congr fun w₀ ↦ lintegral_congr fun y₀ ↦ h_reduce w₀ y₀]
    have hm_lr : Measurable (fun a1 : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ a1.2) *
          ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons a1.2 Fin.elim0)
            (sys.b x₀ u₀ + a1.1))) := by
      have hm_cons : Measurable (fun y₀ : ℝ ↦ (Fin.cons y₀ Fin.elim0 : Fin 1 → ℝ)) :=
        measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_id (fun j ↦ Fin.elim0 j) i
      exact ((hsys.2.2.2.1.measurable.comp (measurable_snd.sub_const _)).div
        (hsys.2.2.2.1.measurable.comp measurable_snd)).ennreal_ofReal.mul
        (hmb1.1.comp ((hm_cons.comp measurable_snd).prodMk
          (measurable_const.add measurable_fst))).ennreal_ofReal
    have hy_step : ∀ w₀,
        ∫⁻ y₀ : ℝ, ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
          ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
            (sys.b x₀ u₀ + w₀)) ∂φ₁ =
        ENNReal.ofReal (∫ y₀, sys.φ (y₀ - sys.h x₀) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0) (sys.b x₀ u₀ + w₀)) :=
      fun w₀ ↦ by
        have hm_f : Measurable (fun y₀ : ℝ ↦ ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
            ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
              (sys.b x₀ u₀ + w₀))) :=
          hm_lr.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_withDensity_eq_lintegral_mul volume hsys.2.2.2.1.measurable.ennreal_ofReal
          hm_f]
        have h_rw : ∀ y₀, ENNReal.ofReal (sys.φ y₀) *
            (ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
              ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
                (sys.b x₀ u₀ + w₀))) =
            ENNReal.ofReal (sys.φ (y₀ - sys.h x₀) *
              leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
                (sys.b x₀ u₀ + w₀)) := fun y₀ ↦ by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (hsys.2.2.2.1.nonneg y₀),
            ← ENNReal.ofReal_mul (mul_nonneg (hsys.2.2.2.1.nonneg y₀)
              (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h x₀ y₀))]
          congr 2; rw [likelihoodRatio_def]
          by_cases h0 : sys.φ y₀ = 0
          · simp [h0, hφ_abs x₀ y₀ h0]
          · field_simp
        change ∫⁻ y₀ : ℝ, ENNReal.ofReal (sys.φ y₀) *
            (ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
              ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
                (sys.b x₀ u₀ + w₀))) = _
        rw [lintegral_congr fun y₀ ↦ h_rw y₀]
        have hm_cons : Measurable (fun y₀ : ℝ ↦ (Fin.cons y₀ Fin.elim0 : Fin 1 → ℝ)) :=
          measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_id (fun j ↦ Fin.elim0 j) i
        have hm_g : Measurable (fun y₀ ↦ sys.φ (y₀ - sys.h x₀) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0) (sys.b x₀ u₀ + w₀)) :=
          (hsys.2.2.2.1.measurable.comp (measurable_id.sub_const _)).mul
            (hmb1.1.comp (hm_cons.prodMk measurable_const))
        have hi_g : Integrable (fun y₀ ↦ sys.φ (y₀ - sys.h x₀) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
              (sys.b x₀ u₀ + w₀)) volume :=
          ((integrable_phi_shift hsys x₀).const_mul eΓ).mono hm_g.aestronglyMeasurable
            (ae_of_all _ fun y₀ ↦ by
              have hxy := hmb1.2 (Fin.cons y₀ Fin.elim0) (sys.b x₀ u₀ + w₀)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _),
                abs_of_nonneg hxy.1,
                Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
                  (hsys.2.2.2.1.nonneg _)), mul_comm eΓ]
              exact mul_le_mul_of_nonneg_left hxy.2 (hsys.2.2.2.1.nonneg _))
        rw [← ofReal_integral_eq_lintegral_ofReal hi_g (ae_of_all _ fun y₀ ↦
          mul_nonneg (hsys.2.2.2.1.nonneg _) (hmb1.2 _ _).1)]
    have hy_step' : ∀ w₀,
        ∫⁻ y₀ : ℝ, ENNReal.ofReal (likelihoodRatio sys.φ sys.h x₀ y₀) *
          ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.cons y₀ Fin.elim0)
            (sys.b x₀ u₀ + w₀)) ∂φ₁ =
        ENNReal.ofReal (∫ y₀, sys.φ (y₀ - sys.h x₀) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
            (sys.b x₀ u₀ + w₀)) := fun w₀ ↦ by
      rw [hy_step w₀]; congr 1
      refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
      have hsn : (Fin.cons y₀ (Fin.elim0 : Fin 0 → ℝ) : Fin 1 → ℝ) =
          Fin.snoc Fin.elim0 y₀ := by ext i; fin_cases i; rfl
      dsimp only; rw [hsn]
    simp_rw [hy_step']
    have hm_cons : Measurable (fun y₀ : ℝ ↦ (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) y₀ : Fin 1 → ℝ)) :=
      measurable_snoc_comp (measurable_const : Measurable fun _ : ℝ ↦ (Fin.elim0 : Fin 0 → ℝ))
        measurable_id
    have hm_wy : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ sys.φ (q.2 - sys.h x₀) *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 q.2)
          (sys.b x₀ u₀ + q.1)) :=
      (hsys.2.2.2.1.measurable.comp (measurable_snd.sub_const _)).mul
        (hmb1.1.comp ((hm_cons.comp measurable_snd).prodMk (measurable_const.add measurable_fst)))
    have hm_w_int : Measurable (fun w₀ ↦ ∫ y₀, sys.φ (y₀ - sys.h x₀) *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
          (sys.b x₀ u₀ + w₀)) :=
      hm_wy.stronglyMeasurable.integral_prod_right'.measurable
    rw [lintegral_withDensity_eq_lintegral_mul volume hsys.2.2.1.measurable.ennreal_ofReal
      hm_w_int.ennreal_ofReal]
    have hw_nn : ∀ w₀, 0 ≤ ∫ y₀, sys.φ (y₀ - sys.h x₀) *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
          (sys.b x₀ u₀ + w₀) := fun w₀ ↦
      integral_nonneg fun y₀ ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) (hmb1.2 _ _).1
    have h_rw_w : ∀ w₀, ENNReal.ofReal (sys.ψ w₀) * ENNReal.ofReal (∫ y₀, sys.φ (y₀ - sys.h x₀) *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀) (sys.b x₀ u₀ + w₀)) =
        ENNReal.ofReal (sys.ψ w₀ * ∫ y₀, sys.φ (y₀ - sys.h x₀) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
            (sys.b x₀ u₀ + w₀)) := fun w₀ ↦
      (ENNReal.ofReal_mul (hsys.2.2.1.nonneg w₀)).symm
    change ∫⁻ w₀ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (sys.ψ w₀) *
        ENNReal.ofReal (∫ y₀, sys.φ (y₀ - sys.h x₀) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀) (sys.b x₀ u₀ + w₀)) = _
    rw [lintegral_congr fun w₀ ↦ h_rw_w w₀]
    have hi_w : Integrable (fun w₀ ↦ sys.ψ w₀ * ∫ y₀, sys.φ (y₀ - sys.h x₀) *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
          (sys.b x₀ u₀ + w₀)) volume := by
      have hw_le : ∀ w₀, ∫ y₀, sys.φ (y₀ - sys.h x₀) *
          leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
            (sys.b x₀ u₀ + w₀) ≤ eΓ := fun w₀ ↦ by
        have hiy : Integrable (fun y₀ : ℝ ↦ sys.φ (y₀ - sys.h x₀) *
            leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀)
              (sys.b x₀ u₀ + w₀)) volume :=
          integrable_phi_shift_mul_le hsys x₀ (le_trans (Real.exp_pos _).le (hΓ_bd 0))
            (hmb1.1.comp (hm_cons.prodMk measurable_const))
            fun y₀ ↦ hmb1.2 (Fin.snoc Fin.elim0 y₀) (sys.b x₀ u₀ + w₀)
        calc
          ∫ y₀, sys.φ (y₀ - sys.h x₀) *
              leaderCausalW sys Γ (fun _ ↦ 0) φo u 1 (Fin.snoc Fin.elim0 y₀) (sys.b x₀ u₀ + w₀)
            ≤ ∫ y₀, sys.φ (y₀ - sys.h x₀) * eΓ :=
              integral_mono hiy ((integrable_phi_shift hsys x₀).mul_const eΓ) fun y₀ ↦
                mul_le_mul_of_nonneg_left (hmb1.2 _ _).2 (hsys.2.2.2.1.nonneg _)
          _ = eΓ := by rw [integral_mul_const, integral_phi_shift_eq_one hsys x₀, one_mul]
      exact (hsys.2.2.1.integrable.const_mul eΓ).mono
        (hsys.2.2.1.measurable.mul hm_w_int).aestronglyMeasurable
        (ae_of_all _ fun w₀ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.1.nonneg w₀),
            abs_of_nonneg (hw_nn w₀),
            Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
              (hsys.2.2.1.nonneg w₀)), mul_comm eΓ]
          exact mul_le_mul_of_nonneg_left (hw_le w₀) (hsys.2.2.1.nonneg w₀))
    rw [← ofReal_integral_eq_lintegral_ofReal hi_w (ae_of_all _ fun w₀ ↦
      mul_nonneg (hsys.2.2.1.nonneg w₀) (hw_nn w₀)),
      leaderCausalW_step sys Γ (fun _ ↦ 0) φo u (Nat.zero_lt_succ K), zero_add]

/-- Recovery of `gaslighterCost + gammaNorm` from the `k = 0` causal gaslighter DP value
function `leaderCausalW` integrated against the initial state density `sys.ρ`. -/
theorem leaderCausalW_zero_eq_gaslighterCost {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (u u_base : CausalControl m K) (hsys : IsControlSystem sys)
    (hΓ_m : Measurable Γ) {eΓ : ℝ} (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0)
    (hu : ∀ k, Measurable (u k)) :
    ∫ x₀, sys.ρ x₀ * leaderCausalW sys Γ H φo u 0 Fin.elim0 x₀ =
      gaslighterCost sys Γ H u u_base φo + gammaNorm sys Γ u_base := by
  have hsum := leaderCausalW_eq_sum_add_zero sys Γ H φo u hsys hΓ_m hΓ_bd hu K 0 le_rfl Fin.elim0
  have hmb := leaderCausalW_zero_meas_bound sys Γ φo u hsys hΓ_m hΓ_bd hu K 0 le_rfl
  have hm_w0 : Measurable (fun x₀ ↦ leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) :=
    hmb.1.comp (measurable_const.prodMk measurable_id)
  have hi_w0 : Integrable (fun x₀ ↦ sys.ρ x₀ *
      leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) volume :=
    (hsys.2.1.integrable.const_mul eΓ).mono (hsys.2.1.measurable.mul hm_w0).aestronglyMeasurable
      (ae_of_all _ fun x₀ ↦ by
        have hx := hmb.2 Fin.elim0 x₀
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.1.nonneg x₀), abs_of_nonneg hx.1,
          Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
            (hsys.2.1.nonneg x₀)), mul_comm eΓ]
        exact mul_le_mul_of_nonneg_left hx.2 (hsys.2.1.nonneg x₀))
  have hsplit : ∫ x₀, sys.ρ x₀ * leaderCausalW sys Γ H φo u 0 Fin.elim0 x₀ =
      (∑ i : Fin K, H (φo i)) +
        ∫ x₀, sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀ := by
    have hcongr : ∀ x₀, sys.ρ x₀ * leaderCausalW sys Γ H φo u 0 Fin.elim0 x₀ =
        sys.ρ x₀ * (∑ i : Fin K, H (φo i)) +
          sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀ := fun x₀ ↦ by
      rw [hsum x₀, mul_add]; simp
    simp_rw [hcongr]
    rw [integral_add (hsys.2.1.integrable.mul_const _) hi_w0, integral_mul_const,
      hsys.2.1.integral_eq_one, one_mul]
  suffices hmain : ∫ x₀, sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀ =
      ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(controlledMeasure sys u) by
    rw [hsplit, gaslighterCost_def, hmain]; ring
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  have hm_rn := measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
    hsys.2.2.2.1.measurable hu K
  have hm_st := measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu (Fin.last K)
  have hm_all : Measurable (fun ω : ControlSpace n K ↦
      radonNikodymFactor sys u ω K * Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K)))) :=
    hm_rn.mul (measurable_const.mul (hΓ_m.comp hm_st)).exp
  have hnn_all : ∀ ω, 0 ≤ radonNikodymFactor sys u ω K *
      Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) := fun ω ↦
    mul_nonneg (radonNikodymFactor_nonneg sys u hsys.2.2.2.1.nonneg ω K) (Real.exp_pos _).le
  have hlin_eq : ∫⁻ ω : ControlSpace n K, ENNReal.ofReal (radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K)))) ∂(refMeasure sys) =
      ENNReal.ofReal (∫ x₀, sys.ρ x₀ *
        leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) := by
    rw [refMeasure_def, lintegral_prod _ hm_all.ennreal_ofReal.aemeasurable]
    have hcongr_x : ∀ x₀, ∫⁻ q, ENNReal.ofReal (radonNikodymFactor sys u (x₀, q.1, q.2) K *
          Real.exp (sys.μ * Γ (stateTraj sys u (x₀, q.1, q.2) (Fin.last K))))
            ∂((Measure.pi fun _ : Fin K ↦ volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)).prod
              (Measure.pi fun _ : Fin K ↦ volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v))) =
        ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) := fun x₀ ↦
      lintegral_leaderCausalW_aux sys Γ φo u hsys hΓ_m hφ_abs hu hΓ_bd x₀
    simp_rw [hcongr_x]
    rw [lintegral_withDensity_eq_lintegral_mul volume hsys.2.1.measurable.ennreal_ofReal
      hm_w0.ennreal_ofReal]
    have h_rw : (fun x₀ ↦ ENNReal.ofReal (sys.ρ x₀) *
        ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀)) =
        fun x₀ ↦ ENNReal.ofReal (sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) :=
      funext fun x₀ ↦ (ENNReal.ofReal_mul (hsys.2.1.nonneg x₀)).symm
    change ∫⁻ x₀, ENNReal.ofReal (sys.ρ x₀) *
        ENNReal.ofReal (leaderCausalW sys Γ (fun _ ↦ 0) φo u 0 Fin.elim0 x₀) = _
    rw [h_rw]
    exact (ofReal_integral_eq_lintegral_ofReal hi_w0 (ae_of_all _ fun x₀ ↦
      mul_nonneg (hsys.2.1.nonneg x₀) (hmb.2 Fin.elim0 x₀).1)).symm
  have hint_ref : Integrable (fun ω : ControlSpace n K ↦
      radonNikodymFactor sys u ω K * Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))))
      (refMeasure sys) := by
    refine ⟨hm_all.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
    have h_en : (fun ω ↦ ‖radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K)))‖ₑ) =
        fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K *
          Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K)))) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_all ω)]
    rw [h_en, hlin_eq]; exact ENNReal.ofReal_lt_top
  have hcm : ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(controlledMeasure sys u) =
      ∫ ω, radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(refMeasure sys) := by
    change ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K)))
        ∂((refMeasure sys).withDensity (fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K))) =
      ∫ ω, radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(refMeasure sys)
    simpa [smul_eq_mul] using
      TauCeti.Probability.integral_withDensity_ofReal hm_rn.aemeasurable
        (ae_of_all _ fun ω ↦ radonNikodymFactor_nonneg sys u hsys.2.2.2.1.nonneg ω K)
        (fun ω ↦ Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))))
  rw [hcm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ref (ae_of_all _ hnn_all)] at hlin_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg hnn_all)
    (integral_nonneg fun x₀ ↦ mul_nonneg (hsys.2.1.nonneg x₀) (hmb.2 Fin.elim0 x₀).1)).mp
      hlin_eq |>.symm

private lemma leaderContinuationW_eq_leaderCausalW_openLoop {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ) {eΓ : ℝ}
    (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ hist x,
      leaderCausalW sys Γ H φo (openLoopControl uo) k hist x =
        leaderContinuationW sys Γ H φo uo k x
  | 0, k, hd, hist, x => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [leaderCausalW_of_ge sys Γ H φo _ hk, leaderContinuationW_of_ge sys Γ H φo _ hk]
  | d + 1, k, hd, hist, x => by
    by_cases hk : k < K
    · rw [leaderCausalW_step sys Γ H φo _ hk, leaderContinuationW_step sys Γ H φo _ hk]
      congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      have h_ih : ∀ y, leaderCausalW sys Γ H φo (openLoopControl uo) (k + 1) (Fin.snoc hist y)
          (sys.b x (uo ⟨k, hk⟩) + w) =
          leaderContinuationW sys Γ H φo uo (k + 1) (sys.b x (uo ⟨k, hk⟩) + w) := fun y ↦
        leaderContinuationW_eq_leaderCausalW_openLoop sys Γ H φo uo hsys hΓ_m hΓ_bd
          d (k + 1) (by omega) _ _
      simp_rw [openLoopControl_apply, h_ih]
      rw [integral_mul_const, integral_phi_shift_eq_one hsys x, one_mul]
    · exact leaderContinuationW_eq_leaderCausalW_openLoop sys Γ H φo uo hsys hΓ_m hΓ_bd 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hist x

/-- Recovery of `gaslighterCost + gammaNorm` from `leaderContinuationW` at `k = 0`. -/
theorem leaderContinuationW_zero_eq_gaslighterCost {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (u_base : CausalControl m K) (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ)
    {eΓ : ℝ} (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) :
    ∫ x₀, sys.ρ x₀ * leaderContinuationW sys Γ H φo uo 0 x₀ =
      gaslighterCost sys Γ H (openLoopControl uo) u_base φo + gammaNorm sys Γ u_base := by
  have h1 := leaderContinuationW_eq_leaderCausalW_openLoop sys Γ H φo uo hsys hΓ_m hΓ_bd
    K 0 le_rfl Fin.elim0
  simp_rw [← h1]
  exact leaderCausalW_zero_eq_gaslighterCost sys Γ H φo (openLoopControl uo) u_base hsys
    hΓ_m hΓ_bd hφ_abs (fun _ ↦ measurable_const)

private lemma leaderFeedbackW_eq_leaderCausalW_infoPolicy {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ (hist : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      leaderFeedbackW sys Γ H φo π k x (infoPolicySeq sys φo π (extendObsNat k hist) k) =
        leaderCausalW sys Γ H φo (infoPolicyToCausal sys φo π) k hist x
  | 0, k, hd, hist, x => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [leaderFeedbackW_of_ge sys Γ H φo π hk, leaderCausalW_of_ge sys Γ H φo _ hk]
  | d + 1, k, hd, hist, x => by
    by_cases hk : k < K
    · rw [leaderFeedbackW_step sys Γ H φo π hk, leaderCausalW_step sys Γ H φo _ hk]
      have hu_eq : infoPolicyToCausal sys φo π ⟨k, hk⟩ hist =
          π ⟨k, hk⟩ (infoPolicySeq sys φo π (extendObsNat k hist) k) := by
        rw [infoPolicyToCausal_apply]; rfl
      have h_inner : ∀ w y, leaderFeedbackW sys Γ H φo π (k + 1) (sys.b x (π ⟨k, hk⟩
            (infoPolicySeq sys φo π (extendObsNat k hist) k)) + w)
            (gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ (infoPolicySeq sys φo π
              (extendObsNat k hist) k)) y (infoPolicySeq sys φo π (extendObsNat k hist) k)) =
          leaderCausalW sys Γ H φo (infoPolicyToCausal sys φo π) (k + 1) (Fin.snoc hist y)
            (sys.b x (infoPolicyToCausal sys φo π ⟨k, hk⟩ hist) + w) := fun w y ↦ by
        have hseq_eq : gaslightUpdate sys (φo ⟨k, hk⟩)
            (π ⟨k, hk⟩ (infoPolicySeq sys φo π (extendObsNat k hist) k)) y
            (infoPolicySeq sys φo π (extendObsNat k hist) k) =
            infoPolicySeq sys φo π (extendObsNat (k + 1) (Fin.snoc hist y)) (k + 1) := by
          rw [infoPolicySeq_succ_of_lt sys φo π _ hk]
          have hlt : infoPolicySeq sys φo π (extendObsNat k hist) k =
              infoPolicySeq sys φo π (extendObsNat (k + 1) (Fin.snoc hist y)) k := by
            refine infoPolicySeq_congr_lt sys φo π k (Nat.le_of_lt hk) fun i hi ↦ ?_
            rw [extendObsNat_lt hist hi, extendObsNat_lt _ (Nat.lt_succ_of_lt hi)]
            change hist ⟨i.1, hi⟩ = Fin.snoc (α := fun _ ↦ ℝ) hist y (⟨i.1, hi⟩ : Fin k).castSucc
            rw [Fin.snoc_castSucc]
          rw [hlt, extendObsNat_snoc_self hk hist y]
        rw [hu_eq, hseq_eq, leaderFeedbackW_eq_leaderCausalW_infoPolicy sys Γ H φo π d (k + 1)
          (by omega) (Fin.snoc hist y)]
      simp_rw [h_inner]
    · exact leaderFeedbackW_eq_leaderCausalW_infoPolicy sys Γ H φo π 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hist x

/-- Recovery of `gaslighterCost + gammaNorm` from `leaderFeedbackW` at `k = 0` for an
admissible information-state policy `π`. -/
theorem leaderFeedbackW_zero_eq_gaslighterCost {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (u_base : CausalControl m K)
    (hsys : IsControlSystem sys) (hπ : IsAdmissibleInfoPolicy sys π)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    {φHat l eΓ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (hΓ_m : Measurable Γ) (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) :
    ∫ x₀, sys.ρ x₀ * leaderFeedbackW sys Γ H φo π 0 x₀ sys.ρ =
      gaslighterCost sys Γ H (infoPolicyToCausal sys φo π) u_base φo + gammaNorm sys Γ u_base := by
  have h1 := leaderFeedbackW_eq_leaderCausalW_infoPolicy sys Γ H φo π K 0 le_rfl Fin.elim0
  simp only [infoPolicySeq_zero] at h1; simp_rw [h1]
  have hu := (isAdmissibleControl_iff _ _).mp
    (isAdmissibleControl_infoPolicyToCausal sys φo π hsys hπ hφo_nn hφo_meas hφHat hl)
  exact leaderCausalW_zero_eq_gaslighterCost sys Γ H φo (infoPolicyToCausal sys φo π) u_base
    hsys hΓ_m hΓ_bd hφ_abs (fun k ↦ (hu k).1)

/-! ### Response sets and approximate feedback Stackelberg equilibria -/

/-- Follower best-response set `R_k(\phi^\circ_k)` at stage `k` given continuation sequence `uo`
and information state `σ`. -/
def responseSet {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {utilde ∈ sys.U k | ∀ u ∈ sys.U k,
    dmContinuationV sys φo (Function.update uo k utilde) k.1 σ ≤
      dmContinuationV sys φo (Function.update uo k u) k.1 σ}

lemma responseSet_eq_sInf {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbdd : BddBelow ((fun u ↦ dmContinuationV sys φo (Function.update uo k u) k.1 σ) '' sys.U k)) :
    responseSet sys φo uo k σ =
      {utilde ∈ sys.U k |
        dmContinuationV sys φo (Function.update uo k utilde) k.1 σ =
          sInf ((fun u ↦ dmContinuationV sys φo (Function.update uo k u) k.1 σ) '' sys.U k)} := by
  ext utilde; simp only [responseSet, Set.mem_ofPred_eq, and_congr_right_iff]; intro hut
  constructor
  · intro hmin
    exact le_antisymm
      (le_csInf ⟨_, utilde, hut, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin u hu))
      (csInf_le hbdd ⟨utilde, hut, rfl⟩)
  · intro heq u hu; rw [heq]; exact csInf_le hbdd ⟨u, hu, rfl⟩

/-- Nonemptiness of the follower best-response set `R_k(\phi^\circ_k)` over compact control sets
`sys.U k` when `b(\xi, \cdot)` and `L(\xi, \cdot)` are continuous. -/
theorem responseSet_nonempty {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) (hsys : IsControlSystem sys)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (h_maj : ∀ j : Fin K, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧ ∀ y, sys.φ y * (φo j y)⁻¹ ≤ g y + C)
    (hb_cont : ∀ ξ, Continuous (sys.b ξ)) (hL_cont : ∀ ξ, Continuous (sys.L ξ))
    (k : Fin K) (hU_ne : (sys.U k).Nonempty) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    (responseSet sys φo uo k σ).Nonempty := by
  have hcont : ContinuousOn (fun u ↦ dmContinuationV sys φo (Function.update uo k u) k.1 σ)
      (sys.U k) :=
    (dmContinuationV_continuous_u sys φo uo hsys hφo_nn hφo_meas hφHat hl heΦ h_maj
      hb_cont hL_cont k hσ_meas hσ_int).continuousOn
  rcases (hsys.2.2.2.2.1 k).exists_isMinOn hU_ne hcont with ⟨utilde, hut, hmin⟩
  exact ⟨utilde, hut, fun u hu ↦ hmin hu⟩

/-- Approximate feedback `ε`-Stackelberg equilibrium condition for stage-action pair
`(φoBar, uoBar)` relative to reference information states `σRef`. -/
def IsFeedbackEpsStackelberg {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (ε : Fin K → ℝ) (φoBar : GaslightingEffort K)
    (uoBar : Fin K → EuclideanSpace ℝ (Fin m))
    (σRef : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ k, 0 < ε k) ∧
  IsAdmissibleEffortDensity φoBar ∧
  (∀ k, uoBar k ∈ sys.U k) ∧
  (∀ k, uoBar k ∈ responseSet sys φoBar uoBar k (σRef k)) ∧
  (∀ (k : Fin K) (φo_k : ℝ → ℝ) (utilde_k : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    IsProbDensity φo_k →
    utilde_k ∈ responseSet sys (Function.update φoBar k φo_k) uoBar k (σRef k) →
    leaderContinuationW sys Γ H φoBar uoBar k.1 x ≤
      leaderContinuationW sys Γ H (Function.update φoBar k φo_k)
        (Function.update uoBar k utilde_k) k.1 x + ε k)

/-- One-step leader continuation value for information-state policy `π` when stage `k` uses
gaslighting density `φo_k` and follower action `utilde_k`. -/
def leaderFeedbackStepW {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (k : Fin K)
    (φo_k : ℝ → ℝ) (utilde_k : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  H φo_k + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
    leaderFeedbackW sys Γ H φo π (k.1 + 1) (sys.b x utilde_k + w)
      (gaslightUpdate sys φo_k utilde_k y σ)

lemma leaderFeedbackStepW_def {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (k : Fin K)
    (φo_k : ℝ → ℝ) (utilde_k : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leaderFeedbackStepW sys Γ H φo π k φo_k utilde_k x σ =
      H φo_k + ∫ w, sys.ψ w * ∫ y, sys.φ (y - sys.h x) *
        leaderFeedbackW sys Γ H φo π (k.1 + 1) (sys.b x utilde_k + w)
          (gaslightUpdate sys φo_k utilde_k y σ) := rfl

lemma leaderFeedbackStepW_self {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leaderFeedbackStepW sys Γ H φo π k (φo k) (π k σ) x σ =
      leaderFeedbackW sys Γ H φo π k.1 x σ := by
  rw [leaderFeedbackStepW, leaderFeedbackW_step sys Γ H φo π k.2]

/-- Stage-`k` follower best-response set for an information-state feedback policy `π` at `(φo_k,
σ)`. -/
def feedbackStageResponseSet {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (k : Fin K) (φo_k : ℝ → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {utilde ∈ sys.U k | ∀ u ∈ sys.U k,
    ∫ y, sys.φ y * dmFeedbackV sys φo π (k.1 + 1) (gaslightUpdate sys φo_k utilde y σ) ≤
      ∫ y, sys.φ y * dmFeedbackV sys φo π (k.1 + 1) (gaslightUpdate sys φo_k u y σ)}

/-- Approximate feedback `ε`-Stackelberg equilibrium for a gaslighting effort `φoBar` and an
admissible information-state feedback policy `πBar` across all states `x` and integrable
information states `σ`. -/
def IsFeedbackPolicyEpsStackelberg {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (ε : Fin K → ℝ) (φoBar : GaslightingEffort K) (πBar : InfoStatePolicy n m K) : Prop :=
  (∀ k, 0 < ε k) ∧
  IsAdmissibleEffortDensity φoBar ∧
  IsAdmissibleInfoPolicy sys πBar ∧
  (∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin n)) (σ : EuclideanSpace ℝ (Fin n) → ℝ),
    Measurable σ → Integrable σ volume →
    πBar k σ ∈ feedbackStageResponseSet sys φoBar πBar k (φoBar k) σ ∧
    ∀ (φo_k : ℝ → ℝ) (utilde_k : EuclideanSpace ℝ (Fin m)),
      IsProbDensity φo_k →
      utilde_k ∈ feedbackStageResponseSet sys φoBar πBar k φo_k σ →
      leaderFeedbackW sys Γ H φoBar πBar k.1 x σ ≤
        leaderFeedbackStepW sys Γ H φoBar πBar k φo_k utilde_k x σ + ε k)

/-- Stage-0 global gaslighter optimality: if `(φoBar, uoBar)` is a feedback `ε`-Stackelberg
equilibrium at `σRef 0 = sys.ρ`, then `gaslighterCost` at `(φoBar, uoBar)` is within `ε 0` of any
single-stage-`0` response deviation. -/
theorem isFeedbackEpsStackelberg_stage0_gaslighterCost {n m K : ℕ} [NeZero K]
    (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (ε : Fin K → ℝ) (φoBar : GaslightingEffort K)
    (uoBar : Fin K → EuclideanSpace ℝ (Fin m))
    (σRef : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (u_base : CausalControl m K)
    (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ) {eΓ : ℝ}
    (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0)
    (heq : IsFeedbackEpsStackelberg sys Γ H ε φoBar uoBar σRef)
    {φo_0 : ℝ → ℝ} (hφo0 : IsProbDensity φo_0) {utilde_0 : EuclideanSpace ℝ (Fin m)}
    (hut0 : utilde_0 ∈ responseSet sys (Function.update φoBar 0 φo_0) uoBar 0 (σRef 0)) :
    gaslighterCost sys Γ H (openLoopControl uoBar) u_base φoBar ≤
      gaslighterCost sys Γ H (openLoopControl (Function.update uoBar 0 utilde_0)) u_base
        (Function.update φoBar 0 φo_0) + ε 0 := by
  have h1 := leaderContinuationW_zero_eq_gaslighterCost sys Γ H φoBar uoBar u_base hsys
    hΓ_m hΓ_bd hφ_abs
  have h2 := leaderContinuationW_zero_eq_gaslighterCost sys Γ H (Function.update φoBar 0 φo_0)
    (Function.update uoBar 0 utilde_0) u_base hsys hΓ_m hΓ_bd hφ_abs
  have hpoint : ∀ x₀,
      sys.ρ x₀ * leaderContinuationW sys Γ H φoBar uoBar 0 x₀ ≤
        sys.ρ x₀ * (leaderContinuationW sys Γ H (Function.update φoBar 0 φo_0)
          (Function.update uoBar 0 utilde_0) 0 x₀ + ε 0) := fun x₀ ↦
    mul_le_mul_of_nonneg_left (heq.2.2.2.2 0 φo_0 utilde_0 x₀ hφo0 hut0) (hsys.2.1.nonneg x₀)
  have hint_fn : ∀ (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)),
      Integrable (fun x₀ ↦ sys.ρ x₀ * leaderContinuationW sys Γ H φo uo 0 x₀) volume := by
    intro φo uo
    have hsum := leaderCausalW_eq_sum_add_zero sys Γ H φo (openLoopControl uo) hsys hΓ_m hΓ_bd
      (fun _ ↦ measurable_const) K 0 le_rfl Fin.elim0
    have hol := leaderContinuationW_eq_leaderCausalW_openLoop sys Γ H φo uo hsys hΓ_m hΓ_bd
      K 0 le_rfl Fin.elim0
    have hmb := leaderCausalW_zero_meas_bound sys Γ φo (openLoopControl uo) hsys hΓ_m hΓ_bd
      (fun _ ↦ measurable_const) K 0 le_rfl
    have hm_w0 : Measurable (fun x₀ ↦ leaderCausalW sys Γ (fun _ ↦ 0) φo
        (openLoopControl uo) 0 Fin.elim0 x₀) := hmb.1.comp (measurable_const.prodMk measurable_id)
    have hi_w0 : Integrable (fun x₀ ↦ sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo
        (openLoopControl uo) 0 Fin.elim0 x₀) volume :=
      (hsys.2.1.integrable.const_mul eΓ).mono (hsys.2.1.measurable.mul hm_w0).aestronglyMeasurable
        (ae_of_all _ fun x₀ ↦ by
          have hx := hmb.2 Fin.elim0 x₀
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.1.nonneg x₀), abs_of_nonneg hx.1,
            Real.norm_of_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hΓ_bd 0))
              (hsys.2.1.nonneg x₀)), mul_comm eΓ]
          exact mul_le_mul_of_nonneg_left hx.2 (hsys.2.1.nonneg x₀))
    have heq_f : (fun x₀ ↦ sys.ρ x₀ * leaderContinuationW sys Γ H φo uo 0 x₀) =
        fun x₀ ↦ sys.ρ x₀ * (∑ i : Fin K, H (φo i)) +
          sys.ρ x₀ * leaderCausalW sys Γ (fun _ ↦ 0) φo (openLoopControl uo) 0 Fin.elim0 x₀ := by
      ext x₀; rw [← hol x₀, hsum x₀, mul_add]; simp
    rw [heq_f]; exact (hsys.2.1.integrable.mul_const _).add hi_w0
  have hint_l := hint_fn φoBar uoBar
  have hint_r := hint_fn (Function.update φoBar 0 φo_0) (Function.update uoBar 0 utilde_0)
  have hle_int : ∫ x₀, sys.ρ x₀ * leaderContinuationW sys Γ H φoBar uoBar 0 x₀ ≤
      ∫ x₀, sys.ρ x₀ * (leaderContinuationW sys Γ H (Function.update φoBar 0 φo_0)
        (Function.update uoBar 0 utilde_0) 0 x₀ + ε 0) :=
    integral_mono hint_l ((hint_r.add (hsys.2.1.integrable.mul_const (ε 0))).congr
      (ae_of_all _ fun x₀ ↦ by simp [mul_add])) hpoint
  have hr_eq : ∫ x₀, sys.ρ x₀ * (leaderContinuationW sys Γ H (Function.update φoBar 0 φo_0)
        (Function.update uoBar 0 utilde_0) 0 x₀ + ε 0) =
      (∫ x₀, sys.ρ x₀ * leaderContinuationW sys Γ H (Function.update φoBar 0 φo_0)
        (Function.update uoBar 0 utilde_0) 0 x₀) + ε 0 := by
    simp_rw [mul_add]
    rw [integral_add hint_r (hsys.2.1.integrable.mul_const (ε 0)), integral_mul_const,
      hsys.2.1.integral_eq_one, one_mul]
  linarith [h1, h2, hle_int, hr_eq]

/-! ### Repaired stealthy gaslighter cost lower bounds -/

/-- Terminal-only control system `(L := 0, Φ := Γ)` induced by the gaslighter's terminal cost
function `Γ`. -/
def withGaslighterTerminal {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : ControlSystem n m K where
  b := sys.b
  h := sys.h
  L := fun _ _ ↦ 0
  Φ := Γ
  μ := sys.μ
  ρ := sys.ρ
  ψ := sys.ψ
  φ := sys.φ
  U := sys.U

@[simp] lemma withGaslighterTerminal_b {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).b = sys.b := rfl
@[simp] lemma withGaslighterTerminal_h {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).h = sys.h := rfl
@[simp] lemma withGaslighterTerminal_L {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).L = fun _ _ ↦ 0 := rfl
@[simp] lemma withGaslighterTerminal_Φ {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).Φ = Γ := rfl
@[simp] lemma withGaslighterTerminal_μ {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).μ = sys.μ := rfl
@[simp] lemma withGaslighterTerminal_ρ {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).ρ = sys.ρ := rfl
@[simp] lemma withGaslighterTerminal_ψ {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).ψ = sys.ψ := rfl
@[simp] lemma withGaslighterTerminal_φ {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) : (withGaslighterTerminal sys Γ).φ = sys.φ := rfl
@[simp] lemma withGaslighterTerminal_U {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin K) :
    (withGaslighterTerminal sys Γ).U k = sys.U k := rfl

lemma isControlSystem_withGaslighterTerminal {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (hsys : IsControlSystem sys) (hΓ : Measurable Γ) :
    IsControlSystem (withGaslighterTerminal sys Γ) :=
  ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1, hsys.2.2.2.2.1, hsys.2.2.2.2.2.1,
    hsys.2.2.2.2.2.2.1, measurable_const, hΓ⟩

private lemma stateTraj_withGaslighterTerminal {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (u : CausalControl m K) (ω : ControlSpace n K) :
    ∀ k : Fin (K + 1), stateTraj (withGaslighterTerminal sys Γ) u ω k = stateTraj sys u ω k :=
  Fin.induction rfl fun k ih ↦ by rw [stateTraj_succ, stateTraj_succ, ih]; rfl

lemma dmCost_withGaslighterTerminal {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (u : CausalControl m K) :
    dmCost (withGaslighterTerminal sys Γ) u = gammaNorm sys Γ u := by
  have hrn : ∀ ω, radonNikodymFactor (withGaslighterTerminal sys Γ) u ω K =
      radonNikodymFactor sys u ω K := fun ω ↦ by
    simp only [radonNikodymFactor_def]
    have hprod : (∏ i : Fin K, likelihoodRatio (withGaslighterTerminal sys Γ).φ
          (withGaslighterTerminal sys Γ).h
          (stateTraj (withGaslighterTerminal sys Γ) u ω i.castSucc) (ω.2.2 i)) =
        ∏ i : Fin K, likelihoodRatio sys.φ sys.h (stateTraj sys u ω i.castSucc) (ω.2.2 i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [stateTraj_withGaslighterTerminal]; rfl
    simp only [Fin.isLt, ↓reduceIte]; exact hprod
  have hcm : controlledMeasure (withGaslighterTerminal sys Γ) u = controlledMeasure sys u := by
    change (refMeasure (withGaslighterTerminal sys Γ)).withDensity
        (fun ω ↦ ENNReal.ofReal (radonNikodymFactor (withGaslighterTerminal sys Γ) u ω K)) =
      (refMeasure sys).withDensity (fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K))
    have href : refMeasure (withGaslighterTerminal sys Γ) = refMeasure sys := by
      simp only [refMeasure_def]; rfl
    rw [href]; simp_rw [hrn]
  have hpc : ∀ ω, totalPathCost (withGaslighterTerminal sys Γ) u ω =
      Γ (stateTraj sys u ω (Fin.last K)) := fun ω ↦ by
    simp only [totalPathCost_def, withGaslighterTerminal_L, Finset.sum_const_zero, zero_add,
      withGaslighterTerminal_Φ, stateTraj_withGaslighterTerminal]
  change ∫ ω, Real.exp ((withGaslighterTerminal sys Γ).μ *
      totalPathCost (withGaslighterTerminal sys Γ) u ω)
      ∂(controlledMeasure (withGaslighterTerminal sys Γ) u) = gammaNorm sys Γ u
  rw [gammaNorm_def, hcm, withGaslighterTerminal_μ]
  congr 1; ext ω; rw [hpc]

/-- Information-state representation of the gaslighter's objective `\mathcal{I}_{info}` obtained
by replacing `\mathbb{E}^{u^\circ}[\exp(\mu\Gamma(x_K))]` and `\gamma` with the corresponding
information-state costs on `withGaslighterTerminal sys Γ`. -/
def gaslighterInfoCost {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ)
    (uo u : CausalControl m K) (φo : GaslightingEffort K) : ℝ :=
  gaslightDMCost (withGaslighterTerminal sys Γ) φo uo -
    infoStateCost (withGaslighterTerminal sys Γ) u + ∑ i : Fin K, H (φo i)

/-- Unchanged-control lower bound: when the DM control does not change under gaslighting
(`uo = u`), `gaslighterCost` reduces to the design cost sum, so `∀ i, t * sBar ≤ H (φo i)` yields
`K * t * sBar ≤ gaslighterCost sys Γ H u u φo`. -/
theorem gaslighterCost_ge_of_unchanged_control {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ) (u : CausalControl m K)
    (φo : GaslightingEffort K) {t sBar : ℝ} (hH : ∀ i : Fin K, t * sBar ≤ H (φo i)) :
    (K : ℝ) * t * sBar ≤ gaslighterCost sys Γ H u u φo := by
  rw [gaslighterCost_def, gammaNorm_def, sub_self, zero_add]
  have hsum : (K : ℝ) * t * sBar = ∑ _ : Fin K, (t * sBar) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hsum]; exact Finset.sum_le_sum fun i _ ↦ hH i

/-- Unconditional lower bound on the true `gaslighterCost` when `exp(μ Γ z) ≤ eΓ` and
`∀ i, t * sBar ≤ H (φo i)`. -/
theorem gaslighterCost_ge_trivial_of_design_ge {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ) (uo u : CausalControl m K)
    (φo : GaslightingEffort K) (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ)
    {eΓ : ℝ} (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ)
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0)
    (hu : ∀ k, Measurable (u k)) {t sBar : ℝ} (hH : ∀ i : Fin K, t * sBar ≤ H (φo i)) :
    -eΓ + (K : ℝ) * t * sBar ≤ gaslighterCost sys Γ H uo u φo := by
  have := isProbabilityMeasure_controlledMeasure sys u hsys hu hφ_abs
  have hm_st := measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu (Fin.last K)
  have hint_g : Integrable (fun ω ↦ Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))))
      (controlledMeasure sys u) := by
    refine Integrable.of_bound
      ((measurable_const.mul (hΓ_m.comp hm_st)).exp.aestronglyMeasurable) eΓ
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hΓ_bd _)
  have hgn_le : gammaNorm sys Γ u ≤ eΓ := by
    rw [gammaNorm_def]
    calc
      ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(controlledMeasure sys u)
        ≤ ∫ _, eΓ ∂(controlledMeasure sys u) :=
          integral_mono hint_g (integrable_const eΓ) fun ω ↦ hΓ_bd _
      _ = eΓ := by simp [measureReal_def]
  have hterm_nn : 0 ≤ ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys uo ω (Fin.last K)))
      ∂(controlledMeasure sys uo) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hsum : (K : ℝ) * t * sBar ≤ ∑ i : Fin K, H (φo i) := by
    rw [show (K : ℝ) * t * sBar = ∑ _ : Fin K, (t * sBar) by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]]
    exact Finset.sum_le_sum fun i _ ↦ hH i
  rw [gaslighterCost_def]; linarith

/-- ESS estimation lower bound for `gaslighterInfoCost`: when `uo = u`, `sBar` lower-bounds the
design costs `t * sBar ≤ H (φo i)`, and the gaslighting effort satisfies the integrable ESS
deviation bound, `gaslighterInfoCost sys Γ H u u φo` is bounded below by the ESS penalty minus
`eΓ` times the accumulated geometric deviation factor. -/
theorem gaslighterInfoCost_ge_of_ess {n m K : ℕ} (sys : ControlSystem n m K)
    (Γ : EuclideanSpace ℝ (Fin n) → ℝ) (H : (ℝ → ℝ) → ℝ) (u : CausalControl m K)
    (φo : GaslightingEffort K) (hsys : IsControlSystem sys) (hΓ_m : Measurable Γ)
    (hu : ∀ k, Measurable (u k)) (hφo_nn : ∀ k v, 0 ≤ φo k v)
    (hφo_meas : ∀ k, Measurable (φo k))
    {φHat eΓ ζ s t sBar : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hΓ_bd : ∀ z, Real.exp (sys.μ * Γ z) ≤ eΓ) (hζ : 0 < ζ)
    (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
    (hζ_seq : ∀ y (j : Fin K), j.1 < K →
      ∫ ξ, |gaslightSeq (withGaslighterTerminal sys Γ) φo u y j.1 ξ| ≤ ζ)
    (hint_steal : ∀ j : Fin K, Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume)
    (hsteal : ∀ j : Fin K, ∫ y, sys.φ y * obsInvDeviation (φo j) sys.φ y ≤ s / (φHat * 1 * ζ))
    (hH : ∀ i : Fin K, t * sBar ≤ H (φo i)) :
    -eΓ * (s * ∑ i ∈ Finset.range K, (φHat * supportMass sys.φ) ^ i) + (K : ℝ) * t * sBar ≤
      gaslighterInfoCost sys Γ H u u φo := by
  let sysΓ := withGaslighterTerminal sys Γ
  have hsysΓ : IsControlSystem sysΓ := isControlSystem_withGaslighterTerminal sys Γ hsys hΓ_m
  have hl1 : ∀ x v, Real.exp (sysΓ.μ * sysΓ.L x v) ≤ (1 : ℝ) := fun _ _ ↦ by
    simp [sysΓ]
  have hdiff := gaslightDMCost_sub_infoStateCost_le_of_ess sysΓ hsysΓ φo u hu hφo_nn hφo_meas
    hφHat hl1 hΓ_bd hζ hsupp hζ_seq hint_steal hsteal
  have hsupp_eq : supportMass sysΓ.φ = supportMass sys.φ := rfl
  simp only [mul_one, hsupp_eq] at hdiff
  have hsum : (K : ℝ) * t * sBar ≤ ∑ i : Fin K, H (φo i) := by
    rw [show (K : ℝ) * t * sBar = ∑ _ : Fin K, (t * sBar) by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]]
    exact Finset.sum_le_sum fun i _ ↦ hH i
  have hneg := (abs_le.mp hdiff).1
  rw [gaslighterInfoCost]; linarith

end

end Papers.arxiv_2304_01134
