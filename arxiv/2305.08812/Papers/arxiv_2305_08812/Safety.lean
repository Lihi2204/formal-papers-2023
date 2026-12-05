module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Strauss, Stefan Mitsch, "Slow Down,
   Move Over: A Case Study in Formal Verification, Refinement, and Testing of the
   Responsibility-Sensitive Safety Model for Self-Driving Cars", arXiv:2305.08812,
   https://arxiv.org/abs/2305.08812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08812.RSSModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Longitudinal Safety of the Responsibility-Sensitive Safety (RSS) Model

This module proves Theorems 1 and 2 of Megan Strauss and Stefan Mitsch (`arXiv:2305.08812`,
Section 3.2 and Appendix B):

- **Theorem 1 (Same Longitudinal Safety, `thm:rsssame`)**: proved in repaired form as
  `same_longitudinal_safety` via the `dL` loop invariant rule (`loop_invariant_rule`), together
  with compiling counterexamples to the literal printed equations
  (`same_longitudinal_safety_literal_false`, `same_longitudinal_safety_literal_eq1_false`) and
  a non-degenerate intended-domain witness.
- **Theorem 2 (Opposite Longitudinal Safety, `thm:rssopp`)**: proved in repaired form as
  `opp_longitudinal_safety`, together with `opp_longitudinal_safety_literal_init_vacuous`
  (showing literal Model 1 line 1's `x₁ - x₂` makes the opposite-direction precondition
  unsatisfiable), `opp_longitudinal_safety_literal_eq5_false` (disproving literal Eq. (5) with
  `v₂ + v_{2,ρ}` instead of `|v₂| + v_{2,ρ}`), and a non-degenerate witness.

## Main definitions

- `Papers.arxiv_2305_08812.sameLoopInv`: inductive loop invariant `J_s` for same-direction
  longitudinal safety.
- `Papers.arxiv_2305_08812.oppLoopInv`: inductive loop invariant `J_o` for opposite-direction
  longitudinal safety.

## Main results

- `Papers.arxiv_2305_08812.same_longitudinal_safety`: repaired Theorem 1 (`thm:rsssame`).
- `Papers.arxiv_2305_08812.same_longitudinal_safety_literal_false` and
  `Papers.arxiv_2305_08812.same_longitudinal_safety_literal_eq1_false`: counterexamples to
  literal printed Theorem 1 / Eq. (1).
- `Papers.arxiv_2305_08812.opp_longitudinal_safety`: repaired Theorem 2 (`thm:rssopp`).
- `Papers.arxiv_2305_08812.opp_longitudinal_safety_literal_init_vacuous` and
  `Papers.arxiv_2305_08812.opp_longitudinal_safety_literal_eq5_false`: vacuity / counterexample
  to literal printed Model 1 / Eq. (5).
-/

public section

namespace Papers.arxiv_2305_08812

section KinematicInequalities

private theorem hasDerivAt_gap (x1 x2 v1 v2 a1 a2 τ : ℝ) :
    HasDerivAt
      (fun s ↦ (x2 + v2 * s + (1 / 2) * a2 * s ^ 2) - (x1 + v1 * s + (1 / 2) * a1 * s ^ 2))
      ((v2 + a2 * τ) - (v1 + a1 * τ)) τ := by
  have hq : ∀ (x₀ v₀ a : ℝ),
      HasDerivAt (fun s ↦ x₀ + v₀ * s + (1 / 2) * a * s ^ 2) (v₀ + a * τ) τ := by
    intro x₀ v₀ a
    have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + v₀ * s) v₀ τ := by
      simpa using ((hasDerivAt_id τ).const_mul v₀).const_add x₀
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2) * a * s ^ 2) (a * τ) τ := by
      convert hsq.const_mul ((1 / 2) * a) using 1
      ring
    exact hlin.add hquad
  exact (hq x2 v2 a2).sub (hq x1 v1 a1)

private theorem no_collision_of_stopping_inv
    {x1 x2 v1 v2 a1 a2 amin amax r : ℝ}
    (hx : x1 ≤ x2) (hr : 0 ≤ r) (hamin : 0 < amin) (hle : amin ≤ amax)
    (hv2 : ∀ s ∈ Set.Icc 0 r, 0 ≤ v2 + a2 * s)
    (hinv : ∀ s ∈ Set.Icc 0 r,
      (x1 + v1 * s + (1 / 2) * a1 * s ^ 2) + (v1 + a1 * s) ^ 2 / (2 * amin) ≤
        (x2 + v2 * s + (1 / 2) * a2 * s ^ 2) + (v2 + a2 * s) ^ 2 / (2 * amax)) :
    x1 + v1 * r + (1 / 2) * a1 * r ^ 2 ≤ x2 + v2 * r + (1 / 2) * a2 * r ^ 2 := by
  by_contra hlt
  push Not at hlt
  let f : ℝ → ℝ := fun s ↦
    (x2 + v2 * s + (1 / 2) * a2 * s ^ 2) - (x1 + v1 * s + (1 / 2) * a1 * s ^ 2)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun s : ℝ ↦ x2 + v2 * s + (1 / 2) * a2 * s ^ 2) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2)))
    have h2 : Continuous (fun s : ℝ ↦ x1 + v1 * s + (1 / 2) * a1 * s ^ 2) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2)))
    exact h1.sub h2
  let S : Set ℝ := Set.Icc 0 r ∩ {s | 0 ≤ f s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hr⟩, by simp [f]; linarith⟩
  have hS_bdd : BddAbove S := ⟨r, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hfs₀_nn : 0 ≤ f s₀ := hs₀_mem.2
  have hs₀_lt : s₀ < r := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt'
    · exfalso
      have h0 : 0 ≤ f r := heq ▸ hfs₀_nn
      dsimp only [f] at h0
      linarith
    · exact hlt'
  have hneg_after : ∀ s ∈ Set.Ioc s₀ r, f s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
    have hle' : s ≤ s₀ := le_csSup hS_bdd hs_mem
    linarith [hs.1]
  have hf_deriv : ∀ τ ∈ Set.Ioo s₀ r,
      HasDerivAt f ((v2 + a2 * τ) - (v1 + a1 * τ)) τ :=
    fun τ _ ↦ hasDerivAt_gap x1 x2 v1 v2 a1 a2 τ
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun τ ↦ (v2 + a2 * τ) - (v1 + a1 * τ)) hs₀_lt hf_cont.continuousOn hf_deriv
  have hfr_neg : f r < 0 := by dsimp only [f]; linarith
  have hslope_neg : (f r - f s₀) / (r - s₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hv_lt : v2 + a2 * c < v1 + a1 * c := by linarith
  have hc_Icc : c ∈ Set.Icc 0 r := ⟨hs₀_mem.1.1.trans hc.1.le, hc.2.le⟩
  have hv2c : 0 ≤ v2 + a2 * c := hv2 c hc_Icc
  have hsq_lt : (v2 + a2 * c) ^ 2 < (v1 + a1 * c) ^ 2 := by nlinarith
  have hdiv_lt : (v2 + a2 * c) ^ 2 / (2 * amax) < (v1 + a1 * c) ^ 2 / (2 * amin) := by
    have h1 : (v2 + a2 * c) ^ 2 / (2 * amax) ≤ (v2 + a2 * c) ^ 2 / (2 * amin) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    have h2 : (v2 + a2 * c) ^ 2 / (2 * amin) < (v1 + a1 * c) ^ 2 / (2 * amin) :=
      div_lt_div_of_pos_right hsq_lt (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hfc_ge : (v1 + a1 * c) ^ 2 / (2 * amin) - (v2 + a2 * c) ^ 2 / (2 * amax) ≤ f c := by
    have hi := hinv c hc_Icc
    dsimp only [f]
    linarith
  have hfc_neg : f c < 0 := hneg_after c ⟨hc.1, hc.2.le⟩
  linarith

private theorem stopping_pos_car1_free_le
    {v1 a1 amin amax ρ t : ℝ}
    (hv1 : 0 ≤ v1) (ht0 : 0 ≤ t) (htρ : t ≤ ρ) (ha1 : a1 ≤ amax)
    (hv1t : 0 ≤ v1 + a1 * t) (hamin : 0 < amin) (hamax : 0 < amax) :
    v1 * t + (1 / 2) * a1 * t ^ 2 + (v1 + a1 * t) ^ 2 / (2 * amin) ≤
      v1 * ρ + (1 / 2) * amax * ρ ^ 2 + (v1 + ρ * amax) ^ 2 / (2 * amin) := by
  have h1 : v1 * t + (1 / 2) * a1 * t ^ 2 ≤ v1 * ρ + (1 / 2) * amax * ρ ^ 2 := by
    have ht2 : t ^ 2 ≤ ρ ^ 2 := by nlinarith
    have ha1t2 : a1 * t ^ 2 ≤ amax * ρ ^ 2 := by nlinarith
    nlinarith
  have hv_le : v1 + a1 * t ≤ v1 + ρ * amax := by nlinarith
  have hsq : (v1 + a1 * t) ^ 2 ≤ (v1 + ρ * amax) ^ 2 := by nlinarith
  have h2 : (v1 + a1 * t) ^ 2 / (2 * amin) ≤ (v1 + ρ * amax) ^ 2 / (2 * amin) :=
    div_le_div_of_nonneg_right hsq (by linarith)
  linarith

private theorem stopping_pos_car2_same_ge
    {v2 a2 amaxb t : ℝ}
    (hv2 : 0 ≤ v2) (ht0 : 0 ≤ t) (hv2t : 0 ≤ v2 + a2 * t)
    (ha2 : -amaxb ≤ a2) (hamaxb : 0 < amaxb) :
    v2 ^ 2 / (2 * amaxb) ≤
      v2 * t + (1 / 2) * a2 * t ^ 2 + (v2 + a2 * t) ^ 2 / (2 * amaxb) := by
  have hdisp : 0 ≤ v2 * t + (1 / 2) * a2 * t ^ 2 := by nlinarith
  have hfac : 0 ≤ 1 + a2 / amaxb := by
    have hdiv : -1 ≤ a2 / amaxb := by
      rw [le_div_iff₀ hamaxb]
      linarith
    linarith
  have hid :
      (v2 * t + (1 / 2) * a2 * t ^ 2 + (v2 + a2 * t) ^ 2 / (2 * amaxb)) -
        v2 ^ 2 / (2 * amaxb) =
      (v2 * t + (1 / 2) * a2 * t ^ 2) * (1 + a2 / amaxb) := by
    field_simp
    ring
  nlinarith [mul_nonneg hdisp hfac]

private theorem stopping_pos_car1_brake_le
    {v1 a1 amin t : ℝ}
    (hv1 : 0 ≤ v1) (ht0 : 0 ≤ t) (hv1t : 0 ≤ v1 + a1 * t)
    (ha1 : a1 ≤ -amin) (hamin : 0 < amin) :
    v1 * t + (1 / 2) * a1 * t ^ 2 + (v1 + a1 * t) ^ 2 / (2 * amin) ≤
      v1 ^ 2 / (2 * amin) := by
  have hdisp : 0 ≤ v1 * t + (1 / 2) * a1 * t ^ 2 := by nlinarith
  have hfac : 1 + a1 / amin ≤ 0 := by
    have hdiv : a1 / amin ≤ -1 := by
      rw [div_le_iff₀ hamin]
      linarith
    linarith
  have hid :
      (v1 * t + (1 / 2) * a1 * t ^ 2 + (v1 + a1 * t) ^ 2 / (2 * amin)) -
        v1 ^ 2 / (2 * amin) =
      (v1 * t + (1 / 2) * a1 * t ^ 2) * (1 + a1 / amin) := by
    field_simp
    ring
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hdisp hfac]

private theorem stopping_pos_car2_opp_brake_ge
    {v2 a2 amin t : ℝ}
    (hv2 : v2 ≤ 0) (ht0 : 0 ≤ t) (hv2t : v2 + a2 * t ≤ 0)
    (ha2 : amin ≤ a2) (hamin : 0 < amin) :
    -v2 ^ 2 / (2 * amin) ≤
      v2 * t + (1 / 2) * a2 * t ^ 2 - (v2 + a2 * t) ^ 2 / (2 * amin) := by
  have hdisp : v2 * t + (1 / 2) * a2 * t ^ 2 ≤ 0 := by nlinarith
  have hfac : 1 - a2 / amin ≤ 0 := by
    have hdiv : 1 ≤ a2 / amin := by
      rw [le_div_iff₀ hamin]
      linarith
    linarith
  have hid :
      (v2 * t + (1 / 2) * a2 * t ^ 2 - (v2 + a2 * t) ^ 2 / (2 * amin)) -
        (-v2 ^ 2 / (2 * amin)) =
      (v2 * t + (1 / 2) * a2 * t ^ 2) * (1 - a2 / amin) := by
    field_simp
    ring
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hdisp hfac]

end KinematicInequalities

section SameLongitudinalSafety

/-- Inductive loop invariant `J_s` for same-direction longitudinal safety (repairing the
`v₁²`-for-`v₂²` typo in proof prose on `main.tex:370, 782`):
`x₁ ≤ x₂ ∧ x₁ + v₁²/(2 a_minBrake) ≤ x₂ + v₂²/(2 a_maxBrake) ∧ paramBounds ∧ edc_s`. -/
def sameLoopInv : Formula RSSVar :=
  .and (.cmp .le (.var .x1) (.var .x2))
    (.and
      (.cmp .le
        (.add (.var .x1)
          (.div (.mul (.var .v1) (.var .v1)) (.mul (.lit 2) (.var .aMinBrake))))
        (.add (.var .x2)
          (.div (.mul (.var .v2) (.var .v2)) (.mul (.lit 2) (.var .aMaxBrake)))))
      (.and paramBounds edcSame))

/-- Semantic characterization of `sameLoopInv`. -/
theorem evalFormula_sameLoopInv (ω : State RSSVar) :
    evalFormula sameLoopInv ω ↔
      ω .x1 ≤ ω .x2 ∧
      ω .x1 + ω .v1 ^ 2 / (2 * ω .aMinBrake) ≤ ω .x2 + ω .v2 ^ 2 / (2 * ω .aMaxBrake) ∧
      (0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho) ∧
      (0 ≤ ω .v1 ∧ 0 ≤ ω .v2) := by
  simp only [sameLoopInv, evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_add,
    evalTerm_div, evalTerm_mul, evalTerm_lit, evalTerm_var, evalFormula_paramBounds,
    evalFormula_edcSame, sq]

/-- **Theorem 1 (Same Longitudinal Safety)** (`thm:rsssame`, `main.tex:366--376`, repaired):
Model 1 with repaired `safeDist_s` (including `ρ²`), `freeDriving_s` (Eq. (2)), repaired
`properResponse_s` (`a₂ ≥ -a_maxBrake`), and `edc_s` (Eq. (4)) is valid. -/
theorem same_longitudinal_safety :
    Formula.Valid
      (safetyTemplate safeDistSameTerm edcSame freeDrivingSame properResponseSame) := by
  apply safetyTemplate_valid_of_loop_invariant (J := sameLoopInv)
  · -- Init → J
    intro ω hinit
    rw [evalFormula_safetyInit, evalTerm_safeDistSameTerm, evalFormula_edcSame,
      safeDistSameVal_eq] at hinit
    rcases hinit with ⟨hx, hsd, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    rw [evalFormula_sameLoopInv]
    refine ⟨hx, ?_, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    have hsd_ge := le_trans (le_max_left _ _) hsd
    have hsq : ω .v1 ^ 2 / (2 * ω .aMinBrake) ≤
        (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith [mul_pos hrho hamax]
    have hterm : 0 ≤ ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 := by positivity
    linarith
  · -- J → (x₁ ≤ x₂)
    intro ω hJ
    rw [evalFormula_sameLoopInv] at hJ
    exact hJ.1
  · -- J → [ctrl ; motion]J
    intro ω hJ
    rw [evalFormula_sameLoopInv] at hJ
    rcases hJ with ⟨hx, hstop, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    rw [evalFormula_box]
    intro ν hbody
    rw [evalHP_safetyLoopBody_iff] at hbody
    rcases hbody with ⟨μ, hctrl, hode⟩
    rw [evalHP_kinematicsODE_iff] at hode
    rcases hode with ⟨r, hr, hdom, rfl⟩
    rw [evalHP_safetyCtrl_iff] at hctrl
    rcases hctrl with ⟨ξ, hbranch, hμt, hμ_ne_t⟩
    have hdom_split : ∀ s ∈ Set.Icc 0 r,
        0 ≤ μ .v1 + μ .a1 * s ∧ 0 ≤ μ .v2 + μ .a2 * s ∧ s ≤ μ .rho := by
      intro s hs
      have hd := hdom s hs
      simp only [evalFormula_and, evalFormula_edcSame, evalFormula_cmp, CmpOp.eval_le,
        evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
        kinematicsTrajectory_rho, hμt, zero_add] at hd
      exact ⟨hd.1.1, hd.1.2, hd.2⟩
    have hμ_params : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → μ v = ω v := by
      intro v h1 h2 h3
      rw [hμ_ne_t v h3]
      rcases hbranch with ⟨_, hfd⟩ | ⟨_, hpr⟩
      · exact (evalHP_freeDrivingSame_iff ω ξ).mp hfd |>.2.2 v h1 h2
      · exact (evalHP_properResponseSame_iff ω ξ).mp hpr |>.2.2 v h1 h2
    have hμx1 : μ .x1 = ω .x1 := hμ_params .x1 (by decide) (by decide) (by decide)
    have hμx2 : μ .x2 = ω .x2 := hμ_params .x2 (by decide) (by decide) (by decide)
    have hμv1 : μ .v1 = ω .v1 := hμ_params .v1 (by decide) (by decide) (by decide)
    have hμv2 : μ .v2 = ω .v2 := hμ_params .v2 (by decide) (by decide) (by decide)
    have hμamin : μ .aMinBrake = ω .aMinBrake :=
      hμ_params .aMinBrake (by decide) (by decide) (by decide)
    have hμamaxb : μ .aMaxBrake = ω .aMaxBrake :=
      hμ_params .aMaxBrake (by decide) (by decide) (by decide)
    have hμamax : μ .aMaxAccel = ω .aMaxAccel :=
      hμ_params .aMaxAccel (by decide) (by decide) (by decide)
    have hμrho : μ .rho = ω .rho := hμ_params .rho (by decide) (by decide) (by decide)
    have hstop_all : ∀ s ∈ Set.Icc 0 r,
        (μ .x1 + μ .v1 * s + (1 / 2) * μ .a1 * s ^ 2) +
          (μ .v1 + μ .a1 * s) ^ 2 / (2 * μ .aMinBrake) ≤
        (μ .x2 + μ .v2 * s + (1 / 2) * μ .a2 * s ^ 2) +
          (μ .v2 + μ .a2 * s) ^ 2 / (2 * μ .aMaxBrake) := by
      intro s hs
      have ⟨hv1s, hv2s, hsρ⟩ := hdom_split s hs
      rw [hμv1] at hv1s
      rw [hμv2] at hv2s
      rw [hμrho] at hsρ
      rw [hμx1, hμx2, hμv1, hμv2, hμamin, hμamaxb]
      rcases hbranch with ⟨hguard, hfd⟩ | ⟨_, hpr⟩
      · rw [evalTerm_safeDistSameTerm, safeDistSameVal_eq] at hguard
        rw [evalHP_freeDrivingSame_iff] at hfd
        rcases hfd with ⟨⟨_, ha1_le⟩, ⟨ha2_ge, _⟩, _⟩
        have hμa1 : μ .a1 ≤ ω .aMaxAccel := by rw [hμ_ne_t .a1 (by decide)]; exact ha1_le
        have hμa2 : -ω .aMaxBrake ≤ μ .a2 := by rw [hμ_ne_t .a2 (by decide)]; exact ha2_ge
        have hc1 := stopping_pos_car1_free_le hv1 hs.1 hsρ hμa1 hv1s hamin hamax
        have hc2 := stopping_pos_car2_same_ge hv2 hs.1 hv2s hμa2 (lt_trans hamin hlt)
        have hsd_ge := le_trans (le_max_left _ _) hguard
        linarith
      · rw [evalHP_properResponseSame_iff] at hpr
        rcases hpr with ⟨ha1, ha2, _⟩
        have hμa1 : μ .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ μ .a1 = 0) := by
          rw [hμ_ne_t .a1 (by decide)]; exact ha1
        have hμa2 : -ω .aMaxBrake ≤ μ .a2 ∨ (ω .v2 = 0 ∧ μ .a2 = 0) := by
          rw [hμ_ne_t .a2 (by decide)]; exact ha2
        have hc1 : ω .v1 * s + (1 / 2) * μ .a1 * s ^ 2 +
            (ω .v1 + μ .a1 * s) ^ 2 / (2 * ω .aMinBrake) ≤
            ω .v1 ^ 2 / (2 * ω .aMinBrake) := by
          rcases hμa1 with hbrake | ⟨hv10, ha10⟩
          · exact stopping_pos_car1_brake_le hv1 hs.1 hv1s hbrake hamin
          · simp [hv10, ha10]
        have hc2 : ω .v2 ^ 2 / (2 * ω .aMaxBrake) ≤
            ω .v2 * s + (1 / 2) * μ .a2 * s ^ 2 +
              (ω .v2 + μ .a2 * s) ^ 2 / (2 * ω .aMaxBrake) := by
          rcases hμa2 with hge | ⟨hv20, ha20⟩
          · exact stopping_pos_car2_same_ge hv2 hs.1 hv2s hge (lt_trans hamin hlt)
          · simp [hv20, ha20]
        linarith
    have hxr : μ .x1 + μ .v1 * r + (1 / 2) * μ .a1 * r ^ 2 ≤
        μ .x2 + μ .v2 * r + (1 / 2) * μ .a2 * r ^ 2 :=
      no_collision_of_stopping_inv (by rw [hμx1, hμx2]; exact hx) hr
        (by rw [hμamin]; exact hamin) (by rw [hμamin, hμamaxb]; exact hlt.le)
        (fun s hs ↦ (hdom_split s hs).2.1) hstop_all
    rw [evalFormula_sameLoopInv]
    simp only [kinematicsTrajectory_x1, kinematicsTrajectory_x2, kinematicsTrajectory_v1,
      kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake, kinematicsTrajectory_aMaxBrake,
      kinematicsTrajectory_aMaxAccel, kinematicsTrajectory_rho]
    refine ⟨hxr, hstop_all r ⟨hr, le_rfl⟩, ?_, ?_⟩
    · rw [hμamin, hμamaxb, hμamax, hμrho]
      exact ⟨hamin, hlt, hamax, hrho⟩
    · exact ⟨(hdom_split r ⟨hr, le_rfl⟩).1, (hdom_split r ⟨hr, le_rfl⟩).2.1⟩

private theorem same_literal_eq1_collision_trace
    {pr : HP RSSVar}
    (hpr2 : evalHP pr (mkRSSState 4 6 4 0 2 (-3) 2 2 3 2 2 0)
      (mkRSSState 4 6 4 0 (-2) 0 2 2 3 2 2 0)) :
    ∃ ν,
      evalHP (.star (safetyLoopBody safeDistSameLiteralTerm edcSame freeDrivingSame pr))
        (mkRSSState 0 0 0 6 0 0 0 2 3 2 2 0) ν ∧
      ν .x2 < ν .x1 := by
  let ω₀ : State RSSVar := mkRSSState 0 0 0 6 0 0 0 2 3 2 2 0
  let μ₁ : State RSSVar := mkRSSState 0 0 0 6 2 (-3) 0 2 3 2 2 0
  let ω₁ : State RSSVar := kinematicsTrajectory μ₁ 2
  have hstep1 : evalHP (safetyLoopBody safeDistSameLiteralTerm edcSame freeDrivingSame pr)
      ω₀ ω₁ := by
    rw [evalHP_safetyLoopBody_iff]
    refine ⟨μ₁, ?_, ?_⟩
    · rw [evalHP_safetyCtrl_iff]
      refine ⟨μ₁, Or.inl ⟨?_, ?_⟩, by simp [μ₁], fun _ _ ↦ rfl⟩
      · rw [evalTerm_safeDistSameLiteralTerm, safeDistSameLiteralVal_eq]
        simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
          mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
        norm_num
      · rw [evalHP_freeDrivingSame_iff]
        refine ⟨by simp [ω₀, μ₁]; norm_num, by simp [ω₀, μ₁]; norm_num, ?_⟩
        intro v hv1 hv2
        cases v <;> simp_all [ω₀, μ₁]
    · rw [evalHP_kinematicsODE_iff]
      refine ⟨2, by norm_num, ?_, rfl⟩
      intro τ hτ
      simp only [evalFormula_and, evalFormula_edcSame, evalFormula_cmp, CmpOp.eval_le,
        evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
        kinematicsTrajectory_rho, μ₁, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2,
        mkRSSState_t, mkRSSState_rho]
      exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by linarith [hτ.2]⟩
  let ξ₂ : State RSSVar := mkRSSState 4 6 4 0 (-2) 0 2 2 3 2 2 0
  let μ₂ : State RSSVar := mkRSSState 4 6 4 0 (-2) 0 0 2 3 2 2 0
  let ω₂ : State RSSVar := kinematicsTrajectory μ₂ 2
  have hω₁_eq : ω₁ = mkRSSState 4 6 4 0 2 (-3) 2 2 3 2 2 0 := by
    funext v
    cases v <;> simp [ω₁, μ₁] <;> norm_num
  have hstep2 : evalHP (safetyLoopBody safeDistSameLiteralTerm edcSame freeDrivingSame pr)
      ω₁ ω₂ := by
    rw [hω₁_eq, evalHP_safetyLoopBody_iff]
    refine ⟨μ₂, ?_, ?_⟩
    · rw [evalHP_safetyCtrl_iff]
      refine ⟨ξ₂, Or.inr ⟨?_, hpr2⟩, by simp [μ₂], ?_⟩
      · rw [evalTerm_safeDistSameLiteralTerm, safeDistSameLiteralVal_eq]
        simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
          mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
        norm_num
      · intro y hy
        cases y <;> simp_all [ξ₂, μ₂]
    · rw [evalHP_kinematicsODE_iff]
      refine ⟨2, by norm_num, ?_, rfl⟩
      intro τ hτ
      simp only [evalFormula_and, evalFormula_edcSame, evalFormula_cmp, CmpOp.eval_le,
        evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
        kinematicsTrajectory_rho, μ₂, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2,
        mkRSSState_t, mkRSSState_rho]
      exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by linarith [hτ.2]⟩
  refine ⟨ω₂, evalHP_star_tail (evalHP_star_single hstep1) hstep2, ?_⟩
  simp only [ω₂, μ₂, kinematicsTrajectory_x1, kinematicsTrajectory_x2, mkRSSState_x1,
    mkRSSState_x2, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2]
  norm_num

/-- Concrete integer counterexample to literal printed Theorem 1 (`main.tex:308, 351, 361`):
with `a_minBrake = 2`, `a_maxBrake = 3`, `a_maxAccel = 2`, `ρ = 2`, `x₁ = x₂ = 0`, `v₁ = 0`,
`v₂ = 6`, every literal precondition holds (including `safeDist_s^{lit}(0, 6) = 0 ≤ x₁ - x₂`),
yet two loop iterations reach `x₁ = 8 > 6 = x₂`. -/
theorem same_longitudinal_safety_literal_false :
    ¬ Formula.Valid
      (safetyTemplateLiteral safeDistSameLiteralTerm edcSame
        freeDrivingSame properResponseSameLiteral) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 0 0 6 0 0 0 2 3 2 2 0
  have h0 := (evalFormula_safetyTemplateLiteral _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (safetyInitLiteral safeDistSameLiteralTerm edcSame) ω₀ := by
    rw [evalFormula_safetyInitLiteral, evalTerm_safeDistSameLiteralTerm,
      safeDistSameLiteralVal_eq, evalFormula_edcSame]
    simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
      mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
    norm_num
  have hpr2 : evalHP properResponseSameLiteral
      (mkRSSState 4 6 4 0 2 (-3) 2 2 3 2 2 0) (mkRSSState 4 6 4 0 (-2) 0 2 2 3 2 2 0) := by
    rw [evalHP_properResponseSameLiteral_iff]
    refine ⟨Or.inl (by simp), Or.inr ⟨by simp, by simp⟩, ?_⟩
    intro v hv1 hv2
    cases v <;> simp_all
  obtain ⟨ν, hreach, hcoll⟩ := same_literal_eq1_collision_trace hpr2
  linarith [h0 hinit ν hreach]

/-- Counterexample showing that literal Eq. (1) (missing `ρ²`) still violates same-direction
safety even after repairing Model 1's `x₂ - x₁` and Eq. (3)'s `a₂ ≥ -a_maxBrake`. -/
theorem same_longitudinal_safety_literal_eq1_false :
    ¬ Formula.Valid
      (safetyTemplate safeDistSameLiteralTerm edcSame freeDrivingSame properResponseSame) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 0 0 6 0 0 0 2 3 2 2 0
  have h0 := (evalFormula_safetyTemplate _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (safetyInit safeDistSameLiteralTerm edcSame) ω₀ := by
    rw [evalFormula_safetyInit, evalTerm_safeDistSameLiteralTerm,
      safeDistSameLiteralVal_eq, evalFormula_edcSame]
    simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
      mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
    norm_num
  have hpr2 : evalHP properResponseSame
      (mkRSSState 4 6 4 0 2 (-3) 2 2 3 2 2 0) (mkRSSState 4 6 4 0 (-2) 0 2 2 3 2 2 0) := by
    rw [evalHP_properResponseSame_iff]
    refine ⟨Or.inl (by simp), Or.inr ⟨by simp, by simp⟩, ?_⟩
    intro v hv1 hv2
    cases v <;> simp_all
  obtain ⟨ν, hreach, hcoll⟩ := same_literal_eq1_collision_trace hpr2
  linarith [h0 hinit ν hreach]

/-- Non-degenerate intended-domain joint-hypothesis witness for `same_longitudinal_safety`
(`x₁ < x₂`, `v₁ > 0`, `v₂ > 0`). -/
theorem same_longitudinal_safety_init_nonvacuous :
    ∃ ω : State RSSVar,
      evalFormula (safetyInit safeDistSameTerm edcSame) ω ∧
      ω .x1 < ω .x2 ∧ 0 < ω .v1 ∧ 0 < ω .v2 := by
  refine ⟨mkRSSState 0 50 4 2 0 0 0 1 2 1 1 0, ?_, by simp, by simp, by simp⟩
  rw [evalFormula_safetyInit, evalTerm_safeDistSameTerm, safeDistSameVal_eq, evalFormula_edcSame]
  simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
    mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
  norm_num

end SameLongitudinalSafety

section OppositeLongitudinalSafety

/-- Inductive loop invariant `J_o` for opposite-direction longitudinal safety (`main.tex:402,
839`): `x₁ ≤ x₂ ∧ x₁ + v₁²/(2 a_minBrake) ≤ x₂ - v₂²/(2 a_minBrake) ∧ paramBounds ∧ edc_o`. -/
def oppLoopInv : Formula RSSVar :=
  .and (.cmp .le (.var .x1) (.var .x2))
    (.and
      (.cmp .le
        (.add (.var .x1)
          (.div (.mul (.var .v1) (.var .v1)) (.mul (.lit 2) (.var .aMinBrake))))
        (.sub (.var .x2)
          (.div (.mul (.var .v2) (.var .v2)) (.mul (.lit 2) (.var .aMinBrake)))))
      (.and paramBounds edcOpp))

/-- Semantic characterization of `oppLoopInv`. -/
theorem evalFormula_oppLoopInv (ω : State RSSVar) :
    evalFormula oppLoopInv ω ↔
      ω .x1 ≤ ω .x2 ∧
      ω .x1 + ω .v1 ^ 2 / (2 * ω .aMinBrake) ≤ ω .x2 - ω .v2 ^ 2 / (2 * ω .aMinBrake) ∧
      (0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho) ∧
      (0 ≤ ω .v1 ∧ ω .v2 ≤ 0) := by
  simp only [oppLoopInv, evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_add,
    evalTerm_sub, evalTerm_div, evalTerm_mul, evalTerm_lit, evalTerm_var,
    evalFormula_paramBounds, evalFormula_edcOpp, sq]

/-- **Theorem 2 (Opposite Longitudinal Safety)** (`thm:rssopp`, `main.tex:398--405`, repaired):
Model 1 with repaired `safeDist_o` (using `|v₂| + v_{2,ρ}`), `freeDriving_o` (Eq. (6)),
`properResponse_o` (Eq. (7)), and `edc_o` (Eq. (8)) is valid. -/
theorem opp_longitudinal_safety :
    Formula.Valid
      (safetyTemplate safeDistOppTerm edcOpp freeDrivingOpp properResponseOpp) := by
  apply safetyTemplate_valid_of_loop_invariant (J := oppLoopInv)
  · -- Init → J
    intro ω hinit
    rw [evalFormula_safetyInit, evalTerm_safeDistOppTerm, evalFormula_edcOpp] at hinit
    rcases hinit with ⟨hx, hsd, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    rw [safeDistOppVal_of_nonpos hv2] at hsd
    rw [evalFormula_oppLoopInv]
    refine ⟨hx, ?_, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    have hv2_neg : 0 ≤ -ω .v2 := by linarith
    have hsq1 : ω .v1 ^ 2 / (2 * ω .aMinBrake) ≤
        (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith [mul_pos hrho hamax]
    have hsq2 : ω .v2 ^ 2 / (2 * ω .aMinBrake) ≤
        (-ω .v2 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith [mul_pos hrho hamax]
    have hterm1 : 0 ≤ ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 := by positivity
    have hterm2 : 0 ≤ (-ω .v2) * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 := by positivity
    linarith
  · -- J → (x₁ ≤ x₂)
    intro ω hJ
    rw [evalFormula_oppLoopInv] at hJ
    exact hJ.1
  · -- J → [ctrl ; motion]J
    intro ω hJ
    rw [evalFormula_oppLoopInv] at hJ
    rcases hJ with ⟨_, hstop, ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
    rw [evalFormula_box]
    intro ν hbody
    rw [evalHP_safetyLoopBody_iff] at hbody
    rcases hbody with ⟨μ, hctrl, hode⟩
    rw [evalHP_kinematicsODE_iff] at hode
    rcases hode with ⟨r, hr, hdom, rfl⟩
    rw [evalHP_safetyCtrl_iff] at hctrl
    rcases hctrl with ⟨ξ, hbranch, hμt, hμ_ne_t⟩
    have hdom_r := hdom r ⟨hr, le_rfl⟩
    simp only [evalFormula_and, evalFormula_edcOpp, evalFormula_cmp, CmpOp.eval_le,
      evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
      kinematicsTrajectory_rho, hμt, zero_add] at hdom_r
    rcases hdom_r with ⟨⟨hv1r, hv2r⟩, hrρ⟩
    have hμ_params : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → μ v = ω v := by
      intro v h1 h2 h3
      rw [hμ_ne_t v h3]
      rcases hbranch with ⟨_, hfd⟩ | ⟨_, hpr⟩
      · exact (evalHP_freeDrivingOpp_iff ω ξ).mp hfd |>.2.2 v h1 h2
      · exact (evalHP_properResponseOpp_iff ω ξ).mp hpr |>.2.2 v h1 h2
    have hμx1 : μ .x1 = ω .x1 := hμ_params .x1 (by decide) (by decide) (by decide)
    have hμx2 : μ .x2 = ω .x2 := hμ_params .x2 (by decide) (by decide) (by decide)
    have hμv1 : μ .v1 = ω .v1 := hμ_params .v1 (by decide) (by decide) (by decide)
    have hμv2 : μ .v2 = ω .v2 := hμ_params .v2 (by decide) (by decide) (by decide)
    have hμamin : μ .aMinBrake = ω .aMinBrake :=
      hμ_params .aMinBrake (by decide) (by decide) (by decide)
    have hμamaxb : μ .aMaxBrake = ω .aMaxBrake :=
      hμ_params .aMaxBrake (by decide) (by decide) (by decide)
    have hμamax : μ .aMaxAccel = ω .aMaxAccel :=
      hμ_params .aMaxAccel (by decide) (by decide) (by decide)
    have hμrho : μ .rho = ω .rho := hμ_params .rho (by decide) (by decide) (by decide)
    rw [hμv1] at hv1r
    rw [hμv2] at hv2r
    rw [hμrho] at hrρ
    have hstop' :
        (ω .x1 + ω .v1 * r + (1 / 2) * μ .a1 * r ^ 2) +
          (ω .v1 + μ .a1 * r) ^ 2 / (2 * ω .aMinBrake) ≤
        (ω .x2 + ω .v2 * r + (1 / 2) * μ .a2 * r ^ 2) -
          (ω .v2 + μ .a2 * r) ^ 2 / (2 * ω .aMinBrake) := by
      rcases hbranch with ⟨hguard, hfd⟩ | ⟨_, hpr⟩
      · rw [evalTerm_safeDistOppTerm, safeDistOppVal_of_nonpos hv2] at hguard
        rw [evalHP_freeDrivingOpp_iff] at hfd
        rcases hfd with ⟨⟨_, ha1_le⟩, ⟨ha2_ge, _⟩, _⟩
        have hμa1 : μ .a1 ≤ ω .aMaxAccel := by rw [hμ_ne_t .a1 (by decide)]; exact ha1_le
        have hμa2 : -ω .aMaxAccel ≤ μ .a2 := by rw [hμ_ne_t .a2 (by decide)]; exact ha2_ge
        have hc1 := stopping_pos_car1_free_le hv1 hr hrρ hμa1 hv1r hamin hamax
        have hc2 := stopping_pos_car1_free_le (v1 := -ω .v2) (a1 := -μ .a2)
          (by linarith) hr hrρ (by linarith) (by linarith) hamin hamax
        have hc2' :
            -(ω .v2 * r + (1 / 2) * μ .a2 * r ^ 2) +
              (ω .v2 + μ .a2 * r) ^ 2 / (2 * ω .aMinBrake) ≤
            (-ω .v2) * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
              (-ω .v2 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by
          convert hc2 using 1
          ring
        linarith
      · rw [evalHP_properResponseOpp_iff] at hpr
        rcases hpr with ⟨ha1, ha2, _⟩
        have hμa1 : μ .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ μ .a1 = 0) := by
          rw [hμ_ne_t .a1 (by decide)]; exact ha1
        have hμa2 : ω .aMinBrake ≤ μ .a2 ∨ (ω .v2 = 0 ∧ μ .a2 = 0) := by
          rw [hμ_ne_t .a2 (by decide)]; exact ha2
        have hc1 : ω .v1 * r + (1 / 2) * μ .a1 * r ^ 2 +
            (ω .v1 + μ .a1 * r) ^ 2 / (2 * ω .aMinBrake) ≤
            ω .v1 ^ 2 / (2 * ω .aMinBrake) := by
          rcases hμa1 with hbrake | ⟨hv10, ha10⟩
          · exact stopping_pos_car1_brake_le hv1 hr hv1r hbrake hamin
          · simp [hv10, ha10]
        have hc2 : -(ω .v2 ^ 2 / (2 * ω .aMinBrake)) ≤
            ω .v2 * r + (1 / 2) * μ .a2 * r ^ 2 -
              (ω .v2 + μ .a2 * r) ^ 2 / (2 * ω .aMinBrake) := by
          rcases hμa2 with hbrake | ⟨hv20, ha20⟩
          · rw [← neg_div]
            exact stopping_pos_car2_opp_brake_ge hv2 hr hv2r hbrake hamin
          · simp [hv20, ha20]
        linarith
    have hsq1_nn : 0 ≤ (ω .v1 + μ .a1 * r) ^ 2 / (2 * ω .aMinBrake) := by positivity
    have hsq2_nn : 0 ≤ (ω .v2 + μ .a2 * r) ^ 2 / (2 * ω .aMinBrake) := by positivity
    rw [evalFormula_oppLoopInv]
    simp only [kinematicsTrajectory_x1, kinematicsTrajectory_x2, kinematicsTrajectory_v1,
      kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake, kinematicsTrajectory_aMaxBrake,
      kinematicsTrajectory_aMaxAccel, kinematicsTrajectory_rho,
      hμx1, hμx2, hμv1, hμv2, hμamin, hμamaxb, hμamax, hμrho]
    exact ⟨by linarith, hstop', ⟨hamin, hlt, hamax, hrho⟩, ⟨hv1r, hv2r⟩⟩

/-- Literal Model 1 line 1 (`safeDist_o ≤ x₁ - x₂` alongside `x₁ ≤ x₂`) is unsatisfiable in the
opposite-direction case because `safeDist_o^{lit} > 0` whenever `paramBounds ∧ edc_o` holds. -/
theorem opp_longitudinal_safety_literal_init_vacuous (ω : State RSSVar) :
    ¬ evalFormula (safetyInitLiteral safeDistOppLiteralTerm edcOpp) ω := by
  intro hinit
  rw [evalFormula_safetyInitLiteral, evalTerm_safeDistOppLiteralTerm, evalFormula_edcOpp] at hinit
  rcases hinit with ⟨hx, hsd, ⟨hamin, _, hamax, hrho⟩, ⟨hv1, hv2⟩⟩
  rw [safeDistOppLiteralVal_of_nonpos hv2] at hsd
  have h1 : 0 < ((ω .v1 + (ω .v1 + ω .rho * ω .aMaxAccel)) / 2) * ω .rho := by
    have hmul : 0 < ω .rho * ω .aMaxAccel := mul_pos hrho hamax
    nlinarith
  have h2 : 0 ≤ (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by positivity
  have h3 : 0 < ((ω .v2 + (-ω .v2 + ω .rho * ω .aMaxAccel)) / 2) * ω .rho := by
    have hmul : 0 < ω .rho * ω .aMaxAccel := mul_pos hrho hamax
    nlinarith
  have h4 : 0 ≤ (-ω .v2 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by positivity
  linarith

/-- Concrete counterexample to literal Eq. (5) (`main.tex:385`, writing `v₂ + v_{2,ρ}` instead
of `|v₂| + v_{2,ρ}`) after fixing Model 1 line 1 to `x₂ - x₁`: with `a_minBrake = 1`,
`a_maxBrake = 2`, `a_maxAccel = 1`, `ρ = 2`, `x₁ = 0`, `x₂ = 21/2`, `v₁ = 0`, `v₂ = -1`, two
loop iterations reach `x₁ = 4 > 5/2 = x₂`. -/
theorem opp_longitudinal_safety_literal_eq5_false :
    ¬ Formula.Valid
      (safetyTemplate safeDistOppLiteralTerm edcOpp freeDrivingOpp properResponseOpp) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 (21 / 2) 0 (-1) 0 0 0 1 2 1 2 0
  have h0 := (evalFormula_safetyTemplate _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (safetyInit safeDistOppLiteralTerm edcOpp) ω₀ := by
    rw [evalFormula_safetyInit, evalTerm_safeDistOppLiteralTerm,
      safeDistOppLiteralVal_of_nonpos (by simp [ω₀]), evalFormula_edcOpp]
    simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
      mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
    norm_num
  let μ₁ : State RSSVar := mkRSSState 0 (21 / 2) 0 (-1) 1 (-1) 0 1 2 1 2 0
  let ω₁ : State RSSVar := kinematicsTrajectory μ₁ 2
  have hstep1 : evalHP
      (safetyLoopBody safeDistOppLiteralTerm edcOpp freeDrivingOpp properResponseOpp) ω₀ ω₁ := by
    rw [evalHP_safetyLoopBody_iff]
    refine ⟨μ₁, ?_, ?_⟩
    · rw [evalHP_safetyCtrl_iff]
      refine ⟨μ₁, Or.inl ⟨?_, ?_⟩, by simp [μ₁], fun _ _ ↦ rfl⟩
      · rw [evalTerm_safeDistOppLiteralTerm, safeDistOppLiteralVal_of_nonpos (by simp [ω₀])]
        simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
          mkRSSState_aMinBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
        norm_num
      · rw [evalHP_freeDrivingOpp_iff]
        refine ⟨by simp [ω₀, μ₁]; norm_num, by simp [ω₀, μ₁]; norm_num, ?_⟩
        intro v hv1 hv2
        cases v <;> simp_all [ω₀, μ₁]
    · rw [evalHP_kinematicsODE_iff]
      refine ⟨2, by norm_num, ?_, rfl⟩
      intro τ hτ
      simp only [evalFormula_and, evalFormula_edcOpp, evalFormula_cmp, CmpOp.eval_le,
        evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
        kinematicsTrajectory_rho, μ₁, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2,
        mkRSSState_t, mkRSSState_rho]
      exact ⟨⟨by linarith [hτ.1], by linarith [hτ.1]⟩, by linarith [hτ.2]⟩
  let ξ₂ : State RSSVar := mkRSSState 2 (13 / 2) 2 (-3) (-1) 1 2 1 2 1 2 0
  let μ₂ : State RSSVar := mkRSSState 2 (13 / 2) 2 (-3) (-1) 1 0 1 2 1 2 0
  let ω₂ : State RSSVar := kinematicsTrajectory μ₂ 2
  have hω₁_eq : ω₁ = mkRSSState 2 (13 / 2) 2 (-3) 1 (-1) 2 1 2 1 2 0 := by
    funext v
    cases v <;> simp [ω₁, μ₁] <;> norm_num
  have hstep2 : evalHP
      (safetyLoopBody safeDistOppLiteralTerm edcOpp freeDrivingOpp properResponseOpp) ω₁ ω₂ := by
    rw [hω₁_eq, evalHP_safetyLoopBody_iff]
    refine ⟨μ₂, ?_, ?_⟩
    · rw [evalHP_safetyCtrl_iff]
      refine ⟨ξ₂, Or.inr ⟨?_, ?_⟩, by simp [μ₂], ?_⟩
      · rw [evalTerm_safeDistOppLiteralTerm, safeDistOppLiteralVal_of_nonpos (by norm_num)]
        simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
          mkRSSState_aMinBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
        norm_num
      · rw [evalHP_properResponseOpp_iff]
        refine ⟨Or.inl (by simp [ξ₂]), Or.inl (by simp [ξ₂]), ?_⟩
        intro v hv1 hv2
        cases v <;> simp_all [ξ₂]
      · intro y hy
        cases y <;> simp_all [ξ₂, μ₂]
    · rw [evalHP_kinematicsODE_iff]
      refine ⟨2, by norm_num, ?_, rfl⟩
      intro τ hτ
      simp only [evalFormula_and, evalFormula_edcOpp, evalFormula_cmp, CmpOp.eval_le,
        evalTerm_var, kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_t,
        kinematicsTrajectory_rho, μ₂, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2,
        mkRSSState_t, mkRSSState_rho]
      exact ⟨⟨by linarith [hτ.2], by linarith [hτ.2]⟩, by linarith [hτ.2]⟩
  have hreach := evalHP_star_tail (evalHP_star_single hstep1) hstep2
  have hsafe := h0 hinit ω₂ hreach
  simp only [ω₂, μ₂, kinematicsTrajectory_x1, kinematicsTrajectory_x2, mkRSSState_x1,
    mkRSSState_x2, mkRSSState_v1, mkRSSState_v2, mkRSSState_a1, mkRSSState_a2] at hsafe
  norm_num at hsafe

/-- Non-degenerate intended-domain joint-hypothesis witness for `opp_longitudinal_safety`
(`x₁ < x₂`, `v₁ > 0`, `v₂ < 0`). -/
theorem opp_longitudinal_safety_init_nonvacuous :
    ∃ ω : State RSSVar,
      evalFormula (safetyInit safeDistOppTerm edcOpp) ω ∧
      ω .x1 < ω .x2 ∧ 0 < ω .v1 ∧ ω .v2 < 0 := by
  refine ⟨mkRSSState 0 50 2 (-2) 0 0 0 1 2 1 1 0, ?_, by simp, by simp, by simp⟩
  rw [evalFormula_safetyInit, evalTerm_safeDistOppTerm,
    safeDistOppVal_of_nonpos (by norm_num), evalFormula_edcOpp]
  simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
    mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
  norm_num

end OppositeLongitudinalSafety

end Papers.arxiv_2305_08812
