module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_11427.CompressibleEuler

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact 1D Ideal-Gas Riemann Solver and Parametrized Sod-to-Blast Sweep

This module formalizes under standard Lean axioms the exact star-region solution of the 1D
unsteady compressible Euler Riemann problem with quiescent initial velocities (`v_L = v_R = 0`),
certified rational shock-speed and density-jump brackets for the Sod (`μ = 0`) and
Woodward–Colella-type blast (`μ = 1`) endpoints, and the `(N + 2)`-stage Sod-to-blast Riemann
parameter sweep schedule (including its `125`-sample specialization) from Huang, Naudet, and Zahr
(`arXiv:2304.11427v1`).

## Main declarations

- **Exact star-region Riemann pressure function and uniqueness**:
  `eulerRiemannPressureFn`, `strictMonoOn_eulerRiemannPressureFn`,
  `continuousOn_eulerRiemannPressureFn`, `eulerRiemannPressureFn_PR_neg`,
  `eulerRiemannPressureFn_PL_pos`, `existsUnique_eulerRiemannStarPressure`,
  `eulerRiemannStarPressure`, `eulerRiemannStarPressure_spec`,
  `eulerRiemannStarPressure_mem_Ioo_of_sign`.
- **Star-region wave states and exact space-time Rankine–Hugoniot jump law**:
  `eulerRiemannShockMach`, `eulerRiemannShockSpeed`, `eulerRiemannPostShockDensity`,
  `eulerRiemannStarVelocity`, `eulerRiemannStarLeftDensity`, `eulerRiemannRightState`,
  `eulerRiemannStarRightState`, `eulerRiemannStarLeftState`, `one_lt_eulerRiemannShockMach`,
  `normalShockPressureRatio_eulerRiemannShockMach`,
  `normalShockDensityRatio_eulerRiemannShockMach`, `eulerRiemannShockSpeed_sq`,
  `eulerRiemannStarVelocity_eq_rightShock`, `eulerRiemannStarVelocity_eq_leftRarefaction`,
  `eulerRiemannStarRightState_isSpaceTimeRankineHugoniot`,
  `eulerRiemannContact_pressure_velocity_eq`.
- **Certified Sod (`μ = 0`) and blast (`μ = 1`) numerical benchmarks**:
  `sod_eulerRiemannStarPressure_mem_Ioo`, `sod_eulerRiemannShockSpeed_mem_Ioo`,
  `sod_eulerRiemannDensityRatio_mem_Ioo`, `blast_eulerRiemannStarPressure_mem_Ioo`,
  `blast_eulerRiemannShockSpeed_mem_Ioo`, `blast_eulerRiemannDensityRatio_mem_Ioo`,
  `sod_lt_blast_shockSpeed_and_densityRatio`.
- **Parametrized Sod-to-blast space-time Riemann sweep schedule**:
  `sodBlastSchedule`, `sodBlastSchedule_admissible`, `sodBlastSchedule_endpoints`,
  `sodBlastSchedule_starRegion_properties`, `sodBlastSchedule_125_starRegion_properties`.

## Source correspondence

- `arXiv:2304.11427v1`, `numexp.tex`:
  - Section 5.2: parametrized Sod-to-blast 1D
    unsteady Euler Riemann sweep, exact star-region pressure, shock speed, and density jump
    benchmarks (`1.75` and `≈ 2` at `μ = 0`; `5.3` and `5.7` at `μ = 1`), and uniform sweep over
    `125` parameter samples in `[0, 1]`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. Exact Star-Region Pressure Function and Unique Star Pressure -/

/-- Exact star-region velocity-matching function for a 1D ideal-gas Riemann problem with quiescent
initial velocities `v_L = v_R = 0`, left rarefaction, and right shock (`P_R < P_L`). -/
noncomputable def eulerRiemannPressureFn (γ ρL PL ρR PR p : ℝ) : ℝ :=
  2 * soundSpeed γ ρL PL / (γ - 1) * ((p / PL) ^ ((γ - 1) / (2 * γ)) - 1) +
    (p - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (p + (γ - 1) / (γ + 1) * PR))

lemma eulerRiemannPressureFn_def (γ ρL PL ρR PR p : ℝ) :
    eulerRiemannPressureFn γ ρL PL ρR PR p =
      2 * soundSpeed γ ρL PL / (γ - 1) * ((p / PL) ^ ((γ - 1) / (2 * γ)) - 1) +
        (p - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (p + (γ - 1) / (γ + 1) * PR)) := by
  rfl

/-- Strict monotonicity of `eulerRiemannPressureFn γ ρL PL ρR PR` on `Set.Ici PR` for `1 < γ`
and positive initial primitive states. -/
theorem strictMonoOn_eulerRiemannPressureFn {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) :
    StrictMonoOn (eulerRiemannPressureFn γ ρL PL ρR PR) (Set.Ici PR) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [Set.mem_Ici] at hp₁ hp₂
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hcL : 0 < soundSpeed γ ρL PL := soundSpeed_pos hγ0 hρL hPL
  have hα : 0 < (γ - 1) / (2 * γ) := div_pos hγ1 (by positivity)
  have hA : 0 < 2 / ((γ + 1) * ρR) := by positivity
  have hB : 0 < (γ - 1) / (γ + 1) * PR := by positivity
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le hPR hp₁
  have hp₂_pos : 0 < p₂ := lt_trans hp₁_pos hp
  have hpow : (p₁ / PL) ^ ((γ - 1) / (2 * γ)) < (p₂ / PL) ^ ((γ - 1) / (2 * γ)) :=
    Real.rpow_lt_rpow (div_nonneg hp₁_pos.le hPL.le) (div_lt_div_of_pos_right hp hPL) hα
  have hleft :
      2 * soundSpeed γ ρL PL / (γ - 1) * ((p₁ / PL) ^ ((γ - 1) / (2 * γ)) - 1) <
        2 * soundSpeed γ ρL PL / (γ - 1) * ((p₂ / PL) ^ ((γ - 1) / (2 * γ)) - 1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hpow 1) (div_pos (mul_pos two_pos hcL) hγ1)
  let A : ℝ := 2 / ((γ + 1) * ρR)
  let B : ℝ := (γ - 1) / (γ + 1) * PR
  let g₁ : ℝ := (p₁ - PR) * Real.sqrt (A / (p₁ + B))
  let g₂ : ℝ := (p₂ - PR) * Real.sqrt (A / (p₂ + B))
  have hg₁_nn : 0 ≤ g₁ := mul_nonneg (sub_nonneg.mpr hp₁) (Real.sqrt_nonneg _)
  have hg₂_nn : 0 ≤ g₂ := mul_nonneg (sub_nonneg.mpr hp₂) (Real.sqrt_nonneg _)
  have hd₁ : 0 < p₁ + B := by linarith
  have hd₂ : 0 < p₂ + B := by linarith
  have hg₁_sq : g₁ ^ 2 = (p₁ - PR) ^ 2 * (A / (p₁ + B)) := by
    rw [mul_pow, Real.sq_sqrt (div_pos hA hd₁).le]
  have hg₂_sq : g₂ ^ 2 = (p₂ - PR) ^ 2 * (A / (p₂ + B)) := by
    rw [mul_pow, Real.sq_sqrt (div_pos hA hd₂).le]
  have hdiff :
      g₂ ^ 2 - g₁ ^ 2 =
        A * ((p₂ - p₁) * ((p₁ - PR) * (p₂ - PR) + (PR + B) * ((p₂ - PR) + (p₁ - PR)))) /
          ((p₁ + B) * (p₂ + B)) := by
    rw [hg₂_sq, hg₁_sq]
    field_simp [hd₁.ne', hd₂.ne']
    ring
  have hnum_pos :
      0 < A * ((p₂ - p₁) * ((p₁ - PR) * (p₂ - PR) + (PR + B) * ((p₂ - PR) + (p₁ - PR)))) := by
    have h1 : 0 ≤ (p₁ - PR) * (p₂ - PR) := mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hp₂)
    have h2 : 0 < (PR + B) * ((p₂ - PR) + (p₁ - PR)) :=
      mul_pos (add_pos hPR hB) (by linarith)
    exact mul_pos hA (mul_pos (sub_pos.mpr hp) (add_pos_of_nonneg_of_pos h1 h2))
  have hright : g₁ < g₂ := (sq_lt_sq₀ hg₁_nn hg₂_nn).mp (by
    rw [← sub_pos, hdiff]
    exact div_pos hnum_pos (mul_pos hd₁ hd₂))
  rw [eulerRiemannPressureFn_def, eulerRiemannPressureFn_def]
  exact add_lt_add hleft hright

/-- Continuity of `eulerRiemannPressureFn γ ρL PL ρR PR` on `[PR, PL]` when `1 < γ`,
`0 < PR`, and `0 < PL`. -/
theorem continuousOn_eulerRiemannPressureFn {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hPL : 0 < PL) (hPR : 0 < PR) :
    ContinuousOn (eulerRiemannPressureFn γ ρL PL ρR PR) (Set.Icc PR PL) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hB : 0 < (γ - 1) / (γ + 1) * PR := by positivity
  have hpow : ContinuousOn (fun p : ℝ ↦ (p / PL) ^ ((γ - 1) / (2 * γ))) (Set.Icc PR PL) :=
    (continuousOn_id.div_const PL).rpow continuousOn_const fun p hp ↦
      Or.inl (div_ne_zero (by simp only [id_eq]; linarith [hp.1]) hPL.ne')
  have hleft :
      ContinuousOn
        (fun p : ℝ ↦ 2 * soundSpeed γ ρL PL / (γ - 1) * ((p / PL) ^ ((γ - 1) / (2 * γ)) - 1))
        (Set.Icc PR PL) :=
    continuousOn_const.mul (hpow.sub continuousOn_const)
  have hrad :
      ContinuousOn (fun p : ℝ ↦ (2 / ((γ + 1) * ρR)) / (p + (γ - 1) / (γ + 1) * PR))
        (Set.Icc PR PL) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) fun p hp ↦ by
      linarith [hp.1]
  have hright :
      ContinuousOn
        (fun p : ℝ ↦
          (p - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (p + (γ - 1) / (γ + 1) * PR)))
        (Set.Icc PR PL) :=
    (continuousOn_id.sub continuousOn_const).mul hrad.sqrt
  rw [show eulerRiemannPressureFn γ ρL PL ρR PR =
      (fun p : ℝ ↦ 2 * soundSpeed γ ρL PL / (γ - 1) * ((p / PL) ^ ((γ - 1) / (2 * γ)) - 1)) +
        fun p : ℝ ↦
          (p - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (p + (γ - 1) / (γ + 1) * PR)) from rfl]
  exact hleft.add hright

/-- Strict negativity of `eulerRiemannPressureFn` at the right pressure `p = PR` (`PR < PL`). -/
theorem eulerRiemannPressureFn_PR_neg {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hPR : 0 < PR) (hPRL : PR < PL) :
    eulerRiemannPressureFn γ ρL PL ρR PR PR < 0 := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hα : 0 < (γ - 1) / (2 * γ) := div_pos hγ1 (by positivity)
  have hcL : 0 < soundSpeed γ ρL PL := soundSpeed_pos hγ0 hρL hPL
  have hpow : (PR / PL) ^ ((γ - 1) / (2 * γ)) < 1 :=
    Real.rpow_lt_one (div_nonneg hPR.le hPL.le) ((div_lt_one hPL).mpr hPRL) hα
  rw [eulerRiemannPressureFn_def, sub_self, zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos hcL) hγ1) (sub_neg.mpr hpow)

/-- Strict positivity of `eulerRiemannPressureFn` at the left pressure `p = PL` (`PR < PL`). -/
theorem eulerRiemannPressureFn_PL_pos {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    0 < eulerRiemannPressureFn γ ρL PL ρR PR PL := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < 2 / ((γ + 1) * ρR) := by positivity
  have hden : 0 < PL + (γ - 1) / (γ + 1) * PR := by positivity
  rw [eulerRiemannPressureFn_def, div_self hPL.ne', Real.one_rpow, sub_self, mul_zero, zero_add]
  exact mul_pos (sub_pos.mpr hPRL) (Real.sqrt_pos.mpr (div_pos hA hden))

/-- Existence and uniqueness of the exact star-region pressure `p⋆ ∈ (PR, PL)` solving
`eulerRiemannPressureFn γ ρL PL ρR PR p⋆ = 0`. -/
theorem existsUnique_eulerRiemannStarPressure {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    ∃! pStar : ℝ, pStar ∈ Set.Ioo PR PL ∧ eulerRiemannPressureFn γ ρL PL ρR PR pStar = 0 := by
  have hneg := eulerRiemannPressureFn_PR_neg (ρR := ρR) hγ hρL hPL hPR hPRL
  have hpos := eulerRiemannPressureFn_PL_pos (ρL := ρL) hγ hPL hρR hPR hPRL
  have hcont := continuousOn_eulerRiemannPressureFn (ρL := ρL) (ρR := ρR) hγ hPL hPR
  have hmono := strictMonoOn_eulerRiemannPressureFn hγ hρL hPL hρR hPR
  obtain ⟨pStar, hp_icc, hp_eq⟩ :=
    intermediate_value_Icc hPRL.le hcont ⟨hneg.le, hpos.le⟩
  have hp_ne_PR : pStar ≠ PR := fun h ↦ by rw [h] at hp_eq; linarith
  have hp_ne_PL : pStar ≠ PL := fun h ↦ by rw [h] at hp_eq; linarith
  have hp_ioo : pStar ∈ Set.Ioo PR PL :=
    ⟨lt_of_le_of_ne hp_icc.1 hp_ne_PR.symm, lt_of_le_of_ne hp_icc.2 hp_ne_PL⟩
  refine ⟨pStar, ⟨hp_ioo, hp_eq⟩, fun q ⟨hq_ioo, hq_eq⟩ ↦ ?_⟩
  exact hmono.injOn (Set.mem_Ici.mpr hq_ioo.1.le) (Set.mem_Ici.mpr hp_ioo.1.le)
    (hq_eq.trans hp_eq.symm)

/-- Exact star-region pressure `p⋆` solving the 1D ideal-gas Riemann pressure equation. -/
noncomputable def eulerRiemannStarPressure (γ ρL PL ρR PR : ℝ) : ℝ := by
  classical
  exact if h : ∃ pStar ∈ Set.Ioo PR PL, eulerRiemannPressureFn γ ρL PL ρR PR pStar = 0
    then h.choose else PR

/-- Specification of `eulerRiemannStarPressure`: `p⋆ ∈ (PR, PL)` and
`eulerRiemannPressureFn γ ρL PL ρR PR p⋆ = 0`. -/
theorem eulerRiemannStarPressure_spec {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    eulerRiemannStarPressure γ ρL PL ρR PR ∈ Set.Ioo PR PL ∧
      eulerRiemannPressureFn γ ρL PL ρR PR (eulerRiemannStarPressure γ ρL PL ρR PR) = 0 := by
  classical
  have hex : ∃ pStar ∈ Set.Ioo PR PL, eulerRiemannPressureFn γ ρL PL ρR PR pStar = 0 :=
    (existsUnique_eulerRiemannStarPressure hγ hρL hPL hρR hPR hPRL).exists
  rw [eulerRiemannStarPressure]
  split_ifs
  exact hex.choose_spec

/-- Uniqueness of `eulerRiemannStarPressure`: any root in `Set.Ici PR` equals `p⋆`. -/
theorem eq_eulerRiemannStarPressure_of_eq_zero {γ ρL PL ρR PR p : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL)
    (hp : PR ≤ p) (hfp : eulerRiemannPressureFn γ ρL PL ρR PR p = 0) :
    p = eulerRiemannStarPressure γ ρL PL ρR PR := by
  have hspec := eulerRiemannStarPressure_spec hγ hρL hPL hρR hPR hPRL
  exact (strictMonoOn_eulerRiemannPressureFn hγ hρL hPL hρR hPR).injOn
    (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr hspec.1.1.le) (hfp.trans hspec.2.symm)

/-- Sign-bracket localization for `eulerRiemannStarPressure`: any pair `a, b ≥ PR` with
`eulerRiemannPressureFn ... a < 0 < eulerRiemannPressureFn ... b` strictly brackets `p⋆`. -/
theorem eulerRiemannStarPressure_mem_Ioo_of_sign {γ ρL PL ρR PR a b : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL)
    (ha : PR ≤ a) (hb : PR ≤ b)
    (hfa : eulerRiemannPressureFn γ ρL PL ρR PR a < 0)
    (hfb : 0 < eulerRiemannPressureFn γ ρL PL ρR PR b) :
    eulerRiemannStarPressure γ ρL PL ρR PR ∈ Set.Ioo a b := by
  have hspec := eulerRiemannStarPressure_spec hγ hρL hPL hρR hPR hPRL
  have hmono := strictMonoOn_eulerRiemannPressureFn hγ hρL hPL hρR hPR
  have hlt_left : a < eulerRiemannStarPressure γ ρL PL ρR PR := by
    by_contra hle
    push Not at hle
    have := hmono.monotoneOn (Set.mem_Ici.mpr hspec.1.1.le) (Set.mem_Ici.mpr ha) hle
    linarith [hspec.2]
  have hlt_right : eulerRiemannStarPressure γ ρL PL ρR PR < b := by
    by_contra hle
    push Not at hle
    have := hmono.monotoneOn (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr hspec.1.1.le) hle
    linarith [hspec.2]
  exact ⟨hlt_left, hlt_right⟩

/-! ### 2. Star-Region Wave States and Exact Space-Time Rankine–Hugoniot Law -/

/-- Right-moving shock Mach number `M_s` induced by star pressure `p⋆` and right state `P_R`. -/
noncomputable def eulerRiemannShockMach (γ PR pStar : ℝ) : ℝ :=
  Real.sqrt ((γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ))

lemma eulerRiemannShockMach_def (γ PR pStar : ℝ) :
    eulerRiemannShockMach γ PR pStar =
      Real.sqrt ((γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ)) := by rfl

@[simp, grind =]
lemma eulerRiemannShockMach_apply (γ PR pStar : ℝ) :
    eulerRiemannShockMach γ PR pStar =
      Real.sqrt ((γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ)) := by rfl

/-- Right-moving shock speed `s = M_s * c_R` into a quiescent right state. -/
noncomputable def eulerRiemannShockSpeed (γ ρR PR pStar : ℝ) : ℝ :=
  eulerRiemannShockMach γ PR pStar * soundSpeed γ ρR PR

lemma eulerRiemannShockSpeed_def (γ ρR PR pStar : ℝ) :
    eulerRiemannShockSpeed γ ρR PR pStar =
      eulerRiemannShockMach γ PR pStar * soundSpeed γ ρR PR := by rfl

/-- Post-shock density `ρ_{⋆R} = ρ_R * normalShockDensityRatio γ M_s` between contact and shock. -/
noncomputable def eulerRiemannPostShockDensity (γ ρR PR pStar : ℝ) : ℝ :=
  ρR * normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar)

lemma eulerRiemannPostShockDensity_def (γ ρR PR pStar : ℝ) :
    eulerRiemannPostShockDensity γ ρR PR pStar =
      ρR * normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar) := by rfl

/-- Post-shock star velocity `u⋆ = s * (1 - r_ρ⁻¹)` induced by the right-moving shock. -/
noncomputable def eulerRiemannStarVelocity (γ ρR PR pStar : ℝ) : ℝ :=
  eulerRiemannShockSpeed γ ρR PR pStar *
    (1 - (normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar))⁻¹)

lemma eulerRiemannStarVelocity_def (γ ρR PR pStar : ℝ) :
    eulerRiemannStarVelocity γ ρR PR pStar =
      eulerRiemannShockSpeed γ ρR PR pStar *
        (1 - (normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar))⁻¹) := by rfl

/-- Isentropic left-of-contact star density `ρ_{⋆L} = ρ_L * (p⋆ / P_L)^(1 / γ)`. -/
noncomputable def eulerRiemannStarLeftDensity (γ ρL PL pStar : ℝ) : ℝ :=
  ρL * (pStar / PL) ^ (1 / γ)

lemma eulerRiemannStarLeftDensity_def (γ ρL PL pStar : ℝ) :
    eulerRiemannStarLeftDensity γ ρL PL pStar = ρL * (pStar / PL) ^ (1 / γ) := by rfl

/-- Quiescent right conservative state `U_R = [ρ_R, 0, ρ_R e_R]`. -/
noncomputable def eulerRiemannRightState (γ ρR PR : ℝ) : Fin 3 → ℝ :=
  eulerSpaceTimeConsState ρR 0 (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρR PR) 0)

lemma eulerRiemannRightState_def (γ ρR PR : ℝ) :
    eulerRiemannRightState γ ρR PR =
      eulerSpaceTimeConsState ρR 0
        (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρR PR) 0) := by rfl

/-- Post-shock conservative state `U_{⋆R} = [ρ_{⋆R}, ρ_{⋆R} u⋆, ρ_{⋆R} E_{⋆R}]`. -/
noncomputable def eulerRiemannStarRightState (γ ρR PR pStar : ℝ) : Fin 3 → ℝ :=
  let ρ₂ := eulerRiemannPostShockDensity γ ρR PR pStar
  let u₂ := eulerRiemannStarVelocity γ ρR PR pStar
  eulerSpaceTimeConsState ρ₂ u₂
    (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρ₂ pStar) (fun _ ↦ u₂))

lemma eulerRiemannStarRightState_def (γ ρR PR pStar : ℝ) :
    eulerRiemannStarRightState γ ρR PR pStar =
      eulerSpaceTimeConsState (eulerRiemannPostShockDensity γ ρR PR pStar)
        (eulerRiemannStarVelocity γ ρR PR pStar)
        (specificTotalEnergy (d := 1)
          (idealGasInternalEnergy γ (eulerRiemannPostShockDensity γ ρR PR pStar) pStar)
          (fun _ ↦ eulerRiemannStarVelocity γ ρR PR pStar)) := by rfl

/-- Left-of-contact star conservative state `U_{⋆L}` across the left rarefaction fan. -/
noncomputable def eulerRiemannStarLeftState (γ ρL PL pStar : ℝ) : Fin 3 → ℝ :=
  let ρL_star := eulerRiemannStarLeftDensity γ ρL PL pStar
  let u_star := -(2 * soundSpeed γ ρL PL / (γ - 1) *
    ((pStar / PL) ^ ((γ - 1) / (2 * γ)) - 1))
  eulerSpaceTimeConsState ρL_star u_star
    (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρL_star pStar) (fun _ ↦ u_star))

lemma eulerRiemannStarLeftState_def (γ ρL PL pStar : ℝ) :
    eulerRiemannStarLeftState γ ρL PL pStar =
      let ρL_star := eulerRiemannStarLeftDensity γ ρL PL pStar
      let u_star := -(2 * soundSpeed γ ρL PL / (γ - 1) *
        ((pStar / PL) ^ ((γ - 1) / (2 * γ)) - 1))
      eulerSpaceTimeConsState ρL_star u_star
        (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρL_star pStar)
          (fun _ ↦ u_star)) := by rfl

/-- Squared shock Mach number identity `M_s^2 = (γ + 1)/(2 γ) * (p⋆ / P_R) + (γ - 1)/(2 γ)`. -/
theorem eulerRiemannShockMach_sq {γ PR pStar : ℝ}
    (hγ : 1 < γ) (hPR : 0 < PR) (hp : PR ≤ pStar) :
    eulerRiemannShockMach γ PR pStar ^ 2 =
      (γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ) := by
  have hp0 : 0 ≤ pStar := le_trans hPR.le hp
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [eulerRiemannShockMach_apply, Real.sq_sqrt (by positivity)]

/-- Supersonic right shock Mach number `1 < M_s` whenever `PR < pStar`. -/
theorem one_lt_eulerRiemannShockMach {γ PR pStar : ℝ}
    (hγ : 1 < γ) (hPR : 0 < PR) (hp : PR < pStar) :
    1 < eulerRiemannShockMach γ PR pStar := by
  have hγ0 : 0 < γ := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hlt : 1 < (γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ) := by
    have hq : 1 < pStar / PR := (one_lt_div hPR).mpr hp
    have h1 : (γ + 1) / (2 * γ) * 1 + (γ - 1) / (2 * γ) = 1 := by
      field_simp [hγ0.ne']; ring
    linarith [mul_lt_mul_of_pos_left hq (div_pos hγp (by positivity) : 0 < (γ + 1) / (2 * γ))]
  rw [eulerRiemannShockMach_apply]
  exact Real.lt_sqrt_of_sq_lt (by simpa using hlt)

/-- Exact Rankine–Hugoniot pressure-ratio identity across the right shock:
`normalShockPressureRatio γ (eulerRiemannShockMach γ PR pStar) = pStar / PR`. -/
theorem normalShockPressureRatio_eulerRiemannShockMach {γ PR pStar : ℝ}
    (hγ : 1 < γ) (hPR : 0 < PR) (hp : PR ≤ pStar) :
    normalShockPressureRatio γ (eulerRiemannShockMach γ PR pStar) = pStar / PR := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγp : γ + 1 ≠ 0 := by linarith
  rw [normalShockPressureRatio_apply, eulerRiemannShockMach_sq hγ hPR hp]
  field_simp [hγ0, hγp, hPR.ne']
  ring

/-- Closed rational form of the Rankine–Hugoniot density compression ratio in terms of `p⋆ / PR`. -/
theorem normalShockDensityRatio_eulerRiemannShockMach {γ PR pStar : ℝ}
    (hγ : 1 < γ) (hPR : 0 < PR) (hp : PR ≤ pStar) :
    normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar) =
      ((γ + 1) * (pStar / PR) + (γ - 1)) / ((γ - 1) * (pStar / PR) + (γ + 1)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hp0 : 0 < pStar := lt_of_lt_of_le hPR hp
  have hden1 : (γ - 1) * ((γ + 1) / (2 * γ) * (pStar / PR) + (γ - 1) / (2 * γ)) + 2 ≠ 0 := by
    positivity
  have hden2 : (γ - 1) * (pStar / PR) + (γ + 1) ≠ 0 := by positivity
  rw [normalShockDensityRatio_apply, eulerRiemannShockMach_sq hγ hPR hp]
  field_simp [hγ0.ne', hPR.ne', hden1, hden2]
  ring

/-- Exact squared shock speed formula `s^2 = ((γ + 1) p⋆ + (γ - 1) P_R) / (2 ρ_R)`. -/
theorem eulerRiemannShockSpeed_sq {γ ρR PR pStar : ℝ}
    (hγ : 1 < γ) (hρR : 0 < ρR) (hPR : 0 < PR) (hp : PR ≤ pStar) :
    eulerRiemannShockSpeed γ ρR PR pStar ^ 2 =
      ((γ + 1) * pStar + (γ - 1) * PR) / (2 * ρR) := by
  have hγ0 : 0 < γ := by linarith
  rw [eulerRiemannShockSpeed_def, mul_pow, eulerRiemannShockMach_sq hγ hPR hp,
    soundSpeed_sq hγ0.le hρR hPR.le, soundSpeedSq_apply]
  field_simp [hγ0.ne', hρR.ne', hPR.ne']

/-- Exact algebraic equivalence between the Rankine–Hugoniot post-shock particle velocity and the
pressure-jump right-shock curve. -/
theorem eulerRiemannStarVelocity_eq_rightShock {γ ρR PR pStar : ℝ}
    (hγ : 1 < γ) (hρR : 0 < ρR) (hPR : 0 < PR) (hp : PR < pStar) :
    eulerRiemannStarVelocity γ ρR PR pStar =
      (pStar - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (pStar + (γ - 1) / (γ + 1) * PR)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hp0 : 0 < pStar := lt_trans hPR hp
  have hM : 1 < eulerRiemannShockMach γ PR pStar := one_lt_eulerRiemannShockMach hγ hPR hp
  have hr : 1 < normalShockDensityRatio γ (eulerRiemannShockMach γ PR pStar) :=
    normalShockDensityRatio_gt_one hγ hM
  have hs_nn : 0 ≤ eulerRiemannShockSpeed γ ρR PR pStar := by
    rw [eulerRiemannShockSpeed_def]
    exact mul_nonneg (by positivity) (soundSpeed_pos hγ0 hρR hPR).le
  have hlhs_nn : 0 ≤ eulerRiemannStarVelocity γ ρR PR pStar := by
    rw [eulerRiemannStarVelocity_def]
    exact mul_nonneg hs_nn (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le))
  have hrhs_nn : 0 ≤
      (pStar - PR) * Real.sqrt ((2 / ((γ + 1) * ρR)) / (pStar + (γ - 1) / (γ + 1) * PR)) :=
    mul_nonneg (sub_nonneg.mpr hp.le) (Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  have hrad_nn : 0 ≤ (2 / ((γ + 1) * ρR)) / (pStar + (γ - 1) / (γ + 1) * PR) := by positivity
  rw [eulerRiemannStarVelocity_def, mul_pow, eulerRiemannShockSpeed_sq hγ hρR hPR hp.le,
    normalShockDensityRatio_eulerRiemannShockMach hγ hPR hp.le,
    mul_pow, Real.sq_sqrt hrad_nn]
  have hd1 : (γ + 1) * (pStar / PR) + (γ - 1) ≠ 0 := by positivity
  have hd2 : (γ - 1) * (pStar / PR) + (γ + 1) ≠ 0 := by positivity
  have hd3 : pStar + (γ - 1) / (γ + 1) * PR ≠ 0 := by positivity
  have hd4 : (γ + 1) * pStar + (γ - 1) * PR ≠ 0 := by positivity
  field_simp [hρR.ne', hPR.ne', hγp.ne', hd1, hd2, hd3, hd4]
  ring

/-- Equality between the post-shock star velocity and the left-rarefaction Riemann invariant at
`p⋆ = eulerRiemannStarPressure γ ρL PL ρR PR`. -/
theorem eulerRiemannStarVelocity_eq_leftRarefaction {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    let pStar := eulerRiemannStarPressure γ ρL PL ρR PR
    eulerRiemannStarVelocity γ ρR PR pStar =
      -(2 * soundSpeed γ ρL PL / (γ - 1) * ((pStar / PL) ^ ((γ - 1) / (2 * γ)) - 1)) := by
  intro pStar
  have hspec := eulerRiemannStarPressure_spec hγ hρL hPL hρR hPR hPRL
  have hright := eulerRiemannStarVelocity_eq_rightShock hγ hρR hPR hspec.1.1
  have hzero := hspec.2
  rw [eulerRiemannPressureFn_def] at hzero
  linarith

/-- Exact 1D space-time Rankine–Hugoniot jump law across the right-moving shock of the Riemann
problem at shock speed `s = eulerRiemannShockSpeed γ ρR PR p⋆`. -/
theorem eulerRiemannStarRightState_isSpaceTimeRankineHugoniot {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    let pStar := eulerRiemannStarPressure γ ρL PL ρR PR
    let s := eulerRiemannShockSpeed γ ρR PR pStar
    IsSteadyRankineHugoniot (eulerSpaceTimeFlux γ)
        (eulerRiemannStarRightState γ ρR PR pStar) (eulerRiemannRightState γ ρR PR) ![1, -s] ∧
      eulerRiemannStarRightState γ ρR PR pStar ≠ eulerRiemannRightState γ ρR PR := by
  intro pStar s
  have hspec := eulerRiemannStarPressure_spec hγ hρL hPL hρR hPR hPRL
  have hM : 1 < eulerRiemannShockMach γ PR pStar :=
    one_lt_eulerRiemannShockMach hγ hPR hspec.1.1
  have hRH := movingNormalShock_isSpaceTimeRankineHugoniot hγ hρR hPR hM
  have hP2 : PR * normalShockPressureRatio γ (eulerRiemannShockMach γ PR pStar) = pStar := by
    rw [normalShockPressureRatio_eulerRiemannShockMach hγ hPR hspec.1.1.le,
      mul_div_cancel₀ _ hPR.ne']
  dsimp only at hRH
  rw [hP2] at hRH
  exact hRH

/-- Exact pressure and velocity continuity across the contact discontinuity separating
`eulerRiemannStarLeftState` and `eulerRiemannStarRightState`. -/
theorem eulerRiemannContact_pressure_velocity_eq {γ ρL PL ρR PR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hPRL : PR < PL) :
    let pStar := eulerRiemannStarPressure γ ρL PL ρR PR
    let UL := eulerRiemannStarLeftState γ ρL PL pStar
    let UR := eulerRiemannStarRightState γ ρR PR pStar
    eulerPressure γ UL = pStar ∧ eulerPressure γ UR = pStar ∧
      eulerVelocity UL 0 = eulerVelocity UR 0 := by
  intro pStar UL UR
  have hspec := eulerRiemannStarPressure_spec hγ hρL hPL hρR hPR hPRL
  have hp_pos : 0 < pStar := lt_trans hPR hspec.1.1
  have hρL_pos : 0 < eulerRiemannStarLeftDensity γ ρL PL pStar := by
    rw [eulerRiemannStarLeftDensity_def]
    exact mul_pos hρL (Real.rpow_pos_of_pos (div_pos hp_pos hPL) _)
  have hρR_pos : 0 < eulerRiemannPostShockDensity γ ρR PR pStar := by
    rw [eulerRiemannPostShockDensity_def]
    exact mul_pos hρR
      (lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ
        (one_lt_eulerRiemannShockMach hγ hPR hspec.1.1)))
  have hPL_eq : eulerPressure γ UL = pStar := by
    dsimp only [UL]
    rw [eulerRiemannStarLeftState_def, eulerSpaceTimeConsState_def]
    exact eulerPressure_eulerConsState hγ.ne' hρL_pos.ne' _
  have hPR_eq : eulerPressure γ UR = pStar := by
    dsimp only [UR]
    rw [eulerRiemannStarRightState_def, eulerSpaceTimeConsState_def]
    exact eulerPressure_eulerConsState hγ.ne' hρR_pos.ne' _
  have hvL : eulerVelocity UL 0 =
      -(2 * soundSpeed γ ρL PL / (γ - 1) * ((pStar / PL) ^ ((γ - 1) / (2 * γ)) - 1)) := by
    dsimp only [UL]
    rw [eulerRiemannStarLeftState_def, eulerSpaceTimeConsState_def,
      eulerVelocity_eulerConsState hρL_pos.ne']
  have hvR : eulerVelocity UR 0 = eulerRiemannStarVelocity γ ρR PR pStar := by
    dsimp only [UR]
    rw [eulerRiemannStarRightState_def, eulerSpaceTimeConsState_def,
      eulerVelocity_eulerConsState hρR_pos.ne']
  exact ⟨hPL_eq, hPR_eq,
    hvL.trans (eulerRiemannStarVelocity_eq_leftRarefaction hγ hρL hPL hρR hPR hPRL).symm |>.trans
      hvR.symm⟩

/-! ### 3. Certified Rational Brackets for Sod (`μ = 0`) and Blast (`μ = 1`) Benchmarks -/

private lemma rpow_one_div_seven_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h : x < r ^ 7) :
    x ^ (1 / 7 : ℝ) < r := by
  have hrpow : (r ^ 7) ^ (1 / 7 : ℝ) = r := by
    rw [← Real.rpow_natCast r 7, ← Real.rpow_mul hr.le]
    norm_num
  rw [← hrpow]
  exact Real.rpow_lt_rpow hx h (by norm_num)

private lemma lt_rpow_one_div_seven {x r : ℝ} (hr : 0 < r) (h : r ^ 7 < x) :
    r < x ^ (1 / 7 : ℝ) := by
  have hrpow : (r ^ 7) ^ (1 / 7 : ℝ) = r := by
    rw [← Real.rpow_natCast r 7, ← Real.rpow_mul hr.le]
    norm_num
  rw [← hrpow]
  exact Real.rpow_lt_rpow (pow_nonneg hr.le 7) h (by norm_num)

private lemma eulerRiemannPressureFn_neg_gamma75 {PL ρR PR a r : ℝ}
    (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (ha : PR ≤ a) (hr0 : 0 < r) (hr1 : r < 1)
    (hpow : a / PL < r ^ 7)
    (hcmp : (a - PR) ^ 2 * ((5 / (6 * ρR)) / (a + PR / 6)) < 25 * (1 - r) ^ 2 * (7 / 5 * PL)) :
    eulerRiemannPressureFn (7 / 5) 1 PL ρR PR a < 0 := by
  have ha_pos : 0 < a := lt_of_lt_of_le hPR ha
  have hrt : (a / PL) ^ (1 / 7 : ℝ) < r :=
    rpow_one_div_seven_lt (div_nonneg ha_pos.le hPL.le) hr0 hpow
  have hexp : ((7 / 5 : ℝ) - 1) / (2 * (7 / 5 : ℝ)) = 1 / 7 := by norm_num
  have hcL : 2 * soundSpeed (7 / 5) 1 PL / (7 / 5 - 1) = 5 * Real.sqrt (7 / 5 * PL) := by
    rw [soundSpeed_apply, soundSpeedSq_apply, div_one]; ring
  have hA : (2 / ((7 / 5 + 1) * ρR)) / (a + (7 / 5 - 1) / (7 / 5 + 1) * PR) =
      (5 / (6 * ρR)) / (a + PR / 6) := by
    ring
  rw [eulerRiemannPressureFn_def, hexp, hcL, hA]
  have h1 : 5 * Real.sqrt (7 / 5 * PL) * ((a / PL) ^ (1 / 7 : ℝ) - 1) <
      -(5 * (1 - r) * Real.sqrt (7 / 5 * PL)) := by
    have hsub : (a / PL) ^ (1 / 7 : ℝ) - 1 < -(1 - r) := by linarith
    have hmul := mul_lt_mul_of_pos_left hsub
      (mul_pos (by norm_num : (0 : ℝ) < 5) (Real.sqrt_pos.mpr (by positivity : 0 < 7 / 5 * PL)))
    linarith
  have h2 : (a - PR) * Real.sqrt ((5 / (6 * ρR)) / (a + PR / 6)) <
      5 * (1 - r) * Real.sqrt (7 / 5 * PL) := by
    have hlhs_nn : 0 ≤ (a - PR) * Real.sqrt ((5 / (6 * ρR)) / (a + PR / 6)) :=
      mul_nonneg (sub_nonneg.mpr ha) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ 5 * (1 - r) * Real.sqrt (7 / 5 * PL) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr1.le)) (Real.sqrt_nonneg _)
    refine (sq_lt_sq₀ hlhs_nn hrhs_nn).mp ?_
    have hrad_nn : 0 ≤ (5 / (6 * ρR)) / (a + PR / 6) := by positivity
    rw [mul_pow, Real.sq_sqrt hrad_nn, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  linarith

private lemma eulerRiemannPressureFn_pos_gamma75 {PL ρR PR b r : ℝ}
    (hPL : 0 < PL) (hρR : 0 < ρR) (hPR : 0 < PR) (hb : PR ≤ b) (hr0 : 0 < r) (hr1 : r < 1)
    (hpow : r ^ 7 < b / PL)
    (hcmp : 25 * (1 - r) ^ 2 * (7 / 5 * PL) < (b - PR) ^ 2 * ((5 / (6 * ρR)) / (b + PR / 6))) :
    0 < eulerRiemannPressureFn (7 / 5) 1 PL ρR PR b := by
  have hb_pos : 0 < b := lt_of_lt_of_le hPR hb
  have hrt : r < (b / PL) ^ (1 / 7 : ℝ) := lt_rpow_one_div_seven hr0 hpow
  have hexp : ((7 / 5 : ℝ) - 1) / (2 * (7 / 5 : ℝ)) = 1 / 7 := by norm_num
  have hcL : 2 * soundSpeed (7 / 5) 1 PL / (7 / 5 - 1) = 5 * Real.sqrt (7 / 5 * PL) := by
    rw [soundSpeed_apply, soundSpeedSq_apply, div_one]; ring
  have hA : (2 / ((7 / 5 + 1) * ρR)) / (b + (7 / 5 - 1) / (7 / 5 + 1) * PR) =
      (5 / (6 * ρR)) / (b + PR / 6) := by
    ring
  rw [eulerRiemannPressureFn_def, hexp, hcL, hA]
  have h1 : -(5 * (1 - r) * Real.sqrt (7 / 5 * PL)) <
      5 * Real.sqrt (7 / 5 * PL) * ((b / PL) ^ (1 / 7 : ℝ) - 1) := by
    have hsub : -(1 - r) < (b / PL) ^ (1 / 7 : ℝ) - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hsub
      (mul_pos (by norm_num : (0 : ℝ) < 5) (Real.sqrt_pos.mpr (by positivity : 0 < 7 / 5 * PL)))
    linarith
  have h2 : 5 * (1 - r) * Real.sqrt (7 / 5 * PL) <
      (b - PR) * Real.sqrt ((5 / (6 * ρR)) / (b + PR / 6)) := by
    have hlhs_nn : 0 ≤ 5 * (1 - r) * Real.sqrt (7 / 5 * PL) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr1.le)) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ (b - PR) * Real.sqrt ((5 / (6 * ρR)) / (b + PR / 6)) :=
      mul_nonneg (sub_nonneg.mpr hb) (Real.sqrt_nonneg _)
    refine (sq_lt_sq₀ hlhs_nn hrhs_nn).mp ?_
    have hrad_nn : 0 ≤ (5 / (6 * ρR)) / (b + PR / 6) := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hrad_nn]
    linarith
  linarith

private lemma shockSpeed_mem_Ioo_gamma75 {ρR PR p a b sLo sHi : ℝ}
    (hρR : 0 < ρR) (hPR : 0 < PR) (hp : p ∈ Set.Ioo a b) (ha : PR ≤ a)
    (hsLo_nn : 0 ≤ sLo) (hsHi_nn : 0 ≤ sHi)
    (hLo : sLo ^ 2 < (6 * a + PR) / (5 * ρR))
    (hHi : (6 * b + PR) / (5 * ρR) < sHi ^ 2) :
    eulerRiemannShockSpeed (7 / 5) ρR PR p ∈ Set.Ioo sLo sHi := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hp_ge : PR ≤ p := le_trans ha hp.1.le
  have hs_nn : 0 ≤ eulerRiemannShockSpeed (7 / 5) ρR PR p := by
    rw [eulerRiemannShockSpeed_def]
    exact mul_nonneg (Real.sqrt_nonneg _) (soundSpeed_pos (by norm_num) hρR hPR).le
  have hs_sq : eulerRiemannShockSpeed (7 / 5) ρR PR p ^ 2 = (6 * p + PR) / (5 * ρR) := by
    rw [eulerRiemannShockSpeed_sq hγ hρR hPR hp_ge]
    ring
  have h1 : sLo ^ 2 < eulerRiemannShockSpeed (7 / 5) ρR PR p ^ 2 := by
    rw [hs_sq]
    have : (6 * a + PR) / (5 * ρR) < (6 * p + PR) / (5 * ρR) :=
      div_lt_div_of_pos_right (by linarith [hp.1]) (by positivity)
    linarith
  have h2 : eulerRiemannShockSpeed (7 / 5) ρR PR p ^ 2 < sHi ^ 2 := by
    rw [hs_sq]
    have : (6 * p + PR) / (5 * ρR) < (6 * b + PR) / (5 * ρR) :=
      div_lt_div_of_pos_right (by linarith [hp.2]) (by positivity)
    linarith
  exact ⟨(sq_lt_sq₀ hsLo_nn hs_nn).mp h1, (sq_lt_sq₀ hs_nn hsHi_nn).mp h2⟩

private lemma densityRatio_mem_Ioo_gamma75 {ρR PR p a b dLo dHi : ℝ}
    (hρR : 0 < ρR) (hPR : 0 < PR) (hp : p ∈ Set.Ioo a b) (ha : PR ≤ a)
    (hLo : dLo < (6 * a + PR) / (a + 6 * PR))
    (hHi : (6 * b + PR) / (b + 6 * PR) < dHi) :
    eulerRiemannPostShockDensity (7 / 5) ρR PR p / ρR ∈ Set.Ioo dLo dHi := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hp_ge : PR ≤ p := le_trans ha hp.1.le
  have hratio :
      eulerRiemannPostShockDensity (7 / 5) ρR PR p / ρR = (6 * p + PR) / (p + 6 * PR) := by
    rw [eulerRiemannPostShockDensity_def, mul_div_cancel_left₀ _ hρR.ne',
      normalShockDensityRatio_eulerRiemannShockMach hγ hPR hp_ge]
    have hden1 : (7 / 5 - 1 : ℝ) * (p / PR) + (7 / 5 + 1) ≠ 0 := by
      have : 0 < p / PR := div_pos (lt_of_lt_of_le hPR hp_ge) hPR
      positivity
    rw [div_eq_div_iff hden1 (by linarith : p + 6 * PR ≠ 0)]
    field_simp [hPR.ne']
    ring
  have ha_den : 0 < a + 6 * PR := by linarith
  have hp_den : 0 < p + 6 * PR := by linarith [hp.1]
  have hb_den : 0 < b + 6 * PR := by linarith [hp.1, hp.2]
  have hmono_lo : (6 * a + PR) / (a + 6 * PR) < (6 * p + PR) / (p + 6 * PR) := by
    rw [div_lt_div_iff₀ ha_den hp_den]
    nlinarith [hp.1]
  have hmono_hi : (6 * p + PR) / (p + 6 * PR) < (6 * b + PR) / (b + 6 * PR) := by
    rw [div_lt_div_iff₀ hp_den hb_den]
    nlinarith [hp.2]
  rw [hratio]
  exact ⟨lt_trans hLo hmono_lo, lt_trans hmono_hi hHi⟩

/-- Certified rational bracket for the Sod (`μ = 0`) star pressure:
`p⋆ ∈ (0.303, 0.304)`. -/
theorem sod_eulerRiemannStarPressure_mem_Ioo :
    eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 0) (sodBlastRhoR 0) (sodBlastPR 0) ∈
      Set.Ioo (303 / 1000 : ℝ) (304 / 1000) := by
  have h0 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.1
  rw [h0.1, h0.2.1, h0.2.2]
  refine eulerRiemannStarPressure_mem_Ioo_of_sign (by norm_num) zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact eulerRiemannPressureFn_neg_gamma75 (r := 527 / 625) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact eulerRiemannPressureFn_pos_gamma75 (r := 1687 / 2000) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational bracket for the Sod (`μ = 0`) shock speed:
`s ∈ (1.75, 1.76)` (matching `1.75`). -/
theorem sod_eulerRiemannShockSpeed_mem_Ioo :
    let pStar := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 0) (sodBlastRhoR 0) (sodBlastPR 0)
    eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 0) (sodBlastPR 0) pStar ∈
      Set.Ioo (175 / 100 : ℝ) (176 / 100) := by
  have hp := sod_eulerRiemannStarPressure_mem_Ioo
  have h0 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.1
  dsimp only
  rw [h0.1, h0.2.1, h0.2.2] at hp ⊢
  exact shockSpeed_mem_Ioo_gamma75 (by norm_num) (by norm_num) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational bracket for the Sod (`μ = 0`) post-shock density jump ratio:
`ρ_{⋆R} / ρ_R ∈ (2.12, 2.13)` (matching `≈ 2`). -/
theorem sod_eulerRiemannDensityRatio_mem_Ioo :
    let pStar := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 0) (sodBlastRhoR 0) (sodBlastPR 0)
    eulerRiemannPostShockDensity (7 / 5) (sodBlastRhoR 0) (sodBlastPR 0) pStar / sodBlastRhoR 0 ∈
      Set.Ioo (212 / 100 : ℝ) (213 / 100) := by
  have hp := sod_eulerRiemannStarPressure_mem_Ioo
  have h0 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.1
  dsimp only
  rw [h0.1, h0.2.1, h0.2.2] at hp ⊢
  exact densityRatio_mem_Ioo_gamma75 (by norm_num) (by norm_num) hp (by norm_num)
    (by norm_num) (by norm_num)

/-- Certified rational bracket for the blast endpoint (`μ = 1`) star pressure:
`p⋆ ∈ (8.17, 8.18)`. -/
theorem blast_eulerRiemannStarPressure_mem_Ioo :
    eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 1) (sodBlastRhoR 1) (sodBlastPR 1) ∈
      Set.Ioo (817 / 100 : ℝ) (818 / 100) := by
  have h1 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.2
  rw [h1.1, h1.2.1, h1.2.2]
  refine eulerRiemannStarPressure_mem_Ioo_of_sign (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact eulerRiemannPressureFn_neg_gamma75 (r := 42617 / 50000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact eulerRiemannPressureFn_pos_gamma75 (r := 2131 / 2500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational bracket for the blast endpoint (`μ = 1`) shock speed:
`s ∈ (5.29, 5.31)` (matching `5.3`). -/
theorem blast_eulerRiemannShockSpeed_mem_Ioo :
    let pStar := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 1) (sodBlastRhoR 1) (sodBlastPR 1)
    eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 1) (sodBlastPR 1) pStar ∈
      Set.Ioo (529 / 100 : ℝ) (531 / 100) := by
  have hp := blast_eulerRiemannStarPressure_mem_Ioo
  have h1 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.2
  dsimp only
  rw [h1.1, h1.2.1, h1.2.2] at hp ⊢
  exact shockSpeed_mem_Ioo_gamma75 (by norm_num) (by norm_num) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational bracket for the blast endpoint (`μ = 1`) post-shock density jump ratio:
`ρ_{⋆R} / ρ_R ∈ (5.68, 5.71)` (matching `5.7`). -/
theorem blast_eulerRiemannDensityRatio_mem_Ioo :
    let pStar := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 1) (sodBlastRhoR 1) (sodBlastPR 1)
    eulerRiemannPostShockDensity (7 / 5) (sodBlastRhoR 1) (sodBlastPR 1) pStar / sodBlastRhoR 1 ∈
      Set.Ioo (568 / 100 : ℝ) (571 / 100) := by
  have hp := blast_eulerRiemannStarPressure_mem_Ioo
  have h1 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.2
  dsimp only
  rw [h1.1, h1.2.1, h1.2.2] at hp ⊢
  exact densityRatio_mem_Ioo_gamma75 (by norm_num) (by norm_num) hp (by norm_num)
    (by norm_num) (by norm_num)

/-- Strict shock-speed acceleration and density-jump amplification across the Sod-to-blast sweep
(`μ = 0` to `μ = 1`). -/
theorem sod_lt_blast_shockSpeed_and_densityRatio :
    let p0 := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 0) (sodBlastRhoR 0) (sodBlastPR 0)
    let p1 := eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 1) (sodBlastRhoR 1) (sodBlastPR 1)
    eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 0) (sodBlastPR 0) p0 <
        eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 1) (sodBlastPR 1) p1 ∧
      eulerRiemannPostShockDensity (7 / 5) (sodBlastRhoR 0) (sodBlastPR 0) p0 / sodBlastRhoR 0 <
        eulerRiemannPostShockDensity (7 / 5) (sodBlastRhoR 1) (sodBlastPR 1) p1 /
          sodBlastRhoR 1 := by
  have hs0 := sod_eulerRiemannShockSpeed_mem_Ioo
  have hs1 := blast_eulerRiemannShockSpeed_mem_Ioo
  have hd0 := sod_eulerRiemannDensityRatio_mem_Ioo
  have hd1 := blast_eulerRiemannDensityRatio_mem_Ioo
  exact ⟨by linarith [hs0.2, hs1.1], by linarith [hd0.2, hd1.1]⟩

/-! ### 4. Parametrized Sod-to-Blast Space-Time Riemann Sweep Schedule -/

/-- Uniformly spaced Sod-to-blast Riemann parameter schedule `Ξ k = (P_L(μ_k), ρ_R(μ_k), P_R(μ_k))`
with `μ_k = k / (N + 1) ∈ [0, 1]` over `N + 2` stages (`N = 123` gives 125 stages). -/
noncomputable def sodBlastSchedule (N : ℕ) (k : Fin (N + 2)) : EuclideanSpace ℝ (Fin 3) :=
  let μ : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  WithLp.toLp 2 ![25 * μ + (1 - μ), 7 / 20 * μ + 1 / 8 * (1 - μ), 3 / 40 * μ + 1 / 10 * (1 - μ)]

lemma sodBlastSchedule_def (N : ℕ) (k : Fin (N + 2)) :
    sodBlastSchedule N k =
      let μ : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
      WithLp.toLp 2
        ![25 * μ + (1 - μ), 7 / 20 * μ + 1 / 8 * (1 - μ), 3 / 40 * μ + 1 / 10 * (1 - μ)] := by
  rfl

@[simp, grind =]
lemma sodBlastSchedule_zero (N : ℕ) (k : Fin (N + 2)) :
    sodBlastSchedule N k 0 = 25 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) +
      (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) := by rfl

@[simp, grind =]
lemma sodBlastSchedule_one (N : ℕ) (k : Fin (N + 2)) :
    sodBlastSchedule N k 1 = 7 / 20 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) +
      1 / 8 * (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) := by rfl

@[simp, grind =]
lemma sodBlastSchedule_two (N : ℕ) (k : Fin (N + 2)) :
    sodBlastSchedule N k 2 = 3 / 40 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) +
      1 / 10 * (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) := by rfl

/-- Admissibility (`0 < ρ_R`, `0 < P_R`, `P_R < P_L`) across every stage of `sodBlastSchedule N`. -/
theorem sodBlastSchedule_admissible (N : ℕ) (k : Fin (N + 2)) :
    0 < sodBlastSchedule N k 1 ∧ 0 < sodBlastSchedule N k 2 ∧
      sodBlastSchedule N k 2 < sodBlastSchedule N k 0 := by
  have hk : k.1 ≤ N + 1 := Nat.le_of_lt_succ k.2
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hμ0 : 0 ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
  have hμ1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).mpr (by exact_mod_cast hk)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sodBlastSchedule_zero, sodBlastSchedule_one,
    sodBlastSchedule_two] <;> nlinarith

/-- Endpoint coincidence of `sodBlastSchedule N` with Sod (`μ = 0`) at stage `0` and the blast
problem (`μ = 1`) at stage `Fin.last (N + 1)`. -/
theorem sodBlastSchedule_endpoints (N : ℕ) :
    sodBlastSchedule N 0 = WithLp.toLp 2 ![sodBlastPL 0, sodBlastRhoR 0, sodBlastPR 0] ∧
      sodBlastSchedule N (Fin.last (N + 1)) =
        WithLp.toLp 2 ![sodBlastPL 1, sodBlastRhoR 1, sodBlastPR 1] := by
  have h0 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.1
  have h1 := (sodBlast_endpoints_and_pos zero_le_one le_rfl).2.2
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · ext i; fin_cases i <;>
      simp [sodBlastSchedule_zero, sodBlastSchedule_one, sodBlastSchedule_two, h0.1, h0.2.1, h0.2.2]
  · ext i; fin_cases i <;>
      simp [sodBlastSchedule_zero, sodBlastSchedule_one, sodBlastSchedule_two,
        h1.1, h1.2.1, h1.2.2, div_self hden]

/-- Exact star-region properties across every sample `k : Fin (N + 2)` of `sodBlastSchedule N`:
1. Unique star pressure `pStar k ∈ Set.Ioo (Ξ k 2) (Ξ k 0)` solving `eulerRiemannPressureFn = 0`,
2. Exact 1D space-time Rankine–Hugoniot jump across the right shock with nonzero conservative
   state jump and exact pressure/velocity continuity across the contact discontinuity, and
3. Certified Sod (`k = 0`) and blast (`k = Fin.last (N + 1)`) shock-speed brackets `(1.75, 1.76)`
   and `(5.29, 5.31)` and post-shock density-ratio brackets `(2.12, 2.13)` and `(5.68, 5.71)`,
   with strict acceleration and density-jump amplification across the sweep. -/
theorem sodBlastSchedule_starRegion_properties (N : ℕ) :
    let Ξ := sodBlastSchedule N
    let pStar := fun k : Fin (N + 2) ↦
      eulerRiemannStarPressure (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2)
    let s := fun k : Fin (N + 2) ↦ eulerRiemannShockSpeed (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)
    let dRatio := fun k : Fin (N + 2) ↦
      eulerRiemannPostShockDensity (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k) / Ξ k 1
    let kLast := Fin.last (N + 1)
    (∀ k : Fin (N + 2),
      (∃! p : ℝ, p ∈ Set.Ioo (Ξ k 2) (Ξ k 0) ∧
        eulerRiemannPressureFn (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2) p = 0) ∧
      pStar k ∈ Set.Ioo (Ξ k 2) (Ξ k 0) ∧
      eulerRiemannPressureFn (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2) (pStar k) = 0) ∧
    (∀ k : Fin (N + 2),
      IsSteadyRankineHugoniot (eulerSpaceTimeFlux (7 / 5))
        (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k))
        (eulerRiemannRightState (7 / 5) (Ξ k 1) (Ξ k 2)) ![1, -(s k)] ∧
      eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k) ≠
        eulerRiemannRightState (7 / 5) (Ξ k 1) (Ξ k 2) ∧
      eulerPressure (7 / 5) (eulerRiemannStarLeftState (7 / 5) 1 (Ξ k 0) (pStar k)) = pStar k ∧
      eulerPressure (7 / 5)
        (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)) = pStar k ∧
      eulerVelocity (eulerRiemannStarLeftState (7 / 5) 1 (Ξ k 0) (pStar k)) 0 =
        eulerVelocity (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)) 0) ∧
    (s 0 ∈ Set.Ioo (175 / 100 : ℝ) (176 / 100) ∧
      s kLast ∈ Set.Ioo (529 / 100 : ℝ) (531 / 100) ∧
      s 0 < s kLast) ∧
    (dRatio 0 ∈ Set.Ioo (212 / 100 : ℝ) (213 / 100) ∧
      dRatio kLast ∈ Set.Ioo (568 / 100 : ℝ) (571 / 100) ∧
      dRatio 0 < dRatio kLast) := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hend := sodBlastSchedule_endpoints N
  have h0_0 : sodBlastSchedule N 0 0 = sodBlastPL 0 := by rw [hend.1]; simp
  have h0_1 : sodBlastSchedule N 0 1 = sodBlastRhoR 0 := by rw [hend.1]; simp
  have h0_2 : sodBlastSchedule N 0 2 = sodBlastPR 0 := by rw [hend.1]; simp
  have hL_0 : sodBlastSchedule N (Fin.last (N + 1)) 0 = sodBlastPL 1 := by rw [hend.2]; simp
  have hL_1 : sodBlastSchedule N (Fin.last (N + 1)) 1 = sodBlastRhoR 1 := by rw [hend.2]; simp
  have hL_2 : sodBlastSchedule N (Fin.last (N + 1)) 2 = sodBlastPR 1 := by rw [hend.2]; simp
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · have hk := sodBlastSchedule_admissible N k
    have hPL : 0 < sodBlastSchedule N k 0 := lt_trans hk.2.1 hk.2.2
    have hspec := eulerRiemannStarPressure_spec hγ zero_lt_one hPL hk.1 hk.2.1 hk.2.2
    exact ⟨existsUnique_eulerRiemannStarPressure hγ zero_lt_one hPL hk.1 hk.2.1 hk.2.2,
      hspec.1, hspec.2⟩
  · have hk := sodBlastSchedule_admissible N k
    have hPL : 0 < sodBlastSchedule N k 0 := lt_trans hk.2.1 hk.2.2
    have hrh := eulerRiemannStarRightState_isSpaceTimeRankineHugoniot
      hγ zero_lt_one hPL hk.1 hk.2.1 hk.2.2
    have hcont := eulerRiemannContact_pressure_velocity_eq
      hγ zero_lt_one hPL hk.1 hk.2.1 hk.2.2
    exact ⟨hrh.1, hrh.2, hcont.1, hcont.2.1, hcont.2.2⟩
  · dsimp only
    rw [h0_0, h0_1, h0_2, hL_0, hL_1, hL_2]
    exact ⟨sod_eulerRiemannShockSpeed_mem_Ioo, blast_eulerRiemannShockSpeed_mem_Ioo,
      sod_lt_blast_shockSpeed_and_densityRatio.1⟩
  · dsimp only
    rw [h0_0, h0_1, h0_2, hL_0, hL_1, hL_2]
    exact ⟨sod_eulerRiemannDensityRatio_mem_Ioo, blast_eulerRiemannDensityRatio_mem_Ioo,
      sod_lt_blast_shockSpeed_and_densityRatio.2⟩

/-- Specialization of `sodBlastSchedule_starRegion_properties` at `N = 123`, giving `125 = 123 + 2`
uniformly spaced Riemann parameter samples in `[0, 1]`. -/
theorem sodBlastSchedule_125_starRegion_properties :
    let Ξ := sodBlastSchedule 123
    let pStar := fun k : Fin (123 + 2) ↦
      eulerRiemannStarPressure (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2)
    let s := fun k : Fin (123 + 2) ↦ eulerRiemannShockSpeed (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)
    let dRatio := fun k : Fin (123 + 2) ↦
      eulerRiemannPostShockDensity (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k) / Ξ k 1
    let kLast := Fin.last (123 + 1)
    Fintype.card (Fin (123 + 2)) = 125 ∧
    (∀ k : Fin (123 + 2),
      (∃! p : ℝ, p ∈ Set.Ioo (Ξ k 2) (Ξ k 0) ∧
        eulerRiemannPressureFn (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2) p = 0) ∧
      pStar k ∈ Set.Ioo (Ξ k 2) (Ξ k 0) ∧
      eulerRiemannPressureFn (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2) (pStar k) = 0) ∧
    (∀ k : Fin (123 + 2),
      IsSteadyRankineHugoniot (eulerSpaceTimeFlux (7 / 5))
        (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k))
        (eulerRiemannRightState (7 / 5) (Ξ k 1) (Ξ k 2)) ![1, -(s k)] ∧
      eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k) ≠
        eulerRiemannRightState (7 / 5) (Ξ k 1) (Ξ k 2) ∧
      eulerPressure (7 / 5) (eulerRiemannStarLeftState (7 / 5) 1 (Ξ k 0) (pStar k)) = pStar k ∧
      eulerPressure (7 / 5)
        (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)) = pStar k ∧
      eulerVelocity (eulerRiemannStarLeftState (7 / 5) 1 (Ξ k 0) (pStar k)) 0 =
        eulerVelocity (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) (pStar k)) 0) ∧
    (s 0 ∈ Set.Ioo (175 / 100 : ℝ) (176 / 100) ∧
      s kLast ∈ Set.Ioo (529 / 100 : ℝ) (531 / 100) ∧
      s 0 < s kLast) ∧
    (dRatio 0 ∈ Set.Ioo (212 / 100 : ℝ) (213 / 100) ∧
      dRatio kLast ∈ Set.Ioo (568 / 100 : ℝ) (571 / 100) ∧
      dRatio 0 < dRatio kLast) :=
  ⟨by simp, sodBlastSchedule_starRegion_properties 123⟩

end Papers.arxiv_2304_11427
