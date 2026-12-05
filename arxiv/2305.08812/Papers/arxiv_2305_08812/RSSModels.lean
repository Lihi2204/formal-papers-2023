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

public import Papers.arxiv_2305_08812.DynamicLogic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Responsibility-Sensitive Safety (RSS) Models and Exact Kinematics ODE Semantics

This module defines the variable set, kinematic ODE system, Model 1 safety template
(`model:safetyProofTemplate`), Model 2 optimality template (`model:minDistSame`), and both
the literal printed equations and mathematically repaired equations (1)--(8) from
Megan Strauss and Stefan Mitsch (`arXiv:2305.08812`, Section 3).

## Main definitions

- `Papers.arxiv_2305_08812.RSSVar`: variables and parameters of the longitudinal RSS models
  (Table 1, Models 1--2).
- `Papers.arxiv_2305_08812.kinematicsODE`, `Papers.arxiv_2305_08812.kinematicsTrajectory`:
  the continuous motion ODE `{x₁' = v₁, x₂' = v₂, v₁' = a₁, v₂' = a₂, t' = 1 & dom}` and its
  closed-form quadratic solution.
- `Papers.arxiv_2305_08812.safetyTemplate`, `Papers.arxiv_2305_08812.safetyTemplateLiteral`:
  repaired and literal versions of Model 1.
- `Papers.arxiv_2305_08812.safeDistSameTerm`, `Papers.arxiv_2305_08812.safeDistSameLiteralTerm`,
  `Papers.arxiv_2305_08812.safeDistOppTerm`, `Papers.arxiv_2305_08812.safeDistOppLiteralTerm`:
  repaired and literal safe-distance formulas (Eq. (1) and Eq. (5)).
- `Papers.arxiv_2305_08812.freeDrivingSame`, `Papers.arxiv_2305_08812.properResponseSame`,
  `Papers.arxiv_2305_08812.properResponseSameLiteral`, `Papers.arxiv_2305_08812.edcSame`,
  `Papers.arxiv_2305_08812.freeDrivingOpp`, `Papers.arxiv_2305_08812.properResponseOpp`,
  `Papers.arxiv_2305_08812.edcOpp`: controllers and evolution domain constraints (Eqs. (2)--(4)
  and (6)--(8)).
- `Papers.arxiv_2305_08812.minDistTemplate`: Model 2 optimality template.

## Main results

- `Papers.arxiv_2305_08812.evalHP_kinematicsODE_iff`: exact equivalence between the
  `HasDerivWithinAt` ODE semantics of `kinematicsODE` and `kinematicsTrajectory`.
-/

public section

namespace Papers.arxiv_2305_08812

/-- State variables and constant parameters of the longitudinal RSS models (Table 1 and
Models 1--2 of `arXiv:2305.08812`). -/
inductive RSSVar where
  /-- Longitudinal position of car 1 (`x₁`). -/
  | x1 : RSSVar
  /-- Longitudinal position of car 2 (`x₂`). -/
  | x2 : RSSVar
  /-- Longitudinal velocity of car 1 (`v₁`). -/
  | v1 : RSSVar
  /-- Longitudinal velocity of car 2 (`v₂`). -/
  | v2 : RSSVar
  /-- Longitudinal acceleration of car 1 (`a₁`). -/
  | a1 : RSSVar
  /-- Longitudinal acceleration of car 2 (`a₂`). -/
  | a2 : RSSVar
  /-- Control-cycle clock (`t`). -/
  | t : RSSVar
  /-- Minimum braking magnitude during proper response (`a_minBrake`). -/
  | aMinBrake : RSSVar
  /-- Maximum braking magnitude (`a_maxBrake`). -/
  | aMaxBrake : RSSVar
  /-- Maximum acceleration magnitude (`a_maxAccel`). -/
  | aMaxAccel : RSSVar
  /-- Reaction time horizon (`ρ`). -/
  | rho : RSSVar
  /-- Safety-distance margin reduction (`ε`, Model 2). -/
  | eps : RSSVar
  deriving DecidableEq, Repr

/-- Convenience constructor for an `RSSVar` state from explicit real values. -/
def mkRSSState (x1 x2 v1 v2 a1 a2 t aMinBrake aMaxBrake aMaxAccel rho eps : ℝ) :
    State RSSVar
  | .x1 => x1
  | .x2 => x2
  | .v1 => v1
  | .v2 => v2
  | .a1 => a1
  | .a2 => a2
  | .t => t
  | .aMinBrake => aMinBrake
  | .aMaxBrake => aMaxBrake
  | .aMaxAccel => aMaxAccel
  | .rho => rho
  | .eps => eps

@[simp]
theorem mkRSSState_x1 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .x1 = x1 := by rfl

@[simp]
theorem mkRSSState_x2 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .x2 = x2 := by rfl

@[simp]
theorem mkRSSState_v1 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .v1 = v1 := by rfl

@[simp]
theorem mkRSSState_v2 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .v2 = v2 := by rfl

@[simp]
theorem mkRSSState_a1 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .a1 = a1 := by rfl

@[simp]
theorem mkRSSState_a2 (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .a2 = a2 := by rfl

@[simp]
theorem mkRSSState_t (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .t = t := by rfl

@[simp]
theorem mkRSSState_aMinBrake (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .aMinBrake = amin := by rfl

@[simp]
theorem mkRSSState_aMaxBrake (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .aMaxBrake = amaxb := by rfl

@[simp]
theorem mkRSSState_aMaxAccel (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .aMaxAccel = amax := by rfl

@[simp]
theorem mkRSSState_rho (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .rho = rho := by rfl

@[simp]
theorem mkRSSState_eps (x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps : ℝ) :
    mkRSSState x1 x2 v1 v2 a1 a2 t amin amaxb amax rho eps .eps = eps := by rfl

section KinematicsODE

/-- Right-hand side of the kinematic ODE system
`x₁' = v₁, x₂' = v₂, v₁' = a₁, v₂' = a₂, t' = 1` (Model 1 line 10, Model 2 lines 6 and 8). -/
def kinematicsRHS : RSSVar → Option (Term RSSVar)
  | .x1 => some (.var .v1)
  | .x2 => some (.var .v2)
  | .v1 => some (.var .a1)
  | .v2 => some (.var .a2)
  | .t => some (.lit 1)
  | _ => none

/-- Continuous motion hybrid program `{x₁' = v₁, x₂' = v₂, v₁' = a₁, v₂' = a₂, t' = 1 & dom}`. -/
def kinematicsODE (dom : Formula RSSVar) : HP RSSVar :=
  .ode kinematicsRHS dom

/-- Closed-form quadratic kinematic trajectory starting from state `ω` at elapsed time `τ`. -/
noncomputable def kinematicsTrajectory (ω : State RSSVar) (τ : ℝ) : State RSSVar
  | .x1 => ω .x1 + ω .v1 * τ + (1 / 2) * ω .a1 * τ ^ 2
  | .x2 => ω .x2 + ω .v2 * τ + (1 / 2) * ω .a2 * τ ^ 2
  | .v1 => ω .v1 + ω .a1 * τ
  | .v2 => ω .v2 + ω .a2 * τ
  | .t => ω .t + τ
  | v => ω v

@[simp]
theorem kinematicsTrajectory_x1 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .x1 = ω .x1 + ω .v1 * τ + (1 / 2) * ω .a1 * τ ^ 2 := by rfl

@[simp]
theorem kinematicsTrajectory_x2 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .x2 = ω .x2 + ω .v2 * τ + (1 / 2) * ω .a2 * τ ^ 2 := by rfl

@[simp]
theorem kinematicsTrajectory_v1 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .v1 = ω .v1 + ω .a1 * τ := by rfl

@[simp]
theorem kinematicsTrajectory_v2 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .v2 = ω .v2 + ω .a2 * τ := by rfl

@[simp]
theorem kinematicsTrajectory_t (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .t = ω .t + τ := by rfl

@[simp]
theorem kinematicsTrajectory_a1 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .a1 = ω .a1 := by rfl

@[simp]
theorem kinematicsTrajectory_a2 (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .a2 = ω .a2 := by rfl

@[simp]
theorem kinematicsTrajectory_aMinBrake (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .aMinBrake = ω .aMinBrake := by rfl

@[simp]
theorem kinematicsTrajectory_aMaxBrake (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .aMaxBrake = ω .aMaxBrake := by rfl

@[simp]
theorem kinematicsTrajectory_aMaxAccel (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .aMaxAccel = ω .aMaxAccel := by rfl

@[simp]
theorem kinematicsTrajectory_rho (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .rho = ω .rho := by rfl

@[simp]
theorem kinematicsTrajectory_eps (ω : State RSSVar) (τ : ℝ) :
    kinematicsTrajectory ω τ .eps = ω .eps := by rfl

@[simp]
theorem kinematicsTrajectory_zero (ω : State RSSVar) :
    kinematicsTrajectory ω 0 = ω := by
  funext v
  cases v <;> simp [kinematicsTrajectory]

private theorem eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ τ ∈ Set.Icc 0 r, HasDerivWithinAt f 0 (Set.Icc 0 r) τ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 r) : f s = f 0 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rfl
  · have hcont : ContinuousOn f (Set.Icc 0 s) := by
      intro τ hτ
      exact (hf τ ⟨hτ.1, hτ.2.trans hs.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc_right hs.2)
    have hdiff : ∀ τ ∈ Set.Ioo 0 s, HasDerivAt f 0 τ := by
      intro τ hτ
      exact (hf τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivAt
        (Icc_mem_nhds hτ.1 (hτ.2.trans_le hs.2))
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hs_pos hcont hdiff
    have hne : s - 0 ≠ 0 := by linarith
    have hsub : f s - f 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith

private theorem hasDerivAt_linear (c a τ : ℝ) :
    HasDerivAt (fun s ↦ c + a * s) a τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a τ := by
    simpa using (hasDerivAt_id τ).const_mul a
  simpa using h1.const_add c

private theorem hasDerivAt_quadratic (x₀ v₀ a τ : ℝ) :
    HasDerivAt (fun s ↦ x₀ + v₀ * s + (1 / 2) * a * s ^ 2) (v₀ + a * τ) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + v₀ * s) v₀ τ := hasDerivAt_linear x₀ v₀ τ
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
    simpa using hasDerivAt_pow 2 τ
  have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2) * a * s ^ 2) (a * τ) τ := by
    convert hsq.const_mul ((1 / 2) * a) using 1
    ring
  exact hlin.add hquad

/-- Exact equivalence between the genuine `HasDerivWithinAt` ODE semantics of `kinematicsODE`
and the closed-form quadratic trajectory `kinematicsTrajectory`. -/
theorem evalHP_kinematicsODE_iff (dom : Formula RSSVar) (ω ν : State RSSVar) :
    evalHP (kinematicsODE dom) ω ν ↔
      ∃ r : ℝ, 0 ≤ r ∧
        (∀ τ ∈ Set.Icc 0 r, evalFormula dom (kinematicsTrajectory ω τ)) ∧
        ν = kinematicsTrajectory ω r := by
  rw [kinematicsODE, evalHP_ode]
  constructor
  · rintro ⟨r, φ, hr, h0, hrν, hdom, hode⟩
    have hconst : ∀ v : RSSVar, kinematicsRHS v = none →
        ∀ τ ∈ Set.Icc 0 r, φ τ v = ω v := by
      intro v hv τ hτ
      have h := hode v
      rw [hv] at h
      exact h τ hτ
    have ha1 : ∀ τ ∈ Set.Icc 0 r, φ τ .a1 = ω .a1 := hconst .a1 rfl
    have ha2 : ∀ τ ∈ Set.Icc 0 r, φ τ .a2 = ω .a2 := hconst .a2 rfl
    have ht : ∀ τ ∈ Set.Icc 0 r, φ τ .t = ω .t + τ := by
      intro τ hτ
      have hdiff : ∀ s ∈ Set.Icc 0 r,
          HasDerivWithinAt (fun u ↦ φ u .t - (ω .t + u)) 0 (Set.Icc 0 r) s := by
        intro s hs
        have h1 := hode .t
        simp only [kinematicsRHS, evalTerm_lit] at h1
        have h2 : HasDerivWithinAt (fun u ↦ ω .t + u) 1 (Set.Icc 0 r) s := by
          simpa using (hasDerivAt_linear (ω .t) 1 s).hasDerivWithinAt
        simpa only [sub_self] using (h1 s hs).fun_sub h2
      have heq := eq_of_hasDerivWithinAt_zero hdiff hτ
      rw [h0] at heq
      linarith
    have hv1 : ∀ τ ∈ Set.Icc 0 r, φ τ .v1 = ω .v1 + ω .a1 * τ := by
      intro τ hτ
      have hdiff : ∀ s ∈ Set.Icc 0 r,
          HasDerivWithinAt (fun u ↦ φ u .v1 - (ω .v1 + ω .a1 * u)) 0 (Set.Icc 0 r) s := by
        intro s hs
        have h1 := hode .v1
        simp only [kinematicsRHS, evalTerm_var] at h1
        have h1' : HasDerivWithinAt (fun u ↦ φ u .v1) (ω .a1) (Set.Icc 0 r) s := by
          simpa [ha1 s hs] using h1 s hs
        have h2 := (hasDerivAt_linear (ω .v1) (ω .a1) s).hasDerivWithinAt (s := Set.Icc 0 r)
        simpa only [sub_self] using h1'.fun_sub h2
      have heq := eq_of_hasDerivWithinAt_zero hdiff hτ
      rw [h0] at heq
      linarith
    have hv2 : ∀ τ ∈ Set.Icc 0 r, φ τ .v2 = ω .v2 + ω .a2 * τ := by
      intro τ hτ
      have hdiff : ∀ s ∈ Set.Icc 0 r,
          HasDerivWithinAt (fun u ↦ φ u .v2 - (ω .v2 + ω .a2 * u)) 0 (Set.Icc 0 r) s := by
        intro s hs
        have h1 := hode .v2
        simp only [kinematicsRHS, evalTerm_var] at h1
        have h1' : HasDerivWithinAt (fun u ↦ φ u .v2) (ω .a2) (Set.Icc 0 r) s := by
          simpa [ha2 s hs] using h1 s hs
        have h2 := (hasDerivAt_linear (ω .v2) (ω .a2) s).hasDerivWithinAt (s := Set.Icc 0 r)
        simpa only [sub_self] using h1'.fun_sub h2
      have heq := eq_of_hasDerivWithinAt_zero hdiff hτ
      rw [h0] at heq
      linarith
    have hx1 : ∀ τ ∈ Set.Icc 0 r,
        φ τ .x1 = ω .x1 + ω .v1 * τ + (1 / 2) * ω .a1 * τ ^ 2 := by
      intro τ hτ
      have hdiff : ∀ s ∈ Set.Icc 0 r,
          HasDerivWithinAt
            (fun u ↦ φ u .x1 - (ω .x1 + ω .v1 * u + (1 / 2) * ω .a1 * u ^ 2))
            0 (Set.Icc 0 r) s := by
        intro s hs
        have h1 := hode .x1
        simp only [kinematicsRHS, evalTerm_var] at h1
        have h1' : HasDerivWithinAt (fun u ↦ φ u .x1) (ω .v1 + ω .a1 * s) (Set.Icc 0 r) s := by
          simpa [hv1 s hs] using h1 s hs
        have h2 := (hasDerivAt_quadratic (ω .x1) (ω .v1) (ω .a1) s).hasDerivWithinAt
          (s := Set.Icc 0 r)
        simpa only [sub_self] using h1'.fun_sub h2
      have heq := eq_of_hasDerivWithinAt_zero hdiff hτ
      rw [h0] at heq
      linarith
    have hx2 : ∀ τ ∈ Set.Icc 0 r,
        φ τ .x2 = ω .x2 + ω .v2 * τ + (1 / 2) * ω .a2 * τ ^ 2 := by
      intro τ hτ
      have hdiff : ∀ s ∈ Set.Icc 0 r,
          HasDerivWithinAt
            (fun u ↦ φ u .x2 - (ω .x2 + ω .v2 * u + (1 / 2) * ω .a2 * u ^ 2))
            0 (Set.Icc 0 r) s := by
        intro s hs
        have h1 := hode .x2
        simp only [kinematicsRHS, evalTerm_var] at h1
        have h1' : HasDerivWithinAt (fun u ↦ φ u .x2) (ω .v2 + ω .a2 * s) (Set.Icc 0 r) s := by
          simpa [hv2 s hs] using h1 s hs
        have h2 := (hasDerivAt_quadratic (ω .x2) (ω .v2) (ω .a2) s).hasDerivWithinAt
          (s := Set.Icc 0 r)
        simpa only [sub_self] using h1'.fun_sub h2
      have heq := eq_of_hasDerivWithinAt_zero hdiff hτ
      rw [h0] at heq
      linarith
    have htraj : ∀ τ ∈ Set.Icc 0 r, φ τ = kinematicsTrajectory ω τ := by
      intro τ hτ
      funext v
      cases v with
      | x1 => exact hx1 τ hτ
      | x2 => exact hx2 τ hτ
      | v1 => exact hv1 τ hτ
      | v2 => exact hv2 τ hτ
      | t => exact ht τ hτ
      | a1 => exact ha1 τ hτ
      | a2 => exact ha2 τ hτ
      | aMinBrake => exact hconst .aMinBrake rfl τ hτ
      | aMaxBrake => exact hconst .aMaxBrake rfl τ hτ
      | aMaxAccel => exact hconst .aMaxAccel rfl τ hτ
      | rho => exact hconst .rho rfl τ hτ
      | eps => exact hconst .eps rfl τ hτ
    refine ⟨r, hr, ?_, ?_⟩
    · intro τ hτ
      rw [← htraj τ hτ]
      exact hdom τ hτ
    · rw [← hrν]
      exact htraj r ⟨hr, le_rfl⟩
  · rintro ⟨r, hr, hdom, rfl⟩
    refine ⟨r, kinematicsTrajectory ω, hr, kinematicsTrajectory_zero ω, rfl, hdom, ?_⟩
    intro v
    cases v with
    | x1 =>
      intro τ _
      simpa [kinematicsRHS, kinematicsTrajectory] using
        (hasDerivAt_quadratic (ω .x1) (ω .v1) (ω .a1) τ).hasDerivWithinAt (s := Set.Icc 0 r)
    | x2 =>
      intro τ _
      simpa [kinematicsRHS, kinematicsTrajectory] using
        (hasDerivAt_quadratic (ω .x2) (ω .v2) (ω .a2) τ).hasDerivWithinAt (s := Set.Icc 0 r)
    | v1 =>
      intro τ _
      simpa [kinematicsRHS, kinematicsTrajectory] using
        (hasDerivAt_linear (ω .v1) (ω .a1) τ).hasDerivWithinAt (s := Set.Icc 0 r)
    | v2 =>
      intro τ _
      simpa [kinematicsRHS, kinematicsTrajectory] using
        (hasDerivAt_linear (ω .v2) (ω .a2) τ).hasDerivWithinAt (s := Set.Icc 0 r)
    | t =>
      intro τ _
      simpa [kinematicsRHS, kinematicsTrajectory] using
        (hasDerivAt_linear (ω .t) 1 τ).hasDerivWithinAt (s := Set.Icc 0 r)
    | a1 => intro _ _; rfl
    | a2 => intro _ _; rfl
    | aMinBrake => intro _ _; rfl
    | aMaxBrake => intro _ _; rfl
    | aMaxAccel => intro _ _; rfl
    | rho => intro _ _; rfl
    | eps => intro _ _; rfl

end KinematicsODE

section TemplatesAndRSSDefinitions

/-- Standing parameter constraints of Model 1 (lines 2--3):
`0 < a_minBrake < a_maxBrake ∧ 0 < a_maxAccel ∧ ρ > 0`. -/
def paramBounds : Formula RSSVar :=
  .and (.cmp .lt (.lit 0) (.var .aMinBrake))
    (.and (.cmp .lt (.var .aMinBrake) (.var .aMaxBrake))
      (.and (.cmp .lt (.lit 0) (.var .aMaxAccel))
        (.cmp .gt (.var .rho) (.lit 0))))

/-- Semantic characterization of `paramBounds`. -/
theorem evalFormula_paramBounds (ω : State RSSVar) :
    evalFormula paramBounds ω ↔
      0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho := by
  simp only [paramBounds, evalFormula_and, evalFormula_cmp, CmpOp.eval_lt, CmpOp.eval_gt,
    evalTerm_lit, evalTerm_var, gt_iff_lt]

/-- Repaired Model 1 precondition (replacing literal line 1's `x₁ - x₂` by `x₂ - x₁` to match
lines 6 and 8 of Model 1):
`x₁ ≤ x₂ ∧ safeDist ≤ x₂ - x₁ ∧ paramBounds ∧ edc`. -/
def safetyInit (safeDist : Term RSSVar) (edc : Formula RSSVar) : Formula RSSVar :=
  .and (.cmp .le (.var .x1) (.var .x2))
    (.and (.cmp .le safeDist (.sub (.var .x2) (.var .x1)))
      (.and paramBounds edc))

/-- Literal printed Model 1 precondition (`main.tex:308--311`), which contains `x₁ - x₂`
instead of `x₂ - x₁`:
`x₁ ≤ x₂ ∧ safeDist ≤ x₁ - x₂ ∧ paramBounds ∧ edc`. -/
def safetyInitLiteral (safeDist : Term RSSVar) (edc : Formula RSSVar) : Formula RSSVar :=
  .and (.cmp .le (.var .x1) (.var .x2))
    (.and (.cmp .le safeDist (.sub (.var .x1) (.var .x2)))
      (.and paramBounds edc))

/-- Discrete control block `ctrl` of Model 1 (`main.tex:318--321`). -/
def safetyCtrl (safeDist : Term RSSVar) (freeDriving properResponse : HP RSSVar) : HP RSSVar :=
  .seq
    (.choice
      (.seq (.test (.cmp .le safeDist (.sub (.var .x2) (.var .x1)))) freeDriving)
      (.seq (.test (.cmp .ge safeDist (.sub (.var .x2) (.var .x1)))) properResponse))
    (.assign .t (.lit 0))

/-- One loop iteration `ctrl ; motion` of Model 1 (`main.tex:318--326`). -/
def safetyLoopBody (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) : HP RSSVar :=
  .seq (safetyCtrl safeDist freeDriving properResponse)
    (kinematicsODE (.and edc (.cmp .le (.var .t) (.var .rho))))

/-- Repaired Model 1 safety formula (`model:safetyProofTemplate`, `main.tex:302--331`):
`safetyInit → [(ctrl ; motion)*](x₁ ≤ x₂)`. -/
def safetyTemplate (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) : Formula RSSVar :=
  .imp (safetyInit safeDist edc)
    (.box (.star (safetyLoopBody safeDist edc freeDriving properResponse))
      (.cmp .le (.var .x1) (.var .x2)))

/-- Literal printed Model 1 safety formula (`main.tex:308--329`, with `safeDist ≤ x₁ - x₂` in
`init`). -/
def safetyTemplateLiteral (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) : Formula RSSVar :=
  .imp (safetyInitLiteral safeDist edc)
    (.box (.star (safetyLoopBody safeDist edc freeDriving properResponse))
      (.cmp .le (.var .x1) (.var .x2)))

/-- Real-valued expression for the repaired same-direction safe distance (Eq. (1) with the
missing `ρ²` factor restored):
`max(v₁ ρ + (1/2) a_maxAccel ρ² + (v₁ + ρ a_maxAccel)² / (2 a_minBrake) - v₂² / (2 a_maxBrake),`
`0)`. -/
noncomputable def safeDistSameVal (v1 v2 aMinBrake aMaxBrake aMaxAccel rho : ℝ) : ℝ :=
  max (v1 * rho + (1 / 2) * aMaxAccel * rho ^ 2 +
      (v1 + rho * aMaxAccel) ^ 2 / (2 * aMinBrake) - v2 ^ 2 / (2 * aMaxBrake)) 0

/-- Real-valued expression for the literal printed Eq. (1) (`main.tex:351`, missing `ρ²` on the
second term):
`max(v₁ ρ + (1/2) a_maxAccel + (v₁ + ρ a_maxAccel)² / (2 a_minBrake) - v₂² / (2 a_maxBrake), 0)`. -/
noncomputable def safeDistSameLiteralVal (v1 v2 aMinBrake aMaxBrake aMaxAccel rho : ℝ) : ℝ :=
  max (v1 * rho + (1 / 2) * aMaxAccel +
      (v1 + rho * aMaxAccel) ^ 2 / (2 * aMinBrake) - v2 ^ 2 / (2 * aMaxBrake)) 0

/-- `dL` term for the repaired same-direction safe distance `safeDist_s`. -/
noncomputable def safeDistSameTerm : Term RSSVar :=
  let v1Rho := Term.add (.var .v1) (.mul (.var .rho) (.var .aMaxAccel))
  .max
    (.sub
      (.add
        (.add (.mul (.var .v1) (.var .rho))
          (.mul (.mul (.lit (1 / 2)) (.var .aMaxAccel))
            (.mul (.var .rho) (.var .rho))))
        (.div (.mul v1Rho v1Rho) (.mul (.lit 2) (.var .aMinBrake))))
      (.div (.mul (.var .v2) (.var .v2)) (.mul (.lit 2) (.var .aMaxBrake))))
    (.lit 0)

/-- `dL` term for the literal printed Eq. (1) (`main.tex:351`). -/
noncomputable def safeDistSameLiteralTerm : Term RSSVar :=
  let v1Rho := Term.add (.var .v1) (.mul (.var .rho) (.var .aMaxAccel))
  .max
    (.sub
      (.add
        (.add (.mul (.var .v1) (.var .rho))
          (.mul (.lit (1 / 2)) (.var .aMaxAccel)))
        (.div (.mul v1Rho v1Rho) (.mul (.lit 2) (.var .aMinBrake))))
      (.div (.mul (.var .v2) (.var .v2)) (.mul (.lit 2) (.var .aMaxBrake))))
    (.lit 0)

@[simp]
theorem evalTerm_safeDistSameTerm (ω : State RSSVar) :
    evalTerm ω safeDistSameTerm =
      safeDistSameVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) := by
  simp only [safeDistSameTerm, safeDistSameVal, evalTerm_max, evalTerm_sub, evalTerm_add,
    evalTerm_mul, evalTerm_div, evalTerm_lit, evalTerm_var]
  congr 1
  ring

@[simp]
theorem evalTerm_safeDistSameLiteralTerm (ω : State RSSVar) :
    evalTerm ω safeDistSameLiteralTerm =
      safeDistSameLiteralVal
        (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) := by
  simp only [safeDistSameLiteralTerm, safeDistSameLiteralVal, evalTerm_max, evalTerm_sub,
    evalTerm_add, evalTerm_mul, evalTerm_div, evalTerm_lit, evalTerm_var]
  congr 1
  ring

/-- Same-direction free-driving controller `freeDriving_s` (Eq. (2), `main.tex:359`). -/
def freeDrivingSame : HP RSSVar :=
  .seq
    (.seq (.nondetAssign .a1)
      (.test (.and (.cmp .le (.neg (.var .aMaxBrake)) (.var .a1))
        (.cmp .le (.var .a1) (.var .aMaxAccel)))))
    (.seq (.nondetAssign .a2)
      (.test (.and (.cmp .le (.neg (.var .aMaxBrake)) (.var .a2))
        (.cmp .le (.var .a2) (.var .aMaxAccel)))))

/-- Repaired same-direction proper-response controller `properResponse_s` (Eq. (3) with lead-car
bound `a₂ ≥ -a_maxBrake` matching `main.tex:356` and `main.tex:834`). -/
def properResponseSame : HP RSSVar :=
  .seq
    (.choice
      (.seq (.nondetAssign .a1) (.test (.cmp .le (.var .a1) (.neg (.var .aMinBrake)))))
      (.seq (.test (.cmp .eq (.var .v1) (.lit 0))) (.assign .a1 (.lit 0))))
    (.choice
      (.seq (.nondetAssign .a2) (.test (.cmp .ge (.var .a2) (.neg (.var .aMaxBrake)))))
      (.seq (.test (.cmp .eq (.var .v2) (.lit 0))) (.assign .a2 (.lit 0))))

/-- Literal printed same-direction proper-response controller (Eq. (3), `main.tex:361`, which
writes `a₂ ≥ a_maxBrake` without the minus sign). -/
def properResponseSameLiteral : HP RSSVar :=
  .seq
    (.choice
      (.seq (.nondetAssign .a1) (.test (.cmp .le (.var .a1) (.neg (.var .aMinBrake)))))
      (.seq (.test (.cmp .eq (.var .v1) (.lit 0))) (.assign .a1 (.lit 0))))
    (.choice
      (.seq (.nondetAssign .a2) (.test (.cmp .ge (.var .a2) (.var .aMaxBrake))))
      (.seq (.test (.cmp .eq (.var .v2) (.lit 0))) (.assign .a2 (.lit 0))))

/-- Same-direction evolution domain constraint `edc_s` (Eq. (4), `main.tex:362`):
`v₁ ≥ 0 ∧ v₂ ≥ 0`. -/
def edcSame : Formula RSSVar :=
  .and (.cmp .ge (.var .v1) (.lit 0)) (.cmp .ge (.var .v2) (.lit 0))

/-- Semantic characterization of `edcSame`. -/
theorem evalFormula_edcSame (ω : State RSSVar) :
    evalFormula edcSame ω ↔ 0 ≤ ω .v1 ∧ 0 ≤ ω .v2 := by
  simp only [edcSame, evalFormula_and, evalFormula_cmp, CmpOp.eval_ge, evalTerm_var, evalTerm_lit,
    ge_iff_le]

/-- Real-valued expression for the repaired opposite-direction safe distance (Eq. (5) with
`|v₂| + v_{2,ρ}` replacing `v₂ + v_{2,ρ}`):
`((v₁ + v_{1,ρ})/2) ρ + v_{1,ρ}²/(2 a_minBrake) + ((|v₂| + v_{2,ρ})/2) ρ`
`+ v_{2,ρ}²/(2 a_minBrake)`. -/
noncomputable def safeDistOppVal (v1 v2 aMinBrake aMaxAccel rho : ℝ) : ℝ :=
  let v1Rho := v1 + rho * aMaxAccel
  let v2Rho := |v2| + rho * aMaxAccel
  ((v1 + v1Rho) / 2) * rho + v1Rho ^ 2 / (2 * aMinBrake) +
    ((|v2| + v2Rho) / 2) * rho + v2Rho ^ 2 / (2 * aMinBrake)

/-- Real-valued expression for the literal printed Eq. (5) (`main.tex:385`), which writes
`v₂ + v_{2,ρ}` instead of `|v₂| + v_{2,ρ}`. -/
noncomputable def safeDistOppLiteralVal (v1 v2 aMinBrake aMaxAccel rho : ℝ) : ℝ :=
  let v1Rho := v1 + rho * aMaxAccel
  let v2Rho := |v2| + rho * aMaxAccel
  ((v1 + v1Rho) / 2) * rho + v1Rho ^ 2 / (2 * aMinBrake) +
    ((v2 + v2Rho) / 2) * rho + v2Rho ^ 2 / (2 * aMinBrake)

/-- `dL` term for the repaired opposite-direction safe distance `safeDist_o`. -/
def safeDistOppTerm : Term RSSVar :=
  let v1Rho := Term.add (.var .v1) (.mul (.var .rho) (.var .aMaxAccel))
  let v2Rho := Term.add (.abs (.var .v2)) (.mul (.var .rho) (.var .aMaxAccel))
  .add
    (.add
      (.add
        (.mul (.div (.add (.var .v1) v1Rho) (.lit 2)) (.var .rho))
        (.div (.mul v1Rho v1Rho) (.mul (.lit 2) (.var .aMinBrake))))
      (.mul (.div (.add (.abs (.var .v2)) v2Rho) (.lit 2)) (.var .rho)))
    (.div (.mul v2Rho v2Rho) (.mul (.lit 2) (.var .aMinBrake)))

/-- `dL` term for the literal printed Eq. (5) (`main.tex:385`). -/
def safeDistOppLiteralTerm : Term RSSVar :=
  let v1Rho := Term.add (.var .v1) (.mul (.var .rho) (.var .aMaxAccel))
  let v2Rho := Term.add (.abs (.var .v2)) (.mul (.var .rho) (.var .aMaxAccel))
  .add
    (.add
      (.add
        (.mul (.div (.add (.var .v1) v1Rho) (.lit 2)) (.var .rho))
        (.div (.mul v1Rho v1Rho) (.mul (.lit 2) (.var .aMinBrake))))
      (.mul (.div (.add (.var .v2) v2Rho) (.lit 2)) (.var .rho)))
    (.div (.mul v2Rho v2Rho) (.mul (.lit 2) (.var .aMinBrake)))

@[simp]
theorem evalTerm_safeDistOppTerm (ω : State RSSVar) :
    evalTerm ω safeDistOppTerm =
      safeDistOppVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxAccel) (ω .rho) := by
  simp only [safeDistOppTerm, safeDistOppVal, evalTerm_add, evalTerm_mul, evalTerm_div,
    evalTerm_abs, evalTerm_lit, evalTerm_var]
  ring

@[simp]
theorem evalTerm_safeDistOppLiteralTerm (ω : State RSSVar) :
    evalTerm ω safeDistOppLiteralTerm =
      safeDistOppLiteralVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxAccel) (ω .rho) := by
  simp only [safeDistOppLiteralTerm, safeDistOppLiteralVal, evalTerm_add, evalTerm_mul,
    evalTerm_div, evalTerm_abs, evalTerm_lit, evalTerm_var]
  ring

/-- Opposite-direction free-driving controller `freeDriving_o` (Eq. (6), `main.tex:391`). -/
def freeDrivingOpp : HP RSSVar :=
  .seq
    (.seq (.nondetAssign .a1)
      (.test (.and (.cmp .le (.neg (.var .aMaxBrake)) (.var .a1))
        (.cmp .le (.var .a1) (.var .aMaxAccel)))))
    (.seq (.nondetAssign .a2)
      (.test (.and (.cmp .le (.neg (.var .aMaxAccel)) (.var .a2))
        (.cmp .le (.var .a2) (.var .aMaxBrake)))))

/-- Opposite-direction proper-response controller `properResponse_o` (Eq. (7),
`main.tex:392--393`). -/
def properResponseOpp : HP RSSVar :=
  .seq
    (.choice
      (.seq (.nondetAssign .a1) (.test (.cmp .le (.var .a1) (.neg (.var .aMinBrake)))))
      (.seq (.test (.cmp .eq (.var .v1) (.lit 0))) (.assign .a1 (.lit 0))))
    (.choice
      (.seq (.nondetAssign .a2) (.test (.cmp .ge (.var .a2) (.var .aMinBrake))))
      (.seq (.test (.cmp .eq (.var .v2) (.lit 0))) (.assign .a2 (.lit 0))))

/-- Opposite-direction evolution domain constraint `edc_o` (Eq. (8), `main.tex:394`):
`v₁ ≥ 0 ∧ v₂ ≤ 0`. -/
def edcOpp : Formula RSSVar :=
  .and (.cmp .ge (.var .v1) (.lit 0)) (.cmp .le (.var .v2) (.lit 0))

/-- Semantic characterization of `edcOpp`. -/
theorem evalFormula_edcOpp (ω : State RSSVar) :
    evalFormula edcOpp ω ↔ 0 ≤ ω .v1 ∧ ω .v2 ≤ 0 := by
  simp only [edcOpp, evalFormula_and, evalFormula_cmp, CmpOp.eval_ge, CmpOp.eval_le,
    evalTerm_var, evalTerm_lit, ge_iff_le]

/-- Consistent precondition of Model 2 (`model:minDistSame`, `main.tex:422--424`): parameter
bounds, `edc`, `ε > 0`, and initial separation `safeDist - ε = x₂ - x₁`. -/
def minDistInit (safeDist : Term RSSVar) (edc : Formula RSSVar) : Formula RSSVar :=
  .and paramBounds
    (.and edc
      (.and (.cmp .gt (.var .eps) (.lit 0))
        (.cmp .eq (.sub safeDist (.var .eps)) (.sub (.var .x2) (.var .x1)))))

/-- Hybrid program of Model 2 (`model:minDistSame`, `main.tex:426--439`): one worst-case free
driving step of duration `≤ ρ`, followed by arbitrary `properResponse` iterations. -/
def minDistProgram (edc : Formula RSSVar) (freeDriving properResponse : HP RSSVar) : HP RSSVar :=
  .seq
    (.seq freeDriving
      (.seq (.assign .t (.lit 0))
        (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edc))))
    (.star (.seq properResponse (kinematicsODE edc)))

/-- Model 2 optimality liveness formula (`model:minDistSame`, `main.tex:418--442`):
`minDistInit → ⟨minDistProgram⟩(x₁ > x₂)`. -/
def minDistTemplate (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) : Formula RSSVar :=
  .imp (minDistInit safeDist edc)
    (.dia (minDistProgram edc freeDriving properResponse) (.cmp .gt (.var .x1) (.var .x2)))

/-- Extended Model 2 program permitting multiple acceleration switches within the single
reaction horizon `t ≤ ρ` (for unconditional same-direction physical minimality when
`0 < v₂ < ρ · a_maxBrake`). -/
def minDistProgramHorizonLoop (edc : Formula RSSVar) (freeDriving properResponse : HP RSSVar) :
    HP RSSVar :=
  .seq
    (.seq (.assign .t (.lit 0))
      (.star (.seq freeDriving (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edc)))))
    (.star (.seq properResponse (kinematicsODE edc)))

/-- Model 2 optimality formula with horizon-bounded worst-case switching. -/
def minDistTemplateHorizonLoop (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) : Formula RSSVar :=
  .imp (minDistInit safeDist edc)
    (.dia (minDistProgramHorizonLoop edc freeDriving properResponse)
      (.cmp .gt (.var .x1) (.var .x2)))

/-- Semantic characterization of `safetyInit`. -/
theorem evalFormula_safetyInit (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (ω : State RSSVar) :
    evalFormula (safetyInit safeDist edc) ω ↔
      ω .x1 ≤ ω .x2 ∧
      evalTerm ω safeDist ≤ ω .x2 - ω .x1 ∧
      (0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho) ∧
      evalFormula edc ω := by
  simp only [safetyInit, evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
    evalTerm_sub, evalFormula_paramBounds]

/-- Semantic characterization of `safetyInitLiteral`. -/
theorem evalFormula_safetyInitLiteral (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (ω : State RSSVar) :
    evalFormula (safetyInitLiteral safeDist edc) ω ↔
      ω .x1 ≤ ω .x2 ∧
      evalTerm ω safeDist ≤ ω .x1 - ω .x2 ∧
      (0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho) ∧
      evalFormula edc ω := by
  simp only [safetyInitLiteral, evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
    evalTerm_sub, evalFormula_paramBounds]

/-- Semantic characterization of `safetyTemplate`. -/
theorem evalFormula_safetyTemplate (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω : State RSSVar) :
    evalFormula (safetyTemplate safeDist edc freeDriving properResponse) ω ↔
      (evalFormula (safetyInit safeDist edc) ω →
        ∀ ν, evalHP (.star (safetyLoopBody safeDist edc freeDriving properResponse)) ω ν →
          ν .x1 ≤ ν .x2) := by
  simp only [safetyTemplate, evalFormula_imp, evalFormula_box, evalFormula_cmp, CmpOp.eval_le,
    evalTerm_var]

/-- Semantic characterization of `safetyTemplateLiteral`. -/
theorem evalFormula_safetyTemplateLiteral (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω : State RSSVar) :
    evalFormula (safetyTemplateLiteral safeDist edc freeDriving properResponse) ω ↔
      (evalFormula (safetyInitLiteral safeDist edc) ω →
        ∀ ν, evalHP (.star (safetyLoopBody safeDist edc freeDriving properResponse)) ω ν →
          ν .x1 ≤ ν .x2) := by
  simp only [safetyTemplateLiteral, evalFormula_imp, evalFormula_box, evalFormula_cmp,
    CmpOp.eval_le, evalTerm_var]

/-- Loop-invariant proof principle specialized to `safetyTemplate` (Model 1). -/
theorem safetyTemplate_valid_of_loop_invariant {safeDist : Term RSSVar} {edc : Formula RSSVar}
    {freeDriving properResponse : HP RSSVar} {J : Formula RSSVar}
    (hInit : ∀ ω, evalFormula (safetyInit safeDist edc) ω → evalFormula J ω)
    (hPost : ∀ ω, evalFormula J ω → ω .x1 ≤ ω .x2)
    (hStep : ∀ ω, evalFormula J ω →
      evalFormula (.box (safetyLoopBody safeDist edc freeDriving properResponse) J) ω) :
    Formula.Valid (safetyTemplate safeDist edc freeDriving properResponse) := by
  exact loop_invariant_rule (J := J) hInit
    (fun ω hJ ↦ by simp only [evalFormula_cmp, CmpOp.eval_le, evalTerm_var]; exact hPost ω hJ)
    hStep

/-- Semantic characterization of `safetyCtrl` transitions. -/
theorem evalHP_safetyCtrl_iff (safeDist : Term RSSVar) (freeDriving properResponse : HP RSSVar)
    (ω ν : State RSSVar) :
    evalHP (safetyCtrl safeDist freeDriving properResponse) ω ν ↔
      ∃ ξ : State RSSVar,
        ((evalTerm ω safeDist ≤ ω .x2 - ω .x1 ∧ evalHP freeDriving ω ξ) ∨
          (evalTerm ω safeDist ≥ ω .x2 - ω .x1 ∧ evalHP properResponse ω ξ)) ∧
        (ν .t = 0 ∧ ∀ y : RSSVar, y ≠ .t → ν y = ξ y) := by
  simp only [safetyCtrl, evalHP_seq, evalHP_choice, evalHP_test, evalHP_assign,
    evalFormula_cmp, CmpOp.eval_le, CmpOp.eval_ge, evalTerm_sub, evalTerm_var, evalTerm_lit]
  constructor
  · rintro ⟨ξ, hbranch, ht⟩
    refine ⟨ξ, ?_, ht⟩
    rcases hbranch with ⟨_, ⟨rfl, hg⟩, hfd⟩ | ⟨_, ⟨rfl, hg⟩, hpr⟩
    · exact Or.inl ⟨hg, hfd⟩
    · exact Or.inr ⟨hg, hpr⟩
  · rintro ⟨ξ, hbranch, ht⟩
    refine ⟨ξ, ?_, ht⟩
    rcases hbranch with ⟨hg, hfd⟩ | ⟨hg, hpr⟩
    · exact Or.inl ⟨ω, ⟨rfl, hg⟩, hfd⟩
    · exact Or.inr ⟨ω, ⟨rfl, hg⟩, hpr⟩

/-- Semantic characterization of one `safetyLoopBody` iteration. -/
theorem evalHP_safetyLoopBody_iff (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω ν : State RSSVar) :
    evalHP (safetyLoopBody safeDist edc freeDriving properResponse) ω ν ↔
      ∃ μ : State RSSVar,
        evalHP (safetyCtrl safeDist freeDriving properResponse) ω μ ∧
        evalHP (kinematicsODE (.and edc (.cmp .le (.var .t) (.var .rho)))) μ ν := by
  simp only [safetyLoopBody, evalHP_seq]

/-- Semantic characterization of `minDistInit`. -/
theorem evalFormula_minDistInit (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (ω : State RSSVar) :
    evalFormula (minDistInit safeDist edc) ω ↔
      (0 < ω .aMinBrake ∧ ω .aMinBrake < ω .aMaxBrake ∧ 0 < ω .aMaxAccel ∧ 0 < ω .rho) ∧
      evalFormula edc ω ∧
      0 < ω .eps ∧
      evalTerm ω safeDist - ω .eps = ω .x2 - ω .x1 := by
  simp only [minDistInit, evalFormula_and, evalFormula_paramBounds, evalFormula_cmp,
    CmpOp.eval_gt, CmpOp.eval_eq, evalTerm_sub, evalTerm_var, evalTerm_lit, gt_iff_lt]

/-- Semantic characterization of `minDistProgram`. -/
theorem evalHP_minDistProgram_iff (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω ν : State RSSVar) :
    evalHP (minDistProgram edc freeDriving properResponse) ω ν ↔
      ∃ μ₁ μ₂ μ₃ μ₄ : State RSSVar,
        evalHP freeDriving ω μ₁ ∧
        (μ₂ .t = 0 ∧ ∀ y : RSSVar, y ≠ .t → μ₂ y = μ₁ y) ∧
        evalHP (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edc)) μ₂ μ₃ ∧
        evalHP (.star (.seq properResponse (kinematicsODE edc))) μ₃ μ₄ ∧
        μ₄ = ν := by
  simp only [minDistProgram, evalHP_seq, evalHP_assign, evalTerm_lit]
  constructor
  · rintro ⟨μ₃, ⟨μ₁, hfd, ⟨μ₂, ht, hode⟩⟩, hstar⟩
    exact ⟨μ₁, μ₂, μ₃, ν, hfd, ht, hode, hstar, rfl⟩
  · rintro ⟨μ₁, μ₂, μ₃, _, hfd, ht, hode, hstar, rfl⟩
    exact ⟨μ₃, ⟨μ₁, hfd, ⟨μ₂, ht, hode⟩⟩, hstar⟩

/-- Semantic characterization of `minDistTemplate`. -/
theorem evalFormula_minDistTemplate (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω : State RSSVar) :
    evalFormula (minDistTemplate safeDist edc freeDriving properResponse) ω ↔
      (evalFormula (minDistInit safeDist edc) ω →
        ∃ ν, evalHP (minDistProgram edc freeDriving properResponse) ω ν ∧ ν .x2 < ν .x1) := by
  simp only [minDistTemplate, evalFormula_imp, evalFormula_dia, evalFormula_cmp, CmpOp.eval_gt,
    evalTerm_var, gt_iff_lt]

/-- Semantic characterization of `minDistProgramHorizonLoop`. -/
theorem evalHP_minDistProgramHorizonLoop_iff (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω ν : State RSSVar) :
    evalHP (minDistProgramHorizonLoop edc freeDriving properResponse) ω ν ↔
      ∃ μ₀ μ₁ : State RSSVar,
        (μ₀ .t = 0 ∧ ∀ y : RSSVar, y ≠ .t → μ₀ y = ω y) ∧
        evalHP (.star (.seq freeDriving
          (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edc)))) μ₀ μ₁ ∧
        evalHP (.star (.seq properResponse (kinematicsODE edc))) μ₁ ν := by
  simp only [minDistProgramHorizonLoop, evalHP_seq, evalHP_assign, evalTerm_lit]
  constructor
  · rintro ⟨μ₁, ⟨μ₀, ht, hloop⟩, hpr⟩
    exact ⟨μ₀, μ₁, ht, hloop, hpr⟩
  · rintro ⟨μ₀, μ₁, ht, hloop, hpr⟩
    exact ⟨μ₁, ⟨μ₀, ht, hloop⟩, hpr⟩

/-- Semantic characterization of `minDistTemplateHorizonLoop`. -/
theorem evalFormula_minDistTemplateHorizonLoop (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (freeDriving properResponse : HP RSSVar) (ω : State RSSVar) :
    evalFormula (minDistTemplateHorizonLoop safeDist edc freeDriving properResponse) ω ↔
      (evalFormula (minDistInit safeDist edc) ω →
        ∃ ν, evalHP (minDistProgramHorizonLoop edc freeDriving properResponse) ω ν ∧
          ν .x2 < ν .x1) := by
  simp only [minDistTemplateHorizonLoop, evalFormula_imp, evalFormula_dia, evalFormula_cmp,
    CmpOp.eval_gt, evalTerm_var, gt_iff_lt]

/-- Explicit expansion of `safeDistSameVal`. -/
theorem safeDistSameVal_eq (v1 v2 aMinBrake aMaxBrake aMaxAccel rho : ℝ) :
    safeDistSameVal v1 v2 aMinBrake aMaxBrake aMaxAccel rho =
      max (v1 * rho + (1 / 2) * aMaxAccel * rho ^ 2 +
        (v1 + rho * aMaxAccel) ^ 2 / (2 * aMinBrake) - v2 ^ 2 / (2 * aMaxBrake)) 0 := by
  rfl

/-- Explicit expansion of `safeDistSameLiteralVal`. -/
theorem safeDistSameLiteralVal_eq (v1 v2 aMinBrake aMaxBrake aMaxAccel rho : ℝ) :
    safeDistSameLiteralVal v1 v2 aMinBrake aMaxBrake aMaxAccel rho =
      max (v1 * rho + (1 / 2) * aMaxAccel +
        (v1 + rho * aMaxAccel) ^ 2 / (2 * aMinBrake) - v2 ^ 2 / (2 * aMaxBrake)) 0 := by
  rfl

/-- Explicit expansion of `safeDistOppVal` when `v₂ ≤ 0`. -/
theorem safeDistOppVal_of_nonpos {v1 v2 amin amax ρ : ℝ} (hv2 : v2 ≤ 0) :
    safeDistOppVal v1 v2 amin amax ρ =
      (v1 * ρ + (1 / 2) * amax * ρ ^ 2 + (v1 + ρ * amax) ^ 2 / (2 * amin)) +
      ((-v2) * ρ + (1 / 2) * amax * ρ ^ 2 + (-v2 + ρ * amax) ^ 2 / (2 * amin)) := by
  unfold safeDistOppVal
  rw [abs_of_nonpos hv2]
  ring

/-- Explicit expansion of `safeDistOppLiteralVal` when `v₂ ≤ 0`. -/
theorem safeDistOppLiteralVal_of_nonpos {v1 v2 amin amax ρ : ℝ} (hv2 : v2 ≤ 0) :
    safeDistOppLiteralVal v1 v2 amin amax ρ =
      ((v1 + (v1 + ρ * amax)) / 2) * ρ + (v1 + ρ * amax) ^ 2 / (2 * amin) +
      ((v2 + (-v2 + ρ * amax)) / 2) * ρ + (-v2 + ρ * amax) ^ 2 / (2 * amin) := by
  unfold safeDistOppLiteralVal
  rw [abs_of_nonpos hv2]

end TemplatesAndRSSDefinitions

section ControllerSemantics

/-- Characterization of `freeDrivingSame` transitions (Eq. (2)): updates only `a₁, a₂` within
`[-a_maxBrake, a_maxAccel]`. -/
theorem evalHP_freeDrivingSame_iff (ω ν : State RSSVar) :
    evalHP freeDrivingSame ω ν ↔
      (-ω .aMaxBrake ≤ ν .a1 ∧ ν .a1 ≤ ω .aMaxAccel) ∧
      (-ω .aMaxBrake ≤ ν .a2 ∧ ν .a2 ≤ ω .aMaxAccel) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  simp only [freeDrivingSame, evalHP_seq, evalHP_nondetAssign, evalHP_test, evalFormula_and,
    evalFormula_cmp, CmpOp.eval_le, evalTerm_neg, evalTerm_var]
  constructor
  · rintro ⟨μ, ⟨ξ, hξ, hμξ, ha1⟩, ⟨ζ, hζ, hνζ, ha2⟩⟩
    subst hμξ
    subst hνζ
    have hmaxb : ξ .aMaxBrake = ω .aMaxBrake := hξ .aMaxBrake (by decide)
    have hmaxa : ξ .aMaxAccel = ω .aMaxAccel := hξ .aMaxAccel (by decide)
    have hmaxb' : ζ .aMaxBrake = ξ .aMaxBrake := hζ .aMaxBrake (by decide)
    have hmaxa' : ζ .aMaxAccel = ξ .aMaxAccel := hζ .aMaxAccel (by decide)
    have ha1ζ : ζ .a1 = ξ .a1 := hζ .a1 (by decide)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [ha1ζ, ← hmaxb]; exact ha1.1
    · rw [ha1ζ, ← hmaxa]; exact ha1.2
    · rw [← hmaxb, ← hmaxb']; exact ha2.1
    · rw [← hmaxa, ← hmaxa']; exact ha2.2
    · intro v hv1 hv2
      rw [hζ v hv2, hξ v hv1]
  · rintro ⟨ha1, ha2, hframe⟩
    let μ : State RSSVar := Function.update ω .a1 (ν .a1)
    refine ⟨μ, ⟨μ, ?_, rfl, ?_⟩, ⟨ν, ?_, rfl, ?_⟩⟩
    · intro y hy; simp [μ, Function.update_of_ne hy]
    · simp only [μ, Function.update_self,
        Function.update_of_ne (by decide : RSSVar.aMaxBrake ≠ .a1),
        Function.update_of_ne (by decide : RSSVar.aMaxAccel ≠ .a1)]
      exact ha1
    · intro y hy
      by_cases hy1 : y = .a1
      · subst hy1; simp [μ]
      · simp [μ, Function.update_of_ne hy1, hframe y hy1 hy]
    · rw [hframe .aMaxBrake (by decide) (by decide), hframe .aMaxAccel (by decide) (by decide)]
      exact ha2

private theorem evalHP_properResponse_shape_iff (p1 p2 : Formula RSSVar)
    (hp1 : ∀ s₁ s₂ : State RSSVar, s₁ .a1 = s₂ .a1 →
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → s₁ v = s₂ v) →
      (evalFormula p1 s₁ ↔ evalFormula p1 s₂))
    (ω ν : State RSSVar) :
    evalHP (.seq
      (.choice (.seq (.nondetAssign .a1) (.test p1))
        (.seq (.test (.cmp .eq (.var .v1) (.lit 0))) (.assign .a1 (.lit 0))))
      (.choice (.seq (.nondetAssign .a2) (.test p2))
        (.seq (.test (.cmp .eq (.var .v2) (.lit 0))) (.assign .a2 (.lit 0))))) ω ν ↔
      (evalFormula p1 ν ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
      (evalFormula p2 ν ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  simp only [evalHP_seq, evalHP_choice, evalHP_nondetAssign, evalHP_assign, evalHP_test,
    evalFormula_cmp, CmpOp.eval_eq, evalTerm_var, evalTerm_lit]
  constructor
  · rintro ⟨μ, h1, h2⟩
    have hμ_frame : ∀ v : RSSVar, v ≠ .a1 → μ v = ω v := by
      rcases h1 with ⟨ξ, hξ, rfl, _⟩ | ⟨ξ, ⟨rfl, _⟩, _, hξ⟩ <;> exact hξ
    have hν_frame : ∀ v : RSSVar, v ≠ .a2 → ν v = μ v := by
      rcases h2 with ⟨ξ, hξ, rfl, _⟩ | ⟨ξ, ⟨rfl, _⟩, _, hξ⟩ <;> exact hξ
    refine ⟨?_, ?_, fun v hv1 hv2 ↦ by rw [hν_frame v hv2, hμ_frame v hv1]⟩
    · rcases h1 with ⟨ξ, _, rfl, hp⟩ | ⟨ξ, ⟨rfl, hv1⟩, ha1, _⟩
      · left
        exact (hp1 ξ ν (hν_frame .a1 (by decide)).symm
          (fun v _ hv2 ↦ (hν_frame v hv2).symm)).mp hp
      · right
        exact ⟨hv1, by rw [hν_frame .a1 (by decide), ha1]⟩
    · rcases h2 with ⟨ξ, _, rfl, hp⟩ | ⟨ξ, ⟨rfl, hv2⟩, ha2, _⟩
      · exact Or.inl hp
      · exact Or.inr ⟨by rw [← hμ_frame .v2 (by decide)]; exact hv2, ha2⟩
  · rintro ⟨ha1, ha2, hframe⟩
    let μ : State RSSVar := Function.update ω .a1 (ν .a1)
    refine ⟨μ, ?_, ?_⟩
    · rcases ha1 with hp | ⟨hv1, ha10⟩
      · left
        refine ⟨μ, fun y hy ↦ by simp [μ, Function.update_of_ne hy], rfl, ?_⟩
        exact (hp1 ν μ (by simp [μ])
          (fun v hv1 hv2 ↦ by simp [μ, Function.update_of_ne hv1, hframe v hv1 hv2])).mp hp
      · right
        exact ⟨ω, ⟨rfl, hv1⟩, by simp [μ, ha10], fun y hy ↦ by simp [μ, Function.update_of_ne hy]⟩
    · rcases ha2 with hp | ⟨hv2, ha20⟩
      · left
        refine ⟨ν, ?_, rfl, hp⟩
        intro y hy
        by_cases hy1 : y = .a1
        · subst hy1; simp [μ]
        · simp [μ, Function.update_of_ne hy1, hframe y hy1 hy]
      · right
        refine ⟨μ, ⟨rfl, by simp [μ, hv2]⟩, ha20, ?_⟩
        intro y hy
        by_cases hy1 : y = .a1
        · subst hy1; simp [μ]
        · simp [μ, Function.update_of_ne hy1, hframe y hy1 hy]

/-- Characterization of repaired `properResponseSame` transitions (Eq. (3) with
`a₂ ≥ -a_maxBrake`). -/
theorem evalHP_properResponseSame_iff (ω ν : State RSSVar) :
    evalHP properResponseSame ω ν ↔
      (ν .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
      (-ω .aMaxBrake ≤ ν .a2 ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  rw [properResponseSame, evalHP_properResponse_shape_iff]
  · simp only [evalFormula_cmp, CmpOp.eval_le, CmpOp.eval_ge, evalTerm_var, evalTerm_neg,
      ge_iff_le]
    constructor
    · rintro ⟨h1, h2, hfr⟩
      rw [hfr .aMinBrake (by decide) (by decide)] at h1
      rw [hfr .aMaxBrake (by decide) (by decide)] at h2
      exact ⟨h1, h2, hfr⟩
    · rintro ⟨h1, h2, hfr⟩
      rw [← hfr .aMinBrake (by decide) (by decide)] at h1
      rw [← hfr .aMaxBrake (by decide) (by decide)] at h2
      exact ⟨h1, h2, hfr⟩
  · intro s₁ s₂ ha1 hfr
    simp only [evalFormula_cmp, CmpOp.eval_le, evalTerm_var, evalTerm_neg, ha1,
      hfr .aMinBrake (by decide) (by decide)]

/-- Characterization of literal printed `properResponseSameLiteral` transitions (Eq. (3) with
`a₂ ≥ a_maxBrake`). -/
theorem evalHP_properResponseSameLiteral_iff (ω ν : State RSSVar) :
    evalHP properResponseSameLiteral ω ν ↔
      (ν .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
      (ω .aMaxBrake ≤ ν .a2 ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  rw [properResponseSameLiteral, evalHP_properResponse_shape_iff]
  · simp only [evalFormula_cmp, CmpOp.eval_le, CmpOp.eval_ge, evalTerm_var, evalTerm_neg,
      ge_iff_le]
    constructor
    · rintro ⟨h1, h2, hfr⟩
      rw [hfr .aMinBrake (by decide) (by decide)] at h1
      rw [hfr .aMaxBrake (by decide) (by decide)] at h2
      exact ⟨h1, h2, hfr⟩
    · rintro ⟨h1, h2, hfr⟩
      rw [← hfr .aMinBrake (by decide) (by decide)] at h1
      rw [← hfr .aMaxBrake (by decide) (by decide)] at h2
      exact ⟨h1, h2, hfr⟩
  · intro s₁ s₂ ha1 hfr
    simp only [evalFormula_cmp, CmpOp.eval_le, evalTerm_var, evalTerm_neg, ha1,
      hfr .aMinBrake (by decide) (by decide)]

/-- Characterization of `freeDrivingOpp` transitions (Eq. (6)): updates `a₁ ∈ [-a_maxBrake,
a_maxAccel]` and `a₂ ∈ [-a_maxAccel, a_maxBrake]`. -/
theorem evalHP_freeDrivingOpp_iff (ω ν : State RSSVar) :
    evalHP freeDrivingOpp ω ν ↔
      (-ω .aMaxBrake ≤ ν .a1 ∧ ν .a1 ≤ ω .aMaxAccel) ∧
      (-ω .aMaxAccel ≤ ν .a2 ∧ ν .a2 ≤ ω .aMaxBrake) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  simp only [freeDrivingOpp, evalHP_seq, evalHP_nondetAssign, evalHP_test, evalFormula_and,
    evalFormula_cmp, CmpOp.eval_le, evalTerm_neg, evalTerm_var]
  constructor
  · rintro ⟨μ, ⟨ξ, hξ, hμξ, ha1⟩, ⟨ζ, hζ, hνζ, ha2⟩⟩
    subst hμξ
    subst hνζ
    have hmaxb : ξ .aMaxBrake = ω .aMaxBrake := hξ .aMaxBrake (by decide)
    have hmaxa : ξ .aMaxAccel = ω .aMaxAccel := hξ .aMaxAccel (by decide)
    have hmaxb' : ζ .aMaxBrake = ξ .aMaxBrake := hζ .aMaxBrake (by decide)
    have hmaxa' : ζ .aMaxAccel = ξ .aMaxAccel := hζ .aMaxAccel (by decide)
    have ha1ζ : ζ .a1 = ξ .a1 := hζ .a1 (by decide)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [ha1ζ, ← hmaxb]; exact ha1.1
    · rw [ha1ζ, ← hmaxa]; exact ha1.2
    · rw [← hmaxa, ← hmaxa']; exact ha2.1
    · rw [← hmaxb, ← hmaxb']; exact ha2.2
    · intro v hv1 hv2
      rw [hζ v hv2, hξ v hv1]
  · rintro ⟨ha1, ha2, hframe⟩
    let μ : State RSSVar := Function.update ω .a1 (ν .a1)
    refine ⟨μ, ⟨μ, ?_, rfl, ?_⟩, ⟨ν, ?_, rfl, ?_⟩⟩
    · intro y hy; simp [μ, Function.update_of_ne hy]
    · simp only [μ, Function.update_self,
        Function.update_of_ne (by decide : RSSVar.aMaxBrake ≠ .a1),
        Function.update_of_ne (by decide : RSSVar.aMaxAccel ≠ .a1)]
      exact ha1
    · intro y hy
      by_cases hy1 : y = .a1
      · subst hy1; simp [μ]
      · simp [μ, Function.update_of_ne hy1, hframe y hy1 hy]
    · rw [hframe .aMaxBrake (by decide) (by decide), hframe .aMaxAccel (by decide) (by decide)]
      exact ha2

/-- Characterization of `properResponseOpp` transitions (Eq. (7)): car 1 brakes with
`a₁ ≤ -a_minBrake` (or stays stopped) and car 2 brakes with `a₂ ≥ a_minBrake` (or stays
stopped). -/
theorem evalHP_properResponseOpp_iff (ω ν : State RSSVar) :
    evalHP properResponseOpp ω ν ↔
      (ν .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
      (ω .aMinBrake ≤ ν .a2 ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  rw [properResponseOpp, evalHP_properResponse_shape_iff]
  · simp only [evalFormula_cmp, CmpOp.eval_le, CmpOp.eval_ge, evalTerm_var, evalTerm_neg,
      ge_iff_le]
    constructor
    · rintro ⟨h1, h2, hfr⟩
      rw [hfr .aMinBrake (by decide) (by decide)] at h1 h2
      exact ⟨h1, h2, hfr⟩
    · rintro ⟨h1, h2, hfr⟩
      rw [← hfr .aMinBrake (by decide) (by decide)] at h1 h2
      exact ⟨h1, h2, hfr⟩
  · intro s₁ s₂ ha1 hfr
    simp only [evalFormula_cmp, CmpOp.eval_le, evalTerm_var, evalTerm_neg, ha1,
      hfr .aMinBrake (by decide) (by decide)]

end ControllerSemantics

end Papers.arxiv_2305_08812
