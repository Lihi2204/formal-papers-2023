module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, "Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness", arXiv:2305.15602 (v1),
https://arxiv.org/abs/2305.15602. Original paper copyright (c) 2023 Song Bo, Bernard T. Agyeman,
Xunyuan Yin, and Jinfeng Liu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_15602.Preliminaries
public import Papers.arxiv_2305_15602.CSTRModel
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Tactic.Linarith

/-!
# Deterministic CIS-Enhanced Safe Reinforcement Learning (`arXiv:2305.15602v1`, Section 3)

Formalization of Sections 3.1 and 3.3 (`Main_v4.tex`) of Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, *"Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness"* (`arXiv:2305.15602v1`) under standard Lean
axioms:

1. **CIS-based reward (`\label{eqn:reward_general}`, Eq. (9))**: `cisGeneralReward`,
   `cisIndicatorReward`, and separation under `r₂ < r₁`.
2. **Initial-state sampling & no-return (`\label{sec:proposed_offline}`)**: impossibility of
   stabilization, 1-step entry, or finite-step entry into the maximal CIS from outside.
3. **Boundary state reset & Gridworld (`\label{fig:grid_world}`)**: `stateResetStep`,
   `stateResetTrajectory`, `stateResetDataTuple`, and `gridworldStep_eq_stateResetStep`.
4. **Control objectives (`\label{sec:proposed_control_objectives}`, Eqs. (10)–(12)) & CSTR
   bridges**: `setpointReward`, `economicReward`, `zoneTrackingReward`, `cstrTargetZone`,
   `cstrZonePenalty_eq_mul_zoneTrackingReward`, `cstrEcoReward_eq_cisGeneralReward`, and
   `cstrEcoZoneReward_eq_cisGeneralReward`.
5. **Bounded Safety Supervisor (`\label{alg:two}`)**: `safetySupervisorBounded`,
   `safetySupervisorBoundedTrajectory`, `safetySupervisorBoundedAction`,
   `safetySupervisorBoundedTrajectory_mem`, and `exists_backup_table_of_isControlInvariantSet`.
-/

public section

namespace Papers.arxiv_2305_15602

open scoped ENNReal

/-! ### 1. CIS-Based Offline Reward Function (`\label{eqn:reward_general}`) -/

section CISReward

variable {X U W : Type*} [Zero W]

/-- General CIS-based safe reward assigning `r₁ x u` when `nominalStep f x u ∈ R`, and `r₂`
otherwise. -/
noncomputable def cisGeneralReward (f : X → U → W → X) (R : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) : ℝ :=
  by classical exact if nominalStep f x u ∈ R then r₁ x u else r₂
/-- Definitional equality for `cisGeneralReward`. -/
theorem cisGeneralReward_def (f : X → U → W → X) (R : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) :
    cisGeneralReward f R r₁ r₂ x u =
      by classical exact if nominalStep f x u ∈ R then r₁ x u else r₂ := by rfl
/-- Evaluation of `cisGeneralReward` on safe actions (`f x u 0 ∈ R`). -/
@[simp, grind =]
lemma cisGeneralReward_of_mem {f : X → U → W → X} {R : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} (hmem : f x u 0 ∈ R) :
    cisGeneralReward f R r₁ r₂ x u = r₁ x u := by
  classical rw [cisGeneralReward_def, nominalStep_apply]; split_ifs; rfl
/-- Evaluation of `cisGeneralReward` on unsafe actions (`f x u 0 ∉ R`). -/
@[simp, grind =]
lemma cisGeneralReward_of_notMem {f : X → U → W → X} {R : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} (hnmem : f x u 0 ∉ R) :
    cisGeneralReward f R r₁ r₂ x u = r₂ := by
  classical rw [cisGeneralReward_def, nominalStep_apply]; split_ifs; rfl

/-- When `r₂ < r₁ x u`, `cisGeneralReward` strictly exceeds `r₂` iff `nominalStep f x u ∈ R`. -/
theorem r₂_lt_cisGeneralReward_iff {f : X → U → W → X} {R : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} (hlt : r₂ < r₁ x u) :
    r₂ < cisGeneralReward f R r₁ r₂ x u ↔ nominalStep f x u ∈ R := by
  by_cases hmem : f x u 0 ∈ R
  · rw [cisGeneralReward_of_mem hmem, nominalStep_apply]; exact iff_of_true hlt hmem
  · rw [cisGeneralReward_of_notMem hmem, nominalStep_apply]; exact iff_of_false (lt_irrefl r₂) hmem

/-- When `r₂ < r₁ x u`, `cisGeneralReward` equals `r₂` iff `nominalStep f x u ∉ R`. -/
theorem cisGeneralReward_eq_r₂_iff {f : X → U → W → X} {R : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} (hlt : r₂ < r₁ x u) :
    cisGeneralReward f R r₁ r₂ x u = r₂ ↔ nominalStep f x u ∉ R := by
  by_cases hmem : f x u 0 ∈ R
  · rw [cisGeneralReward_of_mem hmem, nominalStep_apply]
    exact iff_of_false hlt.ne' (not_not.mpr hmem)
  · rw [cisGeneralReward_of_notMem hmem, nominalStep_apply]; exact iff_of_true rfl hmem

/-- Constant-reward CIS indicator (`\label{eqn:reward_general}`) assigning `r₁` when
`nominalStep f x u ∈ R` and `r₂` otherwise. -/
noncomputable def cisIndicatorReward (f : X → U → W → X) (R : Set X) (r₁ r₂ : ℝ) (x : X)
    (u : U) : ℝ :=
  cisGeneralReward f R (fun _ _ ↦ r₁) r₂ x u
/-- Definitional equality for `cisIndicatorReward`. -/
theorem cisIndicatorReward_def (f : X → U → W → X) (R : Set X) (r₁ r₂ : ℝ) (x : X) (u : U) :
    cisIndicatorReward f R r₁ r₂ x u = cisGeneralReward f R (fun _ _ ↦ r₁) r₂ x u := by rfl
/-- Evaluation of `cisIndicatorReward` when `f x u 0 ∈ R`. -/
@[simp, grind =]
lemma cisIndicatorReward_of_mem {f : X → U → W → X} {R : Set X} {r₁ r₂ : ℝ} {x : X} {u : U}
    (hmem : f x u 0 ∈ R) : cisIndicatorReward f R r₁ r₂ x u = r₁ := by
  rw [cisIndicatorReward_def, cisGeneralReward_of_mem hmem]
/-- Evaluation of `cisIndicatorReward` when `f x u 0 ∉ R`. -/
@[simp, grind =]
lemma cisIndicatorReward_of_notMem {f : X → U → W → X} {R : Set X} {r₁ r₂ : ℝ} {x : X} {u : U}
    (hnmem : f x u 0 ∉ R) : cisIndicatorReward f R r₁ r₂ x u = r₂ := by
  rw [cisIndicatorReward_def, cisGeneralReward_of_notMem hnmem]

/-- Under `r₁ > r₂`, `cisIndicatorReward` strictly exceeds `r₂` iff `nominalStep f x u ∈ R`. -/
theorem r₂_lt_cisIndicatorReward_iff {f : X → U → W → X} {R : Set X} {r₁ r₂ : ℝ} {x : X} {u : U}
    (hlt : r₂ < r₁) : r₂ < cisIndicatorReward f R r₁ r₂ x u ↔ nominalStep f x u ∈ R :=
  r₂_lt_cisGeneralReward_iff hlt

/-- Under `r₁ > r₂`, `cisIndicatorReward` equals `r₁` iff `nominalStep f x u ∈ R`. -/
theorem cisIndicatorReward_eq_r₁_iff {f : X → U → W → X} {R : Set X} {r₁ r₂ : ℝ} {x : X} {u : U}
    (hlt : r₂ < r₁) : cisIndicatorReward f R r₁ r₂ x u = r₁ ↔ nominalStep f x u ∈ R := by
  by_cases hmem : f x u 0 ∈ R
  · rw [cisIndicatorReward_of_mem hmem, nominalStep_apply]; exact iff_of_true rfl hmem
  · rw [cisIndicatorReward_of_notMem hmem, nominalStep_apply]; exact iff_of_false hlt.ne hmem

end CISReward

/-! ### 2. Initial-State Sampling, State Reset, and Gridworld (`\label{fig:grid_world}`) -/

section OfflineSamplingAndReset

section InitialSampling

variable {X U W : Type*} [Zero W]

/-- **Necessity of initial-state sampling inside the maximal CIS (`\label{sec:proposed_offline}`)**:
if `R` is the greatest CIS inside `X_set` under `U_set` and `x₀ ∉ R`, no admissible sequence `u`
keeps `nominalTrajectory f x₀ u` inside `X_set` forever. -/
theorem not_exists_safe_nominalTrajectory_of_notMem_greatest_cis {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hmax : IsGreatest {Ω : Set X | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R)
    {x₀ : X} (hx₀ : x₀ ∉ R) :
    ¬ ∃ u : ℕ → U, (∀ k, u k ∈ U_set) ∧ ∀ k, nominalTrajectory f x₀ u k ∈ X_set := by
  rintro ⟨u, hu, htraj⟩
  let Ω : Set X := Set.range (nominalTrajectory f x₀ u)
  have hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω := by
    rw [Dynamics.isControlInvariantSet_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact htraj k
    · rintro _ ⟨k, rfl⟩; exact ⟨u k, hu k, ⟨k + 1, nominalTrajectory_succ f x₀ u k⟩⟩
  exact hx₀ (hmax.2 hcis ⟨0, nominalTrajectory_zero f x₀ u⟩)

/-- **Policy form of initial-state sampling necessity**: if `R` is the greatest CIS inside `X_set`
under `U_set` and `x₀ ∉ R`, no policy `π` keeps `closedLoopNominalTrajectory` in `X_set`. -/
theorem not_exists_safe_policy_of_notMem_greatest_cis {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hmax : IsGreatest {Ω : Set X | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R)
    {x₀ : X} (hx₀ : x₀ ∉ R) :
    ¬ ∃ π : X → U, (∀ x ∈ X_set, π x ∈ U_set) ∧
      ∀ k, closedLoopNominalTrajectory f π x₀ k ∈ X_set := by
  rintro ⟨π, hπ, htraj⟩
  refine not_exists_safe_nominalTrajectory_of_notMem_greatest_cis hmax hx₀
    ⟨fun k ↦ π (closedLoopNominalTrajectory f π x₀ k), fun k ↦ hπ _ (htraj k), fun k ↦ ?_⟩
  rw [← closedLoopNominalTrajectory_eq_nominalTrajectory]; exact htraj k

/-- **One-step no-return into maximal CIS (`\label{sec:proposed_offline}`)**: if `R` is the
greatest CIS inside `X_set` under `U_set`, `x ∈ X_set`, and `x ∉ R`, then no `u ∈ U_set` steers
`x` into `R` in one step. -/
theorem not_exists_step_into_greatest_cis_of_mem_diff {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hmax : IsGreatest {Ω : Set X | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R)
    {x : X} (hxX : x ∈ X_set) (hxR : x ∉ R) :
    ¬ ∃ u ∈ U_set, nominalStep f x u ∈ R := by
  rintro ⟨u, hu, hstep⟩
  have hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set (insert x R) := by
    rw [Dynamics.isControlInvariantSet_iff]
    refine ⟨Set.insert_subset hxX hmax.1.subset, ?_⟩
    rintro y (rfl | hy)
    · exact ⟨u, hu, Set.mem_insert_of_mem _ hstep⟩
    · obtain ⟨v, hv, hvy⟩ := hmax.1.exists_step_mem hy
      exact ⟨v, hv, Set.mem_insert_of_mem _ hvy⟩
  exact hxR (hmax.2 hcis (Set.mem_insert x R))

/-- **Finite-step no-return into maximal CIS (`\label{sec:proposed_offline}`)**: starting from
`x₀ ∉ R` under admissible inputs `u k ∈ U_set`, while the trajectory stays in `X_set` for steps
`0, ..., m - 1` (which implies `x₀ ∈ X_set` for `m ≥ 1`), it cannot enter `R` at step `m`. -/
theorem not_exists_trajectory_into_greatest_cis_of_notMem {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hmax : IsGreatest {Ω : Set X | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R)
    {x₀ : X} (hx₀R : x₀ ∉ R) {u : ℕ → U} (hu : ∀ k, u k ∈ U_set)
    {m : ℕ} (hm : ∀ j < m, nominalTrajectory f x₀ u j ∈ X_set) :
    nominalTrajectory f x₀ u m ∉ R := by
  induction m with
  | zero => simpa using hx₀R
  | succ m ih =>
    have hmR : nominalTrajectory f x₀ u m ∉ R := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hmX : nominalTrajectory f x₀ u m ∈ X_set := hm m (Nat.lt_succ_self m)
    intro hsucc; rw [nominalTrajectory_succ] at hsucc
    exact not_exists_step_into_greatest_cis_of_mem_diff hmax hmX hmR ⟨u m, hu m, hsucc⟩

end InitialSampling

section StateReset

variable {X U W : Type*} [Zero W]

/-- Offline boundary state-reset transition (`\label{sec:proposed_offline}`): advances to
`nominalStep f x u` if it lies in `R`, otherwise resets to `x`. -/
noncomputable def stateResetStep (f : X → U → W → X) (R : Set X) (x : X) (u : U) : X :=
  by classical exact if nominalStep f x u ∈ R then nominalStep f x u else x
/-- Definitional equality for `stateResetStep`. -/
theorem stateResetStep_def (f : X → U → W → X) (R : Set X) (x : X) (u : U) :
    stateResetStep f R x u =
      by classical exact if nominalStep f x u ∈ R then nominalStep f x u else x := by rfl
/-- Evaluation of `stateResetStep` when `f x u 0 ∈ R`. -/
@[simp, grind =]
lemma stateResetStep_of_mem {f : X → U → W → X} {R : Set X} {x : X} {u : U}
    (hmem : f x u 0 ∈ R) : stateResetStep f R x u = f x u 0 := by
  classical rw [stateResetStep_def, nominalStep_apply]; split_ifs; rfl
/-- Evaluation of `stateResetStep` when `f x u 0 ∉ R`. -/
@[simp, grind =]
lemma stateResetStep_of_notMem {f : X → U → W → X} {R : Set X} {x : X} {u : U}
    (hnmem : f x u 0 ∉ R) : stateResetStep f R x u = x := by
  classical rw [stateResetStep_def, nominalStep_apply]; split_ifs; rfl

/-- One-step invariance of `R` under `stateResetStep` for arbitrary inputs `u`. -/
theorem stateResetStep_mem {f : X → U → W → X} {R : Set X} {x : X} (hx : x ∈ R) (u : U) :
    stateResetStep f R x u ∈ R := by
  by_cases hmem : f x u 0 ∈ R
  · rw [stateResetStep_of_mem hmem]; exact hmem
  · rw [stateResetStep_of_notMem hmem]; exact hx

/-- Offline training rollout generated by `stateResetStep`. -/
noncomputable def stateResetTrajectory (f : X → U → W → X) (R : Set X) (x₀ : X) (u : ℕ → U) :
    ℕ → X :=
  Dynamics.stateRollout (fun _ ↦ stateResetStep f R) x₀ u
/-- Definitional equality for `stateResetTrajectory`. -/
theorem stateResetTrajectory_def (f : X → U → W → X) (R : Set X) (x₀ : X) (u : ℕ → U) :
    stateResetTrajectory f R x₀ u = Dynamics.stateRollout (fun _ ↦ stateResetStep f R) x₀ u := by
  rfl
/-- At step `0`, `stateResetTrajectory` equals `x₀`. -/
@[simp, grind =]
lemma stateResetTrajectory_zero (f : X → U → W → X) (R : Set X) (x₀ : X) (u : ℕ → U) :
    stateResetTrajectory f R x₀ u 0 = x₀ := Dynamics.stateRollout_zero _ _ _
/-- One-step update for `stateResetTrajectory`. -/
@[simp, grind =]
lemma stateResetTrajectory_succ (f : X → U → W → X) (R : Set X) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    stateResetTrajectory f R x₀ u (k + 1) =
      stateResetStep f R (stateResetTrajectory f R x₀ u k) (u k) :=
  Dynamics.stateRollout_succ _ _ _ k

/-- Starting from `x₀ ∈ R`, `stateResetTrajectory` stays inside `R` at every step `k`. -/
theorem stateResetTrajectory_mem {f : X → U → W → X} {R : Set X} {x₀ : X} (hx₀ : x₀ ∈ R)
    (u : ℕ → U) (k : ℕ) : stateResetTrajectory f R x₀ u k ∈ R := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => rw [stateResetTrajectory_succ]; exact stateResetStep_mem ih (u k)

/-- When every action along `u` keeps `nominalTrajectory` in `R`, `stateResetTrajectory`
coincides with `nominalTrajectory`. -/
theorem stateResetTrajectory_eq_nominalTrajectory_of_safe {f : X → U → W → X} {R : Set X}
    {x₀ : X} {u : ℕ → U} (hsafe : ∀ k, nominalTrajectory f x₀ u (k + 1) ∈ R) :
    stateResetTrajectory f R x₀ u = nominalTrajectory f x₀ u := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : f (nominalTrajectory f x₀ u k) (u k) 0 ∈ R := by
      have hk' := hsafe k; rwa [nominalTrajectory_succ] at hk'
    rw [stateResetTrajectory_succ, ih, stateResetStep_of_mem hk, nominalTrajectory_succ,
      nominalStep_apply]

/-- Offline training RL data tuple `(x_k, u_k, r_{k+1}, x̂_{k+1})` (`\label{eqn:data_tuple}`). -/
noncomputable def stateResetDataTuple (f : X → U → W → X) (R : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) : RLDataTuple X U :=
  (x, u, cisGeneralReward f R r₁ r₂ x u, nominalStep f x u)
/-- Definitional equality for `stateResetDataTuple`. -/
theorem stateResetDataTuple_def (f : X → U → W → X) (R : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) :
    stateResetDataTuple f R r₁ r₂ x u = (x, u, cisGeneralReward f R r₁ r₂ x u, nominalStep f x u) :=
  by rfl

end StateReset

section Gridworld

/-- Membership predicate `0 ≤ row ≤ 4 ∧ 0 ≤ col ≤ 4` for the $5 \times 5$ Gridworld cells. -/
def gridworldInBounds (s : GridworldCell) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ 4 ∧ 0 ≤ s.2 ∧ s.2 ≤ 4
/-- Definitional equality for `gridworldInBounds`. -/
theorem gridworldInBounds_def (s : GridworldCell) :
    gridworldInBounds s = (0 ≤ s.1 ∧ s.1 ≤ 4 ∧ 0 ≤ s.2 ∧ s.2 ≤ 4) := by rfl
/-- Decidability instance for `gridworldInBounds`. -/
instance instDecidablePredGridworldInBounds : DecidablePred gridworldInBounds :=
  fun s ↦ inferInstanceAs (Decidable (0 ≤ s.1 ∧ s.1 ≤ 4 ∧ 0 ≤ s.2 ∧ s.2 ≤ 4))

/-- Unconstrained one-step Gridworld transition (`\label{fig:grid_world}`): `A = (0, 1) ↦ (4, 1)`
and `B = (0, 3) ↦ (2, 3)` under any action; other cells step one unit in the cardinal direction. -/
def gridworldRawStep (s : GridworldCell) (a : GridworldAction) : GridworldCell :=
  if s = (0, 1) then (4, 1)
  else if s = (0, 3) then (2, 3)
  else match a with
    | .north => (s.1 - 1, s.2)
    | .south => (s.1 + 1, s.2)
    | .east => (s.1, s.2 + 1)
    | .west => (s.1, s.2 - 1)
/-- Definitional equality for `gridworldRawStep`. -/
theorem gridworldRawStep_def (s : GridworldCell) (a : GridworldAction) :
    gridworldRawStep s a =
      if s = (0, 1) then (4, 1)
      else if s = (0, 3) then (2, 3)
      else match a with
        | .north => (s.1 - 1, s.2)
        | .south => (s.1 + 1, s.2)
        | .east => (s.1, s.2 + 1)
        | .west => (s.1, s.2 - 1) := by rfl

/-- Boundary-clamped $5 \times 5$ Gridworld transition: off-grid moves stay at `s`. -/
def gridworldStep (s : GridworldCell) (a : GridworldAction) : GridworldCell :=
  if gridworldInBounds (gridworldRawStep s a) then gridworldRawStep s a else s
/-- Definitional equality for `gridworldStep`. -/
theorem gridworldStep_def (s : GridworldCell) (a : GridworldAction) :
    gridworldStep s a =
      if gridworldInBounds (gridworldRawStep s a) then gridworldRawStep s a else s := by rfl

/-- Gridworld reward (`\label{fig:grid_world}`): `+10` at `A`, `+5` at `B`, `-1` off-grid, `0`
otherwise. -/
def gridworldReward (s : GridworldCell) (a : GridworldAction) : ℝ :=
  if s = (0, 1) then 10
  else if s = (0, 3) then 5
  else if gridworldInBounds (gridworldRawStep s a) then 0
  else -1
/-- Definitional equality for `gridworldReward`. -/
theorem gridworldReward_def (s : GridworldCell) (a : GridworldAction) :
    gridworldReward s a =
      if s = (0, 1) then 10
      else if s = (0, 3) then 5
      else if gridworldInBounds (gridworldRawStep s a) then 0
      else -1 := by rfl

/-- The $5 \times 5$ grid `{s | gridworldInBounds s}` is a CIS for `gridworldRawStep`. -/
theorem gridworldInBounds_isControlInvariantSet :
    Dynamics.IsControlInvariantSet
      (nominalStep (fun s a (_ : Unit) ↦ gridworldRawStep s a))
      {s | gridworldInBounds s} Set.univ {s | gridworldInBounds s} := by
  rw [Dynamics.isControlInvariantSet_iff]
  refine ⟨Set.Subset.rfl, fun s hs ↦ ?_⟩
  rcases hs with ⟨hr0, hr4, hc0, hc4⟩
  by_cases hA : s = (0, 1)
  · refine ⟨.north, Set.mem_univ _, ?_⟩
    simp [nominalStep_apply, gridworldRawStep_def, gridworldInBounds_def, hA]
  · by_cases hB : s = (0, 3)
    · refine ⟨.north, Set.mem_univ _, ?_⟩
      simp [nominalStep_apply, gridworldRawStep_def, gridworldInBounds_def, hB]
    · by_cases hr : s.1 < 4
      · refine ⟨.south, Set.mem_univ _, ?_⟩
        simp only [nominalStep_apply, gridworldRawStep_def, hA, hB, ↓reduceIte,
          Set.mem_ofPred_eq, gridworldInBounds_def]; omega
      · refine ⟨.north, Set.mem_univ _, ?_⟩
        simp only [nominalStep_apply, gridworldRawStep_def, hA, hB, ↓reduceIte,
          Set.mem_ofPred_eq, gridworldInBounds_def]; omega

/-- **Gridworld correspondence (`\label{fig:grid_world}`)**: `gridworldStep` coincides identically
with `stateResetStep` applied to `gridworldRawStep` and `gridworldInBounds`. -/
theorem gridworldStep_eq_stateResetStep (s : GridworldCell) (a : GridworldAction) :
    gridworldStep s a =
      stateResetStep (fun s a (_ : Unit) ↦ gridworldRawStep s a) {s | gridworldInBounds s} s a := by
  by_cases hb : gridworldInBounds (gridworldRawStep s a)
  · rw [gridworldStep_def, stateResetStep_of_mem (by exact hb)]; split_ifs; rfl
  · rw [gridworldStep_def, stateResetStep_of_notMem (by exact hb)]; split_ifs; rfl

/-- Special-state transitions `A = (0, 1) ↦ (4, 1)` (`+10`) and `B = (0, 3) ↦ (2, 3)` (`+5`). -/
theorem gridworld_special_states (a : GridworldAction) :
    gridworldStep (0, 1) a = (4, 1) ∧ gridworldReward (0, 1) a = 10 ∧
      gridworldStep (0, 3) a = (2, 3) ∧ gridworldReward (0, 3) a = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gridworldStep_def, gridworldReward_def, gridworldRawStep_def,
    gridworldInBounds_def]

/-- Boundary self-loop witness: `.north` from `(0, 0)` resets to `(0, 0)` with reward `-1`. -/
theorem gridworld_boundary_reset_witness :
    gridworldStep (0, 0) .north = (0, 0) ∧ gridworldReward (0, 0) .north = -1 := by
  refine ⟨?_, ?_⟩ <;> simp [gridworldStep_def, gridworldReward_def, gridworldRawStep_def,
    gridworldInBounds_def]

end Gridworld
end OfflineSamplingAndReset

/-! ### 3. Control Objectives (`\label{sec:proposed_control_objectives}`) & CSTR Zone Bridge -/

section ControlObjectives

/-- Set-point tracking stage objective $r_1(x) = -\|x - x_s\|_p^q$
(`\label{sec:proposed_control_objectives}`). -/
noncomputable def setpointReward {n : ℕ} (p : ℝ≥0∞) (q : ℝ) (x_s x : Fin n → ℝ) : ℝ :=
  -(‖WithLp.toLp p (x - x_s)‖ ^ q)
/-- Definitional equality for `setpointReward`. -/
theorem setpointReward_def {n : ℕ} (p : ℝ≥0∞) (q : ℝ) (x_s x : Fin n → ℝ) :
    setpointReward p q x_s x = -(‖WithLp.toLp p (x - x_s)‖ ^ q) := by rfl

/-- Nonpositivity of `setpointReward` whenever `1 ≤ p`. -/
theorem setpointReward_nonpos {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : ℝ)
    (x_s x : Fin n → ℝ) : setpointReward p q x_s x ≤ 0 := by
  rw [setpointReward_def, Left.neg_nonpos_iff]
  exact Real.rpow_nonneg (norm_nonneg (WithLp.toLp p (x - x_s))) q

/-- At `x = x_s`, `setpointReward` vanishes for `1 ≤ p` and `0 < q`. -/
theorem setpointReward_self {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ} (hq : 0 < q)
    (x_s : Fin n → ℝ) : setpointReward p q x_s x_s = 0 := by
  rw [setpointReward_def, sub_self, WithLp.toLp_zero, norm_zero, Real.zero_rpow hq.ne', neg_zero]

/-- For `1 ≤ p` and `0 < q`, `setpointReward p q x_s x = 0` iff `x = x_s`. -/
theorem setpointReward_eq_zero_iff {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ} (hq : 0 < q)
    (x_s x : Fin n → ℝ) : setpointReward p q x_s x = 0 ↔ x = x_s := by
  rw [setpointReward_def, neg_eq_zero, Real.rpow_eq_zero (norm_nonneg _) hq.ne', norm_eq_zero,
    WithLp.toLp_eq_zero, sub_eq_zero]

/-- Economic maximization stage objective $r_1(x, u) = l_e(x, u)$
(`\label{sec:proposed_control_objectives}`). -/
def economicReward {X U : Type*} (l_e : X → U → ℝ) (x : X) (u : U) : ℝ := l_e x u
/-- Definitional equality for `economicReward`. -/
theorem economicReward_def {X U : Type*} (l_e : X → U → ℝ) (x : X) (u : U) :
    economicReward l_e x u = l_e x u := by rfl

/-- Zone-tracking stage objective $r_1(x) = -\inf_{x_z \in X_z} \|x - x_z\|_p^q$
(`\label{sec:proposed_control_objectives}`). -/
noncomputable def zoneTrackingReward {n : ℕ} (p : ℝ≥0∞) (q : ℝ) (X_z : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  -(sInf ((fun x_z ↦ ‖WithLp.toLp p (x - x_z)‖ ^ q) '' X_z))
/-- Definitional equality for `zoneTrackingReward`. -/
theorem zoneTrackingReward_def {n : ℕ} (p : ℝ≥0∞) (q : ℝ) (X_z : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    zoneTrackingReward p q X_z x =
      -(sInf ((fun x_z ↦ ‖WithLp.toLp p (x - x_z)‖ ^ q) '' X_z)) := by rfl

/-- Nonpositivity of `zoneTrackingReward` when `X_z` is nonempty and `1 ≤ p`. -/
theorem zoneTrackingReward_nonpos {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : ℝ)
    {X_z : Set (Fin n → ℝ)} (hne : X_z.Nonempty) (x : Fin n → ℝ) :
    zoneTrackingReward p q X_z x ≤ 0 := by
  rw [zoneTrackingReward_def, Left.neg_nonpos_iff]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x_z, _, rfl⟩
  exact Real.rpow_nonneg (norm_nonneg (WithLp.toLp p (x - x_z))) q

/-- Inside `X_z`, `zoneTrackingReward` attains `0` whenever `1 ≤ p` and `0 < q`. -/
theorem zoneTrackingReward_eq_zero_of_mem {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ} (hq : 0 < q)
    {X_z : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ X_z) :
    zoneTrackingReward p q X_z x = 0 := by
  have hle : zoneTrackingReward p q X_z x ≤ 0 := zoneTrackingReward_nonpos p q ⟨x, hx⟩ x
  have hge : 0 ≤ zoneTrackingReward p q X_z x := by
    rw [zoneTrackingReward_def, Left.nonneg_neg_iff]
    have hbb : BddBelow ((fun x_z ↦ ‖WithLp.toLp p (x - x_z)‖ ^ q) '' X_z) :=
      ⟨0, by rintro _ ⟨x_z, _, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) q⟩
    have h0 : ‖WithLp.toLp p (x - x)‖ ^ q = 0 := by
      rw [sub_self, WithLp.toLp_zero, norm_zero, Real.zero_rpow hq.ne']
    exact (csInf_le hbb ⟨x, hx, rfl⟩).trans h0.le
  exact le_antisymm hle hge

/-- For `1 ≤ p`, `0 < q`, and compact nonempty `X_z`, `zoneTrackingReward p q X_z x = 0` iff
`x ∈ X_z`. -/
theorem zoneTrackingReward_eq_zero_iff_of_isCompact {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ}
    (hq : 0 < q) {X_z : Set (Fin n → ℝ)} (hc : IsCompact X_z) (hne : X_z.Nonempty)
    (x : Fin n → ℝ) : zoneTrackingReward p q X_z x = 0 ↔ x ∈ X_z := by
  refine ⟨fun hzero ↦ ?_, zoneTrackingReward_eq_zero_of_mem p hq⟩
  have hcont : Continuous (fun x_z : Fin n → ℝ ↦ ‖WithLp.toLp p (x - x_z)‖ ^ q) :=
    (continuous_norm.comp ((PiLp.continuous_toLp p (fun _ : Fin n ↦ ℝ)).comp
      (continuous_const.sub continuous_id))).rpow_const fun _ ↦ Or.inr hq.le
  obtain ⟨x_z, hx_z, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  have hinf_eq : sInf ((fun y ↦ ‖WithLp.toLp p (x - y)‖ ^ q) '' X_z) =
      ‖WithLp.toLp p (x - x_z)‖ ^ q := by
    refine le_antisymm (csInf_le
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) q⟩
      ⟨x_z, hx_z, rfl⟩) (le_csInf (hne.image _) fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hmin hy)
  rw [zoneTrackingReward_def, hinf_eq, neg_eq_zero,
    Real.rpow_eq_zero (norm_nonneg _) hq.ne', norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero]
    at hzero
  rwa [hzero]

/-- **Safety-optimality compatibility ($\min r_1 > r_2$)**: when `r₂ < r₁ x u` on `R ×ˢ U_set`,
`cisGeneralReward f R r₁ r₂ x u > r₂` iff `nominalStep f x u ∈ R`. -/
theorem cisGeneralReward_separates_of_lt {X U W : Type*} [Zero W] {f : X → U → W → X}
    {R : Set X} {U_set : Set U} {r₁ : X → U → ℝ} {r₂ : ℝ}
    (hmin : ∀ x ∈ R, ∀ u ∈ U_set, r₂ < r₁ x u) {x : X} (hx : x ∈ R) {u : U} (hu : u ∈ U_set) :
    r₂ < cisGeneralReward f R r₁ r₂ x u ↔ nominalStep f x u ∈ R :=
  r₂_lt_cisGeneralReward_iff (hmin x hx u hu)

/-- Target temperature band `X_z = {z | 348 ≤ z 1 ∧ z 1 ≤ 352}` for the CSTR zone-tracking
objective. -/
def cstrTargetZone : Set (Fin 2 → ℝ) := {z | 348 ≤ z 1 ∧ z 1 ≤ 352}
/-- Definitional equality for `cstrTargetZone`. -/
theorem cstrTargetZone_def : cstrTargetZone = {z : Fin 2 → ℝ | 348 ≤ z 1 ∧ z 1 ≤ 352} := by rfl
/-- Membership characterization for `cstrTargetZone`. -/
@[simp, grind =]
theorem mem_cstrTargetZone_iff {z : Fin 2 → ℝ} :
    z ∈ cstrTargetZone ↔ 348 ≤ z 1 ∧ z 1 ≤ 352 := Iff.rfl

private lemma norm_sq_piLp_two_fin_two (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ (2 : ℝ) = v 0 ^ 2 + v 1 ^ 2 := by
  rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **CSTR zone penalty as $\ell_2^2$ zone-tracking reward**: `cstrZonePenalty x` equals
`300 * zoneTrackingReward 2 2 cstrTargetZone x`. -/
theorem cstrZonePenalty_eq_mul_zoneTrackingReward (x : Fin 2 → ℝ) :
    cstrZonePenalty x = 300 * zoneTrackingReward 2 2 cstrTargetZone x := by
  let z₁ : ℝ := min 352 (max 348 (x 1))
  have hz₁_lt : x 1 < 348 → z₁ = 348 := fun h ↦ by
    dsimp only [z₁]; rw [max_eq_left h.le, min_eq_right (by norm_num)]
  have hz₁_mid : 348 ≤ x 1 → x 1 ≤ 352 → z₁ = x 1 := fun h1 h2 ↦ by
    dsimp only [z₁]; rw [max_eq_right h1, min_eq_right h2]
  have hz₁_gt : 352 < x 1 → z₁ = 352 := fun h ↦ by
    dsimp only [z₁]; rw [max_eq_right (by linarith), min_eq_left h.le]
  let zStar : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 else z₁
  have hzStar_mem : zStar ∈ cstrTargetZone :=
    ⟨le_min (by norm_num) (le_max_left 348 _), min_le_left 352 _⟩
  have hsq_zStar : ‖WithLp.toLp 2 (x - zStar)‖ ^ (2 : ℝ) = (x 1 - z₁) ^ 2 := by
    rw [norm_sq_piLp_two_fin_two]; simp [zStar]
  have hmin_all : ∀ z ∈ cstrTargetZone, (x 1 - z₁) ^ 2 ≤ ‖WithLp.toLp 2 (x - z)‖ ^ (2 : ℝ) := by
    intro z hz; rw [mem_cstrTargetZone_iff] at hz
    rw [norm_sq_piLp_two_fin_two, Pi.sub_apply, Pi.sub_apply]
    have hcoord : (x 1 - z₁) ^ 2 ≤ (x 1 - z 1) ^ 2 := by
      rcases lt_or_ge (x 1) 348 with hlt | hge
      · rw [hz₁_lt hlt]; nlinarith [hz.1]
      · rcases le_or_gt (x 1) 352 with hle | hgt
        · rw [hz₁_mid hge hle, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [hz₁_gt hgt]; nlinarith [hz.2]
    linarith [sq_nonneg (x 0 - z 0)]
  have hne : ((fun z ↦ ‖WithLp.toLp 2 (x - z)‖ ^ (2 : ℝ)) '' cstrTargetZone).Nonempty :=
    ⟨_, ⟨zStar, hzStar_mem, rfl⟩⟩
  have hbb : BddBelow ((fun z ↦ ‖WithLp.toLp 2 (x - z)‖ ^ (2 : ℝ)) '' cstrTargetZone) :=
    ⟨(x 1 - z₁) ^ 2, by rintro _ ⟨z, hz, rfl⟩; exact hmin_all z hz⟩
  have hinf : sInf ((fun z ↦ ‖WithLp.toLp 2 (x - z)‖ ^ (2 : ℝ)) '' cstrTargetZone) =
      (x 1 - z₁) ^ 2 :=
    le_antisymm ((csInf_le hbb ⟨zStar, hzStar_mem, rfl⟩).trans hsq_zStar.le)
      (le_csInf hne fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hmin_all z hz)
  rw [zoneTrackingReward_def, hinf, cstrZonePenalty_def]
  split_ifs with hlt hle
  · rw [hz₁_lt hlt]; ring
  · rw [hz₁_mid (not_lt.mp hlt) hle, sub_self]; ring
  · rw [hz₁_gt (not_le.mp hle)]; ring

/-- **CSTR economic reward as `cisGeneralReward` (`\label{eqn:reward_eco}`)**: instantiating
`cisGeneralReward` with `economicReward`, `cstrEulerStep dt`, and `-1000` yields `cstrEcoReward`. -/
theorem cstrEcoReward_eq_cisGeneralReward (dt : ℝ) (R : Set (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) :
    cisGeneralReward (cstrEulerStep dt) R
        (fun y _ ↦ economicReward (fun s (_ : Unit) ↦ cstrEconomicStage s) y ()) (-1000) x u =
      cstrEcoReward R x (cstrEulerStep dt x u 0) := by
  by_cases hmem : cstrEulerStep dt x u 0 ∈ R
  · rw [cisGeneralReward_of_mem hmem, economicReward_def, cstrEcoReward_of_mem hmem]
  · rw [cisGeneralReward_of_notMem hmem, cstrEcoReward_of_notMem hmem]

/-- **CSTR economic-zone reward as `cisGeneralReward` (`\label{eqn:reward_zone}`)**: instantiating
`cisGeneralReward` with `economicReward + 300 * zoneTrackingReward 2 2 cstrTargetZone` and `-1000`
yields `cstrEcoZoneReward`. -/
theorem cstrEcoZoneReward_eq_cisGeneralReward (dt : ℝ) (R : Set (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) :
    cisGeneralReward (cstrEulerStep dt) R
        (fun y _ ↦ economicReward (fun s (_ : Unit) ↦ cstrEconomicStage s) y () +
          300 * zoneTrackingReward 2 2 cstrTargetZone y) (-1000) x u =
      cstrEcoZoneReward R x (cstrEulerStep dt x u 0) := by
  by_cases hmem : cstrEulerStep dt x u 0 ∈ R
  · rw [cisGeneralReward_of_mem hmem, economicReward_def,
      ← cstrZonePenalty_eq_mul_zoneTrackingReward, cstrEcoZoneReward_of_mem hmem]
  · rw [cisGeneralReward_of_notMem hmem, cstrEcoZoneReward_of_notMem hmem]

end ControlObjectives

/-! ### 4. Bounded Online Safety Supervisor (`\label{alg:two}`) -/

section BoundedSupervisor

variable {X U W Θ : Type*} [Zero W]

/-- Finite-budget Safety Supervisor (`\label{alg:two}`, `\label{fig:proposed_alg}`): checks whether
`nominalStep f x (π θ x) ∈ R`; otherwise performs up to `maxItr` online updates at `x`, falling
back to `backup x` if all `maxItr` updates remain unsafe. -/
noncomputable def safetySupervisorBounded (f : X → U → W → X) (R : Set X)
    (r : X → U → X → ℝ) (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ)
    (backup : X → U) : ℕ → Θ → X → U × Θ
  | 0, θ, x => by
    classical
    let u := π θ x
    exact if nominalStep f x u ∈ R then (u, θ) else (backup x, θ)
  | maxItr + 1, θ, x => by
    classical
    let u := π θ x
    let xNext := nominalStep f x u
    exact if xNext ∈ R then (u, θ)
      else safetySupervisorBounded f R r π updatePolicy backup maxItr
        (updatePolicy θ (x, u, r x u xNext, xNext)) x
/-- Base-case evaluation (`maxItr = 0`) of `safetySupervisorBounded`. -/
theorem safetySupervisorBounded_zero (f : X → U → W → X) (R : Set X) (r : X → U → X → ℝ)
    (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ) (backup : X → U) (θ : Θ) (x : X) :
    safetySupervisorBounded f R r π updatePolicy backup 0 θ x =
      by classical exact if nominalStep f x (π θ x) ∈ R then (π θ x, θ) else (backup x, θ) := by
  rfl
/-- Inductive step (`maxItr + 1`) of `safetySupervisorBounded`. -/
theorem safetySupervisorBounded_succ (f : X → U → W → X) (R : Set X) (r : X → U → X → ℝ)
    (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ) (backup : X → U)
    (maxItr : ℕ) (θ : Θ) (x : X) :
    safetySupervisorBounded f R r π updatePolicy backup (maxItr + 1) θ x =
      by classical
        let u := π θ x
        let xNext := nominalStep f x u
        exact if xNext ∈ R then (u, θ)
          else safetySupervisorBounded f R r π updatePolicy backup maxItr
            (updatePolicy θ (x, u, r x u xNext, xNext)) x := by rfl

/-- One-step safety guarantee for `safetySupervisorBounded` with a valid backup table `backup`. -/
theorem safetySupervisorBounded_safe {f : X → U → W → X} {R : Set X} {U_set : Set U}
    (r : X → U → X → ℝ) {π : Θ → X → U} (updatePolicy : Θ → RLDataTuple X U → Θ)
    {backup : X → U} (hπ : ∀ θ x, x ∈ R → π θ x ∈ U_set)
    (hbackup : ∀ x ∈ R, backup x ∈ U_set ∧ nominalStep f x (backup x) ∈ R)
    (maxItr : ℕ) (θ : Θ) {x : X} (hx : x ∈ R) :
    let res := safetySupervisorBounded f R r π updatePolicy backup maxItr θ x
    res.1 ∈ U_set ∧ nominalStep f x res.1 ∈ R := by
  induction maxItr generalizing θ with
  | zero =>
    classical rw [safetySupervisorBounded_zero]; split_ifs with hsafe
    · exact ⟨hπ θ x hx, hsafe⟩
    · exact hbackup x hx
  | succ maxItr ih =>
    classical rw [safetySupervisorBounded_succ]; dsimp only; split_ifs with hsafe
    · exact ⟨hπ θ x hx, hsafe⟩
    · exact ih (updatePolicy θ (x, π θ x, r x (π θ x) (nominalStep f x (π θ x)),
        nominalStep f x (π θ x)))

/-- Closed-loop online state-agent trajectory generated by `safetySupervisorBounded`. -/
noncomputable def safetySupervisorBoundedTrajectory (f : X → U → W → X) (R : Set X)
    (r : X → U → X → ℝ) (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ)
    (backup : X → U) (maxItr : ℕ) (x₀ : X) (θ₀ : Θ) : ℕ → X × Θ
  | 0 => (x₀, θ₀)
  | k + 1 =>
      let prev := safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k
      let res := safetySupervisorBounded f R r π updatePolicy backup maxItr prev.2 prev.1
      (nominalStep f prev.1 res.1, res.2)
/-- At step `0`, `safetySupervisorBoundedTrajectory` equals `(x₀, θ₀)`. -/
@[simp, grind =]
lemma safetySupervisorBoundedTrajectory_zero (f : X → U → W → X) (R : Set X) (r : X → U → X → ℝ)
    (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ) (backup : X → U)
    (maxItr : ℕ) (x₀ : X) (θ₀ : Θ) :
    safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ 0 = (x₀, θ₀) := by
  rfl
/-- One-step update of `safetySupervisorBoundedTrajectory`. -/
@[simp, grind =]
lemma safetySupervisorBoundedTrajectory_succ (f : X → U → W → X) (R : Set X) (r : X → U → X → ℝ)
    (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ) (backup : X → U)
    (maxItr : ℕ) (x₀ : X) (θ₀ : Θ) (k : ℕ) :
    safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ (k + 1) =
      let prev := safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k
      let res := safetySupervisorBounded f R r π updatePolicy backup maxItr prev.2 prev.1
      (nominalStep f prev.1 res.1, res.2) := by rfl

/-- Action applied at step `k` along `safetySupervisorBoundedTrajectory`. -/
noncomputable def safetySupervisorBoundedAction (f : X → U → W → X) (R : Set X)
    (r : X → U → X → ℝ) (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ)
    (backup : X → U) (maxItr : ℕ) (x₀ : X) (θ₀ : Θ) (k : ℕ) : U :=
  let prev := safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k
  (safetySupervisorBounded f R r π updatePolicy backup maxItr prev.2 prev.1).1
/-- Definitional equality for `safetySupervisorBoundedAction`. -/
theorem safetySupervisorBoundedAction_def (f : X → U → W → X) (R : Set X) (r : X → U → X → ℝ)
    (π : Θ → X → U) (updatePolicy : Θ → RLDataTuple X U → Θ) (backup : X → U)
    (maxItr : ℕ) (x₀ : X) (θ₀ : Θ) (k : ℕ) :
    safetySupervisorBoundedAction f R r π updatePolicy backup maxItr x₀ θ₀ k =
      let prev := safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k
      (safetySupervisorBounded f R r π updatePolicy backup maxItr prev.2 prev.1).1 := by rfl

/-- Infinite-horizon closed-loop stability and input admissibility of `safetySupervisorBounded`
for any finite `maxItr : ℕ` (including `maxItr = 0`) when equipped with a valid backup table. -/
theorem safetySupervisorBoundedTrajectory_mem {f : X → U → W → X} {X_set R : Set X}
    {U_set : Set U} (r : X → U → X → ℝ) {π : Θ → X → U}
    (updatePolicy : Θ → RLDataTuple X U → Θ) {backup : X → U}
    (hsub : R ⊆ X_set) (hπ : ∀ θ x, x ∈ R → π θ x ∈ U_set)
    (hbackup : ∀ x ∈ R, backup x ∈ U_set ∧ nominalStep f x (backup x) ∈ R)
    (maxItr : ℕ) {x₀ : X} (hx₀ : x₀ ∈ R) (θ₀ : Θ) (k : ℕ) :
    (safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k).1 ∈ R ∧
      (safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ k).1 ∈ X_set ∧
      safetySupervisorBoundedAction f R r π updatePolicy backup maxItr x₀ θ₀ k ∈ U_set := by
  have hmem : ∀ n,
      (safetySupervisorBoundedTrajectory f R r π updatePolicy backup maxItr x₀ θ₀ n).1 ∈ R := by
    intro n
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      rw [safetySupervisorBoundedTrajectory_succ]
      exact (safetySupervisorBounded_safe r updatePolicy hπ hbackup maxItr _ ih).2
  refine ⟨hmem k, hsub (hmem k), ?_⟩
  rw [safetySupervisorBoundedAction_def]
  exact (safetySupervisorBounded_safe r updatePolicy hπ hbackup maxItr _ (hmem k)).1

/-- Every nominal control invariant set `R` (with `[Nonempty U]`) admits a valid backup table
`backup : X → U` for `safetySupervisorBounded`. -/
theorem exists_backup_table_of_isControlInvariantSet [Nonempty U] {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R) :
    ∃ backup : X → U, ∀ x ∈ R, backup x ∈ U_set ∧ nominalStep f x (backup x) ∈ R := by
  obtain ⟨π, hπU, hinv⟩ := exists_policy_of_isControlInvariantSet hcis
  exact ⟨π, fun x hx ↦ ⟨hπU x hx, hinv.mapsTo hx⟩⟩

end BoundedSupervisor

end Papers.arxiv_2305_15602
