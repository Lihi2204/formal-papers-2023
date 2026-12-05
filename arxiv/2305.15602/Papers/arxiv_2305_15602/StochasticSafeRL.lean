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
public import Papers.arxiv_2305_15602.MILPSafetyFilter
public import Papers.arxiv_2305_15602.CSTRVerification
public import PaperLib.Probability.Independence.BorelCantelli

import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Pairing

/-!
# Stochastic RCIS-Enhanced Safe Reinforcement Learning and Safety Supervisor
(`arXiv:2305.15602v1`, Section 4)

Formalization of Section 4 (`Main_v4.tex`) of Bo, Agyeman, Yin, and Liu (*"Control invariant set
enhanced safe reinforcement learning: improved sampling efficiency, guaranteed stability and
robustness"*, `arXiv:2305.15602v1`), proved under standard Lean axioms:
1. **RCIS reward (`\label{sec:proposed_stoc_offline}`, `\label{eqn:reward_general_stoc}`)**:
   `rcisGeneralReward`, `rcisIndicatorReward`, `r₂_lt_rcisGeneralReward_iff`,
   `r₂_lt_rcisIndicatorReward_iff`.
2. **Exclusion, containment, no-return (`Main_v4.tex:297, 309`)**:
   `not_exists_robust_policy_of_notMem_greatest_rcis`, `greatest_rcis_subset_greatest_cis`,
   `exists_mem_greatest_cis_notMem_greatest_rcis`,
   `not_exists_robust_step_into_greatest_rcis_of_mem_diff`,
   `not_exists_robust_trajectory_into_greatest_rcis_of_notMem`.
3. **MILP Supervisors & Theorem 2 (`\label{alg:two}`, `\label{eqn:opt_milp}`, `\label{the:2}`)**:
   bounded & unbounded supervisors, trajectories, actions,
   `exists_backup_table_of_isRobustControlInvariantSet`, `theorem_2_stochastic_stability`,
   `theorem_2_stochastic_stability_of_strict_margin`.
-/

public section

namespace Papers.arxiv_2305_15602

/-! ### 1. RCIS-Based Reward (`\label{eqn:reward_general_stoc}`) and Domain Exclusion -/

section RCISRewardAndExclusion

/-- General RCIS-based reward assigning `r₁ x u` when `xNext ∈ R_r` and penalty `r₂` otherwise. -/
noncomputable def rcisGeneralReward {X U : Type*} (R_r : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) (xNext : X) : ℝ :=
  by classical exact if xNext ∈ R_r then r₁ x u else r₂

/-- Definitional equality for `rcisGeneralReward`. -/
theorem rcisGeneralReward_def {X U : Type*} (R_r : Set X) (r₁ : X → U → ℝ) (r₂ : ℝ)
    (x : X) (u : U) (xNext : X) :
    rcisGeneralReward R_r r₁ r₂ x u xNext =
      (by classical exact if xNext ∈ R_r then r₁ x u else r₂) := by unfold rcisGeneralReward; rfl

/-- Evaluation of `rcisGeneralReward` when `xNext ∈ R_r`. -/
@[simp, grind =]
lemma rcisGeneralReward_of_mem {X U : Type*} {R_r : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hmem : xNext ∈ R_r) :
    rcisGeneralReward R_r r₁ r₂ x u xNext = r₁ x u := by
  classical rw [rcisGeneralReward_def]; split_ifs; rfl

/-- Evaluation of `rcisGeneralReward` when `xNext ∉ R_r`. -/
@[simp, grind =]
lemma rcisGeneralReward_of_notMem {X U : Type*} {R_r : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hnmem : xNext ∉ R_r) :
    rcisGeneralReward R_r r₁ r₂ x u xNext = r₂ := by
  classical rw [rcisGeneralReward_def]; split_ifs; rfl

/-- When `r₂ < r₁ x u`, `rcisGeneralReward` strictly exceeds `r₂` iff `xNext ∈ R_r`. -/
theorem r₂_lt_rcisGeneralReward_iff {X U : Type*} {R_r : Set X} {r₁ : X → U → ℝ} {r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hlt : r₂ < r₁ x u) :
    r₂ < rcisGeneralReward R_r r₁ r₂ x u xNext ↔ xNext ∈ R_r := by
  by_cases hmem : xNext ∈ R_r
  · rw [rcisGeneralReward_of_mem hmem]; exact iff_of_true hlt hmem
  · rw [rcisGeneralReward_of_notMem hmem]; exact iff_of_false (lt_irrefl r₂) hmem

/-- Constant-reward RCIS indicator (`\label{eqn:reward_general_stoc}`) assigning `r₁` when
`xNext ∈ R_r` and `r₂` otherwise. -/
noncomputable def rcisIndicatorReward {X U : Type*} (R_r : Set X) (r₁ r₂ : ℝ)
    (x : X) (u : U) (xNext : X) : ℝ :=
  rcisGeneralReward R_r (fun _ _ ↦ r₁) r₂ x u xNext

/-- Definitional equality for `rcisIndicatorReward`. -/
theorem rcisIndicatorReward_def {X U : Type*} (R_r : Set X) (r₁ r₂ : ℝ)
    (x : X) (u : U) (xNext : X) :
    rcisIndicatorReward R_r r₁ r₂ x u xNext =
      rcisGeneralReward R_r (fun _ _ ↦ r₁) r₂ x u xNext := by unfold rcisIndicatorReward; rfl

/-- Evaluation of `rcisIndicatorReward` when `xNext ∈ R_r`. -/
@[simp, grind =]
lemma rcisIndicatorReward_of_mem {X U : Type*} {R_r : Set X} {r₁ r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hmem : xNext ∈ R_r) :
    rcisIndicatorReward R_r r₁ r₂ x u xNext = r₁ := by
  rw [rcisIndicatorReward_def, rcisGeneralReward_of_mem hmem]

/-- Evaluation of `rcisIndicatorReward` when `xNext ∉ R_r`. -/
@[simp, grind =]
lemma rcisIndicatorReward_of_notMem {X U : Type*} {R_r : Set X} {r₁ r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hnmem : xNext ∉ R_r) :
    rcisIndicatorReward R_r r₁ r₂ x u xNext = r₂ := by
  rw [rcisIndicatorReward_def, rcisGeneralReward_of_notMem hnmem]

/-- Under `r₁ > r₂`, `rcisIndicatorReward` strictly exceeds `r₂` iff `xNext ∈ R_r`. -/
theorem r₂_lt_rcisIndicatorReward_iff {X U : Type*} {R_r : Set X} {r₁ r₂ : ℝ}
    {x : X} {u : U} {xNext : X} (hlt : r₂ < r₁) :
    r₂ < rcisIndicatorReward R_r r₁ r₂ x u xNext ↔ xNext ∈ R_r :=
  r₂_lt_rcisGeneralReward_iff hlt

/-- **Exclusion of non-RCIS states (`\label{sec:proposed_stoc_offline}`)**: if `R_r` is the
greatest RCIS for `(f, X_set, U_set, W_set)` with `W_set.Nonempty`, then for any `x₀ ∉ R_r`, no
policy `π : X → U` mapping `X_set` into `U_set` keeps `closedLoopUncertainTrajectory f π x₀ w k`
inside `X_set` for all disturbance sequences in `W_set` and all `k ≥ 0`. -/
theorem not_exists_robust_policy_of_notMem_greatest_rcis {X U W : Type*} {f : X → U → W → X}
    {X_set R_r : Set X} {U_set : Set U} {W_set : Set W} (hW : W_set.Nonempty)
    (hmax : IsGreatest
      {Ω : Set X | Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω} R_r)
    {x₀ : X} (hx₀ : x₀ ∉ R_r) :
    ¬ ∃ π : X → U, (∀ x ∈ X_set, π x ∈ U_set) ∧
      ∀ w : ℕ → W, (∀ k, w k ∈ W_set) →
        ∀ k, closedLoopUncertainTrajectory f π x₀ w k ∈ X_set := by
  rintro ⟨π, hπ, htraj⟩
  obtain ⟨w₀, hw₀⟩ := hW
  let Ω : Set X := {y : X | ∀ w : ℕ → W, (∀ k, w k ∈ W_set) →
    ∀ k, closedLoopUncertainTrajectory f π y w k ∈ X_set}
  have hsub : Ω ⊆ X_set := fun y hy ↦ by
    simpa [closedLoopUncertainTrajectory_zero] using hy (fun _ ↦ w₀) (fun _ ↦ hw₀) 0
  have hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω := by
    rw [Dynamics.isRobustControlInvariantSet_iff]
    refine ⟨hsub, fun y hy ↦ ⟨π y, hπ y (hsub hy), fun w₁ hw₁ w' hw' k ↦ ?_⟩⟩
    let w : ℕ → W := fun j ↦ match j with | 0 => w₁ | j + 1 => w' j
    have hw : ∀ j, w j ∈ W_set :=
      fun j ↦ by cases j with | zero => exact hw₁ | succ j => exact hw' j
    have hshift : ∀ m : ℕ, closedLoopUncertainTrajectory f π (f y (π y) w₁) w' m =
        closedLoopUncertainTrajectory f π y w (m + 1) := fun m ↦ by
      induction m with
      | zero => simp [w]
      | succ m ih => rw [closedLoopUncertainTrajectory_succ, closedLoopUncertainTrajectory_succ, ih]
    rw [hshift k]; exact hy w hw (k + 1)
  exact hx₀ (hmax.2 hrcis htraj)

/-- **CIS-vs.-RCIS containment (`Main_v4.tex:297`)**: whenever `0 ∈ W_set`, the greatest RCIS
`R_r` for `(f, X_set, U_set, W_set)` is contained in the greatest nominal CIS `R` for
`(nominalStep f, X_set, U_set)`. -/
theorem greatest_rcis_subset_greatest_cis {X U W : Type*} [Zero W] {f : X → U → W → X}
    {X_set R_r R : Set X} {U_set : Set U} {W_set : Set W} (h0 : (0 : W) ∈ W_set)
    (hmax_rcis : IsGreatest
      {Ω : Set X | Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω} R_r)
    (hmax_cis : IsGreatest
      {Ω : Set X | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R) :
    R_r ⊆ R :=
  hmax_cis.2 (isControlInvariantSet_nominal_of_rcis hmax_rcis.1 h0)

/-- **Strict CIS-vs.-RCIS separation witness (`Main_v4.tex:297`)**: for the 1D uncertain system
`f(x, u, w) = 2x + u + w` on `X_set = [-1, 1]`, `U_set = [-1, 1]`, `W_set = [-1/2, 1/2]`
(with `0 ∈ W_set`), the greatest CIS is `R = [-1, 1]` while the greatest RCIS is
`R_r = [-1/2, 1/2]`, so `R \ R_r` is nonempty (`1 ∈ R \ R_r`). -/
theorem exists_mem_greatest_cis_notMem_greatest_rcis :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (X_set U_set W_set R R_r : Set ℝ),
      (0 : ℝ) ∈ W_set ∧
      IsGreatest {Ω : Set ℝ | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R ∧
      IsGreatest {Ω : Set ℝ | Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω} R_r ∧
      R_r.Nonempty ∧ (R \ R_r).Nonempty := by
  let f : ℝ → ℝ → ℝ → ℝ := fun x u w ↦ 2 * x + u + w
  let X_set : Set ℝ := Set.Icc (-1) 1
  let U_set : Set ℝ := Set.Icc (-1) 1
  let W_set : Set ℝ := Set.Icc (-1 / 2) (1 / 2)
  let R : Set ℝ := Set.Icc (-1) 1
  let R_r : Set ℝ := Set.Icc (-1 / 2) (1 / 2)
  have hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R := by
    rw [Dynamics.isControlInvariantSet_iff]
    refine ⟨Set.Subset.rfl, fun x hx ↦ ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩⟩
    rw [nominalStep_apply]
    have hstep : f x (-x) 0 = x := by dsimp only [f]; ring
    rw [hstep]; exact hx
  have hcis_max : IsGreatest
      {Ω : Set ℝ | Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set Ω} R :=
    ⟨hcis, fun _ hΩ ↦ hΩ.subset⟩
  have hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R_r := by
    rw [Dynamics.isRobustControlInvariantSet_iff]
    refine ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx ↦ ?_⟩
    refine ⟨-2 * x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, fun w hw ↦ ?_⟩
    have hstep : f x (-2 * x) w = w := by dsimp only [f]; ring
    rw [hstep]; exact hw
  have hrcis_ub : ∀ Ω : Set ℝ,
      Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω → Ω ⊆ R_r := by
    intro Ω hΩ x hx
    have hΩne : Ω.Nonempty := ⟨x, hx⟩
    have hbddA : BddAbove Ω := ⟨1, fun y hy ↦ (hΩ.subset hy).2⟩
    have hbddB : BddBelow Ω := ⟨-1, fun y hy ↦ (hΩ.subset hy).1⟩
    have hsup : sSup Ω ≤ 1 / 2 := by
      by_contra hlt; push Not at hlt
      obtain ⟨y, hy, hygt⟩ := exists_lt_of_lt_csSup hΩne (show (sSup Ω + 1 / 2) / 2 < sSup Ω by
        linarith)
      obtain ⟨u, hu, hstep⟩ := hΩ.exists_step_mem hy
      have hle := le_csSup hbddA (hstep (1 / 2) ⟨by norm_num, by norm_num⟩)
      have hmin : 2 * y - 1 / 2 ≤ f y u (1 / 2) := by dsimp only [f]; linarith [hu.1]
      linarith
    have hinf : -1 / 2 ≤ sInf Ω := by
      by_contra hlt; push Not at hlt
      obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hΩne (show sInf Ω < (sInf Ω - 1 / 2) / 2 by
        linarith)
      obtain ⟨u, hu, hstep⟩ := hΩ.exists_step_mem hy
      have hge := csInf_le hbddB (hstep (-1 / 2) ⟨by norm_num, by norm_num⟩)
      have hmax : f y u (-1 / 2) ≤ 2 * y + 1 / 2 := by dsimp only [f]; linarith [hu.2]
      linarith
    exact ⟨hinf.trans (csInf_le hbddB hx), (le_csSup hbddA hx).trans hsup⟩
  refine ⟨f, X_set, U_set, W_set, R, R_r, ⟨by norm_num, by norm_num⟩, hcis_max,
    ⟨hrcis, hrcis_ub⟩, ⟨0, by norm_num, by norm_num⟩, ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  intro h1; linarith [h1.2]

/-- **One-step no-return into the greatest RCIS (`Main_v4.tex:309`)**: if `R_r` is the greatest
RCIS in `(f, X_set, U_set, W_set)` and `x ∈ X_set \ R_r`, then no admissible action `u ∈ U_set`
maps `x` into `R_r` uniformly over all `w ∈ W_set`. -/
theorem not_exists_robust_step_into_greatest_rcis_of_mem_diff {X U W : Type*}
    {f : X → U → W → X} {X_set R_r : Set X} {U_set : Set U} {W_set : Set W}
    (hmax : IsGreatest
      {Ω : Set X | Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω} R_r)
    {x : X} (hx : x ∈ X_set \ R_r) :
    ¬ ∃ u ∈ U_set, ∀ w ∈ W_set, f x u w ∈ R_r := by
  rintro ⟨u, hu, hstep⟩
  have hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set (R_r ∪ {x}) := by
    rw [Dynamics.isRobustControlInvariantSet_iff]
    refine ⟨Set.union_subset hmax.1.subset (Set.singleton_subset_iff.mpr hx.1), fun y hy ↦ ?_⟩
    rcases hy with hyR | rfl
    · obtain ⟨u', hu', hstep'⟩ := hmax.1.exists_step_mem hyR
      exact ⟨u', hu', fun w hw ↦ Or.inl (hstep' w hw)⟩
    · exact ⟨u, hu, fun w hw ↦ Or.inl (hstep w hw)⟩
  exact hx.2 (hmax.2 hrcis (Or.inr rfl))

private lemma closedLoopUncertainTrajectory_congr {X U W : Type*} (f : X → U → W → X)
    (π : X → U) (x₀ : X) {w₁ w₂ : ℕ → W} {k : ℕ} (hw : ∀ t < k, w₁ t = w₂ t) :
    closedLoopUncertainTrajectory f π x₀ w₁ k = closedLoopUncertainTrajectory f π x₀ w₂ k := by
  induction k with
  | zero => simp [closedLoopUncertainTrajectory_zero]
  | succ k ih =>
    rw [closedLoopUncertainTrajectory_succ, closedLoopUncertainTrajectory_succ,
      ih (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)), hw k (Nat.lt_succ_self k)]

/-- **Multi-step no-return from `X_set \ R_r` (`Main_v4.tex:309`)**: if `R_r` is the greatest RCIS
in `(f, X_set, U_set, W_set)`, `x₀ ∈ X_set \ R_r`, and `π : X → U` satisfies
`∀ x ∈ X_set, π x ∈ U_set`, then for every `m : ℕ`, either some admissible disturbance sequence
drives the trajectory outside `X_set` before step `m`, or there exists an admissible disturbance
sequence keeping `closedLoopUncertainTrajectory f π x₀ w m ∉ R_r`. -/
theorem not_exists_robust_trajectory_into_greatest_rcis_of_notMem {X U W : Type*}
    {f : X → U → W → X} {X_set R_r : Set X} {U_set : Set U} {W_set : Set W}
    (hmax : IsGreatest
      {Ω : Set X | Dynamics.IsRobustControlInvariantSet f X_set U_set W_set Ω} R_r)
    {x₀ : X} (hx₀ : x₀ ∈ X_set \ R_r) {π : X → U} (hπ : ∀ x ∈ X_set, π x ∈ U_set)
    (m : ℕ) :
    (∃ w : ℕ → W, (∀ j, w j ∈ W_set) ∧
      ∃ j < m, closedLoopUncertainTrajectory f π x₀ w j ∉ X_set) ∨
    (∃ w : ℕ → W, (∀ j, w j ∈ W_set) ∧
      closedLoopUncertainTrajectory f π x₀ w m ∉ R_r) := by
  classical
  have hstep0 : ¬ ∀ w ∈ W_set, f x₀ (π x₀) w ∈ R_r := fun hall ↦
    not_exists_robust_step_into_greatest_rcis_of_mem_diff hmax hx₀ ⟨π x₀, hπ x₀ hx₀.1, hall⟩
  push Not at hstep0
  obtain ⟨w₀, hw₀, _⟩ := hstep0
  induction m with
  | zero =>
    refine Or.inr ⟨fun _ ↦ w₀, fun _ ↦ hw₀, ?_⟩
    rw [closedLoopUncertainTrajectory_zero]; exact hx₀.2
  | succ m ih =>
    rcases ih with ⟨w, hw, j, hj, hj_nmem⟩ | ⟨w, hw, hm_nmem⟩
    · exact Or.inl ⟨w, hw, j, Nat.lt_succ_of_lt hj, hj_nmem⟩
    · by_cases hmX : closedLoopUncertainTrajectory f π x₀ w m ∈ X_set
      · have hstep : ¬ ∀ wk ∈ W_set,
            f (closedLoopUncertainTrajectory f π x₀ w m)
              (π (closedLoopUncertainTrajectory f π x₀ w m)) wk ∈ R_r := fun hall ↦
          not_exists_robust_step_into_greatest_rcis_of_mem_diff hmax ⟨hmX, hm_nmem⟩
            ⟨π _, hπ _ hmX, hall⟩
        push Not at hstep
        obtain ⟨w_m, hw_m, hnext_nmem⟩ := hstep
        let w' : ℕ → W := fun t ↦ if t = m then w_m else w t
        have hw' : ∀ t, w' t ∈ W_set := fun t ↦ by
          dsimp only [w']; split_ifs; exacts [hw_m, hw t]
        have hprefix : closedLoopUncertainTrajectory f π x₀ w' m =
            closedLoopUncertainTrajectory f π x₀ w m :=
          closedLoopUncertainTrajectory_congr f π x₀ fun t ht ↦ by
            dsimp only [w']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt ht)
        refine Or.inr ⟨w', hw', ?_⟩
        rw [closedLoopUncertainTrajectory_succ, hprefix]
        simpa [w'] using hnext_nmem
      · exact Or.inl ⟨w, hw, m, Nat.lt_succ_self m, hmX⟩

end RCISRewardAndExclusion

/-! ### 2. Bounded & Unbounded MILP Safety Supervisors (`\label{alg:two}`,
  `\label{eqn:opt_milp}`) -/

section MILPSupervisorAndTheorem2

section BoundedSupervisor

variable {c n : ℕ} {U Θ : Type*} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
  (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
  (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ) (π : Θ → (Fin n → ℝ) → U)
  (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ) (backup : (Fin n → ℝ) → U)

/-- Finite-budget MILP-enhanced Safety Supervisor (`\label{alg:two}` with
`\label{eqn:opt_milp}`–`\label{eqn:opt_milp_5}`): certifies `u = π θ x` via
`milpOptimalValue ≤ 0`; if violated, retrains on `(x, u, r x u xNext, xNext)` using
`xNext = f x u (worstDisturbance ...)` up to `maxItr` times before falling back to `backup x`. -/
noncomputable def stochasticSafetySupervisorBounded : ℕ → Θ → (Fin n → ℝ) → U × Θ
  | 0, θ, x => by
    classical
    let u := π θ x
    exact if milpOptimalValue A b f W_set M x u ≤ 0 then (u, θ) else (backup x, θ)
  | maxItr + 1, θ, x => by
    classical
    let u := π θ x
    exact if milpOptimalValue A b f W_set M x u ≤ 0 then (u, θ)
      else
        let xNext := f x u (worstDisturbance A b f W_set x u)
        stochasticSafetySupervisorBounded maxItr (updatePolicy θ (x, u, r x u xNext, xNext)) x

/-- Base case (`maxItr = 0`) of `stochasticSafetySupervisorBounded`. -/
theorem stochasticSafetySupervisorBounded_zero (θ : Θ) (x : Fin n → ℝ) :
    stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup 0 θ x =
      (by classical exact if milpOptimalValue A b f W_set M x (π θ x) ≤ 0 then
        (π θ x, θ) else (backup x, θ)) := by unfold stochasticSafetySupervisorBounded; rfl

/-- Inductive step (`maxItr + 1`) of `stochasticSafetySupervisorBounded`. -/
theorem stochasticSafetySupervisorBounded_succ (maxItr : ℕ) (θ : Θ) (x : Fin n → ℝ) :
    stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup (maxItr + 1) θ x =
      (by
        classical
        let u := π θ x
        exact if milpOptimalValue A b f W_set M x u ≤ 0 then (u, θ)
          else
            let xNext := f x u (worstDisturbance A b f W_set x u)
            stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup maxItr
              (updatePolicy θ (x, u, r x u xNext, xNext)) x) := by
  conv_lhs => unfold stochasticSafetySupervisorBounded

/-- Closed-loop online trajectory under `stochasticSafetySupervisorBounded`. -/
noncomputable def stochasticSafetySupervisorBoundedTrajectory
    (maxItr : ℕ) (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ) : ℕ → (Fin n → ℝ) × Θ
  | 0 => (x₀, θ₀)
  | k + 1 =>
      let prev := stochasticSafetySupervisorBoundedTrajectory maxItr x₀ θ₀ w k
      let res := stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup
        maxItr prev.2 prev.1
      (f prev.1 res.1 (w k), res.2)

/-- At step `0`, `stochasticSafetySupervisorBoundedTrajectory` equals `(x₀, θ₀)`. -/
@[simp, grind =]
lemma stochasticSafetySupervisorBoundedTrajectory_zero (maxItr : ℕ) (x₀ : Fin n → ℝ) (θ₀ : Θ)
    (w : ℕ → Fin n → ℝ) :
    stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
      backup maxItr x₀ θ₀ w 0 = (x₀, θ₀) := by
  unfold stochasticSafetySupervisorBoundedTrajectory; rfl

/-- One-step update of `stochasticSafetySupervisorBoundedTrajectory`. -/
@[simp, grind =]
lemma stochasticSafetySupervisorBoundedTrajectory_succ (maxItr : ℕ) (x₀ : Fin n → ℝ) (θ₀ : Θ)
    (w : ℕ → Fin n → ℝ) (k : ℕ) :
    stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
      backup maxItr x₀ θ₀ w (k + 1) =
      let prev := stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
        backup maxItr x₀ θ₀ w k
      let res := stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup
        maxItr prev.2 prev.1
      (f prev.1 res.1 (w k), res.2) := by
  conv_lhs => unfold stochasticSafetySupervisorBoundedTrajectory

/-- Action applied at step `k` by `stochasticSafetySupervisorBounded`. -/
noncomputable def stochasticSafetySupervisorBoundedAction (maxItr : ℕ) (x₀ : Fin n → ℝ)
    (θ₀ : Θ) (w : ℕ → Fin n → ℝ) (k : ℕ) : U :=
  let prev := stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
    backup maxItr x₀ θ₀ w k
  (stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup
    maxItr prev.2 prev.1).1

/-- Definitional equality for `stochasticSafetySupervisorBoundedAction`. -/
theorem stochasticSafetySupervisorBoundedAction_def (maxItr : ℕ) (x₀ : Fin n → ℝ) (θ₀ : Θ)
    (w : ℕ → Fin n → ℝ) (k : ℕ) :
    stochasticSafetySupervisorBoundedAction A b f W_set M r π updatePolicy backup
      maxItr x₀ θ₀ w k =
      let prev := stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
        backup maxItr x₀ θ₀ w k
      (stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup
        maxItr prev.2 prev.1).1 := by
  unfold stochasticSafetySupervisorBoundedAction; rfl

end BoundedSupervisor

/-- Robust safety guarantee for `stochasticSafetySupervisorBounded` for any finite `maxItr : ℕ`
with a valid RCIS backup table `backup`: certifies `x_k ∈ polytopicSet A b`, `x_k ∈ X_set`, and
`stochasticSafetySupervisorBoundedAction ... k ∈ U_set`. -/
theorem stochasticSafetySupervisorBoundedTrajectory_mem {c n : ℕ} [NeZero c] {U Θ : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {X_set : Set (Fin n → ℝ)}
    {U_set : Set U} {W_set : Set (Fin n → ℝ)} (hsub : polytopicSet A b ⊆ X_set)
    (hW : W_set.Nonempty) (M : ℝ) (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ)
    {π : Θ → (Fin n → ℝ) → U} (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ)
    {backup : (Fin n → ℝ) → U} (hπ : ∀ θ x, x ∈ polytopicSet A b → π θ x ∈ U_set)
    (hbdd : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M)
    (hbackup : ∀ x ∈ polytopicSet A b,
      backup x ∈ U_set ∧ ∀ w ∈ W_set, f x (backup x) w ∈ polytopicSet A b)
    (maxItr : ℕ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ polytopicSet A b) (θ₀ : Θ)
    {w : ℕ → Fin n → ℝ} (hw : ∀ k, w k ∈ W_set) (k : ℕ) :
    (stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy backup
        maxItr x₀ θ₀ w k).1 ∈ polytopicSet A b ∧
      (stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy backup
        maxItr x₀ θ₀ w k).1 ∈ X_set ∧
      stochasticSafetySupervisorBoundedAction A b f W_set M r π updatePolicy backup
        maxItr x₀ θ₀ w k ∈ U_set := by
  have hstep_safe : ∀ (m : ℕ) (θ : Θ) (x : Fin n → ℝ), x ∈ polytopicSet A b →
      let res := stochasticSafetySupervisorBounded A b f W_set M r π updatePolicy backup m θ x
      res.1 ∈ U_set ∧ ∀ wk ∈ W_set, f x res.1 wk ∈ polytopicSet A b := by
    intro m
    induction m with
    | zero =>
      intro θ x hx; classical
      rw [stochasticSafetySupervisorBounded_zero]
      split_ifs with hmilp
      · exact ⟨hπ θ x hx, (milpOptimalValue_le_zero_iff_forall_mem_polytopicSet A b f hW x
          (π θ x) (hbdd x hx _ (hπ θ x hx)) (hM x hx _ (hπ θ x hx))).mp hmilp⟩
      · exact hbackup x hx
    | succ m ih =>
      intro θ x hx; classical
      rw [stochasticSafetySupervisorBounded_succ]; dsimp only
      split_ifs with hmilp
      · exact ⟨hπ θ x hx, (milpOptimalValue_le_zero_iff_forall_mem_polytopicSet A b f hW x
          (π θ x) (hbdd x hx _ (hπ θ x hx)) (hM x hx _ (hπ θ x hx))).mp hmilp⟩
      · exact ih _ x hx
  have hmem : ∀ m, (stochasticSafetySupervisorBoundedTrajectory A b f W_set M r π updatePolicy
      backup maxItr x₀ θ₀ w m).1 ∈ polytopicSet A b := by
    intro m
    induction m with
    | zero => exact hx₀
    | succ m ih =>
      rw [stochasticSafetySupervisorBoundedTrajectory_succ]
      exact (hstep_safe maxItr _ _ ih).2 (w m) (hw m)
  refine ⟨hmem k, hsub (hmem k), ?_⟩
  rw [stochasticSafetySupervisorBoundedAction_def]
  exact (hstep_safe maxItr _ _ (hmem k)).1

/-- Every robust control invariant set `R_r` (with `[Nonempty U]`) admits a valid backup table
`backup : X → U` for `stochasticSafetySupervisorBounded`. -/
theorem exists_backup_table_of_isRobustControlInvariantSet {X U W : Type*} [Nonempty U]
    {f : X → U → W → X} {X_set R_r : Set X} {U_set : Set U} {W_set : Set W}
    (hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R_r) :
    ∃ backup : X → U, ∀ x ∈ R_r, backup x ∈ U_set ∧ ∀ w ∈ W_set, f x (backup x) w ∈ R_r := by
  obtain ⟨π, hπU, hinv⟩ := exists_policy_of_isRobustControlInvariantSet hrcis
  exact ⟨π, fun x hx ↦ ⟨hπU x hx, fun w hw ↦ hinv.step_mem hx hw⟩⟩

section UnboundedSupervisor

variable {c n : ℕ} {U Θ : Type*} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
  (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
  (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ) (π : Θ → (Fin n → ℝ) → U)
  (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ)

/-- Sequence of RL agent states during online retraining at `x` using `worstDisturbance`
(`\label{eqn:opt_milp_4}`, `\label{the:2}`). -/
noncomputable def onlineStochasticRetrainAgent (θ₀ : Θ) (x : Fin n → ℝ) : ℕ → Θ
  | 0 => θ₀
  | m + 1 =>
      let θ := onlineStochasticRetrainAgent θ₀ x m
      let u := π θ x
      let xNext := f x u (worstDisturbance A b f W_set x u)
      updatePolicy θ (x, u, r x u xNext, xNext)

/-- At `m = 0`, `onlineStochasticRetrainAgent` equals `θ₀`. -/
@[simp, grind =]
lemma onlineStochasticRetrainAgent_zero (θ₀ : Θ) (x : Fin n → ℝ) :
    onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x 0 = θ₀ := by
  unfold onlineStochasticRetrainAgent; rfl

/-- One-step RL retraining update at reset state `x` using `worstDisturbance`. -/
@[simp, grind =]
lemma onlineStochasticRetrainAgent_succ (θ₀ : Θ) (x : Fin n → ℝ) (m : ℕ) :
    onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x (m + 1) =
      let θ := onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x m
      let u := π θ x
      let xNext := f x u (worstDisturbance A b f W_set x u)
      updatePolicy θ (x, u, r x u xNext, xNext) := by
        conv_lhs => unfold onlineStochasticRetrainAgent

/-- Candidate action prescribed by the `m`-th online-retrained RL agent. -/
noncomputable def onlineStochasticRetrainAction (θ₀ : Θ) (x : Fin n → ℝ) (m : ℕ) : U :=
  π (onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x m) x

/-- Definitional equality for `onlineStochasticRetrainAction`. -/
theorem onlineStochasticRetrainAction_def (θ₀ : Θ) (x : Fin n → ℝ) (m : ℕ) :
    onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x m =
      π (onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x m) x := by
  unfold onlineStochasticRetrainAction; rfl

/-- At `m = 0`, `onlineStochasticRetrainAction` equals `π θ₀ x`. -/
@[simp, grind =]
lemma onlineStochasticRetrainAction_zero (θ₀ : Θ) (x : Fin n → ℝ) :
    onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x 0 = π θ₀ x := by
  rw [onlineStochasticRetrainAction_def, onlineStochasticRetrainAgent_zero]

/-- Unbounded MILP Safety Supervisor (`\label{alg:two}` + `\label{eqn:opt_milp}` with
`maxItr = ∞`): selects the first iterate `m` with `milpOptimalValue A b f W_set M x u_m ≤ 0`. -/
noncomputable def stochasticSafetySupervisorUnbounded (θ₀ : Θ) (x : Fin n → ℝ) : U × Θ := by
  classical
  exact if h : ∃ m : ℕ, milpOptimalValue A b f W_set M x
      (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x m) ≤ 0 then
    let m := Nat.find h
    (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x m,
      onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x m)
  else (π θ₀ x, θ₀)

/-- Definitional equality for `stochasticSafetySupervisorUnbounded`. -/
theorem stochasticSafetySupervisorUnbounded_def (θ₀ : Θ) (x : Fin n → ℝ) :
    stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy θ₀ x =
      (by
        classical
        exact if h : ∃ m : ℕ, milpOptimalValue A b f W_set M x
            (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x m) ≤ 0 then
          let m := Nat.find h
          (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ₀ x m,
            onlineStochasticRetrainAgent A b f W_set r π updatePolicy θ₀ x m)
        else (π θ₀ x, θ₀)) := by
  unfold stochasticSafetySupervisorUnbounded; rfl

/-- Closed-loop online state-agent trajectory generated by
`stochasticSafetySupervisorUnbounded` (`maxItr = ∞`). -/
noncomputable def onlineStochasticTrajectory (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × Θ
  | 0 => (x₀, θ₀)
  | k + 1 =>
      let prev := onlineStochasticTrajectory x₀ θ₀ w k
      let res := stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1
      (f prev.1 res.1 (w k), res.2)

/-- At step `0`, `onlineStochasticTrajectory` equals `(x₀, θ₀)`. -/
@[simp, grind =]
lemma onlineStochasticTrajectory_zero (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ) :
    onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w 0 = (x₀, θ₀) := by
  unfold onlineStochasticTrajectory; rfl

/-- One-step update of `onlineStochasticTrajectory`. -/
@[simp, grind =]
lemma onlineStochasticTrajectory_succ (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ) (k : ℕ) :
    onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w (k + 1) =
      let prev := onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k
      let res := stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1
      (f prev.1 res.1 (w k), res.2) := by
  conv_lhs => unfold onlineStochasticTrajectory

/-- Action applied at step `k` by `stochasticSafetySupervisorUnbounded`. -/
noncomputable def onlineStochasticAction (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ)
    (k : ℕ) : U :=
  let prev := onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k
  (stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1).1

/-- Definitional equality for `onlineStochasticAction`. -/
theorem onlineStochasticAction_def (x₀ : Fin n → ℝ) (θ₀ : Θ) (w : ℕ → Fin n → ℝ) (k : ℕ) :
    onlineStochasticAction A b f W_set M r π updatePolicy x₀ θ₀ w k =
      let prev := onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k
      (stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1).1 := by
  unfold onlineStochasticAction; rfl

end UnboundedSupervisor

private lemma stochasticSafetySupervisorUnbounded_fst_mem {c n : ℕ} {U Θ : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
    (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ) {π : Θ → (Fin n → ℝ) → U}
    (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ) {S : Set (Fin n → ℝ)} {U_set : Set U}
    (hπ : ∀ θ x, x ∈ S → π θ x ∈ U_set) (θ₀ : Θ) {x : Fin n → ℝ} (hx : x ∈ S) :
    (stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy θ₀ x).1 ∈ U_set := by
  classical
  rw [stochasticSafetySupervisorUnbounded_def]
  split_ifs
  · dsimp only; rw [onlineStochasticRetrainAction_def]; exact hπ _ x hx
  · exact hπ θ₀ x hx

private lemma onlineStochasticTrajectory_mem_of_exists {c n : ℕ} [NeZero c] {U Θ : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {U_set : Set U}
    {W_set : Set (Fin n → ℝ)} (hW : W_set.Nonempty) (M : ℝ)
    (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ) {π : Θ → (Fin n → ℝ) → U}
    (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ)
    (hπ : ∀ θ x, x ∈ polytopicSet A b → π θ x ∈ U_set)
    (hbdd : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M)
    (hexists : ∀ θ x, x ∈ polytopicSet A b → ∃ j : ℕ, milpOptimalValue A b f W_set M x
      (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x j) ≤ 0)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ polytopicSet A b) (θ₀ : Θ)
    {w : ℕ → Fin n → ℝ} (hw : ∀ k, w k ∈ W_set) (m : ℕ) :
    (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w m).1 ∈ polytopicSet A b := by
  classical
  induction m with
  | zero => exact hx₀
  | succ m ih =>
    rw [onlineStochasticTrajectory_succ]
    let prev := onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w m
    have hex := hexists prev.2 prev.1 ih
    have hsup : stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1 =
        (onlineStochasticRetrainAction A b f W_set r π updatePolicy prev.2 prev.1 (Nat.find hex),
          onlineStochasticRetrainAgent A b f W_set r π updatePolicy prev.2 prev.1
            (Nat.find hex)) := by
      rw [stochasticSafetySupervisorUnbounded_def]; split_ifs; rfl
    change f prev.1
      (stochasticSafetySupervisorUnbounded A b f W_set M r π updatePolicy prev.2 prev.1).1
      (w m) ∈ polytopicSet A b
    rw [hsup]
    let u_chosen :=
      onlineStochasticRetrainAction A b f W_set r π updatePolicy prev.2 prev.1 (Nat.find hex)
    have hu_chosen : u_chosen ∈ U_set := hπ _ prev.1 ih
    exact (milpOptimalValue_le_zero_iff_forall_mem_polytopicSet A b f hW prev.1 u_chosen
      (hbdd prev.1 ih u_chosen hu_chosen) (hM prev.1 ih u_chosen hu_chosen)).mp
      (Nat.find_spec hex) (w m) (hw m)

/-- **Stochastic Online Closed-Loop Stability via MILP (`\label{the:2}`)**: on a polytopic RCIS
`polytopicSet A b ⊆ X_set` (`[NeZero c]`) with valid Big-$M$ bound and exhaustive online
exploration of `U_set`, `onlineStochasticTrajectory` maintains `x_k ∈ polytopicSet A b`,
`x_k ∈ X_set`, and `onlineStochasticAction ... k ∈ U_set` for all `k ≥ 0`. -/
theorem theorem_2_stochastic_stability {c n : ℕ} [NeZero c] {U Θ : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {X_set : Set (Fin n → ℝ)}
    {U_set : Set U} {W_set : Set (Fin n → ℝ)} (hW : W_set.Nonempty)
    (hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set (polytopicSet A b))
    (M : ℝ) (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ) {π : Θ → (Fin n → ℝ) → U}
    (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ)
    (hπ : ∀ θ x, x ∈ polytopicSet A b → π θ x ∈ U_set)
    (hbdd : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M)
    (hexplore : ∀ θ x, x ∈ polytopicSet A b → ∀ u ∈ U_set,
      ∃ m : ℕ, onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x m = u)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ polytopicSet A b) (θ₀ : Θ)
    {w : ℕ → Fin n → ℝ} (hw : ∀ k, w k ∈ W_set) (k : ℕ) :
    (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ polytopicSet A b ∧
      (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ X_set ∧
      onlineStochasticAction A b f W_set M r π updatePolicy x₀ θ₀ w k ∈ U_set := by
  have hexists : ∀ θ x, x ∈ polytopicSet A b → ∃ j : ℕ, milpOptimalValue A b f W_set M x
      (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x j) ≤ 0 := fun θ x hx ↦ by
    rcases hrcis.exists_step_mem hx with ⟨u_safe, hu_safe, hstep_safe⟩
    rcases hexplore θ x hx u_safe hu_safe with ⟨j, hj⟩
    refine ⟨j, ?_⟩; rw [hj]
    exact (milpOptimalValue_le_zero_iff_forall_mem_polytopicSet A b f hW x u_safe
      (hbdd x hx u_safe hu_safe) (hM x hx u_safe hu_safe)).mpr hstep_safe
  have hk :=
    onlineStochasticTrajectory_mem_of_exists A b hW M r updatePolicy hπ hbdd hM hexists hx₀ θ₀ hw k
  refine ⟨hk, hrcis.subset hk, ?_⟩
  rw [onlineStochasticAction_def]
  exact stochasticSafetySupervisorUnbounded_fst_mem A b f W_set M r updatePolicy hπ _ hk

/-- **Continuous-action topological stochastic stability via MILP**: when
`u ↦ maxViolationOptimalValue A b f W_set x u` is continuous, every `x ∈ polytopicSet A b`
admits `u ∈ U_set` with `maxViolationOptimalValue < 0`, and online retraining explores a dense
subset of `U_set`, `onlineStochasticTrajectory` maintains `x_k ∈ polytopicSet A b ⊆ X_set` and
`onlineStochasticAction ... k ∈ U_set` for all `k ≥ 0`. -/
theorem theorem_2_stochastic_stability_of_strict_margin {c n : ℕ} [NeZero c] {U Θ : Type*}
    [TopologicalSpace U] (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {X_set : Set (Fin n → ℝ)}
    {U_set : Set U} {W_set : Set (Fin n → ℝ)} (hsub : polytopicSet A b ⊆ X_set)
    (hW : W_set.Nonempty) (M : ℝ) (r : (Fin n → ℝ) → U → (Fin n → ℝ) → ℝ)
    {π : Θ → (Fin n → ℝ) → U} (updatePolicy : Θ → RLDataTuple (Fin n → ℝ) U → Θ)
    (hπ : ∀ θ x, x ∈ polytopicSet A b → π θ x ∈ U_set)
    (hbdd : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M)
    (hcont_val : ∀ x ∈ polytopicSet A b,
      Continuous (fun u ↦ maxViolationOptimalValue A b f W_set x u))
    (hstrict : ∀ x ∈ polytopicSet A b, ∃ u ∈ U_set, maxViolationOptimalValue A b f W_set x u < 0)
    (hdense : ∀ θ x, x ∈ polytopicSet A b →
      U_set ⊆ closure (Set.range (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x)))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ polytopicSet A b) (θ₀ : Θ)
    {w : ℕ → Fin n → ℝ} (hw : ∀ k, w k ∈ W_set) (k : ℕ) :
    (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ polytopicSet A b ∧
      (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ X_set ∧
      onlineStochasticAction A b f W_set M r π updatePolicy x₀ θ₀ w k ∈ U_set := by
  have hexists : ∀ θ x, x ∈ polytopicSet A b → ∃ j : ℕ, milpOptimalValue A b f W_set M x
      (onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x j) ≤ 0 := fun θ x hx ↦ by
    rcases hstrict x hx with ⟨u_safe, hu_safe, hneg⟩
    have hopen : IsOpen {u : U | maxViolationOptimalValue A b f W_set x u < 0} :=
      isOpen_lt (hcont_val x hx) continuous_const
    rcases mem_closure_iff.mp (hdense θ x hx hu_safe) _ hopen hneg with ⟨_, hlt, ⟨j, rfl⟩⟩
    let u_j := onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x j
    have hu_j : u_j ∈ U_set := hπ _ x hx
    refine ⟨j, ?_⟩
    rw [milpOptimalValue_eq_maxViolationOptimalValue A b f hW x u_j
      (hbdd x hx u_j hu_j) (hM x hx u_j hu_j)]
    exact le_of_lt hlt
  have hk :=
    onlineStochasticTrajectory_mem_of_exists A b hW M r updatePolicy hπ hbdd hM hexists hx₀ θ₀ hw k
  refine ⟨hk, hsub hk, ?_⟩
  rw [onlineStochasticAction_def]
  exact stochasticSafetySupervisorUnbounded_fst_mem A b f W_set M r updatePolicy hπ _ hk

end MILPSupervisorAndTheorem2

/-! ### 3. Almost-Sure MILP Exploration Termination and CSTR Witnesses (`\label{the:2}`) -/

section StochasticProbAndCSTR

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

/-- **Finite-horizon MILP retraining failure bound (`\label{the:2}`)**: on `(Ω, μ)`, if the
MILP-safe discovery events `A m = {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}`
are measurable, mutually independent (`iIndepSet`), and satisfy `p ≤ μ.real (A m)`, then the
probability of failing to find a MILP-safe action in `N` steps is at most `(1 - p) ^ N`. -/
theorem stochastic_prob_retrain_not_safe_le_pow {c n : ℕ} {U Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
    (x : Fin n → ℝ) (retrainAction : ℕ → Ω → U)
    (hA : ∀ m, MeasurableSet {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0})
    (h_indep : iIndepSet (fun m ↦ {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) μ)
    {p : ℝ}
    (hprob : ∀ m, p ≤ μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0})
    (N : ℕ) :
    μ.real (⋂ i ∈ Finset.range N,
      {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0}ᶜ) ≤ (1 - p) ^ N := by
  have hcompl : (⋂ i ∈ Finset.range N,
      {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0}ᶜ) =
      (⋃ i ∈ Finset.range N,
        {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0})ᶜ := by ext ω; simp
  have hU : MeasurableSet (⋃ i ∈ Finset.range N,
      {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0}) :=
    (Finset.range N).measurableSet_biUnion fun i _ ↦ hA i
  rw [hcompl, probReal_compl_eq_one_sub hU,
    h_indep.measureReal_biUnion_range_eq_one_sub_prod N fun i _ ↦ hA i]
  have hprod : ∏ i ∈ Finset.range N,
      (1 - μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0}) ≤
      ∏ _i ∈ Finset.range N, (1 - p) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one)
      fun i _ ↦ by linarith [hprob i]
  rw [Finset.prod_const, Finset.card_range] at hprod
  linarith

/-- **Asymptotic vanishing of MILP retraining failure probability (`\label{the:2}`)**: under a
uniform positive per-step MILP-safety lower bound `0 < p`, the finite-horizon failure probability
converges to `0` as `N → ∞`. -/
theorem stochastic_tendsto_prob_retrain_not_safe_zero {c n : ℕ} {U Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
    (x : Fin n → ℝ) (retrainAction : ℕ → Ω → U)
    (hA : ∀ m, MeasurableSet {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0})
    (h_indep : iIndepSet (fun m ↦ {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) μ)
    {p : ℝ} (hp : 0 < p)
    (hprob : ∀ m, p ≤ μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) :
    Tendsto (fun N ↦ μ.real (⋂ i ∈ Finset.range N,
      {ω | milpOptimalValue A b f W_set M x (retrainAction i ω) ≤ 0}ᶜ)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr ((hprob 0).trans measureReal_le_one)) (sub_lt_self 1 hp))
    (fun _ ↦ measureReal_nonneg)
    (stochastic_prob_retrain_not_safe_le_pow μ A b f W_set M x retrainAction hA h_indep hprob)

/-- **Almost-sure finite-time termination of online MILP retraining (`\label{the:2}`)**: under
`0 < p ≤ μ.real (A m)` for independent measurable events `A m`, `μ (⋃ m, A m) = 1` and almost
surely some finite retraining step `m` certifies `milpOptimalValue ≤ 0`. -/
theorem ae_exists_milp_safe_retrain_of_iIndepSet {c n : ℕ} {U Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ)) (M : ℝ)
    (x : Fin n → ℝ) (retrainAction : ℕ → Ω → U)
    (hA : ∀ m, MeasurableSet {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0})
    (h_indep : iIndepSet (fun m ↦ {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) μ)
    {p : ℝ} (hp : 0 < p)
    (hprob : ∀ m, p ≤ μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) :
    μ (⋃ m, {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) = 1 ∧
      ∀ᵐ ω ∂μ, ∃ m, milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0 := by
  have h_not_sum : ¬ Summable
      (fun m : ℕ ↦ μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) := by
    intro hsum
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat 1 zero_lt_one
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      (((∑' m : ℕ, μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) + 1) / p)
    let N : ℕ := max N₀ N₁
    have hdist : dist
        (∑ m ∈ Finset.range N,
          μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0})
        (∑' m : ℕ, μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) < 1 :=
      hN₀ N (le_max_left N₀ N₁)
    rw [Real.dist_eq, abs_lt] at hdist
    have hsum_lb : (N : ℝ) * p ≤ ∑ m ∈ Finset.range N,
        μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0} := by
      calc (N : ℝ) * p = ∑ _m ∈ Finset.range N, p := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range N,
            μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0} :=
          Finset.sum_le_sum fun m _ ↦ hprob m
    have hN1 : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right N₀ N₁)
    have hNp : (∑' m : ℕ,
        μ.real {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) + 1 <
        (N : ℝ) * p :=
      (div_lt_iff₀ hp).mp (hN₁.trans_le hN1)
    linarith [hdist.2]
  have hunion : μ (⋃ m, {ω | milpOptimalValue A b f W_set M x (retrainAction m ω) ≤ 0}) = 1 :=
    h_indep.measure_iUnion_eq_one_of_not_summable hA h_not_sum
  refine ⟨hunion, ?_⟩
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hA)).mpr hunion] with ω hω
  exact Set.mem_iUnion.mp hω

private lemma cstrEulerStep_bddAbove_and_spread {x : Fin 2 → ℝ} (hx : x ∈ cstrSafeBox)
    {u : Fin 1 → ℝ} (hu : u ∈ cstrInputBox) :
    BddAbove ((maxViolationAt cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) x u) ''
        cstrDisturbanceBox) ∧
      ∀ w ∈ cstrDisturbanceBox, ∀ i j : Fin 4,
        polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i -
          polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) j ≤ 200 := by
  have hres : ∀ w ∈ cstrDisturbanceBox, ∀ i : Fin 4,
      -20 ≤ polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i ∧
        polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i ≤ 20 := by
    intro w hw i
    rw [mem_cstrSafeBox_iff] at hx; rw [mem_cstrInputBox_iff] at hu
    rw [mem_cstrDisturbanceBox_iff] at hw
    have hw0 := abs_le.mp hw.1; have hw1 := abs_le.mp hw.2
    have hk := cstrRateCoeff_bounds_of_mem_Icc ⟨hx.2.2.1, hx.2.2.2⟩
    let kx := cstrRateCoeff (x 1) * x 0; let y := cstrEulerStep 0.1 x u w
    have hkx_lo : 0.90 * 0.42 ≤ kx := mul_le_mul hk.1 hx.1 (by norm_num) (by linarith)
    have hkx_hi : kx ≤ 1.12 * 0.58 := mul_le_mul hk.2 hx.2.1 (by linarith [hx.1]) (by norm_num)
    have hy0 : y 0 = x 0 + 0.1 * (1 + w 0 - x 0 - kx) := by
      dsimp only [y, kx]; rw [cstrEulerStep_apply, cstrRHS_zero_eq]; ring
    have hy1 : y 1 = x 1 + 0.1 *
        ((350 + w 1 - x 1) + (50000 / 239) * kx + (500 / 239) * (u 0 - x 1)) := by
      dsimp only [y, kx]; rw [cstrEulerStep_apply, cstrRHS_one_eq]; ring
    have hy0_b : 0.3 ≤ y 0 ∧ y 0 ≤ 0.7 := ⟨by linarith, by linarith⟩
    have hy1_b : 340 ≤ y 1 ∧ y 1 ≤ 360 := ⟨by linarith, by linarith⟩
    have hval : ∀ j : Fin 4,
        polytopeResidual cstrBoxMatrix cstrSafeBoxRHS y j =
          if j = 0 then -y 0 - (-0.42)
          else if j = 1 then y 0 - 0.58
          else if j = 2 then -y 1 - (-349)
          else y 1 - 351 := by
      intro j
      rw [polytopeResidual_def, cstrBoxMatrix_def, cstrSafeBoxRHS_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      simp only [Matrix.of_apply]
      fin_cases j <;> norm_num
    change -20 ≤ polytopeResidual cstrBoxMatrix cstrSafeBoxRHS y i ∧
      polytopeResidual cstrBoxMatrix cstrSafeBoxRHS y i ≤ 20
    rw [hval i]
    fin_cases i <;>
      · norm_num
        constructor <;> linarith [hy0_b.1, hy0_b.2, hy1_b.1, hy1_b.2]
  exact ⟨⟨20, fun _ ⟨w, hw, hweq⟩ ↦ by
      rw [← hweq, maxViolationAt_def, polytopeMaxViolation_le_iff]
      exact fun i ↦ (hres w hw i).2⟩,
    fun w hw i j ↦ by linarith [(hres w hw i).2, (hres w hw j).1]⟩

/-- **CSTR finite-budget MILP Safety Supervisor (`\label{alg:two}`, `\label{eqn:opt_milp}`)**:
instantiating `stochasticSafetySupervisorBounded` on the CSTR Euler system (`dt = 0.1`, `c = 4`,
`M = 200`, `cstrSafeBox`, `cstrDisturbanceBox`) with backup `cstrSafePolicy` certifies
`x_k ∈ cstrSafeBox`, `x_k ∈ cstrStateBox`, and `u_k ∈ cstrInputBox` for all `k ≥ 0`. -/
theorem cstr_stochastic_milp_safetySupervisor_mem_cstrSafeBox {Θ : Type*}
    (r : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → ℝ) {π : Θ → (Fin 2 → ℝ) → (Fin 1 → ℝ)}
    (updatePolicy : Θ → RLDataTuple (Fin 2 → ℝ) (Fin 1 → ℝ) → Θ)
    (hπ : ∀ θ x, x ∈ cstrSafeBox → π θ x ∈ cstrInputBox)
    (maxItr : ℕ) {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ cstrSafeBox) (θ₀ : Θ)
    {w : ℕ → Fin 2 → ℝ} (hw : ∀ k, w k ∈ cstrDisturbanceBox) (k : ℕ) :
    (stochasticSafetySupervisorBoundedTrajectory cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
        cstrDisturbanceBox 200 r π updatePolicy cstrSafePolicy maxItr x₀ θ₀ w k).1 ∈ cstrSafeBox ∧
      (stochasticSafetySupervisorBoundedTrajectory cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) cstrDisturbanceBox 200 r π updatePolicy cstrSafePolicy
        maxItr x₀ θ₀ w k).1 ∈ cstrStateBox ∧
      stochasticSafetySupervisorBoundedAction cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
        cstrDisturbanceBox 200 r π updatePolicy cstrSafePolicy maxItr x₀ θ₀ w k ∈ cstrInputBox := by
  have hpoly : polytopicSet cstrBoxMatrix cstrSafeBoxRHS = cstrSafeBox := by
    rw [polytopicSet_def, ← cstrSafeBox_eq_matrixPolyhedron]
  exact hpoly ▸ stochasticSafetySupervisorBoundedTrajectory_mem cstrBoxMatrix cstrSafeBoxRHS
    (hpoly ▸ cstrSafeBox_subset_cstrStateBox) ⟨0, zero_mem_cstrDisturbanceBox⟩ 200 r updatePolicy
    (fun θ x hx ↦ hπ θ x (hpoly ▸ hx))
    (fun x hx u hu ↦ (cstrEulerStep_bddAbove_and_spread (hpoly ▸ hx) hu).1)
    (fun x hx u hu ↦ (cstrEulerStep_bddAbove_and_spread (hpoly ▸ hx) hu).2)
    (fun x hx ↦ ⟨cstrSafePolicy_mem_cstrInputBox (hpoly ▸ hx), fun wk hwk ↦
      hpoly ▸ cstrSafeBox_isRobustPositiveInvariantSet.step_mem (hpoly ▸ hx) hwk⟩)
    maxItr (hpoly ▸ hx₀) θ₀ hw k

/-- **Unconditional non-degenerate finite-action witness for Theorem 2 (`\label{the:2}`)**:
constructs a 2D uncertain system on `polytopicSet A b = [-1, 1]² ⊂ [-2, 2]² = X_set` with
`W_set = [-0.1, 0.1]²` and `Fin 2` actions (`0` unsafe, `1` safe) where initial policy `π θ₀ ≡ 0`
has `0 < milpOptimalValue`, triggering online retraining to discover safe action `1`. -/
theorem exists_nontrivial_theorem_2_stochastic_stability_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (X_set : Set (Fin 2 → ℝ)) (U_set : Set (Fin 2)) (W_set : Set (Fin 2 → ℝ))
      (M : ℝ) (r : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → ℝ)
      (π : Fin 2 → (Fin 2 → ℝ) → Fin 2)
      (updatePolicy : Fin 2 → RLDataTuple (Fin 2 → ℝ) (Fin 2) → Fin 2)
      (x₀ : Fin 2 → ℝ) (θ₀ : Fin 2),
      W_set.Nonempty ∧ (fun _ : Fin 2 ↦ (0.1 : ℝ)) ∈ W_set ∧
      Dynamics.IsRobustControlInvariantSet f X_set U_set W_set (polytopicSet A b) ∧
      (∀ θ x, x ∈ polytopicSet A b → π θ x ∈ U_set) ∧
      (∀ x ∈ polytopicSet A b, ∀ u ∈ U_set,
        BddAbove ((maxViolationAt A b f x u) '' W_set)) ∧
      (∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin 4,
        polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) ∧
      (∀ θ x, x ∈ polytopicSet A b → ∀ u ∈ U_set,
        ∃ m : ℕ, onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x m = u) ∧
      x₀ ∈ polytopicSet A b ∧ 0 < milpOptimalValue A b f W_set M x₀ (π θ₀ x₀) ∧
      (∀ w : ℕ → Fin 2 → ℝ, (∀ k, w k ∈ W_set) → ∀ k : ℕ,
        (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ polytopicSet A b ∧
        (onlineStochasticTrajectory A b f W_set M r π updatePolicy x₀ θ₀ w k).1 ∈ X_set ∧
        onlineStochasticAction A b f W_set M r π updatePolicy x₀ θ₀ w k ∈ U_set) := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := cstrBoxMatrix
  let b : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x u w i ↦ if u = 0 then 2 + w i else 0.5 * x i + w i
  let X_set : Set (Fin 2 → ℝ) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}
  let U_set : Set (Fin 2) := Set.univ
  let W_set : Set (Fin 2 → ℝ) := {w | |w 0| ≤ 0.1 ∧ |w 1| ≤ 0.1}
  let r : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ u _ ↦ if u = 0 then -1 else 1
  let π : Fin 2 → (Fin 2 → ℝ) → Fin 2 := fun θ _ ↦ θ
  let updatePolicy : Fin 2 → RLDataTuple (Fin 2 → ℝ) (Fin 2) → Fin 2 := fun θ _ ↦ 1 - θ
  have hmem_iff : ∀ x : Fin 2 → ℝ, x ∈ polytopicSet A b ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    intro x
    rw [polytopicSet_def, mem_matrixPolyhedron_cstrBoxMatrix_iff, abs_le, abs_le]
    simp only [b]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hW_ne : W_set.Nonempty := ⟨0, by simp only [W_set, Set.mem_ofPred_eq]; norm_num⟩
  have hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set (polytopicSet A b) := by
    rw [Dynamics.isRobustControlInvariantSet_iff]
    refine ⟨fun x hx ↦ ⟨by linarith [(hmem_iff x).mp hx |>.1],
      by linarith [(hmem_iff x).mp hx |>.2]⟩, fun x hx ↦ ?_⟩
    rcases (hmem_iff x).mp hx with ⟨h0, h1⟩; rw [abs_le] at h0 h1
    refine ⟨1, Set.mem_univ 1, fun w ⟨hw0, hw1⟩ ↦ (hmem_iff _).mpr ?_⟩
    rw [abs_le] at hw0 hw1; simp only [f, one_ne_zero, ↓reduceIte, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hres_bdd : ∀ x ∈ polytopicSet A b, ∀ u : Fin 2, ∀ w ∈ W_set, ∀ i : Fin 4,
      -5 ≤ polytopeResidual A b (f x u w) i ∧ polytopeResidual A b (f x u w) i ≤ 5 := by
    intro x hx u w ⟨hw0, hw1⟩ i
    rcases (hmem_iff x).mp hx with ⟨h0, h1⟩; rw [abs_le] at h0 h1 hw0 hw1
    have hrow : ∀ y : Fin 2 → ℝ, ∀ j : Fin 4,
        polytopeResidual A b y j =
          if j = 0 then -y 0 - 1 else if j = 1 then y 0 - 1 else if j =
            2 then -y 1 - 1 else y 1 - 1 := by
      intro y j
      rw [polytopeResidual_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [A, cstrBoxMatrix_def, Matrix.of_apply, b]
      fin_cases j <;> norm_num
    rw [hrow (f x u w) i]
    fin_cases u <;> fin_cases i <;> simp [f] <;> constructor <;> linarith
  have hbdd : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set,
      BddAbove ((maxViolationAt A b f x u) '' W_set) := fun x hx u _ ↦ ⟨5, fun _ ⟨w, hw, h⟩ ↦ by
    rw [← h, maxViolationAt_def,
      polytopeMaxViolation_le_iff]; exact fun i ↦ (hres_bdd x hx u w hw i).2⟩
  have hM : ∀ x ∈ polytopicSet A b, ∀ u ∈ U_set, ∀ w ∈ W_set, ∀ i j : Fin 4,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ 10 :=
    fun x hx u _ w hw i j ↦ by linarith [(hres_bdd x hx u w hw i).2, (hres_bdd x hx u w hw j).1]
  have hexplore : ∀ θ x, x ∈ polytopicSet A b → ∀ u ∈ U_set,
      ∃ m : ℕ, onlineStochasticRetrainAction A b f W_set r π updatePolicy θ x m = u := by
    intro θ x _ u _; fin_cases θ <;> fin_cases u
    · exact ⟨0, onlineStochasticRetrainAction_zero A b f W_set r π updatePolicy 0 x⟩
    · exact ⟨1, by simp only [onlineStochasticRetrainAction_def, onlineStochasticRetrainAgent_succ,
        onlineStochasticRetrainAgent_zero]; rfl⟩
    · exact ⟨1, by simp only [onlineStochasticRetrainAction_def, onlineStochasticRetrainAgent_succ,
        onlineStochasticRetrainAgent_zero]; rfl⟩
    · exact ⟨0, onlineStochasticRetrainAction_zero A b f W_set r π updatePolicy 1 x⟩
  have hx₀ : (0 : Fin 2 → ℝ) ∈ polytopicSet A b := (hmem_iff 0).mpr (by norm_num)
  have hunsafe : 0 < milpOptimalValue A b f W_set 10 0 (π 0 0) := by
    rw [zero_lt_milpOptimalValue_iff_exists_notMem_polytopicSet A b f hW_ne 0 (π 0 0)
      (hbdd 0 hx₀ (π 0 0) (Set.mem_univ _)) (hM 0 hx₀ (π 0 0) (Set.mem_univ _))]
    refine ⟨0, by simp only [W_set, Set.mem_ofPred_eq, Pi.zero_apply, abs_zero]; norm_num, ?_⟩
    rw [hmem_iff]; simp only [f, π, ↓reduceIte, Pi.zero_apply, add_zero]; norm_num
  exact ⟨A, b, f, X_set, U_set, W_set, 10, r, π, updatePolicy, 0, 0, hW_ne,
    by simp only [W_set, Set.mem_ofPred_eq]; norm_num, hrcis, fun _ _ _ ↦ Set.mem_univ _,
    hbdd, hM, hexplore, hx₀, hunsafe, fun w hw k ↦ theorem_2_stochastic_stability A b hW_ne
      hrcis 10 r updatePolicy (fun _ _ _ ↦ Set.mem_univ _) hbdd hM hexplore hx₀ 0 hw k⟩

private def cstrCornerW (i : Fin 4) : Fin 2 → ℝ := fun j ↦
  if i = 0 then (if j = 0 then -0.1 else 0) else if i = 1 then (if j = 0 then 0.1 else 0)
  else if i = 2 then (if j = 1 then -2.0 else 0) else (if j = 1 then 2.0 else 0)

private lemma cstrCornerW_mem (i : Fin 4) : cstrCornerW i ∈ cstrDisturbanceBox := by
  rw [mem_cstrDisturbanceBox_iff]; fin_cases i <;> simp only [cstrCornerW, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, eq_self, ↓reduceIte] <;> norm_num

private lemma cstrEulerStep_residual_le_corner (x : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    {w : Fin 2 → ℝ} (hw : w ∈ cstrDisturbanceBox) (i : Fin 4) :
    polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i ≤
      polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u (cstrCornerW i)) i := by
  rw [mem_cstrDisturbanceBox_iff] at hw; have hw0 := abs_le.mp hw.1; have hw1 := abs_le.mp hw.2
  have hstep : ∀ w' j, cstrEulerStep 0.1 x u w' j = cstrEulerStep 0.1 x u 0 j + 0.1 * w' j :=
    fun w' j ↦
    by rw [cstrEulerStep_affine_disturbance 0.1 x u w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [polytopeResidual_def, polytopeResidual_def, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, hstep w 0, hstep w 1,
    hstep (cstrCornerW i) 0, hstep (cstrCornerW i) 1]
  simp only [cstrBoxMatrix_def, cstrSafeBoxRHS_def, Matrix.of_apply]
  fin_cases i <;> simp [cstrCornerW] <;> norm_num <;> linarith

private lemma continuous_maxViolationOptimalValue_cstr (x : Fin 2 → ℝ) :
    Continuous (fun u : Fin 1 → ℝ ↦ maxViolationOptimalValue cstrBoxMatrix cstrSafeBoxRHS
      (cstrEulerStep 0.1) cstrDisturbanceBox x u) := by
  let g : Fin 4 → (Fin 1 → ℝ) → ℝ := fun i u ↦
    polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u (cstrCornerW i)) i
  have heq : (fun u : Fin 1 → ℝ ↦ maxViolationOptimalValue cstrBoxMatrix cstrSafeBoxRHS
      (cstrEulerStep 0.1) cstrDisturbanceBox x u) =
      fun u ↦ max (g 0 u) (max (g 1 u) (max (g 2 u) (g 3 u))) := by
    ext u
    have hle : ∀ w ∈ cstrDisturbanceBox, maxViolationAt cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) x u w ≤ max (g 0 u) (max (g 1 u) (max (g 2 u) (g 3 u))) := by
      intro w hw; rw [maxViolationAt_def, polytopeMaxViolation_le_iff]; intro i
      have hci := cstrEulerStep_residual_le_corner x u hw i
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci ⊢
      · exact hci.trans (le_max_left _ _)
      · exact hci.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact hci.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · exact hci.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hbdd : BddAbove ((maxViolationAt cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) x u) '' cstrDisturbanceBox) := ⟨_, fun _ ⟨w, hw, h⟩ ↦ h ▸ hle w hw⟩
    have hgi : ∀ i : Fin 4, g i u ≤ maxViolationOptimalValue cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) cstrDisturbanceBox x u := fun i ↦
      (polytopeResidual_le_polytopeMaxViolation cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1 x u (cstrCornerW i)) i).trans <| by
        rw [← maxViolationAt_def, maxViolationOptimalValue_def]
        exact le_csSup hbdd ⟨cstrCornerW i, cstrCornerW_mem i, rfl⟩
    refine le_antisymm ?_ (max_le (hgi 0) (max_le (hgi 1) (max_le (hgi 2) (hgi 3))))
    rw [maxViolationOptimalValue_def]
    exact csSup_le ⟨_, ⟨0, zero_mem_cstrDisturbanceBox, rfl⟩⟩ fun _ ⟨w, hw, h⟩ ↦ h ▸ hle w hw
  have hg : ∀ i : Fin 4, Continuous (g i) := fun i ↦ by
    have hgi_eq : g i = fun u ↦
        cstrBoxMatrix i 0 * cstrEulerStep 0.1 x u (cstrCornerW i) 0 +
          cstrBoxMatrix i 1 * cstrEulerStep 0.1 x u (cstrCornerW i) 1 -
          cstrSafeBoxRHS i := by
      ext u; simp [g, polytopeResidual_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hgi_eq]
    refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).sub continuous_const
    · simp only [cstrEulerStep_apply, cstrRHS_zero]; exact continuous_const
    · simp only [cstrEulerStep_apply, cstrRHS_one]
      exact continuous_const.add (continuous_const.mul
        (continuous_const.add (continuous_const.mul ((continuous_apply 0).sub continuous_const))))
  rw [heq]; exact (hg 0).max ((hg 1).max ((hg 2).max (hg 3)))

private noncomputable def cstrDenseInputSeq (n : ℕ) : Fin 1 → ℝ := fun _ ↦
  315 - 30 * min (1 : ℝ) (((Nat.unpair n).1 : ℝ) / (((Nat.unpair (Nat.unpair n).2).1 : ℝ) + 1))

private lemma cstrDenseInputSeq_mem (n : ℕ) : cstrDenseInputSeq n ∈ cstrInputBox := by
  rw [mem_cstrInputBox_iff]; dsimp only [cstrDenseInputSeq]
  let q : ℝ := ((Nat.unpair n).1 : ℝ) / (((Nat.unpair (Nat.unpair n).2).1 : ℝ) + 1)
  have h0 : 0 ≤ min 1 q := le_min zero_le_one
    (div_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  constructor <;> linarith [min_le_left 1 q]

private lemma cstrDenseInputSeq_dense (θ : ℕ) :
    cstrInputBox ⊆ closure (Set.range (fun m : ℕ ↦ cstrDenseInputSeq (θ + m))) := by
  intro u hu; rw [mem_cstrInputBox_iff] at hu; rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := (315 - u 0) / 30
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 30)
  let k : ℕ := Nat.floor (t * ((N : ℝ) + 1))
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
  have hdiv : (k : ℝ) / ((N : ℝ) + 1) ≤ t :=
    (div_le_iff₀ hN1).mpr (Nat.floor_le (mul_nonneg ht0 hN1.le))
  have hlt : t < ((k : ℝ) + 1) / ((N : ℝ) + 1) := (lt_div_iff₀ hN1).mpr (Nat.lt_floor_add_one _)
  let m : ℕ := Nat.pair k (Nat.pair N θ) - θ
  have hadd : θ + m = Nat.pair k (Nat.pair N θ) := by
    have := (Nat.right_le_pair N θ).trans (Nat.right_le_pair k (Nat.pair N θ)); omega
  have hseq : cstrDenseInputSeq (θ + m) 0 = 315 - 30 * ((k : ℝ) / ((N : ℝ) + 1)) := by
    rw [hadd]; simp only [cstrDenseInputSeq, Nat.unpair_pair, min_eq_right (hdiv.trans ht1)]
  refine ⟨cstrDenseInputSeq (θ + m), ⟨m, rfl⟩, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
  fin_cases i
  change |u 0 - cstrDenseInputSeq (θ + m) 0| < ε
  rw [hseq, show u 0 = 315 - 30 * t by dsimp only [t]; ring, abs_lt]
  rw [add_div] at hlt; constructor <;> linarith

/-- **Unconditional non-degenerate continuous-action CSTR witness for Theorem 2 (`\label{the:2}`)**:
instantiates `theorem_2_stochastic_stability_of_strict_margin` on the CSTR Euler system
(`dt = 0.1`, `cstrSafeBox`, `cstrInputBox`, `cstrDisturbanceBox`, `M = 200`), certifying
continuity of `u ↦ maxViolationOptimalValue`, strict negative safety margin via
`cstrSafePolicy`, dense exploration on `cstrInputBox` starting from unsafe action `u₀ = 315`
(`0 < milpOptimalValue`), and infinite-horizon closed-loop safety. -/
theorem exists_cstr_theorem_2_strict_margin_witness :
    ∃ (Θ : Type) (r : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (π : Θ → (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (updatePolicy : Θ → RLDataTuple (Fin 2 → ℝ) (Fin 1 → ℝ) → Θ)
      (x₀ : Fin 2 → ℝ) (θ₀ : Θ),
      x₀ ∈ cstrSafeBox ∧ (∀ θ x, x ∈ cstrSafeBox → π θ x ∈ cstrInputBox) ∧
      (∀ x ∈ cstrSafeBox, ∀ u ∈ cstrInputBox, BddAbove
        ((maxViolationAt cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) x u) ''
          cstrDisturbanceBox)) ∧
      (∀ x ∈ cstrSafeBox, ∀ u ∈ cstrInputBox, ∀ w ∈ cstrDisturbanceBox, ∀ i j : Fin 4,
        polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i -
          polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) j ≤ 200) ∧
      (∀ x ∈ cstrSafeBox, Continuous (fun u : Fin 1 → ℝ ↦ maxViolationOptimalValue
        cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) cstrDisturbanceBox x u)) ∧
      (∀ x ∈ cstrSafeBox, ∃ u ∈ cstrInputBox, maxViolationOptimalValue
        cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) cstrDisturbanceBox x u < 0) ∧
      (∀ θ x, x ∈ cstrSafeBox → cstrInputBox ⊆ closure (Set.range
        (onlineStochasticRetrainAction cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
          cstrDisturbanceBox r π updatePolicy θ x))) ∧
      0 < milpOptimalValue cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
        cstrDisturbanceBox 200 x₀ (π θ₀ x₀) ∧
      (∀ w : ℕ → Fin 2 → ℝ, (∀ k, w k ∈ cstrDisturbanceBox) → ∀ k : ℕ,
        (onlineStochasticTrajectory cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
          cstrDisturbanceBox 200 r π updatePolicy x₀ θ₀ w k).1 ∈ cstrSafeBox ∧
        (onlineStochasticTrajectory cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
          cstrDisturbanceBox 200 r π updatePolicy x₀ θ₀ w k).1 ∈ cstrStateBox ∧
        onlineStochasticAction cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
          cstrDisturbanceBox 200 r π updatePolicy x₀ θ₀ w k ∈ cstrInputBox) := by
  let r := fun (_ : Fin 2 → ℝ) (_ : Fin 1 → ℝ) xNext ↦ cstrDiscreteReward cstrSafeBox xNext
  let π := fun (θ : ℕ) (_ : Fin 2 → ℝ) ↦ cstrDenseInputSeq θ
  let updatePolicy := fun (θ : ℕ) (_ : RLDataTuple (Fin 2 → ℝ) (Fin 1 → ℝ)) ↦ θ + 1
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0.5 else 350
  have hx₀ : x₀ ∈ cstrSafeBox := by rw [mem_cstrSafeBox_iff]; norm_num [x₀]
  have hpoly : polytopicSet cstrBoxMatrix cstrSafeBoxRHS = cstrSafeBox := by
    rw [polytopicSet_def, ← cstrSafeBox_eq_matrixPolyhedron]
  have hbdd_safe : ∀ x ∈ cstrSafeBox, ∀ u ∈ cstrInputBox, BddAbove
      ((maxViolationAt cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) x u) ''
        cstrDisturbanceBox) := fun x hx u hu ↦ (cstrEulerStep_bddAbove_and_spread hx hu).1
  have hM_safe : ∀ x ∈ cstrSafeBox, ∀ u ∈ cstrInputBox, ∀ w ∈ cstrDisturbanceBox, ∀ i j : Fin 4,
      polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) i -
        polytopeResidual cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1 x u w) j ≤ 200 :=
    fun x hx u hu ↦ (cstrEulerStep_bddAbove_and_spread hx hu).2
  have hdense : ∀ θ x, cstrInputBox ⊆ closure (Set.range (onlineStochasticRetrainAction
      cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) cstrDisturbanceBox
      r π updatePolicy θ x)) := fun θ x ↦ by
    have hagent : ∀ m, onlineStochasticRetrainAgent cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) cstrDisturbanceBox r π updatePolicy θ x m = θ + m := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [onlineStochasticRetrainAgent_succ]
        dsimp only
        rw [ih]
        rfl
    rw [show Set.range (onlineStochasticRetrainAction cstrBoxMatrix cstrSafeBoxRHS
        (cstrEulerStep 0.1) cstrDisturbanceBox r π updatePolicy θ x) =
        Set.range (fun m : ℕ ↦ cstrDenseInputSeq (θ + m)) from
      Set.ext fun u ↦ by simp only [Set.mem_range, onlineStochasticRetrainAction_def, hagent]; rfl]
    exact cstrDenseInputSeq_dense θ
  have hstrict : ∀ x ∈ cstrSafeBox, ∃ u ∈ cstrInputBox, maxViolationOptimalValue
      cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) cstrDisturbanceBox x u < 0 := fun x hx ↦ by
    refine ⟨cstrSafePolicy x, cstrSafePolicy_mem_cstrInputBox hx, ?_⟩
    have hle : maxViolationOptimalValue
        cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1) cstrDisturbanceBox x (cstrSafePolicy x) ≤
        -(1 / 10000 : ℝ) := by
      rw [maxViolationOptimalValue_def]
      refine csSup_le ⟨_, ⟨0, zero_mem_cstrDisturbanceBox, rfl⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [maxViolationAt_def, polytopeMaxViolation_le_iff]
      intro i
      rw [polytopeResidual_def]
      exact cstrEulerStep_cstrSafePolicy_strict_polytope_neg hx hw i
    linarith
  have hunsafe : 0 < milpOptimalValue cstrBoxMatrix cstrSafeBoxRHS (cstrEulerStep 0.1)
      cstrDisturbanceBox 200 x₀ (π 0 x₀) := by
    rw [zero_lt_milpOptimalValue_iff_exists_notMem_polytopicSet cstrBoxMatrix cstrSafeBoxRHS
      (cstrEulerStep 0.1) ⟨0, zero_mem_cstrDisturbanceBox⟩ x₀ (π 0 x₀)
      (hbdd_safe x₀ hx₀ (π 0 x₀) (cstrDenseInputSeq_mem 0))
      (hM_safe x₀ hx₀ (π 0 x₀) (cstrDenseInputSeq_mem 0))]
    refine ⟨0, zero_mem_cstrDisturbanceBox, fun hmem ↦ ?_⟩
    rw [polytopicSet_def, ← cstrSafeBox_eq_matrixPolyhedron, mem_cstrSafeBox_iff] at hmem
    have hk := cstrRateCoeff_bounds_of_mem_Icc (T := 350) ⟨by norm_num, by norm_num⟩
    have hstep1 : cstrEulerStep 0.1 x₀ (π 0 x₀) 0 1 =
        350 + 0.1 * ((50000 / 239) * cstrRateCoeff 350 * 0.5 + (500 / 239) * (315 - 350)) := by
      rw [cstrEulerStep_apply, cstrRHS_one_eq]
      norm_num [π, cstrDenseInputSeq, Nat.unpair_zero, x₀]
    linarith [hmem.2.2.2, hk.1]
  refine ⟨ℕ, r, π, updatePolicy, x₀, 0, hx₀, fun θ _ _ ↦ cstrDenseInputSeq_mem θ,
    hbdd_safe, hM_safe, fun x _ ↦ continuous_maxViolationOptimalValue_cstr x, hstrict,
    fun θ x _ ↦ hdense θ x, hunsafe, fun w hw k ↦ hpoly ▸
      theorem_2_stochastic_stability_of_strict_margin
        cstrBoxMatrix cstrSafeBoxRHS (hpoly ▸ cstrSafeBox_subset_cstrStateBox)
        ⟨0, zero_mem_cstrDisturbanceBox⟩ 200 r updatePolicy (fun θ _ _ ↦ cstrDenseInputSeq_mem θ)
        (fun x hx u hu ↦ hbdd_safe x (hpoly ▸ hx) u hu)
        (fun x hx u hu ↦ hM_safe x (hpoly ▸ hx) u hu)
        (fun x _ ↦ continuous_maxViolationOptimalValue_cstr x)
        (fun x hx ↦ hstrict x (hpoly ▸ hx)) (fun θ x _ ↦ hdense θ x) (hpoly ▸ hx₀) 0 hw k⟩

end StochasticProbAndCSTR

end Papers.arxiv_2305_15602
