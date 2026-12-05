module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v1), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_00306.ProjectionOperator
public import Papers.arxiv_2305_00306.StepByStep

import Mathlib.Data.List.ChainOfFn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approaching Game Example: Universal Step-by-Step Feasibility Without Classical Multiselectors

Formalization of Section 5.3 (Example 3) of Dmitrii A. Serkov, *On a construction of a partially
non-anticipative multiselector and its applications to dynamic optimization problems*
(`arXiv:2305.00306v1`), analyzing an approaching differential game on $[0, 2]$ governed by the
scalar Cauchy problem $\dot x(t) = u(t) - v(t)$, $x(0) = 0$, with countable piecewise-constant
control and disturbance sets $\mathbf{U} = \{u_i \mid i \in \mathbb{N}_+\}$ and
$\mathbf{V} = \{v_i \mid i \in \mathbb{N}_+\}$ and terminal target $x(2) \ge 0$.

In this example, the optimal response multifunction
$\alpha : \mathbf{V} \to \mathcal{P}(\mathbf{U})$ admits no nonempty-valued classical
non-anticipative multiselector with respect to the continuous prefix filtration
$\mathcal{T} = \{[0, \tau] \mid \tau \in [0, 2]\}$, yet $(\alpha, \Delta)$ is step-by-step
feasible for every finite partition $\Delta$ of $[0, 2]$.

## Main declarations

All declarations reside in the `Papers.arxiv_2305_00306` namespace:

- **Controls, disturbances, and Bochner-integral Cauchy trajectories**:
  - `approachingControlRaw`, `approachingDisturbanceRaw`, `approachingControl`,
    `approachingDisturbance`, `approachingControlSet`, `approachingDisturbanceSet`,
    `approachingCtrl`, `approachingDist`, `approachingCtrl_bijective`,
    `approachingDist_bijective`.
  - `approachingControlIntegral`, `approachingDisturbanceIntegral`, `approachingTrajectory`,
    `approachingControlRaw_intervalIntegrable`, `approachingDisturbanceRaw_intervalIntegrable`,
    `approachingTrajectory_zero`, `approachingTrajectory_continuous`,
    `approachingTrajectory_hasDerivAt`, `approachingTrajectory_eq_sub`,
    `approachingControlIntegral_two`, `approachingDisturbanceIntegral_two`,
    `approachingTrajectory_two`, `approachingTrajectory_two_nonneg_iff`.
- **Optimal response multifunction**:
  - `approachingAlpha`, `approachingAlpha_integral_eq_trajectory`,
    `approachingCtrl_mem_alpha_iff`, `approachingAlpha_dist_eq`, `approachingAlpha_anti`,
    `approaching_effectiveDom_alpha`.
- **Disturbance germs and single-step projections**:
  - `approaching_disturbanceGerm_of_le_one`, `approaching_disturbanceGerm_of_mem_Ioc`,
    `approaching_exists_bin_of_mem_Ioc`, `approaching_domRestrict_ctrl_injective`.
  - `approaching_singleProj_eq_self_of_effectiveDom_eq_univ`,
    `approaching_singleProj_eq_bot_of_effectiveDom_ne_univ`,
    `approaching_singleProj_eq_self_iff_of_le_one`, `approaching_singleProj_alpha_of_le_one`,
    `approachingPartialCounterexample`, `approaching_singleProj_sub_alpha_counterexample`.
  - `approaching_singleProj_apply_of_mem_Ioc`, `approaching_singleProj_alpha_of_mem_Ioc`,
    `approaching_singleProj_alpha_eq_max`, `approaching_effectiveDom_singleProj_alpha`,
    `approaching_singleProj_singleProj_alpha_of_mem_Ioc`,
    `approaching_singleProj_singleProj_alpha_absorb`.
- **Partition collapse, step-by-step feasibility, and absence of classical multiselectors**:
  - `approachingPtsAfterOne`, `approachingMinAfterOne`,
    `approaching_prefixInterval_minAfterOne_mem_filtration`,
    `approaching_familyProj_filtration_eq`, `approaching_effectiveDom_familyProj_filtration`,
    `approaching_nonemptyMultiselectors_filtration_nonempty`, `approaching_isStepByStepFeasible`.
  - `approachingHarmonicFiltration`, `approaching_iInter_singleProj_harmonic_eq_empty`,
    `approaching_nonemptyMultiselectors_harmonicFiltration_eq_empty`,
    `approaching_nonemptyMultiselectors_intervalFiltration_eq_empty`,
    `approaching_multiselectors_intervalFiltration_eq_singleton_bot`,
    `approaching_familyProj_intervalFiltration_eq_bot`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v1`),
Section 5.3 (`\label{ex3}`, lines 1257–1393):

- Eqs. `\label{sys5}`, `\label{UV-def51}` (lines 1272–1295):
  `approachingControlRaw`, `approachingDisturbanceRaw`, `approachingControl`,
  `approachingDisturbance`, `approachingControlSet`, `approachingDisturbanceSet`,
  `approachingCtrl`, `approachingDist`, `approachingTrajectory`, `approachingTrajectory_zero`,
  `approachingTrajectory_continuous`, `approachingTrajectory_hasDerivAt`.
- Integrals ${\bf u}_i$, ${\bf v}_i$, Eq. `\label{x-ij}`, and meeting criterion (lines 1299–1315):
  `approachingControlIntegral`, `approachingDisturbanceIntegral`, `approachingTrajectory_eq_sub`,
  `approachingControlIntegral_two`, `approachingDisturbanceIntegral_two`,
  `approachingTrajectory_two`, `approachingTrajectory_two_nonneg_iff`.
- Eq. `\label{al5-def}` (lines 1316–1321): `approachingAlpha`, `approachingAlpha_dist_eq`,
  `approachingCtrl_mem_alpha_iff`, `approaching_effectiveDom_alpha`.
- Disturbance germ formulas (lines 1328–1340): `approaching_disturbanceGerm_of_le_one`,
  `approaching_disturbanceGerm_of_mem_Ioc`.
- Eqs. `\label{ana-al0-ex5}`, `\label{ana-al2-ex5}` (lines 1344–1357):
  `approaching_singleProj_alpha_of_le_one`, `approaching_singleProj_alpha_of_mem_Ioc`,
  `approaching_effectiveDom_singleProj_alpha`.
- Eqs. `\label{ana-be0-ex5}`, `\label{ana-be1-ex5}` (lines 1358–1370):
  `approaching_singleProj_eq_self_iff_of_le_one`,
  `approaching_singleProj_eq_self_of_effectiveDom_eq_univ`,
  `approaching_singleProj_sub_alpha_counterexample`,
  `approaching_singleProj_singleProj_alpha_of_mem_Ioc`,
  `approaching_singleProj_singleProj_alpha_absorb`.
- Eq. `\label{Ana-com5}` and universal step-by-step feasibility (lines 1372–1379):
  `approachingMinAfterOne`, `approaching_familyProj_filtration_eq`,
  `approaching_nonemptyMultiselectors_filtration_nonempty`, `approaching_isStepByStepFeasible`.
- Absence of classical non-anticipative multiselectors $\mathbf{N}^0(\alpha) = \varnothing$
  (lines 1381–1393): `approachingHarmonicFiltration`,
  `approaching_iInter_singleProj_harmonic_eq_empty`,
  `approaching_nonemptyMultiselectors_intervalFiltration_eq_empty`.

## Formalization Notes

- Statement discrepancy in `arXiv:2305.00306v1`, Section 5.3, Eq. `(72)` (`\label{ana-be0-ex5}`,
  lines 1358–1361): the source states $\langle \beta \rangle_{H_\tau} = \beta$ for $\tau \in [0, 1]$
  and arbitrary $\beta \sqsubseteq \alpha$. Because $\mathbf{V}(v \mid H_\tau) = \mathbf{V}$ for
  $\tau \le 1$, any control $u \in \beta(v)$ satisfies
  $u|_{H_\tau} \in \llparenthesis \beta(v') \mid H_\tau \rrparenthesis$ for all $v' \in \mathbf{V}$
  if and only if $\beta(v') \neq \varnothing$ for all $v' \in \mathbf{V}$. When $\beta$ has proper
  nonempty effective domain (for instance `approachingPartialCounterexample`, sending $v_1 \mapsto
  \{u_1\}$ and $v_j \mapsto \varnothing$ for $j > 1$), $\langle \beta \rangle_{H_\tau} = \bot \neq
  \beta$; see `approaching_singleProj_sub_alpha_counterexample`. The sharp identity
  $\langle \beta \rangle_{H_\tau} = \beta$ holds if and only if
  $\mathrm{(DOM)}[\beta] = \mathbf{V}$ or $\mathrm{(DOM)}[\beta] = \varnothing$
  (`approaching_singleProj_eq_self_iff_of_le_one`), and in particular holds whenever
  $\mathrm{(DOM)}[\beta] = \mathbf{V}$ (`approaching_singleProj_eq_self_of_effectiveDom_eq_univ`),
  which suffices for all intermediate projections $\beta = \langle \alpha \rangle_{H_\xi}$ used in
  Eq. `\label{Ana-com5}`.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### 1. Controls, disturbances, and integral Cauchy trajectories on $[0, 2]$ -/

section Dynamics

private lemma approaching_pnat_cast_pos (i : ℕ+) : (0 : ℝ) < (i : ℝ) :=
  Nat.cast_pos.mpr i.pos

private lemma approaching_one_le_pnat_cast (i : ℕ+) : (1 : ℝ) ≤ (i : ℝ) :=
  Nat.one_le_cast.mpr (Nat.succ_le_of_lt i.pos)

private lemma approaching_inv_le_one (i : ℕ+) : 1 / (i : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (approaching_one_le_pnat_cast i) (approaching_pnat_cast_pos i).le

private lemma approaching_inv_pos (i : ℕ+) : 0 < 1 / (i : ℝ) :=
  one_div_pos.mpr (approaching_pnat_cast_pos i)

/-- Raw piecewise-constant control profile $u_i : \mathbb{R} \to \mathbb{R}$ equal to $0$ on
$(-\infty, 1]$ and $1 - 1/i$ on $(1, \infty)$ for $i \in \mathbb{N}_+$. -/
noncomputable def approachingControlRaw (i : ℕ+) (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else 1 - 1 / (i : ℝ)

/-- Definitional unfolding of `approachingControlRaw`. -/
theorem approachingControlRaw_def (i : ℕ+) (t : ℝ) :
    approachingControlRaw i t = if t ≤ 1 then 0 else 1 - 1 / (i : ℝ) := by rfl

@[simp]
theorem approachingControlRaw_of_le (i : ℕ+) {t : ℝ} (ht : t ≤ 1) :
    approachingControlRaw i t = 0 := by
  simp only [approachingControlRaw_def, ht, ↓reduceIte]

@[simp]
theorem approachingControlRaw_of_gt (i : ℕ+) {t : ℝ} (ht : 1 < t) :
    approachingControlRaw i t = 1 - 1 / (i : ℝ) := by
  have hnot : ¬ t ≤ 1 := not_le.mpr ht
  simp only [approachingControlRaw_def, hnot, ↓reduceIte]

/-- Every raw control profile $u_i$ is nonnegative on $\mathbb{R}$. -/
theorem approachingControlRaw_nonneg (i : ℕ+) (t : ℝ) : 0 ≤ approachingControlRaw i t := by
  by_cases ht : t ≤ 1
  · rw [approachingControlRaw_of_le i ht]
  · rw [approachingControlRaw_of_gt i (not_le.mp ht)]
    linarith [approaching_inv_le_one i]

/-- Raw piecewise-constant disturbance profile $v_i : \mathbb{R} \to \mathbb{R}$ equal to $0$ on
$(-\infty, 1 + 1/i]$ and $1$ on $(1 + 1/i, \infty)$ for $i \in \mathbb{N}_+$. -/
noncomputable def approachingDisturbanceRaw (i : ℕ+) (t : ℝ) : ℝ :=
  if t ≤ 1 + 1 / (i : ℝ) then 0 else 1

/-- Definitional unfolding of `approachingDisturbanceRaw`. -/
theorem approachingDisturbanceRaw_def (i : ℕ+) (t : ℝ) :
    approachingDisturbanceRaw i t = if t ≤ 1 + 1 / (i : ℝ) then 0 else 1 := by rfl

/-- Evaluation of `approachingDisturbanceRaw i` on $(-\infty, 1 + 1/i]$. -/
theorem approachingDisturbanceRaw_of_le (i : ℕ+) {t : ℝ} (ht : t ≤ 1 + 1 / (i : ℝ)) :
    approachingDisturbanceRaw i t = 0 := by
  simp only [approachingDisturbanceRaw_def, ht, ↓reduceIte]

/-- Evaluation of `approachingDisturbanceRaw i` on $(1 + 1/i, \infty)$. -/
theorem approachingDisturbanceRaw_of_gt (i : ℕ+) {t : ℝ} (ht : 1 + 1 / (i : ℝ) < t) :
    approachingDisturbanceRaw i t = 1 := by
  have hnot : ¬ t ≤ 1 + 1 / (i : ℝ) := not_le.mpr ht
  simp only [approachingDisturbanceRaw_def, hnot, ↓reduceIte]

/-- Every raw disturbance profile $v_i$ is nonnegative on $\mathbb{R}$. -/
theorem approachingDisturbanceRaw_nonneg (i : ℕ+) (t : ℝ) :
    0 ≤ approachingDisturbanceRaw i t := by
  by_cases ht : t ≤ 1 + 1 / (i : ℝ)
  · rw [approachingDisturbanceRaw_of_le i ht]
  · rw [approachingDisturbanceRaw_of_gt i (not_le.mp ht)]
    exact zero_le_one

private lemma approaching_step_monotone (c d : ℝ) (hd : 0 ≤ d) :
    Monotone (fun t : ℝ ↦ if t ≤ c then (0 : ℝ) else d) := by
  intro x y hxy
  dsimp only
  split_ifs with hx hy hy
  · exact le_rfl
  · exact hd
  · linarith
  · exact le_rfl

/-- Monotonicity of `approachingControlRaw i` on $\mathbb{R}$. -/
theorem approachingControlRaw_monotone (i : ℕ+) : Monotone (approachingControlRaw i) :=
  approaching_step_monotone 1 (1 - 1 / (i : ℝ)) (by linarith [approaching_inv_le_one i])

/-- Monotonicity of `approachingDisturbanceRaw i` on $\mathbb{R}$. -/
theorem approachingDisturbanceRaw_monotone (i : ℕ+) : Monotone (approachingDisturbanceRaw i) :=
  approaching_step_monotone (1 + 1 / (i : ℝ)) 1 zero_le_one

/-- Restriction of the $i$-th control profile $u_i$ to the time interval $[0, 2]$. -/
noncomputable def approachingControl (i : ℕ+) (t : Set.Icc (0 : ℝ) 2) : ℝ :=
  approachingControlRaw i t.1

/-- Definitional unfolding of `approachingControl`. -/
theorem approachingControl_def (i : ℕ+) :
    approachingControl i = fun t : Set.Icc (0 : ℝ) 2 ↦ approachingControlRaw i t.1 := by rfl

@[simp, grind =]
theorem approachingControl_apply (i : ℕ+) (t : Set.Icc (0 : ℝ) 2) :
    approachingControl i t = approachingControlRaw i t.1 := by rfl

/-- Distinct indices $i \neq j$ in $\mathbb{N}_+$ define distinct controls on $[0, 2]$. -/
theorem approachingControl_injective : Function.Injective approachingControl := by
  intro i j hij
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have heval := congr_fun hij ⟨2, h2⟩
  simp only [approachingControl_apply, approachingControlRaw_of_gt _ one_lt_two] at heval
  have hdiv : 1 / (i : ℝ) = 1 / (j : ℝ) := by linarith
  have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := inv_inj.mp (by simpa only [one_div] using hdiv)
  exact Subtype.ext (Nat.cast_inj.mp hcast)

/-- Restriction of the $i$-th disturbance profile $v_i$ to the time interval $[0, 2]$. -/
noncomputable def approachingDisturbance (i : ℕ+) (t : Set.Icc (0 : ℝ) 2) : ℝ :=
  approachingDisturbanceRaw i t.1

/-- Definitional unfolding of `approachingDisturbance`. -/
theorem approachingDisturbance_def (i : ℕ+) :
    approachingDisturbance i = fun t : Set.Icc (0 : ℝ) 2 ↦ approachingDisturbanceRaw i t.1 := by rfl

@[simp, grind =]
theorem approachingDisturbance_apply (i : ℕ+) (t : Set.Icc (0 : ℝ) 2) :
    approachingDisturbance i t = approachingDisturbanceRaw i t.1 := by rfl

private lemma approaching_disturbance_ne_of_lt {i j : ℕ+} (hlt : i < j) :
    approachingDisturbance i ≠ approachingDisturbance j := by
  intro heq
  have ht_mem : 1 + 1 / (i : ℝ) ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by linarith [approaching_inv_pos i], by linarith [approaching_inv_le_one i]⟩
  have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt
  have hdiv_lt : 1 / (j : ℝ) < 1 / (i : ℝ) :=
    one_div_lt_one_div_of_lt (approaching_pnat_cast_pos i) hij_cast
  have hgt_j : 1 + 1 / (j : ℝ) < 1 + 1 / (i : ℝ) := by linarith
  have heval := congr_fun heq ⟨1 + 1 / (i : ℝ), ht_mem⟩
  simp only [approachingDisturbance_apply, approachingDisturbanceRaw_of_le i le_rfl,
    approachingDisturbanceRaw_of_gt j hgt_j] at heval
  norm_num at heval

/-- Distinct indices $i \neq j$ in $\mathbb{N}_+$ define distinct disturbances on $[0, 2]$. -/
theorem approachingDisturbance_injective : Function.Injective approachingDisturbance := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (approaching_disturbance_ne_of_lt hlt hij)
  · rfl
  · exact False.elim (approaching_disturbance_ne_of_lt hgt hij.symm)

/-- Admissible control set $\mathbf{U} = \{u_i \mid i \in \mathbb{N}_+\}$ on $[0, 2]$. -/
noncomputable def approachingControlSet : Set (Set.Icc (0 : ℝ) 2 → ℝ) :=
  Set.range approachingControl

/-- Definitional unfolding of `approachingControlSet`. -/
theorem approachingControlSet_def :
    approachingControlSet = Set.range approachingControl := by rfl

@[simp, grind =]
theorem approaching_mem_controlSet {u : Set.Icc (0 : ℝ) 2 → ℝ} :
    u ∈ approachingControlSet ↔ ∃ i : ℕ+, approachingControl i = u := Iff.rfl

/-- Admissible disturbance set $\mathbf{V} = \{v_i \mid i \in \mathbb{N}_+\}$ on $[0, 2]$. -/
noncomputable def approachingDisturbanceSet : Set (Set.Icc (0 : ℝ) 2 → ℝ) :=
  Set.range approachingDisturbance

/-- Definitional unfolding of `approachingDisturbanceSet`. -/
theorem approachingDisturbanceSet_def :
    approachingDisturbanceSet = Set.range approachingDisturbance := by rfl

@[simp, grind =]
theorem approaching_mem_disturbanceSet {v : Set.Icc (0 : ℝ) 2 → ℝ} :
    v ∈ approachingDisturbanceSet ↔ ∃ i : ℕ+, approachingDisturbance i = v := Iff.rfl

/-- Bundled $i$-th admissible control $u_i \in \mathbf{U}$. -/
noncomputable def approachingCtrl (i : ℕ+) : ↥approachingControlSet :=
  ⟨approachingControl i, i, rfl⟩

/-- Definitional unfolding of `approachingCtrl`. -/
theorem approachingCtrl_def (i : ℕ+) :
    approachingCtrl i = ⟨approachingControl i, approaching_mem_controlSet.mpr ⟨i, rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem approachingCtrl_coe (i : ℕ+) : (approachingCtrl i).1 = approachingControl i := by rfl

/-- Injectivity of the index parametrization `approachingCtrl`. -/
theorem approachingCtrl_injective : Function.Injective approachingCtrl :=
  fun _ _ h ↦ approachingControl_injective (congr_arg Subtype.val h)

/-- Surjectivity of the index parametrization `approachingCtrl`. -/
theorem approachingCtrl_surjective : Function.Surjective approachingCtrl := by
  rintro ⟨_, i, rfl⟩
  exact ⟨i, rfl⟩

/-- The parametrization $i \mapsto u_i$ is a bijection between $\mathbb{N}_+$ and $\mathbf{U}$. -/
theorem approachingCtrl_bijective : Function.Bijective approachingCtrl :=
  ⟨approachingCtrl_injective, approachingCtrl_surjective⟩

@[simp]
theorem approachingCtrl_inj {i j : ℕ+} : approachingCtrl i = approachingCtrl j ↔ i = j :=
  approachingCtrl_injective.eq_iff

/-- Bundled $i$-th admissible disturbance $v_i \in \mathbf{V}$. -/
noncomputable def approachingDist (i : ℕ+) : ↥approachingDisturbanceSet :=
  ⟨approachingDisturbance i, i, rfl⟩

/-- Definitional unfolding of `approachingDist`. -/
theorem approachingDist_def (i : ℕ+) :
    approachingDist i =
      ⟨approachingDisturbance i, approaching_mem_disturbanceSet.mpr ⟨i, rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem approachingDist_coe (i : ℕ+) : (approachingDist i).1 = approachingDisturbance i := by rfl

/-- Injectivity of the index parametrization `approachingDist`. -/
theorem approachingDist_injective : Function.Injective approachingDist :=
  fun _ _ h ↦ approachingDisturbance_injective (congr_arg Subtype.val h)

/-- Surjectivity of the index parametrization `approachingDist`. -/
theorem approachingDist_surjective : Function.Surjective approachingDist := by
  rintro ⟨_, i, rfl⟩
  exact ⟨i, rfl⟩

/-- The parametrization $i \mapsto v_i$ is a bijection between $\mathbb{N}_+$ and $\mathbf{V}$. -/
theorem approachingDist_bijective : Function.Bijective approachingDist :=
  ⟨approachingDist_injective, approachingDist_surjective⟩

@[simp]
theorem approachingDist_inj {i j : ℕ+} : approachingDist i = approachingDist j ↔ i = j :=
  approachingDist_injective.eq_iff

/-- Cumulative control integral ${\bf u}_i(t) = \int_0^t u_i(s)\,ds$. -/
noncomputable def approachingControlIntegral (i : ℕ+) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, approachingControlRaw i s

/-- Definitional unfolding of `approachingControlIntegral`. -/
theorem approachingControlIntegral_def (i : ℕ+) (t : ℝ) :
    approachingControlIntegral i t = ∫ s in (0 : ℝ)..t, approachingControlRaw i s := by rfl

@[simp]
theorem approachingControlIntegral_zero (i : ℕ+) : approachingControlIntegral i 0 = 0 :=
  intervalIntegral.integral_same

/-- Cumulative disturbance integral ${\bf v}_i(t) = \int_0^t v_i(s)\,ds$. -/
noncomputable def approachingDisturbanceIntegral (i : ℕ+) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, approachingDisturbanceRaw i s

/-- Definitional unfolding of `approachingDisturbanceIntegral`. -/
theorem approachingDisturbanceIntegral_def (i : ℕ+) (t : ℝ) :
    approachingDisturbanceIntegral i t = ∫ s in (0 : ℝ)..t, approachingDisturbanceRaw i s := by rfl

@[simp]
theorem approachingDisturbanceIntegral_zero (i : ℕ+) : approachingDisturbanceIntegral i 0 = 0 :=
  intervalIntegral.integral_same

/-- Cauchy trajectory $x_{ij}(t) = \int_0^t (u_i(s) - v_j(s))\,ds$ solving
$\dot x(t) = u_i(t) - v_j(t)$ with initial state $x(0) = 0$. -/
noncomputable def approachingTrajectory (i j : ℕ+) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (approachingControlRaw i s - approachingDisturbanceRaw j s)

/-- Definitional unfolding of `approachingTrajectory`. -/
theorem approachingTrajectory_def (i j : ℕ+) (t : ℝ) :
    approachingTrajectory i j t =
      ∫ s in (0 : ℝ)..t, (approachingControlRaw i s - approachingDisturbanceRaw j s) := by rfl

/-- Initial condition $x_{ij}(0) = 0$ of the Cauchy trajectory. -/
@[simp]
theorem approachingTrajectory_zero (i j : ℕ+) : approachingTrajectory i j 0 = 0 :=
  intervalIntegral.integral_same

/-- Interval integrability of $u_i$ on every compact interval $[a, b] \subseteq \mathbb{R}$. -/
theorem approachingControlRaw_intervalIntegrable (i : ℕ+) (a b : ℝ) :
    IntervalIntegrable (approachingControlRaw i) MeasureTheory.volume a b :=
  (approachingControlRaw_monotone i).intervalIntegrable

/-- Interval integrability of $v_j$ on every compact interval $[a, b] \subseteq \mathbb{R}$. -/
theorem approachingDisturbanceRaw_intervalIntegrable (j : ℕ+) (a b : ℝ) :
    IntervalIntegrable (approachingDisturbanceRaw j) MeasureTheory.volume a b :=
  (approachingDisturbanceRaw_monotone j).intervalIntegrable

/-- Continuity of the cumulative control integral ${\bf u}_i$ on $\mathbb{R}$. -/
theorem approachingControlIntegral_continuous (i : ℕ+) :
    Continuous (approachingControlIntegral i) :=
  intervalIntegral.continuous_primitive (approachingControlRaw_intervalIntegrable i) 0

/-- Continuity of the cumulative disturbance integral ${\bf v}_j$ on $\mathbb{R}$. -/
theorem approachingDisturbanceIntegral_continuous (j : ℕ+) :
    Continuous (approachingDisturbanceIntegral j) :=
  intervalIntegral.continuous_primitive (approachingDisturbanceRaw_intervalIntegrable j) 0

/-- Continuity $x_{ij} \in C(\mathbb{R}, \mathbb{R})$ of the Cauchy trajectory. -/
theorem approachingTrajectory_continuous (i j : ℕ+) :
    Continuous (approachingTrajectory i j) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (approachingControlRaw_intervalIntegrable i a b).sub
      (approachingDisturbanceRaw_intervalIntegrable j a b)) 0

/-- Decomposition $x_{ij}(t) = {\bf u}_i(t) - {\bf v}_j(t)$ into cumulative control and
disturbance integrals. -/
theorem approachingTrajectory_eq_sub (i j : ℕ+) (t : ℝ) :
    approachingTrajectory i j t =
      approachingControlIntegral i t - approachingDisturbanceIntegral j t :=
  intervalIntegral.integral_sub (approachingControlRaw_intervalIntegrable i 0 t)
    (approachingDisturbanceRaw_intervalIntegrable j 0 t)

private lemma approaching_step_continuousAt (c d : ℝ) {x : ℝ} (hx : x ≠ c) :
    ContinuousAt (fun s : ℝ ↦ if s ≤ c then (0 : ℝ) else d) x := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ c then 0 else d
  apply Filter.EventuallyEq.continuousAt (y := f x)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · filter_upwards [Iio_mem_nhds hlt] with y hy
    have hyle : y ≤ c := le_of_lt hy
    have hxle : x ≤ c := le_of_lt hlt
    simp only [f, hyle, hxle, ↓reduceIte]
  · filter_upwards [Ioi_mem_nhds hgt] with y hy
    have hynle : ¬ y ≤ c := not_le.mpr hy
    have hxnle : ¬ x ≤ c := not_le.mpr hgt
    simp only [f, hynle, hxnle, ↓reduceIte]

private lemma approaching_step_integral_hasDerivAt (c d : ℝ) (hd : 0 ≤ d) {t : ℝ} (ht : t ≠ c) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, (if s ≤ c then (0 : ℝ) else d))
      (if t ≤ c then (0 : ℝ) else d) t := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ c then 0 else d
  have hint : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (approaching_step_monotone c d hd).intervalIntegrable
  have hcont : ∀ x ∈ ({c}ᶜ : Set ℝ), ContinuousAt f x :=
    fun _ hx ↦ approaching_step_continuousAt c d hx
  have hmeas : StronglyMeasurableAtFilter f (nhds t) MeasureTheory.volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_compl_singleton hcont t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont t ht)

/-- Differentiability $\dot{\bf u}_i(t) = u_i(t)$ at every instant $t \neq 1$. -/
theorem approachingControlIntegral_hasDerivAt (i : ℕ+) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (approachingControlIntegral i) (approachingControlRaw i t) t :=
  approaching_step_integral_hasDerivAt 1 (1 - 1 / (i : ℝ))
    (by linarith [approaching_inv_le_one i]) ht

/-- Differentiability $\dot{\bf v}_j(t) = v_j(t)$ at every instant $t \neq 1 + 1/j$. -/
theorem approachingDisturbanceIntegral_hasDerivAt (j : ℕ+) {t : ℝ} (ht : t ≠ 1 + 1 / (j : ℝ)) :
    HasDerivAt (approachingDisturbanceIntegral j) (approachingDisturbanceRaw j t) t :=
  approaching_step_integral_hasDerivAt (1 + 1 / (j : ℝ)) 1 zero_le_one ht

/-- Differential equation $\dot x_{ij}(t) = u_i(t) - v_j(t)$ at every continuity point
$t \neq 1$ and $t \neq 1 + 1/j$ of the right-hand side. -/
theorem approachingTrajectory_hasDerivAt (i j : ℕ+) {t : ℝ} (ht₁ : t ≠ 1)
    (ht₂ : t ≠ 1 + 1 / (j : ℝ)) :
    HasDerivAt (approachingTrajectory i j)
      (approachingControlRaw i t - approachingDisturbanceRaw j t) t := by
  have heq : approachingTrajectory i j =
      fun u ↦ approachingControlIntegral i u - approachingDisturbanceIntegral j u :=
    funext (approachingTrajectory_eq_sub i j)
  rw [heq]
  exact (approachingControlIntegral_hasDerivAt i ht₁).sub
    (approachingDisturbanceIntegral_hasDerivAt j ht₂)

private lemma approaching_step_integral_two (c d : ℝ) (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) (hd : 0 ≤ d) :
    (∫ s in (0 : ℝ)..2, (if s ≤ c then (0 : ℝ) else d)) = (2 - c) * d := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ c then 0 else d
  have hint₁ : IntervalIntegrable f MeasureTheory.volume 0 c :=
    (approaching_step_monotone c d hd).intervalIntegrable
  have hint₂ : IntervalIntegrable f MeasureTheory.volume c 2 :=
    (approaching_step_monotone c d hd).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have h₁ : (∫ s in (0 : ℝ)..c, f s) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le hc₀] at hs
    simp only [f, hs.2, ↓reduceIte]
  have h₂ : (∫ s in c..2, f s) = ∫ _ in c..2, d := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le hc₂] at hs
    have hnot : ¬ s ≤ c := not_le.mpr hs.1
    simp only [f, hnot, ↓reduceIte]
  rw [h₁, h₂, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_zero, zero_add]

/-- Terminal value ${\bf u}_i(2) = 1 - 1/i$ of the cumulative control integral. -/
theorem approachingControlIntegral_two (i : ℕ+) :
    approachingControlIntegral i 2 = 1 - 1 / (i : ℝ) := by
  rw [approachingControlIntegral_def]
  simp_rw [approachingControlRaw_def]
  rw [approaching_step_integral_two 1 (1 - 1 / (i : ℝ)) zero_le_one (by norm_num)
    (by linarith [approaching_inv_le_one i])]
  ring

/-- Terminal value ${\bf v}_i(2) = 1 - 1/i$ of the cumulative disturbance integral. -/
theorem approachingDisturbanceIntegral_two (i : ℕ+) :
    approachingDisturbanceIntegral i 2 = 1 - 1 / (i : ℝ) := by
  rw [approachingDisturbanceIntegral_def]
  simp_rw [approachingDisturbanceRaw_def]
  rw [approaching_step_integral_two (1 + 1 / (i : ℝ)) 1
    (by linarith [approaching_inv_pos i]) (by linarith [approaching_inv_le_one i]) zero_le_one]
  ring

/-- Terminal state formula $x_{ij}(2) = 1/j - 1/i$ for all $i, j \in \mathbb{N}_+$. -/
theorem approachingTrajectory_two (i j : ℕ+) :
    approachingTrajectory i j 2 = 1 / (j : ℝ) - 1 / (i : ℝ) := by
  rw [approachingTrajectory_eq_sub, approachingControlIntegral_two,
    approachingDisturbanceIntegral_two]
  ring

/-- Meeting criterion $x_{ij}(2) \ge 0 \iff j \le i$ at the terminal instant $t = 2$. -/
theorem approachingTrajectory_two_nonneg_iff (i j : ℕ+) :
    0 ≤ approachingTrajectory i j 2 ↔ j ≤ i := by
  rw [approachingTrajectory_two, sub_nonneg,
    one_div_le_one_div (approaching_pnat_cast_pos i) (approaching_pnat_cast_pos j)]
  exact Nat.cast_le

end Dynamics

/-! ### 2. Optimal response multifunction $\alpha$ -/

section OptimalResponse

/-- Optimal response multifunction $\alpha : \mathbf{V} \to \mathcal{P}(\mathbf{U})$ assigning to
each disturbance $v \in \mathbf{V}$ the set of controls $u \in \mathbf{U}$ whose Cauchy trajectory
meets the target $x(2, u, v) \ge 0$. -/
noncomputable def approachingAlpha (v : ↥approachingDisturbanceSet) :
    Set ↥approachingControlSet :=
  {u | 0 ≤ ∫ s in (0 : ℝ)..2,
    ((if h : s ∈ Set.Icc (0 : ℝ) 2 then u.1 ⟨s, h⟩ else 0) -
     (if h : s ∈ Set.Icc (0 : ℝ) 2 then v.1 ⟨s, h⟩ else 0))}

/-- Definitional unfolding of `approachingAlpha`. -/
theorem approachingAlpha_def (v : ↥approachingDisturbanceSet) :
    approachingAlpha v =
      {u | 0 ≤ ∫ s in (0 : ℝ)..2,
        ((if h : s ∈ Set.Icc (0 : ℝ) 2 then u.1 ⟨s, h⟩ else 0) -
         (if h : s ∈ Set.Icc (0 : ℝ) 2 then v.1 ⟨s, h⟩ else 0))} := by rfl

/-- Interval integrability on $[0, 2]$ of the zero-extended control-minus-disturbance integrand
for every $u \in \mathbf{U}$ and $v \in \mathbf{V}$. -/
theorem approachingAlpha_integrand_intervalIntegrable (u : ↥approachingControlSet)
    (v : ↥approachingDisturbanceSet) :
    IntervalIntegrable
      (fun s : ℝ ↦
        (if h : s ∈ Set.Icc (0 : ℝ) 2 then u.1 ⟨s, h⟩ else 0) -
        (if h : s ∈ Set.Icc (0 : ℝ) 2 then v.1 ⟨s, h⟩ else 0))
      MeasureTheory.volume 0 2 := by
  obtain ⟨i, rfl⟩ := approachingCtrl_surjective u
  obtain ⟨j, rfl⟩ := approachingDist_surjective v
  refine ((approachingControlRaw_intervalIntegrable i 0 2).sub
    (approachingDisturbanceRaw_intervalIntegrable j 0 2)).congr ?_
  intro s hs
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have hmem : s ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hs.1, hs.2⟩
  simp only [hmem, ↓reduceDIte, approachingCtrl_coe, approachingControl_apply,
    approachingDist_coe, approachingDisturbance_apply]

/-- On $[0, 2]$, the zero-extended terminal integral for $(u_i, v_j)$ agrees with
`approachingTrajectory i j 2`. -/
theorem approachingAlpha_integral_eq_trajectory (i j : ℕ+) :
    (∫ s in (0 : ℝ)..2,
      ((if h : s ∈ Set.Icc (0 : ℝ) 2 then (approachingCtrl i).1 ⟨s, h⟩ else 0) -
       (if h : s ∈ Set.Icc (0 : ℝ) 2 then (approachingDist j).1 ⟨s, h⟩ else 0))) =
      approachingTrajectory i j 2 := by
  rw [approachingTrajectory_def]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
  simp only [hs, ↓reduceDIte, approachingCtrl_coe, approachingControl_apply,
    approachingDist_coe, approachingDisturbance_apply]

@[simp, grind =]
theorem approachingCtrl_mem_alpha_iff {i j : ℕ+} :
    approachingCtrl i ∈ approachingAlpha (approachingDist j) ↔ j ≤ i := by
  rw [approachingAlpha_def, Set.mem_ofPred_eq, approachingAlpha_integral_eq_trajectory,
    approachingTrajectory_two_nonneg_iff]

/-- Explicit index representation $\alpha(v_j) = \{u_i \in \mathbf{U} \mid i \ge j\}$ of the
optimal response multifunction. -/
theorem approachingAlpha_dist_eq (j : ℕ+) :
    approachingAlpha (approachingDist j) = {u | ∃ i : ℕ+, j ≤ i ∧ u = approachingCtrl i} := by
  ext u
  obtain ⟨i, rfl⟩ := approachingCtrl_surjective u
  simp only [approachingCtrl_mem_alpha_iff, Set.mem_ofPred_eq, approachingCtrl_inj,
    exists_eq_right']

/-- Antitonicity $j_1 \le j_2 \Rightarrow \alpha(v_{j_2}) \subseteq \alpha(v_{j_1})$ of optimal
response sets with respect to the disturbance index. -/
theorem approachingAlpha_anti {j₁ j₂ : ℕ+} (h : j₁ ≤ j₂) :
    approachingAlpha (approachingDist j₂) ⊆ approachingAlpha (approachingDist j₁) := by
  intro u hu
  obtain ⟨i, rfl⟩ := approachingCtrl_surjective u
  exact approachingCtrl_mem_alpha_iff.mpr (h.trans (approachingCtrl_mem_alpha_iff.mp hu))

/-- Every disturbance $v \in \mathbf{V}$ admits an optimal control ($u_j \in \alpha(v_j)$), so
$\mathrm{(DOM)}[\alpha] = \mathbf{V}$. -/
theorem approaching_effectiveDom_alpha : effectiveDom approachingAlpha = Set.univ := by
  rw [effectiveDom_eq_univ_iff]
  intro v
  obtain ⟨j, rfl⟩ := approachingDist_surjective v
  exact ⟨approachingCtrl j, approachingCtrl_mem_alpha_iff.mpr le_rfl⟩

end OptimalResponse

/-! ### 3. Disturbance germs, single-step projections, and statement discrepancy -/

section SingleStepProjections

/-- On $[0, \tau]$ with $\tau \le 1$, all disturbances in $\mathbf{V}$ vanish identically, so
$\mathbf{V}(v \mid [0, \tau]) = \mathbf{V}$. -/
theorem approaching_disturbanceGerm_of_le_one {τ : ℝ} (hτ : τ ≤ 1)
    (v : ↥approachingDisturbanceSet) :
    disturbanceGerm (prefixInterval 0 2 τ) v = Set.univ := by
  obtain ⟨j, rfl⟩ := approachingDist_surjective v
  ext w
  obtain ⟨k, rfl⟩ := approachingDist_surjective w
  simp only [mem_disturbanceGerm, Set.mem_univ, iff_true]
  ext ⟨t, ht⟩
  have ht₁ : t.1 ≤ 1 := (mem_prefixInterval.mp ht).trans hτ
  have hk_le : t.1 ≤ 1 + 1 / (k : ℝ) := by linarith [approaching_inv_pos k]
  have hj_le : t.1 ≤ 1 + 1 / (j : ℝ) := by linarith [approaching_inv_pos j]
  simp only [Set.domRestrict_apply, approachingDist_coe, approachingDisturbance_apply]
  rw [approachingDisturbanceRaw_of_le k hk_le, approachingDisturbanceRaw_of_le j hj_le]

private lemma approaching_domRestrict_dist_eq_zero_of_le {i k : ℕ+} {τ : ℝ} (hk : k ≤ i)
    (hτ : τ ≤ 1 + 1 / (i : ℝ)) (t : ↥(prefixInterval 0 2 τ)) :
    (prefixInterval 0 2 τ).domRestrict (approachingDist k).1 t = 0 := by
  have hk_cast : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hk
  have hdiv : 1 / (i : ℝ) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le (approaching_pnat_cast_pos k) hk_cast
  have ht_le : t.1.1 ≤ 1 + 1 / (k : ℝ) :=
    ((mem_prefixInterval.mp t.2).trans hτ).trans (by linarith)
  simp only [Set.domRestrict_apply, approachingDist_coe, approachingDisturbance_apply,
    approachingDisturbanceRaw_of_le k ht_le]

private lemma approaching_domRestrict_dist_ne_of_gt {i m : ℕ+} {τ : ℝ} (hm : i < m)
    (hτ₁ : 1 + 1 / ((i : ℝ) + 1) < τ) (hτ₂ : τ ≤ 1 + 1 / (i : ℝ)) {k : ℕ+} (hkm : k ≠ m) :
    (prefixInterval 0 2 τ).domRestrict (approachingDist k).1 ≠
      (prefixInterval 0 2 τ).domRestrict (approachingDist m).1 := by
  intro heq
  have hm_succ : (i : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hm : (i : ℕ) + 1 ≤ m)
  have hdiv_m : 1 / (m : ℝ) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hm_succ
  have hm_lt_τ : 1 + 1 / (m : ℝ) < τ := by linarith
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by linarith [approaching_inv_pos m], hτ₂.trans (by linarith [approaching_inv_le_one i])⟩
  by_cases hki : k ≤ i
  · have hzero := approaching_domRestrict_dist_eq_zero_of_le hki hτ₂
      ⟨⟨τ, hτ_Icc⟩, mem_prefixInterval.mpr le_rfl⟩
    have heval := congr_fun heq ⟨⟨τ, hτ_Icc⟩, mem_prefixInterval.mpr le_rfl⟩
    rw [hzero] at heval
    simp only [Set.domRestrict_apply, approachingDist_coe, approachingDisturbance_apply,
      approachingDisturbanceRaw_of_gt m hm_lt_τ] at heval
    norm_num at heval
  · have hik : i < k := not_le.mp hki
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hk_succ : (i : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hik : (i : ℕ) + 1 ≤ k)
      have hdiv_k : 1 / (k : ℝ) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk_succ
      have hs_le_τ : 1 + 1 / (k : ℝ) ≤ τ := by linarith
      have hs_Icc : 1 + 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 2 :=
        ⟨by linarith [approaching_inv_pos k], hs_le_τ.trans hτ_Icc.2⟩
      have hdiv_mk : 1 / (m : ℝ) < 1 / (k : ℝ) :=
        one_div_lt_one_div_of_lt (approaching_pnat_cast_pos k) (Nat.cast_lt.mpr hlt)
      have hm_lt_k : 1 + 1 / (m : ℝ) < 1 + 1 / (k : ℝ) := by linarith
      have heval := congr_fun heq ⟨⟨1 + 1 / (k : ℝ), hs_Icc⟩, mem_prefixInterval.mpr hs_le_τ⟩
      simp only [Set.domRestrict_apply, approachingDist_coe, approachingDisturbance_apply] at heval
      rw [approachingDisturbanceRaw_of_le k le_rfl,
        approachingDisturbanceRaw_of_gt m hm_lt_k] at heval
      norm_num at heval
    · have hs_le_τ : 1 + 1 / (m : ℝ) ≤ τ := le_of_lt hm_lt_τ
      have hs_Icc : 1 + 1 / (m : ℝ) ∈ Set.Icc (0 : ℝ) 2 :=
        ⟨by linarith [approaching_inv_pos m], hs_le_τ.trans hτ_Icc.2⟩
      have hdiv_km : 1 / (k : ℝ) < 1 / (m : ℝ) :=
        one_div_lt_one_div_of_lt (approaching_pnat_cast_pos m) (Nat.cast_lt.mpr hgt)
      have hk_lt_m : 1 + 1 / (k : ℝ) < 1 + 1 / (m : ℝ) := by linarith
      have heval := congr_fun heq ⟨⟨1 + 1 / (m : ℝ), hs_Icc⟩, mem_prefixInterval.mpr hs_le_τ⟩
      simp only [Set.domRestrict_apply, approachingDist_coe, approachingDisturbance_apply] at heval
      rw [approachingDisturbanceRaw_of_gt k hk_lt_m,
        approachingDisturbanceRaw_of_le m le_rfl] at heval
      norm_num at heval

/-- Explicit disturbance germ formula on $(1 + 1/(i+1), 1 + 1/i]$: disturbances $v_j$ with
$j \le i$ still vanish on $[0, \tau]$ and form a single germ $\{v_1, \dots, v_i\}$, whereas each
$v_j$ with $j > i$ has already jumped to $1$ before $\tau$ and has singleton germ $\{v_j\}$. -/
theorem approaching_disturbanceGerm_of_mem_Ioc (i j : ℕ+) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    disturbanceGerm (prefixInterval 0 2 τ) (approachingDist j) =
      if j ≤ i then {approachingDist k | k ≤ i} else {approachingDist j} := by
  ext w
  obtain ⟨k, rfl⟩ := approachingDist_surjective w
  rw [mem_disturbanceGerm]
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte, Set.mem_ofPred_eq, approachingDist_inj, exists_eq_right]
    refine ⟨fun heq ↦ ?_, fun hki ↦ ?_⟩
    · by_contra hki
      exact approaching_domRestrict_dist_ne_of_gt (not_le.mp hki) hτ.1 hτ.2
        (ne_of_lt (lt_of_le_of_lt hji (not_le.mp hki))) heq.symm
    · ext t
      rw [approaching_domRestrict_dist_eq_zero_of_le hki hτ.2 t,
        approaching_domRestrict_dist_eq_zero_of_le hji hτ.2 t]
  · simp only [hji, ↓reduceIte, Set.mem_singleton_iff, approachingDist_inj]
    refine ⟨fun heq ↦ ?_, fun hkj ↦ hkj ▸ rfl⟩
    by_contra hkj
    exact approaching_domRestrict_dist_ne_of_gt (not_le.mp hji) hτ.1 hτ.2 hkj heq

/-- Decomposition $(1, 2] = \bigcup_{i \in \mathbb{N}_+} (1 + 1/(i+1), 1 + 1/i]$ locating the
unique dyadic-like harmonic subinterval containing any $\tau \in (1, 2]$. -/
theorem approaching_exists_bin_of_mem_Ioc {τ : ℝ} (hτ : τ ∈ Set.Ioc (1 : ℝ) 2) :
    ∃ i : ℕ+, τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ)) := by
  have hsub_pos : 0 < τ - 1 := sub_pos.mpr hτ.1
  have hsub_le : τ - 1 ≤ 1 := by linarith [hτ.2]
  have hone_le : 1 ≤ 1 / (τ - 1) := (one_le_div hsub_pos).mpr hsub_le
  let n : ℕ := ⌊1 / (τ - 1)⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr hone_le
  let i : ℕ+ := ⟨n, hn_pos⟩
  refine ⟨i, ?_, ?_⟩
  · have hlt : 1 / (τ - 1) < (i : ℝ) + 1 := Nat.lt_floor_add_one (1 / (τ - 1))
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hmul : 1 < ((i : ℝ) + 1) * (τ - 1) := (div_lt_iff₀ hsub_pos).mp hlt
    have hdiv : 1 / ((i : ℝ) + 1) < τ - 1 := (div_lt_iff₀ hi1_pos).mpr (by linarith)
    linarith
  · have hle : (i : ℝ) ≤ 1 / (τ - 1) := Nat.floor_le (by positivity)
    have hi_pos : (0 : ℝ) < (i : ℝ) := approaching_pnat_cast_pos i
    have hmul : (i : ℝ) * (τ - 1) ≤ 1 := (le_div_iff₀ hsub_pos).mp hle
    have hdiv : τ - 1 ≤ 1 / (i : ℝ) := (le_div_iff₀ hi_pos).mpr (by linarith)
    linarith

/-- For $\tau \le 1$, all admissible controls in $\mathbf{U}$ vanish on $[0, \tau]$ and hence have
identical restrictions to `prefixInterval 0 2 τ`. -/
theorem approaching_domRestrict_ctrl_eq_of_le_one {τ : ℝ} (hτ : τ ≤ 1)
    (u₁ u₂ : ↥approachingControlSet) :
    (prefixInterval 0 2 τ).domRestrict u₁.1 = (prefixInterval 0 2 τ).domRestrict u₂.1 := by
  obtain ⟨i₁, rfl⟩ := approachingCtrl_surjective u₁
  obtain ⟨i₂, rfl⟩ := approachingCtrl_surjective u₂
  ext ⟨t, ht⟩
  have ht₁ : t.1 ≤ 1 := (mem_prefixInterval.mp ht).trans hτ
  simp only [Set.domRestrict_apply, approachingCtrl_coe, approachingControl_apply,
    approachingControlRaw_of_le _ ht₁]

/-- For $\tau \in (1, 2]$, restricting admissible controls $u \in \mathbf{U}$ to $[0, \tau]$ is
injective because $u_i(\tau) = 1 - 1/i$ already distinguishes every index $i \in \mathbb{N}_+$. -/
theorem approaching_domRestrict_ctrl_injective {τ : ℝ} (hτ : τ ∈ Set.Ioc (1 : ℝ) 2) :
    Function.Injective
      (fun u : ↥approachingControlSet ↦ (prefixInterval 0 2 τ).domRestrict u.1) := by
  intro u₁ u₂ heq
  obtain ⟨i₁, rfl⟩ := approachingCtrl_surjective u₁
  obtain ⟨i₂, rfl⟩ := approachingCtrl_surjective u₂
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hτ.1], hτ.2⟩
  have heval := congr_fun heq ⟨⟨τ, hτ_Icc⟩, mem_prefixInterval.mpr le_rfl⟩
  simp only [Set.domRestrict_apply, approachingCtrl_coe, approachingControl_apply,
    approachingControlRaw_of_gt _ hτ.1] at heval
  have hdiv : 1 / (i₁ : ℝ) = 1 / (i₂ : ℝ) := by linarith
  have hcast : ((i₁ : ℕ) : ℝ) = ((i₂ : ℕ) : ℝ) := inv_inj.mp (by simpa only [one_div] using hdiv)
  exact approachingCtrl_inj.mpr (Subtype.ext (Nat.cast_inj.mp hcast))

/-- For $\tau \le 1$, any multifunction $\beta : \mathbf{V} \to \mathcal{P}(\mathbf{U})$ with full
effective domain $\mathrm{(DOM)}[\beta] = \mathbf{V}$ is fixed by
$\langle \cdot \rangle_{[0, \tau]}$. -/
theorem approaching_singleProj_eq_self_of_effectiveDom_eq_univ
    {β : ↥approachingDisturbanceSet → Set ↥approachingControlSet}
    (hdom : effectiveDom β = Set.univ) {τ : ℝ} (hτ : τ ≤ 1) :
    singleProj (prefixInterval 0 2 τ) β = β := by
  apply le_antisymm (singleProj_le _ β)
  rw [multifunction_le_iff]
  intro v u hu
  rw [mem_singleProj]
  refine ⟨hu, fun v' _ ↦ ?_⟩
  obtain ⟨u', hu'⟩ := effectiveDom_eq_univ_iff.mp hdom v'
  exact mem_restrictFunctions.mpr ⟨u', hu', approaching_domRestrict_ctrl_eq_of_le_one hτ u' u⟩

/-- For $\tau \le 1$, any multifunction $\beta : \mathbf{V} \to \mathcal{P}(\mathbf{U})$ whose
effective domain is not all of $\mathbf{V}$ projects to $\bot$ under
$\langle \cdot \rangle_{[0, \tau]}$. -/
theorem approaching_singleProj_eq_bot_of_effectiveDom_ne_univ
    {β : ↥approachingDisturbanceSet → Set ↥approachingControlSet}
    (hdom : effectiveDom β ≠ Set.univ) {τ : ℝ} (hτ : τ ≤ 1) :
    singleProj (prefixInterval 0 2 τ) β = ⊥ := by
  have hex : ∃ v₀ : ↥approachingDisturbanceSet, ¬ (β v₀).Nonempty := by
    by_contra hall
    push Not at hall
    exact hdom (effectiveDom_eq_univ_iff.mpr hall)
  obtain ⟨v₀, hv₀⟩ := hex
  ext v u
  simp only [mem_singleProj, Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro _ hall
  have hmem₀ : v₀ ∈ disturbanceGerm (prefixInterval 0 2 τ) v := by
    rw [approaching_disturbanceGerm_of_le_one hτ v]
    exact Set.mem_univ v₀
  obtain ⟨u', hu', _⟩ := mem_restrictFunctions.mp (hall v₀ hmem₀)
  exact hv₀ ⟨u', hu'⟩

/-- Sharp characterization of fixed points of $\langle \cdot \rangle_{[0, \tau]}$ for $\tau \le 1$:
a multifunction $\beta : \mathbf{V} \to \mathcal{P}(\mathbf{U})$ satisfies
$\langle \beta \rangle_{[0, \tau]} = \beta$ if and only if $\mathrm{(DOM)}[\beta] = \mathbf{V}$ or
$\mathrm{(DOM)}[\beta] = \varnothing$. -/
theorem approaching_singleProj_eq_self_iff_of_le_one {τ : ℝ} (hτ : τ ≤ 1)
    (β : ↥approachingDisturbanceSet → Set ↥approachingControlSet) :
    singleProj (prefixInterval 0 2 τ) β = β ↔
      effectiveDom β = Set.univ ∨ effectiveDom β = ∅ := by
  constructor
  · intro hfix
    by_cases hdom : effectiveDom β = Set.univ
    · exact Or.inl hdom
    · have hbot : β = ⊥ := by
        rw [← hfix, approaching_singleProj_eq_bot_of_effectiveDom_ne_univ hdom hτ]
      subst hbot
      exact Or.inr effectiveDom_bot
  · rintro (hdom | hempty)
    · exact approaching_singleProj_eq_self_of_effectiveDom_eq_univ hdom hτ
    · have hbot : β = ⊥ := by
        ext v u
        simp only [effectiveDom_eq_empty_iff.mp hempty v, Pi.bot_apply, Set.bot_eq_empty]
      subst hbot
      exact singleProj_bot _

/-- For $\tau \le 1$, the optimal response multifunction $\alpha$ satisfies
$\langle \alpha \rangle_{[0, \tau]} = \alpha$. -/
theorem approaching_singleProj_alpha_of_le_one {τ : ℝ} (hτ : τ ≤ 1) :
    singleProj (prefixInterval 0 2 τ) approachingAlpha = approachingAlpha :=
  approaching_singleProj_eq_self_of_effectiveDom_eq_univ approaching_effectiveDom_alpha hτ

/-- Concrete partial sub-multifunction $\beta \sqsubseteq \alpha$ sending $v_1 \mapsto \{u_1\}$ and
$v_j \mapsto \varnothing$ for $j \neq 1$, witnessing that $\langle \beta \rangle_{[0, \tau]} =
\beta$ fails on $[0, 1]$ when $\varnothing \neq \mathrm{(DOM)}[\beta] \neq \mathbf{V}$. -/
noncomputable def approachingPartialCounterexample
    (v : ↥approachingDisturbanceSet) : Set ↥approachingControlSet :=
  let _ := Classical.propDecidable (v = approachingDist 1)
  if v = approachingDist 1 then {approachingCtrl 1} else ∅

/-- Definitional unfolding of `approachingPartialCounterexample`. -/
theorem approachingPartialCounterexample_def (v : ↥approachingDisturbanceSet) :
    approachingPartialCounterexample v =
      (let _ := Classical.propDecidable (v = approachingDist 1)
       if v = approachingDist 1 then {approachingCtrl 1} else ∅) := by rfl

@[simp, grind =]
theorem approaching_mem_partialCounterexample {v : ↥approachingDisturbanceSet}
    {u : ↥approachingControlSet} :
    u ∈ approachingPartialCounterexample v ↔
      v = approachingDist 1 ∧ u = approachingCtrl 1 := by
  rw [approachingPartialCounterexample_def]
  by_cases hv : v = approachingDist 1
  · simp only [hv, ↓reduceIte, Set.mem_singleton_iff, true_and]
  · simp only [hv, ↓reduceIte, Set.mem_empty_iff_false, false_and]

/-- For every $\tau \le 1$, projecting `approachingPartialCounterexample` at $[0, \tau]$ yields
$\bot \neq$ `approachingPartialCounterexample`. -/
theorem approaching_singleProj_partialCounterexample_ne {τ : ℝ} (hτ : τ ≤ 1) :
    singleProj (prefixInterval 0 2 τ) approachingPartialCounterexample ≠
      approachingPartialCounterexample := by
  have hnot_univ : effectiveDom approachingPartialCounterexample ≠ Set.univ := by
    intro huniv
    obtain ⟨u, hu⟩ := effectiveDom_eq_univ_iff.mp huniv (approachingDist 2)
    have h12 : approachingDist 2 = approachingDist 1 :=
      (approaching_mem_partialCounterexample.mp hu).1
    have hne : (2 : ℕ+) ≠ 1 := by decide
    exact hne (approachingDist_inj.mp h12)
  rw [approaching_singleProj_eq_bot_of_effectiveDom_ne_univ hnot_univ hτ]
  intro hbot
  have hmem : approachingCtrl 1 ∈ approachingPartialCounterexample (approachingDist 1) :=
    approaching_mem_partialCounterexample.mpr ⟨rfl, rfl⟩
  rw [← hbot] at hmem
  exact hmem

/-- Counterexample showing that $\beta \sqsubseteq \alpha$ alone does not imply
$\langle \beta \rangle_{[0, \tau]} = \beta$ for $\tau \in [0, 1]$ without full effective domain. -/
theorem approaching_singleProj_sub_alpha_counterexample :
    approachingPartialCounterexample ≤ approachingAlpha ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        singleProj (prefixInterval 0 2 τ) approachingPartialCounterexample ≠
          approachingPartialCounterexample := by
  refine ⟨?_, fun τ hτ ↦ approaching_singleProj_partialCounterexample_ne hτ.2⟩
  rw [multifunction_le_iff]
  intro v u hu
  obtain ⟨rfl, rfl⟩ := approaching_mem_partialCounterexample.mp hu
  exact approachingCtrl_mem_alpha_iff.mpr le_rfl

/-- For $\tau \in (1, 2]$, injectivity of control restrictions on $[0, \tau]$ reduces the
single-set projection $\langle \beta \rangle_{[0, \tau]}(v)$ to the intersection
$\bigcap_{v' \in \mathbf{V}(v \mid [0, \tau])} \beta(v')$. -/
theorem approaching_singleProj_apply_of_mem_Ioc {τ : ℝ} (hτ : τ ∈ Set.Ioc (1 : ℝ) 2)
    (β : ↥approachingDisturbanceSet → Set ↥approachingControlSet)
    (v : ↥approachingDisturbanceSet) :
    singleProj (prefixInterval 0 2 τ) β v =
      ⋂ v' ∈ disturbanceGerm (prefixInterval 0 2 τ) v, β v' := by
  ext u
  simp only [mem_singleProj, Set.mem_iInter]
  constructor
  · rintro ⟨_, hall⟩ v' hv'
    obtain ⟨u', hu', heq⟩ := mem_restrictFunctions.mp (hall v' hv')
    exact approaching_domRestrict_ctrl_injective hτ heq ▸ hu'
  · intro hall
    refine ⟨hall v (self_mem_disturbanceGerm _ v), fun v' hv' ↦ ?_⟩
    exact restrict_mem_restrictFunctions (hall v' hv')

private lemma approaching_mem_Ioc_one_two_of_bin (i : ℕ+) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    τ ∈ Set.Ioc (1 : ℝ) 2 := by
  have hpos : 0 < 1 / ((i : ℝ) + 1) := by positivity
  exact ⟨by linarith [hτ.1], hτ.2.trans (by linarith [approaching_inv_le_one i])⟩

private lemma approaching_singleProj_of_antitone_mem_Ioc
    {β : ↥approachingDisturbanceSet → Set ↥approachingControlSet}
    (hant : ∀ ⦃j₁ j₂ : ℕ+⦄, j₁ ≤ j₂ → β (approachingDist j₂) ⊆ β (approachingDist j₁))
    (i j : ℕ+) {τ : ℝ} (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    singleProj (prefixInterval 0 2 τ) β (approachingDist j) =
      if j ≤ i then β (approachingDist i) else β (approachingDist j) := by
  rw [approaching_singleProj_apply_of_mem_Ioc (approaching_mem_Ioc_one_two_of_bin i hτ),
    approaching_disturbanceGerm_of_mem_Ioc i j hτ]
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte]
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hall
      exact hall (approachingDist i) ⟨i, le_rfl, rfl⟩
    · rintro hu _ ⟨k, hki, rfl⟩
      exact hant hki hu
  · simp only [hji, ↓reduceIte]
    ext u
    simp only [Set.mem_iInter, Set.mem_singleton_iff, forall_eq]

/-- Explicit single-step projection formula on $(1 + 1/(i+1), 1 + 1/i]$:
$\langle \alpha \rangle_{[0, \tau]}(v_j) = \alpha(v_i)$ for $j \le i$, and $\alpha(v_j)$ for
$j > i$. -/
theorem approaching_singleProj_alpha_of_mem_Ioc (i j : ℕ+) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    singleProj (prefixInterval 0 2 τ) approachingAlpha (approachingDist j) =
      if j ≤ i then approachingAlpha (approachingDist i)
      else approachingAlpha (approachingDist j) :=
  approaching_singleProj_of_antitone_mem_Ioc (fun _ _ h ↦ approachingAlpha_anti h) i j hτ

/-- Compact `max`-index form $\langle \alpha \rangle_{[0, \tau]}(v_j) = \alpha(v_{\max(i, j)})$
for $\tau \in (1 + 1/(i+1), 1 + 1/i]$. -/
theorem approaching_singleProj_alpha_eq_max (i j : ℕ+) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    singleProj (prefixInterval 0 2 τ) approachingAlpha (approachingDist j) =
      approachingAlpha (approachingDist (max i j)) := by
  rw [approaching_singleProj_alpha_of_mem_Ioc i j hτ]
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte, max_eq_left hji]
  · simp only [hji, ↓reduceIte, max_eq_right (le_of_not_ge hji)]

private lemma approaching_prefixInterval_eq_univ_of_two_le {τ : ℝ} (hτ : 2 ≤ τ) :
    prefixInterval 0 2 τ = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ mem_prefixInterval.mpr (t.2.2.trans hτ)

/-- For every $\tau \in \mathbb{R}$ (and in particular every $\tau \in [0, 2]$), the single-step
projection $\langle \alpha \rangle_{[0, \tau]}$ has full effective domain $\mathbf{V}$. -/
theorem approaching_effectiveDom_singleProj_alpha (τ : ℝ) :
    effectiveDom (singleProj (prefixInterval 0 2 τ) approachingAlpha) = Set.univ := by
  rcases le_or_gt τ 1 with hle1 | hgt1
  · rw [approaching_singleProj_alpha_of_le_one hle1, approaching_effectiveDom_alpha]
  · rcases le_or_gt τ 2 with hle2 | hgt2
    · obtain ⟨i, hi⟩ := approaching_exists_bin_of_mem_Ioc ⟨hgt1, hle2⟩
      rw [effectiveDom_eq_univ_iff]
      intro v
      obtain ⟨j, rfl⟩ := approachingDist_surjective v
      rw [approaching_singleProj_alpha_eq_max i j hi]
      exact ⟨approachingCtrl (max i j), approachingCtrl_mem_alpha_iff.mpr le_rfl⟩
    · rw [approaching_prefixInterval_eq_univ_of_two_le (le_of_lt hgt2), singleProj_univ,
        approaching_effectiveDom_alpha]

private lemma approaching_singleProj_alpha_anti (ξ : ℝ) {j₁ j₂ : ℕ+} (h : j₁ ≤ j₂) :
    singleProj (prefixInterval 0 2 ξ) approachingAlpha (approachingDist j₂) ⊆
      singleProj (prefixInterval 0 2 ξ) approachingAlpha (approachingDist j₁) := by
  rcases le_or_gt ξ 1 with hle1 | hgt1
  · rw [approaching_singleProj_alpha_of_le_one hle1]
    exact approachingAlpha_anti h
  · rcases le_or_gt ξ 2 with hle2 | hgt2
    · obtain ⟨m, hm⟩ := approaching_exists_bin_of_mem_Ioc ⟨hgt1, hle2⟩
      rw [approaching_singleProj_alpha_eq_max m j₂ hm, approaching_singleProj_alpha_eq_max m j₁ hm]
      exact approachingAlpha_anti (max_le_max_left m h)
    · rw [approaching_prefixInterval_eq_univ_of_two_le (le_of_lt hgt2), singleProj_univ]
      exact approachingAlpha_anti h

/-- Iterated single-step formula for $\beta = \langle \alpha \rangle_{[0, \xi]}$ and
$\tau \in (1 + 1/(i+1), 1 + 1/i]$: $\langle \beta \rangle_{[0, \tau]}(v_j) = \beta(v_i)$ when
$j \le i$ and $\beta(v_j)$ when $j > i$. -/
theorem approaching_singleProj_singleProj_alpha_of_mem_Ioc (ξ : ℝ) (i j : ℕ+) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (1 + 1 / ((i : ℝ) + 1)) (1 + 1 / (i : ℝ))) :
    singleProj (prefixInterval 0 2 τ)
        (singleProj (prefixInterval 0 2 ξ) approachingAlpha) (approachingDist j) =
      if j ≤ i then singleProj (prefixInterval 0 2 ξ) approachingAlpha (approachingDist i)
      else singleProj (prefixInterval 0 2 ξ) approachingAlpha (approachingDist j) :=
  approaching_singleProj_of_antitone_mem_Ioc
    (fun _ _ h ↦ approaching_singleProj_alpha_anti ξ h) i j hτ

/-- Absorption law $\langle \langle \alpha \rangle_{[0, \xi]} \rangle_{[0, \tau]} =
\langle \alpha \rangle_{[0, \tau]}$ for instants $1 < \tau \le \xi \le 2$: once $\tau > 1$, the
earlier projection at $[0, \tau]$ absorbs any finer projection at $[0, \xi]$. -/
theorem approaching_singleProj_singleProj_alpha_absorb {τ ξ : ℝ} (hτ : 1 < τ) (hτξ : τ ≤ ξ)
    (hξ : ξ ≤ 2) :
    singleProj (prefixInterval 0 2 τ) (singleProj (prefixInterval 0 2 ξ) approachingAlpha) =
      singleProj (prefixInterval 0 2 τ) approachingAlpha := by
  obtain ⟨i, hi⟩ := approaching_exists_bin_of_mem_Ioc ⟨hτ, hτξ.trans hξ⟩
  obtain ⟨m, hm⟩ := approaching_exists_bin_of_mem_Ioc ⟨hτ.trans_le hτξ, hξ⟩
  have hmi : m ≤ i := by
    have hlt_inv : 1 / ((i : ℝ) + 1) < 1 / (m : ℝ) := by linarith [hi.1, hm.2]
    have hlt_cast : (m : ℝ) < (i : ℝ) + 1 :=
      (one_div_lt_one_div (by positivity) (approaching_pnat_cast_pos m)).mp hlt_inv
    have hlt_nat : (m : ℕ) < (i : ℕ) + 1 := by exact_mod_cast hlt_cast
    exact Nat.le_of_lt_succ hlt_nat
  ext v u
  obtain ⟨j, rfl⟩ := approachingDist_surjective v
  rw [approaching_singleProj_singleProj_alpha_of_mem_Ioc ξ i j hi,
    approaching_singleProj_alpha_eq_max i j hi]
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte]
    rw [approaching_singleProj_alpha_eq_max m i hm, max_eq_right hmi, max_eq_left hji]
  · have hij : i ≤ j := le_of_not_ge hji
    simp only [hji, ↓reduceIte]
    rw [approaching_singleProj_alpha_eq_max m j hm, max_eq_right (hmi.trans hij),
      max_eq_right hij]

end SingleStepProjections

/-! ### 4. Partition collapse, step-by-step feasibility, and absence of classical multiselectors -/

section PartitionAndClassical

/-- Finite subset $\Delta \cap (1, 2]$ of partition instants of $\Delta$ strictly greater than
$1$. -/
noncomputable def approachingPtsAfterOne (Δ : TimePartition 0 2) : Finset ℝ := by
  classical exact Δ.ptsFinset.filter (fun τ ↦ 1 < τ)

/-- Definitional unfolding of `approachingPtsAfterOne`. -/
theorem approachingPtsAfterOne_def (Δ : TimePartition 0 2) :
    approachingPtsAfterOne Δ =
      @Finset.filter ℝ (fun τ ↦ 1 < τ) (fun τ ↦ Classical.propDecidable (1 < τ)) Δ.ptsFinset := by
  rfl

@[simp, grind =]
theorem approaching_mem_ptsAfterOne {Δ : TimePartition 0 2} {τ : ℝ} :
    τ ∈ approachingPtsAfterOne Δ ↔ τ ∈ Δ.ptsFinset ∧ 1 < τ := by
  classical simp only [approachingPtsAfterOne_def, Finset.mem_filter]

/-- For every partition $\Delta$ of $[0, 2]$, the terminal endpoint $2$ belongs to
$\Delta \cap (1, 2]$, so `approachingPtsAfterOne Δ` is nonempty. -/
theorem approachingPtsAfterOne_nonempty (Δ : TimePartition 0 2) :
    (approachingPtsAfterOne Δ).Nonempty :=
  ⟨2, approaching_mem_ptsAfterOne.mpr ⟨Δ.ϑ_mem_ptsFinset, one_lt_two⟩⟩

/-- Minimum partition instant $\min(\Delta \cap (1, 2])$ strictly exceeding $1$. -/
noncomputable def approachingMinAfterOne (Δ : TimePartition 0 2) : ℝ :=
  (approachingPtsAfterOne Δ).min' (approachingPtsAfterOne_nonempty Δ)

/-- Definitional unfolding of `approachingMinAfterOne`. -/
theorem approachingMinAfterOne_def (Δ : TimePartition 0 2) :
    approachingMinAfterOne Δ =
      (approachingPtsAfterOne Δ).min' (approachingPtsAfterOne_nonempty Δ) := by rfl

/-- `approachingMinAfterOne Δ` is a partition instant of $\Delta$. -/
theorem approachingMinAfterOne_mem_ptsFinset (Δ : TimePartition 0 2) :
    approachingMinAfterOne Δ ∈ Δ.ptsFinset :=
  (approaching_mem_ptsAfterOne.mp
    (Finset.min'_mem (approachingPtsAfterOne Δ) (approachingPtsAfterOne_nonempty Δ))).1

/-- Strict lower bound $1 < \min(\Delta \cap (1, 2])$. -/
theorem approaching_one_lt_minAfterOne (Δ : TimePartition 0 2) :
    1 < approachingMinAfterOne Δ :=
  (approaching_mem_ptsAfterOne.mp
    (Finset.min'_mem (approachingPtsAfterOne Δ) (approachingPtsAfterOne_nonempty Δ))).2

/-- Upper bound $\min(\Delta \cap (1, 2]) \le 2$. -/
theorem approachingMinAfterOne_le_two (Δ : TimePartition 0 2) :
    approachingMinAfterOne Δ ≤ 2 :=
  (Δ.ptsFinset_subset_Icc (approachingMinAfterOne_mem_ptsFinset Δ)).2

/-- Inclusion $\min(\Delta \cap (1, 2]) \in (1, 2]$. -/
theorem approachingMinAfterOne_mem_Ioc (Δ : TimePartition 0 2) :
    approachingMinAfterOne Δ ∈ Set.Ioc (1 : ℝ) 2 :=
  ⟨approaching_one_lt_minAfterOne Δ, approachingMinAfterOne_le_two Δ⟩

/-- Minimality of `approachingMinAfterOne Δ` among partition instants $\tau \in \Delta$ with
$1 < \tau$. -/
theorem approachingMinAfterOne_le (Δ : TimePartition 0 2) {τ : ℝ} (hΔ : τ ∈ Δ.ptsFinset)
    (hτ : 1 < τ) :
    approachingMinAfterOne Δ ≤ τ :=
  Finset.min'_le (approachingPtsAfterOne Δ) τ (approaching_mem_ptsAfterOne.mpr ⟨hΔ, hτ⟩)

/-- The prefix interval $[0, \min(\Delta \cap (1, 2])]$ belongs to the discrete filtration
$\mathcal{H}_\Delta$. -/
theorem approaching_prefixInterval_minAfterOne_mem_filtration (Δ : TimePartition 0 2) :
    prefixInterval 0 2 (approachingMinAfterOne Δ) ∈ Δ.filtration := by
  obtain ⟨k, hk⟩ := Δ.mem_ptsFinset.mp (approachingMinAfterOne_mem_ptsFinset Δ)
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    have hgt := approaching_one_lt_minAfterOne Δ
    rw [← hk, Δ.pts_zero] at hgt
    linarith
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk_ne
  rw [← hk, ← Δ.stepInterval_def]
  exact Δ.stepInterval_mem_filtration i

private lemma approaching_iteratedProj_prefixInterval_eq {L : List ℝ} {m : ℝ}
    (hpair : L.Pairwise (· ≤ ·)) (hle2 : ∀ τ ∈ L, τ ≤ 2) (hm_mem : m ∈ L) (hm_gt : 1 < m)
    (hm_min : ∀ τ ∈ L, 1 < τ → m ≤ τ) :
    iteratedProj (L.map (prefixInterval 0 2)) approachingAlpha =
      singleProj (prefixInterval 0 2 m) approachingAlpha := by
  induction L generalizing m with
  | nil => cases hm_mem
  | cons a L' ih =>
    obtain ⟨haL', hpair'⟩ := List.pairwise_cons.mp hpair
    have hle2' : ∀ τ ∈ L', τ ≤ 2 := fun τ hτ ↦ hle2 τ (List.mem_cons_of_mem a hτ)
    by_cases ha : 1 < a
    · have hm_eq : m = a := by
        apply le_antisymm (hm_min a List.mem_cons_self ha)
        rcases List.mem_cons.mp hm_mem with rfl | hmL'
        · exact le_rfl
        · exact haL' m hmL'
      subst m
      cases L' with
      | nil =>
        simp only [List.map_cons, List.map_nil, iteratedProj_singleton]
      | cons b L'' =>
        have hab : a ≤ b := haL' b List.mem_cons_self
        have hb_gt : 1 < b := ha.trans_le hab
        have hb_min : ∀ τ ∈ b :: L'', 1 < τ → b ≤ τ := by
          intro τ hτ _
          rcases List.mem_cons.mp hτ with rfl | hτL''
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpair').1 τ hτL''
        have hih := ih hpair' hle2' List.mem_cons_self hb_gt hb_min
        simp only [List.map_cons, iteratedProj_cons] at hih ⊢
        rw [hih]
        exact approaching_singleProj_singleProj_alpha_absorb ha hab
          (hle2' b List.mem_cons_self)
    · have ha_le : a ≤ 1 := not_lt.mp ha
      have hmL' : m ∈ L' := by
        rcases List.mem_cons.mp hm_mem with rfl | hmL'
        · exact False.elim (ha hm_gt)
        · exact hmL'
      have hih := ih hpair' hle2' hmL' hm_gt
        (fun τ hτ hgt ↦ hm_min τ (List.mem_cons_of_mem a hτ) hgt)
      simp only [List.map_cons, iteratedProj_cons]
      rw [hih]
      exact approaching_singleProj_eq_self_of_effectiveDom_eq_univ
        (approaching_effectiveDom_singleProj_alpha m) ha_le

/-- Partition collapse identity $\langle \alpha \rangle_{\mathcal{H}_\Delta} =
\langle \alpha \rangle_{[0, \min(\Delta \cap (1, 2])]}$ for every finite partition $\Delta$ of
$[0, 2]$. -/
theorem approaching_familyProj_filtration_eq (Δ : TimePartition 0 2) :
    familyProj Δ.filtration approachingAlpha =
      singleProj (prefixInterval 0 2 (approachingMinAfterOne Δ)) approachingAlpha := by
  rw [Δ.filtration_def, ← iteratedProj_ofFn_eq_familyProj Δ.stepInterval_mono approachingAlpha]
  let L : List ℝ := List.ofFn (fun i : Fin Δ.steps ↦ Δ.pts i.succ)
  have hmap : List.ofFn Δ.stepInterval = L.map (prefixInterval 0 2) := by
    rw [List.map_ofFn]
    exact congr_arg List.ofFn (funext Δ.stepInterval_def)
  rw [hmap]
  have hchain : L.IsChain (· ≤ ·) :=
    List.isChain_ofFn.mpr fun i hi ↦
      Δ.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.mk_le_mk.mpr (Nat.le_succ i)))
  have hpair : L.Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp hchain
  have hle2 : ∀ τ ∈ L, τ ≤ 2 := by
    intro τ hτ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hτ
    exact Δ.pts_le_ϑ i.succ
  obtain ⟨A_idx, hA_idx⟩ := Δ.mem_filtration.mp
    (approaching_prefixInterval_minAfterOne_mem_filtration Δ)
  rw [Δ.stepInterval_def] at hA_idx
  have hpts_eq : Δ.pts A_idx.succ = approachingMinAfterOne Δ :=
    (prefixInterval_eq_iff (Δ.pts_mem_Icc A_idx.succ)
      ⟨by linarith [approaching_one_lt_minAfterOne Δ], approachingMinAfterOne_le_two Δ⟩).mp hA_idx
  have hm_mem : approachingMinAfterOne Δ ∈ L := List.mem_ofFn.mpr ⟨A_idx, hpts_eq⟩
  have hm_min : ∀ τ ∈ L, 1 < τ → approachingMinAfterOne Δ ≤ τ := by
    intro τ hτ hgt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hτ
    exact approachingMinAfterOne_le Δ (Δ.pts_mem_ptsFinset i.succ) hgt
  exact approaching_iteratedProj_prefixInterval_eq hpair hle2 hm_mem
    (approaching_one_lt_minAfterOne Δ) hm_min

/-- For every finite partition $\Delta$ of $[0, 2]$, the family projection
$\langle \alpha \rangle_{\mathcal{H}_\Delta}$ has full effective domain $\mathbf{V}$. -/
theorem approaching_effectiveDom_familyProj_filtration (Δ : TimePartition 0 2) :
    effectiveDom (familyProj Δ.filtration approachingAlpha) = Set.univ := by
  rw [approaching_familyProj_filtration_eq, approaching_effectiveDom_singleProj_alpha]

/-- For every finite partition $\Delta$ of $[0, 2]$, the set
$\mathbf{N}^0_{(\mathcal{H}_\Delta)}[\alpha]$ of nonempty-valued
$\mathcal{H}_\Delta$-non-anticipative multiselectors of $\alpha$ is nonempty. -/
theorem approaching_nonemptyMultiselectors_filtration_nonempty (Δ : TimePartition 0 2) :
    (nonemptyMultiselectors Δ.filtration approachingAlpha).Nonempty :=
  nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj.mpr
    (approaching_effectiveDom_familyProj_filtration Δ)

/-- Universal step-by-step feasibility: conditions $(\alpha, \Delta)$ are feasible for every
finite partition $\Delta$ of $[0, 2]$. -/
theorem approaching_isStepByStepFeasible (Δ : TimePartition 0 2) :
    IsStepByStepFeasible approachingAlpha Δ :=
  (isStepByStepFeasible_iff_nonemptyMultiselectors approachingAlpha Δ).mpr
    (approaching_nonemptyMultiselectors_filtration_nonempty Δ)

/-- Countable subfamily $\mathcal{H} = \{[0, 1 + 1/k] \mid k \in \mathbb{N}_+\} \subseteq
\mathcal{T}$ of prefix subintervals shrinking down to $[0, 1]$. -/
noncomputable def approachingHarmonicFiltration : Set (Set (Set.Icc (0 : ℝ) 2)) :=
  Set.range fun k : ℕ+ ↦ prefixInterval 0 2 (1 + 1 / (k : ℝ))

/-- Definitional unfolding of `approachingHarmonicFiltration`. -/
theorem approachingHarmonicFiltration_def :
    approachingHarmonicFiltration =
      Set.range fun k : ℕ+ ↦ prefixInterval 0 2 (1 + 1 / (k : ℝ)) := by rfl

@[simp, grind =]
theorem approaching_mem_harmonicFiltration {A : Set (Set.Icc (0 : ℝ) 2)} :
    A ∈ approachingHarmonicFiltration ↔
      ∃ k : ℕ+, prefixInterval 0 2 (1 + 1 / (k : ℝ)) = A := Iff.rfl

/-- Inclusion $\mathcal{H} \subseteq \mathcal{T}$ of `approachingHarmonicFiltration` into the
continuous prefix filtration `intervalFiltration 0 2`. -/
theorem approachingHarmonicFiltration_subset_intervalFiltration :
    approachingHarmonicFiltration ⊆ intervalFiltration 0 2 := by
  rintro _ ⟨k, rfl⟩
  exact prefixInterval_mem_intervalFiltration
    ⟨by linarith [approaching_inv_pos k], by linarith [approaching_inv_le_one k]⟩

private lemma approaching_one_add_inv_mem_Ioc (k : ℕ+) :
    1 + 1 / (k : ℝ) ∈ Set.Ioc (1 + 1 / ((k : ℝ) + 1)) (1 + 1 / (k : ℝ)) := by
  refine ⟨?_, le_rfl⟩
  have hlt : 1 / ((k : ℝ) + 1) < 1 / (k : ℝ) :=
    one_div_lt_one_div_of_lt (approaching_pnat_cast_pos k) (lt_add_one (k : ℝ))
  linarith

/-- For every disturbance $v \in \mathbf{V}$, the countable intersection
$\bigcap_{k \in \mathbb{N}_+} \langle \alpha \rangle_{[0, 1 + 1/k]}(v)$ is empty. -/
theorem approaching_iInter_singleProj_harmonic_eq_empty (v : ↥approachingDisturbanceSet) :
    (⋂ k : ℕ+, singleProj (prefixInterval 0 2 (1 + 1 / (k : ℝ))) approachingAlpha v) = ∅ := by
  obtain ⟨j, rfl⟩ := approachingDist_surjective v
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨m, rfl⟩ := approachingCtrl_surjective u
  let k : ℕ+ := ⟨(m : ℕ) + 1, Nat.succ_pos _⟩
  have hmem := Set.mem_iInter.mp hu k
  rw [approaching_singleProj_alpha_eq_max k j (approaching_one_add_inv_mem_Ioc k),
    approachingCtrl_mem_alpha_iff] at hmem
  have hkm : (k : ℕ) ≤ (m : ℕ) := le_trans (le_max_left k j) hmem
  exact Nat.not_succ_le_self (m : ℕ) hkm

/-- The multifunction $\alpha$ admits no nonempty-valued multiselector non-anticipative on the
countable family $\mathcal{H} = \{[0, 1 + 1/k] \mid k \in \mathbb{N}_+\}$. -/
theorem approaching_nonemptyMultiselectors_harmonicFiltration_eq_empty :
    nonemptyMultiselectors approachingHarmonicFiltration approachingAlpha = ∅ := by
  apply nonemptyMultiselectors_eq_empty_of_effectiveDom_biInf_ne_univ
  intro huniv
  obtain ⟨u, hu⟩ := effectiveDom_eq_univ_iff.mp huniv (approachingDist 1)
  have hu' : u ∈ ⋂ k : ℕ+,
      singleProj (prefixInterval 0 2 (1 + 1 / (k : ℝ))) approachingAlpha (approachingDist 1) := by
    rw [Set.mem_iInter]
    intro k
    have hA : prefixInterval 0 2 (1 + 1 / (k : ℝ)) ∈ approachingHarmonicFiltration := ⟨k, rfl⟩
    have hle : (⨅ A ∈ approachingHarmonicFiltration, singleProj A approachingAlpha) ≤
        singleProj (prefixInterval 0 2 (1 + 1 / (k : ℝ))) approachingAlpha :=
      iInf₂_le (prefixInterval 0 2 (1 + 1 / (k : ℝ))) hA
    exact hle (approachingDist 1) hu
  rw [approaching_iInter_singleProj_harmonic_eq_empty] at hu'
  exact hu'

/-- Absence of classical non-anticipative strategies: $\mathbf{N}^0(\alpha) =
\mathbf{N}^0_{(\mathcal{T})}[\alpha] = \varnothing$ on $[0, 2]$. -/
theorem approaching_nonemptyMultiselectors_intervalFiltration_eq_empty :
    nonemptyMultiselectors (intervalFiltration 0 2) approachingAlpha = ∅ :=
  nonemptyMultiselectors_eq_empty_of_subset
    approachingHarmonicFiltration_subset_intervalFiltration
    approaching_nonemptyMultiselectors_harmonicFiltration_eq_empty

/-- The empty-valued multifunction $\bot$ is the unique $\mathcal{T}$-non-anticipative
multiselector of $\alpha$ on $[0, 2]$. -/
theorem approaching_multiselectors_intervalFiltration_eq_singleton_bot :
    multiselectors (intervalFiltration 0 2) approachingAlpha = {⊥} := by
  ext β
  rw [Set.mem_singleton_iff]
  refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ bot_mem_multiselectors _ _⟩
  have hβ_harm : β ∈ multiselectors approachingHarmonicFiltration approachingAlpha :=
    multiselectors_anti_left approachingHarmonicFiltration_subset_intervalFiltration
      approachingAlpha hβ
  have hle_inf := le_biInf_singleProj_of_mem_multiselectors hβ_harm
  ext v u
  simp only [Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  intro hu
  have hu_inter : u ∈ ⋂ k : ℕ+,
      singleProj (prefixInterval 0 2 (1 + 1 / (k : ℝ))) approachingAlpha v := by
    rw [Set.mem_iInter]
    intro k
    have hA : prefixInterval 0 2 (1 + 1 / (k : ℝ)) ∈ approachingHarmonicFiltration := ⟨k, rfl⟩
    have hstep : (⨅ A ∈ approachingHarmonicFiltration, singleProj A approachingAlpha) ≤
        singleProj (prefixInterval 0 2 (1 + 1 / (k : ℝ))) approachingAlpha :=
      iInf₂_le (prefixInterval 0 2 (1 + 1 / (k : ℝ))) hA
    exact hstep v (hle_inf v hu)
  rw [approaching_iInter_singleProj_harmonic_eq_empty v] at hu_inter
  exact hu_inter

/-- The greatest $\mathcal{T}$-non-anticipative multiselector $\langle \alpha \rangle_{\mathcal{T}}$
of $\alpha$ on $[0, 2]$ collapses to $\bot$. -/
theorem approaching_familyProj_intervalFiltration_eq_bot :
    familyProj (intervalFiltration 0 2) approachingAlpha = ⊥ := by
  rw [familyProj_def, approaching_multiselectors_intervalFiltration_eq_singleton_bot,
    sSup_singleton]

end PartitionAndClassical

end Papers.arxiv_2305_00306

end
