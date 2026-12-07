module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v2), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/
public import Papers.arxiv_2305_00306.ProjectionOperator
public import Papers.arxiv_2305_00306.StepByStep

import Mathlib.Tactic.Linarith

/-!
# Finite Counterexamples: Non-Isotonicity and Non-Commutativity of Projections

Concrete finite-carrier examples on the compact real time interval $T = [0, 3]$ with prefix
filtration $\mathcal{T} = \{[0, \tau] \mid \tau \in [0, 3]\}$ demonstrating order-theoretic and
algebraic sharpness properties of the single-set non-anticipative projection operator
$\langle \cdot \rangle_H$, formalizing Sections 5.1 and 5.2 of Dmitrii A. Serkov, *On a
construction of a partially non-anticipative multiselector and its applications to dynamic
optimization problems* (`arXiv:2305.00306v2`):

1. **Non-isotonicity in the observation set**: on a three-disturbance, three-trajectory carrier in
   $\mathbb{R}^{[0, 3]}$, $[0, 1] \subseteq [0, 2]$ holds while neither
   $\langle \beta \rangle_{[0, 1]} \sqsubseteq \langle \beta \rangle_{[0, 2]}$ nor
   $\langle \beta \rangle_{[0, 2]} \sqsubseteq \langle \beta \rangle_{[0, 1]}$ holds, so
   $H \mapsto \langle \beta \rangle_H$ is neither monotone nor antitone on $\mathcal{T}$.
2. **Non-commutativity of single-set projections and ordered chain realization**: on a
   four-disturbance carrier in $\mathbb{R}^{[0, 3]}$ and twelve-trajectory carrier in
   $(\mathbb{R} \times \mathbb{R})^{[0, 3]}$, the compositions
   $\langle \langle \alpha \rangle_{[0, 2]} \rangle_{[0, 1]}$ and
   $\langle \langle \alpha \rangle_{[0, 1]} \rangle_{[0, 2]}$ disagree; the wrong-order composition
   fails $[0, 1]$-non-anticipativity, whereas the decreasing-to-increasing outer-to-inner chain
   composition $\langle \langle \alpha \rangle_{[0, 2]} \rangle_{[0, 1]}$ equals
   $\langle \alpha \rangle_{\{[0, 1], [0, 2]\}}$, is nonempty-valued, and certifies step-by-step
   feasibility of $(\alpha, \Delta)$ for the partition $\Delta = \{0 < 1 < 2 < 3\}$.

## Main declarations

All declarations reside in the `Papers.arxiv_2305_00306` namespace:

- **Section 5.1 — Non-isotonicity of $H \mapsto \langle \beta \rangle_H$**:
  - Disturbances and trajectory carriers: `ex1Disturbance1`, `ex1Disturbance2`, `ex1Disturbance3`,
    `ex1Disturbance1_ne_ex1Disturbance2`, `ex1Disturbance1_ne_ex1Disturbance3`,
    `ex1Disturbance2_ne_ex1Disturbance3`, `ex1Omega`, `ex1Om1`, `ex1Om2`, `ex1Om3`,
    `ex1Omega_cases`, `ex1Om1_ne_ex1Om2`, `ex1Om1_ne_ex1Om3`, `ex1Om2_ne_ex1Om3`,
    `ex1Trajectory1`, `ex1Trajectory2`, `ex1Trajectory3`, `ex1Trajectory1_ne_ex1Trajectory2`,
    `ex1Trajectory1_ne_ex1Trajectory3`, `ex1Trajectory2_ne_ex1Trajectory3`, `ex1Z`, `ex1H1`,
    `ex1H2`, `ex1H3`, `ex1Z_cases`, `ex1H1_ne_ex1H2`, `ex1H1_ne_ex1H3`, `ex1H2_ne_ex1H3`.
  - Multifunction, disturbance germs, and exact projections: `ex1Beta`,
    `ex1_disturbanceGerm_one`, `ex1_disturbanceGerm_two_om1`, `ex1_disturbanceGerm_two_om2`,
    `ex1_disturbanceGerm_two_om3`, `ex1_singleProj_one_om1`, `ex1_singleProj_one_om2`,
    `ex1_singleProj_one_om3`, `ex1_singleProj_two_om1`, `ex1_singleProj_two_om2`,
    `ex1_singleProj_two_om3`.
  - Incomparability and non-isotonicity: `ex1_prefixInterval_one_subset_two`,
    `ex1_not_singleProj_one_le_two`, `ex1_not_singleProj_two_le_one`,
    `ex1_not_monotoneOn_singleProj`, `ex1_not_antitoneOn_singleProj`.
- **Section 5.2 — Non-commutativity of $\langle \cdot \rangle_{H_1}$ and
  $\langle \cdot \rangle_{H_2}$**:
  - Directions, disturbances, trajectories, injectivity, and prefix agreement: `ex2Dir`,
    `ex2Dir_injective`, `ex2DisturbanceRaw`, `ex2TrajectoryRaw`, `ex2Omega`, `ex2Z`, `ex2Om`,
    `exists_ex2Om`, `ex2Om_uncurry_surjective`, `ex2Om_uncurry_injective`, `ex2Om_eq_iff`,
    `ex2Traj`, `exists_ex2Traj`, `ex2Traj_uncurry_surjective`, `ex2Traj_uncurry_injective`,
    `ex2Traj_eq_iff`, `ex2Om_domRestrict_min_eq`, `ex2Traj_domRestrict_min_eq`,
    `ex2Traj_domRestrict_one_eq_iff`, `ex2Traj_domRestrict_two_eq_iff`.
  - Multifunction, disturbance germs, and all 16 projection evaluations: `ex2Alpha`,
    `ex2_disturbanceGerm_one`, `ex2_disturbanceGerm_two_00`, `ex2_disturbanceGerm_two_10`,
    `ex2_disturbanceGerm_two_01`, `ex2_disturbanceGerm_two_11`, `ex2_singleProj_one_om_00`,
    `ex2_singleProj_one_om_01`, `ex2_singleProj_one_om_10`, `ex2_singleProj_one_om_11`,
    `ex2_singleProj_two_om_00`, `ex2_singleProj_two_om_01`, `ex2_singleProj_two_om_10`,
    `ex2_singleProj_two_om_11`, `ex2_singleProj_two_one_om_00`, `ex2_singleProj_two_one_om_01`,
    `ex2_singleProj_two_one_om_10`, `ex2_singleProj_two_one_om_11`,
    `ex2_singleProj_one_two_om_00`, `ex2_singleProj_one_two_om_01`,
    `ex2_singleProj_one_two_om_10`, `ex2_singleProj_one_two_om_11`.
  - Non-commutativity, multiselector realization, and step-by-step feasibility:
    `ex2_singleProj_one_two_ne_two_one`, `ex2_not_commute_singleProj`,
    `ex2_singleProj_one_two_eq_familyProj`, `ex2_singleProj_one_two_mem_nonemptyMultiselectors`,
    `ex2_not_isSingleNonAnticipative_one_singleProj_two_one`, `ex2Partition`,
    `ex2Partition_stepInterval_zero`, `ex2Partition_stepInterval_one`,
    `ex2Partition_stepInterval_two`, `ex2Partition_filtration`,
    `ex2_familyProj_partition_filtration`,
    `ex2_singleProj_one_two_mem_nonemptyMultiselectors_partition`, `ex2_isStepByStepFeasible`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v2`) and
companion figure files `pic1.tex` and `pic2.tex`:

- Section 5.1, Example 1 (`\label{ex1}`, lines 1142–1183):
  - Carriers $\Omega = \{\omega_1, \omega_2, \omega_3\}$ and $Z = \{h_1, h_2, h_3\}$ on $[0, 3]$
    (`pic1.tex`): `ex1Disturbance1`, `ex1Disturbance2`, `ex1Disturbance3`, `ex1Omega`, `ex1Om1`,
    `ex1Om2`, `ex1Om3`, `ex1Trajectory1`, `ex1Trajectory2`, `ex1Trajectory3`, `ex1Z`, `ex1H1`,
    `ex1H2`, `ex1H3`.
  - Multifunction $\beta$ (lines 1158–1163): `ex1Beta`, `ex1Beta_om1`, `ex1Beta_om2`, `ex1Beta_om3`.
  - Projections $\langle \beta \rangle_{[0, 1]}$ and $\langle \beta \rangle_{[0, 2]}$
    (lines 1167–1179): `ex1_singleProj_one_om1`, `ex1_singleProj_one_om2`,
    `ex1_singleProj_one_om3`, `ex1_singleProj_two_om1`, `ex1_singleProj_two_om2`,
    `ex1_singleProj_two_om3`.
  - Incomparability and failure of isotonicity of $H \mapsto \langle \beta \rangle_H$
    (lines 1181–1182): `ex1_prefixInterval_one_subset_two`, `ex1_not_singleProj_one_le_two`,
    `ex1_not_singleProj_two_le_one`, `ex1_not_monotoneOn_singleProj`,
    `ex1_not_antitoneOn_singleProj`.
- Section 5.2, Example 2 (`\label{ex2}`, lines 1186–1255):
  - Directions $a_1, a_2, a_3, a_4$, disturbances $\omega_{ij}$, trajectories $h_{ij}$, and
    carriers $\Omega, Z$ (lines 1200–1206, `pic2.tex`): `ex2Dir`, `ex2DisturbanceRaw`,
    `ex2TrajectoryRaw`, `ex2Omega`, `ex2Z`, `ex2Om`, `ex2Traj`.
  - Pairwise distinctness in $\Omega$ and $Z$ (line 1208) and prefix restriction agreement on
    $[0, \min\{l, j\}]$ when $k = i$ (line 1211): `ex2Om_uncurry_injective`,
    `ex2Traj_uncurry_injective`, `ex2Om_domRestrict_min_eq`, `ex2Traj_domRestrict_min_eq`.
  - Multifunction $\alpha$ (lines 1215–1218): `ex2Alpha`, `ex2Alpha_om_00`, `ex2Alpha_om_10`,
    `ex2Alpha_om_01`, `ex2Alpha_om_11`.
  - Disturbance germs on $H_1 = [0, 1]$ (line 1221) and $H_2 = [0, 2]$ (line 1230):
    `ex2_disturbanceGerm_one`, `ex2_disturbanceGerm_two_00`, `ex2_disturbanceGerm_two_10`,
    `ex2_disturbanceGerm_two_01`, `ex2_disturbanceGerm_two_11`.
  - All 16 projection set evaluations for $\langle \alpha \rangle_{H_1}$,
    $\langle \alpha \rangle_{H_2}$, $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}$, and
    $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$ (lines 1224–1250):
    `ex2_singleProj_one_om_00`..`ex2_singleProj_one_two_om_11`.
  - Non-commutativity (line 1252), $\{H_1, H_2\}$-non-anticipative multiselector realization
    (line 1254), and step-by-step feasibility on $\Delta = \{0 < 1 < 2 < 3\}$ (lines 1131–1133,
    1254): `ex2_singleProj_one_two_ne_two_one`, `ex2_not_commute_singleProj`,
    `ex2_not_isSingleNonAnticipative_one_singleProj_two_one`,
    `ex2_singleProj_one_two_eq_familyProj`, `ex2_singleProj_one_two_mem_nonemptyMultiselectors`,
    `ex2Partition`, `ex2_familyProj_partition_filtration`, `ex2_isStepByStepFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### Shared test instants in $[0, 3]$ -/

private def exPt0 : Set.Icc (0 : ℝ) 3 := ⟨0, by norm_num, by norm_num⟩
private def exPt1 : Set.Icc (0 : ℝ) 3 := ⟨1, by norm_num, by norm_num⟩
private def exPt2 : Set.Icc (0 : ℝ) 3 := ⟨2, by norm_num, by norm_num⟩
private def exPt3 : Set.Icc (0 : ℝ) 3 := ⟨3, by norm_num, by norm_num⟩

private lemma exPt0_mem_one : exPt0 ∈ prefixInterval 0 3 1 := by
  rw [mem_prefixInterval]; change (0 : ℝ) ≤ 1; norm_num

private lemma exPt1_mem_one : exPt1 ∈ prefixInterval 0 3 1 := by
  rw [mem_prefixInterval]; change (1 : ℝ) ≤ 1; norm_num

private lemma exPt2_mem_two : exPt2 ∈ prefixInterval 0 3 2 := by
  rw [mem_prefixInterval]; change (2 : ℝ) ≤ 2; norm_num

/-! ### 1. Non-isotonicity of $H \mapsto \langle \beta \rangle_H$ -/

section Example1

/-- First disturbance $\omega_1(t) = \max\{0, t - 1\}$ on $[0, 3]$. -/
noncomputable def ex1Disturbance1 (t : Set.Icc (0 : ℝ) 3) : ℝ := max 0 (t.1 - 1)

/-- Definitional unfolding of `ex1Disturbance1`. -/
theorem ex1Disturbance1_def :
    ex1Disturbance1 = fun t : Set.Icc (0 : ℝ) 3 ↦ max 0 (t.1 - 1) := by
  unfold ex1Disturbance1; rfl

@[simp, grind =]
theorem ex1Disturbance1_apply (t : Set.Icc (0 : ℝ) 3) :
    ex1Disturbance1 t = max 0 (t.1 - 1) := by
  unfold ex1Disturbance1; rfl

/-- Second disturbance $\omega_2(t) = 0$ on $[0, 3]$. -/
def ex1Disturbance2 (_ : Set.Icc (0 : ℝ) 3) : ℝ := 0

/-- Definitional unfolding of `ex1Disturbance2`. -/
theorem ex1Disturbance2_def : ex1Disturbance2 = fun _ : Set.Icc (0 : ℝ) 3 ↦ (0 : ℝ) := by
  unfold ex1Disturbance2; rfl

@[simp, grind =]
theorem ex1Disturbance2_apply (t : Set.Icc (0 : ℝ) 3) : ex1Disturbance2 t = 0 := by
  unfold ex1Disturbance2; rfl

/-- Third disturbance $\omega_3(t) = -\max\{0, t - 2\}$ on $[0, 3]$. -/
noncomputable def ex1Disturbance3 (t : Set.Icc (0 : ℝ) 3) : ℝ := -max 0 (t.1 - 2)

/-- Definitional unfolding of `ex1Disturbance3`. -/
theorem ex1Disturbance3_def :
    ex1Disturbance3 = fun t : Set.Icc (0 : ℝ) 3 ↦ -max 0 (t.1 - 2) := by
  unfold ex1Disturbance3; rfl

@[simp, grind =]
theorem ex1Disturbance3_apply (t : Set.Icc (0 : ℝ) 3) :
    ex1Disturbance3 t = -max 0 (t.1 - 2) := by
  unfold ex1Disturbance3; rfl

/-- Distinctness $\omega_1 \neq \omega_2$ of the first two disturbances on $[0, 3]$. -/
theorem ex1Disturbance1_ne_ex1Disturbance2 : ex1Disturbance1 ≠ ex1Disturbance2 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Distinctness $\omega_1 \neq \omega_3$ of the first and third disturbances on $[0, 3]$. -/
theorem ex1Disturbance1_ne_ex1Disturbance3 : ex1Disturbance1 ≠ ex1Disturbance3 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Distinctness $\omega_2 \neq \omega_3$ of the second and third disturbances on $[0, 3]$. -/
theorem ex1Disturbance2_ne_ex1Disturbance3 : ex1Disturbance2 ≠ ex1Disturbance3 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Three-element admissible disturbance set $\Omega = \{\omega_1, \omega_2, \omega_3\}$ on
$[0, 3]$. -/
noncomputable def ex1Omega : Set (Set.Icc (0 : ℝ) 3 → ℝ) :=
  {ex1Disturbance1, ex1Disturbance2, ex1Disturbance3}

/-- Definitional unfolding of `ex1Omega`. -/
theorem ex1Omega_def :
    ex1Omega = {ex1Disturbance1, ex1Disturbance2, ex1Disturbance3} := by
  unfold ex1Omega; rfl

@[simp, grind =]
theorem mem_ex1Omega {ω : Set.Icc (0 : ℝ) 3 → ℝ} :
    ω ∈ ex1Omega ↔ ω = ex1Disturbance1 ∨ ω = ex1Disturbance2 ∨ ω = ex1Disturbance3 := Iff.rfl

/-- First bundled disturbance $\omega_1 \in \Omega$. -/
noncomputable def ex1Om1 : ↥ex1Omega := ⟨ex1Disturbance1, Or.inl rfl⟩

/-- Definitional unfolding of `ex1Om1`. -/
theorem ex1Om1_def : ex1Om1 = ⟨ex1Disturbance1, mem_ex1Omega.mpr (Or.inl rfl)⟩ := by
  unfold ex1Om1; rfl

@[simp, grind =]
theorem ex1Om1_coe : (ex1Om1 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Disturbance1 := by
  unfold ex1Om1; rfl

/-- Second bundled disturbance $\omega_2 \in \Omega$. -/
def ex1Om2 : ↥ex1Omega := ⟨ex1Disturbance2, Or.inr (Or.inl rfl)⟩

/-- Definitional unfolding of `ex1Om2`. -/
theorem ex1Om2_def : ex1Om2 = ⟨ex1Disturbance2, mem_ex1Omega.mpr (Or.inr (Or.inl rfl))⟩ := by
  unfold ex1Om2; rfl

@[simp, grind =]
theorem ex1Om2_coe : (ex1Om2 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Disturbance2 := by
  unfold ex1Om2; rfl

/-- Third bundled disturbance $\omega_3 \in \Omega$. -/
noncomputable def ex1Om3 : ↥ex1Omega := ⟨ex1Disturbance3, Or.inr (Or.inr rfl)⟩

/-- Definitional unfolding of `ex1Om3`. -/
theorem ex1Om3_def : ex1Om3 = ⟨ex1Disturbance3, mem_ex1Omega.mpr (Or.inr (Or.inr rfl))⟩ := by
  unfold ex1Om3; rfl

@[simp, grind =]
theorem ex1Om3_coe : (ex1Om3 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Disturbance3 := by
  unfold ex1Om3; rfl

/-- Exhaustive three-case decomposition of elements of `ex1Omega`. -/
theorem ex1Omega_cases (ω : ↥ex1Omega) : ω = ex1Om1 ∨ ω = ex1Om2 ∨ ω = ex1Om3 := by
  rcases ω with ⟨ω, rfl | rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Distinctness $\omega_1 \neq \omega_2$ in `ex1Omega`. -/
theorem ex1Om1_ne_ex1Om2 : ex1Om1 ≠ ex1Om2 :=
  fun h ↦ ex1Disturbance1_ne_ex1Disturbance2 (congrArg Subtype.val h)

/-- Distinctness $\omega_1 \neq \omega_3$ in `ex1Omega`. -/
theorem ex1Om1_ne_ex1Om3 : ex1Om1 ≠ ex1Om3 :=
  fun h ↦ ex1Disturbance1_ne_ex1Disturbance3 (congrArg Subtype.val h)

/-- Distinctness $\omega_2 \neq \omega_3$ in `ex1Omega`. -/
theorem ex1Om2_ne_ex1Om3 : ex1Om2 ≠ ex1Om3 :=
  fun h ↦ ex1Disturbance2_ne_ex1Disturbance3 (congrArg Subtype.val h)

/-- First trajectory $h_1(t) = 0$ on $[0, 3]$. -/
def ex1Trajectory1 (_ : Set.Icc (0 : ℝ) 3) : ℝ := 0

/-- Definitional unfolding of `ex1Trajectory1`. -/
theorem ex1Trajectory1_def : ex1Trajectory1 = fun _ : Set.Icc (0 : ℝ) 3 ↦ (0 : ℝ) := by
  unfold ex1Trajectory1; rfl

@[simp, grind =]
theorem ex1Trajectory1_apply (t : Set.Icc (0 : ℝ) 3) : ex1Trajectory1 t = 0 := by
  unfold ex1Trajectory1; rfl

/-- Second trajectory $h_2(t) = \max\{0, t - 1\}$ on $[0, 3]$. -/
noncomputable def ex1Trajectory2 (t : Set.Icc (0 : ℝ) 3) : ℝ := max 0 (t.1 - 1)

/-- Definitional unfolding of `ex1Trajectory2`. -/
theorem ex1Trajectory2_def :
    ex1Trajectory2 = fun t : Set.Icc (0 : ℝ) 3 ↦ max 0 (t.1 - 1) := by
  unfold ex1Trajectory2; rfl

@[simp, grind =]
theorem ex1Trajectory2_apply (t : Set.Icc (0 : ℝ) 3) :
    ex1Trajectory2 t = max 0 (t.1 - 1) := by
  unfold ex1Trajectory2; rfl

/-- Third trajectory $h_3(t) = -1$ on $[0, 3]$. -/
def ex1Trajectory3 (_ : Set.Icc (0 : ℝ) 3) : ℝ := -1

/-- Definitional unfolding of `ex1Trajectory3`. -/
theorem ex1Trajectory3_def : ex1Trajectory3 = fun _ : Set.Icc (0 : ℝ) 3 ↦ (-1 : ℝ) := by
  unfold ex1Trajectory3; rfl

@[simp, grind =]
theorem ex1Trajectory3_apply (t : Set.Icc (0 : ℝ) 3) : ex1Trajectory3 t = -1 := by
  unfold ex1Trajectory3; rfl

/-- Distinctness $h_1 \neq h_2$ of the first two trajectories on $[0, 3]$. -/
theorem ex1Trajectory1_ne_ex1Trajectory2 : ex1Trajectory1 ≠ ex1Trajectory2 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Distinctness $h_1 \neq h_3$ of the first and third trajectories on $[0, 3]$. -/
theorem ex1Trajectory1_ne_ex1Trajectory3 : ex1Trajectory1 ≠ ex1Trajectory3 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Distinctness $h_2 \neq h_3$ of the second and third trajectories on $[0, 3]$. -/
theorem ex1Trajectory2_ne_ex1Trajectory3 : ex1Trajectory2 ≠ ex1Trajectory3 := by
  intro h
  have h3 := congr_fun h exPt3
  norm_num [exPt3] at h3

/-- Three-element trajectory set $Z = \{h_1, h_2, h_3\}$ on $[0, 3]$. -/
noncomputable def ex1Z : Set (Set.Icc (0 : ℝ) 3 → ℝ) :=
  {ex1Trajectory1, ex1Trajectory2, ex1Trajectory3}

/-- Definitional unfolding of `ex1Z`. -/
theorem ex1Z_def : ex1Z = {ex1Trajectory1, ex1Trajectory2, ex1Trajectory3} := by
  unfold ex1Z; rfl

@[simp, grind =]
theorem mem_ex1Z {h : Set.Icc (0 : ℝ) 3 → ℝ} :
    h ∈ ex1Z ↔ h = ex1Trajectory1 ∨ h = ex1Trajectory2 ∨ h = ex1Trajectory3 := Iff.rfl

/-- First bundled trajectory $h_1 \in Z$. -/
def ex1H1 : ↥ex1Z := ⟨ex1Trajectory1, Or.inl rfl⟩

/-- Definitional unfolding of `ex1H1`. -/
theorem ex1H1_def : ex1H1 = ⟨ex1Trajectory1, mem_ex1Z.mpr (Or.inl rfl)⟩ := by
  unfold ex1H1; rfl

@[simp, grind =]
theorem ex1H1_coe : (ex1H1 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Trajectory1 := by
  unfold ex1H1; rfl

/-- Second bundled trajectory $h_2 \in Z$. -/
noncomputable def ex1H2 : ↥ex1Z := ⟨ex1Trajectory2, Or.inr (Or.inl rfl)⟩

/-- Definitional unfolding of `ex1H2`. -/
theorem ex1H2_def : ex1H2 = ⟨ex1Trajectory2, mem_ex1Z.mpr (Or.inr (Or.inl rfl))⟩ := by
  unfold ex1H2; rfl

@[simp, grind =]
theorem ex1H2_coe : (ex1H2 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Trajectory2 := by
  unfold ex1H2; rfl

/-- Third bundled trajectory $h_3 \in Z$. -/
def ex1H3 : ↥ex1Z := ⟨ex1Trajectory3, Or.inr (Or.inr rfl)⟩

/-- Definitional unfolding of `ex1H3`. -/
theorem ex1H3_def : ex1H3 = ⟨ex1Trajectory3, mem_ex1Z.mpr (Or.inr (Or.inr rfl))⟩ := by
  unfold ex1H3; rfl

@[simp, grind =]
theorem ex1H3_coe : (ex1H3 : Set.Icc (0 : ℝ) 3 → ℝ) = ex1Trajectory3 := by
  unfold ex1H3; rfl

/-- Exhaustive three-case decomposition of elements of `ex1Z`. -/
theorem ex1Z_cases (h : ↥ex1Z) : h = ex1H1 ∨ h = ex1H2 ∨ h = ex1H3 := by
  rcases h with ⟨h, rfl | rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Distinctness $h_1 \neq h_2$ in `ex1Z`. -/
theorem ex1H1_ne_ex1H2 : ex1H1 ≠ ex1H2 :=
  fun h ↦ ex1Trajectory1_ne_ex1Trajectory2 (congrArg Subtype.val h)

/-- Distinctness $h_1 \neq h_3$ in `ex1Z`. -/
theorem ex1H1_ne_ex1H3 : ex1H1 ≠ ex1H3 :=
  fun h ↦ ex1Trajectory1_ne_ex1Trajectory3 (congrArg Subtype.val h)

/-- Distinctness $h_2 \neq h_3$ in `ex1Z`. -/
theorem ex1H2_ne_ex1H3 : ex1H2 ≠ ex1H3 :=
  fun h ↦ ex1Trajectory2_ne_ex1Trajectory3 (congrArg Subtype.val h)

/-- Multifunction $\beta : \Omega \to \mathcal{P}(Z)$ sending $\omega_1 \mapsto \{h_1, h_2\}$,
$\omega_2 \mapsto \{h_1, h_2, h_3\}$, and $\omega_3 \mapsto \{h_2, h_3\}$. -/
def ex1Beta (ω : ↥ex1Omega) : Set ↥ex1Z :=
  {h | (ω = ex1Om1 ∧ h ∈ ({ex1H1, ex1H2} : Set ↥ex1Z)) ∨
    (ω = ex1Om2 ∧ h ∈ ({ex1H1, ex1H2, ex1H3} : Set ↥ex1Z)) ∨
    (ω = ex1Om3 ∧ h ∈ ({ex1H2, ex1H3} : Set ↥ex1Z))}

/-- Definitional unfolding of `ex1Beta`. -/
theorem ex1Beta_def (ω : ↥ex1Omega) :
    ex1Beta ω =
      {h | (ω = ex1Om1 ∧ h ∈ ({ex1H1, ex1H2} : Set ↥ex1Z)) ∨
        (ω = ex1Om2 ∧ h ∈ ({ex1H1, ex1H2, ex1H3} : Set ↥ex1Z)) ∨
        (ω = ex1Om3 ∧ h ∈ ({ex1H2, ex1H3} : Set ↥ex1Z))} := by
  unfold ex1Beta; rfl

@[simp, grind =]
theorem ex1Beta_om1 : ex1Beta ex1Om1 = {ex1H1, ex1H2} := by
  ext h
  simp only [ex1Beta_def, Set.mem_ofPred_eq, true_and, ex1Om1_ne_ex1Om2, ex1Om1_ne_ex1Om3,
    false_and, or_false]

@[simp, grind =]
theorem ex1Beta_om2 : ex1Beta ex1Om2 = {ex1H1, ex1H2, ex1H3} := by
  ext h
  simp only [ex1Beta_def, Set.mem_ofPred_eq, ex1Om1_ne_ex1Om2.symm, ex1Om2_ne_ex1Om3, false_and,
    true_and, false_or, or_false]

@[simp, grind =]
theorem ex1Beta_om3 : ex1Beta ex1Om3 = {ex1H2, ex1H3} := by
  ext h
  simp only [ex1Beta_def, Set.mem_ofPred_eq, ex1Om1_ne_ex1Om3.symm, ex1Om2_ne_ex1Om3.symm,
    false_and, true_and, false_or]

private lemma ex1Om_domRestrict_one_eq_zero (ω : ↥ex1Omega) :
    (prefixInterval 0 3 1).domRestrict ω.1 = fun _ ↦ 0 := by
  rcases ex1Omega_cases ω with rfl | rfl | rfl <;> ext t
  · have ht : t.1.1 ≤ 1 := mem_prefixInterval.mp t.2
    simp only [Set.domRestrict_apply, ex1Om1_coe, ex1Disturbance1_apply, max_eq_left_iff]
    linarith
  · rfl
  · have ht : t.1.1 ≤ 1 := mem_prefixInterval.mp t.2
    have h0 : max (0 : ℝ) (t.1.1 - 2) = 0 := max_eq_left (by linarith)
    simp only [Set.domRestrict_apply, ex1Om3_coe, ex1Disturbance3_apply, h0, neg_zero]

/-- On $[0, 1]$, all three disturbances in `ex1Omega` agree, so every $[0, 1]$-germ is full. -/
theorem ex1_disturbanceGerm_one (ω : ↥ex1Omega) :
    disturbanceGerm (prefixInterval 0 3 1) ω = Set.univ := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_univ, ex1Om_domRestrict_one_eq_zero]

private lemma ex1Om3_domRestrict_two_eq_om2 :
    (prefixInterval 0 3 2).domRestrict ex1Om3.1 =
      (prefixInterval 0 3 2).domRestrict ex1Om2.1 := by
  ext t
  have ht : t.1.1 ≤ 2 := mem_prefixInterval.mp t.2
  have h0 : max (0 : ℝ) (t.1.1 - 2) = 0 := max_eq_left (by linarith)
  simp only [Set.domRestrict_apply, ex1Om3_coe, ex1Disturbance3_apply, ex1Om2_coe,
    ex1Disturbance2_apply, h0, neg_zero]

private lemma ex1Om1_domRestrict_two_ne_om2 :
    (prefixInterval 0 3 2).domRestrict ex1Om1.1 ≠
      (prefixInterval 0 3 2).domRestrict ex1Om2.1 := by
  intro h
  have h2 := congr_fun h ⟨exPt2, exPt2_mem_two⟩
  norm_num [exPt2] at h2

/-- On $[0, 2]$, the disturbance germ of $\omega_1$ is the singleton $\{\omega_1\}$. -/
theorem ex1_disturbanceGerm_two_om1 :
    disturbanceGerm (prefixInterval 0 3 2) ex1Om1 = {ex1Om1} := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_singleton_iff]
  rcases ex1Omega_cases η with rfl | rfl | rfl
  · simp
  · exact ⟨fun h ↦ False.elim (ex1Om1_domRestrict_two_ne_om2 h.symm),
      fun h ↦ False.elim (ex1Om1_ne_ex1Om2 h.symm)⟩
  · refine ⟨fun h ↦ False.elim (ex1Om1_domRestrict_two_ne_om2 ?_),
      fun h ↦ False.elim (ex1Om1_ne_ex1Om3 h.symm)⟩
    exact h.symm.trans ex1Om3_domRestrict_two_eq_om2

/-- On $[0, 2]$, the disturbance germ of $\omega_2$ is $\{\omega_2, \omega_3\}$. -/
theorem ex1_disturbanceGerm_two_om2 :
    disturbanceGerm (prefixInterval 0 3 2) ex1Om2 = {ex1Om2, ex1Om3} := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases ex1Omega_cases η with rfl | rfl | rfl
  · exact ⟨fun h ↦ False.elim (ex1Om1_domRestrict_two_ne_om2 h),
      fun h ↦ False.elim (h.elim ex1Om1_ne_ex1Om2 ex1Om1_ne_ex1Om3)⟩
  · simp
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ex1Om3_domRestrict_two_eq_om2⟩

/-- On $[0, 2]$, the disturbance germ of $\omega_3$ is $\{\omega_2, \omega_3\}$. -/
theorem ex1_disturbanceGerm_two_om3 :
    disturbanceGerm (prefixInterval 0 3 2) ex1Om3 = {ex1Om2, ex1Om3} := by
  rw [disturbanceGerm_eq_of_mem (mem_disturbanceGerm.mpr ex1Om3_domRestrict_two_eq_om2),
    ex1_disturbanceGerm_two_om2]

private lemma ex1H2_domRestrict_one_eq_h1 :
    (prefixInterval 0 3 1).domRestrict ex1H2.1 =
      (prefixInterval 0 3 1).domRestrict ex1H1.1 := by
  ext t
  have ht : t.1.1 ≤ 1 := mem_prefixInterval.mp t.2
  simp only [Set.domRestrict_apply, ex1H2_coe, ex1Trajectory2_apply, ex1H1_coe,
    ex1Trajectory1_apply, max_eq_left_iff]
  linarith

private lemma ex1H3_domRestrict_one_ne_h1 :
    (prefixInterval 0 3 1).domRestrict ex1H3.1 ≠
      (prefixInterval 0 3 1).domRestrict ex1H1.1 := by
  intro h
  have h0 := congr_fun h ⟨exPt0, exPt0_mem_one⟩
  norm_num [exPt0] at h0

private lemma ex1H2_mem_ex1Beta (ω : ↥ex1Omega) : ex1H2 ∈ ex1Beta ω := by
  rcases ex1Omega_cases ω with rfl | rfl | rfl <;> simp

private lemma mem_ex1_singleProj_one_iff {ω : ↥ex1Omega} {h : ↥ex1Z} :
    h ∈ singleProj (prefixInterval 0 3 1) ex1Beta ω ↔
      h ∈ ex1Beta ω ∧ (h = ex1H1 ∨ h = ex1H2) := by
  rw [mem_singleProj, ex1_disturbanceGerm_one]
  refine ⟨fun ⟨hh, hall⟩ ↦ ⟨hh, ?_⟩, fun ⟨hh, h12⟩ ↦ ⟨hh, fun ω' _ ↦ ?_⟩⟩
  · rcases ex1Z_cases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨z, hz, heq⟩ := mem_restrictFunctions.mp (hall ex1Om1 (Set.mem_univ _))
      rw [ex1Beta_om1] at hz
      rcases hz with rfl | rfl
      · exact False.elim (ex1H3_domRestrict_one_ne_h1 heq.symm)
      · exact False.elim (ex1H3_domRestrict_one_ne_h1
          (heq.symm.trans ex1H2_domRestrict_one_eq_h1))
  · rcases h12 with rfl | rfl
    · rw [← ex1H2_domRestrict_one_eq_h1]
      exact restrict_mem_restrictFunctions (ex1H2_mem_ex1Beta ω')
    · exact restrict_mem_restrictFunctions (ex1H2_mem_ex1Beta ω')

/-- Evaluation $\langle \beta \rangle_{[0, 1]}(\omega_1) = \{h_1, h_2\}$. -/
theorem ex1_singleProj_one_om1 :
    singleProj (prefixInterval 0 3 1) ex1Beta ex1Om1 = {ex1H1, ex1H2} := by
  ext h
  rw [mem_ex1_singleProj_one_iff, ex1Beta_om1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, and_self]

/-- Evaluation $\langle \beta \rangle_{[0, 1]}(\omega_2) = \{h_1, h_2\}$. -/
theorem ex1_singleProj_one_om2 :
    singleProj (prefixInterval 0 3 1) ex1Beta ex1Om2 = {ex1H1, ex1H2} := by
  ext h
  rw [mem_ex1_singleProj_one_iff, ex1Beta_om2]
  rcases ex1Z_cases h with rfl | rfl | rfl <;>
    simp [ex1H1_ne_ex1H3.symm, ex1H2_ne_ex1H3.symm]

/-- Evaluation $\langle \beta \rangle_{[0, 1]}(\omega_3) = \{h_2\}$. -/
theorem ex1_singleProj_one_om3 :
    singleProj (prefixInterval 0 3 1) ex1Beta ex1Om3 = {ex1H2} := by
  ext h
  rw [mem_ex1_singleProj_one_iff, ex1Beta_om3]
  rcases ex1Z_cases h with rfl | rfl | rfl <;>
    simp [ex1H1_ne_ex1H2, ex1H1_ne_ex1H2.symm, ex1H1_ne_ex1H3, ex1H1_ne_ex1H3.symm,
      ex1H2_ne_ex1H3.symm]

private lemma ex1H1_domRestrict_two_ne_h2 :
    (prefixInterval 0 3 2).domRestrict ex1H1.1 ≠
      (prefixInterval 0 3 2).domRestrict ex1H2.1 := by
  intro h
  have h2 := congr_fun h ⟨exPt2, exPt2_mem_two⟩
  norm_num [exPt2] at h2

private lemma ex1H1_domRestrict_two_ne_h3 :
    (prefixInterval 0 3 2).domRestrict ex1H1.1 ≠
      (prefixInterval 0 3 2).domRestrict ex1H3.1 := by
  intro h
  have h2 := congr_fun h ⟨exPt2, exPt2_mem_two⟩
  norm_num [exPt2] at h2

/-- Evaluation $\langle \beta \rangle_{[0, 2]}(\omega_1) = \{h_1, h_2\}$. -/
theorem ex1_singleProj_two_om1 :
    singleProj (prefixInterval 0 3 2) ex1Beta ex1Om1 = {ex1H1, ex1H2} := by
  ext h
  rw [mem_singleProj, ex1_disturbanceGerm_two_om1]
  simp only [Set.mem_singleton_iff, forall_eq, ex1Beta_om1, and_iff_left_iff_imp]
  exact restrict_mem_restrictFunctions

private lemma mem_ex1_singleProj_two_om23_iff {ω : ↥ex1Omega}
    (hgerm : disturbanceGerm (prefixInterval 0 3 2) ω = {ex1Om2, ex1Om3})
    (hsub : ({ex1H2, ex1H3} : Set ↥ex1Z) ⊆ ex1Beta ω) {h : ↥ex1Z} :
    h ∈ singleProj (prefixInterval 0 3 2) ex1Beta ω ↔ h ∈ ({ex1H2, ex1H3} : Set ↥ex1Z) := by
  rw [mem_singleProj, hgerm]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hh ↦ ⟨hsub hh, fun ω' hω' ↦ ?_⟩⟩
  · rcases ex1Z_cases h with rfl | rfl | rfl
    · obtain ⟨z, hz, heq⟩ := mem_restrictFunctions.mp (hall ex1Om3 (Or.inr rfl))
      rw [ex1Beta_om3] at hz
      rcases hz with rfl | rfl
      · exact False.elim (ex1H1_domRestrict_two_ne_h2 heq.symm)
      · exact False.elim (ex1H1_domRestrict_two_ne_h3 heq.symm)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hω' with rfl | rfl
    · exact restrict_mem_restrictFunctions (by rw [ex1Beta_om2]; exact Or.inr hh)
    · exact restrict_mem_restrictFunctions (by rwa [ex1Beta_om3])

/-- Evaluation $\langle \beta \rangle_{[0, 2]}(\omega_2) = \{h_2, h_3\}$. -/
theorem ex1_singleProj_two_om2 :
    singleProj (prefixInterval 0 3 2) ex1Beta ex1Om2 = {ex1H2, ex1H3} := by
  ext h
  exact mem_ex1_singleProj_two_om23_iff ex1_disturbanceGerm_two_om2
    (by rw [ex1Beta_om2]; intro z hz; exact Or.inr hz)

/-- Evaluation $\langle \beta \rangle_{[0, 2]}(\omega_3) = \{h_2, h_3\}$. -/
theorem ex1_singleProj_two_om3 :
    singleProj (prefixInterval 0 3 2) ex1Beta ex1Om3 = {ex1H2, ex1H3} := by
  ext h
  exact mem_ex1_singleProj_two_om23_iff ex1_disturbanceGerm_two_om3
    (by rw [ex1Beta_om3])

/-- Inclusion $[0, 1] \subseteq [0, 2]$ of prefix subintervals inside $[0, 3]$. -/
theorem ex1_prefixInterval_one_subset_two :
    prefixInterval 0 3 1 ⊆ prefixInterval 0 3 2 :=
  prefixInterval_mono (by norm_num)

/-- Failure of $\langle \beta \rangle_{[0, 1]} \sqsubseteq \langle \beta \rangle_{[0, 2]}$. -/
theorem ex1_not_singleProj_one_le_two :
    ¬ singleProj (prefixInterval 0 3 1) ex1Beta ≤
      singleProj (prefixInterval 0 3 2) ex1Beta := by
  rw [multifunction_le_iff]
  intro hle
  have hmem : ex1H1 ∈ singleProj (prefixInterval 0 3 2) ex1Beta ex1Om2 :=
    hle ex1Om2 (by rw [ex1_singleProj_one_om2]; exact Or.inl rfl)
  rw [ex1_singleProj_two_om2] at hmem
  rcases hmem with h | h
  · exact ex1H1_ne_ex1H2 h
  · exact ex1H1_ne_ex1H3 h

/-- Failure of $\langle \beta \rangle_{[0, 2]} \sqsubseteq \langle \beta \rangle_{[0, 1]}$. -/
theorem ex1_not_singleProj_two_le_one :
    ¬ singleProj (prefixInterval 0 3 2) ex1Beta ≤
      singleProj (prefixInterval 0 3 1) ex1Beta := by
  rw [multifunction_le_iff]
  intro hle
  have hmem : ex1H3 ∈ singleProj (prefixInterval 0 3 1) ex1Beta ex1Om2 :=
    hle ex1Om2 (by rw [ex1_singleProj_two_om2]; exact Or.inr rfl)
  rw [ex1_singleProj_one_om2] at hmem
  rcases hmem with h | h
  · exact ex1H1_ne_ex1H3 h.symm
  · exact ex1H2_ne_ex1H3 h.symm

/-- The mapping $H \mapsto \langle \beta \rangle_H$ is not monotone (isotone) on the prefix
filtration $\mathcal{T}$ of $[0, 3]$. -/
theorem ex1_not_monotoneOn_singleProj :
    ¬ MonotoneOn (fun H ↦ singleProj H ex1Beta) (intervalFiltration 0 3) := by
  intro hmono
  exact ex1_not_singleProj_one_le_two
    (hmono (prefixInterval_mem_intervalFiltration ⟨by norm_num, by norm_num⟩)
      (prefixInterval_mem_intervalFiltration ⟨by norm_num, by norm_num⟩)
      ex1_prefixInterval_one_subset_two)

/-- The mapping $H \mapsto \langle \beta \rangle_H$ is not antitone on the prefix filtration
$\mathcal{T}$ of $[0, 3]$. -/
theorem ex1_not_antitoneOn_singleProj :
    ¬ AntitoneOn (fun H ↦ singleProj H ex1Beta) (intervalFiltration 0 3) := by
  intro hanti
  exact ex1_not_singleProj_two_le_one
    (hanti (prefixInterval_mem_intervalFiltration ⟨by norm_num, by norm_num⟩)
      (prefixInterval_mem_intervalFiltration ⟨by norm_num, by norm_num⟩)
      ex1_prefixInterval_one_subset_two)

end Example1

/-! ### 2. Non-commutativity of $\langle \cdot \rangle_{H_1}$ and $\langle \cdot \rangle_{H_2}$ -/

section Example2

/-- Four cardinal unit direction vectors $a_1 = (1, 0)$, $a_2 = (0, 1)$, $a_3 = (-1, 0)$,
$a_4 = (0, -1)$ in $\mathbb{R} \times \mathbb{R}$, indexed by `Fin 4`. -/
def ex2Dir : Fin 4 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- Definitional unfolding of `ex2Dir`. -/
theorem ex2Dir_def (i : Fin 4) :
    ex2Dir i = match i with
      | 0 => (1, 0)
      | 1 => (0, 1)
      | 2 => (-1, 0)
      | 3 => (0, -1) := by
  unfold ex2Dir; rfl

@[simp, grind =] theorem ex2Dir_zero : ex2Dir 0 = (1, 0) := by unfold ex2Dir; rfl
@[simp, grind =] theorem ex2Dir_one : ex2Dir 1 = (0, 1) := by unfold ex2Dir; rfl
@[simp, grind =] theorem ex2Dir_two : ex2Dir 2 = (-1, 0) := by unfold ex2Dir; rfl
@[simp, grind =] theorem ex2Dir_three : ex2Dir 3 = (0, -1) := by unfold ex2Dir; rfl

private lemma smul_ex2Dir_eq_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {i₁ i₂ : Fin 4} :
    c₁ • ex2Dir i₁ = c₂ • ex2Dir i₂ ↔ c₁ = c₂ ∧ i₁ = i₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hi⟩ ↦ by subst hc hi; rfl⟩
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  fin_cases i₁ <;> fin_cases i₂ <;>
    dsimp only [ex2Dir, Prod.smul_mk, smul_eq_mul] at hfst hsnd ⊢ <;>
    first | exact ⟨by linarith, rfl⟩ | (exfalso; linarith)

/-- The four direction vectors $a_1, a_2, a_3, a_4$ are pairwise distinct. -/
theorem ex2Dir_injective : Function.Injective ex2Dir := by
  intro i₁ i₂ h
  have h1 : (1 : ℝ) • ex2Dir i₁ = (1 : ℝ) • ex2Dir i₂ := congrArg ((1 : ℝ) • ·) h
  exact ((smul_ex2Dir_eq_iff zero_lt_one zero_lt_one).mp h1).2

/-- Raw disturbance family $\omega_{i+1, j+1}(t) = (-1)^{i+1} \max\{0, t - (j + 1)\}$ on $[0, 3]$
for $i, j \in \mathrm{Fin}\, 2$. -/
noncomputable def ex2DisturbanceRaw (i : Fin 2) (j : Fin 2) (t : Set.Icc (0 : ℝ) 3) : ℝ :=
  (-1 : ℝ) ^ (i.1 + 1) * max 0 (t.1 - (j.1 + 1 : ℝ))

/-- Definitional unfolding of `ex2DisturbanceRaw`. -/
theorem ex2DisturbanceRaw_def (i j : Fin 2) :
    ex2DisturbanceRaw i j =
      fun t : Set.Icc (0 : ℝ) 3 ↦ (-1 : ℝ) ^ (i.1 + 1) * max 0 (t.1 - (j.1 + 1 : ℝ)) := by
  unfold ex2DisturbanceRaw; rfl

@[simp, grind =]
theorem ex2DisturbanceRaw_apply (i j : Fin 2) (t : Set.Icc (0 : ℝ) 3) :
    ex2DisturbanceRaw i j t = (-1 : ℝ) ^ (i.1 + 1) * max 0 (t.1 - (j.1 + 1 : ℝ)) := by
  unfold ex2DisturbanceRaw; rfl

/-- Raw trajectory family $h_{i+1, j}(t) = (1 + \max\{0, t - j\}) a_{i+1}$ in
$\mathbb{R} \times \mathbb{R}$ on $[0, 3]$ for $i \in \mathrm{Fin}\, 4$ and
$j \in \mathrm{Fin}\, 3$. -/
noncomputable def ex2TrajectoryRaw (i : Fin 4) (j : Fin 3) (t : Set.Icc (0 : ℝ) 3) : ℝ × ℝ :=
  (1 + max 0 (t.1 - (j.1 : ℝ))) • ex2Dir i

/-- Definitional unfolding of `ex2TrajectoryRaw`. -/
theorem ex2TrajectoryRaw_def (i : Fin 4) (j : Fin 3) :
    ex2TrajectoryRaw i j =
      fun t : Set.Icc (0 : ℝ) 3 ↦ (1 + max 0 (t.1 - (j.1 : ℝ))) • ex2Dir i := by
  unfold ex2TrajectoryRaw; rfl

@[simp, grind =]
theorem ex2TrajectoryRaw_apply (i : Fin 4) (j : Fin 3) (t : Set.Icc (0 : ℝ) 3) :
    ex2TrajectoryRaw i j t = (1 + max 0 (t.1 - (j.1 : ℝ))) • ex2Dir i := by
  unfold ex2TrajectoryRaw; rfl

/-- Four-element disturbance space $\Omega = \{\omega_{ij} \mid i, j \in 1..2\}$ on $[0, 3]$. -/
noncomputable def ex2Omega : Set (Set.Icc (0 : ℝ) 3 → ℝ) :=
  Set.range (Function.uncurry ex2DisturbanceRaw)

/-- Definitional unfolding of `ex2Omega`. -/
theorem ex2Omega_def : ex2Omega = Set.range (Function.uncurry ex2DisturbanceRaw) := by
  unfold ex2Omega; rfl

@[simp, grind =]
theorem mem_ex2Omega {ω : Set.Icc (0 : ℝ) 3 → ℝ} :
    ω ∈ ex2Omega ↔ ∃ p : Fin 2 × Fin 2, ex2DisturbanceRaw p.1 p.2 = ω := Iff.rfl

/-- Twelve-element trajectory space $Z = \{h_{ij} \mid i \in 1..4,\; j \in 0..2\}$ on $[0, 3]$. -/
noncomputable def ex2Z : Set (Set.Icc (0 : ℝ) 3 → ℝ × ℝ) :=
  Set.range (Function.uncurry ex2TrajectoryRaw)

/-- Definitional unfolding of `ex2Z`. -/
theorem ex2Z_def : ex2Z = Set.range (Function.uncurry ex2TrajectoryRaw) := by
  unfold ex2Z; rfl

@[simp, grind =]
theorem mem_ex2Z {h : Set.Icc (0 : ℝ) 3 → ℝ × ℝ} :
    h ∈ ex2Z ↔ ∃ p : Fin 4 × Fin 3, ex2TrajectoryRaw p.1 p.2 = h := Iff.rfl

/-- Bundled disturbance $\omega_{i+1, j+1} \in \Omega$ for $i, j \in \mathrm{Fin}\, 2$. -/
noncomputable def ex2Om (i j : Fin 2) : ↥ex2Omega :=
  ⟨ex2DisturbanceRaw i j, ⟨(i, j), rfl⟩⟩

/-- Definitional unfolding of `ex2Om`. -/
theorem ex2Om_def (i j : Fin 2) :
    ex2Om i j = ⟨ex2DisturbanceRaw i j, mem_ex2Omega.mpr ⟨(i, j), rfl⟩⟩ := by
  unfold ex2Om; rfl

@[simp, grind =]
theorem ex2Om_coe (i j : Fin 2) :
    (ex2Om i j : Set.Icc (0 : ℝ) 3 → ℝ) = ex2DisturbanceRaw i j := by
  unfold ex2Om; rfl

/-- Every element of `ex2Omega` is of the form `ex2Om i j`. -/
theorem exists_ex2Om (ω : ↥ex2Omega) : ∃ i j : Fin 2, ω = ex2Om i j := by
  obtain ⟨⟨i, j⟩, h⟩ := ω.2
  exact ⟨i, j, Subtype.ext h.symm⟩

/-- Surjectivity of `Function.uncurry ex2Om` onto `ex2Omega`. -/
theorem ex2Om_uncurry_surjective : Function.Surjective (Function.uncurry ex2Om) := by
  intro ω
  obtain ⟨i, j, rfl⟩ := exists_ex2Om ω
  exact ⟨(i, j), rfl⟩

/-- Bundled trajectory $h_{i+1, j} \in Z$ for $i \in \mathrm{Fin}\, 4$ and
$j \in \mathrm{Fin}\, 3$. -/
noncomputable def ex2Traj (i : Fin 4) (j : Fin 3) : ↥ex2Z :=
  ⟨ex2TrajectoryRaw i j, ⟨(i, j), rfl⟩⟩

/-- Definitional unfolding of `ex2Traj`. -/
theorem ex2Traj_def (i : Fin 4) (j : Fin 3) :
    ex2Traj i j = ⟨ex2TrajectoryRaw i j, mem_ex2Z.mpr ⟨(i, j), rfl⟩⟩ := by
  unfold ex2Traj; rfl

@[simp, grind =]
theorem ex2Traj_coe (i : Fin 4) (j : Fin 3) :
    (ex2Traj i j : Set.Icc (0 : ℝ) 3 → ℝ × ℝ) = ex2TrajectoryRaw i j := by
  unfold ex2Traj; rfl

/-- Every element of `ex2Z` is of the form `ex2Traj i j`. -/
theorem exists_ex2Traj (h : ↥ex2Z) : ∃ (i : Fin 4) (j : Fin 3), h = ex2Traj i j := by
  obtain ⟨⟨i, j⟩, hh⟩ := h.2
  exact ⟨i, j, Subtype.ext hh.symm⟩

/-- Surjectivity of `Function.uncurry ex2Traj` onto `ex2Z`. -/
theorem ex2Traj_uncurry_surjective : Function.Surjective (Function.uncurry ex2Traj) := by
  intro h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  exact ⟨(i, j), rfl⟩

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- All four disturbances $\omega_{ij}$ ($i, j \in \mathrm{Fin}\, 2$) in `ex2Omega` are distinct. -/
theorem ex2Om_uncurry_injective : Function.Injective (Function.uncurry ex2Om) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h3 := congr_fun (congrArg Subtype.val h) exPt3
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    dsimp only [Function.uncurry_apply_pair, ex2Om_coe] at h3 ⊢ <;>
    (exfalso; norm_num [exPt3, ex2DisturbanceRaw_apply] at h3)

@[simp, grind =]
theorem ex2Om_eq_iff {i₁ j₁ i₂ j₂ : Fin 2} :
    ex2Om i₁ j₁ = ex2Om i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩
  exact Prod.mk.inj (ex2Om_uncurry_injective h)

private lemma ex2_scalar_pos (j : Fin 3) (t : Set.Icc (0 : ℝ) 3) :
    0 < 1 + max 0 (t.1 - (j.1 : ℝ)) := by
  have h0 : (0 : ℝ) ≤ max 0 (t.1 - (j.1 : ℝ)) := le_max_left 0 _
  linarith

/-- All twelve trajectories $h_{ij}$ ($i \in \mathrm{Fin}\, 4$, $j \in \mathrm{Fin}\, 3$) in `ex2Z`
are distinct. -/
theorem ex2Traj_uncurry_injective : Function.Injective (Function.uncurry ex2Traj) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h3 := congr_fun (congrArg Subtype.val h) exPt3
  simp only [Function.uncurry_apply_pair, ex2Traj_coe, ex2TrajectoryRaw_apply] at h3
  obtain ⟨hc, rfl⟩ := (smul_ex2Dir_eq_iff (ex2_scalar_pos j₁ exPt3)
    (ex2_scalar_pos j₂ exPt3)).mp h3
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at hc ⊢ <;>
    (exfalso; norm_num [exPt3] at hc)

@[simp, grind =]
theorem ex2Traj_eq_iff {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 3} :
    ex2Traj i₁ j₁ = ex2Traj i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩
  exact Prod.mk.inj (ex2Traj_uncurry_injective h)

/-- Prefix restriction agreement $\omega_{il}|_{[0, \min\{l, j\}]} =
\omega_{ij}|_{[0, \min\{l, j\}]}$ when the first disturbance index matches. -/
theorem ex2Om_domRestrict_min_eq (i l j : Fin 2) :
    (prefixInterval 0 3 (min (l.1 + 1 : ℝ) (j.1 + 1 : ℝ))).domRestrict (ex2Om i l).1 =
      (prefixInterval 0 3 (min (l.1 + 1 : ℝ) (j.1 + 1 : ℝ))).domRestrict (ex2Om i j).1 := by
  ext t
  obtain ⟨hl_le, hj_le⟩ := le_min_iff.mp (mem_prefixInterval.mp t.2)
  have hl : max (0 : ℝ) (t.1.1 - (l.1 + 1 : ℝ)) = 0 := max_eq_left (by linarith)
  have hj : max (0 : ℝ) (t.1.1 - (j.1 + 1 : ℝ)) = 0 := max_eq_left (by linarith)
  simp only [Set.domRestrict_apply, ex2Om_coe, ex2DisturbanceRaw_apply, hl, hj]

/-- Prefix restriction agreement $h_{il}|_{[0, \min\{l, j\}]} = h_{ij}|_{[0, \min\{l, j\}]}$ when
the direction index matches. -/
theorem ex2Traj_domRestrict_min_eq (i : Fin 4) (l j : Fin 3) :
    (prefixInterval 0 3 (min (l.1 : ℝ) (j.1 : ℝ))).domRestrict (ex2Traj i l).1 =
      (prefixInterval 0 3 (min (l.1 : ℝ) (j.1 : ℝ))).domRestrict (ex2Traj i j).1 := by
  funext t
  obtain ⟨hl_le, hj_le⟩ := le_min_iff.mp (mem_prefixInterval.mp t.2)
  have hl : max (0 : ℝ) (t.1.1 - (l.1 : ℝ)) = 0 := max_eq_left (by linarith)
  have hj : max (0 : ℝ) (t.1.1 - (j.1 : ℝ)) = 0 := max_eq_left (by linarith)
  simp only [Set.domRestrict_apply, ex2Traj_coe, ex2TrajectoryRaw_apply, hl, hj]

/-- Exact characterization of trajectory agreement on $H_1 = [0, 1]$: two trajectories $h_{i_1 j_1}$
and $h_{i_2 j_2}$ agree on $[0, 1]$ if and only if $i_1 = i_2$ and $(j_1 = 0 \leftrightarrow
j_2 = 0)$. -/
theorem ex2Traj_domRestrict_one_eq_iff {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 3} :
    (prefixInterval 0 3 1).domRestrict (ex2Traj i₁ j₁).1 =
      (prefixInterval 0 3 1).domRestrict (ex2Traj i₂ j₂).1 ↔
      i₁ = i₂ ∧ (j₁ = 0 ↔ j₂ = 0) := by
  constructor
  · intro h
    have h1 := congr_fun h ⟨exPt1, exPt1_mem_one⟩
    simp only [Set.domRestrict_apply, ex2Traj_coe, ex2TrajectoryRaw_apply] at h1
    obtain ⟨hc, rfl⟩ := (smul_ex2Dir_eq_iff (ex2_scalar_pos j₁ exPt1)
      (ex2_scalar_pos j₂ exPt1)).mp h1
    refine ⟨rfl, ?_⟩
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at hc ⊢ <;>
      first | decide | (exfalso; norm_num [exPt1] at hc)
  · rintro ⟨rfl, hj⟩
    rcases fin3_cases j₁ with rfl | rfl | rfl <;>
      rcases fin3_cases j₂ with rfl | rfl | rfl
    · rfl
    · exact absurd (hj.mp rfl) (by decide)
    · exact absurd (hj.mp rfl) (by decide)
    · exact absurd (hj.mpr rfl) (by decide)
    · rfl
    · have hmin : (1 : ℝ) ≤ min ((1 : Fin 3).1 : ℝ) ((2 : Fin 3).1 : ℝ) :=
        le_min (by norm_num) (by norm_num)
      exact restrict_eq_of_subset (prefixInterval_mono hmin) (ex2Traj_domRestrict_min_eq i₁ 1 2)
    · exact absurd (hj.mpr rfl) (by decide)
    · have hmin : (1 : ℝ) ≤ min ((2 : Fin 3).1 : ℝ) ((1 : Fin 3).1 : ℝ) :=
        le_min (by norm_num) (by norm_num)
      exact restrict_eq_of_subset (prefixInterval_mono hmin) (ex2Traj_domRestrict_min_eq i₁ 2 1)
    · rfl

/-- Exact characterization of trajectory agreement on $H_2 = [0, 2]$: all twelve trajectories in
`ex2Z` already have pairwise distinct restrictions to $[0, 2]$. -/
theorem ex2Traj_domRestrict_two_eq_iff {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 3} :
    (prefixInterval 0 3 2).domRestrict (ex2Traj i₁ j₁).1 =
      (prefixInterval 0 3 2).domRestrict (ex2Traj i₂ j₂).1 ↔
      i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩
  have h2 := congr_fun h ⟨exPt2, exPt2_mem_two⟩
  simp only [Set.domRestrict_apply, ex2Traj_coe, ex2TrajectoryRaw_apply] at h2
  obtain ⟨hc, rfl⟩ := (smul_ex2Dir_eq_iff (ex2_scalar_pos j₁ exPt2)
    (ex2_scalar_pos j₂ exPt2)).mp h2
  refine ⟨rfl, ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at hc ⊢ <;>
    (exfalso; norm_num [exPt2] at hc)

/-- Multifunction $\alpha : \Omega \to \mathcal{P}(Z)$ on the four-disturbance carrier `ex2Omega`
assigning six admissible trajectories in `ex2Z` to each disturbance $\omega_{ij}$. -/
def ex2Alpha (ω : ↥ex2Omega) : Set ↥ex2Z :=
  {h | (ω = ex2Om 0 0 ∧
        h ∈ ({ex2Traj 0 0, ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2,
          ex2Traj 3 1} : Set ↥ex2Z)) ∨
      (ω = ex2Om 1 0 ∧
        h ∈ ({ex2Traj 2 0, ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1,
          ex2Traj 3 1} : Set ↥ex2Z)) ∨
      (ω = ex2Om 0 1 ∧
        h ∈ ({ex2Traj 1 0, ex2Traj 1 1, ex2Traj 1 2, ex2Traj 0 1, ex2Traj 2 2,
          ex2Traj 3 2} : Set ↥ex2Z)) ∨
      (ω = ex2Om 1 1 ∧
        h ∈ ({ex2Traj 3 0, ex2Traj 3 1, ex2Traj 3 2, ex2Traj 0 2, ex2Traj 1 2,
          ex2Traj 2 1} : Set ↥ex2Z))}

/-- Definitional unfolding of `ex2Alpha`. -/
theorem ex2Alpha_def (ω : ↥ex2Omega) :
    ex2Alpha ω =
      {h | (ω = ex2Om 0 0 ∧
            h ∈ ({ex2Traj 0 0, ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2,
              ex2Traj 3 1} : Set ↥ex2Z)) ∨
          (ω = ex2Om 1 0 ∧
            h ∈ ({ex2Traj 2 0, ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1,
              ex2Traj 3 1} : Set ↥ex2Z)) ∨
          (ω = ex2Om 0 1 ∧
            h ∈ ({ex2Traj 1 0, ex2Traj 1 1, ex2Traj 1 2, ex2Traj 0 1, ex2Traj 2 2,
              ex2Traj 3 2} : Set ↥ex2Z)) ∨
          (ω = ex2Om 1 1 ∧
            h ∈ ({ex2Traj 3 0, ex2Traj 3 1, ex2Traj 3 2, ex2Traj 0 2, ex2Traj 1 2,
              ex2Traj 2 1} : Set ↥ex2Z))} := by
  unfold ex2Alpha; rfl

@[simp, grind =]
theorem ex2Alpha_om_00 :
    ex2Alpha (ex2Om 0 0) =
      {ex2Traj 0 0, ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2, ex2Traj 3 1} := by
  ext h
  simp [ex2Alpha_def]

@[simp, grind =]
theorem ex2Alpha_om_10 :
    ex2Alpha (ex2Om 1 0) =
      {ex2Traj 2 0, ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 3 1} := by
  ext h
  simp [ex2Alpha_def]

@[simp, grind =]
theorem ex2Alpha_om_01 :
    ex2Alpha (ex2Om 0 1) =
      {ex2Traj 1 0, ex2Traj 1 1, ex2Traj 1 2, ex2Traj 0 1, ex2Traj 2 2, ex2Traj 3 2} := by
  ext h
  simp [ex2Alpha_def]

@[simp, grind =]
theorem ex2Alpha_om_11 :
    ex2Alpha (ex2Om 1 1) =
      {ex2Traj 3 0, ex2Traj 3 1, ex2Traj 3 2, ex2Traj 0 2, ex2Traj 1 2, ex2Traj 2 1} := by
  ext h
  simp [ex2Alpha_def]

private lemma ex2Om_domRestrict_one_eq_zero (ω : ↥ex2Omega) :
    (prefixInterval 0 3 1).domRestrict ω.1 = fun _ ↦ 0 := by
  obtain ⟨i, j, rfl⟩ := exists_ex2Om ω
  ext t
  have ht : t.1.1 ≤ 1 := mem_prefixInterval.mp t.2
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  have hmax : max (0 : ℝ) (t.1.1 - (j.1 + 1 : ℝ)) = 0 := max_eq_left (by linarith)
  simp only [Set.domRestrict_apply, ex2Om_coe, ex2DisturbanceRaw_apply, hmax, mul_zero]

/-- For $H_1 = [0, 1]$, every disturbance germ $\Omega(\omega \mid H_1)$ equals $\Omega$. -/
theorem ex2_disturbanceGerm_one (ω : ↥ex2Omega) :
    disturbanceGerm (prefixInterval 0 3 1) ω = Set.univ := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_univ, ex2Om_domRestrict_one_eq_zero]

private lemma ex2Om_domRestrict_two_eq_iff {i₁ j₁ i₂ j₂ : Fin 2} :
    (prefixInterval 0 3 2).domRestrict (ex2Om i₁ j₁).1 =
      (prefixInterval 0 3 2).domRestrict (ex2Om i₂ j₂).1 ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (j₁ = 1 ∧ j₂ = 1) := by
  constructor
  · intro h
    have h2 := congr_fun h ⟨exPt2, exPt2_mem_two⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      dsimp only [Set.domRestrict_apply, ex2Om_coe] at h2 ⊢ <;>
      first | decide | (exfalso; norm_num [exPt2, ex2DisturbanceRaw_apply] at h2)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext t
      have ht : t.1.1 ≤ 2 := mem_prefixInterval.mp t.2
      have hmax : max (0 : ℝ) (t.1.1 - ((1 : ℕ) + 1 : ℝ)) = 0 :=
        max_eq_left (by norm_num; linarith)
      simp only [Set.domRestrict_apply, ex2Om_coe, ex2DisturbanceRaw_apply, Fin.val_one, hmax,
        mul_zero]

/-- On $H_2 = [0, 2]$, the disturbance germ of $\omega_{11}$ is $\{\omega_{11}\}$. -/
theorem ex2_disturbanceGerm_two_00 :
    disturbanceGerm (prefixInterval 0 3 2) (ex2Om 0 0) = {ex2Om 0 0} := by
  ext η
  obtain ⟨i, j, rfl⟩ := exists_ex2Om η
  rw [mem_disturbanceGerm, ex2Om_domRestrict_two_eq_iff]
  simp

/-- On $H_2 = [0, 2]$, the disturbance germ of $\omega_{21}$ is $\{\omega_{21}\}$. -/
theorem ex2_disturbanceGerm_two_10 :
    disturbanceGerm (prefixInterval 0 3 2) (ex2Om 1 0) = {ex2Om 1 0} := by
  ext η
  obtain ⟨i, j, rfl⟩ := exists_ex2Om η
  rw [mem_disturbanceGerm, ex2Om_domRestrict_two_eq_iff]
  simp

/-- On $H_2 = [0, 2]$, the disturbance germ of $\omega_{12}$ is $\{\omega_{12}, \omega_{22}\}$. -/
theorem ex2_disturbanceGerm_two_01 :
    disturbanceGerm (prefixInterval 0 3 2) (ex2Om 0 1) = {ex2Om 0 1, ex2Om 1 1} := by
  ext η
  obtain ⟨i, j, rfl⟩ := exists_ex2Om η
  rw [mem_disturbanceGerm, ex2Om_domRestrict_two_eq_iff]
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- On $H_2 = [0, 2]$, the disturbance germ of $\omega_{22}$ is $\{\omega_{12}, \omega_{22}\}$. -/
theorem ex2_disturbanceGerm_two_11 :
    disturbanceGerm (prefixInterval 0 3 2) (ex2Om 1 1) = {ex2Om 0 1, ex2Om 1 1} := by
  ext η
  obtain ⟨i, j, rfl⟩ := exists_ex2Om η
  rw [mem_disturbanceGerm, ex2Om_domRestrict_two_eq_iff]
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-! #### Projection calculation helpers on $H_1$ and $H_2$ -/

private lemma mem_ex2_singleProj_one_iff {β : ↥ex2Omega → Set ↥ex2Z} {ω : ↥ex2Omega}
    {i : Fin 4} {j : Fin 3} :
    ex2Traj i j ∈ singleProj (prefixInterval 0 3 1) β ω ↔
      ex2Traj i j ∈ β ω ∧
        ∀ a b : Fin 2, ∃ k : Fin 3, ex2Traj i k ∈ β (ex2Om a b) ∧ (k = 0 ↔ j = 0) := by
  rw [mem_singleProj, ex2_disturbanceGerm_one]
  refine ⟨fun ⟨hh, hall⟩ ↦ ⟨hh, fun a b ↦ ?_⟩, fun ⟨hh, hall⟩ ↦ ⟨hh, fun ω' _ ↦ ?_⟩⟩
  · obtain ⟨z, hz, heq⟩ := mem_restrictFunctions.mp (hall (ex2Om a b) (Set.mem_univ _))
    obtain ⟨i', k, rfl⟩ := exists_ex2Traj z
    obtain ⟨rfl, hk⟩ := ex2Traj_domRestrict_one_eq_iff.mp heq
    exact ⟨k, hz, hk⟩
  · obtain ⟨a, b, rfl⟩ := exists_ex2Om ω'
    obtain ⟨k, hk_mem, hk_eq⟩ := hall a b
    exact mem_restrictFunctions.mpr
      ⟨ex2Traj i k, hk_mem, ex2Traj_domRestrict_one_eq_iff.mpr ⟨rfl, hk_eq⟩⟩

private lemma ex2_singleProj_two_eq_biInter (β : ↥ex2Omega → Set ↥ex2Z) (ω : ↥ex2Omega) :
    singleProj (prefixInterval 0 3 2) β ω =
      ⋂ ω' ∈ disturbanceGerm (prefixInterval 0 3 2) ω, β ω' := by
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  rw [mem_singleProj]
  simp only [Set.mem_iInter]
  refine ⟨fun ⟨_, hall⟩ ω' hω' ↦ ?_, fun hall ↦
    ⟨hall ω (self_mem_disturbanceGerm _ ω), fun ω' hω' ↦ restrict_mem_restrictFunctions
      (hall ω' hω')⟩⟩
  obtain ⟨z, hz, heq⟩ := mem_restrictFunctions.mp (hall ω' hω')
  obtain ⟨i', j', rfl⟩ := exists_ex2Traj z
  obtain ⟨rfl, rfl⟩ := ex2Traj_domRestrict_two_eq_iff.mp heq
  exact hz

private lemma ex2_singleProj_two_of_germ_singleton (β : ↥ex2Omega → Set ↥ex2Z) {ω : ↥ex2Omega}
    (hgerm : disturbanceGerm (prefixInterval 0 3 2) ω = {ω}) :
    singleProj (prefixInterval 0 3 2) β ω = β ω := by
  rw [ex2_singleProj_two_eq_biInter, hgerm]
  simp

private lemma ex2_singleProj_two_of_germ_pair (β : ↥ex2Omega → Set ↥ex2Z) {ω : ↥ex2Omega}
    (hgerm : disturbanceGerm (prefixInterval 0 3 2) ω = {ex2Om 0 1, ex2Om 1 1}) :
    singleProj (prefixInterval 0 3 2) β ω = β (ex2Om 0 1) ∩ β (ex2Om 1 1) := by
  rw [ex2_singleProj_two_eq_biInter, hgerm, Set.biInter_pair]

private lemma exists_fin3 {P : Fin 3 → Prop} :
    (∃ k : Fin 3, P k) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨k, hk⟩ ↦ by
      rcases fin3_cases k with rfl | rfl | rfl
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h12 ↦ h12.elim (fun h1 ↦ ⟨1, h1⟩) (fun h2 ↦ ⟨2, h2⟩))⟩

private lemma ex2Alpha_common_one_iff {i : Fin 4} {j : Fin 3} :
    (∀ a b : Fin 2, ∃ k : Fin 3, ex2Traj i k ∈ ex2Alpha (ex2Om a b) ∧ (k = 0 ↔ j = 0)) ↔
      j ≠ 0 := by
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Fin.isValue, exists_fin3, ex2Alpha_om_00, ex2Alpha_om_01,
    ex2Alpha_om_10, ex2Alpha_om_11, Set.mem_insert_iff, Set.mem_singleton_iff, ex2Traj_eq_iff]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> simp

private lemma ex2_singleProj_one_filter_eq {ω : ↥ex2Omega} {S : Set ↥ex2Z}
    (hcheck : ∀ (i : Fin 4) (j : Fin 3),
      (ex2Traj i j ∈ ex2Alpha ω ∧ j ≠ 0) ↔ ex2Traj i j ∈ S) :
    singleProj (prefixInterval 0 3 1) ex2Alpha ω = S := by
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  rw [mem_ex2_singleProj_one_iff, ex2Alpha_common_one_iff, hcheck]

/-! #### Projections $\langle \alpha \rangle_{H_1}$ -/

/-- Evaluation $\langle \alpha \rangle_{H_1}(\omega_{11}) =
\{h_{11}, h_{12}, h_{21}, h_{32}, h_{41}\}$. -/
theorem ex2_singleProj_one_om_00 :
    singleProj (prefixInterval 0 3 1) ex2Alpha (ex2Om 0 0) =
      {ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2, ex2Traj 3 1} :=
  ex2_singleProj_one_filter_eq fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \alpha \rangle_{H_1}(\omega_{12}) =
\{h_{21}, h_{22}, h_{11}, h_{32}, h_{42}\}$. -/
theorem ex2_singleProj_one_om_01 :
    singleProj (prefixInterval 0 3 1) ex2Alpha (ex2Om 0 1) =
      {ex2Traj 1 1, ex2Traj 1 2, ex2Traj 0 1, ex2Traj 2 2, ex2Traj 3 2} :=
  ex2_singleProj_one_filter_eq fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \alpha \rangle_{H_1}(\omega_{21}) =
\{h_{31}, h_{32}, h_{12}, h_{21}, h_{41}\}$. -/
theorem ex2_singleProj_one_om_10 :
    singleProj (prefixInterval 0 3 1) ex2Alpha (ex2Om 1 0) =
      {ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 3 1} :=
  ex2_singleProj_one_filter_eq fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \alpha \rangle_{H_1}(\omega_{22}) =
\{h_{41}, h_{42}, h_{12}, h_{22}, h_{31}\}$. -/
theorem ex2_singleProj_one_om_11 :
    singleProj (prefixInterval 0 3 1) ex2Alpha (ex2Om 1 1) =
      {ex2Traj 3 1, ex2Traj 3 2, ex2Traj 0 2, ex2Traj 1 2, ex2Traj 2 1} :=
  ex2_singleProj_one_filter_eq fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-! #### Projections $\langle \alpha \rangle_{H_2}$ -/

/-- Evaluation $\langle \alpha \rangle_{H_2}(\omega_{11}) =
\{h_{10}, h_{11}, h_{12}, h_{21}, h_{32}, h_{41}\}$. -/
theorem ex2_singleProj_two_om_00 :
    singleProj (prefixInterval 0 3 2) ex2Alpha (ex2Om 0 0) =
      {ex2Traj 0 0, ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2, ex2Traj 3 1} := by
  rw [ex2_singleProj_two_of_germ_singleton ex2Alpha ex2_disturbanceGerm_two_00, ex2Alpha_om_00]

/-- Evaluation $\langle \alpha \rangle_{H_2}(\omega_{12}) = \{h_{22}, h_{42}\}$. -/
theorem ex2_singleProj_two_om_01 :
    singleProj (prefixInterval 0 3 2) ex2Alpha (ex2Om 0 1) =
      {ex2Traj 1 2, ex2Traj 3 2} := by
  rw [ex2_singleProj_two_of_germ_pair ex2Alpha ex2_disturbanceGerm_two_01]
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \alpha \rangle_{H_2}(\omega_{21}) =
\{h_{30}, h_{31}, h_{32}, h_{12}, h_{21}, h_{41}\}$. -/
theorem ex2_singleProj_two_om_10 :
    singleProj (prefixInterval 0 3 2) ex2Alpha (ex2Om 1 0) =
      {ex2Traj 2 0, ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 3 1} := by
  rw [ex2_singleProj_two_of_germ_singleton ex2Alpha ex2_disturbanceGerm_two_10, ex2Alpha_om_10]

/-- Evaluation $\langle \alpha \rangle_{H_2}(\omega_{22}) = \{h_{42}, h_{22}\}$. -/
theorem ex2_singleProj_two_om_11 :
    singleProj (prefixInterval 0 3 2) ex2Alpha (ex2Om 1 1) =
      {ex2Traj 3 2, ex2Traj 1 2} := by
  rw [ex2_singleProj_two_of_germ_pair ex2Alpha ex2_disturbanceGerm_two_11]
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-! #### Iterated projections $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}$ -/

/-- Evaluation $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}(\omega_{11}) =
\{h_{11}, h_{12}, h_{21}, h_{32}, h_{41}\}$. -/
theorem ex2_singleProj_two_one_om_00 :
    singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) (ex2Om 0 0) =
      {ex2Traj 0 1, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 2 2, ex2Traj 3 1} := by
  rw [ex2_singleProj_two_of_germ_singleton _ ex2_disturbanceGerm_two_00, ex2_singleProj_one_om_00]

/-- Evaluation $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}(\omega_{12}) =
\{h_{22}, h_{42}\}$. -/
theorem ex2_singleProj_two_one_om_01 :
    singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) (ex2Om 0 1) =
      {ex2Traj 1 2, ex2Traj 3 2} := by
  rw [ex2_singleProj_two_of_germ_pair _ ex2_disturbanceGerm_two_01, ex2_singleProj_one_om_01,
    ex2_singleProj_one_om_11]
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}(\omega_{21}) =
\{h_{31}, h_{32}, h_{12}, h_{21}, h_{41}\}$. -/
theorem ex2_singleProj_two_one_om_10 :
    singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) (ex2Om 1 0) =
      {ex2Traj 2 1, ex2Traj 2 2, ex2Traj 0 2, ex2Traj 1 1, ex2Traj 3 1} := by
  rw [ex2_singleProj_two_of_germ_singleton _ ex2_disturbanceGerm_two_10, ex2_singleProj_one_om_10]

/-- Evaluation $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}(\omega_{22}) =
\{h_{42}, h_{22}\}$. -/
theorem ex2_singleProj_two_one_om_11 :
    singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) (ex2Om 1 1) =
      {ex2Traj 3 2, ex2Traj 1 2} := by
  rw [ex2_singleProj_two_of_germ_pair _ ex2_disturbanceGerm_two_11, ex2_singleProj_one_om_01,
    ex2_singleProj_one_om_11]
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-! #### Iterated projections $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$ -/

private lemma ex2_singleProj_two_common_one_iff {i : Fin 4} {j : Fin 3} :
    (∀ a b : Fin 2, ∃ k : Fin 3,
        ex2Traj i k ∈ singleProj (prefixInterval 0 3 2) ex2Alpha (ex2Om a b) ∧
          (k = 0 ↔ j = 0)) ↔
      (i = 1 ∨ i = 3) ∧ j ≠ 0 := by
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Fin.isValue, exists_fin3, ex2_singleProj_two_om_00,
    ex2_singleProj_two_om_01, ex2_singleProj_two_om_10, ex2_singleProj_two_om_11,
    Set.mem_insert_iff, Set.mem_singleton_iff, ex2Traj_eq_iff]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> simp

private lemma ex2_singleProj_one_two_filter_eq {ω : ↥ex2Omega} {S : Set ↥ex2Z}
    (hcheck : ∀ (i : Fin 4) (j : Fin 3),
      (ex2Traj i j ∈ singleProj (prefixInterval 0 3 2) ex2Alpha ω ∧
        ((i = 1 ∨ i = 3) ∧ j ≠ 0)) ↔ ex2Traj i j ∈ S) :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) ω = S := by
  ext h
  obtain ⟨i, j, rfl⟩ := exists_ex2Traj h
  rw [mem_ex2_singleProj_one_iff, ex2_singleProj_two_common_one_iff, hcheck]

/-- Evaluation $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}(\omega_{11}) =
\{h_{21}, h_{41}\}$. -/
theorem ex2_singleProj_one_two_om_00 :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) (ex2Om 0 0) =
      {ex2Traj 1 1, ex2Traj 3 1} :=
  ex2_singleProj_one_two_filter_eq fun i j ↦ by
    rw [ex2_singleProj_two_om_00]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}(\omega_{12}) =
\{h_{22}, h_{42}\}$. -/
theorem ex2_singleProj_one_two_om_01 :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) (ex2Om 0 1) =
      {ex2Traj 1 2, ex2Traj 3 2} :=
  ex2_singleProj_one_two_filter_eq fun i j ↦ by
    rw [ex2_singleProj_two_om_01]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}(\omega_{21}) =
\{h_{21}, h_{41}\}$. -/
theorem ex2_singleProj_one_two_om_10 :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) (ex2Om 1 0) =
      {ex2Traj 1 1, ex2Traj 3 1} :=
  ex2_singleProj_one_two_filter_eq fun i j ↦ by
    rw [ex2_singleProj_two_om_10]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-- Evaluation $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}(\omega_{22}) =
\{h_{42}, h_{22}\}$. -/
theorem ex2_singleProj_one_two_om_11 :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) (ex2Om 1 1) =
      {ex2Traj 3 2, ex2Traj 1 2} :=
  ex2_singleProj_one_two_filter_eq fun i j ↦ by
    rw [ex2_singleProj_two_om_11]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp

/-! #### Non-commutativity, multiselector realization, and step-by-step feasibility -/

/-- Non-commutativity $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1} \neq
\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}$ of the single-set projection operators at
$H_1 = [0, 1]$ and $H_2 = [0, 2]$. -/
theorem ex2_singleProj_one_two_ne_two_one :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) ≠
      singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) := by
  intro h
  have h00 : ex2Traj 0 1 ∈
      singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha)
        (ex2Om 0 0) := by
    rw [h, ex2_singleProj_two_one_om_00]
    exact Or.inl rfl
  rw [ex2_singleProj_one_two_om_00] at h00
  simp at h00

/-- Operator-level non-commutativity of `singleProj (prefixInterval 0 3 1)` and
`singleProj (prefixInterval 0 3 2)` on `↥ex2Omega → Set ↥ex2Z`. -/
theorem ex2_not_commute_singleProj :
    ¬ Function.Commute
      (singleProj (Ω := ex2Omega) (Z := ex2Z) (prefixInterval 0 3 1))
      (singleProj (prefixInterval 0 3 2)) :=
  fun h ↦ ex2_singleProj_one_two_ne_two_one (h ex2Alpha)

/-- Ordered composition $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$ equals the family
projection $\langle \alpha \rangle_{\{H_1, H_2\}}$. -/
theorem ex2_singleProj_one_two_eq_familyProj :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) =
      familyProj {prefixInterval 0 3 1, prefixInterval 0 3 2} ex2Alpha := by
  have hchain :
      ([prefixInterval 0 3 1, prefixInterval 0 3 2] :
        List (Set (Set.Icc (0 : ℝ) 3))).IsChain (· ⊆ ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact prefixInterval_mono (by norm_num)
  have hset :
      {A : Set (Set.Icc (0 : ℝ) 3) |
        A ∈ ([prefixInterval 0 3 1, prefixInterval 0 3 2] : List (Set (Set.Icc (0 : ℝ) 3)))} =
      {prefixInterval 0 3 1, prefixInterval 0 3 2} := by
    ext A
    simp
  simpa only [iteratedProj_cons, iteratedProj_nil, hset] using
    iteratedProj_eq_familyProj_of_isChain hchain ex2Alpha

private lemma ex2_effectiveDom_singleProj_one_two :
    effectiveDom
      (singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha)) =
      Set.univ := by
  rw [effectiveDom_eq_univ_iff]
  intro ω
  obtain ⟨i, j, rfl⟩ := exists_ex2Om ω
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [ex2_singleProj_one_two_om_00]; exact ⟨ex2Traj 1 1, Or.inl rfl⟩
  · rw [ex2_singleProj_one_two_om_01]; exact ⟨ex2Traj 1 2, Or.inl rfl⟩
  · rw [ex2_singleProj_one_two_om_10]; exact ⟨ex2Traj 1 1, Or.inl rfl⟩
  · rw [ex2_singleProj_one_two_om_11]; exact ⟨ex2Traj 3 2, Or.inl rfl⟩

/-- The composition $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$ is a nonempty-valued
$\{H_1, H_2\}$-non-anticipative multiselector of `ex2Alpha`. -/
theorem ex2_singleProj_one_two_mem_nonemptyMultiselectors :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) ∈
      nonemptyMultiselectors {prefixInterval 0 3 1, prefixInterval 0 3 2} ex2Alpha := by
  have hmem := familyProj_mem_multiselectors
    {prefixInterval 0 3 1, prefixInterval 0 3 2} ex2Alpha
  rw [← ex2_singleProj_one_two_eq_familyProj, mem_multiselectors] at hmem
  exact mem_nonemptyMultiselectors.mpr ⟨hmem.1, ex2_effectiveDom_singleProj_one_two, hmem.2⟩

/-- The reverse-order composition $\langle \langle \alpha \rangle_{H_1} \rangle_{H_2}$ is NOT
$H_1$-non-anticipative, showing that applying $\langle \cdot \rangle_{H_2}$ after
$\langle \cdot \rangle_{H_1}$ destroys $H_1$-non-anticipativity. -/
theorem ex2_not_isSingleNonAnticipative_one_singleProj_two_one :
    ¬ IsSingleNonAnticipative (prefixInterval 0 3 1)
      (singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha)) := by
  intro hna₁
  have hna : IsNonAnticipativeOn {prefixInterval 0 3 1, prefixInterval 0 3 2}
      (singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha)) := by
    rw [isNonAnticipativeOn_insert, isNonAnticipativeOn_singleton]
    exact ⟨hna₁, isSingleNonAnticipative_singleProj (prefixInterval 0 3 2) _⟩
  have hle_α :
      singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) ≤
        ex2Alpha :=
    (singleProj_le _ _).trans (singleProj_le _ _)
  have hle_fam :
      singleProj (prefixInterval 0 3 2) (singleProj (prefixInterval 0 3 1) ex2Alpha) ≤
        familyProj {prefixInterval 0 3 1, prefixInterval 0 3 2} ex2Alpha :=
    le_familyProj_of_mem_multiselectors (mem_multiselectors.mpr ⟨hna, hle_α⟩)
  rw [← ex2_singleProj_one_two_eq_familyProj, multifunction_le_iff] at hle_fam
  have h00 : ex2Traj 0 1 ∈
      singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha)
        (ex2Om 0 0) :=
    hle_fam (ex2Om 0 0) (by rw [ex2_singleProj_two_one_om_00]; exact Or.inl rfl)
  rw [ex2_singleProj_one_two_om_00] at h00
  simp at h00

/-- Three-step time partition $\Delta = \{0 < 1 < 2 < 3\}$ of $[0, 3]$. -/
def ex2Partition : TimePartition 0 3 where
  steps := 3
  steps_pos := by decide
  pts := ![0, 1, 2, 3]
  pts_zero := rfl
  pts_last := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      first | (exfalso; exact absurd hij (by decide)) | norm_num

@[simp]
theorem ex2Partition_steps : ex2Partition.steps = 3 := by
  unfold ex2Partition; rfl

@[simp]
theorem ex2Partition_pts (k : Fin 4) :
    ex2Partition.pts (k.cast (by simp)) = ![(0 : ℝ), 1, 2, 3] k := by
  unfold ex2Partition; rfl

/-- First step interval $H_1 = [0, 1]$ of `ex2Partition`. -/
theorem ex2Partition_stepInterval_zero :
    ex2Partition.stepInterval ⟨0, by decide⟩ = prefixInterval 0 3 1 := by
  rw [TimePartition.stepInterval_def]
  rfl

/-- Second step interval $H_2 = [0, 2]$ of `ex2Partition`. -/
theorem ex2Partition_stepInterval_one :
    ex2Partition.stepInterval ⟨1, by decide⟩ = prefixInterval 0 3 2 := by
  rw [TimePartition.stepInterval_def]
  rfl

/-- Third (terminal) step interval $H_3 = [0, 3] = \mathrm{univ}$ of `ex2Partition`. -/
theorem ex2Partition_stepInterval_two :
    ex2Partition.stepInterval ⟨2, by decide⟩ = Set.univ :=
  ex2Partition.stepInterval_last

/-- Discrete filtration $\mathcal{H}_\Delta = \{[0, 1], [0, 2], [0, 3]\}$ of `ex2Partition`. -/
theorem ex2Partition_filtration :
    ex2Partition.filtration = {prefixInterval 0 3 1, prefixInterval 0 3 2, Set.univ} := by
  ext A
  rw [TimePartition.mem_filtration]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ex2Partition_stepInterval_zero
    · exact Or.inr (Or.inl ex2Partition_stepInterval_one)
    · exact Or.inr (Or.inr ex2Partition_stepInterval_two)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by decide⟩, ex2Partition_stepInterval_zero⟩
    · exact ⟨⟨1, by decide⟩, ex2Partition_stepInterval_one⟩
    · exact ⟨⟨2, by decide⟩, ex2Partition_stepInterval_two⟩

/-- The family projection $\langle \alpha \rangle_{\mathcal{H}_\Delta}$ for `ex2Partition` reduces
via iterated chain projection to $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$. -/
theorem ex2_familyProj_partition_filtration :
    familyProj ex2Partition.filtration ex2Alpha =
      singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) := by
  rw [ex2Partition.filtration_def,
    ← iteratedProj_ofFn_eq_familyProj ex2Partition.stepInterval_mono ex2Alpha]
  have hlist : List.ofFn ex2Partition.stepInterval =
      [prefixInterval 0 3 1, prefixInterval 0 3 2, Set.univ] := by
    change [ex2Partition.stepInterval ⟨0, by decide⟩,
      ex2Partition.stepInterval ⟨1, by decide⟩,
      ex2Partition.stepInterval ⟨2, by decide⟩] = _
    rw [ex2Partition_stepInterval_zero, ex2Partition_stepInterval_one,
      ex2Partition_stepInterval_two]
  rw [hlist, iteratedProj_cons, iteratedProj_cons, iteratedProj_cons, iteratedProj_nil,
    singleProj_univ]

/-- The iterated projection $\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$ belongs to
`nonemptyMultiselectors ex2Partition.filtration ex2Alpha`. -/
theorem ex2_singleProj_one_two_mem_nonemptyMultiselectors_partition :
    singleProj (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 2) ex2Alpha) ∈
      nonemptyMultiselectors ex2Partition.filtration ex2Alpha := by
  have hmem := familyProj_mem_multiselectors ex2Partition.filtration ex2Alpha
  rw [ex2_familyProj_partition_filtration, mem_multiselectors] at hmem
  exact mem_nonemptyMultiselectors.mpr ⟨hmem.1, ex2_effectiveDom_singleProj_one_two, hmem.2⟩

/-- Step-by-step feasibility of `(ex2Alpha, ex2Partition)` certified by the nonempty-valued
$\mathcal{H}_\Delta$-non-anticipative multiselector
$\langle \langle \alpha \rangle_{H_2} \rangle_{H_1}$. -/
theorem ex2_isStepByStepFeasible :
    IsStepByStepFeasible ex2Alpha ex2Partition :=
  (isStepByStepFeasible_iff_nonemptyMultiselectors ex2Alpha ex2Partition).mpr
    ⟨_, ex2_singleProj_one_two_mem_nonemptyMultiselectors_partition⟩

end Example2

end Papers.arxiv_2305_00306

end
