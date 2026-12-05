module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Semiconcavity for the minimum time problem in presence of time delay effects",
   arXiv:2304.13569 (v2), https://arxiv.org/abs/2304.13569, DOI:
   https://doi.org/10.3934/mcrf.2024061. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminary Definitions for Minimum-Time Control with Time Delay

Foundational definitions, history-space operators, geometric target collars, subset semiconcavity,
and control-theoretic standing hypotheses for the delayed minimum-time optimal control problem
$$
\begin{cases}
  y'(t) = f(y(t - \tau), u(t)), & t \ge 0, \\
  y(s) = x(s), & s \in [-\tau, 0].
\end{cases}
$$

## Main declarations

- **History-space evaluation and constant histories**:
  - `Papers.arxiv_2304_13569.evalAtZero`, `Papers.arxiv_2304_13569.evalAtZero_def`,
    `Papers.arxiv_2304_13569.evalAtZero_of_nonneg`,
    `Papers.arxiv_2304_13569.evalAtZero_of_neg`,
    `Papers.arxiv_2304_13569.norm_evalAtZero_le`,
    `Papers.arxiv_2304_13569.dist_evalAtZero_le`,
    `Papers.arxiv_2304_13569.lipschitzWith_evalAtZero`,
    `Papers.arxiv_2304_13569.continuous_evalAtZero`.
  - `Papers.arxiv_2304_13569.constHistory`, `Papers.arxiv_2304_13569.constHistory_def`,
    `Papers.arxiv_2304_13569.constHistory_apply`,
    `Papers.arxiv_2304_13569.evalAtZero_constHistory`,
    `Papers.arxiv_2304_13569.norm_constHistory`,
    `Papers.arxiv_2304_13569.norm_history_eq_sSup`.
- **Target collar and distance positivity**:
  - `Papers.arxiv_2304_13569.targetCollar`, `Papers.arxiv_2304_13569.targetCollar_def`,
    `Papers.arxiv_2304_13569.mem_targetCollar_iff`,
    `Papers.arxiv_2304_13569.isOpen_targetCollar`,
    `Papers.arxiv_2304_13569.targetCollar_mono`,
    `Papers.arxiv_2304_13569.targetCollar_min`,
    `Papers.arxiv_2304_13569.subset_targetCollar`,
    `Papers.arxiv_2304_13569.notMem_of_infDist_pos`,
    `Papers.arxiv_2304_13569.infDist_pos_of_notMem`,
    `Papers.arxiv_2304_13569.nonempty_targetCollar_diff`.
- **Semiconcavity and interior sphere condition**:
  - `Papers.arxiv_2304_13569.IsSemiconcaveOnSet`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_def`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_iff`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_iff_isBounded`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_const`,
    `Papers.arxiv_2304_13569.IsSemiconcaveOnSet.subset`.
  - `Papers.arxiv_2304_13569.HasCollarSemiconcaveDist`,
    `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_def`,
    `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_iff`,
    `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_iff_mem_collar`.
  - `Papers.arxiv_2304_13569.HasInteriorSphereCondition`,
    `Papers.arxiv_2304_13569.hasInteriorSphereCondition_def`,
    `Papers.arxiv_2304_13569.hasInteriorSphereCondition_iff`,
    `Papers.arxiv_2304_13569.hasInteriorSphereCondition_closedBall`,
    `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_of_interiorSphere`,
    `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_closedBall`.
- **Admissible controls, Lipschitz histories, delayed trajectories, and standing hypotheses**:
  - `Papers.arxiv_2304_13569.IsAdmissibleControl`,
    `Papers.arxiv_2304_13569.isAdmissibleControl_def`,
    `Papers.arxiv_2304_13569.isAdmissibleControl_iff`,
    `Papers.arxiv_2304_13569.isAdmissibleControl_const`,
    `Papers.arxiv_2304_13569.IsAdmissibleControl.shift`,
    `Papers.arxiv_2304_13569.IsAdmissibleControl.comp_mul_nonneg`.
  - `Papers.arxiv_2304_13569.lipHistorySet`, `Papers.arxiv_2304_13569.lipHistorySet_def`,
    `Papers.arxiv_2304_13569.mem_lipHistorySet_iff`,
    `Papers.arxiv_2304_13569.lipHistorySet_mono`,
    `Papers.arxiv_2304_13569.constHistory_mem_lipHistorySet`,
    `Papers.arxiv_2304_13569.mem_lipHistorySet_add`,
    `Papers.arxiv_2304_13569.mem_lipHistorySet_sub`,
    `Papers.arxiv_2304_13569.mem_lipHistorySet_neg`,
    `Papers.arxiv_2304_13569.mem_lipHistorySet_smul`.
  - `Papers.arxiv_2304_13569.IsDelayedTrajectory`,
    `Papers.arxiv_2304_13569.isDelayedTrajectory_def`,
    `Papers.arxiv_2304_13569.isDelayedTrajectory_iff`,
    `Papers.arxiv_2304_13569.IsDelayedTrajectory.eval_zero`.
  - `Papers.arxiv_2304_13569.IsBoundedLipschitzDynamics`,
    `Papers.arxiv_2304_13569.isBoundedLipschitzDynamics_def`,
    `Papers.arxiv_2304_13569.isBoundedLipschitzDynamics_iff`,
    `Papers.arxiv_2304_13569.IsBoundedLipschitzDynamics.mono_M`.
  - `Papers.arxiv_2304_13569.IsUniformlyC11InState`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_def`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_iff`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_of_lipschitz_fderiv`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_of_closedBall_lipschitz_fderiv`.
  - `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_def`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_iff`,
    `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.differentiable`,
    `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.exists_local_lipschitz`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_of_lipschitz_fderiv`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_of_const_in_state`,
    `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.exists_closedBall_lipschitz`,
    `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.isUniformlyC11InState`.
  - `Papers.arxiv_2304_13569.IsUniformlyScalarSemiconcaveInState`,
    `Papers.arxiv_2304_13569.isUniformlyScalarSemiconcaveInState_def`,
    `Papers.arxiv_2304_13569.isUniformlyScalarSemiconcaveInState_iff`,
    `Papers.arxiv_2304_13569.isUniformlyScalarSemiconcaveInState_of_c11`.
  - `Papers.arxiv_2304_13569.HasPetrovCondition`,
    `Papers.arxiv_2304_13569.hasPetrovCondition_def`,
    `Papers.arxiv_2304_13569.hasPetrovCondition_iff`,
    `Papers.arxiv_2304_13569.HasPetrovCondition.exists_control_inner`,
    `Papers.arxiv_2304_13569.HasPetrovCondition.mu_le_M`,
    `Papers.arxiv_2304_13569.HasPetrovCondition.mu_le_M_of_isBounded`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 2: target collar $\mathcal{K}_\rho$
  (`Papers.arxiv_2304_13569.targetCollar`), uniform norm on $C([-\tau, 0]; \mathbb{R}^n)$
  (`Papers.arxiv_2304_13569.norm_history_eq_sSup`), and Definitions 2.1 and 2.2
  (`Papers.arxiv_2304_13569.IsSemiconcaveOnSet`).
- Section 2.1: admissible controls
  (`Papers.arxiv_2304_13569.IsAdmissibleControl`), Carathéodory delayed trajectories
  (`Papers.arxiv_2304_13569.IsDelayedTrajectory`), Hypothesis $(H_1)$
  (`Papers.arxiv_2304_13569.IsBoundedLipschitzDynamics`), Hypothesis $(H_3)$
  (`main.tex:141`,
  `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`, together with constructors
  `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_of_lipschitz_fderiv` and
  `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_of_const_in_state`, and
  `Papers.arxiv_2304_13569.IsUniformlyScalarSemiconcaveInState`), and Hypothesis $(H_4)$
  (`Papers.arxiv_2304_13569.HasPetrovCondition`).
- Section 3: $\bar{M}$-Lipschitz initial history class $\mathrm{Lip}_{\bar{M}}([-\tau, 0]; E)$
  (`Papers.arxiv_2304_13569.lipHistorySet`).
- Section 4: uniform collar distance semiconcavity
  (`Papers.arxiv_2304_13569.HasCollarSemiconcaveDist`), interior sphere sufficiency
  (`Papers.arxiv_2304_13569.HasInteriorSphereCondition`,
  `Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_of_interiorSphere`), and local uniform
  $C^{1,1}$ midpoint bound in state (`Papers.arxiv_2304_13569.IsUniformlyC11InState`),
  derived from Hypothesis $(H_3)$ on proper normed spaces via
  `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.exists_closedBall_lipschitz`,
  `Papers.arxiv_2304_13569.isUniformlyC11InState_of_closedBall_lipschitz_fderiv`, and
  `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.isUniformlyC11InState`.

## Formalization Notes

In `arXiv:2304.13569v2` (`main.tex:576-591`), Section 4 derives
the uniform collar inequality `\label{dk}` from semiconcavity of $d_{\mathcal{K}}$ on
$\mathbb{R}^n \setminus \mathring{\mathcal{K}}$, although chords with endpoints
and midpoint outside $\mathring{\mathcal{K}}$ need not remain inside a convex subset of
$\mathbb{R}^n \setminus \mathring{\mathcal{K}}$;
`Papers.arxiv_2304_13569.HasCollarSemiconcaveDist` formalizes `\label{dk}` directly and
`Papers.arxiv_2304_13569.hasCollarSemiconcaveDist_of_interiorSphere` establishes it
unconditionally for compact targets satisfying an interior sphere condition.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### History-Space Evaluation at Zero and Uniform Norm Bridge -/

section HistorySpace

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise evaluation of a continuous initial history `x : C(Set.Icc (-τ) 0, E)` at `0`,
returning `0` when `τ < 0` so that the interval `Set.Icc (-τ) 0` is empty. -/
noncomputable def evalAtZero {τ : ℝ} (x : C(Set.Icc (-τ) 0, E)) : E :=
  if h : (0 : ℝ) ∈ Set.Icc (-τ) 0 then x ⟨0, h⟩ else 0

theorem evalAtZero_def {τ : ℝ} (x : C(Set.Icc (-τ) 0, E)) :
    evalAtZero x = if h : (0 : ℝ) ∈ Set.Icc (-τ) 0 then x ⟨0, h⟩ else 0 :=
  rfl

/-- For `0 ≤ τ`, `evalAtZero x` evaluates the history `x` at `0 ∈ [-τ, 0]`. -/
@[simp, grind =]
theorem evalAtZero_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : C(Set.Icc (-τ) 0, E)) :
    evalAtZero x = x ⟨0, Set.right_mem_Icc.2 (neg_nonpos.mpr hτ)⟩ := by
  rw [evalAtZero_def, dite_eq_left_of_eq_true (eq_true (Set.right_mem_Icc.2 (neg_nonpos.mpr hτ)))]

/-- For `τ < 0`, the history domain `[-τ, 0]` is empty and `evalAtZero x = 0`. -/
theorem evalAtZero_of_neg {τ : ℝ} (hτ : τ < 0) (x : C(Set.Icc (-τ) 0, E)) :
    evalAtZero x = 0 := by
  have hnot : (0 : ℝ) ∉ Set.Icc (-τ) 0 := by simp [hτ]
  rw [evalAtZero_def, dite_eq_right_of_eq_false (eq_false hnot)]

@[simp, grind =]
theorem evalAtZero_zero {τ : ℝ} : evalAtZero (0 : C(Set.Icc (-τ) 0, E)) = 0 := by
  rw [evalAtZero_def]; split_ifs <;> rfl

@[simp, grind =]
theorem evalAtZero_add {τ : ℝ} (x y : C(Set.Icc (-τ) 0, E)) :
    evalAtZero (x + y) = evalAtZero x + evalAtZero y := by
  rw [evalAtZero_def, evalAtZero_def, evalAtZero_def]
  split_ifs with h
  · rfl
  · exact (add_zero 0).symm

@[simp, grind =]
theorem evalAtZero_neg {τ : ℝ} (x : C(Set.Icc (-τ) 0, E)) :
    evalAtZero (-x) = -evalAtZero x := by
  rw [evalAtZero_def, evalAtZero_def]
  split_ifs with h
  · rfl
  · exact neg_zero.symm

@[simp, grind =]
theorem evalAtZero_sub {τ : ℝ} (x y : C(Set.Icc (-τ) 0, E)) :
    evalAtZero (x - y) = evalAtZero x - evalAtZero y := by
  rw [sub_eq_add_neg, evalAtZero_add, evalAtZero_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem evalAtZero_smul {R : Type*} [SMulZeroClass R E] [ContinuousConstSMul R E]
    {τ : ℝ} (c : R) (x : C(Set.Icc (-τ) 0, E)) :
    evalAtZero (c • x) = c • evalAtZero x := by
  rw [evalAtZero_def, evalAtZero_def]
  split_ifs with h
  · rfl
  · exact (smul_zero c).symm

/-- Evaluation at `0` is norm-nonexpansive on `C(Set.Icc (-τ) 0, E)`. -/
theorem norm_evalAtZero_le {τ : ℝ} (x : C(Set.Icc (-τ) 0, E)) : ‖evalAtZero x‖ ≤ ‖x‖ := by
  rw [evalAtZero_def]
  split_ifs with h
  · exact ContinuousMap.norm_coe_le_norm x ⟨0, h⟩
  · simp

/-- Evaluation at `0` is distance-nonexpansive on `C(Set.Icc (-τ) 0, E)`. -/
theorem dist_evalAtZero_le {τ : ℝ} (x y : C(Set.Icc (-τ) 0, E)) :
    dist (evalAtZero x) (evalAtZero y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← evalAtZero_sub]; exact norm_evalAtZero_le (x - y)

/-- Evaluation at `0` is `1`-Lipschitz on `C(Set.Icc (-τ) 0, E)`. -/
theorem lipschitzWith_evalAtZero {τ : ℝ} : LipschitzWith 1 (evalAtZero (τ := τ) (E := E)) :=
  LipschitzWith.mk_one dist_evalAtZero_le

/-- Evaluation at `0` is continuous on `C(Set.Icc (-τ) 0, E)`. -/
theorem continuous_evalAtZero {τ : ℝ} : Continuous (evalAtZero (τ := τ) (E := E)) :=
  lipschitzWith_evalAtZero.continuous

/-- The constant history in `C(Set.Icc (-τ) 0, E)` taking value `z` at every time `s ∈ [-τ, 0]`. -/
def constHistory (τ : ℝ) (z : E) : C(Set.Icc (-τ) 0, E) :=
  ContinuousMap.const (Set.Icc (-τ) 0) z

theorem constHistory_def (τ : ℝ) (z : E) :
    constHistory τ z = ContinuousMap.const (Set.Icc (-τ) 0) z := rfl

@[simp, grind =]
theorem constHistory_apply (τ : ℝ) (z : E) (s : Set.Icc (-τ) 0) : constHistory τ z s = z := rfl

/-- Evaluating a constant history at `0` recovers `z` whenever `0 ≤ τ`. -/
@[grind =]
theorem evalAtZero_constHistory {τ : ℝ} (hτ : 0 ≤ τ) (z : E) :
    evalAtZero (constHistory τ z) = z := by simp [hτ]

/-- For `0 ≤ τ`, the uniform norm of `constHistory τ z` equals `‖z‖`. -/
@[simp, grind =]
theorem norm_constHistory {τ : ℝ} (hτ : 0 ≤ τ) (z : E) : ‖constHistory τ z‖ = ‖z‖ := by
  have s₀ : Set.Icc (-τ) 0 := ⟨0, Set.right_mem_Icc.2 (neg_nonpos.mpr hτ)⟩
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun _ ↦ le_rfl
  · simpa using ContinuousMap.norm_coe_le_norm (constHistory τ z) s₀

@[simp, grind =]
theorem constHistory_zero (τ : ℝ) : constHistory τ (0 : E) = 0 := by ext; rfl

theorem constHistory_add (τ : ℝ) (z₁ z₂ : E) :
    constHistory τ (z₁ + z₂) = constHistory τ z₁ + constHistory τ z₂ := by ext; rfl

theorem constHistory_neg (τ : ℝ) (z : E) :
    constHistory τ (-z) = -constHistory τ z := by ext; rfl

theorem constHistory_sub (τ : ℝ) (z₁ z₂ : E) :
    constHistory τ (z₁ - z₂) = constHistory τ z₁ - constHistory τ z₂ := by ext; rfl

theorem constHistory_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (τ : ℝ) (c : R) (z : E) : constHistory τ (c • z) = c • constHistory τ z := by ext; rfl

/-- For `0 ≤ τ`, the Banach-space norm on `C(Set.Icc (-τ) 0, E)` coincides with the supremum
$\sup_{s \in [-\tau, 0]} \lVert x(s) \rVert$. -/
theorem norm_history_eq_sSup {τ : ℝ} (hτ : 0 ≤ τ) (x : C(Set.Icc (-τ) 0, E)) :
    ‖x‖ = sSup ((fun s : Set.Icc (-τ) 0 ↦ ‖x s‖) '' Set.univ) := by
  let s₀ : Set.Icc (-τ) 0 := ⟨0, Set.right_mem_Icc.2 (neg_nonpos.mpr hτ)⟩
  have hne : ((fun s : Set.Icc (-τ) 0 ↦ ‖x s‖) '' Set.univ).Nonempty :=
    ⟨‖x s₀‖, s₀, Set.mem_univ s₀, rfl⟩
  have hbdd : BddAbove ((fun s : Set.Icc (-τ) 0 ↦ ‖x s‖) '' Set.univ) :=
    ⟨‖x‖, fun _ ⟨s, _, hs⟩ ↦ hs ▸ ContinuousMap.norm_coe_le_norm x s⟩
  apply le_antisymm
  · have hs₀_le : 0 ≤ sSup ((fun s : Set.Icc (-τ) 0 ↦ ‖x s‖) '' Set.univ) :=
      (norm_nonneg (x s₀)).trans (le_csSup hbdd ⟨s₀, Set.mem_univ s₀, rfl⟩)
    exact (ContinuousMap.norm_le x hs₀_le).mpr fun s ↦ le_csSup hbdd ⟨s, Set.mem_univ s, rfl⟩
  · exact csSup_le hne fun _ ⟨s, _, hs⟩ ↦ hs ▸ ContinuousMap.norm_coe_le_norm x s

end HistorySpace

/-! ### Target Collar $\mathcal{K}_\rho$ and Distance Helpers -/

section TargetCollar

variable {E : Type*} [PseudoMetricSpace E]

/-- The open $\rho$-collar $\mathcal{K}_\rho = \{z \in E : d_K(z) < \rho\}$ around a target set
`K : Set E`, defined via `Metric.infDist`. -/
def targetCollar (K : Set E) (ρ : ℝ) : Set E := {z | Metric.infDist z K < ρ}

theorem targetCollar_def (K : Set E) (ρ : ℝ) :
    targetCollar K ρ = {z | Metric.infDist z K < ρ} := rfl

@[simp, grind =]
theorem mem_targetCollar_iff {K : Set E} {ρ : ℝ} {z : E} :
    z ∈ targetCollar K ρ ↔ Metric.infDist z K < ρ := Iff.rfl

/-- The target collar `targetCollar K ρ` is an open subset of `E`. -/
theorem isOpen_targetCollar (K : Set E) (ρ : ℝ) : IsOpen (targetCollar K ρ) :=
  isOpen_lt (Metric.continuous_infDist_pt K) continuous_const

/-- Monotonicity of `targetCollar K ρ` with respect to the collar radius `ρ`. -/
theorem targetCollar_mono {K : Set E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    targetCollar K ρ₁ ⊆ targetCollar K ρ₂ := fun _ hz ↦ lt_of_lt_of_le hz hρ

/-- Intersection of two collars around `K` equals the collar of radius `min ρ₁ ρ₂`. -/
theorem targetCollar_min (K : Set E) (ρ₁ ρ₂ : ℝ) :
    targetCollar K (min ρ₁ ρ₂) = targetCollar K ρ₁ ∩ targetCollar K ρ₂ := by
  ext z; simp [lt_min_iff]

/-- Every target `K` is contained in its open collar `targetCollar K ρ` whenever `0 < ρ`. -/
theorem subset_targetCollar {K : Set E} {ρ : ℝ} (hρ : 0 < ρ) : K ⊆ targetCollar K ρ :=
  fun _ hz ↦ mem_targetCollar_iff.mpr ((Metric.infDist_zero_of_mem hz).trans_lt hρ)

/-- Any point at strictly positive infimal distance from `K` lies outside `K`. -/
theorem notMem_of_infDist_pos {K : Set E} {z : E} (h : 0 < Metric.infDist z K) : z ∉ K :=
  fun hz ↦ (Metric.infDist_zero_of_mem hz).not_gt h

/-- For a nonempty closed target `K`, any point outside `K` has strictly positive distance to
`K`. -/
theorem infDist_pos_of_notMem {K : Set E} (hKc : IsClosed K) (hKne : K.Nonempty)
    {z : E} (hz : z ∉ K) : 0 < Metric.infDist z K :=
  (hKc.notMem_iff_infDist_pos hKne).mp hz

end TargetCollar

section NonemptyCollarDiff

/-- In any nontrivial real normed space, the punctured collar `targetCollar K σ \ K` is nonempty
whenever `K` is nonempty and bounded and `0 < σ`. -/
theorem nonempty_targetCollar_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K : Set E} (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K)
    {σ : ℝ} (hσ : 0 < σ) : (targetCollar K σ \ K).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hKne
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨R, hR⟩ := hKbdd.subset_closedBall z₀
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ z₀ + t • v ∈ K}
  have h0S : (0 : ℝ) ∈ S := by simp [S, hz₀]
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := by
    refine ⟨max R 0 / ‖v‖, fun t ht ↦ ?_⟩
    have hdist : dist (z₀ + t • v) z₀ ≤ R := Metric.mem_closedBall.mp (hR ht.2)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hdist
    exact (le_div_iff₀ hv_pos).mpr (hdist.trans (le_max_left R 0))
  let tStar : ℝ := sSup S
  have htStar_nonneg : 0 ≤ tStar := le_csSup hSbdd h0S
  let δ : ℝ := σ / (2 * ‖v‖)
  have hδ_pos : 0 < δ := div_pos hσ (mul_pos two_pos hv_pos)
  obtain ⟨tIn, htInS, htIn_gt⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self tStar hδ_pos)
  have htIn_le : tIn ≤ tStar := le_csSup hSbdd htInS
  let tOut : ℝ := tStar + δ
  have htOut_notMem : z₀ + tOut • v ∉ K := by
    intro hmem
    have htOutS : tOut ∈ S := ⟨by linarith, hmem⟩
    linarith [le_csSup hSbdd htOutS]
  refine ⟨z₀ + tOut • v, ⟨?_, htOut_notMem⟩⟩
  rw [mem_targetCollar_iff]
  have hle : Metric.infDist (z₀ + tOut • v) K ≤ dist (z₀ + tOut • v) (z₀ + tIn • v) :=
    Metric.infDist_le_dist_of_mem htInS.2
  have hdist_lt : dist (z₀ + tOut • v) (z₀ + tIn • v) < σ := by
    have hdiff : z₀ + tOut • v - (z₀ + tIn • v) = (tOut - tIn) • v := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hsub_lt : tOut - tIn < 2 * δ := by linarith
    calc (tOut - tIn) * ‖v‖ < (2 * δ) * ‖v‖ := mul_lt_mul_of_pos_right hsub_lt hv_pos
      _ = σ := by
        dsimp [δ]
        field_simp [hv_pos.ne']
  exact hle.trans_lt hdist_lt

end NonemptyCollarDiff

/-! ### Semiconcavity on Subsets and Collar Distance Semiconcavity -/

section Semiconcavity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued functional `v : E → ℝ` is semiconcave on `S : Set E` if `v` is continuous on `S`
and for every convex set `K` whose closure is compact and contained in `S`, there exists `c > 0`
such that `v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2` whenever `x`, `x + h`, and `x - h`
belong to `K`.

Specializing `E` to `EuclideanSpace ℝ (Fin n)` models semiconcavity on subsets of $\mathbb{R}^n$,
and specializing `E` to `C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin n))` models uniform-norm
semiconcavity on subsets of the history space $C([-\tau, 0]; \mathbb{R}^n)$. -/
def IsSemiconcaveOnSet (S : Set E) (v : E → ℝ) : Prop :=
  ContinuousOn v S ∧
    ∀ K, Convex ℝ K → IsCompact (closure K) → closure K ⊆ S →
      ∃ c > 0, ∀ x h, x ∈ K → x + h ∈ K → x - h ∈ K →
        v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2

theorem isSemiconcaveOnSet_def (S : Set E) (v : E → ℝ) :
    IsSemiconcaveOnSet S v =
      (ContinuousOn v S ∧
        ∀ K, Convex ℝ K → IsCompact (closure K) → closure K ⊆ S →
          ∃ c > 0, ∀ x h, x ∈ K → x + h ∈ K → x - h ∈ K →
            v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem isSemiconcaveOnSet_iff {S : Set E} {v : E → ℝ} :
    IsSemiconcaveOnSet S v ↔
      ContinuousOn v S ∧
        ∀ K, Convex ℝ K → IsCompact (closure K) → closure K ⊆ S →
          ∃ c > 0, ∀ x h, x ∈ K → x + h ∈ K → x - h ∈ K →
            v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2 := Iff.rfl

theorem IsSemiconcaveOnSet.continuousOn {S : Set E} {v : E → ℝ}
    (hv : IsSemiconcaveOnSet S v) : ContinuousOn v S := hv.1

theorem IsSemiconcaveOnSet.exists_bound {S : Set E} {v : E → ℝ}
    (hv : IsSemiconcaveOnSet S v) {K : Set E} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact (closure K)) (hKS : closure K ⊆ S) :
    ∃ c > 0, ∀ x h, x ∈ K → x + h ∈ K → x - h ∈ K →
      v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2 := hv.2 K hKconv hKcomp hKS

/-- Any constant function is semiconcave on any subset `S : Set E`. -/
theorem isSemiconcaveOnSet_const (S : Set E) (c₀ : ℝ) :
    IsSemiconcaveOnSet S (fun _ ↦ c₀) := by
  refine ⟨continuousOn_const, fun _ _ _ _ ↦ ⟨1, one_pos, fun _ h _ _ _ ↦ ?_⟩⟩
  have hsq : 0 ≤ 1 * ‖h‖ ^ 2 := by positivity
  linarith

/-- Semiconcavity is preserved under restriction to a smaller subset `S' ⊆ S`. -/
theorem IsSemiconcaveOnSet.subset {S S' : Set E} {v : E → ℝ}
    (hv : IsSemiconcaveOnSet S v) (hsub : S' ⊆ S) : IsSemiconcaveOnSet S' v :=
  ⟨hv.continuousOn.mono hsub, fun _ hconv hcomp hKS' ↦
    hv.exists_bound hconv hcomp (hKS'.trans hsub)⟩

/-- In a proper real normed space (such as $\mathbb{R}^n$), `IsSemiconcaveOnSet S v` is
equivalent to continuity on `S` together with the quadratic second-difference bound on every
bounded convex set `K` with `closure K ⊆ S`. -/
theorem isSemiconcaveOnSet_iff_isBounded [ProperSpace E] {S : Set E} {v : E → ℝ} :
    IsSemiconcaveOnSet S v ↔
      ContinuousOn v S ∧
        ∀ K, Convex ℝ K → Bornology.IsBounded K → closure K ⊆ S →
          ∃ c > 0, ∀ x h, x ∈ K → x + h ∈ K → x - h ∈ K →
            v (x + h) + v (x - h) - 2 * v x ≤ c * ‖h‖ ^ 2 := by
  rw [isSemiconcaveOnSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hKconv hKbdd hKS ↦ ?_, fun h K hKconv hKcomp hKS ↦
    h K hKconv (hKcomp.isBounded.subset subset_closure) hKS⟩
  obtain ⟨R, hR⟩ := hKbdd.subset_closedBall (0 : E)
  exact h K hKconv ((isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
    (closure_minimal hR Metric.isClosed_closedBall)) hKS

/-- Uniform midpoint semiconcavity of the distance function `Metric.infDist · K` on a collar
`targetCollar K r \ interior K`: there exist `r > 0` and `c > 0` such that whenever `z₁` and `z₂`
belong to `targetCollar K r \ interior K` and their midpoint `(1 / 2 : ℝ) • (z₁ + z₂)` lies
outside `interior K`,
`Metric.infDist z₁ K + Metric.infDist z₂ K - 2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤
c * ‖z₁ - z₂‖ ^ 2`. -/
def HasCollarSemiconcaveDist (K : Set E) : Prop :=
  ∃ r > 0, ∃ c > 0,
    ∀ z₁ ∈ targetCollar K r \ interior K, ∀ z₂ ∈ targetCollar K r \ interior K,
      ((1 / 2 : ℝ) • (z₁ + z₂)) ∉ interior K →
        Metric.infDist z₁ K + Metric.infDist z₂ K -
          2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c * ‖z₁ - z₂‖ ^ 2

theorem hasCollarSemiconcaveDist_def (K : Set E) :
    HasCollarSemiconcaveDist K =
      (∃ r > 0, ∃ c > 0,
        ∀ z₁ ∈ targetCollar K r \ interior K, ∀ z₂ ∈ targetCollar K r \ interior K,
          ((1 / 2 : ℝ) • (z₁ + z₂)) ∉ interior K →
            Metric.infDist z₁ K + Metric.infDist z₂ K -
              2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c * ‖z₁ - z₂‖ ^ 2) := rfl

@[simp, grind =]
theorem hasCollarSemiconcaveDist_iff {K : Set E} :
    HasCollarSemiconcaveDist K ↔
      ∃ r > 0, ∃ c > 0,
        ∀ z₁ ∈ targetCollar K r \ interior K, ∀ z₂ ∈ targetCollar K r \ interior K,
          ((1 / 2 : ℝ) • (z₁ + z₂)) ∉ interior K →
            Metric.infDist z₁ K + Metric.infDist z₂ K -
              2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c * ‖z₁ - z₂‖ ^ 2 := Iff.rfl

/-- Equivalence between `HasCollarSemiconcaveDist K` and restricting the midpoint
`(1 / 2 : ℝ) • (z₁ + z₂)` to `targetCollar K r \ interior K` (matching `\eqref{dk}` in
`arXiv:2304.13569v2`). -/
theorem hasCollarSemiconcaveDist_iff_mem_collar {K : Set E} :
    HasCollarSemiconcaveDist K ↔
      ∃ r > 0, ∃ c > 0,
        ∀ z₁ ∈ targetCollar K r \ interior K, ∀ z₂ ∈ targetCollar K r \ interior K,
          ((1 / 2 : ℝ) • (z₁ + z₂)) ∈ targetCollar K r \ interior K →
            Metric.infDist z₁ K + Metric.infDist z₂ K -
              2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c * ‖z₁ - z₂‖ ^ 2 := by
  rw [hasCollarSemiconcaveDist_iff]
  refine ⟨fun ⟨r, hr, c, hc, h⟩ ↦ ⟨r, hr, c, hc, fun z₁ hz₁ z₂ hz₂ hm ↦ h z₁ hz₁ z₂ hz₂ hm.2⟩,
    fun ⟨r, hr, c, hc, h⟩ ↦ ⟨r, hr, c, hc, fun z₁ hz₁ z₂ hz₂ hm_not_int ↦ ?_⟩⟩
  by_cases hm_col : (1 / 2 : ℝ) • (z₁ + z₂) ∈ targetCollar K r
  · exact h z₁ hz₁ z₂ hz₂ ⟨hm_col, hm_not_int⟩
  · have hd₁ : Metric.infDist z₁ K < r := mem_targetCollar_iff.mp hz₁.1
    have hd₂ : Metric.infDist z₂ K < r := mem_targetCollar_iff.mp hz₂.1
    have hdm : r ≤ Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K := by
      simpa [mem_targetCollar_iff] using hm_col
    have hsq : 0 ≤ c * ‖z₁ - z₂‖ ^ 2 := by positivity
    linarith

end Semiconcavity

section InteriorSphereDef

variable {E : Type*} [PseudoMetricSpace E]

/-- A set `K : Set E` satisfies the interior sphere condition of radius `R > 0` if every point
`z ∈ K` belongs to a closed ball `Metric.closedBall w R` completely contained in `K`. -/
def HasInteriorSphereCondition (K : Set E) (R : ℝ) : Prop :=
  0 < R ∧ ∀ z ∈ K, ∃ w, z ∈ Metric.closedBall w R ∧ Metric.closedBall w R ⊆ K

theorem hasInteriorSphereCondition_def (K : Set E) (R : ℝ) :
    HasInteriorSphereCondition K R =
      (0 < R ∧ ∀ z ∈ K, ∃ w, z ∈ Metric.closedBall w R ∧ Metric.closedBall w R ⊆ K) := rfl

@[simp, grind =]
theorem hasInteriorSphereCondition_iff {K : Set E} {R : ℝ} :
    HasInteriorSphereCondition K R ↔
      0 < R ∧ ∀ z ∈ K, ∃ w, z ∈ Metric.closedBall w R ∧ Metric.closedBall w R ⊆ K := Iff.rfl

theorem HasInteriorSphereCondition.R_pos {K : Set E} {R : ℝ}
    (h : HasInteriorSphereCondition K R) : 0 < R := h.1

theorem HasInteriorSphereCondition.exists_closedBall {K : Set E} {R : ℝ}
    (h : HasInteriorSphereCondition K R) {z : E} (hz : z ∈ K) :
    ∃ w, z ∈ Metric.closedBall w R ∧ Metric.closedBall w R ⊆ K := h.2 z hz

/-- Every closed ball `Metric.closedBall z₀ R` of radius `R > 0` satisfies the interior sphere
condition of radius `R`. -/
theorem hasInteriorSphereCondition_closedBall (z₀ : E) {R : ℝ} (hR : 0 < R) :
    HasInteriorSphereCondition (Metric.closedBall z₀ R) R :=
  ⟨hR, fun _ hz ↦ ⟨z₀, hz, Set.Subset.rfl⟩⟩

end InteriorSphereDef

section InteriorSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma infDist_le_norm_sub_radius {K : Set E} {w z : E} {R : ℝ}
    (hR : 0 < R) (hwK : Metric.closedBall w R ⊆ K) (hz : R ≤ ‖z - w‖) :
    Metric.infDist z K ≤ ‖z - w‖ - R := by
  have hnorm_pos : 0 < ‖z - w‖ := hR.trans_le hz
  let q : E := w + (R / ‖z - w‖) • (z - w)
  have hq_ball : q ∈ Metric.closedBall w R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hq_sub : q - w = (R / ‖z - w‖) • (z - w) := add_sub_cancel_left w _
    rw [hq_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le hnorm_pos.le),
      div_mul_cancel₀ R hnorm_pos.ne']
  have hzq : z - q = (1 - R / ‖z - w‖) • (z - w) := by
    dsimp [q]
    module
  have hdiv_le : R / ‖z - w‖ ≤ 1 := (div_le_one hnorm_pos).mpr hz
  calc Metric.infDist z K ≤ dist z q := Metric.infDist_le_dist_of_mem (hwK hq_ball)
    _ = ‖z - q‖ := dist_eq_norm z q
    _ = (1 - R / ‖z - w‖) * ‖z - w‖ := by
      rw [hzq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
    _ = ‖z - w‖ - R := by
      rw [sub_mul, one_mul, div_mul_cancel₀ R hnorm_pos.ne']

/-- Every nonempty compact target `K` in a real inner product space satisfying the interior sphere
condition of radius `R > 0` enjoys uniform collar distance semiconcavity
(`HasCollarSemiconcaveDist K`), with collar constant `1 / (4 * R)`. -/
theorem hasCollarSemiconcaveDist_of_interiorSphere {K : Set E} {R : ℝ}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hsph : HasInteriorSphereCondition K R) :
    HasCollarSemiconcaveDist K := by
  have hR : 0 < R := hsph.R_pos
  refine ⟨1, one_pos, 1 / (4 * R), by positivity, fun z₁ hz₁ z₂ hz₂ hm_not_int ↦ ?_⟩
  let m : E := (1 / 2 : ℝ) • (z₁ + z₂)
  obtain ⟨π, hπK, hπdist⟩ := hKcomp.exists_infDist_eq_dist hKne m
  obtain ⟨w, hπw, hwK⟩ := hsph.exists_closedBall hπK
  have hball_int : Metric.ball w R ⊆ interior K :=
    interior_maximal (Metric.ball_subset_closedBall.trans hwK) Metric.isOpen_ball
  have h_out : ∀ z : E, z ∉ interior K → R ≤ ‖z - w‖ := fun z hz ↦ by
    have hz_ball : z ∉ Metric.ball w R := fun hb ↦ hz (hball_int hb)
    simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  let a : E := z₁ - w
  let b : E := z₂ - w
  have ha : R ≤ ‖a‖ := h_out z₁ hz₁.2
  have hb : R ≤ ‖b‖ := h_out z₂ hz₂.2
  have hm_norm : R ≤ ‖m - w‖ := h_out m hm_not_int
  have hm_eq : m - w = (1 / 2 : ℝ) • (a + b) := by
    dsimp [m, a, b]
    module
  have hm_ab : ‖a + b‖ = 2 * ‖m - w‖ := by
    rw [hm_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hab_ge : 2 * R ≤ ‖a + b‖ := by linarith
  have hz₁_dist : Metric.infDist z₁ K ≤ ‖a‖ - R :=
    infDist_le_norm_sub_radius hR hwK ha
  have hz₂_dist : Metric.infDist z₂ K ≤ ‖b‖ - R :=
    infDist_le_norm_sub_radius hR hwK hb
  have hm_dist : ‖m - w‖ - R ≤ Metric.infDist m K := by
    have htri : dist m w ≤ dist m π + dist π w := dist_triangle m π w
    have hπw' : dist π w ≤ R := Metric.mem_closedBall.mp hπw
    rw [← hπdist, dist_eq_norm] at htri
    linarith
  have hdiff_ab : a - b = z₁ - z₂ := sub_sub_sub_cancel_right z₁ z₂ w
  have hpar : ‖a + b‖ * ‖a + b‖ + ‖a - b‖ * ‖a - b‖ = 2 * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) :=
    parallelogram_law_with_norm_mul ℝ a b
  have htri_ab : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hquad : (4 * R) * (‖a‖ + ‖b‖ - ‖a + b‖) ≤ ‖z₁ - z₂‖ ^ 2 := by
    rw [← hdiff_ab]
    have hsq : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg (‖a‖ - ‖b‖)
    have hprod : 0 ≤ (‖a‖ + ‖b‖ + ‖a + b‖ - 4 * R) * (‖a‖ + ‖b‖ - ‖a + b‖) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hmain : ‖a‖ + ‖b‖ - ‖a + b‖ ≤ 1 / (4 * R) * ‖z₁ - z₂‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  change Metric.infDist z₁ K + Metric.infDist z₂ K - 2 * Metric.infDist m K ≤
    1 / (4 * R) * ‖z₁ - z₂‖ ^ 2
  linarith

/-- In a proper real inner product space (such as `EuclideanSpace ℝ (Fin n)`), every closed ball
`Metric.closedBall z₀ R` of positive radius `R > 0` satisfies `HasCollarSemiconcaveDist`. -/
theorem hasCollarSemiconcaveDist_closedBall [ProperSpace E] (z₀ : E) {R : ℝ} (hR : 0 < R) :
    HasCollarSemiconcaveDist (Metric.closedBall z₀ R) :=
  hasCollarSemiconcaveDist_of_interiorSphere
    (Metric.nonempty_closedBall.mpr hR.le)
    (isCompact_closedBall z₀ R)
    (hasInteriorSphereCondition_closedBall z₀ hR)

end InteriorSphere

/-! ### Admissible Controls, Lipschitz Histories, Delayed Trajectories, and Hypotheses -/

section AdmissibleControl

variable {F : Type*} [MeasurableSpace F]

/-- A control function `u : ℝ → F` is admissible with values in `U : Set F` if `u` is measurable
and `u t ∈ U` for all `t ≥ 0`. -/
def IsAdmissibleControl (U : Set F) (u : ℝ → F) : Prop := Measurable u ∧ ∀ t ≥ 0, u t ∈ U

theorem isAdmissibleControl_def (U : Set F) (u : ℝ → F) :
    IsAdmissibleControl U u = (Measurable u ∧ ∀ t ≥ 0, u t ∈ U) := rfl

@[simp, grind =]
theorem isAdmissibleControl_iff {U : Set F} {u : ℝ → F} :
    IsAdmissibleControl U u ↔ Measurable u ∧ ∀ t ≥ 0, u t ∈ U := Iff.rfl

theorem IsAdmissibleControl.measurable {U : Set F} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) : Measurable u := hu.1

theorem IsAdmissibleControl.mem_of_nonneg {U : Set F} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ U := hu.2 t ht

/-- A constant function taking a value `u₀ ∈ U` is an admissible control. -/
theorem isAdmissibleControl_const {U : Set F} {u₀ : F} (hu₀ : u₀ ∈ U) :
    IsAdmissibleControl U (fun _ ↦ u₀) := ⟨measurable_const, fun _ _ ↦ hu₀⟩

/-- Shifting an admissible control forward in time by `t₀ ≥ 0` yields an admissible control. -/
theorem IsAdmissibleControl.shift {U : Set F} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsAdmissibleControl U (fun t ↦ u (t₀ + t)) :=
  ⟨hu.measurable.comp (measurable_const_add t₀),
    fun _ ht ↦ hu.mem_of_nonneg (add_nonneg ht₀ ht)⟩

/-- Rescaling time by a nonnegative factor `a ≥ 0` preserves admissibility of controls. -/
theorem IsAdmissibleControl.comp_mul_nonneg {U : Set F} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) {a : ℝ} (ha : 0 ≤ a) :
    IsAdmissibleControl U (fun t ↦ u (a * t)) :=
  ⟨hu.measurable.comp (measurable_const_mul a),
    fun _ ht ↦ hu.mem_of_nonneg (mul_nonneg ha ht)⟩

end AdmissibleControl

section LipHistory

/-- The set $\mathrm{Lip}_{\bar{M}}([-\tau, 0]; E)$ of continuous histories `x` satisfying the
Lipschitz bound `‖x s - x t‖ ≤ M_bar * |s.1 - t.1|` for all `s, t ∈ [-τ, 0]`. -/
def lipHistorySet (τ : ℝ) (E : Type*) [NormedAddCommGroup E] (M_bar : ℝ) :
    Set C(Set.Icc (-τ) 0, E) :=
  {x | ∀ s t : Set.Icc (-τ) 0, ‖x s - x t‖ ≤ M_bar * |s.1 - t.1|}

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

theorem lipHistorySet_def (τ : ℝ) (M_bar : ℝ) :
    lipHistorySet τ E M_bar =
      {x | ∀ s t : Set.Icc (-τ) 0, ‖x s - x t‖ ≤ M_bar * |s.1 - t.1|} :=
  rfl

@[simp, grind =]
theorem mem_lipHistorySet_iff {τ M_bar : ℝ} {x : C(Set.Icc (-τ) 0, E)} :
    x ∈ lipHistorySet τ E M_bar ↔
      ∀ s t : Set.Icc (-τ) 0, ‖x s - x t‖ ≤ M_bar * |s.1 - t.1| :=
  Iff.rfl

/-- Monotonicity of `lipHistorySet τ E M_bar` with respect to the Lipschitz constant `M_bar`. -/
theorem lipHistorySet_mono {τ M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    lipHistorySet τ E M₁ ⊆ lipHistorySet τ E M₂ :=
  fun _ hx s t ↦ (hx s t).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

/-- Every constant history belongs to `lipHistorySet τ E M_bar` whenever `0 ≤ M_bar`. -/
theorem constHistory_mem_lipHistorySet {τ M_bar : ℝ} (hM : 0 ≤ M_bar) (z : E) :
    constHistory τ z ∈ lipHistorySet τ E M_bar := by
  rw [mem_lipHistorySet_iff]
  intro s t
  simp only [constHistory_apply, sub_self, norm_zero]
  positivity

/-- Addition of Lipschitz histories adds their Lipschitz constants. -/
theorem mem_lipHistorySet_add {τ M₁ M₂ : ℝ} {x₁ x₂ : C(Set.Icc (-τ) 0, E)}
    (hx₁ : x₁ ∈ lipHistorySet τ E M₁) (hx₂ : x₂ ∈ lipHistorySet τ E M₂) :
    x₁ + x₂ ∈ lipHistorySet τ E (M₁ + M₂) := by
  rw [mem_lipHistorySet_iff] at hx₁ hx₂ ⊢
  intro s t
  calc ‖(x₁ + x₂) s - (x₁ + x₂) t‖
      = ‖(x₁ s - x₁ t) + (x₂ s - x₂ t)‖ := by
        rw [ContinuousMap.add_apply, ContinuousMap.add_apply, add_sub_add_comm]
    _ ≤ ‖x₁ s - x₁ t‖ + ‖x₂ s - x₂ t‖ := norm_add_le _ _
    _ ≤ M₁ * |s.1 - t.1| + M₂ * |s.1 - t.1| := add_le_add (hx₁ s t) (hx₂ s t)
    _ = (M₁ + M₂) * |s.1 - t.1| := (add_mul M₁ M₂ _).symm

/-- Negation preserves membership in `lipHistorySet τ E M_bar`. -/
theorem mem_lipHistorySet_neg {τ M_bar : ℝ} {x : C(Set.Icc (-τ) 0, E)}
    (hx : x ∈ lipHistorySet τ E M_bar) :
    -x ∈ lipHistorySet τ E M_bar := by
  rw [mem_lipHistorySet_iff] at hx ⊢
  intro s t
  rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg, norm_sub_rev]
  exact hx s t

/-- Subtraction of Lipschitz histories adds their Lipschitz constants. -/
theorem mem_lipHistorySet_sub {τ M₁ M₂ : ℝ} {x₁ x₂ : C(Set.Icc (-τ) 0, E)}
    (hx₁ : x₁ ∈ lipHistorySet τ E M₁) (hx₂ : x₂ ∈ lipHistorySet τ E M₂) :
    x₁ - x₂ ∈ lipHistorySet τ E (M₁ + M₂) := by
  rw [sub_eq_add_neg]
  exact mem_lipHistorySet_add hx₁ (mem_lipHistorySet_neg hx₂)

end NormedGroup

/-- Real scalar multiplication scales the Lipschitz constant of a history by `|c|`. -/
theorem mem_lipHistorySet_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ M_bar : ℝ} (c : ℝ) {x : C(Set.Icc (-τ) 0, E)}
    (hx : x ∈ lipHistorySet τ E M_bar) :
    c • x ∈ lipHistorySet τ E (|c| * M_bar) := by
  rw [mem_lipHistorySet_iff] at hx ⊢
  intro s t
  calc ‖(c • x) s - (c • x) t‖
      = ‖c • (x s - x t)‖ := by simp [smul_sub]
    _ = |c| * ‖x s - x t‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * (M_bar * |s.1 - t.1|) := mul_le_mul_of_nonneg_left (hx s t) (abs_nonneg c)
    _ = (|c| * M_bar) * |s.1 - t.1| := (mul_assoc |c| M_bar _).symm

end LipHistory

section DelayedTrajectory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `y : ℝ → E` is a Carathéodory trajectory of the delayed control system
$y'(t) = f(y(t - \tau), u(t))$ ($t \ge 0$) with initial history `x : C(Set.Icc (-τ) 0, E)` and
control `u : ℝ → F` if `y` is continuous on `[-τ, ∞)`, agrees with `x` on `[-τ, 0]`, and satisfies
the integral equation `y t = y 0 + ∫ s in 0..t, f (y (s - τ)) (u s)` with interval-integrable
integrand for every `t ≥ 0`. -/
def IsDelayedTrajectory (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E))
    (u : ℝ → F) (y : ℝ → E) : Prop :=
  ContinuousOn y (Set.Ici (-τ)) ∧
    (∀ s : Set.Icc (-τ) 0, y s.1 = x s) ∧
    ∀ t ≥ 0,
      IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume 0 t ∧
      y t = y 0 + ∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s)

theorem isDelayedTrajectory_def (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E))
    (u : ℝ → F) (y : ℝ → E) :
    IsDelayedTrajectory τ f x u y =
      (ContinuousOn y (Set.Ici (-τ)) ∧ (∀ s : Set.Icc (-τ) 0, y s.1 = x s) ∧
        ∀ t ≥ 0, IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume 0 t ∧
          y t = y 0 + ∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s)) := rfl

@[simp, grind =]
theorem isDelayedTrajectory_iff {τ : ℝ} {f : E → F → E} {x : C(Set.Icc (-τ) 0, E)}
    {u : ℝ → F} {y : ℝ → E} :
    IsDelayedTrajectory τ f x u y ↔
      ContinuousOn y (Set.Ici (-τ)) ∧ (∀ s : Set.Icc (-τ) 0, y s.1 = x s) ∧
        ∀ t ≥ 0, IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume 0 t ∧
          y t = y 0 + ∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s) := Iff.rfl

theorem IsDelayedTrajectory.continuousOn {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) : ContinuousOn y (Set.Ici (-τ)) := hy.1

theorem IsDelayedTrajectory.eq_history {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) (s : Set.Icc (-τ) 0) : y s.1 = x s := hy.2.1 s

theorem IsDelayedTrajectory.eq_history_of_mem {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) {s : ℝ} (hs : s ∈ Set.Icc (-τ) 0) :
    y s = x ⟨s, hs⟩ := hy.2.1 ⟨s, hs⟩

theorem IsDelayedTrajectory.intervalIntegrable {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume 0 t := (hy.2.2 t ht).1

theorem IsDelayedTrajectory.eq_integral {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) {t : ℝ} (ht : 0 ≤ t) :
    y t = y 0 + ∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s) := (hy.2.2 t ht).2

/-- For `0 ≤ τ`, any delayed trajectory `y` with initial history `x` satisfies
`y 0 = evalAtZero x`. -/
theorem IsDelayedTrajectory.eval_zero {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hy : IsDelayedTrajectory τ f x u y) (hτ : 0 ≤ τ) : y 0 = evalAtZero x := by
  rw [evalAtZero_of_nonneg hτ]
  exact hy.eq_history ⟨0, Set.right_mem_Icc.2 (neg_nonpos.mpr hτ)⟩

end DelayedTrajectory

section BoundedLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]

/-- Standing regularity and growth hypothesis $(H_1)$ on the dynamics `f : E → F → E`:
`0 < M`, `0 < L`, `Function.uncurry f` is continuous on `Set.univ ×ˢ U`, `‖f z u‖ ≤ M` for all
`z : E` and `u ∈ U`, and `‖f z u - f y u‖ ≤ L * ‖z - y‖` for all `z, y : E` and `u ∈ U`. -/
def IsBoundedLipschitzDynamics (f : E → F → E) (U : Set F) (M L : ℝ) : Prop :=
  0 < M ∧ 0 < L ∧
    ContinuousOn (Function.uncurry f) (Set.univ ×ˢ U) ∧
    (∀ z, ∀ u ∈ U, ‖f z u‖ ≤ M) ∧
    ∀ z y, ∀ u ∈ U, ‖f z u - f y u‖ ≤ L * ‖z - y‖

theorem isBoundedLipschitzDynamics_def (f : E → F → E) (U : Set F) (M L : ℝ) :
    IsBoundedLipschitzDynamics f U M L =
      (0 < M ∧ 0 < L ∧
        ContinuousOn (Function.uncurry f) (Set.univ ×ˢ U) ∧
        (∀ z, ∀ u ∈ U, ‖f z u‖ ≤ M) ∧
        ∀ z y, ∀ u ∈ U, ‖f z u - f y u‖ ≤ L * ‖z - y‖) := rfl

@[simp, grind =]
theorem isBoundedLipschitzDynamics_iff {f : E → F → E} {U : Set F} {M L : ℝ} :
    IsBoundedLipschitzDynamics f U M L ↔
      0 < M ∧ 0 < L ∧
        ContinuousOn (Function.uncurry f) (Set.univ ×ˢ U) ∧
        (∀ z, ∀ u ∈ U, ‖f z u‖ ≤ M) ∧
        ∀ z y, ∀ u ∈ U, ‖f z u - f y u‖ ≤ L * ‖z - y‖ := Iff.rfl

theorem IsBoundedLipschitzDynamics.M_pos {f : E → F → E} {U : Set F} {M L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) : 0 < M := hf.1

theorem IsBoundedLipschitzDynamics.L_pos {f : E → F → E} {U : Set F} {M L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) : 0 < L := hf.2.1

theorem IsBoundedLipschitzDynamics.continuousOn {f : E → F → E} {U : Set F} {M L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) :
    ContinuousOn (Function.uncurry f) (Set.univ ×ˢ U) := hf.2.2.1

theorem IsBoundedLipschitzDynamics.norm_le {f : E → F → E} {U : Set F} {M L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) (z : E) {u : F} (hu : u ∈ U) : ‖f z u‖ ≤ M :=
  hf.2.2.2.1 z u hu

theorem IsBoundedLipschitzDynamics.norm_sub_le {f : E → F → E} {U : Set F} {M L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) (z y : E) {u : F} (hu : u ∈ U) :
    ‖f z u - f y u‖ ≤ L * ‖z - y‖ := hf.2.2.2.2 z y u hu

/-- Enlarging the uniform bound `M` to `M' ≥ M` preserves `IsBoundedLipschitzDynamics`. -/
theorem IsBoundedLipschitzDynamics.mono_M {f : E → F → E} {U : Set F} {M M' L : ℝ}
    (hf : IsBoundedLipschitzDynamics f U M L) (hM' : M ≤ M') :
    IsBoundedLipschitzDynamics f U M' L :=
  ⟨hf.M_pos.trans_le hM', hf.L_pos, hf.continuousOn,
    fun z _ hu ↦ (hf.norm_le z hu).trans hM',
    fun z y _ hu ↦ hf.norm_sub_le z y hu⟩

end BoundedLipschitz

section StateSemiconcavity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided local $C^{1,1}$ midpoint regularity of `f : E → F → E` in the state variable,
uniformly over `u ∈ U`: on every closed ball `Metric.closedBall 0 R` (`R > 0`), there exists
`k₂ > 0` such that
`‖f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2`. -/
def IsUniformlyC11InState (f : E → F → E) (U : Set F) : Prop :=
  ∀ R > 0, ∃ k₂ > 0, ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
    ∀ u ∈ U, ‖f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2

theorem isUniformlyC11InState_def (f : E → F → E) (U : Set F) :
    IsUniformlyC11InState f U =
      (∀ R > 0, ∃ k₂ > 0, ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ∀ u ∈ U, ‖f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2) := rfl

@[simp, grind =]
theorem isUniformlyC11InState_iff {f : E → F → E} {U : Set F} :
    IsUniformlyC11InState f U ↔
      ∀ R > 0, ∃ k₂ > 0, ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ∀ u ∈ U, ‖f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2 :=
  Iff.rfl

theorem IsUniformlyC11InState.exists_bound {f : E → F → E} {U : Set F}
    (hf : IsUniformlyC11InState f U) {R : ℝ} (hR : 0 < R) :
    ∃ k₂ > 0, ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
      ∀ u ∈ U, ‖f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2 :=
  hf R hR

/-- If `w ↦ f w u` is Fréchet-differentiable with `K_f`-Lipschitz Fréchet derivative uniformly in
`u ∈ U` (`K_f > 0`), then `f` satisfies `IsUniformlyC11InState f U` with constant `K_f / 2`. -/
theorem isUniformlyC11InState_of_lipschitz_fderiv {f : E → F → E} {U : Set F} {K_f : ℝ}
    (hK : 0 < K_f)
    (hdiff : ∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u))
    (hlip : ∀ u ∈ U, ∀ z₁ z₂,
      ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖) :
    IsUniformlyC11InState f U := by
  refine fun _ _ ↦ ⟨K_f / 2, half_pos hK, fun z₁ _ z₂ _ u hu ↦ ?_⟩
  let g : E → E := fun w ↦ f w u
  have hg : Differentiable ℝ g := hdiff u hu
  let m : E := (1 / 2 : ℝ) • (z₁ + z₂)
  let v : E := (1 / 2 : ℝ) • (z₁ - z₂)
  let ψ : ℝ → E := fun t ↦ g (m + t • v) + g (m - t • v) - 2 • g m
  let ψ' : ℝ → E := fun t ↦ (fderiv ℝ g (m + t • v) - fderiv ℝ g (m - t • v)) v
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Set.Icc 0 1) t := by
    intro t _
    have hplus_in : HasDerivAt (fun s : ℝ ↦ m + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add m
    have hminus_in : HasDerivAt (fun s : ℝ ↦ m - s • v) (-v) t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_sub m
    have hplus : HasDerivAt (g ∘ fun s ↦ m + s • v) (fderiv ℝ g (m + t • v) v) t :=
      (hg (m + t • v)).hasFDerivAt.comp_hasDerivAt t hplus_in
    have hminus : HasDerivAt (g ∘ fun s ↦ m - s • v) (-(fderiv ℝ g (m - t • v) v)) t := by
      simpa [map_neg] using (hg (m - t • v)).hasFDerivAt.comp_hasDerivAt t hminus_in
    have hsum : HasDerivAt ψ (ψ' t) t := by
      simpa [ψ, ψ', Function.comp_def, sub_eq_add_neg] using
        (hplus.add hminus).sub_const (2 • g m)
    exact hsum.hasDerivWithinAt
  have hv_norm : ‖v‖ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ (K_f / 2) * ‖z₁ - z₂‖ ^ 2 := by
    intro t ht
    have hdiff_pt : (m + t • v) - (m - t • v) = (2 * t) • v := by module
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖ψ' t‖
        ≤ ‖fderiv ℝ g (m + t • v) - fderiv ℝ g (m - t • v)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ (K_f * ‖(m + t • v) - (m - t • v)‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hlip u hu _ _) (norm_nonneg v)
      _ = K_f * ((2 * t) * ‖v‖) * ‖v‖ := by
          rw [hdiff_pt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ K_f * (2 * ‖v‖) * ‖v‖ := by
          gcongr
          linarith
      _ = (K_f / 2) * ‖z₁ - z₂‖ ^ 2 := by
          rw [hv_norm]
          ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    rw [zero_smul, add_zero, sub_zero, two_smul, sub_self]
  have hz₁_eq : m + (1 : ℝ) • v = z₁ := by
    dsimp [m, v]
    module
  have hz₂_eq : m - (1 : ℝ) • v = z₂ := by
    dsimp [m, v]
    module
  have hψ1 : ψ 1 = f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u := by
    dsimp [ψ, g]
    rw [hz₁_eq, hz₂_eq]
  rw [hψ0, hψ1, sub_zero, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- Scalar one-sided semiconcavity of `g : E → F → ℝ` in the state variable, uniformly over
`u ∈ U`: for every convex set `K : Set E` with compact closure, there exists `c > 0` such that
`g (x + h) u + g (x - h) u - 2 * g x u ≤ c * ‖h‖ ^ 2` for all `u ∈ U` and all `x, h : E` with
`x`, `x + h`, and `x - h` in `K`. -/
def IsUniformlyScalarSemiconcaveInState (g : E → F → ℝ) (U : Set F) : Prop :=
  ∀ K : Set E, Convex ℝ K → IsCompact (closure K) →
    ∃ c > 0, ∀ u ∈ U, ∀ x h : E, x ∈ K → x + h ∈ K → x - h ∈ K →
      g (x + h) u + g (x - h) u - 2 * g x u ≤ c * ‖h‖ ^ 2

theorem isUniformlyScalarSemiconcaveInState_def (g : E → F → ℝ) (U : Set F) :
    IsUniformlyScalarSemiconcaveInState g U =
      (∀ K : Set E, Convex ℝ K → IsCompact (closure K) →
        ∃ c > 0, ∀ u ∈ U, ∀ x h : E, x ∈ K → x + h ∈ K → x - h ∈ K →
          g (x + h) u + g (x - h) u - 2 * g x u ≤ c * ‖h‖ ^ 2) := rfl

@[simp, grind =]
theorem isUniformlyScalarSemiconcaveInState_iff {g : E → F → ℝ} {U : Set F} :
    IsUniformlyScalarSemiconcaveInState g U ↔
      ∀ K : Set E, Convex ℝ K → IsCompact (closure K) →
        ∃ c > 0, ∀ u ∈ U, ∀ x h : E, x ∈ K → x + h ∈ K → x - h ∈ K →
          g (x + h) u + g (x - h) u - 2 * g x u ≤ c * ‖h‖ ^ 2 := Iff.rfl

/-- Every one-dimensional scalar dynamics `g : ℝ → F → ℝ` satisfying `IsUniformlyC11InState g U`
also satisfies one-sided `IsUniformlyScalarSemiconcaveInState g U`. -/
theorem isUniformlyScalarSemiconcaveInState_of_c11 {g : ℝ → F → ℝ} {U : Set F}
    (hg : IsUniformlyC11InState g U) :
    IsUniformlyScalarSemiconcaveInState g U := by
  intro K _ hKcomp
  obtain ⟨R₀, hR₀⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hKball : K ⊆ Metric.closedBall (0 : ℝ) R :=
    subset_closure.trans (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1)))
  obtain ⟨k₂, _, hk₂⟩ := hg.exists_bound hR_pos
  refine ⟨4 * k₂, by positivity, fun u hu x h _ hxh_plus hxh_minus ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • ((x + h) + (x - h)) = x := by module
  have hdiff_norm : ‖(x + h) - (x - h)‖ = 2 * ‖h‖ := by
    have hdiff : (x + h) - (x - h) = (2 : ℝ) • h := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg two_pos.le]
  have hbound := hk₂ (x + h) (hKball hxh_plus) (x - h) (hKball hxh_minus) u hu
  rw [hmid, hdiff_norm, nsmul_eq_mul, Nat.cast_ofNat] at hbound
  calc g (x + h) u + g (x - h) u - 2 * g x u
      ≤ ‖g (x + h) u + g (x - h) u - 2 * g x u‖ := Real.le_norm_self _
    _ ≤ k₂ * (2 * ‖h‖) ^ 2 := hbound
    _ = (4 * k₂) * ‖h‖ ^ 2 := by ring

/-- Standing hypothesis $(H_3)$ in `arXiv:2304.13569v2`: for every `u ∈ U`, the state map
`w ↦ f w u` is Fréchet-differentiable everywhere on `E`, and its Fréchet derivative is locally
Lipschitz continuous in state uniformly over `u ∈ U`. -/
def HasLocallyLipschitzFDerivInState (f : E → F → E) (U : Set F) : Prop :=
  (∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u)) ∧
    ∀ z₀ : E, ∃ r > 0, ∃ K_f > 0,
      ∀ z₁ ∈ Metric.ball z₀ r, ∀ z₂ ∈ Metric.ball z₀ r, ∀ u ∈ U,
        ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖

theorem hasLocallyLipschitzFDerivInState_def (f : E → F → E) (U : Set F) :
    HasLocallyLipschitzFDerivInState f U =
      ((∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u)) ∧
        ∀ z₀ : E, ∃ r > 0, ∃ K_f > 0,
          ∀ z₁ ∈ Metric.ball z₀ r, ∀ z₂ ∈ Metric.ball z₀ r, ∀ u ∈ U,
            ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤
              K_f * ‖z₁ - z₂‖) :=
  rfl

@[simp, grind =]
theorem hasLocallyLipschitzFDerivInState_iff {f : E → F → E} {U : Set F} :
    HasLocallyLipschitzFDerivInState f U ↔
      (∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u)) ∧
        ∀ z₀ : E, ∃ r > 0, ∃ K_f > 0,
          ∀ z₁ ∈ Metric.ball z₀ r, ∀ z₂ ∈ Metric.ball z₀ r, ∀ u ∈ U,
            ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤
              K_f * ‖z₁ - z₂‖ :=
  Iff.rfl

theorem HasLocallyLipschitzFDerivInState.differentiable {f : E → F → E} {U : Set F}
    (hf : HasLocallyLipschitzFDerivInState f U) {u : F} (hu : u ∈ U) :
    Differentiable ℝ (fun w ↦ f w u) :=
  hf.1 u hu

theorem HasLocallyLipschitzFDerivInState.exists_local_lipschitz {f : E → F → E} {U : Set F}
    (hf : HasLocallyLipschitzFDerivInState f U) (z₀ : E) :
    ∃ r > 0, ∃ K_f > 0,
      ∀ z₁ ∈ Metric.ball z₀ r, ∀ z₂ ∈ Metric.ball z₀ r, ∀ u ∈ U,
        ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖ :=
  hf.2 z₀

/-- Global differentiability and uniform `K_f`-Lipschitz continuity of the spatial Fréchet
derivative imply `HasLocallyLipschitzFDerivInState`. -/
theorem hasLocallyLipschitzFDerivInState_of_lipschitz_fderiv {f : E → F → E} {U : Set F}
    {K_f : ℝ} (hK : 0 < K_f)
    (hdiff : ∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u))
    (hlip : ∀ u ∈ U, ∀ z₁ z₂,
      ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖) :
    HasLocallyLipschitzFDerivInState f U :=
  ⟨hdiff, fun _ ↦ ⟨1, one_pos, K_f, hK, fun z₁ _ z₂ _ u hu ↦ hlip u hu z₁ z₂⟩⟩

/-- Any dynamics `f` that is constant in the state variable for each `u ∈ U` satisfies
`HasLocallyLipschitzFDerivInState f U`. -/
theorem hasLocallyLipschitzFDerivInState_of_const_in_state {f : E → F → E} {U : Set F}
    (hconst : ∀ z₁ z₂, ∀ u ∈ U, f z₁ u = f z₂ u) :
    HasLocallyLipschitzFDerivInState f U := by
  refine ⟨fun u hu ↦ ?_, fun _ ↦ ⟨1, one_pos, 1, one_pos, fun z₁ _ z₂ _ u hu ↦ ?_⟩⟩
  · have hfun : (fun w ↦ f w u) = fun _ ↦ f 0 u := funext fun w ↦ hconst w 0 u hu
    rw [hfun]
    exact fun w ↦ (hasFDerivAt_const (f 0 u) w).differentiableAt
  · have hfun : (fun w ↦ f w u) = fun _ ↦ f 0 u := funext fun w ↦ hconst w 0 u hu
    rw [hfun, (hasFDerivAt_const (f 0 u) z₁).fderiv, (hasFDerivAt_const (f 0 u) z₂).fderiv,
      sub_self, norm_zero]
    positivity

/-- If `w ↦ f w u` is Fréchet-differentiable everywhere and its Fréchet derivative is Lipschitz
on every closed ball centered at `0` uniformly in `u ∈ U`, then `f` satisfies
`IsUniformlyC11InState f U`. -/
theorem isUniformlyC11InState_of_closedBall_lipschitz_fderiv {f : E → F → E} {U : Set F}
    (hdiff : ∀ u ∈ U, Differentiable ℝ (fun w ↦ f w u))
    (hlip : ∀ R > 0, ∃ K_f > 0,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R, ∀ u ∈ U,
        ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖) :
    IsUniformlyC11InState f U := by
  intro R hR
  obtain ⟨K_f, hK, hlipR⟩ := hlip R hR
  refine ⟨K_f / 2, half_pos hK, fun z₁ hz₁ z₂ hz₂ u hu ↦ ?_⟩
  let g : E → E := fun w ↦ f w u
  have hg : Differentiable ℝ g := hdiff u hu
  let m : E := (1 / 2 : ℝ) • (z₁ + z₂)
  let v : E := (1 / 2 : ℝ) • (z₁ - z₂)
  let ψ : ℝ → E := fun t ↦ g (m + t • v) + g (m - t • v) - 2 • g m
  let ψ' : ℝ → E := fun t ↦ (fderiv ℝ g (m + t • v) - fderiv ℝ g (m - t • v)) v
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Set.Icc 0 1) t := by
    intro t _
    have hplus_in : HasDerivAt (fun s : ℝ ↦ m + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add m
    have hminus_in : HasDerivAt (fun s : ℝ ↦ m - s • v) (-v) t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_sub m
    have hplus : HasDerivAt (g ∘ fun s ↦ m + s • v) (fderiv ℝ g (m + t • v) v) t :=
      (hg (m + t • v)).hasFDerivAt.comp_hasDerivAt t hplus_in
    have hminus : HasDerivAt (g ∘ fun s ↦ m - s • v) (-(fderiv ℝ g (m - t • v) v)) t := by
      simpa [map_neg] using (hg (m - t • v)).hasFDerivAt.comp_hasDerivAt t hminus_in
    have hsum : HasDerivAt ψ (ψ' t) t := by
      simpa [ψ, ψ', Function.comp_def, sub_eq_add_neg] using
        (hplus.add hminus).sub_const (2 • g m)
    exact hsum.hasDerivWithinAt
  have hv_norm : ‖v‖ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmem_plus : ∀ t ∈ Set.Icc (0 : ℝ) 1, m + t • v ∈ Metric.closedBall (0 : E) R := by
    intro t ht
    have hcomb : m + t • v = ((1 + t) / 2) • z₁ + ((1 - t) / 2) • z₂ := by
      dsimp [m, v]
      module
    rw [hcomb]
    exact (convex_closedBall (0 : E) R) hz₁ hz₂ (by linarith [ht.1]) (by linarith [ht.2])
      (by ring)
  have hmem_minus : ∀ t ∈ Set.Icc (0 : ℝ) 1, m - t • v ∈ Metric.closedBall (0 : E) R := by
    intro t ht
    have hcomb : m - t • v = ((1 - t) / 2) • z₁ + ((1 + t) / 2) • z₂ := by
      dsimp [m, v]
      module
    rw [hcomb]
    exact (convex_closedBall (0 : E) R) hz₁ hz₂ (by linarith [ht.2]) (by linarith [ht.1])
      (by ring)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ (K_f / 2) * ‖z₁ - z₂‖ ^ 2 := by
    intro t ht
    have hdiff_pt : (m + t • v) - (m - t • v) = (2 * t) • v := by module
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖ψ' t‖
        ≤ ‖fderiv ℝ g (m + t • v) - fderiv ℝ g (m - t • v)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ (K_f * ‖(m + t • v) - (m - t • v)‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (hlipR (m + t • v) (hmem_plus t ht) (m - t • v) (hmem_minus t ht) u hu)
            (norm_nonneg v)
      _ = K_f * ((2 * t) * ‖v‖) * ‖v‖ := by
          rw [hdiff_pt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ K_f * (2 * ‖v‖) * ‖v‖ := by
          gcongr
          linarith
      _ = (K_f / 2) * ‖z₁ - z₂‖ ^ 2 := by
          rw [hv_norm]
          ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    rw [zero_smul, add_zero, sub_zero, two_smul, sub_self]
  have hz₁_eq : m + (1 : ℝ) • v = z₁ := by
    dsimp [m, v]
    module
  have hz₂_eq : m - (1 : ℝ) • v = z₂ := by
    dsimp [m, v]
    module
  have hψ1 : ψ 1 = f z₁ u + f z₂ u - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) u := by
    dsimp [ψ, g]
    rw [hz₁_eq, hz₂_eq]
  rw [hψ0, hψ1, sub_zero, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- In a proper real normed space, `HasLocallyLipschitzFDerivInState f U` implies uniform
Lipschitz continuity of the spatial Fréchet derivative on every closed ball centered at `0`. -/
theorem HasLocallyLipschitzFDerivInState.exists_closedBall_lipschitz [ProperSpace E]
    {f : E → F → E} {U : Set F} (hf : HasLocallyLipschitzFDerivInState f U)
    {R : ℝ} (hR : 0 < R) :
    ∃ K_f > 0,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R, ∀ u ∈ U,
        ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖ ≤ K_f * ‖z₁ - z₂‖ := by
  choose r hr K hK hlip_ball using fun w : E ↦ hf.exists_local_lipschitz w
  have hcov : Metric.closedBall (0 : E) R ⊆ ⋃ w : E, Metric.ball w (r w / 2) := fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos (hr z))⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover
    (fun w ↦ Metric.ball w (r w / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (ht_cov (Metric.mem_closedBall_self hR.le))
    exact ⟨w, (Set.mem_iUnion.mp hw).1⟩
  let M_inv : ℝ := t.sup' ht_ne (fun w ↦ (r w / 2)⁻¹)
  have ⟨w₀, hw₀_mem⟩ := ht_ne
  have hM_pos : 0 < M_inv :=
    (inv_pos.mpr (half_pos (hr w₀))).trans_le
      (Finset.le_sup' (fun w ↦ (r w / 2)⁻¹) hw₀_mem)
  let δ : ℝ := M_inv⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hM_pos
  have hδ_le : ∀ w ∈ t, δ ≤ r w / 2 := fun w hw ↦ by
    have hle : (r w / 2)⁻¹ ≤ M_inv := Finset.le_sup' (fun w ↦ (r w / 2)⁻¹) hw
    have hw_pos : 0 < r w / 2 := half_pos (hr w)
    calc δ = M_inv⁻¹ := rfl
      _ ≤ (r w / 2)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hw_pos) hle
      _ = r w / 2 := inv_inv _
  let K_f : ℝ := t.sup' ht_ne K
  have hK_f_pos : 0 < K_f := (hK w₀).trans_le (Finset.le_sup' K hw₀_mem)
  have hK_le : ∀ w ∈ t, K w ≤ K_f := fun w hw ↦ Finset.le_sup' K hw
  refine ⟨K_f, hK_f_pos, fun z₁ hz₁ z₂ hz₂ u hu ↦ ?_⟩
  by_cases heq : z₁ = z₂
  · subst heq
    simp
  have hnorm_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (‖z₁ - z₂‖ / δ)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := (div_pos hnorm_pos hδ_pos).trans hN_gt
  have hstep_lt : ‖z₁ - z₂‖ / (N : ℝ) < δ := (div_lt_comm₀ hδ_pos hN_real_pos).mp hN_gt
  let p : ℕ → E := fun k ↦ z₁ + ((k : ℝ) / (N : ℝ)) • (z₂ - z₁)
  have hp_mem : ∀ k ≤ N, p k ∈ Metric.closedBall (0 : E) R := fun k hk ↦ by
    have hcomb : p k = (1 - (k : ℝ) / (N : ℝ)) • z₁ + ((k : ℝ) / (N : ℝ)) • z₂ := by
      dsimp [p]
      module
    rw [hcomb]
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hdiv_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real_pos).mpr hk_le
    exact (convex_closedBall (0 : E) R) hz₁ hz₂ (sub_nonneg.mpr hdiv_le) (by positivity)
      (by ring)
  have hstep_diff : ∀ k : ℕ, p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (z₂ - z₁) := fun k ↦ by
    dsimp [p]
    have hcast : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) := by
      push_cast
      ring
    calc z₁ + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (z₂ - z₁) -
          (z₁ + ((k : ℝ) / (N : ℝ)) • (z₂ - z₁))
        = (((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • (z₂ - z₁) := by module
      _ = ((1 : ℝ) / (N : ℝ)) • (z₂ - z₁) := by rw [hcast]
  have hstep_norm : ∀ k : ℕ, ‖p (k + 1) - p k‖ = ‖z₁ - z₂‖ / (N : ℝ) := fun k ↦ by
    rw [hstep_diff k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      norm_sub_rev z₂ z₁]
    ring
  let D : ℕ → (E →L[ℝ] E) := fun k ↦ fderiv ℝ (fun w ↦ f w u) (p k)
  have hstep_D : ∀ k < N, ‖D (k + 1) - D k‖ ≤ K_f * (‖z₁ - z₂‖ / (N : ℝ)) := by
    intro k hk
    obtain ⟨w, hw_mem⟩ := Set.mem_iUnion.mp (ht_cov (hp_mem k hk.le))
    obtain ⟨hwt, hpk_ball⟩ := Set.mem_iUnion.mp hw_mem
    have hpk_full : p k ∈ Metric.ball w (r w) :=
      Metric.ball_subset_ball (by linarith [hr w]) hpk_ball
    have hpk1_full : p (k + 1) ∈ Metric.ball w (r w) := by
      rw [Metric.mem_ball]
      have htri : dist (p (k + 1)) w ≤ dist (p (k + 1)) (p k) + dist (p k) w :=
        dist_triangle (p (k + 1)) (p k) w
      have hdist1 : dist (p (k + 1)) (p k) < r w / 2 := by
        rw [dist_eq_norm, hstep_norm k]
        exact hstep_lt.trans_le (hδ_le w hwt)
      have hdist2 : dist (p k) w < r w / 2 := Metric.mem_ball.mp hpk_ball
      linarith
    calc ‖D (k + 1) - D k‖
        ≤ K w * ‖p (k + 1) - p k‖ := hlip_ball w (p (k + 1)) hpk1_full (p k) hpk_full u hu
      _ ≤ K_f * ‖p (k + 1) - p k‖ :=
          mul_le_mul_of_nonneg_right (hK_le w hwt) (norm_nonneg _)
      _ = K_f * (‖z₁ - z₂‖ / (N : ℝ)) := by rw [hstep_norm k]
  have htele : ∀ m ≤ N, ‖D m - D 0‖ ≤ (m : ℝ) * (K_f * (‖z₁ - z₂‖ / (N : ℝ))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hsplit : D (m + 1) - D 0 = (D (m + 1) - D m) + (D m - D 0) := by abel
      calc ‖D (m + 1) - D 0‖
          ≤ ‖D (m + 1) - D m‖ + ‖D m - D 0‖ := by
            rw [hsplit]
            exact norm_add_le _ _
        _ ≤ K_f * (‖z₁ - z₂‖ / (N : ℝ)) + (m : ℝ) * (K_f * (‖z₁ - z₂‖ / (N : ℝ))) :=
            add_le_add (hstep_D m hm_lt) (ih hm_lt.le)
        _ = ((m + 1 : ℕ) : ℝ) * (K_f * (‖z₁ - z₂‖ / (N : ℝ))) := by
            push_cast
            ring
  have hp0 : p 0 = z₁ := by simp [p]
  have hpN : p N = z₂ := by
    dsimp [p]
    rw [div_self hN_real_pos.ne', one_smul]
    abel
  have hmain := htele N le_rfl
  change ‖fderiv ℝ (fun w ↦ f w u) (p N) - fderiv ℝ (fun w ↦ f w u) (p 0)‖ ≤
    (N : ℝ) * (K_f * (‖z₁ - z₂‖ / (N : ℝ))) at hmain
  rw [hp0, hpN, norm_sub_rev] at hmain
  calc ‖fderiv ℝ (fun w ↦ f w u) z₁ - fderiv ℝ (fun w ↦ f w u) z₂‖
      ≤ (N : ℝ) * (K_f * (‖z₁ - z₂‖ / (N : ℝ))) := hmain
    _ = K_f * ‖z₁ - z₂‖ := by
      field_simp [hN_real_pos.ne']

/-- In a proper real normed space, `HasLocallyLipschitzFDerivInState f U` implies
`IsUniformlyC11InState f U`. -/
theorem HasLocallyLipschitzFDerivInState.isUniformlyC11InState [ProperSpace E]
    {f : E → F → E} {U : Set F} (hf : HasLocallyLipschitzFDerivInState f U) :
    IsUniformlyC11InState f U :=
  isUniformlyC11InState_of_closedBall_lipschitz_fderiv hf.1
    fun _ hR ↦ hf.exists_closedBall_lipschitz hR

end StateSemiconcavity

section PetrovCondition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Petrov inward-pointing controllability condition $(H_4)$ on a collar `targetCollar K σ \ K`:
`0 < μ`, `0 < σ`, and for every `z ∈ targetCollar K σ \ K` there exist a control value `u ∈ U`
and a metric projection `π ∈ K` realizing `Metric.infDist z K = ‖z - π‖` such that
`inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ -μ`. -/
def HasPetrovCondition (f : E → F → E) (U : Set F) (K : Set E) (μ σ : ℝ) : Prop :=
  0 < μ ∧ 0 < σ ∧
    ∀ z ∈ targetCollar K σ \ K,
      ∃ u ∈ U, ∃ π ∈ K,
        Metric.infDist z K = ‖z - π‖ ∧
        inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ -μ

theorem hasPetrovCondition_def (f : E → F → E) (U : Set F) (K : Set E) (μ σ : ℝ) :
    HasPetrovCondition f U K μ σ =
      (0 < μ ∧ 0 < σ ∧ ∀ z ∈ targetCollar K σ \ K, ∃ u ∈ U, ∃ π ∈ K,
        Metric.infDist z K = ‖z - π‖ ∧ inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ -μ) := rfl

@[simp, grind =]
theorem hasPetrovCondition_iff {f : E → F → E} {U : Set F} {K : Set E} {μ σ : ℝ} :
    HasPetrovCondition f U K μ σ ↔
      0 < μ ∧ 0 < σ ∧ ∀ z ∈ targetCollar K σ \ K, ∃ u ∈ U, ∃ π ∈ K,
        Metric.infDist z K = ‖z - π‖ ∧ inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ -μ := Iff.rfl

theorem HasPetrovCondition.mu_pos {f : E → F → E} {U : Set F} {K : Set E} {μ σ : ℝ}
    (hp : HasPetrovCondition f U K μ σ) : 0 < μ := hp.1

theorem HasPetrovCondition.sigma_pos {f : E → F → E} {U : Set F} {K : Set E} {μ σ : ℝ}
    (hp : HasPetrovCondition f U K μ σ) : 0 < σ := hp.2.1

theorem HasPetrovCondition.exists_control {f : E → F → E} {U : Set F} {K : Set E} {μ σ : ℝ}
    (hp : HasPetrovCondition f U K μ σ) {z : E} (hz : z ∈ targetCollar K σ \ K) :
    ∃ u ∈ U, ∃ π ∈ K,
      Metric.infDist z K = ‖z - π‖ ∧ inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ -μ := hp.2.2 z hz

/-- Unnormalized inner-product form of the Petrov condition: for every `z ∈ targetCollar K σ \ K`,
there exist `u ∈ U` and `π ∈ K` with `Metric.infDist z K = ‖z - π‖` and
`inner ℝ (f z u) (z - π) ≤ -μ * Metric.infDist z K`. -/
theorem HasPetrovCondition.exists_control_inner {f : E → F → E} {U : Set F} {K : Set E} {μ σ : ℝ}
    (hp : HasPetrovCondition f U K μ σ) {z : E} (hz : z ∈ targetCollar K σ \ K) :
    ∃ u ∈ U, ∃ π ∈ K,
      Metric.infDist z K = ‖z - π‖ ∧
      inner ℝ (f z u) (z - π) ≤ -μ * Metric.infDist z K := by
  obtain ⟨u, huU, π, hπK, hdist, hinner⟩ := hp.exists_control hz
  refine ⟨u, huU, π, hπK, hdist, ?_⟩
  have hz_ne : z - π ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ hπK)
  have hnorm_pos : 0 < ‖z - π‖ := norm_pos_iff.mpr hz_ne
  rw [inner_smul_right, inv_mul_eq_div, div_le_iff₀ hnorm_pos] at hinner
  rwa [hdist]

/-- Under `IsBoundedLipschitzDynamics f U M L` and `HasPetrovCondition f U K μ σ`, whenever the
punctured collar `targetCollar K σ \ K` is nonempty, Cauchy–Schwarz yields `μ ≤ M`. -/
theorem HasPetrovCondition.mu_le_M [TopologicalSpace F] {f : E → F → E} {U : Set F} {K : Set E}
    {μ σ M L : ℝ} (hp : HasPetrovCondition f U K μ σ)
    (hf : IsBoundedLipschitzDynamics f U M L)
    (hne : (targetCollar K σ \ K).Nonempty) : μ ≤ M := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨u, huU, π, hπK, _, hinner⟩ := hp.exists_control hz
  have hz_ne : z - π ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ hπK)
  have hnorm_pos : 0 < ‖z - π‖ := norm_pos_iff.mpr hz_ne
  have hunit : ‖‖z - π‖⁻¹ • (z - π)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hcs : -inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π)) ≤ ‖f z u‖ := by
    calc -inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π))
        ≤ |inner ℝ (f z u) (‖z - π‖⁻¹ • (z - π))| := neg_le_abs _
      _ ≤ ‖f z u‖ * ‖‖z - π‖⁻¹ • (z - π)‖ := abs_real_inner_le_norm _ _
      _ = ‖f z u‖ := by rw [hunit, mul_one]
  exact (neg_le_neg hinner |>.trans' (by ring_nf; exact le_rfl)).trans
    (hcs.trans (hf.norm_le z huU))

/-- In a nontrivial real inner product space, `HasPetrovCondition f U K μ σ` and
`IsBoundedLipschitzDynamics f U M L` imply `μ ≤ M` whenever `K` is nonempty and bounded. -/
theorem HasPetrovCondition.mu_le_M_of_isBounded [Nontrivial E] [TopologicalSpace F]
    {f : E → F → E} {U : Set F} {K : Set E} {μ σ M L : ℝ}
    (hp : HasPetrovCondition f U K μ σ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K) : μ ≤ M :=
  hp.mu_le_M hf (nonempty_targetCollar_diff hKne hKbdd hp.sigma_pos)

end PetrovCondition

end Papers.arxiv_2304_13569
