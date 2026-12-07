module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v1), https://arxiv.org/abs/2311.16986v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16986.FilippovConsensus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Kernel Bounded-Confidence Opinion Dynamics

This module formalizes Section 2 of Bakaryan, Gu, Hovakimyan, Abdelzaher, and Lebiere,
*Multi-population opinion dynamics model* (`arXiv:2311.16986v1`), under standard Lean axioms:
the local-kernel model (`localKernelNorm`, `localKernelField`, `boundedConfidenceCutoff`),
Proposition 2.2 global Filippov well-posedness and invariance (`localKernel_wellPosed`), the
diagonal-positivity sharpness counterexample (`localKernel_not_antitone_sMax_of_zero_kernel`),
Remark 2.3 global $C^1$ regularity and uniqueness (`localKernel_unique_c1_of_locallyLipschitz`),
concrete kernels (`uniformKernel`, `triangularKernel`, `exponentialKernel`, `resistanceKernel`),
population-specific and static multi-population dynamics (`popKernelNorm`, `popKernelField`,
`popKernel_wellPosed`, `staticMultiPopNorm`, `staticMultiPopField`, `staticMultiPop_wellPosed`),
and $N = 3$ multi-agent witnesses.

## Main declarations

- `Papers.arxiv_2311_16986.boundedConfidenceCutoff`,
  `Papers.arxiv_2311_16986.localKernelNorm`, `Papers.arxiv_2311_16986.localKernelField`.
- `Papers.arxiv_2311_16986.localKernel_wellPosed`,
  `Papers.arxiv_2311_16986.localKernel_not_antitone_sMax_of_zero_kernel`,
  `Papers.arxiv_2311_16986.localKernel_unique_c1_of_locallyLipschitz`.
- `Papers.arxiv_2311_16986.uniformKernel`, `Papers.arxiv_2311_16986.triangularKernel`,
  `Papers.arxiv_2311_16986.exponentialKernel`, `Papers.arxiv_2311_16986.resistanceKernel`.
- `Papers.arxiv_2311_16986.popKernelField`, `Papers.arxiv_2311_16986.popKernel_wellPosed`,
  `Papers.arxiv_2311_16986.staticMultiPopField`,
  `Papers.arxiv_2311_16986.staticMultiPop_wellPosed`.

## Source correspondence

- `Multi-population-v2.tex`, Section 2:
  - `\eqref{general_dyn-2}`, `\eqref{weights}`, `\eqref{def-Fi}`:
    `localKernelNorm`, `localKernelField`, `localKernelField_eq_sum_sub`,
    `boundedConfidenceCutoff`.
  - Proposition 2.2: `localKernel_wellPosed`,
    `localKernel_not_antitone_sMax_of_zero_kernel`.
  - Remark 2.3 (lines 393--396): `localKernel_unique_c1_of_locallyLipschitz`.
  - Subsection 2.2 (`\eqref{uniform}`, unnumbered triangular kernel equation on lines 411--416,
    `\eqref{expo}`): `uniformKernel`, `localKernelField_uniformKernel_eq_hegselmannKrause`,
    `uniformKernel_wellPosed`, `triangularKernel`, `triangularKernel_wellPosed_unique_c1`,
    `exponentialKernel`, `squaredExponentialKernel`, `ornsteinUhlenbeckKernel`,
    `exponentialKernel_wellPosed`.
  - Subsection 2.3, Example 2.5 (`\eqref{combi_kernel_1}`, lines 456--478): `resistanceKernel`,
    `resistanceKernel_zero_left`, `resistanceKernel_anti_abs`, `resistanceKernel_wellPosed`,
    `resistanceKernel_id_wellPosed`.
  - Subsection 2.4 (`\label{subsec:multi_p}`, `\eqref{general_dyn-3}`):
    `popKernelNorm`, `popKernelField`, `popKernel_wellPosed`, `staticMultiPopNorm`,
    `staticMultiPopField`, `staticMultiPop_wellPosed`.

## Formalization Notes

None for Section 2.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 6. Local Kernel Bounded-Confidence Model, Well-Posedness, Sharpness, and $C^1$ Uniqueness -/

section LocalKernelModel

/-- Bounded-confidence cutoff of a state-dependent kernel: `κ(x, y)` if `d(x, y) ≤ ε` and `0`
otherwise. -/
noncomputable def boundedConfidenceCutoff (κ : ℝ → ℝ → ℝ) (x y ε : ℝ) : ℝ :=
  if opinionDist x y ≤ ε then κ x y else 0

theorem boundedConfidenceCutoff_def (κ : ℝ → ℝ → ℝ) (x y ε : ℝ) :
    boundedConfidenceCutoff κ x y ε = if opinionDist x y ≤ ε then κ x y else 0 := by rfl

@[simp, grind =]
theorem boundedConfidenceCutoff_of_le {κ : ℝ → ℝ → ℝ} {x y ε : ℝ} (h : opinionDist x y ≤ ε) :
    boundedConfidenceCutoff κ x y ε = κ x y :=
  ite_eq_left h

@[simp, grind =]
theorem boundedConfidenceCutoff_of_gt {κ : ℝ → ℝ → ℝ} {x y ε : ℝ} (h : ε < opinionDist x y) :
    boundedConfidenceCutoff κ x y ε = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- Local-kernel normalization factor
$Z(X^i, \varepsilon_i) = \sum_{j=1}^N \kappa_d(X^i, X^j, \varepsilon_i)$. -/
def localKernelNorm {N : ℕ} (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
  (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (fun Z k j ↦ κ_d (Z k) (Z j) (ε k)) X i

/-- Local-kernel bounded-confidence vector field
$F_i(X) = -\alpha_i X^i + \frac{\alpha_i}{Z} \sum_{j=1}^N \kappa_d(X^i, X^j, \varepsilon_i) X^j$. -/
noncomputable def localKernelField {N : ℕ} (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (fun Z k j ↦ κ_d (Z k) (Z j) (ε k))

theorem localKernelNorm_def {N : ℕ} (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    localKernelNorm ε κ_d X i = ∑ j : Fin N, κ_d (X i) (X j) (ε i) :=
  consensusNorm_def (fun Z k j ↦ κ_d (Z k) (Z j) (ε k)) X i

theorem localKernelField_def {N : ℕ} (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    localKernelField α ε κ_d X i =
      -α i * X i + (α i / localKernelNorm ε κ_d X i) *
        ∑ j : Fin N, κ_d (X i) (X j) (ε i) * X j :=
  consensusField_def α (fun Z k j ↦ κ_d (Z k) (Z j) (ε k)) X i

/-- Equivalent difference-averaging representation of `localKernelField` when
`localKernelNorm ε κ_d X i ≠ 0`. -/
theorem localKernelField_eq_sum_sub {N : ℕ} (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) (hZ : localKernelNorm ε κ_d X i ≠ 0) :
    localKernelField α ε κ_d X i =
      α i * ∑ j : Fin N, (κ_d (X i) (X j) (ε i) / localKernelNorm ε κ_d X i) * (X j - X i) :=
  consensusField_eq_sum_sub α (fun Z k j ↦ κ_d (Z k) (Z j) (ε k)) X i hZ

/-- **Global Filippov well-posedness and $\Omega^N$ invariance of the local-kernel dynamics.**
Under `0 ≤ α i`, piecewise continuity of each `(x, y) ↦ κ_d x y (ε i)` with values in `[0, 1]`,
uniform diagonal lower bound `δ₀ ≤ κ_d x x (ε i)` on `opinionSpace = [-1, 1]`, and initial profile
`X₀ ∈ opinionCube N`:
1. there exists a global Filippov solution `X` with `X 0 = X₀` staying in `opinionCube N` on
   `[0, ∞)`, with `δ₀ ≤ localKernelNorm ε κ_d (X t) i`, `MonotoneOn (sMin ∘ X) (Set.Ici 0)`, and
   `AntitoneOn (sMax ∘ X) (Set.Ici 0)`; and
2. every Filippov solution `Y` of `localKernelField α ε κ_d` starting in `opinionCube N` stays in
   `opinionCube N` for all `t ≥ 0`. -/
theorem localKernel_wellPosed {N : ℕ} [NeZero N]
    {α ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)))
    (hκ_mem : ∀ i x y, κ_d x y (ε i) ∈ Set.Icc 0 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ≤ localKernelNorm ε κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ := fun Z i j ↦ κ_d (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    change Measurable ((fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)) ∘ fun Z : Fin N → ℝ ↦ (Z i, Z j))
    exact (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hW_nonneg : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦ (hκ_mem i (Z i) (Z j)).1
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δ₀ ≤ W₀ Z i i := fun Z hZ i ↦
    hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i)
  refine ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nonneg hδ₀ hW_diag hX₀,
    fun Y hY0 hYsol ↦
      opinionCube_invariant_of_filippovSolution_consensusField hα hW_nonneg hY0 hYsol⟩

/-- **Diagonal-positivity sharpness counterexample.**
When `δ₀ = 0` (`κ_d ≡ 0`), with `N = 1`, `α ≡ 1`, and `X₀ ≡ -1 ∈ opinionCube 1`, the Filippov
solution `X t = fun _ ↦ -Real.exp (-t)` has `localKernelNorm ε (fun _ _ _ ↦ 0) (X t) 0 = 0` and
`sMax (X t) = -Real.exp (-t)`, which is strictly increasing on `[0, ∞)` (refuting both positive
normalization and `AntitoneOn (sMax ∘ X) (Set.Ici 0)`). -/
theorem localKernel_not_antitone_sMax_of_zero_kernel :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let ε : Fin 1 → ℝ := fun _ ↦ 1
    let κ_d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let X : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.exp (-t)
    X 0 ∈ opinionCube 1 ∧
      IsFilippovSolution (localKernelField α ε κ_d) 0 X ∧
      (∀ t ≥ 0, localKernelNorm ε κ_d (X t) 0 = 0) ∧
      ¬ AntitoneOn (sMax ∘ X) (Set.Ici 0) := by
  intro α ε κ_d X
  have hF_eq : localKernelField α ε κ_d = fun Z ↦ -Z := by
    ext Z i; simp [localKernelField_def, localKernelNorm_def, α, κ_d]
  have hX_cont : Continuous X :=
    continuous_pi fun _ ↦ (Real.continuous_exp.comp continuous_neg).neg
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (-X t) t := fun t ↦ by
    let e : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-s)) (-(Real.exp (-t) * -1)) t :=
      (hasDerivAt_neg t).exp.neg
    rw [show -(Real.exp (-t) * -1) = Real.exp (-t) by ring] at h1
    have h2 := e.hasFDerivAt.comp_hasDerivAt t h1
    have heqX : e ∘ (fun s ↦ -Real.exp (-s)) = X := by ext s _; simp [e, X]
    have heqv : e (Real.exp (-t)) = -X t := by ext _; simp [e, X]
    rwa [heqX, heqv] at h2
  have hsol : IsFilippovSolution (localKernelField α ε κ_d) 0 X := by
    rw [hF_eq]
    refine ⟨continuous_neg.measurable, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ -X t, (hX_cont.neg).intervalIntegrable _ _, fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_deriv s) ((hX_cont.neg).intervalIntegrable 0 t)
      ext i
      have hftc_i := congrFun hftc i
      simp only [Pi.sub_apply] at hftc_i
      simp only [Pi.add_apply]
      linarith
    · refine Eventually.of_forall fun _ ↦ ?_
      rw [filippovConvexification_eq_singleton_of_continuousAt continuous_neg.continuousAt]
      exact Set.mem_singleton _
  have hX0_cube : X 0 ∈ opinionCube 1 := fun _ ↦ ⟨by simp [X], by simp [X]⟩
  refine ⟨hX0_cube, hsol, fun _ _ ↦ by simp [localKernelNorm_def, κ_d], fun hanti ↦ ?_⟩
  have hle : (sMax ∘ X) 1 ≤ (sMax ∘ X) 0 := hanti (by norm_num) (by norm_num) zero_le_one
  have hs0 : (sMax ∘ X) 0 = -1 := by
    change sMax (X 0) = -1
    refine le_antisymm (sMax_le_iff.mpr fun _ ↦ by simp [X])
      (by simpa [X] using le_sMax (X 0) 0)
  have hs1 : (sMax ∘ X) 1 = -Real.exp (-1) := by
    change sMax (X 1) = -Real.exp (-1)
    refine le_antisymm (sMax_le_iff.mpr fun _ ↦ by simp [X])
      (by simpa [X] using le_sMax (X 1) 0)
  rw [hs0, hs1] at hle
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Global $C^1$ regularity and uniqueness for locally Lipschitz local kernels.**
If each `(x, y) ↦ κ_d x y (ε i)` is locally Lipschitz on `ℝ × ℝ` with values in `[0, 1]` and
uniform diagonal lower bound `δ₀ ≤ κ_d x x (ε i)` on `opinionSpace`, and `0 ≤ α i`, then:
1. every Filippov solution `X` of `localKernelField α ε κ_d` starting in `opinionCube N` stays in
   `opinionCube N` and is a classical $C^1$ ODE solution on `[0, ∞)` (`ContDiffOn ℝ 1 X (Set.Ici 0)`
   with `HasDerivWithinAt X (localKernelField α ε κ_d (X t)) (Set.Ici 0) t` for all `t ≥ 0`); and
2. any two such Filippov solutions `X₁, X₂` with `X₁ 0 = X₂ 0 ∈ opinionCube N` satisfy
   `∀ t ≥ 0, X₁ t = X₂ t`. -/
theorem localKernel_unique_c1_of_locallyLipschitz {N : ℕ} [NeZero N]
    {α ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hκ_lip : ∀ i, LocallyLipschitz (fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)))
    (hκ_mem : ∀ i x y, κ_d x y (ε i) ∈ Set.Icc 0 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i)) :
    (∀ X : ℝ → Fin N → ℝ, X 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε κ_d) 0 X →
      ContDiffOn ℝ 1 X (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivWithinAt X (localKernelField α ε κ_d (X t)) (Set.Ici 0) t) ∧
    (∀ X₁ X₂ : ℝ → Fin N → ℝ, X₁ 0 ∈ opinionCube N → X₁ 0 = X₂ 0 →
      IsFilippovSolution (localKernelField α ε κ_d) 0 X₁ →
      IsFilippovSolution (localKernelField α ε κ_d) 0 X₂ →
      ∀ t ≥ 0, X₁ t = X₂ t) := by
  let F := localKernelField α ε κ_d
  have hκ_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)) := fun i ↦
    (hκ_lip i).continuous
  have hsum_cont : ∀ g : Fin N → (Fin N → ℝ) → ℝ,
      (∀ j, Continuous (g j)) → Continuous (fun Z : Fin N → ℝ ↦ ∑ j : Fin N, g j Z) :=
    fun g hg ↦ by
      have h1 : Continuous (∑ j : Fin N, g j) :=
        Finset.sum_induction g Continuous (fun _ _ hf₁ hf₂ ↦ hf₁.add hf₂) continuous_const
          fun j _ ↦ hg j
      have heq : (fun Z : Fin N → ℝ ↦ ∑ j : Fin N, g j Z) = ∑ j : Fin N, g j := by
        ext Z; simp
      rwa [heq]
  have hZ_cont : ∀ i, Continuous (fun Z : Fin N → ℝ ↦ localKernelNorm ε κ_d Z i) := fun i ↦ by
    simp_rw [localKernelNorm_def]
    exact hsum_cont (fun j Z ↦ κ_d (Z i) (Z j) (ε i)) fun j ↦ by
      change Continuous ((fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)) ∘ fun Z : Fin N → ℝ ↦ (Z i, Z j))
      exact (hκ_cont i).comp ((continuous_apply i).prodMk (continuous_apply j))
  let U : Set (Fin N → ℝ) := {Z : Fin N → ℝ | ∀ i, δ₀ / 2 < localKernelNorm ε κ_d Z i}
  have hU_open : IsOpen U := by
    have heqU : U = ⋂ i : Fin N, {Z : Fin N → ℝ | δ₀ / 2 < localKernelNorm ε κ_d Z i} := by
      ext Z; simp [U]
    rw [heqU]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hZ_cont i)
  have hcube_sub : opinionCube N ⊆ U := fun Z hZ i ↦ by
    rw [localKernelNorm_def]
    exact (half_lt_self hδ₀).trans_le <|
      (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i)).trans
        (Finset.single_le_sum (fun j _ ↦ (hκ_mem i (Z i) (Z j)).1) (Finset.mem_univ i))
  have hF_contOn : ContinuousOn F U := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp_rw [F, localKernelField_def]
    have h1 : ContinuousOn (fun Z : Fin N → ℝ ↦ -α i * Z i) U :=
      (continuous_const.mul (continuous_apply i)).continuousOn
    have hZ_ne : ∀ Z ∈ U, localKernelNorm ε κ_d Z i ≠ 0 := fun Z hZ ↦
      ((half_pos hδ₀).trans (hZ i)).ne'
    have h2 : ContinuousOn (fun Z : Fin N → ℝ ↦ α i / localKernelNorm ε κ_d Z i) U :=
      continuousOn_const.div (hZ_cont i).continuousOn hZ_ne
    have h3 : ContinuousOn (fun Z : Fin N → ℝ ↦ ∑ j : Fin N, κ_d (Z i) (Z j) (ε i) * Z j) U :=
      (hsum_cont (fun j Z ↦ κ_d (Z i) (Z j) (ε i) * Z j) fun j ↦ by
        have hcomp : Continuous (fun Z : Fin N → ℝ ↦ κ_d (Z i) (Z j) (ε i)) := by
          change Continuous ((fun p : ℝ × ℝ ↦ κ_d p.1 p.2 (ε i)) ∘ fun Z : Fin N → ℝ ↦ (Z i, Z j))
          exact (hκ_cont i).comp ((continuous_apply i).prodMk (continuous_apply j))
        exact hcomp.mul (continuous_apply j)).continuousOn
    exact h1.add (h2.mul h3)
  have hF_locLip : ∀ X ∈ opinionCube N, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L F (Metric.ball X r) := by
    intro X hX
    have hκ_ball : ∀ i j : Fin N, ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L (fun Z : Fin N → ℝ ↦ κ_d (Z i) (Z j) (ε i)) (Metric.ball X r) := by
      intro i j
      obtain ⟨K, t, ht, hKt⟩ := (hκ_lip i) (X i, X j)
      let π : (Fin N → ℝ) → ℝ × ℝ := fun Z ↦ (Z i, Z j)
      have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun A B ↦ by
        rw [NNReal.coe_one, one_mul, Prod.dist_eq]
        exact max_le (dist_le_pi_dist A B i) (dist_le_pi_dist A B j)
      have hpre : π ⁻¹' t ∈ 𝓝 X := (hπ_lip.continuous.continuousAt).preimage_mem_nhds ht
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨r, hr, K * 1, hKt.comp (hπ_lip.lipschitzOnWith) (fun _ hz ↦ hr_sub hz)⟩
    have hZ_ball : ∀ i : Fin N, ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L (fun Z : Fin N → ℝ ↦ localKernelNorm ε κ_d Z i) (Metric.ball X r) := by
      intro i
      choose rj hrj Lj hLj using hκ_ball i
      let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rj
      have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hrj j
      let L : ℝ≥0 := ∑ j : Fin N, Lj j
      refine ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_⟩
      rw [Real.dist_eq]
      simp only [localKernelNorm_def, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, (κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i))|
          ≤ ∑ j : Fin N, |κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, (Lj j : ℝ) * dist A B := Finset.sum_le_sum fun j _ ↦ by
            simpa [Real.dist_eq] using (hLj j).dist_le_mul A
              (Metric.ball_subset_ball (Finset.inf'_le rj (Finset.mem_univ j)) hA) B
              (Metric.ball_subset_ball (Finset.inf'_le rj (Finset.mem_univ j)) hB)
        _ = (L : ℝ) * dist A B := by simp [L, Finset.sum_mul]
    have hF_coord : ∀ i : Fin N, ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L (fun Z : Fin N → ℝ ↦ F Z i) (Metric.ball X r) := by
      intro i
      obtain ⟨rU, hrU, hUr⟩ := Metric.isOpen_iff.mp hU_open X (hcube_sub hX)
      obtain ⟨rZ, hrZ, LZ, hLZ⟩ := hZ_ball i
      choose rj hrj Lj hLj using hκ_ball i
      let r1 : ℝ := min 1 (min rU rZ)
      let r : ℝ := min r1 (Finset.univ.inf' Finset.univ_nonempty rj)
      have hr : 0 < r := lt_min (lt_min zero_lt_one (lt_min hrU hrZ))
        ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hrj j)
      have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have hr_leU : r ≤ rU := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hr_leZ : r ≤ rZ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hX_norm : ‖X‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun j ↦ by simpa [Real.norm_eq_abs, abs_le] using hX j
      let B₀ : ℝ := 2
      let Msum : ℝ := (Fintype.card (Fin N) : ℝ) * B₀
      let C_sum : ℝ := ∑ j : Fin N, ((Lj j : ℝ) * B₀ + 1)
      let S_bound : ℝ := C_sum + Msum * (LZ : ℝ) / (δ₀ / 2)
      let Ltot : ℝ≥0 := ⟨|α i| + |α i| / (δ₀ / 2) * S_bound, by positivity⟩
      refine ⟨r, hr, Ltot, LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_⟩
      have hAU : A ∈ U := hUr (Metric.ball_subset_ball hr_leU hA)
      have hBU : B ∈ U := hUr (Metric.ball_subset_ball hr_leU hB)
      have hZA_gt : δ₀ / 2 < localKernelNorm ε κ_d A i := hAU i
      have hZB_gt : δ₀ / 2 < localKernelNorm ε κ_d B i := hBU i
      have hB_le : ∀ j : Fin N, |B j| ≤ B₀ := fun j ↦ by
        have hBX : ‖B - X‖ < 1 := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp (Metric.ball_subset_ball hr_le1 hB)
        have hBj : |B j| ≤ ‖B‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm B j
        have hBn : ‖B‖ ≤ 2 := by linarith [norm_sub_norm_le B X]
        linarith
      have hA_le : ∀ j : Fin N, |A j| ≤ B₀ := fun j ↦ by
        have hAX : ‖A - X‖ < 1 := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp (Metric.ball_subset_ball hr_le1 hA)
        have hAj : |A j| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm A j
        have hAn : ‖A‖ ≤ 2 := by linarith [norm_sub_norm_le A X]
        linarith
      let num (Z : Fin N → ℝ) : ℝ := ∑ j : Fin N, κ_d (Z i) (Z j) (ε i) * Z j
      have hnum_B : |num B| ≤ Msum := by
        calc |num B| ≤ ∑ j : Fin N, |κ_d (B i) (B j) (ε i) * B j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, B₀ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hκ_mem i (B i) (B j)).1]
              exact (mul_le_mul (hκ_mem i (B i) (B j)).2 (hB_le j)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul B₀)
          _ = Msum := by simp [Msum]
      have hnum_lip : |num A - num B| ≤ C_sum * dist A B := by
        simp only [num, C_sum, ← Finset.sum_sub_distrib]
        calc |∑ j : Fin N, (κ_d (A i) (A j) (ε i) * A j - κ_d (B i) (B j) (ε i) * B j)|
            ≤ ∑ j : Fin N, |κ_d (A i) (A j) (ε i) * A j - κ_d (B i) (B j) (ε i) * B j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, ((Lj j : ℝ) * B₀ + 1) * dist A B := Finset.sum_le_sum fun j _ ↦ by
              have hrj_le : r ≤ rj j :=
                (min_le_right _ _).trans (Finset.inf'_le rj (Finset.mem_univ j))
              have hκ_d : |κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)| ≤
                  (Lj j : ℝ) * dist A B := by
                simpa [Real.dist_eq] using (hLj j).dist_le_mul A
                  (Metric.ball_subset_ball hrj_le hA) B (Metric.ball_subset_ball hrj_le hB)
              have hA_d : |A j - B j| ≤ dist A B := by
                rw [← Real.dist_eq]; exact dist_le_pi_dist A B j
              have hsplit : κ_d (A i) (A j) (ε i) * A j - κ_d (B i) (B j) (ε i) * B j =
                  (κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)) * A j +
                    κ_d (B i) (B j) (ε i) * (A j - B j) := by ring
              rw [hsplit]
              calc |(κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)) * A j +
                    κ_d (B i) (B j) (ε i) * (A j - B j)|
                  ≤ |(κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)) * A j| +
                      |κ_d (B i) (B j) (ε i) * (A j - B j)| := abs_add_le _ _
                _ = |κ_d (A i) (A j) (ε i) - κ_d (B i) (B j) (ε i)| * |A j| +
                      |κ_d (B i) (B j) (ε i)| * |A j - B j| := by rw [abs_mul, abs_mul]
                _ ≤ ((Lj j : ℝ) * dist A B) * B₀ + 1 * dist A B := by
                    refine add_le_add (mul_le_mul hκ_d (hA_le j) (abs_nonneg _) (by positivity))
                      (mul_le_mul (by
                        rw [abs_of_nonneg (hκ_mem i (B i) (B j)).1]
                        exact (hκ_mem i (B i) (B j)).2) hA_d (abs_nonneg _) zero_le_one)
                _ = ((Lj j : ℝ) * B₀ + 1) * dist A B := by ring
          _ = (∑ j : Fin N, ((Lj j : ℝ) * B₀ + 1)) * dist A B := by rw [← Finset.sum_mul]
      have hZ_diff : |localKernelNorm ε κ_d A i - localKernelNorm ε κ_d B i| ≤
          (LZ : ℝ) * dist A B := by
        simpa [Real.dist_eq] using hLZ.dist_le_mul A (Metric.ball_subset_ball hr_leZ hA) B
          (Metric.ball_subset_ball hr_leZ hB)
      have hZA_pos : 0 < localKernelNorm ε κ_d A i := (half_pos hδ₀).trans hZA_gt
      have hZB_pos : 0 < localKernelNorm ε κ_d B i := (half_pos hδ₀).trans hZB_gt
      have hq_split : num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i =
          (num A - num B) / localKernelNorm ε κ_d A i +
            num B * (localKernelNorm ε κ_d B i - localKernelNorm ε κ_d A i) /
              (localKernelNorm ε κ_d A i * localKernelNorm ε κ_d B i) := by
        field_simp [hZA_pos.ne', hZB_pos.ne']; ring
      have hq_bound : |num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i| ≤
          (S_bound / (δ₀ / 2)) * dist A B := by
        rw [hq_split]
        have hd0 : 0 < δ₀ / 2 := half_pos hδ₀
        have h1 : |(num A - num B) / localKernelNorm ε κ_d A i| ≤
            (C_sum / (δ₀ / 2)) * dist A B := by
          rw [abs_div, abs_of_pos hZA_pos]
          calc |num A - num B| / localKernelNorm ε κ_d A i
              ≤ C_sum * dist A B / (δ₀ / 2) :=
                div_le_div₀ (by positivity) hnum_lip hd0 hZA_gt.le
            _ = (C_sum / (δ₀ / 2)) * dist A B := by ring
        have h2 : |num B * (localKernelNorm ε κ_d B i - localKernelNorm ε κ_d A i) /
              (localKernelNorm ε κ_d A i * localKernelNorm ε κ_d B i)| ≤
            (Msum * (LZ : ℝ) / ((δ₀ / 2) * (δ₀ / 2))) * dist A B := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hZA_pos hZB_pos), abs_sub_comm]
          have hnum_prod : |num B| * |localKernelNorm ε κ_d A i - localKernelNorm ε κ_d B i| ≤
              Msum * ((LZ : ℝ) * dist A B) :=
            mul_le_mul hnum_B hZ_diff (abs_nonneg _) (by positivity)
          have hden_ge :
              (δ₀ / 2) * (δ₀ / 2) ≤ localKernelNorm ε κ_d A i * localKernelNorm ε κ_d B i :=
            mul_le_mul hZA_gt.le hZB_gt.le hd0.le hZA_pos.le
          calc |num B| * |localKernelNorm ε κ_d A i - localKernelNorm ε κ_d B i| /
                (localKernelNorm ε κ_d A i * localKernelNorm ε κ_d B i)
              ≤ Msum * ((LZ : ℝ) * dist A B) / ((δ₀ / 2) * (δ₀ / 2)) :=
                div_le_div₀ (by positivity) hnum_prod (mul_pos hd0 hd0) hden_ge
            _ = (Msum * (LZ : ℝ) / ((δ₀ / 2) * (δ₀ / 2))) * dist A B := by ring
        have hsum_s : (C_sum / (δ₀ / 2)) * dist A B +
            (Msum * (LZ : ℝ) / ((δ₀ / 2) * (δ₀ / 2))) * dist A B =
            (S_bound / (δ₀ / 2)) * dist A B := by
          dsimp only [S_bound]; field_simp [hd0.ne']
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq hsum_s)
      have hAi_d : |A i - B i| ≤ dist A B := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist A B i
      have hF_diff : F A i - F B i = -α i * (A i - B i) +
          α i * (num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i) := by
        simp only [F, localKernelField_def, num]; ring
      rw [Real.dist_eq, hF_diff]
      calc |-α i * (A i - B i) +
            α i * (num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i)|
          ≤ |-α i * (A i - B i)| +
              |α i * (num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i)| :=
            abs_add_le _ _
        _ = |α i| * |A i - B i| +
              |α i| * |num A / localKernelNorm ε κ_d A i - num B / localKernelNorm ε κ_d B i| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |α i| * dist A B + |α i| * ((S_bound / (δ₀ / 2)) * dist A B) :=
            add_le_add (mul_le_mul_of_nonneg_left hAi_d (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hq_bound (abs_nonneg _))
        _ = (Ltot : ℝ) * dist A B := by
            rw [show (Ltot : ℝ) = |α i| + |α i| / (δ₀ / 2) * S_bound from rfl]; ring
    choose ri hri Li hLi using hF_coord
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty ri
    have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hri i
    let L : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty Li
    refine ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_⟩
    refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
    have hi_le : r ≤ ri i := Finset.inf'_le ri (Finset.mem_univ i)
    have hLi_le : (Li i : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Finset.le_sup' Li (Finset.mem_univ i)
    exact ((hLi i).dist_le_mul A (Metric.ball_subset_ball hi_le hA) B
      (Metric.ball_subset_ball hi_le hB)).trans
      (mul_le_mul_of_nonneg_right hLi_le dist_nonneg)
  have hW_nonneg : ∀ (Z : Fin N → ℝ) (i j : Fin N), 0 ≤ κ_d (Z i) (Z j) (ε i) :=
    fun Z i j ↦ (hκ_mem i (Z i) (Z j)).1
  have hsol_ode : ∀ X : ℝ → Fin N → ℝ, X 0 ∈ opinionCube N → IsFilippovSolution F 0 X →
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
        ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Set.Ici 0) t := by
    intro X hX0 hXsol
    have hcube : ∀ t ≥ 0, X t ∈ opinionCube N :=
      opinionCube_invariant_of_filippovSolution_consensusField hα hW_nonneg hX0 hXsol
    have hX_cont : ContinuousOn X (Set.Ici 0) :=
      (ODE.isNonautDiffInclusionSolFrom_iff.mp hXsol.isSol).1
    have hrep_all : ∀ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T,
        X t = X 0 + ∫ s in (0 : ℝ)..t, F (X s) := by
      intro T hT t ht
      obtain ⟨v, _, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
        ((ODE.isNonautDiffInclusionSolFrom_iff.mp hXsol.isSol).2 T hT)
      have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), v s = F (X s) := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
        have hF_at : ContinuousAt F (X s) :=
          hF_contOn.continuousAt (hU_open.mem_nhds (hcube_sub (hcube s hsmem.1)))
        rwa [filippovConvexification_eq_singleton_of_continuousAt hF_at,
          Set.mem_singleton_iff] at hs
      have hint_eq : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, F (X s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with s hs hsmem
        rw [Set.uIoc_of_le ht.1] at hsmem
        exact hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩
      rw [hrep t ht, hint_eq]
    refine ⟨hcube, fun t ht ↦ ?_⟩
    let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    have hsub_0T : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right (by linarith)
    let Xext : ℝ → Fin N → ℝ := fun s ↦ X (max 0 s)
    have hXext_cont : Continuous Xext :=
      hX_cont.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
    have hXext_cube : ∀ s : ℝ, Xext s ∈ opinionCube N := fun s ↦ hcube (max 0 s) (le_max_left 0 s)
    have hFXext_cont : Continuous (fun s ↦ F (Xext s)) :=
      hF_contOn.comp_continuous hXext_cont fun s ↦ hcube_sub (hXext_cube s)
    have hFXext_int : IntervalIntegrable (fun s ↦ F (Xext s)) volume 0 T :=
      hFXext_cont.intervalIntegrable 0 T
    have hftc : HasDerivAt (fun u ↦ X 0 + ∫ s in (0 : ℝ)..u, F (Xext s)) (F (Xext t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hFXext_int.mono_set hsub_0T)
        (hFXext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hFXext_cont.continuousAt
      simpa using h1.const_add (X 0)
    have hev_on : (fun u ↦ X 0 + ∫ s in (0 : ℝ)..u, F (Xext s)) =ᶠ[𝓝[Set.Ici 0] t] X := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < T)),
        self_mem_nhdsWithin] with u huT hu0
      have hu_mem : u ∈ Set.Icc (0 : ℝ) T := ⟨hu0, huT.le⟩
      have hcongr : ∫ s in (0 : ℝ)..u, F (Xext s) = ∫ s in (0 : ℝ)..u, F (X s) := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Eventually.of_forall fun s hs ↦ ?_
        rw [Set.uIoc_of_le hu0] at hs
        simp [Xext, max_eq_right hs.1.le]
      rw [hcongr, (hrep_all T hT u hu_mem).symm]
    have hdw := hftc.hasDerivWithinAt (s := Set.Ici 0)
    rw [show Xext t = X t by simp [Xext, max_eq_right ht]] at hdw
    refine hdw.congr_of_eventuallyEq hev_on.symm ?_
    have heq_t : ∫ s in (0 : ℝ)..t, F (Xext s) = ∫ s in (0 : ℝ)..t, F (X s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        simp [Xext, max_eq_right hs.1]
    rw [heq_t, ← hrep_all T hT t ⟨ht, by linarith⟩]
  refine ⟨fun X hX0 hXsol ↦ ?_, fun X₁ X₂ hX0 h12 hsol₁ hsol₂ T hT ↦ ?_⟩
  · obtain ⟨hcube, hd⟩ := hsol_ode X hX0 hXsol
    have hcont_c1 : ContDiffOn ℝ 1 X (Set.Ici 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
        contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun h ↦ by contradiction, ?_⟩
      rw [contDiffOn_zero]
      have hFX_cont : ContinuousOn (fun t ↦ F (X t)) (Set.Ici 0) :=
        hF_contOn.comp (ODE.isNonautDiffInclusionSolFrom_iff.mp hXsol.isSol).1
          fun s hs ↦ hcube_sub (hcube s hs)
      have hderiv_eq : Set.EqOn (fun t ↦ fderivWithin ℝ X (Set.Ici 0) t)
          (fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (X t))) (Set.Ici 0) :=
        fun t ht ↦ (hd t ht).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici 0) t ht)
      have hcont_clm : ContinuousOn
          (fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (X t))) (Set.Ici 0) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ (Fin N → ℝ)
          (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hFX_cont
      exact hcont_clm.congr hderiv_eq
    exact ⟨hcont_c1, hd⟩
  · rcases hT.eq_or_lt with rfl | hT_pos
    · exact h12
    obtain ⟨hcube₁, hd₁⟩ := hsol_ode X₁ hX0 hsol₁
    obtain ⟨hcube₂, hd₂⟩ := hsol_ode X₂ (h12 ▸ hX0) hsol₂
    let K : Set (Fin N → ℝ) := X₁ '' Set.Icc 0 T ∪ X₂ '' Set.Icc 0 T
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        ((ODE.isNonautDiffInclusionSolFrom_iff.mp hsol₁.isSol).1.mono
          Set.Icc_subset_Ici_self)).union
        (isCompact_Icc.image_of_continuousOn
          ((ODE.isNonautDiffInclusionSolFrom_iff.mp hsol₂.isSol).1.mono
            Set.Icc_subset_Ici_self))
    have hK_sub : K ⊆ opinionCube N := by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact hcube₁ s hs.1
      · exact hcube₂ s hs.1
    have hball_cover : K ⊆ ⋃ Z ∈ K,
        Metric.ball Z (if hZ : Z ∈ opinionCube N then (hF_locLip Z hZ).choose / 2 else 1) := by
      intro Z hZ
      have hZc : Z ∈ opinionCube N := hK_sub hZ
      refine Set.mem_biUnion hZ (Metric.mem_ball_self ?_)
      simp only [dite_eq_left hZc]
      exact half_pos (hF_locLip Z hZc).choose_spec.1
    obtain ⟨S, hSK_sub, hS_fin, hSK⟩ := hK_comp.elim_finite_subcover_image
      (fun Z _ ↦ Metric.isOpen_ball) hball_cover
    have hS_ne : (hS_fin.toFinset).Nonempty := by
      have h0_mem : X₁ 0 ∈ K := Or.inl ⟨0, Set.left_mem_Icc.mpr hT_pos.le, rfl⟩
      obtain ⟨Z, hZS, _⟩ := Set.mem_iUnion₂.mp (hSK h0_mem)
      exact ⟨Z, hS_fin.mem_toFinset.mpr hZS⟩
    let δ : ℝ := hS_fin.toFinset.inf' hS_ne fun Z ↦
      if hZ : Z ∈ opinionCube N then (hF_locLip Z hZ).choose / 4 else 1
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun Z _ ↦ by
      split_ifs with hZc
      · exact div_pos (hF_locLip Z hZc).choose_spec.1 (by norm_num)
      · exact zero_lt_one
    let L₀ : ℝ≥0 := hS_fin.toFinset.sup' hS_ne fun Z ↦
      if hZ : Z ∈ opinionCube N then (hF_locLip Z hZ).choose_spec.2.choose else 0
    let B_F : ℝ := 2 * ‖α‖ * (1 + δ)
    let L_all : ℝ≥0 := max L₀ ⟨2 * B_F / δ, by positivity⟩
    let U_cov : Set (Fin N → ℝ) := ⋃ Z ∈ K, Metric.ball Z δ
    have hU_norm : ∀ A ∈ U_cov, ‖F A‖ ≤ B_F := fun A hA ↦ by
      obtain ⟨ZA, hZAK, hAZA⟩ := Set.mem_iUnion₂.mp hA
      have hZA_norm : ‖ZA‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun j ↦ by simpa [Real.norm_eq_abs, abs_le] using hK_sub hZAK j
      have hA_norm : ‖A‖ ≤ 1 + δ := by
        have h1 : ‖A - ZA‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hAZA
        linarith [norm_sub_norm_le A ZA]
      have h1 := norm_nonautConsensusField_le hα (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
        (fun _ Z i j ↦ (hκ_mem i (Z i) (Z j)).1) 0 A
      have heq0 : nonautConsensusField α (fun _ _ ↦ 1)
          (fun _ Z i j ↦ κ_d (Z i) (Z j) (ε i)) 0 A = F A := by
        ext i; simp [F, localKernelField_def, localKernelNorm_def, nonautConsensusField_def,
          nonautConsensusNorm_def]
      rw [heq0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hA_norm (by positivity))
    have hU_lip : LipschitzOnWith L_all F U_cov := by
      refine LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_
      rcases lt_or_ge (dist A B) δ with hAB | hAB
      · obtain ⟨Z, hZK, hAZ⟩ := Set.mem_iUnion₂.mp hA
        obtain ⟨W, hWS, hZW⟩ := Set.mem_iUnion₂.mp (hSK hZK)
        have hW_fin : W ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hWS
        have hW_cube : W ∈ opinionCube N := hK_sub (hSK_sub hWS)
        let rW := (hF_locLip W hW_cube).choose
        let LW := (hF_locLip W hW_cube).choose_spec.2.choose
        have hrW_pos : 0 < rW := (hF_locLip W hW_cube).choose_spec.1
        have hLW_lip : LipschitzOnWith LW F (Metric.ball W rW) :=
          (hF_locLip W hW_cube).choose_spec.2.choose_spec
        have hδ_le : δ ≤ rW / 4 := by
          have h1 := Finset.inf'_le (fun u ↦
            if h : u ∈ opinionCube N then (hF_locLip u h).choose / 4 else 1) hW_fin
          simpa only [dite_eq_left hW_cube] using h1
        have hZW' : dist Z W < rW / 2 := by
          simpa only [Metric.mem_ball, dite_eq_left hW_cube] using hZW
        have hAW : A ∈ Metric.ball W rW := by
          rw [Metric.mem_ball] at hAZ ⊢
          calc dist A W ≤ dist A Z + dist Z W := dist_triangle A Z W
            _ < δ + rW / 2 := add_lt_add hAZ hZW'
            _ ≤ rW / 4 + rW / 2 := by linarith
            _ < rW := by linarith
        have hBW : B ∈ Metric.ball W rW := by
          rw [Metric.mem_ball] at hAZ ⊢
          have hAW' : dist A W < δ + rW / 2 :=
            (dist_triangle A Z W).trans_lt (add_lt_add hAZ hZW')
          calc dist B W ≤ dist B A + dist A W := dist_triangle B A W
            _ = dist A B + dist A W := by rw [dist_comm]
            _ < δ + (δ + rW / 2) := add_lt_add hAB hAW'
            _ ≤ rW / 4 + (rW / 4 + rW / 2) := by linarith
            _ = rW := by ring
        have hLW_le : (LW : ℝ) ≤ (L_all : ℝ) := by
          have h1 : (if h : W ∈ opinionCube N then (hF_locLip W h).choose_spec.2.choose else 0) ≤
              L₀ := Finset.le_sup' (fun u ↦
            if h : u ∈ opinionCube N then (hF_locLip u h).choose_spec.2.choose else 0) hW_fin
          simp only [dite_eq_left hW_cube] at h1
          exact_mod_cast h1.trans (le_max_left _ _)
        exact (hLW_lip.dist_le_mul A hAW B hBW).trans
          (mul_le_mul_of_nonneg_right hLW_le dist_nonneg)
      · have hbound_le : 2 * B_F / δ ≤ (L_all : ℝ) := by
          exact_mod_cast (le_max_right L₀ ⟨2 * B_F / δ, by positivity⟩)
        calc dist (F A) (F B) = ‖F A - F B‖ := dist_eq_norm _ _
          _ ≤ ‖F A‖ + ‖F B‖ := norm_sub_le _ _
          _ ≤ B_F + B_F := add_le_add (hU_norm A hA) (hU_norm B hB)
          _ = (2 * B_F / δ) * δ := by field_simp [hδ_pos.ne']; ring
          _ ≤ (2 * B_F / δ) * dist A B := mul_le_mul_of_nonneg_left hAB (by positivity)
          _ ≤ (L_all : ℝ) * dist A B := mul_le_mul_of_nonneg_right hbound_le dist_nonneg
    have hX1_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T,
        HasDerivWithinAt X₁ (F (X₁ t)) (Set.Ici t) t := fun t ht ↦
      (hd₁ t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    have hX2_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T,
        HasDerivWithinAt X₂ (F (X₂ t)) (Set.Ici t) t := fun t ht ↦
      (hd₂ t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    have hX1_mem : ∀ t ∈ Set.Ico (0 : ℝ) T, X₁ t ∈ U_cov := fun t ht ↦
      Set.mem_biUnion (Or.inl ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩) (Metric.mem_ball_self hδ_pos)
    have hX2_mem : ∀ t ∈ Set.Ico (0 : ℝ) T, X₂ t ∈ U_cov := fun t ht ↦
      Set.mem_biUnion (Or.inr ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩) (Metric.mem_ball_self hδ_pos)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ F y) (s := fun _ ↦ U_cov)
      (K := L_all) (fun _ _ ↦ hU_lip)
      ((ODE.isNonautDiffInclusionSolFrom_iff.mp hsol₁.isSol).1.mono Set.Icc_subset_Ici_self)
      hX1_deriv hX1_mem
      ((ODE.isNonautDiffInclusionSolFrom_iff.mp hsol₂.isSol).1.mono Set.Icc_subset_Ici_self)
      hX2_deriv hX2_mem h12 (Set.right_mem_Icc.mpr hT_pos.le)

end LocalKernelModel

/-! ## 7. Concrete Local Kernels, Multi-Population Extensions, and Witnesses -/

section ConcreteKernels

/-- Uniform (Hegselmann--Krause) bounded-confidence kernel
$\kappa_d(x, y, \varepsilon) = \mathbf{1}_{|x - y| \le \varepsilon}$. -/
noncomputable def uniformKernel (x y ε : ℝ) : ℝ :=
  boundedConfidenceCutoff (fun _ _ ↦ 1) x y ε

theorem uniformKernel_def (x y ε : ℝ) :
    uniformKernel x y ε = if opinionDist x y ≤ ε then 1 else 0 := by rfl

@[simp, grind =]
theorem uniformKernel_of_le {x y ε : ℝ} (h : opinionDist x y ≤ ε) :
    uniformKernel x y ε = 1 :=
  ite_eq_left h

@[simp, grind =]
theorem uniformKernel_of_gt {x y ε : ℝ} (h : ε < opinionDist x y) :
    uniformKernel x y ε = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- `uniformKernel` takes values in `[0, 1]`. -/
theorem uniformKernel_mem (x y ε : ℝ) : uniformKernel x y ε ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [uniformKernel, boundedConfidenceCutoff]
  split_ifs <;> norm_num

/-- `(x, y) ↦ uniformKernel x y ε` is piecewise continuous on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_uniformKernel (ε : ℝ) :
    IsPiecewiseContinuous (fun p : ℝ × ℝ ↦ uniformKernel p.1 p.2 ε) := by
  simp_rw [uniformKernel_def, opinionDist_def]
  exact isPiecewiseContinuous_cutoff_of_continuous continuous_const ε

/-- Bounded-confidence neighborhood
$\mathcal{N}_i(X, \varepsilon_i) = \{j \mid |X^i - X^j| \le \varepsilon_i\}$. -/
noncomputable def confidenceNeighbors {N : ℕ} (X : Fin N → ℝ) (ε : ℝ) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ opinionDist (X i) (X j) ≤ ε

/-- Classical Hegselmann--Krause reduction: for `uniformKernel` with `0 ≤ ε i`,
`localKernelField α ε uniformKernel X i` equals
$\alpha_i \left(\frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i} X^j - X^i\right)$. -/
theorem localKernelField_uniformKernel_eq_hegselmannKrause {N : ℕ} (α ε : Fin N → ℝ)
    (hε : ∀ i, 0 ≤ ε i) (X : Fin N → ℝ) (i : Fin N) :
    localKernelField α ε uniformKernel X i =
      α i * ((∑ j ∈ confidenceNeighbors X (ε i) i, X j) /
        ((confidenceNeighbors X (ε i) i).card : ℝ) - X i) := by
  classical
  have hi_mem : i ∈ confidenceNeighbors X (ε i) i := by
    simp [confidenceNeighbors, hε i]
  have hcard_pos : (0 : ℝ) < ((confidenceNeighbors X (ε i) i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi_mem⟩
  have hnorm_eq : localKernelNorm ε uniformKernel X i =
      ((confidenceNeighbors X (ε i) i).card : ℝ) := by
    simp only [localKernelNorm_def, uniformKernel_def, confidenceNeighbors]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_eq : ∑ j : Fin N, uniformKernel (X i) (X j) (ε i) * X j =
      ∑ j ∈ confidenceNeighbors X (ε i) i, X j := by
    simp only [uniformKernel_def, confidenceNeighbors, boole_mul]
    rw [← Finset.sum_filter]
  rw [localKernelField_def, hnorm_eq, hsum_eq]
  field_simp [hcard_pos.ne']
  ring

/-- Global Filippov well-posedness and $\Omega^N$ invariance for the Hegselmann--Krause uniform
kernel. -/
theorem uniformKernel_wellPosed {N : ℕ} [NeZero N] {α ε : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hε : ∀ i, 0 ≤ ε i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε uniformKernel) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, 1 ≤ localKernelNorm ε uniformKernel (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε uniformKernel) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) :=
  localKernel_wellPosed hα (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
    (fun i x y ↦ uniformKernel_mem x y (ε i)) zero_lt_one
    (fun i x _ ↦ by rw [uniformKernel_of_le (by rw [opinionDist_self]; exact hε i)]) hX₀

/-- Triangular bounded-confidence kernel:
$\kappa_d(x, y, \varepsilon) = \varepsilon - d(x, y)$ if $d(x, y) \le \varepsilon$ and $0$
otherwise. -/
noncomputable def triangularKernel (x y ε : ℝ) : ℝ :=
  boundedConfidenceCutoff (fun u v ↦ ε - opinionDist u v) x y ε

theorem triangularKernel_def (x y ε : ℝ) :
    triangularKernel x y ε = if opinionDist x y ≤ ε then ε - opinionDist x y else 0 := by rfl

/-- Continuous hinge representation `triangularKernel x y ε = max 0 (ε - opinionDist x y)`. -/
theorem triangularKernel_eq_max (x y ε : ℝ) :
    triangularKernel x y ε = max 0 (ε - opinionDist x y) := by
  rw [triangularKernel_def]
  split_ifs with h
  · exact (max_eq_right (sub_nonneg.mpr h)).symm
  · exact (max_eq_left (sub_nonpos.mpr (le_of_not_ge h))).symm

/-- On the diagonal `y = x` with `0 ≤ ε`, `triangularKernel x x ε = ε`. -/
@[simp, grind =]
theorem triangularKernel_self {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    triangularKernel x x ε = ε := by
  simp [triangularKernel_eq_max, max_eq_right hε]

/-- When `ε ≤ 1`, `triangularKernel x y ε ∈ [0, 1]` for all `x, y : ℝ`. -/
theorem triangularKernel_mem {ε : ℝ} (hε : ε ≤ 1) (x y : ℝ) :
    triangularKernel x y ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [triangularKernel_eq_max]
  exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith [opinionDist_nonneg x y])⟩

/-- `(x, y) ↦ triangularKernel x y ε` is globally (hence locally) Lipschitz on `ℝ × ℝ`. -/
theorem locallyLipschitz_triangularKernel (ε : ℝ) :
    LocallyLipschitz (fun p : ℝ × ℝ ↦ triangularKernel p.1 p.2 ε) := by
  have heq : (fun p : ℝ × ℝ ↦ triangularKernel p.1 p.2 ε) =
      fun p : ℝ × ℝ ↦ max (ε - |p.1 - p.2|) 0 := by
    ext p; rw [triangularKernel_eq_max, opinionDist_def, max_comm]
  rw [heq]
  have h_lip : LipschitzWith 2 (fun p : ℝ × ℝ ↦ max (ε - |p.1 - p.2|) 0) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 : |(|a.1 - a.2| - |b.1 - b.2|)| ≤ |a.1 - b.1| + |a.2 - b.2| := by
      calc |(|a.1 - a.2| - |b.1 - b.2|)|
          ≤ |(a.1 - a.2) - (b.1 - b.2)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(a.1 - b.1) - (a.2 - b.2)| := by ring_nf
        _ ≤ |a.1 - b.1| + |a.2 - b.2| := abs_sub _ _
    have h2 : |a.1 - b.1| ≤ dist a b := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h3 : |a.2 - b.2| ≤ dist a b := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hdiff : |(ε - |a.1 - a.2|) - (ε - |b.1 - b.2|)| ≤ 2 * dist a b := by
      rw [show (ε - |a.1 - a.2|) - (ε - |b.1 - b.2|) = -(|a.1 - a.2| - |b.1 - b.2|) by ring,
        abs_neg]
      linarith
    rw [Real.dist_eq, NNReal.coe_ofNat]
    exact (abs_max_sub_max_le_abs (ε - |a.1 - a.2|) (ε - |b.1 - b.2|) 0).trans hdiff
  exact h_lip.locallyLipschitz

/-- Global Filippov well-posedness and global $C^1$ uniqueness for `triangularKernel` whenever
`0 < ε i` for every agent `i`. -/
theorem triangularKernel_wellPosed_unique_c1 {N : ℕ} [NeZero N] {α ε : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hε : ∀ i, 0 < ε i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε triangularKernel) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ X : ℝ → Fin N → ℝ, X 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε triangularKernel) 0 X →
      ContDiffOn ℝ 1 X (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivWithinAt X (localKernelField α ε triangularKernel (X t)) (Set.Ici 0) t) ∧
    (∀ X₁ X₂ : ℝ → Fin N → ℝ, X₁ 0 ∈ opinionCube N → X₁ 0 = X₂ 0 →
      IsFilippovSolution (localKernelField α ε triangularKernel) 0 X₁ →
      IsFilippovSolution (localKernelField α ε triangularKernel) 0 X₂ →
      ∀ t ≥ 0, X₁ t = X₂ t) := by
  let κ_n : ℝ → ℝ → ℝ → ℝ := fun x y e ↦ triangularKernel x y e / max e 1
  have hfield_eq : localKernelField α ε triangularKernel = localKernelField α ε κ_n := by
    ext Z i
    let c : ℝ := max (ε i) 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right (ε i) 1)
    have hZ_eq : localKernelNorm ε κ_n Z i = localKernelNorm ε triangularKernel Z i / c := by
      simp only [localKernelNorm_def, κ_n, c, Finset.sum_div]
    have hsum_eq : ∑ j : Fin N, κ_n (Z i) (Z j) (ε i) * Z j =
        (∑ j : Fin N, triangularKernel (Z i) (Z j) (ε i) * Z j) / c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [κ_n, c]; ring
    rw [localKernelField_def, localKernelField_def, hZ_eq, hsum_eq]
    by_cases hZ0 : localKernelNorm ε triangularKernel Z i = 0
    · simp [hZ0]
    · field_simp [hc_pos.ne', hZ0]
  have hκ_lip : ∀ i, LocallyLipschitz (fun p : ℝ × ℝ ↦ κ_n p.1 p.2 (ε i)) := fun i ↦ by
    have h1 := locallyLipschitz_triangularKernel (ε i)
    have hmul_lip : LipschitzWith ⟨(max (ε i) 1)⁻¹, by positivity⟩
        (fun u : ℝ ↦ u / max (ε i) 1) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      have hc_pos : 0 < max (ε i) 1 := lt_of_lt_of_le zero_lt_one (le_max_right (ε i) 1)
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc_pos]
      exact le_of_eq (div_eq_inv_mul _ _)
    exact hmul_lip.locallyLipschitz.comp h1
  have hκ_pc : ∀ i, IsPiecewiseContinuous (fun p : ℝ × ℝ ↦ κ_n p.1 p.2 (ε i)) := fun i ↦
    isPiecewiseContinuous_of_continuous (hκ_lip i).continuous
  have hκ_mem : ∀ i x y, κ_n x y (ε i) ∈ Set.Icc (0 : ℝ) 1 := fun i x y ↦ by
    have hc_pos : 0 < max (ε i) 1 := lt_of_lt_of_le zero_lt_one (le_max_right (ε i) 1)
    have htri_nn : 0 ≤ triangularKernel x y (ε i) := by
      rw [triangularKernel_eq_max]; exact le_max_left 0 _
    have htri_le : triangularKernel x y (ε i) ≤ max (ε i) 1 := by
      rw [triangularKernel_eq_max]
      exact max_le hc_pos.le ((sub_le_self (ε i) (opinionDist_nonneg x y)).trans (le_max_left _ _))
    exact ⟨div_nonneg htri_nn hc_pos.le, (div_le_one hc_pos).mpr htri_le⟩
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ ε i / max (ε i) 1
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    div_pos (hε i) (lt_of_lt_of_le zero_lt_one (le_max_right (ε i) 1))
  have hdiag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_n x x (ε i) := fun i x _ ↦ by
    simp only [κ_n, triangularKernel_self (hε i).le]
    exact Finset.inf'_le (fun k ↦ ε k / max (ε k) 1) (Finset.mem_univ i)
  rw [hfield_eq]
  obtain ⟨⟨X, hX0, hXsol, hXcube, _, hmin, hmax⟩, _⟩ :=
    localKernel_wellPosed hα hκ_pc hκ_mem hδ₀ hdiag hX₀
  obtain ⟨hc1, huniq⟩ := localKernel_unique_c1_of_locallyLipschitz hα hκ_lip hκ_mem hδ₀ hdiag
  exact ⟨⟨X, hX0, hXsol, hXcube, hmin, hmax⟩, hc1, huniq⟩

/-- Exponential bounded-confidence kernel:
$\kappa_d(x, y, \varepsilon) = \exp(-\theta |x - y|^p) \mathbf{1}_{|x - y| \le \varepsilon}$. -/
noncomputable def exponentialKernel (θ p : ℝ) (x y ε : ℝ) : ℝ :=
  boundedConfidenceCutoff (fun u v ↦ Real.exp (-θ * (opinionDist u v) ^ p)) x y ε

/-- Gaussian / squared-exponential bounded-confidence kernel ($p = 2$). -/
noncomputable def squaredExponentialKernel (θ : ℝ) (x y ε : ℝ) : ℝ :=
  exponentialKernel θ 2 x y ε

/-- Ornstein--Uhlenbeck / absolute-exponential bounded-confidence kernel ($p = 1$). -/
noncomputable def ornsteinUhlenbeckKernel (θ : ℝ) (x y ε : ℝ) : ℝ :=
  exponentialKernel θ 1 x y ε

theorem exponentialKernel_def (θ p x y ε : ℝ) :
    exponentialKernel θ p x y ε =
      if opinionDist x y ≤ ε then Real.exp (-θ * (opinionDist x y) ^ p) else 0 := by rfl

/-- When `0 ≤ θ`, `exponentialKernel θ p x y ε ∈ [0, 1]`. -/
theorem exponentialKernel_mem {θ p : ℝ} (hθ : 0 ≤ θ) (x y ε : ℝ) :
    exponentialKernel θ p x y ε ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [exponentialKernel, boundedConfidenceCutoff]
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hθ (Real.rpow_nonneg (opinionDist_nonneg x y) p))
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `0 ≤ p`, `(x, y) ↦ exponentialKernel θ p x y ε` is piecewise continuous on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_exponentialKernel {θ p : ℝ} (hp : 0 ≤ p) (ε : ℝ) :
    IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ exponentialKernel θ p q.1 q.2 ε) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-θ * |q.1 - q.2| ^ p)) := by
    rcases hp.eq_or_lt with rfl | hpos
    · simp only [Real.rpow_zero, mul_one]
      exact continuous_const
    · refine Real.continuous_exp.comp (continuous_const.mul ?_)
      exact (continuous_abs.comp (continuous_fst.sub continuous_snd)).rpow continuous_const
        fun _ ↦ Or.inr hpos
  simp_rw [exponentialKernel_def, opinionDist_def]
  exact isPiecewiseContinuous_cutoff_of_continuous hcont ε

/-- Global Filippov well-posedness and $\Omega^N$ invariance for `exponentialKernel θ p` when
`0 ≤ α i`, `0 ≤ θ`, `0 ≤ p`, and `0 ≤ ε i`. -/
theorem exponentialKernel_wellPosed {N : ℕ} [NeZero N] {α ε : Fin N → ℝ} {θ p : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hε : ∀ i, 0 ≤ ε i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε (exponentialKernel θ p)) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε (exponentialKernel θ p)) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  have hdiag : ∀ i, ∀ x ∈ opinionSpace, min 1 (Real.exp (-θ)) ≤
      exponentialKernel θ p x x (ε i) := fun i x _ ↦ by
    rw [exponentialKernel, boundedConfidenceCutoff_of_le (by rw [opinionDist_self]; exact hε i),
      opinionDist_self]
    rcases hp.eq_or_lt with rfl | hpos
    · simp only [Real.rpow_zero, mul_one]
      exact min_le_right 1 (Real.exp (-θ))
    · rw [Real.zero_rpow hpos.ne', mul_zero, Real.exp_zero]
      exact min_le_left 1 (Real.exp (-θ))
  have hδ₀ : 0 < min (1 : ℝ) (Real.exp (-θ)) := lt_min zero_lt_one (Real.exp_pos (-θ))
  obtain ⟨⟨X, hX0, hXsol, hXcube, _, hmin, hmax⟩, hinv⟩ := localKernel_wellPosed hα
    (fun i ↦ isPiecewiseContinuous_exponentialKernel hp (ε i))
    (fun i x y ↦ exponentialKernel_mem hθ x y (ε i)) hδ₀ hdiag hX₀
  exact ⟨⟨X, hX0, hXsol, hXcube, hmin, hmax⟩, hinv⟩

/-- State-dependent extremity-resistance kernel:
$\kappa_d(x, y, \varepsilon) = \exp(-\gamma(|x|)\, d(x, y)^p)\, \mathbf{1}_{d(x, y) \le
\varepsilon}$, where $\gamma : [0, \infty) \to [0, \infty)$ is increasing in $|x|$ with
$\gamma(0) = 0$. -/
noncomputable def resistanceKernel (γ : ℝ → ℝ) (p : ℝ) (x y ε : ℝ) : ℝ :=
  boundedConfidenceCutoff (fun u v ↦ Real.exp (-γ |u| * (opinionDist u v) ^ p)) x y ε

theorem resistanceKernel_def (γ : ℝ → ℝ) (p x y ε : ℝ) :
    resistanceKernel γ p x y ε =
      if opinionDist x y ≤ ε then Real.exp (-γ |x| * (opinionDist x y) ^ p) else 0 := by rfl

/-- Neutral-opinion openness: at `x = 0` with `γ 0 = 0`, `resistanceKernel γ p 0 y ε` coincides
with `uniformKernel 0 y ε`. -/
theorem resistanceKernel_zero_left {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (p y ε : ℝ) :
    resistanceKernel γ p 0 y ε = uniformKernel 0 y ε := by
  simp [resistanceKernel_def, uniformKernel_def, hγ0]

/-- Diagonal self-weight: for `0 < p` and `0 ≤ ε`, `resistanceKernel γ p x x ε = 1` for every
`x : ℝ` (including extreme states `|x| = 1`). -/
@[simp, grind =]
theorem resistanceKernel_self {p ε : ℝ} (γ : ℝ → ℝ) (hp : 0 < p) (hε : 0 ≤ ε) (x : ℝ) :
    resistanceKernel γ p x x ε = 1 := by
  rw [resistanceKernel_def, opinionDist_self, ite_eq_left hε, Real.zero_rpow hp.ne',
    mul_zero, Real.exp_zero]

/-- Extremity resistance monotonicity: when `γ` is monotone on `[0, ∞)` and two states `x₁, x₂`
have `|x₁| ≤ |x₂|` at equal distance `d = opinionDist x₁ y₁ = opinionDist x₂ y₂ ≤ ε`, the more
extreme state `x₂` assigns smaller or equal influence weight. -/
theorem resistanceKernel_anti_abs {γ : ℝ → ℝ} {p x₁ y₁ x₂ y₂ ε : ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ici 0)) (habs : |x₁| ≤ |x₂|)
    (hd_eq : opinionDist x₁ y₁ = opinionDist x₂ y₂) (hle : opinionDist x₁ y₁ ≤ ε) :
    resistanceKernel γ p x₂ y₂ ε ≤ resistanceKernel γ p x₁ y₁ ε := by
  have hle2 : opinionDist x₂ y₂ ≤ ε := hd_eq ▸ hle
  rw [resistanceKernel_def, ite_eq_left hle2, resistanceKernel_def, ite_eq_left hle, ← hd_eq]
  refine Real.exp_le_exp.mpr ?_
  have hγ_le : γ |x₁| ≤ γ |x₂| := hγ_mono (abs_nonneg x₁) (abs_nonneg x₂) habs
  have hpow_nn : 0 ≤ (opinionDist x₁ y₁) ^ p := Real.rpow_nonneg (opinionDist_nonneg x₁ y₁) p
  nlinarith

/-- Whenever `γ` is nonnegative on `[0, ∞)`, `resistanceKernel γ p` takes values in `[0, 1]`. -/
theorem resistanceKernel_mem {γ : ℝ → ℝ} (hγ_nn : ∀ r ≥ 0, 0 ≤ γ r) (p x y ε : ℝ) :
    resistanceKernel γ p x y ε ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [resistanceKernel, boundedConfidenceCutoff]
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (hγ_nn |x| (abs_nonneg x))
      (Real.rpow_nonneg (opinionDist_nonneg x y) p))
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `γ` is continuous on `[0, ∞)` and `0 < p`, `(x, y) ↦ resistanceKernel γ p x y ε` is
piecewise continuous on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_resistanceKernel {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0)) {p : ℝ} (hp : 0 < p) (ε : ℝ) :
    IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ resistanceKernel γ p q.1 q.2 ε) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-γ |q.1| * |q.1 - q.2| ^ p)) := by
    have hγ_abs : Continuous (fun q : ℝ × ℝ ↦ γ |q.1|) :=
      hγ_cont.comp_continuous (continuous_abs.comp continuous_fst) fun q ↦ abs_nonneg q.1
    have hd_pow : Continuous (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ p) :=
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).rpow continuous_const
        fun _ ↦ Or.inr hp
    exact Real.continuous_exp.comp (hγ_abs.neg.mul hd_pow)
  simp_rw [resistanceKernel_def, opinionDist_def]
  exact isPiecewiseContinuous_cutoff_of_continuous hcont ε

/-- **Global Filippov well-posedness and $\Omega^N$ invariance for `resistanceKernel γ p` on all
of `opinionCube N`.**
Whenever `0 ≤ α i`, `0 < p`, `0 ≤ ε i`, `γ` is continuous and monotone on `[0, ∞)` with `γ 0 = 0`,
and `X₀ ∈ opinionCube N`, there exists a global Filippov solution on `[0, ∞)` with monotone convex
hull `[sMin, sMax]`, and every Filippov solution starting in `opinionCube N` stays in
`opinionCube N`. -/
theorem resistanceKernel_wellPosed {N : ℕ} [NeZero N] {α ε : Fin N → ℝ}
    {γ : ℝ → ℝ} {p : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : 0 < p) (hε : ∀ i, 0 ≤ ε i)
    (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_mono : MonotoneOn γ (Set.Ici 0)) (hγ0 : γ 0 = 0)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε (resistanceKernel γ p)) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, 1 ≤ localKernelNorm ε (resistanceKernel γ p) (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε (resistanceKernel γ p)) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  have hγ_nn : ∀ r ≥ 0, 0 ≤ γ r := fun r hr ↦ by
    simpa [hγ0] using hγ_mono (le_rfl : (0 : ℝ) ≤ 0) hr hr
  exact localKernel_wellPosed hα
    (fun i ↦ isPiecewiseContinuous_resistanceKernel hγ_cont hp (ε i))
    (fun i x y ↦ resistanceKernel_mem hγ_nn p x y (ε i)) zero_lt_one
    (fun i x _ ↦ (resistanceKernel_self γ hp (hε i) x).ge) hX₀

/-- Concrete benchmark instantiation of `resistanceKernel_wellPosed` for linear extremity
resistance `γ(r) = r` (`id`). -/
theorem resistanceKernel_id_wellPosed {N : ℕ} [NeZero N] {α ε : Fin N → ℝ} {p : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : 0 < p) (hε : ∀ i, 0 ≤ ε i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (localKernelField α ε (resistanceKernel id p)) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, 1 ≤ localKernelNorm ε (resistanceKernel id p) (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (localKernelField α ε (resistanceKernel id p)) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) :=
  resistanceKernel_wellPosed hα hp hε continuousOn_id (fun _ _ _ _ h ↦ h) rfl hX₀

/-- Static multi-population normalization with two-index inter-group interaction matrix
`K : Fin P → Fin P → ℝ` and population-specific local kernels `κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ`:
$Z(X^i, \varepsilon_i) = \sum_{j=1}^N K(\Lambda(i), \Lambda(j))\,
\kappa_d^{\Lambda(i)}(X^i, X^j, \varepsilon_i)$. -/
def staticMultiPopNorm {N P : ℕ} (grp : Fin N → Fin P) (K : Fin P → Fin P → ℝ)
    (ε : Fin N → ℝ) (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (fun Z k j ↦ K (grp k) (grp j) * κ_pop (grp k) (Z k) (Z j) (ε k)) X i

/-- Static multi-population vector field with two-index inter-group matrix `K` and
population-specific local kernels `κ_pop`. -/
noncomputable def staticMultiPopField {N P : ℕ} (grp : Fin N → Fin P) (K : Fin P → Fin P → ℝ)
    (α ε : Fin N → ℝ) (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) : (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (fun Z k j ↦ K (grp k) (grp j) * κ_pop (grp k) (Z k) (Z j) (ε k))

theorem staticMultiPopNorm_def {N P : ℕ} (grp : Fin N → Fin P) (K : Fin P → Fin P → ℝ)
    (ε : Fin N → ℝ) (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    staticMultiPopNorm grp K ε κ_pop X i =
      ∑ j : Fin N, K (grp i) (grp j) * κ_pop (grp i) (X i) (X j) (ε i) :=
  consensusNorm_def _ X i

theorem staticMultiPopField_eq_consensusField {N P : ℕ} (grp : Fin N → Fin P)
    (K : Fin P → Fin P → ℝ) (α ε : Fin N → ℝ) (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) :
    staticMultiPopField grp K α ε κ_pop =
      consensusField α (fun Z k j ↦ K (grp k) (grp j) * κ_pop (grp k) (Z k) (Z j) (ε k)) := by
  rfl

theorem staticMultiPopField_def {N P : ℕ} (grp : Fin N → Fin P) (K : Fin P → Fin P → ℝ)
    (α ε : Fin N → ℝ) (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    staticMultiPopField grp K α ε κ_pop X i =
      -α i * X i + (α i / staticMultiPopNorm grp K ε κ_pop X i) *
        ∑ j : Fin N, K (grp i) (grp j) * κ_pop (grp i) (X i) (X j) (ε i) * X j :=
  consensusField_def α _ X i

/-- Population-specific local-kernel normalization
$Z(X^i, \varepsilon_i) = \sum_{j=1}^N \kappa_d^{\Lambda(i)}(X^i, X^j, \varepsilon_i)$
corresponding to unit inter-group weights `K ≡ 1`. -/
def popKernelNorm {N P : ℕ} (grp : Fin N → Fin P) (ε : Fin N → ℝ)
    (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (fun Z k j ↦ κ_pop (grp k) (Z k) (Z j) (ε k)) X i

/-- Population-specific local-kernel vector field
$F_i(X) = -\alpha_i X^i + \frac{\alpha_i}{Z} \sum_{j=1}^N
\kappa_d^{\Lambda(i)}(X^i, X^j, \varepsilon_i) X^j$. -/
noncomputable def popKernelField {N P : ℕ} (grp : Fin N → Fin P) (α ε : Fin N → ℝ)
    (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) : (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (fun Z k j ↦ κ_pop (grp k) (Z k) (Z j) (ε k))

theorem popKernelNorm_def {N P : ℕ} (grp : Fin N → Fin P) (ε : Fin N → ℝ)
    (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    popKernelNorm grp ε κ_pop X i =
      ∑ j : Fin N, κ_pop (grp i) (X i) (X j) (ε i) :=
  consensusNorm_def _ X i

theorem popKernelField_def {N P : ℕ} (grp : Fin N → Fin P) (α ε : Fin N → ℝ)
    (κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    popKernelField grp α ε κ_pop X i =
      -α i * X i + (α i / popKernelNorm grp ε κ_pop X i) *
        ∑ j : Fin N, κ_pop (grp i) (X i) (X j) (ε i) * X j :=
  consensusField_def α _ X i

/-- **Global Filippov well-posedness and $\Omega^N$ invariance for static multi-population
dynamics:** when `0 ≤ α i`, `0 ≤ K g₁ g₂`, `δK ≤ K g g` (`0 < δK`), each population kernel
`κ_pop (grp i) (·, ·, ε i)` is piecewise continuous and nonnegative with diagonal lower bound
`δ₀ ≤ κ_pop (grp i) x x (ε i)` (`0 < δ₀`) on `opinionSpace`, a global Filippov solution exists on
`[0, ∞)` with monotone convex hull `[sMin, sMax]` and every Filippov solution starting in
`opinionCube N` stays in `opinionCube N`. -/
theorem staticMultiPop_wellPosed {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    {K : Fin P → Fin P → ℝ} {α ε : Fin N → ℝ} {κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hK_nonneg : ∀ g₁ g₂, 0 ≤ K g₁ g₂) {δK : ℝ} (hδK : 0 < δK) (hK_diag : ∀ g, δK ≤ K g g)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_pop (grp i) q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_pop (grp i) x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_pop (grp i) x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (staticMultiPopField grp K α ε κ_pop) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δK * δ₀ ≤ staticMultiPopNorm grp K ε κ_pop (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (staticMultiPopField grp K α ε κ_pop) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ :=
    fun Z i j ↦ K (grp i) (grp j) * κ_pop (grp i) (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    have hcomp : Measurable ((fun q : ℝ × ℝ ↦ κ_pop (grp i) q.1 q.2 (ε i)) ∘
        fun Z : Fin N → ℝ ↦ (Z i, Z j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact measurable_const.mul hcomp
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦
    mul_nonneg (hK_nonneg (grp i) (grp j)) (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δK * δ₀ ≤ W₀ Z i i := fun Z hZ i ↦
    mul_le_mul (hK_diag (grp i)) (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i))
      hδ₀.le (hK_nonneg _ _)
  exact ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nn
      (mul_pos hδK hδ₀) hW_diag hX₀,
    fun Y hY0 hYsol ↦
      opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol⟩

/-- **Global Filippov well-posedness and $\Omega^N$ invariance for population-specific local-kernel
dynamics (`popKernelField`).** -/
theorem popKernel_wellPosed {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    {α ε : Fin N → ℝ} {κ_pop : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_pop (grp i) q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_pop (grp i) x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_pop (grp i) x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (popKernelField grp α ε κ_pop) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ≤ popKernelNorm grp ε κ_pop (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (popKernelField grp α ε κ_pop) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  have hF_eq : popKernelField grp α ε κ_pop =
      staticMultiPopField grp (fun _ _ ↦ 1) α ε κ_pop := by
    ext Z i
    simp [popKernelField, staticMultiPopField, consensusField_def, consensusNorm_def]
  have hZ_eq : popKernelNorm grp ε κ_pop =
      staticMultiPopNorm grp (fun _ _ ↦ 1) ε κ_pop := by
    ext Z i
    simp [popKernelNorm, staticMultiPopNorm, consensusNorm_def]
  rw [hF_eq, hZ_eq]
  simpa only [one_mul] using staticMultiPop_wellPosed grp hα (fun _ _ ↦ zero_le_one)
    zero_lt_one (fun _ ↦ le_rfl) hκ_pc hκ_nonneg hδ₀ hκ_diag hX₀

end ConcreteKernels

/-! ## 8. Non-Degenerate $N = 3$ Multi-Agent Witnesses -/

section Witnesses

/-- Active $N = 3$ Hegselmann--Krause uniform-kernel witness verifying `localKernel_wellPosed`,
non-trivial confidence neighborhoods, and `opinionCube` invariance. -/
theorem localKernel_uniform_fin3_witness :
    let X₀ : Fin 3 → ℝ := ![-1 / 2, 0, 3 / 4]
    let α : Fin 3 → ℝ := ![1, 2, 1]
    let ε : Fin 3 → ℝ := ![3 / 5, 1, 1 / 2]
    X₀ ∈ opinionCube 3 ∧
      (∃ X : ℝ → Fin 3 → ℝ, X 0 = X₀ ∧
        IsFilippovSolution (localKernelField α ε uniformKernel) 0 X ∧
        (∀ t ≥ 0, X t ∈ opinionCube 3) ∧
        MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
        AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
      localKernelField α ε uniformKernel X₀ 0 = 1 / 4 := by
  intro X₀ α ε
  have hX₀ : X₀ ∈ opinionCube 3 := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · exact ⟨by rw [show X₀ 0 = -1 / 2 from rfl]; norm_num,
        by rw [show X₀ 0 = -1 / 2 from rfl]; norm_num⟩
    · exact ⟨by rw [show X₀ 1 = 0 from rfl]; norm_num, by rw [show X₀ 1 = 0 from rfl]; norm_num⟩
    · exact ⟨by rw [show X₀ 2 = 3 / 4 from rfl]; norm_num,
        by rw [show X₀ 2 = 3 / 4 from rfl]; norm_num⟩
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> simp [α]
  have hε : ∀ i, 0 ≤ ε i := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · rw [show ε 0 = 3 / 5 from rfl]; norm_num
    · rw [show ε 1 = 1 from rfl]; norm_num
    · rw [show ε 2 = 1 / 2 from rfl]; norm_num
  obtain ⟨⟨X, hX0, hXsol, hXcube, _, hmin, hmax⟩, _⟩ := uniformKernel_wellPosed hα hε hX₀
  have hval : localKernelField α ε uniformKernel X₀ 0 = 1 / 4 := by
    rw [localKernelField_uniformKernel_eq_hegselmannKrause α ε hε X₀ 0]
    have hnb : confidenceNeighbors X₀ (ε 0) 0 = ({0, 1} : Finset (Fin 3)) := by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl
      · simp only [confidenceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          opinionDist_def]
        rw [show X₀ 0 = -1 / 2 from rfl, show ε 0 = 3 / 5 from rfl]
        exact ⟨fun _ ↦ by decide, fun _ ↦ by norm_num⟩
      · simp only [confidenceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          opinionDist_def]
        rw [show X₀ 0 = -1 / 2 from rfl, show X₀ 1 = 0 from rfl, show ε 0 = 3 / 5 from rfl]
        exact ⟨fun _ ↦ by decide, fun _ ↦ by norm_num⟩
      · simp only [confidenceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          opinionDist_def]
        rw [show X₀ 0 = -1 / 2 from rfl, show X₀ 2 = 3 / 4 from rfl, show ε 0 = 3 / 5 from rfl]
        exact ⟨fun hle ↦ by norm_num at hle, fun hmem ↦ by revert hmem; decide⟩
    have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hsum : ∑ j ∈ ({0, 1} : Finset (Fin 3)), X₀ j = X₀ 0 + X₀ 1 := by
      rw [Finset.sum_insert h01, Finset.sum_singleton]
    rw [hnb, hcard, hsum, show X₀ 0 = -1 / 2 from rfl, show X₀ 1 = 0 from rfl,
      show α 0 = 1 from rfl]
    norm_num
  exact ⟨hX₀, ⟨X, hX0, hXsol, hXcube, hmin, hmax⟩, hval⟩

/-- Active $N = 3$ non-degenerate triangular-kernel witness with heterogeneous confidence radii
(`ε 1 = 3 / 2 > 1`) verifying global $C^1$ uniqueness (`triangularKernel_wellPosed_unique_c1`). -/
theorem localKernel_triangular_fin3_witness :
    let X₀ : Fin 3 → ℝ := ![-1, 1 / 4, 1]
    let α : Fin 3 → ℝ := ![1, 1, 2]
    let ε : Fin 3 → ℝ := ![1 / 2, 3 / 2, 1]
    X₀ ∈ opinionCube 3 ∧
      ∃ X : ℝ → Fin 3 → ℝ, X 0 = X₀ ∧
        IsFilippovSolution (localKernelField α ε triangularKernel) 0 X ∧
        ContDiffOn ℝ 1 X (Set.Ici 0) ∧
        (∀ t ≥ 0, X t ∈ opinionCube 3) := by
  intro X₀ α ε
  have hX₀ : X₀ ∈ opinionCube 3 := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · exact ⟨by rw [show X₀ 0 = -1 from rfl], by rw [show X₀ 0 = -1 from rfl]; norm_num⟩
    · exact ⟨by rw [show X₀ 1 = 1 / 4 from rfl]; norm_num,
        by rw [show X₀ 1 = 1 / 4 from rfl]; norm_num⟩
    · exact ⟨by rw [show X₀ 2 = 1 from rfl]; norm_num, by rw [show X₀ 2 = 1 from rfl]⟩
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> simp [α]
  have hε : ∀ i, 0 < ε i := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · rw [show ε 0 = 1 / 2 from rfl]; norm_num
    · rw [show ε 1 = 3 / 2 from rfl]; norm_num
    · rw [show ε 2 = 1 from rfl]; norm_num
  obtain ⟨⟨X, hX0, hXsol, hXcube, _, _⟩, hc1, _⟩ := triangularKernel_wellPosed_unique_c1 hα hε hX₀
  exact ⟨hX₀, X, hX0, hXsol, (hc1 X (hX0 ▸ hX₀) hXsol).1, hXcube⟩

/-- Active $N = 3, P = 2$ multi-population witness combining `uniformKernel` on group `0` and
`resistanceKernel id 1` on group `1` with asymmetric two-index inter-population matrix `K`. -/
theorem staticMultiPop_fin3_witness :
    let X₀ : Fin 3 → ℝ := ![-1, 0, 1]
    let grp : Fin 3 → Fin 2 := ![0, 1, 1]
    let K : Fin 2 → Fin 2 → ℝ := fun g₁ g₂ ↦ if g₁ = g₂ then 1 else if g₁ = 0 then 1 / 2 else 0
    let κ_pop : Fin 2 → ℝ → ℝ → ℝ → ℝ :=
      fun g ↦ if g = 0 then uniformKernel else resistanceKernel id 1
    let α : Fin 3 → ℝ := ![1, 1, 1]
    let ε : Fin 3 → ℝ := ![1, 1, 1]
    X₀ ∈ opinionCube 3 ∧
      ∃ X : ℝ → Fin 3 → ℝ, X 0 = X₀ ∧
        IsFilippovSolution (staticMultiPopField grp K α ε κ_pop) 0 X ∧
        (∀ t ≥ 0, X t ∈ opinionCube 3) ∧
        MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
        AntitoneOn (sMax ∘ X) (Set.Ici 0) := by
  intro X₀ grp K κ_pop α ε
  have hX₀ : X₀ ∈ opinionCube 3 := fun i ↦ by fin_cases i <;> simp [X₀]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> simp [α]
  have hK_nn : ∀ g₁ g₂, 0 ≤ K g₁ g₂ := fun g₁ g₂ ↦ by
    have hg1 : g₁ = 0 ∨ g₁ = 1 := by fin_cases g₁ <;> decide
    have hg2 : g₂ = 0 ∨ g₂ = 1 := by fin_cases g₂ <;> decide
    rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;> dsimp only [K] <;> norm_num
  have hK_diag : ∀ g, (1 : ℝ) ≤ K g g := fun g ↦ by simp [K]
  have hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_pop (grp i) q.1 q.2 (ε i)) :=
    fun i ↦ by
      fin_cases i
      · change IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ uniformKernel q.1 q.2 (ε 0))
        exact isPiecewiseContinuous_uniformKernel (ε 0)
      · change IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ resistanceKernel id 1 q.1 q.2 (ε 1))
        exact isPiecewiseContinuous_resistanceKernel continuousOn_id zero_lt_one (ε 1)
      · change IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ resistanceKernel id 1 q.1 q.2 (ε 2))
        exact isPiecewiseContinuous_resistanceKernel continuousOn_id zero_lt_one (ε 2)
  have hκ_nn : ∀ i x y, 0 ≤ κ_pop (grp i) x y (ε i) := fun i x y ↦ by
    fin_cases i
    · change 0 ≤ uniformKernel x y (ε 0); exact (uniformKernel_mem x y (ε 0)).1
    · change 0 ≤ resistanceKernel id 1 x y (ε 1)
      exact (resistanceKernel_mem (fun _ hr ↦ hr) 1 x y (ε 1)).1
    · change 0 ≤ resistanceKernel id 1 x y (ε 2)
      exact (resistanceKernel_mem (fun _ hr ↦ hr) 1 x y (ε 2)).1
  have hκ_diag : ∀ i, ∀ x ∈ opinionSpace, (1 : ℝ) ≤ κ_pop (grp i) x x (ε i) := fun i x _ ↦ by
    fin_cases i
    · change (1 : ℝ) ≤ uniformKernel x x (ε 0)
      rw [uniformKernel_of_le (by rw [opinionDist_self]; simp [ε])]
    · change (1 : ℝ) ≤ resistanceKernel id 1 x x (ε 1)
      exact (resistanceKernel_self id zero_lt_one (by simp [ε]) x).ge
    · change (1 : ℝ) ≤ resistanceKernel id 1 x x (ε 2)
      exact (resistanceKernel_self id zero_lt_one (by simp [ε]) x).ge
  obtain ⟨⟨X, hX0, hXsol, hXcube, _, hmin, hmax⟩, _⟩ :=
    staticMultiPop_wellPosed grp hα hK_nn zero_lt_one hK_diag hκ_pc hκ_nn zero_lt_one hκ_diag hX₀
  exact ⟨hX₀, X, hX0, hXsol, hXcube, hmin, hmax⟩

end Witnesses

end Papers.arxiv_2311_16986







