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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2311_16986.PopulationSimilarity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Isolated Multi-Population Opinion Dynamics and Bounded-Scope Models

This module formalizes Subsection 5.1 (`Isolated Multi-Population Model`, including the
bounded-scope local-information extension) and Subsection 5.2 Example 5.6 (`Isolated and
Integrated Models`) of Tigran Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, and
Christian Lebiere, *Multi-population opinion dynamics model* (`arXiv:2311.16986v1`), under
standard Lean axioms.

## Main declarations

- **Isolated multi-population model and global Filippov well-posedness**:
  `Papers.arxiv_2311_16986.isolatedPopDist`, `Papers.arxiv_2311_16986.isolatedMultiPopNorm`,
  `Papers.arxiv_2311_16986.isolatedMultiPopField`,
  `Papers.arxiv_2311_16986.isolatedPopDist_one_eq_setIntegral_cdf`,
  `Papers.arxiv_2311_16986.isolatedMultiPop_wellPosed`,
  `Papers.arxiv_2311_16986.isolatedMultiPop_wellPosed_of_one_le`,
  `Papers.arxiv_2311_16986.isolatedMultiPop_groupCohesion_uniform_wellPosed`.
- **Bounded-scope local-information isolated model and global Filippov well-posedness**:
  `Papers.arxiv_2311_16986.scopedSubpop`, `Papers.arxiv_2311_16986.scopedIsolatedPopDist`,
  `Papers.arxiv_2311_16986.scopedIsolatedMultiPopNorm`,
  `Papers.arxiv_2311_16986.scopedIsolatedMultiPopField`,
  `Papers.arxiv_2311_16986.scopedIsolatedMultiPop_wellPosed`,
  `Papers.arxiv_2311_16986.scopedIsolatedMultiPop_wellPosed_of_one_le`.
- **Divergence between isolated and integrated models**:
  `Papers.arxiv_2311_16986.isolated_vs_integrated_divergence`.

## Source correspondence

- `Multi-population-v2.tex`, Subsection 5.1 (`\label{sec:iso}`,
  `\eqref{def-empirical}`, `\eqref{def-multi-dyn-iso}`, Proposition 5.2
  `\label{pro-well-pose-multi-iso-ODE}`, and `\eqref{def-multi-dyn-iso-scope}`, lines 752--802):
  `isolatedPopDist`, `isolatedMultiPopNorm`, `isolatedMultiPopField`,
  `isolatedPopDist_one_eq_setIntegral_cdf`, `isolatedMultiPop_wellPosed`,
  `isolatedMultiPop_wellPosed_of_one_le`, `isolatedMultiPop_groupCohesion_uniform_wellPosed`,
  `scopedSubpop`, `scopedIsolatedPopDist`, `scopedIsolatedMultiPopNorm`,
  `scopedIsolatedMultiPopField`, `scopedIsolatedMultiPop_wellPosed`,
  `scopedIsolatedMultiPop_wellPosed_of_one_le`.
- Subsection 5.2, Example 5.6 (lines 1070--1077): `isolated_vs_integrated_divergence`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Isolated Multi-Population Model and Global Filippov Well-Posedness -/

section IsolatedModel

/-- Empirical `p`-Wasserstein distance between the isolated sub-populations of agents `i` and `j`.
-/
noncomputable def isolatedPopDist (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp (grp i)) X)
    (subpopEmpiricalMeasure (subpopMembers grp (grp j)) X)

/-- Definitional unfolding of `isolatedPopDist`. -/
theorem isolatedPopDist_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (i j : Fin N) :
    isolatedPopDist p grp X i j =
      multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp (grp i)) X)
        (subpopEmpiricalMeasure (subpopMembers grp (grp j)) X) := by rfl

/-- Nonnegativity of `isolatedPopDist`. -/
theorem isolatedPopDist_nonneg (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (i j : Fin N) : 0 ≤ isolatedPopDist p grp X i j := multiPopDist_nonneg _ _ _

/-- Symmetry of `isolatedPopDist` in the agent indices `i` and `j`. -/
theorem isolatedPopDist_comm (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (i j : Fin N) : isolatedPopDist p grp X i j = isolatedPopDist p grp X j i :=
  multiPopDist_comm _ _ _

/-- Agents belonging to the same sub-population (`grp i = grp j`) have zero empirical distance. -/
theorem isolatedPopDist_eq_zero_of_grp_eq (p : ℝ≥0∞) {N P : ℕ} {grp : Fin N → Fin P}
    (X : Fin N → ℝ) {i j : Fin N} (h : grp i = grp j) : isolatedPopDist p grp X i j = 0 := by
  simp [isolatedPopDist_def, h]

@[simp, grind =]
theorem isolatedPopDist_self (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (i : Fin N) : isolatedPopDist p grp X i i = 0 :=
  isolatedPopDist_eq_zero_of_grp_eq p X rfl

/-- `2`-Lipschitz regularity of `X ↦ isolatedPopDist p grp X i j` on `Fin N → ℝ` (`1 ≤ p`). -/
theorem lipschitzWith_isolatedPopDist {p : ℝ≥0∞} [Fact (1 ≤ p)] {N P : ℕ}
    (grp : Fin N → Fin P) (i j : Fin N) :
    LipschitzWith 2 (fun X : Fin N → ℝ ↦ isolatedPopDist p grp X i j) :=
  lipschitzWith_two_multiPopDist_subpopEmpirical
    (subpopMembers_self_nonempty grp i) (subpopMembers_self_nonempty grp j)

/-- Continuity of `X ↦ isolatedPopDist p grp X i j` on `Fin N → ℝ` (`1 ≤ p`). -/
theorem continuous_isolatedPopDist {p : ℝ≥0∞} [Fact (1 ≤ p)] {N P : ℕ}
    (grp : Fin N → Fin P) (i j : Fin N) :
    Continuous (fun X : Fin N → ℝ ↦ isolatedPopDist p grp X i j) :=
  (lipschitzWith_isolatedPopDist grp i j).continuous

/-- **One-dimensional empirical CDF integral representation of `isolatedPopDist 1`.** -/
theorem isolatedPopDist_one_eq_setIntegral_cdf {N P : ℕ} (grp : Fin N → Fin P)
    {X : Fin N → ℝ} (hX : X ∈ opinionCube N) (i j : Fin N) :
    isolatedPopDist 1 grp X i j =
      ∫ y in opinionSpace,
        |cdf (subpopEmpiricalMeasure (subpopMembers grp (grp i)) X) y -
          cdf (subpopEmpiricalMeasure (subpopMembers grp (grp j)) X) y| := by
  have : IsProbabilityMeasure (subpopEmpiricalMeasure (subpopMembers grp (grp i)) X) :=
    isProbabilityMeasure_subpopEmpiricalMeasure (subpopMembers_self_nonempty grp i) X
  have : IsProbabilityMeasure (subpopEmpiricalMeasure (subpopMembers grp (grp j)) X) :=
    isProbabilityMeasure_subpopEmpiricalMeasure (subpopMembers_self_nonempty grp j) X
  exact multiPopDist_one_eq_setIntegral_cdf
    (support_subpopEmpiricalMeasure_subset_opinionSpace _ hX)
    (support_subpopEmpiricalMeasure_subset_opinionSpace _ hX)

/-- Normalization factor of the isolated multi-population model. -/
noncomputable def isolatedMultiPopNorm (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm
    (fun Z r j ↦ K_d (isolatedPopDist p grp Z r j) (σ r) * κ_d (Z r) (Z j) (ε r)) X i

/-- Autonomous vector field of the isolated multi-population opinion dynamics model. -/
noncomputable def isolatedMultiPopField (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α
    (fun Z r j ↦ K_d (isolatedPopDist p grp Z r j) (σ r) * κ_d (Z r) (Z j) (ε r))

/-- Unfolding of `isolatedMultiPopNorm`. -/
theorem isolatedMultiPopNorm_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    isolatedMultiPopNorm p grp K_d σ ε κ_d X i =
      ∑ j : Fin N, K_d (isolatedPopDist p grp X i j) (σ i) * κ_d (X i) (X j) (ε i) := by
  rw [isolatedMultiPopNorm, consensusNorm_def]

/-- Unfolding of `isolatedMultiPopField`. -/
theorem isolatedMultiPopField_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    isolatedMultiPopField p grp K_d α σ ε κ_d X i =
      -α i * X i + (α i / isolatedMultiPopNorm p grp K_d σ ε κ_d X i) *
        ∑ j : Fin N, K_d (isolatedPopDist p grp X i j) (σ i) * κ_d (X i) (X j) (ε i) * X j := by
  rw [isolatedMultiPopField, isolatedMultiPopNorm, consensusField_def]

/-- Difference-averaging representation of `isolatedMultiPopField` when `isolatedMultiPopNorm ≠ 0`.
-/
theorem isolatedMultiPopField_eq_sum_sub (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) (hZ : isolatedMultiPopNorm p grp K_d σ ε κ_d X i ≠ 0) :
    isolatedMultiPopField p grp K_d α σ ε κ_d X i =
      α i * ∑ j : Fin N,
        (K_d (isolatedPopDist p grp X i j) (σ i) * κ_d (X i) (X j) (ε i) /
          isolatedMultiPopNorm p grp K_d σ ε κ_d X i) * (X j - X i) :=
  consensusField_eq_sum_sub α _ X i hZ

/-- Evaluating `timeVaryingMultiPopField` on `subpopEmpiricalMeasure (subpopMembers grp k) (X t)`
recovers `isolatedMultiPopField`. -/
theorem isolatedMultiPopField_eq_timeVaryingMultiPopField (p : ℝ≥0∞) {N P : ℕ}
    (grp : Fin N → Fin P) (K_d : ℝ → ℝ → ℝ) (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    isolatedMultiPopField p grp K_d α σ ε κ_d (X t) i =
      timeVaryingMultiPopField grp
        (fun s k ↦ subpopEmpiricalMeasure (subpopMembers grp k) (X s))
        (fun μ₁ μ₂ s ↦ K_d (multiPopDist p μ₁ μ₂) s) α σ ε κ_d t (X t) i := by
  simp [isolatedMultiPopField_def, isolatedMultiPopNorm_def, timeVaryingMultiPopField_def,
    timeVaryingMultiPopNorm_def, isolatedPopDist_def]

/-- **Global Filippov well-posedness and `Ω^N` invariance for the isolated multi-population model
at general exponent `1 ≤ p`.** -/
theorem isolatedMultiPop_wellPosed_of_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {N P : ℕ} [NeZero N]
    (grp : Fin N → Fin P) {K_d : ℝ → ℝ → ℝ} {α σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hK_pc : IsPiecewiseContinuous (Function.uncurry K_d))
    (hK_nonneg : ∀ w s, 0 ≤ K_d w s)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK_zero : ∀ i, δ₀ ≤ K_d 0 (σ i))
    (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (isolatedMultiPopField p grp K_d α σ ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ^ 2 ≤ isolatedMultiPopNorm p grp K_d σ ε κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (isolatedMultiPopField p grp K_d α σ ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ :=
    fun Z i j ↦ K_d (isolatedPopDist p grp Z i j) (σ i) * κ_d (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    have hK_i : Measurable (fun w : ℝ ↦ K_d w (σ i)) :=
      (isPiecewiseContinuous_iff.mp hK_pc).1.comp (measurable_id.prodMk measurable_const)
    have h1 : Measurable (fun Z : Fin N → ℝ ↦ K_d (isolatedPopDist p grp Z i j) (σ i)) :=
      hK_i.comp (continuous_isolatedPopDist grp i j).measurable
    have h2 : Measurable (fun Z : Fin N → ℝ ↦ κ_d (Z i) (Z j) (ε i)) := by
      change Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘ fun Z : Fin N → ℝ ↦ (Z i, Z j))
      exact (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact h1.mul h2
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦
    mul_nonneg (hK_nonneg _ _) (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δ₀ ^ 2 ≤ W₀ Z i i := fun Z hZ i ↦ by
    dsimp only [W₀]; rw [isolatedPopDist_self, sq]
    exact mul_le_mul (hK_zero i) (hκ_diag i (Z i) (hZ i)) hδ₀.le (hK_nonneg 0 (σ i))
  exact ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nn (sq_pos_of_pos hδ₀)
      hW_diag hX₀,
    fun Y hY0 hYsol ↦
      opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol⟩

/-- **Global Filippov well-posedness and `Ω^N` invariance for the `1`-Wasserstein isolated
multi-population model.** -/
theorem isolatedMultiPop_wellPosed {N P : ℕ} [NeZero N]
    (grp : Fin N → Fin P) {K_d : ℝ → ℝ → ℝ} {α σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hK_pc : IsPiecewiseContinuous (Function.uncurry K_d))
    (hK_nonneg : ∀ w s, 0 ≤ K_d w s)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK_zero : ∀ i, δ₀ ≤ K_d 0 (σ i))
    (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (isolatedMultiPopField 1 grp K_d α σ ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ^ 2 ≤ isolatedMultiPopNorm 1 grp K_d σ ε κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (isolatedMultiPopField 1 grp K_d α σ ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) :=
  isolatedMultiPop_wellPosed_of_one_le grp hα hK_pc hK_nonneg hκ_pc hκ_nonneg hδ₀ hK_zero
    hκ_diag hX₀

/-- Concrete instantiation of `isolatedMultiPop_wellPosed` for `groupCohesionPopKernel Γ` and
`uniformKernel` under `0 ≤ α i`, `0 ≤ σ i`, and `0 ≤ ε i`. -/
theorem isolatedMultiPop_groupCohesion_uniform_wellPosed {N P : ℕ} [NeZero N]
    (grp : Fin N → Fin P) (Γ : ℝ) {α σ ε : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hσ : ∀ i, 0 ≤ σ i) (hε : ∀ i, 0 ≤ ε i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution
        (isolatedMultiPopField 1 grp (groupCohesionPopKernel Γ) α σ ε uniformKernel) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, 1 ≤
        isolatedMultiPopNorm 1 grp (groupCohesionPopKernel Γ) σ ε uniformKernel (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution
        (isolatedMultiPopField 1 grp (groupCohesionPopKernel Γ) α σ ε uniformKernel) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  simpa only [one_pow] using
    isolatedMultiPop_wellPosed grp hα (isPiecewiseContinuous_groupCohesionPopKernel Γ)
      (groupCohesionPopKernel_nonneg Γ) (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
      (fun i x y ↦ (uniformKernel_mem x y (ε i)).1) zero_lt_one
      (fun i ↦ (groupCohesionPopKernel_zero_left Γ (hσ i)).ge)
      (fun i x _ ↦ (uniformKernel_of_le (by rw [opinionDist_self]; exact hε i)).ge) hX₀

end IsolatedModel

/-! ## 2. Bounded-Scope Local-Information Isolated Model -/

section ScopedIsolatedModel

/-- Agents from sub-population `k` lying within local observation scope `scope` of agent `i`. -/
noncomputable def scopedSubpop {N P : ℕ} (grp : Fin N → Fin P) (X : Fin N → ℝ)
    (scope : ℝ) (i : Fin N) (k : Fin P) : Finset (Fin N) := by
  classical
  exact (subpopMembers grp k).filter fun r ↦ opinionDist (X i) (X r) ≤ scope

@[simp, grind =]
theorem mem_scopedSubpop_iff {N P : ℕ} {grp : Fin N → Fin P} {X : Fin N → ℝ}
    {scope : ℝ} {i r : Fin N} {k : Fin P} :
    r ∈ scopedSubpop grp X scope i k ↔ grp r = k ∧ opinionDist (X i) (X r) ≤ scope := by
  classical
  simp [scopedSubpop, mem_subpopMembers_iff]

/-- For `0 ≤ scope`, agent `i` belongs to `scopedSubpop grp X scope i (grp i)`. -/
theorem mem_scopedSubpop_self {N P : ℕ} (grp : Fin N → Fin P) (X : Fin N → ℝ)
    {scope : ℝ} (hs : 0 ≤ scope) (i : Fin N) :
    i ∈ scopedSubpop grp X scope i (grp i) :=
  mem_scopedSubpop_iff.mpr ⟨rfl, by rw [opinionDist_self]; exact hs⟩

/-- Nonemptiness of `scopedSubpop grp X scope i (grp i)` whenever `0 ≤ scope`. -/
theorem nonempty_scopedSubpop_self {N P : ℕ} (grp : Fin N → Fin P) (X : Fin N → ℝ)
    {scope : ℝ} (hs : 0 ≤ scope) (i : Fin N) :
    (scopedSubpop grp X scope i (grp i)).Nonempty := ⟨i, mem_scopedSubpop_self grp X hs i⟩

/-- Whenever `opinionDist (X i) (X j) ≤ ε_i ≤ scope`, `scopedSubpop grp X scope i (grp j)` is
nonempty (witnessed by `j`). -/
theorem nonempty_scopedSubpop_of_le {N P : ℕ} (grp : Fin N → Fin P) (X : Fin N → ℝ)
    {ε_i scope : ℝ} {i j : Fin N} (hdist : opinionDist (X i) (X j) ≤ ε_i) (hscope : ε_i ≤ scope) :
    (scopedSubpop grp X scope i (grp j)).Nonempty :=
  ⟨j, mem_scopedSubpop_iff.mpr ⟨rfl, hdist.trans hscope⟩⟩

/-- Scoped empirical `p`-Wasserstein distance between the observable sub-populations of `i` and
`j` within agent `i`'s scope `scope i`. -/
noncomputable def scopedIsolatedPopDist (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (scope : Fin N → ℝ) (i j : Fin N) : ℝ :=
  multiPopDist p (subpopEmpiricalMeasure (scopedSubpop grp X (scope i) i (grp i)) X)
    (subpopEmpiricalMeasure (scopedSubpop grp X (scope i) i (grp j)) X)

/-- Definitional unfolding of `scopedIsolatedPopDist`. -/
theorem scopedIsolatedPopDist_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (scope : Fin N → ℝ) (i j : Fin N) :
    scopedIsolatedPopDist p grp X scope i j =
      multiPopDist p (subpopEmpiricalMeasure (scopedSubpop grp X (scope i) i (grp i)) X)
        (subpopEmpiricalMeasure (scopedSubpop grp X (scope i) i (grp j)) X) := by rfl

@[simp, grind =]
theorem scopedIsolatedPopDist_self (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (X : Fin N → ℝ) (scope : Fin N → ℝ) (i : Fin N) :
    scopedIsolatedPopDist p grp X scope i i = 0 := by simp [scopedIsolatedPopDist_def]

/-- Pairwise interaction weight in the bounded-scope isolated model. -/
noncomputable def scopedIsolatedWeight (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if scopedSubpop grp X (scope i) i (grp j) ≠ ∅ then
    K_d (scopedIsolatedPopDist p grp X scope i j) (σ i) * κ_d (X i) (X j) (ε i)
  else 0

/-- Definitional unfolding of `scopedIsolatedWeight`. -/
theorem scopedIsolatedWeight_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i j : Fin N) :
    scopedIsolatedWeight p grp K_d σ ε scope κ_d X i j =
      if scopedSubpop grp X (scope i) i (grp j) ≠ ∅ then
        K_d (scopedIsolatedPopDist p grp X scope i j) (σ i) * κ_d (X i) (X j) (ε i)
      else 0 := by rfl

/-- Whenever `opinionDist (X i) (X j) ≤ scope i`, `scopedIsolatedWeight` equals the unguarded
product `K_d (scopedIsolatedPopDist p grp X scope i j) (σ i) * κ_d (X i) (X j) (ε i)`. -/
theorem scopedIsolatedWeight_of_le (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    {X : Fin N → ℝ} {i j : Fin N} (h : opinionDist (X i) (X j) ≤ scope i) :
    scopedIsolatedWeight p grp K_d σ ε scope κ_d X i j =
      K_d (scopedIsolatedPopDist p grp X scope i j) (σ i) * κ_d (X i) (X j) (ε i) :=
  ite_eq_left (Finset.nonempty_iff_ne_empty.mp ⟨j, mem_scopedSubpop_iff.mpr ⟨rfl, h⟩⟩)

/-- Normalization factor of the bounded-scope isolated multi-population model. -/
noncomputable def scopedIsolatedMultiPopNorm (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (scopedIsolatedWeight p grp K_d σ ε scope κ_d) X i

/-- Vector field of the bounded-scope isolated multi-population model. -/
noncomputable def scopedIsolatedMultiPopField (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (α σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (scopedIsolatedWeight p grp K_d σ ε scope κ_d)

/-- Unfolding of `scopedIsolatedMultiPopNorm`. -/
theorem scopedIsolatedMultiPopNorm_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    scopedIsolatedMultiPopNorm p grp K_d σ ε scope κ_d X i =
      ∑ j : Fin N, scopedIsolatedWeight p grp K_d σ ε scope κ_d X i j := by
  rw [scopedIsolatedMultiPopNorm, consensusNorm_def]

/-- Unfolding of `scopedIsolatedMultiPopField`. -/
theorem scopedIsolatedMultiPopField_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (K_d : ℝ → ℝ → ℝ) (α σ ε scope : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    scopedIsolatedMultiPopField p grp K_d α σ ε scope κ_d X i =
      -α i * X i + (α i / scopedIsolatedMultiPopNorm p grp K_d σ ε scope κ_d X i) *
        ∑ j : Fin N, scopedIsolatedWeight p grp K_d σ ε scope κ_d X i j * X j := by
  rw [scopedIsolatedMultiPopField, scopedIsolatedMultiPopNorm, consensusField_def]

/-- For any bounded-confidence local kernel `boundedConfidenceCutoff κ` with `ε i ≤ scope i`, the
empty-scope guard never alters the interaction weight. -/
theorem scopedIsolatedWeight_boundedConfidenceCutoff_eq (p : ℝ≥0∞) {N P : ℕ}
    (grp : Fin N → Fin P) (K_d : ℝ → ℝ → ℝ) (σ ε scope : Fin N → ℝ) (κ : ℝ → ℝ → ℝ)
    (hscope : ∀ i, ε i ≤ scope i) (X : Fin N → ℝ) (i j : Fin N) :
    scopedIsolatedWeight p grp K_d σ ε scope (boundedConfidenceCutoff κ) X i j =
      K_d (scopedIsolatedPopDist p grp X scope i j) (σ i) *
        boundedConfidenceCutoff κ (X i) (X j) (ε i) := by
  rcases le_or_gt (opinionDist (X i) (X j)) (ε i) with hle | hgt
  · exact scopedIsolatedWeight_of_le p grp K_d σ ε scope _ (hle.trans (hscope i))
  · rw [scopedIsolatedWeight_def, boundedConfidenceCutoff_of_gt hgt, mul_zero, ite_self]

private theorem measurableSet_scopedSubpop_eq {N P : ℕ} (grp : Fin N → Fin P)
    (s : ℝ) (i : Fin N) (k : Fin P) (S : Finset (Fin N)) :
    MeasurableSet {X : Fin N → ℝ | scopedSubpop grp X s i k = S} := by
  have hchar : {X : Fin N → ℝ | scopedSubpop grp X s i k = S} =
      ⋂ r : Fin N,
        if r ∈ S then {X : Fin N → ℝ | grp r = k ∧ |X i - X r| ≤ s}
        else {X : Fin N → ℝ | grp r = k ∧ |X i - X r| ≤ s}ᶜ := by
    ext X
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_scopedSubpop_iff, opinionDist_def,
      Set.mem_iInter]
    exact forall_congr' fun r ↦ by by_cases hr : r ∈ S <;> simp [hr]
  rw [hchar]
  refine MeasurableSet.iInter fun r ↦ ?_
  have hbase : MeasurableSet {X : Fin N → ℝ | grp r = k ∧ |X i - X r| ≤ s} :=
    (MeasurableSet.const (grp r = k)).inter
      (isClosed_le (continuous_abs.comp ((continuous_apply i).sub (continuous_apply r)))
        continuous_const).measurableSet
  split_ifs
  · exact hbase
  · exact hbase.compl

private theorem multiPopDist_zero_left_of_nonempty (p : ℝ≥0∞) {N : ℕ} {S : Finset (Fin N)}
    (hS : S.Nonempty) (X : Fin N → ℝ) : multiPopDist p 0 (subpopEmpiricalMeasure S X) = 0 := by
  have : IsProbabilityMeasure (subpopEmpiricalMeasure S X) :=
    isProbabilityMeasure_subpopEmpiricalMeasure hS X
  have hno : ¬ ∃ π, TauCeti.IsCoupling π (0 : Measure ℝ) (subpopEmpiricalMeasure S X) := by
    rintro ⟨π, hπ⟩
    have h0 : π Set.univ = 0 := by
      simpa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ] using
        congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hπ.fst_eq
    have h1 : π Set.univ = 1 := by
      simpa [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ] using
        congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hπ.snd_eq
    exact zero_ne_one (h0.symm.trans h1)
  rw [multiPopDist_def, TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno]; simp

private theorem measurable_multiPopDist_subpopEmpirical_all {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (S₁ S₂ : Finset (Fin N)) :
    Measurable (fun X : Fin N → ℝ ↦
      multiPopDist p (subpopEmpiricalMeasure S₁ X) (subpopEmpiricalMeasure S₂ X)) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · rcases S₂.eq_empty_or_nonempty with rfl | hS₂
    · simp only [subpopEmpiricalMeasure_empty, multiPopDist_self]; exact measurable_const
    · have heq : (fun X : Fin N → ℝ ↦
          multiPopDist p (subpopEmpiricalMeasure ∅ X) (subpopEmpiricalMeasure S₂ X)) =
          fun _ ↦ 0 := funext fun X ↦ by
        rw [subpopEmpiricalMeasure_empty, multiPopDist_zero_left_of_nonempty p hS₂ X]
      rw [heq]; exact measurable_const
  · rcases S₂.eq_empty_or_nonempty with rfl | hS₂
    · have heq : (fun X : Fin N → ℝ ↦
          multiPopDist p (subpopEmpiricalMeasure S₁ X) (subpopEmpiricalMeasure ∅ X)) =
          fun _ ↦ 0 := funext fun X ↦ by
        rw [subpopEmpiricalMeasure_empty, multiPopDist_comm,
          multiPopDist_zero_left_of_nonempty p hS₁ X]
      rw [heq]; exact measurable_const
    · exact (continuous_multiPopDist_subpopEmpirical hS₁ hS₂).measurable

private theorem measurable_scopedIsolatedPopDist {p : ℝ≥0∞} [Fact (1 ≤ p)] {N P : ℕ}
    (grp : Fin N → Fin P) (scope : Fin N → ℝ) (i j : Fin N) :
    Measurable (fun X : Fin N → ℝ ↦ scopedIsolatedPopDist p grp X scope i j) := by
  let M (k : Fin P) (S : Finset (Fin N)) : Set (Fin N → ℝ) :=
    {X : Fin N → ℝ | scopedSubpop grp X (scope i) i k = S}
  have heq : (fun X : Fin N → ℝ ↦ scopedIsolatedPopDist p grp X scope i j) =
      fun X ↦ ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
        (M (grp i) S₁ ∩ M (grp j) S₂).indicator
          (fun Z ↦ multiPopDist p (subpopEmpiricalMeasure S₁ Z)
            (subpopEmpiricalMeasure S₂ Z)) X := funext fun X ↦ by
    let A := scopedSubpop grp X (scope i) i (grp i)
    let B := scopedSubpop grp X (scope i) i (grp j)
    rw [Finset.sum_eq_single A, Finset.sum_eq_single B]
    · have hmem : X ∈ M (grp i) A ∩ M (grp j) B := ⟨rfl, rfl⟩
      rw [Set.indicator_of_mem hmem]; rfl
    · exact fun S₂ _ hne₂ ↦
        Set.indicator_of_notMem (fun h : X ∈ M (grp i) A ∩ M (grp j) S₂ ↦ hne₂ h.2.symm) _
    · exact fun hnot ↦ (hnot (Finset.mem_univ B)).elim
    · exact fun S₁ _ hne₁ ↦ Finset.sum_eq_zero fun S₂ _ ↦
        Set.indicator_of_notMem (fun h : X ∈ M (grp i) S₁ ∩ M (grp j) S₂ ↦ hne₁ h.1.symm) _
    · exact fun hnot ↦ (hnot (Finset.mem_univ A)).elim
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun S₁ _ ↦
    Finset.measurable_sum Finset.univ fun S₂ _ ↦
      (measurable_multiPopDist_subpopEmpirical_all S₁ S₂).indicator
        ((measurableSet_scopedSubpop_eq grp (scope i) i (grp i) S₁).inter
          (measurableSet_scopedSubpop_eq grp (scope i) i (grp j) S₂))

/-- **Global Filippov well-posedness and `Ω^N` invariance for the bounded-scope isolated
multi-population model (`1 ≤ p`).** -/
theorem scopedIsolatedMultiPop_wellPosed_of_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {N P : ℕ} [NeZero N]
    (grp : Fin N → Fin P) {K_d : ℝ → ℝ → ℝ} {α σ ε scope : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hε : ∀ i, 0 ≤ ε i) (hscope : ∀ i, ε i ≤ scope i)
    (hK_pc : IsPiecewiseContinuous (Function.uncurry K_d)) (hK_nonneg : ∀ w s, 0 ≤ K_d w s)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK_zero : ∀ i, δ₀ ≤ K_d 0 (σ i))
    (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (scopedIsolatedMultiPopField p grp K_d α σ ε scope κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ^ 2 ≤ scopedIsolatedMultiPopNorm p grp K_d σ ε scope κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (scopedIsolatedMultiPopField p grp K_d α σ ε scope κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W₀ := scopedIsolatedWeight p grp K_d σ ε scope κ_d
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    dsimp only [W₀]; simp_rw [scopedIsolatedWeight_def]
    have hne_meas : MeasurableSet {Z : Fin N → ℝ | scopedSubpop grp Z (scope i) i (grp j) ≠ ∅} :=
      (measurableSet_scopedSubpop_eq grp (scope i) i (grp j) ∅).compl
    have hK_i : Measurable (fun w : ℝ ↦ K_d w (σ i)) :=
      (isPiecewiseContinuous_iff.mp hK_pc).1.comp (measurable_id.prodMk measurable_const)
    have h1 : Measurable (fun Z : Fin N → ℝ ↦
        K_d (scopedIsolatedPopDist p grp Z scope i j) (σ i)) :=
      hK_i.comp (measurable_scopedIsolatedPopDist grp scope i j)
    have h2 : Measurable (fun Z : Fin N → ℝ ↦ κ_d (Z i) (Z j) (ε i)) := by
      change Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘ fun Z : Fin N → ℝ ↦ (Z i, Z j))
      exact (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact Measurable.ite hne_meas (h1.mul h2) measurable_const
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦ by
    dsimp only [W₀]; rw [scopedIsolatedWeight_def]; split_ifs
    · exact mul_nonneg (hK_nonneg _ _) (hκ_nonneg i (Z i) (Z j))
    · exact le_rfl
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δ₀ ^ 2 ≤ W₀ Z i i := fun Z hZ i ↦ by
    have h0s : 0 ≤ scope i := (hε i).trans (hscope i)
    dsimp only [W₀]
    rw [scopedIsolatedWeight_of_le p grp K_d σ ε scope κ_d (by rw [opinionDist_self]; exact h0s),
      scopedIsolatedPopDist_self, sq]
    exact mul_le_mul (hK_zero i) (hκ_diag i (Z i) (hZ i)) hδ₀.le (hK_nonneg 0 (σ i))
  exact ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nn (sq_pos_of_pos hδ₀)
      hW_diag hX₀,
    fun Y hY0 hYsol ↦
      opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol⟩

/-- **Global Filippov well-posedness and `Ω^N` invariance for the `1`-Wasserstein bounded-scope
isolated multi-population model.** -/
theorem scopedIsolatedMultiPop_wellPosed {N P : ℕ} [NeZero N]
    (grp : Fin N → Fin P) {K_d : ℝ → ℝ → ℝ} {α σ ε scope : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hε : ∀ i, 0 ≤ ε i) (hscope : ∀ i, ε i ≤ scope i)
    (hK_pc : IsPiecewiseContinuous (Function.uncurry K_d)) (hK_nonneg : ∀ w s, 0 ≤ K_d w s)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK_zero : ∀ i, δ₀ ≤ K_d 0 (σ i))
    (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (scopedIsolatedMultiPopField 1 grp K_d α σ ε scope κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ^ 2 ≤ scopedIsolatedMultiPopNorm 1 grp K_d σ ε scope κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (scopedIsolatedMultiPopField 1 grp K_d α σ ε scope κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) :=
  scopedIsolatedMultiPop_wellPosed_of_one_le grp hα hε hscope hK_pc hK_nonneg hκ_pc hκ_nonneg
    hδ₀ hK_zero hκ_diag hX₀

end ScopedIsolatedModel

/-! ## 3. Divergence Between Isolated and Integrated Multi-Population Models -/

section IsolatedVsIntegratedDivergence

private theorem mem_support_subpopEmpiricalMeasure_of_mem {N : ℕ} {Λ : Finset (Fin N)}
    (X : Fin N → ℝ) {j : Fin N} (hj : j ∈ Λ) :
    X j ∈ (subpopEmpiricalMeasure Λ X).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [subpopEmpiricalMeasure_apply]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
  have h1 : (1 : ℝ≥0∞) ≤ ∑ r ∈ Λ, Measure.dirac (X r) U := by
    have hj1 : Measure.dirac (X j) U = 1 := Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)
    exact hj1 ▸ Finset.single_le_sum (f := fun r ↦ Measure.dirac (X r) U) (fun _ _ ↦ bot_le) hj
  exact (zero_lt_one.trans_le h1).ne'

private theorem integral_twoPointEmpirical (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![a, b] =
      (1 / 2) * (f a + f b) := by
  rw [subpopEmpiricalMeasure_def, MeasureTheory.integral_smul_measure]
  have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 2)), Measure.dirac (![a, b] j)) =
      Measure.dirac a + Measure.dirac b := by simp [Fin.sum_univ_two]
  rw [hsum, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem multiPopDist_one_twoPoint_ordered (a₁ b₁ a₂ b₂ d : ℝ)
    (h_ord : a₁ ∈ opinionSpace ∧ b₁ ∈ opinionSpace ∧ a₂ ∈ opinionSpace ∧ b₂ ∈ opinionSpace)
    (hd : 0 ≤ d) (ha : a₂ - a₁ = d) (hb : b₂ - b₁ = d) :
    multiPopDist 1 (subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![a₁, b₁])
      (subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![a₂, b₂]) = d := by
  have hX₁ : (![a₁, b₁] : Fin 2 → ℝ) ∈ opinionCube 2 :=
    Fin.forall_fin_two.mpr ⟨h_ord.1, h_ord.2.1⟩
  have hX₂ : (![a₂, b₂] : Fin 2 → ℝ) ∈ opinionCube 2 :=
    Fin.forall_fin_two.mpr ⟨h_ord.2.2.1, h_ord.2.2.2⟩
  have hdist_vec : dist (![a₁, b₁] : Fin 2 → ℝ) ![a₂, b₂] ≤ d :=
    (dist_pi_le_iff hd).mpr (Fin.forall_fin_two.mpr
      ⟨by change dist a₁ a₂ ≤ d
          rw [Real.dist_eq, show a₁ - a₂ = -d by linarith, abs_neg, abs_of_nonneg hd],
       by change dist b₁ b₂ ≤ d
          rw [Real.dist_eq, show b₁ - b₂ = -d by linarith, abs_neg, abs_of_nonneg hd]⟩)
  have hub : multiPopDist 1 (subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![a₁, b₁])
      (subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![a₂, b₂]) ≤ d :=
    (multiPopDist_subpopEmpiricalMeasure_le Finset.univ_nonempty ![a₁, b₁] ![a₂, b₂]).trans
      hdist_vec
  let ω₁ := subpopEmpiricalOmega 1 Finset.univ Finset.univ_nonempty ![a₁, b₁] hX₁
  let ω₂ := subpopEmpiricalOmega 1 Finset.univ Finset.univ_nonempty ![a₂, b₂] hX₂
  have hkr := abs_integral_sub_integral_le_mul_dist LipschitzWith.id ω₁ ω₂
  rw [NNReal.coe_one, one_mul, ← multiPopDist_omegaWasserstein, coe_subpopEmpiricalOmega,
    coe_subpopEmpiricalOmega, coe_subpopEmpiricalProba, coe_subpopEmpiricalProba] at hkr
  have hint₁ := integral_twoPointEmpirical a₁ b₁ id
  have hint₂ := integral_twoPointEmpirical a₂ b₂ id
  simp only [id_eq] at hint₁ hint₂ hkr
  rw [hint₁, hint₂, show (1 / 2) * (a₁ + b₁) - (1 / 2) * (a₂ + b₂) = -d by linarith,
    abs_neg, abs_of_nonneg hd] at hkr
  exact le_antisymm hub hkr

private theorem decoupled_twoPoint_meanFieldVelocity (ν : Fin 2 → Measure ℝ) (k : Fin 2)
    (a b x : ℝ) (hνk : ν k = subpopEmpiricalMeasure Finset.univ ![a, b])
    (hsupp : (ν k).support ⊆ opinionSpace)
    (hdist : ∀ r : Fin 2, r ≠ k → 1 / 2 < multiPopDist 1 (ν k) (ν r))
    (ha : |x - a| ≤ 1) (hb : |x - b| ≤ 1) :
    multiMeanFieldVelocity 1 ![1, 1] ![1 / 2, 1 / 2] (groupCohesionPopKernel 0) ![1 / 2, 1 / 2]
      (fun _ ↦ uniformKernel) ![1, 1] ν k x = -x + (a + b) / 2 := by
  have hua : uniformKernel x a 1 = 1 := uniformKernel_of_le (by rwa [opinionDist_def])
  have hub : uniformKernel x b 1 = 1 := uniformKernel_of_le (by rwa [opinionDist_def])
  have hden : ∫ y in Set.Icc (-1 : ℝ) 1, uniformKernel x y 1 ∂(ν k) = 1 := by
    rw [setIntegral_omega_eq_integral hsupp, hνk, integral_twoPointEmpirical, hua, hub]; norm_num
  have hnum : ∫ y in Set.Icc (-1 : ℝ) 1, uniformKernel x y 1 * y ∂(ν k) = (a + b) / 2 := by
    rw [setIntegral_omega_eq_integral hsupp, hνk, integral_twoPointEmpirical, hua, hub]; ring
  rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
  · have hK00 : groupCohesionPopKernel 0 (multiPopDist 1 (ν 0) (ν 0)) (![1 / 2, 1 / 2] 0) = 1 := by
      rw [multiPopDist_self]; exact groupCohesionPopKernel_zero_left 0 (by norm_num)
    have hK01 : groupCohesionPopKernel 0 (multiPopDist 1 (ν 0) (ν 1)) (![1 / 2, 1 / 2] 0) = 0 := by
      rw [groupCohesionPopKernel_def]
      exact ite_eq_right (not_le_of_gt (by simpa using hdist 1 (by decide)))
    rw [multiMeanFieldVelocity_def, multiMeanFieldDenom_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hK00, hK01]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, mul_one, hden, hnum]
    ring
  · have hK11 : groupCohesionPopKernel 0 (multiPopDist 1 (ν 1) (ν 1)) (![1 / 2, 1 / 2] 1) = 1 := by
      rw [multiPopDist_self]; exact groupCohesionPopKernel_zero_left 0 (by norm_num)
    have hK10 : groupCohesionPopKernel 0 (multiPopDist 1 (ν 1) (ν 0)) (![1 / 2, 1 / 2] 1) = 0 := by
      rw [groupCohesionPopKernel_def]
      exact ite_eq_right (not_le_of_gt (by simpa using hdist 0 (by decide)))
    rw [multiMeanFieldVelocity_def, multiMeanFieldDenom_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hK10, hK11]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      zero_add, mul_one, hden, hnum]
    ring

/-- **Divergence between isolated and integrated multi-population models.**
With `P = 2` populations on `opinionSpace = [-1, 1]`, population-confidence threshold `σ = 1 / 2`,
local confidence radius `ε = 1`, unit stubbornness `α = 1`, `groupCohesionPopKernel 0`, and
`uniformKernel`, consider `μ₀ 0 = (1/2) δ_{-1} + (1/2) δ_{-1/8}`,
`μ₀ 1 = (1/2) δ_{1/8} + (1/2) δ_1`, and the valid two-agent sample `X₀ = ![-1/8, 1/8]`
(`X₀ k ∈ supp(μ₀ k)`, `grp = ![0, 1]`):
1. `multiPopDist 1 (μ₀ 0) (μ₀ 1) = 9 / 8 > 1 / 2 = σ 0` (vanishing inter-population weight),
   whereas `isolatedPopDist 1 grp X₀ 0 1 = 1 / 4 ≤ 1 / 2 = σ 0` (unit inter-population weight).
2. In the isolated model, `X_iso t = ![-1/8 * exp (-t), 1/8 * exp (-t)]` solves the isolated ODE
   classically and in the Filippov sense from `X₀` on `[0, ∞)` and converges to `0` (`![0, 0]`).
3. In the integrated model, under the evolving laws `μ_int t` starting at `μ₀` (maintaining
   `multiPopDist 1 (μ_int t 0) (μ_int t 1) = 9 / 8` for all `t ≥ 0`), the representative trajectory
   `X_int t = ![-9/16 + 7/16 * exp (-t), 9/16 - 7/16 * exp (-t)]` from the same `X₀` solves the
   integrated ODE (`multiMeanFieldVelocity`) and converges to `![-9 / 16, 9 / 16]`. -/
theorem isolated_vs_integrated_divergence :
    let grp : Fin 2 → Fin 2 := ![0, 1]
    let α : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ε : Fin 2 → ℝ := ![1, 1]
    let K_d : ℝ → ℝ → ℝ := groupCohesionPopKernel 0
    let μ₀ : Fin 2 → ProbabilityMeasure ℝ :=
      ![subpopEmpiricalProba Finset.univ Finset.univ_nonempty ![-1, -1 / 8],
        subpopEmpiricalProba Finset.univ Finset.univ_nonempty ![1 / 8, 1]]
    let X₀ : Fin 2 → ℝ := ![-1 / 8, 1 / 8]
    let X_iso : ℝ → Fin 2 → ℝ := fun t ↦ ![-1 / 8 * Real.exp (-t), 1 / 8 * Real.exp (-t)]
    let μ_int : ℝ → Fin 2 → ProbabilityMeasure ℝ := fun t ↦
      ![subpopEmpiricalProba Finset.univ Finset.univ_nonempty
          ![-9 / 16 - 7 / 16 * Real.exp (-t), -9 / 16 + 7 / 16 * Real.exp (-t)],
        subpopEmpiricalProba Finset.univ Finset.univ_nonempty
          ![9 / 16 - 7 / 16 * Real.exp (-t), 9 / 16 + 7 / 16 * Real.exp (-t)]]
    let X_int : ℝ → Fin 2 → ℝ :=
      fun t ↦ ![-9 / 16 + 7 / 16 * Real.exp (-t), 9 / 16 - 7 / 16 * Real.exp (-t)]
    (∀ k, (μ₀ k : Measure ℝ).support ⊆ opinionSpace) ∧ X₀ ∈ opinionCube 2 ∧
    (∀ k, X₀ k ∈ (μ₀ k : Measure ℝ).support) ∧
    multiPopDist 1 (μ₀ 0 : Measure ℝ) (μ₀ 1 : Measure ℝ) = 9 / 8 ∧
    K_d (multiPopDist 1 (μ₀ 0 : Measure ℝ) (μ₀ 1 : Measure ℝ)) (σ 0) = 0 ∧
    isolatedPopDist 1 grp X₀ 0 1 = 1 / 4 ∧ K_d (isolatedPopDist 1 grp X₀ 0 1) (σ 0) = 1 ∧
    X_iso 0 = X₀ ∧
    (∀ t ≥ 0, HasDerivAt X_iso
      (isolatedMultiPopField 1 grp K_d α σ ε uniformKernel (X_iso t)) t) ∧
    IsFilippovSolution (isolatedMultiPopField 1 grp K_d α σ ε uniformKernel) 0 X_iso ∧
    Tendsto X_iso atTop (𝓝 0) ∧
    (∀ k, μ_int 0 k = μ₀ k) ∧
    (∀ t ≥ 0, ∀ k, (μ_int t k : Measure ℝ).support ⊆ opinionSpace) ∧
    (∀ t ≥ 0, multiPopDist 1 (μ_int t 0 : Measure ℝ) (μ_int t 1 : Measure ℝ) = 9 / 8) ∧
    X_int 0 = X₀ ∧
    (∀ t ≥ 0, ∀ k, HasDerivAt (fun s ↦ X_int s k)
      (multiMeanFieldVelocity 1 α lam K_d σ (fun _ ↦ uniformKernel) ε
        (fun r ↦ (μ_int t r : Measure ℝ)) k (X_int t k)) t) ∧
    Tendsto X_int atTop (𝓝 ![-9 / 16, 9 / 16]) := by
  intro grp α lam σ ε K_d μ₀ X₀ X_iso μ_int X_int
  have hμ₀_supp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ opinionSpace :=
    Fin.forall_fin_two.mpr
      ⟨by simpa only [μ₀, Matrix.cons_val_zero, coe_subpopEmpiricalProba] using
            support_subpopEmpiricalMeasure_subset_opinionSpace (N := 2) Finset.univ
              (Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
       by simpa only [μ₀, Matrix.cons_val_one, Matrix.cons_val_zero, coe_subpopEmpiricalProba] using
            support_subpopEmpiricalMeasure_subset_opinionSpace (N := 2) Finset.univ
              (Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)⟩
  have hX₀_cube : X₀ ∈ opinionCube 2 :=
    Fin.forall_fin_two.mpr ⟨⟨by norm_num [X₀], by norm_num [X₀]⟩,
      ⟨by norm_num [X₀], by norm_num [X₀]⟩⟩
  have hX₀_mem : ∀ k, X₀ k ∈ (μ₀ k : Measure ℝ).support :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [μ₀, X₀] using
            mem_support_subpopEmpiricalMeasure_of_mem (N := 2) ![-1, -1 / 8] (Finset.mem_univ 1),
       by simpa [μ₀, X₀] using
            mem_support_subpopEmpiricalMeasure_of_mem (N := 2) ![1 / 8, 1] (Finset.mem_univ 0)⟩
  have hW_actual : multiPopDist 1 (μ₀ 0 : Measure ℝ) (μ₀ 1 : Measure ℝ) = 9 / 8 := by
    simp only [μ₀, Matrix.cons_val_zero, Matrix.cons_val_one, coe_subpopEmpiricalProba]
    exact multiPopDist_one_twoPoint_ordered (-1) (-1 / 8) (1 / 8) 1 (9 / 8)
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hK_actual_zero : K_d (multiPopDist 1 (μ₀ 0 : Measure ℝ) (μ₀ 1 : Measure ℝ)) (σ 0) = 0 := by
    rw [hW_actual]
    dsimp only [K_d, σ]
    rw [Matrix.cons_val_zero, groupCohesionPopKernel_def]
    exact ite_eq_right (by norm_num)
  have hemp_singleton : ∀ (Z : Fin 2 → ℝ) (i : Fin 2),
      subpopEmpiricalMeasure (subpopMembers grp (grp i)) Z = Measure.dirac (Z i) := fun Z ↦
    Fin.forall_fin_two.mpr
      ⟨by have hs0 : subpopMembers grp (grp 0) = {0} := by
            ext r; fin_cases r <;> simp [grp]
          rw [hs0, subpopEmpiricalMeasure_def]; simp,
       by have hs1 : subpopMembers grp (grp 1) = {1} := by
            ext r; fin_cases r <;> simp [grp]
          rw [hs1, subpopEmpiricalMeasure_def]; simp⟩
  have hiso_dist : ∀ Z : Fin 2 → ℝ, isolatedPopDist 1 grp Z 0 1 = |Z 0 - Z 1| := fun Z ↦ by
    rw [isolatedPopDist_def, hemp_singleton Z 0, hemp_singleton Z 1,
      multiPopDist_dirac_eq_opinionDist, opinionDist_def]
  have hW_emp : isolatedPopDist 1 grp X₀ 0 1 = 1 / 4 := by rw [hiso_dist X₀]; norm_num [X₀]
  have hK_emp_one : K_d (isolatedPopDist 1 grp X₀ 0 1) (σ 0) = 1 := by
    rw [hW_emp]; change groupCohesionPopKernel 0 (1 / 4) (1 / 2) = 1
    rw [groupCohesionPopKernel_def, ite_eq_left (by norm_num)]; simp
  have hX_iso_0 : X_iso 0 = X₀ := funext (Fin.forall_fin_two.mpr ⟨by simp [X_iso, X₀],
    by simp [X_iso, X₀]⟩)
  let F_iso := isolatedMultiPopField 1 grp K_d α σ ε uniformKernel
  have hF_close : ∀ Z : Fin 2 → ℝ, |Z 0 - Z 1| ≤ 1 / 2 →
      F_iso Z = fun i ↦ -Z i + (Z 0 + Z 1) / 2 := by
    intro Z hZ
    have hd_ij : ∀ i j : Fin 2, isolatedPopDist 1 grp Z i j ≤ 1 / 2 :=
      Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨by simp, by rwa [hiso_dist Z]⟩,
         Fin.forall_fin_two.mpr ⟨by rwa [isolatedPopDist_comm, hiso_dist Z], by simp⟩⟩
    have hop_ij : ∀ i j : Fin 2, opinionDist (Z i) (Z j) ≤ 1 :=
      Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨by simp, by rw [opinionDist_def]; linarith⟩,
         Fin.forall_fin_two.mpr ⟨by rw [opinionDist_comm, opinionDist_def]; linarith, by simp⟩⟩
    have hw1 : ∀ i j : Fin 2,
        K_d (isolatedPopDist 1 grp Z i j) (σ i) * uniformKernel (Z i) (Z j) (ε i) = 1 :=
      fun i j ↦ by
        have hσi : σ i = 1 / 2 := by fin_cases i <;> rfl
        have hεi : ε i = 1 := by fin_cases i <;> rfl
        have hK1 : K_d (isolatedPopDist 1 grp Z i j) (σ i) = 1 := by
          rw [hσi]; dsimp only [K_d]; rw [groupCohesionPopKernel_def, ite_eq_left (hd_ij i j)]; simp
        rw [hK1, hεi, uniformKernel_of_le (hop_ij i j), mul_one]
    ext i
    have hαi : α i = 1 := by fin_cases i <;> rfl
    have hnorm : isolatedMultiPopNorm 1 grp K_d σ ε uniformKernel Z i = 2 := by
      rw [isolatedMultiPopNorm_def, Fin.sum_univ_two, hw1, hw1]; norm_num
    dsimp only [F_iso]
    rw [isolatedMultiPopField_def, hnorm, hαi, Fin.sum_univ_two, hw1, hw1]; ring
  have hX_iso_diff : ∀ t ≥ 0, |X_iso t 0 - X_iso t 1| ≤ 1 / 4 := fun t ht ↦ by
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    change |-1 / 8 * Real.exp (-t) - 1 / 8 * Real.exp (-t)| ≤ 1 / 4
    rw [show -1 / 8 * Real.exp (-t) - 1 / 8 * Real.exp (-t) = -(1 / 4 * Real.exp (-t)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have hF_on_X_iso : ∀ t ≥ 0, F_iso (X_iso t) = -X_iso t := fun t ht ↦ by
    rw [hF_close (X_iso t) ((hX_iso_diff t ht).trans (by norm_num))]
    ext i
    have hsum0 : X_iso t 0 + X_iso t 1 = 0 := by simp [X_iso]; ring
    rw [hsum0]; simp
  have hX_iso_smul : X_iso = fun s ↦ Real.exp (-s) • X₀ :=
    funext fun s ↦ funext (Fin.forall_fin_two.mpr ⟨by simp [X_iso, X₀]; ring,
      by simp [X_iso, X₀]; ring⟩)
  have hX_iso_deriv_all : ∀ t : ℝ, HasDerivAt X_iso (-X_iso t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hd := hexp.smul_const X₀
    rw [← hX_iso_smul] at hd
    exact hd.congr_deriv (funext (Fin.forall_fin_two.mpr
      ⟨by simp [X_iso, X₀]; ring, by simp [X_iso, X₀]; ring⟩))
  have hX_iso_ode : ∀ t ≥ 0, HasDerivAt X_iso (F_iso (X_iso t)) t := fun t ht ↦ by
    rw [hF_on_X_iso t ht]; exact hX_iso_deriv_all t
  have hF_meas : Measurable F_iso :=
    (isolatedMultiPop_groupCohesion_uniform_wellPosed grp 0
      (Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩)
      (Fin.forall_fin_two.mpr ⟨by norm_num [σ], by norm_num [σ]⟩)
      (Fin.forall_fin_two.mpr ⟨by norm_num [ε], by norm_num [ε]⟩)
      hX₀_cube).1.choose_spec.2.1.measurable_field
  have hX_iso_cont : Continuous X_iso := by
    rw [hX_iso_smul]; exact (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hF_contAt : ∀ s ≥ 0, ContinuousAt F_iso (X_iso s) := fun s hs ↦ by
    let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Z i ↦ -Z i + (Z 0 + Z 1) / 2
    have hG_cont : Continuous G :=
      continuous_pi fun i ↦ (continuous_apply i).neg.add
        (((continuous_apply 0).add (continuous_apply 1)).div_const 2)
    refine hG_cont.continuousAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds (X_iso s) (by norm_num : (0 : ℝ) < 1 / 8)] with Z hZ
    have hd0 : |Z 0 - X_iso s 0| < 1 / 8 := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist Z (X_iso s) 0).trans_lt (Metric.mem_ball.mp hZ)
    have hd1 : |Z 1 - X_iso s 1| < 1 / 8 := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist Z (X_iso s) 1).trans_lt (Metric.mem_ball.mp hZ)
    have h1 := abs_sub_le (Z 0) (X_iso s 0) (Z 1)
    have h2 := abs_sub_le (X_iso s 0) (X_iso s 1) (Z 1)
    rw [abs_sub_comm (X_iso s 1) (Z 1)] at h2
    exact (hF_close Z (by linarith [hX_iso_diff s hs])).symm
  have hX_iso_fil : IsFilippovSolution F_iso 0 X_iso := by
    refine ⟨hF_meas, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_iso_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ -X_iso t, (hX_iso_cont.neg).intervalIntegrable _ _, fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_iso_deriv_all s) ((hX_iso_cont.neg).intervalIntegrable 0 t)
      ext i; have hi := congrFun hftc i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [filippovConvexification_eq_singleton_of_continuousAt (hF_contAt s hs.1),
        hF_on_X_iso s hs.1]
      exact Set.mem_singleton _
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hX_iso_lim : Tendsto X_iso atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr
      ⟨by simpa [X_iso] using hexp_tendsto.const_mul (-1 / 8 : ℝ),
       by simpa [X_iso] using hexp_tendsto.const_mul (1 / 8 : ℝ)⟩)
  have hμ_int_0 : ∀ k, μ_int 0 k = μ₀ k :=
    Fin.forall_fin_two.mpr
      ⟨ProbabilityMeasure.toMeasure_injective (by simp [μ_int, μ₀]; ring_nf),
       ProbabilityMeasure.toMeasure_injective (by simp [μ_int, μ₀]; ring_nf)⟩
  have hpts_omega : ∀ {t : ℝ}, 0 ≤ t →
      (-9 / 16 - 7 / 16 * Real.exp (-t) ∈ opinionSpace) ∧
      (-9 / 16 + 7 / 16 * Real.exp (-t) ∈ opinionSpace) ∧
      (9 / 16 - 7 / 16 * Real.exp (-t) ∈ opinionSpace) ∧
      (9 / 16 + 7 / 16 * Real.exp (-t) ∈ opinionSpace) := fun {t} ht ↦ by
    have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hμ_int_supp : ∀ t ≥ 0, ∀ k, (μ_int t k : Measure ℝ).support ⊆ opinionSpace :=
    fun t ht ↦ by
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hpts_omega ht
      exact Fin.forall_fin_two.mpr
        ⟨by simpa only [μ_int, Matrix.cons_val_zero, coe_subpopEmpiricalProba] using
              support_subpopEmpiricalMeasure_subset_opinionSpace (N := 2) Finset.univ
                (Fin.forall_fin_two.mpr ⟨hp1, hp2⟩),
         by simpa only [μ_int, Matrix.cons_val_one, Matrix.cons_val_zero, coe_subpopEmpiricalProba]
              using support_subpopEmpiricalMeasure_subset_opinionSpace (N := 2) Finset.univ
                (Fin.forall_fin_two.mpr ⟨hp3, hp4⟩)⟩
  have hμ_int_W : ∀ t ≥ 0,
      multiPopDist 1 (μ_int t 0 : Measure ℝ) (μ_int t 1 : Measure ℝ) = 9 / 8 := fun t ht ↦ by
    simp only [μ_int, Matrix.cons_val_zero, Matrix.cons_val_one, coe_subpopEmpiricalProba]
    exact multiPopDist_one_twoPoint_ordered _ _ _ _ (9 / 8) (hpts_omega ht) (by norm_num)
      (by ring) (by ring)
  have hX_int_0 : X_int 0 = X₀ := funext (Fin.forall_fin_two.mpr
    ⟨by simp [X_int, X₀]; norm_num, by simp [X_int, X₀]; norm_num⟩)
  have hX_int_ode : ∀ t ≥ 0, ∀ k, HasDerivAt (fun s ↦ X_int s k)
      (multiMeanFieldVelocity 1 α lam K_d σ (fun _ ↦ uniformKernel) ε
        (fun r ↦ (μ_int t r : Measure ℝ)) k (X_int t k)) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h0e : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have h1e : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hW01 := hμ_int_W t ht
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hv := decoupled_twoPoint_meanFieldVelocity (fun r ↦ (μ_int t r : Measure ℝ)) 0
        (-9 / 16 - 7 / 16 * Real.exp (-t)) (-9 / 16 + 7 / 16 * Real.exp (-t)) (X_int t 0)
        (by simp [μ_int])
        (hμ_int_supp t ht 0)
        (Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ by linarith⟩)
        (by dsimp only [X_int]; rw [Matrix.cons_val_zero, abs_le]; constructor <;> linarith)
        (by dsimp only [X_int]; rw [Matrix.cons_val_zero, sub_self, abs_zero]; norm_num)
      dsimp only [α, lam, K_d, σ, ε]
      rw [hv]
      change HasDerivAt (fun s ↦ -9 / 16 + 7 / 16 * Real.exp (-s))
        (-(-9 / 16 + 7 / 16 * Real.exp (-t)) +
          (-9 / 16 - 7 / 16 * Real.exp (-t) + (-9 / 16 + 7 / 16 * Real.exp (-t))) / 2) t
      exact ((hexp.const_mul (7 / 16 : ℝ)).const_add (-9 / 16 : ℝ)).congr_deriv (by ring)
    · have hv := decoupled_twoPoint_meanFieldVelocity (fun r ↦ (μ_int t r : Measure ℝ)) 1
        (9 / 16 - 7 / 16 * Real.exp (-t)) (9 / 16 + 7 / 16 * Real.exp (-t)) (X_int t 1)
        (by simp [μ_int])
        (hμ_int_supp t ht 1)
        (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [multiPopDist_comm]; linarith,
          fun h ↦ (h rfl).elim⟩)
        (by dsimp only [X_int]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, abs_zero]
            norm_num)
        (by dsimp only [X_int]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
            constructor <;> linarith)
      dsimp only [α, lam, K_d, σ, ε]
      rw [hv]
      change HasDerivAt (fun s ↦ 9 / 16 - 7 / 16 * Real.exp (-s))
        (-(9 / 16 - 7 / 16 * Real.exp (-t)) +
          (9 / 16 - 7 / 16 * Real.exp (-t) + (9 / 16 + 7 / 16 * Real.exp (-t))) / 2) t
      exact ((hasDerivAt_const t (9 / 16 : ℝ)).sub (hexp.const_mul (7 / 16 : ℝ))).congr_deriv
        (by ring)
  have hX_int_lim : Tendsto X_int atTop (𝓝 ![-9 / 16, 9 / 16]) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr
      ⟨by simpa [X_int] using (hexp_tendsto.const_mul (7 / 16 : ℝ)).const_add (-9 / 16 : ℝ),
       by simpa [X_int] using (tendsto_const_nhds (x := (9 / 16 : ℝ))).sub
            (hexp_tendsto.const_mul (7 / 16 : ℝ))⟩)
  exact ⟨hμ₀_supp, hX₀_cube, hX₀_mem, hW_actual, hK_actual_zero, hW_emp, hK_emp_one,
    hX_iso_0, hX_iso_ode, hX_iso_fil, hX_iso_lim, hμ_int_0, hμ_int_supp, hμ_int_W,
    hX_int_0, hX_int_ode, hX_int_lim⟩

end IsolatedVsIntegratedDivergence

end Papers.arxiv_2311_16986
