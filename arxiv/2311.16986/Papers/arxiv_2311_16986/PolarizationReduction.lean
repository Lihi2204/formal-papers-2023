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

public import Papers.arxiv_2311_16986.IsolatedMultiPopulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polarization Reduction via Stubborn Information Transferrers and Lower Thresholds

This module formalizes Subsection 7.2 (`\label{sec:4}`, Reducing polarization) of Tigran
Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population
opinion dynamics model* (`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16986.stubborn_agent_const_of_filippovSolution`,
  `Papers.arxiv_2311_16986.stubborn_agent_const_of_nonautFilippovSolution`: exact stationarity of
  stubborn agents ($\alpha_i = 0$) along every autonomous or non-autonomous Filippov solution.
- `Papers.arxiv_2311_16986.polarizationReductionWeight`,
  `Papers.arxiv_2311_16986.polarizationReductionNorm`,
  `Papers.arxiv_2311_16986.polarizationReductionField`,
  `Papers.arxiv_2311_16986.polarizationReduction_wellPosed`: three-population dynamics with two
  biased populations $p_1, p_2$ and a stubborn neutral bridge population $p_3$ gated by a
  threshold-from-below population similarity kernel.
- `Papers.arxiv_2311_16986.polarizationReduction_threeRegimes`: closed-form global Filippov
  solutions from the same polarized initial profile across all three regimes (disconnected
  persistence at gap $3/2$, unconditional stubborn-bridge consensus at gap $0$, and
  threshold-from-below partial reduction arresting at residual gap $1/2 \in (0, 3/2)$).

## Source correspondence

- `Multi-population-v2.tex`, Subsection 7.2 (`\label{sec:4}`,
  Reducing polarization, lines 1176--1190): `stubborn_agent_const_of_filippovSolution`,
  `stubborn_agent_const_of_nonautFilippovSolution`, `polarizationReductionWeight`,
  `polarizationReductionNorm`, `polarizationReductionField`, `polarizationReduction_wellPosed`,
  `polarizationReduction_threeRegimes`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Polarization Reduction via Stubborn Bridge and Threshold-From-Below Activation -/


section PolarizationReduction

private lemma mem_filippovConvexification_of_mem_closure_open_eq {E F : Type*}
    [PseudoMetricSpace E] [MeasureSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {U : Set E} {x : E} {v₀ : F}
    (hU : IsOpen U) (hx : x ∈ closure U) (hG : ∀ z ∈ U, G z = v₀) :
    v₀ ∈ filippovConvexification G x := by
  rw [mem_filippovConvexification_iff]
  intro δ hδ N₀ hN₀
  have hne_open : (Metric.ball x δ ∩ U).Nonempty :=
    Metric.mem_closure_iff.mp hx δ hδ |> fun ⟨z, hzU, hzx⟩ ↦
      ⟨z, Metric.mem_ball.mpr (dist_comm x z ▸ hzx), hzU⟩
  have hpos : volume (Metric.ball x δ ∩ U) ≠ 0 :=
    (Metric.isOpen_ball.inter hU).measure_ne_zero volume hne_open
  have hdiff_ne : ((Metric.ball x δ ∩ U) \ N₀).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hpos (measure_mono_null hemp hN₀)
  obtain ⟨y, ⟨hy_ball, hyU⟩, hyN⟩ := hdiff_ne
  exact subset_closure (subset_convexHull ℝ _ ⟨y, ⟨hy_ball, hyN⟩, hG y hyU⟩)

/-- **Exact stationarity of stubborn agents (`α i = 0`) along autonomous Filippov solutions.**
Whenever an agent `i` has stubbornness parameter `α i = 0` in `consensusField α W₀`, its opinion
`X t i` remains identically equal to `X t₀ i` for every `t ≥ t₀` along any Filippov solution `X`.
-/
theorem stubborn_agent_const_of_filippovSolution {N : ℕ} {α : Fin N → ℝ}
    {W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ} {t₀ : ℝ} {X : ℝ → Fin N → ℝ}
    (hsol : IsFilippovSolution (consensusField α W₀) t₀ X)
    {i : Fin N} (hαi : α i = 0) {t : ℝ} (ht : t₀ ≤ t) :
    X t i = X t₀ i := by
  have hzero_field : ∀ Z : Fin N → ℝ, consensusField α W₀ Z i = 0 := fun Z ↦ by
    rw [consensusField_def, hαi]; ring
  have hzero_hull : ∀ Z : Fin N → ℝ, ∀ v ∈ filippovConvexification (consensusField α W₀) Z,
      v i = 0 := fun Z v hv ↦ by
    have hconv : Convex ℝ {w : Fin N → ℝ | w i = 0} := fun a ha b hb c₁ c₂ _ _ _ ↦ by
      change a i = 0 at ha; change b i = 0 at hb
      change (c₁ • a + c₂ • b) i = 0
      simp [ha, hb]
    exact filippovConvexification_subset_of_ball_diff_null hconv
      (isClosed_eq (continuous_apply i) continuous_const)
      zero_lt_one measure_empty (fun y _ ↦ hzero_field y) hv
  obtain ⟨_, hinc⟩ := isFilippovSolution_iff.mp hsol
  obtain ⟨_, hT⟩ := ODE.isNonautDiffInclusionSolFrom_iff.mp hinc
  obtain ⟨v, hv_int, hv_eq, hv_mem⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
    (hT (max t (t₀ + 1)) (by linarith [le_max_right t (t₀ + 1)]))
  have h_eq_t := congrFun (hv_eq t ⟨ht, le_max_left t (t₀ + 1)⟩) i
  simp only [Pi.add_apply] at h_eq_t
  have hv_sub : IntervalIntegrable v volume t₀ t :=
    hv_int.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le (ht.trans (le_max_left t (t₀ + 1)))]
          exact ⟨ht, le_max_left t (t₀ + 1)⟩))
  have hint_proj : (∫ s in t₀..t, v s) i = ∫ s in t₀..t, v s i :=
    ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hv_sub).symm
  have hae_zero : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₀ t → v s i = 0 := by
    have hae_Icc : ∀ᵐ s ∂volume, s ∈ Set.Icc t₀ (max t (t₀ + 1)) →
        v s ∈ filippovConvexification (consensusField α W₀) (X s) := by
      rwa [ae_restrict_iff' measurableSet_Icc] at hv_mem
    filter_upwards [hae_Icc] with s hs huIoc
    rw [Set.uIoc_of_le ht] at huIoc
    exact hzero_hull (X s) (v s) (hs ⟨huIoc.1.le, huIoc.2.trans (le_max_left t (t₀ + 1))⟩)
  have hint_zero : ∫ s in t₀..t, v s i = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_zero, intervalIntegral.integral_zero]
  rw [hint_proj, hint_zero, add_zero] at h_eq_t
  exact h_eq_t

/-- **Exact stationarity of stubborn agents (`α i = 0`) along non-autonomous Filippov solutions.**
-/
theorem stubborn_agent_const_of_nonautFilippovSolution {N : ℕ} {α : Fin N → ℝ}
    {β : ℝ → Fin N → ℝ} {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    {t₀ : ℝ} {X : ℝ → Fin N → ℝ}
    (hsol : IsNonautFilippovSolution (nonautConsensusField α β W) t₀ X)
    {i : Fin N} (hαi : α i = 0) {t : ℝ} (ht : t₀ ≤ t) :
    X t i = X t₀ i := by
  let F := nonautConsensusField α β W
  have hzero_aug : ∀ q : ℝ × (Fin N → ℝ), (timeAugmentedField F q).2 i = 0 := fun q ↦ by
    rw [timeAugmentedField_def]; dsimp only [F]; rw [nonautConsensusField_def, hαi]; ring
  have hzero_hull : ∀ s (Z : Fin N → ℝ),
      ∀ v ∈ Prod.snd '' filippovConvexification (timeAugmentedField F) (s, Z), v i = 0 := by
    rintro s Z _ ⟨u, hu, rfl⟩
    have hconv : Convex ℝ {w : ℝ × (Fin N → ℝ) | w.2 i = 0} := fun a ha b hb c₁ c₂ _ _ _ ↦ by
      change a.2 i = 0 at ha; change b.2 i = 0 at hb
      change (c₁ • a + c₂ • b).2 i = 0
      simp [ha, hb]
    exact filippovConvexification_subset_of_ball_diff_null hconv
      (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)
      zero_lt_one measure_empty (fun y _ ↦ hzero_aug y) hu
  obtain ⟨_, hinc⟩ := isNonautFilippovSolution_iff.mp hsol
  obtain ⟨_, hT⟩ := ODE.isNonautDiffInclusionSolFrom_iff.mp hinc
  obtain ⟨v, hv_int, hv_eq, hv_mem⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
    (hT (max t (t₀ + 1)) (by linarith [le_max_right t (t₀ + 1)]))
  have h_eq_t := congrFun (hv_eq t ⟨ht, le_max_left t (t₀ + 1)⟩) i
  simp only [Pi.add_apply] at h_eq_t
  have hv_sub : IntervalIntegrable v volume t₀ t :=
    hv_int.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le (ht.trans (le_max_left t (t₀ + 1)))]
          exact ⟨ht, le_max_left t (t₀ + 1)⟩))
  have hint_proj : (∫ s in t₀..t, v s) i = ∫ s in t₀..t, v s i :=
    ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hv_sub).symm
  have hae_zero : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₀ t → v s i = 0 := by
    have hae_Icc : ∀ᵐ s ∂volume, s ∈ Set.Icc t₀ (max t (t₀ + 1)) →
        v s ∈ Prod.snd '' filippovConvexification (timeAugmentedField F) (s, X s) := by
      rwa [ae_restrict_iff' measurableSet_Icc] at hv_mem
    filter_upwards [hae_Icc] with s hs huIoc
    rw [Set.uIoc_of_le ht] at huIoc
    exact hzero_hull s (X s) (v s) (hs ⟨huIoc.1.le, huIoc.2.trans (le_max_left t (t₀ + 1))⟩)
  have hint_zero : ∫ s in t₀..t, v s i = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_zero, intervalIntegral.integral_zero]
  rw [hint_proj, hint_zero, add_zero] at h_eq_t
  exact h_eq_t

/-- Pairwise interaction weight for the 3-population polarization-reduction case study
(`0 = p₁`, `1 = p₂`, `2 = p₃` information-transferrer):
- within-group interactions (`grp i = grp j`) carry weight `1`;
- direct cross-party interactions between `p₁` and `p₂` carry weight `0`;
- interactions with the bridge population `p₃` are gated by `thresholdBelowPopKernel (fun _ ↦ 1)`
  evaluated at the empirical `p`-Wasserstein distance between `p₁` and `p₂` against threshold
  `σ_below` (when `W_p(p₁, p₂) > σ_below`, `p₁` and `p₂` interact with `p₃` with weight `1`; once
  `W_p(p₁, p₂) ≤ σ_below`, group bias activates and cuts off interaction with `p₃`). -/
noncomputable def polarizationReductionWeight (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  let popCoeff : ℝ :=
    if grp i = grp j then 1
    else if (grp i = 0 ∨ grp i = 1) ∧ grp j = 2 then
      thresholdBelowPopKernel (fun _ ↦ 1)
        (multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp 0) X)
          (subpopEmpiricalMeasure (subpopMembers grp 1) X)) σ_below
    else 0
  popCoeff * κ_d (X i) (X j) (ε i)

/-- Definitional unfolding of `polarizationReductionWeight`. -/
theorem polarizationReductionWeight_def (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i j : Fin N) :
    polarizationReductionWeight p grp σ_below ε κ_d X i j =
      (if grp i = grp j then 1
      else if (grp i = 0 ∨ grp i = 1) ∧ grp j = 2 then
        thresholdBelowPopKernel (fun _ ↦ 1)
          (multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp 0) X)
            (subpopEmpiricalMeasure (subpopMembers grp 1) X)) σ_below
      else 0) * κ_d (X i) (X j) (ε i) := by
  rfl

/-- Normalization factor of the 3-population polarization-reduction model. -/
noncomputable def polarizationReductionNorm (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (polarizationReductionWeight p grp σ_below ε κ_d) X i

/-- Autonomous vector field of the 3-population polarization-reduction model. -/
noncomputable def polarizationReductionField (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (α : Fin N → ℝ) (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (polarizationReductionWeight p grp σ_below ε κ_d)

/-- Definitional unfolding of `polarizationReductionNorm`. -/
theorem polarizationReductionNorm_def (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    polarizationReductionNorm p grp σ_below ε κ_d X i =
      ∑ j : Fin N, polarizationReductionWeight p grp σ_below ε κ_d X i j := by
  rw [polarizationReductionNorm, consensusNorm_def]

/-- Definitional unfolding of `polarizationReductionField`. -/
theorem polarizationReductionField_def (p : ℝ≥0∞) {N : ℕ} (grp : Fin N → Fin 3)
    (α : Fin N → ℝ) (σ_below : ℝ) (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    polarizationReductionField p grp α σ_below ε κ_d X i =
      -α i * X i + (α i / polarizationReductionNorm p grp σ_below ε κ_d X i) *
        ∑ j : Fin N, polarizationReductionWeight p grp σ_below ε κ_d X i j * X j := by
  rw [polarizationReductionField, polarizationReductionNorm, consensusField_def]

/-- **Global Filippov well-posedness, $\Omega^N$ invariance, and stubborn-$p_3$ stationarity for
the polarization-reduction model.** -/
theorem polarizationReduction_wellPosed {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]
    (grp : Fin N → Fin 3) (h0_ne : (subpopMembers grp 0).Nonempty)
    (h1_ne : (subpopMembers grp 1).Nonempty)
    {α : Fin N → ℝ} (σ_below : ℝ) {ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hα_stubborn : ∀ i, grp i = 2 → α i = 0)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (polarizationReductionField p grp α σ_below ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, grp i = 2 → X t i = X₀ i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (polarizationReductionField p grp α σ_below ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N ∧ (∀ i, grp i = 2 → Y t i = Y 0 i)) := by
  let W₀ := polarizationReductionWeight p grp σ_below ε κ_d
  have htb_meas : Measurable (fun Z : Fin N → ℝ ↦
      thresholdBelowPopKernel (fun _ ↦ 1)
        (multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp 0) Z)
          (subpopEmpiricalMeasure (subpopMembers grp 1) Z)) σ_below) := by
    have hK_meas : Measurable (fun w : ℝ ↦ thresholdBelowPopKernel (fun _ ↦ 1) w σ_below) :=
      (isPiecewiseContinuous_iff.mp
        (isPiecewiseContinuous_thresholdBelowPopKernel continuous_const)).1.comp
        (measurable_id.prodMk measurable_const)
    exact hK_meas.comp (continuous_multiPopDist_subpopEmpirical h0_ne h1_ne).measurable
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    dsimp only [W₀]; simp_rw [polarizationReductionWeight_def]
    have hcoeff_meas : Measurable (fun Z : Fin N → ℝ ↦
        if grp i = grp j then (1 : ℝ)
        else if (grp i = 0 ∨ grp i = 1) ∧ grp j = 2 then
          thresholdBelowPopKernel (fun _ ↦ 1)
            (multiPopDist p (subpopEmpiricalMeasure (subpopMembers grp 0) Z)
              (subpopEmpiricalMeasure (subpopMembers grp 1) Z)) σ_below
        else 0) := by
      split_ifs
      · exact measurable_const
      · exact htb_meas
      · exact measurable_const
    have hκ : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun Z : Fin N → ℝ ↦ (Z i, Z j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact hcoeff_meas.mul hκ
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦ by
    dsimp only [W₀]; rw [polarizationReductionWeight_def]
    refine mul_nonneg ?_ (hκ_nonneg i (Z i) (Z j))
    split_ifs
    · exact zero_le_one
    · rw [thresholdBelowPopKernel_def]; split_ifs <;> norm_num
    · exact le_rfl
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δ₀ ≤ W₀ Z i i := fun Z hZ i ↦ by
    dsimp only [W₀]; rw [polarizationReductionWeight_def, ite_eq_left rfl, one_mul]
    exact hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i)
  obtain ⟨X, hX0, hXsol, hXcube, _, hmin, hmax⟩ :=
    exists_global_filippovSolution_consensusField hα hW_meas hW_nn hδ₀ hW_diag hX₀
  have hX_stub : ∀ t ≥ 0, ∀ i, grp i = 2 → X t i = X₀ i := fun t ht i hi ↦ by
    rw [← hX0]
    exact stubborn_agent_const_of_filippovSolution hXsol (hα_stubborn i hi) ht
  refine ⟨⟨X, hX0, hXsol, hXcube, hX_stub, hmin, hmax⟩, fun Y hY0 hYsol t ht ↦ ?_⟩
  exact ⟨opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol t ht,
    fun i hi ↦ stubborn_agent_const_of_filippovSolution hYsol (hα_stubborn i hi) ht⟩

/-- **Three-Regime Polarization Reduction Theorem.**
Consider three populations `p₁ = {0}`, `p₂ = {1}`, and stubborn information-transferrer `p₃ = {2}`
(`grp = ![0, 1, 2]`, `α = ![1, 1, 0]`, `uniformKernel` with `ε = ![2, 2, 2]`) starting from the
polarized initial profile `X₀ = ![-3 / 4, 3 / 4, 0] ∈ opinionCube 3` (initial `1`-Wasserstein
polarization distance `3 / 2`):
1. **Regime 1 — Disconnected polarization (`σ_below = 2`, bridge inactive on `Ω³`)**:
   `X_row1 t = ![-3 / 4, 3 / 4, 0]` is a global Filippov solution on `[0, ∞)` with constant
   polarization distance `isolatedPopDist 1 grp (X_row1 t) 0 1 = 3 / 2` for all `t ≥ 0`.
2. **Regime 2 — Unconditional stubborn bridge (`σ_below = -1`, bridge permanently active)**:
   `X_row2 t = ![-3 / 4 * exp (-t / 2), 3 / 4 * exp (-t / 2), 0]` is a global Filippov solution
   on `[0, ∞)` with `X_row2 t 2 = 0` and polarization distance `(3 / 2) * exp (-t / 2) → 0`
   as `t → ∞` (full consensus at `0`).
3. **Regime 3 — Threshold-from-below bridge (`σ_below = 1 / 2 ∈ (0, 3 / 2)`)**:
   With arrest time `t_* = 2 * log 3 > 0`, the piecewise trajectory
   `X_row3 t = if t ≤ t_* then ![-3 / 4 * exp (-t / 2), 3 / 4 * exp (-t / 2), 0]
   else ![-1 / 4, 1 / 4, 0]`
   is a global Filippov solution on `[0, ∞)` starting at `X₀`, whose polarization distance
   strictly decreases from `3 / 2` to `1 / 2` on `[0, t_*]` and stabilizes at the strictly
   reduced, strictly positive residual polarization `1 / 2 ∈ (0, 3 / 2)` for all `t ≥ t_*`. -/
theorem polarizationReduction_threeRegimes :
    let grp : Fin 3 → Fin 3 := ![0, 1, 2]
    let α : Fin 3 → ℝ := ![1, 1, 0]
    let ε : Fin 3 → ℝ := ![2, 2, 2]
    let X₀ : Fin 3 → ℝ := ![-3 / 4, 3 / 4, 0]
    let t_star : ℝ := 2 * Real.log 3
    let X_row1 : ℝ → Fin 3 → ℝ := fun _ ↦ X₀
    let X_row2 : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![-3 / 4 * Real.exp (-t / 2), 3 / 4 * Real.exp (-t / 2), 0]
    let X_row3 : ℝ → Fin 3 → ℝ := fun t ↦
      if t ≤ t_star then ![-3 / 4 * Real.exp (-t / 2), 3 / 4 * Real.exp (-t / 2), 0]
      else ![-1 / 4, 1 / 4, 0]
    X₀ ∈ opinionCube 3 ∧ 0 < t_star ∧
      isolatedPopDist 1 grp X₀ 0 1 = 3 / 2 ∧
      (IsFilippovSolution (polarizationReductionField 1 grp α 2 ε uniformKernel) 0 X_row1 ∧
        ∀ t ≥ 0, isolatedPopDist 1 grp (X_row1 t) 0 1 = 3 / 2) ∧
      (X_row2 0 = X₀ ∧
        IsFilippovSolution (polarizationReductionField 1 grp α (-1) ε uniformKernel) 0 X_row2 ∧
        (∀ t ≥ 0, X_row2 t 2 = 0) ∧
        Tendsto (fun t ↦ isolatedPopDist 1 grp (X_row2 t) 0 1) atTop (𝓝 0)) ∧
      (X_row3 0 = X₀ ∧
        IsFilippovSolution (polarizationReductionField 1 grp α (1 / 2) ε uniformKernel) 0 X_row3 ∧
        (∀ t ≥ 0, X_row3 t 2 = 0) ∧
        (∀ t ≥ t_star, isolatedPopDist 1 grp (X_row3 t) 0 1 = 1 / 2) ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < isolatedPopDist 1 grp X₀ 0 1) := by
  intro grp α ε X₀ t_star X_row1 X_row2 X_row3
  have hX₀ : X₀ ∈ opinionCube 3 := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [X₀], by norm_num [X₀]⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht_star_pos : 0 < t_star := by dsimp [t_star]; positivity
  -- Empirical distance between singleton sub-populations {0} and {1} is |Z 0 - Z 1|
  have hs0 : subpopMembers grp 0 = {0} := by ext i; fin_cases i <;> simp [grp]
  have hs1 : subpopMembers grp 1 = {1} := by ext i; fin_cases i <;> simp [grp]
  have h0_ne : (subpopMembers grp 0).Nonempty := by rw [hs0]; simp
  have h1_ne : (subpopMembers grp 1).Nonempty := by rw [hs1]; simp
  have hdist01 : ∀ Z : Fin 3 → ℝ,
      multiPopDist 1 (subpopEmpiricalMeasure (subpopMembers grp 0) Z)
        (subpopEmpiricalMeasure (subpopMembers grp 1) Z) = |Z 0 - Z 1| := fun Z ↦ by
    rw [hs0, hs1, subpopEmpiricalMeasure_def, subpopEmpiricalMeasure_def]
    simp [multiPopDist_dirac_eq_opinionDist, opinionDist_def]
  have hiso01 : ∀ Z : Fin 3 → ℝ, isolatedPopDist 1 grp Z 0 1 = |Z 0 - Z 1| := fun Z ↦ by
    rw [isolatedPopDist_def]; exact hdist01 Z
  have hinit_dist : isolatedPopDist 1 grp X₀ 0 1 = 3 / 2 := by rw [hiso01 X₀]; norm_num [X₀]
  -- Measurability helper from polarizationReduction_wellPosed
  have hmeas_field : ∀ σ_b : ℝ,
      Measurable (polarizationReductionField 1 grp α σ_b ε uniformKernel) := fun σ_b ↦ by
    have hwp := polarizationReduction_wellPosed (p := 1) grp h0_ne h1_ne
      (α := α) σ_b (ε := ε) (κ_d := uniformKernel)
      (fun i ↦ by fin_cases i <;> norm_num [α])
      (fun i hi ↦ by fin_cases i <;> simp [grp, α] at hi ⊢)
      (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
      (fun i x y ↦ (uniformKernel_mem x y (ε i)).1) zero_lt_one
      (fun i x _ ↦ by
        rw [uniformKernel_of_le (by rw [opinionDist_self]; fin_cases i <;> norm_num [ε])]) hX₀
    exact hwp.1.choose_spec.2.1.measurable_field
  -- Open neighborhood of [-3/4, 3/4]^3 where all pairwise distances < 2 = ε i
  let U_box : Set (Fin 3 → ℝ) := {Z | ∀ i, |Z i| < 7 / 8}
  have hU_box : IsOpen U_box := by
    rw [show U_box = ⋂ i : Fin 3, {Z : Fin 3 → ℝ | |Z i| < 7 / 8} by ext Z; simp [U_box]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt ((continuous_apply i).abs) continuous_const
  have hu_box : ∀ Z ∈ U_box, ∀ i j : Fin 3, uniformKernel (Z i) (Z j) (ε i) = 1 :=
    fun Z hZ i j ↦ by
      apply uniformKernel_of_le
      rw [opinionDist_def]
      have hi := abs_lt.mp (hZ i)
      have hj := abs_lt.mp (hZ j)
      have hεi : ε i = 2 := by fin_cases i <;> rfl
      rw [hεi, abs_le]; constructor <;> linarith
  -- Formulas for polarizationReductionField on the inactive-bridge and active-bridge subsets
  have hfield_inactive : ∀ σ_b : ℝ, ∀ Z ∈ U_box, |Z 0 - Z 1| ≤ σ_b →
      polarizationReductionField 1 grp α σ_b ε uniformKernel Z = 0 := fun σ_b Z hZ hle ↦ by
    ext i
    rw [polarizationReductionField_def, polarizationReductionNorm_def]
    have htb : thresholdBelowPopKernel (fun _ ↦ 1)
        (multiPopDist 1 (subpopEmpiricalMeasure (subpopMembers grp 0) Z)
          (subpopEmpiricalMeasure (subpopMembers grp 1) Z)) σ_b = 0 := by
      rw [hdist01 Z, thresholdBelowPopKernel_def, ite_eq_left hle]
    simp only [polarizationReductionWeight_def, htb, hu_box Z hZ, mul_one, Fin.sum_univ_three]
    fin_cases i <;> simp [grp, α]
  let G_bridge : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun Z ↦ ![(-Z 0 + Z 2) / 2, (-Z 1 + Z 2) / 2, 0]
  have hG_bridge_cont : Continuous G_bridge := by
    refine continuous_pi fun i ↦ ?_
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp [G_bridge] <;> fun_prop
  have hfield_active : ∀ σ_b : ℝ, ∀ Z ∈ U_box, σ_b < |Z 0 - Z 1| →
      polarizationReductionField 1 grp α σ_b ε uniformKernel Z = G_bridge Z :=
    fun σ_b Z hZ hgt ↦ by
      ext i
      rw [polarizationReductionField_def, polarizationReductionNorm_def]
      have htb : thresholdBelowPopKernel (fun _ ↦ 1)
          (multiPopDist 1 (subpopEmpiricalMeasure (subpopMembers grp 0) Z)
            (subpopEmpiricalMeasure (subpopMembers grp 1) Z)) σ_b = 1 := by
        rw [hdist01 Z, thresholdBelowPopKernel_def, ite_eq_right (not_le_of_gt hgt)]
      simp only [polarizationReductionWeight_def, htb, hu_box Z hZ, mul_one, Fin.sum_univ_three]
      fin_cases i <;> simp [grp, α, G_bridge] <;> ring
  -- Regime 1: σ_below = 2
  have hX₀_in_box : X₀ ∈ U_box := fun i ↦ by fin_cases i <;> norm_num [X₀]
  have hrow1_sol :
      IsFilippovSolution (polarizationReductionField 1 grp α 2 ε uniformKernel) 0 X_row1 := by
    let F1 := polarizationReductionField 1 grp α 2 ε uniformKernel
    have hopen1 : IsOpen (U_box ∩ {Z : Fin 3 → ℝ | |Z 0 - Z 1| < 2}) :=
      hU_box.inter (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 1)))
        continuous_const)
    have hmem1 : X₀ ∈ U_box ∩ {Z : Fin 3 → ℝ | |Z 0 - Z 1| < 2} :=
      ⟨hX₀_in_box, by norm_num [X₀]⟩
    have hcont1 : ContinuousAt F1 X₀ :=
      continuousAt_const.congr (Filter.eventuallyEq_of_mem (hopen1.mem_nhds hmem1)
        fun Z hZ ↦ (hfield_inactive 2 Z hZ.1 hZ.2.le).symm)
    refine ⟨hmeas_field 2, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨continuous_const.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp [X_row1], ?_⟩⟩⟩
    filter_upwards with s
    dsimp only [X_row1]
    rw [filippovConvexification_eq_singleton_of_continuousAt hcont1]
    dsimp only [F1]
    rw [hfield_inactive 2 X₀ hX₀_in_box (by norm_num [X₀])]
    exact Set.mem_singleton 0
  -- Shared derivative and bounds for X_row2
  let V2 : ℝ → Fin 3 → ℝ :=
    fun s ↦ ![3 / 8 * Real.exp (-s / 2), -3 / 8 * Real.exp (-s / 2), 0]
  have hX2_cont : Continuous X_row2 := by
    refine continuous_pi fun i ↦ ?_
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp [X_row2] <;> fun_prop
  have hV2_cont : Continuous V2 := by
    refine continuous_pi fun i ↦ ?_
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp [V2] <;> fun_prop
  have hX2_deriv : ∀ s : ℝ, HasDerivAt X_row2 (V2 s) s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / 2)) (-1 / 2 * Real.exp (-s / 2)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2) s := by
        simpa using (hasDerivAt_neg s).div_const 2
      exact hlin.exp.congr_deriv (by ring)
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (hexp.const_mul (-3 / 4 : ℝ)).congr_deriv (by simp [V2]; ring)
    · exact (hexp.const_mul (3 / 4 : ℝ)).congr_deriv (by simp [V2]; ring)
    · exact hasDerivAt_const s 0
  have hG_on_X2 : ∀ s : ℝ, G_bridge (X_row2 s) = V2 s := fun s ↦ by
    ext i; fin_cases i <;> simp [G_bridge, X_row2, V2] <;> ring
  have hX2_in_box : ∀ s ≥ 0, X_row2 s ∈ U_box := fun s hs i ↦ by
    have h0 : 0 < Real.exp (-s / 2) := Real.exp_pos (-s / 2)
    have h1 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      exact abs_lt.mpr (by dsimp [X_row2]; constructor <;> linarith)
  -- Regime 2: σ_below = -1
  have hX2_0 : X_row2 0 = X₀ := by ext i; fin_cases i <;> norm_num [X_row2, X₀]
  have hrow2_sol :
      IsFilippovSolution (polarizationReductionField 1 grp α (-1) ε uniformKernel) 0 X_row2 := by
    let F2 := polarizationReductionField 1 grp α (-1) ε uniformKernel
    refine ⟨hmeas_field (-1), ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX2_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨V2, hV2_cont.intervalIntegrable _ _, fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX2_deriv s) (hV2_cont.intervalIntegrable 0 t)
      ext i; have hi := congrFun hftc i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hcont2 : ContinuousAt F2 (X_row2 s) :=
        hG_bridge_cont.continuousAt.congr
          (Filter.eventuallyEq_of_mem (hU_box.mem_nhds (hX2_in_box s hs.1)) fun Z hZ ↦
            (hfield_active (-1) Z hZ (by linarith [abs_nonneg (Z 0 - Z 1)])).symm)
      rw [filippovConvexification_eq_singleton_of_continuousAt hcont2]
      dsimp only [F2]
      rw [hfield_active (-1) (X_row2 s) (hX2_in_box s hs.1)
        (by linarith [abs_nonneg (X_row2 s 0 - X_row2 s 1)]), hG_on_X2 s]
      exact Set.mem_singleton _
  have hrow2_dist_lim : Tendsto (fun t ↦ isolatedPopDist 1 grp (X_row2 t) 0 1) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ isolatedPopDist 1 grp (X_row2 t) 0 1) =
        fun t ↦ 3 / 2 * Real.exp (-t / 2) := funext fun t ↦ by
      rw [hiso01 (X_row2 t)]
      dsimp only [X_row2]
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        show -3 / 4 * Real.exp (-t / 2) - 3 / 4 * Real.exp (-t / 2) =
          -(3 / 2 * Real.exp (-t / 2)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [heq]
    have hhalf_bot : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot := by
      simpa [div_eq_mul_inv] using
        tendsto_neg_atTop_atBot.atBot_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    simpa using (Real.tendsto_exp_atBot.comp hhalf_bot).const_mul (3 / 2 : ℝ)
  -- Regime 3: σ_below = 1 / 2, arrest at t_star = 2 * log 3
  have hexp_tstar : Real.exp (-t_star / 2) = 1 / 3 := by
    have h1 : -t_star / 2 = -Real.log 3 := by dsimp [t_star]; ring
    rw [h1, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
  have hX2_at_tstar : X_row2 t_star = ![-1 / 4, 1 / 4, 0] := by
    ext i; fin_cases i <;> simp [X_row2, hexp_tstar] <;> norm_num
  have hX3_0 : X_row3 0 = X₀ := by
    dsimp only [X_row3]
    rw [ite_eq_left ht_star_pos.le]
    exact hX2_0
  have hX3_cont : Continuous X_row3 :=
    Continuous.if_le hX2_cont continuous_const continuous_id continuous_const
      fun s hs ↦ hs ▸ hX2_at_tstar
  let V3 : ℝ → Fin 3 → ℝ := fun s ↦ if s ≤ t_star then V2 s else 0
  have hV3_meas : StronglyMeasurable V3 :=
    StronglyMeasurable.ite measurableSet_Iic hV2_cont.stronglyMeasurable stronglyMeasurable_const
  have hV3_int : ∀ a b : ℝ, IntervalIntegrable V3 volume a b := fun a b ↦ by
    refine (hV2_cont.intervalIntegrable (μ := volume) a b).mono_fun
      hV3_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp only [V3]; split_ifs
    · exact le_rfl
    · simp
  have hX3_ftc : ∀ t ≥ 0, X_row3 0 + ∫ s in (0 : ℝ)..t, V3 s = X_row3 t := fun t ht ↦ by
    by_cases hle : t ≤ t_star
    · have hcongr : ∫ s in (0 : ℝ)..t, V3 s = ∫ s in (0 : ℝ)..t, V2 s := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        rw [Set.uIoc_of_le ht] at hs
        exact ite_eq_left (hs.2.trans hle)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX2_deriv s) (hV2_cont.intervalIntegrable 0 t)
      rw [hcongr, hftc, hX3_0, ← hX2_0]
      dsimp only [X_row3]; rw [ite_eq_left hle]
      exact add_sub_cancel (X_row2 0) (X_row2 t)
    · push Not at hle
      rw [← intervalIntegral.integral_add_adjacent_intervals (hV3_int 0 t_star)
        (hV3_int t_star t)]
      have hint1 : ∫ s in (0 : ℝ)..t_star, V3 s = X_row2 t_star - X_row2 0 := by
        have hcongr : ∫ s in (0 : ℝ)..t_star, V3 s = ∫ s in (0 : ℝ)..t_star, V2 s := by
          refine intervalIntegral.integral_congr_ae ?_
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [Set.uIoc_of_le ht_star_pos.le] at hs
          exact ite_eq_left hs.2
        rw [hcongr]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t_star)
          (fun s _ ↦ hX2_deriv s) (hV2_cont.intervalIntegrable 0 t_star)
      have hint2 : ∫ s in t_star..t, V3 s = 0 := by
        have hcongr : ∫ s in t_star..t, V3 s = ∫ _ in t_star..t, (0 : Fin 3 → ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [Set.uIoc_of_le hle.le] at hs
          exact ite_eq_right (not_le_of_gt hs.1)
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hint1, hint2, add_zero, hX3_0, ← hX2_0, add_sub_cancel]
      dsimp only [X_row3]; rw [ite_eq_right (not_le_of_gt hle)]
      exact hX2_at_tstar
  have hrow3_sol :
      IsFilippovSolution (polarizationReductionField 1 grp α (1 / 2) ε uniformKernel) 0 X_row3 := by
    let F3 := polarizationReductionField 1 grp α (1 / 2) ε uniformKernel
    refine ⟨hmeas_field (1 / 2), ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX3_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨V3, hV3_int 0 T, fun t ht ↦ (hX3_ftc t ht.1).symm, ?_⟩⟩⟩
    have hnot_tstar : ∀ᵐ s ∂volume, s ≠ t_star := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hnot_tstar] with s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Before t_star: |X_row2 s 0 - X_row2 s 1| > 1 / 2
      have hgt_half : (1 / 2 : ℝ) < |X_row2 s 0 - X_row2 s 1| := by
        have hexp_gt : (1 / 3 : ℝ) < Real.exp (-s / 2) := by
          rw [← hexp_tstar]
          exact Real.exp_lt_exp.mpr (by linarith)
        dsimp only [X_row2]
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          show -3 / 4 * Real.exp (-s / 2) - 3 / 4 * Real.exp (-s / 2) =
            -(3 / 2 * Real.exp (-s / 2)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        linarith
      let U_act := U_box ∩ {Z : Fin 3 → ℝ | (1 / 2 : ℝ) < |Z 0 - Z 1|}
      have hU_act : IsOpen U_act :=
        hU_box.inter (isOpen_lt continuous_const
          (continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 1))))
      have hmem_act : X_row2 s ∈ U_act := ⟨hX2_in_box s hs.1, hgt_half⟩
      have hcont3 : ContinuousAt F3 (X_row2 s) :=
        hG_bridge_cont.continuousAt.congr
          (Filter.eventuallyEq_of_mem (hU_act.mem_nhds hmem_act)
            fun Z hZ ↦ (hfield_active (1 / 2) Z hZ.1 hZ.2).symm)
      dsimp only [V3, X_row3]
      rw [ite_eq_left hlt.le, ite_eq_left hlt.le,
        filippovConvexification_eq_singleton_of_continuousAt hcont3]
      dsimp only [F3]
      rw [hfield_active (1 / 2) (X_row2 s) (hX2_in_box s hs.1) hgt_half, hG_on_X2 s]
      exact Set.mem_singleton _
    · -- After t_star: X_row3 s = ![-1/4, 1/4, 0] lies in closure of open region where F3 = 0
      dsimp only [V3, X_row3]
      rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_le_of_gt hgt)]
      let U_inact := U_box ∩ {Z : Fin 3 → ℝ | |Z 0 - Z 1| < 1 / 2}
      have hU_inact : IsOpen U_inact :=
        hU_box.inter (isOpen_lt
          (continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 1))) continuous_const)
      have hclos : (![-1 / 4, 1 / 4, 0] : Fin 3 → ℝ) ∈ closure U_inact := by
        rw [Metric.mem_closure_iff]
        intro r hr
        let η : ℝ := min (r / 2) (1 / 4)
        have hη_pos : 0 < η := lt_min (half_pos hr) (by norm_num)
        have hη_le : η ≤ 1 / 4 := min_le_right _ _
        have hη_lt_r : η < r := (min_le_left (r / 2) (1 / 4)).trans_lt (half_lt_self hr)
        refine ⟨![-1 / 4 + η, 1 / 4, 0], ⟨?_, ?_⟩, ?_⟩
        · intro i
          rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            exact abs_lt.mpr (by dsimp; constructor <;> linarith)
        · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show -1 / 4 + η - 1 / 4 = -(1 / 2 - η) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
          linarith
        · refine (dist_pi_lt_iff hr).mpr fun i ↦ ?_
          rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simp only [Matrix.cons_val_zero, Real.dist_eq]
            rw [show -1 / 4 - (-1 / 4 + η) = -η by ring, abs_neg, abs_of_pos hη_pos]
            exact hη_lt_r
          · simp [hr]
          · simp [hr]
      exact mem_filippovConvexification_of_mem_closure_open_eq hU_inact hclos
        fun Z hZ ↦ hfield_inactive (1 / 2) Z hZ.1 hZ.2.le
  have hrow3_stub : ∀ t ≥ 0, X_row3 t 2 = 0 := fun t _ ↦ by
    dsimp only [X_row3]; split_ifs <;> rfl
  have hrow3_post : ∀ t ≥ t_star, isolatedPopDist 1 grp (X_row3 t) 0 1 = 1 / 2 := fun t ht ↦ by
    rw [hiso01]
    rcases eq_or_lt_of_le ht with rfl | hgt
    · dsimp only [X_row3]; rw [ite_eq_left le_rfl, hexp_tstar]; norm_num
    · dsimp only [X_row3]; rw [ite_eq_right (not_le_of_gt hgt)]; norm_num
  exact ⟨hX₀, ht_star_pos, hinit_dist,
    ⟨hrow1_sol, fun _ _ ↦ hinit_dist⟩,
    ⟨hX2_0, hrow2_sol, fun _ _ ↦ rfl, hrow2_dist_lim⟩,
    ⟨hX3_0, hrow3_sol, hrow3_stub, hrow3_post, by norm_num, by rw [hinit_dist]; norm_num⟩⟩

end PolarizationReduction

end Papers.arxiv_2311_16986
