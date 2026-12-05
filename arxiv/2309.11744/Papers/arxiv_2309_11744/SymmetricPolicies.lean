module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.SymmetricConcentration

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetric Policy Disintegration Near-Optimality Under Discounted Cost

This module formalizes Appendix A and Proposition 3 in Section 4.3 of Bayraktar and Kara
(`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`) under standard Lean axioms (Theorem 7
and Remark 6 follow in `SymmetricAverageCost.lean`):

1. **Appendix A weak-limit closure (`isOptimalDiscountedAction_of_tendsto`,
   `exists_subseq_tendsto_optimal_action`)**: any limit point of $\beta$-discounted optimal
   infinite-population state-action distributions along $\mu_n \to \mu$ is optimal for $\mu$.
2. **Symmetric Bellman evaluation operator `symEvalOp`**: contractive evaluation operator for
   `symEmpPolicyKernel N γ`, its finite-iteration trajectory expansion `iterate_symEvalOp_eq_traj`,
   uniform geometric convergence to `discountedCost`, and uniform $N \to \infty$ convergence
   `tendstoUniformly_symEvalOp` and `tendstoUniformly_iterate_symEvalOp`.
3. **Proposition 3**: near-optimality of symmetric discounted policies
   under discounted cost (`tendsto_discountedCost_symEmpPolicyKernel`,
   `tendsto_discountedCost_symEmpPolicyKernel_sub_opt`, and team-level analogues).

## Source correspondence

- Appendix A: `isOptimalDiscountedAction_of_tendsto`,
  `exists_subseq_tendsto_optimal_action`, `symEvalOp`, `iterate_symEvalOp_eq_traj`,
  `tendstoUniformly_symEvalOp`, `tendstoUniformly_iterate_symEvalOp`.
- Section 4.3 Proposition 3:
  `tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt_inf`,
  `tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt`,
  `tendsto_discountedCost_symEmpPolicyKernel`,
  `tendsto_discountedCost_symEmpPolicyKernel_sub_opt`, `tendsto_discountedCost_symTeamKernel`,
  `tendsto_discountedCost_symTeamKernel_sub_opt`.

## Formalization Notes

None for Proposition 3 and Appendix A. (Note: as discussed in `SymmetricConcentration.lean`, the
agent-level i.i.d. symmetric policy realizes the disintegrated distribution $g_\beta(\mu^N)$ in
expectation and $L^1$-$W_1$ concentration via `symTeamKernel` / `symEmpPolicyKernel`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private lemma empBorelTwo (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma tri_four (a b c d : ℝ) : |a - d| ≤ |a - b| + (|b - c| + |c - d|) := by
  have h1 := abs_add_le (a - b) ((b - c) + (c - d))
  have h2 := abs_add_le (b - c) (c - d)
  have hr : (a - b) + ((b - c) + (c - d)) = a - d := by ring
  rw [hr] at h1
  linarith

private lemma continuous_uncurry_stageCost'' {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (stageCost (U := U) (X := X) c)) :=
  (continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl

private lemma continuous_uncurry_finiteStageCost'' {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U]
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) :=
  (continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl

/-- Borel measurability of the `N`-agent optimal `β`-discounted value function. -/
lemma measurable_optDiscountedCost_finite {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W]
    (Pw : Measure W) [IsProbabilityMeasure Pw] [MeasurableSpace W₀] (P0 : Measure W₀)
    [IsProbabilityMeasure P0] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Measurable (optDiscountedCost (finiteAdmissibleActions (U := U) N)
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) β) := by
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have : CompactSpace ↥(empiricalSimplex N 1 (U × X)) := compactSpace_empiricalSimplex N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorelTwo N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelTwo N
  exact (continuous_optDiscountedCost (isContinuousCorrespondence_finiteAdmissibleActions N)
    (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (continuous_uncurry_finiteStageCost'' hLip)
    (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
    hβ₀ hβ₁).measurable

/-- Uniform sup-norm bound `|K_β^{N,*}(μN)| ≤ Ck / (1 - β)` for `0 ≤ β < 1`. -/
lemma abs_optDiscountedCost_finite_le_div {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W]
    (Pw : Measure W) [IsProbabilityMeasure Pw] [MeasurableSpace W₀] (P0 : Measure W₀)
    [IsProbabilityMeasure P0] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc Ck : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) (hk_c_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μN : ↥(empiricalSimplex N 1 X)) :
    |optDiscountedCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) β μN| ≤ Ck / (1 - β) := by
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have : CompactSpace ↥(empiricalSimplex N 1 (U × X)) := compactSpace_empiricalSimplex N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorelTwo N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelTwo N
  have : Nonempty ↥(empiricalSimplex N 1 X) := ⟨μN⟩
  rw [optDiscountedCost_eq_optDiscountedBCF (isContinuousCorrespondence_finiteAdmissibleActions N)
    (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (continuous_uncurry_finiteStageCost'' hLip)
    (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
    hβ₀ hβ₁ μN]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ μN).trans (norm_optDiscountedBCF_le
    (finiteAdmissibleActions (U := U) N) (finiteTransitionKernel Pw P0 f hf)
    (finiteStageCost N c) (continuous_uncurry_finiteStageCost'' hLip) _
    (isContinuousCorrespondence_finiteAdmissibleActions N) (abs_finiteStageCost_le hk_c_bdd)
    hβ₀ hβ₁)

private lemma wassersteinOneInsts (X U : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    BorelSpace (TauCeti.WassersteinSpace 1 X) ∧
      BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) ∧
      CompactSpace (TauCeti.WassersteinSpace 1 X) ∧
      CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
  ⟨borelSpace_wassersteinSpace_one, borelSpace_wassersteinSpace_one,
    compactSpace_wassersteinSpace ENNReal.one_ne_top,
    compactSpace_wassersteinSpace ENNReal.one_ne_top⟩

end Helpers

/-! ### 1. Appendix A: Weak-Limit Closure of Optimal Infinite-Population Actions -/

section AppendixA

variable {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- **Appendix A weak-limit closure**: if `μs n → μ`,
`Θs n ∈ infAdmissibleActions (μs n)` solves the `β`-discounted Bellman optimality equation at
`μs n`, and `Θs n → Θ`, then `Θ ∈ infAdmissibleActions μ` and attains the Bellman equation at `μ`.
-/
theorem isOptimalDiscountedAction_of_tendsto (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {μs : ℕ → TauCeti.WassersteinSpace 1 X} {μ : TauCeti.WassersteinSpace 1 X}
    {Θs : ℕ → TauCeti.WassersteinSpace 1 (U × X)} {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hμs : Tendsto μs atTop (𝓝 μ)) (hΘs : Tendsto Θs atTop (𝓝 Θ))
    (hmem : ∀ n, Θs n ∈ infAdmissibleActions (U := U) (μs n))
    (hopt : ∀ n, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β (μs n) =
      stageCost c (μs n) (Θs n) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μs n, Θs n)) :
    Θ ∈ infAdmissibleActions (U := U) μ ∧
      optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
        stageCost c μ Θ +
          β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
            ∂infTransitionKernel Pw P0 f hf (μ, Θ) := by
  obtain ⟨_, _, _, _⟩ := wassersteinOneInsts X U
  have : Nonempty U := (nonempty_of_isProbabilityMeasure
    (μ := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)))).elim fun z ↦ ⟨z.1⟩
  let V := optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β
  have hV_cont : Continuous V :=
    continuous_optDiscountedCost isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf)
      ((continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl)
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) hβ₀ hβ₁
  have hΘ_mem : Θ ∈ infAdmissibleActions (U := U) μ := by
    rw [mem_infAdmissibleActions_iff]
    have hsnd_lim : Tendsto (fun n ↦ sndMarginal (Θs n)) atTop (𝓝 (sndMarginal Θ)) :=
      (continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp hΘs
    exact tendsto_nhds_unique (hsnd_lim.congr fun n ↦ mem_infAdmissibleActions_iff.1 (hmem n)) hμs
  have hrhs_cont : Continuous (fun p : TauCeti.WassersteinSpace 1 X ×
      TauCeti.WassersteinSpace 1 (U × X) ↦
      stageCost c p.1 p.2 + β * ∫ μ₁, V μ₁ ∂infTransitionKernel Pw P0 f hf p) :=
    (continuous_stageCost hLip).add
      (continuous_const.mul (continuous_integral_infTransitionKernel Pw P0 hf hLip hV_cont))
  have hlhs_lim : Tendsto (fun n ↦ V (μs n)) atTop (𝓝 (V μ)) :=
    hV_cont.continuousAt.tendsto.comp hμs
  have hrhs_lim : Tendsto (fun n ↦ stageCost c (μs n) (Θs n) +
      β * ∫ μ₁, V μ₁ ∂infTransitionKernel Pw P0 f hf (μs n, Θs n)) atTop
      (𝓝 (stageCost c μ Θ + β * ∫ μ₁, V μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) :=
    hrhs_cont.continuousAt.tendsto.comp (hμs.prodMk_nhds hΘs)
  exact ⟨hΘ_mem, tendsto_nhds_unique (hlhs_lim.congr fun n ↦ hopt n) hrhs_lim⟩

/-- **Appendix A convergent optimal action extraction**: any sequence
of optimal actions `Θs n` along `μs n → μ` admits a convergent subsequence whose limit `Θ` belongs
to `infAdmissibleActions μ` and attains the infinite-population Bellman equation at `μ`. -/
theorem exists_subseq_tendsto_optimal_action (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {μs : ℕ → TauCeti.WassersteinSpace 1 X} {μ : TauCeti.WassersteinSpace 1 X}
    (Θs : ℕ → TauCeti.WassersteinSpace 1 (U × X))
    (hμs : Tendsto μs atTop (𝓝 μ))
    (hmem : ∀ n, Θs n ∈ infAdmissibleActions (U := U) (μs n))
    (hopt : ∀ n, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β (μs n) =
      stageCost c (μs n) (Θs n) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μs n, Θs n)) :
    ∃ (φ : ℕ → ℕ) (Θ : TauCeti.WassersteinSpace 1 (U × X)),
      StrictMono φ ∧ Tendsto (Θs ∘ φ) atTop (𝓝 Θ) ∧
      Θ ∈ infAdmissibleActions (U := U) μ ∧
      optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
        stageCost c μ Θ +
          β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
            ∂infTransitionKernel Pw P0 f hf (μ, Θ) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  obtain ⟨Θ, -, φ, hφ_mono, hΘ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (Θs n))
  obtain ⟨hΘ_mem, hΘ_opt⟩ := isOptimalDiscountedAction_of_tendsto Pw P0 f hf hLip hβ₀ hβ₁
    (hμs.comp hφ_mono.tendsto_atTop) hΘ_lim (fun k ↦ hmem (φ k)) (fun k ↦ hopt (φ k))
  exact ⟨φ, Θ, hφ_mono, hΘ_lim, hΘ_mem, hΘ_opt⟩

end AppendixA

/-! ### 2. Symmetric Bellman Evaluation Operator and Uniform Convergence -/

section SymmetricEvalOperator

variable {X U W W₀ : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Symmetric policy Bellman evaluation operator $T^N$ on $\mathcal{P}_N(X)$ associated with the
agent-level kernel `γ`:
$(T^N v)(\mu^N) = \int \bigl(k^N(\mu^N, \Theta^N) + \beta \int v(\mu_1^N)\,\eta^N(d\mu_1^N \mid
\mu^N, \Theta^N)\bigr)\,\mathrm{symEmpPolicyKernel}_N(\gamma)(\mu^N)(d\Theta^N)$. -/
def symEvalOp (N : ℕ) [NeZero N] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U) (β : ℝ)
    (v : ↥(empiricalSimplex N 1 X) → ℝ) (μN : ↥(empiricalSimplex N 1 X)) : ℝ :=
  ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)),
    (finiteStageCost N c μN ΘN +
      β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN))
    ∂(symEmpPolicyKernel N γ μN)

/-- Definitional formula for `symEvalOp`. -/
theorem symEvalOp_def (N : ℕ) [NeZero N] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U) (β : ℝ) :
    symEvalOp Pw P0 f hf N c γ β = fun v μN ↦
      ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)),
        (finiteStageCost N c μN ΘN +
          β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN))
        ∂(symEmpPolicyKernel N γ μN) := by
  rfl

/-- Pointwise evaluation formula for `symEvalOp`. -/
@[simp, grind =]
theorem symEvalOp_apply (N : ℕ) [NeZero N] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U) (β : ℝ)
    (v : ↥(empiricalSimplex N 1 X) → ℝ) (μN : ↥(empiricalSimplex N 1 X)) :
    symEvalOp Pw P0 f hf N c γ β v μN =
      ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)),
        (finiteStageCost N c μN ΘN +
          β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN))
        ∂(symEmpPolicyKernel N γ μN) := by
  rfl

private lemma measurable_uncurry_finiteStageCost_of_c {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  rw [show Function.uncurry (finiteStageCost (U := U) (X := X) N c) = fun p ↦ (N : ℝ)⁻¹ *
      ∑ i : Fin N, c (empiricalRep N p.2 i).2 (empiricalRep N p.2 i).1 p.1.1 by
    funext ⟨μ', Θ⟩; rw [Function.uncurry_apply_pair, finiteStageCost_apply,
      ← empiricalMeasureToWassersteinSpace_empiricalRep N Θ]
    exact stageCost_empiricalMeasure c μ'.1 (fun i ↦ (empiricalRep N Θ i).1) _]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hi : Measurable (fun p : ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ empiricalRep N p.2 i) :=
    (measurable_pi_apply i).comp ((measurable_empiricalRep (Y := U × X) N).comp measurable_snd)
  exact hc.comp ((measurable_snd.comp hi).prodMk ((measurable_fst.comp hi).prodMk
    (measurable_subtype_coe.comp measurable_fst)))

/-- `symEvalOp` preserves Borel measurability for bounded measurable `c` and `v`. -/
theorem measurable_symEvalOp {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (β : ℝ)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} (hv : Measurable v) :
    Measurable (symEvalOp Pw P0 f hf N c γ β v) := by
  have hF_meas : Measurable (fun p : ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ finiteStageCost N c p.1 p.2 +
      β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf p) :=
    (measurable_uncurry_finiteStageCost_of_c hc).add
      (measurable_const.mul hv.stronglyMeasurable.integral_kernel.measurable)
  exact hF_meas.stronglyMeasurable.integral_kernel_prod_right.measurable

/-- Uniform sup-norm bound `|symEvalOp ... v μN| ≤ Ck + |β| * Cv`. -/
theorem abs_symEvalOp_le {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (β : ℝ)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} {Cv : ℝ} (hv_bdd : ∀ μN, |v μN| ≤ Cv)
    (μN : ↥(empiricalSimplex N 1 X)) :
    |symEvalOp Pw P0 f hf N c γ β v μN| ≤ Ck + |β| * Cv := by
  rw [symEvalOp_apply]
  refine abs_integral_le_of_bound (symEmpPolicyKernel N γ μN) fun ΘN ↦ ?_
  refine (abs_add_le _ _).trans (add_le_add (abs_finiteStageCost_le hc_bdd μN ΘN) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μN, ΘN)) hv_bdd) (abs_nonneg β)

/-- Preservation of `|v| ≤ Ck / (1 - β)` by `symEvalOp` for `0 ≤ β < 1`. -/
theorem abs_symEvalOp_le_div {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} (hv_bdd : ∀ μN, |v μN| ≤ Ck / (1 - β))
    (μN : ↥(empiricalSimplex N 1 X)) :
    |symEvalOp Pw P0 f hf N c γ β v μN| ≤ Ck / (1 - β) := by
  refine (abs_symEvalOp_le Pw P0 f hf hc_bdd γ β hv_bdd μN).trans_eq ?_
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [abs_of_nonneg hβ₀]
  field_simp [h1β]
  ring

/-- `|β|`-contraction of `symEvalOp` in the uniform norm on bounded measurable functions. -/
theorem abs_symEvalOp_sub_le {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (β : ℝ)
    {v₁ v₂ : ↥(empiricalSimplex N 1 X) → ℝ} {C₁ C₂ D : ℝ}
    (hv₁_meas : Measurable v₁) (hv₁_bdd : ∀ μN, |v₁ μN| ≤ C₁)
    (hv₂_meas : Measurable v₂) (hv₂_bdd : ∀ μN, |v₂ μN| ≤ C₂)
    (hD : ∀ μN, |v₁ μN - v₂ μN| ≤ D) (μN : ↥(empiricalSimplex N 1 X)) :
    |symEvalOp Pw P0 f hf N c γ β v₁ μN - symEvalOp Pw P0 f hf N c γ β v₂ μN| ≤ |β| * D := by
  have hc_m : Measurable (fun ΘN ↦ finiteStageCost N c μN ΘN) :=
    (measurable_uncurry_finiteStageCost_of_c hc).comp (measurable_const.prodMk measurable_id)
  have hint_fn : ∀ (v : ↥(empiricalSimplex N 1 X) → ℝ) (C : ℝ), Measurable v → (∀ μ, |v μ| ≤ C) →
      Integrable (fun ΘN ↦ finiteStageCost N c μN ΘN +
        β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN))
        (symEmpPolicyKernel N γ μN) := fun v C hv hC ↦
    Integrable.of_bound
      ((hc_m.add (measurable_const.mul
        ((hv.stronglyMeasurable.integral_kernel.comp_measurable
          (measurable_const.prodMk measurable_id)).measurable))).aestronglyMeasurable)
      (Ck + |β| * C) (Eventually.of_forall fun ΘN ↦ by
        refine (abs_add_le _ _).trans (add_le_add (abs_finiteStageCost_le hc_bdd μN ΘN) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μN, ΘN)) hC)
          (abs_nonneg β))
  rw [symEvalOp_apply, symEvalOp_apply,
    ← integral_sub (hint_fn v₁ C₁ hv₁_meas hv₁_bdd) (hint_fn v₂ C₂ hv₂_meas hv₂_bdd)]
  refine abs_integral_le_of_bound (symEmpPolicyKernel N γ μN) fun ΘN ↦ ?_
  have h1 : Integrable v₁ (finiteTransitionKernel Pw P0 f hf (μN, ΘN)) :=
    Integrable.of_bound hv₁_meas.aestronglyMeasurable C₁
      (Eventually.of_forall fun ν ↦ by simpa [Real.norm_eq_abs] using hv₁_bdd ν)
  have h2 : Integrable v₂ (finiteTransitionKernel Pw P0 f hf (μN, ΘN)) :=
    Integrable.of_bound hv₂_meas.aestronglyMeasurable C₂
      (Eventually.of_forall fun ν ↦ by simpa [Real.norm_eq_abs] using hv₂_bdd ν)
  have hsub : (finiteStageCost N c μN ΘN +
      β * ∫ μ₁, v₁ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN)) -
      (finiteStageCost N c μN ΘN +
      β * ∫ μ₁, v₂ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN)) =
      β * ∫ μ₁, (v₁ μ₁ - v₂ μ₁) ∂finiteTransitionKernel Pw P0 f hf (μN, ΘN) := by
    rw [integral_sub h1 h2]; ring
  rw [hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μN, ΘN)) hD) (abs_nonneg β)

/-- Iterated `k`-step trajectory expansion of `symEvalOp` along `HistoryPolicy.ofKernel
(symEmpPolicyKernel N γ)`. -/
theorem iterate_symEvalOp_eq_traj {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (β : ℝ) (k : ℕ)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} {Cv : ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ μN, |v μN| ≤ Cv) (μN : ↥(empiricalSimplex N 1 X)) :
    (symEvalOp Pw P0 f hf N c γ β)^[k] v μN =
      (∑ t ∈ Finset.range k, β ^ t * ∫ ω, finiteStageCost N c (ω t).1 (ω t).2
        ∂policyTrajMeasure (finiteTransitionKernel Pw P0 f hf)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) μN) +
      β ^ k * ∫ ω, v (ω k).1 ∂policyTrajMeasure (finiteTransitionKernel Pw P0 f hf)
        (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) μN := by
  let η := finiteTransitionKernel (N := N) Pw P0 f hf
  let γK := symEmpPolicyKernel N γ
  let π := HistoryPolicy.ofKernel γK
  let P := policyTrajMeasure η π μN
  have hk_meas : Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) :=
    measurable_uncurry_finiteStageCost_of_c hc
  induction k generalizing v Cv with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty, pow_zero,
      one_mul, zero_add]
    exact (integral_eval_zero_fst_policyTrajMeasure η π μN hv_meas).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hT_meas : Measurable (symEvalOp Pw P0 f hf N c γ β v) :=
      measurable_symEvalOp Pw P0 f hf hc γ β hv_meas
    have hT_bdd : ∀ ν, |symEvalOp Pw P0 f hf N c γ β v ν| ≤ Ck + |β| * Cv :=
      abs_symEvalOp_le Pw P0 f hf hc_bdd γ β hv_bdd
    rw [ih hT_meas hT_bdd]
    have hk_eq : ∫ ω, finiteStageCost N c (ω k).1 (ω k).2 ∂P =
        ∫ ω, ∫ ΘN, finiteStageCost N c (ω k).1 ΘN ∂(γK (ω k).1) ∂P :=
      integral_eval_ofKernel η γK μN k hk_meas fun p ↦ abs_finiteStageCost_le hc_bdd p.1 p.2
    have hker_meas : Measurable (fun p : ↥(empiricalSimplex N 1 X) ×
        ↥(empiricalSimplex N 1 (U × X)) ↦ ∫ μ₁, v μ₁ ∂η p) :=
      hv_meas.stronglyMeasurable.integral_kernel.measurable
    have hker_bdd : ∀ p, |∫ μ₁, v μ₁ ∂η p| ≤ Cv := fun p ↦
      abs_integral_le_of_bound (η p) hv_bdd
    have hker_eq : ∫ ω, ∫ μ₁, v μ₁ ∂η (ω k) ∂P =
        ∫ ω, ∫ ΘN, (∫ μ₁, v μ₁ ∂η ((ω k).1, ΘN)) ∂(γK (ω k).1) ∂P :=
      integral_eval_ofKernel η γK μN k hker_meas hker_bdd
    have hsucc := integral_succ_fst_policyTrajMeasure η π μN k hv_meas hv_bdd
    have hstep_pt : ∀ ν : ↥(empiricalSimplex N 1 X),
        symEvalOp Pw P0 f hf N c γ β v ν =
          (∫ ΘN, finiteStageCost N c ν ΘN ∂(γK ν)) +
          β * ∫ ΘN, (∫ μ₁, v μ₁ ∂η (ν, ΘN)) ∂(γK ν) := fun ν ↦ by
      have hi1 : Integrable (fun ΘN ↦ finiteStageCost N c ν ΘN) (γK ν) :=
        Integrable.of_bound ((hk_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable) Ck
          (Eventually.of_forall fun ΘN ↦ by
            simpa [Real.norm_eq_abs] using abs_finiteStageCost_le hc_bdd ν ΘN)
      have hi2 : Integrable (fun ΘN ↦ β * ∫ μ₁, v μ₁ ∂η (ν, ΘN)) (γK ν) :=
        Integrable.of_bound ((measurable_const.mul (hker_meas.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (|β| * Cv)
          (Eventually.of_forall fun ΘN ↦ by
            simpa [Real.norm_eq_abs, abs_mul] using
              mul_le_mul_of_nonneg_left (hker_bdd (ν, ΘN)) (abs_nonneg β))
      rw [symEvalOp_apply, integral_add hi1 hi2, integral_const_mul]
    have hInt1 : Integrable (fun ω ↦ ∫ ΘN, finiteStageCost N c (ω k).1 ΘN ∂(γK (ω k).1)) P :=
      Integrable.of_bound ((hk_meas.stronglyMeasurable.integral_kernel_prod_right'
        (κ := γK)).comp_measurable (measurable_fst.comp (measurable_pi_apply k))
        |>.aestronglyMeasurable) Ck (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (γK (ω k).1) fun ΘN ↦
            abs_finiteStageCost_le hc_bdd (ω k).1 ΘN)
    have hInt2 : Integrable (fun ω ↦
        β * ∫ ΘN, (∫ μ₁, v μ₁ ∂η ((ω k).1, ΘN)) ∂(γK (ω k).1)) P :=
      Integrable.of_bound ((measurable_const.mul
        ((hker_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := γK)).comp_measurable
          (measurable_fst.comp (measurable_pi_apply k))).measurable).aestronglyMeasurable)
        (|β| * Cv) (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left
            (abs_integral_le_of_bound (γK (ω k).1) fun ΘN ↦ hker_bdd ((ω k).1, ΘN))
            (abs_nonneg β))
    have hsplit : ∫ ω, symEvalOp Pw P0 f hf N c γ β v (ω k).1 ∂P =
        (∫ ω, finiteStageCost N c (ω k).1 (ω k).2 ∂P) +
        β * ∫ ω, v (ω (k + 1)).1 ∂P := by
      simp_rw [hstep_pt]
      rw [integral_add hInt1 hInt2, integral_const_mul, ← hk_eq, ← hker_eq, ← hsucc]
    rw [hsplit, Finset.sum_range_succ, pow_succ]
    ring

/-- Uniform geometric bound between `(symEvalOp ...)^[k] v` and `discountedCost ... γK`:
for `0 ≤ β < 1` and `|v| ≤ Cv`, the error is at most `β ^ k * (Cv + Ck / (1 - β))` uniformly in
`N` and `μN`. -/
theorem abs_iterate_symEvalOp_sub_discountedCost_le {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (k : ℕ)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} {Cv : ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ μN, |v μN| ≤ Cv) (μN : ↥(empiricalSimplex N 1 X)) :
    |(symEvalOp Pw P0 f hf N c γ β)^[k] v μN -
        discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) β μN| ≤
      β ^ k * (Cv + Ck / (1 - β)) := by
  let η := finiteTransitionKernel (N := N) Pw P0 f hf
  let π := HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)
  let P := policyTrajMeasure η π μN
  have h_summ : Summable fun t : ℕ ↦ β ^ t * ∫ ω, finiteStageCost N c (ω t).1 (ω t).2 ∂P :=
    summable_discountedCost η (abs_finiteStageCost_le hc_bdd) π hβ₀ hβ₁ μN
  have h_sum_split := h_summ.sum_add_tsum_nat_add k
  rw [← discountedCost_def] at h_sum_split
  rw [iterate_symEvalOp_eq_traj Pw P0 f hf hc hc_bdd γ β k hv_meas hv_bdd μN, ← h_sum_split]
  have hring : ((∑ t ∈ Finset.range k, β ^ t * ∫ ω, finiteStageCost N c (ω t).1 (ω t).2 ∂P) +
      β ^ k * ∫ ω, v (ω k).1 ∂P) -
      ((∑ t ∈ Finset.range k, β ^ t * ∫ ω, finiteStageCost N c (ω t).1 (ω t).2 ∂P) +
      ∑' m : ℕ, β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P) =
      β ^ k * ∫ ω, v (ω k).1 ∂P -
      ∑' m : ℕ, β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P := by
    ring
  rw [hring]
  have h1 : |β ^ k * ∫ ω, v (ω k).1 ∂P| ≤ β ^ k * Cv := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ k)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bound P fun ω ↦ hv_bdd (ω k).1)
      (pow_nonneg hβ₀ k)
  have h_tail_summ : Summable fun m : ℕ ↦
      β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P :=
    (summable_nat_add_iff k).2 h_summ
  have h_geo : Summable fun m : ℕ ↦ β ^ k * (Ck * β ^ m) :=
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left Ck).mul_left (β ^ k)
  have h2 : |∑' m : ℕ, β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P| ≤
      β ^ k * (Ck / (1 - β)) := by
    rw [← Real.norm_eq_abs]
    have hnorm := h_tail_summ.norm.tsum_le_tsum (fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ (m + k)), pow_add]
      have hint := abs_integral_le_of_bound P fun ω ↦
        abs_finiteStageCost_le hc_bdd (ω (m + k)).1 (ω (m + k)).2
      calc β ^ m * β ^ k * |∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P|
          ≤ β ^ m * β ^ k * Ck := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = β ^ k * (Ck * β ^ m) := by ring) h_geo
    refine (norm_tsum_le_tsum_norm h_tail_summ.norm).trans (hnorm.trans_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]
  calc |β ^ k * ∫ ω, v (ω k).1 ∂P -
          ∑' m : ℕ, β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P|
      ≤ |β ^ k * ∫ ω, v (ω k).1 ∂P| +
          |∑' m : ℕ, β ^ (m + k) * ∫ ω, finiteStageCost N c (ω (m + k)).1 (ω (m + k)).2 ∂P| :=
        abs_sub _ _
    _ ≤ β ^ k * Cv + β ^ k * (Ck / (1 - β)) := add_le_add h1 h2
    _ = β ^ k * (Cv + Ck / (1 - β)) := by ring

end SymmetricEvalOperator

/-! ### 3. Uniform Value Convergence and Proposition 3 -/

section UniformDPAndProp3

variable {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [CompactSpace U]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W] (Pw : Measure W)
  [IsProbabilityMeasure Pw] [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- Uniform convergence over all `μN ∈ P_N(X)` of finite-population optimal discounted costs
`K_β^{N,*}(μN)` to `K_β^*(μN)` as `N → ∞` for `0 ≤ β < 1`. -/
theorem tendstoUniformly_optDiscountedCost_finite [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      |optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β μN -
        optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μN.1| < ε := by
  obtain ⟨_, _, _, _⟩ := wassersteinOneInsts X U
  let Vinf := optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β
  have hVinf_cont : Continuous Vinf :=
    continuous_optDiscountedCost isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf)
      (continuous_uncurry_stageCost'' hLip)
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) hβ₀ hβ₁
  by_contra hnot
  push Not at hnot
  have hbad : ∀ k : ℕ, ∃ (n : ℕ) (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      k ≤ n ∧ ε ≤ |optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β μN - Vinf μN.1| :=
    fun k ↦ by obtain ⟨n, hn, μN, hμN⟩ := hnot k; exact ⟨n, μN, hn, hμN⟩
  let step : ℕ → Σ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) :=
    Nat.rec ⟨(hbad 0).choose, (hbad 0).choose_spec.choose⟩ fun _ prev ↦
      ⟨(hbad (prev.1 + 1)).choose, (hbad (prev.1 + 1)).choose_spec.choose⟩
  let r : ℕ → ℕ := fun k ↦ (step k).1
  let μs : ∀ k, ↥(empiricalSimplex (r k + 1) 1 X) := fun k ↦ (step k).2
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦ by
    change (step k).1 < (hbad ((step k).1 + 1)).choose
    exact (hbad ((step k).1 + 1)).choose_spec.choose_spec.1
  have h_eps : ∀ k, ε ≤ |optDiscountedCost (finiteAdmissibleActions (U := U) (r k + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r k + 1) c) β (μs k) -
      Vinf (μs k).1| := fun k ↦ by
    cases k with
    | zero => exact (hbad 0).choose_spec.choose_spec.2
    | succ k => exact (hbad ((step k).1 + 1)).choose_spec.choose_spec.2
  obtain ⟨μ, -, s, hs_mono, hμ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ ((μs k).1))
  let r' : ℕ → ℕ := r ∘ s
  have hr' : Tendsto r' atTop atTop := (hr_mono.comp hs_mono).tendsto_atTop
  let μs' : ∀ m, ↥(empiricalSimplex (r' m + 1) 1 X) := fun m ↦ μs (s m)
  have hlim_fin := tendsto_optDiscountedCost_finite_of_tendsto Pw P0 f hf hLip hβ₀ hβ₁ hr' hμ_lim
  have hlim_fin' : Tendsto (fun m ↦ optDiscountedCost (finiteAdmissibleActions (U := U) (r' m + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r' m + 1) c) β (μs' m))
      atTop (𝓝 (Vinf μ)) := hlim_fin
  have hlim_inf : Tendsto (fun m ↦ Vinf (μs' m).1) atTop (𝓝 (Vinf μ)) :=
    hVinf_cont.continuousAt.tendsto.comp hμ_lim
  have hdiff : Tendsto (fun m ↦ |optDiscountedCost (finiteAdmissibleActions (U := U) (r' m + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r' m + 1) c) β (μs' m) -
      Vinf (μs' m).1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hlim_fin'.sub hlim_inf).abs
  obtain ⟨m, hm⟩ := (hdiff.eventually (gt_mem_nhds hε)).exists
  exact (h_eps (s m)).not_gt hm

/-- Uniform one-step convergence of `symEvalOp` whenever `vN n → K_β^*` uniformly over `P_{n+1}(X)`
and `(gβ, γ)` is an optimal disintegrated selector for `K_β^*`. -/
theorem tendstoUniformly_symEvalOp [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    (vN : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) → ℝ) {Cv : ℝ}
    (hvN_meas : ∀ n, Measurable (vN n)) (hvN_bdd : ∀ n μN, |vN n μN| ≤ Cv)
    (hvN_lim : ∀ {ε : ℝ}, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ μN : ↥(empiricalSimplex (n + 1) 1 X), |vN n μN - optDiscountedCost
        (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf) (stageCost c) β
        μN.1| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      |symEvalOp Pw P0 f hf (n + 1) c γ β (vN n) μN -
        optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μN.1| < ε := by
  obtain ⟨_, _, _, _⟩ := wassersteinOneInsts X U
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  let Vinf := optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β
  let hk_cont := continuous_uncurry_stageCost'' hLip
  let Vinf_bcf : TauCeti.WassersteinSpace 1 X →ᵇ ℝ :=
    optDiscountedBCF (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf)
      (stageCost c) hk_cont (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
      isContinuousCorrespondence_infAdmissibleActions β
  have hVinf_eq : ∀ μ, Vinf μ = Vinf_bcf μ := fun μ ↦
    optDiscountedCost_eq_optDiscountedBCF isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf) hk_cont
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) hβ₀ hβ₁ μ
  have hVinf_cont : Continuous Vinf :=
    continuous_optDiscountedCost isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf) hk_cont
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) hβ₀ hβ₁
  let L : ℝ := (unifLipConst Kf Kc : ℝ)
  have hL_nonneg : 0 ≤ L := (unifLipConst Kf Kc).coe_nonneg
  have hVinf_lip : ∀ ν₁ ν₂, |Vinf ν₁ - Vinf ν₂| ≤ L * dist ν₁ ν₂ :=
    abs_optDiscountedCost_inf_sub_le_unif Pw P0 f hf hLip hβ₀ hβ₁
  let den : ℝ := 2 * L * Kf + 1
  have hden_pos : 0 < den := by
    have := hLip.Kf_nonneg; positivity
  obtain ⟨N₁, hN₁⟩ := hvN_lim (ε := ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := tendstoUniformly_integral_finiteTransitionKernel_of_continuous Pw P0 f hf
    hLip Vinf_bcf (ε := ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := tendstoUniformly_integral_dist_symEmpPolicyKernel hγ_dis
    (ε := ε / (4 * den)) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn μN ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  let η := finiteTransitionKernel (N := n + 1) Pw P0 f hf
  let γK := symEmpPolicyKernel (n + 1) γ
  let I_inf : ℝ := ∫ μ₁, Vinf μ₁ ∂infTransitionKernel Pw P0 f hf (μN.1, gβ μN.1)
  have hk_meas : Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) (n + 1) c)) :=
    measurable_uncurry_finiteStageCost_of_c (measurable_c hLip)
  have hker_meas : Measurable (fun p : ↥(empiricalSimplex (n + 1) 1 X) ×
      ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦ ∫ μ₁, vN n μ₁ ∂η p) :=
    (hvN_meas n).stronglyMeasurable.integral_kernel.measurable
  have hi1 : Integrable (fun ΘN ↦ finiteStageCost (n + 1) c μN ΘN) (γK μN) :=
    Integrable.of_bound ((hk_meas.comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable) Ck (Eventually.of_forall fun ΘN ↦ by
        simpa [Real.norm_eq_abs] using abs_finiteStageCost_le hk_c_bdd μN ΘN)
  have hi2 : Integrable (fun ΘN ↦ β * ∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) (γK μN) :=
    Integrable.of_bound ((measurable_const.mul (hker_meas.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (β * Cv)
      (Eventually.of_forall fun ΘN ↦ by
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ₀] using
          mul_le_mul_of_nonneg_left (abs_integral_le_of_bound (η (μN, ΘN)) (hvN_bdd n)) hβ₀)
  have h_split : symEvalOp Pw P0 f hf (n + 1) c γ β (vN n) μN - Vinf μN.1 =
      β * ∫ ΘN, ((∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf) ∂(γK μN) := by
    dsimp only [Vinf, I_inf]
    rw [symEvalOp_apply, integral_add hi1 hi2, integral_const_mul,
      integral_finiteStageCost_symEmpPolicyKernel_eq (continuous_c hLip) hγ_dis μN,
      hgβ_min μN.1]
    have hhi : Integrable (fun ΘN ↦ ∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) (γK μN) :=
      Integrable.of_bound ((hker_meas.comp (measurable_const.prodMk measurable_id)
        ).aestronglyMeasurable) Cv (Eventually.of_forall fun ΘN ↦ by
          simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η (μN, ΘN)) (hvN_bdd n))
    rw [integral_sub hhi (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  have h_adm : ∀ᵐ ΘN ∂(γK μN), ΘN ∈ finiteAdmissibleActions (U := U) (n + 1) μN := by
    simpa only [HistoryPolicy.ofKernel_init] using
      (isAdmissiblePolicy_iff.1 (isAdmissiblePolicy_ofKernel_symEmpPolicyKernel (U := U) (X := X)
        (N := n + 1) (γ := γ))).1 μN
  let DW : ℝ := Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 (U × X)))
  have h_diff_int : Integrable (fun ΘN ↦ (∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf) (γK μN) :=
    (Integrable.of_bound ((hker_meas.comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable) Cv (Eventually.of_forall fun ΘN ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η (μN, ΘN)) (hvN_bdd n))).sub
      (integrable_const _)
  have hdist_cont : Continuous (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
      dist ΘN.1 (gβ μN.1)) := continuous_subtype_val.dist continuous_const
  have h_dist_int : Integrable (fun ΘN ↦ dist ΘN.1 (gβ μN.1)) (γK μN) :=
    Integrable.of_bound hdist_cont.measurable.aestronglyMeasurable DW
      (Eventually.of_forall fun ΘN ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded
          (Set.mem_univ ΘN.1) (Set.mem_univ (gβ μN.1)))
  have h_rhs_int : Integrable (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
      ε / 2 + (2 * L * Kf) * dist ΘN.1 (gβ μN.1)) (γK μN) :=
    (integrable_const _).add (h_dist_int.const_mul _)
  have h_ae_bound : ∀ᵐ ΘN ∂(γK μN),
      |(∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf| ≤ ε / 2 + (2 * L * Kf) * dist ΘN.1 (gβ μN.1) := by
    filter_upwards [h_adm] with ΘN hΘN
    have hsnd : sndMarginal ΘN.1 = μN.1 := mem_finiteAdmissibleActions_iff.1 hΘN
    have hμN_eq : μN = ⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩ :=
      Subtype.ext hsnd.symm
    have ht1 : |∫ μ₁, vN n μ₁ ∂η (μN, ΘN) - ∫ μ₁, Vinf μ₁.1 ∂η (μN, ΘN)| ≤ ε / 4 := by
      have : BorelSpace ↥(empiricalSimplex (n + 1) 1 X) := empBorelTwo (n + 1)
      have hv_int : Integrable (vN n) (η (μN, ΘN)) :=
        Integrable.of_bound (hvN_meas n).aestronglyMeasurable Cv
          (Eventually.of_forall fun ν ↦ by simpa [Real.norm_eq_abs] using hvN_bdd n ν)
      have hVi_int : Integrable (fun ν : ↥(empiricalSimplex (n + 1) 1 X) ↦ Vinf ν.1)
          (η (μN, ΘN)) :=
        Integrable.of_bound (hVinf_cont.comp continuous_subtype_val).measurable.aestronglyMeasurable
          ‖Vinf_bcf‖ (Eventually.of_forall fun ν ↦ by
            rw [hVinf_eq]; exact Vinf_bcf.norm_coe_le_norm ν.1)
      rw [← integral_sub hv_int hVi_int]
      exact abs_integral_le_of_bound (η (μN, ΘN)) fun ν ↦ (hN₁ n hn1 ν).le
    have ht2 : |∫ μ₁, Vinf μ₁.1 ∂η (μN, ΘN) -
        ∫ μ₁, Vinf μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal ΘN.1, ΘN.1)| ≤ ε / 4 := by
      simpa only [← hμN_eq, ← hVinf_eq] using (hN₂ n hn2 ΘN).le
    have ht3 : |∫ μ₁, Vinf μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal ΘN.1, ΘN.1) -
        I_inf| ≤ (2 * L * Kf) * dist ΘN.1 (gβ μN.1) := by
      rw [hsnd]
      refine (abs_integral_infTransitionKernel_sub_le Pw P0 hf hLip hL_nonneg hVinf_lip
        (μN.1, ΘN.1) (μN.1, gβ μN.1)).trans_eq ?_
      simp only [dist_self, add_zero]
      ring
    exact (tri_four _ (∫ μ₁, Vinf μ₁.1 ∂η (μN, ΘN))
      (∫ μ₁, Vinf μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal ΘN.1, ΘN.1)) _).trans
      (by linarith)
  have h_int_bound : |∫ ΘN, ((∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf) ∂(γK μN)| ≤
      ε / 2 + (2 * L * Kf) * ∫ ΘN, dist ΘN.1 (gβ μN.1) ∂(γK μN) := by
    calc |∫ ΘN, ((∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf) ∂(γK μN)|
        ≤ ∫ ΘN, |(∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf| ∂(γK μN) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ΘN, (ε / 2 + (2 * L * Kf) * dist ΘN.1 (gβ μN.1)) ∂(γK μN) :=
          integral_mono_ae h_diff_int.abs h_rhs_int h_ae_bound
      _ = ε / 2 + (2 * L * Kf) * ∫ ΘN, dist ΘN.1 (gβ μN.1) ∂(γK μN) := by
          rw [integral_add (integrable_const _) (h_dist_int.const_mul _), integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have h_d_lt := hN₃ n hn3 μN
  have h_coeff_nonneg : 0 ≤ 2 * L * Kf := by
    have := hLip.Kf_nonneg; positivity
  have h_prod_le : (2 * L * Kf) * ∫ ΘN, dist ΘN.1 (gβ μN.1) ∂(γK μN) ≤ ε / 4 := by
    calc (2 * L * Kf) * ∫ ΘN, dist ΘN.1 (gβ μN.1) ∂(γK μN)
        ≤ (2 * L * Kf) * (ε / (4 * den)) := mul_le_mul_of_nonneg_left h_d_lt.le h_coeff_nonneg
      _ = (2 * L * Kf / den) * (ε / 4) := by field_simp [hden_pos.ne']
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right ((div_le_one hden_pos).2 (by linarith))
          (by positivity)
      _ = ε / 4 := one_mul _
  rw [h_split, abs_mul, abs_of_nonneg hβ₀]
  calc β * |∫ ΘN, ((∫ μ₁, vN n μ₁ ∂η (μN, ΘN)) - I_inf) ∂(γK μN)|
      ≤ 1 * (ε / 2 + (2 * L * Kf) * ∫ ΘN, dist ΘN.1 (gβ μN.1) ∂(γK μN)) :=
        mul_le_mul hβ₁.le h_int_bound (abs_nonneg _) zero_le_one
    _ ≤ ε / 2 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Uniform convergence over `P_N(X)` of the `k`-step iterated symmetric operator
`(symEvalOp ...)^[k] (K_β^{N,*})` to `K_β^*` as `N → ∞` for every fixed `k : ℕ`. -/
theorem tendstoUniformly_iterate_symEvalOp [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      |(symEvalOp Pw P0 f hf (n + 1) c γ β)^[k]
          (optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
            (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β) μN -
        optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μN.1| < ε := by
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  let Vfin : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) → ℝ := fun n ↦
    optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β
  have hVfin_meas : ∀ n, Measurable (Vfin n) := fun n ↦
    measurable_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁
  have hVfin_bdd : ∀ n μN, |Vfin n μN| ≤ Ck / (1 - β) := fun n μN ↦
    abs_optDiscountedCost_finite_le_div Pw P0 f hf hLip hk_c_bdd hβ₀ hβ₁ μN
  induction k generalizing ε with
  | zero =>
    simpa only [Function.iterate_zero, id_eq] using
      tendstoUniformly_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁ hε
  | succ k ih =>
    have hvN_meas : ∀ m n, Measurable ((symEvalOp Pw P0 f hf (n + 1) c γ β)^[m] (Vfin n)) := by
      intro m n
      induction m with
      | zero => exact hVfin_meas n
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        exact measurable_symEvalOp Pw P0 f hf (measurable_c hLip) γ β ihj
    have hvN_bdd : ∀ m n μN,
        |(symEvalOp Pw P0 f hf (n + 1) c γ β)^[m] (Vfin n) μN| ≤ Ck / (1 - β) := by
      intro m n
      induction m with
      | zero => exact hVfin_bdd n
      | succ j ihj =>
        intro μN
        rw [Function.iterate_succ_apply']
        exact abs_symEvalOp_le_div Pw P0 f hf hk_c_bdd γ hβ₀ hβ₁ ihj μN
    simpa only [Function.iterate_succ_apply'] using
      tendstoUniformly_symEvalOp Pw P0 f hf hLip hβ₀ hβ₁ γ hγ_dis hgβ_min
        (fun n ↦ (symEvalOp Pw P0 f hf (n + 1) c γ β)^[k] (Vfin n))
        (hvN_meas k) (hvN_bdd k) (fun {δ} hδ ↦ ih hδ) hε

/-- Uniform near-optimality of `symEmpPolicyKernel` relative to `K_β^*` under `LipschitzRegularity`
for `0 ≤ β < 1`. -/
theorem tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt_inf [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      |discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) β μN -
        optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μN.1| < ε := by
  obtain ⟨Ck, hCk₀, hk_c_bdd⟩ := exists_abs_c_le hLip
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hbound_nonneg : 0 ≤ 2 * (Ck / (1 - β)) := by positivity
  have hpow : Tendsto (fun k : ℕ ↦ β ^ k * (2 * (Ck / (1 - β)))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (2 * (Ck / (1 - β)))
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  have hk_lt : β ^ k * (Ck / (1 - β) + Ck / (1 - β)) < ε / 2 := by
    have heq : β ^ k * (Ck / (1 - β) + Ck / (1 - β)) = β ^ k * (2 * (Ck / (1 - β))) := by ring
    rw [heq]
    have hnn : 0 ≤ β ^ k * (2 * (Ck / (1 - β))) := mul_nonneg (pow_nonneg hβ₀ k) hbound_nonneg
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hk
  obtain ⟨N₀, hN₀⟩ := tendstoUniformly_iterate_symEvalOp Pw P0 f hf hLip hβ₀ hβ₁ γ hγ_dis hgβ_min
    k (ε := ε / 2) (by positivity)
  refine ⟨N₀, fun n hn μN ↦ ?_⟩
  let Vfin : ↥(empiricalSimplex (n + 1) 1 X) → ℝ :=
    optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β
  have hV_meas : Measurable Vfin := measurable_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁
  have hV_bdd : ∀ ν, |Vfin ν| ≤ Ck / (1 - β) := fun ν ↦
    abs_optDiscountedCost_finite_le_div Pw P0 f hf hLip hk_c_bdd hβ₀ hβ₁ ν
  have h_err := abs_iterate_symEvalOp_sub_discountedCost_le Pw P0 f hf (measurable_c hLip)
    hk_c_bdd γ hβ₀ hβ₁ k hV_meas hV_bdd μN
  have h_mid := hN₀ n hn μN
  rw [abs_sub_comm] at h_err
  exact (abs_sub_le _ ((symEvalOp Pw P0 f hf (n + 1) c γ β)^[k] Vfin μN) _).trans_lt (by
    linarith)

/-- Uniform near-optimality of `symEmpPolicyKernel` relative to `K_β^{N,*}` for `0 ≤ β < 1`. -/
theorem tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      |discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) β μN -
        optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β μN| < ε := by
  obtain ⟨N₁, hN₁⟩ := tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt_inf Pw P0 f hf hLip
    hβ₀ hβ₁ γ hγ_dis hgβ_min (ε := ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := tendstoUniformly_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁
    (ε := ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn μN ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn) μN
  have h2 := hN₂ n ((le_max_right _ _).trans hn) μN
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ (optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β μN.1) _).trans_lt (by linarith)

/-- **Section 4.3 Proposition 3 (`\label{sym_pol_disc}`, Part 1)**: for any `μs n → μ` in `W₁`,
`K_β^{n+1}(μs n, symEmpPolicyKernel (n + 1) γ) → K_β^*(μ)`. -/
theorem tendsto_discountedCost_symEmpPolicyKernel [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ discountedCost (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost (n + 1) c) (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) β
        (μs n))
      atTop (𝓝 (optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)) := by
  obtain ⟨_, _, _, _⟩ := wassersteinOneInsts X U
  have hV_cont : Continuous (optDiscountedCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) β) :=
    continuous_optDiscountedCost isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf)
      (continuous_uncurry_stageCost'' hLip)
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) hβ₀ hβ₁
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt_inf Pw P0 f hf hLip
    hβ₀ hβ₁ γ hγ_dis hgβ_min (ε := ε / 2) (by positivity)
  have hcont_lim : Tendsto (fun n ↦ optDiscountedCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) β (μs n).1) atTop
      (𝓝 (optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)) :=
    hV_cont.continuousAt.tendsto.comp hμs
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hcont_lim (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hN₁ n ((le_max_left _ _).trans hn) (μs n)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h2
  exact (abs_sub_le _ (optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β (μs n).1) _).trans_lt (by linarith)

/-- **Section 4.3 Proposition 3 (`\label{sym_pol_disc}`, Part 2)**: for any sequence
`μs n ∈ P_{n+1}(X)`, `K_β^{n+1}(μs n, symEmpPolicyKernel (n + 1) γ) - K_β^{n+1,*}(μs n) → 0`. -/
theorem tendsto_discountedCost_symEmpPolicyKernel_sub_opt [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    (μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)) :
    Tendsto (fun n ↦
        discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) β (μs n) -
        optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β (μs n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := tendstoUniformly_discountedCost_symEmpPolicyKernel_sub_opt Pw P0 f hf hLip
    hβ₀ hβ₁ γ hγ_dis hgβ_min hε
  exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq] using hN₀ n hn (μs n)⟩

/-- **Section 4.3 Proposition 3 (`\label{sym_pol_disc}`, team Part 1)**: agent-level discounted
cost under `symTeamKernel` converges to `K_β^*(μ)` whenever `empStateMap (n + 1) (x₀ n) → μ`. -/
theorem tendsto_discountedCost_symTeamKernel [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    {x₀ : ∀ n : ℕ, Fin (n + 1) → X} {μ : TauCeti.WassersteinSpace 1 X}
    (hx₀ : Tendsto (fun n ↦ (empStateMap (n + 1) (x₀ n) : TauCeti.WassersteinSpace 1 X))
      atTop (𝓝 μ)) :
    Tendsto (fun n ↦ discountedCost (vectorKernel Pw P0 f hf) (teamStageCost (n + 1) c)
        (HistoryPolicy.ofKernel (symTeamKernel (n + 1) γ)) β (x₀ n))
      atTop (𝓝 (optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)) := by
  have hc_meas := measurable_c hLip
  refine (tendsto_discountedCost_symEmpPolicyKernel Pw P0 f hf hLip hβ₀ hβ₁ γ hγ_dis hgβ_min
    hx₀).congr fun n ↦ ?_
  exact (discountedCost_symTeamKernel Pw P0 f hf hc_meas γ β (x₀ n)).symm

/-- **Section 4.3 Proposition 3 (`\label{sym_pol_disc}`, team Part 2)**: agent-level discounted
suboptimality gap under `symTeamKernel` vanishes as `n → ∞` for any initial configurations. -/
theorem tendsto_discountedCost_symTeamKernel_sub_opt [Nonempty X] [Nonempty U]
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (hgβ_min : ∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      stageCost c μ (gβ μ) +
        β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
          ∂infTransitionKernel Pw P0 f hf (μ, gβ μ))
    (x₀ : ∀ n : ℕ, Fin (n + 1) → X) :
    Tendsto (fun n ↦
        discountedCost (vectorKernel Pw P0 f hf) (teamStageCost (n + 1) c)
          (HistoryPolicy.ofKernel (symTeamKernel (n + 1) γ)) β (x₀ n) -
        optDiscountedCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf) (teamStageCost (n + 1) c)
          β (x₀ n))
      atTop (𝓝 0) := by
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  have hc_meas := measurable_c hLip
  refine (tendsto_discountedCost_symEmpPolicyKernel_sub_opt Pw P0 f hf hLip hβ₀ hβ₁ γ hγ_dis
    hgβ_min (fun n ↦ empStateMap (n + 1) (x₀ n))).congr fun n ↦ ?_
  rw [discountedCost_symTeamKernel Pw P0 f hf hc_meas γ β (x₀ n),
    optDiscountedCost_team_eq_finite Pw P0 f hf hc_meas hk_c_bdd hβ₀ hβ₁ (x₀ n)]

end UniformDPAndProp3

end Papers.arxiv_2309_11744
