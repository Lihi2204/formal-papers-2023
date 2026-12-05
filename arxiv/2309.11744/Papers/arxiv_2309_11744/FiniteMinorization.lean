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

public import Papers.arxiv_2309_11744.ModelRegularity
public import Papers.arxiv_2309_11744.MDPVerification
public import PaperLib.Probability.Control.SpanContraction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Finite-Population ACOE Verification, Minorization, Relative Value Iteration, and Ergodicity

Formalization of Sections 2.1–2.2 and Remark 3 (Section 3.1) of Bayraktar and Kara
(`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`):

- **Section 2.1**: finite-population Borel and lower semianalytic ACOE
  verification (`finite_optAverageCost_eq_of_acoe*`, `finite_averageCost_ofMarkov_*`,
  `finite_eq_of_acoe*`, `finite_acoe_add_const`).
- **Section 2.2**: product minorization of `vectorKernel` and
  `finiteTransitionKernel` with weight `finiteMinorizationConstant P0 π B N` and measure
  `finiteMinorizationMeasure π N`.
- **Section 2.2**: lower semianalyticity preservation
  (`isLowerSemianalytic_stateActionBellmanOp_finite`,
  `isLowerSemianalytic_iterate_relBellmanOp_finite`), sharp geometric convergence and ACOE
  existence (`exists_finite_acoe_of_minorization_isLowerSemianalytic`, `_of_measurable`), Borel
  iterates corollary (`exists_finite_acoe_borel_of_iterates_measurable`), and an `N = 1`
  Borel-failure counterexample on `ℝ` via `baireEmbed`
  (`exists_analyticSet_not_measurableSet_real`,
  `exists_finite_relBellmanOp_not_measurable_of_minorization`).
- **Sections 2.2 & 3.1**:
  `tendsto_one_sub_finiteMinorizationConstant_of_lt_one`,
  `one_sub_finiteMinorizationConstant_eq_of_reset`, `tvDist_le_two_mul_one_sub_of_smul_le`,
  `tvDist_comp_le_one_sub_mul_of_minorized`, `exists_unique_invariant_of_doeblin`,
  `teamStateKernel` (`_minorized`, `_tvDist_contraction`, `_geometric_ergodicity`),
  `tvDist_infTransitionKernel_eq_two_of_const_flow`,
  `tvDist_infTransitionKernel_eq_two_of_no_common_noise`, and
  `tvDist_infTransitionKernel_le_of_commonNoise_reset`.

## Formalization Notes

1. Section 2.2 Theorem 2 claims Borel preservation under Assumption 1 alone;
   infimal projection only preserves lower semianalyticity on non-compact Polish spaces (see
   `exists_finite_relBellmanOp_not_measurable_of_minorization` and the sharp LSA theorem).
2. Section 2.2 Eq. prints `t + 1` instead of `t` on the RHS;
   `teamStateKernel_tvDist_contraction` and `teamStateKernel_geometric_ergodicity` prove the
   valid one-step contraction and `≤ 2 * α ^ t` bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-- Any nonempty Polish metric Borel space induces a nonempty $N$-point empirical simplex. -/
theorem nonempty_empiricalSimplex_of_nonempty (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [Nonempty Y] :
    Nonempty ↥(empiricalSimplex N 1 Y) :=
  ⟨⟨empiricalMeasureToWassersteinSpace 1 (fun _ ↦ Classical.arbitrary Y),
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩⟩

/-- General Borel measurability of `finiteStageCost N c` whenever `c` is jointly Borel
measurable. -/
@[fun_prop]
theorem measurable_finiteStageCost_of_measurable (N : ℕ) [NeZero N] {X U : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have heq : Function.uncurry (finiteStageCost (U := U) (X := X) N c) =
      fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, c (empiricalRep N p.2 i).2 (empiricalRep N p.2 i).1 p.1.1 := by
    funext ⟨μ, Θ⟩
    rw [Function.uncurry_apply_pair, finiteStageCost_apply,
      ← empiricalMeasureToWassersteinSpace_empiricalRep N Θ]
    exact stageCost_empiricalMeasure c μ.1 (fun i ↦ (empiricalRep N Θ i).1)
      (fun i ↦ (empiricalRep N Θ i).2)
  rw [heq]
  have hrep : Measurable (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      empiricalRep N p.2) :=
    (measurable_empiricalRep (Y := U × X) N).comp measurable_snd
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hi := (measurable_pi_apply i).comp hrep
  exact hc_meas.comp ((measurable_snd.comp hi).prodMk
    ((measurable_fst.comp hi).prodMk (measurable_subtype_coe.comp measurable_fst)))

private lemma empBorel (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma empSuslin (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : IsSuslinSpace ↥(empiricalSimplex N 1 Y) :=
  have : PolishSpace ↥(empiricalSimplex N 1 Y) := polishSpace_empiricalSimplex_one N
  IsSuslinSpace.of_polishSpace _

/-! ### 1. Section 2.1: Finite-Population ACOE Verification -/

section FiniteVerification

variable {N : ℕ} [NeZero N] {X U W W₀ : Type*}
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
  [MeasurableSpace W] [MeasurableSpace W₀]
  (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}

omit [PolishSpace U] in
private lemma finiteAdmissibleActions_nonempty (μ : ↥(empiricalSimplex N 1 X)) :
    (finiteAdmissibleActions (U := U) N μ).Nonempty :=
  ⟨finiteConstActionLift N (Classical.arbitrary U) μ,
    finiteConstActionLift_mem_finiteAdmissibleActions N _ μ⟩

omit [PolishSpace X] in
private lemma nonempty_state_of_empirical (μ : ↥(empiricalSimplex N 1 X)) : Nonempty X := by
  obtain ⟨x, _⟩ := mem_empiricalSimplex_iff.1 μ.2; exact ⟨x 0⟩

/-- **Theorem 1 Part (i) (lower semianalytic case)**: ACOE verification for
the finite-population MFC MDP with bounded lower semianalytic `h`. -/
theorem finite_optAverageCost_eq_of_acoe_of_isLowerSemianalytic
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar : ℝ} {h : ↥(empiricalSimplex N 1 X) → ℝ} {Ch : ℝ}
    (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ μ, |h μ| ≤ Ch)
    (hacoe : ∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    (μ : ↥(empiricalSimplex N 1 X)) :
    optAverageCost (finiteAdmissibleActions (U := U) N) (finiteTransitionKernel Pw P0 f hf)
      (finiteStageCost N c) μ = jstar := by
  have : Nonempty X := nonempty_state_of_empirical μ
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorel N
  have : IsSuslinSpace ↥(empiricalSimplex N 1 X) := empSuslin N
  have : IsSuslinSpace ↥(empiricalSimplex N 1 (U × X)) := empSuslin N
  have : Nonempty ↥(empiricalSimplex N 1 (U × X)) := nonempty_empiricalSimplex_of_nonempty N
  exact optAverageCost_eq_of_acoe_of_isLowerSemianalytic finiteAdmissibleActions_nonempty
    (measurableSet_graph_finiteAdmissibleActions N)
    (finiteConstActionLift N (Classical.arbitrary U))
    (measurable_finiteConstActionLift N _) (finiteConstActionLift_mem_finiteAdmissibleActions N _)
    (finiteTransitionKernel Pw P0 f hf) (measurable_finiteStageCost_of_measurable N hc_meas)
    (fun μ Θ ↦ abs_finiteStageCost_le hc_bdd μ Θ) hh_lsa hh_bdd hacoe μ

/-- **Theorem 1 Part (ii) (lower semianalytic case)**: optimality of any
Borel measurable selector attaining the finite-population ACOE pointwise. -/
theorem finite_averageCost_ofMarkov_eq_optAverageCost_of_acoe_of_isLowerSemianalytic
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar : ℝ} {h : ↥(empiricalSimplex N 1 X) → ℝ} {Ch : ℝ}
    (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ μ, |h μ| ≤ Ch)
    (hacoe : ∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    {gstar : ↥(empiricalSimplex N 1 X) → ↥(empiricalSimplex N 1 (U × X))}
    (hgstar : Measurable gstar) (hgstar_mem : ∀ μ, gstar μ ∈ finiteAdmissibleActions N μ)
    (hgstar_min : ∀ μ, jstar + h μ = finiteStageCost N c μ (gstar μ) +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, gstar μ))
    (μ : ↥(empiricalSimplex N 1 X)) :
    averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ =
      optAverageCost (finiteAdmissibleActions (U := U) N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) μ ∧
    averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ = jstar := by
  have : Nonempty X := nonempty_state_of_empirical μ
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorel N
  have : IsSuslinSpace ↥(empiricalSimplex N 1 X) := empSuslin N
  have : IsSuslinSpace ↥(empiricalSimplex N 1 (U × X)) := empSuslin N
  have : Nonempty ↥(empiricalSimplex N 1 (U × X)) := nonempty_empiricalSimplex_of_nonempty N
  exact averageCost_ofMarkov_eq_optAverageCost_of_acoe_of_isLowerSemianalytic
    finiteAdmissibleActions_nonempty (measurableSet_graph_finiteAdmissibleActions N)
    (finiteTransitionKernel Pw P0 f hf) (measurable_finiteStageCost_of_measurable N hc_meas)
    (fun μ Θ ↦ abs_finiteStageCost_le hc_bdd μ Θ) hh_lsa hh_bdd hacoe hgstar hgstar_mem
    hgstar_min μ

/-- **Theorem 1 Part (i) (Borel case)**: if `(jstar, h)` solves the
finite-population ACOE with bounded Borel measurable `h`, then `jstar` equals the optimal
average cost from every empirical state `μ`. -/
theorem finite_optAverageCost_eq_of_acoe
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar : ℝ} {h : ↥(empiricalSimplex N 1 X) → ℝ} {Ch : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ μ, |h μ| ≤ Ch)
    (hacoe : ∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    (μ : ↥(empiricalSimplex N 1 X)) :
    optAverageCost (finiteAdmissibleActions (U := U) N) (finiteTransitionKernel Pw P0 f hf)
      (finiteStageCost N c) μ = jstar :=
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  finite_optAverageCost_eq_of_acoe_of_isLowerSemianalytic Pw P0 f hf hc_meas hc_bdd
    hh_meas.isLowerSemianalytic hh_bdd hacoe μ

/-- **Theorem 1 Part (ii) (Borel case)**: any Borel measurable selector
`gstar` attaining the finite-population ACOE pointwise induces an optimal stationary deterministic
Markov policy. -/
theorem finite_averageCost_ofMarkov_eq_optAverageCost_of_acoe
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar : ℝ} {h : ↥(empiricalSimplex N 1 X) → ℝ} {Ch : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ μ, |h μ| ≤ Ch)
    (hacoe : ∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    {gstar : ↥(empiricalSimplex N 1 X) → ↥(empiricalSimplex N 1 (U × X))}
    (hgstar : Measurable gstar) (hgstar_mem : ∀ μ, gstar μ ∈ finiteAdmissibleActions N μ)
    (hgstar_min : ∀ μ, jstar + h μ = finiteStageCost N c μ (gstar μ) +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, gstar μ))
    (μ : ↥(empiricalSimplex N 1 X)) :
    averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ =
      optAverageCost (finiteAdmissibleActions (U := U) N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) μ ∧
    averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ = jstar :=
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  finite_averageCost_ofMarkov_eq_optAverageCost_of_acoe_of_isLowerSemianalytic Pw P0 f hf
    hc_meas hc_bdd hh_meas.isLowerSemianalytic hh_bdd hacoe hgstar hgstar_mem hgstar_min μ

/-- Uniqueness of the finite-population ACOE constant `jstar` for Borel solutions. -/
theorem finite_eq_of_acoe [Nonempty X]
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar₁ jstar₂ : ℝ} {h₁ h₂ : ↥(empiricalSimplex N 1 X) → ℝ} {Ch₁ Ch₂ : ℝ}
    (hh₁_meas : Measurable h₁) (hh₁_bdd : ∀ μ, |h₁ μ| ≤ Ch₁)
    (hacoe₁ : ∀ μ, jstar₁ + h₁ μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h₁ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    (hh₂_meas : Measurable h₂) (hh₂_bdd : ∀ μ, |h₂ μ| ≤ Ch₂)
    (hacoe₂ : ∀ μ, jstar₂ + h₂ μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h₂ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ)) :
    jstar₁ = jstar₂ :=
  let ⟨μ₀⟩ := nonempty_empiricalSimplex_of_nonempty N (Y := X)
  (finite_optAverageCost_eq_of_acoe Pw P0 f hf hc_meas hc_bdd hh₁_meas hh₁_bdd
    hacoe₁ μ₀).symm.trans
    (finite_optAverageCost_eq_of_acoe Pw P0 f hf hc_meas hc_bdd hh₂_meas hh₂_bdd hacoe₂ μ₀)

/-- Uniqueness of the finite-population ACOE constant `jstar` for lower semianalytic solutions. -/
theorem finite_eq_of_acoe_of_isLowerSemianalytic [Nonempty X]
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar₁ jstar₂ : ℝ} {h₁ h₂ : ↥(empiricalSimplex N 1 X) → ℝ} {Ch₁ Ch₂ : ℝ}
    (hh₁_lsa : IsLowerSemianalytic h₁) (hh₁_bdd : ∀ μ, |h₁ μ| ≤ Ch₁)
    (hacoe₁ : ∀ μ, jstar₁ + h₁ μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h₁ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    (hh₂_lsa : IsLowerSemianalytic h₂) (hh₂_bdd : ∀ μ, |h₂ μ| ≤ Ch₂)
    (hacoe₂ : ∀ μ, jstar₂ + h₂ μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h₂ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ)) :
    jstar₁ = jstar₂ :=
  let ⟨μ₀⟩ := nonempty_empiricalSimplex_of_nonempty N (Y := X)
  (finite_optAverageCost_eq_of_acoe_of_isLowerSemianalytic Pw P0 f hf hc_meas hc_bdd hh₁_lsa
    hh₁_bdd hacoe₁ μ₀).symm.trans
    (finite_optAverageCost_eq_of_acoe_of_isLowerSemianalytic Pw P0 f hf hc_meas hc_bdd hh₂_lsa
      hh₂_bdd hacoe₂ μ₀)

private lemma sInf_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (M : ℝ) :
    sInf ((fun r : ℝ ↦ r + M) '' S) = sInf S + M := by
  have hbdd' : BddBelow ((fun r : ℝ ↦ r + M) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m + M, by rintro _ ⟨r, hr, rfl⟩; exact add_le_add (hm hr) le_rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    exact le_csInf hne fun r hr ↦ sub_le_iff_le_add.2 (csInf_le hbdd' (Set.mem_image_of_mem _ hr))
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩; exact add_le_add (csInf_le hbdd hr) le_rfl

/-- **Remark (Section 2.1, L413–415)**: adding a constant `M` to a bounded integrable ACOE
solution `(jstar, h)` yields another ACOE solution `(jstar, fun μ ↦ h μ + M)` with the same
constant `jstar`. -/
theorem finite_acoe_add_const
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {jstar : ℝ} {h : ↥(empiricalSimplex N 1 X) → ℝ} {Ch : ℝ}
    (hh_int : ∀ μ Θ, Integrable h (finiteTransitionKernel Pw P0 f hf (μ, Θ)))
    (hh_bdd : ∀ μ, |h μ| ≤ Ch)
    (hacoe : ∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ))
    (M : ℝ) (μ : ↥(empiricalSimplex N 1 X)) :
    jstar + (h μ + M) = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, (h μ₁ + M) ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
        finiteAdmissibleActions N μ) := by
  have hterm : ∀ Θ, finiteStageCost N c μ Θ +
        ∫ μ₁, (h μ₁ + M) ∂finiteTransitionKernel Pw P0 f hf (μ, Θ) =
      (finiteStageCost N c μ Θ +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) + M := fun Θ ↦ by
    rw [integral_add (hh_int μ Θ) (integrable_const M), integral_const, probReal_univ,
      smul_eq_mul, one_mul]; ring
  have himg : (fun Θ ↦ finiteStageCost N c μ Θ +
        ∫ μ₁, (h μ₁ + M) ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
      finiteAdmissibleActions N μ =
      (fun r ↦ r + M) '' ((fun Θ ↦ finiteStageCost N c μ Θ +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
          finiteAdmissibleActions N μ) := by simp_rw [hterm, Set.image_image]
  have hbdd : BddBelow ((fun Θ ↦ finiteStageCost N c μ Θ +
      ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
        finiteAdmissibleActions N μ) := ⟨-Ck - Ch, by
    rintro _ ⟨Θ, _, rfl⟩
    linarith [(abs_le.1 (abs_finiteStageCost_le hc_bdd μ Θ)).1,
      (abs_le.1 (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μ, Θ)) hh_bdd)).1]⟩
  rw [himg, sInf_image_add_const ((finiteAdmissibleActions_nonempty μ).image _) hbdd M, ← hacoe μ]
  ring

end FiniteVerification

/-! ### 2. Product and Finite-Population Minorization -/

section Minorization

/-- Finite-population Doeblin minorization constant $\alpha_N = P_0(B)\,\pi(\mathbb{X})^N$. -/
def finiteMinorizationConstant {W₀ X : Type*} [MeasurableSpace W₀] [MeasurableSpace X]
    (P0 : Measure W₀) (π : Measure X) (B : Set W₀) (N : ℕ) : ℝ :=
  P0.real B * (π.real Set.univ) ^ N

/-- Definitional formula for `finiteMinorizationConstant`. -/
theorem finiteMinorizationConstant_def {W₀ X : Type*} [MeasurableSpace W₀] [MeasurableSpace X]
    (P0 : Measure W₀) (π : Measure X) (B : Set W₀) (N : ℕ) :
    finiteMinorizationConstant P0 π B N = P0.real B * (π.real Set.univ) ^ N := by rfl

/-- Evaluation formula for `finiteMinorizationConstant`. -/
@[simp, grind =]
theorem finiteMinorizationConstant_apply {W₀ X : Type*} [MeasurableSpace W₀] [MeasurableSpace X]
    (P0 : Measure W₀) (π : Measure X) (B : Set W₀) (N : ℕ) :
    finiteMinorizationConstant P0 π B N = P0.real B * (π.real Set.univ) ^ N := by rfl

/-- Under `MinorizationAssumption`, `finiteMinorizationConstant` is strictly positive and at most
`1`. -/
theorem finiteMinorizationConstant_pos {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace W] [MeasurableSpace W₀]
    {Pw : Measure W} [IsProbabilityMeasure Pw] {P0 : Measure W₀} [IsProbabilityMeasure P0]
    [Nonempty U] {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B) (N : ℕ) :
    0 < finiteMinorizationConstant P0 π B N ∧ finiteMinorizationConstant P0 π B N ≤ 1 := by
  have : IsFiniteMeasure π := hMin.isFiniteMeasure
  have hP0_pos : 0 < P0.real B := ENNReal.toReal_pos hMin.P0_B_pos.ne' (measure_ne_top P0 B)
  have hP0_le : P0.real B ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : P0 B ≤ 1)
  have hpi_pos : 0 < π.real Set.univ :=
    ENNReal.toReal_pos hMin.pi_pos.ne' (measure_ne_top π Set.univ)
  have hpi_le : π.real Set.univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hMin.pi_univ_le_one
  refine ⟨mul_pos hP0_pos (pow_pos hpi_pos N), ?_⟩
  rw [finiteMinorizationConstant_apply]
  exact (mul_le_of_le_one_right hP0_pos.le (pow_le_one₀ hpi_pos.le hpi_le)).trans hP0_le

/-- Normalized empirical-simplex minorization probability measure pushing forward
$\pi_0^{\otimes N}$ (with $\pi_0 = \pi(\mathbb{X})^{-1}\pi$) along the empirical-measure map. -/
def finiteMinorizationMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (π : Measure X) (N : ℕ) [NeZero N] : Measure ↥(empiricalSimplex N 1 X) :=
  (Measure.pi fun _ : Fin N ↦ (π Set.univ)⁻¹ • π).map fun x' : Fin N → X ↦
    (⟨empiricalMeasureToWassersteinSpace 1 x',
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩ :
      ↥(empiricalSimplex N 1 X))

/-- Definitional formula for `finiteMinorizationMeasure`. -/
theorem finiteMinorizationMeasure_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (π : Measure X) (N : ℕ) [NeZero N] :
    finiteMinorizationMeasure π N =
      (Measure.pi fun _ : Fin N ↦ (π Set.univ)⁻¹ • π).map fun x' : Fin N → X ↦
        (⟨empiricalMeasureToWassersteinSpace 1 x',
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩ :
          ↥(empiricalSimplex N 1 X)) := by rfl

private lemma isProbabilityMeasure_inv_smul_pi {X U W W₀ : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W] [MeasurableSpace W₀]
    {Pw : Measure W} [IsProbabilityMeasure Pw] {P0 : Measure W₀} [Nonempty U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X} {π : Measure X} {B : Set W₀}
    (hMin : MinorizationAssumption Pw P0 f π B) :
    IsProbabilityMeasure ((π Set.univ)⁻¹ • π) :=
  have : IsFiniteMeasure π := hMin.isFiniteMeasure
  ⟨by rw [_root_.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hMin.pi_pos.ne' (measure_ne_top π _)]⟩

/-- `finiteMinorizationMeasure π N` is a probability measure under `MinorizationAssumption`. -/
theorem isProbabilityMeasure_finiteMinorizationMeasure {X U W W₀ : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W] [MeasurableSpace W₀]
    {Pw : Measure W} [IsProbabilityMeasure Pw] {P0 : Measure W₀} [Nonempty U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X} {π : Measure X} {B : Set W₀}
    (hMin : MinorizationAssumption Pw P0 f π B) (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (finiteMinorizationMeasure π N) := by
  have : IsProbabilityMeasure ((π Set.univ)⁻¹ • π) := isProbabilityMeasure_inv_smul_pi hMin
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  rw [finiteMinorizationMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk).aemeasurable).2 inferInstance

private lemma measure_pi_mono {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hprod : ((μ 0).prod (Measure.pi fun j ↦ μ ((0 : Fin (m + 1)).succAbove j))) ≤
        ((ν 0).prod (Measure.pi fun j ↦ ν ((0 : Fin (m + 1)).succAbove j))) :=
      Measure.prod_mono (h 0) (ih fun j ↦ h _)
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact Measure.le_iff.2 fun s hs ↦ by
      rw [Measure.map_apply e.symm.measurable hs, Measure.map_apply e.symm.measurable hs]
      exact hprod (e.symm ⁻¹' s)

private lemma measure_pi_smul_const {X : Type*} [MeasurableSpace X] (N : ℕ) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) (μ : Measure X) [IsFiniteMeasure μ] :
    Measure.pi (fun _ : Fin N ↦ c • μ) = (c ^ N) • Measure.pi (fun _ : Fin N ↦ μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)⟩
  refine Measure.pi_eq fun s _ ↦ by
    simp only [_root_.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]

/-- **Vector-state Doeblin minorization**: under `MinorizationAssumption`, `vectorKernel` is
uniformly minorized on `(Fin N → X) × (Fin N → U)` with constant
`finiteMinorizationConstant P0 π B N` and probability measure
`Measure.pi fun _ : Fin N ↦ (π Set.univ)⁻¹ • π`. -/
theorem isMinorizedTransition_vectorKernel {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] [Nonempty U] [MeasurableSpace W] [MeasurableSpace W₀]
    (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B) :
    IsMinorizedTransition (fun _ : Fin N → X ↦ (Set.univ : Set (Fin N → U)))
      (fun x u ↦ vectorKernel Pw P0 f hf (x, u))
      (finiteMinorizationConstant P0 π B N)
      (Measure.pi fun _ : Fin N ↦ (π Set.univ)⁻¹ • π) := by
  have : IsFiniteMeasure π := hMin.isFiniteMeasure
  have : IsProbabilityMeasure ((π Set.univ)⁻¹ • π) := isProbabilityMeasure_inv_smul_pi hMin
  refine ⟨(finiteMinorizationConstant_pos hMin N).1.le, inferInstance, fun x u _ A hA ↦ ?_⟩
  let μx := empiricalMeasureToWassersteinSpace 1 x
  let π₀ : Measure X := (π Set.univ)⁻¹ • π
  have hsmul_π : π = (π Set.univ) • π₀ := by
    rw [smul_smul, ENNReal.mul_inv_cancel hMin.pi_pos.ne' (measure_ne_top π _), one_smul]
  have hpi_scale : Measure.pi (fun _ : Fin N ↦ π) =
      ((π Set.univ) ^ N) • Measure.pi (fun _ : Fin N ↦ π₀) := by
    conv_lhs => rw [hsmul_π]
    exact measure_pi_smul_const N (π Set.univ) (measure_ne_top π _) π₀
  have hofReal : ENNReal.ofReal (finiteMinorizationConstant P0 π B N) =
      P0 B * (π Set.univ) ^ N := by
    rw [finiteMinorizationConstant_apply, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal, ENNReal.ofReal_pow (by positivity), ofReal_measureReal]
  have hg := measurable_vectorNextState_noise hf x u
  have hfw_fn : ∀ w₀ i, Measurable (fun w : W ↦ f (x i) (u i) μx w w₀) := fun w₀ i ↦
    hf.comp ((measurable_const (a := (x i, u i, μx))).prodMk
      (measurable_id.prodMk (measurable_const (a := w₀))))
  have h_vec_eq : vectorKernel Pw P0 f hf (x, u) A =
      ∫⁻ w₀, Measure.pi (fun i ↦ agentKernel Pw f (x i) (u i) μx w₀) A ∂P0 := by
    rw [vectorKernel_apply, Measure.map_apply hg hA, Measure.prod_apply_symm (hg hA)]
    refine lintegral_congr fun w₀ ↦ ?_
    have hgw : Measurable (fun w : Fin N → W ↦ vectorNextState f x u w w₀) :=
      hg.comp (measurable_id.prodMk measurable_const)
    have h_pi_map : (Measure.pi fun _ : Fin N ↦ Pw).map
        (fun w : Fin N → W ↦ vectorNextState f x u w w₀) =
        Measure.pi (fun i ↦ agentKernel Pw f (x i) (u i) μx w₀) := by
      have h_eq : (fun w : Fin N → W ↦ vectorNextState f x u w w₀) =
          fun w i ↦ f (x i) (u i) μx (w i) w₀ :=
        funext fun w ↦ funext fun i ↦ vectorNextState_apply f x u w w₀ i
      rw [h_eq, Measure.pi_map_pi fun i ↦ (hfw_fn w₀ i).aemeasurable]
      simp_rw [← agentKernel_apply]
    rw [← h_pi_map, Measure.map_apply hgw hA]; rfl
  have h_minor_B : ∀ w₀ ∈ B, (π Set.univ) ^ N * (Measure.pi fun _ : Fin N ↦ π₀) A ≤
      Measure.pi (fun i ↦ agentKernel Pw f (x i) (u i) μx w₀) A := fun w₀ hw₀ ↦ by
    have : ∀ i, IsProbabilityMeasure (agentKernel Pw f (x i) (u i) μx w₀) :=
      fun i ↦ isProbabilityMeasure_agentKernel Pw (hfw_fn w₀ i)
    have hle := measure_pi_mono (μ := fun _ : Fin N ↦ π)
      (ν := fun i ↦ agentKernel Pw f (x i) (u i) μx w₀)
      (fun i ↦ hMin.minorizes (x i) (u i) μx w₀ hw₀) A
    rwa [hpi_scale, _root_.smul_apply, smul_eq_mul] at hle
  rw [hofReal, h_vec_eq]
  calc P0 B * (π Set.univ) ^ N * (Measure.pi fun _ : Fin N ↦ π₀) A
      = ∫⁻ _ in B, (π Set.univ) ^ N * (Measure.pi fun _ : Fin N ↦ π₀) A ∂P0 := by
        rw [setLIntegral_const, mul_assoc, mul_comm (P0 B)]
    _ ≤ ∫⁻ w₀ in B, Measure.pi (fun i ↦ agentKernel Pw f (x i) (u i) μx w₀) A ∂P0 :=
        setLIntegral_mono' hMin.B_meas h_minor_B
    _ ≤ ∫⁻ w₀, Measure.pi (fun i ↦ agentKernel Pw f (x i) (u i) μx w₀) A ∂P0 :=
        lintegral_mono' Measure.restrict_le_self le_rfl

/-- **Finite-population empirical-simplex Doeblin minorization**: under `MinorizationAssumption`,
`finiteTransitionKernel` is uniformly minorized on `finiteAdmissibleActions N` with weight
`finiteMinorizationConstant P0 π B N > 0` and probability measure `finiteMinorizationMeasure π N`.
-/
theorem isMinorizedTransition_finiteTransitionKernel {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    [MeasurableSpace W] [MeasurableSpace W₀]
    (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B) :
    IsMinorizedTransition (finiteAdmissibleActions (U := U) (X := X) N)
      (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ))
      (finiteMinorizationConstant P0 π B N) (finiteMinorizationMeasure π N) := by
  have hvec := isMinorizedTransition_vectorKernel (N := N) Pw P0 f hf hMin
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have hemp : Measurable (fun x' : Fin N → X ↦
      (⟨empiricalMeasureToWassersteinSpace 1 x',
        empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩ :
        ↥(empiricalSimplex N 1 X))) :=
    (measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk
  refine ⟨(finiteMinorizationConstant_pos hMin N).1.le,
    isProbabilityMeasure_finiteMinorizationMeasure hMin N, fun μ Θ _ A hA ↦ ?_⟩
  dsimp only
  rw [congrFun (finiteTransitionKernel_def Pw P0 f hf) (μ, Θ), finiteKernelFromVec_apply,
    Measure.map_apply hemp hA, finiteMinorizationMeasure_def, Measure.map_apply hemp hA]
  exact hvec.le_apply (fun i ↦ (empiricalRep N Θ i).2) (Set.mem_univ _) (hemp hA)

end Minorization

/-! ### 3. Relative Value Iteration Convergence and Borel Counterexample -/

section RelativeValueIteration

variable {N : ℕ} [NeZero N] {X U W W₀ : Type*}
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
  [MeasurableSpace W] [MeasurableSpace W₀]
  (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}

/-- `stateActionBellmanOp` preserves bounded lower semianalytic functions for the
finite-population MFC MDP. -/
theorem isLowerSemianalytic_stateActionBellmanOp_finite
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck Cv : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {v : ↥(empiricalSimplex N 1 X) → ℝ} (hv_lsa : IsLowerSemianalytic v)
    (hv_bdd : ∀ μ, |v μ| ≤ Cv) :
    IsLowerSemianalytic (stateActionBellmanOp (finiteAdmissibleActions (U := U) N)
      (finiteStageCost N c) (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) v) := by
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : PolishSpace ↥(empiricalSimplex N 1 (U × X)) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorel N
  let F : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) → ℝ := fun p ↦
    finiteStageCost N c p.1 p.2 + ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf p
  have hF_lsa : IsLowerSemianalytic F :=
    (measurable_finiteStageCost_of_measurable N hc_meas).isLowerSemianalytic.add
      (isLowerSemianalytic_integral_kernel_of_bdd (finiteTransitionKernel Pw P0 f hf) hv_lsa
        hv_bdd)
  have hF_bdd : ∀ μ, BddBelow ((fun Θ ↦ F (μ, Θ)) '' finiteAdmissibleActions (U := U) N μ) :=
    fun μ ↦ ⟨-Ck - Cv, by
      rintro _ ⟨Θ, _, rfl⟩
      have h1 := (abs_le.1 (abs_finiteStageCost_le hc_bdd μ Θ)).1
      have h2 := (abs_le.1 (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μ, Θ))
        hv_bdd)).1
      linarith⟩
  simpa only [stateActionBellmanOp_def] using
    isLowerSemianalytic_sInf_image (measurableSet_graph_finiteAdmissibleActions N)
      finiteAdmissibleActions_nonempty hF_lsa hF_bdd

/-- Every relative value iteration `T₀^[n] v₀` remains bounded and lower semianalytic starting
from any bounded lower semianalytic initial function `v₀`. -/
theorem isLowerSemianalytic_iterate_relBellmanOp_finite
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck C₀ : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    (μ₀ : ↥(empiricalSimplex N 1 X)) {v₀ : ↥(empiricalSimplex N 1 X) → ℝ}
    (hv₀_lsa : IsLowerSemianalytic v₀) (hv₀_bdd : ∀ μ, |v₀ μ| ≤ C₀) (n : ℕ) :
    IsLowerSemianalytic
        ((relBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
          (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀)^[n] v₀) ∧
      ∃ B : ℝ, ∀ μ, |((relBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
        (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀)^[n] v₀) μ| ≤ B := by
  induction n with
  | zero => exact ⟨hv₀_lsa, C₀, hv₀_bdd⟩
  | succ n ih =>
    obtain ⟨hn_lsa, Bn, hBn⟩ := ih
    refine ⟨?_, 2 * (Ck + Bn), fun μ ↦ ?_⟩
    · rw [Function.iterate_succ_apply', relBellmanOp_def]
      exact (isLowerSemianalytic_stateActionBellmanOp_finite Pw P0 f hf hc_meas hc_bdd hn_lsa
        hBn).sub_const _
    · rw [Function.iterate_succ_apply']
      exact abs_relBellmanOp_le finiteAdmissibleActions_nonempty
        (fun ν Θ _ ↦ abs_finiteStageCost_le hc_bdd ν Θ) (fun _ _ _ ↦ inferInstance) hBn μ

/-- **Theorem 2 (`\label{erg_acoe}`, sharp lower semianalytic formulation)**: under
`MinorizationAssumption`, bounded Borel cost `c`, and any bounded lower semianalytic initial value
`v₀`, the relative value iteration iterates `(T₀^[n] v₀)` converge uniformly at geometric rate
`1 - finiteMinorizationConstant P0 π B N < 1` to a bounded lower semianalytic (hence universally
measurable) function `h` solving the ACOE with `jstar = optAverageCost ... μ`. -/
theorem exists_finite_acoe_of_minorization_isLowerSemianalytic
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck C₀ : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    (μ₀ : ↥(empiricalSimplex N 1 X)) {v₀ : ↥(empiricalSimplex N 1 X) → ℝ}
    (hv₀_lsa : IsLowerSemianalytic v₀) (hv₀_bdd : ∀ μ, |v₀ μ| ≤ C₀) :
    let T₀ := relBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
      (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀
    let αN := finiteMinorizationConstant P0 π B N
    ∃ (h : ↥(empiricalSimplex N 1 X) → ℝ) (jstar : ℝ),
      (∃ M : ℝ, ∀ μ, |h μ| ≤ M) ∧
      h μ₀ = 0 ∧
      IsLowerSemianalytic h ∧
      (∀ μ Θ, NullMeasurable h (finiteTransitionKernel Pw P0 f hf (μ, Θ))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n μ, |T₀^[n] v₀ μ - h μ| ≤ C * (1 - αN) ^ n) ∧
      TendstoUniformly (fun n ↦ T₀^[n] v₀) h atTop ∧
      (∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
          finiteAdmissibleActions N μ)) ∧
      (∀ μ, optAverageCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ = jstar) := by
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  let T₀ := relBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
    (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀
  have h_it := isLowerSemianalytic_iterate_relBellmanOp_finite Pw P0 f hf hc_meas hc_bdd μ₀
    hv₀_lsa hv₀_bdd
  obtain ⟨h, ⟨M, hM⟩, hμ₀, _, _, _, _, hgeom, hunif, hacoe⟩ :=
    exists_relBellmanOp_fixedPt_of_nullMeasurable finiteAdmissibleActions_nonempty
      (fun μ Θ _ ↦ abs_finiteStageCost_le hc_bdd μ Θ) (fun _ _ _ ↦ inferInstance)
      (isMinorizedTransition_finiteTransitionKernel (N := N) Pw P0 f hf hMin)
      (finiteMinorizationConstant_pos hMin N).1 μ₀ hv₀_bdd
      (fun n _ _ _ ↦ (h_it n).1.nullMeasurable _)
  have hh_lsa : IsLowerSemianalytic h :=
    IsLowerSemianalytic.of_tendsto (fun n ↦ (h_it n).1) fun μ ↦ hunif.tendsto_at μ
  let jstar := stateActionBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
    (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) h μ₀
  exact ⟨h, jstar, ⟨M, hM⟩, hμ₀, hh_lsa, fun μ Θ ↦ hh_lsa.nullMeasurable _, hgeom, hunif, hacoe,
    fun μ ↦ finite_optAverageCost_eq_of_acoe_of_isLowerSemianalytic Pw P0 f hf hc_meas hc_bdd
      hh_lsa hM hacoe μ⟩

/-- Specialization of Theorem 2 starting from a bounded Borel measurable
function `v₀`. -/
theorem exists_finite_acoe_of_minorization_of_measurable
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck C₀ : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    (μ₀ : ↥(empiricalSimplex N 1 X)) {v₀ : ↥(empiricalSimplex N 1 X) → ℝ}
    (hv₀_meas : Measurable v₀) (hv₀_bdd : ∀ μ, |v₀ μ| ≤ C₀) :
    let T₀ := relBellmanOp (finiteAdmissibleActions (U := U) N)
      (finiteStageCost N c) (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀
    ∃ (h : ↥(empiricalSimplex N 1 X) → ℝ) (jstar : ℝ),
      (∃ M : ℝ, ∀ μ, |h μ| ≤ M) ∧ h μ₀ = 0 ∧ IsLowerSemianalytic h ∧
      (∀ μ Θ, NullMeasurable h (finiteTransitionKernel Pw P0 f hf (μ, Θ))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n μ,
        |T₀^[n] v₀ μ - h μ| ≤ C * (1 - finiteMinorizationConstant P0 π B N) ^ n) ∧
      TendstoUniformly (fun n ↦ T₀^[n] v₀) h atTop ∧
      (∀ μ,
        jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
          ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
          finiteAdmissibleActions N μ)) ∧
      (∀ μ,
        optAverageCost (finiteAdmissibleActions (U := U) N)
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ = jstar) :=
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorel N
  exists_finite_acoe_of_minorization_isLowerSemianalytic Pw P0 f hf hc_meas hc_bdd hMin μ₀
    hv₀_meas.isLowerSemianalytic hv₀_bdd

/-- **Borel preservation corollary**: whenever every iterate `(T₀^[n] v₀)` stays Borel
measurable, the limit `h` in Theorem 2 is Borel measurable. -/
theorem exists_finite_acoe_borel_of_iterates_measurable
    (hc_meas : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck C₀ : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck)
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    (μ₀ : ↥(empiricalSimplex N 1 X)) {v₀ : ↥(empiricalSimplex N 1 X) → ℝ}
    (hv₀_bdd : ∀ μ, |v₀ μ| ≤ C₀)
    (h_iter_meas : ∀ n, Measurable ((relBellmanOp (finiteAdmissibleActions (U := U) N)
      (finiteStageCost N c) (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀)^[n] v₀)) :
    let T₀ := relBellmanOp (finiteAdmissibleActions (U := U) N) (finiteStageCost N c)
      (fun μ Θ ↦ finiteTransitionKernel Pw P0 f hf (μ, Θ)) μ₀
    let αN := finiteMinorizationConstant P0 π B N
    ∃ (h : ↥(empiricalSimplex N 1 X) → ℝ) (jstar : ℝ),
      (∃ M : ℝ, ∀ μ, |h μ| ≤ M) ∧
      h μ₀ = 0 ∧
      Measurable h ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n μ, |T₀^[n] v₀ μ - h μ| ≤ C * (1 - αN) ^ n) ∧
      TendstoUniformly (fun n ↦ T₀^[n] v₀) h atTop ∧
      (∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
          finiteAdmissibleActions N μ)) ∧
      (∀ μ, optAverageCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ = jstar) := by
  obtain ⟨h, jstar, hM, hμ₀, _, _, hgeom, hunif, hacoe, hopt⟩ :=
    exists_finite_acoe_of_minorization_of_measurable Pw P0 f hf hc_meas hc_bdd hMin μ₀
      (h_iter_meas 0) hv₀_bdd
  exact ⟨h, jstar, hM, hμ₀,
    measurable_of_tendsto_metrizable h_iter_meas (tendsto_pi_nhds.2 fun μ ↦ hunif.tendsto_at μ),
    hgeom, hunif, hacoe, hopt⟩

end RelativeValueIteration

section BorelCounterexample

/-- Elementary continuous injection of Baire space `ℕ → ℕ` into `ℝ`. -/
def baireEmbed (α : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1))

/-- Definitional formula for `baireEmbed`. -/
theorem baireEmbed_def :
    baireEmbed = fun α : ℕ → ℕ ↦
      ∑' n : ℕ, (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) := by rfl

/-- Pointwise evaluation formula for `baireEmbed`. -/
@[simp, grind =]
theorem baireEmbed_apply (α : ℕ → ℕ) :
    baireEmbed α = ∑' n : ℕ, (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) := by rfl

private def baireExp (α : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (α i + 1)

private lemma baireExp_succ (α : ℕ → ℕ) (n : ℕ) :
    baireExp α (n + 1) = baireExp α n + (α (n + 1) + 1) := by
  simp [baireExp, Finset.sum_range_succ]

private lemma baireEmbed_term_le (α : ℕ → ℕ) (n : ℕ) :
    (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
  refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
  simpa using Finset.sum_le_sum (s := Finset.range (n + 1)) fun _ _ ↦ Nat.le_add_left 1 (α _)

private lemma summable_baireEmbed (α : ℕ → ℕ) :
    Summable fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (baireEmbed_term_le α)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      Nat.succ_injective)

/-- Continuity of `baireEmbed` on Baire space `ℕ → ℕ`. -/
theorem continuous_baireEmbed : Continuous baireEmbed := by
  have hdom : Summable fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ (n + 1) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      Nat.succ_injective
  have hterm_cont : ∀ n : ℕ, Continuous
      fun α : ℕ → ℕ ↦ (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) := fun n ↦ by
    induction n with
    | zero =>
      have h0 : (fun α : ℕ → ℕ ↦ (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range 1, (α i + 1))) =
          (fun k : ℕ ↦ (3 : ℝ)⁻¹ ^ (k + 1)) ∘ fun α : ℕ → ℕ ↦ α 0 := by funext α; simp
      exact h0 ▸ continuous_of_discreteTopology.comp (continuous_apply 0)
    | succ n ih =>
      have hsplit : (fun α : ℕ → ℕ ↦ (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 2), (α i + 1))) =
          fun α ↦ (3 : ℝ)⁻¹ ^ (∑ i ∈ Finset.range (n + 1), (α i + 1)) *
            (3 : ℝ)⁻¹ ^ (α (n + 1) + 1) := by
        funext α; rw [Finset.sum_range_succ, pow_add]
      rw [hsplit]
      exact ih.mul ((continuous_of_discreteTopology (f := fun k : ℕ ↦ (3 : ℝ)⁻¹ ^ (k + 1))).comp
        (continuous_apply (n + 1)))
  refine continuous_tsum hterm_cont hdom fun n α ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]; exact baireEmbed_term_le α n

private lemma baireEmbed_lt_of_first_diff {α β : ℕ → ℕ} {k : ℕ}
    (hpre : ∀ i < k, α i = β i) (hk : α k < β k) : baireEmbed β < baireEmbed α := by
  have hS_step : ∀ γ m, baireExp γ k + m ≤ baireExp γ (m + k) := fun γ m ↦ by
    induction m with | zero => simp | succ m ih => rw [Nat.succ_add, baireExp_succ]; omega
  have hS_lt : baireExp α k + 1 ≤ baireExp β k := by
    have hpre_sum : ∑ i ∈ Finset.range k, (α i + 1) = ∑ i ∈ Finset.range k, (β i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
    rw [baireExp, baireExp, Finset.sum_range_succ, Finset.sum_range_succ, hpre_sum]; omega
  have h_pref : ∑ n ∈ Finset.range k, (3 : ℝ)⁻¹ ^ baireExp β n =
      ∑ n ∈ Finset.range k, (3 : ℝ)⁻¹ ^ baireExp α n :=
    Finset.sum_congr rfl fun n hn ↦ congrArg ((3 : ℝ)⁻¹ ^ ·) <|
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hn; rw [hpre i (by omega)]
  have hsum_s : ∀ γ, Summable fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ baireExp γ n := summable_baireEmbed
  have hsum_β : Summable fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ baireExp β (m + k) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ baireExp β n) k).2 (hsum_s β)
  have hsum_α : Summable fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ baireExp α (m + k) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ baireExp α n) k).2 (hsum_s α)
  have h_tail_β : (∑' m : ℕ, (3 : ℝ)⁻¹ ^ baireExp β (m + k)) ≤
      (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ baireExp α k := by
    have hterm : ∀ m : ℕ,
        (3 : ℝ)⁻¹ ^ baireExp β (m + k) ≤ (3 : ℝ)⁻¹ ^ (baireExp α k + 1) * (3 : ℝ)⁻¹ ^ m :=
      fun m ↦ by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by have := hS_step β m; omega)
    refine (hsum_β.tsum_le_tsum hterm
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ']
    norm_num; ring
  have h_tail_α : (3 : ℝ)⁻¹ ^ baireExp α k ≤ ∑' m : ℕ, (3 : ℝ)⁻¹ ^ baireExp α (m + k) := by
    simpa only [zero_add] using hsum_α.le_tsum 0 fun _ _ ↦ by positivity
  have hlt_tail : (∑' m : ℕ, (3 : ℝ)⁻¹ ^ baireExp β (m + k)) <
      ∑' m : ℕ, (3 : ℝ)⁻¹ ^ baireExp α (m + k) :=
    h_tail_β.trans_lt ((by linarith [show (0 : ℝ) < (3 : ℝ)⁻¹ ^ baireExp α k by positivity] :
      (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ baireExp α k < (3 : ℝ)⁻¹ ^ baireExp α k).trans_le h_tail_α)
  rw [baireEmbed_apply, baireEmbed_apply]
  change (∑' n : ℕ, (3 : ℝ)⁻¹ ^ baireExp β n) < ∑' n : ℕ, (3 : ℝ)⁻¹ ^ baireExp α n
  rw [← (hsum_s β).sum_add_tsum_nat_add k, ← (hsum_s α).sum_add_tsum_nat_add k, h_pref]
  exact add_lt_add_right hlt_tail _

/-- Injectivity of `baireEmbed` on Baire space `ℕ → ℕ`. -/
theorem injective_baireEmbed : Function.Injective baireEmbed := by
  classical
  intro α β hab; by_contra hne
  have hex : ∃ k, α k ≠ β k := by by_contra h; push Not at h; exact hne (funext h)
  let k := Nat.find hex
  have hpre : ∀ i < k, α i = β i := fun i hi ↦ not_ne_iff.1 (Nat.find_min hex hi)
  rcases lt_trichotomy (α k) (β k) with hlt | heq | hgt
  · exact (baireEmbed_lt_of_first_diff hpre hlt).ne hab.symm
  · exact Nat.find_spec hex heq
  · exact (baireEmbed_lt_of_first_diff (fun i hi ↦ (hpre i hi).symm) hgt).ne hab

/-- Existence of an analytic non-Borel subset `A : Set ℝ` parametrized continuously by Baire
space `ℕ → ℕ`. -/
theorem exists_analyticSet_not_measurableSet_real :
    ∃ (A : Set ℝ) (φ : (ℕ → ℕ) → ℝ),
      AnalyticSet A ∧ ¬ MeasurableSet A ∧ Continuous φ ∧ Set.range φ = A := by
  obtain ⟨f, hf_lsa, _, hf_nmeas⟩ := exists_isLowerSemianalytic_not_measurable_real
  have hex : ∃ a : ℝ, ¬ MeasurableSet {x : ℝ | f x < a} := by
    by_contra h; push Not at h; exact hf_nmeas (measurable_of_Iio h)
  obtain ⟨a, ha⟩ := hex
  let A : Set ℝ := {x : ℝ | f x < a}
  have hA_ne : A.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty; simp [A, h_empty] at ha
  have : IsSuslinSpace A := (hf_lsa a).isSuslinSpace
  have : Nonempty A := hA_ne.to_subtype
  obtain ⟨ψ, hψ_cont, hψ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective A
  refine ⟨A, Subtype.val ∘ ψ, hf_lsa a, ha, continuous_subtype_val.comp hψ_cont, ?_⟩
  rw [Set.range_comp, hψ_surj.range_eq, Set.image_univ, Subtype.range_coe]

/-- **Counterexample to Borel preservation under Assumption 1 alone (Theorem 2)**: on `X = U = ℝ`
with `N = 1`, `Pw = P0 = Measure.dirac ()`, constant dynamics `f _ _ _ _ _ := 0`, and a bounded
Borel cost `c`, `MinorizationAssumption` holds while `relBellmanOp ... μ₀ 0` is not Borel
measurable. -/
theorem exists_finite_relBellmanOp_not_measurable_of_minorization :
    ∃ (c : ℝ → ℝ → TauCeti.WassersteinSpace 1 ℝ → ℝ),
      Measurable (fun q : ℝ × ℝ × TauCeti.WassersteinSpace 1 ℝ ↦ c q.1 q.2.1 q.2.2) ∧
      (∀ x u μ, |c x u μ| ≤ 1) ∧
      MinorizationAssumption (Measure.dirac ()) (Measure.dirac ())
        (fun (_ : ℝ) (_ : ℝ) _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ))
        (Measure.dirac (0 : ℝ)) Set.univ ∧
      ∀ μ₀ : ↥(empiricalSimplex 1 1 ℝ),
        ¬ Measurable (relBellmanOp (finiteAdmissibleActions (U := ℝ) (X := ℝ) 1)
          (finiteStageCost 1 c)
          (fun μ Θ ↦ finiteTransitionKernel (Measure.dirac ()) (Measure.dirac ())
            (fun (_ : ℝ) (_ : ℝ) _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ)) measurable_const (μ, Θ))
          μ₀ (0 : ↥(empiricalSimplex 1 1 ℝ) → ℝ)) := by
  classical
  obtain ⟨A, φ, _, hA_nmeas, hφ_cont, hφ_range⟩ := exists_analyticSet_not_measurableSet_real
  let G : Set (ℝ × ℝ) := Set.range fun α : ℕ → ℕ ↦ (φ α, baireEmbed α)
  have hG_meas : MeasurableSet G := measurableSet_range_of_continuous_injective
    (hφ_cont.prodMk continuous_baireEmbed) fun _ _ h ↦ injective_baireEmbed (congrArg Prod.snd h)
  let c : ℝ → ℝ → TauCeti.WassersteinSpace 1 ℝ → ℝ :=
    fun x u _ ↦ G.indicator (fun _ ↦ (-1 : ℝ)) (x, u)
  have hc_meas : Measurable (fun q : ℝ × ℝ × TauCeti.WassersteinSpace 1 ℝ ↦ c q.1 q.2.1 q.2.2) :=
    (measurable_const.indicator hG_meas).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hc_bdd : ∀ x u μ, |c x u μ| ≤ 1 := fun x u _ ↦ by
    dsimp only [c]; by_cases h : (x, u) ∈ G <;> simp [h]
  have hMin : MinorizationAssumption (Measure.dirac ()) (Measure.dirac ())
      (fun (_ : ℝ) (_ : ℝ) _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ))
      (Measure.dirac (0 : ℝ)) Set.univ :=
    ⟨by simp, MeasurableSet.univ, by simp, fun x u μ _ _ ↦ by
      rw [agentKernel_apply, Measure.map_const, measure_univ, one_smul]⟩
  refine ⟨c, hc_meas, hc_bdd, hMin, fun μ₀ hT_meas ↦ ?_⟩
  let ι : ℝ → ↥(empiricalSimplex 1 1 ℝ) := fun x ↦
    ⟨empiricalMeasureToWassersteinSpace 1 (fun _ : Fin 1 ↦ x),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
  have hι_meas : Measurable ι := by
    have : BorelSpace (TauCeti.WassersteinSpace 1 ℝ) := borelSpace_wassersteinSpace_one
    exact ((continuous_empiricalMeasureToWassersteinSpace_of_one_le 1).comp
      (continuous_pi fun _ ↦ continuous_id)).measurable.subtype_mk
  let η₀ : ↥(empiricalSimplex 1 1 ℝ) → ↥(empiricalSimplex 1 1 (ℝ × ℝ)) →
      Measure ↥(empiricalSimplex 1 1 ℝ) :=
    fun μ Θ ↦ finiteTransitionKernel (Measure.dirac ()) (Measure.dirac ())
      (fun (_ : ℝ) (_ : ℝ) _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ)) measurable_const (μ, Θ)
  let T := stateActionBellmanOp (finiteAdmissibleActions (U := ℝ) (X := ℝ) 1)
    (finiteStageCost 1 c) η₀ (0 : ↥(empiricalSimplex 1 1 ℝ) → ℝ)
  have hT_eq : ∀ x : ℝ, T (ι x) = if x ∈ A then -1 else 0 := fun x ↦ by
    have himg : (fun Θ ↦ finiteStageCost 1 c (ι x) Θ +
        ∫ μ₁, (0 : ↥(empiricalSimplex 1 1 ℝ) → ℝ) μ₁ ∂η₀ (ι x) Θ) ''
        finiteAdmissibleActions 1 (ι x) = {r : ℝ | ∃ u : ℝ, r = c x u (ι x).1} := by
      ext r; simp only [Pi.zero_apply, integral_zero, add_zero, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Θ, hΘ, rfl⟩
        obtain ⟨z, hz⟩ := mem_empiricalSimplex_iff.1 Θ.2
        have hzx : (z 0).2 = x := by
          have hz_eq := sndMarginal_empiricalMeasureToWassersteinSpace
            (fun i : Fin 1 ↦ (z i).1) (fun i : Fin 1 ↦ (z i).2)
          rw [hz, mem_finiteAdmissibleActions_iff.1 hΘ] at hz_eq
          obtain ⟨σ, hσ⟩ := (empiricalMeasureToWassersteinSpace_eq_iff_exists_perm
            (fun i : Fin 1 ↦ (z i).2) (fun _ : Fin 1 ↦ x)).1 hz_eq.symm
          have h0 := hσ 0; rwa [Subsingleton.elim (σ 0) 0] at h0
        have hz_fun : z = fun _ : Fin 1 ↦ ((z 0).1, x) := by
          funext i; rw [Subsingleton.elim i 0]; exact Prod.ext rfl hzx
        refine ⟨(z 0).1, ?_⟩
        rw [finiteStageCost_apply, ← hz, hz_fun, stageCost_empiricalMeasure]; simp
      · rintro ⟨u, rfl⟩
        refine ⟨⟨empiricalMeasureToWassersteinSpace 1 (fun _ : Fin 1 ↦ (u, x)),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩, ?_, ?_⟩
        · rw [mem_finiteAdmissibleActions_iff]
          exact sndMarginal_empiricalMeasureToWassersteinSpace (fun _ ↦ u) (fun _ ↦ x)
        · rw [finiteStageCost_empiricalMeasure]; simp
    change sInf _ = _; rw [himg]
    by_cases hxA : x ∈ A
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxA).elim]
      obtain ⟨α, rfl⟩ := hφ_range ▸ hxA
      have hge : ∀ u : ℝ, -1 ≤ c (φ α) u (ι (φ α)).1 := fun u ↦ by
        dsimp only [c]; by_cases h : (φ α, u) ∈ G <;> simp [h]
      refine le_antisymm ?_
        (le_csInf ⟨c (φ α) (baireEmbed α) (ι (φ α)).1, baireEmbed α, rfl⟩
          fun _ ⟨u, hu⟩ ↦ hu ▸ hge u)
      refine csInf_le ⟨-1, fun _ ⟨u, hu⟩ ↦ hu ▸ hge u⟩ ⟨baireEmbed α, ?_⟩
      have hu₀ : (φ α, baireEmbed α) ∈ G := ⟨α, rfl⟩
      dsimp only [c]; rw [Set.indicator_of_mem hu₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxA h).elim]
      have hnotG : ∀ u : ℝ, (x, u) ∉ G := fun u ⟨α, hα⟩ ↦
        hxA (hφ_range ▸ ⟨α, congrArg Prod.fst hα⟩)
      have hsing : {r : ℝ | ∃ u : ℝ, r = c x u (ι x).1} = {0} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, c]
        exact ⟨fun ⟨u, hu⟩ ↦ by simpa [hnotG u] using hu, fun hr ↦ ⟨0, by simp [hr, hnotG 0]⟩⟩
      rw [hsing, csInf_singleton]
  have hpre : (fun x : ℝ ↦ relBellmanOp (finiteAdmissibleActions (U := ℝ) (X := ℝ) 1)
      (finiteStageCost 1 c) η₀ μ₀ 0 (ι x)) ⁻¹' Set.Iio (-(T μ₀)) = A := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, relBellmanOp_apply, T, hT_eq x]
    by_cases hx : x ∈ A <;> simp [hx]
    linarith
  exact hA_nmeas (hpre ▸ (hT_meas.comp hι_meas) measurableSet_Iio)

end BorelCounterexample

/-! ### 4. Large-Population Breakdown, TV Contraction, Ergodicity, and Caution Remark -/

section LargePopulationAndTV

/-- **Remark `inf_fails` (Part 1)**: whenever $\pi(\mathbb{X}) < 1$, the contraction factor
$1 - P_0(B)\,\pi(\mathbb{X})^N$ converges to $1$ as $N \to \infty$. -/
theorem tendsto_one_sub_finiteMinorizationConstant_of_lt_one {W₀ X : Type*}
    [MeasurableSpace W₀] [MeasurableSpace X] (P0 : Measure W₀) (π : Measure X)
    (B : Set W₀) (hpi_lt : π.real Set.univ < 1) :
    Tendsto (fun N : ℕ ↦ 1 - finiteMinorizationConstant P0 π B N) atTop (𝓝 1) := by
  have hpow : Tendsto (fun N : ℕ ↦ (π.real Set.univ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hpi_lt
  simpa only [finiteMinorizationConstant_apply, mul_zero, sub_zero] using
    tendsto_const_nhds.sub (hpow.const_mul (P0.real B))

/-- **Remark `inf_fails` (Part 2)**: if $\pi$ is a probability measure and the single-agent kernel
resets identically to $\pi$ on a measurable common-noise event $B$ with $P_0(B) > 0$, then
`MinorizationAssumption` holds and the contraction factor $1 - P_0(B)\,\pi(\mathbb{X})^N$ equals
$1 - P_0(B) < 1$ uniformly in $N$. -/
theorem one_sub_finiteMinorizationConstant_eq_of_reset {X U W W₀ : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W] [MeasurableSpace W₀]
    (Pw : Measure W) (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (π : Measure X) [IsProbabilityMeasure π] {B : Set W₀} (hB_meas : MeasurableSet B)
    (hB_pos : 0 < P0 B) (hReset : ∀ x u μ w₀, w₀ ∈ B → agentKernel Pw f x u μ w₀ = π) :
    MinorizationAssumption Pw P0 f π B ∧
      ∀ N : ℕ, 1 - finiteMinorizationConstant P0 π B N = 1 - P0.real B ∧ 1 - P0.real B < 1 := by
  have hMin : MinorizationAssumption Pw P0 f π B :=
    ⟨by simp, hB_meas, hB_pos, fun x u μ w₀ hw₀ ↦ by rw [hReset x u μ w₀ hw₀]⟩
  have hP0_pos : 0 < P0.real B := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top P0 B)
  refine ⟨hMin, fun N ↦ ⟨?_, by linarith⟩⟩
  simp [finiteMinorizationConstant_apply, measureReal_def]

/-- Total-variation bound `tvDist μ₁ μ₂ ≤ 2 * (1 - δ)` for probability measures dominating a
common sub-probability measure `ENNReal.ofReal δ • ν`. -/
theorem tvDist_le_two_mul_one_sub_of_smul_le {Y : Type*} [MeasurableSpace Y]
    {μ₁ μ₂ ν : Measure Y} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ₁ : ENNReal.ofReal δ • ν ≤ μ₁) (hμ₂ : ENNReal.ofReal δ • ν ≤ μ₂) :
    tvDist μ₁ μ₂ ≤ 2 * (1 - δ) := by
  have h_real_le : δ ≤ (μ₁ ⊓ μ₂).real Set.univ := by
    have h1 := (le_inf hμ₁ hμ₂) Set.univ
    rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    have : IsFiniteMeasure (μ₁ ⊓ μ₂) := isFiniteMeasure_of_le μ₁ inf_le_left
    have h2 := ENNReal.toReal_mono (measure_ne_top (μ₁ ⊓ μ₂) Set.univ) h1
    rwa [ENNReal.toReal_ofReal hδ, ← measureReal_def] at h2
  rw [tvDist_eq_two_mul_real_univ_sub_inf_real_univ (by rw [measure_univ, measure_univ]),
    probReal_univ]
  linarith

/-- **Doeblin total-variation contraction**: if a Markov kernel `Q : Kernel Y Y` dominates
`ENNReal.ofReal δ • ν` uniformly (`0 ≤ δ`), then `μ ↦ Q ∘ₘ μ` is `(1 - δ)`-contractive on
probability measures in `MeasureTheory.tvDist`. -/
theorem tvDist_comp_le_one_sub_mul_of_minorized {Y : Type*} [MeasurableSpace Y]
    (Q : ProbabilityTheory.Kernel Y Y) [ProbabilityTheory.IsMarkovKernel Q]
    {δ : ℝ} (hδ : 0 ≤ δ) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hmin : ∀ y ⦃A : Set Y⦄, MeasurableSet A → ENNReal.ofReal δ * ν A ≤ Q y A)
    (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) ≤ (1 - δ) * tvDist μ₁ μ₂ := by
  have hδ_le : δ ≤ 1 := by
    obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν
    have h1 := hmin y₀ MeasurableSet.univ
    rw [measure_univ, mul_one, measure_univ] at h1; exact ENNReal.ofReal_le_one.1 h1
  let m := μ₁ ⊓ μ₂; let r₁ := μ₁ - m; let r₂ := μ₂ - m
  have : IsFiniteMeasure m := isFiniteMeasure_of_le μ₁ inf_le_left
  have : IsFiniteMeasure r₁ := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have : IsFiniteMeasure r₂ := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hadd₁ : r₁ + m = μ₁ := Measure.sub_add_cancel_of_le inf_le_left
  have hadd₂ : r₂ + m = μ₂ := Measure.sub_add_cancel_of_le inf_le_right
  have hr_univ : r₁ Set.univ = r₂ Set.univ := sub_inf_univ_eq (by rw [measure_univ, measure_univ])
  let c := r₁ Set.univ
  have hetv : etvDist μ₁ μ₂ = 2 * c :=
    etvDist_eq_two_mul_sub_inf_univ (by rw [measure_univ, measure_univ])
  have h_ev : ∀ A, MeasurableSet A →
      (Q ∘ₘ μ₁) A ≤ (Q ∘ₘ μ₂) A + ENNReal.ofReal (1 - δ) * c := fun A hA ↦ by
    have hQ_upper : ∀ y : Y, Q y A ≤ ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ * ν A := fun y ↦ by
      have h1 : Q y A + ENNReal.ofReal δ * ν Aᶜ ≤
          (ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ * ν A) + ENNReal.ofReal δ * ν Aᶜ :=
        calc Q y A + ENNReal.ofReal δ * ν Aᶜ ≤ Q y A + Q y Aᶜ := by
              gcongr; exact hmin y hA.compl
          _ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
          _ = ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_add (sub_nonneg.2 hδ_le) hδ, sub_add_cancel,
                ENNReal.ofReal_one]
          _ = (ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ * ν A) + ENNReal.ofReal δ * ν Aᶜ := by
              rw [add_assoc, ← mul_add, measure_add_measure_compl hA, measure_univ, mul_one]
      exact (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _))).1 h1
    have hr₁_le : (Q ∘ₘ r₁) A ≤ ENNReal.ofReal (1 - δ) * c + (ENNReal.ofReal δ * ν A) * c := by
      rw [Measure.bind_apply hA Q.aemeasurable]
      calc ∫⁻ y, Q y A ∂r₁ ≤ ∫⁻ _ : Y, ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ * ν A ∂r₁ :=
            lintegral_mono hQ_upper
        _ = ENNReal.ofReal (1 - δ) * c + (ENNReal.ofReal δ * ν A) * c := by
            rw [lintegral_const]; ring
    have hr₂_ge : (ENNReal.ofReal δ * ν A) * c ≤ (Q ∘ₘ r₂) A := by
      rw [Measure.bind_apply hA Q.aemeasurable]
      dsimp only [c]; rw [hr_univ, ← lintegral_const]
      exact lintegral_mono fun y ↦ hmin y hA
    calc (Q ∘ₘ μ₁) A = (Q ∘ₘ r₁) A + (Q ∘ₘ m) A := by
          conv_lhs => rw [← hadd₁, Measure.comp_add, _root_.add_apply]
      _ ≤ (ENNReal.ofReal (1 - δ) * c + (ENNReal.ofReal δ * ν A) * c) + (Q ∘ₘ m) A :=
          add_le_add hr₁_le le_rfl
      _ ≤ (ENNReal.ofReal (1 - δ) * c + (Q ∘ₘ r₂) A) + (Q ∘ₘ m) A := by gcongr
      _ = ((Q ∘ₘ r₂) A + (Q ∘ₘ m) A) + ENNReal.ofReal (1 - δ) * c := by ac_rfl
      _ = (Q ∘ₘ μ₂) A + ENNReal.ofReal (1 - δ) * c := by
          conv_rhs => rw [← hadd₂, Measure.comp_add, _root_.add_apply]
  have hed : etvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) ≤ ENNReal.ofReal (1 - δ) * etvDist μ₁ μ₂ := by
    rw [hetv, ← mul_assoc, mul_comm (ENNReal.ofReal (1 - δ)) 2, mul_assoc]
    exact (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).2 h_ev
  rw [tvDist, tvDist]
  calc (etvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂)).toReal
      ≤ (ENNReal.ofReal (1 - δ) * etvDist μ₁ μ₂).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (etvDist_ne_top μ₁ μ₂)) hed
    _ = (1 - δ) * (etvDist μ₁ μ₂).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hδ_le)]

private lemma tvDist_le_two_of_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist μ₁ μ₂ ≤ 2 := by
  have hed : etvDist μ₁ μ₂ ≤ 2 * 1 :=
    (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).2 fun A _ ↦
      (prob_le_one : μ₁ A ≤ 1).trans le_add_self
  rw [tvDist]; simpa using ENNReal.toReal_mono (by simp) hed

private lemma measureReal_sub_le_half_tvDist {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Y} (hA : MeasurableSet A) : μ.real A - ν.real A ≤ tvDist μ ν / 2 := by
  have hle : 2 * (μ A - ν A) ≤ etvDist μ ν := by
    rw [etvDist_eq_two_mul_iSup_sub (μ := μ) (ν := ν) (by rw [measure_univ, measure_univ])]
    exact mul_le_mul_of_nonneg_left
      (le_iSup₂ (f := fun (B : Set Y) (_ : MeasurableSet B) ↦ μ B - ν B) A hA) zero_le_two
  have hr : (2 * (μ A - ν A)).toReal ≤ tvDist μ ν := ENNReal.toReal_mono (etvDist_ne_top μ ν) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  rcases le_total (μ A) (ν A) with h | h
  · have : μ.real A ≤ ν.real A := ENNReal.toReal_mono (measure_ne_top ν A) h
    linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  · rw [ENNReal.toReal_sub_of_le h (measure_ne_top μ A), ← measureReal_def,
      ← measureReal_def] at hr
    linarith

private lemma iterate_isProbabilityMeasure_comp {Y : Type*} [MeasurableSpace Y]
    (Q : ProbabilityTheory.Kernel Y Y) [ProbabilityTheory.IsMarkovKernel Q]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀] (t : ℕ) :
    IsProbabilityMeasure ((fun μ : Measure Y ↦ Q ∘ₘ μ)^[t] μ₀) := by
  induction t generalizing μ₀ with
  | zero => exact ‹IsProbabilityMeasure μ₀›
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (Q ∘ₘ μ₀)

private lemma iUnion_eq_biUnion_range_union_shift {Y : Type*} (s : ℕ → Set Y) (K : ℕ) :
    (⋃ i, s i) = (⋃ i ∈ Finset.range K, s i) ∪ (⋃ i, s (K + i)) := by
  ext y; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]; constructor
  · rintro ⟨i, hi⟩
    by_cases hik : i < K
    · exact Or.inl ⟨i, hik, hi⟩
    · exact Or.inr ⟨i - K, by rwa [add_comm, Nat.sub_add_cancel (not_lt.1 hik)]⟩
  · rintro (⟨i, _, hi⟩ | ⟨j, hj⟩); exacts [⟨i, hi⟩, ⟨K + j, hj⟩]

private lemma disjoint_biUnion_range_shift {Y : Type*} {s : ℕ → Set Y}
    (hdisj : Pairwise (Function.onFun Disjoint s)) (K : ℕ) :
    Disjoint (⋃ i ∈ Finset.range K, s i) (⋃ i, s (K + i)) :=
  Set.disjoint_iUnion_left.2 fun _ ↦ Set.disjoint_iUnion_left.2 fun hi ↦
    Set.disjoint_iUnion_right.2 fun _ ↦ hdisj (by have := Finset.mem_range.1 hi; omega)

private lemma exists_tvDist_limit_of_geometric {Y : Type*} [MeasurableSpace Y]
    (μ : ℕ → Measure Y) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    {r : ℕ → ℝ} (hr_nonneg : ∀ n, 0 ≤ r n) (hr_tend : Tendsto r atTop (𝓝 0))
    (hcauchy : ∀ n m, n ≤ m → tvDist (μ n) (μ m) ≤ r n) :
    ∃ π : Measure Y, IsProbabilityMeasure π ∧ ∀ n, tvDist (μ n) π ≤ r n := by
  have hcau : ∀ {A : Set Y}, MeasurableSet A → CauchySeq fun n ↦ (μ n).real A := fun hA ↦
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hr_tend.eventually (gt_mem_nhds hε))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      let _ := hprob m; let _ := hprob n
      rcases le_total m n with hmn | hnm
      · rw [Real.dist_eq]
        exact ((abs_measureReal_sub_le_tvDist (μ := μ m) (ν := μ n) hA).trans
          (hcauchy m n hmn)).trans_lt (hN m hm)
      · rw [Real.dist_eq, abs_sub_comm]
        exact ((abs_measureReal_sub_le_tvDist (μ := μ n) (ν := μ m) hA).trans
          (hcauchy n m hnm)).trans_lt (hN n hn)
  let lam : Set Y → ℝ := fun A ↦ limUnder atTop fun n ↦ (μ n).real A
  have hlam_tend : ∀ {A : Set Y}, MeasurableSet A →
      Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (lam A)) := fun hA ↦ (hcau hA).tendsto_limUnder
  have hlam_nonneg : ∀ {A : Set Y}, MeasurableSet A → 0 ≤ lam A := fun hA ↦
    ge_of_tendsto (hlam_tend hA) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hlam_empty : lam ∅ = 0 := tendsto_nhds_unique (hlam_tend MeasurableSet.empty) (by simp)
  have hlam_univ : lam Set.univ = 1 := tendsto_nhds_unique (hlam_tend MeasurableSet.univ)
    (by have h1 : (fun n ↦ (μ n).real Set.univ) = fun _ ↦ 1 :=
          funext fun n ↦ by let _ := hprob n; simp
        rw [h1]; exact tendsto_const_nhds)
  have hlam_add : ∀ {A B : Set Y}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      lam (A ∪ B) = lam A + lam B := fun {A B} hA hB hdisj ↦ by
    have h_eq : (fun n ↦ (μ n).real (A ∪ B)) = fun n ↦ (μ n).real A + (μ n).real B :=
      funext fun n ↦ by let _ := hprob n; exact measureReal_union hdisj hB
    have ht := (hlam_tend hA).add (hlam_tend hB)
    rw [← h_eq] at ht; exact tendsto_nhds_unique (hlam_tend (hA.union hB)) ht
  have hlam_sub : ∀ {A : Set Y}, MeasurableSet A → ∀ n,
      (μ n).real A - lam A ≤ r n / 2 ∧ lam A - (μ n).real A ≤ r n / 2 := fun {A} hA n ↦ by
    let _ := hprob n
    refine ⟨le_of_tendsto (tendsto_const_nhds.sub (hlam_tend hA)) ?_,
        le_of_tendsto ((hlam_tend hA).sub tendsto_const_nhds) ?_⟩ <;>
      filter_upwards [eventually_ge_atTop n] with m hm <;> let _ := hprob m
    · exact (measureReal_sub_le_half_tvDist hA).trans
        (div_le_div_of_nonneg_right (hcauchy n m hm) zero_le_two)
    · have htv : tvDist (μ m) (μ n) ≤ r n := by rw [tvDist_comm]; exact hcauchy n m hm
      exact (measureReal_sub_le_half_tvDist hA).trans (div_le_div_of_nonneg_right htv zero_le_two)
  have hlam_iUnion : ∀ ⦃s : ℕ → Set Y⦄ (hs : ∀ i, MeasurableSet (s i)),
      Pairwise (Function.onFun Disjoint s) →
      ENNReal.ofReal (lam (⋃ i, s i)) = ∑' i, ENNReal.ofReal (lam (s i)) := by
    intro s hs hdisj
    have hm_range : ∀ M : ℕ, MeasurableSet (⋃ i ∈ Finset.range M, s i) := fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hs _
    have h_fin : ∀ M : ℕ,
        lam (⋃ i ∈ Finset.range M, s i) = ∑ i ∈ Finset.range M, lam (s i) := fun M ↦ by
      induction M with
      | zero => simp [hlam_empty]
      | succ M ih =>
        have hd : Disjoint (⋃ i ∈ Finset.range M, s i) (s M) :=
          Set.disjoint_iUnion_left.2 fun _ ↦ Set.disjoint_iUnion_left.2 fun hi ↦
            hdisj (Finset.mem_range.1 hi).ne
        conv_lhs => rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
        rw [hlam_add (hm_range M) (hs M) hd, ih, Finset.sum_range_succ]
    have h_split : ∀ K : ℕ,
        lam (⋃ i, s i) = (∑ i ∈ Finset.range K, lam (s i)) + lam (⋃ i, s (K + i)) := fun K ↦ by
      rw [iUnion_eq_biUnion_range_union_shift s K, hlam_add (hm_range K)
        (MeasurableSet.iUnion fun i ↦ hs (K + i)) (disjoint_biUnion_range_shift hdisj K), h_fin K]
    have h_tail_tend : Tendsto (fun K : ℕ ↦ lam (⋃ i, s (K + i))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hr_tend.eventually (gt_mem_nhds hε))
      let _ := hprob N
      have hhas_μ : HasSum (fun i ↦ (μ N).real (s i)) ((μ N).real (⋃ i, s i)) := by
        have hsum_enn := measure_iUnion (μ := μ N) hdisj hs
        have hne_top : (∑' i, μ N (s i)) ≠ ⊤ := by rw [← hsum_enn]; exact measure_ne_top (μ N) _
        refine (ENNReal.summable_toReal hne_top).hasSum_iff.2 ?_
        rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top (μ N) (s i)), ← hsum_enn,
          measureReal_def]
      have h_μ_tend : Tendsto (fun K : ℕ ↦ (μ N).real (⋃ i, s (K + i))) atTop (𝓝 0) := by
        have ht := (tendsto_const_nhds (x := (μ N).real (⋃ i, s i))).sub
          hhas_μ.tendsto_sum_nat
        simp only [sub_self] at ht
        refine ht.congr fun K ↦ ?_
        have h1 : (μ N).real (⋃ i, s i) =
            (∑ i ∈ Finset.range K, (μ N).real (s i)) + (μ N).real (⋃ i, s (K + i)) := by
          rw [iUnion_eq_biUnion_range_union_shift s K,
            measureReal_union (disjoint_biUnion_range_shift hdisj K)
              (MeasurableSet.iUnion fun i ↦ hs (K + i))
              (measure_ne_top (μ N) _) (measure_ne_top (μ N) _),
            measureReal_biUnion_finset (s := Finset.range K) (f := s)
              (fun _ _ _ _ hij ↦ hdisj hij) (fun i _ ↦ hs i) (fun _ _ ↦ measure_ne_top (μ N) _)]
        linarith
      obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 h_μ_tend) (ε - r N) (sub_pos.2 (hN N le_rfl))
      refine ⟨K₀, fun K hK ↦ ?_⟩
      have hmK : MeasurableSet (⋃ i, s (K + i)) := MeasurableSet.iUnion fun i ↦ hs (K + i)
      have hμ_lt : (μ N).real (⋃ i, s (K + i)) < ε - r N := by
        have hK' := hK₀ K hK
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hK'
      have hlam_le := (hlam_sub hmK N).2; have h_rn := hr_nonneg N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam_nonneg hmK)]; linarith
    have h_part_tend : Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range K, lam (s i))
        atTop (𝓝 (lam (⋃ i, s i))) := by
      have ht := (tendsto_const_nhds (x := lam (⋃ i, s i))).sub h_tail_tend
      simp only [sub_zero] at ht
      exact ht.congr fun K ↦ by linarith [h_split K]
    have hhas : HasSum (fun i ↦ lam (s i)) (lam (⋃ i, s i)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hlam_nonneg (hs i)) _).2 h_part_tend
    rw [← hhas.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hlam_nonneg (hs i)) hhas.summable
  let π : Measure Y := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (lam A))
    (by simp [hlam_empty]) hlam_iUnion
  have hπ_apply : ∀ A : Set Y, MeasurableSet A → π A = ENNReal.ofReal (lam A) :=
    fun A hA ↦ Measure.ofMeasurable_apply A hA
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [hπ_apply _ MeasurableSet.univ, hlam_univ]; simp⟩
  refine ⟨π, hπ_prob, fun n ↦ ?_⟩
  let _ := hprob n
  have h_ev : ∀ A, MeasurableSet A → μ n A ≤ π A + ENNReal.ofReal (r n / 2) := fun A hA ↦ by
    have h1 : (μ n).real A ≤ lam A + r n / 2 := by linarith [(hlam_sub hA n).1]
    calc μ n A = ENNReal.ofReal ((μ n).real A) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μ n) A)]
      _ ≤ ENNReal.ofReal (lam A + r n / 2) := ENNReal.ofReal_le_ofReal h1
      _ = π A + ENNReal.ofReal (r n / 2) := by
          rw [ENNReal.ofReal_add (hlam_nonneg hA) (div_nonneg (hr_nonneg n) zero_le_two),
            hπ_apply A hA]
  have hed : etvDist (μ n) π ≤ ENNReal.ofReal (r n) :=
    calc etvDist (μ n) π ≤ 2 * ENNReal.ofReal (r n / 2) :=
          (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).2 h_ev
      _ = ENNReal.ofReal (r n) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
  rw [tvDist]; exact ENNReal.toReal_le_of_le_ofReal (hr_nonneg n) hed

/-- **Geometric ergodicity under uniform Doeblin minorization**: if `Q : Kernel Y Y` is
uniformly minorized by `ENNReal.ofReal δ • ν` with `δ > 0`, then `Q` admits a unique invariant
probability measure `π_inv`, and for every initial probability measure `μ₀`, the `t`-step laws
`Q^{[t]} ∘ₘ μ₀` satisfy `tvDist (Q^{[t]} ∘ₘ μ₀) π_inv ≤ 2 * (1 - δ) ^ t` (hence also
`tvDist (Q^{[t + 1]} ∘ₘ μ₀) π_inv ≤ 2 * (1 - δ) ^ t` and convergence to `0`). -/
theorem exists_unique_invariant_of_doeblin {Y : Type*} [MeasurableSpace Y]
    (Q : ProbabilityTheory.Kernel Y Y) [ProbabilityTheory.IsMarkovKernel Q]
    {δ : ℝ} (hδ : 0 < δ) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hmin : ∀ y ⦃A : Set Y⦄, MeasurableSet A → ENNReal.ofReal δ * ν A ≤ Q y A) :
    ∃ π_inv : Measure Y, IsProbabilityMeasure π_inv ∧ Q ∘ₘ π_inv = π_inv ∧
      (∀ μ : Measure Y, IsProbabilityMeasure μ → Q ∘ₘ μ = μ → μ = π_inv) ∧
      ∀ (μ₀ : Measure Y) [IsProbabilityMeasure μ₀],
        (∀ t : ℕ, tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) π_inv ≤ 2 * (1 - δ) ^ t) ∧
        (∀ t : ℕ, tvDist ((fun μ ↦ Q ∘ₘ μ)^[t + 1] μ₀) π_inv ≤ 2 * (1 - δ) ^ t) ∧
        Tendsto (fun t : ℕ ↦ tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) π_inv) atTop (𝓝 0) := by
  have hδ_le : δ ≤ 1 := by
    obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν
    have h1 := hmin y₀ MeasurableSet.univ
    rw [measure_univ, mul_one, measure_univ] at h1; exact ENNReal.ofReal_le_one.1 h1
  let α : ℝ := 1 - δ
  have hα_nonneg : 0 ≤ α := sub_nonneg.2 hδ_le
  have hα_lt : α < 1 := sub_lt_self 1 hδ
  have hα_le : α ≤ 1 := hα_lt.le
  have hiter : ∀ (n : ℕ) (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      tvDist ((fun μ ↦ Q ∘ₘ μ)^[n] μ₁) ((fun μ ↦ Q ∘ₘ μ)^[n] μ₂) ≤
        α ^ n * tvDist μ₁ μ₂ := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _; simp
    | succ n ih =>
      intro μ₁ μ₂ _ _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have := iterate_isProbabilityMeasure_comp Q μ₁ n
      have := iterate_isProbabilityMeasure_comp Q μ₂ n
      calc tvDist (Q ∘ₘ ((fun μ ↦ Q ∘ₘ μ)^[n] μ₁)) (Q ∘ₘ ((fun μ ↦ Q ∘ₘ μ)^[n] μ₂))
          ≤ α * tvDist ((fun μ ↦ Q ∘ₘ μ)^[n] μ₁) ((fun μ ↦ Q ∘ₘ μ)^[n] μ₂) :=
            tvDist_comp_le_one_sub_mul_of_minorized Q hδ.le hmin _ _
        _ ≤ α * (α ^ n * tvDist μ₁ μ₂) := mul_le_mul_of_nonneg_left (ih μ₁ μ₂) hα_nonneg
        _ = α ^ (n + 1) * tvDist μ₁ μ₂ := by ring
  have hcauchy : ∀ n m, n ≤ m →
      tvDist ((fun μ ↦ Q ∘ₘ μ)^[n] ν) ((fun μ ↦ Q ∘ₘ μ)^[m] ν) ≤ 2 * α ^ n := fun n m hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Function.iterate_add_apply]
    have := iterate_isProbabilityMeasure_comp Q ν k
    calc tvDist ((fun μ ↦ Q ∘ₘ μ)^[n] ν) ((fun μ ↦ Q ∘ₘ μ)^[n] ((fun μ ↦ Q ∘ₘ μ)^[k] ν))
        ≤ α ^ n * tvDist ν ((fun μ ↦ Q ∘ₘ μ)^[k] ν) := hiter n ν _
      _ ≤ α ^ n * 2 := mul_le_mul_of_nonneg_left
          (tvDist_le_two_of_isProbabilityMeasure _ _) (pow_nonneg hα_nonneg n)
      _ = 2 * α ^ n := by ring
  have hr_tend : Tendsto (fun n : ℕ ↦ 2 * α ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nonneg hα_lt).const_mul 2
  obtain ⟨π_inv, hπ_prob, hπ_bound⟩ := exists_tvDist_limit_of_geometric
    (fun n ↦ (fun μ ↦ Q ∘ₘ μ)^[n] ν) (fun n ↦ iterate_isProbabilityMeasure_comp Q ν n)
    (fun n ↦ mul_nonneg zero_le_two (pow_nonneg hα_nonneg n)) hr_tend hcauchy
  have hinv : Q ∘ₘ π_inv = π_inv := by
    rw [← tvDist_eq_zero_iff]
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nonneg hα_lt).const_mul 4)
      fun n ↦ ?_) tvDist_nonneg
    have := iterate_isProbabilityMeasure_comp Q ν n
    have := iterate_isProbabilityMeasure_comp Q ν (n + 1)
    have h1 : tvDist (Q ∘ₘ π_inv) ((fun μ ↦ Q ∘ₘ μ)^[n + 1] ν) ≤ α * (2 * α ^ n) := by
      rw [Function.iterate_succ_apply']
      exact (tvDist_comp_le_one_sub_mul_of_minorized Q hδ.le hmin π_inv _).trans
        (mul_le_mul_of_nonneg_left (by rw [tvDist_comm]; exact hπ_bound n) hα_nonneg)
    have h2 : tvDist ((fun μ ↦ Q ∘ₘ μ)^[n + 1] ν) π_inv ≤ 2 * α ^ n :=
      (hπ_bound (n + 1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hα_nonneg hα_le (Nat.le_succ n)) zero_le_two)
    calc tvDist (Q ∘ₘ π_inv) π_inv
        ≤ tvDist (Q ∘ₘ π_inv) ((fun μ ↦ Q ∘ₘ μ)^[n + 1] ν) +
            tvDist ((fun μ ↦ Q ∘ₘ μ)^[n + 1] ν) π_inv := tvDist_triangle _ _ _
      _ ≤ α * (2 * α ^ n) + 2 * α ^ n := add_le_add h1 h2
      _ ≤ 1 * (2 * α ^ n) + 2 * α ^ n := by gcongr
      _ = 4 * α ^ n := by ring
  have hiter_fixed : ∀ {ξ : Measure Y}, Q ∘ₘ ξ = ξ → ∀ t : ℕ, (fun μ ↦ Q ∘ₘ μ)^[t] ξ = ξ :=
    fun hξ t ↦ by
      induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hξ]
  have hconv : ∀ (μ₀ : Measure Y) [IsProbabilityMeasure μ₀] (t : ℕ),
      tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) π_inv ≤ 2 * α ^ t := fun μ₀ _ t ↦
    calc tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) π_inv
        = tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) ((fun μ ↦ Q ∘ₘ μ)^[t] π_inv) := by
          rw [hiter_fixed hinv t]
      _ ≤ α ^ t * tvDist μ₀ π_inv := hiter t μ₀ π_inv
      _ ≤ α ^ t * 2 := mul_le_mul_of_nonneg_left (tvDist_le_two_of_isProbabilityMeasure μ₀ π_inv)
          (pow_nonneg hα_nonneg t)
      _ = 2 * α ^ t := by ring
  have huniq : ∀ μ : Measure Y, IsProbabilityMeasure μ → Q ∘ₘ μ = μ → μ = π_inv :=
    fun μ _ hμ_inv ↦ tvDist_eq_zero_iff.1 (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hr_tend fun t ↦ by
        simpa only [hiter_fixed hμ_inv t] using hconv μ t) tvDist_nonneg)
  exact ⟨π_inv, hπ_prob, hinv, huniq, fun μ₀ _ ↦ ⟨hconv μ₀, fun t ↦ (hconv μ₀ (t + 1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα_nonneg hα_le (Nat.le_succ t))
      zero_le_two), squeeze_zero (fun _ ↦ tvDist_nonneg) (hconv μ₀) hr_tend⟩⟩

section TeamState

variable {N : ℕ} [NeZero N] {X U W W₀ : Type*}
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
  (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  (γ : ProbabilityTheory.Kernel (Fin N → X) (Fin N → U))

/-- Vector state Markov kernel of the $N$-agent team under a stationary team policy kernel
$\gamma : \mathbb{X}^N \to \mathcal{P}(\mathbb{U}^N)$. -/
def teamStateKernel : ProbabilityTheory.Kernel (Fin N → X) (Fin N → X) :=
  (vectorKernel Pw P0 f hf) ∘ₖ (ProbabilityTheory.Kernel.id ×ₖ γ)

/-- Definitional formula for `teamStateKernel`. -/
theorem teamStateKernel_def :
    teamStateKernel Pw P0 f hf γ =
      (vectorKernel Pw P0 f hf) ∘ₖ (ProbabilityTheory.Kernel.id ×ₖ γ) := by rfl

/-- Evaluation formula for `teamStateKernel`. -/
@[simp, grind =]
theorem teamStateKernel_apply (x : Fin N → X) :
    teamStateKernel Pw P0 f hf γ x =
      ((vectorKernel Pw P0 f hf) ∘ₖ (ProbabilityTheory.Kernel.id ×ₖ γ)) x := by rfl

/-- `teamStateKernel Pw P0 f hf γ` is a Markov kernel whenever `γ` is a Markov kernel. -/
instance isMarkovKernel_teamStateKernel [ProbabilityTheory.IsMarkovKernel γ] :
    ProbabilityTheory.IsMarkovKernel (teamStateKernel Pw P0 f hf γ) where
  isProbabilityMeasure x := by
    rw [teamStateKernel_apply]; exact ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure x

/-- Uniform Doeblin minorization of `teamStateKernel` under `MinorizationAssumption`. -/
theorem teamStateKernel_minorized [Nonempty U]
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    [ProbabilityTheory.IsMarkovKernel γ]
    (x : Fin N → X) {A : Set (Fin N → X)} (hA : MeasurableSet A) :
    ENNReal.ofReal (finiteMinorizationConstant P0 π B N) *
        (Measure.pi fun _ : Fin N ↦ (π Set.univ)⁻¹ • π) A ≤
      teamStateKernel Pw P0 f hf γ x A := by
  have hvec := isMinorizedTransition_vectorKernel (N := N) Pw P0 f hf hMin
  rw [teamStateKernel_apply, ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
    ProbabilityTheory.Kernel.lintegral_id_prod ((vectorKernel Pw P0 f hf).measurable_coe hA),
    ← mul_one (_ * _), ← measure_univ (μ := γ x), ← lintegral_const]
  exact lintegral_mono fun u ↦ hvec.le_apply x (Set.mem_univ u) hA

/-- **Remark `cauchy_tv` (step contraction)**: under `MinorizationAssumption`, `teamStateKernel`
contracts `MeasureTheory.tvDist` by `1 - finiteMinorizationConstant P0 π B N`. -/
theorem teamStateKernel_tvDist_contraction [Nonempty U]
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    [ProbabilityTheory.IsMarkovKernel γ]
    (μ₁ μ₂ : Measure (Fin N → X)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist (teamStateKernel Pw P0 f hf γ ∘ₘ μ₁) (teamStateKernel Pw P0 f hf γ ∘ₘ μ₂) ≤
      (1 - finiteMinorizationConstant P0 π B N) * tvDist μ₁ μ₂ := by
  have : IsProbabilityMeasure ((π Set.univ)⁻¹ • π) := isProbabilityMeasure_inv_smul_pi hMin
  exact tvDist_comp_le_one_sub_mul_of_minorized (teamStateKernel Pw P0 f hf γ)
    (finiteMinorizationConstant_pos hMin N).1.le
    (fun x _ hA ↦ teamStateKernel_minorized Pw P0 f hf γ hMin x hA) μ₁ μ₂

/-- **Remark `cauchy_tv` (geometric ergodicity)**: under `MinorizationAssumption`, the
$N$-agent vector state Markov chain under any stationary team policy `γ` admits a unique
invariant probability measure `π^γ` and converges to `π^γ` in `tvDist` at geometric rate
`α_N = 1 - finiteMinorizationConstant P0 π B N < 1`. -/
theorem teamStateKernel_geometric_ergodicity [Nonempty U]
    {π : Measure X} {B : Set W₀} (hMin : MinorizationAssumption Pw P0 f π B)
    [ProbabilityTheory.IsMarkovKernel γ] :
    let Q := teamStateKernel Pw P0 f hf γ
    let α := 1 - finiteMinorizationConstant P0 π B N
    ∃ πγ : Measure (Fin N → X), IsProbabilityMeasure πγ ∧ Q ∘ₘ πγ = πγ ∧
      (∀ μ : Measure (Fin N → X), IsProbabilityMeasure μ → Q ∘ₘ μ = μ → μ = πγ) ∧
      ∀ (μ₀ : Measure (Fin N → X)) [IsProbabilityMeasure μ₀],
        (∀ t : ℕ, tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) πγ ≤ 2 * α ^ t) ∧
        (∀ t : ℕ, tvDist ((fun μ ↦ Q ∘ₘ μ)^[t + 1] μ₀) πγ ≤ 2 * α ^ t) ∧
        Tendsto (fun t : ℕ ↦ tvDist ((fun μ ↦ Q ∘ₘ μ)^[t] μ₀) πγ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ((π Set.univ)⁻¹ • π) := isProbabilityMeasure_inv_smul_pi hMin
  exact exists_unique_invariant_of_doeblin (teamStateKernel Pw P0 f hf γ)
    (finiteMinorizationConstant_pos hMin N).1
    (fun x _ hA ↦ teamStateKernel_minorized Pw P0 f hf γ hMin x hA)

end TeamState

section CautionRemark

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
  (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- **Section 3.1**: if `infMeasureFlow` is constant in `w₀` at two
state-action pairs `(μ, Θ)` and `(μ', Θ')` with distinct target measures `ν₁ ≠ ν₂`, then the
infinite-population transition laws satisfy `tvDist = 2`, so Eq. fails for
every `α < 1`. -/
theorem tvDist_infTransitionKernel_eq_two_of_const_flow
    {μ μ' : TauCeti.WassersteinSpace 1 X} {Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)}
    {ν₁ ν₂ : TauCeti.WassersteinSpace 1 X}
    (h₁ : infMeasureFlow Pw f hf μ Θ = fun _ ↦ ν₁)
    (h₂ : infMeasureFlow Pw f hf μ' Θ' = fun _ ↦ ν₂) (hne : ν₁ ≠ ν₂) :
    tvDist (infTransitionKernel Pw P0 f hf (μ, Θ))
      (infTransitionKernel Pw P0 f hf (μ', Θ')) = 2 := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  rw [infTransitionKernel_apply, infTransitionKernel_apply, h₁, h₂, Measure.map_const,
    Measure.map_const, measure_univ, one_smul, one_smul, tvDist_dirac_left, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton ν₁),
    Set.indicator_of_notMem (by simp [hne.symm]), ENNReal.toReal_zero, sub_zero, mul_one]

/-- **Section 3.1 (`\label{caution_remark}`, no common noise)**: when `W₀` is a subsingleton
(deterministic measure flow), any two `(μ, Θ)` and `(μ', Θ')` with distinct image measures
satisfy `tvDist (infTransitionKernel ... (μ, Θ)) (infTransitionKernel ... (μ', Θ')) = 2`. -/
theorem tvDist_infTransitionKernel_eq_two_of_no_common_noise [Subsingleton W₀]
    {μ μ' : TauCeti.WassersteinSpace 1 X} {Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)}
    (hne : ∃ w₀ : W₀, infMeasureFlow Pw f hf μ Θ w₀ ≠ infMeasureFlow Pw f hf μ' Θ' w₀) :
    tvDist (infTransitionKernel Pw P0 f hf (μ, Θ))
      (infTransitionKernel Pw P0 f hf (μ', Θ')) = 2 := by
  obtain ⟨w₀, hw₀⟩ := hne
  exact tvDist_infTransitionKernel_eq_two_of_const_flow Pw P0 f hf
    (funext fun w ↦ by rw [Subsingleton.elim w w₀])
    (funext fun w ↦ by rw [Subsingleton.elim w w₀]) hw₀

/-- **Section 3.1 (`\label{caution_remark}`, Eq. `\label{erg_cont}` under common-noise reset)**:
if `agentKernel Pw f x u μ w₀ = π` for a probability measure `π` whenever `w₀ ∈ B`, then
`tvDist (infTransitionKernel ... (μ, Θ)) (infTransitionKernel ... (μ', Θ')) ≤ 2 * (1 - P0.real B)`
uniformly in `(μ, Θ)` and `(μ', Θ')`. -/
theorem tvDist_infTransitionKernel_le_of_commonNoise_reset
    (π : Measure X) [IsProbabilityMeasure π] {B : Set W₀} (hB_meas : MeasurableSet B)
    (hReset : ∀ x u μ w₀, w₀ ∈ B → agentKernel Pw f x u μ w₀ = π)
    (μ μ' : TauCeti.WassersteinSpace 1 X) (Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)) :
    tvDist (infTransitionKernel Pw P0 f hf (μ, Θ))
      (infTransitionKernel Pw P0 f hf (μ', Θ')) ≤ 2 * (1 - P0.real B) := by
  let πW : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨π, inferInstance⟩
      (hasFiniteMoment_of_compactSpace ENNReal.one_ne_top _)
  have hπW : ((πW : ProbabilityMeasure X) : Measure X) = π :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hflow : ∀ ν Ξ w₀, w₀ ∈ B → infMeasureFlow Pw f hf ν Ξ w₀ = πW := fun ν Ξ w₀ hw₀ ↦ by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext fun s hs ↦ ?_
    rw [infMeasureFlow_def, infMeasureFlowMeasure_apply Pw f hf ν Ξ w₀ hs, hπW]
    simp only [show ∀ z : U × X, agentKernel Pw f z.2 z.1 ν w₀ s = π s from
      fun z ↦ by rw [hReset z.2 z.1 ν w₀ hw₀], lintegral_const, measure_univ, mul_one]
  have hminor : ∀ ν Ξ, ENNReal.ofReal (P0.real B) • Measure.dirac πW ≤
      infTransitionKernel Pw P0 f hf (ν, Ξ) := fun ν Ξ ↦
    Measure.le_iff.2 fun S hS ↦ by
      rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, ofReal_measureReal,
        infTransitionKernel_apply,
        Measure.map_apply (measurable_infMeasureFlow_apply Pw hf ν Ξ) hS]
      by_cases hπ : πW ∈ S
      · rw [Set.indicator_of_mem hπ, Pi.one_apply, mul_one]
        have hsub : (infMeasureFlow Pw f hf ν Ξ) ⁻¹' S ∩ B = B :=
          Set.inter_eq_right.2 fun w₀ hw₀ ↦ by
            simp only [Set.mem_preimage, hflow ν Ξ w₀ hw₀]; exact hπ
        calc P0 B = (P0.restrict B) ((infMeasureFlow Pw f hf ν Ξ) ⁻¹' S) := by
              rw [Measure.restrict_apply' hB_meas, hsub]
          _ ≤ P0 ((infMeasureFlow Pw f hf ν Ξ) ⁻¹' S) := Measure.restrict_apply_le _ _
      · rw [Set.indicator_of_notMem hπ, mul_zero]; exact zero_le
  exact tvDist_le_two_mul_one_sub_of_smul_le ENNReal.toReal_nonneg (hminor μ Θ) (hminor μ' Θ')

end CautionRemark

end LargePopulationAndTV

end Papers.arxiv_2309_11744
