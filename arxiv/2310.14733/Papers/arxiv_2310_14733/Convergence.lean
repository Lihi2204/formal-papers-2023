module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Papers.arxiv_2310_14733.LipschitzAlgebra
public import Papers.arxiv_2310_14733.MetricGroup
public import Papers.arxiv_2310_14733.OrderUnit
public import Papers.arxiv_2310_14733.QuantumMetric
public import Papers.arxiv_2310_14733.SelfAdjointOp
public import Papers.arxiv_2310_14733.SpectralTruncation
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Irreducible

/-!
# Gromov–Hausdorff Convergence of Spectral Truncation State Spaces

This module formalizes under standard Lean axioms the culminating Gromov–Hausdorff convergence
theorem for spectral truncations of compact bi-invariant metric groups, following Section 4 of
Gaudillot–Estrada and van Suijlekom (`arXiv:2310.14733`).

Given a compact bi-invariant metric group `G` and a finite subset `Λ` of its unitary dual `Ĝ`, a
Borel probability measure `μ` on `G` is *liftable* to `TruncatedAlgebra G Λ` (`IsLiftable G Λ μ`)
when its integration state `measureState μ` lies in the range of the injective state pullback
`(truncCompressionHom G Λ).pullbackState`. Any liftable measure admits a unique lifted state
`liftedState hμ`, forces `Λ` to be nonempty (`IsLiftable.nonempty`), and satisfies coherent
compatibility `liftedState (hμ.mono hΛ) = (truncTransitionHom G hΛ).pullbackState (liftedState hμ)`
under inclusions `Λ₀ ⊆ Λ`.

For each liftable measure `μ` at cutoff `Λ`, we construct the reverse quantum metric morphism
`reverseQuantumMetricHom hμ : QuantumMetricHom (TruncatedAlgebra G Λ) (LipschitzAlgebra G)`
sending `T` to `g ↦ liftedState hμ (truncRightAction G Λ g T)`, prove the convolution and Fubini
approximation estimates for `reverseQuantumMetricHom hμ ∘ truncCompressionQuantumMetricHom G Λ` and
`truncCompressionQuantumMetricHom G Λ ∘ reverseQuantumMetricHom hμ`, and deduce the
Gromov–Hausdorff upper bound
`ghDist (StateSpace (TruncatedAlgebra G Λ)) (StateSpace (LipschitzAlgebra G)) ≤ ∫ x, dist 1 x dμ`.

Next, using the Kadison–Ringrose weak-* density criterion and the Rayleigh density identity on
Peter–Weyl subspaces, we prove that the convex set `liftableStateSet G` of all liftable states is
weak-* dense in `State (LipschitzAlgebra G)` (`dense_liftableStateSet`), and likewise
`liftableMeasureSet G` is weakly dense in `ProbabilityMeasure G` (`dense_liftableMeasureSet`).
Approximating the Dirac mass at the identity yields liftable measures with arbitrarily small first
moment `∫ x, dist 1 x dμ ≤ ε` (`exists_isLiftable_integral_dist_le`).

Finally, we organize nonempty finite subsets of the unitary dual as a directed semilattice
`NonemptyIrrepFinset G` (inhabited via the trivial one-dimensional representation
`trivialIrrepClass G`, ensuring `(Filter.atTop : Filter (NonemptyIrrepFinset G)).NeBot`), prove the
net convergence `StateSpace (TruncatedAlgebra G Λ.1) → StateSpace (LipschitzAlgebra G)` in
`GromovHausdorff.GHSpace` (`tendsto_truncatedStateSpace_toGHSpace`) and to the `1`-Wasserstein
space `TauCeti.WassersteinSpace 1 G` (`tendsto_truncatedStateSpace_toGHSpace_wasserstein`), and
specialize unconditionally to both the abelian circle group `CircleMetricGroup T` (`U(1)`) and the
infinite non-abelian unitary Lie group `U2Group` (`U(2)`).

## Main declarations

* `Papers.arxiv_2310_14733.IsLiftable`, `Papers.arxiv_2310_14733.liftedState`,
  `Papers.arxiv_2310_14733.liftedStateSpace`, `Papers.arxiv_2310_14733.IsLiftable.mono`,
  `Papers.arxiv_2310_14733.liftedState_mono`: liftable Borel probability measures, their unique
  lifted states, nonemptiness of `Λ`, and coherent transition compatibility across `Λ₀ ⊆ Λ`.
* `Papers.arxiv_2310_14733.reverseOrderUnitHom`,
  `Papers.arxiv_2310_14733.reverseQuantumMetricHom`,
  `Papers.arxiv_2310_14733.norm_reverseQuantumMetricHom_comp_truncCompression_sub_le`,
  `Papers.arxiv_2310_14733.norm_truncCompression_comp_reverseQuantumMetricHom_sub_le`,
  `Papers.arxiv_2310_14733.ghDist_truncatedStateSpace_le_integral_dist`: the reverse quantum
  metric morphism `υ_Λ^μ`, both `C¹`-approximate order-isomorphism bounds, and the
  Gromov–Hausdorff distance estimate in terms of `∫ x, dist 1 x dμ`.
* `Papers.arxiv_2310_14733.liftableStateSet`, `Papers.arxiv_2310_14733.liftableMeasureSet`,
  `Papers.arxiv_2310_14733.dense_liftableStateSet`,
  `Papers.arxiv_2310_14733.dense_liftableMeasureSet`,
  `Papers.arxiv_2310_14733.exists_isLiftable_integral_dist_le`: weak-* density of liftable
  states and Dirac first-moment approximation.
* `Papers.arxiv_2310_14733.trivialIrrepModel`, `Papers.arxiv_2310_14733.trivialIrrepClass`,
  `Papers.arxiv_2310_14733.NonemptyIrrepFinset`,
  `Papers.arxiv_2310_14733.atTop_neBot_nonemptyIrrepFinset`,
  `Papers.arxiv_2310_14733.exists_nonemptyIrrepFinset_ghDist_le`,
  `Papers.arxiv_2310_14733.tendsto_ghDist_truncatedStateSpace_zero`,
  `Papers.arxiv_2310_14733.tendsto_truncatedStateSpace_toGHSpace`: directed net of nonempty
  spectral truncations and Gromov–Hausdorff convergence of truncated state spaces.
* `Papers.arxiv_2310_14733.tendsto_circle_truncatedStateSpace_toGHSpace`,
  `Papers.arxiv_2310_14733.tendsto_u2Group_truncatedStateSpace_toGHSpace`,
  `Papers.arxiv_2310_14733.u2Group_convergence_nonvacuity`: concrete abelian `U(1)` and infinite
  non-abelian `U(2)` convergence specializations.
* `Papers.arxiv_2310_14733.representativeSubmodule_real_le_lipschitzSubalgebra`,
  `Papers.arxiv_2310_14733.re_mem_lipschitzSubalgebra_of_mem_representativeSubmodule`,
  `Papers.arxiv_2310_14733.biOpLipENorm_mulSelfAdjoint_lt_top_of_mem_representativeSubmodule`:
  Lip-norm regularity on the linear span of coordinate elements of all finite-dimensional
  representations (Section 3.1, Remark 10).

## Source correspondence

* Section 3.1, Remark 10 (`\label{rem:casimir}`, `main.tex`, line 271):
  `representativeSubmodule_real_le_lipschitzSubalgebra`,
  `re_mem_lipschitzSubalgebra_of_mem_representativeSubmodule`,
  `im_mem_lipschitzSubalgebra_of_mem_representativeSubmodule`,
  `biOpLipENorm_mulSelfAdjoint_lt_top_of_mem_representativeSubmodule`.
* Section 4, Remark 11 and Definition 12 (`main.tex`, lines 280–286): `IsLiftable`, `liftedState`,
  `liftedStateSpace`, `existsUnique_pullbackState_eq_measureState`, `IsLiftable.nonempty`.
* Section 4, Remark 13 (`main.tex`, lines 288–290): `IsLiftable.mono`, `liftedState_mono`.
* Section 4, Proposition 14 (`\label{estimation}`, `main.tex`, lines 292–327):
  `reverseOrderUnitHom`, `reverseQuantumMetricHom`,
  `reverseQuantumMetricHom_truncCompressionQuantumMetricHom_apply`,
  `norm_reverseQuantumMetricHom_comp_truncCompression_sub_le`,
  `norm_truncCompression_comp_reverseQuantumMetricHom_sub_le`,
  `ghDist_truncatedStateSpace_le_integral_dist`.
* Section 4, Proposition 15 and Equation `\label{eq:dirac-eps}` (`main.tex`,
  lines 331–350): `liftableStateSet`, `liftableMeasureSet`, `convex_toWeakDual_liftableStateSet`,
  `norm_eq_sSup_liftableStateSet`, `dense_liftableStateSet`, `dense_liftableMeasureSet`,
  `exists_isLiftable_integral_dist_le`.
* Section 4, Theorem 16 (`\label{thm}`, `main.tex`, lines 354–362): `NonemptyIrrepFinset`,
  `exists_nonemptyIrrepFinset_ghDist_le`, `exists_finset_subset_ghDist_le`,
  `tendsto_ghDist_truncatedStateSpace_zero`, `tendsto_truncatedStateSpace_toGHSpace`,
  `tendsto_truncatedStateSpace_toGHSpace_wasserstein`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_14733

/-! ### Liftable Borel probability measures and coherent antecedents -/

section LiftableMeasures

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A Borel probability measure `μ` on `G` is liftable to `TruncatedAlgebra G Λ` if its
integration state `measureState μ` lies in the range of `(truncCompressionHom G Λ).pullbackState`.
-/
def IsLiftable (Λ : Finset (UnitaryDual G)) (μ : MeasureTheory.ProbabilityMeasure G) : Prop :=
  measureState μ ∈ Set.range (truncCompressionHom G Λ).pullbackState

variable {G}

/-- Definitional unfolding of `IsLiftable`. -/
lemma isLiftable_def (Λ : Finset (UnitaryDual G)) (μ : MeasureTheory.ProbabilityMeasure G) :
    IsLiftable G Λ μ ↔ measureState μ ∈ Set.range (truncCompressionHom G Λ).pullbackState := by
  rfl

/-- Characterization of `IsLiftable G Λ μ` via membership of `measureState μ` in the range of
`(truncCompressionHom G Λ).pullbackState`. -/
@[simp, grind =]
lemma isLiftable_iff {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G} :
    IsLiftable G Λ μ ↔ measureState μ ∈ Set.range (truncCompressionHom G Λ).pullbackState := by
  rfl

/-- Liftability of `μ` to `TruncatedAlgebra G Λ` is equivalent to `⟨measureState μ⟩` lying in
the range of `(truncCompressionQuantumMetricHom G Λ).stateSpaceMap`. -/
theorem isLiftable_iff_mem_range_stateSpaceMap {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} :
    IsLiftable G Λ μ ↔
      (⟨measureState μ⟩ : StateSpace (LipschitzAlgebra G)) ∈
        Set.range (truncCompressionQuantumMetricHom G Λ).stateSpaceMap := by
  rw [isLiftable_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨σ⟩, StateSpace.ext ?_⟩
    rw [QuantumMetricHom.toState_stateSpaceMap, toOrderUnitHom_truncCompressionQuantumMetricHom]
    exact hσ
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.toState, ?_⟩
    have h1 := congrArg StateSpace.toState hτ
    rwa [QuantumMetricHom.toState_stateSpaceMap,
      toOrderUnitHom_truncCompressionQuantumMetricHom] at h1

/-- Any spectral cutoff `Λ` admitting a liftable probability measure is necessarily nonempty,
since `TruncatedAlgebra G ∅` is a subsingleton and has no states. -/
theorem IsLiftable.nonempty {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G}
    (hμ : IsLiftable G Λ μ) : Λ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨σ, -⟩ := hμ
  exact IsEmpty.elim (State.instIsEmptyOfSubsingleton (A := TruncatedAlgebra G ∅)) σ

/-- Whenever `μ` is liftable to `TruncatedAlgebra G Λ`, `TruncatedAlgebra G Λ` is nontrivial. -/
theorem IsLiftable.nontrivial_truncatedAlgebra {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    Nontrivial (TruncatedAlgebra G Λ) :=
  nontrivial_truncatedAlgebra_of_nonempty hμ.nonempty

/-- Whenever `μ` is liftable to `TruncatedAlgebra G Λ`, `StateSpace (TruncatedAlgebra G Λ)` is
nonempty. -/
theorem IsLiftable.nonempty_stateSpace {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    Nonempty (StateSpace (TruncatedAlgebra G Λ)) :=
  let ⟨σ, _⟩ := hμ
  ⟨⟨σ⟩⟩

/-- The unique state on `TruncatedAlgebra G Λ` lifting a liftable Borel probability measure `μ`. -/
noncomputable def liftedState {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    State (TruncatedAlgebra G Λ) :=
  Classical.choose hμ

/-- The lifted state `liftedState hμ` viewed as a point of the metric state space
`StateSpace (TruncatedAlgebra G Λ)`. -/
noncomputable def liftedStateSpace {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    StateSpace (TruncatedAlgebra G Λ) :=
  ⟨liftedState hμ⟩

/-- Underlying state of `liftedStateSpace hμ` is `liftedState hμ`. -/
@[simp]
theorem toState_liftedStateSpace {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    (liftedStateSpace hμ).toState = liftedState hμ := by
  rfl

/-- Pulling back `liftedState hμ` along `truncCompressionHom G Λ` recovers `measureState μ`. -/
@[simp]
theorem pullbackState_liftedState {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    (truncCompressionHom G Λ).pullbackState (liftedState hμ) = measureState μ :=
  Classical.choose_spec hμ

/-- Pulling back `liftedStateSpace hμ` along `(truncCompressionQuantumMetricHom G Λ).stateSpaceMap`
recovers `⟨measureState μ⟩`. -/
@[simp]
theorem stateSpaceMap_liftedStateSpace {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    (truncCompressionQuantumMetricHom G Λ).stateSpaceMap (liftedStateSpace hμ) =
      ⟨measureState μ⟩ := by
  refine StateSpace.ext ?_
  rw [QuantumMetricHom.toState_stateSpaceMap, toOrderUnitHom_truncCompressionQuantumMetricHom,
    toState_liftedStateSpace, pullbackState_liftedState]

/-- Evaluating `liftedState hμ` on `truncCompressionHom G Λ f` integrates `f` against `μ`. -/
@[simp]
theorem liftedState_truncCompressionHom_apply {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) (f : LipschitzAlgebra G) :
    liftedState hμ (truncCompressionHom G Λ f) = ∫ x : G, f x ∂(μ : MeasureTheory.Measure G) := by
  calc
    liftedState hμ (truncCompressionHom G Λ f)
      = (truncCompressionHom G Λ).pullbackState (liftedState hμ) f := rfl
    _ = measureState μ f := DFunLike.congr_fun (pullbackState_liftedState hμ) f
    _ = ∫ x : G, f x ∂(μ : MeasureTheory.Measure G) := measureState_apply μ f

/-- Uniqueness of the lifted state: any state on `TruncatedAlgebra G Λ` whose pullback along
`truncCompressionHom G Λ` equals `measureState μ` coincides with `liftedState hμ`. -/
theorem liftedState_eq_of_pullbackState_eq {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    {σ : State (TruncatedAlgebra G Λ)}
    (hσ : (truncCompressionHom G Λ).pullbackState σ = measureState μ) :
    σ = liftedState hμ :=
  injective_pullbackState_truncCompressionHom G Λ (hσ.trans (pullbackState_liftedState hμ).symm)

/-- Unique existence of the antecedent state on `TruncatedAlgebra G Λ` lifting a liftable measure
`μ`. -/
theorem existsUnique_pullbackState_eq_measureState {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    ∃! σ : State (TruncatedAlgebra G Λ),
      (truncCompressionHom G Λ).pullbackState σ = measureState μ :=
  ⟨liftedState hμ, pullbackState_liftedState hμ,
    fun _ hσ ↦ liftedState_eq_of_pullbackState_eq hμ hσ⟩

/-- Monotonicity of liftability: if `μ` is liftable to `TruncatedAlgebra G Λ₀` and `Λ₀ ⊆ Λ`, then
`μ` is liftable to `TruncatedAlgebra G Λ`. -/
theorem IsLiftable.mono {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ₀ μ) :
    IsLiftable G Λ μ := by
  refine ⟨(truncTransitionHom G hΛ).pullbackState (liftedState hμ), ?_⟩
  ext f
  rw [OrderUnitHom.pullbackState_apply, OrderUnitHom.pullbackState_apply,
    truncTransitionHom_truncCompressionHom hΛ f, liftedState_truncCompressionHom_apply,
    measureState_apply]

/-- Coherence of lifted states across inclusions `Λ₀ ⊆ Λ`: the unique lift to `TruncatedAlgebra G Λ`
is the pullback of the lift to `TruncatedAlgebra G Λ₀` along `truncTransitionHom G hΛ`. -/
theorem liftedState_mono {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ₀ μ) :
    liftedState (hμ.mono hΛ) = (truncTransitionHom G hΛ).pullbackState (liftedState hμ) := by
  refine (liftedState_eq_of_pullbackState_eq (hμ.mono hΛ) ?_).symm
  ext f
  rw [OrderUnitHom.pullbackState_apply, OrderUnitHom.pullbackState_apply,
    truncTransitionHom_truncCompressionHom hΛ f, liftedState_truncCompressionHom_apply,
    measureState_apply]

/-- Pointwise evaluation of the coherent lifted state `liftedState (hμ.mono hΛ)` at
`T : TruncatedAlgebra G Λ`. -/
theorem liftedState_mono_apply {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ₀ μ)
    (T : TruncatedAlgebra G Λ) :
    liftedState (hμ.mono hΛ) T = liftedState hμ (truncTransitionHom G hΛ T) := by
  rw [liftedState_mono hΛ hμ, OrderUnitHom.pullbackState_apply]

/-- Metric state-space coherence across inclusions `Λ₀ ⊆ Λ`:
`liftedStateSpace (hμ.mono hΛ)` equals the pullback of `liftedStateSpace hμ` along
`(truncTransitionQuantumMetricHom G hΛ).stateSpaceMap`. -/
theorem liftedStateSpace_mono {Λ₀ Λ : Finset (UnitaryDual G)} (hΛ : Λ₀ ⊆ Λ)
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ₀ μ) :
    liftedStateSpace (hμ.mono hΛ) =
      (truncTransitionQuantumMetricHom G hΛ).stateSpaceMap (liftedStateSpace hμ) := by
  refine StateSpace.ext ?_
  rw [toState_liftedStateSpace, QuantumMetricHom.toState_stateSpaceMap,
    toOrderUnitHom_truncTransitionQuantumMetricHom, toState_liftedStateSpace,
    liftedState_mono hΛ hμ]

end LiftableMeasures

/-! ### Reverse quantum metric morphism `υ_Λ^μ` and Gromov–Hausdorff estimate -/

section ReverseMorphismAndEstimate

variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma lipschitzWith_reverseFun {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) :
    LipschitzWith (Real.toNNReal (truncatedLipSeminorm G Λ T))
      (fun g : G ↦ liftedState hμ (truncRightAction G Λ g T)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (truncatedLipSeminorm_nonneg Λ T), ← map_sub]
  exact ((liftedState hμ).abs_apply_le_norm _).trans (norm_truncRightAction_sub_le Λ T x y)

private lemma exists_lipschitzWith_reverseFun {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (⟨fun g : G ↦ liftedState hμ (truncRightAction G Λ g T),
        (lipschitzWith_reverseFun hμ T).continuous⟩ : C(G, ℝ)) :=
  ⟨Real.toNNReal (truncatedLipSeminorm G Λ T), lipschitzWith_reverseFun hμ T⟩

/-- The reverse order-unit morphism `υ_Λ^μ : TruncatedAlgebra G Λ → LipschitzAlgebra G` associated
to a liftable Borel probability measure `μ`, sending `T` to `g ↦ liftedState hμ (ρ_g T)`. -/
noncomputable def reverseOrderUnitHom {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    OrderUnitHom (TruncatedAlgebra G Λ) (LipschitzAlgebra G) :=
  OrderUnitHom.ofMapNonneg
    { toFun := fun T ↦
        ⟨⟨fun g : G ↦ liftedState hμ (truncRightAction G Λ g T),
          (lipschitzWith_reverseFun hμ T).continuous⟩,
          exists_lipschitzWith_reverseFun hμ T⟩
      map_add' := fun S T ↦ by
        ext g
        change liftedState hμ (truncRightAction G Λ g (S + T)) =
          liftedState hμ (truncRightAction G Λ g S) + liftedState hμ (truncRightAction G Λ g T)
        rw [map_add, map_add]
      map_smul' := fun r T ↦ by
        ext g
        change liftedState hμ (truncRightAction G Λ g (r • T)) =
          r * liftedState hμ (truncRightAction G Λ g T)
        rw [map_smul, map_smul, smul_eq_mul] }
    (by
      ext g
      change liftedState hμ (truncRightAction G Λ g OrderUnitSpace.orderUnit) = 1
      rw [(truncRightAction G Λ g).map_orderUnit, (liftedState hμ).map_orderUnit])
    (fun T hT g ↦ by
      change 0 ≤ liftedState hμ (truncRightAction G Λ g T)
      exact (liftedState hμ).map_nonneg ((truncRightAction G Λ g).map_nonneg hT))

/-- Definitional pointwise evaluation of `reverseOrderUnitHom hμ`. -/
lemma reverseOrderUnitHom_def {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) (g : G) :
    reverseOrderUnitHom hμ T g = liftedState hμ (truncRightAction G Λ g T) := by
  rfl

/-- Pointwise evaluation of `reverseOrderUnitHom hμ T` at `g : G`. -/
@[simp, grind =]
lemma reverseOrderUnitHom_apply {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) (g : G) :
    reverseOrderUnitHom hμ T g = liftedState hμ (truncRightAction G Λ g T) := by
  rfl

/-- Lip-norm contractivity of `reverseOrderUnitHom hμ`: `L (υ_Λ^μ T) ≤ L_Λ T`. -/
theorem lipSeminorm_reverseOrderUnitHom_le {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) :
    lipSeminorm G (reverseOrderUnitHom hμ T) ≤ truncatedLipSeminorm G Λ T := by
  refine (lipSeminorm_le_iff (truncatedLipSeminorm_nonneg Λ T)).mpr fun x y ↦ ?_
  rw [reverseOrderUnitHom_apply, reverseOrderUnitHom_apply, ← map_sub]
  exact ((liftedState hμ).abs_apply_le_norm _).trans (norm_truncRightAction_sub_le Λ T x y)

/-- The reverse quantum metric morphism `υ_Λ^μ : TruncatedAlgebra G Λ → LipschitzAlgebra G`
associated to a liftable Borel probability measure `μ`. -/
noncomputable def reverseQuantumMetricHom {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    QuantumMetricHom (TruncatedAlgebra G Λ) (LipschitzAlgebra G) where
  toOrderUnitHom := reverseOrderUnitHom hμ
  map_lipNorm_le' T := by exact lipSeminorm_reverseOrderUnitHom_le hμ T

/-- Definitional characterization of `reverseQuantumMetricHom`. -/
lemma reverseQuantumMetricHom_def {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) :
    reverseQuantumMetricHom hμ T = reverseOrderUnitHom hμ T := by
  rfl

/-- Pointwise evaluation of `reverseQuantumMetricHom hμ T` at `g : G`. -/
@[simp, grind =]
lemma reverseQuantumMetricHom_apply {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ)
    (T : TruncatedAlgebra G Λ) (g : G) :
    reverseQuantumMetricHom hμ T g = liftedState hμ (truncRightAction G Λ g T) := by
  rfl

/-- Underlying order-unit morphism of `reverseQuantumMetricHom hμ`. -/
@[simp]
theorem toOrderUnitHom_reverseQuantumMetricHom {Λ : Finset (UnitaryDual G)}
    {μ : MeasureTheory.ProbabilityMeasure G} (hμ : IsLiftable G Λ μ) :
    (reverseQuantumMetricHom hμ).toOrderUnitHom = reverseOrderUnitHom hμ := by
  rfl

/-- Convolution formula for `υ_Λ^μ (τ_Λ f)`: for every `f : LipschitzAlgebra G` and `g : G`,
`υ_Λ^μ (τ_Λ f) g = ∫ x, f (x * g) ∂μ`. -/
theorem reverseQuantumMetricHom_truncCompressionQuantumMetricHom_apply
    {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G}
    (hμ : IsLiftable G Λ μ) (f : LipschitzAlgebra G) (g : G) :
    reverseQuantumMetricHom hμ (truncCompressionQuantumMetricHom G Λ f) g =
      ∫ x : G, f (x * g) ∂(μ : MeasureTheory.Measure G) := by
  rw [reverseQuantumMetricHom_apply, truncCompressionQuantumMetricHom_apply,
    ← truncCompressionHom_lipschitzRightTranslate, liftedState_truncCompressionHom_apply]
  simp_rw [lipschitzRightTranslate_apply]

/-- First `C¹`-approximate order-isomorphism bound:
`‖υ_Λ^μ (τ_Λ f) - f‖ ≤ (∫ x, dist 1 x ∂μ) * lipSeminorm G f`. -/
theorem norm_reverseQuantumMetricHom_comp_truncCompression_sub_le
    {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G}
    (hμ : IsLiftable G Λ μ) (f : LipschitzAlgebra G) :
    ‖reverseQuantumMetricHom hμ (truncCompressionQuantumMetricHom G Λ f) - f‖ ≤
      (∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G)) * lipSeminorm G f := by
  have hdist_int : Integrable (fun x : G ↦ dist (1 : G) x) (μ : MeasureTheory.Measure G) :=
    (continuous_const.dist continuous_id).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : 0 ≤ (∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G)) * lipSeminorm G f :=
    mul_nonneg (integral_nonneg fun _ ↦ dist_nonneg) (lipSeminorm_nonneg f)
  refine (LipschitzAlgebra.norm_le hC).mpr fun g ↦ ?_
  rw [LipschitzAlgebra.sub_apply, reverseQuantumMetricHom_truncCompressionQuantumMetricHom_apply]
  have hf_int : Integrable (fun x : G ↦ f (x * g)) (μ : MeasureTheory.Measure G) :=
    (f.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : f g = ∫ _ : G, f g ∂(μ : MeasureTheory.Measure G) := by
    simp [integral_const, probReal_univ]
  have hdiff : (∫ x : G, f (x * g) ∂(μ : MeasureTheory.Measure G)) - f g =
      ∫ x : G, (f (x * g) - f g) ∂(μ : MeasureTheory.Measure G) := by
    conv_lhs => rw [hconst]
    exact (integral_sub hf_int (integrable_const (f g))).symm
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hdist_int.const_mul (lipSeminorm G f))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have hdist : dist (x * g) g = dist (1 : G) x := by
      calc
        dist (x * g) g = dist (x * g) (1 * g) := by rw [one_mul]
        _ = dist x 1 := IsBiInvariantMetric.dist_mul_right g x 1
        _ = dist (1 : G) x := dist_comm x 1
    calc
      |f (x * g) - f g| ≤ lipSeminorm G f * dist (x * g) g :=
        abs_sub_apply_le_lipSeminorm_mul f (x * g) g
      _ = lipSeminorm G f * dist (1 : G) x := by rw [hdist]
  · rw [integral_const_mul, mul_comm]

private lemma integrable_norm_sq_l2 (ψ : L2Group G) :
    Integrable (fun x : G ↦ ‖ψ x‖ ^ 2) (TauCeti.haarProb G) :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner ψ ψ)).congr
    (Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x))

/-- Second `C¹`-approximate order-isomorphism bound:
`‖τ_Λ (υ_Λ^μ T) - T‖ ≤ (∫ x, dist 1 x ∂μ) * truncatedLipSeminorm G Λ T`. -/
theorem norm_truncCompression_comp_reverseQuantumMetricHom_sub_le
    {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G}
    (hμ : IsLiftable G Λ μ) (T : TruncatedAlgebra G Λ) :
    ‖truncCompressionQuantumMetricHom G Λ (reverseQuantumMetricHom hμ T) - T‖ ≤
      (∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G)) * truncatedLipSeminorm G Λ T := by
  obtain ⟨f, hf⟩ := surjective_truncCompressionHom G Λ T
  set f_Λ : LipschitzAlgebra G := reverseQuantumMetricHom hμ T
  have hf_Λ : ∀ g : G, f_Λ g = ∫ x : G, f (x * g) ∂(μ : MeasureTheory.Measure G) := by
    intro g
    dsimp only [f_Λ]
    rw [← hf, ← truncCompressionQuantumMetricHom_apply]
    exact reverseQuantumMetricHom_truncCompressionQuantumMetricHom_apply hμ f g
  have hdist_int : Integrable (fun x : G ↦ dist (1 : G) x) (μ : MeasureTheory.Measure G) :=
    (continuous_const.dist continuous_id).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : 0 ≤ (∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G)) *
      truncatedLipSeminorm G Λ T :=
    mul_nonneg (integral_nonneg fun _ ↦ dist_nonneg) (truncatedLipSeminorm_nonneg Λ T)
  rw [truncCompressionQuantumMetricHom_apply, ← TruncatedAlgebra.norm_toOp,
    TruncatedAlgebra.toOp_sub]
  refine (BoundedSelfAdjoint.norm_le_iff_forall_abs_re_inner_le hC).mpr fun ψ ↦ ?_
  have hfirst : (⟪ψ, (truncCompressionHom G Λ f_Λ).toOp.toContinuousLinearMap ψ⟫_ℂ).re =
      ∫ x : G, (⟪ψ, (truncLeftAction G Λ x⁻¹ T).toOp.toContinuousLinearMap ψ⟫_ℂ).re
        ∂(μ : MeasureTheory.Measure G) := by
    have h1 : (⟪ψ, (truncCompressionHom G Λ f_Λ).toOp.toContinuousLinearMap ψ⟫_ℂ).re =
        ∫ g : G, f_Λ g * ‖(ψ : L2Group G) g‖ ^ 2 ∂TauCeti.haarProb G := by
      rw [toOp_truncCompressionHom, inner_tauCompression_apply, lipschitzMulHom_apply,
        toContinuousLinearMap_mulSelfAdjoint, re_inner_mulContinuousMap_self]
      rfl
    have h2 : ∫ g : G, f_Λ g * ‖(ψ : L2Group G) g‖ ^ 2 ∂TauCeti.haarProb G =
        ∫ g : G, ∫ x : G, f (x * g) * ‖(ψ : L2Group G) g‖ ^ 2
          ∂(μ : MeasureTheory.Measure G) ∂TauCeti.haarProb G := by
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [hf_Λ g, ← integral_mul_const]
    have hprod_int : Integrable
        (Function.uncurry fun g x : G ↦ f (x * g) * ‖(ψ : L2Group G) g‖ ^ 2)
        ((TauCeti.haarProb G).prod (μ : MeasureTheory.Measure G)) := by
      have hfst : Integrable (fun p : G × G ↦ ‖(ψ : L2Group G) p.1‖ ^ 2)
          ((TauCeti.haarProb G).prod (μ : MeasureTheory.Measure G)) :=
        (integrable_norm_sq_l2 (ψ : L2Group G)).comp_fst (μ : MeasureTheory.Measure G)
      have hae : AEStronglyMeasurable (fun p : G × G ↦ f (p.2 * p.1))
          ((TauCeti.haarProb G).prod (μ : MeasureTheory.Measure G)) :=
        (f.continuous.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable
      exact (hfst.bdd_mul hae (Eventually.of_forall fun p ↦ f.abs_apply_le_norm (p.2 * p.1))).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hswap := integral_integral_swap hprod_int
    rw [h1, h2, hswap]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hx_eq : ∫ g : G, f (x * g) * ‖(ψ : L2Group G) g‖ ^ 2 ∂TauCeti.haarProb G =
        ∫ g : G, (lipschitzLeftTranslate G x⁻¹ f) g * ‖(ψ : L2Group G) g‖ ^ 2
          ∂TauCeti.haarProb G := by
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [lipschitzLeftTranslate_apply, inv_inv]
    rw [hx_eq]
    calc
      ∫ g : G, (lipschitzLeftTranslate G x⁻¹ f) g * ‖(ψ : L2Group G) g‖ ^ 2 ∂TauCeti.haarProb G
        = (⟪(ψ : L2Group G),
            mulContinuousMap (lipschitzLeftTranslate G x⁻¹ f).toContinuousMap
              (ψ : L2Group G)⟫_ℂ).re := (re_inner_mulContinuousMap_self _ _).symm
      _ = (⟪ψ, (truncCompressionHom G Λ
            (lipschitzLeftTranslate G x⁻¹ f)).toOp.toContinuousLinearMap ψ⟫_ℂ).re := by
          rw [toOp_truncCompressionHom, inner_tauCompression_apply, lipschitzMulHom_apply,
            toContinuousLinearMap_mulSelfAdjoint]
      _ = (⟪ψ, (truncLeftAction G Λ x⁻¹ T).toOp.toContinuousLinearMap ψ⟫_ℂ).re := by
          rw [truncCompressionHom_lipschitzLeftTranslate, hf]
  have hcont_left : Continuous fun x : G ↦
      (⟪ψ, (truncLeftAction G Λ x⁻¹ T).toOp.toContinuousLinearMap ψ⟫_ℂ).re := by
    have hcont_op : Continuous fun x : G ↦
        (truncLeftAction G Λ x⁻¹ T).toOp.toContinuousLinearMap :=
      BoundedSelfAdjoint.isometry_toContinuousLinearMap.continuous.comp
        (TruncatedAlgebra.isometry_toOp.continuous.comp
          ((continuous_truncLeftAction_orbit Λ T).comp continuous_inv))
    exact Complex.continuous_re.comp
      (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ ψ).continuous.comp hcont_op))
  have hint_left : Integrable
      (fun x : G ↦ (⟪ψ, (truncLeftAction G Λ x⁻¹ T).toOp.toContinuousLinearMap ψ⟫_ℂ).re)
      (μ : MeasureTheory.Measure G) :=
    hcont_left.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst_T : (⟪ψ, T.toOp.toContinuousLinearMap ψ⟫_ℂ).re =
      ∫ _ : G, (⟪ψ, T.toOp.toContinuousLinearMap ψ⟫_ℂ).re ∂(μ : MeasureTheory.Measure G) := by
    simp [integral_const, probReal_univ]
  have hsub_int : (⟪ψ, (truncCompressionHom G Λ f_Λ).toOp.toContinuousLinearMap ψ⟫_ℂ).re -
      (⟪ψ, T.toOp.toContinuousLinearMap ψ⟫_ℂ).re =
      ∫ x : G, (⟪ψ, (truncLeftAction G Λ x⁻¹ T - T).toOp.toContinuousLinearMap ψ⟫_ℂ).re
        ∂(μ : MeasureTheory.Measure G) := by
    rw [hfirst]
    conv_lhs => rhs; rw [hconst_T]
    rw [← integral_sub hint_left (integrable_const _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TruncatedAlgebra.toOp_sub, BoundedSelfAdjoint.toContinuousLinearMap_sub, sub_apply,
      inner_sub_right, Complex.sub_re]
  have hinner_sub :
      (⟪ψ, ((truncCompressionHom G Λ f_Λ).toOp - T.toOp).toContinuousLinearMap ψ⟫_ℂ).re =
        (⟪ψ, (truncCompressionHom G Λ f_Λ).toOp.toContinuousLinearMap ψ⟫_ℂ).re -
          (⟪ψ, T.toOp.toContinuousLinearMap ψ⟫_ℂ).re := by
    rw [BoundedSelfAdjoint.toContinuousLinearMap_sub, sub_apply, inner_sub_right, Complex.sub_re]
  rw [hinner_sub, hsub_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hdist_int.const_mul (truncatedLipSeminorm G Λ T)).mul_const (‖ψ‖ ^ 2))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have hnorm_diff : ‖truncLeftAction G Λ x⁻¹ T - T‖ ≤
        truncatedLipSeminorm G Λ T * dist (1 : G) x := by
      have hstep := norm_truncLeftAction_sub_le Λ T x⁻¹ (1 : G)
      rw [truncLeftAction_one, OrderUnitHom.id_apply, dist_inv_one] at hstep
      exact hstep
    calc
      |(⟪ψ, (truncLeftAction G Λ x⁻¹ T - T).toOp.toContinuousLinearMap ψ⟫_ℂ).re|
        ≤ ‖⟪ψ, (truncLeftAction G Λ x⁻¹ T - T).toOp.toContinuousLinearMap ψ⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖(truncLeftAction G Λ x⁻¹ T - T).toOp.toContinuousLinearMap ψ‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖truncLeftAction G Λ x⁻¹ T - T‖ * ‖ψ‖) := by
          gcongr
          exact (truncLeftAction G Λ x⁻¹ T - T).toOp.toContinuousLinearMap.le_opNorm ψ
      _ = ‖truncLeftAction G Λ x⁻¹ T - T‖ * ‖ψ‖ ^ 2 := by ring
      _ ≤ (truncatedLipSeminorm G Λ T * dist (1 : G) x) * ‖ψ‖ ^ 2 := by
          gcongr
  · rw [integral_mul_const, integral_const_mul]
    ring

/-- **Gromov–Hausdorff estimate for liftable measures**: if `μ` is liftable to
`TruncatedAlgebra G Λ`, then
`ghDist (StateSpace (TruncatedAlgebra G Λ)) (StateSpace (LipschitzAlgebra G)) ≤ ∫ x, dist 1 x dμ`.
-/
theorem ghDist_truncatedStateSpace_le_integral_dist
    {Λ : Finset (UnitaryDual G)} {μ : MeasureTheory.ProbabilityMeasure G}
    (hμ : IsLiftable G Λ μ) :
    let _ : Nontrivial (TruncatedAlgebra G Λ) := hμ.nontrivial_truncatedAlgebra
    GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra G Λ))
        (StateSpace (LipschitzAlgebra G)) ≤
      ∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G) := by
  let _ : Nontrivial (TruncatedAlgebra G Λ) := hμ.nontrivial_truncatedAlgebra
  exact ghDist_stateSpace_le
    (φ_AB := truncCompressionQuantumMetricHom G Λ)
    (φ_BA := reverseQuantumMetricHom hμ)
    (integral_nonneg fun _ ↦ dist_nonneg)
    (fun T ↦ (norm_truncCompression_comp_reverseQuantumMetricHom_sub_le hμ T).trans_eq
      (by rw [lipNorm_truncatedAlgebra]))
    (fun f ↦ (norm_reverseQuantumMetricHom_comp_truncCompression_sub_le hμ f).trans_eq
      (by rw [lipNorm_lipschitzAlgebra]))

end ReverseMorphismAndEstimate

/-! ### Trivial representation and directed net `NonemptyIrrepFinset` -/

section TrivialIrrepAndDirectedNet

/-- The trivial one-dimensional unitary irreducible continuous representation of `G` on
`EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def trivialIrrepModel (G : Type*) [Group G] [TopologicalSpace G] :
    TauCeti.IrrepModel ℂ G where
  dim := 1
  rep := ContRepresentation.ofMonoidHom
    (1 : G →* (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
  continuous_rep := continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ rfl
  isIrreducible := by
    refine Representation.isIrreducible_of_finrank_eq_one _ ?_
    simp

/-- The trivial representation class in the unitary dual `UnitaryDual G`. -/
noncomputable def trivialIrrepClass (G : Type*) [Group G] [TopologicalSpace G] :
    UnitaryDual G :=
  Classical.choose
    ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq 1
      (trivialIrrepModel G).rep (trivialIrrepModel G).continuous_rep
      (trivialIrrepModel G).isUnitary (trivialIrrepModel G).isIrreducible)

/-- Nonempty finite subsets of the unitary dual `UnitaryDual G`, ordered by inclusion `⊆`. -/
@[expose] def NonemptyIrrepFinset (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  {Λ : Finset (UnitaryDual G) // Λ.Nonempty}

/-- Extensionality for `NonemptyIrrepFinset G`: two nonempty finite subsets are equal if their
underlying finsets agree. -/
@[ext]
theorem NonemptyIrrepFinset.ext {G : Type*} [Group G] [TopologicalSpace G]
    {Λ₁ Λ₂ : NonemptyIrrepFinset G} (h : Λ₁.1 = Λ₂.1) : Λ₁ = Λ₂ :=
  Subtype.ext h

/-- Partial order on `NonemptyIrrepFinset G` by finset inclusion `Λ₁.1 ⊆ Λ₂.1`. -/
instance instPartialOrderNonemptyIrrepFinset (G : Type*) [Group G] [TopologicalSpace G] :
    PartialOrder (NonemptyIrrepFinset G) where
  le Λ₁ Λ₂ := Λ₁.1 ⊆ Λ₂.1
  le_refl Λ := by exact Finset.Subset.refl Λ.1
  le_trans _ _ _ h₁₂ h₂₃ := by exact h₁₂.trans h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := by exact Subtype.ext (Finset.Subset.antisymm h₁₂ h₂₁)

/-- Order relation on `NonemptyIrrepFinset G` is inclusion of underlying finsets. -/
theorem nonemptyIrrepFinset_le_iff {G : Type*} [Group G] [TopologicalSpace G]
    {Λ₁ Λ₂ : NonemptyIrrepFinset G} : Λ₁ ≤ Λ₂ ↔ Λ₁.1 ⊆ Λ₂.1 := by
  rfl

/-- Join-semilattice structure on `NonemptyIrrepFinset G` given by finset union. -/
noncomputable instance instSemilatticeSupNonemptyIrrepFinset (G : Type*) [Group G]
    [TopologicalSpace G] : SemilatticeSup (NonemptyIrrepFinset G) where
  sup Λ₁ Λ₂ := by
    classical
    exact ⟨Λ₁.1 ∪ Λ₂.1, Finset.Nonempty.inl Λ₁.2⟩
  le_sup_left Λ₁ Λ₂ := by
    classical
    exact Finset.subset_union_left
  le_sup_right Λ₁ Λ₂ := by
    classical
    exact Finset.subset_union_right
  sup_le Λ₁ Λ₂ Λ₃ h₁ h₂ := by
    classical
    exact Finset.union_subset h₁ h₂

/-- Membership characterization of the join `Λ₁ ⊔ Λ₂` in `NonemptyIrrepFinset G`. -/
@[simp]
theorem mem_sup_nonemptyIrrepFinset {G : Type*} [Group G] [TopologicalSpace G]
    {Λ₁ Λ₂ : NonemptyIrrepFinset G} {ν : UnitaryDual G} :
    ν ∈ (Λ₁ ⊔ Λ₂).1 ↔ ν ∈ Λ₁.1 ∨ ν ∈ Λ₂.1 := by
  classical
  exact Finset.mem_union

/-- `NonemptyIrrepFinset G` is inhabited by the singleton `{trivialIrrepClass G}`. -/
noncomputable instance instNonemptyNonemptyIrrepFinset (G : Type*) [Group G]
    [TopologicalSpace G] : Nonempty (NonemptyIrrepFinset G) :=
  ⟨⟨{trivialIrrepClass G}, Finset.singleton_nonempty _⟩⟩

/-- The directed-net filter `Filter.atTop` on `NonemptyIrrepFinset G` is nontrivial (`NeBot`). -/
instance atTop_neBot_nonemptyIrrepFinset (G : Type*) [Group G] [TopologicalSpace G] :
    (Filter.atTop : Filter (NonemptyIrrepFinset G)).NeBot :=
  Filter.atTop_neBot

/-- Every `Λ : NonemptyIrrepFinset G` defines a nontrivial spectral truncation algebra
`TruncatedAlgebra G Λ.1`. -/
instance instNontrivialTruncatedAlgebraOfNonemptyIrrepFinset (G : Type*) [Group G]
    [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Λ : NonemptyIrrepFinset G) : Nontrivial (TruncatedAlgebra G Λ.1) :=
  nontrivial_truncatedAlgebra_of_nonempty Λ.2

end TrivialIrrepAndDirectedNet

/-! ### Weak-* density of liftable states and Dirac approximation -/

section DensityOfLiftableStates

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The set `S_𝓕` of all states on `LipschitzAlgebra G` that can be lifted to a state on
`TruncatedAlgebra G Λ` for some finite subset `Λ` of `UnitaryDual G`. -/
def liftableStateSet : Set (State (LipschitzAlgebra G)) :=
  ⋃ Λ : Finset (UnitaryDual G), Set.range (truncCompressionHom G Λ).pullbackState

/-- The set of all Borel probability measures on `G` that are liftable to `TruncatedAlgebra G Λ`
for some finite subset `Λ` of `UnitaryDual G`. -/
def liftableMeasureSet : Set (MeasureTheory.ProbabilityMeasure G) :=
  {μ : MeasureTheory.ProbabilityMeasure G | ∃ Λ : Finset (UnitaryDual G), IsLiftable G Λ μ}

variable {G}

/-- Definitional unfolding of `liftableStateSet`. -/
lemma liftableStateSet_def :
    liftableStateSet G =
      ⋃ Λ : Finset (UnitaryDual G), Set.range (truncCompressionHom G Λ).pullbackState := by
  rfl

/-- Membership characterization for `liftableStateSet G`. -/
@[simp, grind =]
lemma mem_liftableStateSet {σ : State (LipschitzAlgebra G)} :
    σ ∈ liftableStateSet G ↔
      ∃ Λ : Finset (UnitaryDual G), σ ∈ Set.range (truncCompressionHom G Λ).pullbackState := by
  simp [liftableStateSet_def]

/-- Definitional unfolding of `liftableMeasureSet`. -/
lemma liftableMeasureSet_def :
    liftableMeasureSet G =
      {μ : MeasureTheory.ProbabilityMeasure G |
        ∃ Λ : Finset (UnitaryDual G), IsLiftable G Λ μ} := by
  rfl

/-- Membership characterization for `liftableMeasureSet G`. -/
@[simp, grind =]
lemma mem_liftableMeasureSet {μ : MeasureTheory.ProbabilityMeasure G} :
    μ ∈ liftableMeasureSet G ↔ ∃ Λ : Finset (UnitaryDual G), IsLiftable G Λ μ := by
  rfl

/-- A probability measure `μ` belongs to `liftableMeasureSet G` if and only if its integration
state `measureState μ` belongs to `liftableStateSet G`. -/
theorem mem_liftableMeasureSet_iff {μ : MeasureTheory.ProbabilityMeasure G} :
    μ ∈ liftableMeasureSet G ↔ measureState μ ∈ liftableStateSet G := by
  rw [mem_liftableMeasureSet, mem_liftableStateSet]
  rfl

/-- The image of `liftableStateSet G` in `WeakDual ℝ (LipschitzAlgebra G)` is convex. -/
theorem convex_toWeakDual_liftableStateSet :
    Convex ℝ (State.toWeakDual '' liftableStateSet G) := by
  classical
  rintro ω₁ ⟨σ₁, hσ₁, rfl⟩ ω₂ ⟨σ₂, hσ₂, rfl⟩ a b ha hb hab
  obtain ⟨Λ₁, τ₁, rfl⟩ := mem_liftableStateSet.mp hσ₁
  obtain ⟨Λ₂, τ₂, rfl⟩ := mem_liftableStateSet.mp hσ₂
  let Λ : Finset (UnitaryDual G) := Λ₁ ∪ Λ₂
  have h₁ : Λ₁ ⊆ Λ := Finset.subset_union_left
  have h₂ : Λ₂ ⊆ Λ := Finset.subset_union_right
  let τ₁' : State (TruncatedAlgebra G Λ) := (truncTransitionHom G h₁).pullbackState τ₁
  let τ₂' : State (TruncatedAlgebra G Λ) := (truncTransitionHom G h₂).pullbackState τ₂
  let τ : State (TruncatedAlgebra G Λ) :=
    State.ofLinearMap
      { toFun T := a * τ₁' T + b * τ₂' T
        map_add' S T := by simp only [map_add]; ring
        map_smul' r T := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      (fun T hT ↦ add_nonneg (mul_nonneg ha (τ₁'.map_nonneg hT))
        (mul_nonneg hb (τ₂'.map_nonneg hT)))
      (by
        change a * τ₁' OrderUnitSpace.orderUnit + b * τ₂' OrderUnitSpace.orderUnit = 1
        rw [τ₁'.map_orderUnit, τ₂'.map_orderUnit, mul_one, mul_one, hab])
  refine ⟨(truncCompressionHom G Λ).pullbackState τ, mem_liftableStateSet.mpr ⟨Λ, τ, rfl⟩, ?_⟩
  refine DFunLike.ext _ _ fun f ↦ ?_
  change τ (truncCompressionHom G Λ f) =
    a * τ₁ (truncCompressionHom G Λ₁ f) + b * τ₂ (truncCompressionHom G Λ₂ f)
  change a * τ₁ (truncTransitionHom G h₁ (truncCompressionHom G Λ f)) +
      b * τ₂ (truncTransitionHom G h₂ (truncCompressionHom G Λ f)) =
    a * τ₁ (truncCompressionHom G Λ₁ f) + b * τ₂ (truncCompressionHom G Λ₂ f)
  rw [truncTransitionHom_truncCompressionHom h₁ f,
    truncTransitionHom_truncCompressionHom h₂ f]

/-- Every unit vector `ψ : peterWeylSubspace G Λ` defines a liftable state on `LipschitzAlgebra G`
by pulling back `vectorState ψ hψ` along `toOpOrderUnitHom G Λ` and `truncCompressionHom G Λ`. -/
theorem vectorState_pullbackState_mem_liftableStateSet
    (Λ : Finset (UnitaryDual G)) (ψ : peterWeylSubspace G Λ) (hψ : ‖ψ‖ = 1) :
    (truncCompressionHom G Λ).pullbackState
        ((toOpOrderUnitHom G Λ).pullbackState (vectorState ψ hψ)) ∈
      liftableStateSet G :=
  mem_liftableStateSet.mpr ⟨Λ, (toOpOrderUnitHom G Λ).pullbackState (vectorState ψ hψ), rfl⟩

/-- Evaluation formula for a Peter–Weyl vector state pulled back to `LipschitzAlgebra G`. -/
theorem vectorState_pullbackState_apply
    (Λ : Finset (UnitaryDual G)) (ψ : peterWeylSubspace G Λ) (hψ : ‖ψ‖ = 1)
    (f : LipschitzAlgebra G) :
    ((truncCompressionHom G Λ).pullbackState
        ((toOpOrderUnitHom G Λ).pullbackState (vectorState ψ hψ))) f =
      (⟪(ψ : L2Group G), mulContinuousMap f.toContinuousMap (ψ : L2Group G)⟫_ℂ).re := by
  rw [OrderUnitHom.pullbackState_apply, OrderUnitHom.pullbackState_apply, vectorState_apply,
    toOpOrderUnitHom_apply, toOp_truncCompressionHom, inner_tauCompression_apply,
    lipschitzMulHom_apply, toContinuousLinearMap_mulSelfAdjoint]

/-- Norm-recovery identity on `liftableStateSet G`: for every `f : LipschitzAlgebra G`,
`‖f‖ = sSup ((fun σ : State (LipschitzAlgebra G) ↦ |σ f|) '' liftableStateSet G)`. -/
theorem norm_eq_sSup_liftableStateSet (f : LipschitzAlgebra G) :
    ‖f‖ = sSup ((fun σ : State (LipschitzAlgebra G) ↦ |σ f|) '' liftableStateSet G) := by
  let S_ray : Set ℝ :=
    {r : ℝ | ∃ Λ : Finset (UnitaryDual G), ∃ ψ ∈ peterWeylSubspace G Λ,
      ‖ψ‖ = 1 ∧ r = |(⟪ψ, mulContinuousMap f.toContinuousMap ψ⟫_ℂ).re|}
  let S_st : Set ℝ := (fun σ : State (LipschitzAlgebra G) ↦ |σ f|) '' liftableStateSet G
  have hSray_eq : ‖f‖ = sSup S_ray := by
    rw [LipschitzAlgebra.norm_def]
    exact norm_eq_sSup_abs_re_inner_mulContinuousMap f.toContinuousMap
  have hsub : S_ray ⊆ S_st := by
    rintro r ⟨Λ, ψ, hψ_mem, hψ_norm, rfl⟩
    let ψ' : peterWeylSubspace G Λ := ⟨ψ, hψ_mem⟩
    have hψ'_norm : ‖ψ'‖ = 1 := by simpa [ψ'] using hψ_norm
    refine ⟨(truncCompressionHom G Λ).pullbackState
        ((toOpOrderUnitHom G Λ).pullbackState (vectorState ψ' hψ'_norm)),
      vectorState_pullbackState_mem_liftableStateSet Λ ψ' hψ'_norm, ?_⟩
    dsimp only
    rw [vectorState_pullbackState_apply]
  have hSst_bdd : BddAbove S_st :=
    ⟨‖f‖, by rintro _ ⟨σ, -, rfl⟩; exact σ.abs_apply_le_norm f⟩
  have hSray_ne : S_ray.Nonempty := by
    let Λ₀ : Finset (UnitaryDual G) := {trivialIrrepClass G}
    have : Nontrivial (peterWeylSubspace G Λ₀) :=
      nontrivial_peterWeylSubspace_of_nonempty (Finset.singleton_nonempty _)
    obtain ⟨v, hv⟩ := exists_ne (0 : peterWeylSubspace G Λ₀)
    have hv_pos : 0 < ‖(v : L2Group G)‖ := norm_pos_iff.mpr fun h0 ↦ hv (Subtype.ext h0)
    let ψ : L2Group G := ((‖(v : L2Group G)‖⁻¹ : ℝ) : ℂ) • (v : L2Group G)
    have hψ_mem : ψ ∈ peterWeylSubspace G Λ₀ := Submodule.smul_mem _ _ v.prop
    have hψ_norm : ‖ψ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    exact ⟨_, Λ₀, ψ, hψ_mem, hψ_norm, rfl⟩
  have hSst_ne : S_st.Nonempty := hSray_ne.mono hsub
  refine le_antisymm ?_ (csSup_le hSst_ne fun r hr ↦ ?_)
  · rw [hSray_eq]
    exact csSup_le_csSup hSst_bdd hSray_ne hsub
  · rcases hr with ⟨σ, -, rfl⟩
    exact σ.abs_apply_le_norm f

variable (G) in
/-- **Weak-* density of liftable states**: `liftableStateSet G` is dense in
`State (LipschitzAlgebra G)` for the weak-* topology. -/
theorem dense_liftableStateSet : Dense (liftableStateSet G) :=
  dense_of_convex_of_norm_eq_sSup convex_toWeakDual_liftableStateSet norm_eq_sSup_liftableStateSet

variable (G) in
/-- **Weak density of liftable Borel probability measures**: `liftableMeasureSet G` is dense in
`MeasureTheory.ProbabilityMeasure G` for the topology of weak convergence of measures. -/
theorem dense_liftableMeasureSet : Dense (liftableMeasureSet G) := by
  have hpre : liftableMeasureSet G = measureStateHomeomorph ⁻¹' liftableStateSet G := by
    ext μ
    rw [Set.mem_preimage, measureStateHomeomorph_apply, mem_liftableMeasureSet_iff]
  rw [hpre]
  exact (dense_liftableStateSet G).preimage measureStateHomeomorph.isOpenMap

/-- **Dirac first-moment approximation**: for every `ε > 0`, there exist a finite subset `Λ` of
the unitary dual `Ĝ` and a Borel probability measure `μ` liftable to `TruncatedAlgebra G Λ` such
that `∫ x, dist 1 x ∂μ ≤ ε`. -/
theorem exists_isLiftable_integral_dist_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : Finset (UnitaryDual G)) (μ : MeasureTheory.ProbabilityMeasure G),
      IsLiftable G Λ μ ∧ ∫ x : G, dist (1 : G) x ∂(μ : MeasureTheory.Measure G) ≤ ε := by
  let Δ : LipschitzAlgebra G := distFromPoint (1 : G)
  let U : Set (State (LipschitzAlgebra G)) :=
    {σ : State (LipschitzAlgebra G) | |σ Δ - diracState (1 : G) Δ| < ε}
  have hU_open : IsOpen U :=
    isOpen_lt ((State.continuous_eval Δ).sub continuous_const).abs continuous_const
  have hU_ne : U.Nonempty := ⟨diracState (1 : G), by simpa [U] using hε⟩
  obtain ⟨σ, hσ_U, hσ_mem⟩ := (dense_liftableStateSet G).inter_open_nonempty U hU_open hU_ne
  obtain ⟨Λ, τ, hτ⟩ := mem_liftableStateSet.mp hσ_mem
  let μ : MeasureTheory.ProbabilityMeasure G := measureStateHomeomorph.symm σ
  have hμ_state : measureState μ = σ :=
    (measureStateHomeomorph_apply μ).symm.trans (measureStateHomeomorph.apply_symm_apply σ)
  refine ⟨Λ, μ, ⟨τ, hτ.trans hμ_state.symm⟩, ?_⟩
  rw [← abs_measureState_distFromPoint_sub_diracState μ (1 : G), hμ_state]
  exact le_of_lt hσ_U

end DensityOfLiftableStates

/-! ### Gromov–Hausdorff convergence of spectral truncation state spaces (Theorem 16) -/

section MainConvergenceTheorem

variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Gromov–Hausdorff convergence of spectral truncation state spaces** (`ε`-`Λ₀` form over
`NonemptyIrrepFinset G`): for every `ε > 0`, there exists `Λ₀ : NonemptyIrrepFinset G` such that
`ghDist (StateSpace (TruncatedAlgebra G Λ.1)) (StateSpace (LipschitzAlgebra G)) ≤ ε` for all
`Λ ≥ Λ₀`. -/
theorem exists_nonemptyIrrepFinset_ghDist_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : NonemptyIrrepFinset G, ∀ Λ : NonemptyIrrepFinset G, Λ₀ ≤ Λ →
      GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra G Λ.1))
        (StateSpace (LipschitzAlgebra G)) ≤ ε := by
  obtain ⟨Λ₀_fin, μ, hμ, hint⟩ := exists_isLiftable_integral_dist_le (G := G) hε
  refine ⟨⟨Λ₀_fin, hμ.nonempty⟩, fun Λ hΛ ↦ ?_⟩
  exact (ghDist_truncatedStateSpace_le_integral_dist
    (hμ.mono (nonemptyIrrepFinset_le_iff.mp hΛ))).trans hint

/-- **Gromov–Hausdorff convergence of spectral truncation state spaces** (`ε`-`Λ₀` form over all
finite supersets `Λ₀.1 ⊆ Λ`): for every `ε > 0`, there exists a nonempty `Λ₀` such that for all
`Λ : Finset (UnitaryDual G)` containing `Λ₀.1`,
`ghDist (StateSpace (TruncatedAlgebra G Λ)) (StateSpace (LipschitzAlgebra G)) ≤ ε`. -/
theorem exists_finset_subset_ghDist_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : NonemptyIrrepFinset G, ∀ (Λ : Finset (UnitaryDual G)) (hΛ : Λ₀.1 ⊆ Λ),
      let _ : Nontrivial (TruncatedAlgebra G Λ) :=
        nontrivial_truncatedAlgebra_of_nonempty (Λ₀.2.mono hΛ)
      GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra G Λ))
        (StateSpace (LipschitzAlgebra G)) ≤ ε := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_nonemptyIrrepFinset_ghDist_le (G := G) hε
  refine ⟨Λ₀, fun Λ hΛ ↦ ?_⟩
  exact hΛ₀ ⟨Λ, Λ₀.2.mono hΛ⟩ hΛ

/-- **Gromov–Hausdorff distance convergence**: along the directed net `NonemptyIrrepFinset G`,
`ghDist (StateSpace (TruncatedAlgebra G Λ.1)) (StateSpace (LipschitzAlgebra G))` converges to `0`.
-/
theorem tendsto_ghDist_truncatedStateSpace_zero :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset G ↦
        GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra G Λ.1))
          (StateSpace (LipschitzAlgebra G)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Λ₀, hΛ₀⟩ := exists_nonemptyIrrepFinset_ghDist_le (G := G) (half_pos hε)
  refine ⟨Λ₀, fun Λ hΛ ↦ ?_⟩
  have hnonneg : 0 ≤ GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra G Λ.1))
      (StateSpace (LipschitzAlgebra G)) := by
    rw [GromovHausdorff.ghDist]
    exact dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (hΛ₀ Λ hΛ).trans_lt (half_lt_self hε)

/-- **Gromov–Hausdorff convergence of spectral truncation state spaces**: the net of compact
metric state spaces `StateSpace (TruncatedAlgebra G Λ.1)` indexed by `Λ : NonemptyIrrepFinset G`
converges to `StateSpace (LipschitzAlgebra G)` in `GromovHausdorff.GHSpace`. -/
theorem tendsto_truncatedStateSpace_toGHSpace :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset G ↦
        GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra G Λ.1)))
      Filter.atTop
      (nhds (GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra G)))) :=
  tendsto_iff_dist_tendsto_zero.mpr tendsto_ghDist_truncatedStateSpace_zero

omit [IsBiInvariantMetric G] in
/-- In `GromovHausdorff.GHSpace`, the metric state space `StateSpace (LipschitzAlgebra G)` equals
the `1`-Wasserstein space `TauCeti.WassersteinSpace 1 G` of Borel probability measures on `G`. -/
theorem toGHSpace_lipschitzStateSpace_eq_wasserstein :
    GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra G)) =
      @GromovHausdorff.toGHSpace (TauCeti.WassersteinSpace 1 G) _
        (lipschitzStateSpaceIsometryEquiv G).toHomeomorph.compactSpace
        (Nonempty.map (lipschitzStateSpaceIsometryEquiv G) inferInstance) := by
  let _ : CompactSpace (TauCeti.WassersteinSpace 1 G) :=
    (lipschitzStateSpaceIsometryEquiv G).toHomeomorph.compactSpace
  let _ : Nonempty (TauCeti.WassersteinSpace 1 G) :=
    Nonempty.map (lipschitzStateSpaceIsometryEquiv G) inferInstance
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    ⟨lipschitzStateSpaceIsometryEquiv G⟩

/-- The directed net of spectral truncation state spaces `StateSpace (TruncatedAlgebra G Λ.1)`
converges in `GromovHausdorff.GHSpace` to the `1`-Wasserstein space `TauCeti.WassersteinSpace 1 G`.
-/
theorem tendsto_truncatedStateSpace_toGHSpace_wasserstein :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset G ↦
        GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra G Λ.1)))
      Filter.atTop
      (nhds (@GromovHausdorff.toGHSpace (TauCeti.WassersteinSpace 1 G) _
        (lipschitzStateSpaceIsometryEquiv G).toHomeomorph.compactSpace
        (Nonempty.map (lipschitzStateSpaceIsometryEquiv G) inferInstance))) := by
  rw [← toGHSpace_lipschitzStateSpace_eq_wasserstein (G := G)]
  exact tendsto_truncatedStateSpace_toGHSpace

end MainConvergenceTheorem

/-! ### Concrete intended-domain specializations: `U(1)` and non-abelian `U(2)` -/

section ConcreteSpecializations

/-- Specialization of spectral-truncation Gromov–Hausdorff convergence to the abelian circle Lie
group `CircleMetricGroup T` (`ℝ / Tℤ`, `T > 0`): `ghDist` vanishes along `NonemptyIrrepFinset`. -/
theorem tendsto_circle_ghDist_truncatedStateSpace_zero (T : ℝ) [Fact (0 < T)] :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset (CircleMetricGroup T) ↦
        GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra (CircleMetricGroup T) Λ.1))
          (StateSpace (LipschitzAlgebra (CircleMetricGroup T))))
      Filter.atTop (nhds 0) :=
  tendsto_ghDist_truncatedStateSpace_zero

/-- Specialization of spectral-truncation Gromov–Hausdorff convergence to the abelian circle Lie
group `CircleMetricGroup T` (`ℝ / Tℤ`, `T > 0`): net convergence in `GromovHausdorff.GHSpace`. -/
theorem tendsto_circle_truncatedStateSpace_toGHSpace (T : ℝ) [Fact (0 < T)] :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset (CircleMetricGroup T) ↦
        GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra (CircleMetricGroup T) Λ.1)))
      Filter.atTop
      (nhds (GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra (CircleMetricGroup T))))) :=
  tendsto_truncatedStateSpace_toGHSpace

/-- Joint intended-domain non-vacuity check on `CircleMetricGroup T`: `CircleMetricGroup T` is
infinite, the directed-net filter `Filter.atTop` on `NonemptyIrrepFinset (CircleMetricGroup T)` is
`NeBot`, and its spectral truncation state spaces converge to
`StateSpace (LipschitzAlgebra (CircleMetricGroup T))` in `GromovHausdorff.GHSpace`. -/
theorem circle_convergence_nonvacuity (T : ℝ) [hT : Fact (0 < T)] :
    Infinite (CircleMetricGroup T) ∧
      (Filter.atTop : Filter (NonemptyIrrepFinset (CircleMetricGroup T))).NeBot ∧
      Filter.Tendsto
        (fun Λ : NonemptyIrrepFinset (CircleMetricGroup T) ↦
          GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra (CircleMetricGroup T) Λ.1)))
        Filter.atTop
        (nhds
          (GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra (CircleMetricGroup T))))) := by
  have hTpos : 0 < T := hT.out
  have hinf : Infinite (CircleMetricGroup T) := by
    let seq : ℕ → CircleMetricGroup T :=
      fun n ↦ Multiplicative.ofAdd ((T / ((n : ℝ) + 3) : ℝ) : AddCircle T)
    refine Infinite.of_injective seq fun m n hmn ↦ ?_
    have hnorm (k : ℕ) : ‖(↑(T / ((k : ℝ) + 3)) : AddCircle T)‖ = T / ((k : ℝ) + 3) := by
      have hk0 : 0 ≤ T / ((k : ℝ) + 3) := by positivity
      have hk_le : |T / ((k : ℝ) + 3)| ≤ |T| / 2 := by
        rw [abs_of_nonneg hk0, abs_of_pos hTpos]
        have hk3 : (2 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_div_of_nonneg_left hTpos.le zero_lt_two hk3
      rw [(AddCircle.norm_coe_eq_abs_iff T hTpos.ne').mpr hk_le, abs_of_nonneg hk0]
    have heq := congrArg (fun g : CircleMetricGroup T ↦ ‖Multiplicative.toAdd g‖) hmn
    simp only [seq, toAdd_ofAdd] at heq
    rw [hnorm m, hnorm n] at heq
    have hdiv : ((m : ℝ) + 3)⁻¹ = ((n : ℝ) + 3)⁻¹ := by
      have h' : T * ((m : ℝ) + 3)⁻¹ = T * ((n : ℝ) + 3)⁻¹ := by
        simpa [div_eq_mul_inv] using heq
      exact mul_left_cancel₀ hTpos.ne' h'
    have hadd : (m : ℝ) + 3 = (n : ℝ) + 3 := inv_injective hdiv
    exact Nat.cast_injective (add_right_cancel hadd)
  exact ⟨hinf, atTop_neBot_nonemptyIrrepFinset (CircleMetricGroup T),
    tendsto_circle_truncatedStateSpace_toGHSpace T⟩

/-- Specialization of spectral-truncation Gromov–Hausdorff convergence to the infinite non-abelian
compact Lie group `U2Group` (`U(2)`): `ghDist` vanishes along `NonemptyIrrepFinset U2Group`. -/
theorem tendsto_u2Group_ghDist_truncatedStateSpace_zero :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset U2Group ↦
        GromovHausdorff.ghDist (StateSpace (TruncatedAlgebra U2Group Λ.1))
          (StateSpace (LipschitzAlgebra U2Group)))
      Filter.atTop (nhds 0) :=
  tendsto_ghDist_truncatedStateSpace_zero

/-- Specialization of spectral-truncation Gromov–Hausdorff convergence to the infinite non-abelian
compact Lie group `U2Group` (`U(2)`): net convergence in `GromovHausdorff.GHSpace`. -/
theorem tendsto_u2Group_truncatedStateSpace_toGHSpace :
    Filter.Tendsto
      (fun Λ : NonemptyIrrepFinset U2Group ↦
        GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra U2Group Λ.1)))
      Filter.atTop
      (nhds (GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra U2Group)))) :=
  tendsto_truncatedStateSpace_toGHSpace

/-- Joint intended-domain non-vacuity check on `U2Group`: `U2Group` is infinite and non-abelian,
the directed-net filter `Filter.atTop` on `NonemptyIrrepFinset U2Group` is `NeBot`, and its
spectral truncation state spaces converge to `StateSpace (LipschitzAlgebra U2Group)` in
`GromovHausdorff.GHSpace`. -/
theorem u2Group_convergence_nonvacuity :
    Infinite U2Group ∧
      (∃ g h : U2Group, g * h ≠ h * g) ∧
      (Filter.atTop : Filter (NonemptyIrrepFinset U2Group)).NeBot ∧
      Filter.Tendsto
        (fun Λ : NonemptyIrrepFinset U2Group ↦
          GromovHausdorff.toGHSpace (StateSpace (TruncatedAlgebra U2Group Λ.1)))
        Filter.atTop
        (nhds (GromovHausdorff.toGHSpace (StateSpace (LipschitzAlgebra U2Group)))) :=
  ⟨instInfiniteU2Group, u2Group_noncomm, atTop_neBot_nonemptyIrrepFinset U2Group,
    tendsto_u2Group_truncatedStateSpace_toGHSpace⟩

end ConcreteSpecializations

/-! ### Lip-norm regularity on coordinate elements (Section 3.1, Remark 10) -/

section RegularityOfCoordinateElements

variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]

/-- **Section 3.1, Remark 10 (`rem:casimir`)**: the real linear span
`TauCeti.representativeSubmodule ℝ G` of all coordinate elements of finite-dimensional continuous
representations of `G` is contained in `lipschitzSubalgebra G`. -/
theorem representativeSubmodule_real_le_lipschitzSubalgebra :
    (TauCeti.representativeSubmodule ℝ G : Set C(G, ℝ)) ⊆ lipschitzSubalgebra G :=
  fun f hf ↦ mem_lipschitzSubalgebra_iff.mpr
    ⟨⟨f, exists_lipschitzWith_of_mem_representativeSubmodule hf⟩, rfl⟩

/-- **Section 3.1, Remark 10 (`rem:casimir`)**: for every `f` in the complex linear span
`TauCeti.representativeSubmodule ℂ G` of coordinate elements of finite-dimensional continuous
representations of `G`, its real part `g ↦ (f g).re` belongs to `lipschitzSubalgebra G`. -/
theorem re_mem_lipschitzSubalgebra_of_mem_representativeSubmodule {f : C(G, ℂ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℂ G) :
    (⟨fun g ↦ (f g).re, Complex.continuous_re.comp f.continuous⟩ : C(G, ℝ)) ∈
      lipschitzSubalgebra G := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_mem_representativeSubmodule hf
  refine mem_lipschitzSubalgebra_iff.mpr
    ⟨⟨⟨fun g ↦ (f g).re, Complex.continuous_re.comp f.continuous⟩,
      ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩, rfl⟩
  calc dist (f x).re (f y).re
      = |(f x - f y).re| := by rw [Real.dist_eq, ← Complex.sub_re]
    _ ≤ ‖f x - f y‖ := Complex.abs_re_le_norm _
    _ = dist (f x) (f y) := (dist_eq_norm _ _).symm
    _ ≤ K * dist x y := hK.dist_le_mul x y

/-- **Section 3.1, Remark 10 (`rem:casimir`)**: for every `f` in the complex linear span
`TauCeti.representativeSubmodule ℂ G` of coordinate elements of finite-dimensional continuous
representations of `G`, its imaginary part `g ↦ (f g).im` belongs to `lipschitzSubalgebra G`. -/
theorem im_mem_lipschitzSubalgebra_of_mem_representativeSubmodule {f : C(G, ℂ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℂ G) :
    (⟨fun g ↦ (f g).im, Complex.continuous_im.comp f.continuous⟩ : C(G, ℝ)) ∈
      lipschitzSubalgebra G := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_mem_representativeSubmodule hf
  refine mem_lipschitzSubalgebra_iff.mpr
    ⟨⟨⟨fun g ↦ (f g).im, Complex.continuous_im.comp f.continuous⟩,
      ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩, rfl⟩
  calc dist (f x).im (f y).im
      = |(f x - f y).im| := by rw [Real.dist_eq, ← Complex.sub_im]
    _ ≤ ‖f x - f y‖ := Complex.abs_im_le_norm _
    _ = dist (f x) (f y) := (dist_eq_norm _ _).symm
    _ ≤ K * dist x y := hK.dist_le_mul x y

/-- **Section 3.1, Remark 10 (`rem:casimir`)**: the operator Lip-seminorm `biOpLipENorm G` is
finite on `mulSelfAdjoint f` for every `f ∈ TauCeti.representativeSubmodule ℝ G` (and likewise on
the real and imaginary parts of every `f ∈ TauCeti.representativeSubmodule ℂ G`). -/
theorem biOpLipENorm_mulSelfAdjoint_lt_top_of_mem_representativeSubmodule
    [MeasurableSpace G] [BorelSpace G] {f : C(G, ℝ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℝ G) :
    biOpLipENorm G (mulSelfAdjoint f) < ⊤ := by
  obtain ⟨fL, hfL⟩ := mem_lipschitzSubalgebra_iff.mp
    (representativeSubmodule_real_le_lipschitzSubalgebra hf)
  rw [← hfL, ← lipschitzMulHom_apply, ← ofReal_lipSeminorm_eq_biOpLipENorm]
  exact ENNReal.ofReal_lt_top

end RegularityOfCoordinateElements

end Papers.arxiv_2310_14733

end

end
