module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.PreModification.Witnesses

/-!
# Section 1 Setup: Hypergraph Pre-Modification Specifications and Dobrushin Criterion

Formalizes the Section 1 specification setup and exponential potential pre-modification weights for
locally finite hypergraphs with finite edges, bridging the reusable theory in
`PaperLib.Probability.StatisticalMechanics.PreModification.*` and
`PaperLib.Combinatorics.Hypergraph.Defs` to the paper's line-graph degree, countability,
Dobrushin uniqueness, and exponential potential formulations.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
* `lineGraphNeighborFinset`, `lineGraphNeighborFinset_def`, `mem_lineGraphNeighborFinset_iff`,
  `coe_lineGraphNeighborFinset`, `lineGraphLocallyFinite`, `lineGraphLocallyFinite_def`,
  `lineGraph_neighborFinset_eq`, `lineGraph_degree_eq_card_lineGraphNeighborFinset`: finite
  neighborhood, local-finiteness witness, and degree identification for `H.lineGraph`.
* `countable_edgeSet_of_hasFiniteEdges`: countability of `↥E(H)` when `V` is countable and every
  hyperedge is finite.
* `degree_eq_card_incEdgesSubFinset`: identification of `H.degree v` with the cardinality of
  `H.incEdgesSubFinset hH v`.
* `preMod_setup_summary`: bundled Section 1 facts for pre-modification weights (consistency,
  positive finite partition functions, specification consistency, DLR existence, and the local
  cylinder Markov property).
* `exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two`: factor-`2` Dobrushin uniqueness and
  global cylinder Markov theorem for locally finite hypergraph pre-modifications.
* `expPotentialWeight`, `expPotentialBound`, `isPreModWeights_expPotentialWeight`,
  `preModLogOsc_expPotentialBound`: exponential potential pre-modification weights
  `exp (K * φ_e(σ))` and their logarithmic oscillation `K * (b_e - a_e)`.

## Source correspondence

In `main.tex`:
* `\label{1ass}`, `\label{G7}`: `ProbabilityTheory.IsPreModWeights`,
  `Papers.arxiv_2304_11369.isPreModWeights_expPotentialWeight`.
* `\label{G1}`, `\label{G2}`: `ProbabilityTheory.IsVolDLRCompatible`,
  `ProbabilityTheory.preModRefKernel`, packaged in
  `Papers.arxiv_2304_11369.preMod_setup_summary`.
* `\label{G3}`, `\label{G6}`: `ProbabilityTheory.preModProdWeight`,
  `ProbabilityTheory.preModProdWeight_consistency`, `ProbabilityTheory.preModPartition`, packaged in
  `Papers.arxiv_2304_11369.preMod_setup_summary`.
* `\label{Ga8a}`, `\label{Gb0}`: `Hypergraph.vertexBoundary`,
  `ProbabilityTheory.IsCylinderLocalMarkov`, `ProbabilityTheory.IsCylinderGlobalMarkov`, packaged in
  `Papers.arxiv_2304_11369.preMod_setup_summary` and
  `Papers.arxiv_2304_11369.exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two`.
* `\label{G8}`, `\label{G8a}`: `ProbabilityTheory.preModLogOsc`,
  `Papers.arxiv_2304_11369.exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two`.
* `\label{Gb}`: `Papers.arxiv_2304_11369.degree_eq_card_incEdgesSubFinset`.
* `\label{Gb2}`: `Papers.arxiv_2304_11369.lineGraphNeighborFinset`,
  `Papers.arxiv_2304_11369.lineGraphLocallyFinite`,
  `Papers.arxiv_2304_11369.lineGraph_neighborFinset_eq`,
  `Papers.arxiv_2304_11369.lineGraph_degree_eq_card_lineGraphNeighborFinset`.
* `\label{Aa39}`: `Papers.arxiv_2304_11369.expPotentialWeight`,
  `Papers.arxiv_2304_11369.expPotentialBound`,
  `Papers.arxiv_2304_11369.isPreModWeights_expPotentialWeight`.
* `\label{Aa1}`: `Papers.arxiv_2304_11369.preModLogOsc_expPotentialBound`.

## Formalization Notes

* **Erratum 6**: In `main.tex` (line 363), `(Ga9)`
  literally writes `μ(A | F_{Λ^c}) = μ(A | F_{∂Λ})` for all `A ∈ F` (propagated to the definition
  of global Markov on lines 366–368). This is mathematically false even for i.i.d. product measures
  (`K = 0`, `h_e ≡ 1`) whenever `A` depends on spins in `Λ^c \ ∂Λ` (disproved in
  `Papers/arxiv_2304_11369/ErrataWitnesses.lean`; see `README.md#formalization-notes`, Erratum 6).
  Here
  `ProbabilityTheory.IsCylinderLocalMarkov` and `ProbabilityTheory.IsCylinderGlobalMarkov`
  formalize the sharp repaired condition restricting `A` to `cylinderEvents (Λ : Set V)` and
  `cylinderEvents Δ`, matching Föllmer's identity `(A4)` (`\label{A4}`, line 1441).
* **Sign relaxation in `(Aa39)`**: `(Aa39)` states `0 < a_e ≤ φ_e(σ_e) ≤ b_e`
  with `K > 0`, whereas the formalization naturally allows arbitrary real bounds `a e ≤ b e` and
  `0 ≤ K` (and arbitrary real `K` in `preModLogOsc_expPotentialBound`) since
  `Real.exp (K * a e) > 0` unconditionally.
-/

@[expose] public section

open Hypergraph MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Section 1: Line-graph local finiteness and countability -/

section LineGraphFiniteness

variable {V : Type*}

/-- Finite set of neighbors of a hyperedge `e` in the line graph `H.lineGraph`, when `H` is
locally finite and has finite edges. -/
noncomputable def lineGraphNeighborFinset (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) : Finset ↥E(H) := by
  classical
  exact ((H.edgeVertexFinset hfin e).biUnion (H.incEdgesSubFinset hH)).erase e

/-- Definitional unfolding of `lineGraphNeighborFinset`. -/
lemma lineGraphNeighborFinset_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) :
    lineGraphNeighborFinset H hH hfin e = by
      classical
      exact ((H.edgeVertexFinset hfin e).biUnion (H.incEdgesSubFinset hH)).erase e := rfl

/-- Membership characterization for `lineGraphNeighborFinset`. -/
@[simp, grind =]
theorem mem_lineGraphNeighborFinset_iff {H : Hypergraph V} {hH : H.IsLocallyFinite}
    {hfin : ∀ e ∈ E(H), e.Finite} {e f : ↥E(H)} :
    f ∈ lineGraphNeighborFinset H hH hfin e ↔ H.lineGraph.Adj e f := by
  classical
  simp only [lineGraphNeighborFinset, Finset.mem_erase, Finset.mem_biUnion,
    H.mem_edgeVertexFinset_iff, H.mem_incEdgesSubFinset_iff, H.lineGraph_adj, Set.Nonempty,
    Set.mem_inter_iff, ne_comm]

/-- Coercion of `lineGraphNeighborFinset H hH hfin e` to `Set ↥E(H)` equals
`H.lineGraph.neighborSet e`. -/
@[simp]
theorem coe_lineGraphNeighborFinset (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) :
    (lineGraphNeighborFinset H hH hfin e : Set ↥E(H)) = H.lineGraph.neighborSet e := by
  ext f
  simp [SimpleGraph.mem_neighborSet]

/-- Local finiteness of the line graph `H.lineGraph` when `H` is locally finite and has finite
edges. Defined as a plain `def` (not a global `instance`) to avoid `Fintype` diamond issues. -/
@[instance_reducible]
noncomputable def lineGraphLocallyFinite (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) : H.lineGraph.LocallyFinite :=
  fun e ↦ Fintype.ofFinset (lineGraphNeighborFinset H hH hfin e) (fun f ↦ by simp)

/-- Definitional unfolding of `lineGraphLocallyFinite`. -/
lemma lineGraphLocallyFinite_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) :
    lineGraphLocallyFinite H hH hfin =
      fun e ↦ Fintype.ofFinset (lineGraphNeighborFinset H hH hfin e) (fun f ↦ by simp) := rfl

/-- Under any `H.lineGraph.LocallyFinite` instance, the line-graph neighbor finset at `e` equals
`lineGraphNeighborFinset H hH hfin e`. -/
theorem lineGraph_neighborFinset_eq (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite] (e : ↥E(H)) :
    H.lineGraph.neighborFinset e = lineGraphNeighborFinset H hH hfin e := by
  ext f
  simp [SimpleGraph.mem_neighborFinset]

/-- Under any `H.lineGraph.LocallyFinite` instance, the degree of `e` in `H.lineGraph` equals
`(lineGraphNeighborFinset H hH hfin e).card`. -/
theorem lineGraph_degree_eq_card_lineGraphNeighborFinset (H : Hypergraph V)
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    (e : ↥E(H)) :
    H.lineGraph.degree e = (lineGraphNeighborFinset H hH hfin e).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, lineGraph_neighborFinset_eq H hH hfin e]

/-- If `V` is countable and every hyperedge of `H` is finite, then `↥E(H)` is countable. -/
theorem countable_edgeSet_of_hasFiniteEdges [Countable V] {H : Hypergraph V}
    (hfin : ∀ e ∈ E(H), e.Finite) : Countable ↥E(H) := by
  refine Function.Injective.countable (f := H.edgeVertexFinset hfin) fun e₁ e₂ heq ↦ ?_
  apply Subtype.ext
  have hcoe : (H.edgeVertexFinset hfin e₁ : Set V) = (H.edgeVertexFinset hfin e₂ : Set V) :=
    congrArg (fun s : Finset V ↦ (s : Set V)) heq
  simpa using hcoe

/-- In a locally finite hypergraph `H`, the degree `H.degree v` equals the cardinality of the
incident hyperedge finset `H.incEdgesSubFinset hH v`. -/
theorem degree_eq_card_incEdgesSubFinset {H : Hypergraph V} (hH : H.IsLocallyFinite) (v : V) :
    H.degree v = (H.incEdgesSubFinset hH v).card := by
  have himg : Subtype.val '' (H.incEdgesSubFinset hH v : Set ↥E(H)) = H.incEdges v := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, H.mem_incEdgesSubFinset_iff, H.mem_incEdges_iff]
    exact ⟨fun ⟨e', hv, he'⟩ ↦ ⟨he' ▸ e'.2, he' ▸ hv⟩,
      fun ⟨he, hv⟩ ↦ ⟨⟨e, he⟩, hv, rfl⟩⟩
  rw [H.degree_def, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset]

end LineGraphFiniteness

/-! ### Section 2: Pre-modification specification summary and Dobrushin criterion -/

section SpecificationSetup

variable {V S : Type*} [Countable V] [MeasurableSpace S] [StandardBorelSpace S]

/-- Summary of the foundational specification properties for a locally finite hypergraph `H` with
finite edges, pre-modification weights `h` bounded between `m` and `M`, and reference probability
measure `χ`:
1. product-weight consistency;
2. strictly positive finite partition functions `0 < preModPartition < ⊤`;
3. specification consistency `preModKernel_bind_eq`;
4. existence of a DLR-compatible probability measure;
5. the local cylinder Markov property for every DLR-compatible probability measure. -/
theorem preMod_setup_summary {H : Hypergraph V} (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ] :
    (∀ (Λ₁ Λ₂ : Finset V), Λ₁ ⊆ Λ₂ → ∀ (σ σ' : V → S), (∀ k ∉ Λ₁, σ k = σ' k) →
        preModProdWeight H hH h Λ₁ σ * preModProdWeight H hH h Λ₂ σ' =
          preModProdWeight H hH h Λ₁ σ' * preModProdWeight H hH h Λ₂ σ) ∧
      (∀ (Λ : Finset V) (σ : V → S),
        0 < preModPartition H hH h χ Λ σ ∧ preModPartition H hH h χ Λ σ < ⊤) ∧
      (∀ (Λ₁ Λ₂ : Finset V), Λ₁ ⊆ Λ₂ → ∀ (η : V → S),
        (preModKernel H hH h χ Λ₂ η).bind (preModKernel H hH h χ Λ₁) =
          preModKernel H hH h χ Λ₂ η) ∧
      (∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
        IsVolDLRCompatible (preModKernel H hH h χ) μ) ∧
      (∀ μ : Measure (V → S), IsProbabilityMeasure μ →
        IsVolDLRCompatible (preModKernel H hH h χ) μ → IsCylinderLocalMarkov H μ) := by
  refine ⟨fun _ _ hΛ _ _ heq ↦ preModProdWeight_consistency hH hw hΛ heq,
    fun Λ σ ↦ ⟨preModPartition_pos hH hw χ Λ σ, preModPartition_lt_top hH hw χ Λ σ⟩,
    fun _ _ hΛ η ↦ preModKernel_bind_eq hH hw χ hΛ η,
    exists_isVolDLRCompatible_preModKernel hH hfin hw χ,
    fun μ _ hμ ↦ isCylinderLocalMarkov_of_isVolDLRCompatible hH hw hμ⟩

/-- **Dobrushin uniqueness and global Markov criterion (factor-`2` form)**: on a countable vertex
set `V` and standard Borel single-spin space `S`, if a locally finite hypergraph `H` with finite
edges and pre-modification weights `IsPreModWeights H h m M` satisfies
`∑_{e ∈ E_x} (|e| - 1) δ(e) ≤ c < 2` uniformly in `x : V`, then `preModKernel H hH h χ` admits a
unique DLR-compatible probability measure `μ`, and `μ` satisfies `IsCylinderGlobalMarkov H μ`. -/
theorem exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ]
    (hc : ∃ c < 2, ∀ x : V, ∑ e ∈ H.incEdgesSubFinset hH x,
      ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) ≤ c) :
    ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧ IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  obtain ⟨c, hc2, hbound⟩ := hc
  refine exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov hH hfin hw χ ⟨c / 2, ?_, ?_⟩
  · linarith
  · intro x
    rw [preModDobrushinBound_def]
    linarith [hbound x]

end SpecificationSetup

/-! ### Section 3: Exponential potential pre-modification weights -/

section ExponentialPotential

variable {V S : Type*}

/-- Exponential potential pre-modification weight `h_e(σ) = exp (K * φ_e(σ))` valued in `ℝ≥0`. -/
noncomputable def expPotentialWeight {H : Hypergraph V} (K : ℝ) (φ : ↥E(H) → (V → S) → ℝ) :
    ↥E(H) → (V → S) → ℝ≥0 :=
  fun e σ ↦ ⟨Real.exp (K * φ e σ), (Real.exp_pos _).le⟩

/-- Definitional unfolding of `expPotentialWeight`. -/
lemma expPotentialWeight_def {H : Hypergraph V} (K : ℝ) (φ : ↥E(H) → (V → S) → ℝ) (e : ↥E(H))
    (σ : V → S) :
    expPotentialWeight K φ e σ = ⟨Real.exp (K * φ e σ), (Real.exp_pos _).le⟩ := rfl

/-- Coercion of `expPotentialWeight K φ e σ` to `ℝ` equals `Real.exp (K * φ e σ)`. -/
@[simp, grind =]
theorem coe_expPotentialWeight {H : Hypergraph V} (K : ℝ) (φ : ↥E(H) → (V → S) → ℝ) (e : ↥E(H))
    (σ : V → S) :
    (expPotentialWeight K φ e σ : ℝ) = Real.exp (K * φ e σ) := rfl

/-- Exponential potential bound `exp (K * a_e)` valued in `ℝ≥0`. -/
noncomputable def expPotentialBound {H : Hypergraph V} (K : ℝ) (a : ↥E(H) → ℝ) : ↥E(H) → ℝ≥0 :=
  fun e ↦ ⟨Real.exp (K * a e), (Real.exp_pos _).le⟩

/-- Definitional unfolding of `expPotentialBound`. -/
lemma expPotentialBound_def {H : Hypergraph V} (K : ℝ) (a : ↥E(H) → ℝ) (e : ↥E(H)) :
    expPotentialBound K a e = ⟨Real.exp (K * a e), (Real.exp_pos _).le⟩ := rfl

/-- Coercion of `expPotentialBound K a e` to `ℝ` equals `Real.exp (K * a e)`. -/
@[simp, grind =]
theorem coe_expPotentialBound {H : Hypergraph V} (K : ℝ) (a : ↥E(H) → ℝ) (e : ↥E(H)) :
    (expPotentialBound K a e : ℝ) = Real.exp (K * a e) := rfl

/-- The exponential potential bound `expPotentialBound K a e` is strictly positive. -/
theorem expPotentialBound_pos {H : Hypergraph V} (K : ℝ) (a : ↥E(H) → ℝ) (e : ↥E(H)) :
    0 < expPotentialBound K a e :=
  NNReal.coe_pos.mp (Real.exp_pos (K * a e))

/-- If `0 ≤ K`, each interaction potential `φ e` is `cylinderEvents e.1`-measurable, and
`a e ≤ φ e σ ≤ b e` pointwise, then `expPotentialWeight K φ` satisfies `IsPreModWeights` with
bounds `expPotentialBound K a` and `expPotentialBound K b`. -/
theorem isPreModWeights_expPotentialWeight [MeasurableSpace S] {H : Hypergraph V} {K : ℝ}
    (hK : 0 ≤ K) {φ : ↥E(H) → (V → S) → ℝ} {a b : ↥E(H) → ℝ}
    (hφ : ∀ e : ↥E(H),
      Measurable[cylinderEvents (X := fun _ : V ↦ S) e.1, inferInstance] (φ e))
    (hab : ∀ (e : ↥E(H)) (σ : V → S), a e ≤ φ e σ ∧ φ e σ ≤ b e) :
    IsPreModWeights H (expPotentialWeight K φ) (expPotentialBound K a) (expPotentialBound K b) := by
  have hcont : Continuous (fun r : ℝ ↦ (⟨Real.exp (K * r), (Real.exp_pos _).le⟩ : ℝ≥0)) :=
    Continuous.subtype_mk (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _
  refine ⟨fun e ↦ hcont.measurable.comp (hφ e),
    fun e ↦ expPotentialBound_pos K a e, fun e σ ↦ ⟨?_, ?_⟩⟩
  · exact NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hab e σ).1 hK))
  · exact NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hab e σ).2 hK))

/-- The logarithmic oscillation between exponential potential bounds `exp (K * a e)` and
`exp (K * b e)` equals `K * (b e - a e)`. -/
theorem preModLogOsc_expPotentialBound {H : Hypergraph V} (K : ℝ) (a b : ↥E(H) → ℝ) (e : ↥E(H)) :
    preModLogOsc (expPotentialBound K a e) (expPotentialBound K b e) = K * (b e - a e) := by
  rw [preModLogOsc_def, coe_expPotentialBound, coe_expPotentialBound, Real.log_exp, Real.log_exp]
  ring

end ExponentialPotential

end Papers.arxiv_2304_11369
