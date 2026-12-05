module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Dense clusters in
   hypergraphs", arXiv:2304.02752, https://arxiv.org/abs/2304.02752. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02752.SpectralDecomposition
public import Papers.arxiv_2304_02752.WeightedHypergraph
public import Papers.arxiv_2304_02752.Witnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02752.MinimaxLP

/-!
# Unweighted Minimax Theorem and Refinement of the Dulmage–Mendelsohn Decomposition

This module formalizes the unweighted support-matrix characterization (`main.tex` L74–83), the
unweighted minimax theorem (`Theorem \label{smax}`, `main.tex` L98–101), the Section 6
Dulmage–Mendelsohn decomposition via minimal exterior covers (`\label{dulm}`, `main.tex`
L541–598), and the Section 1 Dulmage–Mendelsohn refinement theorem (`main.tex` L125–130) of Yuly
Billig's *"Dense clusters in hypergraphs"* (`arXiv:2304.02752`).

## Main declarations

- `WeightedHypergraph.isSupportMatrix_ofMultiHypergraph_iff`,
  `WeightedHypergraph.exists_isSupportMatrix_sMax_ofMultiHypergraph_eq_maxSubhypergraphAlpha`,
  `WeightedHypergraph.isLeast_sMax_ofMultiHypergraph_maxSubhypergraphAlpha`,
  `WeightedHypergraph.sInf_sMax_ofMultiHypergraph_eq_maxSubhypergraphAlpha`: unweighted support
  matrices and `Theorem \label{smax}`.
- `WeightedHypergraph.IsExteriorCover`, `WeightedHypergraph.IsMinimalExteriorCover`,
  `WeightedHypergraph.minimalExteriorCovers`, `WeightedHypergraph.minimalExteriorCovers_nonempty`:
  exterior covers, minimal exterior covers, duality, and existence.
- `WeightedHypergraph.dmPosVerts`..`WeightedHypergraph.dmNegEdges`,
  `WeightedHypergraph.isSubhypergraphPair_dmPos`,
  `WeightedHypergraph.isSubhypergraphPair_dmPos_union_dmZero`: the Dulmage–Mendelsohn partition
  `(V^+, V^0, V^-)` / `(E^+, E^0, E^-)`, duality, and subgraph properties.
- `WeightedHypergraph.spectralVertsGtOne`..`WeightedHypergraph.spectralEdgesLtOne`,
  `WeightedHypergraph.existsUnique_factor_pairAlpha_eq_one`,
  `WeightedHypergraph.isMinimalExteriorCover_spectral_gtOne_leOne`,
  `WeightedHypergraph.isMinimalExteriorCover_spectral_geOne_ltOne`,
  `WeightedHypergraph.dulmageMendelsohn_eq_spectralDecomposition`: spectral regime buckets and
  coincidence with the Dulmage–Mendelsohn partition for `\alpha > 1`, `\alpha = 1`, `\alpha < 1`.
- `WeightedHypergraph.threeLevelUnweightedBase_dm_spec`: verification on `threeLevelUnweightedBase`.

## Source correspondence

- `main.tex`: Section 1 (L74–83, L98–101, L125–130) and Section 6
  (`\label{dulm}`, L541–598).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

/-! ### Section 1 unweighted support matrices and Theorem `\label{smax}` -/

section UnweightedMinimax

variable {V E : Type*}

/-- Unweighted characterization of `(ofMultiHypergraph base).IsSupportMatrix A`: nonnegativity,
vanishing off vertex-edge incidences, and unit row sums `\sum_j a_{ij} = 1`. -/
theorem isSupportMatrix_ofMultiHypergraph_iff {base : MultiHypergraph V E}
    {A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ} :
    (ofMultiHypergraph base).IsSupportMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧
      (∀ (i : (ofMultiHypergraph base).edges) (j : (ofMultiHypergraph base).verts),
        (j : V) ∉ base.inc (i : E) → A i j = 0) ∧
      (∀ i : (ofMultiHypergraph base).edges,
        ∑ j : (ofMultiHypergraph base).verts, A i j = 1) := by
  simp [isSupportMatrix_iff]

/-- Attainment form of the unweighted support-matrix minimax theorem for standing
multi-hypergraphs. -/
theorem exists_isSupportMatrix_sMax_ofMultiHypergraph_eq_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
      (ofMultiHypergraph base).IsSupportMatrix A ∧
        sMax A = (ofMultiHypergraph base).maxSubhypergraphAlpha :=
  exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha (ofMultiHypergraph_hasPosWeights base) hs

/-- `IsLeast` form of the unweighted support-matrix minimax theorem for standing
multi-hypergraphs. -/
theorem isLeast_sMax_ofMultiHypergraph_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    IsLeast
      {s : ℝ | ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
        (ofMultiHypergraph base).IsSupportMatrix A ∧ sMax A = s}
      (ofMultiHypergraph base).maxSubhypergraphAlpha :=
  isLeast_sMax_maxSubhypergraphAlpha (ofMultiHypergraph_hasPosWeights base) hs

/-- Infimum form of the unweighted support-matrix minimax theorem:
`\inf_{A \in \mathcal{S}(H)} s_{\max}(A) = \max_{H' \subset H} \alpha(H')`. -/
theorem sInf_sMax_ofMultiHypergraph_eq_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    sInf {s : ℝ | ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
        (ofMultiHypergraph base).IsSupportMatrix A ∧ sMax A = s} =
      (ofMultiHypergraph base).maxSubhypergraphAlpha :=
  sInf_sMax_eq_maxSubhypergraphAlpha (ofMultiHypergraph_hasPosWeights base) hs

end UnweightedMinimax

/-! ### Exterior covers and minimal exterior covers (`main.tex` L550–553) -/

section ExteriorCovers

variable {V E : Type*}

/-- A pair `(Vhat, Ehat)` with `Vhat ⊆ base.verts` and `Ehat ⊆ base.edges` is an *exterior cover*
of `base` if every vertex-edge incidence `v ∈ base.inc e` (`e ∈ base.edges`) satisfies
`v ∈ Vhat ∨ e ∈ Ehat`. -/
def IsExteriorCover (base : MultiHypergraph V E) (Vhat : Finset V) (Ehat : Finset E) : Prop :=
  Vhat ⊆ base.verts ∧ Ehat ⊆ base.edges ∧
    ∀ e ∈ base.edges, ∀ v ∈ base.inc e, v ∈ Vhat ∨ e ∈ Ehat

/-- Definitional unfolding of `IsExteriorCover base Vhat Ehat`. -/
lemma isExteriorCover_def {base : MultiHypergraph V E} {Vhat : Finset V} {Ehat : Finset E} :
    IsExteriorCover base Vhat Ehat ↔ Vhat ⊆ base.verts ∧ Ehat ⊆ base.edges ∧
      ∀ e ∈ base.edges, ∀ v ∈ base.inc e, v ∈ Vhat ∨ e ∈ Ehat := Iff.rfl

/-- Characterization of `IsExteriorCover base Vhat Ehat`. -/
@[grind =] lemma isExteriorCover_iff {base : MultiHypergraph V E} {Vhat : Finset V}
    {Ehat : Finset E} : IsExteriorCover base Vhat Ehat ↔ Vhat ⊆ base.verts ∧ Ehat ⊆ base.edges ∧
      ∀ e ∈ base.edges, ∀ v ∈ base.inc e, v ∈ Vhat ∨ e ∈ Ehat := Iff.rfl

/-- `(base.verts, ∅)` is always an exterior cover of `base`. -/
lemma isExteriorCover_verts_empty (base : MultiHypergraph V E) :
    IsExteriorCover base base.verts ∅ :=
  ⟨Finset.Subset.refl _, Finset.empty_subset _,
    fun _ he _ hv ↦ Or.inl (base.inc_subset_verts he hv)⟩

/-- `(∅, base.edges)` is always an exterior cover of `base`. -/
lemma isExteriorCover_empty_edges (base : MultiHypergraph V E) :
    IsExteriorCover base ∅ base.edges :=
  ⟨Finset.empty_subset _, Finset.Subset.refl _, fun _ he _ _ ↦ Or.inr he⟩

/-- Exterior covers are swapped by hypergraph duality. -/
@[simp, grind =] theorem isExteriorCover_dual_iff {base : MultiHypergraph V E}
    {Ehat : Finset E} {Vhat : Finset V} :
    IsExteriorCover base.dual Ehat Vhat ↔ IsExteriorCover base Vhat Ehat := by
  simp only [isExteriorCover_iff, MultiHypergraph.dual_verts, MultiHypergraph.dual_edges,
    MultiHypergraph.dual_inc, MultiHypergraph.mem_incEdges_iff, and_left_comm]
  exact ⟨fun ⟨hE, hV, hc⟩ ↦ ⟨hE, hV, fun e he v hv ↦
      (hc v (base.inc_subset_verts he hv) e ⟨he, hv⟩).symm⟩,
    fun ⟨hE, hV, hc⟩ ↦ ⟨hE, hV, fun v _ e ⟨he, hv⟩ ↦ (hc e he v hv).symm⟩⟩

/-- An exterior cover `(Vhat, Ehat)` of `base` is *minimal* if it minimizes `#Vhat + #Ehat` over
all exterior covers of `base`. -/
def IsMinimalExteriorCover (base : MultiHypergraph V E) (Vhat : Finset V) (Ehat : Finset E) :
    Prop := IsExteriorCover base Vhat Ehat ∧
  ∀ V' E', IsExteriorCover base V' E' → #Vhat + #Ehat ≤ #V' + #E'

/-- Definitional unfolding of `IsMinimalExteriorCover base Vhat Ehat`. -/
lemma isMinimalExteriorCover_def {base : MultiHypergraph V E} {Vhat : Finset V}
    {Ehat : Finset E} : IsMinimalExteriorCover base Vhat Ehat ↔ IsExteriorCover base Vhat Ehat ∧
      ∀ V' E', IsExteriorCover base V' E' → #Vhat + #Ehat ≤ #V' + #E' := Iff.rfl

/-- Characterization of `IsMinimalExteriorCover base Vhat Ehat`. -/
@[grind =] lemma isMinimalExteriorCover_iff {base : MultiHypergraph V E} {Vhat : Finset V}
    {Ehat : Finset E} : IsMinimalExteriorCover base Vhat Ehat ↔ IsExteriorCover base Vhat Ehat ∧
      ∀ V' E', IsExteriorCover base V' E' → #Vhat + #Ehat ≤ #V' + #E' := Iff.rfl

/-- Minimal exterior covers are swapped by hypergraph duality. -/
@[simp, grind =] theorem isMinimalExteriorCover_dual_iff {base : MultiHypergraph V E}
    {Ehat : Finset E} {Vhat : Finset V} :
    IsMinimalExteriorCover base.dual Ehat Vhat ↔ IsMinimalExteriorCover base Vhat Ehat := by
  simp only [isMinimalExteriorCover_iff, isExteriorCover_dual_iff]
  exact ⟨fun ⟨hc, hm⟩ ↦ ⟨hc, fun V' E' h' ↦ by have := hm E' V' h'; omega⟩,
    fun ⟨hc, hm⟩ ↦ ⟨hc, fun E' V' h' ↦ by have := hm V' E' h'; omega⟩⟩

/-- The finite set `\mathcal{M}` of all minimal exterior covers of `base`. -/
noncomputable def minimalExteriorCovers (base : MultiHypergraph V E) :
    Finset (Finset V × Finset E) :=
  @Finset.filter (Finset V × Finset E) (fun p ↦ IsMinimalExteriorCover base p.1 p.2)
    (Classical.decPred _) (base.verts.powerset ×ˢ base.edges.powerset)

/-- Definitional unfolding of `minimalExteriorCovers base`. -/
lemma minimalExteriorCovers_def (base : MultiHypergraph V E) : minimalExteriorCovers base =
    @Finset.filter (Finset V × Finset E) (fun p ↦ IsMinimalExteriorCover base p.1 p.2)
      (Classical.decPred _) (base.verts.powerset ×ˢ base.edges.powerset) := rfl

/-- Membership characterization of `minimalExteriorCovers base`. -/
@[simp, grind =] lemma mem_minimalExteriorCovers_iff {base : MultiHypergraph V E}
    {p : Finset V × Finset E} : p ∈ minimalExteriorCovers base ↔
      IsMinimalExteriorCover base p.1 p.2 := by
  rw [minimalExteriorCovers_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
    Finset.mem_powerset, Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- Every finite multi-hypergraph admits at least one minimal exterior cover. -/
theorem minimalExteriorCovers_nonempty (base : MultiHypergraph V E) :
    (minimalExteriorCovers base).Nonempty := by
  let extCov : Finset (Finset V × Finset E) := @Finset.filter (Finset V × Finset E)
    (fun p ↦ IsExteriorCover base p.1 p.2) (Classical.decPred _)
    (base.verts.powerset ×ˢ base.edges.powerset)
  have hm : ∀ p, p ∈ extCov ↔ IsExteriorCover base p.1 p.2 := fun p ↦ by
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
      Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image extCov (fun p ↦ #p.1 + #p.2)
    ⟨(base.verts, ∅), (hm _).mpr (isExteriorCover_verts_empty base)⟩
  exact ⟨p, mem_minimalExteriorCovers_iff.mpr ⟨(hm p).mp hp,
    fun V' E' h' ↦ hmin (V', E') ((hm _).mpr h')⟩⟩

end ExteriorCovers

/-! ### Dulmage–Mendelsohn partition and subgraph properties (`main.tex` L555–565) -/

section DulmageMendelsohnPartition

variable {V E : Type*}

/-- Positive vertex part `V^+ = \bigcap_{(\widehat{V}, \widehat{E}) \in \mathcal{M}} \widehat{V}`.
-/
noncomputable def dmPosVerts (base : MultiHypergraph V E) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ p ∈ minimalExteriorCovers base, v ∈ p.1)
    (Classical.decPred _) base.verts

/-- Definitional unfolding of `dmPosVerts base`. -/
lemma dmPosVerts_def (base : MultiHypergraph V E) : dmPosVerts base = @Finset.filter V
    (fun v ↦ ∀ p ∈ minimalExteriorCovers base, v ∈ p.1) (Classical.decPred _) base.verts := rfl

/-- Membership characterization of `dmPosVerts base`. -/
@[simp, grind =] lemma mem_dmPosVerts_iff {base : MultiHypergraph V E} {v : V} :
    v ∈ dmPosVerts base ↔ ∀ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat → v ∈ Vhat := by
  rw [dmPosVerts_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨fun ⟨_, h⟩ Vhat Ehat hm ↦ h (Vhat, Ehat) (mem_minimalExteriorCovers_iff.mpr hm),
    fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := minimalExteriorCovers_nonempty base
  have hm := mem_minimalExteriorCovers_iff.mp hp
  exact ⟨hm.1.1 (h p.1 p.2 hm), fun q hq ↦ h q.1 q.2 (mem_minimalExteriorCovers_iff.mp hq)⟩

/-- Every vertex in `dmPosVerts base` lies in `base.verts`. -/
lemma dmPosVerts_subset_verts (base : MultiHypergraph V E) : dmPosVerts base ⊆ base.verts :=
  @Finset.filter_subset V _ (Classical.decPred _) base.verts

/-- Negative vertex part `V^- = \bigcap (V \setminus \widehat{V})`. -/
noncomputable def dmNegVerts (base : MultiHypergraph V E) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ p ∈ minimalExteriorCovers base, v ∉ p.1)
    (Classical.decPred _) base.verts

/-- Definitional unfolding of `dmNegVerts base`. -/
lemma dmNegVerts_def (base : MultiHypergraph V E) : dmNegVerts base = @Finset.filter V
    (fun v ↦ ∀ p ∈ minimalExteriorCovers base, v ∉ p.1) (Classical.decPred _) base.verts := rfl

/-- Membership characterization of `dmNegVerts base`. -/
@[simp, grind =] lemma mem_dmNegVerts_iff {base : MultiHypergraph V E} {v : V} :
    v ∈ dmNegVerts base ↔
      v ∈ base.verts ∧ ∀ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat → v ∉ Vhat := by
  rw [dmNegVerts_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun Vhat Ehat hm ↦ h (Vhat, Ehat)
      (mem_minimalExteriorCovers_iff.mpr hm)⟩,
    fun ⟨hv, h⟩ ↦ ⟨hv, fun q hq ↦ h q.1 q.2 (mem_minimalExteriorCovers_iff.mp hq)⟩⟩

/-- Every vertex in `dmNegVerts base` lies in `base.verts`. -/
lemma dmNegVerts_subset_verts (base : MultiHypergraph V E) : dmNegVerts base ⊆ base.verts :=
  @Finset.filter_subset V _ (Classical.decPred _) base.verts

/-- Zero vertex part `V^0 = V \setminus (V^+ \cup V^-)`. -/
noncomputable def dmZeroVerts [DecidableEq V] (base : MultiHypergraph V E) : Finset V :=
  base.verts \ (dmPosVerts base ∪ dmNegVerts base)

/-- Definitional unfolding of `dmZeroVerts base`. -/
lemma dmZeroVerts_def [DecidableEq V] (base : MultiHypergraph V E) :
    dmZeroVerts base = base.verts \ (dmPosVerts base ∪ dmNegVerts base) := rfl

/-- Complement membership characterization of `dmZeroVerts base`. -/
lemma mem_dmZeroVerts_iff_notMem [DecidableEq V] {base : MultiHypergraph V E} {v : V} :
    v ∈ dmZeroVerts base ↔ v ∈ base.verts ∧ v ∉ dmPosVerts base ∧ v ∉ dmNegVerts base := by
  simp [dmZeroVerts_def, not_or]

/-- Minimal-cover membership characterization of `dmZeroVerts base`. -/
@[simp, grind =] lemma mem_dmZeroVerts_iff [DecidableEq V] {base : MultiHypergraph V E} {v : V} :
    v ∈ dmZeroVerts base ↔
      v ∈ base.verts ∧ (∃ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat ∧ v ∉ Vhat) ∧
        (∃ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat ∧ v ∈ Vhat) := by
  rw [mem_dmZeroVerts_iff_notMem, mem_dmPosVerts_iff, mem_dmNegVerts_iff]; push Not
  exact ⟨fun ⟨hv, h1, h2⟩ ↦ ⟨hv, h1, h2 hv⟩, fun ⟨hv, h1, h2⟩ ↦ ⟨hv, h1, fun _ ↦ h2⟩⟩

/-- Every vertex in `dmZeroVerts base` lies in `base.verts`. -/
lemma dmZeroVerts_subset_verts [DecidableEq V] (base : MultiHypergraph V E) :
    dmZeroVerts base ⊆ base.verts := Finset.sdiff_subset

/-- Positive hyperedge part `E^+ = \bigcap (E \setminus \widehat{E})`. -/
noncomputable def dmPosEdges (base : MultiHypergraph V E) : Finset E :=
  @Finset.filter E (fun e ↦ ∀ p ∈ minimalExteriorCovers base, e ∉ p.2)
    (Classical.decPred _) base.edges

/-- Definitional unfolding of `dmPosEdges base`. -/
lemma dmPosEdges_def (base : MultiHypergraph V E) : dmPosEdges base = @Finset.filter E
    (fun e ↦ ∀ p ∈ minimalExteriorCovers base, e ∉ p.2) (Classical.decPred _) base.edges := rfl

/-- Membership characterization of `dmPosEdges base`. -/
@[simp, grind =] lemma mem_dmPosEdges_iff {base : MultiHypergraph V E} {e : E} :
    e ∈ dmPosEdges base ↔
      e ∈ base.edges ∧ ∀ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat → e ∉ Ehat := by
  rw [dmPosEdges_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun Vhat Ehat hm ↦ h (Vhat, Ehat)
      (mem_minimalExteriorCovers_iff.mpr hm)⟩,
    fun ⟨he, h⟩ ↦ ⟨he, fun q hq ↦ h q.1 q.2 (mem_minimalExteriorCovers_iff.mp hq)⟩⟩

/-- Every hyperedge in `dmPosEdges base` lies in `base.edges`. -/
lemma dmPosEdges_subset_edges (base : MultiHypergraph V E) : dmPosEdges base ⊆ base.edges :=
  @Finset.filter_subset E _ (Classical.decPred _) base.edges

/-- Negative hyperedge part `E^- = \bigcap \widehat{E}`. -/
noncomputable def dmNegEdges (base : MultiHypergraph V E) : Finset E :=
  @Finset.filter E (fun e ↦ ∀ p ∈ minimalExteriorCovers base, e ∈ p.2)
    (Classical.decPred _) base.edges

/-- Definitional unfolding of `dmNegEdges base`. -/
lemma dmNegEdges_def (base : MultiHypergraph V E) : dmNegEdges base = @Finset.filter E
    (fun e ↦ ∀ p ∈ minimalExteriorCovers base, e ∈ p.2) (Classical.decPred _) base.edges := rfl

/-- Membership characterization of `dmNegEdges base`. -/
@[simp, grind =] lemma mem_dmNegEdges_iff {base : MultiHypergraph V E} {e : E} :
    e ∈ dmNegEdges base ↔ ∀ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat → e ∈ Ehat := by
  rw [dmNegEdges_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨fun ⟨_, h⟩ Vhat Ehat hm ↦ h (Vhat, Ehat) (mem_minimalExteriorCovers_iff.mpr hm),
    fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := minimalExteriorCovers_nonempty base
  have hm := mem_minimalExteriorCovers_iff.mp hp
  exact ⟨hm.1.2.1 (h p.1 p.2 hm), fun q hq ↦ h q.1 q.2 (mem_minimalExteriorCovers_iff.mp hq)⟩

/-- Every hyperedge in `dmNegEdges base` lies in `base.edges`. -/
lemma dmNegEdges_subset_edges (base : MultiHypergraph V E) : dmNegEdges base ⊆ base.edges :=
  @Finset.filter_subset E _ (Classical.decPred _) base.edges

/-- Zero hyperedge part `E^0 = E \setminus (E^+ \cup E^-)`. -/
noncomputable def dmZeroEdges [DecidableEq E] (base : MultiHypergraph V E) : Finset E :=
  base.edges \ (dmPosEdges base ∪ dmNegEdges base)

/-- Definitional unfolding of `dmZeroEdges base`. -/
lemma dmZeroEdges_def [DecidableEq E] (base : MultiHypergraph V E) :
    dmZeroEdges base = base.edges \ (dmPosEdges base ∪ dmNegEdges base) := rfl

/-- Complement membership characterization of `dmZeroEdges base`. -/
lemma mem_dmZeroEdges_iff_notMem [DecidableEq E] {base : MultiHypergraph V E} {e : E} :
    e ∈ dmZeroEdges base ↔ e ∈ base.edges ∧ e ∉ dmPosEdges base ∧ e ∉ dmNegEdges base := by
  simp [dmZeroEdges_def, not_or]

/-- Minimal-cover membership characterization of `dmZeroEdges base`. -/
@[simp, grind =] lemma mem_dmZeroEdges_iff [DecidableEq E] {base : MultiHypergraph V E} {e : E} :
    e ∈ dmZeroEdges base ↔
      e ∈ base.edges ∧ (∃ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat ∧ e ∈ Ehat) ∧
        (∃ Vhat Ehat, IsMinimalExteriorCover base Vhat Ehat ∧ e ∉ Ehat) := by
  rw [mem_dmZeroEdges_iff_notMem, mem_dmPosEdges_iff, mem_dmNegEdges_iff]; push Not
  exact ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, h1 he, h2⟩, fun ⟨he, h1, h2⟩ ↦ ⟨he, fun _ ↦ h1, h2⟩⟩

/-- Every hyperedge in `dmZeroEdges base` lies in `base.edges`. -/
lemma dmZeroEdges_subset_edges [DecidableEq E] (base : MultiHypergraph V E) :
    dmZeroEdges base ⊆ base.edges := Finset.sdiff_subset

/-- `dmPosVerts base` and `dmNegVerts base` are disjoint. -/
lemma dmPosVerts_disjoint_dmNegVerts (base : MultiHypergraph V E) :
    Disjoint (dmPosVerts base) (dmNegVerts base) :=
  Finset.disjoint_left.mpr fun _ hpos hneg ↦ by
    obtain ⟨p, hp⟩ := minimalExteriorCovers_nonempty base
    have hm := mem_minimalExteriorCovers_iff.mp hp
    exact (mem_dmNegVerts_iff.mp hneg).2 p.1 p.2 hm (mem_dmPosVerts_iff.mp hpos p.1 p.2 hm)

/-- `dmPosVerts base` and `dmZeroVerts base` are disjoint. -/
lemma dmPosVerts_disjoint_dmZeroVerts [DecidableEq V] (base : MultiHypergraph V E) :
    Disjoint (dmPosVerts base) (dmZeroVerts base) :=
  Finset.disjoint_left.mpr fun _ hpos hz ↦ (mem_dmZeroVerts_iff_notMem.mp hz).2.1 hpos

/-- `dmNegVerts base` and `dmZeroVerts base` are disjoint. -/
lemma dmNegVerts_disjoint_dmZeroVerts [DecidableEq V] (base : MultiHypergraph V E) :
    Disjoint (dmNegVerts base) (dmZeroVerts base) :=
  Finset.disjoint_left.mpr fun _ hneg hz ↦ (mem_dmZeroVerts_iff_notMem.mp hz).2.2 hneg

/-- The Dulmage–Mendelsohn vertex parts `V^+ ∪ V^0 ∪ V^-` cover `base.verts`. -/
theorem dmPosVerts_union_dmZeroVerts_union_dmNegVerts [DecidableEq V]
    (base : MultiHypergraph V E) :
    dmPosVerts base ∪ dmZeroVerts base ∪ dmNegVerts base = base.verts := by
  ext v; simp only [Finset.mem_union, mem_dmZeroVerts_iff_notMem]
  refine ⟨fun h ↦ by rcases h with (h | h) | h; exacts [dmPosVerts_subset_verts base h, h.1,
      dmNegVerts_subset_verts base h], fun hv ↦ by
    by_cases hp : v ∈ dmPosVerts base
    · exact Or.inl (Or.inl hp)
    · by_cases hn : v ∈ dmNegVerts base
      · exact Or.inr hn
      · exact Or.inl (Or.inr ⟨hv, hp, hn⟩)⟩

/-- `dmPosEdges base` and `dmNegEdges base` are disjoint. -/
lemma dmPosEdges_disjoint_dmNegEdges (base : MultiHypergraph V E) :
    Disjoint (dmPosEdges base) (dmNegEdges base) :=
  Finset.disjoint_left.mpr fun _ hpos hneg ↦ by
    obtain ⟨p, hp⟩ := minimalExteriorCovers_nonempty base
    have hm := mem_minimalExteriorCovers_iff.mp hp
    exact (mem_dmPosEdges_iff.mp hpos).2 p.1 p.2 hm (mem_dmNegEdges_iff.mp hneg p.1 p.2 hm)

/-- `dmPosEdges base` and `dmZeroEdges base` are disjoint. -/
lemma dmPosEdges_disjoint_dmZeroEdges [DecidableEq E] (base : MultiHypergraph V E) :
    Disjoint (dmPosEdges base) (dmZeroEdges base) :=
  Finset.disjoint_left.mpr fun _ hpos hz ↦ (mem_dmZeroEdges_iff_notMem.mp hz).2.1 hpos

/-- `dmNegEdges base` and `dmZeroEdges base` are disjoint. -/
lemma dmNegEdges_disjoint_dmZeroEdges [DecidableEq E] (base : MultiHypergraph V E) :
    Disjoint (dmNegEdges base) (dmZeroEdges base) :=
  Finset.disjoint_left.mpr fun _ hneg hz ↦ (mem_dmZeroEdges_iff_notMem.mp hz).2.2 hneg

/-- The Dulmage–Mendelsohn hyperedge parts `E^+ ∪ E^0 ∪ E^-` cover `base.edges`. -/
theorem dmPosEdges_union_dmZeroEdges_union_dmNegEdges [DecidableEq E]
    (base : MultiHypergraph V E) :
    dmPosEdges base ∪ dmZeroEdges base ∪ dmNegEdges base = base.edges := by
  ext e; simp only [Finset.mem_union, mem_dmZeroEdges_iff_notMem]
  refine ⟨fun h ↦ by rcases h with (h | h) | h; exacts [dmPosEdges_subset_edges base h, h.1,
      dmNegEdges_subset_edges base h], fun he ↦ by
    by_cases hp : e ∈ dmPosEdges base
    · exact Or.inl (Or.inl hp)
    · by_cases hn : e ∈ dmNegEdges base
      · exact Or.inr hn
      · exact Or.inl (Or.inr ⟨he, hp, hn⟩)⟩

/-- Duality sends `dmPosVerts` to `dmNegEdges`. -/
@[simp, grind =] theorem dmPosVerts_dual (base : MultiHypergraph V E) :
    dmPosVerts base.dual = dmNegEdges base := by
  ext e; simp only [mem_dmPosVerts_iff, mem_dmNegEdges_iff, isMinimalExteriorCover_dual_iff]
  exact ⟨fun h _ _ hm ↦ h _ _ hm, fun h _ _ hm ↦ h _ _ hm⟩

/-- Duality sends `dmNegVerts` to `dmPosEdges`. -/
@[simp, grind =] theorem dmNegVerts_dual (base : MultiHypergraph V E) :
    dmNegVerts base.dual = dmPosEdges base := by
  ext e; simp only [mem_dmNegVerts_iff, MultiHypergraph.dual_verts, mem_dmPosEdges_iff,
    isMinimalExteriorCover_dual_iff]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun _ _ hm ↦ h _ _ hm⟩, fun ⟨he, h⟩ ↦ ⟨he, fun _ _ hm ↦ h _ _ hm⟩⟩

/-- Duality sends `dmZeroVerts` to `dmZeroEdges`. -/
@[simp, grind =] theorem dmZeroVerts_dual [DecidableEq E] (base : MultiHypergraph V E) :
    dmZeroVerts base.dual = dmZeroEdges base := by
  ext e; simp only [mem_dmZeroVerts_iff_notMem, MultiHypergraph.dual_verts, dmPosVerts_dual,
    dmNegVerts_dual, mem_dmZeroEdges_iff_notMem, and_comm]

/-- Duality sends `dmPosEdges` to `dmNegVerts`. -/
@[simp, grind =] theorem dmPosEdges_dual (base : MultiHypergraph V E) :
    dmPosEdges base.dual = dmNegVerts base := by
  ext v; simp only [mem_dmPosEdges_iff, MultiHypergraph.dual_edges, mem_dmNegVerts_iff,
    isMinimalExteriorCover_dual_iff]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun _ _ hm ↦ h _ _ hm⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun _ _ hm ↦ h _ _ hm⟩⟩

/-- Duality sends `dmNegEdges` to `dmPosVerts`. -/
@[simp, grind =] theorem dmNegEdges_dual (base : MultiHypergraph V E) :
    dmNegEdges base.dual = dmPosVerts base := by
  ext v; simp only [mem_dmNegEdges_iff, mem_dmPosVerts_iff, isMinimalExteriorCover_dual_iff]
  exact ⟨fun h _ _ hm ↦ h _ _ hm, fun h _ _ hm ↦ h _ _ hm⟩

/-- Duality sends `dmZeroEdges` to `dmZeroVerts`. -/
@[simp, grind =] theorem dmZeroEdges_dual [DecidableEq V] (base : MultiHypergraph V E) :
    dmZeroEdges base.dual = dmZeroVerts base := by
  ext v; simp only [mem_dmZeroEdges_iff_notMem, MultiHypergraph.dual_edges, dmPosEdges_dual,
    dmNegEdges_dual, mem_dmZeroVerts_iff_notMem]; tauto

/-- **Dulmage–Mendelsohn subgraph property for `(V^+, E^+)`.** -/
theorem isSubhypergraphPair_dmPos (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).IsSubhypergraphPair (dmPosVerts base) (dmPosEdges base) := by
  refine ⟨dmPosVerts_subset_verts base, dmPosEdges_subset_edges base, fun e he v hv ↦ ?_⟩
  rw [mem_dmPosVerts_iff]
  exact fun Vhat Ehat hm ↦ (hm.1.2.2 e (dmPosEdges_subset_edges base he) v hv).resolve_right
    ((mem_dmPosEdges_iff.mp he).2 Vhat Ehat hm)

/-- **Dulmage–Mendelsohn subgraph property for `(V^+ ∪ V^0, E^+ ∪ E^0)`.** -/
theorem isSubhypergraphPair_dmPos_union_dmZero [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).IsSubhypergraphPair
      (dmPosVerts base ∪ dmZeroVerts base) (dmPosEdges base ∪ dmZeroEdges base) := by
  refine ⟨Finset.union_subset (dmPosVerts_subset_verts base) (dmZeroVerts_subset_verts base),
    Finset.union_subset (dmPosEdges_subset_edges base) (dmZeroEdges_subset_edges base),
    fun e he v hv ↦ ?_⟩
  have he_edges : e ∈ base.edges := (Finset.mem_union.mp he).elim
    (fun h ↦ dmPosEdges_subset_edges base h) (fun h ↦ dmZeroEdges_subset_edges base h)
  have hv_verts : v ∈ base.verts := base.inc_subset_verts he_edges hv
  by_contra hv_not
  have hv_neg : v ∈ dmNegVerts base := by
    rw [← dmPosVerts_union_dmZeroVerts_union_dmNegVerts base, Finset.mem_union] at hv_verts
    exact hv_verts.resolve_left hv_not
  have he_neg : e ∈ dmNegEdges base := mem_dmNegEdges_iff.mpr fun Vhat Ehat hm ↦
    (hm.1.2.2 e he_edges v hv).resolve_left ((mem_dmNegVerts_iff.mp hv_neg).2 Vhat Ehat hm)
  rcases Finset.mem_union.mp he with h | h
  · exact Finset.disjoint_left.mp (dmPosEdges_disjoint_dmNegEdges base) h he_neg
  · exact Finset.disjoint_left.mp (dmNegEdges_disjoint_dmZeroEdges base) he_neg h

end DulmageMendelsohnPartition

/-! ### Section 6 & Section 1 Dulmage–Mendelsohn spectral refinement (`main.tex` L567–598, L125–130)
-/

section SpectralRefinement

variable {V E : Type*}

/-- Union of vertex sets of spectral factors of `ofMultiHypergraph base` with density `α > 1`. -/
noncomputable def spectralVertsGtOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset V :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst

/-- Definitional unfolding of `spectralVertsGtOne base`. -/
lemma spectralVertsGtOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralVertsGtOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst := rfl

/-- Membership characterization of `spectralVertsGtOne base`. -/
@[simp, grind =] lemma mem_spectralVertsGtOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {v : V} :
    v ∈ spectralVertsGtOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 ∧ v ∈ p.1 := by
  simp [spectralVertsGtOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- Union of vertex sets of spectral factors of `ofMultiHypergraph base` with density `α = 1`. -/
noncomputable def spectralVertsEqOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset V :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst

/-- Definitional unfolding of `spectralVertsEqOne base`. -/
lemma spectralVertsEqOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralVertsEqOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst := rfl

/-- Membership characterization of `spectralVertsEqOne base`. -/
@[simp, grind =] lemma mem_spectralVertsEqOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {v : V} :
    v ∈ spectralVertsEqOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 ∧ v ∈ p.1 := by
  simp [spectralVertsEqOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- Union of vertex sets of spectral factors of `ofMultiHypergraph base` with density `α < 1`. -/
noncomputable def spectralVertsLtOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset V :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst

/-- Definitional unfolding of `spectralVertsLtOne base`. -/
lemma spectralVertsLtOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralVertsLtOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.fst := rfl

/-- Membership characterization of `spectralVertsLtOne base`. -/
@[simp, grind =] lemma mem_spectralVertsLtOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {v : V} :
    v ∈ spectralVertsLtOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 ∧ v ∈ p.1 := by
  simp [spectralVertsLtOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- Union of hyperedge sets of spectral factors of `ofMultiHypergraph base` with `α > 1`. -/
noncomputable def spectralEdgesGtOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset E :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd

/-- Definitional unfolding of `spectralEdgesGtOne base`. -/
lemma spectralEdgesGtOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralEdgesGtOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd := rfl

/-- Membership characterization of `spectralEdgesGtOne base`. -/
@[simp, grind =] lemma mem_spectralEdgesGtOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {e : E} :
    e ∈ spectralEdgesGtOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 ∧ e ∈ p.2 := by
  simp [spectralEdgesGtOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- Union of hyperedge sets of spectral factors of `ofMultiHypergraph base` with `α = 1`. -/
noncomputable def spectralEdgesEqOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset E :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd

/-- Definitional unfolding of `spectralEdgesEqOne base`. -/
lemma spectralEdgesEqOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralEdgesEqOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd := rfl

/-- Membership characterization of `spectralEdgesEqOne base`. -/
@[simp, grind =] lemma mem_spectralEdgesEqOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {e : E} :
    e ∈ spectralEdgesEqOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 ∧ e ∈ p.2 := by
  simp [spectralEdgesEqOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- Union of hyperedge sets of spectral factors of `ofMultiHypergraph base` with `α < 1`. -/
noncomputable def spectralEdgesLtOne [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) : Finset E :=
  (@Finset.filter (Finset V × Finset E)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1)
    (Classical.decPred _) (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd

/-- Definitional unfolding of `spectralEdgesLtOne base`. -/
lemma spectralEdgesLtOne_def [DecidableEq V] [DecidableEq E] (base : MultiHypergraph V E) :
    spectralEdgesLtOne base = (@Finset.filter (Finset V × Finset E)
      (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1) (Classical.decPred _)
      (ofMultiHypergraph base).spectralDecomposition.toFinset).biUnion Prod.snd := rfl

/-- Membership characterization of `spectralEdgesLtOne base`. -/
@[simp, grind =] lemma mem_spectralEdgesLtOne_iff [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} {e : E} :
    e ∈ spectralEdgesLtOne base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 ∧ e ∈ p.2 := by
  simp [spectralEdgesLtOne_def, @Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

private lemma pairwise_gt_map_mem_ne_lt {α : Type*} {L : List α} {f : α → ℝ}
    (hpw : (L.map f).Pairwise (· > ·)) {p q : α} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    f p > f q ∨ f q > f p := by
  induction L with
  | nil => simp at hp
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact False.elim (hne rfl)
    · exact Or.inl (hpw.1 (f q) (List.mem_map.mpr ⟨q, hq', rfl⟩))
    · exact Or.inr (hpw.1 (f p) (List.mem_map.mpr ⟨p, hp', rfl⟩))
    · exact ih hpw.2 hp' hq'

/-- Two spectral factors with the same density in a standing hypergraph must coincide. -/
theorem eq_of_mem_spectralDecomposition_pairAlpha_eq [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {p q : Finset V × Finset E}
    (hp : p ∈ (ofMultiHypergraph base).spectralDecomposition)
    (hq : q ∈ (ofMultiHypergraph base).spectralDecomposition)
    (hα : (ofMultiHypergraph base).pairAlpha p.1 p.2 =
      (ofMultiHypergraph base).pairAlpha q.1 q.2) : p = q := by
  by_contra hne
  have hpw := spectralDecomposition_pairAlpha_pairwise_gt (ofMultiHypergraph_hasPosWeights base) hs
  rcases pairwise_gt_map_mem_ne_lt hpw hp hq hne with hgt | hgt <;> linarith

/-- There is at most one spectral factor of `ofMultiHypergraph base` of density `1`. -/
theorem existsUnique_factor_pairAlpha_eq_one [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    (hex : ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1) :
    ∃! p, p ∈ (ofMultiHypergraph base).spectralDecomposition ∧
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 :=
  let ⟨p, hp, hα⟩ := hex
  ⟨p, ⟨hp, hα⟩, fun _ ⟨hq, hqα⟩ ↦
    eq_of_mem_spectralDecomposition_pairAlpha_eq hs hq hp (hqα.trans hα.symm)⟩

/-- `spectralVertsEqOne base` and `spectralEdgesEqOne base` coincide with the unique factor of
density `1` if one exists, and are both empty otherwise. -/
theorem spectralEqOne_eq_factor_or_empty [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    (∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
        (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 ∧
          spectralVertsEqOne base = p.1 ∧ spectralEdgesEqOne base = p.2) ∨
      (spectralVertsEqOne base = ∅ ∧ spectralEdgesEqOne base = ∅) := by
  by_cases hex : ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1
  · obtain ⟨p, hp, hα⟩ := hex
    refine Or.inl ⟨p, hp, hα, ?_, ?_⟩
    · ext v; rw [mem_spectralVertsEqOne_iff]
      refine ⟨fun ⟨q, hq, hqα, hv⟩ ↦ ?_, fun hv ↦ ⟨p, hp, hα, hv⟩⟩
      rwa [eq_of_mem_spectralDecomposition_pairAlpha_eq hs hq hp (hqα.trans hα.symm)] at hv
    · ext e; rw [mem_spectralEdgesEqOne_iff]
      refine ⟨fun ⟨q, hq, hqα, he⟩ ↦ ?_, fun he ↦ ⟨p, hp, hα, he⟩⟩
      rwa [eq_of_mem_spectralDecomposition_pairAlpha_eq hs hq hp (hqα.trans hα.symm)] at he
  · push Not at hex
    refine Or.inr ⟨Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
    · obtain ⟨p, hp, hα, _⟩ := mem_spectralVertsEqOne_iff.mp hv; exact hex p hp hα
    · obtain ⟨p, hp, hα, _⟩ := mem_spectralEdgesEqOne_iff.mp he; exact hex p hp hα

/-- All three vertex regime buckets lie inside `base.verts`. -/
lemma spectralVerts_subset_verts [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    spectralVertsGtOne base ⊆ base.verts ∧
      spectralVertsEqOne base ⊆ base.verts ∧ spectralVertsLtOne base ⊆ base.verts := by
  have hp := ofMultiHypergraph_hasPosWeights base
  exact ⟨fun _ hv ↦ let ⟨_, h, _, m⟩ := mem_spectralVertsGtOne_iff.mp hv
      (mem_spectralDecomposition_subset hp hs h).1 m,
    fun _ hv ↦ let ⟨_, h, _, m⟩ := mem_spectralVertsEqOne_iff.mp hv
      (mem_spectralDecomposition_subset hp hs h).1 m,
    fun _ hv ↦ let ⟨_, h, _, m⟩ := mem_spectralVertsLtOne_iff.mp hv
      (mem_spectralDecomposition_subset hp hs h).1 m⟩

/-- All three hyperedge regime buckets lie inside `base.edges`. -/
lemma spectralEdges_subset_edges [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    spectralEdgesGtOne base ⊆ base.edges ∧
      spectralEdgesEqOne base ⊆ base.edges ∧ spectralEdgesLtOne base ⊆ base.edges := by
  have hp := ofMultiHypergraph_hasPosWeights base
  exact ⟨fun _ he ↦ let ⟨_, h, _, m⟩ := mem_spectralEdgesGtOne_iff.mp he
      (mem_spectralDecomposition_subset hp hs h).2 m,
    fun _ he ↦ let ⟨_, h, _, m⟩ := mem_spectralEdgesEqOne_iff.mp he
      (mem_spectralDecomposition_subset hp hs h).2 m,
    fun _ he ↦ let ⟨_, h, _, m⟩ := mem_spectralEdgesLtOne_iff.mp he
      (mem_spectralDecomposition_subset hp hs h).2 m⟩

private lemma disjoint_of_pairwise_disjoint_map {α β : Type*} {L : List α} {f : α → Finset β}
    (hpw : (L.map f).Pairwise Disjoint) {p q : α} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    Disjoint (f p) (f q) := by
  induction L with | nil => simp at hp | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact False.elim (hne rfl)
    · exact hpw.1 (f q) (List.mem_map.mpr ⟨q, hq', rfl⟩)
    · exact (hpw.1 (f p) (List.mem_map.mpr ⟨p, hp', rfl⟩)).symm
    · exact ih hpw.2 hp' hq'

private lemma spectral_disjoint_of_ne {α β : Type*} {L : List α} {f : α → Finset β}
    (hpw : (L.map f).Pairwise Disjoint) (g : α → ℝ) (P Q : ℝ → Prop) {S₁ S₂ : Finset β}
    (h1 : ∀ x ∈ S₁, ∃ p ∈ L, P (g p) ∧ x ∈ f p) (h2 : ∀ x ∈ S₂, ∃ p ∈ L, Q (g p) ∧ x ∈ f p)
    (hPQ : ∀ r, P r → Q r → False) : Disjoint S₁ S₂ :=
  Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨p, hp, hPp, hxp⟩ := h1 x hx1; obtain ⟨q, hq, hQq, hxq⟩ := h2 x hx2
    exact Finset.disjoint_left.mp (disjoint_of_pairwise_disjoint_map hpw hp hq fun h ↦ by
      subst h; exact hPQ _ hPp hQq) hxp hxq

/-- The three vertex regime buckets `V_{>1}`, `V_1`, `V_{<1}` partition `base.verts`. -/
lemma spectralVerts_partition [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    Disjoint (spectralVertsGtOne base) (spectralVertsEqOne base) ∧
      Disjoint (spectralVertsGtOne base) (spectralVertsLtOne base) ∧
      Disjoint (spectralVertsEqOne base) (spectralVertsLtOne base) ∧
      spectralVertsGtOne base ∪ spectralVertsEqOne base ∪ spectralVertsLtOne base = base.verts := by
  have hpos := ofMultiHypergraph_hasPosWeights base
  have hpw := spectralDecomposition_verts_pairwise_disjoint hpos hs
  let αf : Finset V × Finset E → ℝ := fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2
  refine ⟨spectral_disjoint_of_ne hpw αf (1 < ·) (· = 1) (fun _ h ↦ mem_spectralVertsGtOne_iff.mp h)
      (fun _ h ↦ mem_spectralVertsEqOne_iff.mp h) (fun _ h1 h2 ↦ by linarith),
    spectral_disjoint_of_ne hpw αf (1 < ·) (· < 1) (fun _ h ↦ mem_spectralVertsGtOne_iff.mp h)
      (fun _ h ↦ mem_spectralVertsLtOne_iff.mp h) (fun _ h1 h2 ↦ by linarith),
    spectral_disjoint_of_ne hpw αf (· = 1) (· < 1) (fun _ h ↦ mem_spectralVertsEqOne_iff.mp h)
      (fun _ h ↦ mem_spectralVertsLtOne_iff.mp h) (fun _ h1 h2 ↦ by linarith), ?_⟩
  ext v; simp only [Finset.mem_union, mem_spectralVertsGtOne_iff, mem_spectralVertsEqOne_iff,
    mem_spectralVertsLtOne_iff]
  refine ⟨(fun | Or.inl (Or.inl ⟨_, hp, _, hv⟩) | Or.inl (Or.inr ⟨_, hp, _, hv⟩)
               | Or.inr ⟨_, hp, _, hv⟩ => (mem_spectralDecomposition_subset hpos hs hp).1 hv),
    fun hv ↦ by
      obtain ⟨p, hp, hvp⟩ := (mem_verts_iff_exists_mem_spectralDecomposition hpos hs v).mp hv
      rcases lt_trichotomy 1 ((ofMultiHypergraph base).pairAlpha p.1 p.2) with h | h | h
      exacts [Or.inl (Or.inl ⟨p, hp, h, hvp⟩), Or.inl (Or.inr ⟨p, hp, h.symm, hvp⟩),
        Or.inr ⟨p, hp, h, hvp⟩]⟩

/-- The three hyperedge regime buckets `E_{>1}`, `E_1`, `E_{<1}` partition `base.edges`. -/
lemma spectralEdges_partition [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    Disjoint (spectralEdgesGtOne base) (spectralEdgesEqOne base) ∧
      Disjoint (spectralEdgesGtOne base) (spectralEdgesLtOne base) ∧
      Disjoint (spectralEdgesEqOne base) (spectralEdgesLtOne base) ∧
      spectralEdgesGtOne base ∪ spectralEdgesEqOne base ∪ spectralEdgesLtOne base = base.edges := by
  have hpos := ofMultiHypergraph_hasPosWeights base
  have hpw := spectralDecomposition_edges_pairwise_disjoint hpos hs
  let αf : Finset V × Finset E → ℝ := fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2
  refine ⟨spectral_disjoint_of_ne hpw αf (1 < ·) (· = 1) (fun _ h ↦ mem_spectralEdgesGtOne_iff.mp h)
      (fun _ h ↦ mem_spectralEdgesEqOne_iff.mp h) (fun _ h1 h2 ↦ by linarith),
    spectral_disjoint_of_ne hpw αf (1 < ·) (· < 1) (fun _ h ↦ mem_spectralEdgesGtOne_iff.mp h)
      (fun _ h ↦ mem_spectralEdgesLtOne_iff.mp h) (fun _ h1 h2 ↦ by linarith),
    spectral_disjoint_of_ne hpw αf (· = 1) (· < 1) (fun _ h ↦ mem_spectralEdgesEqOne_iff.mp h)
      (fun _ h ↦ mem_spectralEdgesLtOne_iff.mp h) (fun _ h1 h2 ↦ by linarith), ?_⟩
  ext e; simp only [Finset.mem_union, mem_spectralEdgesGtOne_iff, mem_spectralEdgesEqOne_iff,
    mem_spectralEdgesLtOne_iff]
  refine ⟨(fun | Or.inl (Or.inl ⟨_, hp, _, he⟩) | Or.inl (Or.inr ⟨_, hp, _, he⟩)
               | Or.inr ⟨_, hp, _, he⟩ => (mem_spectralDecomposition_subset hpos hs hp).2 he),
    fun he ↦ by
      obtain ⟨p, hp, hep⟩ := (mem_edges_iff_exists_mem_spectralDecomposition hpos hs e).mp he
      rcases lt_trichotomy 1 ((ofMultiHypergraph base).pairAlpha p.1 p.2) with h | h | h
      exacts [Or.inl (Or.inl ⟨p, hp, h, hep⟩), Or.inl (Or.inr ⟨p, hp, h.symm, hep⟩),
        Or.inr ⟨p, hp, h, hep⟩]⟩

private lemma exists_take_of_pairwise_gt {α : Type*} {L : List α} {f : α → ℝ}
    (hpw : (L.map f).Pairwise (· > ·)) {P : ℝ → Prop}
    (hup : ∀ x y : ℝ, y < x → P y → P x) {p : α} (hp : p ∈ L) (hpP : P (f p)) :
    ∃ t : ℕ, p ∈ L.take t ∧ ∀ q ∈ L.take t, P (f q) := by
  induction L with | nil => simp at hp | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨1, by simp, fun q hq ↦ by
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq; rwa [hq]⟩
    · obtain ⟨t, hpt, hall⟩ := ih hpw.2 hp'
      refine ⟨t + 1, by simp [hpt], fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp (by simpa using hq) with rfl | hq'
      · exact hup (f q) (f p) (hpw.1 (f p) (List.mem_map.mpr ⟨p, hp', rfl⟩)) hpP
      · exact hall q hq'

private lemma mem_foldr_union_iff_dm {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma exists_vert_in_prefix_of_mem_edge [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {P : ℝ → Prop} (hup : ∀ x y : ℝ, y < x → P y → P x)
    {e : E} {v : V} (hv : v ∈ base.inc e) {p : Finset V × Finset E}
    (hp : p ∈ (ofMultiHypergraph base).spectralDecomposition) (hep : e ∈ p.2)
    (hPp : P ((ofMultiHypergraph base).pairAlpha p.1 p.2)) :
    ∃ q ∈ (ofMultiHypergraph base).spectralDecomposition,
      P ((ofMultiHypergraph base).pairAlpha q.1 q.2) ∧ v ∈ q.1 := by
  have hpos := ofMultiHypergraph_hasPosWeights base
  obtain ⟨t, hpt, hall⟩ := exists_take_of_pairwise_gt
    (spectralDecomposition_pairAlpha_pairwise_gt hpos hs) hup hp hPp
  have hsub := isSubhypergraphPair_take_spectralDecomposition hpos hs t
  have hv_take := hsub.2.2 e ((mem_foldr_union_iff_dm _ e).mpr
    ⟨p.2, List.mem_map.mpr ⟨p, hpt, rfl⟩, hep⟩) hv
  obtain ⟨_, hq_map, hvq⟩ := (mem_foldr_union_iff_dm _ v).mp hv_take
  obtain ⟨q, hqt, rfl⟩ := List.mem_map.mp hq_map
  exact ⟨q, List.mem_of_mem_take hqt, hall q hqt, hvq⟩

/-- `(V_{>1}, E_1 ∪ E_{<1})` is an exterior cover of `base`. -/
theorem isExteriorCover_spectral_gtOne_leOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    IsExteriorCover base (spectralVertsGtOne base)
      (spectralEdgesEqOne base ∪ spectralEdgesLtOne base) := by
  have hpos := ofMultiHypergraph_hasPosWeights base
  refine ⟨(spectralVerts_subset_verts hs).1, Finset.union_subset
    (spectralEdges_subset_edges hs).2.1 (spectralEdges_subset_edges hs).2.2, fun e he v hv ↦ ?_⟩
  obtain ⟨p, hp, hep⟩ := (mem_edges_iff_exists_mem_spectralDecomposition hpos hs e).mp he
  by_cases hgt : 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2
  · exact Or.inl (mem_spectralVertsGtOne_iff.mpr (exists_vert_in_prefix_of_mem_edge hs
      (fun _ _ hyx hy ↦ lt_trans hy hyx) hv hp hep hgt))
  · exact Or.inr ((lt_or_eq_of_le (not_lt.mp hgt)).elim
      (fun h ↦ Finset.mem_union_right _ (mem_spectralEdgesLtOne_iff.mpr ⟨p, hp, h, hep⟩))
      (fun h ↦ Finset.mem_union_left _ (mem_spectralEdgesEqOne_iff.mpr ⟨p, hp, h, hep⟩)))

/-- `(V_{>1} ∪ V_1, E_{<1})` is an exterior cover of `base`. -/
theorem isExteriorCover_spectral_geOne_ltOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    IsExteriorCover base (spectralVertsGtOne base ∪ spectralVertsEqOne base)
      (spectralEdgesLtOne base) := by
  have hpos := ofMultiHypergraph_hasPosWeights base
  refine ⟨Finset.union_subset (spectralVerts_subset_verts hs).1
    (spectralVerts_subset_verts hs).2.1, (spectralEdges_subset_edges hs).2.2,
    fun e he v hv ↦ ?_⟩
  obtain ⟨p, hp, hep⟩ := (mem_edges_iff_exists_mem_spectralDecomposition hpos hs e).mp he
  by_cases hge : 1 ≤ (ofMultiHypergraph base).pairAlpha p.1 p.2
  · obtain ⟨q, hq, hqge, hvq⟩ := exists_vert_in_prefix_of_mem_edge hs
      (fun _ _ hyx hy ↦ le_trans hy hyx.le) hv hp hep hge
    exact Or.inl ((lt_or_eq_of_le hqge).elim
      (fun h ↦ Finset.mem_union_left _ (mem_spectralVertsGtOne_iff.mpr ⟨q, hq, h, hvq⟩))
      (fun h ↦ Finset.mem_union_right _ (mem_spectralVertsEqOne_iff.mpr ⟨q, hq, h.symm, hvq⟩)))
  · exact Or.inr (mem_spectralEdgesLtOne_iff.mpr ⟨p, hp, lt_of_not_ge hge, hep⟩)

private lemma pairAlpha_restrict_dm (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E)
    (A : Finset V) (B : Finset E) : (H.restrict V' E').pairAlpha A B = H.pairAlpha A B := by
  rw [pairAlpha_def, pairAlpha_def, wtE_def, wtE_def, wtV_def, wtV_def, restrict_eWeight,
    restrict_vWeight]

private lemma factor_isStanding_and_maxAlpha [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    ∀ p ∈ H.spectralDecomposition, (H.restrict p.1 p.2).IsStanding ∧
      ∀ V₀ E₀, (H.restrict p.1 p.2).IsSubhypergraphPair V₀ E₀ → V₀.Nonempty →
        (H.restrict p.1 p.2).pairAlpha V₀ E₀ ≤ (H.restrict p.1 p.2).alpha := by
  have hind : ∀ (factors : List (Finset V × Finset E)) (H : WeightedHypergraph V E),
      H.HasPosWeights → H.IsStanding → IsSpectralDecomposition H factors →
      ∀ p ∈ factors, (H.restrict p.1 p.2).IsStanding ∧
        ∀ V₀ E₀, (H.restrict p.1 p.2).IsSubhypergraphPair V₀ E₀ → V₀.Nonempty →
          (H.restrict p.1 p.2).pairAlpha V₀ E₀ ≤ (H.restrict p.1 p.2).alpha := by
    intro factors; induction factors with
    | nil => intro _ _ _ _ _ hp; simp at hp
    | cons q rest ih =>
      intro H hposH hsH hspec p hp
      rw [isSpectralDecomposition_cons_iff] at hspec; rcases hspec with ⟨hV, rfl, hrest⟩
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact ⟨isStanding_restrict_maxDensest hposH hsH hV, fun _ _ hsub hne ↦
          restrict_maxDensest_pairAlpha_le_alpha hposH (fun _ he ↦ hsH.inc_nonempty he)
            hV hsub hne⟩
      · let Q := H.restrict (H.verts \ H.maxDensestVerts) (H.edges \ H.maxDensestEdges)
        have hQ_pos := hasPosWeights_restrict hposH (H.verts \ H.maxDensestVerts)
          (H.edges \ H.maxDensestEdges)
        have hQ_stand := isStanding_restrict_sdiff_maxDensest hposH hsH hV
        have hQ_sub := mem_spectralDecomposition_subset hQ_pos hQ_stand
          ((eq_spectralDecomposition_of_isSpectralDecomposition hrest) ▸ hp_rest)
        rw [restrict_verts_eq Finset.sdiff_subset,
          restrict_edges_eq Finset.sdiff_subset] at hQ_sub
        have hres_eq : Q.restrict p.1 p.2 = H.restrict p.1 p.2 := by
          rw [restrict_restrict, Finset.inter_eq_right.mpr hQ_sub.1,
            Finset.inter_eq_right.mpr hQ_sub.2]
        have hih := ih Q hQ_pos hQ_stand hrest p hp_rest; rwa [hres_eq] at hih
  exact hind H.spectralDecomposition H hpos hs
    (isSpectralDecomposition_spectralDecomposition hpos hs)

private lemma ofMultiHypergraph_restrict_wtE {base : MultiHypergraph V E}
    (V' : Finset V) (E' : Finset E) (B : Finset E) :
    ((ofMultiHypergraph base).restrict V' E').wtE B = (#B : ℝ) := by
  rw [wtE_def, restrict_eWeight, ← wtE_def, ofMultiHypergraph_wtE]

private lemma ofMultiHypergraph_restrict_wtV {base : MultiHypergraph V E}
    (V' : Finset V) (E' : Finset E) (A : Finset V) :
    ((ofMultiHypergraph base).restrict V' E').wtV A = (#A : ℝ) := by
  rw [wtV_def, restrict_vWeight, ← wtV_def, ofMultiHypergraph_wtV]

private lemma factor_cover_card_ge_one [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ (ofMultiHypergraph base).spectralDecomposition)
    {Vhat : Finset V} {Ehat : Finset E} (hcov : IsExteriorCover base Vhat Ehat)
    (hge : 1 ≤ (ofMultiHypergraph base).pairAlpha p.1 p.2) :
    #p.1 ≤ #(Vhat ∩ p.1) + #(Ehat ∩ p.2) ∧
      (1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 →
        #(Vhat ∩ p.1) + #(Ehat ∩ p.2) ≤ #p.1 → Vhat ∩ p.1 = p.1 ∧ Ehat ∩ p.2 = ∅) := by
  let H := ofMultiHypergraph base; have hpos := ofMultiHypergraph_hasPosWeights base
  have hmem := mem_spectralDecomposition_nonempty hpos hs hp
  have hsub_p := mem_spectralDecomposition_subset hpos hs hp
  have hfac := factor_isStanding_and_maxAlpha H hpos hs p hp
  let Hp := H.restrict p.1 p.2; let Vp := Vhat ∩ p.1; let Ep := Ehat ∩ p.2
  have hsub_cov : Hp.IsSubhypergraphPair Vp (p.2 \ Ep) := by
    refine ⟨(restrict_verts_eq hsub_p.1).symm ▸ Finset.inter_subset_right,
      (restrict_edges_eq hsub_p.2).symm ▸ Finset.sdiff_subset, fun e he v hv ↦ ?_⟩
    have he_diff := Finset.mem_sdiff.mp he; have hv_inc := mem_restrict_inc_iff.mp hv
    rcases hcov.2.2 e hv_inc.1 v hv_inc.2.2.1 with h | h
    · exact Finset.mem_inter.mpr ⟨h, hv_inc.2.2.2⟩
    · exact False.elim (he_diff.2 (Finset.mem_inter.mpr ⟨h, he_diff.1⟩))
  have hwt_le : Hp.wtE (p.2 \ Ep) ≤ Hp.alpha * Hp.wtV Vp := by
    by_cases hVp : Vp.Nonempty
    · exact (div_le_iff₀ (wtV_pos (hasPosWeights_restrict hpos _ _) hsub_cov.1 hVp)).mp
        (hfac.2 Vp (p.2 \ Ep) hsub_cov hVp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hVp; rw [hVp] at hsub_cov
      have hE0 : p.2 \ Ep = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
        Finset.notMem_empty _
          (hsub_cov.2.2 e he (hfac.1.inc_nonempty (hsub_cov.2.1 he)).choose_spec)
      rw [hVp, hE0, wtE_empty, wtV_empty, mul_zero]
  rw [ofMultiHypergraph_restrict_wtE, ofMultiHypergraph_restrict_wtV,
    restrict_alpha_eq_pairAlpha hsub_p.1 hsub_p.2] at hwt_le
  have hα_pos := spectralDecomposition_pairAlpha_pos hpos hs hp
  have hcardE : (#Ep : ℝ) + (#(p.2 \ Ep) : ℝ) = (#p.2 : ℝ) := by
    exact_mod_cast (by simpa [Ep, add_comm, Finset.inter_comm] using
      Finset.card_sdiff_add_card_inter p.2 Ehat)
  have hp_alpha : (#p.2 : ℝ) = H.pairAlpha p.1 p.2 * (#p.1 : ℝ) := by
    rw [ofMultiHypergraph_pairAlpha, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmem.1.card_pos.ne')]
  have hEp_le : (#Ep : ℝ) ≤ H.pairAlpha p.1 p.2 * (#Ep : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hge
  have hreal_le : (#p.1 : ℝ) ≤ (#Vp : ℝ) + (#Ep : ℝ) := le_of_mul_le_mul_left (by linarith) hα_pos
  have hcard_le : #p.1 ≤ #Vp + #Ep := by exact_mod_cast hreal_le
  refine ⟨hcard_le, fun hgt hle ↦ ?_⟩
  change #Vp + #Ep ≤ #p.1 at hle
  have hle_R : (#Vp : ℝ) + (#Ep : ℝ) ≤ (#p.1 : ℝ) := by exact_mod_cast hle
  have hEp0_R : (#Ep : ℝ) ≤ 0 := by nlinarith
  have hEp0 : #Ep = 0 := by exact_mod_cast le_antisymm hEp0_R (Nat.cast_nonneg _)
  have hVp_sub : Vp ⊆ p.1 := Finset.inter_subset_right
  have hVp_card : #p.1 ≤ #Vp := by omega
  exact ⟨Finset.eq_of_subset_of_card_le hVp_sub hVp_card, Finset.card_eq_zero.mp hEp0⟩

private lemma factor_cover_card_le_one [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ (ofMultiHypergraph base).spectralDecomposition)
    {Vhat : Finset V} {Ehat : Finset E} (hcov : IsExteriorCover base Vhat Ehat)
    (hle : (ofMultiHypergraph base).pairAlpha p.1 p.2 ≤ 1) :
    #p.2 ≤ #(Vhat ∩ p.1) + #(Ehat ∩ p.2) ∧
      ((ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 →
        #(Vhat ∩ p.1) + #(Ehat ∩ p.2) ≤ #p.2 → Vhat ∩ p.1 = ∅ ∧ Ehat ∩ p.2 = p.2) := by
  let H := ofMultiHypergraph base; have hpos := ofMultiHypergraph_hasPosWeights base
  have hmem := mem_spectralDecomposition_nonempty hpos hs hp
  have hsub_p := mem_spectralDecomposition_subset hpos hs hp
  have hfac := factor_isStanding_and_maxAlpha H hpos hs p hp
  let Hp := H.restrict p.1 p.2; have hHp_pos := hasPosWeights_restrict hpos p.1 p.2
  let Vp := Vhat ∩ p.1; let Ep := Ehat ∩ p.2
  have hdual_sub : Hp.dual.IsSubhypergraphPair Ep (p.1 \ Vp) := by
    refine ⟨by rw [dual_verts, restrict_edges_eq hsub_p.2]; exact Finset.inter_subset_right,
      by rw [dual_edges, restrict_verts_eq hsub_p.1]; exact Finset.sdiff_subset, fun v hv e he ↦ ?_⟩
    rw [dual_inc, mem_incEdges_iff] at he
    have hv_diff := Finset.mem_sdiff.mp hv; have he_inc := mem_restrict_inc_iff.mp he.2
    rcases hcov.2.2 e he_inc.1 v he_inc.2.2.1 with h | h
    · exact False.elim (hv_diff.2 (Finset.mem_inter.mpr ⟨h, hv_diff.1⟩))
    · exact Finset.mem_inter.mpr ⟨h, he_inc.2.1⟩
  have hdual_wt_le : Hp.dual.wtE (p.1 \ Vp) ≤ (Hp.alpha)⁻¹ * Hp.dual.wtV Ep := by
    by_cases hEp : Ep.Nonempty
    · exact (div_le_iff₀ (wtV_pos ((hasPosWeights_dual_iff Hp).mpr hHp_pos) hdual_sub.1 hEp)).mp
        (dual_pairAlpha_le_inv_of_forall_le hHp_pos (fun _ he ↦ hfac.1.inc_nonempty he)
          hfac.2 hdual_sub hEp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hEp; rw [hEp] at hdual_sub
      have hV0 : p.1 \ Vp = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        Finset.notMem_empty _ (hdual_sub.2.2 v hv
          (((isStanding_dual_iff Hp).mpr hfac.1).inc_nonempty (hdual_sub.2.1 hv)).choose_spec)
      rw [hEp, hV0, wtE_empty, wtV_empty, mul_zero]
  rw [wtE_dual, wtV_dual, ofMultiHypergraph_restrict_wtV, ofMultiHypergraph_restrict_wtE,
    restrict_alpha_eq_pairAlpha hsub_p.1 hsub_p.2] at hdual_wt_le
  have hα_pos := spectralDecomposition_pairAlpha_pos hpos hs hp
  have hmul_le : H.pairAlpha p.1 p.2 * (#(p.1 \ Vp) : ℝ) ≤ (#Ep : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hdual_wt_le hα_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hm
  have hcardV : (#Vp : ℝ) + (#(p.1 \ Vp) : ℝ) = (#p.1 : ℝ) := by
    exact_mod_cast (by simpa [Vp, add_comm, Finset.inter_comm] using
      Finset.card_sdiff_add_card_inter p.1 Vhat)
  have hp_alpha : (#p.2 : ℝ) = H.pairAlpha p.1 p.2 * (#p.1 : ℝ) := by
    rw [ofMultiHypergraph_pairAlpha, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmem.1.card_pos.ne')]
  have hmul_split : H.pairAlpha p.1 p.2 * (#p.1 : ℝ) =
      H.pairAlpha p.1 p.2 * (#Vp : ℝ) + H.pairAlpha p.1 p.2 * (#(p.1 \ Vp) : ℝ) := by
    rw [← hcardV, mul_add]
  have hVp_le : H.pairAlpha p.1 p.2 * (#Vp : ℝ) ≤ (#Vp : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hle
  have hreal_le : (#p.2 : ℝ) ≤ (#Vp : ℝ) + (#Ep : ℝ) := by linarith
  have hcard_le : #p.2 ≤ #Vp + #Ep := by exact_mod_cast hreal_le
  refine ⟨hcard_le, fun hlt hle' ↦ ?_⟩
  change #Vp + #Ep ≤ #p.2 at hle'
  have hle_R : (#Vp : ℝ) + (#Ep : ℝ) ≤ (#p.2 : ℝ) := by exact_mod_cast hle'
  have hVp0_R : (#Vp : ℝ) ≤ 0 := by nlinarith
  have hVp0 : #Vp = 0 := by exact_mod_cast le_antisymm hVp0_R (Nat.cast_nonneg _)
  have hEp_sub : Ep ⊆ p.2 := Finset.inter_subset_right
  have hEp_card : #p.2 ≤ #Ep := by omega
  exact ⟨Finset.card_eq_zero.mp hVp0, Finset.eq_of_subset_of_card_le hEp_sub hEp_card⟩

private lemma card_eq_sum_inter_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (hpw : L.Pairwise Disjoint) (S : Finset α)
    (hS : S ⊆ L.foldr (· ∪ ·) ∅) : #S = (L.map (fun A ↦ #(S ∩ A))).sum := by
  induction L generalizing S with
  | nil => simp only [List.foldr_nil, Finset.subset_empty] at hS; simp [hS]
  | cons A rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint (S ∩ A) (S \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hsplit : S = (S ∩ A) ∪ (S \ A) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsub_rest : S \ A ⊆ rest.foldr (· ∪ ·) ∅ := fun x hx ↦
      (Finset.mem_union.mp (by simpa using hS (Finset.mem_sdiff.mp hx).1)).elim
        (fun h ↦ False.elim ((Finset.mem_sdiff.mp hx).2 h)) id
    have hmap_eq : rest.map (fun B ↦ #((S \ A) ∩ B)) = rest.map (fun B ↦ #(S ∩ B)) := by
      refine List.map_congr_left fun B hB ↦ congrArg Finset.card (by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hxS, _⟩, hxB⟩ ↦ ⟨hxS, hxB⟩, fun ⟨hxS, hxB⟩ ↦
          ⟨⟨hxS, fun hxA ↦ Finset.disjoint_left.mp (hpw.1 B hB) hxA hxB⟩, hxB⟩⟩)
    rw [List.map_cons, List.sum_cons,
      ← (ih hpw.2 (S \ A) hsub_rest).trans (congrArg List.sum hmap_eq),
      ← Finset.card_union_of_disjoint hdisj, ← hsplit]

private lemma card_spectral_inter {γ : Type*} (L : List (Finset V × Finset E))
    (proj : Finset V × Finset E → Finset γ) (hpw : (L.map proj).Pairwise Disjoint)
    (P : Finset V × Finset E → Prop) [DecidablePred P] (S : Finset γ)
    (hS : ∀ x : γ, x ∈ S ↔ ∃ p ∈ L, P p ∧ x ∈ proj p) :
    #S = (L.map fun p ↦ if P p then #(proj p) else 0).sum := by
  classical
  have hS_sub : S ⊆ (L.map proj).foldr (· ∪ ·) ∅ := fun x hx ↦
    let ⟨p, hp, _, hxp⟩ := (hS x).mp hx
    (mem_foldr_union_iff_dm _ x).mpr ⟨proj p, List.mem_map.mpr ⟨p, hp, rfl⟩, hxp⟩
  rw [card_eq_sum_inter_of_pairwise_disjoint (L.map proj) hpw S hS_sub, List.map_map]
  congr 1; refine List.map_congr_left fun p hp ↦ ?_; dsimp only [Function.comp_def]
  split_ifs with hPp
  · rw [Finset.inter_eq_right.mpr fun x hx ↦ (hS x).mpr ⟨p, hp, hPp, hx⟩]
  · have hinter : S ∩ proj p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxp⟩
      obtain ⟨q, hq, hPq, hxq⟩ := (hS x).mp hxS
      exact Finset.disjoint_left.mp (disjoint_of_pairwise_disjoint_map hpw hq hp
        fun h ↦ by subst h; exact hPp hPq) hxq hxp
    rw [hinter, Finset.card_empty]

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with | nil => simp | cons a rest ih => simp [ih]; omega

private lemma list_sum_le_sum {α : Type*} {L : List α} {f g : α → ℕ}
    (hle : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with | nil => simp | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a List.mem_cons_self)
      (ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx))

private lemma list_eq_of_sum_le_and_forall_le {α : Type*} {L : List α} {f g : α → ℕ}
    (hle : ∀ x ∈ L, f x ≤ g x) (hsum : (L.map g).sum ≤ (L.map f).sum) :
    ∀ x ∈ L, g x ≤ f x := by
  induction L with
  | nil => intro _ h; simp at h
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha := hle a List.mem_cons_self
    have hrest := list_sum_le_sum fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ih (fun y hy ↦ hle y (List.mem_cons_of_mem a hy)) (by omega) x hx'

private lemma exteriorCover_card_sum_eq [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {Vhat : Finset V} {Ehat : Finset E} (hcov : IsExteriorCover base Vhat Ehat) :
    #Vhat + #Ehat = ((ofMultiHypergraph base).spectralDecomposition.map
      fun p ↦ #(Vhat ∩ p.1) + #(Ehat ∩ p.2)).sum := by
  let H := ofMultiHypergraph base; have hpos := ofMultiHypergraph_hasPosWeights base
  have hV_sub : Vhat ⊆ (H.spectralDecomposition.map Prod.fst).foldr (· ∪ ·) ∅ := by
    rw [foldr_union_spectralDecomposition_verts hpos hs]; exact hcov.1
  have hE_sub : Ehat ⊆ (H.spectralDecomposition.map Prod.snd).foldr (· ∪ ·) ∅ := by
    rw [foldr_union_spectralDecomposition_edges hpos hs]; exact hcov.2.1
  have hV_card := card_eq_sum_inter_of_pairwise_disjoint (H.spectralDecomposition.map Prod.fst)
    (spectralDecomposition_verts_pairwise_disjoint hpos hs) Vhat hV_sub
  have hE_card := card_eq_sum_inter_of_pairwise_disjoint (H.spectralDecomposition.map Prod.snd)
    (spectralDecomposition_edges_pairwise_disjoint hpos hs) Ehat hE_sub
  rw [List.map_map] at hV_card hE_card; rw [hV_card, hE_card, ← list_sum_add]; rfl

private lemma card_spectral_gtOne_leOne_sum [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    #(spectralVertsGtOne base) + #(spectralEdgesEqOne base ∪ spectralEdgesLtOne base) =
      ((ofMultiHypergraph base).spectralDecomposition.map
        fun p ↦ (if 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 then #p.1 else 0) +
          (if (ofMultiHypergraph base).pairAlpha p.1 p.2 ≤ 1 then #p.2 else 0)).sum := by
  classical
  have hpos := ofMultiHypergraph_hasPosWeights base
  have hV := card_spectral_inter _ Prod.fst (spectralDecomposition_verts_pairwise_disjoint hpos hs)
    (fun p ↦ 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2) (spectralVertsGtOne base)
    fun _ ↦ mem_spectralVertsGtOne_iff
  have hE := card_spectral_inter _ Prod.snd (spectralDecomposition_edges_pairwise_disjoint hpos hs)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 ≤ 1)
    (spectralEdgesEqOne base ∪ spectralEdgesLtOne base) fun e ↦ by
    simp only [Finset.mem_union, mem_spectralEdgesEqOne_iff, mem_spectralEdgesLtOne_iff]
    exact ⟨(fun | Or.inl ⟨p, hp, h, he⟩ => ⟨p, hp, h.le, he⟩
                 | Or.inr ⟨p, hp, h, he⟩ => ⟨p, hp, h.le, he⟩),
      fun ⟨p, hp, hle, he⟩ ↦ (lt_or_eq_of_le hle).elim
        (fun h ↦ Or.inr ⟨p, hp, h, he⟩) (fun h ↦ Or.inl ⟨p, hp, h, he⟩)⟩
  rw [hV, hE, ← list_sum_add]

/-- **Minimality of the spectral exterior cover `(V_{>1}, E_1 ∪ E_{<1})`.** -/
theorem isMinimalExteriorCover_spectral_gtOne_leOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    IsMinimalExteriorCover base (spectralVertsGtOne base)
      (spectralEdgesEqOne base ∪ spectralEdgesLtOne base) := by
  refine ⟨isExteriorCover_spectral_gtOne_leOne hs, fun V' E' hcov ↦ ?_⟩
  rw [card_spectral_gtOne_leOne_sum hs, exteriorCover_card_sum_eq hs hcov]
  refine list_sum_le_sum fun p hp ↦ ?_
  by_cases hgt : 1 < (ofMultiHypergraph base).pairAlpha p.1 p.2
  · simp only [hgt, not_le.mpr hgt, ↓reduceIte, add_zero]
    exact (factor_cover_card_ge_one hs hp hcov hgt.le).1
  · have hle := le_of_not_gt hgt; simp only [hgt, hle, ↓reduceIte, zero_add]
    exact (factor_cover_card_le_one hs hp hcov hle).1

/-- **Minimality of the spectral exterior cover `(V_{>1} ∪ V_1, E_{<1})`.** -/
theorem isMinimalExteriorCover_spectral_geOne_ltOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    IsMinimalExteriorCover base (spectralVertsGtOne base ∪ spectralVertsEqOne base)
      (spectralEdgesLtOne base) := by
  classical
  have hpos := ofMultiHypergraph_hasPosWeights base
  refine ⟨isExteriorCover_spectral_geOne_ltOne hs, fun V' E' hcov ↦ ?_⟩
  have hV := card_spectral_inter _ Prod.fst (spectralDecomposition_verts_pairwise_disjoint hpos hs)
    (fun p ↦ 1 ≤ (ofMultiHypergraph base).pairAlpha p.1 p.2)
    (spectralVertsGtOne base ∪ spectralVertsEqOne base) fun v ↦ by
    simp only [Finset.mem_union, mem_spectralVertsGtOne_iff, mem_spectralVertsEqOne_iff]
    exact ⟨(fun | Or.inl ⟨p, hp, h, hv⟩ => ⟨p, hp, h.le, hv⟩
                 | Or.inr ⟨p, hp, h, hv⟩ => ⟨p, hp, h.ge, hv⟩),
      fun ⟨p, hp, hge, hv⟩ ↦ (lt_or_eq_of_le hge).elim
        (fun h ↦ Or.inl ⟨p, hp, h, hv⟩) (fun h ↦ Or.inr ⟨p, hp, h.symm, hv⟩)⟩
  have hE := card_spectral_inter _ Prod.snd (spectralDecomposition_edges_pairwise_disjoint hpos hs)
    (fun p ↦ (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1)
    (spectralEdgesLtOne base) fun _ ↦ mem_spectralEdgesLtOne_iff
  rw [hV, hE, ← list_sum_add, exteriorCover_card_sum_eq hs hcov]
  refine list_sum_le_sum fun p hp ↦ ?_
  by_cases hge : 1 ≤ (ofMultiHypergraph base).pairAlpha p.1 p.2
  · simp only [hge, not_lt.mpr hge, ↓reduceIte, add_zero]
    exact (factor_cover_card_ge_one hs hp hcov hge).1
  · have hlt := lt_of_not_ge hge; simp only [hge, hlt, ↓reduceIte, zero_add]
    exact (factor_cover_card_le_one hs hp hcov hlt.le).1

private lemma minimalExteriorCover_factor_eq [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding)
    {Vhat : Finset V} {Ehat : Finset E} (hmin : IsMinimalExteriorCover base Vhat Ehat)
    {p : Finset V × Finset E} (hp : p ∈ (ofMultiHypergraph base).spectralDecomposition) :
    (1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 → Vhat ∩ p.1 = p.1 ∧ Ehat ∩ p.2 = ∅) ∧
      ((ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 → Vhat ∩ p.1 = ∅ ∧ Ehat ∩ p.2 = p.2) := by
  have hle_sum := hmin.2 _ _ (isExteriorCover_spectral_gtOne_leOne hs)
  rw [card_spectral_gtOne_leOne_sum hs, exteriorCover_card_sum_eq hs hmin.1] at hle_sum
  have hterm_le : ∀ q ∈ (ofMultiHypergraph base).spectralDecomposition,
      (if 1 < (ofMultiHypergraph base).pairAlpha q.1 q.2 then #q.1 else 0) +
        (if (ofMultiHypergraph base).pairAlpha q.1 q.2 ≤ 1 then #q.2 else 0) ≤
        #(Vhat ∩ q.1) + #(Ehat ∩ q.2) := fun q hq ↦ by
    by_cases hgt : 1 < (ofMultiHypergraph base).pairAlpha q.1 q.2
    · simp only [hgt, not_le.mpr hgt, ↓reduceIte, add_zero]
      exact (factor_cover_card_ge_one hs hq hmin.1 hgt.le).1
    · have hle := le_of_not_gt hgt; simp only [hgt, hle, ↓reduceIte, zero_add]
      exact (factor_cover_card_le_one hs hq hmin.1 hle).1
  have hrev := list_eq_of_sum_le_and_forall_le hterm_le hle_sum p hp
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · simp only [hgt, not_le.mpr hgt, ↓reduceIte, add_zero] at hrev
    exact (factor_cover_card_ge_one hs hp hmin.1 hgt.le).2 hgt hrev
  · simp only [not_lt.mpr hlt.le, hlt.le, ↓reduceIte, zero_add] at hrev
    exact (factor_cover_card_le_one hs hp hmin.1 hlt.le).2 hlt hrev

/-- **Main Dulmage–Mendelsohn Refinement Theorem.** For any standing unweighted finite
multi-hypergraph `base`, the six Dulmage–Mendelsohn parts coincide identically with the spectral
unions in the regimes `\alpha > 1`, `\alpha = 1`, and `\alpha < 1`. -/
theorem dulmageMendelsohn_eq_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmPosVerts base = spectralVertsGtOne base ∧
      dmZeroVerts base = spectralVertsEqOne base ∧
      dmNegVerts base = spectralVertsLtOne base ∧
      dmPosEdges base = spectralEdgesGtOne base ∧
      dmZeroEdges base = spectralEdgesEqOne base ∧
      dmNegEdges base = spectralEdgesLtOne base := by
  have hVp := spectralVerts_partition hs; have hEp := spectralEdges_partition hs
  have hposV : dmPosVerts base = spectralVertsGtOne base := Finset.Subset.antisymm
    (fun _ hv ↦ mem_dmPosVerts_iff.mp hv _ _ (isMinimalExteriorCover_spectral_gtOne_leOne hs))
    (fun _ hv ↦ let ⟨_, hp, hgt, hvp⟩ := mem_spectralVertsGtOne_iff.mp hv
      mem_dmPosVerts_iff.mpr fun _ _ hm ↦ (Finset.mem_inter.mp (by
        have hV := ((minimalExteriorCover_factor_eq hs hm hp).1 hgt).1; rwa [hV])).1)
  have hnegV : dmNegVerts base = spectralVertsLtOne base := Finset.Subset.antisymm
    (fun _ hv ↦ by
      have hv_v := dmNegVerts_subset_verts base hv; rw [← hVp.2.2.2, Finset.mem_union] at hv_v
      exact hv_v.resolve_left ((mem_dmNegVerts_iff.mp hv).2 _ _
        (isMinimalExteriorCover_spectral_geOne_ltOne hs)))
    (fun v hv ↦ let ⟨_, hp, hlt, hvp⟩ := mem_spectralVertsLtOne_iff.mp hv
      mem_dmNegVerts_iff.mpr ⟨(spectralVerts_subset_verts hs).2.2 hv, fun _ _ hm hin ↦
        Finset.notMem_empty v (((minimalExteriorCover_factor_eq hs hm hp).2 hlt).1 ▸
          Finset.mem_inter.mpr ⟨hin, hvp⟩)⟩)
  have hzeroV : dmZeroVerts base = spectralVertsEqOne base := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ mem_dmZeroVerts_iff_notMem.mpr
      ⟨(spectralVerts_subset_verts hs).2.1 hv,
        hposV ▸ Finset.disjoint_right.mp hVp.1 hv, hnegV ▸ Finset.disjoint_left.mp hVp.2.2.1 hv⟩⟩
    have hvv := dmZeroVerts_subset_verts base hv
    rw [← hVp.2.2.2, Finset.mem_union, Finset.mem_union] at hvv
    rcases hvv with (h | h) | h
    · exact False.elim (Finset.disjoint_right.mp (dmPosVerts_disjoint_dmZeroVerts base) hv
        (hposV ▸ h))
    · exact h
    · exact False.elim (Finset.disjoint_right.mp (dmNegVerts_disjoint_dmZeroVerts base) hv
        (hnegV ▸ h))
  have hposE : dmPosEdges base = spectralEdgesGtOne base := Finset.Subset.antisymm
    (fun _ he ↦ by
      have hee := dmPosEdges_subset_edges base he
      have hnot := (mem_dmPosEdges_iff.mp he).2 _ _ (isMinimalExteriorCover_spectral_gtOne_leOne hs)
      rw [← hEp.2.2.2, Finset.mem_union, Finset.mem_union] at hee
      rcases hee with (h | h) | h
      · exact h
      · exact False.elim (hnot (Finset.mem_union_left _ h))
      · exact False.elim (hnot (Finset.mem_union_right _ h)))
    (fun e he ↦ let ⟨_, hp, hgt, hep⟩ := mem_spectralEdgesGtOne_iff.mp he
      mem_dmPosEdges_iff.mpr ⟨(spectralEdges_subset_edges hs).1 he, fun _ _ hm hin ↦
        Finset.notMem_empty e (((minimalExteriorCover_factor_eq hs hm hp).1 hgt).2 ▸
          Finset.mem_inter.mpr ⟨hin, hep⟩)⟩)
  have hnegE : dmNegEdges base = spectralEdgesLtOne base := Finset.Subset.antisymm
    (fun _ he ↦ mem_dmNegEdges_iff.mp he _ _ (isMinimalExteriorCover_spectral_geOne_ltOne hs))
    (fun _ he ↦ let ⟨_, hp, hlt, hep⟩ := mem_spectralEdgesLtOne_iff.mp he
      mem_dmNegEdges_iff.mpr fun _ _ hm ↦ (Finset.mem_inter.mp (by
        have hE := ((minimalExteriorCover_factor_eq hs hm hp).2 hlt).2; rwa [hE])).1)
  have hzeroE : dmZeroEdges base = spectralEdgesEqOne base := by
    ext e; refine ⟨fun he ↦ ?_, fun he ↦ mem_dmZeroEdges_iff_notMem.mpr
      ⟨(spectralEdges_subset_edges hs).2.1 he,
        hposE ▸ Finset.disjoint_right.mp hEp.1 he, hnegE ▸ Finset.disjoint_left.mp hEp.2.2.1 he⟩⟩
    have hee := dmZeroEdges_subset_edges base he
    rw [← hEp.2.2.2, Finset.mem_union, Finset.mem_union] at hee
    rcases hee with (h | h) | h
    · exact False.elim (Finset.disjoint_right.mp (dmPosEdges_disjoint_dmZeroEdges base) he
        (hposE ▸ h))
    · exact h
    · exact False.elim (Finset.disjoint_right.mp (dmNegEdges_disjoint_dmZeroEdges base) he
        (hnegE ▸ h))
  exact ⟨hposV, hzeroV, hnegV, hposE, hzeroE, hnegE⟩

/-- Individual component theorem: `dmPosVerts base = spectralVertsGtOne base`. -/
theorem dmPosVerts_eq_spectralVertsGtOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmPosVerts base = spectralVertsGtOne base := (dulmageMendelsohn_eq_spectralDecomposition hs).1

/-- Individual component theorem: `dmZeroVerts base = spectralVertsEqOne base`. -/
theorem dmZeroVerts_eq_spectralVertsEqOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmZeroVerts base = spectralVertsEqOne base :=
  (dulmageMendelsohn_eq_spectralDecomposition hs).2.1

/-- Individual component theorem: `dmNegVerts base = spectralVertsLtOne base`. -/
theorem dmNegVerts_eq_spectralVertsLtOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmNegVerts base = spectralVertsLtOne base :=
  (dulmageMendelsohn_eq_spectralDecomposition hs).2.2.1

/-- Individual component theorem: `dmPosEdges base = spectralEdgesGtOne base`. -/
theorem dmPosEdges_eq_spectralEdgesGtOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmPosEdges base = spectralEdgesGtOne base :=
  (dulmageMendelsohn_eq_spectralDecomposition hs).2.2.2.1

/-- Individual component theorem: `dmZeroEdges base = spectralEdgesEqOne base`. -/
theorem dmZeroEdges_eq_spectralEdgesEqOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmZeroEdges base = spectralEdgesEqOne base :=
  (dulmageMendelsohn_eq_spectralDecomposition hs).2.2.2.2.1

/-- Individual component theorem: `dmNegEdges base = spectralEdgesLtOne base`. -/
theorem dmNegEdges_eq_spectralEdgesLtOne [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) :
    dmNegEdges base = spectralEdgesLtOne base :=
  (dulmageMendelsohn_eq_spectralDecomposition hs).2.2.2.2.2

/-- Membership characterization of `dmPosVerts base` via spectral factors with `α > 1`. -/
theorem mem_dmPosVerts_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {v : V} :
    v ∈ dmPosVerts base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 ∧ v ∈ p.1 :=
  (dmPosVerts_eq_spectralVertsGtOne hs ▸ mem_spectralVertsGtOne_iff)

/-- Membership characterization of `dmZeroVerts base` via spectral factors with `α = 1`. -/
theorem mem_dmZeroVerts_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {v : V} :
    v ∈ dmZeroVerts base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 ∧ v ∈ p.1 :=
  (dmZeroVerts_eq_spectralVertsEqOne hs ▸ mem_spectralVertsEqOne_iff)

/-- Membership characterization of `dmNegVerts base` via spectral factors with `α < 1`. -/
theorem mem_dmNegVerts_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {v : V} :
    v ∈ dmNegVerts base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 ∧ v ∈ p.1 :=
  (dmNegVerts_eq_spectralVertsLtOne hs ▸ mem_spectralVertsLtOne_iff)

/-- Membership characterization of `dmPosEdges base` via spectral factors with `α > 1`. -/
theorem mem_dmPosEdges_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {e : E} :
    e ∈ dmPosEdges base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      1 < (ofMultiHypergraph base).pairAlpha p.1 p.2 ∧ e ∈ p.2 :=
  (dmPosEdges_eq_spectralEdgesGtOne hs ▸ mem_spectralEdgesGtOne_iff)

/-- Membership characterization of `dmZeroEdges base` via spectral factors with `α = 1`. -/
theorem mem_dmZeroEdges_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {e : E} :
    e ∈ dmZeroEdges base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 = 1 ∧ e ∈ p.2 :=
  (dmZeroEdges_eq_spectralEdgesEqOne hs ▸ mem_spectralEdgesEqOne_iff)

/-- Membership characterization of `dmNegEdges base` via spectral factors with `α < 1`. -/
theorem mem_dmNegEdges_iff_exists_spectralFactor [DecidableEq V] [DecidableEq E]
    {base : MultiHypergraph V E} (hs : (ofMultiHypergraph base).IsStanding) {e : E} :
    e ∈ dmNegEdges base ↔ ∃ p ∈ (ofMultiHypergraph base).spectralDecomposition,
      (ofMultiHypergraph base).pairAlpha p.1 p.2 < 1 ∧ e ∈ p.2 :=
  (dmNegEdges_eq_spectralEdgesLtOne hs ▸ mem_spectralEdgesLtOne_iff)

end SpectralRefinement

/-! ### Non-vacuity witness on `threeLevelUnweightedBase` (`Witnesses.lean`) -/

section Witness

/-- **Non-vacuity witness for the Dulmage–Mendelsohn spectral refinement theorem.**
On the connected, non-uniform unweighted hypergraph `threeLevelUnweightedBase`, the spectral
decomposition is `[({0, 1}, {0, 1, 2}), ({2}, {3}), ({3, 4}, {4})]` with densities
`3/2 > 1 > 1/2`, so `V^+ = {0, 1}`, `V^0 = {2}`, `V^- = {3, 4}`, `E^+ = {0, 1, 2}`,
`E^0 = {3}`, `E^- = {4}`, with minimal exterior covers `({0, 1}, {3, 4})` and
`({0, 1, 2}, {4})`. -/
theorem threeLevelUnweightedBase_dm_spec :
    (ofMultiHypergraph threeLevelUnweightedBase).spectralDecomposition =
        [(({0, 1} : Finset (Fin 5)), ({0, 1, 2} : Finset (Fin 5))),
         (({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))),
         (({3, 4} : Finset (Fin 5)), ({4} : Finset (Fin 5)))] ∧
      dmPosVerts threeLevelUnweightedBase = {0, 1} ∧
      dmZeroVerts threeLevelUnweightedBase = {2} ∧
      dmNegVerts threeLevelUnweightedBase = {3, 4} ∧
      dmPosEdges threeLevelUnweightedBase = {0, 1, 2} ∧
      dmZeroEdges threeLevelUnweightedBase = {3} ∧
      dmNegEdges threeLevelUnweightedBase = {4} ∧
      IsMinimalExteriorCover threeLevelUnweightedBase {0, 1} {3, 4} ∧
      IsMinimalExteriorCover threeLevelUnweightedBase {0, 1, 2} {4} := by
  have hw := threeLevelUnweightedWitness_spec
  have hpos := hw.1; have hstand := hw.2.1; have hsub1 := hw.2.2.2.2.1
  have hp1 := hw.2.2.2.2.2.1; have hp2 := hw.2.2.2.2.2.2.2.1
  have hp3 := hw.2.2.2.2.2.2.2.2.1; have hle0 := hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hle1 := hw.2.2.2.2.2.2.2.2.2.2.2.2.1; have hle2 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hV_sd1 : threeLevelUnweightedHypergraph.verts \ ({0, 1} : Finset (Fin 5)) =
      {2, 3, 4} := by rw [show threeLevelUnweightedHypergraph.verts = Finset.univ from rfl]; decide
  have hE_sd1 : threeLevelUnweightedHypergraph.edges \ ({0, 1, 2} : Finset (Fin 5)) =
      {3, 4} := by rw [show threeLevelUnweightedHypergraph.edges = Finset.univ from rfl]; decide
  let Q₁ := threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5)) {3, 4}
  have hQ₁V : Q₁.verts = {2, 3, 4} := restrict_verts_eq (Finset.subset_univ _)
  have hQ₁E : Q₁.edges = {3, 4} := restrict_edges_eq (Finset.subset_univ _)
  have hQ₁_ne : Q₁.verts.Nonempty := by rw [hQ₁V]; exact ⟨2, by decide⟩
  have hmax1 : ({0, 1} : Finset (Fin 5)) = threeLevelUnweightedHypergraph.maxDensestVerts ∧
      ({0, 1, 2} : Finset (Fin 5)) = threeLevelUnweightedHypergraph.maxDensestEdges := by
    refine eq_maxDensest_of_quotient_lt hpos (fun _ he ↦ hstand.inc_nonempty he)
      hsub1 ⟨0, by decide⟩ (hp1.trans (le_antisymm ((maxSubhypergraphAlpha_le_iff
        ⟨0, by decide⟩).mpr hle0)
        (hp1 ▸ pairAlpha_le_maxSubhypergraphAlpha hsub1 ⟨0, by decide⟩)).symm) fun _ ↦ ?_
    rw [hV_sd1, hE_sd1]
    have hQ₁_max : Q₁.maxSubhypergraphAlpha ≤ 1 := (maxSubhypergraphAlpha_le_iff hQ₁_ne).mpr hle1
    have h0_max : threeLevelUnweightedHypergraph.maxSubhypergraphAlpha = 3 / 2 :=
      le_antisymm ((maxSubhypergraphAlpha_le_iff ⟨0, by decide⟩).mpr hle0)
        (hp1 ▸ pairAlpha_le_maxSubhypergraphAlpha hsub1 ⟨0, by decide⟩)
    linarith
  have hQ₁_stand : Q₁.IsStanding := by
    have hs := isStanding_restrict_sdiff_maxDensest hpos hstand ⟨0, by decide⟩
    rwa [← hmax1.1, ← hmax1.2, hV_sd1, hE_sd1] at hs
  have hQ₁_pos : Q₁.HasPosWeights := hasPosWeights_restrict hpos _ _
  have hQ₁_sub2 : Q₁.IsSubhypergraphPair ({2} : Finset (Fin 5)) {3} := by
    refine ⟨hQ₁V ▸ by decide, hQ₁E ▸ by decide, fun e he v hv ↦ ?_⟩
    rw [Finset.mem_singleton.mp he] at hv
    have hv' := (mem_restrict_inc_iff.mp hv).2.2
    have hv_inc : v ∈ ({0, 2} : Finset (Fin 5)) := hv'.1
    have hv_mem : v ∈ ({2, 3, 4} : Finset (Fin 5)) := hv'.2
    fin_cases v <;> first | exact False.elim (by revert hv_inc hv_mem; decide) | decide
  let Q₂ := threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5)) {4}
  have hQ₂_eq : Q₁.restrict (Q₁.verts \ ({2} : Finset (Fin 5)))
      (Q₁.edges \ ({3} : Finset (Fin 5))) = Q₂ := by
    rw [show Q₁.verts \ ({2} : Finset (Fin 5)) = {3, 4} from by rw [hQ₁V]; decide,
      show Q₁.edges \ ({3} : Finset (Fin 5)) = {4} from by rw [hQ₁E]; decide, restrict_restrict,
      show ({2, 3, 4} : Finset (Fin 5)) ∩ {3, 4} = {3, 4} from by decide,
      show ({3, 4} : Finset (Fin 5)) ∩ {4} = {4} from by decide]
  have hQ₂V : Q₂.verts = {3, 4} := restrict_verts_eq (Finset.subset_univ _)
  have hQ₂E : Q₂.edges = {4} := restrict_edges_eq (Finset.subset_univ _)
  have hQ₂_ne : Q₂.verts.Nonempty := by rw [hQ₂V]; exact ⟨3, by decide⟩
  have hmax2 : ({2} : Finset (Fin 5)) = Q₁.maxDensestVerts ∧
      ({3} : Finset (Fin 5)) = Q₁.maxDensestEdges := by
    have hp2' : Q₁.pairAlpha {2} {3} = 1 := (pairAlpha_restrict_dm _ _ _ _ _).trans hp2
    refine eq_maxDensest_of_quotient_lt hQ₁_pos (fun _ he ↦ hQ₁_stand.inc_nonempty he)
      hQ₁_sub2 ⟨2, by decide⟩ (hp2'.trans (le_antisymm ((maxSubhypergraphAlpha_le_iff
        hQ₁_ne).mpr hle1) (hp2' ▸ pairAlpha_le_maxSubhypergraphAlpha hQ₁_sub2
        ⟨2, by decide⟩)).symm) fun _ ↦ ?_
    rw [hQ₂_eq]
    have hQ₂_max : Q₂.maxSubhypergraphAlpha ≤ 1 / 2 :=
      (maxSubhypergraphAlpha_le_iff hQ₂_ne).mpr hle2
    have hQ₁_max : Q₁.maxSubhypergraphAlpha = 1 := le_antisymm
      ((maxSubhypergraphAlpha_le_iff hQ₁_ne).mpr hle1)
      (hp2' ▸ pairAlpha_le_maxSubhypergraphAlpha hQ₁_sub2 ⟨2, by decide⟩)
    linarith
  have hQ₂_stand : Q₂.IsStanding := by
    have hs := isStanding_restrict_sdiff_maxDensest hQ₁_pos hQ₁_stand hQ₁_ne
    rwa [← hmax2.1, ← hmax2.2, hQ₂_eq] at hs
  have hQ₂_sub3 : Q₂.IsSubhypergraphPair ({3, 4} : Finset (Fin 5)) {4} := by
    rw [← hQ₂V, ← hQ₂E]; exact isSubhypergraphPair_self Q₂
  have hmax3 : ({3, 4} : Finset (Fin 5)) = Q₂.maxDensestVerts ∧
      ({4} : Finset (Fin 5)) = Q₂.maxDensestEdges := by
    have hp3' : Q₂.pairAlpha {3, 4} {4} = 1 / 2 := (pairAlpha_restrict_dm _ _ _ _ _).trans hp3
    refine eq_maxDensest_of_quotient_lt (hasPosWeights_restrict hpos _ _)
      (fun _ he ↦ hQ₂_stand.inc_nonempty he) hQ₂_sub3 ⟨3, by decide⟩
      (hp3'.trans (le_antisymm ((maxSubhypergraphAlpha_le_iff hQ₂_ne).mpr hle2)
        (hp3' ▸ pairAlpha_le_maxSubhypergraphAlpha hQ₂_sub3 ⟨3, by decide⟩)).symm) fun hne ↦ ?_
    rw [hQ₂V, Finset.sdiff_self] at hne; exact False.elim (Finset.not_nonempty_empty hne)
  have hsd : (ofMultiHypergraph threeLevelUnweightedBase).spectralDecomposition =
      [(({0, 1} : Finset (Fin 5)), ({0, 1, 2} : Finset (Fin 5))),
       (({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))),
       (({3, 4} : Finset (Fin 5)), ({4} : Finset (Fin 5)))] := by
    change threeLevelUnweightedHypergraph.spectralDecomposition = _; symm
    rw [← isSpectralDecomposition_iff_eq_spectralDecomposition hpos hstand,
      isSpectralDecomposition_cons_iff]
    refine ⟨⟨0, by decide⟩, Prod.ext hmax1.1 hmax1.2, ?_⟩
    rw [hV_sd1, hE_sd1, isSpectralDecomposition_cons_iff]
    refine ⟨hQ₁_ne, Prod.ext hmax2.1 hmax2.2, ?_⟩
    rw [hQ₂_eq, isSpectralDecomposition_cons_iff]
    refine ⟨hQ₂_ne, Prod.ext hmax3.1 hmax3.2, isSpectralDecomposition_nil_iff.mpr
      ⟨by rw [restrict_verts_eq Finset.sdiff_subset, hQ₂V, Finset.sdiff_self],
       by rw [restrict_edges_eq Finset.sdiff_subset, hQ₂E, Finset.sdiff_self]⟩⟩
  have h1gt : (1 : ℝ) < (ofMultiHypergraph threeLevelUnweightedBase).pairAlpha {0, 1} {0, 1, 2} :=
    by rw [← threeLevelUnweightedHypergraph_def, hp1]; norm_num
  have h2eq : (ofMultiHypergraph threeLevelUnweightedBase).pairAlpha {2} {3} = 1 := hp2
  have h3lt : (ofMultiHypergraph threeLevelUnweightedBase).pairAlpha {3, 4} {4} < 1 := by
    rw [← threeLevelUnweightedHypergraph_def, hp3]; norm_num
  have hsGtV : spectralVertsGtOne threeLevelUnweightedBase = {0, 1} := by
    ext v; rw [mem_spectralVertsGtOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, hv⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact hv | linarith, fun hv ↦ ⟨_, Or.inl rfl, h1gt, hv⟩⟩
  have hsEqV : spectralVertsEqOne threeLevelUnweightedBase = {2} := by
    ext v; rw [mem_spectralVertsEqOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, hv⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact hv | linarith, fun hv ↦ ⟨_, Or.inr (Or.inl rfl), h2eq, hv⟩⟩
  have hsLtV : spectralVertsLtOne threeLevelUnweightedBase = {3, 4} := by
    ext v; rw [mem_spectralVertsLtOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, hv⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact hv | linarith, fun hv ↦ ⟨_, Or.inr (Or.inr rfl), h3lt, hv⟩⟩
  have hsGtE : spectralEdgesGtOne threeLevelUnweightedBase = {0, 1, 2} := by
    ext e; rw [mem_spectralEdgesGtOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, he⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact he | linarith, fun he ↦ ⟨_, Or.inl rfl, h1gt, he⟩⟩
  have hsEqE : spectralEdgesEqOne threeLevelUnweightedBase = {3} := by
    ext e; rw [mem_spectralEdgesEqOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, he⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact he | linarith, fun he ↦ ⟨_, Or.inr (Or.inl rfl), h2eq, he⟩⟩
  have hsLtE : spectralEdgesLtOne threeLevelUnweightedBase = {4} := by
    ext e; rw [mem_spectralEdgesLtOne_iff, hsd]; simp only [List.mem_cons, List.not_mem_nil,
      or_false]; exact ⟨fun ⟨_, hp, _, he⟩ ↦ by rcases hp with rfl | rfl | rfl <;>
        first | exact he | linarith, fun he ↦ ⟨_, Or.inr (Or.inr rfl), h3lt, he⟩⟩
  have hdm := dulmageMendelsohn_eq_spectralDecomposition hstand
  have hmin1 := isMinimalExteriorCover_spectral_gtOne_leOne hstand
  have hmin2 := isMinimalExteriorCover_spectral_geOne_ltOne hstand
  rw [hsGtV, hsEqE, hsLtE, show ({3} : Finset (Fin 5)) ∪ {4} = {3, 4} from by decide] at hmin1
  rw [hsGtV, hsEqV, hsLtE,
    show ({0, 1} : Finset (Fin 5)) ∪ {2} = {0, 1, 2} from by decide] at hmin2
  exact ⟨hsd, hdm.1.trans hsGtV, hdm.2.1.trans hsEqV, hdm.2.2.1.trans hsLtV,
    hdm.2.2.2.1.trans hsGtE, hdm.2.2.2.2.1.trans hsEqE, hdm.2.2.2.2.2.trans hsLtE, hmin1, hmin2⟩

end Witness

end WeightedHypergraph

end Papers.arxiv_2304_02752
