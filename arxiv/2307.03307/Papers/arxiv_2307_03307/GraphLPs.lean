module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v1),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2307_03307.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Graph Problems as Positive Linear Programs

This module formalizes the graph integer-programming (IP) models, positive linear-programming (LP)
relaxations, implicit incidence matrix-vector products, duality and integrality-gap properties,
diamond-graph example invariants, generalized matching constraints, and adaptive-error convex
potential of `arXiv:2307.03307v1`.

## Main declarations

- `Papers.arxiv_2307_03307.edgeIncMatrix`, `Papers.arxiv_2307_03307.edgeIncMatrix_mulVec_eq`,
  `Papers.arxiv_2307_03307.transpose_edgeIncMatrix_mulVec_eq`
- `Papers.arxiv_2307_03307.IsMatchingIPFeasible`,
  `Papers.arxiv_2307_03307.exists_isMatchingIPOptimal_eq_matchingNumber`,
  `Papers.arxiv_2307_03307.IsMatchingLPFeasible`, `Papers.arxiv_2307_03307.matchingLPOpt`,
  `Papers.arxiv_2307_03307.matchingLPOpt_eq_matchingNumber_of_isBipartite`,
  `Papers.arxiv_2307_03307.matchingIntegralityRatio_completeGraph_fin3`
- `Papers.arxiv_2307_03307.domSetMatrix`, `Papers.arxiv_2307_03307.IsDomSetIPFeasible`,
  `Papers.arxiv_2307_03307.exists_isDomSetIPOptimal_eq_dominationNumber`,
  `Papers.arxiv_2307_03307.IsDomSetLPFeasible`, `Papers.arxiv_2307_03307.domSetLPOpt`,
  `Papers.arxiv_2307_03307.domSetLPOpt_lt_dominationNumber_cycleGraph_five`
- `Papers.arxiv_2307_03307.IsVertexCoverIPFeasible`,
  `Papers.arxiv_2307_03307.exists_isVertexCoverIPOptimal_eq_vertexCoverNum`,
  `Papers.arxiv_2307_03307.IsVertexCoverLPFeasible`, `Papers.arxiv_2307_03307.vertexCoverLPOpt`,
  `Papers.arxiv_2307_03307.matchingLPOpt_eq_vertexCoverLPOpt`,
  `Papers.arxiv_2307_03307.vertexCoverLPOpt_lt_vertexCoverNum_completeGraph_fin3`
- `Papers.arxiv_2307_03307.fig1DiamondGraph`, `Papers.arxiv_2307_03307.IsGenMatchingIPFeasible`,
  `Papers.arxiv_2307_03307.IsGenMatchingLPFeasible`, `Papers.arxiv_2307_03307.makariGamma`,
  `Papers.arxiv_2307_03307.convexOn_univ_makariGamma`

## Source correspondence

- `sample-authordraft.tex:801-811` and `1803-1817`: `edgeIncMatrix`, `edgeIncMatrix_apply`,
  `sum_edgeIncMatrix_col_eq_two`, `edgeIncMatrix_mulVec_eq`, `transpose_edgeIncMatrix_mulVec_eq`.
- `sample-authordraft.tex:828-887`: `IsMatchingIPFeasible`,
  `isMatchingIPFeasible_iff_mem_intPoints_and_isPurePackingFeasible`,
  `isMatchingIPFeasible_iff_exists_isMatching`, `exists_isMatchingIPOptimal_eq_matchingNumber`,
  `IsMatchingLPFeasible`, `matchingLPOpt`, `matchingNumber_le_matchingLPOpt`,
  `matchingLPOpt_eq_matchingNumber_of_isBipartite`, `matchingLPOpt_completeGraph_fin3`,
  `matchingIntegralityRatio_completeGraph_fin3`.
- `sample-authordraft.tex:847-874`: `fig1DiamondGraph`,
  `card_edgeFinset_fig1DiamondGraph`, `matchingNumber_fig1DiamondGraph`,
  `dominationNumber_fig1DiamondGraph`, `vertexCoverNum_fig1DiamondGraph`.
- `sample-authordraft.tex:779-781` and `890-914`: `domSetMatrix`, `IsDomSetIPFeasible`,
  `isDomSetIPFeasible_iff_isDominatingSet`, `exists_isDomSetIPOptimal_eq_dominationNumber`,
  `IsDomSetLPFeasible`, `domSetLPOpt`, `domSetLPOpt_le_dominationNumber`,
  `domSetLPOpt_cycleGraph_five`, `dominationNumber_cycleGraph_five`,
  `domSetLPOpt_lt_dominationNumber_cycleGraph_five`.
- `sample-authordraft.tex:779-781` and `917-938`: `IsVertexCoverIPFeasible`,
  `isVertexCoverIPFeasible_iff_isVertexCover`, `exists_isVertexCoverIPOptimal_eq_vertexCoverNum`,
  `IsVertexCoverLPFeasible`, `vertexCoverLPOpt`, `vertexCoverLPOpt_le_vertexCoverNum`,
  `matchingLPOpt_eq_vertexCoverLPOpt`, `vertexCoverLPOpt_eq_vertexCoverNum_of_isBipartite`,
  `vertexCoverLPOpt_completeGraph_fin3`, `vertexCoverLPOpt_lt_vertexCoverNum_completeGraph_fin3`.
- `sample-authordraft.tex:3014-3029` and `3034-3046`:
  `IsGenMatchingIPFeasible`, `IsGenMatchingLPFeasible`, `isGenMatchingIPFeasible_zero_one_iff`,
  `isGenMatchingLPFeasible_zero_one_iff`, `makariGamma`, `convexOn_univ_makariGamma`.

## Formalization Notes

None for the formulations and structural properties in this module.
-/

public section

namespace Papers.arxiv_2307_03307

open Finset SimpleGraph
open scoped BigOperators Matrix

/-! ### 1. Vertex-Edge Incidence Matrix and Implicit SpMV -/

/-- Vertex-edge incidence matrix `M : Matrix V G.edgeSet ℝ` restricting `G.incMatrix ℝ` to
`G.edgeSet`. -/
noncomputable def edgeIncMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    Matrix V G.edgeSet ℝ := by
  classical exact Matrix.of fun u e ↦ G.incMatrix ℝ u e.1

@[simp]
theorem edgeIncMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (u : V) (e : G.edgeSet) :
    edgeIncMatrix G u e = if u ∈ (e : Sym2 V) then 1 else 0 := by
  classical
  change G.incMatrix ℝ u e.1 = _
  rw [SimpleGraph.incMatrix_apply']
  have hmem : (e : Sym2 V) ∈ G.incidenceSet u ↔ u ∈ (e : Sym2 V) := by
    simp [SimpleGraph.incidenceSet, e.2]
  by_cases hu : u ∈ (e : Sym2 V) <;> simp [hmem, hu]

/-- Agreement of `edgeIncMatrix G` with `G.incMatrix ℝ` on `G.edgeSet`. -/
theorem edgeIncMatrix_eq_incMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u : V) (e : G.edgeSet) :
    edgeIncMatrix G u e = G.incMatrix ℝ u e.1 := by
  rw [edgeIncMatrix_apply, SimpleGraph.incMatrix_apply']
  have hmem : (e : Sym2 V) ∈ G.incidenceSet u ↔ u ∈ (e : Sym2 V) := by
    simp [SimpleGraph.incidenceSet, e.2]
  by_cases hu : u ∈ (e : Sym2 V) <;> simp [hmem, hu]

/-- Every entry of `edgeIncMatrix G` is nonnegative. -/
theorem edgeIncMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (u : V) (e : G.edgeSet) : 0 ≤ edgeIncMatrix G u e := by
  rw [edgeIncMatrix_apply]; split_ifs <;> norm_num

/-- Every column of `edgeIncMatrix G` sums to `2` over a finite vertex set. -/
theorem sum_edgeIncMatrix_col_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    ∑ u : V, edgeIncMatrix G u e = 2 := by
  classical
  simpa only [edgeIncMatrix_eq_incMatrix] using G.sum_incMatrix_apply_of_mem_edgeSet (R := ℝ) e.2

private lemma sum_edgeIncMatrix_row_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ e : G.edgeSet, edgeIncMatrix G u e = (G.degree u : ℝ) := by
  calc
    ∑ e : G.edgeSet, edgeIncMatrix G u e
        = ∑ e ∈ G.edgeFinset, G.incMatrix ℝ u e := by
          simp only [edgeIncMatrix_eq_incMatrix]
          refine Finset.sum_bij (fun e _ ↦ (e : Sym2 V))
            (fun e _ ↦ G.mem_edgeFinset.mpr e.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
    _ = ∑ e : Sym2 V, G.incMatrix ℝ u e :=
          Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦
            G.incMatrix_of_notMem_incidenceSet fun hinc ↦ he (G.mem_edgeFinset.mpr hinc.1)
    _ = (G.degree u : ℝ) := G.sum_incMatrix_apply

private lemma indicator_sym2_eq_add {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b) (u : V) :
    (if u ∈ s(a, b) then (1 : ℝ) else 0) =
      (if a = u then 1 else 0) + (if b = u then 1 else 0) := by
  by_cases hau : a = u
  · subst hau; simp [hab.symm]
  · by_cases hbu : b = u
    · subst hbu; simp [hau]
    · have hnot : u ∉ s(a, b) := by simp [Ne.symm hau, Ne.symm hbu]
      simp [hnot, hau, hbu]

/-- Implicit endpoint-accumulation identity for `edgeIncMatrix G *ᵥ x` given endpoint maps
`r c : G.edgeSet → V` with `(e : Sym2 V) = s(r e, c e)`. -/
theorem edgeIncMatrix_mulVec_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {r c : G.edgeSet → V} (he : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e))
    (x : G.edgeSet → ℝ) (u : V) :
    (edgeIncMatrix G *ᵥ x) u =
      (∑ e : G.edgeSet, if r e = u then x e else 0) +
        (∑ e : G.edgeSet, if c e = u then x e else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : r e ≠ c e := G.ne_of_adj (G.mem_edgeSet.mp (he e ▸ e.2))
  change edgeIncMatrix G u e * x e = _
  rw [edgeIncMatrix_apply, he e, indicator_sym2_eq_add hne u, add_mul]
  by_cases hr : r e = u <;> by_cases hc : c e = u <;> simp [hr, hc]

/-- Implicit endpoint-accumulation identity for `(edgeIncMatrix G)ᵀ *ᵥ y` given endpoint maps
`r c : G.edgeSet → V` with `(e : Sym2 V) = s(r e, c e)`. -/
theorem transpose_edgeIncMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r c : G.edgeSet → V} (he : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e))
    (y : V → ℝ) (e : G.edgeSet) :
    ((edgeIncMatrix G)ᵀ *ᵥ y) e = y (r e) + y (c e) := by
  have hne : r e ≠ c e := G.ne_of_adj (G.mem_edgeSet.mp (he e ▸ e.2))
  calc
    ((edgeIncMatrix G)ᵀ *ᵥ y) e
        = ∑ u : V, (if u ∈ s(r e, c e) then (1 : ℝ) else 0) * y u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change edgeIncMatrix G u e * y u = _
          rw [edgeIncMatrix_apply, he e]
    _ = ∑ u : V, ((if r e = u then y u else 0) + (if c e = u then y u else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [indicator_sym2_eq_add hne u, add_mul]
          by_cases hr : r e = u <;> by_cases hc : c e = u <;> simp [hr, hc]
    _ = y (r e) + y (c e) := by simp [Finset.sum_add_distrib]

@[simp]
theorem transpose_edgeIncMatrix_mulVec_mk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w : V} (h : G.Adj u w) (y : V → ℝ) :
    ((edgeIncMatrix G)ᵀ *ᵥ y) ⟨s(u, w), h⟩ = y u + y w := by
  have hne : u ≠ w := G.ne_of_adj h
  calc
    ((edgeIncMatrix G)ᵀ *ᵥ y) ⟨s(u, w), h⟩
        = ∑ v : V, (if v ∈ s(u, w) then (1 : ℝ) else 0) * y v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          change edgeIncMatrix G v ⟨s(u, w), h⟩ * y v = _; rw [edgeIncMatrix_apply]
    _ = ∑ v : V, ((if u = v then y v else 0) + (if w = v then y v else 0)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [indicator_sym2_eq_add hne v, add_mul]
          by_cases hu : u = v <;> by_cases hw : w = v <;> simp [hu, hw]
    _ = y u + y w := by simp [Finset.sum_add_distrib]

/-! ### 2. Maximum Matching IP and LP Relaxation -/

/-- Feasibility of `x : G.edgeSet → ℝ` for the maximum matching integer program. -/
def IsMatchingIPFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : G.edgeSet → ℝ) : Prop :=
  (∀ e : G.edgeSet, x e = 0 ∨ x e = 1) ∧ ∀ v : V, (edgeIncMatrix G *ᵥ x) v ≤ 1

@[simp]
lemma isMatchingIPFeasible_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {x : G.edgeSet → ℝ} :
    IsMatchingIPFeasible G x ↔
      (∀ e : G.edgeSet, x e = 0 ∨ x e = 1) ∧ ∀ v : V, (edgeIncMatrix G *ᵥ x) v ≤ 1 := by rfl

private lemma edge_le_one_of_isPurePackingFeasible {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {x : G.edgeSet → ℝ}
    (hx : IsPurePackingFeasible (edgeIncMatrix G) x) (e : G.edgeSet) : x e ≤ 1 := by
  rw [isPurePackingFeasible_iff] at hx
  let u : V := (e : Sym2 V).out.1
  have hu : u ∈ (e : Sym2 V) := Sym2.out_fst_mem _
  have hsingle : edgeIncMatrix G u e * x e ≤ (edgeIncMatrix G *ᵥ x) u :=
    Finset.single_le_sum (fun e' _ ↦ mul_nonneg (edgeIncMatrix_nonneg G u e') (hx.1 e'))
      (Finset.mem_univ e)
  simp only [edgeIncMatrix_apply, hu, ↓reduceIte, one_mul] at hsingle
  exact hsingle.trans (hx.2 u)

/-- Equivalence between `{0, 1}` matching IP feasibility and integer-lattice pure-packing
feasibility `x ∈ intPoints G.edgeSet ∧ IsPurePackingFeasible (edgeIncMatrix G) x`. -/
theorem isMatchingIPFeasible_iff_mem_intPoints_and_isPurePackingFeasible
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] {x : G.edgeSet → ℝ} :
    IsMatchingIPFeasible G x ↔
      x ∈ intPoints G.edgeSet ∧ IsPurePackingFeasible (edgeIncMatrix G) x := by
  rw [isMatchingIPFeasible_iff, mem_intPoints_iff, isPurePackingFeasible_iff]
  refine ⟨fun ⟨h01, hdeg⟩ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_, hdeg⟩,
    fun ⟨hint, hx0, hdeg⟩ ↦ ⟨fun e ↦ ?_, hdeg⟩⟩
  · rcases h01 e with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · rcases h01 e with h | h <;> simp [h]
  · obtain ⟨z, hz⟩ := hint e
    have hle1 : x e ≤ 1 := edge_le_one_of_isPurePackingFeasible
      (isPurePackingFeasible_iff.mpr ⟨hx0, hdeg⟩) e
    have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hx0 e : (0 : ℝ) ≤ z)
    have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ hle1 : (z : ℝ) ≤ 1)
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)

/-- Characteristic edge vector `G.edgeSet → ℝ` of a subgraph `M : G.Subgraph`. -/
noncomputable def matchingEdgeIndicator {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (e : G.edgeSet) : ℝ := by
  classical exact if (e : Sym2 V) ∈ M.edgeSet then 1 else 0

/-- Every matching subgraph `M : G.Subgraph` yields an IP-feasible edge indicator vector whose
objective sum equals `(M.coe.edgeSet.ncard : ℝ)`. -/
theorem isMatchingIPFeasible_matchingEdgeIndicator {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {M : G.Subgraph} (hM : M.IsMatching) :
    IsMatchingIPFeasible G (matchingEdgeIndicator G M) ∧
      ∑ e : G.edgeSet, matchingEdgeIndicator G M e = (M.coe.edgeSet.ncard : ℝ) := by
  classical
  refine ⟨⟨fun e ↦ by
      dsimp [matchingEdgeIndicator]
      by_cases h : (e : Sym2 V) ∈ M.edgeSet <;> simp [h],
    fun v ↦ ?_⟩, ?_⟩
  · let f : G.edgeSet → ℝ := fun e ↦ edgeIncMatrix G v e * matchingEdgeIndicator G M e
    change ∑ e : G.edgeSet, f e ≤ 1
    by_cases hex : ∃ e₀ : G.edgeSet, f e₀ ≠ 0
    · rcases hex with ⟨e₀, he₀⟩
      have hmem_of_ne_zero :
          ∀ {e : G.edgeSet}, f e ≠ 0 → v ∈ (e : Sym2 V) ∧ (e : Sym2 V) ∈ M.edgeSet := by
        intro e hfe; dsimp only [f, matchingEdgeIndicator] at hfe; rw [edgeIncMatrix_apply] at hfe
        by_cases h1 : v ∈ (e : Sym2 V) <;> by_cases h2 : (e : Sym2 V) ∈ M.edgeSet <;> simp_all
      have huniq : ∀ e : G.edgeSet, e ≠ e₀ → f e = 0 := by
        intro e hne; by_contra hfe
        have hv₁ := hmem_of_ne_zero hfe
        have hv₀ := hmem_of_ne_zero he₀
        have hadj₁ : M.Adj v (Sym2.Mem.other hv₁.1) := by
          rw [← Subgraph.mem_edgeSet, Sym2.other_spec hv₁.1]; exact hv₁.2
        have hadj₀ : M.Adj v (Sym2.Mem.other hv₀.1) := by
          rw [← Subgraph.mem_edgeSet, Sym2.other_spec hv₀.1]; exact hv₀.2
        apply hne; apply Subtype.ext
        rw [← Sym2.other_spec hv₁.1, ← Sym2.other_spec hv₀.1, hM.eq_of_adj_left hadj₁ hadj₀]
      rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ huniq e hne)
        (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      dsimp only [f, matchingEdgeIndicator]; rw [edgeIncMatrix_apply]
      by_cases h1 : v ∈ (e₀ : Sym2 V) <;> by_cases h2 : (e₀ : Sym2 V) ∈ M.edgeSet <;> simp [h1, h2]
    · push Not at hex; simp [hex]
  · let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ M.edgeSet
    have hsum : ∑ e : G.edgeSet, matchingEdgeIndicator G M e = (S.card : ℝ) := by
      dsimp only [matchingEdgeIndicator, S]; simp [Finset.sum_boole]
    rw [hsum]; norm_cast
    have himg : Subtype.val '' (S : Set G.edgeSet) = M.edgeSet := by
      ext e
      simp only [S, Finset.coe_filter, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨_, h⟩, rfl⟩ ↦ h,
        fun h ↦ ⟨e, M.edgeSet_subset h, ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
    have hcardS : S.card = M.edgeSet.ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcardS, ← M.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

/-- Every matching-IP feasible vector `x` arises from a matching subgraph `M : G.Subgraph`. -/
theorem exists_isMatching_of_isMatchingIPFeasible {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {x : G.edgeSet → ℝ}
    (hx : IsMatchingIPFeasible G x) :
    ∃ M : G.Subgraph, M.IsMatching ∧ x = matchingEdgeIndicator G M := by
  classical
  rcases hx with ⟨hx01, hxdeg⟩
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e : G.edgeSet, x e = 1 ∧ v ∈ (e : Sym2 V)}
      Adj := fun u w ↦ ∃ h : G.Adj u w, x ⟨s(u, w), h⟩ = 1
      adj_sub := fun ⟨h, _⟩ ↦ h
      edge_vert := fun {u w} ⟨h, hx1⟩ ↦ ⟨⟨s(u, w), h⟩, hx1, Sym2.mem_mk_left u w⟩
      symm := ⟨fun {u w} ⟨h, hx1⟩ ↦ ⟨h.symm, by
        rwa [show (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ from
          Subtype.ext Sym2.eq_swap]⟩⟩ }
  have hM : M.IsMatching := by
    rintro v ⟨e, hx1, hve⟩
    let w₀ : V := Sym2.Mem.other hve
    have hadj₀ : G.Adj v w₀ := G.mem_edgeSet.mp ((Sym2.other_spec hve).symm ▸ e.2)
    have hx₀ : x ⟨s(v, w₀), hadj₀⟩ = 1 := by
      rwa [show (⟨s(v, w₀), hadj₀⟩ : G.edgeSet) = e from Subtype.ext (Sym2.other_spec hve)]
    refine ⟨w₀, ⟨hadj₀, hx₀⟩, fun w₁ ⟨hadj₁, hx₁⟩ ↦ ?_⟩
    by_contra hne
    let e₀ : G.edgeSet := ⟨s(v, w₀), hadj₀⟩
    let e₁ : G.edgeSet := ⟨s(v, w₁), hadj₁⟩
    have he_ne : e₁ ≠ e₀ := fun hEq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, hw⟩ | ⟨hvw₀, _⟩
      · exact hne hw
      · exact G.ne_of_adj hadj₀ hvw₀
    have hnonneg : ∀ e' : G.edgeSet, 0 ≤ edgeIncMatrix G v e' * x e' := fun e' ↦
      mul_nonneg (edgeIncMatrix_nonneg G v e') (by rcases hx01 e' with h | h <;> simp [h])
    have hpair : edgeIncMatrix G v e₁ * x e₁ + edgeIncMatrix G v e₀ * x e₀ ≤
        (edgeIncMatrix G *ᵥ x) v := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({e₁, e₀} : Finset G.edgeSet)) fun e' _ _ ↦ hnonneg e'
      rwa [Finset.sum_pair he_ne] at hle
    have hv₁ : edgeIncMatrix G v e₁ * x e₁ = 1 := by simp [e₁, hx₁]
    have hv₀ : edgeIncMatrix G v e₀ * x e₀ = 1 := by simp [e₀, hx₀]
    linarith [hxdeg v]
  refine ⟨M, hM, funext fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := he
  dsimp only [matchingEdgeIndicator, M]
  rcases hx01 ⟨s(a, b), he⟩ with h | h <;> simp [hab, h]

/-- Equivalence between `IsMatchingIPFeasible G x` and indicator vectors of `M.IsMatching`. -/
theorem isMatchingIPFeasible_iff_exists_isMatching {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {x : G.edgeSet → ℝ} :
    IsMatchingIPFeasible G x ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ x = matchingEdgeIndicator G M :=
  ⟨exists_isMatching_of_isMatchingIPFeasible,
    by rintro ⟨M, hM, rfl⟩; exact (isMatchingIPFeasible_matchingEdgeIndicator hM).1⟩

/-- The maximum matching IP on a finite simple graph `G` attains `(G.matchingNumber : ℝ)`. -/
theorem exists_isMatchingIPOptimal_eq_matchingNumber {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ x : G.edgeSet → ℝ, IsMatchingIPFeasible G x ∧
      ∑ e, x e = (G.matchingNumber : ℝ) ∧
      ∀ x', IsMatchingIPFeasible G x' → ∑ e, x' e ≤ (G.matchingNumber : ℝ) := by
  obtain ⟨M, hM, -, hcard⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
    (cliqueUnion_two_isContained_matchingNumber G)
  obtain ⟨hfeas, hsum⟩ := isMatchingIPFeasible_matchingEdgeIndicator (G := G) hM
  refine ⟨matchingEdgeIndicator G M, hfeas, by rw [hsum, hcard], fun x' hx' ↦ ?_⟩
  obtain ⟨M', hM', rfl⟩ := exists_isMatching_of_isMatchingIPFeasible hx'
  rw [(isMatchingIPFeasible_matchingEdgeIndicator (G := G) hM').2]
  exact_mod_cast hM'.ncard_coe_edgeSet_le_matchingNumber

/-- Feasibility of `x : G.edgeSet → ℝ` for the pure-packing maximum matching LP relaxation. -/
def IsMatchingLPFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : G.edgeSet → ℝ) : Prop :=
  IsPurePackingFeasible (edgeIncMatrix G) x

@[simp]
lemma isMatchingLPFeasible_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {x : G.edgeSet → ℝ} :
    IsMatchingLPFeasible G x ↔
      (∀ e : G.edgeSet, 0 ≤ x e) ∧ ∀ v : V, (edgeIncMatrix G *ᵥ x) v ≤ 1 := by
  change IsPurePackingFeasible (edgeIncMatrix G) x ↔ _; rw [isPurePackingFeasible_iff]

/-- Every matching-IP feasible vector is matching-LP feasible. -/
theorem IsMatchingIPFeasible.isMatchingLPFeasible {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {x : G.edgeSet → ℝ}
    (hx : IsMatchingIPFeasible G x) : IsMatchingLPFeasible G x :=
  ((isMatchingIPFeasible_iff_mem_intPoints_and_isPurePackingFeasible G).mp hx).2

/-- Optimal objective value `sSup {∑ e, x e | IsMatchingLPFeasible G x}` of the matching LP. -/
noncomputable def matchingLPOpt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : ℝ :=
  sSup ((fun x : G.edgeSet → ℝ ↦ ∑ e, x e) '' {x | IsMatchingLPFeasible G x})

lemma matchingLPOpt_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingLPOpt G =
      sSup ((fun x : G.edgeSet → ℝ ↦ ∑ e, x e) '' {x | IsMatchingLPFeasible G x}) := by rfl

private lemma bddAbove_matchingLP {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    BddAbove ((fun x : G.edgeSet → ℝ ↦ ∑ e, x e) '' {x | IsMatchingLPFeasible G x}) :=
  ⟨(Fintype.card G.edgeSet : ℝ), by
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.sum_le_sum fun e _ ↦
      edge_le_one_of_isPurePackingFeasible hx e).trans_eq (by simp)⟩

/-- The LP relaxation value `matchingLPOpt G` upper-bounds `(G.matchingNumber : ℝ)`. -/
theorem matchingNumber_le_matchingLPOpt {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.matchingNumber : ℝ) ≤ matchingLPOpt G := by
  obtain ⟨x, hx, hsum, -⟩ := exists_isMatchingIPOptimal_eq_matchingNumber G
  rw [matchingLPOpt_def, ← hsum]
  exact le_csSup (bddAbove_matchingLP G) ⟨x, hx.isMatchingLPFeasible, rfl⟩

/-- Any vertex cover `S : Finset V` bounds every fractional matching `x` by `#S`. -/
theorem sum_le_card_of_isMatchingLPFeasible_of_isVertexCover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset V} (hS : G.IsVertexCover (S : Set V))
    {x : G.edgeSet → ℝ} (hx : IsMatchingLPFeasible G x) :
    ∑ e : G.edgeSet, x e ≤ (S.card : ℝ) := by
  rw [isMatchingLPFeasible_iff] at hx
  have hedge : ∀ e : G.edgeSet, x e ≤ ∑ v ∈ S, edgeIncMatrix G v e * x e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u w =>
    have hmem : ∃ v ∈ S, v ∈ s(u, w) :=
      (hS he).elim (fun hu ↦ ⟨u, hu, Sym2.mem_mk_left u w⟩)
        (fun hw ↦ ⟨w, hw, Sym2.mem_mk_right u w⟩)
    rcases hmem with ⟨v₀, hv₀S, hv₀e⟩
    have hle := Finset.single_le_sum
      (fun v _ ↦ mul_nonneg (edgeIncMatrix_nonneg G v ⟨s(u, w), he⟩) (hx.1 ⟨s(u, w), he⟩)) hv₀S
    simpa only [edgeIncMatrix_apply, hv₀e, ↓reduceIte, one_mul] using hle
  calc
    ∑ e : G.edgeSet, x e ≤ ∑ e : G.edgeSet, ∑ v ∈ S, edgeIncMatrix G v e * x e :=
      Finset.sum_le_sum fun e _ ↦ hedge e
    _ = ∑ v ∈ S, (edgeIncMatrix G *ᵥ x) v := Finset.sum_comm
    _ ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hx.2 v
    _ = (S.card : ℝ) := by simp

private lemma coe_toNat_vertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    ((G.vertexCoverNum.toNat : ℕ) : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite

private lemma exists_finset_isVertexCover_card_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card = G.vertexCoverNum.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  refine ⟨C.toFinset, by simpa using hCcov, ?_⟩
  have henc : (C.toFinset.card : ℕ∞) = G.vertexCoverNum := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hCenc]
  exact (ENat.toNat_natCast C.toFinset.card).symm.trans (congrArg ENat.toNat henc)

/-- Weak duality against integral vertex covers:
`matchingLPOpt G ≤ (G.vertexCoverNum.toNat : ℝ)`. -/
theorem matchingLPOpt_le_vertexCoverNum {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingLPOpt G ≤ (G.vertexCoverNum.toNat : ℝ) := by
  obtain ⟨S, hScov, hScard⟩ := exists_finset_isVertexCover_card_eq G
  rw [matchingLPOpt_def, ← hScard]
  refine csSup_le ⟨0, 0, by simp [isMatchingLPFeasible_iff], by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact sum_le_card_of_isMatchingLPFeasible_of_isVertexCover hScov hx

/-- Zero integrality gap for maximum bipartite matching: if `G` is bipartite, then
`matchingLPOpt G = (G.matchingNumber : ℝ)`. -/
theorem matchingLPOpt_eq_matchingNumber_of_isBipartite {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsBipartite) :
    matchingLPOpt G = (G.matchingNumber : ℝ) := by
  refine le_antisymm ?_ (matchingNumber_le_matchingLPOpt G)
  have hkonig : G.vertexCoverNum.toNat = G.matchingNumber := by
    simpa using (congrArg ENat.toNat hG.matchingNumber_eq_vertexCoverNum).symm
  exact (matchingLPOpt_le_vertexCoverNum G).trans_eq (by rw [hkonig])

/-- Fractional matching degree-sum bound `matchingLPOpt G ≤ (Fintype.card V : ℝ) / 2`. -/
theorem matchingLPOpt_le_card_div_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingLPOpt G ≤ (Fintype.card V : ℝ) / 2 := by
  rw [matchingLPOpt_def]
  refine csSup_le ⟨0, 0, by simp [isMatchingLPFeasible_iff], by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq, isMatchingLPFeasible_iff] at hx
  have h2 : 2 * ∑ e : G.edgeSet, x e ≤ (Fintype.card V : ℝ) := by
    calc
      2 * ∑ e : G.edgeSet, x e
          = ∑ e : G.edgeSet, (∑ v : V, edgeIncMatrix G v e) * x e := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by rw [sum_edgeIncMatrix_col_eq_two]
      _ = ∑ v : V, (edgeIncMatrix G *ᵥ x) v := by
            simp only [Finset.sum_mul, Matrix.mulVec, dotProduct]; exact Finset.sum_comm
      _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hx.2 v
      _ = (Fintype.card V : ℝ) := by simp
  linarith

/-- On `K_3 = (⊤ : SimpleGraph (Fin 3))`, the matching LP relaxation has optimal value `3 / 2`. -/
theorem matchingLPOpt_completeGraph_fin3 :
    matchingLPOpt (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
  refine le_antisymm (by simpa using matchingLPOpt_le_card_div_two (⊤ : SimpleGraph (Fin 3))) ?_
  let x : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ := fun _ ↦ 1 / 2
  have hx : IsMatchingLPFeasible (⊤ : SimpleGraph (Fin 3)) x := by
    rw [isMatchingLPFeasible_iff]
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    have hmul : (edgeIncMatrix (⊤ : SimpleGraph (Fin 3)) *ᵥ x) v =
        ((⊤ : SimpleGraph (Fin 3)).degree v : ℝ) * (1 / 2) := by
      rw [← sum_edgeIncMatrix_row_eq_degree, Finset.sum_mul]; rfl
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by simp
    rw [hmul, hdeg]; norm_num
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have hsum : ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, x e = 3 / 2 := by
    simp only [x, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
  rw [matchingLPOpt_def, ← hsum]
  exact le_csSup (bddAbove_matchingLP _) ⟨x, hx, rfl⟩

/-- On `K_3 = (⊤ : SimpleGraph (Fin 3))`, the integrality ratio between the matching number `1`
and LP relaxation optimum `3 / 2` equals `2 / 3`. -/
theorem matchingIntegralityRatio_completeGraph_fin3 :
    (⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 ∧
      matchingLPOpt (⊤ : SimpleGraph (Fin 3)) = 3 / 2 ∧
      ((⊤ : SimpleGraph (Fin 3)).matchingNumber : ℝ) /
        matchingLPOpt (⊤ : SimpleGraph (Fin 3)) = 2 / 3 := by
  refine ⟨matchingNumber_completeGraph_fin3, matchingLPOpt_completeGraph_fin3, ?_⟩
  rw [matchingNumber_completeGraph_fin3, matchingLPOpt_completeGraph_fin3]; norm_num

/-! ### 3. Dominating Set IP and LP Relaxation -/

/-- Closed-neighborhood constraint matrix `I + A` of the dominating-set LP relaxation. -/
def domSetMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  1 + G.adjMatrix ℝ

@[simp]
theorem domSetMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    domSetMatrix G u v = (if u = v then 1 else 0) + (if G.Adj u v then 1 else 0) := by
  simp [domSetMatrix, Matrix.one_apply]

/-- Evaluating `(domSetMatrix G *ᵥ x) v` yields `x v + ∑ u ∈ G.neighborFinset v, x u`. -/
theorem domSetMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (domSetMatrix G *ᵥ x) v = x v + ∑ u ∈ G.neighborFinset v, x u := by
  change ((1 + G.adjMatrix ℝ) *ᵥ x) v = _
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec]
  congr 1
  calc
    (G.adjMatrix ℝ *ᵥ x) v = ∑ u : V, if G.Adj v u then x u else 0 := by
      simp [Matrix.mulVec, dotProduct]
    _ = ∑ u ∈ Finset.univ.filter (G.Adj v), x u := by rw [Finset.sum_filter]
    _ = ∑ u ∈ G.neighborFinset v, x u := by congr 1; ext u; simp

/-- Feasibility of `x : V → ℝ` for the dominating set integer program. -/
def IsDomSetIPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ (domSetMatrix G *ᵥ x) v

@[simp]
lemma isDomSetIPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} :
    IsDomSetIPFeasible G x ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ (domSetMatrix G *ᵥ x) v := by rfl

/-- Correspondence between dominating-set IP feasibility and `G.IsDominatingSet {v | x v = 1}`. -/
theorem isDomSetIPFeasible_iff_isDominatingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} :
    IsDomSetIPFeasible G x ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ G.IsDominatingSet {v : V | x v = 1} := by
  rw [isDomSetIPFeasible_iff, G.isDominatingSet_iff]
  refine and_congr_right fun hx01 ↦ ⟨fun hdom u hu ↦ ?_, fun hdom v ↦ ?_⟩
  · have hle := hdom u
    rw [domSetMatrix_mulVec_apply, (hx01 u).resolve_right hu, zero_add] at hle
    by_contra hnone; push Not at hnone
    have hzero : ∑ w ∈ G.neighborFinset u, x w = 0 := Finset.sum_eq_zero fun w hw ↦
      (hx01 w).resolve_right fun h1 ↦ hnone w h1 ((G.mem_neighborFinset u w).mp hw)
    linarith
  · rw [domSetMatrix_mulVec_apply]
    have hx_nonneg : ∀ w : V, 0 ≤ x w := fun w ↦ by rcases hx01 w with h | h <;> simp [h]
    rcases hx01 v with h0 | h1
    · obtain ⟨w, hw1, hadj⟩ := hdom v (by simp [h0])
      have hsingle := Finset.single_le_sum (fun u _ ↦ hx_nonneg u)
        ((G.mem_neighborFinset v w).mpr hadj)
      rw [h0, zero_add]; exact hw1.symm.le.trans hsingle
    · linarith [Finset.sum_nonneg fun u (_ : u ∈ G.neighborFinset v) ↦ hx_nonneg u]

/-- The dominating set IP on a finite simple graph `G` attains `(G.dominationNumber : ℝ)`. -/
theorem exists_isDomSetIPOptimal_eq_dominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → ℝ, IsDomSetIPFeasible G x ∧
      ∑ v, x v = (G.dominationNumber : ℝ) ∧
      ∀ x', IsDomSetIPFeasible G x' → (G.dominationNumber : ℝ) ≤ ∑ v, x' v := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have hx : IsDomSetIPFeasible G x := by
    rw [isDomSetIPFeasible_iff_isDominatingSet]
    refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [x, hv], ?_⟩
    rwa [show {v : V | x v = 1} = (S : Set V) by ext v; simp [x]]
  have hsum : ∑ v : V, x v = (G.dominationNumber : ℝ) := by
    simp only [x, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
  refine ⟨x, hx, hsum, fun x' hx' ↦ ?_⟩
  rcases (isDomSetIPFeasible_iff_isDominatingSet G).mp hx' with ⟨hx'01, hdom'⟩
  let S' : Finset V := Finset.univ.filter fun v ↦ x' v = 1
  have hcoe : (S' : Set V) = {v : V | x' v = 1} := by ext v; simp [S']
  have hle : G.dominationNumber ≤ S'.card := G.dominationNumber_le_of_isDominatingSet (hcoe ▸ hdom')
  have hsum' : ∑ v : V, x' v = (S'.card : ℝ) := by
    calc
      ∑ v : V, x' v = ∑ v : V, if x' v = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by rcases hx'01 v with h | h <;> simp [h]
      _ = (S'.card : ℝ) := by simp [S', Finset.sum_boole]
  rw [hsum']; exact_mod_cast hle

/-- Feasibility of `x : V → ℝ` for the pure-covering dominating-set LP relaxation. -/
def IsDomSetLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  IsPureCoveringFeasible (domSetMatrix G) x

@[simp]
lemma isDomSetLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} :
    IsDomSetLPFeasible G x ↔
      (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, 1 ≤ (domSetMatrix G *ᵥ x) v := by
  change IsPureCoveringFeasible (domSetMatrix G) x ↔ _; rw [isPureCoveringFeasible_iff]

/-- Every dominating-set IP feasible vector is dominating-set LP feasible. -/
theorem IsDomSetIPFeasible.isDomSetLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsDomSetIPFeasible G x) : IsDomSetLPFeasible G x :=
  isDomSetLPFeasible_iff.mpr ⟨fun v ↦ by rcases hx.1 v with h | h <;> simp [h], hx.2⟩

/-- Optimal objective value `sInf {∑ v, x v | IsDomSetLPFeasible G x}` of the dominating-set LP. -/
noncomputable def domSetLPOpt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sInf ((fun x : V → ℝ ↦ ∑ v, x v) '' {x | IsDomSetLPFeasible G x})

lemma domSetLPOpt_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    domSetLPOpt G = sInf ((fun x : V → ℝ ↦ ∑ v, x v) '' {x | IsDomSetLPFeasible G x}) := by rfl

private lemma bddBelow_domSetLP {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddBelow ((fun x : V → ℝ ↦ ∑ v, x v) '' {x | IsDomSetLPFeasible G x}) :=
  ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun v _ ↦ (isDomSetLPFeasible_iff.mp hx).1 v⟩

/-- The dominating-set LP relaxation value satisfies `domSetLPOpt G ≤ (G.dominationNumber : ℝ)`. -/
theorem domSetLPOpt_le_dominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    domSetLPOpt G ≤ (G.dominationNumber : ℝ) := by
  obtain ⟨x, hx, hsum, -⟩ := exists_isDomSetIPOptimal_eq_dominationNumber G
  rw [domSetLPOpt_def, ← hsum]
  exact csInf_le (bddBelow_domSetLP G) ⟨x, hx.isDomSetLPFeasible, rfl⟩

/-- On the `5`-cycle `SimpleGraph.cycleGraph 5`, `domSetLPOpt = 5 / 3`. -/
theorem domSetLPOpt_cycleGraph_five :
    domSetLPOpt (SimpleGraph.cycleGraph 5) = 5 / 3 := by
  have hdeg : ∀ v : Fin 5, (SimpleGraph.cycleGraph 5).degree v = 2 := by
    intro v; fin_cases v <;> decide
  have hcol : ∀ u : Fin 5, ∑ v : Fin 5, domSetMatrix (SimpleGraph.cycleGraph 5) v u = 3 := by
    intro u
    have hsymm : ∑ v : Fin 5, domSetMatrix (SimpleGraph.cycleGraph 5) v u =
        (domSetMatrix (SimpleGraph.cycleGraph 5) *ᵥ fun _ ↦ (1 : ℝ)) u := by
      simp [Matrix.mulVec, dotProduct, eq_comm, SimpleGraph.adj_comm]
    rw [hsymm, domSetMatrix_mulVec_apply]
    simp [SimpleGraph.card_neighborFinset_eq_degree, hdeg u]; norm_num
  let x₀ : Fin 5 → ℝ := fun _ ↦ 1 / 3
  have hx₀ : IsDomSetLPFeasible (SimpleGraph.cycleGraph 5) x₀ := by
    rw [isDomSetLPFeasible_iff]
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    rw [domSetMatrix_mulVec_apply]
    simp [x₀, SimpleGraph.card_neighborFinset_eq_degree, hdeg v]; norm_num
  rw [domSetLPOpt_def]
  refine le_antisymm ?_ ?_
  · have hsum : ∑ v : Fin 5, x₀ v = 5 / 3 := by simp [x₀]; norm_num
    rw [← hsum]
    exact csInf_le (bddBelow_domSetLP _) ⟨x₀, hx₀, rfl⟩
  · refine le_csInf ⟨∑ v, x₀ v, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, isDomSetLPFeasible_iff] at hx
    have h5 : (5 : ℝ) ≤ 3 * ∑ u : Fin 5, x u := by
      calc
        (5 : ℝ) = ∑ _v : Fin 5, (1 : ℝ) := by norm_num
        _ ≤ ∑ v : Fin 5, (domSetMatrix (SimpleGraph.cycleGraph 5) *ᵥ x) v :=
            Finset.sum_le_sum fun v _ ↦ hx.2 v
        _ = ∑ u : Fin 5, (∑ v : Fin 5, domSetMatrix (SimpleGraph.cycleGraph 5) v u) * x u := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
        _ = 3 * ∑ u : Fin 5, x u := by simp only [hcol, ← Finset.mul_sum]
    linarith

/-- The `5`-cycle `SimpleGraph.cycleGraph 5` has domination number `2`. -/
theorem dominationNumber_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (SimpleGraph.cycleGraph 5).IsDominatingSet
        (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu; fin_cases u
      · exact absurd (by simp) hu
      · exact ⟨0, by simp, by decide⟩
      · exact absurd (by simp) hu
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
    exact ((SimpleGraph.cycleGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans_eq
      (by decide)
  · obtain ⟨S, hS, hcard⟩ :=
      (SimpleGraph.cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    have h1 : 1 ≤ S.card :=
      hcard ▸ (SimpleGraph.cycleGraph 5).one_le_dominationNumber_of_nonempty
    by_contra hlt
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have hnotMem : v + 2 ∉ (({v} : Finset (Fin 5)) : Set (Fin 5)) := by fin_cases v <;> decide
    obtain ⟨w, hw, hadj⟩ := hS (v + 2) hnotMem
    rw [show w = v by simpa using hw] at hadj
    revert hadj; fin_cases v <;> decide

/-- Strict dominating-set integrality gap on `SimpleGraph.cycleGraph 5`. -/
theorem domSetLPOpt_lt_dominationNumber_cycleGraph_five :
    domSetLPOpt (SimpleGraph.cycleGraph 5) <
      ((SimpleGraph.cycleGraph 5).dominationNumber : ℝ) := by
  rw [domSetLPOpt_cycleGraph_five, dominationNumber_cycleGraph_five]; norm_num

/-! ### 4. Vertex Cover IP, LP Relaxation, and Strong Duality -/

/-- Feasibility of `x : V → ℝ` for the vertex cover integer program. -/
def IsVertexCoverIPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ e : G.edgeSet, 1 ≤ ((edgeIncMatrix G)ᵀ *ᵥ x) e

@[simp]
lemma isVertexCoverIPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → ℝ} :
    IsVertexCoverIPFeasible G x ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧
        ∀ e : G.edgeSet, 1 ≤ ((edgeIncMatrix G)ᵀ *ᵥ x) e := by rfl

/-- Correspondence between vertex-cover IP feasibility and `G.IsVertexCover {v | x v = 1}`. -/
theorem isVertexCoverIPFeasible_iff_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x : V → ℝ} :
    IsVertexCoverIPFeasible G x ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ G.IsVertexCover {v : V | x v = 1} := by
  rw [isVertexCoverIPFeasible_iff]
  refine and_congr_right fun hx01 ↦ ⟨fun he u w hadj ↦ ?_, fun hcov ⟨e, he⟩ ↦ ?_⟩
  · have hle := he ⟨s(u, w), hadj⟩
    rw [transpose_edgeIncMatrix_mulVec_mk] at hle
    rcases hx01 u with hu0 | hu1
    · exact Or.inr ((hx01 w).resolve_left fun hw0 ↦ by linarith)
    · exact Or.inl hu1
  · induction e using Sym2.ind with | _ u w =>
    have hadj : G.Adj u w := he
    change 1 ≤ ((edgeIncMatrix G)ᵀ *ᵥ x) ⟨s(u, w), hadj⟩
    rw [transpose_edgeIncMatrix_mulVec_mk]
    have hx_nonneg : ∀ v : V, 0 ≤ x v := fun v ↦ by rcases hx01 v with h | h <;> simp [h]
    rcases hcov hadj with hu1 | hw1
    · change x u = 1 at hu1; linarith [hx_nonneg w]
    · change x w = 1 at hw1; linarith [hx_nonneg u]

/-- The vertex cover IP on a finite simple graph `G` attains `(G.vertexCoverNum.toNat : ℝ)`. -/
theorem exists_isVertexCoverIPOptimal_eq_vertexCoverNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ x : V → ℝ, IsVertexCoverIPFeasible G x ∧
      ∑ v, x v = (G.vertexCoverNum.toNat : ℝ) ∧
      ∀ x', IsVertexCoverIPFeasible G x' → (G.vertexCoverNum.toNat : ℝ) ≤ ∑ v, x' v := by
  obtain ⟨S, hScov, hcard⟩ := exists_finset_isVertexCover_card_eq G
  let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have hx : IsVertexCoverIPFeasible G x := by
    rw [isVertexCoverIPFeasible_iff_isVertexCover]
    refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [x, hv], ?_⟩
    rwa [show {v : V | x v = 1} = (S : Set V) by ext v; simp [x]]
  have hsum : ∑ v : V, x v = (G.vertexCoverNum.toNat : ℝ) := by
    simp only [x, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
  refine ⟨x, hx, hsum, fun x' hx' ↦ ?_⟩
  rcases (isVertexCoverIPFeasible_iff_isVertexCover G).mp hx' with ⟨hx'01, hcov'⟩
  let S' : Finset V := Finset.univ.filter fun v ↦ x' v = 1
  have hcoe : (S' : Set V) = {v : V | x' v = 1} := by ext v; simp [S']
  have hle : G.vertexCoverNum.toNat ≤ S'.card := ENat.toNat_le_of_le_natCast <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hcoe]; exact hcov'.vertexCoverNum_le
  have hsum' : ∑ v : V, x' v = (S'.card : ℝ) := by
    calc
      ∑ v : V, x' v = ∑ v : V, if x' v = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by rcases hx'01 v with h | h <;> simp [h]
      _ = (S'.card : ℝ) := by simp [S', Finset.sum_boole]
  rw [hsum']; exact_mod_cast hle

/-- Feasibility of `x : V → ℝ` for the pure-covering vertex-cover LP relaxation. -/
def IsVertexCoverLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) : Prop :=
  IsPureCoveringFeasible (edgeIncMatrix G)ᵀ x

@[simp]
lemma isVertexCoverLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → ℝ} :
    IsVertexCoverLPFeasible G x ↔
      (∀ v : V, 0 ≤ x v) ∧ ∀ e : G.edgeSet, 1 ≤ ((edgeIncMatrix G)ᵀ *ᵥ x) e := by
  change IsPureCoveringFeasible (edgeIncMatrix G)ᵀ x ↔ _; rw [isPureCoveringFeasible_iff]

/-- Every vertex-cover IP feasible vector is vertex-cover LP feasible. -/
theorem IsVertexCoverIPFeasible.isVertexCoverLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V → ℝ} (hx : IsVertexCoverIPFeasible G x) :
    IsVertexCoverLPFeasible G x :=
  isVertexCoverLPFeasible_iff.mpr ⟨fun v ↦ by rcases hx.1 v with h | h <;> simp [h], hx.2⟩

/-- Optimal objective value `sInf {∑ v, x v | IsVertexCoverLPFeasible G x}` of the vertex-cover LP.
-/
noncomputable def vertexCoverLPOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sInf ((fun x : V → ℝ ↦ ∑ v, x v) '' {x | IsVertexCoverLPFeasible G x})

lemma vertexCoverLPOpt_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    vertexCoverLPOpt G =
      sInf ((fun x : V → ℝ ↦ ∑ v, x v) '' {x | IsVertexCoverLPFeasible G x}) := by rfl

/-- The vertex-cover LP relaxation value satisfies
`vertexCoverLPOpt G ≤ (G.vertexCoverNum.toNat : ℝ)`. -/
theorem vertexCoverLPOpt_le_vertexCoverNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    vertexCoverLPOpt G ≤ (G.vertexCoverNum.toNat : ℝ) := by
  obtain ⟨x, hx, hsum, -⟩ := exists_isVertexCoverIPOptimal_eq_vertexCoverNum G
  rw [vertexCoverLPOpt_def, ← hsum]
  exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact Finset.sum_nonneg fun v _ ↦
    (isVertexCoverLPFeasible_iff.mp hy).1 v⟩ ⟨x, hx.isVertexCoverLPFeasible, rfl⟩

/-- Strong LP duality between the maximum-matching packing LP and minimum-vertex-cover covering LP:
`matchingLPOpt G = vertexCoverLPOpt G`. -/
theorem matchingLPOpt_eq_vertexCoverLPOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingLPOpt G = vertexCoverLPOpt G := by
  have hPset : {x : V → ℝ | LinearProgramming.IsIneqPrimalFeasible (edgeIncMatrix G)ᵀ
      (fun _ ↦ 1) x} = {x : V → ℝ | IsVertexCoverLPFeasible G x} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, LinearProgramming.isIneqPrimalFeasible_iff,
      isVertexCoverLPFeasible_iff, and_comm]
  have hDset : {y : G.edgeSet → ℝ | LinearProgramming.IsIneqDualFeasible (edgeIncMatrix G)ᵀ
      (fun _ ↦ 1) y} = {y : G.edgeSet → ℝ | IsMatchingLPFeasible G y} := by
    ext y; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, LinearProgramming.isIneqDualFeasible_iff,
      Matrix.transpose_transpose, isMatchingLPFeasible_iff, and_comm]
  have hP : ∃ x : V → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (edgeIncMatrix G)ᵀ (fun _ ↦ 1) x := by
    refine ⟨fun _ ↦ 1, fun e ↦ ?_, fun _ ↦ zero_le_one⟩
    have hcol : ((edgeIncMatrix G)ᵀ *ᵥ fun _ : V ↦ (1 : ℝ)) e = 2 := by
      simpa [Matrix.mulVec, dotProduct] using sum_edgeIncMatrix_col_eq_two G e
    linarith
  have hD : ∃ y : G.edgeSet → ℝ,
      LinearProgramming.IsIneqDualFeasible (edgeIncMatrix G)ᵀ (fun _ ↦ 1) y :=
    ⟨0, by simp [LinearProgramming.isIneqDualFeasible_iff]⟩
  have hduality :=
    (LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hP hD).symm
  have hPobj : ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ·) = fun x : V → ℝ ↦ ∑ v, x v := by
    ext x; simp [dotProduct]
  have hDobj : ((fun _ : G.edgeSet ↦ (1 : ℝ)) ⬝ᵥ ·) = fun y : G.edgeSet → ℝ ↦ ∑ e, y e := by
    ext y; simp [dotProduct]
  rw [hPset, hDset, hPobj, hDobj] at hduality
  exact hduality

/-- Zero integrality gap for minimum vertex cover on bipartite graphs. -/
theorem vertexCoverLPOpt_eq_vertexCoverNum_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    vertexCoverLPOpt G = (G.vertexCoverNum.toNat : ℝ) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hkonig : G.vertexCoverNum.toNat = G.matchingNumber := by
    simpa using (congrArg ENat.toNat hG.matchingNumber_eq_vertexCoverNum).symm
  rw [← matchingLPOpt_eq_vertexCoverLPOpt, matchingLPOpt_eq_matchingNumber_of_isBipartite hG,
    hkonig]

/-- On `K_3 = (⊤ : SimpleGraph (Fin 3))`, `vertexCoverLPOpt = 3 / 2`. -/
theorem vertexCoverLPOpt_completeGraph_fin3 :
    vertexCoverLPOpt (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
  rw [← matchingLPOpt_eq_vertexCoverLPOpt, matchingLPOpt_completeGraph_fin3]

/-- Strict vertex-cover integrality gap on `K_3 = (⊤ : SimpleGraph (Fin 3))`. -/
theorem vertexCoverLPOpt_lt_vertexCoverNum_completeGraph_fin3 :
    (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 ∧
      vertexCoverLPOpt (⊤ : SimpleGraph (Fin 3)) = 3 / 2 ∧
      vertexCoverLPOpt (⊤ : SimpleGraph (Fin 3)) <
        (((⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat : ℕ) : ℝ) := by
  have hτ : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 :=
    matchingNumber_lt_vertexCoverNum_completeGraph_fin3.2.1
  refine ⟨hτ, vertexCoverLPOpt_completeGraph_fin3, ?_⟩
  rw [vertexCoverLPOpt_completeGraph_fin3, hτ]; norm_num

/-! ### 5. Diamond Graph Example Invariants -/

/-- The `4`-vertex, `5`-edge diamond graph (`K_4` minus the edge `{1, 3}`). -/
def fig1DiamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2 (Or.inr ⟨rfl, rfl⟩)
    · exact h.2 (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `fig1DiamondGraph`. -/
instance instDecidableRelFig1DiamondGraphAdj : DecidableRel fig1DiamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))))

/-- `fig1DiamondGraph` has `5` edges. -/
theorem card_edgeFinset_fig1DiamondGraph : #fig1DiamondGraph.edgeFinset = 5 := by
  have h2 : 2 * #fig1DiamondGraph.edgeFinset = ∑ v : Fin 4, fig1DiamondGraph.degree v :=
    fig1DiamondGraph.sum_degrees_eq_twice_card_edges.symm
  have hsum : ∑ v : Fin 4, fig1DiamondGraph.degree v = 10 := by decide
  omega

/-- `fig1DiamondGraph` has matching number `2`. -/
theorem matchingNumber_fig1DiamondGraph : fig1DiamondGraph.matchingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h := matchingNumber_le_card_div_two fig1DiamondGraph
    rw [Nat.card_fin] at h; omega
  · rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    refine ⟨![0, 1], ![3, 2], ?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide

/-- `fig1DiamondGraph` has domination number `1`. -/
theorem dominationNumber_fig1DiamondGraph : fig1DiamondGraph.dominationNumber = 1 := by
  refine le_antisymm ?_ fig1DiamondGraph.one_le_dominationNumber_of_nonempty
  have hdom : fig1DiamondGraph.IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu; refine ⟨0, by simp, ?_⟩
    fin_cases u
    · exact absurd (by simp) hu
    · decide
    · decide
    · decide
  exact (fig1DiamondGraph.dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)

/-- `fig1DiamondGraph` has vertex cover number `2`. -/
theorem vertexCoverNum_fig1DiamondGraph : fig1DiamondGraph.vertexCoverNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hcov : fig1DiamondGraph.IsVertexCover (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [fig1DiamondGraph]
    calc
      fig1DiamondGraph.vertexCoverNum ≤ (({0, 2} : Finset (Fin 4)) : Set (Fin 4)).encard :=
        hcov.vertexCoverNum_le
      _ = (({0, 2} : Finset (Fin 4)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ = 2 := by decide
  · calc
      (2 : ℕ∞) = (fig1DiamondGraph.matchingNumber : ℕ∞) := by
        rw [matchingNumber_fig1DiamondGraph]; rfl
      _ ≤ fig1DiamondGraph.vertexCoverNum := matchingNumber_le_vertexCoverNum fig1DiamondGraph

/-! ### 6. Generalized Matching and Adaptive-Error Convex Potential -/

/-- Feasibility of `x : G.edgeSet → ℝ` for the generalized matching integer program. -/
def IsGenMatchingIPFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (lb ub : V → ℝ) (x : G.edgeSet → ℝ) : Prop :=
  (∀ e : G.edgeSet, x e = 0 ∨ x e = 1) ∧
    ∀ v : V, lb v ≤ (edgeIncMatrix G *ᵥ x) v ∧ (edgeIncMatrix G *ᵥ x) v ≤ ub v

@[simp]
lemma isGenMatchingIPFeasible_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {lb ub : V → ℝ} {x : G.edgeSet → ℝ} :
    IsGenMatchingIPFeasible G lb ub x ↔
      (∀ e : G.edgeSet, x e = 0 ∨ x e = 1) ∧
        ∀ v : V, lb v ≤ (edgeIncMatrix G *ᵥ x) v ∧ (edgeIncMatrix G *ᵥ x) v ≤ ub v := by rfl

/-- Feasibility of `x : G.edgeSet → ℝ` for the generalized matching LP relaxation. -/
def IsGenMatchingLPFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (l u : V → ℝ) (x : G.edgeSet → ℝ) : Prop :=
  (∀ e : G.edgeSet, 0 ≤ x e) ∧
    (∀ v : V, l v ≤ (edgeIncMatrix G *ᵥ x) v) ∧
    ∀ v : V, (edgeIncMatrix G *ᵥ x) v ≤ u v

@[simp]
lemma isGenMatchingLPFeasible_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {l u : V → ℝ} {x : G.edgeSet → ℝ} :
    IsGenMatchingLPFeasible G l u x ↔
      (∀ e : G.edgeSet, 0 ≤ x e) ∧
        (∀ v : V, l v ≤ (edgeIncMatrix G *ᵥ x) v) ∧
        ∀ v : V, (edgeIncMatrix G *ᵥ x) v ≤ u v := by rfl

/-- Every generalized-matching IP feasible vector satisfies the LP relaxation. -/
theorem IsGenMatchingIPFeasible.isGenMatchingLPFeasible {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {lb ub : V → ℝ} {x : G.edgeSet → ℝ}
    (hx : IsGenMatchingIPFeasible G lb ub x) :
    IsGenMatchingLPFeasible G lb ub x :=
  ⟨fun e ↦ by rcases hx.1 e with h | h <;> simp [h], fun v ↦ (hx.2 v).1, fun v ↦ (hx.2 v).2⟩

/-- Specializing generalized matching IP bounds to `lb = 0` and `ub = 1` recovers standard
matching IP feasibility. -/
theorem isGenMatchingIPFeasible_zero_one_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {x : G.edgeSet → ℝ} :
    IsGenMatchingIPFeasible G 0 1 x ↔ IsMatchingIPFeasible G x := by
  rw [isGenMatchingIPFeasible_iff, isMatchingIPFeasible_iff]
  refine and_congr_right fun hx01 ↦ forall_congr' fun v ↦ ?_
  have h0 : 0 ≤ (edgeIncMatrix G *ᵥ x) v :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (edgeIncMatrix_nonneg G v e)
      (by rcases hx01 e with h | h <;> simp [h])
  simp [h0]

/-- Specializing generalized matching LP bounds to `l = 0` and `u = 1` recovers standard
matching LP feasibility. -/
theorem isGenMatchingLPFeasible_zero_one_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {x : G.edgeSet → ℝ} :
    IsGenMatchingLPFeasible G 0 1 x ↔ IsMatchingLPFeasible G x := by
  rw [isGenMatchingLPFeasible_iff, isMatchingLPFeasible_iff]
  refine and_congr_right fun hx0 ↦ ?_
  have h0 : ∀ v : V, 0 ≤ (edgeIncMatrix G *ᵥ x) v := fun v ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (edgeIncMatrix_nonneg G v e) (hx0 e)
  simp [h0]

/-- Exponential penalty potential
`Γ(x) = ∑ j, exp(μ * ((P *ᵥ x) j - 1)) + ∑ k, exp(μ * (1 - (C *ᵥ x) k))`
minimized by gradient descent with adaptive error. -/
noncomputable def makariGamma {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (μ : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) : ℝ :=
  (∑ j : mP, Real.exp (μ * ((P *ᵥ x) j - 1))) +
    ∑ k : mC, Real.exp (μ * (1 - (C *ᵥ x) k))

lemma makariGamma_def {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (μ : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) :
    makariGamma μ P C x =
      (∑ j : mP, Real.exp (μ * ((P *ᵥ x) j - 1))) +
        ∑ k : mC, Real.exp (μ * (1 - (C *ᵥ x) k)) := by rfl

/-- Convexity of `makariGamma μ P C` on `Set.univ : Set (n → ℝ)`. -/
theorem convexOn_univ_makariGamma {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (μ : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) :
    ConvexOn ℝ Set.univ (makariGamma μ P C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [makariGamma_def, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_add_add_comm]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have haff : μ * ((P *ᵥ (a • x + b • y)) j - 1) =
        a * (μ * ((P *ᵥ x) j - 1)) + b * (μ * ((P *ᵥ y) j - 1)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc μ * (a * (P *ᵥ x) j + b * (P *ᵥ y) j - 1)
          = μ * (a * (P *ᵥ x) j + b * (P *ᵥ y) j - (a + b)) := by rw [hab]
        _ = a * (μ * ((P *ᵥ x) j - 1)) + b * (μ * ((P *ᵥ y) j - 1)) := by ring
    rw [haff]
    exact convexOn_exp.2 trivial trivial ha hb hab
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have haff : μ * (1 - (C *ᵥ (a • x + b • y)) k) =
        a * (μ * (1 - (C *ᵥ x) k)) + b * (μ * (1 - (C *ᵥ y) k)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc μ * (1 - (a * (C *ᵥ x) k + b * (C *ᵥ y) k))
          = μ * ((a + b) - (a * (C *ᵥ x) k + b * (C *ᵥ y) k)) := by rw [hab]
        _ = a * (μ * (1 - (C *ᵥ x) k)) + b * (μ * (1 - (C *ᵥ y) k)) := by ring
    rw [haff]
    exact convexOn_exp.2 trivial trivial ha hb hab

/-- At any mixed packing-covering feasible point `x` and `0 ≤ μ`,
`makariGamma μ P C x ≤ Fintype.card mP + Fintype.card mC`. -/
theorem makariGamma_le_card_of_isMixedPCFeasible {mP mC n : Type*} [Fintype mP] [Fintype mC]
    [Fintype n] {μ : ℝ} (hμ : 0 ≤ μ) {P : Matrix mP n ℝ} {C : Matrix mC n ℝ} {x : n → ℝ}
    (hx : IsMixedPCFeasible P C x) :
    makariGamma μ P C x ≤ (Fintype.card mP : ℝ) + (Fintype.card mC : ℝ) := by
  rw [isMixedPCFeasible_iff] at hx
  rw [makariGamma_def]
  refine add_le_add ?_ ?_
  · exact (Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr (hx.2.1 j)))).trans_eq (by simp)
  · exact (Finset.sum_le_sum fun k _ ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr (hx.2.2 k)))).trans_eq (by simp)

end Papers.arxiv_2307_03307
