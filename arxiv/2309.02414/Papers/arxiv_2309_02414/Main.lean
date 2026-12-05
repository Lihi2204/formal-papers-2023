module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
public import Papers.arxiv_2309_02414.WeightedCovers
public import Papers.arxiv_2309_02414.NonZeroDivisor
public import Papers.arxiv_2309_02414.ChordalUnmixed
public import Papers.arxiv_2309_02414.PolarizationShelling
public import Papers.arxiv_2309_02414.Examples

/-!
# Main Theorems: Cohen–Macaulay Weighted Chordal Graphs

This module assembles the main results of Shuai Wei, *Cohen-Macaulay Weighted Chordal Graphs*
(`arXiv:2309.02414`):

- `cohenMacaulay_weightedChordal_tfae` (**Theorem 3.1** / `CMUnmixedEquivalenceThm`): for a finite
  weighted chordal graph `G` satisfying `SatisfiesNoForbiddenForest G` and any field `K`, the
  following are equivalent:
  1. `G` is Cohen–Macaulay (over every field);
  2. `G` is Cohen–Macaulay over `K`;
  3. `G` is unmixed;
  4. the vertex set is the disjoint union of the free-vertex facets of `G`.
- `cohenMacaulay_iff_isUnmixed_of_isChordal` (Abstract): for any finite weighted chordal graph `G`
  and any field `K`, Cohen–Macaulayness, Cohen–Macaulayness over `K`, and unmixedness are
  equivalent (independently of `K`).
- `cohenMacaulay_weightedChordal_characterization`: combining Theorems 3.1 and 3.3, a finite
  weighted chordal graph is Cohen–Macaulay iff its vertex set is partitioned by its free-vertex
  facets and no free-vertex facet admits a forbidden rooted spanning forest.
- `cohenMacaulay_weightedChordal_necessary` and `cohenMacaulay_weightedChordal_necessary_over`
  (**Theorem 3.3** / `CMUnmixedEquivalenceNecessaryThm`).
- Non-vacuity witness `weightedPath4_witness` on the weighted 4-vertex path `P_4` with weights
  `(3, 2, 3)`.
-/

namespace Papers.arxiv_2309_02414

public section

/-! ### Main theorems -/

/-- **Abstract / Corollary of Theorem 3.1**: for any finite weighted chordal graph `G` and any
field `K`, being Cohen–Macaulay (over all fields), being Cohen–Macaulay over `K`, and being
unmixed are pairwise equivalent. In particular, the Cohen–Macaulay property for weighted chordal
graphs is independent of the field `K`. -/
theorem cohenMacaulay_iff_isUnmixed_of_isChordal.{u, v} {V : Type v} [Finite V]
    (G : WeightedGraph V) (hch : G.IsChordal) (K : Type u) [Field K] :
    List.TFAE [G.IsCohenMacaulay.{u}, G.IsCohenMacaulayOver K, G.IsUnmixed] := by
  tfae_have 1 → 2 := fun h ↦ (G.isCohenMacaulay_def.mp h) K
  tfae_have 2 → 3 := fun h ↦ isUnmixed_of_isCohenMacaulayOver K h
  tfae_have 3 → 1 := fun h ↦ isCohenMacaulay_of_isChordal_of_isUnmixed.{u} G hch h
  tfae_finish

/-- **Theorem 3.1 (`CMUnmixedEquivalenceThm`)**: let `G` be a finite weighted chordal graph
satisfying `SatisfiesNoForbiddenForest G` (no free-vertex facet admits a forbidden rooted spanning
forest), and let `K` be any field. Then the following are equivalent:
1. `G` is Cohen–Macaulay (over every field);
2. `G` is Cohen–Macaulay over `K`;
3. `G` is unmixed;
4. the vertex set is the disjoint union of the free-vertex facets of `G`. -/
theorem cohenMacaulay_weightedChordal_tfae.{u, v} {V : Type v} [Finite V] [DecidableEq V]
    (G : WeightedGraph V) (hch : G.IsChordal) (hnof : SatisfiesNoForbiddenForest G)
    (K : Type u) [Field K] :
    List.TFAE
      [G.IsCohenMacaulay.{u},
       G.IsCohenMacaulayOver K,
       G.IsUnmixed,
       FreeFacetsPartition G.graph] := by
  tfae_have 1 → 2 := fun h ↦ (G.isCohenMacaulay_def.mp h) K
  tfae_have 2 → 3 := fun h ↦ isUnmixed_of_isCohenMacaulayOver K h
  tfae_have 3 → 4 := fun h ↦ freeFacetsPartition_of_isChordal_of_isUnmixed hch h
  tfae_have 4 → 3 := fun h ↦
    isUnmixed_of_freeFacetsPartition_of_satisfiesNoForbiddenForest G h hnof
  tfae_have 3 → 1 := fun h ↦ isCohenMacaulay_of_isChordal_of_isUnmixed.{u} G hch h
  tfae_finish

/-- **Theorem 3.3 (`CMUnmixedEquivalenceNecessaryThm`)**: if the vertex set of a finite weighted
graph `G` is partitioned by its free-vertex facets and `G` is Cohen–Macaulay (over all fields),
then `G` satisfies the forbidden-forest-free condition of Theorem 3.1. -/
theorem cohenMacaulay_weightedChordal_necessary.{u, v} {V : Type v} [Finite V] [DecidableEq V]
    (G : WeightedGraph V) (hpart : FreeFacetsPartition G.graph)
    (hcm : G.IsCohenMacaulay.{u}) :
    SatisfiesNoForbiddenForest G :=
  satisfiesNoForbiddenForest_of_isCohenMacaulay.{u} hpart hcm

/-- Field-specific form of **Theorem 3.3**: if the vertex set of `G` is partitioned by its
free-vertex facets and `G` is Cohen–Macaulay over a field `K`, then `G` satisfies
`SatisfiesNoForbiddenForest G`. -/
theorem cohenMacaulay_weightedChordal_necessary_over {V : Type*} [Finite V] [DecidableEq V]
    (G : WeightedGraph V) (hpart : FreeFacetsPartition G.graph)
    (K : Type*) [Field K] (hcm : G.IsCohenMacaulayOver K) :
    SatisfiesNoForbiddenForest G :=
  satisfiesNoForbiddenForest_of_isCohenMacaulayOver hpart hcm

/-- **Combined Combinatorial Characterization (Theorems 3.1 & 3.3)**: for any finite weighted
chordal graph `G` and any field `K`, Cohen–Macaulayness, Cohen–Macaulayness over `K`, unmixedness,
and the purely graph-theoretical condition `FreeFacetsPartition G.graph ∧
SatisfiesNoForbiddenForest G` are pairwise equivalent. -/
theorem cohenMacaulay_weightedChordal_characterization.{u, v} {V : Type v} [Finite V]
    [DecidableEq V] (G : WeightedGraph V) (hch : G.IsChordal) (K : Type u) [Field K] :
    List.TFAE
      [G.IsCohenMacaulay.{u},
       G.IsCohenMacaulayOver K,
       G.IsUnmixed,
       FreeFacetsPartition G.graph ∧ SatisfiesNoForbiddenForest G] := by
  tfae_have 1 → 2 := fun h ↦ (G.isCohenMacaulay_def.mp h) K
  tfae_have 2 → 3 := fun h ↦ isUnmixed_of_isCohenMacaulayOver K h
  tfae_have 3 → 4 := fun h ↦ by
    have hpart := freeFacetsPartition_of_isChordal_of_isUnmixed hch h
    exact ⟨hpart, satisfiesNoForbiddenForest_of_isUnmixed hpart h⟩
  tfae_have 4 → 3 := fun ⟨hpart, hnof⟩ ↦
    isUnmixed_of_freeFacetsPartition_of_satisfiesNoForbiddenForest G hpart hnof
  tfae_have 3 → 1 := fun h ↦ isCohenMacaulay_of_isChordal_of_isUnmixed.{u} G hch h
  tfae_finish

/-! ### Non-vacuity witness on the weighted 4-vertex path `P_4(3, 2, 3)` -/

/-- Adjacency relation of the 4-vertex path `0 - 1 - 2 - 3`. -/
private def path4Adj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

private instance : DecidableRel path4Adj := fun u v ↦ by
  unfold path4Adj; infer_instance

/-- Weight function `(3, 2, 3)` on the 4-vertex path `0 --3-- 1 --2-- 2 --3-- 3`. -/
private def path4Weight (u v : Fin 4) : ℕ :=
  if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2 else 3

/-- The weighted 4-vertex path `P_4` with weights `λ(0,1) = 3`, `λ(1,2) = 2`, `λ(2,3) = 3`. -/
def weightedPath4 : WeightedGraph (Fin 4) where
  graph :=
    { Adj := path4Adj
      symm := ⟨fun u v h ↦ by revert u v h; decide⟩
      loopless := ⟨fun v ↦ by revert v; decide⟩ }
  weight := path4Weight
  weight_symm := fun u v ↦ by revert u v; decide
  weight_pos := fun u v h ↦ by revert u v h; decide

private theorem weightedPath4_isChordal : weightedPath4.IsChordal := by
  rw [WeightedGraph.isChordal_def, SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  refine ⟨finCongr (Fintype.card_fin 4), ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hadj1 hadj2
  have hi : i.1 < 4 := by simpa using i.2
  have hj : j.1 < 4 := by simpa using j.2
  have hk : k.1 < 4 := by simpa using k.2
  change path4Adj ⟨j.1, hj⟩ ⟨k.1, hk⟩
  change path4Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ at hadj1
  change path4Adj ⟨i.1, hi⟩ ⟨k.1, hk⟩ at hadj2
  have hij' : i.1 < j.1 := hij
  have hik' : i.1 < k.1 := hik
  have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
  simp only [path4Adj, Fin.ext_iff] at hadj1 hadj2 ⊢
  omega

private theorem weightedPath4_not_subset_pair {c : WeightedVertexCover weightedPath4}
    (hc : c.IsMinimal) : ¬ ({0, 1} : Finset (Fin 4)) ⊆ c.verts := by
  intro hsub
  have h0 : (0 : Fin 4) ∈ c.verts := hsub (by simp)
  have h1 : (1 : Fin 4) ∈ c.verts := hsub (by simp)
  by_cases hle : c.delta 1 ≤ 3
  · let c' : WeightedVertexCover weightedPath4 :=
      { verts := c.verts.erase 0
        delta := c.delta
        delta_pos := fun v hv ↦ c.delta_pos v (Finset.mem_of_mem_erase hv)
        covers := fun u v huv ↦ by
          by_cases hu0 : u = 0
          · subst hu0
            have hv1 : v = 1 := by
              change path4Adj 0 v at huv
              fin_cases v <;> simp_all [path4Adj]
            subst hv1
            exact Or.inr ⟨Finset.mem_erase.mpr ⟨by decide, h1⟩, hle⟩
          · by_cases hv0 : v = 0
            · subst hv0
              have hu1 : u = 1 := by
                change path4Adj u 0 at huv
                fin_cases u <;> simp_all [path4Adj]
              subst hu1
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨by decide, h1⟩, hle⟩
            · rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
              · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hu0, hu⟩, hdu⟩
              · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hv0, hv⟩, hdv⟩ }
    have hle' : c'.Le c := (WeightedVertexCover.le_def _ _).mpr
      ⟨Finset.erase_subset _ _, fun _ _ ↦ le_rfl⟩
    have heq : c'.verts = c.verts :=
      ((WeightedVertexCover.equiv_def _ _).mp
        ((WeightedVertexCover.isMinimal_def _).mp hc c' hle')).1
    have hmem : (0 : Fin 4) ∈ c'.verts := heq ▸ h0
    exact (Finset.notMem_erase 0 c.verts) hmem
  · let c' : WeightedVertexCover weightedPath4 :=
      { verts := c.verts.erase 1
        delta := c.delta
        delta_pos := fun v hv ↦ c.delta_pos v (Finset.mem_of_mem_erase hv)
        covers := fun u v huv ↦ by
          rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
          · by_cases hu1 : u = 1
            · subst hu1
              have hw : weightedPath4.weight 1 v ≤ 3 := by
                fin_cases v <;> decide
              omega
            · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hu1, hu⟩, hdu⟩
          · by_cases hv1 : v = 1
            · subst hv1
              have hw : weightedPath4.weight u 1 ≤ 3 := by
                fin_cases u <;> decide
              omega
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hv1, hv⟩, hdv⟩ }
    have hle' : c'.Le c := (WeightedVertexCover.le_def _ _).mpr
      ⟨Finset.erase_subset _ _, fun _ _ ↦ le_rfl⟩
    have heq : c'.verts = c.verts :=
      ((WeightedVertexCover.equiv_def _ _).mp
        ((WeightedVertexCover.isMinimal_def _).mp hc c' hle')).1
    have hmem : (1 : Fin 4) ∈ c'.verts := heq ▸ h1
    exact (Finset.notMem_erase 1 c.verts) hmem

private theorem weightedPath4_not_subset_pair2 {c : WeightedVertexCover weightedPath4}
    (hc : c.IsMinimal) : ¬ ({2, 3} : Finset (Fin 4)) ⊆ c.verts := by
  intro hsub
  have h2 : (2 : Fin 4) ∈ c.verts := hsub (by simp)
  have h3 : (3 : Fin 4) ∈ c.verts := hsub (by simp)
  by_cases hle : c.delta 2 ≤ 3
  · let c' : WeightedVertexCover weightedPath4 :=
      { verts := c.verts.erase 3
        delta := c.delta
        delta_pos := fun v hv ↦ c.delta_pos v (Finset.mem_of_mem_erase hv)
        covers := fun u v huv ↦ by
          by_cases hu3 : u = 3
          · subst hu3
            have hv2 : v = 2 := by
              change path4Adj 3 v at huv
              fin_cases v <;> simp_all [path4Adj]
            subst hv2
            exact Or.inr ⟨Finset.mem_erase.mpr ⟨by decide, h2⟩, hle⟩
          · by_cases hv3 : v = 3
            · subst hv3
              have hu2 : u = 2 := by
                change path4Adj u 3 at huv
                fin_cases u <;> simp_all [path4Adj]
              subst hu2
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨by decide, h2⟩, hle⟩
            · rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
              · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hu3, hu⟩, hdu⟩
              · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hv3, hv⟩, hdv⟩ }
    have hle' : c'.Le c := (WeightedVertexCover.le_def _ _).mpr
      ⟨Finset.erase_subset _ _, fun _ _ ↦ le_rfl⟩
    have heq : c'.verts = c.verts :=
      ((WeightedVertexCover.equiv_def _ _).mp
        ((WeightedVertexCover.isMinimal_def _).mp hc c' hle')).1
    have hmem : (3 : Fin 4) ∈ c'.verts := heq ▸ h3
    exact (Finset.notMem_erase 3 c.verts) hmem
  · let c' : WeightedVertexCover weightedPath4 :=
      { verts := c.verts.erase 2
        delta := c.delta
        delta_pos := fun v hv ↦ c.delta_pos v (Finset.mem_of_mem_erase hv)
        covers := fun u v huv ↦ by
          rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
          · by_cases hu2 : u = 2
            · subst hu2
              have hw : weightedPath4.weight 2 v ≤ 3 := by
                fin_cases v <;> decide
              omega
            · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hu2, hu⟩, hdu⟩
          · by_cases hv2 : v = 2
            · subst hv2
              have hw : weightedPath4.weight u 2 ≤ 3 := by
                fin_cases u <;> decide
              omega
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hv2, hv⟩, hdv⟩ }
    have hle' : c'.Le c := (WeightedVertexCover.le_def _ _).mpr
      ⟨Finset.erase_subset _ _, fun _ _ ↦ le_rfl⟩
    have heq : c'.verts = c.verts :=
      ((WeightedVertexCover.equiv_def _ _).mp
        ((WeightedVertexCover.isMinimal_def _).mp hc c' hle')).1
    have hmem : (2 : Fin 4) ∈ c'.verts := heq ▸ h2
    exact (Finset.notMem_erase 2 c.verts) hmem

private theorem weightedPath4_minimal_card_eq_two {c : WeightedVertexCover weightedPath4}
    (hc : c.IsMinimal) : c.verts.card = 2 := by
  have h01 : (0 : Fin 4) ∈ c.verts ∨ (1 : Fin 4) ∈ c.verts := by
    have hadj : weightedPath4.graph.Adj 0 1 := by change path4Adj 0 1; decide
    rcases c.covers hadj with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have h23 : (2 : Fin 4) ∈ c.verts ∨ (3 : Fin 4) ∈ c.verts := by
    have hadj : weightedPath4.graph.Adj 2 3 := by change path4Adj 2 3; decide
    rcases c.covers hadj with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hnot01 := weightedPath4_not_subset_pair hc
  have hnot23 := weightedPath4_not_subset_pair2 hc
  have hsplit : c.verts = (c.verts ∩ {0, 1}) ∪ (c.verts ∩ {2, 3}) := by
    ext x; fin_cases x <;> simp
  have hdisj : Disjoint (c.verts ∩ {0, 1}) (c.verts ∩ {2, 3}) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hc1 : (c.verts ∩ {0, 1}).card = 1 := by
    rcases h01 with h0 | h1
    · have h1n : (1 : Fin 4) ∉ c.verts := fun h1 ↦ hnot01 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      have heq : c.verts ∩ {0, 1} = {0} := by ext x; fin_cases x <;> simp [h0, h1n]
      rw [heq]; simp
    · have h0n : (0 : Fin 4) ∉ c.verts := fun h0 ↦ hnot01 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      have heq : c.verts ∩ {0, 1} = {1} := by ext x; fin_cases x <;> simp [h1, h0n]
      rw [heq]; simp
  have hc2 : (c.verts ∩ {2, 3}).card = 1 := by
    rcases h23 with h2 | h3
    · have h3n : (3 : Fin 4) ∉ c.verts := fun h3 ↦ hnot23 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      have heq : c.verts ∩ {2, 3} = {2} := by ext x; fin_cases x <;> simp [h2, h3n]
      rw [heq]; simp
    · have h2n : (2 : Fin 4) ∉ c.verts := fun h2 ↦ hnot23 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      have heq : c.verts ∩ {2, 3} = {3} := by ext x; fin_cases x <;> simp [h3, h2n]
      rw [heq]; simp
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2]

/-- Non-vacuity witness for Theorems 3.1 and 3.3: the weighted 4-vertex path `P_4` with weights
`(3, 2, 3)` satisfies all hypotheses of Theorem 3.1 jointly (`IsChordal`, `FreeFacetsPartition`,
`SatisfiesNoForbiddenForest`) and is both unmixed and Cohen–Macaulay over every field. -/
theorem weightedPath4_witness.{u} :
    weightedPath4.IsChordal ∧
      FreeFacetsPartition weightedPath4.graph ∧
      SatisfiesNoForbiddenForest weightedPath4 ∧
      weightedPath4.IsUnmixed ∧
      weightedPath4.IsCohenMacaulay.{u} := by
  have hch := weightedPath4_isChordal
  have hunm : weightedPath4.IsUnmixed :=
    weightedPath4.isUnmixed_def.mpr fun _ _ h₁ h₂ ↦
      (weightedPath4_minimal_card_eq_two h₁).trans (weightedPath4_minimal_card_eq_two h₂).symm
  have hpart : FreeFacetsPartition weightedPath4.graph :=
    freeFacetsPartition_of_isChordal_of_isUnmixed hch hunm
  have hnof : SatisfiesNoForbiddenForest weightedPath4 :=
    satisfiesNoForbiddenForest_of_isUnmixed hpart hunm
  have hcm : weightedPath4.IsCohenMacaulay.{u} :=
    isCohenMacaulay_of_isChordal_of_isUnmixed.{u} weightedPath4 hch hunm
  exact ⟨hch, hpart, hnof, hunm, hcm⟩

end

end Papers.arxiv_2309_02414
