module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Positive `ℓ`-Degree Turán Problem

Definitions and elementary properties from Section 1 and Section 5 of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Subset degree (`subDegree`)**: the number `deg_L(G)` of edges of a `k`-graph `G` containing
   a subset `L ⊆ V(G)`.
2. **Minimum positive `ℓ`-degree (`minPosCodegree`) and minimum `ℓ`-degree (`minCodegree`)**:
   `δ_ℓ^+(G)` (taking `0` when `E(G) = ∅`) and `δ_ℓ(G)`.
3. **Positive `ℓ`-degree Turán function and asymptotic density (`posCodegreeTuran`,
   `posCodegreeDensity`)**: `co^+ex_ℓ(n, ℱ)` and `γ_ℓ^+(ℱ) := limsup_{n → ∞} co^+ex_ℓ(n, ℱ) /
   (n - ℓ).choose (k - ℓ)`, together with their full-`ℓ`-degree counterparts `codegreeTuran` and
   `codegreeDensity`.

## Main declarations

* `Papers.arxiv_2302_08123.subDegree`
* `Papers.arxiv_2302_08123.minPosCodegree`, `Papers.arxiv_2302_08123.minCodegree`
* `Papers.arxiv_2302_08123.posCodegreeTuran`, `Papers.arxiv_2302_08123.codegreeTuran`
* `Papers.arxiv_2302_08123.posCodegreeDensity`, `Papers.arxiv_2302_08123.codegreeDensity`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 1 (lines 136–155) & eqs. (1)–(2): `subDegree`,
    `minPosCodegree`, `posCodegreeTuran`, `posCodegreeDensity`, `codegreeTuran`,
    `codegreeDensity`.
  - Section 5 (line 647): `minCodegree`.
-/

@[expose] public section

open Filter Finset TauCeti TauCeti.UniformHypergraph
open scoped Topology

namespace Papers.arxiv_2302_08123

/-! ### Subset degree, minimum positive `ℓ`-degree, and minimum `ℓ`-degree -/

section Degrees

variable {k : ℕ} {V : Type*}

/-- The degree `deg_L(G)` of a vertex subset `L` in a `k`-uniform hypergraph `G`: the number of
edges of `G` containing `L`. Delegates to `TauCeti.UniformHypergraph.codegree`. -/
noncomputable def subDegree (G : UniformHypergraph k V) (L : Finset V) : ℕ :=
  @codegree k V (Classical.decEq V) G L

/-- `subDegree` coincides with the canonical `TauCeti.UniformHypergraph.codegree`. -/
@[simp]
lemma subDegree_eq_codegree [DecidableEq V] (G : UniformHypergraph k V) (L : Finset V) :
    subDegree G L = G.codegree L := by
  dsimp only [subDegree]
  rw [@codegree_def _ _ (Classical.decEq V) G L, codegree_def]
  congr 1
  ext e
  simp

/-- Definitional unfolding of `subDegree`. -/
lemma subDegree_def [DecidableEq V] (G : UniformHypergraph k V) (L : Finset V) :
    subDegree G L = #(G.edges.filter (L ⊆ ·)) := by
  rw [subDegree_eq_codegree, codegree_def]

/-- In the empty hypergraph, every subset has degree `0`. -/
@[simp]
lemma subDegree_empty (L : Finset V) : subDegree (empty k V) L = 0 := by
  classical
  rw [subDegree_def]
  simp

/-- Degree of the empty set is the total number of edges. -/
@[simp]
lemma subDegree_empty_set (G : UniformHypergraph k V) : subDegree G ∅ = #G.edges := by
  classical
  simp

/-- On a finite vertex type, `subDegree G L ≤ (card V - #L).choose (k - #L)`. -/
lemma subDegree_le_choose [Fintype V] (G : UniformHypergraph k V) (L : Finset V) :
    subDegree G L ≤ (Fintype.card V - #L).choose (k - #L) := by
  classical
  rw [subDegree_def]
  let rest := (Finset.univ \ L).powersetCard (k - #L)
  have hcard_rest : #rest = (Fintype.card V - #L).choose (k - #L) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [← hcard_rest]
  refine Finset.card_le_card_of_injOn (fun e ↦ e \ L) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter] at he
    have hek : #e = k := G.edge_card e he.1
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨_, hxL⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxL⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he.2, hek]
  · simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    dsimp only at hEq
    calc e₁ = (e₁ \ L) ∪ L := (Finset.sdiff_union_of_subset he₁.2).symm
      _ = (e₂ \ L) ∪ L := by rw [hEq]
      _ = e₂ := Finset.sdiff_union_of_subset he₂.2

/-- Degree is preserved under hypergraph isomorphism. -/
lemma subDegree_congr {U : Type*}
    {G₁ : UniformHypergraph k U} {G₂ : UniformHypergraph k V}
    (φ : G₁.Iso G₂) (L : Finset U) :
    subDegree G₂ (L.map φ.toEquiv.toEmbedding) = subDegree G₁ L := by
  classical
  rw [subDegree_def, subDegree_def]
  refine Finset.card_bij (fun e _ ↦ e.map φ.toEquiv.symm.toEmbedding) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    have hback : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by
      ext v; simp
    refine ⟨φ.map_mem_edges_iff.mp (hback.symm ▸ he.1), ?_⟩
    intro u hu
    have hfu : φ.toEquiv u ∈ e := he.2 (Finset.mem_map_of_mem _ hu)
    exact Finset.mem_map.mpr ⟨φ.toEquiv u, hfu, φ.toEquiv.symm_apply_apply u⟩
  · intro e₁ _ e₂ _ hEq
    exact Finset.map_injective φ.toEquiv.symm.toEmbedding hEq
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨e.map φ.toEquiv.toEmbedding, Finset.mem_filter.mpr
      ⟨φ.map_mem_edges_iff.mpr he.1, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_map_of_mem _ (he.2 hu)
    · ext u
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ (φ.toEquiv.symm_apply_apply a ▸ hEq) ▸ ha,
        fun hu ↦ ⟨φ.toEquiv u, ⟨u, hu, rfl⟩, φ.toEquiv.symm_apply_apply u⟩⟩

/-- The **minimum positive `ℓ`-degree** `δ_ℓ^+(G)` of a `k`-uniform hypergraph `G`: the minimum
of `deg_L(G)` over all `ℓ`-subsets `L` with `deg_L(G) > 0`, or `0` if `G` has no edges. -/
noncomputable def minPosCodegree (ℓ : ℕ) (G : UniformHypergraph k V) : ℕ := by
  classical
  let covered := G.edges.biUnion (fun e ↦ e.powersetCard ℓ)
  exact if h : covered.Nonempty then (covered.image (subDegree G)).min' (h.image _) else 0

/-- Definitional unfolding of `minPosCodegree`. -/
lemma minPosCodegree_def [DecidableEq V] (ℓ : ℕ) (G : UniformHypergraph k V) :
    minPosCodegree ℓ G =
      let covered := G.edges.biUnion (fun e ↦ e.powersetCard ℓ)
      if h : covered.Nonempty then (covered.image (subDegree G)).min' (h.image _) else 0 := by
  dsimp only [minPosCodegree]
  congr!

/-- If `G` has no edges, `δ_ℓ^+(G) = 0`. -/
@[simp]
lemma minPosCodegree_empty (ℓ : ℕ) : minPosCodegree ℓ (empty k V) = 0 := by
  classical
  simp [minPosCodegree]

/-- Every `ℓ`-subset `L` with positive degree has `deg_L(G) ≥ δ_ℓ^+(G)`. -/
lemma minPosCodegree_le_subDegree {ℓ : ℕ} {G : UniformHypergraph k V} {L : Finset V}
    (hL : #L = ℓ) (hpos : 0 < subDegree G L) :
    minPosCodegree ℓ G ≤ subDegree G L := by
  classical
  rw [subDegree_def] at hpos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at he
  have hLcov : L ∈ G.edges.biUnion (fun e' ↦ e'.powersetCard ℓ) :=
    Finset.mem_biUnion.mpr ⟨e, he.1, Finset.mem_powersetCard.mpr ⟨he.2, hL⟩⟩
  have hcov_ne : (G.edges.biUnion (fun e' ↦ e'.powersetCard ℓ)).Nonempty := ⟨L, hLcov⟩
  dsimp only [minPosCodegree]
  simp only [hcov_ne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hLcov)

/-- When `ℓ ≤ k` and `G` is nonempty, `δ_ℓ^+(G)` is strictly positive. -/
lemma minPosCodegree_pos_of_edges_nonempty {ℓ : ℕ} (hℓk : ℓ ≤ k)
    {G : UniformHypergraph k V} (hne : G.edges.Nonempty) :
    0 < minPosCodegree ℓ G := by
  classical
  rcases hne with ⟨e₀, he₀⟩
  have he₀k : #e₀ = k := G.edge_card e₀ he₀
  obtain ⟨L₀, hL₀sub, hL₀card⟩ := Finset.exists_subset_card_eq (hℓk.trans_eq he₀k.symm)
  have hL₀cov : L₀ ∈ G.edges.biUnion (fun e ↦ e.powersetCard ℓ) :=
    Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_powersetCard.mpr ⟨hL₀sub, hL₀card⟩⟩
  have hcov_ne : (G.edges.biUnion (fun e ↦ e.powersetCard ℓ)).Nonempty := ⟨L₀, hL₀cov⟩
  dsimp only [minPosCodegree]
  simp only [hcov_ne, ↓reduceDIte, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨L, hL, rfl⟩
  rcases Finset.mem_biUnion.mp hL with ⟨e, he, hLe⟩
  rw [subDegree_def]
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, (Finset.mem_powersetCard.mp hLe).1⟩⟩

/-- Characterization of lower bounds `m ≤ δ_ℓ^+(G)` for a nonempty `k`-graph `G` (`ℓ ≤ k`). -/
lemma le_minPosCodegree_iff {ℓ m : ℕ} (hℓk : ℓ ≤ k)
    {G : UniformHypergraph k V} (hne : G.edges.Nonempty) :
    m ≤ minPosCodegree ℓ G ↔
      ∀ L : Finset V, #L = ℓ → subDegree G L = 0 ∨ m ≤ subDegree G L := by
  classical
  rcases hne with ⟨e₀, he₀⟩
  have he₀k : #e₀ = k := G.edge_card e₀ he₀
  obtain ⟨L₀, hL₀sub, hL₀card⟩ := Finset.exists_subset_card_eq (hℓk.trans_eq he₀k.symm)
  have hL₀cov : L₀ ∈ G.edges.biUnion (fun e ↦ e.powersetCard ℓ) :=
    Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_powersetCard.mpr ⟨hL₀sub, hL₀card⟩⟩
  have hcov_ne : (G.edges.biUnion (fun e ↦ e.powersetCard ℓ)).Nonempty := ⟨L₀, hL₀cov⟩
  constructor
  · intro hm L hL
    by_cases h0 : subDegree G L = 0
    · exact Or.inl h0
    · exact Or.inr (hm.trans (minPosCodegree_le_subDegree hL (Nat.pos_of_ne_zero h0)))
  · intro hall
    dsimp only [minPosCodegree]
    simp only [hcov_ne, ↓reduceDIte, Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨L, hL, rfl⟩
    rcases Finset.mem_biUnion.mp hL with ⟨e, he, hLe⟩
    obtain ⟨hLsub, hLcard⟩ := Finset.mem_powersetCard.mp hLe
    have hpos : 0 < subDegree G L := by
      rw [subDegree_def]
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hLsub⟩⟩
    exact (hall L hLcard).resolve_left hpos.ne'

/-- On a finite vertex type, `δ_ℓ^+(G) ≤ (card V - ℓ).choose (k - ℓ)`. -/
lemma minPosCodegree_le_choose [Fintype V] (ℓ : ℕ) (G : UniformHypergraph k V) :
    minPosCodegree ℓ G ≤ (Fintype.card V - ℓ).choose (k - ℓ) := by
  classical
  dsimp only [minPosCodegree]
  split_ifs with hcov
  · rcases hcov with ⟨L, hL⟩
    rcases Finset.mem_biUnion.mp hL with ⟨e, _, hLe⟩
    have hLcard : #L = ℓ := (Finset.mem_powersetCard.mp hLe).2
    have hmin := Finset.min'_le ((G.edges.biUnion (fun e' ↦ e'.powersetCard ℓ)).image (subDegree G))
      (subDegree G L) (Finset.mem_image_of_mem _ hL)
    exact hmin.trans (hLcard ▸ subDegree_le_choose G L)
  · exact Nat.zero_le _

/-- `δ_ℓ^+(G)` is invariant under hypergraph isomorphism. -/
lemma minPosCodegree_congr {U : Type*} {G₁ : UniformHypergraph k U}
    {G₂ : UniformHypergraph k V} (h : G₁.IsIso G₂) (ℓ : ℕ) :
    minPosCodegree ℓ G₁ = minPosCodegree ℓ G₂ := by
  classical
  rcases isIso_iff.mp h with ⟨φ⟩
  dsimp only [minPosCodegree]
  let cov₁ := G₁.edges.biUnion (fun e ↦ e.powersetCard ℓ)
  let cov₂ := G₂.edges.biUnion (fun e ↦ e.powersetCard ℓ)
  have himg_cov : cov₁.image (fun L ↦ L.map φ.toEquiv.toEmbedding) = cov₂ := by
    ext L₂
    simp only [cov₁, cov₂, Finset.mem_image, Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨L₁, ⟨e₁, he₁, hL₁sub, hL₁card⟩, rfl⟩
      refine ⟨e₁.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr he₁, ?_, by simp [hL₁card]⟩
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact Finset.mem_map_of_mem _ (hL₁sub hu)
    · rintro ⟨e₂, he₂, hL₂sub, hL₂card⟩
      have hback : (e₂.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e₂ := by
        ext v; simp
      refine ⟨L₂.map φ.toEquiv.symm.toEmbedding,
        ⟨e₂.map φ.toEquiv.symm.toEmbedding, φ.map_mem_edges_iff.mp (hback.symm ▸ he₂), ?_, ?_⟩, ?_⟩
      · intro u hu
        rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
        exact Finset.mem_map_of_mem _ (hL₂sub hv)
      · simp [hL₂card]
      · ext v; simp
  have himg_deg : cov₂.image (subDegree G₂) = cov₁.image (subDegree G₁) := by
    rw [← himg_cov, Finset.image_image]
    exact Finset.image_congr fun L₁ _ ↦ subDegree_congr φ L₁
  by_cases h1 : cov₁.Nonempty
  · have h2 : cov₂.Nonempty := by rw [← himg_cov]; exact h1.image _
    dsimp only [cov₁, cov₂] at h1 h2
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    exact himg_deg.symm
  · have h2 : ¬ cov₂.Nonempty := by rw [← himg_cov]; simpa using h1
    dsimp only [cov₁, cov₂] at h1 h2
    simp only [h1, h2, ↓reduceDIte]

/-- The **minimum `ℓ`-degree** `δ_ℓ(G)` of a `k`-uniform hypergraph `G` on a finite vertex type,
defined as the minimum of `deg_L(G)` over all `ℓ`-subsets `L ⊆ V(G)` (and `0` if `card V < ℓ`). -/
noncomputable def minCodegree [Fintype V] (ℓ : ℕ) (G : UniformHypergraph k V) : ℕ := by
  classical
  let subs := (Finset.univ : Finset V).powersetCard ℓ
  exact if h : subs.Nonempty then (subs.image (subDegree G)).min' (h.image _) else 0

/-- Definitional unfolding of `minCodegree`. -/
lemma minCodegree_def [Fintype V] (ℓ : ℕ) (G : UniformHypergraph k V) :
    minCodegree ℓ G =
      let subs := (Finset.univ : Finset V).powersetCard ℓ
      if h : subs.Nonempty then (subs.image (subDegree G)).min' (h.image _) else 0 := rfl

/-- Always `δ_ℓ(G) ≤ δ_ℓ^+(G)`. -/
lemma minCodegree_le_minPosCodegree [Fintype V] (ℓ : ℕ) (G : UniformHypergraph k V) :
    minCodegree ℓ G ≤ minPosCodegree ℓ G := by
  classical
  by_cases hcov : (G.edges.biUnion (fun e ↦ e.powersetCard ℓ)).Nonempty
  · obtain ⟨L, hL⟩ := hcov
    have hcov' : (G.edges.biUnion (fun e ↦ e.powersetCard ℓ)).Nonempty := ⟨L, hL⟩
    rcases Finset.mem_biUnion.mp hL with ⟨e, _, hLe⟩
    have hLsub : L ∈ (Finset.univ : Finset V).powersetCard ℓ :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hLe).2⟩
    have hsub : ((Finset.univ : Finset V).powersetCard ℓ).Nonempty := ⟨L, hLsub⟩
    dsimp only [minPosCodegree]
    simp only [hcov', ↓reduceDIte, Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨L', hL', rfl⟩
    rcases Finset.mem_biUnion.mp hL' with ⟨e', _, hL'e⟩
    have hL'sub : L' ∈ (Finset.univ : Finset V).powersetCard ℓ :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hL'e).2⟩
    dsimp only [minCodegree]
    simp only [hsub, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hL'sub)
  · dsimp only [minPosCodegree]
    simp only [hcov, ↓reduceDIte]
    dsimp only [minCodegree]
    split_ifs with hsub
    · rcases hsub with ⟨L, hL⟩
      have hLcard : #L = ℓ := (Finset.mem_powersetCard.mp hL).2
      have hdeg0 : subDegree G L = 0 := by
        rw [subDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hLe
        apply hcov
        exact ⟨L, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨hLe, hLcard⟩⟩⟩
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hL)).trans hdeg0.le
    · exact Nat.zero_le _

end Degrees

/-! ### Positive `ℓ`-degree Turán numbers and asymptotic densities -/

section ExtremalFunctions

/-- The **positive `ℓ`-degree Turán function** `co^+ex_ℓ(n, ℱ)`: the maximum of `δ_ℓ^+(G)` over
all `ℱ`-free `k`-uniform hypergraphs `G` on `Fin n`. -/
noncomputable def posCodegreeTuran (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : ℕ :=
  (freeHypergraphs k ℱ n).sup (minPosCodegree ℓ)

/-- Definitional unfolding of `posCodegreeTuran`. -/
lemma posCodegreeTuran_def (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    posCodegreeTuran k ℓ n ℱ = (freeHypergraphs k ℱ n).sup (minPosCodegree ℓ) := rfl

/-- Every `ℱ`-free `k`-uniform hypergraph `G` on a finite vertex type `V` satisfies
`δ_ℓ^+(G) ≤ co^+ex_ℓ(|V|, ℱ)`. -/
lemma minPosCodegree_le_posCodegreeTuran {k ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {G : UniformHypergraph k V} (hfree : G.IsFree ℱ) :
    minPosCodegree ℓ G ≤ posCodegreeTuran k ℓ (Fintype.card V) ℱ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : UniformHypergraph k (Fin (Fintype.card V)) := G.mapEquiv e
  have hiso : G.IsIso G' := isIso_iff.mpr ⟨G.isoMapEquiv e⟩
  have hfree' : G'.IsFree ℱ := by
    rw [isFree_iff] at hfree ⊢
    intro F hF hemb
    obtain ⟨f, hf⟩ := embeds_iff.mp hemb
    obtain ⟨hf_inj, hf_hom⟩ := isEmbed_iff.mp hf
    refine hfree F hF (embeds_iff.mpr ⟨e.symm ∘ f, isEmbed_iff.mpr
      ⟨e.symm.injective.comp hf_inj, isHom_iff.mpr fun edge hedge ↦ ?_⟩⟩)
    have hedge' : edge.image f ∈ G'.edges := (isHom_iff.mp hf_hom) edge hedge
    refine (G.isoMapEquiv e).map_mem_edges_iff.mp ?_
    convert hedge' using 2
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Function.comp_apply, Equiv.coe_toEmbedding,
      isoMapEquiv_toEquiv]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq ▸ (e.apply_symm_apply (f a)).symm⟩,
      fun ⟨a, ha, hEq⟩ ↦ ⟨e.symm (f a), ⟨a, ha, rfl⟩, hEq ▸ e.apply_symm_apply (f a)⟩⟩
  rw [minPosCodegree_congr hiso ℓ]
  dsimp only [posCodegreeTuran]
  exact Finset.le_sup (mem_freeHypergraphs_iff.mpr hfree')

/-- Upper bound `co^+ex_ℓ(n, ℱ) ≤ (n - ℓ).choose (k - ℓ)`. -/
lemma posCodegreeTuran_le_choose (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    posCodegreeTuran k ℓ n ℱ ≤ (n - ℓ).choose (k - ℓ) := by
  dsimp only [posCodegreeTuran]
  refine Finset.sup_le fun G _ ↦ ?_
  simpa using minPosCodegree_le_choose ℓ G

/-- For `ℓ = 0`, `co^+ex_0(n, ℱ)` equals the classical Turán number `ex(n, ℱ)`. -/
lemma posCodegreeTuran_zero_eq_turanNumber (k n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    posCodegreeTuran k 0 n ℱ = turanNumber k ℱ n := by
  classical
  dsimp only [posCodegreeTuran]
  rw [turanNumber_def]
  refine Finset.sup_congr rfl fun G _ ↦ ?_
  dsimp only [minPosCodegree]
  by_cases hG : G.edges.Nonempty
  · have hcov : (G.edges.biUnion (fun e ↦ e.powersetCard 0)).Nonempty := by
      rcases hG with ⟨e, he⟩
      exact ⟨∅, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
    have himg : (G.edges.biUnion (fun e ↦ e.powersetCard 0)).image (subDegree G) = {#G.edges} := by
      ext m
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.card_eq_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨L, ⟨e, _, _, rfl⟩, rfl⟩
        exact subDegree_empty_set G
      · rintro rfl
        rcases hG with ⟨e, he⟩
        exact ⟨∅, ⟨e, he, Finset.empty_subset _, rfl⟩, subDegree_empty_set G⟩
    split_ifs with hcov'
    · convert Finset.min'_singleton #G.edges
      convert himg
    · exfalso
      apply hcov'
      convert hcov
  · have hemp : G.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hemp]

/-- The **positive `ℓ`-degree Turán density** `γ_ℓ^+(ℱ) := limsup_{n → ∞} co^+ex_ℓ(n, ℱ) /
(n - ℓ).choose (k - ℓ)`. -/
noncomputable def posCodegreeDensity (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ))
    Filter.atTop

/-- Definitional unfolding of `posCodegreeDensity`. -/
lemma posCodegreeDensity_def (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    posCodegreeDensity k ℓ ℱ = Filter.limsup
      (fun n : ℕ ↦ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ))
      Filter.atTop := rfl

private lemma posCodegreeRatio_nonneg (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    0 ≤ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ) := by
  positivity

private lemma posCodegreeRatio_le_one (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ) ≤ 1 := by
  have hle : (posCodegreeTuran k ℓ n ℱ : ℝ) ≤ ((n - ℓ).choose (k - ℓ) : ℝ) := by
    exact_mod_cast posCodegreeTuran_le_choose k ℓ n ℱ
  by_cases h0 : ((n - ℓ).choose (k - ℓ) : ℝ) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    exact hle

/-- `0 ≤ γ_ℓ^+(ℱ)`. -/
lemma posCodegreeDensity_nonneg (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    0 ≤ posCodegreeDensity k ℓ ℱ := by
  dsimp only [posCodegreeDensity]
  refine Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall fun n : ℕ ↦ posCodegreeRatio_nonneg k ℓ n ℱ)
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
      posCodegreeRatio_le_one k ℓ n ℱ)⟩

/-- `γ_ℓ^+(ℱ) ≤ 1`. -/
lemma posCodegreeDensity_le_one (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    posCodegreeDensity k ℓ ℱ ≤ 1 := by
  dsimp only [posCodegreeDensity]
  refine Filter.limsup_le_of_le
    ⟨0, fun a ha ↦ by
      rcases (Filter.eventually_map.mp ha).exists with ⟨n, hn⟩
      exact (posCodegreeRatio_nonneg k ℓ n ℱ).trans hn⟩
    (Eventually.of_forall fun n : ℕ ↦ posCodegreeRatio_le_one k ℓ n ℱ)

/-- The **`ℓ`-degree Turán function** `co-ex_ℓ(n, ℱ)`: the maximum of `δ_ℓ(G)` over all
`ℱ`-free `k`-uniform hypergraphs `G` on `Fin n`. -/
noncomputable def codegreeTuran (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : ℕ :=
  (freeHypergraphs k ℱ n).sup (minCodegree ℓ)

/-- Every `ℱ`-free `k`-uniform hypergraph `G` on `V` satisfies `δ_ℓ(G) ≤ co-ex_ℓ(|V|, ℱ)`. -/
lemma minCodegree_le_codegreeTuran {k ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {G : UniformHypergraph k V} (hfree : G.IsFree ℱ) :
    minCodegree ℓ G ≤ codegreeTuran k ℓ (Fintype.card V) ℱ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : UniformHypergraph k (Fin (Fintype.card V)) := G.mapEquiv e
  have hiso : G.IsIso G' := isIso_iff.mpr ⟨G.isoMapEquiv e⟩
  have hfree' : G'.IsFree ℱ := by
    rw [isFree_iff] at hfree ⊢
    intro F hF hemb
    obtain ⟨f, hf⟩ := embeds_iff.mp hemb
    obtain ⟨hf_inj, hf_hom⟩ := isEmbed_iff.mp hf
    refine hfree F hF (embeds_iff.mpr ⟨e.symm ∘ f, isEmbed_iff.mpr
      ⟨e.symm.injective.comp hf_inj, isHom_iff.mpr fun edge hedge ↦ ?_⟩⟩)
    have hedge' : edge.image f ∈ G'.edges := (isHom_iff.mp hf_hom) edge hedge
    refine (G.isoMapEquiv e).map_mem_edges_iff.mp ?_
    convert hedge' using 2
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Function.comp_apply, Equiv.coe_toEmbedding,
      isoMapEquiv_toEquiv]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq ▸ (e.apply_symm_apply (f a)).symm⟩,
      fun ⟨a, ha, hEq⟩ ↦ ⟨e.symm (f a), ⟨a, ha, rfl⟩, hEq ▸ e.apply_symm_apply (f a)⟩⟩
  have hcongr : minCodegree ℓ G = minCodegree ℓ G' := by
    dsimp only [minCodegree]
    let sub₁ := (Finset.univ : Finset V).powersetCard ℓ
    let sub₂ := (Finset.univ : Finset (Fin (Fintype.card V))).powersetCard ℓ
    have himg_sub : sub₁.image (fun L ↦ L.map e.toEmbedding) = sub₂ := by
      ext L₂
      simp only [sub₁, sub₂, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      constructor
      · rintro ⟨L₁, hL₁, rfl⟩; simp [hL₁]
      · rintro hL₂
        refine ⟨L₂.map e.symm.toEmbedding, by simp [hL₂], ?_⟩
        ext v; simp
    have himg_deg : sub₂.image (subDegree G') = sub₁.image (subDegree G) := by
      rw [← himg_sub, Finset.image_image]
      refine Finset.image_congr fun L₁ _ ↦ ?_
      change subDegree G' (L₁.map e.toEmbedding) = subDegree G L₁
      have hmap_eq : L₁.map e.toEmbedding = L₁.map (G.isoMapEquiv e).toEquiv.toEmbedding := by
        ext v; simp
      rw [hmap_eq]
      exact subDegree_congr (G.isoMapEquiv e) L₁
    by_cases h1 : sub₁.Nonempty
    · have h2 : sub₂.Nonempty := by rw [← himg_sub]; exact h1.image _
      dsimp only [sub₁, sub₂] at h1 h2
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      exact himg_deg.symm
    · have h2 : ¬ sub₂.Nonempty := by rw [← himg_sub]; simpa using h1
      dsimp only [sub₁, sub₂] at h1 h2
      simp only [h1, h2, ↓reduceDIte]
  rw [hcongr]
  dsimp only [codegreeTuran]
  exact Finset.le_sup (mem_freeHypergraphs_iff.mpr hfree')

/-- Always `co-ex_ℓ(n, ℱ) ≤ co^+ex_ℓ(n, ℱ)`. -/
lemma codegreeTuran_le_posCodegreeTuran (k ℓ n : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    codegreeTuran k ℓ n ℱ ≤ posCodegreeTuran k ℓ n ℱ := by
  dsimp only [codegreeTuran, posCodegreeTuran]
  exact Finset.sup_mono_fun fun G _ ↦ minCodegree_le_minPosCodegree ℓ G

/-- The **`ℓ`-degree Turán density** `γ_ℓ(ℱ) := limsup_{n → ∞} co-ex_ℓ(n, ℱ) /
(n - ℓ).choose (k - ℓ)`. -/
noncomputable def codegreeDensity (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ (codegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ))
    Filter.atTop

/-- Definitional unfolding of `codegreeDensity`. -/
lemma codegreeDensity_def (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    codegreeDensity k ℓ ℱ = Filter.limsup
      (fun n : ℕ ↦ (codegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ))
      Filter.atTop := rfl

/-- Always `γ_ℓ(ℱ) ≤ γ_ℓ^+(ℱ)`. -/
lemma codegreeDensity_le_posCodegreeDensity (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    codegreeDensity k ℓ ℱ ≤ posCodegreeDensity k ℓ ℱ := by
  dsimp only [codegreeDensity, posCodegreeDensity]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n : ℕ ↦ ?_)
    ⟨0, fun a ha ↦ by
      rcases (Filter.eventually_map.mp ha).exists with ⟨n, hn⟩
      exact (by positivity : (0 : ℝ) ≤
        (codegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ)).trans hn⟩
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
      posCodegreeRatio_le_one k ℓ n ℱ)⟩
  · gcongr
    exact codegreeTuran_le_posCodegreeTuran k ℓ n ℱ

end ExtremalFunctions

end Papers.arxiv_2302_08123
