module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BipartiteCover
public import PaperLib.InformationTheory.Coding.CoveringRate
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Bipartite Coverings of Graphs and Complete Multigraphs: Core Definitions

Core definitions, canonical bridges, and basic invariants for Noga Alon, *On bipartite coverings
of graphs and multigraphs* (`arXiv:2307.16784v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16784.IsBipartiteSubgraphCover`: a family of bipartite subgraphs of the
  complete graph on `V` covering every edge of `G : SimpleGraph V`.
- `Papers.arxiv_2307_16784.IsCompleteMultigraphBipartiteCover`: a family of bipartite subgraphs
  of the complete graph on `V` covering every pair of distinct vertices at least `lam` times.
- `Papers.arxiv_2307_16784.coverCapacity`: the sum `∑ i, |V(H_i)|` of the vertex counts of the
  bipartite subgraphs in a covering.
- `Papers.arxiv_2307_16784.completeBipartiteSubgraph` and
  `Papers.arxiv_2307_16784.exists_color_classes_of_isBipartite`: complete bipartite subgraphs
  from disjoint color classes `(L, R)` and the without-loss-of-generality color-class extraction
  for arbitrary bipartite subgraphs, identifying `coverCapacity` with
  `∑ v, SimpleGraph.bipartiteCoverMemDegree L R v`.
- `Papers.arxiv_2307_16784.minCoverCapacity`: the minimum capacity `cap(n, λ)` of a `λ`-fold
  bipartite covering of `K_n^λ`.
- `Papers.arxiv_2307_16784.minBinaryCodeLength`: the minimum length `k(n, λ)` of a binary code
  with at least `n` codewords and pairwise Hamming distance at least `λ`.
- `Papers.arxiv_2307_16784.localIndepNum`: the maximum size `α_v` of an independent set of `G`
  containing vertex `v`, together with `1 ≤ α_v ≤ |V| - d_G(v)`.
- `Papers.arxiv_2307_16784.qaryEntropyBase_two_eq`: algebraic identity expressing
  `Real.qaryEntropyBase 2 x` as `-x * log₂ x - (1 - x) * log₂ (1 - x)`.

## Source correspondence

- `main.tex`, lines 77–86: `IsBipartiteSubgraphCover`,
  `coverCapacity`.
- `main.tex`, lines 92–97, 119–121:
  `IsCompleteMultigraphBipartiteCover`, `minCoverCapacity`.
- `main.tex`, lines 134–136, 150: `minBinaryCodeLength`,
  `qaryEntropyBase_two_eq`.
- `main.tex`, lines 174–176, 181: `localIndepNum`,
  `localIndepNum_le_card_sub_degree`.
- `main.tex`, lines 233–242, 388–400:
  `completeBipartiteSubgraph`, `exists_color_classes_of_isBipartite`,
  `exists_bipartiteCover_of_isBipartiteSubgraphCover`,
  `exists_color_classes_of_isCompleteMultigraphBipartiteCover`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the `λ ≥ 2` boundary note on the
second item of the upper-bound theorem).
-/

public section

namespace Papers.arxiv_2307_16784

open Finset

/-! ### 1. Bipartite Subgraph Coverings of Simple Graphs and Complete Multigraphs -/

/-- A collection `H : ι → (⊤ : SimpleGraph V).Subgraph` of subgraphs of the complete graph on `V`
is a **bipartite covering** of `G : SimpleGraph V` if each `H i` is bipartite on its vertex set
`(H i).verts` and every edge of `G` belongs to at least one `H i`. -/
def IsBipartiteSubgraphCover {V ι : Type*} (G : SimpleGraph V)
    (H : ι → (⊤ : SimpleGraph V).Subgraph) : Prop :=
  (∀ i, (H i).coe.IsBipartite) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, (H i).Adj u v

lemma isBipartiteSubgraphCover_def {V ι : Type*} (G : SimpleGraph V)
    (H : ι → (⊤ : SimpleGraph V).Subgraph) :
    IsBipartiteSubgraphCover G H =
      ((∀ i, (H i).coe.IsBipartite) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, (H i).Adj u v) := by
  rfl

@[simp, grind =]
theorem isBipartiteSubgraphCover_iff {V ι : Type*} {G : SimpleGraph V}
    {H : ι → (⊤ : SimpleGraph V).Subgraph} :
    IsBipartiteSubgraphCover G H ↔
      (∀ i, (H i).coe.IsBipartite) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, (H i).Adj u v := by
  rfl

/-- Bipartite subgraph coverings are antitone in the covered graph. -/
theorem IsBipartiteSubgraphCover.anti {V ι : Type*} {G₁ G₂ : SimpleGraph V}
    {H : ι → (⊤ : SimpleGraph V).Subgraph} (hH : IsBipartiteSubgraphCover G₂ H)
    (hle : G₁ ≤ G₂) : IsBipartiteSubgraphCover G₁ H :=
  ⟨hH.1, fun _ _ huv ↦ hH.2 (hle huv)⟩

/-- A collection `H : ι → (⊤ : SimpleGraph V).Subgraph` is a **`λ`-fold bipartite covering** of
the complete multigraph `K_V^λ` on `V` if each `H i` is bipartite on `(H i).verts` and every pair
of distinct vertices of `V` is adjacent in at least `lam` of the graphs `H i`. -/
def IsCompleteMultigraphBipartiteCover (V : Type*) {ι : Type*} (lam : ℕ)
    (H : ι → (⊤ : SimpleGraph V).Subgraph) : Prop :=
  (∀ i, (H i).coe.IsBipartite) ∧
    ∀ ⦃u v : V⦄, u ≠ v → lam ≤ {i : ι | (H i).Adj u v}.ncard

lemma isCompleteMultigraphBipartiteCover_def (V : Type*) {ι : Type*} (lam : ℕ)
    (H : ι → (⊤ : SimpleGraph V).Subgraph) :
    IsCompleteMultigraphBipartiteCover V lam H =
      ((∀ i, (H i).coe.IsBipartite) ∧
        ∀ ⦃u v : V⦄, u ≠ v → lam ≤ {i : ι | (H i).Adj u v}.ncard) := by
  rfl

@[simp, grind =]
theorem isCompleteMultigraphBipartiteCover_iff {V ι : Type*} {lam : ℕ}
    {H : ι → (⊤ : SimpleGraph V).Subgraph} :
    IsCompleteMultigraphBipartiteCover V lam H ↔
      (∀ i, (H i).coe.IsBipartite) ∧
        ∀ ⦃u v : V⦄, u ≠ v → lam ≤ {i : ι | (H i).Adj u v}.ncard := by
  rfl

/-- Monotonicity of `IsCompleteMultigraphBipartiteCover` when lowering the multiplicity `lam`. -/
theorem IsCompleteMultigraphBipartiteCover.mono_lam {V ι : Type*} {lam₁ lam₂ : ℕ}
    {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam₂ H) (hle : lam₁ ≤ lam₂) :
    IsCompleteMultigraphBipartiteCover V lam₁ H :=
  ⟨hH.1, fun _ _ huv ↦ hle.trans (hH.2 huv)⟩

/-- For a finite index type `ι`, a `1`-fold covering of the complete multigraph on `V` is
precisely a bipartite subgraph covering of `(⊤ : SimpleGraph V)`. -/
theorem isCompleteMultigraphBipartiteCover_one_iff {V ι : Type*} [Finite ι]
    {H : ι → (⊤ : SimpleGraph V).Subgraph} :
    IsCompleteMultigraphBipartiteCover V 1 H ↔
      IsBipartiteSubgraphCover (⊤ : SimpleGraph V) H := by
  rw [isCompleteMultigraphBipartiteCover_iff, isBipartiteSubgraphCover_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ ?_
  rw [SimpleGraph.top_adj]
  refine imp_congr_right fun _ ↦ ?_
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos (Set.toFinite _)]
  rfl

/-- Every `λ`-fold covering of `K_V^λ` with `1 ≤ λ` is a bipartite covering of `K_V`. -/
theorem IsCompleteMultigraphBipartiteCover.toIsBipartiteSubgraphCover_top {V ι : Type*} [Finite ι]
    {lam : ℕ} {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) (hlam : 1 ≤ lam) :
    IsBipartiteSubgraphCover (⊤ : SimpleGraph V) H :=
  isCompleteMultigraphBipartiteCover_one_iff.mp (hH.mono_lam hlam)

/-- Disjoint union (`Sum.elim`) of a `lam₁`-fold covering and a `lam₂`-fold covering of `K_V`
yields a `(lam₁ + lam₂)`-fold covering. -/
theorem IsCompleteMultigraphBipartiteCover.sumElim {V ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {lam₁ lam₂ : ℕ} {H₁ : ι₁ → (⊤ : SimpleGraph V).Subgraph}
    {H₂ : ι₂ → (⊤ : SimpleGraph V).Subgraph}
    (h₁ : IsCompleteMultigraphBipartiteCover V lam₁ H₁)
    (h₂ : IsCompleteMultigraphBipartiteCover V lam₂ H₂) :
    IsCompleteMultigraphBipartiteCover V (lam₁ + lam₂) (Sum.elim H₁ H₂) := by
  refine ⟨fun x ↦ Sum.casesOn x h₁.1 h₂.1, fun u v huv ↦ ?_⟩
  let S₁ : Set (ι₁ ⊕ ι₂) := Sum.inl '' {i : ι₁ | (H₁ i).Adj u v}
  let S₂ : Set (ι₁ ⊕ ι₂) := Sum.inr '' {j : ι₂ | (H₂ j).Adj u v}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
    cases h
  have heq : {x : ι₁ ⊕ ι₂ | (Sum.elim H₁ H₂ x).Adj u v} = S₁ ∪ S₂ := by
    ext x
    cases x <;> simp [S₁, S₂]
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  exact Nat.add_le_add (h₁.2 huv) (h₂.2 huv)

/-- Reindexing the index family along an equivalence preserves `λ`-fold coverings. -/
theorem IsCompleteMultigraphBipartiteCover.comp_equiv {V ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {lam : ℕ}
    {H : ι₂ → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    IsCompleteMultigraphBipartiteCover V lam (H ∘ e) := by
  refine ⟨fun i ↦ hH.1 (e i), fun u v huv ↦ ?_⟩
  have himg : e '' {i : ι₁ | (H (e i)).Adj u v} = {j : ι₂ | (H j).Adj u v} := by
    ext j
    exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi,
      fun hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩⟩
  dsimp only [Function.comp_def]
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  exact hH.2 huv

/-! ### 2. Capacity of a Bipartite Covering -/

/-- The **capacity** `cap(H) = ∑ i, |V(H_i)|` of a finite family of subgraphs of
`(⊤ : SimpleGraph V)`. -/
noncomputable def coverCapacity {V ι : Type*} [Fintype ι]
    (H : ι → (⊤ : SimpleGraph V).Subgraph) : ℕ :=
  ∑ i : ι, (H i).verts.ncard

lemma coverCapacity_def {V ι : Type*} [Fintype ι]
    (H : ι → (⊤ : SimpleGraph V).Subgraph) :
    coverCapacity H = ∑ i : ι, (H i).verts.ncard := by
  rfl

@[simp]
theorem coverCapacity_empty {V ι : Type*} [Fintype ι] [IsEmpty ι]
    (H : ι → (⊤ : SimpleGraph V).Subgraph) : coverCapacity H = 0 := by
  simp [coverCapacity]

/-- Additivity of `coverCapacity` under `Sum.elim`. -/
@[simp]
theorem coverCapacity_sumElim {V ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (H₁ : ι₁ → (⊤ : SimpleGraph V).Subgraph) (H₂ : ι₂ → (⊤ : SimpleGraph V).Subgraph) :
    coverCapacity (Sum.elim H₁ H₂) = coverCapacity H₁ + coverCapacity H₂ := by
  simp [coverCapacity, Fintype.sum_sum_type]

/-- Reindexing the index family along an equivalence preserves `coverCapacity`. -/
theorem coverCapacity_comp_equiv {V ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (H : ι₂ → (⊤ : SimpleGraph V).Subgraph) :
    coverCapacity (H ∘ e) = coverCapacity H :=
  Fintype.sum_equiv e (fun i ↦ (H (e i)).verts.ncard) (fun j ↦ (H j).verts.ncard) fun _ ↦ rfl

/-! ### 3. Complete Bipartite Subgraphs and Color-Class Reduction -/

/-- The complete bipartite subgraph of `(⊤ : SimpleGraph V)` with disjoint color classes `L` and
`R` and vertex set `L ∪ R`. -/
def completeBipartiteSubgraph {V : Type*} (L R : Set V) (hdisj : Disjoint L R) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := L ∪ R
  Adj u v := (u ∈ L ∧ v ∈ R) ∨ (v ∈ L ∧ u ∈ R)
  adj_sub := by
    rintro u v (⟨huL, hvR⟩ | ⟨hvL, huR⟩)
    · rw [SimpleGraph.top_adj]
      rintro rfl
      exact Set.disjoint_left.mp hdisj huL hvR
    · rw [SimpleGraph.top_adj]
      rintro rfl
      exact Set.disjoint_left.mp hdisj hvL huR
  edge_vert := by
    rintro u v (⟨huL, -⟩ | ⟨-, huR⟩)
    · exact Or.inl huL
    · exact Or.inr huR
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩

@[simp]
theorem completeBipartiteSubgraph_verts {V : Type*} (L R : Set V) (hdisj : Disjoint L R) :
    (completeBipartiteSubgraph L R hdisj).verts = L ∪ R := by
  rfl

@[simp, grind =]
theorem completeBipartiteSubgraph_adj {V : Type*} (L R : Set V) (hdisj : Disjoint L R) (u v : V) :
    (completeBipartiteSubgraph L R hdisj).Adj u v ↔ (u ∈ L ∧ v ∈ R) ∨ (v ∈ L ∧ u ∈ R) := by
  rfl

/-- Every `completeBipartiteSubgraph L R hdisj` is bipartite on its vertex set `L ∪ R`. -/
theorem isBipartite_coe_completeBipartiteSubgraph {V : Type*} (L R : Set V)
    (hdisj : Disjoint L R) : (completeBipartiteSubgraph L R hdisj).coe.IsBipartite := by
  let H := completeBipartiteSubgraph L R hdisj
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := {x : H.verts | x.1 ∈ L}) (t := {x : H.verts | x.1 ∈ R}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp hdisj hxL hxR
  · intro x y hxy
    exact hxy.imp id And.symm

/-- The double-counting identity `∑ i, |L i ∪ R i| = ∑ v, bipartiteCoverMemDegree L R v` for any
family of vertex-set pairs `(L i, R i)`. -/
theorem sum_ncard_union_eq_sum_bipartiteCoverMemDegree {V ι : Type*} [Fintype V] [Fintype ι]
    (L R : ι → Set V) :
    ∑ i : ι, (L i ∪ R i).ncard = ∑ v : V, SimpleGraph.bipartiteCoverMemDegree L R v := by
  classical
  have hcol : ∀ v : V, SimpleGraph.bipartiteCoverMemDegree L R v =
      ∑ i : ι, if v ∈ L i ∨ v ∈ R i then 1 else 0 := by
    intro v
    have hset : ((Finset.univ.filter fun i : ι ↦ v ∈ L i ∨ v ∈ R i) : Set ι) =
        {i : ι | v ∈ L i ∨ v ∈ R i} := by
      ext i
      simp
    rw [SimpleGraph.bipartiteCoverMemDegree_def, ← hset, Set.ncard_coe_finset, Finset.card_filter]
  calc
    ∑ i : ι, (L i ∪ R i).ncard
        = ∑ i : ι, ∑ v : V, if v ∈ L i ∨ v ∈ R i then 1 else 0 := by
          refine sum_congr rfl fun i _ ↦ ?_
          have hset : ((Finset.univ.filter fun v : V ↦ v ∈ L i ∨ v ∈ R i) : Set V) =
              L i ∪ R i := by
            ext v
            simp
          rw [← hset, Set.ncard_coe_finset, Finset.card_filter]
    _ = ∑ v : V, ∑ i : ι, if v ∈ L i ∨ v ∈ R i then 1 else 0 := sum_comm
    _ = ∑ v : V, SimpleGraph.bipartiteCoverMemDegree L R v :=
        sum_congr rfl fun v _ ↦ (hcol v).symm

/-- Capacity of a family of complete bipartite subgraphs equals the sum over vertices of
`SimpleGraph.bipartiteCoverMemDegree`. -/
theorem coverCapacity_completeBipartiteSubgraph {V ι : Type*} [Fintype V] [Fintype ι]
    (L R : ι → Set V) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    coverCapacity (fun i ↦ completeBipartiteSubgraph (L i) (R i) (hdisj i)) =
      ∑ v : V, SimpleGraph.bipartiteCoverMemDegree L R v := by
  simp only [coverCapacity_def, completeBipartiteSubgraph_verts]
  exact sum_ncard_union_eq_sum_bipartiteCoverMemDegree L R

/-- **Without-loss-of-generality color-class extraction**: every bipartite subgraph `H` of
`(⊤ : SimpleGraph V)` admits disjoint color classes `L, R ⊆ V` whose union is `H.verts` and across
which every edge of `H` passes. -/
theorem exists_color_classes_of_isBipartite {V : Type*} (H : (⊤ : SimpleGraph V).Subgraph)
    (hH : H.coe.IsBipartite) :
    ∃ L R : Set V, Disjoint L R ∧ L ∪ R = H.verts ∧
      ∀ ⦃u v : V⦄, H.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (v ∈ L ∧ u ∈ R) := by
  obtain ⟨s, t, hst⟩ := hH.exists_isBipartiteWith
  let L : Set V := Subtype.val '' s
  let R : Set V := Subtype.val '' (Set.univ \ s)
  have hsub : t ⊆ Set.univ \ s := fun x hxt ↦
    ⟨trivial, fun hxs ↦ Set.disjoint_left.mp hst.disjoint hxs hxt⟩
  refine ⟨L, R, Set.disjoint_image_of_injective Subtype.val_injective Set.disjoint_sdiff_right, ?_,
    ?_⟩
  · ext x
    constructor
    · rintro (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact y.2
    · intro hx
      by_cases hxs : (⟨x, hx⟩ : H.verts) ∈ s
      · exact Or.inl ⟨⟨x, hx⟩, hxs, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, ⟨trivial, hxs⟩, rfl⟩
  · intro u v huv
    have hcoe : H.coe.Adj ⟨u, H.edge_vert huv⟩ ⟨v, H.edge_vert huv.symm⟩ := huv.coe
    rcases hst.mem_of_adj hcoe with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨_, hu, rfl⟩, ⟨_, hsub hv, rfl⟩⟩
    · exact Or.inr ⟨⟨_, hv, rfl⟩, ⟨_, hsub hu, rfl⟩⟩

/-- From any bipartite subgraph covering `H` of `G`, one can extract color classes `L, R` forming a
`SimpleGraph.IsBipartiteCover G L R` with `L i ∪ R i = (H i).verts` and
`coverCapacity H = ∑ v, SimpleGraph.bipartiteCoverMemDegree L R v`. -/
theorem exists_bipartiteCover_of_isBipartiteSubgraphCover {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsBipartiteSubgraphCover G H) :
    ∃ L R : ι → Set V, G.IsBipartiteCover L R ∧ (∀ i, L i ∪ R i = (H i).verts) ∧
      coverCapacity H = ∑ v : V, SimpleGraph.bipartiteCoverMemDegree L R v := by
  choose L R hdisj hunion hadj using fun i ↦ exists_color_classes_of_isBipartite (H i) (hH.1 i)
  refine ⟨L, R, ⟨hdisj, fun u v huv ↦ ?_⟩, hunion, ?_⟩
  · obtain ⟨i, hi⟩ := hH.2 huv
    exact ⟨i, hadj i hi⟩
  · rw [coverCapacity_def, ← sum_ncard_union_eq_sum_bipartiteCoverMemDegree]
    exact sum_congr rfl fun i _ ↦ by rw [hunion i]

/-- From any `λ`-fold bipartite covering `H` of `K_V^λ`, one can extract pairwise disjoint color
classes `(L i, R i)` with `L i ∪ R i = (H i).verts`, covering every distinct vertex pair at least
`lam` times, and satisfying `coverCapacity H = ∑ v, SimpleGraph.bipartiteCoverMemDegree L R v`. -/
theorem exists_color_classes_of_isCompleteMultigraphBipartiteCover {V ι : Type*} [Fintype V]
    [Fintype ι] {lam : ℕ} {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    ∃ L R : ι → Set V, (∀ i, Disjoint (L i) (R i)) ∧ (∀ i, L i ∪ R i = (H i).verts) ∧
      (∀ ⦃u v : V⦄, u ≠ v →
        lam ≤ {i : ι | (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)}.ncard) ∧
      coverCapacity H = ∑ v : V, SimpleGraph.bipartiteCoverMemDegree L R v := by
  choose L R hdisj hunion hadj using fun i ↦ exists_color_classes_of_isBipartite (H i) (hH.1 i)
  refine ⟨L, R, hdisj, hunion, fun u v huv ↦ (hH.2 huv).trans ?_, ?_⟩
  · exact Set.ncard_le_ncard (fun i hi ↦ hadj i hi) (Set.toFinite _)
  · rw [coverCapacity_def, ← sum_ncard_union_eq_sum_bipartiteCoverMemDegree]
    exact sum_congr rfl fun i _ ↦ by rw [hunion i]

/-! ### 4. Minimum Capacity `cap(n, λ)` of `K_n^λ` -/

/-- Graph isomorphism transport for subgraphs of `⊤` along a bijection `e : V ≃ W`. -/
def equivTopSubgraph {V W : Type*} (e : V ≃ W) (H : (⊤ : SimpleGraph V).Subgraph) :
    (⊤ : SimpleGraph W).Subgraph where
  verts := e '' H.verts
  Adj u v := H.Adj (e.symm u) (e.symm v)
  adj_sub h := by
    rw [SimpleGraph.top_adj]
    intro heq
    exact h.ne (by simp [heq])
  edge_vert h := ⟨e.symm _, H.edge_vert h, e.apply_symm_apply _⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp]
theorem equivTopSubgraph_verts {V W : Type*} (e : V ≃ W) (H : (⊤ : SimpleGraph V).Subgraph) :
    (equivTopSubgraph e H).verts = e '' H.verts := by
  rfl

@[simp]
theorem equivTopSubgraph_adj {V W : Type*} (e : V ≃ W) (H : (⊤ : SimpleGraph V).Subgraph)
    (u v : W) : (equivTopSubgraph e H).Adj u v ↔ H.Adj (e.symm u) (e.symm v) := by
  rfl

theorem isBipartite_coe_equivTopSubgraph {V W : Type*} (e : V ≃ W)
    (H : (⊤ : SimpleGraph V).Subgraph) (hH : H.coe.IsBipartite) :
    (equivTopSubgraph e H).coe.IsBipartite := by
  obtain ⟨L, R, hdisj, -, hadj⟩ := exists_color_classes_of_isBipartite H hH
  let H' := equivTopSubgraph e H
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := {x : H'.verts | e.symm x.1 ∈ L}) (t := {x : H'.verts | e.symm x.1 ∈ R}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp hdisj hxL hxR
  · intro x y hxy
    exact (hadj hxy).imp id And.symm

theorem IsCompleteMultigraphBipartiteCover.map_equiv {V W ι : Type*} (e : V ≃ W) {lam : ℕ}
    {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    IsCompleteMultigraphBipartiteCover W lam (fun i ↦ equivTopSubgraph e (H i)) := by
  refine ⟨fun i ↦ isBipartite_coe_equivTopSubgraph e (H i) (hH.1 i), fun u v huv ↦ ?_⟩
  have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
  simpa using hH.2 huv'

theorem coverCapacity_equivTopSubgraph {V W ι : Type*} [Fintype ι]
    (e : V ≃ W) (H : ι → (⊤ : SimpleGraph V).Subgraph) :
    coverCapacity (fun i ↦ equivTopSubgraph e (H i)) = coverCapacity H := by
  simp only [coverCapacity_def, equivTopSubgraph_verts]
  refine sum_congr rfl fun i _ ↦ Set.ncard_image_of_injective _ e.injective

private theorem exists_completeMultigraphBipartiteCover_fin (n lam : ℕ) :
    ∃ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
      IsCompleteMultigraphBipartiteCover (Fin n) lam H := by
  let H₀ : Fin lam × Fin n → (⊤ : SimpleGraph (Fin n)).Subgraph := fun p ↦
    completeBipartiteSubgraph {p.2} ({p.2}ᶜ) disjoint_compl_right
  have hcov : IsCompleteMultigraphBipartiteCover (Fin n) lam H₀ := by
    refine ⟨fun p ↦ isBipartite_coe_completeBipartiteSubgraph _ _ _, fun u v huv ↦ ?_⟩
    let emb : Fin lam → Fin lam × Fin n := fun t ↦ (t, u)
    have hinj : Function.Injective emb := fun _ _ h ↦ congrArg Prod.fst h
    have hsub : Set.range emb ⊆ {p : Fin lam × Fin n | (H₀ p).Adj u v} := by
      rintro _ ⟨t, rfl⟩
      simp [H₀, emb, huv.symm]
    calc
      lam = (Set.range emb).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ {p : Fin lam × Fin n | (H₀ p).Adj u v}.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  exact ⟨lam * n, H₀ ∘ finProdFinEquiv.symm, hcov.comp_equiv finProdFinEquiv.symm⟩

/-- The **minimum capacity** `cap(n, λ)` of a `λ`-fold bipartite covering of the complete
multigraph `K_n^λ` on `n` vertices. -/
noncomputable def minCoverCapacity (n lam : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
    IsCompleteMultigraphBipartiteCover (Fin n) lam H ∧ coverCapacity H = c}

lemma minCoverCapacity_def (n lam : ℕ) :
    minCoverCapacity n lam =
      sInf {c : ℕ | ∃ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
        IsCompleteMultigraphBipartiteCover (Fin n) lam H ∧ coverCapacity H = c} := by
  rfl

/-- There always exists a `λ`-fold bipartite covering of `K_n^λ` attaining
`minCoverCapacity n lam`. -/
theorem exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity (n lam : ℕ) :
    ∃ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
      IsCompleteMultigraphBipartiteCover (Fin n) lam H ∧
        coverCapacity H = minCoverCapacity n lam := by
  obtain ⟨m₀, H₀, h₀⟩ := exists_completeMultigraphBipartiteCover_fin n lam
  have hne : {c : ℕ | ∃ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
      IsCompleteMultigraphBipartiteCover (Fin n) lam H ∧ coverCapacity H = c}.Nonempty :=
    ⟨coverCapacity H₀, m₀, H₀, h₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any `λ`-fold bipartite covering of `K_V^λ` on a finite set `V` of cardinality `n` has capacity
at least `minCoverCapacity n lam`. -/
theorem minCoverCapacity_le_coverCapacity {V ι : Type*} [Fintype V] [Fintype ι] {n lam : ℕ}
    (hn : Fintype.card V = n) {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    minCoverCapacity n lam ≤ coverCapacity H := by
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H' : Fin (Fintype.card ι) → (⊤ : SimpleGraph (Fin n)).Subgraph :=
    (fun i ↦ equivTopSubgraph eV (H i)) ∘ eι
  have hH' : IsCompleteMultigraphBipartiteCover (Fin n) lam H' :=
    (hH.map_equiv eV).comp_equiv eι
  have hcap : coverCapacity H' = coverCapacity H := by
    rw [coverCapacity_comp_equiv eι (fun i ↦ equivTopSubgraph eV (H i)),
      coverCapacity_equivTopSubgraph eV H]
  exact Nat.sInf_le ⟨Fintype.card ι, H', hH', hcap⟩

/-- Universal lower-bound characterization of `minCoverCapacity n lam`. -/
theorem le_minCoverCapacity_iff {n lam b : ℕ} :
    b ≤ minCoverCapacity n lam ↔
      ∀ (m : ℕ) (H : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph),
        IsCompleteMultigraphBipartiteCover (Fin n) lam H → b ≤ coverCapacity H := by
  constructor
  · intro hb m H hH
    exact hb.trans (minCoverCapacity_le_coverCapacity (Fintype.card_fin n) hH)
  · intro hall
    obtain ⟨m, H, hH, hcap⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n lam
    exact hcap ▸ hall m H hH

@[simp]
theorem minCoverCapacity_zero_left (lam : ℕ) : minCoverCapacity 0 lam = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hcov : IsCompleteMultigraphBipartiteCover (Fin 0) lam Fin.elim0 :=
    ⟨fun i ↦ Fin.elim0 i, fun u ↦ Fin.elim0 u⟩
  exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin 0) hcov).trans_eq (by simp)

@[simp]
theorem minCoverCapacity_one_left (lam : ℕ) : minCoverCapacity 1 lam = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hcov : IsCompleteMultigraphBipartiteCover (Fin 1) lam Fin.elim0 :=
    ⟨fun i ↦ Fin.elim0 i, fun u v huv ↦ False.elim (huv (Subsingleton.elim u v))⟩
  exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin 1) hcov).trans_eq (by simp)

@[simp]
theorem minCoverCapacity_zero_right (n : ℕ) : minCoverCapacity n 0 = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hcov : IsCompleteMultigraphBipartiteCover (Fin n) 0 Fin.elim0 :=
    ⟨fun i ↦ Fin.elim0 i, fun _ _ _ ↦ Nat.zero_le _⟩
  exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin n) hcov).trans_eq (by simp)

/-- Monotonicity of `minCoverCapacity n lam` in `lam`. -/
theorem minCoverCapacity_mono_right (n : ℕ) {lam₁ lam₂ : ℕ} (hle : lam₁ ≤ lam₂) :
    minCoverCapacity n lam₁ ≤ minCoverCapacity n lam₂ := by
  obtain ⟨m, H, hH, hcap⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n lam₂
  exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin n) (hH.mono_lam hle)).trans_eq hcap

/-- Subadditivity of `minCoverCapacity` in the multiplicity `lam`:
`cap(n, lam₁ + lam₂) ≤ cap(n, lam₁) + cap(n, lam₂)`. -/
theorem minCoverCapacity_add_le (n lam₁ lam₂ : ℕ) :
    minCoverCapacity n (lam₁ + lam₂) ≤ minCoverCapacity n lam₁ + minCoverCapacity n lam₂ := by
  obtain ⟨m₁, H₁, h₁, hcap₁⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n lam₁
  obtain ⟨m₂, H₂, h₂, hcap₂⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n lam₂
  calc
    minCoverCapacity n (lam₁ + lam₂) ≤ coverCapacity (Sum.elim H₁ H₂) :=
      minCoverCapacity_le_coverCapacity (Fintype.card_fin n) (h₁.sumElim h₂)
    _ = minCoverCapacity n lam₁ + minCoverCapacity n lam₂ := by
      rw [coverCapacity_sumElim, hcap₁, hcap₂]

/-! ### 5. Minimum Length `k(n, λ)` of a Binary Error-Correcting Code -/

private theorem exists_binaryCode_fin (n lam : ℕ) :
    ∃ (k : ℕ) (C : Set (Fin k → ZMod 2)),
      n ≤ Nat.card C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y := by
  classical
  let k := n * (lam + 1)
  let e : Fin k ≃ Fin n × Fin (lam + 1) := finProdFinEquiv.symm
  let cw : Fin n → (Fin k → ZMod 2) := fun a j ↦ if (e j).1 = a then 1 else 0
  have hinj : Function.Injective cw := by
    intro a b hab
    have hval := congrFun hab (e.symm (a, ⟨0, Nat.succ_pos lam⟩))
    simp only [cw, Equiv.apply_symm_apply, ↓reduceIte] at hval
    simpa using hval
  have hcard : Nat.card (Set.range cw) = n := by
    rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨k, Set.range cw, hcard.ge, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  have hab : a ≠ b := fun h ↦ hne (congrArg cw h)
  let emb : Fin (lam + 1) ↪ Fin k :=
    ⟨fun t ↦ e.symm (a, t), fun t₁ t₂ h ↦ congrArg Prod.snd (e.symm.injective h)⟩
  have hsub : Finset.univ.map emb ⊆ Finset.univ.filter fun j ↦ cw a j ≠ cw b j := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨t, -, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hemb : (e (emb t)).1 = a := by
      change (e (e.symm (a, t))).1 = a
      simp
    have h1 : cw a (emb t) = 1 := by simp [cw, hemb]
    have h2 : cw b (emb t) = 0 := by simp [cw, hemb, hab]
    rw [h1, h2]
    exact one_ne_zero
  calc
    lam ≤ lam + 1 := Nat.le_succ lam
    _ = #(Finset.univ.map emb) := by simp
    _ ≤ #(Finset.univ.filter fun j ↦ cw a j ≠ cw b j) := Finset.card_le_card hsub
    _ = hammingDist (cw a) (cw b) := rfl

/-- The **minimum length** `k(n, λ)` of a binary error-correcting code with at least `n` codewords
and pairwise Hamming distance at least `lam` between distinct codewords. -/
noncomputable def minBinaryCodeLength (n lam : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Set (Fin k → ZMod 2),
    n ≤ Nat.card C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y}

lemma minBinaryCodeLength_def (n lam : ℕ) :
    minBinaryCodeLength n lam =
      sInf {k : ℕ | ∃ C : Set (Fin k → ZMod 2),
        n ≤ Nat.card C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y} := by
  rfl

/-- There always exists a binary code of length `minBinaryCodeLength n lam` with at least `n`
codewords and pairwise Hamming distance at least `lam`. -/
theorem exists_binaryCode_eq_minBinaryCodeLength (n lam : ℕ) :
    ∃ C : Set (Fin (minBinaryCodeLength n lam) → ZMod 2),
      n ≤ Nat.card C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y := by
  obtain ⟨k₀, C₀, hcard₀, hdist₀⟩ := exists_binaryCode_fin n lam
  have hne : {k : ℕ | ∃ C : Set (Fin k → ZMod 2),
      n ≤ Nat.card C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y}.Nonempty :=
    ⟨k₀, C₀, hcard₀, hdist₀⟩
  exact Nat.sInf_mem hne

/-- Any binary code on a finite coordinate set `ι` with `n ≤ Nat.card C` and pairwise Hamming
distance at least `lam` witnesses `minBinaryCodeLength n lam ≤ Fintype.card ι`. -/
theorem minBinaryCodeLength_le_of_code {ι : Type*} [Fintype ι] {n lam : ℕ}
    {C : Set (ι → ZMod 2)} (hcard : n ≤ Nat.card C)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y) :
    minBinaryCodeLength n lam ≤ Fintype.card ι := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : (ι → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e.symm
  refine Nat.sInf_le ⟨f '' C, ?_, ?_⟩
  · rwa [Nat.card_image_of_injective f.injective]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
    have hd : hammingDist (f x) (f y) = hammingDist x y := by
      simp only [hammingDist]
      refine Finset.card_bij (fun j _ ↦ e j)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f,
          Equiv.piCongrLeft'_apply, Equiv.symm_symm] at hj ⊢
        exact hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f,
          Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hi ⊢
        exact hi
    exact hd ▸ hdist x hx y hy hxy

/-- Bridge to `Set.hammingMinDist`: for `2 ≤ n`, any code `C ⊆ ι → ZMod 2` with `n ≤ Nat.card C`
and `lam ≤ C.hammingMinDist` yields `minBinaryCodeLength n lam ≤ Fintype.card ι`. -/
theorem minBinaryCodeLength_le_of_hammingMinDist {ι : Type*} [Fintype ι] {n lam : ℕ}
    (hn : 2 ≤ n) {C : Set (ι → ZMod 2)} (hcard : n ≤ Nat.card C)
    (hd : lam ≤ C.hammingMinDist) : minBinaryCodeLength n lam ≤ Fintype.card ι := by
  have hnt : C.Nontrivial := by
    have h2 : 1 < C.ncard := by
      rw [← Nat.card_coe_set_eq]
      omega
    exact Set.one_lt_ncard_iff_nontrivial.mp h2
  exact minBinaryCodeLength_le_of_code hcard ((Set.le_hammingMinDist_iff hnt).mp hd)

/-! ### 6. Local Independence Number `α_v` and Base-2 Binary Entropy Bridge -/

/-- For a simple graph `G : SimpleGraph V` and a vertex `v : V`, `localIndepNum G v` is the
maximum cardinality `α_v` of a finite independent set of `G` containing `v`. -/
noncomputable def localIndepNum {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, v ∈ S ∧ G.IsIndepSet (S : Set V) ∧ #S = k}

lemma localIndepNum_def {V : Type*} (G : SimpleGraph V) (v : V) :
    localIndepNum G v =
      sSup {k : ℕ | ∃ S : Finset V, v ∈ S ∧ G.IsIndepSet (S : Set V) ∧ #S = k} := by
  rfl

private theorem bddAbove_localIndepNum_set {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    BddAbove {k : ℕ | ∃ S : Finset V, v ∈ S ∧ G.IsIndepSet (S : Set V) ∧ #S = k} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨S, -, -, rfl⟩; exact S.card_le_univ⟩

private theorem nonempty_localIndepNum_set {V : Type*} (G : SimpleGraph V) (v : V) :
    {k : ℕ | ∃ S : Finset V, v ∈ S ∧ G.IsIndepSet (S : Set V) ∧ #S = k}.Nonempty := by
  classical
  exact ⟨1, {v}, Finset.mem_singleton_self v, by simp [SimpleGraph.IsIndepSet],
    Finset.card_singleton v⟩

/-- Any independent set `S` of `G` containing `v` has `#S ≤ localIndepNum G v`. -/
theorem card_le_localIndepNum_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    {S : Finset V} (hv : v ∈ S) (hS : G.IsIndepSet (S : Set V)) :
    #S ≤ localIndepNum G v :=
  le_csSup (bddAbove_localIndepNum_set G v) ⟨S, hv, hS, rfl⟩

/-- Every vertex belongs to `{v}`, so `1 ≤ localIndepNum G v`. -/
theorem one_le_localIndepNum {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    1 ≤ localIndepNum G v := by
  classical
  simpa using card_le_localIndepNum_of_isIndepSet (G := G) (Finset.mem_singleton_self v)
    (by simp [SimpleGraph.IsIndepSet])

theorem localIndepNum_pos {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    0 < localIndepNum G v :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_localIndepNum G v)

/-- There exists an independent set `S` of `G` containing `v` of cardinality `localIndepNum G v`. -/
theorem exists_isIndepSet_card_eq_localIndepNum {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) : ∃ S : Finset V, v ∈ S ∧ G.IsIndepSet (S : Set V) ∧ #S = localIndepNum G v :=
  Nat.sSup_mem (nonempty_localIndepNum_set G v) (bddAbove_localIndepNum_set G v)

/-- For every vertex `v`, `localIndepNum G v ≤ |V| - d_G(v)` since no neighbor of `v` can belong
to an independent set containing `v`. -/
theorem localIndepNum_le_card_sub_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    localIndepNum G v ≤ Fintype.card V - G.degree v := by
  classical
  obtain ⟨S, hvS, hS, hcard⟩ := exists_isIndepSet_card_eq_localIndepNum G v
  rw [← hcard, ← G.card_neighborFinset_eq_degree v]
  have hdisj : Disjoint S (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwS hwN
    rw [SimpleGraph.mem_neighborFinset] at hwN
    exact hS hvS hwS hwN.ne hwN
  have hle : #(S ∪ G.neighborFinset v) ≤ Fintype.card V := (S ∪ G.neighborFinset v).card_le_univ
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- On the complete graph `⊤`, `localIndepNum ⊤ v = 1` for every vertex `v`. -/
@[simp]
theorem localIndepNum_top {V : Type*} [Finite V] (v : V) :
    localIndepNum (⊤ : SimpleGraph V) v = 1 := by
  classical
  apply le_antisymm
  · obtain ⟨S, hvS, hS, hcard⟩ := exists_isIndepSet_card_eq_localIndepNum (⊤ : SimpleGraph V) v
    rw [← hcard]
    have hsub : S ⊆ {v} := fun w hwS ↦ by
      rw [Finset.mem_singleton]
      by_contra hwv
      exact hS hvS hwS (Ne.symm hwv) (Ne.symm hwv)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
  · exact one_le_localIndepNum (⊤ : SimpleGraph V) v

/-- Explicit base-`2` expansion of `Real.qaryEntropyBase 2 x` matching the binary entropy formula
`H(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
theorem qaryEntropyBase_two_eq (x : ℝ) :
    Real.qaryEntropyBase 2 x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [Real.qaryEntropyBase_eq_logb]
  norm_num

end Papers.arxiv_2307_16784
