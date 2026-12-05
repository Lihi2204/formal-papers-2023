module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Extremal Graph Families and Spectral Extremality for Even-Size Non-Bipartite Triangle-Free Graphs

This module defines the non-isolated vertex support, spectral extremality predicates, and the three
extremal graph families $L_m, Y_m, T_m$ used to resolve the even-size spectral extremal problem for
non-bipartite triangle-free graphs (`arXiv:2304.00716v2`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2304_00716.nonIsolatedSet`, `Papers.arxiv_2304_00716.nonIsolatedInduce`:
  support of positive-degree vertices and induced non-isolated subgraph.
* `Papers.arxiv_2304_00716.IsTriangleFreeNonBipartiteOfSize`,
  `Papers.arxiv_2304_00716.IsSpectralExtremal`: domain predicate and spectral extremality over
  triangle-free non-bipartite graphs of size `m`.
* `Papers.arxiv_2304_00716.graphLm`, `Papers.arxiv_2304_00716.graphYm`,
  `Papers.arxiv_2304_00716.graphTm`: the three spectral extremal graph families $L_m, Y_m, T_m$
  for even `m`.

## Source correspondence

* Footnote 2 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 1.1, lines 239–241):
  `nonIsolatedSet`, `nonIsolatedInduce`, `adjSpectralRadius_nonIsolatedInduce`,
  `isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff`.
* Question 1.5 and Theorem 1.7 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 1.3,
  lines 403–457): `IsTriangleFreeNonBipartiteOfSize`, `IsSpectralExtremal`.
* Definition 1.6 and Figure 2 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 1.3,
  lines 418–441): `graphLm`, `graphYm`, `graphTm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix

/-! ### Non-isolated vertex support and spectral extremality -/

/-- The set of non-isolated vertices of a finite simple graph `G`, consisting of all vertices of
positive degree. -/
def nonIsolatedSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v : V | 0 < G.degree v}

theorem nonIsolatedSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    nonIsolatedSet G = {v : V | 0 < G.degree v} := by
  rfl

@[simp]
theorem mem_nonIsolatedSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : v ∈ nonIsolatedSet G ↔ 0 < G.degree v := by
  rfl

/-- Decidability of membership in `nonIsolatedSet G`. -/
instance instDecidablePredMemNonIsolatedSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (· ∈ nonIsolatedSet G) :=
  fun v ↦ decidable_of_iff (0 < G.degree v) (mem_nonIsolatedSet G v).symm

/-- Any endpoint of an edge in `G` belongs to `nonIsolatedSet G`. -/
theorem mem_nonIsolatedSet_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : u ∈ nonIsolatedSet G := by
  classical
  rw [mem_nonIsolatedSet, ← G.card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- The subgraph induced on the non-isolated vertices of `G`. -/
abbrev nonIsolatedInduce {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (nonIsolatedSet G) :=
  G.induce (nonIsolatedSet G)

private lemma cliqueFree_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {n : ℕ} (h : H.CliqueFree n) : G.CliqueFree n := by
  classical
  intro s hs
  apply h (s.map f.toEmbedding)
  refine ⟨?_, by simp [hs.2]⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_map] at ha hb
  obtain ⟨a0, ha0, rfl⟩ := ha
  obtain ⟨b0, hb0, rfl⟩ := hb
  exact f.map_rel_iff.mpr (hs.1 ha0 hb0 fun hEq ↦ hab (congrArg f hEq))

/-- For `2 ≤ n`, `nonIsolatedInduce G` is `n`-clique-free if and only if `G` is `n`-clique-free. -/
theorem cliqueFree_nonIsolatedInduce_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) :
    (nonIsolatedInduce G).CliqueFree n ↔ G.CliqueFree n := by
  classical
  constructor
  · intro h s hs
    have hmem : ∀ v ∈ s, v ∈ nonIsolatedSet G := by
      intro v hv
      have hcard : 1 < s.card := by rw [hs.2]; omega
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hcard v
      exact mem_nonIsolatedSet_of_adj (hs.1 hv hw hwv.symm)
    let s' : Finset (nonIsolatedSet G) := s.attach.map
      ⟨fun (x : {y // y ∈ s}) ↦ ⟨x.1, hmem x.1 x.2⟩,
        fun (a : {y // y ∈ s}) (b : {y // y ∈ s}) hab ↦
          Subtype.ext (congrArg (Subtype.val : nonIsolatedSet G → V) hab)⟩
    apply h s'
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [s', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at ha hb
      obtain ⟨⟨a0, ha0⟩, rfl⟩ := ha
      obtain ⟨⟨b0, hb0⟩, rfl⟩ := hb
      exact hs.1 ha0 hb0 fun hEq ↦ hab (Subtype.ext hEq)
    · simp [s', hs.2]
  · exact cliqueFree_of_embedding (SimpleGraph.Embedding.induce (nonIsolatedSet G))

/-- `nonIsolatedInduce G` is bipartite if and only if `G` is bipartite. -/
theorem isBipartite_nonIsolatedInduce_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (nonIsolatedInduce G).IsBipartite ↔ G.IsBipartite := by
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ if hv : v ∈ nonIsolatedSet G then c ⟨v, hv⟩ else 0) ?_⟩
    intro u v huv
    have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet_of_adj huv
    have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet_of_adj huv.symm
    simp only [hu, hv, ↓reduceDIte]
    exact c.valid huv
  · rintro ⟨c⟩
    exact ⟨c.comp (SimpleGraph.Embedding.induce (nonIsolatedSet G)).toHom⟩

private lemma sum_nonIsolatedSet_eq {V α : Type*} [Fintype V] [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → α)
    (hf : ∀ v, v ∉ nonIsolatedSet G → f v = 0) :
    (∑ u : nonIsolatedSet G, f u.1) = ∑ v : V, f v := by
  classical
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ nonIsolatedSet G)))]
  · symm
    refine Finset.sum_bij (fun (u : nonIsolatedSet G) _ ↦ u.1)
      (fun (u : nonIsolatedSet G) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun (a : nonIsolatedSet G) _ (b : nonIsolatedSet G) _ h ↦ Subtype.ext h)
      ?_ (fun _ _ ↦ rfl)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
  · intro v _ hv
    rw [Finset.mem_filter] at hv
    exact hf v fun h ↦ hv ⟨Finset.mem_univ _, h⟩

/-- Removing isolated vertices preserves the number of edges of `G`. -/
theorem card_edgeFinset_nonIsolatedInduce {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (nonIsolatedInduce G).edgeFinset.card = G.edgeFinset.card := by
  classical
  have hdeg : ∀ u : nonIsolatedSet G, (nonIsolatedInduce G).degree u = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : nonIsolatedSet G) _ ↦ w.1) ?_
      (fun (a : nonIsolatedSet G) _ (b : nonIsolatedSet G) _ hab ↦ Subtype.ext hab) ?_
    · intro w hw
      exact (G.mem_neighborFinset u.1 w.1).mpr
        (((nonIsolatedInduce G).mem_neighborFinset u w).mp hw)
    · intro v hv
      have hadj : G.Adj u.1 v := (G.mem_neighborFinset u.1 v).mp hv
      exact ⟨⟨v, mem_nonIsolatedSet_of_adj hadj.symm⟩,
        ((nonIsolatedInduce G).mem_neighborFinset u _).mpr hadj, rfl⟩
  have hsum : (∑ u : nonIsolatedSet G, (nonIsolatedInduce G).degree u) = ∑ v : V, G.degree v := by
    simp_rw [hdeg]
    exact sum_nonIsolatedSet_eq G (fun v ↦ G.degree v) fun v hv ↦ by
      simp only [mem_nonIsolatedSet, not_lt, Nat.le_zero] at hv
      exact hv
  have h1 := (nonIsolatedInduce G).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  omega

/-- Removing isolated vertices preserves the adjacency spectral radius of `G`. -/
theorem adjSpectralRadius_nonIsolatedInduce {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (nonIsolatedInduce G).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  apply le_antisymm
  · by_cases hne : Nonempty (nonIsolatedSet G)
    · obtain ⟨w, _, hw1, hweig⟩ :=
        (nonIsolatedInduce G).exists_unit_nonneg_eigenvector_adjSpectralRadius
      let c : V → ℝ := fun v ↦ if hv : v ∈ nonIsolatedSet G then w ⟨v, hv⟩ else 0
      have hc_out : ∀ v, v ∉ nonIsolatedSet G → c v = 0 := by
        intro v hv; dsimp only [c]; split_ifs; rfl
      have hc_in : ∀ u : nonIsolatedSet G, c u.1 = w u := by
        intro u; have hu := u.2; dsimp only [c]; split_ifs; rfl
      have hcc : c ⬝ᵥ c = 1 := by
        rw [← hw1, dotProduct, dotProduct,
          ← sum_nonIsolatedSet_eq G (fun v ↦ c v * c v) (fun v hv ↦ by simp [hc_out v hv])]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [hc_in u]
      have hc0 : c ≠ 0 := by intro hc; rw [hc, zero_dotProduct] at hcc; norm_num at hcc
      apply G.le_adjSpectralRadius_of_dotProduct_mulVec hc0
      rw [hcc, mul_one]
      have hquad : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = w ⬝ᵥ ((nonIsolatedInduce G).adjMatrix ℝ *ᵥ w) := by
        rw [dotProduct, dotProduct,
          ← sum_nonIsolatedSet_eq G (fun v ↦ c v * (G.adjMatrix ℝ *ᵥ c) v)
            (fun v hv ↦ by simp [hc_out v hv])]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmul : (G.adjMatrix ℝ *ᵥ c) u.1 = ((nonIsolatedInduce G).adjMatrix ℝ *ᵥ w) u := by
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
            ← sum_nonIsolatedSet_eq G (fun v ↦ G.adjMatrix ℝ u.1 v * c v)
              (fun v hv ↦ by simp [hc_out v hv])]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [hc_in x, SimpleGraph.adjMatrix_apply]
        rw [hc_in u, hmul]
      rw [hquad, hweig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    · rw [not_nonempty_iff] at hne
      rw [(nonIsolatedInduce G).adjSpectralRadius_isEmpty]
      exact G.adjSpectralRadius_nonneg
  · by_cases hpos : 0 < G.adjSpectralRadius
    · have hneV : Nonempty V := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        rw [G.adjSpectralRadius_isEmpty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨v, _, hv1, hveig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hv_zero : ∀ x : V, x ∉ nonIsolatedSet G → v x = 0 := by
        intro x hx
        have hadj0 : ∀ y : V, ¬ G.Adj x y := fun y hxy ↦
          absurd (mem_nonIsolatedSet_of_adj hxy) hx
        have heigx := congrFun hveig x
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, hadj0, ↓reduceIte,
          zero_mul, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul] at heigx
        exact (mul_eq_zero.mp heigx.symm).resolve_left hpos.ne'
      let w : nonIsolatedSet G → ℝ := fun u ↦ v u.1
      have hww : w ⬝ᵥ w = 1 := by
        rw [← hv1, dotProduct, dotProduct]
        exact sum_nonIsolatedSet_eq G (fun x ↦ v x * v x) fun x hx ↦ by simp [hv_zero x hx]
      have hw0 : w ≠ 0 := by intro hw; rw [hw, zero_dotProduct] at hww; norm_num at hww
      apply (nonIsolatedInduce G).le_adjSpectralRadius_of_dotProduct_mulVec hw0
      rw [hww, mul_one]
      have hquad : w ⬝ᵥ ((nonIsolatedInduce G).adjMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
        rw [dotProduct, dotProduct,
          ← sum_nonIsolatedSet_eq G (fun x ↦ v x * (G.adjMatrix ℝ *ᵥ v) x)
            (fun x hx ↦ by simp [hv_zero x hx])]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmul : ((nonIsolatedInduce G).adjMatrix ℝ *ᵥ w) u = (G.adjMatrix ℝ *ᵥ v) u.1 := by
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
            ← sum_nonIsolatedSet_eq G (fun x ↦ G.adjMatrix ℝ u.1 x * v x)
              (fun x hx ↦ by simp [hv_zero x hx])]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [w, SimpleGraph.adjMatrix_apply]
        simp [w, hmul]
      rw [hquad, hveig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    · push Not at hpos
      exact hpos.trans (nonIsolatedInduce G).adjSpectralRadius_nonneg

/-- Predicate stating that a finite simple graph `G` is triangle-free, non-bipartite, and has
exactly `m` edges. -/
def IsTriangleFreeNonBipartiteOfSize {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 3 ∧ ¬ G.IsBipartite ∧ G.edgeFinset.card = m

theorem isTriangleFreeNonBipartiteOfSize_def {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsTriangleFreeNonBipartiteOfSize m G =
      (G.CliqueFree 3 ∧ ¬ G.IsBipartite ∧ G.edgeFinset.card = m) := by
  rfl

@[simp]
theorem isTriangleFreeNonBipartiteOfSize_iff {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsTriangleFreeNonBipartiteOfSize m G ↔
      G.CliqueFree 3 ∧ ¬ G.IsBipartite ∧ G.edgeFinset.card = m := by
  rfl

/-- Graph isomorphism preserves `IsTriangleFreeNonBipartiteOfSize m`. -/
theorem isTriangleFreeNonBipartiteOfSize_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (m : ℕ) :
    IsTriangleFreeNonBipartiteOfSize m G ↔ IsTriangleFreeNonBipartiteOfSize m H := by
  simp only [isTriangleFreeNonBipartiteOfSize_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨cliqueFree_of_embedding e.symm.toEmbedding, cliqueFree_of_embedding e.toEmbedding⟩
  · exact not_congr ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩
  · rw [e.card_edgeFinset_eq]

/-- Removing isolated vertices preserves `IsTriangleFreeNonBipartiteOfSize m`. -/
theorem isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    IsTriangleFreeNonBipartiteOfSize m (nonIsolatedInduce G) ↔
      IsTriangleFreeNonBipartiteOfSize m G := by
  simp [cliqueFree_nonIsolatedInduce_iff G (by omega : 2 ≤ 3), isBipartite_nonIsolatedInduce_iff,
    card_edgeFinset_nonIsolatedInduce]

/-- Predicate stating that `G` is a triangle-free non-bipartite graph with `m` edges attaining the
maximum adjacency spectral radius among all such graphs. -/
def IsSpectralExtremal {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsTriangleFreeNonBipartiteOfSize m G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsTriangleFreeNonBipartiteOfSize m H → H.adjSpectralRadius ≤ G.adjSpectralRadius

theorem isSpectralExtremal_def {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsSpectralExtremal m G =
      (IsTriangleFreeNonBipartiteOfSize m G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsTriangleFreeNonBipartiteOfSize m H → H.adjSpectralRadius ≤ G.adjSpectralRadius) := by
  rfl

@[simp]
theorem isSpectralExtremal_iff {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsSpectralExtremal m G ↔
      IsTriangleFreeNonBipartiteOfSize m G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsTriangleFreeNonBipartiteOfSize m H → H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  rfl

/-- Universe-polymorphic spectral extremality bound: if `G` is spectrally extremal for size `m`,
then any finite triangle-free non-bipartite graph `H` of size `m` on an arbitrary vertex type `W`
satisfies `H.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem IsSpectralExtremal.adjSpectralRadius_le {V W : Type*} [Fintype V] [Fintype W] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSpectralExtremal m G)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : IsTriangleFreeNonBipartiteOfSize m H) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  let iso : H ≃g H' := {
    toEquiv := e
    map_rel_iff' := by intro a b; simp [H']
  }
  have hH' : IsTriangleFreeNonBipartiteOfSize m H' :=
    (isTriangleFreeNonBipartiteOfSize_iff_of_iso iso m).mp hH
  rw [iso.adjSpectralRadius_eq]
  exact hG.2 (Fintype.card W) H' hH'

/-- Graph isomorphism preserves `IsSpectralExtremal m`. -/
theorem isSpectralExtremal_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (m : ℕ) :
    IsSpectralExtremal m G ↔ IsSpectralExtremal m H := by
  simp only [isSpectralExtremal_iff, isTriangleFreeNonBipartiteOfSize_iff_of_iso e m,
    e.adjSpectralRadius_eq]

/-- Removing isolated vertices preserves `IsSpectralExtremal m`. -/
theorem isSpectralExtremal_nonIsolatedInduce_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    IsSpectralExtremal m (nonIsolatedInduce G) ↔ IsSpectralExtremal m G := by
  simp only [isSpectralExtremal_iff, isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff,
    adjSpectralRadius_nonIsolatedInduce]

/-! ### Extremal graph families $L_m$, $Y_m$, and $T_m$ -/

/-- Vertex type of the extremal graph $L_m$, obtained from $SK_{2, (m - 2) / 2}$ by adding one
pendant vertex `Unit`. -/
abbrev LmVert (m : ℕ) : Type :=
  SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2) ⊕ Unit

/-- The extremal graph $L_m$ for even `m`, obtained from the subdivided complete bipartite graph
$SK_{2, (m - 2) / 2}$ by hanging a pendant edge on the vertex `Sum.inl 0` (which has maximum
degree `(m - 2) / 2` for every even `m ≥ 6`). -/
def graphLm (m : ℕ) : SimpleGraph (LmVert m) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).Adj x y
    | .inl (.inl i), .inr () => i.1 = 0
    | .inr (), .inl (.inl i) => i.1 = 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with (i | j | ⟨⟩) | ⟨⟩ <;> rcases v with (i' | j' | ⟨⟩) | ⟨⟩ <;>
      first | exact h.symm | exact h
  loopless.irrefl u h := by
    rcases u with x | ⟨⟩
    · exact (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).loopless.irrefl x h
    · exact h

/-- Definitional unfolding of adjacency in `graphLm`. -/
theorem graphLm_adj_def (m : ℕ) :
    (graphLm m).Adj = fun u v ↦
      match u, v with
      | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).Adj x y
      | .inl (.inl i), .inr () => i.1 = 0
      | .inr (), .inl (.inl i) => i.1 = 0
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphLm m`. -/
instance instDecidableRelGraphLmAdj (m : ℕ) : DecidableRel (graphLm m).Adj
  | .inl x, .inl y =>
      decidable_of_iff
        ((SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).Adj x y) (by rfl)
  | .inl (.inl i), .inr () => decidable_of_iff (i.1 = 0) (by rfl)
  | .inr (), .inl (.inl i) => decidable_of_iff (i.1 = 0) (by rfl)
  | .inl (.inr _), .inr () => isFalse (by simp [graphLm])
  | .inr (), .inl (.inr _) => isFalse (by simp [graphLm])
  | .inr (), .inr () => isFalse (by simp [graphLm])

@[simp]
theorem graphLm_adj_inl_inl (m : ℕ) (x y : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2)) :
    (graphLm m).Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).Adj x y := by
  rfl

@[simp]
theorem graphLm_adj_inl_inr (m : ℕ) (x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2))
    (u : Unit) : (graphLm m).Adj (.inl x) (.inr u) ↔ x = .inl 0 := by
  rcases u with ⟨⟩
  rcases x with i | j | ⟨⟩
  · simp only [graphLm, Sum.inl.injEq]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
  · simp [graphLm]
  · simp [graphLm]

@[simp]
theorem graphLm_adj_inr_inl (m : ℕ) (u : Unit)
    (x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2)) :
    (graphLm m).Adj (.inr u) (.inl x) ↔ x = .inl 0 := by
  rw [SimpleGraph.adj_comm, graphLm_adj_inl_inr]

theorem graphLm_adj_inr_inr (m : ℕ) (u v : Unit) : ¬ (graphLm m).Adj (.inr u) (.inr v) := by
  simp [graphLm]

/-- Helper adjacency predicate on `Fin 4` encoding the 4-vertex path `0 ~ 3 ~ 2 ~ 1` obtained by
deleting a single vertex from $C_5$. -/
private def pathFourC5Adj (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
  (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
  (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- Vertex type of the extremal graph $Y_m$, obtained from $C_5$ by blowing up one vertex into an
independent set `Fin ((m - 3) / 3)` and joining a new vertex `Unit` to that independent set. -/
abbrev YmVert (m : ℕ) : Type :=
  Fin 4 ⊕ Fin ((m - 3) / 3) ⊕ Unit

/-- The extremal graph $Y_m$ (for `m = 3 * t` with `t ≥ 2`), obtained from $C_5$ by blowing up a
vertex to an independent set $I_{(m - 3) / 3}$, adding a new vertex, and joining the new vertex to
all vertices of $I_{(m - 3) / 3}$. -/
def graphYm (m : ℕ) : SimpleGraph (YmVert m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => pathFourC5Adj a b
    | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
    | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl _), .inr (.inr ()) => True
    | .inr (.inr ()), .inr (.inl _) => True
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathFourC5Adj]
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless.irrefl u h := by
    rcases u with a | j | ⟨⟩
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd h (by decide)
    · exact h
    · exact h

/-- Definitional unfolding of adjacency in `graphYm`. -/
theorem graphYm_adj_def (m : ℕ) :
    (graphYm m).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl _), .inr (.inr ()) => True
      | .inr (.inr ()), .inr (.inl _) => True
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphYm m`. -/
instance instDecidableRelGraphYmAdj (m : ℕ) : DecidableRel (graphYm m).Adj
  | .inl a, .inl b =>
      decidable_of_iff
        ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (by rfl)
  | .inl a, .inr (.inl _) => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inl a => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inr (.inr ()) => isTrue (by simp [graphYm])
  | .inr (.inr ()), .inr (.inl _) => isTrue (by simp [graphYm])
  | .inl _, .inr (.inr ()) => isFalse (by simp [graphYm])
  | .inr (.inr ()), .inl _ => isFalse (by simp [graphYm])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [graphYm])
  | .inr (.inr ()), .inr (.inr ()) => isFalse (by simp [graphYm])

@[simp]
theorem graphYm_adj (m : ℕ) (u v : YmVert m) :
    (graphYm m).Adj u v ↔
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl _), .inr (.inr ()) => True
      | .inr (.inr ()), .inr (.inl _) => True
      | _, _ => False := by
  rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩ <;> rfl

/-- Vertex type of the extremal graph $T_m$, obtained from $C_5$ by blowing up two adjacent
vertices into independent sets `Fin ((m - 4) / 3)` and `Fin 2`. -/
abbrev TmVert (m : ℕ) : Type :=
  Fin 3 ⊕ Fin ((m - 4) / 3) ⊕ Fin 2

/-- The extremal graph $T_m$ (for `m = 3 * t + 1` with `t ≥ 2`), obtained from $C_5$ by blowing up
two adjacent vertices to independent sets $I_{(m - 4) / 3}$ and $I_2$ forming a complete bipartite
subgraph. -/
def graphTm (m : ℕ) : SimpleGraph (TmVert m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    | .inl a, .inr (.inl _) => a = 0
    | .inr (.inl _), .inl a => a = 0
    | .inl a, .inr (.inr _) => a = 2
    | .inr (.inr _), .inl a => a = 2
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | i | j <;> rcases v with b | i' | j'
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless.irrefl u h := by
    rcases u with a | i | j
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
    · exact h
    · exact h

/-- Definitional unfolding of adjacency in `graphTm`. -/
theorem graphTm_adj_def (m : ℕ) :
    (graphTm m).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
      | .inl a, .inr (.inl _) => a = 0
      | .inr (.inl _), .inl a => a = 0
      | .inl a, .inr (.inr _) => a = 2
      | .inr (.inr _), .inl a => a = 2
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphTm m`. -/
instance instDecidableRelGraphTmAdj (m : ℕ) : DecidableRel (graphTm m).Adj
  | .inl a, .inl b =>
      decidable_of_iff
        ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) (by rfl)
  | .inl a, .inr (.inl _) => decidable_of_iff (a = 0) (by rfl)
  | .inr (.inl _), .inl a => decidable_of_iff (a = 0) (by rfl)
  | .inl a, .inr (.inr _) => decidable_of_iff (a = 2) (by rfl)
  | .inr (.inr _), .inl a => decidable_of_iff (a = 2) (by rfl)
  | .inr (.inl _), .inr (.inr _) => isTrue (by simp [graphTm])
  | .inr (.inr _), .inr (.inl _) => isTrue (by simp [graphTm])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [graphTm])
  | .inr (.inr _), .inr (.inr _) => isFalse (by simp [graphTm])

@[simp]
theorem graphTm_adj (m : ℕ) (u v : TmVert m) :
    (graphTm m).Adj u v ↔
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
      | .inl a, .inr (.inl _) => a = 0
      | .inr (.inl _), .inl a => a = 0
      | .inl a, .inr (.inr _) => a = 2
      | .inr (.inr _), .inl a => a = 2
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  rcases u with a | i | j <;> rcases v with b | i' | j' <;> rfl

end Papers.arxiv_2304_00716
