module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.ProperlyColoredCycles

/-!
# Infinite Family of Even-Order Multigraphs Strictly Improving the Color-Degree Threshold

This module constructs, for every integer $c \ge 3$ and $m \ge 2$, a loopless $c$-edge-colored
multigraph `evenColorDegreeGraph m c` on $n = 2m$ vertices (`Fin (2 * m)`) with colors `Fin c`
having no two parallel edges of the same color, edge multiplicity at most $c - 1$ between every
pair of vertices, and uniform color degree $\delta_i(x) = m = n / 2$ for every vertex $x$ and
color $i$.

Consequently, `properlyColoredHamiltonianCycle_of_colorDegree_fin` applies to every member of this
infinite family to yield a properly colored Hamiltonian cycle (providing an intended-domain
non-vacuity witness for all $c \ge 3$ and $m \ge 2$), whereas the color-degree hypothesis
$\delta_i(x) \ge \lceil (n + 1) / 2 \rceil = m + 1$ of Abouelaoualim et al. fails at every vertex
and every color.

## Main declarations

* `evenColorSimpleGraph`, `evenColorLayer`: the $c$ simple-graph color layers on `Fin (2 * m)`
  (two disjoint-matching bridged cliques for colors `0` and `1`, and complete balanced bipartite
  graphs for colors `2 ≤ i.1`).
* `evenColorDegreeGraph`, `evenColoring`: the loopless $c$-edge-colored multigraph on `Fin (2 * m)`
  assembled from the $c$ simple-graph layers.
* `evenColoring_ne_of_parallel`: distinct parallel edges in `evenColorDegreeGraph m c` have
  distinct colors.
* `encard_linkEdgeSet_evenColorDegreeGraph_le`: for $c \ge 3$ and $m \ge 2$, every vertex pair has
  at most $c - 1$ parallel edges.
* `colorDegree_evenColorDegreeGraph`: every vertex and color has color degree $m$.
* `evenColorDegreeGraph_has_properlyColoredHamiltonianCycle`,
  `evenColorDegreeGraph_violates_abouelaoualim_bound`,
  `evenColorDegreeGraph_strict_improvement`: existence of a properly colored Hamiltonian cycle via
  `properlyColoredHamiltonianCycle_of_colorDegree_fin` together with universal failure of
  $2 \delta_i(x) \ge |V(G)| + 1$.

## Source correspondence

Formalizes the infinite-family strict improvement over Theorem 2(b) announced in Section 1
(`main.tex:72-78,99`) for Section 3 Theorem 16 (`main.tex:373-390`).

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section Construction

/-- Adjacency predicate for color layer `k : ℕ` on `Fin (2 * m)` partitioned into
`A₀ = {x | x.1 < m}` and `A₁ = {x | m ≤ x.1}`:
* `k = 0`: cliques on `A₀` and `A₁` joined by the identity matching `t ↔ t + m`;
* `k = 1`: cliques on `A₀` and `A₁` joined by the shifted matching `t ↔ (t + 1) % m + m`;
* `2 ≤ k`: complete bipartite graph between `A₀` and `A₁`. -/
@[expose]
def evenColorLayerAdj (m k : ℕ) (x y : Fin (2 * m)) : Prop :=
  match k with
  | 0 =>
    x ≠ y ∧ ((x.1 < m ∧ y.1 < m) ∨ (m ≤ x.1 ∧ m ≤ y.1) ∨
      (x.1 < m ∧ y.1 = x.1 + m) ∨ (y.1 < m ∧ x.1 = y.1 + m))
  | 1 =>
    x ≠ y ∧ ((x.1 < m ∧ y.1 < m) ∨ (m ≤ x.1 ∧ m ≤ y.1) ∨
      (x.1 < m ∧ y.1 = (x.1 + 1) % m + m) ∨ (y.1 < m ∧ x.1 = (y.1 + 1) % m + m))
  | _ + 2 =>
    (x.1 < m ∧ m ≤ y.1) ∨ (m ≤ x.1 ∧ y.1 < m)

/-- Definitional expansion of `evenColorLayerAdj`. -/
theorem evenColorLayerAdj_def (m k : ℕ) (x y : Fin (2 * m)) :
    evenColorLayerAdj m k x y ↔
      match k with
      | 0 =>
        x ≠ y ∧ ((x.1 < m ∧ y.1 < m) ∨ (m ≤ x.1 ∧ m ≤ y.1) ∨
          (x.1 < m ∧ y.1 = x.1 + m) ∨ (y.1 < m ∧ x.1 = y.1 + m))
      | 1 =>
        x ≠ y ∧ ((x.1 < m ∧ y.1 < m) ∨ (m ≤ x.1 ∧ m ≤ y.1) ∨
          (x.1 < m ∧ y.1 = (x.1 + 1) % m + m) ∨ (y.1 < m ∧ x.1 = (y.1 + 1) % m + m))
      | _ + 2 =>
        (x.1 < m ∧ m ≤ y.1) ∨ (m ≤ x.1 ∧ y.1 < m) := by
  rfl

/-- Symmetry of `evenColorLayerAdj`. -/
theorem evenColorLayerAdj_symm (m k : ℕ) {x y : Fin (2 * m)}
    (h : evenColorLayerAdj m k x y) : evenColorLayerAdj m k y x := by
  rcases k with _ | _ | k
  · refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  · refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

/-- Irreflexivity of `evenColorLayerAdj`. -/
theorem evenColorLayerAdj_loopless (m k : ℕ) (x : Fin (2 * m)) :
    ¬ evenColorLayerAdj m k x x := by
  rcases k with _ | _ | k
  · exact fun h ↦ h.1 rfl
  · exact fun h ↦ h.1 rfl
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- Simple graph on `Fin (2 * m)` for color index `k : ℕ`. -/
@[expose]
def evenColorSimpleGraph (m k : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj := evenColorLayerAdj m k
  symm := ⟨fun _ _ ↦ evenColorLayerAdj_symm m k⟩
  loopless := ⟨evenColorLayerAdj_loopless m k⟩

@[simp]
theorem evenColorSimpleGraph_adj (m k : ℕ) (x y : Fin (2 * m)) :
    (evenColorSimpleGraph m k).Adj x y ↔ evenColorLayerAdj m k x y := by
  rfl

/-- Color-indexed family of simple graphs `Fin c → SimpleGraph (Fin (2 * m))`. -/
@[expose]
def evenColorLayer (m c : ℕ) (i : Fin c) : SimpleGraph (Fin (2 * m)) :=
  evenColorSimpleGraph m i.1

@[simp]
theorem evenColorLayer_adj (m c : ℕ) (i : Fin c) (x y : Fin (2 * m)) :
    (evenColorLayer m c i).Adj x y ↔ evenColorLayerAdj m i.1 x y := by
  rfl

/-- Ambient edge carrier for `evenColorDegreeGraph m c`: ordered vertex pairs `p.1 < p.2` paired
with a color in `Fin c`. -/
abbrev EvenColorEdge (m c : ℕ) : Type :=
  {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} × Fin c

/-- The loopless `c`-edge-colored multigraph on `Fin (2 * m)` whose `i`-th color layer is
`evenColorLayer m c i`. -/
@[expose]
def evenColorDegreeGraph (m c : ℕ) : Graph (Fin (2 * m)) (EvenColorEdge m c) where
  vertexSet := Set.univ
  edgeSet := {e | (evenColorLayer m c e.2).Adj e.1.1.1 e.1.1.2}
  IsLink e u v :=
    (evenColorLayer m c e.2).Adj e.1.1.1 e.1.1.2 ∧
      ((u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.1.1.1, e.1.1.2, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_evenColorDegreeGraph (m c : ℕ) :
    V(evenColorDegreeGraph m c) = Set.univ := by
  rfl

@[simp]
theorem edgeSet_evenColorDegreeGraph (m c : ℕ) :
    E(evenColorDegreeGraph m c) = {e | (evenColorLayer m c e.2).Adj e.1.1.1 e.1.1.2} := by
  rfl

/-- Characterization of `IsLink` in `evenColorDegreeGraph m c`. -/
theorem isLink_evenColorDegreeGraph_iff (m c : ℕ) (e : EvenColorEdge m c)
    (u v : Fin (2 * m)) :
    (evenColorDegreeGraph m c).IsLink e u v ↔
      (evenColorLayer m c e.2).Adj e.1.1.1 e.1.1.2 ∧
        ((u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1)) := by
  rfl

/-- `evenColorDegreeGraph m c` has no loops. -/
instance instLooplessEvenColorDegreeGraph (m c : ℕ) :
    (evenColorDegreeGraph m c).Loopless where
  not_isLoopAt e u hu := by
    rw [← Graph.isLink_self_iff, isLink_evenColorDegreeGraph_iff] at hu
    rcases hu.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd (h₁.symm.trans h₂) (ne_of_lt e.1.2)
    · exact absurd (h₁.symm.trans h₂) (ne_of_gt e.1.2)

/-- Vertex count of `evenColorDegreeGraph m c` is `2 * m`. -/
theorem ncard_vertexSet_evenColorDegreeGraph (m c : ℕ) :
    V(evenColorDegreeGraph m c).ncard = 2 * m := by
  simp

/-- `evenColorDegreeGraph m c` has a nonempty vertex set whenever `1 ≤ m`. -/
theorem vertexSet_evenColorDegreeGraph_nonempty {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    V(evenColorDegreeGraph m c).Nonempty :=
  ⟨⟨0, by omega⟩, by simp⟩

/-- Edge-coloring of `evenColorDegreeGraph m c` projecting each edge to its `Fin c` color index. -/
@[expose]
def evenColoring (m c : ℕ) (e : E(evenColorDegreeGraph m c)) : Fin c :=
  e.1.2

/-- Unapplied expansion of `evenColoring`. -/
theorem evenColoring_def (m c : ℕ) :
    evenColoring m c = fun e ↦ e.1.2 := by
  ext e
  rfl

@[simp]
theorem evenColoring_apply (m c : ℕ) (e : E(evenColorDegreeGraph m c)) :
    evenColoring m c e = e.1.2 := by
  rfl

end Construction

section MultiplicityAndColorDegree

/-- No two distinct parallel edges of `evenColorDegreeGraph m c` share the same color. -/
theorem evenColoring_ne_of_parallel {m c : ℕ} {u v : Fin (2 * m)}
    {e f : E(evenColorDegreeGraph m c)} (hef : e ≠ f)
    (he : (evenColorDegreeGraph m c).IsLink e.1 u v)
    (hf : (evenColorDegreeGraph m c).IsLink f.1 u v) :
    evenColoring m c e ≠ evenColoring m c f := by
  intro hcol
  apply hef
  rw [isLink_evenColorDegreeGraph_iff] at he hf
  have hpair : e.1.1 = f.1.1 := by
    have hel := e.1.1.2
    have hfl := f.1.1.2
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have : e.1.1.1.1 < e.1.1.1.2 := hel
      have : f.1.1.1.1 < f.1.1.1.2 := hfl
      have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      omega
    · exfalso
      have : e.1.1.1.1 < e.1.1.1.2 := hel
      have : f.1.1.1.1 < f.1.1.1.2 := hfl
      have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      omega
    · exact Subtype.ext (Prod.ext h2 h1)
  exact Subtype.ext (Prod.ext hpair hcol)

/-- When `2 ≤ m`, the shifted matching `t ↦ (t + 1) % m + m` is disjoint from `t ↦ t + m`. -/
private lemma shifted_matching_ne_id {m t : ℕ} (hm : 2 ≤ m) (ht : t < m) :
    (t + 1) % m + m ≠ t + m := by
  intro h
  have hmod : (t + 1) % m = t := by omega
  by_cases hlt : t + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  · have heq : t + 1 = m := by omega
    rw [heq, Nat.mod_self] at hmod
    omega

/-- For `2 ≤ m` and `3 ≤ c`, every pair of vertices misses at least one color layer: same-half
pairs miss color `2`, cross-half pairs in `M₀` miss color `1`, and cross-half pairs outside `M₀`
miss color `0`. -/
theorem exists_missing_color_evenColorLayer {m c : ℕ} (hm : 2 ≤ m) (hc : 3 ≤ c)
    (u v : Fin (2 * m)) :
    ∃ i₀ : Fin c, ¬ (evenColorLayer m c i₀).Adj u v := by
  by_cases hu : u.1 < m <;> by_cases hv : v.1 < m
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp only [evenColorLayer_adj, evenColorLayerAdj_def]
    omega
  · by_cases hm0 : v.1 = u.1 + m
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [evenColorLayer_adj, evenColorLayerAdj_def]
      rintro ⟨-, ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩
      · omega
      · omega
      · exact shifted_matching_ne_id hm hu (h.symm.trans hm0)
      · omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [evenColorLayer_adj, evenColorLayerAdj_def]
      omega
  · by_cases hm0 : u.1 = v.1 + m
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [evenColorLayer_adj, evenColorLayerAdj_def]
      rintro ⟨-, ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
      · omega
      · omega
      · omega
      · exact shifted_matching_ne_id hm hv (h.symm.trans hm0)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [evenColorLayer_adj, evenColorLayerAdj_def]
      omega
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp only [evenColorLayer_adj, evenColorLayerAdj_def]
    omega

/-- For `2 ≤ m` and `3 ≤ c`, every pair of vertices in `evenColorDegreeGraph m c` is joined by at
most `c - 1` parallel edges. -/
theorem encard_linkEdgeSet_evenColorDegreeGraph_le {m c : ℕ} (hm : 2 ≤ m) (hc : 3 ≤ c)
    (u v : Fin (2 * m)) :
    ((evenColorDegreeGraph m c).linkEdgeSet u v).encard ≤ ((c - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_missing_color_evenColorLayer hm hc u v
  let S : Finset (Fin c) := Finset.univ.erase i₀
  let φ : (evenColorDegreeGraph m c).linkEdgeSet u v → S := fun e ↦
    let e₀ : EvenColorEdge m c := e.1
    have hlink := (Graph.mem_linkEdgeSet_iff _ u v e₀).mp e.2
    ⟨e₀.2, Finset.mem_erase.mpr ⟨by
      intro heq
      rw [isLink_evenColorDegreeGraph_iff] at hlink
      have hadj : (evenColorLayer m c i₀).Adj e₀.1.1.1 e₀.1.1.2 := heq ▸ hlink.1
      rcases hlink.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [← hu, ← hv] at hadj; exact hi₀ hadj
      · rw [← hu, ← hv] at hadj; exact hi₀ hadj.symm, Finset.mem_univ _⟩⟩
  have hinj : Function.Injective φ := by
    intro e₁ e₂ heq
    by_contra hne
    have h₁ := (Graph.mem_linkEdgeSet_iff _ u v e₁.1).mp e₁.2
    have h₂ := (Graph.mem_linkEdgeSet_iff _ u v e₂.1).mp e₂.2
    have hene : (⟨e₁.1, h₁.edge_mem⟩ : E(evenColorDegreeGraph m c)) ≠ ⟨e₂.1, h₂.edge_mem⟩ :=
      fun h ↦ hne (Subtype.ext (congrArg (fun z : E(evenColorDegreeGraph m c) ↦ z.1) h))
    exact evenColoring_ne_of_parallel hene h₁ h₂ (congrArg Subtype.val heq)
  have : Finite ((evenColorDegreeGraph m c).linkEdgeSet u v) := Finite.of_injective φ hinj
  have hfin : ((evenColorDegreeGraph m c).linkEdgeSet u v).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq]
  norm_cast
  rw [← Nat.card_coe_set_eq]
  calc Nat.card ((evenColorDegreeGraph m c).linkEdgeSet u v)
    _ ≤ Nat.card S := Nat.card_le_card_of_injective φ hinj
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ = S.card := Fintype.card_coe S
    _ = c - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀)]

/-- The `i`-th color neighborhood of `x` in `evenColorDegreeGraph m c` coincides with the neighbor
set of `x` in `evenColorLayer m c i`. -/
theorem colorNeighbors_evenColorDegreeGraph (m c : ℕ) (i : Fin c) (x : Fin (2 * m)) :
    colorNeighbors (evenColorDegreeGraph m c) (evenColoring m c) i x =
      (evenColorLayer m c i).neighborSet x := by
  ext y
  simp only [mem_colorNeighbors, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [isLink_evenColorDegreeGraph_iff] at he
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.1
    · exact he.1.symm
  · intro hadj
    have hxy : x ≠ y := hadj.ne
    let pair : {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} :=
      if h : x < y then ⟨(x, y), h⟩ else ⟨(y, x), lt_of_le_of_ne (not_lt.mp h) hxy.symm⟩
    have hpair_adj : (evenColorLayer m c i).Adj pair.1.1 pair.1.2 := by
      by_cases h : x < y
      · simpa [pair, h] using hadj
      · simpa [pair, h] using hadj.symm
    have hlink : (evenColorDegreeGraph m c).IsLink (pair, i) x y := by
      rw [isLink_evenColorDegreeGraph_iff]
      refine ⟨hpair_adj, ?_⟩
      by_cases h : x < y <;> simp [pair, h]
    exact ⟨⟨(pair, i), hlink.edge_mem⟩, hlink, rfl⟩

private lemma card_lowerHalf_fin (m : ℕ) :
    (Finset.univ.filter fun y : Fin (2 * m) ↦ y.1 < m).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij (fun y hy ↦ (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin m ↦ z.1) h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  · exact Finset.card_fin m

private lemma card_upperHalf_fin (m : ℕ) :
    (Finset.univ.filter fun y : Fin (2 * m) ↦ m ≤ y.1).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij
      (fun y hy ↦ (⟨y.1 - m, by have := (Finset.mem_filter.mp hy).2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.1 - m = b.1 - m := congrArg (fun z : Fin m ↦ z.1) h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨j.1 + m, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left m j.1⟩,
        Fin.ext (by dsimp; omega)⟩)
  · exact Finset.card_fin m

private lemma neighborSet_eq_insert_erase {α : Type*} [Fintype α] [DecidableEq α]
    (S : SimpleGraph α) (P : α → Prop) [DecidablePred P] (x p : α)
    (hadj : ∀ y : α, S.Adj x y ↔ y = p ∨ (y ≠ x ∧ P y)) :
    S.neighborSet x =
      ((insert p ((Finset.univ.filter P).erase x) : Finset α) : Set α) := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, hadj, Finset.coe_insert, Finset.coe_erase,
    Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma ncard_insert_coe_erase {α : Type*} [DecidableEq α] {s : Finset α} {x p : α}
    (hx : x ∈ s) (hp : p ∉ s) :
    ((insert p (s.erase x) : Finset α) : Set α).ncard = s.card := by
  rw [Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (fun h ↦ hp (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hx]
  have : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma ncard_neighborSet_evenColorSimpleGraph (m k : ℕ) (x : Fin (2 * m)) :
    ((evenColorSimpleGraph m k).neighborSet x).ncard = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 x
  let A₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun y : Fin (2 * m) ↦ y.1 < m
  let A₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun y : Fin (2 * m) ↦ m ≤ y.1
  rcases k with _ | _ | k
  · by_cases hx : x.1 < m
    · let p : Fin (2 * m) := ⟨x.1 + m, by omega⟩
      have heq := neighborSet_eq_insert_erase (evenColorSimpleGraph m 0)
        (fun y : Fin (2 * m) ↦ y.1 < m) x p fun y ↦ by
          simp only [evenColorSimpleGraph_adj, evenColorLayerAdj_def, ne_eq, Fin.ext_iff, p]
          omega
      rw [heq, ncard_insert_coe_erase (by simp [hx]) (by simp [p]), card_lowerHalf_fin]
    · let p : Fin (2 * m) := ⟨x.1 - m, by omega⟩
      have heq := neighborSet_eq_insert_erase (evenColorSimpleGraph m 0)
        (fun y : Fin (2 * m) ↦ m ≤ y.1) x p fun y ↦ by
          simp only [evenColorSimpleGraph_adj, evenColorLayerAdj_def, ne_eq, Fin.ext_iff, p]
          omega
      rw [heq, ncard_insert_coe_erase (by simp; omega) (by simp [p]; omega), card_upperHalf_fin]
  · by_cases hx : x.1 < m
    · have hmod_lt := Nat.mod_lt (x.1 + 1) hm
      let p : Fin (2 * m) := ⟨(x.1 + 1) % m + m, by omega⟩
      have heq := neighborSet_eq_insert_erase (evenColorSimpleGraph m 1)
        (fun y : Fin (2 * m) ↦ y.1 < m) x p fun y ↦ by
          simp only [evenColorSimpleGraph_adj, evenColorLayerAdj_def, ne_eq, Fin.ext_iff, p]
          omega
      rw [heq, ncard_insert_coe_erase (by simp [hx]) (by simp [p]), card_lowerHalf_fin]
    · by_cases hxm : x.1 = m
      · let p : Fin (2 * m) := ⟨m - 1, by omega⟩
        have hp_match : ∀ y : Fin (2 * m),
            (y.1 < m ∧ x.1 = (y.1 + 1) % m + m) ↔ y.1 = m - 1 := by
          intro y
          constructor
          · rintro ⟨hy, hmod⟩
            have hz : (y.1 + 1) % m = 0 := by omega
            by_cases hy1 : y.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hy1] at hz; omega
            · omega
          · intro hy
            refine ⟨by omega, ?_⟩
            have hy1 : y.1 + 1 = m := by omega
            rw [hy1, Nat.mod_self]; omega
        have heq := neighborSet_eq_insert_erase (evenColorSimpleGraph m 1)
          (fun y : Fin (2 * m) ↦ m ≤ y.1) x p fun y ↦ by
            simp only [evenColorSimpleGraph_adj, evenColorLayerAdj_def, hp_match y, ne_eq,
              Fin.ext_iff, p]
            omega
        rw [heq, ncard_insert_coe_erase (by simp; omega) (by simp [p]; omega), card_upperHalf_fin]
      · let p : Fin (2 * m) := ⟨x.1 - m - 1, by omega⟩
        have hp_match : ∀ y : Fin (2 * m),
            (y.1 < m ∧ x.1 = (y.1 + 1) % m + m) ↔ y.1 = x.1 - m - 1 := by
          intro y
          constructor
          · rintro ⟨hy, hmod⟩
            have hz : (y.1 + 1) % m = x.1 - m := by omega
            by_cases hy1 : y.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hy1] at hz; omega
            · have hy_eq : y.1 + 1 = m := by omega
              rw [hy_eq, Nat.mod_self] at hz; omega
          · intro hy
            refine ⟨by omega, ?_⟩
            have hy1 : y.1 + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hy1]; omega
        have heq := neighborSet_eq_insert_erase (evenColorSimpleGraph m 1)
          (fun y : Fin (2 * m) ↦ m ≤ y.1) x p fun y ↦ by
            simp only [evenColorSimpleGraph_adj, evenColorLayerAdj_def, hp_match y, ne_eq,
              Fin.ext_iff, p]
            omega
        rw [heq, ncard_insert_coe_erase (by simp; omega) (by simp [p]; omega), card_upperHalf_fin]
  · by_cases hx : x.1 < m
    · have heq : (evenColorSimpleGraph m (k + 2)).neighborSet x =
          (A₁ : Set (Fin (2 * m))) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, evenColorSimpleGraph_adj, evenColorLayerAdj_def,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A₁]
        omega
      rw [heq, Set.ncard_coe_finset, card_upperHalf_fin]
    · have heq : (evenColorSimpleGraph m (k + 2)).neighborSet x =
          (A₀ : Set (Fin (2 * m))) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, evenColorSimpleGraph_adj, evenColorLayerAdj_def,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A₀]
        omega
      rw [heq, Set.ncard_coe_finset, card_lowerHalf_fin]

/-- Every vertex `x : Fin (2 * m)` and every color `i : Fin c` in `evenColorDegreeGraph m c` has
exact color degree `m` (`= |V(G)| / 2`). -/
@[simp]
theorem colorDegree_evenColorDegreeGraph (m c : ℕ) (i : Fin c) (x : Fin (2 * m)) :
    colorDegree (evenColorDegreeGraph m c) (evenColoring m c) i x = m := by
  rw [colorDegree_def, colorNeighbors_evenColorDegreeGraph]
  exact ncard_neighborSet_evenColorSimpleGraph m i.1 x

end MultiplicityAndColorDegree

section MainSharpnessResults

/-- For every `2 ≤ m` and `3 ≤ c`, `properlyColoredHamiltonianCycle_of_colorDegree_fin` applies to
`evenColorDegreeGraph m c` and produces a properly colored Hamiltonian cycle, confirming
intended-domain joint satisfiability across the infinite family. -/
theorem evenColorDegreeGraph_has_properlyColoredHamiltonianCycle {m c : ℕ} (hm : 2 ≤ m)
    (hc : 3 ≤ c) :
    ∃ (u : Fin (2 * m)) (Cy : (evenColorDegreeGraph m c).Walk u u),
      isProperlyColoredCycle Cy (evenColoring m c) ∧
        ∀ w ∈ V(evenColorDegreeGraph m c), w ∈ Cy.support := by
  refine properlyColoredHamiltonianCycle_of_colorDegree_fin hc (evenColorDegreeGraph m c)
    (evenColoring m c) (vertexSet_evenColorDegreeGraph_nonempty (by omega) c)
    (fun u _ v _ ↦ encard_linkEdgeSet_evenColorDegreeGraph_le hm hc u v) (fun x _ i ↦ ?_)
  rw [ncard_vertexSet_evenColorDegreeGraph, colorDegree_evenColorDegreeGraph]

/-- At every vertex `x : Fin (2 * m)` and every color `i : Fin c`, `evenColorDegreeGraph m c` has
`colorDegree = m < m + 1` and `2 * colorDegree < |V(G)| + 1`, failing the strict threshold
`δ_i(x) ≥ ⌈(n + 1) / 2⌉` of Abouelaoualim et al. -/
theorem evenColorDegreeGraph_violates_abouelaoualim_bound (m c : ℕ) (i : Fin c)
    (x : Fin (2 * m)) :
    colorDegree (evenColorDegreeGraph m c) (evenColoring m c) i x < m + 1 ∧
      2 * colorDegree (evenColorDegreeGraph m c) (evenColoring m c) i x <
        V(evenColorDegreeGraph m c).ncard + 1 := by
  rw [colorDegree_evenColorDegreeGraph, ncard_vertexSet_evenColorDegreeGraph]
  omega

/-- **Infinite-family strict improvement theorem**: for all `2 ≤ m` (`n = 2 * m ≥ 4`) and `3 ≤ c`,
`evenColorDegreeGraph m c` is a loopless `c`-edge-colored multigraph of order `2 * m` with no two
parallel edges of the same color, multiplicity `≤ c - 1`, and uniform color degree `m` that admits
a properly colored Hamiltonian cycle via `properlyColoredHamiltonianCycle_of_colorDegree_fin` while
violating `2 * δ_i(x) ≥ |V(G)| + 1` at every vertex and color. -/
theorem evenColorDegreeGraph_strict_improvement {m c : ℕ} (hm : 2 ≤ m) (hc : 3 ≤ c) :
    V(evenColorDegreeGraph m c).ncard = 2 * m ∧
      (∀ u v : Fin (2 * m), ∀ e f : E(evenColorDegreeGraph m c), e ≠ f →
        (evenColorDegreeGraph m c).IsLink e.1 u v →
        (evenColorDegreeGraph m c).IsLink f.1 u v →
        evenColoring m c e ≠ evenColoring m c f) ∧
      (∀ u v : Fin (2 * m),
        ((evenColorDegreeGraph m c).linkEdgeSet u v).encard ≤ ((c - 1 : ℕ) : ℕ∞)) ∧
      (∀ x : Fin (2 * m), ∀ i : Fin c,
        colorDegree (evenColorDegreeGraph m c) (evenColoring m c) i x = m ∧
          2 * colorDegree (evenColorDegreeGraph m c) (evenColoring m c) i x <
            V(evenColorDegreeGraph m c).ncard + 1) ∧
      (∃ (u : Fin (2 * m)) (Cy : (evenColorDegreeGraph m c).Walk u u),
        isProperlyColoredCycle Cy (evenColoring m c) ∧
          ∀ w ∈ V(evenColorDegreeGraph m c), w ∈ Cy.support) :=
  ⟨ncard_vertexSet_evenColorDegreeGraph m c,
    fun _ _ _ _ hef he hf ↦ evenColoring_ne_of_parallel hef he hf,
    encard_linkEdgeSet_evenColorDegreeGraph_le hm hc,
    fun x i ↦ ⟨colorDegree_evenColorDegreeGraph m c i x,
      (evenColorDegreeGraph_violates_abouelaoualim_bound m c i x).2⟩,
    evenColorDegreeGraph_has_properlyColoredHamiltonianCycle hm hc⟩

end MainSharpnessResults

end Papers.arxiv_2303_02548
