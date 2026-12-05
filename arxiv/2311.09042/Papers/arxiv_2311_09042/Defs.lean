module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Properly Coloured $f$-Factors, Auxiliary Graph $G_f^c$, and Palette Systems

Formalizes the foundational definitions and auxiliary-graph characterization from Section 1 of
Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`), stated on Mathlib's
`SimpleGraph` and `SimpleGraph.EdgeLabeling` carriers and connected to `SimpleGraph.IsGFFactor`,
`SimpleGraph.IsProperEdgeColoring`, `SimpleGraph.EdgeLabeling.incidentColorSet`,
`SimpleGraph.EdgeLabeling.colorDegree`, and `SimpleGraph.Subgraph.IsPerfectMatching`.

## Main declarations

- `Papers.arxiv_2311_09042.IsFFactor`, `Papers.arxiv_2311_09042.HasFFactor`: spanning
  $f$-factors on `SimpleGraph V`, defined via `SimpleGraph.IsGFFactor f f`.
- `Papers.arxiv_2311_09042.IsProperlyColoredFFactor`,
  `Papers.arxiv_2311_09042.HasProperlyColoredFFactor`: properly edge-coloured $f$-factors
  (`pc-$f$-factors`).
- `Papers.arxiv_2311_09042.colorNeighborhood`, `Papers.arxiv_2311_09042.colorDegree`,
  `Papers.arxiv_2311_09042.le_colorDegree_of_isProperlyColoredFFactor`: colour neighbourhood
  $E^c(u)$ (`c.incidentColorSet u`), colour degree $d^c(u) = |E^c(u)|$ (`c.colorDegree u`), and the
  necessary bound $f(u) \le d^c(u)$.
- `Papers.arxiv_2311_09042.ColorFactorVert`, `Papers.arxiv_2311_09042.colorFactorGraph`,
  `Papers.arxiv_2311_09042.partS`, `Papers.arxiv_2311_09042.partT`: auxiliary graph $G_f^c$
  whose vertex set partitions into $S_u$ (indexed by $E^c(u)$) and $T_u$ (indexed by
  $\{1, \dots, d^c(u) - f(u)\}$).
- `Papers.arxiv_2311_09042.hasProperlyColoredFFactor_iff_exists_isPerfectMatching`: $G^c$ has a
  `pc-$f$-factor` if and only if $f(u) \le d^c(u)$ for every vertex $u$ and $G_f^c$ has a
  `1`-factor (`SimpleGraph.Subgraph.IsPerfectMatching`).
- `Papers.arxiv_2311_09042.PaletteSystem`, `Papers.arxiv_2311_09042.PaletteSystem.toSet`:
  palette systems $\mathcal{S} = (S, T, W)$ and their associated vertex subsets
  $X_{\mathcal{S}} = X_S \cup X_T \cup X_W \subseteq V(G_f^c)$.

## Source correspondence

- Section 1: definitions of $f$-factor, `pc-$f$-factor`, $E^c(u)$,
  $d^c(u)$, $G_f^c$, and palette systems $\mathcal{S}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Section 1: $f$-Factors and Properly Coloured $f$-Factors -/

section Factors

variable {V κ : Type*}

/-- A spanning subgraph `F` of `G` is an **`f`-factor** of `G` if `F ≤ G` and every vertex `v` has
degree `f v` in `F`. -/
def IsFFactor (G : SimpleGraph V) (f : V → ℕ) (F : SimpleGraph V) : Prop :=
  F.IsGFFactor f f G

/-- Definitional unfolding of `IsFFactor`. -/
lemma isFFactor_def (G : SimpleGraph V) (f : V → ℕ) (F : SimpleGraph V) :
    IsFFactor G f F = F.IsGFFactor f f G := rfl

/-- Characterization of `IsFFactor`. -/
@[simp, grind =]
theorem isFFactor_iff {G F : SimpleGraph V} {f : V → ℕ} :
    IsFFactor G f F ↔ F ≤ G ∧ ∀ v, (F.neighborSet v).ncard = f v := by
  rw [isFFactor_def, SimpleGraph.isGFFactor_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Degree characterization of `IsFFactor` when `F` is locally finite. -/
theorem isFFactor_iff_degree {G F : SimpleGraph V} {f : V → ℕ} [F.LocallyFinite] :
    IsFFactor G f F ↔ F ≤ G ∧ ∀ v, F.degree v = f v := by
  simp_rw [isFFactor_iff, F.ncard_neighborSet]

/-- A graph `G` **has an `f`-factor** if there exists a spanning subgraph `F` with
`IsFFactor G f F`. -/
def HasFFactor (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  G.HasGFFactor f f

/-- Definitional unfolding of `HasFFactor`. -/
lemma hasFFactor_def (G : SimpleGraph V) (f : V → ℕ) :
    HasFFactor G f = G.HasGFFactor f f := rfl

/-- Characterization of `HasFFactor`. -/
@[simp, grind =]
theorem hasFFactor_iff {G : SimpleGraph V} {f : V → ℕ} :
    HasFFactor G f ↔ ∃ F : SimpleGraph V, IsFFactor G f F := Iff.rfl

/-- Restrict an edge labeling of `G` along a subgraph inclusion `hFG : F ≤ G`. -/
def restrictEdgeLabeling {G F : SimpleGraph V} (hFG : F ≤ G) (c : G.EdgeLabeling κ) :
    F.EdgeLabeling κ :=
  fun e ↦ c ⟨e.1, SimpleGraph.edgeSet_mono hFG e.2⟩

/-- A spanning subgraph `F` of an edge-coloured graph `(G, c)` is a **properly coloured `f`-factor**
(`pc-$f$-factor`) if `F` is an `f`-factor of `G` and adjacent edges of `F` receive distinct
colours under `c`. -/
def IsProperlyColoredFFactor (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (F : SimpleGraph V) : Prop :=
  IsFFactor G f F ∧
    ∀ v w₁ w₂ (_h₁ : F.Adj v w₁) (_h₂ : F.Adj v w₂) (hg₁ : G.Adj v w₁) (hg₂ : G.Adj v w₂),
      c ⟨s(v, w₁), hg₁⟩ = c ⟨s(v, w₂), hg₂⟩ → w₁ = w₂

/-- Characterization of `IsProperlyColoredFFactor` in terms of `SimpleGraph.IsProperEdgeColoring`
on the restricted edge labeling. -/
theorem isProperlyColoredFFactor_iff_isProperEdgeColoring {G F : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} :
    IsProperlyColoredFFactor G c f F ↔
      ∃ hF : IsFFactor G f F, F.IsProperEdgeColoring (restrictEdgeLabeling hF.1 c) := by
  refine ⟨fun ⟨hF, hcol⟩ ↦ ⟨hF, ?_⟩, fun ⟨hF, hprop⟩ ↦ ⟨hF, ?_⟩⟩
  · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    exact hcol v w₁ w₂ h₁ h₂ (hF.1 h₁) (hF.1 h₂) heq
  · intro v w₁ w₂ h₁ h₂ _ _ heq
    exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) v w₁ w₂ h₁ h₂ heq

/-- An edge-coloured graph `(G, c)` **has a properly coloured `f`-factor** if there exists a
spanning subgraph `F` satisfying `IsProperlyColoredFFactor G c f F`. -/
def HasProperlyColoredFFactor (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) : Prop :=
  ∃ F : SimpleGraph V, IsProperlyColoredFFactor G c f F

/-- Definitional unfolding of `HasProperlyColoredFFactor`. -/
lemma hasProperlyColoredFFactor_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    HasProperlyColoredFFactor G c f = ∃ F : SimpleGraph V, IsProperlyColoredFFactor G c f F := rfl

end Factors

/-! ### Section 2: Colour Neighbourhood $E^c(u)$ and Colour Degree $d^c(u)$ -/

section ColorDegree

variable {V κ : Type*}

/-- The **colour neighbourhood** $E^c(u)$ of a vertex `u` in an edge-coloured graph `(G, c)`: the
set of colours assigned to edges of `G` incident with `u` (`c.incidentColorSet u`). -/
def colorNeighborhood (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) : Set κ :=
  c.incidentColorSet u

/-- Definitional unfolding of `colorNeighborhood` to `SimpleGraph.EdgeLabeling.incidentColorSet`. -/
lemma colorNeighborhood_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) :
    colorNeighborhood G c u = c.incidentColorSet u := rfl

/-- Membership characterization for `colorNeighborhood`. -/
@[simp, grind =]
theorem mem_colorNeighborhood_iff {G : SimpleGraph V} {c : G.EdgeLabeling κ} {u : V} {i : κ} :
    i ∈ colorNeighborhood G c u ↔ ∃ w : V, ∃ h : G.Adj u w, c ⟨s(u, w), h⟩ = i := by
  simp [colorNeighborhood_def, EdgeLabeling.mem_incidentColorSet_iff, EdgeLabeling.get_eq]

/-- The **colour degree** $d^c(u) = |E^c(u)|$ of a vertex `u` in `(G, c)` (`c.colorDegree u`). -/
noncomputable def colorDegree (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) : ℕ :=
  c.colorDegree u

/-- Definitional unfolding of `colorDegree` in terms of `colorNeighborhood`. -/
lemma colorDegree_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) :
    colorDegree G c u = (colorNeighborhood G c u).ncard := rfl

/-- Agreement of `colorDegree` with `SimpleGraph.EdgeLabeling.colorDegree`. -/
lemma colorDegree_eq_edgeLabeling_colorDegree (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) :
    colorDegree G c u = c.colorDegree u := rfl

/-- On a finite vertex set, `colorNeighborhood G c u` is finite. -/
theorem finite_colorNeighborhood [Finite V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (u : V) :
    (colorNeighborhood G c u).Finite :=
  c.finite_incidentColorSet_of_finite u

/-- Necessity of $f(u) \le d^c(u)$ for the existence of a `pc-$f$-factor` on a finite graph. -/
theorem le_colorDegree_of_isProperlyColoredFFactor [Finite V] {G F : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (hF : IsProperlyColoredFFactor G c f F) (u : V) :
    f u ≤ colorDegree G c u := by
  rcases hF with ⟨hFF, hcol⟩
  have hsub_iff := isFFactor_iff.mp hFF
  let φ : F.neighborSet u → colorNeighborhood G c u := fun w ↦
    ⟨c ⟨s(u, w.1), hsub_iff.1 w.2⟩, ⟨w.1, hsub_iff.1 w.2, rfl⟩⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ heq
    have hceq : c ⟨s(u, w₁.1), hsub_iff.1 w₁.2⟩ = c ⟨s(u, w₂.1), hsub_iff.1 w₂.2⟩ :=
      congrArg Subtype.val heq
    exact Subtype.ext (hcol u w₁.1 w₂.1 w₁.2 w₂.2 (hsub_iff.1 w₁.2) (hsub_iff.1 w₂.2) hceq)
  have _hfinF : Finite (F.neighborSet u) := Subtype.finite
  have _hfinC : Finite (colorNeighborhood G c u) := (finite_colorNeighborhood G c u).to_subtype
  rw [← hsub_iff.2 u, colorDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

end ColorDegree

/-! ### Section 3: Auxiliary Graph $G_f^c$ and Reduction to $1$-Factors -/

section AuxiliaryGraph

variable {V κ : Type*}

/-- The vertex type of the auxiliary graph $G_f^c$: the disjoint union of $S_u = \{u_i \mid i \in
E^c(u)\}$ (left summand) and $T_u = \{u'_j \mid j < d^c(u) - f(u)\}$ (right summand) over all
`u : V`. -/
abbrev ColorFactorVert (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :=
  (Σ u : V, colorNeighborhood G c u) ⊕ (Σ u : V, Fin (colorDegree G c u - f u))

/-- Finiteness of `ColorFactorVert G c f` when `V` is finite. -/
theorem finite_colorFactorVert [Finite V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) : Finite (ColorFactorVert G c f) := by
  have : ∀ u : V, Finite (colorNeighborhood G c u) := fun u ↦
    (finite_colorNeighborhood G c u).to_subtype
  infer_instance

/-- The vertex fiber $S_u \subseteq V(G_f^c)$ corresponding to colours incident with `u`. -/
def partS (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u : V) :
    Set (ColorFactorVert G c f) :=
  {x | ∃ i : colorNeighborhood G c u, x = .inl ⟨u, i⟩}

/-- The vertex fiber $T_u \subseteq V(G_f^c)$ of size $d^c(u) - f(u)$. -/
def partT (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u : V) :
    Set (ColorFactorVert G c f) :=
  {x | ∃ j : Fin (colorDegree G c u - f u), x = .inr ⟨u, j⟩}

@[simp, grind =]
theorem inl_mem_partS_iff (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u v : V)
    (i : colorNeighborhood G c v) :
    (.inl ⟨v, i⟩ : ColorFactorVert G c f) ∈ partS G c f u ↔ v = u := by
  simp only [partS, Set.mem_ofPred_eq, Sum.inl.injEq, Sigma.mk.injEq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨i, rfl, HEq.rfl⟩⟩

@[simp]
theorem inr_notMem_partS (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u v : V)
    (j : Fin (colorDegree G c v - f v)) :
    (.inr ⟨v, j⟩ : ColorFactorVert G c f) ∉ partS G c f u := by
  simp [partS]

@[simp, grind =]
theorem inr_mem_partT_iff (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u v : V)
    (j : Fin (colorDegree G c v - f v)) :
    (.inr ⟨v, j⟩ : ColorFactorVert G c f) ∈ partT G c f u ↔ v = u := by
  simp only [partT, Set.mem_ofPred_eq, Sum.inr.injEq, Sigma.mk.injEq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨j, rfl, HEq.rfl⟩⟩

@[simp]
theorem inl_notMem_partT (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u v : V)
    (i : colorNeighborhood G c v) :
    (.inl ⟨v, i⟩ : ColorFactorVert G c f) ∉ partT G c f u := by
  simp [partT]

/-- `partS u` and `partT v` are always disjoint. -/
theorem disjoint_partS_partT (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u v : V) :
    Disjoint (partS G c f u) (partT G c f v) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, h⟩
  cases h

/-- Distinct vertices have disjoint `partS` fibers. -/
theorem disjoint_partS_of_ne (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) {u v : V}
    (huv : u ≠ v) : Disjoint (partS G c f u) (partS G c f v) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ h
  exact huv ((inl_mem_partS_iff G c f v u i).mp h)

/-- Distinct vertices have disjoint `partT` fibers. -/
theorem disjoint_partT_of_ne (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) {u v : V}
    (huv : u ≠ v) : Disjoint (partT G c f u) (partT G c f v) := by
  rw [Set.disjoint_left]
  rintro x ⟨j, rfl⟩ h
  exact huv ((inr_mem_partT_iff G c f v u j).mp h)

/-- Cardinality of `partS G c f u` equals `colorDegree G c u`. -/
theorem ncard_partS [Finite V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u : V) :
    (partS G c f u).ncard = colorDegree G c u := by
  have hfin : Finite (colorNeighborhood G c u) := (finite_colorNeighborhood G c u).to_subtype
  have heq : partS G c f u = Set.range (fun i : colorNeighborhood G c u ↦
      (.inl ⟨u, i⟩ : ColorFactorVert G c f)) := by
    ext x; simp [partS, eq_comm]
  rw [heq, Set.ncard_range_of_injective]
  · rw [colorDegree_def, ← Nat.card_coe_set_eq]
  · intro i₁ i₂ h
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

/-- Cardinality of `partT G c f u` equals `colorDegree G c u - f u`. -/
theorem ncard_partT (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) (u : V) :
    (partT G c f u).ncard = colorDegree G c u - f u := by
  have heq : partT G c f u = Set.range (fun j : Fin (colorDegree G c u - f u) ↦
      (.inr ⟨u, j⟩ : ColorFactorVert G c f)) := by
    ext x; simp [partT, eq_comm]
  rw [heq, Set.ncard_range_of_injective]
  · simp
  · intro j₁ j₂ h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

/-- The auxiliary graph $G_f^c$ constructed from `(G, c)` and `f : V → ℕ`. Within each vertex `u`,
`S_u` and `T_u` form a complete bipartite graph; across distinct vertices `u ≠ v`, `u_j` and `v_j`
are adjacent whenever `uv ∈ E(G)` has colour `j`. -/
def colorFactorGraph (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    SimpleGraph (ColorFactorVert G c f) where
  Adj
    | .inl p, .inl q => ∃ h : G.Adj p.1 q.1, p.2.1 = q.2.1 ∧ c ⟨s(p.1, q.1), h⟩ = p.2.1
    | .inl p, .inr q => p.1 = q.1
    | .inr p, .inl q => p.1 = q.1
    | .inr _, .inr _ => False
  symm.symm := by
    rintro (p | p) (q | q) h
    · obtain ⟨hadj, hcol, hc⟩ := h
      refine ⟨hadj.symm, hcol.symm, ?_⟩
      have hsym : (⟨s(q.1, p.1), hadj.symm⟩ : G.edgeSet) = ⟨s(p.1, q.1), hadj⟩ :=
        Subtype.ext (Sym2.eq_swap)
      rw [hsym, hc, hcol]
    · exact h.symm
    · exact h.symm
    · exact h.elim
  loopless.irrefl := by
    rintro (p | p) h
    · obtain ⟨hadj, -⟩ := h
      exact G.loopless.irrefl p.1 hadj
    · exact h

@[simp, grind =]
theorem colorFactorGraph_adj_inl_inl (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (p q : Σ u : V, colorNeighborhood G c u) :
    (colorFactorGraph G c f).Adj (.inl p) (.inl q) ↔
      ∃ h : G.Adj p.1 q.1, p.2.1 = q.2.1 ∧ c ⟨s(p.1, q.1), h⟩ = p.2.1 := Iff.rfl

@[simp, grind =]
theorem colorFactorGraph_adj_inl_inr (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (p : Σ u : V, colorNeighborhood G c u) (q : Σ u : V, Fin (colorDegree G c u - f u)) :
    (colorFactorGraph G c f).Adj (.inl p) (.inr q) ↔ p.1 = q.1 := Iff.rfl

@[simp, grind =]
theorem colorFactorGraph_adj_inr_inl (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (p : Σ u : V, Fin (colorDegree G c u - f u)) (q : Σ u : V, colorNeighborhood G c u) :
    (colorFactorGraph G c f).Adj (.inr p) (.inl q) ↔ p.1 = q.1 := Iff.rfl

@[simp]
theorem colorFactorGraph_adj_inr_inr (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (p q : Σ u : V, Fin (colorDegree G c u - f u)) :
    ¬ (colorFactorGraph G c f).Adj (.inr p) (.inr q) := not_false

/-- Equivalence between the existence of a properly coloured `f`-factor in `(G, c)` and the
feasibility condition `∀ u, f u ≤ colorDegree G c u` together with a `1`-factor
(`IsPerfectMatching`) in the auxiliary graph $G_f^c$. -/
theorem hasProperlyColoredFFactor_iff_exists_isPerfectMatching [Finite V]
    (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    HasProperlyColoredFFactor G c f ↔
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∃ M : (colorFactorGraph G c f).Subgraph, M.IsPerfectMatching := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun u ↦ le_colorDegree_of_isProperlyColoredFFactor hF u, ?_⟩
    rcases hF with ⟨hFF, hcol⟩
    have hFF' := isFFactor_iff.mp hFF
    let usedSet (u : V) : Finset (colorNeighborhood G c u) :=
      (F.neighborFinset u).attach.image fun w ↦
        ⟨c ⟨s(u, w.1), hFF'.1 ((F.mem_neighborFinset u w.1).mp w.2)⟩,
          ⟨w.1, hFF'.1 ((F.mem_neighborFinset u w.1).mp w.2), rfl⟩⟩
    have hused_card : ∀ u, (usedSet u).card = f u := by
      intro u
      rw [Finset.card_image_of_injective, Finset.card_attach, F.card_neighborFinset_eq_degree,
        ← F.ncard_neighborSet, hFF'.2 u]
      intro w₁ w₂ heq
      have hw₁' : F.Adj u w₁.1 := (F.mem_neighborFinset u w₁.1).mp w₁.2
      have hw₂' : F.Adj u w₂.1 := (F.mem_neighborFinset u w₂.1).mp w₂.2
      exact Subtype.ext (hcol u w₁.1 w₂.1 hw₁' hw₂' (hFF'.1 hw₁') (hFF'.1 hw₂')
        (congrArg Subtype.val heq))
    have hfinN : ∀ u, Fintype (colorNeighborhood G c u) := fun u ↦
      (finite_colorNeighborhood G c u).fintype
    let unusedSet (u : V) : Finset (colorNeighborhood G c u) := Finset.univ \ usedSet u
    have hunused_card : ∀ u, (unusedSet u).card = colorDegree G c u - f u := by
      intro u
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hused_card u,
        colorDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let unusedEquiv (u : V) : unusedSet u ≃ Fin (colorDegree G c u - f u) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hunused_card u)
    let M : (colorFactorGraph G c f).Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦ match x, y with
          | .inl p, .inl q =>
            ∃ (hFadj : F.Adj p.1 q.1),
              c ⟨s(p.1, q.1), hFF'.1 hFadj⟩ = p.2.1 ∧ p.2.1 = q.2.1
          | .inl p, .inr q =>
            ∃ (hpq : p.1 = q.1) (hu : p.2 ∈ unusedSet p.1),
              unusedEquiv p.1 ⟨p.2, hu⟩ = hpq ▸ q.2
          | .inr p, .inl q =>
            ∃ (hpq : q.1 = p.1) (hu : q.2 ∈ unusedSet q.1),
              unusedEquiv q.1 ⟨q.2, hu⟩ = hpq ▸ p.2
          | .inr _, .inr _ => False
        adj_sub := by
          rintro (p | p) (q | q) h
          · obtain ⟨hFadj, hc, hcol⟩ := h
            exact ⟨hFF'.1 hFadj, hcol, hc⟩
          · obtain ⟨hpq, -⟩ := h; exact hpq
          · obtain ⟨hpq, -⟩ := h; exact hpq.symm
          · exact h.elim
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := by
          intro x y h
          rcases x with p | p <;> rcases y with q | q
          · obtain ⟨hFadj, hc, hcol⟩ := h
            refine ⟨hFadj.symm, ?_, hcol.symm⟩
            have hsym : (⟨s(q.1, p.1), hFF'.1 hFadj.symm⟩ : G.edgeSet) =
                ⟨s(p.1, q.1), hFF'.1 hFadj⟩ := Subtype.ext Sym2.eq_swap
            rw [hsym, hc, hcol]
          · exact h
          · exact h
          · exact h.elim }
    refine ⟨M, ?_, Subgraph.isSpanning_iff.mpr rfl⟩
    rintro (p | p) _
    · by_cases hp : p.2 ∈ usedSet p.1
      · obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hp
        have hwF : F.Adj p.1 w.1 := (F.mem_neighborFinset p.1 w.1).mp w.2
        have hcw' : c ⟨s(p.1, w.1), hFF'.1 hwF⟩ = p.2.1 := congrArg Subtype.val hcw
        let q : Σ u : V, colorNeighborhood G c u :=
          ⟨w.1, ⟨c ⟨s(p.1, w.1), hFF'.1 hwF⟩,
            ⟨p.1, (hFF'.1 hwF).symm, congrArg c (Subtype.ext Sym2.eq_swap)⟩⟩⟩
        refine ⟨.inl q, ⟨hwF, hcw', hcw'.symm⟩, ?_⟩
        rintro (q' | q') hq'
        · obtain ⟨hw'F, hcw'', hcol'⟩ := hq'
          have hw_eq : w.1 = q'.1 := hcol p.1 w.1 q'.1 hwF hw'F (hFF'.1 hwF) (hFF'.1 hw'F)
            (hcw'.trans hcw''.symm)
          rcases q' with ⟨v', i'⟩
          dsimp only at hw_eq hcw'' hcol'
          subst hw_eq
          refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
          exact hcol'.symm.trans hcw'.symm
        · obtain ⟨_, hu, -⟩ := hq'
          exact absurd hp (Finset.mem_sdiff.mp hu).2
      · have hu : p.2 ∈ unusedSet p.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩
        let j := unusedEquiv p.1 ⟨p.2, hu⟩
        refine ⟨.inr ⟨p.1, j⟩, ⟨rfl, hu, rfl⟩, ?_⟩
        rintro (q' | q') hq'
        · obtain ⟨hw'F, hcw', -⟩ := hq'
          have hmem : p.2 ∈ usedSet p.1 := Finset.mem_image.mpr
            ⟨⟨q'.1, (F.mem_neighborFinset p.1 q'.1).mpr hw'F⟩, Finset.mem_attach _ _,
              Subtype.ext hcw'⟩
          exact absurd hmem hp
        · obtain ⟨hpq, _, hj⟩ := hq'
          rcases q' with ⟨v, j'⟩
          dsimp only at hpq hj
          subst hpq
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj.symm))
    · let i := (unusedEquiv p.1).symm p.2
      refine ⟨.inl ⟨p.1, i.1⟩, ⟨rfl, i.2, (unusedEquiv p.1).apply_symm_apply p.2⟩, ?_⟩
      rintro (q' | q') hq'
      · obtain ⟨hpq, hu, hj⟩ := hq'
        rcases q' with ⟨v, i'⟩
        dsimp only at hpq hj
        subst hpq
        have hi_eq : (⟨i', hu⟩ : unusedSet p.1) = i :=
          (unusedEquiv p.1).injective (hj.trans ((unusedEquiv p.1).apply_symm_apply p.2).symm)
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Subtype.val hi_eq)))
      · exact hq'.elim
  · rintro ⟨hle, M, hM⟩
    let F : SimpleGraph V :=
      { Adj := fun u v ↦ ∃ (h : G.Adj u v) (i : colorNeighborhood G c u)
          (j : colorNeighborhood G c v), M.Adj (.inl ⟨u, i⟩) (.inl ⟨v, j⟩)
        symm.symm := fun u v ⟨h, i, j, hadj⟩ ↦ ⟨h.symm, j, i, hadj.symm⟩
        loopless.irrefl := fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h }
    refine ⟨F, ?_, ?_⟩
    · rw [isFFactor_iff]
      refine ⟨fun u v ⟨h, _⟩ ↦ h, fun u ↦ ?_⟩
      have hfinS : Fintype (colorNeighborhood G c u) := (finite_colorNeighborhood G c u).fintype
      let partner (i : colorNeighborhood G c u) : ColorFactorVert G c f :=
        (hM.1 (hM.2 (.inl ⟨u, i⟩))).choose
      have hpartner_adj : ∀ i, M.Adj (.inl ⟨u, i⟩) (partner i) := fun i ↦
        (hM.1 (hM.2 (.inl ⟨u, i⟩))).choose_spec.1
      have hpartner_inj : Function.Injective partner := by
        intro i₁ i₂ heq
        have huniq := (hM.1 (hM.2 (partner i₁))).choose_spec.2
        have h_eq : (.inl ⟨u, i₁⟩ : ColorFactorVert G c f) = .inl ⟨u, i₂⟩ :=
          (huniq (.inl ⟨u, i₁⟩) (hpartner_adj i₁).symm).trans
            (huniq (.inl ⟨u, i₂⟩) (heq ▸ (hpartner_adj i₂).symm)).symm
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h_eq)).2
      let matchedToT : Finset (colorNeighborhood G c u) :=
        Finset.univ.filter fun i ↦ ∃ j : Fin (colorDegree G c u - f u),
          partner i = .inr ⟨u, j⟩
      have hmatchedToT_card : matchedToT.card = colorDegree G c u - f u := by
        let toFin (x : matchedToT) : Fin (colorDegree G c u - f u) :=
          (Finset.mem_filter.mp x.2).2.choose
        have htoFin_spec : ∀ x : matchedToT, partner x.1 = .inr ⟨u, toFin x⟩ := fun x ↦
          (Finset.mem_filter.mp x.2).2.choose_spec
        have htoFin_bij : Function.Bijective toFin := by
          refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hpartner_inj ((htoFin_spec x₁).trans
            ((congrArg (fun j ↦ (.inr ⟨u, j⟩ : ColorFactorVert G c f)) h).trans
              (htoFin_spec x₂).symm))), fun j ↦ ?_⟩
          obtain ⟨y, hyM, _⟩ := hM.1 (hM.2 (.inr ⟨u, j⟩))
          have hyG := M.adj_sub hyM
          rcases y with p | p
          · rcases p with ⟨v, i⟩
            dsimp only [colorFactorGraph] at hyG
            subst hyG
            have hp_eq : partner i = .inr ⟨u, j⟩ :=
              ((hM.1 (hM.2 (.inl ⟨u, i⟩))).choose_spec.2 (.inr ⟨u, j⟩) hyM.symm).symm
            have hmem : i ∈ matchedToT :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hp_eq⟩⟩
            refine ⟨⟨i, hmem⟩, ?_⟩
            have hspec := htoFin_spec ⟨i, hmem⟩
            rw [hp_eq] at hspec
            exact (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hspec)).2).symm
          · exact hyG.elim
        rw [← Fintype.card_coe, Fintype.card_of_bijective htoFin_bij, Fintype.card_fin]
      let matchedToOther : Finset (colorNeighborhood G c u) := Finset.univ \ matchedToT
      have hmatchedToOther_card : matchedToOther.card = f u := by
        have hcd : Fintype.card (colorNeighborhood G c u) = colorDegree G c u := by
          rw [colorDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hmatchedToT_card, hcd]
        have := hle u
        omega
      let toNeigh (x : matchedToOther) : F.neighborFinset u :=
        match hp_eq : partner x.1 with
        | .inl ⟨w, j⟩ =>
          have hpG : (colorFactorGraph G c f).Adj (.inl ⟨u, x.1⟩) (.inl ⟨w, j⟩) :=
            hp_eq ▸ M.adj_sub (hpartner_adj x.1)
          ⟨w, (F.mem_neighborFinset u w).mpr ⟨hpG.1, x.1, j, hp_eq ▸ hpartner_adj x.1⟩⟩
        | .inr ⟨v, j⟩ =>
          False.elim <| by
            have hnotT := (Finset.mem_sdiff.mp x.2).2
            have hpG : (colorFactorGraph G c f).Adj (.inl ⟨u, x.1⟩) (.inr ⟨v, j⟩) :=
              hp_eq ▸ M.adj_sub (hpartner_adj x.1)
            dsimp only [colorFactorGraph] at hpG
            subst hpG
            exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, ⟨j, hp_eq⟩⟩)
      have htoNeigh_val : ∀ (x : matchedToOther) (w : V) (j : colorNeighborhood G c w),
          partner x.1 = .inl ⟨w, j⟩ → (toNeigh x).1 = w := by
        intro x w j hp_eq
        dsimp only [toNeigh]
        split
        · rename_i w' j' hw'
          have hinj := Sum.inl.inj (hp_eq.symm.trans hw')
          exact congrArg Sigma.fst hinj.symm
        · rename_i v' j' hv'
          have hcontra : (.inl ⟨w, j⟩ : ColorFactorVert G c f) = .inr ⟨v', j'⟩ :=
            hp_eq.symm.trans hv'
          cases hcontra
      have htoNeigh_bij : Function.Bijective toNeigh := by
        refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
        · have hw_eq : (toNeigh x₁).1 = (toNeigh x₂).1 := congrArg Subtype.val h
          have hp₁ := M.adj_sub (hpartner_adj x₁.1)
          have hp₂ := M.adj_sub (hpartner_adj x₂.1)
          rcases hp₁_eq : partner x₁.1 with ⟨w₁, j₁⟩ | ⟨v₁, j₁⟩
          · rcases hp₂_eq : partner x₂.1 with ⟨w₂, j₂⟩ | ⟨v₂, j₂⟩
            · have hw12 : w₁ = w₂ :=
                (htoNeigh_val x₁ w₁ j₁ hp₁_eq).symm.trans
                  (hw_eq.trans (htoNeigh_val x₂ w₂ j₂ hp₂_eq))
              subst hw12
              rw [hp₁_eq] at hp₁; rw [hp₂_eq] at hp₂
              obtain ⟨hadj₁, hcol₁, hc₁⟩ := hp₁
              obtain ⟨hadj₂, hcol₂, hc₂⟩ := hp₂
              have hj12 : j₁ = j₂ :=
                Subtype.ext (hcol₁.symm.trans (hc₁.symm.trans (hc₂.trans hcol₂)))
              subst hj12
              exact Subtype.ext (hpartner_inj (hp₁_eq.trans hp₂_eq.symm))
            · exfalso
              have hnotT := (Finset.mem_sdiff.mp x₂.2).2
              rw [hp₂_eq] at hp₂; dsimp only [colorFactorGraph] at hp₂; subst hp₂
              exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₂, hp₂_eq⟩⟩)
          · exfalso
            have hnotT := (Finset.mem_sdiff.mp x₁.2).2
            rw [hp₁_eq] at hp₁; dsimp only [colorFactorGraph] at hp₁; subst hp₁
            exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₁, hp₁_eq⟩⟩)
        · obtain ⟨hadj, i, j, hiM⟩ := (F.mem_neighborFinset u w).mp hw
          have hp_eq : partner i = .inl ⟨w, j⟩ :=
            ((hM.1 (hM.2 (.inl ⟨u, i⟩))).choose_spec.2 (.inl ⟨w, j⟩) hiM).symm
          have hmem : i ∈ matchedToOther := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hT ↦ ?_⟩
            obtain ⟨j', hj'⟩ := (Finset.mem_filter.mp hT).2
            rw [hp_eq] at hj'; cases hj'
          exact ⟨⟨i, hmem⟩, Subtype.ext (htoNeigh_val ⟨i, hmem⟩ w j hp_eq)⟩
      rw [F.ncard_neighborSet, ← F.card_neighborFinset_eq_degree, ← Fintype.card_coe,
        ← Fintype.card_of_bijective htoNeigh_bij, Fintype.card_coe, hmatchedToOther_card]
    · intro u w₁ w₂ ⟨h₁, i₁, j₁, hM₁⟩ ⟨h₂, i₂, j₂, hM₂⟩ _ _ hceq
      have hG₁ := M.adj_sub hM₁
      have hG₂ := M.adj_sub hM₂
      obtain ⟨_, _, hc₁⟩ := hG₁
      obtain ⟨_, _, hc₂⟩ := hG₂
      have hi_eq : i₁ = i₂ := Subtype.ext (hc₁.symm.trans (hceq.trans hc₂))
      subst hi_eq
      have huniq := (hM.1 (hM.2 (.inl ⟨u, i₁⟩))).choose_spec.2 (.inl ⟨w₁, j₁⟩) hM₁
      have huniq₂ := (hM.1 (hM.2 (.inl ⟨u, i₁⟩))).choose_spec.2 (.inl ⟨w₂, j₂⟩) hM₂
      have hpair := huniq.trans huniq₂.symm
      exact congrArg Sigma.fst (Sum.inl.inj hpair)

end AuxiliaryGraph

/-! ### Section 4: Palette Systems $\mathcal{S} = (S, T, W)$ and Vertex Subsets $X_{\mathcal{S}}$ -/

section PaletteSystem

variable {V κ : Type*}

/-- The maximum target degree $\hat{f} = \max_{v \in V(G)} f(v)$ (`0` when `V` is empty). -/
def maxTarget [Fintype V] (f : V → ℕ) : ℕ :=
  Finset.univ.sup f

lemma maxTarget_def [Fintype V] (f : V → ℕ) : maxTarget f = Finset.univ.sup f := rfl

/-- Every vertex's target degree is bounded by `maxTarget f`. -/
theorem le_maxTarget [Fintype V] (f : V → ℕ) (v : V) : f v ≤ maxTarget f :=
  Finset.le_sup (Finset.mem_univ v)

/-- The family $\mathcal{C}_0 = \bigcup_{0 \le i \le \hat{f}-2} \binom{\kappa}{i}$ of colour
subsets of cardinality at most $\hat{f} - 2$. -/
def cZero (κ : Type*) (fHat : ℕ) : Set (Finset κ) :=
  {A : Finset κ | A.card + 2 ≤ fHat}

/-- The family $\mathcal{C}_1 = \bigcup_{1 \le i \le \hat{f}-1} \binom{\kappa}{i}$ of nonempty
colour subsets of cardinality at most $\hat{f} - 1$. -/
def cOne (κ : Type*) (fHat : ℕ) : Set (Finset κ) :=
  {A : Finset κ | 1 ≤ A.card ∧ A.card + 1 ≤ fHat}

@[simp, grind =]
theorem mem_cZero_iff {κ : Type*} {fHat : ℕ} {A : Finset κ} :
    A ∈ cZero κ fHat ↔ A.card + 2 ≤ fHat := Iff.rfl

@[simp, grind =]
theorem mem_cOne_iff {κ : Type*} {fHat : ℕ} {A : Finset κ} :
    A ∈ cOne κ fHat ↔ 1 ≤ A.card ∧ A.card + 1 ≤ fHat := Iff.rfl

/-- A **palette system** $\mathcal{S} = (S, T, W)$ of an edge-coloured graph `(G, c)` with target
function `f : V → ℕ`: pairwise disjoint vertex sets $S$, $T = \bigsqcup_{A \in \mathcal{C}_0} T^A$,
and $W = \bigsqcup_{A \in \mathcal{C}_1} W^A$. -/
@[ext]
structure PaletteSystem (G : SimpleGraph V) [Fintype V] (c : G.EdgeLabeling κ) (f : V → ℕ) where
  /-- The set `S ⊆ V(G)` whose entire colour neighbourhood `S_u` is deleted. -/
  S : Finset V
  /-- The family `{T^A | A ∈ 𝒞₀}` of pairwise disjoint subsets of `V(G)`. -/
  TPart : Finset κ → Finset V
  /-- The family `{W^A | A ∈ 𝒞₁}` of pairwise disjoint subsets of `V(G)`. -/
  WPart : Finset κ → Finset V
  /-- `TPart A` is supported on `𝒞₀`. -/
  TPart_eq_empty_of_notMem : ∀ A, A ∉ cZero κ (maxTarget f) → TPart A = ∅
  /-- `WPart A` is supported on `𝒞₁`. -/
  WPart_eq_empty_of_notMem : ∀ A, A ∉ cOne κ (maxTarget f) → WPart A = ∅
  /-- The sets `T^A` are pairwise disjoint across `A ∈ 𝒞₀`. -/
  pairwiseDisjoint_TPart : (cZero κ (maxTarget f)).PairwiseDisjoint TPart
  /-- The sets `W^A` are pairwise disjoint across `A ∈ 𝒞₁`. -/
  pairwiseDisjoint_WPart : (cOne κ (maxTarget f)).PairwiseDisjoint WPart
  /-- `S` is disjoint from every `T^A`. -/
  disjoint_S_TPart : ∀ A, Disjoint S (TPart A)
  /-- `S` is disjoint from every `W^A`. -/
  disjoint_S_WPart : ∀ A, Disjoint S (WPart A)
  /-- Every `T^A` is disjoint from every `W^B`. -/
  disjoint_TPart_WPart : ∀ A B, Disjoint (TPart A) (WPart B)

namespace PaletteSystem

variable {G : SimpleGraph V} [Fintype V] {c : G.EdgeLabeling κ} {f : V → ℕ}

/-- The vertex subset $X_S = \bigcup_{u \in S} S_u \subseteq V(G_f^c)$. -/
def setS (𝒮 : PaletteSystem G c f) : Set (ColorFactorVert G c f) :=
  {x | ∃ u ∈ 𝒮.S, x ∈ partS G c f u}

/-- The vertex subset $X_T = \bigcup_{A \in \mathcal{C}_0} \bigcup_{u \in T^A}
(T_u \cup \{u_i \mid i \in A\}) \subseteq V(G_f^c)$. -/
def setT (𝒮 : PaletteSystem G c f) : Set (ColorFactorVert G c f) :=
  {x | ∃ A, ∃ u ∈ 𝒮.TPart A,
    x ∈ partT G c f u ∨ ∃ i : colorNeighborhood G c u, i.1 ∈ A ∧ x = .inl ⟨u, i⟩}

/-- The vertex subset $X_W = \bigcup_{A \in \mathcal{C}_1} \bigcup_{u \in W^A}
\{u_i \mid i \in A\} \subseteq V(G_f^c)$. -/
def setW (𝒮 : PaletteSystem G c f) : Set (ColorFactorVert G c f) :=
  {x | ∃ A, ∃ u ∈ 𝒮.WPart A, ∃ i : colorNeighborhood G c u, i.1 ∈ A ∧ x = .inl ⟨u, i⟩}

/-- The deleted vertex set $X_{\mathcal{S}} = X_S \cup X_T \cup X_W \subseteq V(G_f^c)$ induced by
a palette system $\mathcal{S}$. -/
def toSet (𝒮 : PaletteSystem G c f) : Set (ColorFactorVert G c f) :=
  𝒮.setS ∪ 𝒮.setT ∪ 𝒮.setW

/-- Characterization of `.inl ⟨u, i⟩ ∈ 𝒮.toSet`. -/
@[simp]
theorem inl_mem_toSet_iff (𝒮 : PaletteSystem G c f) (u : V) (i : colorNeighborhood G c u) :
    (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ 𝒮.toSet ↔
      u ∈ 𝒮.S ∨ (∃ A, u ∈ 𝒮.TPart A ∧ i.1 ∈ A) ∨ (∃ A, u ∈ 𝒮.WPart A ∧ i.1 ∈ A) := by
  simp only [toSet, setS, setT, setW, Set.mem_union, Set.mem_ofPred_eq, inl_mem_partS_iff,
    inl_notMem_partT, false_or, Sum.inl.injEq, Sigma.mk.injEq]
  constructor
  · rintro ((⟨v, hvS, rfl⟩ | ⟨A, v, hvT, i', hi', rfl, heq⟩) | ⟨A, v, hvW, i', hi', rfl, heq⟩)
    · exact Or.inl hvS
    · obtain rfl := eq_of_heq heq; exact Or.inr (Or.inl ⟨A, hvT, hi'⟩)
    · obtain rfl := eq_of_heq heq; exact Or.inr (Or.inr ⟨A, hvW, hi'⟩)
  · rintro (huS | ⟨A, huT, hiA⟩ | ⟨A, huW, hiA⟩)
    · exact Or.inl (Or.inl ⟨u, huS, rfl⟩)
    · exact Or.inl (Or.inr ⟨A, u, huT, i, hiA, rfl, HEq.rfl⟩)
    · exact Or.inr ⟨A, u, huW, i, hiA, rfl, HEq.rfl⟩

/-- Characterization of `.inr ⟨u, j⟩ ∈ 𝒮.toSet`. -/
@[simp]
theorem inr_mem_toSet_iff (𝒮 : PaletteSystem G c f) (u : V) (j : Fin (colorDegree G c u - f u)) :
    (.inr ⟨u, j⟩ : ColorFactorVert G c f) ∈ 𝒮.toSet ↔ ∃ A, u ∈ 𝒮.TPart A := by
  simp only [toSet, setS, setT, setW, Set.mem_union, Set.mem_ofPred_eq, inr_notMem_partS,
    inr_mem_partT_iff]
  constructor
  · rintro ((⟨_, _, h⟩ | ⟨A, v, hvT, rfl | ⟨_, _, h⟩⟩) | ⟨_, _, _, _, _, h⟩)
    · exact h.elim
    · exact ⟨A, hvT⟩
    · cases h
    · cases h
  · rintro ⟨A, huT⟩
    exact Or.inl (Or.inr ⟨A, u, huT, Or.inl rfl⟩)

/-- The empty palette system `(∅, ∅, ∅)` has empty vertex set `X_𝒮 = ∅`. -/
def empty (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    PaletteSystem G c f where
  S := ∅
  TPart := fun _ ↦ ∅
  WPart := fun _ ↦ ∅
  TPart_eq_empty_of_notMem := fun _ _ ↦ rfl
  WPart_eq_empty_of_notMem := fun _ _ ↦ rfl
  pairwiseDisjoint_TPart := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _
  pairwiseDisjoint_WPart := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _
  disjoint_S_TPart := fun _ ↦ Finset.disjoint_empty_left _
  disjoint_S_WPart := fun _ ↦ Finset.disjoint_empty_left _
  disjoint_TPart_WPart := fun _ _ ↦ Finset.disjoint_empty_left _

@[simp]
theorem toSet_empty (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    (empty G c f).toSet = ∅ := by
  ext (⟨u, i⟩ | ⟨u, j⟩) <;> simp [empty]

end PaletteSystem

end PaletteSystem

end Papers.arxiv_2311_09042
