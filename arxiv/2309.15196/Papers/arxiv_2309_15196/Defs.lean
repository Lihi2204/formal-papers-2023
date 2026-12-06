module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Sierpiński Product of Graphs and Sierpiński Metric Dimensions

This module formalizes Section 1 of Henning, Klavžar,
and Yero (`arXiv:2309.15196v1`) on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Sierpiński product $G \otimes_f H$**: `sierpinskiProd`, adjacency APIs, decidability,
   isomorphism congruence `sierpinskiProdCongr`, connecting edges `IsConnectingEdge` and
   connecting vertices `IsConnectingVertex`, uniqueness of connecting edges between distinct
   second-factor layers, neighborhood and degree formulas, the induced second-factor layer
   `sierpinskiLayer` with canonical embedding `sierpinskiLayerEmbedding` and isomorphism
   `sierpinskiLayerIso`, spanning inclusion into the Cartesian (box) product for constant maps,
   and the generalized Sierpiński specialization `generalizedSierpinskiGraph`.
2. **Sierpiński metric dimensions**: `sierpinskiMetricDim` ($\dim_{\mathrm{S}}(G, H)$) and upper
   Sierpiński metric dimension `upperSierpinskiMetricDim` ($\mathrm{Dim}_{\mathrm{S}}(G, H)$),
   together with extremal bounds, attainment on finite/nonempty function spaces, and
   graph-isomorphism invariance.
3. **Sharpness of product inclusions**: concrete non-inclusion witness into the Cartesian product
   when $f$ is non-constant (`not_sierpinskiProd_id_le_boxProd_fin_two`).

## Main declarations

* `Papers.arxiv_2309_15196.sierpinskiProd`,
  `Papers.arxiv_2309_15196.sierpinskiProdCongr`,
  `Papers.arxiv_2309_15196.IsConnectingEdge`,
  `Papers.arxiv_2309_15196.IsConnectingVertex`,
  `Papers.arxiv_2309_15196.neighborSet_sierpinskiProd`,
  `Papers.arxiv_2309_15196.ncard_neighborSet_sierpinskiProd`,
  `Papers.arxiv_2309_15196.degree_sierpinskiProd`.
* `Papers.arxiv_2309_15196.sierpinskiLayerEmbedding`,
  `Papers.arxiv_2309_15196.sierpinskiLayer`,
  `Papers.arxiv_2309_15196.isInduced_sierpinskiLayer`,
  `Papers.arxiv_2309_15196.sierpinskiLayerIso`,
  `Papers.arxiv_2309_15196.sierpinskiProd_const_le_boxProd`,
  `Papers.arxiv_2309_15196.generalizedSierpinskiGraph`.
* `Papers.arxiv_2309_15196.sierpinskiMetricDim`,
  `Papers.arxiv_2309_15196.upperSierpinskiMetricDim`,
  `Papers.arxiv_2309_15196.IsNonemptyMetricGenerator`,
  `Papers.arxiv_2309_15196.nonemptyMetricDim`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_eq_of_iso`,
  `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_eq_of_iso`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_eq_of_iso`.
* `Papers.arxiv_2309_15196.not_sierpinskiProd_id_le_boxProd_fin_two`.

## Source correspondence

* Section 1 (`main.tex:101-112`): `sierpinskiProd`, `IsConnectingEdge`, `IsConnectingVertex`,
  `sierpinskiLayer`, `sierpinskiProd_const_le_boxProd`, `generalizedSierpinskiGraph`.
* Section 1.1 (`main.tex:115-124`): reuses `SimpleGraph.IsMetricGenerator` and
  `SimpleGraph.metricDim`, and provides the nonempty-resolving-set convention
  `IsNonemptyMetricGenerator` and `nonemptyMetricDim`.
* Section 1.2 (`main.tex:132-144`): `sierpinskiMetricDim` ($\dim_{\mathrm{S}}(G, H)$),
  `nonemptySierpinskiMetricDim`, and `upperSierpinskiMetricDim` ($\mathrm{Dim}_{\mathrm{S}}(G, H)$).

## Formalization Notes

* In Section 1 (`main.tex:110-111`), the introductory remark notes that a Sierpiński product can be
  viewed as a subgraph of the Cartesian, strong, or lexicographic product; the spanning inclusion
  into the Cartesian product (`sierpinskiProd_const_le_boxProd`) holds when $f$ is constant and
  fails for general $f$ (`not_sierpinskiProd_id_le_boxProd_fin_two`).
* Under the unrestricted subset convention (`SimpleGraph.IsMetricGenerator`, allowing
  $S = \emptyset$), `dim(P_1) = 0`. Under Slater's nonempty-resolving-set convention
  (`IsNonemptyMetricGenerator`), `nonemptyMetricDim` agrees with `SimpleGraph.metricDim` on all
  nontrivial graphs (`nonemptyMetricDim_eq_metricDim`) and assigns value `1` to `1`-vertex graphs
  (`nonemptyMetricDim_eq_one_of_subsingleton`).
-/

public section

namespace Papers.arxiv_2309_15196

open SimpleGraph

/-! ### 1. Sierpiński Product, Connecting Edges, and Second-Factor Layers -/

section SierpinskiProd

variable {V V' W W' : Type*}

/-- The **Sierpiński product** `sierpinskiProd G H f` (denoted $G \otimes_f H$) of simple graphs
`G` and `H` with respect to `f : V → W`: on `V × W`, two vertices `x` and `y` are adjacent if and
only if either `x.1 = y.1` and `H.Adj x.2 y.2` (a Type-1 edge within a copy of `H`), or
`G.Adj x.1 y.1`, `x.2 = f y.1`, and `y.2 = f x.1` (a Type-2 connecting edge). -/
@[expose, nolint defsWithUnderscore]
def sierpinskiProd (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩)
    (fun ⟨h1, h2, h3⟩ ↦ ⟨G.adj_symm h1, h3, h2⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ H.loopless.irrefl _ h2)
    (fun ⟨h1, _, _⟩ ↦ G.loopless.irrefl _ h1)⟩

/-- Definitional unfolding of adjacency in `sierpinskiProd`. -/
theorem sierpinskiProd_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (x y : V × W) :
    (sierpinskiProd G H f).Adj x y =
      ((x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1)) := rfl

@[simp, grind =] theorem sierpinskiProd_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {x y : V × W} :
    (sierpinskiProd G H f).Adj x y ↔
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1) := Iff.rfl

/-- Adjacency within a fixed second-factor layer `{g} × W` of `sierpinskiProd G H f` coincides
with adjacency in `H`. -/
theorem sierpinskiProd_adj_same_fst {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {g : V} {h₁ h₂ : W} :
    (sierpinskiProd G H f).Adj (g, h₁) (g, h₂) ↔ H.Adj h₁ h₂ := by simp

/-- Adjacency between vertices in distinct layers `g₁ ≠ g₂` of `sierpinskiProd G H f` reduces to
the Type-2 connecting-edge condition. -/
theorem sierpinskiProd_adj_of_ne_fst {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {g₁ g₂ : V} {h₁ h₂ : W} (hne : g₁ ≠ g₂) :
    (sierpinskiProd G H f).Adj (g₁, h₁) (g₂, h₂) ↔
      G.Adj g₁ g₂ ∧ h₁ = f g₂ ∧ h₂ = f g₁ := by
  simp [hne]

/-- Every edge `G.Adj g₁ g₂` induces the Type-2 connecting adjacency between `(g₁, f g₂)` and
`(g₂, f g₁)` in `sierpinskiProd G H f`. -/
theorem sierpinskiProd_adj_connecting {G : SimpleGraph V} (H : SimpleGraph W) (f : V → W)
    {g₁ g₂ : V} (hadj : G.Adj g₁ g₂) :
    (sierpinskiProd G H f).Adj (g₁, f g₂) (g₂, f g₁) :=
  Or.inr ⟨hadj, rfl, rfl⟩

/-- Adjacency in `sierpinskiProd G H f` is decidable when vertex equality on `V` and `W` and
factor adjacencies are decidable. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelSierpinskiProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (sierpinskiProd G H f).Adj := fun x y ↦
  inferInstanceAs <| Decidable
    ((x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1))

/-- Congruence isomorphism `sierpinskiProd G H f ≃g sierpinskiProd G' H' f'` induced by factor
isomorphisms `eG : G ≃g G'` and `eH : H ≃g H'` intertwining `f` and `f'`. -/
@[expose, nolint defsWithUnderscore]
def sierpinskiProdCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H')
    {f : V → W} {f' : V' → W'} (hf : ∀ v, f' (eG v) = eH (f v)) :
    sierpinskiProd G H f ≃g sierpinskiProd G' H' f' where
  toEquiv := eG.toEquiv.prodCongr eH.toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨g₁, h₁⟩
    rcases y with ⟨g₂, h₂⟩
    simp [eG.map_adj_iff, eH.map_adj_iff, hf, eG.injective.eq_iff, eH.injective.eq_iff]

@[simp] theorem sierpinskiProdCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H')
    {f : V → W} {f' : V' → W'} (hf : ∀ v, f' (eG v) = eH (f v)) (p : V × W) :
    sierpinskiProdCongr eG eH hf p = (eG p.1, eH p.2) := rfl

@[simp] theorem sierpinskiProdCongr_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H')
    {f : V → W} {f' : V' → W'} (hf : ∀ v, f' (eG v) = eH (f v)) (p : V' × W') :
    (sierpinskiProdCongr eG eH hf).symm p = (eG.symm p.1, eH.symm p.2) := rfl

/-- An unordered pair `e : Sym2 (V × W)` is a **connecting edge** (Type-2 edge) of
`sierpinskiProd G H f` if it is an edge of `sierpinskiProd G H f` joining vertices from distinct
copies of `H`. -/
@[nolint defsWithUnderscore]
def IsConnectingEdge (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (e : Sym2 (V × W)) : Prop :=
  ∃ x y : V × W, (sierpinskiProd G H f).Adj x y ∧ x.1 ≠ y.1 ∧ e = s(x, y)

/-- Definitional unfolding of `IsConnectingEdge`. -/
theorem isConnectingEdge_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (e : Sym2 (V × W)) :
    IsConnectingEdge G H f e ↔
      ∃ x y : V × W, (sierpinskiProd G H f).Adj x y ∧ x.1 ≠ y.1 ∧ e = s(x, y) := Iff.rfl

@[simp, grind =] theorem isConnectingEdge_mk {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {x y : V × W} :
    IsConnectingEdge G H f s(x, y) ↔ G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1 := by
  constructor
  · rintro ⟨a, b, hadj, hne, heq⟩
    have hab : G.Adj a.1 b.1 ∧ a.2 = f b.1 ∧ b.2 = f a.1 := by simpa [hne] using hadj
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact ⟨hab.1.symm, hab.2.2, hab.2.1⟩
  · rintro ⟨hadj, hx, hy⟩
    exact ⟨x, y, Or.inr ⟨hadj, hx, hy⟩, hadj.ne, rfl⟩

/-- Explicit parameterization of connecting edges as `s((g, f g'), (g', f g))` for `G.Adj g g'`. -/
theorem isConnectingEdge_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {e : Sym2 (V × W)} :
    IsConnectingEdge G H f e ↔ ∃ g g' : V, G.Adj g g' ∧ e = s((g, f g'), (g', f g)) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [isConnectingEdge_mk]
    constructor
    · rintro ⟨hadj, hx, hy⟩
      rcases x with ⟨g₁, h₁⟩; rcases y with ⟨g₂, h₂⟩
      dsimp at hx hy; subst hx; subst hy
      exact ⟨g₁, g₂, hadj, rfl⟩
    · rintro ⟨g, g', hadj, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, rfl, rfl⟩
      · exact ⟨hadj.symm, rfl, rfl⟩

/-- Every connecting edge belongs to the edge set of `sierpinskiProd G H f`. -/
theorem IsConnectingEdge.mem_edgeSet {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {e : Sym2 (V × W)} (he : IsConnectingEdge G H f e) :
    e ∈ (sierpinskiProd G H f).edgeSet := by
  obtain ⟨x, y, hadj, -, rfl⟩ := he; exact hadj

/-- Distinct second-factor copies `g₁ ≠ g₂` in `sierpinskiProd G H f` are joined by at most one
edge: any two edges between `{g₁} × W` and `{g₂} × W` have identical endpoints `(g₁, f g₂)` and
`(g₂, f g₁)`. -/
theorem subsingleton_connecting_edges_of_ne (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    {g₁ g₂ : V} (hne : g₁ ≠ g₂) :
    {e : Sym2 (V × W) |
      ∃ h₁ h₂ : W, (sierpinskiProd G H f).Adj (g₁, h₁) (g₂, h₂) ∧
        e = s((g₁, h₁), (g₂, h₂))}.Subsingleton := by
  rintro _ ⟨h₁, h₂, hadj, rfl⟩ _ ⟨h₁', h₂', hadj', rfl⟩
  rw [sierpinskiProd_adj_of_ne_fst hne] at hadj hadj'
  rw [hadj.2.1, hadj.2.2, hadj'.2.1, hadj'.2.2]

/-- A vertex `x : V × W` is a **connecting vertex** of `sierpinskiProd G H f` if it is incident
with a connecting edge of `sierpinskiProd G H f`. -/
@[nolint defsWithUnderscore]
def IsConnectingVertex (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (x : V × W) : Prop :=
  ∃ e : Sym2 (V × W), IsConnectingEdge G H f e ∧ x ∈ e

/-- Definitional unfolding of `IsConnectingVertex`. -/
theorem isConnectingVertex_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (x : V × W) :
    IsConnectingVertex G H f x ↔ ∃ e : Sym2 (V × W), IsConnectingEdge G H f e ∧ x ∈ e := Iff.rfl

@[simp, grind =]
theorem isConnectingVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} {x : V × W} :
    IsConnectingVertex G H f x ↔ ∃ g' : V, G.Adj x.1 g' ∧ x.2 = f g' := by
  rw [isConnectingVertex_def]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨g, g', hadj, rfl⟩ := isConnectingEdge_iff.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨g', hadj, rfl⟩
    · exact ⟨g, hadj.symm, rfl⟩
  · rintro ⟨g', hadj, hx⟩
    refine ⟨s((x.1, f g'), (g', f x.1)), isConnectingEdge_iff.mpr ⟨x.1, g', hadj, rfl⟩, ?_⟩
    rcases x with ⟨g, h⟩
    dsimp at hx
    subst hx
    simp

/-- Within a fixed layer `g`, the second coordinates of connecting vertices are precisely the
image `f '' G.neighborSet g`. -/
theorem setOf_isConnectingVertex_mk (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    {h : W | IsConnectingVertex G H f (g, h)} = f '' G.neighborSet g := by
  ext h
  simp [mem_neighborSet, eq_comm]

/-- Open neighborhood of a vertex `x` in `sierpinskiProd G H f`: its layer neighbors in `H`
together with all `(g', f x.1)` for neighbors `g'` of `x.1` in `G` satisfying `f g' = x.2`. -/
theorem neighborSet_sierpinskiProd (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (x : V × W) :
    (sierpinskiProd G H f).neighborSet x =
      {x.1} ×ˢ H.neighborSet x.2 ∪
        (fun g' ↦ (g', f x.1)) '' {g' ∈ G.neighborSet x.1 | f g' = x.2} := by
  ext ⟨g', h'⟩
  simp only [mem_neighborSet, sierpinskiProd_adj, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨hg, hh⟩ | ⟨hg, hx2, hh'⟩)
    · exact Or.inl ⟨hg.symm, hh⟩
    · exact Or.inr ⟨g', ⟨hg, hx2.symm⟩, rfl, hh'.symm⟩
  · rintro (⟨rfl, hh⟩ | ⟨g'', ⟨hg, hx2⟩, ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, hh⟩
    · exact Or.inr ⟨hg, hx2.symm, rfl⟩

/-- Cardinality of the neighborhood of `x` in `sierpinskiProd G H f` on finite vertex types. -/
theorem ncard_neighborSet_sierpinskiProd [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : V → W) (x : V × W) :
    ((sierpinskiProd G H f).neighborSet x).ncard =
      (H.neighborSet x.2).ncard + {g' ∈ G.neighborSet x.1 | f g' = x.2}.ncard := by
  rw [neighborSet_sierpinskiProd]
  have hdisj : Disjoint ({x.1} ×ˢ H.neighborSet x.2 : Set (V × W))
      ((fun g' ↦ (g', f x.1)) '' {g' ∈ G.neighborSet x.1 | f g' = x.2}) := by
    rw [Set.disjoint_left]
    rintro ⟨_, _⟩ ⟨rfl, _⟩ ⟨g', ⟨hg', _⟩, heq⟩
    exact hg'.ne (Prod.mk.inj heq).1.symm
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_prod,
    Set.ncard_singleton, one_mul,
    Set.ncard_image_of_injective _ (Prod.mk_left_injective (f x.1))]

/-- Exact degree formula in `sierpinskiProd G H f` on finite vertex types: the degree of `x` is
`H.degree x.2` plus the number of neighbors `g'` of `x.1` in `G` with `f g' = x.2`. -/
theorem degree_sierpinskiProd [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V × W) :
    (sierpinskiProd G H f).degree x =
      H.degree x.2 + ((G.neighborFinset x.1).filter fun g' ↦ f g' = x.2).card := by
  have hH_deg : (H.neighborSet x.2).ncard = H.degree x.2 :=
    (congrArg Set.ncard (H.coe_neighborFinset x.2).symm).trans
      ((Set.ncard_coe_finset _).trans (H.card_neighborFinset_eq_degree x.2))
  rw [← (sierpinskiProd G H f).card_neighborFinset_eq_degree x, ← Set.ncard_coe_finset,
    (sierpinskiProd G H f).coe_neighborFinset x, ncard_neighborSet_sierpinskiProd, hH_deg]
  have hset : ({g' ∈ G.neighborSet x.1 | f g' = x.2} : Set V) =
      (((G.neighborFinset x.1).filter fun g' ↦ f g' = x.2 : Finset V) : Set V) := by
    ext g'
    simp
  rw [hset, Set.ncard_coe_finset]

/-- Canonical induced graph embedding `h ↦ (g, h)` of the second factor `H` onto the layer `gH`
inside `sierpinskiProd G H f`. -/
@[expose, nolint defsWithUnderscore]
def sierpinskiLayerEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    H ↪g sierpinskiProd G H f where
  toFun := Prod.mk g
  inj' := Prod.mk_right_injective g
  map_rel_iff' := sierpinskiProd_adj_same_fst

@[simp] theorem sierpinskiLayerEmbedding_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (g : V) (h : W) :
    sierpinskiLayerEmbedding G H f g h = (g, h) := rfl

/-- The **second-factor layer** `gH` of `sierpinskiProd G H f` corresponding to `g : V`, defined
as the induced subgraph on `{x : V × W | x.1 = g}`. -/
@[expose, nolint defsWithUnderscore]
def sierpinskiLayer (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    (sierpinskiProd G H f).Subgraph :=
  (⊤ : (sierpinskiProd G H f).Subgraph).induce {x | x.1 = g}

/-- Definitional unfolding of `sierpinskiLayer`. -/
theorem sierpinskiLayer_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    sierpinskiLayer G H f g =
      (⊤ : (sierpinskiProd G H f).Subgraph).induce {x | x.1 = g} := rfl

@[simp, grind =] theorem mem_verts_sierpinskiLayer {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {x : V × W} :
    x ∈ (sierpinskiLayer G H f g).verts ↔ x.1 = g := Iff.rfl

@[simp, grind =] theorem sierpinskiLayer_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {x y : V × W} :
    (sierpinskiLayer G H f g).Adj x y ↔ x.1 = g ∧ y.1 = g ∧ H.Adj x.2 y.2 := by
  simp only [sierpinskiLayer, Subgraph.induce_adj, Set.mem_ofPred_eq, Subgraph.top_adj,
    sierpinskiProd_adj]
  constructor
  · rintro ⟨rfl, hy, ⟨_, hh⟩ | ⟨hadj, _, _⟩⟩
    · exact ⟨rfl, hy, hh⟩
    · exact (hadj.ne hy.symm).elim
  · rintro ⟨hx, hy, hh⟩
    exact ⟨hx, hy, Or.inl ⟨hx.trans hy.symm, hh⟩⟩

/-- Every second-factor layer `sierpinskiLayer G H f g` is an induced subgraph of
`sierpinskiProd G H f`. -/
theorem isInduced_sierpinskiLayer (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    (sierpinskiLayer G H f g).IsInduced :=
  Subgraph.isInduced_iff_exists_eq_induce_top _ |>.mpr ⟨{x | x.1 = g}, rfl⟩

/-- Canonical graph isomorphism `(sierpinskiLayer G H f g).coe ≃g H` identifying the layer `gH`
with `H`. -/
@[expose, nolint defsWithUnderscore]
def sierpinskiLayerIso (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    (sierpinskiLayer G H f g).coe ≃g H where
  toFun x := x.1.2
  invFun h := ⟨(g, h), rfl⟩
  left_inv := fun ⟨⟨g', h⟩, hg'⟩ ↦ by change g' = g at hg'; subst hg'; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨g₁, h₁⟩, hg₁⟩; rcases y with ⟨⟨g₂, h₂⟩, hg₂⟩
    change g₁ = g at hg₁; change g₂ = g at hg₂; subst hg₁; subst hg₂; simp

@[simp] theorem sierpinskiLayerIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (x : (sierpinskiLayer G H f g).verts) :
    sierpinskiLayerIso G H f g x = x.1.2 := rfl

@[simp] theorem sierpinskiLayerIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h : W) :
    (sierpinskiLayerIso G H f g).symm h = ⟨(g, h), rfl⟩ := rfl

/-- For any constant function `fun _ ↦ r`, `sierpinskiProd G H (fun _ ↦ r)` is a spanning
subgraph of the Cartesian (box) product `G □ H`. -/
theorem sierpinskiProd_const_le_boxProd (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    sierpinskiProd G H (fun _ ↦ r) ≤ G □ H := by
  intro x y hxy
  rw [boxProd_adj]
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h1, h2.trans h3.symm⟩

/-- The (first iteration of the) **generalized Sierpiński graph** of `G`, defined as the
Sierpiński product `sierpinskiProd G G id` ($G \otimes_{\mathrm{id}} G$). -/
@[expose, nolint defsWithUnderscore]
def generalizedSierpinskiGraph (G : SimpleGraph V) : SimpleGraph (V × V) :=
  sierpinskiProd G G id

/-- Definitional unfolding of `generalizedSierpinskiGraph`. -/
theorem generalizedSierpinskiGraph_def (G : SimpleGraph V) :
    generalizedSierpinskiGraph G = sierpinskiProd G G id := rfl

@[simp, grind =]
theorem generalizedSierpinskiGraph_adj {G : SimpleGraph V} {x y : V × V} :
    (generalizedSierpinskiGraph G).Adj x y ↔
      (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = y.1 ∧ y.2 = x.1) := Iff.rfl

end SierpinskiProd

/-! ### 2. Sierpiński Metric Dimension and Upper Sierpiński Metric Dimension -/

section SierpinskiMetricDimensions

variable {V V' W W' : Type*}

/-- The **Sierpiński metric dimension** `sierpinskiMetricDim G H` ($\dim_{\mathrm{S}}(G, H)$) of
graphs `G` and `H`, defined as the infimum of `(sierpinskiProd G H f).metricDim` over all
functions `f : V → W`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sierpinskiMetricDim (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim)

/-- Definitional unfolding of `sierpinskiMetricDim`. -/
theorem sierpinskiMetricDim_def (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiMetricDim G H =
      sInf (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim) := rfl

/-- The **upper Sierpiński metric dimension** `upperSierpinskiMetricDim G H`
($\mathrm{Dim}_{\mathrm{S}}(G, H)$) of graphs `G` and `H`, defined as the supremum of
`(sierpinskiProd G H f).metricDim` over all functions `f : V → W`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperSierpinskiMetricDim (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sSup (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim)

/-- Definitional unfolding of `upperSierpinskiMetricDim`. -/
theorem upperSierpinskiMetricDim_def (G : SimpleGraph V) (H : SimpleGraph W) :
    upperSierpinskiMetricDim G H =
      sSup (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim) := rfl

/-- For every function `f : V → W`, `sierpinskiMetricDim G H` is at most
`(sierpinskiProd G H f).metricDim`. -/
theorem sierpinskiMetricDim_le (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    sierpinskiMetricDim G H ≤ (sierpinskiProd G H f).metricDim :=
  Nat.sInf_le ⟨f, rfl⟩

/-- When `V → W` is nonempty, `k ≤ sierpinskiMetricDim G H` holds if and only if
`k ≤ (sierpinskiProd G H f).metricDim` for all `f : V → W`. -/
theorem le_sierpinskiMetricDim_iff [Nonempty (V → W)] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} :
    k ≤ sierpinskiMetricDim G H ↔ ∀ f : V → W, k ≤ (sierpinskiProd G H f).metricDim := by
  refine ⟨fun hk f ↦ hk.trans (sierpinskiMetricDim_le G H f), fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ :=
    Nat.sInf_mem (Set.range_nonempty fun f : V → W ↦ (sierpinskiProd G H f).metricDim)
  rw [sierpinskiMetricDim_def, ← hf]
  exact h f

/-- When `V → W` is nonempty, there exists `f : V → W` attaining `sierpinskiMetricDim G H`. -/
theorem exists_eq_sierpinskiMetricDim [Nonempty (V → W)] (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W, (sierpinskiProd G H f).metricDim = sierpinskiMetricDim G H :=
  Nat.sInf_mem (Set.range_nonempty fun f : V → W ↦ (sierpinskiProd G H f).metricDim)

/-- On finite vertex types, the set of metric dimensions of `sierpinskiProd G H f` over all
`f : V → W` is bounded above. -/
theorem bddAbove_range_metricDim_sierpinskiProd [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    BddAbove (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine ⟨Fintype.card (V × W), ?_⟩
  rintro _ ⟨f, rfl⟩
  exact (sierpinskiProd G H f).metricDim_le_card

/-- On finite vertex types, `(sierpinskiProd G H f).metricDim ≤ upperSierpinskiMetricDim G H`
for every `f : V → W`. -/
theorem le_upperSierpinskiMetricDim [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : V → W) :
    (sierpinskiProd G H f).metricDim ≤ upperSierpinskiMetricDim G H :=
  le_csSup (bddAbove_range_metricDim_sierpinskiProd G H) ⟨f, rfl⟩

/-- On finite vertex types with `Nonempty (V → W)`, `upperSierpinskiMetricDim G H ≤ k` holds if
and only if `(sierpinskiProd G H f).metricDim ≤ k` for all `f : V → W`. -/
theorem upperSierpinskiMetricDim_le_iff [Finite V] [Finite W] [Nonempty (V → W)]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    upperSierpinskiMetricDim G H ≤ k ↔ ∀ f : V → W, (sierpinskiProd G H f).metricDim ≤ k := by
  rw [upperSierpinskiMetricDim_def,
    csSup_le_iff (bddAbove_range_metricDim_sierpinskiProd G H) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- On finite vertex types with `Nonempty (V → W)`, there exists `f : V → W` attaining
`upperSierpinskiMetricDim G H`. -/
theorem exists_eq_upperSierpinskiMetricDim [Finite V] [Finite W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W, (sierpinskiProd G H f).metricDim = upperSierpinskiMetricDim G H :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_metricDim_sierpinskiProd G H)

/-- On finite vertex types with `Nonempty (V → W)`, the Sierpiński metric dimension is at most
the upper Sierpiński metric dimension. -/
theorem sierpinskiMetricDim_le_upperSierpinskiMetricDim [Finite V] [Finite W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiMetricDim G H ≤ upperSierpinskiMetricDim G H := by
  obtain ⟨f⟩ := ‹Nonempty (V → W)›
  exact (sierpinskiMetricDim_le G H f).trans (le_upperSierpinskiMetricDim G H f)

private lemma range_metricDim_sierpinskiProd_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    (Set.range fun f : V → W ↦ (sierpinskiProd G H f).metricDim) =
      (Set.range fun f' : V' → W' ↦ (sierpinskiProd G' H' f').metricDim) := by
  ext k
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v' ↦ eH (f (eG.symm v')), ?_⟩
    exact (sierpinskiProdCongr eG eH (fun v ↦ by simp)).symm.metricDim_eq
  · rintro ⟨f', rfl⟩
    refine ⟨fun v ↦ eH.symm (f' (eG v)), ?_⟩
    exact (sierpinskiProdCongr eG eH (fun v ↦ by simp)).metricDim_eq

/-- Graph isomorphisms preserve the Sierpiński metric dimension. -/
theorem sierpinskiMetricDim_eq_of_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    sierpinskiMetricDim G H = sierpinskiMetricDim G' H' :=
  congrArg sInf (range_metricDim_sierpinskiProd_eq eG eH)

/-- Graph isomorphisms preserve the upper Sierpiński metric dimension. -/
theorem upperSierpinskiMetricDim_eq_of_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    upperSierpinskiMetricDim G H = upperSierpinskiMetricDim G' H' :=
  congrArg sSup (range_metricDim_sierpinskiProd_eq eG eH)

/-- A **nonempty resolving set** (Slater 1975 convention): a nonempty vertex subset `S : Set V`
that is a `SimpleGraph.IsMetricGenerator` of `G`. -/
@[nolint defsWithUnderscore]
def IsNonemptyMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ G.IsMetricGenerator S

/-- Characterization of `IsNonemptyMetricGenerator`. -/
theorem isNonemptyMetricGenerator_iff {G : SimpleGraph V} {S : Set V} :
    IsNonemptyMetricGenerator G S ↔ S.Nonempty ∧ G.IsMetricGenerator S := Iff.rfl

/-- Graph isomorphisms preserve `IsNonemptyMetricGenerator`. -/
theorem isNonemptyMetricGenerator_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} :
    IsNonemptyMetricGenerator H (e '' S) ↔ IsNonemptyMetricGenerator G S := by
  simp [IsNonemptyMetricGenerator, e.isMetricGenerator_iff]

/-- **Nonempty-resolving-set metric dimension** `nonemptyMetricDim G` (Slater 1975 convention):
the infimum of cardinalities of nonempty finite metric generators of `G`. Built directly on
`SimpleGraph.IsMetricGenerator`, it coincides with `G.metricDim` whenever `[Nontrivial V]`
(`nonemptyMetricDim_eq_metricDim`) and assigns `1` to `1`-vertex graphs such as `P_1`
(`nonemptyMetricDim_eq_one_of_subsingleton`). -/
@[nolint defsWithUnderscore]
noncomputable def nonemptyMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsNonemptyMetricGenerator G (S : Set V)}

/-- Any nonempty finite metric generator `S` yields `nonemptyMetricDim G ≤ S.card`. -/
theorem nonemptyMetricDim_le_of_isNonemptyMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsNonemptyMetricGenerator G (S : Set V)) : nonemptyMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Every nonempty finite graph has `1 ≤ nonemptyMetricDim G`. -/
theorem one_le_nonemptyMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ nonemptyMetricDim G := by
  have := Fintype.ofFinite V
  refine le_csInf ⟨Fintype.card V, Finset.univ, rfl, Finset.univ_nonempty,
    by simpa using isMetricGenerator_univ G⟩ ?_
  rintro k ⟨S, rfl, hS, -⟩
  exact Finset.card_pos.mpr (Finset.coe_nonempty.mp hS)

/-- On any nontrivial graph, `nonemptyMetricDim G` coincides with `G.metricDim`. -/
theorem nonemptyMetricDim_eq_metricDim [Nontrivial V] (G : SimpleGraph V) :
    nonemptyMetricDim G = G.metricDim := by
  have hset :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsNonemptyMetricGenerator G (S : Set V)} =
        {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMetricGenerator (S : Set V)} := by
    ext k
    constructor
    · rintro ⟨S, rfl, -, hS⟩
      exact ⟨S, rfl, hS⟩
    · rintro ⟨S, rfl, hS⟩
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      obtain ⟨v, hv, -⟩ := hS hxy
      exact ⟨S, rfl, ⟨v, hv⟩, hS⟩
  simp only [nonemptyMetricDim, metricDim_def, hset]

/-- On any `1`-vertex (`[Nonempty V] [Subsingleton V]`) graph, `nonemptyMetricDim G = 1`. -/
theorem nonemptyMetricDim_eq_one_of_subsingleton [Finite V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : nonemptyMetricDim G = 1 := by
  refine le_antisymm ?_ (one_le_nonemptyMetricDim G)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine nonemptyMetricDim_le_of_isNonemptyMetricGenerator (S := {v₀}) ?_
  exact ⟨by simp, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩

/-- On any nonempty finite graph, `nonemptyMetricDim G = max 1 G.metricDim`. -/
theorem nonemptyMetricDim_eq_max_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    nonemptyMetricDim G = max 1 G.metricDim := by
  by_cases hnt : Nontrivial V
  · rw [nonemptyMetricDim_eq_metricDim G, max_eq_right (one_le_metricDim_of_nontrivial G)]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : G.metricDim = 0 := Nat.eq_zero_of_le_zero <|
      metricDim_le_of_isMetricGenerator (S := ∅) fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim
    rw [nonemptyMetricDim_eq_one_of_subsingleton G, hzero]
    rfl

/-- Graph isomorphisms preserve `nonemptyMetricDim`. -/
theorem nonemptyMetricDim_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    nonemptyMetricDim G = nonemptyMetricDim H := by
  have hset :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsNonemptyMetricGenerator G (S : Set V)} =
        {k : ℕ | ∃ S : Finset W, S.card = k ∧ IsNonemptyMetricGenerator H (S : Set W)} := by
    ext k
    constructor
    · rintro ⟨S, rfl, hS⟩
      classical
      refine ⟨S.image e, Finset.card_image_of_injective S e.injective, ?_⟩
      simpa [Finset.coe_image] using (isNonemptyMetricGenerator_map_iso_iff e).mpr hS
    · rintro ⟨S, rfl, hS⟩
      classical
      refine ⟨S.image e.symm, Finset.card_image_of_injective S e.symm.injective, ?_⟩
      simpa [Finset.coe_image] using (isNonemptyMetricGenerator_map_iso_iff e.symm).mpr hS
  simp only [nonemptyMetricDim, hset]

/-- The **nonempty-resolving-set Sierpiński metric dimension** `nonemptySierpinskiMetricDim G H`
(Slater 1975 convention), defined as the infimum of `nonemptyMetricDim (sierpinskiProd G H f)`
over all `f : V → W`. -/
@[nolint defsWithUnderscore]
noncomputable def nonemptySierpinskiMetricDim (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf (Set.range fun f : V → W ↦ nonemptyMetricDim (sierpinskiProd G H f))

/-- For every `f : V → W`, `nonemptySierpinskiMetricDim G H` is at most
`nonemptyMetricDim (sierpinskiProd G H f)`. -/
theorem nonemptySierpinskiMetricDim_le (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    nonemptySierpinskiMetricDim G H ≤ nonemptyMetricDim (sierpinskiProd G H f) :=
  Nat.sInf_le ⟨f, rfl⟩

/-- When `V → W` is nonempty, `k ≤ nonemptySierpinskiMetricDim G H` holds iff
`k ≤ nonemptyMetricDim (sierpinskiProd G H f)` for all `f : V → W`. -/
theorem le_nonemptySierpinskiMetricDim_iff [Nonempty (V → W)] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} :
    k ≤ nonemptySierpinskiMetricDim G H ↔
      ∀ f : V → W, k ≤ nonemptyMetricDim (sierpinskiProd G H f) :=
  ⟨fun hk f ↦ hk.trans (nonemptySierpinskiMetricDim_le G H f),
    fun hk ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨f, rfl⟩; exact hk f)⟩

/-- On nontrivial product vertex types `V × W`, `nonemptySierpinskiMetricDim G H` coincides with
`sierpinskiMetricDim G H`. -/
theorem nonemptySierpinskiMetricDim_eq [Nontrivial (V × W)] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    nonemptySierpinskiMetricDim G H = sierpinskiMetricDim G H := by
  simp only [nonemptySierpinskiMetricDim, sierpinskiMetricDim_def, nonemptyMetricDim_eq_metricDim]

/-- On `1`-vertex products (`[Finite V] [Finite W] [Nonempty V] [Nonempty W]` and
`[Subsingleton (V × W)]`), `nonemptySierpinskiMetricDim G H = 1`. -/
theorem nonemptySierpinskiMetricDim_eq_one_of_subsingleton [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] [Subsingleton (V × W)] (G : SimpleGraph V) (H : SimpleGraph W) :
    nonemptySierpinskiMetricDim G H = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    exact (nonemptySierpinskiMetricDim_le G H (fun _ ↦ w₀)).trans_eq
      (nonemptyMetricDim_eq_one_of_subsingleton _)
  · exact le_nonemptySierpinskiMetricDim_iff.mpr fun f ↦
      one_le_nonemptyMetricDim (sierpinskiProd G H f)

private lemma range_nonemptyMetricDim_sierpinskiProd_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    (Set.range fun f : V → W ↦ nonemptyMetricDim (sierpinskiProd G H f)) =
      (Set.range fun f' : V' → W' ↦ nonemptyMetricDim (sierpinskiProd G' H' f')) := by
  ext k
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v' ↦ eH (f (eG.symm v')), ?_⟩
    exact nonemptyMetricDim_eq_of_iso (sierpinskiProdCongr eG eH (fun v ↦ by simp)).symm
  · rintro ⟨f', rfl⟩
    refine ⟨fun v ↦ eH.symm (f' (eG v)), ?_⟩
    exact nonemptyMetricDim_eq_of_iso (sierpinskiProdCongr eG eH (fun v ↦ by simp))

/-- Graph isomorphisms preserve `nonemptySierpinskiMetricDim`. -/
theorem nonemptySierpinskiMetricDim_eq_of_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    nonemptySierpinskiMetricDim G H = nonemptySierpinskiMetricDim G' H' :=
  congrArg sInf (range_nonemptyMetricDim_sierpinskiProd_eq eG eH)

end SierpinskiMetricDimensions

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In `sierpinskiProd (pathGraph 2) (⊥ : SimpleGraph (Fin 2)) id`, `(0, 1)` and `(1, 0)` form a
connecting edge, demonstrating that `sierpinskiProd` is not in general a spanning subgraph of the
Cartesian (box) product `G □ H` when `f` is non-constant, showing sharpness of constant `f` in
`sierpinskiProd_const_le_boxProd`. -/
theorem not_sierpinskiProd_id_le_boxProd_fin_two :
    ¬ (sierpinskiProd (pathGraph 2) (⊥ : SimpleGraph (Fin 2)) id ≤
      pathGraph 2 □ (⊥ : SimpleGraph (Fin 2))) := by
  intro hle
  have hadj : (sierpinskiProd (pathGraph 2) (⊥ : SimpleGraph (Fin 2)) id).Adj (0, 1) (1, 0) :=
    Or.inr ⟨by decide, rfl, rfl⟩
  rcases boxProd_adj.mp (hle hadj) with ⟨_, h10⟩ | ⟨hbot, _⟩
  · exact (by decide : (1 : Fin 2) ≠ 0) h10
  · exact hbot

/-- On `pathGraph 1`, the unrestricted metric dimension is `0` while the nonempty-resolving-set
metric dimension is `1`, confirming non-collapse of `nonemptyMetricDim`. -/
theorem nonemptyMetricDim_pathGraph_one_ne_metricDim :
    nonemptyMetricDim (pathGraph 1) = 1 ∧ (pathGraph 1).metricDim = 0 :=
  ⟨nonemptyMetricDim_eq_one_of_subsingleton (pathGraph 1),
    Nat.eq_zero_of_le_zero <| metricDim_le_of_isMetricGenerator (S := ∅) fun x y hxy ↦
      (hxy (Subsingleton.elim x y)).elim⟩

end Witnesses

end Papers.arxiv_2309_15196
