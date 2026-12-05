module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ConvexSubgraph
public import Papers.arxiv_2309_15196.Defs

import Papers.arxiv_2309_15196.MetricProperties
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Geodesic Convexity of Second-Factor Layers in Sierpiński Products

This module formalizes Section 4 of Henning, Klavžar, and Yero
(`arXiv:2309.15196v1`), establishing that every second-factor layer $gH$ is a geodesically convex
subgraph of the Sierpiński product $G \otimes_f H$ under standard Lean axioms, together with
geodesic projection, metric betweenness, and sharpness witnesses:

1. **Unconditional layer convexity and isometric distance preservation**: for arbitrary simple
   graphs `G` and `H`, any function `f : V → W`, and any `g : V`, the layer
   `sierpinskiLayer G H f g` is geodesically convex (`isConvex_sierpinskiLayer`) and preserves
   shortest-path distances (`edist_sierpinskiLayer_coe`, `dist_sierpinskiLayer_coe`), its vertex
   fiber `{x | x.1 = g}` is a geodesically convex vertex set
   (`isConvexSet_sierpinskiLayer_verts`), and the same holds for layers of generalized Sierpiński
   graphs (`isConvexSet_generalizedSierpinskiGraph_layer`).
2. **Geodesic support confinement and unique layer lifting**: every geodesic walk in
   `sierpinskiProd G H f` between `(g, h)` and `(g, h')` has its walk subgraph contained in
   `sierpinskiLayer G H f g` (`toSubgraph_le_sierpinskiLayer_of_isGeodesic`), keeps first coordinate
   `g` across its support (`fst_eq_of_isGeodesic_sierpinskiProd`), and is the image under
   `sierpinskiLayerEmbedding` of a unique geodesic walk in `H` from `h` to `h'`
   (`exists_walk_sierpinskiLayer_of_isGeodesic`).
3. **Connected specialization and metric-interval betweenness**: when `G` and `H` are connected,
   `sierpinskiProd G H f` and `sierpinskiLayer G H f g` are connected with `sierpinskiLayer G H f g`
   convex (`sierpinskiLayer_connected_and_isConvex`), and any vertex `z` on the metric interval
   between `(g, h)` and `(g, h')` satisfies `z.1 = g` (`fst_eq_of_dist_add_dist_sierpinskiProd`,
   alongside the unconditional reachable `edist` form `fst_eq_of_edist_add_edist_sierpinskiProd`).
4. **First-factor sharpness and non-tree cyclic witnesses**: first-factor sections `{x | x.2 = h}`
   need not be geodesically convex (`not_isConvexSet_first_factor_sierpinskiProd`,
   `not_isConvex_induce_first_factor_sierpinskiProd`), while on the non-tree cyclic pair
   `G = cycleGraph 5`, `H = cycleGraph 4` both factors are connected, the `0`-layer is geodesically
   convex, and antipodal vertices `(0, 0)` and `(0, 2)` lie at distance `2`
   (`sierpinskiLayer_cycleGraph_five_four_witness`).

## Main declarations

* `Papers.arxiv_2309_15196.isConvex_sierpinskiLayer`,
  `Papers.arxiv_2309_15196.isConvexSet_sierpinskiLayer_verts`,
  `Papers.arxiv_2309_15196.edist_sierpinskiLayer_coe`,
  `Papers.arxiv_2309_15196.dist_sierpinskiLayer_coe`,
  `Papers.arxiv_2309_15196.isConvexSet_generalizedSierpinskiGraph_layer`.
* `Papers.arxiv_2309_15196.toSubgraph_le_sierpinskiLayer_of_isGeodesic`,
  `Papers.arxiv_2309_15196.fst_eq_of_isGeodesic_sierpinskiProd`,
  `Papers.arxiv_2309_15196.isGeodesic_map_sierpinskiLayer_iff`,
  `Papers.arxiv_2309_15196.exists_walk_sierpinskiLayer_of_isGeodesic`.
* `Papers.arxiv_2309_15196.connected_sierpinskiLayer`,
  `Papers.arxiv_2309_15196.sierpinskiLayer_connected_and_isConvex`,
  `Papers.arxiv_2309_15196.fst_eq_of_edist_add_edist_sierpinskiProd`,
  `Papers.arxiv_2309_15196.fst_eq_of_dist_add_dist_sierpinskiProd`.
* `Papers.arxiv_2309_15196.not_isConvexSet_first_factor_sierpinskiProd`,
  `Papers.arxiv_2309_15196.not_isConvex_induce_first_factor_sierpinskiProd`,
  `Papers.arxiv_2309_15196.sierpinskiLayer_cycleGraph_five_four_witness`.

## Source correspondence

* Section 4: `isConvex_sierpinskiLayer`,
  `isConvexSet_sierpinskiLayer_verts`, `edist_sierpinskiLayer_coe`,
  `dist_sierpinskiLayer_coe`, `isConvexSet_generalizedSierpinskiGraph_layer`,
  `toSubgraph_le_sierpinskiLayer_of_isGeodesic`, `fst_eq_of_isGeodesic_sierpinskiProd`,
  `isGeodesic_map_sierpinskiLayer_iff`, `exists_walk_sierpinskiLayer_of_isGeodesic`,
  `connected_sierpinskiLayer`, `sierpinskiLayer_connected_and_isConvex`,
  `fst_eq_of_edist_add_edist_sierpinskiProd`, `fst_eq_of_dist_add_dist_sierpinskiProd`,
  `not_isConvexSet_first_factor_sierpinskiProd`, `not_isConvex_induce_first_factor_sierpinskiProd`,
  `sierpinskiLayer_cycleGraph_five_four_witness`.

## Formalization Notes

* Formalization notes: `\label{thm:convex}` assumes connectedness of $G$ and $H$ so that finite
  shortest-path distances $d_X$ and $d_{gH}$ are defined on all vertex pairs. Geodesic convexity
  and isometric distance preservation of $gH$ hold unconditionally for arbitrary simple graphs `G`
  and `H` (`isConvex_sierpinskiLayer`, `edist_sierpinskiLayer_coe`, `dist_sierpinskiLayer_coe`),
  while both `G.Connected` and `H.Connected` are used in the connected specialization
  `sierpinskiLayer_connected_and_isConvex` and in the integer-distance metric-interval implication
  `fst_eq_of_dist_add_dist_sierpinskiProd`. Minor typographical omissions of $f$ in intermediate
  displayed sums of the source proof (and $|P'|$ for $|P|$ in the final display) do not affect the
  mathematical argument and are handled directly via parity-tracked walk shortening
  (`exists_walk_length_lt_of_exists_fst_ne`).
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.SimpleGraph.IsConvexSet`. -/
abbrev _root_.SimpleGraph.IsConvexSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsConvexSet G S

/-- Compatibility alias for `PaperLib.SimpleGraph.Subgraph.IsConvex`. -/
abbrev _root_.SimpleGraph.Subgraph.IsConvex {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) : Prop :=
  PaperLib.SimpleGraph.Subgraph.IsConvex H

namespace Papers.arxiv_2309_15196

open SimpleGraph
open scoped Papers.arxiv_2309_15196

/-! ### 1. Unconditional Geodesic Convexity and Isometricity of Second-Factor Layers -/

section LayerConvexity

variable {V W : Type*}

/-- Every second-factor layer `sierpinskiLayer G H f g` ($gH$) is a geodesically convex subgraph of
the Sierpiński product `sierpinskiProd G H f` ($G \otimes_f H$), unconditionally on `G` and `H`. -/
theorem isConvex_sierpinskiLayer (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V) :
    (sierpinskiLayer G H f g).IsConvex := by
  refine (isInduced_sierpinskiLayer G H f g).isConvex_of_lt_length fun u v hu hv p hex ↦ ?_
  rcases u with ⟨g₁, h⟩
  rcases v with ⟨g₂, h'⟩
  have hg₁ : g = g₁ := (mem_verts_sierpinskiLayer.mp hu).symm
  have hg₂ : g = g₂ := (mem_verts_sierpinskiLayer.mp hv).symm
  cases hg₁; cases hg₂
  obtain ⟨w, hw, hwnot⟩ := hex
  have hwne : w.1 ≠ g := fun hwg ↦ hwnot (mem_verts_sierpinskiLayer.mpr hwg)
  obtain ⟨q, hq⟩ := exists_walk_length_lt_of_exists_fst_ne p ⟨w, hw, hwne⟩
  exact ⟨q.map (sierpinskiLayerEmbedding G H f g).toHom, (Walk.length_map _ q).trans_lt hq⟩

/-- For every `g : V`, the second-factor vertex fiber `{x : V × W | x.1 = g}` is a geodesically
convex vertex set in `sierpinskiProd G H f`. -/
theorem isConvexSet_sierpinskiLayer_verts (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) :
    (sierpinskiProd G H f).IsConvexSet {x : V × W | x.1 = g} := by
  rw [SimpleGraph.IsConvexSet, isConvexSet_iff_isConvex_induce_top, ← sierpinskiLayer_def]
  exact isConvex_sierpinskiLayer G H f g

/-- Every second-factor layer `sierpinskiLayer G H f g` preserves extended shortest-path distance
isometrically in `sierpinskiProd G H f`. -/
theorem edist_sierpinskiLayer_coe (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V)
    (u v : (sierpinskiLayer G H f g).verts) :
    (sierpinskiLayer G H f g).coe.edist u v = (sierpinskiProd G H f).edist u.1 v.1 :=
  (isConvex_sierpinskiLayer G H f g).edist_coe u v

/-- Every second-factor layer `sierpinskiLayer G H f g` preserves integer shortest-path distance
isometrically in `sierpinskiProd G H f`. -/
theorem dist_sierpinskiLayer_coe (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (g : V)
    (u v : (sierpinskiLayer G H f g).verts) :
    (sierpinskiLayer G H f g).coe.dist u v = (sierpinskiProd G H f).dist u.1 v.1 :=
  (isConvex_sierpinskiLayer G H f g).dist_coe u v

/-- In the generalized Sierpiński graph `generalizedSierpinskiGraph G`
($G \otimes_{\mathrm{id}} G$), every second-factor fiber `{x : V × V | x.1 = g}` is a geodesically
convex vertex set. -/
theorem isConvexSet_generalizedSierpinskiGraph_layer (G : SimpleGraph V) (g : V) :
    (generalizedSierpinskiGraph G).IsConvexSet {x : V × V | x.1 = g} := by
  rw [generalizedSierpinskiGraph_def]
  exact isConvexSet_sierpinskiLayer_verts G G id g

end LayerConvexity

/-! ### 2. Geodesic Support Confinement and Unique Layer Geodesic Lifting -/

section GeodesicProjection

variable {V W : Type*}

/-- In any simple graph, two walks with the same endpoints and equal vertex supports are equal. -/
private lemma walk_eq_of_support_eq {α : Type*} {K : SimpleGraph α} {u v : α}
    {p₁ p₂ : K.Walk u v} (h : p₁.support = p₂.support) : p₁ = p₂ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ r₂ =>
      simp only [Walk.support_nil, Walk.support_cons, List.cons.injEq] at h
      exact absurd h.2 (Walk.support_ne_nil r₂).symm
  | @cons a b₁ c hadj₁ r₁ ih =>
    cases p₂ with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at h
      exact absurd h.2 (Walk.support_ne_nil r₁)
    | @cons _ b₂ _ hadj₂ r₂ =>
      simp only [Walk.support_cons, List.cons.injEq] at h
      have hb : b₁ = b₂ := by
        have h' := h.2
        cases r₁ <;> cases r₂ <;> exact (List.cons.inj h').1
      cases hb
      rw [ih h.2]

/-- Recursive second-coordinate projection of a walk confined to `{x : V × W | x.1 = g}`. -/
private def projWalkToLayer {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} {g : V} :
    ∀ {u v : V × W} (p : (sierpinskiProd G H f).Walk u v),
      (∀ x ∈ p.support, x.1 = g) → H.Walk u.2 v.2
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := b) hadj r, hsupp =>
    have ha : a.1 = g := hsupp a (List.mem_cons_self ..)
    have hb : b.1 = g := hsupp b (List.mem_cons_of_mem a r.start_mem_support)
    have hh : H.Adj a.2 b.2 := by
      rcases sierpinskiProd_adj.mp hadj with ⟨_, hh⟩ | ⟨hg, _, _⟩
      · exact hh
      · exact (hg.ne (ha.trans hb.symm)).elim
    .cons hh (projWalkToLayer r fun x hx ↦ hsupp x (List.mem_cons_of_mem a hx))

/-- Mapping `projWalkToLayer p hsupp` back along `sierpinskiLayerEmbedding G H f g` recovers the
exact support of `p`. -/
private lemma support_map_projWalkToLayer {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} :
    ∀ {u v : V × W} (p : (sierpinskiProd G H f).Walk u v) (hsupp : ∀ x ∈ p.support, x.1 = g),
      ((projWalkToLayer p hsupp).map (sierpinskiLayerEmbedding G H f g).toHom).support =
        p.support
  | u, _, .nil, hsupp => by
    have hu : (g, u.2) = u := Prod.ext (hsupp u (by simp)).symm rfl
    exact congrArg (· :: []) hu
  | a, _, .cons hadj r, hsupp => by
    have ha : a.1 = g := hsupp a (List.mem_cons_self ..)
    simp only [projWalkToLayer, Walk.map_cons, Walk.support_cons, List.cons.injEq]
    exact ⟨Prod.ext ha.symm rfl,
      support_map_projWalkToLayer r fun x hx ↦ hsupp x (List.mem_cons_of_mem a hx)⟩

/-- Mapping `H`-walks along `sierpinskiLayerEmbedding G H f g` is injective. -/
private lemma map_sierpinskiLayer_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} :
    Function.Injective
      (fun q : H.Walk h h' ↦ q.map (sierpinskiLayerEmbedding G H f g).toHom) := by
  intro q₁ q₂ heq
  apply walk_eq_of_support_eq
  have hsupp := congrArg Walk.support heq
  rw [Walk.support_map, Walk.support_map] at hsupp
  exact List.map_injective_iff.mpr (sierpinskiLayerEmbedding G H f g).injective hsupp

/-- Every geodesic walk in `sierpinskiProd G H f` between `(g, h)` and `(g, h')` has its induced
walk subgraph contained in `sierpinskiLayer G H f g`. -/
theorem toSubgraph_le_sierpinskiLayer_of_isGeodesic {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} {p : (sierpinskiProd G H f).Walk (g, h) (g, h')}
    (hp : p.IsGeodesic) :
    p.toSubgraph ≤ sierpinskiLayer G H f g := by
  have hp' : (p.length : ℕ∞) = (sierpinskiProd G H f).edist (g, h) (g, h') := by
    rw [Walk.isGeodesic_iff] at hp
    rw [hp, p.reachable.coe_dist_eq_edist]
  exact isConvex_sierpinskiLayer G H f g (mem_verts_sierpinskiLayer.mpr rfl)
    (mem_verts_sierpinskiLayer.mpr rfl) p hp'

/-- Every vertex in the support of a geodesic walk in `sierpinskiProd G H f` between `(g, h)` and
`(g, h')` has first coordinate equal to `g`. -/
theorem fst_eq_of_isGeodesic_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} {p : (sierpinskiProd G H f).Walk (g, h) (g, h')}
    (hp : p.IsGeodesic) {x : V × W} (hx : x ∈ p.support) :
    x.1 = g :=
  mem_verts_sierpinskiLayer.mp
    ((toSubgraph_le_sierpinskiLayer_of_isGeodesic hp).1 (p.mem_verts_toSubgraph.mpr hx))

/-- An `H`-walk `q` mapped into layer `g` via `sierpinskiLayerEmbedding` is a geodesic in
`sierpinskiProd G H f` if and only if `q` is a geodesic in `H`. -/
theorem isGeodesic_map_sierpinskiLayer_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} (q : H.Walk h h') :
    (q.map (sierpinskiLayerEmbedding G H f g).toHom).IsGeodesic ↔ q.IsGeodesic := by
  rw [Walk.isGeodesic_iff, Walk.isGeodesic_iff, Walk.length_map]
  change q.length = (sierpinskiProd G H f).dist (g, h) (g, h') ↔ q.length = H.dist h h'
  rw [dist_sierpinskiProd_same_fst]

/-- Every geodesic walk `p` in `sierpinskiProd G H f` between `(g, h)` and `(g, h')` is the image
under `sierpinskiLayerEmbedding G H f g` of a unique geodesic walk `q : H.Walk h h'` in `H`. -/
theorem exists_walk_sierpinskiLayer_of_isGeodesic {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} {p : (sierpinskiProd G H f).Walk (g, h) (g, h')}
    (hp : p.IsGeodesic) :
    ∃! q : H.Walk h h',
      q.IsGeodesic ∧ q.map (sierpinskiLayerEmbedding G H f g).toHom = p := by
  let q : H.Walk h h' := projWalkToLayer p (fun x hx ↦ fst_eq_of_isGeodesic_sierpinskiProd hp hx)
  have hq_map : q.map (sierpinskiLayerEmbedding G H f g).toHom = p :=
    walk_eq_of_support_eq (support_map_projWalkToLayer p _)
  have hq_geo : q.IsGeodesic :=
    (isGeodesic_map_sierpinskiLayer_iff q).mp (hq_map.symm ▸ hp)
  exact ⟨q, ⟨hq_geo, hq_map⟩, fun q' ⟨_, hq'_map⟩ ↦
    map_sierpinskiLayer_injective (hq'_map.trans hq_map.symm)⟩

end GeodesicProjection

/-! ### 3. Connected Specialization and Metric-Interval Betweenness -/

section ConnectedAndIntervals

variable {V W : Type*}

/-- When the second factor `H` is connected, every second-factor layer `sierpinskiLayer G H f g`
is a connected subgraph of `sierpinskiProd G H f`. -/
theorem connected_sierpinskiLayer (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H.Connected) (f : V → W) (g : V) :
    (sierpinskiLayer G H f g).Connected :=
  ⟨(sierpinskiLayerIso G H f g).connected_iff.mpr hH⟩

/-- When `G` and `H` are connected graphs, `sierpinskiProd G H f` and every second-factor layer
`sierpinskiLayer G H f g` are connected, and `sierpinskiLayer G H f g` is geodesically convex in
`sierpinskiProd G H f`. -/
theorem sierpinskiLayer_connected_and_isConvex {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : V → W) (g : V) :
    (sierpinskiProd G H f).Connected ∧
      (sierpinskiLayer G H f g).Connected ∧
      (sierpinskiLayer G H f g).IsConvex :=
  ⟨connected_sierpinskiProd hG hH f, connected_sierpinskiLayer G hH f g,
    isConvex_sierpinskiLayer G H f g⟩

/-- Extended-distance metric-interval confinement: for any reachable pair `(g, h)` and `(g, h')` in
`sierpinskiProd G H f`, every vertex `z` satisfying
`edist (g, h) z + edist z (g, h') = edist (g, h) (g, h')` lies in layer `g` (`z.1 = g`). -/
theorem fst_eq_of_edist_add_edist_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (g : V) {h h' : W} {z : V × W}
    (hr : (sierpinskiProd G H f).Reachable (g, h) (g, h'))
    (hd : (sierpinskiProd G H f).edist (g, h) z + (sierpinskiProd G H f).edist z (g, h') =
      (sierpinskiProd G H f).edist (g, h) (g, h')) :
    z.1 = g :=
  (PaperLib.SimpleGraph.isConvexSet_iff_edist_add_edist.mp
    (isConvexSet_sierpinskiLayer_verts G H f g))
    (Set.mem_ofPred.mpr rfl) (Set.mem_ofPred.mpr rfl) hr z hd

/-- Metric-interval confinement on connected factors: if `G` and `H` are connected and `z` lies on
a shortest-path metric interval between `(g, h)` and `(g, h')` in `sierpinskiProd G H f`, then
`z.1 = g`. -/
theorem fst_eq_of_dist_add_dist_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : V → W) (g : V) {h h' : W} {z : V × W}
    (hd : (sierpinskiProd G H f).dist (g, h) z + (sierpinskiProd G H f).dist z (g, h') =
      (sierpinskiProd G H f).dist (g, h) (g, h')) :
    z.1 = g :=
  ((connected_sierpinskiProd hG hH f).isConvexSet_iff_dist_add_dist.mp
    (isConvexSet_sierpinskiLayer_verts G H f g))
    (Set.mem_ofPred.mpr rfl) (Set.mem_ofPred.mpr rfl) hd

end ConnectedAndIntervals

/-! ### 4. First-Factor Non-Convexity and Non-Tree Cyclic Intended-Domain Witnesses -/

section SharpnessAndCyclicWitnesses

/-- Sharpness contrasting second-factor layers with first-factor fibers: in
`sierpinskiProd (cycleGraph 3) (pathGraph 3) id`, the first-factor section
`{x : Fin 3 × Fin 3 | x.2 = 0}` is NOT geodesically convex, as `(0, 0)` and `(1, 0)` lie at
distance `2` along the geodesic `(0, 0) - (0, 1) - (1, 0)` whose connecting edge passes through
`(0, 1)` outside `{x | x.2 = 0}`. -/
theorem not_isConvexSet_first_factor_sierpinskiProd :
    ¬ (sierpinskiProd (cycleGraph 3) (pathGraph 3) id).IsConvexSet
      {x : Fin 3 × Fin 3 | x.2 = 0} := by
  rw [SimpleGraph.IsConvexSet, isConvexSet_iff_support]
  intro hconv
  let X := sierpinskiProd (cycleGraph 3) (pathGraph 3) id
  have hadj₁ : X.Adj (0, 0) (0, 1) := Or.inl ⟨rfl, by simp [pathGraph_adj]⟩
  have hadj₂ : X.Adj (0, 1) (1, 0) := Or.inr ⟨by decide, rfl, rfl⟩
  have hnot_adj : ¬ X.Adj (0, 0) (1, 0) := by
    rw [sierpinskiProd_adj_of_ne_fst (by decide)]
    decide
  have hed : X.edist (0, 0) (1, 0) = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by decide, hnot_adj, ⟨(0, 1), ?_⟩⟩
    rw [mem_commonNeighbors]
    exact ⟨hadj₁, hadj₂.symm⟩
  let p : X.Walk (0, 0) (1, 0) := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hdist : X.dist (0, 0) (1, 0) = 2 := by
    exact_mod_cast p.reachable.coe_dist_eq_edist.trans hed
  have hp : p.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hdist]
    rfl
  have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ {x : Fin 3 × Fin 3 | x.2 = 0} :=
    hconv (Set.mem_ofPred.mpr rfl) (Set.mem_ofPred.mpr rfl) p hp (0, 1) (by simp [p])
  change (1 : Fin 3) = 0 at hmem
  exact (by decide : (1 : Fin 3) ≠ 0) hmem

/-- Consequently, the induced first-factor subgraph on `{x : Fin 3 × Fin 3 | x.2 = 0}` in
`sierpinskiProd (cycleGraph 3) (pathGraph 3) id` is not geodesically convex. -/
theorem not_isConvex_induce_first_factor_sierpinskiProd :
    ¬ ((⊤ : (sierpinskiProd (cycleGraph 3) (pathGraph 3) id).Subgraph).induce
      {x : Fin 3 × Fin 3 | x.2 = 0}).IsConvex := by
  rw [SimpleGraph.Subgraph.IsConvex, ← isConvexSet_iff_isConvex_induce_top]
  exact not_isConvexSet_first_factor_sierpinskiProd

/-- Non-tree cyclic intended-domain witness on `G = cycleGraph 5` and `H = cycleGraph 4` with
`f i = i mod 4`: both cyclic factors are connected, the `0`-layer is geodesically convex, and
antipodal vertices `(0, 0)` and `(0, 2)` in that layer have ambient distance `2`. -/
theorem sierpinskiLayer_cycleGraph_five_four_witness :
    ((cycleGraph 5).Connected ∧ (cycleGraph 4).Connected) ∧
      (sierpinskiLayer (cycleGraph 5) (cycleGraph 4)
        (fun i : Fin 5 ↦ ⟨i.1 % 4, by omega⟩) 0).IsConvex ∧
      (sierpinskiProd (cycleGraph 5) (cycleGraph 4)
        (fun i : Fin 5 ↦ ⟨i.1 % 4, by omega⟩)).dist (0, 0) (0, 2) = 2 := by
  refine ⟨⟨connected_cycleGraph_add_one, connected_cycleGraph_add_one⟩,
    isConvex_sierpinskiLayer (cycleGraph 5) (cycleGraph 4)
      (fun i : Fin 5 ↦ ⟨i.1 % 4, by omega⟩) 0, ?_⟩
  rw [dist_sierpinskiProd_same_fst]
  have hed : (cycleGraph 4).edist 0 2 = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by decide, by decide, ⟨1, ?_⟩⟩
    rw [mem_commonNeighbors]
    exact ⟨by decide, by decide⟩
  have hr : (cycleGraph 4).Reachable 0 2 :=
    (by decide : (cycleGraph 4).Adj 0 1).reachable.trans
      (by decide : (cycleGraph 4).Adj 1 2).reachable
  exact_mod_cast hr.coe_dist_eq_edist.trans hed

end SharpnessAndCyclicWitnesses

end Papers.arxiv_2309_15196
