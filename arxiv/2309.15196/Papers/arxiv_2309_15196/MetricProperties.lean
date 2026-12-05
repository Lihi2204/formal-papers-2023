module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2309_15196.Defs

/-!
# Metric, Connectivity, and Tree Properties of Sierpiński Products

This module develops the structural distance, connectivity, bridge, and tree properties of
`sierpinskiProd` used across Sections 2–4 of Henning, Klavžar, and Yero (`arXiv:2309.15196v1`):

1. **Walk-shortening and second-factor layer isometry**: any walk in `sierpinskiProd G H f`
   between `(g, h)` and `(g, h')` visiting a vertex outside layer `{g} × W` admits a strictly
   shorter `H`-walk from `h` to `h'` (`exists_walk_length_lt_of_exists_fst_ne`), establishing
   exact `edist` and `dist` isometry of every layer (`edist_sierpinskiProd_same_fst`,
   `dist_sierpinskiProd_same_fst`).
2. **Connectedness, acyclicity, and trees**: preservation of preconnectedness, connectedness,
   acyclicity, and tree structure under `sierpinskiProd` (`preconnected_sierpinskiProd`,
   `connected_sierpinskiProd`, `isAcyclic_sierpinskiProd`, `isTree_sierpinskiProd`).
3. **Bridges and gate distance formulas**: lifting of bridges of `G` to connecting bridges
   (`isBridge_sierpinskiProd`), characterization of their bridge reachability sets
   (`bridgeReachSet_sierpinskiProd`), and exact inter-layer distance decompositions over trees
   (`dist_sierpinskiProd_of_adj_bridgeReachSet`, `exists_gate_dist_sierpinskiProd_of_ne`).

## Main declarations

* `Papers.arxiv_2309_15196.exists_walk_length_lt_of_exists_fst_ne`,
  `Papers.arxiv_2309_15196.edist_sierpinskiProd_same_fst`,
  `Papers.arxiv_2309_15196.dist_sierpinskiProd_same_fst`.
* `Papers.arxiv_2309_15196.preconnected_sierpinskiProd`,
  `Papers.arxiv_2309_15196.connected_sierpinskiProd`,
  `Papers.arxiv_2309_15196.isBridge_sierpinskiProd`,
  `Papers.arxiv_2309_15196.isAcyclic_sierpinskiProd`,
  `Papers.arxiv_2309_15196.isTree_sierpinskiProd`.
* `Papers.arxiv_2309_15196.bridgeReachSet_sierpinskiProd`,
  `Papers.arxiv_2309_15196.dist_sierpinskiProd_of_adj_bridgeReachSet`,
  `Papers.arxiv_2309_15196.exists_gate_dist_sierpinskiProd_of_ne`.

## Source correspondence

* Section 2: `isTree_sierpinskiProd`,
  `dist_sierpinskiProd_of_adj_bridgeReachSet`, `exists_gate_dist_sierpinskiProd_of_ne`.
* Section 4: `exists_walk_length_lt_of_exists_fst_ne`,
  `edist_sierpinskiProd_same_fst`, `dist_sierpinskiProd_same_fst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_15196

open SimpleGraph

/-! ### 1. Walk-Shortening and Second-Factor Layer Isometry -/

section WalkShorteningAndIsometry

variable {V W : Type*}

/-- Parity-tracked walk trichotomy in `sierpinskiProd G H f`: every walk `p` from `x` to `y`
either stays entirely inside layer `x.1` (projecting to an `H`-walk of equal length), crosses an
odd number of connecting edges (yielding `H`-walks `x.2 ⇝ f y.1` and `f x.1 ⇝ y.2` of combined
length `< p.length`), or crosses a positive even number of connecting edges (yielding `H`-walks
`x.2 ⇝ y.2` and `f x.1 ⇝ f y.1` of combined length `< p.length`). -/
private lemma walk_sierpinskiProd_trichotomy {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {x y : V × W} (p : (sierpinskiProd G H f).Walk x y) :
    ((∀ z ∈ p.support, z.1 = x.1) ∧ ∃ q : H.Walk x.2 y.2, q.length = p.length) ∨
      (∃ (q₁ : H.Walk x.2 (f y.1)) (q₂ : H.Walk (f x.1) y.2),
        q₁.length + q₂.length < p.length) ∨
      (∃ (q₁ : H.Walk x.2 y.2) (q₂ : H.Walk (f x.1) (f y.1)),
        q₁.length + q₂.length < p.length) := by
  induction p with
  | nil =>
    exact Or.inl ⟨by simp, ⟨.nil, rfl⟩⟩
  | @cons x z y hadj p ih =>
    have hlen_cons : (Walk.cons hadj p).length = p.length + 1 := rfl
    rcases sierpinskiProd_adj.mp hadj with ⟨hx1, hh⟩ | ⟨_, hx2, hz2⟩
    · rcases ih with ⟨hsupp, q, hlen⟩ | ⟨q₁, q₂, hlt⟩ | ⟨q₁, q₂, hlt⟩
      · refine Or.inl ⟨fun w hw ↦ ?_, ⟨.cons hh q, ?_⟩⟩
        · rcases List.mem_cons.mp hw with rfl | hw'
          · rfl
          · exact (hsupp w hw').trans hx1.symm
        · rw [Walk.length_cons, hlen, hlen_cons]
      · refine Or.inr (Or.inl ⟨.cons hh q₁, q₂.copy (congrArg f hx1.symm) rfl, ?_⟩)
        rw [Walk.length_cons, Walk.length_copy, hlen_cons]
        omega
      · refine Or.inr (Or.inr ⟨.cons hh q₁, q₂.copy (congrArg f hx1.symm) rfl, ?_⟩)
        rw [Walk.length_cons, Walk.length_copy, hlen_cons]
        omega
    · rcases ih with ⟨hsupp, q, hlen⟩ | ⟨q₁, q₂, hlt⟩ | ⟨q₁, q₂, hlt⟩
      · have hyz : y.1 = z.1 := hsupp y p.end_mem_support
        have hx2y : x.2 = f y.1 := hx2.trans (congrArg f hyz.symm)
        refine Or.inr (Or.inl ⟨Walk.nil.copy rfl hx2y, q.copy hz2 rfl, ?_⟩)
        rw [Walk.length_copy, Walk.length_copy, Walk.length_nil, zero_add, hlen, hlen_cons]
        omega
      · refine Or.inr (Or.inr ⟨q₂.copy hx2.symm rfl, q₁.copy hz2 rfl, ?_⟩)
        rw [Walk.length_copy, Walk.length_copy, hlen_cons]
        omega
      · refine Or.inr (Or.inl ⟨q₂.copy hx2.symm rfl, q₁.copy hz2 rfl, ?_⟩)
        rw [Walk.length_copy, Walk.length_copy, hlen_cons]
        omega

/-- **Walk-shortening in Sierpiński products**: any walk `p` in `sierpinskiProd G H f` between two
vertices `(g, h)` and `(g, h')` in the same layer `gH` that visits at least one vertex outside
`gH` admits a strictly shorter walk `q` in `H` from `h` to `h'`. -/
theorem exists_walk_length_lt_of_exists_fst_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h h' : W} (p : (sierpinskiProd G H f).Walk (g, h) (g, h'))
    (hne : ∃ x ∈ p.support, x.1 ≠ g) :
    ∃ q : H.Walk h h', q.length < p.length := by
  rcases walk_sierpinskiProd_trichotomy p with ⟨hsupp, -⟩ | ⟨q₁, q₂, hlt⟩ | ⟨q₁, q₂, hlt⟩
  · obtain ⟨x, hx, hxg⟩ := hne
    exact (hxg (hsupp x hx)).elim
  · refine ⟨q₁.append q₂, ?_⟩
    rw [Walk.length_append]
    exact hlt
  · exact ⟨q₁, by omega⟩

/-- Every second-factor layer `{g} × W` is isometric in `sierpinskiProd G H f` with respect to
extended graph distance `edist`. -/
@[simp]
theorem edist_sierpinskiProd_same_fst (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h h' : W) :
    (sierpinskiProd G H f).edist (g, h) (g, h') = H.edist h h' := by
  refine le_antisymm ((sierpinskiLayerEmbedding G H f g).toHom.edist_le h h') ?_
  by_cases hreach : (sierpinskiProd G H f).Reachable (g, h) (g, h')
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    rcases walk_sierpinskiProd_trichotomy p with ⟨-, q, hlen⟩ | ⟨q₁, q₂, hlt⟩ | ⟨q₁, _, hlt⟩
    · calc
        H.edist h h' ≤ q.length := q.edist_le
        _ = p.length := by rw [hlen]
        _ = (sierpinskiProd G H f).edist (g, h) (g, h') := hp
    · calc
        H.edist h h' ≤ (q₁.append q₂).length := (q₁.append q₂).edist_le
        _ ≤ p.length := by
          rw [Walk.length_append]
          exact Nat.cast_le.mpr hlt.le
        _ = (sierpinskiProd G H f).edist (g, h) (g, h') := hp
    · calc
        H.edist h h' ≤ q₁.length := q₁.edist_le
        _ ≤ p.length := Nat.cast_le.mpr (by omega)
        _ = (sierpinskiProd G H f).edist (g, h) (g, h') := hp
  · rw [edist_eq_top_of_not_reachable hreach]
    exact le_top

/-- Every second-factor layer `{g} × W` is isometric in `sierpinskiProd G H f` with respect to
natural-number graph distance `dist`. -/
@[simp]
theorem dist_sierpinskiProd_same_fst (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h h' : W) :
    (sierpinskiProd G H f).dist (g, h) (g, h') = H.dist h h' :=
  congrArg ENat.toNat (edist_sierpinskiProd_same_fst G H f g h h')

end WalkShorteningAndIsometry

/-! ### 2. Connectedness, Acyclicity, Trees, and Bridge Distance Formulas -/

section TreesAndBridges

variable {V W : Type*}

/-- Every walk in `G` lifts along a preconnected second factor `H` to reachability between any
fiber vertices over its endpoints in `sierpinskiProd G H f`. -/
private lemma reachable_sierpinskiProd_of_walk {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Preconnected) (f : V → W) {u v : V} (p : G.Walk u v) (h₁ h₂ : W) :
    (sierpinskiProd G H f).Reachable (u, h₁) (v, h₂) := by
  induction p generalizing h₁ with
  | nil =>
    exact (hH h₁ h₂).map (sierpinskiLayerEmbedding G H f _).toHom
  | @cons a b _ hadj q ih =>
    have hlayer : (sierpinskiProd G H f).Reachable (a, h₁) (a, f b) :=
      (hH h₁ (f b)).map (sierpinskiLayerEmbedding G H f a).toHom
    have hstep : (sierpinskiProd G H f).Reachable (a, f b) (b, f a) :=
      (sierpinskiProd_adj_connecting H f hadj).reachable
    exact hlayer.trans (hstep.trans (ih (f a)))

/-- The Sierpiński product of two preconnected graphs is preconnected. -/
theorem preconnected_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.Preconnected) (f : V → W) :
    (sierpinskiProd G H f).Preconnected := fun x y ↦ by
  obtain ⟨p⟩ := hG x.1 y.1
  exact reachable_sierpinskiProd_of_walk hH f p x.2 y.2

/-- The Sierpiński product of two connected graphs is connected. -/
theorem connected_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : V → W) :
    (sierpinskiProd G H f).Connected := by
  have : Nonempty (V × W) := ⟨(hG.nonempty.some, hH.nonempty.some)⟩
  exact ⟨preconnected_sierpinskiProd hG.preconnected hH.preconnected f⟩

/-- For any bridge `s(u, v)` of `G` with `G.Adj u v`, `{x | x.1 ∈ G.bridgeReachSet u v}` is a
bridge cut of `sierpinskiProd G H f` for the connecting edge `((u, f v), (v, f u))`. -/
private lemma isBridgeCut_sierpinskiProd_of_isBridge {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} (hadj : G.Adj u v) (hbr : G.IsBridge s(u, v)) (f : V → W) :
    (sierpinskiProd G H f).IsBridgeCut {x | x.1 ∈ G.bridgeReachSet u v} (u, f v) (v, f u) := by
  rw [isBridgeCut_def]
  refine ⟨sierpinskiProd_adj_connecting H f hadj, G.self_mem_bridgeReachSet u v,
    hbr.notMem_bridgeReachSet, fun x y hxy hx hy ↦ ?_⟩
  change x.1 ∈ G.bridgeReachSet u v at hx
  change y.1 ∉ G.bridgeReachSet u v at hy
  have hne : x.1 ≠ y.1 := fun h ↦ hy (h ▸ hx)
  rcases hxy with ⟨h1, _⟩ | ⟨hg, hx2, hy2⟩
  · exact (hne h1).elim
  · obtain ⟨rfl, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj hx hy hg
    exact ⟨Prod.ext rfl hx2, Prod.ext rfl hy2⟩

/-- Any walk from outside a bridge cut `S` to inside `S` must traverse the cut edge `s(a, b)`. -/
private lemma mem_edges_of_isBridgeCut_of_notMem_of_mem {U : Type*} {K : SimpleGraph U}
    {S : Set U} {a b x y : U} (hcut : K.IsBridgeCut S a b) (p : K.Walk x y)
    (hx : x ∉ S) (hy : y ∈ S) : s(a, b) ∈ p.edges := by
  rw [isBridgeCut_def] at hcut
  induction p with
  | nil => exact (hx hy).elim
  | @cons w w' _ hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons]
    by_cases hw' : w' ∈ S
    · obtain ⟨rfl, rfl⟩ := hcut.2.2.2 hadj.symm hw' hx
      exact Or.inl Sym2.eq_swap
    · exact Or.inr (ih hw' hy)

/-- In a graph `K` with a bridge cut `S` for `(a, b)`, no trail starting and ending in `S` can
leave `S`. -/
private lemma mem_of_isBridgeCut_of_isTrail {U : Type*} {K : SimpleGraph U} {S : Set U}
    {a b x y z : U} (hcut : K.IsBridgeCut S a b) {p : K.Walk x y} (hp : p.IsTrail)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ p.support) : z ∈ S := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hx
  | @cons w w' _ hadj q ih =>
    rw [Walk.isTrail_cons] at hp
    by_cases hw' : w' ∈ S
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact ih hp.1 hw' hy hz'
    · exfalso
      have hwab : w = a ∧ w' = b := by
        rw [isBridgeCut_def] at hcut
        exact hcut.2.2.2 hadj hx hw'
      rcases hwab with ⟨rfl, rfl⟩
      exact hp.2 (mem_edges_of_isBridgeCut_of_notMem_of_mem hcut q hw' hy)

/-- When `G` is acyclic, every trail in `sierpinskiProd G H f` starting and ending in the same
layer `{g} × W` remains entirely inside `{g} × W`. -/
private lemma fst_eq_of_isAcyclic_of_isTrail {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) {f : V → W} {x y z : V × W} {p : (sierpinskiProd G H f).Walk x y}
    (hp : p.IsTrail) (hxy : x.1 = y.1) (hz : z ∈ p.support) : z.1 = x.1 := by
  suffices hstep : ∀ {a b : V × W} (q : (sierpinskiProd G H f).Walk a b),
      q.IsTrail → a.1 = b.1 → ∀ w ∈ q.support, w.1 = b.1 from
    (hstep p hp hxy z hz).trans hxy.symm
  intro a b q hq hay
  induction q with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hay
  | @cons u u' b hadj r ih =>
    have hq_cons := hq
    rw [Walk.isTrail_cons] at hq_cons
    by_cases hu' : u'.1 = u.1
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hay
      · exact ih hq_cons.1 (hu'.trans hay) w hw'
    · exfalso
      rcases sierpinskiProd_adj.mp hadj with ⟨h1, _⟩ | ⟨hg, _, _⟩
      · exact hu' h1.symm
      · have hbr : G.IsBridge s(u.1, u'.1) := isAcyclic_iff_forall_adj_isBridge.mp hG hg
        have hcut := isBridgeCut_sierpinskiProd_of_isBridge (H := H) hg hbr f
        have hu_mem : u ∈ {w : V × W | w.1 ∈ G.bridgeReachSet u.1 u'.1} :=
          G.self_mem_bridgeReachSet u.1 u'.1
        have hb_mem : b ∈ {w : V × W | w.1 ∈ G.bridgeReachSet u.1 u'.1} := by
          change b.1 ∈ G.bridgeReachSet u.1 u'.1
          rw [← hay]
          exact G.self_mem_bridgeReachSet u.1 u'.1
        have hu'_mem := mem_of_isBridgeCut_of_isTrail hcut hq hu_mem hb_mem
          (List.mem_cons_of_mem u r.start_mem_support)
        exact hbr.notMem_bridgeReachSet hu'_mem

/-- Projecting a layer-confined walk in `(sierpinskiProd G H f).deleteEdges {s((g, h₁), (g, h₂))}`
onto `W` yields a walk in `H.deleteEdges {s(h₁, h₂)}`. -/
private lemma reachable_deleteEdges_of_layer_walk {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {g : V} {h₁ h₂ : W} {x y : V × W}
    (p : ((sierpinskiProd G H f).deleteEdges {s((g, h₁), (g, h₂))}).Walk x y)
    (hsupp : ∀ z ∈ p.support, z.1 = g) :
    (H.deleteEdges {s(h₁, h₂)}).Reachable x.2 y.2 := by
  induction p with
  | nil => exact .rfl
  | @cons a b _ hadj q ih =>
    obtain ⟨hadjX, hne⟩ := deleteEdges_adj.mp hadj
    have ha : a.1 = g := hsupp a (List.mem_cons_self ..)
    have hb : b.1 = g := hsupp b (List.mem_cons_of_mem a q.start_mem_support)
    rcases hadjX with ⟨_, hh⟩ | ⟨hg, _, _⟩
    · have hneH : s(a.2, b.2) ≠ s(h₁, h₂) := by
        intro heq
        apply hne
        rcases a with ⟨ga, wa⟩
        rcases b with ⟨gb, wb⟩
        dsimp at ha hb heq
        subst ha; subst hb
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      exact (Adj.reachable (deleteEdges_adj.mpr ⟨hh, hneH⟩)).trans
        (ih fun z hz ↦ hsupp z (List.mem_cons_of_mem a hz))
    · exact (hg.ne (ha.trans hb.symm)).elim

/-- Every bridge `s(u, v)` of `G` with `G.Adj u v` lifts to the connecting bridge
`s((u, f v), (v, f u))` of `sierpinskiProd G H f`. -/
theorem isBridge_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}
    (hadj : G.Adj u v) (hbr : G.IsBridge s(u, v)) (f : V → W) :
    (sierpinskiProd G H f).IsBridge s((u, f v), (v, f u)) :=
  (isBridgeCut_sierpinskiProd_of_isBridge hadj hbr f).isBridge

/-- The Sierpiński product of two acyclic graphs is acyclic. -/
theorem isAcyclic_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) (f : V → W) :
    (sierpinskiProd G H f).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y hadj
  rcases hadj with ⟨hx1, hh⟩ | ⟨hg, hx2, hy2⟩
  · rcases x with ⟨g, h₁⟩
    rcases y with ⟨g', h₂⟩
    dsimp at hx1 hh
    subst hx1
    rw [isBridge_iff]
    rintro ⟨p⟩
    classical
    let q := p.toPath
    have hq_map : (q.1.mapLe (deleteEdges_le _)).IsPath := q.2.mapLe _
    have hsupp : ∀ z ∈ q.1.support, z.1 = g := by
      intro z hz
      have hz' : z ∈ (q.1.mapLe (deleteEdges_le _)).support := by simpa using hz
      exact fst_eq_of_isAcyclic_of_isTrail hG hq_map.isTrail rfl hz'
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hH hh)
      (reachable_deleteEdges_of_layer_walk q.1 hsupp)
  · rcases x with ⟨u, h₁⟩
    rcases y with ⟨v, h₂⟩
    dsimp at hg hx2 hy2
    subst hx2; subst hy2
    exact isBridge_sierpinskiProd hg (isAcyclic_iff_forall_adj_isBridge.mp hG hg) f

/-- The Sierpiński product of two trees is a tree. -/
theorem isTree_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (f : V → W) :
    (sierpinskiProd G H f).IsTree :=
  ⟨connected_sierpinskiProd hG.connected hH.connected f,
    isAcyclic_sierpinskiProd hG.isAcyclic hH.isAcyclic f⟩

/-- When `H` is connected and `s(u, v)` is a bridge of `G` with `G.Adj u v`, the bridge
reachability set of `(u, f v)` across `s((u, f v), (v, f u))` in `sierpinskiProd G H f` is the
preimage `{x | x.1 ∈ G.bridgeReachSet u v}`. -/
theorem bridgeReachSet_sierpinskiProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) {u v : V} (hadj : G.Adj u v) (hbr : G.IsBridge s(u, v)) (f : V → W) :
    (sierpinskiProd G H f).bridgeReachSet (u, f v) (v, f u) =
      {x | x.1 ∈ G.bridgeReachSet u v} := by
  refine (isBridgeCut_sierpinskiProd_of_isBridge hadj hbr f).bridgeReachSet_subset.antisymm ?_
  rintro ⟨w, hw⟩ hmem
  rw [Set.mem_ofPred_eq, mem_bridgeReachSet] at hmem
  obtain ⟨p⟩ := hmem
  suffices hlift : ∀ {a b : V} (q : (G.deleteEdges {s(u, v)}).Walk a b) (z₁ z₂ : W),
      ((sierpinskiProd G H f).deleteEdges {s((u, f v), (v, f u))}).Reachable (a, z₁) (b, z₂) from
    mem_bridgeReachSet.mpr (hlift p (f v) hw)
  intro a b q
  have hfiber : ∀ (c : V) (z₁ z₂ : W),
      ((sierpinskiProd G H f).deleteEdges
        {s((u, f v), (v, f u))}).Reachable (c, z₁) (c, z₂) := by
    intro c z₁ z₂
    obtain ⟨r⟩ := hH z₁ z₂
    let rX := r.map (sierpinskiLayerEmbedding G H f c).toHom
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨rX, fun he ↦ ?_⟩
    have hfst := Walk.fst_mem_support_of_mem_edges rX he
    have hsnd := Walk.snd_mem_support_of_mem_edges rX he
    rw [Walk.support_map, List.mem_map] at hfst hsnd
    obtain ⟨_, -, h1⟩ := hfst
    obtain ⟨_, -, h2⟩ := hsnd
    exact hadj.ne ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
  induction q with
  | nil => exact fun z₁ z₂ ↦ hfiber _ z₁ z₂
  | @cons c d _ hcd r ih =>
    intro z₁ z₂
    obtain ⟨hcd_adj, hcd_ne⟩ := deleteEdges_adj.mp hcd
    have hstep_ne : s((c, f d), (d, f c)) ≠ s((u, f v), (v, f u)) := by
      intro heq
      apply hcd_ne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h2).1⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h2).1⟩)
    have hstep : ((sierpinskiProd G H f).deleteEdges {s((u, f v), (v, f u))}).Adj
        (c, f d) (d, f c) :=
      deleteEdges_adj.mpr ⟨sierpinskiProd_adj_connecting H f hcd_adj, hstep_ne⟩
    exact (hfiber c z₁ (f d)).trans (hstep.reachable.trans (ih (f c) z₂))

/-- **Inter-branch distance formula in Sierpiński products over trees**: for any edge `G.Adj u v`
of a tree `G`, connected `H`, and vertices `x` and `y` whose base coordinates lie on opposite
sides `G.bridgeReachSet u v` and `G.bridgeReachSet v u`, the shortest-path distance in
`sierpinskiProd G H f` decomposes through the unique connecting edge `((u, f v), (v, f u))`. -/
theorem dist_sierpinskiProd_of_adj_bridgeReachSet {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.Connected) (f : V → W) {u v : V} (hadj : G.Adj u v)
    {x y : V × W} (hx : x.1 ∈ G.bridgeReachSet u v) (hy : y.1 ∈ G.bridgeReachSet v u) :
    (sierpinskiProd G H f).dist x y =
      (sierpinskiProd G H f).dist x (u, f v) + 1 + (sierpinskiProd G H f).dist (v, f u) y := by
  have hbr : G.IsBridge s(u, v) := hG.isBridge_of_adj hadj
  have hbr' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hbrX : (sierpinskiProd G H f).IsBridge s((u, f v), (v, f u)) :=
    isBridge_sierpinskiProd hadj hbr f
  have hx' : x ∈ (sierpinskiProd G H f).bridgeReachSet (u, f v) (v, f u) := by
    rw [bridgeReachSet_sierpinskiProd hH hadj hbr f]
    exact hx
  have hy' : y ∈ (sierpinskiProd G H f).bridgeReachSet (v, f u) (u, f v) := by
    rw [bridgeReachSet_sierpinskiProd hH hadj.symm hbr' f]
    exact hy
  exact hbrX.dist_eq_add_one_add_of_adj (sierpinskiProd_adj_connecting H f hadj) hx' hy'

/-- Any walk from `a` to `b` avoiding vertex `c` certifies `b ∈ G.bridgeReachSet a c`. -/
private lemma mem_bridgeReachSet_of_notMem_support {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hc : c ∉ p.support) : b ∈ G.bridgeReachSet a c := by
  refine mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun he ↦ hc ?_⟩)
  exact Walk.snd_mem_support_of_mem_edges p he

/-- **Gate distance formula between distinct layers over a tree**: for a tree `G`, connected `H`,
and distinct vertices `v₁ ≠ v₂` in `V`, there exist neighbors `u₁` of `v₁` and `u₂` of `v₂` in `G`
and a positive constant `L ≥ 1` (independent of fiber coordinates) such that for all `z₁, z₂ : W`,
`(sierpinskiProd G H f).dist (v₁, z₁) (v₂, z₂) = H.dist z₁ (f u₁) + L + H.dist (f u₂) z₂`. -/
theorem exists_gate_dist_sierpinskiProd_of_ne {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.Connected) (f : V → W) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    ∃ (u₁ u₂ : V) (L : ℕ), G.Adj v₁ u₁ ∧ G.Adj v₂ u₂ ∧ 1 ≤ L ∧
      ∀ z₁ z₂ : W,
        (sierpinskiProd G H f).dist (v₁, z₁) (v₂, z₂) =
          H.dist z₁ (f u₁) + L + H.dist (f u₂) z₂ := by
  obtain ⟨p, hp⟩ := (hG.connected v₁ v₂).exists_isPath
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u₁ _ hadj₁ p₁ =>
    obtain ⟨hp₁, hv₁_not⟩ := (Walk.cons_isPath_iff _ _).mp hp
    cases p₁ with
    | nil =>
      refine ⟨v₂, v₁, 1, hadj₁, hadj₁.symm, le_rfl, fun z₁ z₂ ↦ ?_⟩
      rw [dist_sierpinskiProd_of_adj_bridgeReachSet hG hH f hadj₁
        (G.self_mem_bridgeReachSet v₁ v₂) (G.self_mem_bridgeReachSet v₂ v₁),
        dist_sierpinskiProd_same_fst, dist_sierpinskiProd_same_fst]
    | @cons _ w _ hadj_mid p₂ =>
      let r : G.Walk v₂ u₁ := (Walk.cons hadj_mid p₂).reverse
      have hr_path : r.IsPath := hp₁.reverse
      cases hr_eq : r with
      | nil =>
        have hlen := congrArg Walk.length hr_eq
        simp [r] at hlen
      | @cons _ u₂ _ hadj₂ q =>
        rw [hr_eq] at hr_path
        obtain ⟨_, hv₂_not⟩ := (Walk.cons_isPath_iff _ _).mp hr_path
        have hv₂_mem : v₂ ∈ G.bridgeReachSet u₁ v₁ :=
          mem_bridgeReachSet_of_notMem_support (Walk.cons hadj_mid p₂) hv₁_not
        have hu₁_mem : u₁ ∈ G.bridgeReachSet u₂ v₂ :=
          mem_bridgeReachSet_of_notMem_support q hv₂_not
        refine ⟨u₁, u₂, 1 + (sierpinskiProd G H f).dist (u₁, f v₁) (u₂, f v₂) + 1,
          hadj₁, hadj₂, by omega, fun z₁ z₂ ↦ ?_⟩
        have hd₁ := dist_sierpinskiProd_of_adj_bridgeReachSet hG hH f hadj₁
          (x := (v₁, z₁)) (y := (v₂, z₂)) (G.self_mem_bridgeReachSet v₁ u₁) hv₂_mem
        have hd₂ := dist_sierpinskiProd_of_adj_bridgeReachSet hG hH f hadj₂.symm
          (x := (u₁, f v₁)) (y := (v₂, z₂)) hu₁_mem (G.self_mem_bridgeReachSet v₂ u₂)
        rw [dist_sierpinskiProd_same_fst] at hd₁ hd₂
        omega

end TreesAndBridges

end Papers.arxiv_2309_15196
