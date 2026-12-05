module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11668.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Open Ear Decompositions, $C_4$-Only $2$-Connected Graphs, and $K_{2, p}$ Configurations

Formalizes the open-ear structural machinery and complete bipartite $K_{2, p}$ fractional domatic
lower bounds for $2$-connected graphs in `arXiv:2302.11668`, proved under standard Lean axioms:

1. **Whitney's open ear characterization and binary-path ear steps**: connects open ear
   decompositions (`SimpleGraph.EarDecomposition.IsOpen`), edge partitioning, cycle-subgraph
   isomorphisms (`c.toSubgraph.coe ≃g cycleGraph c.length`), and the binary-path induction step
   identifying `H.coe` with a spanning subgraph of `e.adjoin.coe.induce (internalSupport p)ᶜ`.
2. **Characterization of $2$-connected graphs whose cycles all have length $4$**: every finite
   $2$-connected graph on $n \ge 4$ vertices in which every cycle has length $4$ is isomorphic to
   $K_{2, n - 2}$.
3. **Configurations and fractional domatic bound on $K_{2, p}$**: for every $p \ge 2$,
   $K_{2, p}$ admits a $(3p - 2, p)$-configuration, so
   $\mathrm{FD}(K_{2, p}) \ge (3p - 2) / p$ (in particular $\mathrm{FD}(K_{2, p}) \ge 7 / 3 > 2$
   for $p \ge 3$).

## Main declarations

- **Open ear characterization, cycle subgraphs, and binary-path ear step**:
  `Papers.arxiv_2302_11668.isVertexConnected_two_iff_open_ear`,
  `Papers.arxiv_2302_11668.exists_isCycle_initial_of_isOpen`,
  `Papers.arxiv_2302_11668.open_ear_edge_partition`,
  `Papers.arxiv_2302_11668.nonempty_iso_cycleGraph_of_isCycle`,
  `Papers.arxiv_2302_11668.AdmitsXYNice.of_equiv_hom`,
  `Papers.arxiv_2302_11668.exists_isBinaryPath_of_open_ear`,
  `Papers.arxiv_2302_11668.exists_isBinaryPath_admitsXYNice_of_open_ear`.
- **Complete bipartite characterization when all cycles have length `4`**:
  `Papers.arxiv_2302_11668.four_le_natCard_of_isCycle_length_eq_four`,
  `Papers.arxiv_2302_11668.nonempty_iso_completeBipartiteGraph_of_isVertexConnected_two`.
- **Configurations and fractional domatic bounds on `completeBipartiteGraph (Fin 2) (Fin p)`**:
  `Papers.arxiv_2302_11668.admitsConfig_completeBipartiteGraph_two`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_completeBipartiteGraph_two_ge`,
  `Papers.arxiv_2302_11668.seven_thirds_le_fracDomaticNumber_completeBipartiteGraph_two`,
  `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_completeBipartiteGraph_two`.

## Source correspondence

Corresponds to `main-rev.tex`, Subsection 3.2 (`\label{sec:2-conn}`,
lines 595–663):
- Open ear decomposition definition and `\label{th:ear2connected}` (Whitney's theorem):
  `isVertexConnected_two_iff_open_ear`, `exists_isCycle_initial_of_isOpen`,
  `open_ear_edge_partition`.
- Cycle base step and open-ear binary-path step for `\label{th:2con}`:
  `nonempty_iso_cycleGraph_of_isCycle`,
  `exists_isBinaryPath_of_open_ear`, `exists_isBinaryPath_admitsXYNice_of_open_ear`.
- `\label{lem:onlyC4}`: `nonempty_iso_completeBipartiteGraph_of_isVertexConnected_two`.
- `\label{lem:FDcompleteBip}`: `admitsConfig_completeBipartiteGraph_two`,
  `fracDomaticNumber_completeBipartiteGraph_two_ge`,
  `seven_thirds_le_fracDomaticNumber_completeBipartiteGraph_two`,
  `two_lt_fracDomaticNumber_completeBipartiteGraph_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph

/-! ### 1. Open Ear Decompositions, Cycle Subgraphs, and Binary-Path Ear Steps -/

/-- Whitney's open ear characterization of `2`-vertex-connectivity on a finite vertex type:
a finite simple graph is `2`-vertex-connected if and only if it admits an open ear decomposition
of `⊤`. -/
theorem isVertexConnected_two_iff_open_ear {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsVertexConnected 2 ↔ ∃ d : G.EarDecomposition (⊤ : G.Subgraph), d.IsOpen :=
  G.isVertexConnected_two_iff_exists_isOpen_earDecomposition

private lemma exists_isCycle_of_earStart_isCycle {V : Type*} {G : SimpleGraph V}
    {K : G.Subgraph} (s : G.EarStart K) (hs : s.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ K = c.toSubgraph := by
  cases s with
  | vertex v => exact ((EarStart.isCycle_vertex v).mp hs).elim
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

/-- The initial subgraph of any open ear decomposition is traced by a cycle in `G`. -/
theorem exists_isCycle_initial_of_isOpen {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {d : G.EarDecomposition H} (hd : d.IsOpen) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ d.initial = c.toSubgraph := by
  obtain ⟨u, c, hc, hK⟩ := exists_isCycle_of_earStart_isCycle d.start hd.start_isCycle
  exact ⟨u, c, hc, d.subgraphAfter_zero.symm.trans hK⟩

/-- Edge-partition property of an ear decomposition of `⊤`: every edge of `G` belongs either
exclusively to the initial subgraph `d.initial` or to a unique added ear walk `d.walkAt i`. -/
theorem open_ear_edge_partition {V : Type*} {G : SimpleGraph V}
    (d : G.EarDecomposition (⊤ : G.Subgraph)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Xor (e ∈ d.initial.edgeSet) (∃! i : Fin d.length, e ∈ (d.walkAt i).2.2.edges) := by
  rcases d.mem_edgeSet_initial_or_existsUnique_walkAt he with hinit | hex
  · exact Or.inl ⟨hinit, fun ⟨i, hi, _⟩ ↦ d.notMem_initial_of_mem_walkAt i hi hinit⟩
  · obtain ⟨i, hi, huniq⟩ := hex
    exact Or.inr ⟨⟨i, hi, huniq⟩, d.notMem_initial_of_mem_walkAt i hi⟩

private lemma cycle_toSubgraph_adj_of_add_one {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} [NeZero c.length] (hc : c.IsCycle) {i j : Fin c.length} (h : j = i + 1) :
    c.toSubgraph.Adj (c.getVert i.1) (c.getVert j.1) := by
  have hn3 : 3 ≤ c.length := hc.three_le_length
  have h1mod : 1 % c.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hj_val : j.1 = (i.1 + 1) % c.length := by
    rw [h, Fin.val_add, Fin.val_one', h1mod]
  by_cases hilt : i.1 + 1 < c.length
  · rw [hj_val, Nat.mod_eq_of_lt hilt]
    exact c.toSubgraph_adj_getVert i.2
  · have hi_eq : i.1 + 1 = c.length := by omega
    have hj0 : j.1 = 0 := by rw [hj_val, hi_eq, Nat.mod_self]
    have hvert : c.getVert j.1 = c.getVert (i.1 + 1) := by
      rw [hj0, hi_eq, c.getVert_zero, c.getVert_length]
    rw [hvert]
    exact c.toSubgraph_adj_getVert i.2

private lemma cycleGraph_adj_of_cycle_getVert {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} [NeZero c.length] (hc : c.IsCycle) {k : ℕ} (hk : k < c.length)
    {i j : Fin c.length} (hi : c.getVert k = c.getVert i.1)
    (hj : c.getVert (k + 1) = c.getVert j.1) :
    (cycleGraph c.length).Adj i j := by
  have hn3 : 3 ≤ c.length := hc.three_le_length
  have h1mod : 1 % c.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hki : k = i.1 :=
    hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) hi
  have hji : j = i + 1 := by
    ext
    rw [Fin.val_add, Fin.val_one', h1mod, ← hki]
    by_cases hilt : k + 1 < c.length
    · rw [Nat.mod_eq_of_lt hilt]
      exact (hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hj).symm
    · have hk_eq : k + 1 = c.length := by omega
      rw [hk_eq, Nat.mod_self]
      rw [hk_eq, c.getVert_length] at hj
      have hj0 : c.getVert 0 = c.getVert j.1 := c.getVert_zero.trans hj
      exact (hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hj0).symm
  rw [hji]
  exact TauCeti.cycleGraph_adj_add_one hn3 i

private noncomputable def isCycleIsoCycleGraph {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.toSubgraph.coe ≃g cycleGraph c.length := by
  have hn3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let φ : Fin c.length → c.toSubgraph.verts :=
    fun i ↦ ⟨c.getVert i.1, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.1)⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    ext
    exact hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val hij)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨k, hk_eq, hk_le⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (c.mem_verts_toSubgraph.mp hw)
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · exact ⟨⟨k, hk_lt⟩, Subtype.ext hk_eq⟩
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      change c.getVert 0 = w
      rw [c.getVert_zero, ← c.getVert_length, hk_eq]
  refine ({ Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩ with
    map_rel_iff' := fun {i j} ↦ ?_ } : cycleGraph c.length ≃g c.toSubgraph.coe).symm
  change c.toSubgraph.Adj (c.getVert i.1) (c.getVert j.1) ↔ (cycleGraph c.length).Adj i j
  constructor
  · intro hadj
    obtain ⟨k, hsym, hk⟩ := c.toSubgraph_adj_iff.mp hadj
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact cycleGraph_adj_of_cycle_getVert hc hk h1 h2
    · exact (cycleGraph_adj_of_cycle_getVert hc hk h1 h2).symm
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hji | hij
    · exact cycle_toSubgraph_adj_of_add_one hc hji
    · exact (cycle_toSubgraph_adj_of_add_one hc hij).symm

/-- For every cycle `c` in `G`, `c.toSubgraph.coe` is isomorphic to `cycleGraph c.length` and
`3 ≤ c.length`. -/
theorem nonempty_iso_cycleGraph_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    3 ≤ c.length ∧ Nonempty (c.toSubgraph.coe ≃g cycleGraph c.length) :=
  ⟨hc.three_le_length, ⟨isCycleIsoCycleGraph hc⟩⟩

/-- Any graph homomorphism whose underlying map is an equivalence (identifying `G` with a spanning
subgraph of `K`) pushes `(x, y)`-nice `(2r + 1, r)`-configurations from `G` to `K`. -/
theorem AdmitsXYNice.of_equiv_hom {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (φ : V ≃ W) (f : G →g K) (hf : ∀ z : V, f z = φ z) {x₀ y₀ : V} {r : ℕ}
    (h : AdmitsXYNice G x₀ y₀ r) :
    AdmitsXYNice K (φ x₀) (φ y₀) r := by
  obtain ⟨D, hD⟩ := (admitsXYNice_iff ..).mp h
  rw [isXYNice_iff] at hD
  rcases hD with ⟨hxy, hcfg, hcovx, hcovy, hleft, hright, hboth⟩
  let D' : Multiset (Finset W) := D.map fun S ↦ S.map φ.toEmbedding
  rw [admitsXYNice_iff]
  refine ⟨D', (isXYNice_iff K (φ x₀) (φ y₀) r D').mpr ⟨φ.injective.ne hxy, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [isConfig_iff]
    refine ⟨hcfg.one_le, by simp [D', hcfg.card_eq], ?_, ?_⟩
    · intro T hT
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT
      rw [K.isDominatingSet_iff]
      intro w hw
      have hv : φ.symm w ∉ (S : Set V) := by
        intro hvS
        apply hw
        simpa [Finset.mem_coe, Finset.mem_map_equiv] using hvS
      obtain ⟨u, huS, hadj⟩ := (G.isDominatingSet_iff (S : Set V)).mp (hcfg.isDominatingSet hS)
        (φ.symm w) hv
      refine ⟨φ u, by simpa [Finset.mem_coe] using huS, ?_⟩
      have hfw : f (φ.symm w) = w := (hf (φ.symm w)).trans (φ.apply_symm_apply w)
      have hfu : f u = φ u := hf u
      exact hfw ▸ hfu ▸ f.map_rel hadj
    · intro w
      have hw_eq : w = φ.toEmbedding (φ.symm w) := (φ.apply_symm_apply w).symm
      rw [hw_eq, vertexCoverCount_map_embedding φ.toEmbedding]
      exact hcfg.vertexCoverCount_le (φ.symm w)
  · simpa [D'] using (vertexCoverCount_map_embedding φ.toEmbedding D x₀).trans hcovx
  · simpa [D'] using (vertexCoverCount_map_embedding φ.toEmbedding D y₀).trans hcovy
  · obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hleft
    rw [mem_configOnlyLeft] at hS
    refine Multiset.ne_zero_iff_exists_mem.mpr ⟨S.map φ.toEmbedding, ?_⟩
    rw [mem_configOnlyLeft]
    exact ⟨Multiset.mem_map_of_mem _ hS.1, by simpa using hS.2.1, by simpa using hS.2.2⟩
  · obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hright
    rw [mem_configOnlyRight] at hS
    refine Multiset.ne_zero_iff_exists_mem.mpr ⟨S.map φ.toEmbedding, ?_⟩
    rw [mem_configOnlyRight]
    exact ⟨Multiset.mem_map_of_mem _ hS.1, by simpa using hS.2.1, by simpa using hS.2.2⟩
  · obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hboth
    rw [mem_configBoth] at hS
    refine Multiset.ne_zero_iff_exists_mem.mpr ⟨S.map φ.toEmbedding, ?_⟩
    rw [mem_configBoth]
    exact ⟨Multiset.mem_map_of_mem _ hS.1, by simpa using hS.2.1, by simpa using hS.2.2⟩

/-- Open-ear binary-path step: given a subgraph `H : G.Subgraph` and an open ear `e : G.Ear H`,
there exist distinct endpoints `x₀ y₀ : H.verts`, their images `x y : e.adjoin.verts`, a binary
path `p : e.adjoin.coe.Walk x y` in `e.adjoin.coe`, and a vertex equivalence
`φ : H.verts ≃ ↑(internalSupport p)ᶜ` carrying `x₀, y₀` to `x, y` that defines a graph
homomorphism `H.coe →g e.adjoin.coe.induce (internalSupport p)ᶜ`. -/
theorem exists_isBinaryPath_of_open_ear {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (e : G.Ear H) (he : e.kind = .«open») :
    ∃ (x₀ y₀ : H.verts) (x y : e.adjoin.verts) (p : e.adjoin.coe.Walk x y)
      (φ : H.verts ≃ ↑(internalSupport p)ᶜ)
      (f : H.coe →g e.adjoin.coe.induce (internalSupport p)ᶜ),
      x₀ ≠ y₀ ∧ x ≠ y ∧ IsBinaryPath e.adjoin.coe p ∧
      (∀ z : H.verts, f z = φ z) ∧
      φ x₀ = ⟨x, left_notMem_internalSupport p⟩ ∧
      φ y₀ = ⟨y, right_notMem_internalSupport p⟩ := by
  cases e with
  | closed => exact EarKind.noConfusion ((Ear.kind_closed ..).symm.trans he)
  | @«open» u v p₀ hp₀ hu hv huv hint hedge =>
    let e₀ : G.Ear H := Ear.«open» p₀ hp₀ hu hv huv hint hedge
    have hHK : H ≤ e₀.adjoin := e₀.le_adjoin
    have hpK : p₀.toSubgraph ≤ e₀.adjoin :=
      (Ear.toSubgraph_open p₀ hp₀ hu hv huv hint hedge) ▸ e₀.toSubgraph_le_adjoin
    let x₀ : H.verts := ⟨u, hu⟩
    let y₀ : H.verts := ⟨v, hv⟩
    let x : e₀.adjoin.verts := (Subgraph.inclusion hpK) ⟨u, p₀.start_mem_verts_toSubgraph⟩
    let y : e₀.adjoin.verts := (Subgraph.inclusion hpK) ⟨v, p₀.end_mem_verts_toSubgraph⟩
    have hxu : x.1 = u := rfl
    have hyv : y.1 = v := rfl
    let p : e₀.adjoin.coe.Walk x y := p₀.mapToSubgraph.map (Subgraph.inclusion hpK)
    have hsupp_eq : p.support.map Subtype.val = p₀.support := calc
      p.support.map Subtype.val
          = (p₀.mapToSubgraph.support.map (Subgraph.inclusion hpK)).map Subtype.val := by
            dsimp only [p]
            rw [Walk.support_map]
      _ = p₀.mapToSubgraph.support.map p₀.toSubgraph.hom := by rw [List.map_map]; rfl
      _ = (p₀.mapToSubgraph.map p₀.toSubgraph.hom).support := (Walk.support_map _ _).symm
      _ = p₀.support := congrArg Walk.support p₀.map_mapToSubgraph_hom
    have hp_path : p.IsPath :=
      Walk.IsPath.mk'
        ((List.nodup_map_iff Subtype.val_injective).mp (hsupp_eq.symm ▸ hp₀.support_nodup))
    have hsupp : ∀ z : e₀.adjoin.verts, z ∈ p.support ↔ z.1 ∈ p₀.support := by
      intro z
      rw [← hsupp_eq]
      exact (List.mem_map_of_injective Subtype.val_injective).symm
    have hint_iff : ∀ z : e₀.adjoin.verts,
        z ∈ (internalSupport p)ᶜ ↔ z.1 ∈ H.verts := by
      intro z
      rw [Set.mem_compl_iff, mem_internalSupport, hsupp]
      have hzx : z ≠ x ↔ z.1 ≠ u := by rw [ne_eq, Subtype.ext_iff, hxu]
      have hzy : z ≠ y ↔ z.1 ≠ v := by rw [ne_eq, Subtype.ext_iff, hyv]
      rw [hzx, hzy]
      constructor
      · intro hnot
        have hz_verts : z.1 ∈ H.verts ∪ p₀.toSubgraph.verts := by
          simpa [e₀] using z.2
        rcases hz_verts with hzH | hzp
        · exact hzH
        · rw [Walk.mem_verts_toSubgraph] at hzp
          by_cases hzu : z.1 = u
          · exact hzu ▸ hu
          · by_cases hzv : z.1 = v
            · exact hzv ▸ hv
            · exact (hnot ⟨hzp, hzu, hzv⟩).elim
      · intro hzH ⟨hzp, hzu, hzv⟩
        exact hint z.1 hzp hzu hzv hzH
    let φ : H.verts ≃ ↑(internalSupport p)ᶜ :=
      { toFun a := ⟨⟨a.1, hHK.1 a.2⟩, (hint_iff ⟨a.1, hHK.1 a.2⟩).mpr a.2⟩
        invFun b := ⟨b.1.1, (hint_iff b.1).mp b.2⟩
        left_inv _ := Subtype.ext rfl
        right_inv _ := Subtype.ext (Subtype.ext rfl) }
    let f : H.coe →g e₀.adjoin.coe.induce (internalSupport p)ᶜ :=
      { toFun := φ
        map_rel' hadj := (e₀.adjoin.coe_adj _ _).mpr (hHK.2 ((H.coe_adj _ _).mp hadj)) }
    have hbin : IsBinaryPath e₀.adjoin.coe p := by
      rw [isBinaryPath_iff]
      refine ⟨hp_path, fun w hw ↦ ?_⟩
      rw [mem_internalSupport, hsupp] at hw
      rcases hw with ⟨hwp, hwx, hwy⟩
      have hwu : w.1 ≠ u := fun h ↦ hwx (Subtype.ext (h.trans hxu.symm))
      have hwv : w.1 ≠ v := fun h ↦ hwy (Subtype.ext (h.trans hyv.symm))
      have hw_notH : w.1 ∉ H.verts := hint w.1 hwp hwu hwv
      have himg : Subtype.val '' e₀.adjoin.coe.neighborSet w = p₀.toSubgraph.neighborSet w.1 := by
        ext z
        simp only [Set.mem_image, mem_neighborSet, Subgraph.coe_adj, Subtype.exists,
          exists_and_right, exists_eq_right, Subgraph.mem_neighborSet]
        constructor
        · rintro ⟨_, hadj⟩
          have hadj' : H.Adj w.1 z ∨ p₀.toSubgraph.Adj w.1 z := by
            simpa [e₀] using hadj
          exact hadj'.resolve_left fun hH ↦ hw_notH (H.edge_vert hH)
        · intro hadj
          have hadjK : e₀.adjoin.Adj w.1 z := hpK.2 hadj
          exact ⟨e₀.adjoin.edge_vert hadjK.symm, hadjK⟩
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
      have hi0 : i ≠ 0 := by
        rintro rfl; exact hwu (hi_eq.symm.trans p₀.getVert_zero)
      have hilt : i < p₀.length := by
        rcases lt_or_eq_of_le hi_le with hlt | rfl
        · exact hlt
        · exact (hwv (hi_eq.symm.trans p₀.getVert_length)).elim
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ← hi_eq]
      exact hp₀.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
    exact ⟨x₀, y₀, x, y, p, φ, f, fun h ↦ huv (congrArg Subtype.val h),
      fun h ↦ huv (hxu.symm.trans ((congrArg Subtype.val h).trans hyv)), hbin, fun _ ↦ rfl,
      Subtype.ext (Subtype.ext hxu.symm), Subtype.ext (Subtype.ext hyv.symm)⟩

/-- Configuration-transfer corollary of `exists_isBinaryPath_of_open_ear`: for any open ear `e`
over `H`, there is a binary path `p` between distinct vertices `x, y` of `e.adjoin` pushing
`(x₀, y₀)`-nice configurations of `H.coe` to `(x, y)`-nice configurations of
`e.adjoin.coe.induce (internalSupport p)ᶜ`. -/
theorem exists_isBinaryPath_admitsXYNice_of_open_ear {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (e : G.Ear H) (he : e.kind = .«open») :
    ∃ (x₀ y₀ : H.verts) (x y : e.adjoin.verts) (p : e.adjoin.coe.Walk x y),
      x₀ ≠ y₀ ∧ x ≠ y ∧ IsBinaryPath e.adjoin.coe p ∧
      ∀ r : ℕ, AdmitsXYNice H.coe x₀ y₀ r →
        AdmitsXYNice (e.adjoin.coe.induce (internalSupport p)ᶜ)
          ⟨x, left_notMem_internalSupport p⟩ ⟨y, right_notMem_internalSupport p⟩ r := by
  obtain ⟨x₀, y₀, x, y, p, φ, f, hx₀y₀, hxy, hbin, hf, hφx, hφy⟩ :=
    exists_isBinaryPath_of_open_ear e he
  refine ⟨x₀, y₀, x, y, p, hx₀y₀, hxy, hbin, fun r hnice ↦ ?_⟩
  simpa [hφx, hφy] using hnice.of_equiv_hom φ f hf

/-! ### 2. $2$-Connected Graphs Whose Cycles All Have Length $4$ -/

/-- Any finite graph containing a cycle of length `4` has at least `4` vertices. -/
theorem four_le_natCard_of_isCycle_length_eq_four {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 4) :
    4 ≤ Nat.card V := by
  let e := isCycleIsoCycleGraph hc
  have hcard : Nat.card c.toSubgraph.verts = 4 := by
    rw [Nat.card_congr e.toEquiv, hlen, Nat.card_fin]
  have hle : Nat.card c.toSubgraph.verts ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

private def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  invFun
    | .inl 0 => 0
    | .inl 1 => 2
    | .inr 0 => 1
    | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with a | b <;> [fin_cases a; fin_cases b] <;> rfl
  map_rel_iff' {x y} := by
    rw [completeBipartiteGraph_adj, cycleGraph_adj]
    fin_cases x <;> fin_cases y <;> decide

private def completeBipartiteGraphCommIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [and_comm, or_comm]

private lemma exists_path_length_two_inl {p : ℕ} (hp : 2 ≤ p) {a₁ a₂ : Fin 2} (ha : a₁ ≠ a₂) :
    ∃ q : (completeBipartiteGraph (Fin 2) (Fin p)).Walk (.inl a₁) (.inl a₂),
      q.IsPath ∧ q.length = 2 := by
  let b₀ : Fin p := ⟨0, by omega⟩
  have h1 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl a₁) (.inr b₀) := by simp
  have h2 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inr b₀) (.inl a₂) := by simp
  exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [ha], rfl⟩

private lemma exists_path_length_two_inr {p : ℕ} {b₁ b₂ : Fin p} (hb : b₁ ≠ b₂) :
    ∃ q : (completeBipartiteGraph (Fin 2) (Fin p)).Walk (.inr b₁) (.inr b₂),
      q.IsPath ∧ q.length = 2 := by
  have h1 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inr b₁) (.inl 0) := by simp
  have h2 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl 0) (.inr b₂) := by simp
  exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [hb], rfl⟩

private lemma exists_path_length_three_inl_inr {p : ℕ} (hp : 2 ≤ p) (a₁ : Fin 2) (b₁ : Fin p) :
    ∃ q : (completeBipartiteGraph (Fin 2) (Fin p)).Walk (.inl a₁) (.inr b₁),
      q.IsPath ∧ q.length = 3 := by
  let a₂ : Fin 2 := a₁ + 1
  have ha : a₁ ≠ a₂ := by fin_cases a₁ <;> decide
  let b₂ : Fin p := if b₁.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hb : b₂ ≠ b₁ := by
    dsimp [b₂]
    split_ifs with h0 <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega
  have h1 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl a₁) (.inr b₂) := by simp
  have h2 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inr b₂) (.inl a₂) := by simp
  have h3 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl a₂) (.inr b₁) := by simp
  exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), by simp [ha, hb], rfl⟩

private lemma exists_path_length_four_inr {p : ℕ} (hp : 3 ≤ p) {b₁ b₂ : Fin p} (hb : b₁ ≠ b₂) :
    ∃ q : (completeBipartiteGraph (Fin 2) (Fin p)).Walk (.inr b₁) (.inr b₂),
      q.IsPath ∧ q.length = 4 := by
  have hcard : ({b₁, b₂} : Finset (Fin p)).card < (Finset.univ : Finset (Fin p)).card := by
    have hle : ({b₁, b₂} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b₃, _, hb₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₃
  rcases hb₃ with ⟨hb₃₁, hb₃₂⟩
  have hb₁₃ : b₁ ≠ b₃ := Ne.symm hb₃₁
  have h1 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inr b₁) (.inl 0) := by simp
  have h2 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl 0) (.inr b₃) := by simp
  have h3 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inr b₃) (.inl 1) := by simp
  have h4 : (completeBipartiteGraph (Fin 2) (Fin p)).Adj (.inl 1) (.inr b₂) := by simp
  refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))), ?_, rfl⟩
  simp [hb, hb₁₃, hb₃₂]

private lemma exists_isCycle_length_add_of_open_ear {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {u v : V} {P : G.Walk u v} (hP : P.IsPath) {hu : u ∈ H.verts}
    {hv : v ∈ H.verts} (hint : ∀ w ∈ P.support, w ≠ u → w ≠ v → w ∉ H.verts)
    {p : ℕ} (e₀ : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin p))
    {q : (completeBipartiteGraph (Fin 2) (Fin p)).Walk (e₀ ⟨v, hv⟩) (e₀ ⟨u, hu⟩)}
    (hq : q.IsPath) (hqlen : 1 < q.length) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = P.length + q.length := by
  let qH : H.coe.Walk ⟨v, hv⟩ ⟨u, hu⟩ :=
    (q.map e₀.symm.toHom).copy (e₀.symm_apply_apply _) (e₀.symm_apply_apply _)
  have hqH_path : qH.IsPath := by
    simpa [qH] using hq.map e₀.symm.injective
  let Q₀ := qH.map H.hom
  have hv_hom : H.hom ⟨v, hv⟩ = v := Subgraph.hom_apply H ⟨v, hv⟩
  have hu_hom : H.hom ⟨u, hu⟩ = u := Subgraph.hom_apply H ⟨u, hu⟩
  let Q : G.Walk v u := Q₀.copy hv_hom hu_hom
  have hQ_path : Q.IsPath :=
    (Walk.isPath_copy Q₀ hv_hom hu_hom).mpr (hqH_path.map Subtype.val_injective)
  have hQ_len : Q.length = q.length := by
    dsimp only [Q, Q₀, qH]
    rw [Walk.length_copy, Walk.length_map, Walk.length_copy, Walk.length_map]
  have hdisj : P.support.tail.Disjoint Q.support.tail := by
    intro w hwP hwQ
    have hwu : w ≠ u := fun h ↦ hP.start_notMem_tail_support (h ▸ hwP)
    have hwv : w ≠ v := fun h ↦ hQ_path.start_notMem_tail_support (h ▸ hwQ)
    have hw_notH : w ∉ H.verts := hint w (List.mem_of_mem_tail hwP) hwu hwv
    have hwQ_supp : w ∈ Q.support := List.mem_of_mem_tail hwQ
    dsimp only [Q, Q₀] at hwQ_supp
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hwQ_supp
    obtain ⟨z, _, rfl⟩ := hwQ_supp
    exact hw_notH z.2
  refine ⟨P.append Q, hP.isCycle_append hQ_path hdisj (Or.inr (hQ_len ▸ hqlen)), ?_⟩
  rw [Walk.length_append, hQ_len]

private lemma adjoin_iso_completeBipartiteGraph_succ {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {u v : V} {P : G.Walk u v} (hP : P.IsPath) (hu : u ∈ H.verts)
    (hv : v ∈ H.verts) (huv : u ≠ v) (hint : ∀ w ∈ P.support, w ≠ u → w ≠ v → w ∉ H.verts)
    (hedge : ∀ f ∈ P.edges, f ∉ H.edgeSet) (hPlen : P.length = 2)
    {p : ℕ} (e₀ : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin p))
    {a₁ a₂ : Fin 2} (ha₁ : e₀ ⟨u, hu⟩ = .inl a₁) (ha₂ : e₀ ⟨v, hv⟩ = .inl a₂) :
    Nonempty ((Ear.«open» P hP hu hv huv hint hedge).adjoin.coe ≃g
      completeBipartiteGraph (Fin 2) (Fin (p + 1))) := by
  have ha_ne : a₁ ≠ a₂ := by
    intro h
    apply huv
    have hinj : (⟨u, hu⟩ : H.verts) = ⟨v, hv⟩ := e₀.injective (ha₁.trans (h ▸ ha₂.symm))
    exact congrArg Subtype.val hinj
  have ha_cover : ∀ a : Fin 2, a = a₁ ∨ a = a₂ := by
    intro a; fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a <;> simp_all
  rcases P with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
  · simp at hPlen
  · simp at hPlen
  swap
  · simp at hPlen
  rename_i w
  let e : G.Ear H := Ear.«open» (Walk.cons h₁ (Walk.cons h₂ Walk.nil)) hP hu hv huv hint hedge
  have hHK : H ≤ e.adjoin := e.le_adjoin
  have hpK : (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).toSubgraph ≤ e.adjoin :=
    (Ear.toSubgraph_open ..) ▸ e.toSubgraph_le_adjoin
  have hw_notH : w ∉ H.verts := hint w (by simp) h₁.ne' h₂.ne
  have hwK : w ∈ e.adjoin.verts := hpK.1 (by simp)
  let ι : H.verts → e.adjoin.verts := fun q ↦ ⟨q.1, hHK.1 q.2⟩
  let ψ : Fin 2 ⊕ Fin (p + 1) → e.adjoin.verts :=
    Sum.elim (fun a ↦ ι (e₀.symm (.inl a)))
      (Fin.lastCases ⟨w, hwK⟩ fun i ↦ ι (e₀.symm (.inr i)))
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : e.adjoin.verts → V) h)
  have hι_ne_w : ∀ q : H.verts, ι q ≠ ⟨w, hwK⟩ := by
    intro q h
    have hval : q.1 = w := congrArg (Subtype.val : e.adjoin.verts → V) h
    exact hw_notH (hval ▸ q.2)
  have hψ_inj : Function.Injective ψ := by
    rintro (a | j) (a' | j') h
    · exact congrArg Sum.inl (Sum.inl.inj (e₀.symm.injective (hι_inj h)))
    · refine j'.lastCases ?_ (fun i ↦ ?_) h
      · intro h'; exact (hι_ne_w _ (by simpa [ψ] using h')).elim
      · intro h'
        have hi : e₀.symm (.inl a) = e₀.symm (.inr i) := hι_inj (by simpa [ψ] using h')
        exact absurd (e₀.symm.injective hi) (by simp)
    · refine j.lastCases ?_ (fun i ↦ ?_) h
      · intro h'; exact (hι_ne_w _ (by simpa [ψ] using h'.symm)).elim
      · intro h'
        have hi : e₀.symm (.inr i) = e₀.symm (.inl a') := hι_inj (by simpa [ψ] using h')
        exact absurd (e₀.symm.injective hi) (by simp)
    · refine j.lastCases ?_ (fun i ↦ ?_) h
      · refine j'.lastCases (fun _ ↦ rfl) (fun i' h' ↦ ?_)
        exact (hι_ne_w _ (by simpa [ψ] using h'.symm)).elim
      · refine j'.lastCases (fun h' ↦ ?_) (fun i' h' ↦ ?_)
        · exact (hι_ne_w _ (by simpa [ψ] using h')).elim
        · have hi : e₀.symm (.inr i) = e₀.symm (.inr i') := hι_inj (by simpa [ψ] using h')
          exact congrArg (fun k : Fin p ↦ Sum.inr k.castSucc)
            (Sum.inr.inj (e₀.symm.injective hi))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ H.verts ∨ z ∈ (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).toSubgraph.verts := by
      have hz2 := hz
      rwa [e.verts_adjoin, Ear.toSubgraph_open] at hz2
    rcases hz' with hzH | hzp
    · rcases hq : e₀ ⟨z, hzH⟩ with a | i
      · refine ⟨.inl a, Subtype.ext ?_⟩
        simp [ψ, ι, ← hq]
      · refine ⟨.inr i.castSucc, Subtype.ext ?_⟩
        simp [ψ, ι, ← hq]
    · simp only [Walk.mem_verts_toSubgraph, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzp
      rcases hzp with rfl | rfl | rfl
      · exact ⟨.inl a₁, Subtype.ext (by simp [ψ, ι, ← ha₁])⟩
      · exact ⟨.inr (Fin.last p), Subtype.ext (by simp [ψ])⟩
      · exact ⟨.inl a₂, Subtype.ext (by simp [ψ, ι, ← ha₂])⟩
  have hH_adj : ∀ q₁ q₂ : H.verts, e.adjoin.Adj q₁.1 q₂.1 ↔ H.coe.Adj q₁ q₂ := by
    intro q₁ q₂
    have hnoP : ¬(Walk.cons h₁ (Walk.cons h₂ Walk.nil)).toSubgraph.Adj q₁.1 q₂.1 := by
      rw [Walk.adj_toSubgraph_iff_mem_edges]
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      rintro ((⟨_, hqw⟩ | ⟨hqw, _⟩) | (⟨hqw, _⟩ | ⟨_, hqw⟩))
      · exact hw_notH (hqw ▸ q₂.2)
      · exact hw_notH (hqw ▸ q₁.2)
      · exact hw_notH (hqw ▸ q₁.2)
      · exact hw_notH (hqw ▸ q₂.2)
    rw [e.adj_adjoin, Ear.toSubgraph_open, or_iff_left hnoP, H.coe_adj]
  have hw_adj : ∀ q : H.verts, e.adjoin.Adj q.1 w ↔ q = ⟨u, hu⟩ ∨ q = ⟨v, hv⟩ := by
    intro q
    have hnoH : ¬H.Adj q.1 w := fun h ↦ hw_notH (H.edge_vert h.symm)
    rw [e.adj_adjoin, Ear.toSubgraph_open, or_iff_right hnoH, Walk.adj_toSubgraph_iff_mem_edges]
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, Subtype.ext_iff]
    constructor
    · rintro ((⟨hqu, _⟩ | ⟨hqw, _⟩) | (⟨hqw, _⟩ | ⟨hqv, _⟩))
      · exact Or.inl hqu
      · exact (hw_notH (hqw ▸ q.2)).elim
      · exact (hw_notH (hqw ▸ q.2)).elim
      · exact Or.inr hqv
    · rintro (rfl | rfl) <;> simp
  have hψ_inl : ∀ a : Fin 2, (ψ (.inl a)).1 = (e₀.symm (.inl a)).1 := fun _ ↦ rfl
  have hψ_last : (ψ (.inr (Fin.last p))).1 = w := by simp [ψ]
  have hψ_cast : ∀ i : Fin p, (ψ (.inr i.castSucc)).1 = (e₀.symm (.inr i)).1 :=
    fun _ ↦ by simp [ψ, ι]
  refine ⟨({ Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩ with
    map_rel_iff' := fun {s₁ s₂} ↦ ?_ } :
      completeBipartiteGraph (Fin 2) (Fin (p + 1)) ≃g e.adjoin.coe).symm⟩
  change e.adjoin.Adj (ψ s₁).1 (ψ s₂).1 ↔
    (completeBipartiteGraph (Fin 2) (Fin (p + 1))).Adj s₁ s₂
  rcases s₁ with a | j <;> rcases s₂ with a' | j'
  · rw [hψ_inl, hψ_inl, hH_adj, e₀.symm.map_adj_iff]
    simp
  · refine j'.lastCases ?_ (fun i' ↦ ?_)
    · have hrhs : (completeBipartiteGraph (Fin 2) (Fin (p + 1))).Adj (.inl a) (.inr (Fin.last p)) :=
        by simp
      rw [iff_true_right hrhs, hψ_inl, hψ_last, hw_adj]
      rcases ha_cover a with rfl | rfl
      · exact Or.inl (by rw [← ha₁, e₀.symm_apply_apply])
      · exact Or.inr (by rw [← ha₂, e₀.symm_apply_apply])
    · rw [hψ_inl, hψ_cast, hH_adj, e₀.symm.map_adj_iff]
      simp
  · refine j.lastCases ?_ (fun i ↦ ?_)
    · have hrhs :
        (completeBipartiteGraph (Fin 2) (Fin (p + 1))).Adj (.inr (Fin.last p)) (.inl a') := by simp
      rw [iff_true_right hrhs, hψ_last, hψ_inl, e.adjoin.adj_comm, hw_adj]
      rcases ha_cover a' with rfl | rfl
      · exact Or.inl (by rw [← ha₁, e₀.symm_apply_apply])
      · exact Or.inr (by rw [← ha₂, e₀.symm_apply_apply])
    · rw [hψ_cast, hψ_inl, hH_adj, e₀.symm.map_adj_iff]
      simp
  · have hrhs : ¬(completeBipartiteGraph (Fin 2) (Fin (p + 1))).Adj (.inr j) (.inr j') := by simp
    rw [iff_false_right hrhs]
    refine j.lastCases ?_ (fun i ↦ ?_)
    · refine j'.lastCases ?_ (fun i' ↦ ?_)
      · rw [hψ_last]
        exact e.adjoin.loopless.irrefl w
      · rw [hψ_last, hψ_cast, e.adjoin.adj_comm, hw_adj]
        rintro (h | h)
        · have := (congrArg e₀ h).trans ha₁
          simp at this
        · have := (congrArg e₀ h).trans ha₂
          simp at this
    · refine j'.lastCases ?_ (fun i' ↦ ?_)
      · rw [hψ_cast, hψ_last, hw_adj]
        rintro (h | h)
        · have := (congrArg e₀ h).trans ha₁
          simp at this
        · have := (congrArg e₀ h).trans ha₂
          simp at this
      · rw [hψ_cast, hψ_cast, hH_adj, e₀.symm.map_adj_iff]
        simp

private lemma open_ear_step_completeBipartiteGraph {V : Type*} {G : SimpleGraph V}
    (hcyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length = 4)
    {H : G.Subgraph} {e : G.Ear H} (he : e.kind = .«open»)
    {p : ℕ} (hp : 2 ≤ p) (e₀ : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin p)) :
    Nonempty (e.adjoin.coe ≃g completeBipartiteGraph (Fin 2) (Fin (p + 1))) := by
  cases e with
  | closed => exact EarKind.noConfusion ((Ear.kind_closed ..).symm.trans he)
  | @«open» u v P hP hu hv huv hint hedge =>
    have hux_ne_vy : e₀ ⟨u, hu⟩ ≠ e₀ ⟨v, hv⟩ :=
      e₀.injective.ne fun h ↦ huv (congrArg Subtype.val h)
    have hPlen_pos : 1 ≤ P.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
    -- Step 1: `P` cannot be a single edge (`P.length ≠ 1`), else `G` has a 3-cycle.
    have hPlen_ne_one : P.length ≠ 1 := by
      intro h1
      have hnotH : ¬H.Adj u v := by
        intro hH
        have hmem : s(u, v) ∈ P.edges := by
          rcases P with _ | ⟨_, _ | _⟩
          · simp at h1
          · simp
          · simp at h1
        exact hedge s(u, v) hmem (Subgraph.mem_edgeSet.mpr hH)
      have hnotK : ¬(completeBipartiteGraph (Fin 2) (Fin p)).Adj (e₀ ⟨u, hu⟩) (e₀ ⟨v, hv⟩) := by
        rwa [e₀.map_adj_iff, Subgraph.coe_adj]
      rcases hxu : e₀ ⟨u, hu⟩ with a₁ | b₁ <;> rcases hxv : e₀ ⟨v, hv⟩ with a₂ | b₂
      · have ha : a₂ ≠ a₁ := by rintro rfl; exact hux_ne_vy (hxu.trans hxv.symm)
        obtain ⟨q, hq, hqlen⟩ := exists_path_length_two_inl hp ha
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [h1, hqlen] at hclen
        omega
      · exact hnotK (by simp [hxu, hxv])
      · exact hnotK (by simp [hxu, hxv])
      · have hb : b₂ ≠ b₁ := by rintro rfl; exact hux_ne_vy (hxu.trans hxv.symm)
        obtain ⟨q, hq, hqlen⟩ := exists_path_length_two_inr hb
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [h1, hqlen] at hclen
        omega
    -- Step 2: `P.length = 2`, else closing `P` with a short path in `H` gives length ≥ 5.
    have hPlen_two : P.length = 2 := by
      by_contra hne2
      have hPlen3 : 3 ≤ P.length := by omega
      rcases hxu : e₀ ⟨u, hu⟩ with a₁ | b₁ <;> rcases hxv : e₀ ⟨v, hv⟩ with a₂ | b₂
      · have ha : a₂ ≠ a₁ := by rintro rfl; exact hux_ne_vy (hxu.trans hxv.symm)
        obtain ⟨q, hq, hqlen⟩ := exists_path_length_two_inl hp ha
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [hqlen] at hclen
        omega
      · obtain ⟨q, hq, hqlen⟩ := exists_path_length_three_inl_inr hp a₁ b₂
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.reverse.copy hxv.symm hxu.symm) (by simpa using hq.reverse) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [hqlen] at hclen
        omega
      · obtain ⟨q, hq, hqlen⟩ := exists_path_length_three_inl_inr hp a₂ b₁
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [hqlen] at hclen
        omega
      · have hb : b₂ ≠ b₁ := by rintro rfl; exact hux_ne_vy (hxu.trans hxv.symm)
        obtain ⟨q, hq, hqlen⟩ := exists_path_length_two_inr hb
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [hqlen] at hclen
        omega
    -- Step 3: Analyze the parts of `e₀ ⟨u, hu⟩` and `e₀ ⟨v, hv⟩`.
    rcases hxu : e₀ ⟨u, hu⟩ with a₁ | b₁ <;> rcases hxv : e₀ ⟨v, hv⟩ with a₂ | b₂
    · exact adjoin_iso_completeBipartiteGraph_succ hP hu hv huv hint hedge hPlen_two e₀ hxu hxv
    · exfalso
      obtain ⟨q, hq, hqlen⟩ := exists_path_length_three_inl_inr hp a₁ b₂
      obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
        (q := q.reverse.copy hxv.symm hxu.symm) (by simpa using hq.reverse) (by simp [hqlen])
      have h4 := hcyc u c hc
      simp [hPlen_two, hqlen] at hclen
      omega
    · exfalso
      obtain ⟨q, hq, hqlen⟩ := exists_path_length_three_inl_inr hp a₂ b₁
      obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
        (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
      have h4 := hcyc u c hc
      simp [hPlen_two, hqlen] at hclen
      omega
    · rcases eq_or_lt_of_le hp with rfl | hp3
      · let e₀' : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
          (completeBipartiteGraphCommIso (Fin 2) (Fin 2)).comp e₀
        have hxu' : e₀' ⟨u, hu⟩ = .inl b₁ := by simp [e₀', completeBipartiteGraphCommIso, hxu]
        have hxv' : e₀' ⟨v, hv⟩ = .inl b₂ := by simp [e₀', completeBipartiteGraphCommIso, hxv]
        exact adjoin_iso_completeBipartiteGraph_succ hP hu hv huv hint hedge hPlen_two e₀' hxu' hxv'
      · exfalso
        have hb : b₂ ≠ b₁ := by rintro rfl; exact hux_ne_vy (hxu.trans hxv.symm)
        obtain ⟨q, hq, hqlen⟩ := exists_path_length_four_inr hp3 hb
        obtain ⟨c, hc, hclen⟩ := exists_isCycle_length_add_of_open_ear hP hint e₀
          (q := q.copy hxv.symm hxu.symm) (by simpa using hq) (by simp [hqlen])
        have h4 := hcyc u c hc
        simp [hPlen_two, hqlen] at hclen
        omega

/-- Every finite `2`-vertex-connected graph `G` on `n ≥ 4` vertices in which every cycle has
length `4` is isomorphic to `completeBipartiteGraph (Fin 2) (Fin (Nat.card V - 2))`. -/
theorem nonempty_iso_completeBipartiteGraph_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hn : 4 ≤ Nat.card V)
    (hcyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length = 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin (Nat.card V - 2))) := by
  have : Nontrivial V :=
    Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide : 1 < 4) hn)
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  obtain ⟨c₀, hc₀⟩ :=
    exists_isCycle_of_two_le_isEdgeReachable huv₀ le_rfl (h2.isEdgeConnected u₀ v₀)
  obtain ⟨d, hd, hinit⟩ := h2.exists_isOpen_earDecomposition_initial_eq c₀ hc₀
  have htop : ∃ p : ℕ, 2 ≤ p ∧
      Nonempty ((⊤ : G.Subgraph).coe ≃g completeBipartiteGraph (Fin 2) (Fin p)) := by
    refine d.final_induction
      (P := fun K ↦ ∃ p : ℕ, 2 ≤ p ∧ Nonempty (K.coe ≃g completeBipartiteGraph (Fin 2) (Fin p)))
      ?_ (fun i ih ↦ ?_)
    · refine ⟨2, le_rfl, ?_⟩
      rw [hinit]
      have hc₀_len : c₀.length = 4 := hcyc u₀ c₀ hc₀
      let e_cyc : c₀.toSubgraph.coe ≃g cycleGraph 4 :=
        hc₀_len ▸ isCycleIsoCycleGraph hc₀
      exact ⟨cycleGraphFourIsoCompleteBipartite.comp e_cyc⟩
    · obtain ⟨p, hp, ⟨e₀⟩⟩ := ih
      exact ⟨p + 1, by omega,
        open_ear_step_completeBipartiteGraph hcyc (hd.earAt_kind_eq_open i) hp e₀⟩
  obtain ⟨p, _, ⟨e_top⟩⟩ := htop
  let eG : G ≃g completeBipartiteGraph (Fin 2) (Fin p) := e_top.comp Subgraph.topIso.symm
  have hcard : Nat.card V = 2 + p := by
    rw [Nat.card_congr eG.toEquiv]
    simp [Nat.card_eq_fintype_card]
  have hp_eq : p = Nat.card V - 2 := by omega
  exact hp_eq ▸ ⟨eG⟩

/-! ### 3. Configurations and Fractional Domatic Bound on $K_{2, p}$ -/

private lemma vertexCoverCount_pair_map_inl {p : ℕ} (a a' : Fin 2) :
    vertexCoverCount
      (Finset.univ.val.map fun i : Fin p ↦ ({Sum.inl a, Sum.inr i} : Finset (Fin 2 ⊕ Fin p)))
      (.inl a') = if a' = a then p else 0 := by
  simp only [vertexCoverCount_def, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def, Function.comp_apply]
  by_cases ha : a' = a
  · subst ha
    have hflt : (Finset.univ.filter fun i : Fin p ↦
        (Sum.inl a' : Fin 2 ⊕ Fin p) ∈ ({Sum.inl a', Sum.inr i} : Finset (Fin 2 ⊕ Fin p))) =
        Finset.univ := by ext i; simp
    rw [hflt]
    simp
  · have hflt : (Finset.univ.filter fun i : Fin p ↦
        (Sum.inl a' : Fin 2 ⊕ Fin p) ∈ ({Sum.inl a, Sum.inr i} : Finset (Fin 2 ⊕ Fin p))) =
        ∅ := by ext i; simp [ha]
    rw [hflt]
    simp [ha]

private lemma vertexCoverCount_pair_map_inr {p : ℕ} (a : Fin 2) (j : Fin p) :
    vertexCoverCount
      (Finset.univ.val.map fun i : Fin p ↦ ({Sum.inl a, Sum.inr i} : Finset (Fin 2 ⊕ Fin p)))
      (.inr j) = 1 := by
  simp only [vertexCoverCount_def, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def, Function.comp_apply]
  have hflt : (Finset.univ.filter fun i : Fin p ↦
      (Sum.inr j : Fin 2 ⊕ Fin p) ∈ ({Sum.inl a, Sum.inr i} : Finset (Fin 2 ⊕ Fin p))) = {j} := by
    ext i; simp [eq_comm]
  rw [hflt]
  simp

/-- For every `p ≥ 2`, the complete bipartite graph `K_{2, p}` admits a
`(3p - 2, p)`-configuration. -/
theorem admitsConfig_completeBipartiteGraph_two {p : ℕ} (hp : 2 ≤ p) :
    AdmitsConfig (completeBipartiteGraph (Fin 2) (Fin p)) (3 * p - 2) p := by
  let D₁ : Multiset (Finset (Fin 2 ⊕ Fin p)) :=
    Finset.univ.val.map fun i : Fin p ↦ {.inl 0, .inr i}
  let D₂ : Multiset (Finset (Fin 2 ⊕ Fin p)) :=
    Finset.univ.val.map fun i : Fin p ↦ {.inl 1, .inr i}
  let B : Finset (Fin 2 ⊕ Fin p) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let D₃ : Multiset (Finset (Fin 2 ⊕ Fin p)) := Multiset.replicate (p - 2) B
  rw [admitsConfig_iff]
  refine ⟨D₁ + D₂ + D₃, (isConfig_iff ..).mpr ⟨by omega, ?_, ?_, ?_⟩⟩
  · simp only [D₁, D₂, D₃, Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin, Multiset.card_replicate]
    omega
  · intro S hS
    have hpair_dom : ∀ (a : Fin 2) (i : Fin p),
        (completeBipartiteGraph (Fin 2) (Fin p)).IsDominatingSet
          (({Sum.inl a, Sum.inr i} : Finset (Fin 2 ⊕ Fin p)) : Set (Fin 2 ⊕ Fin p)) := by
      intro a i
      rw [SimpleGraph.isDominatingSet_iff]
      rintro (a' | j) _
      · exact ⟨.inr i, by simp, by simp⟩
      · exact ⟨.inl a, by simp, by simp⟩
    rcases Multiset.mem_add.mp hS with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h1
        exact hpair_dom 0 i
      · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h2
        exact hpair_dom 1 i
    · rw [Multiset.eq_of_mem_replicate h3, SimpleGraph.isDominatingSet_iff]
      rintro (a' | j) hj
      · exact ⟨.inr ⟨0, by omega⟩, by simp [B], by simp⟩
      · exact (hj (by simp [B])).elim
  · rintro (a | j)
    · rw [vertexCoverCount_add, vertexCoverCount_add, vertexCoverCount_pair_map_inl,
        vertexCoverCount_pair_map_inl, vertexCoverCount_replicate]
      fin_cases a <;> simp [B]
    · rw [vertexCoverCount_add, vertexCoverCount_add, vertexCoverCount_pair_map_inr,
        vertexCoverCount_pair_map_inr, vertexCoverCount_replicate]
      have hmemB : (Sum.inr j : Fin 2 ⊕ Fin p) ∈ B := by simp [B]
      simp only [hmemB, ↓reduceIte]
      omega

/-- Lower bound on the fractional domatic number of `K_{2, p}`: for every `p ≥ 2`,
`(3 * p - 2) / p ≤ fracDomaticNumber (completeBipartiteGraph (Fin 2) (Fin p))`. -/
theorem fracDomaticNumber_completeBipartiteGraph_two_ge {p : ℕ} (hp : 2 ≤ p) :
    ((3 * (p : ℝ) - 2) / (p : ℝ)) ≤
      fracDomaticNumber (completeBipartiteGraph (Fin 2) (Fin p)) := by
  have : Nonempty (Fin 2 ⊕ Fin p) := ⟨.inl 0⟩
  have hle := (admitsConfig_completeBipartiteGraph_two hp).div_le_fracDomaticNumber
  have hcast : ((3 * p - 2 : ℕ) : ℝ) = 3 * (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rwa [hcast] at hle

/-- For every `p ≥ 3`, the fractional domatic number of `K_{2, p}` is at least `7 / 3`. -/
theorem seven_thirds_le_fracDomaticNumber_completeBipartiteGraph_two {p : ℕ} (hp : 3 ≤ p) :
    (7 : ℝ) / 3 ≤ fracDomaticNumber (completeBipartiteGraph (Fin 2) (Fin p)) := by
  refine le_trans ?_ (fracDomaticNumber_completeBipartiteGraph_two_ge (by omega))
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- For every `p ≥ 3`, the fractional domatic number of `K_{2, p}` is strictly greater than `2`. -/
theorem two_lt_fracDomaticNumber_completeBipartiteGraph_two {p : ℕ} (hp : 3 ≤ p) :
    2 < fracDomaticNumber (completeBipartiteGraph (Fin 2) (Fin p)) :=
  lt_of_lt_of_le (by norm_num : (2 : ℝ) < 7 / 3)
    (seven_thirds_le_fracDomaticNumber_completeBipartiteGraph_two hp)

end Papers.arxiv_2302_11668
