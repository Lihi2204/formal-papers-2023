module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Papers.arxiv_2303_01964.ConnectedInducedSubgraphs

/-!
# Pendant Vertices, Pendant Edges, and Canonical Extremal Graph Families $J_{n, b}$

This module defines pendant vertices (`pendantVertexSet`,
`pendantVertexCount`) and pendant edges (`IsPendantEdge`) on arbitrary
simple graphs without `[DecidableRel]` assumptions, and constructs the three canonical extremal
graph families on `Fin n` used in the bridge- and pendant-maximization theorems of
`arXiv:2303.01964v1`:
1. `cliqueStarGraph` ($J_{n, b}$ for $b < n - 2$, identifying vertex `0` of
   $K_{n - b}$ with the central vertex of $S_{b + 1}$ via `SimpleGraph.glue`),
2. `subdividedStarGraph` ($J_{n, n - 2}$, inserting vertex `1` into an edge of
   $S_{n - 1}$), and
3. `starDisjointSingleton` ($S_{n - 1} \sqcup K_1$).

## Main declarations

- **Pendant vertices and pendant edges**:
  `pendantVertexSet`, `pendantVertexSet_def`,
  `mem_pendantVertexSet_iff`, `mem_pendantVertexSet_iff_degree_eq_one`,
  `pendantVertexCount`, `pendantVertexCount_def`,
  `pendantVertexCount_eq_of_iso`, `IsPendantEdge`,
  `isPendantEdge_def`, `isPendantEdge_iff`,
  `isPendantEdge_mk_iff`, `IsPendantEdge.isBridge`,
  `isPendantEdge_map_iff_of_iso`, `not_adj_of_mem_pendantVertexSet`,
  `natCard_pendantEdge_eq_pendantVertexCount`.
- **Clique-star extremal family `cliqueStarGraph` ($J_{n, b}$)**:
  `cliqueStarGraph`, `cliqueStarGraph_def`,
  `cliqueStarGraph_adj`, `instDecidableRelCliqueStarGraphAdj`,
  `cliqueStarGraph_zero_right`, `cliqueStarGraph_sub_one`,
  `cliqueStarPointIso`, `cliqueStarGraphIsoGlue`,
  `connected_cliqueStarGraph`, `pendantVertexCount_cliqueStarGraph`,
  `pendantVertexCount_cliqueStarGraph_sub_one`,
  `connectedInducedSubgraphCount_cliqueStarGraph`.
- **Subdivided star `subdividedStarGraph` ($J_{n, n - 2}$) and `starDisjointSingleton`**:
  `subdividedStarGraph`, `subdividedStarGraph_def`,
  `subdividedStarGraph_adj`, `instDecidableRelSubdividedStarGraphAdj`,
  `isTree_subdividedStarGraph`, `pendantVertexCount_subdividedStarGraph`,
  `connectedInducedSubgraphCount_subdividedStarGraph`,
  `starDisjointSingleton`, `starDisjointSingleton_def`,
  `starDisjointSingleton_adj`, `instDecidableRelStarDisjointSingletonAdj`,
  `not_connected_starDisjointSingleton`,
  `connectedInducedSubgraphCount_starDisjointSingleton`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 2, line 304: pendant edges, pendant vertices, and the star graph $S_n$.
  - Section 2, line 306: construction of $J_{n, b}$ for $b < n - 2$ (`cliqueStarGraph`,
    `cliqueStarGraphIsoGlue`) and for $b = n - 2$ (`subdividedStarGraph`), and exact $\eta$-counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Pendant vertices and pendant edges -/

section Pendant

variable {V W : Type*}

/-- The set of pendant vertices (leaves) of a simple graph `G`, defined as the vertices whose
neighbor set in `G` has natural cardinality `1`. -/
def pendantVertexSet (G : SimpleGraph V) : Set V :=
  {v : V | (G.neighborSet v).ncard = 1}

/-- Explicit set-builder unfolding of `pendantVertexSet`. -/
theorem pendantVertexSet_def (G : SimpleGraph V) :
    pendantVertexSet G = {v : V | (G.neighborSet v).ncard = 1} := (rfl)

@[simp, grind =] theorem mem_pendantVertexSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ (pendantVertexSet G) ↔ (G.neighborSet v).ncard = 1 := .rfl

/-- On a finite vertex type with decidable adjacency, a vertex belongs to `(pendantVertexSet G)` if
and only if its degree in `G` equals `1`. -/
theorem mem_pendantVertexSet_iff_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} :
    v ∈ (pendantVertexSet G) ↔ G.degree v = 1 := by
  have hcard : (G.neighborSet v).ncard = G.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  rw [mem_pendantVertexSet_iff, hcard]

/-- A vertex belongs to `(pendantVertexSet G)` if and only if its neighbor set in `G` is a
singleton. -/
theorem mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton {G : SimpleGraph V} {v : V} :
    v ∈ (pendantVertexSet G) ↔ ∃ u : V, G.neighborSet v = {u} := by
  rw [mem_pendantVertexSet_iff, Set.ncard_eq_one]

/-- Every pendant vertex `v ∈ (pendantVertexSet G)` has a unique adjacent vertex in `G`. -/
theorem existsUnique_adj_of_mem_pendantVertexSet {G : SimpleGraph V} {v : V}
    (hv : v ∈ (pendantVertexSet G)) : ∃! u : V, G.Adj v u := by
  obtain ⟨u, hu⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hv
  refine ⟨u, ?_, fun w hw ↦ ?_⟩
  · have hmem : u ∈ G.neighborSet v := hu ▸ Set.mem_singleton u
    exact hmem
  · have hmem : w ∈ ({u} : Set V) := hu ▸ hw
    exact Set.mem_singleton_iff.mp hmem

/-- Conversely, any vertex with a unique neighbor in `G` belongs to `(pendantVertexSet G)`. -/
theorem mem_pendantVertexSet_of_existsUnique_adj {G : SimpleGraph V} {v : V}
    (h : ∃! u : V, G.Adj v u) : v ∈ (pendantVertexSet G) := by
  obtain ⟨u, hvu, hunique⟩ := h
  rw [mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton]
  exact ⟨u, Set.ext fun w ↦ ⟨fun hw ↦ Set.mem_singleton_iff.mpr (hunique w hw),
    fun hw ↦ Set.mem_singleton_iff.mp hw ▸ hvu⟩⟩

/-- The number of pendant vertices of `G`, defined as `Nat.card (pendantVertexSet G)`. -/
noncomputable def pendantVertexCount (G : SimpleGraph V) : ℕ :=
  Nat.card (pendantVertexSet G)

/-- Definitional unfolding of `pendantVertexCount`. -/
theorem pendantVertexCount_def (G : SimpleGraph V) :
    pendantVertexCount G = Nat.card (pendantVertexSet G) := (rfl)

/-- An edge `e : Sym2 V` is a pendant edge of `G` if `e` is an edge of `G` and at least one of its
endpoints is a pendant vertex of `G`. -/
def IsPendantEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ v ∈ e, v ∈ (pendantVertexSet G)

/-- Definitional unfolding of `IsPendantEdge`. -/
theorem isPendantEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    IsPendantEdge G e ↔ e ∈ G.edgeSet ∧ ∃ v ∈ e, v ∈ (pendantVertexSet G) := .rfl

@[simp, grind =] theorem isPendantEdge_iff {G : SimpleGraph V} {e : Sym2 V} :
    IsPendantEdge G e ↔ e ∈ G.edgeSet ∧ ∃ v ∈ e, v ∈ (pendantVertexSet G) := .rfl

/-- Characterization of `IsPendantEdge` on an unordered pair `s(u, w)`. -/
@[grind =] theorem isPendantEdge_mk_iff {G : SimpleGraph V} {u w : V} :
    IsPendantEdge G s(u, w) ↔
      G.Adj u w ∧ (u ∈ (pendantVertexSet G) ∨ w ∈ (pendantVertexSet G)) := by
  rw [isPendantEdge_iff, mem_edgeSet]
  refine and_congr_right' ⟨fun ⟨v, hv, hvp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact .inl hvp
    · exact .inr hvp
  · rcases h with h | h
    · exact ⟨u, Sym2.mem_mk_left u w, h⟩
    · exact ⟨w, Sym2.mem_mk_right u w, h⟩

/-- Every pendant edge of `G` is a bridge of `G`. -/
theorem IsPendantEdge.isBridge {G : SimpleGraph V} {e : Sym2 V} (he : IsPendantEdge G e) :
    G.IsBridge e := by
  induction e with | h u w
  obtain ⟨hadj, hpend⟩ := isPendantEdge_mk_iff.mp he
  have haux : ∀ {x y : V}, G.Adj x y → x ∈ (pendantVertexSet G) → G.IsBridge s(x, y) := by
    intro x y hxy hx
    obtain ⟨z, hz⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hx
    have hzy : y = z := Set.mem_singleton_iff.mp (hz ▸ hxy)
    rw [isBridge_iff]
    refine not_reachable_of_neighborSet_left_eq_empty hxy.ne ?_
    ext t
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hxt hne
    have htz : t = z := Set.mem_singleton_iff.mp (hz ▸ hxt)
    exact hne (by rw [htz, hzy])
  rcases hpend with hu | hw
  · exact haux hadj hu
  · rw [Sym2.eq_swap]
    exact haux hadj.symm hw

/-- A graph isomorphism preserves membership in `pendantVertexSet`. -/
theorem apply_mem_pendantVertexSet_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {v : V} :
    f v ∈ pendantVertexSet H ↔ v ∈ pendantVertexSet G := by
  rw [mem_pendantVertexSet_iff, mem_pendantVertexSet_iff, ← f.image_neighborSet,
    Set.ncard_image_of_injective _ f.injective]

/-- Isomorphic graphs have equal `pendantVertexCount`. -/
theorem pendantVertexCount_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    pendantVertexCount G = pendantVertexCount H := by
  rw [pendantVertexCount_def, pendantVertexCount_def]
  exact Nat.card_congr
    { toFun := fun v ↦ ⟨f v.1, (apply_mem_pendantVertexSet_iff_of_iso f).mpr v.2⟩
      invFun := fun w ↦ ⟨f.symm w.1,
        (apply_mem_pendantVertexSet_iff_of_iso f.symm (v := w.1)).mpr w.2⟩
      left_inv := fun v ↦ Subtype.ext (f.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (f.apply_symm_apply w.1) }

/-- A graph isomorphism preserves pendant edges via `Sym2.map`. -/
theorem isPendantEdge_map_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {e : Sym2 V} :
    IsPendantEdge H (e.map f) ↔ IsPendantEdge G e := by
  induction e with | h u w
  change IsPendantEdge H s(f u, f w) ↔ IsPendantEdge G s(u, w)
  rw [isPendantEdge_mk_iff, isPendantEdge_mk_iff, f.map_adj_iff,
    apply_mem_pendantVertexSet_iff_of_iso f, apply_mem_pendantVertexSet_iff_of_iso f]

/-- On a connected graph of order at least `3`, no two pendant vertices are adjacent. -/
theorem not_adj_of_mem_pendantVertexSet [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) {u w : V}
    (hu : u ∈ (pendantVertexSet G)) (hw : w ∈ (pendantVertexSet G)) :
    ¬ G.Adj u w := by
  intro hadj
  obtain ⟨u', hu'⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hu
  obtain ⟨w', hw'⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hw
  have hwu' : w = u' := Set.mem_singleton_iff.mp (hu' ▸ hadj)
  have huw' : u = w' := Set.mem_singleton_iff.mp (hw' ▸ hadj.symm)
  have hu_eq : G.neighborSet u = {w} := hwu' ▸ hu'
  have hw_eq : G.neighborSet w = {u} := huw' ▸ hw'
  have hpair_lt : ({u, w} : Set V).ncard < (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ]
    have hle1 := Set.ncard_insert_le u {w}
    rw [Set.ncard_singleton] at hle1
    omega
  obtain ⟨z, -, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hpair_lt
  obtain ⟨p⟩ := hconn u z
  have hmem_pair : ∀ {x y : V} (q : G.Walk x y), x ∈ ({u, w} : Set V) → y ∈ ({u, w} : Set V) := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons a b c hab _ ih =>
      apply ih
      rcases hx with rfl | hx'
      · have hb : b ∈ ({w} : Set V) := hu_eq ▸ hab
        exact Set.mem_insert_of_mem a hb
      · rw [Set.mem_singleton_iff.mp hx'] at hab
        have hb : b = u := Set.mem_singleton_iff.mp (hw_eq ▸ hab)
        exact hb ▸ Set.mem_insert u {w}
  exact hz (hmem_pair p (Set.mem_insert u {w}))

/-- On a connected finite graph of order at least `3`, sending each pendant vertex `v` to the edge
joining `v` to its unique neighbor gives an equivalence onto `{e : Sym2 V | IsPendantEdge G e}`. -/
noncomputable def pendantVertexEquivPendantEdge [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    (pendantVertexSet G) ≃ {e : Sym2 V | IsPendantEdge G e} where
  toFun v :=
    let u := (existsUnique_adj_of_mem_pendantVertexSet v.2).choose
    have hvu : G.Adj v.1 u := (existsUnique_adj_of_mem_pendantVertexSet v.2).choose_spec.1
    ⟨s(v.1, u), isPendantEdge_mk_iff.mpr ⟨hvu, .inl v.2⟩⟩
  invFun e := ⟨(isPendantEdge_iff.mp e.2).2.choose, (isPendantEdge_iff.mp e.2).2.choose_spec.2⟩
  left_inv v := by
    ext
    dsimp only
    set u := (existsUnique_adj_of_mem_pendantVertexSet v.2).choose
    have hvu : G.Adj v.1 u := (existsUnique_adj_of_mem_pendantVertexSet v.2).choose_spec.1
    set hex : ∃ w : V, w ∈ s(v.1, u) ∧ w ∈ (pendantVertexSet G) :=
      (isPendantEdge_iff.mp (isPendantEdge_mk_iff.mpr ⟨hvu, .inl v.2⟩)).2
    rcases Sym2.mem_iff.mp hex.choose_spec.1 with h | h
    · exact h
    · exfalso
      exact not_adj_of_mem_pendantVertexSet hconn hcard v.2 (h ▸ hex.choose_spec.2) hvu
  right_inv e := by
    rcases e with ⟨e₀, he₀⟩
    apply Subtype.ext
    dsimp only
    generalize_proofs hp1 hp2
    obtain ⟨w, hw_eq⟩ := Sym2.mem_iff_exists.mp hp1.choose_spec.1
    have hvw : G.Adj hp1.choose w := G.mem_edgeSet.mp (hw_eq ▸ (isPendantEdge_iff.mp he₀).1)
    have huniq := hp2.choose_spec.2 w hvw
    exact (hw_eq.trans (congrArg (s(hp1.choose, ·)) huniq)).symm

/-- On a connected finite graph of order at least `3`, the number of pendant edges equals the
number of pendant vertices. -/
theorem natCard_pendantEdge_eq_pendantVertexCount [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    Nat.card {e : Sym2 V | IsPendantEdge G e} = (pendantVertexCount G) := by
  rw [pendantVertexCount_def]
  exact (Nat.card_congr (pendantVertexEquivPendantEdge hconn hcard)).symm

end Pendant

/-! ### Three canonical extremal graph families on `Fin n` -/

section CliqueStarGraph

/-- The clique-star extremal graph $J_{n, b}$ on `Fin n` (for $b < n - 2$, obtained by identifying
vertex `0` of $K_{n - b}$ with the central vertex of $S_{b + 1}$; also equal to $K_n$ at $b = 0$
and $S_n$ at $b = n - 1$). Vertex `0` is universal and vertices `< n - b` form a clique. -/
def cliqueStarGraph (n b : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val < n - b ∧ j.val < n - b))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (.inr ∘ .inl)
    (fun h' ↦ h'.elim .inl fun hc ↦ .inr (.inr ⟨hc.2, hc.1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `cliqueStarGraph`. -/
theorem cliqueStarGraph_def (n b : ℕ) :
    cliqueStarGraph n b =
      { Adj := fun i j ↦ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val < n - b ∧ j.val < n - b))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (.inr ∘ .inl)
          (fun h' ↦ h'.elim .inl fun hc ↦ .inr (.inr ⟨hc.2, hc.1⟩))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem cliqueStarGraph_adj {n b : ℕ} {i j : Fin n} :
    (cliqueStarGraph n b).Adj i j ↔
      i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val < n - b ∧ j.val < n - b)) := .rfl

/-- Decidable adjacency relation on `cliqueStarGraph n b`. -/
instance instDecidableRelCliqueStarGraphAdj (n b : ℕ) :
    DecidableRel (cliqueStarGraph n b).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val < n - b ∧ j.val < n - b))))

@[simp] theorem cliqueStarGraph_zero_right (n : ℕ) : cliqueStarGraph n 0 = ⊤ := by
  ext i j
  simp [i.isLt, j.isLt]

/-- At $b = n - 1$ (with $1 \le n$), `cliqueStarGraph n (n - 1)` coincides with the star graph
`starGraph ⟨0, hn⟩`. -/
theorem cliqueStarGraph_sub_one {n : ℕ} (hn : 1 ≤ n) :
    cliqueStarGraph n (n - 1) = starGraph ⟨0, hn⟩ := by
  ext i j
  rw [cliqueStarGraph_adj, starGraph_adj]
  refine and_congr_right' ?_
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub]
  simp only [Fin.ext_iff]
  omega

/-- Canonical singleton isomorphism between vertex `0` of $K_{n - b}$ and the central vertex `0`
of `starGraph (0 : Fin (b + 1))`. -/
def cliqueStarPointIso {n b : ℕ} (hnb : b + 1 ≤ n) :
    (⊤ : SimpleGraph (Fin (n - b))).induce ({⟨0, by omega⟩} : Set (Fin (n - b))) ≃g
      (starGraph (0 : Fin (b + 1))).induce ({0} : Set (Fin (b + 1))) where
  toFun _ := ⟨0, Set.mem_singleton 0⟩
  invFun _ := ⟨⟨0, by omega⟩, Set.mem_singleton _⟩
  left_inv x := Subtype.ext (Set.mem_singleton_iff.mp x.2).symm
  right_inv y := Subtype.ext (Set.mem_singleton_iff.mp y.2).symm
  map_rel_iff' := @fun x y ↦ by
    have hxy : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)
    subst hxy
    simp

/-- Explicit graph isomorphism identifying `cliqueStarGraph n b` (for $b + 1 \le n$) with the
induced-subgraph gluing of $K_{n - b}$ and $S_{b + 1}$ at their `0` vertices via
`SimpleGraph.glue`. -/
noncomputable def cliqueStarGraphIsoGlue {n b : ℕ} (hnb : b + 1 ≤ n) :
    cliqueStarGraph n b ≃g SimpleGraph.glue (cliqueStarPointIso hnb) := by
  let φ := cliqueStarPointIso hnb
  let zA : Fin (n - b) := ⟨0, by omega⟩
  let fwd : Fin n → GluingVertex φ := fun i ↦
    if hi : i.val < n - b then
      gluingInl φ ⟨i.val, hi⟩
    else
      gluingInr φ ⟨i.val - (n - b) + 1, by omega⟩
  let bwdSum : Fin (n - b) ⊕ {y : Fin (b + 1) // y ∉ ({0} : Set (Fin (b + 1)))} → Fin n := fun
    | .inl a => ⟨a.val, by omega⟩
    | .inr y => ⟨n - b + (y.1.val - 1), by
        have hy0 : y.1 ≠ 0 := y.2
        have hypos : 1 ≤ y.1.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
        omega⟩
  let eVert : Fin n ≃ GluingVertex φ :=
    { toFun := fwd
      invFun := fun u ↦ bwdSum (gluingVertexEquivSum φ u)
      left_inv := fun i ↦ by
        dsimp only [fwd, bwdSum]
        split_ifs with hi
        · rw [gluingVertexEquivSum_inl]
        · have hmem : ⟨i.val - (n - b) + 1, (by omega : i.val - (n - b) + 1 < b + 1)⟩ ∉
              ({0} : Set (Fin (b + 1))) := by
            simp only [Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
            omega
          rw [gluingVertexEquivSum_inr_of_notMem φ hmem]
          ext
          dsimp only
          omega
      right_inv := fun u ↦ by
        obtain ⟨s, rfl⟩ := (gluingVertexEquivSum φ).symm.surjective u
        dsimp only
        rw [Equiv.apply_symm_apply]
        rcases s with a | ⟨y, hy⟩
        · dsimp only [bwdSum, fwd]
          rw [dite_eq_left a.isLt, gluingVertexEquivSum_symm_inl]
        · have hy0 : y ≠ 0 := hy
          have hypos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
          dsimp only [bwdSum, fwd]
          have hnotlt : ¬ (n - b + (y.val - 1) < n - b) := by omega
          rw [dite_eq_right hnotlt, gluingVertexEquivSum_symm_inr]
          congr 1
          ext
          dsimp only
          omega }
  refine
    { toEquiv := eVert
      map_rel_iff' := @fun i j ↦ ?_ }
  change (glue φ).Adj (fwd i) (fwd j) ↔ (cliqueStarGraph n b).Adj i j
  have hinl0_eq_inr0 : gluingInl φ zA = gluingInr φ 0 :=
    gluingInl_apply_eq_gluingInr φ ⟨zA, Set.mem_singleton zA⟩
  dsimp only [fwd]
  split_ifs with hi hj hj
  · rw [glue_adj_inl_inl, top_adj, cliqueStarGraph_adj]
    simp only [ne_eq, Fin.ext_iff, hi, hj, and_self, or_true, and_true]
  · by_cases hi0 : i.val = 0
    · have hia : (⟨i.val, hi⟩ : Fin (n - b)) = zA := Fin.ext hi0
      rw [hia, hinl0_eq_inr0, glue_adj_inr_inr, starGraph_adj, cliqueStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, true_or, and_true]
      omega
    · have hni : (⟨i.val, hi⟩ : Fin (n - b)) ∉ ({zA} : Set (Fin (n - b))) := by
        simp [zA, Fin.ext_iff, hi0]
      have hnj : (⟨j.val - (n - b) + 1, by omega⟩ : Fin (b + 1)) ∉ ({0} : Set (Fin (b + 1))) := by
        simp [Fin.ext_iff]
      refine ⟨fun hadj ↦ (not_glue_adj_inl_inr φ hni hnj hadj).elim, ?_⟩
      rw [cliqueStarGraph_adj]
      rintro ⟨_, h⟩
      omega
  · by_cases hj0 : j.val = 0
    · have hja : (⟨j.val, hj⟩ : Fin (n - b)) = zA := Fin.ext hj0
      rw [hja, hinl0_eq_inr0, glue_adj_inr_inr, starGraph_adj, cliqueStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, or_true, and_true]
      omega
    · have hnj : (⟨j.val, hj⟩ : Fin (n - b)) ∉ ({zA} : Set (Fin (n - b))) := by
        simp [zA, Fin.ext_iff, hj0]
      have hni : (⟨i.val - (n - b) + 1, by omega⟩ : Fin (b + 1)) ∉ ({0} : Set (Fin (b + 1))) := by
        simp [Fin.ext_iff]
      refine ⟨fun hadj ↦ (not_glue_adj_inl_inr φ hnj hni hadj.symm).elim, ?_⟩
      rw [cliqueStarGraph_adj]
      rintro ⟨_, h⟩
      omega
  · rw [glue_adj_inr_inr, starGraph_adj, cliqueStarGraph_adj]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    omega

/-- Vertex `⟨0, hn⟩` is universal in `cliqueStarGraph n b`. -/
theorem isUniversal_cliqueStarGraph_zero {n b : ℕ} (hn : 1 ≤ n) :
    (cliqueStarGraph n b).IsUniversal ⟨0, hn⟩ :=
  fun _ hne ↦ cliqueStarGraph_adj.mpr ⟨hne, .inl rfl⟩

/-- For $1 \le n$, `cliqueStarGraph n b` is connected. -/
theorem connected_cliqueStarGraph {n b : ℕ} (hn : 1 ≤ n) :
    (cliqueStarGraph n b).Connected :=
  Connected.of_isUniversal (isUniversal_cliqueStarGraph_zero hn)

/-- For $b + 2 < n$, the pendant vertices of `cliqueStarGraph n b` are precisely the $b$ vertices
`i` satisfying `n - b ≤ i.val`. -/
theorem pendantVertexSet_cliqueStarGraph {n b : ℕ} (hb : b + 2 < n) :
    (pendantVertexSet (cliqueStarGraph n b)) = {i : Fin n | n - b ≤ i.val} := by
  ext i
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hge
    have hlt : i.val < n - b := Nat.lt_of_not_ge hge
    obtain ⟨u, hu⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hp
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have h01_ne : v0 ≠ v1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have h02_ne : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    have h12_ne : v1 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    by_cases hi0 : i.val = 0
    · have ha1 : v1 ∈ (cliqueStarGraph n b).neighborSet i :=
        cliqueStarGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v1] at this; omega,
          .inl hi0⟩
      have ha2 : v2 ∈ (cliqueStarGraph n b).neighborSet i :=
        cliqueStarGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v2] at this; omega,
          .inl hi0⟩
      exact h12_ne ((Set.mem_singleton_iff.mp (hu ▸ ha1)).trans
        (Set.mem_singleton_iff.mp (hu ▸ ha2)).symm)
    · have ha0 : v0 ∈ (cliqueStarGraph n b).neighborSet i :=
        cliqueStarGraph_adj.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), .inr (.inl rfl)⟩
      by_cases hi1 : i.val = 1
      · have ha2 : v2 ∈ (cliqueStarGraph n b).neighborSet i :=
          cliqueStarGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v2] at this; omega,
            .inr (.inr ⟨hlt, show 2 < n - b by omega⟩)⟩
        exact h02_ne ((Set.mem_singleton_iff.mp (hu ▸ ha0)).trans
          (Set.mem_singleton_iff.mp (hu ▸ ha2)).symm)
      · have ha1 : v1 ∈ (cliqueStarGraph n b).neighborSet i :=
          cliqueStarGraph_adj.mpr ⟨fun h ↦ hi1 (congrArg Fin.val h),
            .inr (.inr ⟨hlt, show 1 < n - b by omega⟩)⟩
        exact h01_ne ((Set.mem_singleton_iff.mp (hu ▸ ha0)).trans
          (Set.mem_singleton_iff.mp (hu ▸ ha1)).symm)
  · have hi' : n - b ≤ i.val := hi
    refine mem_pendantVertexSet_of_existsUnique_adj ⟨⟨0, by omega⟩, ?_, fun j hj ↦ ?_⟩
    · change (cliqueStarGraph n b).Adj i ⟨0, by omega⟩
      rw [cliqueStarGraph_adj]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, .inr (.inl rfl)⟩
    · change (cliqueStarGraph n b).Adj i j at hj
      rw [cliqueStarGraph_adj] at hj
      ext
      dsimp only
      omega

/-- For $b + 2 < n$, `cliqueStarGraph n b` has exactly $b$ pendant vertices. -/
theorem pendantVertexCount_cliqueStarGraph {n b : ℕ} (hb : b + 2 < n) :
    (pendantVertexCount (cliqueStarGraph n b)) = b := by
  rw [pendantVertexCount_def, pendantVertexSet_cliqueStarGraph hb]
  refine (Nat.card_congr ?_).trans (Nat.card_fin b)
  exact
    { toFun := fun x ↦ ⟨x.1.val - (n - b), by
        have := x.1.isLt; have : n - b ≤ x.1.val := x.2; omega⟩
      invFun := fun k ↦ ⟨⟨n - b + k.val, by omega⟩, by dsimp; omega⟩
      left_inv := fun x ↦ by ext; dsimp; have : n - b ≤ x.1.val := x.2; omega
      right_inv := fun k ↦ by ext; dsimp; omega }

/-- For $3 \le n$, `cliqueStarGraph n (n - 1)` (the star graph $S_n$) has `n - 1` pendant
vertices. -/
theorem pendantVertexCount_cliqueStarGraph_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (pendantVertexCount (cliqueStarGraph n (n - 1))) = n - 1 := by
  rw [cliqueStarGraph_sub_one (by omega), pendantVertexCount_def]
  let z : Fin n := ⟨0, by omega⟩
  have hset : (pendantVertexSet (starGraph z)) = ({z}ᶜ : Set (Fin n)) := by
    ext i
    rw [mem_pendantVertexSet_iff_degree_eq_one, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hdeg hiz ↦ ?_, fun hiz ↦ degree_starGraph_of_ne_center hiz⟩
    rw [hiz, degree_starGraph_center, Fintype.card_fin] at hdeg
    omega
  rw [hset]
  have h := Set.ncard_add_ncard_compl ({z} : Set (Fin n))
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_fin] at h
  omega

/-- Exact closed-form connected induced subgraph count for `cliqueStarGraph n b` when $1 \le n$ and
$b \le n - 1$: $\eta(J_{n, b}) = 2^{n - 1} + 2^{n - 1 - b} - 1 + b$. -/
theorem connectedInducedSubgraphCount_cliqueStarGraph {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n - 1) :
    (connectedInducedSubgraphCount (cliqueStarGraph n b)) =
      2 ^ (n - 1) + 2 ^ (n - 1 - b) - 1 + b := by
  let z : Fin n := ⟨0, hn⟩
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add (cliqueStarGraph n b) z,
    connectedInducedSubgraphCountAt_of_isUniversal (isUniversal_cliqueStarGraph_zero hn),
    Nat.card_fin]
  let W := ({z}ᶜ : Set (Fin n))
  let H := (cliqueStarGraph n b).induce W
  let A : Set W := {x : W | x.1.val < n - b}
  have hno : ∀ a ∈ A, ∀ y ∉ A, ¬ H.Adj a y := by
    intro a ha y hy hadj
    have ha0 : a.1.val ≠ 0 := fun h ↦ a.2 (Fin.ext h)
    have hy0 : y.1.val ≠ 0 := fun h ↦ y.2 (Fin.ext h)
    have hny : ¬ y.1.val < n - b := hy
    rw [induce_adj, cliqueStarGraph_adj] at hadj
    rcases hadj.2 with h | h | ⟨_, hy_lt⟩
    · exact ha0 h
    · exact hy0 h
    · exact hny hy_lt
  have hA_top : H.induce A = ⊤ := by
    ext ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    rw [induce_adj, induce_adj, cliqueStarGraph_adj, top_adj]
    exact ⟨fun h heq ↦ h.1 (congrArg Subtype.val (Subtype.mk.inj heq)),
      fun hne ↦ ⟨fun heq ↦ hne (Subtype.ext (Subtype.ext heq)), .inr (.inr ⟨ha₁, ha₂⟩)⟩⟩
  have hAc_bot : H.induce (Aᶜ : Set W) = ⊥ := by
    ext ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    have hy₁0 : y₁.1.val ≠ 0 := fun h ↦ y₁.2 (Fin.ext h)
    have hy₂0 : y₂.1.val ≠ 0 := fun h ↦ y₂.2 (Fin.ext h)
    have hny₁ : ¬ y₁.1.val < n - b := hy₁
    rw [induce_adj, induce_adj, cliqueStarGraph_adj, bot_adj]
    refine ⟨?_, False.elim⟩
    rintro ⟨_, h | h | ⟨h₁, _⟩⟩
    · exact hy₁0 h
    · exact hy₂0 h
    · exact hny₁ h₁
  have hcardA : Nat.card A = n - 1 - b := by
    refine (Nat.card_congr ?_).trans (Nat.card_fin (n - 1 - b))
    exact
      { toFun := fun x ↦ ⟨x.1.1.val - 1, by
          have hx0 : x.1.1.val ≠ 0 := fun h ↦ x.1.2 (Fin.ext h)
          have hlt : x.1.1.val < n - b := x.2
          omega⟩
        invFun := fun k ↦ ⟨⟨⟨k.val + 1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp [z] at this; omega⟩,
          show k.val + 1 < n - b by omega⟩
        left_inv := fun x ↦ by
          have hx0 : x.1.1.val ≠ 0 := fun h ↦ x.1.2 (Fin.ext h)
          ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
  have hcardAc : Nat.card (Aᶜ : Set W) = b := by
    refine (Nat.card_congr ?_).trans (Nat.card_fin b)
    exact
      { toFun := fun x ↦ ⟨x.1.1.val - (n - b), by
          have := x.1.1.isLt
          have hge : ¬ x.1.1.val < n - b := x.2
          omega⟩
        invFun := fun k ↦ ⟨⟨⟨n - b + k.val, by omega⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp [z] at this; omega⟩,
          show ¬ (n - b + k.val < n - b) by omega⟩
        left_inv := fun x ↦ by
          have hge : ¬ x.1.1.val < n - b := x.2
          ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
  have hH_count : (connectedInducedSubgraphCount H) = (2 ^ (n - 1 - b) - 1) + b := by
    rw [connectedInducedSubgraphCount_of_compl_no_edges hno, hA_top, hAc_bot,
      connectedInducedSubgraphCount_top, connectedInducedSubgraphCount_bot, hcardA, hcardAc]
  have hp1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (n - 1 - b) := Nat.one_le_two_pow
  change (connectedInducedSubgraphCount H) + 2 ^ (n - 1) =
    2 ^ (n - 1) + 2 ^ (n - 1 - b) - 1 + b
  rw [hH_count]
  omega

end CliqueStarGraph

section SubdividedStarAndDisjoint

/-- The subdivided star extremal graph $J_{n, n - 2}$ on `Fin n` (obtained by inserting vertex `1`
into an edge of $S_{n - 1}$): vertex `0` is adjacent to `1` and all vertices `k` with `3 ≤ k.val`,
and vertex `1` is adjacent to `2`. -/
def subdividedStarGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((i.val = 0 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
      (j.val = 0 ∧ (i.val = 1 ∨ 3 ≤ i.val)) ∨
      (i.val = 1 ∧ j.val = 2) ∨
      (j.val = 1 ∧ i.val = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h0 | h0 | h1 | h1
    · exact .inr (.inl h0)
    · exact .inl h0
    · exact .inr (.inr (.inr h1))
    · exact .inr (.inr (.inl h1))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `subdividedStarGraph`. -/
theorem subdividedStarGraph_def (n : ℕ) :
    subdividedStarGraph n =
      { Adj := fun i j ↦ i ≠ j ∧
          ((i.val = 0 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
            (j.val = 0 ∧ (i.val = 1 ∨ 3 ≤ i.val)) ∨
            (i.val = 1 ∧ j.val = 2) ∨
            (j.val = 1 ∧ i.val = 2))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
          rcases h.2 with h0 | h0 | h1 | h1
          · exact .inr (.inl h0)
          · exact .inl h0
          · exact .inr (.inr (.inr h1))
          · exact .inr (.inr (.inl h1))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem subdividedStarGraph_adj {n : ℕ} {i j : Fin n} :
    (subdividedStarGraph n).Adj i j ↔ i ≠ j ∧
      ((i.val = 0 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
        (j.val = 0 ∧ (i.val = 1 ∨ 3 ≤ i.val)) ∨
        (i.val = 1 ∧ j.val = 2) ∨
        (j.val = 1 ∧ i.val = 2)) := .rfl

/-- Decidable adjacency relation on `subdividedStarGraph n`. -/
instance instDecidableRelSubdividedStarGraphAdj (n : ℕ) :
    DecidableRel (subdividedStarGraph n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧
    ((i.val = 0 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
      (j.val = 0 ∧ (i.val = 1 ∨ 3 ≤ i.val)) ∨
      (i.val = 1 ∧ j.val = 2) ∨
      (j.val = 1 ∧ i.val = 2))))

/-- Deleting vertex `⟨2, hn⟩` from `subdividedStarGraph n` ($3 \le n$) yields the star graph
centered at `⟨0, _⟩`. -/
private lemma induce_compl_two_subdividedStarGraph {n : ℕ} (hn : 3 ≤ n) :
    (subdividedStarGraph n).induce ({(⟨2, hn⟩ : Fin n)}ᶜ : Set (Fin n)) =
      starGraph ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi2 : i.val ≠ 2 := fun h ↦ hi (Fin.ext h)
  have hj2 : j.val ≠ 2 := fun h ↦ hj (Fin.ext h)
  rw [induce_adj, subdividedStarGraph_adj, starGraph_adj]
  simp only [ne_eq, Subtype.mk.injEq, Fin.ext_iff]
  omega

/-- For $3 \le n$, `subdividedStarGraph n` is connected. -/
theorem connected_subdividedStarGraph {n : ℕ} (hn : 3 ≤ n) :
    (subdividedStarGraph n).Connected := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, hn⟩
  have hadj01 : (subdividedStarGraph n).Adj v0 v1 :=
    subdividedStarGraph_adj.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h; dsimp [v0, v1] at this; omega, .inl ⟨rfl, .inl rfl⟩⟩
  have hadj12 : (subdividedStarGraph n).Adj v1 v2 :=
    subdividedStarGraph_adj.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h; dsimp [v1, v2] at this; omega, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  have hreach0 : ∀ k : Fin n, (subdividedStarGraph n).Reachable v0 k := fun k ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · exact (Fin.ext hk0 : k = v0) ▸ .rfl
    · rcases eq_or_ne k.val 1 with hk1 | hk1
      · exact (Fin.ext hk1 : k = v1) ▸ hadj01.reachable
      · rcases eq_or_ne k.val 2 with hk2 | hk2
        · exact (Fin.ext hk2 : k = v2) ▸ hadj01.reachable.trans hadj12.reachable
        · exact Adj.reachable (subdividedStarGraph_adj.mpr
            ⟨fun h ↦ hk0 (congrArg Fin.val h).symm, .inl ⟨rfl, .inr (by omega)⟩⟩)
  exact (connected_iff _).mpr ⟨fun u w ↦ (hreach0 u).symm.trans (hreach0 w), ⟨v0⟩⟩

/-- Every edge of `subdividedStarGraph n` is a bridge, so `subdividedStarGraph n` is acyclic, and
for $3 \le n$ it is a tree. -/
theorem isTree_subdividedStarGraph {n : ℕ} (hn : 3 ≤ n) :
    (subdividedStarGraph n).IsTree := by
  refine ⟨connected_subdividedStarGraph hn, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  have haux : ∀ {i j : Fin n}, (subdividedStarGraph n).Adj i j →
      ((i.val = 0 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨ (i.val = 1 ∧ j.val = 2)) →
      (subdividedStarGraph n).IsBridge s(i, j) := by
    intro i j hadj hdir
    rcases hdir with ⟨hi0, hj1 | hj3⟩ | ⟨hi1, hj2⟩
    · rw [isBridge_iff]
      intro ⟨p⟩
      let S : Set (Fin n) := {x : Fin n | x.val = 1 ∨ x.val = 2}
      have hi_not : i ∉ S := by simp [S, hi0]
      have hj_mem : j ∈ S := .inl hj1
      have hstay : ∀ {a b : Fin n} (q : ((subdividedStarGraph n).deleteEdges {s(i, j)}).Walk a b),
          a ∉ S → b ∉ S := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons x y z hxy _ ih =>
          apply ih
          rw [deleteEdges_adj, Set.mem_singleton_iff, subdividedStarGraph_adj] at hxy
          intro hy
          rcases hy with hy1 | hy2
          · have hx0 : x.val = 0 := by simp [S] at ha; omega
            exact hxy.2 (by congr 1 <;> exact Fin.ext (by omega))
          · simp [S] at ha
            omega
      exact hstay p hi_not hj_mem
    · rw [isBridge_iff]
      refine not_reachable_of_neighborSet_right_eq_empty hadj.ne ?_
      ext t
      simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hjt hne
      rw [subdividedStarGraph_adj] at hjt
      have ht0 : t.val = 0 := by omega
      exact hne (by rw [Sym2.eq_swap]; congr 1; exact Fin.ext (ht0.trans hi0.symm))
    · rw [isBridge_iff]
      refine not_reachable_of_neighborSet_right_eq_empty hadj.ne ?_
      ext t
      simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hjt hne
      rw [subdividedStarGraph_adj] at hjt
      have ht1 : t.val = 1 := by omega
      exact hne (by rw [Sym2.eq_swap]; congr 1; exact Fin.ext (ht1.trans hi1.symm))
  intro i j hadj
  rcases (subdividedStarGraph_adj.mp hadj).2 with h | h | h | h
  · exact haux hadj (.inl h)
  · rw [Sym2.eq_swap]; exact haux hadj.symm (.inl h)
  · exact haux hadj (.inr h)
  · rw [Sym2.eq_swap]; exact haux hadj.symm (.inr h)

/-- For $4 \le n$, the pendant vertices of `subdividedStarGraph n` are precisely the $n - 2$
vertices `i` with `2 ≤ i.val`. -/
theorem pendantVertexSet_subdividedStarGraph {n : ℕ} (hn : 4 ≤ n) :
    (pendantVertexSet (subdividedStarGraph n)) = {i : Fin n | 2 ≤ i.val} := by
  ext i
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hlt
    obtain ⟨u, hu⟩ := mem_pendantVertexSet_iff_exists_neighborSet_eq_singleton.mp hp
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩
    by_cases hi0 : i.val = 0
    · have ha1 : v1 ∈ (subdividedStarGraph n).neighborSet i :=
        subdividedStarGraph_adj.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [v1] at this; omega, .inl ⟨hi0, .inl rfl⟩⟩
      have ha3 : v3 ∈ (subdividedStarGraph n).neighborSet i :=
        subdividedStarGraph_adj.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [v3] at this; omega, .inl ⟨hi0, .inr le_rfl⟩⟩
      have h13 : v1 = v3 := (Set.mem_singleton_iff.mp (hu ▸ ha1)).trans
        (Set.mem_singleton_iff.mp (hu ▸ ha3)).symm
      have := congrArg Fin.val h13; dsimp [v1, v3] at this; omega
    · have hilt2 : i.val < 2 := Nat.lt_of_not_ge hlt
      have hi1 : i.val = 1 := by omega
      have ha0 : v0 ∈ (subdividedStarGraph n).neighborSet i :=
        subdividedStarGraph_adj.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [v0] at this; omega, .inr (.inl ⟨rfl, .inl hi1⟩)⟩
      have ha2 : v2 ∈ (subdividedStarGraph n).neighborSet i :=
        subdividedStarGraph_adj.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [v2] at this; omega, .inr (.inr (.inl ⟨hi1, rfl⟩))⟩
      have h02 : v0 = v2 := (Set.mem_singleton_iff.mp (hu ▸ ha0)).trans
        (Set.mem_singleton_iff.mp (hu ▸ ha2)).symm
      have := congrArg Fin.val h02; dsimp [v0, v2] at this; omega
  · have hi' : 2 ≤ i.val := hi
    rcases eq_or_ne i.val 2 with hi2 | hi2
    · refine mem_pendantVertexSet_of_existsUnique_adj ⟨⟨1, by omega⟩, ?_, fun j hj ↦ ?_⟩
      · change (subdividedStarGraph n).Adj i ⟨1, by omega⟩
        rw [subdividedStarGraph_adj]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          .inr (.inr (.inr ⟨rfl, hi2⟩))⟩
      · change (subdividedStarGraph n).Adj i j at hj
        rw [subdividedStarGraph_adj] at hj
        ext; dsimp only; omega
    · refine mem_pendantVertexSet_of_existsUnique_adj ⟨⟨0, by omega⟩, ?_, fun j hj ↦ ?_⟩
      · change (subdividedStarGraph n).Adj i ⟨0, by omega⟩
        rw [subdividedStarGraph_adj]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          .inr (.inl ⟨rfl, .inr (by omega)⟩)⟩
      · change (subdividedStarGraph n).Adj i j at hj
        rw [subdividedStarGraph_adj] at hj
        ext; dsimp only; omega

/-- For $4 \le n$, `subdividedStarGraph n` has exactly $n - 2$ pendant vertices. -/
theorem pendantVertexCount_subdividedStarGraph {n : ℕ} (hn : 4 ≤ n) :
    (pendantVertexCount (subdividedStarGraph n)) = n - 2 := by
  rw [pendantVertexCount_def, pendantVertexSet_subdividedStarGraph hn]
  refine (Nat.card_congr ?_).trans (Nat.card_fin (n - 2))
  exact
    { toFun := fun x ↦ ⟨x.1.val - 2, by have := x.1.isLt; have : 2 ≤ x.1.val := x.2; omega⟩
      invFun := fun k ↦ ⟨⟨k.val + 2, by omega⟩, show 2 ≤ k.val + 2 by omega⟩
      left_inv := fun x ↦ by have : 2 ≤ x.1.val := x.2; ext; dsimp only; omega
      right_inv := fun k ↦ by ext; dsimp only; omega }

/-- Exact connected induced subgraph count for `subdividedStarGraph n` ($3 \le n$):
$\eta(J_{n, n - 2}) = 3 \cdot 2^{n - 3} + n$. -/
theorem connectedInducedSubgraphCount_subdividedStarGraph {n : ℕ} (hn : 3 ≤ n) :
    (connectedInducedSubgraphCount (subdividedStarGraph n)) = 3 * 2 ^ (n - 3) + n := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, hn⟩
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add (subdividedStarGraph n) v2]
  have hcardW : Nat.card ({v2}ᶜ : Set (Fin n)) = n - 1 := by
    have h := Set.ncard_add_ncard_compl ({v2} : Set (Fin n))
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_fin] at h
    omega
  rw [induce_compl_two_subdividedStarGraph hn, connectedInducedSubgraphCount_starGraph, hcardW]
  let P : Set (Fin n) := {v0, v1, v2}
  have hset : (connectedInducedSubgraphSetAt (subdividedStarGraph n)) v2 =
      ({{v2}, {v1, v2}} : Set (Set (Fin n))) ∪ {S : Set (Fin n) | P ⊆ S} := by
    ext S
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · have hv2S : v2 ∈ S := (mem_connectedInducedSubgraphSetAt_iff.mp hS).1
      by_cases hS2 : S = {v2}
      · exact .inl (.inl hS2)
      · obtain ⟨w, hwS, hwN⟩ :=
          nonempty_inter_neighborSet_of_mem_connectedInducedSubgraphSetAt hS hS2
        rw [mem_neighborSet, subdividedStarGraph_adj] at hwN
        have hw1 : w = v1 := Fin.ext (by dsimp [v1, v2] at hwN ⊢; omega)
        rw [hw1] at hwS
        by_cases hS12 : S = {v1, v2}
        · exact .inl (.inr hS12)
        · right
          have hv0S : v0 ∈ S := by
            by_contra hv0_not
            have hex : ∃ z ∈ S, z ≠ v1 ∧ z ≠ v2 := by
              by_contra! hall
              refine hS12 (Set.Subset.antisymm (fun z hz ↦ ?_) ?_)
              · by_cases hz1 : z = v1
                · exact hz1 ▸ Set.mem_insert v1 {v2}
                · exact Set.mem_insert_of_mem v1 (Set.mem_singleton_iff.mpr (hall z hz hz1))
              · intro z hz
                rcases hz with rfl | hz
                · exact hwS
                · exact Set.mem_singleton_iff.mp hz ▸ hv2S
            obtain ⟨z, hzS, hz1, hz2⟩ := hex
            obtain ⟨q⟩ := (mem_connectedInducedSubgraphSetAt_iff.mp hS).2 ⟨v2, hv2S⟩ ⟨z, hzS⟩
            have hstay : ∀ {a b : S} (r : ((subdividedStarGraph n).induce S).Walk a b),
                (a.1 = v1 ∨ a.1 = v2) → (b.1 = v1 ∨ b.1 = v2) := by
              intro a b r ha
              induction r with
              | nil => exact ha
              | @cons x y c hxy _ ih =>
                apply ih
                rw [induce_adj, subdividedStarGraph_adj] at hxy
                have hy_not0 : y.1.val ≠ 0 := fun h0 ↦ hv0_not ((Fin.ext h0 : y.1 = v0) ▸ y.2)
                rcases ha with hx1 | hx2
                · right
                  exact Fin.ext (by rw [hx1] at hxy; dsimp [v1, v2] at hxy ⊢; omega)
                · left
                  exact Fin.ext (by rw [hx2] at hxy; dsimp [v1, v2] at hxy ⊢; omega)
            exact (hstay q (.inr rfl)).elim hz1 hz2
          intro x hx
          rcases hx with rfl | rfl | hx2
          · exact hv0S
          · exact hwS
          · exact Set.mem_singleton_iff.mp hx2 ▸ hv2S
    · rintro ((rfl | rfl) | hPS)
      · exact singleton_mem_connectedInducedSubgraphSetAt v2
      · refine mem_connectedInducedSubgraphSetAt_iff_mem.mpr
          ⟨Set.mem_insert_of_mem v1 (Set.mem_singleton v2), ?_⟩
        rw [pair_mem_connectedInducedSubgraphSet_iff_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega)]
        exact subdividedStarGraph_adj.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega,
            .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
      · have hv0S : v0 ∈ S := hPS (Set.mem_insert v0 _)
        have hv1S : v1 ∈ S := hPS (Set.mem_insert_of_mem v0 (Set.mem_insert v1 _))
        have hv2S : v2 ∈ S := hPS (Set.mem_insert_of_mem v0
          (Set.mem_insert_of_mem v1 (Set.mem_singleton v2)))
        refine mem_connectedInducedSubgraphSetAt_iff.mpr ⟨hv2S, ?_⟩
        have hadj01 : ((subdividedStarGraph n).induce S).Adj ⟨v0, hv0S⟩ ⟨v1, hv1S⟩ :=
          subdividedStarGraph_adj.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [v0, v1] at this; omega, .inl ⟨rfl, .inl rfl⟩⟩
        have hadj12 : ((subdividedStarGraph n).induce S).Adj ⟨v1, hv1S⟩ ⟨v2, hv2S⟩ :=
          subdividedStarGraph_adj.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [v1, v2] at this; omega,
            .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
        have hreach0 : ∀ u : S, ((subdividedStarGraph n).induce S).Reachable ⟨v0, hv0S⟩ u := by
          rintro ⟨u, hu⟩
          rcases eq_or_ne u.val 0 with hu0 | hu0
          · have heq : (⟨u, hu⟩ : S) = ⟨v0, hv0S⟩ := Subtype.ext (Fin.ext hu0)
            exact heq ▸ .rfl
          · rcases eq_or_ne u.val 1 with hu1 | hu1
            · have heq : (⟨u, hu⟩ : S) = ⟨v1, hv1S⟩ := Subtype.ext (Fin.ext hu1)
              exact heq ▸ hadj01.reachable
            · rcases eq_or_ne u.val 2 with hu2 | hu2
              · have heq : (⟨u, hu⟩ : S) = ⟨v2, hv2S⟩ := Subtype.ext (Fin.ext hu2)
                exact heq ▸ hadj01.reachable.trans hadj12.reachable
              · have hadj0u : ((subdividedStarGraph n).induce S).Adj ⟨v0, hv0S⟩ ⟨u, hu⟩ :=
                  subdividedStarGraph_adj.mpr ⟨fun h ↦ hu0 (congrArg Fin.val h).symm,
                    .inl ⟨rfl, .inr (show 3 ≤ u.val by omega)⟩⟩
                exact hadj0u.reachable
        exact (connected_iff _).mpr ⟨fun u w ↦ (hreach0 u).symm.trans (hreach0 w), ⟨⟨v0, hv0S⟩⟩⟩
  have hne_sets : ({v2} : Set (Fin n)) ≠ {v1, v2} := by
    intro h
    have hv1_mem : v1 ∈ ({v2} : Set (Fin n)) := h.symm ▸ Set.mem_insert v1 {v2}
    have := congrArg Fin.val (Set.mem_singleton_iff.mp hv1_mem)
    dsimp [v1, v2] at this; omega
  have hdisj : Disjoint ({{v2}, {v1, v2}} : Set (Set (Fin n))) {S : Set (Fin n) | P ⊆ S} := by
    rw [Set.disjoint_left]
    rintro S (rfl | rfl) hPS
    · have hv0_mem := Set.mem_singleton_iff.mp (hPS (Set.mem_insert v0 _))
      have := congrArg Fin.val hv0_mem; dsimp [v0, v2] at this; omega
    · rcases hPS (Set.mem_insert v0 _) with h01 | h02
      · have := congrArg Fin.val h01; dsimp [v0, v1] at this; omega
      · have := congrArg Fin.val (Set.mem_singleton_iff.mp h02); dsimp [v0, v2] at this; omega
  let eSup : Set (Fin (n - 3)) ≃ {S : Set (Fin n) | P ⊆ S} :=
    { toFun := fun U ↦ ⟨P ∪ (fun k : Fin (n - 3) ↦ (⟨k.val + 3, by omega⟩ : Fin n)) '' U,
        Set.subset_union_left⟩
      invFun := fun S ↦ (fun k : Fin (n - 3) ↦ (⟨k.val + 3, by omega⟩ : Fin n)) ⁻¹' S.1
      left_inv := fun U ↦ by
        ext k
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
        refine ⟨?_, fun hk ↦ .inr ⟨k, hk, rfl⟩⟩
        rintro (hP | ⟨k', hk', heq⟩)
        · rcases hP with h | h | h
          · have := congrArg Fin.val h; dsimp [v0] at this; omega
          · have := congrArg Fin.val h; dsimp [v1] at this; omega
          · have := congrArg Fin.val h; dsimp [v2] at this; omega
        · have hkk' : k' = k := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          exact hkk' ▸ hk'
      right_inv := fun S ↦ Subtype.ext (by
        ext x
        dsimp only
        simp only [Set.mem_union, Set.mem_image, Set.mem_preimage]
        refine ⟨?_, fun hxS ↦ ?_⟩
        · rintro (hxP | ⟨k, hkS, rfl⟩)
          · exact S.2 hxP
          · exact hkS
        · by_cases hx3 : x.val < 3
          · left
            rcases eq_or_ne x.val 0 with hx0 | hx0
            · exact (Fin.ext hx0 : x = v0) ▸ Set.mem_insert v0 _
            · rcases eq_or_ne x.val 1 with hx1 | hx1
              · exact (Fin.ext hx1 : x = v1) ▸ Set.mem_insert_of_mem v0 (Set.mem_insert v1 _)
              · have hx2 : x.val = 2 := by omega
                exact (Fin.ext hx2 : x = v2) ▸
                  Set.mem_insert_of_mem v0 (Set.mem_insert_of_mem v1 (Set.mem_singleton v2))
          · right
            refine ⟨⟨x.val - 3, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            have heq : (⟨x.val - 3 + 3, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
            exact heq.symm ▸ hxS) }
  have hcard_set : Nat.card (Set (Fin (n - 3))) = 2 ^ (n - 3) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
  have hAt : (connectedInducedSubgraphCountAt (subdividedStarGraph n)) v2 = 2 + 2 ^ (n - 3) := by
    rw [connectedInducedSubgraphCountAt_def, hset, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
      Set.ncard_pair hne_sets, ← Nat.card_coe_set_eq, ← Nat.card_congr eSup, hcard_set]
  rw [hAt]
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have heq : n - 2 = (n - 3) + 1 := by omega
    rw [heq, pow_succ']
  rw [hsub1, hpow]
  omega

/-- The disconnected graph $S_{n - 1} \sqcup K_1$ on `Fin n`, consisting of a star centered at `0`
on the first `n - 1` vertices and an isolated vertex at `n - 1`. -/
def starDisjointSingleton (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val = 0 ∨ j.val = 0)
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, h4.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `starDisjointSingleton`. -/
theorem starDisjointSingleton_def (n : ℕ) :
    starDisjointSingleton n =
      { Adj := fun i j ↦ i ≠ j ∧ i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val = 0 ∨ j.val = 0)
        symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, h4.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem starDisjointSingleton_adj {n : ℕ} {i j : Fin n} :
    (starDisjointSingleton n).Adj i j ↔
      i ≠ j ∧ i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val = 0 ∨ j.val = 0) := .rfl

/-- Decidable adjacency relation on `starDisjointSingleton n`. -/
instance instDecidableRelStarDisjointSingletonAdj (n : ℕ) :
    DecidableRel (starDisjointSingleton n).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val = 0 ∨ j.val = 0)))

/-- For $2 \le n$, `starDisjointSingleton n` is disconnected because vertex `n - 1` is isolated. -/
theorem not_connected_starDisjointSingleton {n : ℕ} (hn : 2 ≤ n) :
    ¬ (starDisjointSingleton n).Connected := by
  intro hconn
  let v0 : Fin n := ⟨0, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  have hne : v0 ≠ vn := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, vn] at this; omega
  refine not_reachable_of_neighborSet_right_eq_empty hne ?_ (hconn v0 vn)
  ext t
  simp only [mem_neighborSet, starDisjointSingleton_adj, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hlt, _, _⟩
  dsimp [vn] at hlt
  omega

/-- Exact connected induced subgraph count for `starDisjointSingleton n` ($2 \le n$):
$\eta(S_{n - 1} \sqcup K_1) = 2^{n - 2} + n - 1$. -/
theorem connectedInducedSubgraphCount_starDisjointSingleton {n : ℕ} (hn : 2 ≤ n) :
    (connectedInducedSubgraphCount (starDisjointSingleton n)) = 2 ^ (n - 2) + n - 1 := by
  let vn : Fin n := ⟨n - 1, by omega⟩
  let A : Set (Fin n) := ({vn} : Set (Fin n))ᶜ
  have hno : ∀ a ∈ A, ∀ b ∉ A, ¬ (starDisjointSingleton n).Adj a b := by
    intro a _ b hb hadj
    have hbn : b = vn := by simpa [A] using hb
    rw [hbn, starDisjointSingleton_adj] at hadj
    dsimp [vn] at hadj
    omega
  rw [connectedInducedSubgraphCount_of_compl_no_edges hno]
  have hAc : Aᶜ = ({vn} : Set (Fin n)) := compl_compl _
  have hcard_sing : Nat.card ({vn} : Set (Fin n)) = 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  have hcount_Ac :
      (connectedInducedSubgraphCount ((starDisjointSingleton n).induce Aᶜ)) = 1 :=
    connectedInducedSubgraphCount_of_natCard_eq_one _ (hAc ▸ hcard_sing)
  let rA : A := ⟨⟨0, by omega⟩, fun h ↦ by
    have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp [vn] at this; omega⟩
  have hA_star : (starDisjointSingleton n).induce A = starGraph rA := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi_lt : i.val < n - 1 := by
      have hne : i ≠ vn := hi
      have := i.isLt
      by_contra hge
      exact hne (Fin.ext (by dsimp [vn]; omega))
    have hj_lt : j.val < n - 1 := by
      have hne : j ≠ vn := hj
      have := j.isLt
      by_contra hge
      exact hne (Fin.ext (by dsimp [vn]; omega))
    rw [induce_adj, starDisjointSingleton_adj, starGraph_adj]
    simp only [ne_eq, Subtype.mk.injEq, Fin.ext_iff, hi_lt, hj_lt, true_and, rA]
  have hcardA : Nat.card A = n - 1 := by
    have h := Set.ncard_add_ncard_compl ({vn} : Set (Fin n))
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_fin] at h
    dsimp only [A]
    omega
  rw [hA_star, connectedInducedSubgraphCount_starGraph, hcardA, hcount_Ac]
  have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  omega

end SubdividedStarAndDisjoint

end Papers.arxiv_2303_01964
