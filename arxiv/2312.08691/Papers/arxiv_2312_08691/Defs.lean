module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Nandi, "Matrices with simple symmetric
   digraphs and their group inverses", arXiv:2312.08691, https://arxiv.org/abs/2312.08691.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Domination.Corona
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Foundations for Simple Symmetric Digraphs, Class $\mathcal{D}$, Matchings, and Cycle Chains

This module establishes the core definitions and equational/structural APIs for the formalization
of Raju Nandi's preprint *Matrices with simple symmetric digraphs and their group inverses*
(`arXiv:2312.08691`):

1. **Matrix digraphs and simple symmetric digraphs**: `matrixDigraph` ($D(A)$),
   `IsSimpleSymmetric`, bridge to `SimpleGraph` (`toSimpleGraphInclusive` / `toSimpleGraphStrict`),
   combinatorial symmetry with zero diagonal, and strong connectivity vs. simple-graph
   connectivity.
2. **2-cycles, pendant/non-pendant vertices, and class $\mathcal{D}$**: `IsTwoCycle`, `IsPendant`,
   `IsNonPendant`, `pendantSet`, `nonPendantSet`, `IsPendantCycle`, `IsNonPendantCycle`,
   `IsClassD` ($\mathcal{D}$), `digraphBoundary` ($\delta(F)$), and `digraphClosure`
   ($\overline{F}$), including degree-one, boundary, density, and pendant-domination laws.
3. **Cycle matchings, maximum matchings, perfect matchings, and $\Delta_A$**: `IsCycleMatching`,
   `IsVertexMatched`, `IsMaximumMatching`, `IsPerfectMatching`, `maxMatchings` ($\mathbb{M}$),
   `matchedMaxMatchings` ($\mathbb{M}(i)$), `sym2CycleProd`, `matchingProd` ($\eta(M)$), and
   `deltaMatrix` ($\Delta_A$).
4. **Cycle chains, alternating cycle chains, and graphical coefficients**: `chainEdges`,
   `IsCycleChain` ($C_m(i, j)$), `IsAlternatingChain`, `chainPathProd` ($P_m(i, j)$),
   `matchingChainMatchings` ($\mathbb{M}(i, j)$), `IsMaximallyMatchable`, `altChain`,
   `betaBar` ($\beta_{\overline{i,j}}(M)$), `betaEntry` ($\beta_{ij}$), and `muEntry` ($\mu_{ij}$).
5. **Tree, star-tree, and corona digraphs**: `IsTreeDigraph`, `IsStarTreeDigraph`, and
   `IsCoronaDigraph`.

## Main declarations

* `Papers.arxiv_2312_08691.matrixDigraph`, `Papers.arxiv_2312_08691.IsSimpleSymmetric`
* `Papers.arxiv_2312_08691.IsTwoCycle`, `Papers.arxiv_2312_08691.IsPendant`,
  `Papers.arxiv_2312_08691.IsNonPendant`, `Papers.arxiv_2312_08691.IsPendantCycle`,
  `Papers.arxiv_2312_08691.IsNonPendantCycle`, `Papers.arxiv_2312_08691.digraphBoundary`,
  `Papers.arxiv_2312_08691.digraphClosure`, `Papers.arxiv_2312_08691.IsClassD`
* `Papers.arxiv_2312_08691.IsCycleMatching`, `Papers.arxiv_2312_08691.IsMaximumMatching`,
  `Papers.arxiv_2312_08691.IsPerfectMatching`, `Papers.arxiv_2312_08691.maxMatchings`,
  `Papers.arxiv_2312_08691.matchedMaxMatchings`, `Papers.arxiv_2312_08691.sym2CycleProd`,
  `Papers.arxiv_2312_08691.matchingProd`, `Papers.arxiv_2312_08691.deltaMatrix`
* `Papers.arxiv_2312_08691.chainEdges`, `Papers.arxiv_2312_08691.IsCycleChain`,
  `Papers.arxiv_2312_08691.IsAlternatingChain`, `Papers.arxiv_2312_08691.chainPathProd`,
  `Papers.arxiv_2312_08691.matchingChainMatchings`,
  `Papers.arxiv_2312_08691.IsMaximallyMatchable`, `Papers.arxiv_2312_08691.altChain`,
  `Papers.arxiv_2312_08691.betaBar`, `Papers.arxiv_2312_08691.betaEntry`,
  `Papers.arxiv_2312_08691.muEntry`
* `Papers.arxiv_2312_08691.IsTreeDigraph`, `Papers.arxiv_2312_08691.IsStarTreeDigraph`,
  `Papers.arxiv_2312_08691.IsCoronaDigraph`
-/

@[expose] public section

namespace Papers.arxiv_2312_08691

/-! ### 1. Matrix Digraphs and Simple Symmetric Digraphs -/

section MatrixDigraph

variable {V W R : Type*}

/-- The directed graph $D(A)$ associated to a square matrix `A : Matrix V V R`, having a directed
arc `(i, j)` whenever `A i j ≠ 0`. -/
def matrixDigraph [Zero R] (A : Matrix V V R) : Digraph V where
  Adj i j := A i j ≠ 0

/-- Definitional unfolding of `matrixDigraph`. -/
lemma matrixDigraph_def [Zero R] (A : Matrix V V R) :
    matrixDigraph A = ⟨fun i j ↦ A i j ≠ 0⟩ := rfl

/-- Adjacency in `matrixDigraph A` is `A i j ≠ 0`. -/
@[simp, grind =] theorem matrixDigraph_adj [Zero R] (A : Matrix V V R) (i j : V) :
    (matrixDigraph A).Adj i j ↔ A i j ≠ 0 := .rfl

/-- Decidable adjacency instance on `matrixDigraph A` inherited from `DecidableEq R`. -/
scoped instance instDecidableRelMatrixDigraphAdj [Zero R] [DecidableEq R] (A : Matrix V V R) :
    DecidableRel (matrixDigraph A).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (A i j ≠ 0))

/-- The digraph of the zero matrix is `⊥`. -/
@[simp] theorem matrixDigraph_zero [Zero R] :
    matrixDigraph (0 : Matrix V V R) = ⊥ := by
  ext i j
  simp

/-- The digraph of `Aᵀ` is the converse `(matrixDigraph A).reverse`. -/
@[simp] theorem matrixDigraph_transpose [Zero R] (A : Matrix V V R) :
    matrixDigraph A.transpose = (matrixDigraph A).reverse := by
  ext i j
  simp

/-- Simultaneous row-column reindexing commutes with `matrixDigraph`. -/
theorem matrixDigraph_reindex [Zero R] (e : V ≃ W) (A : Matrix V V R) :
    matrixDigraph (A.reindex e e) = (matrixDigraph A).mapEquiv e := by
  ext i j
  simp [Matrix.reindex_apply]

/-- Simultaneous row-column submatrix equivalence commutes with `matrixDigraph`. -/
theorem matrixDigraph_submatrix [Zero R] (e : V ≃ W) (A : Matrix V V R) :
    matrixDigraph (A.submatrix e.symm e.symm) = (matrixDigraph A).mapEquiv e := by
  ext i j
  simp

end MatrixDigraph

section SimpleSymmetric

variable {V W : Type*}

/-- A digraph `D` is a *simple symmetric digraph* if it has no self-loops (`D.IsLoopless`) and
every directed arc has a reverse arc (`D.IsSymmetric`). -/
def IsSimpleSymmetric (D : Digraph V) : Prop :=
  D.IsLoopless ∧ D.IsSymmetric

/-- Definitional unfolding of `IsSimpleSymmetric`. -/
lemma isSimpleSymmetric_def (D : Digraph V) :
    IsSimpleSymmetric D = (D.IsLoopless ∧ D.IsSymmetric) := rfl

/-- Equational characterization of `IsSimpleSymmetric`. -/
@[simp, grind =] theorem isSimpleSymmetric_iff {D : Digraph V} :
    IsSimpleSymmetric D ↔ D.IsLoopless ∧ D.IsSymmetric := .rfl

/-- A simple symmetric digraph is loopless. -/
theorem IsSimpleSymmetric.isLoopless {D : Digraph V} (hD : IsSimpleSymmetric D) : D.IsLoopless :=
  hD.1

/-- A simple symmetric digraph is symmetric. -/
theorem IsSimpleSymmetric.isSymmetric {D : Digraph V} (hD : IsSimpleSymmetric D) : D.IsSymmetric :=
  hD.2

/-- Adjacent vertices in a simple symmetric digraph are distinct. -/
theorem IsSimpleSymmetric.ne_of_adj {D : Digraph V} (hD : IsSimpleSymmetric D) {u v : V}
    (huv : D.Adj u v) : u ≠ v :=
  hD.1.ne_of_adj huv

/-- Adjacency in a simple symmetric digraph is symmetric. -/
theorem IsSimpleSymmetric.adj_symm {D : Digraph V} (hD : IsSimpleSymmetric D) {u v : V}
    (huv : D.Adj u v) : D.Adj v u :=
  hD.2 huv

/-- Adjacency in a simple symmetric digraph commutes in its endpoints. -/
theorem IsSimpleSymmetric.adj_comm {D : Digraph V} (hD : IsSimpleSymmetric D) (u v : V) :
    D.Adj u v ↔ D.Adj v u :=
  ⟨fun h ↦ hD.2 h, fun h ↦ hD.2 h⟩

/-- The bidirected digraph of any simple graph is simple symmetric. -/
theorem isSimpleSymmetric_toDigraph (G : SimpleGraph V) : IsSimpleSymmetric G.toDigraph :=
  ⟨G.isLoopless_toDigraph, G.isSymmetric_toDigraph⟩

/-- Taking `toSimpleGraphInclusive` and `toDigraph` recovers a simple symmetric digraph. -/
theorem IsSimpleSymmetric.toSimpleGraphInclusive_toDigraph {D : Digraph V}
    (hD : IsSimpleSymmetric D) : D.toSimpleGraphInclusive.toDigraph = D := by
  ext u v
  simp only [SimpleGraph.toDigraph_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hadj ↦ hD.2 hadj), fun h ↦ ⟨hD.ne_of_adj h, .inl h⟩⟩

/-- Taking `toSimpleGraphStrict` and `toDigraph` recovers a simple symmetric digraph. -/
theorem IsSimpleSymmetric.toSimpleGraphStrict_toDigraph {D : Digraph V}
    (hD : IsSimpleSymmetric D) : D.toSimpleGraphStrict.toDigraph = D := by
  ext u v
  simp only [SimpleGraph.toDigraph_adj, Digraph.toSimpleGraphStrict]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hD.ne_of_adj h, h, hD.adj_symm h⟩⟩

/-- On a simple symmetric digraph, `toSimpleGraphInclusive` and `toSimpleGraphStrict` coincide. -/
theorem IsSimpleSymmetric.toSimpleGraphInclusive_eq_toSimpleGraphStrict {D : Digraph V}
    (hD : IsSimpleSymmetric D) : D.toSimpleGraphInclusive = D.toSimpleGraphStrict := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.toSimpleGraphStrict]
  exact ⟨fun ⟨hne, hor⟩ ↦ ⟨hne, hor.elim id (fun h ↦ hD.2 h), hor.elim (fun h ↦ hD.2 h) id⟩,
    fun ⟨hne, huv, _⟩ ↦ ⟨hne, .inl huv⟩⟩

/-- For a simple symmetric digraph `D`, `D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v`. -/
theorem IsSimpleSymmetric.toSimpleGraphInclusive_adj {D : Digraph V}
    (hD : IsSimpleSymmetric D) {u v : V} : D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v := by
  have := hD.toSimpleGraphInclusive_toDigraph
  exact (congrArg (fun E : Digraph V ↦ E.Adj u v) this).to_iff

/-- `matrixDigraph A` is simple symmetric if and only if `A` has zero diagonal and is
combinatorially symmetric (`A i j ≠ 0 ↔ A j i ≠ 0`). -/
theorem isSimpleSymmetric_matrixDigraph_iff {R : Type*} [Zero R] (A : Matrix V V R) :
    IsSimpleSymmetric (matrixDigraph A) ↔
      (∀ i, A i i = 0) ∧ (∀ i j, A i j ≠ 0 ↔ A j i ≠ 0) := by
  simp only [isSimpleSymmetric_iff, Digraph.isLoopless_iff, Digraph.isSymmetric_iff,
    matrixDigraph_adj, not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j ↦ ⟨@h2 i j, @h2 j i⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j ↦ (h2 i j).1⟩⟩

/-- Transporting along a vertex bijection preserves and reflects `IsSimpleSymmetric`. -/
theorem isSimpleSymmetric_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    IsSimpleSymmetric (D.mapEquiv e) ↔ IsSimpleSymmetric D := by
  simp only [isSimpleSymmetric_iff, Digraph.isSymmetric_mapEquiv_iff]
  refine and_congr_left fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ h (e.symm w) hw⟩
  exact h (e v) (by simpa using hv)

/-- Digraph isomorphisms preserve and reflect `IsSimpleSymmetric`. -/
theorem isSimpleSymmetric_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsSimpleSymmetric D ↔ IsSimpleSymmetric E := by
  rw [isSimpleSymmetric_iff, isSimpleSymmetric_iff, φ.isLoopless_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact φ.map_rel_iff.mpr (h (φ.map_rel_iff.mp hxy))
  · exact φ.map_rel_iff.mp (h (φ.map_rel_iff.mpr huv))

/-- For a simple symmetric digraph `D`, strong connectivity is equivalent to preconnectivity of
`D.toSimpleGraphInclusive`. -/
theorem IsSimpleSymmetric.isStronglyConnected_iff_preconnected {D : Digraph V}
    (hD : IsSimpleSymmetric D) :
    D.IsStronglyConnected ↔ D.toSimpleGraphInclusive.Preconnected := by
  refine ⟨fun h ↦ h.preconnected, fun h u v ↦ ?_⟩
  obtain ⟨w⟩ := h u v
  induction w with
  | nil => exact .refl
  | cons hadj _ ih =>
    exact .head (hD.toSimpleGraphInclusive_adj.mp hadj) ih

/-- On a nonempty vertex type, a simple symmetric digraph is strongly connected if and only if
`D.toSimpleGraphInclusive` is connected. -/
theorem IsSimpleSymmetric.isStronglyConnected_iff_connected [Nonempty V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) :
    D.IsStronglyConnected ↔ D.toSimpleGraphInclusive.Connected :=
  hD.isStronglyConnected_iff_preconnected.trans
    ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

end SimpleSymmetric

/-! ### 2. 2-Cycles, Pendant Vertices, and Class $\mathcal{D}$ -/

section ClassD

variable {V W : Type*}

/-- An undirected pair `e : Sym2 V` is a *2-cycle* in `D` if its two endpoints are distinct and
both directed arcs between them lie in `D`. -/
def IsTwoCycle (D : Digraph V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun i j ↦ i ≠ j ∧ D.Adj i j ∧ D.Adj j i,
    fun _ _ ↦ propext ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩,
      fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩⟩ e

/-- Definitional unfolding of `IsTwoCycle`. -/
lemma isTwoCycle_def (D : Digraph V) (e : Sym2 V) :
    IsTwoCycle D e =
      Sym2.lift ⟨fun i j ↦ i ≠ j ∧ D.Adj i j ∧ D.Adj j i,
        fun _ _ ↦ propext ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩,
          fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩⟩ e := rfl

/-- Characterization of `IsTwoCycle` on a pair `s(i, j)`. -/
@[simp, grind =] theorem isTwoCycle_mk_iff {D : Digraph V} {i j : V} :
    IsTwoCycle D s(i, j) ↔ i ≠ j ∧ D.Adj i j ∧ D.Adj j i := .rfl

/-- Decidability instance for `IsTwoCycle D`. -/
scoped instance instDecidablePredIsTwoCycle [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    DecidablePred (IsTwoCycle D) := fun e ↦
  Quot.recOnSubsingleton e fun p ↦
    decidable_of_iff (p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1) isTwoCycle_mk_iff.symm

/-- The endpoints of a 2-cycle are distinct. -/
theorem IsTwoCycle.ne {D : Digraph V} {i j : V} (h : IsTwoCycle D s(i, j)) : i ≠ j :=
  (isTwoCycle_mk_iff.mp h).1

/-- A 2-cycle `s(i, j)` yields the directed arc `D.Adj i j`. -/
theorem IsTwoCycle.adj {D : Digraph V} {i j : V} (h : IsTwoCycle D s(i, j)) : D.Adj i j :=
  (isTwoCycle_mk_iff.mp h).2.1

/-- A 2-cycle `s(i, j)` yields the reverse directed arc `D.Adj j i`. -/
theorem IsTwoCycle.adj_symm {D : Digraph V} {i j : V} (h : IsTwoCycle D s(i, j)) : D.Adj j i :=
  (isTwoCycle_mk_iff.mp h).2.2

/-- In a simple symmetric digraph, 2-cycles coincide with edges of `D.toSimpleGraphInclusive`. -/
theorem IsSimpleSymmetric.isTwoCycle_iff_mem_edgeSet {D : Digraph V} (hD : IsSimpleSymmetric D)
    {e : Sym2 V} : IsTwoCycle D e ↔ e ∈ D.toSimpleGraphInclusive.edgeSet := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [isTwoCycle_mk_iff, SimpleGraph.mem_edgeSet, hD.toSimpleGraphInclusive_adj]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ⟨hD.ne_of_adj h1, h1, hD.adj_symm h1⟩⟩

/-- In a simple symmetric digraph, `IsTwoCycle D s(i, j) ↔ D.Adj i j`. -/
theorem IsSimpleSymmetric.isTwoCycle_mk_iff {D : Digraph V} (hD : IsSimpleSymmetric D)
    {i j : V} : IsTwoCycle D s(i, j) ↔ D.Adj i j := by
  rw [Papers.arxiv_2312_08691.isTwoCycle_mk_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hD.ne_of_adj h, h, hD.adj_symm h⟩⟩

/-- Transporting a 2-cycle along a vertex bijection `e : V ≃ W`. -/
@[simp] theorem isTwoCycle_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {p : Sym2 W} :
    IsTwoCycle (D.mapEquiv e) p ↔ IsTwoCycle D (p.map e.symm) := by
  rcases p with ⟨u, v⟩
  simp [Sym2.map_mk, e.symm.injective.ne_iff]

/-- A vertex `i` is *pendant* in `D` if it is incident to a unique 2-cycle of `D`. -/
def IsPendant (D : Digraph V) (i : V) : Prop :=
  ∃! j : V, IsTwoCycle D s(i, j)

/-- Definitional unfolding of `IsPendant`. -/
lemma isPendant_def (D : Digraph V) (i : V) :
    IsPendant D i = ∃! j : V, IsTwoCycle D s(i, j) := rfl

/-- Equational characterization of `IsPendant`. -/
theorem isPendant_iff {D : Digraph V} {i : V} :
    IsPendant D i ↔ ∃! j : V, IsTwoCycle D s(i, j) := .rfl

/-- Decidability instance for `IsPendant D`. -/
scoped instance instDecidablePredIsPendant [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : DecidablePred (IsPendant D) := fun i ↦
  decidable_of_iff (∃ j : V, IsTwoCycle D s(i, j) ∧ ∀ k, IsTwoCycle D s(i, k) → k = j)
    ⟨fun ⟨j, hj, hu⟩ ↦ ⟨j, hj, hu⟩, fun ⟨j, hj, hu⟩ ↦ ⟨j, hj, hu⟩⟩

/-- In a simple symmetric digraph, `i` is pendant if and only if `∃! j, D.Adj i j`. -/
theorem IsSimpleSymmetric.isPendant_iff_existsUnique_adj {D : Digraph V}
    (hD : IsSimpleSymmetric D) {i : V} :
    IsPendant D i ↔ ∃! j : V, D.Adj i j := by
  simp only [isPendant_iff, hD.isTwoCycle_mk_iff]

/-- In a finite simple symmetric digraph, `i` is pendant if and only if its degree in
`D.toSimpleGraphInclusive` is `1`. -/
theorem IsSimpleSymmetric.isPendant_iff_degree_eq_one [Fintype V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) [DecidableRel D.toSimpleGraphInclusive.Adj]
    {i : V} : IsPendant D i ↔ D.toSimpleGraphInclusive.degree i = 1 := by
  rw [hD.isPendant_iff_existsUnique_adj, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  simp only [hD.toSimpleGraphInclusive_adj]

/-- A pendant vertex has a unique incident 2-cycle partner. -/
theorem IsPendant.existsUnique {D : Digraph V} {i : V} (h : IsPendant D i) :
    ∃! j : V, IsTwoCycle D s(i, j) := h

/-- Any two vertices forming 2-cycles with a pendant vertex `i` are equal. -/
theorem IsPendant.eq_of_isTwoCycle {D : Digraph V} {i j k : V} (h : IsPendant D i)
    (hj : IsTwoCycle D s(i, j)) (hk : IsTwoCycle D s(i, k)) : j = k :=
  h.unique hj hk

/-- In a simple symmetric digraph, any two neighbors of a pendant vertex `i` are equal. -/
theorem IsPendant.eq_of_adj {D : Digraph V} (hD : IsSimpleSymmetric D) {i j k : V}
    (h : IsPendant D i) (hj : D.Adj i j) (hk : D.Adj i k) : j = k :=
  h.eq_of_isTwoCycle (hD.isTwoCycle_mk_iff.mpr hj) (hD.isTwoCycle_mk_iff.mpr hk)

/-- Transporting along a vertex bijection preserves and reflects `IsPendant`. -/
@[simp] theorem isPendant_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {w : W} :
    IsPendant (D.mapEquiv e) w ↔ IsPendant D (e.symm w) := by
  simp only [isPendant_iff, isTwoCycle_mapEquiv_iff, Sym2.map_mk]
  refine ⟨fun ⟨j, hj, hu⟩ ↦ ⟨e.symm j, hj, fun k hk ↦ ?_⟩,
    fun ⟨j, hj, hu⟩ ↦ ⟨e j, by simpa using hj, fun k hk ↦ ?_⟩⟩
  · have hke := hu (e k) (by simpa using hk)
    exact (e.symm_apply_apply k).symm.trans (congrArg e.symm hke)
  · exact e.symm.injective ((hu (e.symm k) hk).trans (e.symm_apply_apply j).symm)

/-- A vertex `i` is *non-pendant* in `D` if it is not pendant. -/
def IsNonPendant (D : Digraph V) (i : V) : Prop :=
  ¬ IsPendant D i

/-- Definitional unfolding of `IsNonPendant`. -/
lemma isNonPendant_def (D : Digraph V) (i : V) : IsNonPendant D i = ¬ IsPendant D i := rfl

/-- Equational characterization of `IsNonPendant`. -/
@[simp, grind =] theorem isNonPendant_iff {D : Digraph V} {i : V} :
    IsNonPendant D i ↔ ¬ IsPendant D i := .rfl

/-- Decidability instance for `IsNonPendant D`. -/
scoped instance instDecidablePredIsNonPendant [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : DecidablePred (IsNonPendant D) :=
  fun i ↦ inferInstanceAs (Decidable (¬ IsPendant D i))

/-- Transporting along a vertex bijection preserves and reflects `IsNonPendant`. -/
theorem isNonPendant_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {w : W} :
    IsNonPendant (D.mapEquiv e) w ↔ IsNonPendant D (e.symm w) := by
  simp only [isNonPendant_iff, isPendant_mapEquiv_iff]

/-- The set of pendant vertices of `D`. -/
def pendantSet (D : Digraph V) : Set V := {i | IsPendant D i}

/-- Definitional unfolding of `pendantSet`. -/
lemma pendantSet_def (D : Digraph V) : pendantSet D = {i | IsPendant D i} := rfl

/-- Membership in `pendantSet D`. -/
@[simp, grind =] theorem mem_pendantSet_iff {D : Digraph V} {i : V} :
    i ∈ pendantSet D ↔ IsPendant D i := .rfl

/-- The set of non-pendant vertices of `D`. -/
def nonPendantSet (D : Digraph V) : Set V := {i | IsNonPendant D i}

/-- Definitional unfolding of `nonPendantSet`. -/
lemma nonPendantSet_def (D : Digraph V) : nonPendantSet D = {i | IsNonPendant D i} := rfl

/-- Membership in `nonPendantSet D`. -/
@[simp, grind =] theorem mem_nonPendantSet_iff {D : Digraph V} {i : V} :
    i ∈ nonPendantSet D ↔ IsNonPendant D i := .rfl

/-- `nonPendantSet D` is the complement of `pendantSet D`. -/
theorem nonPendantSet_eq_compl (D : Digraph V) : nonPendantSet D = (pendantSet D)ᶜ := rfl

/-- A 2-cycle `e` is a *pendant cycle* in `D` if at least one of its endpoints is pendant. -/
def IsPendantCycle (D : Digraph V) (e : Sym2 V) : Prop :=
  IsTwoCycle D e ∧ ∃ v ∈ e, IsPendant D v

/-- Definitional unfolding of `IsPendantCycle`. -/
lemma isPendantCycle_def (D : Digraph V) (e : Sym2 V) :
    IsPendantCycle D e = (IsTwoCycle D e ∧ ∃ v ∈ e, IsPendant D v) := rfl

/-- Characterization of `IsPendantCycle` on `s(i, j)`. -/
@[simp, grind =] theorem isPendantCycle_mk_iff {D : Digraph V} {i j : V} :
    IsPendantCycle D s(i, j) ↔ IsTwoCycle D s(i, j) ∧ (IsPendant D i ∨ IsPendant D j) := by
  simp only [isPendantCycle_def, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]

/-- A 2-cycle `e` is a *non-pendant cycle* in `D` if both of its endpoints are non-pendant. -/
def IsNonPendantCycle (D : Digraph V) (e : Sym2 V) : Prop :=
  IsTwoCycle D e ∧ ∀ v ∈ e, IsNonPendant D v

/-- Definitional unfolding of `IsNonPendantCycle`. -/
lemma isNonPendantCycle_def (D : Digraph V) (e : Sym2 V) :
    IsNonPendantCycle D e = (IsTwoCycle D e ∧ ∀ v ∈ e, IsNonPendant D v) := rfl

/-- Characterization of `IsNonPendantCycle` on `s(i, j)`. -/
@[simp, grind =] theorem isNonPendantCycle_mk_iff {D : Digraph V} {i j : V} :
    IsNonPendantCycle D s(i, j) ↔
      IsTwoCycle D s(i, j) ∧ IsNonPendant D i ∧ IsNonPendant D j := by
  simp only [isNonPendantCycle_def, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- A 2-cycle is a non-pendant cycle if and only if it is not a pendant cycle. -/
theorem isNonPendantCycle_iff_not_isPendantCycle {D : Digraph V} {e : Sym2 V}
    (he : IsTwoCycle D e) : IsNonPendantCycle D e ↔ ¬ IsPendantCycle D e := by
  simp [isNonPendantCycle_def, isPendantCycle_def, he, isNonPendant_iff]

/-- Every 2-cycle is either a pendant cycle or a non-pendant cycle. -/
theorem isTwoCycle_iff_isPendantCycle_or_isNonPendantCycle {D : Digraph V} {e : Sym2 V} :
    IsTwoCycle D e ↔ IsPendantCycle D e ∨ IsNonPendantCycle D e := by
  refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
  by_cases hp : IsPendantCycle D e
  · exact .inl hp
  · exact .inr ((isNonPendantCycle_iff_not_isPendantCycle he).mpr hp)

/-- Class $\mathcal{D}$: the class of simple symmetric digraphs in which every non-pendant vertex is
adjacent to at least one pendant vertex. -/
def IsClassD (D : Digraph V) : Prop :=
  D.IsLoopless ∧ D.IsSymmetric ∧ ∀ i : V, IsNonPendant D i → ∃ j : V, IsPendant D j ∧ D.Adj i j

/-- Definitional unfolding of `IsClassD`. -/
lemma isClassD_def (D : Digraph V) :
    IsClassD D =
      (D.IsLoopless ∧ D.IsSymmetric ∧
        ∀ i : V, IsNonPendant D i → ∃ j : V, IsPendant D j ∧ D.Adj i j) := rfl

/-- Equational characterization of `IsClassD`. -/
theorem isClassD_iff {D : Digraph V} :
    IsClassD D ↔
      IsSimpleSymmetric D ∧ ∀ i : V, IsNonPendant D i → ∃ j : V, IsPendant D j ∧ D.Adj i j := by
  rw [isClassD_def, isSimpleSymmetric_def, and_assoc]

/-- Every digraph in class $\mathcal{D}$ is simple symmetric. -/
theorem IsClassD.isSimpleSymmetric {D : Digraph V} (hD : IsClassD D) : IsSimpleSymmetric D :=
  ⟨hD.1, hD.2.1⟩

/-- Every digraph in class $\mathcal{D}$ is loopless. -/
theorem IsClassD.isLoopless {D : Digraph V} (hD : IsClassD D) : D.IsLoopless := hD.1

/-- Every digraph in class $\mathcal{D}$ is symmetric. -/
theorem IsClassD.isSymmetric {D : Digraph V} (hD : IsClassD D) : D.IsSymmetric := hD.2.1

/-- Every non-pendant vertex in a digraph of class $\mathcal{D}$ has a pendant neighbor. -/
theorem IsClassD.exists_pendant_adj {D : Digraph V} (hD : IsClassD D) {i : V}
    (hi : IsNonPendant D i) : ∃ j : V, IsPendant D j ∧ D.Adj i j :=
  hD.2.2 i hi

/-- Domination-set characterization of class $\mathcal{D}$: $P$ dominates $V \setminus P$. -/
theorem isClassD_iff_pendantSet_dominates {D : Digraph V} :
    IsClassD D ↔
      IsSimpleSymmetric D ∧ ∀ i, i ∉ pendantSet D → ∃ j ∈ pendantSet D, D.Adj i j := by
  simp only [isClassD_iff, mem_pendantSet_iff, isNonPendant_iff]

/-- The exterior boundary
$\delta(F) = \{x \in V \setminus F \mid \exists y \in F,\ D.\mathrm{Adj}\ x\ y\}$ of `F` in `D`. -/
def digraphBoundary (D : Digraph V) (F : Set V) : Set V :=
  {x ∈ Fᶜ | ∃ y ∈ F, D.Adj x y}

/-- Definitional unfolding of `digraphBoundary`. -/
lemma digraphBoundary_def (D : Digraph V) (F : Set V) :
    digraphBoundary D F = {x ∈ Fᶜ | ∃ y ∈ F, D.Adj x y} := rfl

/-- Membership characterization for `digraphBoundary`. -/
@[simp, grind =] theorem mem_digraphBoundary_iff {D : Digraph V} {F : Set V} {x : V} :
    x ∈ digraphBoundary D F ↔ x ∉ F ∧ ∃ y ∈ F, D.Adj x y := .rfl

/-- The closed neighborhood closure $\overline{F} = F \cup \delta(F)$ of a vertex set `F` in `D`. -/
def digraphClosure (D : Digraph V) (F : Set V) : Set V :=
  F ∪ digraphBoundary D F

/-- Definitional unfolding of `digraphClosure`. -/
lemma digraphClosure_def (D : Digraph V) (F : Set V) :
    digraphClosure D F = F ∪ digraphBoundary D F := rfl

/-- Membership characterization for `digraphClosure`. -/
@[simp, grind =] theorem mem_digraphClosure_iff {D : Digraph V} {F : Set V} {x : V} :
    x ∈ digraphClosure D F ↔ x ∈ F ∨ ∃ y ∈ F, D.Adj x y := by
  simp only [digraphClosure_def, Set.mem_union, mem_digraphBoundary_iff]
  tauto

/-- Boundary characterization of class $\mathcal{D}$: $\delta(P) = V \setminus P$. -/
theorem isClassD_iff_digraphBoundary_pendantSet_eq_compl {D : Digraph V} :
    IsClassD D ↔
      IsSimpleSymmetric D ∧ digraphBoundary D (pendantSet D) = (pendantSet D)ᶜ := by
  rw [isClassD_iff_pendantSet_dominates]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.Subset.antisymm (fun _ hx ↦ hx.1) fun i hi ↦
    ⟨hi, h i hi⟩, fun h i hi ↦ ?_⟩
  have hmem : i ∈ digraphBoundary D (pendantSet D) := h ▸ hi
  exact hmem.2

/-- Density/closure characterization of class $\mathcal{D}$: $\overline{P} = V$. -/
theorem isClassD_iff_digraphClosure_pendantSet_eq_univ {D : Digraph V} :
    IsClassD D ↔
      IsSimpleSymmetric D ∧ digraphClosure D (pendantSet D) = Set.univ := by
  rw [isClassD_iff_pendantSet_dominates]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun i ↦ ?_,
    fun h i hi ↦ ?_⟩
  · by_cases hip : i ∈ pendantSet D
    · exact mem_digraphClosure_iff.mpr (.inl hip)
    · exact mem_digraphClosure_iff.mpr (.inr (h i hip))
  · have hmem := mem_digraphClosure_iff.mp (h ▸ Set.mem_univ i)
    exact hmem.resolve_left hi

/-- Transporting along a vertex bijection preserves and reflects `IsClassD`. -/
@[simp] theorem isClassD_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    IsClassD (D.mapEquiv e) ↔ IsClassD D := by
  simp only [isClassD_iff, isSimpleSymmetric_mapEquiv_iff, isNonPendant_mapEquiv_iff,
    isPendant_mapEquiv_iff, Digraph.mapEquiv_adj]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨j, hj, hadj⟩ := h (e i) (by simpa using hi)
    exact ⟨e.symm j, hj, by simpa using hadj⟩
  · obtain ⟨j, hj, hadj⟩ := h (e.symm w) hw
    exact ⟨e j, by simpa using hj, by simpa using hadj⟩

end ClassD

/-! ### 3. Cycle Matchings, Maximum Matchings, and $\Delta_A$ -/

section Matchings

variable {V R : Type*}

/-- A finite set `M : Finset (Sym2 V)` of unordered vertex pairs is a *matching* of 2-cycles in
`D` if every `e ∈ M` is a 2-cycle of `D` and distinct elements of `M` share no vertices. -/
def IsCycleMatching (D : Digraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, IsTwoCycle D e) ∧
    (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂

/-- Definitional unfolding of `IsCycleMatching`. -/
lemma isCycleMatching_def (D : Digraph V) (M : Finset (Sym2 V)) :
    IsCycleMatching D M =
      ((∀ e ∈ M, IsTwoCycle D e) ∧
        (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂) := rfl

/-- Equational characterization of `IsCycleMatching`. -/
@[simp, grind =] theorem isCycleMatching_iff {D : Digraph V} {M : Finset (Sym2 V)} :
    IsCycleMatching D M ↔
      (∀ e ∈ M, IsTwoCycle D e) ∧
        (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂ := .rfl

/-- Every element of a cycle matching is a 2-cycle of `D`. -/
theorem IsCycleMatching.isTwoCycle {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsCycleMatching D M) {e : Sym2 V} (he : e ∈ M) : IsTwoCycle D e :=
  hM.1 e he

/-- Distinct 2-cycles in a cycle matching have disjoint vertex supports. -/
theorem IsCycleMatching.disjoint_mem {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsCycleMatching D M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {v : V} (hv₁ : v ∈ e₁) : v ∉ e₂ :=
  hM.2 he₁ he₂ hne v hv₁

/-- Any two 2-cycles in a cycle matching that share a vertex must be equal. -/
theorem IsCycleMatching.eq_of_mem {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsCycleMatching D M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact hM.disjoint_mem he₁ he₂ hne hv₁ hv₂

/-- The empty set is a cycle matching. -/
theorem isCycleMatching_empty (D : Digraph V) : IsCycleMatching D ∅ := by
  simp

/-- A subset of a cycle matching is a cycle matching. -/
theorem IsCycleMatching.subset {D : Digraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₂ : IsCycleMatching D M₂) (hsub : M₁ ⊆ M₂) : IsCycleMatching D M₁ :=
  ⟨fun e he ↦ hM₂.1 e (hsub he), hM₂.2.mono hsub⟩

/-- Inserting a 2-cycle vertex-disjoint from `M` yields a cycle matching. -/
theorem IsCycleMatching.insert [DecidableEq V] {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsCycleMatching D M) {e : Sym2 V} (he : IsTwoCycle D e)
    (hdisj : ∀ e' ∈ M, ∀ v, v ∈ e → v ∉ e') : IsCycleMatching D (insert e M) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [he, hM.1 x hx]
  · rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hM.2, fun e' he' _ ↦
      ⟨fun v hv hv' ↦ hdisj e' he' v hv hv', fun v hv' hv ↦ hdisj e' he' v hv hv'⟩⟩

/-- A singleton `{s(u, v)}` is a cycle matching iff `IsTwoCycle D s(u, v)`. -/
theorem isCycleMatching_singleton_iff {D : Digraph V} {e : Sym2 V} :
    IsCycleMatching D {e} ↔ IsTwoCycle D e := by
  simp

/-- Connection to Mathlib's `SimpleGraph.Subgraph.IsMatching`: for a simple symmetric digraph
`D`, a `Finset (Sym2 V)` is a cycle matching iff it is the edge finset of some matching subgraph of
`D.toSimpleGraphInclusive`. -/
theorem IsSimpleSymmetric.isCycleMatching_iff_exists_subgraph_isMatching
    {D : Digraph V} (hD : IsSimpleSymmetric D) {M : Finset (Sym2 V)} :
    IsCycleMatching D M ↔
      ∃ H : D.toSimpleGraphInclusive.Subgraph, H.IsMatching ∧
        (M : Set (Sym2 V)) = H.edgeSet := by
  classical
  constructor
  · intro hM
    let H : D.toSimpleGraphInclusive.Subgraph :=
      { verts := {v | ∃ e ∈ M, v ∈ e}
        Adj := fun u v ↦ s(u, v) ∈ M
        adj_sub := fun {u v} huv ↦
          hD.toSimpleGraphInclusive_adj.mpr (hM.isTwoCycle huv).adj
        edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
        symm := ⟨fun {u v} huv ↦ by rwa [Sym2.eq_swap]⟩ }
    refine ⟨H, fun v hv ↦ ?_, ?_⟩
    · rcases hv with ⟨e, he, hve⟩
      rcases e with ⟨a, b⟩
      have hne : a ≠ b := (hM.isTwoCycle he).ne
      rcases Sym2.mem_iff.mp hve with hva | hvb
      · rw [← hva] at he
        refine ⟨b, he, fun c hc ↦ ?_⟩
        have heq : s(v, c) = s(v, b) :=
          hM.eq_of_mem hc he (Sym2.mem_mk_left v c) (Sym2.mem_mk_left v b)
        rcases Sym2.eq_iff.mp heq with ⟨_, hcb⟩ | ⟨hvb, _⟩
        · exact hcb
        · exact (hne (hva.symm.trans hvb)).elim
      · rw [← hvb] at he
        refine ⟨a, by change s(v, a) ∈ M; rwa [Sym2.eq_swap], fun c hc ↦ ?_⟩
        have heq : s(v, c) = s(a, v) :=
          hM.eq_of_mem hc he (Sym2.mem_mk_left v c) (Sym2.mem_mk_right a v)
        rcases Sym2.eq_iff.mp heq with ⟨hva, _⟩ | ⟨_, hcv⟩
        · exact (hne (hva.symm.trans hvb)).elim
        · exact hcv
    · ext e
      rcases e with ⟨u, v⟩
      simp [H]
  · rintro ⟨H, hH, hM⟩
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    · have he' : e ∈ H.edgeSet := hM ▸ he
      rcases e with ⟨u, v⟩
      exact hD.isTwoCycle_iff_mem_edgeSet.mpr (H.adj_sub (H.mem_edgeSet.mp he'))
    · have h1 : e₁ ∈ H.edgeSet := hM ▸ he₁
      have h2 : e₂ ∈ H.edgeSet := hM ▸ he₂
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have hadj1 : H.Adj a₁ b₁ := H.mem_edgeSet.mp h1
      have hadj2 : H.Adj a₂ b₂ := H.mem_edgeSet.mp h2
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact hne (by simp [hH.eq_of_adj_left hadj1 hadj2])
      · exact hne (by simp [hH.eq_of_adj_left hadj1 hadj2.symm, Sym2.eq_swap])
      · exact hne (by simp [hH.eq_of_adj_left hadj1.symm hadj2, Sym2.eq_swap])
      · exact hne (by simp [hH.eq_of_adj_left hadj1.symm hadj2.symm, Sym2.eq_swap])

/-- A vertex `i` is *matched* in a matching `M` if some 2-cycle of `M` contains `i`. -/
def IsVertexMatched (M : Finset (Sym2 V)) (i : V) : Prop :=
  ∃ e ∈ M, i ∈ e

/-- Definitional unfolding of `IsVertexMatched`. -/
lemma isVertexMatched_def (M : Finset (Sym2 V)) (i : V) :
    IsVertexMatched M i = ∃ e ∈ M, i ∈ e := rfl

/-- Equational characterization of `IsVertexMatched`. -/
@[simp, grind =] theorem isVertexMatched_iff {M : Finset (Sym2 V)} {i : V} :
    IsVertexMatched M i ↔ ∃ e ∈ M, i ∈ e := .rfl

/-- Alternative characterization of `IsVertexMatched` via a partner vertex. -/
theorem isVertexMatched_iff_exists_partner {M : Finset (Sym2 V)} {i : V} :
    IsVertexMatched M i ↔ ∃ j : V, s(i, j) ∈ M := by
  refine ⟨fun ⟨e, he, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨s(i, j), hj, Sym2.mem_mk_left i j⟩⟩
  rcases e with ⟨u, v⟩
  rcases Sym2.mem_iff.mp hi with rfl | rfl
  · exact ⟨v, he⟩
  · exact ⟨u, by rwa [Sym2.eq_swap]⟩

/-- A cycle matching `M` is a *maximum matching* of `D` if no cycle matching of `D` has strictly
greater cardinality. -/
def IsMaximumMatching (D : Digraph V) (M : Finset (Sym2 V)) : Prop :=
  IsCycleMatching D M ∧ ∀ M' : Finset (Sym2 V), IsCycleMatching D M' → M'.card ≤ M.card

/-- Definitional unfolding of `IsMaximumMatching`. -/
lemma isMaximumMatching_def (D : Digraph V) (M : Finset (Sym2 V)) :
    IsMaximumMatching D M =
      (IsCycleMatching D M ∧ ∀ M' : Finset (Sym2 V), IsCycleMatching D M' → M'.card ≤ M.card) :=
  rfl

/-- Equational characterization of `IsMaximumMatching`. -/
theorem isMaximumMatching_iff {D : Digraph V} {M : Finset (Sym2 V)} :
    IsMaximumMatching D M ↔
      IsCycleMatching D M ∧ ∀ M' : Finset (Sym2 V), IsCycleMatching D M' → M'.card ≤ M.card :=
  .rfl

/-- Every maximum matching is a cycle matching. -/
theorem IsMaximumMatching.isCycleMatching {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsMaximumMatching D M) : IsCycleMatching D M := hM.1

/-- Any two maximum matchings of `D` have the same cardinality. -/
theorem IsMaximumMatching.card_eq {D : Digraph V} {M₁ M₂ : Finset (Sym2 V)}
    (h₁ : IsMaximumMatching D M₁) (h₂ : IsMaximumMatching D M₂) : M₁.card = M₂.card :=
  le_antisymm (h₂.2 M₁ h₁.1) (h₁.2 M₂ h₂.1)

/-- A matching `M` is a *perfect matching* of `D` if it is a cycle matching covering every
vertex of `D`. -/
def IsPerfectMatching (D : Digraph V) (M : Finset (Sym2 V)) : Prop :=
  IsCycleMatching D M ∧ ∀ v : V, IsVertexMatched M v

/-- Definitional unfolding of `IsPerfectMatching`. -/
lemma isPerfectMatching_def (D : Digraph V) (M : Finset (Sym2 V)) :
    IsPerfectMatching D M = (IsCycleMatching D M ∧ ∀ v : V, IsVertexMatched M v) := rfl

/-- Equational characterization of `IsPerfectMatching`. -/
@[simp, grind =] theorem isPerfectMatching_iff {D : Digraph V} {M : Finset (Sym2 V)} :
    IsPerfectMatching D M ↔ IsCycleMatching D M ∧ ∀ v : V, IsVertexMatched M v := .rfl

/-- Every perfect matching is a cycle matching. -/
theorem IsPerfectMatching.isCycleMatching {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatching D M) : IsCycleMatching D M := hM.1

/-- Every vertex is matched in a perfect matching. -/
theorem IsPerfectMatching.isVertexMatched {D : Digraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatching D M) (v : V) : IsVertexMatched M v := hM.2 v

private lemma card_biUnion_sym2_toFinset [DecidableEq V] {D : Digraph V}
    {M : Finset (Sym2 V)} (hM : IsCycleMatching D M) :
    (M.biUnion Sym2.toFinset).card = 2 * M.card := by
  rw [Finset.card_biUnion]
  · have htwo : ∀ e ∈ M, (e.toFinset).card = 2 := fun e he ↦ by
      refine Sym2.card_toFinset_of_not_isDiag e ?_
      rcases e with ⟨u, v⟩
      rw [Sym2.mk_isDiag_iff]
      exact (hM.isTwoCycle he).ne
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hM.disjoint_mem he₁ he₂ hne (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)

/-- Twice the cardinality of any cycle matching is at most `Fintype.card V`. -/
theorem IsCycleMatching.two_mul_card_le [Fintype V] {D : Digraph V}
    {M : Finset (Sym2 V)} (hM : IsCycleMatching D M) : 2 * M.card ≤ Fintype.card V := by
  classical
  exact (card_biUnion_sym2_toFinset hM).symm.trans_le (Finset.card_le_univ _)

/-- Twice the cardinality of a perfect matching equals `Fintype.card V`. -/
theorem IsPerfectMatching.two_mul_card_eq [Fintype V] {D : Digraph V}
    {M : Finset (Sym2 V)} (hM : IsPerfectMatching D M) : 2 * M.card = Fintype.card V := by
  classical
  refine le_antisymm hM.1.two_mul_card_le ?_
  have huniv : Finset.univ ⊆ M.biUnion Sym2.toFinset := fun v _ ↦
    let ⟨e, he, hve⟩ := hM.2 v
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hve⟩
  have hle := Finset.card_le_card huniv
  rwa [Finset.card_univ, card_biUnion_sym2_toFinset hM.1] at hle

/-- Every perfect matching is a maximum matching. -/
theorem IsPerfectMatching.isMaximumMatching [Finite V] {D : Digraph V}
    {M : Finset (Sym2 V)} (hM : IsPerfectMatching D M) : IsMaximumMatching D M := by
  cases nonempty_fintype V
  exact ⟨hM.1, fun M' hM' ↦ by have := hM'.two_mul_card_le; have := hM.two_mul_card_eq; omega⟩

/-- A cycle matching is a perfect matching iff `2 * M.card = Fintype.card V`. -/
theorem IsCycleMatching.isPerfectMatching_iff_two_mul_card_eq [Fintype V] {D : Digraph V}
    {M : Finset (Sym2 V)} (hM : IsCycleMatching D M) :
    IsPerfectMatching D M ↔ 2 * M.card = Fintype.card V := by
  classical
  refine ⟨fun h ↦ h.two_mul_card_eq, fun hcard ↦ ⟨hM, fun v ↦ ?_⟩⟩
  by_contra hnv
  have hsub : M.biUnion Sym2.toFinset ⊆ Finset.univ.erase v := fun w hw ↦
    let ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
    Finset.mem_erase.mpr ⟨fun h ↦ hnv ⟨e, he, h ▸ Sym2.mem_toFinset.mp hwe⟩, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [card_biUnion_sym2_toFinset hM, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- The finite set $\mathbb{M}$ of all maximum matchings of `D`. -/
@[nolint unusedArguments]
noncomputable def maxMatchings [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finset (Finset (Sym2 V)) := by
  classical exact (Finset.univ : Finset (Finset (Sym2 V))).filter (IsMaximumMatching D)

/-- Definitional unfolding of `maxMatchings`. -/
lemma maxMatchings_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    maxMatchings D =
      @Finset.filter (Finset (Sym2 V)) (IsMaximumMatching D) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `maxMatchings D`. -/
@[simp, grind =] theorem mem_maxMatchings_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (Sym2 V)} : M ∈ maxMatchings D ↔ IsMaximumMatching D M := by
  classical simp [maxMatchings]

/-- Every finite digraph has at least one maximum matching. -/
theorem maxMatchings_nonempty [Fintype V] [DecidableEq V] (D : Digraph V) :
    (maxMatchings D).Nonempty := by
  classical
  let S : Finset (Finset (Sym2 V)) := Finset.univ.filter (IsCycleMatching D)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCycleMatching_empty D⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S Finset.card hS
  refine ⟨M, mem_maxMatchings_iff.mpr ⟨(Finset.mem_filter.mp hM).2, fun M' hM' ↦ ?_⟩⟩
  exact hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)

/-- The finite set $\mathbb{M}(i)$ of maximum matchings of `D` in which vertex `i` is matched. -/
noncomputable def matchedMaxMatchings [Fintype V] [DecidableEq V] (D : Digraph V) (i : V) :
    Finset (Finset (Sym2 V)) := by
  classical exact (maxMatchings D).filter fun M ↦ IsVertexMatched M i

/-- Definitional unfolding of `matchedMaxMatchings`. -/
lemma matchedMaxMatchings_def [Fintype V] [DecidableEq V] (D : Digraph V) (i : V) :
    matchedMaxMatchings D i =
      @Finset.filter (Finset (Sym2 V)) (fun M ↦ IsVertexMatched M i)
        (Classical.decPred _) (maxMatchings D) := rfl

/-- Membership characterization for `matchedMaxMatchings D i`. -/
@[simp, grind =] theorem mem_matchedMaxMatchings_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} {i : V} {M : Finset (Sym2 V)} :
    M ∈ matchedMaxMatchings D i ↔ M ∈ maxMatchings D ∧ IsVertexMatched M i := by
  classical simp [matchedMaxMatchings]

/-- The cycle product `A i j * A j i` associated to an unordered pair `s(i, j)`. -/
def sym2CycleProd [CommMonoid R] (A : Matrix V V R) (e : Sym2 V) : R :=
  Sym2.lift ⟨fun i j ↦ A i j * A j i, fun i j ↦ mul_comm (A i j) (A j i)⟩ e

/-- Definitional unfolding of `sym2CycleProd`. -/
lemma sym2CycleProd_def [CommMonoid R] (A : Matrix V V R) (e : Sym2 V) :
    sym2CycleProd A e =
      Sym2.lift ⟨fun i j ↦ A i j * A j i, fun i j ↦ mul_comm (A i j) (A j i)⟩ e := rfl

/-- Cycle product on `s(i, j)`. -/
@[simp, grind =] theorem sym2CycleProd_mk [CommMonoid R] (A : Matrix V V R) (i j : V) :
    sym2CycleProd A s(i, j) = A i j * A j i := rfl

/-- The matching product $\eta(M) = \prod_{e \in M} a_{ij} a_{ji}$ of a matching `M`. -/
def matchingProd [CommMonoid R] (A : Matrix V V R) (M : Finset (Sym2 V)) : R :=
  ∏ e ∈ M, sym2CycleProd A e

/-- Definitional unfolding of `matchingProd`. -/
lemma matchingProd_def [CommMonoid R] (A : Matrix V V R) (M : Finset (Sym2 V)) :
    matchingProd A M = ∏ e ∈ M, sym2CycleProd A e := rfl

/-- The matching product over an empty matching is `1`. -/
@[simp] theorem matchingProd_empty [CommMonoid R] (A : Matrix V V R) :
    matchingProd A ∅ = 1 := rfl

/-- Inserting a fresh pair multiplies `matchingProd` by its cycle product. -/
theorem matchingProd_insert [CommMonoid R] [DecidableEq V] (A : Matrix V V R)
    {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M) :
    matchingProd A (insert e M) = sym2CycleProd A e * matchingProd A M :=
  Finset.prod_insert he

/-- Splitting a matching product over a subset `S ⊆ M`. -/
theorem matchingProd_sdiff_mul [CommMonoid R] [DecidableEq V] (A : Matrix V V R)
    {S M : Finset (Sym2 V)} (hSM : S ⊆ M) :
    matchingProd A S * matchingProd A (M \ S) = matchingProd A M := by
  rw [matchingProd_def, matchingProd_def, matchingProd_def, mul_comm, Finset.prod_sdiff hSM]

/-- The sum $\Delta_A = \sum_{M \in \mathbb{M}} \eta(M)$ of all maximum matching products in
`D(A)`. -/
noncomputable def deltaMatrix [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) : R :=
  ∑ M ∈ maxMatchings (matrixDigraph A), matchingProd A M

/-- Definitional unfolding of `deltaMatrix`. -/
lemma deltaMatrix_def [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R) :
    deltaMatrix A = ∑ M ∈ maxMatchings (matrixDigraph A), matchingProd A M := rfl

end Matchings

/-! ### 4. Cycle Chains, Alternating Cycle Chains, and Coefficients -/

section CycleChains

variable {V R : Type*}

/-- The list of unordered 2-cycles along a vertex list `[i_1, i_2, ..., i_{m+1}]`. -/
def chainEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: t => s(u, v) :: chainEdges (v :: t)

/-- `chainEdges` on a single vertex is empty. -/
@[simp] theorem chainEdges_singleton (u : V) : chainEdges [u] = [] := rfl

/-- `chainEdges` on a two-element list `[u, v]` is `[s(u, v)]`. -/
@[simp] theorem chainEdges_pair (u v : V) : chainEdges [u, v] = [s(u, v)] := rfl

/-- `chainEdges` on `u :: v :: w :: t`. -/
@[simp] theorem chainEdges_cons_cons (u v : V) (t : List V) :
    chainEdges (u :: v :: t) = s(u, v) :: chainEdges (v :: t) := rfl

/-- The number of 2-cycles in `chainEdges L` is `L.length - 1`. -/
@[simp] theorem length_chainEdges (L : List V) : (chainEdges L).length = L.length - 1 := by
  match L with
  | [] => rfl
  | [_] => rfl
  | u :: v :: t =>
    have ih := length_chainEdges (v :: t)
    simp only [chainEdges_cons_cons, List.length_cons] at ih ⊢
    omega

/-- Every 2-cycle in `chainEdges L` has both endpoints in `L`. -/
theorem mem_of_mem_chainEdges {L : List V} {e : Sym2 V} (he : e ∈ chainEdges L)
    {x : V} (hx : x ∈ e) : x ∈ L := by
  match L with
  | [] => simp [chainEdges] at he
  | [_] => simp [chainEdges] at he
  | u :: v :: t =>
    simp only [chainEdges_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem u (mem_of_mem_chainEdges he hx)

/-- If `L` has no duplicate vertices, then `chainEdges L` has no duplicate 2-cycles. -/
theorem nodup_chainEdges_of_nodup {L : List V} (hnd : L.Nodup) : (chainEdges L).Nodup := by
  match L with
  | [] => simp [chainEdges]
  | [_] => simp [chainEdges]
  | u :: v :: t =>
    simp only [chainEdges_cons_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, nodup_chainEdges_of_nodup hnd.of_cons⟩
    have hu : u ∈ v :: t := mem_of_mem_chainEdges hmem (Sym2.mem_mk_left u v)
    exact (List.nodup_cons.mp hnd).1 hu

/-- `L` is a *cycle chain* from `i` to `j` in `D` if it has `m + 1 ≥ 2` distinct vertices starting
at `i`, ending at `j`, and every consecutive pair forms a 2-cycle of `D`. -/
def IsCycleChain (D : Digraph V) (i j : V) (L : List V) : Prop :=
  2 ≤ L.length ∧ L.Nodup ∧ L.head? = some i ∧ L.getLast? = some j ∧
    L.IsChain (fun u v ↦ IsTwoCycle D s(u, v))

/-- Definitional unfolding of `IsCycleChain`. -/
lemma isCycleChain_def (D : Digraph V) (i j : V) (L : List V) :
    IsCycleChain D i j L =
      (2 ≤ L.length ∧ L.Nodup ∧ L.head? = some i ∧ L.getLast? = some j ∧
        L.IsChain (fun u v ↦ IsTwoCycle D s(u, v))) := rfl

/-- Equational characterization of `IsCycleChain`. -/
@[simp, grind =] theorem isCycleChain_iff {D : Digraph V} {i j : V} {L : List V} :
    IsCycleChain D i j L ↔
      2 ≤ L.length ∧ L.Nodup ∧ L.head? = some i ∧ L.getLast? = some j ∧
        L.IsChain (fun u v ↦ IsTwoCycle D s(u, v)) := .rfl

/-- Endpoints of a cycle chain are distinct. -/
theorem IsCycleChain.ne {D : Digraph V} {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) : i ≠ j := by
  intro hij
  subst hij
  match L with
  | [] => simp at hL
  | [_] => simp at hL
  | a :: b :: t =>
    have ha : a = i := by simpa using hL.2.2.1
    have hmem : a ∈ b :: t := by
      have hlast : (b :: t).getLast? = some a := by simpa [ha] using hL.2.2.2.1
      exact List.mem_of_getLast? hlast
    exact (List.nodup_cons.mp hL.2.1).1 hmem

/-- Reversing a cycle chain from `i` to `j` yields a cycle chain from `j` to `i`. -/
theorem IsCycleChain.reverse {D : Digraph V} {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) : IsCycleChain D j i L.reverse := by
  refine ⟨by simpa using hL.1, List.nodup_reverse.mpr hL.2.1, ?_, ?_, ?_⟩
  · simpa [List.head?_reverse] using hL.2.2.2.1
  · simpa [List.getLast?_reverse] using hL.2.2.1
  · rw [List.isChain_reverse]
    exact hL.2.2.2.2.imp fun _ _ h ↦ by rwa [Sym2.eq_swap]

/-- Every edge in `chainEdges L` for a cycle chain `L` is a 2-cycle of `D`. -/
theorem IsCycleChain.isTwoCycle_of_mem_chainEdges {D : Digraph V} {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) {e : Sym2 V} (he : e ∈ chainEdges L) : IsTwoCycle D e := by
  have hch := hL.2.2.2.2
  clear hL i j
  induction L with
  | nil => simp [chainEdges] at he
  | cons u t ih =>
    cases t with
    | nil => simp [chainEdges] at he
    | cons v t' =>
      simp only [chainEdges_cons_cons, List.mem_cons] at he
      have hch' := List.isChain_cons_cons.mp hch
      rcases he with rfl | he
      · exact hch'.1
      · exact ih he hch'.2

/-- A two-element list `[i, j]` is a cycle chain from `i` to `j` iff `IsTwoCycle D s(i, j)`. -/
theorem isCycleChain_pair_iff {D : Digraph V} {i j : V} :
    IsCycleChain D i j [i, j] ↔ IsTwoCycle D s(i, j) := by
  simp only [isCycleChain_iff, List.length_cons, List.length_nil, le_refl, List.nodup_cons,
    List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true, List.nodup_nil,
    List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, List.isChain_cons_cons,
    List.isChain_singleton, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- A cycle chain `L` is an *alternating cycle chain* with respect to `M` if its edges have odd
length and alternate between `M` (at even indices, including first and last) and `Mᶜ` (at odd
indices). -/
def IsAlternatingChain (M : Finset (Sym2 V)) (L : List V) : Prop :=
  Odd (chainEdges L).length ∧
    ∀ (k : ℕ) (_ : k < (chainEdges L).length), ((chainEdges L)[k] ∈ M ↔ Even k)

/-- Definitional unfolding of `IsAlternatingChain`. -/
lemma isAlternatingChain_def (M : Finset (Sym2 V)) (L : List V) :
    IsAlternatingChain M L =
      (Odd (chainEdges L).length ∧
        ∀ (k : ℕ) (_ : k < (chainEdges L).length), ((chainEdges L)[k] ∈ M ↔ Even k)) := rfl

/-- Equational characterization of `IsAlternatingChain`. -/
@[simp, grind =] theorem isAlternatingChain_iff {M : Finset (Sym2 V)} {L : List V} :
    IsAlternatingChain M L ↔
      Odd (chainEdges L).length ∧
        ∀ (k : ℕ) (_ : k < (chainEdges L).length), ((chainEdges L)[k] ∈ M ↔ Even k) := .rfl

/-- Characterization of length-1 alternating chains `[i, j]`. -/
theorem isAlternatingChain_pair_iff {M : Finset (Sym2 V)} {i j : V} :
    IsAlternatingChain M [i, j] ↔ s(i, j) ∈ M := by
  simp only [isAlternatingChain_iff, chainEdges_pair, List.length_singleton, Nat.lt_one_iff,
    forall_eq, List.getElem_singleton, Even.zero, iff_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by decide, h⟩⟩

/-- Characterization of length-3 alternating chains `[i, q, z, j]`. -/
theorem isAlternatingChain_four_iff {M : Finset (Sym2 V)} {i q z j : V} :
    IsAlternatingChain M [i, q, z, j] ↔
      s(i, q) ∈ M ∧ s(q, z) ∉ M ∧ s(z, j) ∈ M := by
  simp only [isAlternatingChain_iff, chainEdges_cons_cons, chainEdges_singleton, List.length_cons,
    List.length_nil]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨1, rfl⟩, fun k hk ↦ ?_⟩⟩
  · simpa using h 0 (by decide)
  · simpa using h 1 (by decide)
  · simpa using h 2 (by decide)
  · rcases k with _ | _ | _ | k
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · exfalso; omega

private lemma chainEdges_cons_append_singleton (y x : V) (ys : List V) :
    chainEdges ((y :: ys) ++ [x]) =
      chainEdges (y :: ys) ++ [s((y :: ys).getLast (List.cons_ne_nil _ _), x)] := by
  induction ys generalizing y with
  | nil => rfl
  | cons z zs ih =>
    change chainEdges (y :: (z :: (zs ++ [x]))) = _
    rw [chainEdges_cons_cons]
    have h := ih z
    simp only [List.cons_append] at h
    rw [h, List.getLast_cons (List.cons_ne_nil z zs)]
    rfl

/-- Reversing a vertex list reverses `chainEdges`. -/
theorem chainEdges_reverse (L : List V) : chainEdges L.reverse = (chainEdges L).reverse := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.reverse_cons, chainEdges_cons_cons, List.reverse_cons]
      have hne : (b :: t').reverse ≠ [] := by simp
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      have hlast? : (y :: ys).getLast? = some b := by
        rw [← hy, List.getLast?_reverse]
        rfl
      have hlast : (y :: ys).getLast (List.cons_ne_nil _ _) = b := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at hlast?
        exact Option.some.inj hlast?
      have hL : t'.reverse ++ [b] ++ [a] = (y :: ys) ++ [a] := by
        rw [← List.reverse_cons, hy]
      rw [hL, chainEdges_cons_append_singleton, hlast, ← hy, ih, Sym2.eq_swap]
      exact List.reverse_cons.symm

/-- Reversing a vertex list preserves the finset of chain edges. -/
@[simp] theorem toFinset_chainEdges_reverse [DecidableEq V] (L : List V) :
    (chainEdges L.reverse).toFinset = (chainEdges L).toFinset := by
  rw [chainEdges_reverse, List.toFinset_reverse]

/-- Reversing an alternating chain preserves `IsAlternatingChain`. -/
theorem IsAlternatingChain.reverse {M : Finset (Sym2 V)} {L : List V}
    (hL : IsAlternatingChain M L) : IsAlternatingChain M L.reverse := by
  rw [isAlternatingChain_iff]
  have hlen : (chainEdges L.reverse).length = (chainEdges L).length := by
    rw [chainEdges_reverse, List.length_reverse]
  refine ⟨hlen ▸ hL.1, fun k hk ↦ ?_⟩
  have hk' : k < (chainEdges L).reverse.length := by
    rwa [← chainEdges_reverse]
  have hlen_rev : (chainEdges L).reverse.length = (chainEdges L).length := List.length_reverse
  have hidx : (chainEdges L.reverse)[k] = (chainEdges L).reverse[k] := by
    simp [chainEdges_reverse]
  rw [hidx, List.getElem_reverse hk']
  have hmem := hL.2 ((chainEdges L).length - 1 - k) (by omega)
  rcases hL.1 with ⟨r, hr⟩
  have heven : Even ((chainEdges L).length - 1 - k) ↔ Even k := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  exact hmem.trans heven

/-- The path product $P_m(i_1, i_{m+1}) = a_{i_1 i_2} a_{i_2 i_3} \cdots a_{i_m i_{m+1}}$ along
a vertex list `L`. -/
def chainPathProd [Monoid R] (A : Matrix V V R) : List V → R
  | [] => 1
  | [_] => 1
  | u :: v :: t => A u v * chainPathProd A (v :: t)

/-- `chainPathProd` on a single vertex is `1`. -/
@[simp] theorem chainPathProd_singleton [Monoid R] (A : Matrix V V R) (u : V) :
    chainPathProd A [u] = 1 := rfl

/-- `chainPathProd` on `[u, v]` is `A u v`. -/
theorem chainPathProd_pair [Monoid R] (A : Matrix V V R) (u v : V) :
    chainPathProd A [u, v] = A u v := mul_one (A u v)

/-- `chainPathProd` on `u :: v :: t`. -/
@[simp] theorem chainPathProd_cons_cons [Monoid R] (A : Matrix V V R) (u v : V) (t : List V) :
    chainPathProd A (u :: v :: t) = A u v * chainPathProd A (v :: t) := rfl

/-- The finite set $\mathbb{M}(i, j)$ of all maximum matchings `M` of `D` with respect to which
some cycle chain from `i` to `j` is alternating. -/
noncomputable def matchingChainMatchings [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (maxMatchings D).filter fun M ↦ ∃ L : List V, IsCycleChain D i j L ∧ IsAlternatingChain M L

/-- Membership characterization for `matchingChainMatchings D i j`. -/
@[simp, grind =] theorem mem_matchingChainMatchings_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} {i j : V} {M : Finset (Sym2 V)} :
    M ∈ matchingChainMatchings D i j ↔
      M ∈ maxMatchings D ∧ ∃ L : List V, IsCycleChain D i j L ∧ IsAlternatingChain M L := by
  classical simp [matchingChainMatchings]

/-- Two vertices `i` and `j` are *maximally matchable* in `D` if $\mathbb{M}(i, j)$ is nonempty.
(Every cycle chain from `i` to `j` has `2 ≤ L.length` and `L.Nodup`, so `i ≠ j` automatically.) -/
def IsMaximallyMatchable [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) : Prop :=
  (matchingChainMatchings D i j).Nonempty

/-- Definitional unfolding of `IsMaximallyMatchable`. -/
lemma isMaximallyMatchable_def [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    IsMaximallyMatchable D i j = (matchingChainMatchings D i j).Nonempty := rfl

/-- Equational characterization of `IsMaximallyMatchable`. -/
theorem isMaximallyMatchable_iff [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V} :
    IsMaximallyMatchable D i j ↔ (matchingChainMatchings D i j).Nonempty := .rfl

/-- Maximally matchable vertices are distinct. -/
theorem IsMaximallyMatchable.ne [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V}
    (h : IsMaximallyMatchable D i j) : i ≠ j := by
  obtain ⟨_, hM⟩ := h
  obtain ⟨_, L, hL, _⟩ := mem_matchingChainMatchings_iff.mp hM
  exact hL.ne

/-- No vertex is maximally matchable to itself. -/
@[simp] theorem not_isMaximallyMatchable_self [Fintype V] [DecidableEq V] (D : Digraph V)
    (i : V) : ¬ IsMaximallyMatchable D i i :=
  fun h ↦ h.ne rfl

/-- Canonical chosen alternating cycle chain from `i` to `j` in `D` when `i` and `j` are
maximally matchable (and `[]` otherwise). For $D \in \mathcal{D}$, this alternating chain is
unique. -/
noncomputable def altChain [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) : List V := by
  classical
  exact if h : ∃ L : List V, IsCycleChain D i j L ∧
      ∃ M ∈ maxMatchings D, IsAlternatingChain M L
    then h.choose else []

/-- Specification of `altChain` when `IsMaximallyMatchable D i j` holds. -/
theorem isCycleChain_altChain [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V}
    (h : IsMaximallyMatchable D i j) :
    IsCycleChain D i j (altChain D i j) ∧
      ∃ M ∈ maxMatchings D, IsAlternatingChain M (altChain D i j) := by
  classical
  have hex : ∃ L : List V, IsCycleChain D i j L ∧
      ∃ M ∈ maxMatchings D, IsAlternatingChain M L := by
    obtain ⟨M, hM⟩ := h
    obtain ⟨hMmax, L, hL, halt⟩ := mem_matchingChainMatchings_iff.mp hM
    exact ⟨L, hL, M, hMmax, halt⟩
  simp only [altChain, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- When `i` and `j` are not maximally matchable, `altChain D i j = []`. -/
@[simp] theorem altChain_of_not_isMaximallyMatchable [Fintype V] [DecidableEq V] {D : Digraph V}
    {i j : V} (h : ¬ IsMaximallyMatchable D i j) : altChain D i j = [] := by
  classical
  have hno : ¬ ∃ L : List V, IsCycleChain D i j L ∧
      ∃ M ∈ maxMatchings D, IsAlternatingChain M L := by
    rintro ⟨L, hL, M, hM, halt⟩
    exact h ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, L, hL, halt⟩⟩
  simp only [altChain, hno, ↓reduceDIte]

/-- The residual cycle product $\beta_{\overline{i,j}}(M)$ over all cycles of `M` not contained
in the alternating cycle chain `altChain (matrixDigraph A) i j`. -/
noncomputable def betaBar [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R)
    (i j : V) (M : Finset (Sym2 V)) : R :=
  matchingProd A (M \ (chainEdges (altChain (matrixDigraph A) i j)).toFinset)

/-- Definitional unfolding of `betaBar`. -/
lemma betaBar_def [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R)
    (i j : V) (M : Finset (Sym2 V)) :
    betaBar A i j M =
      matchingProd A (M \ (chainEdges (altChain (matrixDigraph A) i j)).toFinset) := rfl

/-- The signed alternating path coefficient $\beta_{ij}$. -/
noncomputable def betaEntry [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R)
    (i j : V) : R := by
  classical
  exact if IsMaximallyMatchable (matrixDigraph A) i j then
    (-1 : R) ^ (((altChain (matrixDigraph A) i j).length - 2) / 2) *
      chainPathProd A (altChain (matrixDigraph A) i j)
  else 0

/-- Definitional unfolding of `betaEntry`. -/
lemma betaEntry_def [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R) (i j : V) :
    betaEntry A i j = by
      classical
      exact if IsMaximallyMatchable (matrixDigraph A) i j then
        (-1 : R) ^ (((altChain (matrixDigraph A) i j).length - 2) / 2) *
          chainPathProd A (altChain (matrixDigraph A) i j)
      else 0 := rfl

/-- When `i` and `j` are maximally matchable, `betaEntry A i j` equals the signed chain-path
product along `altChain (matrixDigraph A) i j`. -/
@[simp] theorem betaEntry_of_isMaximallyMatchable [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} {i j : V} (h : IsMaximallyMatchable (matrixDigraph A) i j) :
    betaEntry A i j =
      (-1 : R) ^ (((altChain (matrixDigraph A) i j).length - 2) / 2) *
        chainPathProd A (altChain (matrixDigraph A) i j) := by
  classical simp [betaEntry, h]

/-- When `i` and `j` are not maximally matchable, `betaEntry A i j = 0`. -/
@[simp] theorem betaEntry_of_not_isMaximallyMatchable [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} {i j : V} (h : ¬ IsMaximallyMatchable (matrixDigraph A) i j) :
    betaEntry A i j = 0 := by
  classical simp [betaEntry, h]

/-- On the diagonal, `betaEntry A i i = 0`. -/
theorem betaEntry_self [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R)
    (i : V) : betaEntry A i i = 0 :=
  betaEntry_of_not_isMaximallyMatchable (not_isMaximallyMatchable_self _ i)

/-- The graphical numerator $\mu_{ij} = \beta_{ij} \sum_{M \in \mathbb{M}(i, j)}
\beta_{\overline{i,j}}(M)$. -/
noncomputable def muEntry [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R)
    (i j : V) : R :=
  betaEntry A i j * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i j, betaBar A i j M

/-- Definitional unfolding of `muEntry`. -/
lemma muEntry_def [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R) (i j : V) :
    muEntry A i j =
      betaEntry A i j * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i j, betaBar A i j M :=
  rfl

/-- When `i` and `j` are not maximally matchable, `muEntry A i j = 0`. -/
@[simp] theorem muEntry_of_not_isMaximallyMatchable [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} {i j : V} (h : ¬ IsMaximallyMatchable (matrixDigraph A) i j) :
    muEntry A i j = 0 := by
  simp [muEntry_def, betaEntry_of_not_isMaximallyMatchable h]

/-- On the diagonal, `muEntry A i i = 0`. -/
theorem muEntry_self [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R)
    (i : V) : muEntry A i i = 0 :=
  muEntry_of_not_isMaximallyMatchable (not_isMaximallyMatchable_self _ i)

end CycleChains

/-! ### 5. Tree, Star-Tree, and Corona Digraphs -/

section TreeStarCorona

variable {V W : Type*}

/-- A digraph `D` is a *tree digraph* if it is strongly connected and every directed cycle in `D`
has length `2`. -/
def IsTreeDigraph (D : Digraph V) : Prop :=
  D.IsStronglyConnected ∧ ∀ C : List V, D.IsDirectedCycle C → C.length = 2

/-- Definitional unfolding of `IsTreeDigraph`. -/
lemma isTreeDigraph_def (D : Digraph V) :
    IsTreeDigraph D =
      (D.IsStronglyConnected ∧ ∀ C : List V, D.IsDirectedCycle C → C.length = 2) := rfl

/-- Equational characterization of `IsTreeDigraph`. -/
@[simp, grind =] theorem isTreeDigraph_iff {D : Digraph V} :
    IsTreeDigraph D ↔
      D.IsStronglyConnected ∧ ∀ C : List V, D.IsDirectedCycle C → C.length = 2 := .rfl

/-- Every tree digraph has no self-loops. -/
theorem IsTreeDigraph.isLoopless {D : Digraph V} (hD : IsTreeDigraph D) : D.IsLoopless := by
  intro v hv
  have hC : D.IsDirectedCycle [v] := ⟨List.cons_ne_nil v [], List.nodup_singleton v,
    List.isChain_singleton v, hv⟩
  have hlen := hD.2 [v] hC
  simp at hlen

/-- Every tree digraph is simple symmetric. -/
theorem IsTreeDigraph.isSimpleSymmetric {D : Digraph V} (hD : IsTreeDigraph D) :
    IsSimpleSymmetric D := by
  refine ⟨hD.isLoopless, fun u v huv ↦ ?_⟩
  have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
  have hreach : Relation.ReflTransGen D.Adj v u := hD.1 v u
  have hex : ∃ P : List V, D.IsDirectedPathFromTo P v u := by
    clear huv hne
    induction hreach with
    | refl => exact ⟨[v], ⟨D.isDirectedPath_singleton v, rfl, rfl⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨P, hP, hhead, hlast⟩ := ih
      by_cases hmem : c ∈ P
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        refine ⟨P.take (k + 1), hP.take (by omega), ?_, ?_⟩
        · cases P with | nil => exact absurd rfl hP.ne_nil | cons _ _ => simpa using hhead
        · rw [List.getLast?_take]; simp [List.getElem?_eq_getElem hk]
      · refine ⟨P ++ [c], ⟨⟨by simp, hP.nodup.append (List.nodup_singleton c) fun x hx hx' ↦ ?_,
            List.isChain_append.mpr ⟨hP.isChain, List.isChain_singleton c, fun x hx y hy ↦ ?_⟩⟩,
          ?_, by simp⟩⟩
        · simp only [List.mem_singleton] at hx'; subst hx'; exact hmem hx
        · exact (Option.some.inj (hlast ▸ hx).symm) ▸ (by simpa using hy : c = y) ▸ hbc
        · cases P with | nil => exact absurd rfl hP.ne_nil | cons _ _ => simpa using hhead
  obtain ⟨P, hP, hhead, hlast⟩ := hex
  match P with
  | [] => exact absurd rfl hP.ne_nil
  | [x] => exact (hne ((by simpa using hlast : x = u).symm.trans (by simpa using hhead))).elim
  | [x, y] =>
    rw [← (by simpa using hhead : x = v), ← (by simpa using hlast : y = u)]
    exact (List.isChain_cons_cons.mp hP.isChain).1
  | x :: y :: z :: t =>
    exfalso
    have hlast_eq : (x :: y :: z :: t).getLast (List.cons_ne_nil _ _) = u := by
      simpa [List.getLast?_eq_some_getLast] using hlast
    have hcyc : D.IsDirectedCycle (x :: y :: z :: t) := ⟨List.cons_ne_nil _ _, hP.nodup,
      hP.isChain, by rw [hlast_eq, (by simpa using hhead : x = v)]; exact huv⟩
    have hlen := hD.2 _ hcyc
    simp at hlen

private lemma walk_of_chain {G : SimpleGraph V} :
    ∀ (xs : List V) (u : V), (u :: xs).IsChain G.Adj →
      ∃ p : G.Walk u ((u :: xs).getLast (List.cons_ne_nil _ _)), p.support = u :: xs
  | [], _, _ => ⟨.nil, rfl⟩
  | v :: vs, u, hch =>
    let hpair := List.isChain_cons_cons.mp hch
    let ⟨q, hq⟩ := walk_of_chain vs v hpair.2
    ⟨SimpleGraph.Walk.cons hpair.1 (q.copy rfl
        (by simp [List.getLast_cons (List.cons_ne_nil v vs)])),
      by simp [SimpleGraph.Walk.support_cons, hq]⟩

private lemma mem_support_of_mem_walk_edges {G : SimpleGraph V} {u v x : V}
    {w : G.Walk u v} {e : Sym2 V} (he : e ∈ w.edges) (hx : x ∈ e) : x ∈ w.support := by
  induction w with
  | nil => simp at he
  | cons _ rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      exacts [.inl rfl, .inr rest.start_mem_support]
    · exact .inr (ih he)

/-- The bidirected digraph of a simple-graph tree is a tree digraph. -/
theorem isTreeDigraph_toDigraph_of_isTree {G : SimpleGraph V} (hG : G.IsTree) :
    IsTreeDigraph G.toDigraph := by
  refine ⟨(isSimpleSymmetric_toDigraph G).isStronglyConnected_iff_preconnected.mpr ?_,
    fun C hC ↦ ?_⟩
  · rw [SimpleGraph.toSimpleGraphInclusive_toDigraph]
    exact hG.connected.preconnected
  have h2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless G.isLoopless_toDigraph
  by_contra hne
  have h3 : 3 ≤ C.length := by omega
  match C with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | a :: b :: c :: t =>
    have hch : (a :: b :: c :: t).IsChain G.Adj := hC.isChain
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch_tail : (b :: c :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    obtain ⟨q, hq⟩ := walk_of_chain (c :: t) b hch_tail
    let z : V := (b :: c :: t).getLast (List.cons_ne_nil _ _)
    let p : G.Walk a z := .cons hab q
    have hp : p.support = a :: b :: c :: t := by
      simp [p, SimpleGraph.Walk.support_cons, hq]
    have hclose : G.Adj z a := by
      simpa [z, List.getLast_cons (List.cons_ne_nil b (c :: t))] using hC.adj_getLast_head
    have hnd : (a :: b :: c :: t).Nodup := hC.nodup
    have ha_not : a ∉ b :: c :: t := (List.nodup_cons.mp hnd).1
    have hzb : z ≠ b := by
      have hnd_tail : (b :: c :: t).Nodup := hnd.of_cons
      have hz_mem : z ∈ c :: t := by
        have : z = (c :: t).getLast (List.cons_ne_nil _ _) := by
          simp [z, List.getLast_cons (List.cons_ne_nil c t)]
        rw [this]
        exact List.getLast_mem (List.cons_ne_nil c t)
      intro h
      exact (List.nodup_cons.mp hnd_tail).1 (h ▸ hz_mem)
    have hnot_mem : s(z, a) ∉ p.edges := by
      simp only [p, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨hza, _⟩ | ⟨hzb', _⟩
        · exact hclose.ne hza
        · exact hzb hzb'
      · exact ha_not (hq ▸ mem_support_of_mem_walk_edges hmem (Sym2.mem_mk_right z a))
    have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (hp ▸ hnd)
    have hcyc : (p.concat hclose).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨hp_path.isTrail.concat hclose hnot_mem, SimpleGraph.Walk.concat_ne_nil p hclose, ?_⟩
      rw [SimpleGraph.Walk.support_concat, hp]
      simp only [List.cons_append, List.tail_cons]
      exact hnd.of_cons.append (List.nodup_singleton a) fun x hx hxa ↦ by
        simp only [List.mem_singleton] at hxa
        subst hxa
        exact ha_not hx
    exact hG.isAcyclic (p.concat hclose) hcyc

/-- A digraph `D` is a *star tree digraph* if it is the bidirected digraph of
`SimpleGraph.starGraph r` for some center vertex `r : V`. -/
def IsStarTreeDigraph (D : Digraph V) : Prop :=
  ∃ r : V, D = (SimpleGraph.starGraph r).toDigraph

/-- Definitional unfolding of `IsStarTreeDigraph`. -/
lemma isStarTreeDigraph_def (D : Digraph V) :
    IsStarTreeDigraph D = ∃ r : V, D = (SimpleGraph.starGraph r).toDigraph := rfl

/-- Equational characterization of `IsStarTreeDigraph`. -/
@[simp, grind =] theorem isStarTreeDigraph_iff {D : Digraph V} :
    IsStarTreeDigraph D ↔ ∃ r : V, D = (SimpleGraph.starGraph r).toDigraph := .rfl

/-- Every star tree digraph is a tree digraph. -/
theorem IsStarTreeDigraph.isTreeDigraph {D : Digraph V} (hD : IsStarTreeDigraph D) :
    IsTreeDigraph D := by
  obtain ⟨r, rfl⟩ := hD
  exact isTreeDigraph_toDigraph_of_isTree (SimpleGraph.isTree_starGraph r)

/-- A simple symmetric digraph `D` is a *corona digraph* if each non-pendant vertex of `D` is
adjacent to exactly one pendant vertex of `D`. -/
def IsCoronaDigraph (D : Digraph V) : Prop :=
  IsSimpleSymmetric D ∧ ∀ i : V, IsNonPendant D i → ∃! j : V, IsPendant D j ∧ D.Adj i j

/-- Definitional unfolding of `IsCoronaDigraph`. -/
lemma isCoronaDigraph_def (D : Digraph V) :
    IsCoronaDigraph D =
      (IsSimpleSymmetric D ∧ ∀ i : V, IsNonPendant D i → ∃! j : V, IsPendant D j ∧ D.Adj i j) :=
  rfl

/-- Equational characterization of `IsCoronaDigraph`. -/
@[simp, grind =] theorem isCoronaDigraph_iff {D : Digraph V} :
    IsCoronaDigraph D ↔
      IsSimpleSymmetric D ∧ ∀ i : V, IsNonPendant D i → ∃! j : V, IsPendant D j ∧ D.Adj i j :=
  .rfl

/-- Every corona digraph belongs to class $\mathcal{D}$. -/
theorem IsCoronaDigraph.isClassD {D : Digraph V} (hD : IsCoronaDigraph D) : IsClassD D :=
  isClassD_iff.mpr ⟨hD.1, fun i hi ↦ let ⟨j, hj, _⟩ := hD.2 i hi; ⟨j, hj⟩⟩

/-- Transporting along a vertex bijection preserves and reflects `IsCoronaDigraph`. -/
theorem isCoronaDigraph_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    IsCoronaDigraph (D.mapEquiv e) ↔ IsCoronaDigraph D := by
  simp only [isCoronaDigraph_iff, isSimpleSymmetric_mapEquiv_iff, isNonPendant_mapEquiv_iff,
    isPendant_mapEquiv_iff, Digraph.mapEquiv_adj]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨j, hj, hu⟩ := h (e i) (by simpa using hi)
    refine ⟨e.symm j, by simpa using hj, fun k hk ↦ ?_⟩
    have hke := hu (e k) (by simpa using hk)
    exact (e.symm_apply_apply k).symm.trans (congrArg e.symm hke)
  · obtain ⟨j, hj, hu⟩ := h (e.symm w) hw
    refine ⟨e j, by simpa using hj, fun k hk ↦ ?_⟩
    exact e.symm.injective ((hu (e.symm k) hk).trans (e.symm_apply_apply j).symm)

end TreeStarCorona

end Papers.arxiv_2312_08691
