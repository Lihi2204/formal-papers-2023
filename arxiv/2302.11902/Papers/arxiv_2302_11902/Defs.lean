module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Dürr, Mathieu Mari, Ulrike
   Schmidt-Kraepelin, "On price-induced minmax matchings", arXiv:2302.11902,
   https://arxiv.org/abs/2302.11902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Price-Induced Minmax Matchings: Core Definitions and Matching API

Core definitions and basic matching API for *On price-induced minmax matchings*
(Christoph Dürr, Mathieu Mari, Ulrike Schmidt-Kraepelin, `arXiv:2302.11902`), built on
Mathlib's `SimpleGraph`, `SimpleGraph.Subgraph.IsMatching`, and `SimpleGraph.Walk`.

## Main definitions

- `priceSubgraph`, `edgeSubgraph`: the subgraph $G_p = (V, E_p)$ induced by vertex prices
  $p : V \to \mathbb{R}$ and the subgraph $H = (V, S)$ restricted to an edge subset $S$.
- `IsKeepable`: existence of vertex prices $p : V \to [0, 1]$ with $S = E_p$.
- `IsMaximalMatching`, `IsMaximumMatching`, `IsMinmaxMatching`, `matchingNumber`,
  `minmaxMatchingSize`, `minmaxRatio`, `competitiveRatio`: maximal, maximum, and minmax
  matchings together with the minmax ratio and competitive ratio of a graph.
- `IsAlternatingWalk`, `HasAlternatingWalk`: alternating closed walks on `SimpleGraph.Walk`.
- `IsOrderedPartition`: ordered even-length vertex partitions allowing empty parts.
- `EdgeLabel`, `initLabel`, `refineStep`, `refineSeq`, `keptEdges`: dynamic edge labeling
  and iterative refinement by vertex subsets.

## Main results

- `isMaximalMatching_iff`: characterization of maximal matchings via endpoint coverage.
- `two_mul_ncard_edgeSet_eq_ncard_verts`, `matchingNumber_le_two_mul_minmaxMatchingSize`:
  double-counting for finite matchings and the classical $1/2$ lower bound on the minmax ratio.
- `exists_isMaximumMatching`, `exists_isMinmaxMatching`, `exists_prices_competitiveRatio`:
  attainment of maximum matchings, minmax matchings, and optimal vertex prices on finite graphs.
- `Iso.isKeepable_iff`, `Iso.matchingNumber_eq`, `Iso.minmaxMatchingSize_eq`,
  `Iso.competitiveRatio_eq`: graph-isomorphism invariance of all core notions.
-/

public section

namespace Papers.arxiv_2302_11902

open SimpleGraph

section CoreDefs

variable {V W : Type*}

/-- The price-induced subgraph $G_p = (V, E_p)$ keeping edges $uv \in E(G)$ with
$p(u) + p(v) \le 1$. -/
def priceSubgraph (G : SimpleGraph V) (p : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p u + p v ≤ 1
  symm.symm _ _ h := ⟨h.1.symm, by linarith [h.2]⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Adjacency characterization for `priceSubgraph`. -/
@[simp]
theorem priceSubgraph_adj {G : SimpleGraph V} {p : V → ℝ} {u v : V} :
    (priceSubgraph G p).Adj u v ↔ G.Adj u v ∧ p u + p v ≤ 1 :=
  Iff.rfl

/-- `priceSubgraph G p` is a spanning subgraph of `G`. -/
theorem priceSubgraph_le (G : SimpleGraph V) (p : V → ℝ) : priceSubgraph G p ≤ G :=
  fun _ _ h ↦ h.1

/-- Zero prices keep every edge of `G`. -/
@[simp]
theorem priceSubgraph_zero (G : SimpleGraph V) : priceSubgraph G (fun _ ↦ 0) = G := by
  ext u v
  simp only [priceSubgraph_adj, add_zero, zero_le_one, and_true]

/-- The spanning subgraph $H = (V, S \cap E(G))$ obtained by restricting `G` to edges in `S`. -/
def edgeSubgraph (G : SimpleGraph V) (S : Set (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ S
  symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Adjacency characterization for `edgeSubgraph`. -/
@[simp]
theorem edgeSubgraph_adj {G : SimpleGraph V} {S : Set (Sym2 V)} {u v : V} :
    (edgeSubgraph G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S :=
  Iff.rfl

/-- `edgeSubgraph G S` is a spanning subgraph of `G`. -/
theorem edgeSubgraph_le (G : SimpleGraph V) (S : Set (Sym2 V)) : edgeSubgraph G S ≤ G :=
  fun _ _ h ↦ h.1

/-- The edge set of `edgeSubgraph G S` is `S` whenever `S ⊆ G.edgeSet`. -/
theorem edgeSet_edgeSubgraph {G : SimpleGraph V} {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (edgeSubgraph G S).edgeSet = S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, edgeSubgraph_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.mem_edgeSet.mp (hS h), h⟩⟩

/-- Restricting `G` to the edge set of `priceSubgraph G p` recovers `priceSubgraph G p`. -/
theorem edgeSubgraph_priceSubgraph_edgeSet (G : SimpleGraph V) (p : V → ℝ) :
    edgeSubgraph G (priceSubgraph G p).edgeSet = priceSubgraph G p := by
  ext u v
  simp only [edgeSubgraph_adj, mem_edgeSet, priceSubgraph_adj]
  tauto

/-- Restricting `G` to `G.edgeSet` recovers `G`. -/
@[simp]
theorem edgeSubgraph_edgeSet (G : SimpleGraph V) : edgeSubgraph G G.edgeSet = G := by
  ext u v
  simp only [edgeSubgraph_adj, mem_edgeSet, and_self]

/-- An edge set `S ⊆ E(G)` is *keepable* if there exist vertex prices `p : V → [0, 1]` such that
`S = E_p`, i.e. `S = (priceSubgraph G p).edgeSet`. -/
def IsKeepable (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧ ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧ S = (priceSubgraph G p).edgeSet

/-- Characterization of `IsKeepable`. -/
theorem isKeepable_iff {G : SimpleGraph V} {S : Set (Sym2 V)} :
    IsKeepable G S ↔
      S ⊆ G.edgeSet ∧
        ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ S ↔ p u + p v ≤ 1) := by
  constructor
  · rintro ⟨hsub, p, hp, rfl⟩
    refine ⟨hsub, p, hp, fun u v huv ↦ ?_⟩
    simp only [mem_edgeSet, priceSubgraph_adj, huv, true_and]
  · rintro ⟨hsub, p, hp, hiff⟩
    refine ⟨hsub, p, hp, ?_⟩
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, priceSubgraph_adj]
      exact ⟨fun h ↦ let huv := G.mem_edgeSet.mp (hsub h); ⟨huv, (hiff huv).mp h⟩,
        fun h ↦ (hiff h.1).mpr h.2⟩

/-- Every keepable edge set is a subset of `G.edgeSet`. -/
theorem IsKeepable.subset_edgeSet {G : SimpleGraph V} {S : Set (Sym2 V)} (h : IsKeepable G S) :
    S ⊆ G.edgeSet :=
  h.1

/-- The full edge set `G.edgeSet` is keepable (via zero prices). -/
theorem isKeepable_edgeSet (G : SimpleGraph V) : IsKeepable G G.edgeSet := by
  refine ⟨Set.Subset.rfl, fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [priceSubgraph_zero]

/-- The empty edge set is keepable (via all-`1` prices). -/
theorem isKeepable_empty (G : SimpleGraph V) : IsKeepable G ∅ := by
  rw [isKeepable_iff]
  refine ⟨Set.empty_subset _, fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ ?_⟩
  norm_num

/-- A matching `M : G.Subgraph` is *maximal* if it cannot be properly extended to a larger matching
in `G`. -/
def IsMaximalMatching {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  Maximal (fun N : G.Subgraph ↦ N.IsMatching) M

/-- Every maximal matching is a matching. -/
theorem IsMaximalMatching.isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : IsMaximalMatching M) : M.IsMatching :=
  hM.prop

/-- A matching `M : G.Subgraph` is *maximum* if its edge cardinality is at least that of every
matching in `G`. -/
def IsMaximumMatching {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard

/-- Every maximum matching is a matching. -/
theorem IsMaximumMatching.isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : IsMaximumMatching M) : M.IsMatching :=
  hM.1

/-- Every matching has edge cardinality at most that of any maximum matching. -/
theorem IsMaximumMatching.le_of_isMatching {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : IsMaximumMatching M) (hN : N.IsMatching) : N.edgeSet.ncard ≤ M.edgeSet.ncard :=
  hM.2 N hN

/-- A matching `M : G.Subgraph` is a *minmax matching* if it is a maximal matching of minimum edge
cardinality among all maximal matchings of `G`. -/
def IsMinmaxMatching {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  IsMaximalMatching M ∧ ∀ N : G.Subgraph, IsMaximalMatching N → M.edgeSet.ncard ≤ N.edgeSet.ncard

/-- Every minmax matching is a maximal matching. -/
theorem IsMinmaxMatching.isMaximalMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : IsMinmaxMatching M) : IsMaximalMatching M :=
  hM.1

/-- Every minmax matching has edge cardinality at most that of any maximal matching. -/
theorem IsMinmaxMatching.le_of_isMaximalMatching {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : IsMinmaxMatching M) (hN : IsMaximalMatching N) : M.edgeSet.ncard ≤ N.edgeSet.ncard :=
  hM.2 N hN

/-- The matching number $|M^*|$ of `G`: supremum of edge cardinalities of matchings in `G`. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- The minmax matching size of `G`: minimum edge cardinality among maximal matchings of `G`. -/
noncomputable def minmaxMatchingSize (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = k}

/-- The minmax ratio of `G`: ratio of the minmax matching size to the maximum matching size. -/
noncomputable def minmaxRatio (G : SimpleGraph V) : ℝ :=
  (minmaxMatchingSize G : ℝ) / (matchingNumber G : ℝ)

/-- The competitive ratio of `G`: largest ratio between the minmax matching size of $G_p$ and the
maximum matching size of $G$, over all vertex pricings $p : V \to [0, 1]$. -/
noncomputable def competitiveRatio (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
    r = (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ)}

/-- A closed walk `w : G.Walk v₀ v₀` is an *alternating walk* with respect to `S` if it has
positive even length and its `i`-th edge lies in `S` iff `i` is odd (so the 0-th edge is outside
`S`, the 1-st is in `S`, etc.). -/
def IsAlternatingWalk (G : SimpleGraph V) (S : Set (Sym2 V)) {v₀ : V} (w : G.Walk v₀ v₀) : Prop :=
  0 < w.length ∧ Even w.length ∧ ∀ (i : ℕ) (hi : i < w.edges.length), w.edges[i] ∈ S ↔ Odd i

/-- Characterization of `IsAlternatingWalk`. -/
theorem isAlternatingWalk_iff {G : SimpleGraph V} {S : Set (Sym2 V)} {v₀ : V}
    {w : G.Walk v₀ v₀} :
    IsAlternatingWalk G S w ↔
      0 < w.length ∧ Even w.length ∧ ∀ (i : ℕ) (hi : i < w.edges.length), w.edges[i] ∈ S ↔ Odd i :=
  Iff.rfl

/-- Existence of an alternating walk in `G` with respect to `S`. -/
def HasAlternatingWalk (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  ∃ (v₀ : V) (w : G.Walk v₀ v₀), IsAlternatingWalk G S w

/-- Characterization of `HasAlternatingWalk`. -/
theorem hasAlternatingWalk_iff {G : SimpleGraph V} {S : Set (Sym2 V)} :
    HasAlternatingWalk G S ↔ ∃ (v₀ : V) (w : G.Walk v₀ v₀), IsAlternatingWalk G S w :=
  Iff.rfl

/-- An ordered partition of `V` into `2 * m` pairwise disjoint (possibly empty) sets whose union is
all of `V`. -/
def IsOrderedPartition {m : ℕ} (A : Fin (2 * m) → Set V) : Prop :=
  (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ

/-- Characterization of `IsOrderedPartition`. -/
theorem isOrderedPartition_iff {m : ℕ} {A : Fin (2 * m) → Set V} :
    IsOrderedPartition A ↔ (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ :=
  Iff.rfl

/-- Dynamic edge labels used by the refinement characterization (Section 2). -/
inductive EdgeLabel : Type
  | evicted
  | defKept
  | tempKept
  deriving DecidableEq, Repr

/-- Initial dynamic edge labeling: every edge is temporarily kept. -/
def initLabel : Sym2 V → EdgeLabel := fun _ ↦ .tempKept

/-- One refinement step by a vertex set `B`: temporarily kept edges with both endpoints in `B` are
evicted, those with no endpoints in `B` are definitely kept, and all other edges keep their
label. -/
noncomputable def refineStep (B : Set V) (L : Sym2 V → EdgeLabel) (e : Sym2 V) : EdgeLabel := by
  classical
  exact match L e with
  | .tempKept =>
    if ∀ x ∈ e, x ∈ B then .evicted
    else if ∀ x ∈ e, x ∉ B then .defKept
    else .tempKept
  | lbl => lbl

/-- Applying a sequence of refinements `Bs` starting from `initLabel`. -/
noncomputable def refineSeq (Bs : List (Set V)) : Sym2 V → EdgeLabel :=
  Bs.foldl (fun L B ↦ refineStep B L) initLabel

/-- The edge set of `G` consisting of all temporarily and definitely kept edges after refining by
the sequence `Bs`. -/
def keptEdges (G : SimpleGraph V) (Bs : List (Set V)) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | refineSeq Bs e ≠ .evicted}

end CoreDefs

section RefinementAPI

variable {V : Type*}

/-- `initLabel` labels every edge `.tempKept`. -/
@[simp]
theorem initLabel_apply (e : Sym2 V) : initLabel e = .tempKept := by
  rfl

/-- `refineStep` preserves `.evicted`. -/
@[simp]
theorem refineStep_of_evicted {B : Set V} {L : Sym2 V → EdgeLabel} {e : Sym2 V}
    (h : L e = .evicted) : refineStep B L e = .evicted := by
  simp [refineStep, h]

/-- `refineStep` preserves `.defKept`. -/
@[simp]
theorem refineStep_of_defKept {B : Set V} {L : Sym2 V → EdgeLabel} {e : Sym2 V}
    (h : L e = .defKept) : refineStep B L e = .defKept := by
  simp [refineStep, h]

/-- `refineStep` on a temporarily kept edge with both endpoints in `B` yields `.evicted`. -/
theorem refineStep_mk_of_mem_mem {B : Set V} {L : Sym2 V → EdgeLabel} {u v : V}
    (hL : L s(u, v) = .tempKept) (hu : u ∈ B) (hv : v ∈ B) :
    refineStep B L s(u, v) = .evicted := by
  have hall : ∀ x ∈ s(u, v), x ∈ B := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  simp [refineStep, hL, hall]

/-- `refineStep` on a temporarily kept edge with neither endpoint in `B` yields `.defKept`. -/
theorem refineStep_mk_of_notMem_notMem {B : Set V} {L : Sym2 V → EdgeLabel} {u v : V}
    (hL : L s(u, v) = .tempKept) (hu : u ∉ B) (hv : v ∉ B) :
    refineStep B L s(u, v) = .defKept := by
  have hnot : ¬ ∀ x ∈ s(u, v), x ∈ B := fun h ↦ hu (h u (Sym2.mem_mk_left u v))
  have hnone : ∀ x ∈ s(u, v), x ∉ B := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  rw [refineStep, hL]
  dsimp only
  split_ifs
  rfl

/-- `refineStep` on a temporarily kept edge with `u ∈ B` and `v ∉ B` stays `.tempKept`. -/
theorem refineStep_mk_of_mem_notMem {B : Set V} {L : Sym2 V → EdgeLabel} {u v : V}
    (hL : L s(u, v) = .tempKept) (hu : u ∈ B) (hv : v ∉ B) :
    refineStep B L s(u, v) = .tempKept := by
  have hnot1 : ¬ ∀ x ∈ s(u, v), x ∈ B := fun h ↦ hv (h v (Sym2.mem_mk_right u v))
  have hnot2 : ¬ ∀ x ∈ s(u, v), x ∉ B := fun h ↦ h u (Sym2.mem_mk_left u v) hu
  rw [refineStep, hL]
  dsimp only
  split_ifs
  rfl

/-- `refineStep` on a temporarily kept edge with `u ∉ B` and `v ∈ B` stays `.tempKept`. -/
theorem refineStep_mk_of_notMem_mem {B : Set V} {L : Sym2 V → EdgeLabel} {u v : V}
    (hL : L s(u, v) = .tempKept) (hu : u ∉ B) (hv : v ∈ B) :
    refineStep B L s(u, v) = .tempKept := by
  rw [Sym2.eq_swap] at hL ⊢
  exact refineStep_mk_of_mem_notMem hL hv hu

/-- `refineSeq` on the empty list is `initLabel`. -/
@[simp]
theorem refineSeq_nil : refineSeq ([] : List (Set V)) = initLabel := by
  rfl

/-- `refineSeq` on a singleton list `[B]` applies `refineStep B` to `initLabel`. -/
@[simp]
theorem refineSeq_singleton (B : Set V) : refineSeq [B] = refineStep B initLabel := by
  rfl

/-- Appending one refinement set `B` applies `refineStep B` to the previous labeling. -/
@[simp]
theorem refineSeq_append_singleton (Bs : List (Set V)) (B : Set V) :
    refineSeq (Bs ++ [B]) = refineStep B (refineSeq Bs) := by
  simp [refineSeq]

/-- `keptEdges G []` is the full edge set `G.edgeSet`. -/
@[simp]
theorem keptEdges_nil (G : SimpleGraph V) : keptEdges G [] = G.edgeSet := by
  ext e
  simp [keptEdges]

/-- `keptEdges G Bs` is always a subset of `G.edgeSet`. -/
theorem keptEdges_subset_edgeSet (G : SimpleGraph V) (Bs : List (Set V)) :
    keptEdges G Bs ⊆ G.edgeSet :=
  fun _ h ↦ h.1

/-- Membership characterization for `keptEdges`. -/
theorem mem_keptEdges {G : SimpleGraph V} {Bs : List (Set V)} {e : Sym2 V} :
    e ∈ keptEdges G Bs ↔ e ∈ G.edgeSet ∧ refineSeq Bs e ≠ .evicted :=
  Iff.rfl

end RefinementAPI

section MatchingAPI

variable {V W : Type*}

/-- The empty subgraph `⊥` is a matching in any graph `G`. -/
@[simp]
theorem isMatching_bot (G : SimpleGraph V) : (⊥ : G.Subgraph).IsMatching :=
  fun _ hv ↦ hv.elim

/-- If `M` is a matching in `G`, every vertex in `M.verts` is adjacent in `M` to some vertex. -/
theorem exists_adj_of_isMatching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} (hv : v ∈ M.verts) : ∃ w : V, M.Adj v w :=
  let ⟨w, hw, _⟩ := hM hv
  ⟨w, hw⟩

/-- A matching `M` is maximal iff every edge `u ~ v` of `G` has at least one endpoint in
`M.verts`. -/
theorem isMaximalMatching_iff {G : SimpleGraph V} {M : G.Subgraph} :
    IsMaximalMatching M ↔ M.IsMatching ∧ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ M.verts ∨ v ∈ M.verts := by
  constructor
  · intro hM
    refine ⟨hM.isMatching, fun u v huv ↦ ?_⟩
    by_contra hcov
    push Not at hcov
    rcases hcov with ⟨hu, hv⟩
    have hdisj : Disjoint M.support (G.subgraphOfAdj huv).support := by
      rw [hM.isMatching.support_eq_verts, Set.disjoint_left]
      intro x hxM hxE
      have hxpair : x = u ∨ x = v := by
        rcases hxE with ⟨y, hy⟩
        change (G.subgraphOfAdj huv).Adj x y at hy
        rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hy
        rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hxpair with rfl | rfl
      · exact hu hxM
      · exact hv hxM
    have hsup : (M ⊔ G.subgraphOfAdj huv).IsMatching :=
      hM.isMatching.sup (Subgraph.IsMatching.subgraphOfAdj huv) hdisj
    have hle : M ⊔ G.subgraphOfAdj huv ≤ M := hM.le_of_ge hsup le_sup_left
    have hu_in : u ∈ (M ⊔ G.subgraphOfAdj huv).verts :=
      Or.inr (by simp [SimpleGraph.subgraphOfAdj_verts])
    exact hu (hle.1 hu_in)
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun N hN hMN ↦ ?_⟩
    have hadj : ∀ ⦃u v : V⦄, N.Adj u v → M.Adj u v := by
      intro u v huv
      rcases hcov (N.adj_sub huv) with hu | hv
      · obtain ⟨w, hMw⟩ := exists_adj_of_isMatching hM hu
        have hNw : N.Adj u w := hMN.2 hMw
        have hvw : v = w := hN.eq_of_adj_left huv hNw
        exact hvw ▸ hMw
      · obtain ⟨w, hMw⟩ := exists_adj_of_isMatching hM hv
        have hNw : N.Adj v w := hMN.2 hMw
        have huw : u = w := hN.eq_of_adj_left huv.symm hNw
        exact (huw ▸ hMw).symm
    refine ⟨fun v hvN ↦ ?_, fun {u v} huv ↦ hadj huv⟩
    obtain ⟨w, hNw⟩ := exists_adj_of_isMatching hN hvN
    exact (hadj hNw).fst_mem

/-- Double-counting for a finite matching: twice the number of edges equals the number of matched
vertices. -/
theorem two_mul_ncard_edgeSet_eq_ncard_verts [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let D : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ M.Adj p.1 p.2
  let Vm : Finset V := M.verts.toFinite.toFinset
  let Em : Finset (Sym2 V) := M.edgeSet.toFinite.toFinset
  have hD_verts : D.card = Vm.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact (Set.Finite.mem_toFinset _).mpr hp'.fst_mem
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      rcases p₁ with ⟨u₁, v₁⟩
      rcases p₂ with ⟨u₂, v₂⟩
      dsimp only at hEq
      subst hEq
      exact Prod.ext rfl (hM.eq_of_adj_left h1 h2)
    · intro v hv
      obtain ⟨w, hvw⟩ := exists_adj_of_isMatching hM ((Set.Finite.mem_toFinset _).mp hv)
      exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, hvw⟩, rfl⟩
  have hD_edges : D.card = 2 * Em.card := by
    have hmap : ∀ e ∈ Em, (D.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      have heM : e ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.Adj u v := heM
        have hne : u ≠ v := (M.adj_sub huv).ne
        have hset : (D.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, D, Finset.mem_product, Finset.mem_univ, true_and,
            Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨-, h⟩
            exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro h
        exact hne (Prod.mk.inj h).1
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
      (s := D) (t := Em) (fun p hp ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hp).2)
    rw [hsum, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  have hEm : (Em : Set (Sym2 V)) = M.edgeSet := Set.Finite.coe_toFinset _
  have hVm : (Vm : Set V) = M.verts := Set.Finite.coe_toFinset _
  rw [← hEm, ← hVm, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

/-- Twice the number of edges of any matching in a finite graph is at most the vertex count. -/
theorem two_mul_ncard_edgeSet_le_card [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard ≤ Fintype.card V := by
  rw [two_mul_ncard_edgeSet_eq_ncard_verts hM, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Every matching `M'` in `G` has at most twice as many edges as any maximal matching `M` in
`G`. -/
theorem ncard_edgeSet_le_two_mul_of_isMaximalMatching [Finite V] {G : SimpleGraph V}
    {M M' : G.Subgraph} (hM : IsMaximalMatching M) (hM' : M'.IsMatching) :
    M'.edgeSet.ncard ≤ 2 * M.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [two_mul_ncard_edgeSet_eq_ncard_verts hM.isMatching]
  let Em' : Finset (Sym2 V) := M'.edgeSet.toFinite.toFinset
  let Vm : Finset V := M.verts.toFinite.toFinset
  have hEm' : (Em' : Set (Sym2 V)) = M'.edgeSet := Set.Finite.coe_toFinset _
  have hVm : (Vm : Set V) = M.verts := Set.Finite.coe_toFinset _
  rw [← hEm', ← hVm, Set.ncard_coe_finset, Set.ncard_coe_finset]
  by_cases hE : Em'.Nonempty
  · have hcov : ∀ e ∈ Em', ∃ v ∈ Vm, v ∈ e := by
      intro e he
      have heM' : e ∈ M'.edgeSet := (Set.Finite.mem_toFinset _).mp he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (isMaximalMatching_iff.mp hM).2 (M'.adj_sub heM') with hu | hv
        · exact ⟨u, (Set.Finite.mem_toFinset _).mpr hu, Sym2.mem_mk_left u v⟩
        · exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv, Sym2.mem_mk_right u v⟩
    choose f hfVm hfe using hcov
    obtain ⟨e₀, he₀⟩ := hE
    let g : Sym2 V → V := fun e ↦ if h : e ∈ Em' then f e h else f e₀ he₀
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro e he
      have he' : e ∈ Em' := Finset.mem_coe.mp he
      have hg : g e = f e he' := by simp only [g, he', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hg ▸ hfVm e he')
    · intro e₁ he₁ e₂ he₂ hEq
      have he₁' : e₁ ∈ Em' := Finset.mem_coe.mp he₁
      have he₂' : e₂ ∈ Em' := Finset.mem_coe.mp he₂
      have hg1 : g e₁ = f e₁ he₁' := by simp only [g, he₁', ↓reduceDIte]
      have hg2 : g e₂ = f e₂ he₂' := by simp only [g, he₂', ↓reduceDIte]
      rw [hg1, hg2] at hEq
      have h1 : e₁ ∈ M'.edgeSet := (Set.Finite.mem_toFinset _).mp he₁'
      have h2 : e₂ ∈ M'.edgeSet := (Set.Finite.mem_toFinset _).mp he₂'
      have hv1 : f e₁ he₁' ∈ e₁ := hfe e₁ he₁'
      have hv2 : f e₁ he₁' ∈ e₂ := hEq ▸ hfe e₂ he₂'
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hA1 : M'.Adj u₁ v₁ := h1
          have hA2 : M'.Adj u₂ v₂ := h2
          rcases Sym2.mem_iff.mp hv1 with hfv | hfv <;>
            rcases Sym2.mem_iff.mp hv2 with hfw | hfw
          · have : u₁ = u₂ := hfv.symm.trans hfw
            subst this
            rw [hM'.eq_of_adj_left hA1 hA2]
          · have : u₁ = v₂ := hfv.symm.trans hfw
            subst this
            rw [hM'.eq_of_adj_left hA1 hA2.symm, Sym2.eq_swap]
          · have : v₁ = u₂ := hfv.symm.trans hfw
            subst this
            rw [hM'.eq_of_adj_left hA1.symm hA2, Sym2.eq_swap]
          · have : v₁ = v₂ := hfv.symm.trans hfw
            subst this
            rw [hM'.eq_of_adj_left hA1.symm hA2.symm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
    exact Nat.zero_le _

/-- Every matching in a finite graph extends to a maximal matching. -/
theorem exists_isMaximalMatching_ge [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : ∃ N : G.Subgraph, M ≤ N ∧ IsMaximalMatching N := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Set ℕ := {k : ℕ | ∃ N : G.Subgraph, M ≤ N ∧ N.IsMatching ∧ N.edgeSet.ncard = k}
  have hne : S.Nonempty := ⟨M.edgeSet.ncard, M, le_rfl, hM, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨N, -, hN, rfl⟩
    have := two_mul_ncard_edgeSet_le_card hN
    omega⟩
  obtain ⟨N, hMN, hN, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨N, hMN, hN, fun K hK hNK ↦ ?_⟩
  have hKmem : K.edgeSet.ncard ∈ S := ⟨K, hMN.trans hNK, hK, rfl⟩
  have hKle : K.edgeSet.ncard ≤ N.edgeSet.ncard := hcard.symm ▸ le_csSup hbdd hKmem
  have hsubE : N.edgeSet ⊆ K.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => exact hNK.2 he
  have heqE : N.edgeSet = K.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsubE hKle (Set.toFinite _)
  have heq : N = K := Subgraph.IsMatching.injOn_edgeSet hN hK heqE
  exact heq.ge

/-- Every finite graph admits a maximal matching. -/
theorem exists_isMaximalMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMaximalMatching M := by
  obtain ⟨M, -, hM⟩ := exists_isMaximalMatching_ge (isMatching_bot G)
  exact ⟨M, hM⟩

private lemma bddAbove_matching_cards [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have := two_mul_ncard_edgeSet_le_card hM
  omega

/-- Every finite graph admits a maximum matching achieving `matchingNumber G`. -/
theorem exists_isMaximumMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMaximumMatching M ∧ M.edgeSet.ncard = matchingNumber G := by
  have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}.Nonempty :=
    ⟨0, ⊥, isMatching_bot G, by simp⟩
  have hbdd := bddAbove_matching_cards G
  obtain ⟨M, hM, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨M, ⟨hM, fun N hN ↦ ?_⟩, hcard⟩
  rw [hcard]
  exact le_csSup hbdd ⟨N, hN, rfl⟩

/-- Every matching in a finite graph has edge cardinality at most `matchingNumber G`. -/
theorem ncard_edgeSet_le_matchingNumber [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.edgeSet.ncard ≤ matchingNumber G :=
  le_csSup (bddAbove_matching_cards G) ⟨M, hM, rfl⟩

/-- `matchingNumber G ≤ k` iff every matching in `G` has at most `k` edges. -/
theorem matchingNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    matchingNumber G ≤ k ↔ ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ k := by
  constructor
  · intro h M hM
    exact (ncard_edgeSet_le_matchingNumber hM).trans h
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isMaximumMatching G
    exact hcard ▸ h M hM.1

/-- `2 * matchingNumber G ≤ Fintype.card V` for any finite graph `G`. -/
theorem two_mul_matchingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    2 * matchingNumber G ≤ Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_isMaximumMatching G
  rw [← hcard]
  exact two_mul_ncard_edgeSet_le_card hM.1

/-- `matchingNumber` is monotone in the graph order. -/
@[gcongr]
theorem matchingNumber_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    matchingNumber G ≤ matchingNumber H := by
  obtain ⟨M, hM, hcard⟩ := exists_isMaximumMatching G
  rw [← hcard]
  have hmap : (M.map (Hom.ofLE h)).IsMatching := hM.1.map_ofLE h
  have hEq : (M.map (Hom.ofLE h)).edgeSet = M.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, Subgraph.map_adj]
      exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab, fun hab ↦ ⟨u, v, hab, rfl, rfl⟩⟩
  simpa [hEq] using ncard_edgeSet_le_matchingNumber hmap

/-- Every finite graph admits a minmax matching achieving `minmaxMatchingSize G`. -/
theorem exists_isMinmaxMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMinmaxMatching M ∧ M.edgeSet.ncard = minmaxMatchingSize G := by
  obtain ⟨M₀, hM₀⟩ := exists_isMaximalMatching G
  have hne : {k : ℕ | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = k}.Nonempty :=
    ⟨M₀.edgeSet.ncard, M₀, hM₀, rfl⟩
  obtain ⟨M, hM, hcard⟩ := Nat.sInf_mem hne
  refine ⟨M, ⟨hM, fun N hN ↦ ?_⟩, hcard⟩
  rw [hcard]
  exact Nat.sInf_le ⟨N, hN, rfl⟩

/-- Every maximal matching in a finite graph has size at least `minmaxMatchingSize G`. -/
theorem minmaxMatchingSize_le_ncard_edgeSet {G : SimpleGraph V} {M : G.Subgraph}
    (hM : IsMaximalMatching M) : minmaxMatchingSize G ≤ M.edgeSet.ncard :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- `k ≤ minmaxMatchingSize G` iff every maximal matching of `G` has size at least `k`. -/
theorem le_minmaxMatchingSize_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ minmaxMatchingSize G ↔ ∀ M : G.Subgraph, IsMaximalMatching M → k ≤ M.edgeSet.ncard := by
  constructor
  · intro h M hM
    exact h.trans (minmaxMatchingSize_le_ncard_edgeSet hM)
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isMinmaxMatching G
    exact hcard ▸ h M hM.1

/-- `minmaxMatchingSize G ≤ matchingNumber G` for any finite graph `G`. -/
theorem minmaxMatchingSize_le_matchingNumber [Finite V] (G : SimpleGraph V) :
    minmaxMatchingSize G ≤ matchingNumber G := by
  obtain ⟨M, hM, hcard⟩ := exists_isMinmaxMatching G
  rw [← hcard]
  exact ncard_edgeSet_le_matchingNumber hM.1.isMatching

/-- Classical $1/2$ lower bound: `matchingNumber G ≤ 2 * minmaxMatchingSize G` for any finite
graph `G`. -/
theorem matchingNumber_le_two_mul_minmaxMatchingSize [Finite V] (G : SimpleGraph V) :
    matchingNumber G ≤ 2 * minmaxMatchingSize G := by
  obtain ⟨Mstar, hMstar, hcardstar⟩ := exists_isMaximumMatching G
  obtain ⟨M, hM, hcard⟩ := exists_isMinmaxMatching G
  rw [← hcardstar, ← hcard]
  exact ncard_edgeSet_le_two_mul_of_isMaximalMatching hM.1 hMstar.1

/-- The minmax ratio of any finite graph with positive matching number is at least `1/2`. -/
theorem half_le_minmaxRatio [Finite V] {G : SimpleGraph V} (hpos : 0 < matchingNumber G) :
    (1 / 2 : ℝ) ≤ minmaxRatio G := by
  rw [minmaxRatio]
  have hposR : (0 : ℝ) < (matchingNumber G : ℝ) := Nat.cast_pos.mpr hpos
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hposR]
  have hle : (matchingNumber G : ℝ) ≤ 2 * (minmaxMatchingSize G : ℝ) := by
    exact_mod_cast matchingNumber_le_two_mul_minmaxMatchingSize G
  linarith

/-- On a finite graph with positive matching number, `competitiveRatio G` is attained by some
vertex pricing `p : V → [0, 1]` and dominates every pricing ratio. -/
theorem exists_prices_competitiveRatio [Finite V] (G : SimpleGraph V) :
    (∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) =
        competitiveRatio G) ∧
    (∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) →
      (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) ≤
        competitiveRatio G) := by
  let S : Set ℝ := {r : ℝ | ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
    r = (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ)}
  have hne : S.Nonempty :=
    ⟨(minmaxMatchingSize (priceSubgraph G fun _ ↦ 0) : ℝ) / (matchingNumber G : ℝ),
      fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsub : S ⊆ (fun k : ℕ ↦ (k : ℝ) / (matchingNumber G : ℝ)) ''
      Set.Iic (matchingNumber G) := by
    rintro r ⟨p, -, rfl⟩
    refine ⟨minmaxMatchingSize (priceSubgraph G p), ?_, rfl⟩
    exact (minmaxMatchingSize_le_matchingNumber (priceSubgraph G p)).trans
      (matchingNumber_mono (priceSubgraph_le G p))
  have hfin : S.Finite := ((Set.finite_Iic (matchingNumber G)).image _).subset hsub
  have hmem : sSup S ∈ S := hne.csSup_mem hfin
  rcases hmem with ⟨p₀, hp₀, hEq⟩
  refine ⟨⟨p₀, hp₀, hEq.symm⟩, fun p hp ↦ ?_⟩
  exact le_csSup hfin.bddAbove ⟨p, hp, rfl⟩

/-- `competitiveRatio G = c` iff `c` is achieved by some pricing and upper-bounds all pricings. -/
theorem competitiveRatio_eq_iff [Finite V] {G : SimpleGraph V} {c : ℝ} :
    competitiveRatio G = c ↔
      (∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
        (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) = c) ∧
      (∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) →
        (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) ≤ c) := by
  obtain ⟨⟨p₀, hp₀, hEq₀⟩, hle⟩ := exists_prices_competitiveRatio G
  constructor
  · rintro rfl
    exact ⟨⟨p₀, hp₀, hEq₀⟩, hle⟩
  · rintro ⟨⟨p₁, hp₁, hEq₁⟩, hle₁⟩
    exact le_antisymm (hEq₀ ▸ hle₁ p₀ hp₀) (hEq₁ ▸ hle p₁ hp₁)

/-- Any vertex pricing `p : V → [0, 1]` gives a lower bound on `competitiveRatio G`. -/
theorem le_competitiveRatio_of_prices [Finite V] {G : SimpleGraph V} {p : V → ℝ}
    (hp : ∀ v, p v ∈ Set.Icc (0 : ℝ) 1) :
    (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) ≤
      competitiveRatio G :=
  (exists_prices_competitiveRatio G).2 p hp

/-- The matching number of the edgeless graph is `0`. -/
@[simp]
theorem matchingNumber_bot : matchingNumber (⊥ : SimpleGraph V) = 0 := by
  have hS : {k : ℕ | ∃ M : (⊥ : SimpleGraph V).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} =
      {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hk ↦ hk ▸ ⟨⊥, isMatching_bot ⊥, by simp⟩⟩
    rintro ⟨M, -, rfl⟩
    have hempty : M.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ M.adj_sub h
    simp [hempty]
  rw [matchingNumber, hS, csSup_singleton]

end MatchingAPI

section IsoInvariance

variable {V W : Type*}

private lemma edgeSet_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (M : G.Subgraph) : (M.map φ.toHom).edgeSet = Sym2.map φ '' M.edgeSet := by
  ext s
  induction s using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, Subgraph.map_adj, Set.mem_image]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact ⟨s(u, v), huv, rfl⟩
    · rintro ⟨t, ht, hEq⟩
      induction t using Sym2.ind with
      | _ u v =>
        change s(φ u, φ v) = s(x, y) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, v, ht, rfl, rfl⟩
        · exact ⟨v, u, ht.symm, rfl, rfl⟩

private lemma ncard_edgeSet_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (M : G.Subgraph) : (M.map φ.toHom).edgeSet.ncard = M.edgeSet.ncard := by
  rw [edgeSet_map_iso, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-- Graph isomorphisms preserve and reflect maximal matchings. -/
theorem Iso.isMaximalMatching_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {M : G.Subgraph} : IsMaximalMatching (M.map φ.toHom) ↔ IsMaximalMatching M := by
  rw [isMaximalMatching_iff, isMaximalMatching_iff, Subgraph.Iso.isMatching_map]
  constructor
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun u v huv ↦ ?_⟩
    rcases hcov (φ.map_rel_iff.mpr huv) with ⟨x, hxM, hx⟩ | ⟨x, hxM, hx⟩
    · exact Or.inl (φ.injective hx ▸ hxM)
    · exact Or.inr (φ.injective hx ▸ hxM)
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun x y hxy ↦ ?_⟩
    have huv : G.Adj (φ.symm x) (φ.symm y) := φ.symm.map_rel_iff.mpr hxy
    rcases hcov huv with hu | hv
    · exact Or.inl ⟨φ.symm x, hu, φ.apply_symm_apply x⟩
    · exact Or.inr ⟨φ.symm y, hv, φ.apply_symm_apply y⟩

/-- Graph isomorphisms preserve `matchingNumber`. -/
theorem Iso.matchingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber G = matchingNumber H := by
  rw [matchingNumber, matchingNumber]
  congr 1
  ext k
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map φ.toHom, (Subgraph.Iso.isMatching_map φ).mpr hM, ncard_edgeSet_map_iso φ M⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map φ.symm.toHom, (Subgraph.Iso.isMatching_map φ.symm).mpr hM,
      ncard_edgeSet_map_iso φ.symm M⟩

/-- Graph isomorphisms preserve `minmaxMatchingSize`. -/
theorem Iso.minmaxMatchingSize_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    minmaxMatchingSize G = minmaxMatchingSize H := by
  rw [minmaxMatchingSize, minmaxMatchingSize]
  congr 1
  ext k
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map φ.toHom, (Iso.isMaximalMatching_map φ).mpr hM, ncard_edgeSet_map_iso φ M⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map φ.symm.toHom, (Iso.isMaximalMatching_map φ.symm).mpr hM,
      ncard_edgeSet_map_iso φ.symm M⟩

/-- A graph isomorphism `φ : G ≃g H` induces an isomorphism between `priceSubgraph G (p ∘ φ)` and
`priceSubgraph H p`. -/
def Iso.priceSubgraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (p : W → ℝ) :
    priceSubgraph G (p ∘ φ) ≃g priceSubgraph H p where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [priceSubgraph_adj, Function.comp_apply, RelIso.coe_fn_toEquiv]
    exact and_congr_left' φ.map_rel_iff

/-- Graph isomorphisms preserve and reflect keepability of edge sets. -/
theorem Iso.isKeepable_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {S : Set (Sym2 V)} : IsKeepable H (Sym2.map φ '' S) ↔ IsKeepable G S := by
  rw [isKeepable_iff, isKeepable_iff]
  constructor
  · rintro ⟨hsub, p, hp, hiff⟩
    refine ⟨fun e he ↦ ?_, p ∘ φ, fun v ↦ hp (φ v), fun u v huv ↦ ?_⟩
    · have hmem := hsub ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v => exact G.mem_edgeSet.mpr (φ.map_rel_iff.mp (H.mem_edgeSet.mp hmem))
    · have h1 := hiff (φ.map_rel_iff.mpr huv)
      dsimp only [Function.comp_apply]
      rw [← h1]
      exact ⟨fun h ↦ ⟨s(u, v), h, rfl⟩, fun ⟨e, he, hEq⟩ ↦
        let hEq' : Sym2.map φ e = Sym2.map φ s(u, v) := hEq
        Sym2.map.injective φ.injective hEq' ▸ he⟩
  · rintro ⟨hsub, p, hp, hiff⟩
    refine ⟨?_, p ∘ φ.symm, fun w ↦ hp (φ.symm w), fun x y hxy ↦ ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v => exact H.mem_edgeSet.mpr (φ.map_rel_iff.mpr (G.mem_edgeSet.mp (hsub he)))
    · have huv : G.Adj (φ.symm x) (φ.symm y) := φ.symm.map_rel_iff.mpr hxy
      have h1 := hiff huv
      dsimp only [Function.comp_apply]
      rw [← h1]
      constructor
      · rintro ⟨e, he, hEq⟩
        have hEq' : Sym2.map φ e = Sym2.map φ s(φ.symm x, φ.symm y) := by
          simpa using hEq
        exact Sym2.map.injective φ.injective hEq' ▸ he
      · intro h
        exact ⟨s(φ.symm x, φ.symm y), h, by simp⟩

/-- Graph isomorphisms preserve `competitiveRatio`. -/
theorem Iso.competitiveRatio_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    competitiveRatio G = competitiveRatio H := by
  rw [competitiveRatio, competitiveRatio, Iso.matchingNumber_eq φ]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ φ.symm, fun w ↦ hp (φ.symm w), ?_⟩
    have hiso : priceSubgraph G p ≃g priceSubgraph H (p ∘ φ.symm) := by
      have hcomp : priceSubgraph G p = priceSubgraph G ((p ∘ φ.symm) ∘ φ) := by
        ext u v
        simp [Function.comp_apply]
      exact hcomp ▸ Iso.priceSubgraphIso φ (p ∘ φ.symm)
    rw [Iso.minmaxMatchingSize_eq hiso]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ φ, fun v ↦ hp (φ v), ?_⟩
    rw [Iso.minmaxMatchingSize_eq (Iso.priceSubgraphIso φ p)]

end IsoInvariance

end Papers.arxiv_2302_11902
