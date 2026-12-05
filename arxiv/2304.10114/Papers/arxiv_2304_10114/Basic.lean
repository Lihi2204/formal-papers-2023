module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Elif Tan, "Edge general
   position sets in Fibonacci and Lucas cubes", arXiv:2304.10114,
   https://arxiv.org/abs/2304.10114v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCube
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Foundations for Edge General Position Sets in Partial Cubes

This module formalizes the foundational definitions and Section 2 preliminaries of Klavžar and Tan,
*"Edge general position sets in Fibonacci and Lucas cubes"* (`arXiv:2304.10114v1`):

- General position sets (`IsGeneralPositionSet`) and general position number
  (`generalPositionNum`).
- Edge general position sets (`IsEdgeGeneralPositionSet`), maximal edge general position sets
  (`IsMaximalEdgeGeneralPositionSet`), and edge general position number
  (`edgeGeneralPositionNum`).
- The Djoković–Winkler relation $\Theta$ (`DjokovicWinkler`), isometric embeddings
  (`IsIsometricEmbedding`), partial cubes (`IsPartialCube`), and coordinate $\Theta$-classes
  (`coordThetaClass`, bridging to `SimpleGraph.coordEdgeSet`).
- Lemma 2.1 (`hosoya_fib_ineq`): the Fibonacci inequality $F_n \ge F_i F_{n-i+1}$ for
  $1 \le n$ and $0 \le i \le \lfloor n / 2 \rfloor$.
-/

namespace Papers.arxiv_2304_10114

open SimpleGraph

public section

section Definitions

variable {V : Type*}

/-- A set of vertices `S ⊆ V(G)` is a *general position set* of `G` if no three distinct vertices
from `S` lie on a common shortest path of `G`. -/
def IsGeneralPositionSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ∈ p.support → y ∈ p.support → z ∈ p.support →
      x = y ∨ x = z ∨ y = z

/-- Definitional unfolding of `IsGeneralPositionSet`. -/
theorem isGeneralPositionSet_def (G : SimpleGraph V) (S : Set V) :
    IsGeneralPositionSet G S =
      (∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
          x ∈ p.support → y ∈ p.support → z ∈ p.support →
          x = y ∨ x = z ∨ y = z) := by
  unfold IsGeneralPositionSet
  rfl

/-- Characterization of `IsGeneralPositionSet`. -/
theorem isGeneralPositionSet_iff {G : SimpleGraph V} {S : Set V} :
    IsGeneralPositionSet G S ↔
      ∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
          x ∈ p.support → y ∈ p.support → z ∈ p.support →
          x = y ∨ x = z ∨ y = z := by
  unfold IsGeneralPositionSet
  rfl

/-- The *general position number* $\mathrm{gp}(G)$ of a graph `G`, defined as the supremum of
cardinalities of finite general position sets of `G` (equal to the maximum when `G` has finitely
many vertices). -/
noncomputable def generalPositionNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.Finite ∧ IsGeneralPositionSet G S ∧ S.ncard = k}

/-- Definitional unfolding of `generalPositionNum`. -/
theorem generalPositionNum_def (G : SimpleGraph V) :
    generalPositionNum G =
      sSup {k : ℕ | ∃ S : Set V, S.Finite ∧ IsGeneralPositionSet G S ∧ S.ncard = k} := by
  unfold generalPositionNum
  rfl

/-- A set of edges `X ⊆ E(G)` is an *edge general position set* of `G` if no three distinct edges
from `X` lie on a common shortest path of `G`. -/
def IsEdgeGeneralPositionSet (G : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  X ⊆ G.edgeSet ∧
    ∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
      ∀ e₁ ∈ X, ∀ e₂ ∈ X, ∀ e₃ ∈ X,
        e₁ ∈ p.edgeSet → e₂ ∈ p.edgeSet → e₃ ∈ p.edgeSet →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃

/-- Definitional unfolding of `IsEdgeGeneralPositionSet`. -/
theorem isEdgeGeneralPositionSet_def (G : SimpleGraph V) (X : Set (Sym2 V)) :
    IsEdgeGeneralPositionSet G X =
      (X ⊆ G.edgeSet ∧
        ∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
          ∀ e₁ ∈ X, ∀ e₂ ∈ X, ∀ e₃ ∈ X,
            e₁ ∈ p.edgeSet → e₂ ∈ p.edgeSet → e₃ ∈ p.edgeSet →
            e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := by
  unfold IsEdgeGeneralPositionSet
  rfl

/-- Characterization of `IsEdgeGeneralPositionSet`. -/
theorem isEdgeGeneralPositionSet_iff {G : SimpleGraph V} {X : Set (Sym2 V)} :
    IsEdgeGeneralPositionSet G X ↔
      X ⊆ G.edgeSet ∧
        ∀ {u v : V} (p : G.Walk u v), p.IsGeodesic →
          ∀ e₁ ∈ X, ∀ e₂ ∈ X, ∀ e₃ ∈ X,
            e₁ ∈ p.edgeSet → e₂ ∈ p.edgeSet → e₃ ∈ p.edgeSet →
            e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  unfold IsEdgeGeneralPositionSet
  rfl

/-- An edge general position set `X` of `G` is *maximal* if no edge `e ∈ E(G) \ X` can be added
to `X` while preserving the edge general position property. -/
def IsMaximalEdgeGeneralPositionSet (G : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  IsEdgeGeneralPositionSet G X ∧
    ∀ e ∈ G.edgeSet, e ∉ X → ¬IsEdgeGeneralPositionSet G (insert e X)

/-- Definitional unfolding of `IsMaximalEdgeGeneralPositionSet`. -/
theorem isMaximalEdgeGeneralPositionSet_def (G : SimpleGraph V) (X : Set (Sym2 V)) :
    IsMaximalEdgeGeneralPositionSet G X =
      (IsEdgeGeneralPositionSet G X ∧
        ∀ e ∈ G.edgeSet, e ∉ X → ¬IsEdgeGeneralPositionSet G (insert e X)) := by
  unfold IsMaximalEdgeGeneralPositionSet
  rfl

/-- Characterization of `IsMaximalEdgeGeneralPositionSet`. -/
theorem isMaximalEdgeGeneralPositionSet_iff {G : SimpleGraph V} {X : Set (Sym2 V)} :
    IsMaximalEdgeGeneralPositionSet G X ↔
      IsEdgeGeneralPositionSet G X ∧
        ∀ e ∈ G.edgeSet, e ∉ X → ¬IsEdgeGeneralPositionSet G (insert e X) := by
  unfold IsMaximalEdgeGeneralPositionSet
  rfl

/-- A maximal edge general position set is an edge general position set. -/
theorem IsMaximalEdgeGeneralPositionSet.isEdgeGeneralPositionSet {G : SimpleGraph V}
    {X : Set (Sym2 V)} (hX : IsMaximalEdgeGeneralPositionSet G X) :
    IsEdgeGeneralPositionSet G X :=
  hX.1

/-- No edge outside a maximal edge general position set can be inserted while preserving the
edge general position property. -/
theorem IsMaximalEdgeGeneralPositionSet.not_insert {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsMaximalEdgeGeneralPositionSet G X) {e : Sym2 V} (he : e ∈ G.edgeSet) (henot : e ∉ X) :
    ¬IsEdgeGeneralPositionSet G (insert e X) :=
  hX.2 e he henot

/-- The *edge general position number* $\mathrm{gp}_e(G)$ of a graph `G`, defined as the supremum
of cardinalities of finite edge general position sets of `G` (equal to the maximum when `G` has
finitely many edges). -/
noncomputable def edgeGeneralPositionNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ X : Set (Sym2 V), X.Finite ∧ IsEdgeGeneralPositionSet G X ∧ X.ncard = k}

/-- Definitional unfolding of `edgeGeneralPositionNum`. -/
theorem edgeGeneralPositionNum_def (G : SimpleGraph V) :
    edgeGeneralPositionNum G =
      sSup {k : ℕ | ∃ X : Set (Sym2 V), X.Finite ∧ IsEdgeGeneralPositionSet G X ∧ X.ncard = k} := by
  unfold edgeGeneralPositionNum
  rfl

/-- Membership of an edge general position set in `G.edgeSet`. -/
theorem IsEdgeGeneralPositionSet.subset_edgeSet {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsEdgeGeneralPositionSet G X) : X ⊆ G.edgeSet :=
  hX.1

/-- Along any geodesic walk, any three edges in an edge general position set cannot be pairwise
distinct. -/
theorem IsEdgeGeneralPositionSet.eq_or_eq_of_mem_geodesic {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsEdgeGeneralPositionSet G X) {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic)
    {e₁ e₂ e₃ : Sym2 V} (he₁ : e₁ ∈ X) (he₂ : e₂ ∈ X) (he₃ : e₃ ∈ X)
    (hp₁ : e₁ ∈ p.edgeSet) (hp₂ : e₂ ∈ p.edgeSet) (hp₃ : e₃ ∈ p.edgeSet) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ :=
  hX.2 p hp e₁ he₁ e₂ he₂ e₃ he₃ hp₁ hp₂ hp₃

/-- Every subset of an edge general position set is an edge general position set. -/
theorem IsEdgeGeneralPositionSet.mono {G : SimpleGraph V} {X Y : Set (Sym2 V)}
    (hY : IsEdgeGeneralPositionSet G Y) (hXY : X ⊆ Y) : IsEdgeGeneralPositionSet G X :=
  ⟨hXY.trans hY.1, fun p hp e₁ he₁ e₂ he₂ e₃ he₃ hp₁ hp₂ hp₃ ↦
    hY.2 p hp e₁ (hXY he₁) e₂ (hXY he₂) e₃ (hXY he₃) hp₁ hp₂ hp₃⟩

/-- The empty set of edges is an edge general position set of `G`. -/
@[simp]
theorem isEdgeGeneralPositionSet_empty (G : SimpleGraph V) :
    IsEdgeGeneralPositionSet G ∅ :=
  ⟨Set.empty_subset _, fun _ _ _ he₁ ↦ False.elim he₁⟩

/-- Upper bound for $\mathrm{gp}_e(G)$: if every finite edge general position set of `G` has
cardinality at most `m`, then `edgeGeneralPositionNum G ≤ m`. -/
theorem edgeGeneralPositionNum_le {G : SimpleGraph V} {m : ℕ}
    (hm : ∀ X : Set (Sym2 V), X.Finite → IsEdgeGeneralPositionSet G X → X.ncard ≤ m) :
    edgeGeneralPositionNum G ≤ m := by
  apply csSup_le
  · exact ⟨0, ∅, Set.finite_empty, isEdgeGeneralPositionSet_empty G, Set.ncard_empty _⟩
  · rintro k ⟨X, hXfin, hX, rfl⟩
    exact hm X hXfin hX

private theorem list_nodup_length_le_two_of_pairwise_eq {α : Type*} {l : List α}
    (hnodup : l.Nodup)
    (hpair : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a = b ∨ a = c ∨ b = c) :
    l.length ≤ 2 := by
  match l with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: _ =>
    exfalso
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha, hnodup'⟩ := hnodup
    rw [List.nodup_cons] at hnodup'
    obtain ⟨hb, _⟩ := hnodup'
    rcases hpair a (by simp) b (by simp) c (by simp) with rfl | rfl | rfl
    · exact ha (by simp)
    · exact ha (by simp)
    · exact hb (by simp)

/-- An edge general position set intersects the edges of any geodesic walk in at most two edges. -/
theorem IsEdgeGeneralPositionSet.ncard_inter_walk_le_two {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsEdgeGeneralPositionSet G X) {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic) :
    (X ∩ p.edgeSet).ncard ≤ 2 := by
  classical
  have hfin : (X ∩ p.edgeSet).Finite :=
    (List.finite_toSet p.edges).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card (X ∩ p.edgeSet) hfin]
  have hsub : hfin.toFinset ⊆ (p.edges.filter fun e ↦ decide (e ∈ hfin.toFinset)).toFinset := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
    refine ⟨?_, he⟩
    rw [Set.Finite.mem_toFinset] at he
    exact Walk.mem_edgeSet.mp he.2
  calc hfin.toFinset.card
      ≤ (p.edges.filter fun e ↦ decide (e ∈ hfin.toFinset)).toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ (p.edges.filter fun e ↦ decide (e ∈ hfin.toFinset)).length :=
        List.toFinset_card_le _
    _ ≤ 2 := by
        refine list_nodup_length_le_two_of_pairwise_eq (hp.isPath.edges_nodup.filter _) ?_
        intro e₁ he₁ e₂ he₂ e₃ he₃
        simp only [List.mem_filter, decide_eq_true_eq, Set.Finite.mem_toFinset] at he₁ he₂ he₃
        exact hX.2 p hp e₁ he₁.2.1 e₂ he₂.2.1 e₃ he₃.2.1 he₁.2.2 he₂.2.2 he₃.2.2

/-- In a graph with finitely many edges, every edge general position set has cardinality at most
the edge general position number $\mathrm{gp}_e(G)$. -/
theorem IsEdgeGeneralPositionSet.ncard_le_edgeGeneralPositionNum {G : SimpleGraph V}
    [Finite G.edgeSet] {X : Set (Sym2 V)} (hX : IsEdgeGeneralPositionSet G X) :
    X.ncard ≤ edgeGeneralPositionNum G := by
  have hfinG : G.edgeSet.Finite := Set.toFinite G.edgeSet
  have hbdd : BddAbove
      {k : ℕ | ∃ Y : Set (Sym2 V), Y.Finite ∧ IsEdgeGeneralPositionSet G Y ∧ Y.ncard = k} := by
    refine ⟨G.edgeSet.ncard, ?_⟩
    rintro k ⟨Y, _, hY, rfl⟩
    exact Set.ncard_le_ncard hY.1 hfinG
  exact le_csSup hbdd ⟨X, hfinG.subset hX.1, hX, rfl⟩

/-- If `E(G)` is covered by a family `(p i)` (`i : ι`) of geodesic walks together with a set
`R ⊆ E(G)` of uncovered edges, then $\mathrm{gp}_e(G) \le 2|\iota| + |R|$. -/
theorem edgeGeneralPositionNum_le_two_mul_of_geodesicEdgeCover {G : SimpleGraph V}
    [Finite G.edgeSet] {ι : Type*} [Fintype ι]
    (u v : ι → V) (p : ∀ i : ι, G.Walk (u i) (v i)) (hp : ∀ i, (p i).IsGeodesic)
    (R : Set (Sym2 V)) (hR : R ⊆ G.edgeSet) (hcov : G.edgeSet ⊆ (⋃ i, (p i).edgeSet) ∪ R) :
    edgeGeneralPositionNum G ≤ 2 * Fintype.card ι + R.ncard := by
  classical
  have hfinG : G.edgeSet.Finite := Set.toFinite G.edgeSet
  have hfinR : R.Finite := hfinG.subset hR
  apply csSup_le
  · exact ⟨0, ∅, Set.finite_empty, isEdgeGeneralPositionSet_empty G, Set.ncard_empty _⟩
  · rintro k ⟨X, hXfin, hX, rfl⟩
    rw [Set.ncard_eq_toFinset_card X hXfin, Set.ncard_eq_toFinset_card R hfinR]
    have hsub : hXfin.toFinset ⊆
        (Finset.univ.biUnion fun i : ι ↦ ((p i).edges.filter fun e ↦ decide (e ∈ X)).toFinset) ∪
          hfinR.toFinset := by
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Set.Finite.mem_toFinset]
      rcases hcov (hX.1 he) with hU | hRmem
      · rw [Set.mem_iUnion] at hU
        obtain ⟨i, hi⟩ := hU
        exact Or.inl ⟨i, Walk.mem_edgeSet.mp hi, he⟩
      · exact Or.inr hRmem
    calc hXfin.toFinset.card
        ≤ ((Finset.univ.biUnion fun i : ι ↦
            ((p i).edges.filter fun e ↦ decide (e ∈ X)).toFinset) ∪ hfinR.toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.biUnion fun i : ι ↦
            ((p i).edges.filter fun e ↦ decide (e ∈ X)).toFinset).card + hfinR.toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ (∑ i : ι, ((p i).edges.filter fun e ↦ decide (e ∈ X)).toFinset.card) +
            hfinR.toFinset.card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _i : ι, 2) + hfinR.toFinset.card := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
          have hle := hX.ncard_inter_walk_le_two (hp i)
          have hfin_i : (X ∩ (p i).edgeSet).Finite :=
            (List.finite_toSet (p i).edges).subset Set.inter_subset_right
          rw [Set.ncard_eq_toFinset_card (X ∩ (p i).edgeSet) hfin_i] at hle
          have hsub_i : ((p i).edges.filter fun e ↦ decide (e ∈ X)).toFinset ⊆ hfin_i.toFinset := by
            intro e he
            rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
            rw [Set.Finite.mem_toFinset]
            exact ⟨he.2, Walk.mem_edgeSet.mpr he.1⟩
          exact (Finset.card_le_card hsub_i).trans hle
      _ = 2 * Fintype.card ι + hfinR.toFinset.card := by
          simp [Finset.sum_const, mul_comm]

/-- The *Djoković–Winkler relation* $\Theta$ on edges of `G`: edges `xy` and `uv` of `G` are in
relation $\Theta$ if $d_G(x, u) + d_G(y, v) \ne d_G(x, v) + d_G(y, u)$. -/
def DjokovicWinkler (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
    Sym2.lift ⟨fun x y ↦
      Sym2.lift ⟨fun u v ↦ G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u,
        fun u v ↦ propext (by
          dsimp
          rw [add_comm (G.dist x v) (G.dist y u), add_comm (G.dist x u) (G.dist y v)]
          exact ne_comm)⟩ e₂,
      fun x y ↦ propext (Sym2.inductionOn e₂ fun u v ↦ by
        dsimp
        rw [add_comm (G.dist y u) (G.dist x v), add_comm (G.dist y v) (G.dist x u)]
        exact ne_comm)⟩ e₁

/-- Definitional unfolding of `DjokovicWinkler`. -/
theorem djokovicWinkler_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    DjokovicWinkler G e₁ e₂ =
      (e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
        Sym2.lift ⟨fun x y ↦
          Sym2.lift ⟨fun u v ↦ G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u,
            fun u v ↦ propext (by
              dsimp
              rw [add_comm (G.dist x v) (G.dist y u), add_comm (G.dist x u) (G.dist y v)]
              exact ne_comm)⟩ e₂,
          fun x y ↦ propext (Sym2.inductionOn e₂ fun u v ↦ by
            dsimp
            rw [add_comm (G.dist y u) (G.dist x v), add_comm (G.dist y v) (G.dist x u)]
            exact ne_comm)⟩ e₁) := by
  unfold DjokovicWinkler
  rfl

/-- Characterization of `DjokovicWinkler`. -/
theorem djokovicWinkler_iff {G : SimpleGraph V} {e₁ e₂ : Sym2 V} :
    DjokovicWinkler G e₁ e₂ ↔
      e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
        Sym2.lift ⟨fun x y ↦
          Sym2.lift ⟨fun u v ↦ G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u,
            fun u v ↦ propext (by
              dsimp
              rw [add_comm (G.dist x v) (G.dist y u), add_comm (G.dist x u) (G.dist y v)]
              exact ne_comm)⟩ e₂,
          fun x y ↦ propext (Sym2.inductionOn e₂ fun u v ↦ by
            dsimp
            rw [add_comm (G.dist y u) (G.dist x v), add_comm (G.dist y v) (G.dist x u)]
            exact ne_comm)⟩ e₁ := by
  unfold DjokovicWinkler
  rfl

/-- Endpoint characterization of `DjokovicWinkler` for two edges `s(x, y)` and `s(u, v)` of `G`. -/
theorem djokovicWinkler_sym2_iff {G : SimpleGraph V} {x y u v : V} :
    G.Adj x y → G.Adj u v →
      (DjokovicWinkler G s(x, y) s(u, v) ↔
        G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u) := by
  intro hxy huv
  simp [DjokovicWinkler, hxy, huv]

/-- The first edge in a `DjokovicWinkler` pair belongs to `G.edgeSet`. -/
theorem DjokovicWinkler.mem_edgeSet_left {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : DjokovicWinkler G e₁ e₂) : e₁ ∈ G.edgeSet :=
  h.1

/-- The second edge in a `DjokovicWinkler` pair belongs to `G.edgeSet`. -/
theorem DjokovicWinkler.mem_edgeSet_right {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : DjokovicWinkler G e₁ e₂) : e₂ ∈ G.edgeSet :=
  h.2.1

/-- Symmetry of the Djoković–Winkler relation $\Theta$. -/
theorem DjokovicWinkler.symm {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : DjokovicWinkler G e₁ e₂) : DjokovicWinkler G e₂ e₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h with ⟨_, _, hrel⟩
  induction e₁ using Sym2.ind with
  | _ x y =>
    induction e₂ using Sym2.ind with
    | _ u v =>
      dsimp at hrel ⊢
      rw [G.dist_comm (u := u), G.dist_comm (u := v),
        G.dist_comm (u := u), G.dist_comm (u := v), add_comm (G.dist y u) (G.dist x v)]
      exact hrel

/-- A map `f : V → W` is an *isometric embedding* of `G` into `H` if it preserves extended graph
distance `H.edist (f u) (f v) = G.edist u v` for all $u, v \in V(G)$ (so in particular `f` is
injective and preserves reachability, adjacency, and finite graph distance). -/
def IsIsometricEmbedding {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ u v : V, H.edist (f u) (f v) = G.edist u v

/-- Definitional unfolding of `IsIsometricEmbedding`. -/
theorem isIsometricEmbedding_def {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    IsIsometricEmbedding G H f = ∀ u v : V, H.edist (f u) (f v) = G.edist u v := by
  unfold IsIsometricEmbedding
  rfl

/-- Characterization of `IsIsometricEmbedding` in terms of extended graph distance. -/
theorem isIsometricEmbedding_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} :
    IsIsometricEmbedding G H f ↔ ∀ u v : V, H.edist (f u) (f v) = G.edist u v := by
  unfold IsIsometricEmbedding
  rfl

/-- The identity map is an isometric embedding of any graph into itself. -/
theorem IsIsometricEmbedding.id (G : SimpleGraph V) : IsIsometricEmbedding G G id :=
  fun _ _ ↦ rfl

/-- An isometric embedding preserves extended graph distance. -/
theorem IsIsometricEmbedding.edist_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (u v : V) :
    H.edist (f u) (f v) = G.edist u v :=
  hf u v

/-- An isometric embedding preserves finite graph distance `SimpleGraph.dist`. -/
theorem IsIsometricEmbedding.dist_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) (u v : V) :
    H.dist (f u) (f v) = G.dist u v := by
  simp only [SimpleGraph.dist, hf.edist_eq]

/-- Every isometric embedding is injective. -/
theorem IsIsometricEmbedding.injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) : Function.Injective f := by
  intro u v huv
  rw [← G.edist_eq_zero_iff, ← hf.edist_eq, huv, H.edist_self]

/-- An isometric embedding preserves and reflects reachability. -/
theorem IsIsometricEmbedding.reachable_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) {u v : V} :
    G.Reachable u v ↔ H.Reachable (f u) (f v) := by
  rw [← G.edist_ne_top_iff_reachable, ← H.edist_ne_top_iff_reachable, hf.edist_eq]

/-- An isometric embedding preserves and reflects adjacency. -/
theorem IsIsometricEmbedding.adj_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : IsIsometricEmbedding G H f) {u v : V} :
    G.Adj u v ↔ H.Adj (f u) (f v) := by
  rw [← G.edist_eq_one_iff_adj, ← H.edist_eq_one_iff_adj, hf.edist_eq]

/-- A map preserving `SimpleGraph.dist` between graphs in which all pairs `(u, v)` and
`(f u, f v)` are reachable is an isometric embedding. -/
theorem IsIsometricEmbedding.of_dist_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hG : ∀ u v : V, G.Reachable u v) (hH : ∀ u v : V, H.Reachable (f u) (f v))
    (hdist : ∀ u v : V, H.dist (f u) (f v) = G.dist u v) :
    IsIsometricEmbedding G H f := by
  intro u v
  rw [← (hH u v).coe_dist_eq_edist, ← (hG u v).coe_dist_eq_edist, hdist u v]

/-- A graph `G` is a *partial cube* if it is connected and admits an isometric embedding into some
$n$-dimensional hypercube $Q_n$. -/
def IsPartialCube (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f

/-- Definitional unfolding of `IsPartialCube`. -/
theorem isPartialCube_def (G : SimpleGraph V) :
    IsPartialCube G =
      (G.Connected ∧
        ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f) := by
  unfold IsPartialCube
  rfl

/-- Characterization of `IsPartialCube`. -/
theorem isPartialCube_iff {G : SimpleGraph V} :
    IsPartialCube G ↔
      G.Connected ∧
        ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f := by
  unfold IsPartialCube
  rfl

/-- A partial cube is connected. -/
theorem IsPartialCube.connected {G : SimpleGraph V} (hG : IsPartialCube G) : G.Connected :=
  hG.1

/-- A partial cube admits an isometric embedding into some hypercube $Q_n$. -/
theorem IsPartialCube.exists_embedding {G : SimpleGraph V} (hG : IsPartialCube G) :
    ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f :=
  hG.2

/-- Non-vacuity check: the complete graph on two vertices $K_2$ is a partial cube. -/
theorem isPartialCube_completeGraph_fin2 : IsPartialCube (completeGraph (Fin 2)) := by
  have hpre : (completeGraph (Fin 2)).Preconnected := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact .rfl
  refine ⟨⟨hpre⟩, 1, fun u _ ↦ u == 1, ?_⟩
  refine IsIsometricEmbedding.of_dist_eq hpre (fun u v ↦ (connected_hypercubeGraph 1) _ _)
    (fun u v ↦ ?_)
  rw [dist_hypercubeGraph]
  fin_cases u <;> fin_cases v
  · simp [SimpleGraph.dist_self]
  · rw [(completeGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)]; decide
  · rw [(completeGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)]; decide
  · simp [SimpleGraph.dist_self]

/-- Non-degeneracy check: `⊥ : SimpleGraph (Fin 2)` is not a partial cube. -/
theorem not_isPartialCube_bot_fin2 : ¬IsPartialCube (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have hreach : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := h.connected 0 1
  rcases hreach with ⟨w⟩
  cases w with
  | cons hadj _ => cases hadj

/-- Non-degeneracy check: a constant map out of a disconnected graph fails `IsIsometricEmbedding`
despite trivially preserving `SimpleGraph.dist`. -/
theorem not_isIsometricEmbedding_bot_fin2_const :
    ¬IsIsometricEmbedding (⊥ : SimpleGraph (Fin 2)) (hypercubeGraph 1) (fun _ _ ↦ false) := by
  intro h
  have hinj : (0 : Fin 2) = 1 := h.injective rfl
  cases hinj

/-- For a graph `G` embedded into $\{0, 1\}^n$ via `f`, the $i$-th coordinate $\Theta$-class
$\Theta_i(G)$ consists of all edges of `G` whose endpoints differ in coordinate `i`. -/
abbrev coordThetaClass (G : SimpleGraph V) {n : ℕ} (f : V → (Fin n → Bool))
    (i : Fin n) : Set (Sym2 V) :=
  coordEdgeSet G f i

end Definitions

section IsometricHypercubeLemmas

variable {V : Type*}

private theorem hammingDist_eq_sum_ite {n : ℕ} (a b : Fin n → Bool) :
    hammingDist a b = ∑ k : Fin n, if a k ≠ b k then 1 else 0 := by
  simp only [hammingDist, Finset.card_filter]

/-- In a graph `G` isometrically embedded into $Q_n$ via `f`, two edges `e₁, e₂ ∈ E(G)` are in
the Djoković–Winkler relation $\Theta$ if and only if they belong to the same coordinate
$\Theta$-class $\Theta_i(G)$ for some $i \in \mathrm{Fin}\,n$. -/
theorem isIsometricEmbedding_hypercubeGraph_djokovicWinkler_iff {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) :
    DjokovicWinkler G e₁ e₂ ↔
      ∃ i : Fin n, e₁ ∈ coordThetaClass G f i ∧ e₂ ∈ coordThetaClass G f i := by
  induction e₁ using Sym2.ind with
  | _ x y =>
    induction e₂ using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he₁ he₂
      rw [djokovicWinkler_sym2_iff he₁ he₂]
      have hxy : (hypercubeGraph n).Adj (f x) (f y) := hf.adj_iff.mp he₁
      have huv : (hypercubeGraph n).Adj (f u) (f v) := hf.adj_iff.mp he₂
      obtain ⟨i, hxi_yi, hxy_other⟩ := hypercubeGraph_adj.mp hxy
      obtain ⟨j, huj_vj, huv_other⟩ := hypercubeGraph_adj.mp huv
      have hd_xu : G.dist x u = hammingDist (f x) (f u) := by
        rw [← hf.dist_eq x u, dist_hypercubeGraph]
      have hd_yv : G.dist y v = hammingDist (f y) (f v) := by
        rw [← hf.dist_eq y v, dist_hypercubeGraph]
      have hd_xv : G.dist x v = hammingDist (f x) (f v) := by
        rw [← hf.dist_eq x v, dist_hypercubeGraph]
      have hd_yu : G.dist y u = hammingDist (f y) (f u) := by
        rw [← hf.dist_eq y u, dist_hypercubeGraph]
      rw [hd_xu, hd_yv, hd_xv, hd_yu]
      constructor
      · intro hneq
        by_cases hij : i = j
        · subst hij
          exact ⟨i, mem_coordEdgeSet.mpr ⟨he₁, hxi_yi⟩, mem_coordEdgeSet.mpr ⟨he₂, huj_vj⟩⟩
        · exfalso
          apply hneq
          have h1 : hammingDist (f x) (f u) + hammingDist (f y) (f v) =
              ∑ k : Fin n,
                ((if f x k ≠ f u k then 1 else 0) + (if f y k ≠ f v k then 1 else 0)) := by
            simp only [hammingDist_eq_sum_ite, Finset.sum_add_distrib]
          have h2 : hammingDist (f x) (f v) + hammingDist (f y) (f u) =
              ∑ k : Fin n,
                ((if f x k ≠ f v k then 1 else 0) + (if f y k ≠ f u k then 1 else 0)) := by
            simp only [hammingDist_eq_sum_ite, Finset.sum_add_distrib]
          rw [h1, h2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki
            have hfu_fv : f u k = f v k := huv_other k hij
            rw [hfu_fv, add_comm]
          · have hfx_fy : f x k = f y k := hxy_other k hki
            rw [hfx_fy, add_comm]
      · rintro ⟨k, hk1, hk2⟩
        rcases mem_coordEdgeSet.mp hk1 with ⟨_, hxk_yk⟩
        rcases mem_coordEdgeSet.mp hk2 with ⟨_, huk_vk⟩
        have hki : k = i := by
          by_contra hne; exact hxk_yk (hxy_other k hne)
        have hkj : k = j := by
          by_contra hne; exact huk_vk (huv_other k hne)
        subst hki
        have hij : k = j := hkj
        subst hij
        have h1 : hammingDist (f x) (f u) + hammingDist (f y) (f v) =
            ∑ m : Fin n,
              ((if f x m ≠ f u m then 1 else 0) + (if f y m ≠ f v m then 1 else 0)) := by
          simp only [hammingDist_eq_sum_ite, Finset.sum_add_distrib]
        have h2 : hammingDist (f x) (f v) + hammingDist (f y) (f u) =
            ∑ m : Fin n,
              ((if f x m ≠ f v m then 1 else 0) + (if f y m ≠ f u m then 1 else 0)) := by
          simp only [hammingDist_eq_sum_ite, Finset.sum_add_distrib]
        rw [h1, h2]
        have hother : ∀ m ∈ (Finset.univ.erase k),
            (if f x m ≠ f u m then 1 else 0) + (if f y m ≠ f v m then 1 else 0) =
            (if f x m ≠ f v m then 1 else 0) + (if f y m ≠ f u m then 1 else 0) := by
          intro m hm
          have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
          rw [hxy_other m hmk, add_comm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          Finset.sum_congr rfl hother]
        cases hfx : f x k <;> cases hfy : f y k <;> cases hfu : f u k <;> cases hfv : f v k <;>
          simp_all

/-- Along any geodesic walk `p` in a graph `G` isometrically embedded into $Q_n$, each
coordinate $\Theta$-class $\Theta_i(G)$ contains at most one edge of `p`. -/
theorem Walk.IsGeodesic.not_two_mem_coordThetaClass {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic) {i : Fin n}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ coordThetaClass G f i) (he₂ : e₂ ∈ coordThetaClass G f i)
    (hp₁ : e₁ ∈ p.edgeSet) (hp₂ : e₂ ∈ p.edgeSet) :
    e₁ = e₂ := by
  classical
  let diffPred (j : Fin n) (e : Sym2 V) : Bool :=
    decide (Sym2.lift ⟨fun x y ↦ f x j ≠ f y j, fun _ _ ↦ propext ne_comm⟩ e)
  have hcount : ∀ {a b : V} (q : G.Walk a b),
      (∑ j : Fin n, (q.edges.filter (diffPred j)).length) = q.length := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a c b hadj q ih =>
      simp only [Walk.edges_cons, List.filter_cons, Walk.length_cons]
      have hQadj : (hypercubeGraph n).Adj (f a) (f c) := hf.adj_iff.mp hadj
      obtain ⟨j₀, hj₀_ne, hj₀_other⟩ := hypercubeGraph_adj.mp hQadj
      have hstep : (∑ j : Fin n, (if diffPred j s(a, c) = true then 1 else 0)) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h0 : (if diffPred j₀ s(a, c) = true then 1 else 0) = 1 := by
          dsimp [diffPred]; simp [hj₀_ne]
        have hrest : (∑ j ∈ Finset.univ.erase j₀,
            (if diffPred j s(a, c) = true then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          dsimp [diffPred]; simp [hj₀_other j hne]
        rw [h0, hrest]
      have hsplit : (∑ j : Fin n,
          (if diffPred j s(a, c) = true then s(a, c) :: q.edges.filter (diffPred j)
          else q.edges.filter (diffPred j)).length) =
          (∑ j : Fin n, (if diffPred j s(a, c) = true then 1 else 0)) +
          (∑ j : Fin n, (q.edges.filter (diffPred j)).length) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [Nat.add_comm]
      rw [hsplit, hstep, ih]; omega
  have hlower : ∀ {a b : V} (q : G.Walk a b) (j : Fin n),
      (if f a j ≠ f b j then 1 else 0) ≤ (q.edges.filter (diffPred j)).length := by
    intro a b q j
    induction q with
    | nil => simp
    | @cons a c b hadj q ih =>
      simp only [Walk.edges_cons, List.filter_cons]
      dsimp [diffPred]
      cases hab : decide (f a j ≠ f b j) <;>
        cases hac : decide (f a j ≠ f c j) <;>
        cases hcb : decide (f c j ≠ f b j) <;>
        simp_all; omega
  have hsum_eq : (∑ j : Fin n, (p.edges.filter (diffPred j)).length) =
      ∑ j : Fin n, (if f u j ≠ f v j then 1 else 0) := by
    rw [hcount p, hp, ← hf.dist_eq u v, dist_hypercubeGraph, hammingDist_eq_sum_ite]
  have hi_eq : (p.edges.filter (diffPred i)).length = (if f u i ≠ f v i then 1 else 0) := by
    by_contra hne
    have hlt : (if f u i ≠ f v i then 1 else 0) < (p.edges.filter (diffPred i)).length :=
      lt_of_le_of_ne (hlower p i) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ hlower p j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have hlen_le_one : (p.edges.filter (diffPred i)).length ≤ 1 := by
    rw [hi_eq]; split_ifs <;> omega
  have hm₁ : e₁ ∈ p.edges.filter (diffPred i) :=
    List.mem_filter.mpr ⟨Walk.mem_edgeSet.mp hp₁, decide_eq_true (mem_coordEdgeSet_iff.mp he₁).2⟩
  have hm₂ : e₂ ∈ p.edges.filter (diffPred i) :=
    List.mem_filter.mpr ⟨Walk.mem_edgeSet.mp hp₂, decide_eq_true (mem_coordEdgeSet_iff.mp he₂).2⟩
  match hfilt : p.edges.filter (diffPred i) with
  | [] => rw [hfilt] at hm₁; cases hm₁
  | [_] =>
    rw [hfilt, List.mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm
  | _ :: _ :: _ =>
    rw [hfilt] at hlen_le_one
    simp at hlen_le_one

end IsometricHypercubeLemmas

section Hosoya

/-- Hosoya's Fibonacci inequality: if $n$ is a positive integer and
$0 \le i \le \lfloor n / 2 \rfloor$, then $F_i F_{n-i+1} \le F_n$. -/
theorem hosoya_fib_ineq {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n / 2) :
    Nat.fib i * Nat.fib (n - i + 1) ≤ Nat.fib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases i with
  | zero =>
    simp
  | succ k =>
    have hk : k + 1 ≤ (m + 1) / 2 := hi
    have hsum : k + (m + 1 - (k + 1)) + 1 = m + 1 := by omega
    have hfib := Nat.fib_add k (m + 1 - (k + 1))
    rw [hsum] at hfib
    rw [hfib]
    exact Nat.le_add_left _ _

end Hosoya

end

end Papers.arxiv_2304_10114
