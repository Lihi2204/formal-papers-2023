module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.GraphFactor.PartialParityFactor
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import TauCeti.Combinatorics.Graph.Incidence.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Foundations: Hypergraph Toughness, Berge-$k$-Factors, and the Bipartite Reduction

Foundational definitions, bridges, and preliminary reductions for `arXiv:2304.14172v3`
(*A sufficient condition for a hypergraph to have a Berge-$k$-factor* by Yuping Gao, Songling Shan,
and Gexin Yu) supporting Theorem 1.1 and Corollary 1.2 under standard Lean axioms: hypergraphs
allowing loops and parallel edges, vertex deletion (`Hypergraph.deleteVertices`,
`HasNonemptyEdges.hypergraphDelete`), `HasNoHypergraphCutset`, `IsHypergraphTough` (alongside
canonical `SimpleGraph.IsTough`), `stripEmptyEdges` invariance, complete hypergraphs
(`IsCompleteHypergraph`, Berge-$K_n$), simple vs. multigraph Berge-$k$-factors
(plus `counterexample_simple_berge_converse` at `arxiv.tex:155-159, 187-188`), bipartite
`({0,2}, k)`-factors, `yToughness`, strong deletion, hypergraph ↔ Levi incidence graph bridges, and
the no-`Y`-cutset base case.
-/

public section

namespace Papers.arxiv_2304_14172

open Hypergraph SimpleGraph

section ToughnessAndDeletion

variable {V : Type*}

/-- Vertex deletion `H - S` in a hypergraph, defined via canonical
`Hypergraph.deleteVertices`. -/
abbrev hypergraphDelete (H : Hypergraph V) (S : Set V) : Hypergraph V :=
  H.deleteVertices S

/-- Definitional unfolding of `hypergraphDelete`. -/
theorem hypergraphDelete_def (H : Hypergraph V) (S : Set V) :
    hypergraphDelete H S = H.induce Sᶜ := H.deleteVertices_def S

/-- The vertex set of `hypergraphDelete H S` is `V(H) \ S`. -/
theorem hypergraphDelete_vertexSet (H : Hypergraph V) (S : Set V) :
    V(hypergraphDelete H S) = V(H) \ S := H.deleteVertices_vertexSet S

/-- The edge set of `hypergraphDelete H S` consists of edges of `H` disjoint from `S`. -/
@[simp]
theorem hypergraphDelete_edgeSet (H : Hypergraph V) (S : Set V) :
    E(hypergraphDelete H S) = {e ∈ E(H) | Disjoint e S} := H.deleteVertices_edgeSet S

/-- Deleting vertices preserves the property of having nonempty hyperedges. -/
theorem HasNonemptyEdges.hypergraphDelete {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    (S : Set V) : (hypergraphDelete H S).HasNonemptyEdges :=
  Hypergraph.HasNonemptyEdges.deleteVertices hH S

/-- Deleting the empty set of vertices leaves `H` unchanged. -/
theorem hypergraphDelete_empty (H : Hypergraph V) :
    hypergraphDelete H ∅ = H := H.deleteVertices_empty

/-- A hypergraph `H` has *no cutset* if `c(H - S) < 2` for every `S ⊆ V(H)`. -/
def HasNoHypergraphCutset (H : Hypergraph V) : Prop :=
  ∀ S ⊆ V(H), (hypergraphDelete H S).componentCount < 2

/-- Definitional unfolding of `HasNoHypergraphCutset`. -/
theorem hasNoHypergraphCutset_def (H : Hypergraph V) :
    HasNoHypergraphCutset H = (∀ S ⊆ V(H), (hypergraphDelete H S).componentCount < 2) := (rfl)

/-- Characterization of `HasNoHypergraphCutset`. -/
@[simp, grind =]
theorem hasNoHypergraphCutset_iff {H : Hypergraph V} :
    HasNoHypergraphCutset H ↔ ∀ S ⊆ V(H), (hypergraphDelete H S).componentCount < 2 := Iff.rfl

/-- A hypergraph `H` is `t`-tough if `|S| ≥ t * c(H - S)` for every `S ⊆ V(H)` with
`c(H - S) ≥ 2`. -/
def IsHypergraphTough (H : Hypergraph V) (t : ℝ) : Prop :=
  ∀ S ⊆ V(H), 2 ≤ (hypergraphDelete H S).componentCount →
    t * ((hypergraphDelete H S).componentCount : ℝ) ≤ (S.ncard : ℝ)

/-- Definitional unfolding of `IsHypergraphTough`. -/
theorem isHypergraphTough_def (H : Hypergraph V) (t : ℝ) :
    IsHypergraphTough H t = (∀ S ⊆ V(H), 2 ≤ (hypergraphDelete H S).componentCount →
      t * ((hypergraphDelete H S).componentCount : ℝ) ≤ (S.ncard : ℝ)) := (rfl)

/-- Characterization of `IsHypergraphTough`. -/
@[simp, grind =]
theorem isHypergraphTough_iff {H : Hypergraph V} {t : ℝ} :
    IsHypergraphTough H t ↔ ∀ S ⊆ V(H), 2 ≤ (hypergraphDelete H S).componentCount →
      t * ((hypergraphDelete H S).componentCount : ℝ) ≤ (S.ncard : ℝ) := Iff.rfl

/-- Removing any empty hyperedge `∅` from `E(H)` while keeping the vertex set `V(H)` fixed. -/
@[expose] def stripEmptyEdges (H : Hypergraph V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e ∈ E(H) | e.Nonempty}
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.1

/-- The vertex set of `stripEmptyEdges H` equals `V(H)`. -/
@[simp] theorem stripEmptyEdges_vertexSet (H : Hypergraph V) : V(stripEmptyEdges H) = V(H) := (rfl)

/-- The edge set of `stripEmptyEdges H` equals `{e ∈ E(H) | e.Nonempty}`. -/
@[simp] theorem stripEmptyEdges_edgeSet (H : Hypergraph V) :
    E(stripEmptyEdges H) = {e ∈ E(H) | e.Nonempty} := (rfl)

/-- `stripEmptyEdges H` always has nonempty hyperedges. -/
theorem stripEmptyEdges_hasNonemptyEdges (H : Hypergraph V) :
    (stripEmptyEdges H).HasNonemptyEdges := fun _ he ↦ he.2

/-- Stripping empty hyperedges commutes with vertex deletion. -/
theorem hypergraphDelete_stripEmptyEdges (H : Hypergraph V) (S : Set V) :
    hypergraphDelete (stripEmptyEdges H) S = stripEmptyEdges (hypergraphDelete H S) := by
  ext <;> simp only [hypergraphDelete_vertexSet, stripEmptyEdges_vertexSet,
    hypergraphDelete_edgeSet, stripEmptyEdges_edgeSet, Set.mem_ofPred_eq]; tauto

private lemma adj_stripEmptyEdges_iff (H : Hypergraph V) (u v : V) :
    (stripEmptyEdges H).Adj u v ↔ H.Adj u v :=
  ⟨fun ⟨e, he, hu, hv⟩ ↦ ⟨e, he.1, hu, hv⟩, fun ⟨e, he, hu, hv⟩ ↦ ⟨e, ⟨he, ⟨u, hu⟩⟩, hu, hv⟩⟩

/-- Vertex reachability is invariant under `stripEmptyEdges`. -/
theorem vertReachable_stripEmptyEdges_iff (H : Hypergraph V) (u v : V) :
    (stripEmptyEdges H).VertReachable u v ↔ H.VertReachable u v := by
  have hadj : (stripEmptyEdges H).Adj = H.Adj :=
    funext fun u ↦ funext fun v ↦ propext (adj_stripEmptyEdges_iff H u v)
  simp only [Hypergraph.vertReachable_def, stripEmptyEdges_vertexSet, hadj]

/-- The component count is invariant under `stripEmptyEdges`. -/
theorem componentCount_stripEmptyEdges (H : Hypergraph V) :
    (stripEmptyEdges H).componentCount = H.componentCount := by
  have hc : (stripEmptyEdges H).components = H.components := by
    ext C
    simp only [Hypergraph.mem_components_iff, stripEmptyEdges_vertexSet]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have heq : (stripEmptyEdges H).componentOf u = H.componentOf u := by
      ext v; simp only [Hypergraph.mem_componentOf_iff, vertReachable_stripEmptyEdges_iff]
    rw [heq]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hc]

/-- Connectedness is invariant under `stripEmptyEdges`. -/
theorem isConnected_stripEmptyEdges_iff (H : Hypergraph V) :
    (stripEmptyEdges H).IsConnected ↔ H.IsConnected := by
  simp only [Hypergraph.isConnected_def, stripEmptyEdges_vertexSet,
    vertReachable_stripEmptyEdges_iff]

/-- Having no hypergraph cutset is invariant under `stripEmptyEdges`. -/
theorem hasNoHypergraphCutset_stripEmptyEdges_iff (H : Hypergraph V) :
    HasNoHypergraphCutset (stripEmptyEdges H) ↔ HasNoHypergraphCutset H := by
  simp only [hasNoHypergraphCutset_iff, stripEmptyEdges_vertexSet,
    hypergraphDelete_stripEmptyEdges, componentCount_stripEmptyEdges]

/-- `t`-toughness is invariant under `stripEmptyEdges`. -/
theorem isHypergraphTough_stripEmptyEdges_iff (H : Hypergraph V) (t : ℝ) :
    IsHypergraphTough (stripEmptyEdges H) t ↔ IsHypergraphTough H t := by
  simp only [isHypergraphTough_iff, stripEmptyEdges_vertexSet,
    hypergraphDelete_stripEmptyEdges, componentCount_stripEmptyEdges]

end ToughnessAndDeletion

section KFactorTop

private lemma exists_isKFactor_top_of_even_card {W : Type*} [Fintype W] {k : ℕ}
    (hkn : k + 1 ≤ Fintype.card W) (heven : Even (Fintype.card W)) :
    ∃ H : SimpleGraph W, (⊤ : SimpleGraph W).IsKFactor H k := by
  classical
  obtain ⟨F, hF⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  have hle : k ≤ Fintype.card W - 1 := by omega
  let H : SimpleGraph W := ⨆ i : Fin k, F (Fin.castLE hle i)
  refine ⟨H, SimpleGraph.isKFactor_top_iff.mpr fun v ↦ ?_⟩
  let S : Fin k → Finset W := fun i ↦ ((Set.toFinite _ :
    ((F (Fin.castLE hle i)).neighborSet v).Finite)).toFinset
  have hset : H.neighborSet v = ((Finset.univ.biUnion S : Finset W) : Set W) := by
    ext w
    simp [H, S, SimpleGraph.mem_neighborSet]
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [S, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hwi hwj
    have hij' : Fin.castLE hle i ≠ Fin.castLE hle j := fun heq ↦
      hij (Fin.ext (by simpa using congrArg Fin.val heq))
    exact (hF.pairwise_disjoint hij').le_bot ⟨hwi, hwj⟩
  have h1 : ∀ i : Fin k, (S i).card = 1 := fun i ↦ by
    have h := (hF.isKFactor (Fin.castLE hle i)).encard_neighborSet v
    rw [← (Set.toFinite _ : ((F (Fin.castLE hle i)).neighborSet v).Finite).cast_ncard_eq,
      Set.ncard_eq_toFinset_card] at h
    exact Nat.cast_injective h
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private lemma exists_isKFactor_top_of_odd_card {W : Type*} [Fintype W] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card W) (hodd : Odd (Fintype.card W))
    (hevenk : Even k) :
    ∃ H : SimpleGraph W, (⊤ : SimpleGraph W).IsKFactor H k := by
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨r, hr⟩ := hevenk
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ m := by omega
  let C : SimpleGraph (ZMod (2 * m + 1)) :=
    { Adj := fun x y ↦
        ∃ j : Fin r,
          y - x = ((j.1 + 1 : ℕ) : ZMod (2 * m + 1)) ∨
          x - y = ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))
      symm := ⟨fun x y ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
      loopless := ⟨fun x ⟨j, hj⟩ ↦ by
        rcases hj with h0 | h0 <;> rw [sub_self] at h0
        · have hv := congrArg ZMod.val h0.symm
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
        · have hv := congrArg ZMod.val h0.symm
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega⟩ }
  have hCdeg : ∀ x : ZMod (2 * m + 1), (C.neighborSet x).encard = k := by
    intro x
    let f₁ : Fin r → ZMod (2 * m + 1) := fun j ↦ x + ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))
    let f₂ : Fin r → ZMod (2 * m + 1) := fun j ↦ x - ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))
    have hf₁_inj : Function.Injective f₁ := fun i j hij ↦ by
      have hv := congrArg ZMod.val (add_left_cancel hij)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
    have hf₂_inj : Function.Injective f₂ := fun i j hij ↦ by
      have hv := congrArg ZMod.val (sub_right_injective hij)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
    have hdisj : Disjoint (Set.range f₁) (Set.range f₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have h0 : (((i.1 + 1) + (j.1 + 1) : ℕ) : ZMod (2 * m + 1)) = 0 := by
        push_cast
        calc (i.1 : ZMod (2 * m + 1)) + 1 + ((j.1 : ZMod (2 * m + 1)) + 1)
            = f₁ i - f₂ j := by simp only [f₁, f₂]; push_cast; ring
          _ = 0 := by rw [hj, sub_self]
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hset : C.neighborSet x = Set.range f₁ ∪ Set.range f₂ := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, C, Set.mem_union, Set.mem_range, f₁, f₂]
      refine ⟨fun ⟨j, hj⟩ ↦ hj.elim (fun h ↦ Or.inl ⟨j, by rw [← h]; ring⟩)
          (fun h ↦ Or.inr ⟨j, by rw [← h]; ring⟩), ?_⟩
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨j, Or.inl (by ring)⟩
        · exact ⟨j, Or.inr (by ring)⟩
    rw [hset, Set.encard_union_eq hdisj, ← Set.image_univ, hf₁_inj.encard_image,
      ← Set.image_univ, hf₂_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fin, ← Nat.cast_add, show r + r = k by omega]
  have hcardeq : Fintype.card (ZMod (2 * m + 1)) = Fintype.card W := by rw [ZMod.card, hm]
  let e : ZMod (2 * m + 1) ≃ W := Fintype.equivOfCardEq hcardeq
  refine ⟨C.map e.toEmbedding, SimpleGraph.isKFactor_top_iff.mpr fun w ↦ ?_⟩
  have hw : w = e.toEmbedding (e.symm w) := (e.apply_symm_apply w).symm
  conv_lhs => rw [hw]
  rw [C.neighborSet_map e.toEmbedding (e.symm w), e.toEmbedding.injective.encard_image, hCdeg]

/-- Every complete graph `⊤ : SimpleGraph W` on a finite vertex type `W` admits a `k`-factor
whenever `1 ≤ k`, `k + 1 ≤ |W|`, and `k * |W|` is even. -/
theorem exists_isKFactor_top_of_even_mul {W : Type*} [Fintype W] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card W) (heven : Even (k * Fintype.card W)) :
    ∃ H : SimpleGraph W, (⊤ : SimpleGraph W).IsKFactor H k := by
  by_cases hW : Even (Fintype.card W)
  · exact exists_isKFactor_top_of_even_card hkn hW
  · exact exists_isKFactor_top_of_odd_card hk hkn (Nat.not_even_iff_odd.mp hW)
      ((Nat.even_mul.mp heven).resolve_right hW)

end KFactorTop

section BergeKFactor

variable {V : Type*}

/-- Literal Gerbner–Palmer simple-graph Berge containment: a hypergraph `H` contains a Berge copy
of `F : SimpleGraph V(H)` if there is an injection `φ : F.edgeSet ↪ E(H)` with `e ⊆ φ e` for
every edge `e` of `F`. -/
def ContainsSimpleBerge (H : Hypergraph V) (F : SimpleGraph V(H)) : Prop :=
  ∃ φ : F.edgeSet ↪ E(H), ∀ e : F.edgeSet, ∀ v : V(H), v ∈ (e : Sym2 V(H)) → v.1 ∈ (φ e : Set V)

/-- Definitional unfolding of `ContainsSimpleBerge`. -/
theorem containsSimpleBerge_def (H : Hypergraph V) (F : SimpleGraph V(H)) :
    ContainsSimpleBerge H F = (∃ φ : F.edgeSet ↪ E(H),
      ∀ e : F.edgeSet, ∀ v : V(H), v ∈ (e : Sym2 V(H)) → v.1 ∈ (φ e : Set V)) := (rfl)

/-- Characterization of `ContainsSimpleBerge`. -/
@[simp, grind =] theorem containsSimpleBerge_iff {H : Hypergraph V} {F : SimpleGraph V(H)} :
    ContainsSimpleBerge H F ↔ ∃ φ : F.edgeSet ↪ E(H),
      ∀ e : F.edgeSet, ∀ v : V(H), v ∈ (e : Sym2 V(H)) → v.1 ∈ (φ e : Set V) := Iff.rfl

/-- A hypergraph `H` is *complete* (`arXiv:2304.14172v3`, `arxiv.tex:160`) if it contains a Berge
copy of the complete simple graph `(⊤ : SimpleGraph V(H))` on `V(H)`. -/
def IsCompleteHypergraph (H : Hypergraph V) : Prop :=
  ContainsSimpleBerge H (⊤ : SimpleGraph V(H))

/-- Definitional unfolding of `IsCompleteHypergraph`. -/
theorem isCompleteHypergraph_def (H : Hypergraph V) :
    IsCompleteHypergraph H = ContainsSimpleBerge H (⊤ : SimpleGraph V(H)) := (rfl)

/-- Characterization of `IsCompleteHypergraph`. -/
@[simp, grind =] theorem isCompleteHypergraph_iff {H : Hypergraph V} :
    IsCompleteHypergraph H ↔ ContainsSimpleBerge H (⊤ : SimpleGraph V(H)) := Iff.rfl

/-- Stripping empty hyperedges preserves simple-graph Berge containment. -/
theorem containsSimpleBerge_stripEmptyEdges_iff (H : Hypergraph V) (F : SimpleGraph V(H)) :
    ContainsSimpleBerge (stripEmptyEdges H) F ↔ ContainsSimpleBerge H F := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨fun e ↦ ⟨(φ e).1, (φ e).2.1⟩,
      fun e₁ e₂ h ↦ φ.injective (Subtype.ext (congrArg (Subtype.val : E(H) → Set V) h))⟩,
      fun e v hv ↦ hφ e v hv⟩
  · rintro ⟨φ, hφ⟩
    have hne : ∀ e : F.edgeSet, (φ e : Set V).Nonempty := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v => exact ⟨u.1, hφ ⟨s(u, v), he⟩ u (by simp)⟩
    refine ⟨⟨fun e ↦ ⟨(φ e).1, ⟨(φ e).2, hne e⟩⟩,
      fun e₁ e₂ h ↦ φ.injective (Subtype.ext
        (congrArg (Subtype.val : E(stripEmptyEdges H) → Set V) h))⟩,
      fun e v hv ↦ hφ e v hv⟩

/-- Completeness (`IsCompleteHypergraph`) is invariant under `stripEmptyEdges`. -/
theorem isCompleteHypergraph_stripEmptyEdges_iff (H : Hypergraph V) :
    IsCompleteHypergraph (stripEmptyEdges H) ↔ IsCompleteHypergraph H :=
  containsSimpleBerge_stripEmptyEdges_iff H ⊤

/-- Toughness `τ(H) ∈ EReal` (`arxiv.tex:175-176`): `⊤` if complete, else `sSup` of `t`. -/
noncomputable def hypergraphToughness (H : Hypergraph V) : EReal := by
  classical exact
    if IsCompleteHypergraph H then ⊤
    else sSup (Real.toEReal '' {t : ℝ | IsHypergraphTough H t})

/-- Every Berge-complete hypergraph has `hypergraphToughness H = ⊤` (`arxiv.tex:175-176`). -/
theorem hypergraphToughness_eq_top_of_isComplete {H : Hypergraph V}
    (hc : IsCompleteHypergraph H) : hypergraphToughness H = ⊤ := by
  dsimp only [hypergraphToughness]; split_ifs; rfl

/-- `(t : EReal) ≤ hypergraphToughness H` iff `H` is Berge-complete or `t`-tough. -/
@[simp] theorem coe_le_hypergraphToughness_iff {H : Hypergraph V} {t : ℝ} :
    ((t : ℝ) : EReal) ≤ hypergraphToughness H ↔ IsCompleteHypergraph H ∨ IsHypergraphTough H t := by
  dsimp only [hypergraphToughness]; split_ifs with hc
  · exact iff_of_true le_top (Or.inl hc)
  · simp only [hc, false_or]; refine ⟨fun h S hSV hcomp ↦ ?_, fun h ↦ le_sSup ⟨t, h, rfl⟩⟩
    have hc_pos : (0 : ℝ) < (hypergraphDelete H S).componentCount := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hc_pos).mp (EReal.coe_le_coe_iff.mp (h.trans (sSup_le fun _ ⟨r, hr, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hc_pos).mpr (hr S hSV hcomp)))))

/-- Stripping empty hyperedges preserves `hypergraphToughness`. -/
@[simp] theorem hypergraphToughness_stripEmptyEdges (H : Hypergraph V) :
    hypergraphToughness (stripEmptyEdges H) = hypergraphToughness H := by
  dsimp only [hypergraphToughness]; split_ifs
  · rfl
  · rename_i h₁ h₂; exact absurd ((isCompleteHypergraph_stripEmptyEdges_iff H).mp h₁) h₂
  · rename_i h₁ h₂; exact absurd ((isCompleteHypergraph_stripEmptyEdges_iff H).mpr h₂) h₁
  · simp only [isHypergraphTough_stripEmptyEdges_iff]

/-- A hypergraph `H` has a *simple Berge-`k`-factor* if it contains a Berge copy of a `k`-regular
simple graph on `V(H)`. -/
def HasSimpleBergeKFactor (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V(H), (∀ v : V(H), (F.neighborSet v).encard = k) ∧ ContainsSimpleBerge H F

/-- Definitional unfolding of `HasSimpleBergeKFactor`. -/
theorem hasSimpleBergeKFactor_def (H : Hypergraph V) (k : ℕ) :
    HasSimpleBergeKFactor H k = (∃ F : SimpleGraph V(H),
      (∀ v : V(H), (F.neighborSet v).encard = k) ∧ ContainsSimpleBerge H F) := (rfl)

/-- Characterization of `HasSimpleBergeKFactor`. -/
@[simp, grind =] theorem hasSimpleBergeKFactor_iff {H : Hypergraph V} {k : ℕ} :
    HasSimpleBergeKFactor H k ↔ ∃ F : SimpleGraph V(H),
      (∀ v : V(H), (F.neighborSet v).encard = k) ∧ ContainsSimpleBerge H F := Iff.rfl

/-- Multigraph Berge containment matching the bipartite `({0,2}, k)`-factor equivalence: a loopless
spanning multigraph `F : Graph V(H) E(H)` whose edge `e : E(H)` links two vertices inside `e`
(allowing parallel edges across distinct hyperedges and supporting hypergraphs with loops or
multiple edges per `arxiv.tex:136-137, 149`). -/
def ContainsBergeGraph (H : Hypergraph V) (F : Graph V(H) E(H)) : Prop :=
  F.Loopless ∧ F.vertexSet = Set.univ ∧ ∀ e u v, F.IsLink e u v → u.1 ∈ e.1 ∧ v.1 ∈ e.1

/-- Definitional unfolding of `ContainsBergeGraph`. -/
theorem containsBergeGraph_def (H : Hypergraph V) (F : Graph V(H) E(H)) :
    ContainsBergeGraph H F = (F.Loopless ∧ F.vertexSet = Set.univ ∧
      ∀ e u v, F.IsLink e u v → u.1 ∈ e.1 ∧ v.1 ∈ e.1) := (rfl)

/-- Characterization of `ContainsBergeGraph`. -/
@[simp, grind =] theorem containsBergeGraph_iff {H : Hypergraph V} {F : Graph V(H) E(H)} :
    ContainsBergeGraph H F ↔ F.Loopless ∧ F.vertexSet = Set.univ ∧
      ∀ e u v, F.IsLink e u v → u.1 ∈ e.1 ∧ v.1 ∈ e.1 := Iff.rfl

/-- A hypergraph `H` has a *(multigraph) Berge-`k`-factor* if there exists a loopless spanning
`Graph V(H) E(H)` of uniform incidence degree `k` (`(F.incidenceSet v).encard = k`, which equals
the multigraph degree since `F` is loopless) whose links lie inside their indexing hyperedges. -/
def HasBergeKFactor (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ F : Graph V(H) E(H), ContainsBergeGraph H F ∧ ∀ v : V(H), (F.incidenceSet v).encard = k

/-- Definitional unfolding of `HasBergeKFactor`. -/
theorem hasBergeKFactor_def (H : Hypergraph V) (k : ℕ) :
    HasBergeKFactor H k =
      (∃ F : Graph V(H) E(H), ContainsBergeGraph H F ∧
        ∀ v : V(H), (F.incidenceSet v).encard = k) := (rfl)

/-- Characterization of `HasBergeKFactor`. -/
@[simp, grind =]
theorem hasBergeKFactor_iff {H : Hypergraph V} {k : ℕ} :
    HasBergeKFactor H k ↔
      ∃ F : Graph V(H) E(H), ContainsBergeGraph H F ∧
        ∀ v : V(H), (F.incidenceSet v).encard = k := Iff.rfl

/-- Empty hyperedges cannot support any link in a Berge multigraph, so stripping them preserves
`HasBergeKFactor`. -/
theorem hasBergeKFactor_stripEmptyEdges_iff (H : Hypergraph V) (k : ℕ) :
    HasBergeKFactor (stripEmptyEdges H) k ↔ HasBergeKFactor H k := by
  let hmem : ∀ e : E(stripEmptyEdges H), e.1 ∈ E(H) ∧ e.1.Nonempty := fun e ↦
    (congrArg (e.1 ∈ ·) (stripEmptyEdges_edgeSet H)).mp e.2
  let mkEdge : ∀ e : E(H), e.1.Nonempty → E(stripEmptyEdges H) := fun e hne ↦
    ⟨e.1, (congrArg (e.1 ∈ ·) (stripEmptyEdges_edgeSet H)).mpr ⟨e.2, hne⟩⟩
  constructor
  · rintro ⟨F, ⟨hloop, _, hlink⟩, hdeg⟩
    let F' : Graph V(H) E(H) :=
      { vertexSet := Set.univ
        IsLink := fun e u v ↦ ∃ he : e.1.Nonempty, F.IsLink (mkEdge e he) u v
        isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he, h.symm⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.left_eq_or_eq h₂
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    have hloop' : F'.Loopless := ⟨fun _ x ⟨_, h⟩ ↦ hloop.not_isLoopAt _ x h⟩
    refine ⟨F', ⟨hloop', rfl, fun _ u v ⟨_, h⟩ ↦ hlink _ u v h⟩, fun v ↦ ?_⟩
    let v' : V(stripEmptyEdges H) := ⟨v.1, v.2⟩
    rw [← hdeg v']
    refine Set.encard_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨mkEdge e (by obtain ⟨w, hne, _⟩ := he; exact hne),
          by obtain ⟨w, _, hw⟩ := he; exact ⟨w, hw⟩⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e.1, (hmem e).1⟩,
          by obtain ⟨w, hw⟩ := he; exact ⟨w, (hmem e).2, hw⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · rintro ⟨F, ⟨hloop, _, hlink⟩, hdeg⟩
    let F' : Graph V(stripEmptyEdges H) E(stripEmptyEdges H) :=
      { vertexSet := Set.univ
        IsLink := fun e u v ↦ F.IsLink ⟨e.1, (hmem e).1⟩ u v
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ h₁.left_eq_or_eq h₂
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    have hloop' : F'.Loopless := ⟨fun _ x h ↦ hloop.not_isLoopAt _ x h⟩
    refine ⟨F', ⟨hloop', rfl, fun _ u v h ↦ hlink _ u v h⟩, fun v ↦ ?_⟩
    let v' : V(H) := ⟨v.1, v.2⟩
    rw [← hdeg v']
    refine Set.encard_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨⟨e.1, (hmem e).1⟩, by obtain ⟨w, hw⟩ := he; exact ⟨w, hw⟩⟩
        invFun := fun ⟨e, he⟩ ↦
          ⟨mkEdge e (by obtain ⟨w, hw⟩ := he; exact ⟨v'.1, (hlink e v' w hw).1⟩),
            by obtain ⟨w, hw⟩ := he; exact ⟨w, hw⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Every simple Berge-`k`-factor induces a multigraph Berge-`k`-factor. -/
theorem HasSimpleBergeKFactor.toHasBergeKFactor {H : Hypergraph V} {k : ℕ}
    (h : HasSimpleBergeKFactor H k) : HasBergeKFactor H k := by
  classical
  obtain ⟨F, hdeg, φ, hφ⟩ := h
  let G : Graph V(H) E(H) :=
    { vertexSet := Set.univ
      IsLink := fun e u v ↦ ∃ f : F.edgeSet, φ f = e ∧ (f : Sym2 V(H)) = s(u, v)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨f, hf, hs⟩ ↦ ⟨f, hf, hs.trans Sym2.eq_swap⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ x y z w ⟨f₁, hf₁, hs₁⟩ ⟨f₂, hf₂, hs₂⟩ ↦ by
        have hfeq : f₁ = f₂ := φ.injective (hf₁.trans hf₂.symm)
        subst hfeq
        rcases Sym2.eq_iff.mp (hs₁.symm.trans hs₂) with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hloop : G.Loopless := ⟨fun _ x ⟨f, _, hs⟩ ↦
    F.loopless.irrefl x (by have hf := f.2; rwa [hs] at hf)⟩
  refine ⟨G, ⟨hloop, rfl, fun e u v ⟨f, hf, hs⟩ ↦ ?_⟩, fun v ↦ ?_⟩
  · have hu : u ∈ (f : Sym2 V(H)) := by rw [hs]; simp
    have hv : v ∈ (f : Sym2 V(H)) := by rw [hs]; simp
    rw [← hf]; exact ⟨hφ f u hu, hφ f v hv⟩
  · rw [← hdeg v]; symm
    refine Set.encard_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨φ ⟨s(v, w), hw⟩, w, ⟨s(v, w), hw⟩, rfl, rfl⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨Classical.choose (he : ∃ w, G.IsLink e v w), by
          obtain ⟨f, _, hs⟩ := Classical.choose_spec (he : ∃ w, G.IsLink e v w)
          have hf := f.2; rwa [hs] at hf⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          dsimp only
          set h : G.Inc (φ ⟨s(v, w), hw⟩) v := ⟨w, ⟨s(v, w), hw⟩, rfl, rfl⟩
          obtain ⟨f, hf, hs⟩ := Classical.choose_spec h
          rw [φ.injective hf] at hs
          rcases Sym2.eq_iff.mp hs.symm with ⟨_, hww⟩ | ⟨hvw, _⟩
          · exact hww
          · exact absurd hvw (F.ne_of_adj hw))
        right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          dsimp only
          obtain ⟨f, hf, hs⟩ := Classical.choose_spec (he : ∃ w, G.IsLink e v w)
          have heq : (⟨s(v, Classical.choose (he : ∃ w, G.IsLink e v w)), by
              have hf' := f.2; rw [hs] at hf'; exact hf'⟩ : F.edgeSet) = f :=
            Subtype.ext hs.symm
          rw [heq, hf]) }

private lemma containsSimpleBerge_of_simple_bergeGraph {H : Hypergraph V} {F : Graph V(H) E(H)}
    (hF : ContainsBergeGraph H F) (hsimp : F.Simple) :
    let G : SimpleGraph V(H) :=
      { Adj := fun u v ↦ F.Adj u v
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x ⟨ed, hed⟩ ↦ hF.1.not_isLoopAt ed x hed⟩ }
    ContainsSimpleBerge H G ∧
      ∀ v : V(H), (G.neighborSet v).encard = (F.incidenceSet v).encard := by
  classical
  intro G
  have hlink_ex : ∀ e : G.edgeSet, ∃ ed : E(H), ∀ x y : V(H), (e : Sym2 V(H)) = s(x, y) →
      F.IsLink ed x y := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨ed, hed⟩ := (he : F.Adj u v)
    refine ⟨ed, fun x y hxy ↦ ?_⟩
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hed
    · exact hed.symm
  let φfun : G.edgeSet → E(H) := fun e ↦ Classical.choose (hlink_ex e)
  have φ_spec : ∀ e : G.edgeSet, ∀ x y : V(H), (e : Sym2 V(H)) = s(x, y) →
      F.IsLink (φfun e) x y := fun e ↦ Classical.choose_spec (hlink_ex e)
  have hφ_inj : Function.Injective φfun := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hpeq
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have h₁ := φ_spec ⟨s(x₁, y₁), he₁⟩ x₁ y₁ rfl
    have h₂ := φ_spec ⟨s(x₂, y₂), he₂⟩ x₂ y₂ rfl
    rw [hpeq] at h₁
    exact Subtype.ext ((h₁.isLink_iff_sym2_eq).mp h₂)
  refine ⟨⟨⟨φfun, hφ_inj⟩, fun ⟨e0, he0⟩ v hv ↦ ?_⟩, fun v ↦ ?_⟩
  · induction e0 using Sym2.ind with | _ x y =>
    have hmem := hF.2.2 (φfun ⟨s(x, y), he0⟩) x y (φ_spec ⟨s(x, y), he0⟩ x y rfl)
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hmem.1
    · exact hmem.2
  · refine Set.encard_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨Classical.choose (hw : F.Adj v w),
          ⟨w, Classical.choose_spec (hw : F.Adj v w)⟩⟩
        invFun := fun ⟨ed, hed⟩ ↦ ⟨Classical.choose (hed : ∃ u, F.IsLink ed v u),
          ⟨ed, Classical.choose_spec (hed : ∃ u, F.IsLink ed v u)⟩⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          dsimp only
          have h1 := Classical.choose_spec (hw : F.Adj v w)
          set ed := Classical.choose (hw : F.Adj v w)
          have h2 := Classical.choose_spec (⟨w, h1⟩ : ∃ u, F.IsLink ed v u)
          exact (h1.right_unique h2).symm)
        right_inv := fun ⟨ed, hed⟩ ↦ Subtype.ext (by
          dsimp only
          have hed' := Classical.choose_spec (hed : ∃ u, F.IsLink ed v u)
          have hadj : F.Adj v (Classical.choose (hed : ∃ u, F.IsLink ed v u)) := ⟨ed, hed'⟩
          exact hsimp.eq_of_isLink (Classical.choose_spec hadj) hed') }

/-- For `k = 1`, a hypergraph has a simple Berge-`1`-factor if and only if it has a multigraph
Berge-`1`-factor. -/
theorem hasSimpleBergeKFactor_one_iff_hasBergeKFactor_one (H : Hypergraph V) :
    HasSimpleBergeKFactor H 1 ↔ HasBergeKFactor H 1 := by
  refine ⟨HasSimpleBergeKFactor.toHasBergeKFactor, ?_⟩
  rintro ⟨F, hF, hdeg⟩
  have _ : F.Loopless := hF.1
  have hsimp : F.Simple := ⟨fun e f x y he hf ↦ by
    have h1 := hdeg x; rw [Nat.cast_one, Set.encard_eq_one] at h1; obtain ⟨g, hg⟩ := h1
    have heg : e = g := Set.mem_singleton_iff.mp (by rw [← hg]; exact ⟨y, he⟩)
    exact heg.trans (Set.mem_singleton_iff.mp (by rw [← hg]; exact ⟨y, hf⟩)).symm⟩
  obtain ⟨hcb, hGdeg⟩ := containsSimpleBerge_of_simple_bergeGraph hF hsimp
  exact ⟨_, fun v ↦ (hGdeg v).trans (hdeg v), hcb⟩

/-- For any linear hypergraph `H`, simple and multigraph Berge-`k`-factors coincide for all `k`. -/
theorem hasSimpleBergeKFactor_iff_hasBergeKFactor_of_isLinear {H : Hypergraph V}
    (hlin : H.IsLinear) (k : ℕ) :
    HasSimpleBergeKFactor H k ↔ HasBergeKFactor H k := by
  refine ⟨HasSimpleBergeKFactor.toHasBergeKFactor, ?_⟩
  rintro ⟨F, hF, hdeg⟩
  have _ : F.Loopless := hF.1
  have hsimp : F.Simple := ⟨fun e₁ e₂ x y he₁ he₂ ↦ by
    by_contra hne
    have hsub := hlin.inter_subsingleton e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h))
    have hmem₁ := hF.2.2 e₁ x y he₁
    have hmem₂ := hF.2.2 e₂ x y he₂
    have hxy : x = y := Subtype.ext (hsub ⟨hmem₁.1, hmem₂.1⟩ ⟨hmem₁.2, hmem₂.2⟩)
    exact hF.1.not_isLoopAt e₁ x (hxy ▸ he₁)⟩
  obtain ⟨hcb, hGdeg⟩ := containsSimpleBerge_of_simple_bergeGraph hF hsimp
  exact ⟨_, fun v ↦ (hGdeg v).trans (hdeg v), hcb⟩

/-- If every pair of distinct vertices of a finite-vertex hypergraph `H` forms a `2`-element
hyperedge in `E(H)`, and `k ≥ 1`, `k + 1 ≤ |V(H)|`, `Even (k * |V(H)|)`, then `H` has a simple
Berge-`k`-factor. -/
theorem hasSimpleBergeKFactor_of_twoEdges {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ V(H).ncard) (heven : Even (k * V(H).ncard))
    (h2 : ∀ u v : V(H), u ≠ v → ({u.1, v.1} : Set V) ∈ E(H)) :
    HasSimpleBergeKFactor H k := by
  have _ : Finite V(H) := hV.to_subtype; let _ : Fintype V(H) := Fintype.ofFinite V(H)
  have hcard : Fintype.card V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨F, hFk⟩ := exists_isKFactor_top_of_even_mul hk (hcard ▸ hkn) (hcard ▸ heven)
  have hFdeg : ∀ v : V(H), (F.neighborSet v).encard = k := SimpleGraph.isKFactor_top_iff.mp hFk
  let pairSet : Sym2 V(H) → Set V :=
    Sym2.lift ⟨fun u v ↦ ({u.1, v.1} : Set V), fun _ _ ↦ Set.pair_comm _ _⟩
  have hmem : ∀ e : F.edgeSet, pairSet e.1 ∈ E(H) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v => exact h2 u v (F.ne_of_adj he)
  have hinj : Function.Injective (fun e : F.edgeSet ↦ (⟨pairSet e.1, hmem e⟩ : E(H))) := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    have hset : pairSet e₁ = pairSet e₂ := congrArg Subtype.val heq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    change ({u₁.1, v₁.1} : Set V) = {u₂.1, v₂.1} at hset
    have hu₁ : u₁.1 ∈ ({u₂.1, v₂.1} : Set V) := by rw [← hset]; simp
    have hv₁ : v₁.1 ∈ ({u₂.1, v₂.1} : Set V) := by rw [← hset]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.val_inj] at hu₁ hv₁
    apply Subtype.ext; rw [Sym2.eq_iff]; rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
      first | exact absurd rfl (F.ne_of_adj he₁) | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  refine ⟨F, hFdeg, ⟨⟨fun e ↦ ⟨pairSet e.1, hmem e⟩, hinj⟩, fun ⟨e, _⟩ w hw ↦ ?_⟩⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [pairSet]

/-- Explicit `Fin 5` counterexample (`arxiv.tex:155-159, 187-188` of `arXiv:2304.14172v3`)
showing that the converse correspondence with `({0,2}, k)`-factors of `I(H)` fails for
`SimpleGraph` Berge-`2`-factors (`HasSimpleBergeKFactor`) while holding for multigraph
Berge-`2`-factors (`HasBergeKFactor`). -/
theorem counterexample_simple_berge_converse :
    ∃ H₀ : Hypergraph (Fin 5),
      V(H₀) = Set.univ ∧
      E(H₀) = {{0, 1}, {0, 1, 2}, {2, 3}, {3, 4}, {2, 4}} ∧
      HasBergeKFactor H₀ 2 ∧ ¬ HasSimpleBergeKFactor H₀ 2 := by
  let eFin : Fin 5 → Finset (Fin 5) := ![{0, 1}, {0, 1, 2}, {2, 3}, {3, 4}, {2, 4}]
  let tPair : Fin 5 → Sym2 (Fin 5) := ![s(0, 1), s(0, 1), s(2, 3), s(3, 4), s(2, 4)]
  let E₀ : Set (Set (Fin 5)) := {{0, 1}, {0, 1, 2}, {2, 3}, {3, 4}, {2, 4}}
  let H₀ : Hypergraph (Fin 5) :=
    { vertexSet := Set.univ, edgeSet := E₀,
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have heFin_mem : ∀ i : Fin 5, ((eFin i : Finset (Fin 5)) : Set (Fin 5)) ∈ E(H₀) := fun i ↦ by
    fin_cases i <;> simp [H₀, E₀, eFin]
  have heFin_inj : Function.Injective
      (fun i : Fin 5 ↦ ((eFin i : Finset (Fin 5)) : Set (Fin 5))) :=
    fun i j hij ↦ (by decide : ∀ a b : Fin 5, eFin a = eFin b → a = b) i j
      (Finset.coe_injective hij)
  have heFin_surj : ∀ e ∈ E(H₀), ∃ i : Fin 5, ((eFin i : Finset (Fin 5)) : Set (Fin 5)) = e := by
    rintro e (rfl | rfl | rfl | rfl | rfl) <;>
      [exact ⟨0, by simp [eFin]⟩; exact ⟨1, by simp [eFin]⟩; exact ⟨2, by simp [eFin]⟩;
        exact ⟨3, by simp [eFin]⟩; exact ⟨4, by simp [eFin]⟩]
  let eIdx : Fin 5 ≃ E(H₀) := Equiv.ofBijective (fun i ↦ ⟨(eFin i : Set (Fin 5)), heFin_mem i⟩)
    ⟨fun i j hij ↦ heFin_inj (congrArg Subtype.val hij),
      fun ⟨e, he⟩ ↦ let ⟨i, hi⟩ := heFin_surj e he; ⟨i, Subtype.ext hi⟩⟩
  have heIdx_val : ∀ i : Fin 5, (eIdx i : Set (Fin 5)) = (eFin i : Set (Fin 5)) := fun _ ↦ rfl
  have htPair_sub : ∀ i : Fin 5, ∃ a b : Fin 5, a ≠ b ∧ tPair i = s(a, b) ∧
      a ∈ (eIdx i : Set (Fin 5)) ∧ b ∈ (eIdx i : Set (Fin 5)) := fun i ↦ by
    fin_cases i
    · exact ⟨0, 1, by decide, rfl, by rw [heIdx_val]; simp [eFin], by rw [heIdx_val]; simp [eFin]⟩
    · exact ⟨0, 1, by decide, rfl, by rw [heIdx_val]; simp [eFin], by rw [heIdx_val]; simp [eFin]⟩
    · exact ⟨2, 3, by decide, rfl, by rw [heIdx_val]; simp [eFin], by rw [heIdx_val]; simp [eFin]⟩
    · exact ⟨3, 4, by decide, rfl, by rw [heIdx_val]; simp [eFin], by rw [heIdx_val]; simp [eFin]⟩
    · exact ⟨2, 4, by decide, rfl, by rw [heIdx_val]; simp [eFin], by rw [heIdx_val]; simp [eFin]⟩
  let F : Graph V(H₀) E(H₀) :=
    { vertexSet := Set.univ
      IsLink := fun e u v ↦ s(u.1, v.1) = tPair (eIdx.symm e)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases Sym2.eq_iff.mp (h₁.trans h₂.symm) with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact Or.inl (Subtype.ext hx)
        · exact Or.inr (Subtype.ext hx)
      edge_mem_iff_exists_isLink := fun e ↦ ⟨fun _ ↦ by
        obtain ⟨a, b, _, htp, _, _⟩ := htPair_sub (eIdx.symm e)
        exact ⟨⟨a, Set.mem_univ a⟩, ⟨b, Set.mem_univ b⟩, by simpa using htp.symm⟩,
        fun _ ↦ Set.mem_univ e⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hloop : F.Loopless := ⟨fun e x h ↦ by
    obtain ⟨a, b, hab, htp, _, _⟩ := htPair_sub (eIdx.symm e)
    rcases Sym2.eq_iff.mp (h.trans htp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩
  have hCB : ContainsBergeGraph H₀ F := ⟨hloop, rfl, fun e u v huv ↦ by
    obtain ⟨a, b, _, htp, ha, hb⟩ := htPair_sub (eIdx.symm e)
    have hsq : s(u.1, v.1) = s(a, b) := huv.trans htp
    have ha' : a ∈ e.1 := (congrArg Subtype.val (eIdx.apply_symm_apply e)) ▸ ha
    have hb' : b ∈ e.1 := (congrArg Subtype.val (eIdx.apply_symm_apply e)) ▸ hb
    rcases Sym2.eq_iff.mp hsq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha', hb'⟩
    · exact ⟨hb', ha'⟩⟩
  have hdegF : ∀ v : V(H₀), (F.incidenceSet v).encard = 2 := by
    intro v
    let Sv : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ ∃ w : Fin 5, s(v.1, w) = tPair i
    have hSv : F.incidenceSet v = eIdx '' (Sv : Set (Fin 5)) := by
      ext e
      simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_image, Finset.mem_coe, Sv,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨eIdx.symm e, ⟨w.1, hw⟩, eIdx.apply_symm_apply e⟩, ?_⟩
      rintro ⟨i, ⟨w, hw⟩, rfl⟩
      exact ⟨⟨w, Set.mem_univ w⟩, by simpa [F] using hw⟩
    have hcard2 : Sv.card = 2 :=
      (by decide : ∀ v₀ : Fin 5,
        (Finset.univ.filter fun i : Fin 5 ↦ ∃ w : Fin 5, s(v₀, w) = tPair i).card = 2) v.1
    rw [hSv, eIdx.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hcard2]; norm_cast
  refine ⟨H₀, rfl, rfl, ⟨F, hCB, hdegF⟩, ?_⟩
  rintro ⟨G, hGdeg, φ, hφ⟩
  let v₀ : V(H₀) := ⟨0, Set.mem_univ 0⟩
  let v₁ : V(H₀) := ⟨1, Set.mem_univ 1⟩
  let I₀ : Set (Sym2 V(H₀)) := G.incidenceSet v₀
  let I₁ : Set (Sym2 V(H₀)) := G.incidenceSet v₁
  have hI₀_nc : I₀.ncard = 2 := by
    have h := (Set.encard_congr (G.incidenceSetEquivNeighborSet v₀)).trans (hGdeg v₀)
    rw [← (Set.toFinite I₀).cast_ncard_eq] at h; exact Nat.cast_injective h
  have hI₁_nc : I₁.ncard = 2 := by
    have h := (Set.encard_congr (G.incidenceSetEquivNeighborSet v₁)).trans (hGdeg v₁)
    rw [← (Set.toFinite I₁).cast_ncard_eq] at h; exact Nat.cast_injective h
  have hinter_sub : I₀ ∩ I₁ ⊆ {s(v₀, v₁)} :=
    G.incidenceSet_inter_incidenceSet_subset
      (fun h ↦ (by decide : (0 : Fin 5) ≠ 1) (congrArg Subtype.val h))
  have hinter_nc : (I₀ ∩ I₁).ncard ≤ 1 :=
    (Set.ncard_le_ncard hinter_sub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have hunion_nc : 3 ≤ (I₀ ∪ I₁).ncard := by
    have hadd := Set.ncard_union_add_ncard_inter I₀ I₁ (Set.toFinite I₀) (Set.toFinite I₁)
    omega
  let S : Set G.edgeSet := {e : G.edgeSet | e.1 ∈ I₀ ∪ I₁}
  have hS_nc : S.ncard = (I₀ ∪ I₁).ncard := by
    have hsub : I₀ ∪ I₁ ⊆ G.edgeSet :=
      Set.union_subset (G.incidenceSet_subset v₀) (G.incidenceSet_subset v₁)
    have hcoe : Subtype.val '' S = I₀ ∪ I₁ := by
      ext e; simp only [Set.mem_image, S, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun hw ↦ ⟨e, hsub hw, hw, rfl⟩⟩
    rw [← hcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
  have himg_sub : φ '' S ⊆ ({eIdx 0, eIdx 1} : Set E(H₀)) := by
    rintro _ ⟨e, heS, rfl⟩
    have hv₀₁ : (0 : Fin 5) ∈ (φ e : Set (Fin 5)) ∨ (1 : Fin 5) ∈ (φ e : Set (Fin 5)) := by
      rcases heS with h0 | h1
      · exact Or.inl (hφ e v₀ h0.2)
      · exact Or.inr (hφ e v₁ h1.2)
    rcases (φ e).2 with h | h | h | h | h
    · exact Or.inl (Subtype.ext (by rw [heIdx_val, h]; simp [eFin]))
    · exact Or.inr (Subtype.ext (by rw [heIdx_val, h]; simp [eFin]))
    all_goals (rw [h] at hv₀₁; simp at hv₀₁)
  have hle2 : (φ '' S).ncard ≤ 2 :=
    (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans
      (Set.ncard_pair (fun h ↦ (by decide : (0 : Fin 5) ≠ 1) (eIdx.injective h))).le
  rw [Set.ncard_image_of_injective _ φ.injective, hS_nc] at hle2
  omega

end BergeKFactor

section BipartiteTwoKFactor

variable {V : Type*}

/-- A bipartite side `X` has *no isolated vertices* in `G` if every `x ∈ X` has a neighbor in
`G`. -/
def NoIsolatedX (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ x ∈ X, (G.neighborSet x).Nonempty

/-- Definitional unfolding of `NoIsolatedX`. -/
theorem noIsolatedX_def (G : SimpleGraph V) (X : Set V) :
    NoIsolatedX G X = (∀ x ∈ X, (G.neighborSet x).Nonempty) := (rfl)

/-- Characterization of `NoIsolatedX`. -/
@[simp, grind =]
theorem noIsolatedX_iff {G : SimpleGraph V} {X : Set V} :
    NoIsolatedX G X ↔ ∀ x ∈ X, (G.neighborSet x).Nonempty := Iff.rfl

/-- The vertex subset `S ∪ N_G(S)` deleted in the strong-deletion graph `G ⊖ S`. -/
def strongDeleteVerts (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ ⋃ v ∈ S, G.neighborSet v

/-- Definitional unfolding of `strongDeleteVerts`. -/
theorem strongDeleteVerts_def (G : SimpleGraph V) (S : Set V) :
    strongDeleteVerts G S = S ∪ ⋃ v ∈ S, G.neighborSet v := (rfl)

/-- Membership characterization of `strongDeleteVerts`. -/
@[simp, grind =]
theorem mem_strongDeleteVerts_iff {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ strongDeleteVerts G S ↔ w ∈ S ∨ ∃ v ∈ S, G.Adj v w := by
  simp [strongDeleteVerts_def, SimpleGraph.mem_neighborSet]

/-- The number of connected components of the strong-deletion graph `G ⊖ S`. -/
noncomputable def strongDeleteCompCount (G : SimpleGraph V) (S : Set V) : ℕ :=
  G.componentsCard (strongDeleteVerts G S)

/-- Definitional unfolding of `strongDeleteCompCount`. -/
theorem strongDeleteCompCount_def (G : SimpleGraph V) (S : Set V) :
    strongDeleteCompCount G S = G.componentsCard (strongDeleteVerts G S) := (rfl)

/-- A subset `S ⊆ Y` is a *`Y`-cutset* of `G` if `c(G ⊖ S) ≥ 2`. -/
def IsYCutset (G : SimpleGraph V) (Y S : Set V) : Prop :=
  S ⊆ Y ∧ 2 ≤ strongDeleteCompCount G S

/-- Definitional unfolding of `IsYCutset`. -/
theorem isYCutset_def (G : SimpleGraph V) (Y S : Set V) :
    IsYCutset G Y S = (S ⊆ Y ∧ 2 ≤ strongDeleteCompCount G S) := (rfl)

/-- Characterization of `IsYCutset`. -/
@[simp, grind =]
theorem isYCutset_iff {G : SimpleGraph V} {Y S : Set V} :
    IsYCutset G Y S ↔ S ⊆ Y ∧ 2 ≤ strongDeleteCompCount G S := Iff.rfl

/-- A bipartite graph `G` is *`t`-`Y`-tough* if `|S| ≥ t * c(G ⊖ S)` for every `Y`-cutset `S`. -/
def IsYTough (G : SimpleGraph V) (Y : Set V) (t : ℝ) : Prop :=
  ∀ S, IsYCutset G Y S → t * (strongDeleteCompCount G S : ℝ) ≤ (S.ncard : ℝ)

/-- Definitional unfolding of `IsYTough`. -/
theorem isYTough_def (G : SimpleGraph V) (Y : Set V) (t : ℝ) :
    IsYTough G Y t =
      (∀ S, IsYCutset G Y S → t * (strongDeleteCompCount G S : ℝ) ≤ (S.ncard : ℝ)) := (rfl)

/-- Characterization of `IsYTough`. -/
@[simp, grind =]
theorem isYTough_iff {G : SimpleGraph V} {Y : Set V} {t : ℝ} :
    IsYTough G Y t ↔
      ∀ S, IsYCutset G Y S → t * (strongDeleteCompCount G S : ℝ) ≤ (S.ncard : ℝ) := Iff.rfl

/-- The *`Y`-toughness* `τ_Y(G) ∈ EReal` (`arXiv:2304.14172v3`, `arxiv.tex:185`) of a graph `G`
relative to `Y`: the supremum of all real thresholds `t` for which `G` is `t`-`Y`-tough (`∞` if
`G` has no `Y`-cutset). -/
noncomputable def yToughness (G : SimpleGraph V) (Y : Set V) : EReal :=
  sSup (Real.toEReal '' {t : ℝ | IsYTough G Y t})

/-- Definitional unfolding of `yToughness`. -/
theorem yToughness_def (G : SimpleGraph V) (Y : Set V) :
    yToughness G Y = sSup (Real.toEReal '' {t : ℝ | IsYTough G Y t}) := (rfl)

/-- A real threshold `t` satisfies `((t : ℝ) : EReal) ≤ yToughness G Y` if and only if `G` is
`t`-`Y`-tough. -/
@[simp]
theorem coe_le_yToughness_iff {G : SimpleGraph V} {Y : Set V} {t : ℝ} :
    ((t : ℝ) : EReal) ≤ yToughness G Y ↔ IsYTough G Y t := by
  refine ⟨fun h S hS ↦ ?_, fun h ↦ le_sSup ⟨t, h, rfl⟩⟩
  have hc_pos : (0 : ℝ) < (strongDeleteCompCount G S : ℝ) := by
    exact_mod_cast (show 0 < strongDeleteCompCount G S by have := hS.2; omega)
  let q : ℝ := (S.ncard : ℝ) / (strongDeleteCompCount G S : ℝ)
  have hle_q : yToughness G Y ≤ (q : EReal) := by
    rw [yToughness_def]
    refine sSup_le fun _ ⟨r, hr, heq⟩ ↦ heq ▸ EReal.coe_le_coe_iff.mpr ?_
    exact (le_div_iff₀ hc_pos).mpr (hr S hS)
  exact (le_div_iff₀ hc_pos).mp (EReal.coe_le_coe_iff.mp (h.trans hle_q))

/-- The `Y`-toughness `yToughness G Y` equals `⊤` if and only if `G` has no `Y`-cutset. -/
@[simp]
theorem yToughness_eq_top_iff {G : SimpleGraph V} {Y : Set V} :
    yToughness G Y = ⊤ ↔ ¬ ∃ S, IsYCutset G Y S := by
  refine ⟨fun h ⟨S, hS⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have ht : IsYTough G Y ((S.ncard : ℝ) + 1) := by
      rw [← coe_le_yToughness_iff, h]; exact le_top
    have hpos : (0 : ℝ) ≤ (S.ncard : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hc1 : (1 : ℝ) ≤ (strongDeleteCompCount G S : ℝ) :=
      Nat.one_le_cast.mpr (by have := hS.2; omega)
    exact lt_irrefl (S.ncard : ℝ) (lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one)
      ((le_mul_of_one_le_right hpos hc1).trans (ht S hS)))
  · refine (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right y zero_lt_one)).trans_le
      (coe_le_yToughness_iff.mpr fun S hS ↦ absurd ⟨S, hS⟩ hno)

/-- A spanning subgraph `F ≤ G` is a *`({0,2}, k)`-factor* with respect to `(X, Y)` if every
`x ∈ X` has degree `0` or `2` in `F` and every `y ∈ Y` has degree `k` in `F`. -/
def IsTwoKFactor (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (F : SimpleGraph V) : Prop :=
  F ≤ G ∧
    (∀ x ∈ X, (F.neighborSet x).encard = 0 ∨ (F.neighborSet x).encard = 2) ∧
    (∀ y ∈ Y, (F.neighborSet y).encard = k)

/-- Definitional unfolding of `IsTwoKFactor`. -/
theorem isTwoKFactor_def (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (F : SimpleGraph V) :
    IsTwoKFactor G X Y k F =
      (F ≤ G ∧ (∀ x ∈ X, (F.neighborSet x).encard = 0 ∨ (F.neighborSet x).encard = 2) ∧
        (∀ y ∈ Y, (F.neighborSet y).encard = k)) := (rfl)

/-- Characterization of `IsTwoKFactor`. -/
@[simp, grind =]
theorem isTwoKFactor_iff {G : SimpleGraph V} {X Y : Set V} {k : ℕ} {F : SimpleGraph V} :
    IsTwoKFactor G X Y k F ↔
      F ≤ G ∧ (∀ x ∈ X, (F.neighborSet x).encard = 0 ∨ (F.neighborSet x).encard = 2) ∧
        (∀ y ∈ Y, (F.neighborSet y).encard = k) := Iff.rfl

/-- A graph `G` *has a `({0,2}, k)`-factor* with respect to `(X, Y)` if there exists `F` with
`IsTwoKFactor G X Y k F`. -/
def HasTwoKFactor (G : SimpleGraph V) (X Y : Set V) (k : ℕ) : Prop :=
  ∃ F, IsTwoKFactor G X Y k F

/-- Definitional unfolding of `HasTwoKFactor`. -/
theorem hasTwoKFactor_def (G : SimpleGraph V) (X Y : Set V) (k : ℕ) :
    HasTwoKFactor G X Y k = (∃ F, IsTwoKFactor G X Y k F) := (rfl)

/-- Characterization of `HasTwoKFactor`. -/
@[simp, grind =]
theorem hasTwoKFactor_iff {G : SimpleGraph V} {X Y : Set V} {k : ℕ} :
    HasTwoKFactor G X Y k ↔ ∃ F, IsTwoKFactor G X Y k F := Iff.rfl

/-- Lower degree bound `g(v)` in Eq. (3) (`arxiv.tex:259-268`, `arXiv:2304.14172v3`): `0` on `X`,
`k` off `X`. -/
noncomputable def twoKLower (X : Set V) (k : ℕ) (v : V) : ℤ := by
  classical exact if v ∈ X then 0 else (k : ℤ)

/-- Definitional unfolding of `twoKLower`. -/
theorem twoKLower_def (X : Set V) (k : ℕ) (v : V) :
    twoKLower X k v = (by classical exact if v ∈ X then 0 else (k : ℤ)) := (rfl)

/-- Value of `twoKLower` on `X`. -/
@[simp] theorem twoKLower_of_mem {X : Set V} (k : ℕ) {v : V} (hv : v ∈ X) :
    twoKLower X k v = 0 := by rw [twoKLower_def]; split_ifs; rfl

/-- Value of `twoKLower` off `X`. -/
@[simp] theorem twoKLower_of_notMem {X : Set V} (k : ℕ) {v : V} (hv : v ∉ X) :
    twoKLower X k v = (k : ℤ) := by rw [twoKLower_def]; split_ifs; rfl

/-- Upper degree bound `f(v)` in Eq. (3) (`arxiv.tex:259-268`, `arXiv:2304.14172v3`): `2` on `X`,
`k` off `X`. -/
noncomputable def twoKUpper (X : Set V) (k : ℕ) (v : V) : ℤ := by
  classical exact if v ∈ X then 2 else (k : ℤ)

/-- Definitional unfolding of `twoKUpper`. -/
theorem twoKUpper_def (X : Set V) (k : ℕ) (v : V) :
    twoKUpper X k v = (by classical exact if v ∈ X then 2 else (k : ℤ)) := (rfl)

/-- Value of `twoKUpper` on `X`. -/
@[simp] theorem twoKUpper_of_mem {X : Set V} (k : ℕ) {v : V} (hv : v ∈ X) :
    twoKUpper X k v = 2 := by rw [twoKUpper_def]; split_ifs; rfl

/-- Value of `twoKUpper` off `X`. -/
@[simp] theorem twoKUpper_of_notMem {X : Set V} (k : ℕ) {v : V} (hv : v ∉ X) :
    twoKUpper X k v = (k : ℤ) := by rw [twoKUpper_def]; split_ifs; rfl

/-- For every vertex `v`, `twoKLower X k v ≤ twoKUpper X k v`. -/
theorem twoKLower_le_twoKUpper (X : Set V) (k : ℕ) (v : V) :
    twoKLower X k v ≤ twoKUpper X k v := by by_cases hv : v ∈ X <;> simp [hv]

/-- On `X`, `twoKLower X k v` and `twoKUpper X k v` are congruent modulo `2`. -/
theorem twoKLower_modEq_twoKUpper (X : Set V) (k : ℕ) {v : V} (hv : v ∈ X) :
    twoKLower X k v ≡ twoKUpper X k v [ZMOD 2] := by
  rw [twoKLower_of_mem k hv, twoKUpper_of_mem k hv]; decide

/-- Every partial parity `(twoKLower X k, twoKUpper X k)`-factor with respect to `X` on a finite
bipartite graph is a `({0,2}, k)`-factor. -/
theorem isTwoKFactor_of_isPartialParityFactor [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (k : ℕ) {F : SimpleGraph V}
    (hF : F.IsPartialParityFactor X (twoKLower X k) (twoKUpper X k) G) :
    IsTwoKFactor G X Y k F := by
  rw [SimpleGraph.isPartialParityFactor_iff] at hF
  refine ⟨hF.1, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx' := hF.2 x
    rw [twoKLower_of_mem k hx, twoKUpper_of_mem k hx] at hx'
    have h0 : (0 : ℤ) ≤ ((F.neighborSet x).ncard : ℤ) := hx'.1
    have h2 : ((F.neighborSet x).ncard : ℤ) ≤ 2 := hx'.2.1
    have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hx'.2.2 hx).1
    rw [← (Set.toFinite _ : (F.neighborSet x).Finite).cast_ncard_eq]
    rcases (by omega : (F.neighborSet x).ncard = 0 ∨ (F.neighborSet x).ncard = 2) with h | h <;>
      simp [h]
  · have hyX : y ∉ X := Set.disjoint_right.mp hXY.disjoint hy
    have hy' := hF.2 y
    rw [twoKLower_of_notMem k hyX, twoKUpper_of_notMem k hyX] at hy'
    rw [← (Set.toFinite _ : (F.neighborSet y).Finite).cast_ncard_eq,
      (by omega : (F.neighborSet y).ncard = k)]

/-- For a finite bipartite graph with vertex partition `X ∪ Y = Set.univ`, `({0,2}, k)`-factors
coincide with partial parity `(twoKLower X k, twoKUpper X k)`-factors with respect to `X`. -/
theorem isTwoKFactor_iff_isPartialParityFactor [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (k : ℕ) (F : SimpleGraph V) :
    IsTwoKFactor G X Y k F ↔ F.IsPartialParityFactor X (twoKLower X k) (twoKUpper X k) G := by
  refine ⟨fun hF ↦ ?_, isTwoKFactor_of_isPartialParityFactor hXY k⟩
  rw [isTwoKFactor_iff] at hF; rw [SimpleGraph.isPartialParityFactor_iff]
  refine ⟨hF.1, fun v ↦ ?_⟩
  have hfin : (F.neighborSet v).Finite := Set.toFinite _
  have hvXY : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ v
  rcases hvXY with hvX | hvY
  · rw [twoKLower_of_mem k hvX, twoKUpper_of_mem k hvX]
    have hdeg := hF.2.1 v hvX
    rw [← hfin.cast_ncard_eq] at hdeg
    rcases hdeg.elim (fun h ↦ Or.inl (Nat.cast_injective h))
        (fun h ↦ Or.inr (Nat.cast_injective h)) with h | h <;>
      · rw [h]; refine ⟨by decide, by decide, fun _ ↦ ⟨by decide, by decide⟩⟩
  · have hvX : v ∉ X := Set.disjoint_right.mp hXY.disjoint hvY
    rw [twoKLower_of_notMem k hvX, twoKUpper_of_notMem k hvX]
    have hdeg := hF.2.2 v hvY
    rw [← hfin.cast_ncard_eq] at hdeg
    rw [Nat.cast_injective hdeg]
    exact ⟨le_rfl, le_rfl, fun h ↦ absurd h hvX⟩

/-- Existence of a `({0,2}, k)`-factor coincides with existence of a partial parity
`(twoKLower X k, twoKUpper X k)`-factor with respect to `X` on finite bipartite graphs with
`X ∪ Y = Set.univ`. -/
theorem hasTwoKFactor_iff_hasPartialParityFactor [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (k : ℕ) :
    HasTwoKFactor G X Y k ↔ G.HasPartialParityFactor X (twoKLower X k) (twoKUpper X k) := by
  simp only [hasTwoKFactor_iff, SimpleGraph.hasPartialParityFactor_iff,
    isTwoKFactor_iff_isPartialParityFactor hXY hcov]

end BipartiteTwoKFactor

section LeviBridge

variable {V : Type*}

/-- The edge side `X = E(H)` in `H.leviGraph : SimpleGraph (V(H) ⊕ E(H))`. -/
def leviX (H : Hypergraph V) : Set (V(H) ⊕ E(H)) := Sum.inr '' Set.univ

/-- Definitional unfolding of `leviX`. -/
theorem leviX_def (H : Hypergraph V) : leviX H = Sum.inr '' Set.univ := (rfl)

/-- Membership characterization for `leviX H`. -/
@[simp, grind =] theorem mem_leviX_iff {H : Hypergraph V} {z : V(H) ⊕ E(H)} :
    z ∈ leviX H ↔ ∃ e : E(H), z = Sum.inr e := by simp [leviX_def, eq_comm]

/-- The vertex side `Y = V(H)` in `H.leviGraph : SimpleGraph (V(H) ⊕ E(H))`. -/
def leviY (H : Hypergraph V) : Set (V(H) ⊕ E(H)) := Sum.inl '' Set.univ

/-- Definitional unfolding of `leviY`. -/
theorem leviY_def (H : Hypergraph V) : leviY H = Sum.inl '' Set.univ := (rfl)

/-- Membership characterization for `leviY H`. -/
@[simp, grind =] theorem mem_leviY_iff {H : Hypergraph V} {z : V(H) ⊕ E(H)} :
    z ∈ leviY H ↔ ∃ v : V(H), z = Sum.inl v := by simp [leviY_def, eq_comm]

/-- `leviX H` and `leviY H` cover `V(H) ⊕ E(H)`. -/
@[simp] theorem leviX_union_leviY (H : Hypergraph V) :
    leviX H ∪ leviY H = Set.univ := by ext (v | e) <;> simp

/-- The vertex-side cardinality `(leviY H).ncard` equals `V(H).ncard`. -/
@[simp] theorem leviY_ncard (H : Hypergraph V) : (leviY H).ncard = V(H).ncard := by
  rw [leviY_def, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
    Nat.card_coe_set_eq]

/-- The edge-side cardinality `(leviX H).ncard` equals `E(H).ncard`. -/
@[simp] theorem leviX_ncard (H : Hypergraph V) : (leviX H).ncard = E(H).ncard := by
  rw [leviX_def, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_coe_set_eq]

/-- If `V(H)` is finite, then `V(H) ⊕ E(H)` is finite without requiring `[Finite V]`. -/
theorem finite_leviVerts_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    Finite (V(H) ⊕ E(H)) := by
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  infer_instance

/-- The Levi incidence graph `H.leviGraph` is bipartite with parts `leviX H` and `leviY H`. -/
theorem leviGraph_isBipartiteWith (H : Hypergraph V) :
    H.leviGraph.IsBipartiteWith (leviX H) (leviY H) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun x y hadj ↦ ?_⟩
  · rintro _ ⟨e, _, rfl⟩ ⟨v, _, h⟩; cases h
  · rcases x with v | e <;> rcases y with v' | e'
    · exact absurd hadj H.not_leviGraph_adj_inl_inl
    · exact Or.inr ⟨⟨v, Set.mem_univ _, rfl⟩, ⟨e', Set.mem_univ _, rfl⟩⟩
    · exact Or.inl ⟨⟨e, Set.mem_univ _, rfl⟩, ⟨v', Set.mem_univ _, rfl⟩⟩
    · exact absurd hadj H.not_leviGraph_adj_inr_inr

/-- If `H` has nonempty hyperedges, then `H.leviGraph` has no isolated vertices in `leviX H`. -/
theorem leviGraph_noIsolatedX_of_hasNonemptyEdges {H : Hypergraph V} (hH : H.HasNonemptyEdges) :
    NoIsolatedX H.leviGraph (leviX H) := by
  rintro x hx
  obtain ⟨e, rfl⟩ := mem_leviX_iff.mp hx
  obtain ⟨v, hv⟩ := hH e.1 e.2
  refine ⟨Sum.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet e.2 hv⟩, ?_⟩
  rwa [SimpleGraph.mem_neighborSet, H.leviGraph_adj_inr_inl]

/-- For a hypergraph `K` with nonempty hyperedges, the connected component count of `K` equals the
number of connected components of `K.leviGraph`. -/
theorem componentCount_eq_natCard_connectedComponent_leviGraph {K : Hypergraph V}
    (hK : K.HasNonemptyEdges) :
    K.componentCount = Nat.card K.leviGraph.ConnectedComponent := by
  classical
  let rep : V(K) ⊕ E(K) → V(K) := fun x ↦ match x with
    | Sum.inl v => v
    | Sum.inr e =>
      ⟨(hK e.1 e.2).some, K.mem_vertexSet_of_mem_edgeSet e.2 (hK e.1 e.2).some_mem⟩
  have hrep_adj : ∀ {x y : V(K) ⊕ E(K)}, K.leviGraph.Adj x y →
      K.VertReachable (rep x).1 (rep y).1 := by
    rintro (v | e) (w | f) hadj
    · exact absurd hadj K.not_leviGraph_adj_inl_inl
    · rw [K.leviGraph_adj_inl_inr] at hadj
      exact Hypergraph.VertReachable.of_mem_edgeSet f.2 hadj (hK f.1 f.2).some_mem
    · rw [K.leviGraph_adj_inr_inl] at hadj
      exact Hypergraph.VertReachable.of_mem_edgeSet e.2 (hK e.1 e.2).some_mem hadj
    · exact absurd hadj K.not_leviGraph_adj_inr_inr
  have hrep_reach : ∀ {x y : V(K) ⊕ E(K)}, K.leviGraph.Reachable x y →
      K.VertReachable (rep x).1 (rep y).1 := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact Hypergraph.VertReachable.refl (rep _).2
    | @cons _ _ _ hadj _ ih => exact (hrep_adj hadj).trans ih
  have hreach_rep : ∀ x : V(K) ⊕ E(K), K.leviGraph.Reachable x (Sum.inl (rep x)) := by
    rintro (v | e)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((K.leviGraph_adj_inr_inl).mpr (hK e.1 e.2).some_mem)
  have hvert_levi : ∀ {u v : V(K)}, K.VertReachable u.1 v.1 →
      K.leviGraph.Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v ⟨_, _, hr⟩
    have key : ∀ {a b : V} (ha : a ∈ V(K)) (hb : b ∈ V(K)),
        Relation.ReflTransGen K.Adj a b →
        K.leviGraph.Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
      intro a b ha hb hrel
      induction hrel with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail z w _ hadj ih =>
        obtain ⟨e, he, hz, hw⟩ := hadj
        have hzV : z ∈ V(K) := K.mem_vertexSet_of_mem_edgeSet he hz
        exact (ih hzV).trans
          ((SimpleGraph.Adj.reachable (K.leviGraph_adj_inl_inr (e := ⟨e, he⟩).mpr hz)).trans
            (SimpleGraph.Adj.reachable (K.leviGraph_adj_inr_inl (e := ⟨e, he⟩).mpr hw)))
    exact key u.2 v.2 hr
  let eqv : K.leviGraph.ConnectedComponent ≃ K.components :=
    { toFun := fun C ↦ C.liftOn (fun x ↦ ⟨K.componentOf (rep x).1,
        K.componentOf_mem_components (rep x).2⟩) fun x y hxy ↦
        Subtype.ext ((K.componentOf_eq_componentOf_iff (rep x).2).mpr (hrep_reach hxy))
      invFun := fun ⟨D, hD⟩ ↦ K.leviGraph.connectedComponentMk (Sum.inl
        ⟨(K.nonempty_of_mem_components hD).some,
          K.subset_vertexSet_of_mem_components hD (K.nonempty_of_mem_components hD).some_mem⟩)
      left_inv := fun C ↦ C.ind fun x ↦ by
        change K.leviGraph.connectedComponentMk _ = K.leviGraph.connectedComponentMk x
        symm; apply SimpleGraph.ConnectedComponent.sound
        have hmem := (K.nonempty_of_mem_components
          (K.componentOf_mem_components (rep x).2)).some_mem
        rw [K.mem_componentOf_iff] at hmem
        exact (hreach_rep x).trans (hvert_levi hmem)
      right_inv := fun ⟨D, hD⟩ ↦ Subtype.ext
        (K.componentOf_eq_of_mem_components hD (K.nonempty_of_mem_components hD).some_mem) }
  rw [Hypergraph.componentCount_def, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr eqv).symm

/-- Strong deletion of `S` (lifted into `leviY H`) in `H.leviGraph` preserves the exact
component count of `hypergraphDelete H S` when `H` has nonempty hyperedges. -/
theorem strongDeleteCompCount_leviGraph_eq (H : Hypergraph V) (hH : H.HasNonemptyEdges)
    (S : Set V) :
    strongDeleteCompCount H.leviGraph (Sum.inl '' {v : V(H) | v.1 ∈ S}) =
      (hypergraphDelete H S).componentCount := by
  let S_L : Set (V(H) ⊕ E(H)) := Sum.inl '' {v : V(H) | v.1 ∈ S}
  let H' := hypergraphDelete H S
  have hmem_inl : ∀ v : V(H), Sum.inl v ∈ (strongDeleteVerts H.leviGraph S_L)ᶜ ↔ v.1 ∈ V(H') := by
    intro v; rw [Set.mem_compl_iff, mem_strongDeleteVerts_iff, hypergraphDelete_vertexSet]
    refine ⟨fun h ↦ ⟨v.2, fun hvS ↦ h (Or.inl ⟨v, hvS, rfl⟩)⟩, ?_⟩
    rintro ⟨_, hvS⟩ (⟨u, hu, heq⟩ | ⟨w, ⟨u, _, rfl⟩, hadj⟩)
    · exact hvS ((Sum.inl_injective heq) ▸ hu)
    · exact H.not_leviGraph_adj_inl_inl hadj
  have hmem_inr : ∀ e : E(H), Sum.inr e ∈ (strongDeleteVerts H.leviGraph S_L)ᶜ ↔ e.1 ∈ E(H') := by
    intro e
    rw [Set.mem_compl_iff, mem_strongDeleteVerts_iff, hypergraphDelete_edgeSet,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨e.2, Set.disjoint_left.mpr fun x hxe hxS ↦ h (Or.inr ⟨Sum.inl ⟨x,
      H.mem_vertexSet_of_mem_edgeSet e.2 hxe⟩, ⟨⟨x, H.mem_vertexSet_of_mem_edgeSet e.2 hxe⟩,
        hxS, rfl⟩, (H.leviGraph_adj_inl_inr).mpr hxe⟩)⟩, ?_⟩
    rintro ⟨_, hdisj⟩ (⟨u, _, heq⟩ | ⟨w, ⟨u, huS, rfl⟩, hadj⟩)
    · cases heq
    · rw [H.leviGraph_adj_inl_inr] at hadj; exact Set.disjoint_left.mp hdisj hadj huS
  let eIso : H'.leviGraph ≃g H.leviGraph.induce (strongDeleteVerts H.leviGraph S_L)ᶜ :=
    { toFun := fun x ↦ match x with
        | Sum.inl v =>
          have hv' : v.1 ∈ V(H) ∧ v.1 ∉ S :=
            (congrArg (v.1 ∈ ·) (hypergraphDelete_vertexSet H S)).mp v.2
          ⟨Sum.inl ⟨v.1, hv'.1⟩, (hmem_inl ⟨v.1, hv'.1⟩).mpr v.2⟩
        | Sum.inr e =>
          have he' : e.1 ∈ E(H) ∧ Disjoint e.1 S :=
            (congrArg (e.1 ∈ ·) (hypergraphDelete_edgeSet H S)).mp e.2
          ⟨Sum.inr ⟨e.1, he'.1⟩, (hmem_inr ⟨e.1, he'.1⟩).mpr e.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl v, hv => Sum.inl ⟨v.1, (hmem_inl v).mp hv⟩
        | Sum.inr e, he => Sum.inr ⟨e.1, (hmem_inr e).mp he⟩
      left_inv := fun x ↦ by rcases x with v | e <;> rfl
      right_inv := fun ⟨z, hz⟩ ↦ by rcases z with v | e <;> rfl
      map_rel_iff' := fun {x y} ↦ by rcases x with v | e <;> rcases y with w | f <;> simp }
  rw [strongDeleteCompCount_def, SimpleGraph.componentsCard_def,
    ← Nat.card_congr eIso.connectedComponentEquiv,
    ← componentCount_eq_natCard_connectedComponent_leviGraph
      (HasNonemptyEdges.hypergraphDelete hH S)]

private lemma leviY_subset_lift (H : Hypergraph V) {S' : Set (V(H) ⊕ E(H))}
    (hS' : S' ⊆ leviY H) :
    let S : Set V := {v : V | ∃ hv : v ∈ V(H), Sum.inl ⟨v, hv⟩ ∈ S'}
    S ⊆ V(H) ∧ S' = Sum.inl '' {v : V(H) | v.1 ∈ S} ∧ S'.ncard = S.ncard := by
  intro S
  have hSV : S ⊆ V(H) := fun _ ⟨hv, _⟩ ↦ hv
  have hS'_eq : S' = Sum.inl '' {v : V(H) | v.1 ∈ S} := by
    ext z; constructor
    · intro hz; obtain ⟨v, hv⟩ := mem_leviY_iff.mp (hS' hz); subst hv; exact ⟨v, ⟨v.2, hz⟩, rfl⟩
    · rintro ⟨v, ⟨_, hz⟩, rfl⟩; exact hz
  have hcoe : Subtype.val '' {v : V(H) | v.1 ∈ S} = S := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, hvS, rfl⟩ ↦ hvS, fun hvS ↦ ⟨v, hSV hvS, hvS, rfl⟩⟩
  refine ⟨hSV, hS'_eq, ?_⟩
  conv_lhs => rw [hS'_eq]; rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  conv_rhs => rw [← hcoe]; rw [Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Hypergraph `t`-toughness of `H` coincides with `Y`-toughness of `H.leviGraph` whenever `H`
has nonempty hyperedges. -/
theorem isHypergraphTough_iff_leviGraph_isYTough (H : Hypergraph V) (hH : H.HasNonemptyEdges)
    (t : ℝ) : IsHypergraphTough H t ↔ IsYTough H.leviGraph (leviY H) t := by
  constructor
  · intro htough S' ⟨hS'Y, hcomp⟩
    obtain ⟨hSV, hS'_eq, hS_nc⟩ := leviY_subset_lift H hS'Y
    let S : Set V := {v : V | ∃ hv : v ∈ V(H), Sum.inl ⟨v, hv⟩ ∈ S'}
    rw [hS'_eq, strongDeleteCompCount_leviGraph_eq H hH S] at hcomp
    have hineq := htough S hSV hcomp
    rw [← strongDeleteCompCount_leviGraph_eq H hH S, ← hS'_eq] at hineq
    rwa [hS_nc]
  · intro hYtough S hSV hcomp
    let S' : Set (V(H) ⊕ E(H)) := Sum.inl '' {v : V(H) | v.1 ∈ S}
    have hS'Y : S' ⊆ leviY H := by rintro _ ⟨v, _, rfl⟩; exact mem_leviY_iff.mpr ⟨v, rfl⟩
    have hcomp' : 2 ≤ strongDeleteCompCount H.leviGraph S' := by
      rwa [strongDeleteCompCount_leviGraph_eq H hH S]
    have hcoe : Subtype.val '' {v : V(H) | v.1 ∈ S} = S := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hvS, rfl⟩ ↦ hvS, fun hvS ↦ ⟨v, hSV hvS, hvS, rfl⟩⟩
    have hS_nc : S'.ncard = S.ncard := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      conv_rhs => rw [← hcoe]; rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    have hineq := hYtough S' ⟨hS'Y, hcomp'⟩
    rwa [strongDeleteCompCount_leviGraph_eq H hH S, hS_nc] at hineq

/-- Exact incidence equivalence (`arxiv.tex:187-188` of `arXiv:2304.14172v3`): a hypergraph `H`
has a Berge-`k`-factor if and only if its Levi incidence bipartite graph `H.leviGraph` has a
`({0,2}, k)`-factor. -/
theorem hasBergeKFactor_iff_leviGraph_hasTwoKFactor (H : Hypergraph V) (k : ℕ) :
    HasBergeKFactor H k ↔ HasTwoKFactor H.leviGraph (leviX H) (leviY H) k := by
  constructor
  · rintro ⟨F, hF, hdeg⟩
    let G' : SimpleGraph (V(H) ⊕ E(H)) :=
      { Adj := fun x y ↦ match x, y with
          | Sum.inl v, Sum.inr e => F.Inc e v
          | Sum.inr e, Sum.inl v => F.Inc e v
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
    refine ⟨G', fun x y hadj ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> cases y <;> simp only [G', H.leviGraph_adj_inl_inr, H.leviGraph_adj_inr_inl]
        at hadj ⊢
      · obtain ⟨w, hw⟩ := hadj; exact (hF.2.2 _ _ _ hw).1
      · obtain ⟨w, hw⟩ := hadj; exact (hF.2.2 _ _ _ hw).1
    · obtain ⟨e, rfl⟩ := mem_leviX_iff.mp hx
      have hns : G'.neighborSet (Sum.inr e) = Sum.inl '' {v : V(H) | F.Inc e v} := by
        ext z; rcases z with v | f <;> simp [G', SimpleGraph.mem_neighborSet]
      rw [hns, Sum.inl_injective.encard_image]
      by_cases heE : e ∈ F.edgeSet
      · obtain ⟨u, v, huv⟩ := F.exists_isLink_of_mem_edgeSet heE
        have hset : {w : V(H) | F.Inc e w} = {u, v} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun hw ↦ hw.eq_or_eq_of_isLink huv, by
            rintro (rfl | rfl)
            · exact huv.inc_left
            · exact huv.inc_right⟩
        have _ := hF.1
        rw [hset, Set.encard_pair huv.ne]; exact Or.inr rfl
      · have hset : {w : V(H) | F.Inc e w} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hw ↦ heE hw.edge_mem
        rw [hset, Set.encard_empty]; exact Or.inl rfl
    · obtain ⟨v, rfl⟩ := mem_leviY_iff.mp hy
      have hns : G'.neighborSet (Sum.inl v) = Sum.inr '' F.incidenceSet v := by
        ext z; rcases z with u | e <;>
          simp [G', SimpleGraph.mem_neighborSet, Graph.mem_incidenceSet]
      rw [hns, Sum.inr_injective.encard_image, hdeg v]
  · rintro ⟨G', hG'le, hX, hY⟩
    let F : Graph V(H) E(H) :=
      { vertexSet := Set.univ
        edgeSet := {e : E(H) | (G'.neighborSet (Sum.inr e)).encard = 2}
        IsLink := fun e u v ↦
          (G'.neighborSet (Sum.inr e)).encard = 2 ∧ u ≠ v ∧
            G'.Adj (Sum.inr e) (Sum.inl u) ∧ G'.Adj (Sum.inr e) (Sum.inl v)
        isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨h2, hne, hu, hv⟩ ↦ ⟨h2, hne.symm, hv, hu⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun e x y z w ⟨h2, _, hx, _⟩ ⟨_, hzw, hz, hw⟩ ↦ by
          obtain ⟨a, b, _, hab⟩ := Set.encard_eq_two.mp h2
          have hzmem : Sum.inl z ∈ ({a, b} : Set (V(H) ⊕ E(H))) := hab ▸ hz
          have hwmem : Sum.inl w ∈ ({a, b} : Set (V(H) ⊕ E(H))) := hab ▸ hw
          have hxmem : Sum.inl x ∈ ({a, b} : Set (V(H) ⊕ E(H))) := hab ▸ hx
          have hne' : (Sum.inl z : V(H) ⊕ E(H)) ≠ Sum.inl w := fun h ↦ hzw (Sum.inl_injective h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzmem hwmem hxmem
          rcases hzmem with hza | hzb <;> rcases hwmem with hwa | hwb
          · exact absurd (hza.trans hwa.symm) hne'
          · rcases hxmem with hxa | hxb
            · exact Or.inl (Sum.inl_injective (hxa.trans hza.symm))
            · exact Or.inr (Sum.inl_injective (hxb.trans hwb.symm))
          · rcases hxmem with hxa | hxb
            · exact Or.inr (Sum.inl_injective (hxa.trans hwa.symm))
            · exact Or.inl (Sum.inl_injective (hxb.trans hzb.symm))
          · exact absurd (hzb.trans hwb.symm) hne'
        edge_mem_iff_exists_isLink := fun e ↦ by
          refine ⟨fun h2 ↦ ?_, fun ⟨_, _, h2, _⟩ ↦ h2⟩
          obtain ⟨a, b, hab, hset⟩ := Set.encard_eq_two.mp h2
          have haL : H.leviGraph.Adj (Sum.inr e) a :=
            hG'le (show a ∈ G'.neighborSet (Sum.inr e) by rw [hset]; simp)
          have hbL : H.leviGraph.Adj (Sum.inr e) b :=
            hG'le (show b ∈ G'.neighborSet (Sum.inr e) by rw [hset]; simp)
          rcases a with u | _
          · rcases b with v | _
            · exact ⟨u, v, h2, fun h ↦ hab (congrArg Sum.inl h),
                by rw [← SimpleGraph.mem_neighborSet, hset]; simp,
                by rw [← SimpleGraph.mem_neighborSet, hset]; simp⟩
            · exact absurd hbL H.not_leviGraph_adj_inr_inr
          · exact absurd haL H.not_leviGraph_adj_inr_inr
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    have hloop : F.Loopless := ⟨fun _ _ ⟨_, hne, _⟩ ↦ hne rfl⟩
    refine ⟨F, ⟨hloop, rfl, fun e u v ⟨_, _, hu, hv⟩ ↦
      ⟨(H.leviGraph_adj_inr_inl).mp (hG'le hu), (H.leviGraph_adj_inr_inl).mp (hG'le hv)⟩⟩,
      fun v ↦ ?_⟩
    rw [← hY (Sum.inl v) (mem_leviY_iff.mpr ⟨v, rfl⟩)]
    have hns : G'.neighborSet (Sum.inl v) = Sum.inr '' F.incidenceSet v := by
      ext z; rcases z with u | e
      · exact ⟨fun hu ↦ absurd (hG'le hu) H.not_leviGraph_adj_inl_inl,
          fun ⟨_, _, h⟩ ↦ by cases h⟩
      · simp only [Set.mem_image, Graph.mem_incidenceSet, SimpleGraph.mem_neighborSet]
        refine ⟨fun hadj ↦ ⟨e, ?_, rfl⟩, ?_⟩
        · have hne0 : (G'.neighborSet (Sum.inr e)).encard ≠ 0 :=
            Set.encard_ne_zero.mpr ⟨Sum.inl v, hadj.symm⟩
          have he2 := (hX (Sum.inr e) (mem_leviX_iff.mpr ⟨e, rfl⟩)).resolve_left hne0
          obtain ⟨a, b, hab, hset⟩ := Set.encard_eq_two.mp he2
          have hother : ∃ c ∈ G'.neighborSet (Sum.inr e), c ≠ Sum.inl v := by
            have hvmem : Sum.inl v ∈ ({a, b} : Set (V(H) ⊕ E(H))) := hset ▸ hadj.symm
            rw [hset]
            rcases hvmem with rfl | rfl
            · exact ⟨b, by simp, hab.symm⟩
            · exact ⟨a, by simp, hab⟩
          obtain ⟨c, hc, hcv⟩ := hother
          rcases c with w | _
          · exact ⟨w, he2, fun h ↦ hcv (congrArg Sum.inl h.symm), hadj.symm, hc⟩
          · exact absurd (hG'le hc) H.not_leviGraph_adj_inr_inr
        · rintro ⟨e', ⟨w, _, _, hv', _⟩, heq⟩; cases heq; exact hv'.symm
    rw [hns, Sum.inr_injective.encard_image]

end LeviBridge

section NoYCutsetTheorem

variable {V : Type*}

/-- If a finite bipartite graph `G` with parts `(X, Y)` has no `Y`-cutset, `1 ≤ k`,
`k + 1 ≤ |Y|`, and `k * |Y|` is even, then `G` admits a `({0,2}, k)`-factor (Theorem 1.1
no-cutset case, `arxiv.tex:392-393`, `arXiv:2304.14172v3`). -/
theorem hasTwoKFactor_of_not_exists_isYCutset [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {k : ℕ}
    (hk : 1 ≤ k) (heven : Even (k * Y.ncard)) (hYcard : k + 1 ≤ Y.ncard)
    (hnoCut : ¬ ∃ S, IsYCutset G Y S) :
    HasTwoKFactor G X Y k := by
  classical
  have hpair : ∀ u v : ↥Y, u ≠ v → ∃ x ∈ X, G.neighborSet x = ({u.1, v.1} : Set V) := by
    intro u v huv
    let S : Set V := Y \ {u.1, v.1}
    have hcomp_le : strongDeleteCompCount G S ≤ 1 := by
      by_contra hlt; exact hnoCut ⟨S, Set.sdiff_subset, by omega⟩
    have hnot_mem : ∀ y : ↥Y, y.1 ∉ S → y.1 ∉ strongDeleteVerts G S := fun y hyS hmem ↦ by
      rw [mem_strongDeleteVerts_iff] at hmem
      rcases hmem with hy | ⟨s, hsS, hadj⟩
      · exact hyS hy
      · exact Set.disjoint_left.mp hXY.disjoint
          (hXY.mem_of_mem_adj' (Set.sdiff_subset hsS) hadj.symm) y.2
    let G' := G.induce (strongDeleteVerts G S)ᶜ
    let u' : ↥(strongDeleteVerts G S)ᶜ := ⟨u.1, hnot_mem u (by simp [S])⟩
    let v' : ↥(strongDeleteVerts G S)ᶜ := ⟨v.1, hnot_mem v (by simp [S])⟩
    have hfinCC : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
    let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
    have hsub : Subsingleton G'.ConnectedComponent := by
      rw [strongDeleteCompCount_def, SimpleGraph.componentsCard_eq_fintypeCard] at hcomp_le
      exact Fintype.card_le_one_iff_subsingleton.mp hcomp_le
    have hu'v' : u' ≠ v' := fun h ↦
      huv (Subtype.ext (by simpa [u', v'] using congrArg Subtype.val h))
    have hstep : ∀ {a b : ↥(strongDeleteVerts G S)ᶜ} (w : G'.Walk a b),
        w.IsPath → a = u' → b = v' →
        ∃ x' z' : ↥(strongDeleteVerts G S)ᶜ, G'.Adj u' x' ∧ G'.Adj x' z' ∧ z' ≠ u' := by
      intro a b w hwp ha hb
      cases w with
      | nil => exact absurd (ha.symm.trans hb) hu'v'
      | cons hadj1 p1 =>
        subst ha
        rename_i x'
        have hx'X : x'.1 ∈ X := hXY.mem_of_mem_adj' u.2 (SimpleGraph.induce_adj.mp hadj1).symm
        have hx'v' : x' ≠ v' := fun h ↦ by
          have hv : x'.1 = v.1 := by simpa [v'] using congrArg Subtype.val h
          exact Set.disjoint_left.mp hXY.disjoint hx'X (hv ▸ v.2)
        cases p1 with
        | nil => exact absurd hb hx'v'
        | cons hadj2 p2 =>
          rename_i z'
          have hnd := hwp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          exact ⟨x', z', hadj1, hadj2, fun h ↦ hnd.1.2 (h ▸ p2.start_mem_support)⟩
    obtain ⟨w1, hw1⟩ := (SimpleGraph.ConnectedComponent.eq.mp
      (hsub.elim (G'.connectedComponentMk u') (G'.connectedComponentMk v'))).some.toPath
    obtain ⟨x', z', hadj1, hadj2, hzu'⟩ := hstep w1 hw1 rfl rfl
    have hx'X : x'.1 ∈ X := hXY.mem_of_mem_adj' u.2 (SimpleGraph.induce_adj.mp hadj1).symm
    have hz'Y : z'.1 ∈ Y := hXY.mem_of_mem_adj hx'X (SimpleGraph.induce_adj.mp hadj2)
    have hz'_not_S : z'.1 ∉ S := fun hzS ↦ z'.2 (mem_strongDeleteVerts_iff.mpr (Or.inl hzS))
    have hz'uv : z'.1 = u.1 ∨ z'.1 = v.1 := by
      simp only [S, Set.mem_sdiff, not_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_not] at hz'_not_S
      exact hz'_not_S hz'Y
    have hzv' : z'.1 = v.1 := hz'uv.resolve_left fun h ↦ hzu' (Subtype.ext h)
    refine ⟨x'.1, hx'X, ?_⟩
    ext w; rw [SimpleGraph.mem_neighborSet]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hwY : w ∈ Y := hXY.mem_of_mem_adj hx'X hw
      by_contra hwuv
      exact x'.2 (mem_strongDeleteVerts_iff.mpr (Or.inr ⟨w, ⟨hwY, hwuv⟩, hw.symm⟩))
    · rcases hw with rfl | rfl
      · exact (SimpleGraph.induce_adj.mp hadj1).symm
      · exact hzv' ▸ SimpleGraph.induce_adj.mp hadj2
  have hpair_edge : ∀ e : (⊤ : SimpleGraph (↥Y)).edgeSet,
      ∃ x ∈ X, ∀ u v : ↥Y, (e : Sym2 (↥Y)) = s(u, v) →
        G.neighborSet x = ({u.1, v.1} : Set V) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨x, hxX, hxns⟩ := hpair u v he
    refine ⟨x, hxX, fun a b hab ↦ ?_⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxns
    · exact Set.pair_comm u.1 v.1 ▸ hxns
  let ψ : (⊤ : SimpleGraph (↥Y)).edgeSet → V := fun e ↦ Classical.choose (hpair_edge e)
  have hψ_mem : ∀ e, ψ e ∈ X := fun e ↦ (Classical.choose_spec (hpair_edge e)).1
  have hψ_ns : ∀ e : (⊤ : SimpleGraph (↥Y)).edgeSet, ∀ u v : ↥Y,
      (e : Sym2 (↥Y)) = s(u, v) → G.neighborSet (ψ e) = {u.1, v.1} :=
    fun e ↦ (Classical.choose_spec (hpair_edge e)).2
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hpeq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hne₁ : u₁ ≠ v₁ := he₁
    have h₁ := hψ_ns ⟨s(u₁, v₁), he₁⟩ u₁ v₁ rfl
    have h₂ := hψ_ns ⟨s(u₂, v₂), he₂⟩ u₂ v₂ rfl
    rw [hpeq] at h₁
    have hset : ({u₁.1, v₁.1} : Set V) = {u₂.1, v₂.1} := h₁.symm.trans h₂
    have hu₁ : u₁.1 ∈ ({u₂.1, v₂.1} : Set V) := by rw [← hset]; simp
    have hv₁ : v₁.1 ∈ ({u₂.1, v₂.1} : Set V) := by rw [← hset]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.val_inj] at hu₁ hv₁
    apply Subtype.ext; rw [Sym2.eq_iff]
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
    · exact absurd rfl hne₁
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne₁
  let _ : Fintype (↥Y) := Fintype.ofFinite _
  have hYcard' : Fintype.card (↥Y) = Y.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨K, hKk⟩ := exists_isKFactor_top_of_even_mul hk (hYcard' ▸ hYcard) (hYcard' ▸ heven)
  have hKdeg : ∀ y : ↥Y, (K.neighborSet y).encard = k := SimpleGraph.isKFactor_top_iff.mp hKk
  let F : SimpleGraph V :=
    { Adj := fun a b ↦
        ∃ e : (⊤ : SimpleGraph (↥Y)).edgeSet, (e : Sym2 (↥Y)) ∈ K.edgeSet ∧
          ∃ y : ↥Y, y ∈ (e : Sym2 (↥Y)) ∧ ((a = ψ e ∧ b = y.1) ∨ (b = ψ e ∧ a = y.1))
      symm := ⟨fun _ _ ⟨e, heK, y, hy, h⟩ ↦ ⟨e, heK, y, hy, h.symm⟩⟩
      loopless := ⟨fun _ ⟨e, _, y, _, h⟩ ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          exact Set.disjoint_left.mp hXY.disjoint (hψ_mem e) (h ▸ y.2)⟩ }
  refine ⟨F, fun a b ⟨e, _, y, hy, h⟩ ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨e0, he0⟩ := e
    induction e0 using Sym2.ind with | _ u v =>
    have hy' : y.1 ∈ ({u.1, v.1} : Set V) := by
      simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp
    have hadj : G.Adj (ψ ⟨s(u, v), he0⟩) y.1 := by
      rw [← SimpleGraph.mem_neighborSet, hψ_ns ⟨s(u, v), he0⟩ u v rfl]; exact hy'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  · by_cases hex : ∃ e : (⊤ : SimpleGraph (↥Y)).edgeSet, (e : Sym2 (↥Y)) ∈ K.edgeSet ∧ ψ e = x
    · obtain ⟨⟨e, he⟩, heK, rfl⟩ := hex
      induction e using Sym2.ind with | _ u v =>
      have hns : F.neighborSet (ψ ⟨s(u, v), he⟩) = {u.1, v.1} := by
        ext b; rw [SimpleGraph.mem_neighborSet]
        refine ⟨?_, fun hb ↦ ?_⟩
        · rintro ⟨e', _, y, hy, ⟨h1, rfl⟩ | ⟨_, h2⟩⟩
          · rw [hψ_inj h1.symm] at hy; simp only [Sym2.mem_iff] at hy
            rcases hy with rfl | rfl <;> simp
          · exact absurd (h2 ▸ hψ_mem ⟨s(u, v), he⟩) (Set.disjoint_right.mp hXY.disjoint y.2)
        · rcases hb with rfl | rfl
          · exact ⟨⟨s(u, v), he⟩, heK, u, by simp, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨s(u, v), he⟩, heK, v, by simp, Or.inl ⟨rfl, rfl⟩⟩
      rw [hns, Set.encard_pair (fun h ↦ he (Subtype.ext h))]; exact Or.inr rfl
    · have hns : F.neighborSet x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro b ⟨e, heK, y, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
        · exact hex ⟨e, heK, rfl⟩
        · exact Set.disjoint_left.mp hXY.disjoint hx y.2
      rw [hns, Set.encard_empty]; exact Or.inl rfl
  · let y₀ : ↥Y := ⟨y, hy⟩
    have hinc_ex : ∀ a ∈ F.neighborSet y, ∃ e : (⊤ : SimpleGraph (↥Y)).edgeSet,
        (e : Sym2 (↥Y)) ∈ K.edgeSet ∧ y₀ ∈ (e : Sym2 (↥Y)) ∧ a = ψ e := by
      rintro a ⟨e, heK, z, hz, ⟨h1, _⟩ | ⟨rfl, h2⟩⟩
      · exact absurd (h1.symm ▸ hψ_mem e) (Set.disjoint_right.mp hXY.disjoint hy)
      · exact ⟨e, heK, (show z = y₀ from Subtype.ext h2.symm) ▸ hz, rfl⟩
    rw [← hKdeg y₀]; symm
    refine Set.encard_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨ψ ⟨s(y₀, w), K.ne_of_adj hw⟩,
          ⟨⟨s(y₀, w), K.ne_of_adj hw⟩, hw, y₀, by simp, Or.inr ⟨rfl, rfl⟩⟩⟩
        invFun := fun ⟨a, ha⟩ ↦ let h := hinc_ex a ha
          ⟨Sym2.Mem.other (Classical.choose_spec h).2.1, by
            have hspec := Classical.choose_spec h; have hemem := hspec.1
            rwa [(Sym2.other_spec hspec.2.1).symm] at hemem⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          dsimp only
          set e₀ : (⊤ : SimpleGraph (↥Y)).edgeSet := ⟨s(y₀, w), K.ne_of_adj hw⟩
          set he₀ : ψ e₀ ∈ F.neighborSet y := ⟨e₀, hw, y₀, by simp [e₀], Or.inr ⟨rfl, rfl⟩⟩
          have hspec := Classical.choose_spec (hinc_ex (ψ e₀) he₀)
          have heq : Classical.choose (hinc_ex (ψ e₀) he₀) = e₀ := hψ_inj hspec.2.2.symm
          have hseq : s(y₀, Sym2.Mem.other hspec.2.1) = s(y₀, w) :=
            (Sym2.other_spec hspec.2.1).trans (congrArg Subtype.val heq)
          rcases Sym2.eq_iff.mp hseq with ⟨_, hww⟩ | ⟨hyw, _⟩
          · exact hww
          · exact absurd hyw (K.ne_of_adj hw))
        right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by
          dsimp only; have hspec := Classical.choose_spec (hinc_ex a ha)
          have hseq : s(y₀, Sym2.Mem.other hspec.2.1) = (Classical.choose (hinc_ex a ha)).1 :=
            Sym2.other_spec hspec.2.1
          have heq : (⟨s(y₀, Sym2.Mem.other hspec.2.1), K.ne_of_adj (by
              have hemem := hspec.1; rw [← hseq] at hemem; exact hemem)⟩ :
              (⊤ : SimpleGraph (↥Y)).edgeSet) = Classical.choose (hinc_ex a ha) := Subtype.ext hseq
          rw [heq, ← hspec.2.2]) }

end NoYCutsetTheorem

end Papers.arxiv_2304_14172
