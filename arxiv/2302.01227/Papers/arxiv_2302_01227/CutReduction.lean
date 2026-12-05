module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.SubnetworkWitness
public import TauCeti.Combinatorics.Network.Menger.Vertex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cut-Vertex Vitality Monotonicity and Disjoint-Path Reduction (Section 6.1 & Theorem 2)

Formalizes the structural graph-reduction results of `arXiv:2302.01227v1` (Section 6.1 and
Appendix B, ):

1. **Simple underlying undirected quiver & vertex-disjoint paths (`SimpleUndirHom`,
   `HasTwoVertexDisjointUndirPaths`)**: simple loop-free undirected adjacency collapsing parallel
   or opposite-direction arcs into a `Subsingleton` edge type, and existence of two distinct
   internally vertex-disjoint undirected `i`–`k` paths (`P 0 ≠ P 1`), ruling out duplicating a
   single length-1 edge `(nil i).cons e` when `i` and `k` are adjacent.
2. **Cut-vertex, bridge-edge, and disconnected-component vitality monotonicity**: if a cut vertex
   `v` (Appendix B, Case `v ≠ i`), a bridge edge `{i, k}` (Appendix B, Case `v = i`), or an empty
   cut separates `G_i` (`i ∈ G_i`) from `G_k` (`k ∈ G_k`), then inserting `i` into any removal
   set `S` never increases `allPairsVitality` or `vitalityEffect` on `k`.
3. **Theorem 2 (`allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`)**: splitting on
   adjacency between `i` and `k`, Menger's theorem
   (`TauCeti.forall_reachableAvoiding_iff_exists_paths`) and bridge-edge separation
   (`ReachableWithout`) on `SimpleUndirHom Q` yield Theorem 2 without excluding non-cycle
   neighbors of `k`.
4. **Section 6.1 neighborhood and leaf corollaries**: if at most one undirected neighbor of `k`
   survives `S` (equivalently, more than `|N(k)| - 2` neighbors are removed), then
   `allPairsVitality (deleteVertsCap cap S) k = 0` and `vitalityEffect cap k S ≤ 0`; moreover,
   any undirected leaf `i ≠ k` (adjacent to `k` or not) lacks two distinct internally
   vertex-disjoint undirected paths to `k` and can be excluded from removal sets.

See `Papers/arxiv_2302_01227/DirectedCounterexample.lean` for `DirCounterHom` demonstrating why
Theorem 2 fails for literal directed paths.

## Main declarations

- **Simple undirected paths**: `SimpleUndirHom`, `SimpleUndirHom.symm`, `bridgeArrows`,
  `HasTwoVertexDisjointUndirPaths`, `hasTwoVertexDisjointUndirPaths_iff_pairwise_of_isEmpty`,
  `hasTwoVertexDisjointUndirPaths_iff_reachableWithout`.
- **Cut separation & Theorem 2**: `IsCutVertexSeparation`, `IsComponentSeparation`,
  `IsBridgeEdgeSeparation`, `maxFlowVal_deleteVertsCap_eq_of_cutVertex_side`,
  `maxFlowVal_eq_min_of_cutVertex`, `maxFlowVal_deleteVertsCap_eq_of_bridge_side`,
  `allPairsVitality_deleteVertsCap_insert_le_of_cutVertex`,
  `allPairsVitality_deleteVertsCap_insert_le_of_bridgeEdge`,
  `allPairsVitality_deleteVertsCap_insert_le_of_disconnected`,
  `allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`,
  `vitalityEffect_le_sdiff_singleton_of_not_two_undir_paths`.
- **Section 6.1 corollaries**: `undirNeighbors`, `mem_undirNeighbors`,
  `allPairsVitality_eq_zero_of_undirNeighbors_subsingleton`,
  `vitalityEffect_nonpos_of_card_undirNeighbors_inter_gt`,
  `not_hasTwoVertexDisjointUndirPaths_of_undirNeighbors_card_le_one`,
  `allPairsVitality_deleteVertsCap_insert_le_of_undir_leaf`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 6.1 & Appendix B):
  - Section 6.1 (lines 557–558): `undirNeighbors`,
    `allPairsVitality_eq_zero_of_undirNeighbors_subsingleton`,
    `vitalityEffect_nonpos_of_card_undirNeighbors_inter_gt`,
    `allPairsVitality_deleteVertsCap_insert_le_of_undir_leaf`.
  -  (Theorem 2, lines 563–566) &  (lines 802–816):
    `allPairsVitality_deleteVertsCap_insert_le_of_cutVertex`,
    `allPairsVitality_deleteVertsCap_insert_le_of_bridgeEdge`,
    `allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### 1. Simple Underlying Undirected Quiver and Vertex-Disjoint Paths -/

section UndirPaths

variable {V : Type u} {Q : V → V → Type v}

/-- Simple underlying undirected adjacency between distinct vertices `x ≠ y` in `Q`:
an edge exists whenever at least one directed arrow joins `x` and `y` in either direction.
Collapsed to a `Subsingleton` so parallel or opposite-direction arcs represent a single simple
undirected edge. -/
inductive SimpleUndirHom (Q : V → V → Type v) (x y : V) : Type where
  /-- Construct a simple undirected edge between distinct vertices joined in either direction. -/
  | mk (ne : x ≠ y) (edge : Nonempty (Q x y) ∨ Nonempty (Q y x)) : SimpleUndirHom Q x y

/-- Endpoint distinctness of a simple undirected edge. -/
theorem SimpleUndirHom.ne {x y : V} : SimpleUndirHom Q x y → x ≠ y
  | ⟨h, _⟩ => h

/-- Directed arrow existence underlying a simple undirected edge. -/
theorem SimpleUndirHom.edge {x y : V} :
    SimpleUndirHom Q x y → Nonempty (Q x y) ∨ Nonempty (Q y x)
  | ⟨_, h⟩ => h

/-- Simple undirected edges between any pair of vertices form a subsingleton. -/
scoped instance instSubsingletonSimpleUndirHom (Q : V → V → Type v) (x y : V) :
    Subsingleton (SimpleUndirHom Q x y) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl⟩

@[ext]
theorem SimpleUndirHom.ext {x y : V} (a b : SimpleUndirHom Q x y) : a = b :=
  Subsingleton.elim a b

/-- Decidable equality on `SimpleUndirHom Q x y` via subsingleton elimination. -/
scoped instance instDecidableEqSimpleUndirHom (Q : V → V → Type v) (x y : V) :
    DecidableEq (SimpleUndirHom Q x y) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Finite instance on `SimpleUndirHom Q x y`. -/
noncomputable scoped instance instFintypeSimpleUndirHom (Q : V → V → Type v) (x y : V) :
    Fintype (SimpleUndirHom Q x y) := by
  classical
  exact if h : x ≠ y ∧ (Nonempty (Q x y) ∨ Nonempty (Q y x)) then
    ⟨{⟨h.1, h.2⟩}, fun ⟨_, _⟩ ↦ mem_singleton.mpr rfl⟩
  else
    ⟨∅, fun e ↦ False.elim (h ⟨e.ne, e.edge⟩)⟩

/-- Reversing the orientation of a simple undirected step in `SimpleUndirHom Q`. -/
def SimpleUndirHom.symm {x y : V} (e : SimpleUndirHom Q x y) : SimpleUndirHom Q y x :=
  ⟨e.ne.symm, e.edge.symm⟩

@[simp, grind =]
theorem SimpleUndirHom.symm_symm {x y : V} (e : SimpleUndirHom Q x y) :
    e.symm.symm = e :=
  Subsingleton.elim _ _

/-- Set of simple undirected arrows joining `i` and `k` in either direction. -/
def bridgeArrows (Q : V → V → Type v) (i k : V) : Set (Σ x y, SimpleUndirHom Q x y) :=
  {a | (a.1 = i ∧ a.2.1 = k) ∨ (a.1 = k ∧ a.2.1 = i)}

@[simp, grind =]
theorem mem_bridgeArrows {i k : V} {a : Σ x y, SimpleUndirHom Q x y} :
    a ∈ bridgeArrows Q i k ↔ (a.1 = i ∧ a.2.1 = k) ∨ (a.1 = k ∧ a.2.1 = i) :=
  Iff.rfl

/-- Existence of at least two distinct internally vertex-disjoint paths between `i` and `k` in
the simple underlying undirected graph `SimpleUndirHom Q`. Requiring `P 0 ≠ P 1` rules out
duplicating a single length-1 edge when `i` and `k` are adjacent. -/
def HasTwoVertexDisjointUndirPaths (Q : V → V → Type v) (i k : V) : Prop :=
  ∃ P : Fin 2 → ArrowWalk (SimpleUndirHom Q) i k,
    (∀ r, (P r).IsPath) ∧ (P 0).InternallyDisjoint (P 1) ∧ P 0 ≠ P 1

theorem hasTwoVertexDisjointUndirPaths_iff (i k : V) :
    HasTwoVertexDisjointUndirPaths Q i k ↔
      ∃ P : Fin 2 → ArrowWalk (SimpleUndirHom Q) i k,
        (∀ r, (P r).IsPath) ∧ (P 0).InternallyDisjoint (P 1) ∧ P 0 ≠ P 1 :=
  Iff.rfl

/-- When `i ≠ k` are non-adjacent in `SimpleUndirHom Q`, having two distinct internally
vertex-disjoint paths coincides with the Menger `Pairwise InternallyDisjoint` formulation because
any path from `i` to `k` contains at least one internal vertex. -/
theorem hasTwoVertexDisjointUndirPaths_iff_pairwise_of_isEmpty {i k : V} (hik : i ≠ k)
    (hadj : IsEmpty (SimpleUndirHom Q i k)) :
    HasTwoVertexDisjointUndirPaths Q i k ↔
      ∃ P : Fin 2 → ArrowWalk (SimpleUndirHom Q) i k,
        (∀ r, (P r).IsPath) ∧ Pairwise fun r s ↦ (P r).InternallyDisjoint (P s) := by
  refine ⟨fun ⟨P, hPath, hDisj, _⟩ ↦ ⟨P, hPath, fun r s hrs ↦ ?_⟩,
    fun ⟨P, hPath, hPair⟩ ↦ ⟨P, hPath, hPair (by decide), ?_⟩⟩
  · fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact hDisj
    · exact ArrowWalk.internallyDisjoint_def.mpr fun u hu1 hu0 ↦
        ArrowWalk.internallyDisjoint_def.mp hDisj u hu0 hu1
    · exact absurd rfl hrs
  · intro hEq
    obtain ⟨v, hv, hvi, hvk⟩ := ArrowWalk.exists_mem_vertices_ne_ne hik hadj (P 0)
    have hDisj := ArrowWalk.internallyDisjoint_def.mp (hPair (by decide : (0 : Fin 2) ≠ 1))
      v hv (hEq ▸ hv)
    exact hDisj.elim hvi hvk

/-- When `i` and `k` are adjacent via `e₀ : SimpleUndirHom Q i k`, having two distinct internally
vertex-disjoint paths between `i` and `k` holds iff `k` remains reachable from `i` after removing
the single edge `{i, k}` (`bridgeArrows Q i k`). -/
theorem hasTwoVertexDisjointUndirPaths_iff_reachableWithout {i k : V}
    (e₀ : SimpleUndirHom Q i k) :
    HasTwoVertexDisjointUndirPaths Q i k ↔
      ReachableWithout (bridgeArrows Q i k) i k := by
  constructor
  · rintro ⟨P, hPath, _, hNe⟩
    by_contra hNotReach
    have hUsesEdge (r : Fin 2) : P r = (ArrowWalk.nil i).cons e₀ := by
      have hEx : ∃ a ∈ (P r).arrows, a ∈ bridgeArrows Q i k := by
        by_contra hAll
        push Not at hAll
        exact hNotReach (reachableWithout_def.mpr ⟨P r, hAll⟩)
      obtain ⟨⟨x, y, e⟩, heMem, hBr⟩ := hEx
      rcases hBr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : e = e₀ := Subsingleton.elim e e₀
        exact (hPath r).eq_cons_of_mem_arrows heMem
      · exact False.elim ((hPath r).fst_ne_of_mem_arrows heMem rfl)
    exact hNe ((hUsesEdge 0).trans (hUsesEdge 1).symm)
  · intro hReach
    obtain ⟨p₁, hp₁, hp₁Arrows⟩ := reachableWithout_iff_exists_isPath.mp hReach
    let p₀ : ArrowWalk (SimpleUndirHom Q) i k := (ArrowWalk.nil i).cons e₀
    refine ⟨fun r ↦ if r = 0 then p₀ else p₁, fun r ↦ ?_, ?_, ?_⟩
    · fin_cases r
      · simpa [p₀, ArrowWalk.isPath_def] using e₀.ne
      · simpa using hp₁
    · simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      rw [ArrowWalk.internallyDisjoint_def]
      intro v hv _
      simp only [p₀, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      exact hv
    · intro hEq
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01] at hEq
      have hMem : (⟨i, k, e₀⟩ : Σ x y, SimpleUndirHom Q x y) ∈ p₁.arrows := by
        rw [← hEq]
        simp [p₀]
      exact hp₁Arrows _ hMem (Or.inl ⟨rfl, rfl⟩)

end UndirPaths

/-! ### 2. Cut-Vertex, Bridge-Edge, and Component Vitality Monotonicity -/

section CutSeparation

variable {V : Type u} {Q : V → V → Type v}

/-- `v` is a cut vertex separating `G₁` from `G₂` in `Q`: `G₁` and `G₂` partition `V \ {v}` and
no directed arrows cross between `G₁` and `G₂` in either direction. -/
structure IsCutVertexSeparation (Q : V → V → Type v) (v : V) (G₁ G₂ : Set V) : Prop where
  union_eq : G₁ ∪ G₂ = ({v} : Set V)ᶜ
  disjoint : Disjoint G₁ G₂
  no_arrow_left_right : ∀ x ∈ G₁, ∀ y ∈ G₂, IsEmpty (Q x y)
  no_arrow_right_left : ∀ x ∈ G₂, ∀ y ∈ G₁, IsEmpty (Q x y)

/-- `G₁` and `G₂` partition `V` into disconnected vertex sets with no crossing arrows in either
direction. -/
structure IsComponentSeparation (Q : V → V → Type v) (G₁ G₂ : Set V) : Prop where
  union_eq : G₁ ∪ G₂ = Set.univ
  disjoint : Disjoint G₁ G₂
  no_arrow_left_right : ∀ x ∈ G₁, ∀ y ∈ G₂, IsEmpty (Q x y)
  no_arrow_right_left : ∀ x ∈ G₂, ∀ y ∈ G₁, IsEmpty (Q x y)

/-- `{i, k}` is a bridge edge separating `G_i` (`i ∈ G_i`) from `G_k` (`k ∈ G_k`) in `Q`:
`G_i` and `G_k` partition `V`, and every arrow crossing between `G_i` and `G_k` in either direction
has endpoints `{i, k}`. Models Case `v = i` of Appendix B. -/
structure IsBridgeEdgeSeparation (Q : V → V → Type v) (i k : V) (G_i G_k : Set V) : Prop where
  mem_left : i ∈ G_i
  mem_right : k ∈ G_k
  union_eq : G_i ∪ G_k = Set.univ
  disjoint : Disjoint G_i G_k
  crossing_left_right : ∀ x ∈ G_i, ∀ y ∈ G_k, Q x y → x = i ∧ y = k
  crossing_right_left : ∀ x ∈ G_k, ∀ y ∈ G_i, Q x y → x = k ∧ y = i

private lemma IsCutVertexSeparation.symm {v : V} {G₁ G₂ : Set V}
    (h : IsCutVertexSeparation Q v G₁ G₂) : IsCutVertexSeparation Q v G₂ G₁ where
  union_eq := by rw [Set.union_comm, h.union_eq]
  disjoint := h.disjoint.symm
  no_arrow_left_right := h.no_arrow_right_left
  no_arrow_right_left := h.no_arrow_left_right

private lemma IsCutVertexSeparation.notMem_left {v : V} {G₁ G₂ : Set V}
    (h : IsCutVertexSeparation Q v G₁ G₂) : v ∉ G₁ := by
  intro hv
  have : v ∈ ({v} : Set V)ᶜ := h.union_eq ▸ Set.mem_union_left G₂ hv
  exact this (Set.mem_singleton v)

private lemma IsCutVertexSeparation.notMem_right {v : V} {G₁ G₂ : Set V}
    (h : IsCutVertexSeparation Q v G₁ G₂) : v ∉ G₂ :=
  h.symm.notMem_left

private lemma IsCutVertexSeparation.mem_cases {v : V} {G₁ G₂ : Set V}
    (h : IsCutVertexSeparation Q v G₁ G₂) (x : V) :
    x = v ∨ x ∈ G₁ ∨ x ∈ G₂ := by
  by_cases hxv : x = v
  · exact Or.inl hxv
  · have hx : x ∈ G₁ ∪ G₂ := h.union_eq.symm ▸ (Set.mem_compl_singleton_iff.mpr hxv)
    exact Or.inr hx

private lemma IsComponentSeparation.symm {G₁ G₂ : Set V}
    (h : IsComponentSeparation Q G₁ G₂) : IsComponentSeparation Q G₂ G₁ where
  union_eq := by rw [Set.union_comm, h.union_eq]
  disjoint := h.disjoint.symm
  no_arrow_left_right := h.no_arrow_right_left
  no_arrow_right_left := h.no_arrow_left_right

private lemma IsComponentSeparation.mem_cases {G₁ G₂ : Set V}
    (h : IsComponentSeparation Q G₁ G₂) (x : V) :
    x ∈ G₁ ∨ x ∈ G₂ := by
  have hx : x ∈ G₁ ∪ G₂ := h.union_eq.symm ▸ Set.mem_univ x
  exact hx

private lemma IsBridgeEdgeSeparation.symm {i k : V} {G_i G_k : Set V}
    (h : IsBridgeEdgeSeparation Q i k G_i G_k) : IsBridgeEdgeSeparation Q k i G_k G_i where
  mem_left := h.mem_right
  mem_right := h.mem_left
  union_eq := by rw [Set.union_comm, h.union_eq]
  disjoint := h.disjoint.symm
  crossing_left_right := h.crossing_right_left
  crossing_right_left := h.crossing_left_right

private lemma IsBridgeEdgeSeparation.mem_cases {i k : V} {G_i G_k : Set V}
    (h : IsBridgeEdgeSeparation Q i k G_i G_k) (x : V) :
    x ∈ G_i ∨ x ∈ G_k := by
  have hx : x ∈ G_i ∪ G_k := h.union_eq.symm ▸ Set.mem_univ x
  exact hx

variable {K : Type w} [Fintype V] [∀ x y, Fintype (Q x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Side-isolation across a cut vertex**: if `v` separates `G₁` from `G₂`, `s, t ∈ insert v G₁`,
and `k ∈ G₂`, deleting `{k}` leaves `maxFlowVal c s t` unchanged. -/
theorem maxFlowVal_deleteVertsCap_eq_of_cutVertex_side {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {G₁ G₂ : Set V} (hSep : IsCutVertexSeparation Q v G₁ G₂)
    {s t k : V} (hs : s ∈ insert v G₁) (ht : t ∈ insert v G₁) (hk : k ∈ G₂) :
    maxFlowVal (deleteVertsCap c {k}) s t = maxFlowVal c s t := by
  classical
  refine le_antisymm
    (maxFlowVal_mono (deleteVertsCap_nonneg hc {k}) (deleteVertsCap_le hc {k}) s t) ?_
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨C, hsC, htC, hC⟩ :=
      exists_cut_arrowSum_eq_maxFlowVal hst (deleteVertsCap_nonneg hc {k})
    let B : Finset V := univ.filter (· ∈ G₂)
    let C' : Finset V := if v ∈ C then C ∪ B else C \ B
    have hsNotB : s ∉ B := by
      simp only [B, mem_filter, mem_univ, true_and]
      rcases Set.mem_insert_iff.mp hs with rfl | hs1
      · exact hSep.notMem_right
      · exact Set.disjoint_left.mp hSep.disjoint hs1
    have htNotB : t ∉ B := by
      simp only [B, mem_filter, mem_univ, true_and]
      rcases Set.mem_insert_iff.mp ht with rfl | ht1
      · exact hSep.notMem_right
      · exact Set.disjoint_left.mp hSep.disjoint ht1
    have hsC' : s ∈ C' := by
      dsimp only [C']
      split_ifs <;> simp [hsC, hsNotB]
    have htC' : t ∉ C' := by
      dsimp only [C']
      split_ifs <;> simp [htC, htNotB]
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum (deleteVertsCap c {k}) C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      split_ifs with hxy' hxy
      · have hxNotG₂ : x ∉ G₂ := by
          intro hx2
          have hxB : x ∈ B := by simp [B, hx2]
          by_cases hvC : v ∈ C
          · have hyNotB : y ∉ B := fun hyB ↦ mem_compl.mp hxy'.2 (by simp [C', hvC, hyB])
            rcases hSep.mem_cases y with hyv | hy1 | hy2
            · exact mem_compl.mp hxy'.2 (by simp [C', hvC, hyv])
            · exact (hSep.no_arrow_right_left x hx2 y hy1).false e
            · exact hyNotB (by simp [B, hy2])
          · have : x ∉ C' := by simp [C', hvC, hxB]
            exact this hxy'.1
        have hxNeK : x ≠ k := fun h ↦ hxNotG₂ (h ▸ hk)
        have hyNotG₂ : y ∉ G₂ := by
          intro hy2
          have hyB : y ∈ B := by simp [B, hy2]
          by_cases hvC : v ∈ C
          · exact mem_compl.mp hxy'.2 (by simp [C', hvC, hyB])
          · rcases hSep.mem_cases x with hxv | hx1 | hx2
            · have hxIn := hxy'.1
              simp only [C', hvC, ↓reduceIte, mem_sdiff] at hxIn
              exact hvC (hxv ▸ hxIn.1)
            · exact (hSep.no_arrow_left_right x hx1 y hy2).false e
            · have hxB : x ∈ B := by simp [B, hx2]
              exact (by simp [C', hvC, hxB] : x ∉ C') hxy'.1
        have hyNeK : y ≠ k := fun h ↦ hyNotG₂ (h ▸ hk)
        rw [deleteVertsCap_apply_of_notMem c (by simp [hxNeK]) (by simp [hyNeK]) e]
      · exfalso
        apply hxy
        have hxB : x ∉ B := by
          intro hxB
          have hx2 : x ∈ G₂ := (mem_filter.mp hxB).2
          by_cases hvC : v ∈ C
          · have hyNotB : y ∉ B := fun hyB ↦ mem_compl.mp hxy'.2 (by simp [C', hvC, hyB])
            rcases hSep.mem_cases y with hyv | hy1 | hy2
            · exact mem_compl.mp hxy'.2 (by simp [C', hvC, hyv])
            · exact (hSep.no_arrow_right_left x hx2 y hy1).false e
            · exact hyNotB (by simp [B, hy2])
          · have : x ∉ C' := by simp [C', hvC, hxB]
            exact this hxy'.1
        have hyB : y ∉ B := by
          intro hyB
          have hy2 : y ∈ G₂ := (mem_filter.mp hyB).2
          by_cases hvC : v ∈ C
          · exact mem_compl.mp hxy'.2 (by simp [C', hvC, hyB])
          · rcases hSep.mem_cases x with hxv | hx1 | hx2
            · have hxIn := hxy'.1
              simp only [C', hvC, ↓reduceIte, mem_sdiff] at hxIn
              exact hvC (hxv ▸ hxIn.1)
            · exact (hSep.no_arrow_left_right x hx1 y hy2).false e
            · have hxB : x ∈ B := by simp [B, hx2]
              exact (by simp [C', hvC, hxB] : x ∉ C') hxy'.1
        have hxC : x ∈ C := by
          have hxIn := hxy'.1
          dsimp only [C'] at hxIn
          split_ifs at hxIn <;> simp_all
        have hyNotC : y ∉ C := by
          intro hyC
          have hyIn : y ∈ C' := by
            dsimp only [C']
            split_ifs <;> simp [hyC, hyB]
          exact mem_compl.mp hxy'.2 hyIn
        exact ⟨hxC, mem_compl.mpr hyNotC⟩
      · exact deleteVertsCap_nonneg hc {k} x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum (deleteVertsCap c {k}) C Cᶜ := hCutLe
      _ = maxFlowVal (deleteVertsCap c {k}) s t := hC.symm

/-- **Bottleneck decomposition across a cut vertex**: if `v` separates `G₁` (`s ∈ G₁`) from
`G₂` (`t ∈ G₂`), then `maxFlowVal c s t = min (maxFlowVal c s v) (maxFlowVal c v t)`. -/
theorem maxFlowVal_eq_min_of_cutVertex {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {G₁ G₂ : Set V} (hSep : IsCutVertexSeparation Q v G₁ G₂)
    {s t : V} (hs : s ∈ G₁) (ht : t ∈ G₂) :
    maxFlowVal c s t = min (maxFlowVal c s v) (maxFlowVal c v t) := by
  classical
  have hsv : s ≠ v := fun h ↦ hSep.notMem_left (h ▸ hs)
  have hvt : v ≠ t := fun h ↦ hSep.notMem_right (h.symm ▸ ht)
  have hst : s ≠ t := fun h ↦ Set.disjoint_left.mp hSep.disjoint hs (h ▸ ht)
  refine le_antisymm (le_min ?_ ?_) ?_
  · obtain ⟨C, hsC, hvC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hsv hc
    let B : Finset V := univ.filter (· ∈ G₂)
    let C' : Finset V := C \ B
    have hsNotB : s ∉ B := by
      simp only [B, mem_filter, mem_univ, true_and]
      exact Set.disjoint_left.mp hSep.disjoint hs
    have htB : t ∈ B := by simp [B, ht]
    have hsC' : s ∈ C' := mem_sdiff.mpr ⟨hsC, hsNotB⟩
    have htC' : t ∉ C' := fun h ↦ (mem_sdiff.mp h).2 htB
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum c C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      split_ifs with hxy' hxy
      · exact le_rfl
      · exfalso
        apply hxy
        obtain ⟨hxC, hxNotB⟩ := mem_sdiff.mp hxy'.1
        have hxNotG₂ : x ∉ G₂ := fun hx2 ↦ hxNotB (by simp [B, hx2])
        have hyNotG₂ : y ∉ G₂ := by
          intro hy2
          rcases hSep.mem_cases x with hxv | hx1 | hx2
          · exact hvC (hxv ▸ hxC)
          · exact (hSep.no_arrow_left_right x hx1 y hy2).false e
          · exact hxNotG₂ hx2
        have hyNotB : y ∉ B := fun hyB ↦ hyNotG₂ (mem_filter.mp hyB).2
        have hyNotC : y ∉ C := fun hyC ↦ mem_compl.mp hxy'.2 (mem_sdiff.mpr ⟨hyC, hyNotB⟩)
        exact ⟨hxC, mem_compl.mpr hyNotC⟩
      · exact hc x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum c C Cᶜ := hCutLe
      _ = maxFlowVal c s v := hC.symm
  · obtain ⟨C, hvC, htC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hvt hc
    let A : Finset V := univ.filter (· ∈ G₁)
    let C' : Finset V := C ∪ A
    have hsA : s ∈ A := by simp [A, hs]
    have htNotA : t ∉ A := by
      simp only [A, mem_filter, mem_univ, true_and]
      exact Set.disjoint_right.mp hSep.disjoint ht
    have hsC' : s ∈ C' := mem_union.mpr (Or.inr hsA)
    have htC' : t ∉ C' := fun h ↦ (mem_union.mp h).elim htC htNotA
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum c C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      split_ifs with hxy' hxy
      · exact le_rfl
      · exfalso
        apply hxy
        have hyNotC : y ∉ C := fun hyC ↦ mem_compl.mp hxy'.2 (mem_union.mpr (Or.inl hyC))
        have hyNotA : y ∉ A := fun hyA ↦ mem_compl.mp hxy'.2 (mem_union.mpr (Or.inr hyA))
        have hyNotG₁ : y ∉ G₁ := fun hy1 ↦ hyNotA (by simp [A, hy1])
        have hxNotG₁ : x ∉ G₁ := by
          intro hx1
          rcases hSep.mem_cases y with hyv | hy1 | hy2
          · exact hyNotC (hyv ▸ hvC)
          · exact hyNotG₁ hy1
          · exact (hSep.no_arrow_left_right x hx1 y hy2).false e
        have hxNotA : x ∉ A := fun hxA ↦ hxNotG₁ (mem_filter.mp hxA).2
        have hxC : x ∈ C := (mem_union.mp hxy'.1).resolve_right hxNotA
        exact ⟨hxC, mem_compl.mpr hyNotC⟩
      · exact hc x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum c C Cᶜ := hCutLe
      _ = maxFlowVal c v t := hC.symm
  · obtain ⟨C, hsC, htC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hc
    by_cases hvC : v ∈ C
    · calc
        min (maxFlowVal c s v) (maxFlowVal c v t) ≤ maxFlowVal c v t := min_le_right _ _
        _ ≤ arrowSum c C Cᶜ := maxFlowVal_le_arrowSum hc hvC htC
        _ = maxFlowVal c s t := hC.symm
    · calc
        min (maxFlowVal c s v) (maxFlowVal c v t) ≤ maxFlowVal c s v := min_le_left _ _
        _ ≤ arrowSum c C Cᶜ := maxFlowVal_le_arrowSum hc hsC hvC
        _ = maxFlowVal c s t := hC.symm

private lemma min_sub_min_le_of_le {a₀ a₁ b₀ b₁ : K} (ha : a₁ ≤ a₀) (hb : b₁ ≤ b₀) :
    min a₁ b₀ - min a₁ b₁ ≤ min a₀ b₀ - min a₀ b₁ := by
  by_cases ha₀b₁ : a₀ ≤ b₁
  · have h1 : a₁ ≤ b₁ := ha.trans ha₀b₁
    have h2 : a₁ ≤ b₀ := h1.trans hb
    have h3 : a₀ ≤ b₀ := ha₀b₁.trans hb
    rw [min_eq_left h2, min_eq_left h1, min_eq_left h3, min_eq_left ha₀b₁, sub_self, sub_self]
  · push Not at ha₀b₁
    rw [min_eq_right ha₀b₁.le]
    by_cases ha₁b₁ : a₁ ≤ b₁
    · have h2 : a₁ ≤ b₀ := ha₁b₁.trans hb
      rw [min_eq_left h2, min_eq_left ha₁b₁, sub_self, sub_nonneg]
      exact le_min ha₀b₁.le hb
    · push Not at ha₁b₁
      rw [min_eq_right ha₁b₁.le]
      exact sub_le_sub_right (min_le_min_right b₀ ha) b₁

omit [Fintype V] [∀ x y, Fintype (Q x y)] [LinearOrder K] [IsOrderedAddMonoid K] in
private lemma deleteVertsCap_insert_eq (cap : Assignment Q K) (i : V) (S : Set V) :
    deleteVertsCap cap (insert i S) = deleteVertsCap (deleteVertsCap cap S) {i} := by
  rw [deleteVertsCap_deleteVertsCap, Set.union_singleton]

/-- **Pairwise cut-vertex vitality monotonicity**: if a cut vertex `v` separates `G_i` (`i ∈ G_i`)
from `G_k` (`k ∈ G_k`) with no crossing arrows in either direction, then inserting `i` into `S`
never increases `pairVitality` on any pair `(s, t)`. -/
theorem pairVitality_deleteVertsCap_insert_le_of_cutVertex {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v i k : V} {G_i G_k : Set V}
    (hSep : IsCutVertexSeparation Q v G_i G_k) (hi : i ∈ G_i) (hk : k ∈ G_k)
    (S : Set V) (s t : V) :
    pairVitality (deleteVertsCap cap (insert i S)) k s t ≤
      pairVitality (deleteVertsCap cap S) k s t := by
  classical
  let c₀ := deleteVertsCap cap S
  let c₁ := deleteVertsCap cap (insert i S)
  have hc₀ : 0 ≤ c₀ := deleteVertsCap_nonneg hcap S
  have hc₁ : 0 ≤ c₁ := deleteVertsCap_nonneg hcap (insert i S)
  have hc₁Eq : c₁ = deleteVertsCap c₀ {i} := deleteVertsCap_insert_eq cap i S
  have hc₁Le : c₁ ≤ c₀ := hc₁Eq ▸ deleteVertsCap_le hc₀ {i}
  change pairVitality c₁ k s t ≤ pairVitality c₀ k s t
  have hSide (x : V) : x ∈ insert v G_i ∨ x ∈ insert v G_k := by
    rcases hSep.mem_cases x with hxv | hx1 | hx2
    · exact Or.inl (hxv ▸ Set.mem_insert v G_i)
    · exact Or.inl (Set.mem_insert_of_mem v hx1)
    · exact Or.inr (Set.mem_insert_of_mem v hx2)
  rcases hSide s with hsI | hsK <;> rcases hSide t with htI | htK
  · rw [pairVitality_def, pairVitality_def,
      maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₁ hSep hsI htI hk,
      maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep hsI htI hk,
      sub_self, sub_self]
  · by_cases hsv : s = v
    · have hsK' : s ∈ insert v G_k := hsv ▸ Set.mem_insert v G_k
      rw [pairVitality_def, pairVitality_def, hc₁Eq,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep.symm hsK' htK hi,
        deleteVertsCap_comm,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side (deleteVertsCap_nonneg hc₀ {k})
          hSep.symm hsK' htK hi]
    · by_cases htv : t = v
      · have htI' : t ∈ insert v G_i := htv ▸ Set.mem_insert v G_i
        rw [pairVitality_def, pairVitality_def,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₁ hSep hsI htI' hk,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep hsI htI' hk,
          sub_self, sub_self]
      · have hs1 : s ∈ G_i := (Set.mem_insert_iff.mp hsI).resolve_left hsv
        have ht2 : t ∈ G_k := (Set.mem_insert_iff.mp htK).resolve_left htv
        have hvI : v ∈ insert v G_i := Set.mem_insert v G_i
        have hvK : v ∈ insert v G_k := Set.mem_insert v G_k
        rw [pairVitality_def, pairVitality_def,
          maxFlowVal_eq_min_of_cutVertex hc₁ hSep hs1 ht2,
          maxFlowVal_eq_min_of_cutVertex (deleteVertsCap_nonneg hc₁ {k}) hSep hs1 ht2,
          maxFlowVal_eq_min_of_cutVertex hc₀ hSep hs1 ht2,
          maxFlowVal_eq_min_of_cutVertex (deleteVertsCap_nonneg hc₀ {k}) hSep hs1 ht2,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₁ hSep hsI hvI hk,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep hsI hvI hk]
        have hvt1 : maxFlowVal c₁ v t = maxFlowVal c₀ v t := by
          rw [hc₁Eq]
          exact maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep.symm hvK htK hi
        have hvt2 : maxFlowVal (deleteVertsCap c₁ {k}) v t =
            maxFlowVal (deleteVertsCap c₀ {k}) v t := by
          rw [hc₁Eq, deleteVertsCap_comm]
          exact maxFlowVal_deleteVertsCap_eq_of_cutVertex_side (deleteVertsCap_nonneg hc₀ {k})
            hSep.symm hvK htK hi
        rw [hvt1, hvt2]
        exact min_sub_min_le_of_le (maxFlowVal_mono hc₁ hc₁Le s v)
          (maxFlowVal_mono (deleteVertsCap_nonneg hc₀ {k}) (deleteVertsCap_le hc₀ {k}) v t)
  · by_cases hsv : s = v
    · have hsI' : s ∈ insert v G_i := hsv ▸ Set.mem_insert v G_i
      rw [pairVitality_def, pairVitality_def,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₁ hSep hsI' htI hk,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep hsI' htI hk,
        sub_self, sub_self]
    · by_cases htv : t = v
      · have htK' : t ∈ insert v G_k := htv ▸ Set.mem_insert v G_k
        rw [pairVitality_def, pairVitality_def, hc₁Eq,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep.symm hsK htK' hi,
          deleteVertsCap_comm,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side (deleteVertsCap_nonneg hc₀ {k})
            hSep.symm hsK htK' hi]
      · have hs2 : s ∈ G_k := (Set.mem_insert_iff.mp hsK).resolve_left hsv
        have ht1 : t ∈ G_i := (Set.mem_insert_iff.mp htI).resolve_left htv
        have hvI : v ∈ insert v G_i := Set.mem_insert v G_i
        have hvK : v ∈ insert v G_k := Set.mem_insert v G_k
        rw [pairVitality_def, pairVitality_def,
          maxFlowVal_eq_min_of_cutVertex hc₁ hSep.symm hs2 ht1,
          maxFlowVal_eq_min_of_cutVertex (deleteVertsCap_nonneg hc₁ {k}) hSep.symm hs2 ht1,
          maxFlowVal_eq_min_of_cutVertex hc₀ hSep.symm hs2 ht1,
          maxFlowVal_eq_min_of_cutVertex (deleteVertsCap_nonneg hc₀ {k}) hSep.symm hs2 ht1,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₁ hSep hvI htI hk,
          maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep hvI htI hk]
        have hsv1 : maxFlowVal c₁ s v = maxFlowVal c₀ s v := by
          rw [hc₁Eq]
          exact maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep.symm hsK hvK hi
        have hsv2 : maxFlowVal (deleteVertsCap c₁ {k}) s v =
            maxFlowVal (deleteVertsCap c₀ {k}) s v := by
          rw [hc₁Eq, deleteVertsCap_comm]
          exact maxFlowVal_deleteVertsCap_eq_of_cutVertex_side (deleteVertsCap_nonneg hc₀ {k})
            hSep.symm hsK hvK hi
        rw [hsv1, hsv2, min_comm (maxFlowVal c₀ s v),
          min_comm (maxFlowVal (deleteVertsCap c₀ {k}) s v),
          min_comm (maxFlowVal c₀ s v),
          min_comm (maxFlowVal (deleteVertsCap c₀ {k}) s v)]
        exact min_sub_min_le_of_le (maxFlowVal_mono hc₁ hc₁Le v t)
          (maxFlowVal_mono (deleteVertsCap_nonneg hc₀ {k}) (deleteVertsCap_le hc₀ {k}) s v)
  · rw [pairVitality_def, pairVitality_def, hc₁Eq,
      maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hc₀ hSep.symm hsK htK hi,
      deleteVertsCap_comm,
      maxFlowVal_deleteVertsCap_eq_of_cutVertex_side (deleteVertsCap_nonneg hc₀ {k})
        hSep.symm hsK htK hi]

/-- **Cut-vertex vitality monotonicity** (`arXiv:2302.01227v1`, Appendix B,
): if a cut vertex `v` separates `G_i` (`i ∈ G_i`) from `G_k`
(`k ∈ G_k`) with no crossing arrows in either direction, then inserting `i` into `S` never
increases `allPairsVitality` on `k`. -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_cutVertex {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v i k : V} {G_i G_k : Set V}
    (hSep : IsCutVertexSeparation Q v G_i G_k) (hi : i ∈ G_i) (hk : k ∈ G_k) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k := by
  classical
  rw [allPairsVitality_eq_sum_erase, allPairsVitality_eq_sum_erase]
  exact sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
    pairVitality_deleteVertsCap_insert_le_of_cutVertex hcap hSep hi hk S s t

/-- **Weighted cut-vertex vitality monotonicity**: for arbitrary vertex weights `w : V → ℕ`,
inserting a vertex `i` separated from `k` by a cut vertex `v` never increases
`weightedAllPairsVitality`. -/
theorem weightedAllPairsVitality_deleteVertsCap_insert_le_of_cutVertex {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v i k : V} {G_i G_k : Set V}
    (hSep : IsCutVertexSeparation Q v G_i G_k) (hi : i ∈ G_i) (hk : k ∈ G_k)
    (w : V → ℕ) (S : Set V) :
    weightedAllPairsVitality (deleteVertsCap cap (insert i S)) w k ≤
      weightedAllPairsVitality (deleteVertsCap cap S) w k := by
  classical
  rw [weightedAllPairsVitality_eq_sum, weightedAllPairsVitality_eq_sum]
  exact sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
    nsmul_le_nsmul_right
      (pairVitality_deleteVertsCap_insert_le_of_cutVertex hcap hSep hi hk S s t) (w s * w t)

/-- **Side-isolation across a bridge edge**: if `{i, k}` separates `G_i` from `G_k` and
`s, t ∈ G_k`, deleting `{i}` leaves `maxFlowVal c s t` unchanged. -/
theorem maxFlowVal_deleteVertsCap_eq_of_bridge_side {c : Assignment Q K} (hc : 0 ≤ c)
    {i k : V} {G_i G_k : Set V} (hSep : IsBridgeEdgeSeparation Q i k G_i G_k)
    {s t : V} (hs : s ∈ G_k) (ht : t ∈ G_k) :
    maxFlowVal (deleteVertsCap c {i}) s t = maxFlowVal c s t := by
  classical
  refine le_antisymm
    (maxFlowVal_mono (deleteVertsCap_nonneg hc {i}) (deleteVertsCap_le hc {i}) s t) ?_
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨C, hsC, htC, hC⟩ :=
      exists_cut_arrowSum_eq_maxFlowVal hst (deleteVertsCap_nonneg hc {i})
    let A : Finset V := univ.filter (· ∈ G_i)
    let C' : Finset V := if k ∈ C then C ∪ A else C \ A
    have hsNotA : s ∉ A := by
      simp only [A, mem_filter, mem_univ, true_and]
      exact Set.disjoint_right.mp hSep.disjoint hs
    have htNotA : t ∉ A := by
      simp only [A, mem_filter, mem_univ, true_and]
      exact Set.disjoint_right.mp hSep.disjoint ht
    have hsC' : s ∈ C' := by
      dsimp only [C']
      split_ifs <;> simp [hsC, hsNotA]
    have htC' : t ∉ C' := by
      dsimp only [C']
      split_ifs <;> simp [htC, htNotA]
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum (deleteVertsCap c {i}) C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      have hStep : x ∈ C' ∧ y ∉ C' → x ∈ C ∧ y ∉ C ∧ x ≠ i ∧ y ≠ i := by
        rintro ⟨hxC', hyC'⟩
        have hxNotG₁ : x ∉ G_i := by
          intro hx1
          have hxA : x ∈ A := by simp [A, hx1]
          by_cases hkC : k ∈ C
          · have hyNotA : y ∉ A := fun hyA ↦ hyC' (by simp [C', hkC, hyA])
            have hy2 : y ∈ G_k :=
              (hSep.mem_cases y).resolve_left fun hy1 ↦ hyNotA (by simp [A, hy1])
            obtain ⟨_, rfl⟩ := hSep.crossing_left_right x hx1 y hy2 e
            exact hyC' (by simp [C', hkC])
          · exact (by simp [C', hkC, hxA] : x ∉ C') hxC'
        have hx2 : x ∈ G_k := (hSep.mem_cases x).resolve_left hxNotG₁
        have hxNotA : x ∉ A := by
          simp only [A, mem_filter, mem_univ, true_and]
          exact hxNotG₁
        have hxC : x ∈ C := by
          dsimp only [C'] at hxC'
          split_ifs at hxC' <;> simp_all
        have hyNotG₁ : y ∉ G_i := by
          intro hy1
          have hyA : y ∈ A := by simp [A, hy1]
          by_cases hkC : k ∈ C
          · exact hyC' (by simp [C', hkC, hyA])
          · obtain ⟨rfl, _⟩ := hSep.crossing_right_left x hx2 y hy1 e
            exact hkC hxC
        have hyNotA : y ∉ A := by
          simp only [A, mem_filter, mem_univ, true_and]
          exact hyNotG₁
        have hyC : y ∉ C := fun hyInC ↦ hyC' (by
          dsimp only [C']
          split_ifs <;> simp [hyInC, hyNotA])
        exact ⟨hxC, hyC, fun h ↦ hxNotG₁ (h ▸ hSep.mem_left),
          fun h ↦ hyNotG₁ (h ▸ hSep.mem_left)⟩
      split_ifs with hxy' hxy
      · obtain ⟨_, _, hxi, hyi⟩ := hStep ⟨hxy'.1, mem_compl.mp hxy'.2⟩
        rw [deleteVertsCap_apply_of_notMem c (by simp [hxi]) (by simp [hyi]) e]
      · obtain ⟨hxC, hyC, _⟩ := hStep ⟨hxy'.1, mem_compl.mp hxy'.2⟩
        exact False.elim (hxy ⟨hxC, mem_compl.mpr hyC⟩)
      · exact deleteVertsCap_nonneg hc {i} x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum (deleteVertsCap c {i}) C Cᶜ := hCutLe
      _ = maxFlowVal (deleteVertsCap c {i}) s t := hC.symm

private lemma pairVitality_le_of_maxFlowVal_eq_zero {c₁ c₀ : Assignment Q K}
    (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) {k s t : V} (hZ₁ : maxFlowVal c₁ s t = 0) :
    pairVitality c₁ k s t ≤ pairVitality c₀ k s t := by
  have hZ₂ : maxFlowVal (deleteVertsCap c₁ {k}) s t = 0 :=
    le_antisymm
      ((maxFlowVal_mono (deleteVertsCap_nonneg hc₁ {k}) (deleteVertsCap_le hc₁ {k}) s t).trans
        hZ₁.le)
      (maxFlowVal_nonneg _ s t)
  rw [pairVitality_def, hZ₁, hZ₂, sub_self]
  exact pairVitality_nonneg hc₀ k s t

private lemma maxFlowVal_deleteVertsCap_insert_eq_zero_of_bridge {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v : V} {A B : Set V} (hDisj : Disjoint A B)
    (hCases : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hCross : ∀ x ∈ A, ∀ y ∈ B, Q x y → x = v ∨ y = v)
    {s t : V} (hs : s ∈ A) (ht : t ∈ B) (S : Set V) :
    maxFlowVal (deleteVertsCap cap (insert v S)) s t = 0 := by
  classical
  refine le_antisymm ?_ (maxFlowVal_nonneg _ s t)
  let FA : Finset V := univ.filter (· ∈ A)
  have hsFA : s ∈ FA := by simp [FA, hs]
  have htFA : t ∉ FA := by
    simp only [FA, mem_filter, mem_univ, true_and]
    exact Set.disjoint_right.mp hDisj ht
  calc
    maxFlowVal (deleteVertsCap cap (insert v S)) s t
        ≤ arrowSum (deleteVertsCap cap (insert v S)) FA FAᶜ :=
      maxFlowVal_le_arrowSum (deleteVertsCap_nonneg hcap (insert v S)) hsFA htFA
    _ = 0 := by
      rw [arrowSum_def]
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ sum_eq_zero fun e _ ↦ ?_
      have hxA : x ∈ A := (mem_filter.mp hx).2
      have hyB : y ∈ B := (hCases y).resolve_left fun hyA ↦ mem_compl.mp hy (by simp [FA, hyA])
      rcases hCross x hxA y hyB e with rfl | rfl
      · exact deleteVertsCap_apply_of_mem_left cap (Set.mem_insert x S) e
      · exact deleteVertsCap_apply_of_mem_right cap (Set.mem_insert y S) e

/-- **Pairwise bridge-edge vitality monotonicity** (`arXiv:2302.01227v1`, Appendix B, Case `v = i`
at ): if `{i, k}` is a bridge separating `G_i` (`i ∈ G_i`) from
`G_k` (`k ∈ G_k`), inserting `i` into `S` never increases `pairVitality` on any pair `(s, t)`. -/
theorem pairVitality_deleteVertsCap_insert_le_of_bridgeEdge {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {i k : V} {G_i G_k : Set V}
    (hSep : IsBridgeEdgeSeparation Q i k G_i G_k) (S : Set V) (s t : V) :
    pairVitality (deleteVertsCap cap (insert i S)) k s t ≤
      pairVitality (deleteVertsCap cap S) k s t := by
  classical
  have hc₀ : 0 ≤ deleteVertsCap cap S := deleteVertsCap_nonneg hcap S
  have hc₁ : 0 ≤ deleteVertsCap cap (insert i S) := deleteVertsCap_nonneg hcap (insert i S)
  rcases hSep.mem_cases s with hs1 | hs2 <;> rcases hSep.mem_cases t with ht1 | ht2
  · rw [pairVitality_def, pairVitality_def,
      maxFlowVal_deleteVertsCap_eq_of_bridge_side hc₁ hSep.symm hs1 ht1,
      maxFlowVal_deleteVertsCap_eq_of_bridge_side hc₀ hSep.symm hs1 ht1,
      sub_self, sub_self]
  · refine pairVitality_le_of_maxFlowVal_eq_zero hc₁ hc₀ ?_
    exact maxFlowVal_deleteVertsCap_insert_eq_zero_of_bridge hcap hSep.disjoint hSep.mem_cases
      (fun x hx y hy e ↦ Or.inl (hSep.crossing_left_right x hx y hy e).1) hs1 ht2 S
  · refine pairVitality_le_of_maxFlowVal_eq_zero hc₁ hc₀ ?_
    exact maxFlowVal_deleteVertsCap_insert_eq_zero_of_bridge hcap hSep.disjoint.symm
      hSep.symm.mem_cases
      (fun x hx y hy e ↦ Or.inr (hSep.crossing_right_left x hx y hy e).2) hs2 ht1 S
  · rw [pairVitality_def, pairVitality_def, deleteVertsCap_insert_eq,
      maxFlowVal_deleteVertsCap_eq_of_bridge_side hc₀ hSep hs2 ht2,
      deleteVertsCap_comm,
      maxFlowVal_deleteVertsCap_eq_of_bridge_side (deleteVertsCap_nonneg hc₀ {k}) hSep hs2 ht2]

/-- **Bridge-edge vitality monotonicity** (`arXiv:2302.01227v1`, Appendix B, Case `v = i` at
): if `{i, k}` separates `G_i` (`i ∈ G_i`) from `G_k` (`k ∈ G_k`),
inserting `i` into `S` never increases `allPairsVitality` on `k`. -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_bridgeEdge {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {i k : V} {G_i G_k : Set V}
    (hSep : IsBridgeEdgeSeparation Q i k G_i G_k) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k := by
  classical
  rw [allPairsVitality_eq_sum_erase, allPairsVitality_eq_sum_erase]
  exact sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
    pairVitality_deleteVertsCap_insert_le_of_bridgeEdge hcap hSep S s t

private lemma maxFlowVal_deleteVertsCap_eq_of_component_side {c : Assignment Q K} (hc : 0 ≤ c)
    {A B : Set V} (hAB : IsComponentSeparation Q A B)
    {s t u : V} (hs : s ∈ A) (ht : t ∈ A) (hu : u ∈ B) :
    maxFlowVal (deleteVertsCap c {u}) s t = maxFlowVal c s t := by
  classical
  refine le_antisymm
    (maxFlowVal_mono (deleteVertsCap_nonneg hc {u}) (deleteVertsCap_le hc {u}) s t) ?_
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨C, hsC, htC, hC⟩ :=
      exists_cut_arrowSum_eq_maxFlowVal hst (deleteVertsCap_nonneg hc {u})
    let C' : Finset V := C \ univ.filter (· ∈ B)
    have hsNotB : s ∉ univ.filter (· ∈ B) := by
      simp only [mem_filter, mem_univ, true_and]
      exact Set.disjoint_left.mp hAB.disjoint hs
    have htNotB : t ∉ univ.filter (· ∈ B) := by
      simp only [mem_filter, mem_univ, true_and]
      exact Set.disjoint_left.mp hAB.disjoint ht
    have hsC' : s ∈ C' := mem_sdiff.mpr ⟨hsC, hsNotB⟩
    have htC' : t ∉ C' := fun h ↦ htC (mem_sdiff.mp h).1
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum (deleteVertsCap c {u}) C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      split_ifs with hxy' hxy
      · obtain ⟨_, hxNotB⟩ := mem_sdiff.mp hxy'.1
        have hxNotB' : x ∉ B := fun hx2 ↦ hxNotB (by simp [hx2])
        have hxA : x ∈ A := (hAB.mem_cases x).resolve_right hxNotB'
        have hyNotB' : y ∉ B := fun hy2 ↦ (hAB.no_arrow_left_right x hxA y hy2).false e
        have hxu : x ∉ ({u} : Set V) := fun h ↦ hxNotB' ((Set.mem_singleton_iff.mp h) ▸ hu)
        have hyu : y ∉ ({u} : Set V) := fun h ↦ hyNotB' ((Set.mem_singleton_iff.mp h) ▸ hu)
        rw [deleteVertsCap_apply_of_notMem c hxu hyu e]
      · exfalso
        apply hxy
        obtain ⟨hxC, hxNotB⟩ := mem_sdiff.mp hxy'.1
        have hxA : x ∈ A := (hAB.mem_cases x).resolve_right fun hx2 ↦ hxNotB (by simp [hx2])
        have hyNotB : y ∉ univ.filter (· ∈ B) := by
          simp only [mem_filter, mem_univ, true_and]
          exact fun hy2 ↦ (hAB.no_arrow_left_right x hxA y hy2).false e
        have hyNotC : y ∉ C := fun hyC ↦ mem_compl.mp hxy'.2 (mem_sdiff.mpr ⟨hyC, hyNotB⟩)
        exact ⟨hxC, mem_compl.mpr hyNotC⟩
      · exact deleteVertsCap_nonneg hc {u} x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum (deleteVertsCap c {u}) C Cᶜ := hCutLe
      _ = maxFlowVal (deleteVertsCap c {u}) s t := hC.symm

private lemma maxFlowVal_eq_zero_of_component_cross {c : Assignment Q K} (hc : 0 ≤ c)
    {A B : Set V} (hAB : IsComponentSeparation Q A B) {s t : V} (hs : s ∈ A) (ht : t ∈ B) :
    maxFlowVal c s t = 0 := by
  classical
  refine le_antisymm ?_ (maxFlowVal_nonneg c s t)
  let FA : Finset V := univ.filter (· ∈ A)
  have hsFA : s ∈ FA := by simp [FA, hs]
  have htFA : t ∉ FA := by
    simp only [FA, mem_filter, mem_univ, true_and]
    exact Set.disjoint_right.mp hAB.disjoint ht
  calc
    maxFlowVal c s t ≤ arrowSum c FA FAᶜ := maxFlowVal_le_arrowSum hc hsFA htFA
    _ = 0 := by
      rw [arrowSum_def]
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ sum_eq_zero fun e _ ↦ ?_
      have hxA : x ∈ A := (mem_filter.mp hx).2
      have hyNotA : y ∉ A := fun hyA ↦ mem_compl.mp hy (by simp [FA, hyA])
      have hyB : y ∈ B := (hAB.mem_cases y).resolve_left hyNotA
      exact False.elim ((hAB.no_arrow_left_right x hxA y hyB).false e)

/-- **Disconnected-component vitality monotonicity**: if `G_i` (`i ∈ G_i`) and `G_k` (`k ∈ G_k`)
partition `V` with no crossing arrows in either direction, then inserting `i` into `S` never
increases `allPairsVitality` on `k`. -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_disconnected {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {i k : V} {G_i G_k : Set V}
    (hSep : IsComponentSeparation Q G_i G_k) (hi : i ∈ G_i) (hk : k ∈ G_k) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k := by
  classical
  have hc₀ : 0 ≤ deleteVertsCap cap S := deleteVertsCap_nonneg hcap S
  have hc₁ : 0 ≤ deleteVertsCap cap (insert i S) := deleteVertsCap_nonneg hcap (insert i S)
  rw [allPairsVitality_eq_sum_erase, allPairsVitality_eq_sum_erase]
  refine sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ ?_
  rcases hSep.mem_cases s with hs1 | hs2 <;> rcases hSep.mem_cases t with ht1 | ht2
  · rw [pairVitality_def, pairVitality_def,
      maxFlowVal_deleteVertsCap_eq_of_component_side hc₁ hSep hs1 ht1 hk,
      maxFlowVal_deleteVertsCap_eq_of_component_side hc₀ hSep hs1 ht1 hk, sub_self, sub_self]
  · exact pairVitality_le_of_maxFlowVal_eq_zero hc₁ hc₀
      (maxFlowVal_eq_zero_of_component_cross hc₁ hSep hs1 ht2)
  · exact pairVitality_le_of_maxFlowVal_eq_zero hc₁ hc₀
      (maxFlowVal_eq_zero_of_component_cross hc₁ hSep.symm hs2 ht1)
  · rw [pairVitality_def, pairVitality_def, deleteVertsCap_insert_eq,
      maxFlowVal_deleteVertsCap_eq_of_component_side hc₀ hSep.symm hs2 ht2 hi,
      deleteVertsCap_comm,
      maxFlowVal_deleteVertsCap_eq_of_component_side (deleteVertsCap_nonneg hc₀ {k}) hSep.symm
        hs2 ht2 hi]

end CutSeparation

/-! ### 3. Theorem 2 via Menger's Theorem and Bridge Separation -/

section TheoremTwo

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
  [Fintype V] [∀ x y, Fintype (Q x y)] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Theorem 2 (`arXiv:2302.01227v1`, Section 6.1, )**: if there do not exist
two distinct internally vertex-disjoint paths between `i` and `k` in the simple underlying
undirected graph `SimpleUndirHom Q`, then inserting `i` into any removal set `S` never increases
`allPairsVitality` on `k`. Covers both non-adjacent pairs (via Menger's theorem and cut-vertex
or disconnected-component separation) and adjacent pairs (Appendix B, Case `v = i` bridge
separation). -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {i k : V}
    (hNoPaths : ¬ HasTwoVertexDisjointUndirPaths Q i k) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k := by
  classical
  rcases eq_or_ne i k with rfl | hik
  · rw [allPairsVitality_deleteVertsCap_of_mem cap (Set.mem_insert i S)]
    exact allPairsVitality_nonneg (deleteVertsCap_nonneg hcap S) i
  · rcases isEmpty_or_nonempty (SimpleUndirHom Q i k) with hEmpty | hNonempty
    · have hNotAll : ¬ ∀ X : Finset V, i ∉ X → k ∉ X → X.card < 2 →
          ReachableAvoiding (SimpleUndirHom Q) (X : Set V) i k := by
        rw [TauCeti.forall_reachableAvoiding_iff_exists_paths
          (Q := SimpleUndirHom Q) (s := i) (t := k) 2]
        rwa [← hasTwoVertexDisjointUndirPaths_iff_pairwise_of_isEmpty hik hEmpty]
      push Not at hNotAll
      obtain ⟨X, hiX, hkX, hCard, hNotReach⟩ := hNotAll
      interval_cases hC : X.card
      · obtain rfl : X = ∅ := card_eq_zero.mp hC
        simp only [coe_empty] at hNotReach
        let G_i : Set V := {u | ReachableAvoiding (SimpleUndirHom Q) ∅ i u}
        let G_k : Set V := G_iᶜ
        have hSep : IsComponentSeparation Q G_i G_k :=
          { union_eq := Set.union_compl_self G_i
            disjoint := disjoint_compl_right
            no_arrow_left_right := fun x hx y hy ↦ ⟨fun e ↦ by
              have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
              obtain ⟨p, _⟩ := reachableAvoiding_def.mp hx
              apply hy
              exact reachableAvoiding_def.mpr
                ⟨p.cons ⟨hxy, Or.inl ⟨e⟩⟩, by simp⟩⟩
            no_arrow_right_left := fun x hx y hy ↦ ⟨fun e ↦ by
              have hyx : y ≠ x := fun h ↦ hx (h.symm ▸ hy)
              obtain ⟨p, _⟩ := reachableAvoiding_def.mp hy
              apply hx
              exact reachableAvoiding_def.mpr
                ⟨p.cons ⟨hyx, Or.inr ⟨e⟩⟩, by simp⟩⟩ }
        have hiG : i ∈ G_i := reachableAvoiding_def.mpr ⟨ArrowWalk.nil i, by simp⟩
        exact allPairsVitality_deleteVertsCap_insert_le_of_disconnected hcap hSep hiG hNotReach S
      · obtain ⟨v, rfl⟩ := card_eq_one.mp hC
        simp only [mem_singleton, coe_singleton] at hiX hkX hNotReach
        let G_i : Set V := {u | u ≠ v ∧ ReachableAvoiding (SimpleUndirHom Q) {v} i u}
        let G_k : Set V := {u | u ≠ v ∧ ¬ ReachableAvoiding (SimpleUndirHom Q) {v} i u}
        have hSep : IsCutVertexSeparation Q v G_i G_k :=
          { union_eq := by
              ext u
              simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
                G_i, G_k]
              tauto
            disjoint := Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2.2 hu1.2
            no_arrow_left_right := fun x hx y hy ↦ ⟨fun e ↦ by
              have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx.2)
              obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hx.2
              apply hy.2
              refine reachableAvoiding_def.mpr ⟨p.cons ⟨hxy, Or.inl ⟨e⟩⟩, fun u hu ↦ ?_⟩
              simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hp u hu
              · exact Set.mem_singleton_iff.not.mpr hy.1⟩
            no_arrow_right_left := fun x hx y hy ↦ ⟨fun e ↦ by
              have hyx : y ≠ x := fun h ↦ hx.2 (h.symm ▸ hy.2)
              obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hy.2
              apply hx.2
              refine reachableAvoiding_def.mpr ⟨p.cons ⟨hyx, Or.inr ⟨e⟩⟩, fun u hu ↦ ?_⟩
              simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hp u hu
              · exact Set.mem_singleton_iff.not.mpr hx.1⟩ }
        have hiG : i ∈ G_i :=
          ⟨hiX, reachableAvoiding_def.mpr ⟨ArrowWalk.nil i, by simp [hiX]⟩⟩
        have hkG : k ∈ G_k := ⟨hkX, hNotReach⟩
        exact allPairsVitality_deleteVertsCap_insert_le_of_cutVertex hcap hSep hiG hkG S
    · obtain ⟨e₀⟩ := hNonempty
      have hNotReach : ¬ ReachableWithout (bridgeArrows Q i k) i k :=
        (hasTwoVertexDisjointUndirPaths_iff_reachableWithout e₀).not.mp hNoPaths
      let G_i : Set V := {u | ReachableWithout (bridgeArrows Q i k) i u}
      let G_k : Set V := G_iᶜ
      have hiG : i ∈ G_i := ReachableWithout.refl _ i
      have hkG : k ∈ G_k := hNotReach
      have hCross : ∀ x ∈ G_i, ∀ y ∈ G_k, SimpleUndirHom Q x y → x = i ∧ y = k := by
        intro x hx y hy e
        by_contra hNotIK
        apply hy
        refine hx.tail e ?_
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNotIK ⟨rfl, rfl⟩
        · exact hy hiG
      have hSep : IsBridgeEdgeSeparation Q i k G_i G_k :=
        { mem_left := hiG
          mem_right := hkG
          union_eq := Set.union_compl_self G_i
          disjoint := disjoint_compl_right
          crossing_left_right := fun x hx y hy e ↦
            hCross x hx y hy ⟨fun h ↦ hy (h ▸ hx), Or.inl ⟨e⟩⟩
          crossing_right_left := fun x hx y hy e ↦ by
            obtain ⟨rfl, rfl⟩ := hCross y hy x hx ⟨fun h ↦ hx (h.symm ▸ hy), Or.inr ⟨e⟩⟩
            exact ⟨rfl, rfl⟩ }
      exact allPairsVitality_deleteVertsCap_insert_le_of_bridgeEdge hcap hSep S

/-- Corollary of Theorem 2 (`arXiv:2302.01227v1`, Section 6.1, ): if `i ∈ S`
and `T = S \ {i}`, then `vitalityEffect cap k S ≤ vitalityEffect cap k T` whenever there do not
exist two distinct internally vertex-disjoint undirected paths between `i` and `k`. -/
theorem vitalityEffect_le_sdiff_singleton_of_not_two_undir_paths
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {i k : V}
    (hNoPaths : ¬ HasTwoVertexDisjointUndirPaths Q i k) {S : Set V} (hi : i ∈ S) :
    vitalityEffect cap k S ≤ vitalityEffect cap k (S \ {i}) := by
  rw [vitalityEffect_le_vitalityEffect_iff]
  have hIns : insert i (S \ {i}) = S := Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hi)
  calc
    allPairsVitality (deleteVertsCap cap S) k
        = allPairsVitality (deleteVertsCap cap (insert i (S \ {i}))) k := by rw [hIns]
    _ ≤ allPairsVitality (deleteVertsCap cap (S \ {i})) k :=
        allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths hcap hNoPaths (S \ {i})

end TheoremTwo

/-! ### 4. Section 6.1 Neighborhood and Leaf Corollaries -/

section NeighborLeafCorollaries

variable {V : Type u} {Q : V → V → Type v} [Fintype V]

/-- Undirected open neighborhood $N(v)$ of vertex `v` in quiver `Q`: all vertices `u ≠ v`
incident to `v` via an arrow in either direction. -/
noncomputable def undirNeighbors (v : V) : Finset V := by
  classical
  exact (univ.erase v).filter fun u ↦ Nonempty (SimpleUndirHom Q u v)

@[simp, grind =]
theorem mem_undirNeighbors {u v : V} :
    u ∈ undirNeighbors (Q := Q) v ↔ u ≠ v ∧ (Nonempty (Q u v) ∨ Nonempty (Q v u)) := by
  classical
  simp only [undirNeighbors, mem_filter, mem_erase, mem_univ, and_true]
  exact ⟨fun ⟨huv, ⟨e⟩⟩ ↦ ⟨huv, e.edge⟩, fun ⟨huv, hEdge⟩ ↦ ⟨huv, ⟨⟨huv, hEdge⟩⟩⟩⟩

variable {K : Type w} [∀ x y, Fintype (Q x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma maxFlowVal_deleteVertsCap_singleton_of_unique_neighbor
    {c : Assignment Q K} (hc : 0 ≤ c) {k w s t : V}
    (hsk : s ≠ k) (htk : t ≠ k)
    (hZeroOut : ∀ x y : V, x = k → y ≠ k → y ≠ w → ∀ e : Q x y, c e = 0)
    (hZeroIn : ∀ x y : V, y = k → x ≠ k → x ≠ w → ∀ e : Q x y, c e = 0) :
    maxFlowVal (deleteVertsCap c {k}) s t = maxFlowVal c s t := by
  classical
  refine le_antisymm
    (maxFlowVal_mono (deleteVertsCap_nonneg hc {k}) (deleteVertsCap_le hc {k}) s t) ?_
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨C, hsC, htC, hC⟩ :=
      exists_cut_arrowSum_eq_maxFlowVal hst (deleteVertsCap_nonneg hc {k})
    let C' : Finset V := if w ∈ C then insert k C else C.erase k
    have hsC' : s ∈ C' := by
      dsimp only [C']
      split_ifs <;> simp [hsC, hsk]
    have htC' : t ∉ C' := by
      dsimp only [C']
      split_ifs <;> simp [htC, htk]
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum (deleteVertsCap c {k}) C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
      split_ifs with hxy' hxy
      · by_cases hxk : x = k
        · have hyk : y ≠ k := fun h ↦ mem_compl.mp hxy'.2 ((h.trans hxk.symm) ▸ hxy'.1)
          by_cases hyw : y = w
          · exfalso
            have hwC : w ∈ C := by
              have hxIn := hxy'.1
              dsimp only [C'] at hxIn
              split_ifs at hxIn with hwC
              · exact hwC
              · rw [hxk] at hxIn
                exact absurd hxIn (notMem_erase k C)
            exact mem_compl.mp hxy'.2 (hyw ▸ (by simp [C', hwC] : w ∈ C'))
          · rw [hZeroOut x y hxk hyk hyw e]
            exact deleteVertsCap_nonneg hc {k} x y e
        · by_cases hyk : y = k
          · by_cases hxw : x = w
            · exfalso
              have hwNotC : w ∉ C := fun hwC ↦
                mem_compl.mp hxy'.2 (hyk ▸ (by simp [C', hwC] : k ∈ C'))
              have hxIn := hxy'.1
              simp only [C', hwNotC, ↓reduceIte, mem_erase] at hxIn
              exact hwNotC (hxw ▸ hxIn.2)
            · rw [hZeroIn x y hyk hxk hxw e]
              exact deleteVertsCap_nonneg hc {k} x y e
          · rw [deleteVertsCap_apply_of_notMem c (by simp [hxk]) (by simp [hyk]) e]
      · by_cases hxk : x = k
        · have hyk : y ≠ k := fun h ↦ mem_compl.mp hxy'.2 ((h.trans hxk.symm) ▸ hxy'.1)
          by_cases hyw : y = w
          · exfalso
            have hwC : w ∈ C := by
              have hxIn := hxy'.1
              dsimp only [C'] at hxIn
              split_ifs at hxIn with hwC
              · exact hwC
              · rw [hxk] at hxIn
                exact absurd hxIn (notMem_erase k C)
            exact mem_compl.mp hxy'.2 (hyw ▸ (by simp [C', hwC] : w ∈ C'))
          · rw [hZeroOut x y hxk hyk hyw e]
        · by_cases hyk : y = k
          · by_cases hxw : x = w
            · exfalso
              have hwNotC : w ∉ C := fun hwC ↦
                mem_compl.mp hxy'.2 (hyk ▸ (by simp [C', hwC] : k ∈ C'))
              have hxIn := hxy'.1
              simp only [C', hwNotC, ↓reduceIte, mem_erase] at hxIn
              exact hwNotC (hxw ▸ hxIn.2)
            · rw [hZeroIn x y hyk hxk hxw e]
          · exfalso
            apply hxy
            have hxC : x ∈ C := by
              have hxIn := hxy'.1
              dsimp only [C'] at hxIn
              split_ifs at hxIn <;> simp_all
            have hyNotC : y ∉ C := by
              intro hyC
              have hyIn : y ∈ C' := by
                dsimp only [C']
                split_ifs <;> simp [hyC, hyk]
              exact mem_compl.mp hxy'.2 hyIn
            exact ⟨hxC, mem_compl.mpr hyNotC⟩
      · exact deleteVertsCap_nonneg hc {k} x y e
      · exact le_rfl
    calc
      maxFlowVal c s t ≤ arrowSum c C' C'ᶜ := maxFlowVal_le_arrowSum hc hsC' htC'
      _ ≤ arrowSum (deleteVertsCap c {k}) C Cᶜ := hCutLe
      _ = maxFlowVal (deleteVertsCap c {k}) s t := hC.symm

/-- **Section 6.1 Corollary (lines 557–558)**: if at most one undirected neighbor of `k` lies
outside `S` (any two surviving neighbors coincide), then `k` becomes a leaf or isolated vertex in
$G \setminus S$, so its all-pairs vitality is `0`. -/
theorem allPairsVitality_eq_zero_of_undirNeighbors_subsingleton
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V} {S : Set V}
    (hSub : ∀ w₁ ∈ undirNeighbors (Q := Q) k, w₁ ∉ S →
      ∀ w₂ ∈ undirNeighbors (Q := Q) k, w₂ ∉ S → w₁ = w₂) :
    allPairsVitality (deleteVertsCap cap S) k = 0 := by
  classical
  let c := deleteVertsCap cap S
  have hc : 0 ≤ c := deleteVertsCap_nonneg hcap S
  let N := (undirNeighbors (Q := Q) k).filter (· ∉ S)
  have hNSub : (N : Set V).Subsingleton := by
    intro w₁ hw₁ w₂ hw₂
    simp only [mem_coe, mem_filter, N] at hw₁ hw₂
    exact hSub w₁ hw₁.1 hw₁.2 w₂ hw₂.1 hw₂.2
  have hZeroOut : ∀ x y : V, x = k → y ≠ k → y ∉ N → ∀ e : Q x y, c e = 0 := by
    rintro x y rfl hyk hyN e
    have hyCond : y ∉ undirNeighbors (Q := Q) x ∨ y ∈ S := by
      by_contra hNot
      push Not at hNot
      exact hyN (mem_filter.mpr ⟨hNot.1, hNot.2⟩)
    rcases hyCond with hyNeigh | hyS
    · exact False.elim (hyNeigh (mem_undirNeighbors.mpr ⟨hyk, Or.inr ⟨e⟩⟩))
    · exact deleteVertsCap_apply_of_mem_right cap hyS e
  have hZeroIn : ∀ x y : V, y = k → x ≠ k → x ∉ N → ∀ e : Q x y, c e = 0 := by
    rintro x y rfl hxk hxN e
    have hxCond : x ∉ undirNeighbors (Q := Q) y ∨ x ∈ S := by
      by_contra hNot
      push Not at hNot
      exact hxN (mem_filter.mpr ⟨hNot.1, hNot.2⟩)
    rcases hxCond with hxNeigh | hxS
    · exact False.elim (hxNeigh (mem_undirNeighbors.mpr ⟨hxk, Or.inl ⟨e⟩⟩))
    · exact deleteVertsCap_apply_of_mem_left cap hxS e
  change allPairsVitality c k = 0
  rw [allPairsVitality_eq_sum_erase]
  refine sum_eq_zero fun s hs ↦ sum_eq_zero fun t ht ↦ ?_
  have hsk : s ≠ k := (mem_erase.mp hs).1
  have htk : t ≠ k := (mem_erase.mp ht).1
  rw [pairVitality_def, sub_eq_zero]
  rcases hNSub.eq_empty_or_singleton with hNEmp | ⟨w, hWSing⟩
  · have hNotN : ∀ z : V, z ∉ N := fun z hz ↦ by
      have : z ∈ (N : Set V) := hz
      rw [hNEmp] at this
      exact this
    exact (maxFlowVal_deleteVertsCap_singleton_of_unique_neighbor (w := k) hc hsk htk
      (fun x y hxk hyk _ e ↦ hZeroOut x y hxk hyk (hNotN y) e)
      (fun x y hyk hxk _ e ↦ hZeroIn x y hyk hxk (hNotN x) e)).symm
  · have hwEq : N = {w} := coe_injective (hWSing.trans (coe_singleton w).symm)
    exact (maxFlowVal_deleteVertsCap_singleton_of_unique_neighbor (w := w) hc hsk htk
      (fun x y hxk hyk hyw e ↦ hZeroOut x y hxk hyk (by simp [hwEq, hyw]) e)
      (fun x y hyk hxk hxw e ↦ hZeroIn x y hyk hxk (by simp [hwEq, hxw]) e)).symm

/-- **Section 6.1 Corollary (lines 557–558)**: if more than `|N(k)| - 2` undirected neighbors of
`k` are deleted in `S : Finset V` (expressed without truncated natural-number subtraction as
`|N(k)| < |N(k) ∩ S| + 2`, covering `|N(k)| ≤ 1` and `S = ∅`), the vitality effect of `S` on `k`
is nonpositive. -/
theorem vitalityEffect_nonpos_of_card_undirNeighbors_inter_gt [DecidableEq V]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V} {S : Finset V}
    (hGt : (undirNeighbors (Q := Q) k).card < (undirNeighbors (Q := Q) k ∩ S).card + 2) :
    vitalityEffect cap k (S : Set V) ≤ 0 := by
  have hSdiff : (undirNeighbors (Q := Q) k \ S).card ≤ 1 := by
    have hSum := card_sdiff_add_card_inter (undirNeighbors (Q := Q) k) S
    omega
  have hSub : ∀ w₁ ∈ undirNeighbors (Q := Q) k, w₁ ∉ (S : Set V) →
      ∀ w₂ ∈ undirNeighbors (Q := Q) k, w₂ ∉ (S : Set V) → w₁ = w₂ := by
    intro w₁ hw₁ hw₁S w₂ hw₂ hw₂S
    exact card_le_one.mp hSdiff w₁ (mem_sdiff.mpr ⟨hw₁, hw₁S⟩) w₂ (mem_sdiff.mpr ⟨hw₂, hw₂S⟩)
  rw [vitalityEffect_def, allPairsVitality_eq_zero_of_undirNeighbors_subsingleton hcap hSub,
    zero_sub, neg_nonpos]
  exact allPairsVitality_nonneg hcap k

omit [Fintype V] in
private lemma exists_first_arrow_of_ne {R : V → V → Type*} {i k : V} (hik : i ≠ k)
    (p : ArrowWalk R i k) :
    ∃ u : V, ∃ e : R i u, u ≠ i ∧ ⟨i, u, e⟩ ∈ p.arrows := by
  induction p with
  | nil => exact False.elim (hik rfl)
  | @cons a b q e ih =>
    by_cases hai : i = a
    · subst hai
      exact ⟨b, e, hik.symm, by simp⟩
    · obtain ⟨u, e', hui, ha⟩ := ih hai
      exact ⟨u, e', hui, by simp [ha]⟩

omit [∀ x y, Fintype (Q x y)] in
/-- **Section 6.1 Leaf Characterization (`Networks.tex:361, 556, 578`)**: any undirected leaf or
isolated vertex `i ≠ k` (even when adjacent to `k`) cannot have two distinct internally
vertex-disjoint undirected paths to `k`. -/
theorem not_hasTwoVertexDisjointUndirPaths_of_undirNeighbors_card_le_one
    {i k : V} (hik : i ≠ k) (hCard : (undirNeighbors (Q := Q) i).card ≤ 1) :
    ¬ HasTwoVertexDisjointUndirPaths Q i k := by
  classical
  rcases isEmpty_or_nonempty (SimpleUndirHom Q i k) with hEmpty | hNonempty
  · have hkNotNeigh : k ∉ undirNeighbors (Q := Q) i := by
      intro hk
      obtain ⟨_, hEdge⟩ := mem_undirNeighbors.mp hk
      exact hEmpty.false ⟨hik, hEdge.symm⟩
    rw [hasTwoVertexDisjointUndirPaths_iff_pairwise_of_isEmpty hik hEmpty,
      ← TauCeti.forall_reachableAvoiding_iff_exists_paths
        (Q := SimpleUndirHom Q) (s := i) (t := k) 2]
    intro hAll
    interval_cases hC : (undirNeighbors (Q := Q) i).card
    · obtain ⟨p, _⟩ := reachableAvoiding_def.mp
        (hAll ∅ (notMem_empty i) (notMem_empty k) (by simp))
      obtain ⟨u, e, hui, _⟩ := exists_first_arrow_of_ne hik p
      have huNeigh : u ∈ undirNeighbors (Q := Q) i :=
        mem_undirNeighbors.mpr ⟨hui, e.edge.symm⟩
      rw [card_eq_zero.mp hC] at huNeigh
      exact notMem_empty u huNeigh
    · obtain ⟨v, hvEq⟩ := card_eq_one.mp hC
      have hvNeigh : v ∈ undirNeighbors (Q := Q) i := hvEq ▸ mem_singleton_self v
      have hvi : v ≠ i := (mem_undirNeighbors.mp hvNeigh).1
      have hvk : v ≠ k := fun h ↦ hkNotNeigh (h ▸ hvNeigh)
      obtain ⟨p, hp⟩ := reachableAvoiding_def.mp
        (hAll {v} (by simp [hvi.symm]) (by simp [hvk.symm]) (by simp))
      obtain ⟨u, e, hui, ha⟩ := exists_first_arrow_of_ne hik p
      have huNeigh : u ∈ undirNeighbors (Q := Q) i :=
        mem_undirNeighbors.mpr ⟨hui, e.edge.symm⟩
      rw [hvEq, mem_singleton] at huNeigh
      subst huNeigh
      have huVert : u ∈ p.vertices := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)
      exact hp u huVert (by simp)
  · obtain ⟨e₀⟩ := hNonempty
    have hkNeigh : k ∈ undirNeighbors (Q := Q) i :=
      mem_undirNeighbors.mpr ⟨hik.symm, e₀.edge.symm⟩
    obtain ⟨v, hvEq⟩ := card_eq_one.mp (le_antisymm hCard (card_pos.mpr ⟨k, hkNeigh⟩))
    have hvk : k = v := mem_singleton.mp (hvEq ▸ hkNeigh)
    have hiEq : undirNeighbors (Q := Q) i = {k} := hvk ▸ hvEq
    rw [hasTwoVertexDisjointUndirPaths_iff_reachableWithout e₀, reachableWithout_def]
    rintro ⟨p, hp⟩
    obtain ⟨u, e, hui, ha⟩ := exists_first_arrow_of_ne hik p
    have huNeigh : u ∈ undirNeighbors (Q := Q) i :=
      mem_undirNeighbors.mpr ⟨hui, e.edge.symm⟩
    rw [hiEq, mem_singleton] at huNeigh
    subst huNeigh
    exact hp ⟨i, u, e⟩ ha (Or.inl ⟨rfl, rfl⟩)

/-- **Section 6.1 Leaf Exclusion Corollary (lines 557–558 & 361)**: if `i ≠ k` is an undirected
leaf or isolated vertex (`(undirNeighbors Q i).card ≤ 1`), then inserting `i` into any removal set
`S` never increases the all-pairs vitality of `k`. Derived directly from Theorem 2
(`allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`). -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_undir_leaf
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {i k : V} (hik : i ≠ k)
    (hCard : (undirNeighbors (Q := Q) i).card ≤ 1) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k :=
  allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths hcap
    (not_hasTwoVertexDisjointUndirPaths_of_undirNeighbors_card_le_one hik hCard) S

end NeighborLeafCorollaries

end Papers.arxiv_2302_01227
