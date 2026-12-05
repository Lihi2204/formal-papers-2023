module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Definitions, Minor-Model Helpers, and Graph-Family Predicates for $K_{3,3}+v$

This module establishes the graph-theoretic definitions, minor-witness infrastructure, finite
connectivity helpers, and graph-class predicates for the characterization of $4$-connected
$(K_{3,3}+v)$-minor-free simple graphs under standard Lean axioms:

1. **Uniqueness of $K_{3,3}+v$ up to isomorphism (`k33PlusVAt`, `k33PlusVAtIso`, `k33PlusVSet`,
   `nonempty_iso_k33PlusV_of_four_cycle`)**: adding a new vertex to $K_{3,3}$ adjacent to the
   four vertices of any $4$-cycle yields a graph isomorphic to `SimpleGraph.k33PlusV`.
2. **Finite minor-model helpers (`isMinor_of_branchMap_twoStep`,
   `isMinor_k33PlusV_of_branchMap_twoStep`, `isMinor_k33PlusV_of_branchMap`)**: streamlined
   branch-set witnesses for exhibiting `SimpleGraph.k33PlusV` or an arbitrary finite graph as a
   minor.
3. **Connectivity, equicardinal minor, and contraction helpers (`radTwoAfterThree`,
   `isVertexConnected_four_of_radius_two`, `exists_equiv_of_isMinor_of_card_eq`,
   `degree_le_of_adj_hom`, `isMinor_contractEdge_of_branch_pair`)**: finite $4$-connectivity
   certification via radius-$2$ checks after $3$-vertex deletion, equicardinal minor
   embeddings, degree bounds, and minor preservation under contracting a branch-internal edge.
4. **Graph-family predicates and single-edge additions (`InDoubleWheelClass`,
   `InEvenCycleSquareClass`, `InOddCycleSquareClass`, `InCycleSquareClass`,
   `InCubicCycFourLineGraphClass`, `IsEdgeAddition`, `exists_isEdgeAddition_le_fourSplit`)**:
   isomorphism-invariant classes for double wheels, cycle squares, line graphs of cubic
   cyclically $4$-connected graphs, and single-edge additions.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. Uniqueness of $K_{3,3}+v$ up to Isomorphism -/

/-- The graph obtained from `completeBipartiteGraph (Fin 3) (Fin 3)` by adding a vertex `none`
joined to `u₁, u₂` in the left shore and `v₁, v₂` in the right shore. -/
def k33PlusVAt (u₁ u₂ v₁ v₂ : Fin 3) : SimpleGraph (Option (Fin 3 ⊕ Fin 3)) where
  Adj
    | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
    | none, some (.inl i) | some (.inl i), none => i = u₁ ∨ i = u₂
    | none, some (.inr j) | some (.inr j), none => j = v₁ ∨ j = v₂
    | none, none => False
  symm := ⟨fun u w h ↦ by
    rcases u with _ | (i | j) <;> rcases w with _ | (i' | j') <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | x
    · exact h
    · exact (completeBipartiteGraph (Fin 3) (Fin 3)).loopless.irrefl x h⟩

/-- Definitional adjacency characterization of `k33PlusVAt`. -/
theorem k33PlusVAt_def (u₁ u₂ v₁ v₂ : Fin 3) (u w : Option (Fin 3 ⊕ Fin 3)) :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj u w ↔
      match u, w with
      | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
      | none, some (.inl i) | some (.inl i), none => i = u₁ ∨ i = u₂
      | none, some (.inr j) | some (.inr j), none => j = v₁ ∨ j = v₂
      | none, none => False := by rfl

@[simp] theorem k33PlusVAt_adj_some_some {u₁ u₂ v₁ v₂ : Fin 3} {x y : Fin 3 ⊕ Fin 3} :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj (some x) (some y) ↔
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y := by rfl

@[simp] theorem k33PlusVAt_adj_none_some_inl {u₁ u₂ v₁ v₂ i : Fin 3} :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj none (some (.inl i)) ↔ i = u₁ ∨ i = u₂ := by rfl

@[simp] theorem k33PlusVAt_adj_some_inl_none {u₁ u₂ v₁ v₂ i : Fin 3} :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj (some (.inl i)) none ↔ i = u₁ ∨ i = u₂ := by rfl

@[simp] theorem k33PlusVAt_adj_none_some_inr {u₁ u₂ v₁ v₂ j : Fin 3} :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj none (some (.inr j)) ↔ j = v₁ ∨ j = v₂ := by rfl

@[simp] theorem k33PlusVAt_adj_some_inr_none {u₁ u₂ v₁ v₂ j : Fin 3} :
    (k33PlusVAt u₁ u₂ v₁ v₂).Adj (some (.inr j)) none ↔ j = v₁ ∨ j = v₂ := by rfl

/-- The apex vertex `none` of `k33PlusVAt` is not self-adjacent. -/
theorem k33PlusVAt_adj_none_none {u₁ u₂ v₁ v₂ : Fin 3} :
    ¬ (k33PlusVAt u₁ u₂ v₁ v₂).Adj none none := by simp

private def fin3PairEquiv (a b : Fin 3) : Fin 3 ≃ Fin 3 :=
  (Equiv.swap a 0).trans (Equiv.swap (Equiv.swap a 0 b) 1)

private lemma fin3PairEquiv_val_lt_two_iff {a b : Fin 3} (hab : a ≠ b) (i : Fin 3) :
    (fin3PairEquiv a b i).val < 2 ↔ i = a ∨ i = b := by
  revert a b hab i; decide

/-- Adding a vertex to $K_{3,3}$ joined to the four vertices
`(.inl u₁, .inr v₁, .inl u₂, .inr v₂)` of any $4$-cycle (`u₁ ≠ u₂`, `v₁ ≠ v₂`) produces a graph
canonically isomorphic to `SimpleGraph.k33PlusV`. -/
def k33PlusVAtIso {u₁ u₂ v₁ v₂ : Fin 3} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    k33PlusVAt u₁ u₂ v₁ v₂ ≃g k33PlusV where
  toEquiv := Equiv.optionCongr (Equiv.sumCongr (fin3PairEquiv u₁ u₂) (fin3PairEquiv v₁ v₂))
  map_rel_iff' {u w} := by
    rcases u with _ | (i | j) <;> rcases w with _ | (i' | j')
    · simp
    · simp [fin3PairEquiv_val_lt_two_iff hu]
    · simp [fin3PairEquiv_val_lt_two_iff hv]
    · simp [fin3PairEquiv_val_lt_two_iff hu]
    · simp
    · simp
    · simp [fin3PairEquiv_val_lt_two_iff hv]
    · simp
    · simp

/-- The graph obtained from `completeBipartiteGraph (Fin 3) (Fin 3)` by adding a vertex `none`
joined to all vertices in `S : Set (Fin 3 ⊕ Fin 3)`. -/
def k33PlusVSet (S : Set (Fin 3 ⊕ Fin 3)) : SimpleGraph (Option (Fin 3 ⊕ Fin 3)) where
  Adj
    | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
    | none, some x | some x, none => x ∈ S
    | none, none => False
  symm := ⟨fun u w h ↦ by
    rcases u with _ | x <;> rcases w with _ | y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | x
    · exact h
    · exact h.ne rfl⟩

/-- Definitional adjacency characterization of `k33PlusVSet`. -/
theorem k33PlusVSet_def (S : Set (Fin 3 ⊕ Fin 3)) (u w : Option (Fin 3 ⊕ Fin 3)) :
    (k33PlusVSet S).Adj u w ↔
      match u, w with
      | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
      | none, some x | some x, none => x ∈ S
      | none, none => False := by rfl

@[simp] theorem k33PlusVSet_adj_some_some {S : Set (Fin 3 ⊕ Fin 3)} {x y : Fin 3 ⊕ Fin 3} :
    (k33PlusVSet S).Adj (some x) (some y) ↔
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y := by rfl

@[simp] theorem k33PlusVSet_adj_none_some {S : Set (Fin 3 ⊕ Fin 3)} {x : Fin 3 ⊕ Fin 3} :
    (k33PlusVSet S).Adj none (some x) ↔ x ∈ S := by rfl

@[simp] theorem k33PlusVSet_adj_some_none {S : Set (Fin 3 ⊕ Fin 3)} {x : Fin 3 ⊕ Fin 3} :
    (k33PlusVSet S).Adj (some x) none ↔ x ∈ S := by rfl

/-- The apex vertex `none` of `k33PlusVSet` is not self-adjacent. -/
theorem k33PlusVSet_adj_none_none {S : Set (Fin 3 ⊕ Fin 3)} :
    ¬ (k33PlusVSet S).Adj none none := by simp

/-- Any graph obtained by adding a vertex `none` to $K_{3,3}$ joined to the vertex set `S` of an
induced $4$-cycle in $K_{3,3}$ is isomorphic to `SimpleGraph.k33PlusV`. -/
theorem nonempty_iso_k33PlusV_of_four_cycle (S : Set (Fin 3 ⊕ Fin 3))
    (hS : Nonempty (((completeBipartiteGraph (Fin 3) (Fin 3)).induce S) ≃g cycleGraph 4)) :
    Nonempty (k33PlusVSet S ≃g k33PlusV) := by
  obtain ⟨e⟩ := hS
  let f := e.symm
  have hadj01 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (f 0).1 (f 1).1 :=
    f.map_rel_iff.mpr (by decide)
  have hadj12 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (f 1).1 (f 2).1 :=
    f.map_rel_iff.mpr (by decide)
  have hadj23 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (f 2).1 (f 3).1 :=
    f.map_rel_iff.mpr (by decide)
  have hne02 : (f 0).1 ≠ (f 2).1 := fun h ↦ by
    have heq : (0 : Fin 4) = 2 := f.injective (Subtype.ext h); revert heq; decide
  have hne13 : (f 1).1 ≠ (f 3).1 := fun h ↦ by
    have heq : (1 : Fin 4) = 3 := f.injective (Subtype.ext h); revert heq; decide
  have hmemS : ∀ x : Fin 3 ⊕ Fin 3, x ∈ S ↔
      x = (f 0).1 ∨ x = (f 1).1 ∨ x = (f 2).1 ∨ x = (f 3).1 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have fin4_cases : ∀ idx : Fin 4, idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by decide
      have hfx : ∀ k : Fin 4, e ⟨x, hx⟩ = k → x = (f k).1 := fun k hk ↦
        congrArg Subtype.val ((e.symm_apply_eq.mpr hk.symm).symm)
      rcases fin4_cases (e ⟨x, hx⟩) with h | h | h | h
      · exact Or.inl (hfx 0 h)
      · exact Or.inr (Or.inl (hfx 1 h))
      · exact Or.inr (Or.inr (Or.inl (hfx 2 h)))
      · exact Or.inr (Or.inr (Or.inr (hfx 3 h)))
    · rintro (rfl | rfl | rfl | rfl) <;> exact Subtype.prop _
  rcases h0 : (f 0).1 with u₁ | v₁
  · rw [h0] at hadj01 hne02
    rcases h1 : (f 1).1 with u' | v₁
    · rw [h1] at hadj01; simp at hadj01
    · rw [h1] at hadj12 hne13
      rcases h2 : (f 2).1 with u₂ | v'
      · rw [h2] at hadj23 hne02
        rcases h3 : (f 3).1 with u'' | v₂
        · rw [h3] at hadj23; simp at hadj23
        · rw [h3] at hne13
          have hu : u₁ ≠ u₂ := fun h ↦ hne02 (congrArg Sum.inl h)
          have hv : v₁ ≠ v₂ := fun h ↦ hne13 (congrArg Sum.inr h)
          have heqG : k33PlusVSet S = k33PlusVAt u₁ u₂ v₁ v₂ := by
            ext a b; rcases a with _ | (i | j) <;> rcases b with _ | (i' | j') <;>
              simp [hmemS, h0, h1, h2, h3]
          exact heqG ▸ ⟨k33PlusVAtIso hu hv⟩
      · rw [h2] at hadj12; simp at hadj12
  · rw [h0] at hadj01 hne02
    rcases h1 : (f 1).1 with u₁ | v'
    · rw [h1] at hadj12 hne13
      rcases h2 : (f 2).1 with u' | v₂
      · rw [h2] at hadj12; simp at hadj12
      · rw [h2] at hadj23 hne02
        rcases h3 : (f 3).1 with u₂ | v''
        · rw [h3] at hne13
          have hu : u₁ ≠ u₂ := fun h ↦ hne13 (congrArg Sum.inl h)
          have hv : v₁ ≠ v₂ := fun h ↦ hne02 (congrArg Sum.inr h)
          have heqG : k33PlusVSet S = k33PlusVAt u₁ u₂ v₁ v₂ := by
            ext a b; rcases a with _ | (i | j) <;> rcases b with _ | (i' | j') <;>
              simp [hmemS, h0, h1, h2, h3]
          exact heqG ▸ ⟨k33PlusVAtIso hu hv⟩
        · rw [h3] at hadj23; simp at hadj23
    · rw [h1] at hadj01; simp at hadj01

/-! ### 2. Fast Finite Minor-Model Helpers -/

/-- Finite branch-set witness for `IsMinor H G` allowing connected branch sets of diameter at
most `2`. -/
theorem isMinor_of_branchMap_twoStep {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (B : W → Finset V)
    (hne : ∀ u, (B u).Nonempty)
    (hconn : ∀ u, ∀ x ∈ B u, ∀ y ∈ B u,
      x = y ∨ G.Adj x y ∨ ∃ z ∈ B u, G.Adj x z ∧ G.Adj z y)
    (hdisj : ∀ u v, u ≠ v → Disjoint (B u) (B v))
    (hadj : ∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) :
    IsMinor H G := by
  refine (isMinor_iff H G).mpr ⟨fun u ↦ (B u : Set V), (isMinorModel_iff H G _).mpr
    ⟨fun u ↦ Finset.coe_nonempty.mpr (hne u), ?_,
      fun u v huv ↦ Finset.disjoint_coe.mpr (hdisj u v huv), fun u v huv ↦ ?_⟩⟩
  · intro u
    obtain ⟨x₀, hx₀⟩ := hne u
    rw [connected_iff]
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩
    rcases hconn u x hx y hy with rfl | hxy | ⟨z, hz, hxz, hzy⟩
    · exact Reachable.refl _
    · exact Adj.reachable (show (G.induce (B u : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    · exact (Adj.reachable (show (G.induce (B u : Set V)).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)).trans
        (Adj.reachable (show (G.induce (B u : Set V)).Adj ⟨z, hz⟩ ⟨y, hy⟩ from hzy))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hadj u v huv
    exact ⟨x, hx, y, hy, hxy⟩

/-- Finite branch-set witness for `IsMinor k33PlusV G` allowing connected branch sets of diameter
at most `2` (such as $3$-vertex paths on $9$-vertex graphs). -/
theorem isMinor_k33PlusV_of_branchMap_twoStep {V : Type*} {G : SimpleGraph V}
    (B : Option (Fin 3 ⊕ Fin 3) → Finset V)
    (hne : ∀ u, (B u).Nonempty)
    (hconn : ∀ u, ∀ x ∈ B u, ∀ y ∈ B u,
      x = y ∨ G.Adj x y ∨ ∃ z ∈ B u, G.Adj x z ∧ G.Adj z y)
    (hdisj : ∀ u v, u ≠ v → Disjoint (B u) (B v))
    (hadj : ∀ u v, k33PlusV.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) :
    IsMinor k33PlusV G :=
  isMinor_of_branchMap_twoStep B hne hconn hdisj hadj

/-- Fast finite branch-set witness for `IsMinor k33PlusV G` where every branch set induces a
clique (singletons or adjacent pairs). -/
theorem isMinor_k33PlusV_of_branchMap {V : Type*} {G : SimpleGraph V}
    (B : Option (Fin 3 ⊕ Fin 3) → Finset V)
    (hne : ∀ u, (B u).Nonempty)
    (hconn : ∀ u, ∀ x ∈ B u, ∀ y ∈ B u, x = y ∨ G.Adj x y)
    (hdisj : ∀ u v, u ≠ v → Disjoint (B u) (B v))
    (hadj : ∀ u v, k33PlusV.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) :
    IsMinor k33PlusV G :=
  isMinor_k33PlusV_of_branchMap_twoStep B hne
    (fun u x hx y hy ↦ (hconn u x hx y hy).imp_right Or.inl) hdisj hadj

/-! ### 3. Connectivity, Equicardinal Minor, and Contraction Helpers -/

private lemma exists_triple_superset_of_encard_lt_four {m : ℕ}
    {s : Set (Fin m)} (hs : s.encard < 4) :
    s = ∅ ∨ ∃ a b c : Fin m, s = {a, b, c} := by
  classical
  by_cases h0 : s = ∅
  · exact Or.inl h0
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : s = {a}
    · exact Or.inr ⟨a, a, a, by simp [h1]⟩
    · have hsub1 : ¬ s ⊆ {a} := fun hsub ↦ h1 (Set.Subset.antisymm hsub (by simp [ha]))
      obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hsub1
      have hab : a ≠ b := Ne.symm hba
      by_cases h2 : s = {a, b}
      · exact Or.inr ⟨a, b, b, by simp [h2]⟩
      · have hsub2 : ¬ s ⊆ {a, b} := fun hsub ↦ h2 (Set.Subset.antisymm hsub (by
          rintro x (rfl | rfl) <;> assumption))
        obtain ⟨c, hc, hcab⟩ := Set.not_subset.mp hsub2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
        refine Or.inr ⟨a, b, c, Set.Subset.antisymm (fun d hd ↦ ?_) ?_⟩
        · by_contra hd'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd'
          have h4 : (4 : ℕ∞) ≤ s.encard := by
            let f : Fin 4 → Fin m := ![a, b, c, d]
            have hfinj : Function.Injective f := by
              intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
            have hfsub : Set.range f ⊆ s := by
              rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [f, ha, hb, hc, hd]
            calc (4 : ℕ∞) = (Set.univ : Set (Fin 4)).encard := by simp
              _ = (Set.range f).encard := by
                rw [← Set.image_univ, hfinj.encard_image]
              _ ≤ s.encard := Set.encard_le_encard hfsub
          exact not_le_of_gt hs h4
        · rintro x (rfl | rfl | rfl) <;> assumption

/-- Computable certificate checking that after deleting any three vertices from `G : SimpleGraph
(Fin m)`, some remaining vertex reaches every other remaining vertex in at most two steps. -/
@[expose] def radTwoAfterThree {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] : Bool :=
  (List.finRange m).all fun a ↦
    (List.finRange m).all fun b ↦
      (List.finRange m).all fun c ↦
        (List.finRange m).any fun z ↦
          decide (z ≠ a ∧ z ≠ b ∧ z ≠ c) &&
            (List.finRange m).all fun y ↦
              decide (y = a ∨ y = b ∨ y = c ∨ y = z ∨ G.Adj z y) ||
                (List.finRange m).any fun w ↦
                  decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ G.Adj z w ∧ G.Adj w y)

/-- Any finite simple graph on `m ≥ 5` vertices satisfying `radTwoAfterThree G = true` is
$4$-vertex-connected. -/
theorem isVertexConnected_four_of_radius_two {m : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (hm : 5 ≤ m) (h3 : radTwoAfterThree G = true) :
    G.IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast
  · have hrad : ∀ a b c : Fin m, ∃ z : Fin m, (z ≠ a ∧ z ≠ b ∧ z ≠ c) ∧
        ∀ y : Fin m, (y = a ∨ y = b ∨ y = c ∨ y = z ∨ G.Adj z y) ∨
          ∃ w : Fin m, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ G.Adj z w ∧ G.Adj w y := by
      simpa [radTwoAfterThree] using h3
    have htriple : ∀ (a b c : Fin m) (hsub : s ⊆ {a, b, c})
        (h1 : u₁ ∈ ({a, b, c}ᶜ : Set (Fin m))) (h2 : u₂ ∈ ({a, b, c}ᶜ : Set (Fin m))),
        (G.induce sᶜ).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := fun a b c hsub h1 h2 ↦ by
      obtain ⟨z, ⟨hza, hzb, hzc⟩, hz⟩ := hrad a b c
      have hzs : z ∈ ({a, b, c}ᶜ : Set (Fin m)) := by simp [hza, hzb, hzc]
      have hto : ∀ (y : Fin m) (hy : y ∈ ({a, b, c}ᶜ : Set (Fin m))),
          (G.induce {a, b, c}ᶜ).Reachable ⟨z, hzs⟩ ⟨y, hy⟩ := fun y hy ↦ by
        have hy' : y ≠ a ∧ y ≠ b ∧ y ≠ c := by simpa [not_or] using hy
        rcases hz y with (hya | hyb | hyc | rfl | hzy) | ⟨w, hwa, hwb, hwc, hzw, hwy⟩
        · exact (hy'.1 hya).elim
        · exact (hy'.2.1 hyb).elim
        · exact (hy'.2.2 hyc).elim
        · exact Reachable.refl _
        · exact Adj.reachable (show (G.induce {a, b, c}ᶜ).Adj ⟨z, hzs⟩ ⟨y, hy⟩ from hzy)
        · have hws : w ∈ ({a, b, c}ᶜ : Set (Fin m)) := by simp [hwa, hwb, hwc]
          exact (Adj.reachable (show (G.induce {a, b, c}ᶜ).Adj ⟨z, hzs⟩ ⟨w, hws⟩ from hzw)).trans
            (Adj.reachable (show (G.induce {a, b, c}ᶜ).Adj ⟨w, hws⟩ ⟨y, hy⟩ from hwy))
      let incl : G.induce {a, b, c}ᶜ →g G.induce sᶜ :=
        { toFun := fun x ↦ ⟨x.1, fun hxs ↦ x.2 (hsub hxs)⟩
          map_rel' := id }
      exact Reachable.map incl ((hto u₁ h1).symm.trans (hto u₂ h2))
    rcases exists_triple_superset_of_encard_lt_four hs with rfl | ⟨a, b, c, rfl⟩
    · let d : Fin m :=
        if ⟨0, by omega⟩ ≠ u₁ ∧ ⟨0, by omega⟩ ≠ u₂ then ⟨0, by omega⟩
        else if ⟨1, by omega⟩ ≠ u₁ ∧ ⟨1, by omega⟩ ≠ u₂ then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      have hd : d ≠ u₁ ∧ d ≠ u₂ := by
        dsimp only [d]; split_ifs with h0 h1
        · exact h0
        · exact h1
        · have h0v : 0 = u₁.val ∨ 0 = u₂.val :=
            (not_and_or.mp h0).imp (fun h ↦ congrArg Fin.val (not_ne_iff.mp h))
              (fun h ↦ congrArg Fin.val (not_ne_iff.mp h))
          have h1v : 1 = u₁.val ∨ 1 = u₂.val :=
            (not_and_or.mp h1).imp (fun h ↦ congrArg Fin.val (not_ne_iff.mp h))
              (fun h ↦ congrArg Fin.val (not_ne_iff.mp h))
          constructor <;> (intro h2; have h2v := congrArg Fin.val h2; simp at h2v; omega)
      exact htriple d d d (Set.empty_subset _) (by simp [hd.1.symm]) (by simp [hd.2.symm])
    · exact htriple a b c Set.Subset.rfl hu₁ hu₂

/-- A minor `IsMinor H G` between finite graphs of equal vertex cardinality induces a bijection
`W ≃ V` preserving adjacency (a spanning subgraph embedding). -/
theorem exists_equiv_of_isMinor_of_card_eq {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G)
    (hcard : Fintype.card W = Fintype.card V) :
    ∃ e : W ≃ V, ∀ u v, H.Adj u v → G.Adj (e u) (e v) := by
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp h
  let f : W → V := fun w ↦ (hB.nonempty w).some
  have hf_mem : ∀ w, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  have hf_eq : ∀ w x, x ∈ B w → x = f w := fun w x hx ↦ by
    obtain ⟨u, rfl⟩ := hf_bij.2 x
    have huw : u = w := by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) hx
    exact congrArg f huw
  refine ⟨Equiv.ofBijective f hf_bij, fun u v hadj ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
  change G.Adj (f u) (f v)
  rwa [← hf_eq u x hx, ← hf_eq v y hy]

/-- An adjacency-preserving bijection `e : W ≃ V` from `H` to `G` satisfies
`H.degree u ≤ G.degree (e u)` for every vertex `u : W`. -/
theorem degree_le_of_adj_hom {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (e : W ≃ V) (hadj : ∀ u v, H.Adj u v → G.Adj (e u) (e v)) (u : W) :
    H.degree u ≤ G.degree (e u) := by
  classical
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← Finset.card_map e.toEmbedding]
  refine Finset.card_le_card fun y hy ↦ ?_
  rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact (G.mem_neighborFinset _ _).mpr (hadj u v ((H.mem_neighborFinset _ _).mp hv))

/-- Contracting an edge `s(u, v)` whose endpoints lie in the same branch set `B w₀` of an
`IsMinorModel H G B` preserves `IsMinor H`. -/
theorem isMinor_contractEdge_of_branch_pair {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B) {w₀ : W} {u v : V}
    (hu : u ∈ B w₀) (hv : v ∈ B w₀) :
    IsMinor H (G.contractEdge s(u, v)) := by
  have hnot_eq : ∀ {w₁ w₂ : W}, w₁ ≠ w₂ → ∀ {x₁ x₂ : V}, x₁ ∈ B w₁ → x₂ ∈ B w₂ →
      contractProj s(u, v) x₁ ≠ contractProj s(u, v) x₂ := by
    intro w₁ w₂ hne x₁ x₂ hx₁ hx₂ heq
    rcases contractProj_eq_iff.mp heq with rfl | hpair
    · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hw : w₁ = w₀
        · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hv hx₂
        · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hu
      · by_cases hw : w₁ = w₀
        · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hu hx₂
        · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hv
  refine (isMinor_iff H _).mpr ⟨fun w ↦ contractProj s(u, v) '' B w,
    (isMinorModel_iff H _ _).mpr ⟨fun w ↦ (hB.nonempty w).image _, ?_, ?_, ?_⟩⟩
  · intro w
    obtain ⟨z₀, hz₀⟩ := hB.nonempty w
    rw [connected_iff]
    refine ⟨fun ⟨c₁, x, hx, hc₁⟩ ⟨c₂, y, hy, hc₂⟩ ↦ ?_,
      ⟨⟨contractProj s(u, v) z₀, ⟨z₀, hz₀, rfl⟩⟩⟩⟩
    subst hc₁ hc₂
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hwalk : ∀ {a b : B w} (_ : (G.induce (B w)).Walk a b),
        ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Reachable
          ⟨contractProj s(u, v) a.1, ⟨a.1, a.2, rfl⟩⟩
          ⟨contractProj s(u, v) b.1, ⟨b.1, b.2, rfl⟩⟩ := by
      intro a b q; induction q with
      | nil => exact Reachable.refl _
      | @cons a₁ a₂ _ ha _ ih =>
        classical
        by_cases heq : contractProj s(u, v) a₁.1 = contractProj s(u, v) a₂.1
        · exact (Subtype.ext heq :
            (⟨contractProj s(u, v) a₁.1, ⟨a₁.1, a₁.2, rfl⟩⟩ :
              ↥(contractProj s(u, v) '' B w)) =
              ⟨contractProj s(u, v) a₂.1, ⟨a₂.1, a₂.2, rfl⟩⟩) ▸ ih
        · have hadj_ind :
              ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Adj
                ⟨contractProj s(u, v) a₁.1, ⟨a₁.1, a₁.2, rfl⟩⟩
                ⟨contractProj s(u, v) a₂.1, ⟨a₂.1, a₂.2, rfl⟩⟩ :=
            contractEdge_adj_iff.mpr ⟨heq, a₁.1, a₂.1, ha, rfl, rfl⟩
          exact hadj_ind.reachable.trans ih
    exact hwalk p
  · intro w₁ w₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact hnot_eq hne hx₁ hx₂ heq.symm
  · intro w₁ w₂ hw_adj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw_adj
    exact ⟨contractProj s(u, v) x, ⟨x, hx, rfl⟩, contractProj s(u, v) y, ⟨y, hy, rfl⟩,
      contractEdge_adj_iff.mpr ⟨hnot_eq hw_adj.ne hx hy, x, y, hxy, rfl, rfl⟩⟩

/-! ### 4. Graph-Family Predicates & Single-Edge Addition -/

/-- Membership in the double-wheel class $\mathcal{DW} = \{DW_n : n \ge 3\}$. -/
def InDoubleWheelClass {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g doubleWheel n)

/-- Definitional characterization of `InDoubleWheelClass`. -/
theorem inDoubleWheelClass_def {V : Type*} (G : SimpleGraph V) :
    InDoubleWheelClass G ↔ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g doubleWheel n) := by rfl

@[simp] theorem inDoubleWheelClass_iff {V : Type*} {G : SimpleGraph V} :
    InDoubleWheelClass G ↔ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g doubleWheel n) := by rfl

/-- Isomorphism invariance of `InDoubleWheelClass`. -/
theorem Iso.inDoubleWheelClass_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : InDoubleWheelClass G₁ ↔ InDoubleWheelClass G₂ :=
  ⟨fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.symm.trans f⟩⟩, fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.trans f⟩⟩⟩

/-- Membership in the even cycle-square class $\mathcal{C}_0 = \{C_{2n}^2 : n \ge 3\}$. -/
def InEvenCycleSquareClass {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n) 2)

/-- Definitional characterization of `InEvenCycleSquareClass`. -/
theorem inEvenCycleSquareClass_def {V : Type*} (G : SimpleGraph V) :
    InEvenCycleSquareClass G ↔
      ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n) 2) := by rfl

@[simp] theorem inEvenCycleSquareClass_iff {V : Type*} {G : SimpleGraph V} :
    InEvenCycleSquareClass G ↔
      ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n) 2) := by rfl

/-- Isomorphism invariance of `InEvenCycleSquareClass`. -/
theorem Iso.inEvenCycleSquareClass_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : InEvenCycleSquareClass G₁ ↔ InEvenCycleSquareClass G₂ :=
  ⟨fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.symm.trans f⟩⟩, fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.trans f⟩⟩⟩

/-- Membership in the odd cycle-square class $\mathcal{C}_1 = \{C_{2n+1}^2 : n \ge 2\}$. -/
def InOddCycleSquareClass {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n + 1) 2)

/-- Definitional characterization of `InOddCycleSquareClass`. -/
theorem inOddCycleSquareClass_def {V : Type*} (G : SimpleGraph V) :
    InOddCycleSquareClass G ↔
      ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n + 1) 2) := by rfl

@[simp] theorem inOddCycleSquareClass_iff {V : Type*} {G : SimpleGraph V} :
    InOddCycleSquareClass G ↔
      ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph (2 * n + 1) 2) := by rfl

/-- Isomorphism invariance of `InOddCycleSquareClass`. -/
theorem Iso.inOddCycleSquareClass_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : InOddCycleSquareClass G₁ ↔ InOddCycleSquareClass G₂ :=
  ⟨fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.symm.trans f⟩⟩, fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.trans f⟩⟩⟩

/-- Membership in the full cycle-square class $\mathcal{C} = \mathcal{C}_0 \cup \mathcal{C}_1$. -/
def InCycleSquareClass {V : Type*} (G : SimpleGraph V) : Prop :=
  InEvenCycleSquareClass G ∨ InOddCycleSquareClass G

/-- Definitional characterization of `InCycleSquareClass`. -/
theorem inCycleSquareClass_def {V : Type*} (G : SimpleGraph V) :
    InCycleSquareClass G ↔ InEvenCycleSquareClass G ∨ InOddCycleSquareClass G := by rfl

@[simp] theorem inCycleSquareClass_iff {V : Type*} {G : SimpleGraph V} :
    InCycleSquareClass G ↔ InEvenCycleSquareClass G ∨ InOddCycleSquareClass G := by rfl

/-- Isomorphism invariance of `InCycleSquareClass`. -/
theorem Iso.inCycleSquareClass_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : InCycleSquareClass G₁ ↔ InCycleSquareClass G₂ :=
  or_congr (Iso.inEvenCycleSquareClass_iff e) (Iso.inOddCycleSquareClass_iff e)

/-- Equivalence between `InCycleSquareClass G` and `∃ n ≥ 5, Nonempty (G ≃g cyclePowerGraph n 2)`.
-/
theorem inCycleSquareClass_iff_exists_five_le {V : Type*} {G : SimpleGraph V} :
    InCycleSquareClass G ↔ ∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph n 2) := by
  rw [inCycleSquareClass_iff, inEvenCycleSquareClass_iff, inOddCycleSquareClass_iff]
  refine ⟨?_, fun ⟨n, hn, hG⟩ ↦ ?_⟩
  · rintro (⟨k, hk, hG⟩ | ⟨k, hk, hG⟩)
    · exact ⟨2 * k, by omega, hG⟩
    · exact ⟨2 * k + 1, by omega, hG⟩
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by omega, hG⟩
    · exact Or.inr ⟨k, by omega, hG⟩

/-- Membership in the class $\mathcal{L}$ of line graphs of finite cubic cyclically $4$-connected
simple graphs. -/
def InCubicCycFourLineGraphClass {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (R : SimpleGraph (Fin m)),
    (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
      Nonempty (G ≃g R.lineGraph)

/-- Definitional characterization of `InCubicCycFourLineGraphClass`. -/
theorem inCubicCycFourLineGraphClass_def {V : Type*} (G : SimpleGraph V) :
    InCubicCycFourLineGraphClass G ↔
      ∃ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
          Nonempty (G ≃g R.lineGraph) := by rfl

@[simp] theorem inCubicCycFourLineGraphClass_iff {V : Type*} {G : SimpleGraph V} :
    InCubicCycFourLineGraphClass G ↔
      ∃ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
          Nonempty (G ≃g R.lineGraph) := by rfl

/-- Isomorphism invariance of `InCubicCycFourLineGraphClass`. -/
theorem Iso.inCubicCycFourLineGraphClass_iff {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    InCubicCycFourLineGraphClass G₁ ↔ InCubicCycFourLineGraphClass G₂ :=
  ⟨fun ⟨m, R, h3, hc, ⟨f⟩⟩ ↦ ⟨m, R, h3, hc, ⟨e.symm.trans f⟩⟩,
    fun ⟨m, R, h3, hc, ⟨f⟩⟩ ↦ ⟨m, R, h3, hc, ⟨e.trans f⟩⟩⟩

/-- `IsEdgeAddition G G'` states that `G'` is isomorphic to the simple graph obtained from `G` by
adding a single new edge `s(u, v)` between distinct non-adjacent vertices `u, v : V`. -/
def IsEdgeAddition {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W) : Prop :=
  ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ Nonempty (G' ≃g G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})

/-- Definitional characterization of `IsEdgeAddition`. -/
theorem isEdgeAddition_def {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W) :
    IsEdgeAddition G G' ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        Nonempty (G' ≃g G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by rfl

@[simp] theorem isEdgeAddition_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} :
    IsEdgeAddition G G' ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        Nonempty (G' ≃g G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by rfl

private def isoSupSingletonEdge {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (u v : V) :
    G₁ ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≃g
      G₂ ⊔ SimpleGraph.fromEdgeSet {s(e u, e v)} where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp [sup_adj, fromEdgeSet_adj, e.map_rel_iff, e.injective.eq_iff, e.injective.ne_iff]

/-- Isomorphism invariance of `IsEdgeAddition` in both arguments. -/
theorem Iso.isEdgeAddition_congr {U V W X : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {G₁' : SimpleGraph W} {G₂' : SimpleGraph X} (e : G₁ ≃g G₂) (e' : G₁' ≃g G₂') :
    IsEdgeAddition G₁ G₁' ↔ IsEdgeAddition G₂ G₂' := by
  refine ⟨fun ⟨u, v, huv, hnadj, ⟨f⟩⟩ ↦ ⟨e u, e v, e.injective.ne huv,
    fun h ↦ hnadj (e.map_rel_iff.mp h), ⟨e'.symm.trans (f.trans (isoSupSingletonEdge e u v))⟩⟩,
    fun ⟨u, v, huv, hnadj, ⟨f⟩⟩ ↦ ⟨e.symm u, e.symm v, e.symm.injective.ne huv,
      fun h ↦ hnadj (e.symm.map_rel_iff.mp h),
      ⟨e'.trans (f.trans (isoSupSingletonEdge e.symm u v))⟩⟩⟩

/-- Any non-minimal vertex split `G.fourSplit v A B` strictly dominating `G.fourSplit v A₀ B₀`
(`A₀ ⊆ A ⊆ G.neighborSet v`, `B₀ ⊆ B ⊆ G.neighborSet v`, `¬ (A ⊆ A₀ ∧ B ⊆ B₀)`) contains a
single-edge addition to `G.fourSplit v A₀ B₀` as a spanning subgraph. -/
theorem exists_isEdgeAddition_le_fourSplit {V : Type*} {G : SimpleGraph V} {v : V}
    {A₀ B₀ A B : Set V} (hA₀ : A₀ ⊆ A) (hB₀ : B₀ ⊆ B)
    (hA : A ⊆ G.neighborSet v) (hB : B ⊆ G.neighborSet v)
    (hne : ¬ (A ⊆ A₀ ∧ B ⊆ B₀)) :
    ∃ H ≤ G.fourSplit v A B, IsEdgeAddition (G.fourSplit v A₀ B₀) H := by
  have hcases : (∃ a ∈ A, a ∉ A₀) ∨ (∃ b ∈ B, b ∉ B₀) := by
    by_contra! hall
    exact hne ⟨fun a ha ↦ hall.1 a ha, fun b hb ↦ hall.2 b hb⟩
  rcases hcases with ⟨a, haA, haA₀⟩ | ⟨b, hbB, hbB₀⟩
  · have hav : a ≠ v := (G.ne_of_adj (hA haA)).symm
    let x : {z : V // z ≠ v} ⊕ Bool := .inl ⟨a, hav⟩
    let y : {z : V // z ≠ v} ⊕ Bool := .inr false
    refine ⟨G.fourSplit v A₀ B₀ ⊔ SimpleGraph.fromEdgeSet {s(x, y)},
      sup_le (fourSplit_mono hA₀ hB₀) fun u w huw ↦ ?_, x, y, by simp [x, y],
      by simp [x, y, haA₀], ⟨Iso.refl⟩⟩
    rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huw
    rcases Sym2.eq_iff.mp huw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [x, y] using haA
  · have hbv : b ≠ v := (G.ne_of_adj (hB hbB)).symm
    let x : {z : V // z ≠ v} ⊕ Bool := .inl ⟨b, hbv⟩
    let y : {z : V // z ≠ v} ⊕ Bool := .inr true
    refine ⟨G.fourSplit v A₀ B₀ ⊔ SimpleGraph.fromEdgeSet {s(x, y)},
      sup_le (fourSplit_mono hA₀ hB₀) fun u w huw ↦ ?_, x, y, by simp [x, y],
      by simp [x, y, hbB₀], ⟨Iso.refl⟩⟩
    rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huw
    rcases Sym2.eq_iff.mp huw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [x, y] using hbB

end Papers.arxiv_2310_12283
