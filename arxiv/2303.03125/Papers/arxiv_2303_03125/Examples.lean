module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.ApproxRatio
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tightness Family, Non-Vacuity Witnesses, and Formalization Note Counterexamples

This module formalizes:
1. The infinite tightness family (`tightGraph k` for `k ≥ 2`) generalizing Figure 4
   (`main.tex:566-571`), exhibiting an execution trace `tr` with `|L(T)| = k + 1` alongside a
   spanning star `R` with `|L(R)| = 2k = 2|L(T)| - 2`, together with the concrete `k = 5` instance
   (`|L(T)| = 6`, `|L(R)| = 10`) from the paper. This also serves as an unconditional
   non-degenerate cyclic non-vacuity witness for `TreeAlgoTrace`.
2. A concrete counterexample (`counterexample_equation3_literal`) showing that the literal printed
   form `L(R) ∩ L(F) = ∅` of Equation (3) (`main.tex:435-438`) fails on `K_{1,2}` (whereas the
   repaired form `repaired_equation3` holds universally).
3. A concrete witness (`witness_section4_case2_zero_outside_deg`) showing why Section 4 Case 2
   (`main.tex:593-596`) requires the boundary guard `|V_{T ∪ E_T(u)}(v_T(u))| ≤ 1` rather than
   literal `= 1` when `W₁(T)` is nonempty.

## Main definitions

* `Papers.arxiv_2303_03125.tightGraph`: the `(2k + 1)`-vertex tightness graph generalizing
  Figure 4 (`main.tex:566-571`).
* `Papers.arxiv_2303_03125.starGraph`: the spanning star centered at a designated hub vertex.

## Main results

* `Papers.arxiv_2303_03125.tightness_family`: for every `k ≥ 2`, `tightGraph k` has a valid
  `TreeAlgoTrace` with `|L(T)| = k + 1` and a spanning tree `R` with `|L(R)| = 2k = 2|L(T)| - 2`.
* `Papers.arxiv_2303_03125.tightness_figure4`: concrete `k = 5` witness with `|L(T)| = 6` and
  `|L(R)| = 10` (`main.tex:566-571`).
* `Papers.arxiv_2303_03125.counterexample_equation3_literal`: disproof of the literal printed
  Equation (3) `L(R) ∩ L(F) = ∅` on `K_{1,2}`.
* `Papers.arxiv_2303_03125.witness_section4_case2_zero_outside_deg`: concrete graph and subtree
  exhibiting a `W₀` vertex with `|V_T(u)| = 1` and `|V_{T ∪ E_T(u)}(v_T(u))| = 0` while `W₁ ≠ ∅`.
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph

/-! ### 1. Spanning Star Helper -/

/-- The star graph on `V` centered at hub vertex `c`: `c` is adjacent to every other vertex and no
two non-hub vertices are adjacent. -/
@[expose] def starGraph {V : Type*} (c : V) : SimpleGraph V where
  Adj u v := (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

theorem isTree_starGraph {V : Type*} (c : V) : (starGraph c).IsTree := by
  have hconn : (starGraph c).Connected := by
    have : Nonempty V := ⟨c⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto : ∀ x : V, (starGraph c).Reachable x c := fun x ↦ by
      by_cases hxc : x = c
      · rw [hxc]
      · exact (show (starGraph c).Adj x c from Or.inr ⟨rfl, hxc⟩).reachable
    exact (hto u).trans (hto v).symm
  have hacyc : (starGraph c).IsAcyclic := by
    intro x p hp
    have hdeg1 : ∀ y : V, y ≠ c → ((starGraph c).neighborSet y).Subsingleton := by
      intro y hy z₁ hz₁ z₂ hz₂
      have h1 : z₁ = c := by
        rcases hz₁ with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hy h).elim
        · exact h
      have h2 : z₂ = c := by
        rcases hz₂ with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hy h).elim
        · exact h
      exact h1.trans h2.symm
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ z _ hxz q =>
      classical
      have hxz_ne : x ≠ z := (starGraph c).ne_of_adj hxz
      by_cases hxc : x = c
      · have hzc : z ≠ c := by
          subst hxc
          exact hxz_ne.symm
        have hzMem : z ∈ (Walk.cons hxz q).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support q)
        exact hp.isTrail.notMem_support_of_subsingleton_neighborSet
          hxz_ne.symm hxz_ne.symm (hdeg1 z hzc) hzMem
      · have hzMem : z ∈ (Walk.cons hxz q).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support q)
        have hp' : ((Walk.cons hxz q).rotate z hzMem).IsCycle := hp.rotate hzMem
        have hxMem : x ∈ ((Walk.cons hxz q).rotate z hzMem).support :=
          (Walk.mem_support_rotate_iff _ _ _).mpr (Walk.start_mem_support _)
        exact hp'.isTrail.notMem_support_of_subsingleton_neighborSet
          hxz_ne hxz_ne (hdeg1 x hxc) hxMem
  exact ⟨hconn, hacyc⟩

theorem leafSet_starGraph {V : Type*} [Finite V] {c : V}
    (h3 : 3 ≤ Nat.card V) : leafSet (starGraph c) = {v : V | v ≠ c} := by
  ext v
  simp only [mem_leafSet, Set.mem_ofPred_eq]
  by_cases hvc : v = c
  · subst hvc
    have hnbr : (starGraph v).neighborSet v = {w : V | w ≠ v} := by
      ext w; simp [starGraph]
    rw [hnbr]
    have hcard : ({w : V | w ≠ v} : Set V).ncard + 1 = Nat.card V := by
      have hcompl : ({w : V | w ≠ v} : Set V) = Set.univ \ {v} := by ext w; simp
      rw [hcompl, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ v)) (Set.toFinite _),
        Set.ncard_univ, Set.ncard_singleton]
      omega
    constructor
    · intro h; omega
    · intro h; exact (h rfl).elim
  · have hnbr : (starGraph c).neighborSet v = {c} := by
      ext w
      simp only [mem_neighborSet, starGraph, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨rfl, _⟩)
        · exact (hvc h).elim
        · rfl
      · rintro rfl; exact Or.inr ⟨rfl, hvc⟩
    rw [hnbr, Set.ncard_singleton]
    exact ⟨fun _ ↦ hvc, fun _ ↦ rfl⟩

/-! ### 2. Infinite Tightness Family Generalizing Figure 4 (`main.tex:566-571`) -/

/-- The `(2k + 1)`-vertex tightness graph generalizing Figure 4 (`main.tex:566-571`):
vertex `0` is the start vertex `a`, vertex `1` is the universal hub `c` (adjacent to all other
`2k` vertices), and the solid tree `T` consists of `0 ~ 1`, `0 ~ 2`, and `2i ~ 2i+1, 2i ~ 2i+2`
for `1 ≤ i < k`. -/
@[expose] def tightGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v :=
    (u.1 = 1 ∧ v.1 ≠ 1) ∨ (v.1 = 1 ∧ u.1 ≠ 1) ∨
    (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2) ∨
    (∃ i : ℕ, 1 ≤ i ∧ i < k ∧
      ((u.1 = 2 * i ∧ (v.1 = 2 * i + 1 ∨ v.1 = 2 * i + 2)) ∨
       (v.1 = 2 * i ∧ (u.1 = 2 * i + 1 ∨ u.1 = 2 * i + 2))))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | ⟨i, hi1, hik, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi1, hik, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi1, hik, Or.inl h⟩)))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨i, _, _, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩ <;> omega⟩

/-- Adjacency characterization for the tightness graph `tightGraph k`. -/
theorem tightGraph_adj_iff (k : ℕ) (u v : Fin (2 * k + 1)) :
    (tightGraph k).Adj u v ↔
      (u.1 = 1 ∧ v.1 ≠ 1) ∨ (v.1 = 1 ∧ u.1 ≠ 1) ∨
      (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i < k ∧
        ((u.1 = 2 * i ∧ (v.1 = 2 * i + 1 ∨ v.1 = 2 * i + 2)) ∨
         (v.1 = 2 * i ∧ (u.1 = 2 * i + 1 ∨ u.1 = 2 * i + 2)))) :=
  Iff.rfl

/-- Recursive partial tree sequence for `tightGraph k`, expanding `0, 2, 4, ..., 2*(k-1)`. -/
private def tightTreeSeq (k : ℕ) : ∀ (j : ℕ), j ≤ k → (tightGraph k).Subgraph
  | 0, _ => (tightGraph k).singletonSubgraph ⟨0, by omega⟩
  | j + 1, hj => expandSubgraph (tightGraph k) (tightTreeSeq k j (by omega)) ⟨2 * j, by omega⟩

private theorem tightTreeSeq_verts {k : ℕ} (hk : 2 ≤ k) :
    ∀ (j : ℕ) (hj : j ≤ k),
      (tightTreeSeq k j hj).verts = {v : Fin (2 * k + 1) | v.1 ≤ 2 * j}
  | 0, _ => by
    ext v
    simp only [tightTreeSeq, SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Fin.ext_iff]
    omega
  | j + 1, hj => by
    have hprev := tightTreeSeq_verts hk j (by omega)
    have hu : (⟨2 * j, by omega⟩ : Fin (2 * k + 1)) ∈ (tightTreeSeq k j (by omega)).verts := by
      rw [hprev]; simp
    rw [tightTreeSeq, verts_expandSubgraph (tightGraph k) hu, hprev]
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_outsideNeighbors, tightGraph_adj_iff]
    constructor
    · rintro (hv | ⟨hvgt, hadj⟩)
      · omega
      · rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨i, hi1, hik, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩ <;> omega
    · intro hv
      by_cases hle : v.1 ≤ 2 * j
      · exact Or.inl hle
      · refine Or.inr ⟨by rw [hprev]; exact hle, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hv12 : v.1 = 1 ∨ v.1 = 2 := by omega
          rcases hv12 with hv1 | hv2
          · exact Or.inr (Or.inl ⟨hv1, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hv2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, by omega,
            Or.inl ⟨rfl, if h1 : v.1 = 2 * j + 1 then Or.inl h1 else Or.inr (by omega)⟩⟩)))

private theorem outsideNeighbors_tightTreeSeq {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : j < k) :
    outsideNeighbors (tightGraph k) (tightTreeSeq k j (by omega)) ⟨2 * j, by omega⟩ =
      {⟨2 * j + 1, by omega⟩, ⟨2 * j + 2, by omega⟩} := by
  ext v
  simp only [mem_outsideNeighbors, tightTreeSeq_verts hk j (by omega),
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, tightGraph_adj_iff]
  constructor
  · rintro ⟨hvgt, hadj⟩
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨i, hi1, hik, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩ <;> omega
  · rintro (hv1 | hv2)
    · refine ⟨by omega, ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inr (Or.inl ⟨hv1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, hj, Or.inl ⟨rfl, Or.inl hv1⟩⟩)))
    · refine ⟨by omega, ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inr (Or.inr (Or.inl ⟨rfl, hv2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, hj, Or.inl ⟨rfl, Or.inr hv2⟩⟩)))

/-- **Tightness Family (`main.tex:566-571`, generalizing Figure 4)**:
for every `k ≥ 2`, `tightGraph k` on `2k + 1` vertices is a connected cyclic simple graph
admitting a valid execution trace `tr` of Figure 1 with `|L(T)| = k + 1` and a spanning star `R`
with `|L(R)| = 2k = 2|L(T)| - 2`. -/
theorem tightness_family (k : ℕ) (hk : 2 ≤ k) :
    (tightGraph k).Connected ∧
      ∃ tr : TreeAlgoTrace (tightGraph k) ⟨0, by omega⟩,
        (leafSet tr.outputTree).ncard = k + 1 ∧
        ∃ R : SimpleGraph (Fin (2 * k + 1)),
          (tightGraph k).IsSpanningTree R ∧
          (leafSet R).ncard = 2 * k ∧
          (leafSet R).ncard + 2 = 2 * (leafSet tr.outputTree).ncard := by
  let hub : Fin (2 * k + 1) := ⟨1, by omega⟩
  have hstar_le : starGraph hub ≤ tightGraph k := fun u v h ↦ by
    rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · exact Or.inl ⟨rfl, fun h1 ↦ hne (Fin.ext h1)⟩
    · exact Or.inr (Or.inl ⟨rfl, fun h1 ↦ hne (Fin.ext h1)⟩)
  have hstar_tree : (starGraph hub).IsTree := isTree_starGraph hub
  have hG_conn : (tightGraph k).Connected :=
    hstar_tree.connected.mono hstar_le
  have hdeg0 : 2 ≤ ((tightGraph k).neighborSet ⟨0, by omega⟩).ncard := by
    have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (2 * k + 1))) ⊆
        (tightGraph k).neighborSet ⟨0, by omega⟩ := by
      intro v hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hne12 : (⟨1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h2 : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (2 * k + 1))).ncard = 2 :=
      Set.ncard_pair hne12
    calc
      2 = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (2 * k + 1))).ncard := h2.symm
      _ ≤ ((tightGraph k).neighborSet ⟨0, by omega⟩).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  have hW2 : ∀ j : Fin k,
      (⟨2 * j.1, by omega⟩ : Fin (2 * k + 1)) ∈
        W2 (tightGraph k) (tightTreeSeq k j.1 (by omega)) := by
    intro j
    refine ⟨by rw [tightTreeSeq_verts hk j.1 (by omega)]; simp, ?_⟩
    have hne : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * j.1 + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [outsideNeighbors_tightTreeSeq hk j.1 j.2, Set.ncard_pair hne]
  let tr : TreeAlgoTrace (tightGraph k) ⟨0, by omega⟩ :=
    { deg_root_ge_two := hdeg0
      steps := k
      tree := fun j ↦ tightTreeSeq k j.1 (Nat.le_of_lt_succ j.2)
      expanded := fun j ↦ ⟨2 * j.1, by omega⟩
      tree_zero := rfl
      tree_succ := fun j ↦ rfl
      verts_last := by
        change (tightTreeSeq k k le_rfl).verts = Set.univ
        rw [tightTreeSeq_verts hk k le_rfl]
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        omega
      joinOrder := fun v ↦ v.1
      joinOrder_injective := Fin.val_injective
      joinOrder_step_lt := fun j x y hx hy ↦ by
        change x ∈ (tightTreeSeq k j.1 (by omega)).verts at hx
        change y ∉ (tightTreeSeq k j.1 (by omega)).verts at hy
        rw [tightTreeSeq_verts hk j.1 (by omega)] at hx hy
        simp only [Set.mem_ofPred_eq] at hx hy
        omega
      choice_rule := fun j ↦
        ⟨fun _ ↦ hW2 j,
         fun h2e _ ↦ by
           have hm : (⟨2 * j.1, by omega⟩ : Fin (2 * k + 1)) ∈
               W2 (tightGraph k) (tightTreeSeq k j.castSucc.1 (by omega)) := hW2 j
           rw [h2e] at hm
           exact hm.elim,
         fun h2e _ ↦ by
           have hm : (⟨2 * j.1, by omega⟩ : Fin (2 * k + 1)) ∈
               W2 (tightGraph k) (tightTreeSeq k j.castSucc.1 (by omega)) := hW2 j
           rw [h2e] at hm
           exact hm.elim⟩ }
  have hleafT : (leafSet tr.outputTree).ncard = k + 1 := by
    have hset : leafSet tr.outputTree = Set.univ \ Set.range tr.expanded := by
      ext v
      rw [tr.mem_leafSet_outputTree_iff_not_expanded]
      simp [Set.mem_range]
    have hrange : (Set.range tr.expanded).ncard = k := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ tr.expanded_injective,
        Set.ncard_univ, Nat.card_fin]
    rw [hset, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _),
      Set.ncard_univ, Nat.card_fin, hrange]
    omega
  have hleafR : (leafSet (starGraph hub)).ncard = 2 * k := by
    rw [leafSet_starGraph (by rw [Nat.card_fin]; omega)]
    have hcompl : ({v : Fin (2 * k + 1) | v ≠ hub} : Set (Fin (2 * k + 1))) =
        Set.univ \ {hub} := by ext v; simp
    rw [hcompl, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ hub)) (Set.toFinite _),
      Set.ncard_univ, Nat.card_fin, Set.ncard_singleton]
    omega
  exact ⟨hG_conn, tr, hleafT, starGraph hub, ⟨hstar_le, hstar_tree⟩, hleafR, by omega⟩

/-- **Concrete Figure 4 Tightness Witness (`main.tex:566-571`)**:
on the `11`-vertex graph `tightGraph 5`, Figure 1 outputs a spanning tree `T` with `|L(T)| = 6`,
while the spanning star `R` centered at the universal hub has `|L(R)| = 10 = 2|L(T)| - 2`. -/
theorem tightness_figure4 :
    (tightGraph 5).Connected ∧
      ∃ tr : TreeAlgoTrace (tightGraph 5) ⟨0, by omega⟩,
        (leafSet tr.outputTree).ncard = 6 ∧
        ∃ R : SimpleGraph (Fin 11),
          (tightGraph 5).IsSpanningTree R ∧ (leafSet R).ncard = 10 := by
  obtain ⟨hconn, tr, hT, R, hR, hR10, _⟩ := tightness_family 5 (by decide)
  exact ⟨hconn, tr, hT, R, hR, hR10⟩

/-! ### 3. Formalization Note Witnesses (`main.tex:435-438`, `main.tex:593-596`) -/

/-- **Counterexample to Literal Printed Equation (3) (`main.tex:435-438`)**:
on `G = K_{1,2}` (`starGraph 0` on `Fin 3`, with `d_G(0) = 2`), Algorithm `tree(G)` produces
`outputTree = rankForest = G`, so for the spanning tree `R = G`,
`L(R) ∩ L(F) = {1, 2} ≠ ∅`, refuting the literal equation `L(R) ∩ L(F) = ∅` while confirming the
sharp repair `repaired_equation3` (`L(R) ∩ V(R') ∩ L(F) = ∅`). -/
theorem counterexample_equation3_literal :
    ∃ (G : SimpleGraph (Fin 3)) (tr : TreeAlgoTrace G 0) (R : SimpleGraph (Fin 3)),
      G.IsSpanningTree R ∧ (leafSet R ∩ leafSet tr.rankForest).Nonempty := by
  let G : SimpleGraph (Fin 3) := starGraph 0
  have htree : G.IsTree := isTree_starGraph 0
  have hdeg0 : 2 ≤ (G.neighborSet 0).ncard := by
    have hnbr : G.neighborSet 0 = {1, 2} := by
      ext v
      fin_cases v <;> simp [G, starGraph]
    rw [hnbr, Set.ncard_pair (by decide)]
  let T0 : G.Subgraph := G.singletonSubgraph 0
  let T1 : G.Subgraph := expandSubgraph G T0 0
  have hT1_verts : T1.verts = Set.univ := by
    have h0 : (0 : Fin 3) ∈ T0.verts := rfl
    rw [verts_expandSubgraph G h0]
    ext v
    fin_cases v <;> simp [T0, mem_outsideNeighbors, G, starGraph]
  have h0_W2 : (0 : Fin 3) ∈ W2 G T0 := by
    refine ⟨rfl, ?_⟩
    have hout : outsideNeighbors G T0 0 = {1, 2} := by
      ext v
      fin_cases v <;> simp [T0, mem_outsideNeighbors, G, starGraph]
    rw [hout, Set.ncard_pair (by decide)]
  let tr : TreeAlgoTrace G 0 :=
    { deg_root_ge_two := hdeg0
      steps := 1
      tree := fun j ↦ if j.1 = 0 then T0 else T1
      expanded := fun _ ↦ 0
      tree_zero := rfl
      tree_succ := fun j ↦ by fin_cases j; rfl
      verts_last := hT1_verts
      joinOrder := fun v ↦ v.1
      joinOrder_injective := Fin.val_injective
      joinOrder_step_lt := fun j x y hx hy ↦ by
        fin_cases j
        have hx0 : x = 0 := by simpa [T0] using hx
        have hy0 : y ≠ 0 := fun h ↦ hy (by simpa [T0] using h)
        subst hx0
        fin_cases y <;> simp at hy0 ⊢
      choice_rule := fun j ↦ by
        fin_cases j
        exact ⟨fun _ ↦ h0_W2, fun h2e _ ↦ (h2e ▸ h0_W2).elim, fun h2e _ ↦ (h2e ▸ h0_W2).elim⟩ }
  have hFG : tr.rankForest = G := by
    have hTG : tr.outputTree = G := by
      ext u v
      constructor
      · intro h; exact tr.isSpanningTree_outputTree.1 h
      · intro h
        rw [tr.outputTree_adj_iff]
        change T1.Adj u v
        rw [adj_expandSubgraph G (show (0 : Fin 3) ∈ T0.verts from rfl)]
        rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · exact Or.inr (Or.inl ⟨rfl, fun h0 ↦ hv (by simpa [T0] using h0), Or.inl ⟨rfl, hv⟩⟩)
        · exact Or.inr (Or.inr ⟨rfl, fun h0 ↦ hu (by simpa [T0] using h0), Or.inl ⟨rfl, hu⟩⟩)
    ext u v
    constructor
    · intro h; exact hTG ▸ h.1
    · intro h
      refine ⟨hTG.symm ▸ h, ?_⟩
      -- Every vertex in `Fin 3` has rank `1` because `0` is expanded in `W₂` at step `0`.
      let i0 : Fin tr.steps := ⟨0, Nat.zero_lt_one⟩
      have hi0_W2 : tr.expanded i0 ∈ W2 G (tr.tree i0.castSucc) := h0_W2
      have hr : ∀ x : Fin 3, tr.rank x = 1 := fun x ↦ by
        fin_cases x
        · exact tr.rank_root
        · change tr.rank 1 = 1
          have hout : (1 : Fin 3) ∈ outsideNeighbors G (tr.tree i0.castSucc) (tr.expanded i0) := by
            simp [tr, i0, T0, mem_outsideNeighbors, G, starGraph]
          rw [tr.rank_of_mem_outside_W2 hout hi0_W2]
          exact tr.rank_root
        · change tr.rank 2 = 1
          have hout : (2 : Fin 3) ∈ outsideNeighbors G (tr.tree i0.castSucc) (tr.expanded i0) := by
            simp [tr, i0, T0, mem_outsideNeighbors, G, starGraph]
          rw [tr.rank_of_mem_outside_W2 hout hi0_W2]
          exact tr.rank_root
      rw [hr u, hr v]
  refine ⟨G, tr, G, ⟨le_rfl, htree⟩, 1, ?_⟩
  rw [hFG, Set.inter_self, leafSet_starGraph (by rw [Nat.card_fin])]
  decide

/-- Graph on `Fin 7` witnessing the Section 4 Case 2 boundary guard (`main.tex:593-596`):
edges are `0-1`, `0-2`, `1-3`, `2-4`, `4-5`, `4-6`. -/
private def case2WitnessGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h2, h1⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h2, h1⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h2, h1⟩))))))))))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    exact absurd h (by decide)⟩

/-- **Witness for Section 4 Case 2 Boundary Guard (`main.tex:593-596`)**:
on the connected 7-vertex graph `case2WitnessGraph` with partial subtree `T = expand({0}, 0)`
(`V(T) = {0, 1, 2}`), we have `W₂(T) = ∅`, `2 ∈ W₁(T)` (so `W₁(T) ≠ ∅`), and `1 ∈ W₀(T)` has
`|V_T(1)| = 1` with unique outside neighbor `3` satisfying `|V_{T ∪ E_T(1)}(3)| = 0` (`≠ 1`, yet
`≤ 1`). Thus Case 2 must test `|V_{T ∪ E_T(u)}(v_T(u))| ≤ 1` (not literal `= 1`) to avoid expanding
`1 ∈ W₀(T)` ahead of `2 ∈ W₁(T)`. -/
theorem witness_section4_case2_zero_outside_deg :
    ∃ (G : SimpleGraph (Fin 7)) (T : G.Subgraph),
      G.Connected ∧ T.IsSubtree ∧
      W2 G T = ∅ ∧
      (2 : Fin 7) ∈ W1 G T ∧
      (1 : Fin 7) ∈ W0 G T ∧
      (outsideNeighbors G T 1).ncard = 1 ∧
      (3 : Fin 7) ∈ outsideNeighbors G T 1 ∧
      (outsideNeighbors G (expandSubgraph G T 1) 3).ncard = 0 := by
  let G := case2WitnessGraph
  have hG_conn : G.Connected := by
    have h0 : ∀ v : Fin 7, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.rfl
      · exact (show G.Adj 0 1 by simp [G, case2WitnessGraph]).reachable
      · exact (show G.Adj 0 2 by simp [G, case2WitnessGraph]).reachable
      · exact (show G.Adj 0 1 by simp [G, case2WitnessGraph]).reachable.trans
          (show G.Adj 1 3 by simp [G, case2WitnessGraph]).reachable
      · exact (show G.Adj 0 2 by simp [G, case2WitnessGraph]).reachable.trans
          (show G.Adj 2 4 by simp [G, case2WitnessGraph]).reachable
      · exact (show G.Adj 0 2 by simp [G, case2WitnessGraph]).reachable.trans
          ((show G.Adj 2 4 by simp [G, case2WitnessGraph]).reachable.trans
            (show G.Adj 4 5 by simp [G, case2WitnessGraph]).reachable)
      · exact (show G.Adj 0 2 by simp [G, case2WitnessGraph]).reachable.trans
          ((show G.Adj 2 4 by simp [G, case2WitnessGraph]).reachable.trans
            (show G.Adj 4 6 by simp [G, case2WitnessGraph]).reachable)
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  let T0 : G.Subgraph := G.singletonSubgraph 0
  let T : G.Subgraph := expandSubgraph G T0 0
  have hT_sub : T.IsSubtree :=
    isSubtree_expandSubgraph G (Subgraph.isSubtree_singletonSubgraph G 0) rfl
  have hT_verts : T.verts = {0, 1, 2} := by
    rw [verts_expandSubgraph G (show (0 : Fin 7) ∈ T0.verts from rfl)]
    ext v
    fin_cases v <;> simp [T0, mem_outsideNeighbors, G, case2WitnessGraph]
  have hout0 : outsideNeighbors G T 0 = ∅ := by
    ext v; simp only [mem_outsideNeighbors, hT_verts]; fin_cases v <;> simp [G, case2WitnessGraph]
  have hout1 : outsideNeighbors G T 1 = {3} := by
    ext v; simp only [mem_outsideNeighbors, hT_verts]; fin_cases v <;> simp [G, case2WitnessGraph]
  have hout2 : outsideNeighbors G T 2 = {4} := by
    ext v; simp only [mem_outsideNeighbors, hT_verts]; fin_cases v <;> simp [G, case2WitnessGraph]
  have hW2_empty : W2 G T = ∅ := by
    ext u
    simp only [mem_W2_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hu
    rw [hT_verts] at hu
    rcases hu with rfl | rfl | rfl
    · rw [hout0, Set.ncard_empty]; decide
    · rw [hout1, Set.ncard_singleton]; decide
    · rw [hout2, Set.ncard_singleton]; decide
  have h1_verts : (expandSubgraph G T 1).verts = {0, 1, 2, 3} := by
    rw [verts_expandSubgraph G (by rw [hT_verts]; simp), hT_verts, hout1]
    ext v; fin_cases v <;> simp
  have h2_verts : (expandSubgraph G T 2).verts = {0, 1, 2, 4} := by
    rw [verts_expandSubgraph G (by rw [hT_verts]; simp), hT_verts, hout2]
    ext v; fin_cases v <;> simp
  have hout3_after : outsideNeighbors G (expandSubgraph G T 1) 3 = ∅ := by
    ext v
    simp only [mem_outsideNeighbors, h1_verts]
    fin_cases v <;> simp [G, case2WitnessGraph]
  have hout4_after : outsideNeighbors G (expandSubgraph G T 2) 4 = {5, 6} := by
    ext v
    simp only [mem_outsideNeighbors, h2_verts]
    fin_cases v <;> simp [G, case2WitnessGraph]
  have h2_W1 : (2 : Fin 7) ∈ W1 G T := by
    refine ⟨by rw [hT_verts]; simp, by rw [hout2, Set.ncard_singleton],
      4, by rw [hout2]; simp, ?_⟩
    rw [hout4_after, Set.ncard_pair (by decide)]
  have h1_W0 : (1 : Fin 7) ∈ W0 G T := by
    refine ⟨by rw [hT_verts]; simp, by rw [hout1, Set.ncard_singleton],
      3, by rw [hout1]; simp, ?_⟩
    rw [hout3_after, Set.ncard_empty]; decide
  exact ⟨G, T, hG_conn, hT_sub, hW2_empty, h2_W1, h1_W0,
    by rw [hout1, Set.ncard_singleton], by rw [hout1]; simp,
    by rw [hout3_after, Set.ncard_empty]⟩

end Papers.arxiv_2303_03125
