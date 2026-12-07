module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v2), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Connected Bipartite Vertex Decompositions and Monochromatic Inter-Part Edges

This module formalizes the structural vertex-decomposition lemma and the monochromatic inter-part
edge principle from Section 2 of Raphael Steiner, *"Hadwiger's conjecture and topological bounds"*
(`arXiv:2312.17130v2`):

1. **Connected bipartite vertex decomposition (`exists_bipartite_connected_partition`)**: every
   finite simple graph `G` admits a partition of its vertex set into nonempty parts
   `X_0, ..., X_{n-1}` such that each induced subgraph `G[X_i]` is connected and bipartite with
   independent sides `A_i ⊔ B_i = X_i`, and every vertex `v ∈ X_j` (`i < j`) either has no
   neighbors in `X_i` or has neighbors in both `A_i` and `B_i`.
2. **Walk parity and monochromatic inter-part edges (`part_walk_parity`,
   `proper_on_induce_of_spanning_connected`, `mono_from_both_sides`,
   `exists_mono_adj_between_bipartite_parts`, `exists_mono_adj_between_spanning_trees`)**: on each
   connected bipartite part `X_i = A_i ⊔ B_i`, any Boolean `2`-coloring proper on a connected
   spanning subgraph `T_i` of `G[X_i]` (or on `G[X_i]` itself) aligns with the unique bipartition
   `(A_i, B_i)`; consequently, whenever `G` has an edge between distinct parts `X_i` and `X_j`
   properly `2`-colored by `c`, `G` also has a `c`-monochromatic edge between `X_i` and `X_j`.
3. **Non-bipartite sanity check (`exists_bipartite_connected_partition_completeGraph_fin3`)**: on
   $K_3$, every connected bipartite vertex decomposition requires at least `2` parts.

## Main declarations

* `exists_bipartite_connected_partition`.
* `part_walk_parity`, `proper_on_induce_of_spanning_connected`, `mono_from_both_sides`,
  `exists_mono_adj_between_bipartite_parts`, `exists_mono_adj_between_spanning_trees`.
* `exists_bipartite_connected_partition_completeGraph_fin3`.

## Source correspondence

Corresponds to `main.tex`, Section 2:

* `\label{lemma:decompose}` — `exists_bipartite_connected_partition`.
* Claim $(\ast)$ (`main.tex:209-212`) — `part_walk_parity`,
  `proper_on_induce_of_spanning_connected`, `mono_from_both_sides`,
  `exists_mono_adj_between_bipartite_parts`, `exists_mono_adj_between_spanning_trees`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph

/-! ### 1. Connected Bipartite Vertex Partition -/

section BipartiteConnectedDecomposition

private def IsBipartiteConnectedStep {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (X A B : Fin n → Set V) (U : Set V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
    (⋃ i, X i) = U ∧
    (∀ i : Fin n, (X i).Nonempty ∧ (G.induce (X i)).Connected ∧
      Disjoint (A i) (B i) ∧ A i ∪ B i = X i ∧
      (∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
      (∀ u ∈ B i, ∀ v ∈ B i, ¬ G.Adj u v)) ∧
    (∀ i j : Fin n, i < j → ∀ v ∈ X j,
      (∀ u ∈ X i, ¬ G.Adj v u) ∨
      ((∃ u₁ ∈ A i, G.Adj v u₁) ∧ (∃ u₂ ∈ B i, G.Adj v u₂)))

private lemma induced_connected_insert {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {v u₀ : V} (hu₀ : u₀ ∈ S) (hadj : G.Adj v u₀) :
    (G.induce (insert v S)).Connected := by
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, ⟨⟨v, Set.mem_insert v S⟩⟩⟩
  have hreach_v : ∀ x : (insert v S : Set V),
      Reachable (G.induce (insert v S)) ⟨v, Set.mem_insert v S⟩ x := by
    rintro ⟨x, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxS
    · exact Reachable.refl _
    · obtain ⟨p⟩ := hS.preconnected ⟨u₀, hu₀⟩ ⟨x, hxS⟩
      let f : G.induce S →g G.induce (insert v S) :=
        { toFun := fun z ↦ ⟨z.1, Set.mem_insert_of_mem v z.2⟩
          map_rel' := fun h ↦ h }
      have hadj' : (G.induce (insert v S)).Adj ⟨v, Set.mem_insert v S⟩
          ⟨u₀, Set.mem_insert_of_mem v hu₀⟩ := hadj
      exact Adj.reachable hadj' |>.trans (p.map f).reachable
  exact (hreach_v a).symm.trans (hreach_v b)

private lemma exists_maximal_bipartite_connected {V : Type*} [Finite V] (G : SimpleGraph V)
    {R : Finset V} (hR : R.Nonempty) :
    ∃ (Y : Finset V) (A₀ B₀ : Set V),
      Y ⊆ R ∧ Y.Nonempty ∧ (G.induce (Y : Set V)).Connected ∧
      Disjoint A₀ B₀ ∧ A₀ ∪ B₀ = (Y : Set V) ∧
      (∀ u ∈ A₀, ∀ v ∈ A₀, ¬ G.Adj u v) ∧
      (∀ u ∈ B₀, ∀ v ∈ B₀, ¬ G.Adj u v) ∧
      ∀ v ∈ R, v ∉ Y →
        (∀ u ∈ Y, ¬ G.Adj v u) ∨
        ((∃ u₁ ∈ A₀, G.Adj v u₁) ∧ (∃ u₂ ∈ B₀, G.Adj v u₂)) := by
  cases nonempty_fintype V
  classical
  let ℱ : Finset (Finset V) := Finset.univ.filter fun S ↦
    S ⊆ R ∧ S.Nonempty ∧ (G.induce (S : Set V)).Connected ∧ (G.induce (S : Set V)).Colorable 2
  obtain ⟨v₀, hv₀⟩ := hR
  have hℱ_ne : ℱ.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_subset_iff.mpr hv₀,
      Finset.singleton_nonempty v₀, ?_, ?_⟩⟩
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v₀, by simp⟩⟩⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      subst ha hb
      rfl
    · refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {a b} hadj ↦ ?_⟩
      obtain ⟨_, ha⟩ := a
      obtain ⟨_, hb⟩ := b
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact False.elim (G.loopless.irrefl _ hadj)
  obtain ⟨Y, hY_mem, hY_max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  obtain ⟨_, hYR, hY_ne, hY_conn, hY_col⟩ := Finset.mem_filter.mp hY_mem
  obtain ⟨col⟩ := hY_col
  let A₀ : Set V := {u : V | ∃ hu : u ∈ Y, col ⟨u, hu⟩ = 0}
  let B₀ : Set V := {u : V | ∃ hu : u ∈ Y, col ⟨u, hu⟩ = 1}
  have hdisj : Disjoint A₀ B₀ := by
    rw [Set.disjoint_left]
    rintro u ⟨_, h0⟩ ⟨_, h1⟩
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A₀ ∪ B₀ = (Y : Set V) := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, A₀, B₀]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · match h : col ⟨u, hu⟩ with
      | 0 => exact Or.inl ⟨hu, h⟩
      | 1 => exact Or.inr ⟨hu, h⟩
  have hindA : ∀ u ∈ A₀, ∀ v ∈ A₀, ¬ G.Adj u v := by
    rintro u ⟨hu, hcu⟩ v ⟨hv, hcv⟩ hadj
    have hne := col.valid (G := G.induce (Y : Set V)) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    rw [hcu, hcv] at hne
    exact hne rfl
  have hindB : ∀ u ∈ B₀, ∀ v ∈ B₀, ¬ G.Adj u v := by
    rintro u ⟨hu, hcu⟩ v ⟨hv, hcv⟩ hadj
    have hne := col.valid (G := G.induce (Y : Set V)) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    rw [hcu, hcv] at hne
    exact hne rfl
  refine ⟨Y, A₀, B₀, hYR, hY_ne, hY_conn, hdisj, hunion, hindA, hindB, fun v hvR hvY ↦ ?_⟩
  by_cases hno : ∀ u ∈ Y, ¬ G.Adj v u
  · exact Or.inl hno
  · push Not at hno
    obtain ⟨u₀, hu₀Y, hadj₀⟩ := hno
    right
    by_contra hnot_both
    rw [not_and_or] at hnot_both
    have hS_conn : (G.induce ((insert v Y : Finset V) : Set V)).Connected := by
      rw [Finset.coe_insert]
      exact induced_connected_insert hY_conn hu₀Y hadj₀
    have hS_col : (G.induce ((insert v Y : Finset V) : Set V)).Colorable 2 := by
      rcases hnot_both with hnoA | hnoB
      · push Not at hnoA
        refine ⟨Coloring.mk (fun z ↦ if hz : z.1 ∈ Y then col ⟨z.1, hz⟩ else 0) ?_⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
        rcases Finset.mem_insert.mp ha with rfl | haY <;>
          rcases Finset.mem_insert.mp hb with rfl | hbY
        · exact False.elim (G.loopless.irrefl _ hadj)
        · simp only [hvY, hbY, ↓reduceDIte]
          intro h0
          exact hnoA b ⟨hbY, h0.symm⟩ hadj
        · simp only [haY, hvY, ↓reduceDIte]
          intro h0
          exact hnoA a ⟨haY, h0⟩ hadj.symm
        · simp only [haY, hbY, ↓reduceDIte]
          exact col.valid (v := ⟨a, haY⟩) (w := ⟨b, hbY⟩) hadj
      · push Not at hnoB
        refine ⟨Coloring.mk (fun z ↦ if hz : z.1 ∈ Y then col ⟨z.1, hz⟩ else 1) ?_⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
        rcases Finset.mem_insert.mp ha with rfl | haY <;>
          rcases Finset.mem_insert.mp hb with rfl | hbY
        · exact False.elim (G.loopless.irrefl _ hadj)
        · simp only [hvY, hbY, ↓reduceDIte]
          intro h1
          exact hnoB b ⟨hbY, h1.symm⟩ hadj
        · simp only [haY, hvY, ↓reduceDIte]
          intro h1
          exact hnoB a ⟨haY, h1⟩ hadj.symm
        · simp only [haY, hbY, ↓reduceDIte]
          exact col.valid (v := ⟨a, haY⟩) (w := ⟨b, hbY⟩) hadj
    have hS_mem : insert v Y ∈ ℱ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_subset hvR hYR, Finset.insert_nonempty v Y,
        hS_conn, hS_col⟩
    have hle := hY_max (insert v Y) hS_mem
    rw [Finset.card_insert_of_notMem hvY] at hle
    omega

private lemma exists_bipartite_connected_partition_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ (k : ℕ) (W : Finset V), (Finset.univ \ W).card = k →
      ∃ (n : ℕ) (X A B : Fin n → Set V), IsBipartiteConnectedStep G n X A B ((W : Set V)ᶜ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hcard
    by_cases hk : k = 0
    · subst hk
      have hemp : Finset.univ \ W = ∅ := Finset.card_eq_zero.mp hcard
      have hWc : (W : Set V)ᶜ = ∅ := by
        ext v
        simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_not]
        by_contra hv
        have : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hemp] at this
        exact Finset.notMem_empty v this
      exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hWc],
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hR_ne : (Finset.univ \ W).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨Y, A₀, B₀, hYR, hY_ne, hY_conn, hdisj, hunion, hindA, hindB, hmax⟩ :=
        exists_maximal_bipartite_connected G hR_ne
      let W' : Finset V := W ∪ Y
      have hsub_sdiff : Finset.univ \ W' ⊂ Finset.univ \ W := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, W']
            at hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.1⟩
        · obtain ⟨y, hy⟩ := hY_ne
          have hyR : y ∈ Finset.univ \ W := hYR hy
          rw [← heq] at hyR
          simp only [Finset.mem_sdiff, Finset.mem_union, W'] at hyR
          exact hyR.2 (Or.inr hy)
      have hlt : (Finset.univ \ W').card < k := hcard ▸ Finset.card_lt_card hsub_sdiff
      obtain ⟨m, X', A', B', hdisj', hunion', hpart', hadj'⟩ := ih _ hlt W' rfl
      refine ⟨m + 1, Fin.cases (Y : Set V) X', Fin.cases A₀ A', Fin.cases B₀ B', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            rw [Set.disjoint_left]
            intro x hxY hxX'
            have hxW'c : x ∈ (W' : Set V)ᶜ := hunion' ▸ Set.mem_iUnion.mpr ⟨j', hxX'⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or, W'] at hxW'c
            exact hxW'c.2 hxY
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            rw [Set.disjoint_left]
            intro x hxX' hxY
            have hxW'c : x ∈ (W' : Set V)ᶜ := hunion' ▸ Set.mem_iUnion.mpr ⟨i', hxX'⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or, W'] at hxW'c
            exact hxW'c.2 hxY
          | succ _ =>
            exact hdisj' fun h ↦ hij (congrArg Fin.succ h)
      · ext x
        simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ,
          Set.mem_compl_iff, Finset.mem_coe]
        constructor
        · rintro (hxY | ⟨i', hxX'⟩)
          · exact (Finset.mem_sdiff.mp (hYR hxY)).2
          · have hxW'c : x ∈ (W' : Set V)ᶜ := hunion' ▸ Set.mem_iUnion.mpr ⟨i', hxX'⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or, W'] at hxW'c
            exact hxW'c.1
        · intro hxW
          by_cases hxY : x ∈ Y
          · exact Or.inl hxY
          · right
            have hxW'c : x ∈ (W' : Set V)ᶜ := by
              simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or, W']
              exact ⟨hxW, hxY⟩
            rw [← hunion', Set.mem_iUnion] at hxW'c
            exact hxW'c
      · intro i
        induction i using Fin.cases with
        | zero => exact ⟨hY_ne, hY_conn, hdisj, hunion, hindA, hindB⟩
        | succ i' => exact hpart' i'
      · intro i j hij v hv
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' =>
            simp only [Fin.cases_succ] at hv
            have hvW'c : v ∈ (W' : Set V)ᶜ := hunion' ▸ Set.mem_iUnion.mpr ⟨j', hv⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or, W'] at hvW'c
            have hvR : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW'c.1⟩
            exact hmax v hvR hvW'c.2
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
            simp only [Fin.cases_succ] at hv
            exact hadj' i' j' (Fin.succ_lt_succ_iff.mp hij) v hv

/-- **Connected bipartite decomposition**: every finite simple graph `G` admits a partition of its
vertex set into nonempty sets `X_0, ..., X_{n-1}` such that each `G[X_i]` is connected and
bipartite (`A_i ⊔ B_i = X_i` with `A_i` and `B_i` independent in `G`) and every vertex in `X_j`
(`i < j`) with a neighbor in `X_i` has neighbors in both `A_i` and `B_i`. -/
theorem exists_bipartite_connected_partition {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (X A B : Fin n → Set V),
      Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
      (⋃ i, X i) = Set.univ ∧
      (∀ i : Fin n, (X i).Nonempty ∧ (G.induce (X i)).Connected ∧
        Disjoint (A i) (B i) ∧ A i ∪ B i = X i ∧
        (∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
        (∀ u ∈ B i, ∀ v ∈ B i, ¬ G.Adj u v)) ∧
      (∀ i j : Fin n, i < j → ∀ v ∈ X j,
        (∀ u ∈ X i, ¬ G.Adj v u) ∨
        ((∃ u₁ ∈ A i, G.Adj v u₁) ∧ (∃ u₂ ∈ B i, G.Adj v u₂))) := by
  cases nonempty_fintype V
  classical
  obtain ⟨n, X, A, B, h⟩ := exists_bipartite_connected_partition_aux G (Finset.univ \ ∅).card ∅ rfl
  rw [Finset.coe_empty, Set.compl_empty] at h
  exact ⟨n, X, A, B, h⟩

end BipartiteConnectedDecomposition

/-! ### 2. Walk Parity and Monochromatic Inter-Part Edges -/

section MonochromaticInterPartEdges

private lemma bip_side_flip {V : Type*} {G : SimpleGraph V} {X A B : Set V}
    (hunion : A ∪ B = X)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    (u ∈ A) ↔ (v ∉ A) := by
  refine ⟨fun huA hvA ↦ hindA u huA v hvA hadj, fun hvA ↦ ?_⟩
  rcases hunion.symm ▸ hu with huA | huB
  · exact huA
  · rcases hunion.symm ▸ hv with hvA' | hvB
    · exact False.elim (hvA hvA')
    · exact False.elim (hindB u huB v hvB hadj)

private lemma spanning_walk_parity_aux {V : Type*} {G : SimpleGraph V} {X A B : Set V}
    (hunion : A ∪ B = X)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {T : SimpleGraph X} (hT_sub : ∀ ⦃a b : X⦄, T.Adj a b → G.Adj a.1 b.1)
    {c : V → Bool} (hT_prop : ∀ ⦃a b : X⦄, T.Adj a b → c a.1 ≠ c b.1)
    {a b : X} (p : T.Walk a b) :
    (a.1 ∈ A ↔ b.1 ∈ A) ↔ (c a.1 = c b.1) := by
  induction p with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  | @cons u v w hadj _ ih =>
    have hstepA : u.1 ∈ A ↔ v.1 ∉ A :=
      bip_side_flip hunion hindA hindB u.2 v.2 (hT_sub hadj)
    have hstepC : c u.1 ≠ c v.1 := hT_prop hadj
    by_cases hv : v.1 ∈ A <;> cases hcu : c u.1 <;> cases hcv : c v.1 <;>
      cases hcw : c w.1 <;> simp_all

/-- Along any connected induced bipartite part `X = A ∪ B` (with `A` and `B` independent in `G`),
any Boolean `2`-coloring `c` proper on `G[X]` assigns equal colors to two vertices of `X` if and
only if they lie on the same side of `(A, B)`. -/
theorem part_walk_parity {V : Type*} {G : SimpleGraph V} {X A B : Set V}
    (hconn : (G.induce X).Connected) (hunion : A ∪ B = X)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {c : V → Bool} (hprop : ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v → c u ≠ c v)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ X) (hu₂ : u₂ ∈ X) :
    (u₁ ∈ A ↔ u₂ ∈ A) ↔ (c u₁ = c u₂) := by
  obtain ⟨p⟩ := hconn.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  exact spanning_walk_parity_aux hunion hindA hindB (fun {_ _} h ↦ h)
    (fun {a b} h ↦ hprop a.2 b.2 h) p

/-- If `X = A ∪ B` is bipartite in `G` (`A` and `B` independent in `G`) and `T` is a connected
spanning subgraph of `G[X]` (for example, a spanning tree of `G[X]`), then any Boolean
`2`-coloring `c` proper on `T` is automatically proper on the entire induced subgraph `G[X]`. -/
theorem proper_on_induce_of_spanning_connected {V : Type*} {G : SimpleGraph V} {X A B : Set V}
    (hunion : A ∪ B = X)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {T : SimpleGraph X} (hT_conn : T.Connected)
    (hT_sub : ∀ ⦃a b : X⦄, T.Adj a b → G.Adj a.1 b.1)
    {c : V → Bool} (hT_prop : ∀ ⦃a b : X⦄, T.Adj a b → c a.1 ≠ c b.1) :
    ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v → c u ≠ c v := by
  intro u v hu hv hadj heq
  obtain ⟨p⟩ := hT_conn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hiff := (spanning_walk_parity_aux hunion hindA hindB hT_sub hT_prop p).mpr heq
  have hflip := bip_side_flip hunion hindA hindB hu hv hadj
  tauto

/-- If `X = A ⊔ B` induces a connected bipartite subgraph of `G`, `c : V → Bool` is proper on
`G[X]`, and `v` has a neighbor `u₁ ∈ A` and a neighbor `u₂ ∈ B`, then `v` has a neighbor `u ∈ X`
of the same `c`-color (`c v = c u`). -/
theorem mono_from_both_sides {V : Type*} {G : SimpleGraph V} {X A B : Set V}
    (hconn : (G.induce X).Connected) (hdisj : Disjoint A B) (hunion : A ∪ B = X)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {c : V → Bool} (hprop : ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v → c u ≠ c v)
    {v u₁ u₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ B) (hadj₁ : G.Adj v u₁) (hadj₂ : G.Adj v u₂) :
    ∃ u ∈ X, G.Adj v u ∧ c v = c u := by
  have hu₁X : u₁ ∈ X := hunion ▸ Or.inl hu₁
  have hu₂X : u₂ ∈ X := hunion ▸ Or.inr hu₂
  have hu₂_notA : u₂ ∉ A := Set.disjoint_right.mp hdisj hu₂
  have hne : c u₁ ≠ c u₂ := by
    intro heq
    have hiff := part_walk_parity hconn hunion hindA hindB hprop hu₁X hu₂X
    exact hu₂_notA ((hiff.mpr heq).mp hu₁)
  cases h1 : c u₁ <;> cases h2 : c u₂
  · exact False.elim (hne (h1.trans h2.symm))
  · cases c v
    · exact ⟨u₁, hu₁X, hadj₁, by simp [h1]⟩
    · exact ⟨u₂, hu₂X, hadj₂, by simp [h2]⟩
  · cases c v
    · exact ⟨u₂, hu₂X, hadj₂, by simp [h2]⟩
    · exact ⟨u₁, hu₁X, hadj₁, by simp [h1]⟩
  · exact False.elim (hne (h1.trans h2.symm))

/-- **Monochromatic edge between bipartite decomposition parts**: in a connected bipartite
decomposition `(X, A, B)` where every vertex in a later part `X_j` (`i < j`) adjacent to `X_i` has
neighbors in both `A_i` and `B_i`, if `i ≠ j`, `c : V → Bool` is proper on `G[X_i]` and on
`G[X_j]`, and `G` has an edge between `a ∈ X_i` and `b ∈ X_j`, then `G` also has a
`c`-monochromatic edge between `X_i` and `X_j`. -/
theorem exists_mono_adj_between_bipartite_parts {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {X A B : Fin n → Set V}
    (hpart : ∀ k : Fin n, (X k).Nonempty ∧ (G.induce (X k)).Connected ∧
      Disjoint (A k) (B k) ∧ A k ∪ B k = X k ∧
      (∀ u ∈ A k, ∀ v ∈ A k, ¬ G.Adj u v) ∧
      (∀ u ∈ B k, ∀ v ∈ B k, ¬ G.Adj u v))
    (hadj_step : ∀ i' j' : Fin n, i' < j' → ∀ v ∈ X j',
      (∀ u ∈ X i', ¬ G.Adj v u) ∨
      ((∃ u₁ ∈ A i', G.Adj v u₁) ∧ (∃ u₂ ∈ B i', G.Adj v u₂)))
    {c : V → Bool} {i j : Fin n}
    (hprop_i : ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v → c u ≠ c v)
    (hprop_j : ∀ ⦃u v : V⦄, u ∈ X j → v ∈ X j → G.Adj u v → c u ≠ c v)
    (hij : i ≠ j) {a b : V} (ha : a ∈ X i) (hb : b ∈ X j) (hab : G.Adj a b) :
    ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v ∧ c u = c v := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rcases hadj_step i j hlt b hb with hno | ⟨⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩⟩
    · exact False.elim (hno a ha hab.symm)
    · obtain ⟨_, hconn, hdisj, hunion, hindA, hindB⟩ := hpart i
      obtain ⟨u, hu, hbu, hcu⟩ :=
        mono_from_both_sides hconn hdisj hunion hindA hindB hprop_i hu₁ hu₂ hadj₁ hadj₂
      exact ⟨u, hu, b, hb, hbu.symm, hcu.symm⟩
  · exact False.elim (hij rfl)
  · rcases hadj_step j i hgt a ha with hno | ⟨⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩⟩
    · exact False.elim (hno b hb hab)
    · obtain ⟨_, hconn, hdisj, hunion, hindA, hindB⟩ := hpart j
      obtain ⟨v, hv, hav, hcv⟩ :=
        mono_from_both_sides hconn hdisj hunion hindA hindB hprop_j hu₁ hu₂ hadj₁ hadj₂
      exact ⟨a, ha, v, hv, hav, hcv⟩

/-- Spanning-tree formulation of the monochromatic inter-part edge principle on a subset
`I ⊆ Fin n`: if `T k` is a connected spanning subgraph (such as a spanning tree) of `G[X k]` for
each `k ∈ I`, and `c : V → Bool` properly `2`-colors `T k` for every `k ∈ I`, then any `G`-edge
between `X i` and `X j` (`i, j ∈ I`, `i ≠ j`) implies a `c`-monochromatic `G`-edge between `X i`
and `X j`. -/
theorem exists_mono_adj_between_spanning_trees {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {X A B : Fin n → Set V}
    (hpart : ∀ k : Fin n, (X k).Nonempty ∧ (G.induce (X k)).Connected ∧
      Disjoint (A k) (B k) ∧ A k ∪ B k = X k ∧
      (∀ u ∈ A k, ∀ v ∈ A k, ¬ G.Adj u v) ∧
      (∀ u ∈ B k, ∀ v ∈ B k, ¬ G.Adj u v))
    (hadj_step : ∀ i' j' : Fin n, i' < j' → ∀ v ∈ X j',
      (∀ u ∈ X i', ¬ G.Adj v u) ∨
      ((∃ u₁ ∈ A i', G.Adj v u₁) ∧ (∃ u₂ ∈ B i', G.Adj v u₂)))
    {I : Set (Fin n)} {T : ∀ k : Fin n, SimpleGraph (X k)}
    (hT_conn : ∀ k ∈ I, (T k).Connected)
    (hT_sub : ∀ k ∈ I, ∀ ⦃u v : X k⦄, (T k).Adj u v → G.Adj u.1 v.1)
    {c : V → Bool} (hT_prop : ∀ k ∈ I, ∀ ⦃u v : X k⦄, (T k).Adj u v → c u.1 ≠ c v.1)
    {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    {a b : V} (ha : a ∈ X i) (hb : b ∈ X j) (hab : G.Adj a b) :
    ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v ∧ c u = c v := by
  obtain ⟨_, _, _, hunion_i, hindA_i, hindB_i⟩ := hpart i
  obtain ⟨_, _, _, hunion_j, hindA_j, hindB_j⟩ := hpart j
  exact exists_mono_adj_between_bipartite_parts hpart hadj_step
    (proper_on_induce_of_spanning_connected hunion_i hindA_i hindB_i
      (hT_conn i hi) (hT_sub i hi) (hT_prop i hi))
    (proper_on_induce_of_spanning_connected hunion_j hindA_j hindB_j
      (hT_conn j hj) (hT_sub j hj) (hT_prop j hj))
    hij ha hb hab

end MonochromaticInterPartEdges

/-! ### 3. Concrete Non-Bipartite Decomposition Witness -/

section ConcreteWitness

/-- On $K_3$, a connected bipartite vertex decomposition exists and necessarily uses at least `2`
parts (since $K_3$ is not bipartite). -/
theorem exists_bipartite_connected_partition_completeGraph_fin3 :
    ∃ (n : ℕ) (X A B : Fin n → Set (Fin 3)),
      2 ≤ n ∧
      Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
      (⋃ i, X i) = Set.univ ∧
      (∀ i : Fin n, (X i).Nonempty ∧ ((completeGraph (Fin 3)).induce (X i)).Connected ∧
        Disjoint (A i) (B i) ∧ A i ∪ B i = X i ∧
        (∀ u ∈ A i, ∀ v ∈ A i, ¬ (completeGraph (Fin 3)).Adj u v) ∧
        (∀ u ∈ B i, ∀ v ∈ B i, ¬ (completeGraph (Fin 3)).Adj u v)) ∧
      (∀ i j : Fin n, i < j → ∀ v ∈ X j,
        (∀ u ∈ X i, ¬ (completeGraph (Fin 3)).Adj v u) ∨
        ((∃ u₁ ∈ A i, (completeGraph (Fin 3)).Adj v u₁) ∧
          (∃ u₂ ∈ B i, (completeGraph (Fin 3)).Adj v u₂))) := by
  obtain ⟨n, X, A, B, hdisj, hunion, hpart, hadj⟩ :=
    exists_bipartite_connected_partition (completeGraph (Fin 3))
  refine ⟨n, X, A, B, ?_, hdisj, hunion, hpart, hadj⟩
  by_contra hlt
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · have hmem : (0 : Fin 3) ∈ (⋃ i : Fin 0, X i) := hunion ▸ Set.mem_univ 0
    rcases Set.mem_iUnion.mp hmem with ⟨i, _⟩
    exact Fin.elim0 i
  · have hmem : ∀ v : Fin 3, v ∈ X 0 := fun v ↦ by
      have hv : v ∈ (⋃ i : Fin 1, X i) := hunion ▸ Set.mem_univ v
      rcases Set.mem_iUnion.mp hv with ⟨i, hvi⟩
      rwa [Subsingleton.elim i 0] at hvi
    obtain ⟨_, _, _, hunion0, hindA0, hindB0⟩ := hpart 0
    have h0 : (0 : Fin 3) ∈ A 0 ∪ B 0 := hunion0.symm ▸ hmem 0
    have h1 : (1 : Fin 3) ∈ A 0 ∪ B 0 := hunion0.symm ▸ hmem 1
    have h2 : (2 : Fin 3) ∈ A 0 ∪ B 0 := hunion0.symm ▸ hmem 2
    rcases h0 with h0A | h0B <;> rcases h1 with h1A | h1B <;> rcases h2 with h2A | h2B
    · exact hindA0 0 h0A 1 h1A (by decide)
    · exact hindA0 0 h0A 1 h1A (by decide)
    · exact hindA0 0 h0A 2 h2A (by decide)
    · exact hindB0 1 h1B 2 h2B (by decide)
    · exact hindA0 1 h1A 2 h2A (by decide)
    · exact hindB0 0 h0B 2 h2B (by decide)
    · exact hindB0 0 h0B 1 h1B (by decide)
    · exact hindB0 0 h0B 1 h1B (by decide)

end ConcreteWitness

end Papers.arxiv_2312_17130
