module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Edge Constrained Eulerian Extensions",
arXiv:2301.05383 (v1), https://arxiv.org/abs/2301.05383.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations

import PaperLib.Combinatorics.SimpleGraph.EulerianLabeling

/-!
# Stage A: Odd-Degree Matching Reduction and Walk-Length Partition

This module formalizes Stage A of the proof of Theorem 1 in Ghurumuruhan Ganesan,
*"Edge Constrained Eulerian Extensions"* (`arXiv:2301.05383v1`, Section 2), using standard Lean
axioms:

1. **Graph augmentation helpers**: degree and edge-count additivity for disjoint unions of simple
   graphs, single-edge degree and edge-count updates, odd-degree parity updates under adding a
   non-edge, symmetric-difference cancellation on pairs, and `x ^ (3 / 2) = x * Real.sqrt x`.
2. **Odd-degree non-edge matching reduction (`\label{del_not}`) and clique bound
   (`\label{z_bound}`)**: `Papers.«arxiv-2301.05383».exists_odd_reduction` augments a graph `G`
   by a vertex-disjoint matching of non-edges among odd-degree vertices (or a single non-edge when
   all degrees are even) to obtain a supergraph `G₀` whose odd-degree vertices partition into
   `z' ≥ 1` disjoint pairs with `z' = 1 ∨ z' * (2 * z' - 1) ≤ #G.edgeFinset` and
   `G₀.degree w ≤ G.maxDegree + 1`.
3. **Prescribed walk-length partition (`\label{w_def}`)**:
   `Papers.«arxiv-2301.05383».sum_quot_rem_partition` partitions a total edge budget `M` across
   `z' ≥ 1` pairs into nearly equal summands `M / z' + 1` and `M / z'`.

## Main declarations

- `Papers.«arxiv-2301.05383».rpow_three_halves_eq_mul_sqrt`
- `Papers.«arxiv-2301.05383».degree_sup_of_disjoint`
- `Papers.«arxiv-2301.05383».card_edgeFinset_sup_of_disjoint`
- `Papers.«arxiv-2301.05383».card_edgeFinset_sup_edge_eq`
- `Papers.«arxiv-2301.05383».degree_edge_of_ne`
- `Papers.«arxiv-2301.05383».odd_degree_sup_edge_iff`
- `Papers.«arxiv-2301.05383».symmDiff_singleton_pair`
- `Papers.«arxiv-2301.05383».exists_odd_reduction`
- `Papers.«arxiv-2301.05383».sum_quot_rem_partition`

## Source correspondence

- Proof of Theorem 1, Stage A (`arXiv:2301.05383v1`, Section 2): odd-degree matching reduction
  `\label{del_not}` and clique size bound `\label{z_bound}` (`exists_odd_reduction`); walk-length
  partition `\label{w_def}` (`sum_quot_rem_partition`).
-/

public section

namespace Papers.arxiv_2301_05383

open Finset SimpleGraph

section GraphAugmentationHelpers

/-- For nonnegative real `x`, the power `x ^ (3 / 2)` equals `x * Real.sqrt x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma degree_congr_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (w : V)
    {_ : Fintype (G₁.neighborSet w)} {_ : Fintype (G₂.neighborSet w)} :
    G₁.degree w = G₂.degree w := by
  subst h; congr!

/-- The degree of a vertex in the union of two edge-disjoint simple graphs is the sum of its
degrees in each graph. -/
theorem degree_sup_of_disjoint {V : Type*}
    {G₁ G₂ : SimpleGraph V} (hdisj : Disjoint G₁ G₂) (w : V)
    {_ : Fintype ((G₁ ⊔ G₂).neighborSet w)} [Fintype (G₁.neighborSet w)]
    [Fintype (G₂.neighborSet w)] :
    (G₁ ⊔ G₂).degree w = G₁.degree w + G₂.degree w := by
  classical
  rw [degree_congr_of_eq rfl w (G₂ := G₁ ⊔ G₂), ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
  rw [mem_neighborFinset] at hz₁ hz₂
  have hbot : G₁ ⊓ G₂ ≤ ⊥ := hdisj.le_bot
  exact hbot ⟨hz₁, hz₂⟩

/-- The edge count of the union of two edge-disjoint simple graphs is the sum of their edge
counts. -/
theorem card_edgeFinset_sup_of_disjoint {V : Type*}
    {G₁ G₂ : SimpleGraph V} {_ : Fintype (G₁ ⊔ G₂).edgeSet}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (hdisj : Disjoint G₁ G₂) :
    #(G₁ ⊔ G₂).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset := by
  classical
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_sup,
    Set.ncard_union_eq (disjoint_edgeSet.mpr hdisj) G₁.edgeSet.toFinite G₂.edgeSet.toFinite,
    ← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- Adding a single non-edge between distinct vertices increases the edge count by one. -/
theorem card_edgeFinset_sup_edge_eq {V : Type*}
    {H : SimpleGraph V} {u v : V} {_ : Fintype (H ⊔ edge u v).edgeSet} [Fintype H.edgeSet]
    (hn : ¬ H.Adj u v) (hne : u ≠ v) :
    #(H ⊔ edge u v).edgeFinset = #H.edgeFinset + 1 := by
  classical
  rw [card_edgeFinset_sup_of_disjoint (H.disjoint_edge.mpr hn),
    ← Set.ncard_coe_finset ((edge u v).edgeFinset), coe_edgeFinset, edgeSet_edge_of_ne hne,
    Set.ncard_singleton]

/-- A single-edge graph on distinct vertices `u ≠ v` has degree `1` at `u` and `v` and `0`
elsewhere. -/
theorem degree_edge_of_ne {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (w : V) :
    (edge u v).degree w = if w = u ∨ w = v then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hw : w = u ∨ w = v
  · rcases hw with rfl | rfl
    · have hset : (edge w v).neighborFinset w = {v} := by
        ext z; simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]; grind
      simp [hset]
    · have hset : (edge u w).neighborFinset w = {u} := by
        ext z; simp only [mem_neighborFinset, edge_adj, Finset.mem_singleton]; grind
      simp [hset]
  · have hset : (edge u v).neighborFinset w = ∅ := by
      ext z; simp only [mem_neighborFinset, edge_adj, Finset.notMem_empty]; grind
    simp [hset, hw]

/-- Adding a non-edge `{u, v}` updates the odd-degree vertex set by symmetric difference with
`{u, v}`. -/
theorem odd_degree_sup_edge_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V}
    (hS : ∀ z : V, Odd (H.degree z) ↔ z ∈ S) {u v : V} (hne : u ≠ v) (hn : ¬ H.Adj u v)
    (z : V) :
    Odd ((H ⊔ edge u v).degree z) ↔ z ∈ symmDiff S ({u, v} : Finset V) := by
  have hdisj : Disjoint H (edge u v) := H.disjoint_edge.mpr hn
  rw [degree_sup_of_disjoint hdisj, degree_edge_of_ne hne, Finset.mem_symmDiff,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases hz : z = u ∨ z = v <;> simp [hz, Nat.odd_add_one, hS z]

/-- Taking the symmetric difference of `symmDiff S {a}` with `{a, b}` for `a ≠ b` yields
`symmDiff S {b}`. -/
theorem symmDiff_singleton_pair {V : Type*} [DecidableEq V] (S : Finset V) {a b : V}
    (hab : a ≠ b) : symmDiff (symmDiff S {a}) ({a, b} : Finset V) = symmDiff S {b} := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  grind

end GraphAugmentationHelpers

section StageAOddReduction

private lemma exists_matching_and_clique_of_even_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ (k : ℕ) (S : Finset V), #S = 2 * k →
      ∃ (l : ℕ) (M : SimpleGraph V) (_ : DecidableRel M.Adj) (C₀ : Finset V),
        Disjoint G M ∧ #M.edgeFinset = l ∧ (∀ w : V, M.degree w ≤ 1) ∧
        (∀ w : V, M.degree w = 1 ↔ w ∈ S \ C₀) ∧ C₀ ⊆ S ∧ Even #C₀ ∧ #S = 2 * l + #C₀ ∧
        (∀ x ∈ C₀, ∀ y ∈ C₀, x ≠ y → G.Adj x y) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hempty
    refine ⟨0, ⊥, inferInstance, ∅, disjoint_bot_right, by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, Finset.Subset.refl _, .zero, rfl, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | succ k ih =>
    intro S hS
    by_cases hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y
    · refine ⟨0, ⊥, inferInstance, S, disjoint_bot_right, by simp, fun _ ↦ by simp,
        fun _ ↦ by simp, Finset.Subset.refl _, ⟨k + 1, by omega⟩, by omega, hclique⟩
    · push Not at hclique
      obtain ⟨u, huS, v, hvS, huv_ne, huv_nadj⟩ := hclique
      let S' : Finset V := (S.erase u).erase v
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvS⟩
      have hcard_S' : #S' = 2 * k := by
        have h1 : #(S.erase u) + 1 = #S := Finset.card_erase_add_one huS
        have h2 : #S' + 1 = #(S.erase u) := Finset.card_erase_add_one hv_er
        omega
      obtain ⟨l', M', instM', C₀, hdisj', hcardM', hdeg_le', hdeg_one', hC₀_sub', hC₀_even,
        hS'_eq, hC₀_clique⟩ := ih S' hcard_S'
      let _ : DecidableRel M'.Adj := instM'
      have hu_not_S' : u ∉ S' := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
      have hv_not_S' : v ∉ S' := Finset.notMem_erase v _
      have hu_deg0 : M'.degree u = 0 := by
        have hle := hdeg_le' u
        have hne1 : M'.degree u ≠ 1 :=
          mt (hdeg_one' u).mp fun h ↦ hu_not_S' (Finset.mem_sdiff.mp h).1
        omega
      have hv_deg0 : M'.degree v = 0 := by
        have hle := hdeg_le' v
        have hne1 : M'.degree v ≠ 1 :=
          mt (hdeg_one' v).mp fun h ↦ hv_not_S' (Finset.mem_sdiff.mp h).1
        omega
      have hnM'_uv : ¬ M'.Adj u v := fun hadj ↦ by
        have hpos : 0 < M'.degree u :=
          Finset.card_pos.mpr ⟨v, (M'.mem_neighborFinset u v).mpr hadj⟩
        omega
      have hdisj_M'_edge : Disjoint M' (edge u v) := M'.disjoint_edge.mpr hnM'_uv
      have hS'_sub : S' ⊆ S :=
        (Finset.erase_subset v (S.erase u)).trans (Finset.erase_subset u S)
      have hu_not_C₀ : u ∉ C₀ := fun h ↦ hu_not_S' (hC₀_sub' h)
      have hv_not_C₀ : v ∉ C₀ := fun h ↦ hv_not_S' (hC₀_sub' h)
      refine ⟨l' + 1, M' ⊔ edge u v, inferInstance, C₀,
        disjoint_sup_right.mpr ⟨hdisj', G.disjoint_edge.mpr huv_nadj⟩,
        by rw [card_edgeFinset_sup_edge_eq hnM'_uv huv_ne, hcardM'],
        fun w ↦ ?_, fun w ↦ ?_, hC₀_sub'.trans hS'_sub, hC₀_even, by omega, hC₀_clique⟩
      · rw [degree_sup_of_disjoint hdisj_M'_edge, degree_edge_of_ne huv_ne]
        rcases eq_or_ne w u with rfl | hwu
        · simp [hu_deg0]
        · rcases eq_or_ne w v with rfl | hwv
          · simp [hv_deg0]
          · simp [hwu, hwv, hdeg_le' w]
      · rw [degree_sup_of_disjoint hdisj_M'_edge, degree_edge_of_ne huv_ne]
        rcases eq_or_ne w u with rfl | hwu
        · simp [hu_deg0, huS, hu_not_C₀]
        · rcases eq_or_ne w v with rfl | hwv
          · simp [hv_deg0, hvS, hv_not_C₀]
          · simp only [hwu, hwv, or_self, ↓reduceIte, add_zero]
            rw [hdeg_one' w]
            simp only [S', Finset.mem_sdiff, Finset.mem_erase]
            grind

private lemma clique_size_bound_of_isClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C₀ : Finset V} {z : ℕ}
    (hcard : #C₀ = 2 * z) (hclique : ∀ x ∈ C₀, ∀ y ∈ C₀, x ≠ y → G.Adj x y) :
    z * (2 * z - 1) ≤ #G.edgeFinset := by
  classical
  have hdeg : ∀ x ∈ C₀, 2 * z - 1 ≤ G.degree x := fun x hx ↦ by
    have hsub : C₀.erase x ⊆ G.neighborFinset x := fun y hy ↦ by
      obtain ⟨hne, hyC⟩ := Finset.mem_erase.mp hy
      exact (G.mem_neighborFinset x y).mpr (hclique x hx y hyC hne.symm)
    have h1 : #(C₀.erase x) = 2 * z - 1 := by
      have := Finset.card_erase_add_one hx
      omega
    rw [← h1, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hsum : 2 * (z * (2 * z - 1)) ≤ ∑ v : V, G.degree v := by
    calc 2 * (z * (2 * z - 1))
        = ∑ _ ∈ C₀, (2 * z - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul, Nat.mul_assoc]
      _ ≤ ∑ x ∈ C₀, G.degree x := Finset.sum_le_sum hdeg
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

private lemma split_even_finset_into_pairs {V : Type*} [DecidableEq V] {C₀ : Finset V} {z : ℕ}
    (hcard : #C₀ = 2 * z) :
    ∃ u v : Fin z → V,
      (∀ i j, u i = u j → i = j) ∧
      (∀ i j, v i = v j → i = j) ∧
      (∀ i j, u i ≠ v j) ∧
      Finset.univ.image u ∪ Finset.univ.image v = C₀ := by
  have hcard_coe : Fintype.card C₀ = Fintype.card (Fin (2 * z)) := by
    rw [Fintype.card_coe, hcard, Fintype.card_fin]
  let e : Fin (2 * z) ≃ C₀ := (Fintype.equivOfCardEq hcard_coe).symm
  let u : Fin z → V := fun i ↦ (e ⟨2 * i.1, by omega⟩).1
  let v : Fin z → V := fun i ↦ (e ⟨2 * i.1 + 1, by omega⟩).1
  refine ⟨u, v, fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_, ?_⟩
  · have he := e.injective (Subtype.ext h)
    exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · have he := e.injective (Subtype.ext h)
    exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · have he := e.injective (Subtype.ext h)
    have := congrArg Fin.val he
    dsimp at this
    omega
  · ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [(e _).2, (e _).2]
    · let j : Fin (2 * z) := e.symm ⟨w, hw⟩
      have hj : (e j).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      by_cases hpar : j.1 % 2 = 0
      · refine .inl ⟨⟨j.1 / 2, by omega⟩, ?_⟩
        have hfin : (⟨2 * (j.1 / 2), by omega⟩ : Fin (2 * z)) = j := Fin.ext (by dsimp; omega)
        simpa [u, hfin] using hj
      · refine .inr ⟨⟨j.1 / 2, by omega⟩, ?_⟩
        have hfin : (⟨2 * (j.1 / 2) + 1, by omega⟩ : Fin (2 * z)) = j := Fin.ext (by dsimp; omega)
        simpa [v, hfin] using hj

private lemma exists_odd_reduction_of_even_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ}
    (hn_card : Fintype.card V = n) (hn81 : 81 ≤ n)
    (hΔ_lt : G.maxDegree < n - 1) (hnm : n ≤ m) (hb : #G.edgeFinset ≤ m - n)
    (hT_empty : G.oddDegreeFinset = ∅) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (z' : ℕ) (u v : Fin z' → V),
      1 ≤ z' ∧ G ≤ G₀ ∧ (∀ w : V, G₀.degree w ≤ G.maxDegree + 1) ∧
      #G₀.edgeFinset ≤ m ∧ n / 2 ≤ m - #G₀.edgeFinset ∧
      (z' = 1 ∨ z' * (2 * z' - 1) ≤ #G.edgeFinset) ∧
      (∀ i j, u i = u j → i = j) ∧ (∀ i j, v i = v j → i = j) ∧ (∀ i j, u i ≠ v j) ∧
      (∀ w : V, Odd (G₀.degree w) ↔ w ∈ Finset.univ.image u ∪ Finset.univ.image v) := by
  obtain ⟨u₁, -⟩ : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  let S_non := (Finset.univ.erase u₁) \ G.neighborFinset u₁
  have hsub_nb : G.neighborFinset u₁ ⊆ Finset.univ.erase u₁ := fun y hy ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u₁ y).mp hy)).symm, Finset.mem_univ y⟩
  have hcard_non : 0 < #S_non := by
    dsimp only [S_non]
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_nb
    have h2 : #(Finset.univ.erase u₁) + 1 = n := by
      rw [Finset.card_erase_add_one (Finset.mem_univ u₁), Finset.card_univ, hn_card]
    rw [card_neighborFinset_eq_degree] at h1
    have := G.degree_le_maxDegree u₁; omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hcard_non
  obtain ⟨hv₁_er, hv₁_nnb⟩ := Finset.mem_sdiff.mp hv₁
  have huv_ne : u₁ ≠ v₁ := (Finset.mem_erase.mp hv₁_er).1.symm
  have hnG_uv : ¬ G.Adj u₁ v₁ := fun hadj ↦ hv₁_nnb ((G.mem_neighborFinset u₁ v₁).mpr hadj)
  let u : Fin 1 → V := fun _ ↦ u₁
  let v : Fin 1 → V := fun _ ↦ v₁
  have huv_pair : Finset.univ.image u ∪ Finset.univ.image v = {u₁, v₁} := by ext w; simp [u, v]
  have hdisj_Ge : Disjoint G (edge u₁ v₁) := G.disjoint_edge.mpr hnG_uv
  refine ⟨G ⊔ edge u₁ v₁, inferInstance, 1, u, v, le_rfl, le_sup_left, fun w ↦ ?_,
    by rw [card_edgeFinset_sup_edge_eq hnG_uv huv_ne]; omega,
    by rw [card_edgeFinset_sup_edge_eq hnG_uv huv_ne]; omega,
    .inl rfl, fun i j _ ↦ Subsingleton.elim i j, fun i j _ ↦ Subsingleton.elim i j,
    fun _ _ ↦ huv_ne, fun w ↦ ?_⟩
  · rw [degree_sup_of_disjoint hdisj_Ge, degree_edge_of_ne huv_ne]
    have := G.degree_le_maxDegree w; split_ifs <;> omega
  · rw [huv_pair]
    have hS_emp : ∀ z : V, Odd (G.degree z) ↔ z ∈ (∅ : Finset V) := fun z ↦ by
      rw [← G.mem_oddDegreeFinset z, hT_empty]
    rw [odd_degree_sup_edge_iff hS_emp huv_ne hnG_uv w]; simp [Finset.mem_symmDiff]

/-- Augments a simple graph `G` by a vertex-disjoint matching of non-edges (or a single non-edge
when every vertex of `G` has even degree) to obtain a supergraph `G₀` whose degrees exceed
`G.maxDegree` by at most `1`, whose remaining edge budget `m - #G₀.edgeFinset` is at least `n / 2`,
and whose odd-degree vertices split into `z' ≥ 1` disjoint pairs satisfying
`z' = 1 ∨ z' * (2 * z' - 1) ≤ #G.edgeFinset`. -/
theorem exists_odd_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ}
    (hn_card : Fintype.card V = n) (hn81 : 81 ≤ n)
    (hΔ_lt : G.maxDegree < n - 1) (hnm : n ≤ m) (hb : #G.edgeFinset ≤ m - n) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (z' : ℕ) (u v : Fin z' → V),
      1 ≤ z' ∧ G ≤ G₀ ∧ (∀ w : V, G₀.degree w ≤ G.maxDegree + 1) ∧
      #G₀.edgeFinset ≤ m ∧ n / 2 ≤ m - #G₀.edgeFinset ∧
      (z' = 1 ∨ z' * (2 * z' - 1) ≤ #G.edgeFinset) ∧
      (∀ i j, u i = u j → i = j) ∧ (∀ i j, v i = v j → i = j) ∧ (∀ i j, u i ≠ v j) ∧
      (∀ w : V, Odd (G₀.degree w) ↔ w ∈ Finset.univ.image u ∪ Finset.univ.image v) := by
  obtain ⟨k, hk0⟩ := G.even_card_oddDegreeFinset
  have hk : #G.oddDegreeFinset = 2 * k := by omega
  have hT_le_n : #G.oddDegreeFinset ≤ n := by
    have := G.card_evenDegreeFinset_add_card_oddDegreeFinset; omega
  obtain ⟨l, M, instM, C₀, hdisj, hcardM, hdegM_le, hdegM_one, hC₀_sub, hC₀_even, hT_eq,
    hC₀_clique⟩ := exists_matching_and_clique_of_even_card G k G.oddDegreeFinset hk
  let _ : DecidableRel M.Adj := instM
  obtain ⟨z, hz0⟩ := hC₀_even
  have hz : #C₀ = 2 * z := by omega
  have hM_odd : ∀ w : V, Odd (M.degree w) ↔ w ∈ G.oddDegreeFinset \ C₀ := fun w ↦ by
    refine ⟨fun ⟨q, hq⟩ ↦ (hdegM_one w).mp (by have := hdegM_le w; omega),
      fun hw ↦ (hdegM_one w).mpr hw ▸ odd_one⟩
  by_cases hz1 : 1 ≤ z
  · obtain ⟨u, v, hu_inj, hv_inj, huv_ne, huv_eq⟩ := split_even_finset_into_pairs hz
    refine ⟨G ⊔ M, inferInstance, z, u, v, hz1, le_sup_left, fun w ↦ ?_,
      by rw [card_edgeFinset_sup_of_disjoint hdisj, hcardM]; omega,
      by rw [card_edgeFinset_sup_of_disjoint hdisj, hcardM]; omega,
      .inr (clique_size_bound_of_isClique hz hC₀_clique), hu_inj, hv_inj, huv_ne, fun w ↦ ?_⟩
    · rw [degree_sup_of_disjoint hdisj]
      exact Nat.add_le_add (G.degree_le_maxDegree w) (hdegM_le w)
    · rw [huv_eq, degree_sup_of_disjoint hdisj, Nat.odd_add, ← Nat.not_odd_iff_even]
      have hwT : Odd (G.degree w) ↔ w ∈ G.oddDegreeFinset := (G.mem_oddDegreeFinset w).symm
      have hwM := hM_odd w
      have hsub : ∀ x, x ∈ C₀ → x ∈ G.oddDegreeFinset := fun _ hx ↦ hC₀_sub hx
      rw [hwT, hwM, Finset.mem_sdiff]; grind
  · have hC₀_empty : C₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hC₀_empty
    simp only [Finset.card_empty, add_zero] at hT_eq
    by_cases hl1 : 1 ≤ l
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M.edgeFinset)
      induction e using Sym2.ind with | _ u₁ v₁ =>
        have hadj_uv : M.Adj u₁ v₁ := M.mem_edgeSet.mp (mem_edgeFinset.mp he)
        have huv_ne : u₁ ≠ v₁ := M.ne_of_adj hadj_uv
        let M₀ : SimpleGraph V := M.deleteEdges ({s(u₁, v₁)} : Finset (Sym2 V))
        have hnM₀_uv : ¬ M₀.Adj u₁ v₁ := by simp [M₀, deleteEdges_adj]
        have hM_decomp : M = M₀ ⊔ edge u₁ v₁ := by
          ext x y; simp only [M₀, sup_adj, deleteEdges_adj, Finset.mem_coe,
            Finset.mem_singleton, edge_adj]
          grind [M.adj_symm, M.ne_of_adj]
        have hM₀_le : M₀ ≤ M := M.deleteEdges_le _
        have hdisj_GM₀ : Disjoint G M₀ := hdisj.mono_right hM₀_le
        have hcardM₀ : #M₀.edgeFinset = l - 1 := by
          have h1 : #M₀.edgeFinset + #({s(u₁, v₁)} : Finset (Sym2 V)) = #M.edgeFinset := by
            dsimp only [M₀]; rw [M.edgeFinset_deleteEdges]
            exact Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he)
          rw [Finset.card_singleton] at h1; omega
        let u : Fin 1 → V := fun _ ↦ u₁
        let v : Fin 1 → V := fun _ ↦ v₁
        have huv_pair : Finset.univ.image u ∪ Finset.univ.image v = {u₁, v₁} := by
          ext w; simp [u, v]
        refine ⟨G ⊔ M₀, inferInstance, 1, u, v, le_rfl, le_sup_left, fun w ↦ ?_,
          by rw [card_edgeFinset_sup_of_disjoint hdisj_GM₀, hcardM₀]; omega,
          by rw [card_edgeFinset_sup_of_disjoint hdisj_GM₀, hcardM₀]; omega,
          .inl rfl, fun i j _ ↦ Subsingleton.elim i j, fun i j _ ↦ Subsingleton.elim i j,
          fun _ _ ↦ huv_ne, fun w ↦ ?_⟩
        · rw [degree_sup_of_disjoint hdisj_GM₀]
          have hdeg_le_M : M₀.degree w ≤ M.degree w := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun y hy ↦
              (M.mem_neighborFinset w y).mpr (hM₀_le ((M₀.mem_neighborFinset w y).mp hy))
          exact Nat.add_le_add (G.degree_le_maxDegree w) (le_trans hdeg_le_M (hdegM_le w))
        · rw [huv_pair]
          have hG₀_M : (G ⊔ M₀) ⊔ edge u₁ v₁ = G ⊔ M := by rw [hM_decomp, sup_assoc]
          have hnG₀_uv : ¬ (G ⊔ M₀).Adj u₁ v₁ := by
            rw [sup_adj]; rintro (hG_uv | hM₀_uv)
            exacts [(hdisj.le_bot ⟨hG_uv, hadj_uv⟩).elim, hnM₀_uv hM₀_uv]
          have hGM_even : ∀ z : V, ¬ Odd ((G ⊔ M).degree z) := fun z ↦ by
            rw [degree_sup_of_disjoint hdisj, Nat.odd_add, ← Nat.not_odd_iff_even,
              ← G.mem_oddDegreeFinset z, hM_odd z, Finset.sdiff_empty]
            tauto
          have hstep := odd_degree_sup_edge_iff (H := G ⊔ M₀) (S := (G ⊔ M₀).oddDegreeFinset)
            (fun z ↦ ((G ⊔ M₀).mem_oddDegreeFinset z).symm) huv_ne hnG₀_uv w
          rw [degree_congr_of_eq hG₀_M w] at hstep
          have hnot := mt hstep.mpr (hGM_even w)
          rw [Finset.mem_symmDiff, (G ⊔ M₀).mem_oddDegreeFinset] at hnot; grind
    · exact exists_odd_reduction_of_even_degrees G hn_card hn81 hΔ_lt hnm hb
        (Finset.card_eq_zero.mp (by omega))

/-- Partitioning a natural number `M` across `z' ≥ 1` slots by giving `M / z' + 1` to the first
`M % z'` slots and `M / z'` to the remaining slots sums to `M`. -/
theorem sum_quot_rem_partition {z' M : ℕ} (hz' : 1 ≤ z') :
    (∑ i : Fin z', if i.1 < M % z' then M / z' + 1 else M / z') = M := by
  have hr : M % z' < z' := Nat.mod_lt M hz'
  have hsplit : ∀ i : Fin z',
      (if i.1 < M % z' then M / z' + 1 else M / z') =
        M / z' + if i.1 < M % z' then 1 else 0 := fun _ ↦ by split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hcard : #(Finset.univ.filter fun i : Fin z' ↦ i.1 < M % z') = M % z' := by
    have hbij : #(Finset.univ : Finset (Fin (M % z'))) =
        #(Finset.univ.filter fun i : Fin z' ↦ i.1 < M % z') :=
      Finset.card_bij (fun (j : Fin (M % z')) _ ↦ (⟨j.1, Nat.lt_trans j.2 hr⟩ : Fin z'))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; have := Nat.div_add_mod M z'; omega

end StageAOddReduction

end Papers.arxiv_2301_05383
