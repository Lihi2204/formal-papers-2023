module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07606.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Singleton-Partition Graphs with Minimum Degree Two

Formalization of Section 3 (SP-graphs with minimum degree two) of "Singleton Coalition Graph Chains"
by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan (`arXiv:2304.07606v1`), proved
under standard Lean axioms.

## Main declarations

- **Cycles**: `isSingletonPartitionGraph_cycleGraph_three`, `not_isInF2_cycleGraph_three`,
  `observation_two_counterexample_three`, `isInF21_cycleGraph_four`, `isInF23_cycleGraph_five`,
  `isInF23_cycleGraph_six`, `isSingletonPartitionGraph_cycleGraph_iff`, `observation_two`,
  `observation_two_no_universal`.
- **Structural characterization without universal vertices**: `isInF2Repaired_of_minDegree_two`,
  `twoTrianglesDisjoint`, `isSingletonPartitionGraph_twoTrianglesDisjoint`,
  `graphMinDegree_twoTrianglesDisjoint`, `not_isUniversal_twoTrianglesDisjoint`,
  `not_isInF2_twoTrianglesDisjoint`, `twoTrianglesBridge`, `connected_twoTrianglesBridge`,
  `isSingletonPartitionGraph_twoTrianglesBridge`, `graphMinDegree_twoTrianglesBridge`,
  `not_isUniversal_twoTrianglesBridge`, `not_isInF2_twoTrianglesBridge`.
- **Minimum degree two with universal vertices**:
  `coalitionNumber_eq_card_iff_induce_isInF1_of_unique_universal`,
  `coalitionNumber_eq_card_iff_of_two_universal`, `iso_cycleGraph_three_of_three_le_universal`.
- **Singleton coalition graphs of $\mathcal{F}_2$ and $\mathcal{F}_{2,\mathrm{rep}}$**:
  `IsInF21.isSingletonPartitionGraph_and_isInH21`,
  `IsInF22.isSingletonPartitionGraph_and_isInH22`, `isInF23Repaired_witness_isInH23`,
  `IsInF23Repaired.isSingletonPartitionGraph_and_isInH23`,
  `isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired`,
  `isSingletonPartitionGraph_and_isInH2_of_isInF2`,
  `isSingletonPartitionGraph_iff_isInF2Repaired`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2304.07606v1` (`Singleton_Coalition_15_April_2023.tex`,
lines 342--615):
- Observation 2 (lines 393--396): `isSingletonPartitionGraph_cycleGraph_three`,
  `observation_two_counterexample_three`, `isSingletonPartitionGraph_cycleGraph_iff`,
  `observation_two`, `observation_two_no_universal`.
- Theorem 5 (lines 400--469): `isInF2Repaired_of_minDegree_two`, together with counterexamples
  `twoTrianglesDisjoint` and `twoTrianglesBridge` to literal `IsInF2`.
- Theorem 6 (lines 475--483):
  Part (a) `coalitionNumber_eq_card_iff_induce_isInF1_of_unique_universal`,
  Part (b) `coalitionNumber_eq_card_iff_of_two_universal`,
  Part (c) `iso_cycleGraph_three_of_three_le_universal`.
- Theorem 7 (lines 551--614):
  `IsInF21.isSingletonPartitionGraph_and_isInH21`,
  `IsInF22.isSingletonPartitionGraph_and_isInH22`, `isInF23Repaired_witness_isInH23`,
  `IsInF23Repaired.isSingletonPartitionGraph_and_isInH23`,
  `isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired`,
  `isSingletonPartitionGraph_and_isInH2_of_isInF2`.

## Formalization Notes

1. Observation 2 (`Singleton_Coalition_15_April_2023.tex:393-396`) states "For $n \ge 3$, if
   $C_n$ is a SP-graph, then $4 \le n \le 6$ and $G \in \mathcal{F}_2$." For $n = 3$, $C_3$ is
   an SP-graph with universal vertices, so $4 \le 3 \le 6$ and `IsInF2 (cycleGraph 3)` both fail
   (`observation_two_counterexample_three`). Both `4 ≤ n` (`observation_two`) and `¬ IsUniversal`
   (`observation_two_no_universal`) hold unconditionally.
2. Definition 3(c), Theorem 5, and Claim 3.2
   (`Singleton_Coalition_15_April_2023.tex:370-375,457-463`) require $L_1 \ne \emptyset \wedge
   R_2 \ne \emptyset$ in $\mathcal{F}_2^3$, whereas $K_3 \oplus K_3$ (`twoTrianglesDisjoint`)
   and two triangles joined by a bridge (`twoTrianglesBridge`) are SP-graphs with $\delta(G) = 2$
   and no universal vertex outside literal `IsInF2`. With the repaired condition
   $(L_1 \cup L_2) \ne \emptyset \wedge (R_2 \cup L_2) \ne \emptyset$ (`IsInF2Repaired`), both
   `isInF2Repaired_of_minDegree_two` and `isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired`
   hold unconditionally.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Private Coalition, Neighborhood, and Degree Helpers -/

section Helpers

private lemma adj_of_isCoalition_singleton_miss {V : Type*} {G : SimpleGraph V} {a b w : V}
    (hc : G.IsCoalition ({a} : Set V) ({b} : Set V)) (hwa : w ≠ a) (hwb : w ≠ b)
    (hnb : ¬ G.Adj b w) : G.Adj a w := by
  have hw_not : w ∉ ({a} ∪ {b} : Set V) := by
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hwa, hwb⟩
  obtain ⟨v, hv, hadj⟩ := hc.isDominatingSet_union w hw_not
  rcases hv with rfl | rfl <;> [exact hadj.symm; exact absurd hadj.symm hnb]

private lemma not_isCoalition_singleton_of_witness {V : Type*} {G : SimpleGraph V} {a b w : V}
    (hwa : w ≠ a) (hwb : w ≠ b) (hna : ¬ G.Adj a w) (hnb : ¬ G.Adj b w) :
    ¬ G.IsCoalition ({a} : Set V) ({b} : Set V) :=
  fun hc ↦ hna (adj_of_isCoalition_singleton_miss hc hwa hwb hnb)

private lemma isCoalition_singleton_of_forall {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (ha : ¬ G.IsUniversal a) (hb : ¬ G.IsUniversal b)
    (hcov : ∀ v : V, v = a ∨ G.Adj a v ∨ v = b ∨ G.Adj b v) :
    G.IsCoalition ({a} : Set V) ({b} : Set V) := by
  rw [isCoalition_iff]
  refine ⟨Set.disjoint_singleton.mpr hab, by simpa [isDominatingSet_singleton_iff_isUniversal]
    using ha, by simpa [isDominatingSet_singleton_iff_isUniversal] using hb, fun v hv ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hv
  rcases hcov v with rfl | hadj | rfl | hadj <;>
    [exact (hv.1 rfl).elim; exact ⟨a, Or.inl rfl, hadj.symm⟩;
     exact (hv.2 rfl).elim; exact ⟨b, Or.inr rfl, hadj.symm⟩]

private lemma exists_witness_of_not_isCoalition_singleton {V : Type*} {G : SimpleGraph V}
    {a b : V} (ha : ¬ G.IsUniversal a) (hb : ¬ G.IsUniversal b)
    (hnc : ¬ G.IsCoalition ({a} : Set V) ({b} : Set V)) :
    ∃ v : V, v ≠ a ∧ ¬ G.Adj a v ∧ v ≠ b ∧ ¬ G.Adj b v := by
  classical
  by_contra hall; push Not at hall
  have hab : a ≠ b := by
    rintro rfl; obtain ⟨v, _, hadj⟩ : ∃ v : V, a ≠ v ∧ ¬ G.Adj a v := by
      by_contra h; push Not at h; exact ha h
    exact hadj (hall v (by tauto) hadj (by tauto))
  refine hnc (isCoalition_singleton_of_forall hab ha hb fun v ↦ ?_)
  exact if hva : v = a then Or.inl hva else if hax : G.Adj a v then Or.inr (Or.inl hax)
    else if hvb : v = b then Or.inr (Or.inr (Or.inl hvb))
    else Or.inr (Or.inr (Or.inr (hall v hva hax hvb)))

private lemma partner_mem_closedNeighbor_of_not_mem {V : Type*} {G : SimpleGraph V}
    {x u t : V} (hux : u ≠ x) (hnux : ¬ G.Adj x u)
    (hc : G.IsCoalition ({u} : Set V) ({t} : Set V)) : t = x ∨ G.Adj x t := by
  classical
  exact if htx : t = x then Or.inl htx else if hntx : ¬ G.Adj x t then
    (hnux (adj_of_isCoalition_singleton_miss hc hux.symm (Ne.symm htx)
      (fun h ↦ hntx h.symm)).symm).elim else Or.inr (not_not.mp hntx)

private lemma not_isUniversal_of_not_adj {V : Type*} {G : SimpleGraph V} {u w : V}
    (hne : u ≠ w) (hn : ¬ G.Adj u w) : ¬ G.IsUniversal u := fun hu ↦ hn (hu hne)

private lemma adj_left_of_neighborSet_pair {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hNx : G.neighborSet x = {y, z}) : G.Adj x y := by rw [← mem_neighborSet, hNx]; simp

private lemma adj_right_of_neighborSet_pair {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hNx : G.neighborSet x = {y, z}) : G.Adj x z := by rw [← mem_neighborSet, hNx]; simp

private lemma adj_of_neighborSet_singleton {V : Type*} {G : SimpleGraph V} {x y : V}
    (hNx : G.neighborSet x = {y}) : G.Adj x y := by rw [← mem_neighborSet, hNx]; simp

private lemma not_adj_of_neighborSet_pair {V : Type*} {G : SimpleGraph V} {x y z v : V}
    (hNx : G.neighborSet x = {y, z}) (hvy : v ≠ y) (hvz : v ≠ z) : ¬ G.Adj x v := by
  intro hadj; have hm : v ∈ G.neighborSet x := hadj; rw [hNx] at hm
  rcases hm with rfl | rfl <;> contradiction

private lemma isIndepSet_singletonCoalitionGraph_of_not_adj {V : Type*} {G : SimpleGraph V}
    {x : V} {S : Set V} (h : ∀ a ∈ S, a ≠ x ∧ ¬ G.Adj x a) :
    (singletonCoalitionGraph G).IsIndepSet S := fun a ha b hb _ hadj ↦ by
  rw [singletonCoalitionGraph_adj_iff] at hadj
  exact not_isCoalition_singleton_of_witness (h a ha).1.symm (h b hb).1.symm
    (fun h' ↦ (h a ha).2 h'.symm) (fun h' ↦ (h b hb).2 h'.symm) hadj

private lemma degree_eq_card_sub_one_of_isUniversal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V} (hf : G.IsUniversal f) :
    G.degree f = Fintype.card V - 1 := by
  classical
  have h : G.neighborFinset f = Finset.univ.erase f := by
    ext w; simp only [mem_neighborFinset, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    exact ⟨fun hadj hwf ↦ G.ne_of_adj hadj hwf.symm, fun hne ↦ hf (Ne.symm hne)⟩
  rw [← G.card_neighborFinset_eq_degree, h, Finset.card_erase_of_mem (Finset.mem_univ f),
    Finset.card_univ]

private lemma degree_induce_ne_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V} (hf : G.IsUniversal f)
    (v : {w : V | w ≠ f}) : (G.induce {w : V | w ≠ f}).degree v + 1 = G.degree v.1 := by
  let P : V → Prop := fun w ↦ w ≠ f
  have hf_mem : f ∈ G.neighborFinset v.1 := (G.mem_neighborFinset v.1 f).mpr (hf v.2.symm).symm
  have hmap : ((G.induce {w : V | P w}).neighborFinset v).map (Function.Embedding.subtype P) =
      (G.neighborFinset v.1).erase f := by
    ext w; simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
      mem_neighborFinset, induce_adj, Finset.mem_erase]
    exact ⟨by rintro ⟨a, ha, hadj, rfl⟩; exact ⟨ha, hadj⟩,
      by rintro ⟨hwf, hadj⟩; exact ⟨w, hwf, hadj, rfl⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype P), hmap,
    Finset.card_erase_add_one hf_mem, G.card_neighborFinset_eq_degree]

private lemma nonempty_of_graphMinDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpos : 0 < graphMinDegree G) : Nonempty V := by
  by_contra hne; rw [not_nonempty_iff] at hne; classical
  rw [graphMinDegree_eq, SimpleGraph.minDegree_of_subsingleton] at hpos; omega

private lemma graphMinDegree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    graphMinDegree (cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rw [graphMinDegree_eq]
  exact IsRegularOfDegree.minDegree_eq (G := cycleGraph (m + 3)) (d := 2)
    fun _ ↦ cycleGraph_degree_three_le

private lemma not_isUniversal_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    ¬ (cycleGraph n).IsUniversal u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let two : Fin (m + 4) := ⟨2, by omega⟩
  have hne : u ≠ u + two := fun heq ↦ by
    have hv := congrArg Fin.val (eq_sub_of_add_eq' heq.symm)
    simp only [sub_self, Fin.val_zero] at hv; change (2 : ℕ) = 0 at hv; omega
  refine not_isUniversal_of_not_adj hne fun hadj ↦ ?_
  have hmem : u + two ∈ (cycleGraph ((m + 2) + 2)).neighborSet u := hadj
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with heq | heq
  · have h3 : two + 1 = 0 := by
      calc two + 1 = (u + two - u) + 1 := by abel
        _ = ((u - 1) - u) + 1 := by rw [heq]
        _ = 0 := by abel
    have hv := congrArg Fin.val h3
    change (3 : ℕ) % (m + 4) = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have h1 : two = 1 := by calc two = (u + two) - u := by abel
      _ = (u + 1) - u := by rw [heq]
      _ = 1 := by abel
    have hv := congrArg Fin.val h1; change (2 : ℕ) = 1 at hv; omega

private lemma isSingletonPartitionGraph_of_forall_coalition_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ x : Fin n, ∃ y : Fin n,
      G.IsCoalition (({x} : Finset (Fin n)) : Set (Fin n))
        (({y} : Finset (Fin n)) : Set (Fin n))) : IsSingletonPartitionGraph G := by
  rw [isSingletonPartitionGraph_iff_forall]; intro u; obtain ⟨v, hv⟩ := h u
  exact Or.inr ⟨v, by simpa using hv⟩

end Helpers

/-! ### 2. Cycle SP-Graphs -/

section Cycles

/-- The 3-cycle `cycleGraph 3` is an SP-graph. -/
theorem isSingletonPartitionGraph_cycleGraph_three : IsSingletonPartitionGraph (cycleGraph 3) := by
  rw [isSingletonPartitionGraph_iff_coalitionNumber, cycleGraph_three_eq_top, coalitionNumber_top,
    Fintype.card_fin]

/-- The 3-cycle `cycleGraph 3` does not belong to `IsInF2` because every vertex is universal. -/
theorem not_isInF2_cycleGraph_three : ¬ IsInF2 (cycleGraph 3) := by
  have huniv : (cycleGraph 3).IsUniversal (0 : Fin 3) := by
    rw [cycleGraph_three_eq_top]; exact fun _ hne ↦ hne
  rw [isInF2_def, isInF21_def, isInF22_def, isInF23_def]
  rintro (⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnu⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnu⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hcore⟩)
  · exact hnu 0 huniv
  · exact hnu 0 huniv
  · rw [isInF23Core_def] at hcore
    exact hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 huniv

/-- Explicit witness that the literal `3 ≤ n` cycle characterization fails at `n = 3`. -/
theorem observation_two_counterexample_three :
    3 ≤ 3 ∧ IsSingletonPartitionGraph (cycleGraph 3) ∧
      ¬ ((4 ≤ 3 ∧ 3 ≤ 6) ∧ IsInF2 (cycleGraph 3)) :=
  ⟨le_rfl, isSingletonPartitionGraph_cycleGraph_three, fun h ↦ by omega⟩

/-- The 4-cycle `cycleGraph 4` belongs to $\mathcal{F}_2^1$. -/
theorem isInF21_cycleGraph_four : IsInF21 (cycleGraph 4) := by
  rw [isInF21_def]
  refine ⟨0, 1, 3, {2}, by decide, by decide, by decide, by simp [Set.disjoint_left],
    by ext v; fin_cases v <;> simp, ⟨2, rfl⟩,
    by rw [cycleGraph_neighborSet]; ext v; fin_cases v <;> decide,
    by decide, by rintro r rfl; decide, graphMinDegree_cycleGraph_of_three_le (by omega),
    not_isUniversal_cycleGraph_of_four_le (by omega)⟩

/-- The 5-cycle `cycleGraph 5` belongs to $\mathcal{F}_2^3$. -/
theorem isInF23_cycleGraph_five : IsInF23 (cycleGraph 5) := by
  rw [isInF23_def]; refine ⟨0, 1, 4, {2}, ∅, {3}, ∅, {2, 3}, ⟨2, rfl⟩, ⟨3, rfl⟩, ?_⟩
  rw [isInF23Core_def]; refine ⟨by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp [Set.disjoint_left], by ext v; fin_cases v <;> simp,
    fun u hu ↦ by rcases hu with rfl | rfl <;> simp, by simp, ⟨2, by simp⟩,
    by rw [cycleGraph_neighborSet]; ext v; fin_cases v <;> decide,
    fun _ ha _ hb hne ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hne rfl).elim | decide,
    fun _ hw _ hu hne ↦ by rcases hw with rfl | rfl <;> rcases hu with ((rfl | hu) | rfl) <;>
      first | exact (hne rfl).elim | contradiction | decide,
    fun u hu ↦ by rcases hu with rfl | hu <;> [decide; simp at hu],
    fun u hu ↦ by rcases hu with rfl | hu <;> [decide; simp at hu],
    fun u hu ↦ by rcases hu with hu | rfl <;> [simp at hu; decide],
    fun u hu ↦ by rcases hu with rfl | hu <;> [decide; simp at hu], fun _ hr ↦ by simp at hr,
    Or.inl ⟨by decide, fun _ ha _ hb _ ↦ by rcases ha with rfl; rcases hb with rfl; contradiction,
      fun _ ha _ hb _ ↦ by rcases ha with rfl; rcases hb with rfl; contradiction⟩,
    graphMinDegree_cycleGraph_of_three_le (by omega),
    not_isUniversal_cycleGraph_of_four_le (by omega)⟩

/-- The 6-cycle `cycleGraph 6` belongs to $\mathcal{F}_2^3$. -/
theorem isInF23_cycleGraph_six : IsInF23 (cycleGraph 6) := by
  rw [isInF23_def]; refine ⟨0, 1, 5, {2}, ∅, {4}, {3}, {3}, ⟨2, rfl⟩, ⟨4, rfl⟩, ?_⟩
  rw [isInF23Core_def]; refine ⟨by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp [Set.disjoint_left], by ext v; fin_cases v <;> simp,
    fun _ hu ↦ by rcases hu with rfl; simp, Set.Subset.rfl, ⟨3, rfl⟩,
    by rw [cycleGraph_neighborSet]; ext v; fin_cases v <;> decide,
    fun _ ha _ hb _ ↦ by rcases ha with rfl; rcases hb with rfl; contradiction,
    fun _ hw _ hu _ ↦ by
      rcases hw with rfl; rcases hu with ((rfl | hu) | rfl) <;> [decide; simp at hu; decide],
    fun u hu ↦ by rcases hu with rfl | hu <;> [decide; simp at hu],
    fun u hu ↦ by rcases hu with rfl | rfl <;> decide,
    fun u hu ↦ by rcases hu with hu | rfl <;> [simp at hu; decide],
    fun u hu ↦ by rcases hu with rfl | rfl <;> decide, fun _ hr ↦ by simp at hr,
    Or.inl ⟨by decide, fun _ ha _ hb _ ↦ by rcases ha with rfl; rcases hb with rfl; contradiction,
      fun _ ha _ hb _ ↦ by rcases ha with rfl; rcases hb with rfl; contradiction⟩,
    graphMinDegree_cycleGraph_of_three_le (by omega),
    not_isUniversal_cycleGraph_of_four_le (by omega)⟩

/-- For `n ≥ 3`, the cycle `cycleGraph n` is an SP-graph if and only if `n ≤ 6`. -/
theorem isSingletonPartitionGraph_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsSingletonPartitionGraph (cycleGraph n) ↔ n ≤ 6 := by
  refine ⟨fun hsp ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [isSingletonPartitionGraph_iff_coalitionNumber, Fintype.card_fin] at hsp
    have hΔ : (cycleGraph (m + 3)).maxDegree ≤ 2 :=
      maxDegree_le_of_forall_degree_le _ 2 fun _ ↦ (cycleGraph_degree_three_le).le
    have h6 := coalitionNumber_le_six_of_maxDegree_le_two hΔ; omega
  · interval_cases n <;> first | exact isSingletonPartitionGraph_cycleGraph_three |
      exact isSingletonPartitionGraph_of_forall_coalition_fin (by decide)

/-- For `n ≥ 4`, if `cycleGraph n` is an SP-graph, then `4 ≤ n ≤ 6` and `cycleGraph n` belongs to
$\mathcal{F}_2$. -/
theorem observation_two {n : ℕ} (hn : 4 ≤ n) (hsp : IsSingletonPartitionGraph (cycleGraph n)) :
    (4 ≤ n ∧ n ≤ 6) ∧ IsInF2 (cycleGraph n) := by
  have hle : n ≤ 6 := (isSingletonPartitionGraph_cycleGraph_iff (by omega)).mp hsp
  refine ⟨⟨hn, hle⟩, ?_⟩; rw [isInF2_def]
  interval_cases n <;> first | exact Or.inl isInF21_cycleGraph_four |
    exact Or.inr (Or.inr isInF23_cycleGraph_five) | exact Or.inr (Or.inr isInF23_cycleGraph_six)

/-- For `n ≥ 3` without universal vertices, if `cycleGraph n` is an SP-graph, then `4 ≤ n ≤ 6`
and `cycleGraph n` belongs to $\mathcal{F}_2$. -/
theorem observation_two_no_universal {n : ℕ} (hn : 3 ≤ n)
    (hnu : ∀ u : Fin n, ¬ (cycleGraph n).IsUniversal u)
    (hsp : IsSingletonPartitionGraph (cycleGraph n)) :
    (4 ≤ n ∧ n ≤ 6) ∧ IsInF2 (cycleGraph n) := by
  have h4 : 4 ≤ n := by
    by_contra hlt; obtain rfl : n = 3 := by omega
    refine hnu 0 ?_; rw [cycleGraph_three_eq_top]; exact fun _ hne ↦ hne
  exact observation_two h4 hsp

end Cycles

/-! ### 3. Characterization of SP-Graphs with Minimum Degree Two -/

section MinDegreeTwoCharacterization

variable {V : Type*}

private lemma minDegree_two_claim1 [Fintype V] {G : SimpleGraph V} (hmd : graphMinDegree G = 2)
    (hnu : ∀ u : V, ¬ G.IsUniversal u) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNx : G.neighborSet x = {y, z}) (hcy : G.IsCoalition ({x} : Set V) ({y} : Set V))
    (hcz : G.IsCoalition ({x} : Set V) ({z} : Set V)) : IsInF21 G := by
  classical
  let R₁ : Set V := {v : V | v ∉ ({x, y, z} : Set V)}
  have hR₁_adj : ∀ r ∈ R₁, G.Adj y r ∧ G.Adj z r := fun r hr ↦ by
    simp only [R₁, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
    have hrx : ¬ G.Adj x r := not_adj_of_neighborSet_pair hNx hr.2.1 hr.2.2
    exact ⟨adj_of_isCoalition_singleton_miss hcy.symm hr.2.1 hr.1 hrx,
      adj_of_isCoalition_singleton_miss hcz.symm hr.2.2 hr.1 hrx⟩
  have hnyz : ¬ G.Adj y z := fun hyz_adj ↦ hnu y fun w hwy ↦
    if hwx : w = x then hwx ▸ (adj_left_of_neighborSet_pair hNx).symm
    else if hwz : w = z then hwz ▸ hyz_adj else (hR₁_adj w (by simp [R₁, hwx, hwy.symm, hwz])).1
  have hR₁ne : R₁.Nonempty := by
    by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone
    have hdeg_le : G.degree y ≤ 1 := by
      have hsub : G.neighborFinset y ⊆ ({x} : Finset V) := fun w hw ↦ by
        rw [mem_neighborFinset] at hw
        have hm : w ∈ ({x, y, z} : Set V) := by by_contra hn; exact (hnone ▸ hn : w ∈ (∅ : Set V))
        rcases hm with rfl | rfl | rfl
        · simp
        · exact (G.loopless.irrefl _ hw).elim
        · exact (hnyz hw).elim
      have hc := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hc
      rwa [G.card_neighborFinset_eq_degree] at hc
    rw [graphMinDegree_eq] at hmd
    have h2le : 2 ≤ G.degree y := hmd ▸ G.minDegree_le_degree y; omega
  rw [isInF21_def]; exact ⟨x, y, z, R₁, hxy, hxz, hyz, Set.disjoint_left.mpr fun _ h h' ↦ h' h,
    by ext v; simp [R₁]; tauto, hR₁ne, hNx, hnyz, hR₁_adj, hmd, hnu⟩

private lemma minDegree_two_claim2_wlog [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 2)
    (hnu : ∀ u : V, ¬ G.IsUniversal u) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNx : G.neighborSet x = {y, z}) (hcy : G.IsCoalition ({x} : Set V) ({y} : Set V))
    (hncz : ¬ G.IsCoalition ({x} : Set V) ({z} : Set V)) : IsInF22 G := by
  classical
  let V_x : Set V := {v : V | v ∉ ({x, y, z} : Set V)}
  let L₁ : Set V := {v : V | v ∈ V_x ∧ ¬ G.Adj z v}; let R₁ : Set V := {v : V | v ∈ V_x ∧ G.Adj z v}
  have hnVx : ∀ {v : V}, v ∈ V_x → v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ ¬ G.Adj x v := fun hv ↦ by
    simp only [V_x, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2, not_adj_of_neighborSet_pair hNx hv.2.1 hv.2.2⟩
  have hy_all : ∀ u ∈ V_x, G.Adj y u := fun u hu ↦
    adj_of_isCoalition_singleton_miss hcy.symm (hnVx hu).2.1 (hnVx hu).1 (hnVx hu).2.2.2
  have hnyz : ¬ G.Adj y z := fun hyz_adj ↦ hnu y fun w hwy ↦
    if hwx : w = x then hwx ▸ (adj_left_of_neighborSet_pair hNx).symm
    else if hwz : w = z then hwz ▸ hyz_adj else hy_all w (by simp [V_x, hwx, hwy.symm, hwz])
  have hLne : L₁.Nonempty := by
    obtain ⟨v, hvx, hnax, hvz, hnaz⟩ :=
      exists_witness_of_not_isCoalition_singleton (hnu x) (hnu z) hncz
    have hvy : v ≠ y := fun h ↦ hnax (h ▸ adj_left_of_neighborSet_pair hNx)
    exact ⟨v, ⟨by simp [V_x, hvx, hvy, hvz], hnaz⟩⟩
  have hRne : R₁.Nonempty := by
    have hmin : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
    have hnot : ¬ G.neighborFinset z ⊆ {x} := fun hs ↦ by
      have hc := Finset.card_le_card hs; simp only [Finset.card_singleton] at hc
      rw [G.card_neighborFinset_eq_degree] at hc
      have h2le : 2 ≤ G.degree z := hmin ▸ G.minDegree_le_degree z; omega
    obtain ⟨w, hwN, hwx⟩ := Finset.not_subset.mp hnot
    rw [mem_neighborFinset] at hwN; simp only [Finset.mem_singleton] at hwx
    refine ⟨w, ⟨?_, hwN⟩⟩
    simp only [V_x, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hwx, fun h ↦ hnyz (h ▸ hwN.symm), (G.ne_of_adj hwN).symm⟩
  have hLclq : G.IsClique L₁ := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    obtain ⟨hl₁x, _, hl₁z, hnal₁⟩ := hnVx hl₁.1; obtain ⟨hl₂x, _, hl₂z, hnal₂⟩ := hnVx hl₂.1
    rcases (isSingletonPartitionGraph_iff_forall G).mp hsp l₁ with hu | ⟨t, hcoal⟩
    · exact (hnu l₁ hu).elim
    · rcases partner_mem_closedNeighbor_of_not_mem hl₁x hnal₁ hcoal with htx | hadj
      · subst htx; exact adj_of_isCoalition_singleton_miss hcoal hne.symm hl₂x hnal₂
      · have hm : t ∈ G.neighborSet x := hadj; rw [hNx] at hm
        rcases hm with hty | htz
        · subst hty
          exact (hl₁.2 (adj_of_isCoalition_singleton_miss hcoal hl₁z.symm hyz.symm hnyz).symm).elim
        · subst htz; exact adj_of_isCoalition_singleton_miss hcoal hne.symm hl₂z hl₂.2
  rw [isInF22_def]
  refine ⟨x, y, z, L₁, R₁, hxy, hxz, hyz, Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2,
    Set.disjoint_left.mpr fun _ h h' ↦ h'.1 h, Set.disjoint_left.mpr fun _ h h' ↦ h'.1 h,
    by ext v; simp [L₁, R₁, V_x]; tauto, hLne, hRne, hNx, hnyz,
    by rintro u (hu | hu) <;> exact hy_all u hu.1, fun r hr ↦ hr.2, fun l hl ↦ hl.2, hLclq,
    hmd, hnu⟩

private lemma minDegree_two_claim3 [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 2)
    (hnu : ∀ u : V, ¬ G.IsUniversal u) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNx : G.neighborSet x = {y, z})
    (hncy : ¬ G.IsCoalition ({x} : Set V) ({y} : Set V))
    (hncz : ¬ G.IsCoalition ({x} : Set V) ({z} : Set V)) : IsInF23Repaired G := by
  classical
  let V_x : Set V := {v : V | v ∉ ({x, y, z} : Set V)}
  let L₁ : Set V := {u : V | u ∈ V_x ∧ G.Adj y u ∧ ¬ G.Adj z u}
  let R₁ : Set V := {u : V | u ∈ V_x ∧ G.Adj y u ∧ G.Adj z u}
  let R₂ : Set V := {u : V | u ∈ V_x ∧ ¬ G.Adj y u ∧ G.Adj z u}
  let L₂ : Set V := {u : V | u ∈ V_x ∧ ¬ G.Adj y u ∧ ¬ G.Adj z u}
  let W : Set V := {w : V | w ∈ V_x ∧ G.IsCoalition ({x} : Set V) ({w} : Set V)}
  have hnVx : ∀ {v : V}, v ∈ V_x → v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ ¬ G.Adj x v := fun hv ↦ by
    simp only [V_x, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2, not_adj_of_neighborSet_pair hNx hv.2.1 hv.2.2⟩
  have hpartner : ∀ {u : V}, u ∈ V_x → G.IsCoalition ({u} : Set V) ({x} : Set V) ∨
      G.IsCoalition ({u} : Set V) ({y} : Set V) ∨ G.IsCoalition ({u} : Set V) ({z} : Set V) :=
    fun hu ↦ by
      rcases (isSingletonPartitionGraph_iff_forall G).mp hsp _ with h | ⟨t, hc⟩
      · exact (hnu _ h).elim
      · rcases partner_mem_closedNeighbor_of_not_mem (hnVx hu).1 (hnVx hu).2.2.2 hc with
          rfl | hadj
        · exact Or.inl hc
        · have hm : t ∈ G.neighborSet x := hadj; rw [hNx] at hm
          rcases hm with rfl | htz
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp htz ▸ hc))
  have hVx_part : L₁ ∪ R₁ ∪ R₂ ∪ L₂ = V_x := by
    ext v; simp only [Set.mem_union, L₁, R₁, R₂, L₂, Set.mem_ofPred_eq]; tauto
  have hW_adj : ∀ w ∈ W, ∀ u ∈ V_x, u ≠ w → G.Adj w u := fun w hw u hu hne ↦
    adj_of_isCoalition_singleton_miss hw.2.symm hne (hnVx hu).1 (hnVx hu).2.2.2
  have hWne : W.Nonempty := by
    rcases (isSingletonPartitionGraph_iff_forall G).mp hsp x with hu | ⟨w, hcoal⟩
    · exact (hnu x hu).elim
    · have hwx : w ≠ x := fun h ↦ Set.disjoint_singleton.mp hcoal.1 h.symm
      have hwy : w ≠ y := fun h ↦ hncy (h ▸ hcoal)
      have hwz : w ≠ z := fun h ↦ hncz (h ▸ hcoal)
      exact ⟨w, ⟨by simp [V_x, hwx, hwy, hwz], hcoal⟩⟩
  have hL₂W : L₂ ⊆ W := fun l₂ hl₂ ↦ ⟨hl₂.1, by
    obtain ⟨hl₂x, hl₂y, hl₂z, hnal₂⟩ := hnVx hl₂.1
    refine isCoalition_singleton_of_forall hl₂x.symm (hnu x) (hnu l₂) fun v ↦ ?_
    by_cases hv : v ∈ V_x
    · refine if hvl : v = l₂ then Or.inr (Or.inr (Or.inl hvl))
        else Or.inr (Or.inr (Or.inr (SimpleGraph.adj_symm G ?_)))
      rcases hpartner hv with hc | hc | hc <;>
        [exact adj_of_isCoalition_singleton_miss hc (Ne.symm hvl) hl₂x hnal₂;
         exact adj_of_isCoalition_singleton_miss hc (Ne.symm hvl) hl₂y hl₂.2.1;
         exact adj_of_isCoalition_singleton_miss hc (Ne.symm hvl) hl₂z hl₂.2.2]
    · simp only [V_x, Set.mem_ofPred_eq, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> [exact Or.inl rfl;
        exact Or.inr (Or.inl (adj_left_of_neighborSet_pair hNx));
        exact Or.inr (Or.inl (adj_right_of_neighborSet_pair hNx))]⟩
  have hLne : (L₁ ∪ L₂).Nonempty := by
    obtain ⟨v, hvx, hnax, hvz, hnaz⟩ :=
      exists_witness_of_not_isCoalition_singleton (hnu x) (hnu z) hncz
    have hvy : v ≠ y := fun h ↦ hnax (h ▸ adj_left_of_neighborSet_pair hNx)
    exact if h : G.Adj y v then ⟨v, Or.inl ⟨by simp [V_x, hvx, hvy, hvz], h, hnaz⟩⟩
      else ⟨v, Or.inr ⟨by simp [V_x, hvx, hvy, hvz], h, hnaz⟩⟩
  have hRne : (R₂ ∪ L₂).Nonempty := by
    obtain ⟨v, hvx, hnax, hvy, hnay⟩ :=
      exists_witness_of_not_isCoalition_singleton (hnu x) (hnu y) hncy
    have hvz : v ≠ z := fun h ↦ hnax (h ▸ adj_right_of_neighborSet_pair hNx)
    exact if h : G.Adj z v then ⟨v, Or.inl ⟨by simp [V_x, hvx, hvy, hvz], hnay, h⟩⟩
      else ⟨v, Or.inr ⟨by simp [V_x, hvx, hvy, hvz], hnay, h⟩⟩
  have hadj_y : ∀ {u w : V}, w ∈ V_x → u ≠ w → ¬ G.Adj y w →
      G.IsCoalition ({u} : Set V) ({y} : Set V) → G.Adj u w := fun hw hne hny hc ↦
    adj_of_isCoalition_singleton_miss hc hne.symm (hnVx hw).2.1 hny
  have hadj_z : ∀ {u w : V}, w ∈ V_x → u ≠ w → ¬ G.Adj z w →
      G.IsCoalition ({u} : Set V) ({z} : Set V) → G.Adj u w := fun hw hne hnz hc ↦
    adj_of_isCoalition_singleton_miss hc hne.symm (hnVx hw).2.2.1 hnz
  have hR₁_cond : ∀ r ∈ R₁, (∀ l ∈ L₁, G.Adj r l) ∨ (∀ r₂ ∈ R₂, G.Adj r r₂) := fun r hr ↦ by
    rcases hpartner hr.1 with hc | hc | hc
    · exact Or.inl fun l hl ↦ hW_adj r ⟨hr.1, hc.symm⟩ l hl.1 fun h ↦ hl.2.2 (h ▸ hr.2.2)
    · exact Or.inr fun r₂ hr₂ ↦ hadj_y hr₂.1 (fun h ↦ hr₂.2.1 (h ▸ hr.2.1)) hr₂.2.1 hc
    · exact Or.inl fun l hl ↦ hadj_z hl.1 (fun h ↦ hl.2.2 (h ▸ hr.2.2)) hl.2.2 hc
  have hyz_cases : (¬ G.Adj y z ∧ G.IsClique L₁ ∧ G.IsClique R₂) ∨ (G.Adj y z ∧
      (∀ l ∈ L₁, (∀ l' ∈ L₁, l' ≠ l → G.Adj l l') ∨ (∀ r₂ ∈ R₂, G.Adj l r₂)) ∧
      (∀ r₂ ∈ R₂, (∀ l ∈ L₁, G.Adj r₂ l) ∨ (∀ r₂' ∈ R₂, r₂' ≠ r₂ → G.Adj r₂ r₂'))) := by
    by_cases hyz_adj : G.Adj y z
    · refine Or.inr ⟨hyz_adj, fun l hl ↦ ?_, fun r₂ hr₂ ↦ ?_⟩
      · rcases hpartner hl.1 with hc | hc | hc
        · exact Or.inl fun l' hl' hne ↦ hW_adj l ⟨hl.1, hc.symm⟩ l' hl'.1 hne
        · exact Or.inr fun r₂ hr₂ ↦ hadj_y hr₂.1 (fun h ↦ hr₂.2.1 (h ▸ hl.2.1)) hr₂.2.1 hc
        · exact Or.inl fun l' hl' hne ↦ hadj_z hl'.1 hne.symm hl'.2.2 hc
      · rcases hpartner hr₂.1 with hc | hc | hc
        · exact Or.inr fun r₂' hr₂' hne ↦ hW_adj r₂ ⟨hr₂.1, hc.symm⟩ r₂' hr₂'.1 hne
        · exact Or.inr fun r₂' hr₂' hne ↦ hadj_y hr₂'.1 hne.symm hr₂'.2.1 hc
        · exact Or.inl fun l hl ↦ hadj_z hl.1 (fun h ↦ hl.2.2 (h ▸ hr₂.2.2)) hl.2.2 hc
    · refine Or.inl ⟨hyz_adj, fun l hl l' hl' hne ↦ ?_, fun r₂ hr₂ r₂' hr₂' hne ↦ ?_⟩
      · rcases hpartner hl.1 with hc | hc | hc
        · exact hW_adj l ⟨hl.1, hc.symm⟩ l' hl'.1 hne.symm
        · exact (hl.2.2 (adj_of_isCoalition_singleton_miss hc
            (hnVx hl.1).2.2.1.symm hyz.symm hyz_adj).symm).elim
        · exact hadj_z hl'.1 hne hl'.2.2 hc
      · rcases hpartner hr₂.1 with hc | hc | hc
        · exact hW_adj r₂ ⟨hr₂.1, hc.symm⟩ r₂' hr₂'.1 hne.symm
        · exact hadj_y hr₂'.1 hne hr₂'.2.1 hc
        · exact (hr₂.2.1 (adj_of_isCoalition_singleton_miss hc
            (hnVx hr₂.1).2.1.symm hyz (fun h ↦ hyz_adj h.symm)).symm).elim
  rw [isInF23Repaired_def]; refine ⟨x, y, z, L₁, R₁, R₂, L₂, W, hLne, hRne, ?_⟩
  rw [isInF23Core_def]
  exact ⟨hxy, hxz, hyz, Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2.2,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (hVx_part ▸ h2) h1,
    by ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true, L₁, R₁, R₂, L₂, V_x, Set.mem_ofPred_eq]; tauto,
    by rw [hVx_part]; exact fun _ hw ↦ hw.1, hL₂W, hWne, hNx,
    fun w hw w' hw' hne ↦ hW_adj w hw w' hw'.1 hne.symm,
    fun w hw u hu hne ↦ hW_adj w hw u (by rcases hu with (hu | hu) | hu <;> exact hu.1) hne,
    by rintro u (hu | hu) <;> exact hu.2.1, by rintro u (hu | hu) <;> exact hu.2.1,
    by rintro u (hu | hu) <;> exact hu.2.2, by rintro u (hu | hu) <;> exact hu.2.2,
    hR₁_cond, hyz_cases, hmd, hnu⟩

/-- Every SP-graph with minimum degree two and no universal vertex belongs to the repaired family
$\mathcal{F}_{2,\mathrm{rep}}$. -/
theorem isInF2Repaired_of_minDegree_two [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 2)
    (hnu : ∀ u : V, ¬ G.IsUniversal u) : IsInF2Repaired G := by
  classical
  have : Nonempty V := nonempty_of_graphMinDegree_pos (by rw [hmd]; decide)
  have hmin : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  obtain ⟨x, hxdeg⟩ := G.exists_minimal_degree_vertex
  have hcard2 : (G.neighborFinset x).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, ← hxdeg, hmin]
  obtain ⟨y, z, hyz, hNfin⟩ := Finset.card_eq_two.mp hcard2
  have hNx : G.neighborSet x = {y, z} := by
    ext w; have hw := congrArg (w ∈ ·) hNfin; simpa [mem_neighborFinset] using hw
  have hxy : x ≠ y := G.ne_of_adj (adj_left_of_neighborSet_pair hNx)
  have hxz : x ≠ z := G.ne_of_adj (adj_right_of_neighborSet_pair hNx)
  rw [isInF2Repaired_def]
  by_cases hcy : G.IsCoalition ({x} : Set V) ({y} : Set V) <;>
    by_cases hcz : G.IsCoalition ({x} : Set V) ({z} : Set V)
  · exact Or.inl (minDegree_two_claim1 hmd hnu hxy hxz hyz hNx hcy hcz)
  · exact Or.inr (Or.inl (minDegree_two_claim2_wlog hsp hmd hnu hxy hxz hyz hNx hcy hcz))
  · have hNx' : G.neighborSet x = {z, y} := by rw [hNx, Set.pair_comm]
    exact Or.inr (Or.inl (minDegree_two_claim2_wlog hsp hmd hnu hxz hxy hyz.symm hNx' hcz hcy))
  · exact Or.inr (Or.inr (minDegree_two_claim3 hsp hmd hnu hxy hxz hyz hNx hcy hcz))

/-- Disconnected counterexample $K_3 \oplus K_3$ to literal membership in $\mathcal{F}_2$. -/
@[expose] def twoTrianglesDisjoint : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))

/-- `twoTrianglesDisjoint` is an SP-graph. -/
theorem isSingletonPartitionGraph_twoTrianglesDisjoint :
    IsSingletonPartitionGraph twoTrianglesDisjoint := by
  rw [isSingletonPartitionGraph_iff_forall]; intro u; right
  rcases u with a | b
  · refine ⟨.inr 0, isCoalition_singleton_of_forall (by simp)
      (not_isUniversal_of_not_adj (w := .inr 0) (by simp) (by simp [twoTrianglesDisjoint]))
      (not_isUniversal_of_not_adj (w := .inl 0) (by simp) (by simp [twoTrianglesDisjoint]))
      fun v ↦ ?_⟩
    rcases v with a' | b' <;> [exact if h : a' = a then Or.inl (congrArg Sum.inl h) else
      Or.inr (Or.inl (by simp [twoTrianglesDisjoint, Ne.symm h]));
      exact if h : b' = 0 then Or.inr (Or.inr (Or.inl (congrArg Sum.inr h))) else
      Or.inr (Or.inr (Or.inr (by simp [twoTrianglesDisjoint, Ne.symm h])))]
  · refine ⟨.inl 0, isCoalition_singleton_of_forall (by simp)
      (not_isUniversal_of_not_adj (w := .inl 0) (by simp) (by simp [twoTrianglesDisjoint]))
      (not_isUniversal_of_not_adj (w := .inr 0) (by simp) (by simp [twoTrianglesDisjoint]))
      fun v ↦ ?_⟩
    rcases v with a' | b' <;>
      [exact if h : a' = 0 then Or.inr (Or.inr (Or.inl (congrArg Sum.inl h)))
        else Or.inr (Or.inr (Or.inr (by simp [twoTrianglesDisjoint, Ne.symm h])));
       exact if h : b' = b then Or.inl (congrArg Sum.inr h)
        else Or.inr (Or.inl (by simp [twoTrianglesDisjoint, Ne.symm h]))]

/-- `twoTrianglesDisjoint` has minimum degree `2`. -/
theorem graphMinDegree_twoTrianglesDisjoint : graphMinDegree twoTrianglesDisjoint = 2 := by
  classical
  have hdeg : ∀ u : Fin 3 ⊕ Fin 3, twoTrianglesDisjoint.degree u = 2 := fun u ↦ by
    rw [← twoTrianglesDisjoint.card_neighborFinset_eq_degree]; rcases u with a | b
    · have h : twoTrianglesDisjoint.neighborFinset (.inl a) =
          (Finset.univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext v; rw [mem_neighborFinset]; rcases v with c | d <;> simp [twoTrianglesDisjoint, ne_comm]
      rw [h, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    · have h : twoTrianglesDisjoint.neighborFinset (.inr b) =
          (Finset.univ.erase b).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v; rw [mem_neighborFinset]; rcases v with c | d <;> simp [twoTrianglesDisjoint, ne_comm]
      rw [h, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
  rw [graphMinDegree_eq]
  exact IsRegularOfDegree.minDegree_eq (G := twoTrianglesDisjoint) (d := 2) hdeg

/-- `twoTrianglesDisjoint` has no universal vertex. -/
theorem not_isUniversal_twoTrianglesDisjoint (u : Fin 3 ⊕ Fin 3) :
    ¬ twoTrianglesDisjoint.IsUniversal u := by
  rcases u with _ | _ <;> [exact not_isUniversal_of_not_adj (w := .inr 0) (by simp)
    (by simp [twoTrianglesDisjoint]); exact not_isUniversal_of_not_adj (w := .inl 0) (by simp)
    (by simp [twoTrianglesDisjoint])]

/-- `twoTrianglesDisjoint` does not belong to the literal family `IsInF2`. -/
theorem not_isInF2_twoTrianglesDisjoint : ¬ IsInF2 twoTrianglesDisjoint := by
  have hfin3 : ∀ a c e g : Fin 3,
      a ≠ c → a ≠ e → c ≠ e → g ≠ a → g ≠ c → g ≠ e → False := by decide
  have htri : ∀ x y z : Fin 3 ⊕ Fin 3, twoTrianglesDisjoint.neighborSet x = {y, z} → y ≠ z →
      twoTrianglesDisjoint.Adj y z := fun x y z hN _ ↦ by
    have hxy := adj_left_of_neighborSet_pair hN; have hxz := adj_right_of_neighborSet_pair hN
    rcases x with a | b <;> rcases y with c | d <;> rcases z with e | f <;>
      simp_all [twoTrianglesDisjoint]
  have hno_ext : ∀ x y z l : Fin 3 ⊕ Fin 3, twoTrianglesDisjoint.neighborSet x = {y, z} →
      y ≠ z → l ∉ ({x, y, z} : Set (Fin 3 ⊕ Fin 3)) → ¬ twoTrianglesDisjoint.Adj y l := by
    intro x y z l hN hyz hl hadj
    have hxy := adj_left_of_neighborSet_pair hN; have hxz := adj_right_of_neighborSet_pair hN
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
    rcases x with a | b <;> rcases y with c | d <;> rcases z with e | f <;> rcases l with g | h <;>
      simp only [twoTrianglesDisjoint, sum_adj, top_adj] at hxy hxz hadj <;>
      exact hfin3 _ _ _ _ hxy hxz (fun h' ↦ hyz (congrArg _ h'))
        (fun h' ↦ hl.1 (congrArg _ h')) (fun h' ↦ hl.2.1 (congrArg _ h'))
        (fun h' ↦ hl.2.2 (congrArg _ h'))
  rw [isInF2_def, isInF21_def, isInF22_def, isInF23_def]
  rintro (⟨x, y, z, _, _, _, hyz, _, _, _, hNx, hnyz, _⟩ |
      ⟨x, y, z, _, _, _, _, hyz, _, _, _, _, _, _, hNx, hnyz, _⟩ |
      ⟨x, y, z, _, _, _, _, _, ⟨l, hl⟩, _, hcore⟩)
  · exact hnyz (htri x y z hNx hyz)
  · exact hnyz (htri x y z hNx hyz)
  · rw [isInF23Core_def] at hcore
    rcases hcore with ⟨_, _, hyz, _, _, _, _, _, _, hdxyz, _, _, _, _, hNx, _, _, hy1, _⟩
    exact hno_ext x y z l hNx hyz
      (fun hm ↦ Set.disjoint_left.mp hdxyz hm (Or.inl (Or.inl (Or.inl hl)))) (hy1 l (Or.inl hl))

/-- Connected 6-vertex counterexample to literal membership in $\mathcal{F}_2$: two triangles
`{0, 1, 2}` and `{3, 4, 5}` joined by the bridge `{2, 5}`. -/
@[expose] def twoTrianglesBridge : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
    (u.1 = 2 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma twoTrianglesBridge_adj_iff (u v : Fin 6) :
    twoTrianglesBridge.Adj u v ↔ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
      (u.1 = 2 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 2)) := Iff.rfl

instance instDecidableRelTwoTrianglesBridgeAdj :
    DecidableRel twoTrianglesBridge.Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
    (u.1 = 2 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 2)))

/-- `twoTrianglesBridge` is connected. -/
theorem connected_twoTrianglesBridge : twoTrianglesBridge.Connected := by
  have hr0 : ∀ w : Fin 6, twoTrianglesBridge.Reachable 0 w := fun w ↦ by
    have h02 : twoTrianglesBridge.Adj 0 2 := by decide
    have h25 : twoTrianglesBridge.Adj 2 5 := by decide
    fin_cases w <;> first | exact Reachable.refl 0 | exact Adj.reachable (by decide) |
      exact (Adj.reachable h02).trans (Adj.reachable h25) |
      exact (Adj.reachable h02).trans ((Adj.reachable h25).trans (Adj.reachable (by decide)))
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- `twoTrianglesBridge` is an SP-graph. -/
theorem isSingletonPartitionGraph_twoTrianglesBridge :
    IsSingletonPartitionGraph twoTrianglesBridge :=
  isSingletonPartitionGraph_of_forall_coalition_fin (by decide)

/-- `twoTrianglesBridge` has minimum degree `2`. -/
theorem graphMinDegree_twoTrianglesBridge : graphMinDegree twoTrianglesBridge = 2 := by
  rw [graphMinDegree_eq]; refine le_antisymm ?_ ?_
  · calc twoTrianglesBridge.minDegree ≤ twoTrianglesBridge.degree 0 := minDegree_le_degree _ _
      _ = 2 := by decide
  · refine le_minDegree_of_forall_le_degree twoTrianglesBridge 2 fun v ↦ ?_; fin_cases v <;> decide

/-- `twoTrianglesBridge` has no universal vertex. -/
theorem not_isUniversal_twoTrianglesBridge (u : Fin 6) : ¬ twoTrianglesBridge.IsUniversal u := by
  fin_cases u <;> first | exact not_isUniversal_of_not_adj (w := 3) (by decide) (by decide) |
    exact not_isUniversal_of_not_adj (w := 0) (by decide) (by decide)

/-- `twoTrianglesBridge` does not belong to the literal family `IsInF2`. -/
theorem not_isInF2_twoTrianglesBridge : ¬ IsInF2 twoTrianglesBridge := by
  have htri : ∀ x y z : Fin 6, (∀ w : Fin 6, twoTrianglesBridge.Adj x w ↔ w = y ∨ w = z) →
      y ≠ z → twoTrianglesBridge.Adj y z := by decide
  have hno_ext : ∀ x y z : Fin 6, (∀ w : Fin 6, twoTrianglesBridge.Adj x w ↔ w = y ∨ w = z) →
      y ≠ z → (∀ l : Fin 6, l ≠ x → l ≠ y → l ≠ z → ¬ twoTrianglesBridge.Adj y l) ∨
        (∀ r₂ : Fin 6, r₂ ≠ x → r₂ ≠ y → r₂ ≠ z → ¬ twoTrianglesBridge.Adj z r₂) := by decide
  have hN : ∀ {x y z : Fin 6}, twoTrianglesBridge.neighborSet x = {y, z} →
      ∀ w : Fin 6, twoTrianglesBridge.Adj x w ↔ w = y ∨ w = z := fun h w ↦ by
    rw [← mem_neighborSet, h]; rfl
  rw [isInF2_def, isInF21_def, isInF22_def, isInF23_def]
  rintro (⟨x, y, z, _, _, _, hyz, _, _, _, hNx, hnyz, _⟩ |
      ⟨x, y, z, _, _, _, _, hyz, _, _, _, _, _, _, hNx, hnyz, _⟩ |
      ⟨x, y, z, _, _, _, _, _, ⟨l, hl⟩, ⟨r₂, hr₂⟩, hcore⟩)
  · exact hnyz (htri x y z (hN hNx) hyz)
  · exact hnyz (htri x y z (hN hNx) hyz)
  · rw [isInF23Core_def] at hcore
    rcases hcore with ⟨_, _, hyz, _, _, _, _, _, _, hdxyz, _, _, _, _, hNx, _, _, hy1, _, hz1, _⟩
    have hl_not : l ∉ ({x, y, z} : Set (Fin 6)) := fun hm ↦
      Set.disjoint_left.mp hdxyz hm (Or.inl (Or.inl (Or.inl hl)))
    have hr₂_not : r₂ ∉ ({x, y, z} : Set (Fin 6)) := fun hm ↦
      Set.disjoint_left.mp hdxyz hm (Or.inl (Or.inr hr₂))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl_not hr₂_not
    rcases hno_ext x y z (hN hNx) hyz with hnoL | hnoR
    · exact hnoL l hl_not.1 hl_not.2.1 hl_not.2.2 (hy1 l (Or.inl hl))
    · exact hnoR r₂ hr₂_not.1 hr₂_not.2.1 hr₂_not.2.2 (hz1 r₂ (Or.inr hr₂))

end MinDegreeTwoCharacterization

/-! ### 4. Minimum-Degree-Two SP-Graphs with Universal Vertices -/

section UniversalVertices

variable {V : Type*}

private lemma isSingletonPartitionGraph_iff_isInF1_of_minDegree_one [Fintype V]
    {H : SimpleGraph V} (hmd : graphMinDegree H = 1) (hnu : ∀ u : V, ¬ H.IsUniversal u) :
    IsSingletonPartitionGraph H ↔ IsInF1 H := by
  classical
  refine ⟨fun hsp ↦ ?_, fun hF1 ↦ ?_⟩
  · have : Nonempty V := nonempty_of_graphMinDegree_pos (by rw [hmd]; decide)
    have hmin : H.minDegree = 1 := by rw [graphMinDegree_eq] at hmd; exact hmd
    obtain ⟨x, hxdeg⟩ := H.exists_minimal_degree_vertex
    obtain ⟨y, hNfin⟩ := Finset.card_eq_one.mp
      (by rw [H.card_neighborFinset_eq_degree, ← hxdeg, hmin])
    have hNx : H.neighborSet x = {y} := by
      ext w; have hw := congrArg (w ∈ ·) hNfin; simpa [mem_neighborFinset] using hw
    have hxy : x ≠ y := H.ne_of_adj (adj_of_neighborSet_singleton hNx)
    let V_x : Set V := {v : V | v ≠ x ∧ v ≠ y}
    have hnVx : ∀ {v : V}, v ∈ V_x → v ≠ x ∧ v ≠ y ∧ ¬ H.Adj x v := fun hv ↦
      ⟨hv.1, hv.2, fun hadj ↦ hv.2 (by rw [← mem_neighborSet, hNx] at hadj; exact hadj)⟩
    have hpart : ∀ {u t : V}, u ∈ V_x → H.IsCoalition ({u} : Set V) ({t} : Set V) →
        t = x ∨ t = y := fun hu hc ↦
      (partner_mem_closedNeighbor_of_not_mem (hnVx hu).1 (hnVx hu).2.2 hc).elim Or.inl
        fun hadj ↦ Or.inr (by rwa [← mem_neighborSet, hNx] at hadj)
    let L : Set V := {v : V | v ∈ V_x ∧ ¬ H.Adj y v}
    obtain ⟨w, hwL⟩ : L.Nonempty := by
      by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone
      refine hnu y fun w hwy ↦ if hwx : w = x then hwx ▸ (adj_of_neighborSet_singleton hNx).symm
        else by by_contra hnay; exact (hnone ▸ ⟨⟨hwx, hwy.symm⟩, hnay⟩ : w ∈ (∅ : Set V))
    obtain ⟨hwx, hwy, hnwx⟩ := hnVx hwL.1
    have hL_adj : ∀ u ∈ L, ∀ v ∈ V_x, v ≠ u → H.Adj u v := fun u hu v hv hne ↦ by
      by_cases hvL : v ∈ L
      · rcases (isSingletonPartitionGraph_iff_forall H).mp hsp u with h | ⟨t, hc⟩
        · exact (hnu u h).elim
        · rcases hpart hu.1 hc with rfl | rfl <;>
            [exact adj_of_isCoalition_singleton_miss hc hne hv.1 (hnVx hv).2.2;
             exact adj_of_isCoalition_singleton_miss hc hne hv.2 hvL.2]
      · rcases (isSingletonPartitionGraph_iff_forall H).mp hsp v with h | ⟨s, hc⟩
        · exact (hnu v h).elim
        · refine SimpleGraph.adj_symm H ?_; rcases hpart hv hc with rfl | rfl <;>
            [exact adj_of_isCoalition_singleton_miss hc hne.symm hu.1.1 (hnVx hu.1).2.2;
             exact adj_of_isCoalition_singleton_miss hc hne.symm hu.1.2 hu.2]
    have hNw : H.neighborSet w = V_x \ {w} := by
      ext v; simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hadj ↦ ⟨⟨fun h ↦ hnwx (h ▸ hadj.symm), fun h ↦ hwL.2 (h ▸ hadj.symm)⟩,
        (H.ne_of_adj hadj).symm⟩, fun ⟨hv, hvw⟩ ↦ hL_adj w hwL v hv hvw⟩
    have hVxw_ne : (V_x \ {w}).Nonempty := by
      by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone
      have hdeg0 : H.degree w = 0 := by
        rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro v hv; rw [mem_neighborFinset, ← mem_neighborSet] at hv
        exact (hnone ▸ (hNw ▸ hv) : v ∈ (∅ : Set V))
      have h1le := hmin ▸ H.minDegree_le_degree w; omega
    let P : Set V := {p : V | p ∈ V_x \ {w} ∧ ∀ u ∈ V_x \ {w}, u ≠ p → H.Adj p u}
    let Q : Set V := (V_x \ {w}) \ P
    have hQ_notP : ∀ q ∈ Q, ∃ q' ∈ Q, q' ≠ q ∧ ¬ H.Adj q q' := fun q hq ↦ by
      have hq_not := hq.2; simp only [P, Set.mem_ofPred_eq, not_and, not_forall] at hq_not
      obtain ⟨q', hq'V, hne, hna⟩ := hq_not hq.1
      exact ⟨q', ⟨hq'V, fun hp ↦ hna (hp.2 q hq.1 hne.symm).symm⟩, hne, hna⟩
    have hPQeq : P ∪ Q = V_x \ {w} := Set.union_sdiff_cancel fun _ h ↦ h.1
    rw [isInF1_def]
    refine ⟨x, y, w, P, Q, hxy, hwx.symm, hwy.symm, Set.disjoint_left.mpr fun _ hp hq ↦ hq.2 hp,
      Set.disjoint_left.mpr fun _ hm hp ↦ ?_, Set.disjoint_left.mpr fun _ hm hq ↦ ?_,
      by rw [Set.union_assoc, hPQeq]; ext v; simp only [Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ, iff_true, V_x,
        Set.mem_ofPred_eq]; tauto,
      by rwa [hPQeq],
      fun ⟨q, hq⟩ ↦ let ⟨q', hq', hne, _⟩ := hQ_notP q hq; ⟨q, hq, q', hq', hne.symm⟩,
      hNx, by rw [hNw, hPQeq],
      fun p hp u hu hne ↦ hu.elim (fun h ↦ hp.2 u h.1 hne) fun h ↦ hp.2 u h.1 hne,
      fun q hq ↦ by by_contra hnay; exact hq.2 ⟨hq.1, fun u huV hne ↦ hL_adj q ⟨hq.1.1, hnay⟩
        u huV.1 hne⟩,
      fun ⟨q, hq⟩ hu ↦ let ⟨q', hq', hne, hna⟩ := hQ_notP q hq
        hna (hu (w := ⟨q', hq'⟩) (fun heq ↦ hne (congrArg Subtype.val heq).symm))⟩
    · rcases hm with rfl | rfl | rfl <;> [exact hp.1.1.1 rfl; exact hp.1.1.2 rfl; exact hp.1.2 rfl]
    · rcases hm with rfl | rfl | rfl <;> [exact hq.1.1.1 rfl; exact hq.1.1.2 rfl; exact hq.1.2 rfl]
  · rw [isInF1_def] at hF1
    rcases hF1 with ⟨x, y, w, P, Q, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, _, _, hNx, hNw, hP, hyQ, _⟩
    have hnux := not_isUniversal_of_not_adj hxw fun hadj ↦
      hyw ((by rwa [← mem_neighborSet, hNx] at hadj : w = y).symm)
    have hnuy := not_isUniversal_of_not_adj hyw fun hadj ↦ by
      have hm : y ∈ H.neighborSet w := hadj.symm; rw [hNw] at hm; rcases hm with hp | hq <;>
        [exact Set.disjoint_left.mp hdP (by simp) hp; exact Set.disjoint_left.mp hdQ (by simp) hq]
    have hnuw := not_isUniversal_of_not_adj hxw.symm fun hadj ↦
      hyw (by have hm : w ∈ H.neighborSet x := hadj.symm; rw [hNx] at hm; exact hm.symm)
    have hcov : ∀ v : V, v = x ∨ v = y ∨ v = w ∨ v ∈ P ∨ v ∈ Q := fun v ↦ by
      have hv : v ∈ ({x, y, w} ∪ P ∪ Q : Set V) := huniv ▸ Set.mem_univ v
      rcases hv with (((rfl | rfl | rfl) | hp) | hq) <;> tauto
    have hNw_mem : ∀ {z : V}, z ∈ P ∪ Q → H.Adj w z := fun hz ↦ by
      rw [← mem_neighborSet, hNw]; exact hz
    have hcoal_xw := isCoalition_singleton_of_forall hxw hnux hnuw fun v ↦ by
      rcases hcov v with rfl | rfl | rfl | hp | hq <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl (adj_of_neighborSet_singleton hNx));
         exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (hNw_mem (Or.inl hp))));
         exact Or.inr (Or.inr (Or.inr (hNw_mem (Or.inr hq))))]
    have hcoal_yw := isCoalition_singleton_of_forall hyw hnuy hnuw fun v ↦ by
      rcases hcov v with rfl | rfl | rfl | hp | hq <;>
        [exact Or.inr (Or.inl (adj_of_neighborSet_singleton hNx).symm); exact Or.inl rfl;
         exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (hNw_mem (Or.inl hp))));
         exact Or.inr (Or.inr (Or.inr (hNw_mem (Or.inr hq))))]
    rw [isSingletonPartitionGraph_iff_forall]; intro v; right
    rcases hcov v with rfl | rfl | rfl | hp | hq
    · exact ⟨w, hcoal_xw⟩
    · exact ⟨w, hcoal_yw⟩
    · exact ⟨x, hcoal_xw.symm⟩
    · have hpx : v ≠ x := fun h ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hp)
      refine ⟨x, isCoalition_singleton_of_forall hpx (not_isUniversal_of_not_adj hpx fun hadj ↦ by
        have hm : v ∈ H.neighborSet x := hadj.symm
        rw [hNx, Set.mem_singleton_iff] at hm
        exact Set.disjoint_left.mp hdP (by simp) (hm ▸ hp))
        hnux fun u ↦ ?_⟩
      rcases hcov u with rfl | rfl | rfl | hp' | hq' <;>
        [exact Or.inr (Or.inr (Or.inl rfl));
         exact Or.inr (Or.inr (Or.inr (adj_of_neighborSet_singleton hNx)));
         exact Or.inr (Or.inl (hNw_mem (Or.inl hp)).symm);
         exact if h : u = v then Or.inl h else Or.inr (Or.inl (hP v hp u (Or.inl hp') h));
         exact Or.inr (Or.inl (hP v hp u (Or.inr hq')
           (fun h ↦ Set.disjoint_left.mp hPQ hp (h ▸ hq'))))]
    · have hqy : v ≠ y := fun h ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hq)
      have hqx : v ≠ x := fun h ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hq)
      refine ⟨y, isCoalition_singleton_of_forall hqy (not_isUniversal_of_not_adj hqx fun hadj ↦
        hqy (by have hm : v ∈ H.neighborSet x := hadj.symm; rw [hNx] at hm; exact hm))
        hnuy fun u ↦ ?_⟩
      rcases hcov u with rfl | rfl | rfl | hp' | hq' <;>
        [exact Or.inr (Or.inr (Or.inr (adj_of_neighborSet_singleton hNx).symm));
         exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl (hNw_mem (Or.inr hq)).symm);
         exact Or.inr (Or.inl (hP u hp' v (Or.inr hq)
           (fun h ↦ Set.disjoint_left.mp hPQ hp' (h ▸ hq))).symm);
         exact Or.inr (Or.inr (Or.inr (hyQ u hq')))]

/-- If `G` has minimum degree `2` and a unique universal vertex `f`, then `C(G) = |V|` if and
only if `G - f` belongs to $\mathcal{F}_1$. -/
theorem coalitionNumber_eq_card_iff_induce_isInF1_of_unique_universal [Fintype V]
    {G : SimpleGraph V} {f : V} (hmd : graphMinDegree G = 2) (hf : G.IsUniversal f)
    (huniq : ∀ v : V, G.IsUniversal v → v = f) :
    G.coalitionNumber = Fintype.card V ↔ IsInF1 (G.induce {v : V | v ≠ f}) := by
  classical
  have : Nonempty V := nonempty_of_graphMinDegree_pos (by rw [hmd]; decide)
  have hminG : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hcard4 : 4 ≤ Fintype.card V := by
    have h2lt := G.minDegree_lt_card; by_contra hlt; have hcard3 : Fintype.card V = 3 := by omega
    obtain ⟨v, hv⟩ : (Finset.univ.erase f : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ]; omega
    have h1 := hminG ▸ G.minDegree_le_degree v; have h2 := G.degree_lt_card_verts v
    have heq : G.neighborFinset v = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        G.card_neighborFinset_eq_degree]; omega)
    exact (Finset.mem_erase.mp hv).1 (huniq v fun w hvw ↦ (G.mem_neighborFinset v w).mp
      (heq ▸ Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩))
  obtain ⟨x, hxdeg⟩ := G.exists_minimal_degree_vertex
  have hx2 : G.degree x = 2 := by rw [← hxdeg, hminG]
  have hxf : x ≠ f := fun h ↦ by rw [h, degree_eq_card_sub_one_of_isUniversal hf] at hx2; omega
  have : Nonempty {v : V | v ≠ f} := ⟨⟨x, hxf⟩⟩
  have hmd' : graphMinDegree (G.induce {v : V | v ≠ f}) = 1 := by
    rw [graphMinDegree_eq]; refine le_antisymm ?_ ?_
    · calc (G.induce {v : V | v ≠ f}).minDegree
          ≤ (G.induce {v : V | v ≠ f}).degree ⟨x, hxf⟩ := minDegree_le_degree _ _
        _ = 1 := by have h := degree_induce_ne_add_one hf ⟨x, hxf⟩; dsimp only at h; omega
    · refine le_minDegree_of_forall_le_degree _ 1 fun v ↦ ?_
      have h1 := degree_induce_ne_add_one hf v
      have h2 : 2 ≤ G.degree v.1 := hminG ▸ G.minDegree_le_degree v.1; omega
  rw [← isSingletonPartitionGraph_iff_coalitionNumber, isSingletonPartitionGraph_iff_induce_ne hf]
  exact isSingletonPartitionGraph_iff_isInF1_of_minDegree_one hmd' fun ⟨u, hu⟩ huniv ↦ hu
    (huniq u fun w hne ↦ if hwf : w = f then hwf ▸ (hf hu.symm).symm
      else huniv (w := ⟨w, hwf⟩) fun heq ↦ hne (congrArg Subtype.val heq))

private lemma isSingletonPartitionGraph_join_bot_top_two (m : ℕ) :
    IsSingletonPartitionGraph
      (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin m))).join
        (⊤ : SimpleGraph (Fin 2))) := by
  let K := ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin m))).join (⊤ : SimpleGraph (Fin 2))
  rw [isSingletonPartitionGraph_iff_forall]; intro u; by_cases hm0 : m = 0
  · left; intro w hne; rcases u with (⟨u⟩ | u) | u <;> rcases w with (⟨w⟩ | w) | w <;>
      first | exact Fin.elim0 (hm0 ▸ w) | exact Fin.elim0 (hm0 ▸ u) |
        exact join_adj_inl_inr _ _ | exact join_adj_inr_inl _ _ |
        exact join_adj_inr.mpr (fun h ↦ hne (congrArg Sum.inr h)) |
        exact (hne (by rw [Fin.eq_zero u, Fin.eq_zero w])).elim
  · let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
    have hnu0 := not_isUniversal_of_not_adj (G := K) (u := .inl (.inl 0)) (w := .inl (.inr i₀))
      (by simp) (by simp [K])
    have hnui : ∀ i : Fin m, ¬ K.IsUniversal (.inl (.inr i)) := fun i ↦
      not_isUniversal_of_not_adj (w := .inl (.inl 0)) (by simp) (by simp [K])
    rcases u with (⟨u⟩ | i) | j
    · obtain rfl : u = 0 := Fin.eq_zero u
      refine Or.inr ⟨.inl (.inr i₀), isCoalition_singleton_of_forall (by simp) hnu0 (hnui i₀)
        fun v ↦ ?_⟩; rcases v with (⟨v⟩ | k) | l <;> [exact Or.inl (by simp [Fin.eq_zero v]);
        exact if hik : k = i₀ then Or.inr (Or.inr (Or.inl (by simp [hik])))
          else Or.inr (Or.inr (Or.inr (by simp [join_adj_inl, Ne.symm hik])));
        exact Or.inr (Or.inl (join_adj_inl_inr _ _))]
    · refine Or.inr ⟨.inl (.inl 0), isCoalition_singleton_of_forall (by simp) (hnui i) hnu0
        fun v ↦ ?_⟩; rcases v with (⟨v⟩ | k) | l <;>
        [exact Or.inr (Or.inr (Or.inl (by simp [Fin.eq_zero v])));
         exact if hki : k = i then Or.inl (by simp [hki])
           else Or.inr (Or.inl (by simp [join_adj_inl, Ne.symm hki]));
         exact Or.inr (Or.inl (join_adj_inl_inr _ _))]
    · left; intro w hne; rcases w with (⟨v⟩ | k) | l <;>
        [exact join_adj_inr_inl _ _; exact join_adj_inr_inl _ _;
         exact join_adj_inr.mpr fun h ↦ hne (congrArg Sum.inr h)]

/-- If `G` has minimum degree `2` and exactly two universal vertices, then `C(G) = |V|` if and
only if `G ≃g (K_1 ⊕ K_{n-3}) + K_2`. -/
theorem coalitionNumber_eq_card_iff_of_two_universal [Fintype V] {G : SimpleGraph V}
    (hmd : graphMinDegree G = 2) (hcard : {v : V | G.IsUniversal v}.ncard = 2) :
    G.coalitionNumber = Fintype.card V ↔
      Nonempty (G ≃g
        ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card V - 3)))).join (⊤ : SimpleGraph (Fin 2))) := by
  classical
  rw [← isSingletonPartitionGraph_iff_coalitionNumber]
  refine ⟨fun hsp ↦ ?_, fun ⟨e⟩ ↦ (isSingletonPartitionGraph_iff_of_iso e).mpr
    (isSingletonPartitionGraph_join_bot_top_two (Fintype.card V - 3))⟩
  have : Nonempty V := nonempty_of_graphMinDegree_pos (by rw [hmd]; decide)
  have hminG : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  let U : Finset V := ({v : V | G.IsUniversal v} : Set V).toFinset
  have hUcard : U.card = 2 := by rwa [← Set.ncard_eq_toFinset_card' {v : V | G.IsUniversal v}]
  obtain ⟨f₁, f₂, hf12, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have hf₁ : G.IsUniversal f₁ := by
    have : f₁ ∈ U := hUeq ▸ Finset.mem_insert_self f₁ {f₂}; simpa [U] using this
  have hf₂ : G.IsUniversal f₂ := by
    have : f₂ ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f₂)
    simpa [U] using this
  have hcard4 : 4 ≤ Fintype.card V := by
    have h2lt := G.minDegree_lt_card; by_contra hlt; have hcard3 : Fintype.card V = 3 := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard3, hUcard])
    have hv_not : v₀ ∉ U := (Finset.mem_sdiff.mp (hv₀ ▸ Finset.mem_singleton_self v₀)).2
    have hvu : G.IsUniversal v₀ := fun w hvw ↦ by
      by_cases hwU : w ∈ U
      · rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hwU
        rcases hwU with rfl | rfl <;> [exact (hf₁ hvw.symm).symm; exact (hf₂ hvw.symm).symm]
      · have hs : w ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩
        rw [hv₀, Finset.mem_singleton] at hs; exact (hvw hs.symm).elim
    exact hv_not (by simpa [U] using hvu)
  obtain ⟨x, hxdeg⟩ := G.exists_minimal_degree_vertex
  have hx2 : G.degree x = 2 := by rw [← hxdeg, hminG]
  have hxf₁ : x ≠ f₁ := fun h ↦ by rw [h, degree_eq_card_sub_one_of_isUniversal hf₁] at hx2; omega
  have hxf₂ : x ≠ f₂ := fun h ↦ by rw [h, degree_eq_card_sub_one_of_isUniversal hf₂] at hx2; omega
  have hxN : G.neighborFinset x = {f₁, f₂} := (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;>
      [exact (G.mem_neighborFinset x w).mpr (hf₁ hxf₁.symm).symm;
       exact (G.mem_neighborFinset x w).mpr (hf₂ hxf₂.symm).symm])
    (by rw [G.card_neighborFinset_eq_degree, hx2, Finset.card_pair hf12])).symm
  have hx_miss : ∀ w : V, w ≠ f₁ → w ≠ f₂ → ¬ G.Adj x w := fun w hw1 hw2 hadj ↦ by
    have hm := (G.mem_neighborFinset x w).mpr hadj; rw [hxN] at hm; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> contradiction
  let S₁ : Set V := {v : V | v ≠ f₁}; let f₂' : S₁ := ⟨f₂, hf12.symm⟩
  let S₂ : Set S₁ := {v : S₁ | v ≠ f₂'}; let H := (G.induce S₁).induce S₂
  have hf₂' : (G.induce S₁).IsUniversal f₂' := fun ⟨w, _⟩ hne ↦ hf₂ fun h ↦ hne (Subtype.ext h)
  have hsp2 : IsSingletonPartitionGraph H := (isSingletonPartitionGraph_iff_induce_ne hf₂').mp
    ((isSingletonPartitionGraph_iff_induce_ne hf₁).mp hsp)
  let x₀ : S₂ := ⟨⟨x, hxf₁⟩, fun h ↦ hxf₂ (congrArg Subtype.val h)⟩
  have hx₀_iso : ∀ w : S₂, ¬ H.Adj x₀ w := fun ⟨⟨w, hw1⟩, hw2⟩ ↦
    hx_miss w hw1 fun h ↦ hw2 (Subtype.ext h)
  have hclq : ∀ u v : S₂, u ≠ x₀ → v ≠ x₀ → u ≠ v → H.Adj u v := fun u v hux hvx huv ↦ by
    have hnu := not_isUniversal_of_not_adj hux fun h ↦ hx₀_iso u h.symm
    rcases (isSingletonPartitionGraph_iff_forall H).mp hsp2 u with h | ⟨t, hc⟩
    · exact (hnu h).elim
    · have htx : t = x₀ := by by_contra htx'; exact hx₀_iso u (adj_of_isCoalition_singleton_miss hc
        hux.symm (Ne.symm htx') (fun h ↦ hx₀_iso t h.symm)).symm
      subst htx; exact adj_of_isCoalition_singleton_miss hc huv.symm hvx (hx₀_iso v)
  let R : Finset V := Finset.univ \ {f₁, f₂, x}
  have hRcard : R.card = Fintype.card V - 3 := by
    have hc3 : ({f₁, f₂, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hf12, hxf₁.symm]),
        Finset.card_insert_of_notMem (by simp [hxf₂.symm]), Finset.card_singleton]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc3]
  let eR : R ≃ Fin (Fintype.card V - 3) := Fintype.equivFinOfCardEq (by simp [hRcard])
  have hRmem : ∀ i, (eR.symm i).1 ≠ f₁ ∧ (eR.symm i).1 ≠ f₂ ∧ (eR.symm i).1 ≠ x := fun i ↦ by
    have hm := (eR.symm i).2; simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hm; exact hm
  let fwd : (Fin 1 ⊕ Fin (Fintype.card V - 3)) ⊕ Fin 2 → V
    | .inl (.inl _) => x | .inl (.inr i) => (eR.symm i).1 | .inr j => if j = 0 then f₁ else f₂
  let bwd : V → (Fin 1 ⊕ Fin (Fintype.card V - 3)) ⊕ Fin 2 := fun v ↦
    if h1 : v = f₁ then .inr 0 else if h2 : v = f₂ then .inr 1 else if h3 : v = x then .inl (.inl 0)
    else .inl (.inr (eR ⟨v, by simp [R, h1, h2, h3]⟩))
  let mkS : ∀ {w : V}, w ≠ f₁ → w ≠ f₂ → S₂ := fun h1 h2 ↦
    ⟨⟨_, h1⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
  refine ⟨RelIso.symm {
    toFun := fwd, invFun := bwd
    left_inv := fun w ↦ by rcases w with (⟨j⟩ | i) | k <;>
      [(obtain rfl : j = 0 := Fin.eq_zero j; simp [fwd, bwd, hxf₁, hxf₂]);
       (obtain ⟨h1, h2, h3⟩ := hRmem i; simp [fwd, bwd, h1, h2, h3]);
       (fin_cases k <;> simp [fwd, bwd, hf12.symm])]
    right_inv := fun v ↦ by simp only [bwd]; split_ifs with h1 h2 h3 <;>
      [exact h1.symm; exact h2.symm; exact h3.symm; simp [fwd]]
    map_rel_iff' := fun {u v} ↦ by
      rcases u with (⟨u⟩ | i) | j <;> rcases v with (⟨v⟩ | i') | j'
      · obtain rfl : u = 0 := Fin.eq_zero u; obtain rfl : v = 0 := Fin.eq_zero v; simp [fwd]
      · obtain ⟨h1, h2, _⟩ := hRmem i'; simp only [Equiv.coe_fn_mk, fwd, join_adj_inl, sum_adj]
        exact ⟨fun h ↦ (hx_miss _ h1 h2 h).elim, False.elim⟩
      · fin_cases j' <;> simp [fwd, (hf₁ hxf₁.symm).symm, (hf₂ hxf₂.symm).symm]
      · obtain ⟨h1, h2, _⟩ := hRmem i; simp only [Equiv.coe_fn_mk, fwd, join_adj_inl, sum_adj]
        exact ⟨fun h ↦ (hx_miss _ h1 h2 h.symm).elim, False.elim⟩
      · obtain ⟨h1, h2, h3⟩ := hRmem i; obtain ⟨h1', h2', h3'⟩ := hRmem i'
        simp only [Equiv.coe_fn_mk, fwd, join_adj_inl, sum_adj_inr, top_adj]
        refine ⟨fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj), fun hne ↦ hclq
          (mkS h1 h2) (mkS h1' h2') (fun h ↦ h3 (congrArg (fun z : S₂ ↦ z.1.1) h))
          (fun h ↦ h3' (congrArg (fun z : S₂ ↦ z.1.1) h))
          (fun h ↦ hne (eR.symm.injective (Subtype.ext (congrArg (fun z : S₂ ↦ z.1.1) h))))⟩
      · obtain ⟨h1, h2, _⟩ := hRmem i; fin_cases j' <;>
          simp [fwd, (hf₁ h1.symm).symm, (hf₂ h2.symm).symm]
      · fin_cases j <;> simp [fwd, hf₁ hxf₁.symm, hf₂ hxf₂.symm]
      · obtain ⟨h1', h2', _⟩ := hRmem i'; fin_cases j <;> simp [fwd, hf₁ h1'.symm, hf₂ h2'.symm]
      · fin_cases j <;> fin_cases j' <;> simp [fwd, hf₁ hf12, hf₂ hf12.symm] }⟩

/-- If `G` has minimum degree `2` and at least three universal vertices, then `G ≃g cycleGraph 3`.
-/
theorem iso_cycleGraph_three_of_three_le_universal [Fintype V] {G : SimpleGraph V}
    (hmd : graphMinDegree G = 2) (hcard : 3 ≤ {v : V | G.IsUniversal v}.ncard) :
    Nonempty (G ≃g cycleGraph 3) := by
  classical
  have : Nonempty V := nonempty_of_graphMinDegree_pos (by rw [hmd]; decide)
  have hminG : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  obtain ⟨x, hxdeg⟩ := G.exists_minimal_degree_vertex
  have hx2 : G.degree x = 2 := by rw [← hxdeg, hminG]
  have hx_univ : G.IsUniversal x := by
    by_contra hxnu
    have hsub : {v : V | G.IsUniversal v} ⊆ G.neighborSet x := fun v hv ↦
      (hv fun h ↦ hxnu (by rw [← h]; exact hv)).symm
    have hnc : {v : V | G.IsUniversal v}.ncard ≤ (G.neighborFinset x).card := by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [← G.coe_neighborFinset, Set.ncard_coe_finset] at hle
    rw [G.card_neighborFinset_eq_degree, hx2] at hnc; omega
  have hcard3 : Fintype.card V = 3 := by
    rw [degree_eq_card_sub_one_of_isUniversal hx_univ] at hx2; have := G.minDegree_lt_card; omega
  have htop : G = ⊤ := by
    let U : Finset V := ({v : V | G.IsUniversal v} : Set V).toFinset
    have hUeq : U = Finset.univ := Finset.eq_univ_of_card U (by
      have h1 : 3 ≤ U.card := by rwa [← Set.ncard_eq_toFinset_card' {v : V | G.IsUniversal v}]
      have h2 : U.card ≤ 3 := hcard3 ▸ Finset.card_le_univ U; omega)
    ext u v; refine ⟨fun h ↦ G.ne_of_adj h, fun h ↦ ?_⟩
    have hm : u ∈ U := hUeq ▸ Finset.mem_univ u; exact (by simpa [U] using hm : G.IsUniversal u) h
  refine ⟨{ toEquiv := Fintype.equivFinOfCardEq hcard3, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rw [cycleGraph_three_eq_top, htop]; simp [(Fintype.equivFinOfCardEq hcard3).injective.eq_iff]
end UniversalVertices

/-! ### 5. Singleton Coalition Graphs of $\mathcal{F}_2$ and $\mathcal{F}_{2,\mathrm{rep}}$ -/

section CoalitionGraphsF2

variable {V : Type*}

/-- Every graph in $\mathcal{F}_2^1$ is an SP-graph whose singleton coalition graph lies in
$\mathcal{H}_2^1$. -/
theorem IsInF21.isSingletonPartitionGraph_and_isInH21 [Fintype V] {G : SimpleGraph V}
    (h : IsInF21 G) : IsSingletonPartitionGraph G ∧ IsInH21 (singletonCoalitionGraph G) := by
  rw [isInF21_def] at h
  rcases h with ⟨x, y, z, R₁, hxy, hxz, hyz, hd, huniv, hRne, hNx, hnyz, hR, _, hnu⟩
  let H := singletonCoalitionGraph G
  have hcov : ∀ v : V, v = x ∨ v = y ∨ v = z ∨ v ∈ R₁ := fun v ↦ by
    have hm : v ∈ ({x, y, z} ∪ R₁ : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with (rfl | rfl | rfl) | hr <;> tauto
  have hxy_c := isCoalition_singleton_of_forall hxy (hnu x) (hnu y) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hr <;> [exact Or.inl rfl;
      exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl (adj_right_of_neighborSet_pair hNx));
      exact Or.inr (Or.inr (Or.inr (hR v hr).1))]
  have hxz_c := isCoalition_singleton_of_forall hxz (hnu x) (hnu z) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hr <;> [exact Or.inl rfl;
      exact Or.inr (Or.inl (adj_left_of_neighborSet_pair hNx)); exact Or.inr (Or.inr (Or.inl rfl));
      exact Or.inr (Or.inr (Or.inr (hR v hr).2))]
  have hyz_c := isCoalition_singleton_of_forall hyz (hnu y) (hnu z) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hr <;> [exact Or.inr (Or.inl
      (adj_left_of_neighborSet_pair hNx).symm); exact Or.inl rfl;
      exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl (hR v hr).1)]
  have hR_c : ∀ r ∈ R₁, G.IsCoalition ({y} : Set V) ({r} : Set V) ∧
      G.IsCoalition ({z} : Set V) ({r} : Set V) := fun r hr ↦ by
    have hr_ne : r ≠ y ∧ r ≠ z := by
      have hm : r ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hd h hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
      exact ⟨hm.2.1, hm.2.2⟩
    refine ⟨?_, ?_⟩
    · refine isCoalition_singleton_of_forall hr_ne.1.symm (hnu y) (hnu r) fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hr'
      · exact Or.inr (Or.inl (adj_left_of_neighborSet_pair hNx).symm)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (hR r hr).2.symm))
      · exact Or.inr (Or.inl (hR v hr').1)
    · refine isCoalition_singleton_of_forall hr_ne.2.symm (hnu z) (hnu r) fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hr'
      · exact Or.inr (Or.inl (adj_right_of_neighborSet_pair hNx).symm)
      · exact Or.inr (Or.inr (Or.inr (hR r hr).1.symm))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hR v hr').2)
  refine ⟨(isSingletonPartitionGraph_iff_forall G).mpr fun v ↦ Or.inr ?_, (isInH21_def H).mpr
    ⟨x, y, z, R₁, hxy, hxz, hyz, hd, huniv, hRne, fun a ha b hb hab ↦ ?_,
      isIndepSet_singletonCoalitionGraph_of_not_adj (x := x) fun a ha ↦ ?_, fun r hr ↦
      ⟨(singletonCoalitionGraph_adj_iff G y r).mpr (hR_c r hr).1,
       (singletonCoalitionGraph_adj_iff G z r).mpr (hR_c r hr).2⟩⟩⟩
  · rcases hcov v with rfl | rfl | rfl | hr <;> [exact ⟨y, hxy_c⟩; exact ⟨x, hxy_c.symm⟩;
      exact ⟨x, hxz_c.symm⟩; exact ⟨y, (hR_c v hr).1.symm⟩]
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      [exact (hab rfl).elim; exact hxy_c; exact hxz_c; exact hxy_c.symm; exact (hab rfl).elim;
       exact hyz_c; exact hxz_c.symm; exact hyz_c.symm; exact (hab rfl).elim]
  · have hm : a ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hd h ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
    exact ⟨hm.1, not_adj_of_neighborSet_pair hNx hm.2.1 hm.2.2⟩

/-- Every graph in $\mathcal{F}_2^2$ is an SP-graph whose singleton coalition graph lies in
$\mathcal{H}_2^2$. -/
theorem IsInF22.isSingletonPartitionGraph_and_isInH22 [Fintype V] {G : SimpleGraph V}
    (h : IsInF22 G) : IsSingletonPartitionGraph G ∧ IsInH22 (singletonCoalitionGraph G) := by
  classical
  rw [isInF22_def] at h
  rcases h with ⟨x, y, z, L₁, R₁, hxy, hxz, hyz, hLR, hdL, hdR, huniv, hLne, hRne, hNx, hnyz, hy,
    hzR, hnzL, hLclq, _, hnu⟩
  have hcov : ∀ v : V, v = x ∨ v = y ∨ v = z ∨ v ∈ L₁ ∨ v ∈ R₁ := fun v ↦ by
    have hm : v ∈ ({x, y, z} ∪ L₁ ∪ R₁ : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with ((rfl | rfl | rfl) | hl) | hr <;> tauto
  have hyx_c := isCoalition_singleton_of_forall hxy.symm (hnu y) (hnu x) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hl | hr <;> [exact Or.inr (Or.inr (Or.inl rfl));
      exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr (adj_right_of_neighborSet_pair hNx)));
      exact Or.inr (Or.inl (hy v (Or.inl hl))); exact Or.inr (Or.inl (hy v (Or.inr hr)))]
  have hyz_c := isCoalition_singleton_of_forall hyz (hnu y) (hnu z) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hl | hr <;> [exact Or.inr (Or.inl
        (adj_left_of_neighborSet_pair hNx).symm); exact Or.inl rfl;
      exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl (hy v (Or.inl hl)));
      exact Or.inr (Or.inl (hy v (Or.inr hr)))]
  have hyR_c : ∀ r ∈ R₁, G.IsCoalition ({y} : Set V) ({r} : Set V) := fun r hr ↦
    isCoalition_singleton_of_forall (fun h ↦ Set.disjoint_left.mp hdR (by simp) (h.symm ▸ hr))
      (hnu y) (hnu r) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hl | hr' <;> [exact Or.inr (Or.inl
        (adj_left_of_neighborSet_pair hNx).symm); exact Or.inl rfl;
      exact Or.inr (Or.inr (Or.inr (hzR r hr).symm)); exact Or.inr (Or.inl (hy v (Or.inl hl)));
      exact Or.inr (Or.inl (hy v (Or.inr hr')))]
  have hzL_c : ∀ l ∈ L₁, G.IsCoalition ({z} : Set V) ({l} : Set V) := fun l hl ↦
    isCoalition_singleton_of_forall (fun h ↦ Set.disjoint_left.mp hdL (by simp) (h.symm ▸ hl))
      (hnu z) (hnu l) fun v ↦ by
    rcases hcov v with rfl | rfl | rfl | hl' | hr' <;> [exact Or.inr (Or.inl
        (adj_right_of_neighborSet_pair hNx).symm); exact Or.inr (Or.inr (Or.inr
        (hy l (Or.inl hl)).symm)); exact Or.inl rfl;
      exact if hll' : v = l then Or.inr (Or.inr (Or.inl hll'))
        else Or.inr (Or.inr (Or.inr (hLclq hl hl' (Ne.symm hll'))));
      exact Or.inr (Or.inl (hzR v hr'))]
  refine ⟨(isSingletonPartitionGraph_iff_forall G).mpr fun v ↦ Or.inr ?_, ?_⟩
  · rcases hcov v with rfl | rfl | rfl | hl | hr <;> [exact ⟨y, hyx_c.symm⟩; exact ⟨x, hyx_c⟩;
      exact ⟨y, hyz_c.symm⟩; exact ⟨z, (hzL_c v hl).symm⟩; exact ⟨y, (hyR_c v hr).symm⟩]
  · rw [isInH22_def]
    refine ⟨x, y, z, L₁, R₁, hxy, hxz, hyz, hLR, hdL, hdR,
      by rw [Set.union_right_comm]; exact huniv, hRne, hLne, hyx_c, hyz_c, ?_,
      isIndepSet_singletonCoalitionGraph_of_not_adj (x := x) fun a ha ↦ ?_, hyR_c, fun l hl ↦
      not_isCoalition_singleton_of_witness hyz.symm (fun h ↦ Set.disjoint_left.mp hdL (by simp)
        (h.symm ▸ hl)) hnyz (fun h ↦ hnzL l hl h.symm), hzL_c⟩
    · obtain ⟨l, hl⟩ := hLne
      have hnl : l ≠ x ∧ l ≠ y ∧ l ≠ z := by
        have hm : l ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hdL h hl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
      exact not_isCoalition_singleton_of_witness hnl.1 hnl.2.2
        (not_adj_of_neighborSet_pair hNx hnl.2.1 hnl.2.2) (hnzL l hl)
    · have hm : a ∉ ({x, y, z} : Set V) := fun h ↦ by
        rcases ha with h' | h' <;>
          [exact Set.disjoint_left.mp hdL h h'; exact Set.disjoint_left.mp hdR h h']
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
      exact ⟨hm.1, not_adj_of_neighborSet_pair hNx hm.2.1 hm.2.2⟩

private lemma f23Core_cov_all {x y z : V} {L₁ R₁ R₂ L₂ : Set V}
    (huniv : {x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ = Set.univ) (v : V) :
    v = x ∨ v = y ∨ v = z ∨ v ∈ L₁ ∨ v ∈ R₁ ∨ v ∈ R₂ ∨ v ∈ L₂ := by
  have hm : v ∈ ({x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ : Set V) := huniv ▸ Set.mem_univ v
  rcases hm with ((((rfl | rfl | rfl) | h) | h) | h) | h <;> tauto

private lemma f23Core_coal_y {G : SimpleGraph V} {x y z : V} {L₁ R₁ R₂ L₂ : Set V}
    (huniv : {x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ = Set.univ) (hNx : G.neighborSet x = {y, z})
    (hy1 : ∀ u ∈ L₁ ∪ R₁, G.Adj y u) (hnu : ∀ v : V, ¬ G.IsUniversal v) {u : V} (huy : u ≠ y)
    (hdz : G.Adj y z ∨ G.Adj z u ∨ u = z) (hR2 : ∀ r₂ ∈ R₂, r₂ = u ∨ G.Adj u r₂)
    (hL2 : ∀ l₂ ∈ L₂, l₂ = u ∨ G.Adj u l₂) : G.IsCoalition ({y} : Set V) ({u} : Set V) := by
  refine isCoalition_singleton_of_forall huy.symm (hnu y) (hnu u) fun v ↦ ?_
  rcases f23Core_cov_all huniv v with rfl | rfl | rfl | hl1 | hr1 | hr2 | hl2 <;>
    [exact Or.inr (Or.inl (adj_left_of_neighborSet_pair hNx).symm); exact Or.inl rfl;
     exact hdz.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦
       h.elim (fun h ↦ Or.inr (Or.inr (Or.inr h.symm))) fun h ↦ Or.inr (Or.inr (Or.inl h.symm));
     exact Or.inr (Or.inl (hy1 v (Or.inl hl1))); exact Or.inr (Or.inl (hy1 v (Or.inr hr1)));
     exact (hR2 v hr2).elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) fun h ↦ Or.inr (Or.inr (Or.inr h));
     exact (hL2 v hl2).elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) fun h ↦ Or.inr (Or.inr (Or.inr h))]

private lemma f23Core_coal_z {G : SimpleGraph V} {x y z : V} {L₁ R₁ R₂ L₂ : Set V}
    (huniv : {x, y, z} ∪ L₁ ∪ R₁ ∪ R₂ ∪ L₂ = Set.univ) (hNx : G.neighborSet x = {y, z})
    (hz1 : ∀ u ∈ R₁ ∪ R₂, G.Adj z u) (hnu : ∀ v : V, ¬ G.IsUniversal v) {u : V} (huz : u ≠ z)
    (hdy : G.Adj y z ∨ G.Adj y u ∨ u = y) (hL1 : ∀ l₁ ∈ L₁, l₁ = u ∨ G.Adj u l₁)
    (hL2 : ∀ l₂ ∈ L₂, l₂ = u ∨ G.Adj u l₂) : G.IsCoalition ({z} : Set V) ({u} : Set V) := by
  refine isCoalition_singleton_of_forall huz.symm (hnu z) (hnu u) fun v ↦ ?_
  rcases f23Core_cov_all huniv v with rfl | rfl | rfl | hl1 | hr1 | hr2 | hl2 <;>
    [exact Or.inr (Or.inl (adj_right_of_neighborSet_pair hNx).symm);
     exact hdy.elim (fun h ↦ Or.inr (Or.inl h.symm)) fun h ↦
       h.elim (fun h ↦ Or.inr (Or.inr (Or.inr h.symm))) fun h ↦ Or.inr (Or.inr (Or.inl h.symm));
     exact Or.inl rfl;
     exact (hL1 v hl1).elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) fun h ↦ Or.inr (Or.inr (Or.inr h));
     exact Or.inr (Or.inl (hz1 v (Or.inl hr1))); exact Or.inr (Or.inl (hz1 v (Or.inr hr2)));
     exact (hL2 v hl2).elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) fun h ↦ Or.inr (Or.inr (Or.inr h))]

private lemma f23Core_coal_L1 [Fintype V] {G : SimpleGraph V} {x y z : V} {L₁ R₁ R₂ L₂ W : Set V}
    (hcore : IsInF23Core G x y z L₁ R₁ R₂ L₂ W) (u : V) (hu : u ∈ L₁)
    (hcl : ∀ v ∈ L₁, v ≠ u → G.Adj u v) : G.IsCoalition ({z} : Set V) ({u} : Set V) := by
  classical
  rw [isInF23Core_def] at hcore
  rcases hcore with ⟨_, _, _, _, _, d3, _, _, _, hdxyz, huniv, _, hL2W, _, hNx, _, hWu, hy1, _,
    hz1, _, _, _, _, hnu⟩
  have hnot : u ∉ ({x, y, z} : Set V) := fun hm ↦
    Set.disjoint_left.mp hdxyz hm (Or.inl (Or.inl (Or.inl hu)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact f23Core_coal_z huniv hNx hz1 hnu hnot.2.2 (Or.inr (Or.inl (hy1 u (Or.inl hu))))
    (fun v hv ↦ if h : v = u then Or.inl h else Or.inr (hcl v hv h)) fun l₂ hl₂ ↦
      Or.inr (hWu l₂ (hL2W hl₂) u (Or.inl (Or.inl hu))
        (fun h ↦ Set.disjoint_left.mp d3 hu (h ▸ hl₂))).symm

private lemma f23Core_coal_R2 [Fintype V] {G : SimpleGraph V} {x y z : V} {L₁ R₁ R₂ L₂ W : Set V}
    (hcore : IsInF23Core G x y z L₁ R₁ R₂ L₂ W) (u : V) (hu : u ∈ R₂)
    (hcl : ∀ v ∈ R₂, v ≠ u → G.Adj u v) : G.IsCoalition ({y} : Set V) ({u} : Set V) := by
  classical
  rw [isInF23Core_def] at hcore
  rcases hcore with ⟨_, _, _, _, _, _, _, _, d6, hdxyz, huniv, _, hL2W, _, hNx, _, hWu, hy1, _,
    hz1, _, _, _, _, hnu⟩
  have hnot : u ∉ ({x, y, z} : Set V) := fun hm ↦ Set.disjoint_left.mp hdxyz hm (Or.inl (Or.inr hu))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact f23Core_coal_y huniv hNx hy1 hnu hnot.2.1 (Or.inr (Or.inl (hz1 u (Or.inr hu))))
    (fun v hv ↦ if h : v = u then Or.inl h else Or.inr (hcl v hv h)) fun l₂ hl₂ ↦
      Or.inr (hWu l₂ (hL2W hl₂) u (Or.inr hu) (fun h ↦ Set.disjoint_left.mp d6 hu (h ▸ hl₂))).symm

private lemma f23Core_sp [Fintype V] {G : SimpleGraph V} {x y z : V} {L₁ R₁ R₂ L₂ W : Set V}
    (hcore : IsInF23Core G x y z L₁ R₁ R₂ L₂ W)
    (hxW : ∃ w ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂, G.IsCoalition ({x} : Set V) ({w} : Set V))
    (hcoal_u : ∀ u ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂, G.IsCoalition ({x} : Set V) ({u} : Set V) ∨
      G.IsCoalition ({y} : Set V) ({u} : Set V) ∨ G.IsCoalition ({z} : Set V) ({u} : Set V)) :
    IsSingletonPartitionGraph G := by
  classical
  have hc := hcore; rw [isInF23Core_def] at hc
  rcases hc with ⟨_, _, hyz, _, _, d3, _, d5, d6, hdxyz, huniv, _, hL2W, _, hNx, hWclq, hWu, hy1,
    hny2, hz1, hnz2, _, hyz_cases, hmd, hnu⟩
  have hmin : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hnVx : ∀ {v : V}, v ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂ → v ≠ x ∧ v ≠ y ∧ v ≠ z := fun {v} hv ↦ by
    have hn : v ∉ ({x, y, z} : Set V) := fun hm ↦ Set.disjoint_left.mp hdxyz hm hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn; exact hn
  have hpick : ∀ (a : V), ¬ G.neighborFinset a ⊆ {x} := fun a hs ↦ by
    have hc := Finset.card_le_card hs; simp only [Finset.card_singleton] at hc
    rw [G.card_neighborFinset_eq_degree] at hc
    have := hmin ▸ G.minDegree_le_degree a; omega
  rw [isSingletonPartitionGraph_iff_forall]; intro v; right
  rcases f23Core_cov_all huniv v with hvx | hvy | hvz | hl1 | hr1 | hr2 | hl2
  · obtain ⟨w, _, hw⟩ := hxW; exact ⟨w, hvx ▸ hw⟩
  · rw [hvy]; by_cases hL2e : L₂ = ∅
    · exact ⟨z, f23Core_coal_y huniv hNx hy1 hnu hyz.symm (Or.inr (Or.inr rfl))
        (fun r₂ hr₂ ↦ Or.inr (hz1 r₂ (Or.inr hr₂))) fun l₂ hl₂ ↦ (hL2e ▸ hl₂).elim⟩
    · obtain ⟨l₂, hl₂⟩ := Set.nonempty_iff_ne_empty.mpr hL2e
      by_cases hyz_adj : G.Adj y z
      · exact ⟨l₂, f23Core_coal_y huniv hNx hy1 hnu (hnVx (Or.inr hl₂)).2.1 (Or.inl hyz_adj)
          (fun r₂ hr₂ ↦ Or.inr (hWu l₂ (hL2W hl₂) r₂ (Or.inr hr₂)
            fun h ↦ Set.disjoint_left.mp d6 hr₂ (h ▸ hl₂))) fun l₂' hl₂' ↦
          if h : l₂' = l₂ then Or.inl h else Or.inr (hWclq (hL2W hl₂) (hL2W hl₂') (Ne.symm h))⟩
      · obtain ⟨u, huN, hux⟩ := Finset.not_subset.mp (hpick z)
        rw [mem_neighborFinset] at huN; simp only [Finset.mem_singleton] at hux
        have huy : u ≠ y := fun h ↦ hyz_adj (h ▸ huN.symm)
        have hR2u : ∀ {w : V}, w ∈ R₂ → G.IsCoalition ({y} : Set V) ({w} : Set V) := fun hw ↦ by
          rcases hyz_cases with ⟨_, _, hRclq⟩ | ⟨hyz_a, _, _⟩
          · exact f23Core_coal_R2 hcore _ hw fun v' hv' hne ↦ hRclq hw hv' hne.symm
          · exact (hyz_adj hyz_a).elim
        rcases f23Core_cov_all huniv u with rfl | rfl | huz' | hl1 | hr1 | hr2 | hl2'
        · exact (hux rfl).elim
        · exact (huy rfl).elim
        · exact ((G.ne_of_adj huN).symm huz').elim
        · exact (hnz2 u (Or.inl hl1) huN).elim
        · by_cases hR2e : R₂ = ∅
          · exact ⟨u, f23Core_coal_y huniv hNx hy1 hnu huy (Or.inr (Or.inl huN))
              (fun r₂ hr₂ ↦ (hR2e ▸ hr₂).elim) fun l₂' hl₂' ↦
              Or.inr (hWu l₂' (hL2W hl₂') u (Or.inl (Or.inr hr1))
                fun h ↦ Set.disjoint_left.mp d5 hr1 (h ▸ hl₂')).symm⟩
          · exact ⟨_, hR2u (Set.nonempty_iff_ne_empty.mpr hR2e).some_mem⟩
        · exact ⟨u, hR2u hr2⟩
        · exact (hnz2 u (Or.inr hl2') huN).elim
  · rw [hvz]; by_cases hL2e : L₂ = ∅
    · exact ⟨y, (f23Core_coal_y huniv hNx hy1 hnu hyz.symm (Or.inr (Or.inr rfl))
        (fun r₂ hr₂ ↦ Or.inr (hz1 r₂ (Or.inr hr₂))) fun l₂ hl₂ ↦ (hL2e ▸ hl₂).elim).symm⟩
    · obtain ⟨l₂, hl₂⟩ := Set.nonempty_iff_ne_empty.mpr hL2e
      by_cases hyz_adj : G.Adj y z
      · exact ⟨l₂, f23Core_coal_z huniv hNx hz1 hnu (hnVx (Or.inr hl₂)).2.2 (Or.inl hyz_adj)
          (fun l₁ hl₁ ↦ Or.inr (hWu l₂ (hL2W hl₂) l₁ (Or.inl (Or.inl hl₁))
            fun h ↦ Set.disjoint_left.mp d3 hl₁ (h ▸ hl₂))) fun l₂' hl₂' ↦
          if h : l₂' = l₂ then Or.inl h else Or.inr (hWclq (hL2W hl₂) (hL2W hl₂') (Ne.symm h))⟩
      · obtain ⟨u, huN, hux⟩ := Finset.not_subset.mp (hpick y)
        rw [mem_neighborFinset] at huN; simp only [Finset.mem_singleton] at hux
        have huz : u ≠ z := fun h ↦ hyz_adj (h ▸ huN)
        have hL1u : ∀ {w : V}, w ∈ L₁ → G.IsCoalition ({z} : Set V) ({w} : Set V) := fun hw ↦ by
          rcases hyz_cases with ⟨_, hLclq, _⟩ | ⟨hyz_a, _, _⟩
          · exact f23Core_coal_L1 hcore _ hw fun v' hv' hne ↦ hLclq hw hv' hne.symm
          · exact (hyz_adj hyz_a).elim
        rcases f23Core_cov_all huniv u with rfl | huy' | rfl | hl1 | hr1 | hr2 | hl2'
        · exact (hux rfl).elim
        · exact ((G.ne_of_adj huN).symm huy').elim
        · exact (huz rfl).elim
        · exact ⟨u, hL1u hl1⟩
        · by_cases hL1e : L₁ = ∅
          · exact ⟨u, f23Core_coal_z huniv hNx hz1 hnu huz (Or.inr (Or.inl huN))
              (fun l₁ hl₁ ↦ (hL1e ▸ hl₁).elim) fun l₂' hl₂' ↦
              Or.inr (hWu l₂' (hL2W hl₂') u (Or.inl (Or.inr hr1))
                fun h ↦ Set.disjoint_left.mp d5 hr1 (h ▸ hl₂')).symm⟩
          · exact ⟨_, hL1u (Set.nonempty_iff_ne_empty.mpr hL1e).some_mem⟩
        · exact (hny2 u (Or.inl hr2) huN).elim
        · exact (hny2 u (Or.inr hl2') huN).elim
  · rcases hcoal_u v (Or.inl (Or.inl (Or.inl hl1))) with h | h | h <;> exact ⟨_, h.symm⟩
  · rcases hcoal_u v (Or.inl (Or.inl (Or.inr hr1))) with h | h | h <;> exact ⟨_, h.symm⟩
  · rcases hcoal_u v (Or.inl (Or.inr hr2)) with h | h | h <;> exact ⟨_, h.symm⟩
  · rcases hcoal_u v (Or.inr hl2) with h | h | h <;> exact ⟨_, h.symm⟩

/-- Structural characterization of the singleton coalition graph of any graph satisfying
`IsInF23Core` with `(L₁ ∪ L₂).Nonempty` and `(R₂ ∪ L₂).Nonempty`. -/
theorem isInF23Repaired_witness_isInH23 [Fintype V] {G : SimpleGraph V} {x y z : V}
    {L₁ R₁ R₂ L₂ W : Set V} (hcore : IsInF23Core G x y z L₁ R₁ R₂ L₂ W)
    (hL : (L₁ ∪ L₂).Nonempty) (hR : (R₂ ∪ L₂).Nonempty) :
    let H := singletonCoalitionGraph G
    let W' := {w : V | w ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂ ∧ G.IsCoalition ({x} : Set V) ({w} : Set V)}
    let L₁' := L₁ \ W'
    let R₁' := R₁ \ W'
    let R₂' := R₂ \ W'
    IsSingletonPartitionGraph G ∧ W ⊆ W' ∧ L₂ ⊆ W' ∧ (H.Adj y z ↔ L₂ = ∅) ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Disjoint L₁' R₁' ∧ Disjoint L₁' R₂' ∧ Disjoint L₁' W' ∧
    Disjoint R₁' R₂' ∧ Disjoint R₁' W' ∧ Disjoint R₂' W' ∧
    Disjoint ({x, y, z} : Set V) (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧
    {x, y, z} ∪ L₁' ∪ R₁' ∪ R₂' ∪ W' = Set.univ ∧ W'.Nonempty ∧
    H.IsIndepSet (L₁' ∪ R₁' ∪ R₂' ∪ W') ∧ ¬ H.Adj x y ∧ ¬ H.Adj x z ∧
    (∀ w ∈ W', H.Adj x w) ∧ (∀ u ∈ L₁' ∪ R₁' ∪ R₂', ¬ H.Adj x u) ∧
    (∀ u ∈ L₁' ∪ R₁' ∪ R₂', H.Adj y u ∨ H.Adj z u) := by
  dsimp only; classical
  have hcore' := hcore; rw [isInF23Core_def] at hcore
  rcases hcore with ⟨hxy, hxz, hyz, d1, d2, d3, d4, d5, d6, hdxyz, huniv, hWsub, hL2W, hWne, hNx,
    hWclq, hWu, hy1, hny2, hz1, hnz2, hR1, hyz_cases, _, hnu⟩
  let H := singletonCoalitionGraph G; let V_x : Set V := L₁ ∪ R₁ ∪ R₂ ∪ L₂
  let W' : Set V := {w : V | w ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂ ∧ G.IsCoalition ({x} : Set V) ({w} : Set V)}
  let L₁' : Set V := L₁ \ W'; let R₁' : Set V := R₁ \ W'; let R₂' : Set V := R₂ \ W'
  have hnVx : ∀ {v : V}, v ∈ V_x → v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ ¬ G.Adj x v := fun hv ↦ by
    have hnot : _ ∉ ({x, y, z} : Set V) := fun hm ↦ Set.disjoint_left.mp hdxyz hm hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2, not_adj_of_neighborSet_pair hNx hnot.2.1 hnot.2.2⟩
  have hWW' : W ⊆ W' := fun w hw ↦ ⟨hWsub hw,
    isCoalition_singleton_of_forall (hnVx (hWsub hw)).1.symm (hnu x) (hnu w) fun v ↦ by
      have hw_v : ∀ u ∈ V_x, u ≠ w → G.Adj w u := fun u hu hne ↦ by
        rcases hu with ((h | h) | h) | h <;> [exact hWu w hw u (Or.inl (Or.inl h)) hne;
          exact hWu w hw u (Or.inl (Or.inr h)) hne; exact hWu w hw u (Or.inr h) hne;
          exact hWclq hw (hL2W h) hne.symm]
      let f : v ∈ V_x → v = w ∨ G.Adj w v := fun hv ↦
        if h : v = w then Or.inl h else Or.inr (hw_v v hv h)
      rcases f23Core_cov_all huniv v with rfl | rfl | rfl | hl1 | hr1 | hr2 | hl2 <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl (adj_left_of_neighborSet_pair hNx));
         exact Or.inr (Or.inl (adj_right_of_neighborSet_pair hNx));
         exact (f (Or.inl (Or.inl (Or.inl hl1)))).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
           fun h ↦ Or.inr (Or.inr (Or.inr h));
         exact (f (Or.inl (Or.inl (Or.inr hr1)))).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
           fun h ↦ Or.inr (Or.inr (Or.inr h));
         exact (f (Or.inl (Or.inr hr2))).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
           fun h ↦ Or.inr (Or.inr (Or.inr h));
         exact (f (Or.inr hl2)).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
           fun h ↦ Or.inr (Or.inr (Or.inr h))]⟩
  have hL2W' : L₂ ⊆ W' := hL2W.trans hWW'; have hW'ne : W'.Nonempty := hWne.mono hWW'
  have hpart_eq : L₁' ∪ R₁' ∪ R₂' ∪ W' = V_x := by
    ext v; by_cases hw : v ∈ W'
    · simp only [Set.mem_union, hw, or_true, true_iff]; exact hw.1
    · have hnl2 : v ∉ L₂ := fun hl2 ↦ hw (hL2W' hl2)
      simp only [L₁', R₁', R₂', Set.mem_union, Set.mem_sdiff, V_x, hw, not_false_eq_true,
        and_true, or_false, hnl2]
  have hL2u : ∀ {u : V}, u ∈ L₁ ∪ R₁ ∪ R₂ → ∀ l₂ ∈ L₂, l₂ = u ∨ G.Adj u l₂ := fun hu l₂ hl₂ ↦
    Or.inr (hWu l₂ (hL2W hl₂) _ hu fun h ↦ by
      rcases hu with (h' | h') | h' <;>
        [exact Set.disjoint_left.mp d3 h' (h ▸ hl₂); exact Set.disjoint_left.mp d5 h' (h ▸ hl₂);
         exact Set.disjoint_left.mp d6 h' (h ▸ hl₂)]).symm
  have hLR_adj : ∀ u ∈ L₁' ∪ R₁' ∪ R₂', H.Adj y u ∨ H.Adj z u := fun u hu ↦ by
    simp only [H, singletonCoalitionGraph_adj_iff]; rcases hu with (hu | hu) | hu
    · rcases hyz_cases with ⟨_, hLclq, _⟩ | ⟨hyz_a, hL, _⟩
      · exact Or.inr (f23Core_coal_L1 hcore' u hu.1 fun v hv hne ↦ hLclq hu.1 hv hne.symm)
      · rcases hL u hu.1 with hll | lr2
        · exact Or.inr (f23Core_coal_L1 hcore' u hu.1 hll)
        · exact Or.inl (f23Core_coal_y huniv hNx hy1 hnu (hnVx (Or.inl (Or.inl (Or.inl hu.1)))).2.1
            (Or.inl hyz_a) (fun r₂ hr₂ ↦ Or.inr (lr2 r₂ hr₂)) (hL2u (Or.inl (Or.inl hu.1))))
    · rcases hR1 u hu.1 with hul | hur2
      · exact Or.inr (f23Core_coal_z huniv hNx hz1 hnu (hnVx (Or.inl (Or.inl (Or.inr hu.1)))).2.2.1
          (Or.inr (Or.inl (hy1 u (Or.inr hu.1)))) (fun l₁ hl₁ ↦ Or.inr (hul l₁ hl₁))
          (hL2u (Or.inl (Or.inr hu.1))))
      · exact Or.inl (f23Core_coal_y huniv hNx hy1 hnu (hnVx (Or.inl (Or.inl (Or.inr hu.1)))).2.1
          (Or.inr (Or.inl (hz1 u (Or.inl hu.1)))) (fun r₂ hr₂ ↦ Or.inr (hur2 r₂ hr₂))
          (hL2u (Or.inl (Or.inr hu.1))))
    · rcases hyz_cases with ⟨_, _, hRclq⟩ | ⟨hyz_a, _, hR⟩
      · exact Or.inl (f23Core_coal_R2 hcore' u hu.1 fun v hv hne ↦ hRclq hu.1 hv hne.symm)
      · rcases hR u hu.1 with r2l | r2r2
        · exact Or.inr (f23Core_coal_z huniv hNx hz1 hnu (hnVx (Or.inl (Or.inr hu.1))).2.2.1
            (Or.inl hyz_a) (fun l₁ hl₁ ↦ Or.inr (r2l l₁ hl₁)) (hL2u (Or.inr hu.1)))
        · exact Or.inl (f23Core_coal_R2 hcore' u hu.1 r2r2)
  have hdxyz' : Disjoint ({x, y, z} : Set V) (L₁' ∪ R₁' ∪ R₂' ∪ W') := by
    rw [hpart_eq]; exact hdxyz
  have huniv' : {x, y, z} ∪ L₁' ∪ R₁' ∪ R₂' ∪ W' = Set.univ := by
    simp only [Set.union_assoc] at hpart_eq ⊢; erw [hpart_eq]; dsimp only [V_x]
    simp only [Set.union_assoc] at huniv ⊢; exact huniv
  have hind' : H.IsIndepSet (L₁' ∪ R₁' ∪ R₂' ∪ W') := by
    rw [hpart_eq]; exact isIndepSet_singletonCoalitionGraph_of_not_adj (x := x)
      fun a ha ↦ ⟨(hnVx ha).1, (hnVx ha).2.2.2⟩
  refine ⟨f23Core_sp hcore' (by obtain ⟨w, hw⟩ := hW'ne; exact ⟨w, hw.1, hw.2⟩) fun u hu ↦ ?_,
    hWW', hL2W', ⟨fun hadj ↦ ?_, fun hL2e ↦ (singletonCoalitionGraph_adj_iff G y z).mpr
      (f23Core_coal_y huniv hNx hy1 hnu hyz.symm (Or.inr (Or.inr rfl))
        (fun r₂ hr₂ ↦ Or.inr (hz1 r₂ (Or.inr hr₂))) fun l₂ hl₂ ↦ (hL2e ▸ hl₂).elim)⟩,
    hxy, hxz, hyz, d1.mono Set.sdiff_subset Set.sdiff_subset,
    d2.mono Set.sdiff_subset Set.sdiff_subset, disjoint_sdiff_self_left,
    d4.mono Set.sdiff_subset Set.sdiff_subset, disjoint_sdiff_self_left, disjoint_sdiff_self_left,
    hdxyz', huniv', hW'ne, hind', ?_, ?_, fun w hw ↦ hw.2, fun u hu ↦ ?_, hLR_adj⟩
  · by_cases hw : u ∈ W'
    · exact Or.inl hw.2
    · have hu' : u ∈ L₁' ∪ R₁' ∪ R₂' := by
        rcases hu with ((h | h) | h) | h <;> [exact Or.inl (Or.inl ⟨h, hw⟩);
          exact Or.inl (Or.inr ⟨h, hw⟩); exact Or.inr ⟨h, hw⟩; exact (hw (hL2W' h)).elim]
      rcases hLR_adj u hu' with hy | hz <;>
        [exact Or.inr (Or.inl ((singletonCoalitionGraph_adj_iff G y u).mp hy));
         exact Or.inr (Or.inr ((singletonCoalitionGraph_adj_iff G z u).mp hz))]
  · rw [singletonCoalitionGraph_adj_iff] at hadj; by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, huy, huz, _⟩ := hnVx (Or.inr hu)
    exact not_isCoalition_singleton_of_witness huy huz
      (hny2 u (Or.inr hu)) (hnz2 u (Or.inr hu)) hadj
  · obtain ⟨u, hu⟩ := hR; obtain ⟨hux, huy, _, hnux⟩ := hnVx (hu.elim (fun h ↦ Or.inl (Or.inr h))
      Or.inr); exact not_isCoalition_singleton_of_witness hux huy hnux (hny2 u hu)
  · obtain ⟨u, hu⟩ := hL; obtain ⟨hux, _, huz, hnux⟩ := hnVx
      (hu.elim (fun h ↦ Or.inl (Or.inl (Or.inl h))) Or.inr)
    exact not_isCoalition_singleton_of_witness hux huz hnux (hnz2 u hu)
  · simp only [singletonCoalitionGraph_adj_iff]; rcases hu with (hu | hu) | hu <;>
      [exact fun hc ↦ hu.2 ⟨Or.inl (Or.inl (Or.inl hu.1)), hc⟩;
       exact fun hc ↦ hu.2 ⟨Or.inl (Or.inl (Or.inr hu.1)), hc⟩;
       exact fun hc ↦ hu.2 ⟨Or.inl (Or.inr hu.1), hc⟩]

/-- Every graph in $\mathcal{F}_{2,\mathrm{rep}}^3$ is an SP-graph whose singleton coalition graph
lies in $\mathcal{H}_2^3$. -/
theorem IsInF23Repaired.isSingletonPartitionGraph_and_isInH23 [Fintype V] {G : SimpleGraph V}
    (h : IsInF23Repaired G) :
    IsSingletonPartitionGraph G ∧ IsInH23 (singletonCoalitionGraph G) := by
  rw [isInF23Repaired_def] at h; rcases h with ⟨x, y, z, L₁, R₁, R₂, L₂, W, hL, hR, hcore⟩
  obtain ⟨hsp, _, _, _, hxy, hxz, hyz, d1, d2, d3, d4, d5, d6, hdxyz, huniv, hWne, hind, hnxy,
    hnxz, hxW, hnx, hyz_u⟩ := isInF23Repaired_witness_isInH23 hcore hL hR
  refine ⟨hsp, ?_⟩; rw [isInH23_def]
  exact ⟨x, y, z, _, _, _, _, hxy, hxz, hyz, d1, d2, d3, d4, d5, d6, hdxyz, huniv, hWne, hind,
    hnxy, hnxz, hxW, hnx, hyz_u⟩

/-- Every graph in $\mathcal{F}_{2,\mathrm{rep}}$ is an SP-graph whose singleton coalition graph
lies in $\mathcal{H}_2$. -/
theorem isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired [Fintype V] {G : SimpleGraph V}
    (h : IsInF2Repaired G) : IsSingletonPartitionGraph G ∧ IsInH2 (singletonCoalitionGraph G) := by
  rw [isInF2Repaired_def] at h; rw [isInH2_def]; rcases h with h21 | h22 | h23 <;>
    [exact ⟨h21.isSingletonPartitionGraph_and_isInH21.1,
      Or.inl h21.isSingletonPartitionGraph_and_isInH21.2⟩;
     exact ⟨h22.isSingletonPartitionGraph_and_isInH22.1,
      Or.inr (Or.inl h22.isSingletonPartitionGraph_and_isInH22.2)⟩;
     exact ⟨h23.isSingletonPartitionGraph_and_isInH23.1,
      Or.inr (Or.inr h23.isSingletonPartitionGraph_and_isInH23.2)⟩]

/-- Every graph in $\mathcal{F}_2$ is an SP-graph whose singleton coalition graph lies in
$\mathcal{H}_2$. -/
theorem isSingletonPartitionGraph_and_isInH2_of_isInF2 [Fintype V] {G : SimpleGraph V}
    (h : IsInF2 G) : IsSingletonPartitionGraph G ∧ IsInH2 (singletonCoalitionGraph G) :=
  isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired h.isInF2Repaired

/-- Full characterization: a graph with minimum degree `2` and no universal vertex is an SP-graph
if and only if it belongs to $\mathcal{F}_{2,\mathrm{rep}}$. -/
theorem isSingletonPartitionGraph_iff_isInF2Repaired [Fintype V] {G : SimpleGraph V}
    (hmd : graphMinDegree G = 2) (hnu : ∀ u : V, ¬ G.IsUniversal u) :
    IsSingletonPartitionGraph G ↔ IsInF2Repaired G :=
  ⟨fun hsp ↦ isInF2Repaired_of_minDegree_two hsp hmd hnu,
    fun hF2 ↦ (isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired hF2).1⟩
end CoalitionGraphsF2
end Papers.arxiv_2304_07606
