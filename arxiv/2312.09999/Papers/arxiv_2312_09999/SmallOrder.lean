module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Floor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Small-Order Graphs Avoiding Cycles of Length Divisible by Four

This module establishes the small-order base cases $1 \le |V| \le 7$ for the extremal edge bound on
graphs without cycles of length $0 \pmod 4$. On at most $7$ vertices, every cycle has length in
$\{3, 4, 5, 6, 7\}$, so $(0 \pmod 4)$-cycle-freeness coincides with $4$-cycle-freeness. Using a
neighborhood partition $V = \{v\} \sqcup N(v) \sqcup W$ around a vertex $v$ of maximum degree, we
prove the sharp upper bound $e(G) \le \lfloor \frac{19}{12}(|V| - 1) \rfloor$ for all nonempty
finite simple graphs of order $|V| \le 7$ avoiding $(0 \pmod 4)$-cycles, and construct the
$7$-vertex, $9$-edge three-triangle windmill sharpness witness
`Papers.arxiv_2312_09999.threeTriangleWindmill`.

## Main declarations

* `Papers.arxiv_2312_09999.exists_isCycle_four_dvd_iff_length_eq_four_of_card_le_seven`: for
  $|V| \le 7$, $G$ contains a cycle of length divisible by $4$ if and only if $G$ contains a
  $4$-cycle.
* `Papers.arxiv_2312_09999.exists_isCycle_length_four_iff`: $G$ contains a $4$-cycle if and only
  if there exist four pairwise distinct vertices `u₁, u₂, v₁, v₂` with `u₁ ~ v₁ ~ u₂ ~ v₂ ~ u₁`.
* `Papers.arxiv_2312_09999.card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four`:
  in a $C_4$-free finite simple graph, any two distinct vertices share at most one common neighbor.
* `Papers.arxiv_2312_09999.card_edgeFinset_le_nat_of_card_le_seven`,
  `Papers.arxiv_2312_09999.card_edgeFinset_le_of_card_le_seven`: sharp `ℕ` and `ℤ`-floor edge
  bounds `G.edgeFinset.card ≤ 19 * (Fintype.card V - 1) / 12` and
  `(G.edgeFinset.card : ℤ) ≤ ⌊19 / 12 * (Fintype.card V - 1)⌋` for nonempty graphs with
  `Fintype.card V ≤ 7` and no cycle of length divisible by $4$.
* `Papers.arxiv_2312_09999.threeTriangleWindmill`,
  `Papers.arxiv_2312_09999.threeTriangleWindmill_def`,
  `Papers.arxiv_2312_09999.threeTriangleWindmill_adj`,
  `Papers.arxiv_2312_09999.instDecidableRelThreeTriangleWindmillAdj`,
  `Papers.arxiv_2312_09999.card_edgeFinset_threeTriangleWindmill`,
  `Papers.arxiv_2312_09999.connected_threeTriangleWindmill`,
  `Papers.arxiv_2312_09999.exists_isCycle_threeTriangleWindmill`,
  `Papers.arxiv_2312_09999.not_dvd_four_length_isCycle_threeTriangleWindmill`,
  `Papers.arxiv_2312_09999.sharp_card_edgeFinset_threeTriangleWindmill`: the $7$-vertex,
  $9$-edge three-triangle windmill sharpness witness attaining
  $\lfloor \frac{19}{12}(7 - 1) \rfloor = 9$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3 (proof of `\label{ThMain}`, lines 340–342):
  `exists_isCycle_four_dvd_iff_length_eq_four_of_card_le_seven`, `exists_isCycle_length_four_iff`,
  `card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four`,
  `card_edgeFinset_le_nat_of_card_le_seven`, and `card_edgeFinset_le_of_card_le_seven`.
* `arXiv:2312.09999v1` (`main.tex`), Section 4 (`\label{extremal}`, lines 635–644, case
  $n = 7$): `threeTriangleWindmill` and `sharp_card_edgeFinset_threeTriangleWindmill`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Equivalence of $(0 \bmod 4)$-Cycles and $4$-Cycles for $|V| \le 7$ -/

private lemma isCycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlt : c.tail.length < Fintype.card V := hc.isPath_tail.length_lt
  have hlen : c.tail.length + 1 = c.length := c.length_tail_add_one hc.not_nil
  omega

/-- In a finite simple graph with at most $7$ vertices, a cycle of length divisible by $4$ exists
if and only if a cycle of length $4$ exists. -/
theorem exists_isCycle_four_dvd_iff_length_eq_four_of_card_le_seven
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hcard : Fintype.card V ≤ 7) :
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ∣ c.length) ↔
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, c, hc, hdvd⟩
    have h3 : 3 ≤ c.length := hc.three_le_length
    have h7 : c.length ≤ 7 := (isCycle_length_le_card hc).trans hcard
    exact ⟨v, c, hc, by omega⟩
  · rintro ⟨v, c, hc, hlen⟩
    exact ⟨v, c, hc, hlen ▸ dvd_rfl⟩

/-- A simple graph contains a cycle of length $4$ if and only if there exist four pairwise distinct
vertices `u₁, u₂, v₁, v₂` forming a closed adjacency cycle `u₁ ~ v₁ ~ u₂ ~ v₂ ~ u₁`. -/
theorem exists_isCycle_length_four_iff {V : Type*} (G : SimpleGraph V) :
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4) ↔
      ∃ u₁ u₂ v₁ v₂ : V, [u₁, u₂, v₁, v₂].Nodup ∧
        G.Adj u₁ v₁ ∧ G.Adj v₁ u₂ ∧ G.Adj u₂ v₂ ∧ G.Adj v₂ u₁ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, c, hc, hlen⟩
    rcases c with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨_, _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rename_i v₁ u₂ v₂
      have hnod : [v₁, u₂, v₂, u₁].Nodup := by simpa using hc.support_nodup
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnod
      rcases hnod with ⟨⟨hv₁u₂, hv₁v₂, hv₁u₁⟩, ⟨hu₂v₂, hu₂u₁⟩, hv₂u₁⟩
      refine ⟨u₁, u₂, v₁, v₂, ?_, h₁, h₂, h₃, h₄⟩
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨hu₂u₁.symm, hv₁u₁.symm, hv₂u₁.symm⟩, ⟨hv₁u₂.symm, hu₂v₂⟩, hv₁v₂⟩
    · simp at hlen
  · rintro ⟨u₁, u₂, v₁, v₂, hnod, h₁, h₂, h₃, h₄⟩
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnod
    rcases hnod with ⟨⟨hu₁u₂, hu₁v₁, hu₁v₂⟩, ⟨hu₂v₁, hu₂v₂⟩, hv₁v₂⟩
    refine ⟨u₁, .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil))), ?_, rfl⟩
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.mem_nil_iff, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨hu₂v₁.symm, hv₁v₂, hu₁v₁.symm⟩, ⟨hu₂v₂, hu₁u₂.symm⟩, hu₁v₂.symm⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_nil_iff, or_false,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h'⟩))
      · exact hu₁v₁ h
      · exact hu₁u₂ h
      · exact hu₁u₂ h
      · exact hu₁v₂ h
      · exact hu₁v₂ h
      · exact hv₁v₂ h'

private lemma exists_isCycle_length_four_of_adj {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj v₁ u₂) (h₃ : G.Adj u₂ v₂) (h₄ : G.Adj v₂ u₁) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine (exists_isCycle_length_four_iff G).mpr ⟨u₁, u₂, v₁, v₂, ?_, h₁, h₂, h₃, h₄⟩
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
  exact ⟨⟨hu, h₁.ne, h₄.ne.symm⟩, ⟨h₂.ne.symm, h₃.ne⟩, hv⟩

/-- If `G` contains no cycle of length $4$, any two distinct vertices share at most one common
neighbor. -/
theorem card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4) {x y : V} (hxy : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
  by_contra! hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
  obtain ⟨v, c, hc, hlen⟩ :=
    exists_isCycle_length_four_of_adj hxy hab ha.1 ha.2.symm hb.2 hb.1.symm
  exact hC4 v c hc hlen

/-! ### 2. Neighborhood Partition and Sharp Edge Bound for $1 \le |V| \le 7$ -/

private lemma exists_sum_card_inter_neighborFinset_eq_two_mul
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∃ m : ℕ, ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2 * m := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [← H.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_coe_sort S (fun u ↦ (G.neighborFinset u ∩ S).card)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← H.card_neighborFinset_eq_degree x]
  refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_inter.mp ha).2⟩) ?_ ?_ ?_
  · intro a ha
    have haG : G.Adj x.1 a := (G.mem_neighborFinset x.1 a).mp (Finset.mem_inter.mp ha).1
    exact (H.mem_neighborFinset x ⟨a, (Finset.mem_inter.mp ha).2⟩).mpr haG
  · intro a₁ _ a₂ _ h
    exact congrArg Subtype.val h
  · rintro ⟨b, hbS⟩ hb
    have hbG : G.Adj x.1 b := (H.mem_neighborFinset x ⟨b, hbS⟩).mp hb
    exact ⟨b, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 b).mpr hbG, hbS⟩, rfl⟩

private lemma sum_card_inter_neighborFinset_comm
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hrew : ∀ (X : Finset V) (x : V),
      (G.neighborFinset x ∩ X).card = ∑ y ∈ X, if G.Adj x y then 1 else 0 := by
    intro X x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [hrew B, hrew A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [adj_comm]

private lemma degree_partition_around_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (eN eW : ℕ)
    (heN : ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card = 2 * eN)
    (heW : ∑ w ∈ Finset.univ \ insert v (G.neighborFinset v),
      (G.neighborFinset w ∩ (Finset.univ \ insert v (G.neighborFinset v))).card = 2 * eW) :
    G.edgeFinset.card =
      G.degree v + eN +
        (∑ w ∈ Finset.univ \ insert v (G.neighborFinset v),
          (G.neighborFinset w ∩ G.neighborFinset v).card) + eW := by
  set N := G.neighborFinset v
  set W := Finset.univ \ insert v N
  have hvN : v ∉ N := G.notMem_neighborFinset_self v
  have hvW : v ∉ W := by simp [W]
  have hNW : Disjoint N W :=
    Finset.disjoint_left.mpr fun x hxN hxW ↦ by simp [W, hxN] at hxW
  have huniv : (Finset.univ : Finset V) = insert v (N ∪ W) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, W, true_and,
      true_iff]
    tauto
  have htri : ∀ z : V, z = v ∨ z ∈ N ∨ z ∈ W := fun z ↦
    if hzv : z = v then Or.inl hzv
    else if hzN : z ∈ N then Or.inr (Or.inl hzN)
    else Or.inr (Or.inr (by simp [W, hzv, hzN]))
  have hdegN : ∀ u ∈ N,
      G.degree u = 1 + (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ W).card := by
    intro u hu
    have hvu : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).mpr (((G.mem_neighborFinset v u).mp hu).symm)
    have hpart : G.neighborFinset u =
        insert v ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ W)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      rcases htri z with rfl | hzN | hzW
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hvu⟩
      · exact ⟨fun hz ↦ Or.inr (Or.inl ⟨hz, hzN⟩),
          fun h ↦ h.elim (fun hzv ↦ hzv ▸ hvu) (fun h' ↦ h'.elim And.left And.left)⟩
      · exact ⟨fun hz ↦ Or.inr (Or.inr ⟨hz, hzW⟩),
          fun h ↦ h.elim (fun hzv ↦ hzv ▸ hvu) (fun h' ↦ h'.elim And.left And.left)⟩
    have hvnot : v ∉ (G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ W) := by
      simp [hvN, hvW]
    have hdisj : Disjoint (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ W) :=
      hNW.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [← G.card_neighborFinset_eq_degree u, hpart]
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_union_of_disjoint hdisj]
    omega
  have hdegW : ∀ w ∈ W,
      G.degree w = (G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ W).card := by
    intro w hw
    have hvw : v ∉ G.neighborFinset w := by
      have hwN : w ∉ N := fun h ↦ Finset.disjoint_left.mp hNW h hw
      simpa [mem_neighborFinset, adj_comm, N] using hwN
    have hpart : G.neighborFinset w = (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ W) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      rcases htri z with rfl | hzN | hzW
      · exact ⟨fun hz ↦ (hvw hz).elim, fun h ↦ h.elim And.left And.left⟩
      · exact ⟨fun hz ↦ Or.inl ⟨hz, hzN⟩, fun h ↦ h.elim And.left And.left⟩
      · exact ⟨fun hz ↦ Or.inr ⟨hz, hzW⟩, fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w ∩ W) :=
      hNW.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [← G.card_neighborFinset_eq_degree w, hpart]
    rw [Finset.card_union_of_disjoint hdisj]
  have hsum : 2 * G.edgeFinset.card =
      G.degree v + (∑ u ∈ N, G.degree u) + (∑ w ∈ W, G.degree w) := by
    rw [← G.sum_degrees_eq_twice_card_edges, huniv,
      Finset.sum_insert (by simp [hvN, hvW]), Finset.sum_union hNW, add_assoc]
  have hsumN : ∑ u ∈ N, G.degree u =
      G.degree v + 2 * eN + ∑ w ∈ W, (G.neighborFinset w ∩ N).card := by
    calc
      ∑ u ∈ N, G.degree u
          = ∑ u ∈ N, (1 + (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ W).card) :=
        Finset.sum_congr rfl hdegN
      _ = (∑ _u ∈ N, 1) + (∑ u ∈ N, (G.neighborFinset u ∩ N).card) +
            (∑ u ∈ N, (G.neighborFinset u ∩ W).card) := by
        simp only [Finset.sum_add_distrib]
      _ = G.degree v + 2 * eN + ∑ w ∈ W, (G.neighborFinset w ∩ N).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_neighborFinset_eq_degree v, heN,
          sum_card_inter_neighborFinset_comm G N W]
  have hsumW : ∑ w ∈ W, G.degree w =
      (∑ w ∈ W, (G.neighborFinset w ∩ N).card) + 2 * eW := by
    calc
      ∑ w ∈ W, G.degree w
          = ∑ w ∈ W, ((G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ W).card) :=
        Finset.sum_congr rfl hdegW
      _ = (∑ w ∈ W, (G.neighborFinset w ∩ N).card) +
            (∑ w ∈ W, (G.neighborFinset w ∩ W).card) := Finset.sum_add_distrib
      _ = (∑ w ∈ W, (G.neighborFinset w ∩ N).card) + 2 * eW := by rw [heW]
  omega

private lemma not_ten_le_edges_of_card_seven_deg_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length ≠ 4)
    (v : V) (hd : G.degree v = 3) (hWcard : (Finset.univ \ insert v (G.neighborFinset v)).card = 3)
    (heN : ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card = 2)
    (heNW : ∑ w ∈ Finset.univ \ insert v (G.neighborFinset v),
      (G.neighborFinset w ∩ G.neighborFinset v).card = 3)
    (heW : ∑ w ∈ Finset.univ \ insert v (G.neighborFinset v),
      (G.neighborFinset w ∩ (Finset.univ \ insert v (G.neighborFinset v))).card = 6) :
    False := by
  classical
  set N := G.neighborFinset v
  set W := Finset.univ \ insert v N
  have hNcard : N.card = 3 := by
    dsimp only [N]
    rw [G.card_neighborFinset_eq_degree v, hd]
  have hNW : Disjoint N W :=
    Finset.disjoint_left.mpr fun x hxN hxW ↦ by simp [W, hxN] at hxW
  have hWN_le : ∀ w ∈ W, (G.neighborFinset w ∩ N).card ≤ 1 := by
    intro w hw
    have hwv : w ≠ v := by
      intro rfl
      simp [W] at hw
    exact card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four G hC4 hwv
  have hWW_le : ∀ w ∈ W, (G.neighborFinset w ∩ W).card ≤ 2 := by
    intro w hw
    have hsub : G.neighborFinset w ∩ W ⊆ W.erase w := by
      intro z hz
      simp only [Finset.mem_inter, mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨hz.1.ne.symm, hz.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw, hWcard] at hle
    exact hle
  have hWclique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hnot
    have hsub : G.neighborFinset x ∩ W ⊆ (W.erase x).erase y := by
      intro z hz
      simp only [Finset.mem_inter, mem_neighborFinset] at hz
      have hzx : z ≠ x := hz.1.ne.symm
      have hzy : z ≠ y := fun h ↦ hnot (h ▸ hz.1)
      exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz.2⟩⟩
    have hxle : (G.neighborFinset x ∩ W).card ≤ 1 := by
      have hle := Finset.card_le_card hsub
      have hy_mem : y ∈ W.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx, hWcard] at hle
      exact hle
    have hrest : ∑ w ∈ W.erase x, (G.neighborFinset w ∩ W).card ≤ 4 := by
      calc
        ∑ w ∈ W.erase x, (G.neighborFinset w ∩ W).card
            ≤ ∑ _w ∈ W.erase x, 2 :=
          Finset.sum_le_sum fun w hw ↦ hWW_le w (Finset.mem_of_mem_erase hw)
        _ = (W.erase x).card * 2 := by simp
        _ = 4 := by rw [Finset.card_erase_of_mem hx, hWcard]
    have htot := (Finset.add_sum_erase W (fun w ↦ (G.neighborFinset w ∩ W).card) hx).symm
    omega
  have hWN_eq : ∀ w ∈ W, (G.neighborFinset w ∩ N).card = 1 := by
    intro w hw
    have hle1 : (G.neighborFinset w ∩ N).card ≤ 1 := hWN_le w hw
    have hrest : ∑ z ∈ W.erase w, (G.neighborFinset z ∩ N).card ≤ 2 := by
      calc
        ∑ z ∈ W.erase w, (G.neighborFinset z ∩ N).card
            ≤ ∑ _z ∈ W.erase w, 1 :=
          Finset.sum_le_sum fun z hz ↦ hWN_le z (Finset.mem_of_mem_erase hz)
        _ = (W.erase w).card := by simp
        _ = 2 := by rw [Finset.card_erase_of_mem hw, hWcard]
    have htot := (Finset.add_sum_erase W (fun z ↦ (G.neighborFinset z ∩ N).card) hw).symm
    omega
  have hex_f : ∀ w ∈ W, ∃ u, G.neighborFinset w ∩ N = {u} := fun w hw ↦
    Finset.card_eq_one.mp (hWN_eq w hw)
  let f : V → V := fun w ↦ if h : w ∈ W then (hex_f w h).choose else v
  have hf_spec : ∀ w (hw : w ∈ W), f w ∈ N ∧ G.Adj w (f w) := by
    intro w hw
    have hchoose : G.neighborFinset w ∩ N = {f w} := by
      simpa [f, hw] using (hex_f w hw).choose_spec
    have hmem : f w ∈ G.neighborFinset w ∩ N := by rw [hchoose]; simp
    exact ⟨(Finset.mem_inter.mp hmem).2,
      (G.mem_neighborFinset w (f w)).mp (Finset.mem_inter.mp hmem).1⟩
  by_cases hinj : Set.InjOn f W
  · have hmaps : Set.MapsTo f W N := fun w hw ↦ (hf_spec w hw).1
    have hsurj : Set.SurjOn f W N :=
      Finset.surjOn_of_injOn_of_card_le f hmaps hinj (by rw [hNcard, hWcard])
    have hex_edgeN : ∃ a ∈ N, 0 < (G.neighborFinset a ∩ N).card := by
      by_contra! hall0
      have hzero : ∑ u ∈ N, (G.neighborFinset u ∩ N).card = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Nat.le_zero.mp (hall0 u hu)
      omega
    obtain ⟨a, haN, hapos⟩ := hex_edgeN
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hapos
    have hbN : b ∈ N := (Finset.mem_inter.mp hb_mem).2
    have hab_adj : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp hb_mem).1
    obtain ⟨wa, hwaW, hfwa⟩ := hsurj haN
    obtain ⟨wb, hwbW, hfwb⟩ := hsurj hbN
    have hwab_ne : wb ≠ wa := fun h ↦ hab_adj.ne (by rw [← hfwa, ← hfwb, h])
    have hawb_ne : a ≠ wb := fun h ↦ Finset.disjoint_left.mp hNW haN (h ▸ hwbW)
    have hbwa_ne : b ≠ wa := fun h ↦ Finset.disjoint_left.mp hNW hbN (h ▸ hwaW)
    have hadj_b_wb : G.Adj b wb := by
      have h := (hf_spec wb hwbW).2.symm
      rwa [hfwb] at h
    have hadj_wa_a : G.Adj wa a := by
      have h := (hf_spec wa hwaW).2
      rwa [hfwa] at h
    obtain ⟨u₀, c₀, hc₀, hlen₀⟩ :=
      exists_isCycle_length_four_of_adj hawb_ne hbwa_ne
        hab_adj hadj_b_wb (hWclique wb hwbW wa hwaW hwab_ne) hadj_wa_a
    exact hC4 u₀ c₀ hc₀ hlen₀
  · simp only [Set.InjOn, Finset.mem_coe, not_forall, ← ne_eq] at hinj
    obtain ⟨w₁, hw₁, w₂, hw₂, hfeq, hw₁₂⟩ := hinj
    have hcard_rem : ((W.erase w₁).erase w₂).card = 1 := by
      have hw₂_mem : w₂ ∈ W.erase w₁ := Finset.mem_erase.mpr ⟨hw₁₂.symm, hw₂⟩
      rw [Finset.card_erase_of_mem hw₂_mem, Finset.card_erase_of_mem hw₁, hWcard]
    obtain ⟨w₃, hw₃_mem⟩ := Finset.card_eq_one.mp hcard_rem
    have hw₃_in : w₃ ∈ (W.erase w₁).erase w₂ := by rw [hw₃_mem]; simp
    have hw₃₂ : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃_in).1
    have hw₃₁ : w₃ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃_in).2).1
    have hw₃W : w₃ ∈ W := Finset.mem_of_mem_erase (Finset.mem_erase.mp hw₃_in).2
    have hfw₁_ne : f w₁ ≠ w₃ := fun h ↦
      Finset.disjoint_left.mp hNW (hf_spec w₁ hw₁).1 (h ▸ hw₃W)
    have hadj_w₂_fw₁ : G.Adj w₂ (f w₁) := by
      rw [hfeq]
      exact (hf_spec w₂ hw₂).2
    obtain ⟨u₀, c₀, hc₀, hlen₀⟩ :=
      exists_isCycle_length_four_of_adj hfw₁_ne hw₁₂
        (hf_spec w₁ hw₁).2.symm (hWclique w₁ hw₁ w₃ hw₃W hw₃₁.symm)
        (hWclique w₃ hw₃W w₂ hw₂ hw₃₂) hadj_w₂_fw₁
    exact hC4 u₀ c₀ hc₀ hlen₀

/-- Any nonempty simple graph on at most $7$ vertices containing no cycle of length divisible by
$4$ has at most `19 * (Fintype.card V - 1) / 12` edges. -/
theorem card_edgeFinset_le_nat_of_card_le_seven
    {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 7)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ¬ 4 ∣ c.length) :
    G.edgeFinset.card ≤ 19 * (Fintype.card V - 1) / 12 := by
  classical
  have hC4 : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length ≠ 4 :=
    fun u c hc hlen ↦ hcyc u c hc (hlen ▸ dvd_rfl)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  set n := Fintype.card V
  set d := G.degree v
  set N := G.neighborFinset v
  set W := Finset.univ \ insert v N
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hvN : v ∉ N := G.notMem_neighborFinset_self v
  have hvW : v ∉ W := by simp [W]
  have hNW : Disjoint N W :=
    Finset.disjoint_left.mpr fun x hxN hxW ↦ by simp [W, hxN] at hxW
  have huniv : (Finset.univ : Finset V) = insert v (N ∪ W) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, W, true_and,
      true_iff]
    tauto
  have hn_eq : n = 1 + d + W.card := by
    have hcu : (Finset.univ : Finset V).card = n := Finset.card_univ
    rw [← hcu, huniv, Finset.card_insert_of_notMem (by simp [hvN, hvW]),
      Finset.card_union_of_disjoint hNW, G.card_neighborFinset_eq_degree v]
    omega
  have hmax_bound : 2 * G.edgeFinset.card ≤ n * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ x : V, G.degree x ≤ ∑ _x : V, d :=
        Finset.sum_le_sum fun x _ ↦ hv ▸ G.degree_le_maxDegree x
      _ = n * d := by simp [n]
  obtain ⟨eN, heN⟩ := exists_sum_card_inter_neighborFinset_eq_two_mul G N
  obtain ⟨eW, heW⟩ := exists_sum_card_inter_neighborFinset_eq_two_mul G W
  set eNW := ∑ w ∈ W, (G.neighborFinset w ∩ N).card
  have hedge_eq : G.edgeFinset.card = d + eN + eNW + eW :=
    degree_partition_around_vertex G v eN eW heN heW
  have heN_le : 2 * eN ≤ d := by
    rw [← heN]
    calc
      ∑ u ∈ N, (G.neighborFinset u ∩ N).card ≤ ∑ _u ∈ N, 1 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
        exact card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four G hC4 huv
      _ = d := by simp [N, d, G.card_neighborFinset_eq_degree]
  have heNW_le : eNW ≤ W.card := by
    calc
      eNW ≤ ∑ _w ∈ W, 1 := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hwv : w ≠ v := by
          intro rfl
          exact hvW hw
        exact card_inter_neighborFinset_le_one_of_not_exists_isCycle_length_four G hC4 hwv
      _ = W.card := by simp
  have heW_le : 2 * eW ≤ W.card * (W.card - 1) := by
    rw [← heW]
    calc
      ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤ ∑ _w ∈ W, (W.card - 1) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hsub : G.neighborFinset w ∩ W ⊆ W.erase w := by
          intro z hz
          simp only [Finset.mem_inter, mem_neighborFinset] at hz
          exact Finset.mem_erase.mpr ⟨hz.1.ne.symm, hz.2⟩
        simpa [Finset.card_erase_of_mem hw] using Finset.card_le_card hsub
      _ = W.card * (W.card - 1) := by simp
  by_cases h73 : n = 7 ∧ d = 3
  · rcases h73 with ⟨hn7, hd3⟩
    have hW3 : W.card = 3 := by omega
    by_contra! hgt
    have he10 : 10 ≤ G.edgeFinset.card := by
      rw [hn7] at hgt
      omega
    have heW_le6 : 2 * eW ≤ 6 := by rw [hW3] at heW_le; exact heW_le
    have heN_eq : 2 * eN = 2 := by omega
    have heNW_eq : eNW = 3 := by omega
    have heW_eq : 2 * eW = 6 := by omega
    exact not_ten_le_edges_of_card_seven_deg_three G hC4 v hd3 hW3
      (heN.trans heN_eq) heNW_eq (heW.trans heW_eq)
  · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with
      hd | hd | hd | hd | hd | hd | hd <;>
    rcases (by omega : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 ∨ W.card = 3 ∨ W.card = 4 ∨
        W.card = 5 ∨ W.card = 6) with
      hk | hk | hk | hk | hk | hk | hk <;>
    · rw [hd] at hmax_bound hn_eq heN_le hedge_eq h73
      rw [hk] at hn_eq heNW_le heW_le
      omega

/-- Any nonempty simple graph on at most $7$ vertices containing no cycle of length divisible by
$4$ has at most `⌊19 / 12 * (Fintype.card V - 1)⌋` edges. -/
theorem card_edgeFinset_le_of_card_le_seven
    {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 7)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ¬ 4 ∣ c.length) :
    (G.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1)⌋ := by
  have hnat := card_edgeFinset_le_nat_of_card_le_seven G hcard hcyc
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hq : (19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1) =
      (((19 * (Fintype.card V - 1) : ℕ) : ℤ) : ℚ) / (12 : ℕ) := by
    have hsub : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 :=
      Nat.cast_sub hn_pos
    rw [← hsub]
    push_cast
    ring
  rw [hq, Rat.floor_intCast_div_natCast]
  exact_mod_cast hnat

/-! ### 3. Sharpness Witness on `Fin 7` (`threeTriangleWindmill`) -/

private def threeTriangleWindmillEdges : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4), s(0, 5), s(0, 6), s(5, 6)}

/-- The $7$-vertex, $9$-edge windmill graph formed by three triangles sharing vertex `0`, attaining
the extremal edge bound $\lfloor \frac{19}{12}(7 - 1) \rfloor = 9$ with no cycle of length
divisible by $4$. -/
def threeTriangleWindmill : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4),
      s(0, 5), s(0, 6), s(5, 6)} : Set (Sym2 (Fin 7)))

lemma threeTriangleWindmill_def :
    threeTriangleWindmill =
      SimpleGraph.fromEdgeSet
        ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4),
          s(0, 5), s(0, 6), s(5, 6)} : Set (Sym2 (Fin 7))) :=
  rfl

private lemma not_diag_mem_threeTriangleWindmillEdges (u : Fin 7) :
    s(u, u) ∉ threeTriangleWindmillEdges := by
  fin_cases u <;> decide

@[simp, grind =]
lemma threeTriangleWindmill_adj (u v : Fin 7) :
    threeTriangleWindmill.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4),
        s(0, 5), s(0, 6), s(5, 6)} : Finset (Sym2 (Fin 7))) := by
  have heq : (threeTriangleWindmillEdges : Set (Sym2 (Fin 7))) =
      {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4),
       s(0, 5), s(0, 6), s(5, 6)} := by
    simp [threeTriangleWindmillEdges]
  rw [threeTriangleWindmill_def, ← heq, fromEdgeSet_adj, Finset.mem_coe]
  change (s(u, v) ∈ threeTriangleWindmillEdges ∧ u ≠ v) ↔ s(u, v) ∈ threeTriangleWindmillEdges
  rw [and_iff_left_of_imp]
  intro h hne
  subst hne
  exact not_diag_mem_threeTriangleWindmillEdges u h

/-- Decidability of adjacency in `threeTriangleWindmill`. -/
instance instDecidableRelThreeTriangleWindmillAdj :
    DecidableRel threeTriangleWindmill.Adj := fun u v ↦
  decidable_of_iff' _ (threeTriangleWindmill_adj u v)

private lemma exists_adj_and_not_adj_threeTriangleWindmill :
    (∃ u v : Fin 7, u ≠ v ∧ threeTriangleWindmill.Adj u v) ∧
      (∃ u v : Fin 7, u ≠ v ∧ ¬ threeTriangleWindmill.Adj u v) :=
  ⟨⟨0, 1, by decide, by decide⟩, ⟨1, 3, by decide, by decide⟩⟩

/-- The graph `threeTriangleWindmill` has exactly $9$ edges. -/
theorem card_edgeFinset_threeTriangleWindmill :
    threeTriangleWindmill.edgeFinset.card = 9 := by
  have heq : threeTriangleWindmill.edgeFinset = threeTriangleWindmillEdges := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp [threeTriangleWindmillEdges]
  rw [heq]
  decide

/-- The graph `threeTriangleWindmill` is connected. -/
theorem connected_threeTriangleWindmill : threeTriangleWindmill.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 7, threeTriangleWindmill.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w
  fin_cases w <;> first | exact Reachable.rfl | exact Adj.reachable (by decide)

/-- The graph `threeTriangleWindmill` contains a cycle (witnessing non-vacuity of cycle-length
restrictions). -/
theorem exists_isCycle_threeTriangleWindmill :
    ∃ (v : Fin 7) (c : threeTriangleWindmill.Walk v v), c.IsCycle := by
  refine ⟨0,
    .cons (by decide : threeTriangleWindmill.Adj 0 1)
      (.cons (by decide : threeTriangleWindmill.Adj 1 2)
        (.cons (by decide : threeTriangleWindmill.Adj 2 0) .nil)), ?_⟩
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  decide

private lemma windmill_nonzero_neighbors_eq (a b c : Fin 7)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : threeTriangleWindmill.Adj a b) (hac : threeTriangleWindmill.Adj a c) :
    b = c := by
  revert ha b c hb hc hab hac
  fin_cases a <;> decide

private lemma windmill_step_from_nonzero_pair (a b c : Fin 7)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : threeTriangleWindmill.Adj a b) (hbc : threeTriangleWindmill.Adj b c) :
    c = 0 ∨ c = a := by
  revert ha b c hb hab hbc
  fin_cases a <;> decide

private lemma zero_mem_support_of_isCycle_threeTriangleWindmill
    {v : Fin 7} {c : threeTriangleWindmill.Walk v v} (hc : c.IsCycle) :
    (0 : Fin 7) ∈ c.support := by
  by_contra h0
  have h3 := hc.three_le_length
  rcases c with _ | ⟨h₁, _ | ⟨h₂, p⟩⟩
  · simp at h3
  · simp at h3
  · rename_i w₁ w₂
    simp only [Walk.support_cons, List.mem_cons, not_or] at h0
    have hv0 : v ≠ 0 := Ne.symm h0.1
    have hw₁0 : w₁ ≠ 0 := Ne.symm h0.2.1
    have hw₂0 : w₂ ≠ 0 := fun h ↦ h0.2.2 (h ▸ p.start_mem_support)
    have hveq : v = w₂ :=
      windmill_nonzero_neighbors_eq w₁ v w₂ hw₁0 hv0 hw₂0 h₁.symm h₂
    have hnod : (s(v, w₁) :: s(w₁, w₂) :: p.edges).Nodup := hc.edges_nodup
    have hmem : s(v, w₁) ∈ s(w₁, w₂) :: p.edges :=
      List.mem_cons.mpr (Or.inl (by rw [hveq, Sym2.eq_swap]))
    exact (List.nodup_cons.mp hnod).1 hmem

private lemma length_eq_three_of_isCycle_zero
    {c₀ : threeTriangleWindmill.Walk 0 0} (hc₀ : c₀.IsCycle) :
    c₀.length = 3 := by
  have h3 := hc₀.three_le_length
  rcases c₀ with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, p⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · rename_i w₁ w₂ w₃
    have hw₁0 : w₁ ≠ 0 := h₁.ne.symm
    have hw₂0 : w₂ ≠ 0 := by
      intro rfl
      have hnod : (s(0, w₁) :: s(w₁, 0) :: s(0, w₃) :: p.edges).Nodup := hc₀.edges_nodup
      rw [Sym2.eq_swap] at hnod
      exact (List.nodup_cons.mp hnod).1 List.mem_cons_self
    have hnod_supp : (w₁ :: w₂ :: w₃ :: p.support.tail).Nodup := by
      simpa using hc₀.support_nodup
    have hw₃_cases := windmill_step_from_nonzero_pair w₁ w₂ w₃ hw₁0 hw₂0 h₂ h₃
    rcases hw₃_cases with rfl | hw₃₁
    · rcases p with _ | ⟨h₄, q⟩
      · rfl
      · have h0_in_tail : (0 : Fin 7) ∈ (Walk.cons h₄ q).support.tail := by simp
        have hnod0 : ((0 : Fin 7) :: (Walk.cons h₄ q).support.tail).Nodup :=
          (List.nodup_cons.mp (List.nodup_cons.mp hnod_supp).2).2
        exact ((List.nodup_cons.mp hnod0).1 h0_in_tail).elim
    · have hw₁_in : w₁ ∈ w₂ :: w₃ :: p.support.tail :=
        List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl hw₃₁.symm))
      exact ((List.nodup_cons.mp hnod_supp).1 hw₁_in).elim

/-- Every cycle in `threeTriangleWindmill` has length not divisible by $4$. -/
theorem not_dvd_four_length_isCycle_threeTriangleWindmill
    (v : Fin 7) (c : threeTriangleWindmill.Walk v v) (hc : c.IsCycle) :
    ¬ 4 ∣ c.length := by
  have h0 : (0 : Fin 7) ∈ c.support := zero_mem_support_of_isCycle_threeTriangleWindmill hc
  have hlen3 : c.length = 3 := by
    rw [← c.length_rotate 0 h0]
    exact length_eq_three_of_isCycle_zero (hc.rotate h0)
  omega

/-- On `Fin 7`, `threeTriangleWindmill` is connected, avoids cycles of length divisible by $4$, and
attains the upper bound $\lfloor \frac{19}{12}(7 - 1) \rfloor = 9$ with equality. -/
theorem sharp_card_edgeFinset_threeTriangleWindmill :
    threeTriangleWindmill.Connected ∧
      (∀ (v : Fin 7) (c : threeTriangleWindmill.Walk v v), c.IsCycle → ¬ 4 ∣ c.length) ∧
      threeTriangleWindmill.edgeFinset.card = 19 * (Fintype.card (Fin 7) - 1) / 12 ∧
      (threeTriangleWindmill.edgeFinset.card : ℤ) =
        ⌊(19 : ℚ) / 12 * ((Fintype.card (Fin 7) : ℚ) - 1)⌋ := by
  refine ⟨connected_threeTriangleWindmill, not_dvd_four_length_isCycle_threeTriangleWindmill,
    ?_, ?_⟩
  · rw [card_edgeFinset_threeTriangleWindmill, Fintype.card_fin]
  · have hfl : ⌊(19 : ℚ) / 12 * (((7 : ℕ) : ℚ) - 1)⌋ = 9 := by
      have hq : (19 : ℚ) / 12 * (((7 : ℕ) : ℚ) - 1) = ((19 : ℤ) : ℚ) / (2 : ℕ) := by norm_num
      rw [hq, Rat.floor_intCast_div_natCast]
      decide
    rw [card_edgeFinset_threeTriangleWindmill, Fintype.card_fin, hfl]
    rfl

end Papers.arxiv_2312_09999
