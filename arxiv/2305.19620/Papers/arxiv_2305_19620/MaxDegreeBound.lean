module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Mostafa
   Tavakoli, "Graphs whose mixed metric dimension is equal to their order", arXiv:2305.19620,
   https://arxiv.org/abs/2305.19620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2305_19620.Defs

/-!
# Maximum Degree Bound, Uniqueness of $G_6$, and Chemical Graphs (`arXiv:2305.19620`, §2)

This module formalizes the maximum-degree lower bound for connected max-mdim graphs of order at
least $7$, the uniqueness of the $6$-vertex degree-$4$ graph $G_6$, the chemical-graph upper bound
on mixed metric dimension, and a disconnected sharpness benchmark from Section 2 of Ali Ghalavand,
Sandi Klavžar, and Mostafa Tavakoli, *Graphs whose mixed metric dimension is equal to their order*
(`arXiv:2305.19620`) under standard Lean axioms:

1. **Maximum-degree lower bound**: every connected finite max-mdim graph `G`
   with `7 ≤ Fintype.card V` satisfies `5 ≤ G.maxDegree` (`five_le_maxDegree_of_isMaxMdim` and
   `five_le_maxDegree_of_mixedMetricDim_eq_card`).
2. **Uniqueness of $G_6$**: every connected max-mdim graph `G` of order `6` and maximum degree `4`
   is isomorphic to `graphG6` (`nonempty_iso_graphG6_of_card_six_maxDegree_four`).
3. **Chemical graphs**: every connected chemical graph (`G.maxDegree ≤ 4`) of order at least `7`
   satisfies `G.mixedMetricDim ≤ Fintype.card V - 1`
   (`mixedMetricDim_le_card_sub_one_of_isChemicalGraph`).
4. **Disconnectedness sharpness witness**: the $7$-vertex disjoint union
   `completeGraph (Fin 4) ⊕g completeGraph (Fin 3)` is a disconnected max-mdim graph of maximum
   degree `3 < 5`, demonstrating that connectivity is essential in `five_le_maxDegree_of_isMaxMdim`.

## Main declarations

* `Papers.arxiv_2305_19620.five_le_maxDegree_of_isMaxMdim`
* `Papers.arxiv_2305_19620.five_le_maxDegree_of_mixedMetricDim_eq_card`
* `Papers.arxiv_2305_19620.nonempty_iso_graphG6_of_card_six_maxDegree_four`
* `Papers.arxiv_2305_19620.mixedMetricDim_le_card_sub_one_of_isChemicalGraph`
* `Papers.arxiv_2305_19620.disconnectedWitnessGraph`,
  `Papers.arxiv_2305_19620.card_disconnectedWitnessGraph_verts`,
  `Papers.arxiv_2305_19620.not_connected_disconnectedWitnessGraph`,
  `Papers.arxiv_2305_19620.isMaxMdim_disconnectedWitnessGraph`,
  `Papers.arxiv_2305_19620.maxDegree_disconnectedWitnessGraph`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`):
  * Lines 151–200, `\label{thm:Delta}`: `five_le_maxDegree_of_isMaxMdim`,
    `five_le_maxDegree_of_mixedMetricDim_eq_card`.
  * Line 202 (prose remark following `\label{thm:Delta}`):
    `nonempty_iso_graphG6_of_card_six_maxDegree_four`.
  * Lines 206–208 (unlabeled corollary on chemical graphs):
    `mixedMetricDim_le_card_sub_one_of_isChemicalGraph`.
  * Standing connectivity assumption on line 99 and line 152:
    `disconnectedWitnessGraph`, `isMaxMdim_disconnectedWitnessGraph`,
    `maxDegree_disconnectedWitnessGraph`.

## Formalization Notes

None in this module (connectivity is explicitly stated in Theorem 2.1 on line 152 and as a
standing convention on line 99, and is made explicit via `(hconn : G.Connected)`).
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Finite Connectivity and Maximal-Neighbor Neighborhood Helpers -/

section Helpers

private lemma exists_adj_outside_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) (hne : S.Nonempty)
    (hlt : S.card < Fintype.card V) :
    ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  by_contra hno
  push Not at hno
  have hclosed : ∀ {u w : V}, u ∈ S → G.Adj u w → w ∈ S :=
    fun {u w} hu hadj ↦ by_contra fun hw ↦ hno u hu w hw hadj
  have hwalk : ∀ {u w : V}, G.Walk u w → u ∈ S → w ∈ S := by
    intro u w p hu
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hclosed hu hadj)
  obtain ⟨u₀, hu₀⟩ := hne
  have huniv : (Finset.univ : Finset V) ⊆ S := by
    intro v _
    obtain ⟨p⟩ := hconn u₀ v
    exact hwalk p hu₀
  have hle : Fintype.card V ≤ S.card := by
    simpa using Finset.card_le_card huniv
  omega

private lemma neighborFinset_maximal_eq_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {T : Finset V}
    (hy : PaperLib.SimpleGraph.IsMaximalNeighbor G x y) (hyT : y ∉ T)
    (hx : G.neighborFinset x = insert y T) (hdeg : G.degree y ≤ G.degree x) :
    G.neighborFinset y = insert x T := by
  have hxT : x ∉ T := fun hm ↦
    G.notMem_neighborFinset_self x (hx ▸ Finset.mem_insert_of_mem hm)
  have hsub : insert x T ⊆ G.neighborFinset y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzT
    · exact (G.mem_neighborFinset y z).mpr hy.adj.symm
    · have hxz : G.Adj x z :=
        (G.mem_neighborFinset x z).mp (hx ▸ Finset.mem_insert_of_mem hzT)
      have hzy : z ≠ y := fun hEq ↦ hyT (hEq ▸ hzT)
      exact (G.mem_neighborFinset y z).mpr (hy.adj_of_adj_ne hxz hzy)
  have hx_card : G.degree x = T.card + 1 := by
    rw [← G.card_neighborFinset_eq_degree, hx, Finset.card_insert_of_notMem hyT]
  have hins_card : (insert x T).card = T.card + 1 := Finset.card_insert_of_notMem hxT
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [G.card_neighborFinset_eq_degree, hins_card]
  omega

/-! ### 2. Eliminating Small Maximum Degrees (`Δ ≤ 3`) -/

private lemma two_le_degree_of_adj_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    2 ≤ G.degree u := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (G.mem_neighborFinset u z).mpr (by assumption)
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
  exact Finset.card_le_card hsub

private lemma two_le_maxDegree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 ≤ G.maxDegree := by
  classical
  by_contra hlt
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let S : Finset V := insert x (G.neighborFinset x)
  have hScard : S.card ≤ 2 := by
    have h1 : S.card ≤ (G.neighborFinset x).card + 1 := Finset.card_insert_le x _
    have h2 := G.degree_le_maxDegree x
    rw [G.card_neighborFinset_eq_degree] at h1; omega
  obtain ⟨u, huS, w, hwS, huw⟩ := exists_adj_outside_of_connected hconn S
    ⟨x, Finset.mem_insert_self x _⟩ (by omega)
  rcases Finset.mem_insert.mp huS with rfl | hux
  · exact hwS (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr huw))
  · have hxw : x ≠ w := fun hEq ↦ hwS (by rw [← hEq]; exact Finset.mem_insert_self x _)
    have h2 := two_le_degree_of_adj_ne ((G.mem_neighborFinset x u).mp hux).symm huw hxw
    have hudeg := G.degree_le_maxDegree u
    omega

private lemma not_maxDegree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G) (hn : 7 ≤ Fintype.card V)
    (hdeg2 : G.maxDegree = 2) : False := by
  classical
  by_cases hex1 : ∃ u : V, G.degree u = 1
  · obtain ⟨u, hu⟩ := hex1
    obtain ⟨v, huv, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
    have hv2 : 2 ≤ G.degree v := by
      by_contra hlt
      let S : Finset V := {u, v}
      have hScard : S.card ≤ 2 := Finset.card_le_two
      obtain ⟨a, haS, w, hwS, haw⟩ := exists_adj_outside_of_connected hconn S
        ⟨u, Finset.mem_insert_self u _⟩ (by omega)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at haS hwS
      rcases haS with rfl | rfl
      · exact hwS (Or.inr (huniq w haw))
      · have h2 := two_le_degree_of_adj_ne huv.symm haw (fun hEq ↦ hwS (Or.inl hEq.symm))
        omega
    exact PaperLib.SimpleGraph.not_hasMaximalNeighbor_of_adj_degree_one huv.symm hu hv2
      (hmax.hasMaximalNeighbor v)
  · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx_max⟩ := G.exists_maximal_degree_vertex
    have hx_deg : G.degree x = 2 := hx_max.symm.trans hdeg2
    obtain ⟨x₁, hx₁⟩ := hmax.hasMaximalNeighbor x
    have hx₁_mem : x₁ ∈ G.neighborFinset x := (G.mem_neighborFinset x x₁).mpr hx₁.adj
    have hcard_erase : ((G.neighborFinset x).erase x₁).card = 1 := by
      rw [Finset.card_erase_of_mem hx₁_mem, G.card_neighborFinset_eq_degree, hx_deg]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hx₁_notMem : x₁ ∉ ({x₂} : Finset V) := hx₂_eq ▸ Finset.notMem_erase x₁ _
    have hx_nbhd : G.neighborFinset x = insert x₁ {x₂} := by
      rw [← hx₂_eq, Finset.insert_erase hx₁_mem]
    have hx₁_nbhd : G.neighborFinset x₁ = insert x {x₂} :=
      neighborFinset_maximal_eq_insert hx₁ hx₁_notMem hx_nbhd
        ((G.degree_le_maxDegree x₁).trans (hdeg2.trans hx_deg.symm).le)
    have hx₂_sub : ({x, x₁} : Finset V) ⊆ G.neighborFinset x₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset x₂ z).mpr
          ((G.mem_neighborFinset z x₂).mp (by simp [hx_nbhd])).symm
      · exact (G.mem_neighborFinset x₂ z).mpr
          ((G.mem_neighborFinset z x₂).mp (by simp [hx₁_nbhd])).symm
    have hx₂_nbhd : G.neighborFinset x₂ = {x, x₁} := by
      refine (Finset.eq_of_subset_of_card_le hx₂_sub ?_).symm
      rw [G.card_neighborFinset_eq_degree, Finset.card_pair hx₁.ne]
      exact (G.degree_le_maxDegree x₂).trans hdeg2.le
    let S : Finset V := {x, x₁, x₂}
    have hScard : S.card ≤ 3 :=
      (Finset.card_insert_le x {x₁, x₂}).trans (Nat.add_le_add_right Finset.card_le_two 1)
    obtain ⟨u, huS, w, hwS, huw⟩ := exists_adj_outside_of_connected hconn S
      ⟨x, Finset.mem_insert_self x _⟩ (by omega)
    have hw_mem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr huw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS hwS
    rcases huS with rfl | rfl | rfl
    · simp only [hx_nbhd, Finset.mem_insert, Finset.mem_singleton] at hw_mem; tauto
    · simp only [hx₁_nbhd, Finset.mem_insert, Finset.mem_singleton] at hw_mem; tauto
    · simp only [hx₂_nbhd, Finset.mem_insert, Finset.mem_singleton] at hw_mem; tauto

private lemma not_adj_outside_deg_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x x₁ a z : V} (hma : PaperLib.SimpleGraph.HasMaximalNeighbor G a)
    (hade : G.degree a ≤ 3)
    (hne_xx₁ : x ≠ x₁) (hax : G.Adj a x) (hax₁ : G.Adj a x₁) (haz : G.Adj a z)
    (hzx : z ≠ x) (hzx₁ : z ≠ x₁) (hnxz : ¬ G.Adj x z) (hnx₁z : ¬ G.Adj x₁ z) : False := by
  classical
  have hsub : ({x, x₁, z} : Finset V) ⊆ G.neighborFinset a := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact (G.mem_neighborFinset a w).mpr (by assumption)
  have hcard3 : ({x, x₁, z} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, x₁, z, hne_xx₁, hzx.symm, hzx₁.symm, rfl⟩
  have ha_nbhd : G.neighborFinset a = {x, x₁, z} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [G.card_neighborFinset_eq_degree, hcard3]; exact hade
  obtain ⟨m, hm⟩ := hma
  have hm_mem : m ∈ ({x, x₁, z} : Finset V) := ha_nbhd ▸ (G.mem_neighborFinset a m).mpr hm.adj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  rcases hm_mem with rfl | rfl | rfl
  · exact hnxz (hm.adj_of_adj_ne haz hzx)
  · exact hnx₁z (hm.adj_of_adj_ne haz hzx₁)
  · exact hnxz (hm.adj_of_adj_ne hax hzx.symm).symm

private lemma not_maxDegree_eq_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G) (hn : 7 ≤ Fintype.card V)
    (hdeg3 : G.maxDegree = 3) : False := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_max⟩ := G.exists_maximal_degree_vertex
  have hx_deg : G.degree x = 3 := hx_max.symm.trans hdeg3
  obtain ⟨x₁, hx₁⟩ := hmax.hasMaximalNeighbor x
  have hx₁_mem : x₁ ∈ G.neighborFinset x := (G.mem_neighborFinset x x₁).mpr hx₁.adj
  have hcard_erase : ((G.neighborFinset x).erase x₁).card = 2 := by
    rw [Finset.card_erase_of_mem hx₁_mem, G.card_neighborFinset_eq_degree, hx_deg]
  obtain ⟨x₂, x₃, _, hT⟩ := Finset.card_eq_two.mp hcard_erase
  have hx₁_notMem : x₁ ∉ ({x₂, x₃} : Finset V) := hT ▸ Finset.notMem_erase x₁ _
  have hx_nbhd : G.neighborFinset x = insert x₁ {x₂, x₃} := by
    rw [← hT, Finset.insert_erase hx₁_mem]
  have hx₁_nbhd : G.neighborFinset x₁ = insert x {x₂, x₃} :=
    neighborFinset_maximal_eq_insert hx₁ hx₁_notMem hx_nbhd
      ((G.degree_le_maxDegree x₁).trans (hdeg3.trans hx_deg.symm).le)
  let S₄ : Finset V := {x, x₁, x₂, x₃}
  have hS₄_card : S₄.card ≤ 4 := by
    have h1 : S₄.card ≤ ({x₁, x₂, x₃} : Finset V).card + 1 := Finset.card_insert_le x _
    have h2 := Finset.card_insert_le x₁ ({x₂, x₃} : Finset V)
    have h3 : ({x₂, x₃} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨u, huS₄, z, hzS₄, huz⟩ := exists_adj_outside_of_connected hconn S₄
    ⟨x, Finset.mem_insert_self x _⟩ (by omega)
  simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at huS₄ hzS₄
  have hnxz : ¬ G.Adj x z := fun h ↦ by
    have hz_mem := hx_nbhd ▸ (G.mem_neighborFinset x z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem; tauto
  have hnx₁z : ¬ G.Adj x₁ z := fun h ↦ by
    have hz_mem := hx₁_nbhd ▸ (G.mem_neighborFinset x₁ z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem; tauto
  have hzx : z ≠ x := fun hEq ↦ hzS₄ (Or.inl hEq)
  have hzx₁ : z ≠ x₁ := fun hEq ↦ hzS₄ (Or.inr (Or.inl hEq))
  rcases huS₄ with rfl | rfl | rfl | rfl
  · exact hnxz huz
  · exact hnx₁z huz
  · exact not_adj_outside_deg_three (hmax.hasMaximalNeighbor u)
      ((G.degree_le_maxDegree u).trans hdeg3.le) hx₁.ne
      ((G.mem_neighborFinset x u).mp (by simp [hx_nbhd])).symm
      ((G.mem_neighborFinset x₁ u).mp (by simp [hx₁_nbhd])).symm huz hzx hzx₁ hnxz hnx₁z
  · exact not_adj_outside_deg_three (hmax.hasMaximalNeighbor u)
      ((G.degree_le_maxDegree u).trans hdeg3.le) hx₁.ne
      ((G.mem_neighborFinset x u).mp (by simp [hx_nbhd])).symm
      ((G.mem_neighborFinset x₁ u).mp (by simp [hx₁_nbhd])).symm huz hzx hzx₁ hnxz hnx₁z

/-! ### 3. The Six-Vertex Configuration When `Δ = 4` -/

private lemma permute_three_of_mem {V : Type*} [DecidableEq V] {a b c u : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hu : u ∈ ({a, b, c} : Finset V)) :
    ∃ x₁ x₂ x₃ : V, x₁ = u ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      ({x₁, x₂, x₃} : Finset V) = {a, b, c} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨u, b, c, rfl, hab, hac, hbc, rfl⟩
  · refine ⟨u, a, c, rfl, hab.symm, hbc, hac, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨u, a, b, rfl, hac.symm, hbc.symm, hab, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma permute_two_of_or {V : Type*} [DecidableEq V] {b c m : V}
    (hbc : b ≠ c) (hm : m = b ∨ m = c) :
    ∃ x₂ x₃ : V, x₂ = m ∧ x₂ ≠ x₃ ∧ ({x₂, x₃} : Finset V) = {b, c} := by
  rcases hm with rfl | rfl
  · exact ⟨m, c, rfl, hbc, rfl⟩
  · refine ⟨m, b, rfl, hbc.symm, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def sixTuple {V : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : V) : Fin 6 → V
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅

private lemma sixTuple_injective {V : Type*} [DecidableEq V] {x₃ y x x₂ x₁ x₁' : V}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hy : y ∉ ({x₁, x₂, x₃} : Finset V))
    (hx : x ∉ insert y ({x₁, x₂, x₃} : Finset V))
    (hx₁' : x₁' ∉ insert x (insert y ({x₁, x₂, x₃} : Finset V))) :
    Function.Injective (sixTuple x₃ y x x₂ x₁ x₁') := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hx hx₁'
  rcases hy with ⟨hy₁, hy₂, hy₃⟩
  rcases hx with ⟨hxy, hx₁, hx₂, hx₃⟩
  rcases hx₁' with ⟨hx₁'x, hx₁'y, hx₁'₁, hx₁'₂, hx₁'₃⟩
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> dsimp only [sixTuple] at hij
  all_goals
    first
    | exact hne rfl
    | exact absurd hij (by assumption)
    | exact absurd hij.symm (by assumption)

private lemma exists_g6_embedding_of_maxDegree_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G)
    (hn6 : 6 ≤ Fintype.card V) (hdeg4 : G.maxDegree = 4) :
    ∃ f : Fin 6 ↪ V,
      (∀ v : V, G.Adj (f 1) v ↔ v = f 0 ∨ v = f 2 ∨ v = f 3 ∨ v = f 4) ∧
      (∀ v : V, G.Adj (f 2) v ↔ v = f 0 ∨ v = f 1 ∨ v = f 3 ∨ v = f 4) ∧
      (∀ v : V, G.Adj (f 3) v ↔ v = f 1 ∨ v = f 2 ∨ v = f 4 ∨ v = f 5) ∧
      (∀ v : V, G.Adj (f 4) v ↔ v = f 1 ∨ v = f 2 ∨ v = f 3 ∨ v = f 5) := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_max⟩ := G.exists_maximal_degree_vertex
  have hx_deg : G.degree x = 4 := hx_max.symm.trans hdeg4
  obtain ⟨y, hy⟩ := hmax.hasMaximalNeighbor x
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hy.adj
  have hcard_erase : ((G.neighborFinset x).erase y).card = 3 := by
    rw [Finset.card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree, hx_deg]
  obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := Finset.card_eq_three.mp hcard_erase
  have hy_notMem : y ∉ ({a, b, c} : Finset V) := hT ▸ Finset.notMem_erase y _
  have hx_nbhd₀ : G.neighborFinset x = insert y {a, b, c} := by
    rw [← hT, Finset.insert_erase hy_mem]
  have hy_nbhd₀ : G.neighborFinset y = insert x {a, b, c} :=
    neighborFinset_maximal_eq_insert hy hy_notMem hx_nbhd₀
      ((G.degree_le_maxDegree y).trans (hdeg4.trans hx_deg.symm).le)
  let S₅ : Finset V := insert x (insert y {a, b, c})
  have hS₅_card : S₅.card ≤ 5 := by
    have habc : ({a, b, c} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : S₅.card ≤ (insert y ({a, b, c} : Finset V)).card + 1 := Finset.card_insert_le x _
    have h2 := Finset.card_insert_le y ({a, b, c} : Finset V)
    omega
  obtain ⟨u, huS₅, x₁', hx₁'S₅, hux₁'⟩ := exists_adj_outside_of_connected hconn S₅
    ⟨x, Finset.mem_insert_self x _⟩ (by omega)
  have hu_abc : u ∈ ({a, b, c} : Finset V) := by
    rcases Finset.mem_insert.mp huS₅ with rfl | huy
    · exact (hx₁'S₅ (Finset.mem_insert_of_mem (hx_nbhd₀ ▸
        (G.mem_neighborFinset u x₁').mpr hux₁'))).elim
    · rcases Finset.mem_insert.mp huy with rfl | hu_in
      · have hmem : x₁' ∈ insert x ({a, b, c} : Finset V) :=
          hy_nbhd₀ ▸ (G.mem_neighborFinset u x₁').mpr hux₁'
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact (hx₁'S₅ (Finset.mem_insert_self _ _)).elim
        · exact (hx₁'S₅ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem'))).elim
      · exact hu_in
  obtain ⟨x₁, b₁, c₁, rfl, hx₁b₁, hx₁c₁, hb₁c₁, hperm₃⟩ :=
    permute_three_of_mem hab hac hbc hu_abc
  have hx_nbhd₁ : G.neighborFinset x = insert y {x₁, b₁, c₁} := by rw [hperm₃, hx_nbhd₀]
  have hy_nbhd₁ : G.neighborFinset y = insert x {x₁, b₁, c₁} := by rw [hperm₃, hy_nbhd₀]
  have hy_notMem₁ : y ∉ ({x₁, b₁, c₁} : Finset V) := by rwa [hperm₃]
  have hx_notMem₁ : x ∉ insert y ({x₁, b₁, c₁} : Finset V) :=
    hx_nbhd₁ ▸ G.notMem_neighborFinset_self x
  have hx₁'_notMem₁ : x₁' ∉ insert x (insert y ({x₁, b₁, c₁} : Finset V)) := by
    simpa [S₅, hperm₃] using hx₁'S₅
  have hx₁_x : G.Adj x₁ x := ((G.mem_neighborFinset x x₁).mp (by simp [hx_nbhd₁])).symm
  have hx₁_y : G.Adj x₁ y := ((G.mem_neighborFinset y x₁).mp (by simp [hy_nbhd₁])).symm
  obtain ⟨m, hm⟩ := hmax.hasMaximalNeighbor x₁
  have hnx_x₁' : ¬ G.Adj x x₁' := fun h ↦ hx₁'_notMem₁ (Finset.mem_insert_of_mem
    (hx_nbhd₁ ▸ (G.mem_neighborFinset x x₁').mpr h))
  have hny_x₁' : ¬ G.Adj y x₁' := fun h ↦ by
    have hmem : x₁' ∈ insert x ({x₁, b₁, c₁} : Finset V) :=
      hy_nbhd₁ ▸ (G.mem_neighborFinset y x₁').mpr h
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hx₁'_notMem₁ (Finset.mem_insert_self _ _)
    · exact hx₁'_notMem₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem'))
  have hx₁'_ne_x : x₁' ≠ x := fun hEq ↦ hx₁'_notMem₁ (by rw [hEq]; exact Finset.mem_insert_self x _)
  have hx₁'_ne_y : x₁' ≠ y := fun hEq ↦ hx₁'_notMem₁
    (by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
  have hm_notMem : m ∉ ({x, y, x₁'} : Finset V) := by
    intro hm_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with rfl | rfl | rfl
    · exact hnx_x₁' (hm.adj_of_adj_ne hux₁' hx₁'_ne_x)
    · exact hny_x₁' (hm.adj_of_adj_ne hux₁' hx₁'_ne_y)
    · exact hnx_x₁' (hm.adj_of_adj_ne hx₁_x hx₁'_ne_x.symm).symm
  have hm_x : G.Adj x m := (hm.adj_of_adj_ne hx₁_x (fun hEq ↦ hm_notMem (by simp [hEq]))).symm
  have hm_bc : m = b₁ ∨ m = c₁ := by
    have hmem : m ∈ insert y ({x₁, b₁, c₁} : Finset V) :=
      hx_nbhd₁ ▸ (G.mem_neighborFinset x m).mpr hm_x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | hmb | hmc
    · exact (hm_notMem (by simp)).elim
    · exact (hm.ne rfl).elim
    · exact Or.inl hmb
    · exact Or.inr hmc
  obtain ⟨x₂, x₃, rfl, hx₂₃, hperm₂⟩ := permute_two_of_or hb₁c₁ hm_bc
  have hset_eq : ({x₁, x₂, x₃} : Finset V) = {x₁, b₁, c₁} := by rw [hperm₂]
  have hx_nbhd : G.neighborFinset x = insert y {x₁, x₂, x₃} := by rwa [hset_eq]
  have hy_nbhd : G.neighborFinset y = insert x {x₁, x₂, x₃} := by rwa [hset_eq]
  have hx₁_sub : insert x₂ ({x, y, x₁'} : Finset V) ⊆ G.neighborFinset x₁ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset x₁ z).mpr hm.adj
    · exact (G.mem_neighborFinset x₁ z).mpr hx₁_x
    · exact (G.mem_neighborFinset x₁ z).mpr hx₁_y
    · exact (G.mem_neighborFinset x₁ z).mpr hux₁'
  have hxyx₁'_card : ({x, y, x₁'} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, x₁', hy.ne, hx₁'_ne_x.symm, hx₁'_ne_y.symm, rfl⟩
  have hx₁_nbhd : G.neighborFinset x₁ = insert x₂ {x, y, x₁'} := by
    refine (Finset.eq_of_subset_of_card_le hx₁_sub ?_).symm
    rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hm_notMem, hxyx₁'_card]
    exact (G.degree_le_maxDegree x₁).trans hdeg4.le
  have hx₁_deg : G.degree x₁ = 4 := by
    rw [← G.card_neighborFinset_eq_degree, hx₁_nbhd, Finset.card_insert_of_notMem hm_notMem,
      hxyx₁'_card]
  have hx₂_nbhd : G.neighborFinset x₂ = insert x₁ {x, y, x₁'} :=
    neighborFinset_maximal_eq_insert hm hm_notMem hx₁_nbhd
      ((G.degree_le_maxDegree x₂).trans (hdeg4.trans hx₁_deg.symm).le)
  have hx₁_ne_x₃ : x₁ ≠ x₃ := fun h ↦ by
    have hmem : x₁ ∈ ({b₁, c₁} : Finset V) := by rw [← hperm₂]; simp [h]
    rcases Finset.mem_insert.mp hmem with rfl | hx₁c
    · exact hx₁b₁ rfl
    · exact hx₁c₁ (Finset.mem_singleton.mp hx₁c)
  have hg_inj : Function.Injective (sixTuple x₃ y x x₂ x₁ x₁') :=
    sixTuple_injective hm.ne hx₁_ne_x₃ hx₂₃ (by rwa [hset_eq]) (by rwa [hset_eq])
      (by rwa [hset_eq])
  refine ⟨⟨sixTuple x₃ y x x₂ x₁ x₁', hg_inj⟩, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only [Function.Embedding.coeFn_mk, sixTuple]
    rw [← G.mem_neighborFinset, hy_nbhd]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  · intro v; dsimp only [Function.Embedding.coeFn_mk, sixTuple]
    rw [← G.mem_neighborFinset, hx_nbhd]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  · intro v; dsimp only [Function.Embedding.coeFn_mk, sixTuple]
    rw [← G.mem_neighborFinset, hx₂_nbhd]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  · intro v; dsimp only [Function.Embedding.coeFn_mk, sixTuple]
    rw [← G.mem_neighborFinset, hx₁_nbhd]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma not_adj_outside_of_g6_side {V : Type*} {G : SimpleGraph V}
    {x y x₁ x₂ x₁' w : V} (hma : PaperLib.SimpleGraph.HasMaximalNeighbor G x₁')
    (hx₁ : ∀ v : V, G.Adj x₁ v ↔ v = y ∨ v = x ∨ v = x₂ ∨ v = x₁')
    (hx₂ : ∀ v : V, G.Adj x₂ v ↔ v = y ∨ v = x ∨ v = x₁ ∨ v = x₁')
    (hnx : ¬ G.Adj x x₁') (hny : ¬ G.Adj y x₁') (hadj_w : G.Adj x₁' w)
    (hw_ne_y : w ≠ y) (hw_ne_x : w ≠ x) (hw_ne_x₁ : w ≠ x₁) (hw_ne_x₂ : w ≠ x₂)
    (hw_ne_x₁' : w ≠ x₁') : False := by
  obtain ⟨q, hq⟩ := hma
  have hx₁_x₁' : G.Adj x₁' x₁ := ((hx₁ x₁').mpr (Or.inr (Or.inr (Or.inr rfl)))).symm
  have hq_ne_x₁ : q ≠ x₁ := by
    rintro rfl
    rcases (hx₁ w).mp (hq.adj_of_adj_ne hadj_w hw_ne_x₁) with rfl | rfl | rfl | rfl <;> first
      | exact hw_ne_y rfl | exact hw_ne_x rfl | exact hw_ne_x₂ rfl | exact hw_ne_x₁' rfl
  have hx₁_q : G.Adj x₁ q := (hq.adj_of_adj_ne hx₁_x₁' hq_ne_x₁.symm).symm
  rcases (hx₁ q).mp hx₁_q with rfl | rfl | rfl | rfl
  · exact hny hq.adj.symm
  · exact hnx hq.adj.symm
  · rcases (hx₂ w).mp (hq.adj_of_adj_ne hadj_w hw_ne_x₂) with rfl | rfl | rfl | rfl <;> first
      | exact hw_ne_y rfl | exact hw_ne_x rfl | exact hw_ne_x₁ rfl | exact hw_ne_x₁' rfl
  · exact hq.ne rfl

private lemma not_maxDegree_eq_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G) (hn : 7 ≤ Fintype.card V)
    (hdeg4 : G.maxDegree = 4) : False := by
  classical
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
    exists_g6_embedding_of_maxDegree_eq_four hconn hmax (by omega) hdeg4
  let S₆ : Finset V := Finset.univ.map f
  have hS₆_card : S₆.card = 6 := by simp [S₆]
  obtain ⟨v₀, hv₀, w, hwS₆, hv₀w⟩ := exists_adj_outside_of_connected hconn S₆
    ⟨f 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩ (by omega)
  have hw_ne : ∀ k : Fin 6, w ≠ f k := fun k hEq ↦
    hwS₆ (hEq ▸ Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv₀
  fin_cases i <;> dsimp only at hv₀w
  · have hf2' : ∀ v : V, G.Adj (f 2) v ↔ v = f 3 ∨ v = f 4 ∨ v = f 1 ∨ v = f 0 := fun v ↦ by
      rw [hf2 v]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have hf1' : ∀ v : V, G.Adj (f 1) v ↔ v = f 3 ∨ v = f 4 ∨ v = f 2 ∨ v = f 0 := fun v ↦ by
      rw [hf1 v]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    exact not_adj_outside_of_g6_side (hmax.hasMaximalNeighbor (f 0)) hf2' hf1'
      (by simp [hf4 (f 0), f.injective.eq_iff]) (by simp [hf3 (f 0), f.injective.eq_iff]) hv₀w
      (hw_ne 3) (hw_ne 4) (hw_ne 2) (hw_ne 1) (hw_ne 0)
  · rcases (hf1 w).mp hv₀w with h | h | h | h <;> first
      | exact hw_ne 0 h | exact hw_ne 2 h | exact hw_ne 3 h | exact hw_ne 4 h
  · rcases (hf2 w).mp hv₀w with h | h | h | h <;> first
      | exact hw_ne 0 h | exact hw_ne 1 h | exact hw_ne 3 h | exact hw_ne 4 h
  · rcases (hf3 w).mp hv₀w with h | h | h | h <;> first
      | exact hw_ne 1 h | exact hw_ne 2 h | exact hw_ne 4 h | exact hw_ne 5 h
  · rcases (hf4 w).mp hv₀w with h | h | h | h <;> first
      | exact hw_ne 1 h | exact hw_ne 2 h | exact hw_ne 3 h | exact hw_ne 5 h
  · exact not_adj_outside_of_g6_side (hmax.hasMaximalNeighbor (f 5)) hf4 hf3
      (by simp [hf2 (f 5), f.injective.eq_iff]) (by simp [hf1 (f 5), f.injective.eq_iff]) hv₀w
      (hw_ne 1) (hw_ne 2) (hw_ne 4) (hw_ne 3) (hw_ne 5)

end Helpers

/-! ### 4. Main Maximum-Degree Bound, Uniqueness of $G_6$, and Chemical Graphs -/

section MainResults

/-- Every connected finite max-mdim graph of order at least `7` has maximum degree at least `5`. -/
theorem five_le_maxDegree_of_isMaxMdim {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G) (hn : 7 ≤ Fintype.card V) :
    5 ≤ G.maxDegree := by
  have h2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_connected hconn (by omega)
  by_contra hlt
  have hcases : G.maxDegree = 2 ∨ G.maxDegree = 3 ∨ G.maxDegree = 4 := by omega
  rcases hcases with hdeg2 | hdeg3 | hdeg4
  · exact not_maxDegree_eq_two hconn hmax hn hdeg2
  · exact not_maxDegree_eq_three hconn hmax hn hdeg3
  · exact not_maxDegree_eq_four hconn hmax hn hdeg4

/-- Unfolded mixed-metric-dimension formulation of `five_le_maxDegree_of_isMaxMdim`: every
connected finite graph `G` with `G.mixedMetricDim = Fintype.card V` and `7 ≤ Fintype.card V`
satisfies `5 ≤ G.maxDegree`. -/
theorem five_le_maxDegree_of_mixedMetricDim_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdim : G.mixedMetricDim = Fintype.card V)
    (hn : 7 ≤ Fintype.card V) :
    5 ≤ G.maxDegree :=
  five_le_maxDegree_of_isMaxMdim hconn (isMaxMdim_iff.mpr hdim) hn

/-- Up to graph isomorphism, `graphG6` is the unique connected max-mdim graph of order `6` and
maximum degree `4`. -/
theorem nonempty_iso_graphG6_of_card_six_maxDegree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : IsMaxMdim G)
    (hcard : Fintype.card V = 6) (hdeg : G.maxDegree = 4) :
    Nonempty (G ≃g graphG6) := by
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
    exists_g6_embedding_of_maxDegree_eq_four hconn hmax (by omega) hdeg
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard]⟩
  have hn05 : ¬ G.Adj (f 0) (f 5) := by
    intro h05
    obtain ⟨q, hq⟩ := hmax.hasMaximalNeighbor (f 0)
    obtain ⟨k, rfl⟩ := hbij.surjective q
    have h01 : G.Adj (f 0) (f 1) := ((hf1 (f 0)).mpr (Or.inl rfl)).symm
    fin_cases k <;> dsimp only at hq
    · exact hq.ne rfl
    · have h15 := hq.adj_of_adj_ne h05 (f.injective.ne (by decide))
      simp [hf1 (f 5), f.injective.eq_iff] at h15
    · have h25 := hq.adj_of_adj_ne h05 (f.injective.ne (by decide))
      simp [hf2 (f 5), f.injective.eq_iff] at h25
    · have h30 := hq.adj.symm; simp [hf3 (f 0), f.injective.eq_iff] at h30
    · have h40 := hq.adj.symm; simp [hf4 (f 0), f.injective.eq_iff] at h40
    · have h15 := (hq.adj_of_adj_ne h01 (f.injective.ne (by decide))).symm
      simp [hf1 (f 5), f.injective.eq_iff] at h15
  have hadj : ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ graphG6.Adj i j := by
    have hr1 : ∀ j : Fin 6, G.Adj (f 1) (f j) ↔ graphG6.Adj 1 j := fun j ↦ by
      rw [hf1 (f j)]; simp only [f.injective.eq_iff, graphG6_adj]; revert j; decide
    have hr2 : ∀ j : Fin 6, G.Adj (f 2) (f j) ↔ graphG6.Adj 2 j := fun j ↦ by
      rw [hf2 (f j)]; simp only [f.injective.eq_iff, graphG6_adj]; revert j; decide
    have hr3 : ∀ j : Fin 6, G.Adj (f 3) (f j) ↔ graphG6.Adj 3 j := fun j ↦ by
      rw [hf3 (f j)]; simp only [f.injective.eq_iff, graphG6_adj]; revert j; decide
    have hr4 : ∀ j : Fin 6, G.Adj (f 4) (f j) ↔ graphG6.Adj 4 j := fun j ↦ by
      rw [hf4 (f j)]; simp only [f.injective.eq_iff, graphG6_adj]; revert j; decide
    intro i j; fin_cases i
    · fin_cases j
      · simp
      · exact (G.adj_comm _ _).trans ((hr1 0).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr2 0).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr3 0).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr4 0).trans (by decide))
      · exact ⟨fun h ↦ (hn05 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact hr1 j
    · exact hr2 j
    · exact hr3 j
    · exact hr4 j
    · fin_cases j
      · exact (G.adj_comm _ _).trans ⟨fun h ↦ (hn05 h).elim, fun h ↦ absurd h (by decide)⟩
      · exact (G.adj_comm _ _).trans ((hr1 5).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr2 5).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr3 5).trans (by decide))
      · exact (G.adj_comm _ _).trans ((hr4 5).trans (by decide))
      · simp
  let e : graphG6 ≃g G := ⟨Equiv.ofBijective f hbij, fun {i j} ↦ hadj i j⟩
  exact ⟨e.symm⟩

/-- Every connected chemical graph (`G.maxDegree ≤ 4`) of order at least `7` has mixed metric
dimension at most `Fintype.card V - 1`. -/
theorem mixedMetricDim_le_card_sub_one_of_isChemicalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hchem : IsChemicalGraph G)
    (hn : 7 ≤ Fintype.card V) :
    G.mixedMetricDim ≤ Fintype.card V - 1 := by
  have hle : G.mixedMetricDim ≤ Fintype.card V := G.mixedMetricDim_le_card
  have hdeg4 : G.maxDegree ≤ 4 := isChemicalGraph_iff.mp hchem
  have hne : G.mixedMetricDim ≠ Fintype.card V := fun hEq ↦ by
    have h5 : 5 ≤ G.maxDegree :=
      five_le_maxDegree_of_isMaxMdim hconn (isMaxMdim_iff.mpr hEq) hn
    omega
  omega

end MainResults

/-! ### 5. Disconnectedness Sharpness Witness (`K_4 ⊕g K_3`) -/

section DisconnectedWitness

/-- Scoped decidability of adjacency on a disjoint sum of graphs with decidable adjacency. -/
scoped instance instDecidableRelSumAdj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- The `7`-vertex disjoint union `completeGraph (Fin 4) ⊕g completeGraph (Fin 3)`, witnessing
that the connectivity hypothesis in `five_le_maxDegree_of_isMaxMdim` cannot be dropped. -/
abbrev disconnectedWitnessGraph : SimpleGraph (Fin 4 ⊕ Fin 3) :=
  completeGraph (Fin 4) ⊕g completeGraph (Fin 3)

/-- The vertex type of `disconnectedWitnessGraph` has cardinality `7`. -/
theorem card_disconnectedWitnessGraph_verts : Fintype.card (Fin 4 ⊕ Fin 3) = 7 := by
  decide

/-- The graph `disconnectedWitnessGraph` (`K_4 ⊕g K_3`) is not connected. -/
theorem not_connected_disconnectedWitnessGraph : ¬ disconnectedWitnessGraph.Connected :=
  SimpleGraph.not_connected_sum

/-- The disconnected `7`-vertex graph `completeGraph (Fin 4) ⊕g completeGraph (Fin 3)` is a
max-mdim graph. -/
theorem isMaxMdim_disconnectedWitnessGraph :
    IsMaxMdim (completeGraph (Fin 4) ⊕g completeGraph (Fin 3)) := by
  rw [isMaxMdim_iff_forall_hasMaximalNeighbor]
  simp only [PaperLib.SimpleGraph.hasMaximalNeighbor_iff,
    PaperLib.SimpleGraph.isMaximalNeighbor_iff]
  decide

/-- The disconnected `7`-vertex max-mdim graph `completeGraph (Fin 4) ⊕g completeGraph (Fin 3)` has
maximum degree `3` (strictly less than `5`). -/
theorem maxDegree_disconnectedWitnessGraph :
    (completeGraph (Fin 4) ⊕g completeGraph (Fin 3)).maxDegree = 3 := by
  decide

end DisconnectedWitness

end Papers.arxiv_2305_19620
