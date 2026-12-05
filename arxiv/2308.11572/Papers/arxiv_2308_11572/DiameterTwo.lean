module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2308_11572.Prelims

import PaperLib.Combinatorics.DistanceRegular.SquareGrid
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Counting, Strong Regularity, Edge Bounds, and Eigenvalues (`arXiv:2308.11572v1`)

Neighborhood partition counts around the identity regular clique, double-counting equations,
strong-regularity characterization, edge-count lower bound and equality characterization,
small-nexus and small-valency special cases, and integer eigenvalue theory for strongly regular
Neumaier graphs, formalizing Section 3 of Mojtaba Jazaeri, "Neumaier Cayley graphs"
(`arXiv:2308.11572v1`).

## Main declarations

- `Papers.«arxiv-2308.11572».eq_3_1`, `Papers.«arxiv-2308.11572».eq_3_2`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.k_add_one_lt_n`: double-counting equations
  `(k + 1 - c) * (a - 1) = (c - 1) * (l + 2 - c)` and `(c - 1) * (k - l - 1) = (n - k - 1) * a`,
  together with `k + 1 < n`.
- `Papers.«arxiv-2308.11572».corollary_3_2`, `Papers.«arxiv-2308.11572».corollary_3_2_a_le`:
  strongly regular Neumaier counting identity `(k + 1 - c) * (k - l - 1) = (n - k - 1) * (μ - a)`
  and `a ≤ μ`.
- `Papers.«arxiv-2308.11572».remark_3_1`, `Papers.«arxiv-2308.11572».remark_3_2_even_of_l_eq_one`,
  `Papers.«arxiv-2308.11572».remark_3_2`: nexus-`1` identity `l = c - 2` and bound
  `2 * c < k + 3`, even valency of `(n, k, 1)`-edge-regular graphs, and even valency for
  `(n, k, l; 1, 3)`.
- `Papers.«arxiv-2308.11572».disjoint_erase_one_sdiff`,
  `Papers.«arxiv-2308.11572».card_erase_one_eq`: partition and cardinality helpers around `1 ∈ C`
  (`disjoint_erase_one_sdiff`, `card_erase_one_eq`).
- `Papers.«arxiv-2308.11572».theorem_3_1`, `Papers.«arxiv-2308.11572».theorem_3_1_isSRGWith`,
  `Papers.«arxiv-2308.11572».theorem_3_1_isSRGWith_add`: characterization of strongly regular
  Neumaier Cayley graphs via constant neighbor count in `S \ C` for vertices off `insert 1 S`.
- `Papers.«arxiv-2308.11572».theorem_3_3_bound`,
  `Papers.«arxiv-2308.11572».theorem_3_3_twice_bound`,
  `Papers.«arxiv-2308.11572».theorem_3_3_eq`: parity of `(k + 1 - c) * (l + 1 - a)` and
  `(c - 1) * (c - 2)`, the sharp edge lower bound, and `IsSRGWith n k l k` at equality.
- `Papers.«arxiv-2308.11572».lemma_3_4`, `Papers.«arxiv-2308.11572».IsNeumaierWith.of_k_le_c`:
  the `k ≤ c` characterization yielding `cycleGraph 4`.
- `Papers.«arxiv-2308.11572».proposition_3_5`: integrality of the three eigenvalues `k`,
  `c - a - 1`, and `-(μ / a)` of any strongly regular Neumaier graph, with `0 < μ`, `a ∣ μ`,
  `μ ≤ k`, and square discriminant in `ℝ` and `ℤ` (`Finset.pdsDiscriminant`).
- Concrete `[Nontrivial]` witnesses on `Multiplicative (ZMod 4)`,
  `Multiplicative (ZMod 3 × ZMod 3)`, and `Multiplicative (ZMod 6)`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (Section 3, lines
132–194):
- Equations `\eqref{equation 1}` and `\eqref{equation 2}`: `eq_3_1`, `eq_3_2`, and the Cayley
  neighborhood counts in `CayleyNeighborhoodStructure`.
- Theorem `\label{Strongly regular Neumaier graph}`: `theorem_3_1`, `theorem_3_1_isSRGWith`,
  `theorem_3_1_isSRGWith_add`.
- Corollary `\label{Strongly regular Neumaier graph counting}`: `corollary_3_2`,
  `corollary_3_2_a_le`.
- Remark 3.1 (`\label{nexus one}`): `remark_3_1`, `cayley_remark_3_1`.
- Theorem 3.3 (`\label{The number of edges}`): `theorem_3_3_bound`, `theorem_3_3_twice_bound`,
  `theorem_3_3_eq`.
- Remark 3.2 (`\label{edge-regular with parameter}`): `remark_3_2_even_of_l_eq_one`, `remark_3_2`.
- Lemma 3.4 (`\label{Special cases}`): `lemma_3_4`, `IsNeumaierWith.of_k_le_c`.
- Proposition 3.5 (`\label{Integer eigenvalues}`): `proposition_3_5` and the integer-eigenvalue API.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. General Neumaier Equations, Counting Corollaries, and Special Cases -/

section NeumaierEquations

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k l a c : ℕ}

/-- In any Neumaier graph, `c ≤ l + 2`. -/
theorem IsNeumaierWith.c_le_l_add_two (h : IsNeumaierWith G n k l a c) : c ≤ l + 2 := by
  have := h.two_le_c; have := h.sub_two_le_l; omega

/-- In any Neumaier graph, `a ≤ l + 1`. -/
theorem IsNeumaierWith.a_le_l_add_one (h : IsNeumaierWith G n k l a c) : a ≤ l + 1 := by
  have := h.a_lt_c; have := h.sub_two_le_l; omega

/-- In any `(n, k, l; a, c)`-Neumaier graph, `k + 1 < n`. -/
theorem IsNeumaierWith.k_add_one_lt_n (h : IsNeumaierWith G n k l a c) : k + 1 < n := by
  obtain ⟨x₀⟩ := h.nonempty
  have hlt : k < n := by rw [← h.card_eq, ← h.regular x₀]; exact G.degree_lt_card_verts x₀
  by_contra hnot
  have hk : k = Fintype.card V - 1 := by rw [h.card_eq]; omega
  refine h.ne_top ?_
  ext u v
  refine ⟨Adj.ne, fun huv ↦ ?_⟩
  exact (G.degree_eq_card_sub_one u).mp (hk ▸ h.regular u) ((top_adj u v).mp huv)

/-- First double-counting identity `(k + 1 - c) * (a - 1) = (c - 1) * (l + 2 - c)` for any
`(n, k, l; a, c)`-Neumaier graph. -/
theorem eq_3_1 (h : IsNeumaierWith G n k l a c) :
    (k + 1 - c) * (a - 1) = (c - 1) * (l + 2 - c) :=
  let ⟨_, hC⟩ := h.exists_regularClique
  (hC.sub_one_mul_edge_common_eq h.isEdgeRegularWith).symm

/-- Second double-counting identity `(c - 1) * (k - l - 1) = (n - k - 1) * a` for any
`(n, k, l; a, c)`-Neumaier graph. -/
theorem eq_3_2 (h : IsNeumaierWith G n k l a c) :
    (c - 1) * (k - l - 1) = (n - k - 1) * a := by
  have ha1 : 1 ≤ a := h.a_pos
  have hc1 : 1 ≤ c := h.c_pos
  have hck : c ≤ k := h.c_le_k
  have hcl : c ≤ l + 2 := h.c_le_l_add_two
  have hlk : l + 1 < k := h.l_add_one_lt_k
  have hkn : k + 1 < n := h.k_add_one_lt_n
  have hcn : c ≤ n := h.c_lt_n.le
  have heq1 : (c : ℤ) * ((k : ℤ) + 1 - (c : ℤ)) = ((n : ℤ) - (c : ℤ)) * (a : ℤ) := by
    have hnat : ((c * (k + 1 - c) : ℕ) : ℤ) = (((n - c) * a : ℕ) : ℤ) := by
      exact_mod_cast h.counting
    push_cast at hnat
    rwa [Nat.cast_sub (by omega : c ≤ k + 1), Nat.cast_sub hcn, Nat.cast_add, Nat.cast_one]
      at hnat
  have heq2 : ((k : ℤ) + 1 - (c : ℤ)) * ((a : ℤ) - 1) =
      ((c : ℤ) - 1) * ((l : ℤ) + 2 - (c : ℤ)) := by
    have hnat : (((k + 1 - c) * (a - 1) : ℕ) : ℤ) = (((c - 1) * (l + 2 - c) : ℕ) : ℤ) := by
      exact_mod_cast eq_3_1 h
    push_cast at hnat
    rwa [Nat.cast_sub (by omega : c ≤ k + 1), Nat.cast_sub ha1, Nat.cast_sub hc1,
      Nat.cast_sub hcl, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hnat
  have hz : ((c : ℤ) - 1) * ((k : ℤ) - (l : ℤ) - 1) = ((n : ℤ) - (k : ℤ) - 1) * (a : ℤ) := by
    linear_combination heq1 + heq2
  have hsub1 : ((k - l - 1 : ℕ) : ℤ) = (k : ℤ) - (l : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - l), Nat.cast_sub (by omega : l ≤ k), Nat.cast_one]
  have hsub2 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  have hnatZ : (((c - 1) * (k - l - 1) : ℕ) : ℤ) = (((n - k - 1) * a : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc1, Nat.cast_one, hsub1, hsub2]
    exact hz
  exact Int.ofNat.inj hnatZ

/-- An `(n, k, l; a, c)`-Neumaier graph is strongly regular iff `G.IsSRGWith n k l μ` holds for
some `μ`. -/
theorem IsNeumaierWith.isStronglyRegular_iff_exists_isSRGWith (h : IsNeumaierWith G n k l a c) :
    G.IsStronglyRegular ↔ ∃ μ, G.IsSRGWith n k l μ := by
  refine ⟨?_, fun ⟨μ, hSRG⟩ ↦ hSRG.isStronglyRegular⟩
  rintro ⟨n', k', l', μ, hSRG⟩
  have hn : n' = n := hSRG.card.symm.trans h.card_eq
  obtain ⟨x⟩ := h.nonempty
  have hk : k' = k := (hSRG.regular x).symm.trans (h.regular x)
  obtain ⟨C, hC⟩ := h.exists_regularClique
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hC.card_eq.symm ▸ h.two_le_c)
  have hadj : G.Adj u v := hC.isClique hu hv huv
  have hl : l' = l :=
    (hSRG.of_adj u v hadj).symm.trans (h.isEdgeRegularWith.card_commonNeighbors_eq hadj)
  subst hn hk hl
  exact ⟨μ, hSRG⟩

/-- In any strongly regular Neumaier graph with parameters `(n, k, l, μ; a, c)`, `a ≤ μ`. -/
theorem corollary_3_2_a_le (hN : IsNeumaierWith G n k l a c) {μ : ℕ}
    (hSRG : G.IsSRGWith n k l μ) : a ≤ μ := by
  have h1 := IsSRGWith.param_eq G hSRG hN.n_pos
  have h2 := eq_3_2 hN
  have hck : c - 1 ≤ k := by have := hN.c_le_k; omega
  have hmul : (n - k - 1) * a ≤ (n - k - 1) * μ := by
    rw [← h2, ← h1]
    exact Nat.mul_le_mul_right (k - l - 1) hck
  have hn : 0 < n - k - 1 := by have := hN.k_add_one_lt_n; omega
  exact Nat.le_of_mul_le_mul_left hmul hn

/-- Strongly regular Neumaier counting identity
`(k + 1 - c) * (k - l - 1) = (n - k - 1) * (μ - a)` for any strongly regular Neumaier graph
with parameters `(n, k, l, μ; a, c)`. -/
theorem corollary_3_2 (hN : IsNeumaierWith G n k l a c) {μ : ℕ}
    (hSRG : G.IsSRGWith n k l μ) :
    (k + 1 - c) * (k - l - 1) = (n - k - 1) * (μ - a) := by
  have h1 := IsSRGWith.param_eq G hSRG hN.n_pos
  have h2 := eq_3_2 hN
  have hck : 1 ≤ c ∧ c ≤ k := ⟨hN.c_pos, hN.c_le_k⟩
  rw [show k + 1 - c = k - (c - 1) by omega, Nat.sub_mul, h1, h2, ← Nat.mul_sub_left_distrib]

/-- Sharp inequality `2 * c ≤ k + 2` for any Neumaier graph with nexus `a = 1`. -/
theorem remark_3_1_le (hN : IsNeumaierWith G n k l 1 c) : 2 * c ≤ k + 2 := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  obtain ⟨v, hv⟩ := hC.nonempty
  have hl : l = c - 2 := by
    simpa using hC.edge_common_eq_of_eq_one_of_ne_top hN.isEdgeRegularWith rfl hN.ne_top
  have hck := hN.c_le_k
  have hc2 := hN.two_le_c
  have hsdiff : (G.neighborFinset v \ C).card = k + 1 - c := by
    have := hC.card_neighborFinset_sdiff_eq hN.isEdgeRegularWith hv
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hsdiff]; omega : 0 < (G.neighborFinset v \ C).card)
  rw [Finset.mem_sdiff, mem_neighborFinset] at hx
  have hinterC : G.neighborFinset x ∩ C = {v} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hC.card_neighborFinset_inter_eq hx.2)
    have hv_mem : v ∈ G.neighborFinset x ∩ C :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G x v).mpr hx.1.symm, hv⟩
    rw [hw, Finset.mem_singleton] at hv_mem
    rwa [← hv_mem] at hw
  have hsub : G.neighborFinset x ∩ G.neighborFinset v ⊆ (G.neighborFinset v \ C).erase x := by
    intro z hz
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    refine Finset.mem_erase.mpr ⟨hz.1.ne.symm, Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G v z).mpr hz.2, fun hzC ↦ ?_⟩⟩
    have hzv : z ∈ ({v} : Finset V) :=
      hinterC ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hz.1, hzC⟩
    rw [Finset.mem_singleton] at hzv
    exact hz.2.ne hzv.symm
  have hcard := Finset.card_le_card hsub
  rw [hN.isEdgeRegularWith.card_neighborFinset_inter_eq hx.1.symm,
    Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v x).mpr hx.1, hx.2⟩),
    hsdiff, hl] at hcard
  omega

/-- For any Neumaier graph with nexus `a = 1`, `l = c - 2`, `c - 2 < k + 1 - c`, and
`2 * c < k + 3`. -/
theorem remark_3_1 (hN : IsNeumaierWith G n k l 1 c) :
    l = c - 2 ∧ c - 2 < k + 1 - c ∧ 2 * c < k + 3 := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  have hl : l = c - 2 := by
    simpa using hC.edge_common_eq_of_eq_one_of_ne_top hN.isEdgeRegularWith rfl hN.ne_top
  have hle := remark_3_1_le hN
  have hc2 := hN.two_le_c
  exact ⟨hl, by omega, by omega⟩

omit [DecidableEq V] in
/-- Every `(n, k, 1)`-edge-regular graph has even valency `k`. -/
theorem remark_3_2_even_of_l_eq_one (hG : G.IsEdgeRegularWith n k 1) : Even k := by
  classical
  obtain ⟨x⟩ := hG.nonempty
  let N : Finset V := G.neighborFinset x
  have hsum : ∑ y ∈ N, (G.neighborFinset y ∩ N).card = k := by
    have hcongr : ∑ y ∈ N, (G.neighborFinset y ∩ N).card = ∑ _y ∈ N, 1 :=
      Finset.sum_congr rfl fun y hy ↦
        hG.card_neighborFinset_inter_eq ((mem_neighborFinset G x y).mp hy).symm
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, hG.card_neighborFinset_eq x]
  have hdeg : ∀ y : (N : Set V), (G.induce (N : Set V)).degree y =
      (G.neighborFinset y.1 ∩ N).card := by
    intro y
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    · rw [mem_neighborFinset, induce_adj] at hz
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G y.1 z.1).mpr hz, z.2⟩
    · rw [Finset.mem_inter, mem_neighborFinset] at hz
      exact ⟨⟨z, hz.2⟩, (mem_neighborFinset _ y ⟨z, hz.2⟩).mpr hz.1, rfl⟩
  have hhs := (G.induce (N : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hhs
  have hcoe : ∑ y : (N : Set V), (G.neighborFinset y.1 ∩ N).card =
      ∑ y ∈ N, (G.neighborFinset y ∩ N).card := by
    simpa [Finset.coe_sort_coe] using Finset.sum_coe_sort N (fun y ↦ (G.neighborFinset y ∩ N).card)
  rw [hcoe, hsum] at hhs
  exact ⟨(G.induce (N : Set V)).edgeFinset.card, by omega⟩

/-- Every Neumaier graph with parameters `(n, k, l; 1, 3)` satisfies `l = 1` and `Even k`. -/
theorem remark_3_2 (hN : IsNeumaierWith G n k l 1 3) : l = 1 ∧ Even k := by
  have hl : l = 1 := (remark_3_1 hN).1
  exact ⟨hl, remark_3_2_even_of_l_eq_one (hl ▸ hN.isEdgeRegularWith)⟩

private def completeBipartiteFinTwoIsoCycleFour :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun
        | Sum.inl 0 => 0
        | Sum.inr 0 => 1
        | Sum.inl 1 => 2
        | Sum.inr 1 => 3
      invFun := fun
        | 0 => Sum.inl 0
        | 1 => Sum.inr 0
        | 2 => Sum.inl 1
        | 3 => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only <;> rw [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- Any Neumaier graph with `k ≤ c` has parameters `(4, 2, 0; 1, 2)` and is isomorphic to the
$4$-cycle `cycleGraph 4`. -/
theorem IsNeumaierWith.of_k_le_c (hN : IsNeumaierWith G n k l a c) (hkc : k ≤ c) :
    n = 4 ∧ k = 2 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧ Nonempty (G ≃g cycleGraph 4) := by
  have hc : c = k := le_antisymm hN.c_le_k hkc
  have hk2 : 2 ≤ k := hN.two_le_k
  have hl : l = k - 2 := by have := hN.sub_two_le_l; have := hN.l_add_one_lt_k; omega
  have hcnt := hN.counting
  have heq2 := Papers.arxiv_2308_11572.eq_3_2 hN
  rw [hc, show k + 1 - k = 1 by omega, mul_one] at hcnt
  rw [hc, hl, show k - (k - 2) - 1 = 1 by omega, mul_one] at heq2
  have hkn : k + 1 < n := hN.k_add_one_lt_n
  have hnk : n - k = (n - k - 1) + 1 := by omega
  rw [hnk, add_mul, one_mul, ← heq2] at hcnt
  have ha : a = 1 := by omega
  have hrem := remark_3_1 (ha ▸ hN)
  have hk_eq : k = 2 := by omega
  have hc_eq : c = 2 := hc.trans hk_eq
  have hl_eq : l = 0 := by omega
  have hn_eq : n = 4 := by rw [ha, mul_one, hk_eq] at heq2; omega
  have hN' : IsNeumaierWith G 4 2 0 1 2 := by rwa [hn_eq, hk_eq, hl_eq, ha, hc_eq] at hN
  obtain ⟨_, _, _, ⟨φ⟩⟩ := hN'.of_c_eq_two
  exact ⟨hn_eq, hk_eq, hl_eq, ha, hc_eq, ⟨φ.trans completeBipartiteFinTwoIsoCycleFour⟩⟩

end NeumaierEquations

/-! ### 2. Neighborhood Partition Around `1 ∈ C` in a Neumaier Cayley Graph -/

section CayleyNeighborhoodStructure

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S C : Finset G}
  [DecidableRel (rightCayley (S : Set G)).Adj] {n k l a c : ℕ}

omit [DecidableEq G] in
/-- When `1 ∉ S` and `S` is inverse-closed, the neighbor finset of `1` in
`rightCayley (S : Set G)` is `S`. -/
theorem rightCayley_neighborFinset_one (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    (rightCayley (S : Set G)).neighborFinset 1 = S := by
  ext x
  rw [mem_neighborFinset, rightCayley_adj_iff_mem h1 hS, one_mul]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hS x hx⟩
  simpa using hS x⁻¹ hx

/-- In a Neumaier Cayley graph with `1 ∉ S` and `S` inverse-closed, `S.card = k`. -/
theorem card_eq_deg_of_isNeumaierWith
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) : S.card = k := by
  rw [← rightCayley_neighborFinset_one h1 hS]
  exact hN.isEdgeRegularWith.card_neighborFinset_eq 1

/-- If `C` is a regular clique containing `1`, then `C.erase 1 ⊆ S`. -/
theorem erase_one_subset_connection
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    C.erase 1 ⊆ S := by
  intro x hx
  rw [Finset.mem_erase] at hx
  rw [← rightCayley_neighborFinset_one h1 hS, mem_neighborFinset]
  exact hC.isClique h1C hx.2 hx.1.symm

/-- If `C` is a regular clique containing `1`, then `C ⊆ insert 1 S`. -/
theorem subset_insert_one_connection
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    C ⊆ insert 1 S := by
  intro x hx
  by_cases hx1 : x = 1
  · exact hx1 ▸ Finset.mem_insert_self 1 S
  · exact Finset.mem_insert_of_mem
      (erase_one_subset_connection h1 hS hC h1C (Finset.mem_erase.mpr ⟨hx1, hx⟩))

omit [Fintype G] in
/-- `C.erase 1` and `S \ C` are disjoint. -/
theorem disjoint_erase_one_sdiff (C S : Finset G) : Disjoint (C.erase 1) (S \ C) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_erase.mp hx₁).2

/-- When `1 ∈ C` and `C.erase 1 ⊆ S`, `S` partitions as `C.erase 1 ∪ (S \ C)`. -/
theorem erase_one_union_sdiff_eq
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    C.erase 1 ∪ (S \ C) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨hx1, hxC⟩ | ⟨hxS, _⟩)
    · exact erase_one_subset_connection h1 hS hC h1C (Finset.mem_erase.mpr ⟨hx1, hxC⟩)
    · exact hxS
  · by_cases hxC : x ∈ C
    · exact Or.inl ⟨fun h ↦ h1 (h ▸ hx), hxC⟩
    · exact Or.inr ⟨hx, hxC⟩

/-- Cardinality of `C.erase 1` is `c - 1`. -/
theorem card_erase_one_eq
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    (C.erase 1).card = c - 1 := by
  rw [Finset.card_erase_of_mem h1C, hC.card_eq]

/-- Cardinality of `S \ C` is `k + 1 - c`. -/
theorem card_sdiff_clique_eq
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    (S \ C).card = k + 1 - c := by
  have h1S : (1 : G) ∉ C.erase 1 := Finset.notMem_erase 1 C
  have hsub : C.erase 1 ⊆ S := erase_one_subset_connection h1 hS hC h1C
  have hinter : S ∩ C = C.erase 1 := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    refine ⟨fun ⟨hxS, hxC⟩ ↦ ⟨fun hx1 ↦ h1 (hx1 ▸ hxS), hxC⟩,
      fun hx ↦ ⟨hsub (Finset.mem_erase.mpr hx), hx.2⟩⟩
  have hadd := Finset.card_inter_add_card_sdiff S C
  rw [hinter, card_erase_one_eq hC h1C, card_eq_deg_of_isNeumaierWith hN h1 hS] at hadd
  have hck := hN.c_le_k
  have hc1 := hN.c_pos
  omega

/-- Cardinality of `Finset.univ \ insert 1 S` is `n - k - 1`. -/
theorem card_univ_sdiff_insert_one_eq
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    (Finset.univ \ insert 1 S).card = n - k - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN.card_eq,
    Finset.card_insert_of_notMem h1, card_eq_deg_of_isNeumaierWith hN h1 hS]
  omega

/-- Every vertex `x ∈ C.erase 1` has `c - 2` neighbors in `C.erase 1`. -/
theorem card_neighborFinset_inter_erase_one_of_mem_clique
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    {x : G} (hx : x ∈ C.erase 1) :
    ((rightCayley (S : Set G)).neighborFinset x ∩ C.erase 1).card = c - 2 := by
  have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
  have hxC : x ∈ C := (Finset.mem_erase.mp hx).2
  have heq : (rightCayley (S : Set G)).neighborFinset x ∩ C.erase 1 =
      (C.erase x).erase 1 := by
    ext y
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
    refine ⟨fun ⟨hxy, hy1, hyC⟩ ↦ ⟨hy1, hxy.ne.symm, hyC⟩,
      fun ⟨hy1, hyx, hyC⟩ ↦ ⟨hC.isClique hxC hyC hyx.symm, hy1, hyC⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx1.symm, h1C⟩),
    Finset.card_erase_of_mem hxC, hC.card_eq]
  omega

/-- Every vertex `x ∈ C.erase 1` has `l + 2 - c` neighbors in `S \ C`. -/
theorem card_neighborFinset_inter_sdiff_of_mem_clique
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    {x : G} (hx : x ∈ C.erase 1) :
    ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = l + 2 - c := by
  have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
  have hxC : x ∈ C := (Finset.mem_erase.mp hx).2
  have heq : (rightCayley (S : Set G)).neighborFinset x ∩ (S \ C) =
      ((rightCayley (S : Set G)).neighborFinset 1 ∩
        (rightCayley (S : Set G)).neighborFinset x) \ C := by
    rw [rightCayley_neighborFinset_one h1 hS]
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [heq]
  exact hC.card_commonNeighbors_sdiff_eq hN.isEdgeRegularWith h1C hxC hx1.symm

/-- Every vertex `x ∈ S` has `k - l - 1` neighbors in `Finset.univ \ insert 1 S`. -/
theorem card_neighborFinset_inter_compl_of_mem
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    {x : G} (hx : x ∈ S) :
    ((rightCayley (S : Set G)).neighborFinset x ∩ (Finset.univ \ insert 1 S)).card =
      k - l - 1 := by
  let Gc := rightCayley (S : Set G)
  have h1x : Gc.Adj 1 x :=
    (mem_neighborFinset Gc 1 x).mp (rightCayley_neighborFinset_one h1 hS ▸ hx)
  have hinter : Gc.neighborFinset x ∩ insert 1 S =
      insert 1 (Gc.neighborFinset 1 ∩ Gc.neighborFinset x) := by
    rw [rightCayley_neighborFinset_one h1 hS]
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxy, rfl | hyS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyS, hxy⟩
    · rintro (rfl | ⟨hyS, hxy⟩)
      · exact ⟨h1x.symm, Or.inl rfl⟩
      · exact ⟨hxy, Or.inr hyS⟩
  have h1_not : (1 : G) ∉ Gc.neighborFinset 1 ∩ Gc.neighborFinset x := fun h ↦
    Gc.notMem_neighborFinset_self 1 (Finset.mem_inter.mp h).1
  have hinter_card : (Gc.neighborFinset x ∩ insert 1 S).card = l + 1 := by
    rw [hinter, Finset.card_insert_of_notMem h1_not,
      hN.isEdgeRegularWith.card_neighborFinset_inter_eq h1x]
  have hsdiff_eq : Gc.neighborFinset x ∩ (Finset.univ \ insert 1 S) =
      Gc.neighborFinset x \ insert 1 S := by
    ext y
    simp [and_comm]
  have hadd := Finset.card_inter_add_card_sdiff (Gc.neighborFinset x) (insert 1 S)
  rw [hinter_card, hN.isEdgeRegularWith.card_neighborFinset_eq x] at hadd
  rw [hsdiff_eq]
  omega

/-- Every vertex `x ∈ S \ C` has `a - 1` neighbors in `C.erase 1`. -/
theorem card_neighborFinset_inter_erase_one_of_mem_sdiff
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    {x : G} (hx : x ∈ S \ C) :
    ((rightCayley (S : Set G)).neighborFinset x ∩ C.erase 1).card = a - 1 := by
  let Gc := rightCayley (S : Set G)
  rw [Finset.mem_sdiff] at hx
  have h1x : Gc.Adj 1 x :=
    (mem_neighborFinset Gc 1 x).mp (rightCayley_neighborFinset_one h1 hS ▸ hx.1)
  have heq : Gc.neighborFinset x ∩ C.erase 1 = (Gc.neighborFinset x ∩ C).erase 1 := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  have hmem : (1 : G) ∈ Gc.neighborFinset x ∩ C :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset Gc x 1).mpr h1x.symm, h1C⟩
  rw [heq, Finset.card_erase_of_mem hmem, hC.card_neighborFinset_inter_eq hx.2]

/-- Every vertex `x ∈ S \ C` has `l + 1 - a` neighbors in `S \ C`. -/
theorem card_neighborFinset_inter_sdiff_of_mem_sdiff
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    {x : G} (hx : x ∈ S \ C) :
    ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = l + 1 - a := by
  let Gc := rightCayley (S : Set G)
  have h1x : Gc.Adj 1 x :=
    (mem_neighborFinset Gc 1 x).mp
      (rightCayley_neighborFinset_one h1 hS ▸ (Finset.mem_sdiff.mp hx).1)
  have hsplit : Gc.neighborFinset x ∩ S =
      (Gc.neighborFinset x ∩ C.erase 1) ∪ (Gc.neighborFinset x ∩ (S \ C)) := by
    rw [← Finset.inter_union_distrib_left, erase_one_union_sdiff_eq h1 hS hC h1C]
  have hdis : Disjoint (Gc.neighborFinset x ∩ C.erase 1) (Gc.neighborFinset x ∩ (S \ C)) :=
    (disjoint_erase_one_sdiff C S).mono Finset.inter_subset_right Finset.inter_subset_right
  have hS_card : (Gc.neighborFinset x ∩ S).card = l := by
    rw [← rightCayley_neighborFinset_one h1 hS, Finset.inter_comm]
    exact hN.isEdgeRegularWith.card_neighborFinset_inter_eq h1x
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdis, hS_card,
    card_neighborFinset_inter_erase_one_of_mem_sdiff h1 hS hC h1C hx] at hcard
  dsimp only [Gc] at hcard
  have ha1 := hN.a_pos
  have hal := hN.a_le_l_add_one
  omega

/-- Cayley specialization of `(k + 1 - c) * (a - 1) = (c - 1) * (l + 2 - c)`. -/
theorem cayley_eq_3_1 (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c) :
    (k + 1 - c) * (a - 1) = (c - 1) * (l + 2 - c) :=
  eq_3_1 hN

/-- Cayley specialization of `(c - 1) * (k - l - 1) = (n - k - 1) * a`. -/
theorem cayley_eq_3_2 (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c) :
    (c - 1) * (k - l - 1) = (n - k - 1) * a :=
  eq_3_2 hN

/-- For every `x ∉ insert 1 S`, the common neighbors of `1` and `x` in
`rightCayley (S : Set G)` partition into `a` vertices in `C` and the neighbors of `x` in
`S \ C`. -/
theorem card_commonNeighbors_one_of_notMem_insert
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    {x : G} (hx : x ∉ insert 1 S) :
    Fintype.card ((rightCayley (S : Set G)).commonNeighbors 1 x) =
      a + ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card := by
  let Gc := rightCayley (S : Set G)
  have hxS : x ∉ S := fun h ↦ hx (Finset.mem_insert_of_mem h)
  have hxC : x ∉ C := fun h ↦ hx (subset_insert_one_connection h1 hS hC h1C h)
  have hna : ¬ Gc.Adj x 1 := fun hadj ↦
    hxS (rightCayley_neighborFinset_one h1 hS ▸ (mem_neighborFinset Gc 1 x).mpr hadj.symm)
  have hinterC : Gc.neighborFinset x ∩ C.erase 1 = Gc.neighborFinset x ∩ C := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun ⟨hxy, _, hyC⟩ ↦ ⟨hxy, hyC⟩, fun ⟨hxy, hyC⟩ ↦ ⟨hxy, ?_, hyC⟩⟩
    rintro rfl
    exact hna hxy
  have hsplit : Gc.neighborFinset 1 ∩ Gc.neighborFinset x =
      (Gc.neighborFinset x ∩ C.erase 1) ∪ (Gc.neighborFinset x ∩ (S \ C)) := by
    rw [rightCayley_neighborFinset_one h1 hS, Finset.inter_comm S,
      ← Finset.inter_union_distrib_left, erase_one_union_sdiff_eq h1 hS hC h1C]
  have hdis : Disjoint (Gc.neighborFinset x ∩ C.erase 1) (Gc.neighborFinset x ∩ (S \ C)) :=
    (disjoint_erase_one_sdiff C S).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Gc.card_neighborFinset_inter_eq_card_commonNeighbors, hsplit,
    Finset.card_union_of_disjoint hdis, hinterC, hC.card_neighborFinset_inter_eq hxC]

end CayleyNeighborhoodStructure

/-! ### 3. Strong Regularity Characterization, Edge Lower Bound, and Special Cases -/

section StrongRegularityAndEdges

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S C : Finset G}
  [DecidableRel (rightCayley (S : Set G)).Adj] {n k l a c : ℕ}

/-- Explicit parameter form of the strong-regularity characterization for a Neumaier Cayley graph:
`rightCayley (S : Set G)` is strongly regular with parameters `(n, k, l, a + b)` iff every
vertex outside `insert 1 S` has exactly `b` neighbors in `S \ C`. -/
theorem theorem_3_1_isSRGWith_add
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    (b : ℕ) :
    (rightCayley (S : Set G)).IsSRGWith n k l (a + b) ↔
      ∀ x ∉ insert (1 : G) S,
        ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = b := by
  let Gc := rightCayley (S : Set G)
  rw [hN.isEdgeRegularWith.isSRGWith_iff]
  refine ⟨fun hSRG x hx ↦ ?_, fun hb u v huv hna ↦ ?_⟩
  · have hx1 : x ≠ 1 := fun h ↦ hx (h ▸ Finset.mem_insert_self 1 S)
    have hna1x : ¬ Gc.Adj 1 x := fun hadj ↦
      hx (Finset.mem_insert_of_mem
        (rightCayley_neighborFinset_one h1 hS ▸ (mem_neighborFinset Gc 1 x).mpr hadj))
    have heq := hSRG hx1.symm hna1x
    rw [card_commonNeighbors_one_of_notMem_insert h1 hS hC h1C hx] at heq
    omega
  · let φ := rightCayleyMulRightIso (S : Set G) u⁻¹
    have h1v : 1 ≠ v * u⁻¹ := fun h ↦
      huv (mul_right_cancel (b := u⁻¹) (by rw [mul_inv_cancel, ← h])).symm
    have hna' : ¬ Gc.Adj 1 (v * u⁻¹) := by
      have hφ : Gc.Adj (φ u) (φ v) ↔ Gc.Adj u v := φ.map_rel_iff
      simpa [φ, mul_inv_cancel] using hna ∘ hφ.mp
    have hv_not : v * u⁻¹ ∉ insert 1 S := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact h1v h.symm
      · apply hna'
        rw [← mem_neighborFinset, rightCayley_neighborFinset_one h1 hS]
        exact h
    rw [← φ.card_commonNeighbors_eq u v]
    simp only [φ, rightCayleyMulRightIso_apply, mul_inv_cancel]
    rw [card_commonNeighbors_one_of_notMem_insert h1 hS hC h1C hv_not, hb _ hv_not]

/-- Explicit `μ`-form of the strong-regularity characterization for a Neumaier Cayley graph:
`rightCayley (S : Set G)` is strongly regular with parameters `(n, k, l, μ)` iff `a ≤ μ` and
every vertex outside `insert 1 S` has `μ - a` neighbors in `S \ C`. -/
theorem theorem_3_1_isSRGWith
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C)
    (μ : ℕ) :
    (rightCayley (S : Set G)).IsSRGWith n k l μ ↔
      a ≤ μ ∧ ∀ x ∉ insert (1 : G) S,
        ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = μ - a := by
  refine ⟨fun hSRG ↦ ?_, fun ⟨haμ, hb⟩ ↦ ?_⟩
  · have haμ := corollary_3_2_a_le hN hSRG
    have hμeq : μ = a + (μ - a) := (Nat.add_sub_cancel' haμ).symm
    exact ⟨haμ, (theorem_3_1_isSRGWith_add hN h1 hS hC h1C (μ - a)).mp (hμeq ▸ hSRG)⟩
  · have hSRG := (theorem_3_1_isSRGWith_add hN h1 hS hC h1C (μ - a)).mpr hb
    rwa [Nat.add_sub_cancel' haμ] at hSRG

/-- Characterization of strongly regular Neumaier Cayley graphs: a Neumaier Cayley graph
`rightCayley (S : Set G)` with regular clique `C` containing `1` is strongly regular iff
every vertex outside `insert 1 S` has the same number of neighbors in `S \ C`. -/
theorem theorem_3_1
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    (rightCayley (S : Set G)).IsStronglyRegular ↔
      ∃ b : ℕ, ∀ x ∉ insert (1 : G) S,
        ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = b := by
  rw [hN.isStronglyRegular_iff_exists_isSRGWith]
  refine ⟨fun ⟨μ, hSRG⟩ ↦ ⟨μ - a, ((theorem_3_1_isSRGWith hN h1 hS hC h1C μ).mp hSRG).2⟩,
    fun ⟨b, hb⟩ ↦ ⟨a + b, (theorem_3_1_isSRGWith_add hN h1 hS hC h1C b).mpr hb⟩⟩

/-- Cayley specialization of the strongly regular Neumaier counting identity
`(k + 1 - c) * (k - l - 1) = (n - k - 1) * (μ - a)`. -/
theorem cayley_corollary_3_2
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    {μ : ℕ} (hSRG : (rightCayley (S : Set G)).IsSRGWith n k l μ) :
    (k + 1 - c) * (k - l - 1) = (n - k - 1) * (μ - a) :=
  corollary_3_2 hN hSRG

/-- Cayley nexus-`1` structure: for `a = 1`, the induced subgraph on `S \ C` is `(c - 2)`-regular,
`l = c - 2`, and `2 * c < k + 3`. -/
theorem cayley_remark_3_1
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l 1 c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c 1) (h1C : (1 : G) ∈ C) :
    (∀ x ∈ S \ C, ((rightCayley (S : Set G)).neighborFinset x ∩ (S \ C)).card = c - 2) ∧
      l = c - 2 ∧ 2 * c < k + 3 := by
  obtain ⟨hl, _, hlt⟩ := remark_3_1 hN
  refine ⟨fun x hx ↦ ?_, hl, hlt⟩
  rw [card_neighborFinset_inter_sdiff_of_mem_sdiff hN h1 hS hC h1C hx, hl]
  have := hN.two_le_c
  omega

private lemma even_clique_pred_mul (c : ℕ) : Even ((c - 1) * (c - 2)) := by
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    cases m with
    | zero => simp
    | succ m =>
      refine ⟨(2 * m + 1) * m, ?_⟩
      have h1 : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : m + 1 + (m + 1) - 2 = 2 * m := by omega
      rw [h1, h2]
      ring
  · subst hm
    cases m with
    | zero => simp
    | succ m =>
      refine ⟨(m + 1) * (2 * m + 1), ?_⟩
      change (2 * (m + 1) + 1 - 1) * (2 * (m + 1) + 1 - 2) =
        (m + 1) * (2 * m + 1) + (m + 1) * (2 * m + 1)
      have h1 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
      have h2 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      rw [h1, h2]
      ring

/-- In any `(n, k, l; a, c)`-Neumaier Cayley graph, `(k + 1 - c) * (l + 1 - a)` is even (by the
handshaking lemma on the induced subgraph on `S \ C`). -/
theorem even_sdiff_mul
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    Even ((k + 1 - c) * (l + 1 - a)) := by
  obtain ⟨C, hC, h1C⟩ := hN.exists_regularClique_one_mem
  let Gc := rightCayley (S : Set G)
  let A : Finset G := S \ C
  have hsum : ∑ x ∈ A, (Gc.neighborFinset x ∩ A).card = (k + 1 - c) * (l + 1 - a) := by
    have hcongr : ∑ x ∈ A, (Gc.neighborFinset x ∩ A).card = ∑ _x ∈ A, (l + 1 - a) :=
      Finset.sum_congr rfl fun x hx ↦
        card_neighborFinset_inter_sdiff_of_mem_sdiff hN h1 hS hC h1C hx
    rw [hcongr, Finset.sum_const, smul_eq_mul, card_sdiff_clique_eq hN h1 hS hC h1C]
  have hdeg : ∀ x : (A : Set G), (Gc.induce (A : Set G)).degree x =
      (Gc.neighborFinset x.1 ∩ A).card := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    · rw [mem_neighborFinset, induce_adj] at hz
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset Gc x.1 z.1).mpr hz, z.2⟩
    · rw [Finset.mem_inter, mem_neighborFinset] at hz
      exact ⟨⟨z, hz.2⟩, (mem_neighborFinset _ x ⟨z, hz.2⟩).mpr hz.1, rfl⟩
  have hhs := (Gc.induce (A : Set G)).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hhs
  have hcoe : ∑ x : (A : Set G), (Gc.neighborFinset x.1 ∩ A).card =
      ∑ x ∈ A, (Gc.neighborFinset x ∩ A).card := by
    simpa [Finset.coe_sort_coe] using Finset.sum_coe_sort A (fun x ↦ (Gc.neighborFinset x ∩ A).card)
  rw [hcoe, hsum] at hhs
  exact ⟨(Gc.induce (A : Set G)).edgeFinset.card, by omega⟩

private lemma card_neighborFinset_inter_partition_of_mem
    (Gc : SimpleGraph G) [DecidableRel Gc.Adj] {S C : Finset G}
    (h1 : (1 : G) ∉ S) (hdis : Disjoint (C.erase 1) (S \ C))
    (hunion : C.erase 1 ∪ (S \ C) = S) (x : G) :
    (Gc.neighborFinset x).card =
      (Gc.neighborFinset x ∩ {1}).card +
        (Gc.neighborFinset x ∩ C.erase 1).card +
        (Gc.neighborFinset x ∩ (S \ C)).card +
        (Gc.neighborFinset x ∩ (Finset.univ \ insert 1 S)).card := by
  let U := Finset.univ \ insert 1 S
  have hdis1 : Disjoint (C.erase 1) {1} :=
    Finset.disjoint_singleton_right.mpr (Finset.notMem_erase 1 C)
  have hdis2 : Disjoint (S \ C) {1} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ h1 (Finset.mem_sdiff.mp h).1
  have hdis_SU : Disjoint S U :=
    Finset.disjoint_left.mpr fun z hzS hzU ↦
      (Finset.mem_sdiff.mp hzU).2 (Finset.mem_insert_of_mem hzS)
  have hdis_1U : Disjoint {1} U :=
    Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self 1 S)
  have hcov : ({1} : Finset G) ∪ C.erase 1 ∪ (S \ C) ∪ U = Finset.univ := by
    rw [Finset.union_assoc {1}, hunion, Finset.union_assoc {1}]
    ext z
    simp only [U, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, true_and]
    tauto
  have hsplit : Gc.neighborFinset x =
      (Gc.neighborFinset x ∩ {1}) ∪
        (Gc.neighborFinset x ∩ C.erase 1) ∪
        (Gc.neighborFinset x ∩ (S \ C)) ∪
        (Gc.neighborFinset x ∩ U) := by
    conv_lhs =>
      rw [← Finset.inter_univ (Gc.neighborFinset x), ← hcov,
        Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.inter_union_distrib_left]
  have hdA : Disjoint (Gc.neighborFinset x ∩ {1}) (Gc.neighborFinset x ∩ C.erase 1) :=
    hdis1.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdB : Disjoint (Gc.neighborFinset x ∩ {1} ∪ Gc.neighborFinset x ∩ C.erase 1)
      (Gc.neighborFinset x ∩ (S \ C)) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdis2.symm.mono Finset.inter_subset_right Finset.inter_subset_right
    · exact hdis.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdC : Disjoint
      (Gc.neighborFinset x ∩ {1} ∪ Gc.neighborFinset x ∩ C.erase 1 ∪
        Gc.neighborFinset x ∩ (S \ C))
      (Gc.neighborFinset x ∩ U) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hdis_1U.mono Finset.inter_subset_right Finset.inter_subset_right
    · exact (hdis_SU.mono_left (hunion ▸ Finset.subset_union_left)).mono
        Finset.inter_subset_right Finset.inter_subset_right
    · exact (hdis_SU.mono_left Finset.sdiff_subset).mono
        Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hsplit]
  rw [Finset.card_union_of_disjoint hdC, Finset.card_union_of_disjoint hdB,
    Finset.card_union_of_disjoint hdA]

omit [Group G] in
private lemma sum_card_inter_bipartite (Gc : SimpleGraph G) [DecidableRel Gc.Adj]
    (A B : Finset G) :
    ∑ x ∈ A, (Gc.neighborFinset x ∩ B).card = ∑ y ∈ B, (Gc.neighborFinset y ∩ A).card := by
  have hfilt : ∀ (x : G) (T : Finset G), Gc.neighborFinset x ∩ T = T.filter (Gc.Adj x) := by
    intro x T
    ext y
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, and_comm]
  have hL : ∑ x ∈ A, (Gc.neighborFinset x ∩ B).card =
      ∑ x ∈ A, ∑ y ∈ B, if Gc.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hfilt, Finset.card_filter]
  have hR : ∑ y ∈ B, (Gc.neighborFinset y ∩ A).card =
      ∑ y ∈ B, ∑ x ∈ A, if Gc.Adj y x then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hfilt, Finset.card_filter]
  rw [hL, hR, Finset.sum_comm]
  simp_rw [Gc.adj_comm]

/-- Exact edge-sum decomposition around a regular clique `C` containing `1` in a Neumaier Cayley
graph. -/
theorem twice_card_edgeFinset_eq
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hC : (rightCayley (S : Set G)).IsRegularCliqueWith C c a) (h1C : (1 : G) ∈ C) :
    2 * (rightCayley (S : Set G)).edgeFinset.card =
      2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
        (k + 1 - c) * (l + 1 - a) + (c - 1) * (c - 2) +
        ∑ x ∈ Finset.univ \ insert 1 S,
          ((rightCayley (S : Set G)).neighborFinset x ∩
            (Finset.univ \ insert 1 S)).card := by
  let Gc := rightCayley (S : Set G)
  let U : Finset G := Finset.univ \ insert 1 S
  have hhs : 2 * Gc.edgeFinset.card = ∑ x : G, (Gc.neighborFinset x).card := by
    rw [← Gc.sum_degrees_eq_twice_card_edges]
    simp only [card_neighborFinset_eq_degree]
  have hsplit_univ : ∑ x : G, (Gc.neighborFinset x).card =
      (Gc.neighborFinset 1).card +
        ∑ x ∈ C.erase 1, (Gc.neighborFinset x).card +
        ∑ x ∈ S \ C, (Gc.neighborFinset x).card +
        ∑ x ∈ U, (Gc.neighborFinset x).card := by
    have hsum1 : ∑ x : G, (Gc.neighborFinset x).card =
        ∑ x ∈ insert 1 S, (Gc.neighborFinset x).card + ∑ x ∈ U, (Gc.neighborFinset x).card := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (insert 1 S)), add_comm]
    have hsum2 : ∑ x ∈ insert 1 S, (Gc.neighborFinset x).card =
        (Gc.neighborFinset 1).card + ∑ x ∈ S, (Gc.neighborFinset x).card :=
      Finset.sum_insert h1
    have hsum3 : ∑ x ∈ S, (Gc.neighborFinset x).card =
        ∑ x ∈ C.erase 1, (Gc.neighborFinset x).card + ∑ x ∈ S \ C, (Gc.neighborFinset x).card := by
      rw [← Finset.sum_union (disjoint_erase_one_sdiff C S),
        erase_one_union_sdiff_eq h1 hS hC h1C]
    rw [hsum1, hsum2, hsum3]
    omega
  have hdis := disjoint_erase_one_sdiff C S
  have hunion := erase_one_union_sdiff_eq h1 hS hC h1C
  have hsum_C : ∑ x ∈ C.erase 1, (Gc.neighborFinset x).card =
      (c - 1) * (1 + (c - 2) + (l + 2 - c) + (k - l - 1)) := by
    have hcongr : ∑ x ∈ C.erase 1, (Gc.neighborFinset x).card =
        ∑ _x ∈ C.erase 1, (1 + (c - 2) + (l + 2 - c) + (k - l - 1)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [card_neighborFinset_inter_partition_of_mem Gc h1 hdis hunion x]
      have h1_mem : (1 : G) ∈ Gc.neighborFinset x := by
        rw [mem_neighborFinset]
        exact (hC.isClique (Finset.mem_erase.mp hx).2 h1C (Finset.mem_erase.mp hx).1)
      have hsing : Gc.neighborFinset x ∩ {1} = {1} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h1_mem)
      have hxS : x ∈ S := erase_one_subset_connection h1 hS hC h1C hx
      rw [hsing, Finset.card_singleton,
        card_neighborFinset_inter_erase_one_of_mem_clique hC h1C hx,
        card_neighborFinset_inter_sdiff_of_mem_clique hN h1 hS hC h1C hx,
        card_neighborFinset_inter_compl_of_mem hN h1 hS hxS]
    rw [hcongr, Finset.sum_const, smul_eq_mul, card_erase_one_eq hC h1C]
  have hsum_SC : ∑ x ∈ S \ C, (Gc.neighborFinset x).card =
      (k + 1 - c) * (1 + (a - 1) + (l + 1 - a) + (k - l - 1)) := by
    have hcongr : ∑ x ∈ S \ C, (Gc.neighborFinset x).card =
        ∑ _x ∈ S \ C, (1 + (a - 1) + (l + 1 - a) + (k - l - 1)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [card_neighborFinset_inter_partition_of_mem Gc h1 hdis hunion x]
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have h1_mem : (1 : G) ∈ Gc.neighborFinset x := by
        rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset,
          rightCayley_neighborFinset_one h1 hS]
        exact hxS
      have hsing : Gc.neighborFinset x ∩ {1} = {1} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h1_mem)
      rw [hsing, Finset.card_singleton,
        card_neighborFinset_inter_erase_one_of_mem_sdiff h1 hS hC h1C hx,
        card_neighborFinset_inter_sdiff_of_mem_sdiff hN h1 hS hC h1C hx,
        card_neighborFinset_inter_compl_of_mem hN h1 hS hxS]
    rw [hcongr, Finset.sum_const, smul_eq_mul, card_sdiff_clique_eq hN h1 hS hC h1C]
  have hsum_U : ∑ x ∈ U, (Gc.neighborFinset x).card =
      k * (k - l - 1) + ∑ x ∈ U, (Gc.neighborFinset x ∩ U).card := by
    have hcongr : ∑ x ∈ U, (Gc.neighborFinset x).card =
        ∑ x ∈ U, ((Gc.neighborFinset x ∩ S).card + (Gc.neighborFinset x ∩ U).card) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [card_neighborFinset_inter_partition_of_mem Gc h1 hdis hunion x]
      have h1_not : (1 : G) ∉ Gc.neighborFinset x := fun h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem
          (rightCayley_neighborFinset_one h1 hS ▸ (mem_neighborFinset Gc 1 x).mpr
            ((mem_neighborFinset Gc x 1).mp h).symm))
      have h1_emp : Gc.neighborFinset x ∩ {1} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr h1_not)
      have hS_split : Gc.neighborFinset x ∩ S =
          (Gc.neighborFinset x ∩ C.erase 1) ∪ (Gc.neighborFinset x ∩ (S \ C)) := by
        rw [← Finset.inter_union_distrib_left, hunion]
      have hS_dis : Disjoint (Gc.neighborFinset x ∩ C.erase 1) (Gc.neighborFinset x ∩ (S \ C)) :=
        hdis.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hS_split, Finset.card_union_of_disjoint hS_dis, h1_emp, Finset.card_empty, zero_add]
    rw [hcongr, Finset.sum_add_distrib, sum_card_inter_bipartite Gc U S]
    have hSU : ∑ y ∈ S, (Gc.neighborFinset y ∩ U).card = k * (k - l - 1) := by
      have hc : ∑ y ∈ S, (Gc.neighborFinset y ∩ U).card = ∑ _y ∈ S, (k - l - 1) :=
        Finset.sum_congr rfl fun y hy ↦ card_neighborFinset_inter_compl_of_mem hN h1 hS hy
      rw [hc, Finset.sum_const, smul_eq_mul, card_eq_deg_of_isNeumaierWith hN h1 hS]
    rw [hSU]
  have h1deg : (Gc.neighborFinset 1).card = k := hN.isEdgeRegularWith.card_neighborFinset_eq 1
  have heq31 := eq_3_1 hN
  have hck := hN.c_le_k
  have hc1 := hN.c_pos
  have hlk := hN.l_add_one_lt_k
  rw [hhs, hsplit_univ, h1deg, hsum_C, hsum_SC, hsum_U]
  have h_one : (c - 1) * 1 + (k + 1 - c) * 1 = k := by omega
  have h_kl : (c - 1) * (k - l - 1) + (k + 1 - c) * (k - l - 1) = k * (k - l - 1) := by
    rw [← Nat.add_mul, show (c - 1) + (k + 1 - c) = k by omega]
  have h_k : k + k + k * (k - l - 1) + k * (k - l - 1) = 2 * k * (k - l) := by
    have hkl : 1 + (k - l - 1) = k - l := by omega
    calc k + k + k * (k - l - 1) + k * (k - l - 1)
        = 2 * (k * 1 + k * (k - l - 1)) := by ring
      _ = 2 * (k * (1 + (k - l - 1))) := by rw [← Nat.mul_add]
      _ = 2 * k * (k - l) := by rw [hkl, mul_assoc]
  calc k + (c - 1) * (1 + (c - 2) + (l + 2 - c) + (k - l - 1)) +
        (k + 1 - c) * (1 + (a - 1) + (l + 1 - a) + (k - l - 1)) +
        (k * (k - l - 1) + ∑ x ∈ U, (Gc.neighborFinset x ∩ U).card)
      = (k + ((c - 1) * 1 + (k + 1 - c) * 1) +
          ((c - 1) * (k - l - 1) + (k + 1 - c) * (k - l - 1)) + k * (k - l - 1)) +
          ((c - 1) * (l + 2 - c) + (k + 1 - c) * (a - 1)) +
          (k + 1 - c) * (l + 1 - a) + (c - 1) * (c - 2) +
          ∑ x ∈ U, (Gc.neighborFinset x ∩ U).card := by ring
    _ = 2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) + (k + 1 - c) * (l + 1 - a) +
          (c - 1) * (c - 2) + ∑ x ∈ U, (Gc.neighborFinset x ∩ U).card := by
        rw [h_one, h_kl, h_k, ← heq31, show (k + 1 - c) * (a - 1) + (k + 1 - c) * (a - 1) =
          2 * (k + 1 - c) * (a - 1) by ring]

/-- Twice-edge lower bound for a Neumaier Cayley graph. -/
theorem theorem_3_3_twice_bound
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) + (k + 1 - c) * (l + 1 - a) +
        (c - 1) * (c - 2) ≤
      2 * (rightCayley (S : Set G)).edgeFinset.card := by
  obtain ⟨C, hC, h1C⟩ := hN.exists_regularClique_one_mem
  rw [twice_card_edgeFinset_eq hN h1 hS hC h1C]
  exact Nat.le_add_right _ _

/-- Sharp edge lower bound for a Neumaier Cayley graph. -/
theorem theorem_3_3_bound
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    k * (k - l) + (k + 1 - c) * (a - 1) + ((k + 1 - c) * (l + 1 - a)) / 2 +
        ((c - 1) * (c - 2)) / 2 ≤
      (rightCayley (S : Set G)).edgeFinset.card := by
  have hdiv1 : 2 * (((k + 1 - c) * (l + 1 - a)) / 2) = (k + 1 - c) * (l + 1 - a) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_sdiff_mul hN h1 hS))
  have hdiv2 : 2 * (((c - 1) * (c - 2)) / 2) = (c - 1) * (c - 2) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_clique_pred_mul c))
  have h2 := theorem_3_3_twice_bound hN h1 hS
  have hmul2 : 2 * (k * (k - l) + (k + 1 - c) * (a - 1) +
      ((k + 1 - c) * (l + 1 - a)) / 2 + ((c - 1) * (c - 2)) / 2) ≤
      2 * (rightCayley (S : Set G)).edgeFinset.card := by
    calc 2 * (k * (k - l) + (k + 1 - c) * (a - 1) +
          ((k + 1 - c) * (l + 1 - a)) / 2 + ((c - 1) * (c - 2)) / 2)
        = 2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
            2 * (((k + 1 - c) * (l + 1 - a)) / 2) + 2 * (((c - 1) * (c - 2)) / 2) := by ring
      _ = 2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
            (k + 1 - c) * (l + 1 - a) + (c - 1) * (c - 2) := by rw [hdiv1, hdiv2]
      _ ≤ 2 * (rightCayley (S : Set G)).edgeFinset.card := h2
  omega

/-- Equality in the edge lower bound forces `rightCayley (S : Set G)` to be strongly regular
with parameters `(n, k, l, k)`. -/
theorem theorem_3_3_eq
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (heq : (rightCayley (S : Set G)).edgeFinset.card =
      k * (k - l) + (k + 1 - c) * (a - 1) + ((k + 1 - c) * (l + 1 - a)) / 2 +
        ((c - 1) * (c - 2)) / 2) :
    (rightCayley (S : Set G)).IsSRGWith n k l k := by
  let Gc := rightCayley (S : Set G)
  let U : Finset G := Finset.univ \ insert 1 S
  obtain ⟨C, hC, h1C⟩ := hN.exists_regularClique_one_mem
  have hdiv1 : 2 * (((k + 1 - c) * (l + 1 - a)) / 2) = (k + 1 - c) * (l + 1 - a) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_sdiff_mul hN h1 hS))
  have hdiv2 : 2 * (((c - 1) * (c - 2)) / 2) = (c - 1) * (c - 2) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_clique_pred_mul c))
  have htwice := twice_card_edgeFinset_eq hN h1 hS hC h1C
  have h2eq : 2 * Gc.edgeFinset.card =
      2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
        (k + 1 - c) * (l + 1 - a) + (c - 1) * (c - 2) := by
    calc 2 * Gc.edgeFinset.card
        = 2 * (k * (k - l) + (k + 1 - c) * (a - 1) +
            ((k + 1 - c) * (l + 1 - a)) / 2 + ((c - 1) * (c - 2)) / 2) := by rw [heq]
      _ = 2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
            2 * (((k + 1 - c) * (l + 1 - a)) / 2) + 2 * (((c - 1) * (c - 2)) / 2) := by ring
      _ = 2 * k * (k - l) + 2 * (k + 1 - c) * (a - 1) +
            (k + 1 - c) * (l + 1 - a) + (c - 1) * (c - 2) := by rw [hdiv1, hdiv2]
  have hsum0 : ∑ x ∈ U, (Gc.neighborFinset x ∩ U).card = 0 := by
    dsimp only [Gc, U] at h2eq ⊢
    omega
  have hU0 : ∀ x ∈ U, (Gc.neighborFinset x ∩ U).card = 0 := fun x hx ↦
    Finset.sum_eq_zero_iff.mp hsum0 x hx
  have hb : ∀ x ∉ insert (1 : G) S, (Gc.neighborFinset x ∩ (S \ C)).card = k - a := by
    intro x hx
    have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hxC : x ∉ C := fun h ↦ hx (subset_insert_one_connection h1 hS hC h1C h)
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_insert_of_mem h)
    have hna : ¬ Gc.Adj x 1 := fun hadj ↦
      hxS (rightCayley_neighborFinset_one h1 hS ▸ (mem_neighborFinset Gc 1 x).mpr hadj.symm)
    have hdis := disjoint_erase_one_sdiff C S
    have hunion := erase_one_union_sdiff_eq h1 hS hC h1C
    have hpart := card_neighborFinset_inter_partition_of_mem Gc h1 hdis hunion x
    have h1_emp : Gc.neighborFinset x ∩ {1} = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr
        fun h ↦ hna ((mem_neighborFinset Gc x 1).mp h))
    have hinterC : Gc.neighborFinset x ∩ C.erase 1 = Gc.neighborFinset x ∩ C := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨hxy, _, hyC⟩ ↦ ⟨hxy, hyC⟩, fun ⟨hxy, hyC⟩ ↦ ⟨hxy, ?_, hyC⟩⟩
      rintro rfl
      exact hna hxy
    rw [h1_emp, Finset.card_empty, zero_add, hU0 x hxU, add_zero, hinterC,
      hC.card_neighborFinset_inter_eq hxC, hN.isEdgeRegularWith.card_neighborFinset_eq x] at hpart
    omega
  have hak : a ≤ k := hN.a_lt_c.le.trans hN.c_le_k
  have hSRG := (theorem_3_1_isSRGWith_add hN h1 hS hC h1C (k - a)).mpr hb
  rwa [Nat.add_sub_cancel' hak] at hSRG

/-- Any Neumaier Cayley graph with `k ≤ c` has parameters `(4, 2, 0; 1, 2)` and is isomorphic to
`cycleGraph 4`. -/
theorem lemma_3_4
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c) (hkc : k ≤ c) :
    n = 4 ∧ k = 2 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧
      Nonempty (rightCayley (S : Set G) ≃g cycleGraph 4) :=
  hN.of_k_le_c hkc

end StrongRegularityAndEdges

/-! ### 4. Integer Eigenvalues of Strongly Regular Neumaier Graphs -/

section IntegerEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k l a c μ : ℕ}

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `0 < μ`. -/
theorem IsNeumaierWith.mu_pos_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) : 0 < μ := by
  have hpar := IsSRGWith.param_eq G hSRG hN.n_pos
  have hk2 := hN.two_le_k
  have hlk := hN.l_add_one_lt_k
  have hpos : 0 < (n - k - 1) * μ := by
    rw [← hpar]
    exact Nat.mul_pos (by omega) (by omega)
  exact Nat.pos_of_mul_pos_left hpos

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `μ ≤ k`. -/
theorem IsNeumaierWith.mu_le_k_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) : μ ≤ k :=
  hSRG.μ_le_k hN.k_add_one_lt_n

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, the middle eigenvalue
`srgEigPos k l μ` equals `(c : ℝ) - a - 1`. -/
theorem IsNeumaierWith.srgEigPos_eq_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    srgEigPos k l μ = (c : ℝ) - (a : ℝ) - 1 := by
  have hμ := hN.mu_pos_of_isSRGWith hSRG
  have hkn := hN.k_add_one_lt_n
  have hthree := hSRG.hasThreeEigenvalues hμ hkn
  have hroot : (G.adjMatrix ℝ).charpoly.IsRoot ((c : ℝ) - (a : ℝ) - 1) :=
    hN.isRoot_charpoly_clique_eig
  have hmem : ((c : ℝ) - (a : ℝ) - 1) ∈ G.spectrumMultiset :=
    (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero _).mpr hroot.eq_zero
  have hdisj := hthree.mem_spectrum_imp _ hmem
  have hne_k : (c : ℝ) - (a : ℝ) - 1 ≠ (k : ℝ) := by
    have hck : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN.c_le_k
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hN.a_pos
    linarith
  have hnonneg : 0 ≤ (c : ℝ) - (a : ℝ) - 1 := by
    have hac : (a : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hN.a_lt_c
    linarith
  have hneg_lt : srgEigNeg k l μ < 0 := by
    have hΔ := (hSRG.srgDiscriminant_pos hμ hkn).le
    have hprod := srgEigPos_mul_srgEigNeg hΔ
    have hsum := srgEigPos_add_srgEigNeg k l μ
    have hlt := hthree.lt_left
    have hμk : (μ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN.mu_le_k_of_isSRGWith hSRG
    have hlk : (l : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hN.l_add_one_lt_k
    by_contra hnot
    have hs_nn : 0 ≤ srgEigNeg k l μ := le_of_not_gt hnot
    have hr_pos : 0 < srgEigPos k l μ := lt_of_le_of_lt hs_nn hlt
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0, mul_zero] at hprod
      linarith
    · nlinarith
  rcases hdisj with hk | hr | hs
  · exact absurd hk hne_k
  · exact hr.symm
  · linarith

private lemma mul_srgEigNeg_eq_neg_mu (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    (a : ℝ) * srgEigNeg k l μ = -(μ : ℝ) := by
  have hμ := hN.mu_pos_of_isSRGWith hSRG
  have hkn := hN.k_add_one_lt_n
  have hΔ := (hSRG.srgDiscriminant_pos hμ hkn).le
  set r := srgEigPos k l μ
  set s := srgEigNeg k l μ
  have hr : r = (c : ℝ) - (a : ℝ) - 1 := hN.srgEigPos_eq_of_isSRGWith hSRG
  have hsum : r + s = (l : ℝ) - (μ : ℝ) := srgEigPos_add_srgEigNeg k l μ
  have hmul : r * s = (μ : ℝ) - (k : ℝ) := srgEigPos_mul_srgEigNeg hΔ
  have ha1 : 1 ≤ a := hN.a_pos
  have hc1 : 1 ≤ c := hN.c_pos
  have hck : c ≤ k := hN.c_le_k
  have hcl : c ≤ l + 2 := hN.c_le_l_add_two
  have heq1 : ((k : ℝ) + 1 - (c : ℝ)) * ((a : ℝ) - 1) =
      ((c : ℝ) - 1) * ((l : ℝ) + 2 - (c : ℝ)) := by
    have hnat : (((k + 1 - c) * (a - 1) : ℕ) : ℝ) = (((c - 1) * (l + 2 - c) : ℕ) : ℝ) := by
      exact_mod_cast eq_3_1 hN
    push_cast at hnat
    rwa [Nat.cast_sub (by omega : c ≤ k + 1), Nat.cast_sub ha1, Nat.cast_sub hc1,
      Nat.cast_sub hcl, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hnat
  have hk_eq : (k : ℝ) = (μ : ℝ) - r * s := by linarith
  have hl_eq : (l : ℝ) = r + s + (μ : ℝ) := by linarith
  have hc_eq : (c : ℝ) = r + (a : ℝ) + 1 := by linarith
  rw [hk_eq, hl_eq, hc_eq] at heq1
  have hfac : (r + 1) * ((a : ℝ) * s + (μ : ℝ)) = 0 := by linarith
  have hr_nn : 0 ≤ r := by
    have hac : (a : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hN.a_lt_c
    linarith
  have hr1 : r + 1 ≠ 0 := by linarith
  linarith [(mul_eq_zero.mp hfac).resolve_left hr1]

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `a ∣ μ`. -/
theorem IsNeumaierWith.a_dvd_mu_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) : a ∣ μ := by
  have hμ := hN.mu_pos_of_isSRGWith hSRG
  have hkn := hN.k_add_one_lt_n
  have hΔ := (hSRG.srgDiscriminant_pos hμ hkn).le
  have hmul := mul_srgEigNeg_eq_neg_mu hN hSRG
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr hN.a_pos
  have hs_eq : srgEigNeg k l μ = -((μ : ℝ) / (a : ℝ)) := by
    apply mul_left_cancel₀ ha_pos.ne'
    rw [mul_neg, mul_div_cancel₀ _ ha_pos.ne']
    exact hmul
  let q : ℚ := -((μ : ℚ) / (a : ℚ))
  have hqR : (q : ℝ) = srgEigNeg k l μ := by rw [hs_eq]; simp [q]
  let p : Polynomial ℤ :=
    Polynomial.X ^ 2 + Polynomial.C ((μ : ℤ) - (l : ℤ)) * Polynomial.X +
      Polynomial.C ((μ : ℤ) - (k : ℤ))
  have hp_monic : p.Monic := by
    dsimp only [p]
    rw [add_assoc]
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
    have hdeg1 : (Polynomial.C ((μ : ℤ) - (l : ℤ)) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have hdeg2 : (Polynomial.C ((μ : ℤ) - (k : ℤ))).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_C]; omega
    have hdeg : (Polynomial.C ((μ : ℤ) - (l : ℤ)) * Polynomial.X +
        Polynomial.C ((μ : ℤ) - (k : ℤ))).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      ((WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg)).trans_eq
        (Polynomial.degree_X_pow 2).symm)
  have hquad := srgEig_quad hΔ (Or.inr rfl)
  have hroot : Polynomial.aeval q p = 0 := by
    apply Rat.cast_injective (α := ℝ)
    have haeval : Polynomial.aeval q p =
        q ^ 2 + (((μ : ℤ) : ℚ) - ((l : ℤ) : ℚ)) * q + (((μ : ℤ) : ℚ) - ((k : ℤ) : ℚ)) := by
      dsimp only [p]
      rw [Polynomial.aeval_add, Polynomial.aeval_add, Polynomial.aeval_mul,
        Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
        eq_intCast, eq_intCast, Int.cast_sub, Int.cast_sub]
    rw [Rat.cast_zero, ← hquad, haeval, Rat.cast_add, Rat.cast_add, Rat.cast_pow, Rat.cast_mul,
      hqR]
    push_cast; ring
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hp_monic hroot
  have hza : (z : ℚ) * (a : ℚ) = -(μ : ℚ) := by
    have hzq : (z : ℚ) = q := hz
    rw [hzq]; simp only [q]
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.a_pos.ne'
    field_simp [haQ]
  have hzaZ : (-z) * (a : ℤ) = (μ : ℤ) := by
    have hqZ : ((-z) * (a : ℤ) : ℚ) = (μ : ℚ) := by push_cast; linarith
    exact_mod_cast hqZ
  exact Int.ofNat_dvd.mp ⟨-z, by linarith⟩

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, the smallest eigenvalue
`srgEigNeg k l μ` equals `-((μ / a : ℕ) : ℝ)`. -/
theorem IsNeumaierWith.srgEigNeg_eq_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    srgEigNeg k l μ = -((μ / a : ℕ) : ℝ) := by
  have hdvd := hN.a_dvd_mu_of_isSRGWith hSRG
  have hmul := mul_srgEigNeg_eq_neg_mu hN hSRG
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.a_pos.ne'
  have hdiv : ((μ / a : ℕ) : ℝ) * (a : ℝ) = (μ : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  apply mul_left_cancel₀ ha_ne; linarith

/-- A strongly regular Neumaier graph `(n, k, l, μ; a, c)` has three distinct integer eigenvalues
`k > c - a - 1 > -(μ / a)`. -/
theorem IsNeumaierWith.hasThreeEigenvalues_int_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    G.HasThreeEigenvalues (k : ℝ) (((c : ℤ) - (a : ℤ) - 1 : ℤ) : ℝ)
      (((-((μ / a : ℕ) : ℤ) : ℤ) : ℝ)) := by
  have h3 := hSRG.hasThreeEigenvalues (hN.mu_pos_of_isSRGWith hSRG) hN.k_add_one_lt_n
  rw [hN.srgEigPos_eq_of_isSRGWith hSRG, hN.srgEigNeg_eq_of_isSRGWith hSRG] at h3
  rw [show (((c : ℤ) - (a : ℤ) - 1 : ℤ) : ℝ) = (c : ℝ) - (a : ℝ) - 1 by
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one],
    show (((-((μ / a : ℕ) : ℤ) : ℤ) : ℝ)) = -((μ / a : ℕ) : ℝ) by
      simp only [Int.cast_neg, Int.cast_natCast]]
  exact h3

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `-((μ / a : ℕ) : ℤ)` is a root
of `(G.adjMatrix ℝ).charpoly`. -/
theorem IsNeumaierWith.isRoot_charpoly_neg_div_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    (G.adjMatrix ℝ).charpoly.IsRoot (((-((μ / a : ℕ) : ℤ) : ℤ) : ℝ)) :=
  (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero _).mp
    (hN.hasThreeEigenvalues_int_of_isSRGWith hSRG).mem_θ₂

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `srgDiscriminant k l μ` is the
square of the integer `(c : ℤ) - a - 1 + (μ / a : ℤ)`. -/
theorem IsNeumaierWith.srgDiscriminant_eq_sq_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    srgDiscriminant k l μ = (((c : ℤ) - (a : ℤ) - 1 + ((μ / a : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 := by
  have hΔ := (hSRG.srgDiscriminant_pos (hN.mu_pos_of_isSRGWith hSRG) hN.k_add_one_lt_n).le
  have hdiff := srgEigPos_sub_srgEigNeg k l μ
  rw [hN.srgEigPos_eq_of_isSRGWith hSRG, hN.srgEigNeg_eq_of_isSRGWith hSRG] at hdiff
  calc srgDiscriminant k l μ
      = Real.sqrt (srgDiscriminant k l μ) ^ 2 := (Real.sq_sqrt hΔ).symm
    _ = (((c : ℤ) - (a : ℤ) - 1 + ((μ / a : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 := by
        rw [← hdiff]; simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring

/-- In any strongly regular Neumaier graph `(n, k, l, μ; a, c)`, `Finset.pdsDiscriminant k l μ` is
an integer square. -/
theorem IsNeumaierWith.isSquare_pdsDiscriminant_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    IsSquare (Finset.pdsDiscriminant k l μ) := by
  let z : ℤ := (c : ℤ) - (a : ℤ) - 1 + ((μ / a : ℕ) : ℤ)
  have hR : ((Finset.pdsDiscriminant k l μ : ℤ) : ℝ) = ((z * z : ℤ) : ℝ) := by
    have hsq := hN.srgDiscriminant_eq_sq_of_isSRGWith hSRG
    rw [Finset.pdsDiscriminant_def]; rw [srgDiscriminant_def] at hsq
    simp only [Int.cast_add, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast]
    rw [hsq]; simp only [z, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
  exact ⟨z, by exact_mod_cast hR⟩

/-- Hoffman-bound relations for a strongly regular Neumaier graph `(n, k, l, μ; a, c)`: writing
`m = μ / a`, we have `0 < m`, `a * m = μ`, `m * (c - 1) = k`, and `c = 1 + k / m`. -/
theorem IsNeumaierWith.hoffman_clique_eq_of_isSRGWith (hN : IsNeumaierWith G n k l a c)
    (hSRG : G.IsSRGWith n k l μ) :
    0 < μ / a ∧ a * (μ / a) = μ ∧ (μ / a) * (c - 1) = k ∧ c = 1 + k / (μ / a) := by
  have hμ := hN.mu_pos_of_isSRGWith hSRG
  have hΔ := (hSRG.srgDiscriminant_pos hμ hN.k_add_one_lt_n).le
  have ham : a * (μ / a) = μ := Nat.mul_div_cancel' (hN.a_dvd_mu_of_isSRGWith hSRG)
  have hm_pos : 0 < μ / a := by
    by_contra hm0
    have h0 : μ / a = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0, mul_zero] at ham; omega
  have hprod := srgEigPos_mul_srgEigNeg hΔ
  rw [hN.srgEigPos_eq_of_isSRGWith hSRG, hN.srgEigNeg_eq_of_isSRGWith hSRG] at hprod
  have hamR : (a : ℝ) * ((μ / a : ℕ) : ℝ) = (μ : ℝ) := by exact_mod_cast ham
  have hR : ((μ / a * (c - 1) : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hN.c_pos, Nat.cast_one]; linarith
  have hmc : (μ / a) * (c - 1) = k := by exact_mod_cast hR
  have hc_eq : c = 1 + k / (μ / a) := by
    rw [← hmc, Nat.mul_div_cancel_left _ hm_pos]; have := hN.c_pos; omega
  exact ⟨hm_pos, ham, hmc, hc_eq⟩

/-- **Integer eigenvalues of a strongly regular Neumaier graph**: any strongly regular Neumaier
graph `(n, k, l, μ; a, c)` satisfies `0 < μ`, `a ∣ μ`, `μ ≤ k`, has exact eigenvalues
`srgEigPos k l μ = c - a - 1` and `srgEigNeg k l μ = -(μ / a)`, all three of `k`, `c - a - 1`,
and `-(μ / a)` are integer roots of `(G.adjMatrix ℝ).charpoly`, `srgDiscriminant k l μ` is the
square of the integer `c - a - 1 + (μ / a)`, and `Finset.pdsDiscriminant k l μ` is a square in
`ℤ`. -/
theorem proposition_3_5 (hN : IsNeumaierWith G n k l a c) (hSRG : G.IsSRGWith n k l μ) :
    0 < μ ∧ a ∣ μ ∧ μ ≤ k ∧
      srgEigPos k l μ = (c : ℝ) - (a : ℝ) - 1 ∧
      srgEigNeg k l μ = -((μ / a : ℕ) : ℝ) ∧
      (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ) ∧
      (G.adjMatrix ℝ).charpoly.IsRoot (((c : ℤ) - (a : ℤ) - 1 : ℤ) : ℝ) ∧
      (G.adjMatrix ℝ).charpoly.IsRoot (((-((μ / a : ℕ) : ℤ) : ℤ) : ℝ)) ∧
      srgDiscriminant k l μ = (((c : ℤ) - (a : ℤ) - 1 + ((μ / a : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 ∧
      IsSquare (Finset.pdsDiscriminant k l μ) :=
  ⟨hN.mu_pos_of_isSRGWith hSRG, hN.a_dvd_mu_of_isSRGWith hSRG, hN.mu_le_k_of_isSRGWith hSRG,
    hN.srgEigPos_eq_of_isSRGWith hSRG, hN.srgEigNeg_eq_of_isSRGWith hSRG,
    hN.isRoot_charpoly_deg,
    by simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
       exact hN.isRoot_charpoly_clique_eig,
    hN.isRoot_charpoly_neg_div_of_isSRGWith hSRG, hN.srgDiscriminant_eq_sq_of_isSRGWith hSRG,
    hN.isSquare_pdsDiscriminant_of_isSRGWith hSRG⟩

end IntegerEigenvalues

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Connection finset `{1, 3}` (written multiplicatively) for `C_4` on `Multiplicative (ZMod 4)`. -/
def zmodFourFinset : Finset (Multiplicative (ZMod 4)) :=
  {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}

private lemma zmodFourFinset_coe :
    (zmodFourFinset : Set (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)} := by
  ext x; simp [zmodFourFinset]

private def zmodFourCayleyIsoCycleFour :
    rightCayley (zmodFourFinset : Set (Multiplicative (ZMod 4))) ≃g
      cycleGraph 4 where
  toEquiv :=
    { toFun := fun g ↦ (Multiplicative.toAdd g : Fin 4)
      invFun := fun i ↦ Multiplicative.ofAdd (i : ZMod 4)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    change (cycleGraph 4).Adj (Multiplicative.toAdd x : Fin 4)
        (Multiplicative.toAdd y : Fin 4) ↔
      (rightCayley
        (zmodFourFinset : Set (Multiplicative (ZMod 4)))).Adj
        (Multiplicative.ofAdd ((Multiplicative.toAdd x : Fin 4) : ZMod 4))
        (Multiplicative.ofAdd ((Multiplicative.toAdd y : Fin 4) : ZMod 4))
    generalize (Multiplicative.toAdd x : Fin 4) = a
    generalize (Multiplicative.toAdd y : Fin 4) = b
    rw [rightCayley_adj_iff_mul_inv]; dsimp [zmodFourFinset]; fin_cases a <;> fin_cases b <;> decide

/-- Active `[Nontrivial]` witness on `Multiplicative (ZMod 4)` (`C_4`): a strongly regular
Neumaier Cayley graph with parameters `(4, 2, 0, 2; 1, 2)` achieving equality in the edge bound
and satisfying `k ≤ c` and integer eigenvalues `(2, 0, -2)`. -/
theorem witness_zmod_four :
    let Gc := rightCayley
      (zmodFourFinset : Set (Multiplicative (ZMod 4)))
    IsNeumaierWith Gc 4 2 0 1 2 ∧ Gc.IsSRGWith 4 2 0 2 ∧
      (1 : Multiplicative (ZMod 4)) ∉ zmodFourFinset ∧
      (∀ x ∈ zmodFourFinset, x⁻¹ ∈ zmodFourFinset) ∧
      Gc.edgeFinset.card = 4 := by
  have hN : IsNeumaierWith
      (rightCayley
        (zmodFourFinset : Set (Multiplicative (ZMod 4)))) 4 2 0 1 2 := by
    simpa [zmodFourFinset_coe] using isNeumaierWith_rightCayley_zmod_four
  have hSRG : (rightCayley
      (zmodFourFinset : Set (Multiplicative (ZMod 4)))).IsSRGWith 4 2 0 2 :=
    (zmodFourCayleyIsoCycleFour.isSRGWith_iff).mpr isSRGWith_cycleGraph_four
  have hedges : (rightCayley
      (zmodFourFinset : Set (Multiplicative (ZMod 4)))).edgeFinset.card = 4 := by
    rw [zmodFourCayleyIsoCycleFour.card_edgeFinset_eq]; decide
  exact ⟨hN, hSRG, by decide, by decide, hedges⟩

/-- Connection finset `{(0, 1), (0, 2), (1, 0), (2, 0)}` (written multiplicatively) for the lattice
graph `L_2(3)` on `Multiplicative (ZMod 3 × ZMod 3)`. -/
def zmodThreeSqFinset : Finset (Multiplicative (ZMod 3 × ZMod 3)) :=
  {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 2),
    Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0)}

private lemma zmodThreeSq_sub_mem_iff (a b : ZMod 3) :
    a - b = 1 ∨ a - b = 2 ↔ a ≠ b := by
  revert a b; decide

private def zmodThreeSqIsoSquareGrid :
    rightCayley
      (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3))) ≃g
        squareGridGraph (Fin 3) where
  toEquiv :=
    { toFun := fun g ↦ (⟨(Multiplicative.toAdd g).1.val, ZMod.val_lt _⟩,
        ⟨(Multiplicative.toAdd g).2.val, ZMod.val_lt _⟩)
      invFun := fun p ↦ Multiplicative.ofAdd ((p.1.val : ZMod 3), (p.2.val : ZMod 3))
      left_inv := fun g ↦ by
        change Multiplicative.ofAdd
          ((((Multiplicative.toAdd g).1.val : ℕ) : ZMod 3),
            (((Multiplicative.toAdd g).2.val : ℕ) : ZMod 3)) =
          Multiplicative.ofAdd (Multiplicative.toAdd g)
        generalize Multiplicative.toAdd g = p
        rcases p with ⟨a, b⟩; revert a b; decide
      right_inv := fun ⟨a, b⟩ ↦ by
        change (⟨((a.val : ZMod 3)).val, ZMod.val_lt _⟩,
          ⟨((b.val : ZMod 3)).val, ZMod.val_lt _⟩) = (a, b)
        revert a b; decide }
  map_rel_iff' {x y} := by
    change (squareGridGraph (Fin 3)).Adj
        (⟨(Multiplicative.toAdd x).1.val, ZMod.val_lt _⟩,
          ⟨(Multiplicative.toAdd x).2.val, ZMod.val_lt _⟩)
        (⟨(Multiplicative.toAdd y).1.val, ZMod.val_lt _⟩,
          ⟨(Multiplicative.toAdd y).2.val, ZMod.val_lt _⟩) ↔
      (rightCayley
        (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))).Adj
        (Multiplicative.ofAdd (Multiplicative.toAdd x))
        (Multiplicative.ofAdd (Multiplicative.toAdd y))
    generalize Multiplicative.toAdd x = px; generalize Multiplicative.toAdd y = py
    rcases px with ⟨x₁, x₂⟩; rcases py with ⟨y₁, y₂⟩
    have heq1 : (⟨x₁.val, ZMod.val_lt x₁⟩ : Fin 3) = ⟨y₁.val, ZMod.val_lt y₁⟩ ↔ x₁ = y₁ := by
      revert x₁ y₁; decide
    have heq2 : (⟨x₂.val, ZMod.val_lt x₂⟩ : Fin 3) = ⟨y₂.val, ZMod.val_lt y₂⟩ ↔ x₂ = y₂ := by
      revert x₂ y₂; decide
    rw [squareGridGraph_adj, rightCayley_adj_iff_of_invClosed (by decide)]
    have h1 : (Multiplicative.ofAdd (x₁, x₂) ≠ Multiplicative.ofAdd (y₁, y₂)) ↔
        x₁ ≠ y₁ ∨ x₂ ≠ y₂ := by
      rw [ne_eq, Equiv.apply_eq_iff_eq, Prod.ext_iff, not_and_or]
    have h2 : (Multiplicative.ofAdd (x₁, x₂) * (Multiplicative.ofAdd (y₁, y₂))⁻¹ ∈
        (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))) ↔
        (x₁ = y₁ ∧ (x₂ - y₂ = 1 ∨ x₂ - y₂ = 2)) ∨
          ((x₁ - y₁ = 1 ∨ x₁ - y₁ = 2) ∧ x₂ = y₂) := by
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
      change Multiplicative.ofAdd (x₁ - y₁, x₂ - y₂) ∈ zmodThreeSqFinset ↔ _
      simp only [zmodThreeSqFinset, Finset.mem_insert, Finset.mem_singleton,
        Equiv.apply_eq_iff_eq, Prod.ext_iff, sub_eq_zero]
      tauto
    rw [h1, h2, zmodThreeSq_sub_mem_iff x₁ y₁, zmodThreeSq_sub_mem_iff x₂ y₂, heq1, heq2]; tauto

/-- Active `[Nontrivial]` witness on `Multiplicative (ZMod 3 × ZMod 3)` (`L_2(3)`): a strongly
regular Neumaier Cayley graph with parameters `(9, 4, 1, 2; 1, 3)` (`μ < k`, `a = 1`, `c = 3`),
strict inequality `14 < 18` in the edge bound, even valency `4`, and integer eigenvalues
`(4, 1, -2)`. -/
theorem witness_zmod_three_prod :
    let Gc := rightCayley
      (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))
    IsNeumaierWith Gc 9 4 1 1 3 ∧ Gc.IsSRGWith 9 4 1 2 ∧
      (1 : Multiplicative (ZMod 3 × ZMod 3)) ∉ zmodThreeSqFinset ∧
      (∀ x ∈ zmodThreeSqFinset, x⁻¹ ∈ zmodThreeSqFinset) ∧
      14 < Gc.edgeFinset.card := by
  let Gc := rightCayley
    (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))
  have hN_grid : IsNeumaierWith (squareGridGraph (Fin 3)) 9 4 1 1 3 := by
    refine ⟨squareGridGraph_ne_top, ?_, ⟨squareGridRowClique 0, ?_⟩⟩
    · simpa using isEdgeRegularWith_squareGridGraph (α := Fin 3) (by decide)
    · simpa using isRegularCliqueWith_squareGridRowClique (α := Fin 3) 0
  have hN : IsNeumaierWith Gc 9 4 1 1 3 :=
    (iso_isNeumaierWith_iff zmodThreeSqIsoSquareGrid).mpr hN_grid
  have hSRG : Gc.IsSRGWith 9 4 1 2 :=
    (zmodThreeSqIsoSquareGrid.isSRGWith_iff).mpr
      (by simpa using isSRGWith_squareGridGraph_fin_three)
  have hedges : Gc.edgeFinset.card = 18 := by
    have hhs := Gc.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Multiplicative (ZMod 3 × ZMod 3), Gc.degree v = 4 := hN.regular
    have hcard : (Finset.univ : Finset (Multiplicative (ZMod 3 × ZMod 3))).card = 9 := by decide
    simp_rw [hdeg, Finset.sum_const, hcard, smul_eq_mul] at hhs; omega
  dsimp only [Gc] at hedges
  exact ⟨hN, hSRG, by decide, by decide, by omega⟩

/-- Connection finset `{1, 2, 4, 5}` (written multiplicatively) for `K_{2, 2, 2}` on
`Multiplicative (ZMod 6)`. -/
def zmodSixFinset : Finset (Multiplicative (ZMod 6)) :=
  {Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (2 : ZMod 6),
    Multiplicative.ofAdd (4 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)}

private def zmodSixClique : Finset (Multiplicative (ZMod 6)) :=
  {1, Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (2 : ZMod 6)}

/-- Active `[Nontrivial]` witness on `Multiplicative (ZMod 6)` (`K_{2, 2, 2}`): a strongly regular
Neumaier Cayley graph with parameters `(6, 4, 2, 4; 2, 3)` (`a = 2 > 1`, `μ = 4 = k`, `a ∣ μ`),
achieving equality `12 = edgeFinset.card` in the edge bound and integer eigenvalues `(4, 0, -2)`. -/
theorem witness_zmod_six :
    let Gc := rightCayley
      (zmodSixFinset : Set (Multiplicative (ZMod 6)))
    IsNeumaierWith Gc 6 4 2 2 3 ∧ Gc.IsSRGWith 6 4 2 4 ∧
      (1 : Multiplicative (ZMod 6)) ∉ zmodSixFinset ∧
      (∀ x ∈ zmodSixFinset, x⁻¹ ∈ zmodSixFinset) ∧
      Gc.edgeFinset.card = 12 := by
  let Gc := rightCayley
    (zmodSixFinset : Set (Multiplicative (ZMod 6)))
  have h1 : (1 : Multiplicative (ZMod 6)) ∉ zmodSixFinset := by decide
  have hS : ∀ x ∈ zmodSixFinset, x⁻¹ ∈ zmodSixFinset := by decide
  have htop : Gc ≠ ⊤ := fun h ↦ by
    have h03 : Gc.Adj (1 : Multiplicative (ZMod 6)) (Multiplicative.ofAdd (3 : ZMod 6)) :=
      h ▸ (top_adj _ _).mpr (by decide)
    revert h03; decide
  have hreg : Gc.IsRegularOfDegree 4 :=
    isRegularOfDegree_rightCayley_finset zmodSixFinset h1 hS
  have hadj_l : ∀ x y : Multiplicative (ZMod 6),
      Gc.Adj x y → Fintype.card (Gc.commonNeighbors x y) = 2 := by
    intro x y hxy; rw [← Gc.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy; decide
  have hC : Gc.IsRegularCliqueWith zmodSixClique 3 2 := by
    refine ⟨⟨fun x hx y hy hne ↦ by revert x hx y hy hne; decide, by decide, by decide,
      fun x hx ↦ by revert x hx; decide⟩, by decide⟩
  have hN : IsNeumaierWith Gc 6 4 2 2 3 :=
    ⟨htop, ⟨rfl, by decide, hreg, hadj_l⟩, ⟨zmodSixClique, hC⟩⟩
  have hSRG : Gc.IsSRGWith 6 4 2 4 := by
    refine hN.isEdgeRegularWith.isSRGWith_iff.mpr fun x y hxy hna ↦ ?_
    rw [← Gc.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy hna; decide
  have hedges : Gc.edgeFinset.card = 12 := by
    have hhs := Gc.sum_degrees_eq_twice_card_edges
    have hcard : (Finset.univ : Finset (Multiplicative (ZMod 6))).card = 6 := by decide
    simp_rw [hreg.degree_eq, Finset.sum_const, hcard, smul_eq_mul] at hhs
    omega
  exact ⟨hN, hSRG, h1, hS, hedges⟩

end Witnesses

end Papers.arxiv_2308_11572
