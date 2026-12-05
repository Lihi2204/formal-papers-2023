module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2303_00546.Basic

/-!
# Commuting Hypergraphs of Semigroups and Groups

This module formalizes Section 2 ("Commuting hypergraphs", lines 111–191) of Cameron, Lakshmanan,
and Ajith (`arXiv:2303.00546v1`), working inside `namespace Papers.arxiv_2303_00546`:

1. **Commuting graphs and commuting hypergraphs**: defines
   `Papers.arxiv_2303_00546.commutingGraph` and `Papers.arxiv_2303_00546.commutingHypergraph`,
   establishes the identification with the canonical clique hypergraph
   (`Papers.arxiv_2303_00546.commutingHypergraph_eq_cliqueHypergraph`), Zorn extension of pairwise
   commuting subsets (`Papers.arxiv_2303_00546.exists_mem_commutingHypergraph_of_pairwise`),
   and open/closed neighborhood coincidence
   (`Papers.arxiv_2303_00546.commutingHypergraph_neighborSet`,
   `Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet`).
2. **Centralizer remarks**: identifies the closed neighborhood of `v` with
   `Set.centralizer ({v} : Set S)`
   (`Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet_eq_centralizer`)
   and characterizes every hyperedge `E` as `Set.centralizer E` and
   `⋂ v ∈ E, Set.centralizer ({v} : Set S)`.
3. **Maximal abelian subgroups**: for an arbitrary group `G` (without requiring finiteness), proves
   that hyperedges of `commutingHypergraph G` are precisely the underlying sets of maximal abelian
   subgroups of `G`
   (`Papers.arxiv_2303_00546.mem_commutingHypergraph_edgeSet_iff_exists_maximal_abelian`)
   and constructs the explicit bijection
   `Papers.arxiv_2303_00546.maximalAbelianSubgroupEquivCommutingHypergraph`.
4. **Quaternion group $Q_8$**: explicitly computes the three four-element hyperedges of
   `commutingHypergraph (QuaternionGroup 2)`, its size `3`, and vertex degrees `degree 1 = 3` and
   `degree (QuaternionGroup.xa 0) = 1`.
5. **Nonexistence of degree-`2` vertices and errata witnesses**: proves the sharp repaired forms of
   the degree-`≠ 2` theorem for cancellative semigroups (`[IsCancelMul S]`), groups, and
   cancellative semigroups with zero (`[IsCancelMulZero S]`) with an explicit non-commutative
   witness `WithZero (QuaternionGroup 2)`; constructs finite counterexamples
   (`WithOne (Semigroup.RightZeroSemigroup Bool)` of order `3` without zero, and
   `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))` of order `4` with `NoZeroDivisors`)
   having vertices of degree `2`; and formalizes the $M_2(\mathbb{R})$ matrix remark.

## Main declarations

- `Papers.arxiv_2303_00546.commutingGraph`, `Papers.arxiv_2303_00546.commutingHypergraph`,
  `Papers.arxiv_2303_00546.commutingHypergraph_eq_cliqueHypergraph`,
  `Papers.arxiv_2303_00546.commutingHypergraph_adj`,
  `Papers.arxiv_2303_00546.commutingHypergraph_adj_iff`,
  `Papers.arxiv_2303_00546.exists_mem_commutingHypergraph_of_pairwise`,
  `Papers.arxiv_2303_00546.commutingHypergraph_neighborSet`,
  `Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet`
- `Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet_eq_centralizer`,
  `Papers.arxiv_2303_00546.subset_centralizer_of_mem_commutingHypergraph`,
  `Papers.arxiv_2303_00546.eq_centralizer_of_mem_commutingHypergraph`,
  `Papers.arxiv_2303_00546.eq_biInter_centralizer_of_mem_commutingHypergraph`
- `Papers.arxiv_2303_00546.mem_commutingHypergraph_edgeSet_iff_exists_maximal_abelian`,
  `Papers.arxiv_2303_00546.maximalAbelianSubgroupEquivCommutingHypergraph`
- `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_edgeSet`,
  `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_size`,
  `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_degree_one`,
  `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_degree_xa_zero`
- `Papers.arxiv_2303_00546.not_exists_pair_incEdges_commutingHypergraph`,
  `Papers.arxiv_2303_00546.commutingHypergraph_degree_ne_two`,
  `Papers.arxiv_2303_00546.group_commutingHypergraph_degree_ne_two`,
  `Papers.arxiv_2303_00546.not_exists_pair_incEdges_commutingHypergraph_of_isCancelMulZero`,
  `Papers.arxiv_2303_00546.commutingHypergraph_degree_ne_two_of_isCancelMulZero`,
  `Papers.arxiv_2303_00546.exists_noncomm_isCancelMulZero_degree_ne_two`
- `Papers.arxiv_2303_00546.commutingHypergraph_withOne_rightZeroTwo_degree_one`,
  `Papers.arxiv_2303_00546.commutingHypergraph_withZero_withOne_rightZeroTwo_degree_one`,
  `Papers.arxiv_2303_00546.commutingHypergraph_withZero_withOne_rightZeroTwo_degree_zero`,
  `Papers.arxiv_2303_00546.exists_finite_monoidWithZero_noZeroDivisors_degree_eq_two`
- `Papers.arxiv_2303_00546.matrixB`, `Papers.arxiv_2303_00546.matrixC`,
  `Papers.arxiv_2303_00546.matrixB_mul_matrixC_eq`,
  `Papers.arxiv_2303_00546.not_commute_matrixB_matrixC`,
  `Papers.arxiv_2303_00546.commute_matrixB_mul_matrixC`,
  `Papers.arxiv_2303_00546.exists_mem_commutingHypergraph_matrixB_mul`,
  `Papers.arxiv_2303_00546.mem_commutingHypergraph_matrixB_mul_mem`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 2 (lines 113–122): `Papers.arxiv_2303_00546.commutingGraph`,
    `Papers.arxiv_2303_00546.commutingHypergraph`,
    `Papers.arxiv_2303_00546.commutingHypergraph_eq_cliqueHypergraph`,
    `Papers.arxiv_2303_00546.commutingHypergraph_neighborSet`,
    `Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet`.
  - Section 2, Figure  (lines 124–133):
    `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_edgeSet`,
    `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_size`,
    `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_degree_one`,
    `Papers.arxiv_2303_00546.commutingHypergraph_quaternionGroup_two_degree_xa_zero`.
  - Section 2, Maximal Abelian Subgroups Theorem (lines 135–154):
    `Papers.arxiv_2303_00546.mem_commutingHypergraph_edgeSet_iff_exists_maximal_abelian`,
    `Papers.arxiv_2303_00546.maximalAbelianSubgroupEquivCommutingHypergraph`.
  - Section 2, Centralizer Remarks (lines 156–162):
    `Papers.arxiv_2303_00546.commutingHypergraph_closedNeighborSet_eq_centralizer`,
    `Papers.arxiv_2303_00546.subset_centralizer_of_mem_commutingHypergraph`,
    `Papers.arxiv_2303_00546.eq_biInter_centralizer_of_mem_commutingHypergraph`,
    `Papers.arxiv_2303_00546.eq_centralizer_of_mem_commutingHypergraph`.
  - Section 2,  (lines 164–178):
    `Papers.arxiv_2303_00546.not_exists_pair_incEdges_commutingHypergraph`,
    `Papers.arxiv_2303_00546.commutingHypergraph_degree_ne_two`,
    `Papers.arxiv_2303_00546.group_commutingHypergraph_degree_ne_two`,
    `Papers.arxiv_2303_00546.not_exists_pair_incEdges_commutingHypergraph_of_isCancelMulZero`,
    `Papers.arxiv_2303_00546.commutingHypergraph_degree_ne_two_of_isCancelMulZero`.
  - Section 2, $M_2(\mathbb{R})$ Remark (lines 180–190): `Papers.arxiv_2303_00546.matrixB`,
    `Papers.arxiv_2303_00546.matrixC`, `Papers.arxiv_2303_00546.matrixB_mul_matrixC_eq`,
    `Papers.arxiv_2303_00546.not_commute_matrixB_matrixC`,
    `Papers.arxiv_2303_00546.commute_matrixB_mul_matrixC`,
    `Papers.arxiv_2303_00546.exists_mem_commutingHypergraph_matrixB_mul`,
    `Papers.arxiv_2303_00546.mem_commutingHypergraph_matrixB_mul_mem`.

## Formalization Notes

In `arXiv:2303.00546v1` (Section 2, , lines 164–178), the theorem asserts that no
vertex can have degree `2` in the commuting hypergraph of "a semigroup without zero divisors", while
the proof explicitly invokes the left and right cancellation laws (`x * x * y = x * y * x ⟹ x * y =
y * x` and `x * y * y = y * x * y ⟹ x * y = y * x`). In a general semigroup, absence of zero
divisors (even in a monoid with zero satisfying `NoZeroDivisors`) does not imply cancellation:
`WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))` is a `4`-element `MonoidWithZero` with
`NoZeroDivisors` in which both `1` and `0` have degree `2`, and
`WithOne (Semigroup.RightZeroSemigroup Bool)` is a `3`-element monoid without zero in which `1` has
degree `2`. Under `[IsCancelMul S]` (or `[SemigroupWithZero S] [IsCancelMulZero S]`), the
conclusion holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Commuting Graph, Commuting Hypergraph, and Centralizers -/

section CommutingHypergraph

variable {S : Type*} [Semigroup S]

variable (S) in
/-- The *commuting graph* $\mathrm{Com}(S)$ of a semigroup `S`: the simple graph on `S` in which
distinct elements `a ≠ b` are adjacent if and only if `Commute a b` (`a * b = b * a`). -/
def commutingGraph : SimpleGraph S where
  Adj a b := a ≠ b ∧ Commute a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (S) in
/-- Definitional unfolding of `commutingGraph`. -/
lemma commutingGraph_def :
    commutingGraph S =
      { Adj := fun a b ↦ a ≠ b ∧ Commute a b
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `commutingGraph`. -/
@[simp, grind =]
theorem commutingGraph_adj {a b : S} :
    (commutingGraph S).Adj a b ↔ a ≠ b ∧ Commute a b := Iff.rfl

variable (S) in
/-- The *commuting hypergraph* $\mathrm{Com}_H(S)$ of a semigroup `S`, with vertex set `Set.univ`
and hyperedges given by maximal pairwise commuting subsets of `S`. -/
def commutingHypergraph : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, Commute a b) E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (S) in
/-- Definitional unfolding of `commutingHypergraph`. -/
lemma commutingHypergraph_def :
    commutingHypergraph S =
      ⟨Set.univ, {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, Commute a b) E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- The vertex set of `commutingHypergraph S` is `Set.univ`. -/
@[simp]
theorem commutingHypergraph_vertexSet : V(commutingHypergraph S) = Set.univ := rfl

/-- The hyperedge set of `commutingHypergraph S` consists of maximal pairwise commuting subsets of
`S`. -/
theorem commutingHypergraph_edgeSet :
    E(commutingHypergraph S) =
      {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, Commute a b) E} := rfl

/-- Membership characterization for the hyperedges of `commutingHypergraph S`. -/
@[simp, grind =]
theorem mem_commutingHypergraph_edgeSet_iff {E : Set S} :
    E ∈ E(commutingHypergraph S) ↔
      Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, Commute a b) E := Iff.rfl

/-- A subset `s : Set S` is pairwise commuting if and only if it is a clique in
`commutingGraph S`. -/
theorem forall_commute_iff_isClique {s : Set S} :
    (∀ a ∈ s, ∀ b ∈ s, Commute a b) ↔ (commutingGraph S).IsClique s := by
  refine ⟨fun h a ha b hb hab ↦ ⟨hab, h a ha b hb⟩, fun h a ha b hb ↦ ?_⟩
  by_cases hab : a = b
  · exact hab ▸ Commute.refl a
  · exact (h ha hb hab).2

variable (S) in
/-- The commuting hypergraph `commutingHypergraph S` coincides with the maximal-clique hypergraph
`(commutingGraph S).cliqueHypergraph`. -/
theorem commutingHypergraph_eq_cliqueHypergraph :
    commutingHypergraph S = (commutingGraph S).cliqueHypergraph := by
  ext x
  · rfl
  · simp only [mem_commutingHypergraph_edgeSet_iff, SimpleGraph.mem_cliqueHypergraph_edgeSet_iff,
      forall_commute_iff_isClique]

/-- Every pairwise commuting subset `s ⊆ S` is contained in a hyperedge of
`commutingHypergraph S`. -/
theorem exists_mem_commutingHypergraph_of_pairwise {s : Set S}
    (hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b) :
    ∃ E ∈ E(commutingHypergraph S), s ⊆ E := by
  rw [commutingHypergraph_eq_cliqueHypergraph]
  exact exists_mem_cliqueHypergraph_of_isClique (forall_commute_iff_isClique.mp hs)

/-- Two vertices are adjacent in `commutingHypergraph S` iff they commute. -/
@[simp, grind =]
theorem commutingHypergraph_adj {a b : S} :
    (commutingHypergraph S).Adj a b ↔ Commute a b := by
  refine ⟨fun ⟨E, hE, ha, hb⟩ ↦ (mem_commutingHypergraph_edgeSet_iff.mp hE).prop a ha b hb,
    fun hcomm ↦ ?_⟩
  have hs : ∀ x ∈ ({a, b} : Set S), ∀ y ∈ ({a, b} : Set S), Commute x y := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact Commute.refl _
    · exact hcomm
    · exact hcomm.symm
    · exact Commute.refl _
  obtain ⟨E, hE, hsub⟩ := exists_mem_commutingHypergraph_of_pairwise hs
  exact ⟨E, hE, hsub (Set.mem_insert a {b}), hsub (Set.mem_insert_of_mem a rfl)⟩

/-- Two distinct vertices are adjacent in `commutingHypergraph S` if and only if they are adjacent
in `commutingGraph S`. -/
theorem commutingHypergraph_adj_iff {a b : S} (hab : a ≠ b) :
    (commutingHypergraph S).Adj a b ↔ (commutingGraph S).Adj a b := by
  rw [commutingHypergraph_eq_cliqueHypergraph, cliqueHypergraph_adj_iff hab]

variable (S) in
/-- Open neighborhood coincidence between `commutingHypergraph S` and `commutingGraph S`. -/
theorem commutingHypergraph_neighborSet (v : S) :
    (commutingHypergraph S).neighborSet v = (commutingGraph S).neighborSet v := by
  rw [commutingHypergraph_eq_cliqueHypergraph, cliqueHypergraph_neighborSet]

variable (S) in
/-- Closed neighborhood coincidence between `commutingHypergraph S` and `commutingGraph S`. -/
@[simp]
theorem commutingHypergraph_closedNeighborSet (v : S) :
    closedNeighborSet (commutingHypergraph S) v = (commutingGraph S).closedNeighborSet v := by
  rw [commutingHypergraph_eq_cliqueHypergraph, cliqueHypergraph_closedNeighborSet]

variable (S) in
/-- In `commutingHypergraph S`, the closed neighborhood of `v` coincides with the centralizer
`Set.centralizer ({v} : Set S)`. -/
theorem commutingHypergraph_closedNeighborSet_eq_centralizer (v : S) :
    closedNeighborSet (commutingHypergraph S) v = Set.centralizer ({v} : Set S) := by
  ext w
  rw [mem_closedNeighborSet_iff, commutingHypergraph_adj, Set.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (rfl | h)
  · rfl
  · exact h

/-- Every hyperedge `E` of `commutingHypergraph S` is contained in the centralizer of each of its
elements. -/
theorem subset_centralizer_of_mem_commutingHypergraph {E : Set S}
    (hE : E ∈ E(commutingHypergraph S)) :
    ∀ v ∈ E, E ⊆ Set.centralizer ({v} : Set S) := by
  rw [mem_commutingHypergraph_edgeSet_iff] at hE
  intro v hv x hx
  rw [Set.mem_centralizer_iff]
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact hE.prop v hv x hx

/-- Every hyperedge `E` of `commutingHypergraph S` equals its own centralizer
`Set.centralizer E`. -/
theorem eq_centralizer_of_mem_commutingHypergraph {E : Set S}
    (hE : E ∈ E(commutingHypergraph S)) :
    E = Set.centralizer E := by
  rw [mem_commutingHypergraph_edgeSet_iff] at hE
  refine Set.Subset.antisymm (fun x hx v hv ↦ hE.prop v hv x hx) fun x hx ↦ ?_
  have hcomm : ∀ a ∈ insert x E, ∀ b ∈ insert x E, Commute a b := by
    rintro a (rfl | ha) b (rfl | hb)
    · exact Commute.refl _
    · exact (hx b hb).symm
    · exact hx a ha
    · exact hE.prop a ha b hb
  exact hE.le_of_ge hcomm (Set.subset_insert x E) (Set.mem_insert x E)

/-- Every hyperedge `E` of `commutingHypergraph S` equals the intersection of the centralizers
`Set.centralizer ({v} : Set S)` over all `v ∈ E`. -/
theorem eq_biInter_centralizer_of_mem_commutingHypergraph {E : Set S}
    (hE : E ∈ E(commutingHypergraph S)) :
    E = ⋂ v ∈ E, Set.centralizer ({v} : Set S) := by
  refine (eq_centralizer_of_mem_commutingHypergraph hE).trans ?_
  ext x
  simp [Set.mem_centralizer_iff]

end CommutingHypergraph

/-! ### 2. Maximal Abelian Subgroups Theorem -/

section MaximalAbelianSubgroup

variable {G : Type*} [Group G]

/-- The identity element belongs to every hyperedge of `commutingHypergraph G`. -/
theorem one_mem_of_mem_commutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) : (1 : G) ∈ E := by
  rw [eq_centralizer_of_mem_commutingHypergraph hE]
  exact Set.one_mem_centralizer

/-- Every hyperedge of `commutingHypergraph G` is closed under multiplication. -/
theorem mul_mem_of_mem_commutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) {x y : G} (hx : x ∈ E) (hy : y ∈ E) :
    x * y ∈ E := by
  rw [eq_centralizer_of_mem_commutingHypergraph hE] at hx hy ⊢
  exact Set.mul_mem_centralizer hx hy

/-- Every hyperedge of `commutingHypergraph G` is closed under inversion. -/
theorem inv_mem_of_mem_commutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) {x : G} (hx : x ∈ E) : x⁻¹ ∈ E := by
  rw [eq_centralizer_of_mem_commutingHypergraph hE] at hx ⊢
  exact Set.inv_mem_centralizer hx

/-- The subgroup of `G` corresponding to a hyperedge `E ∈ E(commutingHypergraph G)`. -/
def subgroupOfMemCommutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) : Subgroup G where
  carrier := E
  one_mem' := one_mem_of_mem_commutingHypergraph hE
  mul_mem' := mul_mem_of_mem_commutingHypergraph hE
  inv_mem' := inv_mem_of_mem_commutingHypergraph hE

/-- The underlying set of `subgroupOfMemCommutingHypergraph hE` is `E`. -/
@[simp]
theorem coe_subgroupOfMemCommutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) :
    (subgroupOfMemCommutingHypergraph hE : Set G) = E := rfl

/-- The subgroup associated to a hyperedge of `commutingHypergraph G` is commutative. -/
theorem isMulCommutative_subgroupOfMemCommutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) :
    IsMulCommutative (subgroupOfMemCommutingHypergraph hE) :=
  IsMulCommutative.of_comm fun a b ↦
    Subtype.ext ((mem_commutingHypergraph_edgeSet_iff.mp hE).prop a.1 a.2 b.1 b.2)

/-- The subgroup associated to a hyperedge of `commutingHypergraph G` is a maximal abelian
subgroup of `G`. -/
theorem maximal_isMulCommutative_subgroupOfMemCommutingHypergraph {E : Set G}
    (hE : E ∈ E(commutingHypergraph G)) :
    Maximal (fun K : Subgroup G ↦ IsMulCommutative K) (subgroupOfMemCommutingHypergraph hE) := by
  refine ⟨isMulCommutative_subgroupOfMemCommutingHypergraph hE, fun K hK hle x hx ↦ ?_⟩
  have hcomm : ∀ a ∈ (K : Set G), ∀ b ∈ (K : Set G), Commute a b :=
    fun a ha b hb ↦ congrArg Subtype.val (@mul_comm' K _ hK ⟨a, ha⟩ ⟨b, hb⟩)
  exact (mem_commutingHypergraph_edgeSet_iff.mp hE).le_of_ge hcomm hle hx

/-- A subset `E : Set G` is a hyperedge of `commutingHypergraph G` if and only if it is the
underlying set of a maximal abelian subgroup of `G` (without requiring finiteness of `G`). -/
theorem mem_commutingHypergraph_edgeSet_iff_exists_maximal_abelian {E : Set G} :
    E ∈ E(commutingHypergraph G) ↔
      ∃ H : Subgroup G, Maximal (fun K : Subgroup G ↦ IsMulCommutative K) H ∧ (H : Set G) = E := by
  refine ⟨fun hE ↦ ⟨subgroupOfMemCommutingHypergraph hE,
      maximal_isMulCommutative_subgroupOfMemCommutingHypergraph hE, rfl⟩, ?_⟩
  rintro ⟨H, hH, rfl⟩
  rw [mem_commutingHypergraph_edgeSet_iff]
  refine ⟨fun a ha b hb ↦ congrArg Subtype.val (@mul_comm' H _ hH.prop ⟨a, ha⟩ ⟨b, hb⟩),
    fun s hs hsub x hx ↦ ?_⟩
  have hK : IsMulCommutative (Subgroup.closure s) :=
    Subgroup.isMulCommutative_closure fun a ha b hb _ ↦ hs a ha b hb
  have hle : H ≤ Subgroup.closure s := fun y hy ↦ Subgroup.subset_closure (hsub hy)
  exact hH.le_of_ge hK hle (Subgroup.subset_closure hx)

variable (G) in
/-- Canonical bijection between maximal abelian subgroups of `G` and hyperedges of
`commutingHypergraph G`. -/
def maximalAbelianSubgroupEquivCommutingHypergraph :
    {H : Subgroup G // Maximal (fun K : Subgroup G ↦ IsMulCommutative K) H} ≃
      E(commutingHypergraph G) where
  toFun H := ⟨(H.1 : Set G),
    mem_commutingHypergraph_edgeSet_iff_exists_maximal_abelian.mpr ⟨H.1, H.2, rfl⟩⟩
  invFun E := ⟨subgroupOfMemCommutingHypergraph E.2,
    maximal_isMulCommutative_subgroupOfMemCommutingHypergraph E.2⟩
  left_inv _ := Subtype.ext (SetLike.coe_injective rfl)
  right_inv _ := Subtype.ext rfl

/-- Forward evaluation of `maximalAbelianSubgroupEquivCommutingHypergraph`. -/
@[simp]
theorem coe_maximalAbelianSubgroupEquivCommutingHypergraph_apply
    (H : {H : Subgroup G // Maximal (fun K : Subgroup G ↦ IsMulCommutative K) H}) :
    ((maximalAbelianSubgroupEquivCommutingHypergraph G H :
      E(commutingHypergraph G)) : Set G) = (H.1 : Set G) := rfl

/-- Inverse evaluation of `maximalAbelianSubgroupEquivCommutingHypergraph`. -/
@[simp]
theorem coe_maximalAbelianSubgroupEquivCommutingHypergraph_symm_apply
    (E : E(commutingHypergraph G)) :
    (((maximalAbelianSubgroupEquivCommutingHypergraph G).symm E).1 : Set G) = (E : Set G) := rfl

end MaximalAbelianSubgroup

/-! ### 3. Commuting Hypergraph of the Quaternion Group $Q_8$ -/

section QuaternionGroupTwo

open QuaternionGroup

private lemma commute_q8_iff (g : QuaternionGroup 2) {e : Set (QuaternionGroup 2)}
    (he : e = {a 0, a 2, a 1, a 3} ∨ e = {a 0, a 2, xa 0, xa 2} ∨ e = {a 0, a 2, xa 1, xa 3})
    (hge : (g = a 1 ∨ g = a 3) ∧ e = {a 0, a 2, a 1, a 3} ∨
      (g = xa 0 ∨ g = xa 2) ∧ e = {a 0, a 2, xa 0, xa 2} ∨
      (g = xa 1 ∨ g = xa 3) ∧ e = {a 0, a 2, xa 1, xa 3})
    (y : QuaternionGroup 2) : Commute g y ↔ y ∈ e := by
  rcases hge with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    (simp only [commute_iff_eq, Set.mem_insert_iff, Set.mem_singleton_iff];
      rcases y with j | j <;> fin_cases j <;> decide)

private lemma pairwise_q8 {e : Set (QuaternionGroup 2)}
    (he : e = {a 0, a 2, a 1, a 3} ∨ e = {a 0, a 2, xa 0, xa 2} ∨ e = {a 0, a 2, xa 1, xa 3}) :
    ∀ x ∈ e, ∀ y ∈ e, Commute x y := by
  rcases he with rfl | rfl | rfl <;>
    (rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
      rw [commute_iff_eq] <;> decide)

private lemma maximal_q8 {e : Set (QuaternionGroup 2)}
    (he : e = {a 0, a 2, a 1, a 3} ∨ e = {a 0, a 2, xa 0, xa 2} ∨ e = {a 0, a 2, xa 1, xa 3}) :
    Maximal (fun s : Set (QuaternionGroup 2) ↦ ∀ x ∈ s, ∀ y ∈ s, Commute x y) e := by
  refine ⟨pairwise_q8 he, fun s hs hsub y hy ↦ ?_⟩
  rcases he with rfl | rfl | rfl
  · exact (commute_q8_iff (a 1) (Or.inl rfl) (Or.inl ⟨Or.inl rfl, rfl⟩) y).mp
      (hs _ (hsub (by simp)) y hy)
  · exact (commute_q8_iff (xa 0) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)) y).mp
      (hs _ (hsub (by simp)) y hy)
  · exact (commute_q8_iff (xa 1) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)) y).mp
      (hs _ (hsub (by simp)) y hy)

/-- The commuting hypergraph of the quaternion group `QuaternionGroup 2` ($Q_8$) has precisely the
three four-element hyperedges `{a 0, a 2, a 1, a 3}`, `{a 0, a 2, xa 0, xa 2}`, and
`{a 0, a 2, xa 1, xa 3}`. -/
theorem commutingHypergraph_quaternionGroup_two_edgeSet :
    E(commutingHypergraph (QuaternionGroup 2)) =
      {({a 0, a 2, a 1, a 3} : Set (QuaternionGroup 2)),
        {a 0, a 2, xa 0, xa 2},
        {a 0, a 2, xa 1, xa 3}} := by
  ext E
  simp only [mem_commutingHypergraph_edgeSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hE ↦ ?_, fun h ↦ maximal_q8 h⟩
  have hsub_not : ¬ E ⊆ ({a 0, a 2} : Set (QuaternionGroup 2)) := by
    intro hsub
    have ha1 : a 1 ∈ E :=
      hE.le_of_ge (pairwise_q8 (Or.inl rfl)) (hsub.trans (by simp [Set.insert_subset_iff]))
        (by simp)
    have ha1_mem := hsub ha1
    have hnot : a 1 ∉ ({a 0, a 2} : Set (QuaternionGroup 2)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    exact hnot ha1_mem
  obtain ⟨g, hgE, hgnot⟩ := Set.not_subset.mp hsub_not
  have hne0 : g ≠ a 0 := fun h ↦ hgnot (h ▸ Set.mem_insert _ _)
  have hne2 : g ≠ a 2 := fun h ↦ hgnot (h ▸ Set.mem_insert_of_mem _ rfl)
  have hg_cases : g = a 1 ∨ g = a 3 ∨ g = xa 0 ∨ g = xa 2 ∨ g = xa 1 ∨ g = xa 3 := by
    rcases g with j | j <;> fin_cases j <;>
      first | exact (hne0 (by decide)).elim | exact (hne2 (by decide)).elim | decide
  have hmatch : ∀ {e : Set (QuaternionGroup 2)},
      (e = {a 0, a 2, a 1, a 3} ∨ e = {a 0, a 2, xa 0, xa 2} ∨ e = {a 0, a 2, xa 1, xa 3}) →
      ((g = a 1 ∨ g = a 3) ∧ e = {a 0, a 2, a 1, a 3} ∨
        (g = xa 0 ∨ g = xa 2) ∧ e = {a 0, a 2, xa 0, xa 2} ∨
        (g = xa 1 ∨ g = xa 3) ∧ e = {a 0, a 2, xa 1, xa 3}) →
      E = e := fun {e} he hge ↦
    let hsub : E ⊆ e := fun y hy ↦ (commute_q8_iff g he hge y).mp (hE.prop g hgE y hy)
    Set.Subset.antisymm hsub (hE.le_of_ge (pairwise_q8 he) hsub)
  rcases hg_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hmatch (Or.inl rfl) (Or.inl ⟨Or.inl rfl, rfl⟩))
  · exact Or.inl (hmatch (Or.inl rfl) (Or.inl ⟨Or.inr rfl, rfl⟩))
  · exact Or.inr (Or.inl (hmatch (Or.inr (Or.inl rfl)) (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))))
  · exact Or.inr (Or.inl (hmatch (Or.inr (Or.inl rfl)) (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))))
  · exact Or.inr (Or.inr (hmatch (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))))
  · exact Or.inr (Or.inr (hmatch (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))))

private lemma q8_set_ne (x : QuaternionGroup 2) {s t : Set (QuaternionGroup 2)}
    (hxs : x ∈ s) (hxt : x ∉ t) : s ≠ t := fun h ↦ hxt (h ▸ hxs)

/-- The commuting hypergraph of `QuaternionGroup 2` ($Q_8$) has size `3`. -/
theorem commutingHypergraph_quaternionGroup_two_size :
    (commutingHypergraph (QuaternionGroup 2)).size = 3 := by
  rw [Hypergraph.size_def, commutingHypergraph_quaternionGroup_two_edgeSet]
  have h12 : ({a 0, a 2, a 1, a 3} : Set (QuaternionGroup 2)) ≠ {a 0, a 2, xa 0, xa 2} :=
    q8_set_ne (a 1) (by simp) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  have h13 : ({a 0, a 2, a 1, a 3} : Set (QuaternionGroup 2)) ≠ {a 0, a 2, xa 1, xa 3} :=
    q8_set_ne (a 1) (by simp) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  have h23 : ({a 0, a 2, xa 0, xa 2} : Set (QuaternionGroup 2)) ≠ {a 0, a 2, xa 1, xa 3} :=
    q8_set_ne (xa 0) (by simp) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  have hnot1 : ({a 0, a 2, a 1, a 3} : Set (QuaternionGroup 2)) ∉
      ({({a 0, a 2, xa 0, xa 2} : Set (QuaternionGroup 2)),
        {a 0, a 2, xa 1, xa 3}} : Set (Set (QuaternionGroup 2))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13⟩
  rw [Set.ncard_insert_of_notMem hnot1,
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; exact h23),
    Set.ncard_singleton]

/-- In the commuting hypergraph of `QuaternionGroup 2` ($Q_8$), the identity element `1` has
degree `3`. -/
theorem commutingHypergraph_quaternionGroup_two_degree_one :
    (commutingHypergraph (QuaternionGroup 2)).degree 1 = 3 := by
  have hinc : (commutingHypergraph (QuaternionGroup 2)).incEdges 1 =
      E(commutingHypergraph (QuaternionGroup 2)) := by
    ext e
    rw [Hypergraph.mem_incEdges_iff, commutingHypergraph_quaternionGroup_two_edgeSet, one_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  rw [Hypergraph.degree_def, hinc, ← Hypergraph.size_def,
    commutingHypergraph_quaternionGroup_two_size]

/-- In the commuting hypergraph of `QuaternionGroup 2` ($Q_8$), the non-central element `xa 0` has
degree `1`. -/
theorem commutingHypergraph_quaternionGroup_two_degree_xa_zero :
    (commutingHypergraph (QuaternionGroup 2)).degree (xa 0) = 1 := by
  have hinc : (commutingHypergraph (QuaternionGroup 2)).incEdges (xa 0) =
      {({a 0, a 2, xa 0, xa 2} : Set (QuaternionGroup 2))} := by
    ext e
    rw [Hypergraph.mem_incEdges_iff, commutingHypergraph_quaternionGroup_two_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl), hx⟩
      · exact absurd hx (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
      · rfl
      · exact absurd hx (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), by simp⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]

end QuaternionGroupTwo

/-! ### 4. Nonexistence of Degree-`2` Vertices -/

section DegreeNeTwo

private lemma exists_noncommute_mul_eq_of_incEdges_pair {S : Type*} [Semigroup S] {z : S}
    {e₁ e₂ : Set S} (hne : e₁ ≠ e₂)
    (hinc : (commutingHypergraph S).incEdges z = {e₁, e₂}) :
    ∃ x y : S, ¬ Commute x y ∧ (x * (x * y) = x * (y * x) ∨ (x * y) * y = (y * x) * y) := by
  have he₁ : e₁ ∈ (commutingHypergraph S).incEdges z := by rw [hinc]; simp
  have he₂ : e₂ ∈ (commutingHypergraph S).incEdges z := by rw [hinc]; simp
  rw [Hypergraph.mem_incEdges_iff, mem_commutingHypergraph_edgeSet_iff] at he₁ he₂
  have hnot : ¬ (∀ x ∈ e₁, ∀ y ∈ e₂, Commute x y) := by
    intro hall
    have hunion : ∀ a ∈ e₁ ∪ e₂, ∀ b ∈ e₁ ∪ e₂, Commute a b := by
      rintro a (ha | ha) b (hb | hb)
      · exact he₁.1.prop a ha b hb
      · exact hall a ha b hb
      · exact (hall b hb a ha).symm
      · exact he₂.1.prop a ha b hb
    have h21 : e₂ ⊆ e₁ :=
      fun y hy ↦ he₁.1.le_of_ge hunion Set.subset_union_left (Set.mem_union_right e₁ hy)
    have h12 : e₁ ⊆ e₂ :=
      fun x hx ↦ he₂.1.le_of_ge hunion Set.subset_union_right (Set.mem_union_left e₂ hx)
    exact hne (Set.Subset.antisymm h12 h21)
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot
  have hzx : Commute z x := he₁.1.prop z he₁.2 x hx
  have hzy : Commute z y := he₂.1.prop z he₂.2 y hy
  have hzxy : Commute z (x * y) := by
    rw [commute_iff_eq] at hzx hzy ⊢
    calc z * (x * y) = (z * x) * y := (mul_assoc z x y).symm
      _ = (x * z) * y := by rw [hzx]
      _ = x * (z * y) := mul_assoc x z y
      _ = x * (y * z) := by rw [hzy]
      _ = (x * y) * z := (mul_assoc x y z).symm
  have hpair : ∀ a ∈ ({z, x * y} : Set S), ∀ b ∈ ({z, x * y} : Set S), Commute a b := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · exact Commute.refl _
    · exact hzxy
    · exact hzxy.symm
    · exact Commute.refl _
  obtain ⟨e₃, he₃, hsub⟩ := exists_mem_commutingHypergraph_of_pairwise hpair
  have he₃_inc : e₃ ∈ (commutingHypergraph S).incEdges z :=
    ⟨he₃, hsub (Set.mem_insert z {x * y})⟩
  rw [hinc, Set.mem_insert_iff, Set.mem_singleton_iff] at he₃_inc
  rw [mem_commutingHypergraph_edgeSet_iff] at he₃
  refine ⟨x, y, hxy, ?_⟩
  rcases he₃_inc with rfl | rfl
  · left
    have hcomm : Commute x (x * y) := he₃.prop x hx (x * y) (hsub (Set.mem_insert_of_mem z rfl))
    rw [commute_iff_eq] at hcomm
    rw [hcomm, mul_assoc]
  · right
    have hcomm : Commute (x * y) y := he₃.prop (x * y) (hsub (Set.mem_insert_of_mem z rfl)) y hy
    rw [commute_iff_eq] at hcomm
    rw [hcomm, ← mul_assoc]

/-- In the commuting hypergraph of any cancellative semigroup `S`, no vertex `z` can be incident
with exactly two distinct hyperedges. -/
theorem not_exists_pair_incEdges_commutingHypergraph {S : Type*} [Semigroup S] [IsCancelMul S]
    (z : S) : ¬ ∃ e₁ e₂ : Set S, e₁ ≠ e₂ ∧ (commutingHypergraph S).incEdges z = {e₁, e₂} := by
  rintro ⟨e₁, e₂, hne, hinc⟩
  obtain ⟨x, y, hxy, hmul | hmul⟩ := exists_noncommute_mul_eq_of_incEdges_pair hne hinc
  · exact hxy (mul_left_cancel hmul)
  · exact hxy (mul_right_cancel hmul)

/-- In the commuting hypergraph of any cancellative semigroup `S`, no vertex has degree `2`. -/
theorem commutingHypergraph_degree_ne_two {S : Type*} [Semigroup S] [IsCancelMul S] (z : S) :
    (commutingHypergraph S).degree z ≠ 2 := by
  intro hdeg
  rw [Hypergraph.degree_def, Set.ncard_eq_two] at hdeg
  obtain ⟨e₁, e₂, hne, hinc⟩ := hdeg
  exact not_exists_pair_incEdges_commutingHypergraph z ⟨e₁, e₂, hne, hinc⟩

/-- In the commuting hypergraph of any semigroup with zero satisfying `IsCancelMulZero S`, no
vertex `z` can be incident with exactly two distinct hyperedges. -/
theorem not_exists_pair_incEdges_commutingHypergraph_of_isCancelMulZero {S : Type*}
    [SemigroupWithZero S] [IsCancelMulZero S] (z : S) :
    ¬ ∃ e₁ e₂ : Set S, e₁ ≠ e₂ ∧ (commutingHypergraph S).incEdges z = {e₁, e₂} := by
  rintro ⟨e₁, e₂, hne, hinc⟩
  obtain ⟨x, y, hxy, hmul | hmul⟩ := exists_noncommute_mul_eq_of_incEdges_pair hne hinc
  · have hx : x ≠ 0 := by rintro rfl; exact hxy (Commute.zero_left y)
    exact hxy (mul_left_cancel₀ hx hmul)
  · have hy : y ≠ 0 := by rintro rfl; exact hxy (Commute.zero_right x)
    exact hxy (mul_right_cancel₀ hy hmul)

/-- In the commuting hypergraph of any semigroup with zero satisfying `IsCancelMulZero S`, no
vertex has degree `2`. -/
theorem commutingHypergraph_degree_ne_two_of_isCancelMulZero {S : Type*}
    [SemigroupWithZero S] [IsCancelMulZero S] (z : S) :
    (commutingHypergraph S).degree z ≠ 2 := by
  intro hdeg
  rw [Hypergraph.degree_def, Set.ncard_eq_two] at hdeg
  obtain ⟨e₁, e₂, hne, hinc⟩ := hdeg
  exact not_exists_pair_incEdges_commutingHypergraph_of_isCancelMulZero z ⟨e₁, e₂, hne, hinc⟩

/-- In the commuting hypergraph of any group `G`, no vertex has degree `2`. -/
theorem group_commutingHypergraph_degree_ne_two {G : Type*} [Group G] (z : G) :
    (commutingHypergraph G).degree z ≠ 2 :=
  commutingHypergraph_degree_ne_two z

/-- Non-vacuity witness for `commutingHypergraph_degree_ne_two_of_isCancelMulZero`:
`WithZero (QuaternionGroup 2)` is a non-commutative `SemigroupWithZero` satisfying
`IsCancelMulZero` in which `1` and `0` both have degree different from `2`. -/
theorem exists_noncomm_isCancelMulZero_degree_ne_two :
    ∃ (S : Type) (_ : SemigroupWithZero S) (_ : IsCancelMulZero S) (x y z : S),
      ¬ Commute x y ∧ (commutingHypergraph S).degree z ≠ 2 := by
  have hL : IsLeftCancelMulZero (WithZero (QuaternionGroup 2)) :=
    ⟨fun {a} ha {b c} h ↦ by
      cases a using WithZero.recZeroCoe with
      | zero => exact (ha rfl).elim
      | coe a =>
        cases b using WithZero.recZeroCoe with
        | zero =>
          cases c using WithZero.recZeroCoe with
          | zero => rfl
          | coe c => simp [← WithZero.coe_mul] at h
        | coe b =>
          cases c using WithZero.recZeroCoe with
          | zero => simp [← WithZero.coe_mul] at h
          | coe c =>
            dsimp only at h
            rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at h
            exact congrArg WithZero.coe (mul_left_cancel h)⟩
  have hR : IsRightCancelMulZero (WithZero (QuaternionGroup 2)) :=
    ⟨fun {a} ha {b c} h ↦ by
      cases a using WithZero.recZeroCoe with
      | zero => exact (ha rfl).elim
      | coe a =>
        cases b using WithZero.recZeroCoe with
        | zero =>
          cases c using WithZero.recZeroCoe with
          | zero => rfl
          | coe c => simp [← WithZero.coe_mul] at h
        | coe b =>
          cases c using WithZero.recZeroCoe with
          | zero => simp [← WithZero.coe_mul] at h
          | coe c =>
            dsimp only at h
            rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at h
            exact congrArg WithZero.coe (mul_right_cancel h)⟩
  have hC : IsCancelMulZero (WithZero (QuaternionGroup 2)) := ⟨⟩
  refine ⟨WithZero (QuaternionGroup 2), inferInstance, hC,
    WithZero.coe (QuaternionGroup.a 1), WithZero.coe (QuaternionGroup.xa 0), 0, ?_,
    commutingHypergraph_degree_ne_two_of_isCancelMulZero 0⟩
  intro h
  have hq : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
    have h' := h.eq
    rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at h'
    exact h'
  exact absurd hq (by decide)

end DegreeNeTwo

/-! ### 5. Non-Cancellative Counterexamples and the $M_2(\mathbb{R})$ Remark -/

section ErratumCounterexample

/-- First generator `⟨false⟩` of `Semigroup.RightZeroSemigroup Bool`. -/
abbrev rztF : Semigroup.RightZeroSemigroup Bool := ⟨false⟩

/-- Second generator `⟨true⟩` of `Semigroup.RightZeroSemigroup Bool`. -/
abbrev rztT : Semigroup.RightZeroSemigroup Bool := ⟨true⟩

private lemma rztF_ne_rztT : rztF ≠ rztT := fun h ↦ Bool.false_ne_true (congrArg (·.val) h)

/-- The monoid `WithOne (Semigroup.RightZeroSemigroup Bool)` has cardinality `3`. -/
theorem card_withOne_rightZeroTwo :
    Nat.card (WithOne (Semigroup.RightZeroSemigroup Bool)) = 3 := by
  have heq : WithOne (Semigroup.RightZeroSemigroup Bool) ≃ Option Bool :=
    Equiv.optionCongr (Semigroup.RightZeroSemigroup.equiv Bool)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- The monoid with zero `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))` has cardinality
`4`. -/
theorem card_withZero_withOne_rightZeroTwo :
    Nat.card (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) = 4 := by
  have heq : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)) ≃ Option (Option Bool) :=
    Equiv.optionCongr (Equiv.optionCongr (Semigroup.RightZeroSemigroup.equiv Bool))
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- `WithOne (Semigroup.RightZeroSemigroup Bool)` has no absorbing (zero) element. -/
theorem not_exists_zero_withOne_rightZeroTwo :
    ¬ ∃ z : WithOne (Semigroup.RightZeroSemigroup Bool),
      ∀ x : WithOne (Semigroup.RightZeroSemigroup Bool), z * x = z ∧ x * z = z := by
  rintro ⟨z, hz⟩
  cases z using WithOne.recOneCoe with
  | one =>
    have h := (hz rztF).1
    simp at h
  | coe u =>
    rcases u with ⟨_ | _⟩
    · have h := (hz rztT).1
      rw [← WithOne.coe_mul, Semigroup.RightZeroSemigroup.mul_eq, WithOne.coe_inj] at h
      exact rztF_ne_rztT h.symm
    · have h := (hz rztF).1
      rw [← WithOne.coe_mul, Semigroup.RightZeroSemigroup.mul_eq, WithOne.coe_inj] at h
      exact rztF_ne_rztT h

private lemma withOne_commute_f_iff (y : WithOne (Semigroup.RightZeroSemigroup Bool)) :
    Commute (WithOne.coe rztF) y ↔
      y ∈ ({1, WithOne.coe rztF} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))) := by
  cases y using WithOne.recOneCoe with
  | one => simp
  | coe u =>
    rcases u with ⟨_ | _⟩
    · simp [rztF]
    · simp only [commute_iff_eq, ← WithOne.coe_mul, Semigroup.RightZeroSemigroup.mul_eq,
        WithOne.coe_inj, Set.mem_insert_iff, Set.mem_singleton_iff, WithOne.coe_ne_one, false_or,
        rztF, Semigroup.RightZeroSemigroup.ext_iff, Bool.true_eq_false]

private lemma withOne_commute_t_iff (y : WithOne (Semigroup.RightZeroSemigroup Bool)) :
    Commute (WithOne.coe rztT) y ↔
      y ∈ ({1, WithOne.coe rztT} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))) := by
  cases y using WithOne.recOneCoe with
  | one => simp
  | coe u =>
    rcases u with ⟨_ | _⟩
    · simp only [commute_iff_eq, ← WithOne.coe_mul, Semigroup.RightZeroSemigroup.mul_eq,
        WithOne.coe_inj, Set.mem_insert_iff, Set.mem_singleton_iff, WithOne.coe_ne_one, false_or,
        rztT, Semigroup.RightZeroSemigroup.ext_iff, Bool.false_eq_true]
    · simp [rztT]

private lemma withOne_pairwise (u : Semigroup.RightZeroSemigroup Bool) :
    ∀ x ∈ ({1, WithOne.coe u} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))),
      ∀ y ∈ ({1, WithOne.coe u} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))),
        Commute x y := by
  rintro x (rfl | rfl) y (rfl | rfl) <;> simp

/-- Hyperedges of `commutingHypergraph (WithOne (Semigroup.RightZeroSemigroup Bool))`. -/
theorem commutingHypergraph_withOne_rightZeroTwo_edgeSet :
    E(commutingHypergraph (WithOne (Semigroup.RightZeroSemigroup Bool))) =
      {({1, WithOne.coe rztF} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))),
        {1, WithOne.coe rztT}} := by
  ext E
  simp only [mem_commutingHypergraph_edgeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hsub_not : ¬ E ⊆ ({1} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))) := by
      intro hsub
      have hle : E ⊆ {1, WithOne.coe rztF} := hsub.trans (by simp)
      have ha : WithOne.coe rztF ∈ E :=
        hE.le_of_ge (withOne_pairwise rztF) hle (by simp)
      have h1 := hsub ha
      simp at h1
    obtain ⟨g, hgE, hgne⟩ := Set.not_subset.mp hsub_not
    have hcases : g = WithOne.coe rztF ∨ g = WithOne.coe rztT := by
      cases g using WithOne.recOneCoe with
      | one => exact (hgne rfl).elim
      | coe u =>
        rcases u with ⟨_ | _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · left
      have hsub : E ⊆ {1, WithOne.coe rztF} :=
        fun y hy ↦ (withOne_commute_f_iff y).mp (hE.prop _ hgE y hy)
      exact Set.Subset.antisymm hsub (hE.le_of_ge (withOne_pairwise rztF) hsub)
    · right
      have hsub : E ⊆ {1, WithOne.coe rztT} :=
        fun y hy ↦ (withOne_commute_t_iff y).mp (hE.prop _ hgE y hy)
      exact Set.Subset.antisymm hsub (hE.le_of_ge (withOne_pairwise rztT) hsub)
  · rintro (rfl | rfl)
    · refine ⟨withOne_pairwise rztF, fun s hs hsub y hy ↦ ?_⟩
      exact (withOne_commute_f_iff y).mp (hs _ (hsub (by simp)) y hy)
    · refine ⟨withOne_pairwise rztT, fun s hs hsub y hy ↦ ?_⟩
      exact (withOne_commute_t_iff y).mp (hs _ (hsub (by simp)) y hy)

/-- In the commuting hypergraph of the three-element monoid
`WithOne (Semigroup.RightZeroSemigroup Bool)` (which has no zero element), the identity `1` has
degree `2`. -/
theorem commutingHypergraph_withOne_rightZeroTwo_degree_one :
    (commutingHypergraph (WithOne (Semigroup.RightZeroSemigroup Bool))).degree 1 = 2 := by
  have h1a : ({1, WithOne.coe rztF} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))) ≠
      {1, WithOne.coe rztT} := by
    intro h
    have ha : WithOne.coe rztF ∈
        ({1, WithOne.coe rztT} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))) :=
      h ▸ by simp
    rcases Set.mem_insert_iff.mp ha with h1 | ht
    · exact WithOne.coe_ne_one h1
    · exact rztF_ne_rztT (WithOne.coe_inj.mp (Set.mem_singleton_iff.mp ht))
  have hinc : (commutingHypergraph (WithOne (Semigroup.RightZeroSemigroup Bool))).incEdges 1 =
      {({1, WithOne.coe rztF} : Set (WithOne (Semigroup.RightZeroSemigroup Bool))),
        {1, WithOne.coe rztT}} := by
    ext e
    rw [Hypergraph.mem_incEdges_iff, commutingHypergraph_withOne_rightZeroTwo_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_pair h1a]

/-- Canonical copy of `⟨false⟩` inside `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))`. -/
abbrev rztA : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)) :=
  WithZero.coe (WithOne.coe rztF)

/-- Canonical copy of `⟨true⟩` inside `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))`. -/
abbrev rztB : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)) :=
  WithZero.coe (WithOne.coe rztT)

private lemma rztA_ne_zero : rztA ≠ 0 := WithZero.coe_ne_zero
private lemma rztA_ne_one : rztA ≠ 1 := fun h ↦
  WithOne.coe_ne_one (WithZero.coe_inj.mp h)
private lemma rztB_ne_zero : rztB ≠ 0 := WithZero.coe_ne_zero
private lemma rztB_ne_one : rztB ≠ 1 := fun h ↦
  WithOne.coe_ne_one (WithZero.coe_inj.mp h)
private lemma rztA_ne_rztB : rztA ≠ rztB := fun h ↦
  rztF_ne_rztT (WithOne.coe_inj.mp (WithZero.coe_inj.mp h))

private lemma not_commute_rztA_rztB : ¬ Commute rztA rztB := by
  intro h
  have heq : WithZero.coe (WithOne.coe rztF * WithOne.coe rztT) =
      WithZero.coe (WithOne.coe rztT * WithOne.coe rztF) := by
    rw [WithZero.coe_mul, WithZero.coe_mul]
    exact h.eq
  have heq' := WithZero.coe_inj.mp heq
  rw [← WithOne.coe_mul, ← WithOne.coe_mul, Semigroup.RightZeroSemigroup.mul_eq,
    Semigroup.RightZeroSemigroup.mul_eq] at heq'
  exact rztF_ne_rztT (WithOne.coe_inj.mp heq').symm

private lemma withZero_commute_a_iff
    (y : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) :
    Commute rztA y ↔
      y ∈ ({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) := by
  cases y using WithZero.recZeroCoe with
  | zero => simp [commute_iff_eq]
  | coe y =>
    cases y using WithOne.recOneCoe with
    | one =>
      change Commute rztA 1 ↔
        (1 : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) ∈ {0, 1, rztA}
      simp
    | coe u =>
      rcases u with ⟨_ | _⟩
      · change Commute rztA rztA ↔ rztA ∈ {0, 1, rztA}
        simp
      · change Commute rztA rztB ↔ rztB ∈ {0, 1, rztA}
        refine ⟨fun h ↦ (not_commute_rztA_rztB h).elim, ?_⟩
        rintro (h0 | h1 | hA)
        · exact (rztB_ne_zero h0).elim
        · exact (rztB_ne_one h1).elim
        · exact (rztA_ne_rztB (Set.mem_singleton_iff.mp hA).symm).elim

private lemma withZero_commute_b_iff
    (y : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) :
    Commute rztB y ↔
      y ∈ ({0, 1, rztB} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) := by
  cases y using WithZero.recZeroCoe with
  | zero => simp [commute_iff_eq]
  | coe y =>
    cases y using WithOne.recOneCoe with
    | one =>
      change Commute rztB 1 ↔
        (1 : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) ∈ {0, 1, rztB}
      simp
    | coe u =>
      rcases u with ⟨_ | _⟩
      · change Commute rztB rztA ↔ rztA ∈ {0, 1, rztB}
        refine ⟨fun h ↦ (not_commute_rztA_rztB h.symm).elim, ?_⟩
        rintro (h0 | h1 | hB)
        · exact (rztA_ne_zero h0).elim
        · exact (rztA_ne_one h1).elim
        · exact (rztA_ne_rztB (Set.mem_singleton_iff.mp hB)).elim
      · change Commute rztB rztB ↔ rztB ∈ {0, 1, rztB}
        simp

private lemma withZero_pairwise_a :
    ∀ x ∈ ({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
      ∀ y ∈ ({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
        Commute x y := by
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> simp [commute_iff_eq]

private lemma withZero_pairwise_b :
    ∀ x ∈ ({0, 1, rztB} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
      ∀ y ∈ ({0, 1, rztB} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
        Commute x y := by
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> simp [commute_iff_eq]

/-- Hyperedges of
`commutingHypergraph (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))`. -/
theorem commutingHypergraph_withZero_withOne_rightZeroTwo_edgeSet :
    E(commutingHypergraph (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) =
      {({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
        {0, 1, rztB}} := by
  ext E
  simp only [mem_commutingHypergraph_edgeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hsub_not :
        ¬ E ⊆ ({0, 1} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) := by
      intro hsub
      have hle : E ⊆ {0, 1, rztA} := hsub.trans (by simp [Set.insert_subset_iff])
      have ha : rztA ∈ E := hE.le_of_ge withZero_pairwise_a hle (by simp)
      rcases hsub ha with h0 | h1
      · exact rztA_ne_zero h0
      · exact rztA_ne_one (Set.mem_singleton_iff.mp h1)
    obtain ⟨g, hgE, hgne⟩ := Set.not_subset.mp hsub_not
    have hcases : g = rztA ∨ g = rztB := by
      cases g using WithZero.recZeroCoe with
      | zero => exact (hgne (by simp)).elim
      | coe g =>
        cases g using WithOne.recOneCoe with
        | one => exact (hgne (by simp)).elim
        | coe u =>
          rcases u with ⟨_ | _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · left
      have hsub : E ⊆ {0, 1, rztA} :=
        fun y hy ↦ (withZero_commute_a_iff y).mp (hE.prop rztA hgE y hy)
      exact Set.Subset.antisymm hsub (hE.le_of_ge withZero_pairwise_a hsub)
    · right
      have hsub : E ⊆ {0, 1, rztB} :=
        fun y hy ↦ (withZero_commute_b_iff y).mp (hE.prop rztB hgE y hy)
      exact Set.Subset.antisymm hsub (hE.le_of_ge withZero_pairwise_b hsub)
  · rintro (rfl | rfl)
    · refine ⟨withZero_pairwise_a, fun s hs hsub y hy ↦ ?_⟩
      exact (withZero_commute_a_iff y).mp (hs rztA (hsub (by simp)) y hy)
    · refine ⟨withZero_pairwise_b, fun s hs hsub y hy ↦ ?_⟩
      exact (withZero_commute_b_iff y).mp (hs rztB (hsub (by simp)) y hy)

private lemma rztA_set_ne_rztB_set :
    ({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) ≠
      {0, 1, rztB} := by
  intro h
  have ha :
      rztA ∈ ({0, 1, rztB} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))) :=
    h ▸ by simp
  rcases ha with h0 | h1 | hB
  · exact rztA_ne_zero h0
  · exact rztA_ne_one h1
  · exact rztA_ne_rztB (Set.mem_singleton_iff.mp hB)

private lemma incEdges_withZero_eq_pair
    {z : WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))}
    (hz1 : z ∈ ({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))))
    (hz2 : z ∈ ({0, 1, rztB} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))))) :
    (commutingHypergraph (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))).incEdges z =
      {({0, 1, rztA} : Set (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))),
        {0, 1, rztB}} := by
  ext e
  rw [Hypergraph.mem_incEdges_iff, commutingHypergraph_withZero_withOne_rightZeroTwo_edgeSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with rfl | rfl
  · exact hz1
  · exact hz2

/-- In the commuting hypergraph of `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))`, a
`4`-element `MonoidWithZero` with `NoZeroDivisors`, the identity element `1` has degree `2`. -/
theorem commutingHypergraph_withZero_withOne_rightZeroTwo_degree_one :
    (commutingHypergraph (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))).degree 1 = 2 :=
  by
  rw [Hypergraph.degree_def, incEdges_withZero_eq_pair (by simp) (by simp),
    Set.ncard_pair rztA_set_ne_rztB_set]

/-- In the commuting hypergraph of `WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))`, a
`4`-element `MonoidWithZero` with `NoZeroDivisors`, the zero element `0` has degree `2`. -/
theorem commutingHypergraph_withZero_withOne_rightZeroTwo_degree_zero :
    (commutingHypergraph (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)))).degree 0 = 2 :=
  by
  rw [Hypergraph.degree_def, incEdges_withZero_eq_pair (by simp) (by simp),
    Set.ncard_pair rztA_set_ne_rztB_set]

/-- Counterexample showing `NoZeroDivisors` alone does not prevent degree-`2` vertices in a
commuting hypergraph: there exists a `4`-element `MonoidWithZero` with `NoZeroDivisors` containing
a vertex of degree `2`. -/
theorem exists_finite_monoidWithZero_noZeroDivisors_degree_eq_two :
    ∃ (M : Type) (_ : Fintype M) (_ : MonoidWithZero M) (_ : NoZeroDivisors M) (z : M),
      Nat.card M = 4 ∧ (commutingHypergraph M).degree z = 2 := by
  let hfin : Fintype (WithZero (WithOne (Semigroup.RightZeroSemigroup Bool))) :=
    Fintype.ofEquiv (Option (Option Bool))
      (Equiv.optionCongr (Equiv.optionCongr (Semigroup.RightZeroSemigroup.equiv Bool))).symm
  exact ⟨WithZero (WithOne (Semigroup.RightZeroSemigroup Bool)), hfin, inferInstance,
    inferInstance, 1, card_withZero_withOne_rightZeroTwo,
    commutingHypergraph_withZero_withOne_rightZeroTwo_degree_one⟩

end ErratumCounterexample

section MatrixRemark

/-- The `2 × 2` real matrix `[[3, 4], [6, 8]]` from the $M_2(\mathbb{R})$ remark. -/
def matrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3
    | 0, 1 => 4
    | 1, 0 => 6
    | 1, 1 => 8

/-- The `2 × 2` real matrix `[[2, 0], [-3/4, 1]]` from the $M_2(\mathbb{R})$ remark. -/
noncomputable def matrixC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 0
    | 1, 0 => -3 / 4
    | 1, 1 => 1

/-- In $M_2(\mathbb{R})$, `matrixB * matrixC = matrixB`. -/
theorem matrixB_mul_matrixC_eq : matrixB * matrixC = matrixB := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matrixB, matrixC] <;> norm_num

/-- The matrices `matrixB` and `matrixC` in $M_2(\mathbb{R})$ do not commute. -/
theorem not_commute_matrixB_matrixC : ¬ Commute matrixB matrixC := by
  intro h
  have h00 : (matrixB * matrixC) 0 0 = (matrixC * matrixB) 0 0 := congrArg (fun M ↦ M 0 0) h.eq
  rw [matrixB_mul_matrixC_eq, Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp [matrixB, matrixC] at h00

/-- Although `matrixB` and `matrixC` do not commute, `matrixB` commutes with `matrixB * matrixC`. -/
theorem commute_matrixB_mul_matrixC : Commute matrixB (matrixB * matrixC) := by
  rw [matrixB_mul_matrixC_eq]

/-- `{matrixB, matrixB * matrixC}` lies in a hyperedge of
`commutingHypergraph (Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem exists_mem_commutingHypergraph_matrixB_mul :
    ∃ E ∈ E(commutingHypergraph (Matrix (Fin 2) (Fin 2) ℝ)),
      matrixB ∈ E ∧ matrixB * matrixC ∈ E := by
  have hcomm : ∀ x ∈ ({matrixB, matrixB * matrixC} : Set (Matrix (Fin 2) (Fin 2) ℝ)),
      ∀ y ∈ ({matrixB, matrixB * matrixC} : Set (Matrix (Fin 2) (Fin 2) ℝ)), Commute x y := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact Commute.refl _
    · exact commute_matrixB_mul_matrixC
    · exact commute_matrixB_mul_matrixC.symm
    · exact Commute.refl _
  obtain ⟨E, hE, hsub⟩ := exists_mem_commutingHypergraph_of_pairwise hcomm
  exact ⟨E, hE, hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ rfl)⟩

/-- Every hyperedge of `commutingHypergraph (Matrix (Fin 2) (Fin 2) ℝ)` containing `matrixB` also
contains `matrixB * matrixC`. -/
theorem mem_commutingHypergraph_matrixB_mul_mem {E : Set (Matrix (Fin 2) (Fin 2) ℝ)}
    (hE : E ∈ E(commutingHypergraph (Matrix (Fin 2) (Fin 2) ℝ))) (hB : matrixB ∈ E) :
    matrixB * matrixC ∈ E := by
  rw [eq_centralizer_of_mem_commutingHypergraph hE, Set.mem_centralizer_iff]
  intro M hM
  rw [matrixB_mul_matrixC_eq]
  exact ((mem_commutingHypergraph_edgeSet_iff.mp hE).prop M hM matrixB hB).eq

end MatrixRemark

end Papers.arxiv_2303_00546
