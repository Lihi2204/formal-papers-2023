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

public import PaperLib.GroupTheory.Torsion.CoHopfian
public import Papers.arxiv_2303_00546.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Enhanced Power Graphs and Enhanced Power Hypergraphs

This module formalizes Section 3 ("Enhanced power hypergraphs") and the Section 4 inclusion remark
of Cameron, Lakshmanan, and Ajith (`arXiv:2303.00546v1`), working strictly inside
`namespace Papers.arxiv_2303_00546` and reusing the canonical `SimpleGraph.cliqueHypergraph` and
`Rat.PruferGroup` carriers from `PaperLib`:

1. **Semigroup enhanced power graphs and enhanced power hypergraphs**: defines the common positive
   power-root relation `HasCommonPowerRoot`, the undirected enhanced power graph
   `semigroupEnhancedPowerGraph`, and the enhanced power hypergraph `enhancedPowerHypergraph`,
   proving the inclusion `semigroupPowerGraph_le_semigroupEnhancedPowerGraph`, the clique-hypergraph
   identification `enhancedPowerHypergraph_eq_cliqueHypergraph`, extension of pairwise
   root-comparable sets to hyperedges (`exists_mem_enhancedPowerHypergraph_of_pairwise`), and the
   Section 4 remark (`exists_mem_enhancedPowerHypergraph_superset_of_mem_powerHypergraph`).
2. **Torsion and finite group bridges**: proves that on any periodic group (`IsMulTorsion G`)—and
   hence on every finite group—`semigroupEnhancedPowerGraph G` coincides with
   `Group.enhancedPowerGraph G`, and `enhancedPowerHypergraph G` coincides with
   `(Group.enhancedPowerGraph G).cliqueHypergraph`.
3. **Pairwise-cyclic finite closure**: proves unconditionally for every group `G` (finite or
   infinite) that if `X : Set G` is finite and every pair `{a, b} ⊆ X` generates a cyclic
   subgroup, then `Subgroup.closure X` is cyclic (`isCyclic_closure_of_finite_of_pairwise`, along
   with the equivalent common-`zpowers` formulation).
4. **Maximal cyclic hyperedges and completeness on finite groups**: proves that for every finite
   group `G`, the hyperedges of `enhancedPowerHypergraph G` are precisely the underlying sets of
   maximal cyclic subgroups (`maximalCyclicSubgroupEquivEnhancedPowerHypergraph`),
   `E(enhancedPowerHypergraph G) = {Set.univ} ↔ IsCyclic G`, and every hyperedge of
   `powerHypergraph G` is contained in a maximal cyclic subgroup of `G`
   (`exists_isMaximalCyclicSubgroup_superset_of_mem_powerHypergraph`).
5. **Section 3 discrepancy witnesses**: exhibits three genuine counterexamples for informal remarks
   in Section 3:
   - On `Semigroup.FinMonogenic 4 1`, `g²` and `g³` satisfy `HasCommonPowerRoot` even though the
     subsemigroup they generate is not monogenic.
   - On `Multiplicative ℤ` (an infinite cyclic group),
     `E(enhancedPowerHypergraph (Multiplicative ℤ))`
     does not equal `{Set.univ}` under positive semigroup powers.
   - On the periodic Prüfer `2`-group `Multiplicative (Rat.PruferGroup 2)`, `IsMulTorsion` holds and
     `E(enhancedPowerHypergraph (Multiplicative (Rat.PruferGroup 2))) = {Set.univ}`, yet
     `Multiplicative (Rat.PruferGroup 2)` is neither cyclic nor admits any maximal cyclic subgroup.

## Main declarations

- `Papers.arxiv_2303_00546.HasCommonPowerRoot`,
  `Papers.arxiv_2303_00546.hasCommonPowerRoot_refl`,
  `Papers.arxiv_2303_00546.HasCommonPowerRoot.symm`,
  `Papers.arxiv_2303_00546.IsPowerComparable.hasCommonPowerRoot`,
  `Papers.arxiv_2303_00546.semigroupEnhancedPowerGraph`,
  `Papers.arxiv_2303_00546.semigroupPowerGraph_le_semigroupEnhancedPowerGraph`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph_eq_cliqueHypergraph`,
  `Papers.arxiv_2303_00546.exists_mem_enhancedPowerHypergraph_of_pairwise`,
  `Papers.arxiv_2303_00546.exists_mem_enhancedPowerHypergraph_superset_of_mem_powerHypergraph`
- `Papers.arxiv_2303_00546.semigroupHasCommonPowerRoot_iff_of_isMulTorsion`,
  `Papers.arxiv_2303_00546.semigroupEnhancedPowerGraph_eq_of_isMulTorsion`,
  `Papers.arxiv_2303_00546.semigroupEnhancedPowerGraph_eq`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph_eq_groupEnhancedPowerGraph_cliqueHypergraph`
  (and `_of_isMulTorsion`)
- `Papers.arxiv_2303_00546.isCyclic_closure_pair_iff_exists_zpowers`,
  `Papers.arxiv_2303_00546.isCyclic_closure_of_finite_of_pairwise`,
  `Papers.arxiv_2303_00546.isCyclic_closure_of_finite_of_pairwise_zpowers`
- `Papers.arxiv_2303_00546.mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic`,
  `Papers.arxiv_2303_00546.maximalCyclicSubgroupEquivEnhancedPowerHypergraph`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph_edgeSet_eq_singleton_univ_iff`,
  `Papers.arxiv_2303_00546.exists_isMaximalCyclicSubgroup_superset_of_mem_powerHypergraph`
- `Papers.arxiv_2303_00546.exists_finMonogenic_hasCommonPowerRoot_not_isMonogenic_closure`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph_multiplicative_int_edgeSet_ne_singleton_univ`,
  `Papers.arxiv_2303_00546.isMulTorsion_multiplicative_pruferGroup_two`,
  `Papers.arxiv_2303_00546.enhancedPowerHypergraph_multiplicative_pruferGroup_two_edgeSet`,
  `Papers.arxiv_2303_00546.not_isCyclic_multiplicative_pruferGroup_two`,
  `Papers.arxiv_2303_00546.not_isMaximalCyclicSubgroup_multiplicative_pruferGroup_two`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 3 (lines 199–206): `Papers.arxiv_2303_00546.HasCommonPowerRoot`,
    `Papers.arxiv_2303_00546.semigroupEnhancedPowerGraph`,
    `Papers.arxiv_2303_00546.enhancedPowerHypergraph`,
    `Papers.arxiv_2303_00546.enhancedPowerHypergraph_eq_cliqueHypergraph`.
  - Section 3 (lines 208–210):
    `Papers.arxiv_2303_00546.exists_finMonogenic_hasCommonPowerRoot_not_isMonogenic_closure`.
  - Section 3 (lines 212–214, citing `\cite[Lemma 32]{aacns}`):
    `Papers.arxiv_2303_00546.isCyclic_closure_of_finite_of_pairwise`,
    `Papers.arxiv_2303_00546.isCyclic_closure_of_finite_of_pairwise_zpowers`.
  - Section 3 (lines 216–220):
    `Papers.arxiv_2303_00546.mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic`,
    `Papers.arxiv_2303_00546.maximalCyclicSubgroupEquivEnhancedPowerHypergraph`,
    `Papers.arxiv_2303_00546.enhancedPowerHypergraph_edgeSet_eq_singleton_univ_iff`,
    `enhancedPowerHypergraph_multiplicative_int_edgeSet_ne_singleton_univ`,
    `Papers.arxiv_2303_00546.isMulTorsion_multiplicative_pruferGroup_two`,
    `Papers.arxiv_2303_00546.enhancedPowerHypergraph_multiplicative_pruferGroup_two_edgeSet`,
    `Papers.arxiv_2303_00546.not_isCyclic_multiplicative_pruferGroup_two`,
    `Papers.arxiv_2303_00546.not_isMaximalCyclicSubgroup_multiplicative_pruferGroup_two`.
  - Section 4 Remark (lines 244–246):
    `Papers.arxiv_2303_00546.exists_mem_enhancedPowerHypergraph_superset_of_mem_powerHypergraph`,
    `Papers.arxiv_2303_00546.exists_isMaximalCyclicSubgroup_superset_of_mem_powerHypergraph`.

## Formalization Notes

In `Hypergraphs.tex` (`arXiv:2303.00546v1`), Section 3 contains
three informal statements that require sharper conditions:
1. Lines 208–210 state that having a common power root is equivalent to `⟨a, b⟩` being a cyclic
   (monogenic) semigroup because "any subsemigroup of a cyclic semigroup is cyclic". Both claims
   fail in `Semigroup.FinMonogenic 4 1`: `g²` and `g³` share the common root `g`, yet the
   subsemigroup `⟨g², g³⟩ = {g², g³, g⁴}` is not monogenic.
2. Lines 216–220 conclude for arbitrary groups `G` that the hyperedges of `EPow_H(G)` are the
   maximal cyclic subgroups of `G`, and that `EPow_H(G)` has a single hyperedge containing all
   vertices iff `G` is cyclic. Under the positive-power definition (`ℕ+`), even on the infinite
   cyclic group `Multiplicative ℤ`, `1` and `-1` share no common positive power root so
   `E(enhancedPowerHypergraph (Multiplicative ℤ)) ≠ {Set.univ}`.
3. Even for periodic (torsion) groups—where positive semigroup powers agree with cyclic-subgroup
   membership—the infinite Prüfer `2`-group `Multiplicative (Rat.PruferGroup 2)` satisfies
   `E(enhancedPowerHypergraph (Multiplicative (Rat.PruferGroup 2))) = {Set.univ}` while being
   neither cyclic nor having any maximal cyclic subgroups; adding `[Finite G]` repairs both claims.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Semigroup Enhanced Power Graphs and Enhanced Power Hypergraphs -/

section EnhancedPowerHypergraph

variable {S : Type*} [Semigroup S]

/-- Two elements `a, b : S` of a semigroup *have a common power root* if there exists `c : S`
such that `c ^ m = a` and `c ^ n = b` for some positive integer exponents `m, n : ℕ+`. -/
def HasCommonPowerRoot (a b : S) : Prop :=
  ∃ c : S, (∃ m : ℕ+, Semigroup.ppow c m = a) ∧ (∃ n : ℕ+, Semigroup.ppow c n = b)

/-- Definitional unfolding of `HasCommonPowerRoot`. -/
lemma hasCommonPowerRoot_def (a b : S) :
    HasCommonPowerRoot a b ↔
      ∃ c : S, (∃ m : ℕ+, Semigroup.ppow c m = a) ∧
        (∃ n : ℕ+, Semigroup.ppow c n = b) := Iff.rfl

@[simp, grind =]
theorem hasCommonPowerRoot_iff {a b : S} :
    HasCommonPowerRoot a b ↔
      ∃ c : S, (∃ m : ℕ+, Semigroup.ppow c m = a) ∧
        (∃ n : ℕ+, Semigroup.ppow c n = b) := Iff.rfl

/-- Every semigroup element has itself as a common positive power root via exponent `1`. -/
@[refl]
theorem hasCommonPowerRoot_refl (a : S) : HasCommonPowerRoot a a :=
  ⟨a, ⟨1, Semigroup.ppow_one a⟩, ⟨1, Semigroup.ppow_one a⟩⟩

@[symm]
theorem HasCommonPowerRoot.symm {a b : S} (h : HasCommonPowerRoot a b) : HasCommonPowerRoot b a :=
  let ⟨c, ha, hb⟩ := h
  ⟨c, hb, ha⟩

/-- Power-comparable elements of a semigroup have a common power root. -/
theorem IsPowerComparable.hasCommonPowerRoot {a b : S} (h : IsPowerComparable a b) :
    HasCommonPowerRoot a b := by
  rw [isPowerComparable_iff] at h
  rcases h with ⟨m, hm⟩ | ⟨n, hn⟩
  · exact ⟨a, ⟨1, Semigroup.ppow_one a⟩, ⟨m, hm⟩⟩
  · exact ⟨b, ⟨n, hn⟩, ⟨1, Semigroup.ppow_one b⟩⟩

variable (S) in
/-- The *enhanced power graph* $\mathrm{EPow}(S)$ of a semigroup `S`: distinct elements `a ≠ b`
are adjacent iff they share a common positive power root `c : S`. -/
def semigroupEnhancedPowerGraph : SimpleGraph S where
  Adj a b := a ≠ b ∧ HasCommonPowerRoot a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (S) in
/-- Definitional expansion of `semigroupEnhancedPowerGraph`. -/
lemma semigroupEnhancedPowerGraph_def :
    semigroupEnhancedPowerGraph S =
      { Adj := fun a b ↦ a ≠ b ∧ HasCommonPowerRoot a b
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem semigroupEnhancedPowerGraph_adj {a b : S} :
    (semigroupEnhancedPowerGraph S).Adj a b ↔ a ≠ b ∧ HasCommonPowerRoot a b := Iff.rfl

variable (S) in
/-- The semigroup power graph `semigroupPowerGraph S` is a spanning subgraph of
`semigroupEnhancedPowerGraph S`. -/
theorem semigroupPowerGraph_le_semigroupEnhancedPowerGraph :
    semigroupPowerGraph S ≤ semigroupEnhancedPowerGraph S := by
  intro a b h
  rw [semigroupPowerGraph_adj] at h
  exact ⟨h.1, h.2.hasCommonPowerRoot⟩

variable (S) in
/-- The *enhanced power hypergraph* $\mathrm{EPow}_H(S)$ of a semigroup `S`: vertex set `Set.univ`
and hyperedges given by maximal subsets `E ⊆ S` whose elements pairwise have a common positive
power root. -/
def enhancedPowerHypergraph : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (S) in
/-- Definitional expansion of `enhancedPowerHypergraph`. -/
lemma enhancedPowerHypergraph_def :
    enhancedPowerHypergraph S =
      ⟨Set.univ,
        {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem enhancedPowerHypergraph_vertexSet : V(enhancedPowerHypergraph S) = Set.univ := rfl

/-- The hyperedge set of `enhancedPowerHypergraph S` consists of maximal subsets whose elements
pairwise have a common positive power root. -/
theorem enhancedPowerHypergraph_edgeSet :
    E(enhancedPowerHypergraph S) =
      {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) E} := rfl

@[simp, grind =]
theorem mem_enhancedPowerHypergraph_edgeSet_iff {E : Set S} :
    E ∈ E(enhancedPowerHypergraph S) ↔
      Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) E := Iff.rfl

/-- A subset `s : Set S` satisfies pairwise `HasCommonPowerRoot` if and only if it is a clique in
`semigroupEnhancedPowerGraph S`. -/
theorem forall_hasCommonPowerRoot_iff_isClique {s : Set S} :
    (∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) ↔ (semigroupEnhancedPowerGraph S).IsClique s := by
  refine ⟨fun h a ha b hb hab ↦ ⟨hab, h a ha b hb⟩, fun h a ha b hb ↦ ?_⟩
  by_cases hab : a = b
  · exact hab ▸ hasCommonPowerRoot_refl a
  · exact (h ha hb hab).2

variable (S) in
/-- The enhanced power hypergraph `enhancedPowerHypergraph S` coincides with the maximal-clique
hypergraph `(semigroupEnhancedPowerGraph S).cliqueHypergraph`. -/
theorem enhancedPowerHypergraph_eq_cliqueHypergraph :
    enhancedPowerHypergraph S = (semigroupEnhancedPowerGraph S).cliqueHypergraph := by
  ext x
  · rfl
  · simp only [mem_enhancedPowerHypergraph_edgeSet_iff,
      SimpleGraph.mem_cliqueHypergraph_edgeSet_iff, forall_hasCommonPowerRoot_iff_isClique]

/-- Two distinct vertices are adjacent in `enhancedPowerHypergraph S` if and only if they are
adjacent in `semigroupEnhancedPowerGraph S`. -/
theorem enhancedPowerHypergraph_adj_iff {a b : S} (hab : a ≠ b) :
    (enhancedPowerHypergraph S).Adj a b ↔ (semigroupEnhancedPowerGraph S).Adj a b := by
  rw [enhancedPowerHypergraph_eq_cliqueHypergraph, cliqueHypergraph_adj_iff hab]

/-- Every subset `s ⊆ S` whose elements pairwise have a common positive power root is contained in
a hyperedge of `enhancedPowerHypergraph S`. -/
theorem exists_mem_enhancedPowerHypergraph_of_pairwise {s : Set S}
    (hs : ∀ a ∈ s, ∀ b ∈ s, HasCommonPowerRoot a b) :
    ∃ E ∈ E(enhancedPowerHypergraph S), s ⊆ E := by
  rw [enhancedPowerHypergraph_eq_cliqueHypergraph]
  exact exists_mem_cliqueHypergraph_of_isClique (forall_hasCommonPowerRoot_iff_isClique.mp hs)

/-- **Section 4 Remark**: every hyperedge of `powerHypergraph S` is contained in a hyperedge of
`enhancedPowerHypergraph S`. -/
theorem exists_mem_enhancedPowerHypergraph_superset_of_mem_powerHypergraph
    {E : Set S} (hE : E ∈ E(powerHypergraph S)) :
    ∃ F ∈ E(enhancedPowerHypergraph S), E ⊆ F :=
  exists_mem_enhancedPowerHypergraph_of_pairwise fun _ ha _ hb ↦
    ((mem_powerHypergraph_edgeSet_iff.mp hE).prop _ ha _ hb).hasCommonPowerRoot

end EnhancedPowerHypergraph

/-! ### 2. Torsion and Finite Group Bridges -/

section TorsionEnhancedPowerBridge

variable {G : Type*} [Group G]

/-- In any periodic (torsion) group `G`, two elements have a common positive power root if and only
if they belong to a common cyclic subgroup. -/
theorem semigroupHasCommonPowerRoot_iff_of_isMulTorsion (hG : IsMulTorsion G) {u v : G} :
    HasCommonPowerRoot u v ↔
      ∃ z : G, u ∈ Subgroup.zpowers z ∧ v ∈ Subgroup.zpowers z := by
  rw [hasCommonPowerRoot_iff]
  refine exists_congr fun z ↦ and_congr ?_ ?_
  · exact exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (hG z)
  · exact exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (hG z)

/-- On any periodic (torsion) group `G`, `semigroupEnhancedPowerGraph G` coincides with
`Group.enhancedPowerGraph G`. -/
theorem semigroupEnhancedPowerGraph_eq_of_isMulTorsion (hG : IsMulTorsion G) :
    semigroupEnhancedPowerGraph G = Group.enhancedPowerGraph G := by
  ext u v
  rw [semigroupEnhancedPowerGraph_adj, Group.enhancedPowerGraph_adj,
    semigroupHasCommonPowerRoot_iff_of_isMulTorsion hG]

variable (G) in
/-- On any finite group `G`, `semigroupEnhancedPowerGraph G` coincides with
`Group.enhancedPowerGraph G`. -/
theorem semigroupEnhancedPowerGraph_eq [Finite G] :
    semigroupEnhancedPowerGraph G = Group.enhancedPowerGraph G :=
  semigroupEnhancedPowerGraph_eq_of_isMulTorsion fun x ↦ isOfFinOrder_of_finite x

/-- On any periodic (torsion) group `G`, `enhancedPowerHypergraph G` coincides with the clique
hypergraph `(Group.enhancedPowerGraph G).cliqueHypergraph`. -/
theorem enhancedPowerHypergraph_eq_groupEnhancedPowerGraph_cliqueHypergraph_of_isMulTorsion
    (hG : IsMulTorsion G) :
    enhancedPowerHypergraph G = (Group.enhancedPowerGraph G).cliqueHypergraph := by
  rw [enhancedPowerHypergraph_eq_cliqueHypergraph,
    semigroupEnhancedPowerGraph_eq_of_isMulTorsion hG]

variable (G) in
/-- On any finite group `G`, `enhancedPowerHypergraph G` equals the clique hypergraph of
`Group.enhancedPowerGraph G`. -/
theorem enhancedPowerHypergraph_eq_groupEnhancedPowerGraph_cliqueHypergraph [Finite G] :
    enhancedPowerHypergraph G = (Group.enhancedPowerGraph G).cliqueHypergraph := by
  rw [enhancedPowerHypergraph_eq_cliqueHypergraph, semigroupEnhancedPowerGraph_eq]

end TorsionEnhancedPowerBridge

/-! ### 3. Aalipour–Akbari–Cameron–Nikandish–Shaveisi Pairwise-Cyclic Closure Theorem -/

section PairwiseCyclicClosure

open scoped DirectSum

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} {s : Finset ι}
    {m : ι → ℕ} {k : ℕ} (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (hdvd : ∀ i ∈ s, m i ∣ k) : (∏ i ∈ s, m i) ∣ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_t : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hcop_at : Nat.Coprime (m a) (∏ i ∈ t, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) fun heq ↦ ha (heq ▸ hi)
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih hcop_t fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

private lemma isAddCyclic_pi_zmod_of_pairwise_coprime {ι : Type*} [Finite ι]
    {m : ι → ℕ} (hm : ∀ i, 0 < m i) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) :
    IsAddCyclic (∀ i : ι, ZMod (m i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  let g : ∀ i : ι, ZMod (m i) := fun _ ↦ 1
  refine isAddCyclic_of_addOrderOf_eq_card g ?_
  have hord : addOrderOf g = ∏ i : ι, m i := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, g, mul_one,
        ZMod.natCast_eq_zero_iff]
      exact Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    · refine prod_dvd_of_pairwise_coprime (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ ?_
      rw [← ZMod.natCast_eq_zero_iff]
      have h0 : addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero g
      simpa [g] using congrFun h0 i
  simpa [Nat.card_pi, ZMod.card] using hord

private lemma zmod_cast_surj {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ m) :
    Function.Surjective (ZMod.castHom hdvd (ZMod p)).toAddMonoidHom := fun a ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨(a.val : ZMod m), by simp⟩

private lemma exists_surj_zmod_prod_of_fg_of_not_isAddCyclic {B : Type*} [AddCommGroup B]
    [AddGroup.FG B] (hnc : ¬ IsAddCyclic B) :
    ∃ (p : ℕ), p.Prime ∧ ∃ φ : B →+ ZMod p × ZMod p, Function.Surjective φ := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod B
  by_cases hn2 : 2 ≤ n
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have h' : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    let proj : (Fin n →₀ ℤ) × (⨁ i : ι, ZMod (p i ^ e i)) →+ ZMod 2 × ZMod 2 :=
      { toFun := fun x ↦ ((x.1 i0 : ZMod 2), (x.1 i1 : ZMod 2))
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [Int.cast_add] }
    refine ⟨2, Nat.prime_two, proj.comp eqv.toAddMonoidHom, fun ⟨a, b⟩ ↦
      ⟨eqv.symm (Finsupp.single i0 (a.val : ℤ) + Finsupp.single i1 (b.val : ℤ), 0), by
        simp [proj, hi01, hi01.symm]⟩⟩
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · by_cases hpair : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ e i₁ ≠ 0 ∧ e i₂ ≠ 0 ∧ p i₁ = p i₂
      · obtain ⟨i₁, i₂, hne, he1, he2, hpeq⟩ := hpair
        let p₀ := p i₁
        have hp₀ : p₀.Prime := hp i₁
        have hdvd1 : p₀ ∣ p i₁ ^ e i₁ := dvd_pow_self p₀ he1
        have hdvd2 : p₀ ∣ p i₂ ^ e i₂ := hpeq ▸ dvd_pow_self (p i₁) he2
        let c1 := (ZMod.castHom hdvd1 (ZMod p₀)).toAddMonoidHom
        let c2 := (ZMod.castHom hdvd2 (ZMod p₀)).toAddMonoidHom
        let proj : (Fin 0 →₀ ℤ) × (⨁ i : ι, ZMod (p i ^ e i)) →+ ZMod p₀ × ZMod p₀ :=
          { toFun := fun x ↦ (c1 (x.2 i₁), c2 (x.2 i₂))
            map_zero' := by simp
            map_add' := fun x y ↦ by simp [map_add] }
        refine ⟨p₀, hp₀, proj.comp eqv.toAddMonoidHom, fun ⟨a, b⟩ ↦ ?_⟩
        obtain ⟨a', ha'⟩ := zmod_cast_surj hp₀ hdvd1 a
        obtain ⟨b', hb'⟩ := zmod_cast_surj hp₀ hdvd2 b
        refine ⟨eqv.symm (0, DirectSum.of _ i₁ a' + DirectSum.of _ i₂ b'), ?_⟩
        rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, eqv.apply_symm_apply]
        exact Prod.ext (by simpa [proj, c1, DirectSum.of_eq_of_ne, hne, hne.symm] using ha')
          (by simpa [proj, c2, DirectSum.of_eq_of_ne, hne, hne.symm] using hb')
      · exfalso
        apply hnc
        push Not at hpair
        have hcop : Pairwise fun i j ↦ Nat.Coprime (p i ^ e i) (p j ^ e j) := by
          intro i j hij
          by_cases hei : e i = 0; · simp [hei]
          by_cases hej : e j = 0; · simp [hej]
          exact ((hp i).coprime_iff_not_dvd.mpr fun hdvd ↦ hpair i j hij hei hej
            (((Nat.dvd_prime (hp j)).mp hdvd).resolve_left (hp i).ne_one)).pow _ _
        let eTot : B ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
          eqv.trans ((AddEquiv.uniqueProd).trans (DirectSum.addEquivProd fun i ↦ ZMod (p i ^ e i)))
        exact (AddEquiv.isAddCyclic eTot).mpr
          (isAddCyclic_pi_zmod_of_pairwise_coprime (fun i ↦ pow_pos (hp i).pos (e i)) hcop)
    · by_cases he : ∃ i : ι, e i ≠ 0
      · obtain ⟨i, hei⟩ := he
        let p₀ := p i
        have hp₀ : p₀.Prime := hp i
        have : NeZero p₀ := ⟨hp₀.ne_zero⟩
        let c := (ZMod.castHom (dvd_pow_self p₀ hei) (ZMod p₀)).toAddMonoidHom
        let proj : (Fin 1 →₀ ℤ) × (⨁ j : ι, ZMod (p j ^ e j)) →+ ZMod p₀ × ZMod p₀ :=
          { toFun := fun x ↦ ((x.1 0 : ZMod p₀), c (x.2 i))
            map_zero' := by simp
            map_add' := fun x y ↦ by simp [Int.cast_add, map_add] }
        refine ⟨p₀, hp₀, proj.comp eqv.toAddMonoidHom, fun ⟨a, b⟩ ↦ ?_⟩
        obtain ⟨b', hb'⟩ := zmod_cast_surj hp₀ (dvd_pow_self p₀ hei) b
        refine ⟨eqv.symm (Finsupp.single 0 (a.val : ℤ), DirectSum.of _ i b'), ?_⟩
        rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, eqv.apply_symm_apply]
        exact Prod.ext (by simp [proj]) (by simpa [proj, c] using hb')
      · exfalso
        apply hnc
        push Not at he
        have hsub_ds : Subsingleton (⨁ i : ι, ZMod (p i ^ e i)) := ⟨fun x y ↦
          DFinsupp.ext fun i ↦ @Subsingleton.elim _
            (by rw [he i, pow_zero]; exact (ZMod.subsingleton_iff.mpr rfl)) (x i) (y i)⟩
        have : Unique (⨁ i : ι, ZMod (p i ^ e i)) := uniqueOfSubsingleton 0
        let eTot : B ≃+ ℤ := eqv.trans ((AddEquiv.prodUnique).trans
          (Finsupp.addEquivFunOnFinite.trans (AddEquiv.funUnique (Fin 1) ℤ)))
        exact (AddEquiv.isAddCyclic eTot).mpr inferInstance

private lemma isCyclic_of_fg_of_comm_of_pairwise {A : Type*} [CommGroup A] [Group.FG A]
    {S : Set A} (hgen : Subgroup.closure S = ⊤)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, IsCyclic (Subgroup.closure ({a, b} : Set A))) :
    IsCyclic A := by
  by_contra hnc
  have hnc_add : ¬ IsAddCyclic (Additive A) := fun h ↦ hnc (isAddCyclic_additive_iff.mp h)
  have hfg_add : AddGroup.FG (Additive A) := GroupFG.iff_add_fg.mp inferInstance
  obtain ⟨p, hp, φ, hsurj⟩ := exists_surj_zmod_prod_of_fg_of_not_isAddCyclic hnc_add
  have : Fact p.Prime := ⟨hp⟩
  let S_add : Set (ZMod p × ZMod p) := (fun x : A ↦ φ (Additive.ofMul x)) '' S
  have hS_gen : AddSubgroup.closure S_add = ⊤ := by
    have himg : Additive.ofMul '' S = Additive.toMul ⁻¹' S := by
      ext x; exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨Additive.toMul x, hx, rfl⟩⟩
    have h1 : AddSubgroup.closure (Additive.ofMul '' S) = ⊤ := by
      rw [himg]
      simpa [Subgroup.toAddSubgroup_closure] using congrArg Subgroup.toAddSubgroup hgen
    rw [AddSubgroup.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hmap : AddSubgroup.map φ (AddSubgroup.closure (Additive.ofMul '' S)) =
        AddSubgroup.closure S_add := by rw [AddMonoidHom.map_closure, ← Set.image_comp]; rfl
    exact hmap ▸ AddSubgroup.mem_map_of_mem φ (h1 ▸ AddSubgroup.mem_top x)
  have hne_zero : ∃ u ∈ S_add, u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : AddSubgroup.closure S_add = ⊥ := AddSubgroup.closure_eq_bot_iff.mpr hall
    rw [hS_gen] at hbot
    exact (by simp [one_ne_zero] : ((1 : ZMod p), (0 : ZMod p)) ≠ (0, 0))
      (AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_top _))
  obtain ⟨u, ⟨a, haS, rfl⟩, hu0⟩ := hne_zero
  set u₀ := φ (Additive.ofMul a)
  have hp_smul : ∀ z : ZMod p × ZMod p, p • z = 0 := fun z ↦ by ext <;> simp [nsmul_eq_mul]
  have hu_ord : addOrderOf u₀ = p := addOrderOf_eq_prime (p := p) (hp := ⟨hp⟩) (hp_smul u₀) hu0
  have hzmult_ne_top : AddSubgroup.zmultiples u₀ ≠ ⊤ := by
    intro htop
    have hcard_eq : Nat.card (AddSubgroup.zmultiples u₀) = Nat.card (ZMod p × ZMod p) := by
      rw [htop]
      exact Nat.card_congr (Equiv.Set.univ _)
    rw [Nat.card_zmultiples, hu_ord, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card] at hcard_eq
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hv_ex : ∃ v ∈ S_add, v ∉ AddSubgroup.zmultiples u₀ := by
    by_contra hsub
    push Not at hsub
    have hle : AddSubgroup.closure S_add ≤ AddSubgroup.zmultiples u₀ :=
      (AddSubgroup.closure_le _).mpr hsub
    rw [hS_gen] at hle
    exact hzmult_ne_top (top_unique hle)
  obtain ⟨v, ⟨b, hbS, rfl⟩, hv_not⟩ := hv_ex
  set v₀ := φ (Additive.ofMul b)
  let H : AddSubgroup (ZMod p × ZMod p) := AddSubgroup.closure ({u₀, v₀} : Set (ZMod p × ZMod p))
  have hcyc_ab : IsCyclic (Subgroup.closure ({a, b} : Set A)) := hpair a haS b hbS
  have hcyc_ab_add : IsAddCyclic (AddSubgroup.closure ({Additive.ofMul a, Additive.ofMul b} :
      Set (Additive A))) := by
    have heq : (Subgroup.closure ({a, b} : Set A)).toAddSubgroup =
        AddSubgroup.closure ({Additive.ofMul a, Additive.ofMul b} : Set (Additive A)) := by
      rw [Subgroup.toAddSubgroup_closure]
      rfl
    rw [← heq]
    exact isAddCyclic_additive_iff.mpr hcyc_ab
  let Kadd := AddSubgroup.closure ({Additive.ofMul a, Additive.ofMul b} : Set (Additive A))
  let ψ : Kadd →+ H :=
    (φ.comp Kadd.subtype).codRestrict H fun x ↦ by
      have hx : (x : Additive A) ∈ Kadd := x.2
      have hmap : AddSubgroup.map φ Kadd = H := by
        rw [AddMonoidHom.map_closure]
        simp [H, u₀, v₀]
      exact hmap ▸ AddSubgroup.mem_map_of_mem φ hx
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ AddSubgroup.map φ Kadd := by
      rwa [AddMonoidHom.map_closure, Set.image_pair]
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hH_cyc : IsAddCyclic H := isAddCyclic_of_surjective ψ hψ_surj
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp hH_cyc
  have hg_dvd : addOrderOf g ∣ p := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact Subtype.ext (hp_smul (g : ZMod p × ZMod p))
  have hcard_le : Nat.card H ≤ p := by
    rw [← hg]
    exact Nat.le_of_dvd hp.pos hg_dvd
  have hlt_sub : AddSubgroup.zmultiples u₀ < H := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure (Set.mem_insert u₀ {v₀})
    · intro heq
      exact hv_not (heq ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem u₀ rfl))
  have hcard_lt : Nat.card (AddSubgroup.zmultiples u₀) < Nat.card H :=
    (Set.toFinite (H : Set (ZMod p × ZMod p))).card_lt_card (SetLike.coe_ssubset_coe.mpr hlt_sub)
  rw [Nat.card_zmultiples, hu_ord] at hcard_lt
  omega

variable {G : Type*} [Group G]

/-- Two elements `a, b : G` generate a cyclic subgroup `Subgroup.closure {a, b}` if and only if
they lie in a common cyclic subgroup `Subgroup.zpowers z`. -/
theorem isCyclic_closure_pair_iff_exists_zpowers {a b : G} :
    IsCyclic (Subgroup.closure ({a, b} : Set G)) ↔
      ∃ z : G, a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp h
    exact ⟨z, hz ▸ Subgroup.subset_closure (by simp), hz ▸ Subgroup.subset_closure (by simp)⟩
  · rintro ⟨z, ha, hb⟩
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.zpowers z :=
      (Subgroup.closure_le _).mpr (by rintro x (rfl | rfl) <;> assumption)
    exact Subgroup.isCyclic_of_le hle

private lemma commute_of_isCyclic_closure_pair {a b : G}
    (h : IsCyclic (Subgroup.closure ({a, b} : Set G))) : Commute a b := by
  obtain ⟨z, ha, hb⟩ := isCyclic_closure_pair_iff_exists_zpowers.mp h
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact (Commute.refl z).zpow_left i |>.zpow_right j

/-- **Aalipour–Akbari–Cameron–Nikandish–Shaveisi Pairwise-Cyclic Closure Theorem**: for any group
`G` (finite or infinite) and any finite subset `X : Set G` such that every pair `{a, b} ⊆ X`
generates a cyclic subgroup, the subgroup `Subgroup.closure X` is cyclic. -/
theorem isCyclic_closure_of_finite_of_pairwise {X : Set G} (hX : X.Finite)
    (hpair : ∀ a ∈ X, ∀ b ∈ X, IsCyclic (Subgroup.closure ({a, b} : Set G))) :
    IsCyclic (Subgroup.closure X) := by
  let K := Subgroup.closure X
  have hcomm : IsMulCommutative K :=
    Subgroup.isMulCommutative_closure fun a ha b hb _ ↦
      commute_of_isCyclic_closure_pair (hpair a ha b hb)
  let commK : CommGroup K := { (inferInstance : Group K) with mul_comm := hcomm.is_comm.comm }
  let S : Set K := K.subtype ⁻¹' X
  have hSgen : Subgroup.closure S = ⊤ := Subgroup.closure_preimage_eq_top X
  have hFG : @Group.FG K commK.toGroup :=
    Group.fg_iff.mpr ⟨S, hSgen, hX.preimage Subtype.val_injective.injOn⟩
  refine @isCyclic_of_fg_of_comm_of_pairwise K commK hFG S hSgen fun a ha b hb ↦ ?_
  have hpair_ab : IsCyclic (Subgroup.closure ({(a : G), (b : G)} : Set G)) := hpair a ha b hb
  let Hsub : Subgroup K := Subgroup.closure ({a, b} : Set K)
  have heq : Subgroup.map K.subtype Hsub = Subgroup.closure ({(a : G), (b : G)} : Set G) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  let e : Hsub ≃* Subgroup.closure ({(a : G), (b : G)} : Set G) :=
    (Subgroup.equivMapOfInjective Hsub K.subtype K.subtype_injective).trans
      (MulEquiv.subgroupCongr heq)
  exact (MulEquiv.isCyclic e).mpr hpair_ab

/-- Equivalent common-`zpowers` formulation of `isCyclic_closure_of_finite_of_pairwise`: if
`X : Set G` is finite and any two elements of `X` lie in a common cyclic subgroup
`Subgroup.zpowers z`, then `Subgroup.closure X` is cyclic. -/
theorem isCyclic_closure_of_finite_of_pairwise_zpowers {X : Set G} (hX : X.Finite)
    (hpair : ∀ a ∈ X, ∀ b ∈ X, ∃ z : G, a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z) :
    IsCyclic (Subgroup.closure X) :=
  isCyclic_closure_of_finite_of_pairwise hX fun a ha b hb ↦
    isCyclic_closure_pair_iff_exists_zpowers.mpr (hpair a ha b hb)

end PairwiseCyclicClosure

/-! ### 4. Maximal Cyclic Subgroups and Single-Hyperedge Characterization for Finite Groups -/

section MaximalCyclicHyperedges

variable {G : Type*} [Group G]

/-- In any finite group `G`, a subset `E : Set G` is a hyperedge of `enhancedPowerHypergraph G`
if and only if `E` is the underlying set of a maximal cyclic subgroup `M ≤ G`. -/
theorem mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic [Finite G] {E : Set G} :
    E ∈ E(enhancedPowerHypergraph G) ↔
      ∃ M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ (M : Set G) = E := by
  rw [mem_enhancedPowerHypergraph_edgeSet_iff]
  have htor : IsMulTorsion G := fun x ↦ isOfFinOrder_of_finite x
  simp_rw [semigroupHasCommonPowerRoot_iff_of_isMulTorsion htor]
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hcyc : IsCyclic (Subgroup.closure E) :=
      isCyclic_closure_of_finite_of_pairwise_zpowers (Set.toFinite E) hE.prop
    have hsub : E ⊆ (Subgroup.closure E : Set G) := Subgroup.subset_closure
    have hclique : ∀ a ∈ (Subgroup.closure E : Set G), ∀ b ∈ (Subgroup.closure E : Set G),
        ∃ z : G, a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z := by
      intro a ha b hb
      obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hcyc
      exact ⟨z, hz ▸ ha, hz ▸ hb⟩
    have hEq : (Subgroup.closure E : Set G) = E :=
      Set.Subset.antisymm (hE.le_of_ge hclique hsub) hsub
    refine ⟨Subgroup.closure E, ⟨hcyc, fun K hK hle ↦ ?_⟩, hEq⟩
    have hKclique : ∀ a ∈ (K : Set G), ∀ b ∈ (K : Set G),
        ∃ z : G, a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z := by
      intro a ha b hb
      obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hK
      exact ⟨z, hz ▸ ha, hz ▸ hb⟩
    have hEK : E ⊆ (K : Set G) := hEq ▸ (hle : (Subgroup.closure E : Set G) ≤ K)
    exact le_antisymm hle fun x hx ↦ Subgroup.subset_closure (hE.le_of_ge hKclique hEK hx)
  · rintro ⟨M, hM, rfl⟩
    refine ⟨fun a ha b hb ↦ ?_, fun s hs hMs ↦ ?_⟩
    · obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hM.isCyclic
      exact ⟨z, hz ▸ ha, hz ▸ hb⟩
    · have hscyc : IsCyclic (Subgroup.closure s) :=
        isCyclic_closure_of_finite_of_pairwise_zpowers (Set.toFinite s) hs
      have hMle : M ≤ Subgroup.closure s := fun x hx ↦ Subgroup.subset_closure (hMs hx)
      have heq : M = Subgroup.closure s := hM.eq_of_le hscyc hMle
      intro x hx
      rw [heq]
      exact Subgroup.subset_closure hx

variable (G) in
/-- For any finite group `G`, canonical bijection between maximal cyclic subgroups of `G` and
hyperedges of `enhancedPowerHypergraph G`. -/
def maximalCyclicSubgroupEquivEnhancedPowerHypergraph [Finite G] :
    {M : Subgroup G // Group.IsMaximalCyclicSubgroup M} ≃ E(enhancedPowerHypergraph G) where
  toFun M :=
    ⟨(M.1 : Set G), mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic.mpr ⟨M.1, M.2,
      rfl⟩⟩
  invFun E :=
    ⟨Subgroup.closure (E : Set G), by
      obtain ⟨M, hM, hME⟩ := mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic.mp E.2
      rwa [← hME, Subgroup.closure_eq]⟩
  left_inv M := Subtype.ext (Subgroup.closure_eq M.1)
  right_inv E := by
    apply Subtype.ext
    dsimp only
    obtain ⟨M, -, hME⟩ := mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic.mp E.2
    rw [← hME, Subgroup.closure_eq]

@[simp, grind =]
theorem coe_maximalCyclicSubgroupEquivEnhancedPowerHypergraph_apply [Finite G]
    (M : {M : Subgroup G // Group.IsMaximalCyclicSubgroup M}) :
    ((maximalCyclicSubgroupEquivEnhancedPowerHypergraph G M :
      E(enhancedPowerHypergraph G)) : Set G) = (M.1 : Set G) := rfl

@[simp, grind =]
theorem coe_maximalCyclicSubgroupEquivEnhancedPowerHypergraph_symm_apply [Finite G]
    (E : E(enhancedPowerHypergraph G)) :
    ((maximalCyclicSubgroupEquivEnhancedPowerHypergraph G).symm E).1 =
      Subgroup.closure (E : Set G) := rfl

variable (G) in
/-- For any finite group `G`, `enhancedPowerHypergraph G` has the single hyperedge `Set.univ` if
and only if `G` is cyclic. -/
theorem enhancedPowerHypergraph_edgeSet_eq_singleton_univ_iff [Finite G] :
    E(enhancedPowerHypergraph G) = {Set.univ} ↔ IsCyclic G := by
  refine ⟨fun h ↦ ?_, fun hcyc ↦ ?_⟩
  · have huniv : (Set.univ : Set G) ∈ E(enhancedPowerHypergraph G) := by
      rw [h]; exact Set.mem_singleton _
    obtain ⟨M, hM, hMeq⟩ := mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic.mp huniv
    have htop : M = ⊤ := SetLike.coe_injective (by simp [hMeq])
    have : IsCyclic M := hM.isCyclic
    subst htop
    exact isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective
  · ext E
    rw [mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic, Set.mem_singleton_iff]
    simp_rw [Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic]
    exact ⟨by rintro ⟨M, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨⊤, rfl, rfl⟩⟩

/-- **Section 4 Remark**: in any finite group `G`, every hyperedge of `powerHypergraph G` is
contained in a maximal cyclic subgroup of `G`. -/
theorem exists_isMaximalCyclicSubgroup_superset_of_mem_powerHypergraph
    [Finite G] {E : Set G} (hE : E ∈ E(powerHypergraph G)) :
    ∃ M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ E ⊆ (M : Set G) := by
  obtain ⟨F, hF, hEF⟩ := exists_mem_enhancedPowerHypergraph_superset_of_mem_powerHypergraph hE
  obtain ⟨M, hM, rfl⟩ := mem_enhancedPowerHypergraph_edgeSet_iff_exists_maximal_cyclic.mp hF
  exact ⟨M, hM, hEF⟩

end MaximalCyclicHyperedges

/-! ### 5. Section 3 Discrepancy Counterexamples -/

section Counterexamples

private lemma finMonogenic_four_one_ppow_ge_two {x : Semigroup.FinMonogenic 4 1}
    (hx : 1 ≤ x.val.1) {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (Semigroup.ppow x n).val.1 = 3 := by
  induction n using PNat.recOn with
  | one =>
    rw [PNat.one_coe] at hn
    omega
  | succ k ih =>
    rw [Semigroup.ppow_succ, Semigroup.FinMonogenic.val_mul, Semigroup.finMonogenicClamp_def]
    change (if (Semigroup.ppow x k).val.1 + x.val.1 + 1 < 4 - 1 then
        (Semigroup.ppow x k).val.1 + x.val.1 + 1
      else 4 - 1 + ((Semigroup.ppow x k).val.1 + x.val.1 + 1 - (4 - 1)) % 1) = 3
    have hge : ¬ ((Semigroup.ppow x k).val.1 + x.val.1 + 1 < 4 - 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ (k : ℕ) from k.pos) with hk1 | hkgt
      · have hkone : k = 1 := PNat.eq hk1.symm
        subst hkone
        rw [Semigroup.ppow_one]
        omega
      · rw [ih hkgt]
        omega
    split_ifs
    rw [Nat.mod_one]

/-- In the finite monogenic semigroup `Semigroup.FinMonogenic 4 1`, the elements `a = g ^ 2` and
`b = g ^ 3` share the common positive power root `g`, yet the subsemigroup
`Subsemigroup.closure {a, b}` they generate is not monogenic. -/
theorem exists_finMonogenic_hasCommonPowerRoot_not_isMonogenic_closure :
    ∃ a b : Semigroup.FinMonogenic 4 1,
      HasCommonPowerRoot a b ∧
        ¬ Semigroup.IsMonogenic
          ↥(Subsemigroup.closure ({a, b} : Set (Semigroup.FinMonogenic 4 1))) := by
  let g : Semigroup.FinMonogenic 4 1 := Semigroup.FinMonogenic.gen
  let a : Semigroup.FinMonogenic 4 1 := Semigroup.ppow g 2
  let b : Semigroup.FinMonogenic 4 1 := Semigroup.ppow g 3
  refine ⟨a, b, ⟨g, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, fun hmon ↦ ?_⟩
  have ha_val : a.val.1 = 1 := by
    change (g * g).val.1 = 1
    rw [Semigroup.FinMonogenic.val_mul, Semigroup.FinMonogenic.val_gen,
      Semigroup.finMonogenicClamp_def]
    decide
  have hb_val : b.val.1 = 2 := by
    change (g * g * g).val.1 = 2
    rw [Semigroup.FinMonogenic.val_mul, Semigroup.FinMonogenic.val_mul,
      Semigroup.FinMonogenic.val_gen, Semigroup.finMonogenicClamp_def]
    decide
  have hclosure_ge : ∀ y ∈ Subsemigroup.closure ({a, b} : Set (Semigroup.FinMonogenic 4 1)),
      1 ≤ y.val.1 := by
    let P : Subsemigroup (Semigroup.FinMonogenic 4 1) :=
      { carrier := {y | 1 ≤ y.val.1}
        mul_mem' := by
          intro x y hx hy
          rw [Set.mem_ofPred_eq, Semigroup.FinMonogenic.val_mul, Semigroup.finMonogenicClamp_def]
          rw [Set.mem_ofPred_eq] at hx hy
          change 1 ≤ if x.val.1 + y.val.1 + 1 < 4 - 1 then x.val.1 + y.val.1 + 1
            else 4 - 1 + (x.val.1 + y.val.1 + 1 - (4 - 1)) % 1
          split_ifs <;> omega }
    refine (Subsemigroup.closure_le (S := P)).mpr ?_
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · change 1 ≤ a.val.1; omega
    · change 1 ≤ b.val.1; omega
  rw [Semigroup.isMonogenic_iff] at hmon
  obtain ⟨⟨x, hx_mem⟩, hx_gen⟩ := hmon
  have hx1 : 1 ≤ x.val.1 := hclosure_ge x hx_mem
  have ha_mem : a ∈ Subsemigroup.closure ({a, b} : Set (Semigroup.FinMonogenic 4 1)) :=
    Subsemigroup.subset_closure (by simp)
  have hb_mem : b ∈ Subsemigroup.closure ({a, b} : Set (Semigroup.FinMonogenic 4 1)) :=
    Subsemigroup.subset_closure (by simp)
  obtain ⟨m, hm⟩ := Semigroup.mem_closure_singleton_iff_exists_ppow.mp
    (hx_gen.symm ▸ Subsemigroup.mem_top (⟨a, ha_mem⟩ : Subsemigroup.closure ({a, b} : Set _)))
  obtain ⟨n, hn⟩ := Semigroup.mem_closure_singleton_iff_exists_ppow.mp
    (hx_gen.symm ▸ Subsemigroup.mem_top (⟨b, hb_mem⟩ : Subsemigroup.closure ({a, b} : Set _)))
  have hma : Semigroup.ppow x m = a := by
    simpa [Semigroup.coe_ppow] using congrArg Subtype.val hm
  have hnb : Semigroup.ppow x n = b := by
    simpa [Semigroup.coe_ppow] using congrArg Subtype.val hn
  have hm1 : m = 1 := by
    by_contra hm_ne
    have hmp : 1 ≤ (m : ℕ) := m.pos
    have hm1' : (m : ℕ) ≠ 1 := fun h ↦ hm_ne (PNat.eq h)
    have hm2 : 2 ≤ (m : ℕ) := by omega
    have hval := congrArg (fun z : Semigroup.FinMonogenic 4 1 ↦ z.val.1) hma
    rw [finMonogenic_four_one_ppow_ge_two hx1 hm2, ha_val] at hval
    omega
  have hn1 : n = 1 := by
    by_contra hn_ne
    have hnp : 1 ≤ (n : ℕ) := n.pos
    have hn1' : (n : ℕ) ≠ 1 := fun h ↦ hn_ne (PNat.eq h)
    have hn2 : 2 ≤ (n : ℕ) := by omega
    have hval := congrArg (fun z : Semigroup.FinMonogenic 4 1 ↦ z.val.1) hnb
    rw [finMonogenic_four_one_ppow_ge_two hx1 hn2, hb_val] at hval
    omega
  rw [hm1, Semigroup.ppow_one] at hma
  rw [hn1, Semigroup.ppow_one] at hnb
  have hab : a.val.1 = b.val.1 :=
    congrArg (fun z : Semigroup.FinMonogenic 4 1 ↦ z.val.1) (hma.symm.trans hnb)
  omega

/-- Although `Multiplicative ℤ` is an infinite cyclic group, its semigroup enhanced power
hypergraph `enhancedPowerHypergraph (Multiplicative ℤ)` does not have `{Set.univ}` as its edge
set, because `1` and `-1` (written multiplicatively) share no common positive power root. -/
theorem enhancedPowerHypergraph_multiplicative_int_edgeSet_ne_singleton_univ :
    E(enhancedPowerHypergraph (Multiplicative ℤ)) ≠ {Set.univ} := by
  intro heq
  have huniv : (Set.univ : Set (Multiplicative ℤ)) ∈
      E(enhancedPowerHypergraph (Multiplicative ℤ)) := by
    rw [heq]; exact Set.mem_singleton _
  rw [mem_enhancedPowerHypergraph_edgeSet_iff] at huniv
  have hroot := huniv.prop (Multiplicative.ofAdd (1 : ℤ)) (Set.mem_univ _)
    (Multiplicative.ofAdd (-1 : ℤ)) (Set.mem_univ _)
  rw [hasCommonPowerRoot_iff] at hroot
  obtain ⟨c, ⟨m, hm⟩, ⟨n, hn⟩⟩ := hroot
  rw [Semigroup.ppow_eq_pow] at hm hn
  have hm' : ((m : ℕ) : ℤ) * Multiplicative.toAdd c = 1 := by
    have := congrArg Multiplicative.toAdd hm
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have hn' : ((n : ℕ) : ℤ) * Multiplicative.toAdd c = -1 := by
    have := congrArg Multiplicative.toAdd hn
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have hm_pos : (1 : ℤ) ≤ (m : ℕ) := by exact_mod_cast m.pos
  have hn_pos : (1 : ℤ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  nlinarith

/-- Every element of `Multiplicative (Rat.PruferGroup 2)` has finite `2`-power order
(`IsMulTorsion`). -/
theorem isMulTorsion_multiplicative_pruferGroup_two :
    IsMulTorsion (Multiplicative (Rat.PruferGroup 2)) := fun x ↦ by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Nat.prime_two (Multiplicative.toAdd x)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, pow_pos (by norm_num) k, ?_⟩
  exact Multiplicative.toAdd.injective (by rw [toAdd_pow, hk, toAdd_one])

private lemma exists_mem_zpowers_ofAdd_pruferGen (x : Multiplicative (Rat.PruferGroup 2)) :
    ∃ k : ℕ, x ∈ Subgroup.zpowers (Multiplicative.ofAdd (Rat.pruferGen 2 k)) := by
  obtain ⟨⟨q, hq⟩, hqx⟩ := Rat.pruferQuotientMk_surjective 2 (Multiplicative.toAdd x)
  obtain ⟨a, k, rfl⟩ := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow Nat.prime_two).mp hq
  refine ⟨k, Subgroup.mem_zpowers_iff.mpr ⟨a, Multiplicative.toAdd.injective ?_⟩⟩
  rw [toAdd_zpow, toAdd_ofAdd, Rat.pruferGen_of_prime Nat.prime_two, ← map_zsmul, ← hqx]
  congr 1

private lemma zpowers_ofAdd_pruferGen_mono {j k : ℕ} (hjk : j ≤ k) :
    Subgroup.zpowers (Multiplicative.ofAdd (Rat.pruferGen 2 j)) ≤
      Subgroup.zpowers (Multiplicative.ofAdd (Rat.pruferGen 2 k)) := by
  rw [Subgroup.zpowers_le]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  refine Subgroup.mem_zpowers_iff.mpr ⟨(2 ^ d : ℕ), Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, natCast_zsmul,
    Rat.pow_nsmul_pruferGen_add Nat.prime_two j d]

/-- Although `Multiplicative (Rat.PruferGroup 2)` is a periodic (`IsMulTorsion`) group, every
pair of elements lies in a common cyclic subgroup, so
`enhancedPowerHypergraph (Multiplicative (Rat.PruferGroup 2))` has `{Set.univ}` as its hyperedge
set. -/
theorem enhancedPowerHypergraph_multiplicative_pruferGroup_two_edgeSet :
    E(enhancedPowerHypergraph (Multiplicative (Rat.PruferGroup 2))) = {Set.univ} := by
  have hall : ∀ a b : Multiplicative (Rat.PruferGroup 2), HasCommonPowerRoot a b := by
    intro a b
    rw [semigroupHasCommonPowerRoot_iff_of_isMulTorsion
      isMulTorsion_multiplicative_pruferGroup_two]
    obtain ⟨j, ha⟩ := exists_mem_zpowers_ofAdd_pruferGen a
    obtain ⟨k, hb⟩ := exists_mem_zpowers_ofAdd_pruferGen b
    exact ⟨Multiplicative.ofAdd (Rat.pruferGen 2 (max j k)),
      zpowers_ofAdd_pruferGen_mono (le_max_left j k) ha,
      zpowers_ofAdd_pruferGen_mono (le_max_right j k) hb⟩
  ext E
  rw [mem_enhancedPowerHypergraph_edgeSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hE ↦ Set.Subset.antisymm (Set.subset_univ E)
    (hE.le_of_ge (fun a _ b _ ↦ hall a b) (Set.subset_univ E)), ?_⟩
  rintro rfl
  exact ⟨fun a _ b _ ↦ hall a b, fun s _ _ ↦ Set.subset_univ s⟩

/-- `Multiplicative (Rat.PruferGroup 2)` is not cyclic. -/
theorem not_isCyclic_multiplicative_pruferGroup_two :
    ¬ IsCyclic (Multiplicative (Rat.PruferGroup 2)) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Nat.prime_two (Multiplicative.toAdd z)
  obtain ⟨m, hm⟩ := hz (Multiplicative.ofAdd (Rat.pruferGen 2 (k + 1)))
  have h1 : Multiplicative.toAdd
      ((Multiplicative.ofAdd (Rat.pruferGen 2 (k + 1))) ^ (2 ^ k)) = 0 := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      toAdd_zpow, toAdd_pow, hk, smul_zero]
  have h2 : Multiplicative.toAdd
      ((Multiplicative.ofAdd (Rat.pruferGen 2 (k + 1))) ^ (2 ^ k)) = Rat.pruferGen 2 1 := by
    rw [toAdd_pow, toAdd_ofAdd, Nat.add_comm k 1, Rat.pow_nsmul_pruferGen_add Nat.prime_two 1 k]
  exact Rat.pruferGen_one_ne_zero Nat.prime_two (h2.symm.trans h1)

/-- `Multiplicative (Rat.PruferGroup 2)` has no maximal cyclic subgroups at all, even though
`E(enhancedPowerHypergraph (Multiplicative (Rat.PruferGroup 2))) = {Set.univ}`. -/
theorem not_isMaximalCyclicSubgroup_multiplicative_pruferGroup_two :
    ∀ M : Subgroup (Multiplicative (Rat.PruferGroup 2)),
      ¬ Group.IsMaximalCyclicSubgroup M := by
  intro M hM
  obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  obtain ⟨k, hk⟩ := exists_mem_zpowers_ofAdd_pruferGen z
  let g₁ := Multiplicative.ofAdd (Rat.pruferGen 2 (k + 1))
  let g₂ := Multiplicative.ofAdd (Rat.pruferGen 2 (k + 2))
  have hle1 : Subgroup.zpowers z ≤ Subgroup.zpowers g₁ :=
    (Subgroup.zpowers_le.mpr hk).trans (zpowers_ofAdd_pruferGen_mono (Nat.le_succ k))
  have heq1 : Subgroup.zpowers z = Subgroup.zpowers g₁ :=
    hM.eq_of_le (Subgroup.isCyclic_zpowers g₁) hle1
  have hle2 : Subgroup.zpowers z ≤ Subgroup.zpowers g₂ :=
    (Subgroup.zpowers_le.mpr hk).trans (zpowers_ofAdd_pruferGen_mono (by omega))
  have heq2 : Subgroup.zpowers z = Subgroup.zpowers g₂ :=
    hM.eq_of_le (Subgroup.isCyclic_zpowers g₂) hle2
  have hmem : g₂ ∈ Subgroup.zpowers g₁ := by
    rw [← heq1, heq2]
    exact Subgroup.mem_zpowers g₂
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h1 : Multiplicative.toAdd (g₂ ^ (2 ^ (k + 1))) = 0 := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      toAdd_zpow, toAdd_pow, toAdd_ofAdd, Rat.pow_nsmul_pruferGen 2 (k + 1), smul_zero]
  have h2 : Multiplicative.toAdd (g₂ ^ (2 ^ (k + 1))) = Rat.pruferGen 2 1 := by
    rw [toAdd_pow, toAdd_ofAdd, Nat.add_comm k 2,
      show 2 + k = 1 + (k + 1) by omega, Rat.pow_nsmul_pruferGen_add Nat.prime_two 1 (k + 1)]
  exact Rat.pruferGen_one_ne_zero Nat.prime_two (h2.symm.trans h1)

end Counterexamples

end Papers.arxiv_2303_00546
