module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11099.DegreeEquations

import PaperLib.Combinatorics.SimpleGraph.TreeGluing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Harmonic-Arithmetic Index of Molecular Trees (General Congruence Cases)

Formalization under standard Lean axioms of the general minimum harmonic-arithmetic (HA) index
bounds, equality characterizations, explicit extremal constructions, and minimizer
characterizations for molecular trees across the three residue classes modulo `3` from
`arXiv:2302.11099` ("Harmonic-Arithmetic Index of (Molecular) Trees" by A. M. Albalahi, A. Ali,
A. M. Alanazi, A. A. Bhatti, and A. E. Hamza).

## Main declarations

- **Extremal structural predicates and edge-degree bridges**:
  `IsMinMolecularTreeModZero`, `IsMinMolecularTreeModOne`, `IsMinMolecularTreeModTwo`,
  isomorphism invariance (`Iso.isMinMolecularTreeModZero_iff`,
  `Iso.isMinMolecularTreeModOne_iff`, `Iso.isMinMolecularTreeModTwo_iff`), and edge-degree
  equivalence bridges (`molecularTree_forall_degree_two_adj_four_iff`,
  `molecularTree_isMinMolecularTreeModZero_iff`, `molecularTree_isMinMolecularTreeModOne_iff`,
  `molecularTree_gammaHA_eq_zero_iff`, `IsMinMolecularTreeModZero.card_mod_three_eq_zero`,
  `IsMinMolecularTreeModOne.card_mod_three_eq_one`,
  `IsMinMolecularTreeModTwo.card_mod_three_eq_two`).
- **Universal lower bounds and equality characterizations**:
  `molecularTree_mod_zero_harmonicArithmeticIndex_ge`,
  `molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff`,
  `molecularTree_mod_one_harmonicArithmeticIndex_ge`,
  `molecularTree_mod_one_harmonicArithmeticIndex_eq_iff`,
  `molecularTree_mod_two_harmonicArithmeticIndex_ge`,
  `molecularTree_mod_two_harmonicArithmeticIndex_eq_iff`.
- **Existence of extremal molecular trees and minimizer characterizations**:
  `exists_isMinMolecularTreeModZero`, `exists_isMinMolecularTreeModOne`,
  `exists_isMinMolecularTreeModTwo`, `molecularTree_mod_zero_isMin_iff`,
  `molecularTree_mod_one_isMin_iff`, `molecularTree_mod_two_isMin_iff`.

## Source correspondence

Corresponds to `CM-Template.tex` (arXiv:2302.11099), Section 2:
- Theorem 2.2, Parts (i), (ii), and (iii) (lines 417--435) and Case 1 / Case 2 proof
  (lines 450--479).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### 1. Structural Predicates and Edge-Degree Bridges -/

section StructuralPredicates

/-- Structural predicate for finite simple graphs with no vertex of degree `3` and a unique
vertex of degree `2`, whose two neighbors both have degree `4`. -/
def IsMinMolecularTreeModZero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 1 ∧
    ∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4

/-- Definitional unfolding of `IsMinMolecularTreeModZero`. -/
theorem isMinMolecularTreeModZero_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModZero G =
      (G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 1 ∧
        ∀ v : V, G.degree v = 2 →
          ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
            G.degree u₁ = 4 ∧ G.degree u₂ = 4) := by
  rfl

/-- Logical equivalence unfolding `IsMinMolecularTreeModZero`. -/
@[simp, grind =]
theorem isMinMolecularTreeModZero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModZero G ↔
      G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 1 ∧
        ∀ v : V, G.degree v = 2 →
          ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
            G.degree u₁ = 4 ∧ G.degree u₂ = 4 :=
  Iff.rfl

/-- Structural predicate for finite simple graphs with no vertex of degree `3` and exactly two
vertices of degree `2`, each adjacent to two vertices of degree `4`. -/
def IsMinMolecularTreeModOne {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 2 ∧
    ∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4

/-- Definitional unfolding of `IsMinMolecularTreeModOne`. -/
theorem isMinMolecularTreeModOne_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModOne G =
      (G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 2 ∧
        ∀ v : V, G.degree v = 2 →
          ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
            G.degree u₁ = 4 ∧ G.degree u₂ = 4) := by
  rfl

/-- Logical equivalence unfolding `IsMinMolecularTreeModOne`. -/
@[simp, grind =]
theorem isMinMolecularTreeModOne_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModOne G ↔
      G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 2 ∧
        ∀ v : V, G.degree v = 2 →
          ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
            G.degree u₁ = 4 ∧ G.degree u₂ = 4 :=
  Iff.rfl

/-- Structural predicate for finite simple graphs containing neither vertices of degree `2` nor
vertices of degree `3`. -/
def IsMinMolecularTreeModTwo {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.degreeCount 2 = 0 ∧ G.degreeCount 3 = 0

/-- Definitional unfolding of `IsMinMolecularTreeModTwo`. -/
theorem isMinMolecularTreeModTwo_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModTwo G = (G.degreeCount 2 = 0 ∧ G.degreeCount 3 = 0) := by
  rfl

/-- Logical equivalence unfolding `IsMinMolecularTreeModTwo`. -/
@[simp, grind =]
theorem isMinMolecularTreeModTwo_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMinMolecularTreeModTwo G ↔ G.degreeCount 2 = 0 ∧ G.degreeCount 3 = 0 :=
  Iff.rfl

private lemma iso_forall_degree_two_adj_four_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
        G.degree u₁ = 4 ∧ G.degree u₂ = 4) ↔
    (∀ w : W, H.degree w = 2 →
      ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ H.Adj w u₁ ∧ H.Adj w u₂ ∧
        H.degree u₁ = 4 ∧ H.degree u₂ = 4) := by
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · have hdeg : G.degree (e.symm w) = 2 := by
      rw [← e.degree_eq (e.symm w), e.apply_symm_apply, hw]
    obtain ⟨u₁, u₂, hne, ha₁, ha₂, hd₁, hd₂⟩ := h (e.symm w) hdeg
    refine ⟨e u₁, e u₂, e.injective.ne hne, ?_, ?_, ?_, ?_⟩
    · simpa [e.apply_symm_apply] using e.map_adj_iff.mpr ha₁
    · simpa [e.apply_symm_apply] using e.map_adj_iff.mpr ha₂
    · rw [e.degree_eq u₁, hd₁]
    · rw [e.degree_eq u₂, hd₂]
  · have hdeg : H.degree (e v) = 2 := by rw [e.degree_eq v, hv]
    obtain ⟨u₁, u₂, hne, ha₁, ha₂, hd₁, hd₂⟩ := h (e v) hdeg
    refine ⟨e.symm u₁, e.symm u₂, e.symm.injective.ne hne, ?_, ?_, ?_, ?_⟩
    · simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr ha₁
    · simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr ha₂
    · rw [← e.degree_eq (e.symm u₁), e.apply_symm_apply, hd₁]
    · rw [← e.degree_eq (e.symm u₂), e.apply_symm_apply, hd₂]

/-- Graph isomorphisms preserve `IsMinMolecularTreeModZero`. -/
theorem Iso.isMinMolecularTreeModZero_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsMinMolecularTreeModZero G ↔ IsMinMolecularTreeModZero H := by
  rw [isMinMolecularTreeModZero_def, isMinMolecularTreeModZero_def, e.degreeCount_eq 3,
    e.degreeCount_eq 2, iso_forall_degree_two_adj_four_iff e]

/-- Graph isomorphisms preserve `IsMinMolecularTreeModOne`. -/
theorem Iso.isMinMolecularTreeModOne_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsMinMolecularTreeModOne G ↔ IsMinMolecularTreeModOne H := by
  rw [isMinMolecularTreeModOne_def, isMinMolecularTreeModOne_def, e.degreeCount_eq 3,
    e.degreeCount_eq 2, iso_forall_degree_two_adj_four_iff e]

/-- Graph isomorphisms preserve `IsMinMolecularTreeModTwo`. -/
theorem Iso.isMinMolecularTreeModTwo_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsMinMolecularTreeModTwo G ↔ IsMinMolecularTreeModTwo H := by
  rw [isMinMolecularTreeModTwo_def, isMinMolecularTreeModTwo_def, e.degreeCount_eq 2,
    e.degreeCount_eq 3]

private lemma edgeDegreeCount_two_eq_zero_of_adj_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4)
    {k : ℕ} (hk : k ≠ 4) :
    G.edgeDegreeCount k 2 = 0 := by
  classical
  rw [G.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    change s(G.degree a, G.degree b) = s(k, 2) at hmap
    rw [Sym2.eq_iff] at hmap
    have hex : ∃ v w : V, G.Adj v w ∧ G.degree v = 2 ∧ G.degree w = k := by
      rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨b, a, hab.symm, hb, ha⟩
      · exact ⟨a, b, hab, ha, hb⟩
    rcases hex with ⟨v, w, hvw, hdv, hdw⟩
    obtain ⟨u₁, u₂, hne, ha₁, ha₂, hd₁, hd₂⟩ := h v hdv
    have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzu | hz
      · rw [hzu]; exact (G.mem_neighborFinset v u₁).mpr ha₁
      · rw [Finset.mem_singleton.mp hz]; exact (G.mem_neighborFinset v u₂).mpr ha₂
    have hcard_eq : ({u₁, u₂} : Finset V) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree v, hdv, Finset.card_pair hne])
    have hwm : w ∈ ({u₁, u₂} : Finset V) := by
      rw [hcard_eq]
      exact (G.mem_neighborFinset v w).mpr hvw
    rcases Finset.mem_insert.mp hwm with hwu | hwm
    · rw [hwu] at hdw; exact hk (hdw.symm.trans hd₁)
    · rw [Finset.mem_singleton.mp hwm] at hdw; exact hk (hdw.symm.trans hd₂)

private lemma adj_degree_eq_four_of_zero_counts {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hm12 : G.edgeDegreeCount 1 2 = 0) (hm22 : G.edgeDegreeCount 2 2 = 0)
    (hm23 : G.edgeDegreeCount 2 3 = 0) {v u : V} (hvu : G.Adj v u) (hdv : G.degree v = 2) :
    G.degree u = 4 := by
  classical
  have hu1 : 1 ≤ G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hvu.symm⟩
  have hu4 : G.degree u ≤ 4 := hM.degree_le_four u
  have hpos : 0 < G.edgeDegreeCount (G.degree u) 2 := by
    rw [G.edgeDegreeCount_def]
    refine Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hvu.symm, ?_⟩⟩
    change s(G.degree u, G.degree v) = s(G.degree u, 2)
    rw [hdv]
  have hm32 : G.edgeDegreeCount 3 2 = 0 := by rw [G.edgeDegreeCount_comm, hm23]
  rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3 ∨ G.degree u = 4) with
    h1 | h2 | h3 | h4
  · rw [h1, hm12] at hpos; omega
  · rw [h2, hm22] at hpos; omega
  · rw [h3, hm32] at hpos; omega
  · exact h4

/-- In any molecular tree, every vertex of degree `2` has two neighbors of degree `4` if and only
if the edge-degree counts `m_{1,2}`, `m_{2,2}`, and `m_{2,3}` all vanish. -/
theorem molecularTree_forall_degree_two_adj_four_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    (∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4) ↔
    (G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0) := by
  classical
  refine ⟨fun h ↦ ⟨edgeDegreeCount_two_eq_zero_of_adj_four h (by decide),
      edgeDegreeCount_two_eq_zero_of_adj_four h (by decide), ?_⟩,
    fun ⟨hm12, hm22, hm23⟩ v hdv ↦ ?_⟩
  · rw [G.edgeDegreeCount_comm]
    exact edgeDegreeCount_two_eq_zero_of_adj_four h (by decide)
  · have hcard : (G.neighborFinset v).card = 2 := by
      rw [G.card_neighborFinset_eq_degree v, hdv]
    obtain ⟨u₁, u₂, hne, hnb⟩ := Finset.card_eq_two.mp hcard
    have ha₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (by rw [hnb]; simp)
    have ha₂ : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (by rw [hnb]; simp)
    exact ⟨u₁, u₂, hne, ha₁, ha₂,
      adj_degree_eq_four_of_zero_counts hM hm12 hm22 hm23 ha₁ hdv,
      adj_degree_eq_four_of_zero_counts hM hm12 hm22 hm23 ha₂ hdv⟩

/-- Edge-degree and vertex-degree characterization of `IsMinMolecularTreeModZero` for molecular
trees. -/
theorem molecularTree_isMinMolecularTreeModZero_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    IsMinMolecularTreeModZero G ↔
      G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
        G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 1 := by
  rw [isMinMolecularTreeModZero_iff, molecularTree_forall_degree_two_adj_four_iff hM]
  have h3 := molecularTree_edgeDegreeCount_three_eq hM
  omega

/-- Edge-degree and vertex-degree characterization of `IsMinMolecularTreeModOne` for molecular
trees. -/
theorem molecularTree_isMinMolecularTreeModOne_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    IsMinMolecularTreeModOne G ↔
      G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
        G.degreeCount 3 = 0 ∧ G.degreeCount 2 = 2 := by
  rw [isMinMolecularTreeModOne_iff, molecularTree_forall_degree_two_adj_four_iff hM]
  have h3 := molecularTree_edgeDegreeCount_three_eq hM
  omega

/-- For any molecular tree `G`, the excess `gammaHA G` vanishes if and only if
`IsMinMolecularTreeModTwo G` holds. -/
theorem molecularTree_gammaHA_eq_zero_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    gammaHA G = 0 ↔ IsMinMolecularTreeModTwo G := by
  rw [isMinMolecularTreeModTwo_iff]
  have h2 := molecularTree_edgeDegreeCount_two_eq hM
  have h3 := molecularTree_edgeDegreeCount_three_eq hM
  constructor
  · intro hgam
    have hsmall : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
        G.degreeCount 3 = 0 ∧ G.degreeCount 2 ≤ 2 := by
      by_contra hnot
      have hgt := gammaHA_gt_eight_div_225_of_not_small_deg_two_three hM hnot
      linarith
    rcases hsmall with ⟨hm12, hm22, hn3, _⟩
    have hz : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0 := by
      omega
    rw [gammaHA_eq_of_zero_off_terms hM hz, hn3, Nat.cast_zero, mul_zero, add_zero] at hgam
    have hn2 : (G.degreeCount 2 : ℝ) = 0 := by linarith
    exact ⟨by exact_mod_cast hn2, hn3⟩
  · rintro ⟨hn2, hn3⟩
    have hz : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0 := by
      omega
    rw [gammaHA_eq_of_zero_off_terms hM hz, hn2, hn3]
    norm_num

/-- Every nontrivial molecular tree satisfying `IsMinMolecularTreeModZero` has vertex count
congruent to `0` modulo `3`. -/
theorem IsMinMolecularTreeModZero.card_mod_three_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) (h : IsMinMolecularTreeModZero G) :
    Fintype.card V % 3 = 0 := by
  have heq := molecularTree_degreeCount_two_three_four_eq hM hcard
  rcases h with ⟨hn3, hn2, _⟩
  omega

/-- Every nontrivial molecular tree satisfying `IsMinMolecularTreeModOne` has vertex count
congruent to `1` modulo `3`. -/
theorem IsMinMolecularTreeModOne.card_mod_three_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) (h : IsMinMolecularTreeModOne G) :
    Fintype.card V % 3 = 1 := by
  have heq := molecularTree_degreeCount_two_three_four_eq hM hcard
  rcases h with ⟨hn3, hn2, _⟩
  omega

/-- Every nontrivial molecular tree satisfying `IsMinMolecularTreeModTwo` has vertex count
congruent to `2` modulo `3`. -/
theorem IsMinMolecularTreeModTwo.card_mod_three_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) (h : IsMinMolecularTreeModTwo G) :
    Fintype.card V % 3 = 2 := by
  have heq := molecularTree_degreeCount_two_three_four_eq hM hcard
  rcases h with ⟨hn2, hn3⟩
  omega

end StructuralPredicates

/-! ### 2. Universal Lower Bounds and Equality Characterizations -/

section UniversalBounds

private lemma molecularTree_mod_zero_dichotomy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0) :
    (IsMinMolecularTreeModZero G ∧
      harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225) ∨
    (¬ IsMinMolecularTreeModZero G ∧
      (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 < harmonicArithmeticIndex G) := by
  have hha := molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM hcard
  by_cases hsmall : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
      G.degreeCount 3 = 0 ∧ G.degreeCount 2 ≤ 2
  · rcases hsmall with ⟨hm12, hm22, hn3, hn2_le⟩
    have hdeg := molecularTree_degreeCount_two_three_four_eq hM (by omega)
    have hn2 : G.degreeCount 2 = 1 := by omega
    have h3 := molecularTree_edgeDegreeCount_three_eq hM
    have hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0 := by
      omega
    refine Or.inl ⟨(molecularTree_isMinMolecularTreeModZero_iff hM).mpr ⟨hm12, hm22, hn3, hn2⟩, ?_⟩
    rw [hha, gammaHA_eq_of_zero_off_terms hM hzero, hn2, hn3]
    norm_num
  · refine Or.inr ⟨fun hmin ↦ hsmall ?_, ?_⟩
    · rcases (molecularTree_isMinMolecularTreeModZero_iff hM).mp hmin with ⟨hm12, hm22, hn3, hn2⟩
      exact ⟨hm12, hm22, hn3, by omega⟩
    · have hgt := gammaHA_gt_eight_div_225_of_not_small_deg_two_three hM hsmall
      linarith

private lemma molecularTree_mod_one_dichotomy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 1) :
    (IsMinMolecularTreeModOne G ∧
      harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225) ∨
    (¬ IsMinMolecularTreeModOne G ∧
      (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 < harmonicArithmeticIndex G) := by
  have hha := molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM hcard
  by_cases hsmall : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
      G.degreeCount 3 = 0 ∧ G.degreeCount 2 ≤ 2
  · rcases hsmall with ⟨hm12, hm22, hn3, hn2_le⟩
    have hdeg := molecularTree_degreeCount_two_three_four_eq hM (by omega)
    have hn2 : G.degreeCount 2 = 2 := by omega
    have h3 := molecularTree_edgeDegreeCount_three_eq hM
    have hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0 := by
      omega
    refine Or.inl ⟨(molecularTree_isMinMolecularTreeModOne_iff hM).mpr ⟨hm12, hm22, hn3, hn2⟩, ?_⟩
    rw [hha, gammaHA_eq_of_zero_off_terms hM hzero, hn2, hn3]
    norm_num
  · refine Or.inr ⟨fun hmin ↦ hsmall ?_, ?_⟩
    · rcases (molecularTree_isMinMolecularTreeModOne_iff hM).mp hmin with ⟨hm12, hm22, hn3, hn2⟩
      exact ⟨hm12, hm22, hn3, by omega⟩
    · have hgt := gammaHA_gt_eight_div_225_of_not_small_deg_two_three hM hsmall
      linarith

/-- Lower bound on the harmonic-arithmetic index of any molecular tree of order `n ≥ 3` with
`n ≡ 0 (mod 3)`. -/
theorem molecularTree_mod_zero_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0) :
    (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225 ≤ harmonicArithmeticIndex G := by
  rcases molecularTree_mod_zero_dichotomy hM hcard hmod with ⟨_, heq⟩ | ⟨_, hgt⟩ <;> linarith

/-- Equality characterization for the harmonic-arithmetic index lower bound on molecular trees of
order `n ≥ 3` with `n ≡ 0 (mod 3)`. -/
theorem molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0) :
    harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225 ↔
      IsMinMolecularTreeModZero G := by
  rcases molecularTree_mod_zero_dichotomy hM hcard hmod with ⟨hmin, heq⟩ | ⟨hnmin, hgt⟩
  · exact ⟨fun _ ↦ hmin, fun _ ↦ heq⟩
  · exact ⟨fun heq ↦ absurd heq (by linarith), fun hmin ↦ (hnmin hmin).elim⟩

/-- Lower bound on the harmonic-arithmetic index of any molecular tree of order `n ≥ 3` with
`n ≡ 1 (mod 3)`. -/
theorem molecularTree_mod_one_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 1) :
    (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 ≤ harmonicArithmeticIndex G := by
  rcases molecularTree_mod_one_dichotomy hM hcard hmod with ⟨_, heq⟩ | ⟨_, hgt⟩ <;> linarith

/-- Equality characterization for the harmonic-arithmetic index lower bound on molecular trees of
order `n ≥ 3` with `n ≡ 1 (mod 3)`. -/
theorem molecularTree_mod_one_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 1) :
    harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 ↔
      IsMinMolecularTreeModOne G := by
  rcases molecularTree_mod_one_dichotomy hM hcard hmod with ⟨hmin, heq⟩ | ⟨hnmin, hgt⟩
  · exact ⟨fun _ ↦ hmin, fun _ ↦ heq⟩
  · exact ⟨fun heq ↦ absurd heq (by linarith), fun hmin ↦ (hnmin hmin).elim⟩

/-- Lower bound `(19 n - 31) / 25 ≤ HA(G)` on the harmonic-arithmetic index of any molecular tree
of order `n ≥ 3`. -/
theorem molecularTree_mod_two_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) :
    (19 * (Fintype.card V : ℝ) - 31) / 25 ≤ harmonicArithmeticIndex G := by
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM hcard]
  linarith [gammaHA_nonneg G]

/-- Equality characterization `HA(G) = (19 n - 31) / 25 ↔ IsMinMolecularTreeModTwo G` for any
molecular tree of order `n ≥ 3`. -/
theorem molecularTree_mod_two_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) :
    harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 ↔
      IsMinMolecularTreeModTwo G := by
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM hcard, ←
    molecularTree_gammaHA_eq_zero_iff hM]
  constructor <;> intro h <;> linarith

end UniversalBounds

/-! ### 3. Leaf-Triplet Growth, Extremal Constructions, and Minimizer Characterizations -/

section ExtremalConstructions

private def copyGraph {W V : Type*} (e : W ≃ V) (G : SimpleGraph W) : SimpleGraph V where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private local instance instDecidableRelCopyGraph {W V : Type*} (e : W ≃ V) (G : SimpleGraph W)
    [DecidableRel G.Adj] : DecidableRel (copyGraph e G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (e.symm x) (e.symm y)))

private def copyGraphIso {W V : Type*} (e : W ≃ V) (G : SimpleGraph W) :
    G ≃g copyGraph e G where
  toEquiv := e
  map_rel_iff' := by simp [copyGraph]

private def growLeafThree {V : Type*} (G : SimpleGraph V) (ℓ : V) :
    SimpleGraph (V ⊕ Fin 3) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr _ => x = ℓ
    | .inr _, .inl y => y = ℓ
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | .inl x => G.loopless.irrefl x | .inr _ => id⟩

private local instance instDecidableRelGrowLeafThree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V) :
    DecidableRel (growLeafThree G ℓ).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [growLeafThree] <;> infer_instance

private def growLeafThreeEquiv (V : Type*) : V ⊕ Fin 3 ≃ Option (Option (Option V)) where
  toFun
    | .inl v => some (some (some v))
    | .inr 0 => none
    | .inr 1 => some none
    | .inr 2 => some (some none)
  invFun
    | none => .inr 0
    | some none => .inr 1
    | some (some none) => .inr 2
    | some (some (some v)) => .inl v
  left_inv x := by
    rcases x with v | i
    · rfl
    · fin_cases i <;> rfl
  right_inv y := by rcases y with _ | _ | _ | v <;> rfl

private def growLeafThreeIso {V : Type*} (G : SimpleGraph V) (ℓ : V) :
    growLeafThree G ℓ ≃g ((G.adjoinLeaf ℓ).adjoinLeaf (some ℓ)).adjoinLeaf (some (some ℓ)) where
  toEquiv := growLeafThreeEquiv V
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | i <;> rcases b with y | j
    · simp [growLeafThree, growLeafThreeEquiv]
    · fin_cases j <;> simp [growLeafThree, growLeafThreeEquiv]
    · fin_cases i <;> simp [growLeafThree, growLeafThreeEquiv]
    · fin_cases i <;> fin_cases j <;> simp [growLeafThree, growLeafThreeEquiv]

private lemma isTree_growLeafThree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (ℓ : V) :
    (growLeafThree G ℓ).IsTree :=
  (growLeafThreeIso G ℓ).isTree_iff.mpr
    (isTree_attachLeaf (isTree_attachLeaf (isTree_attachLeaf hT ℓ) (some ℓ)) (some (some ℓ)))

private lemma degree_growLeafThree_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V) (i : Fin 3) :
    (growLeafThree G ℓ).degree (.inr i) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (growLeafThree G ℓ).neighborFinset (.inr i) = {.inl ℓ} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_singleton]
    rcases z with x | j <;> simp [growLeafThree]
  rw [hnb, Finset.card_singleton]

private lemma degree_growLeafThree_inl_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ v : V} (hv : v ≠ ℓ) :
    (growLeafThree G ℓ).degree (.inl v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree v]
  have hnb : (growLeafThree G ℓ).neighborFinset (.inl v) =
      (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases z with x | j
    · simp [growLeafThree]
    · simp [growLeafThree, hv]
  rw [hnb, Finset.card_map]

private lemma degree_growLeafThree_inl_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V) :
    (growLeafThree G ℓ).degree (.inl ℓ) = G.degree ℓ + 3 := by
  rw [← card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree ℓ]
  let s₁ : Finset (V ⊕ Fin 3) := (G.neighborFinset ℓ).map ⟨Sum.inl, Sum.inl_injective⟩
  let s₂ : Finset (V ⊕ Fin 3) := (Finset.univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hnb : (growLeafThree G ℓ).neighborFinset (.inl ℓ) = s₁ ∪ s₂ := by
    ext z
    simp only [s₁, s₂, mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    rcases z with x | j <;> simp [growLeafThree]
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [s₁, s₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hz₁ hz₂
    rcases hz₁ with ⟨x, _, rfl⟩
    rcases hz₂ with ⟨j, _, hj⟩
    cases hj
  rw [hnb, Finset.card_union_of_disjoint hdisj]
  simp [s₁, s₂]

private lemma isMolecularTree_growLeafThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) {ℓ : V}
    (hℓ : G.degree ℓ = 1) :
    IsMolecularTree (growLeafThree G ℓ) := by
  refine (isMolecularTree_iff_forall_degree_le_four _).mpr ⟨isTree_growLeafThree hM.isTree ℓ, ?_⟩
  rintro (v | i)
  · by_cases hv : v = ℓ
    · subst hv; rw [degree_growLeafThree_inl_self, hℓ]
    · rw [degree_growLeafThree_inl_of_ne G hv]; exact hM.degree_le_four v
  · rw [degree_growLeafThree_inr]; omega

private lemma degreeCount_growLeafThree_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : V} (hℓ : G.degree ℓ = 1)
    {r : ℕ} (hr1 : r ≠ 1) (hr4 : r ≠ 4) :
    (growLeafThree G ℓ).degreeCount r = G.degreeCount r := by
  rw [degreeCount_def, degreeCount_def]
  have hfilt : (Finset.univ.filter fun z : V ⊕ Fin 3 ↦ (growLeafThree G ℓ).degree z = r) =
      (Finset.univ.filter fun v : V ↦ G.degree v = r).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rcases z with v | i
    · by_cases hv : v = ℓ
      · subst hv
        rw [degree_growLeafThree_inl_self, hℓ]
        exact ⟨fun h ↦ (hr4 h.symm).elim, fun ⟨x, hx, hxeq⟩ ↦ by
          cases Sum.inl.inj hxeq; exact (hr1 (hx.symm.trans hℓ)).elim⟩
      · rw [degree_growLeafThree_inl_of_ne G hv]
        exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨x, hx, hxeq⟩ ↦ by cases Sum.inl.inj hxeq; exact hx⟩
    · rw [degree_growLeafThree_inr]
      exact ⟨fun h ↦ (hr1 h.symm).elim, fun ⟨_, _, hxeq⟩ ↦ by cases hxeq⟩
  rw [hfilt, Finset.card_map]

private lemma forall_deg_two_adj_four_growLeafThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : V} (hℓ : G.degree ℓ = 1)
    (h : ∀ v : V, G.degree v = 2 →
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4) :
    ∀ z : V ⊕ Fin 3, (growLeafThree G ℓ).degree z = 2 →
      ∃ w₁ w₂ : V ⊕ Fin 3, w₁ ≠ w₂ ∧ (growLeafThree G ℓ).Adj z w₁ ∧
        (growLeafThree G ℓ).Adj z w₂ ∧ (growLeafThree G ℓ).degree w₁ = 4 ∧
        (growLeafThree G ℓ).degree w₂ = 4 := by
  rintro (v | i) hz
  · have hvℓ : v ≠ ℓ := by
      rintro rfl
      rw [degree_growLeafThree_inl_self, hℓ] at hz
      omega
    rw [degree_growLeafThree_inl_of_ne G hvℓ] at hz
    obtain ⟨u₁, u₂, hne, ha₁, ha₂, hd₁, hd₂⟩ := h v hz
    have hu₁ : u₁ ≠ ℓ := fun heq ↦ by rw [heq, hℓ] at hd₁; omega
    have hu₂ : u₂ ≠ ℓ := fun heq ↦ by rw [heq, hℓ] at hd₂; omega
    refine ⟨.inl u₁, .inl u₂, Sum.inl_injective.ne hne, ha₁, ha₂, ?_, ?_⟩
    · rw [degree_growLeafThree_inl_of_ne G hu₁, hd₁]
    · rw [degree_growLeafThree_inl_of_ne G hu₂, hd₂]
  · rw [degree_growLeafThree_inr] at hz
    omega

private def finOptionEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => Fin.last n
    | some i => i.castSucc
  invFun j := if h : j.1 < n then some ⟨j.1, h⟩ else none
  left_inv x := by
    rcases x with _ | i
    · simp
    · simp [i.isLt]
  right_inv j := by
    by_cases h : j.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)

private def attachLeafLast {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    SimpleGraph (Fin (n + 1)) :=
  copyGraph (finOptionEquiv n) (G.adjoinLeaf u)

private local instance instDecidableRelAttachLeafLast {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin n) : DecidableRel (attachLeafLast G u).Adj :=
  instDecidableRelCopyGraph (finOptionEquiv n) (G.adjoinLeaf u)

private lemma isTree_attachLeafLast {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    (u : Fin n) : (attachLeafLast G u).IsTree :=
  (copyGraphIso (finOptionEquiv n) (G.adjoinLeaf u)).isTree_iff.mp (isTree_attachLeaf hT u)

private def baseModZeroGraph : SimpleGraph (Fin 9) :=
  attachLeafLast (attachLeafLast (attachLeafLast
    (attachLeafLast (attachLeafLast (attachLeafLast (pathGraph 3) ⟨0, by decide⟩)
      ⟨0, by decide⟩) ⟨0, by decide⟩) ⟨2, by decide⟩) ⟨2, by decide⟩) ⟨2, by decide⟩

private local instance instDecidableRelBaseModZeroGraph : DecidableRel baseModZeroGraph.Adj := by
  dsimp [baseModZeroGraph]; infer_instance

private lemma isMolecularTree_baseModZeroGraph : IsMolecularTree baseModZeroGraph :=
  (isMolecularTree_iff_forall_degree_le_four _).mpr
    ⟨isTree_attachLeafLast (isTree_attachLeafLast (isTree_attachLeafLast
      (isTree_attachLeafLast (isTree_attachLeafLast (isTree_attachLeafLast
        (isTree_pathGraph.mpr (by decide)) _) _) _) _) _) _, by decide⟩

private def baseModOneMidGraph : SimpleGraph (Fin 9) :=
  attachLeafLast (attachLeafLast (attachLeafLast
    (attachLeafLast (pathGraph 5) ⟨0, by decide⟩)
    ⟨0, by decide⟩) ⟨0, by decide⟩) ⟨4, by decide⟩

private local instance instDecidableRelBaseModOneMidGraph :
    DecidableRel baseModOneMidGraph.Adj := by
  dsimp [baseModOneMidGraph]; infer_instance

private def baseModOneGraph : SimpleGraph (Fin 13) :=
  attachLeafLast (attachLeafLast (attachLeafLast
    (attachLeafLast baseModOneMidGraph ⟨4, by decide⟩)
    ⟨4, by decide⟩) ⟨2, by decide⟩) ⟨2, by decide⟩

private local instance instDecidableRelBaseModOneGraph : DecidableRel baseModOneGraph.Adj := by
  dsimp [baseModOneGraph]; infer_instance

private lemma isMolecularTree_baseModOneGraph : IsMolecularTree baseModOneGraph :=
  (isMolecularTree_iff_forall_degree_le_four _).mpr
    ⟨isTree_attachLeafLast (isTree_attachLeafLast (isTree_attachLeafLast
      (isTree_attachLeafLast (isTree_attachLeafLast (isTree_attachLeafLast
        (isTree_attachLeafLast (isTree_attachLeafLast
          (isTree_pathGraph.mpr (by decide)) _) _) _) _) _) _) _) _, by decide⟩

private lemma exists_fin_growLeafThree {b c₂ : ℕ}
    (hbase : ∃ (G : SimpleGraph (Fin b)) (_ : DecidableRel G.Adj) (ℓ : Fin b),
      IsMolecularTree G ∧ G.degree ℓ = 1 ∧ G.degreeCount 3 = 0 ∧ G.degreeCount 2 = c₂ ∧
        ∀ v, G.degree v = 2 →
          ∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4)
    (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (b + 3 * k))) (_ : DecidableRel G.Adj) (ℓ : Fin (b + 3 * k)),
      IsMolecularTree G ∧ G.degree ℓ = 1 ∧ G.degreeCount 3 = 0 ∧ G.degreeCount 2 = c₂ ∧
        ∀ v, G.degree v = 2 →
          ∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 := by
  induction k with
  | zero => exact hbase
  | succ k ih =>
    obtain ⟨G, instG, ℓ, hM, hℓ, hn3, hn2, hadj⟩ := ih
    let e : Fin (b + 3 * k) ⊕ Fin 3 ≃ Fin (b + 3 * (k + 1)) :=
      Fintype.equivFinOfCardEq (by simp; omega)
    let H := copyGraph e (growLeafThree G ℓ)
    let iso := copyGraphIso e (growLeafThree G ℓ)
    refine ⟨H, inferInstance, e (.inr 0),
      (Iso.isMolecularTree_iff (G := growLeafThree G ℓ) (H := H) iso).mp
        (isMolecularTree_growLeafThree hM hℓ),
      (iso.degree_eq (.inr 0)).trans (degree_growLeafThree_inr G ℓ 0),
      (SimpleGraph.Iso.degreeCount_eq (G₁ := growLeafThree G ℓ) (G₂ := H) iso 3).symm.trans
        ((degreeCount_growLeafThree_of_ne hℓ (by decide) (by decide)).trans hn3),
      (SimpleGraph.Iso.degreeCount_eq (G₁ := growLeafThree G ℓ) (G₂ := H) iso 2).symm.trans
        ((degreeCount_growLeafThree_of_ne hℓ (by decide) (by decide)).trans hn2),
      (iso_forall_degree_two_adj_four_iff (G := growLeafThree G ℓ) (H := H) iso).mp
        (forall_deg_two_adj_four_growLeafThree hℓ hadj)⟩

/-- For every finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 0 (mod 3)` and `n ≠ 6`,
there exists a molecular tree on `V` satisfying `IsMinMolecularTreeModZero` and attaining the
harmonic-arithmetic value `(19 n - 31) / 25 + 4 / 225`. -/
theorem exists_isMinMolecularTreeModZero {V : Type*} [Fintype V]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0) (hne : Fintype.card V ≠ 6) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsMolecularTree G ∧ IsMinMolecularTreeModZero G ∧
        harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225 := by
  let k := (Fintype.card V - 9) / 3
  have hk : Fintype.card V = 9 + 3 * k := by omega
  have hbase0 : IsMinMolecularTreeModZero baseModZeroGraph :=
    (molecularTree_isMinMolecularTreeModZero_iff isMolecularTree_baseModZeroGraph).mpr (by decide)
  obtain ⟨G₀, inst₀, _, hM₀, _, hn3, hn2, hadj⟩ :=
    exists_fin_growLeafThree ⟨baseModZeroGraph, inferInstance, ⟨3, by decide⟩,
      isMolecularTree_baseModZeroGraph, by decide, hbase0.1, hbase0.2.1, hbase0.2.2⟩ k
  let e : Fin (9 + 3 * k) ≃ V := (Fintype.equivFinOfCardEq hk).symm
  let G := copyGraph e G₀
  let iso := copyGraphIso e G₀
  have hM : IsMolecularTree G := (Iso.isMolecularTree_iff (G := G₀) (H := G) iso).mp hM₀
  have hMin : IsMinMolecularTreeModZero G :=
    (Iso.isMinMolecularTreeModZero_iff (G := G₀) (H := G) iso).mp ⟨hn3, hn2, hadj⟩
  exact ⟨G, inferInstance, hM, hMin,
    (molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mpr hMin⟩

/-- For every finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 1 (mod 3)` and
`n ∉ {7, 10}`, there exists a molecular tree on `V` satisfying `IsMinMolecularTreeModOne` and
attaining the harmonic-arithmetic value `(19 n - 31) / 25 + 8 / 225`. -/
theorem exists_isMinMolecularTreeModOne {V : Type*} [Fintype V]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 1)
    (hne7 : Fintype.card V ≠ 7) (hne10 : Fintype.card V ≠ 10) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsMolecularTree G ∧ IsMinMolecularTreeModOne G ∧
        harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 := by
  let k := (Fintype.card V - 13) / 3
  have hk : Fintype.card V = 13 + 3 * k := by omega
  have hbase1 : IsMinMolecularTreeModOne baseModOneGraph :=
    (molecularTree_isMinMolecularTreeModOne_iff isMolecularTree_baseModOneGraph).mpr (by decide)
  obtain ⟨G₀, inst₀, _, hM₀, _, hn3, hn2, hadj⟩ :=
    exists_fin_growLeafThree ⟨baseModOneGraph, inferInstance, ⟨5, by decide⟩,
      isMolecularTree_baseModOneGraph, by decide, hbase1.1, hbase1.2.1, hbase1.2.2⟩ k
  let e : Fin (13 + 3 * k) ≃ V := (Fintype.equivFinOfCardEq hk).symm
  let G := copyGraph e G₀
  let iso := copyGraphIso e G₀
  have hM : IsMolecularTree G := (Iso.isMolecularTree_iff (G := G₀) (H := G) iso).mp hM₀
  have hMin : IsMinMolecularTreeModOne G :=
    (Iso.isMinMolecularTreeModOne_iff (G := G₀) (H := G) iso).mp ⟨hn3, hn2, hadj⟩
  exact ⟨G, inferInstance, hM, hMin,
    (molecularTree_mod_one_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mpr hMin⟩

/-- For every finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 2 (mod 3)`, there exists a
molecular tree on `V` satisfying `IsMinMolecularTreeModTwo` and attaining the harmonic-arithmetic
value `(19 n - 31) / 25`. -/
theorem exists_isMinMolecularTreeModTwo {V : Type*} [Fintype V]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 2) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsMolecularTree G ∧ IsMinMolecularTreeModTwo G ∧
        harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 := by
  let k := (Fintype.card V - 5) / 3
  have hk : Fintype.card V = 5 + 3 * k := by omega
  have hM5 : IsMolecularTree (starGraph (0 : Fin 5)) :=
    (isMolecularTree_starGraph_iff (0 : Fin 5)).mpr (by simp)
  have hadj5 : ∀ v : Fin 5, (starGraph (0 : Fin 5)).degree v = 2 →
      ∃ u₁ u₂ : Fin 5, u₁ ≠ u₂ ∧ (starGraph (0 : Fin 5)).Adj v u₁ ∧
        (starGraph (0 : Fin 5)).Adj v u₂ ∧ (starGraph (0 : Fin 5)).degree u₁ = 4 ∧
        (starGraph (0 : Fin 5)).degree u₂ = 4 :=
    (molecularTree_forall_degree_two_adj_four_iff hM5).mpr (by decide)
  obtain ⟨G₀, inst₀, _, hM₀, _, hn3, hn2, _⟩ :=
    exists_fin_growLeafThree (c₂ := 0) ⟨starGraph (0 : Fin 5), inferInstance, ⟨1, by decide⟩,
      hM5, by decide, by decide, by decide, hadj5⟩ k
  let e : Fin (5 + 3 * k) ≃ V := (Fintype.equivFinOfCardEq hk).symm
  let G := copyGraph e G₀
  let iso := copyGraphIso e G₀
  have hM : IsMolecularTree G := (Iso.isMolecularTree_iff (G := G₀) (H := G) iso).mp hM₀
  have hMin : IsMinMolecularTreeModTwo G :=
    (Iso.isMinMolecularTreeModTwo_iff (G := G₀) (H := G) iso).mp ⟨hn2, hn3⟩
  exact ⟨G, inferInstance, hM, hMin,
    (molecularTree_mod_two_harmonicArithmeticIndex_eq_iff hM (by omega)).mpr hMin⟩

/-- Complete characterization of molecular trees minimizing the harmonic-arithmetic index over a
finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 0 (mod 3)` and `n ≠ 6`. -/
theorem molecularTree_mod_zero_isMin_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0) (hne : Fintype.card V ≠ 6)
    (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
    IsMinMolecularTreeModZero G := by
  constructor
  · intro hle
    obtain ⟨H₀, inst₀, hMH₀, _, hHA₀⟩ := exists_isMinMolecularTreeModZero hcard hmod hne
    have h1 : harmonicArithmeticIndex G ≤ @harmonicArithmeticIndex V _ H₀ inst₀ :=
      @hle H₀ inst₀ hMH₀
    have h2 := molecularTree_mod_zero_harmonicArithmeticIndex_ge hM (by omega) hmod
    exact (molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mp
      (by linarith)
  · intro hMin H _ hMH
    rw [(molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mpr hMin]
    exact molecularTree_mod_zero_harmonicArithmeticIndex_ge hMH (by omega) hmod

/-- Complete characterization of molecular trees minimizing the harmonic-arithmetic index over a
finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 1 (mod 3)` and `n ∉ {7, 10}`. -/
theorem molecularTree_mod_one_isMin_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 1)
    (hne7 : Fintype.card V ≠ 7) (hne10 : Fintype.card V ≠ 10)
    (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
    IsMinMolecularTreeModOne G := by
  constructor
  · intro hle
    obtain ⟨H₀, inst₀, hMH₀, _, hHA₀⟩ := exists_isMinMolecularTreeModOne hcard hmod hne7 hne10
    have h1 : harmonicArithmeticIndex G ≤ @harmonicArithmeticIndex V _ H₀ inst₀ :=
      @hle H₀ inst₀ hMH₀
    have h2 := molecularTree_mod_one_harmonicArithmeticIndex_ge hM (by omega) hmod
    exact (molecularTree_mod_one_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mp
      (by linarith)
  · intro hMin H _ hMH
    rw [(molecularTree_mod_one_harmonicArithmeticIndex_eq_iff hM (by omega) hmod).mpr hMin]
    exact molecularTree_mod_one_harmonicArithmeticIndex_ge hMH (by omega) hmod

/-- Complete characterization of molecular trees minimizing the harmonic-arithmetic index over a
finite vertex type `V` of cardinality `n ≥ 6` with `n ≡ 2 (mod 3)`. -/
theorem molecularTree_mod_two_isMin_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 2)
    (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
    IsMinMolecularTreeModTwo G := by
  constructor
  · intro hle
    obtain ⟨H₀, inst₀, hMH₀, _, hHA₀⟩ := exists_isMinMolecularTreeModTwo hcard hmod
    have h1 : harmonicArithmeticIndex G ≤ @harmonicArithmeticIndex V _ H₀ inst₀ :=
      @hle H₀ inst₀ hMH₀
    have h2 := molecularTree_mod_two_harmonicArithmeticIndex_ge hM (by omega)
    exact (molecularTree_mod_two_harmonicArithmeticIndex_eq_iff hM (by omega)).mp (by linarith)
  · intro hMin H _ hMH
    rw [(molecularTree_mod_two_harmonicArithmeticIndex_eq_iff hM (by omega)).mpr hMin]
    exact molecularTree_mod_two_harmonicArithmeticIndex_ge hMH (by omega)

end ExtremalConstructions

end Papers.arxiv_2302_11099
