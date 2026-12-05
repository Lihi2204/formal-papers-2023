module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2312_01804.OutStarsCore
public import Papers.arxiv_2312_01804.TwoAgents
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Decision Algorithm for Out-Star Collections (Theorem 7)

This module completes **Theorem 7 (`th:minmax-out-stars`)** of arXiv:2312.01804 using the greedy
optimality theorem from `Papers.arxiv_2312_01804.OutStarsCore`: it proves
`MinMaxOutStars ∈ P encMinMax` and formalizes the paper's remark (`main.tex:809-812`) showing
that the `k ≥ 3` greedy strategy fails for `k = 2`.

## Main definitions

* `Papers.arxiv_2312_01804.sortedStarLeafCounts`, `Papers.arxiv_2312_01804.starLeafTotalBool`,
  `Papers.arxiv_2312_01804.outStarsDecider`: polynomial-time decider for `MinMaxOutStars`.

## Main results

* `Papers.arxiv_2312_01804.outStars_greedy_suboptimal_two`: formalization of the remark
  (`main.tex:809-812`) for `k = 2` on `(a₁, a₂, a₃, a₄) = (10, 1, 1, 1), a = 0`.
* `Papers.arxiv_2312_01804.minMaxOutStars_mem_P`: **Theorem 7 (`th:minmax-out-stars`)** —
  `MinMaxOutStars ∈ P encMinMax`.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Remark (`main.tex:809-812`): Greedy Fails for `k = 2` -/

/-- **Remark (`main.tex:809-812`)**: on the out-star collection with four nontrivial stars of leaf
counts `(a₁, a₂, a₃, a₄) = (10, 1, 1, 1)` and `a = 0` singletons (`|V| = 17`), the `k ≥ 3` greedy
root assignment (root `0` to agent `0`, roots `1, 2, 3` to agent `1`) yields satisfactions
`(14, 16)` and admits no leaf assignment giving agent `0` satisfaction above `14`, whereas an
optimal allocation (roots `0, 1` to agent `0` and roots `2, 3` to agent `1`) achieves satisfaction
`15` for both agents (dissatisfaction `2`). -/
theorem outStars_greedy_suboptimal_two :
    ∃ (G : Digraph (Fin 17)) (π_opt π_greedy : Allocation (Fin 17) 2),
      IsOutStarCollection G ∧
      (∀ j : Fin 2, satisfaction G π_opt j = 15) ∧
      (satisfaction G π_greedy 0 = 14 ∧ satisfaction G π_greedy 1 = 16) ∧
      (∀ π' : Allocation (Fin 17) 2,
        (0 : Fin 17) ∈ π'.items 0 → (1 : Fin 17) ∈ π'.items 1 →
        (2 : Fin 17) ∈ π'.items 1 → (3 : Fin 17) ∈ π'.items 1 →
        satisfaction G π' 0 ≤ 14) := by
  -- Roots `0, 1, 2, 3`: root `0` has 10 leaves `4..13`; roots `1, 2, 3` have 1 leaf each `14, 15,
  -- 16`.
  let G : Digraph (Fin 17) :=
    { Adj := fun u v =>
        (u.val = 0 ∧ 4 ≤ v.val ∧ v.val ≤ 13) ∨
        (u.val = 1 ∧ v.val = 14) ∨
        (u.val = 2 ∧ v.val = 15) ∨
        (u.val = 3 ∧ v.val = 16) }
  -- Optimal allocation: agent 0 gets roots `{0, 1}` + leaves `{15, 16}` (sat = 11 + 2 + 2 = 15);
  -- agent 1 gets roots `{2, 3}` + leaves `{4..13, 14}` (sat = 2 + 2 + 11 = 15).
  let S0 : Finset (Fin 17) := Finset.univ.filter fun v => v.val ∈ ({0, 1, 15, 16} : Finset ℕ)
  let S1 : Finset (Fin 17) := Finset.univ.filter fun v => v.val ∉ ({0, 1, 15, 16} : Finset ℕ)
  let π : Allocation (Fin 17) 2 :=
    { items := fun j => if j = 0 then S0 else S1
      pairwiseDisjoint := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · rw [Finset.disjoint_left]; intro v h0 h1
          have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [h0eq, hne, ↓reduceIte, S0, S1, Finset.mem_filter, Finset.mem_univ,
            true_and] at h0 h1
          exact h1 h0
        · rw [Finset.disjoint_left]; intro v h1 h0
          have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [h0eq, hne, ↓reduceIte, S0, S1, Finset.mem_filter, Finset.mem_univ,
            true_and] at h0 h1
          exact h1 h0
        · exact absurd rfl hab }
  -- Greedy-root allocation: agent 0 gets root `{0}` + leaves `{14, 15, 16}` (sat = 11 + 3 = 14);
  -- agent 1 gets roots `{1, 2, 3}` + leaves `{4..13}` (sat = 6 + 10 = 16).
  let G0 : Finset (Fin 17) := Finset.univ.filter fun v => v.val ∈ ({0, 14, 15, 16} : Finset ℕ)
  let G1 : Finset (Fin 17) := Finset.univ.filter fun v => v.val ∉ ({0, 14, 15, 16} : Finset ℕ)
  let πg : Allocation (Fin 17) 2 :=
    { items := fun j => if j = 0 then G0 else G1
      pairwiseDisjoint := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · rw [Finset.disjoint_left]; intro v h0 h1
          have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [h0eq, hne, ↓reduceIte, G0, G1, Finset.mem_filter, Finset.mem_univ,
            true_and] at h0 h1
          exact h1 h0
        · rw [Finset.disjoint_left]; intro v h1 h0
          have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [h0eq, hne, ↓reduceIte, G0, G1, Finset.mem_filter, Finset.mem_univ,
            true_and] at h0 h1
          exact h1 h0
        · exact absurd rfl hab }
  have hno2 : HasNoPathOfLengthTwo G := by
    rw [hasNoPathOfLengthTwo_iff]
    intro u v w huv hvw
    rcases huv with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hvw with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hDAG : IsDAG G :=
    isDAG_of_hasNoPathOfLengthTwo
      (fun v hvv => by rcases hvv with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hno2
  have hmax1 : MaxInDegreeLe G 1 := by
    classical
    rw [maxInDegreeLe_iff]
    intro v
    rw [inDegree_eq_card_inNeighbors]
    by_cases h1 : 4 ≤ v.val ∧ v.val ≤ 13
    · have hsub : inNeighbors G v ⊆ {⟨0, by omega⟩} := by
        intro u hu; rw [mem_inNeighbors] at hu; simp only [Finset.mem_singleton, Fin.ext_iff]
        rcases hu with ⟨h, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases h2 : v.val = 14
      · have hsub : inNeighbors G v ⊆ {⟨1, by omega⟩} := by
          intro u hu; rw [mem_inNeighbors] at hu; simp only [Finset.mem_singleton, Fin.ext_iff]
          rcases hu with ⟨_, _, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases h3 : v.val = 15
        · have hsub : inNeighbors G v ⊆ {⟨2, by omega⟩} := by
            intro u hu; rw [mem_inNeighbors] at hu; simp only [Finset.mem_singleton, Fin.ext_iff]
            rcases hu with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
        · by_cases h4 : v.val = 16
          · have hsub : inNeighbors G v ⊆ {⟨3, by omega⟩} := by
              intro u hu; rw [mem_inNeighbors] at hu; simp only [Finset.mem_singleton, Fin.ext_iff]
              rcases hu with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ <;> omega
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hempty : inNeighbors G v = ∅ := by
              ext u; simp only [mem_inNeighbors, Finset.notMem_empty, iff_false]
              intro hu; rcases hu with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            rw [hempty]; simp
  have hstar : IsOutStarCollection G :=
    isOutStarCollection_iff.mpr ⟨isOutForest_iff.mpr ⟨hDAG, hmax1⟩, hno2⟩
  refine ⟨G, π, πg, hstar, ?_, ?_, ?_⟩
  · intro j
    classical
    have hdom0 : dominatedSet G (π.items 0) =
        Finset.univ.filter fun v : Fin 17 => v.val ≠ 2 ∧ v.val ≠ 3 := by
      ext v
      simp only [mem_dominatedSet, Finset.mem_filter, Finset.mem_univ, true_and, π, ↓reduceIte, S0]
      constructor
      · rintro ⟨u, hu, huv⟩
        have hmem : v ∈ succClosed G u := mem_succClosed.mpr huv
        rw [outStar_succClosed_eq hstar u] at hmem
        simp only [Finset.mem_insert, mem_outNeighbors] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hmem with rfl | hadj
        · rcases hu with h | h | h | h <;> omega
        · rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rintro ⟨h2, h3⟩
        by_cases h0 : v.val = 0 ∨ v.val = 1 ∨ v.val = 15 ∨ v.val = 16
        · exact ⟨v, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h0,
          reaches_refl G v⟩
        · by_cases h14 : v.val = 14
          · exact ⟨⟨1, by omega⟩, by simp, reaches_single (Or.inr (Or.inl ⟨rfl, h14⟩))⟩
          · exact ⟨⟨0, by omega⟩, by simp,
              reaches_single (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    have hdom1 : dominatedSet G (π.items 1) =
        Finset.univ.filter fun v : Fin 17 => v.val ≠ 0 ∧ v.val ≠ 1 := by
      ext v
      simp only [mem_dominatedSet, Finset.mem_filter, Finset.mem_univ, true_and, π, h1ne0,
        ↓reduceIte, S1]
      constructor
      · rintro ⟨u, hu, huv⟩
        have hmem : v ∈ succClosed G u := mem_succClosed.mpr huv
        rw [outStar_succClosed_eq hstar u] at hmem
        simp only [Finset.mem_insert, mem_outNeighbors] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rcases hmem with rfl | hadj
        · exact ⟨hu.1, hu.2.1⟩
        · rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rintro ⟨h0, h1⟩
        by_cases h15 : v.val = 15
        · exact ⟨⟨2, by omega⟩, by simp, reaches_single (Or.inr (Or.inr (Or.inl ⟨rfl, h15⟩)))⟩
        · by_cases h16 : v.val = 16
          · exact ⟨⟨3, by omega⟩, by simp, reaches_single (Or.inr (Or.inr (Or.inr ⟨rfl, h16⟩)))⟩
          · exact ⟨v, by simp [h0, h1, h15, h16], reaches_refl G v⟩
    fin_cases j
    · change satisfaction G π 0 = 15
      rw [satisfaction_eq_card_dominatedSet, hdom0]; decide
    · change satisfaction G π 1 = 15
      rw [satisfaction_eq_card_dominatedSet, hdom1]; decide
  · classical
    have hdomg0 : dominatedSet G (πg.items 0) =
        Finset.univ.filter fun v : Fin 17 => v.val ≠ 1 ∧ v.val ≠ 2 ∧ v.val ≠ 3 := by
      ext v
      simp only [mem_dominatedSet, Finset.mem_filter, Finset.mem_univ, true_and, πg, ↓reduceIte, G0]
      constructor
      · rintro ⟨u, hu, huv⟩
        have hmem : v ∈ succClosed G u := mem_succClosed.mpr huv
        rw [outStar_succClosed_eq hstar u] at hmem
        simp only [Finset.mem_insert, mem_outNeighbors] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hmem with rfl | hadj
        · rcases hu with h | h | h | h <;> omega
        · rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rintro ⟨h1, h2, h3⟩
        by_cases h0 : v.val = 0 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16
        · exact ⟨v, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h0,
            reaches_refl G v⟩
        · exact ⟨⟨0, by omega⟩, by simp, reaches_single (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    have hdomg1 : dominatedSet G (πg.items 1) =
        Finset.univ.filter fun v : Fin 17 => v.val ≠ 0 := by
      ext v
      simp only [mem_dominatedSet, Finset.mem_filter, Finset.mem_univ, true_and, πg, h1ne0,
        ↓reduceIte, G1]
      constructor
      · rintro ⟨u, hu, huv⟩
        have hmem : v ∈ succClosed G u := mem_succClosed.mpr huv
        rw [outStar_succClosed_eq hstar u] at hmem
        simp only [Finset.mem_insert, mem_outNeighbors] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rcases hmem with rfl | hadj
        · exact hu.1
        · rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · intro h0
        by_cases h14 : v.val = 14
        · exact ⟨⟨1, by omega⟩, by simp, reaches_single (Or.inr (Or.inl ⟨rfl, h14⟩))⟩
        · by_cases h15 : v.val = 15
          · exact ⟨⟨2, by omega⟩, by simp, reaches_single (Or.inr (Or.inr (Or.inl ⟨rfl, h15⟩)))⟩
          · by_cases h16 : v.val = 16
            · exact ⟨⟨3, by omega⟩, by simp,
                reaches_single (Or.inr (Or.inr (Or.inr ⟨rfl, h16⟩)))⟩
            · exact ⟨v, by simp [h0, h14, h15, h16], reaches_refl G v⟩
    constructor
    · rw [satisfaction_eq_card_dominatedSet, hdomg0]; decide
    · rw [satisfaction_eq_card_dominatedSet, hdomg1]; decide
  · classical
    intro π' _ h1 h2 h3
    rw [satisfaction_eq_card_dominatedSet]
    have hdisj : Disjoint (π'.items 0) (π'.items 1) := π'.pairwiseDisjoint 0 1 (by decide)
    have hsub : dominatedSet G (π'.items 0) ⊆
        Finset.univ.filter fun v : Fin 17 => v.val ≠ 1 ∧ v.val ≠ 2 ∧ v.val ≠ 3 := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := mem_dominatedSet.mp hv
      have hmem : v ∈ succClosed G u := mem_succClosed.mpr huv
      rw [outStar_succClosed_eq hstar u] at hmem
      simp only [Finset.mem_insert, mem_outNeighbors] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu1 : u ≠ (1 : Fin 17) := fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hu) h1
      have hu2 : u ≠ (2 : Fin 17) := fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hu) h2
      have hu3 : u ≠ (3 : Fin 17) := fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hu) h3
      rcases hmem with rfl | hadj
      · exact ⟨fun h => hu1 (Fin.ext h), fun h => hu2 (Fin.ext h), fun h => hu3 (Fin.ext h)⟩
      · rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact (Finset.card_le_card hsub).trans (by decide)

/-! ### Polynomial-Time Decider for `MinMaxOutStars` (Theorem 7) -/

/-- Executable out-degree of vertex `v` in `DigraphRep`. -/
def DigraphRep.outDegBool (G : DigraphRep) (v : ℕ) : ℕ :=
  (List.range G.numVertices).countP fun w => G.adjBool v w

private theorem DigraphRep.outDegBool_eq (G : DigraphRep) (v : Fin G.numVertices) :
    G.outDegBool v.val = outDegree G.toDigraph v := by
  classical
  rw [DigraphRep.outDegBool, outDegree_eq_card_outNeighbors, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin G.numVertices)) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu; exact hu.1
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    exact mem_outNeighbors.mpr ((G.adjBool_fin_eq_true_iff v ⟨u, hu.1⟩).mp hu.2)
  · intro _ _ _ _ heq; exact congrArg Fin.val heq
  · intro u hu
    refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨u.isLt, (G.adjBool_fin_eq_true_iff v u).mpr (mem_outNeighbors.mp hu)⟩

/-- Counting-sorted nonincreasing list of positive out-degrees of all nontrivial star roots in
`G`. -/
def sortedStarLeafCounts (G : DigraphRep) : List ℕ :=
  (List.range G.numVertices).reverse.flatMap fun d =>
    ((List.range G.numVertices).filter fun r => G.outDegBool r == d + 1).map fun _ => d + 1

/-- Total number of leaves plus singletons (all vertices with `outDegBool v == 0`). -/
def starLeafTotalBool (G : DigraphRep) : ℕ :=
  (List.range G.numVertices).countP fun v => G.outDegBool v == 0

/-- Polynomial-time decider for `MinMaxOutStars` (Theorem 7, `th:minmax-out-stars`). -/
def outStarsDecider (inst : MinMaxInstance) : Bool :=
  let G := inst.graph
  let n := G.numVertices
  let k := inst.numAgents
  let d := inst.threshold
  G.isOutStarCollectionBool &&
    if k == 0 then true
    else if decide (n < k) then decide (n ≤ d)
    else if k == 1 then decide (n - n ≤ d) -- dummy? Wait: for k = 1, 1 agent gets ALL items!
    else if k == 2 then
      let numSrc := (List.range n).countP fun v => G.inDegBool v == 0
      decide ((numSrc + 1) / 2 ≤ d)
    else
      let k' := min n k
      let optSat := listMin (greedyScores k' (sortedStarLeafCounts G) (starLeafTotalBool G))
      decide (n - optSat ≤ d)

private theorem outStars_sortedRoots_exists (G : DigraphRep) :
    ∃ rootsList : List (Fin G.numVertices),
      rootsList.Nodup ∧
      (∀ v, v ∈ rootsList ↔ v ∈ starRoots G.toDigraph) ∧
      (rootsList.Pairwise fun r₁ r₂ => outDegree G.toDigraph r₂ ≤ outDegree G.toDigraph r₁) ∧
      rootsList.map (outDegree G.toDigraph) = sortedStarLeafCounts G := by
  classical
  let n := G.numVertices
  let bucket (d : ℕ) : List (Fin n) :=
    (List.finRange n).filter fun r => G.outDegBool r.val == d + 1
  let rootsList : List (Fin n) := (List.range n).reverse.flatMap bucket
  have hdeg_le : ∀ r : Fin n, outDegree G.toDigraph r ≤ n := fun r => by
    rw [outDegree_eq_card_outNeighbors]
    exact (Finset.card_le_univ _).trans (by simp [n])
  have hnodup : rootsList.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun d _ => (List.nodup_finRange n).filter _, ?_⟩
    refine (List.nodup_reverse.mpr List.nodup_range).pairwise_of_forall_ne fun d₁ _ d₂ _ hne => ?_
    intro r hr1 hr2
    simp only [bucket, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hr1 hr2
    omega
  have hmem : ∀ v : Fin n, v ∈ rootsList ↔ v ∈ starRoots G.toDigraph := fun v => by
    simp only [rootsList, bucket, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, G.outDegBool_eq, mem_starRoots]
    constructor
    · rintro ⟨d, _, hd⟩; omega
    · intro hpos
      have hle := hdeg_le v
      exact ⟨outDegree G.toDigraph v - 1, by omega, by omega⟩
  have hpw : rootsList.Pairwise fun r₁ r₂ => outDegree G.toDigraph r₂ ≤
    outDegree G.toDigraph r₁ := by
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R :=
      fun _ _ => True) ?_ (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
      intro r₁ r₂ hr₁ hr₂ _
      simp only [bucket, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
        G.outDegBool_eq] at hr₁ hr₂
      omega
    · have hrev : (List.range n).reverse.Pairwise fun d₁ d₂ => d₂ < d₁ := by
        rw [List.pairwise_reverse]
        exact List.pairwise_lt_range
      refine hrev.imp fun {d₁ d₂} hlt => ?_
      intro r₁ hr₁ r₂ hr₂
      simp only [bucket, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
        G.outDegBool_eq] at hr₁ hr₂
      omega
  have hmap : rootsList.map (outDegree G.toDigraph) = sortedStarLeafCounts G := by
    dsimp only [rootsList, sortedStarLeafCounts]
    rw [List.map_flatMap]
    refine List.flatMap_congr fun d _ => ?_
    have h1 : (bucket d).map (outDegree G.toDigraph) = (bucket d).map fun _ => d + 1 := by
      refine List.map_congr_left fun r hr => ?_
      simp only [bucket, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
        G.outDegBool_eq] at hr
      exact hr
    rw [h1]
    have hlen : (bucket d).length =
        ((List.range n).filter fun r => G.outDegBool r == d + 1).length := by
      have hmap_val : (bucket d).map Fin.val =
          (List.range n).filter fun r => G.outDegBool r == d + 1 := by
        have hfin : (List.finRange n).map Fin.val = List.range n := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp
        rw [← hfin, List.filter_map]
        rfl
      rw [← hmap_val, List.length_map]
    simp only [List.map_const', hlen]
    rfl
  exact ⟨rootsList, hnodup, hmem, hpw, hmap⟩

private theorem starLeafTotalBool_eq (G : DigraphRep) (hG : IsOutStarCollection G.toDigraph) :
    starLeafTotalBool G = (starLeaves G.toDigraph).card + (starSingletons G.toDigraph).card := by
  classical
  rw [← Finset.card_union_of_disjoint (outStar_partition hG).2.2.1, starLeafTotalBool,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin G.numVertices)) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu; exact hu.1
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hu
    have hdeg0 : outDegree G.toDigraph ⟨u, hu.1⟩ = 0 := by rw [← G.outDegBool_eq]; exact hu.2
    have hun := (outStar_partition hG).2.2.2
    have hmem : (⟨u, hu.1⟩ : Fin G.numVertices) ∈
        starRoots G.toDigraph ∪ starLeaves G.toDigraph ∪ starSingletons G.toDigraph :=
      hun ▸ Finset.mem_univ _
    simp only [Finset.mem_union, mem_starRoots] at hmem ⊢
    rcases hmem with (hr | hleaf) | hsing
    · omega
    · exact Or.inl hleaf
    · exact Or.inr hsing
  · intro _ _ _ _ heq; exact congrArg Fin.val heq
  · intro u hu
    refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨u.isLt, ?_⟩
    rw [G.outDegBool_eq]
    rcases Finset.mem_union.mp hu with hleaf | hsing
    · exact outStar_outDegree_zero_of_leaf hG hleaf
    · exact (mem_starSingletons.mp hsing).2

/-- Exact correctness of `outStarsDecider`: accepts iff `inst ∈ MinMaxOutStars`. -/
theorem outStarsDecider_eq_true_iff (inst : MinMaxInstance) :
    outStarsDecider inst = true ↔ inst ∈ MinMaxOutStars := by
  classical
  rw [mem_minMaxOutStars_iff, mem_minMaxProblem_iff]
  unfold outStarsDecider
  dsimp only
  rw [Bool.and_eq_true, DigraphRep.isOutStarCollectionBool_eq_true_iff]
  constructor
  · rintro ⟨hstar, hrest⟩
    have hDAG : IsDAG inst.graph.toDigraph :=
      (isOutForest_iff.mp (isOutStarCollection_iff.mp hstar).1).1
    refine ⟨hstar, hDAG, ?_⟩
    by_cases hk0 : inst.numAgents = 0
    · rw [hk0]
      exact minMaxFeasible_iff.mpr
        ⟨{ items := fun i => Fin.elim0 i, pairwiseDisjoint := fun i => Fin.elim0 i },
          fun i => Fin.elim0 i⟩
    · rw [ite_eq_right (by simp [hk0])] at hrest
      by_cases hnk : inst.graph.numVertices < inst.numAgents
      · rw [ite_eq_left (decide_eq_true hnk)] at hrest
        exact (minMaxFeasible_iff_of_gt_card inst.graph.toDigraph
          (by simpa using hnk)).mpr (by simpa using decide_eq_true_eq.mp hrest)
      · rw [decide_eq_false hnk] at hrest
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest
        by_cases hk1 : inst.numAgents = 1
        · rw [hk1]
          refine minMaxFeasible_iff.mpr
            ⟨{ items := fun _ => Finset.univ
               pairwiseDisjoint := fun a b hab => absurd (Subsingleton.elim a b) hab }, fun i => ?_⟩
          have hdom : dominatedSet inst.graph.toDigraph Finset.univ = Finset.univ := by
            ext v; exact ⟨fun _ => Finset.mem_univ v,
              fun _ => mem_dominatedSet.mpr ⟨v, Finset.mem_univ v, reaches_refl _ v⟩⟩
          rw [dissatisfaction_eq_card_sdiff]
          dsimp only
          rw [hdom, Finset.sdiff_self, Finset.card_empty]
          exact Nat.zero_le _
        · rw [ite_eq_right (by simp [hk1])] at hrest
          by_cases hk2 : inst.numAgents = 2
          · rw [ite_eq_left (by simp [hk2]), decide_eq_true_eq] at hrest
            rw [hk2, minMaxFeasible_two_iff hDAG]
            have hsrc_eq : ((List.range inst.graph.numVertices).countP fun v =>
                inst.graph.inDegBool v == 0) = (sources inst.graph.toDigraph).card := by
              rw [List.countP_eq_length_filter,
                ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin inst.graph.numVertices)) ?_ ?_ ?_
              · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu; exact hu.1
              · intro u hu
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hu
                rw [mem_sources, isSource_iff]
                intro w hadj
                have hpos : 0 < inDegree inst.graph.toDigraph ⟨u, hu.1⟩ := by
                  rw [inDegree_eq_card_inNeighbors]
                  exact Finset.card_pos.mpr ⟨w, mem_inNeighbors.mpr hadj⟩
                rw [← inst.graph.inDegBool_eq] at hpos; dsimp only at hpos; omega
              · intro _ _ _ _ heq; exact congrArg Fin.val heq
              · intro v hv
                refine ⟨v.val, ?_, Fin.eta v v.isLt⟩
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
                refine ⟨v.isLt, ?_⟩
                rw [inst.graph.inDegBool_eq, inDegree_eq_card_inNeighbors, Finset.card_eq_zero,
                  Finset.eq_empty_iff_forall_notMem]
                intro w hw
                exact (isSource_iff.mp (mem_sources.mp hv)) w (mem_inNeighbors.mp hw)
            rwa [← hsrc_eq]
          · rw [ite_eq_right (by simp [hk2]), decide_eq_true_eq] at hrest
            have hk3 : 3 ≤ inst.numAgents := by omega
            have hmin_eq : min inst.graph.numVertices inst.numAgents = inst.numAgents :=
              Nat.min_eq_right (by omega)
            rw [hmin_eq] at hrest
            obtain ⟨rootsList, hnd, hmem, hpw, hmap⟩ := outStars_sortedRoots_exists inst.graph
            obtain ⟨⟨π, hπsat⟩, _⟩ := outStars_greedy_optimal hstar hk3 rootsList hnd hmem hpw
            rw [hmap, ← starLeafTotalBool_eq inst.graph hstar] at hπsat
            refine minMaxFeasible_iff.mpr ⟨π, fun j => ?_⟩
            have hadd := satisfaction_add_dissatisfaction inst.graph.toDigraph π j
            rw [Fintype.card_fin, hπsat j] at hadd
            have hlen : (greedyScores inst.numAgents (sortedStarLeafCounts inst.graph)
                (starLeafTotalBool inst.graph)).length = inst.numAgents :=
              length_greedyScores _ _ _
            have hle_j := listMin_le_getD (by rw [hlen]; omega) (by rw [hlen]; exact j.isLt)
            omega
  · rintro ⟨hstar, hDAG, hfeas⟩
    refine ⟨hstar, ?_⟩
    by_cases hk0 : inst.numAgents = 0
    · rw [ite_eq_left (by simp [hk0])]
    · rw [ite_eq_right (by simp [hk0])]
      by_cases hnk : inst.graph.numVertices < inst.numAgents
      · rw [ite_eq_left (decide_eq_true hnk), decide_eq_true_eq]
        have := (minMaxFeasible_iff_of_gt_card inst.graph.toDigraph
          (by simpa using hnk)).mp hfeas
        simpa using this
      · rw [decide_eq_false hnk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : inst.numAgents = 1
        · rw [ite_eq_left (by simp [hk1])]; simp
        · rw [ite_eq_right (by simp [hk1])]
          by_cases hk2 : inst.numAgents = 2
          · rw [ite_eq_left (by simp [hk2]), decide_eq_true_eq]
            rw [hk2, minMaxFeasible_two_iff hDAG] at hfeas
            have hsrc_eq : ((List.range inst.graph.numVertices).countP fun v =>
                inst.graph.inDegBool v == 0) = (sources inst.graph.toDigraph).card := by
              rw [List.countP_eq_length_filter,
                ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin inst.graph.numVertices)) ?_ ?_ ?_
              · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu; exact hu.1
              · intro u hu
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hu
                rw [mem_sources, isSource_iff]
                intro w hadj
                have hpos : 0 < inDegree inst.graph.toDigraph ⟨u, hu.1⟩ := by
                  rw [inDegree_eq_card_inNeighbors]
                  exact Finset.card_pos.mpr ⟨w, mem_inNeighbors.mpr hadj⟩
                rw [← inst.graph.inDegBool_eq] at hpos; dsimp only at hpos; omega
              · intro _ _ _ _ heq; exact congrArg Fin.val heq
              · intro v hv
                refine ⟨v.val, ?_, Fin.eta v v.isLt⟩
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
                refine ⟨v.isLt, ?_⟩
                rw [inst.graph.inDegBool_eq, inDegree_eq_card_inNeighbors, Finset.card_eq_zero,
                  Finset.eq_empty_iff_forall_notMem]
                intro w hw
                exact (isSource_iff.mp (mem_sources.mp hv)) w (mem_inNeighbors.mp hw)
            rwa [hsrc_eq]
          · rw [ite_eq_right (by simp [hk2]), decide_eq_true_eq]
            have hk3 : 3 ≤ inst.numAgents := by omega
            have hmin_eq : min inst.graph.numVertices inst.numAgents = inst.numAgents :=
              Nat.min_eq_right (by omega)
            rw [hmin_eq]
            obtain ⟨rootsList, hnd, hmem, hpw, hmap⟩ := outStars_sortedRoots_exists inst.graph
            obtain ⟨_, hopt⟩ := outStars_greedy_optimal hstar hk3 rootsList hnd hmem hpw
            rw [hmap, ← starLeafTotalBool_eq inst.graph hstar] at hopt
            obtain ⟨π', hπ'⟩ := minMaxFeasible_iff.mp hfeas
            obtain ⟨j, hj⟩ := hopt π'
            have hadd := satisfaction_add_dissatisfaction inst.graph.toDigraph π' j
            rw [Fintype.card_fin] at hadd
            have hdj := hπ' j
            omega

/-! ### Polynomial-Time Computability of `outStarsDecider` -/

private theorem computableInPolyTime_outDegBool :
    ComputableInPolyTime (fun p : DigraphRep × ℕ => p.1.outDegBool p.2)
      (encPair encDigraphRep encUnary) encUnary := by
  have hr : ComputableInPolyTime (fun p : DigraphRep × ℕ => List.range p.1.numVertices)
      (encPair encDigraphRep encUnary) (encList encUnary) := range.comp (by fun_prop)
  exact countPWithInput hr computableInPolyTime_adjBool_unary

private theorem computableInPolyTime_sortedStarLeafCounts :
    ComputableInPolyTime sortedStarLeafCounts encDigraphRep (encList encUnary) := by
  have hn : ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encUnary :=
    by fun_prop
  have hr_rev : ComputableInPolyTime (fun G : DigraphRep => (List.range G.numVertices).reverse)
      encDigraphRep (encList encUnary) := (listReverse encUnary).comp (range.comp hn)
  have hfilt : ComputableInPolyTime
      (fun p : DigraphRep × ℕ =>
        (List.range p.1.numVertices).filter fun r => p.1.outDegBool r == p.2 + 1)
      (encPair encDigraphRep encUnary) (encList encUnary) :=
    filterWithInput (range.comp (hn.comp (fst _ _)))
      (unary_beq (computableInPolyTime_outDegBool.comp
        (((fst _ _).comp (fst _ _)).prod (snd _ _)))
        (unary_add' ((snd _ _).comp (fst _ _)) (const 1)))
  have hmap : ComputableInPolyTime
      (fun p : DigraphRep × ℕ =>
        ((List.range p.1.numVertices).filter fun r => p.1.outDegBool r == p.2 + 1).map
          fun _ => p.2 + 1)
      (encPair encDigraphRep encUnary) (encList encUnary) :=
    mapWith (f := fun q : ℕ × ℕ => q.1 + 1) (unary_add' (fst _ _) (const 1)) (snd _ _) hfilt
  exact flatMapWithInput hr_rev hmap

private theorem computableInPolyTime_starLeafTotalBool :
    ComputableInPolyTime starLeafTotalBool encDigraphRep encUnary := by
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp (by fun_prop)
  exact countPWithInput hr (unary_beq computableInPolyTime_outDegBool (const 0))

private theorem computableInPolyTime_argMinIdx :
    ComputableInPolyTime argMinIdx (encList encUnary) encUnary := by
  have hr : ComputableInPolyTime (fun sc : List ℕ => List.range sc.length)
      (encList encUnary) (encList encUnary) := range.comp (length_list encUnary)
  have htest : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        (List.range p.1.length).all fun j => decide (p.1.getD p.2 0 ≤ p.1.getD j 0))
      (encPair (encList encUnary) encUnary) encBool := by
    have hr' : ComputableInPolyTime (fun p : List ℕ × ℕ => List.range p.1.length)
        (encPair (encList encUnary) encUnary) (encList encUnary) :=
      hr.comp (fst (encList encUnary) encUnary)
    have hgi := listGetDWithInput (encIn := encPair (encPair (encList encUnary) encUnary) encUnary)
      (list := fun q => q.1.1) (index := fun q => q.1.2) (by fun_prop) (by fun_prop) 0
    have hgj := listGetDWithInput (encIn := encPair (encPair (encList encUnary) encUnary) encUnary)
      (list := fun q => q.1.1) (index := fun q => q.2) (by fun_prop) (by fun_prop) 0
    exact allWithInput (test := fun p j => decide (p.1.getD p.2 0 ≤ p.1.getD j 0)) hr'
      (unary_le' hgi hgj)
  exact optionGetDWithInput
    (findWithInput
      (test := fun sc i => (List.range sc.length).all fun j => decide (sc.getD i 0 ≤ sc.getD j 0))
      hr htest) (const 0)

private theorem computableInPolyTime_greedyAddStep :
    ComputableInPolyTime (fun p : List ℕ × ℕ => greedyAddStep p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  let encP := encPair (encList encUnary) encUnary
  have hr : ComputableInPolyTime (fun p : List ℕ × ℕ => List.range p.1.length)
      encP (encList encUnary) := range.comp ((length_list encUnary).comp (fst _ _))
  have hidx : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => argMinIdx q.1.1)
      (encPair encP encUnary) encUnary :=
    computableInPolyTime_argMinIdx.comp ((fst _ _).comp (fst _ _))
  have hget : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0)
      (encPair encP encUnary) encUnary :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ =>
        if q.2 == argMinIdx q.1.1 then q.1.1.getD q.2 0 + q.1.2 else q.1.1.getD q.2 0)
      (encPair encP encUnary) encUnary :=
    (unary_beq (snd _ _) hidx).ite (unary_add' hget ((snd _ _).comp (fst _ _))) hget
  exact mapWith hstep id' hr

private theorem encList_encUnary_length_eq (L : List ℕ) :
    (encList encUnary L).length = 2 * L.sum + L.length := by
  induction L with
  | nil => simp [encList_nil]
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.sum_cons, List.length_cons, ih]
    omega

private def listMax (L : List ℕ) : ℕ :=
  (L.find? fun a => L.all fun b => decide (b ≤ a)).getD 0

private theorem le_listMax_of_mem {L : List ℕ} {a : ℕ} (ha : a ∈ L) : a ≤ listMax L := by
  have hex_all : ∀ (M : List ℕ), M ≠ [] → ∃ m ∈ M, ∀ b ∈ M, b ≤ m := by
    intro M
    induction M with
    | nil => intro h; exact absurd rfl h
    | cons x l ih =>
      intro _
      cases l with
      | nil => exact ⟨x, List.mem_cons_self .., fun b hb => by simp at hb; omega⟩
      | cons y tl =>
        obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil _ _)
        by_cases hxm : m ≤ x
        · refine ⟨x, List.mem_cons_self .., fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact le_rfl
          · exact (hle b hb').trans hxm
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · exact hle b hb'
  obtain ⟨m, hmL, hm⟩ := hex_all L (List.ne_nil_of_mem ha)
  unfold listMax
  cases hfind : L.find? (fun a => L.all fun b => decide (b ≤ a)) with
  | none =>
    have hf := List.find?_eq_none.mp hfind m hmL
    have ht : (L.all fun b => decide (b ≤ m)) = true :=
      List.all_eq_true.mpr fun b hb => decide_eq_true (hm b hb)
    rw [ht] at hf; exact absurd hf (by decide)
  | some mx =>
    have hpred := List.find?_some hfind
    rw [List.all_eq_true] at hpred
    exact decide_eq_true_eq.mp (hpred a ha)

private theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encUnary) encUnary := by
  have hid : ComputableInPolyTime (fun L : List ℕ => L) (encList encUnary) (encList encUnary) :=
    id'
  have htest : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.all fun b => decide (b ≤ p.2))
      (encPair (encList encUnary) encUnary) encBool :=
    allWithInput (test := fun (p : List ℕ × ℕ) (b : ℕ) => decide (b ≤ p.2))
      (fst (encList encUnary) encUnary) (unary_le' (snd _ _) ((snd _ _).comp (fst _ _)))
  have hfind : ComputableInPolyTime
      (fun L : List ℕ => L.find? fun a => L.all fun b => decide (b ≤ a))
      (encList encUnary) (encOption encUnary) :=
    findWithInput (test := fun (L : List ℕ) (a : ℕ) => L.all fun b => decide (b ≤ a)) hid htest
  exact optionGetDWithInput hfind (const 0)

private theorem computableInPolyTime_greedyScores :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => greedyScores p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  let encP := encPair (encPair encUnary (encList encUnary)) encUnary
  have hinit : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => List.replicate p.1.1 0)
      encP (encList encUnary) := by
    have hr : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => List.range p.1.1)
        encP (encList encUnary) :=
      range.comp ((fst encUnary (encList encUnary)).comp
        (fst (encPair encUnary (encList encUnary)) encUnary))
    have hc1 : ComputableInPolyTime (fun _ : ℕ × ℕ => (0 : ℕ))
        (encPair encUnary encUnary) encUnary := const 0
    have hc2 : ComputableInPolyTime (fun _ : (ℕ × List ℕ) × ℕ => (0 : ℕ)) encP encUnary := const 0
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × ℕ => (List.range p.1.1).map fun _ => 0) encP (encList encUnary) :=
      mapWith (f := fun _ : ℕ × ℕ => (0 : ℕ)) hc1 hc2 hr
    have heq : (fun p : (ℕ × List ℕ) × ℕ => (List.range p.1.1).map fun _ => 0) =
        (fun p : (ℕ × List ℕ) × ℕ => List.replicate p.1.1 0) := by
      funext p; simp [List.map_const']
    rwa [heq] at hmap
  have hlist : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2)
      encP (encList encUnary) := by fun_prop
  have hstep1 : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ) × List ℕ) × ℕ => greedyAddStep q.1.2 (q.2 + 1))
      (encPair (encPair encP (encList encUnary)) encUnary) (encList encUnary) :=
    computableInPolyTime_greedyAddStep.comp
      (((snd encP (encList encUnary)).comp (fst _ _)).prod (unary_add' (snd _ _) (const 1)))
  have hgrow1 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => 2 * (listMax p.1.2 + 1))
      encP encUnary :=
    unary_mul' (const 2) (unary_add' (computableInPolyTime_listMax.comp hlist) (const 1))
  have hafter : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ =>
        p.1.2.foldl (fun sc a => greedyAddStep sc (a + 1)) (List.replicate p.1.1 0))
      encP (encList encUnary) := by
    refine foldlWithInput_of_bounded_growth hinit ⟨hlist, hstep1, inferInstance, inferInstance⟩
      (growth := fun p => 2 * (listMax p.1.2 + 1)) ⟨hgrow1.polyBounded, ?_⟩
    intro p sc a ha
    have hle := le_listMax_of_mem ha
    rw [encList_encUnary_length_eq, encList_encUnary_length_eq, length_greedyAddStep]
    by_cases hlen : 0 < sc.length
    · rw [sum_greedyAddStep hlen]; omega
    · have hsc0 : sc = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hsc0; simp [greedyAddStep_nil]
  have hstep2 : ComputableInPolyTime (fun sc : List ℕ => greedyAddStep sc 1)
      (encList encUnary) (encList encUnary) :=
    computableInPolyTime_greedyAddStep.comp (id'.prod (const 1))
  refine iterate_of_bounded_growth (snd _ _) hafter hstep2 (growth := 2) ?_
  intro sc
  rw [encList_encUnary_length_eq, encList_encUnary_length_eq, length_greedyAddStep]
  by_cases hlen : 0 < sc.length
  · rw [sum_greedyAddStep hlen]; omega
  · have hsc0 : sc = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hsc0; simp [greedyAddStep_nil]

/-- `outStarsDecider` is computable in polynomial time. -/
theorem computableInPolyTime_outStarsDecider :
    ComputableInPolyTime outStarsDecider encMinMax encBool := by
  have hG : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph)
      encMinMax encDigraphRep := by fun_prop
  have hn_u : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encNat := unary_to_binary.comp hn_u
  have hk_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents)
      encMinMax encNat := by fun_prop
  have hd_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.threshold)
      encMinMax encNat := by fun_prop
  have hstar := computableInPolyTime_isOutStarCollectionBool.comp hG
  have hbinEq (c : ℕ) : ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents == c)
      encMinMax encBool := by
    have hboth := bool_and' (binary_le' hk_b (const c)) (binary_le' (const c) hk_b)
    have heq : (fun inst : MinMaxInstance =>
        decide (inst.numAgents ≤ c) && decide (c ≤ inst.numAgents)) =
        (fun inst : MinMaxInstance => inst.numAgents == c) := by
      funext inst; apply Bool.eq_iff_iff.mpr; simp; omega
    rwa [heq] at hboth
  have hk0 := hbinEq 0
  have hnk := binary_lt' hn_b hk_b
  have hnd := binary_le' hn_b hd_b
  have hk1 := hbinEq 1
  have hk2 := hbinEq 2
  have hbr2 : ComputableInPolyTime
      (fun inst : MinMaxInstance =>
        let numSrc := (List.range inst.graph.numVertices).countP fun v =>
          inst.graph.inDegBool v == 0
        decide ((numSrc + 1) / 2 ≤ inst.threshold)) encMinMax encBool := by
    have hsrc : ComputableInPolyTime
        (fun inst : MinMaxInstance =>
          (List.range inst.graph.numVertices).countP fun v => inst.graph.inDegBool v == 0)
        encMinMax encUnary :=
      countPWithInput (range.comp hn_u)
        (unary_beq (computableInPolyTime_inDegBool.comp ((hG.comp (fst _ _)).prod (snd _ _)))
          (const 0))
    have hceil : ComputableInPolyTime
        (fun inst : MinMaxInstance =>
          (((List.range inst.graph.numVertices).countP fun v =>
            inst.graph.inDegBool v == 0) + 1) / 2)
        encMinMax encNat := by
      have hsh : ComputableInPolyTime
          (fun inst : MinMaxInstance =>
            (((List.range inst.graph.numVertices).countP fun v =>
              inst.graph.inDegBool v == 0) + 1) >>> 1)
          encMinMax encNat :=
        binary_shiftRight' (unary_to_binary.comp (unary_add' hsrc (const 1))) (const 1)
      have heq : (fun inst : MinMaxInstance =>
          (((List.range inst.graph.numVertices).countP fun v =>
            inst.graph.inDegBool v == 0) + 1) >>> 1) =
          (fun inst : MinMaxInstance =>
            (((List.range inst.graph.numVertices).countP fun v =>
              inst.graph.inDegBool v == 0) + 1) / 2) := by
        funext inst; exact Nat.shiftRight_one _
      rwa [heq] at hsh
    exact binary_le' hceil hd_b
  have hmin_u : ComputableInPolyTime
      (fun inst : MinMaxInstance => min inst.graph.numVertices inst.numAgents)
      encMinMax encUnary :=
    binary_min_unary' hn_u hk_b
  have hbr3 : ComputableInPolyTime
      (fun inst : MinMaxInstance =>
        let k' := min inst.graph.numVertices inst.numAgents
        let optSat := listMin (greedyScores k' (sortedStarLeafCounts inst.graph)
          (starLeafTotalBool inst.graph))
        decide (inst.graph.numVertices - optSat ≤ inst.threshold)) encMinMax encBool := by
    have hsc : ComputableInPolyTime
        (fun inst : MinMaxInstance =>
          greedyScores (min inst.graph.numVertices inst.numAgents)
            (sortedStarLeafCounts inst.graph) (starLeafTotalBool inst.graph))
        encMinMax (encList encUnary) :=
      computableInPolyTime_greedyScores.comp
        ((hmin_u.prod (computableInPolyTime_sortedStarLeafCounts.comp hG)).prod
          (computableInPolyTime_starLeafTotalBool.comp hG))
    have hopt : ComputableInPolyTime
        (fun inst : MinMaxInstance =>
          listMin (greedyScores (min inst.graph.numVertices inst.numAgents)
            (sortedStarLeafCounts inst.graph) (starLeafTotalBool inst.graph)))
        encMinMax encUnary :=
      listGetDWithInput hsc (computableInPolyTime_argMinIdx.comp hsc) 0
    exact binary_le' (unary_to_binary.comp (unary_sub' hn_u hopt)) hd_b
  have hbr1 : ComputableInPolyTime
      (fun inst : MinMaxInstance =>
        decide (inst.graph.numVertices - inst.graph.numVertices ≤ inst.threshold))
      encMinMax encBool := binary_le' (unary_to_binary.comp (unary_sub' hn_u hn_u)) hd_b
  exact bool_and' hstar (hk0.ite (const true) (hnk.ite hnd (hk1.ite hbr1 (hk2.ite hbr2 hbr3))))

/-- **Theorem 7 (`th:minmax-out-stars`)**: for any number `k` of agents,
`CG Min-Max Dissatisfaction` is solvable in polynomial time when the preference graph is a
collection of out-stars. -/
theorem minMaxOutStars_mem_P : MinMaxOutStars ∈ P encMinMax :=
  ⟨outStarsDecider, computableInPolyTime_outStarsDecider,
    fun inst => (outStarsDecider_eq_true_iff inst).symm⟩

end Papers.arxiv_2312_01804
