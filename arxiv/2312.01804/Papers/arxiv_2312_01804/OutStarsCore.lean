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

public import Papers.arxiv_2312_01804.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Structural Core and Greedy Optimality for Collections of Out-Stars (Theorem 7)

This module formalizes the structural decomposition and greedy optimality proof for
**Theorem 7 (`th:minmax-out-stars`)** of arXiv:2312.01804 when `k ≥ 3` agents allocate items on a
collection of out-stars.

## Main definitions

* `Papers.arxiv_2312_01804.starRoots`, `Papers.arxiv_2312_01804.starLeaves`,
  `Papers.arxiv_2312_01804.starSingletons`: partition of an out-star collection into nontrivial
  star roots, leaves, and trivial singleton stars.
* `Papers.arxiv_2312_01804.argMinIdx`, `Papers.arxiv_2312_01804.greedyAddStep`,
  `Papers.arxiv_2312_01804.greedyScores`, `Papers.arxiv_2312_01804.listMin`:
  greedy root and leaf/singleton score-update procedures.

## Main results

* `Papers.arxiv_2312_01804.outStar_partition`, `Papers.arxiv_2312_01804.outStar_succClosed_eq`:
  structural decomposition of out-star collections.
* `Papers.arxiv_2312_01804.outStars_greedy_optimal`: exact optimality of the greedy algorithm
  for `k ≥ 3` agents on any out-star collection (unified proof covering Cases 1 and 2).
-/

public section

namespace Papers.arxiv_2312_01804


/-! ### Structural Decomposition of Out-Star Collections -/

section OutStarStructure

variable {V : Type*} [Fintype V]

/-- Nontrivial star roots: vertices with positive out-degree. -/
noncomputable def starRoots (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => 0 < outDegree G v

/-- Leaves of nontrivial stars: vertices with positive in-degree. -/
noncomputable def starLeaves (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => 0 < inDegree G v

/-- Trivial (singleton) out-stars: isolated vertices with zero in-degree and zero out-degree. -/
noncomputable def starSingletons (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => inDegree G v = 0 ∧ outDegree G v = 0

theorem mem_starRoots {G : Digraph V} {v : V} :
    v ∈ starRoots G ↔ 0 < outDegree G v := by
  classical simp [starRoots]

theorem mem_starLeaves {G : Digraph V} {v : V} :
    v ∈ starLeaves G ↔ 0 < inDegree G v := by
  classical simp [starLeaves]

theorem mem_starSingletons {G : Digraph V} {v : V} :
    v ∈ starSingletons G ↔ inDegree G v = 0 ∧ outDegree G v = 0 := by
  classical simp [starSingletons]

private theorem outStar_inDegree_zero_of_root {G : Digraph V} (hG : IsOutStarCollection G)
    {r : V} (hr : r ∈ starRoots G) : inDegree G r = 0 := by
  classical
  have hno2 := hasNoPathOfLengthTwo_iff.mp (isOutStarCollection_iff.mp hG).2
  rw [mem_starRoots, outDegree_eq_card_outNeighbors, Finset.card_pos] at hr
  obtain ⟨w, hw⟩ := hr
  rw [mem_outNeighbors] at hw
  rw [inDegree_eq_card_inNeighbors, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  exact hno2 u r w (mem_inNeighbors.mp hu) hw

theorem outStar_outDegree_zero_of_leaf {G : Digraph V} (hG : IsOutStarCollection G)
    {ℓ : V} (hℓ : ℓ ∈ starLeaves G) : outDegree G ℓ = 0 := by
  classical
  have hno2 := hasNoPathOfLengthTwo_iff.mp (isOutStarCollection_iff.mp hG).2
  rw [mem_starLeaves, inDegree_eq_card_inNeighbors, Finset.card_pos] at hℓ
  obtain ⟨u, hu⟩ := hℓ
  rw [mem_inNeighbors] at hu
  rw [outDegree_eq_card_outNeighbors, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact hno2 u ℓ w hu (mem_outNeighbors.mp hw)

theorem outStar_partition [DecidableEq V] {G : Digraph V} (hG : IsOutStarCollection G) :
    Disjoint (starRoots G) (starLeaves G) ∧
    Disjoint (starRoots G) (starSingletons G) ∧
    Disjoint (starLeaves G) (starSingletons G) ∧
    starRoots G ∪ starLeaves G ∪ starSingletons G = Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvr hvl
    have := outStar_inDegree_zero_of_root hG hvr
    have := mem_starLeaves.mp hvl
    omega
  · rw [Finset.disjoint_left]
    intro v hvr hvs
    have := mem_starRoots.mp hvr
    have := (mem_starSingletons.mp hvs).2
    omega
  · rw [Finset.disjoint_left]
    intro v hvl hvs
    have := mem_starLeaves.mp hvl
    have := (mem_starSingletons.mp hvs).1
    omega
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_starRoots, mem_starLeaves,
      mem_starSingletons]
    omega

private theorem outStar_outNeighbors_disjoint {G : Digraph V} (hG : IsOutStarCollection G)
    {r₁ r₂ : V} (hne : r₁ ≠ r₂) :
    Disjoint (outNeighbors G r₁) (outNeighbors G r₂) := by
  classical
  have hmax1 := maxInDegreeLe_iff.mp (isOutForest_iff.mp (isOutStarCollection_iff.mp hG).1).2
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  have hmem1 : r₁ ∈ inNeighbors G ℓ := mem_inNeighbors.mpr (mem_outNeighbors.mp h1)
  have hmem2 : r₂ ∈ inNeighbors G ℓ := mem_inNeighbors.mpr (mem_outNeighbors.mp h2)
  have h2le : 2 ≤ (inNeighbors G ℓ).card := by
    have hsub : ({r₁, r₂} : Finset V) ⊆ inNeighbors G ℓ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({r₁, r₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (inNeighbors G ℓ).card := Finset.card_le_card hsub
  have hle1 : (inNeighbors G ℓ).card ≤ 1 := by
    rw [← inDegree_eq_card_inNeighbors]; exact hmax1 ℓ
  omega

private theorem outStar_leaves_eq_biUnion [DecidableEq V] (G : Digraph V) :
    starLeaves G = (starRoots G).biUnion (outNeighbors G) := by
  classical
  ext ℓ
  simp only [mem_starLeaves, Finset.mem_biUnion, mem_starRoots, mem_outNeighbors]
  constructor
  · intro hℓ
    rw [inDegree_eq_card_inNeighbors, Finset.card_pos] at hℓ
    obtain ⟨r, hr⟩ := hℓ
    have hradj : G.Adj r ℓ := mem_inNeighbors.mp hr
    refine ⟨r, ?_, hradj⟩
    rw [outDegree_eq_card_outNeighbors, Finset.card_pos]
    exact ⟨ℓ, mem_outNeighbors.mpr hradj⟩
  · rintro ⟨r, _, hradj⟩
    rw [inDegree_eq_card_inNeighbors, Finset.card_pos]
    exact ⟨r, mem_inNeighbors.mpr hradj⟩

private theorem outStar_card_leaves {G : Digraph V} (hG : IsOutStarCollection G) :
    (starLeaves G).card = ∑ r ∈ starRoots G, outDegree G r := by
  classical
  rw [outStar_leaves_eq_biUnion G,
    Finset.card_biUnion (fun r₁ _ r₂ _ hne => outStar_outNeighbors_disjoint hG hne)]
  exact Finset.sum_congr rfl fun r _ => (outDegree_eq_card_outNeighbors G r).symm

private theorem outStar_card_univ {G : Digraph V} (hG : IsOutStarCollection G) :
    Fintype.card V =
      (starRoots G).card + (∑ r ∈ starRoots G, outDegree G r) + (starSingletons G).card := by
  classical
  obtain ⟨hd1, hd2, hd3, hunion⟩ := outStar_partition hG
  have h1 : (starRoots G ∪ starLeaves G ∪ starSingletons G).card =
      (starRoots G).card + (starLeaves G).card + (starSingletons G).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1]
  rw [← Finset.card_univ, ← hunion, h1, outStar_card_leaves hG]

theorem outStar_succClosed_eq [DecidableEq V] {G : Digraph V} (hG : IsOutStarCollection G)
    (v : V) :
    succClosed G v = insert v (outNeighbors G v) := by
  classical
  have hDAG := (isOutForest_iff.mp (isOutStarCollection_iff.mp hG).1).1
  have hno2 := hasNoPathOfLengthTwo_iff.mp (isOutStarCollection_iff.mp hG).2
  ext w
  simp only [mem_succClosed, Finset.mem_insert, mem_outNeighbors]
  constructor
  · intro hvw
    by_cases heq : v = w
    · exact Or.inl heq.symm
    · right
      obtain ⟨x, hvx, hxw⟩ := strictReaches_iff_exists_adj_reaches.mp
        ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨heq, hvw⟩)
      by_cases hx : x = w
      · exact hx ▸ hvx
      · obtain ⟨y, hxy, _⟩ := strictReaches_iff_exists_adj_reaches.mp
          ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hx, hxw⟩)
        exact absurd hxy (hno2 v x y hvx)
  · rintro (rfl | hvw)
    · exact reaches_refl G _
    · exact reaches_single hvw

private theorem outStar_card_succClosed {G : Digraph V} (hG : IsOutStarCollection G) (v : V) :
    (succClosed G v).card = 1 + outDegree G v := by
  classical
  have hDAG := (isOutForest_iff.mp (isOutStarCollection_iff.mp hG).1).1
  rw [outStar_succClosed_eq hG, Finset.card_insert_of_notMem, outDegree_eq_card_outNeighbors,
    Nat.add_comm]
  rw [mem_outNeighbors]
  exact hDAG.irrefl v

/-- Core upper bound on the sum of satisfactions of any agent subset `U` under any allocation `π*`,
given any set `R_out` of roots that are NOT assigned to any agent in `U`. -/
private theorem outStar_sum_satisfaction_le {G : Digraph V} (hG : IsOutStarCollection G) {k : ℕ}
    (π : Allocation V k) (U : Finset (Fin k)) (R_out : Finset V) (hRsub : R_out ⊆ starRoots G)
    (hdisjR : ∀ j ∈ U, Disjoint (π.items j) R_out) :
    ∑ j ∈ U, satisfaction G π j + ∑ r ∈ R_out, (outDegree G r + 1) ≤
      (∑ r ∈ starRoots G, (2 * outDegree G r + 1)) + (starSingletons G).card := by
  classical
  have hsat_le : ∀ j ∈ U,
      satisfaction G π j ≤
        (∑ r ∈ π.items j ∩ starRoots G, (outDegree G r + 1)) +
          (π.items j \ starRoots G).card := by
    intro j _
    rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion]
    calc ((π.items j).biUnion (succClosed G)).card
        ≤ ∑ v ∈ π.items j, (succClosed G v).card := Finset.card_biUnion_le
      _ = (∑ v ∈ π.items j ∩ starRoots G, (succClosed G v).card) +
          (∑ v ∈ π.items j \ starRoots G, (succClosed G v).card) := by
          have hdisj_is : Disjoint (π.items j ∩ starRoots G) (π.items j \ starRoots G) :=
            Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hun : π.items j ∩ starRoots G ∪ π.items j \ starRoots G = π.items j := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← Finset.sum_union hdisj_is, hun]
      _ = (∑ r ∈ π.items j ∩ starRoots G, (outDegree G r + 1)) +
          (π.items j \ starRoots G).card := by
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [outStar_card_succClosed hG r, Nat.add_comm]
          · calc ∑ v ∈ π.items j \ starRoots G, (succClosed G v).card
                = ∑ _v ∈ π.items j \ starRoots G, 1 := by
                  refine Finset.sum_congr rfl fun v hv => ?_
                  have hnotr : v ∉ starRoots G := (Finset.mem_sdiff.mp hv).2
                  have hd0 : outDegree G v = 0 := by
                    have := mt mem_starRoots.mpr hnotr; omega
                  rw [outStar_card_succClosed hG v, hd0]
              _ = (π.items j \ starRoots G).card := by simp
  have hsum_le : ∑ j ∈ U, satisfaction G π j ≤
      (∑ j ∈ U, ∑ r ∈ π.items j ∩ starRoots G, (outDegree G r + 1)) +
        ∑ j ∈ U, (π.items j \ starRoots G).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsat_le
  -- Sum over roots assigned to `U` plus `R_out` is at most sum over all `starRoots G`.
  have hroots_disj : Set.PairwiseDisjoint (U : Set (Fin k)) fun j => π.items j ∩ starRoots G := by
    intro i _ j _ hij
    exact (π.pairwiseDisjoint i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hR_U_disj : Disjoint (U.biUnion fun j => π.items j ∩ starRoots G) R_out := by
    rw [Finset.disjoint_biUnion_left]
    intro j hj
    exact (hdisjR j hj).mono_left Finset.inter_subset_left
  have hR_sub_all : (U.biUnion fun j => π.items j ∩ starRoots G) ∪ R_out ⊆ starRoots G := by
    refine Finset.union_subset ?_ hRsub
    intro r hr
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_inter.mp hmem).2
  have hroots_bound :
      (∑ j ∈ U, ∑ r ∈ π.items j ∩ starRoots G, (outDegree G r + 1)) +
        ∑ r ∈ R_out, (outDegree G r + 1) ≤
      ∑ r ∈ starRoots G, (outDegree G r + 1) := by
    rw [← Finset.sum_biUnion hroots_disj, ← Finset.sum_union hR_U_disj]
    exact Finset.sum_le_sum_of_subset hR_sub_all
  -- Sum over non-roots assigned to `U` is at most `|starLeaves| + |starSingletons|`.
  have hnonroots_disj :
      Set.PairwiseDisjoint (U : Set (Fin k)) fun j => π.items j \ starRoots G := by
    intro i _ j _ hij
    exact (π.pairwiseDisjoint i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
  have hnonroots_sub : (U.biUnion fun j => π.items j \ starRoots G) ⊆
      starLeaves G ∪ starSingletons G := by
    intro v hv
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hv
    have hnotr := (Finset.mem_sdiff.mp hmem).2
    have hun := (outStar_partition hG).2.2.2
    have hv_un : v ∈ starRoots G ∪ starLeaves G ∪ starSingletons G := hun ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv_un ⊢
    tauto
  have hnonroots_bound : ∑ j ∈ U, (π.items j \ starRoots G).card ≤
      (∑ r ∈ starRoots G, outDegree G r) + (starSingletons G).card := by
    rw [← Finset.card_biUnion hnonroots_disj]
    calc (U.biUnion fun j => π.items j \ starRoots G).card
        ≤ (starLeaves G ∪ starSingletons G).card := Finset.card_le_card hnonroots_sub
      _ = (starLeaves G).card + (starSingletons G).card :=
          Finset.card_union_of_disjoint (outStar_partition hG).2.2.1
      _ = (∑ r ∈ starRoots G, outDegree G r) + (starSingletons G).card := by
          rw [outStar_card_leaves hG]
  have hsplit_sum : ∑ r ∈ starRoots G, (2 * outDegree G r + 1) =
      (∑ r ∈ starRoots G, (outDegree G r + 1)) + ∑ r ∈ starRoots G, outDegree G r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by omega
  omega

end OutStarStructure

/-! ### Greedy Algorithm on Score Vectors (Case `k ≥ 3`) -/

/-- Index of the first minimum entry in a nonempty list `scores : List ℕ`. -/
@[expose] def argMinIdx (scores : List ℕ) : ℕ :=
  ((List.range scores.length).find? fun i =>
    (List.range scores.length).all fun j => decide (scores.getD i 0 ≤ scores.getD j 0)).getD 0

/-- Increment the first minimum entry of `scores` by `w`. -/
@[expose] def greedyAddStep (scores : List ℕ) (w : ℕ) : List ℕ :=
  let idx := argMinIdx scores
  (List.range scores.length).map fun i =>
    if i == idx then scores.getD i 0 + w else scores.getD i 0

/-- Phase 1 (greedy roots) + Phase 2 (greedy water-filling of `leafTotal` leaves/singletons). -/
@[expose] def greedyScores (k : ℕ) (rootWeights : List ℕ) (leafTotal : ℕ) : List ℕ :=
  let afterRoots := rootWeights.foldl (fun sc a => greedyAddStep sc (a + 1)) (List.replicate k 0)
  (fun sc => greedyAddStep sc 1)^[leafTotal] afterRoots

/-- Minimum entry of a nonempty list `scores : List ℕ` (0 if empty). -/
@[expose] def listMin (scores : List ℕ) : ℕ :=
  scores.getD (argMinIdx scores) 0

theorem length_greedyAddStep (scores : List ℕ) (w : ℕ) :
    (greedyAddStep scores w).length = scores.length := by
  simp [greedyAddStep]

theorem greedyAddStep_nil (w : ℕ) : greedyAddStep [] w = [] := rfl

theorem length_greedyScores (k : ℕ) (rootWeights : List ℕ) (leafTotal : ℕ) :
    (greedyScores k rootWeights leafTotal).length = k := by
  unfold greedyScores
  have h1 : ∀ (l sc : List ℕ), sc.length = k →
      (l.foldl (fun s a => greedyAddStep s (a + 1)) sc).length = k := by
    intro l; induction l with
    | nil => intro _ h; exact h
    | cons _ _ ih => intro _ h; exact ih _ (by rw [length_greedyAddStep, h])
  have h2 : ∀ t (sc : List ℕ), sc.length = k →
      ((fun s => greedyAddStep s 1)^[t] sc).length = k := by
    intro t; induction t with
    | zero => intro _ h; exact h
    | succ _ ih => intro _ h; rw [Function.iterate_succ_apply', length_greedyAddStep]; exact ih _ h
  exact h2 _ _ (h1 _ _ List.length_replicate)

private theorem exists_min_on_range {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) :
    ∃ i < n, ∀ j < n, f i ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, Nat.zero_lt_one, fun j hj => by
        have hj0 : j = 0 := by omega
        rw [hj0]⟩
    | succ m =>
      obtain ⟨i, hi, hmin⟩ := ih (Nat.zero_lt_succ m)
      by_cases hle : f i ≤ f (m + 1)
      · refine ⟨i, Nat.lt_succ_of_lt hi, fun j hj => ?_⟩
        by_cases hj' : j = m + 1
        · subst hj'; exact hle
        · exact hmin j (by omega)
      · refine ⟨m + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
        by_cases hj' : j = m + 1
        · subst hj'; exact le_rfl
        · exact (Nat.le_of_not_le hle).trans (hmin j (by omega))

private theorem argMinIdx_spec {scores : List ℕ} (hne : 0 < scores.length) :
    argMinIdx scores < scores.length ∧
      ∀ j < scores.length, scores.getD (argMinIdx scores) 0 ≤ scores.getD j 0 := by
  obtain ⟨iMin, hiMin_lt, hiMin⟩ := exists_min_on_range hne (fun i => scores.getD i 0)
  have hpred_iMin : ((List.range scores.length).all fun j =>
      decide (scores.getD iMin 0 ≤ scores.getD j 0)) = true := by
    rw [List.all_eq_true]
    intro j hj
    exact decide_eq_true (hiMin j (List.mem_range.mp hj))
  unfold argMinIdx
  cases hfind : (List.range scores.length).find? (fun i =>
      (List.range scores.length).all fun j => decide (scores.getD i 0 ≤ scores.getD j 0)) with
  | none =>
    have hf := List.find?_eq_none.mp hfind iMin (List.mem_range.mpr hiMin_lt)
    rw [hpred_iMin] at hf
    exact absurd hf (by decide)
  | some idx =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    rw [List.all_eq_true] at hpred
    exact ⟨List.mem_range.mp hmem, fun j hj =>
      decide_eq_true_eq.mp (hpred j (List.mem_range.mpr hj))⟩

private theorem greedyAddStep_getD {scores : List ℕ} {w i : ℕ} (hi : i < scores.length) :
    (greedyAddStep scores w).getD i 0 =
      if i = argMinIdx scores then scores.getD i 0 + w else scores.getD i 0 := by
  unfold greedyAddStep
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  by_cases h : i = argMinIdx scores <;> simp [h]

private theorem list_sum_eq_fin_sum (L : List ℕ) {k : ℕ} (hL : L.length = k) :
    L.sum = ∑ i : Fin k, L.getD i.val 0 := by
  induction L generalizing k with
  | nil => subst hL; simp
  | cons a l ih =>
    cases k with
    | zero => simp at hL
    | succ m =>
      simp only [List.sum_cons, Fin.sum_univ_succ, List.getD_cons_zero, Fin.val_zero,
        Fin.val_succ, List.getD_cons_succ]
      rw [ih (by simpa using hL)]

theorem sum_greedyAddStep {scores : List ℕ} (hne : 0 < scores.length) (w : ℕ) :
    (greedyAddStep scores w).sum = scores.sum + w := by
  have hidx := (argMinIdx_spec hne).1
  have hlen : (greedyAddStep scores w).length = scores.length := length_greedyAddStep scores w
  rw [list_sum_eq_fin_sum (greedyAddStep scores w) hlen, list_sum_eq_fin_sum scores rfl]
  calc ∑ i : Fin scores.length, (greedyAddStep scores w).getD i.val 0
      = ∑ i : Fin scores.length,
          (scores.getD i.val 0 + if i.val = argMinIdx scores then w else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [greedyAddStep_getD i.isLt]
        split_ifs <;> omega
    _ = (∑ i : Fin scores.length, scores.getD i.val 0) +
          ∑ i : Fin scores.length, (if i.val = argMinIdx scores then w else 0) :=
        Finset.sum_add_distrib
    _ = (∑ i : Fin scores.length, scores.getD i.val 0) + w := by
        congr 1
        rw [Finset.sum_eq_single (⟨argMinIdx scores, hidx⟩ : Fin scores.length)]
        · simp
        · intro b _ hb; simp [Fin.ext_iff] at hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h

theorem listMin_le_getD {scores : List ℕ} (hne : 0 < scores.length)
    {j : ℕ} (hj : j < scores.length) :
    listMin scores ≤ scores.getD j 0 :=
  (argMinIdx_spec hne).2 j hj

private theorem listMin_le_of_add {scores : List ℕ} (hne : 0 < scores.length) (w : ℕ) :
    listMin scores ≤ listMin (greedyAddStep scores w) := by
  have hlen : (greedyAddStep scores w).length = scores.length := length_greedyAddStep scores w
  have hidx' : argMinIdx (greedyAddStep scores w) < scores.length :=
    hlen ▸ (argMinIdx_spec (hlen ▸ hne)).1
  rw [listMin, listMin, greedyAddStep_getD hidx']
  have hle := listMin_le_getD hne hidx'
  dsimp only [listMin] at hle
  split_ifs <;> omega

/-! ### Phase 1 + Phase 2 Structural Invariants and Unified Optimality (Theorem 7) -/

/-- Exact conflict-free realization + optimality of the greedy algorithm for `k ≥ 3` agents on any
out-star collection `G`. -/
theorem outStars_greedy_optimal {V : Type*} [Fintype V]
    {G : Digraph V} (hG : IsOutStarCollection G) {k : ℕ} (hk : 3 ≤ k)
    (rootsList : List V)
    (hroots_nodup : rootsList.Nodup)
    (hroots_mem : ∀ v, v ∈ rootsList ↔ v ∈ starRoots G)
    (hroots_sorted : rootsList.Pairwise fun r₁ r₂ => outDegree G r₂ ≤ outDegree G r₁) :
    let leafTotal := (starLeaves G).card + (starSingletons G).card
    let finalScores := greedyScores k (rootsList.map (outDegree G)) leafTotal
    (∃ π : Allocation V k, ∀ j : Fin k, satisfaction G π j = finalScores.getD j.val 0) ∧
    (∀ π' : Allocation V k, ∃ j : Fin k, satisfaction G π' j ≤ listMin finalScores) := by
  classical
  set leafTotal := (starLeaves G).card + (starSingletons G).card
  set rootWeights := rootsList.map (outDegree G)
  set afterRoots := rootWeights.foldl (fun sc a => greedyAddStep sc (a + 1)) (List.replicate k 0)
  set finalScores := (fun sc => greedyAddStep sc 1)^[leafTotal] afterRoots
  have hkpos : 0 < k := by omega
  have hsum_weights : rootWeights.sum = (starLeaves G).card := by
    rw [outStar_card_leaves hG]
    have hto : rootsList.toFinset = starRoots G := by
      ext v; simp [hroots_mem]
    rw [← hto, List.sum_toFinset _ hroots_nodup]
  -- Part 1: Construct Phase 1 allocation (assigning roots in order of `rootsList`) and track
  -- exact root counts `cnt : Fin k → ℕ` and max score `sBar` among multi-root agents.
  have hphase1 :
      ∃ (πR : Allocation V k) (cnt : Fin k → ℕ),
        (∀ j : Fin k, πR.items j ⊆ starRoots G) ∧
        (∀ j : Fin k, (πR.items j).card = cnt j) ∧
        (∀ r ∈ starRoots G, ∃ j : Fin k, r ∈ πR.items j) ∧
        (∀ j : Fin k, satisfaction G πR j = afterRoots.getD j.val 0) ∧
        afterRoots.length = k ∧
        afterRoots.sum = (starLeaves G).card + (starRoots G).card ∧
        ((∀ j : Fin k, cnt j ≤ 1) ∨
          (k < rootsList.length ∧
            ∀ j : Fin k, 2 ≤ cnt j →
              afterRoots.getD j.val 0 ≤
                listMin afterRoots + (rootWeights.getD k 0) + 1)) := by
    -- Induction on prefixes `i ≤ rootsList.length`.
    let prefScores (i : ℕ) : List ℕ :=
      (rootWeights.take i).foldl (fun sc a => greedyAddStep sc (a + 1)) (List.replicate k 0)
    have hpref_len : ∀ i, (prefScores i).length = k := fun i => by
      dsimp only [prefScores]
      have aux : ∀ (l : List ℕ) (sc : List ℕ), sc.length = k →
          (l.foldl (fun s a => greedyAddStep s (a + 1)) sc).length = k := by
        intro l; induction l with
        | nil => intro sc h; exact h
        | cons a l ih => intro sc h; exact ih _ (by rw [length_greedyAddStep, h])
      exact aux _ _ (List.length_replicate)
    have hpref_succ : ∀ i (hi : i < rootsList.length),
        prefScores (i + 1) = greedyAddStep (prefScores i) (outDegree G rootsList[i] + 1) := by
      intro i hi
      have hi' : i < rootWeights.length := by simpa [rootWeights] using hi
      dsimp only [prefScores]
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.foldl_append]
      simp [rootWeights]
    have hind : ∀ i ≤ rootsList.length,
        ∃ (πi : Allocation V k) (cnt : Fin k → ℕ),
          (∀ j : Fin k, πi.items j ⊆ (rootsList.take i).toFinset) ∧
          (∀ j : Fin k, (πi.items j).card = cnt j) ∧
          (∀ r ∈ rootsList.take i, ∃ j : Fin k, r ∈ πi.items j) ∧
          (∀ j : Fin k, satisfaction G πi j = (prefScores i).getD j.val 0) ∧
          (prefScores i).sum = (rootWeights.take i).sum + i ∧
          ((i ≤ k ∧ ∀ j : Fin k, cnt j ≤ 1) ∨
            (k < i ∧
              ∀ j : Fin k, 2 ≤ cnt j →
                (prefScores i).getD j.val 0 ≤
                  listMin (prefScores i) + (rootWeights.getD k 0) + 1)) := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨{ items := fun _ => ∅
                  pairwiseDisjoint := fun _ _ _ => Finset.disjoint_empty_left _ },
          fun _ => 0, fun _ => Finset.empty_subset _, fun _ => rfl,
          fun _ h => by simp at h, fun j => ?_, by simp [prefScores],
          Or.inl ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
        rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion]
        simp only [Finset.biUnion_empty, Finset.card_empty, prefScores, List.take_zero,
          List.foldl_nil]
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
        simp
      | succ i ih =>
        intro hi_le
        have hi : i < rootsList.length := by omega
        obtain ⟨πi, cnt, hsub, hcnt, hcov, hsat, hsum, hcase⟩ := ih (Nat.le_of_lt hi)
        set rNew := rootsList[i]
        have hrNew_root : rNew ∈ starRoots G := (hroots_mem rNew).mp (List.getElem_mem hi)
        have hrNew_not_take : rNew ∉ rootsList.take i := by
          intro hmem
          obtain ⟨i', hi', heq⟩ := List.mem_iff_getElem.mp hmem
          have hi'_lt : i' < i := by
            have := List.length_take_le i rootsList; omega
          have heq' : rootsList[i']'(by omega) = rootsList[i] := by
            simpa [List.getElem_take] using heq
          have hinj := (List.nodup_iff_injective_getElem.mp hroots_nodup)
            (a₁ := ⟨i', by omega⟩) (a₂ := ⟨i, hi⟩) heq'
          simp only [Fin.mk.injEq] at hinj
          omega
        have hrNew_not_alloc : ∀ j : Fin k, rNew ∉ πi.items j := fun j hj =>
          hrNew_not_take (List.mem_toFinset.mp (hsub j hj))
        have hlen_i : (prefScores i).length = k := hpref_len i
        have hidx_lt : argMinIdx (prefScores i) < k := hlen_i ▸ (argMinIdx_spec (hlen_i ▸ hkpos)).1
        let jStar : Fin k := ⟨argMinIdx (prefScores i), hidx_lt⟩
        let π' : Allocation V k :=
          { items := fun j => if j = jStar then insert rNew (πi.items j) else πi.items j
            pairwiseDisjoint := fun a b hab => by
              split_ifs with ha hb
              · exact absurd (ha.trans hb.symm) hab
              · exact Finset.disjoint_insert_left.mpr ⟨hrNew_not_alloc b,
                πi.pairwiseDisjoint a b hab⟩
              · exact Finset.disjoint_insert_right.mpr ⟨hrNew_not_alloc a,
                πi.pairwiseDisjoint a b hab⟩
              · exact πi.pairwiseDisjoint a b hab }
        let cnt' : Fin k → ℕ := fun j => if j = jStar then cnt j + 1 else cnt j
        have htake_succ : rootsList.take (i + 1) = rootsList.take i ++ [rNew] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        refine ⟨π', cnt', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j v hv
          dsimp only [π'] at hv
          rw [htake_succ, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
          split_ifs at hv with hj
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · simp
            · exact Finset.mem_union_left _ (hsub j hv')
          · exact Finset.mem_union_left _ (hsub j hv)
        · intro j
          dsimp only [π', cnt']
          split_ifs with hj
          · rw [Finset.card_insert_of_notMem (hrNew_not_alloc j), hcnt j]
          · exact hcnt j
        · intro r hr
          rw [htake_succ, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr' | rfl
          · obtain ⟨j, hj⟩ := hcov r hr'
            refine ⟨j, ?_⟩
            dsimp only [π']
            split_ifs
            · exact Finset.mem_insert_of_mem hj
            · exact hj
          · exact ⟨jStar, by simp [π']⟩
        · intro j
          rw [hpref_succ i hi, greedyAddStep_getD (hlen_i.symm ▸ j.isLt)]
          by_cases hj : j = jStar
          · subst hj
            rw [ite_eq_left rfl, ← hsat jStar]
            have hdisj_dom : Disjoint (succClosed G rNew) (dominatedSet G (πi.items jStar)) := by
              rw [dominatedSet_eq_biUnion, Finset.disjoint_biUnion_right]
              intro r hr
              have hr_root : r ∈ starRoots G :=
                (hroots_mem r).mp (List.mem_of_mem_take (List.mem_toFinset.mp (hsub jStar hr)))
              have hne : rNew ≠ r := fun heq => hrNew_not_alloc jStar (heq ▸ hr)
              rw [outStar_succClosed_eq hG rNew, outStar_succClosed_eq hG r,
                Finset.disjoint_insert_left, Finset.mem_insert, not_or,
                Finset.disjoint_insert_right]
              refine ⟨⟨hne, ?_⟩, ?_, outStar_outNeighbors_disjoint hG hne⟩
              · intro hmem
                have hleaf : rNew ∈ starLeaves G := by
                  rw [outStar_leaves_eq_biUnion G]; exact Finset.mem_biUnion.mpr ⟨r, hr_root, hmem⟩
                exact Finset.disjoint_left.mp (outStar_partition hG).1 hrNew_root hleaf
              · intro hmem
                have hleaf : r ∈ starLeaves G := by
                  rw [outStar_leaves_eq_biUnion G]; exact Finset.mem_biUnion.mpr ⟨rNew, hrNew_root,
                    hmem⟩
                exact Finset.disjoint_left.mp (outStar_partition hG).1 hr_root hleaf
            have hitem : π'.items jStar = insert rNew (πi.items jStar) := by simp [π']
            rw [satisfaction_eq_card_dominatedSet, satisfaction_eq_card_dominatedSet, hitem,
              dominatedSet_eq_biUnion, Finset.biUnion_insert, ← dominatedSet_eq_biUnion,
              Finset.card_union_of_disjoint hdisj_dom, outStar_card_succClosed hG rNew]
            dsimp only [rNew]
            omega
          · have hne_val : j.val ≠ argMinIdx (prefScores i) := fun h => hj (Fin.ext h)
            have hitem : π'.items j = πi.items j := by simp [π', hj]
            rw [ite_eq_right hne_val, ← hsat j, satisfaction_eq_card_dominatedSet,
              satisfaction_eq_card_dominatedSet, hitem]
        · rw [hpref_succ i hi, sum_greedyAddStep (hlen_i ▸ hkpos), hsum]
          have hwtake : rootWeights.take (i + 1) = rootWeights.take i ++ [outDegree G rNew] := by
            have hi' : i < rootWeights.length := by simpa [rootWeights] using hi
            rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some]
            simp [rootWeights, rNew]
          rw [hwtake, List.sum_append, List.sum_singleton]
          dsimp only [rNew]
          omega
        · -- Case analysis on `i < k`, `i = k`, or `k < i`.
          rcases lt_trichotomy i k with hik | hik_eq | hki
          · left
            refine ⟨hik, fun j => ?_⟩
            -- Since `i < k`, there is an agent with `cnt = 0` (score `0`), so `jStar` has `cnt =
            -- 0`!
            have hsum_cnt : ∑ a : Fin k, cnt a = i := by
              have hcard_bi : (Finset.univ.biUnion πi.items).card = i := by
                have heq : Finset.univ.biUnion πi.items = (rootsList.take i).toFinset := by
                  ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                    List.mem_toFinset]
                  exact ⟨fun ⟨a, ha⟩ => List.mem_toFinset.mp (hsub a ha), hcov r⟩
                rw [heq, List.toFinset_card_of_nodup hroots_nodup.take,
                  List.length_take_of_le hi.le]
              rw [← Finset.sum_congr rfl fun a _ => hcnt a,
                ← Finset.card_biUnion (fun a _ b _ hab => πi.pairwiseDisjoint a b hab), hcard_bi]
            have hex0 : ∃ j0 : Fin k, cnt j0 = 0 := by
              by_contra hall
              push Not at hall
              have hge : k ≤ ∑ a : Fin k, cnt a := by
                calc k = ∑ _a : Fin k, 1 := by simp
                  _ ≤ ∑ a : Fin k, cnt a := Finset.sum_le_sum fun a _ => Nat.pos_of_ne_zero (hall a)
              omega
            obtain ⟨j0, hj0⟩ := hex0
            have hj0_score : (prefScores i).getD j0.val 0 = 0 := by
              rw [← hsat j0, satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion]
              have hempty : πi.items j0 = ∅ := Finset.card_eq_zero.mp (hcnt j0 ▸ hj0)
              simp [hempty]
            have hjStar_score : (prefScores i).getD jStar.val 0 = 0 := by
              have hle := (argMinIdx_spec (hlen_i ▸ hkpos)).2 j0.val (by omega)
              rw [hj0_score] at hle
              exact Nat.le_zero.mp hle
            have hjStar_cnt0 : cnt jStar = 0 := by
              by_contra hne0
              have hne : (πi.items jStar).Nonempty := Finset.card_pos.mp (by rw [hcnt]; omega)
              obtain ⟨r, hr⟩ := hne
              have hpos : 0 < satisfaction G πi jStar := by
                rw [satisfaction_eq_card_dominatedSet]
                exact Finset.card_pos.mpr ⟨r, mem_dominatedSet.mpr ⟨r, hr, reaches_refl G r⟩⟩
              rw [hsat jStar, hjStar_score] at hpos
              omega
            dsimp only [cnt']
            split_ifs with hj
            · rw [hj, hjStar_cnt0]
            · rcases hcase with ⟨_, hle1⟩ | ⟨hki', _⟩
              · exact hle1 j
              · omega
          · -- `i = k`: `jStar` receives its 2nd root (size `a_k + 1`), all others have `cnt = 1`!
            subst i
            right
            refine ⟨Nat.lt_succ_self k, fun j hj2 => ?_⟩
            have hle1 : ∀ a : Fin k, cnt a ≤ 1 := by
              rcases hcase with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · omega
            have hj_eq : j = jStar := by
              by_contra hne
              have : cnt' j = cnt j := by simp [cnt', hne]
              have := hle1 j
              omega
            subst hj_eq
            have hmin_mono := listMin_le_of_add (hlen_i ▸ hkpos) (outDegree G rNew + 1)
            rw [hpref_succ k hi, greedyAddStep_getD (hlen_i.symm ▸ jStar.isLt), ite_eq_left rfl]
            have hgetk : rootWeights.getD k 0 = outDegree G rNew := by
              have hk' : k < rootWeights.length := by simpa [rootWeights] using hi
              rw [List.getD_eq_getElem _ _ hk']; simp [rootWeights, rNew]
            rw [hgetk]
            dsimp only [rNew] at hmin_mono ⊢
            change listMin (prefScores k) + (outDegree G rootsList[k] + 1) ≤
              listMin (greedyAddStep (prefScores k) (outDegree G rootsList[k] + 1)) +
                outDegree G rootsList[k] + 1
            omega
          · -- `k < i`: induction step of paper's eq. (eq:bars-underbars)!
            right
            refine ⟨by omega, fun j hj2 => ?_⟩
            have hprev : ∀ a : Fin k, 2 ≤ cnt a →
                (prefScores i).getD a.val 0 ≤
                  listMin (prefScores i) + rootWeights.getD k 0 + 1 := by
              rcases hcase with ⟨hle, _⟩ | ⟨_, h⟩
              · omega
              · exact h
            have hmin_mono := listMin_le_of_add (hlen_i ▸ hkpos) (outDegree G rNew + 1)
            have hdeg_le : outDegree G rNew ≤ rootWeights.getD k 0 := by
              have hk' : k < rootWeights.length := by
                simp only [rootWeights, List.length_map]; omega
              rw [List.getD_eq_getElem _ _ hk']
              simp only [rootWeights, List.getElem_map]
              exact (List.pairwise_iff_getElem.mp hroots_sorted) k i (by omega) hi hki
            rw [hpref_succ i hi, greedyAddStep_getD (hlen_i.symm ▸ j.isLt)]
            by_cases hj : j = jStar
            · subst hj
              rw [ite_eq_left rfl]
              dsimp only [rNew] at hmin_mono hdeg_le ⊢
              change listMin (prefScores i) + (outDegree G rootsList[i] + 1) ≤
                listMin (greedyAddStep (prefScores i) (outDegree G rootsList[i] + 1)) +
                  rootWeights.getD k 0 + 1
              omega
            · have hne_val : j.val ≠ argMinIdx (prefScores i) := fun h => hj (Fin.ext h)
              rw [ite_eq_right hne_val]
              have hj2' : 2 ≤ cnt j := by simpa [cnt', hj] using hj2
              have h1 := hprev j hj2'
              dsimp only [rNew] at hmin_mono ⊢
              omega
    obtain ⟨πR, cnt, hsub, hcnt, hcov, hsat, hsum, hcase⟩ := hind rootsList.length le_rfl
    have htake_all : rootsList.take rootsList.length = rootsList := List.take_length
    have hwtake_all : rootWeights.take rootsList.length = rootWeights := by
      have : rootWeights.length = rootsList.length := by simp [rootWeights]
      rw [← this, List.take_length]
    have hpref_eq : prefScores rootsList.length = afterRoots := by
      dsimp only [prefScores, afterRoots]; rw [hwtake_all]
    rw [hpref_eq] at hsat hsum hcase
    refine ⟨πR, cnt,
      fun j v hv => (hroots_mem v).mp (List.mem_toFinset.mp (by rw [← htake_all]; exact hsub j hv)),
      hcnt, fun r hr => hcov r (by rw [htake_all]; exact (hroots_mem r).mpr hr),
      hsat, hpref_eq ▸ hpref_len rootsList.length, ?_, ?_⟩
    · rw [hsum, hwtake_all, hsum_weights]
      have hcard_r : rootsList.length = (starRoots G).card := by
        have hto : rootsList.toFinset = starRoots G := by ext v; simp [hroots_mem]
        rw [← hto, List.toFinset_card_of_nodup hroots_nodup]
      rw [hcard_r]
    · rcases hcase with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
  obtain ⟨πR, cnt, hπR_sub, hπR_cnt, hπR_cov, hπR_sat, hafter_len, hafter_sum, hphase1_case⟩ :=
    hphase1
  -- Part 2: Phase 2 leaf/singleton assignment with exchange argument (`k ≥ 3`), maintaining
  -- exact agreement with `greedyAddStep · 1` and conflict-free (antichain) invariant!
  let phase2Scores (t : ℕ) : List ℕ := (fun sc => greedyAddStep sc 1)^[t] afterRoots
  have hp2_len : ∀ t, (phase2Scores t).length = k := fun t => by
    induction t with
    | zero => exact hafter_len
    | succ t ih =>
      rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
        Function.iterate_succ_apply' _ t _, length_greedyAddStep, ih]
  have hp2_sum : ∀ t, (phase2Scores t).sum = (starLeaves G).card + (starRoots G).card + t := by
    intro t
    induction t with
    | zero => simpa [phase2Scores] using hafter_sum
    | succ t ih =>
      rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
        Function.iterate_succ_apply' _ t _, sum_greedyAddStep (hp2_len t ▸ hkpos), ih]
      omega
  -- Non-roots pool `L_pool = starLeaves G ∪ starSingletons G` has cardinality `leafTotal`.
  let L_pool : Finset V := starLeaves G ∪ starSingletons G
  have hL_card : L_pool.card = leafTotal :=
    Finset.card_union_of_disjoint (outStar_partition hG).2.2.1
  have hL_disj_roots : Disjoint L_pool (starRoots G) :=
    Finset.disjoint_union_left.mpr ⟨(outStar_partition hG).1.symm, (outStar_partition hG).2.1.symm⟩
  -- Conflict-free invariant for an allocation extending `πR` by `t` vertices from `L_pool`.
  let ValidP2 (t : ℕ) (π : Allocation V k) : Prop :=
    (∀ j : Fin k, π.items j ∩ starRoots G = πR.items j) ∧
    (∀ j : Fin k, ∀ ℓ ∈ π.items j, ∀ r ∈ π.items j, ¬ G.Adj r ℓ) ∧
    (Finset.univ.biUnion fun j => π.items j \ starRoots G).card = t ∧
    (∀ j : Fin k, satisfaction G π j = (phase2Scores t).getD j.val 0)
  have hp2_realize : ∀ t ≤ leafTotal, ∃ π : Allocation V k, ValidP2 t π := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨πR, fun j => Finset.inter_eq_left.mpr (hπR_sub j), ?_, ?_, hπR_sat⟩
      · intro j ℓ hℓ r _ hadj
        have hleaf : ℓ ∈ starLeaves G := by
          rw [mem_starLeaves, inDegree_eq_card_inNeighbors, Finset.card_pos]
          exact ⟨r, mem_inNeighbors.mpr hadj⟩
        exact Finset.disjoint_left.mp (outStar_partition hG).1 (hπR_sub j hℓ) hleaf
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_sdiff.mp hxj).2 (hπR_sub j (Finset.mem_sdiff.mp hxj).1)
    | succ t ih =>
      intro ht_le
      obtain ⟨π, hroots_eq, hno_adj, hused_card, hsat_t⟩ := ih (Nat.le_of_lt ht_le)
      have hlen_t : (phase2Scores t).length = k := hp2_len t
      have hidx_lt : argMinIdx (phase2Scores t) < k :=
        hlen_t ▸ (argMinIdx_spec (hlen_t ▸ hkpos)).1
      let jStar : Fin k := ⟨argMinIdx (phase2Scores t), hidx_lt⟩
      -- Helper: for any conflict-free `π'` extending `πR`, `satisfaction G π' j` equals
      -- `satisfaction G πR j + (π'.items j \ starRoots G).card`.
      have hsat_formula : ∀ (π' : Allocation V k) (j : Fin k),
          π'.items j ∩ starRoots G = πR.items j →
          (∀ ℓ ∈ π'.items j, ∀ r ∈ π'.items j, ¬ G.Adj r ℓ) →
          satisfaction G π' j = satisfaction G πR j + (π'.items j \ starRoots G).card := by
        intro π' j hr_eq hna
        have hdom_eq : dominatedSet G (π'.items j) =
            dominatedSet G (πR.items j) ∪ (π'.items j \ starRoots G) := by
          ext x
          simp only [mem_dominatedSet, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨v, hv, hvx⟩
            by_cases hvr : v ∈ starRoots G
            · left
              exact ⟨v, hr_eq ▸ Finset.mem_inter.mpr ⟨hv, hvr⟩, hvx⟩
            · have hdeg0 : outDegree G v = 0 := by
                have := mt mem_starRoots.mpr hvr; omega
              have hx_eq : x = v := by
                have hmem : x ∈ succClosed G v := mem_succClosed.mpr hvx
                rw [outStar_succClosed_eq hG v] at hmem
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · rfl
                · have hpos : 0 < outDegree G v := by
                    rw [outDegree_eq_card_outNeighbors]; exact Finset.card_pos.mpr ⟨x, hmem'⟩
                  omega
              subst hx_eq
              exact Or.inr ⟨hv, hvr⟩
          · rintro (⟨r, hr, hrx⟩ | ⟨hx, _⟩)
            · exact ⟨r, (Finset.mem_inter.mp (hr_eq.symm ▸ hr)).1, hrx⟩
            · exact ⟨x, hx, reaches_refl G x⟩
        have hdisj : Disjoint (dominatedSet G (πR.items j)) (π'.items j \ starRoots G) := by
          rw [Finset.disjoint_left]
          intro x hxdom hxsdiff
          obtain ⟨r, hr, hrx⟩ := mem_dominatedSet.mp hxdom
          have hr_in : r ∈ π'.items j := (Finset.mem_inter.mp (hr_eq.symm ▸ hr)).1
          have hmem : x ∈ succClosed G r := mem_succClosed.mpr hrx
          rw [outStar_succClosed_eq hG r] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact (Finset.mem_sdiff.mp hxsdiff).2 (hπR_sub j hr)
          · exact hna x (Finset.mem_sdiff.mp hxsdiff).1 r hr_in (mem_outNeighbors.mp hmem')
        rw [satisfaction_eq_card_dominatedSet, satisfaction_eq_card_dominatedSet, hdom_eq,
          Finset.card_union_of_disjoint hdisj]
      let usedL : Finset V := Finset.univ.biUnion fun j => π.items j \ starRoots G
      have husedL_sub : usedL ⊆ L_pool := by
        intro v hv
        obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hv
        have hnotr := (Finset.mem_sdiff.mp hmem).2
        have hun := (outStar_partition hG).2.2.2
        have hv_un : v ∈ starRoots G ∪ starLeaves G ∪ starSingletons G := hun ▸ Finset.mem_univ v
        simp only [L_pool, Finset.mem_union] at hv_un ⊢; tauto
      have hrem_ne : (L_pool \ usedL).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset husedL_sub, hL_card]
        change usedL.card = t at hused_card
        omega
      -- Helper: no element of `L_pool \ usedL` is allocated to any agent in `π`.
      have hrem_unalloc : ∀ v ∈ L_pool \ usedL, ∀ j : Fin k, v ∉ π.items j := by
        intro v hv j hvj
        obtain ⟨hvL, hvnot⟩ := Finset.mem_sdiff.mp hv
        have hvnotR : v ∉ starRoots G := Finset.disjoint_left.mp hL_disj_roots hvL
        exact hvnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_sdiff.mpr ⟨hvj,
          hvnotR⟩⟩)
      -- Helper: no element of `L_pool` has outgoing arcs.
      have hL_no_out : ∀ v ∈ L_pool, ∀ x : V, ¬ G.Adj v x := by
        intro v hvL x hadj
        have hpos : 0 < outDegree G v := by
          rw [outDegree_eq_card_outNeighbors]; exact Finset.card_pos.mpr ⟨x,
            mem_outNeighbors.mpr hadj⟩
        exact Finset.disjoint_left.mp hL_disj_roots hvL (mem_starRoots.mpr hpos)
      -- Case A: some unassigned leaf/singleton `v` is NOT dominated by any root of `jStar`.
      by_cases hdirect : ∃ v ∈ L_pool \ usedL, ∀ r ∈ πR.items jStar, ¬ G.Adj r v
      · obtain ⟨v, hv_rem, hv_free⟩ := hdirect
        have hvL : v ∈ L_pool := (Finset.mem_sdiff.mp hv_rem).1
        have hvnotR : v ∉ starRoots G := Finset.disjoint_left.mp hL_disj_roots hvL
        let π' : Allocation V k :=
          { items := fun j => if j = jStar then insert v (π.items j) else π.items j
            pairwiseDisjoint := fun a b hab => by
              split_ifs with ha hb
              · exact absurd (ha.trans hb.symm) hab
              · exact Finset.disjoint_insert_left.mpr ⟨hrem_unalloc v hv_rem b,
                π.pairwiseDisjoint a b hab⟩
              · exact Finset.disjoint_insert_right.mpr ⟨hrem_unalloc v hv_rem a,
                π.pairwiseDisjoint a b hab⟩
              · exact π.pairwiseDisjoint a b hab }
        have hroots_eq' : ∀ j : Fin k, π'.items j ∩ starRoots G = πR.items j := fun j => by
          dsimp only [π']
          split_ifs with hj
          · rw [Finset.insert_inter_of_notMem hvnotR]; exact hroots_eq j
          · exact hroots_eq j
        have hno_adj' : ∀ j : Fin k, ∀ ℓ ∈ π'.items j, ∀ r ∈ π'.items j, ¬ G.Adj r ℓ := by
          intro j ℓ hℓ r hr hadj
          dsimp only [π'] at hℓ hr
          split_ifs at hℓ hr with hj
          · subst hj
            rcases Finset.mem_insert.mp hℓ with hℓ_eq | hℓ' <;>
              rcases Finset.mem_insert.mp hr with hr_eq | hr'
            · subst ℓ; subst r; exact hL_no_out v hvL v hadj
            · subst ℓ
              have hr_root : r ∈ starRoots G := mem_starRoots.mpr (by
                rw [outDegree_eq_card_outNeighbors]; exact Finset.card_pos.mpr ⟨v,
                  mem_outNeighbors.mpr hadj⟩)
              exact hv_free r (hroots_eq jStar ▸ Finset.mem_inter.mpr ⟨hr', hr_root⟩) hadj
            · subst r; exact hL_no_out v hvL ℓ hadj
            · exact hno_adj jStar ℓ hℓ' r hr' hadj
          · exact hno_adj j ℓ hℓ r hr hadj
        refine ⟨π', hroots_eq', hno_adj', ?_, ?_⟩
        · have hbi_eq : (Finset.univ.biUnion fun j => π'.items j \ starRoots G) =
          insert v usedL := by
            ext x
            simp only [usedL, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_insert, π']
            constructor
            · rintro ⟨j, hxj, hxnotR⟩
              split_ifs at hxj with hj
              · rcases Finset.mem_insert.mp hxj with rfl | hxj'
                · exact Or.inl rfl
                · exact Or.inr ⟨j, hxj', hxnotR⟩
              · exact Or.inr ⟨j, hxj, hxnotR⟩
            · rintro (rfl | ⟨j, hxj, hxnotR⟩)
              · exact ⟨jStar, by simp, hvnotR⟩
              · refine ⟨j, ?_, hxnotR⟩
                split_ifs
                · exact Finset.mem_insert_of_mem hxj
                · exact hxj
          rw [hbi_eq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_rem).2, hused_card]
        · intro j
          rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
            Function.iterate_succ_apply' _ t _, greedyAddStep_getD (hlen_t.symm ▸ j.isLt)]
          rw [hsat_formula π' j (hroots_eq' j) (hno_adj' j), ← hsat_t j,
            hsat_formula π j (hroots_eq j) (hno_adj j)]
          by_cases hj : j = jStar
          · subst hj
            rw [ite_eq_left rfl]
            have hsdiff : π'.items jStar \ starRoots G =
              insert v (π.items jStar \ starRoots G) := by
              ext x; simp only [π', ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hnr⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hnr⟩
              · rintro (rfl | ⟨hx, hnr⟩)
                · exact ⟨Or.inl rfl, hvnotR⟩
                · exact ⟨Or.inr hx, hnr⟩
            rw [hsdiff, Finset.card_insert_of_notMem
              (fun h => hrem_unalloc v hv_rem jStar (Finset.mem_sdiff.mp h).1)]
            omega
          · have hne_val : j.val ≠ argMinIdx (phase2Scores t) := fun h => hj (Fin.ext h)
            rw [ite_eq_right hne_val]
            simp [π', hj]
      · -- Case B (Exchange argument): every unassigned leaf is a child of a root of `jStar`.
        push Not at hdirect
        obtain ⟨v, hv_rem⟩ := hrem_ne
        have hvL : v ∈ L_pool := (Finset.mem_sdiff.mp hv_rem).1
        have hvnotR : v ∉ starRoots G := Finset.disjoint_left.mp hL_disj_roots hvL
        obtain ⟨r0, hr0, hr0v⟩ := hdirect v hv_rem
        -- Show there exists `h ≠ jStar` and `w ∈ π.items h \ starRoots G` not adjacent to `πR.items
        -- jStar`.
        have hex_swap : ∃ h : Fin k, h ≠ jStar ∧
            ∃ w ∈ π.items h \ starRoots G, ∀ r ∈ πR.items jStar, ¬ G.Adj r w := by
          by_contra hno_swap
          push Not at hno_swap
          -- Every element of `L_pool` is either dominated by a root of `jStar` or already in
          -- `π.items jStar`!
          have hdom_all_L : insert r0 L_pool ⊆ dominatedSet G (π.items jStar) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hx_eq | hxL
            · subst x
              exact mem_dominatedSet.mpr
                ⟨r0, (Finset.mem_inter.mp ((hroots_eq jStar).symm ▸ hr0)).1, reaches_refl G r0⟩
            · by_cases hdom_r : ∃ r ∈ πR.items jStar, G.Adj r x
              · obtain ⟨r, hr, hrx⟩ := hdom_r
                exact mem_dominatedSet.mpr
                  ⟨r, (Finset.mem_inter.mp ((hroots_eq jStar).symm ▸ hr)).1, reaches_single hrx⟩
              · push Not at hdom_r
                -- Then `x` must already be in `usedL` (otherwise contradicts `hdirect`).
                have hx_used : x ∈ usedL := by
                  by_contra hnu
                  obtain ⟨r, hr, hrx⟩ := hdirect x (Finset.mem_sdiff.mpr ⟨hxL, hnu⟩)
                  exact hdom_r r hr hrx
                obtain ⟨h, _, hxh⟩ := Finset.mem_biUnion.mp hx_used
                have hh_eq : h = jStar := by
                  by_contra hne
                  obtain ⟨r, hr, hrx⟩ := hno_swap h hne x hxh
                  exact hdom_r r hr hrx
                subst hh_eq
                exact mem_dominatedSet.mpr ⟨x, (Finset.mem_sdiff.mp hxh).1, reaches_refl G x⟩
          have hr0_notL : r0 ∉ L_pool :=
            Finset.disjoint_right.mp hL_disj_roots (hπR_sub jStar hr0)
          have hjStar_ge : 1 + leafTotal ≤ (phase2Scores t).getD jStar.val 0 := by
            rw [← hsat_t jStar, satisfaction_eq_card_dominatedSet]
            calc 1 + leafTotal = (insert r0 L_pool).card := by
                  rw [Finset.card_insert_of_notMem hr0_notL, hL_card]; omega
              _ ≤ (dominatedSet G (π.items jStar)).card := Finset.card_le_card hdom_all_L
          -- Since `jStar` achieves the minimum score, EVERY agent has score `≥ 1 + leafTotal`.
          have hsum_ge : k * (1 + leafTotal) ≤ (phase2Scores t).sum := by
            rw [list_sum_eq_fin_sum (phase2Scores t) hlen_t]
            calc k * (1 + leafTotal) = ∑ _j : Fin k, (1 + leafTotal) := by simp
              _ ≤ ∑ j : Fin k, (phase2Scores t).getD j.val 0 :=
                Finset.sum_le_sum fun j _ =>
                  hjStar_ge.trans ((argMinIdx_spec (hlen_t ▸ hkpos)).2 j.val (by omega))
          -- Contradiction with `k ≥ 3` and `(starRoots G).card ≤ (starLeaves G).card`!
          have hroots_le_leaves : (starRoots G).card ≤ (starLeaves G).card := by
            rw [outStar_card_leaves hG]
            calc (starRoots G).card = ∑ _r ∈ starRoots G, 1 := by simp
              _ ≤ ∑ r ∈ starRoots G, outDegree G r :=
                Finset.sum_le_sum fun r hr => mem_starRoots.mp hr
          have hsum_t := hp2_sum t
          have h3ge : 3 * (1 + leafTotal) ≤ k * (1 + leafTotal) :=
            Nat.mul_le_mul_right _ hk
          omega
        obtain ⟨h, hne_hj, w, hw_sdiff, hw_free⟩ := hex_swap
        have hw_in_h : w ∈ π.items h := (Finset.mem_sdiff.mp hw_sdiff).1
        have hw_notR : w ∉ starRoots G := (Finset.mem_sdiff.mp hw_sdiff).2
        have hw_in_L : w ∈ L_pool := by
          have hun := (outStar_partition hG).2.2.2
          have hw_un : w ∈ starRoots G ∪ starLeaves G ∪ starSingletons G := hun ▸ Finset.mem_univ w
          simp only [L_pool, Finset.mem_union] at hw_un ⊢; tauto
        have hv_ne_w : v ≠ w := fun heq => hrem_unalloc v hv_rem h (heq ▸ hw_in_h)
        -- Perform the exchange: assign `v` to `h`, reallocate `w` from `h` to `jStar`.
        let π' : Allocation V k :=
          { items := fun j =>
              if j = jStar then insert w (π.items j)
              else if j = h then insert v ((π.items j).erase w)
              else π.items j
            pairwiseDisjoint := fun a b hab => by
              rw [Finset.disjoint_left]
              intro x hxa hxb
              have hnot_in_other : ∀ c, c ≠ h → w ∉ π.items c := fun c hc hwc =>
                Finset.disjoint_left.mp (π.pairwiseDisjoint h c hc.symm) hw_in_h hwc
              by_cases ha1 : a = jStar
              · simp only [ha1, ↓reduceIte] at hxa
                have hb1 : b ≠ jStar := fun hb1 => hab (ha1.trans hb1.symm)
                by_cases hb2 : b = h
                · simp only [hb2, hne_hj, ↓reduceIte] at hxb
                  rcases Finset.mem_insert.mp hxa with hx_eq | hxa'
                  · subst x
                    rcases Finset.mem_insert.mp hxb with heq | hxb'
                    · exact hv_ne_w heq.symm
                    · exact (Finset.mem_erase.mp hxb').1 rfl
                  · rcases Finset.mem_insert.mp hxb with hx_eq | hxb'
                    · subst x; exact hrem_unalloc v hv_rem jStar hxa'
                    · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab)
                        (ha1 ▸ hxa') (hb2 ▸ (Finset.mem_erase.mp hxb').2)
                · simp only [hb1, hb2, ↓reduceIte] at hxb
                  rcases Finset.mem_insert.mp hxa with hx_eq | hxa'
                  · subst x; exact hnot_in_other b hb2 hxb
                  · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab) (ha1 ▸ hxa') hxb
              · by_cases ha2 : a = h
                · simp only [ha2, hne_hj, ↓reduceIte] at hxa
                  by_cases hb1 : b = jStar
                  · simp only [hb1, ↓reduceIte] at hxb
                    rcases Finset.mem_insert.mp hxa with hx_eq | hxa'
                    · subst x
                      rcases Finset.mem_insert.mp hxb with heq | hxb'
                      · exact hv_ne_w heq
                      · exact hrem_unalloc v hv_rem jStar hxb'
                    · rcases Finset.mem_insert.mp hxb with hx_eq | hxb'
                      · subst x; exact (Finset.mem_erase.mp hxa').1 rfl
                      · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab)
                          (ha2 ▸ (Finset.mem_erase.mp hxa').2) (hb1 ▸ hxb')
                  · have hb2 : b ≠ h := fun hb2 => hab (ha2.trans hb2.symm)
                    simp only [hb1, hb2, ↓reduceIte] at hxb
                    rcases Finset.mem_insert.mp hxa with hx_eq | hxa'
                    · subst x; exact hrem_unalloc v hv_rem b hxb
                    · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab)
                        (ha2 ▸ (Finset.mem_erase.mp hxa').2) hxb
                · simp only [ha1, ha2, ↓reduceIte] at hxa
                  by_cases hb1 : b = jStar
                  · simp only [hb1, ↓reduceIte] at hxb
                    rcases Finset.mem_insert.mp hxb with hx_eq | hxb'
                    · subst x; exact hnot_in_other a ha2 hxa
                    · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab) hxa (hb1 ▸ hxb')
                  · by_cases hb2 : b = h
                    · simp only [hb2, hne_hj, ↓reduceIte] at hxb
                      rcases Finset.mem_insert.mp hxb with hx_eq | hxb'
                      · subst x; exact hrem_unalloc v hv_rem a hxa
                      · exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab) hxa
                          (hb2 ▸ (Finset.mem_erase.mp hxb').2)
                    · simp only [hb1, hb2, ↓reduceIte] at hxb
                      exact Finset.disjoint_left.mp (π.pairwiseDisjoint a b hab) hxa hxb }
        have hroots_eq' : ∀ j : Fin k, π'.items j ∩ starRoots G = πR.items j := fun j => by
          dsimp only [π']
          split_ifs with hj1 hj2
          · rw [Finset.insert_inter_of_notMem hw_notR]; exact hroots_eq j
          · rw [Finset.insert_inter_of_notMem hvnotR]
            have her : (π.items j).erase w ∩ starRoots G = π.items j ∩ starRoots G := by
              ext x; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨fun heq => hw_notR (heq ▸ h2), h1⟩, h2⟩⟩
            rw [her]; exact hroots_eq j
          · exact hroots_eq j
        -- Note `v` is NOT adjacent to any root of `h` (its unique parent `r0` belongs to `jStar`!).
        have hv_free_h : ∀ r ∈ πR.items h, ¬ G.Adj r v := by
          intro r hr hrv
          have hr_ne_r0 : r ≠ r0 := fun heq =>
            Finset.disjoint_left.mp (πR.pairwiseDisjoint h jStar hne_hj) hr (heq ▸ hr0)
          exact Finset.disjoint_left.mp (outStar_outNeighbors_disjoint hG hr_ne_r0)
            (mem_outNeighbors.mpr hrv) (mem_outNeighbors.mpr hr0v)
        have hno_adj' : ∀ j : Fin k, ∀ ℓ ∈ π'.items j, ∀ r ∈ π'.items j, ¬ G.Adj r ℓ := by
          intro j ℓ hℓ r hr hadj
          dsimp only [π'] at hℓ hr
          split_ifs at hℓ hr with hj1 hj2
          · subst j
            rcases Finset.mem_insert.mp hℓ with hℓ_eq | hℓ' <;>
              rcases Finset.mem_insert.mp hr with hr_eq | hr'
            · subst ℓ; subst r; exact hL_no_out w hw_in_L w hadj
            · subst ℓ
              have hr_root : r ∈ starRoots G := mem_starRoots.mpr (by
                rw [outDegree_eq_card_outNeighbors]; exact Finset.card_pos.mpr ⟨w,
                  mem_outNeighbors.mpr hadj⟩)
              exact hw_free r (hroots_eq jStar ▸ Finset.mem_inter.mpr ⟨hr', hr_root⟩) hadj
            · subst r; exact hL_no_out w hw_in_L ℓ hadj
            · exact hno_adj jStar ℓ hℓ' r hr' hadj
          · subst j
            rcases Finset.mem_insert.mp hℓ with hℓ_eq | hℓ' <;>
              rcases Finset.mem_insert.mp hr with hr_eq | hr'
            · subst ℓ; subst r; exact hL_no_out v hvL v hadj
            · subst ℓ
              have hr_root : r ∈ starRoots G := mem_starRoots.mpr (by
                rw [outDegree_eq_card_outNeighbors]; exact Finset.card_pos.mpr ⟨v,
                  mem_outNeighbors.mpr hadj⟩)
              exact hv_free_h r
                (hroots_eq h ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hr').2, hr_root⟩) hadj
            · subst r; exact hL_no_out v hvL ℓ hadj
            · exact hno_adj h ℓ (Finset.mem_erase.mp hℓ').2 r (Finset.mem_erase.mp hr').2 hadj
          · exact hno_adj j ℓ hℓ r hr hadj
        refine ⟨π', hroots_eq', hno_adj', ?_, ?_⟩
        · have hbi_eq : (Finset.univ.biUnion fun j => π'.items j \ starRoots G) =
          insert v usedL := by
            ext x
            simp only [usedL, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_insert, π']
            constructor
            · rintro ⟨j, hxj, hxnotR⟩
              split_ifs at hxj with hj1 hj2
              · rcases Finset.mem_insert.mp hxj with rfl | hxj'
                · exact Or.inr ⟨h, hw_in_h, hw_notR⟩
                · exact Or.inr ⟨j, hxj', hxnotR⟩
              · rcases Finset.mem_insert.mp hxj with rfl | hxj'
                · exact Or.inl rfl
                · exact Or.inr ⟨j, (Finset.mem_erase.mp hxj').2, hxnotR⟩
              · exact Or.inr ⟨j, hxj, hxnotR⟩
            · rintro (rfl | ⟨j, hxj, hxnotR⟩)
              · exact ⟨h, by simp [hne_hj], hvnotR⟩
              · by_cases hxw : x = w
                · subst hxw; exact ⟨jStar, by simp, hw_notR⟩
                · refine ⟨j, ?_, hxnotR⟩
                  split_ifs
                  · exact Finset.mem_insert_of_mem hxj
                  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxw, hxj⟩)
                  · exact hxj
          rw [hbi_eq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_rem).2, hused_card]
        · intro j
          rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
            Function.iterate_succ_apply' _ t _, greedyAddStep_getD (hlen_t.symm ▸ j.isLt)]
          rw [hsat_formula π' j (hroots_eq' j) (hno_adj' j), ← hsat_t j,
            hsat_formula π j (hroots_eq j) (hno_adj j)]
          by_cases hj1 : j = jStar
          · subst hj1
            rw [ite_eq_left rfl]
            have hw_not_jStar : w ∉ π.items jStar := fun hmem =>
              Finset.disjoint_left.mp (π.pairwiseDisjoint h jStar hne_hj) hw_in_h hmem
            have hsdiff : π'.items jStar \ starRoots G =
              insert w (π.items jStar \ starRoots G) := by
              ext x; simp only [π', ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hnr⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hnr⟩
              · rintro (rfl | ⟨hx, hnr⟩)
                · exact ⟨Or.inl rfl, hw_notR⟩
                · exact ⟨Or.inr hx, hnr⟩
            rw [hsdiff,
              Finset.card_insert_of_notMem (fun h => hw_not_jStar (Finset.mem_sdiff.mp h).1)]
            omega
          · have hne_val : j.val ≠ argMinIdx (phase2Scores t) := fun h => hj1 (Fin.ext h)
            rw [ite_eq_right hne_val]
            by_cases hj2 : j = h
            · subst j
              have hsdiff : π'.items h \ starRoots G =
                  insert v ((π.items h \ starRoots G).erase w) := by
                ext x
                simp only [π', hne_hj, ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert,
                  Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨hxw, hxh⟩, hnr⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxw, hxh, hnr⟩
                · rintro (rfl | ⟨hxw, hxh, hnr⟩)
                  · exact ⟨Or.inl rfl, hvnotR⟩
                  · exact ⟨Or.inr ⟨hxw, hxh⟩, hnr⟩
              rw [hsdiff, Finset.card_insert_of_notMem
                (fun hmem => hrem_unalloc v hv_rem h
                  (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).1),
                Finset.card_erase_of_mem hw_sdiff]
              have hpos : 0 < (π.items h \ starRoots G).card := Finset.card_pos.mpr ⟨w, hw_sdiff⟩
              omega
            · simp [π', hj1, hj2]
  -- Extract the final realized allocation `πFinal`.
  obtain ⟨πFinal, _, _, _, hπFinal_sat⟩ := hp2_realize leafTotal le_rfl
  refine ⟨⟨πFinal, hπFinal_sat⟩, ?_⟩
  -- Part 3: Unified optimality proof (covers Case 1 and Case 2 simultaneously!).
  have hfin_len : finalScores.length = k := hp2_len leafTotal
  have hfin_sum : finalScores.sum =
      (∑ r ∈ starRoots G, (2 * outDegree G r + 1)) + (starSingletons G).card := by
    have h1 : finalScores.sum = (starLeaves G).card + (starRoots G).card + leafTotal :=
      hp2_sum leafTotal
    have h2 : (starLeaves G).card = ∑ r ∈ starRoots G, outDegree G r := outStar_card_leaves hG
    have h3 : ∑ r ∈ starRoots G, (2 * outDegree G r + 1) =
        2 * (∑ r ∈ starRoots G, outDegree G r) + (starRoots G).card := by
      have aux : ∀ S : Finset V, ∑ r ∈ S, (2 * outDegree G r + 1) =
          2 * (∑ r ∈ S, outDegree G r) + S.card := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
          omega
      exact aux (starRoots G)
    dsimp only [leafTotal] at h1
    omega
  -- Key water-filling invariant: any agent whose score grew in Phase 2 ends at `≤ listMin + 1`.
  have hwf_inv : ∀ t (j : Fin k),
      afterRoots.getD j.val 0 < (phase2Scores t).getD j.val 0 →
        (phase2Scores t).getD j.val 0 ≤ listMin (phase2Scores t) + 1 := by
    intro t
    induction t with
    | zero => intro j h; exact absurd h (lt_irrefl _)
    | succ t ih =>
      intro j hgt
      have hlen_t := hp2_len t
      have hmin_mono := listMin_le_of_add (hlen_t ▸ hkpos) 1
      rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
        Function.iterate_succ_apply' _ t _, greedyAddStep_getD (hlen_t.symm ▸ j.isLt)] at hgt ⊢
      split_ifs at hgt ⊢ with hj
      · have hmin_eq : (phase2Scores t).getD j.val 0 = listMin (phase2Scores t) := by
          rw [hj, listMin]
        omega
      · exact (ih j hgt).trans (Nat.add_le_add_right hmin_mono 1)
  -- Phase 2 monotonicity: every agent's score only increases.
  have hwf_mono : ∀ t (j : Fin k), afterRoots.getD j.val 0 ≤ (phase2Scores t).getD j.val 0 := by
    intro t
    induction t with
    | zero => intro j; exact le_rfl
    | succ t ih =>
      intro j
      rw [show phase2Scores (t + 1) = greedyAddStep (phase2Scores t) 1 from
        Function.iterate_succ_apply' _ t _, greedyAddStep_getD ((hp2_len t).symm ▸ j.isLt)]
      have := ih j
      split_ifs <;> omega
  -- Define `S_min = listMin finalScores` and `H = {j : Fin k | S_min + 2 ≤ finalScores[j]}`.
  set S_min := listMin finalScores
  let H : Finset (Fin k) := Finset.univ.filter fun j => S_min + 2 ≤ finalScores.getD j.val 0
  -- Every `j ∈ H` received 0 leaves in Phase 2 (`finalScores[j] = afterRoots[j]`).
  have hH_no_leaf : ∀ j ∈ H, finalScores.getD j.val 0 = afterRoots.getD j.val 0 := by
    intro j hj
    have hge : S_min + 2 ≤ finalScores.getD j.val 0 := (Finset.mem_filter.mp hj).2
    have hle := hwf_mono leafTotal j
    by_contra hne
    have hlt : afterRoots.getD j.val 0 < finalScores.getD j.val 0 :=
      lt_of_le_of_ne hle (Ne.symm hne)
    have hbound : finalScores.getD j.val 0 ≤ S_min + 1 := hwf_inv leafTotal j hlt
    omega
  -- Every `j ∈ H` received EXACTLY 1 root in Phase 1 (`cnt j = 1`).
  have hH_one_root : ∀ j ∈ H, cnt j = 1 := by
    intro j hj
    have hge2 : 2 ≤ afterRoots.getD j.val 0 := by
      have := (Finset.mem_filter.mp hj).2
      rw [hH_no_leaf j hj] at this; omega
    have hpos : 0 < cnt j := by
      by_contra h0
      have hcnt0 : cnt j = 0 := by omega
      have hempty : πR.items j = ∅ := Finset.card_eq_zero.mp (hπR_cnt j ▸ hcnt0)
      have hsat0 : satisfaction G πR j = 0 := by
        rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion, hempty]; simp
      rw [hπR_sat j] at hsat0; omega
    rcases hphase1_case with hle1 | ⟨hk_lt, hbar_bound⟩
    · have := hle1 j; omega
    · -- Case 2: prove `listMin afterRoots + rootWeights.getD k 0 ≤ S_min`, so no `j`
      -- with `cnt j ≥ 2` can belong to `H`!
      by_contra hne1
      have hge2_cnt : 2 ≤ cnt j := by omega
      have hupper := hbar_bound j hge2_cnt
      have hSmin_ge : listMin afterRoots + rootWeights.getD k 0 ≤ S_min := by
        by_contra hlt_min
        have hlt_min' : S_min < listMin afterRoots + rootWeights.getD k 0 := by omega
        -- For every agent `i`, the number of leaves it received in Phase 2 is `≤ rootWeights.getD k
        -- 0`.
        have hgain_le : ∀ i : Fin k,
            finalScores.getD i.val 0 - afterRoots.getD i.val 0 ≤ rootWeights.getD k 0 := by
          intro i
          by_cases hgr : afterRoots.getD i.val 0 < finalScores.getD i.val 0
          · have h1 : finalScores.getD i.val 0 ≤ S_min + 1 := hwf_inv leafTotal i hgr
            have h2 := listMin_le_getD (hafter_len ▸ hkpos) (by omega : i.val < afterRoots.length)
            omega
          · omega
        have hsum_gain : leafTotal = ∑ i : Fin k,
            (finalScores.getD i.val 0 - afterRoots.getD i.val 0) := by
          have hfin_s : finalScores.sum = (starLeaves G).card + (starRoots G).card + leafTotal :=
            hp2_sum leafTotal
          rw [list_sum_eq_fin_sum finalScores hfin_len] at hfin_s
          rw [list_sum_eq_fin_sum afterRoots hafter_len] at hafter_sum
          have hsub_add : ∑ i : Fin k, (finalScores.getD i.val 0 - afterRoots.getD i.val 0) +
              ∑ i : Fin k, afterRoots.getD i.val 0 = ∑ i : Fin k, finalScores.getD i.val 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hwf_mono leafTotal i)
          omega
        have hleaf_le : leafTotal ≤ k * rootWeights.getD k 0 := by
          rw [hsum_gain]
          calc ∑ i : Fin k, (finalScores.getD i.val 0 - afterRoots.getD i.val 0)
              ≤ ∑ _i : Fin k, rootWeights.getD k 0 := Finset.sum_le_sum fun i _ => hgain_le i
            _ = k * rootWeights.getD k 0 := by simp
        -- But `leafTotal ≥ (starLeaves G).card = rootWeights.sum ≥ (k + 1) * rootWeights[k]`!
        have hleaf_ge : (k + 1) * rootWeights.getD k 0 ≤ leafTotal := by
          have hk1_le : k + 1 ≤ rootWeights.length := by
            simp only [rootWeights, List.length_map]; omega
          have htake_le : (rootWeights.take (k + 1)).sum ≤ rootWeights.sum := by
            have hsp := (List.take_append_drop (k + 1) rootWeights).symm
            conv_rhs => rw [hsp]
            rw [List.sum_append]; omega
          have htake_ge : (k + 1) * rootWeights.getD k 0 ≤ (rootWeights.take (k + 1)).sum := by
            have hpw : rootWeights.Pairwise (· ≥ ·) :=
              List.Pairwise.map (outDegree G) (fun _ _ h => h) hroots_sorted
            have htake_len : (rootWeights.take (k + 1)).length = k + 1 :=
              List.length_take_of_le hk1_le
            have hget_ge : ∀ i (hi : i < (rootWeights.take (k + 1)).length),
                rootWeights.getD k 0 ≤ (rootWeights.take (k + 1))[i] := by
              intro i hi
              rw [List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
              by_cases hik : i = k
              · subst hik; exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hpw) i k (by omega) (by omega) (by omega)
            have hsum_ge_all : ∀ (L : List ℕ) (c : ℕ), (∀ x ∈ L, c ≤ x) → L.length * c ≤ L.sum := by
              intro L c h; induction L with
              | nil => simp
              | cons a l ih =>
                simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
                have h1 := h a (List.mem_cons_self ..)
                have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
                omega
            have hbd := hsum_ge_all (rootWeights.take (k +
              1)) (rootWeights.getD k 0) (fun x hx => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
              exact hget_ge i hi)
            rwa [htake_len] at hbd
          have : rootWeights.sum ≤ leafTotal := by dsimp only [leafTotal]; omega
          exact htake_ge.trans (htake_le.trans this)
        -- Also `rootWeights.getD k 0 ≥ 1` (every star in `rootsList` is nontrivial!).
        have hwk_pos : 1 ≤ rootWeights.getD k 0 := by
          have hk' : k < rootWeights.length := by simp only [rootWeights, List.length_map]; omega
          rw [List.getD_eq_getElem _ _ hk']
          simp only [rootWeights, List.getElem_map]
          exact mem_starRoots.mp ((hroots_mem _).mp (List.getElem_mem hk_lt))
        have hmul_lt : k * rootWeights.getD k 0 < (k + 1) * rootWeights.getD k 0 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have hge := (Finset.mem_filter.mp hj).2
      rw [hH_no_leaf j hj] at hge
      omega
  -- Now finish with the 5-line pigeonhole punchline!
  let R_H : Finset V := H.biUnion πR.items
  have hRH_sub : R_H ⊆ starRoots G := by
    intro r hr; obtain ⟨j, _, hjr⟩ := Finset.mem_biUnion.mp hr; exact hπR_sub j hjr
  have hRH_card : R_H.card = H.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => πR.pairwiseDisjoint i j hij)]
    calc ∑ j ∈ H, (πR.items j).card = ∑ _j ∈ H, 1 :=
          Finset.sum_congr rfl fun j hj => by rw [hπR_cnt j, hH_one_root j hj]
      _ = H.card := by simp
  have hRH_sum : ∑ r ∈ R_H, (outDegree G r + 1) = ∑ j ∈ H, finalScores.getD j.val 0 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => πR.pairwiseDisjoint i j hij)]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp (hπR_cnt j ▸ hH_one_root j hj)
    rw [hr_eq, Finset.sum_singleton, hH_no_leaf j hj, ← hπR_sat j,
      satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion, hr_eq, Finset.singleton_biUnion,
      outStar_card_succClosed hG r, Nat.add_comm]
  -- Let `Hc = univ \ H`. At least one element `jMin ∈ Hc` achieves `S_min`, all others `≤ S_min +
  -- 1`.
  let Hc : Finset (Fin k) := Finset.univ \ H
  have hidx_min : argMinIdx finalScores < k := hfin_len ▸ (argMinIdx_spec (hfin_len ▸ hkpos)).1
  let jMin : Fin k := ⟨argMinIdx finalScores, hidx_min⟩
  have hjMin_Hc : jMin ∈ Hc := by
    simp only [Hc, H, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    change ¬ (S_min + 2 ≤ S_min); omega
  have hHc_sum_lt : ∑ j ∈ Hc, finalScores.getD j.val 0 < Hc.card * (S_min + 1) := by
    have hle_all : ∀ j ∈ Hc, finalScores.getD j.val 0 ≤ S_min + 1 := by
      intro j hj
      simp only [Hc, H, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hj
      omega
    have hlt_min : finalScores.getD jMin.val 0 < S_min + 1 := by
      change S_min < S_min + 1; omega
    calc ∑ j ∈ Hc, finalScores.getD j.val 0
        < ∑ _j ∈ Hc, (S_min + 1) := Finset.sum_lt_sum hle_all ⟨jMin, hjMin_Hc, hlt_min⟩
      _ = Hc.card * (S_min + 1) := by simp
  have hsum_split : ∑ j ∈ H, finalScores.getD j.val 0 + ∑ j ∈ Hc, finalScores.getD j.val 0 =
      finalScores.sum := by
    rw [list_sum_eq_fin_sum finalScores hfin_len]
    exact Finset.sum_add_sum_compl H _
  -- Now test against ANY competing allocation `π'`.
  intro π'
  let hit : Finset (Fin k) := Finset.univ.filter fun j => ¬ Disjoint (π'.items j) R_H
  have hhit_le : hit.card ≤ R_H.card := by
    have hex : ∀ j ∈ hit, ∃ r ∈ R_H, r ∈ π'.items j := by
      intro j hj
      have hnd := (Finset.mem_filter.mp hj).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨r, hrj, hrH⟩ := hnd
      exact ⟨r, hrH, hrj⟩
    -- Use `hit.attach` to avoid needing an `Inhabited V` fallback!
    have hcard_att : hit.attach.card ≤ R_H.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => Classical.choose (hex x.val x.property))
        (fun x _ => (Classical.choose_spec (hex x.val x.property)).1)
        (fun x _ y _ heq => ?_)
      dsimp only at heq
      apply Subtype.ext
      by_contra hne
      have h1 := (Classical.choose_spec (hex x.val x.property)).2
      have h2 := (Classical.choose_spec (hex y.val y.property)).2
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (π'.pairwiseDisjoint x.val y.val hne) h1 h2
    simpa using hcard_att
  let Uall : Finset (Fin k) := Finset.univ \ hit
  have hUall_ge : Hc.card ≤ Uall.card := by
    have h1 : Hc.card + H.card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H), Finset.card_univ,
        Fintype.card_fin]
    have h2 : Uall.card + hit.card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit), Finset.card_univ,
        Fintype.card_fin]
    omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hUall_ge
  have hU_disj : ∀ j ∈ U, Disjoint (π'.items j) R_H := by
    intro j hj
    have hj' := Finset.mem_sdiff.mp (hU_sub hj)
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'
    exact hj'
  have hbound_π' := outStar_sum_satisfaction_le hG π' U R_H hRH_sub hU_disj
  have hU_sum_lt : ∑ j ∈ U, satisfaction G π' j < U.card * (S_min + 1) := by
    rw [hU_card]
    omega
  have hU_ne : U.Nonempty :=
    Finset.card_pos.mp (by rw [hU_card]; exact Finset.card_pos.mpr ⟨jMin, hjMin_Hc⟩)
  by_contra hall_gt
  push Not at hall_gt
  have hge_sum : U.card * (S_min + 1) ≤ ∑ j ∈ U, satisfaction G π' j := by
    calc U.card * (S_min + 1) = ∑ _j ∈ U, (S_min + 1) := by simp
      _ ≤ ∑ j ∈ U, satisfaction G π' j := Finset.sum_le_sum fun j _ => hall_gt j
  omega

end Papers.arxiv_2312_01804
