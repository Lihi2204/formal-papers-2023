module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abbas, Oscar Gustafsson, "Integer
   Linear Programming Modeling of Addition Sequences With Additional Constraints for Evaluation
   of Power Terms", arXiv:2306.15002, https://arxiv.org/abs/2306.15002. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15002.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2306_15002.Bounds

/-!
# Section III.A: Basic ILP Model, Valid Cuts, and Linear Relaxation Tightening

Formalizes the Basic ILP model and cutting planes from Section III.A of
Muhammad Abbas and Oscar Gustafsson (`arXiv:2306.15002`, `main.tex:85-123`):

* **Disproof of literal Eq. (3) over all $k \in K$ (`main.tex:100`)**:
  `IsLiteralBasicILPFeasible.x_eq_zero` proves that quantifying
  $\sum_{(i,j)\in P : i+j = k} y_{i,j} = x_k$ over all $k \in K = \{1, \dots, n_r\}$ forces
  $x_k = 0$ for every $k \in K$, making the literal model infeasible for every nonempty target
  set $T \subseteq K$ (`not_isLiteralBasicILPFeasible`).
* **Objective equivalence (`main.tex:89-96`)**: `IsBasicILPFeasible.ilpObjY_add_one_eq_ilpObjX`
  and `IsBasicLPFeasible.lpObjY_add_one_eq_lpObjX` prove
  $\sum_{(i,j)\in P} y_{i,j} + 1 = \sum_{k \in K} x_k$, showing that minimizing
  $\sum_{(i,j)\in P} y_{i,j}$ and minimizing $\sum_{k \in K} x_k$ have identical minimizers.
* **Exact soundness and completeness (`main.tex:85-117`)**: explicit maps between
  `AdditionDAG`s (with nodes in $K$) and feasible solutions of `IsBasicILPFeasible`, preserving
  operation count, multipliers, and squarers, and proving `minBasicILPObj_eq_minSeqLength`:
  the minimum objective of the repaired Basic ILP equals $l(T)$.
* **Valid cut (`main.tex:117-122`)**: `not_satisfiesLiteralCut` disproves the literal cut at
  $k = 1$, while `IsBasicILPFeasible.satisfiesCut` proves that the repaired cut
  $\sum_{m = \lceil k/2 \rceil}^{k-1} x_m \ge 1$ ($2 \le k \le n_r$) holds for every feasible
  solution whenever $x_{n_r} = 1$ (in particular when $n_r \in T$), leaving the integer feasible
  set and optimum unchanged.
* **Linear relaxation tightening (`main.tex:122`)**: proves on $T = \{5\}$ that the basic LP
  relaxation admits a fractional solution of objective $5/2 < 3$, while every LP solution with
  the repaired cuts has objective at least $3 = l(\{5\})$, attained by an exact integer solution.
-/

namespace Papers.arxiv_2306_15002

public section

/-! ### Disproof of Literal Eq. (3) Quantified Over All `k ∈ K` (`main.tex:100`) -/

/-- Under literal Eq. (3) (`main.tex:100`) quantified over all `k ∈ K = {1, ..., nMax}`, strong
induction forces `x k = 0` for every `k ∈ K`. -/
theorem IsLiteralBasicILPFeasible.x_eq_zero {nMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsLiteralBasicILPFeasible nMax T x y) :
    ∀ k ∈ indexSetK nMax, x k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hk_bounds := mem_indexSetK_iff.mp hk
    rw [← h.gen_eq k hk]
    apply Finset.sum_eq_zero
    intro p hp
    have hp_mem := mem_pairsSummingTo_iff.mp hp
    have hp_P := mem_pairSetP_iff.mp hp_mem.1
    have hp1_lt : p.1 < k := by omega
    have hp1_K : p.1 ∈ indexSetK nMax := mem_indexSetK_iff.mpr ⟨hp_P.1, by omega⟩
    have hx1 : x p.1 = 0 := ih p.1 hp1_lt hp1_K
    have hy_le : y p ≤ x p.1 := h.avail_fst p hp_mem.1
    omega

/-- Literal Eq. (3) over all `k ∈ K` (`main.tex:100`) is infeasible for every nonempty target set
`T ⊆ K`. -/
theorem not_isLiteralBasicILPFeasible {nMax : ℕ} {T : Finset ℕ}
    (hsub : T ⊆ indexSetK nMax) (hne : T.Nonempty) :
    ¬ ∃ x y, IsLiteralBasicILPFeasible nMax T x y := by
  rintro ⟨x, y, h⟩
  obtain ⟨t, ht⟩ := hne
  have h0 : x t = 0 := h.x_eq_zero t (hsub ht)
  have h1 : x t = 1 := h.target_eq t ht
  omega

/-- Concrete infeasibility witness for literal Eq. (3) on the Section II example `T = {3, 7, 11}`
(`main.tex:71, 100`). -/
theorem not_isLiteralBasicILPFeasible_example :
    ¬ ∃ x y, IsLiteralBasicILPFeasible 11 {3, 7, 11} x y := by
  apply not_isLiteralBasicILPFeasible
  · intro t ht
    rw [mem_indexSetK_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  · exact ⟨3, by simp⟩

/-! ### Sum Partition Over `P` and Objective Equivalence (`main.tex:89-96`) -/

/-- Partitioning `pairSetP nMax` by the sum `p.1 + p.2 ∈ {2, ..., nMax}`. -/
theorem sum_pairSetP_eq_sum_pairsSummingTo {α : Type*} [AddCommMonoid α]
    (nMax : ℕ) (f : ℕ × ℕ → α) :
    ∑ p ∈ pairSetP nMax, f p =
      ∑ k ∈ indexSetKGeTwo nMax, ∑ p ∈ pairsSummingTo nMax k, f p := by
  symm
  have hfib : ∑ k ∈ indexSetKGeTwo nMax,
      ∑ p ∈ (pairSetP nMax).filter (fun p ↦ p.1 + p.2 = k), f p =
      ∑ p ∈ pairSetP nMax, f p := by
    refine Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2) ?_ f
    intro p hp
    have hp' := mem_pairSetP_iff.mp hp
    exact mem_indexSetKGeTwo_iff.mpr ⟨by omega, hp'.2.2⟩
  rw [← hfib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pairsSummingTo_eq_filter]

/-- Splitting `indexSetK nMax` (`1 ≤ nMax`) into `1` and `indexSetKGeTwo nMax`. -/
theorem indexSetK_eq_insert_one {nMax : ℕ} (hn : 1 ≤ nMax) :
    indexSetK nMax = insert 1 (indexSetKGeTwo nMax) := by
  ext k
  simp only [mem_indexSetK_iff, Finset.mem_insert, mem_indexSetKGeTwo_iff]
  omega

/-- Objective equivalence (`main.tex:89-96`): for every feasible Basic ILP solution (`1 ≤ nMax`),
`∑_{(i,j) ∈ P} y_{i,j} + 1 = ∑_{k ∈ K} x_k`. -/
theorem IsBasicILPFeasible.ilpObjY_add_one_eq_ilpObjX {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    ilpObjY nMax y + 1 = ilpObjX nMax x := by
  rw [ilpObjY_eq_sum, ilpObjX_eq_sum, sum_pairSetP_eq_sum_pairsSummingTo,
    indexSetK_eq_insert_one hn, Finset.sum_insert (by rw [mem_indexSetKGeTwo_iff]; omega),
    h.x_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ h.gen_eq k hk

/-- Objective comparison equivalence (`main.tex:92-95`): minimizing `∑ y_{i,j}` and minimizing
`∑ x_k` induce the exact same ordering on feasible solutions. -/
theorem IsBasicILPFeasible.ilpObjY_le_iff_ilpObjX_le {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x₁ x₂ : ℕ → ℕ} {y₁ y₂ : ℕ × ℕ → ℕ}
    (h₁ : IsBasicILPFeasible nMax T x₁ y₁) (h₂ : IsBasicILPFeasible nMax T x₂ y₂) :
    ilpObjY nMax y₁ ≤ ilpObjY nMax y₂ ↔ ilpObjX nMax x₁ ≤ ilpObjX nMax x₂ := by
  have e1 := h₁.ilpObjY_add_one_eq_ilpObjX hn
  have e2 := h₂.ilpObjY_add_one_eq_ilpObjX hn
  omega

/-- Continuous LP analogue of `ilpObjY_add_one_eq_ilpObjX`:
`lpObjY nMax y + 1 = lpObjX nMax x`. -/
theorem IsBasicLPFeasible.lpObjY_add_one_eq_lpObjX {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℝ} {y : ℕ × ℕ → ℝ} (h : IsBasicLPFeasible nMax T x y) :
    lpObjY nMax y + 1 = lpObjX nMax x := by
  rw [lpObjY_eq_sum, lpObjX_eq_sum, sum_pairSetP_eq_sum_pairsSummingTo,
    indexSetK_eq_insert_one hn, Finset.sum_insert (by rw [mem_indexSetKGeTwo_iff]; omega),
    h.x_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ h.gen_eq k hk

/-! ### Exact Correspondence Between `AdditionDAG`s and Feasible Basic ILP Solutions -/

/-- Binary `x` indicator vector associated with an `AdditionDAG`. -/
def AdditionDAG.toILPX (G : AdditionDAG) (k : ℕ) : ℕ :=
  if k ∈ G.nodes then 1 else 0

/-- Binary `y` indicator vector associated with an `AdditionDAG`. -/
def AdditionDAG.toILPY (G : AdditionDAG) (p : ℕ × ℕ) : ℕ :=
  if p.1 + p.2 ∈ G.nodes ∧ p.1 + p.2 ≠ 1 ∧ G.parents (p.1 + p.2) = p then 1 else 0

/-- Characterization of `G.toILPX k = 1`. -/
theorem AdditionDAG.toILPX_eq_one_iff (G : AdditionDAG) (k : ℕ) :
    G.toILPX k = 1 ↔ k ∈ G.nodes := by
  dsimp [AdditionDAG.toILPX]
  split_ifs with h <;> simp [h]

/-- `G.toILPX k = 0` when `k ∉ G.nodes`. -/
theorem AdditionDAG.toILPX_eq_zero_of_not_mem (G : AdditionDAG) {k : ℕ} (hk : k ∉ G.nodes) :
    G.toILPX k = 0 := by
  dsimp [AdditionDAG.toILPX]
  exact ite_eq_right fun h ↦ absurd h hk

/-- Characterization of `G.toILPY p = 1`. -/
theorem AdditionDAG.toILPY_eq_one_iff (G : AdditionDAG) (p : ℕ × ℕ) :
    G.toILPY p = 1 ↔ p.1 + p.2 ∈ G.nodes ∧ p.1 + p.2 ≠ 1 ∧ G.parents (p.1 + p.2) = p := by
  dsimp [AdditionDAG.toILPY]
  split_ifs with h <;> simp [h]

/-- Completeness of the repaired Basic ILP: every `AdditionDAG` computing `T` with all nodes
at most `nMax` yields a feasible Basic ILP solution. -/
theorem AdditionDAG.toBasicILP_feasible (G : AdditionDAG) {nMax : ℕ} {T : Finset ℕ}
    (hT : G.ComputesSet T) (hbound : ∀ k ∈ G.nodes, k ≤ nMax) :
    IsBasicILPFeasible nMax T G.toILPX G.toILPY where
  x_binary := fun k _ ↦ by
    dsimp [AdditionDAG.toILPX]
    split_ifs <;> omega
  y_binary := fun p _ ↦ by
    dsimp [AdditionDAG.toILPY]
    split_ifs <;> omega
  x_one := (G.toILPX_eq_one_iff 1).mpr G.one_mem
  gen_eq := fun k hk ↦ by
    have hk' := mem_indexSetKGeTwo_iff.mp hk
    have hne1 : k ≠ 1 := by omega
    by_cases hkG : k ∈ G.nodes
    · have hv := G.parents_valid k hkG hne1
      have hp_mem : G.parents k ∈ pairsSummingTo nMax k := by
        rw [mem_pairsSummingTo_iff, mem_pairSetP_iff]
        exact ⟨⟨G.pos_of_mem _ hv.1, hv.2.2.1, by have := hbound k hkG; omega⟩, hv.2.2.2⟩
      rw [Finset.sum_eq_single (G.parents k)]
      · rw [(G.toILPX_eq_one_iff k).mpr hkG, (G.toILPY_eq_one_iff _).mpr]
        exact ⟨hv.2.2.2.symm ▸ hkG, hv.2.2.2.symm ▸ hne1, by rw [hv.2.2.2]⟩
      · intro p hp hne
        have hp_sum : p.1 + p.2 = k := (mem_pairsSummingTo_iff.mp hp).2
        dsimp [AdditionDAG.toILPY]
        split_ifs with hc
        · rw [hp_sum] at hc
          exact absurd hc.2.2.symm hne
        · rfl
      · intro hnot
        exact absurd hp_mem hnot
    · have hx0 : G.toILPX k = 0 := by
        dsimp [AdditionDAG.toILPX]
        exact ite_eq_right fun h ↦ absurd h hkG
      rw [hx0]
      apply Finset.sum_eq_zero
      intro p hp
      have hp_sum : p.1 + p.2 = k := (mem_pairsSummingTo_iff.mp hp).2
      dsimp [AdditionDAG.toILPY]
      split_ifs with hc
      · rw [hp_sum] at hc
        exact absurd hc.1 hkG
      · rfl
  avail_fst := fun p _ ↦ by
    dsimp [AdditionDAG.toILPY, AdditionDAG.toILPX]
    split_ifs with hc hmem
    · exact le_rfl
    · have hv := G.parents_valid (p.1 + p.2) hc.1 hc.2.1
      rw [hc.2.2] at hv
      exact absurd hv.1 hmem
    · omega
    · exact le_rfl
  avail_snd := fun p _ ↦ by
    dsimp [AdditionDAG.toILPY, AdditionDAG.toILPX]
    split_ifs with hc hmem
    · exact le_rfl
    · have hv := G.parents_valid (p.1 + p.2) hc.1 hc.2.1
      rw [hc.2.2] at hv
      exact absurd hv.2.1 hmem
    · omega
    · exact le_rfl
  target_eq := fun k hk ↦ (G.toILPX_eq_one_iff k).mpr ((G.computesSet_iff T).mp hT hk)

/-- The ILP objective `ilpObjY` of `G.toILPY` equals `G.ops`. -/
theorem AdditionDAG.toILP_objY_eq_ops (G : AdditionDAG) {nMax : ℕ}
    (hbound : ∀ k ∈ G.nodes, k ≤ nMax) :
    ilpObjY nMax G.toILPY = G.ops := by
  have hn : 1 ≤ nMax := hbound 1 G.one_mem
  have hcomp0 : G.ComputesSet ∅ := (G.computesSet_iff ∅).mpr (Finset.empty_subset _)
  have hfeas := G.toBasicILP_feasible hcomp0 hbound
  have hrel := hfeas.ilpObjY_add_one_eq_ilpObjX hn
  have hx_card : ilpObjX nMax G.toILPX = G.nodes.card := by
    rw [ilpObjX_eq_sum]
    have hsum : ∑ k ∈ indexSetK nMax, G.toILPX k =
        ((indexSetK nMax).filter (fun k ↦ k ∈ G.nodes)).card := by
      dsimp [AdditionDAG.toILPX]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    congr 1
    ext k
    simp only [Finset.mem_filter, mem_indexSetK_iff, and_iff_right_iff_imp]
    intro hk
    exact ⟨G.pos_of_mem k hk, hbound k hk⟩
  have hops := G.ops_add_one
  omega

/-- Auxiliary fiberwise count matching `AdditionDAG` filtered operations to `G.toILPY` sums. -/
private theorem AdditionDAG.toILP_filter_sum_eq (G : AdditionDAG) {nMax : ℕ}
    (hbound : ∀ k ∈ G.nodes, k ≤ nMax) (pred : ℕ × ℕ → Prop) [DecidablePred pred] :
    ∑ p ∈ (pairSetP nMax).filter pred, G.toILPY p =
      ((G.nodes.erase 1).filter fun k ↦ pred (G.parents k)).card := by
  have hcard_eq : ((G.nodes.erase 1).filter fun k ↦ pred (G.parents k)).card =
      ∑ k ∈ G.nodes.erase 1, if pred (G.parents k) then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard_eq]
  have hsum_P : ∑ p ∈ (pairSetP nMax).filter pred, G.toILPY p =
      ∑ p ∈ pairSetP nMax, if pred p then G.toILPY p else 0 := by
    rw [Finset.sum_filter]
  rw [hsum_P, sum_pairSetP_eq_sum_pairsSummingTo]
  have hsub : G.nodes.erase 1 ⊆ indexSetKGeTwo nMax := by
    intro k hk
    have hk' := Finset.mem_erase.mp hk
    have hpos := G.pos_of_mem k hk'.2
    have hle := hbound k hk'.2
    exact mem_indexSetKGeTwo_iff.mpr ⟨by omega, hle⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_erase.mp hk
    have hv := G.parents_valid k hk'.2 hk'.1
    have hp_mem : G.parents k ∈ pairsSummingTo nMax k := by
      rw [mem_pairsSummingTo_iff, mem_pairSetP_iff]
      exact ⟨⟨G.pos_of_mem _ hv.1, hv.2.2.1, by have := hbound k hk'.2; omega⟩, hv.2.2.2⟩
    rw [Finset.sum_eq_single (G.parents k)]
    · have hy1 : G.toILPY (G.parents k) = 1 :=
        (G.toILPY_eq_one_iff _).mpr ⟨hv.2.2.2.symm ▸ hk'.2, hv.2.2.2.symm ▸ hk'.1,
          by rw [hv.2.2.2]⟩
      rw [hy1]
    · intro p hp hne
      have hp_sum : p.1 + p.2 = k := (mem_pairsSummingTo_iff.mp hp).2
      split_ifs with hpred
      · dsimp [AdditionDAG.toILPY]
        split_ifs with hc
        · rw [hp_sum] at hc
          exact absurd hc.2.2.symm hne
        · rfl
      · rfl
    · intro hnot
      exact absurd hp_mem hnot
  · intro k hk hnot
    have hk' := mem_indexSetKGeTwo_iff.mp hk
    have hnotG : k ∉ G.nodes := fun hG ↦ hnot (Finset.mem_erase.mpr ⟨by omega, hG⟩)
    apply Finset.sum_eq_zero
    intro p hp
    have hp_sum : p.1 + p.2 = k := (mem_pairsSummingTo_iff.mp hp).2
    split_ifs with hpred
    · dsimp [AdditionDAG.toILPY]
      split_ifs with hc
      · rw [hp_sum] at hc
        exact absurd hc.1 hnotG
      · rfl
    · rfl

/-- The ILP multiplier count of `G.toILPY` equals `G.numMultipliers`. -/
theorem AdditionDAG.toILP_numMultipliers_eq (G : AdditionDAG) {nMax : ℕ}
    (hbound : ∀ k ∈ G.nodes, k ≤ nMax) :
    ilpNumMultipliers nMax G.toILPY = G.numMultipliers := by
  rw [ilpNumMultipliers_eq_sum, G.numMultipliers_eq_card]
  exact G.toILP_filter_sum_eq hbound (fun p ↦ p.1 ≠ p.2)

/-- The ILP squarer count of `G.toILPY` equals `G.numSquarers`. -/
theorem AdditionDAG.toILP_numSquarers_eq (G : AdditionDAG) {nMax : ℕ}
    (hbound : ∀ k ∈ G.nodes, k ≤ nMax) :
    ilpNumSquarers nMax G.toILPY = G.numSquarers := by
  rw [ilpNumSquarers_eq_sum, G.numSquarers_eq_card]
  exact G.toILP_filter_sum_eq hbound (fun p ↦ p.1 = p.2)

/-- Helper: if a sum of `{0, 1}`-valued natural numbers over a finset equals `1`, then there is
a unique element in the finset attaining `1`. -/
private theorem existsUnique_of_sum_eq_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (hbin : ∀ a ∈ s, f a ≤ 1) (hsum : ∑ a ∈ s, f a = 1) :
    ∃! a, a ∈ s ∧ f a = 1 := by
  classical
  have hex : ∃ a ∈ s, f a ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨a, ha, hfa⟩ := hex
  have hfa1 : f a = 1 := by have := hbin a ha; omega
  refine ⟨a, ⟨ha, hfa1⟩, ?_⟩
  rintro b ⟨hb, hfb1⟩
  by_contra hba
  have hle : f a + f b ≤ ∑ c ∈ s, f c := by
    have hsub : ({a, b} : Finset α) ⊆ s := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ha
      · rw [Finset.mem_singleton.mp hc']
        exact hb
    have hsum2 : ∑ c ∈ ({a, b} : Finset α), f c = f a + f b := by
      rw [Finset.sum_pair (Ne.symm hba)]
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset hsub
  omega

/-- For any feasible Basic ILP solution and active non-unit node `k`, there is a unique pair
`p ∈ pairsSummingTo nMax k` with `y p = 1`. -/
theorem IsBasicILPFeasible.existsUnique_parent {nMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {k : ℕ} (hk : k ∈ indexSetKGeTwo nMax) (hx : x k = 1) :
    ∃! p, p ∈ pairsSummingTo nMax k ∧ y p = 1 := by
  apply existsUnique_of_sum_eq_one
  · intro p hp
    exact h.y_binary p (mem_pairsSummingTo_iff.mp hp).1
  · rw [h.gen_eq k hk, hx]

/-- When `x k = 0` (`2 ≤ k ≤ nMax`), every pair summing to `k` satisfies `y p = 0`. -/
theorem IsBasicILPFeasible.y_eq_zero_of_x_eq_zero {nMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {k : ℕ} (hk : k ∈ indexSetKGeTwo nMax) (hx : x k = 0)
    {p : ℕ × ℕ} (hp : p ∈ pairsSummingTo nMax k) :
    y p = 0 := by
  have hsum : ∑ q ∈ pairsSummingTo nMax k, y q = 0 := by rw [h.gen_eq k hk, hx]
  exact (Finset.sum_eq_zero_iff.mp hsum) p hp

/-- Soundness map: construct the canonical `AdditionDAG` from any feasible Basic ILP solution
(`1 ≤ nMax`). -/
noncomputable def IsBasicILPFeasible.toAdditionDAG {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    AdditionDAG := by
  classical
  exact
    { nodes := (indexSetK nMax).filter fun k ↦ x k = 1
      one_mem := Finset.mem_filter.mpr ⟨mem_indexSetK_iff.mpr ⟨le_rfl, hn⟩, h.x_one⟩
      pos_of_mem := fun k hk ↦ (mem_indexSetK_iff.mp (Finset.mem_filter.mp hk).1).1
      parents := fun k ↦
        if hk : k ∈ indexSetKGeTwo nMax ∧ x k = 1 then
          Classical.choose (h.existsUnique_parent hk.1 hk.2).exists
        else (0, 0)
      parents_valid := fun k hk hne ↦ by
        have hkf := Finset.mem_filter.mp hk
        have hkK := mem_indexSetK_iff.mp hkf.1
        have hk2 : k ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨by omega, hkK.2⟩
        split_ifs with hc
        · have hspec := Classical.choose_spec (h.existsUnique_parent hc.1 hc.2).exists
          have hp_mem := mem_pairsSummingTo_iff.mp hspec.1
          have hp_P := mem_pairSetP_iff.mp hp_mem.1
          have hp1_K : (Classical.choose (h.existsUnique_parent hc.1 hc.2).exists).1 ∈
              indexSetK nMax :=
            mem_indexSetK_iff.mpr ⟨hp_P.1, by omega⟩
          have hp2_K : (Classical.choose (h.existsUnique_parent hc.1 hc.2).exists).2 ∈
              indexSetK nMax :=
            mem_indexSetK_iff.mpr ⟨by omega, by omega⟩
          have hx1 : x (Classical.choose (h.existsUnique_parent hc.1 hc.2).exists).1 = 1 := by
            have hle := h.avail_fst _ hp_mem.1
            have hbin := h.x_binary _ hp1_K
            omega
          have hx2 : x (Classical.choose (h.existsUnique_parent hc.1 hc.2).exists).2 = 1 := by
            have hle := h.avail_snd _ hp_mem.1
            have hbin := h.x_binary _ hp2_K
            omega
          exact ⟨Finset.mem_filter.mpr ⟨hp1_K, hx1⟩, Finset.mem_filter.mpr ⟨hp2_K, hx2⟩,
            hp_P.2.1, hp_mem.2⟩
        · exact absurd ⟨hk2, hkf.2⟩ hc
      parents_default := fun k hk ↦ by
        split_ifs with hc
        · rcases hk with hnot | rfl
          · have hkK : k ∈ indexSetK nMax := by
              have := mem_indexSetKGeTwo_iff.mp hc.1
              exact mem_indexSetK_iff.mpr ⟨by omega, this.2⟩
            exact absurd (Finset.mem_filter.mpr ⟨hkK, hc.2⟩) hnot
          · have := mem_indexSetKGeTwo_iff.mp hc.1
            omega
        · rfl }

/-- Node membership characterization for `h.toAdditionDAG hn`. -/
theorem IsBasicILPFeasible.mem_toAdditionDAG_iff {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) (k : ℕ) :
    k ∈ (h.toAdditionDAG hn).nodes ↔ k ∈ indexSetK nMax ∧ x k = 1 := by
  dsimp [IsBasicILPFeasible.toAdditionDAG]
  exact Finset.mem_filter

/-- Every node of `h.toAdditionDAG hn` is at most `nMax`. -/
theorem IsBasicILPFeasible.toAdditionDAG_le_nMax {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {k : ℕ} (hk : k ∈ (h.toAdditionDAG hn).nodes) :
    k ≤ nMax :=
  (mem_indexSetK_iff.mp ((h.mem_toAdditionDAG_iff hn k).mp hk).1).2

/-- Soundness: `h.toAdditionDAG hn` computes the target set `T` whenever `T ⊆ K`. -/
theorem IsBasicILPFeasible.toAdditionDAG_computesSet {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    (hsub : T ⊆ indexSetK nMax) :
    (h.toAdditionDAG hn).ComputesSet T := by
  rw [AdditionDAG.computesSet_iff]
  intro t ht
  exact (h.mem_toAdditionDAG_iff hn t).mpr ⟨hsub ht, h.target_eq t ht⟩

/-- Parents in `h.toAdditionDAG hn` agree with the active `y p = 1` pairs. -/
theorem IsBasicILPFeasible.toAdditionDAG_parents_eq_iff {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {p : ℕ × ℕ} (hp : p ∈ pairSetP nMax) :
    (p.1 + p.2 ∈ (h.toAdditionDAG hn).nodes ∧ p.1 + p.2 ≠ 1 ∧
      (h.toAdditionDAG hn).parents (p.1 + p.2) = p) ↔ y p = 1 := by
  have hp_P := mem_pairSetP_iff.mp hp
  have hk2 : p.1 + p.2 ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨by omega, hp_P.2.2⟩
  have hkK : p.1 + p.2 ∈ indexSetK nMax := mem_indexSetK_iff.mpr ⟨by omega, hp_P.2.2⟩
  have hne1 : p.1 + p.2 ≠ 1 := by omega
  have hp_sum : p ∈ pairsSummingTo nMax (p.1 + p.2) := mem_pairsSummingTo_iff.mpr ⟨hp, rfl⟩
  constructor
  · rintro ⟨hmem, _, hpar⟩
    have hx1 : x (p.1 + p.2) = 1 := ((h.mem_toAdditionDAG_iff hn _).mp hmem).2
    dsimp [IsBasicILPFeasible.toAdditionDAG] at hpar
    split_ifs at hpar with hc
    · have hspec := Classical.choose_spec (h.existsUnique_parent hc.1 hc.2).exists
      rw [hpar] at hspec
      exact hspec.2
    · exact absurd ⟨hk2, hx1⟩ hc
  · intro hy1
    have hx1 : x (p.1 + p.2) = 1 := by
      have hsum := h.gen_eq (p.1 + p.2) hk2
      have hge : y p ≤ ∑ q ∈ pairsSummingTo nMax (p.1 + p.2), y q :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp_sum
      have hbin := h.x_binary _ hkK
      omega
    refine ⟨(h.mem_toAdditionDAG_iff hn _).mpr ⟨hkK, hx1⟩, hne1, ?_⟩
    dsimp [IsBasicILPFeasible.toAdditionDAG]
    split_ifs with hc
    · have huniq := h.existsUnique_parent hc.1 hc.2
      have hspec := Classical.choose_spec huniq.exists
      exact huniq.unique hspec ⟨hp_sum, hy1⟩
    · exact absurd ⟨hk2, hx1⟩ hc

/-- Round-trip identity on `x` (`k ∈ K`). -/
theorem IsBasicILPFeasible.toAdditionDAG_toILPX {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {k : ℕ} (hk : k ∈ indexSetK nMax) :
    (h.toAdditionDAG hn).toILPX k = x k := by
  dsimp [AdditionDAG.toILPX]
  split_ifs with hm
  · exact (((h.mem_toAdditionDAG_iff hn k).mp hm).2).symm
  · have hbin := h.x_binary k hk
    by_contra hne
    have hx1 : x k = 1 := by omega
    exact hm ((h.mem_toAdditionDAG_iff hn k).mpr ⟨hk, hx1⟩)

/-- Round-trip identity on `y` (`p ∈ P`). -/
theorem IsBasicILPFeasible.toAdditionDAG_toILPY {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    {p : ℕ × ℕ} (hp : p ∈ pairSetP nMax) :
    (h.toAdditionDAG hn).toILPY p = y p := by
  dsimp [AdditionDAG.toILPY]
  split_ifs with hm
  · exact ((h.toAdditionDAG_parents_eq_iff hn hp).mp hm).symm
  · have hbin := h.y_binary p hp
    by_contra hne
    have hy1 : y p = 1 := by omega
    exact hm ((h.toAdditionDAG_parents_eq_iff hn hp).mpr hy1)

/-- Round-trip identity on `AdditionDAG`: converting to Basic ILP and back recovers `G` verbatim. -/
theorem AdditionDAG.toBasicILP_toAdditionDAG (G : AdditionDAG) {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hT : G.ComputesSet T) (hbound : ∀ k ∈ G.nodes, k ≤ nMax) :
    (G.toBasicILP_feasible hT hbound).toAdditionDAG hn = G := by
  apply AdditionDAG.ext
  · ext k
    rw [(G.toBasicILP_feasible hT hbound).mem_toAdditionDAG_iff hn k, G.toILPX_eq_one_iff]
    exact ⟨fun h ↦ h.2, fun hk ↦ ⟨mem_indexSetK_iff.mpr ⟨G.pos_of_mem k hk, hbound k hk⟩, hk⟩⟩
  · funext k
    by_cases hkG : k ∈ G.nodes ∧ k ≠ 1
    · have hv := G.parents_valid k hkG.1 hkG.2
      have hpP : G.parents k ∈ pairSetP nMax := mem_pairSetP_iff.mpr
        ⟨G.pos_of_mem _ hv.1, hv.2.2.1, by have := hbound k hkG.1; omega⟩
      have hy1 : G.toILPY (G.parents k) = 1 :=
        (G.toILPY_eq_one_iff _).mpr ⟨hv.2.2.2.symm ▸ hkG.1, hv.2.2.2.symm ▸ hkG.2,
          by rw [hv.2.2.2]⟩
      have hpar := ((G.toBasicILP_feasible hT hbound).toAdditionDAG_parents_eq_iff hn hpP).mpr hy1
      rw [hv.2.2.2] at hpar
      exact hpar.2.2
    · have hnot : k ∉ G.nodes ∨ k = 1 := by tauto
      have hnot' : k ∉ ((G.toBasicILP_feasible hT hbound).toAdditionDAG hn).nodes ∨ k = 1 := by
        rcases hnot with h | h
        · left
          rw [(G.toBasicILP_feasible hT hbound).mem_toAdditionDAG_iff hn k, G.toILPX_eq_one_iff]
          exact fun hc ↦ h hc.2
        · exact Or.inr h
      rw [((G.toBasicILP_feasible hT hbound).toAdditionDAG hn).parents_default k hnot',
        G.parents_default k hnot]

/-- Operation count preservation for `h.toAdditionDAG`. -/
theorem IsBasicILPFeasible.toAdditionDAG_ops_eq {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    (h.toAdditionDAG hn).ops = ilpObjY nMax y := by
  rw [← (h.toAdditionDAG hn).toILP_objY_eq_ops (fun k hk ↦ h.toAdditionDAG_le_nMax hn hk),
    ilpObjY_eq_sum, ilpObjY_eq_sum]
  exact Finset.sum_congr rfl fun p hp ↦ h.toAdditionDAG_toILPY hn hp

/-- Multiplier count preservation for `h.toAdditionDAG`. -/
theorem IsBasicILPFeasible.toAdditionDAG_numMultipliers_eq {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    (h.toAdditionDAG hn).numMultipliers = ilpNumMultipliers nMax y := by
  rw [← (h.toAdditionDAG hn).toILP_numMultipliers_eq (fun k hk ↦ h.toAdditionDAG_le_nMax hn hk),
    ilpNumMultipliers_eq_sum, ilpNumMultipliers_eq_sum]
  exact Finset.sum_congr rfl fun p hp ↦
    h.toAdditionDAG_toILPY hn (Finset.mem_filter.mp hp).1

/-- Squarer count preservation for `h.toAdditionDAG`. -/
theorem IsBasicILPFeasible.toAdditionDAG_numSquarers_eq {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    (h.toAdditionDAG hn).numSquarers = ilpNumSquarers nMax y := by
  rw [← (h.toAdditionDAG hn).toILP_numSquarers_eq (fun k hk ↦ h.toAdditionDAG_le_nMax hn hk),
    ilpNumSquarers_eq_sum, ilpNumSquarers_eq_sum]
  exact Finset.sum_congr rfl fun p hp ↦
    h.toAdditionDAG_toILPY hn (Finset.mem_filter.mp hp).1

/-- Minimum objective value of the repaired Basic ILP (`main.tex:90`). -/
noncomputable def minBasicILPObj (nMax : ℕ) (T : Finset ℕ) : ℕ :=
  sInf { v : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ ilpObjY nMax y = v }

/-- Upper bound for `minBasicILPObj`. -/
theorem minBasicILPObj_le {nMax : ℕ} {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ}
    (h : IsBasicILPFeasible nMax T x y) :
    minBasicILPObj nMax T ≤ ilpObjY nMax y :=
  Nat.sInf_le ⟨x, y, h, rfl⟩

/-- Lower-bound principle for `minBasicILPObj`. -/
theorem le_minBasicILPObj {nMax b : ℕ} {T : Finset ℕ}
    (hne : ∃ x y, IsBasicILPFeasible nMax T x y)
    (hb : ∀ x y, IsBasicILPFeasible nMax T x y → b ≤ ilpObjY nMax y) :
    b ≤ minBasicILPObj nMax T := by
  obtain ⟨x₀, y₀, h₀⟩ := hne
  exact le_csInf ⟨ilpObjY nMax y₀, x₀, y₀, h₀, rfl⟩
    (by rintro _ ⟨x, y, h, rfl⟩; exact hb x y h)

/-- Main Basic ILP Correctness Theorem (`main.tex:89-90, 117`):
for any `1 ≤ nMax` and target set `T ⊆ K = {1, ..., nMax}`, the optimal value of the repaired
Basic ILP equals the minimum addition-sequence length `minSeqLength T`. -/
theorem minBasicILPObj_eq_minSeqLength {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hsub : T ⊆ indexSetK nMax) :
    minBasicILPObj nMax T = minSeqLength T := by
  have hpos : ∀ t ∈ T, 1 ≤ t := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).1
  have hboundT : ∀ t ∈ T, t ≤ nMax := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).2
  obtain ⟨G₀, hG₀, hG₀_le⟩ := exists_dag_computesSet hn hsub
  have hILP_ne : { v : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ ilpObjY nMax y = v }.Nonempty :=
    ⟨ilpObjY nMax G₀.toILPY, G₀.toILPX, G₀.toILPY, G₀.toBasicILP_feasible hG₀ hG₀_le, rfl⟩
  apply le_antisymm
  · obtain ⟨c, hc, hclen⟩ := exists_additionSequence_length_eq_minSeqLength
      (exists_additionSequence hpos)
    let G := c.toAdditionDAG.truncate nMax hn
    have hcomp : G.ComputesSet T := by
      apply c.toAdditionDAG.truncate_computesSet hn _ hboundT
      rw [AdditionDAG.computesSet_iff]
      intro t ht
      rw [c.toAdditionDAG_nodes]
      exact List.mem_toFinset.mpr ((c.isAdditionSequence_iff T).mp hc t ht)
    have hle : ∀ k ∈ G.nodes, k ≤ nMax := fun k hk ↦ by
      rw [c.toAdditionDAG.truncate_nodes] at hk
      exact (Finset.mem_filter.mp hk).2
    have hfeas := G.toBasicILP_feasible hcomp hle
    have hobj : ilpObjY nMax G.toILPY = G.ops := G.toILP_objY_eq_ops hle
    have hops : G.ops ≤ c.length := by
      rw [← c.toAdditionDAG_ops]
      exact c.toAdditionDAG.truncate_ops_le nMax hn
    calc minBasicILPObj nMax T
        ≤ ilpObjY nMax G.toILPY := Nat.sInf_le ⟨G.toILPX, G.toILPY, hfeas, rfl⟩
      _ = G.ops := hobj
      _ ≤ c.length := hops
      _ = minSeqLength T := hclen
  · apply le_csInf hILP_ne
    rintro v ⟨x, y, hfeas, rfl⟩
    rw [← hfeas.toAdditionDAG_ops_eq hn]
    exact minSeqLength_le_of_dag (hfeas.toAdditionDAG hn) (hfeas.toAdditionDAG_computesSet hn hsub)

/-! ### Proposed Valid Cut (`main.tex:117-122`) -/

/-- Disproof of the literal cut (`main.tex:119`) quantified over all `k ∈ K`:
at `k = 1`, the interval `Icc ⌈1/2⌉ 0 = Icc 1 0` is empty, so its sum is `0 < 1`. -/
theorem not_satisfiesLiteralCut {nMax : ℕ} (hn : 1 ≤ nMax) (x : ℕ → ℕ) :
    ¬ SatisfiesLiteralCut nMax x := by
  intro h
  have h1 := (satisfiesLiteralCut_iff nMax x).mp h 1 (mem_indexSetK_iff.mpr ⟨le_rfl, hn⟩)
  have hempty : Finset.Icc ((1 + 1) / 2) (1 - 1) = ∅ := by decide
  rw [hempty, Finset.sum_empty] at h1
  omega

/-- Validity of the repaired cut (`main.tex:119`) for all `k ∈ {2, ..., nMax}`:
every feasible solution of the repaired Basic ILP with `x nMax = 1` (in particular whenever
`nMax ∈ T`) automatically satisfies `∑_{m = ⌈k/2⌉}^{k-1} x_m ≥ 1` for every `2 ≤ k ≤ nMax`. -/
theorem IsBasicILPFeasible.satisfiesCut {nMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) (hmax : x nMax = 1) :
    SatisfiesCut nMax x := by
  rw [satisfiesCut_iff]
  intro k hk
  have hk' := mem_indexSetKGeTwo_iff.mp hk
  let S := (indexSetK nMax).filter fun u ↦ k ≤ u ∧ x u = 1
  have hSne : S.Nonempty :=
    ⟨nMax, Finset.mem_filter.mpr ⟨mem_indexSetK_iff.mpr ⟨by omega, le_rfl⟩, hk'.2, hmax⟩⟩
  let u := S.min' hSne
  have hu_mem : u ∈ S := Finset.min'_mem S hSne
  have huf := Finset.mem_filter.mp hu_mem
  have huK := mem_indexSetK_iff.mp huf.1
  have hu2 : u ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨by omega, huK.2⟩
  obtain ⟨p, ⟨hp_sum, hyp1⟩, _⟩ := h.existsUnique_parent hu2 huf.2.2
  have hp_mem := mem_pairsSummingTo_iff.mp hp_sum
  have hp_P := mem_pairSetP_iff.mp hp_mem.1
  have hp2_K : p.2 ∈ indexSetK nMax := mem_indexSetK_iff.mpr ⟨by omega, by omega⟩
  have hxp2 : x p.2 = 1 := by
    have hle := h.avail_snd p hp_mem.1
    have hbin := h.x_binary p.2 hp2_K
    omega
  have hp2_lt_k : p.2 < k := by
    by_contra hge
    have hp2_S : p.2 ∈ S := Finset.mem_filter.mpr ⟨hp2_K, by omega, hxp2⟩
    have hmin := Finset.min'_le S p.2 hp2_S
    omega
  have hp2_in_Icc : p.2 ∈ Finset.Icc ((k + 1) / 2) (k - 1) := by
    rw [Finset.mem_Icc]
    omega
  calc 1 = x p.2 := hxp2.symm
    _ ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp2_in_Icc

/-- When `nMax ∈ T`, adding the repaired cut leaves the integer feasible set unchanged
(`main.tex:117-118`: "These are not required for solving the problem"). -/
theorem isBasicILPFeasible_iff_with_cut {nMax : ℕ} {T : Finset ℕ} (hmax : nMax ∈ T)
    (x : ℕ → ℕ) (y : ℕ × ℕ → ℕ) :
    IsBasicILPFeasible nMax T x y ↔ IsBasicILPFeasible nMax T x y ∧ SatisfiesCut nMax x :=
  ⟨fun h ↦ ⟨h, h.satisfiesCut (h.target_eq nMax hmax)⟩, fun h ↦ h.1⟩

/-- Adding the repaired cut preserves the exact optimal value `minSeqLength T` whenever
`nMax ∈ T ⊆ K`. -/
theorem minBasicILPWithCutObj_eq_minSeqLength {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hsub : T ⊆ indexSetK nMax) (hmax : nMax ∈ T) :
    sInf { v : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ SatisfiesCut nMax x ∧
      ilpObjY nMax y = v } = minSeqLength T := by
  have heq : { v : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ SatisfiesCut nMax x ∧
      ilpObjY nMax y = v } =
      { v : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ ilpObjY nMax y = v } := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, h, _, hv⟩
      exact ⟨x, y, h, hv⟩
    · rintro ⟨x, y, h, hv⟩
      exact ⟨x, y, h, h.satisfiesCut (h.target_eq nMax hmax), hv⟩
  rw [heq]
  exact minBasicILPObj_eq_minSeqLength hn hsub

/-! ### Linear Relaxation Monotonicity and Strict Tightening to Integrality (`main.tex:122`) -/

/-- General LP relaxation chain (`main.tex:122`):
1. Every lower bound of the basic LP relaxation is a lower bound of the LP with cuts.
2. Every lower bound of the LP with cuts is at most `l(T)` (since an optimal integer sequence
   casts to a feasible LP-with-cuts solution of objective `l(T)`). -/
theorem lp_relaxation_chain {nMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hsub : T ⊆ indexSetK nMax) (hmax : nMax ∈ T) :
    (∀ B : ℝ, (∀ x y, IsBasicLPFeasible nMax T x y → B ≤ lpObjY nMax y) →
      ∀ x y, IsBasicLPFeasible nMax T x y → SatisfiesLPCut nMax x → B ≤ lpObjY nMax y) ∧
    (∀ B : ℝ, (∀ x y, IsBasicLPFeasible nMax T x y → SatisfiesLPCut nMax x → B ≤ lpObjY nMax y) →
      B ≤ (minSeqLength T : ℝ)) := by
  refine ⟨fun B hB x y h _ ↦ hB x y h, fun B hB ↦ ?_⟩
  have hpos : ∀ t ∈ T, 1 ≤ t := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).1
  have hboundT : ∀ t ∈ T, t ≤ nMax := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).2
  obtain ⟨c, hc, hclen⟩ := exists_additionSequence_length_eq_minSeqLength
    (exists_additionSequence hpos)
  let G := c.toAdditionDAG.truncate nMax hn
  have hcomp : G.ComputesSet T := by
    apply c.toAdditionDAG.truncate_computesSet hn _ hboundT
    rw [AdditionDAG.computesSet_iff]
    intro t ht
    rw [c.toAdditionDAG_nodes]
    exact List.mem_toFinset.mpr ((c.isAdditionSequence_iff T).mp hc t ht)
  have hle : ∀ k ∈ G.nodes, k ≤ nMax := fun k hk ↦ by
    dsimp only [G] at hk
    rw [c.toAdditionDAG.truncate_nodes] at hk
    exact (Finset.mem_filter.mp hk).2
  have hfeas := G.toBasicILP_feasible hcomp hle
  have hcut := hfeas.satisfiesCut (hfeas.target_eq nMax hmax)
  have hB_le := hB (fun k ↦ (G.toILPX k : ℝ)) (fun p ↦ (G.toILPY p : ℝ)) hfeas.toLP hcut.toLP
  rw [← ilpObjY_cast_eq_lpObjY] at hB_le
  have hops : ilpObjY nMax G.toILPY ≤ minSeqLength T := by
    rw [G.toILP_objY_eq_ops hle, ← hclen, ← c.toAdditionDAG_ops]
    exact c.toAdditionDAG.truncate_ops_le nMax hn
  exact le_trans hB_le (by exact_mod_cast hops)

/-- Exact minimum addition-sequence length for `T = {5}`: `l({5}) = 3`. -/
theorem minSeqLength_five : minSeqLength {5} = 3 := by
  have hlo : 3 ≤ minSeqLength {5} := by
    have h := clog_le_minSeqLength (n := 5) (T := {5})
      (fun t ht ↦ by simp only [Finset.mem_singleton] at ht; omega) (by simp)
    have hc : Nat.clog 2 5 = 3 := by decide
    omega
  have hhi : minSeqLength {5} ≤ 3 := by
    let G0 := AdditionDAG.trivial
    have h1 : 1 ∈ G0.nodes := G0.one_mem
    let G1 := G0.insertStep h1 h1
    have h2 : 2 ∈ G1.nodes := G0.add_mem_insertStep h1 h1
    let G2 := G1.insertStep h2 h2
    have h4 : 4 ∈ G2.nodes := G1.add_mem_insertStep h2 h2
    have h1_2 : 1 ∈ G2.nodes := G2.one_mem
    let G3 := G2.insertStep h1_2 h4
    have h5 : 5 ∈ G3.nodes := G2.add_mem_insertStep h1_2 h4
    have hcomp : G3.ComputesSet {5} := by
      rw [AdditionDAG.computesSet_iff]
      intro t ht
      simp only [Finset.mem_singleton] at ht
      exact ht ▸ h5
    have h0 : G0.ops = 0 := AdditionDAG.trivial_ops
    have h01 : G1.ops ≤ G0.ops + 1 := G0.insertStep_ops_le h1 h1
    have h12 : G2.ops ≤ G1.ops + 1 := G1.insertStep_ops_le h2 h2
    have h23 : G3.ops ≤ G2.ops + 1 := G2.insertStep_ops_le h1_2 h4
    have hle := minSeqLength_le_of_dag G3 hcomp
    omega
  omega

/-- Fractional LP solution for `T = {5}` without cuts achieving objective `5 / 2 < 3`
(`main.tex:122`). -/
theorem exists_lp_five_eq_five_halves :
    ∃ x y, IsBasicLPFeasible 5 {5} x y ∧ lpObjY 5 y = (5 : ℝ) / 2 := by
  let x : ℕ → ℝ := fun k ↦
    if k = 1 ∨ k = 5 then 1 else if k = 2 ∨ k = 3 ∨ k = 4 then 1 / 2 else 0
  let y : ℕ × ℕ → ℝ := fun p ↦
    if p = (1, 1) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (1, 4) ∨ p = (2, 3) then 1 / 2 else 0
  have hfeas : IsBasicLPFeasible 5 {5} x y :=
    { x_nonneg := fun k _ ↦ by dsimp [x]; split_ifs <;> norm_num
      x_le_one := fun k _ ↦ by dsimp [x]; split_ifs <;> norm_num
      y_nonneg := fun p _ ↦ by dsimp [y]; split_ifs <;> norm_num
      y_le_one := fun p _ ↦ by dsimp [y]; split_ifs <;> norm_num
      x_one := by dsimp [x]
      gen_eq := fun k hk ↦ by
        obtain ⟨hk2, hk5⟩ := mem_indexSetKGeTwo_iff.mp hk
        have hsum_eq : ∀ s : Finset (ℕ × ℕ), pairsSummingTo 5 k = s →
            ∑ p ∈ s, y p = x k → ∑ p ∈ pairsSummingTo 5 k, y p = x k := fun s hs h ↦ hs ▸ h
        interval_cases k
        · apply hsum_eq {(1, 1)}
          · rw [pairsSummingTo_eq_filter, pairSetP_eq_filter]; decide
          · simp [x, y]
        · apply hsum_eq {(1, 2)}
          · rw [pairsSummingTo_eq_filter, pairSetP_eq_filter]; decide
          · simp [x, y]
        · apply hsum_eq {(1, 3), (2, 2)}
          · rw [pairsSummingTo_eq_filter, pairSetP_eq_filter]; decide
          · simp [x, y]
        · apply hsum_eq {(1, 4), (2, 3)}
          · rw [pairsSummingTo_eq_filter, pairSetP_eq_filter]; decide
          · rw [Finset.sum_pair (by decide : (1, 4) ≠ (2, 3))]
            dsimp [x, y]
            norm_num
      avail_fst := fun p hp ↦ by
        obtain ⟨hi1, hij, hsum⟩ := mem_pairSetP_iff.mp hp
        rcases p with ⟨i, j⟩
        dsimp at hi1 hij hsum
        dsimp [x, y]
        have hi : i ≤ 5 := by omega
        have hj : j ≤ 5 := by omega
        have hj1 : 1 ≤ j := by omega
        interval_cases i <;> interval_cases j <;> (try omega) <;> norm_num
      avail_snd := fun p hp ↦ by
        obtain ⟨hi1, hij, hsum⟩ := mem_pairSetP_iff.mp hp
        rcases p with ⟨i, j⟩
        dsimp at hi1 hij hsum
        dsimp [x, y]
        have hi : i ≤ 5 := by omega
        have hj : j ≤ 5 := by omega
        have hj1 : 1 ≤ j := by omega
        interval_cases i <;> interval_cases j <;> (try omega) <;> norm_num
      target_eq := fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk
        subst hk
        simp [x] }
  refine ⟨x, y, hfeas, ?_⟩
  have hrel := hfeas.lpObjY_add_one_eq_lpObjX (by decide)
  rw [lpObjX_eq_sum, indexSetK_eq_Icc] at hrel
  have hK : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hK] at hrel
  have hsum5 : ∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), x k =
      x 1 + x 2 + x 3 + x 4 + x 5 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum5] at hrel
  have hx1 : x 1 = 1 := by dsimp [x]
  have hx2 : x 2 = 1 / 2 := by dsimp [x]
  have hx3 : x 3 = 1 / 2 := by dsimp [x]
  have hx4 : x 4 = 1 / 2 := by dsimp [x]
  have hx5 : x 5 = 1 := by dsimp [x]
  linarith

/-- Every LP solution with the repaired cuts for `T = {5}` has objective at least `3 = l({5})`
(`main.tex:122`). -/
theorem three_le_lpWithCut_five {x : ℕ → ℝ} {y : ℕ × ℕ → ℝ}
    (h : IsBasicLPFeasible 5 {5} x y) (hcut : SatisfiesLPCut 5 x) :
    (3 : ℝ) ≤ lpObjY 5 y := by
  have hrel := h.lpObjY_add_one_eq_lpObjX (by decide)
  rw [lpObjX_eq_sum, indexSetK_eq_Icc] at hrel
  have hK : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hK] at hrel
  have hsum5 : ∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), x k =
      x 1 + x 2 + x 3 + x 4 + x 5 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum5] at hrel
  have hx1 : x 1 = 1 := h.x_one
  have hx5 : x 5 = 1 := h.target_eq 5 (by simp)
  have hcut3 : (1 : ℝ) ≤ x 2 := by
    have hc :=
      (satisfiesLPCut_iff 5 x).mp hcut 3 (mem_indexSetKGeTwo_iff.mpr ⟨by decide, by decide⟩)
    have hI : Finset.Icc ((3 + 1) / 2) (3 - 1) = {2} := by decide
    rw [hI, Finset.sum_singleton] at hc
    exact hc
  have hcut5 : (1 : ℝ) ≤ x 3 + x 4 := by
    have hc :=
      (satisfiesLPCut_iff 5 x).mp hcut 5 (mem_indexSetKGeTwo_iff.mpr ⟨by decide, by decide⟩)
    have hI : Finset.Icc ((5 + 1) / 2) (5 - 1) = {3, 4} := by decide
    rw [hI, Finset.sum_pair (by decide)] at hc
    exact hc
  linarith

/-- Strict LP relaxation tightening and integrality (`main.tex:122`): on `T = {5}`, the basic LP
relaxation attains a fractional value `5 / 2 < 3`, whereas adding the repaired cuts makes
`3 = l({5})` the exact least LP objective value, attained by a valid integer solution. -/
theorem lp_cut_strictly_tightens_to_integer_optimum :
    (∃ x y, IsBasicLPFeasible 5 {5} x y ∧ lpObjY 5 y = (5 : ℝ) / 2) ∧
    IsLeast { v : ℝ | ∃ x y, IsBasicLPFeasible 5 {5} x y ∧ SatisfiesLPCut 5 x ∧
      lpObjY 5 y = v } (minSeqLength {5} : ℝ) ∧
    (∃ x y, IsBasicILPFeasible 5 {5} x y ∧ SatisfiesCut 5 x ∧
      ilpObjY 5 y = minSeqLength {5}) := by
  let G0 := AdditionDAG.trivial
  have h1 : 1 ∈ G0.nodes := G0.one_mem
  let G1 := G0.insertStep h1 h1
  have h2 : 2 ∈ G1.nodes := G0.add_mem_insertStep h1 h1
  let G2 := G1.insertStep h2 h2
  have h4 : 4 ∈ G2.nodes := G1.add_mem_insertStep h2 h2
  have h1_2 : 1 ∈ G2.nodes := G2.one_mem
  let G3 := G2.insertStep h1_2 h4
  have h5 : 5 ∈ G3.nodes := G2.add_mem_insertStep h1_2 h4
  have hcomp : G3.ComputesSet {5} := by
    rw [AdditionDAG.computesSet_iff]
    intro t ht
    simp only [Finset.mem_singleton] at ht
    exact ht ▸ h5
  have hbound : ∀ k ∈ G3.nodes, k ≤ 5 := by
    intro k hk
    dsimp only [G3] at hk
    rw [G2.insertStep_nodes] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact le_rfl
    · dsimp only [G2] at hk2
      rw [G1.insertStep_nodes] at hk2
      rcases Finset.mem_insert.mp hk2 with rfl | hk1
      · decide
      · dsimp only [G1] at hk1
        rw [G0.insertStep_nodes] at hk1
        rcases Finset.mem_insert.mp hk1 with rfl | hk0
        · decide
        · dsimp only [G0] at hk0
          rw [AdditionDAG.trivial_nodes] at hk0
          simp only [Finset.mem_singleton] at hk0
          omega
  have hfeas := G3.toBasicILP_feasible hcomp hbound
  have hcut := hfeas.satisfiesCut (hfeas.target_eq 5 (by simp))
  have hops3 : ilpObjY 5 G3.toILPY = minSeqLength {5} := by
    rw [minSeqLength_five, G3.toILP_objY_eq_ops hbound]
    have hlo : 3 ≤ G3.ops := by
      have := minSeqLength_le_of_dag G3 hcomp
      rw [minSeqLength_five] at this
      exact this
    have h0 : G0.ops = 0 := AdditionDAG.trivial_ops
    have h01 : G1.ops ≤ G0.ops + 1 := G0.insertStep_ops_le h1 h1
    have h12 : G2.ops ≤ G1.ops + 1 := G1.insertStep_ops_le h2 h2
    have h23 : G3.ops ≤ G2.ops + 1 := G2.insertStep_ops_le h1_2 h4
    omega
  refine ⟨exists_lp_five_eq_five_halves, ⟨?_, ?_⟩, G3.toILPX, G3.toILPY, hfeas, hcut, hops3⟩
  · exact ⟨fun k ↦ (G3.toILPX k : ℝ), fun p ↦ (G3.toILPY p : ℝ), hfeas.toLP, hcut.toLP,
      by rw [← ilpObjY_cast_eq_lpObjY, hops3]⟩
  · rintro v ⟨x, y, hlp, hcut_lp, rfl⟩
    rw [minSeqLength_five]
    exact_mod_cast three_le_lpWithCut_five hlp hcut_lp

end

end Papers.arxiv_2306_15002
