module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.StepAveraging
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Step Extremal Order Preservation and Gap Bounds on Complete Repulsive Networks

Formalizes Section 4 single-step comparison results (`ex_article.tex:259–425`) on
`SignedOpinionNetwork.completeRepulsive V` (`0 < c`): comparison sets (`commonUpperRep`,
`uniqueUpperRep`, `commonLowerRep`, `uniqueLowerRep`, `crossRep`), extremal order preservation
(`lemma:order`, `cor:order`, `cor:lowest`), second-extremal bounds (`lemma:max`, `cor:min`), and
the consecutive gap bound (`lemma:gapwidth`).

## Formalization Notes
- `lemma:order`, `cor:order`, `lemma:max`, `cor:min`: completeness, `j ≠ i`, and tie-breaking are
  made explicit on `completeRepulsive V`; `lemma:gapwidth` handles empty `L_{ij}`/`U_{ij}`.
- `cor:min` (`ex_article.tex:363`): swaps `x_i(t+1) - x_j(t+1)` and `|U'_{ij}|` for
  `x_j(t+1) - x_i(t+1)` and `|U'_{ji}|`.
-/

public section

namespace Papers.arxiv_2301_02210

/-! ### Comparison neighbor sets (`ex_article.tex:266–272`) -/

section ComparisonSets

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Common upper repulsive neighbors $U_{ij}(t) = U_i(t) \cap U_j(t)$. -/
noncomputable def commonUpperRep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    Finset V := upperRepNeighbors G c x i ∩ upperRepNeighbors G c x j

/-- Definitional expansion of `commonUpperRep`. -/
theorem commonUpperRep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    commonUpperRep G c x i j = upperRepNeighbors G c x i ∩ upperRepNeighbors G c x j := by
  unfold commonUpperRep; rfl

/-- Membership characterization of `commonUpperRep`. -/
theorem mem_commonUpperRep_iff {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j k : V} :
    k ∈ commonUpperRep G c x i j ↔
      k ∈ upperRepNeighbors G c x i ∧ k ∈ upperRepNeighbors G c x j := by
  rw [commonUpperRep_def, Finset.mem_inter]

/-- Symmetry of `commonUpperRep` in `i` and `j`. -/
theorem commonUpperRep_comm (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    commonUpperRep G c x i j = commonUpperRep G c x j i := by
  rw [commonUpperRep_def, commonUpperRep_def, Finset.inter_comm]

/-- Unique upper repulsive neighbors $U'_{ij}(t) = U_i(t) \setminus U_{ij}(t)$. -/
noncomputable def uniqueUpperRep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    Finset V := upperRepNeighbors G c x i \ commonUpperRep G c x i j

/-- Definitional expansion of `uniqueUpperRep`. -/
theorem uniqueUpperRep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    uniqueUpperRep G c x i j = upperRepNeighbors G c x i \ commonUpperRep G c x i j := by
  unfold uniqueUpperRep; rfl

/-- Membership characterization of `uniqueUpperRep`. -/
theorem mem_uniqueUpperRep_iff {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j k : V} :
    k ∈ uniqueUpperRep G c x i j ↔
      k ∈ upperRepNeighbors G c x i ∧ k ∉ upperRepNeighbors G c x j := by
  rw [uniqueUpperRep_def, commonUpperRep_def, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- Common lower repulsive neighbors $L_{ij}(t) = L_i(t) \cap L_j(t)$. -/
noncomputable def commonLowerRep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    Finset V := lowerRepNeighbors G c x i ∩ lowerRepNeighbors G c x j

/-- Definitional expansion of `commonLowerRep`. -/
theorem commonLowerRep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    commonLowerRep G c x i j = lowerRepNeighbors G c x i ∩ lowerRepNeighbors G c x j := by
  unfold commonLowerRep; rfl

/-- Membership characterization of `commonLowerRep`. -/
theorem mem_commonLowerRep_iff {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j k : V} :
    k ∈ commonLowerRep G c x i j ↔
      k ∈ lowerRepNeighbors G c x i ∧ k ∈ lowerRepNeighbors G c x j := by
  rw [commonLowerRep_def, Finset.mem_inter]

/-- Symmetry of `commonLowerRep` in `i` and `j`. -/
theorem commonLowerRep_comm (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    commonLowerRep G c x i j = commonLowerRep G c x j i := by
  rw [commonLowerRep_def, commonLowerRep_def, Finset.inter_comm]

/-- Unique lower repulsive neighbors $L'_{ji}(t) = L_j(t) \setminus L_{ij}(t)$. -/
noncomputable def uniqueLowerRep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (j i : V) :
    Finset V := lowerRepNeighbors G c x j \ commonLowerRep G c x i j

/-- Definitional expansion of `uniqueLowerRep`. -/
theorem uniqueLowerRep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (j i : V) :
    uniqueLowerRep G c x j i = lowerRepNeighbors G c x j \ commonLowerRep G c x i j := by
  unfold uniqueLowerRep; rfl

/-- Membership characterization of `uniqueLowerRep`. -/
theorem mem_uniqueLowerRep_iff {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j k : V} :
    k ∈ uniqueLowerRep G c x j i ↔
      k ∈ lowerRepNeighbors G c x j ∧ k ∉ lowerRepNeighbors G c x i := by
  rw [uniqueLowerRep_def, commonLowerRep_def, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- Cross-repulsive neighbors $W_{ij}(t) = L_i(t) \cap U_j(t)$ pushing `i` up and `j` down. -/
noncomputable def crossRep (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    Finset V := lowerRepNeighbors G c x i ∩ upperRepNeighbors G c x j

/-- Definitional expansion of `crossRep`. -/
theorem crossRep_def (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    crossRep G c x i j = lowerRepNeighbors G c x i ∩ upperRepNeighbors G c x j := by
  unfold crossRep; rfl

/-- Membership characterization of `crossRep`. -/
theorem mem_crossRep_iff {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j k : V} :
    k ∈ crossRep G c x i j ↔ k ∈ lowerRepNeighbors G c x i ∧ k ∈ upperRepNeighbors G c x j := by
  rw [crossRep_def, Finset.mem_inter]

end ComparisonSets

/-! ### Helper lemmas, `OrderDual` duality, and top-pair decomposition -/

section Helpers

private theorem sum_const_mul_le_sum {V : Type*} {s : Finset V} {f : V → ℝ} {b : ℝ}
    (h : ∀ k ∈ s, b ≤ f k) : (s.card : ℝ) * b ≤ ∑ k ∈ s, f k := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem sum_le_card_mul {V : Type*} {s : Finset V} {f : V → ℝ} {b : ℝ}
    (h : ∀ k ∈ s, f k ≤ b) : (∑ k ∈ s, f k) ≤ (s.card : ℝ) * b := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem gap_half_le {a b da db c ma mb ub lb : ℝ} (hda : 0 < da) (hdb : 0 < db)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hD : da + ma = db + mb) (ha : a ≤ da * ub)
    (hb : db * lb ≤ b) (hnum : a + ma * ub - (b + mb * lb) ≤ (da + ma) * c) :
    a / da - b / db ≤ c := by
  have h1 : a / da ≤ (a + ma * ub) / (da + ma) :=
    (div_le_div_iff₀ hda (by linarith)).mpr (by nlinarith)
  have h2 : (b + mb * lb) / (db + mb) ≤ b / db :=
    (div_le_div_iff₀ (by linarith) hdb).mpr (by nlinarith)
  have h3 : (a + ma * ub) / (da + ma) - (b + mb * lb) / (da + ma) ≤ c := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]; linarith
  rw [← hD] at h2; linarith

variable {V : Type*} [LinearOrder V] [Fintype V]

private theorem lowerRep_eq_union (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i j : V) :
    lowerRepNeighbors G c x j = commonLowerRep G c x i j ∪ uniqueLowerRep G c x j i := by
  ext k; simp only [Finset.mem_union, mem_commonLowerRep_iff, mem_uniqueLowerRep_iff]; tauto

private theorem disjoint_commonLower_uniqueLower (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ)
    (i j : V) : Disjoint (commonLowerRep G c x i j) (uniqueLowerRep G c x j i) :=
  Finset.disjoint_left.mpr fun _ hL hL' ↦
    (mem_uniqueLowerRep_iff.mp hL').2 (mem_commonLowerRep_iff.mp hL).1

private theorem repulsiveStep_completeRepulsive_eq {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i =
      (x i + ∑ k ∈ upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i, (x k - c) +
        ∑ k ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i, (x k + c)) /
        (1 + ((upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ) +
          ((lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ)) := by
  rw [repulsiveStep_eq_average _ hc x i, posNeighbors_completeRepulsive hc]; simp

private theorem upperRep_eq_empty_of_max (c : ℝ) {x : V → ℝ} {i : V}
    (hle : ∀ k, x k ≤ x i) (htie : ∀ k, x k = x i → k ≤ i) :
    upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i = ∅ := by
  ext k; simp only [mem_upperRepNeighbors_completeRepulsive_iff, Finset.notMem_empty, iff_false]
  rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
  · exact absurd (hle k) (not_le.mpr h1)
  · exact absurd (htie k h1) (not_le.mpr h2)

private theorem mem_upperRep_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i k : V}
    (hk : k ∈ upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i) :
    x i ≤ x k ∧ x k < x i + c := by
  rw [mem_upperRepNeighbors_completeRepulsive_iff] at hk
  rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem mem_lowerRep_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i k : V}
    (hk : k ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i) :
    x i - c < x k ∧ x k ≤ x i := by
  rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hk
  rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem ne_of_mem_lowerRep {c : ℝ} {x : V → ℝ} {i k : V}
    (hk : k ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i) : k ≠ i := by
  rintro rfl; rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hk
  rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> exact lt_irrefl _ ‹_›

private theorem upperRep_ofDual_eq (c : ℝ) (x : V → ℝ) (i : V) :
    upperRepNeighbors (SignedOpinionNetwork.completeRepulsive Vᵒᵈ) c
        (fun v ↦ -x (OrderDual.ofDual v)) (OrderDual.toDual i) =
      (lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).map
        OrderDual.toDual.toEmbedding := by
  ext k; rw [Finset.mem_map, mem_upperRepNeighbors_completeRepulsive_iff]
  simp only [OrderDual.ofDual_toDual, Equiv.toEmbedding_apply]
  refine ⟨fun hk ↦ ⟨OrderDual.ofDual k, mem_lowerRepNeighbors_completeRepulsive_iff.mpr ?_, rfl⟩,
    fun ⟨j, hj, hjk⟩ ↦ ?_⟩
  · rcases hk with ⟨_, _⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, OrderDual.toDual_lt_toDual.mp h2⟩
  · subst hjk; rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hj
    simp only [OrderDual.ofDual_toDual, neg_lt_neg_iff, sub_neg_eq_add, neg_add_lt_iff_lt_add,
      neg_inj, OrderDual.toDual_lt_toDual]
    exact hj.imp (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩) fun ⟨_, h⟩ ↦ ⟨by linarith, h⟩

private theorem lowerRep_ofDual_eq (c : ℝ) (x : V → ℝ) (i : V) :
    lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive Vᵒᵈ) c
        (fun v ↦ -x (OrderDual.ofDual v)) (OrderDual.toDual i) =
      (upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).map
        OrderDual.toDual.toEmbedding := by
  ext k; rw [Finset.mem_map, mem_lowerRepNeighbors_completeRepulsive_iff]
  simp only [OrderDual.ofDual_toDual, Equiv.toEmbedding_apply]
  refine ⟨fun hk ↦ ⟨OrderDual.ofDual k, mem_upperRepNeighbors_completeRepulsive_iff.mpr ?_, rfl⟩,
    fun ⟨j, hj, hjk⟩ ↦ ?_⟩
  · rcases hk with ⟨_, _⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, OrderDual.toDual_lt_toDual.mp h2⟩
  · subst hjk; rw [mem_upperRepNeighbors_completeRepulsive_iff] at hj
    simp only [OrderDual.ofDual_toDual, neg_lt_neg_iff, sub_neg_eq_add, neg_add_lt_iff_lt_add,
      neg_inj, OrderDual.toDual_lt_toDual]
    exact hj.imp (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩) fun ⟨_, h⟩ ↦ ⟨by linarith, h⟩

private theorem repulsiveStep_completeRepulsive_ofDual {c : ℝ} (hc : 0 < c) (x : V → ℝ)
    (i : V) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive Vᵒᵈ) c
        (fun v ↦ -x (OrderDual.ofDual v)) (OrderDual.toDual i) =
      -repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i := by
  let G := SignedOpinionNetwork.completeRepulsive V
  rw [repulsiveStep_completeRepulsive_eq hc, repulsiveStep_completeRepulsive_eq hc,
    upperRep_ofDual_eq, lowerRep_ofDual_eq, Finset.sum_map, Finset.sum_map,
    Finset.card_map, Finset.card_map]
  simp only [Equiv.toEmbedding_apply, OrderDual.ofDual_toDual, ← neg_div]
  have h1 : (∑ k ∈ lowerRepNeighbors G c x i, (-x k - c)) =
      -(∑ k ∈ lowerRepNeighbors G c x i, (x k + c)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ k ∈ upperRepNeighbors G c x i, (-x k + c)) =
      -(∑ k ∈ upperRepNeighbors G c x i, (x k - c)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; exact congr_arg₂ (· / ·) (by ring) (by ring)

private theorem card_commonLowerRep_ofDual (c : ℝ) (x : V → ℝ) (i j : V) :
    (commonLowerRep (SignedOpinionNetwork.completeRepulsive Vᵒᵈ) c
        (fun v ↦ -x (OrderDual.ofDual v)) (OrderDual.toDual i) (OrderDual.toDual j)).card =
      (commonUpperRep (SignedOpinionNetwork.completeRepulsive V) c x i j).card := by
  rw [commonLowerRep_def, lowerRep_ofDual_eq, lowerRep_ofDual_eq, ← Finset.map_inter,
    ← commonUpperRep_def, Finset.card_map]

private theorem card_uniqueLowerRep_ofDual (c : ℝ) (x : V → ℝ) (j i : V) :
    (uniqueLowerRep (SignedOpinionNetwork.completeRepulsive Vᵒᵈ) c
        (fun v ↦ -x (OrderDual.ofDual v)) (OrderDual.toDual j) (OrderDual.toDual i)).card =
      (uniqueUpperRep (SignedOpinionNetwork.completeRepulsive V) c x j i).card := by
  rw [uniqueLowerRep_def, lowerRep_ofDual_eq, commonLowerRep_def, lowerRep_ofDual_eq,
    lowerRep_ofDual_eq, ← Finset.map_inter, ← Finset.map_sdiff, Finset.inter_comm,
    ← commonUpperRep_def, ← uniqueUpperRep_def, Finset.card_map]

private theorem highest_pair_decomp {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i j : V}
    (hle : ∀ k, x k ≤ x i) (htie : ∀ k, x k = x i → k ≤ i)
    (hne : j ≠ i) (hclose : x i - x j < c) :
    lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i =
      insert j (commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j ∪
        crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j) ∧
    j ∉ commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j ∪
      crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j ∧
    Disjoint (commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j)
      (crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j) ∧
    upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x j =
      insert i (crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j) ∧
    i ∉ crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j ∧
    (∀ k ∈ uniqueLowerRep (SignedOpinionNetwork.completeRepulsive V) c x j i, x k + c ≤ x i) ∧
    (∀ k ∈ commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j ∪
      crossRep (SignedOpinionNetwork.completeRepulsive V) c x i j, x i < x k + c) := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hj_or : x j < x i ∨ (x j = x i ∧ j < i) := (lt_or_eq_of_le (hle j)).imp_right
    fun h ↦ ⟨h, lt_of_le_of_ne (htie j h) hne⟩
  have hdisj_LW : Disjoint (commonLowerRep G c x i j) (crossRep G c x i j) :=
    Finset.disjoint_left.mpr fun _ hL hW ↦ Finset.disjoint_left.mp
      (disjoint_upperRepNeighbors_lowerRepNeighbors G c x j)
      (mem_crossRep_iff.mp hW).2 (mem_commonLowerRep_iff.mp hL).2
  have hLi_eq :
      lowerRepNeighbors G c x i = insert j (commonLowerRep G c x i j ∪ crossRep G c x i j) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_union, mem_commonLowerRep_iff, mem_crossRep_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim
      (fun h ↦ h ▸ mem_lowerRepNeighbors_completeRepulsive_iff.mpr
        (hj_or.imp (fun h' ↦ ⟨h', hclose⟩) id))
      (·.elim (·.1) (·.1))⟩
    by_cases hkj : k = j; · exact Or.inl hkj
    refine Or.inr ?_; by_cases hkLj : k ∈ lowerRepNeighbors G c x j; · exact Or.inl ⟨hk, hkLj⟩
    refine Or.inr ⟨hk, mem_upperRepNeighbors_completeRepulsive_iff.mpr ?_⟩
    rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hk hkLj
    rcases lt_trichotomy (x k) (x j) with h1 | h2 | h3
    · exact (hkLj (Or.inl ⟨h1, by rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hle j]⟩)).elim
    · exact (lt_or_gt_of_ne hkj).elim
        (fun h ↦ (hkLj (Or.inr ⟨h2, h⟩)).elim) (fun h ↦ Or.inr ⟨h2, h⟩)
    · exact Or.inl ⟨h3, by rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hle k]⟩
  have hj_nmem : j ∉ commonLowerRep G c x i j ∪ crossRep G c x i j := by
    simp only [G, Finset.mem_union, mem_commonLowerRep_iff, mem_crossRep_iff,
      mem_lowerRepNeighbors_completeRepulsive_iff, mem_upperRepNeighbors_completeRepulsive_iff]
    rintro (⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩) <;> exact lt_irrefl _ (by assumption)
  have hUj_eq : upperRepNeighbors G c x j = insert i (crossRep G c x i j) := by
    ext k; simp only [Finset.mem_insert, mem_crossRep_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim
      (fun h ↦ h ▸ mem_upperRepNeighbors_completeRepulsive_iff.mpr
        (hj_or.imp (fun h' ↦ ⟨h', hclose⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩))
      (·.2)⟩
    by_cases hki : k = i; · exact Or.inl hki
    refine Or.inr ⟨mem_lowerRepNeighbors_completeRepulsive_iff.mpr ?_, hk⟩
    rw [mem_upperRepNeighbors_completeRepulsive_iff] at hk
    exact (lt_or_eq_of_le (hle k)).imp
      (fun h ↦ ⟨h, by rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩)
      (fun h ↦ ⟨h, lt_of_le_of_ne (htie k h) hki⟩)
  have hi_nmem : i ∉ crossRep G c x i j := by
    simp only [G, mem_crossRep_iff, mem_lowerRepNeighbors_completeRepulsive_iff]
    rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩ <;> exact lt_irrefl _ (by assumption)
  have hL'_bd : ∀ k ∈ uniqueLowerRep G c x j i, x k + c ≤ x i := by
    intro k hk; obtain ⟨hkLj, hkLi⟩ := mem_uniqueLowerRep_iff.mp hk
    rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hkLj hkLi; by_contra! hgt
    rcases lt_or_eq_of_le (hle k) with hki_lt | hki_eq
    · exact hkLi (Or.inl ⟨hki_lt, by linarith⟩)
    · obtain ⟨_, hkj⟩ | ⟨_, hkj⟩ := hkLj <;> [linarith [hle j];
        exact hkLi (Or.inr ⟨hki_eq, hkj.trans (lt_of_le_of_ne (htie j (by linarith)) hne)⟩)]
  have hLW_bd : ∀ k ∈ commonLowerRep G c x i j ∪ crossRep G c x i j, x i < x k + c :=
    fun k hk ↦ by linarith [(mem_lowerRep_bounds hc ((Finset.mem_union.mp hk).elim
      (fun h ↦ (mem_commonLowerRep_iff.mp h).1) (fun h ↦ (mem_crossRep_iff.mp h).1))).1]
  exact ⟨hLi_eq, hj_nmem, hdisj_LW, hUj_eq, hi_nmem, hL'_bd, hLW_bd⟩

end Helpers

/-! ### Extremal order preservation (`lemma:order`, `cor:order`, `cor:lowest`) -/

section ExtremalOrder

variable {V : Type*} [Fintype V]

/-- The set of opinion maximizers `M = {i : ∀ k, x k ≤ x i}` is always nonempty on nonempty `V`. -/
theorem argmaxSet_nonempty [Nonempty V] (x : V → ℝ) :
    (Finset.univ.filter (fun i ↦ ∀ k, x k ≤ x i)).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k ↦
    (Finset.le_sup' x (Finset.mem_univ k)).trans_eq hi⟩⟩

/-- The set of opinion minimizers `M = {i : ∀ k, x i ≤ x k}` is always nonempty on nonempty `V`. -/
theorem argminSet_nonempty [Nonempty V] (x : V → ℝ) :
    (Finset.univ.filter (fun i ↦ ∀ k, x i ≤ x k)).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k ↦
    hi.symm.le.trans (Finset.inf'_le x (Finset.mem_univ k))⟩⟩

variable [LinearOrder V]

private theorem completeRepulsive_step_strict_of_ge_and_tie {c : ℝ} (hc : 0 < c) {x : V → ℝ}
    {i : V} (hle : ∀ k, x k ≤ x i) (htie : ∀ k, x k = x i → k ≤ i) :
    ∀ j ≠ i,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hUi := upperRep_eq_empty_of_max c hle htie
  intro j hne
  by_cases hfar : c ≤ x i - x j
  · have hxi_le : x i ≤ repulsiveStep G c x i := by
      rw [repulsiveStep_completeRepulsive_eq hc x i, hUi, Finset.sum_empty, Finset.card_empty]
      simp only [CharP.cast_eq_zero, add_zero]; rw [le_div_iff₀ (by positivity)]
      linarith [sum_const_mul_le_sum (f := fun k ↦ x k + c) (s := lowerRepNeighbors G c x i)
        (b := x i) fun k hk ↦ by linarith [(mem_lowerRep_bounds hc hk).1]]
    have hxj_lt : repulsiveStep G c x j < x i := by
      rw [repulsiveStep_completeRepulsive_eq hc x j, div_lt_iff₀ (by positivity)]
      have hU := sum_le_card_mul (f := fun k ↦ x k - c) (s := upperRepNeighbors G c x j) (b := x i)
        fun k hk ↦ by linarith [(mem_upperRep_bounds hc hk).2]
      have hL := sum_le_card_mul (f := fun k ↦ x k + c) (s := lowerRepNeighbors G c x j) (b := x i)
        fun k hk ↦ by linarith [(mem_lowerRep_bounds hc hk).2]
      linarith
    exact hxj_lt.trans_le hxi_le
  · obtain ⟨hLi_eq, hj_nmem, hdisj_LW, hUj_eq, hi_nmem, hL'_bd, hLW_bd⟩ :=
      highest_pair_decomp hc hle htie hne (lt_of_not_ge hfar)
    let Lij := commonLowerRep G c x i j; let Wij := crossRep G c x i j
    let L'ji := uniqueLowerRep G c x j i; let Di : ℝ := 2 + (Lij.card : ℝ) + (Wij.card : ℝ)
    let Ni : ℝ := x i + (x j + c) + ∑ k ∈ Lij, (x k + c) + ∑ k ∈ Wij, (x k + c)
    have hDi_pos : 0 < Di := by positivity
    have hxi_eq : repulsiveStep G c x i = Ni / Di := by
      rw [repulsiveStep_completeRepulsive_eq hc x i, hUi, hLi_eq,
        Finset.card_insert_of_notMem hj_nmem, Finset.card_union_of_disjoint hdisj_LW,
        Finset.sum_insert hj_nmem, Finset.sum_union hdisj_LW, Finset.sum_empty, Finset.card_empty]
      simp only [CharP.cast_eq_zero, add_zero, Nat.cast_add, Nat.cast_one]
      exact congr_arg₂ (· / ·) (by simp only [Ni]; ring) (by simp only [Di]; ring)
    have hxj_eq : repulsiveStep G c x j =
        ((x i - c) + x j + ∑ k ∈ Lij, (x k + c) + ∑ k ∈ Wij, (x k - c) +
          ∑ k ∈ L'ji, (x k + c)) / (Di + (L'ji.card : ℝ)) := by
      rw [repulsiveStep_completeRepulsive_eq hc x j, hUj_eq, lowerRep_eq_union G c x i j,
        Finset.card_insert_of_notMem hi_nmem,
        Finset.card_union_of_disjoint (disjoint_commonLower_uniqueLower G c x i j),
        Finset.sum_insert hi_nmem, Finset.sum_union (disjoint_commonLower_uniqueLower G c x i j)]
      simp only [Nat.cast_add, Nat.cast_one]
      exact congr_arg₂ (· / ·) (by ring) (by simp only [Di]; ring)
    have hNi_gt : Di * x i < Ni := by
      have := sum_const_mul_le_sum (f := fun k ↦ x k + c) fun k hk ↦ (hLW_bd k hk).le
      rw [Finset.card_union_of_disjoint hdisj_LW, Finset.sum_union hdisj_LW, Nat.cast_add] at this
      have := lt_of_not_ge hfar; dsimp only [Di, Ni]; linarith
    have hmid_le : (Ni + ∑ k ∈ L'ji, (x k + c)) / (Di + (L'ji.card : ℝ)) ≤ Ni / Di := by
      rw [div_le_div_iff₀ (by positivity) hDi_pos]
      have := sum_le_card_mul hL'_bd; nlinarith
    exact ((hxj_eq.symm ▸ div_lt_div_of_pos_right (show _ < Ni + ∑ k ∈ L'ji, (x k + c) by
      dsimp only [Ni]
      linarith [Finset.sum_le_sum (s := Wij) (fun k _ ↦ show x k - c ≤ x k + c by linarith)])
      (by positivity) : repulsiveStep G c x j < _).trans_le hmid_le).trans_eq hxi_eq.symm

private theorem completeRepulsive_step_strict_of_le_and_tie {c : ℝ} (hc : 0 < c) {x : V → ℝ}
    {i : V} (hle : ∀ k, x i ≤ x k) (htie : ∀ k, x k = x i → i ≤ k) :
    ∀ j ≠ i,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j := by
  intro j hne
  have h := completeRepulsive_step_strict_of_ge_and_tie (V := Vᵒᵈ) hc
    (x := fun v ↦ -x (OrderDual.ofDual v)) (i := OrderDual.toDual i)
    (fun k ↦ neg_le_neg (hle (OrderDual.ofDual k)))
    (fun k hk ↦ htie (OrderDual.ofDual k) (by simp only [OrderDual.ofDual_toDual] at hk; linarith))
    (OrderDual.toDual j) (fun h' ↦ hne (congrArg OrderDual.ofDual h'))
  rw [repulsiveStep_completeRepulsive_ofDual hc x j,
    repulsiveStep_completeRepulsive_ofDual hc x i] at h; linarith

/-- **Repaired `lemma:order` (`ex_article.tex:259–309`)**: on `completeRepulsive V` with `0 < c`,
a strictly highest opinion `i` (`∀ k ≠ i, x k < x i`) stays strictly highest after one step. -/
theorem completeRepulsive_step_highest_strict {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i : V}
    (hmax : ∀ k ≠ i, x k < x i) :
    ∀ j ≠ i,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i :=
  completeRepulsive_step_strict_of_ge_and_tie hc
    (fun k ↦ if h : k = i then h ▸ le_rfl else (hmax k h).le)
    (fun k h ↦ by by_contra hlt; exact (hmax k (ne_of_gt (lt_of_not_ge hlt))).ne h)

/-- **Repaired `cor:order` (`ex_article.tex:311–317`)**: on `completeRepulsive V` with `0 < c`,
the highest-indexed maximizer `i* = M.max'` becomes strictly higher than every other node after
one update step. -/
theorem completeRepulsive_step_argmax_strict [Nonempty V] {c : ℝ} (hc : 0 < c) (x : V → ℝ)
    (hM : (Finset.univ.filter (fun i ↦ ∀ k, x k ≤ x i)).Nonempty := argmaxSet_nonempty x) :
    ∀ j ≠ (Finset.univ.filter (fun i ↦ ∀ k, x k ≤ x i)).max' hM,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x
          ((Finset.univ.filter (fun i ↦ ∀ k, x k ≤ x i)).max' hM) := by
  let M := Finset.univ.filter (fun i ↦ ∀ k, x k ≤ x i)
  have hle : ∀ k, x k ≤ x (M.max' hM) := (Finset.mem_filter.mp (Finset.max'_mem M hM)).2
  exact completeRepulsive_step_strict_of_ge_and_tie hc hle fun k hk ↦
    Finset.le_max' M k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ (hle m).trans_eq hk.symm⟩)

/-- Strictly lowest opinion preservation on `completeRepulsive V`: if `∀ k ≠ i, x i < x k`, then
`i` remains strictly lowest after one step. -/
theorem completeRepulsive_step_lowest_strict {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i : V}
    (hmin : ∀ k ≠ i, x i < x k) :
    ∀ j ≠ i,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j :=
  completeRepulsive_step_strict_of_le_and_tie hc
    (fun k ↦ if h : k = i then h ▸ le_rfl else (hmin k h).le)
    (fun k h ↦ by by_contra hlt; exact (hmin k (ne_of_lt (lt_of_not_ge hlt))).ne h.symm)

/-- **Corollary `cor:lowest` (`ex_article.tex:319–325`)**: on `completeRepulsive V` with `0 < c`,
the lowest-indexed minimizer `i* = M.min'` becomes strictly lower than every other node after one
update step. -/
theorem completeRepulsive_step_argmin_strict [Nonempty V] {c : ℝ} (hc : 0 < c) (x : V → ℝ)
    (hM : (Finset.univ.filter (fun i ↦ ∀ k, x i ≤ x k)).Nonempty := argminSet_nonempty x) :
    ∀ j ≠ (Finset.univ.filter (fun i ↦ ∀ k, x i ≤ x k)).min' hM,
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x
          ((Finset.univ.filter (fun i ↦ ∀ k, x i ≤ x k)).min' hM) <
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j := by
  let M := Finset.univ.filter (fun i ↦ ∀ k, x i ≤ x k)
  have hle : ∀ k, x (M.min' hM) ≤ x k := (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
  exact completeRepulsive_step_strict_of_le_and_tie hc hle fun k hk ↦
    Finset.min'_le M k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ hk.le.trans (hle m)⟩)

end ExtremalOrder

/-! ### Second-extremal separation bounds (`lemma:max`, `cor:min`) -/

section SecondExtremal

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- **Repaired `lemma:max` (`ex_article.tex:327–358`)**: if `i` is strictly highest, `j ≠ i`
is within confidence `c` of `i`, and `j` is the highest-indexed highest opinion among active
neighbors of `i`, then `x' i - x' j` is bounded between `2c / (2 + |L_ij| + |L'_ji|)` and
`(|L'_ji| + 2)c / (2 + |L_ij| + |L'_ji|)`. -/
theorem completeRepulsive_step_second_highest_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i j : V}
    (hmax : ∀ k ≠ i, x k < x i) (hne : j ≠ i) (hclose : x i - x j < c)
    (hsec : ∀ k ≠ i, x i - x k < c → x k ≤ x j) (htie : ∀ k, x k = x j → k ≤ j) :
    let G := SignedOpinionNetwork.completeRepulsive V
    (2 * c) / (2 + ((commonLowerRep G c x i j).card : ℝ) +
        ((uniqueLowerRep G c x j i).card : ℝ)) ≤
      repulsiveStep G c x i - repulsiveStep G c x j ∧
    repulsiveStep G c x i - repulsiveStep G c x j ≤
      (((uniqueLowerRep G c x j i).card : ℝ) + 2) * c /
        (2 + ((commonLowerRep G c x i j).card : ℝ) +
          ((uniqueLowerRep G c x j i).card : ℝ)) := by
  intro G
  have hle : ∀ k, x k ≤ x i := fun k ↦ if h : k = i then h ▸ le_rfl else (hmax k h).le
  have htie_i : ∀ k, x k = x i → k ≤ i := fun k h ↦ by
    by_contra hlt; exact (hmax k (ne_of_gt (lt_of_not_ge hlt))).ne h
  have hUi := upperRep_eq_empty_of_max c hle htie_i
  obtain ⟨hLi_eq, hj_nmem, _, hUj_eq, _, hL'_bd, hLW_bd⟩ :=
    highest_pair_decomp hc hle htie_i hne hclose
  have hW_empty : crossRep G c x i j = ∅ := by
    ext k; simp only [G, mem_crossRep_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hkLi, hkUj⟩
    have := mem_lowerRep_bounds hc hkLi
    have := hsec k (ne_of_mem_lowerRep hkLi) (by linarith)
    rw [mem_upperRepNeighbors_completeRepulsive_iff] at hkUj
    exact hkUj.elim (fun _ ↦ by linarith) fun ⟨heq, hjk⟩ ↦ absurd (htie k heq) (not_le.mpr hjk)
  let Lij := commonLowerRep G c x i j; let L'ji := uniqueLowerRep G c x j i
  let D : ℝ := 2 + (Lij.card : ℝ); let m : ℝ := (L'ji.card : ℝ)
  let A : ℝ := x i + (x j + c) + ∑ k ∈ Lij, (x k + c); let S : ℝ := ∑ k ∈ L'ji, (x k + c)
  have hD_pos : 0 < D := by positivity
  have hxi_eq : repulsiveStep G c x i = A / D := by
    rw [repulsiveStep_completeRepulsive_eq hc x i, hUi, hLi_eq, hW_empty, Finset.union_empty,
      Finset.card_insert_of_notMem (fun hj ↦ hj_nmem (Finset.mem_union_left _ hj)),
      Finset.sum_insert (fun hj ↦ hj_nmem (Finset.mem_union_left _ hj)),
      Finset.sum_empty, Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero, Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by simp only [A]; ring) (by simp only [D]; ring)
  have hxj_eq : repulsiveStep G c x j = (A - 2 * c + S) / (D + m) := by
    rw [repulsiveStep_completeRepulsive_eq hc x j, hUj_eq, lowerRep_eq_union G c x i j, hW_empty,
      Finset.card_insert_of_notMem (Finset.notMem_empty i),
      Finset.card_union_of_disjoint (disjoint_commonLower_uniqueLower G c x i j),
      Finset.sum_insert (Finset.notMem_empty i),
      Finset.sum_union (disjoint_commonLower_uniqueLower G c x i j),
      Finset.sum_empty, Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero, Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by simp only [A, S]; ring) (by simp only [D, m]; ring)
  have hdiff : repulsiveStep G c x i - repulsiveStep G c x j =
      (m * A + 2 * c * D - D * S) / (D * (D + m)) := by
    rw [hxi_eq, hxj_eq, div_sub_div _ _ hD_pos.ne' (by positivity)]; congr 1; ring
  have hA_ge : D * x i ≤ A := by
    dsimp only [D, A]; linarith [sum_const_mul_le_sum (f := fun k ↦ x k + c)
      fun k hk ↦ (hLW_bd k (Finset.mem_union_left _ hk)).le]
  have hA_le : A ≤ D * (x j + c) := by
    dsimp only [D, A]; linarith [sum_le_card_mul (f := fun k ↦ x k + c) (s := Lij) (b := x j + c)
      fun k hk ↦ by
        have hkLi := (mem_commonLowerRep_iff.mp hk).1; have := mem_lowerRep_bounds hc hkLi
        linarith [hsec k (ne_of_mem_lowerRep hkLi) (by linarith)]]
  have hS_ge : m * (x j + c) ≤ S + m * c := by
    linarith [sum_const_mul_le_sum (f := fun k ↦ x k + c) (s := L'ji) (b := x j)
      fun k hk ↦ by linarith [(mem_lowerRep_bounds hc (mem_uniqueLowerRep_iff.mp hk).1).1]]
  refine ⟨?_, ?_⟩ <;> rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left (sum_le_card_mul hL'_bd : S ≤ m * x i) hD_pos.le,
      mul_le_mul_of_nonneg_left hA_ge (Nat.cast_nonneg L'ji.card)]
  · nlinarith [mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg L'ji.card),
      mul_le_mul_of_nonneg_left hS_ge hD_pos.le]

/-- Equality case of `completeRepulsive_step_second_highest_bounds` when `L'_{ji} = ∅`. -/
theorem completeRepulsive_step_second_highest_eq_of_uniqueLower_empty {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hmax : ∀ k ≠ i, x k < x i) (hne : j ≠ i) (hclose : x i - x j < c)
    (hsec : ∀ k ≠ i, x i - x k < c → x k ≤ x j) (htie : ∀ k, x k = x j → k ≤ j)
    (hL' : uniqueLowerRep (SignedOpinionNetwork.completeRepulsive V) c x j i = ∅) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j =
      (2 * c) / (2 +
        ((commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j).card : ℝ)) := by
  have hbd := completeRepulsive_step_second_highest_bounds hc hmax hne hclose hsec htie
  simp only [hL', Finset.card_empty, CharP.cast_eq_zero, add_zero, zero_add] at hbd
  exact le_antisymm hbd.2 hbd.1

/-- Equality case of `completeRepulsive_step_second_highest_bounds` when `L_{ij} = L'_{ji} = ∅`. -/
theorem completeRepulsive_step_second_highest_eq_c_of_empty {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hmax : ∀ k ≠ i, x k < x i) (hne : j ≠ i) (hclose : x i - x j < c)
    (hsec : ∀ k ≠ i, x i - x k < c → x k ≤ x j) (htie : ∀ k, x k = x j → k ≤ j)
    (hL : commonLowerRep (SignedOpinionNetwork.completeRepulsive V) c x i j = ∅)
    (hL' : uniqueLowerRep (SignedOpinionNetwork.completeRepulsive V) c x j i = ∅) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j = c := by
  rw [completeRepulsive_step_second_highest_eq_of_uniqueLower_empty
    hc hmax hne hclose hsec htie hL', hL]; simp

/-- **Repaired `cor:min` (`ex_article.tex:360–366`)**: dual bounds for `x' j - x' i` when `i` is
strictly lowest and `j` is the lowest-indexed lowest active neighbor of `i`. -/
theorem completeRepulsive_step_second_lowest_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i j : V}
    (hmin : ∀ k ≠ i, x i < x k) (hne : j ≠ i) (hclose : x j - x i < c)
    (hsec : ∀ k ≠ i, x k - x i < c → x j ≤ x k) (htie : ∀ k, x k = x j → j ≤ k) :
    let G := SignedOpinionNetwork.completeRepulsive V
    (2 * c) / (2 + ((commonUpperRep G c x i j).card : ℝ) +
        ((uniqueUpperRep G c x j i).card : ℝ)) ≤
      repulsiveStep G c x j - repulsiveStep G c x i ∧
    repulsiveStep G c x j - repulsiveStep G c x i ≤
      (((uniqueUpperRep G c x j i).card : ℝ) + 2) * c /
        (2 + ((commonUpperRep G c x i j).card : ℝ) +
          ((uniqueUpperRep G c x j i).card : ℝ)) := by
  have hbd := completeRepulsive_step_second_highest_bounds (V := Vᵒᵈ) hc
    (x := fun v ↦ -x (OrderDual.ofDual v)) (i := OrderDual.toDual i) (j := OrderDual.toDual j)
    (fun k hk ↦ neg_lt_neg (hmin (OrderDual.ofDual k) (fun h' ↦ hk (congrArg OrderDual.toDual h'))))
    (fun h' ↦ hne (congrArg OrderDual.ofDual h')) (by simp only [OrderDual.ofDual_toDual]; linarith)
    (fun k hk hlt ↦ neg_le_neg (hsec (OrderDual.ofDual k)
      (fun h' ↦ hk (congrArg OrderDual.toDual h'))
      (by simp only [OrderDual.ofDual_toDual] at hlt; linarith)))
    (fun k hk ↦ htie (OrderDual.ofDual k) (by simp only [OrderDual.ofDual_toDual] at hk; linarith))
  simpa only [repulsiveStep_completeRepulsive_ofDual hc, card_commonLowerRep_ofDual,
    card_uniqueLowerRep_ofDual, sub_neg_eq_add, neg_add_eq_sub] using hbd

/-- Equality case of `completeRepulsive_step_second_lowest_bounds` when `U'_{ji} = ∅`. -/
theorem completeRepulsive_step_second_lowest_eq_of_uniqueUpper_empty {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hmin : ∀ k ≠ i, x i < x k) (hne : j ≠ i) (hclose : x j - x i < c)
    (hsec : ∀ k ≠ i, x k - x i < c → x j ≤ x k) (htie : ∀ k, x k = x j → j ≤ k)
    (hU' : uniqueUpperRep (SignedOpinionNetwork.completeRepulsive V) c x j i = ∅) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i =
      (2 * c) / (2 +
        ((commonUpperRep (SignedOpinionNetwork.completeRepulsive V) c x i j).card : ℝ)) := by
  have hbd := completeRepulsive_step_second_lowest_bounds hc hmin hne hclose hsec htie
  simp only [hU', Finset.card_empty, CharP.cast_eq_zero, add_zero, zero_add] at hbd
  exact le_antisymm hbd.2 hbd.1

/-- Equality case of `completeRepulsive_step_second_lowest_bounds` when `U_{ij} = U'_{ji} = ∅`. -/
theorem completeRepulsive_step_second_lowest_eq_c_of_empty {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hmin : ∀ k ≠ i, x i < x k) (hne : j ≠ i) (hclose : x j - x i < c)
    (hsec : ∀ k ≠ i, x k - x i < c → x j ≤ x k) (htie : ∀ k, x k = x j → j ≤ k)
    (hU : commonUpperRep (SignedOpinionNetwork.completeRepulsive V) c x i j = ∅)
    (hU' : uniqueUpperRep (SignedOpinionNetwork.completeRepulsive V) c x j i = ∅) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i = c := by
  rw [completeRepulsive_step_second_lowest_eq_of_uniqueUpper_empty
    hc hmin hne hclose hsec htie hU', hU]; simp

end SecondExtremal

/-! ### Consecutive gap bound (`lemma:gapwidth`) -/

section GapWidth

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- **Repaired `lemma:gapwidth` (`ex_article.tex:372–425`)**: on `completeRepulsive V` with
`0 < c`, if `x j < x i` with `x i - x j < c`, no node lies strictly between `x j` and `x i`, and
`i` (resp. `j`) breaks ties minimally (resp. maximally), then `|x' i - x' j| ≤ c`. -/
theorem completeRepulsive_step_gap_le {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i j : V}
    (hlt : x j < x i) (hclose : x i - x j < c)
    (hnobet : ¬∃ k : V, x j < x k ∧ x k < x i)
    (htie_i : ∀ k : V, x k = x i → i ≤ k) (htie_j : ∀ k : V, x k = x j → k ≤ j) :
    |repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i -
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x j| ≤ c := by
  let G := SignedOpinionNetwork.completeRepulsive V
  let Uij := commonUpperRep G c x i j; let U'ij := uniqueUpperRep G c x i j
  let Lij := commonLowerRep G c x i j; let L'ji := uniqueLowerRep G c x j i
  have hUi_eq : upperRepNeighbors G c x i = Uij ∪ U'ij := by
    ext k; simp only [Finset.mem_union, Uij, U'ij, mem_commonUpperRep_iff, mem_uniqueUpperRep_iff]
    tauto
  have hdisj_UU' : Disjoint Uij U'ij := Finset.disjoint_left.mpr fun _ hkU hkU' ↦
    (mem_uniqueUpperRep_iff.mp hkU').2 (mem_commonUpperRep_iff.mp hkU).2
  have hLi_eq : lowerRepNeighbors G c x i = insert j Lij := by
    ext k; simp only [Finset.mem_insert, Lij, mem_commonLowerRep_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim (fun h ↦ h ▸
      mem_lowerRepNeighbors_completeRepulsive_iff.mpr (Or.inl ⟨hlt, hclose⟩)) (·.1)⟩
    by_cases hkj : k = j; · exact Or.inl hkj
    refine Or.inr ⟨hk, mem_lowerRepNeighbors_completeRepulsive_iff.mpr ?_⟩
    rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hk
    have hki : x k < x i := hk.elim (·.1) fun h ↦ absurd (htie_i k h.1) (not_le.mpr h.2)
    have hkj_le : x k ≤ x j := by by_contra! hgt; exact hnobet ⟨k, hgt, hki⟩
    exact (lt_or_eq_of_le hkj_le).imp
      (fun h ↦ ⟨h, by rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩)
      (fun h ↦ ⟨h, lt_of_le_of_ne (htie_j k h) hkj⟩)
  have hj_nmem : j ∉ Lij := by
    simp only [G, Lij, mem_commonLowerRep_iff, mem_lowerRepNeighbors_completeRepulsive_iff]
    rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ <;> exact lt_irrefl _ (by assumption)
  have hUj_eq : upperRepNeighbors G c x j = insert i Uij := by
    ext k; simp only [Finset.mem_insert, Uij, mem_commonUpperRep_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim (fun h ↦ h ▸
      mem_upperRepNeighbors_completeRepulsive_iff.mpr (Or.inl ⟨hlt, hclose⟩)) (·.2)⟩
    by_cases hki : k = i; · exact Or.inl hki
    refine Or.inr ⟨mem_upperRepNeighbors_completeRepulsive_iff.mpr ?_, hk⟩
    rw [mem_upperRepNeighbors_completeRepulsive_iff] at hk
    have hjk : x j < x k := hk.elim (·.1) fun h ↦ absurd (htie_j k h.1) (not_le.mpr h.2)
    have hik_le : x i ≤ x k := by by_contra! hgt; exact hnobet ⟨k, hjk, hgt⟩
    exact (lt_or_eq_of_le hik_le).imp
      (fun h ↦ ⟨h, by rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩)
      (fun h ↦ ⟨h.symm, lt_of_le_of_ne (htie_i k h.symm) (Ne.symm hki)⟩)
  have hi_nmem : i ∉ Uij := by
    simp only [G, Uij, mem_commonUpperRep_iff, mem_upperRepNeighbors_completeRepulsive_iff]
    rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩ <;> exact lt_irrefl _ (by assumption)
  let u : ℝ := (Uij.card : ℝ); let u' : ℝ := (U'ij.card : ℝ)
  let l : ℝ := (Lij.card : ℝ); let l' : ℝ := (L'ji.card : ℝ)
  let Di : ℝ := 2 + u' + u + l; let Dj : ℝ := 2 + u + l + l'
  let C : ℝ := x i + x j + ∑ k ∈ Uij, (x k - c) + ∑ k ∈ Lij, (x k + c)
  let SU' : ℝ := ∑ k ∈ U'ij, (x k - c); let SL' : ℝ := ∑ k ∈ L'ji, (x k + c)
  have hDi_pos : 0 < Di := by positivity
  have hDj_pos : 0 < Dj := by positivity
  have hxi_eq : repulsiveStep G c x i = (C + c + SU') / Di := by
    rw [repulsiveStep_completeRepulsive_eq hc x i, hUi_eq, hLi_eq,
      Finset.card_union_of_disjoint hdisj_UU', Finset.card_insert_of_notMem hj_nmem,
      Finset.sum_union hdisj_UU', Finset.sum_insert hj_nmem]
    simp only [Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by simp only [C, SU']; ring) (by simp only [Di, u, u', l]; ring)
  have hxj_eq : repulsiveStep G c x j = (C - c + SL') / Dj := by
    rw [repulsiveStep_completeRepulsive_eq hc x j, hUj_eq, lowerRep_eq_union G c x i j,
      Finset.card_insert_of_notMem hi_nmem,
      Finset.card_union_of_disjoint (disjoint_commonLower_uniqueLower G c x i j),
      Finset.sum_insert hi_nmem, Finset.sum_union (disjoint_commonLower_uniqueLower G c x i j)]
    simp only [Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by simp only [C, SL']; ring) (by simp only [Dj, u, l, l']; ring)
  have hUij_le : (∑ k ∈ Uij, (x k - c)) ≤ u * (x j + c) := sum_le_card_mul fun k hk ↦ by
    linarith [(mem_upperRep_bounds hc (mem_commonUpperRep_iff.mp hk).2).2]
  have hLij_le : (∑ k ∈ Lij, (x k + c)) ≤ l * (x j + c) := sum_le_card_mul fun k hk ↦ by
    linarith [(mem_lowerRep_bounds hc (mem_commonLowerRep_iff.mp hk).2).2]
  have hUij_ge : u * (x i - c) ≤ ∑ k ∈ Uij, (x k - c) := sum_const_mul_le_sum fun k hk ↦ by
    linarith [(mem_upperRep_bounds hc (mem_commonUpperRep_iff.mp hk).1).1]
  have hLij_ge : l * (x i - c) ≤ ∑ k ∈ Lij, (x k + c) := sum_const_mul_le_sum fun k hk ↦ by
    linarith [(mem_lowerRep_bounds hc (mem_commonLowerRep_iff.mp hk).1).1]
  have hSU'_le : SU' ≤ u' * x i := sum_le_card_mul fun k hk ↦ by
    linarith [(mem_upperRep_bounds hc (mem_uniqueUpperRep_iff.mp hk).1).2]
  have hSU'_ge : u' * x j ≤ SU' := sum_const_mul_le_sum fun k hk ↦ by
    obtain ⟨h1, h2⟩ := mem_uniqueUpperRep_iff.mp hk; have := (mem_upperRep_bounds hc h1).1
    by_contra! h'; exact h2 (mem_upperRepNeighbors_completeRepulsive_iff.mpr
      (Or.inl ⟨by linarith, by linarith⟩))
  have hSL'_le : SL' ≤ l' * x i := sum_le_card_mul fun k hk ↦ by
    obtain ⟨h1, h2⟩ := mem_uniqueLowerRep_iff.mp hk; have := (mem_lowerRep_bounds hc h1).2
    by_contra! h'; exact h2 (mem_lowerRepNeighbors_completeRepulsive_iff.mpr
      (Or.inl ⟨by linarith, by linarith⟩))
  have hSL'_ge : l' * x j ≤ SL' := sum_const_mul_le_sum fun k hk ↦ by
    linarith [(mem_lowerRep_bounds hc (mem_uniqueLowerRep_iff.mp hk).1).1]
  have htop : ∀ {r : ℝ}, 0 ≤ r → r * x i ≤ r * (x j + c) :=
    fun hr ↦ mul_le_mul_of_nonneg_left (by linarith) hr
  have hbot : ∀ {r : ℝ}, 0 ≤ r → r * (x i - c) ≤ r * x j :=
    fun hr ↦ mul_le_mul_of_nonneg_left (by linarith) hr
  have hCi_le : C + c + SU' ≤ Di * (x j + c) := by
    have := htop (Nat.cast_nonneg U'ij.card); dsimp only [C, Di, u']; linarith
  have hCi_ge : Di * (x i - c) ≤ C + c + SU' := by
    have := hbot (Nat.cast_nonneg U'ij.card); dsimp only [C, Di, u']; linarith
  have hCj_le : C - c + SL' ≤ Dj * (x j + c) := by
    have := htop (Nat.cast_nonneg L'ji.card); dsimp only [C, Dj, l']; linarith
  have hCj_ge : Dj * (x i - c) ≤ C - c + SL' := by
    have := hbot (Nat.cast_nonneg L'ji.card); dsimp only [C, Dj, l']; linarith
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> rw [hxi_eq, hxj_eq]
  · refine gap_half_le hDi_pos hDj_pos (ma := l') (mb := u') (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by dsimp only [Di, Dj]; ring) hCi_le hCj_ge (by
        nlinarith [show (0 : ℝ) ≤ u + l by positivity, show Di = 2 + u' + u + l from rfl])
  · refine gap_half_le hDj_pos hDi_pos (ma := u') (mb := l') (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by dsimp only [Di, Dj]; ring) hCj_le hCi_ge (by
        nlinarith [show (0 : ℝ) ≤ 2 + u + l by positivity, show Dj = 2 + u + l + l' from rfl])

end GapWidth

end Papers.arxiv_2301_02210
