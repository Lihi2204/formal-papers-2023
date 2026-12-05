module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09006.HardnessPoset
public import Papers.arxiv_2306_09006.Tractable

/-!
# Non-Degenerate Joint Witnesses for EVPP Classes

Provides concrete, non-degenerate ground witnesses (≥ 3 tuples, ≥ 2 attributes, separating
predicates) confirming joint non-vacuity of the main `EVPP` predicate-property classes formalized
for `arXiv:2306.09006`:

* `EVPP_symTra` with a non-reflexive SQL-null style equality predicate (`main.tex:603-609`),
* `EVPP_totalOrder` and `EVPP_lhsTraRhsTotal` with a non-symmetric total order,
* `EVPP_symRef` via `cliqueToEVPP` on `K_3` (with non-transitive `symRefEdgePred`),
* `EVPP_traRefAsym` / `EVPP_orderedFD` via `indepSetToPosetEVPP` on `P_3` (with non-symmetric
  `posetPairPred 3`),
* `EVP_equality` with classical equality predicates.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Complexity

/-- Equality predicate on `{0, 1, 2}` for concrete witnesses. -/
def witnessEqPred3 : FinPredicate where
  dom := [0, 1, 2]
  pairs := [(0, 0), (1, 1), (2, 2)]

/-- SQL-style symmetric, transitive, non-reflexive predicate on `{0, 1, 2}` where `0` plays the
role of `null` (`main.tex:603-609`): `ϕ(x, y)` iff `x = y ∧ x ≠ 0`. -/
def sqlNullEqPred : FinPredicate where
  dom := [0, 1, 2]
  pairs := [(1, 1), (2, 2)]

/-- Standard total order `≤` on `{0, 1, 2}` (non-symmetric). -/
def lePredOn3 : FinPredicate where
  dom := [0, 1, 2]
  pairs := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- Concrete 3-tuple, 2-attribute instance with symmetric transitive (non-reflexive) predicates:
witnesses non-vacuity of `EVPP_symTra` (Theorem 1). -/
def witnessSymTraInst : EVPPInstance where
  preds := [witnessEqPred3, sqlNullEqPred]
  tuples := [[0, 0], [0, 1], [1, 2]]
  lhs := [0]
  rhs := 1
  threshold := 1 / 3

/-- Concrete 3-tuple, 2-attribute instance with total-order predicates: witnesses non-vacuity of
`EVPP_totalOrder` and `EVPP_lhsTraRhsTotal` (Proposition 1 & Corollary 2). -/
def witnessTotalOrderInst : EVPPInstance where
  preds := [lePredOn3, lePredOn3]
  tuples := [[0, 2], [1, 1], [2, 2]]
  lhs := [0]
  rhs := 1
  threshold := 1 / 3

/-- Concrete 3-tuple, 2-attribute classical equality instance: witnesses non-vacuity of
`EVP_equality` (Section 3). -/
def witnessEqualityInst : EVPPInstance where
  preds := [witnessEqPred3, witnessEqPred3]
  tuples := [[0, 0], [0, 1], [1, 2]]
  lhs := [0]
  rhs := 1
  threshold := 1 / 3

private theorem witnessEqPred3_isEquality : witnessEqPred3.IsEquality := by
  rw [FinPredicate.isEquality_iff]
  intro a ha b hb
  rw [FinPredicate.rel_iff]
  simp only [witnessEqPred3, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem witnessEqPred3_isSymm : witnessEqPred3.IsSymm := by
  rw [FinPredicate.isSymm_iff]
  intro a ha b hb hab
  rw [FinPredicate.isEquality_iff.mp witnessEqPred3_isEquality a ha b hb] at hab
  rw [FinPredicate.isEquality_iff.mp witnessEqPred3_isEquality b hb a ha]
  exact hab.symm

private theorem witnessEqPred3_isTrans : witnessEqPred3.IsTrans := by
  rw [FinPredicate.isTrans_iff]
  intro a ha b hb c hc hab hbc
  rw [FinPredicate.isEquality_iff.mp witnessEqPred3_isEquality a ha b hb] at hab
  rw [FinPredicate.isEquality_iff.mp witnessEqPred3_isEquality b hb c hc] at hbc
  rw [FinPredicate.isEquality_iff.mp witnessEqPred3_isEquality a ha c hc]
  exact hab.trans hbc

private theorem lePredOn3_isTotalOrder : lePredOn3.IsTotalOrder := by
  rw [FinPredicate.isTotalOrder_iff, FinPredicate.isPartialOrder_iff, FinPredicate.isRefl_iff,
    FinPredicate.isTrans_iff, FinPredicate.isAntisymm_iff, FinPredicate.isTotal_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    rw [FinPredicate.rel_iff]
    simp only [lePredOn3, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> decide
  · intro a ha b hb c hc hab hbc
    rw [FinPredicate.rel_iff] at hab hbc ⊢
    simp only [lePredOn3, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hab hbc ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> simp_all
  · intro a ha b hb hab hba
    rw [FinPredicate.rel_iff] at hab hba
    simp only [lePredOn3, List.mem_cons, List.not_mem_nil, or_false] at ha hb hab hba
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · intro a ha b hb
    rw [FinPredicate.rel_iff, FinPredicate.rel_iff]
    simp only [lePredOn3, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem witness_wellFormed_of_dom012 (p0 p1 : FinPredicate)
    (hp0 : p0.dom = [0, 1, 2]) (hp1 : p1.dom = [0, 1, 2])
    (tuples : List (List ℕ)) (hne : tuples ≠ [])
    (hlen : ∀ t ∈ tuples, t.length = 2)
    (hdom : ∀ t ∈ tuples, t.getD 0 0 ∈ ([0, 1, 2] : List ℕ) ∧ t.getD 1 0 ∈ ([0, 1, 2] : List ℕ))
    (k : ℚ) :
    ({ preds := [p0, p1], tuples := tuples, lhs := [0], rhs := 1, threshold := k } :
      EVPPInstance).WellFormed := by
  refine ⟨by simp, ?_, hne, ?_, ?_⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
  · intro t ht; exact hlen t ht
  · intro t ht j hj
    simp only [List.length_cons, List.length_nil] at hj
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simpa only [List.getElem_cons_zero, hp0] using (hdom t ht).1
    · simpa only [List.getElem_cons_succ, List.getElem_cons_zero, hp1] using (hdom t ht).2

private theorem witness_mem_EVPP_of_pair {inst : EVPPInstance} (hwf : inst.WellFormed)
    (hcard3 : (inst.toRelation hwf).card = 3) (hthr : inst.threshold = 1 / 3)
    {t₁ t₂ : List ℕ} (ht₁ : t₁ ∈ inst.tuples) (ht₂ : t₂ ∈ inst.tuples) (hne : t₁ ≠ t₂)
    (h11 : inst.pairSatisfiesBool t₁ t₁ = true) (h12 : inst.pairSatisfiesBool t₁ t₂ = true)
    (h21 : inst.pairSatisfiesBool t₂ t₁ = true) (h22 : inst.pairSatisfiesBool t₂ t₂ = true) :
    inst ∈ EVPP := by
  classical
  rw [mem_EVPP_iff]
  refine ⟨hwf, ?_⟩
  have hthr' : inst.threshold =
      (1 : ℚ) - ((2 : ℕ) : ℚ) / ((inst.toRelation hwf).card : ℚ) := by
    rw [hcard3, hthr]; norm_num
  rw [hthr', g3ErrorWithPreds_le_sub_div_iff (inst.toRelation_nonempty hwf) 2,
    le_maxSatisfyingCard_iff]
  let u₁ := inst.toTuple hwf t₁ ht₁
  let u₂ := inst.toTuple hwf t₂ ht₂
  have hu_ne : u₁ ≠ u₂ := fun h => hne (inst.toTuple_inj hwf ht₁ ht₂ h)
  refine ⟨{u₁, u₂}, ?_, ?_, by rw [Finset.card_pair hu_ne]⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (inst.mem_toRelation_iff hwf).mpr ⟨t₁, ht₁, rfl⟩
    · exact (inst.mem_toRelation_iff hwf).mpr ⟨t₂, ht₂, rfl⟩
  · rw [satisfiesWithPreds_iff]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (inst.pairSatisfiesBool_eq_true_iff hwf ht₁ ht₁).mp h11
    · exact (inst.pairSatisfiesBool_eq_true_iff hwf ht₁ ht₂).mp h12
    · exact (inst.pairSatisfiesBool_eq_true_iff hwf ht₂ ht₁).mp h21
    · exact (inst.pairSatisfiesBool_eq_true_iff hwf ht₂ ht₂).mp h22

private theorem witness_pairSatisfies_of_imp {p0 p1 : FinPredicate} {tuples : List (List ℕ)}
    {k : ℚ} {t₁ t₂ : List ℕ}
    (h : p0.Rel (t₁.getD 0 0) (t₂.getD 0 0) → p1.Rel (t₁.getD 1 0) (t₂.getD 1 0)) :
    ({ preds := [p0, p1], tuples := tuples, lhs := [0], rhs := 1, threshold := k } :
      EVPPInstance).pairSatisfiesBool t₁ t₂ = true := by
  rw [EVPPInstance.pairSatisfiesBool_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD_cons_zero,
    List.getD_cons_succ, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    FinPredicate.eval_eq_true_iff]
  by_cases h0 : p0.Rel (t₁.getD 0 0) (t₂.getD 0 0)
  · exact Or.inr (h h0)
  · exact Or.inl h0

/-- `witnessSymTraInst` is a genuine YES instance of `EVPP_symTra` whose RHS predicate is
genuinely non-reflexive (demonstrating Theorem 1 strictly extends equivalence relations). -/
theorem witnessSymTraInst_mem :
    witnessSymTraInst ∈ EVPP_symTra ∧ ¬sqlNullEqPred.IsRefl := by
  have hwf : witnessSymTraInst.WellFormed :=
    witness_wellFormed_of_dom012 witnessEqPred3 sqlNullEqPred rfl rfl
      [[0, 0], [0, 1], [1, 2]] (by decide) (by decide) (by decide) (1 / 3)
  have hst : witnessSymTraInst.AllSymTra := by
    rw [EVPPInstance.allSymTra_iff]
    intro p hp
    simp only [witnessSymTraInst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨witnessEqPred3_isSymm, witnessEqPred3_isTrans⟩
    · rw [FinPredicate.isSymm_iff, FinPredicate.isTrans_iff]
      refine ⟨fun a _ b _ hab => ?_, fun a _ b _ c _ hab hbc => ?_⟩
      · rw [FinPredicate.rel_iff] at hab ⊢
        simp only [sqlNullEqPred, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab ⊢
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [FinPredicate.rel_iff] at hab hbc ⊢
        simp only [sqlNullEqPred, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        simp only [sqlNullEqPred, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbc
        simp only [sqlNullEqPred, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp_all
  have hnotRefl : ¬sqlNullEqPred.IsRefl := by
    rw [FinPredicate.isRefl_iff]
    push Not
    refine ⟨0, by simp [sqlNullEqPred], ?_⟩
    rw [FinPredicate.rel_iff]
    decide
  have hcard : (witnessSymTraInst.toRelation hwf).card = 3 := by
    rw [witnessSymTraInst.card_toRelation hwf, witnessSymTraInst.length_distinctTuples]
    decide
  have hmem : witnessSymTraInst ∈ EVPP :=
    witness_mem_EVPP_of_pair hwf hcard rfl (t₁ := [0, 1]) (t₂ := [1, 2])
      (by simp [witnessSymTraInst]) (by simp [witnessSymTraInst]) (by decide)
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
  exact ⟨mem_EVPP_symTra_iff.mpr ⟨hst, hmem⟩, hnotRefl⟩

/-- `witnessTotalOrderInst` is a genuine YES instance of `EVPP_totalOrder` (and hence
`EVPP_lhsTraRhsTotal`) whose predicates are genuinely non-symmetric total orders. -/
theorem witnessTotalOrderInst_mem :
    witnessTotalOrderInst ∈ EVPP_totalOrder ∧
    witnessTotalOrderInst ∈ EVPP_lhsTraRhsTotal ∧
    ¬lePredOn3.IsSymm := by
  have hwf : witnessTotalOrderInst.WellFormed :=
    witness_wellFormed_of_dom012 lePredOn3 lePredOn3 rfl rfl
      [[0, 2], [1, 1], [2, 2]] (by decide) (by decide) (by decide) (1 / 3)
  have htot : witnessTotalOrderInst.AllTotalOrder := by
    rw [EVPPInstance.allTotalOrder_iff]
    intro p hp
    simp only [witnessTotalOrderInst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact lePredOn3_isTotalOrder
  have hlt : witnessTotalOrderInst.LhsTraRhsTotal := by
    rw [EVPPInstance.lhsTraRhsTotal_iff]
    refine ⟨fun B hB => ?_, lePredOn3_isTotalOrder⟩
    simp only [witnessTotalOrderInst, List.mem_singleton] at hB
    subst hB
    exact (FinPredicate.isPartialOrder_iff.mp
      (FinPredicate.isTotalOrder_iff.mp lePredOn3_isTotalOrder).1).2.1
  have hnotSym : ¬lePredOn3.IsSymm := by
    rw [FinPredicate.isSymm_iff]
    push Not
    refine ⟨0, by simp [lePredOn3], 1, by simp [lePredOn3], ?_, ?_⟩
    · rw [FinPredicate.rel_iff]; decide
    · rw [FinPredicate.rel_iff]; decide
  have hcard : (witnessTotalOrderInst.toRelation hwf).card = 3 := by
    rw [witnessTotalOrderInst.card_toRelation hwf, witnessTotalOrderInst.length_distinctTuples]
    decide
  have hmem : witnessTotalOrderInst ∈ EVPP :=
    witness_mem_EVPP_of_pair hwf hcard rfl (t₁ := [1, 1]) (t₂ := [2, 2])
      (by simp [witnessTotalOrderInst]) (by simp [witnessTotalOrderInst]) (by decide)
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
  exact ⟨mem_EVPP_totalOrder_iff.mpr ⟨htot, hmem⟩,
    mem_EVPP_lhsTraRhsTotal_iff.mpr ⟨hlt, hmem⟩, hnotSym⟩

/-- `witnessEqualityInst` is a genuine YES instance of classical `EVP_equality`. -/
theorem witnessEqualityInst_mem : witnessEqualityInst ∈ EVP_equality := by
  have hwf : witnessEqualityInst.WellFormed :=
    witness_wellFormed_of_dom012 witnessEqPred3 witnessEqPred3 rfl rfl
      [[0, 0], [0, 1], [1, 2]] (by decide) (by decide) (by decide) (1 / 3)
  have heq : witnessEqualityInst.AllEquality := by
    rw [EVPPInstance.allEquality_iff]
    intro p hp
    simp only [witnessEqualityInst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact witnessEqPred3_isEquality
  have hcard : (witnessEqualityInst.toRelation hwf).card = 3 := by
    rw [witnessEqualityInst.card_toRelation hwf, witnessEqualityInst.length_distinctTuples]
    decide
  have hmem : witnessEqualityInst ∈ EVPP :=
    witness_mem_EVPP_of_pair hwf hcard rfl (t₁ := [0, 1]) (t₂ := [1, 2])
      (by simp [witnessEqualityInst]) (by simp [witnessEqualityInst]) (by decide)
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
      (witness_pairSatisfies_of_imp (by rw [FinPredicate.rel_iff, FinPredicate.rel_iff]; decide))
  exact mem_EVP_equality_iff.mpr ⟨heq, hmem⟩

/-- Non-degenerate concrete YES witnesses for `EVPP_symRef` (via `cliqueToEVPP` on `K_3`, with
genuinely non-transitive `symRefEdgePred`) and for `EVPP_traRefAsym` / `EVPP_orderedFD` (via
`indepSetToPosetEVPP` on `P_3`, with genuinely non-symmetric `posetPairPred 3`). -/
theorem witness_hardness_instances :
    cliqueToEVPP ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩, 3⟩ ∈ EVPP_symRef ∧
    indepSetToPosetEVPP ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 2⟩ ∈ EVPP_traRefAsym ∧
    ¬symRefEdgePred.IsTrans ∧
    ¬(posetPairPred 3).IsSymm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliqueToEVPP_mem_iff, mem_Clique_iff_mk]
    refine ⟨{0, 1, 2}, by decide, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rw [Graph.toSimpleGraph_adj]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | exact ⟨huv, by decide⟩
  · rw [indepSetToPosetEVPP_mem_iff, mem_IndependentSet_iff_mk]
    refine ⟨{0, 2}, by decide, ?_⟩
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rw [Graph.toSimpleGraph_adj]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact (huv rfl).elim | (rintro ⟨_, h⟩; revert h; decide)
  · exact symRefEdgePred_not_isTrans
  · rw [FinPredicate.isSymm_iff]
    push Not
    refine ⟨0 * 3 + 0, mem_posetPairPred_dom_iff.mpr ⟨0, by omega, 0, by omega, rfl⟩,
      0 * 3 + 1, mem_posetPairPred_dom_iff.mpr ⟨0, by omega, 1, by omega, rfl⟩, ?_, ?_⟩
    · exact (posetPairPred_rel_iff (by omega) (by omega) (by omega) (by omega)).mpr
        (Or.inr ⟨rfl, Or.inl rfl⟩)
    · rw [posetPairPred_rel_iff (by omega) (by omega) (by omega) (by omega)]
      omega

end Papers.arxiv_2306_09006
