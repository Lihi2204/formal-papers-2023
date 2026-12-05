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

public import Papers.arxiv_2312_01804.FPTIndepSetCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FPT Decision Equivalence and Tower Budget for Independent-Set Modules (Theorem 11)

This module proves the combinatorial equivalence between `MinMaxFeasible G.toDigraph k δ` and the
integer linear program `buildIndepSetILP` (`main.tex:945–992`), derives the tower-7 budget bound
on `lenstraBudget`, and proves exact correctness of `fptIndepSetDecider`.

## Main results

* `Papers.arxiv_2312_01804.minMaxFeasible_iff_exists_indepSetILP`: exact equivalence between
  `MinMaxFeasible G.toDigraph k δ` and existence of a nonempty guess `subMask` whose ILP is
  integer-feasible.
* `Papers.arxiv_2312_01804.mem_minMaxProblem_iff_fptIndepSetDecider`: correctness of
  `fptIndepSetDecider` whenever `budget = tower 7 (isModuleParam inst)`.
-/

namespace Papers.arxiv_2312_01804

public section

private theorem div_le_card_mod_bucket {m x : ℕ} (hx : 0 < x) (r : Fin x) :
    m / x ≤ (Finset.univ.filter fun t : Fin m => t.val % x = r.val).card := by
  have hcard : (Finset.univ : Finset (Fin (m / x))).card = m / x := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun q : Fin (m / x) =>
      ⟨q.val * x + r.val, by
        have h1 : (q.val + 1) * x ≤ m := by
          have := Nat.div_mul_le_self m x
          nlinarith [q.isLt]
        nlinarith [r.isLt]⟩)
    (fun q _ => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt])
    (fun q₁ _ q₂ _ h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hx (by omega)))

private theorem activePairsOfMasks_eq (d : ℕ) (act : List ℕ) :
    activePairsOfMasks d act =
      (List.range act.length).flatMap fun sIdx =>
        ((List.range d).filter fun iIdx => bitTestNat (act.getD sIdx 0) iIdx).map
          fun iIdx => (sIdx, iIdx) :=
  rfl

section CombinatorialEquiv

attribute [local irreducible] computeISModularPartition assignableMasks activeMasksOfSubMask
  activePairsOfMasks

private theorem list_getElem_congr_idx {α : Type*} (L : List (List α)) {i j p : ℕ}
    (hij : i = j) (hi : i < L.length) (hj : j < L.length)
    (hp1 : p < L[i].length) (hp2 : p < L[j].length) :
    L[i][p] = L[j][p] := by
  subst hij; rfl

private theorem nodup_getElem_val_eq {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    (hnd : L₁.Nodup) {i : Fin L₁.length} {j : Fin L₂.length}
    (heq : L₁[i] = L₂[j]) : i.val = j.val := by
  subst hL
  exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd heq)

private theorem exists_indepSetILP_diss_ineq (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {k δ : ℕ} (π : Allocation (Fin G.numVertices) k)
    (hπ : ∀ a : Fin k, dissatisfaction G.toDigraph π a ≤ δ)
    (blks : List (List ℕ)) (hblks : blks = computeISModularPartition G)
    (act : List ℕ) (pairs : List (ℕ × ℕ)) (hpairs : pairs = activePairsOfMasks blks.length act)
    (suppMask : Fin k → ℕ)
    (hact_mem : ∀ m, m ∈ act ↔ ∃ a : Fin k, suppMask a = m)
    (hsupp_assign : ∀ a : Fin k, isAssignableMask G blks (suppMask a) = true)
    (hsupp_sub : ∀ a : Fin k,
      π.items a ⊆ unionOfMask G.numVertices blks (suppMask a))
    (hsupp_bit : ∀ (a : Fin k) (i : Fin blks.length),
      bitTestNat (suppMask a) i.val = true ↔
        (π.items a ∩ finsetOfNatList G.numVertices blks[i]).Nonempty)
    (s : Fin act.length) :
    (((undomCountOfMask G blks (act.getD s.val 0) +
        unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) *
      (((Finset.univ.filter fun a : Fin k => suppMask a = act[s]).card : ℕ) : ℤ) ≤
      ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val),
        ((∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act.getD pairs[q].1 0),
          (π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])).card : ℕ) : ℤ) := by
  classical
  obtain ⟨_, hdisj, hcov⟩ := block_props_of_dag G hDAG
  rw [← hblks] at hdisj hcov
  have hS_assign : isAssignableMask G blks (act.getD s.val 0) = true := by
    rw [List.getD_eq_getElem _ _ s.isLt]
    obtain ⟨a, ha⟩ := (hact_mem act[s]).mp (List.getElem_mem s.isLt)
    exact ha ▸ hsupp_assign a
  have hpairs_lt : ∀ q : Fin pairs.length,
      pairs[q].1 < act.length ∧ pairs[q].2 < blks.length ∧
        bitTestNat (act.getD pairs[q].1 0) pairs[q].2 = true := fun q => by
    have hmem : pairs[q] ∈ activePairsOfMasks blks.length act := hpairs ▸ List.getElem_mem q.isLt
    exact activePairsOfMasks_mem_lt hmem
  have hpairs_nd : pairs.Nodup := hpairs ▸ activePairsOfMasks_nodup blks.length act
  have hcard_sum : ∀ a : Fin k, suppMask a = act[s] →
      (π.items a).card = ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length =>
          pairs[q].1 = s.val),
        (π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])).card := by
    intro a ha
    have hdisj_q : Set.PairwiseDisjoint
        ((Finset.univ.filter fun q : Fin pairs.length => pairs[q].1 = s.val) :
          Set (Fin pairs.length))
        (fun q => π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])) := by
      intro q₁ hq₁ q₂ hq₂ hne
      dsimp only [Function.onFun]
      have h1 := (hpairs_lt q₁).2.1
      have h2 := (hpairs_lt q₂).2.1
      have hne2 : pairs[q₁].2 ≠ pairs[q₂].2 := fun heq =>
        hne (List.nodup_iff_injective_getElem.mp hpairs_nd
          (Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) heq))
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      exact (hdisj _ _ h1 h2 hne2).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisj_q]
    congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · intro hv
      obtain ⟨i, hi, hvi⟩ := hcov v
      have hbi : bitTestNat (act.getD s.val 0) i = true := by
        rw [List.getD_eq_getElem _ _ s.isLt]
        have ha' : suppMask a = act[s.val] := ha
        rw [← ha']
        exact (hsupp_bit a ⟨i, hi⟩).mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvi⟩⟩
      have hmem_p : (s.val, i) ∈ pairs := by
        rw [hpairs, activePairsOfMasks_eq]
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨s.val, s.isLt, i, ⟨hi, hbi⟩, rfl⟩
      obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp hmem_p
      refine ⟨⟨q, hq⟩, congrArg Prod.fst hq_eq, hv, ?_⟩
      change v ∈ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])
      rw [congrArg Prod.snd hq_eq, List.getD_eq_getElem _ _ hi]
      exact hvi
    · rintro ⟨_, _, hv, _⟩; exact hv
  have ha_ineq : ∀ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[s]),
      (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) ≤
        ((π.items a).card : ℤ) := by
    intro a ha
    have heq : suppMask a = act[s.val] := (Finset.mem_filter.mp ha).2
    have hdis_a : G.numVertices - (dominatedSet G.toDigraph (π.items a)).card ≤ δ := by
      have hπa := hπ a
      rw [dissatisfaction_eq_card_sub_satisfaction, satisfaction_eq_card_dominatedSet,
        Fintype.card_fin] at hπa
      exact hπa
    have hsub_a : π.items a ⊆ unionOfMask G.numVertices blks (act.getD s.val 0) := by
      rw [List.getD_eq_getElem _ _ s.isLt, ← heq]; exact hsupp_sub a
    have hhit_a : ∀ i : Fin blks.length, bitTestNat (act.getD s.val 0) i.val = true →
        (π.items a ∩ finsetOfNatList G.numVertices blks[i]).Nonempty := fun i hbi => by
      rw [List.getD_eq_getElem _ _ s.isLt, ← heq] at hbi
      exact (hsupp_bit a i).mp hbi
    have hS_assign' : isAssignableMask G (computeISModularPartition G) (act.getD s.val 0) = true :=
      hblks ▸ hS_assign
    have hsub_a' : π.items a ⊆ unionOfMask G.numVertices (computeISModularPartition G)
        (act.getD s.val 0) := hblks ▸ hsub_a
    have hhit_a' : ∀ i : Fin (computeISModularPartition G).length,
        bitTestNat (act.getD s.val 0) i.val = true →
        (π.items a ∩ finsetOfNatList G.numVertices (computeISModularPartition G)[i]).Nonempty := by
      subst hblks; exact hhit_a
    have ⟨hform, _⟩ := dissatisfaction_of_sAgent G hDAG hS_assign' hsub_a' hhit_a'
    rw [← hblks] at hform
    omega
  calc (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) *
        (((Finset.univ.filter fun a : Fin k => suppMask a = act[s]).card : ℕ) : ℤ)
      = ∑ _a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[s]),
          (((undomCountOfMask G blks (act.getD s.val 0) +
            unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[s]),
          ((π.items a).card : ℤ) := Finset.sum_le_sum ha_ineq
    _ = ∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[s]),
          ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val),
            ((π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])).card : ℤ) :=
        Finset.sum_congr rfl fun a ha => by
          rw [hcard_sum a (Finset.mem_filter.mp ha).2, Nat.cast_sum]
    _ = ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val),
          ((∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act.getD pairs[q].1 0),
            (π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])).card : ℕ) :
              ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 := (Finset.mem_filter.mp hq).2
        rw [hq1, List.getD_eq_getElem _ _ s.isLt, Nat.cast_sum]
        rfl

private theorem exists_indepSetILP_of_minMaxFeasible (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {k δ : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ G.numVertices) (hfeas : MinMaxFeasible G.toDigraph k δ) :
    ∃ subMask < 2 ^ (assignableMasks G (computeISModularPartition G)
        (2 ^ (computeISModularPartition G).length)).length,
      subMask ≠ 0 ∧
      ILPFeasible (buildIndepSetILP G k δ (computeISModularPartition G)
        (assignableMasks G (computeISModularPartition G)
          (2 ^ (computeISModularPartition G).length)) subMask) := by
  classical
  obtain ⟨hprops, hdisj, hcov⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  set d := blks.length
  set assigns := assignableMasks G blks (2 ^ d)
  have hassigns_nd : assigns.Nodup := by
    rw [show assigns = assignableMasks G blks (2 ^ d) from rfl, assignableMasks_eq]
    exact List.nodup_range.filter _
  have hassigns_mem : ∀ m, m ∈ assigns ↔ m < 2 ^ d ∧ isAssignableMask G blks m = true := by
    intro m
    rw [show assigns = assignableMasks G blks (2 ^ d) from rfl, assignableMasks_eq]
    simp
  obtain ⟨π, hna, hπ⟩ := (minMaxFeasible_iff_nonemptyAntichain hDAG (by simpa using hkn)).mp hfeas
  rw [isNonemptyAntichainAlloc_iff] at hna
  let suppPred (a : Fin k) (i : ℕ) : Bool :=
    if hi : i < d then
      decide ((π.items a ∩ finsetOfNatList G.numVertices blks[i]).Nonempty)
    else false
  let suppMask (a : Fin k) : ℕ := maskOfPred d (suppPred a)
  have hsupp_lt : ∀ a : Fin k, suppMask a < 2 ^ d := fun a => (maskOfPred_spec d _).1
  have hsupp_bit : ∀ (a : Fin k) (i : Fin d),
      bitTestNat (suppMask a) i.val = true ↔
        (π.items a ∩ finsetOfNatList G.numVertices blks[i]).Nonempty := fun a i => by
    rw [(maskOfPred_spec d _).2 i.val i.isLt]
    simp [suppPred, i.isLt]
  have hsupp_sub : ∀ a : Fin k, π.items a ⊆ unionOfMask G.numVertices blks (suppMask a) := by
    intro a v hv
    obtain ⟨i, hi, hvi⟩ := hcov v
    exact mem_unionOfMask.mpr ⟨⟨i, hi⟩, (hsupp_bit a ⟨i, hi⟩).mpr
      ⟨v, Finset.mem_inter.mpr ⟨hv, hvi⟩⟩, hvi⟩
  have hsupp_assign : ∀ a : Fin k, isAssignableMask G blks (suppMask a) = true := by
    intro a
    rw [isAssignableMask_eq_true_iff G hDAG (suppMask a)]
    obtain ⟨⟨v0, hv0⟩, hanti⟩ := hna a
    rw [isAntichain_iff] at hanti
    refine ⟨⟨v0, hsupp_sub a hv0⟩, isAntichain_iff.mpr fun u hu v hv hne huv => ?_⟩
    obtain ⟨i, hbi, hui⟩ := mem_unionOfMask.mp hu
    obtain ⟨j, hbj, hvj⟩ := mem_unionOfMask.mp hv
    by_cases hij : i = j
    · subst hij
      exact not_reaches_of_mem_isIndepSetModule hDAG (hprops i.val i.isLt).2.2.2.1
        hui hvj hne huv
    · obtain ⟨u', hu'⟩ := (hsupp_bit a i).mp hbi
      obtain ⟨v', hv'⟩ := (hsupp_bit a j).mp hbj
      obtain ⟨hu'B, hu'i⟩ := Finset.mem_inter.mp hu'
      obtain ⟨hv'B, hv'j⟩ := Finset.mem_inter.mp hv'
      have hdj := hdisj i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
      have huv'_ne : u' ≠ v' := fun heq => Finset.disjoint_left.mp hdj hu'i (heq ▸ hv'j)
      have hmod_i := (isIndepSetModule_iff.mp (hprops i.val i.isLt).2.2.2.1).2.1
      have hmod_j := (isIndepSetModule_iff.mp (hprops j.val j.isLt).2.2.2.1).2.1
      have hv_ni : v ∉ finsetOfNatList G.numVertices blks[i] := Finset.disjoint_right.mp hdj hvj
      have hu'_nj : u' ∉ finsetOfNatList G.numVertices blks[j] := Finset.disjoint_left.mp hdj hu'i
      have h1 : Reaches G.toDigraph u' v :=
        (reaches_of_isModule_left hmod_i hui hu'i hv_ni).mp huv
      have h2 : Reaches G.toDigraph u' v' :=
        (reaches_of_isModule_right hmod_j hu'_nj hvj hv'j).mp h1
      exact hanti u' hu'B v' hv'B huv'_ne h2
  let subPred (idx : ℕ) : Bool :=
    decide (∃ a : Fin k, suppMask a = assigns.getD idx 0)
  let subMask : ℕ := maskOfPred assigns.length subPred
  have hsub_lt : subMask < 2 ^ assigns.length := (maskOfPred_spec assigns.length subPred).1
  have hsub_bit : ∀ idx (hidx : idx < assigns.length),
      bitTestNat subMask idx = true ↔ ∃ a : Fin k, suppMask a = assigns[idx] := by
    intro idx hidx
    rw [(maskOfPred_spec assigns.length subPred).2 idx hidx]
    simp only [subPred, List.getD_eq_getElem _ _ hidx, decide_eq_true_eq]
  have hsub_ne : subMask ≠ 0 := by
    intro h0
    have ha0 : suppMask ⟨0, by omega⟩ ∈ assigns :=
      (hassigns_mem _).mpr ⟨hsupp_lt _, hsupp_assign _⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp ha0
    have hb := (hsub_bit idx hidx).mpr ⟨⟨0, by omega⟩, heq.symm⟩
    rw [h0] at hb
    have h0b : bitTestNat 0 idx = false := by
      cases h : bitTestNat 0 idx
      · rfl
      · rw [bitTestNat_eq_true_iff] at h; simp at h
    rw [h0b] at hb; simp at hb
  refine ⟨subMask, hsub_lt, hsub_ne, ?_⟩
  rw [ilpFeasible_buildIndepSetILP_iff]
  set act := activeMasksOfSubMask assigns subMask
  set pairs := activePairsOfMasks d act
  change ∃ (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ),
    (∀ s : Fin act.length, 1 ≤ x s) ∧
    (∑ s : Fin act.length, x s = k) ∧
    (∀ i : Fin blks.length,
      ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = i.val), y q ≤
        (blks.getD i.val []).length) ∧
    (∀ q : Fin pairs.length,
      x ⟨pairs[q].1, (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1⟩ ≤ y q) ∧
    (∀ s : Fin act.length,
      (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) * (x s : ℤ) ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q : ℤ))
  have hact_nd : act.Nodup := by
    rw [show act = activeMasksOfSubMask assigns subMask from rfl, activeMasksOfSubMask_eq]
    have hnd_idx : ((List.range assigns.length).filter fun idx => bitTestNat subMask idx).Nodup :=
      List.nodup_range.filter _
    rw [List.nodup_map_iff_inj_on hnd_idx]
    intro idx₁ h₁ idx₂ h₂ heq
    have hi1 := List.mem_range.mp (List.mem_filter.mp h₁).1
    have hi2 := List.mem_range.mp (List.mem_filter.mp h₂).1
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hassigns_nd
    have hfin : (⟨idx₁, hi1⟩ : Fin assigns.length) = ⟨idx₂, hi2⟩ := hinj heq
    exact congrArg Fin.val hfin
  have hact_mem : ∀ m, m ∈ act ↔ ∃ a : Fin k, suppMask a = m := by
    intro m
    rw [show act = activeMasksOfSubMask assigns subMask from rfl, activeMasksOfSubMask_eq]
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨idx, ⟨hidx, hbit⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hidx]
      exact (hsub_bit idx hidx).mp hbit
    · rintro ⟨a, rfl⟩
      have hm : suppMask a ∈ assigns := (hassigns_mem _).mpr ⟨hsupp_lt a, hsupp_assign a⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hm
      exact ⟨idx, ⟨hidx, (hsub_bit idx hidx).mpr ⟨a, heq.symm⟩⟩,
        by rw [List.getD_eq_getElem _ _ hidx, heq]⟩
  let x : Fin act.length → ℕ := fun s =>
    (Finset.univ.filter fun a : Fin k => suppMask a = act[s]).card
  let y : Fin pairs.length → ℕ := fun q =>
    let s := pairs[q].1
    let i := pairs[q].2
    ∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act.getD s 0),
      (π.items a ∩ finsetOfNatList G.numVertices (blks.getD i [])).card
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨a, ha⟩ := (hact_mem act[s]).mp (List.getElem_mem s.isLt)
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  · have hpart_a : ∑ s : Fin act.length,
        (Finset.univ.filter fun a : Fin k => suppMask a = act[s]).card =
        (Finset.univ : Finset (Fin k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        have hm : suppMask a ∈ act := (hact_mem _).mpr ⟨a, rfl⟩
        obtain ⟨s, hs, heq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨s, hs⟩, heq.symm⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have heq : act[s₁] = act[s₂] := e1.symm.trans e2
        exact hne (List.nodup_iff_injective_getElem.mp hact_nd heq)
    simpa [x] using hpart_a
  · intro i
    have hfilt_inj : ∀ q₁ q₂ : Fin pairs.length,
        pairs[q₁].2 = i.val → pairs[q₂].2 = i.val → pairs[q₁].1 = pairs[q₂].1 → q₁ = q₂ := by
      intro q₁ q₂ h1 h2 h3
      exact List.nodup_iff_injective_getElem.mp (activePairsOfMasks_nodup d act)
        (Prod.ext h3 (h1.trans h2.symm))
    set filt := Finset.univ.filter fun q : Fin pairs.length => pairs[q].2 = i.val
    have hdisj_f : Set.PairwiseDisjoint (filt : Set (Fin pairs.length))
        (fun q => Finset.univ.filter fun a : Fin k => suppMask a = act.getD pairs[q].1 0) := by
      intro q₁ hq₁ q₂ hq₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      have hp1 : pairs[q₁].1 < act.length :=
        (activePairsOfMasks_mem_lt (List.getElem_mem q₁.isLt)).1
      have hp2 : pairs[q₂].1 < act.length :=
        (activePairsOfMasks_mem_lt (List.getElem_mem q₂.isLt)).1
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [List.getD_eq_getElem _ _ hp1] at e1
      rw [List.getD_eq_getElem _ _ hp2] at e2
      have hinj := List.nodup_iff_injective_getElem.mp hact_nd
      have hfin : (⟨pairs[q₁].1, hp1⟩ : Fin act.length) = ⟨pairs[q₂].1, hp2⟩ :=
        hinj (e1.symm.trans e2)
      have hs_eq : pairs[q₁].1 = pairs[q₂].1 := congrArg Fin.val hfin
      exact hne (hfilt_inj q₁ q₂ (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 hs_eq)
    calc ∑ q ∈ filt, y q
        = ∑ q ∈ filt, ∑ a ∈ Finset.univ.filter (fun a : Fin k =>
            suppMask a = act.getD pairs[q].1 0),
            (π.items a ∩ finsetOfNatList G.numVertices (blks.getD i.val [])).card :=
          Finset.sum_congr rfl fun q hq => by
            dsimp only [y]; rw [(Finset.mem_filter.mp hq).2]
      _ = ∑ a ∈ filt.biUnion (fun q => Finset.univ.filter fun a : Fin k =>
            suppMask a = act.getD pairs[q].1 0),
            (π.items a ∩ finsetOfNatList G.numVertices (blks.getD i.val [])).card :=
          (Finset.sum_biUnion hdisj_f).symm
      _ ≤ ∑ a : Fin k, (π.items a ∩ finsetOfNatList G.numVertices (blks.getD i.val [])).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (Finset.univ.biUnion fun a : Fin k =>
            π.items a ∩ finsetOfNatList G.numVertices (blks.getD i.val [])).card :=
          (Finset.card_biUnion fun a₁ _ a₂ _ hne =>
            (π.pairwiseDisjoint a₁ a₂ hne).mono Finset.inter_subset_left
              Finset.inter_subset_left).symm
      _ ≤ (finsetOfNatList G.numVertices (blks.getD i.val [])).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      _ = (blks.getD i.val []).length := by
          rw [List.getD_eq_getElem _ _ i.isLt]
          exact (hprops i.val i.isLt).2.2.2.2
  · intro q
    have hmem_q : pairs[q] ∈ pairs := List.getElem_mem q.isLt
    obtain ⟨hs_lt, hi_lt, hbit⟩ := activePairsOfMasks_mem_lt hmem_q
    have hs_lt' : pairs[q].1 < act.length := hs_lt
    have hi_lt' : pairs[q].2 < blks.length := hi_lt
    have hfilt_eq : Finset.univ.filter (fun a : Fin k => suppMask a = act.getD pairs[q].1 0) =
        Finset.univ.filter (fun a : Fin k => suppMask a = act[pairs[q].1]) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ _ hs_lt']
    dsimp only [x, y]
    rw [hfilt_eq]
    calc (Finset.univ.filter fun a : Fin k => suppMask a = act[pairs[q].1]).card
        = ∑ _a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[pairs[q].1]), 1 := by simp
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin k => suppMask a = act[pairs[q].1]),
            (π.items a ∩ finsetOfNatList G.numVertices (blks.getD pairs[q].2 [])).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          have heq := (Finset.mem_filter.mp ha).2
          rw [List.getD_eq_getElem _ _ hi_lt']
          rw [List.getD_eq_getElem _ _ hs_lt', ← heq] at hbit
          exact Finset.card_pos.mpr ((hsupp_bit a ⟨pairs[q].2, hi_lt'⟩).mp hbit)
  · intro s
    exact exists_indepSetILP_diss_ineq G hDAG π hπ blks rfl act pairs rfl suppMask hact_mem
      hsupp_assign hsupp_sub hsupp_bit s

private def indepSetOffM (pairs : List (ℕ × ℕ)) (y : Fin pairs.length → ℕ)
    (q : Fin pairs.length) : ℕ :=
  ∑ q' ∈ Finset.univ.filter (fun q' : Fin pairs.length =>
    pairs[q'].2 = pairs[q].2 ∧ q'.val < q.val), y q'

private theorem indepSet_slice_inj (G : DigraphRep) (blks : List (List ℕ))
    (pairs : List (ℕ × ℕ)) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hdisj : ∀ (i j : ℕ) (hi : i < blks.length) (hj : j < blks.length),
      i ≠ j → Disjoint (finsetOfNatList G.numVertices blks[i])
        (finsetOfNatList G.numVertices blks[j]))
    (hpairs_lt2 : ∀ q : Fin pairs.length, pairs[q].2 < blks.length)
    {q₁ q₂ : Fin pairs.length} {p₁ p₂ : ℕ}
    (h1 : indepSetOffM pairs y q₁ + p₁ < (blks[pairs[q₁].2]'(hpairs_lt2 q₁)).length)
    (h2 : indepSetOffM pairs y q₂ + p₂ < (blks[pairs[q₂].2]'(hpairs_lt2 q₂)).length)
    (hp1 : p₁ < y q₁) (hp2 : p₂ < y q₂)
    (heq : (blks[pairs[q₁].2]'(hpairs_lt2 q₁))[indepSetOffM pairs y q₁ + p₁] =
      (blks[pairs[q₂].2]'(hpairs_lt2 q₂))[indepSetOffM pairs y q₂ + p₂]) :
    q₁ = q₂ ∧ p₁ = p₂ := by
  classical
  let offM : Fin pairs.length → ℕ := indepSetOffM pairs y
  have hi1 := hpairs_lt2 q₁
  have hi2 := hpairs_lt2 q₂
  have hi_eq : pairs[q₁].2 = pairs[q₂].2 := by
    by_contra hne
    have hv1 : (⟨blks[pairs[q₁].2][offM q₁ + p₁],
        (hprops _ hi1).2.2.1 _ (List.getElem_mem h1)⟩ : Fin G.numVertices) ∈
        finsetOfNatList G.numVertices blks[pairs[q₁].2] :=
      mem_finsetOfNatList.mpr (List.getElem_mem h1)
    have hv2 : (⟨blks[pairs[q₁].2][offM q₁ + p₁],
        (hprops _ hi1).2.2.1 _ (List.getElem_mem h1)⟩ : Fin G.numVertices) ∈
        finsetOfNatList G.numVertices blks[pairs[q₂].2] :=
      mem_finsetOfNatList.mpr (by dsimp only; rw [heq]; exact List.getElem_mem h2)
    exact Finset.disjoint_left.mp (hdisj _ _ hi1 hi2 hne) hv1 hv2
  have hpos_eq : offM q₁ + p₁ = offM q₂ + p₂ := by
    have hnd := (hprops _ hi1).1
    have hlen : blks[pairs[q₁].2].length = blks[pairs[q₂].2].length := by
      have : blks.getD pairs[q₁].2 [] = blks.getD pairs[q₂].2 [] := by rw [hi_eq]
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this
      exact congrArg List.length this
    have h2' : offM q₂ + p₂ < blks[pairs[q₁].2].length := hlen.symm ▸ h2
    have heq' : blks[pairs[q₁].2][offM q₁ + p₁] = blks[pairs[q₁].2][offM q₂ + p₂]'h2' :=
      heq.trans (list_getElem_congr_idx blks hi_eq.symm hi2 hi1 h2 h2')
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨offM q₁ + p₁, h1⟩ : Fin blks[pairs[q₁].2].length) = ⟨offM q₂ + p₂, h2'⟩ :=
      hinj heq'
    exact congrArg Fin.val hfin
  have hq_eq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hsub : insert q₁ (Finset.univ.filter fun q' : Fin pairs.length =>
          pairs[q'].2 = pairs[q₁].2 ∧ q'.val < q₁.val) ⊆
          Finset.univ.filter (fun q' : Fin pairs.length =>
            pairs[q'].2 = pairs[q₂].2 ∧ q'.val < q₂.val) := by
        intro q' hq'
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
        rcases hq' with rfl | ⟨e, hl⟩
        · exact ⟨hi_eq, hlt⟩
        · exact ⟨e.trans hi_eq, lt_trans hl hlt⟩
      have hsum := Finset.sum_le_sum_of_subset (f := y) hsub
      rw [Finset.sum_insert (by simp), add_comm] at hsum
      change offM q₁ + y q₁ ≤ offM q₂ at hsum
      omega
    · have hsub : insert q₂ (Finset.univ.filter fun q' : Fin pairs.length =>
          pairs[q'].2 = pairs[q₂].2 ∧ q'.val < q₂.val) ⊆
          Finset.univ.filter (fun q' : Fin pairs.length =>
            pairs[q'].2 = pairs[q₁].2 ∧ q'.val < q₁.val) := by
        intro q' hq'
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
        rcases hq' with rfl | ⟨e, hl⟩
        · exact ⟨hi_eq.symm, hgt⟩
        · exact ⟨e.trans hi_eq.symm, lt_trans hl hgt⟩
      have hsum := Finset.sum_le_sum_of_subset (f := y) hsub
      rw [Finset.sum_insert (by simp), add_comm] at hsum
      change offM q₂ + y q₂ ≤ offM q₁ at hsum
      omega
  subst hq_eq
  exact ⟨rfl, by omega⟩

private theorem indepSet_agent_loc {m k : ℕ} (x : Fin m → ℕ) (hxsum : ∑ s : Fin m, x s = k) :
    ∀ a : Fin k, ∃ s : Fin m,
      (∑ s' ∈ Finset.univ.filter (fun s' : Fin m => s'.val < s.val), x s') ≤ a.val ∧
      a.val < (∑ s' ∈ Finset.univ.filter (fun s' : Fin m => s'.val < s.val), x s') + x s := by
  classical
  let offA (s : ℕ) : ℕ :=
    ∑ s' ∈ Finset.univ.filter (fun s' : Fin m => s'.val < s), x s'
  have hoffA_succ : ∀ s : Fin m, offA (s.val + 1) = offA s.val + x s := by
    intro s
    have hfilt : (Finset.univ.filter fun s' : Fin m => s'.val < s.val + 1) =
        insert s (Finset.univ.filter fun s' : Fin m => s'.val < s.val) := by
      ext s'; simp [Fin.ext_iff]; omega
    dsimp only [offA]; rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hoffA_end : offA m = k := by
    dsimp only [offA]
    rw [Finset.filter_true_of_mem (fun s _ => s.isLt), hxsum]
  intro a
  have hex : ∃ s : ℕ, a.val < offA (s + 1) ∧ s < m := by
    have hgo : ∀ t ≤ m, a.val < offA t → ∃ s < t, a.val < offA (s + 1) := by
      intro t; induction t with
      | zero => intro _ h; simp [offA] at h
      | succ t ih =>
        intro ht h
        by_cases hprev : a.val < offA t
        · obtain ⟨s, hs, hlt⟩ := ih (by omega) hprev
          exact ⟨s, by omega, hlt⟩
        · exact ⟨t, by omega, h⟩
    obtain ⟨s, hs, hlt⟩ := hgo m le_rfl (hoffA_end ▸ a.isLt)
    exact ⟨s, hlt, hs⟩
  let s0 := Nat.find hex
  obtain ⟨hlt_s0, hs0_lt⟩ := Nat.find_spec hex
  refine ⟨⟨s0, hs0_lt⟩, ?_, hoffA_succ ⟨s0, hs0_lt⟩ ▸ hlt_s0⟩
  by_cases hz : s0 = 0
  · simp [hz]
  · have hprev := Nat.find_min hex (show s0 - 1 < s0 by omega)
    have hsub : s0 - 1 + 1 = s0 := by omega
    rw [hsub] at hprev
    have hnot : ¬ a.val < offA s0 := fun hlt => hprev ⟨hlt, by omega⟩
    dsimp only
    dsimp only [offA] at hnot
    omega

private def indepSetPoolList (G : DigraphRep) (blks : List (List ℕ)) (act : List ℕ)
    (pairs : List (ℕ × ℕ)) (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hpairs_lt2 : ∀ q : Fin pairs.length, pairs[q].2 < blks.length)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hoffM_bound : ∀ q : Fin pairs.length,
      indepSetOffM pairs y q + y q ≤ (blks[pairs[q].2]'(hpairs_lt2 q)).length)
    (s : Fin act.length) : List (Fin G.numVertices) :=
  (List.finRange pairs.length).flatMap fun (q : Fin pairs.length) =>
    if hq : pairs[q].1 = s.val then
      have hi : pairs[q].2 < blks.length := hpairs_lt2 q
      (List.finRange (y q - x s)).map fun t =>
        let pos := indepSetOffM pairs y q + x s + t.val
        have hpos : pos < blks[pairs[q].2].length := by
          have hb := hoffM_bound q
          have hxyq := hxy_of_eq hq
          have ht := t.isLt
          omega
        ⟨blks[pairs[q].2][pos], (hprops _ hi).2.2.1 _ (List.getElem_mem hpos)⟩
    else []

private theorem indepSetPoolList_props (G : DigraphRep) (blks : List (List ℕ)) (act : List ℕ)
    (pairs : List (ℕ × ℕ)) (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hdisj : ∀ (i j : ℕ) (hi : i < blks.length) (hj : j < blks.length),
      i ≠ j → Disjoint (finsetOfNatList G.numVertices blks[i])
        (finsetOfNatList G.numVertices blks[j]))
    (hpairs_lt2 : ∀ q : Fin pairs.length, pairs[q].2 < blks.length)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hoffM_bound : ∀ q : Fin pairs.length,
      indepSetOffM pairs y q + y q ≤ (blks[pairs[q].2]'(hpairs_lt2 q)).length) :
    let poolList := indepSetPoolList G blks act pairs x y hprops hpairs_lt2 hxy_of_eq hoffM_bound
    (∀ (s : Fin act.length) (v : Fin G.numVertices), v ∈ poolList s →
      ∃ q : Fin pairs.length, pairs[q].1 = s.val ∧
        ∃ t < y q - x s,
          ∃ hpos : indepSetOffM pairs y q + (x s + t) < (blks[pairs[q].2]'(hpairs_lt2 q)).length,
            v.val = (blks[pairs[q].2]'(hpairs_lt2 q))[indepSetOffM pairs y q + (x s + t)]) ∧
    (∀ s : Fin act.length, (poolList s).Nodup) ∧
    (∀ s : Fin act.length, (poolList s).length =
      ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q - x s)) := by
  classical
  dsimp only
  have hslice_inj : ∀ {q₁ q₂ : Fin pairs.length} {p₁ p₂ : ℕ}
      (h1 : indepSetOffM pairs y q₁ + p₁ < (blks[pairs[q₁].2]'(hpairs_lt2 q₁)).length)
      (h2 : indepSetOffM pairs y q₂ + p₂ < (blks[pairs[q₂].2]'(hpairs_lt2 q₂)).length)
      (hp1 : p₁ < y q₁) (hp2 : p₂ < y q₂),
      (blks[pairs[q₁].2]'(hpairs_lt2 q₁))[indepSetOffM pairs y q₁ + p₁] =
      (blks[pairs[q₂].2]'(hpairs_lt2 q₂))[indepSetOffM pairs y q₂ + p₂] →
      q₁ = q₂ ∧ p₁ = p₂ :=
    fun h1 h2 hp1 hp2 heq =>
      indepSet_slice_inj G blks pairs y hprops hdisj hpairs_lt2 h1 h2 hp1 hp2 heq
  refine ⟨?_, ?_, ?_⟩
  · intro s v hv
    simp only [indepSetPoolList, List.mem_flatMap, List.mem_finRange, true_and] at hv
    obtain ⟨q, hvq⟩ := hv
    split_ifs at hvq with hq
    · simp only [List.mem_map, List.mem_finRange, true_and] at hvq
      obtain ⟨t, rfl⟩ := hvq
      have hb := hoffM_bound q
      have hxyq := hxy_of_eq hq
      have ht := t.isLt
      have hpos : indepSetOffM pairs y q + (x s + t.val) <
          (blks[pairs[q].2]'(hpairs_lt2 q)).length := by omega
      exact ⟨q, hq, t.val, ht, hpos, by dsimp only; congr 1; omega⟩
    · simp at hvq
  · intro s
    unfold indepSetPoolList
    rw [List.nodup_flatMap]
    refine ⟨fun q _ => ?_, ?_⟩
    · split_ifs with hq
      · refine (List.nodup_finRange (y q - x s)).map_on fun t₁ _ t₂ _ heq => ?_
        have ht1 := t₁.isLt; have ht2 := t₂.isLt
        have hxyq := hxy_of_eq hq
        have hv_eq := congrArg Fin.val heq
        dsimp only at hv_eq
        have hb := hoffM_bound q
        have ⟨_, hp⟩ := hslice_inj (q₁ := q) (q₂ := q) (p₁ := x s + t₁.val) (p₂ := x s + t₂.val)
          (by omega) (by omega) (by omega) (by omega)
          (by convert hv_eq using 2 <;> omega)
        exact Fin.ext (by omega)
      · exact List.nodup_nil
    · refine (List.nodup_finRange pairs.length).imp_of_mem fun {q₁ q₂} _ _ hne v hv1 hv2 => ?_
      dsimp only at hv1 hv2
      split_ifs at hv1 with hq1
      · split_ifs at hv2 with hq2
        · simp only [List.mem_map, List.mem_finRange, true_and] at hv1 hv2
          obtain ⟨t₁, rfl⟩ := hv1
          obtain ⟨t₂, heq⟩ := hv2
          have ht1 := t₁.isLt; have ht2 := t₂.isLt
          have hv_eq := congrArg Fin.val heq
          dsimp only at hv_eq
          have hxy1 := hxy_of_eq hq1
          have hxy2 := hxy_of_eq hq2
          have hb1 := hoffM_bound q₁
          have hb2 := hoffM_bound q₂
          have ⟨hq_eq, _⟩ := hslice_inj (q₁ := q₁) (q₂ := q₂)
            (p₁ := x s + t₁.val) (p₂ := x s + t₂.val)
            (by omega) (by omega) (by omega) (by omega)
            (by convert hv_eq.symm using 2 <;> omega)
          exact hne hq_eq
        · simp at hv2
      · simp at hv1
  · intro s
    unfold indepSetPoolList
    rw [List.length_flatMap, Finset.sum_filter]
    rw [← List.sum_ofFn
      (f := fun q : Fin pairs.length => if pairs[q].1 = s.val then y q - x s else 0)]
    congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun q _ => ?_
    split_ifs <;> simp

private def indepSetMandSet (G : DigraphRep) (blks : List (List ℕ)) (act : List ℕ)
    (pairs : List (ℕ × ℕ)) (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hpairs_lt2 : ∀ q : Fin pairs.length, pairs[q].2 < blks.length)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hoffM_bound : ∀ q : Fin pairs.length,
      indepSetOffM pairs y q + y q ≤ (blks[pairs[q].2]'(hpairs_lt2 q)).length)
    (s : Fin act.length) (r : ℕ) (hr : r < x s) : Finset (Fin G.numVertices) :=
  Finset.image (fun (q : { q : Fin pairs.length //
      q ∈ Finset.univ.filter fun q : Fin pairs.length => pairs[q].1 = s.val }) =>
    have hi : pairs[q.1].2 < blks.length := hpairs_lt2 q.1
    have hpos : indepSetOffM pairs y q.1 + r < blks[pairs[q.1].2].length := by
      have hb := hoffM_bound q.1
      have hxyq := hxy_of_eq (Finset.mem_filter.mp q.2).2
      omega
    ⟨blks[pairs[q.1].2][indepSetOffM pairs y q.1 + r],
      (hprops _ hi).2.2.1 _ (List.getElem_mem hpos)⟩)
    (Finset.univ.filter fun q : Fin pairs.length => pairs[q].1 = s.val).attach

private theorem indepSet_mand_pool_disj (G : DigraphRep) (blks : List (List ℕ)) (act : List ℕ)
    (pairs : List (ℕ × ℕ)) (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hdisj : ∀ (i j : ℕ) (hi : i < blks.length) (hj : j < blks.length),
      i ≠ j → Disjoint (finsetOfNatList G.numVertices blks[i])
        (finsetOfNatList G.numVertices blks[j]))
    (hpairs_lt2 : ∀ q : Fin pairs.length, pairs[q].2 < blks.length)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hoffM_bound : ∀ q : Fin pairs.length,
      indepSetOffM pairs y q + y q ≤ (blks[pairs[q].2]'(hpairs_lt2 q)).length)
    (s₁ s₂ : Fin act.length) (r₁ : ℕ) (hr₁ : r₁ < x s₁) (r₂ : ℕ) :
    let poolList := indepSetPoolList G blks act pairs x y hprops hpairs_lt2 hxy_of_eq hoffM_bound
    let mandSet := indepSetMandSet G blks act pairs x y hprops hpairs_lt2 hxy_of_eq hoffM_bound
    Disjoint (mandSet s₁ r₁ hr₁)
      ((Finset.univ.filter fun t : Fin (poolList s₂).length => t.val % x s₂ = r₂).image
        fun t => (poolList s₂)[t]) := by
  classical
  obtain ⟨hpool_mem, _, _⟩ :=
    indepSetPoolList_props G blks act pairs x y hprops hdisj hpairs_lt2 hxy_of_eq hoffM_bound
  dsimp only
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [indepSetMandSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ] at hv1
  obtain ⟨q₁, hq1, rfl⟩ := hv1
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
  obtain ⟨t, _, ht_eq⟩ := hv2
  obtain ⟨q₂, hq2, t₂, ht₂, hpos2, hv2_val⟩ := hpool_mem s₂ _ (ht_eq ▸ List.getElem_mem t.isLt)
  have hxy1 := hxy_of_eq hq1
  have hxy2 := hxy_of_eq hq2
  have hb1 := hoffM_bound q₁
  have ⟨hq_eq, hp_eq⟩ := indepSet_slice_inj G blks pairs y hprops hdisj hpairs_lt2
    (q₁ := q₁) (q₂ := q₂) (p₁ := r₁) (p₂ := x s₂ + t₂)
    (by omega) hpos2 (by omega) (by omega) hv2_val
  subst hq_eq
  have hs_eq : s₁ = s₂ := Fin.ext (hq1.symm.trans hq2)
  subst hs_eq; omega

private theorem indepSet_agent_diss_le (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {δ : ℕ} (blks : List (List ℕ)) (hblks : blks = computeISModularPartition G)
    (act : List ℕ) (pairs : List (ℕ × ℕ)) (hpairs : pairs = activePairsOfMasks blks.length act)
    (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hprops : ∀ (i : ℕ) (hi : i < blks.length),
      blks[i].Nodup ∧ blks[i] ≠ [] ∧ (∀ x ∈ blks[i], x < G.numVertices) ∧
        IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) ∧
        (finsetOfNatList G.numVertices blks[i]).card = blks[i].length)
    (hdisj : ∀ (i j : ℕ) (hi : i < blks.length) (hj : j < blks.length),
      i ≠ j → Disjoint (finsetOfNatList G.numVertices blks[i])
        (finsetOfNatList G.numVertices blks[j]))
    (hx1 : ∀ s : Fin act.length, 1 ≤ x s)
    (hpairs_lt : ∀ q : Fin pairs.length,
      pairs[q].1 < act.length ∧ pairs[q].2 < blks.length ∧
        bitTestNat (act.getD pairs[q].1 0) pairs[q].2 = true)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hoffM_bound : ∀ q : Fin pairs.length,
      indepSetOffM pairs y q + y q ≤ (blks[pairs[q].2]'((hpairs_lt q).2.1)).length)
    (hdiss : ∀ s : Fin act.length,
      (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) * (x s : ℤ) ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q : ℤ))
    (hact_assign : ∀ s : Fin act.length, isAssignableMask G blks act[s] = true)
    (s : Fin act.length) (r : ℕ) (hr : r < x s) :
    let poolList := indepSetPoolList G blks act pairs x y hprops
      (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
    let mandSet := indepSetMandSet G blks act pairs x y hprops
      (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
    let poolSet := (Finset.univ.filter fun t : Fin (poolList s).length => t.val % x s = r).image
      fun t => (poolList s)[t]
    G.numVertices - (dominatedSet G.toDigraph (mandSet s r hr ∪ poolSet)).card ≤ δ := by
  classical
  obtain ⟨hpool_mem, hpool_nodup, hpool_len⟩ :=
    indepSetPoolList_props G blks act pairs x y hprops hdisj (fun q => (hpairs_lt q).2.1)
      hxy_of_eq hoffM_bound
  dsimp only
  set poolList := indepSetPoolList G blks act pairs x y hprops
    (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
  set mandSet := indepSetMandSet G blks act pairs x y hprops
    (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
  set poolSet := (Finset.univ.filter fun t : Fin (poolList s).length => t.val % x s = r).image
    fun t => (poolList s)[t]
  set B : Finset (Fin G.numVertices) := mandSet s r hr ∪ poolSet
  have hsub_U : B ⊆ unionOfMask G.numVertices blks act[s] := by
    intro v hv
    rcases Finset.mem_union.mp hv with hm | hp
    · simp only [mandSet, indepSetMandSet, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_filter, Finset.mem_univ] at hm
      obtain ⟨q, hq, hv_eq⟩ := hm
      obtain ⟨_, hi, hbi⟩ := hpairs_lt q
      rw [hq, List.getD_eq_getElem _ _ s.isLt] at hbi
      have hb := hoffM_bound q
      have hxyq := hxy_of_eq hq
      have hpos : indepSetOffM pairs y q + r < (blks[pairs[q].2]'hi).length := by omega
      have hv_val : v.val = (blks[pairs[q].2]'hi)[indepSetOffM pairs y q + r]'hpos :=
        congrArg Fin.val hv_eq.symm
      rw [mem_unionOfMask]
      refine ⟨⟨pairs[q].2, hi⟩, hbi, mem_finsetOfNatList.mpr ?_⟩
      rw [hv_val]
      exact List.getElem_mem hpos
    · simp only [poolSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨t, _, hv_eq⟩ := hp
      obtain ⟨q, hq, _, _, hpos, hv_val⟩ := hpool_mem s v (hv_eq ▸ List.getElem_mem t.isLt)
      obtain ⟨_, hi, hbi⟩ := hpairs_lt q
      rw [hq, List.getD_eq_getElem _ _ s.isLt] at hbi
      exact mem_unionOfMask.mpr ⟨⟨pairs[q].2, hi⟩, hbi,
        mem_finsetOfNatList.mpr (by rw [hv_val]; exact List.getElem_mem hpos)⟩
  have hhit_U : ∀ i : Fin blks.length, bitTestNat act[s] i.val = true →
      (B ∩ finsetOfNatList G.numVertices blks[i]).Nonempty := by
    intro i hbi
    have hmem_p : (s.val, i.val) ∈ pairs := by
      rw [hpairs, activePairsOfMasks_eq]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨s.val, s.isLt, i.val, ⟨i.isLt, by rw [List.getD_eq_getElem _ _ s.isLt]; exact hbi⟩,
        rfl⟩
    obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp hmem_p
    let qf : Fin pairs.length := ⟨q, hq⟩
    have hq1 : pairs[qf].1 = s.val := congrArg Prod.fst hq_eq
    have hq2 : pairs[qf].2 = i.val := congrArg Prod.snd hq_eq
    have hxyq := hxy_of_eq hq1
    have hb := hoffM_bound qf
    have hi_q : pairs[qf].2 < blks.length := (hpairs_lt qf).2.1
    have hpos : indepSetOffM pairs y qf + r < (blks[pairs[qf].2]'hi_q).length := by omega
    let v : Fin G.numVertices :=
      ⟨(blks[pairs[qf].2]'hi_q)[indepSetOffM pairs y qf + r]'hpos,
        (hprops _ hi_q).2.2.1 _ (List.getElem_mem hpos)⟩
    refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ?_, ?_⟩⟩
    · simp only [mandSet, indepSetMandSet, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_filter, Finset.mem_univ]
      exact ⟨qf, hq1, rfl⟩
    · exact mem_finsetOfNatList.mpr (by
        have hmem : v.val ∈ blks[pairs[qf].2]'hi_q := List.getElem_mem hpos
        have hblk : blks[pairs[qf].2]'hi_q = blks[i] := by
          have h : blks.getD pairs[qf].2 [] = blks.getD i.val [] := by rw [hq2]
          rwa [List.getD_eq_getElem _ _ hi_q, List.getD_eq_getElem _ _ i.isLt] at h
        rwa [← hblk])
  have hform : G.numVertices - (dominatedSet G.toDigraph B).card =
      undomCountOfMask G blks act[s.val] + unionCardOfMask blks act[s.val] - B.card := by
    have h1 : isAssignableMask G (computeISModularPartition G) act[s] = true :=
      hblks ▸ hact_assign s
    have h2 : B ⊆ unionOfMask G.numVertices (computeISModularPartition G) act[s] :=
      hblks ▸ hsub_U
    have h3 : ∀ i : Fin (computeISModularPartition G).length, bitTestNat act[s] i.val = true →
        (B ∩ finsetOfNatList G.numVertices (computeISModularPartition G)[i]).Nonempty := by
      subst hblks; exact hhit_U
    have ⟨hf, _⟩ := dissatisfaction_of_sAgent G hDAG h1 h2 h3
    rw [← hblks] at hf
    exact hf
  have hmand_card : (mandSet s r hr).card =
      (Finset.univ.filter fun q : Fin pairs.length => pairs[q].1 = s.val).card := by
    dsimp only [mandSet, indepSetMandSet]
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro q₁ q₂ heq
    have hq1 := (Finset.mem_filter.mp q₁.2).2
    have hq2 := (Finset.mem_filter.mp q₂.2).2
    have hxy1 := hxy_of_eq hq1
    have hxy2 := hxy_of_eq hq2
    have hb1 := hoffM_bound q₁.1
    have hb2 := hoffM_bound q₂.1
    have ⟨hq_eq, _⟩ := indepSet_slice_inj G blks pairs y hprops hdisj
      (fun q => (hpairs_lt q).2.1) (q₁ := q₁.1) (q₂ := q₂.1) (p₁ := r) (p₂ := r)
      (by omega) (by omega) (by omega) (by omega) (congrArg Fin.val heq)
    exact Subtype.ext hq_eq
  have hpool_card : (poolList s).length / x s ≤ poolSet.card := by
    dsimp only [poolSet]
    have hinj : Function.Injective (fun t : Fin (poolList s).length => (poolList s)[t]) :=
      fun t₁ t₂ h => List.nodup_iff_injective_getElem.mp (hpool_nodup s) h
    rw [Finset.card_image_of_injective _ hinj]
    exact div_le_card_mod_bucket (hx1 s) ⟨r, hr⟩
  set Qs := Finset.univ.filter fun q : Fin pairs.length => pairs[q].1 = s.val
  have hsum_y : Qs.card * x s + (poolList s).length = ∑ q ∈ Qs, y q := by
    rw [hpool_len s]
    calc Qs.card * x s + ∑ q ∈ Qs, (y q - x s)
        = (∑ _q ∈ Qs, x s) + ∑ q ∈ Qs, (y q - x s) := by simp
      _ = ∑ q ∈ Qs, (x s + (y q - x s)) := (Finset.sum_add_distrib).symm
      _ = ∑ q ∈ Qs, y q := Finset.sum_congr rfl fun q hq => by
          have hxyq := hxy_of_eq (Finset.mem_filter.mp hq).2
          omega
  have hbundle_ge : (∑ q ∈ Qs, y q) / x s ≤ B.card := by
    have hdisj_mp := indepSet_mand_pool_disj G blks act pairs x y hprops hdisj
      (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound s s r hr r
    have hcard_b : B.card = (mandSet s r hr).card + poolSet.card :=
      Finset.card_union_of_disjoint hdisj_mp
    rw [hcard_b, hmand_card, ← hsum_y, mul_comm Qs.card (x s), Nat.mul_add_div (hx1 s)]
    exact Nat.add_le_add_left hpool_card Qs.card
  have hdiss_s := hdiss s
  rw [List.getD_eq_getElem _ _ s.isLt] at hdiss_s
  set A := undomCountOfMask G blks act[s.val] + unionCardOfMask blks act[s.val]
  have hA_le : A ≤ δ + (∑ q ∈ Qs, y q) / x s := by
    by_cases hAd : A ≤ δ
    · exact Nat.le_add_right_of_le hAd
    · have hmul : (A - δ) * x s ≤ ∑ q ∈ Qs, y q := by
        have hsub_z : ((A - δ : ℕ) : ℤ) = (A : ℤ) - (δ : ℤ) := by omega
        have : (((A - δ) * x s : ℕ) : ℤ) ≤ ((∑ q ∈ Qs, y q : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hsub_z, Nat.cast_sum]
          exact hdiss_s
        exact_mod_cast this
      have hdiv := (Nat.le_div_iff_mul_le (hx1 s)).mpr hmul
      omega
  dsimp only [A] at hA_le
  rw [hform]
  omega

private theorem minMaxFeasible_of_indepSetILP_data (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {k δ : ℕ} (blks : List (List ℕ)) (hblks : blks = computeISModularPartition G)
    (act : List ℕ) (pairs : List (ℕ × ℕ)) (hpairs : pairs = activePairsOfMasks blks.length act)
    (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ)
    (hx1 : ∀ s : Fin act.length, 1 ≤ x s)
    (hxsum : ∑ s : Fin act.length, x s = k)
    (hcap : ∀ i : Fin blks.length,
      ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = i.val), y q ≤
        (blks.getD i.val []).length)
    (hpairs_lt : ∀ q : Fin pairs.length,
      pairs[q].1 < act.length ∧ pairs[q].2 < blks.length ∧
        bitTestNat (act.getD pairs[q].1 0) pairs[q].2 = true)
    (hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length}, pairs[q].1 = s.val → x s ≤ y q)
    (hdiss : ∀ s : Fin act.length,
      (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) * (x s : ℤ) ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q : ℤ))
    (hact_assign : ∀ s : Fin act.length, isAssignableMask G blks act[s] = true) :
    MinMaxFeasible G.toDigraph k δ := by
  classical
  obtain ⟨hprops, hdisj, _⟩ := block_props_of_dag G hDAG
  rw [← hblks] at hprops hdisj
  let offA (s : ℕ) : ℕ :=
    ∑ s' ∈ Finset.univ.filter (fun s' : Fin act.length => s'.val < s), x s'
  have hagent_loc : ∀ a : Fin k, ∃ s : Fin act.length, offA s.val ≤ a.val ∧
      a.val < offA s.val + x s := indepSet_agent_loc x hxsum
  let offM : Fin pairs.length → ℕ := indepSetOffM pairs y
  have hoffM_bound : ∀ q : Fin pairs.length,
      offM q + y q ≤ (blks[pairs[q].2]'((hpairs_lt q).2.1)).length := by
    intro q
    have hi := (hpairs_lt q).2.1
    have hsub : insert q (Finset.univ.filter fun q' : Fin pairs.length =>
        pairs[q'].2 = pairs[q].2 ∧ q'.val < q.val) ⊆
        Finset.univ.filter (fun q' : Fin pairs.length => pairs[q'].2 = pairs[q].2) := by
      intro q' hq'
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      rcases hq' with rfl | ⟨heq, _⟩
      · rfl
      · exact heq
    have hsum := Finset.sum_le_sum_of_subset (f := y) hsub
    rw [Finset.sum_insert (by simp), add_comm] at hsum
    have hcap_i : ∑ q' ∈ Finset.univ.filter (fun q' : Fin pairs.length =>
        pairs[q'].2 = pairs[q].2), y q' ≤ (blks.getD pairs[q].2 []).length :=
      hcap ⟨pairs[q].2, hi⟩
    rw [List.getD_eq_getElem _ _ hi] at hcap_i
    exact le_trans hsum hcap_i
  let poolList : Fin act.length → List (Fin G.numVertices) :=
    indepSetPoolList G blks act pairs x y hprops (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
  let mandSet : (s : Fin act.length) → (r : ℕ) → r < x s → Finset (Fin G.numVertices) :=
    indepSetMandSet G blks act pairs x y hprops (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
  let poolSet (s : Fin act.length) (r : ℕ) : Finset (Fin G.numVertices) :=
    (Finset.univ.filter fun t : Fin (poolList s).length => t.val % x s = r).image
      fun t => (poolList s)[t]
  have hslice_inj : ∀ {q₁ q₂ : Fin pairs.length} {p₁ p₂ : ℕ}
      (h1 : offM q₁ + p₁ < (blks[pairs[q₁].2]'((hpairs_lt q₁).2.1)).length)
      (h2 : offM q₂ + p₂ < (blks[pairs[q₂].2]'((hpairs_lt q₂).2.1)).length)
      (hp1 : p₁ < y q₁) (hp2 : p₂ < y q₂),
      (blks[pairs[q₁].2]'((hpairs_lt q₁).2.1))[offM q₁ + p₁] =
      (blks[pairs[q₂].2]'((hpairs_lt q₂).2.1))[offM q₂ + p₂] →
      q₁ = q₂ ∧ p₁ = p₂ :=
    fun h1 h2 hp1 hp2 heq =>
      indepSet_slice_inj G blks pairs y hprops hdisj (fun q => (hpairs_lt q).2.1) h1 h2 hp1 hp2 heq
  obtain ⟨hpool_mem, hpool_nodup, _⟩ :=
    indepSetPoolList_props G blks act pairs x y hprops hdisj (fun q => (hpairs_lt q).2.1)
      hxy_of_eq hoffM_bound
  choose agentS hagentS_lo hagentS_hi using hagent_loc
  have hagent_unique : ∀ a₁ a₂ : Fin k, agentS a₁ = agentS a₂ →
      a₁.val - offA (agentS a₁).val = a₂.val - offA (agentS a₂).val → a₁ = a₂ := by
    intro a₁ a₂ hs hr
    have hlo1 := hagentS_lo a₁; have hlo2 := hagentS_lo a₂
    rw [hs] at hlo1 hr
    exact Fin.ext (by omega)
  let bundleOf (a : Fin k) : Finset (Fin G.numVertices) :=
    mandSet (agentS a) (a.val - offA (agentS a).val)
      (by have := hagentS_lo a; have := hagentS_hi a; omega) ∪
    poolSet (agentS a) (a.val - offA (agentS a).val)
  have hmand_pool_disj : ∀ (s₁ s₂ : Fin act.length) (r₁ : ℕ) (hr₁ : r₁ < x s₁) (r₂ : ℕ),
      Disjoint (mandSet s₁ r₁ hr₁) (poolSet s₂ r₂) :=
    indepSet_mand_pool_disj G blks act pairs x y hprops hdisj
      (fun q => (hpairs_lt q).2.1) hxy_of_eq hoffM_bound
  have hdisj_alloc : ∀ a₁ a₂ : Fin k, a₁ ≠ a₂ → Disjoint (bundleOf a₁) (bundleOf a₂) := by
    intro a₁ a₂ hne
    dsimp only [bundleOf]
    have hr₁ : a₁.val - offA (agentS a₁).val < x (agentS a₁) := by
      have := hagentS_lo a₁; have := hagentS_hi a₁; omega
    have hr₂ : a₂.val - offA (agentS a₂).val < x (agentS a₂) := by
      have := hagentS_lo a₂; have := hagentS_hi a₂; omega
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_,
      hmand_pool_disj _ _ _ hr₁ _⟩, Finset.disjoint_union_right.mpr ⟨
      (hmand_pool_disj _ _ _ hr₂ _).symm, ?_⟩⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [mandSet, indepSetMandSet, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_filter, Finset.mem_univ] at hv1 hv2
      obtain ⟨q₁, hq1, rfl⟩ := hv1
      obtain ⟨q₂, hq2, heq⟩ := hv2
      have hxy1 := hxy_of_eq hq1
      have hxy2 := hxy_of_eq hq2
      have hb1 := hoffM_bound q₁
      have hb2 := hoffM_bound q₂
      have ⟨hq_eq, hr_eq⟩ := hslice_inj (q₁ := q₁) (q₂ := q₂)
        (p₁ := a₁.val - offA (agentS a₁).val) (p₂ := a₂.val - offA (agentS a₂).val)
        (by omega) (by omega) (by omega) (by omega) (congrArg Fin.val heq).symm
      subst hq_eq
      exact hne (hagent_unique a₁ a₂ (Fin.ext (hq1.symm.trans hq2)) hr_eq)
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [poolSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv1 hv2
      obtain ⟨t₁, ht1_mod, rfl⟩ := hv1
      obtain ⟨t₂, ht2_mod, ht_eq⟩ := hv2
      by_cases hs : agentS a₁ = agentS a₂
      · have ht_val : t₁.val = t₂.val :=
          nodup_getElem_val_eq (congrArg poolList hs) (hpool_nodup (agentS a₁)) ht_eq.symm
        rw [← ht_val, ← hs] at ht2_mod
        exact hne (hagent_unique a₁ a₂ hs (by rw [← hs]; exact ht1_mod.symm.trans ht2_mod))
      · obtain ⟨q₁, hq1, p₁, hp1, hpos1, hv1_val⟩ :=
          hpool_mem (agentS a₁) _ (List.getElem_mem t₁.isLt)
        obtain ⟨q₂, hq2, p₂, hp2, hpos2, hv2_val⟩ :=
          hpool_mem (agentS a₂) _ (ht_eq ▸ List.getElem_mem t₂.isLt)
        have hxy1 := hxy_of_eq hq1
        have hxy2 := hxy_of_eq hq2
        have ⟨hq_eq, _⟩ := hslice_inj (q₁ := q₁) (q₂ := q₂)
          (p₁ := x (agentS a₁) + p₁) (p₂ := x (agentS a₂) + p₂) hpos1 hpos2 (by omega) (by omega)
          (hv1_val.symm.trans hv2_val)
        subst hq_eq
        exact hs (Fin.ext (hq1.symm.trans hq2))
  rw [minMaxFeasible_iff]
  refine ⟨⟨bundleOf, hdisj_alloc⟩, fun a => ?_⟩
  rw [dissatisfaction_eq_card_sub_satisfaction, satisfaction_eq_card_dominatedSet, Fintype.card_fin]
  exact indepSet_agent_diss_le G hDAG blks hblks act pairs hpairs x y hprops hdisj hx1 hpairs_lt
    hxy_of_eq hoffM_bound hdiss hact_assign (agentS a) (a.val - offA (agentS a).val)
    (by have := hagentS_lo a; have := hagentS_hi a; omega)

private theorem minMaxFeasible_of_exists_indepSetILP (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {k δ : ℕ}
    (hex : ∃ subMask < 2 ^ (assignableMasks G (computeISModularPartition G)
        (2 ^ (computeISModularPartition G).length)).length,
      subMask ≠ 0 ∧
      ILPFeasible (buildIndepSetILP G k δ (computeISModularPartition G)
        (assignableMasks G (computeISModularPartition G)
          (2 ^ (computeISModularPartition G).length)) subMask)) :
    MinMaxFeasible G.toDigraph k δ := by
  classical
  set blks := computeISModularPartition G
  set d := blks.length
  set assigns := assignableMasks G blks (2 ^ d)
  have hassigns_mem : ∀ m, m ∈ assigns ↔ m < 2 ^ d ∧ isAssignableMask G blks m = true := by
    intro m
    rw [show assigns = assignableMasks G blks (2 ^ d) from rfl, assignableMasks_eq]
    simp
  obtain ⟨subMask, _, _, hilp⟩ := hex
  rw [ilpFeasible_buildIndepSetILP_iff] at hilp
  set act := activeMasksOfSubMask assigns subMask
  set pairs := activePairsOfMasks d act
  change ∃ (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ),
    (∀ s : Fin act.length, 1 ≤ x s) ∧
    (∑ s : Fin act.length, x s = k) ∧
    (∀ i : Fin blks.length,
      ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = i.val), y q ≤
        (blks.getD i.val []).length) ∧
    (∀ q : Fin pairs.length,
      x ⟨pairs[q].1, (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1⟩ ≤ y q) ∧
    (∀ s : Fin act.length,
      (((undomCountOfMask G blks (act.getD s.val 0) +
          unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) * (x s : ℤ) ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q : ℤ))
    at hilp
  obtain ⟨x, y, hx1, hxsum, hcap, hxy, hdiss⟩ := hilp
  have hpairs_lt : ∀ q : Fin pairs.length,
      pairs[q].1 < act.length ∧ pairs[q].2 < blks.length ∧
        bitTestNat (act.getD pairs[q].1 0) pairs[q].2 = true := fun q =>
    activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)
  have hxy_of_eq : ∀ {q : Fin pairs.length} {s : Fin act.length},
      pairs[q].1 = s.val → x s ≤ y q := by
    intro q s hq
    have hfeq : (⟨pairs[q].1, (activePairsOfMasks_mem_lt
        (List.getElem_mem q.isLt)).1⟩ : Fin act.length) = s := Fin.ext hq
    simpa [hfeq] using hxy q
  have hact_assign : ∀ s : Fin act.length, isAssignableMask G blks act[s] = true := by
    intro s
    have hm : ∃ idx < assigns.length, bitTestNat subMask idx = true ∧
        assigns.getD idx 0 = act[s] := by
      have h1 : act[s] ∈ act := List.getElem_mem s.isLt
      generalize act[s] = m at h1 ⊢
      rw [show act = activeMasksOfSubMask assigns subMask from rfl, activeMasksOfSubMask_eq] at h1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h1
      obtain ⟨idx, ⟨hidx, hbit⟩, heq⟩ := h1
      exact ⟨idx, hidx, hbit, heq⟩
    obtain ⟨idx, hidx, _, heq⟩ := hm
    rw [← heq, List.getD_eq_getElem _ _ hidx]
    exact ((hassigns_mem _).mp (List.getElem_mem hidx)).2
  exact minMaxFeasible_of_indepSetILP_data G hDAG blks rfl act pairs rfl x y hx1 hxsum hcap
    hpairs_lt hxy_of_eq hdiss hact_assign

/-- Main combinatorial equivalence of Theorem 11 (`main.tex:945–992`): for a finite DAG `G` and
`1 ≤ k ≤ |V(G)|`, `MinMaxFeasible G.toDigraph k δ` holds iff there exists a nonempty guess
`subMask < 2 ^ assigns.length` whose ILP `buildIndepSetILP` is integer-feasible. -/
theorem minMaxFeasible_iff_exists_indepSetILP (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {k δ : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ G.numVertices) :
    MinMaxFeasible G.toDigraph k δ ↔
      ∃ subMask < 2 ^ (assignableMasks G (computeISModularPartition G)
          (2 ^ (computeISModularPartition G).length)).length,
        subMask ≠ 0 ∧
        ILPFeasible (buildIndepSetILP G k δ (computeISModularPartition G)
          (assignableMasks G (computeISModularPartition G)
            (2 ^ (computeISModularPartition G).length)) subMask) :=
  ⟨exists_indepSetILP_of_minMaxFeasible G hDAG hk1 hkn,
    minMaxFeasible_of_exists_indepSetILP G hDAG⟩

end CombinatorialEquiv

/-! ### Tower Budget Bounds and Budgeted Decider Correctness -/

private theorem tower_three_ge_linear (d : ℕ) (hd : 1 ≤ d) : 2 * d + 5 ≤ tower 3 d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h1 : 1 ≤ d
    · have hih := ih h1
      have hstep : 2 * tower 3 d ≤ tower 3 (d + 1) := by
        rw [tower_succ 2 (d + 1), tower_succ 2 d]
        have hlt : tower 2 d + 1 ≤ tower 2 (d + 1) := by
          rw [tower_succ 1 (d + 1), tower_succ 1 d]
          have h1' : tower 1 d + 1 ≤ tower 1 (d + 1) := by
            rw [tower_succ 0 (d + 1), tower_succ 0 d, tower_zero, tower_zero, pow_succ]
            have := Nat.one_le_two_pow (n := d)
            omega
          have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1'
          rw [pow_succ] at hpow
          have := Nat.one_le_two_pow (n := tower 1 d)
          omega
        calc 2 * 2 ^ tower 2 d = 2 ^ (tower 2 d + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ tower 2 (d + 1) := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have hd0 : d = 0 := by omega
      subst hd0
      simp [tower_succ, tower_zero]

private theorem indepSetILP_budget_le_tower (G : DigraphRep) (k δ : ℕ) (blks : List (List ℕ))
    (assigns : List ℕ) (subMask : ℕ) (hd1 : 1 ≤ blks.length)
    (hass : assigns.length ≤ 2 ^ blks.length) :
    lenstraBudget (buildIndepSetILP G k δ blks assigns subMask).numVars
      (buildIndepSetILP G k δ blks assigns subMask).rows.length ≤ tower 7 blks.length := by
  set d := blks.length
  set act := activeMasksOfSubMask assigns subMask
  set pairs := activePairsOfMasks d act
  set sys := buildIndepSetILP G k δ blks assigns subMask
  have hact_le : act.length ≤ 2 ^ d := by
    dsimp only [act]
    rw [activeMasksOfSubMask_eq, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simpa using hass)
  have hpairs_le : pairs.length ≤ d * 2 ^ d := by
    have h1 := activePairsOfMasks_length_le d act
    calc pairs.length ≤ act.length * d := h1
      _ ≤ 2 ^ d * d := Nat.mul_le_mul_right d hact_le
      _ = d * 2 ^ d := mul_comm _ _
  have hp_le : sys.numVars ≤ (d + 1) * 2 ^ d := by
    change act.length + pairs.length ≤ (d + 1) * 2 ^ d
    have : (d + 1) * 2 ^ d = 2 ^ d + d * 2 ^ d := by ring
    omega
  have hm_eq : sys.rows.length = 3 * act.length + 3 * pairs.length + d + 2 :=
    buildIndepSetILP_rows_length G k δ blks assigns subMask
  have hN_le : sys.numVars + sys.rows.length + 20 ≤ tower 4 d := by
    have hd_pow : d + 1 ≤ 2 ^ d := by
      have : d < 2 ^ d := Nat.lt_two_pow_self
      omega
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h4 : (d + 1) * 2 ^ d ≤ 2 ^ (2 * d) := by
      calc (d + 1) * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ hd_pow
        _ = 2 ^ (2 * d) := by rw [← pow_add]; congr 1; omega
    have h2d : 1 ≤ 2 ^ (2 * d) := Nat.one_le_two_pow
    have hN1 : sys.numVars + sys.rows.length + 20 ≤ 32 * 2 ^ (2 * d) := by
      have hp_eq : sys.numVars = act.length + pairs.length := rfl
      have hsum : act.length + pairs.length ≤ (d + 1) * 2 ^ d := hp_le
      have : d ≤ 2 ^ (2 * d) := by
        calc d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h32 : 32 * 2 ^ (2 * d) = 2 ^ (2 * d + 5) := by
      rw [pow_add]; norm_num; ring
    rw [h32] at hN1
    rw [tower_succ 3 d]
    exact le_trans hN1 (Nat.pow_le_pow_right (by omega) (tower_three_ge_linear d hd1))
  have ht7 : tower 3 (tower 4 d) = tower 7 d := by
    simp [tower_succ, tower_zero]
  exact le_trans (lenstraBudget_le_tower sys.numVars sys.rows.length)
    (ht7 ▸ tower_mono 3 hN_le)

private theorem tower_le_tower_of_le {r s n : ℕ} (h : r ≤ s) : tower r n ≤ tower s n := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact le_trans ih (by rw [tower_succ]; exact Nat.le_of_lt Nat.lt_two_pow_self)

/-- Exact correctness of `fptIndepSetDecider` whenever `budget = tower 7 (isModuleParam inst)`. -/
theorem mem_minMaxProblem_iff_fptIndepSetDecider (inst : MinMaxInstance) :
    inst ∈ MinMaxProblem ↔ fptIndepSetDecider (inst, tower 7 (isModuleParam inst)) = true := by
  rcases inst with ⟨G, k, δ⟩
  rw [fptIndepSetDecider_eq]
  dsimp only
  set budget := tower 7 (isModuleParam ⟨G, k, δ⟩)
  by_cases hdag : G.isDAGBool = true
  · have hDAG : IsDAG G.toDigraph := G.isDAGBool_eq_true_iff.mp hdag
    simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · simp only [hk0, decide_true, ↓reduceIte, iff_true, mem_minMaxProblem_iff]
      exact ⟨hDAG, minMaxFeasible_iff.mpr ⟨Allocation.empty _ 0, fun i => Fin.elim0 i⟩⟩
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : G.numVertices < k
      · simp only [hkn, decide_true, ↓reduceIte, decide_eq_true_eq, mem_minMaxProblem_iff, hDAG,
          true_and]
        have hlt : Fintype.card (Fin G.numVertices) < k := by simpa using hkn
        simpa [Fintype.card_fin] using minMaxFeasible_iff_of_gt_card G.toDigraph hlt (d := δ)
      · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hk_le : k ≤ G.numVertices := by omega
        have hk1 : 1 ≤ k := by omega
        set blks := computeISModularPartition G
        set d := blks.length
        have hpar : isModuleParam ⟨G, k, δ⟩ = d := by
          simp [isModuleParam_eq, hdag, d, blks]
        have hd1 : 1 ≤ d := by
          obtain ⟨_, _, hcov⟩ := block_props_of_dag G hDAG
          obtain ⟨i, hi, _⟩ := hcov ⟨0, by omega⟩
          have hi' : i < d := hi
          omega
        have hpow_le : ∀ r ≤ 7, tower r d ≤ budget := fun r hr => by
          change tower r d ≤ tower 7 (isModuleParam ⟨G, k, δ⟩)
          rw [hpar]
          exact tower_le_tower_of_le hr
        have hcap1 : capTwoPow budget d = 2 ^ d :=
          capTwoPow_eq_two_pow
            (by rw [← tower_zero d, ← tower_succ 0 d]; exact hpow_le 1 (by omega))
        set assigns := assignableMasks G blks (2 ^ d)
        have hass_le : assigns.length ≤ 2 ^ d := by
          dsimp only [assigns]
          rw [assignableMasks_eq]
          exact le_trans (List.length_filter_le _ _) (by simp)
        have hcap2 : capTwoPow budget assigns.length = 2 ^ assigns.length := by
          refine capTwoPow_eq_two_pow ?_
          have h2a : 2 ^ assigns.length ≤ tower 2 d := by
            rw [tower_succ 1 d, tower_succ 0 d, tower_zero]
            exact Nat.pow_le_pow_right (by omega) hass_le
          exact le_trans h2a (hpow_le 2 (by omega))
        have hδ_iff : MinMaxFeasible G.toDigraph k δ ↔
            MinMaxFeasible G.toDigraph k (min G.numVertices δ) := by
          by_cases hδn : δ ≤ G.numVertices
          · rw [min_eq_right hδn]
          · rw [min_eq_left (by omega)]
            constructor <;> intro _
            · exact minMaxFeasible_of_card_le G.toDigraph k (by simp)
            · exact minMaxFeasible_of_card_le G.toDigraph k (by simp; omega)
        rw [mem_minMaxProblem_iff, hδ_iff, min_eq_right hk_le]
        simp only [hDAG, true_and]
        rw [hcap1]
        change MinMaxFeasible G.toDigraph k (min G.numVertices δ) ↔
          ((List.range (capTwoPow budget assigns.length)).any fun subMask =>
            !(subMask == 0) &&
              lenstraDecider (buildIndepSetILP G k (min G.numVertices δ) blks assigns subMask,
                budget)) = true
        rw [hcap2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne]
        rw [minMaxFeasible_iff_exists_indepSetILP G hDAG hk1 hk_le]
        refine exists_congr fun subMask => and_congr_right fun _ => and_congr_right fun _ => ?_
        have hbud : lenstraBudget
            (buildIndepSetILP G k (min G.numVertices δ) blks assigns subMask).numVars
            (buildIndepSetILP G k (min G.numVertices δ) blks assigns subMask).rows.length ≤
            budget := by
          have h1 := indepSetILP_budget_le_tower G k (min G.numVertices δ) blks assigns subMask
            hd1 hass_le
          simpa [budget, hpar] using h1
        exact ilpFeasible_iff_lenstraDecider
          (isBoundedLP_buildIndepSetILP G k (min G.numVertices δ) blks assigns subMask) hbud
  · have hnotDAG : ¬ IsDAG G.toDigraph := fun h => hdag (G.isDAGBool_eq_true_iff.mpr h)
    have hf : G.isDAGBool = false := Bool.eq_false_iff.mpr hdag
    simp [hf, mem_minMaxProblem_iff, hnotDAG]

end

end Papers.arxiv_2312_01804
