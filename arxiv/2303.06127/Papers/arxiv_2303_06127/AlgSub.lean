module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06127.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Algorithm 1, Irrevocability, and `2k` Upper Bound

Formalization of Section 3.1 (positive results and irrevocability) of
Allan Borodin and Christodoulos Karavasilis, *Any-Order Online Interval Selection*
(`arXiv:2303.06127`, `main.tex:193-330`):

- Algorithm 1 (`alg:SUB`, `main.tex:195-213`): subsumption-based greedy algorithm `algSub`.
- Lemma `lem:need-rev` (`main.tex:215-221`): unboundedness of irrevocable decisions with `2`
  distinct lengths (`lemma_need_rev_ratio`, `lemma_need_rev`).
- Proposition `prop:direct` (`main.tex:276-281`): at most `2` direct charges per accepted interval
  (`prop_direct`).
- Proposition `prop:transfer` (`main.tex:282-287`): at most `2k - 2` (and `2d`) transfer charges
  per accepted interval (`prop_transfer`, `prop_transfer_nestingDepth`).
- Theorem `theo:pos-2k` (`main.tex:262-290`): `2k`-competitiveness (and `2(d+1)`-competitiveness)
  of Algorithm 1 (`theorem_pos_2d_plus_1`, `theorem_pos_2k`).
- Tight `k = 2` example from Figure `fig:4-tight` (`main.tex:289, 292-330`, `algSub_tight_k2`).
-/

public section

namespace Papers.arxiv_2303_06127

/-! ### Algorithm 1 (`alg:SUB`) -/

/-- Algorithm 1 (`alg:SUB`, `main.tex:195-213`): a deterministic memoryless algorithm that accepts
a newly arrived interval `I` iff it conflicts with no interval in `S` or is properly contained in
an interval currently in `S`. -/
public noncomputable def algSub : DetMemAlg where
  accept := fun I S ↦ by
    classical
    exact decide ((∀ J ∈ S, ¬ J.Conflicts I) ∨ (∃ J ∈ S, J.ProperSubsumes I))

/-- If `I` is properly contained in `J ∈ S` and `S` is feasible, then `J` is the unique interval
in `S` conflicting with `I`. -/
public theorem eq_of_properSubsumes_of_conflicts {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    {I J K : HalfOpenInterval} (hJ : J ∈ S) (hK : K ∈ S)
    (hsub : J.ProperSubsumes I) (hconf : K.Conflicts I) : K = J := by
  by_contra hne
  have hKJ : K.Conflicts J := by
    rw [HalfOpenInterval.conflicts_iff] at hconf ⊢
    have hsub' := (HalfOpenInterval.subsumes_iff J I).mp hsub.subsumes
    exact ⟨lt_of_lt_of_le hconf.1 hsub'.2, lt_of_le_of_lt hsub'.1 hconf.2⟩
  exact hS.not_conflicts hK hJ hne hKJ

/-- Case 1a of Algorithm 1: when `I` conflicts with no interval in `S`, `I` is added to `S`. -/
public theorem algSub_step_of_no_conflict {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (h : ∀ J ∈ S, ¬ J.Conflicts I) :
    algSub.step S I = takeInterval S I := by
  classical
  apply DetMemAlg.step_of_accept_true
  unfold algSub
  simp only [decide_eq_true_eq]
  exact Or.inl h

/-- Case 1b of Algorithm 1: when `J ∈ S` properly subsumes `I`, `I` replaces `J` in `S`. -/
public theorem algSub_step_of_properSubsumes {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    {I J : HalfOpenInterval} (hJ : J ∈ S) (hsub : J.ProperSubsumes I) :
    ∀ K, K ∈ algSub.step S I ↔ K = I ∨ (K ∈ S ∧ K ≠ J) := by
  classical
  have hacc : algSub.accept I S = true := by
    unfold algSub
    simp only [decide_eq_true_eq]
    exact Or.inr ⟨J, hJ, hsub⟩
  intro K
  rw [DetMemAlg.step_of_accept_true algSub hacc, mem_takeInterval_iff]
  constructor
  · rintro (rfl | ⟨hKS, hnc⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hKS, ?_⟩
      rintro rfl
      exact hnc hsub.conflicts
  · rintro (rfl | ⟨hKS, hne⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hKS, ?_⟩
      intro hconf
      exact hne (eq_of_properSubsumes_of_conflicts hS hJ hKS hsub hconf)

/-- Reject case of Algorithm 1: when `I` conflicts with `S` and is not properly subsumed by any
interval in `S`, `I` is discarded. -/
public theorem algSub_step_of_reject {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (hconf : ∃ J ∈ S, J.Conflicts I) (hnsub : ∀ J ∈ S, ¬ J.ProperSubsumes I) :
    algSub.step S I = S := by
  classical
  apply DetMemAlg.step_of_accept_false
  unfold algSub
  have hfalse : ¬ ((∀ J ∈ S, ¬ J.Conflicts I) ∨ (∃ J ∈ S, J.ProperSubsumes I)) := by
    rintro (h1 | ⟨J, hJ, hsub⟩)
    · rcases hconf with ⟨J, hJ, hc⟩
      exact h1 J hJ hc
    · exact hnsub J hJ hsub
  simp [hfalse]

/-! ### Lemma `lem:need-rev`: Irrevocable Decisions Are Unbounded -/

private def longInterval (K j : ℕ) (hK : 2 ≤ K) : HalfOpenInterval where
  start := (j * K : ℝ)
  finish := ((j + 1) * K : ℝ)
  start_lt_finish := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    nlinarith

private def unitIntervalAt (K j r : ℕ) : HalfOpenInterval where
  start := (j * K + r : ℝ)
  finish := (j * K + r + 1 : ℝ)
  start_lt_finish := by linarith

private theorem longInterval_length (K j : ℕ) (hK : 2 ≤ K) :
    (longInterval K j hK).length = (K : ℝ) := by
  rw [HalfOpenInterval.length_eq]
  unfold longInterval
  ring

private theorem unitIntervalAt_length (K j r : ℕ) :
    (unitIntervalAt K j r).length = 1 := by
  rw [HalfOpenInterval.length_eq]
  unfold unitIntervalAt
  ring

private theorem longInterval_disjoint {K i j : ℕ} (hK : 2 ≤ K) (hne : i ≠ j) :
    ¬ (longInterval K i hK).Conflicts (longInterval K j hK) := by
  rw [HalfOpenInterval.not_conflicts_iff]
  unfold longInterval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h1 : i + 1 ≤ j := hlt
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1r : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr h1
    push_cast at h1r ⊢
    nlinarith
  · right
    have h1 : j + 1 ≤ i := hgt
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1r : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr h1
    push_cast at h1r ⊢
    nlinarith

private theorem unitIntervalAt_disjoint {K j r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    ¬ (unitIntervalAt K j r₁).Conflicts (unitIntervalAt K j r₂) := by
  rw [HalfOpenInterval.not_conflicts_iff]
  unfold unitIntervalAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h1 : ((r₁ + 1 : ℕ) : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hlt
    push_cast at h1
    linarith
  · right
    have h1 : ((r₂ + 1 : ℕ) : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.mpr hgt
    push_cast at h1
    linarith

private theorem unitIntervalAt_conflicts_long {K j r : ℕ} (hK : 2 ≤ K) (hr : r < K) :
    (unitIntervalAt K j r).Conflicts (longInterval K j hK) := by
  rw [HalfOpenInterval.conflicts_iff]
  unfold unitIntervalAt longInterval
  have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hr
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  push_cast at hr1 ⊢
  constructor <;> nlinarith

/-- Quantitative form of Lemma `lem:need-rev` (`main.tex:215-221`): for any irrevocable
deterministic algorithm `A` and any integer `K ≥ 2`, there exists an instance with `2` distinct
lengths such that `K * |ALG| ≤ OPT` and `OPT > 0`. -/
public theorem lemma_need_rev_ratio (A : IrrevocableDetAlg) (K : ℕ) (hK : 2 ≤ K) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 2 ∧
      (K : ℝ) * ((A.run inst).card : ℝ) ≤ (optSize inst : ℝ) ∧
      0 < optSize inst := by
  classical
  let pref : ℕ → List HalfOpenInterval :=
    fun m ↦ (List.range m).map (fun j ↦ longInterval K j hK)
  by_cases haccept : ∃ m < K, (A.run (pref (m + 1))).Nonempty
  · let m₀ := Nat.find haccept
    have hm₀_lt : m₀ < K := (Nat.find_spec haccept).1
    have hm₀_ne : (A.run (pref (m₀ + 1))).Nonempty := (Nat.find_spec haccept).2
    have hprev_empty : A.run (pref m₀) = ∅ := by
      by_cases hm₀0 : m₀ = 0
      · simp [hm₀0, pref]
      · have hnot := Nat.find_min haccept (by omega : m₀ - 1 < m₀)
        have hlt : m₀ - 1 < K := by omega
        have hnotne : ¬ (A.run (pref (m₀ - 1 + 1))).Nonempty := fun h ↦ hnot ⟨hlt, h⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m₀)] at hnotne
        exact Finset.not_nonempty_iff_eq_empty.mp hnotne
    have hpref_succ : pref (m₀ + 1) = pref m₀ ++ [longInterval K m₀ hK] := by
      simp [pref, List.range_succ]
    have hstate_eq : A.run (pref (m₀ + 1)) = {longInterval K m₀ hK} := by
      have hsub : ∀ J ∈ A.run (pref (m₀ + 1)), J = longInterval K m₀ hK := by
        intro J hJ
        rw [hpref_succ, DetAlg.run_append, hprev_empty, DetAlg.runFrom_cons,
          DetAlg.runFrom_nil] at hJ
        rcases A.step_subset (pref m₀) ∅ (longInterval K m₀ hK) isFeasible_empty J hJ with
          rfl | hE
        · rfl
        · exact absurd hE (Finset.notMem_empty _)
      obtain ⟨J₀, hJ₀⟩ := hm₀_ne
      have hJ₀eq := hsub J₀ hJ₀
      subst hJ₀eq
      ext J
      rw [Finset.mem_singleton]
      exact ⟨hsub J, fun h ↦ h ▸ hJ₀⟩
    let units : List HalfOpenInterval := (List.range K).map (fun r ↦ unitIntervalAt K m₀ r)
    let inst := pref (m₀ + 1) ++ units
    refine ⟨inst, ?_, ?_, ?_⟩
    · have hlen : distinctLengths inst = {(K : ℝ), (1 : ℝ)} := by
        ext L
        simp only [mem_distinctLengths_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨I, hI, rfl⟩
          rw [List.mem_append] at hI
          rcases hI with h1 | h2
          · rw [List.mem_map] at h1
            rcases h1 with ⟨j, _, rfl⟩
            exact Or.inl (longInterval_length K j hK)
          · rw [List.mem_map] at h2
            rcases h2 with ⟨r, _, rfl⟩
            exact Or.inr (unitIntervalAt_length K m₀ r)
        · rintro (rfl | rfl)
          · refine ⟨longInterval K m₀ hK, ?_, longInterval_length K m₀ hK⟩
            exact List.mem_append_left _ (List.mem_map.mpr
              ⟨m₀, List.mem_range.mpr (Nat.lt_succ_self m₀), rfl⟩)
          · refine ⟨unitIntervalAt K m₀ 0, ?_, unitIntervalAt_length K m₀ 0⟩
            exact List.mem_append_right _ (List.mem_map.mpr
              ⟨0, List.mem_range.mpr (by omega), rfl⟩)
      rw [numDistinctLengths_eq, hlen, Finset.card_pair]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    · have halg_eq : A.run inst = {longInterval K m₀ hK} := by
        have hkeep : {longInterval K m₀ hK} ⊆ A.run inst := by
          rw [← hstate_eq]
          have hfe := A.run_isFeasibleFor (pref (m₀ + 1))
          rw [DetAlg.run_append]
          exact A.subset_runFrom (pref (m₀ + 1)) (A.run (pref (m₀ + 1))) units hfe.feasible
        have honly : A.run inst ⊆ {longInterval K m₀ hK} := by
          intro J hJ
          have hfe := A.run_isFeasibleFor inst
          rw [DetAlg.run_append, hstate_eq] at hJ
          have hsub := (A.runFrom_isFeasible_and_subset (pref (m₀ + 1)) {longInterval K m₀ hK}
            units (isFeasible_singleton _)).2 J hJ
          rcases hsub with hmem | hunit
          · exact hmem
          · rw [List.mem_map] at hunit
            rcases hunit with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr
            have hLmem : longInterval K m₀ hK ∈ A.run inst :=
              hkeep (Finset.mem_singleton_self _)
            have hne : unitIntervalAt K m₀ r ≠ longInterval K m₀ hK := by
              intro heq
              have hl := congrArg HalfOpenInterval.length heq
              rw [unitIntervalAt_length, longInterval_length] at hl
              have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
              linarith
            have hJmem : unitIntervalAt K m₀ r ∈ A.run inst := by
              rw [DetAlg.run_append, hstate_eq]
              exact hJ
            exact absurd (unitIntervalAt_conflicts_long hK hr)
              (hfe.feasible.not_conflicts hJmem hLmem hne)
        exact Finset.Subset.antisymm honly hkeep
      have hopt_ge : K ≤ optSize inst := by
        let U : Finset HalfOpenInterval := (Finset.range K).image (fun r ↦ unitIntervalAt K m₀ r)
        have hUcard : U.card = K := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_range K
          · intro r₁ r₂ heq
            have hs := congrArg HalfOpenInterval.start heq
            unfold unitIntervalAt at hs
            have : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
            exact Nat.cast_injective this
        have hUfe : IsFeasibleFor inst U := by
          refine IsFeasibleFor.mk ?_ ?_
          · intro I hI
            rw [Finset.mem_image] at hI
            rcases hI with ⟨r, hr, rfl⟩
            exact List.mem_append_right _ (List.mem_map.mpr
              ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), rfl⟩)
          · rw [isFeasible_iff]
            intro I hI J hJ hne
            rw [Finset.mem_image] at hI hJ
            rcases hI with ⟨r₁, _, rfl⟩
            rcases hJ with ⟨r₂, _, rfl⟩
            exact unitIntervalAt_disjoint (fun h ↦ hne (h ▸ rfl))
        rw [← hUcard]
        exact card_le_optSize_of_isFeasibleFor hUfe
      rw [halg_eq, Finset.card_singleton]
      simp only [Nat.cast_one, mul_one]
      exact Nat.cast_le.mpr hopt_ge
    · let U : Finset HalfOpenInterval := (Finset.range K).image (fun r ↦ unitIntervalAt K m₀ r)
      have hUcard : U.card = K := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range K
        · intro r₁ r₂ heq
          have hs := congrArg HalfOpenInterval.start heq
          unfold unitIntervalAt at hs
          have : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
          exact Nat.cast_injective this
      have hUfe : IsFeasibleFor inst U := by
        refine IsFeasibleFor.mk ?_ ?_
        · intro I hI
          rw [Finset.mem_image] at hI
          rcases hI with ⟨r, hr, rfl⟩
          exact List.mem_append_right _ (List.mem_map.mpr
            ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), rfl⟩)
        · rw [isFeasible_iff]
          intro I hI J hJ hne
          rw [Finset.mem_image] at hI hJ
          rcases hI with ⟨r₁, _, rfl⟩
          rcases hJ with ⟨r₂, _, rfl⟩
          exact unitIntervalAt_disjoint (fun h ↦ hne (h ▸ rfl))
      have hge : K ≤ optSize inst := hUcard ▸ card_le_optSize_of_isFeasibleFor hUfe
      omega
  · push Not at haccept
    have hempty : A.run (pref K) = ∅ := by
      have hnotne := haccept (K - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hnotne
      exact hnotne
    let inst := pref K ++ [unitIntervalAt K 0 0]
    have hopt_ge : K ≤ optSize inst := by
      let U : Finset HalfOpenInterval := (Finset.range K).image (fun j ↦ longInterval K j hK)
      have hUcard : U.card = K := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range K
        · intro i j heq
          have hs := congrArg HalfOpenInterval.start heq
          unfold longInterval at hs
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have : (i : ℝ) = (j : ℝ) := by nlinarith
          exact Nat.cast_injective this
      have hUfe : IsFeasibleFor inst U := by
        refine IsFeasibleFor.mk ?_ ?_
        · intro I hI
          rw [Finset.mem_image] at hI
          rcases hI with ⟨j, hj, rfl⟩
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), rfl⟩)
        · rw [isFeasible_iff]
          intro I hI J hJ hne
          rw [Finset.mem_image] at hI hJ
          rcases hI with ⟨i, _, rfl⟩
          rcases hJ with ⟨j, _, rfl⟩
          exact longInterval_disjoint hK (fun h ↦ hne (h ▸ rfl))
      rw [← hUcard]
      exact card_le_optSize_of_isFeasibleFor hUfe
    refine ⟨inst, ?_, ?_, by omega⟩
    · have hlen : distinctLengths inst = {(K : ℝ), (1 : ℝ)} := by
        ext L
        simp only [mem_distinctLengths_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨I, hI, rfl⟩
          rw [List.mem_append] at hI
          rcases hI with h1 | h2
          · rw [List.mem_map] at h1
            rcases h1 with ⟨j, _, rfl⟩
            exact Or.inl (longInterval_length K j hK)
          · rw [List.mem_singleton] at h2
            subst h2
            exact Or.inr (unitIntervalAt_length K 0 0)
        · rintro (rfl | rfl)
          · refine ⟨longInterval K 0 hK, ?_, longInterval_length K 0 hK⟩
            exact List.mem_append_left _ (List.mem_map.mpr
              ⟨0, List.mem_range.mpr (by omega), rfl⟩)
          · refine ⟨unitIntervalAt K 0 0, ?_, unitIntervalAt_length K 0 0⟩
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      rw [numDistinctLengths_eq, hlen, Finset.card_pair]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    · have halg_le : (A.run inst).card ≤ 1 := by
        have hsub : A.run inst ⊆ {unitIntervalAt K 0 0} := by
          intro J hJ
          rw [DetAlg.run_append, hempty, DetAlg.runFrom_cons, DetAlg.runFrom_nil] at hJ
          rcases A.step_subset (pref K) ∅ (unitIntervalAt K 0 0) isFeasible_empty J hJ with
            rfl | hE
          · exact Finset.mem_singleton_self _
          · exact absurd hE (Finset.notMem_empty _)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have h1 : (K : ℝ) * ((A.run inst).card : ℝ) ≤ (K : ℝ) := by
        have hcard : ((A.run inst).card : ℝ) ≤ 1 := by exact_mod_cast halg_le
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith
      exact le_trans h1 (Nat.cast_le.mpr hopt_ge)

/-- Lemma `lem:need-rev` (`main.tex:215-221`): no irrevocable deterministic algorithm achieves
any finite competitive ratio for any-order unweighted interval selection with `2` distinct
lengths. -/
public theorem lemma_need_rev (A : IrrevocableDetAlg) (c : ℝ) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 2 ∧
      c * ((A.run inst).card : ℝ) < (optSize inst : ℝ) := by
  obtain ⟨K, hKc⟩ := exists_nat_gt (max c 2)
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_right c 2) hKc
    exact_mod_cast le_of_lt this
  have hcK : c < (K : ℝ) := lt_of_le_of_lt (le_max_left c 2) hKc
  obtain ⟨inst, hlen, hratio, hopt⟩ := lemma_need_rev_ratio A K hK2
  refine ⟨inst, hlen, ?_⟩
  by_cases h0 : (A.run inst).card = 0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero]
    exact Nat.cast_pos.mpr hopt
  · have hpos : (0 : ℝ) < ((A.run inst).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hlt : c * ((A.run inst).card : ℝ) < (K : ℝ) * ((A.run inst).card : ℝ) :=
      mul_lt_mul_of_pos_right hcK hpos
    exact lt_of_lt_of_le hlt hratio

/-! ### Propositions `prop:direct` & `prop:transfer` and Theorem `theo:pos-2k` -/

/-- Case 4 of Theorem `theo:pos-2k` (`main.tex:273`): in a minimum-total-length optimal solution
`opt`, no interval `I ∈ opt` strictly subsumes any interval `J ∈ inst`. -/
public theorem min_length_opt_no_proper_subsumed {inst : List HalfOpenInterval}
    {opt : Finset HalfOpenInterval} (hopt : IsFeasibleFor inst opt)
    (hcard : opt.card = optSize inst)
    (hmin : ∀ T, IsFeasibleFor inst T → T.card = optSize inst →
      ∑ I ∈ opt, I.length ≤ ∑ I ∈ T, I.length)
    {I J : HalfOpenInterval} (hI : I ∈ opt) (hJ : J ∈ inst) :
    ¬ I.ProperSubsumes J := by
  classical
  intro hsub
  let T : Finset HalfOpenInterval := insert J (opt.erase I)
  have hJnot : J ∉ opt.erase I := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    exact hopt.feasible.not_conflicts hmem.2 hI hmem.1 hsub.conflicts.symm
  have hTfe : IsFeasibleFor inst T := by
    refine IsFeasibleFor.mk ?_ ?_
    · intro X hX
      rw [Finset.mem_insert, Finset.mem_erase] at hX
      rcases hX with rfl | ⟨_, hXopt⟩
      · exact hJ
      · exact hopt.mem hXopt
    · rw [isFeasible_iff]
      intro X hX Y hY hne
      rw [Finset.mem_insert, Finset.mem_erase] at hX hY
      rcases hX with rfl | ⟨hXne, hXopt⟩
      · rcases hY with rfl | ⟨hYne, hYopt⟩
        · exact absurd rfl hne
        · intro hc
          have hIY : I.Conflicts Y := by
            rw [HalfOpenInterval.conflicts_iff] at hc ⊢
            have hsub' := (HalfOpenInterval.subsumes_iff _ _).mp hsub.subsumes
            exact ⟨lt_of_le_of_lt hsub'.1 hc.1, lt_of_lt_of_le hc.2 hsub'.2⟩
          exact hopt.feasible.not_conflicts hI hYopt (Ne.symm hYne) hIY
      · rcases hY with rfl | ⟨_, hYopt⟩
        · intro hc
          have hXI : X.Conflicts I := by
            rw [HalfOpenInterval.conflicts_iff] at hc ⊢
            have hsub' := (HalfOpenInterval.subsumes_iff _ _).mp hsub.subsumes
            exact ⟨lt_of_lt_of_le hc.1 hsub'.2, lt_of_le_of_lt hsub'.1 hc.2⟩
          exact hopt.feasible.not_conflicts hXopt hI hXne hXI
        · exact hopt.feasible.not_conflicts hXopt hYopt hne
  have hTcard : T.card = optSize inst := by
    rw [Finset.card_insert_of_notMem hJnot, Finset.card_erase_of_mem hI,
      Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨I, hI⟩), hcard]
  have hsum_le := hmin T hTfe hTcard
  have hsumT : ∑ X ∈ T, X.length = J.length + ∑ X ∈ opt.erase I, X.length :=
    Finset.sum_insert hJnot
  have hsumOpt : ∑ X ∈ opt, X.length = I.length + ∑ X ∈ opt.erase I, X.length :=
    (Finset.add_sum_erase opt HalfOpenInterval.length hI).symm
  linarith [hsub.length_lt]

/-- Dynamic charging state tracking direct charges, transfer charges, and replacement chains
during the execution of Algorithm 1 (Section 3.1, `main.tex:266-288`). -/
public structure ChargingState where
  /-- Current solution maintained by Algorithm 1. -/
  sol : Finset HalfOpenInterval
  /-- Set of distinct intervals seen so far. -/
  seen : Finset HalfOpenInterval
  /-- For each active interval `J ∈ sol`, the descending replacement chain (stored newest-first). -/
  chain : HalfOpenInterval → List HalfOpenInterval
  /-- Intervals in `opt` directly charged to `J`. -/
  direct : HalfOpenInterval → Finset HalfOpenInterval
  /-- Intervals in `opt` transferred to `J` via replacement events. -/
  transfer : HalfOpenInterval → Finset HalfOpenInterval

/-- Initial empty charging state before any interval arrives. -/
public def ChargingState.empty : ChargingState where
  sol := ∅
  seen := ∅
  chain := fun _ ↦ []
  direct := fun _ ↦ ∅
  transfer := fun _ ↦ ∅

/-- One step of the charging process of Theorem `theo:pos-2k` (`main.tex:266-274`) upon arrival
of interval `I` with respect to a target optimal solution `opt`. -/
public noncomputable def chargingStep (opt : Finset HalfOpenInterval)
    (st : ChargingState) (I : HalfOpenInterval) : ChargingState := by
  classical
  by_cases hno : ∀ J ∈ st.sol, ¬ J.Conflicts I
  · exact
      { sol := algSub.step st.sol I
        seen := insert I st.seen
        chain := fun K ↦ if K = I then [I] else st.chain K
        direct := fun K ↦ if K = I then (if I ∈ opt ∧ I ∉ st.seen then {I} else ∅) else st.direct K
        transfer := fun K ↦ if K = I then ∅ else st.transfer K }
  · by_cases hsub : ∃ J ∈ st.sol, J.ProperSubsumes I
    · let J := hsub.choose
      exact
        { sol := algSub.step st.sol I
          seen := insert I st.seen
          chain := fun K ↦ if K = I then I :: st.chain J else st.chain K
          direct := fun K ↦
            if K = I then (if I ∈ opt ∧ I ∉ st.seen then {I} else ∅) else st.direct K
          transfer := fun K ↦ if K = I then st.transfer J ∪ st.direct J else st.transfer K }
    · exact
        { sol := algSub.step st.sol I
          seen := insert I st.seen
          chain := st.chain
          direct := fun K ↦
            if h : (I ∈ opt ∧ I ∉ st.seen) ∧ ∃ J ∈ st.sol, J.Conflicts I then
              if K = h.2.choose then insert I (st.direct K) else st.direct K
            else st.direct K
          transfer := st.transfer }

private theorem chargingStep_of_no_conflict (opt : Finset HalfOpenInterval)
    (st : ChargingState) (I : HalfOpenInterval) (hno : ∀ J ∈ st.sol, ¬ J.Conflicts I) :
    chargingStep opt st I =
      { sol := algSub.step st.sol I
        seen := by classical exact insert I st.seen
        chain := fun K ↦ by classical exact if K = I then [I] else st.chain K
        direct := fun K ↦ by
          classical
          exact if K = I then (if I ∈ opt ∧ I ∉ st.seen then {I} else ∅) else st.direct K
        transfer := fun K ↦ by classical exact if K = I then ∅ else st.transfer K } := by
  classical
  unfold chargingStep
  rw [dite_eq_left_of_eq_true (eq_true hno)]

private theorem chargingStep_of_properSubsumes (opt : Finset HalfOpenInterval)
    (st : ChargingState) (I : HalfOpenInterval)
    (hno : ¬ ∀ J ∈ st.sol, ¬ J.Conflicts I) (hsub : ∃ J ∈ st.sol, J.ProperSubsumes I) :
    chargingStep opt st I =
      { sol := algSub.step st.sol I
        seen := by classical exact insert I st.seen
        chain := fun K ↦ by classical exact if K = I then I :: st.chain hsub.choose else st.chain K
        direct := fun K ↦ by
          classical
          exact if K = I then (if I ∈ opt ∧ I ∉ st.seen then {I} else ∅) else st.direct K
        transfer := fun K ↦ by
          classical
          exact if K = I then st.transfer hsub.choose ∪ st.direct hsub.choose
            else st.transfer K } := by
  classical
  unfold chargingStep
  simp [hno, hsub]

private theorem chargingStep_of_reject (opt : Finset HalfOpenInterval)
    (st : ChargingState) (I : HalfOpenInterval)
    (hno : ¬ ∀ J ∈ st.sol, ¬ J.Conflicts I) (hsub : ¬ ∃ J ∈ st.sol, J.ProperSubsumes I) :
    chargingStep opt st I =
      { sol := algSub.step st.sol I
        seen := by classical exact insert I st.seen
        chain := st.chain
        direct := fun K ↦ by
          classical
          exact if h : (I ∈ opt ∧ I ∉ st.seen) ∧ ∃ J ∈ st.sol, J.Conflicts I then
            if K = h.2.choose then insert I (st.direct K) else st.direct K
          else st.direct K
        transfer := st.transfer } := by
  classical
  unfold chargingStep
  simp [hno, hsub]

/-- Execute the charging process along an arrival prefix `pref`. -/
public noncomputable def runCharging (opt : Finset HalfOpenInterval) :
    List HalfOpenInterval → ChargingState
  | [] => ChargingState.empty
  | I :: rest => runChargingFrom opt (chargingStep opt ChargingState.empty I) rest
where
  /-- Helper executing `chargingStep` starting from an arbitrary state `st`. -/
  runChargingFrom (opt : Finset HalfOpenInterval) :
      ChargingState → List HalfOpenInterval → ChargingState
    | st, [] => st
    | st, I :: rest => runChargingFrom opt (chargingStep opt st I) rest

private theorem runChargingFrom_append (opt : Finset HalfOpenInterval) (st : ChargingState)
    (l₁ l₂ : List HalfOpenInterval) :
    runCharging.runChargingFrom opt st (l₁ ++ l₂) =
      runCharging.runChargingFrom opt (runCharging.runChargingFrom opt st l₁) l₂ := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons I tl ih => exact ih (chargingStep opt st I)

private theorem runCharging_eq_from (opt : Finset HalfOpenInterval)
    (pref : List HalfOpenInterval) :
    runCharging opt pref = runCharging.runChargingFrom opt ChargingState.empty pref := by
  cases pref <;> rfl

private theorem runCharging_append_singleton (opt : Finset HalfOpenInterval)
    (pref : List HalfOpenInterval) (I : HalfOpenInterval) :
    runCharging opt (pref ++ [I]) = chargingStep opt (runCharging opt pref) I := by
  rw [runCharging_eq_from, runCharging_eq_from, runChargingFrom_append]
  rfl

/-- Direct-charge cardinality bound from the direct-charge invariant: any feasible `opt` contains
at most `2` intervals equal to or partially conflicting with `J`. -/
private theorem card_direct_le_two_of_inv {opt D : Finset HalfOpenInterval} {J : HalfOpenInterval}
    (hopt : IsFeasible opt)
    (hD : ∀ X ∈ D, X ∈ opt ∧ (X = J ∨ X.PartialConflict J)) :
    D.card ≤ 2 := by
  by_cases hJ : J ∈ D
  · have hsub : D ⊆ {J} := by
      intro X hX
      rw [Finset.mem_singleton]
      rcases (hD X hX).2 with rfl | hpart
      · rfl
      · exact absurd hpart.conflicts (hopt.not_conflicts (hD X hX).1 (hD J hJ).1 hpart.ne)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · by_contra hgt
    push Not at hgt
    have h3 : 2 < D.card := hgt
    obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp h3
    have hp : ∀ X ∈ D, X.PartialConflict J := by
      intro X hX
      rcases (hD X hX).2 with rfl | hpart
      · exact absurd hX hJ
      · exact hpart
    rcases hopt.card_partialConflict_le_two J A B C
        (hD A hA).1 (hD B hB).1 (hD C hC).1 (hp A hA) (hp B hB) (hp C hC) with
      rfl | rfl | rfl
    · exact hAB rfl
    · exact hAC rfl
    · exact hBC rfl

private structure ChargingInv (inst : List HalfOpenInterval) (opt : Finset HalfOpenInterval)
    (pref : List HalfOpenInterval) (st : ChargingState) : Prop where
  sol_eq : st.sol = algSub.run pref
  seen_eq : ∀ X, X ∈ st.seen ↔ X ∈ pref
  chain_head : ∀ J ∈ st.sol, (st.chain J).head? = some J
  chain_valid : ∀ J ∈ st.sol, IsStrictlyNestedChain inst (st.chain J).reverse
  direct_inv : ∀ J ∈ st.sol, ∀ X ∈ st.direct J, X ∈ opt ∧ (X = J ∨ X.PartialConflict J)
  transfer_bound : ∀ J ∈ st.sol, (st.transfer J).card ≤ 2 * ((st.chain J).length - 1)
  covered : ∀ X ∈ opt, X ∈ pref → ∃ J ∈ st.sol, X ∈ st.direct J ∨ X ∈ st.transfer J

private theorem isStrictlyNestedChain_reverse_cons {inst c : List HalfOpenInterval}
    {I J : HalfOpenInterval} (hI : I ∈ inst) (hhead : c.head? = some J)
    (hsub : J.ProperSubsumes I) (hc : IsStrictlyNestedChain inst c.reverse) :
    IsStrictlyNestedChain inst (I :: c).reverse := by
  rw [isStrictlyNestedChain_iff] at hc ⊢
  rw [List.reverse_cons]
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [List.mem_append, List.mem_singleton] at hX
    rcases hX with h1 | rfl
    · exact hc.1 X h1
    · exact hI
  · intro i hi
    rw [List.length_append, List.length_singleton, List.length_reverse] at hi
    by_cases hilt : i + 1 < c.length
    · have hi1 : i < c.reverse.length := by rw [List.length_reverse]; omega
      have hi2 : i + 1 < c.reverse.length := by rw [List.length_reverse]; omega
      rw [List.getElem_append_left hi1, List.getElem_append_left hi2]
      exact hc.2 i hi2
    · have hieq : i = c.length - 1 := by omega
      have hcpos : 0 < c.length := by
        cases c with
        | nil => simp at hhead
        | cons _ _ => simp
      have hi1 : i < c.reverse.length := by rw [List.length_reverse]; omega
      rw [List.getElem_append_left hi1]
      have hi2 : c.reverse.length ≤ i + 1 := by rw [List.length_reverse]; omega
      rw [List.getElem_append_right hi2]
      have hidx : i + 1 - c.reverse.length = 0 := by rw [List.length_reverse]; omega
      simp only [hidx, List.getElem_singleton]
      have hlast : c.reverse[i]'hi1 = J := by
        cases c with
        | nil => simp at hhead
        | cons hd tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [List.length_cons, Nat.add_sub_cancel] at hieq
          subst hieq
          simp
      rw [hlast]
      exact hsub

private theorem chargingInv_step {inst pref : List HalfOpenInterval}
    {opt : Finset HalfOpenInterval} {st : ChargingState} {I : HalfOpenInterval}
    (hopt : IsFeasibleFor inst opt)
    (hmin : ∀ X ∈ opt, ∀ J ∈ inst, ¬ X.ProperSubsumes J)
    (hpref_sub : ∀ X ∈ pref, X ∈ inst)
    (hI : I ∈ inst)
    (hinv : ChargingInv inst opt pref st) :
    ChargingInv inst opt (pref ++ [I]) (chargingStep opt st I) := by
  classical
  have hsol_fe : IsFeasible st.sol := by
    rw [hinv.sol_eq]
    exact (algSub.run_isFeasibleFor pref).feasible
  have hsol_sub_pref : ∀ J ∈ st.sol, J ∈ pref := by
    intro J hJ
    rw [hinv.sol_eq] at hJ
    exact (algSub.run_isFeasibleFor pref).mem hJ
  have hsol_step : algSub.run (pref ++ [I]) = algSub.step st.sol I := by
    rw [DetMemAlg.run_append, ← hinv.sol_eq, DetMemAlg.runFrom_cons, DetMemAlg.runFrom_nil]
  by_cases hno : ∀ J ∈ st.sol, ¬ J.Conflicts I
  · rw [chargingStep_of_no_conflict opt st I hno]
    -- Case 1a: no conflict with st.sol
    have hInot : I ∉ st.sol := fun hmem ↦ hno I hmem (HalfOpenInterval.conflicts_self I)
    have hsol_mem : ∀ K, K ∈ algSub.step st.sol I ↔ K = I ∨ K ∈ st.sol := by
      intro K
      rw [algSub_step_of_no_conflict hno, mem_takeInterval_of_no_conflict hno]
    refine ⟨hsol_step.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X
      rw [Finset.mem_insert, hinv.seen_eq, List.mem_append, List.mem_singleton, or_comm]
    · intro K hK
      rcases (hsol_mem K).mp hK with rfl | hKold
      · simp
      · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
        simp [hne, hinv.chain_head K hKold]
    · intro K hK
      rcases (hsol_mem K).mp hK with rfl | hKold
      · simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
        rw [isStrictlyNestedChain_iff]
        refine ⟨fun X hX ↦ (List.mem_singleton.mp hX) ▸ hI, fun i hi ↦ ?_⟩
        simp at hi
      · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
        simp [hne, hinv.chain_valid K hKold]
    · intro K hK X hX
      rcases (hsol_mem K).mp hK with rfl | hKold
      · simp only [↓reduceIte] at hX
        split_ifs at hX with hf
        · rw [Finset.mem_singleton] at hX
          subst hX
          exact ⟨hf.1, Or.inl rfl⟩
        · exact absurd hX (Finset.notMem_empty _)
      · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
        simp only [hne, ↓reduceIte] at hX
        exact hinv.direct_inv K hKold X hX
    · intro K hK
      rcases (hsol_mem K).mp hK with rfl | hKold
      · simp
      · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
        simp [hne, hinv.transfer_bound K hKold]
    · intro X hXopt hXmem
      rw [List.mem_append, List.mem_singleton] at hXmem
      rcases hXmem with hXpref | rfl
      · obtain ⟨J, hJsol, hJcov⟩ := hinv.covered X hXopt hXpref
        have hJne : J ≠ I := fun h ↦ hInot (h ▸ hJsol)
        refine ⟨J, (hsol_mem J).mpr (Or.inr hJsol), ?_⟩
        simpa [hJne] using hJcov
      · by_cases hseen : X ∈ st.seen
        · have hXpref : X ∈ pref := (hinv.seen_eq X).mp hseen
          obtain ⟨J, hJsol, hJcov⟩ := hinv.covered X hXopt hXpref
          have hJne : J ≠ X := fun h ↦ hInot (h ▸ hJsol)
          refine ⟨J, (hsol_mem J).mpr (Or.inr hJsol), ?_⟩
          simpa [hJne] using hJcov
        · refine ⟨X, (hsol_mem X).mpr (Or.inl rfl), ?_⟩
          have hf : X ∈ opt ∧ X ∉ st.seen := ⟨hXopt, hseen⟩
          simp [hf]
  · by_cases hsub : ∃ J ∈ st.sol, J.ProperSubsumes I
    · rw [chargingStep_of_properSubsumes opt st I hno hsub]
      -- Case 1b: I is properly subsumed by unique J ∈ st.sol
      set J := hsub.choose
      have hJsol : J ∈ st.sol := hsub.choose_spec.1
      have hJsub : J.ProperSubsumes I := hsub.choose_spec.2
      have hInot : I ∉ st.sol := by
        intro hIsol
        have hIJ := eq_of_properSubsumes_of_conflicts hsol_fe hJsol hIsol hJsub
          (HalfOpenInterval.conflicts_self I)
        exact hJsub.ne hIJ.symm
      have hsol_mem : ∀ K, K ∈ algSub.step st.sol I ↔ K = I ∨ (K ∈ st.sol ∧ K ≠ J) :=
        algSub_step_of_properSubsumes hsol_fe hJsol hJsub
      refine ⟨hsol_step.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro X
        rw [Finset.mem_insert, hinv.seen_eq, List.mem_append, List.mem_singleton, or_comm]
      · intro K hK
        rcases (hsol_mem K).mp hK with rfl | ⟨hKold, _⟩
        · simp
        · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
          simp [hne, hinv.chain_head K hKold]
      · intro K hK
        rcases (hsol_mem K).mp hK with rfl | ⟨hKold, _⟩
        · simp only [↓reduceIte]
          exact isStrictlyNestedChain_reverse_cons hI (hinv.chain_head J hJsol) hJsub
            (hinv.chain_valid J hJsol)
        · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
          simp [hne, hinv.chain_valid K hKold]
      · intro K hK X hX
        rcases (hsol_mem K).mp hK with rfl | ⟨hKold, _⟩
        · simp only [↓reduceIte] at hX
          split_ifs at hX with hf
          · rw [Finset.mem_singleton] at hX
            subst hX
            exact ⟨hf.1, Or.inl rfl⟩
          · exact absurd hX (Finset.notMem_empty _)
        · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
          simp only [hne, ↓reduceIte] at hX
          exact hinv.direct_inv K hKold X hX
      · intro K hK
        rcases (hsol_mem K).mp hK with rfl | ⟨hKold, _⟩
        · simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel]
          have htr := hinv.transfer_bound J hJsol
          have hdir : (st.direct J).card ≤ 2 :=
            card_direct_le_two_of_inv hopt.feasible (hinv.direct_inv J hJsol)
          have hlen_pos : 1 ≤ (st.chain J).length := by
            cases hcj : st.chain J with
            | nil =>
              have hh := hinv.chain_head J hJsol
              simp [hcj] at hh
            | cons _ _ => simp
          have hunion : (st.transfer J ∪ st.direct J).card ≤
              (st.transfer J).card + (st.direct J).card := Finset.card_union_le _ _
          omega
        · have hne : K ≠ I := fun h ↦ hInot (h ▸ hKold)
          simp [hne, hinv.transfer_bound K hKold]
      · intro X hXopt hXmem
        rw [List.mem_append, List.mem_singleton] at hXmem
        rcases hXmem with hXpref | rfl
        · obtain ⟨K, hKsol, hKcov⟩ := hinv.covered X hXopt hXpref
          by_cases hKJ : K = J
          · subst hKJ
            refine ⟨I, (hsol_mem I).mpr (Or.inl rfl), ?_⟩
            simp only [↓reduceIte, Finset.mem_union]
            exact Or.inr hKcov.symm
          · have hKne : K ≠ I := fun h ↦ hInot (h ▸ hKsol)
            refine ⟨K, (hsol_mem K).mpr (Or.inr ⟨hKsol, hKJ⟩), ?_⟩
            simpa [hKne] using hKcov
        · by_cases hseen : X ∈ st.seen
          · have hXpref : X ∈ pref := (hinv.seen_eq X).mp hseen
            obtain ⟨K, hKsol, hKcov⟩ := hinv.covered X hXopt hXpref
            by_cases hKJ : K = J
            · subst hKJ
              refine ⟨X, (hsol_mem X).mpr (Or.inl rfl), ?_⟩
              simp only [↓reduceIte, Finset.mem_union]
              exact Or.inr hKcov.symm
            · have hKne : K ≠ X := fun h ↦ hInot (h ▸ hKsol)
              refine ⟨K, (hsol_mem K).mpr (Or.inr ⟨hKsol, hKJ⟩), ?_⟩
              simpa [hKne] using hKcov
          · refine ⟨X, (hsol_mem X).mpr (Or.inl rfl), ?_⟩
            have hf : X ∈ opt ∧ X ∉ st.seen := ⟨hXopt, hseen⟩
            simp [hf]
    · rw [chargingStep_of_reject opt st I hno hsub]
      -- Cases 2 & 3: conflict with st.sol, not properly subsumed
      push Not at hno hsub
      have hsol_eq_same : algSub.step st.sol I = st.sol := algSub_step_of_reject hno hsub
      refine ⟨by rw [hsol_step, hsol_eq_same], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro X
        dsimp only
        rw [Finset.mem_insert, hinv.seen_eq, List.mem_append, List.mem_singleton, or_comm]
      · intro K hK
        dsimp only at hK ⊢
        rw [hsol_eq_same] at hK
        exact hinv.chain_head K hK
      · intro K hK
        dsimp only at hK ⊢
        rw [hsol_eq_same] at hK
        exact hinv.chain_valid K hK
      · intro K hK X hX
        dsimp only at hK hX
        rw [hsol_eq_same] at hK
        split_ifs at hX with hf hKe
        · rw [Finset.mem_insert] at hX
          rcases hX with rfl | hXold
          · subst hKe
            have hJsol : hf.2.choose ∈ st.sol := hf.2.choose_spec.1
            have hJconf : hf.2.choose.Conflicts X := hf.2.choose_spec.2
            have hJinst : hf.2.choose ∈ inst := hpref_sub _ (hsol_sub_pref _ hJsol)
            have hne : X ≠ hf.2.choose := by
              intro hXeq
              exact hf.1.2 ((hinv.seen_eq X).mpr (hXeq ▸ hsol_sub_pref _ hJsol))
            have hpart : X.PartialConflict hf.2.choose := by
              rcases HalfOpenInterval.conflicts_trichotomy hJconf.symm with h1 | h2 | h3
              · have hps : X.ProperSubsumes hf.2.choose :=
                  (HalfOpenInterval.properSubsumes_iff_subsumes_ne X hf.2.choose).mpr ⟨h1, hne⟩
                exact absurd hps (hmin X hf.1.1 hf.2.choose hJinst)
              · have hps : hf.2.choose.ProperSubsumes X :=
                  (HalfOpenInterval.properSubsumes_iff_subsumes_ne hf.2.choose X).mpr
                    ⟨h2, Ne.symm hne⟩
                exact absurd hps (hsub hf.2.choose hJsol)
              · exact h3
            exact ⟨hf.1.1, Or.inr hpart⟩
          · exact hinv.direct_inv K hK X hXold
        · exact hinv.direct_inv K hK X hX
        · exact hinv.direct_inv K hK X hX
      · intro K hK
        dsimp only at hK ⊢
        rw [hsol_eq_same] at hK
        exact hinv.transfer_bound K hK
      · intro X hXopt hXmem
        rw [List.mem_append, List.mem_singleton] at hXmem
        rcases hXmem with hXpref | rfl
        · obtain ⟨K, hKsol, hKcov⟩ := hinv.covered X hXopt hXpref
          refine ⟨K, by dsimp only; rw [hsol_eq_same]; exact hKsol, ?_⟩
          dsimp only
          rcases hKcov with hd | ht
          · left
            split_ifs
            · exact Finset.mem_insert_of_mem hd
            · exact hd
            · exact hd
          · exact Or.inr ht
        · by_cases hseen : X ∈ st.seen
          · have hXpref : X ∈ pref := (hinv.seen_eq X).mp hseen
            obtain ⟨K, hKsol, hKcov⟩ := hinv.covered X hXopt hXpref
            refine ⟨K, by dsimp only; rw [hsol_eq_same]; exact hKsol, ?_⟩
            dsimp only
            rcases hKcov with hd | ht
            · left
              split_ifs
              · exact Finset.mem_insert_of_mem hd
              · exact hd
              · exact hd
            · exact Or.inr ht
          · have hf : (X ∈ opt ∧ X ∉ st.seen) ∧ ∃ J ∈ st.sol, J.Conflicts X :=
              ⟨⟨hXopt, hseen⟩, hno⟩
            refine ⟨hf.2.choose, by dsimp only; rw [hsol_eq_same]; exact hf.2.choose_spec.1, ?_⟩
            dsimp only
            left
            simp only [hf, ↓reduceIte]
            exact Finset.mem_insert_self X _

private theorem chargingInv_take {inst : List HalfOpenInterval}
    {opt : Finset HalfOpenInterval} (hopt : IsFeasibleFor inst opt)
    (hmin : ∀ X ∈ opt, ∀ J ∈ inst, ¬ X.ProperSubsumes J) (t : ℕ) :
    ChargingInv inst opt (inst.take t) (runCharging opt (inst.take t)) := by
  induction t with
  | zero =>
    refine ⟨by simp [runCharging, ChargingState.empty], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X; simp [runCharging, ChargingState.empty]
    · intro J hJ; simp [runCharging, ChargingState.empty] at hJ
    · intro J hJ; simp [runCharging, ChargingState.empty] at hJ
    · intro J hJ; simp [runCharging, ChargingState.empty] at hJ
    · intro J hJ; simp [runCharging, ChargingState.empty] at hJ
    · intro X _ hX; simp at hX
  | succ n ih =>
    by_cases hn : n < inst.length
    · rw [List.take_succ_eq_append_getElem hn, runCharging_append_singleton]
      exact chargingInv_step (inst := inst) hopt hmin (fun X hX ↦ List.mem_of_mem_take hX)
        (List.getElem_mem hn) ih
    · have hge : inst.length ≤ n := Nat.le_of_not_lt hn
      have htake : inst.take (n + 1) = inst.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
      rw [htake]
      exact ih

/-- Proposition `prop:direct` (`main.tex:276-281`): at every step `t` of Algorithm 1 (even for
intervals held only temporarily), each interval `J` in the algorithm's solution is directly
charged by at most `2` intervals of a minimum-total-length optimal solution. -/
public theorem prop_direct {inst : List HalfOpenInterval} {opt : Finset HalfOpenInterval}
    (hopt : IsFeasibleFor inst opt) (hcard : opt.card = optSize inst)
    (hmin : ∀ T, IsFeasibleFor inst T → T.card = optSize inst →
      ∑ I ∈ opt, I.length ≤ ∑ I ∈ T, I.length)
    (t : ℕ) {J : HalfOpenInterval} (hJ : J ∈ algSub.run (inst.take t)) :
    ((runCharging opt (inst.take t)).direct J).card ≤ 2 := by
  have hmin' : ∀ X ∈ opt, ∀ K ∈ inst, ¬ X.ProperSubsumes K :=
    fun X hX K hK ↦ min_length_opt_no_proper_subsumed hopt hcard hmin hX hK
  have hinv := chargingInv_take hopt hmin' t
  rw [← hinv.sol_eq] at hJ
  exact card_direct_le_two_of_inv hopt.feasible (hinv.direct_inv J hJ)

/-- Proposition `prop:transfer` (`main.tex:282-287`, nesting-depth form): at every step `t` of
Algorithm 1, each interval `J` in the algorithm's solution is transfer-charged by at most
`2 * nestingDepth inst` optimal intervals. -/
public theorem prop_transfer_nestingDepth {inst : List HalfOpenInterval}
    {opt : Finset HalfOpenInterval}
    (hopt : IsFeasibleFor inst opt) (hcard : opt.card = optSize inst)
    (hmin : ∀ T, IsFeasibleFor inst T → T.card = optSize inst →
      ∑ I ∈ opt, I.length ≤ ∑ I ∈ T, I.length)
    (t : ℕ) {J : HalfOpenInterval} (hJ : J ∈ algSub.run (inst.take t)) :
    ((runCharging opt (inst.take t)).transfer J).card ≤ 2 * nestingDepth inst := by
  have hmin' : ∀ X ∈ opt, ∀ K ∈ inst, ¬ X.ProperSubsumes K :=
    fun X hX K hK ↦ min_length_opt_no_proper_subsumed hopt hcard hmin hX hK
  have hinv := chargingInv_take hopt hmin' t
  rw [← hinv.sol_eq] at hJ
  have htr := hinv.transfer_bound J hJ
  have hch := (hinv.chain_valid J hJ).length_le_nestingDepth_add_one
  rw [List.length_reverse] at hch
  omega

/-- Proposition `prop:transfer` (`main.tex:282-287`): for an instance with at most `k` distinct
lengths, each interval `J` taken by Algorithm 1 is transfer-charged by at most `2 * k - 2`
optimal intervals. -/
public theorem prop_transfer {inst : List HalfOpenInterval} {opt : Finset HalfOpenInterval}
    (hopt : IsFeasibleFor inst opt) (hcard : opt.card = optSize inst)
    (hmin : ∀ T, IsFeasibleFor inst T → T.card = optSize inst →
      ∑ I ∈ opt, I.length ≤ ∑ I ∈ T, I.length)
    {k : ℕ} (hk : numDistinctLengths inst ≤ k)
    (t : ℕ) {J : HalfOpenInterval} (hJ : J ∈ algSub.run (inst.take t)) :
    ((runCharging opt (inst.take t)).transfer J).card ≤ 2 * k - 2 := by
  have hmin' : ∀ X ∈ opt, ∀ K ∈ inst, ¬ X.ProperSubsumes K :=
    fun X hX K hK ↦ min_length_opt_no_proper_subsumed hopt hcard hmin hX hK
  have hinv := chargingInv_take hopt hmin' t
  rw [← hinv.sol_eq] at hJ
  have htr := hinv.transfer_bound J hJ
  have hch := (hinv.chain_valid J hJ).length_le_numDistinctLengths
  rw [List.length_reverse] at hch
  omega

/-- Nesting-depth sharpening of Theorem `theo:pos-2k` (`main.tex:105, 262-290`):
Algorithm 1 achieves competitive ratio `2 * (nestingDepth inst + 1)`. -/
public theorem theorem_pos_2d_plus_1 (inst : List HalfOpenInterval) :
    optSize inst ≤ 2 * (nestingDepth inst + 1) * (algSub.run inst).card := by
  classical
  obtain ⟨opt, hopt, hcard, hmin⟩ := exists_min_length_opt inst
  have hmin' : ∀ X ∈ opt, ∀ K ∈ inst, ¬ X.ProperSubsumes K :=
    fun X hX K hK ↦ min_length_opt_no_proper_subsumed hopt hcard hmin hX hK
  have hinv := chargingInv_take hopt hmin' inst.length
  rw [List.take_length] at hinv
  set st := runCharging opt inst
  have hcov : opt ⊆ st.sol.biUnion (fun J ↦ st.direct J ∪ st.transfer J) := by
    intro X hX
    rw [Finset.mem_biUnion]
    obtain ⟨J, hJsol, hJcov⟩ := hinv.covered X hX (hopt.mem hX)
    exact ⟨J, hJsol, Finset.mem_union.mpr hJcov⟩
  have hbound : ∀ J ∈ st.sol, (st.direct J ∪ st.transfer J).card ≤ 2 * (nestingDepth inst + 1) := by
    intro J hJ
    have hdir : (st.direct J).card ≤ 2 :=
      card_direct_le_two_of_inv hopt.feasible (hinv.direct_inv J hJ)
    have htr := hinv.transfer_bound J hJ
    have hch := (hinv.chain_valid J hJ).length_le_nestingDepth_add_one
    rw [List.length_reverse] at hch
    have hu := Finset.card_union_le (st.direct J) (st.transfer J)
    omega
  calc
    optSize inst = opt.card := hcard.symm
    _ ≤ (st.sol.biUnion (fun J ↦ st.direct J ∪ st.transfer J)).card := Finset.card_le_card hcov
    _ ≤ st.sol.card * (2 * (nestingDepth inst + 1)) :=
      Finset.card_biUnion_le_card_mul st.sol _ _ hbound
    _ = 2 * (nestingDepth inst + 1) * (algSub.run inst).card := by rw [hinv.sol_eq, mul_comm]

/-- Theorem `theo:pos-2k` (`main.tex:262-290`): Algorithm 1 achieves a competitive ratio of `2k`
for any-order unweighted interval scheduling with at most `k` distinct interval lengths. -/
public theorem theorem_pos_2k (inst : List HalfOpenInterval) {k : ℕ}
    (hk : numDistinctLengths inst ≤ k) :
    optSize inst ≤ 2 * k * (algSub.run inst).card := by
  by_cases hnil : inst = []
  · subst hnil
    simp [optSize_nil]
  · have hd : nestingDepth inst + 1 ≤ k :=
      le_trans (nestingDepth_add_one_le_numDistinctLengths hnil) hk
    calc
      optSize inst ≤ 2 * (nestingDepth inst + 1) * (algSub.run inst).card :=
        theorem_pos_2d_plus_1 inst
      _ ≤ 2 * k * (algSub.run inst).card := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd)

/-- Theorem `theo:pos-2k` expressed via `DetAlg.IsCompetitive`. -/
public theorem algSub_isCompetitive (k : ℕ) :
    algSub.toDetAlg.IsCompetitive (2 * k : ℝ) k := by
  rw [DetAlg.isCompetitive_iff]
  intro inst hk
  rw [DetMemAlg.toDetAlg_run]
  exact_mod_cast theorem_pos_2k inst hk

/-! ### Tight `k = 2` Example (Figure `fig:4-tight`, `main.tex:289, 292-330`) -/

private def fig4I1 : HalfOpenInterval := ⟨-5, 5, by norm_num⟩
private def fig4I2 : HalfOpenInterval := ⟨-7, -4, by norm_num⟩
private def fig4I3 : HalfOpenInterval := ⟨4, 7, by norm_num⟩
private noncomputable def fig4I4 : HalfOpenInterval := ⟨-(3 / 2 : ℝ), (3 / 2 : ℝ), by norm_num⟩
private def fig4I5 : HalfOpenInterval := ⟨-4, -1, by norm_num⟩
private def fig4I6 : HalfOpenInterval := ⟨1, 4, by norm_num⟩

/-- The `6`-interval, `2`-length tight example for Algorithm 1 from Figure `fig:4-tight`
(`main.tex:289, 292-330`). -/
public noncomputable def fig4TightInst : List HalfOpenInterval :=
  [fig4I1, fig4I2, fig4I3, fig4I4, fig4I5, fig4I6]

/-- Figure `fig:4-tight` tightness witness (`main.tex:289`): `fig4TightInst` has `2` distinct
lengths, optimal size `4`, and Algorithm 1 outputs a single interval (competitive ratio `4`). -/
public theorem algSub_tight_k2 :
    numDistinctLengths fig4TightInst = 2 ∧
    optSize fig4TightInst = 4 ∧
    (algSub.run fig4TightInst).card = 1 := by
  classical
  have h12 : fig4I1.Conflicts fig4I2 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I1 fig4I2; norm_num)
  have h13 : fig4I1.Conflicts fig4I3 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I1 fig4I3; norm_num)
  have h14 : fig4I1.ProperSubsumes fig4I4 := by
    rw [HalfOpenInterval.properSubsumes_iff, HalfOpenInterval.length_eq, HalfOpenInterval.length_eq]
    unfold fig4I1 fig4I4
    norm_num
  have h45 : fig4I4.Conflicts fig4I5 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I4 fig4I5; norm_num)
  have h46 : fig4I4.Conflicts fig4I6 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I4 fig4I6; norm_num)
  have hn12 : ¬ fig4I1.ProperSubsumes fig4I2 := by
    rw [HalfOpenInterval.properSubsumes_iff]; unfold fig4I1 fig4I2; norm_num
  have hn13 : ¬ fig4I1.ProperSubsumes fig4I3 := by
    rw [HalfOpenInterval.properSubsumes_iff]; unfold fig4I1 fig4I3; norm_num
  have hn45 : ¬ fig4I4.ProperSubsumes fig4I5 := by
    rw [HalfOpenInterval.properSubsumes_iff]; unfold fig4I4 fig4I5; norm_num
  have hn46 : ¬ fig4I4.ProperSubsumes fig4I6 := by
    rw [HalfOpenInterval.properSubsumes_iff]; unfold fig4I4 fig4I6; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hdl : distinctLengths fig4TightInst = {(10 : ℝ), (3 : ℝ)} := by
      ext L
      simp only [mem_distinctLengths_iff, fig4TightInst, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨I, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
          (rw [HalfOpenInterval.length_eq]
           simp only [fig4I1, fig4I2, fig4I3, fig4I4, fig4I5, fig4I6]; norm_num)
      · rintro (rfl | rfl)
        · exact ⟨fig4I1, Or.inl rfl, by rw [HalfOpenInterval.length_eq]; unfold fig4I1; norm_num⟩
        · exact ⟨fig4I2, Or.inr (Or.inl rfl),
            by rw [HalfOpenInterval.length_eq]; unfold fig4I2; norm_num⟩
    rw [numDistinctLengths_eq, hdl, Finset.card_pair (by norm_num)]
  · apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor fig4TightInst
      rw [← hcard]
      by_cases h1 : fig4I1 ∈ S
      · have hsub : S ⊆ {fig4I1} := by
          intro X hX
          rw [Finset.mem_singleton]
          have hmem := hS.mem hX
          simp only [fig4TightInst, List.mem_cons, List.not_mem_nil, or_false] at hmem
          by_contra hne
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hne rfl
          · exact hS.feasible.not_conflicts hX h1 hne h12.symm
          · exact hS.feasible.not_conflicts hX h1 hne h13.symm
          · exact hS.feasible.not_conflicts hX h1 hne h14.conflicts.symm
          · exact hS.feasible.not_conflicts hX h1 hne
              ((HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I5 fig4I1; norm_num))
          · exact hS.feasible.not_conflicts hX h1 hne
              ((HalfOpenInterval.conflicts_iff _ _).mpr (by unfold fig4I6 fig4I1; norm_num))
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · by_cases h4 : fig4I4 ∈ S
        · have hsub : S ⊆ {fig4I2, fig4I4, fig4I3} := by
            intro X hX
            have hmem := hS.mem hX
            simp only [fig4TightInst, List.mem_cons, List.not_mem_nil, or_false] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hX h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exfalso
              have hne : fig4I5 ≠ fig4I4 := by
                intro h; have := congrArg HalfOpenInterval.start h
                unfold fig4I5 fig4I4 at this; norm_num at this
              exact hS.feasible.not_conflicts hX h4 hne h45.symm
            · exfalso
              have hne : fig4I6 ≠ fig4I4 := by
                intro h; have := congrArg HalfOpenInterval.start h
                unfold fig4I6 fig4I4 at this; norm_num at this
              exact hS.feasible.not_conflicts hX h4 hne h46.symm
          exact le_trans (Finset.card_le_card hsub) (by
            have hle1 := Finset.card_insert_le fig4I2 {fig4I4, fig4I3}
            have hle2 := Finset.card_insert_le fig4I4 {fig4I3}
            simp at hle2
            omega)
        · have hsub : S ⊆ {fig4I2, fig4I5, fig4I6, fig4I3} := by
            intro X hX
            have hmem := hS.mem hX
            simp only [fig4TightInst, List.mem_cons, List.not_mem_nil, or_false] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hX h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd hX h4
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          exact le_trans (Finset.card_le_card hsub) (by
            have hle1 := Finset.card_insert_le fig4I2 {fig4I5, fig4I6, fig4I3}
            have hle2 := Finset.card_insert_le fig4I5 {fig4I6, fig4I3}
            have hle3 := Finset.card_insert_le fig4I6 {fig4I3}
            simp at hle3
            omega)
    · let opt4 : Finset HalfOpenInterval := {fig4I2, fig4I5, fig4I6, fig4I3}
      have hcard4 : opt4.card = 4 := by
        have hne25 : fig4I2 ≠ fig4I5 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I2 fig4I5 at this; norm_num at this
        have hne26 : fig4I2 ≠ fig4I6 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I2 fig4I6 at this; norm_num at this
        have hne23 : fig4I2 ≠ fig4I3 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I2 fig4I3 at this; norm_num at this
        have hne56 : fig4I5 ≠ fig4I6 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I5 fig4I6 at this; norm_num at this
        have hne53 : fig4I5 ≠ fig4I3 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I5 fig4I3 at this; norm_num at this
        have hne63 : fig4I6 ≠ fig4I3 := fun h ↦ by
          have := congrArg HalfOpenInterval.start h; unfold fig4I6 fig4I3 at this; norm_num at this
        simp [opt4, hne25, hne26, hne23, hne56, hne53, hne63]
      have hfe4 : IsFeasibleFor fig4TightInst opt4 := by
        refine IsFeasibleFor.mk ?_ ?_
        · intro X hX
          simp only [opt4, Finset.mem_insert, Finset.mem_singleton] at hX
          simp only [fig4TightInst, List.mem_cons, List.not_mem_nil, or_false]
          rcases hX with rfl | rfl | rfl | rfl <;> tauto
        · rw [isFeasible_iff]
          intro X hX Y hY hne
          simp only [opt4, Finset.mem_insert, Finset.mem_singleton] at hX hY
          rcases hX with rfl | rfl | rfl | rfl <;>
            rcases hY with rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hne
            | (rw [HalfOpenInterval.not_conflicts_iff]
               simp only [fig4I2, fig4I5, fig4I6, fig4I3]; norm_num)
      rw [← hcard4]
      exact card_le_optSize_of_isFeasibleFor hfe4
  · have hs1 : algSub.step ∅ fig4I1 = {fig4I1} := by
      rw [algSub_step_of_no_conflict (by simp)]
      ext K
      rw [mem_takeInterval_iff]
      simp
    have hs2 : algSub.step {fig4I1} fig4I2 = {fig4I1} :=
      algSub_step_of_reject ⟨fig4I1, Finset.mem_singleton_self _, h12⟩
        (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hn12)
    have hs3 : algSub.step {fig4I1} fig4I3 = {fig4I1} :=
      algSub_step_of_reject ⟨fig4I1, Finset.mem_singleton_self _, h13⟩
        (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hn13)
    have hs4 : algSub.step {fig4I1} fig4I4 = {fig4I4} := by
      ext K
      rw [algSub_step_of_properSubsumes (isFeasible_singleton fig4I1)
        (Finset.mem_singleton_self _) h14, Finset.mem_singleton]
      simp
    have hs5 : algSub.step {fig4I4} fig4I5 = {fig4I4} :=
      algSub_step_of_reject ⟨fig4I4, Finset.mem_singleton_self _, h45⟩
        (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hn45)
    have hs6 : algSub.step {fig4I4} fig4I6 = {fig4I4} :=
      algSub_step_of_reject ⟨fig4I4, Finset.mem_singleton_self _, h46⟩
        (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hn46)
    have hrun : algSub.run fig4TightInst = {fig4I4} := by
      rw [DetMemAlg.run_eq, fig4TightInst]
      simp only [DetMemAlg.runFrom_cons, DetMemAlg.runFrom_nil, hs1, hs2, hs3, hs4, hs5, hs6]
    rw [hrun, Finset.card_singleton]

end Papers.arxiv_2303_06127

end
