module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.PagingDefs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paging Upper Bounds (`thm:rmark-general` & `intro-theorem:random-mark`)

This module proves the competitiveness upper bounds of Section 3 (`sec:pagining`) of
`arXiv:2302.05366` for RandomMark augmented with the Unmarked Longest-Forward-Distance oracle
`O_{ULFD}` under Randomly Infused Advice:

1. **Monotone coupling (`randomMark_expectedCost_le_markingStrategy`)**: RandomMark with `O_{ULFD}`
   is stochastically dominated step-by-step by `Cslib.DataStructure.Paging.markingStrategy`,
   inheriting its `2 * H_k` bound (and `H_k` when `|P| ≤ k + 1`).
2. **Vanishing-page potential (`randomMark_expectedCost_le_inv_alpha_mul_cleanCount`)**: for
   `0 < α ≤ 1`, the expected number of page faults is at most `(1 / α) * cleanCount`, yielding
   `2 / α` in general (and `1 / α` when `|P| ≤ k + 1`).
3. **Main results**: `randomMark_competitive` (`thm:rmark-general`, `main.tex:607-616`),
   `intro_randomMark_competitive` (`intro-theorem:random-mark`, `main.tex:266-272`), and
   `randomMark_competitive_of_card_le` (`main.tex:688`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.DataStructure.Online
open Cslib.DataStructure.Paging
open Cslib.Probability.PMF

section RandomMarkUpperBounds

variable {P : Type} [DecidableEq P]

private theorem tsum_pure_mul {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun x hx => by simp [PMF.pure_apply, hx])]
  simp

private theorem mix_same {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ≥0∞) :
    ENNReal.ofReal α * x + ENNReal.ofReal (1 - α) * x = x := by
  rw [← add_mul, ← ENNReal.ofReal_add hα0 (by linarith)]
  norm_num

/-! ### Part 1: Monotone coupling to `Cslib.DataStructure.Paging.markingStrategy` (`2 H_k` bound) -/

/-- Exact monotone coupling predicate between RandomMark-with-`O_{ULFD}` cache `A` and unaugmented
`markingStrategy` cache `B`: both are `CacheCompat` with `tr`, and every unrequested stale page
appearing later in the current phase that is in `B` is also in `A`. -/
private def Coupled (tr : MarkTracker P) (phaseSet : Finset P) (A B : Finset P) : Prop :=
  CacheCompat tr A ∧ CacheCompat tr B ∧
    B ∩ (tr.stale ∩ phaseSet) ⊆ A ∩ (tr.stale ∩ phaseSet)

private theorem exists_evict_bijection {U A' B' : Finset P}
    (hcard : A'.card = B'.card) (hsub : B' ∩ U ⊆ A' ∩ U) :
    ∃ φ : B' → A', Function.Bijective φ ∧
      ∀ e : B', (e : P) ∈ U → (φ e : P) = (e : P) := by
  classical
  let K : Finset P := B' ∩ U
  have hKB : K ⊆ B' := Finset.inter_subset_left
  have hKA : K ⊆ A' := hsub.trans Finset.inter_subset_left
  have hdiff_card : (B' \ K).card = (A' \ K).card := by
    have h1 := Finset.card_sdiff_of_subset hKB
    have h2 := Finset.card_sdiff_of_subset hKA
    omega
  let eDiff : ↥(B' \ K) ≃ ↥(A' \ K) := Fintype.equivOfCardEq (by simp [hdiff_card])
  let φ : B' → A' := fun x =>
    if hx : (x : P) ∈ K then
      ⟨x.1, hKA hx⟩
    else
      let y := eDiff ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  refine ⟨φ, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      have hval : (φ x₁ : P) = (φ x₂ : P) := congrArg Subtype.val heq
      dsimp only [φ] at hval
      split_ifs at hval with h1 h2 h2
      · exact Subtype.ext hval
      · exfalso
        have hy := (Finset.mem_sdiff.mp (eDiff ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, h2⟩⟩).2).2
        exact hy (hval ▸ h1)
      · exfalso
        have hy := (Finset.mem_sdiff.mp (eDiff ⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, h1⟩⟩).2).2
        exact hy (hval.symm ▸ h2)
      · have heq' : eDiff ⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, h1⟩⟩ =
            eDiff ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, h2⟩⟩ := Subtype.ext hval
        have hinj := eDiff.injective heq'
        exact Subtype.ext (congrArg (fun z : ↥(B' \ K) => (z : P)) hinj)
    · intro y
      by_cases hy : (y : P) ∈ K
      · refine ⟨⟨y.1, hKB hy⟩, ?_⟩
        simp [φ, hy]
      · let x := eDiff.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
        have hxK : x.1 ∉ K := (Finset.mem_sdiff.mp x.2).2
        refine ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, ?_⟩
        apply Subtype.ext
        simp only [φ, hxK, ↓reduceDIte]
        have happly : eDiff ⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hxK⟩⟩ =
            ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩ := eDiff.apply_symm_apply _
        exact congrArg (fun z : ↥(A' \ K) => (z : P)) happly
  · intro e heU
    have heK : (e : P) ∈ K := Finset.mem_inter.mpr ⟨e.2, heU⟩
    simp [φ, heK]

private theorem tsum_uniformOfFinset_map_le {β : Type*}
    {A' B' : Finset β} (hA : A'.Nonempty) (hB : B'.Nonempty) (hcard : A'.card = B'.card)
    (φ : B' → A') (hbij : Function.Bijective φ)
    {f g : β → ℝ≥0∞} (hle : ∀ b : B', f (φ b).1 ≤ g b.1) :
    (∑' a, uniformOfFinset A' hA a * f a) ≤ ∑' b, uniformOfFinset B' hB b * g b := by
  classical
  have h1 : (∑' a, uniformOfFinset A' hA a * f a) =
      ∑ a ∈ A'.attach, (A'.card : ℝ≥0∞)⁻¹ * f a.1 := by
    rw [tsum_eq_sum (s := A') (fun x hx => by simp [uniformOfFinset_apply, hx])]
    rw [← Finset.sum_attach A' (fun a => uniformOfFinset A' hA a * f a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [uniformOfFinset_apply, a.2]
  have h2 : (∑' b, uniformOfFinset B' hB b * g b) =
      ∑ b ∈ B'.attach, (B'.card : ℝ≥0∞)⁻¹ * g b.1 := by
    rw [tsum_eq_sum (s := B') (fun x hx => by simp [uniformOfFinset_apply, hx])]
    rw [← Finset.sum_attach B' (fun b => uniformOfFinset B' hB b * g b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [uniformOfFinset_apply, b.2]
  rw [h1, h2, hcard]
  have hsum : (∑ a ∈ A'.attach, (B'.card : ℝ≥0∞)⁻¹ * f a.1) =
      ∑ b ∈ B'.attach, (B'.card : ℝ≥0∞)⁻¹ * f (φ b).1 := by
    symm
    refine Finset.sum_bij (fun b _ => φ b) (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ h => hbij.1 h) (fun a _ => by
        obtain ⟨b, rfl⟩ := hbij.2 a
        exact ⟨b, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_right (hle b) _

private theorem expectedAdditiveFrom_le_markingStrategy {k : ℕ} (hk : 0 < k) {s₀ : Finset P}
    (hs₀ : ValidCache k s₀) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (remReqs pastReqs : List P) (pastAns : List (Finset P)) (B : Finset P),
      let tr := runTracker k (initTracker s₀) pastReqs
      Coupled tr (splitAtPhaseReset k tr remReqs).1.toFinset (pastAns.getLastD s₀) B →
      expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
        α hα0 hα1 pastReqs remReqs pastAns ≤
      (markingStrategy k hk).expectedCostFrom ⟨B, tr.marked⟩ remReqs := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns B _ _
    rw [expectedAdditiveFrom_nil]
    exact bot_le
  | cons p rs ih =>
    intro pastReqs pastAns B tr hcoup
    have htr : ValidTracker k tr := by
      have hrun : ∀ (l : List P) (t : MarkTracker P),
          ValidTracker k t → ValidTracker k (runTracker k t l) := by
        intro l
        induction l with
        | nil => intro t ht; exact ht
        | cons x xs ihl => intro t ht; exact ihl _ (validTracker_step hk ht x)
      exact hrun pastReqs _ (validTracker_init hs₀)
    have htr_next : runTracker k (initTracker s₀) (pastReqs ++ [p]) = stepTracker k tr p := by
      have hrun_app :
          ∀ (l₁ l₂ : List P) (t : MarkTracker P),
            runTracker k t (l₁ ++ l₂) = runTracker k (runTracker k t l₁) l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro _ _; rfl
        | cons x xs ihl => intro l₂ t; exact ihl l₂ (stepTracker k t x)
      exact hrun_app pastReqs [p] (initTracker s₀)
    set A := pastAns.getLastD s₀ with hA_def
    obtain ⟨hcA, hcB, hBA⟩ := hcoup
    have hcardA_le : A.card ≤ k := hcA.2.2 ▸ htr.2.2.2.1
    have hih_apply : ∀ A' B',
        Coupled (stepTracker k tr p)
          (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset A' B' →
        expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
          α hα0 hα1 (pastReqs ++ [p]) rs (pastAns ++ [A']) ≤
        (markingStrategy k hk).expectedCostFrom ⟨B', (stepTracker k tr p).marked⟩ rs := by
      intro A' B' hc'
      have h := ih (pastReqs ++ [p]) (pastAns ++ [A']) B'
      dsimp only at h
      rw [htr_next] at h
      have hlast : (pastAns ++ [A']).getLastD s₀ = A' := by simp
      rw [hlast] at h
      exact h hc'
    rw [expectedAdditiveFrom_cons, BehavioralStrategy.expectedCostFrom_cons]
    simp only [markingStrategy, problem, pagingStepCostFn_eq_stepCost]
    rw [tsum_mixPMF_mul]
    by_cases hpM : p ∈ tr.marked
    · have hpA : p ∈ A := hcA.1 hpM
      have hpB : p ∈ B := hcB.1 hpM
      have hst : stepTracker k tr p = tr := by simp [stepTracker, hpM]
      have hmark_ins : insert p tr.marked = tr.marked := Finset.insert_eq_of_mem hpM
      have hphase_sub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset ⊆
          (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
        have hnr : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by simp [hpM]
        rw [splitAtPhaseReset_cons_of_not_reset hnr]
        simp only [List.toFinset_cons]
        exact Finset.subset_insert _ _
      have hc' : Coupled (stepTracker k tr p)
          (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset A B := by
        have hphase_sub' : (splitAtPhaseReset k tr rs).1.toFinset ⊆
            (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
          rwa [hst] at hphase_sub
        rw [hst]
        refine ⟨hcA, hcB, fun x hx => ?_⟩
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxSP⟩
        rcases Finset.mem_inter.mp hxSP with ⟨hxS, hxP⟩
        have hxA := hBA (Finset.mem_inter.mpr ⟨hxB, Finset.mem_inter.mpr ⟨hxS, hphase_sub' hxP⟩⟩)
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, hxSP⟩
      have hmk : markingStep k ⟨B, tr.marked⟩ p = PMF.pure ⟨B, tr.marked⟩ := by
        simp [markingStep, hpB, hmark_ins]
      rw [randomMarkAlg_step_mem hpA, oracleULFD_step_mem hpA, hmk,
        tsum_pure_mul, tsum_pure_mul, ← hA_def,
        stepCost_of_mem hpA, stepCost_of_mem hpB, Nat.cast_zero, zero_add, zero_add,
        mix_same hα0 hα1]
      have hle := hih_apply A B hc'
      rwa [hst] at hle
    · by_cases ht0 : tr.staleCached = 0
      · have hAeq : A = tr.marked := cacheCompat_eq_marked_of_zero hcA ht0
        have hBeq : B = tr.marked := cacheCompat_eq_marked_of_zero hcB ht0
        have hpA : p ∉ A := hAeq ▸ hpM
        have hpB : p ∉ B := hBeq ▸ hpM
        by_cases hlt : tr.marked.card < k
        · have hst : stepTracker k tr p = ⟨insert p tr.marked, ∅, 0⟩ := by
            simp [stepTracker, hpM, ht0, hlt]
          have hc' : Coupled (stepTracker k tr p)
              (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
              (insert p A) (insert p B) := by
            rw [hst, hAeq, hBeq]
            exact ⟨⟨Finset.Subset.refl _, by simp, by simp⟩,
              ⟨Finset.Subset.refl _, by simp, by simp⟩, by simp⟩
          have hltA : (pastAns.getLastD s₀).card < k := by rw [← hA_def, hAeq]; exact hlt
          have hmk : markingStep k ⟨B, tr.marked⟩ p =
              PMF.pure ⟨insert p B, insert p tr.marked⟩ := by
            simp only [markingStep, hBeq, hpM, ↓reduceIte, hlt]
          rw [randomMarkAlg_step_lt hpA hltA, oracleULFD_step_lt hpA hltA, hmk,
            tsum_pure_mul, tsum_pure_mul, ← hA_def,
            stepCost_of_notMem hpA, stepCost_of_notMem hpB, Nat.cast_one, mix_same hα0 hα1]
          have hle := hih_apply (insert p A) (insert p B) hc'
          rw [hst] at hle
          exact add_le_add_right hle 1
        · have hMcard : tr.marked.card = k := le_antisymm (by rw [← hAeq]; exact hcardA_le)
            (Nat.not_lt.mp hlt)
          have hst : stepTracker k tr p = ⟨{p}, tr.marked, k - 1⟩ := by
            simp [stepTracker, hpM, ht0, hlt]
          have hneM : tr.marked.Nonempty := Finset.card_pos.mp (hMcard ▸ hk)
          have hmk : markingStep k ⟨B, tr.marked⟩ p =
              (uniformOfFinset tr.marked hneM).map
                (fun e => ⟨insert p (tr.marked.erase e), {p}⟩) := by
            simp only [markingStep, hBeq, hpM, ↓reduceIte, hlt, Finset.Subset.refl,
              Finset.sdiff_empty, dite_eq_left hneM]
            rfl
          let eO := ulfdPick rs tr.marked hneM
          have heO_mem : eO ∈ tr.marked := ulfdPick_mem rs tr.marked hneM
          have hvan := exists_vanishing_at_reset hk htr ht0 hMcard (rs := rs) hpM
          have heO_not : eO ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
            have happ := splitAtPhaseReset_append k (stepTracker k tr p) rs
            have h := ulfdPick_notMem_prefix
              (pref := (splitAtPhaseReset k (stepTracker k tr p) rs).1)
              (rest := (splitAtPhaseReset k (stepTracker k tr p) rs).2) hneM hvan
            simpa only [happ] using h
          have hc_of_e : ∀ e ∈ tr.marked,
              CacheCompat (stepTracker k tr p) (insert p (tr.marked.erase e)) := by
            intro e he
            rw [hst]
            refine ⟨by simp, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxe
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
              · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hxe)
            · dsimp only
              rw [card_insert_erase_of_notMem hpM he, hMcard, Finset.card_singleton]
              omega
          rw [randomMarkAlg_step_reset hAeq hpM hlt hneM,
            oracleULFD_step_reset hAeq hpM hlt hneM, hmk,
            tsum_pure_mul, tsum_map_mul, tsum_map_mul]
          simp only [← hA_def, stepCost_of_notMem hpA, stepCost_of_notMem hpB, Nat.cast_one]
          have h_orc_le :
              (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                (oracleULFD k s₀) α hα0 hα1 (pastReqs ++ [p]) rs
                (pastAns ++ [insert p (tr.marked.erase eO)])) ≤
              ∑' e, uniformOfFinset tr.marked hneM e *
                (1 + (markingStrategy k hk).expectedCostFrom
                  ⟨insert p (tr.marked.erase e), {p}⟩ rs) := by
            refine le_tsum_pmf_mul_of_support _ fun e he => ?_
            have heM : e ∈ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp he
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
                (insert p (tr.marked.erase eO)) (insert p (tr.marked.erase e)) := by
              refine ⟨hc_of_e eO heO_mem, hc_of_e e heM, fun x hx => ?_⟩
              have heO_not' : eO ∉ (splitAtPhaseReset k ⟨{p}, tr.marked, k - 1⟩ rs).1 := by
                rwa [← hst]
              rw [hst] at hx ⊢
              dsimp only at hx ⊢
              rcases Finset.mem_inter.mp hx with ⟨_, hxMP⟩
              rcases Finset.mem_inter.mp hxMP with ⟨hxM, hxP⟩
              have hxeO : x ≠ eO := fun h => heO_not' (h ▸ List.mem_toFinset.mp hxP)
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxeO, hxM⟩), hxMP⟩
            have hle := hih_apply (insert p (tr.marked.erase eO))
              (insert p (tr.marked.erase e)) hc'
            rw [hst] at hle
            exact add_le_add_right hle 1
          have h_rand_le :
              (∑' e, uniformOfFinset tr.marked hneM e *
                (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                  (oracleULFD k s₀) α hα0 hα1 (pastReqs ++ [p]) rs
                  (pastAns ++ [insert p (tr.marked.erase e)]))) ≤
              ∑' e, uniformOfFinset tr.marked hneM e *
                (1 + (markingStrategy k hk).expectedCostFrom
                  ⟨insert p (tr.marked.erase e), {p}⟩ rs) := by
            refine tsum_pmf_mul_le_tsum_of_support _ fun e he => ?_
            have heM : e ∈ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp he
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
                (insert p (tr.marked.erase e)) (insert p (tr.marked.erase e)) :=
              ⟨hc_of_e e heM, hc_of_e e heM, Finset.Subset.refl _⟩
            have hle := hih_apply (insert p (tr.marked.erase e))
              (insert p (tr.marked.erase e)) hc'
            rw [hst] at hle
            exact add_le_add_right hle 1
          calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _
              ≤ ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _ :=
                add_le_add (mul_le_mul_right h_orc_le _) (mul_le_mul_right h_rand_le _)
            _ = _ := mix_same hα0 hα1 _
      · have htpos : 0 < tr.staleCached := Nat.pos_of_ne_zero ht0
        have hsum : tr.marked.card + tr.staleCached = k := htr.2.2.2.2 htpos
        have hAcard : A.card = k := hcA.2.2.trans hsum
        have hBcard : B.card = k := hcB.2.2.trans hsum
        have hnotltA : ¬ A.card < k := by omega
        have hnotltB : ¬ B.card < k := by omega
        have hA_nsub : ¬ A ⊆ tr.marked := fun hsub => by
          have := Finset.card_le_card hsub; omega
        have hB_nsub : ¬ B ⊆ tr.marked := fun hsub => by
          have := Finset.card_le_card hsub; omega
        have hunmA : (A \ tr.marked).Nonempty := Finset.card_pos.mp
          (by rw [cacheCompat_sdiff_card hcA]; exact htpos)
        have hunmB : (B \ tr.marked).Nonempty := Finset.card_pos.mp
          (by rw [cacheCompat_sdiff_card hcB]; exact htpos)
        have hphase_eq : (splitAtPhaseReset k tr (p :: rs)).1 =
            p :: (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
          have hnr : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by omega
          rw [splitAtPhaseReset_cons_of_not_reset hnr]
        have hphase_sub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset ⊆
            (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
          rw [hphase_eq]; intro x hx; simp [hx]
        have hp_in_phase : p ∈ (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
          rw [hphase_eq]; simp
        have hmarked_next : (stepTracker k tr p).marked = insert p tr.marked := by
          unfold stepTracker; split_ifs <;> simp_all
        have hstale_next_sub : (stepTracker k tr p).stale ⊆ tr.stale := by
          unfold stepTracker
          simp only [hpM, ↓reduceIte, ht0]
          split_ifs
          · exact Finset.erase_subset p tr.stale
          · exact Finset.Subset.refl _
        have hp_not_stale_next : p ∉ (stepTracker k tr p).stale := by
          unfold stepTracker
          simp only [hpM, ↓reduceIte, ht0]
          split_ifs with hpS
          · exact Finset.notMem_erase p tr.stale
          · exact hpS
        by_cases hpA : p ∈ A
        · rw [randomMarkAlg_step_mem hpA, oracleULFD_step_mem hpA,
            tsum_pure_mul, ← hA_def,
            stepCost_of_mem hpA, Nat.cast_zero, zero_add, mix_same hα0 hα1]
          have hpS : p ∈ tr.stale := by
            rcases Finset.mem_union.mp (hcA.2.1 hpA) with hxm | hxs
            · exact absurd hxm hpM
            · exact hxs
          have hst : stepTracker k tr p = ⟨insert p tr.marked, tr.stale.erase p,
              tr.staleCached - 1⟩ := by simp [stepTracker, hpM, ht0, hpS]
          have hcA' : CacheCompat (stepTracker k tr p) A := by
            rw [hst]
            refine ⟨Finset.insert_subset hpA hcA.1, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_union.mp (hcA.2.1 hx) with hxm | hxs
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxm)
              · by_cases hxp : x = p
                · exact Finset.mem_union_left _ (hxp ▸ Finset.mem_insert_self _ _)
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxs⟩)
            · dsimp only
              rw [Finset.card_insert_of_notMem hpM, hcA.2.2]
              omega
          by_cases hpB : p ∈ B
          · have hmk : markingStep k ⟨B, tr.marked⟩ p =
                PMF.pure ⟨B, insert p tr.marked⟩ := by simp [markingStep, hpB]
            rw [hmk, tsum_pure_mul, stepCost_of_mem hpB, Nat.cast_zero, zero_add]
            have hcB' : CacheCompat (stepTracker k tr p) B := by
              rw [hst]
              refine ⟨Finset.insert_subset hpB hcB.1, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_union.mp (hcB.2.1 hx) with hxm | hxs
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxm)
                · by_cases hxp : x = p
                  · exact Finset.mem_union_left _ (hxp ▸ Finset.mem_insert_self _ _)
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxs⟩)
              · dsimp only
                rw [Finset.card_insert_of_notMem hpM, hcB.2.2]
                omega
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset A B := by
              refine ⟨hcA', hcB', fun x hx => ?_⟩
              rcases Finset.mem_inter.mp hx with ⟨hxB, hxSP⟩
              rcases Finset.mem_inter.mp hxSP with ⟨hxS', hxP'⟩
              have hxA := hBA (Finset.mem_inter.mpr
                ⟨hxB, Finset.mem_inter.mpr ⟨hstale_next_sub hxS', hphase_sub hxP'⟩⟩)
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, hxSP⟩
            have hle := hih_apply A B hc'
            rwa [hmarked_next] at hle
          · have hmk : markingStep k ⟨B, tr.marked⟩ p =
                (uniformOfFinset (B \ tr.marked) hunmB).map
                  (fun e => ⟨insert p (B.erase e), insert p tr.marked⟩) := by
              simp only [markingStep, hpB, ↓reduceIte, hnotltB, hB_nsub, dite_eq_left hunmB]
            rw [hmk, tsum_map_mul]
            refine le_tsum_pmf_mul_of_support _ fun e he => ?_
            have heB : e ∈ B \ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp he
            have hcB' : CacheCompat (stepTracker k tr p) (insert p (B.erase e)) :=
              cacheCompat_replace hcB htpos hpB heB
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
                A (insert p (B.erase e)) := by
              refine ⟨hcA', hcB', fun x hx => ?_⟩
              rcases Finset.mem_inter.mp hx with ⟨hxB', hxSP'⟩
              rcases Finset.mem_inter.mp hxSP' with ⟨hxS', hxP'⟩
              have hxp : x ≠ p := fun h => hp_not_stale_next (h ▸ hxS')
              have hxB : x ∈ B := by
                rcases Finset.mem_insert.mp hxB' with rfl | hxe
                · exact absurd rfl hxp
                · exact Finset.mem_of_mem_erase hxe
              have hxA := hBA (Finset.mem_inter.mpr
                ⟨hxB, Finset.mem_inter.mpr ⟨hstale_next_sub hxS', hphase_sub hxP'⟩⟩)
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, hxSP'⟩
            have hle := hih_apply A (insert p (B.erase e)) hc'
            rw [hmarked_next] at hle
            exact hle.trans le_add_self
        · have hpB : p ∉ B := by
            intro hpB
            have hpS : p ∈ tr.stale := by
              rcases Finset.mem_union.mp (hcB.2.1 hpB) with hxm | hxs
              · exact absurd hxm hpM
              · exact hxs
            have hpA' := hBA (Finset.mem_inter.mpr
              ⟨hpB, Finset.mem_inter.mpr ⟨hpS, hp_in_phase⟩⟩)
            exact hpA (Finset.mem_inter.mp hpA').1
          let eO := ulfdPick rs (A \ tr.marked) hunmA
          have hmk : markingStep k ⟨B, tr.marked⟩ p =
              (uniformOfFinset (B \ tr.marked) hunmB).map
                (fun e => ⟨insert p (B.erase e), insert p tr.marked⟩) := by
            simp only [markingStep, hpB, ↓reduceIte, hnotltB, hB_nsub, dite_eq_left hunmB]
          have heO_mem : eO ∈ A \ tr.marked := ulfdPick_mem rs (A \ tr.marked) hunmA
          have hvan := exists_vanishing_in_cache hk htr hcA htpos (rs := rs) hpA
          have heO_not : eO ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
            have hvan' : ∃ v ∈ A \ tr.marked,
                v ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
              rcases hvan with ⟨v, hv1, hv2⟩
              rw [hphase_eq] at hv2
              exact ⟨v, hv1, fun h => hv2 (List.mem_cons_of_mem p h)⟩
            have happ := splitAtPhaseReset_append k (stepTracker k tr p) rs
            have h := ulfdPick_notMem_prefix
              (pref := (splitAtPhaseReset k (stepTracker k tr p) rs).1)
              (rest := (splitAtPhaseReset k (stepTracker k tr p) rs).2) hunmA hvan'
            simpa only [happ] using h
          rw [randomMarkAlg_step_mid hpA hnotltA hA_nsub hunmA,
            oracleULFD_step_mid hpA hnotltA hA_nsub hunmA, hmk,
            tsum_pure_mul, tsum_map_mul, tsum_map_mul]
          simp only [← hA_def, stepCost_of_notMem hpA, stepCost_of_notMem hpB, Nat.cast_one]
          have h_orc_le :
              (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                (oracleULFD k s₀) α hα0 hα1 (pastReqs ++ [p]) rs
                (pastAns ++ [insert p (A.erase eO)])) ≤
              ∑' e, uniformOfFinset (B \ tr.marked) hunmB e *
                (1 + (markingStrategy k hk).expectedCostFrom
                  ⟨insert p (B.erase e), insert p tr.marked⟩ rs) := by
            refine le_tsum_pmf_mul_of_support _ fun eB heB_sup => ?_
            have heB : eB ∈ B \ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp heB_sup
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
                (insert p (A.erase eO)) (insert p (B.erase eB)) := by
              refine ⟨cacheCompat_replace hcA htpos hpA heO_mem,
                cacheCompat_replace hcB htpos hpB heB, fun x hx => ?_⟩
              rcases Finset.mem_inter.mp hx with ⟨hxB', hxSP'⟩
              rcases Finset.mem_inter.mp hxSP' with ⟨hxS', hxP'⟩
              have hxp : x ≠ p := fun h => hp_not_stale_next (h ▸ hxS')
              have hxB : x ∈ B := by
                rcases Finset.mem_insert.mp hxB' with rfl | hxe
                · exact absurd rfl hxp
                · exact Finset.mem_of_mem_erase hxe
              have hxA : x ∈ A := (Finset.mem_inter.mp (hBA (Finset.mem_inter.mpr
                ⟨hxB, Finset.mem_inter.mpr ⟨hstale_next_sub hxS', hphase_sub hxP'⟩⟩))).1
              have hxeO : x ≠ eO := fun h => heO_not (h ▸ List.mem_toFinset.mp hxP')
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxeO, hxA⟩), hxSP'⟩
            have hle := hih_apply (insert p (A.erase eO)) (insert p (B.erase eB)) hc'
            rw [hmarked_next] at hle
            exact add_le_add_right hle 1
          let U := tr.stale ∩ (splitAtPhaseReset k tr (p :: rs)).1.toFinset
          have hcard_eq : (A \ tr.marked).card = (B \ tr.marked).card := by
            rw [cacheCompat_sdiff_card hcA, cacheCompat_sdiff_card hcB]
          have hsub_sdiff : (B \ tr.marked) ∩ U ⊆ (A \ tr.marked) ∩ U := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxBm, hxU⟩
            rcases Finset.mem_sdiff.mp hxBm with ⟨hxB, hxm⟩
            have hxA := (Finset.mem_inter.mp (hBA (Finset.mem_inter.mpr ⟨hxB, hxU⟩))).1
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hxm⟩, hxU⟩
          obtain ⟨φ, hbij, hfix⟩ := exists_evict_bijection hcard_eq hsub_sdiff
          have h_rand_le :
              (∑' eA, uniformOfFinset (A \ tr.marked) hunmA eA *
                (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                  (oracleULFD k s₀) α hα0 hα1 (pastReqs ++ [p]) rs
                  (pastAns ++ [insert p (A.erase eA)]))) ≤
              ∑' eB, uniformOfFinset (B \ tr.marked) hunmB eB *
                (1 + (markingStrategy k hk).expectedCostFrom
                  ⟨insert p (B.erase eB), insert p tr.marked⟩ rs) := by
            refine tsum_uniformOfFinset_map_le hunmA hunmB hcard_eq φ hbij fun eB => ?_
            have hc' : Coupled (stepTracker k tr p)
                (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset
                (insert p (A.erase (φ eB).1)) (insert p (B.erase eB.1)) := by
              refine ⟨cacheCompat_replace hcA htpos hpA (φ eB).2,
                cacheCompat_replace hcB htpos hpB eB.2, fun x hx => ?_⟩
              rcases Finset.mem_inter.mp hx with ⟨hxB', hxSP'⟩
              rcases Finset.mem_inter.mp hxSP' with ⟨hxS', hxP'⟩
              have hxp : x ≠ p := fun h => hp_not_stale_next (h ▸ hxS')
              have hxBe : x ∈ B.erase eB.1 := by
                rcases Finset.mem_insert.mp hxB' with rfl | hxe
                · exact absurd rfl hxp
                · exact hxe
              have hxeB : x ≠ eB.1 := (Finset.mem_erase.mp hxBe).1
              have hxB : x ∈ B := Finset.mem_of_mem_erase hxBe
              have hxU : x ∈ U := Finset.mem_inter.mpr ⟨hstale_next_sub hxS', hphase_sub hxP'⟩
              have hxA : x ∈ A := (Finset.mem_inter.mp (hBA (Finset.mem_inter.mpr ⟨hxB, hxU⟩))).1
              have hx_ne_phi : x ≠ (φ eB).1 := by
                intro heq
                by_cases heU : eB.1 ∈ U
                · rw [hfix eB heU] at heq
                  exact hxeB heq
                · have hxBm : x ∈ B \ tr.marked := Finset.mem_sdiff.mpr
                    ⟨hxB, fun hxm => (Finset.disjoint_left.mp htr.1) hxm (hstale_next_sub hxS')⟩
                  have hphi_x : φ ⟨x, hxBm⟩ = φ eB :=
                    Subtype.ext ((hfix ⟨x, hxBm⟩ hxU).trans heq)
                  have hxeq := congrArg (fun z : ↥(B \ tr.marked) => (z : P)) (hbij.1 hphi_x)
                  exact hxeB hxeq
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_phi, hxA⟩), hxSP'⟩
            have hle := hih_apply (insert p (A.erase (φ eB).1))
              (insert p (B.erase eB.1)) hc'
            rw [hmarked_next] at hle
            exact add_le_add_right hle 1
          calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _
              ≤ ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _ :=
                add_le_add (mul_le_mul_right h_orc_le _) (mul_le_mul_right h_rand_le _)
            _ = _ := mix_same hα0 hα1 _

/-- **Coupling bound**: RandomMark with `oracleULFD` never exceeds the expected cost of unaugmented
`Cslib.DataStructure.Paging.markingStrategy`. -/
theorem randomMark_expectedCost_le_markingStrategy {k : ℕ} (hk : 0 < k) {s₀ : Finset P}
    (hs₀ : ValidCache k s₀) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List P) :
    expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1 σ ≤
      (markingStrategy k hk).expectedCost s₀ σ := by
  rw [pagingGame_expectedCost_eq (isValidPagingRIA_randomMark hk hs₀)]
  have hc : Coupled (initTracker s₀) (splitAtPhaseReset k (initTracker s₀) σ).1.toFinset s₀ s₀ :=
    ⟨cacheCompat_init s₀, cacheCompat_init s₀, Finset.Subset.refl _⟩
  exact expectedAdditiveFrom_le_markingStrategy hk hs₀ α hα0 hα1 σ [] [] s₀ hc

/-! ### Part 2: Vanishing-page potential induction (`2 / α` bound) -/

/-- Remaining-fault potential `|(phaseTailSet \ C)| + futureCleanCount` for the `1 / α` bound. -/
private def riaPotential (k : ℕ) (tr : MarkTracker P) (C : Finset P) (rs : List P) : ℕ :=
  ((splitAtPhaseReset k tr rs).1.toFinset \ C).card + futureCleanCount k tr rs

private theorem card_sdiff_insert_erase_le {S C : Finset P} {p e : P} (hpS : p ∈ S) (hpC : p ∉ C) :
    (S \ insert p (C.erase e)).card ≤ (S \ C).card := by
  by_cases heS : e ∈ S
  · have hsub : S \ insert p (C.erase e) ⊆ insert e ((S \ C).erase p) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
      by_cases hxe : x = e
      · exact hxe ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ?_)
        refine ⟨fun h => hxnot (h ▸ Finset.mem_insert_self _ _), Finset.mem_sdiff.mpr ⟨hxS, ?_⟩⟩
        intro hxC
        exact hxnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxe, hxC⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le e ((S \ C).erase p)
    have h3 : ((S \ C).erase p).card + 1 = (S \ C).card :=
      Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hpS, hpC⟩)
    omega
  · have hsub : S \ insert p (C.erase e) ⊆ (S \ C).erase p := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
      refine Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ Finset.mem_insert_self _ _),
        Finset.mem_sdiff.mpr ⟨hxS, ?_⟩⟩
      intro hxC
      have hxe : x ≠ e := fun h => heS (h ▸ hxS)
      exact hxnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxe, hxC⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_erase_le)

private theorem card_sdiff_insert_erase_lt {S C : Finset P} {p e : P}
    (hpS : p ∈ S) (hpC : p ∉ C) (heS : e ∉ S) :
    (S \ insert p (C.erase e)).card + 1 ≤ (S \ C).card := by
  have hsub : S \ insert p (C.erase e) ⊆ (S \ C).erase p := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
    refine Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ Finset.mem_insert_self _ _),
      Finset.mem_sdiff.mpr ⟨hxS, ?_⟩⟩
    intro hxC
    have hxe : x ≠ e := fun h => heS (h ▸ hxS)
    exact hxnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxe, hxC⟩))
  have h1 := Finset.card_le_card hsub
  have h2 : ((S \ C).erase p).card + 1 = (S \ C).card :=
    Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hpS, hpC⟩)
  omega

private theorem inv_alpha_step_bound {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℝ≥0∞) +
      ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * ((N - 1 : ℕ) : ℝ≥0∞)) +
      ENNReal.ofReal (1 - α) * ((ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞)) =
      (ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞) := by
  have ha0 : ENNReal.ofReal α ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
  have hatop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN1 : ((N - 1 : ℕ) : ℝ≥0∞) + 1 = (N : ℝ≥0∞) := by
    exact_mod_cast Nat.sub_add_cancel hN
  have hcancel : ENNReal.ofReal α * (ENNReal.ofReal α)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel ha0 hatop
  rw [← mul_assoc, hcancel, one_mul]
  have h1 : (1 : ℝ≥0∞) + ((N - 1 : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
    rw [add_comm, hN1]
  rw [h1]
  have h2 : (N : ℝ≥0∞) = ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞)) := by
    rw [← mul_assoc, hcancel, one_mul]
  conv_lhs => arg 1; rw [h2]
  exact mix_same hαpos.le hα1 _

private theorem expectedAdditiveFrom_le_riaPotential {k : ℕ} (hk : 0 < k) {s₀ : Finset P}
    (hs₀ : ValidCache k s₀) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) :
    ∀ (remReqs pastReqs : List P) (pastAns : List (Finset P)),
      let tr := runTracker k (initTracker s₀) pastReqs
      CacheCompat tr (pastAns.getLastD s₀) →
      expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
        α hαpos.le hα1 pastReqs remReqs pastAns ≤
      (ENNReal.ofReal α)⁻¹ * (riaPotential k tr (pastAns.getLastD s₀) remReqs : ℝ≥0∞) := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _ _
    rw [expectedAdditiveFrom_nil]
    exact bot_le
  | cons p rs ih =>
    intro pastReqs pastAns tr hcA
    have htr : ValidTracker k tr := by
      have hrun : ∀ (l : List P) (t : MarkTracker P),
          ValidTracker k t → ValidTracker k (runTracker k t l) := by
        intro l
        induction l with
        | nil => intro t ht; exact ht
        | cons x xs ihl => intro t ht; exact ihl _ (validTracker_step hk ht x)
      exact hrun pastReqs _ (validTracker_init hs₀)
    have htr_next : runTracker k (initTracker s₀) (pastReqs ++ [p]) = stepTracker k tr p := by
      have hrun_app :
          ∀ (l₁ l₂ : List P) (t : MarkTracker P),
            runTracker k t (l₁ ++ l₂) = runTracker k (runTracker k t l₁) l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro _ _; rfl
        | cons x xs ihl => intro l₂ t; exact ihl l₂ (stepTracker k t x)
      exact hrun_app pastReqs [p] (initTracker s₀)
    set A := pastAns.getLastD s₀ with hA_def
    have hcardA_le : A.card ≤ k := hcA.2.2 ▸ htr.2.2.2.1
    have hih_apply : ∀ A', CacheCompat (stepTracker k tr p) A' →
        expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
          α hαpos.le hα1 (pastReqs ++ [p]) rs (pastAns ++ [A']) ≤
        (ENNReal.ofReal α)⁻¹ * (riaPotential k (stepTracker k tr p) A' rs : ℝ≥0∞) := by
      intro A' hc'
      have h := ih (pastReqs ++ [p]) (pastAns ++ [A'])
      dsimp only at h
      rw [htr_next] at h
      have hlast : (pastAns ++ [A']).getLastD s₀ = A' := by simp
      rw [hlast] at h
      exact h hc'
    rw [expectedAdditiveFrom_cons]
    simp only [pagingStepCostFn_eq_stepCost]
    rw [tsum_mixPMF_mul]
    by_cases hpA : p ∈ A
    · rw [randomMarkAlg_step_mem hpA, oracleULFD_step_mem hpA, tsum_pure_mul,
        ← hA_def, stepCost_of_mem hpA, Nat.cast_zero, zero_add, mix_same hαpos.le hα1]
      have hnot_reset : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by
        rintro ⟨ht0, _, hpM⟩
        exact hpM (cacheCompat_eq_marked_of_zero hcA ht0 ▸ hpA)
      have hcA' : CacheCompat (stepTracker k tr p) A := by
        by_cases hpM : p ∈ tr.marked
        · rwa [show stepTracker k tr p = tr by simp [stepTracker, hpM]]
        · have htpos : 0 < tr.staleCached := by
            by_contra h0
            have ht0 : tr.staleCached = 0 := by omega
            exact hpM (cacheCompat_eq_marked_of_zero hcA ht0 ▸ hpA)
          have hpS : p ∈ tr.stale := by
            rcases Finset.mem_union.mp (hcA.2.1 hpA) with hxm | hxs
            · exact absurd hxm hpM
            · exact hxs
          have hst : stepTracker k tr p =
              ⟨insert p tr.marked, tr.stale.erase p, tr.staleCached - 1⟩ := by
            simp [stepTracker, hpM, Nat.ne_of_gt htpos, hpS]
          rw [hst]
          refine ⟨Finset.insert_subset hpA hcA.1, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_union.mp (hcA.2.1 hx) with hxm | hxs
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxm)
            · by_cases hxp : x = p
              · exact Finset.mem_union_left _ (hxp ▸ Finset.mem_insert_self _ _)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxs⟩)
          · dsimp only
            rw [Finset.card_insert_of_notMem hpM, hcA.2.2]
            omega
      have hpot_le : riaPotential k (stepTracker k tr p) A rs ≤ riaPotential k tr A (p :: rs) := by
        unfold riaPotential
        rw [splitAtPhaseReset_cons_of_not_reset hnot_reset,
          futureCleanCount_cons_of_not_reset hnot_reset]
        simp only [List.toFinset_cons]
        have hsub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ A ⊆
            insert p (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ A :=
          Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (Finset.Subset.refl _)
        exact Nat.add_le_add_right (Finset.card_le_card hsub) _
      exact (hih_apply A hcA').trans (mul_le_mul_right (Nat.cast_le.mpr hpot_le) _)
    · have hpM : p ∉ tr.marked := fun h => hpA (hcA.1 h)
      by_cases ht0 : tr.staleCached = 0
      · have hAeq : A = tr.marked := cacheCompat_eq_marked_of_zero hcA ht0
        by_cases hlt : tr.marked.card < k
        · have hst : stepTracker k tr p = ⟨insert p tr.marked, ∅, 0⟩ := by
            simp [stepTracker, hpM, ht0, hlt]
          have hnot_reset : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by
            simp [hlt]
          have hcA' : CacheCompat (stepTracker k tr p) (insert p A) := by
            rw [hst, hAeq]
            exact ⟨Finset.Subset.refl _, by simp, by simp⟩
          have hltA : (pastAns.getLastD s₀).card < k := by rw [← hA_def, hAeq]; exact hlt
          rw [randomMarkAlg_step_lt hpA hltA, oracleULFD_step_lt hpA hltA,
            tsum_pure_mul, ← hA_def,
            stepCost_of_notMem hpA, Nat.cast_one, mix_same hαpos.le hα1]
          have hpot_drop : riaPotential k (stepTracker k tr p) (insert p A) rs + 1 ≤
              riaPotential k tr A (p :: rs) := by
            unfold riaPotential
            rw [splitAtPhaseReset_cons_of_not_reset hnot_reset,
              futureCleanCount_cons_of_not_reset hnot_reset]
            simp only [List.toFinset_cons]
            have hsub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ insert p A ⊆
                (insert p (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ A).erase
                  p := by
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
              refine Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ Finset.mem_insert_self _ _),
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hxS,
                  fun hxA => hxnot (Finset.mem_insert_of_mem hxA)⟩⟩
            have h1 := Finset.card_le_card hsub
            have h2 :
                ((insert p (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ A).erase
                  p).card + 1 =
                (insert p (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \ A).card :=
              Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hpA⟩)
            omega
          have hone_le_inv : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal α)⁻¹ := by
            rw [← inv_one]
            exact ENNReal.inv_le_inv.mpr (by simpa using ENNReal.ofReal_le_ofReal hα1)
          calc (1 : ℝ≥0∞) + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                (oracleULFD k s₀) α hαpos.le hα1 (pastReqs ++ [p]) rs (pastAns ++ [insert p A])
              ≤ (ENNReal.ofReal α)⁻¹ * 1 +
                  (ENNReal.ofReal α)⁻¹ *
                    (riaPotential k (stepTracker k tr p) (insert p A) rs : ℝ≥0∞) := by
                rw [mul_one]
                exact add_le_add hone_le_inv (hih_apply _ hcA')
            _ = (ENNReal.ofReal α)⁻¹ *
                  ((riaPotential k (stepTracker k tr p) (insert p A) rs + 1 : ℕ) : ℝ≥0∞) := by
                rw [← mul_add, Nat.cast_add, Nat.cast_one, add_comm]
            _ ≤ (ENNReal.ofReal α)⁻¹ * (riaPotential k tr A (p :: rs) : ℝ≥0∞) :=
                mul_le_mul_right (Nat.cast_le.mpr hpot_drop) _
        · have hMcard : tr.marked.card = k := le_antisymm (by rw [← hAeq]; exact hcardA_le)
            (Nat.not_lt.mp hlt)
          have hst : stepTracker k tr p = ⟨{p}, tr.marked, k - 1⟩ := by
            simp [stepTracker, hpM, ht0, hlt]
          have hneM : tr.marked.Nonempty := Finset.card_pos.mp (hMcard ▸ hk)
          let eO := ulfdPick rs tr.marked hneM
          have heO_mem : eO ∈ tr.marked := ulfdPick_mem rs tr.marked hneM
          have hvan := exists_vanishing_at_reset hk htr ht0 hMcard (rs := rs) hpM
          have heO_not : eO ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
            have happ := splitAtPhaseReset_append k (stepTracker k tr p) rs
            have h := ulfdPick_notMem_prefix
              (pref := (splitAtPhaseReset k (stepTracker k tr p) rs).1)
              (rest := (splitAtPhaseReset k (stepTracker k tr p) rs).2) hneM hvan
            simpa only [happ] using h
          have hc_of_e : ∀ e ∈ tr.marked,
              CacheCompat (stepTracker k tr p) (insert p (tr.marked.erase e)) := by
            intro e he
            rw [hst]
            refine ⟨by simp, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxe
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
              · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hxe)
            · dsimp only
              rw [card_insert_erase_of_notMem hpM he, hMcard, Finset.card_singleton]
              omega
          have hpot_before : riaPotential k tr A (p :: rs) =
              1 + cleanCount k (stepTracker k tr p) rs := by
            have hreset : tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked :=
              ⟨ht0, hlt, hpM⟩
            unfold riaPotential
            rw [splitAtPhaseReset_cons_of_reset hreset, futureCleanCount_cons_of_reset hreset]
            simp only [List.toFinset_nil, Finset.empty_sdiff, Finset.card_empty,
              zero_add, cleanCount, isCleanReq, ht0, hpM, not_false_eq_true, and_self,
              true_or, decide_true, ↓reduceIte]
          have htr' := validTracker_step hk htr p
          have hw_tr : WarmupEmpty k tr := by
            have hrun_w : ∀ (l : List P) (t : MarkTracker P),
                ValidTracker k t → WarmupEmpty k t →
                ValidTracker k (runTracker k t l) ∧ WarmupEmpty k (runTracker k t l) := by
              intro l
              induction l with
              | nil => intro t ht hw; exact ⟨ht, hw⟩
              | cons x xs ihl =>
                intro t ht hw
                exact ihl _ (validTracker_step hk ht x) (warmupEmpty_step hk ht hw x)
            exact (hrun_w pastReqs _ (validTracker_init hs₀) (warmupEmpty_init k s₀)).2
          have hw' := warmupEmpty_step hk htr hw_tr p
          have hclean_post := cleanCount_eq_phaseTail_add_future hk rs (stepTracker k tr p) htr' hw'
          have hpot_eO : riaPotential k (stepTracker k tr p)
              (insert p (tr.marked.erase eO)) rs = cleanCount k (stepTracker k tr p) rs := by
            unfold riaPotential
            rw [hclean_post]
            congr 1
            apply congrArg Finset.card
            ext x
            have heO_not' : eO ∉ (splitAtPhaseReset k ⟨{p}, tr.marked, k - 1⟩ rs).1 := by
              rwa [← hst]
            rw [hst]
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hxS, hnot⟩
              refine ⟨hxS, ?_⟩
              rintro (rfl | hxM)
              · exact hnot (Or.inl rfl)
              · have hxeO : x ≠ eO := fun h => heO_not' (h ▸ List.mem_toFinset.mp hxS)
                exact hnot (Or.inr ⟨hxeO, hxM⟩)
            · rintro ⟨hxS, hnot⟩
              refine ⟨hxS, ?_⟩
              rintro (rfl | ⟨_, hxM⟩)
              · exact hnot (Or.inl rfl)
              · exact hnot (Or.inr hxM)
          have hpot_e : ∀ e ∈ tr.marked,
              riaPotential k (stepTracker k tr p) (insert p (tr.marked.erase e)) rs ≤
                1 + cleanCount k (stepTracker k tr p) rs := by
            intro e _
            unfold riaPotential
            rw [hclean_post]
            have hsub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \
                  insert p (tr.marked.erase e) ⊆
                insert e ((splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \
                  ((stepTracker k tr p).marked ∪ (stepTracker k tr p).stale)) := by
              intro x hx
              rw [hst] at hx ⊢
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
                Finset.mem_singleton] at hx ⊢
              rcases hx with ⟨hxS, hnot⟩
              by_cases hxe : x = e
              · exact Or.inl hxe
              · refine Or.inr ⟨hxS, ?_⟩
                rintro (rfl | hxM)
                · exact hnot (Or.inl rfl)
                · exact hnot (Or.inr ⟨hxe, hxM⟩)
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_insert_le e
              ((splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \
                ((stepTracker k tr p).marked ∪ (stepTracker k tr p).stale))
            omega
          rw [randomMarkAlg_step_reset hAeq hpM hlt hneM,
            oracleULFD_step_reset hAeq hpM hlt hneM, tsum_pure_mul, tsum_map_mul]
          simp only [← hA_def, stepCost_of_notMem hpA, Nat.cast_one]
          have h_orc : expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
              (oracleULFD k s₀) α hαpos.le hα1 (pastReqs ++ [p]) rs
              (pastAns ++ [insert p (tr.marked.erase eO)]) ≤
              (ENNReal.ofReal α)⁻¹ * (cleanCount k (stepTracker k tr p) rs : ℝ≥0∞) := by
            simpa only [hpot_eO] using hih_apply _ (hc_of_e eO heO_mem)
          have h_rand : (∑' e, uniformOfFinset tr.marked hneM e *
              (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
                (oracleULFD k s₀) α hαpos.le hα1 (pastReqs ++ [p]) rs
                (pastAns ++ [insert p (tr.marked.erase e)]))) ≤
              1 + (ENNReal.ofReal α)⁻¹ *
                ((1 + cleanCount k (stepTracker k tr p) rs : ℕ) : ℝ≥0∞) := by
            refine tsum_pmf_mul_le_of_support _ fun e he => ?_
            have heM : e ∈ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp he
            exact add_le_add_right
              ((hih_apply _ (hc_of_e e heM)).trans
                (mul_le_mul_right (Nat.cast_le.mpr (hpot_e e heM)) _)) 1
          set N := 1 + cleanCount k (stepTracker k tr p) rs
          have hN1 : 1 ≤ N := Nat.le_add_right 1 _
          have hNsub : N - 1 = cleanCount k (stepTracker k tr p) rs := by omega
          have hstep_eq := inv_alpha_step_bound hαpos hα1 N hN1
          rw [hNsub] at hstep_eq
          have h1_split : (1 : ℝ≥0∞) = ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1 :=
            (mix_same hαpos.le hα1 1).symm
          set cPost : ℝ≥0∞ := (cleanCount k (stepTracker k tr p) rs : ℝ≥0∞)
          rw [hpot_before]
          calc ENNReal.ofReal α * (1 + _) + ENNReal.ofReal (1 - α) * _
              ≤ ENNReal.ofReal α * (1 + (ENNReal.ofReal α)⁻¹ * cPost) +
                ENNReal.ofReal (1 - α) * (1 + (ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞)) :=
                add_le_add (mul_le_mul_right (add_le_add_right h_orc 1) _)
                  (mul_le_mul_right h_rand _)
            _ = (ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1) +
                  ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * cPost) +
                  ENNReal.ofReal (1 - α) * ((ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞)) := by ring
            _ = (1 : ℝ≥0∞) +
                  ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * cPost) +
                  ENNReal.ofReal (1 - α) * ((ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞)) := by
                  rw [← h1_split]
            _ = (ENNReal.ofReal α)⁻¹ * (N : ℝ≥0∞) := hstep_eq
      · have htpos : 0 < tr.staleCached := Nat.pos_of_ne_zero ht0
        have hsum : tr.marked.card + tr.staleCached = k := htr.2.2.2.2 htpos
        have hAcard : A.card = k := hcA.2.2.trans hsum
        have hnotltA : ¬ A.card < k := by omega
        have hA_nsub : ¬ A ⊆ tr.marked := fun hsub => by
          have := Finset.card_le_card hsub; omega
        have hunmA : (A \ tr.marked).Nonempty := Finset.card_pos.mp
          (by rw [cacheCompat_sdiff_card hcA]; exact htpos)
        have hnot_reset : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by omega
        have hphase_eq : (splitAtPhaseReset k tr (p :: rs)).1 =
            p :: (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
          rw [splitAtPhaseReset_cons_of_not_reset hnot_reset]
        have hfut_eq : futureCleanCount k tr (p :: rs) =
            futureCleanCount k (stepTracker k tr p) rs :=
          futureCleanCount_cons_of_not_reset hnot_reset
        let eO := ulfdPick rs (A \ tr.marked) hunmA
        have heO_mem : eO ∈ A \ tr.marked := ulfdPick_mem rs (A \ tr.marked) hunmA
        have hvan := exists_vanishing_in_cache hk htr hcA htpos (rs := rs) hpA
        have heO_not : eO ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
          have hvan' : ∃ v ∈ A \ tr.marked,
              v ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
            rcases hvan with ⟨v, hv1, hv2⟩
            rw [hphase_eq] at hv2
            exact ⟨v, hv1, fun h => hv2 (List.mem_cons_of_mem p h)⟩
          have happ := splitAtPhaseReset_append k (stepTracker k tr p) rs
          have h := ulfdPick_notMem_prefix
            (pref := (splitAtPhaseReset k (stepTracker k tr p) rs).1)
            (rest := (splitAtPhaseReset k (stepTracker k tr p) rs).2) hunmA hvan'
          simpa only [happ] using h
        have hpS : p ∈ (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by simp [hphase_eq]
        have hSsub : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset ⊆
            (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
          intro x hx; simp [hphase_eq, hx]
        have hN1 : 1 ≤ riaPotential k tr A (p :: rs) := by
          unfold riaPotential
          have hpos : 0 < ((splitAtPhaseReset k tr (p :: rs)).1.toFinset \ A).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpS, hpA⟩⟩
          omega
        have hpot_eO : riaPotential k (stepTracker k tr p) (insert p (A.erase eO)) rs ≤
            riaPotential k tr A (p :: rs) - 1 := by
          unfold riaPotential
          rw [hfut_eq]
          have hmono : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \
              insert p (A.erase eO) ⊆
              (splitAtPhaseReset k tr (p :: rs)).1.toFinset \ insert p (A.erase eO) :=
            Finset.sdiff_subset_sdiff hSsub (Finset.Subset.refl _)
          have heO_notS : eO ∉ (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
            simp only [hphase_eq, List.toFinset_cons, Finset.mem_insert, not_or]
            refine ⟨fun h => hpA (h ▸ (Finset.mem_sdiff.mp heO_mem).1),
              fun h => heO_not (List.mem_toFinset.mp h)⟩
          have hlt := card_sdiff_insert_erase_lt hpS hpA heO_notS
          have hcard := Finset.card_le_card hmono
          omega
        have hpot_e : ∀ e ∈ A \ tr.marked,
            riaPotential k (stepTracker k tr p) (insert p (A.erase e)) rs ≤
              riaPotential k tr A (p :: rs) := by
          intro e _
          unfold riaPotential
          rw [hfut_eq]
          have hmono : (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset \
              insert p (A.erase e) ⊆
              (splitAtPhaseReset k tr (p :: rs)).1.toFinset \ insert p (A.erase e) :=
            Finset.sdiff_subset_sdiff hSsub (Finset.Subset.refl _)
          have hle := card_sdiff_insert_erase_le (e := e) hpS hpA
          have hcard := Finset.card_le_card hmono
          omega
        rw [randomMarkAlg_step_mid hpA hnotltA hA_nsub hunmA,
          oracleULFD_step_mid hpA hnotltA hA_nsub hunmA, tsum_pure_mul, tsum_map_mul]
        simp only [← hA_def, stepCost_of_notMem hpA, Nat.cast_one]
        have h_orc : expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
            (oracleULFD k s₀) α hαpos.le hα1 (pastReqs ++ [p]) rs
            (pastAns ++ [insert p (A.erase eO)]) ≤
            (ENNReal.ofReal α)⁻¹ * ((riaPotential k tr A (p :: rs) - 1 : ℕ) : ℝ≥0∞) :=
          (hih_apply _ (cacheCompat_replace hcA htpos hpA heO_mem)).trans
            (mul_le_mul_right (Nat.cast_le.mpr hpot_eO) _)
        have h_rand : (∑' e, uniformOfFinset (A \ tr.marked) hunmA e *
            (1 + expectedAdditiveFrom (pagingStepCostFn s₀) (randomMarkAlg k s₀)
              (oracleULFD k s₀) α hαpos.le hα1 (pastReqs ++ [p]) rs
              (pastAns ++ [insert p (A.erase e)]))) ≤
            1 + (ENNReal.ofReal α)⁻¹ * (riaPotential k tr A (p :: rs) : ℝ≥0∞) := by
          refine tsum_pmf_mul_le_of_support _ fun e he => ?_
          have heA : e ∈ A \ tr.marked := (mem_support_uniformOfFinset_iff _ _).mp he
          exact add_le_add_right
            ((hih_apply _ (cacheCompat_replace hcA htpos hpA heA)).trans
              (mul_le_mul_right (Nat.cast_le.mpr (hpot_e e heA)) _)) 1
        have h1_split : (1 : ℝ≥0∞) = ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1 :=
          (mix_same hαpos.le hα1 1).symm
        calc ENNReal.ofReal α * (1 + _) + ENNReal.ofReal (1 - α) * _
            ≤ ENNReal.ofReal α * (1 + (ENNReal.ofReal α)⁻¹ *
                  ((riaPotential k tr A (p :: rs) - 1 : ℕ) : ℝ≥0∞)) +
              ENNReal.ofReal (1 - α) * (1 + (ENNReal.ofReal α)⁻¹ *
                  (riaPotential k tr A (p :: rs) : ℝ≥0∞)) :=
              add_le_add (mul_le_mul_right (add_le_add_right h_orc 1) _)
                (mul_le_mul_right h_rand _)
          _ = (ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1) +
                ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ *
                  ((riaPotential k tr A (p :: rs) - 1 : ℕ) : ℝ≥0∞)) +
                ENNReal.ofReal (1 - α) * ((ENNReal.ofReal α)⁻¹ *
                  (riaPotential k tr A (p :: rs) : ℝ≥0∞)) := by ring
          _ = (1 : ℝ≥0∞) +
                ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ *
                  ((riaPotential k tr A (p :: rs) - 1 : ℕ) : ℝ≥0∞)) +
                ENNReal.ofReal (1 - α) * ((ENNReal.ofReal α)⁻¹ *
                  (riaPotential k tr A (p :: rs) : ℝ≥0∞)) := by rw [← h1_split]
          _ = (ENNReal.ofReal α)⁻¹ * (riaPotential k tr A (p :: rs) : ℝ≥0∞) :=
              inv_alpha_step_bound hαpos hα1 _ hN1

/-- **Infusion bound (`1 / α · #clean`)**: for `0 < α ≤ 1`, the expected cost of RandomMark with
`oracleULFD` is at most `(1 / α) * cleanCount`. -/
theorem randomMark_expectedCost_le_inv_alpha_mul_cleanCount {k : ℕ} (hk : 0 < k) {s₀ : Finset P}
    (hs₀ : ValidCache k s₀) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) (σ : List P) :
    expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hαpos.le hα1 σ ≤
      (ENNReal.ofReal α)⁻¹ * (cleanCount k (initTracker s₀) σ : ℝ≥0∞) := by
  rw [pagingGame_expectedCost_eq (isValidPagingRIA_randomMark hk hs₀)]
  have h := expectedAdditiveFrom_le_riaPotential hk hs₀ hαpos hα1 σ [] [] (cacheCompat_init s₀)
  have hpot : riaPotential k (initTracker s₀) s₀ σ = cleanCount k (initTracker s₀) σ := by
    have hclean := cleanCount_eq_phaseTail_add_future hk σ (initTracker s₀) (validTracker_init hs₀)
      (warmupEmpty_init k s₀)
    simpa [riaPotential, initTracker] using hclean.symm
  simpa only [List.getLastD_nil, runTracker, hpot] using h

/-! ### Main Paging Theorems (`thm:rmark-general`, `intro-theorem:random-mark`, `n = k + 1`) -/

/-- **Theorem `thm:rmark-general` (`main.tex:607-616`)**:
RandomMark augmented with the Unmarked Longest-Forward-Distance oracle `O_{ULFD}` under RIA with
infusion parameter `0 ≤ α ≤ 1` on instances of cache size `k > 0` has competitive ratio at most
`min (2 * H_k) (2 / α)` against an oblivious adversary (strictly, with additive constant `0`). -/
theorem randomMark_competitive {k : ℕ} (hk : 0 < k) {s₀ : Finset P} (hs₀ : ValidCache k s₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStrictlyCompetitive (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1
      (min (2 * ENNReal.ofReal (harmonic k)) (2 / ENNReal.ofReal α)) := by
  intro σ
  have hhr_pos : (0 : ℝ) < (harmonic k : ℝ) := by
    have h1k : (1 : ℚ) ≤ harmonic k := one_le_harmonic (Nat.ne_of_gt hk)
    exact_mod_cast (by linarith : (0 : ℚ) < harmonic k)
  have h2hk_ne0 : 2 * ENNReal.ofReal (harmonic k) ≠ 0 :=
    mul_ne_zero (by norm_num) (by simp [ENNReal.ofReal_eq_zero, not_le.mpr hhr_pos])
  have h2hk_top : 2 * ENNReal.ofReal (harmonic k) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have h1 : expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
      α hα0 hα1 σ ≤ 2 * ENNReal.ofReal (harmonic k) * (pagingGame P k s₀).optCost σ := by
    refine (pagingGame P k s₀).le_mul_optCost h2hk_ne0 h2hk_top fun ans _ => ?_
    by_cases hv : (problem P k).ValidSchedule s₀ σ ans
    · simp only [hv, ↓reduceIte]
      exact (randomMark_expectedCost_le_markingStrategy hk hs₀ α hα0 hα1 σ).trans
        (markingStrategy_expectedCost_le hk hs₀ hv)
    · simp [hv, ENNReal.mul_top h2hk_ne0]
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have hdiv : (2 : ℝ≥0∞) / ENNReal.ofReal 0 = ⊤ := by
      rw [ENNReal.ofReal_zero]
      exact ENNReal.div_zero (by norm_num)
    rw [hdiv, min_eq_left le_top]
    exact h1
  · have ha0 : ENNReal.ofReal α ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
    have hdiv_ne0 : (2 : ℝ≥0∞) / ENNReal.ofReal α ≠ 0 := by
      rw [div_eq_mul_inv]
      exact mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    have hdiv_netop : (2 : ℝ≥0∞) / ENNReal.ofReal α ≠ ⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr ha0)
    have h2 : expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
        α hα0 hα1 σ ≤ (2 / ENNReal.ofReal α) * (pagingGame P k s₀).optCost σ := by
      refine (pagingGame P k s₀).le_mul_optCost hdiv_ne0 hdiv_netop fun ans _ => ?_
      by_cases hv : (problem P k).ValidSchedule s₀ σ ans
      · simp only [hv, ↓reduceIte]
        have hc := cleanCount_le_two_mul_scheduleCost hk hs₀ hv
        calc expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1 σ
            ≤ (ENNReal.ofReal α)⁻¹ * (cleanCount k (initTracker s₀) σ : ℝ≥0∞) :=
              randomMark_expectedCost_le_inv_alpha_mul_cleanCount hk hs₀ hαpos hα1 σ
          _ ≤ (ENNReal.ofReal α)⁻¹ *
                ((2 * (problem P k).scheduleCost s₀ σ ans : ℕ) : ℝ≥0∞) :=
              mul_le_mul_right (Nat.cast_le.mpr hc) _
          _ = (2 / ENNReal.ofReal α) * ((problem P k).scheduleCost s₀ σ ans : ℝ≥0∞) := by
              rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
              ring
      · simp [hv, ENNReal.mul_top hdiv_ne0]
    rcases le_total (2 * ENNReal.ofReal (harmonic k)) (2 / ENNReal.ofReal α) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]

/-- **Theorem `intro-theorem:random-mark` (`main.tex:266-272`)**:
Competitive-ratio formulation (with additive constant) of `thm:rmark-general`. -/
theorem intro_randomMark_competitive {k : ℕ} (hk : 0 < k) {s₀ : Finset P} (hs₀ : ValidCache k s₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsCompetitive (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1
      (min (2 * ENNReal.ofReal (harmonic k)) (2 / ENNReal.ofReal α)) :=
  (randomMark_competitive hk hs₀ hα0 hα1).isCompetitive

private theorem cleanCount_le_scheduleCost_of_card_le [Fintype P] {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card P ≤ k + 1) :
    ∀ (reqs : List P) (offStates : List (Finset P)) (tr : MarkTracker P) (O : Finset P),
      ValidTracker k tr →
      ValidCache k O →
      (tr.staleCached = 0 → tr.marked.card < k → O ⊆ tr.marked) →
      (0 < tr.staleCached → tr.marked ∪ tr.stale = Finset.univ) →
      (problem P k).ValidSchedule O reqs offStates →
      cleanCount k tr reqs ≤
        (problem P k).scheduleCost O reqs offStates +
          if O ⊆ tr.marked ∨ tr.marked ⊆ O then 0 else 1 := by
  intro reqs
  induction reqs with
  | nil => intro _ _ _ _ _ _ _ _; simp [cleanCount]
  | cons p rs ih =>
    intro offStates tr O htr hO hwarm hfull hv
    cases offStates with
    | nil => cases hv
    | cons O' os =>
      rcases hv with ⟨hstep, hv'⟩
      have htr' := validTracker_step hk htr p
      have hO' : ValidCache k O' := hstep.2.1
      have hpO' : p ∈ O' := hstep.2.2.1
      have hsubO' : O' ⊆ insert p O := by
        by_cases hpO : p ∈ O
        · rw [validStep_hit_eq hstep hpO]; exact Finset.subset_insert _ _
        · exact validStep_miss_subset hstep hpO
      have hwarm' : (stepTracker k tr p).staleCached = 0 →
          (stepTracker k tr p).marked.card < k → O' ⊆ (stepTracker k tr p).marked := by
        intro ht0 hlt
        unfold stepTracker at ht0 hlt ⊢
        split_ifs at ht0 hlt ⊢ with hpM h0 hlt0 hpS
        · intro x hx
          rcases Finset.mem_insert.mp (hsubO' hx) with rfl | hxO
          · exact hpM
          · exact hwarm ht0 hlt hxO
        · intro x hx
          rcases Finset.mem_insert.mp (hsubO' hx) with rfl | hxO
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hwarm h0 hlt0 hxO)
        · dsimp only at ht0 hlt
          have h1 : ({p} : Finset P).card = 1 := Finset.card_singleton p
          omega
        · dsimp only at ht0 hlt
          have hsum := htr.2.2.2.2 (Nat.pos_of_ne_zero h0)
          have hci : (insert p tr.marked).card = tr.marked.card + 1 :=
            Finset.card_insert_of_notMem hpM
          omega
        · dsimp only at ht0 hlt
          have hsum := htr.2.2.2.2 (Nat.pos_of_ne_zero h0)
          have hci : (insert p tr.marked).card = tr.marked.card + 1 :=
            Finset.card_insert_of_notMem hpM
          omega
      have hfull' : 0 < (stepTracker k tr p).staleCached →
          (stepTracker k tr p).marked ∪ (stepTracker k tr p).stale = Finset.univ := by
        intro hpos'
        unfold stepTracker at hpos' ⊢
        split_ifs at hpos' ⊢ with hpM h0 hlt0 hpS
        · exact hfull hpos'
        · dsimp only at hpos'; omega
        · dsimp only
          have hMcard : tr.marked.card = k := le_antisymm (by have := htr.2.2.2.1; omega)
            (Nat.not_lt.mp hlt0)
          have hcard_u : ({p} ∪ tr.marked : Finset P).card = k + 1 := by
            rw [Finset.singleton_union, Finset.card_insert_of_notMem hpM, hMcard]
          exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
        · dsimp only
          have hu := hfull (Nat.pos_of_ne_zero h0)
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
            iff_true]
          by_cases hxp : x = p
          · exact Or.inl (Or.inl hxp)
          · have hx : x ∈ tr.marked ∪ tr.stale := hu ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hx with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨hxp, h⟩
        · dsimp only
          have hu := hfull (Nat.pos_of_ne_zero h0)
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
          have hx : x ∈ tr.marked ∪ tr.stale := hu ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      have hih := ih os (stepTracker k tr p) O' htr' hO' hwarm' hfull' hv'
      rw [cleanCount, Problem.scheduleCost_cons]
      by_cases hclean : isCleanReq tr p = true
      · have hpM : p ∉ tr.marked := by
          simp only [isCleanReq, decide_eq_true_eq] at hclean
          exact hclean.1
        have hcase : tr.staleCached = 0 ∨ p ∉ tr.stale := by
          simp only [isCleanReq, decide_eq_true_eq] at hclean
          exact hclean.2
        have ht0 : tr.staleCached = 0 := by
          rcases hcase with h0 | hpS
          · exact h0
          · by_contra hne
            have hu := hfull (Nat.pos_of_ne_zero hne)
            have hpU : p ∈ tr.marked ∪ tr.stale := hu ▸ Finset.mem_univ p
            rcases Finset.mem_union.mp hpU with h | h
            · exact hpM h
            · exact hpS h
        by_cases hlt0 : tr.marked.card < k
        · have hOM : O ⊆ tr.marked := hwarm ht0 hlt0
          have hpO : p ∉ O := fun h => hpM (hOM h)
          have hsc : stepCost O p O' = 1 := stepCost_of_notMem hpO
          have hstM : (stepTracker k tr p).marked = insert p tr.marked := by
            simp [stepTracker, hpM, ht0, hlt0]
          have hsub' : O' ⊆ (stepTracker k tr p).marked := by
            rw [hstM]
            exact hsubO'.trans (Finset.insert_subset_insert p hOM)
          simp only [hclean, ↓reduceIte, hsub', hOM, true_or, hsc] at hih ⊢
          omega
        · have hstM : (stepTracker k tr p).marked = {p} := by
            simp [stepTracker, hpM, ht0, hlt0]
          have hsub' : (stepTracker k tr p).marked ⊆ O' := by
            rw [hstM]; exact Finset.singleton_subset_iff.mpr hpO'
          simp only [hclean, ↓reduceIte, hsub', or_true] at hih ⊢
          by_cases hOM : O ⊆ tr.marked
          · have hsc : stepCost O p O' = 1 := stepCost_of_notMem (fun h => hpM (hOM h))
            simp only [hOM, true_or, ↓reduceIte, hsc]
            omega
          · have hnotMO : ¬ tr.marked ⊆ O := by
              intro hMO
              have hMcard : tr.marked.card = k := le_antisymm (by have := htr.2.2.2.1; omega)
                (Nat.not_lt.mp hlt0)
              have hOcard : O.card ≤ k := hO
              have hOeq : tr.marked = O :=
                Finset.eq_of_subset_of_card_le hMO (by omega)
              exact hOM (hOeq ▸ Finset.Subset.refl _)
            simp only [hOM, hnotMO, or_self, ↓reduceIte]
            omega
      · simp only [hclean, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hstM : (stepTracker k tr p).marked = insert p tr.marked := by
          unfold stepTracker
          split_ifs with hpM ht0 hlt0 hpS
          · exact (Finset.insert_eq_of_mem hpM).symm
          · rfl
          · exfalso
            have hc : isCleanReq tr p = true := by simp [isCleanReq, hpM, ht0]
            exact hclean hc
          · rfl
          · rfl
        by_cases hOM : O ⊆ tr.marked
        · have hsub' : O' ⊆ (stepTracker k tr p).marked := by
            rw [hstM]
            exact hsubO'.trans (Finset.insert_subset_insert p hOM)
          simp only [hsub', true_or, hOM, ↓reduceIte] at hih ⊢
          omega
        · by_cases hMO : tr.marked ⊆ O
          · by_cases hpO : p ∈ O
            · have hOeq : O' = O := validStep_hit_eq hstep hpO
              have hsub' : (stepTracker k tr p).marked ⊆ O' := by
                rw [hstM, hOeq]
                exact Finset.insert_subset hpO hMO
              simp only [hsub', or_true, hMO, ↓reduceIte] at hih ⊢
              omega
            · have hsc : stepCost O p O' = 1 := stepCost_of_notMem hpO
              simp only [hMO, or_true, ↓reduceIte, hsc] at hih ⊢
              split_ifs at hih <;> omega
          · simp only [hOM, hMO, or_self, ↓reduceIte]
            split_ifs at hih <;> omega

/-- **Special case `n = k + 1` (`main.tex:688`)**:
When the page universe has cardinality at most `k + 1`, RandomMark with `oracleULFD` is strictly
`min H_k (1 / α)`-competitive. -/
theorem randomMark_competitive_of_card_le [Fintype P] {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card P ≤ k + 1) {s₀ : Finset P} (hs₀ : ValidCache k s₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStrictlyCompetitive (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1
      (min (ENNReal.ofReal (harmonic k)) (1 / ENNReal.ofReal α)) := by
  intro σ
  have h1k : (1 : ℚ) ≤ harmonic k := one_le_harmonic (Nat.ne_of_gt hk)
  have hhr_pos : (0 : ℝ) < (harmonic k : ℝ) := by
    exact_mod_cast (by linarith : (0 : ℚ) < harmonic k)
  have hhk_ne0 : ENNReal.ofReal (harmonic k) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hhr_pos]
  have h1 : expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
      α hα0 hα1 σ ≤ ENNReal.ofReal (harmonic k) * (pagingGame P k s₀).optCost σ := by
    refine (pagingGame P k s₀).le_mul_optCost hhk_ne0 ENNReal.ofReal_ne_top fun ans _ => ?_
    by_cases hv : (problem P k).ValidSchedule s₀ σ ans
    · simp only [hv, ↓reduceIte]
      have hc := cleanCount_le_scheduleCost_of_card_le hk hcard σ ans (initTracker s₀) s₀
        (validTracker_init hs₀) hs₀ (fun _ _ => Finset.Subset.refl _) (by simp [initTracker]) hv
      simp only [initTracker, Finset.Subset.refl, true_or, ↓reduceIte, add_zero] at hc
      calc expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀) α hα0 hα1 σ
          ≤ (markingStrategy k hk).expectedCost s₀ σ :=
            randomMark_expectedCost_le_markingStrategy hk hs₀ α hα0 hα1 σ
        _ = ENNReal.ofReal (trackerExpectedCost k (initTracker s₀) σ) :=
            expectedCost_markingStrategy_eq hk hs₀ σ
        _ ≤ ENNReal.ofReal ((harmonic k * (cleanCount k (initTracker s₀) σ : ℚ) : ℚ) : ℝ) := by
            exact ENNReal.ofReal_le_ofReal (by exact_mod_cast
              trackerExpectedCost_le_harmonic_mul_cleanCount hk hs₀ σ)
        _ = ENNReal.ofReal (harmonic k) * (cleanCount k (initTracker s₀) σ : ℝ≥0∞) := by
            rw [Rat.cast_mul, Rat.cast_natCast, ENNReal.ofReal_mul hhr_pos.le,
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (harmonic k) * ((problem P k).scheduleCost s₀ σ ans : ℝ≥0∞) :=
            mul_le_mul_right (Nat.cast_le.mpr hc) _
    · simp [hv, ENNReal.mul_top hhk_ne0]
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have hdiv : (1 : ℝ≥0∞) / ENNReal.ofReal 0 = ⊤ := by simp
    rw [hdiv, min_eq_left le_top]
    exact h1
  · have ha0 : ENNReal.ofReal α ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
    have hdiv_ne0 : (1 : ℝ≥0∞) / ENNReal.ofReal α ≠ 0 := by
      rw [one_div]
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have hdiv_netop : (1 : ℝ≥0∞) / ENNReal.ofReal α ≠ ⊤ := by
      rw [one_div]
      exact ENNReal.inv_ne_top.mpr ha0
    have h2 : expectedCost (pagingGame P k s₀) (randomMarkAlg k s₀) (oracleULFD k s₀)
        α hα0 hα1 σ ≤ (1 / ENNReal.ofReal α) * (pagingGame P k s₀).optCost σ := by
      refine (pagingGame P k s₀).le_mul_optCost hdiv_ne0 hdiv_netop fun ans _ => ?_
      by_cases hv : (problem P k).ValidSchedule s₀ σ ans
      · simp only [hv, ↓reduceIte, one_div]
        have hc := cleanCount_le_scheduleCost_of_card_le hk hcard σ ans (initTracker s₀) s₀
          (validTracker_init hs₀) hs₀ (fun _ _ => Finset.Subset.refl _) (by simp [initTracker]) hv
        simp only [initTracker, Finset.Subset.refl, true_or, ↓reduceIte, add_zero] at hc
        exact (randomMark_expectedCost_le_inv_alpha_mul_cleanCount hk hs₀ hαpos hα1 σ).trans
          (mul_le_mul_right (Nat.cast_le.mpr hc) _)
      · simp [hv]
    rcases le_total (ENNReal.ofReal (harmonic k)) (1 / ENNReal.ofReal α) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]

/-- Non-vacuity witness for Section 3 on `Fin 4`, cache size `k = 2`, initial cache `{0, 1}`, and
infusion parameter `α = 1 / 2`. -/
theorem paging_nonvacuous :
    let s₀ : Finset (Fin 4) := {0, 1}
    ValidCache 2 s₀ ∧
      IsValidPagingRIA 2 s₀ (randomMarkAlg 2 s₀) (oracleULFD 2 s₀) ∧
      IsStrictlyCompetitive (pagingGame (Fin 4) 2 s₀) (randomMarkAlg 2 s₀) (oracleULFD 2 s₀)
        (1 / 2) (by norm_num) (by norm_num)
        (min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal (1 / 2))) := by
  have hs₀ : ValidCache 2 ({0, 1} : Finset (Fin 4)) := by simp [ValidCache]
  exact ⟨hs₀, isValidPagingRIA_randomMark (by omega) hs₀,
    randomMark_competitive (by omega) hs₀ (by norm_num) (by norm_num)⟩

end RandomMarkUpperBounds

end Papers.arxiv_2302_05366
