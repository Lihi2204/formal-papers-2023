module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Agarwal, Eric Balkanski,
   "Learning-Augmented Dynamic Submodular Maximization", arXiv:2311.13006,
   https://arxiv.org/abs/2311.13006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_13006.Defs
import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Warm-Up Learning-Augmented Dynamic Submodular Algorithm

Formalizes all compiled results from Appendix A (`main.tex`,
lines 541–632) of Arpit Agarwal and Eric Balkanski, *Learning-Augmented Dynamic Submodular
Maximization* (`arXiv:2311.13006`):

* `stream_robust_card_sdiff_le` (`\lemstreamrobust*`, `main.tex:545-568`):
  `|V̂_t \ V_t| ≤ η + 2w`.
* `robust_wu_approx` (`\robustwu*`, `main.tex:571-582`): approximation guarantees of the
  deletion-robust subroutine on `V_t^1 = V_t ∩ V̂_t` and the dynamic subroutine on
  `V_t^2 = V_t \ V̂_t`.
* `partition_approx_wu` (`Lemma~\ref{lem:partition_approx_wu}`, `main.tex:584-600`) and
  `partition_approx_wu_expect`: partition approximation lemma for monotone submodular functions.
* `combined_sol_approx` (`\combinedsol*`, `main.tex:602-604`): combined `(1/2) min(α₁, α₂)`
  approximation guarantee for the warm-up algorithm.
* `unpredicted_insertions_le_two_mul_error` and `unpredicted_inserted_elems_le_error`
  (`\sizeA*`, `main.tex:606-632`): at most `2η` insertion events into `V_t^2`.
* Formalization-note counterexamples `counterexample_inclusive_predWindowSet` (`main.tex:554`)
  and `counterexample_partition_approx_wu_neg` (`main.tex:584-587`), plus the joint non-vacuity
  witness `warmup_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2311_13006

open Cslib.Algorithms.Lean.Submodular

/-! ## Stream deletion-robustness bound (`\lemstreamrobust*`, `main.tex:545-568`) -/

section StreamRobust

variable {α : Type*} [DecidableEq α]

/-- **Stream Window Deletion Bound** (`\lemstreamrobust*`, `main.tex:545-568`):
at every time step `t`, the number of elements in the predicted window set `V̂_t` that are absent
from the true active set `V_t` is at most `η + 2w`. -/
theorem stream_robust_card_sdiff_le (S : PredictedStream α) (t : ℤ) :
    (S.predWindowSet t \ S.activeSet t).card ≤ S.predError + 2 * S.w := by
  let B : Finset α := (S.predWindowSet t \ S.activeSet t) \ S.errorSet
  have hsplit :
      S.predWindowSet t \ S.activeSet t ⊆ S.errorSet ∪ B := by
    intro a ha
    by_cases hE : a ∈ S.errorSet
    · exact Finset.mem_union_left _ hE
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hE⟩)
  have hcard_split :
      (S.predWindowSet t \ S.activeSet t).card ≤ S.predError + B.card := by
    rw [S.predError_eq_card]
    exact (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  let eventTime : α → ℤ := fun a ↦
    if t - (S.w : ℤ) < S.predInsTime a then S.predInsTime a else S.predDelTime a
  have hmaps : Set.MapsTo eventTime (B : Set α) (Finset.Ioc (t - S.w) (t + S.w) : Set ℤ) := by
    intro a haB
    have haB' : a ∈ B := haB
    obtain ⟨haDiff, haNotE⟩ := Finset.mem_sdiff.mp haB'
    obtain ⟨haPred, haNotAct⟩ := Finset.mem_sdiff.mp haDiff
    obtain ⟨haG, hpredInsLe, hpredDelGt⟩ := S.mem_predWindowSet.mp haPred
    have hnotE :
        |S.predInsTime a - S.insTime a| ≤ S.w ∧ |S.predDelTime a - S.delTime a| ≤ S.w := by
      have h := S.mem_errorSet.not.mp haNotE
      push Not at h
      exact h haG
    have hnotAct : t < S.insTime a ∨ S.delTime a ≤ t := by
      have h := S.mem_activeSet.not.mp haNotAct
      push Not at h
      by_cases hins : S.insTime a ≤ t
      · exact Or.inr (h haG hins)
      · exact Or.inl (lt_of_not_ge hins)
    change eventTime a ∈ Finset.Ioc (t - S.w) (t + S.w)
    rw [Finset.mem_Ioc]
    by_cases hlt : t - (S.w : ℤ) < S.predInsTime a
    · have hev : eventTime a = S.predInsTime a := by simp [eventTime, hlt]
      rw [hev]
      exact ⟨hlt, hpredInsLe⟩
    · have hev : eventTime a = S.predDelTime a := by simp [eventTime, hlt]
      rw [hev]
      have hpredInsSmall : S.predInsTime a ≤ t - S.w := le_of_not_gt hlt
      have hinsLe : S.insTime a ≤ t := by
        have h1 := (abs_le.mp hnotE.1).1
        omega
      have hdelLe : S.delTime a ≤ t := hnotAct.resolve_left (not_lt.mpr hinsLe)
      have hpredDelLe : S.predDelTime a ≤ t + S.w := by
        have h2 := (abs_le.mp hnotE.2).2
        omega
      exact ⟨hpredDelGt, hpredDelLe⟩
  have hinj : Set.InjOn eventTime (B : Set α) := by
    intro a haB b hbB heq
    have haG : a ∈ S.ground :=
      (S.mem_predWindowSet.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haB).1).1).1
    have hbG : b ∈ S.ground :=
      (S.mem_predWindowSet.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbB).1).1).1
    by_cases ha : t - (S.w : ℤ) < S.predInsTime a <;> by_cases hb : t - (S.w : ℤ) < S.predInsTime b
    · simp only [eventTime, ha, hb, ↓reduceIte] at heq
      exact S.predIns_inj haG hbG heq
    · simp only [eventTime, ha, hb, ↓reduceIte] at heq
      exact False.elim (S.predIns_ne_predDel a haG b hbG heq)
    · simp only [eventTime, ha, hb, ↓reduceIte] at heq
      exact False.elim (S.predIns_ne_predDel b hbG a haG heq.symm)
    · simp only [eventTime, ha, hb, ↓reduceIte] at heq
      exact S.predDel_inj haG hbG heq
  have hB : B.card ≤ (Finset.Ioc (t - (S.w : ℤ)) (t + (S.w : ℤ))).card :=
    Finset.card_le_card_of_injOn eventTime hmaps hinj
  have hIoc : (Finset.Ioc (t - (S.w : ℤ)) (t + (S.w : ℤ))).card = 2 * S.w := by
    rw [Int.card_Ioc]
    omega
  omega

/-- Formalization note counterexample (`main.tex:554`): if `V̂_t` uses the inclusive lower bound
`t̂_a^- ≥ t - w` written in `main.tex:554` instead of the strict bound `t̂_a^- > t - w`
(`main.tex:559,566`), then `|V̂_t \ V_t|` can equal `η + 2w + 1 > η + 2w` even with zero
prediction error (`η = 0`). -/
theorem counterexample_inclusive_predWindowSet :
    ∃ (S : PredictedStream (Fin 3)) (t : ℤ),
      S.w = 1 ∧ S.predError = 0 ∧
        S.predError + 2 * S.w < (S.predWindowSetInclusive t \ S.activeSet t).card := by
  let ins : Fin 3 → ℤ := ![1, 2, 6]
  let del : Fin 3 → ℤ := ![4, 5, 10]
  let S : PredictedStream (Fin 3) :=
    { ground := Finset.univ
      w := 1
      insTime := ins
      delTime := del
      predInsTime := ins
      predDelTime := del
      ins_lt_del := by intro a _; fin_cases a <;> decide
      predIns_lt_predDel := by intro a _; fin_cases a <;> decide
      predIns_inj := by
        intro a _ b _ h
        fin_cases a <;> fin_cases b <;> simp_all [ins]
      predDel_inj := by
        intro a _ b _ h
        fin_cases a <;> fin_cases b <;> simp_all [del]
      predIns_ne_predDel := by
        intro a _ b _
        fin_cases a <;> fin_cases b <;> decide }
  have hE : S.errorSet = ∅ := by
    ext a
    rw [S.mem_errorSet]
    fin_cases a <;> simp [S, ins, del]
  have hη : S.predError = 0 := by
    rw [S.predError_eq_card, hE]
    rfl
  refine ⟨S, 5, rfl, hη, ?_⟩
  have hdiff : S.predWindowSetInclusive 5 \ S.activeSet 5 = Finset.univ := by
    ext a
    simp only [Finset.mem_sdiff, S.mem_predWindowSetInclusive, S.mem_activeSet, Finset.mem_univ,
      iff_true]
    fin_cases a <;> simp [S, ins, del]
  rw [hη, hdiff]
  decide

end StreamRobust

/-! ## Partition approximation lemma (`Lemma~\ref{lem:partition_approx_wu}`, `main.tex:584-600`) -/

section PartitionApprox

variable {α : Type*} [DecidableEq α]

/-- **Partition Approximation Lemma** (`Lemma~\ref{lem:partition_approx_wu}`, `main.tex:584-600`):
for any nonnegative monotone submodular function `f : 2^V → ℝ`, if `S₁` and `S₂` satisfy
`f(S₁) ≥ α₁ · OPT_k(N₁)` and `f(S₂) ≥ α₂ · OPT_k(N₂)`, then
`max(f(S₁), f(S₂)) ≥ (1/2) · min(α₁, α₂) · OPT_k(N₁ ∪ N₂)`. -/
theorem partition_approx_wu {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {N₁ N₂ S₁ S₂ : Finset α} {k : ℕ} {α₁ α₂ : ℝ}
    (h1 : α₁ * optVal f N₁ k ≤ f S₁) (h2 : α₂ * optVal f N₂ k ≤ f S₂) :
    (1 / 2 : ℝ) * min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤ max (f S₁) (f S₂) := by
  have hopt1 : 0 ≤ optVal f N₁ k := optVal_nonneg hf0 N₁ k
  have hopt2 : 0 ≤ optVal f N₂ k := optVal_nonneg hf0 N₂ k
  have hoptU : 0 ≤ optVal f (N₁ ∪ N₂) k := optVal_nonneg hf0 (N₁ ∪ N₂) k
  by_cases hα : 0 ≤ min α₁ α₂
  · have h1' : min α₁ α₂ * optVal f N₁ k ≤ f S₁ :=
      (mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) hopt1).trans h1
    have h2' : min α₁ α₂ * optVal f N₂ k ≤ f S₂ :=
      (mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) hopt2).trans h2
    have hsum :
        min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤
          min α₁ α₂ * (optVal f N₁ k + optVal f N₂ k) :=
      mul_le_mul_of_nonneg_left (optVal_union_le_add hf hmono hf0 N₁ N₂ k) hα
    have hmax1 : f S₁ ≤ max (f S₁) (f S₂) := le_max_left _ _
    have hmax2 : f S₂ ≤ max (f S₁) (f S₂) := le_max_right _ _
    linarith
  · have hαneg : min α₁ α₂ ≤ 0 := le_of_not_ge hα
    have hrhs : 0 ≤ max (f S₁) (f S₂) :=
      (nonneg_of_empty_nonneg_of_monotone hf0 hmono S₁).trans (le_max_left _ _)
    have hlhs : (1 / 2 : ℝ) * min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤ 0 := by
      nlinarith
    exact hlhs.trans hrhs

/-- Formalization note counterexample (`main.tex:584-587`): without the standing nonnegativity
assumption `0 ≤ f ∅`, `Lemma~\ref{lem:partition_approx_wu}` fails for the monotone submodular
function `f(S) = |S| - 1` on `Fin 2`. -/
theorem counterexample_partition_approx_wu_neg :
    ∃ (f : Finset (Fin 2) → ℝ) (N₁ N₂ S₁ S₂ : Finset (Fin 2)),
      IsSubmodular f ∧ Monotone f ∧
        (1 : ℝ) * optVal f N₁ 2 ≤ f S₁ ∧
        (1 : ℝ) * optVal f N₂ 2 ≤ f S₂ ∧
        max (f S₁) (f S₂) < (1 / 2 : ℝ) * min 1 1 * optVal f (N₁ ∪ N₂) 2 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) - 1
  refine ⟨f, {0}, {1}, {0}, {1}, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    dsimp only [f]
    linarith
  · intro A B hAB
    have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
    dsimp only [f]
    linarith
  · have hopt : optVal f {0} 2 ≤ 0 := by
      refine optVal_le f fun S hS _ ↦ ?_
      have hc : (S.card : ℝ) ≤ 1 := by
        have := Finset.card_le_card hS
        simp only [Finset.card_singleton] at this
        exact_mod_cast this
      dsimp only [f]
      linarith
    have hf0 : f {0} = 0 := by simp [f]
    linarith
  · have hopt : optVal f {1} 2 ≤ 0 := by
      refine optVal_le f fun S hS _ ↦ ?_
      have hc : (S.card : ℝ) ≤ 1 := by
        have := Finset.card_le_card hS
        simp only [Finset.card_singleton] at this
        exact_mod_cast this
      dsimp only [f]
      linarith
    have hf1 : f {1} = 0 := by simp [f]
    linarith
  · have hopt : (1 : ℝ) ≤ optVal f ({0} ∪ {1}) 2 := by
      have hcard : ({0, 1} : Finset (Fin 2)).card ≤ 2 := by decide
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ {0} ∪ {1} := by intro x hx; simpa using hx
      have hle := le_optVal f hsub hcard
      have hval : f {0, 1} = 1 := by
        dsimp only [f]
        have : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
        rw [this]
        norm_num
      linarith
    have hf0 : f {0} = 0 := by simp [f]
    have hf1 : f {1} = 0 := by simp [f]
    rw [hf0, hf1, max_self, min_self]
    linarith

end PartitionApprox

section CombineDist

variable {α : Type*}

/-- Choose the higher-value set between `S₁` and `S₂` under `f`. -/
noncomputable def pickBetter (f : Finset α → ℝ) (S₁ S₂ : Finset α) : Finset α := by
  classical
  exact if f S₂ ≤ f S₁ then S₁ else S₂

/-- The value of `pickBetter f S₁ S₂` is `max (f S₁) (f S₂)`. -/
theorem apply_pickBetter (f : Finset α → ℝ) (S₁ S₂ : Finset α) :
    f (pickBetter f S₁ S₂) = max (f S₁) (f S₂) := by
  classical
  simp only [pickBetter]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- `pickBetter f S₁ S₂` is either `S₁` or `S₂`. -/
theorem pickBetter_eq_left_or_right (f : Finset α → ℝ) (S₁ S₂ : Finset α) :
    pickBetter f S₁ S₂ = S₁ ∨ pickBetter f S₁ S₂ = S₂ := by
  classical
  simp only [pickBetter]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Product distribution picking the better of an independent pair `(S₁ ~ μ₁, S₂ ~ μ₂)`. -/
noncomputable def combineDist (f : Finset α → ℝ) (μ₁ μ₂ : PMF (Finset α)) : PMF (Finset α) :=
  μ₁.bind fun S₁ ↦ μ₂.map fun S₂ ↦ pickBetter f S₁ S₂

/-- Every set in the support of `combineDist f μ₁ μ₂` lies in the support of `μ₁` or `μ₂`. -/
theorem mem_support_combineDist {f : Finset α → ℝ} {μ₁ μ₂ : PMF (Finset α)} {T : Finset α}
    (hT : T ∈ (combineDist f μ₁ μ₂).support) :
    T ∈ μ₁.support ∨ T ∈ μ₂.support := by
  simp only [combineDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hT
  obtain ⟨S₁, hS₁, S₂, hS₂, hEq⟩ := hT
  rcases pickBetter_eq_left_or_right f S₁ S₂ with h | h
  · left
    rwa [← hEq, h]
  · right
    rwa [← hEq, h]

/-- Expectation of `combineDist f μ₁ μ₂` is at least `max (𝔼[μ₁]) (𝔼[μ₂])`. -/
theorem max_pmfExpect_le_combineDist [Fintype α] (f : Finset α → ℝ)
    (μ₁ μ₂ : PMF (Finset α)) :
    max (pmfExpect μ₁ f) (pmfExpect μ₂ f) ≤ pmfExpect (combineDist f μ₁ μ₂) f := by
  have h1 : pmfExpect μ₁ f ≤ pmfExpect (combineDist f μ₁ μ₂) f := by
    rw [combineDist, pmfExpect_bind]
    refine pmfExpect_mono μ₁ fun S₁ ↦ ?_
    rw [pmfExpect_map]
    calc
      f S₁ = pmfExpect μ₂ (fun _ ↦ f S₁) := (pmfExpect_const μ₂ (f S₁)).symm
      _ ≤ pmfExpect μ₂ (fun S₂ ↦ f (pickBetter f S₁ S₂)) :=
        pmfExpect_mono μ₂ fun S₂ ↦ by simp only [apply_pickBetter, le_max_left]
  have h2 : pmfExpect μ₂ f ≤ pmfExpect (combineDist f μ₁ μ₂) f := by
    rw [combineDist, pmfExpect_bind]
    calc
      pmfExpect μ₂ f = pmfExpect μ₁ (fun _ ↦ pmfExpect μ₂ f) :=
        (pmfExpect_const μ₁ (pmfExpect μ₂ f)).symm
      _ ≤ pmfExpect μ₁ (fun S₁ ↦ pmfExpect (μ₂.map fun S₂ ↦ pickBetter f S₁ S₂) f) := by
        refine pmfExpect_mono μ₁ fun S₁ ↦ ?_
        rw [pmfExpect_map]
        exact pmfExpect_mono μ₂ fun S₂ ↦ by simp only [apply_pickBetter, le_max_right]
  exact max_le h1 h2

/-- Randomized expectation version of `Lemma~\ref{lem:partition_approx_wu}` (`main.tex:584-600`). -/
theorem partition_approx_wu_expect [Fintype α] [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {N₁ N₂ : Finset α} {μ₁ μ₂ : PMF (Finset α)} {k : ℕ} {α₁ α₂ : ℝ}
    (h1 : α₁ * optVal f N₁ k ≤ pmfExpect μ₁ f)
    (h2 : α₂ * optVal f N₂ k ≤ pmfExpect μ₂ f) :
    (1 / 2 : ℝ) * min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤
      pmfExpect (combineDist f μ₁ μ₂) f := by
  have hopt1 : 0 ≤ optVal f N₁ k := optVal_nonneg hf0 N₁ k
  have hopt2 : 0 ≤ optVal f N₂ k := optVal_nonneg hf0 N₂ k
  have hoptU : 0 ≤ optVal f (N₁ ∪ N₂) k := optVal_nonneg hf0 (N₁ ∪ N₂) k
  have hcomb := max_pmfExpect_le_combineDist f μ₁ μ₂
  by_cases hα : 0 ≤ min α₁ α₂
  · have h1' : min α₁ α₂ * optVal f N₁ k ≤ pmfExpect μ₁ f :=
      (mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) hopt1).trans h1
    have h2' : min α₁ α₂ * optVal f N₂ k ≤ pmfExpect μ₂ f :=
      (mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) hopt2).trans h2
    have hsum :
        min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤
          min α₁ α₂ * (optVal f N₁ k + optVal f N₂ k) :=
      mul_le_mul_of_nonneg_left (optVal_union_le_add hf hmono hf0 N₁ N₂ k) hα
    have hm1 : pmfExpect μ₁ f ≤ max (pmfExpect μ₁ f) (pmfExpect μ₂ f) := le_max_left _ _
    have hm2 : pmfExpect μ₂ f ≤ max (pmfExpect μ₁ f) (pmfExpect μ₂ f) := le_max_right _ _
    linarith
  · have hαneg : min α₁ α₂ ≤ 0 := le_of_not_ge hα
    have hnonneg : 0 ≤ pmfExpect μ₁ f := by
      calc
        (0 : ℝ) = pmfExpect μ₁ (fun _ ↦ 0) := (pmfExpect_const μ₁ 0).symm
        _ ≤ pmfExpect μ₁ f :=
          pmfExpect_mono μ₁ fun S ↦ nonneg_of_empty_nonneg_of_monotone hf0 hmono S
    have hlhs : (1 / 2 : ℝ) * min α₁ α₂ * optVal f (N₁ ∪ N₂) k ≤ 0 := by nlinarith
    exact hlhs.trans (hnonneg.trans ((le_max_left _ _).trans hcomb))

end CombineDist

/-! ## Warm-Up algorithm approximation (`\robustwu*`, `\combinedsol*`, `main.tex:571-604`) -/

section WarmUpApprox

/-- Interface of a two-stage `d`-deletion-robust `α₁`-approximation algorithm
(`Definition~\ref{def:robust}` as invoked in `main.tex:575-578`). -/
structure DeletionRobustAlg {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (k d : ℕ) (α₁ : ℝ) where
  /-- Preprocessing stage `Robust1` returning a summary `P ⊆ N`. -/
  stage1 : Finset α → Finset α
  /-- Query stage `Robust2` taking ground set `N` and deleted subset `D ⊆ N`. -/
  stage2 : Finset α → Finset α → PMF (Finset α)
  /-- Summary `stage1 N` is a subset of `N`. -/
  stage1_subset : ∀ N, stage1 N ⊆ N
  /-- Every returned solution lies in `stage1 N \ D` and has cardinality at most `k`. -/
  stage2_support : ∀ N D, D ⊆ N → D.card ≤ d →
    ∀ S ∈ (stage2 N D).support, S ⊆ stage1 N \ D ∧ S.card ≤ k
  /-- Expected approximation guarantee against any deletion set `D ⊆ N` with `|D| ≤ d`. -/
  stage2_approx : ∀ N D, D ⊆ N → D.card ≤ d →
    α₁ * optVal f (N \ D) k ≤ pmfExpect (stage2 N D) f

/-- Interface of a dynamic `α₂`-approximation algorithm over a stream of active sets
(`Definition~\ref{def:dynamic}` as invoked in `main.tex:580-581`). -/
structure DynamicSubmodularAlg {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (α₂ : ℝ) (stream : ℤ → Finset α) where
  /-- Maintained solution distribution at time step `t`. -/
  sol : ℤ → PMF (Finset α)
  /-- Every maintained solution is a feasible subset of `stream t`. -/
  sol_support : ∀ t, ∀ S ∈ (sol t).support, S ⊆ stream t ∧ S.card ≤ k
  /-- Expected approximation guarantee at every time step `t`. -/
  sol_approx : ∀ t, α₂ * optVal f (stream t) k ≤ pmfExpect (sol t) f

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Warm-Up Component Approximation Lemma** (`\robustwu*`, `main.tex:571-582`):
at every time step `t`, the deletion-robust subroutine on `V̂_t` with deleted set
`D_t = V̂_t \ V_t^1` returns a solution `S^1 ⊆ P_t ∩ V_t^1` achieving an `α₁`-approximation on
`V_t^1`, and the dynamic subroutine on `V_t^2` returns `S^2 ⊆ V_t^2` achieving an
`α₂`-approximation on `V_t^2`. -/
theorem robust_wu_approx {f : Finset α → ℝ} {k : ℕ} {α₁ α₂ : ℝ}
    (S : PredictedStream α)
    (alg₁ : DeletionRobustAlg f k (S.predError + 2 * S.w) α₁)
    (alg₂ : DynamicSubmodularAlg f k α₂ S.unpredictedActive)
    (t : ℤ) :
    let D := S.predWindowSet t \ S.predictedActive t
    let μ₁ := alg₁.stage2 (S.predWindowSet t) D
    let μ₂ := alg₂.sol t
    (∀ T ∈ μ₁.support, T ⊆ alg₁.stage1 (S.predWindowSet t) ∩ S.predictedActive t ∧ T.card ≤ k) ∧
    α₁ * optVal f (S.predictedActive t) k ≤ pmfExpect μ₁ f ∧
    (∀ T ∈ μ₂.support, T ⊆ S.unpredictedActive t ∧ T.card ≤ k) ∧
    α₂ * optVal f (S.unpredictedActive t) k ≤ pmfExpect μ₂ f := by
  intro D μ₁ μ₂
  have hDsub : D ⊆ S.predWindowSet t := Finset.sdiff_subset
  have hDcard : D.card ≤ S.predError + 2 * S.w := by
    dsimp only [D]
    rw [S.predWindowSet_sdiff_predictedActive t]
    exact stream_robust_card_sdiff_le S t
  have hPeq :
      alg₁.stage1 (S.predWindowSet t) \ D =
        alg₁.stage1 (S.predWindowSet t) ∩ S.predictedActive t :=
    S.summary_sdiff_eq_inter_predictedActive (alg₁.stage1_subset (S.predWindowSet t))
  have hV1eq : S.predWindowSet t \ D = S.predictedActive t :=
    S.predWindowSet_sdiff_sdiff_predictedActive t
  refine ⟨?_, ?_, alg₂.sol_support t, alg₂.sol_approx t⟩
  · intro T hT
    have hsup := alg₁.stage2_support (S.predWindowSet t) D hDsub hDcard T hT
    rwa [hPeq] at hsup
  · have happ := alg₁.stage2_approx (S.predWindowSet t) D hDsub hDcard
    rwa [hV1eq] at happ

/-- **Warm-Up Combined Approximation Theorem** (`\combinedsol*`, `main.tex:602-604`):
combining `robust_wu_approx` and `partition_approx_wu_expect`, returning the better of `S^1` and
`S^2` yields a feasible solution `S_t ⊆ V_t` with `|S_t| ≤ k` and expected value at least
`(1/2) · min(α₁, α₂) · OPT_k(V_t)` at every time step `t`. -/
theorem combined_sol_approx {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : ℕ} {α₁ α₂ : ℝ} (S : PredictedStream α)
    (alg₁ : DeletionRobustAlg f k (S.predError + 2 * S.w) α₁)
    (alg₂ : DynamicSubmodularAlg f k α₂ S.unpredictedActive)
    (t : ℤ) :
    let μ := combineDist f
      (alg₁.stage2 (S.predWindowSet t) (S.predWindowSet t \ S.predictedActive t))
      (alg₂.sol t)
    (∀ T ∈ μ.support, T ⊆ S.activeSet t ∧ T.card ≤ k) ∧
    (1 / 2 : ℝ) * min α₁ α₂ * optVal f (S.activeSet t) k ≤ pmfExpect μ f := by
  intro μ
  obtain ⟨hsup1, happ1, hsup2, happ2⟩ := robust_wu_approx S alg₁ alg₂ t
  refine ⟨?_, ?_⟩
  · intro T hT
    rcases mem_support_combineDist hT with h1 | h2
    · obtain ⟨hsub, hcard⟩ := hsup1 T h1
      exact ⟨hsub.trans (Finset.inter_subset_right.trans (S.predictedActive_subset_activeSet t)),
        hcard⟩
    · obtain ⟨hsub, hcard⟩ := hsup2 T h2
      exact ⟨hsub.trans (S.unpredictedActive_subset_activeSet t), hcard⟩
  · have hpart := partition_approx_wu_expect hf hmono hf0 happ1 happ2
    rwa [S.predictedActive_union_unpredictedActive t] at hpart

end WarmUpApprox

/-! ## Unpredicted-stream insertion count (`\sizeA*`, `main.tex:606-632`) -/

section SizeA

variable {α : Type*} [DecidableEq α]

/-- Insertion events `(a, t)` where element `a` enters the unpredicted active set
`V_t^2 = V_t \ V̂_t` at time step `t ∈ T` (`main.tex:608`). -/
def unpredictedInsEvents (S : PredictedStream α) (T : Finset ℤ) : Finset (α × ℤ) :=
  (S.ground ×ˢ T).filter fun p ↦ p.1 ∈ S.unpredictedActive p.2 \ S.unpredictedActive (p.2 - 1)

/-- Any element entering `V_t^2 \ V_{t-1}^2` is in the error set `E` and enters either at its
actual insertion time `t = t_a^+` or when it leaves the predicted window at `t = t̂_a^- + w`
(`main.tex:608-631`). -/
theorem mem_errorSet_and_time_of_unpredicted_ins (S : PredictedStream α) {a : α} {t : ℤ}
    (h : a ∈ S.unpredictedActive t \ S.unpredictedActive (t - 1)) :
    a ∈ S.errorSet ∧ (t = S.insTime a ∨ t = S.predDelTime a + S.w) := by
  obtain ⟨hIn, hNotPrev⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hAct, hNotPred⟩ := S.mem_unpredictedActive.mp hIn
  obtain ⟨haG, hinsLe, hdelGt⟩ := S.mem_activeSet.mp hAct
  have hnotPred' : t + S.w < S.predInsTime a ∨ S.predDelTime a ≤ t - S.w := by
    have h1 := S.mem_predWindowSet.not.mp hNotPred
    push Not at h1
    by_cases hle : S.predInsTime a ≤ t + S.w
    · exact Or.inr (h1 haG hle)
    · exact Or.inl (lt_of_not_ge hle)
  by_cases hPrevAct : a ∈ S.activeSet (t - 1)
  · have hPrevPred : a ∈ S.predWindowSet (t - 1) := by
      by_contra hnp
      exact hNotPrev (S.mem_unpredictedActive.mpr ⟨hPrevAct, hnp⟩)
    obtain ⟨_, hpredInsPrev, hpredDelPrev⟩ := S.mem_predWindowSet.mp hPrevPred
    have hpredDelLe : S.predDelTime a ≤ t - S.w := by
      rcases hnotPred' with hgt | hle
      · omega
      · exact hle
    have ht : t = S.predDelTime a + S.w := by omega
    have herr : a ∈ S.errorSet := by
      rw [S.mem_errorSet]
      refine ⟨haG, Or.inr ?_⟩
      rw [lt_abs]
      right
      omega
    exact ⟨herr, Or.inr ht⟩
  · have ht : t = S.insTime a := by
      have h1 := S.mem_activeSet.not.mp hPrevAct
      push Not at h1
      by_cases hle : S.insTime a ≤ t - 1
      · have hleDel := h1 haG hle
        omega
      · omega
    have hltDel := S.ins_lt_del a haG
    have herr : a ∈ S.errorSet := by
      rw [S.mem_errorSet]
      refine ⟨haG, ?_⟩
      rcases hnotPred' with hgt | hle
      · left
        rw [lt_abs]
        left
        omega
      · right
        rw [lt_abs]
        right
        omega
    exact ⟨herr, Or.inl ht⟩

/-- **Unpredicted Insertion Event Bound** (`\sizeA*`, `main.tex:606-632`):
over any finite set of time steps `T`, the total number of insertion calls `(a, t)` into
`V_t^2 = V_t \ V̂_t` is at most `2η`. -/
theorem unpredicted_insertions_le_two_mul_error (S : PredictedStream α) (T : Finset ℤ) :
    (unpredictedInsEvents S T).card ≤ 2 * S.predError := by
  let I₁ : Finset (α × ℤ) := S.errorSet.image fun a ↦ (a, S.insTime a)
  let I₂ : Finset (α × ℤ) := S.errorSet.image fun a ↦ (a, S.predDelTime a + S.w)
  have hsub : unpredictedInsEvents S T ⊆ I₁ ∪ I₂ := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨haE, ht⟩ := mem_errorSet_and_time_of_unpredicted_ins S hp'
    rcases ht with ht1 | ht2
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, haE, ?_⟩)
      exact Prod.ext rfl ht1.symm
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, haE, ?_⟩)
      exact Prod.ext rfl ht2.symm
  calc
    (unpredictedInsEvents S T).card ≤ (I₁ ∪ I₂).card := Finset.card_le_card hsub
    _ ≤ I₁.card + I₂.card := Finset.card_union_le I₁ I₂
    _ ≤ S.errorSet.card + S.errorSet.card :=
      add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * S.predError := by
      rw [S.predError_eq_card]
      omega

/-- The set of distinct elements in `S.ground` that ever enter `V_t^2 \ V_{t-1}^2`
(`main.tex:608`). -/
noncomputable def unpredictedInsertedElems (S : PredictedStream α) : Finset α := by
  classical
  exact S.ground.filter fun a ↦
    ∃ t : ℤ, a ∈ S.unpredictedActive t \ S.unpredictedActive (t - 1)

/-- Membership in `unpredictedInsertedElems`. -/
theorem mem_unpredictedInsertedElems (S : PredictedStream α) {a : α} :
    a ∈ unpredictedInsertedElems S ↔
      a ∈ S.ground ∧ ∃ t : ℤ, a ∈ S.unpredictedActive t \ S.unpredictedActive (t - 1) := by
  classical
  simp [unpredictedInsertedElems]

/-- **Distinct Unpredicted Elements Bound** (`\sizeA*`, `main.tex:606-632`):
every element that ever enters `V_t^2 \ V_{t-1}^2` belongs to the error set `E`, so at most `η`
(and hence at most `2η`) distinct elements ever enter `V_t^2`. -/
theorem unpredicted_inserted_elems_le_error (S : PredictedStream α) :
    (unpredictedInsertedElems S).card ≤ S.predError := by
  rw [S.predError_eq_card]
  refine Finset.card_le_card fun a ha ↦ ?_
  obtain ⟨_, t, ht⟩ := (mem_unpredictedInsertedElems S).mp ha
  exact (mem_errorSet_and_time_of_unpredicted_ins S ht).1

end SizeA

/-! ## Non-vacuity witness for Appendix A -/

/-- Joint non-vacuity witness for Appendix A: a concrete weighted-coverage monotone submodular
function on `Fin 6`, a concrete `PredictedStream (Fin 6)` with `w = 1` and nonzero error `η = 1`,
and concrete `(1 - 1/e)`-approximate deletion-robust and dynamic algorithms built on
`Cslib.Algorithms.Lean.Submodular.submodularGreedy`, jointly satisfying
`stream_robust_card_sdiff_le`, `robust_wu_approx`, `combined_sol_approx`, and
`unpredicted_insertions_le_two_mul_error`. -/
theorem warmup_nonvacuity_witness :
    ∃ (f : Finset (Fin 6) → ℝ) (S : PredictedStream (Fin 6))
      (alg₁ : DeletionRobustAlg f 2 (S.predError + 2 * S.w) (1 - Real.exp (-1)))
      (alg₂ : DynamicSubmodularAlg f 2 (1 - Real.exp (-1)) S.unpredictedActive),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
        S.w = 1 ∧ S.predError = 1 ∧
        (∀ t : ℤ, (S.predWindowSet t \ S.activeSet t).card ≤ 3) ∧
        (1 / 2 : ℝ) * (1 - Real.exp (-1)) * optVal f (S.activeSet 5) 2 ≤
          pmfExpect
            (combineDist f
              (alg₁.stage2 (S.predWindowSet 5) (S.predWindowSet 5 \ S.predictedActive 5))
              (alg₂.sol 5))
            f ∧
        (unpredictedInsEvents S (Finset.Icc 0 15)).card ≤ 2 := by
  let cover : Fin 6 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 2}, {1, 3}]
  let wts : Fin 4 → ℝ := ![1, 2, 3, 4]
  let f : Finset (Fin 6) → ℝ := weightedCoverage cover wts
  have hw : ∀ u : Fin 4, 0 ≤ wts u := by
    intro u
    fin_cases u <;> norm_num [wts]
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage cover hw
  have hf_mono : Monotone f := monotone_weightedCoverage cover hw
  have hf0 : 0 ≤ f ∅ := by simp [f]
  let ins : Fin 6 → ℤ := ![0, 1, 2, 3, 4, 12]
  let del : Fin 6 → ℤ := ![10, 11, 13, 14, 15, 20]
  let pins : Fin 6 → ℤ := ![0, 1, 2, 3, 4, 5]
  let pdel : Fin 6 → ℤ := ![10, 11, 13, 14, 15, 20]
  let S : PredictedStream (Fin 6) :=
    { ground := Finset.univ
      w := 1
      insTime := ins
      delTime := del
      predInsTime := pins
      predDelTime := pdel
      ins_lt_del := by intro a _; fin_cases a <;> decide
      predIns_lt_predDel := by intro a _; fin_cases a <;> decide
      predIns_inj := by
        intro a _ b _ h
        have ha : pins a = a.1 := by fin_cases a <;> rfl
        have hb : pins b = b.1 := by fin_cases b <;> rfl
        exact Fin.ext (by omega)
      predDel_inj := by
        intro a _ b _ h
        fin_cases a <;> fin_cases b <;> first | rfl | (simp [pdel] at h)
      predIns_ne_predDel := by
        intro a _ b _
        have ha : pins a ≤ 5 := by fin_cases a <;> decide
        have hb : 10 ≤ pdel b := by fin_cases b <;> decide
        omega }
  have hE : S.errorSet = {5} := by
    ext a
    rw [S.mem_errorSet]
    fin_cases a <;> simp [S, ins, del, pins, pdel]
  have hη : S.predError = 1 := by
    rw [S.predError_eq_card, hE]
    rfl
  let alg₁ : DeletionRobustAlg f 2 (S.predError + 2 * S.w) (1 - Real.exp (-1)) :=
    { stage1 := id
      stage2 := fun N D ↦ PMF.pure (submodularGreedy f (N \ D).toList 2)
      stage1_subset := fun _ ↦ Finset.Subset.rfl
      stage2_support := by
        intro N D _ _ T hT
        have hEq : T = submodularGreedy f (N \ D).toList 2 := by
          simpa [PMF.support_pure] using hT
        rw [hEq]
        refine ⟨fun x hx ↦ ?_, card_submodularGreedy_le f _ 2⟩
        exact Finset.mem_toList.mp (mem_of_mem_submodularGreedy hx)
      stage2_approx := by
        intro N D _ _
        rw [pmfExpect_pure]
        obtain ⟨O, hOsub, hOcard, hOeq⟩ := exists_eq_optVal f (N \ D) 2
        rw [← hOeq]
        have hOlist : O ⊆ (N \ D).toList.toFinset := by
          intro x hx
          simpa using hOsub hx
        exact one_sub_exp_neg_one_mul_le_submodularGreedy hf_sub hf_mono hf0 _ 2 hOlist hOcard }
  let alg₂ : DynamicSubmodularAlg f 2 (1 - Real.exp (-1)) S.unpredictedActive :=
    { sol := fun t ↦ PMF.pure (submodularGreedy f (S.unpredictedActive t).toList 2)
      sol_support := by
        intro t T hT
        have hEq : T = submodularGreedy f (S.unpredictedActive t).toList 2 := by
          simpa [PMF.support_pure] using hT
        rw [hEq]
        refine ⟨fun x hx ↦ ?_, card_submodularGreedy_le f _ 2⟩
        exact Finset.mem_toList.mp (mem_of_mem_submodularGreedy hx)
      sol_approx := by
        intro t
        rw [pmfExpect_pure]
        obtain ⟨O, hOsub, hOcard, hOeq⟩ := exists_eq_optVal f (S.unpredictedActive t) 2
        rw [← hOeq]
        have hOlist : O ⊆ (S.unpredictedActive t).toList.toFinset := by
          intro x hx
          simpa using hOsub hx
        exact one_sub_exp_neg_one_mul_le_submodularGreedy hf_sub hf_mono hf0 _ 2 hOlist hOcard }
  refine ⟨f, S, alg₁, alg₂, hf_sub, hf_mono, hf0, rfl, hη, ?_, ?_, ?_⟩
  · intro t
    have h := stream_robust_card_sdiff_le S t
    simpa [hη, S] using h
  · have h := (combined_sol_approx hf_sub hf_mono hf0 S alg₁ alg₂ 5).2
    simpa [min_self] using h
  · have h := unpredicted_insertions_le_two_mul_error S (Finset.Icc 0 15)
    simpa [hη] using h

end Papers.arxiv_2311_13006
